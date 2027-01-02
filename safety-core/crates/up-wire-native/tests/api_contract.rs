// SPDX-License-Identifier: Apache-2.0
//! What callers may rely on: traits, sizes, custody, redaction, padding invariance and refusals.
//!
//! Most checks here are compile errors, so `cargo test --no-run` finds them.
use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::{Hash, Hasher};
use core::mem::size_of;
use up_core::{LeaseEvidence, LoanAccessClass, RefusalCode, UCode};
use up_wire_e2e::{
    DataId, E2eError, E2eProfile1, Incarnation, OriginKind, RefusalKind, ReplyOutcome,
    SequenceCounter, SequenceStamp,
};
use up_wire_native::*;

/// Fails to compile unless each type meets every listed bound.
macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

/// Fails to compile (E0283 or E0790) if the type implements the trait: two blanket impls then
/// apply and `_` is ambiguous.
macro_rules! assert_not_impl {
    ($($ty:ty),+ $(,)? => $bound:path) => {
        $(const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };)+
    };
}

/// Fails to compile unless each type is `Copy` and at most 64 bytes.
macro_rules! assert_small_copy {
    ($($ty:ty),+ $(,)?) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= 64);
            }
            $(check::<$ty>();)+
        };
    };
}

/// Runs a check macro over every public `Copy` type.
macro_rules! for_copy_types {
    ($check:ident $($rest:tt)*) => {
        $check!(
            AccessBranch, AccessEvidence, AccessPath, AdmittedExtent, BorrowError, CallState,
            CallTenure, CopyMechanism, CopyPlan, CopyPreparation, CopyService, DeadlineBound,
            DeclarationCheck, DirectAccessCheck, EncodingEvidence, ExtentCeiling, FieldSpan,
            LayoutAgreement, LayoutEvidence<'static>, LayoutExtent, StorageKey, ReturnStatus,
            WaitProgress, WaitSignal, WaitPolicy, NativeLayout, NativeProfile, NativeWireError,
            PayloadPresence, PeerCompatibility, RegistryState, ReturnTiming, ScalarKind,
            SharingMode, StorageReservation, TransmitError, TransmitPath, TransmitState,
            VerifiedShape, WriterEvidence, WriterExclusion, WriterRequirement $($rest)*
        );
    };
}

// Every public type appears in these lists.
for_copy_types!(assert_small_copy);
for_copy_types!(assert_impl => Send + Sync + Debug + PartialEq + Eq);
assert_impl!(
    ArrivalFrame, NativeLease, NativeWire, PendingArrival<'static, 'static>, PendingCall,
    ProtectedLease<'static, 'static>, ResponseScreen, ScreenCheck,
    ScreenedArrival<'static, 'static>, StagingBuffer, WireSetup<'static>
    => Send + Sync + Debug + PartialEq + Eq
);
// AdmittedArrival carries unverified payload octets on protected routes and MUST NOT implement
// PartialEq, Eq, Hash, Copy, or Clone.
assert_impl!(AdmittedArrival<'static, 'static> => Send + Sync + Debug);
assert_not_impl!(AdmittedArrival<'static, 'static> => PartialEq);
assert_not_impl!(AdmittedArrival<'static, 'static> => Eq);
assert_not_impl!(AdmittedArrival<'static, 'static> => Hash);
assert_not_impl!(ProtectedLease<'static, 'static> => Hash);

assert_impl!(StorageKey, CallState, CallTenure, PendingCall, ResponseScreen => Hash);
assert_impl!(StorageKey => Ord);
assert_impl!(BorrowError, NativeWireError, TransmitError => Display + Error + Hash);

// Over 64 bytes: cloned on purpose, never by assignment.
assert_impl!(ArrivalFrame, NativeWire, PendingCall, ResponseScreen, ScreenCheck, WireSetup<'static> => Clone);
assert_not_impl!(ArrivalFrame, NativeWire, PendingCall, ResponseScreen, ScreenCheck, WireSetup<'static> => Copy);
// Evidence, custody state and staged octets have one owner.
assert_not_impl!(
    AdmittedArrival<'static, 'static>, NativeLease, PendingArrival<'static, 'static>,
    ProtectedLease<'static, 'static>, ScreenedArrival<'static, 'static>, StagingBuffer => Copy
);
assert_not_impl!(
    AdmittedArrival<'static, 'static>, NativeLease, PendingArrival<'static, 'static>,
    ProtectedLease<'static, 'static>, ScreenedArrival<'static, 'static>, StagingBuffer => Clone
);

// Pure constructors and accessors work in constants.
const _: () = assert!(matches!(
    NativeLayout::new(24, 8),
    Ok(layout) if layout.extent(32).outer_len() == 56
        && !layout.extent(32).exceeds_ceiling(ExtentCeiling::V1)
));
const _: () = assert!(ExtentCeiling::V1.octets() == 8192);

// The admitted arrival borrows the wire and image, never the transient ArrivalFrame.
fn preflight_borrows_wire_and_image<'a, 'i>(
    wire: &'a NativeWire,
    frame: &ArrivalFrame,
    image: &'i [u8],
) -> Result<AdmittedArrival<'a, 'i>, NativeWireError> {
    wire.precopy(frame)?.postcopy(image).map_err(|(_, why)| why)
}
const _: for<'a, 'i> fn(
    &'a NativeWire,
    &ArrivalFrame,
    &'i [u8],
) -> Result<AdmittedArrival<'a, 'i>, NativeWireError> = NativeWire::preflight;

/// Compiles only if the Plain octets borrow the image rather than the evidence.
fn plain_image_outlives_the_evidence<'i>(arrival: AdmittedArrival<'_, 'i>) -> Option<&'i [u8]> {
    arrival.plain_image()
}

#[repr(align(64))]
struct Aligned<const N: usize>([u8; N]);

fn wire_for(
    route: NativeProfile,
    size: u32,
    align: u32,
    spans: Option<&[FieldSpan]>,
    senders: &[DataId],
) -> Result<NativeWire, NativeWireError> {
    let is_plain = route == NativeProfile::Plain;
    NativeWire::setup(&WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(size, align)?,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans,
        },
        encoding: EncodingEvidence {
            encoding_id: if is_plain { 0 } else { 0xf001 },
            registry: if is_plain {
                RegistryState::Unselected
            } else {
                RegistryState::Registered(0xf001)
            },
        },
        access: AccessEvidence {
            path: AccessPath::Direct(PeerCompatibility {
                writer_level: Some(2),
                reader_level: 2,
                sharing: SharingMode::OneWay,
                service_level: 0,
            }),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 1,
            generation: 2,
            selector: None,
        },
        declared_senders: senders,
    })
}

fn frame_for(
    buf: &[u8],
    payload_len: u64,
    align: u32,
    enc: u16,
) -> Result<ArrivalFrame, NativeWireError> {
    let extent = u32::try_from(buf.len()).map_err(|_| NativeWireError::Storage)?;
    let init = u32::try_from(payload_len).map_err(|_| NativeWireError::Storage)?;
    ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: buf.as_ptr().addr(),
            payload_align: align,
            extent,
            initialized_len: init,
            generation: 3,
            access_class: LoanAccessClass::Held,
        },
        payload_len,
        PayloadPresence::Present,
        enc,
        Some(WriterEvidence {
            fingerprint: 1,
            generation: 2,
            selector: None,
        }),
    )
}

/// Compares renderings with `assert!`, so a failure does not print the payload.
fn assert_same_debug<T: Debug>(left: &T, right: &T) {
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
}

#[test]
fn debug_reveals_only_the_length_of_a_payload() -> Result<(), Box<dyn Error>> {
    // A derived `Debug` on an enclosing type must be safe too.
    #[derive(Debug)]
    struct Envelope<'a, 'i> {
        staged: Option<StagingBuffer>,
        admitted: AdmittedArrival<'a, 'i>,
    }
    let wire = wire_for(NativeProfile::Plain, 48, 8, None, &[])?;
    let mut buf = Aligned([0xb7u8; 48]);
    let base_addr = buf.0.as_ptr().addr();
    let left_frame = frame_for(&buf.0, 48, 8, 0)?;

    let (left_staged, left_compact, left_pretty, left_admitted_dbg) = {
        let left = Envelope {
            staged: StagingBuffer::stage(&buf.0),
            admitted: preflight_borrows_wire_and_image(&wire, &left_frame, &buf.0)?,
        };
        let compact = format!("{left:?}");
        let pretty = format!("{left:#?}");
        let admitted_dbg = format!("{:?}", left.admitted);
        let plain_slice = plain_image_outlives_the_evidence(left.admitted).ok_or("plain image")?;
        assert!(core::ptr::eq(plain_slice, buf.0.as_slice()));
        (left.staged, compact, pretty, admitted_dbg)
    };

    // Overwrite only the payload octets in place so the buffer address and frame metadata stay
    // identical; any payload leakage in Debug output breaks equality without depending on ASLR
    // stack-address digits.
    buf.0.fill(0xc9u8);
    assert_eq!(buf.0.as_ptr().addr(), base_addr);
    let right_frame = frame_for(&buf.0, 48, 8, 0)?;
    assert_eq!(left_frame, right_frame);

    let (right_staged, right_compact, right_pretty, right_admitted_dbg) = {
        let right = Envelope {
            staged: StagingBuffer::stage(&buf.0),
            admitted: preflight_borrows_wire_and_image(&wire, &right_frame, &buf.0)?,
        };
        let compact = format!("{right:?}");
        let pretty = format!("{right:#?}");
        let admitted_dbg = format!("{:?}", right.admitted);
        (right.staged, compact, pretty, admitted_dbg)
    };

    assert!(left_staged.is_some());
    assert!(left_staged != right_staged);
    assert_same_debug(&left_staged, &right_staged);
    assert!(left_admitted_dbg.starts_with("AdmittedArrival {"));
    assert!(left_admitted_dbg.contains("image_len: 48"));
    assert!(right_admitted_dbg.contains("image_len: 48"));
    assert!(left_admitted_dbg == right_admitted_dbg);
    assert!(left_compact == right_compact);
    assert!(left_pretty == right_pretty);
    Ok(())
}

#[derive(Default)]
struct RecordingHasher(Vec<u8>);

impl Hasher for RecordingHasher {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

/// Protected lease equality and verified-span hashing MUST ignore alignment-gap and internal
/// struct-padding bytes outside the route's pre-shifted covered spans.
#[test]
fn protected_lease_ignores_alignment_gap_and_padding_bytes() -> Result<(), Box<dyn Error>> {
    // Topic (H = 32) with 64-byte alignment -> value_offset = 64 -> 32-byte alignment gap [32..64).
    // Value is 32 bytes with internal padding [8..16) and tail padding [24..32).
    const SENDER: DataId = DataId::new(0x1122_3344);
    const SPANS: [FieldSpan; 2] = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan {
            offset: 16,
            size: 8,
        },
    ];
    let wire = wire_for(NativeProfile::Topic, 32, 64, Some(&SPANS), &[SENDER])?;
    let stamp = SequenceStamp::new(SequenceCounter::new(5)?, Incarnation::new(9)?);

    let mut a = Aligned([0x11u8; 96]);
    let mut b = Aligned([0xEEu8; 96]);
    // Write identical covered span bytes at frame [64..72) and [80..88).
    a.0[64..72].copy_from_slice(b"SPAN_ONE");
    b.0[64..72].copy_from_slice(b"SPAN_ONE");
    a.0[80..88].copy_from_slice(b"SPAN_TWO");
    b.0[80..88].copy_from_slice(b"SPAN_TWO");
    // Seal Profile 1 headers over pre-shifted covered spans.
    let hdr_a = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        SENDER,
        stamp,
        &a.0[32..96],
        wire.covered_spans(),
    )?;
    let hdr_b = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        SENDER,
        stamp,
        &b.0[32..96],
        wire.covered_spans(),
    )?;
    assert_eq!(hdr_a.as_bytes(), hdr_b.as_bytes());
    a.0[..32].copy_from_slice(hdr_a.as_bytes());
    b.0[..32].copy_from_slice(hdr_b.as_bytes());

    let frame_a = frame_for(&a.0, 96, 64, 0xf001)?;
    let frame_b = frame_for(&b.0, 96, 64, 0xf001)?;
    let check = ScreenCheck::ingress(WaitPolicy::Idle, SENDER);
    let adm_a = wire.screen(&frame_a, &check)?.preflight(&a.0)?;
    let adm_b = wire.screen(&frame_b, &check)?.preflight(&b.0)?;
    assert!(adm_a.plain_image().is_none());
    assert!(adm_b.plain_image().is_none());

    let lease_a = NativeLease::issue_protected(adm_a)?;
    let lease_b = NativeLease::issue_protected(adm_b)?;
    assert_eq!(lease_a.verified(), lease_b.verified());
    assert_eq!(lease_a.span(0), Some(&b"SPAN_ONE"[..]));
    assert_eq!(lease_a.span(1), Some(&b"SPAN_TWO"[..]));
    assert_eq!(lease_a.span(2), None);
    let mut ha = RecordingHasher::default();
    let mut hb = RecordingHasher::default();
    lease_a.verified().hash(&mut ha);
    lease_b.verified().hash(&mut hb);
    assert_eq!(ha.0, hb.0);
    assert!(!ha.0.windows(4).any(|w| w == [0x11; 4]) && !hb.0.windows(4).any(|w| w == [0xEE; 4]));
    assert_same_debug(&lease_a, &lease_a);
    let _ = lease_a.release(ReturnTiming::Immediate);
    let _ = lease_b.release(ReturnTiming::Immediate);
    Ok(())
}

#[test]
fn errors_display_distinct_non_empty_text() {
    fn check<E: Error>(errors: &[E]) {
        let mut seen = std::collections::BTreeSet::new();
        for error in errors {
            let text = error.to_string();
            assert!(!text.is_empty());
            assert!(seen.insert(text));
        }
    }
    check(&[
        NativeWireError::Header,
        NativeWireError::Layout,
        NativeWireError::Identifier,
        NativeWireError::Extent,
        NativeWireError::Spans,
        NativeWireError::Path,
        NativeWireError::MissingPayload,
        NativeWireError::Encoding,
        NativeWireError::Storage,
        NativeWireError::Length,
        NativeWireError::Writer,
    ]);
    check(&[
        TransmitError::WrongPhase,
        TransmitError::Forwarding,
        TransmitError::Capacity,
        TransmitError::Length,
        TransmitError::ResponseHeader,
    ]);
    let failed_code = RefusalCode::from_code(UCode::NotFound).unwrap_or(RefusalCode::INTERNAL);
    check(&[
        BorrowError::Tie,
        BorrowError::Membership,
        BorrowError::Clock,
        BorrowError::Deadline,
        BorrowError::ResponseAge,
        BorrowError::Operation,
        BorrowError::Unprotected,
        BorrowError::Unscreened,
        BorrowError::ProtectedProfile,
        BorrowError::PlainProfile,
        BorrowError::Wire(E2eError::Corrupt),
        BorrowError::Wire(E2eError::UndeclaredId),
        BorrowError::Wire(E2eError::IdentityMismatch),
        BorrowError::Misaddressed,
        BorrowError::Stale,
        BorrowError::WrongCall,
        BorrowError::OuterStatus,
        BorrowError::NonValueResponse(ReplyOutcome::Failed(failed_code)),
        BorrowError::NonValueResponse(ReplyOutcome::FinalRefusal(RefusalKind::Duplicate)),
        BorrowError::NonValueResponse(ReplyOutcome::AdvisoryRefusal(RefusalKind::Contended)),
    ]);
}

#[test]
fn refused_transitions_keep_the_state() -> Result<(), Box<dyn Error>> {
    let wire = wire_for(NativeProfile::Response, 0, 1, Some(&[]), &[])?;
    let egress = |address| TransmitPath::Forwarding {
        address,
        alignment: 8,
        mechanism: CopyMechanism::RaceFree,
    };
    assert_eq!(
        TransmitState::Returned.grant(&wire, TransmitPath::Owned),
        Err(TransmitError::WrongPhase)
    );
    let unaligned = TransmitState::Pending.grant(&wire, egress(65))?;
    assert_eq!(
        unaligned.write_once(&wire, &[0; 48]),
        Err(TransmitError::Forwarding)
    );
    let granted = TransmitState::Pending.grant(&wire, egress(64))?;
    assert_eq!(
        granted.write_once(&wire, &[0; 47]),
        Err(TransmitError::Length)
    );
    let foreign = TransmitState::Granted {
        path: TransmitPath::Owned,
        capacity: 49,
    };
    assert_eq!(
        foreign.write_once(&wire, &[0; 48]),
        Err(TransmitError::Capacity)
    );
    let mut bodyless = [0; 48];
    for (index, octet) in bodyless.iter_mut().enumerate() {
        *octet = match index {
            28 => 3,
            29 => 1,
            _ => 0,
        };
    }
    assert_eq!(
        granted.write_once(&wire, &bodyless),
        Err(TransmitError::ResponseHeader)
    );
    assert_eq!(granted.transmit(), Err(TransmitError::WrongPhase));

    let ready = granted.write_once(&wire, &[0; 48])?;
    assert_eq!(ready.transmit(), Ok(TransmitState::Sent { copies: 1 }));
    assert_eq!(ready.abandon(), Ok(TransmitState::Returned));
    assert_eq!(
        TransmitState::Returned.abandon(),
        Err(TransmitError::WrongPhase)
    );
    Ok(())
}
