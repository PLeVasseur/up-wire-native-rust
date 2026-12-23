// SPDX-License-Identifier: Apache-2.0
//! What callers may rely on: traits, sizes, custody, redaction and refusals.
//!
//! Most checks here are compile errors, so `cargo test --no-run` finds them.
use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::mem::size_of;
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
            AccessBranch, AccessEvidence, AccessPath, AdmittedExtent, BorrowError, CallTieCheck,
            CopyMechanism, CopyPlan, CopyPreparation, CopyService, DeadlineBound,
            DeclarationCheck, DirectAccessCheck, EncodingEvidence, ExtentCeiling, FieldSpan,
            LayoutAgreement, LayoutEvidence, LayoutExtent, StorageKey, ReturnStatus, WaitProgress,
            WaitSignal, WaitPolicy, NativeLayout, NativeProfile, NativeWireError, PayloadPresence,
            PeerCompatibility, RegistryState, ReleaseCheck, ReturnTiming, ScalarKind,
            SenderMembership, SharingMode, StorageReservation, TransmitError, TransmitPath,
            TransmitState, VerifiedShape, WriterEvidence, WriterExclusion,
            WriterRequirement $($rest)*
        );
    };
}

// Every public type appears in one of the next two lists.
for_copy_types!(assert_small_copy);
for_copy_types!(assert_impl => Send + Sync + Debug + PartialEq + Eq);
assert_impl!(
    AdmittedArrival<'static>, ArrivalFrame, NativeLease, NativeWire, PendingArrival<'static>,
    ScreenCheck, ScreenedArrival<'static>, StagingBuffer, WireSetup
    => Send + Sync + Debug + PartialEq + Eq
);
assert_impl!(StorageKey => Hash + Ord);
assert_impl!(BorrowError, NativeWireError, TransmitError => Display + Error + Hash);

// Over 64 bytes: cloned on purpose, never by assignment.
assert_impl!(ArrivalFrame, NativeWire, ScreenCheck, WireSetup => Clone);
assert_not_impl!(ArrivalFrame, NativeWire, ScreenCheck, WireSetup => Copy);
// Evidence, custody state and staged octets have one owner.
assert_not_impl!(
    AdmittedArrival<'static>, NativeLease, PendingArrival<'static>, ScreenedArrival<'static>,
    StagingBuffer => Copy
);
assert_not_impl!(
    AdmittedArrival<'static>, NativeLease, PendingArrival<'static>, ScreenedArrival<'static>,
    StagingBuffer => Clone
);

// Pure constructors and accessors work in constants.
const _: () = assert!(matches!(
    NativeLayout::new(24, 8),
    Ok(layout) if layout.extent(32).outer_len() == 56
        && !layout.extent(32).exceeds_ceiling(ExtentCeiling::V1)
));
const _: () = assert!(ExtentCeiling::V1.octets() == 8192);

// The admitted arrival borrows the image alone: not the route, the frame or the pending arrival.
fn preflight_borrows_the_image<'i>(
    wire: &NativeWire,
    frame: &ArrivalFrame,
    image: &'i [u8],
) -> Result<AdmittedArrival<'i>, NativeWireError> {
    wire.precopy(frame)?.postcopy(image).map_err(|(_, why)| why)
}
const _: for<'i> fn(
    &NativeWire,
    &ArrivalFrame,
    &'i [u8],
) -> Result<AdmittedArrival<'i>, NativeWireError> = NativeWire::preflight;

/// Compiles only if the octets borrow the image rather than the evidence.
fn image_outlives_the_evidence<'i>(arrival: AdmittedArrival<'i>) -> &'i [u8] {
    arrival.image()
}

fn wire() -> Result<NativeWire, NativeWireError> {
    NativeWire::setup(&WireSetup {
        route: NativeProfile::Response,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(0, 1)?,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: ReleaseCheck::Complete,
        },
        encoding: EncodingEvidence {
            encoding_id: 0xf001,
            registry: RegistryState::Registered(0xf001),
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
    })
}

fn frame() -> ArrivalFrame {
    ArrivalFrame {
        base: 64,
        capacity: 48,
        initialized: 48,
        generation: 3,
        payload_len: 48,
        presence: PayloadPresence::Present,
        exclusion: WriterExclusion::Exclusive,
        encoding_id: 0xf001,
        writer: Some(WriterEvidence {
            fingerprint: 1,
            generation: 2,
            selector: None,
        }),
    }
}

/// Compares renderings with `assert!`, so a failure does not print the payload.
fn assert_same_debug<T: Debug>(left: &T, right: &T) {
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
}

#[test]
fn debug_reveals_only_the_length_of_a_payload() -> Result<(), NativeWireError> {
    // A derived `Debug` on an enclosing type must be safe too.
    #[derive(Debug)]
    struct Envelope<'i> {
        staged: Option<StagingBuffer>,
        admitted: AdmittedArrival<'i>,
    }
    let wire = wire()?;
    let envelope = |image| -> Result<Envelope<'_>, NativeWireError> {
        Ok(Envelope {
            staged: StagingBuffer::stage(image),
            admitted: preflight_borrows_the_image(&wire, &frame(), image)?,
        })
    };
    let (first, second) = ([0xb7; 48], [0xc9; 48]);
    let (left, right) = (envelope(&first)?, envelope(&second)?);
    assert!(left.staged.is_some());
    assert!(left.staged != right.staged);
    assert!(left.admitted != right.admitted);
    assert_same_debug(&left.staged, &right.staged);
    assert_same_debug(&left.admitted, &right.admitted);
    assert_same_debug(&left, &right);
    assert!(format!("{:?}", left.admitted).contains("image_len: 48"));
    assert!(core::ptr::eq(
        image_outlives_the_evidence(left.admitted),
        first.as_slice()
    ));
    Ok(())
}

#[test]
fn errors_display_distinct_text_and_honour_padding() {
    fn check<E: Error>(errors: &[E]) {
        let mut seen = std::collections::BTreeSet::new();
        for error in errors {
            let text = error.to_string();
            assert!(!text.is_empty());
            assert_eq!(format!("{error:>60}"), format!("{text:>60}"));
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
    ]);
}

#[test]
fn refused_transitions_keep_the_state() -> Result<(), Box<dyn Error>> {
    let wire = wire()?;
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
    // A response row with a nonzero result but no status or `Length` field.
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

    // `granted` survived every refusal above.
    let ready = granted.write_once(&wire, &[0; 48])?;
    assert_eq!(ready.transmit(), Ok(TransmitState::Sent { copies: 1 }));
    assert_eq!(ready.abandon(), Ok(TransmitState::Returned));
    assert_eq!(
        TransmitState::Returned.abandon(),
        Err(TransmitError::WrongPhase)
    );
    Ok(())
}
