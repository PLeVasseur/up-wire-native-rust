// SPDX-License-Identifier: Apache-2.0
//! Permanent caller workflow suite exercising the public crate-root API.
//!
//! Covers Plain and protected (`Topic`, `Request`, `Response`) admission, Profile 1 protected
//! lease issuance with pre-shifted spans, refusal recovery, deployment ceilings up to `u32::MAX`,
//! absent-versus-empty payloads, downstream collection composition, private-copy staging with
//! live address-tie enforcement, and single-use transmit transitions using only public imports.
use core::error::Error;
use std::collections::BTreeMap;
use up_core::{LeaseEvidence, LoanAccessClass, RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    DataId, E2eProfile1, Incarnation, OriginKind, ReplyDescriptor, ReplyExpectation, ReplyOutcome,
    SequenceCounter, SequenceStamp,
};
use up_wire_native::{
    AccessBranch, AccessEvidence, AccessPath, AdmittedArrival, AdmittedExtent, ArrivalFrame,
    BorrowError, CallState, CallTenure, CopyMechanism, CopyPreparation, DeadlineBound,
    DeclarationCheck, EncodingEvidence, ExtentCeiling, FieldSpan, LayoutAgreement, LayoutEvidence,
    NativeLayout, NativeLease, NativeProfile, NativeWire, NativeWireError, PayloadPresence,
    PeerCompatibility, PendingCall, RegistryState, ResponseScreen, ReturnStatus, ReturnTiming,
    ScreenCheck, SharingMode, StagingBuffer, StorageKey, StorageReservation, TransmitPath,
    TransmitState, WaitPolicy, WireSetup, WriterEvidence, WriterExclusion, WriterRequirement,
};

#[repr(align(64))]
struct Aligned<const N: usize>([u8; N]);

const SENDER: DataId = DataId::new(0xd10b_aa8f);
const CLIENT: DataId = DataId::new(0x00aa_bbcc);
const VALUE_SPANS: [FieldSpan; 1] = [FieldSpan {
    offset: 0,
    size: 24,
}];
const DECLARED: [DataId; 1] = [SENDER];

/// A route for a 24-octet value aligned to 8, on a direct shared loan.
fn request(route: NativeProfile) -> Result<WireSetup<'static>, NativeWireError> {
    Ok(WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(24, 8)?,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans: if route == NativeProfile::Plain {
                None
            } else {
                Some(&VALUE_SPANS)
            },
        },
        encoding: EncodingEvidence {
            encoding_id: 0xf001,
            registry: RegistryState::Registered(0xf001),
        },
        access: AccessEvidence {
            path: AccessPath::Direct(PeerCompatibility {
                writer_level: Some(3),
                reader_level: 2,
                sharing: SharingMode::OneWay,
                service_level: 0,
            }),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        },
        declared_senders: &DECLARED,
    })
}

fn arrival_for_slice(
    buf: &[u8],
    payload_len: u64,
    presence: PayloadPresence,
    access_class: LoanAccessClass,
) -> Result<ArrivalFrame, NativeWireError> {
    let extent = u32::try_from(buf.len()).map_err(|_| NativeWireError::Storage)?;
    let init = u32::try_from(payload_len).map_err(|_| NativeWireError::Storage)?;
    ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: buf.as_ptr().addr(),
            payload_align: 8,
            extent,
            initialized_len: init,
            generation: 1,
            access_class,
        },
        payload_len,
        presence,
        0xf001,
        Some(WriterEvidence {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        }),
    )
}

fn idle_plain_screen() -> ScreenCheck {
    ScreenCheck::plain(WaitPolicy::Idle)
}

fn response_screen(stamp: SequenceStamp, commstatus: UStatusCode) -> ScreenCheck {
    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    let tenure = CallTenure {
        method: 0x8001,
        request_id: 42,
        generation: 1,
    };
    ScreenCheck::response(
        WaitPolicy::Bounded {
            operation: timely,
            ttl: Some(timely),
        },
        SENDER,
        ResponseScreen {
            call: PendingCall {
                tenure,
                route_method: 0x8001,
                state: CallState::Open,
                deadline: 100,
                reply: ReplyExpectation {
                    client_id: CLIENT,
                    sent_stamp: stamp,
                    outer_commstatus: commstatus,
                },
            },
            observed: tenure,
            response_created: None,
            response_ttl: None,
        },
    )
}

/// 1. Normal use: screen and admit a Plain arrival, lease its Value and return the credit.
#[test]
fn normal_use() -> Result<(), Box<dyn Error>> {
    let wire = NativeWire::setup(&request(NativeProfile::Plain)?)?;
    let payload = Aligned([0x5a; 24]);
    let frame = arrival_for_slice(
        &payload.0,
        24,
        PayloadPresence::Present,
        LoanAccessClass::Held,
    )?;
    assert_eq!(frame.exclusion(), WriterExclusion::Exclusive);
    let admitted = wire
        .screen(&frame, &idle_plain_screen())?
        .preflight(&payload.0)?;
    assert!(admitted.is_screened());
    assert_eq!(admitted.profile(), NativeProfile::Plain);
    assert_eq!(admitted.branch(), AccessBranch::Value);
    assert_eq!(admitted.plain_image(), Some(payload.0.as_slice()));
    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(lease.layout(), wire.layout());
    let returned = lease.release(ReturnTiming::Immediate);
    assert_eq!(returned.owner(), ReturnStatus::Returned);
    Ok(())
}

/// 2. Refusal, then a retry: valid 56-octet metadata with an image of another length or detached
///    storage address is refused, and the same pending arrival still accepts the right image.
#[test]
fn refusal_then_retry() -> Result<(), Box<dyn Error>> {
    let wire = NativeWire::setup(&request(NativeProfile::Topic)?)?;
    let storage = Aligned([0u8; 64]);
    let detached = Aligned([0u8; 64]);
    let frame = arrival_for_slice(
        &storage.0,
        56,
        PayloadPresence::Present,
        LoanAccessClass::Held,
    )?;
    let mut pending = wire.precopy(&frame)?;
    assert_eq!(pending.extent(), AdmittedExtent::Value);
    for wrong in [0, 32, 55, 57] {
        let (image, _) = storage.0.split_at(wrong);
        let (retry, error) = pending
            .postcopy(image)
            .err()
            .ok_or(NativeWireError::Length)?;
        assert_eq!(error, NativeWireError::Length);
        pending = retry;
        assert!(matches!(
            wire.preflight(&frame, image),
            Err(NativeWireError::Length)
        ));
    }
    // Same length from a detached unrelated buffer fails closed with Storage.
    let (retry, error) = pending
        .postcopy(&detached.0[..56])
        .err()
        .ok_or(NativeWireError::Storage)?;
    assert_eq!(error, NativeWireError::Storage);
    pending = retry;
    let (image, _) = storage.0.split_at(56);
    let admitted = pending.postcopy(image).map_err(|(_, err)| err)?;
    assert_eq!(admitted.image_len(), 56);
    // Protected arrivals expose no value view prior to Profile 1 verification.
    assert!(admitted.plain_image().is_none());
    Ok(())
}

/// 3. Another deployment: ceilings other than the v1 default, including zero.
#[test]
fn other_ceilings() {
    let outcome = |ceiling, size| -> Result<ExtentCeiling, NativeWireError> {
        let span = [FieldSpan { offset: 0, size }];
        let mut wanted = request(NativeProfile::Topic)?;
        wanted.ceiling = ceiling;
        wanted.value_layout.value = NativeLayout::new(size, 8)?;
        wanted.value_layout.spans = Some(&span);
        Ok(NativeWire::setup(&wanted)?.ceiling())
    };
    // E = 32 + 24 = 56.
    for (limit, admitted) in [(0, false), (55, false), (56, true), (57, true)] {
        let ceiling = ExtentCeiling::new(limit);
        let expected = if admitted {
            Ok(ceiling)
        } else {
            Err(NativeWireError::Extent)
        };
        assert_eq!(outcome(ceiling, 24), expected, "ceiling {limit}");
    }
    assert!(outcome(ExtentCeiling::V1, 8160).is_ok());
    assert_eq!(
        outcome(ExtentCeiling::V1, 8161),
        Err(NativeWireError::Extent)
    );
    assert!(outcome(ExtentCeiling::new(65_536), 8161).is_ok());
    assert!(outcome(ExtentCeiling::new(u32::MAX), u32::MAX - 32).is_ok());
    assert_eq!(
        outcome(ExtentCeiling::new(u32::MAX), u32::MAX - 31),
        Err(NativeWireError::Extent)
    );
    assert_eq!(
        ExtentCeiling::try_from_u64(0xffff_ffff),
        Ok(ExtentCeiling::new(u32::MAX))
    );
    assert_eq!(
        ExtentCeiling::try_from_u64(0x1_0000_0000),
        Err(NativeWireError::Extent)
    );
}

/// 4. Presence: a missing payload and an empty one are different arrivals.
#[test]
fn absent_is_not_empty() -> Result<(), NativeWireError> {
    let mut wanted = request(NativeProfile::Plain)?;
    wanted.value_layout.value = NativeLayout::new(0, 1)?;
    let wire = NativeWire::setup(&wanted)?;
    let buf = Aligned([0u8; 8]);
    let empty = arrival_for_slice(&buf.0, 0, PayloadPresence::Present, LoanAccessClass::Held)?;
    let absent = arrival_for_slice(&buf.0, 0, PayloadPresence::Absent, LoanAccessClass::Held)?;
    assert_eq!(
        wire.preflight(&empty, &buf.0[..0])?.branch(),
        AccessBranch::Value
    );
    assert!(matches!(
        wire.preflight(&absent, &buf.0[..0]),
        Err(NativeWireError::MissingPayload)
    ));
    Ok(())
}

/// 5. Downstream composition: `?` into another error type, leases keyed by storage identity, and
///    an admitted image returned from a helper without passing the transient ArrivalFrame back.
#[test]
fn downstream_composition() -> Result<(), Box<dyn Error>> {
    fn admit<'a, 'i>(
        wire: &'a NativeWire,
        buf: &'i [u8],
    ) -> Result<AdmittedArrival<'a, 'i>, Box<dyn Error>> {
        let frame = arrival_for_slice(buf, 24, PayloadPresence::Present, LoanAccessClass::Held)?;
        let screened = wire.screen(&frame, &idle_plain_screen())?;
        Ok(screened.preflight(buf)?)
    }
    fn owned(admitted: &AdmittedArrival<'_, '_>) -> Option<Vec<u8>> {
        admitted.plain_image().map(|s| s.to_vec())
    }
    let req_wire = NativeWire::setup(&request(NativeProfile::Request)?);
    assert!(req_wire.is_ok());
    let wire = NativeWire::setup(&request(NativeProfile::Plain)?)?;
    let image_a = Aligned([7u8; 24]);
    let image_b = Aligned([9u8; 24]);
    let mut held: BTreeMap<StorageKey, NativeLease> = BTreeMap::new();
    for buf in [&image_a.0, &image_b.0] {
        let admitted = admit(&wire, buf)?;
        assert_eq!(owned(&admitted), Some(buf.to_vec()));
        let key = admitted.key();
        let lease = NativeLease::issue_plain(admitted)?;
        assert!(held.insert(key, lease).is_none());
    }
    assert_eq!(held.len(), 2);
    // Zero payload_base is refused immediately at ArrivalFrame::from_lease_evidence.
    let zero_ev = LeaseEvidence {
        payload_base: 0,
        payload_align: 8,
        extent: 24,
        initialized_len: 24,
        generation: 1,
        access_class: LoanAccessClass::Held,
    };
    let refused =
        ArrivalFrame::from_lease_evidence(zero_ev, 24, PayloadPresence::Present, 0xf001, None);
    assert!(refused.is_err_and(|why| why.to_string().contains("storage")));
    // Unscreened geometry admission cannot bypass NativeWire::screen to obtain a lease.
    let frame_a = arrival_for_slice(
        &image_a.0,
        24,
        PayloadPresence::Present,
        LoanAccessClass::Held,
    )?;
    let unscreened = wire.preflight(&frame_a, &image_a.0)?;
    assert_eq!(
        NativeLease::issue_plain(unscreened),
        Err(BorrowError::Unscreened)
    );
    Ok(())
}

/// 6. Copy route: only metadata is judged before the private copy, an equal-extent bodyless
///    response is verified on its private copy, and a valid error response yields
///    `BorrowError::NonValueResponse` (never a `ProtectedLease`).
#[test]
fn private_copy_of_a_bodyless_response() -> Result<(), Box<dyn Error>> {
    let stamp = SequenceStamp::new(SequenceCounter::new(7)?, Incarnation::new(99)?);
    let outcome = ReplyOutcome::Failed(RefusalCode::from_code(UCode::NotFound).ok_or("code")?);
    let hdr = E2eProfile1::protect_reply_spans(
        &ReplyDescriptor {
            server_id: SENDER,
            client_id: CLIENT,
            sent_stamp: stamp,
            outcome,
        },
        &[],
        &[],
    )?;
    let shared = Aligned(*<&[u8; 48]>::try_from(hdr.as_bytes())?);
    let staged = StagingBuffer::stage(&shared.0).ok_or("48 octets")?;
    let mut private_dest = Aligned([0u8; 64]);
    private_dest.0[..48].copy_from_slice(staged.image());

    let mut wanted = request(NativeProfile::Response)?;
    wanted.value_layout.value = NativeLayout::new(0, 1)?;
    wanted.value_layout.spans = Some(&[]);
    wanted.access.path = AccessPath::PrivateCopy(CopyPreparation {
        destination: private_dest.0.as_ptr().addr() as u64,
        capacity: 64,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    });
    let wire = NativeWire::setup(&wanted)?;
    let frame = arrival_for_slice(
        &shared.0,
        48,
        PayloadPresence::Present,
        LoanAccessClass::SourceAccess,
    )?;
    let check = response_screen(stamp, UStatusCode::NOT_FOUND);
    let pending = wire.screen(&frame, &check)?.precopy()?;
    assert!(pending.is_screened());
    assert_eq!(pending.extent(), AdmittedExtent::EqualExtent);

    // Passing the racing source slice on a copy route is rejected by the address tie.
    let (pending, why) = pending
        .postcopy(&shared.0)
        .err()
        .ok_or("source slice accepted on copy route")?;
    assert_eq!(why, NativeWireError::Storage);

    let admitted = pending
        .postcopy(&private_dest.0[..48])
        .map_err(|(_, err)| err)?;
    assert_eq!(admitted.branch(), AccessBranch::HeaderOnly);
    assert_eq!(
        admitted.key().backing(),
        private_dest.0.as_ptr().addr() as u64
    );
    // Verified header-only error response refuses lease issuance and surfaces the verified outcome.
    assert_eq!(
        NativeLease::issue_protected(admitted),
        Err(BorrowError::NonValueResponse(outcome))
    );
    Ok(())
}

/// 7. Protected Topic, Request, and Response end-to-end issuance through ONE function.
#[test]
fn protected_lease_issuance_for_topic_request_and_response() -> Result<(), Box<dyn Error>> {
    let stamp = SequenceStamp::new(SequenceCounter::new(11)?, Incarnation::new(22)?);
    for route in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let wire = NativeWire::setup(&request(route)?)?;
        let hdr_len = usize::try_from(route.header_len())?;
        let outer_len = hdr_len + 24;
        let mut buf = Aligned([0u8; 96]);
        buf.0[hdr_len..outer_len].copy_from_slice(b"0123456789abcdefghijklmn");
        let hdr = match route {
            NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                SENDER,
                stamp,
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Request => E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                SENDER,
                stamp,
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Response => E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: SENDER,
                    client_id: CLIENT,
                    sent_stamp: stamp,
                    outcome: ReplyOutcome::Value,
                },
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Plain => return Err("unexpected plain".into()),
        };
        buf.0[..hdr_len].copy_from_slice(hdr.as_bytes());
        let frame = arrival_for_slice(
            &buf.0,
            u64::try_from(outer_len)?,
            PayloadPresence::Present,
            LoanAccessClass::Held,
        )?;
        let check = match route {
            NativeProfile::Response => response_screen(stamp, UStatusCode::OK),
            _ => ScreenCheck::ingress(WaitPolicy::Idle, SENDER),
        };
        let admitted = wire
            .screen(&frame, &check)?
            .preflight(&buf.0[..outer_len])?;
        assert!(admitted.plain_image().is_none());
        let protected = NativeLease::issue_protected(admitted)?;
        assert_eq!(protected.owner(), ReturnStatus::Held);
        assert_eq!(protected.data_id(), SENDER);
        assert_eq!(protected.stamp(), stamp);
        assert_eq!(protected.span(0), Some(&b"0123456789abcdefghijklmn"[..]));
        let released = protected.release(ReturnTiming::Immediate);
        assert_eq!(released.owner(), ReturnStatus::Returned);
    }
    Ok(())
}

/// 8. Transmit: grant, write and send, with a reason for every refusal.
#[test]
fn transmit_once() -> Result<(), Box<dyn Error>> {
    let wire = NativeWire::setup(&request(NativeProfile::Topic)?)?;
    let granted = TransmitState::Pending.grant(&wire, TransmitPath::ZeroCopy)?;
    let ready = granted.write_once(&wire, &[0; 56])?;
    assert_eq!(ready.transmit()?, TransmitState::Sent { copies: 0 });
    Ok(())
}
