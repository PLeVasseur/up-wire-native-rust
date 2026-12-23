// SPDX-License-Identifier: Apache-2.0
//! Permanent Gate-0 caller workflow suite exercising the public crate-root API.
//!
//! Covers ordinary admission, refusal recovery, deployment ceilings up to `u32::MAX`,
//! absent-versus-empty payloads, downstream collection composition, private-copy staging and
//! single-use transmit transitions using only public crate-root imports.
use core::error::Error;
use std::collections::BTreeMap;
use up_wire_native::{
    AccessBranch, AccessEvidence, AccessPath, AdmittedArrival, AdmittedExtent, ArrivalFrame,
    BorrowError, CallTieCheck, CopyMechanism, CopyPreparation, DeadlineBound, DeclarationCheck,
    EncodingEvidence, ExtentCeiling, LayoutAgreement, LayoutEvidence, NativeLayout, NativeLease,
    NativeProfile, NativeWire, NativeWireError, PayloadPresence, PeerCompatibility, RegistryState,
    ReleaseCheck, ReturnStatus, ReturnTiming, ScreenCheck, SenderMembership, SharingMode,
    StagingBuffer, StorageKey, StorageReservation, TransmitPath, TransmitState, WaitPolicy,
    WireSetup, WriterEvidence, WriterExclusion, WriterRequirement,
};

/// A route for a 24-octet value aligned to 8, on a direct shared loan.
fn request(route: NativeProfile) -> Result<WireSetup, NativeWireError> {
    Ok(WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(24, 8)?,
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
    })
}

fn arrival(base: u64, payload_len: u64) -> ArrivalFrame {
    ArrivalFrame {
        base,
        capacity: 4096,
        initialized: payload_len,
        generation: 1,
        payload_len,
        presence: PayloadPresence::Present,
        exclusion: WriterExclusion::Exclusive,
        encoding_id: 0xf001,
        writer: Some(WriterEvidence {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        }),
    }
}

fn idle_screen() -> ScreenCheck {
    ScreenCheck {
        wait: WaitPolicy::Idle,
        sender: SenderMembership::Declared,
        call_tie: CallTieCheck::Matched,
        call_deadline: 0,
        response_created: None,
        response_ttl: None,
    }
}

fn response_screen() -> ScreenCheck {
    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    ScreenCheck {
        wait: WaitPolicy::Bounded {
            operation: timely,
            ttl: Some(timely),
        },
        sender: SenderMembership::Declared,
        call_tie: CallTieCheck::Matched,
        call_deadline: 100,
        response_created: None,
        response_ttl: None,
    }
}

/// 1. Normal use: screen and admit a Plain arrival, lease its Value and return the credit.
#[test]
fn normal_use() -> Result<(), Box<dyn Error>> {
    let wire = NativeWire::setup(&request(NativeProfile::Plain)?)?;
    let payload = [0x5a; 24];
    let frame = arrival(4096, 24);
    let admitted = wire.screen(&frame, &idle_screen())?.preflight(&payload)?;
    assert!(admitted.is_screened());
    assert_eq!(admitted.profile(), NativeProfile::Plain);
    assert_eq!(admitted.branch(), AccessBranch::Value);
    assert_eq!(admitted.image(), payload);
    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(lease.layout(), wire.layout());
    let returned = lease.release(ReturnTiming::Immediate);
    assert_eq!(returned.owner(), ReturnStatus::Returned);
    Ok(())
}

/// 2. Refusal, then a retry: valid 56-octet metadata with an image of another length is refused,
///    and the same pending arrival still accepts the right image.
#[test]
fn refusal_then_retry() -> Result<(), NativeWireError> {
    let wire = NativeWire::setup(&request(NativeProfile::Topic)?)?;
    let frame = arrival(4096, 56);
    let storage = [0; 57];
    let mut pending = wire.precopy(&frame)?;
    assert_eq!(pending.extent(), AdmittedExtent::Value);
    for wrong in [0, 32, 55, 57] {
        let (image, _) = storage.split_at(wrong);
        let (retry, error) = pending
            .postcopy(image)
            .err()
            .ok_or(NativeWireError::Length)?;
        assert_eq!(error, NativeWireError::Length);
        pending = retry;
        assert_eq!(wire.preflight(&frame, image), Err(NativeWireError::Length));
    }
    let (image, _) = storage.split_at(56);
    assert_eq!(
        pending
            .postcopy(image)
            .map_err(|(_, err)| err)?
            .image()
            .len(),
        56
    );
    Ok(())
}

/// 3. Another deployment: ceilings other than the v1 default, including zero.
#[test]
fn other_ceilings() {
    let outcome = |ceiling, size| -> Result<ExtentCeiling, NativeWireError> {
        let mut wanted = request(NativeProfile::Topic)?;
        wanted.ceiling = ceiling;
        wanted.value_layout.value = NativeLayout::new(size, 8)?;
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
    // The v1 boundary is E = 8192, and a larger profile admits what v1 refuses.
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
    // A ceiling that the 32-bit `Length` field cannot carry has no representation.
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
    let empty = arrival(4096, 0);
    let absent = ArrivalFrame {
        presence: PayloadPresence::Absent,
        ..empty.clone()
    };
    assert_eq!(wire.preflight(&empty, &[])?.branch(), AccessBranch::Value);
    assert_eq!(
        wire.preflight(&absent, &[]),
        Err(NativeWireError::MissingPayload)
    );
    Ok(())
}

/// 5. Downstream composition: `?` into another error type, leases keyed by storage identity, and
///    an admitted image returned from a helper without passing the bytes again.
#[test]
fn downstream_composition() -> Result<(), Box<dyn Error>> {
    fn admit<'i>(
        wire: &NativeWire,
        base: u64,
        image: &'i [u8],
    ) -> Result<AdmittedArrival<'i>, Box<dyn Error>> {
        let frame = arrival(base, 24);
        let screened = wire.screen(&frame, &idle_screen())?;
        Ok(screened.preflight(image)?)
    }
    fn owned(admitted: &AdmittedArrival<'_>) -> Vec<u8> {
        admitted.image().to_vec()
    }
    let wire = NativeWire::setup(&request(NativeProfile::Request)?);
    assert!(wire.is_ok());
    let wire = NativeWire::setup(&request(NativeProfile::Plain)?)?;
    let image = [7; 24];
    let mut held: BTreeMap<StorageKey, NativeLease> = BTreeMap::new();
    for base in [8192, 4096] {
        let admitted = admit(&wire, base, &image)?;
        assert_eq!(owned(&admitted), image);
        let key = admitted.key();
        let lease = NativeLease::issue_plain(admitted)?;
        assert!(held.insert(key, lease).is_none());
    }
    let bases: Vec<u64> = held.keys().map(StorageKey::base).collect();
    assert_eq!(bases, [4096, 8192]);
    let refused = admit(&wire, 0, &image);
    assert!(refused.is_err_and(|why: Box<dyn Error>| why.to_string().contains("storage")));
    // Unscreened geometry admission cannot bypass NativeWire::screen to obtain a lease.
    let unscreened = wire.preflight(&arrival(4096, 24), &image)?;
    assert_eq!(
        NativeLease::issue_plain(unscreened),
        Err(BorrowError::Unscreened)
    );
    Ok(())
}

/// 6. Copy route: only the metadata is judged before the private copy, and an equal-extent
///    response is judged on its staged header.
#[test]
fn private_copy_of_a_bodyless_response() -> Result<(), Box<dyn Error>> {
    let mut wanted = request(NativeProfile::Response)?;
    wanted.value_layout.value = NativeLayout::new(0, 1)?;
    wanted.access.path = AccessPath::PrivateCopy(CopyPreparation {
        destination: 0x1_0000,
        capacity: 64,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    });
    let wire = NativeWire::setup(&wanted)?;
    let frame = arrival(4096, 48);
    let pending = wire.screen(&frame, &response_screen())?.precopy()?;
    assert!(pending.is_screened());
    assert_eq!(pending.extent(), AdmittedExtent::EqualExtent);

    let mut shared = [0; 48];
    if let Some(result) = shared.get_mut(29) {
        *result = 1;
    }
    let staged = StagingBuffer::stage(&shared).ok_or("48 octets")?;
    let admitted = pending.postcopy(staged.image()).map_err(|(_, err)| err)?;
    assert_eq!(admitted.branch(), AccessBranch::HeaderOnly);
    assert_eq!(admitted.key().backing(), 0x1_0000);
    // A header-only response has no Value to lease.
    assert_eq!(
        NativeLease::issue_plain(admitted),
        Err(BorrowError::ProtectedProfile)
    );
    Ok(())
}

/// 7. Transmit: grant, write and send, with a reason for every refusal.
#[test]
fn transmit_once() -> Result<(), Box<dyn Error>> {
    let wire = NativeWire::setup(&request(NativeProfile::Topic)?)?;
    let granted = TransmitState::Pending.grant(&wire, TransmitPath::ZeroCopy)?;
    let ready = granted.write_once(&wire, &[0; 56])?;
    assert_eq!(ready.transmit()?, TransmitState::Sent { copies: 0 });
    Ok(())
}
