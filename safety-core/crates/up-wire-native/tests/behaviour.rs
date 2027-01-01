// SPDX-License-Identifier: Apache-2.0
//! Behaviour of each module through the public API. `verification/elf/smoke.rs` runs the same
//! vectors on the emulated targets.
use core::error::Error;
use up_wire_native::*;

type TestResult = Result<(), Box<dyn Error>>;

fn layout(size: u32, alignment: u32) -> Result<NativeLayout, NativeWireError> {
    NativeLayout::new(size, alignment)
}

fn peer() -> PeerCompatibility {
    PeerCompatibility {
        writer_level: Some(3),
        reader_level: 2,
        sharing: SharingMode::OneWay,
        service_level: 0,
    }
}

fn setup(profile: NativeProfile, size: u32, alignment: u32) -> Result<WireSetup, NativeWireError> {
    Ok(WireSetup {
        route: profile,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout(size, alignment)?,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: ReleaseCheck::Complete,
        },
        encoding: EncodingEvidence {
            encoding_id: 0xf001,
            registry: RegistryState::Registered(0xf001),
        },
        access: AccessEvidence {
            path: AccessPath::Direct(peer()),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        },
    })
}

fn set(header: &mut [u8; 48], index: usize, octet: u8) {
    if let Some(slot) = header.get_mut(index) {
        *slot = octet;
    }
}

fn frame(len: u64, base: u64) -> ArrivalFrame {
    ArrivalFrame {
        base,
        capacity: 4096,
        initialized: 4096,
        generation: 1,
        payload_len: len,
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

#[test]
fn layout_offsets_extents_and_widths() -> TestResult {
    let l = layout(24, 8)?;
    assert_eq!(l.value_offset(0), 0);
    assert_eq!(l.value_offset(32), 32);
    assert_eq!(l.value_offset(33), 40);
    assert_eq!(l.extent(48).outer_len(), 72);
    assert_eq!(l.extent(48), l.extent(48));
    assert!(!l.extent(48).exceeds_ceiling(ExtentCeiling::V1));
    assert!(layout(8200, 4)?
        .extent(32)
        .exceeds_ceiling(ExtentCeiling::V1));
    assert_eq!(NativeLayout::new(4, 0), Err(NativeWireError::Layout));
    assert_eq!(ScalarKind::F64.width(), 8);
    assert_eq!(ScalarKind::I16.width(), 2);
    let ok = [
        FieldSpan { offset: 0, size: 4 },
        FieldSpan {
            offset: 8,
            size: 16,
        },
    ];
    let touching = [
        FieldSpan { offset: 0, size: 4 },
        FieldSpan { offset: 4, size: 4 },
    ];
    let empty = [FieldSpan { offset: 0, size: 0 }];
    assert!(l.spans_ordered(&ok));
    assert!(!l.spans_ordered(&touching));
    assert!(!l.spans_ordered(&empty));
    assert!(l.spans_ordered(&[]));
    Ok(())
}

#[test]
fn setup_precedence_and_admission() -> TestResult {
    let wire = NativeWire::setup(&setup(NativeProfile::Topic, 24, 8)?);
    assert!(wire.is_ok());
    let mut bad = setup(NativeProfile::Topic, 24, 8)?;
    bad.value_layout.agreement = LayoutAgreement::Divergent;
    bad.value_layout.release = ReleaseCheck::Missing;
    assert!(matches!(
        NativeWire::setup(&bad),
        Err(NativeWireError::Layout)
    ));
    bad = setup(NativeProfile::Topic, 9000, 8)?;
    assert!(matches!(
        NativeWire::setup(&bad),
        Err(NativeWireError::Extent)
    ));
    bad = setup(NativeProfile::Topic, 24, 8)?;
    bad.value_layout.release = ReleaseCheck::Inconsistent;
    assert!(matches!(
        NativeWire::setup(&bad),
        Err(NativeWireError::Spans)
    ));
    bad = setup(NativeProfile::Plain, 24, 8)?;
    bad.value_layout.release = ReleaseCheck::Missing;
    assert!(NativeWire::setup(&bad).is_ok());
    bad = setup(NativeProfile::Request, 24, 8)?;
    bad.encoding.registry = RegistryState::Unselected;
    assert!(matches!(
        NativeWire::setup(&bad),
        Err(NativeWireError::Identifier)
    ));
    let wire = wire?;
    assert_eq!(
        wire.precopy(&frame(56, 64)).map(|p| p.extent()),
        Ok(AdmittedExtent::Value)
    );
    assert_eq!(
        wire.precopy(&frame(55, 64)).map(|p| p.extent()),
        Err(NativeWireError::Length)
    );
    assert_eq!(
        wire.precopy(&frame(56, 0)).map(|p| p.extent()),
        Err(NativeWireError::Storage)
    );
    assert_eq!(
        wire.precopy(&frame(56, 68)).map(|p| p.extent()),
        Err(NativeWireError::Storage)
    );
    let mut alien = frame(56, 64);
    alien.writer = None;
    assert_eq!(
        wire.precopy(&alien).map(|p| p.extent()),
        Err(NativeWireError::Writer)
    );
    assert!(
        wire.preflight(&frame(56, 64), &[0; 56]).map(|a| a.branch()) == Ok(AccessBranch::Value)
    );
    Ok(())
}

#[test]
fn encoding_identifier_boundaries() -> TestResult {
    let mut request = setup(NativeProfile::Plain, 24, 8)?;
    request.encoding.registry = RegistryState::Unselected;
    for (encoding_id, accepted) in [
        (0, true),
        (1, false),
        (0xefff, false),
        (0xf000, true),
        (0xfffe, true),
        (0xffff, false),
    ] {
        request.encoding.encoding_id = encoding_id;
        let outcome = NativeWire::setup(&request).map(|wire| wire.encoding_id());
        let expected = if accepted {
            Ok(encoding_id)
        } else {
            Err(NativeWireError::Identifier)
        };
        assert_eq!(outcome, expected);
    }
    // A protected route needs the registry to select exactly the agreed identifier
    // within the private-use range `0xf000..=0xfffe`.
    request.route = NativeProfile::Topic;
    request.encoding = EncodingEvidence {
        encoding_id: 0xf001,
        registry: RegistryState::Registered(0xf002),
    };
    assert_eq!(
        NativeWire::setup(&request),
        Err(NativeWireError::Identifier)
    );
    for route in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let mut protected = setup(route, 24, 8)?;
        for (encoding_id, accepted) in [
            (0, false),
            (1, false),
            (0xefff, false),
            (0xf000, true),
            (0xfffe, true),
            (0xffff, false),
        ] {
            protected.encoding = EncodingEvidence {
                encoding_id,
                registry: RegistryState::Registered(encoding_id),
            };
            let outcome = NativeWire::setup(&protected).map(|wire| wire.encoding_id());
            let expected = if accepted {
                Ok(encoding_id)
            } else {
                Err(NativeWireError::Identifier)
            };
            assert_eq!(outcome, expected);
        }

        // Protected `0xffff` fails with `Identifier` before `Spans` and never yields a grant.
        let mut missing_release = setup(route, 24, 8)?;
        missing_release.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        missing_release.value_layout.release = ReleaseCheck::Missing;
        let setup_outcome = NativeWire::setup(&missing_release);
        assert_eq!(setup_outcome, Err(NativeWireError::Identifier));
        assert!(setup_outcome
            .map(|wire| TransmitState::Pending.grant(&wire, TransmitPath::ZeroCopy))
            .is_err());

        // Combined oversize (`size = 8192`) + matching protected `0xffff` fails with `Identifier`
        // before `Extent` (and before `Spans`).
        let mut oversize = setup(route, 8192, 8)?;
        oversize.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        oversize.value_layout.release = ReleaseCheck::Missing;
        assert_eq!(
            NativeWire::setup(&oversize),
            Err(NativeWireError::Identifier)
        );
    }
    Ok(())
}

#[test]
fn matching_registered_identifier_exhaustive_sweep() -> TestResult {
    // Under Miri, 262,144 calls to the 64-step division-free remainder loop exceed interactive
    // runtime across 4 targets; exercise every boundary neighborhood under Miri while native and
    // MSRV test suites run the full 0..=u16::MAX sweep.
    #[cfg(not(miri))]
    let expected_counts = [
        (NativeProfile::Plain, 4_096usize),
        (NativeProfile::Topic, 4_095usize),
        (NativeProfile::Request, 4_095usize),
        (NativeProfile::Response, 4_095usize),
    ];
    #[cfg(miri)]
    let expected_counts = [
        (NativeProfile::Plain, 6usize),
        (NativeProfile::Topic, 5usize),
        (NativeProfile::Request, 5usize),
        (NativeProfile::Response, 5usize),
    ];
    for (route, expected_accepted) in expected_counts {
        let mut request = setup(route, 24, 8)?;
        let mut accepted = 0usize;
        #[cfg(not(miri))]
        let ids = 0u16..=u16::MAX;
        #[cfg(miri)]
        let ids: [u16; 16] = [
            0, 1, 2, 0x1234, 0xdfff, 0xe000, 0xeffe, 0xefff, 0xf000, 0xf001, 0xf800, 0xfffd,
            0xfffe, 0xffff, 0x7fff, 0x8000,
        ];
        for id in ids {
            request.encoding = EncodingEvidence {
                encoding_id: id,
                registry: RegistryState::Registered(id),
            };
            let should_accept =
                (0xf000..=0xfffe).contains(&id) || (route == NativeProfile::Plain && id == 0);
            match NativeWire::setup(&request) {
                Ok(wire) => {
                    assert!(should_accept);
                    assert_eq!(wire.encoding_id(), id);
                    accepted += 1;
                }
                Err(why) => {
                    assert!(!should_accept);
                    assert_eq!(why, NativeWireError::Identifier);
                }
            }
        }
        assert_eq!(accepted, expected_accepted);
    }
    Ok(())
}

#[test]
fn response_branches_and_staging() -> TestResult {
    let reply = NativeWire::setup(&setup(NativeProfile::Response, 0, 1)?)?;
    let mut header = [0u8; 48];
    assert_eq!(
        reply.precopy(&frame(48, 64)).map(|p| p.extent()),
        Ok(AdmittedExtent::EqualExtent)
    );
    assert_eq!(
        reply.preflight(&frame(48, 64), &header).map(|a| a.branch()),
        Ok(AccessBranch::Value)
    );
    set(&mut header, 29, 1);
    set(&mut header, 31, 3);
    assert_eq!(
        AdmittedExtent::EqualExtent.branch(&header),
        Ok(AccessBranch::HeaderOnly)
    );
    let staged = StagingBuffer::stage(&header).ok_or("staging or lease refused")?;
    assert_eq!(staged.select_branch(), AccessBranch::HeaderOnly);
    assert_eq!(staged.image().len(), 48);
    assert!(StagingBuffer::stage(&[0; 47]).is_none());
    assert_eq!(
        NativeProfile::select_response(48, &header),
        Some(AccessBranch::HeaderOnly)
    );
    assert!(NativeProfile::select_response(72, &[0; 72]) == Some(AccessBranch::Value));
    assert!(NativeProfile::select_response(72, &[0; 60]).is_none());
    let l = layout(24, 8)?;
    assert_eq!(
        NativeProfile::Response.admitted_extent(&l, 48),
        Some(AdmittedExtent::HeaderOnly)
    );
    assert_eq!(
        NativeProfile::Response.admitted_extent(&l, 72),
        Some(AdmittedExtent::Value)
    );
    assert!(NativeProfile::Topic.admitted_extent(&l, 48).is_none());
    assert!(NativeProfile::Topic.select(&l, &[0; 56]) == Some(AccessBranch::Value));
    assert!(VerifiedShape::ResponseValue.exposes_value());
    assert!(!VerifiedShape::FinalControl.exposes_value());
    let plan = CopyPlan::record(Some(AdmittedExtent::EqualExtent), Some(48));
    assert_eq!(
        (plan.staged_header_bytes(), plan.copied_payload_bytes()),
        (Some(48), None)
    );
    let plan = CopyPlan::record(Some(AdmittedExtent::Value), Some(72));
    assert_eq!(
        (plan.staged_header_bytes(), plan.copied_payload_bytes()),
        (None, Some(72))
    );
    Ok(())
}

#[test]
fn deadlines_progress_and_owners() {
    let on_time = DeadlineBound {
        limit: 10,
        observed: Some(10),
    };
    let late = DeadlineBound {
        limit: 10,
        observed: Some(11),
    };
    let blind = DeadlineBound {
        limit: 10,
        observed: None,
    };
    let live = WaitPolicy::Bounded {
        operation: on_time,
        ttl: Some(on_time),
    };
    let dead = WaitPolicy::Bounded {
        operation: on_time,
        ttl: Some(late),
    };
    assert!(on_time.is_timely() && !late.is_timely() && !blind.is_timely());
    assert!(live.is_live() && !dead.is_live() && WaitPolicy::Idle.is_live());
    assert_eq!(live.advance(WaitSignal::Accepted), WaitProgress::Success);
    assert_eq!(dead.advance(WaitSignal::Accepted), WaitProgress::Expired);
    assert_eq!(live.advance(WaitSignal::Shutdown), WaitProgress::Pending);
    assert_eq!(
        WaitPolicy::Idle.advance(WaitSignal::Shutdown),
        WaitProgress::Cancelled
    );
    assert_eq!(
        WaitProgress::Success.settle(&live, WaitSignal::Cancel),
        WaitProgress::Success
    );
    assert_eq!(
        WaitProgress::Pending.settle_nested(&live, WaitProgress::Expired),
        WaitProgress::Failed
    );
    assert_eq!(
        WaitProgress::Pending.settle_nested(&live, WaitProgress::Cancelled),
        WaitProgress::Cancelled
    );
    assert!(WaitProgress::ReportedLoss.is_failed() && !WaitProgress::Expired.is_failed());
    assert_eq!(live.wall_reading(), Some(10));
    assert!(NativeProfile::Response.event_ok(&live));
    assert!(!NativeProfile::Response.event_ok(&WaitPolicy::Idle));
    assert!(NativeProfile::Topic.event_ok(&WaitPolicy::Idle));
    assert_eq!(
        ReturnStatus::Held.release(ReturnTiming::Later),
        ReturnStatus::Deferred
    );
    assert_eq!(
        ReturnStatus::Deferred.release(ReturnTiming::Immediate),
        ReturnStatus::Returned
    );
    assert_eq!(
        ReturnStatus::Returned.release(ReturnTiming::Later),
        ReturnStatus::Returned
    );
}

fn screen_for(profile: NativeProfile) -> ScreenCheck {
    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    ScreenCheck {
        wait: match profile {
            NativeProfile::Response => WaitPolicy::Bounded {
                operation: timely,
                ttl: Some(timely),
            },
            _ => WaitPolicy::Idle,
        },
        sender: SenderMembership::Declared,
        call_tie: CallTieCheck::Matched,
        call_deadline: 100,
        response_created: None,
        response_ttl: None,
    }
}

#[test]
fn leases_paths_and_transmit() -> TestResult {
    let wire = NativeWire::setup(&setup(NativeProfile::Plain, 24, 8)?)?;
    let arrival_frame = frame(24, 64);
    let arrival = wire
        .screen(&arrival_frame, &screen_for(NativeProfile::Plain))?
        .preflight(&[0; 24])?;
    let lease = NativeLease::issue_plain(arrival)?;
    assert_eq!(lease.owner(), ReturnStatus::Held);
    assert!(lease.key() == StorageKey::for_frame(&frame(24, 64), &wire.access()));
    assert_eq!(
        (
            lease.key().base(),
            lease.key().generation(),
            lease.key().backing()
        ),
        (64, 1, 64)
    );
    assert!(lease.layout() == layout(24, 8)? && lease.header_len() == 0);
    let lease = lease.release(ReturnTiming::Immediate);
    assert_eq!(lease.owner(), ReturnStatus::Returned);
    let wire = NativeWire::setup(&setup(NativeProfile::Topic, 24, 8)?)?;
    let copy = CopyPreparation {
        destination: 8192,
        capacity: 128,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    let service = Some(CopyService {
        reader_level: 2,
        service_level: 2,
    });
    assert!(copy.is_eligible(&wire.layout(), 32, service));
    assert!(copy.permits(&wire.layout(), &frame(56, 64), service));
    assert!(!copy.permits(&wire.layout(), &frame(56, 8192), service));
    let path = AccessPath::PrivateCopy(copy);
    assert_eq!(path.judged_address(&frame(56, 64)), 8192);
    assert!(DirectAccessCheck {
        peer: peer(),
        exclusion: WriterExclusion::Exclusive
    }
    .permits());
    assert!(!DirectAccessCheck {
        peer: peer(),
        exclusion: WriterExclusion::Shared
    }
    .permits());
    let forward = TransmitPath::Forwarding {
        address: 64,
        alignment: 16,
        mechanism: CopyMechanism::RaceFree,
    };
    assert!(forward.forwarding_ok(&wire.layout(), 32));
    let granted = TransmitState::Pending.grant(&wire, forward)?;
    let ready = granted.write_once(&wire, &[0; 56])?;
    assert!(granted.write_once(&wire, &[0; 55]) == Err(TransmitError::Length));
    assert!(matches!(
        ready.transmit(),
        Ok(TransmitState::Sent { copies: 1 })
    ));
    assert!(matches!(ready.abandon(), Ok(TransmitState::Returned)));
    assert_eq!(
        TransmitState::Returned.abandon(),
        Err(TransmitError::WrongPhase)
    );
    let reply = NativeWire::setup(&setup(NativeProfile::Response, 24, 8)?)?;
    let mut bodyless = [0u8; 48];
    set(&mut bodyless, 7, 48);
    set(&mut bodyless, 28, 3);
    set(&mut bodyless, 29, 1);
    set(&mut bodyless, 31, 4);
    let slot = TransmitState::Pending.grant(&reply, TransmitPath::Owned)?;
    assert!(matches!(
        slot.write_once(&reply, &bodyless),
        Ok(TransmitState::Initialized {
            branch: AccessBranch::HeaderOnly,
            written: 48,
            ..
        })
    ));
    Ok(())
}

#[test]
fn protected_screen_and_lease_authorization() -> TestResult {
    // Protected route boundary: checked 0xf000 route, size/alignment 8/8, base 192, exclusive direct
    // access, matching writer, packet ID 0xffff, all-zero image of length H + 8.
    let img8 = [0u8; 8];
    let img40 = [0u8; 40];
    let img56 = [0u8; 56];
    let profiles: [(NativeProfile, &[u8]); 4] = [
        (NativeProfile::Plain, &img8),
        (NativeProfile::Topic, &img40),
        (NativeProfile::Request, &img56),
        (NativeProfile::Response, &img56),
    ];
    for (route, image) in profiles {
        let mut req = setup(route, 8, 8)?;
        req.encoding = EncodingEvidence {
            encoding_id: 0xf000,
            registry: RegistryState::Registered(0xf000),
        };
        let wire = NativeWire::setup(&req)?;
        let len = u64::try_from(image.len())?;
        let mut bad_enc = frame(len, 192);
        bad_enc.encoding_id = 0xffff;
        let check = screen_for(route);

        if route == NativeProfile::Plain {
            // Plain checks presence and encoding inside precopy once.
            assert_eq!(
                wire.preflight(&bad_enc, image),
                Err(NativeWireError::Encoding)
            );
            assert_eq!(
                wire.screen(&bad_enc, &check)?.preflight(image),
                Err(NativeWireError::Encoding)
            );
        } else {
            // Protected precopy preserves the single common identifier screen (does not recheck ID),
            // but unscreened preflight can NEVER authorize a NativeLease.
            let unscreened = wire.preflight(&bad_enc, image)?;
            assert!(!unscreened.is_screened());
            assert_eq!(
                NativeLease::issue_plain(unscreened),
                Err(BorrowError::Unscreened)
            );
            // Common screen rejects mismatched packet ID 0xffff -> never Held.
            assert_eq!(wire.screen(&bad_enc, &check), Err(BorrowError::Unprotected));
            // Common screen rejects absent payload -> never Held.
            let mut absent = frame(len, 192);
            absent.encoding_id = 0xf000;
            absent.presence = PayloadPresence::Absent;
            assert_eq!(wire.screen(&absent, &check), Err(BorrowError::Unprotected));
            // Empty / undeclared sender membership -> Membership before Unprotected.
            let mut non_member = check.clone();
            non_member.sender = SenderMembership::Undeclared;
            assert_eq!(
                wire.screen(&bad_enc, &non_member),
                Err(BorrowError::Membership)
            );
        }

        // Matching sender and encoding permit admission for all four profiles.
        let mut good = frame(len, 192);
        good.encoding_id = 0xf000;
        let admitted = wire.screen(&good, &check)?.preflight(image)?;
        assert!(admitted.is_screened());
        assert_eq!(admitted.profile(), route);
        let issued = NativeLease::issue_plain(admitted);
        if route == NativeProfile::Plain {
            let lease = issued?;
            assert_eq!(lease.owner(), ReturnStatus::Held);
            assert_eq!(lease.header_len(), 0);
        } else {
            assert_eq!(issued, Err(BorrowError::ProtectedProfile));
        }
    }

    // Response common-gate precedence: Tie > Membership > Clock > Deadline > ResponseAge > Operation > Unprotected.
    let mut req = setup(NativeProfile::Response, 8, 8)?;
    req.encoding = EncodingEvidence {
        encoding_id: 0xf000,
        registry: RegistryState::Registered(0xf000),
    };
    let reply = NativeWire::setup(&req)?;
    let mut bad_frame = frame(56, 192);
    bad_frame.encoding_id = 0xffff;
    let mut check = ScreenCheck {
        wait: WaitPolicy::Bounded {
            operation: DeadlineBound {
                limit: 10,
                observed: Some(11),
            },
            ttl: Some(DeadlineBound {
                limit: 100,
                observed: None,
            }),
        },
        sender: SenderMembership::Undeclared,
        call_tie: CallTieCheck::Unmatched,
        call_deadline: 100,
        response_created: None,
        response_ttl: Some(10),
    };
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Tie));
    check.call_tie = CallTieCheck::Matched;
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::Membership)
    );
    check.sender = SenderMembership::Declared;
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Clock));
    check.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 10,
            observed: Some(11),
        },
        ttl: Some(DeadlineBound {
            limit: 100,
            observed: Some(101),
        }),
    };
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Deadline));
    check.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 10,
            observed: Some(11),
        },
        ttl: Some(DeadlineBound {
            limit: 100,
            observed: Some(50),
        }),
    };
    // Positive TTL with missing created fails closed as ResponseAge.
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::ResponseAge)
    );
    // Overflow-safe u64::MAX check: created = u64::MAX, ttl = 10, now = u64::MAX is NOT aged.
    check.call_deadline = u64::MAX;
    check.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 10,
            observed: Some(11),
        },
        ttl: Some(DeadlineBound {
            limit: u64::MAX,
            observed: Some(u64::MAX),
        }),
    };
    check.response_created = Some(u64::MAX);
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::Operation)
    );
    check.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 10,
            observed: Some(10),
        },
        ttl: Some(DeadlineBound {
            limit: u64::MAX,
            observed: Some(u64::MAX),
        }),
    };
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::Unprotected)
    );
    // Header-only protected admissions also require the verifier.
    let mut good_hdr = frame(48, 192);
    good_hdr.encoding_id = 0xf000;
    let admitted_hdr = reply.screen(&good_hdr, &check)?.preflight(&[0u8; 48])?;
    assert_eq!(admitted_hdr.branch(), AccessBranch::HeaderOnly);
    assert_eq!(
        NativeLease::issue_plain(admitted_hdr),
        Err(BorrowError::ProtectedProfile)
    );
    Ok(())
}

#[test]
fn screened_retry_then_single_plain_lease() -> TestResult {
    let wire = NativeWire::setup(&setup(NativeProfile::Plain, 24, 8)?)?;
    let f = frame(24, 8256);
    let pending = wire
        .screen(&f, &screen_for(NativeProfile::Plain))?
        .precopy()?;
    let (retry, why) = pending
        .postcopy(&[0; 23])
        .err()
        .ok_or("short image admitted")?;
    assert_eq!(why, NativeWireError::Length);
    assert!(retry.is_screened());
    let image = [42; 24];
    let admitted = retry.postcopy(&image).map_err(|(_, why)| why)?;
    assert!(core::ptr::eq(admitted.image(), &image));
    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(lease.owner(), ReturnStatus::Held);
    assert_eq!(lease.key(), StorageKey::for_frame(&f, &wire.access()));
    Ok(())
}

#[test]
fn equal_extent_writer_retry_selects_header_only() -> TestResult {
    let wire = NativeWire::setup(&setup(NativeProfile::Response, 0, 1)?)?;
    let mut f = frame(48, 4096);
    f.writer = None;
    let pending = wire
        .screen(&f, &screen_for(NativeProfile::Response))?
        .precopy()?;
    let (retry, why) = pending
        .postcopy(&[0; 48])
        .err()
        .ok_or("missing writer admitted")?;
    assert_eq!(why, NativeWireError::Writer);
    assert!(retry.is_screened());
    let mut header = [0; 48];
    set(&mut header, 29, 1);
    let admitted = retry.postcopy(&header).map_err(|(_, why)| why)?;
    assert_eq!(admitted.branch(), AccessBranch::HeaderOnly);
    assert_eq!(
        NativeLease::issue_plain(admitted),
        Err(BorrowError::ProtectedProfile)
    );
    Ok(())
}

// The full wire spec accepts A and refuses B. Without a verifier input, the safety core
// cannot issue a protected lease for either of these equal-length arrivals.
#[test]
fn topic_equal_length_images_cannot_share_authority() -> TestResult {
    let mut req = setup(NativeProfile::Topic, 24, 16)?;
    req.encoding = EncodingEvidence {
        encoding_id: 0xfffe,
        registry: RegistryState::Registered(0xfffe),
    };
    let wire = NativeWire::setup(&req)?;
    let mut f = frame(56, 8256);
    f.capacity = 64;
    f.initialized = 56;
    f.generation = 17;
    f.encoding_id = 0xfffe;
    let a = [
        0xd1, 0x0b, 0xaa, 0x8f, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4e,
        0x58, 0x67, 0xe8, 0xcb, 0x37, 0x6e, 0x7d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut b = a;
    *b.get_mut(7).ok_or("length field")? = 55;
    for image in [&a, &b] {
        let pending = wire
            .screen(&f, &screen_for(NativeProfile::Topic))?
            .precopy()?;
        let (retry, why) = pending
            .postcopy(&[0; 55])
            .err()
            .ok_or("short image admitted")?;
        assert_eq!(why, NativeWireError::Length);
        let admitted = retry.postcopy(image).map_err(|(_, why)| why)?;
        assert!(core::ptr::eq(admitted.image(), image));
        assert_eq!(admitted.key(), StorageKey::for_frame(&f, &wire.access()));
        assert_eq!(
            NativeLease::issue_plain(admitted),
            Err(BorrowError::ProtectedProfile)
        );
    }
    Ok(())
}

// Each completed private copy requires its own screen. Restoring the CRC
// cannot revive a consumed pending arrival.
#[test]
fn private_copy_retry_and_replacement() -> TestResult {
    let mut req = setup(NativeProfile::Topic, 0, 16)?;
    req.encoding = EncodingEvidence {
        encoding_id: 62606,
        registry: RegistryState::Registered(62606),
    };
    req.access = AccessEvidence {
        path: AccessPath::PrivateCopy(CopyPreparation {
            destination: 8192,
            capacity: 16384,
            reservation: StorageReservation::Reserved,
            mechanism: CopyMechanism::RaceFree,
        }),
        copy_service: Some(CopyService {
            reader_level: 2,
            service_level: 2,
        }),
    };
    req.writer = WriterRequirement {
        fingerprint: 4598551412536143264,
        generation: 0,
        selector: Some(2),
    };
    let wire = NativeWire::setup(&req)?;
    let mut f = frame(32, 18446744073709551552);
    f.capacity = 61;
    f.initialized = 32;
    f.generation = 7;
    f.encoding_id = 62606;
    f.writer = Some(WriterEvidence {
        fingerprint: 4598551412536143264,
        generation: 0,
        selector: Some(2),
    });
    let valid = [
        0xd1, 0x0b, 0xaa, 0x8f, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xec,
        0x30, 0x15, 0x23, 0x16, 0x94, 0xd5, 0x01,
    ];
    let mut corrupt = valid;
    *corrupt.get_mut(24).ok_or("CRC field")? ^= 1;
    let mut check = screen_for(NativeProfile::Response);
    check.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 100,
            observed: Some(50),
        },
        ttl: Some(DeadlineBound {
            limit: 100,
            observed: Some(50),
        }),
    };
    for image in [&corrupt, &valid] {
        let pending = wire.screen(&f, &check)?.precopy()?;
        let (retry, why) = pending
            .postcopy(&[0; 31])
            .err()
            .ok_or("short copy admitted")?;
        assert_eq!(why, NativeWireError::Length);
        let admitted = retry.postcopy(image).map_err(|(_, why)| why)?;
        assert!(admitted.is_screened());
        let key = admitted.key();
        assert_eq!(
            (key.base(), key.generation(), key.backing()),
            (f.base, 7, 8192)
        );
        assert_eq!(
            NativeLease::issue_plain(admitted),
            Err(BorrowError::ProtectedProfile)
        );
    }
    Ok(())
}

#[test]
fn truncated_slices_rejected_by_branch_and_write_branch() {
    for short in [
        &[][..],
        &[0u8; 1][..],
        &[0u8; 29][..],
        &[0u8; 31][..],
        &[0u8; 32][..],
        &[0u8; 47][..],
    ] {
        assert_eq!(
            AdmittedExtent::EqualExtent.branch(short),
            Err(NativeWireError::Length)
        );
        assert_eq!(
            AdmittedExtent::HeaderOnly.branch(short),
            Err(NativeWireError::Length)
        );
        assert_eq!(
            NativeProfile::Request.write_branch(short),
            Err(NativeWireError::Length)
        );
        assert_eq!(
            NativeProfile::Response.write_branch(short),
            Err(NativeWireError::Length)
        );
    }
    // Topic frames require at least a 32-octet header; shorter slices fail closed.
    assert_eq!(
        NativeProfile::Topic.write_branch(&[]),
        Err(NativeWireError::Length)
    );
    assert_eq!(
        NativeProfile::Topic.write_branch(&[0u8; 31]),
        Err(NativeWireError::Length)
    );
    assert_eq!(
        NativeProfile::Topic.write_branch(&[0u8; 32]),
        Ok(AccessBranch::Value)
    );
    // Plain has header length 0, so a 0-octet empty value is admitted.
    assert_eq!(
        NativeProfile::Plain.write_branch(&[]),
        Ok(AccessBranch::Value)
    );
    assert_eq!(AdmittedExtent::Value.branch(&[]), Ok(AccessBranch::Value));
    // Complete 48-octet response headers classify cleanly.
    let zero_hdr = [0u8; 48];
    assert_eq!(
        AdmittedExtent::EqualExtent.branch(&zero_hdr),
        Ok(AccessBranch::Value)
    );
    assert_eq!(
        AdmittedExtent::HeaderOnly.branch(&zero_hdr),
        Ok(AccessBranch::HeaderOnly)
    );
    assert_eq!(
        NativeProfile::Response.write_branch(&zero_hdr),
        Ok(AccessBranch::Value)
    );
    let mut err_hdr = [0u8; 48];
    set(&mut err_hdr, 28, 3);
    set(&mut err_hdr, 29, 1);
    assert_eq!(
        NativeProfile::Response.write_branch(&err_hdr),
        Ok(AccessBranch::HeaderOnly)
    );
}

#[test]
fn wrapping_address_ranges_and_non_power_of_two_alignments_rejected() -> TestResult {
    // Non-power-of-two alignments fail closed in NativeLayout::new.
    for bad_align in [0u32, 3, 5, 6, 7, 9, 12, 15, 24, 48, u32::MAX] {
        assert_eq!(
            NativeLayout::new(16, bad_align),
            Err(NativeWireError::Layout)
        );
    }
    for good_align in [1u32, 2, 4, 8, 16, 64, 4096, 1 << 31] {
        assert!(NativeLayout::new(16, good_align).is_ok());
    }

    // ArrivalFrame::storage_ok rejects wrapping base + capacity.
    let mut wrap_frame = frame(8, u64::MAX - 7);
    wrap_frame.capacity = 8;
    wrap_frame.initialized = 8;
    assert!(!wrap_frame.storage_ok());

    let mut exact_max_frame = frame(7, u64::MAX - 7);
    exact_max_frame.capacity = 7;
    exact_max_frame.initialized = 7;
    assert!(exact_max_frame.storage_ok());

    let mut wrap_max_cap = frame(8, 1);
    wrap_max_cap.capacity = u64::MAX;
    wrap_max_cap.initialized = 8;
    assert!(!wrap_max_cap.storage_ok());

    // Direct precopy rejects wrapping arrival frames with Storage.
    let wire = NativeWire::setup(&setup(NativeProfile::Plain, 8, 8)?)?;
    assert_eq!(wire.precopy(&wrap_frame), Err(NativeWireError::Storage));

    // NativeWire::value_identity rejects wrapping address + offset with Storage.
    let topic_wire = NativeWire::setup(&setup(NativeProfile::Topic, 8, 8)?)?;
    let mut wrap_inner = frame(40, u64::MAX - 15);
    wrap_inner.capacity = 8;
    wrap_inner.initialized = 8;
    assert_eq!(
        topic_wire.value_identity(&wrap_inner),
        Err(NativeWireError::Storage)
    );

    // CopyPreparation::is_eligible and permits reject wrapping destination or source ranges.
    let layout = NativeLayout::new(8, 8)?;
    let wrap_copy = CopyPreparation {
        destination: u64::MAX - 7,
        capacity: 64,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    assert!(!wrap_copy.is_eligible(&layout, 0, None));
    assert!(!wrap_copy.permits(&layout, &frame(8, 4096), None));

    let valid_copy = CopyPreparation {
        destination: 4096,
        capacity: 64,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    assert!(valid_copy.is_eligible(&layout, 0, None));
    assert!(!valid_copy.permits(&layout, &wrap_frame, None));
    Ok(())
}

#[test]
fn response_wall_clock_enforced_by_screen_while_event_ok_checks_operation_bound() -> TestResult {
    // Per UPProtocol.Spec.Wires.Lease.eventOK, Response event_ok checks the monotonic operation
    // bound and presence of a TTL bound; the live call wall-clock deadline is checked in
    // NativeWire::screen (Rpc.timeVerdict).
    let wire = NativeWire::setup(&setup(NativeProfile::Response, 8, 8)?)?;
    let arrival = frame(56, 4096);
    let expired_ttl_field_but_within_call = ScreenCheck {
        wait: WaitPolicy::Bounded {
            operation: DeadlineBound {
                limit: 100,
                observed: Some(50),
            },
            ttl: Some(DeadlineBound {
                limit: 10,
                observed: Some(50),
            }),
        },
        sender: SenderMembership::Declared,
        call_tie: CallTieCheck::Matched,
        call_deadline: 100,
        response_created: None,
        response_ttl: None,
    };
    assert!(NativeProfile::Response.event_ok(&expired_ttl_field_but_within_call.wait));
    assert!(wire
        .screen(&arrival, &expired_ttl_field_but_within_call)
        .is_ok());
    // When now exceeds call_deadline, screen rejects with Deadline.
    let mut past_call = expired_ttl_field_but_within_call;
    past_call.call_deadline = 49;
    assert_eq!(
        wire.screen(&arrival, &past_call),
        Err(BorrowError::Deadline)
    );
    Ok(())
}
