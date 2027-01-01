// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-wire-native C2: the vectors of `tests/behaviour.rs` (layout offsets and extents,
//! setup precedence and admission, response branches and staging, deadlines, progress and
//! owners, leases, paths and transmit), ported to a no_std check callback (`check(name, ok)`).
//! Executed only under emulation (QEMU_EMULATED_ONLY).
use up_wire_native::*;

/// Only reached if a vector passes alignment 0. `new(1, 1)` is never rejected
/// (`native_layout_new_refines`: only alignment 0 fails), so the inner `Err` arm is dead.
fn fallback_layout() -> NativeLayout {
    match NativeLayout::new(1, 1) {
        Ok(layout) => layout,
        Err(_) => loop {},
    }
}

fn layout(size: u32, alignment: u32) -> NativeLayout {
    match NativeLayout::new(size, alignment) {
        Ok(layout) => layout,
        Err(_) => fallback_layout(),
    }
}

fn peer() -> PeerCompatibility {
    PeerCompatibility {
        writer_level: Some(3),
        reader_level: 2,
        sharing: SharingMode::OneWay,
        service_level: 0,
    }
}

fn setup(profile: NativeProfile, size: u32, alignment: u32) -> WireSetup {
    WireSetup {
        route: profile,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout(size, alignment),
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

fn layout_offsets_extents_and_widths(check: &mut dyn FnMut(&'static str, bool)) {
    let l = layout(24, 8);
    check(
        "layout_offsets_extents_and_widths",
        (l.value_offset(0)) == (0),
    );
    check(
        "layout_offsets_extents_and_widths",
        (l.value_offset(32)) == (32),
    );
    check(
        "layout_offsets_extents_and_widths",
        (l.value_offset(33)) == (40),
    );
    check(
        "layout_offsets_extents_and_widths",
        (l.extent(48).outer_len()) == (72),
    );
    check(
        "layout_offsets_extents_and_widths",
        l.extent(48) == l.extent(48),
    );
    check(
        "layout_offsets_extents_and_widths",
        !l.extent(48).exceeds_ceiling(ExtentCeiling::V1),
    );
    check(
        "layout_offsets_extents_and_widths",
        layout(8200, 4)
            .extent(32)
            .exceeds_ceiling(ExtentCeiling::V1),
    );
    check(
        "layout_offsets_extents_and_widths",
        NativeLayout::new(4, 0) == Err(NativeWireError::Layout)
            && NativeLayout::new(4, 3) == Err(NativeWireError::Layout)
            && NativeLayout::new(4, 7) == Err(NativeWireError::Layout),
    );
    check(
        "layout_offsets_extents_and_widths",
        (ScalarKind::F64.width()) == (8),
    );
    check(
        "layout_offsets_extents_and_widths",
        (ScalarKind::I16.width()) == (2),
    );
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
    check("layout_offsets_extents_and_widths", l.spans_ordered(&ok));
    check(
        "layout_offsets_extents_and_widths",
        !l.spans_ordered(&touching),
    );
    check(
        "layout_offsets_extents_and_widths",
        !l.spans_ordered(&empty),
    );
    check("layout_offsets_extents_and_widths", l.spans_ordered(&[]));
}

fn setup_precedence_and_admission(check: &mut dyn FnMut(&'static str, bool)) {
    let wire = NativeWire::setup(&setup(NativeProfile::Topic, 24, 8));
    check("setup_precedence_and_admission", wire.is_ok());
    let mut bad = setup(NativeProfile::Topic, 24, 8);
    bad.value_layout.agreement = LayoutAgreement::Divergent;
    bad.value_layout.release = ReleaseCheck::Missing;
    check(
        "setup_precedence_and_admission",
        matches!(NativeWire::setup(&bad), Err(NativeWireError::Layout)),
    );
    bad = setup(NativeProfile::Topic, 9000, 8);
    check(
        "setup_precedence_and_admission",
        matches!(NativeWire::setup(&bad), Err(NativeWireError::Extent)),
    );
    bad = setup(NativeProfile::Topic, 24, 8);
    bad.value_layout.release = ReleaseCheck::Inconsistent;
    check(
        "setup_precedence_and_admission",
        matches!(NativeWire::setup(&bad), Err(NativeWireError::Spans)),
    );
    bad = setup(NativeProfile::Plain, 24, 8);
    bad.value_layout.release = ReleaseCheck::Missing;
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad).is_ok(),
    );
    bad = setup(NativeProfile::Request, 24, 8);
    bad.encoding.registry = RegistryState::Unselected;
    check(
        "setup_precedence_and_admission",
        matches!(NativeWire::setup(&bad), Err(NativeWireError::Identifier)),
    );
    let Ok(wire) = wire else { unreachable!() };
    check(
        "setup_precedence_and_admission",
        wire.precopy(&frame(56, 64)).map(|p| p.extent()) == Ok(AdmittedExtent::Value),
    );
    check(
        "setup_precedence_and_admission",
        wire.precopy(&frame(55, 64)).map(|p| p.extent()) == Err(NativeWireError::Length),
    );
    check(
        "setup_precedence_and_admission",
        wire.precopy(&frame(56, 0)).map(|p| p.extent()) == Err(NativeWireError::Storage),
    );
    check(
        "setup_precedence_and_admission",
        wire.precopy(&frame(56, 68)).map(|p| p.extent()) == Err(NativeWireError::Storage),
    );
    let mut alien = frame(56, 64);
    alien.writer = None;
    check(
        "setup_precedence_and_admission",
        wire.precopy(&alien).map(|p| p.extent()) == Err(NativeWireError::Writer),
    );
    check(
        "setup_precedence_and_admission",
        wire.preflight(&frame(56, 64), &[0; 56]).map(|a| a.branch()) == Ok(AccessBranch::Value),
    );
}

fn response_branches_and_staging(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(reply) = NativeWire::setup(&setup(NativeProfile::Response, 0, 1)) else {
        unreachable!()
    };
    let mut header = [0u8; 48];
    check(
        "response_branches_and_staging",
        reply.precopy(&frame(48, 64)).map(|p| p.extent()) == Ok(AdmittedExtent::EqualExtent),
    );
    check(
        "response_branches_and_staging",
        reply.preflight(&frame(48, 64), &header).map(|a| a.branch()) == Ok(AccessBranch::Value),
    );
    header[29] = 1;
    header[31] = 3;
    check(
        "response_branches_and_staging",
        AdmittedExtent::EqualExtent.branch(&header) == Ok(AccessBranch::HeaderOnly)
            && AdmittedExtent::EqualExtent.branch(&[]) == Err(NativeWireError::Length)
            && NativeProfile::Response.write_branch(&[]) == Err(NativeWireError::Length),
    );
    let Some(staged) = StagingBuffer::stage(&header) else {
        unreachable!()
    };
    check(
        "response_branches_and_staging",
        staged.select_branch() == AccessBranch::HeaderOnly,
    );
    check(
        "response_branches_and_staging",
        (staged.image().len()) == (48),
    );
    check(
        "response_branches_and_staging",
        StagingBuffer::stage(&header[..47]).is_none(),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::select_response(48, &header) == Some(AccessBranch::HeaderOnly),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::select_response(72, &[0; 72]) == Some(AccessBranch::Value),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::select_response(72, &[0; 60]).is_none(),
    );
    let l = layout(24, 8);
    check(
        "response_branches_and_staging",
        NativeProfile::Response.admitted_extent(&l, 48) == Some(AdmittedExtent::HeaderOnly),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::Response.admitted_extent(&l, 72) == Some(AdmittedExtent::Value),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::Topic.admitted_extent(&l, 48).is_none(),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::Topic.select(&l, &[0; 56]) == Some(AccessBranch::Value),
    );
    check(
        "response_branches_and_staging",
        VerifiedShape::ResponseValue.exposes_value(),
    );
    check(
        "response_branches_and_staging",
        !VerifiedShape::FinalControl.exposes_value(),
    );
    let plan = CopyPlan::record(Some(AdmittedExtent::EqualExtent), Some(48));
    check(
        "response_branches_and_staging",
        ((plan.staged_header_bytes(), plan.copied_payload_bytes())) == ((Some(48), None)),
    );
    let plan = CopyPlan::record(Some(AdmittedExtent::Value), Some(72));
    check(
        "response_branches_and_staging",
        ((plan.staged_header_bytes(), plan.copied_payload_bytes())) == ((None, Some(72))),
    );
}

fn deadlines_progress_and_owners(check: &mut dyn FnMut(&'static str, bool)) {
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
    check(
        "deadlines_progress_and_owners",
        on_time.is_timely() && !late.is_timely() && !blind.is_timely(),
    );
    check(
        "deadlines_progress_and_owners",
        live.is_live() && !dead.is_live() && WaitPolicy::Idle.is_live(),
    );
    check(
        "deadlines_progress_and_owners",
        live.advance(WaitSignal::Accepted) == WaitProgress::Success,
    );
    check(
        "deadlines_progress_and_owners",
        dead.advance(WaitSignal::Accepted) == WaitProgress::Expired,
    );
    check(
        "deadlines_progress_and_owners",
        live.advance(WaitSignal::Shutdown) == WaitProgress::Pending,
    );
    check(
        "deadlines_progress_and_owners",
        WaitPolicy::Idle.advance(WaitSignal::Shutdown) == WaitProgress::Cancelled,
    );
    check(
        "deadlines_progress_and_owners",
        WaitProgress::Success.settle(&live, WaitSignal::Cancel) == WaitProgress::Success,
    );
    check(
        "deadlines_progress_and_owners",
        WaitProgress::Pending.settle_nested(&live, WaitProgress::Expired) == WaitProgress::Failed,
    );
    check(
        "deadlines_progress_and_owners",
        WaitProgress::Pending.settle_nested(&live, WaitProgress::Cancelled)
            == WaitProgress::Cancelled,
    );
    check(
        "deadlines_progress_and_owners",
        WaitProgress::ReportedLoss.is_failed() && !WaitProgress::Expired.is_failed(),
    );
    check(
        "deadlines_progress_and_owners",
        (live.wall_reading()) == (Some(10)),
    );
    check(
        "deadlines_progress_and_owners",
        NativeProfile::Response.event_ok(&live),
    );
    check(
        "deadlines_progress_and_owners",
        !NativeProfile::Response.event_ok(&WaitPolicy::Idle),
    );
    check(
        "deadlines_progress_and_owners",
        NativeProfile::Topic.event_ok(&WaitPolicy::Idle),
    );
    check(
        "deadlines_progress_and_owners",
        ReturnStatus::Held.release(ReturnTiming::Later) == ReturnStatus::Deferred,
    );
    check(
        "deadlines_progress_and_owners",
        ReturnStatus::Deferred.release(ReturnTiming::Immediate) == ReturnStatus::Returned,
    );
    check(
        "deadlines_progress_and_owners",
        ReturnStatus::Returned.release(ReturnTiming::Later) == ReturnStatus::Returned,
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

fn leases_paths_and_transmit(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(wire) = NativeWire::setup(&setup(NativeProfile::Plain, 24, 8)) else {
        unreachable!()
    };
    let arrival_frame = frame(24, 64);
    let Ok(screened) = wire.screen(&arrival_frame, &screen_for(NativeProfile::Plain)) else {
        unreachable!()
    };
    let first = screened.preflight(&[0; 24]);
    let Ok(arrival) = first else { unreachable!() };
    let Ok(lease) = NativeLease::issue_plain(arrival) else {
        unreachable!()
    };
    check(
        "leases_paths_and_transmit",
        lease.owner() == ReturnStatus::Held,
    );
    check(
        "leases_paths_and_transmit",
        lease.key() == StorageKey::for_frame(&frame(24, 64), &wire.access()),
    );
    check(
        "leases_paths_and_transmit",
        ((
            lease.key().base(),
            lease.key().generation(),
            lease.key().backing(),
        )) == ((64, 1, 64)),
    );
    check(
        "leases_paths_and_transmit",
        lease.layout() == layout(24, 8) && lease.header_len() == 0,
    );
    let lease = lease.release(ReturnTiming::Immediate);
    check(
        "leases_paths_and_transmit",
        lease.owner() == ReturnStatus::Returned,
    );
    let Ok(wire) = NativeWire::setup(&setup(NativeProfile::Topic, 24, 8)) else {
        unreachable!()
    };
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
    check(
        "leases_paths_and_transmit",
        copy.is_eligible(&wire.layout(), 32, service),
    );
    check(
        "leases_paths_and_transmit",
        copy.permits(&wire.layout(), &frame(56, 64), service),
    );
    check(
        "leases_paths_and_transmit",
        !copy.permits(&wire.layout(), &frame(56, 8192), service),
    );
    let path = AccessPath::PrivateCopy(copy);
    check(
        "leases_paths_and_transmit",
        (path.judged_address(&frame(56, 64))) == (8192),
    );
    check(
        "leases_paths_and_transmit",
        DirectAccessCheck {
            peer: peer(),
            exclusion: WriterExclusion::Exclusive,
        }
        .permits(),
    );
    check(
        "leases_paths_and_transmit",
        !DirectAccessCheck {
            peer: peer(),
            exclusion: WriterExclusion::Shared,
        }
        .permits(),
    );
    let forward = TransmitPath::Forwarding {
        address: 64,
        alignment: 16,
        mechanism: CopyMechanism::RaceFree,
    };
    check(
        "leases_paths_and_transmit",
        forward.forwarding_ok(&wire.layout(), 32),
    );
    let Ok(granted) = TransmitState::Pending.grant(&wire, forward) else {
        unreachable!()
    };
    let Ok(ready) = granted.write_once(&wire, &[0; 56]) else {
        unreachable!()
    };
    check(
        "leases_paths_and_transmit",
        granted.write_once(&wire, &[0; 55]) == Err(TransmitError::Length),
    );
    check(
        "leases_paths_and_transmit",
        matches!(ready.transmit(), Ok(TransmitState::Sent { copies: 1 })),
    );
    check(
        "leases_paths_and_transmit",
        matches!(ready.abandon(), Ok(TransmitState::Returned)),
    );
    check(
        "leases_paths_and_transmit",
        TransmitState::Returned.abandon() == Err(TransmitError::WrongPhase),
    );
    let Ok(reply) = NativeWire::setup(&setup(NativeProfile::Response, 24, 8)) else {
        unreachable!()
    };
    let mut bodyless = [0u8; 48];
    bodyless[7] = 48;
    bodyless[28] = 3;
    bodyless[29] = 1;
    bodyless[31] = 4;
    let Ok(slot) = TransmitState::Pending.grant(&reply, TransmitPath::Owned) else {
        unreachable!()
    };
    check(
        "leases_paths_and_transmit",
        matches!(
            slot.write_once(&reply, &bodyless),
            Ok(TransmitState::Initialized {
                branch: AccessBranch::HeaderOnly,
                written: 48,
                ..
            })
        ),
    );
}

/// Only the error path yields a retry. Only the exact Plain image can be leased.
fn exact_image_length(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(wire) = NativeWire::setup(&setup(NativeProfile::Plain, 56, 8)) else {
        unreachable!()
    };
    let arrival = frame(56, 64);
    let Ok(screened) = wire.screen(&arrival, &screen_for(NativeProfile::Plain)) else {
        unreachable!()
    };
    let Ok(mut pending) = screened.precopy() else {
        unreachable!()
    };
    let storage = [0u8; 57];
    for len in [0, 32, 55, 57] {
        let (image, _) = storage.split_at(len);
        let Err((retry, why)) = pending.postcopy(image) else {
            check("exact_image_length", false);
            return;
        };
        check(
            "exact_image_length",
            retry.is_screened() && why == NativeWireError::Length,
        );
        pending = retry;
    }
    let (image, _) = storage.split_at(56);
    let ok = match pending.postcopy(image) {
        Ok(a) => {
            a.image() == image
                && a.is_screened()
                && a.branch() == AccessBranch::Value
                && matches!(NativeLease::issue_plain(a), Ok(l) if l.owner() == ReturnStatus::Held)
        }
        Err(_) => false,
    };
    check("exact_image_length", ok);
}

/// The protected ceiling is the deployment's: smaller, equal, larger and unrepresentable.
fn deployment_ceiling(check: &mut dyn FnMut(&'static str, bool)) {
    let mut request = setup(NativeProfile::Topic, 24, 8);
    for (limit, admitted) in [(0, false), (55, false), (56, true), (u32::MAX, true)] {
        request.ceiling = ExtentCeiling::new(limit);
        let outcome = NativeWire::setup(&request);
        check(
            "deployment_ceiling",
            match outcome {
                Ok(wire) => admitted && wire.ceiling().octets() == limit,
                Err(why) => !admitted && why == NativeWireError::Extent,
            },
        );
    }
    check(
        "deployment_ceiling",
        matches!(
            ExtentCeiling::try_from_u64(0x1_0000_0000),
            Err(NativeWireError::Extent)
        ),
    );
}

/// Protected setup refuses matching out-of-range registrations before `Extent` and `Spans`.
fn encoding_identifier_boundaries(check: &mut dyn FnMut(&'static str, bool)) {
    let mut plain = setup(NativeProfile::Plain, 24, 8);
    plain.encoding.registry = RegistryState::Unselected;
    for (id, accepted) in [
        (0u16, true),
        (1, false),
        (0xefff, false),
        (0xf000, true),
        (0xfffe, true),
        (0xffff, false),
    ] {
        plain.encoding.encoding_id = id;
        let outcome = NativeWire::setup(&plain);
        check(
            "encoding_identifier_boundaries",
            match outcome {
                Ok(wire) => accepted && wire.encoding_id() == id,
                Err(why) => !accepted && why == NativeWireError::Identifier,
            },
        );
    }
    for route in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let mut protected = setup(route, 24, 8);
        for (id, accepted) in [
            (0u16, false),
            (1, false),
            (0xefff, false),
            (0xf000, true),
            (0xfffe, true),
            (0xffff, false),
        ] {
            protected.encoding = EncodingEvidence {
                encoding_id: id,
                registry: RegistryState::Registered(id),
            };
            let outcome = NativeWire::setup(&protected);
            check(
                "encoding_identifier_boundaries",
                match outcome {
                    Ok(wire) => accepted && wire.encoding_id() == id,
                    Err(why) => !accepted && why == NativeWireError::Identifier,
                },
            );
        }
        let mut missing_release = setup(route, 24, 8);
        missing_release.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        missing_release.value_layout.release = ReleaseCheck::Missing;
        check(
            "encoding_identifier_boundaries",
            NativeWire::setup(&missing_release) == Err(NativeWireError::Identifier),
        );
        let mut oversize = setup(route, 8192, 8);
        oversize.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        oversize.value_layout.release = ReleaseCheck::Missing;
        check(
            "encoding_identifier_boundaries",
            NativeWire::setup(&oversize) == Err(NativeWireError::Identifier),
        );
    }
}

/// Protected common screen & lease authorization: packet ID 0xffff on a 0xf000 route
/// and undeclared sender membership never yield Held; even a matching protected sender needs a verifier.
fn protected_screen_and_lease_authorization(check: &mut dyn FnMut(&'static str, bool)) {
    let img40 = [0u8; 40];
    let img56 = [0u8; 56];
    let cases: [(NativeProfile, &[u8]); 3] = [
        (NativeProfile::Topic, &img40),
        (NativeProfile::Request, &img56),
        (NativeProfile::Response, &img56),
    ];
    for (route, image) in cases {
        let mut req = setup(route, 8, 8);
        req.encoding = EncodingEvidence {
            encoding_id: 0xf000,
            registry: RegistryState::Registered(0xf000),
        };
        let Ok(wire) = NativeWire::setup(&req) else {
            unreachable!()
        };
        let len = image.len() as u64;
        let mut bad_enc = frame(len, 192);
        bad_enc.encoding_id = 0xffff;
        let gate = screen_for(route);
        let Ok(unscreened) = wire.preflight(&bad_enc, image) else {
            unreachable!()
        };
        check(
            "protected_screen_and_lease_authorization",
            !unscreened.is_screened()
                && NativeLease::issue_plain(unscreened) == Err(BorrowError::Unscreened),
        );
        check(
            "protected_screen_and_lease_authorization",
            wire.screen(&bad_enc, &gate) == Err(BorrowError::Unprotected),
        );
        let mut non_member = gate.clone();
        non_member.sender = SenderMembership::Undeclared;
        check(
            "protected_screen_and_lease_authorization",
            wire.screen(&bad_enc, &non_member) == Err(BorrowError::Membership),
        );
        let mut good = frame(len, 192);
        good.encoding_id = 0xf000;
        let Ok(screened) = wire.screen(&good, &gate) else {
            unreachable!()
        };
        let Ok(admitted) = screened.preflight(image) else {
            unreachable!()
        };
        let issued = NativeLease::issue_plain(admitted);
        check(
            "protected_screen_and_lease_authorization",
            issued == Err(BorrowError::ProtectedProfile),
        );
    }
}

/// Harness entry.
pub fn uvh_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    layout_offsets_extents_and_widths(check);
    setup_precedence_and_admission(check);
    encoding_identifier_boundaries(check);
    response_branches_and_staging(check);
    deadlines_progress_and_owners(check);
    leases_paths_and_transmit(check);
    exact_image_length(check);
    deployment_ceiling(check);
    protected_screen_and_lease_authorization(check);
}
