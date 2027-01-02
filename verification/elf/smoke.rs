// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-wire-native: core vectors from `tests/behaviour.rs` (layout offsets and
//! extents, setup precedence and pre-shifted spans, admission and live address tie, response
//! branches and staging, deadlines, progress and owners, Plain and Profile 1 protected leases,
//! paths and transmit), ported to a no_std check callback (`check(name, ok)`).
//! Executed only under emulation (QEMU_EMULATED_ONLY).
use up_core::{LeaseEvidence, LoanAccessClass, RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    CoveredSpan, DataId, E2eError, E2eProfile1, Incarnation, OriginKind, ReplyDescriptor,
    ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
};
use up_wire_native::*;

#[repr(align(64))]
struct Aligned<const N: usize>([u8; N]);

const SENDER_A: DataId = DataId::new(0xd10b_aa8f);
const SENDER_B: DataId = DataId::new(0x2233_4455);
const UNDECLARED: DataId = DataId::new(0xdead_beef);
const CLIENT_ID: DataId = DataId::new(0x0011_2233);
const DECLARED_ONE: [DataId; 1] = [SENDER_A];
const DECLARED_TWO: [DataId; 2] = [SENDER_A, SENDER_B];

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

fn setup_with<'s>(
    profile: NativeProfile,
    size: u32,
    alignment: u32,
    spans: Option<&'s [FieldSpan]>,
    senders: &'s [DataId],
) -> WireSetup<'s> {
    WireSetup {
        route: profile,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout(size, alignment),
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans,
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
        declared_senders: senders,
    }
}

fn default_writer() -> WriterEvidence {
    WriterEvidence {
        fingerprint: 0xabcd,
        generation: 7,
        selector: None,
    }
}

fn frame_at(
    buf: &[u8],
    payload_len: u64,
    align: u32,
    enc: u16,
    writer: Option<WriterEvidence>,
) -> Option<ArrivalFrame> {
    let extent = u32::try_from(buf.len()).ok()?;
    let init = u32::try_from(payload_len).unwrap_or(extent).min(extent);
    ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: buf.as_ptr().addr(),
            payload_align: align,
            extent,
            initialized_len: init,
            generation: 1,
            access_class: LoanAccessClass::Held,
        },
        payload_len,
        PayloadPresence::Present,
        enc,
        writer,
    )
    .ok()
}

fn stamp(counter: u64, inc: u128) -> Option<SequenceStamp> {
    Some(SequenceStamp::new(
        SequenceCounter::new(counter).ok()?,
        Incarnation::new(inc).ok()?,
    ))
}

fn resp_screen(sent_stamp: SequenceStamp, outer_commstatus: UStatusCode) -> ScreenCheck {
    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    let tenure = CallTenure {
        method: 0x8001,
        request_id: 9,
        generation: 2,
    };
    ScreenCheck::response(
        WaitPolicy::Bounded {
            operation: timely,
            ttl: Some(timely),
        },
        SENDER_A,
        ResponseScreen {
            call: PendingCall {
                tenure,
                route_method: 0x8001,
                state: CallState::Open,
                deadline: 100,
                reply: ReplyExpectation {
                    client_id: CLIENT_ID,
                    sent_stamp,
                    outer_commstatus,
                },
            },
            observed: tenure,
            response_created: None,
            response_ttl: None,
        },
    )
}

fn layout_offsets_extents_and_widths(check: &mut dyn FnMut(&'static str, bool)) {
    let l = layout(24, 8);
    check(
        "layout_offsets_extents_and_widths",
        l.value_offset(0) == 0 && l.value_offset(32) == 32 && l.value_offset(33) == 40,
    );
    check(
        "layout_offsets_extents_and_widths",
        l.extent(48).outer_len() == 72
            && l.extent(48) == l.extent(48)
            && !l.extent(48).exceeds_ceiling(ExtentCeiling::V1)
            && layout(8200, 4)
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
        ScalarKind::F64.width() == 8 && ScalarKind::I16.width() == 2,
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
    check(
        "layout_offsets_extents_and_widths",
        l.spans_ordered(&ok)
            && !l.spans_ordered(&touching)
            && !l.spans_ordered(&empty)
            && l.spans_ordered(&[]),
    );
}

fn setup_precedence_and_admission(check: &mut dyn FnMut(&'static str, bool)) {
    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
    let wire = NativeWire::setup(&setup_with(
        NativeProfile::Topic,
        24,
        8,
        Some(&span24),
        &DECLARED_ONE,
    ));
    check("setup_precedence_and_admission", wire.is_ok());

    let mut bad = setup_with(NativeProfile::Topic, 24, 8, None, &DECLARED_ONE);
    bad.value_layout.agreement = LayoutAgreement::Divergent;
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad) == Err(NativeWireError::Layout),
    );

    let span9000 = [FieldSpan {
        offset: 0,
        size: 9000,
    }];
    bad = setup_with(
        NativeProfile::Topic,
        9000,
        8,
        Some(&span9000),
        &DECLARED_ONE,
    );
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad) == Err(NativeWireError::Extent),
    );

    bad = setup_with(NativeProfile::Topic, 24, 8, None, &DECLARED_ONE);
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad) == Err(NativeWireError::Spans),
    );

    bad = setup_with(NativeProfile::Plain, 24, 8, None, &[]);
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad).is_ok(),
    );

    bad = setup_with(NativeProfile::Request, 24, 8, Some(&span24), &DECLARED_ONE);
    bad.encoding.registry = RegistryState::Unselected;
    check(
        "setup_precedence_and_admission",
        NativeWire::setup(&bad) == Err(NativeWireError::Identifier),
    );

    // Pre-shifted span origin check: Topic (H=32) with A=64 -> gap = 32.
    let split = [
        FieldSpan { offset: 0, size: 4 },
        FieldSpan {
            offset: 8,
            size: 12,
        },
    ];
    let shifted = NativeWire::setup(&setup_with(
        NativeProfile::Topic,
        24,
        64,
        Some(&split),
        &DECLARED_ONE,
    ));
    check(
        "setup_precedence_and_admission",
        matches!(
            shifted,
            Ok(w) if w.covered_spans()
                == [
                    CoveredSpan { offset: 32, len: 4 },
                    CoveredSpan {
                        offset: 40,
                        len: 12
                    }
                ]
        ),
    );

    let Ok(wire) = wire else {
        check("setup_precedence_and_admission", false);
        return;
    };
    let buf = Aligned([0u8; 64]);
    let detached = Aligned([0u8; 64]);
    let Some(ok_frame) = frame_at(&buf.0, 56, 8, 0xf001, Some(default_writer())) else {
        check("setup_precedence_and_admission", false);
        return;
    };
    check(
        "setup_precedence_and_admission",
        wire.precopy(&ok_frame).map(|p| p.extent()) == Ok(AdmittedExtent::Value),
    );
    let Some(short_frame) = frame_at(&buf.0, 55, 8, 0xf001, Some(default_writer())) else {
        check("setup_precedence_and_admission", false);
        return;
    };
    check(
        "setup_precedence_and_admission",
        wire.precopy(&short_frame).map(|p| p.extent()) == Err(NativeWireError::Length),
    );
    check(
        "setup_precedence_and_admission",
        ArrivalFrame::from_lease_evidence(
            LeaseEvidence {
                payload_base: 0,
                payload_align: 8,
                extent: 64,
                initialized_len: 56,
                generation: 1,
                access_class: LoanAccessClass::Held,
            },
            56,
            PayloadPresence::Present,
            0xf001,
            Some(default_writer()),
        ) == Err(NativeWireError::Storage),
    );
    let Some(mis_frame) = frame_at(&buf.0[4..60], 56, 4, 0xf001, Some(default_writer())) else {
        check("setup_precedence_and_admission", false);
        return;
    };
    check(
        "setup_precedence_and_admission",
        wire.precopy(&mis_frame).map(|p| p.extent()) == Err(NativeWireError::Storage),
    );
    let Some(alien) = frame_at(&buf.0, 56, 8, 0xf001, None) else {
        check("setup_precedence_and_admission", false);
        return;
    };
    check(
        "setup_precedence_and_admission",
        wire.precopy(&alien).map(|p| p.extent()) == Err(NativeWireError::Writer),
    );
    check(
        "setup_precedence_and_admission",
        wire.preflight(&ok_frame, &buf.0[..56]).map(|a| a.branch()) == Ok(AccessBranch::Value),
    );
    // Detached slice with identical length fails postcopy address tie!
    check(
        "setup_precedence_and_admission",
        wire.preflight(&ok_frame, &detached.0[..56]).err() == Some(NativeWireError::Storage),
    );
}

fn response_branches_and_staging(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(reply) = NativeWire::setup(&setup_with(
        NativeProfile::Response,
        0,
        1,
        Some(&[]),
        &DECLARED_ONE,
    )) else {
        check("response_branches_and_staging", false);
        return;
    };
    let mut header = Aligned([0u8; 48]);
    let Some(f) = frame_at(&header.0, 48, 1, 0xf001, Some(default_writer())) else {
        check("response_branches_and_staging", false);
        return;
    };
    check(
        "response_branches_and_staging",
        reply.precopy(&f).map(|p| p.extent()) == Ok(AdmittedExtent::EqualExtent)
            && reply.preflight(&f, &header.0).map(|a| a.branch()) == Ok(AccessBranch::Value),
    );
    header.0[29] = 1;
    header.0[31] = 3;
    check(
        "response_branches_and_staging",
        AdmittedExtent::EqualExtent.branch(&header.0) == Ok(AccessBranch::HeaderOnly)
            && AdmittedExtent::EqualExtent.branch(&[]) == Err(NativeWireError::Length)
            && NativeProfile::Response.write_branch(&[]) == Err(NativeWireError::Length),
    );
    let Some(staged) = StagingBuffer::stage(&header.0) else {
        check("response_branches_and_staging", false);
        return;
    };
    check(
        "response_branches_and_staging",
        staged.select_branch() == AccessBranch::HeaderOnly
            && staged.image().len() == 48
            && StagingBuffer::stage(&header.0[..47]).is_none(),
    );
    check(
        "response_branches_and_staging",
        NativeProfile::select_response(48, &header.0) == Some(AccessBranch::HeaderOnly)
            && NativeProfile::select_response(72, &[0; 72]) == Some(AccessBranch::Value)
            && NativeProfile::select_response(72, &[0; 60]).is_none(),
    );
    let l = layout(24, 8);
    check(
        "response_branches_and_staging",
        NativeProfile::Response.admitted_extent(&l, 48) == Some(AdmittedExtent::HeaderOnly)
            && NativeProfile::Response.admitted_extent(&l, 72) == Some(AdmittedExtent::Value)
            && NativeProfile::Topic.admitted_extent(&l, 48).is_none()
            && NativeProfile::Topic.select(&l, &[0; 56]) == Some(AccessBranch::Value),
    );
    check(
        "response_branches_and_staging",
        VerifiedShape::ResponseValue.exposes_value()
            && !VerifiedShape::FinalControl.exposes_value(),
    );
    let plan1 = CopyPlan::record(Some(AdmittedExtent::EqualExtent), Some(48));
    let plan2 = CopyPlan::record(Some(AdmittedExtent::Value), Some(72));
    check(
        "response_branches_and_staging",
        (plan1.staged_header_bytes(), plan1.copied_payload_bytes()) == (Some(48), None)
            && (plan2.staged_header_bytes(), plan2.copied_payload_bytes()) == (None, Some(72)),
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
        on_time.is_timely()
            && !late.is_timely()
            && !blind.is_timely()
            && live.is_live()
            && !dead.is_live()
            && WaitPolicy::Idle.is_live(),
    );
    check(
        "deadlines_progress_and_owners",
        live.advance(WaitSignal::Accepted) == WaitProgress::Success
            && dead.advance(WaitSignal::Accepted) == WaitProgress::Expired
            && live.advance(WaitSignal::Shutdown) == WaitProgress::Pending
            && WaitPolicy::Idle.advance(WaitSignal::Shutdown) == WaitProgress::Cancelled
            && WaitProgress::Success.settle(&live, WaitSignal::Cancel) == WaitProgress::Success
            && WaitProgress::Pending.settle_nested(&live, WaitProgress::Expired)
                == WaitProgress::Failed
            && WaitProgress::Pending.settle_nested(&live, WaitProgress::Cancelled)
                == WaitProgress::Cancelled
            && WaitProgress::ReportedLoss.is_failed()
            && !WaitProgress::Expired.is_failed(),
    );
    check(
        "deadlines_progress_and_owners",
        live.wall_reading() == Some(10)
            && NativeProfile::Response.event_ok(&live)
            && !NativeProfile::Response.event_ok(&WaitPolicy::Idle)
            && NativeProfile::Topic.event_ok(&WaitPolicy::Idle)
            && ReturnStatus::Held.release(ReturnTiming::Later) == ReturnStatus::Deferred
            && ReturnStatus::Deferred.release(ReturnTiming::Immediate) == ReturnStatus::Returned
            && ReturnStatus::Returned.release(ReturnTiming::Later) == ReturnStatus::Returned,
    );
}

fn leases_paths_and_transmit(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(wire) = NativeWire::setup(&setup_with(NativeProfile::Plain, 24, 8, None, &[])) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let buf = Aligned([0u8; 64]);
    let Some(arrival_frame) = frame_at(&buf.0, 24, 8, 0xf001, Some(default_writer())) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let Ok(screened) = wire.screen(&arrival_frame, &ScreenCheck::plain(WaitPolicy::Idle)) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let Ok(arrival) = screened.preflight(&buf.0[..24]) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    check(
        "leases_paths_and_transmit",
        arrival.plain_image() == Some(&buf.0[..24]),
    );
    let Ok(lease) = NativeLease::issue_plain(arrival) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let expected_addr = buf.0.as_ptr().addr() as u64;
    check(
        "leases_paths_and_transmit",
        lease.owner() == ReturnStatus::Held
            && lease.key() == StorageKey::for_frame(&arrival_frame, &wire.access())
            && (
                lease.key().base(),
                lease.key().generation(),
                lease.key().backing(),
            ) == (expected_addr, 1, expected_addr)
            && lease.layout() == layout(24, 8)
            && lease.header_len() == 0,
    );
    let lease = lease.release(ReturnTiming::Immediate);
    check(
        "leases_paths_and_transmit",
        lease.owner() == ReturnStatus::Returned,
    );

    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
    let Ok(topic_wire) = NativeWire::setup(&setup_with(
        NativeProfile::Topic,
        24,
        8,
        Some(&span24),
        &DECLARED_ONE,
    )) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let dst = Aligned([0u8; 128]);
    let copy = CopyPreparation {
        destination: dst.0.as_ptr().addr() as u64,
        capacity: 128,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    let service = Some(CopyService {
        reader_level: 2,
        service_level: 2,
    });
    let Some(src_frame) = frame_at(&buf.0, 56, 8, 0xf001, Some(default_writer())) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let Some(overlap_frame) = frame_at(&dst.0, 56, 8, 0xf001, Some(default_writer())) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    check(
        "leases_paths_and_transmit",
        copy.is_eligible(&topic_wire.layout(), 32, service)
            && copy.permits(&topic_wire.layout(), &src_frame, service)
            && !copy.permits(&topic_wire.layout(), &overlap_frame, service),
    );
    let path = AccessPath::PrivateCopy(copy);
    check(
        "leases_paths_and_transmit",
        path.judged_address(&src_frame) == dst.0.as_ptr().addr() as u64,
    );
    check(
        "leases_paths_and_transmit",
        DirectAccessCheck {
            peer: peer(),
            exclusion: WriterExclusion::Exclusive,
        }
        .permits()
            && !DirectAccessCheck {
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
        forward.forwarding_ok(&topic_wire.layout(), 32),
    );
    let Ok(granted) = TransmitState::Pending.grant(&topic_wire, forward) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let Ok(ready) = granted.write_once(&topic_wire, &[0; 56]) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    check(
        "leases_paths_and_transmit",
        granted.write_once(&topic_wire, &[0; 55]) == Err(TransmitError::Length)
            && matches!(ready.transmit(), Ok(TransmitState::Sent { copies: 1 }))
            && matches!(ready.abandon(), Ok(TransmitState::Returned))
            && TransmitState::Returned.abandon() == Err(TransmitError::WrongPhase),
    );
    let Ok(reply) = NativeWire::setup(&setup_with(
        NativeProfile::Response,
        24,
        8,
        Some(&span24),
        &DECLARED_ONE,
    )) else {
        check("leases_paths_and_transmit", false);
        return;
    };
    let mut bodyless = [0u8; 48];
    bodyless[7] = 48;
    bodyless[28] = 3;
    bodyless[29] = 1;
    bodyless[31] = 4;
    let Ok(slot) = TransmitState::Pending.grant(&reply, TransmitPath::Owned) else {
        check("leases_paths_and_transmit", false);
        return;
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

fn exact_image_length(check: &mut dyn FnMut(&'static str, bool)) {
    let Ok(wire) = NativeWire::setup(&setup_with(NativeProfile::Plain, 56, 8, None, &[])) else {
        check("exact_image_length", false);
        return;
    };
    let storage = Aligned([0u8; 64]);
    let Some(arrival) = frame_at(&storage.0, 56, 8, 0xf001, Some(default_writer())) else {
        check("exact_image_length", false);
        return;
    };
    let Ok(screened) = wire.screen(&arrival, &ScreenCheck::plain(WaitPolicy::Idle)) else {
        check("exact_image_length", false);
        return;
    };
    let Ok(mut pending) = screened.precopy() else {
        check("exact_image_length", false);
        return;
    };
    for len in [0usize, 32, 55, 57] {
        let Err((retry, why)) = pending.postcopy(&storage.0[..len]) else {
            check("exact_image_length", false);
            return;
        };
        check(
            "exact_image_length",
            retry.is_screened() && why == NativeWireError::Length,
        );
        pending = retry;
    }
    let image = &storage.0[..56];
    let ok = match pending.postcopy(image) {
        Ok(a) => {
            a.plain_image() == Some(image)
                && a.is_screened()
                && a.branch() == AccessBranch::Value
                && matches!(NativeLease::issue_plain(a), Ok(l) if l.owner() == ReturnStatus::Held)
        }
        Err(_) => false,
    };
    check("exact_image_length", ok);
}

fn deployment_ceiling(check: &mut dyn FnMut(&'static str, bool)) {
    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
    let mut request = setup_with(NativeProfile::Topic, 24, 8, Some(&span24), &DECLARED_ONE);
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
        ExtentCeiling::try_from_u64(0x1_0000_0000) == Err(NativeWireError::Extent),
    );
}

fn encoding_identifier_boundaries(check: &mut dyn FnMut(&'static str, bool)) {
    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
    let mut plain = setup_with(NativeProfile::Plain, 24, 8, None, &[]);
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
        let mut protected = setup_with(route, 24, 8, Some(&span24), &DECLARED_ONE);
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
        let mut missing_spans = setup_with(route, 24, 8, None, &DECLARED_ONE);
        missing_spans.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        check(
            "encoding_identifier_boundaries",
            NativeWire::setup(&missing_spans) == Err(NativeWireError::Identifier),
        );
    }
}

fn protected_leases_topic_request_response_and_mutation(check: &mut dyn FnMut(&'static str, bool)) {
    let spans = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan {
            offset: 16,
            size: 8,
        },
    ];
    let Some(st) = stamp(42, 0x0011_2233_4455_6677_8899) else {
        check(
            "protected_leases_topic_request_response_and_mutation",
            false,
        );
        return;
    };
    for route in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let hdr_len = route.header_len() as usize;
        let Ok(wire) = NativeWire::setup(&setup_with(route, 32, 64, Some(&spans), &DECLARED_TWO))
        else {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        };
        let mut buf = Aligned([0xA5u8; 96]);
        buf.0[64..72].copy_from_slice(b"ALPHA_01");
        buf.0[80..88].copy_from_slice(b"OMEGA_99");
        let sealed = match route {
            NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                SENDER_A,
                st,
                &buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Request => E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                SENDER_A,
                st,
                &buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Response => E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: SENDER_A,
                    client_id: CLIENT_ID,
                    sent_stamp: st,
                    outcome: ReplyOutcome::Value,
                },
                &buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Plain => Err(E2eError::Corrupt),
        };
        if sealed.is_err() {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        }
        let gate = if route == NativeProfile::Response {
            resp_screen(st, UStatusCode::OK)
        } else {
            ScreenCheck::ingress(WaitPolicy::Idle, SENDER_A)
        };
        let Some(frame) = frame_at(&buf.0, 96, 64, 0xf001, Some(default_writer())) else {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        };
        // Valid frame: no value view before CRC, protected lease succeeds, spans match.
        let Ok(screened) = wire.screen(&frame, &gate) else {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        };
        let Ok(adm) = screened.preflight(&buf.0) else {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        };
        check(
            "protected_leases_topic_request_response_and_mutation",
            adm.plain_image().is_none(),
        );
        let Ok(lease) = NativeLease::issue_protected(adm) else {
            check(
                "protected_leases_topic_request_response_and_mutation",
                false,
            );
            return;
        };
        let live_ok = lease.owner() == ReturnStatus::Held
            && lease.span(0) == Some(&b"ALPHA_01"[..])
            && lease.span(1) == Some(&b"OMEGA_99"[..])
            && lease.span(2).is_none();

        // Mutating alignment gap [hdr_len..64), internal pad [72..80), and tail pad [88..96)
        // still passes CRC and yields equal VerifiedSpans while both leases remain live.
        let mut padded = Aligned(buf.0);
        for idx in hdr_len..64 {
            padded.0[idx] ^= 0xff;
        }
        for idx in 72..80 {
            padded.0[idx] ^= 0xff;
        }
        for idx in 88..96 {
            padded.0[idx] ^= 0xff;
        }
        let pad_ok = frame_at(&padded.0, 96, 64, 0xf001, Some(default_writer()))
            .and_then(|pf| wire.screen(&pf, &gate).ok()?.preflight(&padded.0).ok())
            .and_then(|pa| NativeLease::issue_protected(pa).ok())
            .map(|pl| {
                let same = pl.verified() == lease.verified();
                let _ = pl.release(ReturnTiming::Immediate);
                same
            })
            .unwrap_or(false);
        check(
            "protected_leases_topic_request_response_and_mutation",
            live_ok && lease.release(ReturnTiming::Immediate).owner() == ReturnStatus::Returned,
        );
        check(
            "protected_leases_topic_request_response_and_mutation",
            pad_ok,
        );

        // Flipping a covered span byte fails CRC with Wire(Corrupt).
        let mut corrupted = Aligned(buf.0);
        corrupted.0[64] ^= 0x01;
        let corrupt_ok = frame_at(&corrupted.0, 96, 64, 0xf001, Some(default_writer()))
            .and_then(|cf| wire.screen(&cf, &gate).ok()?.preflight(&corrupted.0).ok())
            .map(|ca| NativeLease::issue_protected(ca) == Err(BorrowError::Wire(E2eError::Corrupt)))
            .unwrap_or(false);
        check(
            "protected_leases_topic_request_response_and_mutation",
            corrupt_ok,
        );

        // Plain issuance still refuses protected routes.
        let plain_refused = wire
            .screen(&frame, &gate)
            .ok()
            .and_then(|s| s.preflight(&buf.0).ok())
            .map(|a| NativeLease::issue_plain(a) == Err(BorrowError::ProtectedProfile))
            .unwrap_or(false);
        check(
            "protected_leases_topic_request_response_and_mutation",
            plain_refused,
        );

        // Undeclared sender rejected at screen; wrong declared wire ID rejected at issue_protected.
        let mut non_member = gate.clone();
        non_member.sender = Some(UNDECLARED);
        check(
            "protected_leases_topic_request_response_and_mutation",
            wire.screen(&frame, &non_member) == Err(BorrowError::Membership),
        );
        let mut wrong_id_buf = Aligned(buf.0);
        let _ = match route {
            NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                SENDER_B,
                st,
                &wrong_id_buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| wrong_id_buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Request => E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                SENDER_B,
                st,
                &wrong_id_buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| wrong_id_buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Response => E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: SENDER_B,
                    client_id: CLIENT_ID,
                    sent_stamp: st,
                    outcome: ReplyOutcome::Value,
                },
                &wrong_id_buf.0[hdr_len..96],
                wire.covered_spans(),
            )
            .map(|h| wrong_id_buf.0[..hdr_len].copy_from_slice(h.as_bytes())),
            NativeProfile::Plain => Err(E2eError::Corrupt),
        };
        let wrong_id_ok = frame_at(&wrong_id_buf.0, 96, 64, 0xf001, Some(default_writer()))
            .and_then(|wf| {
                wire.screen(&wf, &gate)
                    .ok()?
                    .preflight(&wrong_id_buf.0)
                    .ok()
            })
            .map(|wa| {
                NativeLease::issue_protected(wa)
                    == Err(BorrowError::Wire(E2eError::IdentityMismatch))
            })
            .unwrap_or(false);
        check(
            "protected_leases_topic_request_response_and_mutation",
            wrong_id_ok,
        );
    }

    // Verified HeaderOnly non-value response returns NonValueResponse(Failed(NotFound)).
    let span8 = [FieldSpan { offset: 0, size: 8 }];
    let Ok(resp_wire) = NativeWire::setup(&setup_with(
        NativeProfile::Response,
        8,
        8,
        Some(&span8),
        &DECLARED_ONE,
    )) else {
        check(
            "protected_leases_topic_request_response_and_mutation",
            false,
        );
        return;
    };
    let Some(nf) = RefusalCode::from_code(UCode::NotFound) else {
        check(
            "protected_leases_topic_request_response_and_mutation",
            false,
        );
        return;
    };
    let outcome = ReplyOutcome::Failed(nf);
    let Ok(hdr) = E2eProfile1::protect_reply_spans(
        &ReplyDescriptor {
            server_id: SENDER_A,
            client_id: CLIENT_ID,
            sent_stamp: st,
            outcome,
        },
        &[],
        &[],
    ) else {
        check(
            "protected_leases_topic_request_response_and_mutation",
            false,
        );
        return;
    };
    let mut hbuf = Aligned([0u8; 48]);
    hbuf.0.copy_from_slice(hdr.as_bytes());
    let non_val_ok = frame_at(&hbuf.0, 48, 8, 0xf001, None)
        .and_then(|hf| {
            resp_wire
                .screen(&hf, &resp_screen(st, UStatusCode::NOT_FOUND))
                .ok()?
                .preflight(&hbuf.0)
                .ok()
        })
        .map(|ha| {
            ha.branch() == AccessBranch::HeaderOnly
                && NativeLease::issue_protected(ha) == Err(BorrowError::NonValueResponse(outcome))
        })
        .unwrap_or(false);
    check(
        "protected_leases_topic_request_response_and_mutation",
        non_val_ok,
    );
}

/// Harness entry.
pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    layout_offsets_extents_and_widths(check);
    setup_precedence_and_admission(check);
    encoding_identifier_boundaries(check);
    response_branches_and_staging(check);
    deadlines_progress_and_owners(check);
    leases_paths_and_transmit(check);
    exact_image_length(check);
    deployment_ceiling(check);
    protected_leases_topic_request_response_and_mutation(check);
}
