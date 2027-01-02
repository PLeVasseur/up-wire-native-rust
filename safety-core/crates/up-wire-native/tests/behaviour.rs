// SPDX-License-Identifier: Apache-2.0
//! Behaviour of each module through the public API. `verification/elf/smoke.rs` runs the same
//! core vectors on the emulated targets.
use core::error::Error;
use up_core::{LeaseEvidence, LoanAccessClass, RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    CoveredSpan, DataId, E2eError, E2eProfile1, Incarnation, OriginKind, RefusalKind,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
};
use up_wire_native::*;

type TestResult = Result<(), Box<dyn Error>>;

#[repr(align(64))]
struct Aligned<const N: usize>([u8; N]);

const SENDER_A: DataId = DataId::new(0xd10b_aa8f);
const SENDER_B: DataId = DataId::new(0x2233_4455);
const UNDECLARED: DataId = DataId::new(0xdead_beef);
const CLIENT_ID: DataId = DataId::new(0x0011_2233);
const DECLARED_ONE: [DataId; 1] = [SENDER_A];
const DECLARED_TWO: [DataId; 2] = [SENDER_A, SENDER_B];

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

fn setup_with<'s>(
    profile: NativeProfile,
    size: u32,
    alignment: u32,
    spans: Option<&'s [FieldSpan]>,
    senders: &'s [DataId],
) -> Result<WireSetup<'s>, NativeWireError> {
    Ok(WireSetup {
        route: profile,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout(size, alignment)?,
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
    })
}

fn set(header: &mut [u8; 48], index: usize, octet: u8) {
    if let Some(slot) = header.get_mut(index) {
        *slot = octet;
    }
}

fn frame_at(
    buf: &[u8],
    payload_len: u64,
    align: u32,
    enc: u16,
    writer: Option<WriterEvidence>,
) -> Result<ArrivalFrame, NativeWireError> {
    let extent = u32::try_from(buf.len()).map_err(|_| NativeWireError::Storage)?;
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
}

fn default_writer() -> WriterEvidence {
    WriterEvidence {
        fingerprint: 0xabcd,
        generation: 7,
        selector: None,
    }
}

fn stamp(counter: u64, inc: u128) -> Result<SequenceStamp, E2eError> {
    Ok(SequenceStamp::new(
        SequenceCounter::new(counter)?,
        Incarnation::new(inc)?,
    ))
}

fn resp_screen(
    reply_stamp: SequenceStamp,
    outer_commstatus: UStatusCode,
    call_state: CallState,
    observed_method: u32,
) -> ScreenCheck {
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
                state: call_state,
                deadline: 100,
                reply: ReplyExpectation {
                    client_id: CLIENT_ID,
                    sent_stamp: reply_stamp,
                    outer_commstatus,
                },
            },
            observed: CallTenure {
                method: observed_method,
                ..tenure
            },
            response_created: None,
            response_ttl: None,
        },
    )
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
fn setup_precedence_preshifted_spans_and_admission() -> TestResult {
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
    )?);
    assert!(wire.is_ok());
    let mut bad = setup_with(NativeProfile::Topic, 24, 8, None, &DECLARED_ONE)?;
    bad.value_layout.agreement = LayoutAgreement::Divergent;
    assert_eq!(NativeWire::setup(&bad), Err(NativeWireError::Layout));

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
    )?;
    assert_eq!(NativeWire::setup(&bad), Err(NativeWireError::Extent));

    // Missing spans, empty spans for non-zero value, unmerged spans, out-of-bounds spans,
    // and > MAX_RELEASED_SPANS all fail closed with Spans.
    let bad_missing = setup_with(NativeProfile::Topic, 24, 8, None, &DECLARED_ONE)?;
    assert_eq!(NativeWire::setup(&bad_missing), Err(NativeWireError::Spans));
    let bad_empty = setup_with(NativeProfile::Topic, 24, 8, Some(&[]), &DECLARED_ONE)?;
    assert_eq!(NativeWire::setup(&bad_empty), Err(NativeWireError::Spans));
    let touching = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan { offset: 8, size: 8 },
    ];
    let bad_touching = setup_with(NativeProfile::Topic, 24, 8, Some(&touching), &DECLARED_ONE)?;
    assert_eq!(
        NativeWire::setup(&bad_touching),
        Err(NativeWireError::Spans)
    );
    let oob = [FieldSpan {
        offset: 20,
        size: 8,
    }];
    let bad_oob = setup_with(NativeProfile::Topic, 24, 8, Some(&oob), &DECLARED_ONE)?;
    assert_eq!(NativeWire::setup(&bad_oob), Err(NativeWireError::Spans));
    let mut too_many = [FieldSpan { offset: 0, size: 1 }; MAX_RELEASED_SPANS + 1];
    for (idx, item) in too_many.iter_mut().enumerate() {
        item.offset = u32::try_from(idx * 2)?;
    }
    let bad_cap = setup_with(NativeProfile::Topic, 128, 8, Some(&too_many), &DECLARED_ONE)?;
    assert_eq!(NativeWire::setup(&bad_cap), Err(NativeWireError::Spans));

    // Too many declared senders fails closed with Identifier on protected routes.
    let too_many_senders = [SENDER_A; MAX_DECLARED_SENDERS + 1];
    let bad_senders = setup_with(
        NativeProfile::Topic,
        24,
        8,
        Some(&span24),
        &too_many_senders,
    )?;
    assert_eq!(
        NativeWire::setup(&bad_senders),
        Err(NativeWireError::Identifier)
    );

    // Plain ignores spans and declared_senders.
    let plain_req = setup_with(NativeProfile::Plain, 24, 8, None, &[])?;
    assert!(NativeWire::setup(&plain_req).is_ok());

    let mut unsel = setup_with(NativeProfile::Request, 24, 8, Some(&span24), &DECLARED_ONE)?;
    unsel.encoding.registry = RegistryState::Unselected;
    assert_eq!(NativeWire::setup(&unsel), Err(NativeWireError::Identifier));

    // Pre-shifted span origin alignment check: Topic (H = 32) with A = 64 -> gap = 32.
    let split_spans = [
        FieldSpan { offset: 0, size: 4 },
        FieldSpan {
            offset: 8,
            size: 12,
        },
    ];
    let shifted_wire = NativeWire::setup(&setup_with(
        NativeProfile::Topic,
        24,
        64,
        Some(&split_spans),
        &DECLARED_ONE,
    )?)?;
    assert_eq!(
        shifted_wire.covered_spans(),
        &[
            CoveredSpan { offset: 32, len: 4 },
            CoveredSpan {
                offset: 40,
                len: 12
            },
        ]
    );

    // Admission checks on real aligned storage.
    let wire = wire?;
    let buf = Aligned([0u8; 64]);
    let ok_frame = frame_at(&buf.0, 56, 8, 0xf001, Some(default_writer()))?;
    assert_eq!(
        wire.precopy(&ok_frame).map(|p| p.extent()),
        Ok(AdmittedExtent::Value)
    );
    let short_frame = frame_at(&buf.0, 55, 8, 0xf001, Some(default_writer()))?;
    assert_eq!(
        wire.precopy(&short_frame).map(|p| p.extent()),
        Err(NativeWireError::Length)
    );
    // Zero payload_base is refused at ArrivalFrame construction.
    assert_eq!(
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
        ),
        Err(NativeWireError::Storage)
    );
    // Misaligned base (offset +4 for align 8) fails value_identity / precopy.
    let mis_frame = frame_at(&buf.0[4..60], 56, 4, 0xf001, Some(default_writer()))?;
    assert_eq!(
        wire.precopy(&mis_frame).map(|p| p.extent()),
        Err(NativeWireError::Storage)
    );
    let alien = frame_at(&buf.0, 56, 8, 0xf001, None)?;
    assert_eq!(
        wire.precopy(&alien).map(|p| p.extent()),
        Err(NativeWireError::Writer)
    );
    assert_eq!(
        wire.preflight(&ok_frame, &buf.0[..56])?.branch(),
        AccessBranch::Value
    );
    Ok(())
}

#[test]
fn encoding_identifier_boundaries() -> TestResult {
    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
    let mut request = setup_with(NativeProfile::Plain, 24, 8, None, &[])?;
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
    request.route = NativeProfile::Topic;
    request.value_layout.spans = Some(&span24);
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
        let mut protected = setup_with(route, 24, 8, Some(&span24), &DECLARED_ONE)?;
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

        let mut missing_spans = setup_with(route, 24, 8, None, &DECLARED_ONE)?;
        missing_spans.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        assert_eq!(
            NativeWire::setup(&missing_spans),
            Err(NativeWireError::Identifier)
        );

        let mut oversize = setup_with(route, 8192, 8, None, &DECLARED_ONE)?;
        oversize.encoding = EncodingEvidence {
            encoding_id: 0xffff,
            registry: RegistryState::Registered(0xffff),
        };
        assert_eq!(
            NativeWire::setup(&oversize),
            Err(NativeWireError::Identifier)
        );
    }
    Ok(())
}

#[test]
fn matching_registered_identifier_exhaustive_sweep() -> TestResult {
    let span24 = [FieldSpan {
        offset: 0,
        size: 24,
    }];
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
        let mut request = setup_with(route, 24, 8, Some(&span24), &DECLARED_ONE)?;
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
    let reply = NativeWire::setup(&setup_with(
        NativeProfile::Response,
        0,
        1,
        Some(&[]),
        &DECLARED_ONE,
    )?)?;
    let mut header = Aligned([0u8; 48]);
    let f = frame_at(&header.0, 48, 1, 0xf001, Some(default_writer()))?;
    assert_eq!(
        reply.precopy(&f).map(|p| p.extent()),
        Ok(AdmittedExtent::EqualExtent)
    );
    assert_eq!(
        reply.preflight(&f, &header.0)?.branch(),
        AccessBranch::Value
    );
    set(&mut header.0, 29, 1);
    set(&mut header.0, 31, 3);
    assert_eq!(
        AdmittedExtent::EqualExtent.branch(&header.0),
        Ok(AccessBranch::HeaderOnly)
    );
    let staged = StagingBuffer::stage(&header.0).ok_or("staging refused")?;
    assert_eq!(staged.select_branch(), AccessBranch::HeaderOnly);
    assert_eq!(staged.image().len(), 48);
    assert!(StagingBuffer::stage(&[0; 47]).is_none());
    assert_eq!(
        NativeProfile::select_response(48, &header.0),
        Some(AccessBranch::HeaderOnly)
    );
    assert_eq!(
        NativeProfile::select_response(72, &[0; 72]),
        Some(AccessBranch::Value)
    );
    assert_eq!(NativeProfile::select_response(72, &[0; 60]), None);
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
    assert_eq!(
        NativeProfile::Topic.select(&l, &[0; 56]),
        Some(AccessBranch::Value)
    );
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

#[test]
fn protected_lease_full_pipeline_alignment_gap_and_mutation_matrix() -> TestResult {
    // Topic (H = 32, A = 64 -> gap = 32 [32..64)), Value = 32 B:
    //   span 0: [0..8)   -> frame [64..72)
    //   pad  : [8..16)   -> frame [72..80) (unverified)
    //   span 1: [16..24) -> frame [80..88)
    //   tail : [24..32)  -> frame [88..96) (unverified)
    let spans = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan {
            offset: 16,
            size: 8,
        },
    ];
    let st = stamp(42, 0x0011_2233_4455_6677_8899)?;
    for route in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let hdr_len = usize::try_from(route.header_len())?;
        let wire = NativeWire::setup(&setup_with(route, 32, 64, Some(&spans), &DECLARED_TWO)?)?;
        let value_off = usize::try_from(wire.layout().value_offset(route.header_len()))?;
        assert_eq!(value_off, 64);
        let gap = value_off - hdr_len;
        assert_eq!(
            wire.covered_spans(),
            &[
                CoveredSpan {
                    offset: gap,
                    len: 8
                },
                CoveredSpan {
                    offset: gap + 16,
                    len: 8
                },
            ]
        );
        let outer_len = 96usize;
        let mut buf = Aligned([0xA5u8; 96]);
        buf.0[64..72].copy_from_slice(b"ALPHA_01");
        buf.0[80..88].copy_from_slice(b"OMEGA_99");
        let hdr = match route {
            NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                SENDER_A,
                st,
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Request => E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                SENDER_A,
                st,
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Response => E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: SENDER_A,
                    client_id: CLIENT_ID,
                    sent_stamp: st,
                    outcome: ReplyOutcome::Value,
                },
                &buf.0[hdr_len..outer_len],
                wire.covered_spans(),
            )?,
            NativeProfile::Plain => return Err("unexpected plain profile".into()),
        };
        buf.0[..hdr_len].copy_from_slice(hdr.as_bytes());

        let check = match route {
            NativeProfile::Response => resp_screen(st, UStatusCode::OK, CallState::Open, 0x8001),
            _ => ScreenCheck::ingress(WaitPolicy::Idle, SENDER_A),
        };
        let frame = frame_at(&buf.0, 96, 64, 0xf001, Some(default_writer()))?;

        // 1. Valid frame succeeds and exposes ONLY verified span slices.
        let adm = wire.screen(&frame, &check)?.preflight(&buf.0)?;
        assert!(adm.plain_image().is_none());
        let lease = NativeLease::issue_protected(adm)?;
        assert_eq!(lease.owner(), ReturnStatus::Held);
        assert_eq!(lease.header_len(), route.header_len());
        assert_eq!(lease.span_count(), 2);
        assert_eq!(lease.span(0), Some(&b"ALPHA_01"[..]));
        assert_eq!(lease.span(1), Some(&b"OMEGA_99"[..]));
        assert_eq!(lease.span(2), None);
        let baseline_verified = lease.verified();
        assert_eq!(
            lease.release(ReturnTiming::Later).owner(),
            ReturnStatus::Deferred
        );

        // 2. Mutating ANY byte in alignment gap [hdr_len..64), internal pad [72..80), or tail
        //    pad [88..96) STILL passes CRC and equals baseline VerifiedSpans!
        let mut padded = Aligned(buf.0);
        for idx in (hdr_len..64).chain(72..80).chain(88..96) {
            padded.0[idx] ^= 0xff;
        }
        let pad_frame = frame_at(&padded.0, 96, 64, 0xf001, Some(default_writer()))?;
        let pad_adm = wire.screen(&pad_frame, &check)?.preflight(&padded.0)?;
        let pad_lease = NativeLease::issue_protected(pad_adm)?;
        assert_eq!(pad_lease.verified(), baseline_verified);
        let _ = pad_lease.release(ReturnTiming::Immediate);

        // 3. Mutating ANY byte in covered spans [64..72) or [80..88) fails CRC (Corrupt)!
        for covered_idx in [64usize, 71, 80, 87] {
            let mut corrupted = Aligned(buf.0);
            corrupted.0[covered_idx] ^= 0x01;
            let cf = frame_at(&corrupted.0, 96, 64, 0xf001, Some(default_writer()))?;
            let cadm = wire.screen(&cf, &check)?.preflight(&corrupted.0)?;
            assert_eq!(
                NativeLease::issue_protected(cadm),
                Err(BorrowError::Wire(E2eError::Corrupt)),
                "route={route:?} covered_idx={covered_idx}"
            );
        }

        // 4. Detached slice with identical bytes fails postcopy with Storage (address tie!).
        let detached = Aligned(buf.0);
        assert!(matches!(
            wire.screen(&frame, &check)?.preflight(&detached.0),
            Err(NativeWireError::Storage)
        ));

        // 5. Unscreened preflight cannot issue a protected lease.
        let unscr = wire.preflight(&frame, &buf.0)?;
        assert_eq!(
            NativeLease::issue_protected(unscr),
            Err(BorrowError::Unscreened)
        );

        // 6. Wire Data-ID identity checks: undeclared ID and wrong declared ID.
        for (wire_id, expected_err) in [
            (UNDECLARED, BorrowError::Wire(E2eError::UndeclaredId)),
            (SENDER_B, BorrowError::Wire(E2eError::IdentityMismatch)),
        ] {
            let mut wrong_id_buf = Aligned(buf.0);
            let bad_hdr = match route {
                NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                    OriginKind::Topic,
                    wire_id,
                    st,
                    &wrong_id_buf.0[hdr_len..outer_len],
                    wire.covered_spans(),
                )?,
                NativeProfile::Request => E2eProfile1::protect_origin_spans(
                    OriginKind::Request,
                    wire_id,
                    st,
                    &wrong_id_buf.0[hdr_len..outer_len],
                    wire.covered_spans(),
                )?,
                NativeProfile::Response => E2eProfile1::protect_reply_spans(
                    &ReplyDescriptor {
                        server_id: wire_id,
                        client_id: CLIENT_ID,
                        sent_stamp: st,
                        outcome: ReplyOutcome::Value,
                    },
                    &wrong_id_buf.0[hdr_len..outer_len],
                    wire.covered_spans(),
                )?,
                NativeProfile::Plain => return Err("unexpected plain profile".into()),
            };
            wrong_id_buf.0[..hdr_len].copy_from_slice(bad_hdr.as_bytes());
            let wf = frame_at(&wrong_id_buf.0, 96, 64, 0xf001, Some(default_writer()))?;
            let wadm = wire.screen(&wf, &check)?.preflight(&wrong_id_buf.0)?;
            assert_eq!(NativeLease::issue_protected(wadm), Err(expected_err));
        }
    }
    Ok(())
}

#[test]
fn response_echo_row_mismatch_and_non_value_outcomes() -> TestResult {
    let spans = [FieldSpan { offset: 0, size: 8 }];
    let wire = NativeWire::setup(&setup_with(
        NativeProfile::Response,
        8,
        8,
        Some(&spans),
        &DECLARED_ONE,
    )?)?;
    let st = stamp(10, 20)?;
    let check = resp_screen(st, UStatusCode::OK, CallState::Open, 0x8001);

    // Build a 56-byte Value-branch response with illegal non-zero result (row mismatch):
    // MUST fail with Wire(Corrupt) even if wire ID is undeclared!
    let mut bad_row = Aligned([0u8; 56]);
    let failed_out = ReplyOutcome::Failed(RefusalCode::from_code(UCode::NotFound).ok_or("code")?);
    let bad_row_hdr = E2eProfile1::protect_reply_spans(
        &ReplyDescriptor {
            server_id: UNDECLARED,
            client_id: CLIENT_ID,
            sent_stamp: st,
            outcome: failed_out,
        },
        &bad_row.0[48..56],
        wire.covered_spans(),
    )?;
    bad_row.0[..48].copy_from_slice(bad_row_hdr.as_bytes());
    let bf = frame_at(&bad_row.0, 56, 8, 0xf001, Some(default_writer()))?;
    let badm = wire.screen(&bf, &check)?.preflight(&bad_row.0)?;
    assert_eq!(
        NativeLease::issue_protected(badm),
        Err(BorrowError::Wire(E2eError::Corrupt))
    );

    // Echo failures: Misaddressed, Stale (incarnation), WrongCall (counter), OuterStatus.
    let mut val_buf = Aligned([0u8; 56]);
    val_buf.0[48..56].copy_from_slice(b"RESP_VAL");
    let echo_cases = [
        (
            DataId::new(0x9999_9999),
            st,
            UStatusCode::OK,
            BorrowError::Misaddressed,
        ),
        (
            CLIENT_ID,
            stamp(10, 21)?,
            UStatusCode::OK,
            BorrowError::Stale,
        ),
        (
            CLIENT_ID,
            stamp(11, 20)?,
            UStatusCode::OK,
            BorrowError::WrongCall,
        ),
        (
            CLIENT_ID,
            st,
            UStatusCode::INTERNAL,
            BorrowError::OuterStatus,
        ),
    ];
    for (echo_client, echo_stamp, outer_status, expected_err) in echo_cases {
        let hdr = E2eProfile1::protect_reply_spans(
            &ReplyDescriptor {
                server_id: SENDER_A,
                client_id: echo_client,
                sent_stamp: echo_stamp,
                outcome: ReplyOutcome::Value,
            },
            &val_buf.0[48..56],
            wire.covered_spans(),
        )?;
        val_buf.0[..48].copy_from_slice(hdr.as_bytes());
        let ef = frame_at(&val_buf.0, 56, 8, 0xf001, Some(default_writer()))?;
        let echeck = resp_screen(st, outer_status, CallState::Open, 0x8001);
        let eadm = wire.screen(&ef, &echeck)?.preflight(&val_buf.0)?;
        assert_eq!(NativeLease::issue_protected(eadm), Err(expected_err));
    }

    // Verified HeaderOnly error/refusal outcomes return NonValueResponse (never a ProtectedLease).
    for (outcome, outer_status) in [
        (failed_out, UStatusCode::NOT_FOUND),
        (
            ReplyOutcome::FinalRefusal(RefusalKind::Duplicate),
            UStatusCode::ABORTED,
        ),
        (
            ReplyOutcome::AdvisoryRefusal(RefusalKind::Contended),
            UStatusCode::ABORTED,
        ),
    ] {
        let hdr = E2eProfile1::protect_reply_spans(
            &ReplyDescriptor {
                server_id: SENDER_A,
                client_id: CLIENT_ID,
                sent_stamp: st,
                outcome,
            },
            &[],
            &[],
        )?;
        let mut hbuf = Aligned([0u8; 48]);
        hbuf.0.copy_from_slice(hdr.as_bytes());
        let hf = frame_at(&hbuf.0, 48, 8, 0xf001, None)?;
        let hcheck = resp_screen(st, outer_status, CallState::Open, 0x8001);
        let hadm = wire.screen(&hf, &hcheck)?.preflight(&hbuf.0)?;
        assert_eq!(hadm.branch(), AccessBranch::HeaderOnly);
        assert_eq!(
            NativeLease::issue_protected(hadm),
            Err(BorrowError::NonValueResponse(outcome))
        );
    }
    Ok(())
}

#[test]
fn screen_gate_precedence_and_plain_vs_protected_separation() -> TestResult {
    let spans = [FieldSpan { offset: 0, size: 8 }];
    let st = stamp(1, 2)?;
    let mut req = setup_with(NativeProfile::Response, 8, 8, Some(&spans), &DECLARED_ONE)?;
    req.encoding = EncodingEvidence {
        encoding_id: 0xf000,
        registry: RegistryState::Registered(0xf000),
    };
    let reply = NativeWire::setup(&req)?;
    let buf = Aligned([0u8; 56]);
    let bad_frame = frame_at(&buf.0, 56, 8, 0xffff, Some(default_writer()))?;

    // Precedence: Tie > Membership > Clock > Deadline > ResponseAge > Operation > Unprotected.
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
        sender: Some(UNDECLARED),
        response: Some(ResponseScreen {
            call: PendingCall {
                tenure: CallTenure {
                    method: 0x8001,
                    request_id: 1,
                    generation: 1,
                },
                route_method: 0x8001,
                state: CallState::Closed,
                deadline: 100,
                reply: ReplyExpectation {
                    client_id: CLIENT_ID,
                    sent_stamp: st,
                    outer_commstatus: UStatusCode::OK,
                },
            },
            observed: CallTenure {
                method: 0x8001,
                request_id: 1,
                generation: 1,
            },
            response_created: None,
            response_ttl: Some(10),
        }),
    };
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Tie));
    // Claimed call also fails Tie.
    if let Some(ref mut r) = check.response {
        r.call.state = CallState::Claimed;
    }
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Tie));
    // Mismatched observed tenure also fails Tie.
    if let Some(ref mut r) = check.response {
        r.call.state = CallState::Open;
        r.observed.generation = 99;
    }
    assert_eq!(reply.screen(&bad_frame, &check), Err(BorrowError::Tie));
    if let Some(ref mut r) = check.response {
        r.observed.generation = 1;
    }
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::Membership)
    );
    check.sender = Some(SENDER_A);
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
    assert_eq!(
        reply.screen(&bad_frame, &check),
        Err(BorrowError::ResponseAge)
    );
    if let Some(ref mut r) = check.response {
        r.call.deadline = u64::MAX;
        r.response_created = Some(u64::MAX);
    }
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

    // Plain route rejects issue_protected with PlainProfile.
    let plain_wire = NativeWire::setup(&setup_with(NativeProfile::Plain, 8, 8, None, &[])?)?;
    let pbuf = Aligned([0u8; 8]);
    let pf = frame_at(&pbuf.0, 8, 8, 0xf001, Some(default_writer()))?;
    let padm = plain_wire
        .screen(&pf, &ScreenCheck::plain(WaitPolicy::Idle))?
        .preflight(&pbuf.0)?;
    assert_eq!(
        NativeLease::issue_protected(padm),
        Err(BorrowError::PlainProfile)
    );
    Ok(())
}

#[test]
fn private_copy_protected_topic_and_address_tie() -> TestResult {
    let mut src = Aligned([0u8; 64]);
    let mut dst = Aligned([0u8; 64]);
    let st = stamp(3, 4)?;
    let spans = [FieldSpan {
        offset: 0,
        size: 16,
    }];
    let mut req = setup_with(NativeProfile::Topic, 16, 8, Some(&spans), &DECLARED_ONE)?;
    req.access = AccessEvidence {
        path: AccessPath::PrivateCopy(CopyPreparation {
            destination: dst.0.as_ptr().addr() as u64,
            capacity: 64,
            reservation: StorageReservation::Reserved,
            mechanism: CopyMechanism::RaceFree,
        }),
        copy_service: Some(CopyService {
            reader_level: 2,
            service_level: 2,
        }),
    };
    let wire = NativeWire::setup(&req)?;
    src.0[32..48].copy_from_slice(b"PRIVATE_COPY_VAL");
    let hdr = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        SENDER_A,
        st,
        &src.0[32..48],
        wire.covered_spans(),
    )?;
    src.0[..32].copy_from_slice(hdr.as_bytes());
    dst.0[..48].copy_from_slice(&src.0[..48]);

    let frame = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: src.0.as_ptr().addr(),
            payload_align: 8,
            extent: 64,
            initialized_len: 48,
            generation: 7,
            access_class: LoanAccessClass::SourceAccess,
        },
        48,
        PayloadPresence::Present,
        0xf001,
        Some(default_writer()),
    )?;
    let check = ScreenCheck::ingress(WaitPolicy::Idle, SENDER_A);
    let pending = wire.screen(&frame, &check)?.precopy()?;
    // Passing source buffer on copy route fails closed with Storage.
    let (pending, why) = pending.postcopy(&src.0[..48]).err().ok_or("src accepted")?;
    assert_eq!(why, NativeWireError::Storage);
    // Passing offset subslice of destination also fails closed with Storage.
    let (pending, why) = pending
        .postcopy(&dst.0[8..56])
        .err()
        .ok_or("shifted accepted")?;
    assert_eq!(why, NativeWireError::Storage);
    // Passing exact private destination succeeds and issues ProtectedLease.
    let adm = pending.postcopy(&dst.0[..48]).map_err(|(_, w)| w)?;
    assert_eq!(adm.key().base(), src.0.as_ptr().addr() as u64);
    assert_eq!(adm.key().backing(), dst.0.as_ptr().addr() as u64);
    let lease = NativeLease::issue_protected(adm)?;
    assert_eq!(lease.span(0), Some(&b"PRIVATE_COPY_VAL"[..]));
    let _ = lease.release(ReturnTiming::Immediate);
    Ok(())
}

#[test]
fn truncated_slices_and_wrapping_ranges_rejected() -> TestResult {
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
    assert_eq!(
        NativeProfile::Topic.write_branch(&[0u8; 31]),
        Err(NativeWireError::Length)
    );
    assert_eq!(
        NativeProfile::Topic.write_branch(&[0u8; 32]),
        Ok(AccessBranch::Value)
    );
    assert_eq!(
        NativeProfile::Plain.write_branch(&[]),
        Ok(AccessBranch::Value)
    );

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

    // Wrapping LeaseEvidence fails at ArrivalFrame::from_lease_evidence.
    assert_eq!(
        ArrivalFrame::from_lease_evidence(
            LeaseEvidence {
                payload_base: usize::MAX - 7,
                payload_align: 1,
                extent: 8,
                initialized_len: 8,
                generation: 1,
                access_class: LoanAccessClass::Held,
            },
            8,
            PayloadPresence::Present,
            0xf001,
            Some(default_writer()),
        ),
        Err(NativeWireError::Storage)
    );

    // Wrapping CopyPreparation fails is_eligible and permits.
    let l = NativeLayout::new(8, 8)?;
    let wrap_copy = CopyPreparation {
        destination: u64::MAX - 7,
        capacity: 64,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    let buf = Aligned([0u8; 8]);
    let f = frame_at(&buf.0, 8, 8, 0xf001, Some(default_writer()))?;
    assert!(!wrap_copy.is_eligible(&l, 0, None));
    assert!(!wrap_copy.permits(&l, &f, None));
    Ok(())
}
