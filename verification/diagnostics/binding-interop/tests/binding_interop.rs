// SPDX-License-Identifier: Apache-2.0
//! End-to-end zero-copy shared-memory composition tests proving `up-wire-native`, `up-wire-e2e`,
//! `up-core`, and `up-binding-core` compose with zero copies, zero heap allocation in the hot
//! path, zero `unsafe`, Profile 1 CRC-64/XZ protected leases, and zero UB under Miri
//! (Stacked Borrows & Tree Borrows).
//!
//! > `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
//! > `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`
#![forbid(unsafe_code)]

use std::thread;
use up_binding_core::platform::{Align8, Align64, RegionDescriptor, SeqLockCopy, SpscSlotPool};
use up_binding_core::{FrameExtents, FrameLayout, ScrubRef, ZeroizeOnDrop};
use up_core::attributes::TokenBuf;
use up_core::frame::RxHeader;
use up_core::platform::{
    PowerOfTwoAlign, TargetProfile, WordWidth, extent_fits, u32_to_usize, usize_to_u32,
    usize_to_u64,
};
use up_core::time::{Entropy62, EpochMs, TtlMs};
use up_core::{
    EncodingId, LeaseEvidence, LoanAccessClass, MethodAddress, RefusalCode, ReplyAddress,
    RouteSetup, TopicAddress, UAttributesRef, UCode, UPriority, UStatusCode, UUri, UuidIssuer,
    WireFormatId, local_method, local_reply, local_topic, local_uuri, route_setup,
};
use up_wire_e2e::{
    DataId, Incarnation, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
};
use up_wire_native::{
    AccessBranch, AdmittedExtent, ArrivalFrame, BorrowError, CallState, CallTenure, CopyMechanism,
    CopyPlan, CopyPreparation, DeadlineBound, FieldSpan, NativeLayout, NativeLease, NativeProfile,
    NativeWire, NativeWireError, PayloadPresence, PendingCall, ResponseScreen, ReturnStatus,
    ReturnTiming, ScreenCheck, StagingBuffer, StorageReservation, TransmitPath, TransmitState,
    WaitPolicy, WriterEvidence,
};
use up_wire_native_diag_binding_interop::{
    InteropError, NativeView, TelemetryRecord, direct_wire_setup, frame_meta_for_native,
    private_copy_wire_setup, region_descriptor_for_native, screen_from_rx_header,
    seal_protected_header, slot_arrival_frame, verify_abi_agreement, verify_frame_layout_agrees,
    verify_slot_pointer_identity,
};

const TOPIC_URI: UUri = local_uuri!(0x10AB, 1, 1, 0x8001);
const CALLER_URI: UUri = local_uuri!(0x00AA, 1, 1, 0x0000);
const METHOD_URI: UUri = local_uuri!(0x00BB, 1, 1, 0x0007);
const TOPIC_ADDR: TopicAddress<'static> = local_topic!(&TOPIC_URI);
const CALLER_ADDR: ReplyAddress<'static> = local_reply!(&CALLER_URI);
const METHOD_ADDR: MethodAddress<'static> = local_method!(&METHOD_URI);
const ROUTE_SETUP_8: RouteSetup = route_setup!(DirectTrustedSealed, Bidirectional, 8, 128);
const NATIVE_WIRE_FORMAT: WireFormatId = WireFormatId(0x4E57);
const UNDECLARED_SENDER: DataId = DataId::new(0xdead_beef);

fn sample_telemetry() -> TelemetryRecord {
    TelemetryRecord {
        timestamp_ns: 0x0123_4567_89AB_CDEF,
        speed_mm_s: 27_778,
        yaw_rate_mrad_s: -142,
        steering_angle_mdeg: -3_250,
        gear: 4,
        status_flags: 0xA5,
        odometer_mm: 987_654_321_000,
    }
}

fn sample_stamp(counter: u64, inc: u128) -> Result<SequenceStamp, InteropError> {
    Ok(SequenceStamp::new(
        SequenceCounter::new(counter)?,
        Incarnation::new(inc)?,
    ))
}

fn sample_response_screen(
    sent_stamp: SequenceStamp,
    outer_commstatus: UStatusCode,
    call_deadline: u64,
    response_created: Option<u64>,
    response_ttl: Option<u64>,
) -> ResponseScreen {
    let tenure = CallTenure {
        method: 0x8001,
        request_id: 7,
        generation: 1,
    };
    ResponseScreen {
        call: PendingCall {
            tenure,
            route_method: 0x8001,
            state: CallState::Open,
            deadline: call_deadline,
            reply: ReplyExpectation {
                client_id: TelemetryRecord::CLIENT_ID,
                sent_stamp,
                outer_commstatus,
            },
        },
        observed: tenure,
        response_created,
        response_ttl,
    }
}

/// 1. Producer-to-consumer zero-copy agreed-layout Plain flow through `SpscSlotPool`,
///    verifying exact pointer identity, `NativeWire::screen`, `NativeView` field slices,
///    `NativeLease::issue_plain`, `TransmitState` zero-copy transitions, and volatile drop scrub.
#[test]
fn producer_to_consumer_zero_copy_plain_flow_and_volatile_scrub() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let abi = TelemetryRecord::abi_descriptor()?;
    let align8 = PowerOfTwoAlign::new(8).ok_or(InteropError::MisalignedView)?;
    let align64 = PowerOfTwoAlign::new(64).ok_or(InteropError::MisalignedView)?;
    verify_abi_agreement(
        layout,
        &abi,
        64,
        align64,
        align8,
        TargetProfile::HOST.endian,
    )?;

    let wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;

    let mut pool = SpscSlotPool::<2, 64, Align64>::new();
    let (mut tx, mut rx) = pool.split();

    let created = EpochMs::from_millis(1_800_000_000_000);
    let now = EpochMs::from_millis(1_800_000_000_250);
    let mut issuer = UuidIssuer::EMPTY;
    let msg_id = issuer
        .issue_next(created, Entropy62::from_u64_masked(101))
        .map_err(|_| InteropError::AbiMismatch)?;

    let mut secret_token = TokenBuf::<32>::from_bytes(b"zero-copy-session-secret")
        .map_err(|_| InteropError::AbiMismatch)?;
    let attrs_ref = UAttributesRef::publish(msg_id, TOPIC_ADDR)?
        .with_priority(UPriority::CS4)
        .with_ttl(TtlMs::SEC_5.as_millis())
        .with_encoding(EncodingId(1))
        .with_token(secret_token.expose_secret());
    let mut frame_meta = frame_meta_for_native::<32, 0>(
        &attrs_ref,
        TelemetryRecord::SIZE_BYTES,
        NATIVE_WIRE_FORMAT,
    )?;
    let rx_header = RxHeader::from_meta(&frame_meta);
    assert_eq!(
        rx_header.payload_len(),
        Some(u32::try_from(TelemetryRecord::SIZE_BYTES).map_err(|_| InteropError::OutOfBounds)?)
    );

    // Producer side: claim aligned slot, track zero-copy TransmitState, write in place, publish.
    let expected = sample_telemetry();
    let mut slot_write = tx.try_claim()?;
    let tx_slot_idx = slot_write.slot_index();
    let tx_base_addr = slot_write.base_addr();
    assert_eq!(tx_base_addr % 64, 0);

    let granted = TransmitState::Pending.grant(&wire, TransmitPath::ZeroCopy)?;
    let written = expected.write_into_bytes(slot_write.as_mut_slice())?;
    assert_eq!(written, TelemetryRecord::SIZE_BYTES);
    let written_slice = slot_write
        .as_mut_slice()
        .get(..written)
        .ok_or(InteropError::OutOfBounds)?;
    let initialized = granted.write_once(&wire, written_slice)?;
    assert_eq!(initialized.transmit()?, TransmitState::Sent { copies: 0 });
    slot_write.commit(written)?;

    // Consumer side: dequeue SlotRead, verify pointer identity, screen, admit, view, lease.
    let slot_read = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    assert_eq!(slot_read.slot_index(), tx_slot_idx);
    let rx_base_addr = slot_read.base_addr();
    assert_eq!(rx_base_addr, tx_base_addr);

    let slot_bytes = slot_read.as_bytes();
    verify_slot_pointer_identity(rx_base_addr, 64, slot_bytes, 0)?;

    let arrival_frame = slot_arrival_frame(slot_bytes, 64, 8, 1, TelemetryRecord::ENCODING_PLAIN)?;
    let screen_check = screen_from_rx_header(rx_header, now, Some(100), 500, None, None)?;
    let admitted = wire
        .screen(&arrival_frame, &screen_check)?
        .preflight(slot_bytes)?;
    assert!(admitted.is_screened());
    assert_eq!(admitted.branch(), AccessBranch::Value);

    // Zero-copy pointer identity on plain_image, NativeView, and every field slice.
    let plain_img = admitted
        .plain_image()
        .ok_or(InteropError::ProtectedUnverified)?;
    verify_slot_pointer_identity(tx_base_addr, 64, plain_img, 0)?;
    let view = NativeView::from_admitted(&admitted)?;
    assert_eq!(view.value_ptr_addr(), tx_base_addr);
    assert_eq!(view.value_offset(), 0);
    assert_eq!(view.profile(), NativeProfile::Plain);
    assert_eq!(view.layout(), layout);
    assert!(view.header_bytes().is_empty());

    let ts_slice = view.field_slice(TelemetryRecord::SPAN_TIMESTAMP, 8)?;
    let speed_slice = view.field_slice(TelemetryRecord::SPAN_SPEED, 4)?;
    let odo_slice = view.field_slice(TelemetryRecord::SPAN_ODOMETER, 8)?;
    verify_slot_pointer_identity(tx_base_addr, 64, ts_slice, 0)?;
    verify_slot_pointer_identity(tx_base_addr, 64, speed_slice, 8)?;
    verify_slot_pointer_identity(tx_base_addr, 64, odo_slice, 24)?;

    let decoded = TelemetryRecord::decode_view(&view)?;
    assert_eq!(decoded, expected);

    // Issue and release the move-only Plain lease.
    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(lease.owner(), ReturnStatus::Held);
    assert_eq!(lease.key().base(), usize_to_u64(tx_base_addr));
    assert_eq!(lease.key().backing(), usize_to_u64(tx_base_addr));
    let returned = lease.release(ReturnTiming::Immediate);
    assert_eq!(returned.owner(), ReturnStatus::Returned);

    // Release SlotRead -> triggers consumer-side word-wide volatile erasure of the slot.
    slot_read.release();

    // Scrub owned `up-core` FrameMeta and TokenBuf via `ZeroizeOnDrop`.
    {
        let _meta_guard = ZeroizeOnDrop::new(&mut frame_meta);
        let _tok_guard = ZeroizeOnDrop::new(&mut secret_token);
    }
    assert!(secret_token.is_empty());
    assert!(frame_meta.attributes().expose_token().is_none());

    // Reclaim the exact released slot from `free_ring` and verify every byte was volatile-zeroed.
    let mut reclaimed = tx.try_claim()?;
    assert_eq!(reclaimed.slot_index(), tx_slot_idx);
    assert_eq!(reclaimed.base_addr(), tx_base_addr);
    assert!(reclaimed.as_mut_slice().iter().all(|&b| b == 0));
    reclaimed.abort();
    Ok(())
}

/// 2. Zero-copy `TxEnvelope` + `RxPin` composition with in-slot metadata prefix and base-relative
///    aligned `TelemetryRecord` payload (`FrameLayout` + `NativeWire` agreement).
#[test]
fn tx_envelope_and_rx_pin_zero_copy_metadata_plus_aligned_native_payload()
-> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;
    let expected = sample_telemetry();

    let pool = SpscSlotPool::<2, 128, Align8>::new();
    let (mut tx, mut rx) = pool.try_split()?;
    let slot = tx.try_claim()?;
    let tx_base = slot.base_addr();

    // 19-byte metadata forces a 5-byte alignment gap so payload sits at offset 24 (8-byte aligned).
    let metadata = *b"up-meta-19-byte-hdr";
    let agreed_layout =
        verify_frame_layout_agrees(&ROUTE_SETUP_8, &wire, tx_base, 128, metadata.len())?;
    assert_eq!(agreed_layout.payload_offset(), 24);
    assert_eq!(agreed_layout.pad_len(), 5);

    let mut env = slot.envelope(
        &ROUTE_SETUP_8,
        metadata.len(),
        Some(TelemetryRecord::SIZE_BYTES),
    )?;
    assert_eq!(*env.layout(), agreed_layout);
    env.write_metadata(&metadata)?;
    let written = env.fill_payload_writer(|w| {
        let n = expected.write_into_slot_writer(w)?;
        if n != TelemetryRecord::SIZE_BYTES {
            return Err(RefusalCode::INTERNAL);
        }
        Ok(())
    })?;
    assert_eq!(written, TelemetryRecord::SIZE_BYTES);
    env.commit_no_prefix()?;

    // Receive as `Send + Sync` `RxPin`, slice with verified `FrameLayout`, and prove pointer identity.
    let pin = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?.pin()?;
    let raw_slot = pin.payload().ok_or(RefusalCode::DATA_LOSS)?;
    verify_slot_pointer_identity(tx_base, 128, raw_slot, 0)?;

    let rx_layout =
        FrameLayout::verify_received(&ROUTE_SETUP_8, tx_base, 128, agreed_layout.extents())?;
    let payload_offset = rx_layout.payload_offset();
    let payload_end = payload_offset
        .checked_add(TelemetryRecord::SIZE_BYTES)
        .ok_or(InteropError::OutOfBounds)?;
    let rx_meta = raw_slot
        .get(..metadata.len())
        .ok_or(InteropError::OutOfBounds)?;
    let rx_payload = raw_slot
        .get(payload_offset..payload_end)
        .ok_or(InteropError::OutOfBounds)?;
    assert_eq!(rx_meta, &metadata);
    verify_slot_pointer_identity(tx_base, 128, rx_payload, payload_offset)?;

    let frame = slot_arrival_frame(rx_payload, TelemetryRecord::SIZE_BYTES, 8, 2, 0)?;
    let screen = ScreenCheck::plain(WaitPolicy::Idle);
    let admitted = wire.screen(&frame, &screen)?.preflight(rx_payload)?;
    let view = NativeView::from_admitted(&admitted)?;
    verify_slot_pointer_identity(tx_base, 128, view.value_bytes(), payload_offset)?;
    assert_eq!(TelemetryRecord::decode_view(&view)?, expected);

    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(
        lease.key().base(),
        usize_to_u64(tx_base.saturating_add(payload_offset))
    );
    let _ = lease.release(ReturnTiming::Immediate);

    // Dropping `RxPin` runs consumer-side volatile zeroing on the entire 128-byte slot.
    drop(pin);
    let mut reclaimed = tx.try_claim()?;
    assert_eq!(reclaimed.base_addr(), tx_base);
    assert!(reclaimed.as_mut_slice().iter().all(|&b| b == 0));
    reclaimed.abort();
    Ok(())
}

/// 3. Protected Topic (`H = 32`), Request (`H = 48`), and Response (`H = 48`) zero-copy SPSC
///    composition: verifies single-pass `SlotWriter::backfill_prefix_with` Profile 1 CRC-64/XZ
///    sealing, no-value-view-before-CRC (`plain_image().is_none()` and `ProtectedUnverified`),
///    mandatory `NativeLease::issue_plain` refusal (`ProtectedProfile`), AND Profile 1 verified
///    `ProtectedLease` issuance with zero-copy span pointer identity directly in the SPSC slot.
#[test]
fn protected_topic_request_response_zero_copy_and_crc_leases() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let expected = sample_telemetry();
    let stamp = sample_stamp(42, 0x0011_2233_4455_6677_8899)?;
    let mut pool = SpscSlotPool::<2, 128, Align64>::new();
    let (mut tx, mut rx) = pool.split();

    for profile in [
        NativeProfile::Topic,
        NativeProfile::Request,
        NativeProfile::Response,
    ] {
        let hdr_len = u32_to_usize(profile.header_len());
        let outer_u64 = layout.extent(profile.header_len()).outer_len();
        let outer_len = usize::try_from(outer_u64).map_err(|_| InteropError::OutOfBounds)?;
        assert_eq!(
            outer_len,
            hdr_len.saturating_add(TelemetryRecord::SIZE_BYTES)
        );

        let wire = NativeWire::setup(&direct_wire_setup(
            profile,
            layout,
            TelemetryRecord::ENCODING_PROTECTED,
            Some(&TelemetryRecord::RELEASED_SPANS),
            &TelemetryRecord::DECLARED_SENDERS,
        ))?;

        let mut slot_write = tx.try_claim()?;
        let tx_base = slot_write.base_addr();
        let (written, ()) = slot_write
            .write_with(|w| -> Result<(), InteropError> {
                w.put_zeros(hdr_len)?;
                let _ = expected.write_into_slot_writer(w)?;
                w.backfill_prefix_with(hdr_len, |hdr, body| -> Result<(), InteropError> {
                    assert_eq!(body.len(), TelemetryRecord::SIZE_BYTES);
                    seal_protected_header(
                        hdr,
                        body,
                        profile,
                        wire.covered_spans(),
                        TelemetryRecord::SENDER_ID,
                        TelemetryRecord::CLIENT_ID,
                        stamp,
                        ReplyOutcome::Value,
                    )
                })
                .map_err(|err| {
                    err.into_closure_error()
                        .unwrap_or(InteropError::OutOfBounds)
                })
            })
            .map_err(|err| {
                err.into_closure_error()
                    .unwrap_or(InteropError::OutOfBounds)
            })?;
        assert_eq!(written, outer_len);

        let tx_state = TransmitState::Pending
            .grant(&wire, TransmitPath::ZeroCopy)?
            .write_once(
                &wire,
                slot_write
                    .as_mut_slice()
                    .get(..written)
                    .ok_or(InteropError::OutOfBounds)?,
            )?;
        assert_eq!(tx_state.transmit()?, TransmitState::Sent { copies: 0 });
        slot_write.commit(written)?;

        let slot_read = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
        let bytes = slot_read.as_bytes();
        verify_slot_pointer_identity(tx_base, 128, bytes, 0)?;

        let frame = slot_arrival_frame(bytes, 128, 8, 3, TelemetryRecord::ENCODING_PROTECTED)?;
        let timely = DeadlineBound {
            limit: 2_000,
            observed: Some(1_000),
        };
        let wait = WaitPolicy::Bounded {
            operation: timely,
            ttl: Some(timely),
        };
        let screen = match profile {
            NativeProfile::Response => ScreenCheck::response(
                wait,
                TelemetryRecord::SENDER_ID,
                sample_response_screen(stamp, UStatusCode::OK, 2_000, Some(900), Some(500)),
            ),
            _ => ScreenCheck::ingress(wait, TelemetryRecord::SENDER_ID),
        };

        // First admission: prove no value view prior to CRC and Plain lease refusal.
        let admitted_plain_check = wire.screen(&frame, &screen)?.preflight(bytes)?;
        assert!(admitted_plain_check.is_screened());
        assert_eq!(admitted_plain_check.branch(), AccessBranch::Value);
        assert!(admitted_plain_check.plain_image().is_none());
        assert_eq!(
            NativeView::from_admitted(&admitted_plain_check),
            Err(InteropError::ProtectedUnverified)
        );
        assert_eq!(
            NativeLease::issue_plain(admitted_plain_check),
            Err(BorrowError::ProtectedProfile)
        );

        // Second admission: verify Profile 1 CRC-64/XZ and issue zero-copy ProtectedLease.
        let admitted_protected = wire.screen(&frame, &screen)?.preflight(bytes)?;
        let lease = NativeLease::issue_protected(admitted_protected)?;
        assert_eq!(lease.owner(), ReturnStatus::Held);
        assert_eq!(lease.span_count(), 2);
        let span0 = lease.span(0).ok_or(InteropError::InvalidFieldSpan)?;
        let span1 = lease.span(1).ok_or(InteropError::InvalidFieldSpan)?;
        verify_slot_pointer_identity(tx_base, 128, span0, hdr_len)?;
        verify_slot_pointer_identity(tx_base, 128, span1, hdr_len.saturating_add(24))?;
        assert_eq!(TelemetryRecord::decode_protected_lease(&lease)?, expected);
        let returned = lease.release(ReturnTiming::Immediate);
        assert_eq!(returned.owner(), ReturnStatus::Returned);

        slot_read.release();
        let mut wiped = tx.try_claim()?;
        assert_eq!(wiped.base_addr(), tx_base);
        assert!(wiped.as_mut_slice().iter().all(|&b| b == 0));
        wiped.abort();
    }
    Ok(())
}

/// 4. Fail-closed truncation (`< H` and `< 48`), misaligned/out-of-bounds field access,
///    unordered spans, live address tie rejection, and unscreened lease refusal.
#[test]
fn fail_closed_truncation_alignment_and_field_bounds() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let topic_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Topic,
        layout,
        TelemetryRecord::ENCODING_PROTECTED,
        Some(&TelemetryRecord::RELEASED_SPANS),
        &TelemetryRecord::DECLARED_SENDERS,
    ))?;
    let resp_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Response,
        layout,
        TelemetryRecord::ENCODING_PROTECTED,
        Some(&TelemetryRecord::RELEASED_SPANS),
        &TelemetryRecord::DECLARED_SENDERS,
    ))?;
    let plain_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;

    let mut pool = SpscSlotPool::<2, 128, Align64>::new();
    let (mut tx, mut rx) = pool.split();

    for bad_len in [0usize, 16, 31, 32, 47, 63, 79] {
        let mut slot_w = tx.try_claim()?;
        slot_w.as_mut_slice().fill(0x33);
        slot_w.commit(bad_len)?;

        let slot_r = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
        let bytes = slot_r.as_bytes();
        let topic_frame =
            slot_arrival_frame(bytes, 128, 8, 1, TelemetryRecord::ENCODING_PROTECTED)?;
        assert_eq!(
            topic_wire.preflight(&topic_frame, bytes).err(),
            Some(NativeWireError::Length)
        );
        if bad_len < 48 {
            assert_eq!(
                NativeProfile::Response.write_branch(bytes),
                Err(NativeWireError::Length)
            );
            assert_eq!(StagingBuffer::stage(bytes), None);
            assert_eq!(
                AdmittedExtent::HeaderOnly.branch(bytes),
                Err(NativeWireError::Length)
            );
            assert_eq!(
                AdmittedExtent::EqualExtent.branch(bytes),
                Err(NativeWireError::Length)
            );
        }
        let resp_frame = slot_arrival_frame(bytes, 128, 8, 1, TelemetryRecord::ENCODING_PROTECTED)?;
        assert_eq!(
            resp_wire.preflight(&resp_frame, bytes).err(),
            Some(NativeWireError::Length)
        );
        slot_r.release();
    }

    // Negative check on zero-copy pointer identity verifier: a copied stack buffer MUST fail.
    let copy_buf = [0u8; 32];
    let slot_probe = tx.try_claim()?;
    let probe_base = slot_probe.base_addr();
    assert_eq!(
        verify_slot_pointer_identity(probe_base, 128, &copy_buf, 0),
        Err(InteropError::PointerIdentityMismatch)
    );
    slot_probe.abort();

    // (b) Misaligned base address rejected by `NativeWire::value_identity` and `FrameLayout::verify_received`.
    let mut slot_w = tx.try_claim()?;
    let expected = sample_telemetry();
    let written = expected.write_into_bytes(slot_w.as_mut_slice())?;
    slot_w.commit(written)?;
    let slot_r = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    let bytes = slot_r.as_bytes();
    let aligned_base = bytes.as_ptr().addr();
    let misaligned_frame = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: aligned_base.saturating_add(4),
            payload_align: 4,
            extent: 124,
            initialized_len: 32,
            generation: 1,
            access_class: LoanAccessClass::Held,
        },
        32,
        PayloadPresence::Present,
        TelemetryRecord::ENCODING_PLAIN,
        Some(WriterEvidence {
            fingerprint: TelemetryRecord::FINGERPRINT,
            generation: TelemetryRecord::GENERATION,
            selector: None,
        }),
    )?;
    assert_eq!(
        plain_wire.value_identity(&misaligned_frame),
        Err(NativeWireError::Storage)
    );
    assert_eq!(
        plain_wire.preflight(&misaligned_frame, bytes).err(),
        Some(NativeWireError::Storage)
    );
    assert_eq!(
        FrameLayout::verify_received(
            &ROUTE_SETUP_8,
            aligned_base,
            128,
            FrameExtents {
                prefix_len: 0,
                metadata_len: 4,
                payload_offset: 4,
                payload_len: Some(32),
            },
        ),
        Err(RefusalCode::INVALID_ARGUMENT)
    );

    // (c) Detached copy buffer rejected by live address tie in `postcopy`.
    let valid_frame = slot_arrival_frame(bytes, 128, 8, 1, TelemetryRecord::ENCODING_PLAIN)?;
    assert_eq!(
        plain_wire.preflight(&valid_frame, &copy_buf).err(),
        Some(NativeWireError::Storage)
    );

    // (d) Valid admission on aligned slot, then reject misaligned/OOB/empty/non-merged field reads.
    let unscreened = plain_wire.preflight(&valid_frame, bytes)?;
    let view = NativeView::from_admitted(&unscreened)?;

    assert_eq!(
        view.field_slice(FieldSpan { offset: 2, size: 8 }, 8),
        Err(InteropError::MisalignedView)
    );
    assert_eq!(
        view.read_i32_le(FieldSpan { offset: 1, size: 4 }),
        Err(InteropError::MisalignedView)
    );
    assert_eq!(
        view.field_slice(FieldSpan { offset: 0, size: 4 }, 3),
        Err(InteropError::MisalignedView)
    );
    assert_eq!(
        view.field_slice(
            FieldSpan {
                offset: 28,
                size: 8
            },
            4
        ),
        Err(InteropError::OutOfBounds)
    );
    assert_eq!(
        view.field_slice(
            FieldSpan {
                offset: u32::MAX,
                size: 8,
            },
            1,
        ),
        Err(InteropError::OutOfBounds)
    );
    assert_eq!(
        view.field_slice(FieldSpan { offset: 0, size: 0 }, 1),
        Err(InteropError::InvalidFieldSpan)
    );
    assert_eq!(
        view.read_u64_le(FieldSpan { offset: 0, size: 4 }),
        Err(InteropError::InvalidFieldSpan)
    );
    assert_eq!(
        view.read_header_field_be(0, 4),
        Err(InteropError::TruncatedHeader)
    );
    let unmerged = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan { offset: 8, size: 4 },
    ];
    assert_eq!(
        view.verify_released_spans(&unmerged),
        Err(InteropError::InvalidFieldSpan)
    );
    // Unscreened admission MUST NOT bypass `NativeWire::screen` to obtain a lease.
    assert_eq!(
        NativeLease::issue_plain(unscreened),
        Err(BorrowError::Unscreened)
    );

    slot_r.release();
    Ok(())
}

/// 5. Stale / expired TTL screening across `up-core` `RxHeader` and `up-wire-native` `ScreenCheck`
///    (deadline, wall clock missing, response age, monotonic op timeout, undeclared sender,
///    unmatched call tenure, and unprotected encoding).
#[test]
fn stale_ttl_and_screening_refusals() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let resp_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Response,
        layout,
        TelemetryRecord::ENCODING_PROTECTED,
        Some(&TelemetryRecord::RELEASED_SPANS),
        &TelemetryRecord::DECLARED_SENDERS,
    ))?;
    let plain_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;
    let stamp = sample_stamp(1, 2)?;

    let created = EpochMs::from_millis(1_800_000_000_000);
    let mut issuer = UuidIssuer::EMPTY;
    let req_id = issuer
        .issue_next(created, Entropy62::from_u64_masked(7))
        .map_err(|_| InteropError::AbiMismatch)?;
    let resp_id = issuer
        .issue_next(created, Entropy62::from_u64_masked(8))
        .map_err(|_| InteropError::AbiMismatch)?;

    let req_attrs = UAttributesRef::request(req_id, CALLER_ADDR, METHOD_ADDR, 1_000)?
        .with_encoding(EncodingId(1));
    let req_meta = frame_meta_for_native::<0, 0>(&req_attrs, 80, NATIVE_WIRE_FORMAT)?;
    let req_header = RxHeader::from_meta(&req_meta);

    // `up-core` fails closed when wall clock advances past `created + ttl`.
    let expired_now = EpochMs::from_millis(1_800_000_001_001);
    assert!(req_header.is_expired_at(expired_now));
    assert_eq!(
        screen_from_rx_header(
            req_header,
            expired_now,
            Some(50),
            100,
            Some(TelemetryRecord::SENDER_ID),
            Some(sample_response_screen(
                stamp,
                UStatusCode::OK,
                expired_now.as_millis().saturating_add(1_000),
                None,
                None,
            )),
        ),
        Err(InteropError::TtlExpired)
    );

    let mut pool = SpscSlotPool::<1, 128, Align64>::new();
    let (mut tx, mut rx) = pool.split();
    let mut slot_w = tx.try_claim()?;
    let hdr_len = u32_to_usize(NativeProfile::Response.header_len());
    let (written, ()) = slot_w
        .write_with(|w| -> Result<(), InteropError> {
            w.put_zeros(hdr_len)?;
            let _ = sample_telemetry().write_into_slot_writer(w)?;
            w.backfill_prefix_with(hdr_len, |hdr, body| -> Result<(), InteropError> {
                seal_protected_header(
                    hdr,
                    body,
                    NativeProfile::Response,
                    resp_wire.covered_spans(),
                    TelemetryRecord::SENDER_ID,
                    TelemetryRecord::CLIENT_ID,
                    stamp,
                    ReplyOutcome::Value,
                )
            })
            .map_err(|err| {
                err.into_closure_error()
                    .unwrap_or(InteropError::OutOfBounds)
            })
        })
        .map_err(|err| {
            err.into_closure_error()
                .unwrap_or(InteropError::OutOfBounds)
        })?;
    slot_w.commit(written)?;
    let slot_r = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    let frame = slot_arrival_frame(
        slot_r.as_bytes(),
        128,
        8,
        1,
        TelemetryRecord::ENCODING_PROTECTED,
    )?;

    let valid_screen = ScreenCheck::response(
        WaitPolicy::Bounded {
            operation: DeadlineBound {
                limit: 200,
                observed: Some(100),
            },
            ttl: Some(DeadlineBound {
                limit: 5_000,
                observed: Some(2_000),
            }),
        },
        TelemetryRecord::SENDER_ID,
        sample_response_screen(
            stamp,
            UStatusCode::OK,
            5_000,
            resp_id.created_at().map(EpochMs::as_millis),
            Some(1_000),
        ),
    );

    // Closed / unmatched call tenure -> `BorrowError::Tie`.
    let mut bad_tie = valid_screen.clone();
    if let Some(ref mut r) = bad_tie.response {
        r.call.state = CallState::Closed;
    }
    assert_eq!(resp_wire.screen(&frame, &bad_tie), Err(BorrowError::Tie));

    // Undeclared sender -> `BorrowError::Membership`.
    let mut bad_sender = valid_screen.clone();
    bad_sender.sender = Some(UNDECLARED_SENDER);
    assert_eq!(
        resp_wire.screen(&frame, &bad_sender),
        Err(BorrowError::Membership)
    );

    // Missing wall-clock read -> `BorrowError::Clock`.
    let mut no_clock = valid_screen.clone();
    no_clock.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 200,
            observed: Some(100),
        },
        ttl: Some(DeadlineBound {
            limit: 5_000,
            observed: None,
        }),
    };
    assert_eq!(resp_wire.screen(&frame, &no_clock), Err(BorrowError::Clock));

    // Wall clock past call deadline -> `BorrowError::Deadline`.
    let mut past_deadline = valid_screen.clone();
    if let Some(ref mut r) = past_deadline.response {
        r.call.deadline = 1_999;
    }
    assert_eq!(
        resp_wire.screen(&frame, &past_deadline),
        Err(BorrowError::Deadline)
    );

    // Response aged past matched request TTL (`1_000 + 500 < 2_000`) -> `BorrowError::ResponseAge`.
    let mut aged_resp = valid_screen.clone();
    if let Some(ref mut r) = aged_resp.response {
        r.response_created = Some(1_000);
        r.response_ttl = Some(500);
    }
    assert_eq!(
        resp_wire.screen(&frame, &aged_resp),
        Err(BorrowError::ResponseAge)
    );

    // Monotonic operation bound missed -> `BorrowError::Operation`.
    let mut slow_op = valid_screen.clone();
    slow_op.wait = WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 99,
            observed: Some(100),
        },
        ttl: Some(DeadlineBound {
            limit: 5_000,
            observed: Some(2_000),
        }),
    };
    if let Some(ref mut r) = slow_op.response {
        r.response_created = Some(1_500);
    }
    assert_eq!(
        resp_wire.screen(&frame, &slow_op),
        Err(BorrowError::Operation)
    );

    // Wrong encoding on protected response -> `BorrowError::Unprotected`.
    let mut ok_age = valid_screen.clone();
    if let Some(ref mut r) = ok_age.response {
        r.response_created = Some(1_500);
    }
    let wrong_enc_frame = slot_arrival_frame(slot_r.as_bytes(), 128, 8, 1, 0xf002)?;
    assert_eq!(
        resp_wire.screen(&wrong_enc_frame, &ok_age),
        Err(BorrowError::Unprotected)
    );

    // Expired TTL on Plain route -> `BorrowError::Deadline`.
    let plain_expired = ScreenCheck::plain(WaitPolicy::Bounded {
        operation: DeadlineBound {
            limit: 100,
            observed: Some(100),
        },
        ttl: Some(DeadlineBound {
            limit: 1_000,
            observed: Some(1_001),
        }),
    });
    let plain_slice = slot_r
        .as_bytes()
        .get(..32)
        .ok_or(InteropError::OutOfBounds)?;
    let plain_frame = slot_arrival_frame(plain_slice, 128, 8, 1, 0)?;
    assert_eq!(
        plain_wire.screen(&plain_frame, &plain_expired),
        Err(BorrowError::Deadline)
    );

    slot_r.release();
    Ok(())
}

/// 6. SPSC ring full backpressure + abort-without-publish (both `SlotWrite::abort` and
///    `TxEnvelope::abort` + `TransmitState::abandon`): verifies volatile scrubbing and zero
///    leaked slot capacity.
#[test]
fn spsc_backpressure_and_abort_without_publish_scrubs_and_reclaims() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;

    let mut pool = SpscSlotPool::<2, 64, Align64>::new();
    let (mut tx, mut rx) = pool.split();

    let mut s0 = tx.try_claim()?;
    let _ = sample_telemetry().write_into_bytes(s0.as_mut_slice())?;
    s0.commit(TelemetryRecord::SIZE_BYTES)?;

    let mut s1 = tx.try_claim()?;
    let _ = sample_telemetry().write_into_bytes(s1.as_mut_slice())?;
    s1.commit(TelemetryRecord::SIZE_BYTES)?;

    assert_eq!(tx.try_claim().err(), Some(RefusalCode::RESOURCE_EXHAUSTED));

    let r0 = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    let r0_idx = r0.slot_index();
    let r0_base = r0.base_addr();
    r0.release();

    let mut aborted = tx.try_claim()?;
    assert_eq!(aborted.slot_index(), r0_idx);
    assert_eq!(aborted.base_addr(), r0_base);
    aborted.as_mut_slice().fill(0xDE);
    let granted = TransmitState::Pending.grant(&wire, TransmitPath::ZeroCopy)?;
    assert_eq!(granted.abandon()?, TransmitState::Returned);
    aborted.abort();

    let mut reclaimed = tx.try_claim()?;
    assert_eq!(reclaimed.slot_index(), r0_idx);
    assert_eq!(reclaimed.base_addr(), r0_base);
    assert!(reclaimed.as_mut_slice().iter().all(|&b| b == 0));

    let mut env = reclaimed.envelope(&ROUTE_SETUP_8, 8, Some(TelemetryRecord::SIZE_BYTES))?;
    env.write_metadata(b"SECRET01")?;
    let _ = env.fill_payload_writer(|w| {
        let _ = sample_telemetry().write_into_slot_writer(w)?;
        Ok(())
    })?;
    env.abort();

    let mut reclaimed_again = tx.try_claim()?;
    assert_eq!(reclaimed_again.slot_index(), r0_idx);
    assert!(reclaimed_again.as_mut_slice().iter().all(|&b| b == 0));
    reclaimed_again.abort();

    let r1 = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    r1.release();
    assert!(rx.try_receive().is_none());

    let mut stack_buf = [0xAAu8; 32];
    {
        let mut guard = ScrubRef::new(&mut stack_buf);
        let _ = sample_telemetry().write_into_bytes(&mut *guard)?;
    }
    assert_eq!(stack_buf, [0u8; 32]);
    Ok(())
}

/// 7. Atomic shared-memory region/descriptor geometry matching `up-wire-native` power-of-two
///    alignment, `AtomicMappedArena` / `RegionDescriptor` overflow/disjointness checks, and
///    atomic `SeqLockCopy` + `CopyPreparation` + `CopyPlan` private-copy composition with zero
///    caller `unsafe`.
#[test]
fn region_descriptor_geometry_overflow_and_atomic_seqlock_private_copy() -> Result<(), InteropError>
{
    let layout = TelemetryRecord::layout()?;
    let align8 = PowerOfTwoAlign::new(8).ok_or(InteropError::MisalignedView)?;
    let line64 = PowerOfTwoAlign::new(64).ok_or(InteropError::MisalignedView)?;

    let plain_desc = region_descriptor_for_native(4, layout, NativeProfile::Plain, None)?;
    assert_eq!(plain_desc.slot_len, 32);
    assert_eq!(plain_desc.stride, 32);
    assert_eq!(plain_desc.align, align8);
    assert!(plain_desc.is_geometry_valid());

    let topic_dma_desc =
        region_descriptor_for_native(4, layout, NativeProfile::Topic, Some(line64))?;
    assert_eq!(topic_dma_desc.slot_len, 64);
    assert_eq!(topic_dma_desc.stride, 64);
    assert_eq!(topic_dma_desc.line(), Some(line64));
    assert!(topic_dma_desc.is_geometry_valid());

    let resp_dma_desc =
        region_descriptor_for_native(2, layout, NativeProfile::Response, Some(line64))?;
    assert_eq!(resp_dma_desc.slot_len, 80);
    assert_eq!(resp_dma_desc.stride, 128);
    assert!(resp_dma_desc.is_geometry_valid());

    let reg_a = topic_dma_desc.with_identity(1, 1, 1, 0);
    let reg_b = topic_dma_desc.with_identity(1, 2, 1, 256);
    let reg_overlap = topic_dma_desc.with_identity(1, 3, 1, 192);
    assert!(reg_a.is_line_disjoint(&reg_b, line64));
    assert!(!reg_a.is_line_disjoint(&reg_overlap, line64));

    let abi = TelemetryRecord::abi_descriptor()?;
    let align4 = PowerOfTwoAlign::new(4).ok_or(InteropError::MisalignedView)?;
    assert_eq!(
        verify_abi_agreement(layout, &abi, 64, align4, align8, TargetProfile::HOST.endian),
        Err(InteropError::AbiMismatch)
    );
    assert_eq!(
        verify_abi_agreement(layout, &abi, 16, align8, align8, TargetProfile::HOST.endian),
        Err(InteropError::AbiMismatch)
    );

    assert_eq!(NativeLayout::new(32, 0), Err(NativeWireError::Layout));
    assert_eq!(NativeLayout::new(32, 3), Err(NativeWireError::Layout));
    assert_eq!(NativeLayout::new(32, 6), Err(NativeWireError::Layout));
    assert!(PowerOfTwoAlign::new(0).is_none());
    assert!(PowerOfTwoAlign::new(3).is_none());
    assert!(RegionDescriptor::try_local_aligned(0, 32, align8).is_err());
    assert!(RegionDescriptor::try_dma_aligned(u32::MAX, usize::MAX - 63, align8, line64).is_err());
    let overflow_desc = RegionDescriptor::new(1, 32, 64, align8)
        .with_line(Some(line64))
        .with_identity(1, 1, 1, u64::MAX - 31);
    assert!(!overflow_desc.is_geometry_valid());
    assert!(!extent_fits(WordWidth::Bits64, u64::MAX - 15, 32));
    assert!(FrameLayout::check_disjoint_header(0x1000, 40, 0x1040, 128).is_ok());
    assert!(FrameLayout::check_disjoint_header(0x1000, 40, 0x1020, 128).is_err());

    let mut channel = SeqLockCopy::<9, Align64>::new();
    let (mut writer, reader) = channel.split();
    let expected = sample_telemetry();

    let mut tx_staging = [0u8; TelemetryRecord::SIZE_BYTES];
    let n = expected.write_into_bytes(&mut tx_staging)?;
    writer.try_publish(tx_staging.get(..n).ok_or(InteropError::OutOfBounds)?)?;

    #[repr(C, align(8))]
    struct AlignedPrivate([u8; 32]);
    let mut private_dest = AlignedPrivate([0u8; 32]);
    let copied = reader.try_snapshot(&mut private_dest.0, 4)?;
    assert_eq!(copied, TelemetryRecord::SIZE_BYTES);

    let dest_addr = usize_to_u64(private_dest.0.as_ptr().addr());
    let copy_prep = CopyPreparation {
        destination: dest_addr,
        capacity: 32,
        reservation: StorageReservation::Reserved,
        mechanism: CopyMechanism::RaceFree,
    };
    let wire = NativeWire::setup(&private_copy_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
        copy_prep,
    ))?;

    let src_addr = core::ptr::from_ref(&channel).addr();
    let src_extent =
        usize_to_u32(core::mem::size_of_val(&channel)).ok_or(InteropError::OutOfBounds)?;
    let init_u32 = usize_to_u32(copied).ok_or(InteropError::OutOfBounds)?;
    let arrival_frame = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: src_addr,
            payload_align: 8,
            extent: src_extent,
            initialized_len: init_u32,
            generation: 1,
            access_class: LoanAccessClass::SourceAccess,
        },
        usize_to_u64(copied),
        PayloadPresence::Present,
        TelemetryRecord::ENCODING_PLAIN,
        Some(WriterEvidence {
            fingerprint: TelemetryRecord::FINGERPRINT,
            generation: TelemetryRecord::GENERATION,
            selector: None,
        }),
    )?;
    let screen = ScreenCheck::plain(WaitPolicy::Idle);
    let pending = wire.screen(&arrival_frame, &screen)?.precopy()?;
    assert_eq!(pending.extent(), AdmittedExtent::Value);
    let plan = CopyPlan::record(Some(pending.extent()), Some(usize_to_u64(copied)));
    assert_eq!(plan.staged_header_bytes(), None);
    assert_eq!(plan.copied_payload_bytes(), Some(32));

    let admitted = pending
        .postcopy(&private_dest.0)
        .map_err(|(_, err)| InteropError::Wire(err))?;
    assert_eq!(admitted.key().backing(), dest_addr);
    let view = NativeView::from_admitted(&admitted)?;
    verify_slot_pointer_identity(private_dest.0.as_ptr().addr(), 32, view.value_bytes(), 0)?;
    assert_eq!(TelemetryRecord::decode_view(&view)?, expected);
    let lease = NativeLease::issue_plain(admitted)?;
    assert_eq!(lease.key().backing(), dest_addr);
    let _ = lease.release(ReturnTiming::Immediate);
    Ok(())
}

/// 8. Multi-threaded zero-copy producer/consumer transfer over `SpscSlotPool::try_split`
///    exercising atomic Release/Acquire synchronization under Miri Stacked Borrows & Tree Borrows.
#[test]
fn multithreaded_spsc_zero_copy_native_wire_roundtrip() -> Result<(), InteropError> {
    let layout = TelemetryRecord::layout()?;
    let wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Plain,
        layout,
        TelemetryRecord::ENCODING_PLAIN,
        None,
        &[],
    ))?;
    let pool = SpscSlotPool::<4, 64, Align64>::new();
    let (mut tx, mut rx) = pool.try_split()?;
    let frames: u64 = if cfg!(miri) { 4 } else { 32 };

    let screen = ScreenCheck::plain(WaitPolicy::Idle);

    thread::scope(|scope| -> Result<(), InteropError> {
        let producer = scope.spawn(move || -> Result<(), InteropError> {
            for seq in 0..frames {
                let mut slot = loop {
                    match tx.try_claim() {
                        Ok(claim) => break claim,
                        Err(other) if other == RefusalCode::RESOURCE_EXHAUSTED => {
                            thread::yield_now();
                        }
                        Err(other) => return Err(InteropError::Refusal(other)),
                    }
                };
                if !slot.as_mut_slice().iter().all(|&b| b == 0) {
                    return Err(InteropError::AbiMismatch);
                }
                let seq_i32 = i32::try_from(seq).map_err(|_| InteropError::OutOfBounds)?;
                let seq_u8 = u8::try_from(seq % 6).map_err(|_| InteropError::OutOfBounds)?;
                let record = TelemetryRecord {
                    timestamp_ns: 1_000_000u64.saturating_add(seq),
                    speed_mm_s: seq_i32.saturating_mul(100),
                    yaw_rate_mrad_s: -seq_i32,
                    steering_angle_mdeg: i16::try_from(seq_i32)
                        .map_err(|_| InteropError::OutOfBounds)?,
                    gear: seq_u8,
                    status_flags: 0x55,
                    odometer_mm: 500_000u64.saturating_add(seq.saturating_mul(10)),
                };
                let n = record.write_into_bytes(slot.as_mut_slice())?;
                slot.commit(n)?;
            }
            Ok(())
        });

        let consumer = scope.spawn(move || -> Result<(), InteropError> {
            for seq in 0..frames {
                let slot_read = loop {
                    if let Some(read) = rx.try_receive() {
                        break read;
                    }
                    thread::yield_now();
                };
                let rx_base = slot_read.base_addr();
                let bytes = slot_read.as_bytes();
                let frame = slot_arrival_frame(
                    bytes,
                    64,
                    8,
                    seq.saturating_add(1),
                    TelemetryRecord::ENCODING_PLAIN,
                )?;
                let admitted = wire.screen(&frame, &screen)?.preflight(bytes)?;
                let view = NativeView::from_admitted(&admitted)?;
                verify_slot_pointer_identity(rx_base, 64, view.value_bytes(), 0)?;
                let decoded = TelemetryRecord::decode_view(&view)?;
                assert_eq!(decoded.timestamp_ns, 1_000_000u64.saturating_add(seq));
                assert_eq!(
                    decoded.odometer_mm,
                    500_000u64.saturating_add(seq.saturating_mul(10))
                );
                let lease = NativeLease::issue_plain(admitted)?;
                assert_eq!(lease.owner(), ReturnStatus::Held);
                let _ = lease.release(ReturnTiming::Immediate);
                slot_read.release();
            }
            Ok(())
        });

        producer.join().map_err(|_| InteropError::AbiMismatch)??;
        consumer.join().map_err(|_| InteropError::AbiMismatch)??;
        Ok(())
    })
}

/// 9. Header-only response (`P = H = 48`) and equal-extent response (`P = E = H = 48`) from an
///    `SpscSlotPool` slot: confirms `StagingBuffer::stage`, live address tie rejecting detached
///    stack copy on a Direct route, `AccessBranch::HeaderOnly`, `NotValueBranch`, and Profile 1
///    verified `BorrowError::NonValueResponse(ReplyOutcome::Failed(NotFound))`.
#[test]
fn header_only_and_equal_extent_response_staging_fail_closed() -> Result<(), InteropError> {
    let zst_layout = NativeLayout::new(0, 1)?;
    let resp_wire = NativeWire::setup(&direct_wire_setup(
        NativeProfile::Response,
        zst_layout,
        TelemetryRecord::ENCODING_PROTECTED,
        Some(&[]),
        &TelemetryRecord::DECLARED_SENDERS,
    ))?;
    let stamp = sample_stamp(9, 10)?;
    let not_found = RefusalCode::from_code(UCode::NotFound).ok_or(InteropError::AbiMismatch)?;
    let failed_outcome = ReplyOutcome::Failed(not_found);

    let mut pool = SpscSlotPool::<2, 64, Align64>::new();
    let (mut tx, mut rx) = pool.split();
    let mut slot_w = tx.try_claim()?;
    let hdr_dst = slot_w
        .as_mut_slice()
        .get_mut(..48)
        .ok_or(InteropError::OutOfBounds)?;
    seal_protected_header(
        hdr_dst,
        &[],
        NativeProfile::Response,
        &[],
        TelemetryRecord::SENDER_ID,
        TelemetryRecord::CLIENT_ID,
        stamp,
        failed_outcome,
    )?;
    let tx_ready = TransmitState::Pending
        .grant(&resp_wire, TransmitPath::ZeroCopy)?
        .write_once(
            &resp_wire,
            slot_w
                .as_mut_slice()
                .get(..48)
                .ok_or(InteropError::OutOfBounds)?,
        )?;
    assert_eq!(tx_ready.transmit()?, TransmitState::Sent { copies: 0 });
    slot_w.commit(48)?;

    let slot_r = rx.try_receive().ok_or(RefusalCode::DATA_LOSS)?;
    let staged = StagingBuffer::stage(slot_r.as_bytes()).ok_or(InteropError::TruncatedHeader)?;
    assert_eq!(staged.select_branch(), AccessBranch::HeaderOnly);

    let frame = slot_arrival_frame(
        slot_r.as_bytes(),
        64,
        1,
        1,
        TelemetryRecord::ENCODING_PROTECTED,
    )?;
    let timely = DeadlineBound {
        limit: 500,
        observed: Some(100),
    };
    let screen = ScreenCheck::response(
        WaitPolicy::Bounded {
            operation: timely,
            ttl: Some(timely),
        },
        TelemetryRecord::SENDER_ID,
        sample_response_screen(stamp, UStatusCode::NOT_FOUND, 500, Some(90), Some(200)),
    );
    let pending = resp_wire.screen(&frame, &screen)?.precopy()?;
    assert_eq!(pending.extent(), AdmittedExtent::EqualExtent);
    let plan = CopyPlan::record(Some(pending.extent()), Some(48));
    assert_eq!(plan.staged_header_bytes(), Some(48));
    assert_eq!(plan.copied_payload_bytes(), None);

    // Passing the detached stack StagingBuffer on a Direct route fails the live address tie!
    let (retry, why) = match pending.postcopy(staged.image()) {
        Ok(_) => return Err(InteropError::PointerIdentityMismatch),
        Err(pair) => pair,
    };
    assert_eq!(why, NativeWireError::Storage);

    // Passing the actual slot slice succeeds and verifies as NonValueResponse(Failed(NotFound)).
    let admitted = retry
        .postcopy(slot_r.as_bytes())
        .map_err(|(_, err)| InteropError::Wire(err))?;
    assert_eq!(admitted.branch(), AccessBranch::HeaderOnly);
    assert_eq!(
        NativeView::from_admitted(&admitted),
        Err(InteropError::NotValueBranch)
    );
    assert_eq!(
        NativeLease::issue_protected(admitted),
        Err(BorrowError::NonValueResponse(failed_outcome))
    );
    slot_r.release();
    Ok(())
}
