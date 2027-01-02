// SPDX-License-Identifier: Apache-2.0
use up_core::{LeaseEvidence, LoanAccessClass};
use up_wire_native::{
    AccessEvidence, AccessPath, ArrivalFrame, DeclarationCheck, EncodingEvidence, ExtentCeiling,
    LayoutAgreement, LayoutEvidence, NativeLayout, NativeProfile, NativeWire, PayloadPresence,
    PeerCompatibility, RegistryState, ScreenCheck, SharingMode, WaitPolicy, WireSetup,
    WriterEvidence, WriterRequirement,
};

fn make_plain_wire() -> NativeWire {
    let setup = WireSetup {
        route: NativeProfile::Plain,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(24, 8).unwrap(),
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans: None,
        },
        encoding: EncodingEvidence {
            encoding_id: 0,
            registry: RegistryState::Unselected,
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
        declared_senders: &[],
    };
    NativeWire::setup(&setup).unwrap()
}

fn make_frame() -> ArrivalFrame {
    ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: 4096,
            payload_align: 8,
            extent: 64,
            initialized_len: 24,
            generation: 1,
            access_class: LoanAccessClass::Held,
        },
        24,
        PayloadPresence::Present,
        0,
        Some(WriterEvidence {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        }),
    )
    .unwrap()
}

fn make_check() -> ScreenCheck {
    ScreenCheck::plain(WaitPolicy::Idle)
}

fn screened_outlives_wire(frame: &ArrivalFrame) {
    let check = make_check();
    let escaped = {
        let wire = make_plain_wire();
        wire.screen(frame, &check).unwrap()
    };
    let _ = escaped.precopy();
}

fn screened_outlives_frame(wire: &NativeWire) {
    let check = make_check();
    let escaped = {
        let frame = make_frame();
        wire.screen(&frame, &check).unwrap()
    };
    let _ = escaped.precopy();
}

fn mutate_frame_while_screened(wire: &NativeWire) {
    let mut frame = make_frame();
    let check = make_check();
    let screened = wire.screen(&frame, &check).unwrap();
    frame = make_frame();
    let _ = screened.precopy();
    let _ = frame.payload_len();
}

fn pending_outlives_frame(wire: &NativeWire) {
    let escaped = {
        let frame = make_frame();
        wire.precopy(&frame).unwrap()
    };
    let _ = escaped.extent();
}

fn mutate_frame_while_pending(wire: &NativeWire) {
    let mut frame = make_frame();
    let pending = wire.precopy(&frame).unwrap();
    frame = make_frame();
    let _ = pending.postcopy(&[0u8; 24]);
    let _ = frame.base();
}

fn main() {
    let wire = make_plain_wire();
    let frame = make_frame();
    screened_outlives_wire(&frame);
    screened_outlives_frame(&wire);
    mutate_frame_while_screened(&wire);
    pending_outlives_frame(&wire);
    mutate_frame_while_pending(&wire);
}
