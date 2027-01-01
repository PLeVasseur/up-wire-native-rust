// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AccessEvidence, AccessPath, ArrivalFrame, CallTieCheck, DeclarationCheck, EncodingEvidence,
    ExtentCeiling, LayoutAgreement, LayoutEvidence, NativeLayout, NativeProfile, NativeWire,
    PayloadPresence, PeerCompatibility, RegistryState, ReleaseCheck, ScreenCheck, SenderMembership,
    SharingMode, WaitPolicy, WireSetup, WriterEvidence, WriterExclusion, WriterRequirement,
};

fn make_plain_wire() -> NativeWire {
    let setup = WireSetup {
        route: NativeProfile::Plain,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: NativeLayout::new(24, 8).unwrap(),
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: ReleaseCheck::Complete,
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
    };
    NativeWire::setup(&setup).unwrap()
}

fn make_frame() -> ArrivalFrame {
    ArrivalFrame {
        base: 4096,
        capacity: 64,
        initialized: 24,
        generation: 1,
        payload_len: 24,
        presence: PayloadPresence::Present,
        exclusion: WriterExclusion::Exclusive,
        encoding_id: 0,
        writer: Some(WriterEvidence {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        }),
    }
}

fn make_check() -> ScreenCheck {
    ScreenCheck {
        wait: WaitPolicy::Idle,
        sender: SenderMembership::Declared,
        call_tie: CallTieCheck::Matched,
        call_deadline: 0,
        response_created: None,
        response_ttl: None,
    }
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
    frame.payload_len = 0;
    frame.encoding_id = 0xf001;
    let _ = screened.precopy();
    let _ = (frame.payload_len, frame.encoding_id);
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
    frame.base = 0;
    let _ = pending.postcopy(&[0u8; 24]);
    let _ = frame.base;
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
