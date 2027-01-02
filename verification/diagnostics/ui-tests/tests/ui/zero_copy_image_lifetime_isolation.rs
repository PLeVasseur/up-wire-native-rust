// SPDX-License-Identifier: Apache-2.0
use up_core::{LeaseEvidence, LoanAccessClass};
use up_wire_native::{
    AccessEvidence, AccessPath, ArrivalFrame, DeclarationCheck, EncodingEvidence, ExtentCeiling,
    LayoutAgreement, LayoutEvidence, NativeLayout, NativeLease, NativeProfile, NativeWire,
    PayloadPresence, PeerCompatibility, RegistryState, SharingMode, StagingBuffer, WireSetup,
    WriterEvidence, WriterRequirement, STAGED_HEADER_LEN,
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

fn admitted_outlives_payload_buffer(wire: &NativeWire, frame: &ArrivalFrame) {
    let escaped = {
        let payload = [0u8; 24];
        wire.preflight(frame, &payload).unwrap()
    };
    let _ = escaped.image_len();
}

fn image_slice_outlives_payload_buffer(wire: &NativeWire, frame: &ArrivalFrame) {
    let escaped_slice: &[u8] = {
        let payload = [0u8; 24];
        let admitted = wire.preflight(frame, &payload).unwrap();
        admitted.plain_image().unwrap()
    };
    let _ = escaped_slice.len();
}

fn mutate_payload_while_admitted_live(wire: &NativeWire, frame: &ArrivalFrame) {
    let mut payload = [0u8; 24];
    let admitted = wire.preflight(frame, &payload).unwrap();
    payload[0] = 0xff;
    let _ = admitted.plain_image().unwrap()[0];
    let _ = payload[0];
}

fn protected_lease_outlives_payload_buffer(wire: &NativeWire, frame: &ArrivalFrame) {
    let escaped = {
        let payload = [0u8; 56];
        let admitted = wire.preflight(frame, &payload).unwrap();
        NativeLease::issue_protected(admitted).unwrap()
    };
    let _ = escaped.span(0);
}

fn mutate_payload_while_protected_lease_live(wire: &NativeWire, frame: &ArrivalFrame) {
    let mut payload = [0u8; 56];
    let admitted = wire.preflight(frame, &payload).unwrap();
    let lease = NativeLease::issue_protected(admitted).unwrap();
    payload[0] = 0xff;
    let _ = lease.span(0);
    let _ = payload[0];
}

fn staged_image_outlives_staging_buffer() {
    let escaped_view: &[u8] = {
        let staged = StagingBuffer::stage(&[0u8; STAGED_HEADER_LEN]).unwrap();
        staged.image()
    };
    let _ = escaped_view.len();
}

fn move_staging_buffer_while_view_live() {
    let staged = StagingBuffer::stage(&[0u8; STAGED_HEADER_LEN]).unwrap();
    let view = staged.image();
    drop(staged);
    let _ = view.len();
}

fn main() {
    let wire = make_plain_wire();
    let frame = make_frame();
    admitted_outlives_payload_buffer(&wire, &frame);
    image_slice_outlives_payload_buffer(&wire, &frame);
    mutate_payload_while_admitted_live(&wire, &frame);
    protected_lease_outlives_payload_buffer(&wire, &frame);
    mutate_payload_while_protected_lease_live(&wire, &frame);
    staged_image_outlives_staging_buffer();
    move_staging_buffer_while_view_live();
}
