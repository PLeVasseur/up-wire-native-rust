// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AccessEvidence, AccessPath, ArrivalFrame, DeclarationCheck, EncodingEvidence, ExtentCeiling,
    LayoutAgreement, LayoutEvidence, NativeLayout, NativeProfile, NativeWire, PayloadPresence,
    PeerCompatibility, RegistryState, ReleaseCheck, SharingMode, StagingBuffer, WireSetup,
    WriterEvidence, WriterExclusion, WriterRequirement, STAGED_HEADER_LEN,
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

fn admitted_outlives_payload_buffer(wire: &NativeWire, frame: &ArrivalFrame) {
    let escaped = {
        let payload = [0u8; 24];
        wire.preflight(frame, &payload).unwrap()
    };
    let _ = escaped.image().len();
}

fn image_slice_outlives_payload_buffer(wire: &NativeWire, frame: &ArrivalFrame) {
    let escaped_slice: &[u8] = {
        let payload = [0u8; 24];
        let admitted = wire.preflight(frame, &payload).unwrap();
        admitted.image()
    };
    let _ = escaped_slice.len();
}

fn mutate_payload_while_admitted_live(wire: &NativeWire, frame: &ArrivalFrame) {
    let mut payload = [0u8; 24];
    let admitted = wire.preflight(frame, &payload).unwrap();
    payload[0] = 0xff;
    let _ = admitted.image()[0];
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
    staged_image_outlives_staging_buffer();
    move_staging_buffer_while_view_live();
}
