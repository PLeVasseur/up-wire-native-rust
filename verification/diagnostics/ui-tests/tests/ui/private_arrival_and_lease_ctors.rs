// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AccessBranch, AdmittedArrival, AdmittedExtent, ArrivalFrame, CopyPlan, NativeLayout,
    NativeLease, NativeProfile, NativeWire, PayloadPresence, PendingArrival, ProtectedLease,
    ReturnStatus, ScreenedArrival, StagingBuffer, StorageKey, WriterExclusion, STAGED_HEADER_LEN,
};

fn forge_arrival_lease_and_copy_plan<'a, 'i>(
    wire: &'a NativeWire,
    frame: &ArrivalFrame,
    image: &'i [u8],
    key: StorageKey,
    layout: NativeLayout,
) {
    let _bad_frame = ArrivalFrame {
        base: 4096,
        capacity: 64,
        initialized: 64,
        generation: 1,
        payload_len: 24,
        presence: PayloadPresence::Present,
        exclusion: WriterExclusion::Exclusive,
        encoding_id: 0,
        writer: None,
    };
    let _bad_screened = ScreenedArrival {
        wire,
        frame,
        expected_sender: None,
        response: None,
    };
    let _bad_pending = PendingArrival {
        wire,
        frame,
        extent: AdmittedExtent::Value,
        screened: true,
        expected_sender: None,
        response: None,
    };
    let _bad_admitted = AdmittedArrival {
        wire,
        image,
        branch: AccessBranch::Value,
        lease_key: key,
        agreed_layout: layout,
        route_profile: NativeProfile::Plain,
        screened: true,
        expected_sender: None,
        response: None,
    };
    let _bad_lease = NativeLease {
        lease_key: key,
        holder: ReturnStatus::Held,
        agreed_layout: layout,
        header_bytes: 0,
    };
    let _bad_protected = ProtectedLease {
        lease: _bad_lease,
        verified: unreachable!(),
    };
    let _bad_key = StorageKey {
        source_base: 4096,
        storage_generation: 1,
        backing_address: 4096,
    };
    let _bad_plan = CopyPlan {
        staged: Some(AdmittedExtent::Value),
        witnessed_len: Some(24),
    };
    let _bad_staging = StagingBuffer {
        header_image: [0u8; STAGED_HEADER_LEN],
    };
}

fn main() {
    let _ = forge_arrival_lease_and_copy_plan;
}
