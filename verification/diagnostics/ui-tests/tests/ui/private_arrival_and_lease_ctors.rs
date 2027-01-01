// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AccessBranch, AdmittedArrival, AdmittedExtent, ArrivalFrame, CopyPlan, NativeLayout,
    NativeLease, NativeProfile, NativeWire, PendingArrival, ReturnStatus, ScreenedArrival,
    StagingBuffer, StorageKey, STAGED_HEADER_LEN,
};

fn forge_arrival_lease_and_copy_plan(
    wire: &NativeWire,
    frame: &ArrivalFrame,
    image: &[u8],
    key: StorageKey,
    layout: NativeLayout,
) {
    let _bad_screened = ScreenedArrival { wire, frame };
    let _bad_pending = PendingArrival {
        wire,
        frame,
        extent: AdmittedExtent::Value,
        screened: true,
    };
    let _bad_admitted = AdmittedArrival {
        image,
        branch: AccessBranch::Value,
        lease_key: key,
        agreed_layout: layout,
        route_profile: NativeProfile::Plain,
        screened: true,
    };
    let _bad_lease = NativeLease {
        lease_key: key,
        holder: ReturnStatus::Held,
        agreed_layout: layout,
        header_bytes: 0,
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
