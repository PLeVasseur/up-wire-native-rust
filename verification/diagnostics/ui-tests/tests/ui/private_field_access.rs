// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AdmittedArrival, ArrivalFrame, CopyPlan, ExtentCeiling, LayoutExtent, NativeLayout,
    NativeLease, NativeProfile, NativeWire, ProtectedLease, ReturnStatus, StagingBuffer,
};

#[allow(clippy::too_many_arguments)]
fn mutate_private_fields(
    mut layout: NativeLayout,
    mut extent: LayoutExtent,
    mut ceiling: ExtentCeiling,
    mut wire: NativeWire,
    mut frame: ArrivalFrame,
    mut admitted: AdmittedArrival<'_, '_>,
    mut lease: NativeLease,
    mut protected: ProtectedLease<'_, '_>,
    mut plan: CopyPlan,
    mut staged: StagingBuffer,
) {
    layout.alignment_bytes = 0;
    extent.outer_bytes = 0;
    ceiling.max_octets = u32::MAX;
    wire.encoding_raw = 0;
    frame.base = 0;
    frame.payload_len = 0;
    admitted.screened = true;
    admitted.route_profile = NativeProfile::Plain;
    let _no_unverified_image = admitted.image();
    lease.holder = ReturnStatus::Held;
    protected.lease = lease;
    plan.staged = None;
    plan.witnessed_len = None;
    staged.header_image[0] = 0xff;
}

fn main() {
    let _ = mutate_private_fields;
}
