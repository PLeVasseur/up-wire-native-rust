// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AdmittedArrival, CopyPlan, ExtentCeiling, LayoutExtent, NativeLayout, NativeLease,
    NativeProfile, NativeWire, ReturnStatus, StagingBuffer,
};

fn mutate_private_fields(
    mut layout: NativeLayout,
    mut extent: LayoutExtent,
    mut ceiling: ExtentCeiling,
    mut wire: NativeWire,
    mut admitted: AdmittedArrival<'_>,
    mut lease: NativeLease,
    mut plan: CopyPlan,
    mut staged: StagingBuffer,
) {
    layout.alignment_bytes = 0;
    extent.outer_bytes = 0;
    ceiling.max_octets = u32::MAX;
    wire.encoding_raw = 0;
    admitted.screened = true;
    admitted.route_profile = NativeProfile::Plain;
    lease.holder = ReturnStatus::Held;
    plan.staged = None;
    plan.witnessed_len = None;
    staged.header_image[0] = 0xff;
}

fn main() {
    let _ = mutate_private_fields;
}
