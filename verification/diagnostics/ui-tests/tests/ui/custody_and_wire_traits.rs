// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AdmittedArrival, ArrivalFrame, CopyPlan, NativeLease, NativeWire, PendingArrival, ScreenCheck,
    ScreenedArrival, StagingBuffer, WireSetup,
};

fn require_clone<T: Clone>() {}
fn require_copy<T: Copy>() {}
fn require_default<T: Default>() {}

fn main() {
    require_clone::<NativeLease>();
    require_clone::<ScreenedArrival<'static>>();
    require_clone::<PendingArrival<'static>>();
    require_clone::<AdmittedArrival<'static>>();
    require_clone::<StagingBuffer>();

    require_copy::<NativeLease>();
    require_copy::<ScreenedArrival<'static>>();
    require_copy::<PendingArrival<'static>>();
    require_copy::<AdmittedArrival<'static>>();
    require_copy::<StagingBuffer>();
    require_copy::<NativeWire>();
    require_copy::<WireSetup>();
    require_copy::<ArrivalFrame>();
    require_copy::<ScreenCheck>();

    require_default::<WireSetup>();
    require_default::<ScreenCheck>();
    require_default::<CopyPlan>();
}
