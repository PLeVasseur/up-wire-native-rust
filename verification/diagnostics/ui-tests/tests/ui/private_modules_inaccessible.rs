// SPDX-License-Identifier: Apache-2.0
use up_wire_native::arrival::AdmittedArrival;
use up_wire_native::copy_plan::CopyPlan;
use up_wire_native::layout::NativeWire;
use up_wire_native::lease::NativeLease;
use up_wire_native::profile::NativeProfile;
use up_wire_native::view::ArrivalFrame;

fn main() {
    let _ = (
        core::any::type_name::<AdmittedArrival<'static, 'static>>(),
        core::any::type_name::<CopyPlan>(),
        core::any::type_name::<NativeWire>(),
        core::any::type_name::<NativeLease>(),
        core::any::type_name::<NativeProfile>(),
        core::any::type_name::<ArrivalFrame>(),
    );
}
