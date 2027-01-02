// SPDX-License-Identifier: Apache-2.0
use core::hash::Hash;
use up_wire_native::{
    AdmittedArrival, ArrivalFrame, CopyPlan, NativeLease, NativeWire, PendingArrival,
    ProtectedLease, ScreenCheck, ScreenedArrival, StagingBuffer, WireSetup,
};

fn require_clone<T: Clone>() {}
fn require_copy<T: Copy>() {}
fn require_default<T: Default>() {}
fn require_partial_eq<T: PartialEq>() {}
fn require_eq<T: Eq>() {}
fn require_hash<T: Hash>() {}

fn main() {
    require_clone::<NativeLease>();
    require_clone::<ProtectedLease<'static, 'static>>();
    require_clone::<ScreenedArrival<'static, 'static>>();
    require_clone::<PendingArrival<'static, 'static>>();
    require_clone::<AdmittedArrival<'static, 'static>>();
    require_clone::<StagingBuffer>();

    require_copy::<NativeLease>();
    require_copy::<ProtectedLease<'static, 'static>>();
    require_copy::<ScreenedArrival<'static, 'static>>();
    require_copy::<PendingArrival<'static, 'static>>();
    require_copy::<AdmittedArrival<'static, 'static>>();
    require_copy::<StagingBuffer>();
    require_copy::<NativeWire>();
    require_copy::<WireSetup<'static>>();
    require_copy::<ArrivalFrame>();
    require_copy::<ScreenCheck>();

    require_default::<WireSetup<'static>>();
    require_default::<ScreenCheck>();
    require_default::<CopyPlan>();
    require_default::<ProtectedLease<'static, 'static>>();

    // No padding-dependent equality or hashing on unverified arrivals or protected leases.
    require_partial_eq::<AdmittedArrival<'static, 'static>>();
    require_eq::<AdmittedArrival<'static, 'static>>();
    require_hash::<AdmittedArrival<'static, 'static>>();
    require_hash::<ProtectedLease<'static, 'static>>();
}
