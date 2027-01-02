// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{NativeLease, ProtectedLease, ReturnTiming};

fn release_twice(lease: NativeLease) {
    let _first = lease.release(ReturnTiming::Later);
    let _second = lease.release(ReturnTiming::Immediate);
}

fn inspect_after_release(lease: NativeLease) {
    let _released = lease.release(ReturnTiming::Immediate);
    let _ = (lease.owner(), lease.key());
}

fn clone_owned_lease(lease: NativeLease) {
    let _dup = lease.clone();
}

fn release_protected_twice(lease: ProtectedLease<'_, '_>) {
    let _first = lease.release(ReturnTiming::Later);
    let _second = lease.release(ReturnTiming::Immediate);
}

fn inspect_protected_after_release(lease: ProtectedLease<'_, '_>) {
    let _released = lease.release(ReturnTiming::Immediate);
    let _ = (lease.owner(), lease.span(0));
}

fn clone_protected_lease(lease: ProtectedLease<'_, '_>) {
    let _dup = lease.clone();
}

fn main() {
    let _ = release_twice;
    let _ = inspect_after_release;
    let _ = clone_owned_lease;
    let _ = release_protected_twice;
    let _ = inspect_protected_after_release;
    let _ = clone_protected_lease;
}
