// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{NativeLease, ReturnTiming};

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

fn main() {
    let _ = release_twice;
    let _ = inspect_after_release;
    let _ = clone_owned_lease;
}
