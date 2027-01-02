// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{ProtectedLease, ReturnTiming};

fn span_used_after_immediate_release(lease: ProtectedLease<'_, '_>) {
    let view = lease.span(0);
    let _released = lease.release(ReturnTiming::Immediate);
    let _ = view.map(|bytes| bytes.len());
}

fn span_used_after_deferred_release(lease: ProtectedLease<'_, '_>) {
    let view = lease.span(0);
    let _released = lease.release(ReturnTiming::Later);
    let _ = view.map(|bytes| bytes.len());
}

fn verified_used_after_immediate_release(lease: ProtectedLease<'_, '_>) {
    let verified = lease.verified();
    let _released = lease.release(ReturnTiming::Immediate);
    let _ = verified.span(0).map(|bytes| bytes.len());
}

fn verified_used_after_deferred_release(lease: ProtectedLease<'_, '_>) {
    let verified = lease.verified();
    let _released = lease.release(ReturnTiming::Later);
    let _ = verified.data_id();
}

fn verified_span_used_after_deferred_release(lease: ProtectedLease<'_, '_>) {
    let view = lease.verified().span(0);
    let _released = lease.release(ReturnTiming::Later);
    let _ = view.map(|bytes| bytes.len());
}

fn main() {
    let _ = span_used_after_immediate_release;
    let _ = span_used_after_deferred_release;
    let _ = verified_used_after_immediate_release;
    let _ = verified_used_after_deferred_release;
    let _ = verified_span_used_after_deferred_release;
}
