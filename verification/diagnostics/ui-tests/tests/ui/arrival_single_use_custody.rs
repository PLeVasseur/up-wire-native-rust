// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AdmittedArrival, NativeLease, NativeWireError, PendingArrival, ScreenedArrival, StagingBuffer,
};

fn reuse_screened_arrival(screened: ScreenedArrival<'_, '_>) {
    let _first = screened.precopy();
    let _second = screened.precopy();
}

fn reuse_pending_after_ok(pending: PendingArrival<'_, '_>, image: &[u8]) {
    if let Ok(_admitted) = pending.postcopy(image) {
        let _again = pending.postcopy(image);
    }
}

fn reuse_pending_after_retry_ok(pending: PendingArrival<'_, '_>, short: &[u8], full: &[u8]) {
    if let Err((retry, NativeWireError::Length)) = pending.postcopy(short) {
        if let Ok(_admitted) = retry.postcopy(full) {
            let _again = retry.postcopy(full);
        }
    }
}

fn reuse_admitted_arrival_plain(admitted: AdmittedArrival<'_, '_>) {
    let _first = NativeLease::issue_plain(admitted);
    let _second = NativeLease::issue_plain(admitted);
}

fn reuse_admitted_arrival_protected(admitted: AdmittedArrival<'_, '_>) {
    let _first = NativeLease::issue_protected(admitted);
    let _second = NativeLease::issue_protected(admitted);
}

fn reuse_staging_buffer(staged: StagingBuffer) {
    let _first = staged;
    let _second = staged;
}

fn main() {
    let _ = reuse_screened_arrival;
    let _ = reuse_pending_after_ok;
    let _ = reuse_pending_after_retry_ok;
    let _ = reuse_admitted_arrival_plain;
    let _ = reuse_admitted_arrival_protected;
    let _ = reuse_staging_buffer;
}
