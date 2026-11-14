// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0
//! One explicit-layout cross-language fixture. No implicit padding or pointers.
#![allow(dead_code, missing_docs)]

#[repr(C)]
#[derive(
    Debug,
    up_wire_native::StablePayload,
    up_wire_native::StablePayloadInit,
    up_wire_native::ZeroSlot,
)]
#[stable_payload(
    type_name = "uprotocol.fixture.Telemetry",
    revision = 1,
    crate = "up_wire_native"
)]
#[zero_slot(crate = "up_wire_native")]
pub struct Telemetry {
    pub sequence: u32,
    pub temperature_milli_c: i32,
    pub status: u8,
    pub reserved: [u8; 3],
}

#[repr(align(4))]
pub struct Storage(pub [core::mem::MaybeUninit<u8>; 12]);

impl Storage {
    pub const fn new() -> Self {
        Self([core::mem::MaybeUninit::uninit(); 12])
    }
}
