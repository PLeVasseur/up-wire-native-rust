// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0
//! Emits one host-native C/C++ fixture; file output is outside the safety runtime.
#![forbid(unsafe_code)]

#[path = "../tests/common/mod.rs"]
mod common;
use common::{Storage, Telemetry};
use std::io::{self, Write};
use up_wire_native::StablePayloadInit;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut storage = Storage::new();
    let value = Telemetry::init(&mut storage.0)?
        .sequence(0x0102_0304)
        .temperature_milli_c(-12_500)
        .status(2)
        .reserved_fill_with(|_| 0)
        .finish();
    io::stdout().write_all(value.as_bytes())?;
    Ok(())
}
