// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0
//! New crate integration checks; these are not transport/native acceptance.
#![forbid(unsafe_code)]
#![allow(missing_docs)]

mod common;
use common::{Storage, Telemetry};
use up_wire_native::{
    borrow_checked, descriptor_digest, AgreementError, NativeAgreement, NativeAgreementEntry,
    NativeWire, StablePayloadField, StablePayloadInit,
};

#[test]
fn existing_derives_initialize_and_borrow_the_same_storage() {
    let mut storage = Storage::new();
    let original_address = storage.0.as_ptr().cast::<u8>();
    let value = Telemetry::init(&mut storage.0)
        .unwrap()
        .sequence(0x0102_0304)
        .temperature_milli_c(-12_500)
        .status(2)
        .reserved_fill_with(|_| 0)
        .finish();
    assert_eq!(value.as_bytes().as_ptr(), original_address);
    assert_eq!(core::mem::size_of::<Telemetry>(), 12);
    assert_eq!(core::mem::align_of::<Telemetry>(), 4);
    assert_eq!(core::mem::offset_of!(Telemetry, sequence), 0);
    assert_eq!(core::mem::offset_of!(Telemetry, temperature_milli_c), 4);
    assert_eq!(core::mem::offset_of!(Telemetry, status), 8);
    assert_eq!(core::mem::offset_of!(Telemetry, reserved), 9);
    let borrowed = borrow_checked::<Telemetry>(value.as_bytes()).unwrap();
    assert_eq!(core::ptr::from_ref(borrowed).cast::<u8>(), original_address);
    assert_eq!(borrowed.sequence, 0x0102_0304);
    assert_eq!(borrowed.temperature_milli_c, -12_500);
    assert_eq!(borrowed.status, 2);
    assert_eq!(borrowed.reserved, [0; 3]);
}

#[test]
fn agreement_uses_full_descriptor_digest_before_issuing_short_token() {
    // This local fixture establishes API composition only. It is not a
    // provisioned/peer-authenticated deployment agreement.
    let mut agreement = NativeAgreement {
        domain: "fixture",
        version: 1,
        encoding: up_rust_core::uattributes::PayloadEncoding::private_use(0xF100),
        target_triple: "fixture-local-host",
        pointer_width: usize::BITS as u8,
        little_endian: cfg!(target_endian = "little"),
        entries: &[],
    };
    let digest = descriptor_digest::<Telemetry>(&agreement);
    let entry = NativeAgreementEntry {
        type_name: "uprotocol.fixture.Telemetry",
        revision: 1,
        digest,
    };
    let entries = Box::leak(Box::new([entry]));
    agreement.entries = entries;
    assert!(agreement.resolve::<Telemetry>().is_ok());
    let mut wrong_entry = entry;
    // Keep the four token bytes unchanged: the full digest must still refuse.
    wrong_entry.digest[31] ^= 1;
    let wrong_entries = Box::leak(Box::new([wrong_entry]));
    let wrong = NativeAgreement {
        entries: wrong_entries,
        ..agreement
    };
    assert_eq!(
        wrong.resolve::<Telemetry>(),
        Err(AgreementError::DescriptorMismatch)
    );
    let agreement = Box::leak(Box::new(agreement));
    let native = NativeWire::new(agreement);
    assert!(core::ptr::eq(native.agreement(), agreement));
}

#[test]
fn native_wire_is_the_exact_core_in_place_type() {
    fn role<W: up_rust_core::wire::RoleWire<Telemetry, up_rust_core::wire::InPlace>>() {}
    fn rpc<
        W: up_rust_core::wire::RpcRoleWire<Telemetry, Telemetry, up_rust_core::wire::InPlace>,
    >() {
    }
    role::<NativeWire>();
    rpc::<NativeWire>();
    assert!(Telemetry::FIELD_BITS_ALWAYS_VALID);
}
