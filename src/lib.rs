// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0

//! Native in-place carriage for uProtocol, using the shared core contracts.
//!
//! This crate exposes the core's exact [`NativeWire`] type and its existing
//! derives. It does not create a second wire mode, serializer, payload owner,
//! allocator, queue, or transport implementation.
//!
//! A native publisher initializes the payload directly in a transport loan.
//! A receiver borrows a validated payload while retaining its transport owner.
//! C and C++ peers must agree on the complete descriptor, target/ABI, encoding,
//! generation and ownership protocol; `repr(C)` alone is insufficient.
//!
//! Existing derives support structs with explicit padding. Enums and unions
//! are rejected by the pinned macros; they are not silently treated as bytes.
//! The runtime crate is `no_std` and imports no allocator. The proc macros run
//! during compilation and do not introduce a runtime dependency on `std`.

#![no_std]
#![forbid(unsafe_code)]

/// Native representation descriptors, agreement tables and checked borrowing.
///
/// This is also the path used by derives with
/// `#[stable_payload(crate = "up_wire_native", ...)]`.
pub use up_rust_core::payload;
pub use up_rust_core::payload::agreement::{
    descriptor_digest, AbiFingerprint, AgreementError, NativeAgreement, NativeAgreementEntry,
    ABI_FINGERPRINT,
};
pub use up_rust_core::payload::loan::{borrow_checked, BorrowError};
pub use up_rust_core::payload::stable::{
    InitializedStablePayload, StableDescriptor, StableField, StableInitError, StablePayload,
    StablePayloadField, StablePayloadInit, StablePayloadPatternError,
};
pub use up_rust_core::wire::{InPlace, NativeWire};
pub use up_rust_macros::{StablePayload, StablePayloadInit, ZeroSlot};

// The existing ZeroSlot derive uses this exact core-controlled helper path.
// Re-exporting retains its original trait identity and does not add an impl.
#[doc(hidden)]
pub use up_rust_core::__zero_slot;
