// SPDX-License-Identifier: Apache-2.0
//! Allocation-free agreed-layout native wire core.
//!
//! The crate checks a released native layout agreement at setup, admits native arrivals in the
//! specified pre-copy and post-copy order, issues leases only on screened Plain routes, tracks deadline progress, and
//! sequences single-use transmit storage. Every public operation refines the live
//! `UPProtocol.Spec.Wires.{Native,Lease,Profile}` and `UPProtocol.Spec.Profile.Wires.Native`
//! specifications (`up-spec-lean4` `v0.12.0`).
//!
//! PRODUCTION = NO-GO. SILICON_QUALIFICATION = NO-GO. ASIL-B = NO-GO.
//! QEMU_EMULATED_ONLY. PRODUCT_QUALIFICATION_PASS = false.
//!
//! # Examples
//!
//! Screen and admit a protected Topic. A short image fails admission. A complete Topic
//! still needs Profile 1 verification, so only the separate Plain example can issue a lease.
//!
//! ```
//! use up_wire_native::*;
//!
//! let mut setup = WireSetup {
//!     route: NativeProfile::Topic,
//!     ceiling: ExtentCeiling::V1,
//!     value_layout: LayoutEvidence {
//!         value: NativeLayout::new(24, 8)?,
//!         agreement: LayoutAgreement::Matching,
//!         declaration: DeclarationCheck::Flattened,
//!         release: ReleaseCheck::Complete,
//!     },
//!     encoding: EncodingEvidence {
//!         encoding_id: 0xf001,
//!         registry: RegistryState::Registered(0xf001),
//!     },
//!     access: AccessEvidence {
//!         path: AccessPath::Direct(PeerCompatibility {
//!             writer_level: Some(3),
//!             reader_level: 2,
//!             sharing: SharingMode::OneWay,
//!             service_level: 0,
//!         }),
//!         copy_service: None,
//!     },
//!     writer: WriterRequirement { fingerprint: 0xabcd, generation: 7, selector: None },
//! };
//! let wire = NativeWire::setup(&setup)?;
//!
//! // 32 header octets and a 24-octet value.
//! let mut frame = ArrivalFrame {
//!     base: 4096,
//!     capacity: 64,
//!     initialized: 56,
//!     generation: 1,
//!     payload_len: 56,
//!     presence: PayloadPresence::Present,
//!     exclusion: WriterExclusion::Exclusive,
//!     encoding_id: 0xf001,
//!     writer: Some(WriterEvidence { fingerprint: 0xabcd, generation: 7, selector: None }),
//! };
//! // Data-ID 0xd10baa8f, length 56, zero stamp and zero value, CRC-64/XZ over
//! // the first 24 bytes and the 24 value bytes.
//! let payload = [
//!     0xd1, 0x0b, 0xaa, 0x8f, 0, 0, 0, 56,
//!     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
//!     0x4e, 0x58, 0x67, 0xe8, 0xcb, 0x37, 0x6e, 0x7d,
//!     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
//! ];
//! assert_eq!(wire.preflight(&frame, &payload[..55]), Err(NativeWireError::Length));
//!
//! let check = ScreenCheck {
//!     wait: WaitPolicy::Idle,
//!     sender: SenderMembership::Declared,
//!     call_tie: CallTieCheck::Matched,
//!     call_deadline: 0,
//!     response_created: None,
//!     response_ttl: None,
//! };
//! let arrival = wire.screen(&frame, &check)?.preflight(&payload)?;
//! assert_eq!(arrival.image().len(), 56);
//! assert_eq!(NativeLease::issue_plain(arrival), Err(BorrowError::ProtectedProfile));
//!
//! // A separate Plain route has no header.
//! setup.route = NativeProfile::Plain;
//! setup.encoding = EncodingEvidence { encoding_id: 0, registry: RegistryState::Unselected };
//! let plain = NativeWire::setup(&setup)?;
//! frame.encoding_id = 0;
//! frame.payload_len = 24;
//! frame.initialized = 24;
//! let admitted = plain.screen(&frame, &check)?.preflight(&[0; 24])?;
//! let lease = NativeLease::issue_plain(admitted)?;
//! assert_eq!((lease.owner(), lease.key().base()), (ReturnStatus::Held, 4096));
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
#![no_std]
#![forbid(unsafe_code)]
// `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

#[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
compile_error!("up-wire-native supports only 32-bit and 64-bit pointer widths");

mod arrival;
mod copy_plan;
mod layout;
mod lease;
mod profile;
mod view;

// Route setup.
pub use layout::{
    AccessEvidence, DeclarationCheck, EncodingEvidence, ExtentCeiling, LayoutAgreement,
    LayoutEvidence, NativeWire, NativeWireError, RegistryState, ReleaseCheck, WireSetup,
    WriterRequirement,
};
// Value layout.
pub use layout::{FieldSpan, LayoutExtent, NativeLayout, ScalarKind};
// Arrival admission.
pub use arrival::{
    AdmittedArrival, CallTieCheck, PendingArrival, ScreenCheck, ScreenedArrival, SenderMembership,
};
pub use profile::{AccessBranch, AdmittedExtent, NativeProfile, VerifiedShape};
pub use view::{
    AccessPath, ArrivalFrame, DirectAccessCheck, PayloadPresence, PeerCompatibility, SharingMode,
    WriterEvidence, WriterExclusion,
};
// Private copies.
pub use copy_plan::{CopyMechanism, CopyPlan, CopyPreparation, CopyService, StorageReservation};
pub use lease::{StagingBuffer, STAGED_HEADER_LEN};
// Leases and deadlines.
pub use lease::{
    BorrowError, DeadlineBound, NativeLease, ReturnStatus, ReturnTiming, StorageKey, WaitPolicy,
    WaitProgress, WaitSignal,
};
// Transmit storage.
pub use lease::{TransmitError, TransmitPath, TransmitState};

#[cfg(test)]
mod tests;
