// SPDX-License-Identifier: Apache-2.0
//! Allocation-free agreed-layout native wire core.
//!
//! The crate checks a released native layout agreement and pre-shifted field spans at setup,
//! builds [`ArrivalFrame`] strictly from [`up_core::LeaseEvidence`], admits native arrivals in
//! the specified pre-copy and post-copy order with a live storage-address tie, issues Plain
//! leases via [`NativeLease::issue_plain`] and Profile 1 verified protected leases for Topic,
//! Request, and Response routes via [`NativeLease::issue_protected`], enforces no application
//! value view prior to CRC verification, tracks deadline progress, and sequences single-use
//! transmit storage. Every core operation refines the live
//! `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`
//! specifications (`up-spec-lean4` `v0.12.1`).
//!
//! PRODUCTION = NO-GO. SILICON_QUALIFICATION = NO-GO. ASIL-B = NO-GO.
//! QEMU_EMULATED_ONLY. PRODUCT_QUALIFICATION_PASS = false.
//!
//! # Examples
//!
//! Screen, admit, and verify a protected Topic with Profile 1 multi-span CRC-64/XZ, and issue a
//! separate Plain lease:
//!
//! ```
//! use up_core::{LeaseEvidence, LoanAccessClass};
//! use up_wire_e2e::{DataId, E2eProfile1, Incarnation, OriginKind, SequenceCounter, SequenceStamp};
//! use up_wire_native::*;
//!
//! #[repr(align(8))]
//! struct Aligned<const N: usize>([u8; N]);
//!
//! const SENDER: DataId = DataId::new(0xd10b_aa8f);
//! const SPANS: [FieldSpan; 1] = [FieldSpan { offset: 0, size: 24 }];
//!
//! let mut setup = WireSetup {
//!     route: NativeProfile::Topic,
//!     ceiling: ExtentCeiling::V1,
//!     value_layout: LayoutEvidence {
//!         value: NativeLayout::new(24, 8)?,
//!         agreement: LayoutAgreement::Matching,
//!         declaration: DeclarationCheck::Flattened,
//!         spans: Some(&SPANS),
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
//!     declared_senders: &[SENDER],
//! };
//! let wire = NativeWire::setup(&setup)?;
//!
//! // Build a valid 56-octet Topic frame (32-octet Profile 1 header + 24-octet value).
//! let mut buf = Aligned([0u8; 64]);
//! let stamp = SequenceStamp::new(SequenceCounter::new(1)?, Incarnation::new(2)?);
//! let hdr = E2eProfile1::protect_origin_spans(
//!     OriginKind::Topic,
//!     SENDER,
//!     stamp,
//!     &buf.0[32..56],
//!     wire.covered_spans(),
//! )?;
//! buf.0[..32].copy_from_slice(hdr.as_bytes());
//! let payload = &buf.0[..56];
//!
//! let evidence = LeaseEvidence {
//!     payload_base: buf.0.as_ptr().addr(),
//!     payload_align: 8,
//!     extent: 64,
//!     initialized_len: 56,
//!     generation: 1,
//!     access_class: LoanAccessClass::Held,
//! };
//! let frame = ArrivalFrame::from_lease_evidence(
//!     evidence,
//!     56,
//!     PayloadPresence::Present,
//!     0xf001,
//!     Some(WriterEvidence { fingerprint: 0xabcd, generation: 7, selector: None }),
//! )?;
//! assert!(matches!(wire.preflight(&frame, &payload[..55]), Err(NativeWireError::Length)));
//!
//! let check = ScreenCheck::ingress(WaitPolicy::Idle, SENDER);
//! let arrival = wire.screen(&frame, &check)?.preflight(payload)?;
//! assert_eq!(arrival.image_len(), 56);
//! // Protected arrivals expose no value view prior to Profile 1 CRC verification.
//! assert!(arrival.plain_image().is_none());
//!
//! let protected = NativeLease::issue_protected(arrival)?;
//! assert_eq!(protected.owner(), ReturnStatus::Held);
//! assert_eq!(protected.span(0), Some(&payload[32..56]));
//! let returned = protected.release(ReturnTiming::Immediate);
//! assert_eq!(returned.owner(), ReturnStatus::Returned);
//!
//! // A separate Plain route has no header and uses `NativeLease::issue_plain`.
//! setup.route = NativeProfile::Plain;
//! setup.value_layout.spans = None;
//! setup.encoding = EncodingEvidence { encoding_id: 0, registry: RegistryState::Unselected };
//! setup.declared_senders = &[];
//! let plain = NativeWire::setup(&setup)?;
//! let plain_buf = Aligned([0u8; 24]);
//! let plain_ev = LeaseEvidence {
//!     payload_base: plain_buf.0.as_ptr().addr(),
//!     payload_align: 8,
//!     extent: 24,
//!     initialized_len: 24,
//!     generation: 1,
//!     access_class: LoanAccessClass::Held,
//! };
//! let plain_frame = ArrivalFrame::from_lease_evidence(
//!     plain_ev,
//!     24,
//!     PayloadPresence::Present,
//!     0,
//!     Some(WriterEvidence { fingerprint: 0xabcd, generation: 7, selector: None }),
//! )?;
//! let admitted = plain.screen(&plain_frame, &ScreenCheck::plain(WaitPolicy::Idle))?.preflight(&plain_buf.0)?;
//! assert_eq!(admitted.plain_image(), Some(plain_buf.0.as_slice()));
//! let lease = NativeLease::issue_plain(admitted)?;
//! assert_eq!(lease.owner(), ReturnStatus::Held);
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
    LayoutEvidence, NativeWire, NativeWireError, RegistryState, WireSetup, WriterRequirement,
    MAX_DECLARED_SENDERS, MAX_RELEASED_SPANS,
};
// Value layout.
pub use layout::{FieldSpan, LayoutExtent, NativeLayout, ScalarKind};
// Arrival admission.
pub use arrival::{
    AdmittedArrival, CallState, CallTenure, PendingArrival, PendingCall, ResponseScreen,
    ScreenCheck, ScreenedArrival,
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
    BorrowError, DeadlineBound, NativeLease, ProtectedLease, ReturnStatus, ReturnTiming,
    StorageKey, WaitPolicy, WaitProgress, WaitSignal,
};
// Transmit storage.
pub use lease::{TransmitError, TransmitPath, TransmitState};

#[cfg(test)]
mod tests;
