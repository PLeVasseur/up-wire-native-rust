// SPDX-License-Identifier: Apache-2.0
//! Direct-view eligibility, access paths and non-aliasing storage checks.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Trust`, `Trust.eligible`, `Path`,
//! `eligiblePath`, `Writer`, `Frame`, `storageOK`, `judgedAddress`, `permitted`).

use crate::copy_plan::{CopyPreparation, CopyService};
use crate::layout::NativeLayout;

/// Whether shared state is written in one or both directions (`Native.Trust.bilateral`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum SharingMode {
    /// One-way binding.
    OneWay,
    /// Shared state written both ways; the reader must match the recorded service level.
    Bilateral,
}

/// Integrity evidence for a direct shared loan (`Native.Trust`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct PeerCompatibility {
    /// Known writer integrity level, or `None` for an unknown writer.
    pub writer_level: Option<u32>,
    /// Integrity level of the receiving port.
    pub reader_level: u32,
    /// One-way or bilateral sharing.
    pub sharing: SharingMode,
    /// Recorded integrity level of the service.
    pub service_level: u32,
}

impl PeerCompatibility {
    /// A known writer at least as strong as the reader, serving a bilateral reader only at the
    /// recorded service level (`Native.Trust.eligible`).
    #[must_use]
    pub const fn is_eligible(&self) -> bool {
        let writer_ok = match self.writer_level {
            Some(level) => self.reader_level <= level,
            None => false,
        };
        let sharing_ok = match self.sharing {
            SharingMode::OneWay => true,
            SharingMode::Bilateral => self.reader_level == self.service_level,
        };
        writer_ok && sharing_ok
    }
}

/// Whether the writer is excluded for the whole lease of a direct view (`Native.Frame.exclusive`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum WriterExclusion {
    /// The writer is excluded throughout the lease.
    Exclusive,
    /// The writer may still write the shared storage.
    Shared,
}

/// Whether the arrival carries a payload, distinguishing missing from zero-length
/// (`Rpc.Packet.present`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum PayloadPresence {
    /// A payload, possibly of zero length, is present.
    Present,
    /// No payload is present.
    Absent,
}

/// Observed writer layout fingerprint, generation and optional selector (`Native.Writer`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct WriterEvidence {
    /// Fingerprint of the observed layout and ABI descriptor.
    pub fingerprint: u64,
    /// Observed peer generation.
    pub generation: u64,
    /// Optional lookup selector.
    pub selector: Option<u64>,
}

/// Acquired physical and metadata evidence of one arrival, before any payload access
/// (`Native.Frame`).
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct ArrivalFrame {
    /// Acquired address of the source allocation.
    pub base: u64,
    /// Available octets of the source allocation.
    pub capacity: u64,
    /// Length of the initialized prefix.
    pub initialized: u64,
    /// Storage lease generation.
    pub generation: u64,
    /// Outer payload extent `P` in octets.
    pub payload_len: u64,
    /// Presence of the payload.
    pub presence: PayloadPresence,
    /// Writer exclusion over the lease.
    pub exclusion: WriterExclusion,
    /// Outer payload encoding identifier (`EncodingId`, 16 bits on every binding).
    pub encoding_id: u16,
    /// Writer evidence, when applicable.
    pub writer: Option<WriterEvidence>,
}

impl ArrivalFrame {
    /// Legal outer-extent access: a present payload at a non-null, non-wrapping address range
    /// inside the available and initialized octets (`Native.storageOK` and
    /// `Profile.Wires.Native.legalAccessOK` address-range bound). Alignment is not checked here.
    #[must_use]
    pub const fn storage_ok(&self) -> bool {
        matches!(self.presence, PayloadPresence::Present)
            && self.base != 0
            && self.base.checked_add(self.capacity).is_some()
            && self.payload_len <= self.capacity
            && self.payload_len <= self.initialized
    }
}

/// Direct-view eligibility of one arrival: writer exclusion and eligible trust
/// (`Native.permitted (.direct t)`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct DirectAccessCheck {
    /// Trust evidence fixed at setup.
    pub peer: PeerCompatibility,
    /// Writer exclusion observed for this arrival.
    pub exclusion: WriterExclusion,
}

impl DirectAccessCheck {
    /// True iff the writer is excluded and the trust is eligible.
    #[must_use]
    pub const fn permits(&self) -> bool {
        matches!(self.exclusion, WriterExclusion::Exclusive) && self.peer.is_eligible()
    }
}

/// Setup-fixed receive access: a direct shared loan or a private reserved copy
/// (`Native.Path`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum AccessPath {
    /// Shared loan with integrity evidence.
    Direct(PeerCompatibility),
    /// Private destination safe even with a racing writer.
    PrivateCopy(CopyPreparation),
}

impl AccessPath {
    /// Setup eligibility of the access path for a header of `header_len` octets
    /// (`Native.eligiblePath`).
    #[must_use]
    pub fn is_eligible(
        &self,
        agreed: &NativeLayout,
        header_len: u32,
        service: Option<CopyService>,
    ) -> bool {
        match self {
            AccessPath::Direct(peer) => peer.is_eligible(),
            AccessPath::PrivateCopy(copy) => copy.is_eligible(agreed, header_len, service),
        }
    }

    /// Per-arrival permission of the access path (`Native.permitted`).
    #[must_use]
    pub fn permits(
        &self,
        agreed: &NativeLayout,
        frame: &ArrivalFrame,
        service: Option<CopyService>,
    ) -> bool {
        match self {
            AccessPath::Direct(peer) => DirectAccessCheck {
                peer: *peer,
                exclusion: frame.exclusion,
            }
            .permits(),
            AccessPath::PrivateCopy(copy) => copy.permits(agreed, frame, service),
        }
    }

    /// Address of the storage judged by the Value branch: the arrival base on a direct route
    /// and the reserved private destination on a copy route (`Native.judgedAddress`).
    #[must_use]
    pub const fn judged_address(&self, frame: &ArrivalFrame) -> u64 {
        match self {
            AccessPath::Direct(_) => frame.base,
            AccessPath::PrivateCopy(copy) => copy.destination,
        }
    }
}
