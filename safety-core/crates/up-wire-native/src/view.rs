// SPDX-License-Identifier: Apache-2.0
//! Direct-view eligibility, access paths and non-aliasing storage checks.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Trust`, `Trust.eligible`, `Path`,
//! `eligiblePath`, `Writer`, `Frame`, `storageOK`, `judgedAddress`, `permitted`).

use crate::copy_plan::{CopyPreparation, CopyService};
use crate::layout::{u32_to_u64, usize_to_u64, NativeLayout, NativeWireError};
use up_core::{LeaseEvidence, LoanAccessClass};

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
///
/// Fields are private so callers cannot forge an unchecked base address, extent, or exclusion
/// class. Construct one strictly from [`up_core::LeaseEvidence`] via
/// [`ArrivalFrame::from_lease_evidence`].
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct ArrivalFrame {
    pub(crate) base: u64,
    pub(crate) capacity: u64,
    pub(crate) initialized: u64,
    pub(crate) generation: u64,
    pub(crate) payload_len: u64,
    pub(crate) presence: PayloadPresence,
    pub(crate) exclusion: WriterExclusion,
    pub(crate) encoding_id: u16,
    pub(crate) writer: Option<WriterEvidence>,
}

impl ArrivalFrame {
    /// Construct an arrival frame strictly from validated [`up_core::LeaseEvidence`].
    ///
    /// Enforces non-zero `evidence.payload_base`, [`LeaseEvidence::is_valid`] (nonzero
    /// power-of-two alignment, aligned non-wrapping address range, and
    /// `initialized_len <= extent`), and derives [`WriterExclusion`] directly from
    /// [`LoanAccessClass`] (`Held => Exclusive`, `SourceAccess => Shared`).
    ///
    /// # Errors
    ///
    /// Returns [`NativeWireError::Storage`] when `evidence.payload_base == 0` or
    /// `!evidence.is_valid()`.
    pub const fn from_lease_evidence(
        evidence: LeaseEvidence,
        payload_len: u64,
        presence: PayloadPresence,
        encoding_id: u16,
        writer: Option<WriterEvidence>,
    ) -> Result<ArrivalFrame, NativeWireError> {
        if evidence.payload_base == 0 || !evidence.is_valid() {
            return Err(NativeWireError::Storage);
        }
        let exclusion = match evidence.access_class {
            LoanAccessClass::Held => WriterExclusion::Exclusive,
            LoanAccessClass::SourceAccess => WriterExclusion::Shared,
        };
        Ok(ArrivalFrame {
            base: usize_to_u64(evidence.payload_base),
            capacity: u32_to_u64(evidence.extent),
            initialized: u32_to_u64(evidence.initialized_len),
            generation: evidence.generation,
            payload_len,
            presence,
            exclusion,
            encoding_id,
            writer,
        })
    }

    /// Acquired address of the source allocation (guaranteed non-zero for constructed frames).
    #[must_use]
    pub const fn base(&self) -> u64 {
        self.base
    }

    /// Available octets of the source allocation.
    #[must_use]
    pub const fn capacity(&self) -> u64 {
        self.capacity
    }

    /// Length of the initialized prefix in octets.
    #[must_use]
    pub const fn initialized(&self) -> u64 {
        self.initialized
    }

    /// Storage lease generation.
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    /// Outer payload extent `P` in octets.
    #[must_use]
    pub const fn payload_len(&self) -> u64 {
        self.payload_len
    }

    /// Presence of the payload.
    #[must_use = "the payload presence is the only result"]
    pub const fn presence(&self) -> PayloadPresence {
        self.presence
    }

    /// Writer exclusion over the lease, derived from [`LoanAccessClass`].
    #[must_use = "the writer exclusion is the only result"]
    pub const fn exclusion(&self) -> WriterExclusion {
        self.exclusion
    }

    /// Outer payload encoding identifier (`EncodingId`, 16 bits on every binding).
    #[must_use]
    pub const fn encoding_id(&self) -> u16 {
        self.encoding_id
    }

    /// Writer evidence, when applicable.
    #[must_use]
    pub const fn writer(&self) -> Option<WriterEvidence> {
        self.writer
    }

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

    /// Enclosing `(base, capacity)` interval of the storage judged by [`crate::PendingArrival::postcopy`].
    #[must_use]
    pub(crate) const fn judged_storage(&self, frame: &ArrivalFrame) -> (u64, u64) {
        match self {
            AccessPath::Direct(_) => (frame.base, frame.capacity),
            AccessPath::PrivateCopy(copy) => (copy.destination, copy.capacity),
        }
    }
}
