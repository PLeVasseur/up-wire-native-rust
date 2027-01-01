// SPDX-License-Identifier: Apache-2.0
//! Bounded private-reader copy preparation and the single-pass copy trace.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Path.copy`, the copy branches of
//! `eligiblePath` and `permitted`, `Agreement.copyService`) and
//! `UPProtocol.Spec.Wires.Native` lease rules (`copyTrace`).

use crate::layout::{divisible, NativeLayout};
use crate::profile::AdmittedExtent;
use crate::view::ArrivalFrame;

/// Whether the private destination is reserved at setup (`Path.copy privateReserved`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum StorageReservation {
    /// Private storage reserved for this route.
    Reserved,
    /// No private reservation.
    Unreserved,
}

/// Whether a copy or transfer mechanism is safe against a racing writer
/// (`Path.copy raceFree`, `Transport.forwarding raceFree`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum CopyMechanism {
    /// Safe even while the writer races.
    RaceFree,
    /// Not safe against a racing writer.
    Racing,
}

/// Copy port declaration of a two-way binding: reader and recorded service levels
/// (`Native.Agreement.copyService`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct CopyService {
    /// Integrity level of the receiving port.
    pub reader_level: u32,
    /// Recorded integrity level of the service.
    pub service_level: u32,
}

/// Setup-reserved private destination of a copy route (`Native.Path.copy`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct CopyPreparation {
    /// Address of the private destination.
    pub destination: u64,
    /// Reserved capacity of the destination in octets.
    pub capacity: u64,
    /// Whether the destination is privately reserved.
    pub reservation: StorageReservation,
    /// Whether the copy mechanism is safe against a racing writer.
    pub mechanism: CopyMechanism,
}

/// A one-way binding declares no service; a two-way binding needs equal levels.
const fn service_balanced(service: Option<CopyService>) -> bool {
    match service {
        None => true,
        Some(levels) => levels.reader_level == levels.service_level,
    }
}

impl CopyPreparation {
    /// Reservation and mechanism both safe.
    const fn reserved_and_safe(&self) -> bool {
        matches!(self.reservation, StorageReservation::Reserved)
            && matches!(self.mechanism, CopyMechanism::RaceFree)
    }

    /// Setup eligibility: a reserved, race-free, non-null, non-wrapping and `A`-aligned
    /// destination that can hold the full Value extent (`Native.eligiblePath` and
    /// `Profile.Wires.Native.pathChecks`, copy branch).
    #[must_use]
    pub fn is_eligible(
        &self,
        agreed: &NativeLayout,
        header_len: u32,
        service: Option<CopyService>,
    ) -> bool {
        self.reserved_and_safe()
            && service_balanced(service)
            && self.destination != 0
            && self.destination.checked_add(self.capacity).is_some()
            && divisible(self.destination, u64::from(agreed.alignment()))
            && agreed.extent(header_len).outer_len() <= self.capacity
    }

    /// Per-arrival permission: the destination and source allocations do not wrap, and the
    /// destination is non-null, aligned, distinct and disjoint from the source allocation and
    /// large enough for this frame (`Native.permitted` and `Profile.Wires.Native.legalAccessOK`,
    /// copy branch).
    #[must_use]
    pub fn permits(
        &self,
        agreed: &NativeLayout,
        frame: &ArrivalFrame,
        service: Option<CopyService>,
    ) -> bool {
        let dest_end = match self.destination.checked_add(self.capacity) {
            Some(stop) => stop,
            None => return false,
        };
        let src_end = match frame.base.checked_add(frame.capacity) {
            Some(stop) => stop,
            None => return false,
        };
        self.reserved_and_safe()
            && service_balanced(service)
            && self.destination != 0
            && self.destination != frame.base
            && divisible(self.destination, u64::from(agreed.alignment()))
            && frame.payload_len <= self.capacity
            && (dest_end <= frame.base || src_end <= self.destination)
    }
}

/// Byte volumes of the single private pass of a copy-route arrival, split into header staging and
/// payload copy (`Native.copyTrace`).
///
/// Both accessors return a length in octets, not a number of copies. `None` means that part of the
/// pass did not run, which differs from `Some(0)`, a pass over an empty image.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct CopyPlan {
    staged: Option<AdmittedExtent>,
    witnessed_len: Option<u64>,
}

impl CopyPlan {
    /// Record the staged classification and the witnessed private image length.
    #[must_use = "the recorded copy plan is the only result"]
    pub const fn record(staged: Option<AdmittedExtent>, image_len: Option<u64>) -> CopyPlan {
        CopyPlan {
            staged,
            witnessed_len: image_len,
        }
    }

    /// Octets staged privately to read the header pair: only an equal-extent response stages.
    #[must_use]
    pub const fn staged_header_bytes(&self) -> Option<u64> {
        match (self.staged, self.witnessed_len) {
            (Some(AdmittedExtent::EqualExtent), Some(len)) => Some(len),
            _ => None,
        }
    }

    /// Octets copied by the one post-admission payload pass of every other admitted extent.
    #[must_use]
    pub const fn copied_payload_bytes(&self) -> Option<u64> {
        match (self.staged, self.witnessed_len) {
            (Some(AdmittedExtent::EqualExtent), _) => None,
            (Some(_), Some(len)) => Some(len),
            _ => None,
        }
    }
}
