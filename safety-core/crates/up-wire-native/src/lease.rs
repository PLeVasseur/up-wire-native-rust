// SPDX-License-Identifier: Apache-2.0
//! Native sample lease ownership, protected Profile 1 lease issuance, deadline progress,
//! transmit progression and staging.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`ingress`, `verifyReplyWire`, `borrow`,
//! `Bound`, `timely`, `Wait`, `Signal`, `Progress`, `Wait.live`, `advance`, `settle`,
//! `settleNested`, `wallReading`, `Key`, `key`, `Lease`, `release`, `Transport`, `Tx`,
//! `forwardingOK`, `writeOnce`, `transmit`, `abandon`) and `UPProtocol.Spec.Wires.Rpc`
//! (`Owner`, `returnOwner`, `checkEcho`).

use crate::arrival::AdmittedArrival;
use crate::copy_plan::CopyMechanism;
use crate::layout::{divisible, u32_to_u64, usize_to_u64, NativeLayout, NativeWire};
use crate::profile::{
    read_field, response_method_ok, AccessBranch, AdmittedExtent, NativeProfile, METHOD_HEADER_LEN,
};
use crate::view::{AccessPath, ArrivalFrame};
use up_wire_e2e::{
    DataId, E2eError, E2eProfile1, EchoError, FrameKind, ReplyOutcome, SequenceStamp, VerifiedSpans,
};

/// Size of the privately staged response header on the equal-extent branch.
pub const STAGED_HEADER_LEN: usize = 48;

/// Owner state of one lease generation (`Rpc.Owner`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum ReturnStatus {
    /// Live frame.
    Held,
    /// Transferred but still charged.
    Deferred,
    /// Credit restored.
    Returned,
}

/// When a released frame's credit is restored.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum ReturnTiming {
    /// The completion returns the credit now.
    Immediate,
    /// The transfer completes later.
    Later,
}

impl ReturnStatus {
    /// Release the owner: no transfer is repeated and only an immediate completion restores
    /// the credit (`Rpc.returnOwner`).
    #[must_use = "the released owner replaces the current one"]
    pub const fn release(self, timing: ReturnTiming) -> ReturnStatus {
        match self {
            ReturnStatus::Returned => ReturnStatus::Returned,
            _ => match timing {
                ReturnTiming::Immediate => ReturnStatus::Returned,
                ReturnTiming::Later => ReturnStatus::Deferred,
            },
        }
    }
}

/// A deadline and the clock reading at the observed event (`Native.Bound`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct DeadlineBound {
    /// Last accepted instant.
    pub limit: u64,
    /// Event time, or `None` for a failed clock read.
    pub observed: Option<u64>,
}

impl DeadlineBound {
    /// Equality succeeds; a failed read expires the bound (`Native.timely`).
    #[must_use]
    pub const fn is_timely(&self) -> bool {
        match self.observed {
            Some(time) => time <= self.limit,
            None => false,
        }
    }
}

/// One wait: idle, or bounded by its operation deadline and an optional RPC TTL
/// (`Native.Wait`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum WaitPolicy {
    /// Wake-safe idle wait with no timer.
    Idle,
    /// Non-idle operation with an optional wall-clock RPC bound.
    Bounded {
        /// Monotonic operation bound.
        operation: DeadlineBound,
        /// Optional wall-clock RPC TTL bound.
        ttl: Option<DeadlineBound>,
    },
}

/// One serialized event observed by a wait (`Native.Signal`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum WaitSignal {
    /// Designated acceptance event.
    Accepted,
    /// Terminal send failure.
    SendFailure,
    /// Explicit cancellation.
    Cancel,
    /// Unrelated wakeup.
    Wake,
    /// Peer failure notification.
    PeerLoss,
    /// Shutdown notification.
    Shutdown,
}

/// Committed outcome or pending observation of one wait (`Native.Progress`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum WaitProgress {
    /// Continue waiting.
    Pending,
    /// Accepted within bounds.
    Success,
    /// Terminal send failure committed while pending and timely.
    Failed,
    /// Bound missed or clock unavailable.
    Expired,
    /// Cancelled operation.
    Cancelled,
    /// Isolated peer failure committed while pending and timely.
    ReportedLoss,
}

impl WaitPolicy {
    /// Every applicable bound was read and still holds (`Native.Wait.live`).
    #[must_use]
    pub const fn is_live(&self) -> bool {
        match self {
            WaitPolicy::Idle => true,
            WaitPolicy::Bounded { operation, ttl } => {
                let ttl_ok = match ttl {
                    Some(bound) => bound.is_timely(),
                    None => true,
                };
                operation.is_timely() && ttl_ok
            }
        }
    }

    /// Judge one event against a still-pending operation (`Native.advance`).
    #[must_use = "the judged progress is the only result"]
    pub const fn advance(&self, signal: WaitSignal) -> WaitProgress {
        if !self.is_live() {
            return WaitProgress::Expired;
        }
        match signal {
            WaitSignal::Accepted => WaitProgress::Success,
            WaitSignal::SendFailure => WaitProgress::Failed,
            WaitSignal::Cancel => WaitProgress::Cancelled,
            WaitSignal::Shutdown => match self {
                WaitPolicy::Idle => WaitProgress::Cancelled,
                WaitPolicy::Bounded { .. } => WaitProgress::Pending,
            },
            WaitSignal::PeerLoss => WaitProgress::ReportedLoss,
            WaitSignal::Wake => WaitProgress::Pending,
        }
    }

    /// Wall-clock reading of the wait, if any (`Native.wallReading`).
    #[must_use]
    pub const fn wall_reading(&self) -> Option<u64> {
        match self {
            WaitPolicy::Idle => None,
            WaitPolicy::Bounded { ttl, .. } => match ttl {
                Some(bound) => bound.observed,
                None => None,
            },
        }
    }
}

impl WaitProgress {
    /// Fold one event: the first terminating event stands (`Native.settle`).
    #[must_use = "the settled progress replaces the current one"]
    pub const fn settle(self, wait: &WaitPolicy, signal: WaitSignal) -> WaitProgress {
        match self {
            WaitProgress::Pending => wait.advance(signal),
            other => other,
        }
    }

    /// Propagate the outcome of a distinct nested wait into this enclosing operation
    /// (`Native.settleNested`).
    #[must_use = "the settled progress replaces the current one"]
    pub const fn settle_nested(self, wait: &WaitPolicy, nested: WaitProgress) -> WaitProgress {
        let signal = match nested {
            WaitProgress::Pending | WaitProgress::Success => WaitSignal::Wake,
            WaitProgress::Expired | WaitProgress::Failed | WaitProgress::ReportedLoss => {
                WaitSignal::SendFailure
            }
            WaitProgress::Cancelled => WaitSignal::Cancel,
        };
        self.settle(wait, signal)
    }

    /// Both terminal send failure and peer failure commit the failed class
    /// (`Native.Progress.isFailed`).
    #[must_use]
    pub const fn is_failed(self) -> bool {
        matches!(self, WaitProgress::Failed | WaitProgress::ReportedLoss)
    }
}

/// Owner cell key: source allocation, storage generation and actual backing store
/// (`Native.Key`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash, PartialOrd, Ord))]
pub struct StorageKey {
    source_base: u64,
    storage_generation: u64,
    backing_address: u64,
}

impl StorageKey {
    /// Key both allocations of an arrival on its access path (`Native.key`).
    #[must_use = "the computed key is the only result"]
    pub const fn for_frame(frame: &ArrivalFrame, path: &AccessPath) -> StorageKey {
        StorageKey {
            source_base: frame.base,
            storage_generation: frame.generation,
            backing_address: path.judged_address(frame),
        }
    }

    /// Identity of the whole source allocation.
    #[must_use]
    pub const fn base(&self) -> u64 {
        self.source_base
    }

    /// Storage tenure, independent of call generation.
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.storage_generation
    }

    /// Actual backing store of the view.
    #[must_use]
    pub const fn backing(&self) -> u64 {
        self.backing_address
    }
}

/// Why common pre-admission screening or lease issuance was refused (`Native.Refusal` common gates,
/// Profile 1 wire/echo verification, and `Native.borrow`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum BorrowError {
    /// Call tenure correlation failed on a response route (`Native.Refusal.tie`).
    Tie,
    /// Raw sender is outside the declared sender membership (`Native.Refusal.membership`).
    Membership,
    /// Required wall-clock read failed on a response route (`Native.Refusal.clock`).
    Clock,
    /// Acceptance deadline or call wall-clock deadline expired (`Native.Refusal.deadline`).
    Deadline,
    /// Response age exceeded its matched request TTL (`Native.Refusal.responseAge`).
    ResponseAge,
    /// Bounded native operation missed its monotonic deadline on a response
    /// (`Native.Refusal.operation`).
    Operation,
    /// Missing payload or mismatched encoding identifier on a protected route
    /// (`Native.Refusal.unprotected`).
    Unprotected,
    /// Admitted arrival bypassed [`NativeWire::screen`] and carries no common-screen proof.
    Unscreened,
    /// This route requires Profile 1 verification via [`NativeLease::issue_protected`].
    ProtectedProfile,
    /// [`NativeLease::issue_protected`] was called on an unprotected [`NativeProfile::Plain`] route.
    PlainProfile,
    /// Profile 1 framing, response-row consistency, CRC-64/XZ, or numerical identity failed
    /// (`Native.Refusal.wire`).
    Wire(E2eError),
    /// Verified response echoed another client's Data-ID (`Native.Refusal.misaddressed`).
    Misaddressed,
    /// Verified response echoed another request incarnation (`Native.Refusal.stale`).
    Stale,
    /// Verified response echoed another request counter (`Native.Refusal.wrongCall`).
    WrongCall,
    /// Verified response protected status disagreed with outer `commstatus`
    /// (`Native.Refusal.outerStatus`).
    OuterStatus,
    /// Verified header-only response carried an error or refusal outcome, so no Value lease exists.
    NonValueResponse(ReplyOutcome),
}

#[cfg(not(charon))]
impl core::fmt::Display for BorrowError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BorrowError::Tie => f.write_str("response tenure does not match an open call"),
            BorrowError::Membership => {
                f.write_str("raw sender is outside the declared route membership")
            }
            BorrowError::Clock => f.write_str("required wall-clock reading is unavailable"),
            BorrowError::Deadline => f.write_str("acceptance or call deadline expired"),
            BorrowError::ResponseAge => {
                f.write_str("response age exceeded its matched request TTL")
            }
            BorrowError::Operation => f.write_str("bounded native operation deadline expired"),
            BorrowError::Unprotected => {
                f.write_str("protected arrival is missing payload or wrong encoding")
            }
            BorrowError::Unscreened => {
                f.write_str("admitted arrival did not pass the common screen")
            }
            BorrowError::ProtectedProfile => {
                f.write_str("protected profile requires bound Profile 1 verification")
            }
            BorrowError::PlainProfile => {
                f.write_str("plain profile has no Profile 1 header; use issue_plain")
            }
            BorrowError::Wire(err) => write!(f, "Profile 1 wire verification failed: {err}"),
            BorrowError::Misaddressed => f.write_str("verified response echoes another client ID"),
            BorrowError::Stale => f.write_str("verified response echoes another incarnation"),
            BorrowError::WrongCall => f.write_str("verified response echoes another counter"),
            BorrowError::OuterStatus => {
                f.write_str("verified response status disagrees with outer commstatus")
            }
            BorrowError::NonValueResponse(outcome) => {
                write!(f, "verified response carries no value: {outcome}")
            }
        }
    }
}

#[cfg(not(charon))]
impl core::error::Error for BorrowError {}

/// Move-only protected native lease backed by Profile 1 multi-span verification over the exact
/// admitted octets (`Native.borrow` on `Topic`, `Request`, and `Response` routes).
///
/// Constructed exclusively by [`NativeLease::issue_protected`] after Profile 1 CRC-64/XZ,
/// framing, method-field, numerical Data-ID, and (on `Response`) response-row and echo
/// verification succeed.
///
/// Exposes ONLY verified span slices via [`Self::span`] and [`Self::verified`], each borrowed
/// from `&self` so no view can outlive [`Self::release`]; unverified alignment-gap and
/// struct-padding bytes are never exposed and never compared. Neither `Copy` nor `Clone`, and
/// [`Self::release`] consumes `self` to statically revoke read access:
///
/// ```compile_fail,E0382
/// use up_wire_native::{ProtectedLease, ReturnTiming};
/// fn use_after_release(lease: ProtectedLease<'_, '_>) {
///     let _released = lease.release(ReturnTiming::Immediate);
///     let _ = lease.span(0);
/// }
/// ```
///
/// ```compile_fail,E0505
/// use up_wire_native::{ProtectedLease, ReturnTiming};
/// fn view_outlives_release(lease: ProtectedLease<'_, '_>) {
///     let view = lease.span(0);
///     let _released = lease.release(ReturnTiming::Later);
///     let _ = view.map(|bytes| bytes.len());
/// }
/// ```
#[must_use = "a protected lease must be held or released"]
pub struct ProtectedLease<'a, 'i> {
    lease: NativeLease,
    verified: VerifiedSpans<'i, 'a>,
}

impl<'a, 'i> ProtectedLease<'a, 'i> {
    /// Storage identity and generation of the lease.
    #[must_use = "the lease key is the only result"]
    pub const fn key(&self) -> StorageKey {
        self.lease.key()
    }

    /// Current owner state (always [`ReturnStatus::Held`] while the [`ProtectedLease`] is live).
    #[must_use = "the owner state is the only result"]
    pub const fn owner(&self) -> ReturnStatus {
        self.lease.owner()
    }

    /// Validated backing layout bound to this generation.
    #[must_use = "the bound layout is the only result"]
    pub const fn layout(&self) -> NativeLayout {
        self.lease.layout()
    }

    /// Fixed wire header size (`32` for Topic, `48` for Request/Response).
    #[must_use]
    pub const fn header_len(&self) -> u32 {
        self.lease.header_len()
    }

    /// Verified Profile 1 multi-span view over the exact admitted octets, tied to this lease
    /// borrow so no view can outlive [`Self::release`].
    #[must_use = "inspect the verified spans"]
    pub const fn verified(&self) -> VerifiedSpans<'_, 'a> {
        self.verified
    }

    /// Verified sender numerical [`DataId`] from the Profile 1 header.
    pub fn data_id(&self) -> DataId {
        self.verified.data_id()
    }

    /// Verified sequence counter and incarnation stamp from the Profile 1 header.
    pub fn stamp(&self) -> SequenceStamp {
        self.verified.stamp()
    }

    /// Number of verified value spans covered by Profile 1 CRC-64/XZ on this route.
    #[must_use]
    pub const fn span_count(&self) -> usize {
        self.verified.span_count()
    }

    /// Borrow the verified octets of covered span `index`, or `None` if out of range.
    ///
    /// The returned slice borrows `&self` and cannot outlive [`Self::release`]. Never exposes
    /// unverified alignment-gap or struct-padding bytes outside the route's pre-shifted spans.
    #[must_use]
    pub fn span(&self, index: usize) -> Option<&[u8]> {
        self.verified.span(index)
    }

    /// Release revokes every read of this protected lease even when return is deferred
    /// (`Native.release`), consuming `self` and returning the released [`NativeLease`] custody
    /// state with no payload view.
    #[must_use = "the released lease replaces the live one"]
    pub const fn release(self, timing: ReturnTiming) -> NativeLease {
        self.lease.release(timing)
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for ProtectedLease<'_, '_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProtectedLease")
            .field("lease", &self.lease)
            .field("verified", &self.verified)
            .finish()
    }
}

// Compare verified state only (`NativeLease` metadata + `VerifiedSpans` verified header and span
// octets); unverified alignment-gap and struct-padding bytes are never read.
#[cfg(not(charon))]
impl core::cmp::PartialEq for ProtectedLease<'_, '_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.lease == other.lease && self.verified == other.verified
    }
}

#[cfg(not(charon))]
impl core::cmp::Eq for ProtectedLease<'_, '_> {}

/// Lease state of one Value, bound to its key, validated layout and header length
/// (`Native.Lease`).
///
/// This is the state that a deployment ledger moves through its phases. It performs no return by
/// itself, and `core` has no destructor here on purpose: dropping it returns nothing. It is
/// move-only, so one value cannot be released twice:
///
/// ```compile_fail,E0382
/// use up_wire_native::{NativeLease, ReturnTiming};
/// fn twice(lease: NativeLease) {
///     let first = lease.release(ReturnTiming::Later);
///     let second = lease.release(ReturnTiming::Later);
///     drop((first, second));
/// }
/// ```
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
#[must_use]
pub struct NativeLease {
    lease_key: StorageKey,
    holder: ReturnStatus,
    agreed_layout: NativeLayout,
    header_bytes: u32,
}

impl NativeLease {
    /// Issue one live Held lease for a screened Plain Value (`Native.borrow`).
    ///
    /// Plain has no wire header and requires no Profile 1 check. Protected routes (`Topic`,
    /// `Request`, `Response`) must use [`NativeLease::issue_protected`].
    ///
    /// ```compile_fail,E0061
    /// use up_wire_native::*;
    /// fn crossed(a: AdmittedArrival<'_, '_>, b: AdmittedArrival<'_, '_>) {
    ///     let _ = NativeLease::issue_plain(b, a);
    /// }
    /// ```
    ///
    /// # Errors
    ///
    /// [`BorrowError::Unscreened`] for raw admission on any route, then
    /// [`BorrowError::ProtectedProfile`] for Topic, Request or Response.
    #[must_use = "an issued lease must be held or released"]
    pub const fn issue_plain(
        admitted: AdmittedArrival<'_, '_>,
    ) -> Result<NativeLease, BorrowError> {
        if !admitted.screened {
            return Err(BorrowError::Unscreened);
        }
        if !matches!(admitted.wire.profile(), NativeProfile::Plain) {
            return Err(BorrowError::ProtectedProfile);
        }
        Ok(NativeLease {
            lease_key: admitted.lease_key,
            holder: ReturnStatus::Held,
            agreed_layout: admitted.wire.layout(),
            header_bytes: 0,
        })
    }

    /// Single protected-lease issuance entry point for `Topic`, `Request`, and `Response` routes
    /// (`Native.ingress` / `Native.verifyReplyWire` / `Native.borrow`).
    ///
    /// Verifies Profile 1 framing, method fields, response-row consistency, CRC-64/XZ over the
    /// header front and the route's pre-shifted [`CoveredSpan`](up_wire_e2e::CoveredSpan)s,
    /// numerical Data-ID membership and expectation, and (for `Response`) reply echo fields over
    /// **exactly the admitted octets**, before issuing a [`ProtectedLease`] exposing ONLY the
    /// verified span slices.
    ///
    /// Stateful sender replay-window progression (`up_wire_e2e::ReplayWindow`) remains external
    /// and caller-driven using [`ProtectedLease::stamp`].
    ///
    /// # Errors
    ///
    /// * [`BorrowError::Unscreened`] if `admitted` bypassed [`NativeWire::screen`].
    /// * [`BorrowError::PlainProfile`] if `admitted` came from a [`NativeProfile::Plain`] route.
    /// * [`BorrowError::Membership`] or [`BorrowError::Tie`] if required screened identity or
    ///   reply expectation is missing.
    /// * [`BorrowError::Wire`] if Profile 1 framing, response-row consistency, CRC-64/XZ, or
    ///   numerical identity fails (`Corrupt`, `UndeclaredId`, `IdentityMismatch`).
    /// * [`BorrowError::Misaddressed`], [`BorrowError::Stale`], [`BorrowError::WrongCall`], or
    ///   [`BorrowError::OuterStatus`] if a `Response` fails echo verification.
    /// * [`BorrowError::NonValueResponse`] if a verified `Response` is header-only (ordinary error
    ///   or refusal carrying no Value).
    #[must_use = "an issued protected lease must be held or released"]
    pub fn issue_protected<'a, 'i>(
        admitted: AdmittedArrival<'a, 'i>,
    ) -> Result<ProtectedLease<'a, 'i>, BorrowError> {
        if !admitted.screened {
            return Err(BorrowError::Unscreened);
        }
        let kind = match admitted.wire.profile() {
            NativeProfile::Plain => return Err(BorrowError::PlainProfile),
            NativeProfile::Topic => FrameKind::Topic,
            NativeProfile::Request => FrameKind::Request,
            NativeProfile::Response => FrameKind::Response,
        };
        let expected = match admitted.expected_sender {
            Some(sender) => sender,
            None => return Err(BorrowError::Membership),
        };
        let is_value_branch = matches!(admitted.branch, AccessBranch::Value);
        if matches!(kind, FrameKind::Response) {
            if usize_to_u64(admitted.image.len()) < u32_to_u64(METHOD_HEADER_LEN) {
                return Err(BorrowError::Wire(E2eError::Corrupt));
            }
            let result_byte = match read_field(admitted.image, 29, 1) {
                Some(val) => val,
                None => return Err(BorrowError::Wire(E2eError::Corrupt)),
            };
            let result_is_value = result_byte == 0;
            if is_value_branch != result_is_value {
                return Err(BorrowError::Wire(E2eError::Corrupt));
            }
        }
        let spans = if matches!(kind, FrameKind::Response) && !is_value_branch {
            &[]
        } else {
            admitted.wire.covered_spans()
        };
        let verified = match E2eProfile1::verify_spans(
            kind,
            expected,
            admitted.wire.declared_senders(),
            admitted.image,
            spans,
        ) {
            Ok(verified) => verified,
            Err(err) => return Err(BorrowError::Wire(err)),
        };
        if matches!(kind, FrameKind::Response) {
            let reply = match admitted.reply {
                Some(reply) => reply,
                None => return Err(BorrowError::Tie),
            };
            if let Err(echo_err) = verified.check_echo(&reply) {
                return Err(match echo_err {
                    EchoError::ClientMismatch => BorrowError::Misaddressed,
                    EchoError::StampMismatch => {
                        if verified.stamp().incarnation.get() != reply.sent_stamp.incarnation.get()
                        {
                            BorrowError::Stale
                        } else {
                            BorrowError::WrongCall
                        }
                    }
                    EchoError::StatusMismatch => BorrowError::OuterStatus,
                    EchoError::NotAResponse => BorrowError::Wire(E2eError::Corrupt),
                });
            }
            if !is_value_branch {
                return match verified.reply_outcome() {
                    Some(outcome) => Err(BorrowError::NonValueResponse(outcome)),
                    None => Err(BorrowError::Wire(E2eError::Corrupt)),
                };
            }
        }
        Ok(ProtectedLease {
            lease: NativeLease {
                lease_key: admitted.lease_key,
                holder: ReturnStatus::Held,
                agreed_layout: admitted.wire.layout(),
                header_bytes: admitted.wire.profile().header_len(),
            },
            verified,
        })
    }

    /// Release revokes every read of this lease even when the return is deferred
    /// (`Native.release`).
    #[must_use = "the released lease replaces the live one"]
    pub const fn release(self, timing: ReturnTiming) -> NativeLease {
        NativeLease {
            lease_key: self.lease_key,
            holder: self.holder.release(timing),
            agreed_layout: self.agreed_layout,
            header_bytes: self.header_bytes,
        }
    }

    /// Storage identity and generation of the lease.
    #[must_use = "the lease key is the only result"]
    pub const fn key(&self) -> StorageKey {
        self.lease_key
    }

    /// Current owner state.
    #[must_use = "the owner state is the only result"]
    pub const fn owner(&self) -> ReturnStatus {
        self.holder
    }

    /// Validated backing layout bound to this generation.
    #[must_use = "the bound layout is the only result"]
    pub const fn layout(&self) -> NativeLayout {
        self.agreed_layout
    }

    /// Fixed wire header size of the route that issued this generation.
    #[must_use]
    pub const fn header_len(&self) -> u32 {
        self.header_bytes
    }
}

/// Transmit path fixed before a grant, determining the copy count (`Native.Transport`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum TransmitPath {
    /// Binding loan.
    ZeroCopy,
    /// Single owned boundary transfer.
    Owned,
    /// One aligned egress copy.
    Forwarding {
        /// Landing address.
        address: u64,
        /// Transport alignment.
        alignment: u64,
        /// Race safety of the transfer.
        mechanism: CopyMechanism,
    },
}

impl TransmitPath {
    const fn forwards_cleanly(address: u64, alignment: u64, mechanism: CopyMechanism) -> bool {
        matches!(mechanism, CopyMechanism::RaceFree)
            && address > 0
            && alignment > 0
            && divisible(address, alignment)
    }

    /// Forwarding eligibility under the agreed layout and route header length; other paths
    /// are unaffected (`Native.forwardingOK`).
    #[must_use]
    pub const fn forwarding_ok(&self, agreed: &NativeLayout, header_len: u32) -> bool {
        match self {
            TransmitPath::Forwarding {
                address,
                alignment,
                mechanism,
            } => {
                TransmitPath::forwards_cleanly(*address, *alignment, *mechanism)
                    && (header_len == 0 || divisible(*address, u32_to_u64(agreed.alignment())))
            }
            _ => true,
        }
    }
}

/// Why a transmit phase change was refused. The previous state is still valid.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum TransmitError {
    /// The operation does not apply to the current phase.
    WrongPhase,
    /// The forwarding address, alignment or mechanism is not eligible.
    Forwarding,
    /// The granted capacity is not the outer extent `E` of this route.
    Capacity,
    /// The frame length is not the extent of its write branch.
    Length,
    /// The method fields of a header-only response are not a legal row.
    ResponseHeader,
}

#[cfg(not(charon))]
impl core::fmt::Display for TransmitError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            TransmitError::WrongPhase => "transmit storage is in another phase",
            TransmitError::Forwarding => "forwarding path is not eligible",
            TransmitError::Capacity => "granted capacity is not the route extent",
            TransmitError::Length => "frame length is not the extent of its write branch",
            TransmitError::ResponseHeader => "header-only response fields are not legal",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for TransmitError {}

/// Explicit single-use transmit storage phases (`Native.Tx`).
///
/// This is a model value and not a send right. It is `Copy` and its variants are public so that a
/// ledger can compute the next phase and keep the old one after a refusal. Whoever owns the
/// physical slot has to accept each transition once.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum TransmitState {
    /// No grant held.
    Pending,
    /// Writable uninitialized slot with maximum capacity `E`.
    Granted {
        /// Fixed transmit path.
        path: TransmitPath,
        /// Slot capacity in octets.
        capacity: u64,
    },
    /// Complete write ready for transfer.
    Initialized {
        /// Fixed transmit path.
        path: TransmitPath,
        /// Initialized octets.
        written: u64,
        /// Selected write branch.
        branch: AccessBranch,
    },
    /// Access consumed with the boundary copy count.
    Sent {
        /// Boundary copies performed.
        copies: u8,
    },
    /// Unused grant relinquished.
    Returned,
}

impl TransmitState {
    /// Grant a fresh uninitialized slot of capacity `E` from the pending state
    /// (`Native.PreparedTxStep.grant`).
    ///
    /// # Errors
    ///
    /// [`TransmitError::WrongPhase`] unless the state is pending.
    pub const fn grant(
        self,
        wire: &NativeWire,
        path: TransmitPath,
    ) -> Result<TransmitState, TransmitError> {
        match self {
            TransmitState::Pending => Ok(TransmitState::Granted {
                path,
                capacity: wire
                    .layout()
                    .extent(wire.profile().header_len())
                    .outer_len(),
            }),
            _ => Err(TransmitError::WrongPhase),
        }
    }

    /// One in-place write of a granted slot initializing exactly the selected extent
    /// (`Native.writeOnce`).
    ///
    /// # Errors
    ///
    /// The first failing check, in this order: [`TransmitError::WrongPhase`],
    /// [`TransmitError::Forwarding`], [`TransmitError::Capacity`], [`TransmitError::Length`],
    /// [`TransmitError::ResponseHeader`].
    pub fn write_once(
        self,
        wire: &NativeWire,
        frame: &[u8],
    ) -> Result<TransmitState, TransmitError> {
        let (path, capacity) = match self {
            TransmitState::Granted { path, capacity } => (path, capacity),
            _ => return Err(TransmitError::WrongPhase),
        };
        let agreed = wire.layout();
        let header = wire.profile().header_len();
        if !path.forwarding_ok(&agreed, header) {
            return Err(TransmitError::Forwarding);
        }
        if capacity != agreed.extent(header).outer_len() {
            return Err(TransmitError::Capacity);
        }
        let branch = match wire.profile().write_branch(frame) {
            Ok(branch) => branch,
            Err(_) => return Err(TransmitError::Length),
        };
        let len = usize_to_u64(frame.len());
        if len != wire.profile().write_extent(&agreed, branch) || len > capacity {
            return Err(TransmitError::Length);
        }
        let length_field_48 = match read_field(frame, 4, 4) {
            Some(field_len) => field_len == 48,
            None => false,
        };
        if matches!(branch, AccessBranch::HeaderOnly)
            && !(response_method_ok(frame) && length_field_48)
        {
            return Err(TransmitError::ResponseHeader);
        }
        Ok(TransmitState::Initialized {
            path,
            written: len,
            branch,
        })
    }

    /// Consume initialized storage; forwarding goes only to aligned, non-null egress
    /// (`Native.transmit`).
    ///
    /// # Errors
    ///
    /// [`TransmitError::WrongPhase`] unless the state is initialized, then
    /// [`TransmitError::Forwarding`] for an ineligible egress.
    pub const fn transmit(self) -> Result<TransmitState, TransmitError> {
        match self {
            TransmitState::Initialized { path, .. } => match path {
                TransmitPath::ZeroCopy => Ok(TransmitState::Sent { copies: 0 }),
                TransmitPath::Owned => Ok(TransmitState::Sent { copies: 1 }),
                TransmitPath::Forwarding {
                    address,
                    alignment,
                    mechanism,
                } => {
                    if TransmitPath::forwards_cleanly(address, alignment, mechanism) {
                        Ok(TransmitState::Sent { copies: 1 })
                    } else {
                        Err(TransmitError::Forwarding)
                    }
                }
            },
            _ => Err(TransmitError::WrongPhase),
        }
    }

    /// End access on a failed or cancelled send (`Native.abandon`).
    ///
    /// # Errors
    ///
    /// [`TransmitError::WrongPhase`] unless a grant or an initialized slot is held.
    pub const fn abandon(self) -> Result<TransmitState, TransmitError> {
        match self {
            TransmitState::Granted { .. } | TransmitState::Initialized { .. } => {
                Ok(TransmitState::Returned)
            }
            _ => Err(TransmitError::WrongPhase),
        }
    }
}

/// Private reserved header staging of an equal-extent response (`Native.Acquisition.staging`).
///
/// Move-only, so the staged image has a single owner. `Debug` prints its length only.
///
/// ```compile_fail,E0382
/// fn twice(staged: up_wire_native::StagingBuffer) {
///     let first = staged;
///     let second = staged;
///     drop((first, second));
/// }
/// ```
#[cfg_attr(not(charon), derive(PartialEq, Eq))]
#[must_use]
pub struct StagingBuffer {
    header_image: [u8; STAGED_HEADER_LEN],
}

impl StagingBuffer {
    /// Stage exactly one 48-octet response header privately; any other length is refused.
    ///
    /// `None` has this one cause.
    #[must_use]
    pub fn stage(source: &[u8]) -> Option<StagingBuffer> {
        if source.len() != STAGED_HEADER_LEN {
            return None;
        }
        let mut header_image = [0u8; STAGED_HEADER_LEN];
        header_image.copy_from_slice(source);
        Some(StagingBuffer { header_image })
    }

    /// The private staged image.
    #[must_use]
    pub const fn image(&self) -> &[u8] {
        &self.header_image
    }

    /// Branch selected by the private header pair (`Native.AdmittedExtent.branch .tie`).
    #[must_use = "the selected branch decides whether the Value is checked"]
    pub fn select_branch(&self) -> AccessBranch {
        match AdmittedExtent::EqualExtent.branch(&self.header_image) {
            Ok(branch) => branch,
            // Unreachable: `header_image` is always `STAGED_HEADER_LEN` (48) octets.
            Err(_) => AccessBranch::HeaderOnly,
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for StagingBuffer {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("StagingBuffer")
            .field("image_len", &self.header_image.len())
            .finish()
    }
}
