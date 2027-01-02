// SPDX-License-Identifier: Apache-2.0
//! Common pre-admission screening and native arrival evidence bound to its descriptor.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Screened`, `screened`, `timedReply`,
//! `assessWithAge`, `postcopy`) and `UPProtocol.Spec.Wires.Rpc` (`screen`, `correlate`,
//! `timeVerdict`). The specification judges the bytes that the frame itself carries. Here the
//! image arrives separately, so [`PendingArrival::postcopy`] requires its length to equal the
//! admitted `P` and ties its runtime address to the judged storage interval (`frame.base` on
//! direct routes, `copy.destination` on copy routes).

use crate::layout::{usize_to_u64, NativeLayout, NativeWire, NativeWireError};
use crate::lease::{StorageKey, WaitPolicy};
use crate::profile::{AccessBranch, AdmittedExtent, NativeProfile};
use crate::view::ArrivalFrame;
use up_wire_e2e::{DataId, ReplyExpectation};

/// Lifecycle state of an RPC client call checked by [`PendingCall::correlates`]
/// (`Rpc.Client.openCall` / `Rpc.Client.claimed`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum CallState {
    /// Call is open and no arrival currently holds its serialization claim.
    Open,
    /// Call is open, but another arrival already holds its serialization claim.
    Claimed,
    /// Call is closed and accepts no further responses.
    Closed,
}

/// Immutable call tenure disambiguating method, request correlation ID, and slot reuse generation
/// (`Rpc.Tenure`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct CallTenure {
    /// Correlated method resource identifier.
    pub method: u32,
    /// Request correlation identifier.
    pub request_id: u64,
    /// Slot reuse generation.
    pub generation: u64,
}

/// Live client-side pending call state checked during [`NativeWire::screen`] on a
/// [`NativeProfile::Response`] route (`Rpc.Client` / `Rpc.correlate`).
#[must_use]
// Over 64 bytes (`ReplyExpectation` carries a 128-bit incarnation), so it is not `Copy`.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq, Hash))]
pub struct PendingCall {
    /// Active tenure of the open call.
    pub tenure: CallTenure,
    /// Method resource identifier bound to the response route (`Client.plan.key.resource`).
    pub route_method: u32,
    /// Whether the call is open, currently claimed, or closed.
    pub state: CallState,
    /// Matched call wall-clock deadline `D` (`Rpc.Client.deadline`).
    pub deadline: u64,
    /// Expected Profile 1 reply echo fields (`E2E.Call`) checked after CRC verification.
    pub reply: ReplyExpectation,
}

impl PendingCall {
    /// True iff `observed` matches this open, unclaimed call tenure on the route's method
    /// (`Rpc.correlate`).
    #[must_use]
    pub const fn correlates(&self, observed: CallTenure) -> bool {
        matches!(self.state, CallState::Open)
            && observed.method == self.tenure.method
            && observed.request_id == self.tenure.request_id
            && observed.generation == self.tenure.generation
            && self.route_method == self.tenure.method
    }
}

/// Response-specific call correlation and age-check inputs for [`ScreenCheck`]
/// (`Rpc.correlate` / `Rpc.Clocks`).
#[must_use]
// Over 64 bytes, so it is not `Copy`.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq, Hash))]
pub struct ResponseScreen {
    /// Active client call state, wall-clock deadline, and expected Profile 1 reply echo.
    pub call: PendingCall,
    /// Observed call tenure from the arriving transport metadata.
    pub observed: CallTenure,
    /// Validated response creation timestamp, when checked (`Rpc.Clocks.created`).
    pub response_created: Option<u64>,
    /// Matched request TTL for response-age validation (`Rpc.Clocks.ttl`).
    pub response_ttl: Option<u64>,
}

/// Common pre-admission screen inputs for one arrival (`Native.assessWithAge` / `Rpc.screen`).
///
/// There is no `Default`: callers supply the observed wait, expected sender [`DataId`] (for
/// protected routes), and response call/age data (for [`NativeProfile::Response`]) explicitly.
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct ScreenCheck {
    /// Observed acceptance wait (`Native.Wait`).
    pub wait: WaitPolicy,
    /// Expected numerical [`DataId`] derived from the admitted transport source. Checked against
    /// [`NativeWire::declared_senders`] on protected routes (`E2E.member`); ignored on `Plain`.
    pub sender: Option<DataId>,
    /// Response call tenure, deadline, age inputs, and expected Profile 1 echo. Required on
    /// `Response`; ignored on `Plain`, `Topic`, and `Request`.
    pub response: Option<ResponseScreen>,
}

impl ScreenCheck {
    /// Construct a [`ScreenCheck`] for an unprotected [`NativeProfile::Plain`] arrival.
    #[must_use = "pass the screen check to NativeWire::screen"]
    pub const fn plain(wait: WaitPolicy) -> ScreenCheck {
        ScreenCheck {
            wait,
            sender: None,
            response: None,
        }
    }

    /// Construct a [`ScreenCheck`] for a protected [`NativeProfile::Topic`] or
    /// [`NativeProfile::Request`] arrival.
    #[must_use = "pass the screen check to NativeWire::screen"]
    pub const fn ingress(wait: WaitPolicy, sender: DataId) -> ScreenCheck {
        ScreenCheck {
            wait,
            sender: Some(sender),
            response: None,
        }
    }

    /// Construct a [`ScreenCheck`] for a protected [`NativeProfile::Response`] arrival.
    #[must_use = "pass the screen check to NativeWire::screen"]
    pub const fn response(
        wait: WaitPolicy,
        sender: DataId,
        response: ResponseScreen,
    ) -> ScreenCheck {
        ScreenCheck {
            wait,
            sender: Some(sender),
            response: Some(response),
        }
    }
}

/// An arrival that passed [`NativeWire::screen`] (`Native.Screened`).
///
/// On a protected route, this token witnesses that call correlation (for responses), sender
/// membership against [`NativeWire::declared_senders`], applicable clocks and the single common
/// protection screen (`frame.presence() == Present && frame.encoding_id() == wire.encoding_id()`)
/// all passed. It is single-use and neither `Copy` nor `Clone`:
///
/// ```compile_fail,E0382
/// fn twice(screened: up_wire_native::ScreenedArrival<'_, '_>) {
///     let first = screened.precopy();
///     let second = screened.precopy();
///     drop((first, second));
/// }
/// ```
#[must_use = "a screened arrival still needs native admission"]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct ScreenedArrival<'a, 'f> {
    pub(crate) wire: &'a NativeWire,
    pub(crate) frame: &'f ArrivalFrame,
    pub(crate) expected_sender: Option<DataId>,
    pub(crate) reply: Option<ReplyExpectation>,
}

impl<'a, 'f> ScreenedArrival<'a, 'f> {
    /// Ordered pre-copy native admission carrying the common-screen proof (`Native.inspectArrival`
    /// -> `Native.precopy`). Does not repeat the protected encoding identifier comparison.
    ///
    /// # Errors
    ///
    /// Returns the first failing [`NativeWireError`] from native pre-copy admission.
    pub fn precopy(self) -> Result<PendingArrival<'a, 'f>, NativeWireError> {
        self.wire
            .precopy_inner(self.frame, true, self.expected_sender, self.reply)
    }

    /// Ordered screened pre-E2E native admission: [`ScreenedArrival::precopy`], then
    /// [`PendingArrival::postcopy`] on `payload`.
    ///
    /// # Errors
    ///
    /// Returns the first `precopy` or `postcopy` [`NativeWireError`].
    pub fn preflight<'i>(
        self,
        payload: &'i [u8],
    ) -> Result<AdmittedArrival<'a, 'i>, NativeWireError> {
        match self.precopy() {
            Ok(pending) => match pending.postcopy(payload) {
                Ok(admitted) => Ok(admitted),
                Err((_, why)) => Err(why),
            },
            Err(why) => Err(why),
        }
    }
}

/// Checks that `image` resides at the expected judged storage base address and lies completely
/// within `[expected_base, expected_base + expected_capacity]`.
///
/// # Formal Verification Boundary (`UNPROVED_IN_AENEAS`)
///
/// Under `#[cfg(charon)]`, raw pointer address inspection (`<[u8]>::as_ptr().addr()`) is outside
/// Aeneas's pure functional memory model (`UNPROVED_IN_AENEAS`); the Lean model proves the
/// non-zero base, non-wrapping enclosing range, and `image.len() <= expected_capacity` checks,
/// while runtime builds additionally enforce exact address equality against `expected_base` and
/// containment in `[expected_base, expected_base + expected_capacity]`.
fn image_matches_judged_storage(expected_base: u64, expected_capacity: u64, image: &[u8]) -> bool {
    let len = usize_to_u64(image.len());
    let expected_end = match expected_base.checked_add(expected_capacity) {
        Some(stop) => stop,
        None => return false,
    };
    if expected_base == 0 || len > expected_capacity {
        return false;
    }
    #[cfg(not(charon))]
    {
        let actual_base = usize_to_u64(image.as_ptr().addr());
        let actual_end = match actual_base.checked_add(len) {
            Some(stop) => stop,
            None => return false,
        };
        actual_base == expected_base && actual_end <= expected_end
    }
    #[cfg(charon)]
    {
        let _ = expected_end;
        true
    }
}

/// An arrival whose metadata passed [`NativeWire::precopy`] or [`ScreenedArrival::precopy`] and
/// whose payload is still unread.
///
/// It borrows the route and the frame that were checked, so neither can be exchanged before
/// [`PendingArrival::postcopy`]. An admission error returns the pending value for correction.
/// Success consumes it, even when lease issuance fails.
///
/// It is neither `Copy` nor `Clone`:
///
/// ```compile_fail,E0382
/// fn twice(pending: up_wire_native::PendingArrival<'_, '_>) {
///     let first = pending;
///     let second = pending;
///     drop((first, second));
/// }
/// ```
#[must_use = "an admitted descriptor still needs its payload image"]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct PendingArrival<'a, 'f> {
    pub(crate) wire: &'a NativeWire,
    pub(crate) frame: &'f ArrivalFrame,
    pub(crate) extent: AdmittedExtent,
    pub(crate) screened: bool,
    pub(crate) expected_sender: Option<DataId>,
    pub(crate) reply: Option<ReplyExpectation>,
}

impl<'a, 'f> PendingArrival<'a, 'f> {
    /// Classification of the outer extent `P`. It fixes whether a copy route stages the header
    /// or copies the payload.
    #[must_use = "the admitted extent is the only result"]
    pub const fn extent(&self) -> AdmittedExtent {
        self.extent
    }

    /// True iff this arrival passed [`NativeWire::screen`] before native admission.
    #[must_use]
    pub const fn is_screened(&self) -> bool {
        self.screened
    }

    /// Complete this descriptor exactly once. Only the error path returns it.
    ///
    /// ```compile_fail,E0382
    /// use up_wire_native::*;
    /// fn again(p: PendingArrival<'_, '_>, image: &[u8]) {
    ///     if let Ok(a) = p.postcopy(image) {
    ///         let _ = NativeLease::issue_plain(a);
    ///         let _ = p.postcopy(image);
    ///     }
    /// }
    /// ```
    ///
    /// ```compile_fail,E0382
    /// use up_wire_native::*;
    /// fn corrected(p: PendingArrival<'_, '_>, short: &[u8], full: &[u8]) {
    ///     if let Err((retry, NativeWireError::Length)) = p.postcopy(short) {
    ///         if let Ok(_a) = retry.postcopy(full) {
    ///             let _ = retry.postcopy(full);
    ///         }
    ///     }
    /// }
    /// ```
    ///
    /// Post-copy admission on the judged image: enforces exact length `P`, ties `image`'s runtime
    /// address to the judged storage interval (`frame.base()` on direct routes,
    /// `copy.destination` on copy routes), selects the branch, and checks
    /// [`NativeWire::value_identity`] once for an equal-extent Value (`Native.postcopy`).
    ///
    /// # Errors
    ///
    /// * [`NativeWireError::Length`] if `image` is not exactly [`ArrivalFrame::payload_len`] octets
    ///   (or shorter than 48 octets on response header/equal-extent branches).
    /// * [`NativeWireError::Storage`] if `image`'s address does not match the judged storage base
    ///   or exceeds its enclosing capacity, or if equal-extent Value alignment fails.
    /// * [`NativeWireError::Writer`] if equal-extent Value writer evidence fails.
    pub fn postcopy<'i>(
        self,
        image: &'i [u8],
    ) -> Result<AdmittedArrival<'a, 'i>, (Self, NativeWireError)> {
        if usize_to_u64(image.len()) != self.frame.payload_len {
            return Err((self, NativeWireError::Length));
        }
        let (expected_base, expected_capacity) = self.wire.access().judged_storage(self.frame);
        if !image_matches_judged_storage(expected_base, expected_capacity, image) {
            return Err((self, NativeWireError::Storage));
        }
        let extent = self.extent;
        let branch = match extent.branch(image) {
            Ok(branch) => branch,
            Err(why) => return Err((self, why)),
        };
        if matches!(extent, AdmittedExtent::EqualExtent) && matches!(branch, AccessBranch::Value) {
            if let Err(why) = self.wire.value_identity(self.frame) {
                return Err((self, why));
            }
        }
        Ok(AdmittedArrival {
            wire: self.wire,
            image,
            branch,
            lease_key: StorageKey::for_frame(self.frame, &self.wire.access()),
            screened: self.screened,
            expected_sender: self.expected_sender,
            reply: self.reply,
        })
    }
}

/// A payload image that passed native admission, bound to its route, storage, layout, profile
/// and branch.
///
/// Only [`PendingArrival::postcopy`], [`NativeWire::preflight`] and [`ScreenedArrival::preflight`]
/// build one. On protected routes (`Topic`, `Request`, `Response`), **no payload or value slice is
/// exposed prior to Profile 1 verification**: [`Self::plain_image`] returns `None`, and callers
/// must verify CRC-64/XZ and identity through
/// [`NativeLease::issue_protected`](crate::NativeLease::issue_protected) to obtain verified span
/// slices on a [`ProtectedLease`](crate::ProtectedLease).
///
/// Implements neither `Copy`, `Clone`, `PartialEq`, `Eq`, nor `Hash` (comparing unverified raw
/// octets would inspect unverified payload and padding bytes). `Debug` prints the image length
/// only, because a payload may carry a credential.
///
/// ```compile_fail,E0382
/// use up_wire_native::*;
/// fn twice(arrival: AdmittedArrival<'_, '_>) {
///     let first = NativeLease::issue_plain(arrival);
///     let second = NativeLease::issue_plain(arrival);
///     drop((first, second));
/// }
/// ```
#[must_use = "admission alone does not authorize protected access"]
pub struct AdmittedArrival<'a, 'i> {
    pub(crate) wire: &'a NativeWire,
    pub(crate) image: &'i [u8],
    pub(crate) branch: AccessBranch,
    pub(crate) lease_key: StorageKey,
    pub(crate) screened: bool,
    pub(crate) expected_sender: Option<DataId>,
    pub(crate) reply: Option<ReplyExpectation>,
}

impl<'a, 'i> AdmittedArrival<'a, 'i> {
    /// Borrow the admitted image on an unprotected [`NativeProfile::Plain`] route.
    ///
    /// Always returns `None` on protected routes (`Topic`, `Request`, `Response`) to enforce the
    /// no-value-view-before-CRC rule; consume this arrival with
    /// [`crate::NativeLease::issue_protected`] to verify Profile 1 CRC-64/XZ and identity and
    /// read verified field spans from the resulting [`crate::ProtectedLease`].
    #[must_use]
    pub const fn plain_image(&self) -> Option<&'i [u8]> {
        match self.wire.profile() {
            NativeProfile::Plain => Some(self.image),
            NativeProfile::Topic | NativeProfile::Request | NativeProfile::Response => None,
        }
    }

    /// Length in octets of the admitted image (metadata only; exposes no payload octets).
    #[must_use]
    pub const fn image_len(&self) -> usize {
        self.image.len()
    }

    /// Access branch selected for the image.
    #[must_use = "the selected branch decides whether a Value may be read"]
    pub const fn branch(&self) -> AccessBranch {
        self.branch
    }

    /// Storage identity of the arrival.
    #[must_use = "the lease key is the only result"]
    pub const fn key(&self) -> StorageKey {
        self.lease_key
    }

    /// Agreed layout of the value inside the image.
    #[must_use = "the agreed layout is the only result"]
    pub const fn layout(&self) -> NativeLayout {
        self.wire.layout()
    }

    /// Fixed wire header length `H` at the front of the image.
    #[must_use]
    pub const fn header_len(&self) -> u32 {
        self.wire.profile().header_len()
    }

    /// Route header family that admitted the image.
    #[must_use = "the route profile is the only result"]
    pub const fn profile(&self) -> NativeProfile {
        self.wire.profile()
    }

    /// True iff this arrival passed [`NativeWire::screen`] before native admission.
    #[must_use]
    pub const fn is_screened(&self) -> bool {
        self.screened
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for AdmittedArrival<'_, '_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AdmittedArrival")
            .field("image_len", &self.image.len())
            .field("branch", &self.branch)
            .field("lease_key", &self.lease_key)
            .field("agreed_layout", &self.wire.layout())
            .field("route_profile", &self.wire.profile())
            .field("screened", &self.screened)
            .finish()
    }
}
