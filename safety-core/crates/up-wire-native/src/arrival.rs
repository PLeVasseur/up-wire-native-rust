// SPDX-License-Identifier: Apache-2.0
//! Common pre-admission screening and native arrival evidence bound to its descriptor.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Screened`, `screened`, `timedReply`,
//! `assessWithAge`, `postcopy`) and `UPProtocol.Spec.Wires.Rpc` (`screen`, `correlate`,
//! `timeVerdict`). The specification judges the bytes that the frame itself carries. Here the
//! image arrives separately, so [`PendingArrival::postcopy`] first requires its length to be
//! exactly the admitted `P`.

use crate::layout::{usize_to_u64, NativeLayout, NativeWire, NativeWireError};
use crate::lease::{StorageKey, WaitPolicy};
use crate::profile::{AccessBranch, AdmittedExtent, NativeProfile};
use crate::view::ArrivalFrame;

/// Whether the raw source passed exact pre-substitution sender membership (`E2E.member`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum SenderMembership {
    /// Raw source is admitted by the route's declared sender relation.
    Declared,
    /// Raw source is absent from the required declared sender relation.
    Undeclared,
}

/// Whether a response arrival correlated with a live pending call tenure (`Rpc.correlate`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum CallTieCheck {
    /// Observed tenure matches the open, unclaimed call on this response route.
    Matched,
    /// Tenure mismatch, closed call, wrong route, or claimed call.
    Unmatched,
}

/// Common pre-admission screen inputs for one arrival (`Native.assessWithAge` / `Rpc.screen`).
///
/// There is no `Default`: callers supply the wait, sender membership and (for responses) call
/// tenure, call wall-clock deadline and optional response-age inputs explicitly.
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct ScreenCheck {
    /// Observed acceptance wait (`Native.Wait`).
    pub wait: WaitPolicy,
    /// Raw sender membership verdict (`E2E.member`). Not consulted on `Plain`.
    pub sender: SenderMembership,
    /// Call tenure correlation (`Rpc.correlate`). Consulted on `Response` only.
    pub call_tie: CallTieCheck,
    /// Matched call wall-clock deadline `D` (`Rpc.Client.deadline`). Consulted on `Response` only.
    pub call_deadline: u64,
    /// Validated response creation timestamp, when checked (`Rpc.Clocks.created`). Consulted on
    /// `Response` only.
    pub response_created: Option<u64>,
    /// Matched request TTL for response-age validation (`Rpc.Clocks.ttl`). Consulted on
    /// `Response` only.
    pub response_ttl: Option<u64>,
}

/// An arrival that passed [`NativeWire::screen`] (`Native.Screened`).
///
/// On a protected route, this token witnesses that call correlation (for responses), raw sender
/// membership, applicable clocks and the single common protection screen
/// (`frame.presence == Present && frame.encoding_id == wire.encoding_id()`) all passed. It is
/// single-use and neither `Copy` nor `Clone`:
///
/// ```compile_fail,E0382
/// fn twice(screened: up_wire_native::ScreenedArrival<'_>) {
///     let first = screened.precopy();
///     let second = screened.precopy();
///     drop((first, second));
/// }
/// ```
#[must_use = "a screened arrival still needs native admission"]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct ScreenedArrival<'a> {
    pub(crate) wire: &'a NativeWire,
    pub(crate) frame: &'a ArrivalFrame,
}

impl<'a> ScreenedArrival<'a> {
    /// Ordered pre-copy native admission carrying the common-screen proof (`Native.inspectArrival`
    /// -> `Native.precopy`). Does not repeat the protected encoding identifier comparison.
    ///
    /// # Errors
    ///
    /// Returns the first failing [`NativeWireError`] from native pre-copy admission.
    pub fn precopy(self) -> Result<PendingArrival<'a>, NativeWireError> {
        self.wire.precopy_inner(self.frame, true)
    }

    /// Ordered screened pre-E2E native admission: [`ScreenedArrival::precopy`], then
    /// [`PendingArrival::postcopy`] on `payload`.
    ///
    /// # Errors
    ///
    /// Returns the first `precopy` or `postcopy` [`NativeWireError`].
    pub fn preflight<'i>(self, payload: &'i [u8]) -> Result<AdmittedArrival<'i>, NativeWireError> {
        match self.precopy() {
            Ok(pending) => match pending.postcopy(payload) {
                Ok(x) => Ok(x),
                Err((_, why)) => Err(why),
            },
            Err(why) => Err(why),
        }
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
/// fn twice(pending: up_wire_native::PendingArrival<'_>) {
///     let first = pending;
///     let second = pending;
///     drop((first, second));
/// }
/// ```
#[must_use = "an admitted descriptor still needs its payload image"]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct PendingArrival<'a> {
    pub(crate) wire: &'a NativeWire,
    pub(crate) frame: &'a ArrivalFrame,
    pub(crate) extent: AdmittedExtent,
    pub(crate) screened: bool,
}

impl PendingArrival<'_> {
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
    /// fn again(p: PendingArrival<'_>, image: &[u8]) {
    ///     if let Ok(a) = p.postcopy(image) {
    ///         let _ = NativeLease::issue_plain(a);
    ///         let _ = p.postcopy(image);
    ///     }
    /// }
    /// ```
    ///
    /// ```compile_fail,E0382
    /// use up_wire_native::*;
    /// fn corrected(p: PendingArrival<'_>, short: &[u8], full: &[u8]) {
    ///     if let Err((retry, NativeWireError::Length)) = p.postcopy(short) {
    ///         if let Ok(_a) = retry.postcopy(full) {
    ///             let _ = retry.postcopy(full);
    ///         }
    ///     }
    /// }
    /// ```
    ///
    /// Post-copy admission on the judged image: the carried classification selects the branch and
    /// an equal-extent Value passes the identity rule once (`Native.postcopy`).
    ///
    /// # Errors
    ///
    /// [`NativeWireError::Length`] if `image` is not exactly [`ArrivalFrame::payload_len`] octets,
    /// then a [`NativeWire::value_identity`] error for an equal-extent Value.
    pub fn postcopy<'i>(
        self,
        image: &'i [u8],
    ) -> Result<AdmittedArrival<'i>, (Self, NativeWireError)> {
        if usize_to_u64(image.len()) != self.frame.payload_len {
            return Err((self, NativeWireError::Length));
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
            image,
            branch,
            lease_key: StorageKey::for_frame(self.frame, &self.wire.access()),
            agreed_layout: self.wire.layout(),
            route_profile: self.wire.profile(),
            screened: self.screened,
        })
    }
}

/// A payload image that passed native admission, bound to its storage, layout, profile and branch.
///
/// Only [`PendingArrival::postcopy`], [`NativeWire::preflight`] and [`ScreenedArrival::preflight`]
/// build one. Only a Plain arrival produced through [`NativeWire::screen`] can authorize
/// [`NativeLease::issue_plain`](crate::NativeLease::issue_plain). It is admission evidence and not custody:
/// admitting the same frame again yields equal evidence, so the deployment's own ledger decides
/// who holds the one physical loan. `Debug` prints the image length only, because a payload may
/// carry a credential.
///
/// It is neither `Copy` nor `Clone`. [`crate::NativeLease::issue_plain`] consumes it even on refusal.
///
/// ```compile_fail,E0382
/// use up_wire_native::*;
/// fn twice(arrival: AdmittedArrival<'_>) {
///     let first = NativeLease::issue_plain(arrival);
///     let second = NativeLease::issue_plain(arrival);
///     drop((first, second));
/// }
/// ```
#[must_use = "admission alone does not authorize protected access"]
#[cfg_attr(not(charon), derive(PartialEq, Eq))]
pub struct AdmittedArrival<'i> {
    image: &'i [u8],
    branch: AccessBranch,
    pub(crate) lease_key: StorageKey,
    pub(crate) agreed_layout: NativeLayout,
    pub(crate) route_profile: NativeProfile,
    pub(crate) screened: bool,
}

impl<'i> AdmittedArrival<'i> {
    /// The whole admitted image: header, alignment gap and value. On a protected route these
    /// octets are unverified until the wire profile has accepted them.
    #[must_use]
    pub const fn image(&self) -> &'i [u8] {
        self.image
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
        self.agreed_layout
    }

    /// Fixed wire header length `H` at the front of the image.
    #[must_use]
    pub const fn header_len(&self) -> u32 {
        self.route_profile.header_len()
    }

    /// Route header family that admitted the image.
    #[must_use = "the route profile is the only result"]
    pub const fn profile(&self) -> NativeProfile {
        self.route_profile
    }

    /// True iff this arrival passed [`NativeWire::screen`] before native admission.
    #[must_use]
    pub const fn is_screened(&self) -> bool {
        self.screened
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for AdmittedArrival<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AdmittedArrival")
            .field("image_len", &self.image.len())
            .field("branch", &self.branch)
            .field("lease_key", &self.lease_key)
            .field("agreed_layout", &self.agreed_layout)
            .field("route_profile", &self.route_profile)
            .field("screened", &self.screened)
            .finish()
    }
}
