// SPDX-License-Identifier: Apache-2.0
//! Native wire profile rules: header families, extent admission and branch selection.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`supportedHeader`, `header`, `Branch`,
//! `selectResponse`, `select`, `AdmittedExtent`, `admittedExtent`, `AdmittedExtent.branch`,
//! `Shape.value`) and `UPProtocol.Spec.Wires.Native` lease rules (`writeBranch`, `writeExtent`,
//! `eventOK`). Header fields are decoded with `UPProtocol.Spec.Wires.E2E.field`.

use crate::layout::{u32_to_u64, usize_to_u64, NativeLayout, NativeWireError};
use crate::lease::{WaitPolicy, WaitProgress, WaitSignal};

/// Header length `H` of an unprotected native route.
pub(crate) const PLAIN_HEADER_LEN: u32 = 0;

/// Header length `H` of a protected topic or notification route.
pub(crate) const TOPIC_HEADER_LEN: u32 = 32;

/// Header length `H` of a protected RPC request or response route.
pub(crate) const METHOD_HEADER_LEN: u32 = 48;

/// Route profile fixing the wire header family at setup (`Native.header`).
///
/// The header length is a property of the route, never inferred from payload bytes.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum NativeProfile {
    /// Unprotected native payload (`Mode.plain`, `H = 0`).
    Plain,
    /// Protected topic or notification ingress (`H = 32`).
    Topic,
    /// Protected RPC request ingress (`H = 48`).
    Request,
    /// Protected RPC response with an observed call tie (`Mode.reply`, `H = 48`).
    Response,
}

/// Access branch selected by geometry before the final verdict (`Native.Branch`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum AccessBranch {
    /// The inner Value storage and writer are checked.
    Value,
    /// No inner access: a bodyless response header.
    HeaderOnly,
}

/// Single classification of the outer extent `P` against the admitted set
/// (`Native.AdmittedExtent`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum AdmittedExtent {
    /// `P = E`: a definite Value.
    Value,
    /// `P = H` on a response route with `E != H`: a provisional header-only response.
    HeaderOnly,
    /// `P = E = H = 48` on a response route: the private header pair decides the branch.
    EqualExtent,
}

/// Wire shape classification (`Native.Shape`). A shape carries no verification evidence
/// and cannot authorize a lease.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum VerifiedShape {
    /// Unprotected native payload.
    PlainValue,
    /// Protected topic or notification.
    TopicValue,
    /// Protected RPC request.
    RequestValue,
    /// Ordinary successful response.
    ResponseValue,
    /// Ordinary error without a value.
    Failed,
    /// Final wire refusal.
    FinalControl,
    /// Advisory wire refusal.
    AdvisoryControl,
}

impl VerifiedShape {
    /// True iff this shape describes a Value
    /// (`Native.Shape.value`).
    #[must_use]
    pub const fn exposes_value(self) -> bool {
        matches!(
            self,
            VerifiedShape::PlainValue
                | VerifiedShape::TopicValue
                | VerifiedShape::RequestValue
                | VerifiedShape::ResponseValue
        )
    }
}

/// Decode a big-endian header field of `width` octets at `offset` (`E2E.field`).
///
/// Returns `None` if `offset + width` exceeds `frame.len()` instead of zero-filling past EOF.
pub(crate) fn read_field(frame: &[u8], offset: usize, width: usize) -> Option<u128> {
    let tail = match frame.get(offset..) {
        Some(slice) => slice,
        None => return None,
    };
    let mut acc: u128 = 0;
    let mut idx: usize = 0;
    while idx < width {
        match tail.get(idx) {
            Some(&octet) => {
                acc = acc.wrapping_mul(256).wrapping_add(u128::from(octet));
                idx = idx.saturating_add(1);
            }
            None => return None,
        }
    }
    Some(acc)
}

/// Result octet and status pair both zero on a complete (>= 48-octet) response header: the
/// equal-extent response carries a Value. Returns `None` for truncated frames (`< 48` octets).
fn header_pair_clear(frame: &[u8]) -> Option<bool> {
    if usize_to_u64(frame.len()) < u32_to_u64(METHOD_HEADER_LEN) {
        return None;
    }
    let result = match read_field(frame, 29, 1) {
        Some(value) => value,
        None => return None,
    };
    let status = match read_field(frame, 30, 2) {
        Some(value) => value,
        None => return None,
    };
    Some(result == 0 && status == 0)
}

/// Legal `(result, status, refusal)` response rows (`E2E.responseTuple`).
const fn response_tuple(result: u128, status: u128, refusal: u128) -> bool {
    match result {
        0 => status == 0 && refusal == 0,
        1 => 1 <= status && status <= 16 && refusal == 0,
        2 | 3 => status == 10 && 1 <= refusal && refusal <= 7,
        _ => false,
    }
}

/// Response method fields including all seven reserved octets (`E2E.methodOK .response`).
/// Returns `false` if `frame` is shorter than a complete 48-octet method header.
pub(crate) fn response_method_ok(frame: &[u8]) -> bool {
    if usize_to_u64(frame.len()) < u32_to_u64(METHOD_HEADER_LEN) {
        return false;
    }
    let kind = match read_field(frame, 28, 1) {
        Some(value) => value,
        None => return false,
    };
    let reserved = match read_field(frame, 33, 7) {
        Some(value) => value,
        None => return false,
    };
    let result = match read_field(frame, 29, 1) {
        Some(value) => value,
        None => return false,
    };
    let status = match read_field(frame, 30, 2) {
        Some(value) => value,
        None => return false,
    };
    let refusal = match read_field(frame, 32, 1) {
        Some(value) => value,
        None => return false,
    };
    kind == 3 && reserved == 0 && response_tuple(result, status, refusal)
}

impl NativeProfile {
    /// Fixed wire header length `H` of the route (`Native.header`).
    #[must_use]
    pub const fn header_len(self) -> u32 {
        match self {
            NativeProfile::Plain => PLAIN_HEADER_LEN,
            NativeProfile::Topic => TOPIC_HEADER_LEN,
            NativeProfile::Request | NativeProfile::Response => METHOD_HEADER_LEN,
        }
    }

    /// True iff `len` is the plain, protected topic or protected method header length
    /// (`Native.supportedHeader`).
    #[must_use]
    pub const fn is_supported_header(len: u64) -> bool {
        len == 0 || len == 32 || len == 48
    }

    /// Compare the outer extent `outer_len` once against the admitted set of the route
    /// (`Native.admittedExtent`). `None` means the extent is not admitted.
    #[must_use]
    pub const fn admitted_extent(
        self,
        agreed: &NativeLayout,
        outer_len: u64,
    ) -> Option<AdmittedExtent> {
        let extent = agreed.extent(self.header_len()).outer_len();
        match self {
            NativeProfile::Response => {
                if outer_len == extent {
                    if extent == 48 {
                        Some(AdmittedExtent::EqualExtent)
                    } else {
                        Some(AdmittedExtent::Value)
                    }
                } else if outer_len == 48 {
                    Some(AdmittedExtent::HeaderOnly)
                } else {
                    None
                }
            }
            _ => {
                if outer_len == extent {
                    Some(AdmittedExtent::Value)
                } else {
                    None
                }
            }
        }
    }

    /// Select the response branch from the extent `E` and the frame, consulting result and
    /// status only when `P = E = H` (`Native.selectResponse`).
    #[must_use]
    pub fn select_response(extent: u64, frame: &[u8]) -> Option<AccessBranch> {
        let len = usize_to_u64(frame.len());
        if len == 48 {
            if extent == 48 && matches!(header_pair_clear(frame), Some(true)) {
                Some(AccessBranch::Value)
            } else {
                Some(AccessBranch::HeaderOnly)
            }
        } else if len == extent {
            Some(AccessBranch::Value)
        } else {
            None
        }
    }

    /// Reject a non-admitted extent before touching the selector fields (`Native.select`).
    #[must_use]
    pub fn select(self, agreed: &NativeLayout, frame: &[u8]) -> Option<AccessBranch> {
        let extent = agreed.extent(self.header_len()).outer_len();
        match self {
            NativeProfile::Response => NativeProfile::select_response(extent, frame),
            _ => {
                if usize_to_u64(frame.len()) == extent {
                    Some(AccessBranch::Value)
                } else {
                    None
                }
            }
        }
    }

    /// Branch written by a producer: only a response row with a nonzero result selects the
    /// header-only branch (`Native.writeBranch`).
    ///
    /// # Errors
    ///
    /// Returns [`NativeWireError::Length`] if `frame` is shorter than the route's fixed wire
    /// header (`0` for Plain, `32` for Topic, `48` for Request/Response).
    #[must_use = "the written branch fixes the initialized extent"]
    pub fn write_branch(self, frame: &[u8]) -> Result<AccessBranch, NativeWireError> {
        let header_len = self.header_len();
        if usize_to_u64(frame.len()) < u32_to_u64(header_len) {
            return Err(NativeWireError::Length);
        }
        if header_len == METHOD_HEADER_LEN {
            let kind = match read_field(frame, 28, 1) {
                Some(value) => value,
                None => return Err(NativeWireError::Length),
            };
            let result = match read_field(frame, 29, 1) {
                Some(value) => value,
                None => return Err(NativeWireError::Length),
            };
            if kind == 3 && result != 0 {
                return Ok(AccessBranch::HeaderOnly);
            }
        }
        Ok(AccessBranch::Value)
    }

    /// Size initialized and handed off in a grant for `branch` (`Native.writeExtent`).
    #[must_use]
    pub const fn write_extent(self, agreed: &NativeLayout, branch: AccessBranch) -> u64 {
        match branch {
            AccessBranch::Value => agreed.extent(self.header_len()).outer_len(),
            AccessBranch::HeaderOnly => u32_to_u64(self.header_len()),
        }
    }

    /// Whether the observed wait certifies the acceptance event for this route
    /// (`Native.eventOK`). For a response this matches pinned `eventOK` by checking the operation
    /// bound and presence of a TTL bound; callers still check [`WaitPolicy::wall_reading`] and the
    /// separate call time verdict to reject a missing or expired wall clock.
    #[must_use]
    pub const fn event_ok(self, wait: &WaitPolicy) -> bool {
        match self {
            NativeProfile::Response => match wait {
                WaitPolicy::Bounded {
                    operation,
                    ttl: Some(_),
                } => operation.is_timely(),
                _ => false,
            },
            _ => matches!(wait.advance(WaitSignal::Accepted), WaitProgress::Success),
        }
    }
}

impl AdmittedExtent {
    /// Consume the carried classification: only the equal-extent response reads the private
    /// header pair (`Native.AdmittedExtent.branch`).
    ///
    /// # Errors
    ///
    /// Returns [`NativeWireError::Length`] when `self` is [`AdmittedExtent::HeaderOnly`] or
    /// [`AdmittedExtent::EqualExtent`] and `image` is shorter than a 48-octet response header.
    #[must_use = "the selected branch decides whether the Value is checked"]
    pub fn branch(self, image: &[u8]) -> Result<AccessBranch, NativeWireError> {
        match self {
            AdmittedExtent::Value => Ok(AccessBranch::Value),
            AdmittedExtent::HeaderOnly => {
                if usize_to_u64(image.len()) < u32_to_u64(METHOD_HEADER_LEN) {
                    Err(NativeWireError::Length)
                } else {
                    Ok(AccessBranch::HeaderOnly)
                }
            }
            AdmittedExtent::EqualExtent => match header_pair_clear(image) {
                Some(true) => Ok(AccessBranch::Value),
                Some(false) => Ok(AccessBranch::HeaderOnly),
                None => Err(NativeWireError::Length),
            },
        }
    }
}
