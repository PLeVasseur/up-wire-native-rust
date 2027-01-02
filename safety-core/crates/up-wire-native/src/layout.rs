// SPDX-License-Identifier: Apache-2.0
//! Agreed layout descriptors, alignment, extent, released spans and the checked native wire.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Native` (`Atom`, `width`, `Span`, `offset`, `extent`,
//! `ordered`, `SetupCause`, `setup`, `matchesWriter`, `valueIdentity`, `precopy`, `preflight`).
//! Build-time descriptor agreement and recursive declaration flattening enter as
//! [`LayoutAgreement`] and [`DeclarationCheck`] Assumption of Use (AoU) evidence; released
//! meaningful-byte [`FieldSpan`]s and declared sender [`DataId`]s are route configuration data
//! checked at setup and pre-shifted into Profile 1 [`CoveredSpan`] coordinates.

use crate::arrival::{AdmittedArrival, PendingArrival, ScreenCheck, ScreenedArrival};
use crate::copy_plan::CopyService;
use crate::lease::BorrowError;
use crate::profile::{AdmittedExtent, NativeProfile};
use crate::view::{AccessPath, ArrivalFrame, PayloadPresence, WriterEvidence};
use up_wire_e2e::{CoveredSpan, DataId};

/// Maximum number of maximally merged released [`FieldSpan`]s stored on one [`NativeWire`].
pub const MAX_RELEASED_SPANS: usize = 32;

/// Maximum number of declared sender [`DataId`]s stored on one [`NativeWire`].
pub const MAX_DECLARED_SENDERS: usize = 16;

/// Largest outer extent `E` that a deployment admits on a protected native route.
///
/// The deployment profile chooses the ceiling and records it in [`WireSetup::ceiling`].
/// [`ExtentCeiling::V1`] is the `e2e-native-v1` value; any other ceiling needs its own profile
/// record. Every ceiling fits the 32-bit native `Length` field. Plain routes have no ceiling.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct ExtentCeiling {
    max_octets: u32,
}

impl ExtentCeiling {
    /// The `e2e-native-v1` ceiling: 8192 octets.
    pub const V1: ExtentCeiling = ExtentCeiling { max_octets: 8192 };

    /// A deployment ceiling of `max_octets`. An extent equal to the ceiling is admitted.
    #[must_use = "the ceiling is the only result"]
    pub const fn new(max_octets: u32) -> ExtentCeiling {
        ExtentCeiling { max_octets }
    }

    /// Checks a ceiling that was configured in a wider integer.
    ///
    /// # Errors
    ///
    /// [`NativeWireError::Extent`] if `max_octets` does not fit the 32-bit native `Length` field.
    pub const fn try_from_u64(max_octets: u64) -> Result<ExtentCeiling, NativeWireError> {
        match u64_to_u32_checked(max_octets) {
            Some(narrow) => Ok(ExtentCeiling { max_octets: narrow }),
            None => Err(NativeWireError::Extent),
        }
    }

    /// The largest admitted outer extent in octets.
    #[must_use]
    pub const fn octets(&self) -> u32 {
        self.max_octets
    }
}

/// Scalar kinds with no forbidden bit patterns (`Native.Atom`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum ScalarKind {
    /// 8-bit unsigned integer.
    U8,
    /// 8-bit signed integer.
    I8,
    /// 16-bit unsigned integer.
    U16,
    /// 16-bit signed integer.
    I16,
    /// 32-bit unsigned integer.
    U32,
    /// 32-bit signed integer.
    I32,
    /// 32-bit IEEE bit pattern.
    F32,
    /// 64-bit unsigned integer.
    U64,
    /// 64-bit signed integer.
    I64,
    /// 64-bit IEEE bit pattern.
    F64,
}

impl ScalarKind {
    /// Required scalar width in octets, independent of supplied layout evidence
    /// (`Native.width`).
    #[must_use]
    pub const fn width(self) -> u32 {
        match self {
            ScalarKind::U8 | ScalarKind::I8 => 1,
            ScalarKind::U16 | ScalarKind::I16 => 2,
            ScalarKind::U32 | ScalarKind::I32 | ScalarKind::F32 => 4,
            ScalarKind::U64 | ScalarKind::I64 | ScalarKind::F64 => 8,
        }
    }
}

/// Half-open meaningful interval relative to the start of a native value (`Native.Span`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct FieldSpan {
    /// First octet relative to the value.
    pub offset: u32,
    /// Number of octets.
    pub size: u32,
}

/// Every refusal of a native setup or arrival, distinguishable by name
/// (`Native.SetupCause` and the native `Native.Refusal` labels).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum NativeWireError {
    /// Unsupported wire header family.
    Header,
    /// Built type, alignment or recursive placement rejected.
    Layout,
    /// Encoding identifier or declared sender list not available for the route.
    Identifier,
    /// A possible protected Value exceeds the deployment [`ExtentCeiling`].
    Extent,
    /// Missing, unordered, empty (for a non-zero value), or over-capacity released span map.
    Spans,
    /// The direct trust or private copy reservation is not eligible.
    Path,
    /// Absent payload on an unprotected route.
    MissingPayload,
    /// Incorrect payload identifier on an unprotected route.
    Encoding,
    /// Storage, address-tie, or access-path check failed.
    Storage,
    /// Outer extent outside the admitted set.
    Length,
    /// Writer evidence does not match the agreed layout and generation.
    Writer,
}

// Cold impls: `not(charon)` keeps `core::fmt` out of the proof model, and `#[inline]` keeps it out
// of the crate's own object code.
#[cfg(not(charon))]
impl core::fmt::Display for NativeWireError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            NativeWireError::Header => "wire header family is not supported",
            NativeWireError::Layout => "built layout does not match the agreement",
            NativeWireError::Identifier => "encoding identifier is not available for this route",
            NativeWireError::Extent => "protected extent exceeds the deployment ceiling",
            NativeWireError::Spans => "released span map is missing or inconsistent",
            NativeWireError::Path => "access path is not eligible",
            NativeWireError::MissingPayload => "unprotected arrival has no payload",
            NativeWireError::Encoding => "payload encoding is not the agreed one",
            NativeWireError::Storage => "arrival storage or access path check failed",
            NativeWireError::Length => "payload length is not an admitted extent",
            NativeWireError::Writer => "writer evidence does not match the agreement",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for NativeWireError {}

/// Agreed native value size and alignment `A` (`Native.Identity.size` / `.alignment`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct NativeLayout {
    size_bytes: u32,
    alignment_bytes: u32,
}

/// Placement of the native value in the outer payload (`Native.offset`, `Native.extent`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct LayoutExtent {
    offset_bytes: u64,
    outer_bytes: u64,
}

/// Widens a `usize` to `u64`. Exact because `lib.rs` permits only 32-bit and 64-bit targets.
#[must_use]
pub(crate) const fn usize_to_u64(value: usize) -> u64 {
    value as u64
}

/// Widens a `u32` to `usize`. Exact because `lib.rs` permits only 32-bit and 64-bit targets.
#[must_use]
pub(crate) const fn u32_to_usize(value: u32) -> usize {
    value as usize
}

/// Lossless widening from `u32` to `u64` usable in `const fn` without raw casts.
#[must_use]
pub(crate) const fn u32_to_u64(value: u32) -> u64 {
    let [b0, b1, b2, b3] = value.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

/// Checked narrowing from `u64` to `u32` without raw truncation casts.
#[must_use]
pub(crate) const fn u64_to_u32_checked(value: u64) -> Option<u32> {
    if value > 0xffff_ffff {
        None
    } else {
        let [b0, b1, b2, b3, ..] = value.to_le_bytes();
        Some(u32::from_le_bytes([b0, b1, b2, b3]))
    }
}

/// True iff `value` is a nonzero power of two (`0 < value && (value & (value - 1)) == 0`).
#[must_use]
pub(crate) const fn is_power_of_two_u32(value: u32) -> bool {
    value != 0 && (value & value.wrapping_sub(1)) == 0
}

/// `Some(value % divisor)`, or `None` when `divisor` is zero, computed without a division
/// instruction or a soft-division runtime helper: restoring shift-subtract long division over
/// the 64 bits of `value`, most significant bit first, in pure `u64` arithmetic with an explicit
/// carry bit when `rest >= 2^63`.
pub(crate) const fn checked_rem(value: u64, divisor: u64) -> Option<u64> {
    if divisor == 0 {
        return None;
    }
    let mut rest: u64 = 0;
    let mut bit: u32 = 64;
    while bit > 0 {
        bit = bit.saturating_sub(1);
        let carry = rest >= 0x8000_0000_0000_0000;
        let digit = (value >> bit) & 1;
        let shifted = rest.wrapping_mul(2).wrapping_add(digit);
        if carry || shifted >= divisor {
            rest = shifted.wrapping_sub(divisor);
        } else {
            rest = shifted;
        }
    }
    Some(rest)
}

/// True iff `value` is divisible by `divisor` with natural-number semantics (`x % 0 = x`).
pub(crate) const fn divisible(value: u64, divisor: u64) -> bool {
    match checked_rem(value, divisor) {
        Some(rest) => rest == 0,
        None => value == 0,
    }
}

impl NativeLayout {
    /// Construct an agreed layout of `size` octets aligned to `alignment` octets.
    ///
    /// # Errors
    ///
    /// Returns [`NativeWireError::Layout`] when `alignment` is not a power of two (including 0),
    /// matching `Identity.structured` in `UPProtocol.Spec.Wires.Native`.
    pub const fn new(size: u32, alignment: u32) -> Result<NativeLayout, NativeWireError> {
        if !is_power_of_two_u32(alignment) {
            Err(NativeWireError::Layout)
        } else {
            Ok(NativeLayout {
                size_bytes: size,
                alignment_bytes: alignment,
            })
        }
    }

    /// ABI size of the native value in octets.
    #[must_use]
    pub const fn size(&self) -> u32 {
        self.size_bytes
    }

    /// Required alignment `A` of the native value.
    #[must_use]
    pub const fn alignment(&self) -> u32 {
        self.alignment_bytes
    }

    /// Offset of the value after a header of `header_len` octets, rounded up to `A`
    /// (`Native.offset`).
    #[must_use]
    pub const fn value_offset(&self, header_len: u32) -> u64 {
        let header = u32_to_u64(header_len);
        let align = u32_to_u64(self.alignment_bytes);
        match checked_rem(header, align) {
            None => 0,
            Some(0) => header,
            Some(rest) => header.saturating_add(align.saturating_sub(rest)),
        }
    }

    /// Value offset and outer extent `E` after a header of `header_len` octets
    /// (`Native.offset`, `Native.extent`).
    #[must_use = "the computed layout extent is the only result"]
    pub const fn extent(&self, header_len: u32) -> LayoutExtent {
        let offset = self.value_offset(header_len);
        LayoutExtent {
            offset_bytes: offset,
            outer_bytes: offset.saturating_add(u32_to_u64(self.size_bytes)),
        }
    }

    /// True iff the released spans are nonempty, contained, in increasing order, disjoint and
    /// maximally merged (`Native.ordered size 0`).
    #[must_use]
    pub fn spans_ordered(&self, spans: &[FieldSpan]) -> bool {
        let limit = u64::from(self.size_bytes);
        let mut next: u64 = 0;
        let mut idx: usize = 0;
        while let Some(span) = spans.get(idx) {
            let start = u64::from(span.offset);
            let stop = start.saturating_add(u64::from(span.size));
            if !(next <= start && 0 < span.size && stop <= limit) {
                return false;
            }
            next = stop.saturating_add(1);
            idx = idx.saturating_add(1);
        }
        true
    }
}

impl LayoutExtent {
    /// Offset of the value from the start of the outer payload.
    #[must_use]
    pub const fn value_offset(&self) -> u64 {
        self.offset_bytes
    }

    /// Outer extent `E`: header, alignment gap and value.
    #[must_use]
    pub const fn outer_len(&self) -> u64 {
        self.outer_bytes
    }

    /// True iff `E` exceeds the deployment's protected native ceiling.
    #[must_use]
    pub const fn exceeds_ceiling(&self, ceiling: ExtentCeiling) -> bool {
        self.outer_bytes > u32_to_u64(ceiling.max_octets)
    }
}

/// Whether the agreed descriptor equals the independent local build descriptor.
///
/// # Assumption of Use (AoU)
///
/// This is asserted per-route setup evidence supplied by the build/configuration pipeline:
/// `up-wire-native` is `#![no_std]` and has no runtime compiler-ABI reflection, so the
/// integrator is responsible for asserting `Matching` only when the local compiled Rust/C type
/// descriptor agrees bit-for-bit with the deployed route specification.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum LayoutAgreement {
    /// The complete recursive descriptors and ABI agree.
    Matching,
    /// The built type differs from the agreement.
    Divergent,
}

/// Whether the recursive declaration flattens into checked leaves (`Native.flatten`).
///
/// # Assumption of Use (AoU)
///
/// This is asserted per-route setup evidence supplied by the build/configuration pipeline:
/// `up-wire-native` verifies the released [`FieldSpan`] list's ordering, containment, and
/// non-emptiness directly at setup, while relying on the integrator's build-time check to
/// attest that the recursive type declaration flattens cleanly into scalar leaves whose readable
/// byte set matches `LayoutEvidence::spans`.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum DeclarationCheck {
    /// Sizes, placements, field identities and union coverage are consistent.
    Flattened,
    /// The recursive declaration is rejected.
    Rejected,
}

/// State of the deployment's shared identifier registry (`Rpc.Deployment`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum RegistryState {
    /// The registry is valid and selects this native protection identifier (`0xf000..=0xfffe`).
    /// Protected setup refuses any value outside that private-use range.
    Registered(u16),
    /// The registry is valid but selects no native protection identifier.
    Unselected,
    /// The registry is inconsistent.
    Invalid,
}

/// Agreed value layout with its per-route build-time AoU evidence and released field spans.
///
/// # Assumption of Use (AoU)
///
/// [`LayoutAgreement`] and [`DeclarationCheck`] are asserted per-route setup evidence from the
/// build/configuration pipeline. On protected routes (`Topic`, `Request`, `Response`),
/// `spans` carries the actual value-relative [`FieldSpan`]s (`0..value.size()`), which
/// [`NativeWire::setup`] checks directly and pre-shifts by `value_offset(header_len) - header_len`
/// into post-header [`CoveredSpan`] coordinates for Profile 1 multi-span CRC-64/XZ verification.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct LayoutEvidence<'s> {
    /// Agreed value size and alignment.
    pub value: NativeLayout,
    /// Asserted descriptor agreement versus the local build descriptor (AoU).
    pub agreement: LayoutAgreement,
    /// Asserted recursive declaration flattening check (AoU).
    pub declaration: DeclarationCheck,
    /// Released meaningful-byte spans relative to the start of the native value (`0..value.size()`).
    ///
    /// Required on protected routes (`None`, unordered spans, empty spans for `value.size() > 0`,
    /// or more than [`MAX_RELEASED_SPANS`] entries are refused with [`NativeWireError::Spans`]).
    /// Not consulted on [`NativeProfile::Plain`].
    pub spans: Option<&'s [FieldSpan]>,
}

/// Agreed encoding identifier with the registry that must select it on a protected route.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct EncodingEvidence {
    /// Agreed outer encoding identifier. A wider integer has to be narrowed with a check first, so
    /// `0x1_f001` can never be mistaken for `0xf001`.
    pub encoding_id: u16,
    /// Deployment identifier registry.
    pub registry: RegistryState,
}

/// Setup-fixed access path with the service declaration it relies on.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct AccessEvidence {
    /// Direct or private copy access path.
    pub path: AccessPath,
    /// Copy port service declaration of a two-way binding, if any.
    pub copy_service: Option<CopyService>,
}

/// Writer identity that every Value arrival must show (`Native.matchesWriter`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct WriterRequirement {
    /// Fingerprint of the agreed layout and ABI descriptor.
    pub fingerprint: u64,
    /// Current peer writer generation.
    pub generation: u64,
    /// Lookup selector, when the deployment requires one.
    pub selector: Option<u64>,
}

/// Typed setup request for one native route (`Native.Agreement`).
///
/// There is no `Default`: every group is route configuration data that the deployment supplies.
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct WireSetup<'s> {
    /// Route header family.
    pub route: NativeProfile,
    /// Largest protected outer extent of the deployment profile.
    pub ceiling: ExtentCeiling,
    /// Agreed value layout, AoU build evidence, and released field spans.
    pub value_layout: LayoutEvidence<'s>,
    /// Agreed encoding identifier and its registry.
    pub encoding: EncodingEvidence,
    /// Setup-fixed access path.
    pub access: AccessEvidence,
    /// Writer identity required of every Value.
    pub writer: WriterRequirement,
    /// Declared sender numerical [`DataId`]s permitted on a protected route (`E2E.member` /
    /// `E2E.Numbers.declared`). Ignored on [`NativeProfile::Plain`]. At most
    /// [`MAX_DECLARED_SENDERS`] entries.
    pub declared_senders: &'s [DataId],
}

/// A native route whose agreement passed setup; the only source of native admission.
#[must_use]
// Over 64 bytes, so it is not `Copy`. Only callers clone it, and cloning its options would add an
// external axiom to the proof model.
#[cfg_attr(not(charon), derive(Clone, Debug, PartialEq, Eq))]
pub struct NativeWire {
    agreed_layout: NativeLayout,
    route_profile: NativeProfile,
    extent_ceiling: ExtentCeiling,
    encoding_raw: u16,
    access_path: AccessPath,
    service: Option<CopyService>,
    writer: WriterRequirement,
    covered_spans: [CoveredSpan; MAX_RELEASED_SPANS],
    covered_span_count: usize,
    declared_senders: [DataId; MAX_DECLARED_SENDERS],
    declared_sender_count: usize,
}

const fn identifier_refused(header: u32, encoding: u16, registry: RegistryState) -> bool {
    if header == 0 {
        encoding != 0 && (encoding < 0xf000 || 0xfffe < encoding)
    } else {
        match registry {
            RegistryState::Registered(native) => {
                native != encoding || native < 0xf000 || 0xfffe < native
            }
            RegistryState::Unselected | RegistryState::Invalid => true,
        }
    }
}

/// Pure read-only check that every value-relative span shifts cleanly by `gap_usize` without
/// `usize` overflow.
fn spans_shift_in_bounds(gap_usize: usize, spans: &[FieldSpan]) -> bool {
    let mut idx: usize = 0;
    while let Some(span) = spans.get(idx) {
        let len = u32_to_usize(span.size);
        let shifted = match gap_usize.checked_add(u32_to_usize(span.offset)) {
            Some(off) => off,
            None => return false,
        };
        if shifted.checked_add(len).is_none() {
            return false;
        }
        idx = idx.saturating_add(1);
    }
    true
}

/// Write pre-shifted [`CoveredSpan`]s into `dest` (`0..spans.len()`).
fn write_shifted_spans(dest: &mut [CoveredSpan], gap_usize: usize, spans: &[FieldSpan]) {
    let mut idx: usize = 0;
    while let Some(span) = spans.get(idx) {
        if let Some(slot) = dest.get_mut(idx) {
            *slot = CoveredSpan {
                offset: gap_usize.saturating_add(u32_to_usize(span.offset)),
                len: u32_to_usize(span.size),
            };
        }
        idx = idx.saturating_add(1);
    }
}

/// Copy declared sender [`DataId`]s into `dest` (`0..senders.len()`).
fn write_declared_senders(dest: &mut [DataId], senders: &[DataId]) {
    let mut idx: usize = 0;
    while let Some(&sender) = senders.get(idx) {
        if let Some(slot) = dest.get_mut(idx) {
            *slot = sender;
        }
        idx = idx.saturating_add(1);
    }
}

/// Validate optional value-relative [`FieldSpan`]s (`0..value.size()`) and return the
/// pre-shift offset `gap = value_offset - header` in `usize` (`frame[header..]`).
fn check_preshift_gap(
    value: &NativeLayout,
    header: u32,
    spans_opt: Option<&[FieldSpan]>,
) -> Result<usize, NativeWireError> {
    let spans = match spans_opt {
        Some(spans) => spans,
        None => return Err(NativeWireError::Spans),
    };
    if spans.len() > MAX_RELEASED_SPANS || !value.spans_ordered(spans) {
        return Err(NativeWireError::Spans);
    }
    if value.size() > 0 && spans.is_empty() {
        return Err(NativeWireError::Spans);
    }
    let gap_u64 = value
        .value_offset(header)
        .saturating_sub(u32_to_u64(header));
    let gap_u32 = match u64_to_u32_checked(gap_u64) {
        Some(gap) => gap,
        None => return Err(NativeWireError::Spans),
    };
    let gap_usize = u32_to_usize(gap_u32);
    if !spans_shift_in_bounds(gap_usize, spans) {
        return Err(NativeWireError::Spans);
    }
    Ok(gap_usize)
}

/// Write pre-shifted [`CoveredSpan`]s into `dest` from an optional span slice, returning count.
fn fill_shifted_spans(
    dest: &mut [CoveredSpan],
    gap_usize: usize,
    spans_opt: Option<&[FieldSpan]>,
) -> usize {
    match spans_opt {
        Some(spans) => {
            write_shifted_spans(dest, gap_usize, spans);
            spans.len()
        }
        None => 0,
    }
}

impl NativeWire {
    /// Validate a released layout agreement in the specified precedence (`Native.setup`).
    ///
    /// On protected routes (`Topic`, `Request`, `Response`), checks the released value-relative
    /// [`FieldSpan`] list and pre-shifts every span by `value_offset(header_len) - header_len`
    /// into post-header [`CoveredSpan`] coordinates for Profile 1 multi-span verification.
    ///
    /// # Errors
    ///
    /// Returns the first failing [`NativeWireError`] cause among `Header`, `Layout`,
    /// `Identifier`, `Extent`, `Path`, `Layout` (declaration) and `Spans`.
    pub fn setup(request: &WireSetup<'_>) -> Result<NativeWire, NativeWireError> {
        let route = request.route;
        let ceiling = request.ceiling;
        let value = request.value_layout.value;
        let agreement = request.value_layout.agreement;
        let declaration = request.value_layout.declaration;
        let encoding = request.encoding;
        let access_path = request.access.path;
        let copy_service = request.access.copy_service;
        let writer = request.writer;
        let header = route.header_len();
        let extent = value.extent(header);
        if !NativeProfile::is_supported_header(u64::from(header)) {
            return Err(NativeWireError::Header);
        }
        if !matches!(agreement, LayoutAgreement::Matching) || value.alignment() == 0 {
            return Err(NativeWireError::Layout);
        }
        if identifier_refused(header, encoding.encoding_id, encoding.registry) {
            return Err(NativeWireError::Identifier);
        }
        if header != 0 && request.declared_senders.len() > MAX_DECLARED_SENDERS {
            return Err(NativeWireError::Identifier);
        }
        if header != 0 && extent.exceeds_ceiling(ceiling) {
            return Err(NativeWireError::Extent);
        }
        if !access_path.is_eligible(&value, header, copy_service) {
            return Err(NativeWireError::Path);
        }
        if matches!(declaration, DeclarationCheck::Rejected)
            || !is_power_of_two_u32(value.alignment())
        {
            return Err(NativeWireError::Layout);
        }
        let gap_usize = if header != 0 {
            match check_preshift_gap(&value, header, request.value_layout.spans) {
                Ok(gap) => gap,
                Err(why) => return Err(why),
            }
        } else {
            0
        };
        let mut wire = NativeWire {
            agreed_layout: value,
            route_profile: route,
            extent_ceiling: ceiling,
            encoding_raw: encoding.encoding_id,
            access_path,
            service: copy_service,
            writer,
            covered_spans: [CoveredSpan { offset: 0, len: 0 }; MAX_RELEASED_SPANS],
            covered_span_count: 0,
            declared_senders: [DataId::new(0); MAX_DECLARED_SENDERS],
            declared_sender_count: 0,
        };
        if header != 0 {
            wire.covered_span_count = fill_shifted_spans(
                &mut wire.covered_spans,
                gap_usize,
                request.value_layout.spans,
            );
            write_declared_senders(&mut wire.declared_senders, request.declared_senders);
            wire.declared_sender_count = request.declared_senders.len();
        }
        Ok(wire)
    }

    /// Agreed layout of the route.
    #[must_use = "the agreed layout is the only result"]
    pub const fn layout(&self) -> NativeLayout {
        self.agreed_layout
    }

    /// Header family of the route.
    #[must_use = "the route profile is the only result"]
    pub const fn profile(&self) -> NativeProfile {
        self.route_profile
    }

    /// Protected extent ceiling that this route passed at setup.
    #[must_use = "the ceiling is the only result"]
    pub const fn ceiling(&self) -> ExtentCeiling {
        self.extent_ceiling
    }

    /// Agreed outer encoding identifier.
    #[must_use]
    pub const fn encoding_id(&self) -> u16 {
        self.encoding_raw
    }

    /// Setup-fixed access path.
    #[must_use = "the access path is the only result"]
    pub const fn access(&self) -> AccessPath {
        self.access_path
    }

    /// Pre-shifted Profile 1 [`CoveredSpan`]s relative to the start of the post-header payload
    /// (`frame[header_len..]`).
    ///
    /// On a protected route, each entry equals the route's value-relative [`FieldSpan`] shifted
    /// forward by the alignment gap `value_offset(header_len) - header_len`, so
    /// `E2eProfile1::{protect_origin_spans, protect_reply_spans, verify_spans}` covers the exact
    /// meaningful value octets with zero payload flattening and zero unverified gap bytes.
    /// Empty on [`NativeProfile::Plain`] or zero-size values.
    #[must_use]
    pub fn covered_spans(&self) -> &[CoveredSpan] {
        match self.covered_spans.get(..self.covered_span_count) {
            Some(spans) => spans,
            None => &[],
        }
    }

    /// Declared sender numerical [`DataId`]s configured for this route. Empty on
    /// [`NativeProfile::Plain`].
    #[must_use]
    pub fn declared_senders(&self) -> &[DataId] {
        match self.declared_senders.get(..self.declared_sender_count) {
            Some(senders) => senders,
            None => &[],
        }
    }

    /// True iff `sender` appears in [`Self::declared_senders`] (`E2E.member`).
    #[must_use]
    pub fn is_declared_sender(&self, sender: DataId) -> bool {
        let declared = self.declared_senders();
        let mut idx: usize = 0;
        while let Some(entry) = declared.get(idx) {
            if entry.raw == sender.raw {
                return true;
            }
            idx = idx.saturating_add(1);
        }
        false
    }

    /// The complete layout and ABI compare even when optional selectors agree
    /// (`Native.matchesWriter`).
    #[must_use]
    pub const fn matches_writer(&self, writer: &WriterEvidence) -> bool {
        let selector_ok = match self.writer.selector {
            None => true,
            Some(required) => match writer.selector {
                Some(seen) => seen == required,
                None => false,
            },
        };
        writer.fingerprint == self.writer.fingerprint
            && writer.generation == self.writer.generation
            && selector_ok
    }

    /// Identity rule of a Value on acquired metadata alone: matching writer evidence, then
    /// overflow-free inner address computation and outer `A`-alignment of the judged storage
    /// (`Native.valueIdentity` and `Profile.Wires.Native.judge` checked inner address).
    ///
    /// # Errors
    ///
    /// Returns [`NativeWireError::Writer`] or [`NativeWireError::Storage`].
    pub fn value_identity(&self, frame: &ArrivalFrame) -> Result<(), NativeWireError> {
        let writer_ok = match frame.writer {
            Some(writer) => self.matches_writer(&writer),
            None => false,
        };
        if !writer_ok {
            return Err(NativeWireError::Writer);
        }
        let address = self.access_path.judged_address(frame);
        let offset = self
            .agreed_layout
            .value_offset(self.route_profile.header_len());
        let inner = match address.checked_add(offset) {
            Some(inner) => inner,
            None => return Err(NativeWireError::Storage),
        };
        if divisible(inner, u64::from(self.agreed_layout.alignment())) {
            Ok(())
        } else {
            Err(NativeWireError::Storage)
        }
    }

    /// Run the common pre-admission gates for one arrival before inspecting native geometry
    /// (`Native.assessWithAge` / `Native.timedReply` / `Native.screened` / `Rpc.screen`).
    ///
    /// * On [`NativeProfile::Plain`]: checks `event_ok`. Payload presence and encoding identifier
    ///   are checked once inside [`ScreenedArrival::precopy`].
    /// * On [`NativeProfile::Topic`] and [`NativeProfile::Request`]: checks that `check.sender`
    ///   is present and in [`Self::declared_senders`], then `event_ok`, then the single common
    ///   protection screen (`frame.presence() == Present && frame.encoding_id() == self.encoding_id()`).
    /// * On [`NativeProfile::Response`]: checks live call tenure correlation
    ///   (`PendingCall::correlates`), then `check.sender` membership in [`Self::declared_senders`],
    ///   then the wall-clock, call deadline, response-age and operation `timeVerdict`, then the
    ///   single common protection screen.
    ///
    /// # Errors
    ///
    /// Returns the first failing [`BorrowError`] in pinned gate order:
    /// `Tie`, `Membership`, `Clock`, `Deadline`, `ResponseAge`, `Operation`, or `Unprotected`.
    pub fn screen<'a, 'f>(
        &'a self,
        frame: &'f ArrivalFrame,
        check: &ScreenCheck,
    ) -> Result<ScreenedArrival<'a, 'f>, BorrowError> {
        match self.route_profile {
            NativeProfile::Plain => {
                if !self.route_profile.event_ok(&check.wait) {
                    return Err(BorrowError::Deadline);
                }
                Ok(ScreenedArrival {
                    wire: self,
                    frame,
                    expected_sender: None,
                    reply: None,
                })
            }
            NativeProfile::Topic | NativeProfile::Request => {
                let expected = match check.sender {
                    Some(sender) => {
                        if !self.is_declared_sender(sender) {
                            return Err(BorrowError::Membership);
                        }
                        sender
                    }
                    None => return Err(BorrowError::Membership),
                };
                if !self.route_profile.event_ok(&check.wait) {
                    return Err(BorrowError::Deadline);
                }
                if !matches!(frame.presence, PayloadPresence::Present)
                    || frame.encoding_id != self.encoding_raw
                {
                    return Err(BorrowError::Unprotected);
                }
                Ok(ScreenedArrival {
                    wire: self,
                    frame,
                    expected_sender: Some(expected),
                    reply: None,
                })
            }
            NativeProfile::Response => {
                let (call_deadline, response_created, response_ttl, reply) = match &check.response {
                    Some(resp) => {
                        if !resp.call.correlates(resp.observed) {
                            return Err(BorrowError::Tie);
                        }
                        (
                            resp.call.deadline,
                            resp.response_created,
                            resp.response_ttl,
                            resp.call.reply,
                        )
                    }
                    None => return Err(BorrowError::Tie),
                };
                let expected = match check.sender {
                    Some(sender) => {
                        if !self.is_declared_sender(sender) {
                            return Err(BorrowError::Membership);
                        }
                        sender
                    }
                    None => return Err(BorrowError::Membership),
                };
                let now = match check.wait.wall_reading() {
                    Some(now) => now,
                    None => return Err(BorrowError::Clock),
                };
                if now > call_deadline {
                    return Err(BorrowError::Deadline);
                }
                if let Some(ttl) = response_ttl {
                    if ttl > 0 {
                        let aged = match response_created {
                            None => true,
                            Some(created) => match created.checked_add(ttl) {
                                Some(expires_at) => expires_at < now,
                                None => false,
                            },
                        };
                        if aged {
                            return Err(BorrowError::ResponseAge);
                        }
                    }
                }
                if !self.route_profile.event_ok(&check.wait) {
                    return Err(BorrowError::Operation);
                }
                if !matches!(frame.presence, PayloadPresence::Present)
                    || frame.encoding_id != self.encoding_raw
                {
                    return Err(BorrowError::Unprotected);
                }
                Ok(ScreenedArrival {
                    wire: self,
                    frame,
                    expected_sender: Some(expected),
                    reply: Some(reply),
                })
            }
        }
    }

    pub(crate) fn precopy_inner<'a, 'f>(
        &'a self,
        frame: &'f ArrivalFrame,
        screened: bool,
        expected_sender: Option<DataId>,
        reply: Option<up_wire_e2e::ReplyExpectation>,
    ) -> Result<PendingArrival<'a, 'f>, NativeWireError> {
        if self.route_profile.header_len() == 0 {
            if matches!(frame.presence, PayloadPresence::Absent) {
                return Err(NativeWireError::MissingPayload);
            }
            if frame.encoding_id != self.encoding_raw {
                return Err(NativeWireError::Encoding);
            }
        }
        if !frame.storage_ok()
            || !self
                .access_path
                .permits(&self.agreed_layout, frame, self.service)
        {
            return Err(NativeWireError::Storage);
        }
        let extent = match self
            .route_profile
            .admitted_extent(&self.agreed_layout, frame.payload_len)
        {
            Some(extent) => extent,
            None => return Err(NativeWireError::Length),
        };
        if matches!(extent, AdmittedExtent::Value) {
            if let Err(why) = self.value_identity(frame) {
                return Err(why);
            }
        }
        Ok(PendingArrival {
            wire: self,
            frame,
            extent,
            screened,
            expected_sender,
            reply,
        })
    }

    /// Ordered pre-copy admission on acquired control data and metadata; no payload octet is
    /// read (`Native.precopy`).
    ///
    /// The result carries the admitted descriptor without common-screen proof (`is_screened() ==
    /// false`); use [`NativeWire::screen`] followed by [`ScreenedArrival::precopy`] to authorize a
    /// [`NativeLease`](crate::NativeLease) or [`ProtectedLease`](crate::ProtectedLease). Complete
    /// it with [`PendingArrival::postcopy`] once the payload image is available.
    ///
    /// # Errors
    ///
    /// Returns `MissingPayload`, `Encoding`, `Storage`, `Length`, or a `value_identity` error.
    pub fn precopy<'a, 'f>(
        &'a self,
        frame: &'f ArrivalFrame,
    ) -> Result<PendingArrival<'a, 'f>, NativeWireError> {
        self.precopy_inner(frame, false, None, None)
    }

    /// Ordered pre-E2E admission: [`NativeWire::precopy`], then [`PendingArrival::postcopy`] on
    /// the frame's own payload (`Native.preflight`).
    ///
    /// `payload` must be the exact initialized image residing at the judged storage address that
    /// `frame` and `self.access()` describe. This is geometry admission without common-screen
    /// proof (`is_screened() == false`): to issue a [`NativeLease`](crate::NativeLease) on Plain
    /// or a [`ProtectedLease`](crate::ProtectedLease) on protected routes, screen first with
    /// [`NativeWire::screen`] and run [`ScreenedArrival::preflight`].
    ///
    /// # Errors
    ///
    /// Returns the first `precopy` or `postcopy` error. A payload that is shorter or longer than
    /// [`ArrivalFrame::payload_len`] is [`NativeWireError::Length`]; a detached slice whose
    /// address does not match the judged storage base is [`NativeWireError::Storage`].
    pub fn preflight<'a, 'i>(
        &'a self,
        frame: &ArrivalFrame,
        payload: &'i [u8],
    ) -> Result<AdmittedArrival<'a, 'i>, NativeWireError> {
        match self.precopy(frame) {
            Ok(pending) => match pending.postcopy(payload) {
                Ok(admitted) => Ok(admitted),
                Err((_, why)) => Err(why),
            },
            Err(why) => Err(why),
        }
    }
}
