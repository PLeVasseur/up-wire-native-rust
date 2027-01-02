// SPDX-License-Identifier: Apache-2.0
//! `#![no_std]` `#![forbid(unsafe_code)]` zero-copy shared-memory composition helpers bridging
//! `up-wire-native`, `up-wire-e2e`, `up-core`, and `up-binding-core`.
//!
//! > `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
//! > `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`
//!
//! This standalone diagnostic crate proves zero-copy, zero-heap, zero-`unsafe` composition
//! between:
//! * `up-wire-native`: agreed-layout geometry (`NativeLayout`, `FieldSpan`, `ScalarKind`),
//!   route setup with pre-shifted spans (`WireSetup`, `NativeWire`), pre-admission screening
//!   (`ScreenCheck`, `PendingCall`, `ResponseScreen`), `LeaseEvidence`-backed `ArrivalFrame`,
//!   two-phase admission (`ScreenedArrival`, `PendingArrival`, `AdmittedArrival`) with live
//!   storage-address tie, move-only Plain leases (`NativeLease`), Profile 1 verified protected
//!   leases (`ProtectedLease`), single-use transmit progression (`TransmitState`), and
//!   private-copy staging (`CopyPreparation`, `StagingBuffer`, `CopyPlan`).
//! * `up-wire-e2e`: Profile 1 multi-span CRC-64/XZ sealing and verification (`E2eProfile1`,
//!   `CoveredSpan`, `ReplyDescriptor`, `ReplyOutcome`, `SequenceStamp`).
//! * `up-core`: allocation-free `UAttributes` / `FrameMeta` / `RxHeader` metadata,
//!   `LeaseEvidence`, `LoanAccessClass`, TTL evaluation, `RouteSetup`, `PowerOfTwoAlign`,
//!   `NativeAbiDescriptor`, and `CapacityProfile`.
//! * `up-binding-core`: wait-free `.bss`-native `SpscSlotPool`, aligned `SlotWrite` / `SlotRead`,
//!   `TxEnvelope`, `RxPin`, `SlotWriter`, `SeqLockCopy`, `RegionDescriptor`, `FrameLayout`,
//!   and word-wide volatile drop scrubbing (`ZeroizeOnDrop`, `ScrubRef`).
#![no_std]
#![forbid(unsafe_code)]

use core::fmt;
use up_binding_core::{FrameLayout, RegionDescriptor, SettledCommitError, SlotWriter};
use up_core::attributes::UAttributesValidationError;
use up_core::frame::RxHeader;
use up_core::platform::{
    CapacityProfile, Endian, NativeAbiDescriptor, PowerOfTwoAlign, TargetProfile, u32_to_usize,
    u64_to_usize, usize_to_u32, usize_to_u64,
};
use up_core::time::{EpochMs, ExpiryStatus};
use up_core::{
    EncodingId, FrameMeta, LeaseEvidence, LoanAccessClass, RefusalCode, RouteSetup, UAttributesRef,
    UStatusCode, WireFormatId,
};
use up_wire_e2e::{
    CoveredSpan, DataId, E2eError, E2eProfile1, OriginKind, ReplyDescriptor, ReplyOutcome,
    SequenceStamp,
};
use up_wire_native::{
    AccessBranch, AccessEvidence, AccessPath, AdmittedArrival, ArrivalFrame, BorrowError,
    CopyPreparation, DeadlineBound, DeclarationCheck, EncodingEvidence, ExtentCeiling, FieldSpan,
    LayoutAgreement, LayoutEvidence, NativeLayout, NativeProfile, NativeWire, NativeWireError,
    PayloadPresence, PeerCompatibility, ProtectedLease, RegistryState, ResponseScreen, ScalarKind,
    ScreenCheck, SharingMode, TransmitError, WaitPolicy, WireSetup, WriterEvidence,
    WriterRequirement,
};

/// Unified `#![no_std]` error type for cross-crate zero-copy composition checks.
#[must_use]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InteropError {
    /// Refusal from `up-wire-native` setup or arrival admission.
    Wire(NativeWireError),
    /// Refusal from `up-wire-native` screening or lease issuance.
    Borrow(BorrowError),
    /// Refusal from `up-wire-e2e` Profile 1 header sealing or verification.
    E2e(E2eError),
    /// Refusal from `up-wire-native` transmit progression.
    Transmit(TransmitError),
    /// Nonzero refusal code from `up-core` / `up-binding-core`.
    Refusal(RefusalCode),
    /// Open status code from `up-core`.
    Status(UStatusCode),
    /// Attribute validation error from `up-core`.
    Attributes(UAttributesValidationError),
    /// Settled commit error from `up-binding-core::TxEnvelope`.
    Commit(SettledCommitError),
    /// Admitted arrival selected `AccessBranch::HeaderOnly`, so no Value view exists.
    NotValueBranch,
    /// Protected arrival has not passed Profile 1 CRC verification, so no value view exists.
    ProtectedUnverified,
    /// Backing memory address or field offset failed power-of-two alignment.
    MisalignedView,
    /// Field span is empty, non-ordered, or disagrees with scalar width.
    InvalidFieldSpan,
    /// Field or slice range exceeds backing bounds or overflows arithmetic.
    OutOfBounds,
    /// Image or slot length disagrees with the agreed outer extent.
    LengthMismatch,
    /// `up-core` `RxHeader` TTL evaluation reported expiration.
    TtlExpired,
    /// Protected header slice is shorter than the route's fixed header length.
    TruncatedHeader,
    /// Observed view pointer does not match the physical SPSC slot address + offset.
    PointerIdentityMismatch,
    /// `up-core` ABI or capacity profile disagrees with `up-wire-native` layout geometry.
    AbiMismatch,
}

impl fmt::Display for InteropError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Wire(err) => write!(f, "native wire error: {err}"),
            Self::Borrow(err) => write!(f, "native borrow error: {err}"),
            Self::E2e(err) => write!(f, "wire e2e error: {err}"),
            Self::Transmit(err) => write!(f, "native transmit error: {err}"),
            Self::Refusal(code) => write!(f, "binding refusal: {code}"),
            Self::Status(code) => write!(f, "core status error: {code}"),
            Self::Attributes(err) => write!(f, "core attributes error: {err}"),
            Self::Commit(err) => write!(f, "envelope commit error: {err}"),
            Self::NotValueBranch => f.write_str("arrival selected header-only branch"),
            Self::ProtectedUnverified => {
                f.write_str("protected arrival exposes no value view before Profile 1 CRC")
            }
            Self::MisalignedView => f.write_str("zero-copy view or field failed alignment"),
            Self::InvalidFieldSpan => f.write_str("invalid or unordered field span"),
            Self::OutOfBounds => f.write_str("field or buffer access out of bounds"),
            Self::LengthMismatch => f.write_str("slot image length mismatches agreed extent"),
            Self::TtlExpired => f.write_str("message TTL expired before native admission"),
            Self::TruncatedHeader => f.write_str("protected header is truncated"),
            Self::PointerIdentityMismatch => {
                f.write_str("view pointer does not point directly into slot backing")
            }
            Self::AbiMismatch => f.write_str("native layout disagrees with core ABI descriptor"),
        }
    }
}

impl core::error::Error for InteropError {}

impl From<NativeWireError> for InteropError {
    fn from(err: NativeWireError) -> Self {
        Self::Wire(err)
    }
}

impl From<BorrowError> for InteropError {
    fn from(err: BorrowError) -> Self {
        Self::Borrow(err)
    }
}

impl From<E2eError> for InteropError {
    fn from(err: E2eError) -> Self {
        Self::E2e(err)
    }
}

impl From<TransmitError> for InteropError {
    fn from(err: TransmitError) -> Self {
        Self::Transmit(err)
    }
}

impl From<RefusalCode> for InteropError {
    fn from(code: RefusalCode) -> Self {
        Self::Refusal(code)
    }
}

impl From<UStatusCode> for InteropError {
    fn from(code: UStatusCode) -> Self {
        Self::Status(code)
    }
}

impl From<UAttributesValidationError> for InteropError {
    fn from(err: UAttributesValidationError) -> Self {
        Self::Attributes(err)
    }
}

impl From<SettledCommitError> for InteropError {
    fn from(err: SettledCommitError) -> Self {
        Self::Commit(err)
    }
}

/// Agreed-layout multi-field telemetry record serialized directly into aligned shared-memory
/// slots with explicit padding gap `[20..24)` to verify maximally merged `FieldSpan` maps.
///
/// Binary layout (32 octets, alignment 8, explicit little-endian):
/// * `[0..8)`: `timestamp_ns: u64` (`ScalarKind::U64`)
/// * `[8..12)`: `speed_mm_s: i32` (`ScalarKind::I32`)
/// * `[12..16)`: `yaw_rate_mrad_s: i32` (`ScalarKind::I32`)
/// * `[16..18)`: `steering_angle_mdeg: i16` (`ScalarKind::I16`)
/// * `[18..19)`: `gear: u8` (`ScalarKind::U8`)
/// * `[19..20)`: `status_flags: u8` (`ScalarKind::U8`)
/// * `[20..24)`: reserved padding (excluded from `RELEASED_SPANS`)
/// * `[24..32)`: `odometer_mm: u64` (`ScalarKind::U64`)
#[must_use]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TelemetryRecord {
    /// Monotonic sensor timestamp in nanoseconds.
    pub timestamp_ns: u64,
    /// Longitudinal vehicle speed in mm/s.
    pub speed_mm_s: i32,
    /// Yaw rate in milliradians per second.
    pub yaw_rate_mrad_s: i32,
    /// Steering wheel angle in millidegrees.
    pub steering_angle_mdeg: i16,
    /// Selected transmission gear index.
    pub gear: u8,
    /// Bitfield of sensor validity flags.
    pub status_flags: u8,
    /// Cumulative odometer distance in millimeters.
    pub odometer_mm: u64,
}

impl TelemetryRecord {
    /// Exact ABI byte size of the agreed telemetry value.
    pub const SIZE_BYTES: usize = 32;
    /// Required power-of-two byte alignment of the agreed telemetry value.
    pub const ALIGN_BYTES: u32 = 8;
    /// Agreed layout and ABI descriptor fingerprint.
    pub const FINGERPRINT: u64 = 0x5445_4C45_4D45_5431;
    /// Agreed writer generation.
    pub const GENERATION: u64 = 7;
    /// Unprotected Plain encoding identifier.
    pub const ENCODING_PLAIN: u16 = 0;
    /// Protected private-use encoding identifier (`0xf000..=0xfffe`).
    pub const ENCODING_PROTECTED: u16 = 0xf001;
    /// Declared Profile 1 sender / server Data-ID for protected composition tests.
    pub const SENDER_ID: DataId = DataId::new(0xd10b_aa8f);
    /// Client Data-ID echoed in protected RPC Response headers.
    pub const CLIENT_ID: DataId = DataId::new(0x0011_2233);
    /// Single-element declared sender table.
    pub const DECLARED_SENDERS: [DataId; 1] = [Self::SENDER_ID];

    /// Field span for `timestamp_ns` (`[0..8)`).
    pub const SPAN_TIMESTAMP: FieldSpan = FieldSpan {
        offset: 0,
        size: ScalarKind::U64.width(),
    };
    /// Field span for `speed_mm_s` (`[8..12)`).
    pub const SPAN_SPEED: FieldSpan = FieldSpan {
        offset: 8,
        size: ScalarKind::I32.width(),
    };
    /// Field span for `yaw_rate_mrad_s` (`[12..16)`).
    pub const SPAN_YAW: FieldSpan = FieldSpan {
        offset: 12,
        size: ScalarKind::I32.width(),
    };
    /// Field span for `steering_angle_mdeg` (`[16..18)`).
    pub const SPAN_STEERING: FieldSpan = FieldSpan {
        offset: 16,
        size: ScalarKind::I16.width(),
    };
    /// Field span for `gear` (`[18..19)`).
    pub const SPAN_GEAR: FieldSpan = FieldSpan {
        offset: 18,
        size: ScalarKind::U8.width(),
    };
    /// Field span for `status_flags` (`[19..20)`).
    pub const SPAN_FLAGS: FieldSpan = FieldSpan {
        offset: 19,
        size: ScalarKind::U8.width(),
    };
    /// Field span for `odometer_mm` (`[24..32)`).
    pub const SPAN_ODOMETER: FieldSpan = FieldSpan {
        offset: 24,
        size: ScalarKind::U64.width(),
    };

    /// Maximally merged meaningful field spans excluding the `[20..24)` padding gap.
    pub const RELEASED_SPANS: [FieldSpan; 2] = [
        FieldSpan {
            offset: 0,
            size: 20,
        },
        FieldSpan {
            offset: 24,
            size: 8,
        },
    ];

    /// Construct the validated `up-wire-native` layout descriptor for `TelemetryRecord`.
    ///
    /// # Errors
    /// Propagates [`NativeWireError::Layout`] if size or alignment is invalid.
    pub fn layout() -> Result<NativeLayout, InteropError> {
        let size = usize_to_u32(Self::SIZE_BYTES).ok_or(InteropError::OutOfBounds)?;
        Ok(NativeLayout::new(size, Self::ALIGN_BYTES)?)
    }

    /// Construct the matching `up-core` [`NativeAbiDescriptor`] for the active compilation target.
    ///
    /// # Errors
    /// Returns [`InteropError::AbiMismatch`] if alignment or size conversion fails.
    pub fn abi_descriptor() -> Result<NativeAbiDescriptor, InteropError> {
        let align = PowerOfTwoAlign::new(Self::ALIGN_BYTES).ok_or(InteropError::AbiMismatch)?;
        let size_bytes = usize_to_u32(Self::SIZE_BYTES).ok_or(InteropError::AbiMismatch)?;
        let generation = u32::try_from(Self::GENERATION).map_err(|_| InteropError::AbiMismatch)?;
        Ok(NativeAbiDescriptor {
            layout_id: 0x0001_0001,
            generation,
            size_bytes,
            initialized_bytes: size_bytes,
            align,
            endian: TargetProfile::HOST.endian,
            width: TargetProfile::HOST.width,
            native_abi: Some(Self::FINGERPRINT),
        })
    }

    /// Write all agreed-layout fields and zeroed padding directly into `dst[..32]`.
    ///
    /// Performs zero heap allocations and zero intermediate staging copies.
    ///
    /// # Errors
    /// Returns [`InteropError::OutOfBounds`] if `dst.len() < Self::SIZE_BYTES`.
    pub fn write_into_bytes(&self, dst: &mut [u8]) -> Result<usize, InteropError> {
        let out = dst
            .get_mut(..Self::SIZE_BYTES)
            .ok_or(InteropError::OutOfBounds)?;
        write_slice(out, 0, &self.timestamp_ns.to_le_bytes())?;
        write_slice(out, 8, &self.speed_mm_s.to_le_bytes())?;
        write_slice(out, 12, &self.yaw_rate_mrad_s.to_le_bytes())?;
        write_slice(out, 16, &self.steering_angle_mdeg.to_le_bytes())?;
        write_slice(out, 18, &[self.gear])?;
        write_slice(out, 19, &[self.status_flags])?;
        write_slice(out, 20, &[0u8; 4])?;
        write_slice(out, 24, &self.odometer_mm.to_le_bytes())?;
        Ok(Self::SIZE_BYTES)
    }

    /// Write all agreed-layout fields and explicit zero padding directly into an uninitialized
    /// shared-memory slot through `up-binding-core`'s [`SlotWriter`].
    ///
    /// # Errors
    /// Propagates [`RefusalCode`] on cursor overrun.
    pub fn write_into_slot_writer(
        &self,
        writer: &mut SlotWriter<'_>,
    ) -> Result<usize, RefusalCode> {
        writer.put_slice(&self.timestamp_ns.to_le_bytes())?;
        writer.put_slice(&self.speed_mm_s.to_le_bytes())?;
        writer.put_slice(&self.yaw_rate_mrad_s.to_le_bytes())?;
        writer.put_slice(&self.steering_angle_mdeg.to_le_bytes())?;
        writer.put_u8(self.gear)?;
        writer.put_u8(self.status_flags)?;
        writer.put_zeros(4)?;
        writer.put_slice(&self.odometer_mm.to_le_bytes())?;
        Ok(Self::SIZE_BYTES)
    }

    /// Read all fields in place from a validated zero-copy Plain [`NativeView`].
    ///
    /// # Errors
    /// Returns [`InteropError`] if span ordering, alignment, or field bounds fail.
    pub fn decode_view(view: &NativeView<'_>) -> Result<Self, InteropError> {
        view.verify_released_spans(&Self::RELEASED_SPANS)?;
        Ok(Self {
            timestamp_ns: view.read_u64_le(Self::SPAN_TIMESTAMP)?,
            speed_mm_s: view.read_i32_le(Self::SPAN_SPEED)?,
            yaw_rate_mrad_s: view.read_i32_le(Self::SPAN_YAW)?,
            steering_angle_mdeg: view.read_i16_le(Self::SPAN_STEERING)?,
            gear: view.read_u8(Self::SPAN_GEAR)?,
            status_flags: view.read_u8(Self::SPAN_FLAGS)?,
            odometer_mm: view.read_u64_le(Self::SPAN_ODOMETER)?,
        })
    }

    /// Read all fields in place from a Profile 1 CRC-verified [`ProtectedLease`], touching ONLY
    /// the verified span slices `[0..20)` and `[24..32)` and ignoring padding `[20..24)`.
    ///
    /// # Errors
    /// Returns [`InteropError::InvalidFieldSpan`] or [`InteropError::OutOfBounds`] if the lease's
    /// verified spans do not match [`Self::RELEASED_SPANS`].
    pub fn decode_protected_lease(lease: &ProtectedLease<'_, '_>) -> Result<Self, InteropError> {
        let s0 = lease.span(0).ok_or(InteropError::InvalidFieldSpan)?;
        let s1 = lease.span(1).ok_or(InteropError::InvalidFieldSpan)?;
        if s0.len() != 20 || s1.len() != 8 || lease.span(2).is_some() {
            return Err(InteropError::InvalidFieldSpan);
        }
        Ok(Self {
            timestamp_ns: read_u64_le_slice(s0.get(0..8).ok_or(InteropError::OutOfBounds)?)?,
            speed_mm_s: read_i32_le_slice(s0.get(8..12).ok_or(InteropError::OutOfBounds)?)?,
            yaw_rate_mrad_s: read_i32_le_slice(s0.get(12..16).ok_or(InteropError::OutOfBounds)?)?,
            steering_angle_mdeg: read_i16_le_slice(
                s0.get(16..18).ok_or(InteropError::OutOfBounds)?,
            )?,
            gear: s0.get(18).copied().ok_or(InteropError::OutOfBounds)?,
            status_flags: s0.get(19).copied().ok_or(InteropError::OutOfBounds)?,
            odometer_mm: read_u64_le_slice(s1)?,
        })
    }
}

fn read_i16_le_slice(bytes: &[u8]) -> Result<i16, InteropError> {
    let arr = <[u8; 2]>::try_from(bytes).map_err(|_| InteropError::InvalidFieldSpan)?;
    Ok(i16::from_le_bytes(arr))
}

fn read_i32_le_slice(bytes: &[u8]) -> Result<i32, InteropError> {
    let arr = <[u8; 4]>::try_from(bytes).map_err(|_| InteropError::InvalidFieldSpan)?;
    Ok(i32::from_le_bytes(arr))
}

fn read_u64_le_slice(bytes: &[u8]) -> Result<u64, InteropError> {
    let arr = <[u8; 8]>::try_from(bytes).map_err(|_| InteropError::InvalidFieldSpan)?;
    Ok(u64::from_le_bytes(arr))
}

fn write_slice(dst: &mut [u8], offset: usize, src: &[u8]) -> Result<(), InteropError> {
    let end = offset
        .checked_add(src.len())
        .ok_or(InteropError::OutOfBounds)?;
    let target = dst.get_mut(offset..end).ok_or(InteropError::OutOfBounds)?;
    target.copy_from_slice(src);
    Ok(())
}

/// Zero-copy immutable view over an admitted Plain `up-wire-native` arrival image residing
/// directly in shared-memory slot backing (`SlotRead` or `RxPin`).
///
/// Enforces `AccessBranch::Value`, Plain-only admission (protected arrivals cannot be viewed
/// prior to Profile 1 CRC verification), exact outer extent matching, runtime `A`-alignment of
/// the inner value pointer, and checked aligned field slicing without copying payload bytes.
#[must_use]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct NativeView<'a> {
    header: &'a [u8],
    value: &'a [u8],
    layout: NativeLayout,
    profile: NativeProfile,
    value_offset: usize,
}

impl<'a> NativeView<'a> {
    /// Borrow a zero-copy agreed-layout view directly from a Plain [`AdmittedArrival`].
    ///
    /// # Errors
    /// * [`InteropError::NotValueBranch`] if `arrival.branch()` is `HeaderOnly`.
    /// * [`InteropError::ProtectedUnverified`] if `arrival` is on a protected profile (`Topic`,
    ///   `Request`, or `Response`) where value bytes may only be read via [`ProtectedLease`].
    /// * [`InteropError::LengthMismatch`] if the admitted image length disagrees with the agreed
    ///   outer extent `E`.
    /// * [`InteropError::MisalignedView`] if the runtime address of the value slice is not
    ///   aligned to `arrival.layout().alignment()`.
    pub fn from_admitted(arrival: &AdmittedArrival<'_, 'a>) -> Result<Self, InteropError> {
        if arrival.branch() != AccessBranch::Value {
            return Err(InteropError::NotValueBranch);
        }
        let image = arrival
            .plain_image()
            .ok_or(InteropError::ProtectedUnverified)?;
        let layout = arrival.layout();
        let header_len = arrival.header_len();
        let extent = layout.extent(header_len);
        if usize_to_u64(image.len()) != extent.outer_len() {
            return Err(InteropError::LengthMismatch);
        }
        let header_usize = u32_to_usize(header_len);
        let value_offset = u64_to_usize(extent.value_offset()).ok_or(InteropError::OutOfBounds)?;
        let outer_usize = u64_to_usize(extent.outer_len()).ok_or(InteropError::OutOfBounds)?;
        let header = image.get(..header_usize).ok_or(InteropError::OutOfBounds)?;
        let value = image
            .get(value_offset..outer_usize)
            .ok_or(InteropError::OutOfBounds)?;
        let align = PowerOfTwoAlign::new(layout.alignment()).ok_or(InteropError::MisalignedView)?;
        if !align.sum_is_aligned_u64(usize_to_u64(value.as_ptr().addr()), 0) {
            return Err(InteropError::MisalignedView);
        }
        Ok(Self {
            header,
            value,
            layout,
            profile: arrival.profile(),
            value_offset,
        })
    }

    /// Borrow the leading wire header bytes (`0` octets for Plain).
    #[must_use]
    pub const fn header_bytes(&self) -> &'a [u8] {
        self.header
    }

    /// Borrow the inner aligned value bytes directly inside the slot backing.
    #[must_use]
    pub const fn value_bytes(&self) -> &'a [u8] {
        self.value
    }

    /// Byte offset of the inner value from the start of the admitted wire image.
    #[must_use]
    pub const fn value_offset(&self) -> usize {
        self.value_offset
    }

    /// Runtime memory address of the first byte of the zero-copy value slice.
    #[must_use]
    pub fn value_ptr_addr(&self) -> usize {
        self.value.as_ptr().addr()
    }

    /// Validated agreed layout of this view.
    pub const fn layout(&self) -> NativeLayout {
        self.layout
    }

    /// Route profile that admitted this view.
    pub const fn profile(&self) -> NativeProfile {
        self.profile
    }

    /// Verify that `spans` satisfy `up-wire-native`'s maximally merged, disjoint, in-bounds order.
    ///
    /// # Errors
    /// Returns [`InteropError::InvalidFieldSpan`] if `NativeLayout::spans_ordered` returns `false`.
    pub fn verify_released_spans(&self, spans: &[FieldSpan]) -> Result<(), InteropError> {
        if self.layout.spans_ordered(spans) {
            Ok(())
        } else {
            Err(InteropError::InvalidFieldSpan)
        }
    }

    /// Borrow an aligned, bounds-checked zero-copy field slice directly from the SPSC slot memory.
    ///
    /// Checks non-empty span, power-of-two `required_align`, offset alignment, runtime pointer
    /// alignment, and checked `offset + size <= layout.size()`.
    ///
    /// # Errors
    /// Returns [`InteropError::InvalidFieldSpan`], [`InteropError::MisalignedView`], or
    /// [`InteropError::OutOfBounds`].
    pub fn field_slice(
        &self,
        span: FieldSpan,
        required_align: u32,
    ) -> Result<&'a [u8], InteropError> {
        if span.size == 0 {
            return Err(InteropError::InvalidFieldSpan);
        }
        let align = PowerOfTwoAlign::new(required_align).ok_or(InteropError::MisalignedView)?;
        if !align.sum_is_aligned_u64(u64::from(span.offset), 0) {
            return Err(InteropError::MisalignedView);
        }
        let end_u32 = span
            .offset
            .checked_add(span.size)
            .ok_or(InteropError::OutOfBounds)?;
        if end_u32 > self.layout.size() {
            return Err(InteropError::OutOfBounds);
        }
        let start = u32_to_usize(span.offset);
        let end = u32_to_usize(end_u32);
        let slice = self
            .value
            .get(start..end)
            .ok_or(InteropError::OutOfBounds)?;
        if !align.sum_is_aligned_u64(usize_to_u64(slice.as_ptr().addr()), 0) {
            return Err(InteropError::MisalignedView);
        }
        Ok(slice)
    }

    /// Read a big-endian wire header field of `width` (`1..=16`) octets at `offset` directly from
    /// the admitted header bytes, failing closed on truncation or overflow.
    ///
    /// # Errors
    /// Returns [`InteropError::InvalidFieldSpan`] if `width == 0 || width > 16`, or
    /// [`InteropError::TruncatedHeader`] if `offset + width > self.header.len()`.
    pub fn read_header_field_be(&self, offset: usize, width: usize) -> Result<u128, InteropError> {
        if width == 0 || width > 16 {
            return Err(InteropError::InvalidFieldSpan);
        }
        let end = offset
            .checked_add(width)
            .ok_or(InteropError::TruncatedHeader)?;
        let bytes = self
            .header
            .get(offset..end)
            .ok_or(InteropError::TruncatedHeader)?;
        let mut acc: u128 = 0;
        for &octet in bytes {
            acc = acc.wrapping_mul(256).wrapping_add(u128::from(octet));
        }
        Ok(acc)
    }

    /// Read a scalar field slice checked against `kind.width()` and natural alignment.
    ///
    /// # Errors
    /// Returns [`InteropError::InvalidFieldSpan`] if `span.size != kind.width()`, or propagates
    /// [`Self::field_slice`] alignment/bounds errors.
    pub fn scalar_bytes(
        &self,
        span: FieldSpan,
        kind: ScalarKind,
    ) -> Result<&'a [u8], InteropError> {
        let width = kind.width();
        if span.size != width {
            return Err(InteropError::InvalidFieldSpan);
        }
        self.field_slice(span, width)
    }

    /// Read a `u8` field directly from the slot value bytes.
    ///
    /// # Errors
    /// Propagates [`Self::scalar_bytes`] validation errors.
    pub fn read_u8(&self, span: FieldSpan) -> Result<u8, InteropError> {
        let bytes = self.scalar_bytes(span, ScalarKind::U8)?;
        bytes.first().copied().ok_or(InteropError::OutOfBounds)
    }

    /// Read a little-endian `i16` field directly from the slot value bytes.
    ///
    /// # Errors
    /// Propagates [`Self::scalar_bytes`] validation errors.
    pub fn read_i16_le(&self, span: FieldSpan) -> Result<i16, InteropError> {
        let bytes = self.scalar_bytes(span, ScalarKind::I16)?;
        read_i16_le_slice(bytes)
    }

    /// Read a little-endian `i32` field directly from the slot value bytes.
    ///
    /// # Errors
    /// Propagates [`Self::scalar_bytes`] validation errors.
    pub fn read_i32_le(&self, span: FieldSpan) -> Result<i32, InteropError> {
        let bytes = self.scalar_bytes(span, ScalarKind::I32)?;
        read_i32_le_slice(bytes)
    }

    /// Read a little-endian `u64` field directly from the slot value bytes.
    ///
    /// # Errors
    /// Propagates [`Self::scalar_bytes`] validation errors.
    pub fn read_u64_le(&self, span: FieldSpan) -> Result<u64, InteropError> {
        let bytes = self.scalar_bytes(span, ScalarKind::U64)?;
        read_u64_le_slice(bytes)
    }
}

/// Build a direct shared-loan [`WireSetup`] for `profile`, `layout`, `encoding_id`, `spans`,
/// and `declared_senders`.
pub fn direct_wire_setup<'s>(
    profile: NativeProfile,
    layout: NativeLayout,
    encoding_id: u16,
    spans: Option<&'s [FieldSpan]>,
    declared_senders: &'s [DataId],
) -> WireSetup<'s> {
    let registry = match profile {
        NativeProfile::Plain => RegistryState::Unselected,
        NativeProfile::Topic | NativeProfile::Request | NativeProfile::Response => {
            RegistryState::Registered(encoding_id)
        }
    };
    WireSetup {
        route: profile,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans,
        },
        encoding: EncodingEvidence {
            encoding_id,
            registry,
        },
        access: AccessEvidence {
            path: AccessPath::Direct(PeerCompatibility {
                writer_level: Some(3),
                reader_level: 2,
                sharing: SharingMode::OneWay,
                service_level: 0,
            }),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: TelemetryRecord::FINGERPRINT,
            generation: TelemetryRecord::GENERATION,
            selector: None,
        },
        declared_senders,
    }
}

/// Build a private-copy [`WireSetup`] for an untrusted/atomic snapshot path (`CopyPreparation`).
pub fn private_copy_wire_setup<'s>(
    profile: NativeProfile,
    layout: NativeLayout,
    encoding_id: u16,
    spans: Option<&'s [FieldSpan]>,
    declared_senders: &'s [DataId],
    copy_prep: CopyPreparation,
) -> WireSetup<'s> {
    let mut setup = direct_wire_setup(profile, layout, encoding_id, spans, declared_senders);
    setup.access = AccessEvidence {
        path: AccessPath::PrivateCopy(copy_prep),
        copy_service: None,
    };
    setup
}

/// Construct a truthful [`ArrivalFrame`] from `up-core` [`LeaseEvidence`] describing an
/// exclusively held received slot slice (`SlotRead` or `RxPin::payload`).
///
/// # Errors
/// Propagates [`NativeWireError::Storage`] or [`InteropError::OutOfBounds`] on invalid evidence.
pub fn slot_arrival_frame(
    slot_bytes: &[u8],
    slot_capacity: usize,
    payload_align: u32,
    generation: u64,
    encoding_id: u16,
) -> Result<ArrivalFrame, InteropError> {
    let extent = usize_to_u32(slot_capacity).ok_or(InteropError::OutOfBounds)?;
    let initialized_len = usize_to_u32(slot_bytes.len()).ok_or(InteropError::OutOfBounds)?;
    let payload_len = usize_to_u64(slot_bytes.len());
    Ok(ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: slot_bytes.as_ptr().addr(),
            payload_align,
            extent,
            initialized_len,
            generation,
            access_class: LoanAccessClass::Held,
        },
        payload_len,
        PayloadPresence::Present,
        encoding_id,
        Some(WriterEvidence {
            fingerprint: TelemetryRecord::FINGERPRINT,
            generation: TelemetryRecord::GENERATION,
            selector: None,
        }),
    )?)
}

/// Build a validated `up-core` [`FrameMeta`] paired with a native wire payload length and encoding.
///
/// # Errors
/// Propagates `up-core` validation errors if attributes or payload presence disagree.
pub fn frame_meta_for_native<const TOKEN_CAP: usize, const TRACE_CAP: usize>(
    attrs: &UAttributesRef<'_>,
    payload_len: usize,
    wire_format: WireFormatId,
) -> Result<FrameMeta<TOKEN_CAP, TRACE_CAP>, InteropError> {
    let mut header = attrs.clone();
    if header.encoding.is_none() {
        header.encoding = Some(EncodingId(1));
    }
    Ok(FrameMeta::for_len(&header, Some(payload_len), wire_format)?)
}

/// Derive a `up-wire-native` [`ScreenCheck`] from an `up-core` [`RxHeader`] and wall/monotonic
/// clock readings, failing closed when `RxHeader::expiry_status_at` reports TTL expiration.
///
/// # Errors
/// Returns [`InteropError::TtlExpired`] when the `up-core` header has expired at `wall_now`.
pub fn screen_from_rx_header(
    header: RxHeader,
    wall_now: EpochMs,
    op_observed: Option<u64>,
    op_limit: u64,
    sender: Option<DataId>,
    mut response: Option<ResponseScreen>,
) -> Result<ScreenCheck, InteropError> {
    let ttl_bound = match header.expiry_status_at(wall_now) {
        ExpiryStatus::Expired => return Err(InteropError::TtlExpired),
        ExpiryStatus::Unbounded => None,
        ExpiryStatus::Live { remaining, .. } => {
            let limit = wall_now.as_millis().saturating_add(remaining.as_millis());
            Some(DeadlineBound {
                limit,
                observed: Some(wall_now.as_millis()),
            })
        }
    };
    let response_created = header
        .id()
        .and_then(|id| id.created_at())
        .map(EpochMs::as_millis);
    let response_ttl = header.ttl_ms().map(|ttl| u64::from(ttl.as_millis()));
    if let Some(ref mut resp) = response {
        resp.response_created = response_created;
        resp.response_ttl = response_ttl;
    }
    Ok(ScreenCheck {
        wait: WaitPolicy::Bounded {
            operation: DeadlineBound {
                limit: op_limit,
                observed: op_observed,
            },
            ttl: ttl_bound,
        },
        sender,
        response,
    })
}

/// Seal a Profile 1 CRC-64/XZ header (`32 B` Topic or `48 B` Request/Response) directly into
/// `hdr` over the post-header `body` and pre-shifted `covered_spans`.
///
/// # Errors
/// Returns [`InteropError::TruncatedHeader`] or [`InteropError::E2e`] on invalid arguments.
#[allow(clippy::too_many_arguments)]
pub fn seal_protected_header(
    hdr: &mut [u8],
    body: &[u8],
    profile: NativeProfile,
    covered_spans: &[CoveredSpan],
    sender: DataId,
    client: DataId,
    stamp: SequenceStamp,
    outcome: ReplyOutcome,
) -> Result<(), InteropError> {
    let hdr_len = u32_to_usize(profile.header_len());
    let dst = hdr
        .get_mut(..hdr_len)
        .ok_or(InteropError::TruncatedHeader)?;
    match profile {
        NativeProfile::Plain => Ok(()),
        NativeProfile::Topic => {
            let sealed = E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                sender,
                stamp,
                body,
                covered_spans,
            )?;
            dst.copy_from_slice(sealed.as_bytes());
            Ok(())
        }
        NativeProfile::Request => {
            let sealed = E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                sender,
                stamp,
                body,
                covered_spans,
            )?;
            dst.copy_from_slice(sealed.as_bytes());
            Ok(())
        }
        NativeProfile::Response => {
            let sealed = E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: sender,
                    client_id: client,
                    sent_stamp: stamp,
                    outcome,
                },
                body,
                covered_spans,
            )?;
            dst.copy_from_slice(sealed.as_bytes());
            Ok(())
        }
    }
}

/// Verify strict zero-copy pointer identity: `subslice` starts at exact address
/// `slot_base + expected_offset` and lies completely within `[slot_base, slot_base + slot_len)`.
///
/// # Errors
/// Returns [`InteropError::PointerIdentityMismatch`] or [`InteropError::OutOfBounds`].
pub fn verify_slot_pointer_identity(
    slot_base: usize,
    slot_len: usize,
    subslice: &[u8],
    expected_offset: usize,
) -> Result<usize, InteropError> {
    let slot_end = slot_base
        .checked_add(slot_len)
        .ok_or(InteropError::OutOfBounds)?;
    let expected_addr = slot_base
        .checked_add(expected_offset)
        .ok_or(InteropError::OutOfBounds)?;
    let actual_addr = subslice.as_ptr().addr();
    let actual_end = actual_addr
        .checked_add(subslice.len())
        .ok_or(InteropError::OutOfBounds)?;
    if actual_addr != expected_addr || actual_end > slot_end {
        return Err(InteropError::PointerIdentityMismatch);
    }
    Ok(actual_addr)
}

/// Construct and cross-validate a `up-binding-core` [`RegionDescriptor`] (the geometry contract
/// enforced by `MappedArena` and `AtomicMappedArena`) against a `up-wire-native` [`NativeLayout`]
/// and `up-core` [`CapacityProfile`].
///
/// # Errors
/// Returns [`InteropError`] on alignment mismatch, integer overflow, or invalid region geometry.
pub fn region_descriptor_for_native(
    slots: u32,
    layout: NativeLayout,
    profile: NativeProfile,
    cache_line: Option<PowerOfTwoAlign>,
) -> Result<RegionDescriptor, InteropError> {
    let payload_align =
        PowerOfTwoAlign::new(layout.alignment()).ok_or(InteropError::MisalignedView)?;
    let outer_u64 = layout.extent(profile.header_len()).outer_len();
    let outer_usize = u64_to_usize(outer_u64).ok_or(InteropError::OutOfBounds)?;
    let outer_u32 = usize_to_u32(outer_usize).ok_or(InteropError::OutOfBounds)?;

    let descriptor = match cache_line {
        Some(line) => RegionDescriptor::try_dma_aligned(slots, outer_usize, payload_align, line)?,
        None => RegionDescriptor::try_local_aligned(slots, outer_usize, payload_align)?,
    };
    descriptor.validate_geometry()?;

    let stride_u32 = usize_to_u32(descriptor.stride).ok_or(InteropError::OutOfBounds)?;
    let capacity = CapacityProfile {
        token: 0,
        trace: 0,
        slots,
        slot_bytes: stride_u32.max(outer_u32),
        listeners: 1,
        waiters: 1,
        stack_bytes: 2048,
    };
    if !capacity.fits_on(TargetProfile::HOST) {
        return Err(InteropError::AbiMismatch);
    }
    Ok(descriptor)
}

/// Verify that `up-binding-core`'s [`FrameLayout`] and `up-wire-native`'s [`NativeWire`] agree
/// on aligned payload placement inside a physical slot at runtime address `slot_base`.
///
/// # Errors
/// Returns [`InteropError`] if layout computation or alignment verification fails.
pub fn verify_frame_layout_agrees(
    route_setup: &RouteSetup,
    wire: &NativeWire,
    slot_base: usize,
    slot_len: usize,
    metadata_len: usize,
) -> Result<FrameLayout, InteropError> {
    let outer_usize = u64_to_usize(
        wire.layout()
            .extent(wire.profile().header_len())
            .outer_len(),
    )
    .ok_or(InteropError::OutOfBounds)?;
    let opened = FrameLayout::open(
        route_setup,
        slot_base,
        slot_len,
        0,
        metadata_len,
        Some(outer_usize),
    )?;
    let verified =
        FrameLayout::verify_received(route_setup, slot_base, slot_len, opened.extents())?;
    if verified != opened {
        return Err(InteropError::AbiMismatch);
    }
    let payload_addr = slot_base
        .checked_add(verified.payload_offset())
        .ok_or(InteropError::OutOfBounds)?;
    let align =
        PowerOfTwoAlign::new(wire.layout().alignment()).ok_or(InteropError::MisalignedView)?;
    if !align.sum_is_aligned_u64(usize_to_u64(payload_addr), 0) {
        return Err(InteropError::MisalignedView);
    }
    let outer_u32 = usize_to_u32(outer_usize).ok_or(InteropError::OutOfBounds)?;
    // Verify `NativeWire::value_identity` agrees on the exact computed runtime payload address.
    let probe_frame = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: payload_addr,
            payload_align: wire.layout().alignment(),
            extent: outer_u32,
            initialized_len: outer_u32,
            generation: 1,
            access_class: LoanAccessClass::Held,
        },
        usize_to_u64(outer_usize),
        PayloadPresence::Present,
        wire.encoding_id(),
        Some(WriterEvidence {
            fingerprint: TelemetryRecord::FINGERPRINT,
            generation: TelemetryRecord::GENERATION,
            selector: None,
        }),
    )?;
    wire.value_identity(&probe_frame)?;
    Ok(verified)
}

/// Cross-check a `up-wire-native` [`NativeLayout`] against a `up-core` [`NativeAbiDescriptor`],
/// explicit `endian`, and slot/route alignment ceilings.
///
/// # Errors
/// Returns [`InteropError::AbiMismatch`] if any invariant diverges.
pub fn verify_abi_agreement(
    layout: NativeLayout,
    descriptor: &NativeAbiDescriptor,
    slot_len: u64,
    slot_align: PowerOfTwoAlign,
    route_align: PowerOfTwoAlign,
    expected_endian: Endian,
) -> Result<(), InteropError> {
    if descriptor.size_bytes != layout.size()
        || descriptor.align.bytes() != layout.alignment()
        || descriptor.endian != expected_endian
    {
        return Err(InteropError::AbiMismatch);
    }
    if !descriptor.admits_on(TargetProfile::HOST, slot_len, slot_align, route_align) {
        return Err(InteropError::AbiMismatch);
    }
    Ok(())
}
