// SPDX-License-Identifier: Apache-2.0
//! Bare-metal probe for layout, arrival, view, copy_plan, lease and profile. It exercises the
//! 134 A01 operations (83 functions, 43 extracted Clone impls and 8 extracted PartialEq impls)
//! and four cold clones (WireSetup, NativeWire, ArrivalFrame and ScreenCheck), for 47 clones in
//! total. Cold Debug, Display, Error, Hash, Ord, PartialOrd and 44 non-extracted PartialEq impls
//! are outside this probe. Inlining can eliminate individual symbols.
//! Each non-inlined audit group has a separate stack report. The lease fixture exercises
//! issue_plain, write_once, transmit, abandon and header staging on their successful paths.

use core::hint::black_box;
use up_wire_native::*;

/// A scalar view of an observed result, so the probe escapes only integers (never an aggregate
/// with padding) through `black_box`.
trait Seen {
    fn seen(self) -> u64;
}

#[inline(always)]
fn see<T: Seen>(x: T) {
    black_box(x.seen());
}

impl Seen for bool {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self)
    }
}
impl Seen for u8 {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self)
    }
}
impl Seen for u16 {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self)
    }
}
impl Seen for u32 {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self)
    }
}
impl Seen for u64 {
    #[inline(always)]
    fn seen(self) -> u64 {
        self
    }
}
impl Seen for usize {
    #[inline(always)]
    fn seen(self) -> u64 {
        self as u64
    }
}
impl<T: Seen> Seen for Option<T> {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            Some(x) => x.seen().wrapping_add(1),
            None => 0,
        }
    }
}
impl<T: Seen> Seen for Result<T, NativeWireError> {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            Ok(x) => x.seen(),
            Err(e) => e.clone().seen() | 0x100,
        }
    }
}
impl<T: Seen> Seen for Result<T, TransmitError> {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            Ok(x) => x.seen(),
            Err(e) => u64::from(matches!(e.clone(), TransmitError::WrongPhase)) | 0x200,
        }
    }
}
impl<T: Seen> Seen for Result<T, BorrowError> {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            Ok(x) => x.seen(),
            Err(e) => u64::from(matches!(e.clone(), BorrowError::Unprotected)) | 0x400,
        }
    }
}
impl Seen for PendingArrival<'_> {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.extent().seen() ^ u64::from(self.is_screened())
    }
}
impl Seen for AdmittedArrival<'_> {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.image().len() as u64
            ^ self.branch().seen()
            ^ self.key().seen()
            ^ self.layout().seen()
            ^ self.profile().seen()
            ^ u64::from(self.header_len())
            ^ u64::from(self.is_screened())
    }
}
impl Seen for ExtentCeiling {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self.octets())
    }
}
impl<A: Seen, B: Seen> Seen for (A, B) {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.0.seen() ^ self.1.seen().rotate_left(8)
    }
}
impl Seen for () {
    #[inline(always)]
    fn seen(self) -> u64 {
        1
    }
}
impl Seen for NativeWireError {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self == NativeWireError::Layout)
            | (u64::from(self == NativeWireError::Writer) << 1)
            | (u64::from(self == NativeWireError::Storage) << 2)
    }
}
impl Seen for NativeLayout {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self.size()) ^ (u64::from(self.alignment()) << 32)
    }
}
impl Seen for NativeProfile {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self.header_len())
    }
}
impl Seen for AccessPath {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            AccessPath::Direct(p) => u64::from(p.is_eligible()),
            AccessPath::PrivateCopy(c) => c.destination ^ c.capacity,
        }
    }
}
impl Seen for AdmittedExtent {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self == AdmittedExtent::Value)
            | (u64::from(self == AdmittedExtent::EqualExtent) << 1)
    }
}
impl Seen for AccessBranch {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self == AccessBranch::Value)
    }
}
impl Seen for StorageKey {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.base() ^ self.generation().rotate_left(16) ^ self.backing().rotate_left(32)
    }
}
impl Seen for WaitProgress {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self.is_failed()) | (u64::from(self == WaitProgress::Success) << 1)
    }
}
impl Seen for ReturnStatus {
    #[inline(always)]
    fn seen(self) -> u64 {
        u64::from(self == ReturnStatus::Held) | (u64::from(self == ReturnStatus::Returned) << 1)
    }
}
impl Seen for SharingMode {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            SharingMode::OneWay => 1,
            SharingMode::Bilateral => 2,
        }
    }
}
impl Seen for PayloadPresence {
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            PayloadPresence::Present => 1,
            PayloadPresence::Absent => 2,
        }
    }
}
impl Seen for ArrivalFrame {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.base ^ self.capacity ^ self.payload_len ^ u64::from(self.encoding_id)
    }
}
impl Seen for TransmitState {
    /// Two arms only: a wider `match` lowers to a jump table (an indirect branch) on Arm.
    #[inline(always)]
    fn seen(self) -> u64 {
        match self {
            TransmitState::Sent { copies } => u64::from(copies) | 0x100,
            _ => 1,
        }
    }
}

fn frame(base: u64, len: u64, fp: u64) -> ArrivalFrame {
    ArrivalFrame {
        base,
        capacity: black_box(len),
        initialized: black_box(len),
        generation: black_box(1),
        payload_len: len,
        presence: PayloadPresence::Present,
        exclusion: WriterExclusion::Exclusive,
        encoding_id: black_box(0xf001),
        writer: Some(WriterEvidence {
            fingerprint: fp,
            generation: 1,
            selector: None,
        }),
    }
}

fn peer(level: u32) -> PeerCompatibility {
    PeerCompatibility {
        writer_level: Some(level),
        reader_level: 1,
        sharing: SharingMode::Bilateral,
        service_level: 1,
    }
}

#[inline(never)]
fn audit_layout(
    size: u32,
    align: u32,
    header: u32,
    spans: &[FieldSpan],
    fp: u64,
    base: u64,
    image: &[u8],
) {
    let Ok(layout) = NativeLayout::new(size, align) else {
        return;
    };
    let extent = layout.extent(header).clone();
    see(ScalarKind::F32.clone().width());
    see(layout.size());
    see(layout.alignment());
    see(layout.value_offset(header));
    see(extent.value_offset());
    see(extent.outer_len());
    see(extent.exceeds_ceiling(ExtentCeiling::V1));
    see(layout.spans_ordered(spans));
    if let Some(span) = spans.first() {
        let copied = span.clone();
        see(copied.offset);
        see(copied.size);
    }
    let layout_copy = layout.clone();
    let alt_layout = match NativeLayout::new(black_box(size.wrapping_add(1)), align) {
        Ok(other) => other,
        Err(_) => layout_copy,
    };
    see(layout == alt_layout);
    see(extent == layout.extent(header.wrapping_add(1)));
    let service = CopyService {
        reader_level: 1,
        service_level: 1,
    };
    let fallback = ExtentCeiling::new(size);
    see(fallback);
    let ceiling = match ExtentCeiling::try_from_u64(fp.wrapping_add(8185)) {
        Ok(ceiling) => ceiling.clone(),
        Err(_) => fallback,
    };
    see(ceiling);
    see(extent.exceeds_ceiling(ceiling));
    let request = WireSetup {
        route: NativeProfile::Response,
        ceiling: ceiling,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching.clone(),
            declaration: DeclarationCheck::Flattened.clone(),
            release: ReleaseCheck::Complete.clone(),
        }
        .clone(),
        encoding: EncodingEvidence {
            encoding_id: black_box(0xf001),
            registry: RegistryState::Registered(0xf001).clone(),
        }
        .clone(),
        access: AccessEvidence {
            path: AccessPath::Direct(peer(size)).clone(),
            copy_service: Some(service.clone()),
        }
        .clone(),
        writer: WriterRequirement {
            fingerprint: fp,
            generation: 1,
            selector: None,
        }
        .clone(),
    };
    let request = request.clone();
    match NativeWire::setup(&request) {
        Ok(wire) => {
            let wire = wire.clone();
            let arrival = frame(base, image.len() as u64, fp).clone();
            see(wire.layout());
            see(wire.profile());
            see(wire.ceiling());
            see(wire.encoding_id());
            see(wire.access());
            see(wire.value_identity(&arrival));
            if let Ok(pending) = wire.precopy(&arrival) {
                see(pending.extent());
                match pending.postcopy(image.get(1..).unwrap_or(&[])) {
                    Err((retry, why)) => {
                        see(why);
                        see(retry.postcopy(image).map_err(|(_, why)| why));
                    }
                    Ok(arrival) => see(arrival),
                }
            }
            see(wire.preflight(&arrival, image));
            if let Some(evidence) = arrival.writer {
                see(wire.matches_writer(&evidence.clone()));
            }
        }
        Err(error) => {
            see(error == NativeWireError::Layout);
        }
    }
}

#[inline(never)]
fn audit_view(size: u32, header: u32, base: u64, len: u64, dest: u64, cap: u64) {
    let Ok(layout) = NativeLayout::new(size, 8) else {
        return;
    };
    let arrival = frame(base, len, 0);
    let copy = CopyPreparation {
        destination: dest,
        capacity: cap,
        reservation: StorageReservation::Reserved.clone(),
        mechanism: CopyMechanism::RaceFree.clone(),
    }
    .clone();
    let service = Some(CopyService {
        reader_level: 2,
        service_level: 2,
    });
    let direct = DirectAccessCheck {
        peer: peer(size).clone(),
        exclusion: WriterExclusion::Shared.clone(),
    }
    .clone();
    let paths = [
        AccessPath::Direct(peer(size)),
        AccessPath::PrivateCopy(copy),
    ];
    for path in paths {
        see(path.is_eligible(&layout, header, service));
        see(path.permits(&layout, &arrival, service));
        see(path.judged_address(&arrival));
        see(StorageKey::for_frame(&arrival, &path));
    }
    see(peer(size).is_eligible());
    see(arrival.storage_ok());
    see(direct.permits());
    see(copy.is_eligible(&layout, header, service));
    see(copy.permits(&layout, &arrival, service));
    see(SharingMode::OneWay.clone());
    see(PayloadPresence::Absent.clone());
    see(arrival);
}

#[inline(never)]
fn audit_copy_plan(len: u64, which: u8) {
    let staged = match which {
        0 => Some(AdmittedExtent::Value),
        1 => Some(AdmittedExtent::EqualExtent),
        _ => None,
    };
    let plan = CopyPlan::record(staged, Some(len)).clone();
    see(plan.staged_header_bytes());
    see(plan.copied_payload_bytes());
}

#[inline(never)]
fn audit_lease(
    size: u32,
    base: u64,
    limit: u64,
    now: u64,
    value_image: &[u8],
    header_image: &[u8],
    signal: u8,
) {
    let Ok(layout) = NativeLayout::new(size, 8) else {
        return;
    };
    let bound = DeadlineBound {
        limit,
        observed: Some(now),
    }
    .clone();
    let wait = WaitPolicy::Bounded {
        operation: bound,
        ttl: Some(bound),
    }
    .clone();
    let signal = match signal {
        0 => WaitSignal::Accepted,
        1 => WaitSignal::Cancel,
        _ => WaitSignal::Wake.clone(),
    };
    let progress = wait.advance(signal).clone();
    see(bound.is_timely());
    see(wait.is_live());
    see(wait.wall_reading());
    see(progress.settle(&wait, WaitSignal::Shutdown));
    see(progress.settle_nested(&wait, WaitProgress::Expired));
    see(progress.is_failed());
    see(progress == wait.advance(WaitSignal::Cancel));
    see(NativeProfile::Response.event_ok(&wait));
    let request = WireSetup {
        route: black_box(NativeProfile::Plain).clone(),
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: ReleaseCheck::Complete,
        },
        encoding: EncodingEvidence {
            encoding_id: black_box(0xf001),
            registry: RegistryState::Registered(0xf001),
        },
        access: AccessEvidence {
            path: AccessPath::Direct(peer(4)),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 7,
            generation: 1,
            selector: None,
        },
    };
    let Ok(wire) = NativeWire::setup(&request) else {
        return;
    };
    let arrival = frame(base, value_image.len() as u64, 7);
    let gate = ScreenCheck {
        wait,
        sender: SenderMembership::Declared.clone(),
        call_tie: CallTieCheck::Matched.clone(),
        call_deadline: limit,
        response_created: Some(0),
        response_ttl: Some(limit),
    }
    .clone();
    if let Ok(screened_pre) = wire.screen(&arrival, &gate) {
        see(screened_pre.precopy());
    }
    let screened = wire.screen(&arrival, &gate);
    let Ok(screened) = screened else {
        see(screened.map(|_| ()));
        return;
    };
    let Ok(admitted) = screened.preflight(value_image) else {
        return;
    };
    let issued = NativeLease::issue_plain(admitted);
    let Ok(lease) = issued else {
        see(issued.map(|_| ()));
        return;
    };
    let key = lease.key().clone();
    let owner = lease.owner().clone();
    see(key.base());
    see(key.generation());
    see(key.backing());
    // Keep the second key independent even when for_frame is inlined.
    let mut other = arrival;
    other.generation = black_box(other.generation);
    see(key == StorageKey::for_frame(&other, &wire.access()));
    see(owner == owner.release(ReturnTiming::Later.clone()));
    see(lease.layout());
    see(lease.header_len());
    let released = lease.release(ReturnTiming::Immediate);
    see(released.owner());
    let path = TransmitPath::Forwarding {
        address: base,
        alignment: limit,
        mechanism: CopyMechanism::RaceFree,
    }
    .clone();
    see(path.forwarding_ok(&layout, 32));
    let granted = TransmitState::Pending.grant(&wire, path);
    see(granted);
    if let Ok(granted) = granted {
        // A 48-byte staging image is too short for the 56-byte Plain Value. Exercise the
        // TransmitError clone on refusal, then retry the unchanged grant.
        see(granted.write_once(&wire, header_image));
        let ready = granted.clone().write_once(&wire, value_image);
        see(ready);
        if let Ok(ready) = ready {
            see(ready.transmit());
            see(ready.abandon());
        }
    }
    if let Some(staged) = StagingBuffer::stage(header_image) {
        see(staged.image().len());
        see(staged.select_branch());
    }
}

#[inline(never)]
fn audit_profile(size: u32, n: u64, image: &[u8], which: u8) {
    let Ok(layout) = NativeLayout::new(size, 4) else {
        return;
    };
    let profile = match which {
        0 => NativeProfile::Plain,
        1 => NativeProfile::Topic,
        2 => NativeProfile::Request,
        _ => NativeProfile::Response,
    };
    let extent = profile.admitted_extent(&layout, n);
    let branch_res = profile.write_branch(image);
    see(profile.header_len());
    see(NativeProfile::is_supported_header(n));
    see(NativeProfile::select_response(n, image));
    see(profile.select(&layout, image));
    see(branch_res);
    if let Ok(branch) = branch_res {
        let branch = branch.clone();
        see(profile.write_extent(&layout, branch));
        see(branch == AccessBranch::Value);
    }
    see(extent.map(|x| (x.clone().branch(image), x == AdmittedExtent::Value)));
    see(VerifiedShape::ResponseValue.clone().exposes_value());
}

/// Harness entry: drive every audit group with opaque arguments.
pub fn uvh_audit_entry() {
    let header_image: &[u8] = black_box(&[0u8; 48]);
    let value_image: &[u8] = black_box(&[0u8; 56]);
    let spans_buf = [
        FieldSpan { offset: 0, size: 4 },
        FieldSpan { offset: 4, size: 4 },
    ];
    let spans: &[FieldSpan] = black_box(&spans_buf);
    audit_layout(
        black_box(8),
        black_box(8),
        black_box(48),
        spans,
        black_box(7),
        black_box(4096),
        value_image,
    );
    audit_view(
        black_box(8),
        black_box(48),
        black_box(4096),
        black_box(56),
        black_box(8192),
        black_box(16384),
    );
    audit_copy_plan(black_box(56), black_box(1));
    audit_lease(
        black_box(56),
        black_box(4096),
        black_box(8),
        black_box(3),
        value_image,
        header_image,
        black_box(2),
    );
    audit_profile(black_box(8), black_box(48), header_image, black_box(3));
}
