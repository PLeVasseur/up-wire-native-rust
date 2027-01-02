// SPDX-License-Identifier: Apache-2.0
//! Bare-metal probe for layout, arrival, view, copy_plan, lease, protected Profile 1 lease
//! issuance, and profile operations. Each non-inlined audit group has a separate stack report.
//! Inlining can eliminate individual symbols. Executed only under emulation (QEMU_EMULATED_ONLY).

use core::hint::black_box;
use up_core::{LeaseEvidence, LoanAccessClass, UStatusCode};
use up_wire_e2e::{
    DataId, E2eProfile1, Incarnation, OriginKind, ReplyDescriptor, ReplyExpectation, ReplyOutcome,
    SequenceCounter, SequenceStamp,
};
use up_wire_native::*;

#[repr(align(64))]
struct Aligned<const N: usize>([u8; N]);

const SENDER_A: DataId = DataId::new(0xd10b_aa8f);
const CLIENT_ID: DataId = DataId::new(0x0011_2233);
const DECLARED: [DataId; 1] = [SENDER_A];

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
impl Seen for PendingArrival<'_, '_> {
    #[inline(always)]
    fn seen(self) -> u64 {
        self.extent().seen() ^ u64::from(self.is_screened())
    }
}
impl Seen for AdmittedArrival<'_, '_> {
    #[inline(always)]
    fn seen(self) -> u64 {
        (self.image_len() as u64)
            ^ self.branch().seen()
            ^ self.key().seen()
            ^ self.layout().seen()
            ^ self.profile().seen()
            ^ u64::from(self.header_len())
            ^ u64::from(self.is_screened())
            ^ u64::from(self.plain_image().is_some())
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
        self.base() ^ self.capacity() ^ self.payload_len() ^ u64::from(self.encoding_id())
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

fn frame_for(buf: &[u8], len: u64, align: u32, enc: u16, fp: u64) -> Option<ArrivalFrame> {
    let cap = u32::try_from(buf.len()).ok()?;
    let init = u32::try_from(len).ok()?.min(cap);
    ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: buf.as_ptr().addr(),
            payload_align: align,
            extent: cap,
            initialized_len: init,
            generation: black_box(1),
            access_class: LoanAccessClass::Held,
        },
        len,
        PayloadPresence::Present,
        enc,
        Some(WriterEvidence {
            fingerprint: fp,
            generation: 1,
            selector: None,
        }),
    )
    .ok()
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
fn audit_layout(size: u32, align: u32, header: u32, spans: &[FieldSpan], fp: u64, image: &[u8]) {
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
    let route_spans = [FieldSpan { offset: 0, size }];
    let request = WireSetup {
        route: NativeProfile::Response,
        ceiling,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching.clone(),
            declaration: DeclarationCheck::Flattened.clone(),
            spans: Some(&route_spans),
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
        declared_senders: &DECLARED,
    };
    let request = request.clone();
    match NativeWire::setup(&request) {
        Ok(wire) => {
            let wire = wire.clone();
            let Some(arrival) = frame_for(image, image.len() as u64, align, 0xf001, fp) else {
                return;
            };
            let arrival = arrival.clone();
            see(wire.layout());
            see(wire.profile());
            see(wire.ceiling());
            see(wire.encoding_id());
            see(wire.access());
            see(wire.covered_spans().len());
            see(wire.declared_senders().len());
            see(wire.is_declared_sender(SENDER_A));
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
            if let Some(evidence) = arrival.writer() {
                see(wire.matches_writer(&evidence.clone()));
            }
        }
        Err(error) => {
            see(error == NativeWireError::Layout);
        }
    }
}

#[inline(never)]
fn audit_view(size: u32, header: u32, image: &[u8], dest: &[u8]) {
    let Ok(layout) = NativeLayout::new(size, 8) else {
        return;
    };
    let Some(arrival) = frame_for(image, image.len() as u64, 8, 0xf001, 0) else {
        return;
    };
    let copy = CopyPreparation {
        destination: dest.as_ptr().addr() as u64,
        capacity: dest.len() as u64,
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
            spans: None,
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
        declared_senders: &[],
    };
    let Ok(wire) = NativeWire::setup(&request) else {
        return;
    };
    let Some(arrival) = frame_for(value_image, value_image.len() as u64, 8, 0xf001, 7) else {
        return;
    };
    let gate = ScreenCheck::plain(wait).clone();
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
    see(key == StorageKey::for_frame(&arrival, &wire.access()));
    see(owner == owner.release(ReturnTiming::Later.clone()));
    see(lease.layout());
    see(lease.header_len());
    let released = lease.release(ReturnTiming::Immediate);
    see(released.owner());
    let path = TransmitPath::Forwarding {
        address: value_image.as_ptr().addr() as u64,
        alignment: limit,
        mechanism: CopyMechanism::RaceFree,
    }
    .clone();
    see(path.forwarding_ok(&layout, 32));
    let granted = TransmitState::Pending.grant(&wire, path);
    see(granted);
    if let Ok(granted) = granted {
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

#[inline(always)]
fn copy_bytes(dst: &mut [u8], offset: usize, src: &[u8]) {
    let mut i = 0usize;
    while let Some(&b) = src.get(i) {
        if let Some(slot) = dst.get_mut(offset.saturating_add(i)) {
            *slot = b;
        }
        i = i.saturating_add(1);
    }
}

#[inline(never)]
fn audit_protected(route_sel: u8, counter: u64) {
    let Ok(layout) = NativeLayout::new(16, 8) else {
        return;
    };
    let spans = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan {
            offset: 12,
            size: 4,
        },
    ];
    let route = match route_sel {
        0 => NativeProfile::Topic,
        1 => NativeProfile::Request,
        _ => NativeProfile::Response,
    };
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans: Some(&spans),
        },
        encoding: EncodingEvidence {
            encoding_id: 0xf001,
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
        declared_senders: &DECLARED,
    };
    let Ok(wire) = NativeWire::setup(&setup) else {
        return;
    };
    let Ok(cnt) = SequenceCounter::new(counter) else {
        return;
    };
    let Ok(inc) = Incarnation::new(1) else {
        return;
    };
    let stamp = SequenceStamp::new(cnt, inc);
    let mut buf = Aligned([0u8; 64]);
    let hdr_len = wire.profile().header_len() as usize;
    let outer_len = hdr_len.saturating_add(16);
    copy_bytes(&mut buf.0, hdr_len, b"PROTECT1");
    copy_bytes(&mut buf.0, hdr_len.saturating_add(12), b"END!");
    let Some(body) = buf.0.get(hdr_len..outer_len) else {
        return;
    };
    let mut hdr_copy = [0u8; 48];
    let sealed_len = match route {
        NativeProfile::Topic => {
            if let Ok(hdr) = E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                SENDER_A,
                stamp,
                body,
                wire.covered_spans(),
            ) {
                copy_bytes(&mut hdr_copy, 0, hdr.as_bytes());
                hdr.as_bytes().len()
            } else {
                0
            }
        }
        NativeProfile::Request => {
            if let Ok(hdr) = E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                SENDER_A,
                stamp,
                body,
                wire.covered_spans(),
            ) {
                copy_bytes(&mut hdr_copy, 0, hdr.as_bytes());
                hdr.as_bytes().len()
            } else {
                0
            }
        }
        NativeProfile::Response => {
            if let Ok(hdr) = E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: SENDER_A,
                    client_id: CLIENT_ID,
                    sent_stamp: stamp,
                    outcome: ReplyOutcome::Value,
                },
                body,
                wire.covered_spans(),
            ) {
                copy_bytes(&mut hdr_copy, 0, hdr.as_bytes());
                hdr.as_bytes().len()
            } else {
                0
            }
        }
        NativeProfile::Plain => 0,
    };
    if sealed_len != hdr_len {
        return;
    }
    if let Some(src_hdr) = hdr_copy.get(..sealed_len) {
        copy_bytes(&mut buf.0, 0, src_hdr);
    }
    let Some(slice) = buf.0.get(..outer_len) else {
        return;
    };
    let Some(arrival) = frame_for(slice, outer_len as u64, 8, 0xf001, 7) else {
        return;
    };
    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    let tenure = CallTenure {
        method: 1,
        request_id: 2,
        generation: 3,
    };
    let check = if route == NativeProfile::Response {
        let call = PendingCall {
            tenure,
            route_method: 1,
            state: CallState::Open,
            deadline: 100,
            reply: ReplyExpectation {
                client_id: CLIENT_ID,
                sent_stamp: stamp,
                outer_commstatus: UStatusCode::OK,
            },
        };
        see(call.correlates(tenure));
        ScreenCheck::response(
            WaitPolicy::Bounded {
                operation: timely,
                ttl: Some(timely),
            },
            SENDER_A,
            ResponseScreen {
                call,
                observed: tenure,
                response_created: Some(40),
                response_ttl: Some(100),
            },
        )
    } else {
        ScreenCheck::ingress(WaitPolicy::Idle, SENDER_A)
    };
    let Ok(screened) = wire.screen(&arrival, &check) else {
        return;
    };
    let Ok(admitted) = screened.preflight(slice) else {
        return;
    };
    see(admitted.plain_image().is_none());
    match NativeLease::issue_protected(admitted) {
        Ok(lease) => {
            see(lease.owner());
            see(lease.key());
            see(lease.layout());
            see(lease.header_len());
            see(lease.span_count());
            see(lease.span(0).map(|s| s.len()));
            see(lease.verified().span_count());
            see(lease.release(ReturnTiming::Immediate).owner());
        }
        Err(err) => see(Err::<(), BorrowError>(err)),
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
pub fn up_audit_entry() {
    let header_buf = Aligned([0u8; 48]);
    let value_buf = Aligned([0u8; 56]);
    let copy_buf = Aligned([0u8; 64]);
    let header_image: &[u8] = black_box(&header_buf.0);
    let value_image: &[u8] = black_box(&value_buf.0);
    let copy_dest: &[u8] = black_box(&copy_buf.0);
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
        value_image,
    );
    audit_view(black_box(8), black_box(48), value_image, copy_dest);
    audit_copy_plan(black_box(56), black_box(1));
    audit_lease(
        black_box(56),
        black_box(8),
        black_box(3),
        value_image,
        header_image,
        black_box(2),
    );
    audit_protected(black_box(0), black_box(1));
    audit_protected(black_box(1), black_box(2));
    audit_protected(black_box(2), black_box(3));
    audit_profile(black_box(8), black_box(48), header_image, black_box(3));
}
