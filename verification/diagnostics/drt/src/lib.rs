// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for `up-wire-native`.
//!
//! Generates 760 deterministic randomized + adversarial boundary vectors across layout geometry,
//! route setup precedence & pre-shifted spans, `LeaseEvidence`-backed storage/access-path checks,
//! truncation/branch selection, deadline waits, full screen-to-lease pipelines (including live
//! address tie), single-use transmit storage, and Profile 1 protected native leases (`Topic`,
//! `Request`, `Response`), evaluates every vector through `up-wire-native`, and cross-checks
//! 100% verdict-for-verdict agreement against the compiled Lean 4 `up-wire-native-drt` oracle
//! (`UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_core::{LeaseEvidence, LoanAccessClass, RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    DataId, E2eError, E2eProfile1, Incarnation, OriginKind, RefusalKind, ReplyDescriptor,
    ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
};
use up_wire_native::{
    AccessBranch, AccessEvidence, AccessPath, AdmittedExtent, ArrivalFrame, BorrowError, CallState,
    CallTenure, CopyMechanism, CopyPlan, CopyPreparation, CopyService, DeadlineBound,
    DeclarationCheck, EncodingEvidence, ExtentCeiling, FieldSpan, LayoutAgreement, LayoutEvidence,
    NativeLayout, NativeLease, NativeProfile, NativeWire, NativeWireError, PayloadPresence,
    PeerCompatibility, PendingCall, RegistryState, ResponseScreen, ReturnStatus, ReturnTiming,
    ScalarKind, ScreenCheck, SharingMode, StagingBuffer, StorageKey, StorageReservation,
    TransmitPath, TransmitState, VerifiedShape, WaitPolicy, WaitProgress, WaitSignal, WireSetup,
    WriterEvidence, WriterRequirement,
};

/// Fixed seed (`"UPWIRENA"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5749_5245_4e41;

/// Minimum total vector count enforced by the DRT harness.
pub const TOTAL_VECTORS: usize = 760;

const POW2_ALIGNS: [u32; 9] = [1, 2, 4, 8, 16, 32, 64, 128, 4096];
const SENDER_A: DataId = DataId::new(0xd10b_aa8f);
const SENDER_B: DataId = DataId::new(0x2233_4455);
const UNDECLARED: DataId = DataId::new(0xdead_beef);
const CLIENT_ID: DataId = DataId::new(0x0011_2233);
const DECLARED_ONE: [DataId; 1] = [SENDER_A];
const DECLARED_TWO: [DataId; 2] = [SENDER_A, SENDER_B];

#[repr(align(64))]
struct AlignedBuf<const N: usize>([u8; N]);

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `geom_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-wire-native`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-wire-native` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-wire-native`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn range_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % (bound as u64)).unwrap_or_default()
    }

    fn pick_pow2(&mut self) -> u32 {
        let idx = self.range_usize(POW2_ALIGNS.len());
        POW2_ALIGNS.get(idx).copied().unwrap_or(8)
    }

    fn pick_interesting_u64(&mut self) -> u64 {
        match self.range_u64(10) {
            0 => 0,
            1 => 1,
            2 => 8,
            3 => 48,
            4 => 64,
            5 => 4096,
            6 => u64::from(u32::MAX),
            7 => u64::MAX - 64,
            8 => u64::MAX - 1,
            _ => u64::MAX,
        }
    }
}

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn opt_u64_in(v: Option<u64>) -> String {
    match v {
        None => "-".to_owned(),
        Some(n) => n.to_string(),
    }
}

fn opt_u64_out(v: Option<u64>) -> String {
    match v {
        None => "none".to_owned(),
        Some(n) => n.to_string(),
    }
}

fn copy_into(dst: &mut [u8], offset: usize, src: &[u8]) {
    for (idx, &byte) in src.iter().enumerate() {
        if let Some(slot) = dst.get_mut(offset.saturating_add(idx)) {
            *slot = byte;
        }
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn route_from_code(code: u8) -> NativeProfile {
    match code % 4 {
        0 => NativeProfile::Plain,
        1 => NativeProfile::Topic,
        2 => NativeProfile::Request,
        _ => NativeProfile::Response,
    }
}

fn atom_from_code(code: u8) -> ScalarKind {
    match code % 10 {
        0 => ScalarKind::U8,
        1 => ScalarKind::I8,
        2 => ScalarKind::U16,
        3 => ScalarKind::I16,
        4 => ScalarKind::U32,
        5 => ScalarKind::I32,
        6 => ScalarKind::F32,
        7 => ScalarKind::U64,
        8 => ScalarKind::I64,
        _ => ScalarKind::F64,
    }
}

fn signal_from_code(code: u8) -> WaitSignal {
    match code % 6 {
        0 => WaitSignal::Accepted,
        1 => WaitSignal::SendFailure,
        2 => WaitSignal::Cancel,
        3 => WaitSignal::Wake,
        4 => WaitSignal::PeerLoss,
        _ => WaitSignal::Shutdown,
    }
}

fn progress_from_code(code: u8) -> WaitProgress {
    match code % 6 {
        0 => WaitProgress::Pending,
        1 => WaitProgress::Success,
        2 => WaitProgress::Failed,
        3 => WaitProgress::Expired,
        4 => WaitProgress::Cancelled,
        _ => WaitProgress::ReportedLoss,
    }
}

fn owner_from_code(code: u8) -> ReturnStatus {
    match code % 3 {
        0 => ReturnStatus::Held,
        1 => ReturnStatus::Deferred,
        _ => ReturnStatus::Returned,
    }
}

fn shape_from_code(code: u8) -> VerifiedShape {
    match code % 7 {
        0 => VerifiedShape::PlainValue,
        1 => VerifiedShape::TopicValue,
        2 => VerifiedShape::RequestValue,
        3 => VerifiedShape::ResponseValue,
        4 => VerifiedShape::Failed,
        5 => VerifiedShape::FinalControl,
        _ => VerifiedShape::AdvisoryControl,
    }
}

fn wire_err_str(e: NativeWireError) -> &'static str {
    match e {
        NativeWireError::Header => "header",
        NativeWireError::Layout => "layout",
        NativeWireError::Identifier => "identifier",
        NativeWireError::Extent => "extent",
        NativeWireError::Spans => "spans",
        NativeWireError::Path => "path",
        NativeWireError::MissingPayload => "missing_payload",
        NativeWireError::Encoding => "encoding",
        NativeWireError::Storage => "storage",
        NativeWireError::Length => "length",
        NativeWireError::Writer => "writer",
    }
}

fn borrow_err_str(e: BorrowError) -> &'static str {
    match e {
        BorrowError::Tie => "tie",
        BorrowError::Membership => "membership",
        BorrowError::Clock => "clock",
        BorrowError::Deadline => "deadline",
        BorrowError::ResponseAge => "response_age",
        BorrowError::Operation => "operation",
        BorrowError::Unprotected => "unprotected",
        BorrowError::Unscreened => "unscreened",
        BorrowError::ProtectedProfile => "protected_profile",
        BorrowError::PlainProfile => "plain_profile",
        BorrowError::Wire(E2eError::Corrupt) => "wire_corrupt",
        BorrowError::Wire(E2eError::UndeclaredId) => "wire_undeclared_id",
        BorrowError::Wire(E2eError::IdentityMismatch) => "wire_identity_mismatch",
        BorrowError::Wire(_) => "wire_other",
        BorrowError::Misaddressed => "misaddressed",
        BorrowError::Stale => "stale",
        BorrowError::WrongCall => "wrong_call",
        BorrowError::OuterStatus => "outer_status",
        BorrowError::NonValueResponse(ReplyOutcome::Failed(_)) => "non_value_failed",
        BorrowError::NonValueResponse(ReplyOutcome::FinalRefusal(_)) => "non_value_final",
        BorrowError::NonValueResponse(ReplyOutcome::AdvisoryRefusal(_)) => "non_value_advisory",
        BorrowError::NonValueResponse(ReplyOutcome::Value) => "non_value_value",
    }
}

fn admitted_str(x: AdmittedExtent) -> &'static str {
    match x {
        AdmittedExtent::Value => "value",
        AdmittedExtent::HeaderOnly => "header",
        AdmittedExtent::EqualExtent => "tie",
    }
}

fn branch_str(b: AccessBranch) -> &'static str {
    match b {
        AccessBranch::Value => "value",
        AccessBranch::HeaderOnly => "header_only",
    }
}

fn progress_str(p: WaitProgress) -> &'static str {
    match p {
        WaitProgress::Pending => "pending",
        WaitProgress::Success => "success",
        WaitProgress::Failed => "failed",
        WaitProgress::Expired => "expired",
        WaitProgress::Cancelled => "cancelled",
        WaitProgress::ReportedLoss => "reported_loss",
    }
}

fn owner_str(o: ReturnStatus) -> &'static str {
    match o {
        ReturnStatus::Held => "held",
        ReturnStatus::Deferred => "deferred",
        ReturnStatus::Returned => "returned",
    }
}

#[derive(Debug, Clone, Copy)]
struct FrameFields {
    len: usize,
    b4: u32,
    b28: u8,
    b29: u8,
    b30: u16,
    b32: u8,
    b33: u8,
    b39: u8,
}

fn write_frame_fields(out: &mut [u8], f: FrameFields) {
    out.fill(0);
    let b4_be = f.b4.to_be_bytes();
    for (offset, byte) in b4_be.iter().enumerate() {
        if let Some(slot) = out.get_mut(4 + offset) {
            *slot = *byte;
        }
    }
    if let Some(slot) = out.get_mut(28) {
        *slot = f.b28;
    }
    if let Some(slot) = out.get_mut(29) {
        *slot = f.b29;
    }
    let b30_be = f.b30.to_be_bytes();
    if let Some(slot) = out.get_mut(30) {
        *slot = b30_be[0];
    }
    if let Some(slot) = out.get_mut(31) {
        *slot = b30_be[1];
    }
    if let Some(slot) = out.get_mut(32) {
        *slot = f.b32;
    }
    if let Some(slot) = out.get_mut(33) {
        *slot = f.b33;
    }
    if let Some(slot) = out.get_mut(39) {
        *slot = f.b39;
    }
}

fn mk_frame_bytes(f: FrameFields) -> Vec<u8> {
    let mut out = vec![0u8; f.len];
    write_frame_fields(&mut out, f);
    out
}

#[derive(Debug, Clone, Copy)]
struct PathSpec {
    kind: u8,
    p1: u64,
    p2: u64,
    p3: u64,
    p4: u64,
    p5: u64,
    svc: Option<CopyService>,
}

impl PathSpec {
    fn to_rust(self) -> (AccessPath, Option<CopyService>) {
        if self.kind == 0 {
            let writer_level = if self.p1 != 0 {
                u32::try_from(self.p2).ok()
            } else {
                None
            };
            let reader_level = u32::try_from(self.p3).unwrap_or(0);
            let sharing = if self.p4 != 0 {
                SharingMode::Bilateral
            } else {
                SharingMode::OneWay
            };
            let service_level = u32::try_from(self.p5).unwrap_or(0);
            (
                AccessPath::Direct(PeerCompatibility {
                    writer_level,
                    reader_level,
                    sharing,
                    service_level,
                }),
                self.svc,
            )
        } else {
            let reservation = if self.p3 != 0 {
                StorageReservation::Reserved
            } else {
                StorageReservation::Unreserved
            };
            let mechanism = if self.p4 != 0 {
                CopyMechanism::RaceFree
            } else {
                CopyMechanism::Racing
            };
            (
                AccessPath::PrivateCopy(CopyPreparation {
                    destination: self.p1,
                    capacity: self.p2,
                    reservation,
                    mechanism,
                }),
                self.svc,
            )
        }
    }

    fn encode(self) -> String {
        let (has_svc, svc_r, svc_s) = match self.svc {
            None => (0u8, 0u32, 0u32),
            Some(s) => (1u8, s.reader_level, s.service_level),
        };
        format!(
            "{} {} {} {} {} {} {} {} {}",
            self.kind, self.p1, self.p2, self.p3, self.p4, self.p5, has_svc, svc_r, svc_s
        )
    }
}

#[derive(Debug, Clone, Copy)]
struct WaitSpec {
    kind: u8,
    op_lim: u64,
    op_obs: Option<u64>,
    has_ttl: bool,
    ttl_lim: u64,
    ttl_obs: Option<u64>,
}

impl WaitSpec {
    fn to_rust(self) -> WaitPolicy {
        if self.kind == 0 {
            WaitPolicy::Idle
        } else {
            WaitPolicy::Bounded {
                operation: DeadlineBound {
                    limit: self.op_lim,
                    observed: self.op_obs,
                },
                ttl: if self.has_ttl {
                    Some(DeadlineBound {
                        limit: self.ttl_lim,
                        observed: self.ttl_obs,
                    })
                } else {
                    None
                },
            }
        }
    }

    fn encode(self) -> String {
        format!(
            "{} {} {} {} {} {}",
            self.kind,
            self.op_lim,
            opt_u64_in(self.op_obs),
            b_str(self.has_ttl),
            self.ttl_lim,
            opt_u64_in(self.ttl_obs)
        )
    }
}

fn eval_geom_case(
    id: String,
    atom_code: u8,
    size: u32,
    align: u32,
    hdr: u32,
    ceil_u64: u64,
    spans: &[FieldSpan],
) -> DrtCase {
    let mut input = format!(
        "geom {id} {} {size} {align} {hdr} {ceil_u64} {}",
        atom_code % 10,
        spans.len()
    );
    for sp in spans {
        let _ = write!(input, " {} {}", sp.offset, sp.size);
    }

    let atom = atom_from_code(atom_code);
    let w = atom.width();
    let sup = NativeProfile::is_supported_header(u64::from(hdr));
    let ceil_res = ExtentCeiling::try_from_u64(ceil_u64);
    let ceil_ok = ceil_res.is_ok();

    let rust_verdict = match NativeLayout::new(size, align) {
        Err(_) => format!("geom {id} {w} {} {} err_layout", b_str(sup), b_str(ceil_ok)),
        Ok(lay) => {
            let off = lay.value_offset(hdr);
            let ext = lay.extent(hdr);
            let outer = ext.outer_len();
            let exc = match ceil_res {
                Ok(c) => b_str(ext.exceeds_ceiling(c)),
                Err(_) => "na",
            };
            let ord = lay.spans_ordered(spans);
            format!(
                "geom {id} {w} {} {} ok {off} {outer} {exc} {}",
                b_str(sup),
                b_str(ceil_ok),
                b_str(ord)
            )
        }
    };

    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn generate_geom_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut cases = Vec::with_capacity(100);
    let boundaries: [(u8, u32, u32, u32, u64, Vec<FieldSpan>); 25] = [
        (0, 0, 0, 0, 8192, vec![]),
        (1, 8, 3, 32, 8192, vec![FieldSpan { offset: 0, size: 8 }]),
        (2, 16, 6, 48, 8192, vec![]),
        (3, 0, 1, 0, 0, vec![]),
        (4, 0, 8, 48, 48, vec![]),
        (5, 0, 16, 48, 48, vec![]),
        (6, 0, 32, 48, 63, vec![]),
        (
            7,
            8144,
            8,
            48,
            8192,
            vec![FieldSpan {
                offset: 0,
                size: 8144,
            }],
        ),
        (
            8,
            8145,
            8,
            48,
            8192,
            vec![FieldSpan {
                offset: 0,
                size: 8145,
            }],
        ),
        (
            9,
            8160,
            16,
            32,
            8192,
            vec![
                FieldSpan {
                    offset: 0,
                    size: 4000,
                },
                FieldSpan {
                    offset: 4001,
                    size: 4159,
                },
            ],
        ),
        (0, 8161, 16, 32, 8192, vec![]),
        (4, u32::MAX, 1 << 31, u32::MAX, u64::from(u32::MAX), vec![]),
        (
            7,
            u32::MAX,
            1 << 31,
            (1 << 31) + 1,
            u64::from(u32::MAX) + 1,
            vec![],
        ),
        (9, 64, u32::MAX, 48, u64::MAX, vec![]),
        (
            2,
            16,
            8,
            31,
            8192,
            vec![
                FieldSpan { offset: 0, size: 4 },
                FieldSpan { offset: 4, size: 4 },
            ],
        ),
        (
            3,
            16,
            8,
            33,
            8192,
            vec![
                FieldSpan { offset: 0, size: 4 },
                FieldSpan { offset: 5, size: 4 },
            ],
        ),
        (5, 16, 8, 47, 8192, vec![FieldSpan { offset: 0, size: 0 }]),
        (
            6,
            16,
            8,
            49,
            8192,
            vec![
                FieldSpan { offset: 4, size: 4 },
                FieldSpan { offset: 0, size: 2 },
            ],
        ),
        (
            7,
            16,
            8,
            48,
            8192,
            vec![FieldSpan {
                offset: 12,
                size: 5,
            }],
        ),
        (
            8,
            16,
            8,
            48,
            8192,
            vec![FieldSpan {
                offset: u32::MAX,
                size: 1,
            }],
        ),
        (
            9,
            16,
            8,
            48,
            8192,
            vec![
                FieldSpan { offset: 1, size: 3 },
                FieldSpan { offset: 5, size: 2 },
                FieldSpan { offset: 8, size: 8 },
            ],
        ),
        (
            0,
            32,
            4,
            32,
            8192,
            vec![
                FieldSpan { offset: 0, size: 8 },
                FieldSpan { offset: 7, size: 4 },
            ],
        ),
        (1, 0, 4096, 1, 8192, vec![]),
        (
            2,
            4096,
            4096,
            48,
            8192,
            vec![FieldSpan {
                offset: 0,
                size: 4096,
            }],
        ),
        (
            3,
            4097,
            4096,
            48,
            8192,
            vec![FieldSpan {
                offset: 0,
                size: 4097,
            }],
        ),
    ];

    for (idx, (atom, size, align, hdr, ceil, spans)) in boundaries.into_iter().enumerate() {
        cases.push(eval_geom_case(
            format!("geom_{idx:03}"),
            atom,
            size,
            align,
            hdr,
            ceil,
            &spans,
        ));
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let atom = (rng.next_u64() % 10) as u8;
        let align = if rng.range_u64(5) == 0 {
            match rng.range_u64(5) {
                0 => 0,
                1 => 3,
                2 => 6,
                3 => 12,
                _ => u32::MAX,
            }
        } else {
            rng.pick_pow2()
        };
        let size = match rng.range_u64(6) {
            0 => 0,
            1 => u32::try_from(rng.range_u64(128)).unwrap_or(8),
            2 => u32::try_from(rng.range_u64(9000)).unwrap_or(64),
            3 => u32::MAX,
            _ => u32::try_from(rng.range_u64(512)).unwrap_or(16),
        };
        let hdr = match rng.range_u64(6) {
            0 => 0,
            1 => 32,
            2 => 48,
            3 => u32::MAX,
            _ => u32::try_from(rng.range_u64(96)).unwrap_or(16),
        };
        let ceil = match rng.range_u64(5) {
            0 => 8192,
            1 => u64::from(u32::MAX),
            2 => u64::from(u32::MAX) + 1,
            3 => u64::MAX,
            _ => rng.range_u64(16384),
        };
        let nspans = rng.range_usize(5);
        let mut spans = Vec::with_capacity(nspans);
        let mut cur: u32 = 0;
        for _ in 0..nspans {
            if rng.next_bool() && size > 0 {
                let gap = u32::try_from(rng.range_u64(3)).unwrap_or(1);
                let off = cur.saturating_add(gap);
                let sz = u32::try_from(rng.range_u64(16) + 1).unwrap_or(1);
                cur = off.saturating_add(sz);
                spans.push(FieldSpan {
                    offset: off,
                    size: sz,
                });
            } else {
                let off = u32::try_from(rng.range_u64(64)).unwrap_or(0);
                let sz = u32::try_from(rng.range_u64(32)).unwrap_or(0);
                spans.push(FieldSpan {
                    offset: off,
                    size: sz,
                });
            }
        }
        cases.push(eval_geom_case(
            format!("geom_{idx:03}"),
            atom,
            size,
            align,
            hdr,
            ceil,
            &spans,
        ));
    }
    cases
}

#[derive(Debug, Clone, Copy)]
struct SetupParams {
    route: u8,
    ceil: u32,
    size: u32,
    align: u32,
    agree: bool,
    decl: bool,
    rel: u8,
    enc: u16,
    reg_kind: u8,
    reg_id: u16,
    path: PathSpec,
}

fn eval_setup_case(id: String, p: SetupParams) -> Result<DrtCase, String> {
    let layout = NativeLayout::new(p.size, p.align)
        .map_err(|_| format!("setup {id}: generator produced non-pow2 align {}", p.align))?;
    let route = route_from_code(p.route);
    let (access_path, copy_service) = p.path.to_rust();
    let registry = match p.reg_kind % 3 {
        0 => RegistryState::Unselected,
        1 => RegistryState::Invalid,
        _ => RegistryState::Registered(p.reg_id),
    };
    let valid_span = [FieldSpan {
        offset: 0,
        size: p.size,
    }];
    let bad_span = [FieldSpan { offset: 0, size: 0 }];
    let spans: Option<&[FieldSpan]> = match p.rel % 3 {
        0 => {
            if p.size == 0 {
                Some(&[])
            } else {
                Some(&valid_span)
            }
        }
        1 => None,
        _ => Some(&bad_span),
    };
    let senders: &[DataId] = if matches!(route, NativeProfile::Plain) {
        &[]
    } else {
        &DECLARED_ONE
    };
    let req = WireSetup {
        route,
        ceiling: ExtentCeiling::new(p.ceil),
        value_layout: LayoutEvidence {
            value: layout,
            agreement: if p.agree {
                LayoutAgreement::Matching
            } else {
                LayoutAgreement::Divergent
            },
            declaration: if p.decl {
                DeclarationCheck::Flattened
            } else {
                DeclarationCheck::Rejected
            },
            spans,
        },
        encoding: EncodingEvidence {
            encoding_id: p.enc,
            registry,
        },
        access: AccessEvidence {
            path: access_path,
            copy_service,
        },
        writer: WriterRequirement {
            fingerprint: 7,
            generation: 0,
            selector: None,
        },
        declared_senders: senders,
    };

    let input = format!(
        "setup {id} {} {} {} {} {} {} {} {} {} {} {}",
        p.route % 4,
        p.ceil,
        p.size,
        p.align,
        b_str(p.agree),
        b_str(p.decl),
        p.rel % 3,
        p.enc,
        p.reg_kind % 3,
        p.reg_id,
        p.path.encode()
    );

    let elig = access_path.is_eligible(&layout, route.header_len(), copy_service);
    let setup_res = match NativeWire::setup(&req) {
        Ok(wire) => {
            if !matches!(route, NativeProfile::Plain) && p.size > 0 {
                let expected_gap = usize::try_from(
                    layout
                        .value_offset(route.header_len())
                        .saturating_sub(u64::from(route.header_len())),
                )
                .unwrap_or(0);
                let first_off = wire.covered_spans().first().map(|s| s.offset);
                if first_off != Some(expected_gap) {
                    return Err(format!(
                        "setup {id}: pre-shifted span offset {first_off:?} != {expected_gap}"
                    ));
                }
            }
            "ok".to_owned()
        }
        Err(e) => format!("err_{}", wire_err_str(e)),
    };
    let profile_wrap = if p.path.kind == 1
        && p.path.p3 != 0
        && p.path.p4 != 0
        && p.path.p1 != 0
        && p.path.p1.checked_add(p.path.p2).is_none()
    {
        if !elig { "ok" } else { "fail" }
    } else {
        "na"
    };

    let rust_verdict = format!("setup {id} {} {setup_res} {profile_wrap}", b_str(elig));
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_setup_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(100);
    let good_direct = PathSpec {
        kind: 0,
        p1: 1,
        p2: 3,
        p3: 2,
        p4: 0,
        p5: 2,
        svc: None,
    };
    let good_copy = PathSpec {
        kind: 1,
        p1: 4096,
        p2: 4096,
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };
    let wrap_copy = PathSpec {
        kind: 1,
        p1: u64::MAX - 7,
        p2: 16,
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };
    let exact_u64_copy = PathSpec {
        kind: 1,
        p1: u64::MAX - 63,
        p2: 63,
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };
    let wrap_by_one_copy = PathSpec {
        kind: 1,
        p1: u64::MAX - 63,
        p2: 64,
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };

    let boundaries = [
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 16,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0,
            reg_kind: 0,
            reg_id: 0,
            path: good_direct,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 0,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0xf000,
            reg_kind: 0,
            reg_id: 0,
            path: good_copy,
        },
        SetupParams {
            route: 0,
            ceil: 16,
            size: 1024,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0xfffe,
            reg_kind: 1,
            reg_id: 0xffff,
            path: good_direct,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0xffff,
            reg_kind: 2,
            reg_id: 0xffff,
            path: good_direct,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 1,
            reg_kind: 0,
            reg_id: 0,
            path: good_direct,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0xefff,
            reg_kind: 0,
            reg_id: 0,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xffff,
            reg_kind: 2,
            reg_id: 0xffff,
            path: good_copy,
        },
        SetupParams {
            route: 2,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xefff,
            reg_kind: 2,
            reg_id: 0xefff,
            path: good_direct,
        },
        SetupParams {
            route: 3,
            ceil: 8192,
            size: 0,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf002,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 0,
            reg_id: 0,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 1,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8160,
            align: 16,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf000,
            reg_kind: 2,
            reg_id: 0xf000,
            path: good_direct,
        },
        SetupParams {
            route: 2,
            ceil: 8192,
            size: 8144,
            align: 16,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xfffe,
            reg_kind: 2,
            reg_id: 0xfffe,
            path: good_direct,
        },
        SetupParams {
            route: 3,
            ceil: 8192,
            size: 0,
            align: 16,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_copy,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8176,
            align: 16,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 3,
            ceil: 48,
            size: 0,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 3,
            ceil: 47,
            size: 0,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: wrap_copy,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 16,
            align: 16,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0,
            reg_kind: 0,
            reg_id: 0,
            path: exact_u64_copy,
        },
        SetupParams {
            route: 0,
            ceil: 8192,
            size: 16,
            align: 16,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0,
            reg_kind: 0,
            reg_id: 0,
            path: wrap_by_one_copy,
        },
        SetupParams {
            route: 1,
            ceil: 40,
            size: 64,
            align: 8,
            agree: false,
            decl: false,
            rel: 1,
            enc: 0xffff,
            reg_kind: 1,
            reg_id: 0,
            path: wrap_copy,
        },
        SetupParams {
            route: 1,
            ceil: 40,
            size: 64,
            align: 8,
            agree: true,
            decl: false,
            rel: 1,
            enc: 0xffff,
            reg_kind: 2,
            reg_id: 0xffff,
            path: wrap_copy,
        },
        SetupParams {
            route: 1,
            ceil: 40,
            size: 64,
            align: 8,
            agree: true,
            decl: false,
            rel: 1,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: wrap_copy,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 64,
            align: 8,
            agree: true,
            decl: false,
            rel: 1,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: wrap_copy,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 64,
            align: 8,
            agree: true,
            decl: false,
            rel: 1,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 64,
            align: 8,
            agree: true,
            decl: true,
            rel: 1,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 64,
            align: 8,
            agree: true,
            decl: true,
            rel: 2,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: good_direct,
        },
    ];

    for (idx, p) in boundaries.into_iter().enumerate() {
        cases.push(eval_setup_case(format!("setup_{idx:03}"), p)?);
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let route = (rng.next_u64() % 4) as u8;
        let align = POW2_ALIGNS.get(rng.range_usize(6)).copied().unwrap_or(8);
        let agree = rng.range_u64(5) != 0;
        let decl = rng.range_u64(5) != 0;
        let mult = u32::try_from(rng.range_u64(140)).unwrap_or(1);
        let size = if decl {
            mult.saturating_mul(align)
        } else {
            u32::try_from(rng.range_u64(512)).unwrap_or(8)
        };
        let ceil = match rng.range_u64(4) {
            0 => 8192,
            1 => 128,
            2 => 48,
            _ => u32::try_from(rng.range_u64(10000)).unwrap_or(8192),
        };
        let rel = (rng.next_u64() % 3) as u8;
        let enc: u16 = match rng.range_u64(7) {
            0 => 0,
            1 => 0xf000,
            2 => 0xf001,
            3 => 0xfffe,
            4 => 0xffff,
            5 => 0xefff,
            _ => 0xf123,
        };
        let reg_kind = (rng.next_u64() % 3) as u8;
        let reg_id = if rng.next_bool() { enc } else { 0xf002 };
        let path = if rng.next_bool() {
            let has_wl = u64::from(rng.range_u64(4) != 0);
            let wl = rng.range_u64(5);
            let rl = rng.range_u64(5);
            let bilat = u64::from(rng.next_bool());
            let sl = if rng.next_bool() {
                rl
            } else {
                rng.range_u64(5)
            };
            PathSpec {
                kind: 0,
                p1: has_wl,
                p2: wl,
                p3: rl,
                p4: bilat,
                p5: sl,
                svc: None,
            }
        } else {
            let dest = match rng.range_u64(6) {
                0 => 0,
                1 => u64::MAX - 15,
                2 => u64::MAX - 63,
                3 => 4096 + 1,
                _ => (rng.range_u64(100) + 1) * u64::from(align),
            };
            let cap = match rng.range_u64(5) {
                0 => 0,
                1 => 64,
                2 => 4096,
                3 => 16384,
                _ => rng.range_u64(512),
            };
            let res = u64::from(rng.range_u64(5) != 0);
            let rf = u64::from(rng.range_u64(5) != 0);
            let svc = if rng.next_bool() {
                None
            } else {
                let r = u32::try_from(rng.range_u64(5)).unwrap_or(2);
                let s = if rng.next_bool() {
                    r
                } else {
                    u32::try_from(rng.range_u64(5)).unwrap_or(1)
                };
                Some(CopyService {
                    reader_level: r,
                    service_level: s,
                })
            };
            PathSpec {
                kind: 1,
                p1: dest,
                p2: cap,
                p3: res,
                p4: rf,
                p5: 0,
                svc,
            }
        };
        cases.push(eval_setup_case(
            format!("setup_{idx:03}"),
            SetupParams {
                route,
                ceil,
                size,
                align,
                agree,
                decl,
                rel,
                enc,
                reg_kind,
                reg_id,
                path,
            },
        )?);
    }
    Ok(cases)
}

#[derive(Debug, Clone, Copy)]
struct AccessParams {
    size: u32,
    align: u32,
    path: PathSpec,
    base: usize,
    cap: u32,
    init: u32,
    generation: u64,
    plen: u64,
    pres: bool,
    excl: bool,
    staged_code: u8,
    wlen: Option<u64>,
}

fn eval_access_case(id: String, p: AccessParams) -> Result<DrtCase, String> {
    let layout =
        NativeLayout::new(p.size, p.align).map_err(|_| format!("access {id}: non-pow2 align"))?;
    let (path, svc) = p.path.to_rust();
    let frame_res = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: p.base,
            payload_align: 1,
            extent: p.cap,
            initialized_len: p.init,
            generation: p.generation,
            access_class: if p.excl {
                LoanAccessClass::Held
            } else {
                LoanAccessClass::SourceAccess
            },
        },
        p.plen,
        if p.pres {
            PayloadPresence::Present
        } else {
            PayloadPresence::Absent
        },
        0,
        None,
    );
    let staged = match p.staged_code % 4 {
        0 => None,
        1 => Some(AdmittedExtent::Value),
        2 => Some(AdmittedExtent::HeaderOnly),
        _ => Some(AdmittedExtent::EqualExtent),
    };
    let plan = CopyPlan::record(staged, p.wlen);
    let sh = plan.staged_header_bytes();
    let cp = plan.copied_payload_bytes();

    let input = format!(
        "access {id} {} {} {} {} {} {} {} {} {} {} {} {} 0",
        p.size,
        p.align,
        p.path.encode(),
        p.base,
        p.cap,
        p.init,
        p.generation,
        p.plen,
        b_str(p.pres),
        b_str(p.excl),
        p.staged_code % 4,
        opt_u64_in(p.wlen),
    );

    let rust_verdict = match frame_res {
        Err(NativeWireError::Storage) => {
            format!(
                "access {id} err_storage {} {}",
                opt_u64_out(sh),
                opt_u64_out(cp)
            )
        }
        Err(other) => {
            return Err(format!("access {id}: unexpected ctor error {other}"));
        }
        Ok(frame) => {
            let st_ok = frame.storage_ok();
            let pm_ok = path.permits(&layout, &frame, svc);
            let prof_legal = if st_ok && pm_ok { "1" } else { "na" };
            let judged = path.judged_address(&frame);
            let key = StorageKey::for_frame(&frame, &path);
            format!(
                "access {id} ok {} {} {prof_legal} {judged} {} {} {} {} {}",
                b_str(st_ok),
                b_str(pm_ok),
                key.base(),
                key.generation(),
                key.backing(),
                opt_u64_out(sh),
                opt_u64_out(cp)
            )
        }
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_access_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(100);
    let direct_ok = PathSpec {
        kind: 0,
        p1: 1,
        p2: 3,
        p3: 2,
        p4: 0,
        p5: 2,
        svc: None,
    };
    let copy_1024 = PathSpec {
        kind: 1,
        p1: 1024,
        p2: 64,
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };

    let boundaries = [
        AccessParams {
            size: 0,
            align: 8,
            path: direct_ok,
            base: 0,
            cap: 64,
            init: 64,
            generation: 1,
            plen: 0,
            pres: true,
            excl: true,
            staged_code: 0,
            wlen: None,
        },
        AccessParams {
            size: 0,
            align: 8,
            path: direct_ok,
            base: 256,
            cap: 0,
            init: 0,
            generation: 2,
            plen: 0,
            pres: true,
            excl: true,
            staged_code: 1,
            wlen: Some(0),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: usize::MAX,
            cap: 0,
            init: 0,
            generation: 3,
            plen: 0,
            pres: true,
            excl: true,
            staged_code: 2,
            wlen: Some(48),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: usize::MAX,
            cap: 1,
            init: 1,
            generation: 4,
            plen: 0,
            pres: true,
            excl: true,
            staged_code: 3,
            wlen: Some(48),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: usize::MAX - 63,
            cap: 64,
            init: 64,
            generation: 5,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 3,
            wlen: None,
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: usize::MAX - 64,
            cap: 64,
            init: 64,
            generation: 6,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 1,
            wlen: Some(8),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: copy_1024,
            base: 1088,
            cap: 64,
            init: 64,
            generation: 7,
            plen: 64,
            pres: true,
            excl: false,
            staged_code: 1,
            wlen: Some(64),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: copy_1024,
            base: 1087,
            cap: 64,
            init: 64,
            generation: 8,
            plen: 64,
            pres: true,
            excl: false,
            staged_code: 1,
            wlen: Some(64),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: copy_1024,
            base: 960,
            cap: 64,
            init: 64,
            generation: 9,
            plen: 64,
            pres: true,
            excl: false,
            staged_code: 2,
            wlen: Some(48),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: copy_1024,
            base: 961,
            cap: 64,
            init: 64,
            generation: 10,
            plen: 64,
            pres: true,
            excl: false,
            staged_code: 2,
            wlen: Some(48),
        },
        AccessParams {
            size: 0,
            align: 8,
            path: PathSpec {
                kind: 1,
                p1: 1024,
                p2: 0,
                p3: 1,
                p4: 1,
                p5: 0,
                svc: None,
            },
            base: 1024,
            cap: 0,
            init: 0,
            generation: 11,
            plen: 0,
            pres: true,
            excl: true,
            staged_code: 3,
            wlen: Some(0),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: PathSpec {
                kind: 1,
                p1: u64::MAX - 7,
                p2: 16,
                p3: 1,
                p4: 1,
                p5: 0,
                svc: None,
            },
            base: 256,
            cap: 64,
            init: 64,
            generation: 12,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 0,
            wlen: Some(8),
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: 256,
            cap: 64,
            init: 64,
            generation: 13,
            plen: 8,
            pres: false,
            excl: true,
            staged_code: 0,
            wlen: None,
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: 256,
            cap: 64,
            init: 7,
            generation: 14,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 1,
            wlen: None,
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: 256,
            cap: 7,
            init: 64,
            generation: 15,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 2,
            wlen: None,
        },
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: 256,
            cap: 64,
            init: 64,
            generation: 16,
            plen: 8,
            pres: true,
            excl: false,
            staged_code: 3,
            wlen: Some(48),
        },
    ];

    for (idx, p) in boundaries.into_iter().enumerate() {
        cases.push(eval_access_case(format!("access_{idx:03}"), p)?);
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let align = POW2_ALIGNS.get(rng.range_usize(6)).copied().unwrap_or(8);
        let size = u32::try_from(rng.range_u64(128)).unwrap_or(8);
        let path = if rng.next_bool() {
            let has_wl = u64::from(rng.range_u64(4) != 0);
            let wl = rng.range_u64(5);
            let rl = rng.range_u64(5);
            let bilat = u64::from(rng.next_bool());
            let sl = if rng.next_bool() {
                rl
            } else {
                rng.range_u64(5)
            };
            PathSpec {
                kind: 0,
                p1: has_wl,
                p2: wl,
                p3: rl,
                p4: bilat,
                p5: sl,
                svc: None,
            }
        } else {
            let dest = match rng.range_u64(6) {
                0 => 0,
                1 => u64::MAX - 15,
                2 => 1024,
                3 => 2048,
                _ => (rng.range_u64(64) + 1) * u64::from(align),
            };
            let dcap = match rng.range_u64(5) {
                0 => 0,
                1 => 64,
                2 => 256,
                3 => 1024,
                _ => rng.range_u64(128),
            };
            let res = u64::from(rng.range_u64(5) != 0);
            let rf = u64::from(rng.range_u64(5) != 0);
            let svc = if rng.next_bool() {
                None
            } else {
                let r = u32::try_from(rng.range_u64(4)).unwrap_or(2);
                let s = if rng.next_bool() {
                    r
                } else {
                    r.saturating_add(1)
                };
                Some(CopyService {
                    reader_level: r,
                    service_level: s,
                })
            };
            PathSpec {
                kind: 1,
                p1: dest,
                p2: dcap,
                p3: res,
                p4: rf,
                p5: 0,
                svc,
            }
        };
        let base: usize = match rng.range_u64(7) {
            0 => 0,
            1 => usize::MAX - 31,
            2 => 1024,
            3 => 1088,
            4 => 4096,
            _ => (rng.range_usize(64) + 1) * 64,
        };
        let cap: u32 = match rng.range_u64(5) {
            0 => 0,
            1 => 64,
            2 => 128,
            3 => 512,
            _ => u32::try_from(rng.range_u64(256)).unwrap_or(64),
        };
        let init: u32 = if rng.range_u64(5) != 0 {
            cap
        } else {
            u32::try_from(rng.range_u64(256)).unwrap_or(0)
        };
        let plen = if rng.next_bool() {
            rng.range_u64(u64::from(cap).min(256) + 1)
        } else {
            rng.range_u64(300)
        };
        let generation = rng.next_u64();
        let pres = rng.range_u64(5) != 0;
        let excl = rng.next_bool();
        let staged_code = (rng.next_u64() % 4) as u8;
        let wlen = if rng.next_bool() {
            Some(rng.range_u64(256))
        } else {
            None
        };
        cases.push(eval_access_case(
            format!("access_{idx:03}"),
            AccessParams {
                size,
                align,
                path,
                base,
                cap,
                init,
                generation,
                plen,
                pres,
                excl,
                staged_code,
                wlen,
            },
        )?);
    }
    Ok(cases)
}

#[derive(Debug, Clone, Copy)]
struct BranchParams {
    route: u8,
    size: u32,
    align: u32,
    outer_len: u64,
    ext_code: u8,
    frame: FrameFields,
}

fn eval_branch_case(id: String, p: BranchParams) -> Result<DrtCase, String> {
    let layout =
        NativeLayout::new(p.size, p.align).map_err(|_| format!("branch {id}: non-pow2 align"))?;
    let route = route_from_code(p.route);
    let ext = match p.ext_code % 3 {
        0 => AdmittedExtent::Value,
        1 => AdmittedExtent::HeaderOnly,
        _ => AdmittedExtent::EqualExtent,
    };
    let bytes = mk_frame_bytes(p.frame);

    let input = format!(
        "branch {id} {} {} {} {} {} {} {} {} {} {} {} {} {} 0",
        p.route % 4,
        p.size,
        p.align,
        p.outer_len,
        p.ext_code % 3,
        p.frame.len,
        p.frame.b4,
        p.frame.b28,
        p.frame.b29,
        p.frame.b30,
        p.frame.b32,
        p.frame.b33,
        p.frame.b39
    );

    let hdr = route.header_len();
    let adm = match route.admitted_extent(&layout, p.outer_len) {
        None => "none",
        Some(x) => admitted_str(x),
    };
    let sel = match route.select(&layout, &bytes) {
        None => "none",
        Some(b) => branch_str(b),
    };
    let wbr = match route.write_branch(&bytes) {
        Err(_) => "err_length",
        Ok(b) => branch_str(b),
    };
    let wext_val = route.write_extent(&layout, AccessBranch::Value);
    let wext_hdr = route.write_extent(&layout, AccessBranch::HeaderOnly);
    let ext_br = match ext.branch(&bytes) {
        Err(_) => "err_length",
        Ok(b) => branch_str(b),
    };
    let stage = match StagingBuffer::stage(&bytes) {
        None => "none",
        Some(buf) => branch_str(buf.select_branch()),
    };

    let rust_verdict =
        format!("branch {id} {hdr} {adm} {sel} {wbr} {wext_val} {wext_hdr} {ext_br} {stage}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_branch_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(100);
    let trunc_lens: [usize; 10] = [0, 1, 28, 29, 30, 31, 32, 47, 48, 49];
    for (i, &flen) in trunc_lens.iter().enumerate() {
        for route in 0..4u8 {
            let idx = cases.len();
            let b28 = if i % 2 == 0 { 3 } else { 2 };
            let b29 = if route == 3 && i % 3 == 0 { 1 } else { 0 };
            let b30 = if route == 3 && i % 4 == 1 { 5 } else { 0 };
            let p = BranchParams {
                route,
                size: if route == 3 && i % 2 == 0 { 0 } else { 8 },
                align: 8,
                outer_len: u64::try_from(flen).unwrap_or(0),
                ext_code: (idx % 3) as u8,
                frame: FrameFields {
                    len: flen,
                    b4: 48,
                    b28,
                    b29,
                    b30,
                    b32: 0,
                    b33: 0,
                    b39: 0,
                },
            };
            cases.push(eval_branch_case(format!("branch_{idx:03}"), p)?);
        }
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let route = (rng.next_u64() % 4) as u8;
        let align = POW2_ALIGNS.get(rng.range_usize(5)).copied().unwrap_or(8);
        let size = match rng.range_u64(5) {
            0 => 0,
            1 => 8,
            2 => 16,
            _ => u32::try_from(rng.range_u64(48)).unwrap_or(8),
        };
        let flen = match rng.range_u64(8) {
            0 => 0,
            1 => 31,
            2 => 32,
            3 => 47,
            4 => 48,
            5 => 56,
            6 => 64,
            _ => rng.range_usize(80),
        };
        let outer_len = match rng.range_u64(4) {
            0 => 48,
            1 => u64::try_from(flen).unwrap_or(0),
            2 => u64::MAX,
            _ => rng.range_u64(96),
        };
        let ext_code = (rng.next_u64() % 3) as u8;
        let b28 = if rng.next_bool() {
            3
        } else {
            (rng.next_u64() % 5) as u8
        };
        let b29 = if rng.next_bool() {
            0
        } else {
            (rng.next_u64() % 4) as u8
        };
        let b30 = if rng.next_bool() {
            0
        } else {
            (rng.next_u64() % 20) as u16
        };
        let b32 = if rng.next_bool() {
            0
        } else {
            (rng.next_u64() % 9) as u8
        };
        let b33 = if rng.next_bool() { 0 } else { 1 };
        let b39 = if rng.next_bool() { 0 } else { 1 };
        let b4 = if rng.next_bool() {
            48
        } else {
            u32::try_from(flen).unwrap_or(0)
        };
        cases.push(eval_branch_case(
            format!("branch_{idx:03}"),
            BranchParams {
                route,
                size,
                align,
                outer_len,
                ext_code,
                frame: FrameFields {
                    len: flen,
                    b4,
                    b28,
                    b29,
                    b30,
                    b32,
                    b33,
                    b39,
                },
            },
        )?);
    }
    Ok(cases)
}

#[derive(Debug, Clone, Copy)]
struct WaitParams {
    route: u8,
    wait: WaitSpec,
    sig: u8,
    prog: u8,
    nested: u8,
    owner: u8,
    imm: bool,
    shape: u8,
}

fn eval_wait_case(id: String, p: WaitParams) -> DrtCase {
    let route = route_from_code(p.route);
    let wait = p.wait.to_rust();
    let sig = signal_from_code(p.sig);
    let prog = progress_from_code(p.prog);
    let nested = progress_from_code(p.nested);
    let owner = owner_from_code(p.owner);
    let timing = if p.imm {
        ReturnTiming::Immediate
    } else {
        ReturnTiming::Later
    };
    let shape = shape_from_code(p.shape);

    let input = format!(
        "wait {id} {} {} {} {} {} {} {} {} 0",
        p.route % 4,
        p.wait.encode(),
        p.sig % 6,
        p.prog % 6,
        p.nested % 6,
        p.owner % 3,
        b_str(p.imm),
        p.shape % 7
    );

    let live = wait.is_live();
    let adv = wait.advance(sig);
    let wall = wait.wall_reading();
    let set = prog.settle(&wait, sig);
    let set_n = prog.settle_nested(&wait, nested);
    let failed = prog.is_failed();
    let ev_ok = route.event_ok(&wait);
    let rel_owner = owner.release(timing);
    let exposes = shape.exposes_value();

    let rust_verdict = format!(
        "wait {id} {} {} {} {} {} {} {} {} {}",
        b_str(live),
        progress_str(adv),
        opt_u64_out(wall),
        progress_str(set),
        progress_str(set_n),
        b_str(failed),
        b_str(ev_ok),
        owner_str(rel_owner),
        b_str(exposes)
    );
    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn generate_wait_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut cases = Vec::with_capacity(100);
    let boundary_waits = [
        WaitSpec {
            kind: 0,
            op_lim: 0,
            op_obs: None,
            has_ttl: false,
            ttl_lim: 0,
            ttl_obs: None,
        },
        WaitSpec {
            kind: 1,
            op_lim: 0,
            op_obs: Some(0),
            has_ttl: false,
            ttl_lim: 0,
            ttl_obs: None,
        },
        WaitSpec {
            kind: 1,
            op_lim: 0,
            op_obs: Some(1),
            has_ttl: false,
            ttl_lim: 0,
            ttl_obs: None,
        },
        WaitSpec {
            kind: 1,
            op_lim: u64::MAX,
            op_obs: Some(u64::MAX),
            has_ttl: true,
            ttl_lim: u64::MAX,
            ttl_obs: Some(u64::MAX),
        },
        WaitSpec {
            kind: 1,
            op_lim: 10,
            op_obs: Some(10),
            has_ttl: true,
            ttl_lim: 5,
            ttl_obs: Some(6),
        },
        WaitSpec {
            kind: 1,
            op_lim: 10,
            op_obs: None,
            has_ttl: true,
            ttl_lim: 10,
            ttl_obs: Some(5),
        },
        WaitSpec {
            kind: 1,
            op_lim: 10,
            op_obs: Some(5),
            has_ttl: true,
            ttl_lim: 10,
            ttl_obs: None,
        },
    ];
    for (i, &w) in boundary_waits.iter().enumerate() {
        for route in 0..4u8 {
            let idx = cases.len();
            cases.push(eval_wait_case(
                format!("wait_{idx:03}"),
                WaitParams {
                    route,
                    wait: w,
                    sig: if i % 2 == 0 { 5 } else { (idx % 6) as u8 },
                    prog: if idx % 3 == 0 { 0 } else { (idx % 6) as u8 },
                    nested: (idx % 6) as u8,
                    owner: (idx % 3) as u8,
                    imm: idx % 2 == 0,
                    shape: (idx % 7) as u8,
                },
            ));
        }
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let route = (rng.next_u64() % 4) as u8;
        let kind = u8::from(rng.range_u64(4) != 0);
        let op_lim = rng.pick_interesting_u64();
        let op_obs = match rng.range_u64(4) {
            0 => None,
            1 => Some(op_lim),
            2 => Some(op_lim.saturating_add(1)),
            _ => Some(op_lim.saturating_sub(1)),
        };
        let has_ttl = rng.next_bool();
        let ttl_lim = rng.pick_interesting_u64();
        let ttl_obs = match rng.range_u64(4) {
            0 => None,
            1 => Some(ttl_lim),
            2 => Some(ttl_lim.saturating_add(1)),
            _ => Some(ttl_lim.saturating_sub(1)),
        };
        cases.push(eval_wait_case(
            format!("wait_{idx:03}"),
            WaitParams {
                route,
                wait: WaitSpec {
                    kind,
                    op_lim,
                    op_obs,
                    has_ttl,
                    ttl_lim,
                    ttl_obs,
                },
                sig: (rng.next_u64() % 6) as u8,
                prog: (rng.next_u64() % 6) as u8,
                nested: (rng.next_u64() % 6) as u8,
                owner: (rng.next_u64() % 3) as u8,
                imm: rng.next_bool(),
                shape: (rng.next_u64() % 7) as u8,
            },
        ));
    }
    cases
}

#[derive(Debug, Clone, Copy)]
enum PipeAddrMode {
    Aligned,
    MisalignedPlus1,
    OverlapDest,
    DetachedImage,
    NullBase,
    WrapBase,
}

#[derive(Debug, Clone, Copy)]
struct PipeParams {
    route: u8,
    size: u32,
    align: u32,
    enc: u16,
    wfp: u64,
    wgen: u64,
    wsel: Option<u64>,
    path_kind: u8,
    addr_mode: PipeAddrMode,
    dcap: u64,
    cap: u32,
    init: u32,
    generation: u64,
    plen: usize,
    pres: bool,
    excl: bool,
    fenc: u16,
    has_fw: bool,
    fwfp: u64,
    fwgen: u64,
    fwsel: Option<u64>,
    wait: WaitSpec,
    sender_decl: bool,
    tie_match: bool,
    call_dl: u64,
    resp_cr: Option<u64>,
    resp_ttl: Option<u64>,
    img_len: usize,
    b29: u8,
    b30: u16,
    imm: bool,
}

fn eval_pipe_case(id: String, p: PipeParams) -> Result<DrtCase, String> {
    let layout =
        NativeLayout::new(p.size, p.align).map_err(|_| format!("pipe {id}: non-pow2 align"))?;
    let route = route_from_code(p.route);
    let mut src_buf = AlignedBuf([0u8; 256]);
    let mut dst_buf = AlignedBuf([0u8; 256]);
    let mut det_buf = AlignedBuf([0u8; 256]);
    let fields = FrameFields {
        len: p.img_len.min(256),
        b4: 0,
        b28: 3,
        b29: p.b29,
        b30: p.b30,
        b32: 0,
        b33: 0,
        b39: 0,
    };
    let img_len = p.img_len.min(256);
    if matches!(p.addr_mode, PipeAddrMode::MisalignedPlus1) {
        if let Some(s) = src_buf
            .0
            .get_mut(1..1usize.saturating_add(img_len).min(256))
        {
            write_frame_fields(s, fields);
        }
    } else if let Some(s) = src_buf.0.get_mut(..img_len) {
        write_frame_fields(s, fields);
    }
    if let Some(s) = dst_buf.0.get_mut(..img_len) {
        write_frame_fields(s, fields);
    }
    if let Some(s) = det_buf.0.get_mut(..img_len) {
        write_frame_fields(s, fields);
    }

    let src_addr = src_buf.0.as_ptr().addr();
    let dst_addr = dst_buf.0.as_ptr().addr();
    let base_usize = match p.addr_mode {
        PipeAddrMode::Aligned | PipeAddrMode::DetachedImage => src_addr,
        PipeAddrMode::MisalignedPlus1 => src_addr.saturating_add(1),
        PipeAddrMode::OverlapDest => dst_addr,
        PipeAddrMode::NullBase => 0,
        PipeAddrMode::WrapBase => usize::MAX - 4,
    };
    let dest_u64 = u64::try_from(dst_addr).unwrap_or(4096);
    let base_u64 = u64::try_from(base_usize).unwrap_or(0);

    let access_path = if p.path_kind == 0 {
        AccessPath::Direct(PeerCompatibility {
            writer_level: Some(3),
            reader_level: 2,
            sharing: SharingMode::OneWay,
            service_level: 2,
        })
    } else {
        AccessPath::PrivateCopy(CopyPreparation {
            destination: dest_u64,
            capacity: p.dcap,
            reservation: StorageReservation::Reserved,
            mechanism: CopyMechanism::RaceFree,
        })
    };
    let is_plain = matches!(route, NativeProfile::Plain);
    let valid_span = [FieldSpan {
        offset: 0,
        size: p.size,
    }];
    let spans: Option<&[FieldSpan]> = if is_plain {
        None
    } else if p.size == 0 {
        Some(&[])
    } else {
        Some(&valid_span)
    };
    let senders: &[DataId] = if is_plain { &[] } else { &DECLARED_ONE };
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans,
        },
        encoding: EncodingEvidence {
            encoding_id: p.enc,
            registry: if is_plain {
                RegistryState::Unselected
            } else {
                RegistryState::Registered(p.enc)
            },
        },
        access: AccessEvidence {
            path: access_path,
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: p.wfp,
            generation: p.wgen,
            selector: p.wsel,
        },
        declared_senders: senders,
    };
    let wire = NativeWire::setup(&setup)
        .map_err(|e| format!("pipe {id}: setup unexpectedly failed: {e}"))?;

    let frame_res = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: base_usize,
            payload_align: 1,
            extent: p.cap,
            initialized_len: p.init,
            generation: p.generation,
            access_class: if p.excl {
                LoanAccessClass::Held
            } else {
                LoanAccessClass::SourceAccess
            },
        },
        u64::try_from(p.plen).unwrap_or(0),
        if p.pres {
            PayloadPresence::Present
        } else {
            PayloadPresence::Absent
        },
        p.fenc,
        if p.has_fw {
            Some(WriterEvidence {
                fingerprint: p.fwfp,
                generation: p.fwgen,
                selector: p.fwsel,
            })
        } else {
            None
        },
    );

    let image_slice: &[u8] = if matches!(p.addr_mode, PipeAddrMode::DetachedImage) {
        det_buf.0.get(..img_len).unwrap_or(&[])
    } else if p.path_kind == 1 {
        dst_buf.0.get(..img_len).unwrap_or(&[])
    } else if matches!(p.addr_mode, PipeAddrMode::MisalignedPlus1) {
        src_buf
            .0
            .get(1..1usize.saturating_add(img_len).min(256))
            .unwrap_or(&[])
    } else {
        src_buf.0.get(..img_len).unwrap_or(&[])
    };
    let img_addr = u64::try_from(image_slice.as_ptr().addr()).unwrap_or(0);

    let input = format!(
        "pipe {id} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} 0 0 0 0",
        p.route % 4,
        p.size,
        p.align,
        p.enc,
        p.wfp,
        p.wgen,
        opt_u64_in(p.wsel),
        p.path_kind,
        dest_u64,
        p.dcap,
        base_u64,
        p.cap,
        p.init,
        p.generation,
        p.plen,
        b_str(p.pres),
        b_str(p.excl),
        p.fenc,
        b_str(p.has_fw),
        p.fwfp,
        p.fwgen,
        opt_u64_in(p.fwsel),
        p.wait.encode(),
        b_str(p.sender_decl),
        b_str(p.tie_match),
        p.call_dl,
        opt_u64_in(p.resp_cr),
        opt_u64_in(p.resp_ttl),
        image_slice.len(),
        p.b29,
        p.b30,
        b_str(p.imm),
        img_addr,
    );

    let frame = match frame_res {
        Err(NativeWireError::Storage) => {
            return Ok(DrtCase {
                id: id.clone(),
                input,
                rust_verdict: format!("pipe {id} frame_err_storage"),
            });
        }
        Err(other) => {
            return Err(format!("pipe {id}: unexpected ArrivalFrame error: {other}"));
        }
        Ok(frame) => frame,
    };

    let sender_id = if p.sender_decl { SENDER_A } else { UNDECLARED };
    let dummy_stamp = SequenceStamp::new(
        SequenceCounter::new(1).map_err(|e| format!("{e}"))?,
        Incarnation::new(1).map_err(|e| format!("{e}"))?,
    );
    let tenure = CallTenure {
        method: 0x8000,
        request_id: 1,
        generation: 1,
    };
    let check = match route {
        NativeProfile::Plain => ScreenCheck::plain(p.wait.to_rust()),
        NativeProfile::Topic | NativeProfile::Request => {
            ScreenCheck::ingress(p.wait.to_rust(), sender_id)
        }
        NativeProfile::Response => ScreenCheck::response(
            p.wait.to_rust(),
            sender_id,
            ResponseScreen {
                call: PendingCall {
                    tenure,
                    route_method: 0x8000,
                    state: if p.tie_match {
                        CallState::Open
                    } else {
                        CallState::Closed
                    },
                    deadline: p.call_dl,
                    reply: ReplyExpectation {
                        client_id: CLIENT_ID,
                        sent_stamp: dummy_stamp,
                        outer_commstatus: UStatusCode::OK,
                    },
                },
                observed: tenure,
                response_created: p.resp_cr,
                response_ttl: p.resp_ttl,
            },
        ),
    };
    let timing = if p.imm {
        ReturnTiming::Immediate
    } else {
        ReturnTiming::Later
    };

    let vid_str = match wire.value_identity(&frame) {
        Ok(()) => "ok".to_owned(),
        Err(e) => format!("err_{}", wire_err_str(e)),
    };

    let screen_stage = match wire.screen(&frame, &check) {
        Err(be) => format!("scr_err:{}", borrow_err_str(be)),
        Ok(sa) => match sa.precopy() {
            Err(we) => format!("pre_err:{}", wire_err_str(we)),
            Ok(pa) => {
                let ext = pa.extent();
                let was_screened = pa.is_screened();
                match pa.postcopy(image_slice) {
                    Err((retry, we)) => {
                        if retry.extent() != ext || retry.is_screened() != was_screened {
                            return Err(format!(
                                "pipe {id}: postcopy retry corrupted pending state"
                            ));
                        }
                        format!("post_err:{}:{}", admitted_str(ext), wire_err_str(we))
                    }
                    Ok(adm) => {
                        let br = adm.branch();
                        if !adm.is_screened() {
                            return Err(format!("pipe {id}: admitted arrival lost screened flag"));
                        }
                        if is_plain != adm.plain_image().is_some() {
                            return Err(format!("pipe {id}: plain_image availability mismatch"));
                        }
                        match NativeLease::issue_plain(adm) {
                            Err(be) => format!(
                                "iss_err:{}:{}:{}",
                                admitted_str(ext),
                                branch_str(br),
                                borrow_err_str(be)
                            ),
                            Ok(lease) => {
                                let k = lease.key();
                                let o1 = lease.owner();
                                let hdr = lease.header_len();
                                let released = lease.release(timing);
                                let o2 = released.owner();
                                format!(
                                    "lease:{}:{}:{}:{}:{}:{}:{}:{hdr}",
                                    admitted_str(ext),
                                    branch_str(br),
                                    owner_str(o1),
                                    owner_str(o2),
                                    k.base(),
                                    k.generation(),
                                    k.backing()
                                )
                            }
                        }
                    }
                }
            }
        },
    };

    let unscr_stage = match wire.preflight(&frame, image_slice) {
        Err(we) => format!("unscr_err:{}", wire_err_str(we)),
        Ok(adm) => match NativeLease::issue_plain(adm) {
            Err(BorrowError::Unscreened) => "unscr_refused".to_owned(),
            other => {
                return Err(format!(
                    "pipe {id}: unscreened issue_plain did not return Unscreened: {other:?}"
                ));
            }
        },
    };

    let rust_verdict = format!("pipe {id} {vid_str} {screen_stage} {unscr_stage}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_pipe_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(100);
    let wait_idle = WaitSpec {
        kind: 0,
        op_lim: 0,
        op_obs: None,
        has_ttl: false,
        ttl_lim: 0,
        ttl_obs: None,
    };
    let wait_resp_ok = WaitSpec {
        kind: 1,
        op_lim: 100,
        op_obs: Some(50),
        has_ttl: true,
        ttl_lim: 100,
        ttl_obs: Some(50),
    };

    let base_ok = PipeParams {
        route: 0,
        size: 8,
        align: 8,
        enc: 0,
        wfp: 7,
        wgen: 1,
        wsel: None,
        path_kind: 0,
        addr_mode: PipeAddrMode::Aligned,
        dcap: 256,
        cap: 128,
        init: 128,
        generation: 9,
        plen: 8,
        pres: true,
        excl: true,
        fenc: 0,
        has_fw: true,
        fwfp: 7,
        fwgen: 1,
        fwsel: None,
        wait: wait_idle,
        sender_decl: true,
        tie_match: true,
        call_dl: 100,
        resp_cr: None,
        resp_ttl: None,
        img_len: 8,
        b29: 0,
        b30: 0,
        imm: true,
    };

    let boundaries = [
        base_ok,
        PipeParams {
            path_kind: 1,
            excl: false,
            imm: false,
            ..base_ok
        },
        PipeParams {
            route: 1,
            enc: 0xf001,
            fenc: 0xf001,
            plen: 40,
            img_len: 40,
            ..base_ok
        },
        PipeParams {
            route: 2,
            enc: 0xf002,
            fenc: 0xf002,
            plen: 56,
            img_len: 56,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 56,
            img_len: 56,
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            addr_mode: PipeAddrMode::MisalignedPlus1,
            plen: 48,
            img_len: 48,
            has_fw: false,
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            size: 0,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 48,
            img_len: 48,
            fwfp: 99,
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            size: 0,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 48,
            img_len: 48,
            fwfp: 99,
            b29: 1,
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            tie_match: false,
            sender_decl: false,
            wait: wait_idle,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            tie_match: true,
            sender_decl: false,
            wait: wait_idle,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            wait: wait_idle,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            call_dl: 49,
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            resp_cr: Some(10),
            resp_ttl: Some(39),
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            resp_cr: None,
            resp_ttl: Some(10),
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xffff,
            plen: 56,
            img_len: 56,
            resp_cr: Some(10),
            resp_ttl: Some(40),
            wait: WaitSpec {
                op_obs: Some(101),
                ..wait_resp_ok
            },
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 56,
            img_len: 56,
            resp_cr: Some(u64::MAX - 5),
            resp_ttl: Some(10),
            wait: wait_resp_ok,
            ..base_ok
        },
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 56,
            img_len: 56,
            resp_cr: None,
            resp_ttl: Some(0),
            wait: wait_resp_ok,
            ..base_ok
        },
        // Detached image fails postcopy address tie with Storage!
        PipeParams {
            route: 0,
            addr_mode: PipeAddrMode::DetachedImage,
            ..base_ok
        },
        PipeParams {
            route: 0,
            plen: 8,
            img_len: 7,
            ..base_ok
        },
        PipeParams {
            route: 0,
            pres: false,
            fenc: 0xf001,
            ..base_ok
        },
        PipeParams {
            route: 0,
            pres: true,
            fenc: 0xf001,
            ..base_ok
        },
        PipeParams {
            route: 0,
            addr_mode: PipeAddrMode::WrapBase,
            cap: 8,
            init: 8,
            plen: 8,
            img_len: 8,
            ..base_ok
        },
        PipeParams {
            route: 0,
            addr_mode: PipeAddrMode::NullBase,
            cap: 8,
            init: 8,
            plen: 8,
            img_len: 8,
            ..base_ok
        },
    ];

    for (idx, p) in boundaries.into_iter().enumerate() {
        cases.push(eval_pipe_case(format!("pipe_{idx:03}"), p)?);
    }

    while cases.len() < 100 {
        let idx = cases.len();
        let route = (rng.next_u64() % 4) as u8;
        let align = POW2_ALIGNS.get(rng.range_usize(4)).copied().unwrap_or(8);
        let size = u32::try_from(rng.range_u64(4)).unwrap_or(1) * align;
        let hdr: usize = match route {
            0 => 0,
            1 => 32,
            _ => 48,
        };
        let align_usize = usize::try_from(align).unwrap_or(1);
        let off = hdr.div_ceil(align_usize) * align_usize;
        let ext = off + usize::try_from(size).unwrap_or(0);
        let enc: u16 = if route == 0 {
            if rng.next_bool() { 0 } else { 0xf001 }
        } else {
            0xf000 + u16::try_from(rng.range_u64(16)).unwrap_or(1)
        };
        let wfp = 100 + rng.range_u64(3);
        let wgen = rng.range_u64(3);
        let wsel = if rng.next_bool() { None } else { Some(42) };
        let path_kind = u8::from(rng.next_bool());
        let dcap = 256u64;
        let addr_mode = match rng.range_u64(8) {
            0 => PipeAddrMode::NullBase,
            1 => PipeAddrMode::MisalignedPlus1,
            2 => PipeAddrMode::OverlapDest,
            3 => PipeAddrMode::DetachedImage,
            4 => PipeAddrMode::WrapBase,
            _ => PipeAddrMode::Aligned,
        };
        let cap: u32 = match rng.range_u64(4) {
            0 => 128,
            1 => u32::try_from(ext).unwrap_or(64),
            2 => 32,
            _ => 256,
        };
        let init = if rng.range_u64(4) != 0 { cap } else { cap / 2 };
        let generation = rng.range_u64(100);
        let plen = match rng.range_u64(5) {
            0..=2 => ext,
            3 => 48,
            _ => ext.saturating_sub(1),
        };
        let pres = rng.range_u64(5) != 0;
        let excl = rng.range_u64(4) != 0;
        let fenc = if rng.range_u64(4) != 0 {
            enc
        } else {
            enc.wrapping_add(1)
        };
        let has_fw = rng.range_u64(5) != 0;
        let fwfp = if rng.range_u64(4) != 0 { wfp } else { wfp + 1 };
        let fwgen = if rng.range_u64(4) != 0 {
            wgen
        } else {
            wgen + 1
        };
        let fwsel = if rng.range_u64(3) != 0 {
            wsel
        } else {
            Some(99)
        };
        let wait = if route == 3 {
            let has_ttl = rng.range_u64(5) != 0;
            let op_obs = match rng.range_u64(4) {
                0 => None,
                1 => Some(100),
                2 => Some(101),
                _ => Some(50),
            };
            let ttl_obs = match rng.range_u64(5) {
                0 => None,
                1 => Some(50),
                2 => Some(100),
                3 => Some(101),
                _ => Some(60),
            };
            WaitSpec {
                kind: u8::from(rng.range_u64(6) != 0),
                op_lim: 100,
                op_obs,
                has_ttl,
                ttl_lim: 100,
                ttl_obs,
            }
        } else if rng.next_bool() {
            wait_idle
        } else {
            WaitSpec {
                kind: 1,
                op_lim: 100,
                op_obs: if rng.range_u64(4) != 0 {
                    Some(50)
                } else {
                    Some(101)
                },
                has_ttl: false,
                ttl_lim: 0,
                ttl_obs: None,
            }
        };
        let sender_decl = rng.range_u64(5) != 0;
        let tie_match = rng.range_u64(5) != 0;
        let call_dl = if rng.range_u64(4) != 0 { 100 } else { 40 };
        let resp_cr = match rng.range_u64(4) {
            0 => None,
            1 => Some(10),
            2 => Some(u64::MAX - 5),
            _ => Some(40),
        };
        let resp_ttl = match rng.range_u64(4) {
            0 => None,
            1 => Some(0),
            2 => Some(20),
            _ => Some(100),
        };
        let img_len = if rng.range_u64(4) != 0 {
            plen
        } else {
            plen.saturating_sub(1)
        };
        let b29 = if rng.next_bool() { 0 } else { 1 };
        let b30 = if rng.next_bool() { 0 } else { 1 };
        let imm = rng.next_bool();

        cases.push(eval_pipe_case(
            format!("pipe_{idx:03}"),
            PipeParams {
                route,
                size,
                align,
                enc,
                wfp,
                wgen,
                wsel,
                path_kind,
                addr_mode,
                dcap,
                cap,
                init,
                generation,
                plen,
                pres,
                excl,
                fenc,
                has_fw,
                fwfp,
                fwgen,
                fwsel,
                wait,
                sender_decl,
                tie_match,
                call_dl,
                resp_cr,
                resp_ttl,
                img_len,
                b29,
                b30,
                imm,
            },
        )?);
    }
    Ok(cases)
}

#[derive(Debug, Clone, Copy)]
struct TxParams {
    route: u8,
    size: u32,
    align: u32,
    tp_kind: u8,
    addr: u64,
    talign: u64,
    rf: bool,
    st_kind: u8,
    cap_ov: u64,
    frame: FrameFields,
}

fn eval_tx_case(id: String, p: TxParams) -> Result<DrtCase, String> {
    let layout =
        NativeLayout::new(p.size, p.align).map_err(|_| format!("tx {id}: non-pow2 align"))?;
    let route = route_from_code(p.route);
    let is_plain = matches!(route, NativeProfile::Plain);
    let enc = if is_plain { 0 } else { 0xf001 };
    let valid_span = [FieldSpan {
        offset: 0,
        size: p.size,
    }];
    let spans: Option<&[FieldSpan]> = if is_plain {
        None
    } else if p.size == 0 {
        Some(&[])
    } else {
        Some(&valid_span)
    };
    let senders: &[DataId] = if is_plain { &[] } else { &DECLARED_ONE };
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans,
        },
        encoding: EncodingEvidence {
            encoding_id: enc,
            registry: if is_plain {
                RegistryState::Unselected
            } else {
                RegistryState::Registered(enc)
            },
        },
        access: AccessEvidence {
            path: AccessPath::Direct(PeerCompatibility {
                writer_level: Some(3),
                reader_level: 2,
                sharing: SharingMode::OneWay,
                service_level: 2,
            }),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 7,
            generation: 0,
            selector: None,
        },
        declared_senders: senders,
    };
    let wire = NativeWire::setup(&setup)
        .map_err(|e| format!("tx {id}: setup unexpectedly failed: {e}"))?;
    let tp = match p.tp_kind % 3 {
        0 => TransmitPath::ZeroCopy,
        1 => TransmitPath::Owned,
        _ => TransmitPath::Forwarding {
            address: p.addr,
            alignment: p.talign,
            mechanism: if p.rf {
                CopyMechanism::RaceFree
            } else {
                CopyMechanism::Racing
            },
        },
    };
    let state = match p.st_kind % 5 {
        0 => TransmitState::Pending,
        1 => TransmitState::Granted {
            path: tp,
            capacity: p.cap_ov,
        },
        2 => TransmitState::Initialized {
            path: tp,
            written: u64::try_from(p.frame.len).unwrap_or(0),
            branch: AccessBranch::Value,
        },
        3 => TransmitState::Sent { copies: 0 },
        _ => TransmitState::Returned,
    };
    let bytes = mk_frame_bytes(p.frame);

    let input = format!(
        "tx {id} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} 0",
        p.route % 4,
        p.size,
        p.align,
        p.tp_kind % 3,
        p.addr,
        p.talign,
        b_str(p.rf),
        p.st_kind % 5,
        p.cap_ov,
        p.frame.len,
        p.frame.b4,
        p.frame.b28,
        p.frame.b29,
        p.frame.b30,
        p.frame.b32,
        p.frame.b33,
        p.frame.b39
    );

    let fwd_ok = tp.forwarding_ok(&layout, route.header_len());
    let grant_str = match state.grant(&wire, tp) {
        Ok(TransmitState::Granted { capacity, .. }) => format!("ok:{capacity}"),
        Ok(_) => return Err(format!("tx {id}: grant returned non-Granted")),
        Err(_) => "err".to_owned(),
    };
    let write_str = match state.write_once(&wire, &bytes) {
        Ok(TransmitState::Initialized {
            written, branch, ..
        }) => {
            format!("ok:{written}:{}", branch_str(branch))
        }
        Ok(_) => return Err(format!("tx {id}: write_once returned non-Initialized")),
        Err(_) => "err".to_owned(),
    };
    let xmit_str = match state.transmit() {
        Ok(TransmitState::Sent { copies }) => format!("ok:{copies}"),
        Ok(_) => return Err(format!("tx {id}: transmit returned non-Sent")),
        Err(_) => "err".to_owned(),
    };
    let aband_str = match state.abandon() {
        Ok(TransmitState::Returned) => "ok".to_owned(),
        Ok(_) => return Err(format!("tx {id}: abandon returned non-Returned")),
        Err(_) => "err".to_owned(),
    };

    let rust_verdict = format!(
        "tx {id} {} {grant_str} {write_str} {xmit_str} {aband_str}",
        b_str(fwd_ok)
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_tx_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(60);
    let valid_hdr_only = FrameFields {
        len: 48,
        b4: 48,
        b28: 3,
        b29: 1,
        b30: 5,
        b32: 0,
        b33: 0,
        b39: 0,
    };
    let valid_ctrl_only = FrameFields {
        len: 48,
        b4: 48,
        b28: 3,
        b29: 2,
        b30: 10,
        b32: 3,
        b33: 0,
        b39: 0,
    };
    let bad_reserved_39 = FrameFields {
        len: 48,
        b4: 48,
        b28: 3,
        b29: 1,
        b30: 5,
        b32: 0,
        b33: 0,
        b39: 1,
    };
    let bad_len_field = FrameFields {
        len: 48,
        b4: 49,
        b28: 3,
        b29: 1,
        b30: 5,
        b32: 0,
        b33: 0,
        b39: 0,
    };
    let trunc_47 = FrameFields {
        len: 47,
        b4: 48,
        b28: 3,
        b29: 1,
        b30: 5,
        b32: 0,
        b33: 0,
        b39: 0,
    };
    let val_56 = FrameFields {
        len: 56,
        b4: 56,
        b28: 3,
        b29: 0,
        b30: 0,
        b32: 0,
        b33: 0,
        b39: 0,
    };

    let boundaries = [
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 0,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: valid_hdr_only,
        },
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 1,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: valid_ctrl_only,
        },
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 0,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: bad_reserved_39,
        },
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 0,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: bad_len_field,
        },
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 0,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: trunc_47,
        },
        TxParams {
            route: 0,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 12,
            talign: 4,
            rf: true,
            st_kind: 1,
            cap_ov: 8,
            frame: FrameFields {
                len: 8,
                b4: 0,
                b28: 0,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
        TxParams {
            route: 3,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 12,
            talign: 4,
            rf: true,
            st_kind: 1,
            cap_ov: 56,
            frame: val_56,
        },
        TxParams {
            route: 0,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 0,
            talign: 8,
            rf: true,
            st_kind: 2,
            cap_ov: 8,
            frame: val_56,
        },
        TxParams {
            route: 0,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 64,
            talign: 0,
            rf: true,
            st_kind: 2,
            cap_ov: 8,
            frame: val_56,
        },
        TxParams {
            route: 0,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 64,
            talign: 8,
            rf: false,
            st_kind: 2,
            cap_ov: 8,
            frame: val_56,
        },
        TxParams {
            route: 1,
            size: 8,
            align: 8,
            tp_kind: 0,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 0,
            cap_ov: 40,
            frame: FrameFields {
                len: 40,
                b4: 40,
                b28: 1,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
        TxParams {
            route: 1,
            size: 8,
            align: 8,
            tp_kind: 2,
            addr: 64,
            talign: 8,
            rf: true,
            st_kind: 2,
            cap_ov: 40,
            frame: FrameFields {
                len: 40,
                b4: 40,
                b28: 1,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
        TxParams {
            route: 1,
            size: 8,
            align: 8,
            tp_kind: 1,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 3,
            cap_ov: 40,
            frame: FrameFields {
                len: 40,
                b4: 40,
                b28: 1,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
        TxParams {
            route: 1,
            size: 8,
            align: 8,
            tp_kind: 1,
            addr: 0,
            talign: 0,
            rf: true,
            st_kind: 4,
            cap_ov: 40,
            frame: FrameFields {
                len: 40,
                b4: 40,
                b28: 1,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
    ];

    for (idx, p) in boundaries.into_iter().enumerate() {
        cases.push(eval_tx_case(format!("tx_{idx:03}"), p)?);
    }

    while cases.len() < 60 {
        let idx = cases.len();
        let route = (rng.next_u64() % 4) as u8;
        let align = POW2_ALIGNS.get(rng.range_usize(4)).copied().unwrap_or(8);
        let size = u32::try_from(rng.range_u64(4)).unwrap_or(1) * align;
        let hdr: usize = match route {
            0 => 0,
            1 => 32,
            _ => 48,
        };
        let align_usize = usize::try_from(align).unwrap_or(1);
        let off = hdr.div_ceil(align_usize) * align_usize;
        let ext = off + usize::try_from(size).unwrap_or(0);
        let tp_kind = (rng.next_u64() % 3) as u8;
        let addr = match rng.range_u64(5) {
            0 => 0,
            1 => 12,
            2 => 64,
            3 => 128,
            _ => rng.range_u64(256),
        };
        let talign = match rng.range_u64(4) {
            0 => 0,
            1 => 4,
            2 => 8,
            _ => 16,
        };
        let rf = rng.range_u64(4) != 0;
        let st_kind = (rng.next_u64() % 5) as u8;
        let cap_ov = if rng.range_u64(4) != 0 {
            u64::try_from(ext).unwrap_or(0)
        } else {
            u64::try_from(ext + 8).unwrap_or(0)
        };
        let flen = match rng.range_u64(5) {
            0 | 1 => ext,
            2 => 48,
            3 => 47,
            _ => hdr.saturating_sub(1),
        };
        let b28 = if rng.next_bool() { 3 } else { 1 };
        let b29 = (rng.next_u64() % 5) as u8;
        let b30 = match b29 {
            0 => 0,
            1 => u16::try_from(rng.range_u64(18)).unwrap_or(1),
            2 | 3 => {
                if rng.next_bool() {
                    10
                } else {
                    11
                }
            }
            _ => 0,
        };
        let b32 = match b29 {
            2 | 3 => (rng.next_u64() % 9) as u8,
            _ => {
                if rng.next_bool() {
                    0
                } else {
                    1
                }
            }
        };
        let b33 = u8::from(rng.range_u64(5) == 0);
        let b39 = u8::from(rng.range_u64(5) == 0);
        let b4 = if rng.next_bool() {
            48
        } else {
            u32::try_from(flen).unwrap_or(0)
        };
        cases.push(eval_tx_case(
            format!("tx_{idx:03}"),
            TxParams {
                route,
                size,
                align,
                tp_kind,
                addr,
                talign,
                rf,
                st_kind,
                cap_ov,
                frame: FrameFields {
                    len: flen,
                    b4,
                    b28,
                    b29,
                    b30,
                    b32,
                    b33,
                    b39,
                },
            },
        )?);
    }
    Ok(cases)
}

#[derive(Debug, Clone, Copy)]
enum ProtMut {
    Clean,
    MutateGapAndPadding,
    FlipCoveredByte,
    FlipHeaderByte,
    WrongDeclaredId,
    UndeclaredId,
    MisaddressedClient,
    StaleIncarnation,
    WrongCallCounter,
    OuterStatusMismatch,
    HeaderOnlyFailed,
    HeaderOnlyFinalRefusal,
    HeaderOnlyAdvisoryRefusal,
    ValueBranchRowMismatch,
    PlainProfileRefused,
}

#[derive(Debug, Clone, Copy)]
struct ProtParams {
    route: u8,
    align: u32,
    counter: u64,
    inc: u128,
    mutation: ProtMut,
}

fn eval_prot_case(id: String, p: ProtParams) -> Result<DrtCase, String> {
    let route = if matches!(p.mutation, ProtMut::PlainProfileRefused) {
        NativeProfile::Plain
    } else {
        match p.route % 3 {
            0 => NativeProfile::Topic,
            1 => NativeProfile::Request,
            _ => NativeProfile::Response,
        }
    };
    let spans = [
        FieldSpan { offset: 0, size: 8 },
        FieldSpan {
            offset: 16,
            size: 8,
        },
    ];
    let layout = NativeLayout::new(32, p.align).map_err(|e| format!("prot {id}: {e}"))?;
    let is_plain = matches!(route, NativeProfile::Plain);
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            spans: if is_plain { None } else { Some(&spans) },
        },
        encoding: EncodingEvidence {
            encoding_id: if is_plain { 0 } else { 0xf001 },
            registry: if is_plain {
                RegistryState::Unselected
            } else {
                RegistryState::Registered(0xf001)
            },
        },
        access: AccessEvidence {
            path: AccessPath::Direct(PeerCompatibility {
                writer_level: Some(3),
                reader_level: 2,
                sharing: SharingMode::OneWay,
                service_level: 2,
            }),
            copy_service: None,
        },
        writer: WriterRequirement {
            fingerprint: 0xabcd,
            generation: 7,
            selector: None,
        },
        declared_senders: if is_plain { &[] } else { &DECLARED_TWO },
    };
    let wire = NativeWire::setup(&setup).map_err(|e| format!("prot {id}: setup failed: {e}"))?;

    let hdr_len = usize::try_from(route.header_len()).unwrap_or(0);
    let val_off = usize::try_from(layout.value_offset(route.header_len())).unwrap_or(0);
    let outer_len = val_off.saturating_add(32);

    let sent_stamp = SequenceStamp::new(
        SequenceCounter::new(p.counter).map_err(|e| format!("{e}"))?,
        Incarnation::new(p.inc).map_err(|e| format!("{e}"))?,
    );
    let wire_stamp = match p.mutation {
        ProtMut::StaleIncarnation => SequenceStamp::new(
            SequenceCounter::new(p.counter).map_err(|e| format!("{e}"))?,
            Incarnation::new(p.inc.wrapping_add(1)).map_err(|e| format!("{e}"))?,
        ),
        ProtMut::WrongCallCounter => SequenceStamp::new(
            SequenceCounter::new(p.counter.wrapping_add(1)).map_err(|e| format!("{e}"))?,
            Incarnation::new(p.inc).map_err(|e| format!("{e}"))?,
        ),
        _ => sent_stamp,
    };
    let wire_sender = match p.mutation {
        ProtMut::WrongDeclaredId => SENDER_B,
        ProtMut::UndeclaredId => UNDECLARED,
        _ => SENDER_A,
    };
    let wire_client = if matches!(p.mutation, ProtMut::MisaddressedClient) {
        DataId::new(0x9999_9999)
    } else {
        CLIENT_ID
    };
    let not_found = RefusalCode::from_code(UCode::NotFound)
        .ok_or_else(|| "missing NotFound refusal code".to_owned())?;
    let (frame_len, outcome, outer_status, needs_writer) = match (route, p.mutation) {
        (NativeProfile::Response, ProtMut::HeaderOnlyFailed) => (
            48usize,
            ReplyOutcome::Failed(not_found),
            UStatusCode::NOT_FOUND,
            false,
        ),
        (NativeProfile::Response, ProtMut::HeaderOnlyFinalRefusal) => (
            48usize,
            ReplyOutcome::FinalRefusal(RefusalKind::Duplicate),
            UStatusCode::ABORTED,
            false,
        ),
        (NativeProfile::Response, ProtMut::HeaderOnlyAdvisoryRefusal) => (
            48usize,
            ReplyOutcome::AdvisoryRefusal(RefusalKind::Contended),
            UStatusCode::ABORTED,
            false,
        ),
        (NativeProfile::Response, ProtMut::ValueBranchRowMismatch) => (
            outer_len,
            ReplyOutcome::Failed(not_found),
            UStatusCode::OK,
            true,
        ),
        (NativeProfile::Response, ProtMut::OuterStatusMismatch) => {
            (outer_len, ReplyOutcome::Value, UStatusCode::INTERNAL, true)
        }
        _ => (outer_len, ReplyOutcome::Value, UStatusCode::OK, true),
    };

    let mut buf = AlignedBuf([0x5Au8; 160]);
    if frame_len == outer_len {
        copy_into(&mut buf.0, val_off, b"SPAN_001");
        copy_into(&mut buf.0, val_off.saturating_add(16), b"SPAN_002");
    }
    if !is_plain {
        let is_hdr_only = frame_len == 48 && matches!(route, NativeProfile::Response);
        let body = if is_hdr_only {
            &[][..]
        } else {
            buf.0.get(hdr_len..outer_len).unwrap_or(&[])
        };
        let cov = if is_hdr_only {
            &[][..]
        } else {
            wire.covered_spans()
        };
        let hdr_bytes: Vec<u8> = match route {
            NativeProfile::Topic => E2eProfile1::protect_origin_spans(
                OriginKind::Topic,
                wire_sender,
                wire_stamp,
                body,
                cov,
            )
            .map_err(|e| format!("prot {id}: seal topic: {e}"))?
            .as_bytes()
            .to_vec(),
            NativeProfile::Request => E2eProfile1::protect_origin_spans(
                OriginKind::Request,
                wire_sender,
                wire_stamp,
                body,
                cov,
            )
            .map_err(|e| format!("prot {id}: seal req: {e}"))?
            .as_bytes()
            .to_vec(),
            NativeProfile::Response => E2eProfile1::protect_reply_spans(
                &ReplyDescriptor {
                    server_id: wire_sender,
                    client_id: wire_client,
                    sent_stamp: wire_stamp,
                    outcome,
                },
                body,
                cov,
            )
            .map_err(|e| format!("prot {id}: seal resp: {e}"))?
            .as_bytes()
            .to_vec(),
            NativeProfile::Plain => Vec::new(),
        };
        copy_into(&mut buf.0, 0, &hdr_bytes);
    }

    match p.mutation {
        ProtMut::MutateGapAndPadding => {
            if frame_len == outer_len {
                for idx in hdr_len..val_off {
                    if let Some(b) = buf.0.get_mut(idx) {
                        *b ^= 0xff;
                    }
                }
                for idx in val_off.saturating_add(8)..val_off.saturating_add(16) {
                    if let Some(b) = buf.0.get_mut(idx) {
                        *b ^= 0xff;
                    }
                }
                for idx in val_off.saturating_add(24)..val_off.saturating_add(32) {
                    if let Some(b) = buf.0.get_mut(idx) {
                        *b ^= 0xff;
                    }
                }
            }
        }
        ProtMut::FlipCoveredByte => {
            if frame_len == outer_len {
                if let Some(b) = buf.0.get_mut(val_off.saturating_add(17)) {
                    *b ^= 0x01;
                }
            } else if let Some(b) = buf.0.get_mut(40) {
                *b ^= 0x01;
            }
        }
        ProtMut::FlipHeaderByte => {
            if let Some(b) = buf.0.get_mut(10) {
                *b ^= 0x80;
            }
        }
        _ => {}
    }

    let slice = buf.0.get(..frame_len).unwrap_or(&[]);
    let frame = ArrivalFrame::from_lease_evidence(
        LeaseEvidence {
            payload_base: slice.as_ptr().addr(),
            payload_align: p.align,
            extent: u32::try_from(frame_len).unwrap_or(0),
            initialized_len: u32::try_from(frame_len).unwrap_or(0),
            generation: 1,
            access_class: LoanAccessClass::Held,
        },
        u64::try_from(frame_len).unwrap_or(0),
        PayloadPresence::Present,
        if is_plain { 0 } else { 0xf001 },
        if needs_writer {
            Some(WriterEvidence {
                fingerprint: 0xabcd,
                generation: 7,
                selector: None,
            })
        } else {
            None
        },
    )
    .map_err(|e| format!("prot {id}: frame ctor: {e}"))?;

    let timely = DeadlineBound {
        limit: 100,
        observed: Some(50),
    };
    let tenure = CallTenure {
        method: 0x8001,
        request_id: 9,
        generation: 2,
    };
    let check = match route {
        NativeProfile::Plain => ScreenCheck::plain(WaitPolicy::Idle),
        NativeProfile::Topic | NativeProfile::Request => {
            ScreenCheck::ingress(WaitPolicy::Idle, SENDER_A)
        }
        NativeProfile::Response => ScreenCheck::response(
            WaitPolicy::Bounded {
                operation: timely,
                ttl: Some(timely),
            },
            SENDER_A,
            ResponseScreen {
                call: PendingCall {
                    tenure,
                    route_method: 0x8001,
                    state: CallState::Open,
                    deadline: 100,
                    reply: ReplyExpectation {
                        client_id: CLIENT_ID,
                        sent_stamp,
                        outer_commstatus: outer_status,
                    },
                },
                observed: tenure,
                response_created: None,
                response_ttl: None,
            },
        ),
    };

    let adm = wire
        .screen(&frame, &check)
        .map_err(|e| format!("prot {id}: screen: {e}"))?
        .preflight(slice)
        .map_err(|e| format!("prot {id}: preflight: {e}"))?;
    let route_code: u8 = match route {
        NativeProfile::Plain => 0,
        NativeProfile::Topic => 1,
        NativeProfile::Request => 2,
        NativeProfile::Response => 3,
    };
    let input = format!(
        "prot {id} {route_code} 32 {} {} {} {} {} {} {} {} {}",
        p.align,
        SENDER_A.raw,
        SENDER_B.raw,
        CLIENT_ID.raw,
        sent_stamp.counter.get(),
        sent_stamp.incarnation.get(),
        outer_status.raw_code(),
        hex_encode(slice),
        b_str(adm.plain_image().is_none()),
    );

    let rust_verdict = match NativeLease::issue_protected(adm) {
        Err(be) => format!("prot {id} err:{}", borrow_err_str(be)),
        Ok(lease) => {
            let mut covered_bytes = Vec::new();
            for i in 0..lease.span_count() {
                if let Some(sp) = lease.span(i) {
                    covered_bytes.extend_from_slice(sp);
                }
            }
            let hlen = lease.header_len();
            let o1 = lease.owner();
            let o2 = lease.release(ReturnTiming::Immediate).owner();
            format!(
                "prot {id} ok:{hlen}:{}:{}:{}",
                owner_str(o1),
                owner_str(o2),
                hex_encode(&covered_bytes)
            )
        }
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_prot_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(100);
    let fixed_muts = [
        ProtMut::Clean,
        ProtMut::MutateGapAndPadding,
        ProtMut::FlipCoveredByte,
        ProtMut::FlipHeaderByte,
        ProtMut::WrongDeclaredId,
        ProtMut::UndeclaredId,
    ];
    for route in 0..3u8 {
        for &align in &[8u32, 64u32] {
            for &m in &fixed_muts {
                let idx = cases.len();
                cases.push(eval_prot_case(
                    format!("prot_{idx:03}"),
                    ProtParams {
                        route,
                        align,
                        counter: u64::try_from(idx + 1).unwrap_or(1),
                        inc: 0x0011_2233_4455_6677_8899u128 + u128::try_from(idx).unwrap_or(0),
                        mutation: m,
                    },
                )?);
            }
        }
    }
    let resp_muts = [
        ProtMut::MisaddressedClient,
        ProtMut::StaleIncarnation,
        ProtMut::WrongCallCounter,
        ProtMut::OuterStatusMismatch,
        ProtMut::HeaderOnlyFailed,
        ProtMut::HeaderOnlyFinalRefusal,
        ProtMut::HeaderOnlyAdvisoryRefusal,
        ProtMut::ValueBranchRowMismatch,
        ProtMut::PlainProfileRefused,
    ];
    for &m in &resp_muts {
        let idx = cases.len();
        cases.push(eval_prot_case(
            format!("prot_{idx:03}"),
            ProtParams {
                route: 2,
                align: 64,
                counter: u64::try_from(idx + 100).unwrap_or(100),
                inc: 0x1234_5678_9abc_def0_1122u128,
                mutation: m,
            },
        )?);
    }

    let aligns = [8u32, 16, 32, 64];
    while cases.len() < 100 {
        let idx = cases.len();
        let route = (rng.next_u64() % 3) as u8;
        let align = aligns
            .get(rng.range_usize(aligns.len()))
            .copied()
            .unwrap_or(64);
        let counter = rng.next_u64() & 0x0000_ffff_ffff_ffff;
        let inc = (u128::from(rng.next_u64()) << 16) | u128::from(rng.next_u64() & 0xffff);
        let mutation = match rng.range_u64(15) {
            0..=3 => ProtMut::Clean,
            4..=6 => ProtMut::MutateGapAndPadding,
            7 => ProtMut::FlipCoveredByte,
            8 => ProtMut::FlipHeaderByte,
            9 => ProtMut::WrongDeclaredId,
            10 => ProtMut::UndeclaredId,
            11 if route == 2 => ProtMut::MisaddressedClient,
            12 if route == 2 => ProtMut::StaleIncarnation,
            13 if route == 2 => ProtMut::WrongCallCounter,
            14 if route == 2 => ProtMut::HeaderOnlyFailed,
            _ => ProtMut::MutateGapAndPadding,
        };
        cases.push(eval_prot_case(
            format!("prot_{idx:03}"),
            ProtParams {
                route,
                align,
                counter,
                inc,
                mutation,
            },
        )?);
    }
    Ok(cases)
}

/// Build the complete deterministic 760-vector DRT corpus and evaluate every vector in Rust.
///
/// # Errors
///
/// Returns an error string if internal vector generation fails a precondition.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut corpus = Vec::with_capacity(TOTAL_VECTORS);
    corpus.extend(generate_geom_cases(&mut rng));
    corpus.extend(generate_setup_cases(&mut rng)?);
    corpus.extend(generate_access_cases(&mut rng)?);
    corpus.extend(generate_branch_cases(&mut rng)?);
    corpus.extend(generate_wait_cases(&mut rng));
    corpus.extend(generate_pipe_cases(&mut rng)?);
    corpus.extend(generate_tx_cases(&mut rng)?);
    corpus.extend(generate_prot_cases(&mut rng)?);
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "corpus size mismatch: expected {TOTAL_VECTORS}, got {}",
            corpus.len()
        ));
    }
    Ok(corpus)
}

/// Invoke the compiled Lean 4 `up-wire-native-drt` binary on `inputs` and collect one verdict
/// line per input line.
///
/// # Errors
///
/// Returns an error if the oracle cannot be spawned, exits non-zero, or returns a mismatched
/// line count.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "Lean oracle stdin was not piped".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing vector to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle stdout was not valid UTF-8: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single Rust verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let baseline: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let mut mutated = baseline.clone();
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 4 deliberately perturbed adversarial inputs to the LIVE
/// Lean oracle vs unperturbed Rust evaluations and verify all 4 diverge (proving the Lean oracle
/// actively computes real spec verdicts rather than echoing or rubber-stamping).
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 4 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    let valid_geom = eval_geom_case("neg_geom".to_owned(), 4, 16, 8, 32, 8192, &[]);
    let bad_geom_in = "geom neg_geom 4 16 3 32 8192 0";

    let valid_setup = eval_setup_case(
        "neg_setup".to_owned(),
        SetupParams {
            route: 1,
            ceil: 8192,
            size: 8,
            align: 8,
            agree: true,
            decl: true,
            rel: 0,
            enc: 0xf001,
            reg_kind: 2,
            reg_id: 0xf001,
            path: PathSpec {
                kind: 1,
                p1: 4096,
                p2: 4096,
                p3: 1,
                p4: 1,
                p5: 0,
                svc: None,
            },
        },
    )?;
    let bad_setup_in = format!(
        "setup neg_setup 1 8192 8 8 1 1 0 {} 2 {} 1 {} 16 1 1 0 0 0 0",
        0xf001u16,
        0xf001u16,
        u64::MAX - 7
    );

    let valid_branch = eval_branch_case(
        "neg_branch".to_owned(),
        BranchParams {
            route: 3,
            size: 0,
            align: 8,
            outer_len: 48,
            ext_code: 2,
            frame: FrameFields {
                len: 48,
                b4: 48,
                b28: 3,
                b29: 0,
                b30: 0,
                b32: 0,
                b33: 0,
                b39: 0,
            },
        },
    )?;
    let bad_branch_in = "branch neg_branch 3 0 8 48 2 47 48 3 0 0 0 0 0 0";

    let valid_wait = eval_wait_case(
        "neg_wait".to_owned(),
        WaitParams {
            route: 0,
            wait: WaitSpec {
                kind: 1,
                op_lim: 10,
                op_obs: Some(10),
                has_ttl: false,
                ttl_lim: 0,
                ttl_obs: None,
            },
            sig: 0,
            prog: 0,
            nested: 0,
            owner: 0,
            imm: true,
            shape: 0,
        },
    );
    let bad_wait_in = "wait neg_wait 0 1 10 11 0 0 - 0 0 0 0 1 0 0";

    let rust_cases = [valid_geom, valid_setup, valid_branch, valid_wait];
    let perturbed_inputs = [
        bad_geom_in,
        bad_setup_in.as_str(),
        bad_branch_in,
        bad_wait_in,
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed_inputs)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Parse a DRT `--seed` argument in decimal or `0x`/`0X`-prefixed hexadecimal.
///
/// # Errors
///
/// Returns a diagnostic string if `raw` is not a valid `u64` in decimal or `0x`/`0X` hex.
pub fn parse_seed(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        if hex.is_empty() || hex.starts_with('+') || hex.starts_with('-') {
            return Err(format!("invalid --seed hex value '{raw}'"));
        }
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid --seed hex value '{raw}': {e}"))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|e| format!("invalid --seed value '{raw}': {e}"))
    }
}

/// Resolve the default path to the compiled Lean oracle binary (`proofs/.lake/build/bin/up-wire-native-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_WIRE_NATIVE_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../proofs/.lake/build/bin/up-wire-native-drt")
}

/// Run the full 760-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}

#[cfg(test)]
mod tests {
    use super::{DEFAULT_SEED, parse_seed};

    #[test]
    fn parse_seed_accepts_decimal_and_hex() {
        assert_eq!(parse_seed("0"), Ok(0));
        assert_eq!(parse_seed("42"), Ok(42));
        assert_eq!(parse_seed(&u64::MAX.to_string()), Ok(u64::MAX));
        assert_eq!(
            parse_seed(&format!("0x{DEFAULT_SEED:016x}")),
            Ok(DEFAULT_SEED)
        );
        assert_eq!(
            parse_seed(&format!("0X{DEFAULT_SEED:016X}")),
            Ok(DEFAULT_SEED)
        );
        assert_eq!(parse_seed("0x0"), Ok(0));
        assert_eq!(parse_seed("0Xffffffffffffffff"), Ok(u64::MAX));
        assert_eq!(parse_seed("  0x1a2B  "), Ok(0x1a2b));
    }

    #[test]
    fn parse_seed_rejects_malformed_and_overflow() {
        assert!(parse_seed("").is_err());
        assert!(parse_seed("0x").is_err());
        assert!(parse_seed("0X").is_err());
        assert!(parse_seed("0x+1").is_err());
        assert!(parse_seed("0x-1").is_err());
        assert!(parse_seed("0x10000000000000000").is_err());
        assert!(parse_seed("0xzz").is_err());
        assert!(parse_seed("-1").is_err());
        assert!(parse_seed("not_a_seed").is_err());
    }
}
