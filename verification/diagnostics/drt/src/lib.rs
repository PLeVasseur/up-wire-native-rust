// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for `up-wire-native`.
//!
//! Generates 660 deterministic randomized + adversarial boundary vectors across layout geometry,
//! route setup precedence, storage/access-path overflow checks, truncation/branch selection,
//! deadline waits, full screen-to-lease pipelines, and single-use transmit storage, evaluates
//! every vector through `up-wire-native`, and cross-checks 100% verdict-for-verdict agreement
//! against the compiled Lean 4 `up-wire-native-drt` oracle (`UPProtocol.Spec.Wires.{Native,Lease}`
//! and `UPProtocol.Spec.Profile.Wires.Native`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_wire_native::{
    AccessBranch, AccessEvidence, AccessPath, AdmittedExtent, ArrivalFrame, BorrowError,
    CallTieCheck, CopyMechanism, CopyPlan, CopyPreparation, CopyService, DeadlineBound,
    DeclarationCheck, EncodingEvidence, ExtentCeiling, FieldSpan, LayoutAgreement, LayoutEvidence,
    NativeLayout, NativeLease, NativeProfile, NativeWire, NativeWireError, PayloadPresence,
    PeerCompatibility, RegistryState, ReleaseCheck, ReturnStatus, ReturnTiming, ScalarKind,
    ScreenCheck, SenderMembership, SharingMode, StagingBuffer, StorageKey, StorageReservation,
    TransmitPath, TransmitState, VerifiedShape, WaitPolicy, WaitProgress, WaitSignal, WireSetup,
    WriterEvidence, WriterExclusion, WriterRequirement,
};

/// Fixed seed (`"UPWIRENA"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5749_5245_4e41;

/// Minimum total vector count enforced by the DRT harness.
pub const TOTAL_VECTORS: usize = 660;

const POW2_ALIGNS: [u32; 9] = [1, 2, 4, 8, 16, 32, 64, 128, 4096];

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

fn mk_frame_bytes(f: FrameFields) -> Vec<u8> {
    let mut out = vec![0u8; f.len];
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
    // 25 explicit boundary & adversarial geometry vectors.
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
            release: match p.rel % 3 {
                0 => ReleaseCheck::Complete,
                1 => ReleaseCheck::Missing,
                _ => ReleaseCheck::Inconsistent,
            },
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
        Ok(_) => "ok".to_owned(),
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
        p1: u64::MAX - 63, // divisible by 1, wait: u64::MAX - 63 = 2^64 - 64, divisible by 64!
        p2: 63,            // dest + cap = u64::MAX (non-wrapping!)
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };
    let wrap_by_one_copy = PathSpec {
        kind: 1,
        p1: u64::MAX - 63, // 2^64 - 64, aligned to 64
        p2: 64,            // dest + cap = 2^64 (wraps by 1!)
        p3: 1,
        p4: 1,
        p5: 0,
        svc: None,
    };

    let boundaries = [
        // Valid Plain (enc=0 and enc=0xf000..=0xfffe)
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
        // Plain bad enc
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
        // Protected out-of-range Registered(0xffff) and Registered(0xefff)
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
        // Valid protected Topic, Request, Response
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
        // Extent ceiling boundary (exact vs +1)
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
        // 64-bit copy-destination overflow boundaries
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
        // Precedence collisions (every failure vs next gate)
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
        // Keep `size` a multiple of `align` whenever `decl` is true so `Identity.structured` holds.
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
    base: u64,
    cap: u64,
    init: u64,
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
    let frame = ArrivalFrame {
        base: p.base,
        capacity: p.cap,
        initialized: p.init,
        generation: p.generation,
        payload_len: p.plen,
        presence: if p.pres {
            PayloadPresence::Present
        } else {
            PayloadPresence::Absent
        },
        exclusion: if p.excl {
            WriterExclusion::Exclusive
        } else {
            WriterExclusion::Shared
        },
        encoding_id: 0,
        writer: None,
    };
    let staged = match p.staged_code % 4 {
        0 => None,
        1 => Some(AdmittedExtent::Value),
        2 => Some(AdmittedExtent::HeaderOnly),
        _ => Some(AdmittedExtent::EqualExtent),
    };
    let plan = CopyPlan::record(staged, p.wlen);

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

    let st_ok = frame.storage_ok();
    let pm_ok = path.permits(&layout, &frame, svc);
    let prof_legal = if st_ok && pm_ok { "1" } else { "na" };
    let judged = path.judged_address(&frame);
    let key = StorageKey::for_frame(&frame, &path);
    let sh = plan.staged_header_bytes();
    let cp = plan.copied_payload_bytes();

    let rust_verdict = format!(
        "access {id} {} {} {prof_legal} {judged} {} {} {} {} {}",
        b_str(st_ok),
        b_str(pm_ok),
        key.base(),
        key.generation(),
        key.backing(),
        opt_u64_out(sh),
        opt_u64_out(cp)
    );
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
        // Null base refused even for 0-byte present payload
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
        // Present 0-byte payload at non-null base accepted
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
        // Base + cap wrapping boundaries
        AccessParams {
            size: 8,
            align: 8,
            path: direct_ok,
            base: u64::MAX,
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
            base: u64::MAX,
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
            base: u64::MAX - 63,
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
            base: u64::MAX - 64,
            cap: 64,
            init: 64,
            generation: 6,
            plen: 8,
            pres: true,
            excl: true,
            staged_code: 1,
            wlen: Some(8),
        },
        // Disjointness exact adjacency (dest=[1024,1088))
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
        // Aliased zero-cap copy (dest == base)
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
        // Copy dest wrapping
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
        // Absent payload / insufficient init / insufficient cap / Shared direct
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
        let base = match rng.range_u64(7) {
            0 => 0,
            1 => u64::MAX - 31,
            2 => 1024,
            3 => 1088,
            4 => 4096,
            _ => (rng.range_u64(64) + 1) * 64,
        };
        let cap = match rng.range_u64(5) {
            0 => 0,
            1 => 64,
            2 => 128,
            3 => 512,
            _ => rng.range_u64(256),
        };
        let init = if rng.next_bool() {
            cap
        } else {
            rng.range_u64(256)
        };
        let plen = if rng.next_bool() {
            rng.range_u64(cap.min(256) + 1)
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
    // Explicit truncation boundaries (`0, 1, 28, 29, 30, 31, 32, 47, 48, 49`) across routes & extents.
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
    // Exact boundary waits: Idle, exact tie (0==0, MAX==MAX), 1 past, None clock, Response w/ expired TTL.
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
struct PipeParams {
    route: u8,
    size: u32,
    align: u32,
    enc: u16,
    wfp: u64,
    wgen: u64,
    wsel: Option<u64>,
    path_kind: u8,
    dest: u64,
    dcap: u64,
    base: u64,
    cap: u64,
    init: u64,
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
    let access_path = if p.path_kind == 0 {
        AccessPath::Direct(PeerCompatibility {
            writer_level: Some(3),
            reader_level: 2,
            sharing: SharingMode::OneWay,
            service_level: 2,
        })
    } else {
        AccessPath::PrivateCopy(CopyPreparation {
            destination: p.dest,
            capacity: p.dcap,
            reservation: StorageReservation::Reserved,
            mechanism: CopyMechanism::RaceFree,
        })
    };
    let is_plain = matches!(route, NativeProfile::Plain);
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: if is_plain {
                ReleaseCheck::Missing
            } else {
                ReleaseCheck::Complete
            },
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
    };
    let wire = NativeWire::setup(&setup)
        .map_err(|e| format!("pipe {id}: setup unexpectedly failed: {e}"))?;

    let frame = ArrivalFrame {
        base: p.base,
        capacity: p.cap,
        initialized: p.init,
        generation: p.generation,
        payload_len: u64::try_from(p.plen).unwrap_or(0),
        presence: if p.pres {
            PayloadPresence::Present
        } else {
            PayloadPresence::Absent
        },
        exclusion: if p.excl {
            WriterExclusion::Exclusive
        } else {
            WriterExclusion::Shared
        },
        encoding_id: p.fenc,
        writer: if p.has_fw {
            Some(WriterEvidence {
                fingerprint: p.fwfp,
                generation: p.fwgen,
                selector: p.fwsel,
            })
        } else {
            None
        },
    };
    let check = ScreenCheck {
        wait: p.wait.to_rust(),
        sender: if p.sender_decl {
            SenderMembership::Declared
        } else {
            SenderMembership::Undeclared
        },
        call_tie: if p.tie_match {
            CallTieCheck::Matched
        } else {
            CallTieCheck::Unmatched
        },
        call_deadline: p.call_dl,
        response_created: p.resp_cr,
        response_ttl: p.resp_ttl,
    };
    let image = mk_frame_bytes(FrameFields {
        len: p.img_len,
        b4: 0,
        b28: 3,
        b29: p.b29,
        b30: p.b30,
        b32: 0,
        b33: 0,
        b39: 0,
    });
    let timing = if p.imm {
        ReturnTiming::Immediate
    } else {
        ReturnTiming::Later
    };

    let input = format!(
        "pipe {id} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} 0 0 0 0 0",
        p.route % 4,
        p.size,
        p.align,
        p.enc,
        p.wfp,
        p.wgen,
        opt_u64_in(p.wsel),
        p.path_kind,
        p.dest,
        p.dcap,
        p.base,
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
        p.img_len,
        p.b29,
        p.b30,
        b_str(p.imm)
    );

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
                match pa.postcopy(&image) {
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

    let unscr_stage = match wire.preflight(&frame, &image) {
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
        dest: 4096,
        dcap: 256,
        base: 256,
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
        // 0: Screened Plain direct -> Held -> Returned
        base_ok,
        // 1: Screened Plain PrivateCopy -> Held -> Deferred
        PipeParams {
            path_kind: 1,
            excl: false,
            imm: false,
            ..base_ok
        },
        // 2: Screened Topic -> ProtectedProfile at issue_plain
        PipeParams {
            route: 1,
            enc: 0xf001,
            fenc: 0xf001,
            plen: 40,
            img_len: 40,
            ..base_ok
        },
        // 3: Screened Request -> ProtectedProfile at issue_plain
        PipeParams {
            route: 2,
            enc: 0xf002,
            fenc: 0xf002,
            plen: 56,
            img_len: 56,
            ..base_ok
        },
        // 4: Screened Response Value -> ProtectedProfile
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            plen: 56,
            img_len: 56,
            wait: wait_resp_ok,
            ..base_ok
        },
        // 5: Screened Response HeaderOnly (unaligned base & missing writer still admitted!)
        PipeParams {
            route: 3,
            enc: 0xf003,
            fenc: 0xf003,
            base: 257,
            plen: 48,
            img_len: 48,
            has_fw: false,
            wait: wait_resp_ok,
            ..base_ok
        },
        // 6: Equal-extent Response (size=0, E=H=48) Value branch with bad writer -> Writer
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
        // 7: Equal-extent Response HeaderOnly branch (b29=1) with bad writer -> admitted -> ProtectedProfile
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
        // 8..14: Response gate precedence (Tie, Membership, Clock, Deadline, ResponseAge, Operation, Unprotected)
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
        // 15: Response age u64::MAX overflow (created + ttl > u64::MAX => NOT aged!)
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
        // 16: Response age ttl=Some(0) with created=None => NOT aged!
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
        // 17: Protected Topic inner-address overflow (`judgedAddress + offset > u64::MAX`)
        PipeParams {
            route: 1,
            size: 0,
            align: 1,
            enc: 0xf001,
            fenc: 0xf001,
            base: u64::MAX - 16,
            cap: 16,
            init: 16,
            plen: 32,
            img_len: 32,
            ..base_ok
        },
        // 18: Postcopy truncated image (img_len < plen)
        PipeParams {
            route: 0,
            plen: 8,
            img_len: 7,
            ..base_ok
        },
        // 19: Plain absent payload vs bad encoding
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
        // 20: Wrapping base + cap on Plain -> Storage
        PipeParams {
            route: 0,
            base: u64::MAX - 4,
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
        let align = POW2_ALIGNS.get(rng.range_usize(4)).copied().unwrap_or(8); // 1,2,4,8
        let size = u32::try_from(rng.range_u64(4)).unwrap_or(1) * align; // 0..24, multiple of align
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
        let dest = 4096u64;
        let dcap = 256u64;
        let base = match rng.range_u64(7) {
            0 => 0,
            1 => 256,
            2 => 257,           // misaligned for align >= 2
            3 => 4096,          // overlaps copy dest
            4 => u64::MAX - 15, // wraps with cap=64
            _ => 512,
        };
        let cap = match rng.range_u64(4) {
            0 => 128,
            1 => u64::try_from(ext).unwrap_or(64),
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
                dest,
                dcap,
                base,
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
    let setup = WireSetup {
        route,
        ceiling: ExtentCeiling::V1,
        value_layout: LayoutEvidence {
            value: layout,
            agreement: LayoutAgreement::Matching,
            declaration: DeclarationCheck::Flattened,
            release: if is_plain {
                ReleaseCheck::Missing
            } else {
                ReleaseCheck::Complete
            },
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
        // Valid HeaderOnly Failed and Control responses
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
        // Invalid reserved byte 39, invalid length field, truncated 47-byte frame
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
        // Forwarding alignment: aligned to transport (4) but NOT agreed (8) -> Plain OK, Protected refused!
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
        // Forwarding null addr / zero align / racing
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
        // All 5 phases (Pending, Granted, Initialized, Sent, Returned)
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

/// Build the complete deterministic 660-vector DRT corpus and evaluate every vector in Rust.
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
    // 1. Valid pow2 alignment (align=8) in Rust vs non-pow2 (align=3) in Lean.
    let valid_geom = eval_geom_case("neg_geom".to_owned(), 4, 16, 8, 32, 8192, &[]);
    let bad_geom_in = "geom neg_geom 4 16 3 32 8192 0";

    // 2. Non-wrapping copy destination in Rust vs wrapping copy destination in Lean.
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

    // 3. Complete 48-byte response frame in Rust vs truncated 47-byte response frame in Lean.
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

    // 4. Timely bounded wait in Rust vs expired bounded wait in Lean.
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

/// Run the full 660-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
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
