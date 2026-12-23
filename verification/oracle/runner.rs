// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-native C2 (up-verify-harness `check-oracle`).
//!
//! Reads `<case-id>\t<op>\t<arg>...` vectors (decimal integers) on stdin and prints one
//! `<case-id>\t<op>\tin=<fields>\tout=<result>\tbranch=<label>` row per case, driving only the
//! public API of the unmodified crate. `expand` derives the structured input fields of each family
//! (agreement, arrival frame, header image, wait, transport) from the primitive arguments with the
//! same arithmetic as `lean/Oracle.lean`, and the derived fields are printed as `in=`, so the
//! construction itself is cross-checked.

use std::io::{self, BufRead, Write};
use up_wire_native::*;

fn n(s: &str) -> u64 {
    s.parse().unwrap()
}
fn n32(s: &str) -> u32 {
    s.parse().unwrap()
}
fn n16(s: &str) -> u16 {
    s.parse().unwrap()
}
fn opt(s: &str) -> Option<u64> {
    if s == "-" {
        None
    } else {
        Some(n(s))
    }
}
fn opt32(s: &str) -> Option<u32> {
    if s == "-" {
        None
    } else {
        Some(n32(s))
    }
}
fn hex(s: &str) -> Vec<u8> {
    let b = &s.as_bytes()[1..];
    (0..b.len() / 2)
        .map(|i| {
            u8::from_str_radix(std::str::from_utf8(&b[2 * i..2 * i + 2]).unwrap(), 16).unwrap()
        })
        .collect()
}
fn b(x: bool) -> &'static str {
    if x {
        "1"
    } else {
        "0"
    }
}
fn profile(s: &str) -> NativeProfile {
    match n(s) {
        0 => NativeProfile::Plain,
        1 => NativeProfile::Topic,
        2 => NativeProfile::Request,
        _ => NativeProfile::Response,
    }
}
fn layout(sz: &str, al: &str) -> NativeLayout {
    NativeLayout::new(n32(sz), n32(al)).unwrap_or_else(|_| panic!("alignment zero"))
}
fn branch_str(x: AccessBranch) -> &'static str {
    match x {
        AccessBranch::Value => "value",
        AccessBranch::HeaderOnly => "headerOnly",
    }
}
fn extent_str(x: AdmittedExtent) -> &'static str {
    match x {
        AdmittedExtent::Value => "value",
        AdmittedExtent::HeaderOnly => "header",
        AdmittedExtent::EqualExtent => "tie",
    }
}
fn admitted(s: &str) -> AdmittedExtent {
    match n(s) {
        0 => AdmittedExtent::Value,
        1 => AdmittedExtent::HeaderOnly,
        _ => AdmittedExtent::EqualExtent,
    }
}
fn cause_str(e: NativeWireError) -> &'static str {
    match e {
        NativeWireError::Header => "header",
        NativeWireError::Layout => "layout",
        NativeWireError::Identifier => "identifier",
        NativeWireError::Extent => "extent",
        NativeWireError::Spans => "spans",
        NativeWireError::Path => "path",
        NativeWireError::MissingPayload => "missingPayload",
        NativeWireError::Encoding => "encoding",
        NativeWireError::Storage => "storage",
        NativeWireError::Length => "length",
        NativeWireError::Writer => "writer",
    }
}
fn path(f: &[&str], i: usize) -> AccessPath {
    if n(f[i]) == 0 {
        AccessPath::Direct(PeerCompatibility {
            writer_level: opt32(f[i + 1]),
            reader_level: n32(f[i + 2]),
            sharing: if n(f[i + 3]) == 1 {
                SharingMode::Bilateral
            } else {
                SharingMode::OneWay
            },
            service_level: n32(f[i + 4]),
        })
    } else {
        AccessPath::PrivateCopy(CopyPreparation {
            destination: n(f[i + 1]),
            capacity: n(f[i + 2]),
            reservation: if n(f[i + 3]) == 1 {
                StorageReservation::Reserved
            } else {
                StorageReservation::Unreserved
            },
            mechanism: if n(f[i + 4]) == 1 {
                CopyMechanism::RaceFree
            } else {
                CopyMechanism::Racing
            },
        })
    }
}
fn setup_of(f: &[&str], i: usize) -> WireSetup {
    setup_with(f, i, ExtentCeiling::V1)
}
fn setup_with(f: &[&str], i: usize, ceiling: ExtentCeiling) -> WireSetup {
    WireSetup {
        route: profile(f[i]),
        ceiling,
        value_layout: LayoutEvidence {
            value: layout(f[i + 1], f[i + 2]),
            agreement: if n(f[i + 6]) == 0 {
                LayoutAgreement::Matching
            } else {
                LayoutAgreement::Divergent
            },
            declaration: if n(f[i + 7]) == 0 {
                DeclarationCheck::Flattened
            } else {
                DeclarationCheck::Rejected
            },
            release: match n(f[i + 8]) {
                0 => ReleaseCheck::Complete,
                1 => ReleaseCheck::Missing,
                _ => ReleaseCheck::Inconsistent,
            },
        },
        encoding: EncodingEvidence {
            encoding_id: n16(f[i + 3]),
            registry: match n(f[i + 4]) {
                0 => RegistryState::Registered(n16(f[i + 5])),
                1 => RegistryState::Unselected,
                _ => RegistryState::Invalid,
            },
        },
        access: AccessEvidence {
            path: path(f, i + 9),
            copy_service: if n(f[i + 15]) == 0 {
                None
            } else {
                Some(CopyService {
                    reader_level: n32(f[i + 16]),
                    service_level: n32(f[i + 17]),
                })
            },
        },
        writer: WriterRequirement {
            fingerprint: n(f[i + 18]),
            generation: n(f[i + 19]),
            selector: opt(f[i + 20]),
        },
    }
}
fn frame_of(f: &[&str], j: usize) -> ArrivalFrame {
    ArrivalFrame {
        base: n(f[j]),
        capacity: n(f[j + 1]),
        initialized: n(f[j + 2]),
        generation: n(f[j + 3]),
        payload_len: n(f[j + 4]),
        presence: if n(f[j + 5]) == 1 {
            PayloadPresence::Present
        } else {
            PayloadPresence::Absent
        },
        exclusion: if n(f[j + 6]) == 1 {
            WriterExclusion::Exclusive
        } else {
            WriterExclusion::Shared
        },
        encoding_id: n16(f[j + 7]),
        writer: if n(f[j + 8]) == 0 {
            None
        } else {
            Some(WriterEvidence {
                fingerprint: n(f[j + 9]),
                generation: n(f[j + 10]),
                selector: opt(f[j + 11]),
            })
        },
    }
}
fn progress(s: &str) -> WaitProgress {
    match n(s) {
        0 => WaitProgress::Pending,
        1 => WaitProgress::Success,
        2 => WaitProgress::Failed,
        3 => WaitProgress::Expired,
        4 => WaitProgress::Cancelled,
        _ => WaitProgress::ReportedLoss,
    }
}
fn progress_str(p: WaitProgress) -> &'static str {
    match p {
        WaitProgress::Pending => "pending",
        WaitProgress::Success => "success",
        WaitProgress::Failed => "progressFailed",
        WaitProgress::Expired => "expired",
        WaitProgress::Cancelled => "cancelled",
        WaitProgress::ReportedLoss => "reportedLoss",
    }
}
fn signal(s: &str) -> WaitSignal {
    match n(s) {
        0 => WaitSignal::Accepted,
        1 => WaitSignal::SendFailure,
        2 => WaitSignal::Cancel,
        3 => WaitSignal::Wake,
        4 => WaitSignal::PeerLoss,
        _ => WaitSignal::Shutdown,
    }
}
fn bound(l: &str, o: &str) -> DeadlineBound {
    DeadlineBound {
        limit: n(l),
        observed: opt(o),
    }
}
fn wait(f: &[&str], i: usize) -> WaitPolicy {
    if n(f[i]) == 0 {
        WaitPolicy::Idle
    } else {
        WaitPolicy::Bounded {
            operation: bound(f[i + 1], f[i + 2]),
            ttl: if n(f[i + 3]) == 0 {
                None
            } else {
                Some(bound(f[i + 4], f[i + 5]))
            },
        }
    }
}
fn transport(f: &[&str], i: usize) -> TransmitPath {
    match n(f[i]) {
        0 => TransmitPath::ZeroCopy,
        1 => TransmitPath::Owned,
        _ => TransmitPath::Forwarding {
            address: n(f[i + 1]),
            alignment: n(f[i + 2]),
            mechanism: if n(f[i + 3]) == 1 {
                CopyMechanism::RaceFree
            } else {
                CopyMechanism::Racing
            },
        },
    }
}
fn transport_str(t: TransmitPath) -> String {
    match t {
        TransmitPath::ZeroCopy => "zeroCopy".into(),
        TransmitPath::Owned => "owned".into(),
        TransmitPath::Forwarding {
            address,
            alignment,
            mechanism,
        } => {
            format!(
                "fwd:{}:{}:{}",
                address,
                alignment,
                b(matches!(mechanism, CopyMechanism::RaceFree))
            )
        }
    }
}
fn tx(k: &str, t: TransmitPath, cnt: &str) -> TransmitState {
    match n(k) {
        0 => TransmitState::Pending,
        1 => TransmitState::Granted {
            path: t,
            capacity: n(cnt),
        },
        2 => TransmitState::Initialized {
            path: t,
            written: 0,
            branch: AccessBranch::Value,
        },
        3 => TransmitState::Sent {
            copies: n(cnt) as u8,
        },
        _ => TransmitState::Returned,
    }
}
fn refused_str(e: TransmitError) -> &'static str {
    match e {
        TransmitError::WrongPhase => "wrongPhase",
        TransmitError::Forwarding => "forwarding",
        TransmitError::Capacity => "capacity",
        TransmitError::Length => "length",
        TransmitError::ResponseHeader => "responseHeader",
    }
}
fn tx_str(s: Result<TransmitState, TransmitError>) -> String {
    match s {
        Err(e) => format!("none:{}", refused_str(e)),
        Ok(TransmitState::Pending) => "pending".into(),
        Ok(TransmitState::Granted { path, capacity }) => {
            format!("granted:{}:{}", transport_str(path), capacity)
        }
        Ok(TransmitState::Initialized {
            path,
            written,
            branch,
        }) => {
            format!(
                "init:{}:{}:{}",
                transport_str(path),
                written,
                branch_str(branch)
            )
        }
        Ok(TransmitState::Sent { copies }) => format!("sent:{}", copies),
        Ok(TransmitState::Returned) => "returned".into(),
    }
}
fn owner(s: &str) -> ReturnStatus {
    match n(s) {
        0 => ReturnStatus::Held,
        1 => ReturnStatus::Deferred,
        _ => ReturnStatus::Returned,
    }
}
fn owner_str(o: ReturnStatus) -> &'static str {
    match o {
        ReturnStatus::Held => "held",
        ReturnStatus::Deferred => "deferred",
        ReturnStatus::Returned => "returned",
    }
}
fn basic(sz: &str, al: &str) -> NativeLayout {
    layout(sz, al)
}
fn borrow_err_str(e: BorrowError) -> &'static str {
    match e {
        BorrowError::Tie => "tie",
        BorrowError::Membership => "membership",
        BorrowError::Clock => "clock",
        BorrowError::Deadline => "deadline",
        BorrowError::ResponseAge => "responseAge",
        BorrowError::Operation => "operation",
        BorrowError::Unprotected => "unprotected",
        BorrowError::Unscreened => "unscreened",
        BorrowError::ProtectedProfile => "protected",
    }
}

const ISSUE_TOPIC_ID: u32 = 0xd10b_aa8f;
const ISSUE_REQ_ID: u32 = 0x8f33_0a12;
const ISSUE_RESP_ID: u32 = 0x6ebf_b1f3;

fn crc64_xz(bytes: &[u8]) -> u64 {
    let mut r = u64::MAX;
    for &b in bytes {
        r ^= u64::from(b);
        for _ in 0..8 {
            r = (r >> 1)
                ^ if (r & 1) != 0 {
                    0xc96c_5795_d787_0f42
                } else {
                    0
                };
        }
    }
    r ^ u64::MAX
}

fn issue_wait(time_mode: u64) -> WaitPolicy {
    let op = |obs| DeadlineBound {
        limit: 100,
        observed: Some(obs),
    };
    let wall = |obs| {
        Some(DeadlineBound {
            limit: 100,
            observed: obs,
        })
    };
    match time_mode {
        5 => WaitPolicy::Idle,
        1 => WaitPolicy::Bounded {
            operation: op(50),
            ttl: wall(None),
        },
        2 => WaitPolicy::Bounded {
            operation: op(50),
            ttl: wall(Some(101)),
        },
        3 => WaitPolicy::Bounded {
            operation: op(50),
            ttl: wall(Some(90)),
        },
        4 => WaitPolicy::Bounded {
            operation: op(101),
            ttl: wall(Some(50)),
        },
        _ => WaitPolicy::Bounded {
            operation: op(50),
            ttl: wall(Some(50)),
        },
    }
}

fn wire(f: &[&str]) -> Result<NativeWire, String> {
    NativeWire::setup(&setup_of(f, 1)).map_err(|e| format!("SETUP:{}", cause_str(e)))
}
fn refusal<T>(r: Result<T, NativeWireError>, ok: impl Fn(T) -> String) -> String {
    match r {
        Ok(x) => format!("OK:{}", ok(x)),
        Err(e) => format!("ERR:{}", cause_str(e)),
    }
}

fn run(f: &[&str]) -> String {
    let body: String = match f[0] {
        "OFFSET" => {
            let l = basic(f[1], f[2]);
            let h = n32(f[3]);
            let e = l.extent(h);
            format!(
                "{} {} {}",
                l.value_offset(h),
                e.outer_len(),
                b(e.exceeds_ceiling(ExtentCeiling::new(n32(f[4]))))
            )
        }
        "WIDTH" => {
            let k = [
                ScalarKind::U8,
                ScalarKind::I8,
                ScalarKind::U16,
                ScalarKind::I16,
                ScalarKind::U32,
                ScalarKind::I32,
                ScalarKind::F32,
                ScalarKind::U64,
                ScalarKind::I64,
                ScalarKind::F64,
            ][n(f[1]) as usize];
            k.width().to_string()
        }
        "ORDERED" => {
            let cnt = n(f[2]) as usize;
            let spans: Vec<FieldSpan> = (0..cnt)
                .map(|k| FieldSpan {
                    offset: n32(f[3 + 2 * k]),
                    size: n32(f[4 + 2 * k]),
                })
                .collect();
            b(basic(f[1], "1").spans_ordered(&spans)).into()
        }
        "SUPPORTED" => b(NativeProfile::is_supported_header(n(f[1]))).into(),
        "ADMIT" => profile(f[1])
            .admitted_extent(&basic(f[2], f[3]), n(f[4]))
            .map_or("-", extent_str)
            .into(),
        "PADMIT" => {
            let p = if n(f[1]) == 0 {
                NativeProfile::Plain
            } else {
                NativeProfile::Response
            };
            b(p.admitted_extent(&basic(f[2], f[3]), n(f[4])).is_some()).into()
        }
        "SELRESP" => NativeProfile::select_response(n(f[1]), &hex(f[2]))
            .map_or("-", branch_str)
            .into(),
        "SELECT" => profile(f[1])
            .select(&basic(f[2], f[3]), &hex(f[4]))
            .map_or("-", branch_str)
            .into(),
        "BRANCH" => branch_str(admitted(f[1]).branch(&hex(f[2]))).into(),
        "WBRANCH" => branch_str(profile(f[1]).write_branch(&hex(f[2]))).into(),
        "WEXTENT" => {
            let br = if n(f[4]) == 0 {
                AccessBranch::Value
            } else {
                AccessBranch::HeaderOnly
            };
            profile(f[1])
                .write_extent(&basic(f[2], f[3]), br)
                .to_string()
        }
        "TRUST" => b(PeerCompatibility {
            writer_level: opt32(f[1]),
            reader_level: n32(f[2]),
            sharing: if n(f[3]) == 1 {
                SharingMode::Bilateral
            } else {
                SharingMode::OneWay
            },
            service_level: n32(f[4]),
        }
        .is_eligible())
        .into(),
        "PERMIT" => {
            let s = setup_of(f, 1);
            b(s.access.path.permits(
                &s.value_layout.value,
                &frame_of(f, 22),
                s.access.copy_service,
            ))
            .into()
        }
        "STORAGE" => b(frame_of(f, 1).storage_ok()).into(),
        "JUDGED" => setup_of(f, 1)
            .access
            .path
            .judged_address(&frame_of(f, 22))
            .to_string(),
        "KEY" => {
            let k = StorageKey::for_frame(&frame_of(f, 22), &setup_of(f, 1).access.path);
            format!("{} {} {}", k.base(), k.generation(), k.backing())
        }
        "TIMELY" => b(bound(f[1], f[2]).is_timely()).into(),
        "ADVANCE" => {
            let w = wait(f, 1);
            format!(
                "{} {}",
                b(w.is_live()),
                progress_str(w.advance(signal(f[7])))
            )
        }
        "SETTLE" => progress_str(progress(f[1]).settle(&wait(f, 2), signal(f[8]))).into(),
        "NESTED" => progress_str(progress(f[1]).settle_nested(&wait(f, 2), progress(f[8]))).into(),
        "EVENTOK" => b(profile(f[1]).event_ok(&wait(f, 2))).into(),
        "WALL" => wait(f, 1)
            .wall_reading()
            .map_or("-".into(), |x| x.to_string()),
        "FAILED" => b(progress(f[1]).is_failed()).into(),
        "OWNER" => {
            let t = if n(f[2]) == 1 {
                ReturnTiming::Immediate
            } else {
                ReturnTiming::Later
            };
            owner_str(owner(f[1]).release(t)).into()
        }
        "FWD" => b(transport(f, 1).forwarding_ok(&basic(f[5], f[6]), n32(f[7]))).into(),
        "TRANSMIT" => tx_str(tx(f[1], transport(f, 2), f[6]).transmit()),
        "ABANDON" => tx_str(tx(f[1], transport(f, 2), f[6]).abandon()),
        "SETUP" => match wire(f) {
            Ok(_) => "OK".into(),
            Err(e) => e,
        },
        "PRECOPY" => match wire(f) {
            Ok(w) => refusal(w.precopy(&frame_of(f, 22)), |p| {
                extent_str(p.extent()).into()
            }),
            Err(e) => e,
        },
        "SETUPC" => match ExtentCeiling::try_from_u64(n(f[22])) {
            Ok(c) => match NativeWire::setup(&setup_with(f, 1, c)) {
                Ok(w) => format!("OK:{}", b(w.ceiling() == c)),
                Err(e) => format!("SETUP:{}", cause_str(e)),
            },
            Err(_) => "CEILING".into(),
        },
        "POSTCOPY" => match wire(f) {
            Ok(w) => match w.precopy(&frame_of(f, 22)) {
                Ok(p) => refusal(p.postcopy(&hex(f[34])).map_err(|(_, why)| why), |x| {
                    branch_str(x.branch()).into()
                }),
                Err(e) => format!("PRE:{}", cause_str(e)),
            },
            Err(e) => e,
        },
        "PREFLIGHT" => match wire(f) {
            Ok(w) => refusal(w.preflight(&frame_of(f, 22), &hex(f[34])), |x| {
                branch_str(x.branch()).into()
            }),
            Err(e) => e,
        },
        "ISSUE" => match wire(f) {
            Ok(w) => {
                let frame = frame_of(f, 22);
                let payload = hex(f[34]);
                let tie_ok = n(f[35]) == 1;
                let member_ok = n(f[36]) == 0;
                let time_mode = n(f[37]);
                let is_resp = matches!(w.profile(), NativeProfile::Response);
                let check = ScreenCheck {
                    call_tie: if tie_ok {
                        CallTieCheck::Matched
                    } else {
                        CallTieCheck::Unmatched
                    },
                    sender: if member_ok {
                        SenderMembership::Declared
                    } else {
                        SenderMembership::Undeclared
                    },
                    wait: issue_wait(time_mode),
                    call_deadline: 100,
                    response_created: if is_resp { Some(40) } else { None },
                    response_ttl: if is_resp { Some(20) } else { None },
                };
                match w.screen(&frame, &check) {
                    Err(e) => format!("ERR:{}", borrow_err_str(e)),
                    Ok(screened) => match screened.preflight(&payload) {
                        Err(e) => format!("ERR:{}", cause_str(e)),
                        Ok(admitted) => match NativeLease::issue_plain(admitted) {
                            Err(e) => format!("ERR:{}", borrow_err_str(e)),
                            Ok(l) => format!(
                                "lease:{}:{}:{}:{}:{}:{}:{}",
                                owner_str(l.owner()),
                                l.key().base(),
                                l.key().generation(),
                                l.key().backing(),
                                l.layout().size(),
                                l.layout().alignment(),
                                l.header_len()
                            ),
                        },
                    },
                }
            }
            Err(e) => e,
        },
        "INIT" => match wire(f) {
            Ok(w) => tx_str(tx(f[22], transport(f, 23), f[27]).write_once(&w, &hex(f[28]))),
            Err(e) => e,
        },
        "STAGE" => match StagingBuffer::stage(&hex(f[1])) {
            None => "none".into(),
            Some(s) => branch_str(s.select_branch()).into(),
        },
        _ => "UNKNOWN".into(),
    };
    body
}

// ---- Vector expansion (mirrors lean/Oracle.lean) ----

fn pk(xs: &[u64], i: u64) -> u64 {
    xs[(i % xs.len() as u64) as usize]
}
fn hdr_of(prof: u64) -> u64 {
    pk(&[0, 32, 48, 48], prof)
}
fn outer_extent(prof: u64, sz: u64, al: u64) -> u64 {
    let h = hdr_of(prof);
    (h + al - 1) / al * al + sz
}
const U64MAX: u64 = u64::MAX;
fn sz_of(raw: u64) -> u64 {
    if raw >= 9000 {
        pk(&[0, 1, 2, 3, 4, 7, 8, 16, 24, 33, 48, 64, 300, 8000], raw)
    } else {
        raw
    }
}
fn s(x: u64) -> String {
    x.to_string()
}
fn hexs(bs: &[u64]) -> String {
    let mut o = String::from("x");
    for v in bs {
        o.push_str(&format!("{:02x}", v));
    }
    o
}
fn opt_s(o: Option<u64>) -> String {
    o.map_or("-".into(), |x| x.to_string())
}

/// Header image of `n` bytes from the 13 arguments at `h`.
fn header_image(a: &[u64], h: usize, n: u64, rpc: bool) -> Vec<u64> {
    let mut bs = vec![0u64; n as usize];
    if n >= 48 && rpc {
        bs[28] = pk(&[3, 3, 3, 2], a[h]);
        bs[29] = pk(&[0, 0, 1, 2, 3, 4], a[h + 1]);
        let st = pk(&[0, 0, 1, 10, 16, 17, a[h + 3]], a[h + 2]);
        bs[30] = st / 256;
        bs[31] = st % 256;
        bs[32] = pk(&[0, 0, 1, 7, 8], a[h + 4]);
        if a[h + 5] == 0 {
            bs[(33 + a[h + 6] % 7) as usize] = 1;
        }
        let l = if a[h + 7] == 9 { n + 1 } else { n };
        bs[4] = l / 16_777_216 % 256;
        bs[5] = l / 65_536 % 256;
        bs[6] = l / 256 % 256;
        bs[7] = l % 256;
    }
    if n > 0 {
        if a[h + 8] >= 1 {
            bs[(a[h + 9] % n) as usize] = a[h + 10];
        }
        if a[h + 8] >= 2 {
            bs[(a[h + 11] % n) as usize] = a[h + 12];
        }
    }
    bs
}

struct Agr {
    fields: Vec<String>,
    prof: u64,
    sz: u64,
    al: u64,
    enc: u64,
    fp: u64,
    gen: u64,
    sel: String,
}

/// Agreement fields from the 35 arguments at `i` (see `agreementArgs` in `lean/Oracle.lean`).
fn agreement_args(a: &[u64], i: usize, prof: u64, sz0: u64, al0: u64, ok_pct: u64) -> Agr {
    let mut sz = sz0;
    let mut al = al0;
    let mut enc = pk(&[0, 1, 0xEFFF, 0xF000, 0xFFFE, 0xFFFF, a[i + 4]], a[i + 3]);
    let mut regk = pk(&[0, 0, 0, 1, 2], a[i + 5]);
    let mut regv = if a[i + 6] < 4 { enc } else { 0xF000 + a[i + 7] };
    let mut agree = u64::from(a[i + 8] == 9);
    let mut decl = u64::from(a[i + 9] == 9);
    let mut rel = pk(&[0, 0, 0, 0, 1, 2], a[i + 10]);
    let kind = a[i + 11] % 2;
    let mut path: Vec<String> = if kind == 0 {
        vec![
            "0".into(),
            if a[i + 12] >= 5 {
                "-".into()
            } else {
                s(a[i + 12])
            },
            s(a[i + 13]),
            s(a[i + 14]),
            s(a[i + 15]),
            "0".into(),
        ]
    } else {
        vec![
            "1".into(),
            s(pk(
                &[
                    0,
                    8,
                    16,
                    64,
                    4096,
                    8192,
                    1_099_511_627_776,
                    a[i + 17],
                    U64MAX - 7,
                ],
                a[i + 16],
            )),
            s(pk(
                &[0, 48, 64, 128, 4096, 9000, a[i + 19], U64MAX],
                a[i + 18],
            )),
            if a[i + 20] == 0 {
                "0".into()
            } else {
                "1".into()
            },
            if a[i + 21] == 0 {
                "0".into()
            } else {
                "1".into()
            },
            "0".into(),
        ]
    };
    let k = pk(&[0, 0, 1, 1, 2], a[i + 22]);
    let lvl = a[i + 23];
    let mut svc: Vec<String> = if k == 0 {
        vec!["0".into(), "0".into(), "0".into()]
    } else {
        vec!["1".into(), s(lvl), s(if k == 1 { lvl } else { lvl + 1 })]
    };
    let fp = a[i + 24];
    let gen = a[i + 25];
    let sel = if a[i + 26] < 2 {
        "-".to_string()
    } else {
        s(a[i + 27])
    };
    if a[i + 28] < ok_pct {
        agree = 0;
        decl = 0;
        rel = 0;
        regk = 0;
        if prof == 0 {
            enc = pk(&[0, 0xF000, 0xF000 + a[i + 30]], a[i + 29]);
        } else {
            enc = 0xF000 + a[i + 30];
            regv = enc;
            sz = sz.min(8000);
        }
        if kind == 0 {
            path = vec![
                "0".into(),
                "4".into(),
                s(a[i + 31]),
                "0".into(),
                "0".into(),
                "0".into(),
            ];
        } else {
            path = vec![
                "1".into(),
                s(pk(&[4096, 8192, 4_294_967_296], a[i + 32])),
                "16384".into(),
                "1".into(),
                "1".into(),
                "0".into(),
            ];
            al = pk(&[1, 2, 4, 8, 16], a[i + 33]);
        }
        svc = if a[i + 34] == 0 {
            vec!["0".into(), "0".into(), "0".into()]
        } else {
            vec!["1".into(), "2".into(), "2".into()]
        };
    }
    let mut fields = vec![
        s(prof),
        s(sz),
        s(al),
        s(enc),
        s(regk),
        s(regv),
        s(agree),
        s(decl),
        s(rel),
    ];
    fields.extend(path);
    fields.extend(svc);
    fields.extend([s(fp), s(gen), sel.clone()]);
    Agr {
        fields,
        prof,
        sz,
        al,
        enc,
        fp,
        gen,
        sel,
    }
}

/// Arrival frame fields from the 18 arguments at `j`.
fn frame_args(a: &[u64], j: usize, g: &Agr, plen: u64) -> Vec<String> {
    let base = pk(
        &[
            0,
            64,
            4096,
            8192,
            a[j + 1] * 8,
            U64MAX - 63,
            a[j + 1] % 65_536,
        ],
        a[j],
    );
    let cap = pk(
        &[
            plen,
            plen + a[j + 3] % 64,
            plen.saturating_sub(1),
            a[j + 3],
            U64MAX,
        ],
        a[j + 2],
    );
    let init = pk(&[plen, cap, plen.saturating_sub(1), a[j + 5]], a[j + 4]);
    let present = u64::from(a[j + 6] != 9);
    let excl = u64::from(a[j + 7] < 17);
    let fenc = if a[j + 8] >= 17 { a[j + 9] } else { g.enc };
    let wk = u64::from(a[j + 10] != 0);
    let wfp = if a[j + 11] >= 17 { a[j + 12] } else { g.fp };
    let wgen = if a[j + 13] >= 17 { a[j + 14] } else { g.gen };
    let wsel = if a[j + 15] < 7 {
        g.sel.clone()
    } else if a[j + 16] == 0 {
        "-".into()
    } else {
        s(a[j + 17])
    };
    vec![
        s(base),
        s(cap),
        s(init),
        s(g.gen + 7),
        s(plen),
        s(present),
        s(excl),
        s(fenc),
        s(wk),
        s(wfp),
        s(wgen),
        wsel,
    ]
}

/// Wait fields from the 8 arguments at `w`.
fn wait_args(a: &[u64], w: usize) -> Vec<String> {
    let lim = a[w + 1];
    let obs = [
        None,
        Some(lim),
        Some(lim.saturating_sub(1)),
        Some(lim + 1),
        Some(a[w + 3]),
    ][(a[w + 2] % 5) as usize];
    let tlim = a[w + 5];
    let tobs = [None, Some(tlim), Some(tlim + 1), Some(a[w + 7])][(a[w + 6] % 4) as usize];
    vec![
        if a[w] == 0 { "0".into() } else { "1".into() },
        s(lim),
        opt_s(obs),
        if a[w + 4] == 0 {
            "0".into()
        } else {
            "1".into()
        },
        s(tlim),
        opt_s(tobs),
    ]
}

/// Transport fields from the 6 arguments at `t`.
fn transport_args(a: &[u64], t: usize) -> Vec<String> {
    vec![
        s(pk(&[0, 1, 2, 2], a[t])),
        s(pk(&[0, 8, 64, 4096, a[t + 2]], a[t + 1])),
        s(pk(&[0, 1, 2, 8, 16, a[t + 4]], a[t + 3])),
        s(pk(&[0, 1, 1], a[t + 5])),
    ]
}

fn ordered_args(a: &[u64]) -> Vec<String> {
    let sz = sz_of(a[0]);
    let cnt = a[1] % 5;
    let mut nxt = 0u64;
    let mut out = vec![s(sz), s(cnt)];
    for k in 0..cnt as usize {
        let b = 2 + 4 * k;
        let o = pk(
            &[nxt, nxt + 1, nxt + a[b + 1] % 4, a[b + 1] % (sz + 2).max(1)],
            a[b],
        );
        let z = pk(
            &[0, 1, 1 + a[b + 3] % 8, a[b + 3] % (sz + 2).max(1)],
            a[b + 2],
        );
        out.push(s(o));
        out.push(s(z));
        nxt = o + z + 1;
    }
    out
}

fn cat(mut x: Vec<String>, y: Vec<String>) -> Vec<String> {
    x.extend(y);
    x
}

/// Real E2E protected frame (exact Data-ID, method fields and CRC-64/XZ) for `ISSUE`.
fn issue_image(prof: u64, sz: u64, al: u64, plen: u64, a: &[u64]) -> (Option<u64>, Vec<u64>) {
    let off = (hdr_of(prof) + al - 1) / al * al;
    let cov_len = sz.min(plen.saturating_sub(off)) as usize;
    let corrupt = a[64] == 2;
    let flip = |bs: &mut [u8], idx: usize| {
        if corrupt && idx < bs.len() {
            bs[idx] ^= 1;
        }
    };
    let to_u64 = |bs: Vec<u8>| bs.into_iter().map(u64::from).collect();
    if prof == 0 {
        (None, vec![0u64; plen as usize])
    } else if prof == 1 {
        if plen < 32 {
            return (None, vec![0u64; plen as usize]);
        }
        let mut front = Vec::with_capacity(24);
        front.extend_from_slice(&ISSUE_TOPIC_ID.to_be_bytes());
        front.extend_from_slice(&(plen as u32).to_be_bytes());
        front.extend_from_slice(&[0u8; 16]);
        let mut covered = front.clone();
        covered.resize(24 + cov_len, 0);
        let c = crc64_xz(&covered);
        let mut bs = front;
        bs.extend_from_slice(&c.to_be_bytes());
        bs.resize(plen as usize, 0);
        flip(&mut bs, 24);
        (None, to_u64(bs))
    } else if prof == 2 {
        if plen < 48 {
            return (None, vec![0u64; plen as usize]);
        }
        let mut front = Vec::with_capacity(40);
        front.extend_from_slice(&ISSUE_REQ_ID.to_be_bytes());
        front.extend_from_slice(&(plen as u32).to_be_bytes());
        front.extend_from_slice(&[0u8; 16]);
        front.extend_from_slice(&ISSUE_REQ_ID.to_be_bytes());
        front.push(2);
        front.extend_from_slice(&[0u8; 11]);
        let mut covered = front.clone();
        covered.resize(40 + cov_len, 0);
        let c = crc64_xz(&covered);
        let mut bs = front;
        bs.extend_from_slice(&c.to_be_bytes());
        bs.resize(plen as usize, 0);
        flip(&mut bs, 40);
        (None, to_u64(bs))
    } else {
        if plen < 48 {
            return (None, vec![0u64; plen as usize]);
        }
        let e = outer_extent(3, sz, al);
        let ho = plen == 48 && (e != 48 || a[57] >= 2);
        if ho {
            let res = pk(&[1, 2, 3], a[57]) as u8;
            let st = if res == 1 { 1 + a[58] % 16 } else { 10 };
            let refk = if res == 1 { 0 } else { 1 + a[60] % 7 } as u8;
            let mut front = Vec::with_capacity(40);
            front.extend_from_slice(&ISSUE_RESP_ID.to_be_bytes());
            front.extend_from_slice(&(plen as u32).to_be_bytes());
            front.extend_from_slice(&[0u8; 16]);
            front.extend_from_slice(&ISSUE_REQ_ID.to_be_bytes());
            front.push(3);
            front.push(res);
            front.extend_from_slice(&(st as u16).to_be_bytes());
            front.push(refk);
            front.extend_from_slice(&[0u8; 7]);
            let c = crc64_xz(&front);
            let mut bs = front;
            bs.extend_from_slice(&c.to_be_bytes());
            flip(&mut bs, 40);
            (Some(st), to_u64(bs))
        } else {
            let mut front = Vec::with_capacity(40);
            front.extend_from_slice(&ISSUE_RESP_ID.to_be_bytes());
            front.extend_from_slice(&(plen as u32).to_be_bytes());
            front.extend_from_slice(&[0u8; 16]);
            front.extend_from_slice(&ISSUE_REQ_ID.to_be_bytes());
            front.extend_from_slice(&[3, 0, 0, 0, 0]);
            front.extend_from_slice(&[0u8; 7]);
            let mut covered = front.clone();
            covered.resize(40 + cov_len, 0);
            let c = crc64_xz(&covered);
            let mut bs = front;
            bs.extend_from_slice(&c.to_be_bytes());
            bs.resize(plen as usize, 0);
            flip(&mut bs, 40);
            (None, to_u64(bs))
        }
    }
}

/// The family name and the structured fields (after the family) of one vector.
fn expand(op: &str, a: &[u64]) -> (&'static str, Vec<String>) {
    match op {
        "OFFSET" => {
            let sz = sz_of(a[0]);
            let e = (a[2] + a[1] - 1) / a[1] * a[1] + sz;
            let c = pk(&[8192, 8192, e, e.saturating_sub(1), e + 1, a[4]], a[3]);
            ("OFFSET", vec![s(sz), s(a[1]), s(a[2]), s(c)])
        }
        "WIDTH" => ("WIDTH", vec![s(a[0])]),
        "ORDERED" => ("ORDERED", ordered_args(a)),
        "SUPPORTED" => ("SUPPORTED", vec![s(a[0])]),
        "ADMIT" | "PADMIT" => {
            let prof = if op == "PADMIT" {
                pk(&[0, 3], a[0])
            } else {
                a[0]
            };
            let sz = sz_of(a[1]);
            let e = outer_extent(prof, sz, a[2]);
            let n = pk(&[e, 48, e + 1, e.saturating_sub(1), 32, a[4]], a[3]);
            (
                if op == "PADMIT" { "PADMIT" } else { "ADMIT" },
                vec![s(prof), s(sz), s(a[2]), s(n)],
            )
        }
        "ADMITR" => {
            let sz = pk(&[0, a[1]], a[0]);
            let al = pk(&[1, 2, 4, 8, 16], a[2]);
            let e = outer_extent(3, sz, al);
            (
                "ADMIT",
                vec![
                    s(3),
                    s(sz),
                    s(al),
                    s(pk(&[e, 48, e + 1, e.saturating_sub(1), 32, a[4]], a[3])),
                ],
            )
        }
        "SELRESP" => {
            let e = pk(&[48, 72, 49, 56, a[1]], a[0]);
            let n = pk(&[48, e, e + 1, 47, a[3]], a[2]);
            ("SELRESP", vec![s(e), hexs(&header_image(a, 4, n, true))])
        }
        "SELECT" => {
            let sz = pk(&[0, 1, 8, 24, a[2]], a[1]);
            let e = outer_extent(a[0], sz, a[3]);
            let n = pk(&[e, 48, e + 1, a[5]], a[4]);
            (
                "SELECT",
                vec![s(a[0]), s(sz), s(a[3]), hexs(&header_image(a, 6, n, true))],
            )
        }
        "BRANCH" => (
            "BRANCH",
            vec![
                s(a[0]),
                hexs(&header_image(
                    a,
                    2,
                    pk(&[48, 48, 30, 31, 32, 0, 60], a[1]),
                    true,
                )),
            ],
        ),
        "WBRANCH" => (
            "WBRANCH",
            vec![
                s(a[0]),
                hexs(&header_image(
                    a,
                    3,
                    pk(&[48, 28, 29, 30, 56, a[2]], a[1]),
                    true,
                )),
            ],
        ),
        "WEXTENT" => ("WEXTENT", vec![s(a[0]), s(sz_of(a[1])), s(a[2]), s(a[3])]),
        "TRUST" => (
            "TRUST",
            vec![
                if a[0] >= 5 { "-".into() } else { s(a[0]) },
                s(a[1]),
                s(a[2]),
                s(a[3]),
            ],
        ),
        "PERMIT" | "JUDGED" | "KEY" | "STORAGE" => {
            let g = agreement_args(a, 0, a[0], sz_of(a[1]), a[2], 0);
            let fr = frame_args(a, 35, &g, a[53]);
            let fam = match op {
                "PERMIT" => "PERMIT",
                "JUDGED" => "JUDGED",
                "KEY" => "KEY",
                _ => "STORAGE",
            };
            (
                fam,
                if op == "STORAGE" {
                    fr
                } else {
                    cat(g.fields, fr)
                },
            )
        }
        "TIMELY" => {
            let lim = a[0];
            let obs = [
                None,
                Some(lim),
                Some(lim + 1),
                Some(lim.saturating_sub(1)),
                Some(a[2]),
            ][(a[1] % 5) as usize];
            ("TIMELY", vec![s(lim), opt_s(obs)])
        }
        "ADVANCE" => ("ADVANCE", cat(wait_args(a, 0), vec![s(a[8])])),
        "SETTLE" => (
            "SETTLE",
            cat(cat(vec![s(a[0])], wait_args(a, 1)), vec![s(a[9])]),
        ),
        "NESTED" => (
            "NESTED",
            cat(cat(vec![s(a[0])], wait_args(a, 1)), vec![s(a[9])]),
        ),
        "EVENTOK" => ("EVENTOK", cat(vec![s(a[0])], wait_args(a, 1))),
        "WALL" => ("WALL", wait_args(a, 0)),
        "FAILED" => ("FAILED", vec![s(a[0])]),
        "OWNER" => ("OWNER", vec![s(a[0]), s(a[1])]),
        "FWD" => (
            "FWD",
            cat(transport_args(a, 0), vec![s(sz_of(a[6])), s(a[7]), s(a[8])]),
        ),
        "TRANSMIT" => (
            "TRANSMIT",
            cat(
                cat(vec![s(pk(&[0, 1, 2, 2, 3, 4], a[0]))], transport_args(a, 1)),
                vec![s(a[7])],
            ),
        ),
        "ABANDON" => (
            "ABANDON",
            cat(
                cat(vec![s(pk(&[0, 1, 2, 3, 4], a[0]))], transport_args(a, 1)),
                vec![s(a[7])],
            ),
        ),
        "SETUP" => (
            "SETUP",
            agreement_args(a, 0, a[0], sz_of(a[1]), a[2], 30).fields,
        ),
        "SETUPX" => {
            let mut g = agreement_args(a, 0, a[0], sz_of(a[1]), pk(&[1, 2, 4, 8, 16], a[2]), 100);
            g.fields[1] = s(8080 + a[35]);
            ("SETUP", g.fields)
        }
        "SETUPC" => {
            let mut g = agreement_args(a, 0, a[0], sz_of(a[1]), pk(&[1, 2, 4, 8, 16], a[2]), 90);
            if a[37] == 0 {
                g.sz = a[38];
                g.fields[1] = s(g.sz);
            }
            let e = outer_extent(g.prof, g.sz, g.al);
            let mut c = pk(
                &[
                    8192,
                    0,
                    e.saturating_sub(1),
                    e,
                    e + 1,
                    65_536,
                    4_294_967_295,
                    4_294_967_296,
                    a[36],
                ],
                a[35],
            );
            // The specification lists every value position once a size is admitted, so a size above
            // 65536 is only tested on the refusing side, at the tight ceiling `E - 1`.
            if g.sz > 65_536 && e <= c && c < 4_294_967_296 {
                c = e - 1;
            }
            g.fields.push(s(c));
            ("SETUPC", g.fields)
        }
        "PREFLEN" => {
            let g = agreement_args(
                a,
                0,
                pk(&[3, 3, 0, 1, 2], a[53]),
                pk(&[0, 0, 8, 24, 40], a[54]),
                a[2],
                80,
            );
            let e = outer_extent(g.prof, g.sz, g.al);
            let plen = pk(&[e, e, 48], a[55]);
            let len = pk(&[plen, plen.saturating_sub(1), plen + 1, 0, a[70]], a[69]);
            let img = header_image(a, 56, len, true);
            let fr = frame_args(a, 35, &g, plen);
            ("PREFLIGHT", cat(cat(g.fields, fr), vec![hexs(&img)]))
        }
        // Same direct Topic descriptor, distinct images. Only byte 7 changes.
        "CROSS" => {
            let (_, mut image) = issue_image(1, 24, 16, 56, &[0; 65]);
            if a[0] == 1 {
                image[7] = 55;
            }
            let mut fields: Vec<String> = [
                "1", "24", "16", "65534", "0", "65534", "0", "0", "0", "0", "3", "2", "0", "0",
                "0", "0", "0", "0", "43981", "7", "-", "8256", "64", "56", "17", "56", "1", "1",
                "65534", "1", "43981", "7", "-",
            ]
            .into_iter()
            .map(String::from)
            .collect();
            fields.extend([hexs(&image), s(1), s(0), s(5), opt_s(None), s(a[0])]);
            ("ISSUE", fields)
        }
        "ISSUE" => {
            let g = agreement_args(
                a,
                0,
                pk(&[3, 3, 0, 1, 2], a[53]),
                pk(&[0, 0, 8, 24, 40], a[54]),
                a[2],
                98,
            );
            let e = outer_extent(g.prof, g.sz, g.al);
            let plen = pk(&[e, e, 48], a[55]);
            let tie_ok = u64::from(a[63] != 9);
            let member_mode = if a[56] == 3 {
                if a[60] % 2 == 0 {
                    1
                } else {
                    2
                }
            } else {
                0
            };
            let time_mode = if a[61] == 0 { 1 + a[62] % 4 } else { 0 };
            let (outer_st, img) = issue_image(g.prof, g.sz, g.al, plen, a);
            let fr = frame_args(a, 35, &g, plen);
            (
                "ISSUE",
                cat(
                    cat(g.fields, fr),
                    vec![
                        hexs(&img),
                        s(tie_ok),
                        s(member_mode),
                        s(time_mode),
                        opt_s(outer_st),
                    ],
                ),
            )
        }
        "PRECOPY" | "PRECOPYR" => {
            let g = if op == "PRECOPYR" {
                agreement_args(a, 0, 3, pk(&[0, 0, 8, 24], a[1]), a[2], 90)
            } else {
                agreement_args(a, 0, a[0], sz_of(a[1]), a[2], 70)
            };
            let e = outer_extent(g.prof, g.sz, g.al);
            let fr = frame_args(a, 35, &g, pk(&[e, e, 48, e + 1, a[54]], a[53]));
            ("PRECOPY", cat(g.fields, fr))
        }
        "POSTCOPY" => {
            let g = agreement_args(
                a,
                0,
                pk(&[3, 3, 0, 1, 2], a[53]),
                pk(&[0, 0, 8, 24], a[54]),
                a[2],
                80,
            );
            let e = outer_extent(g.prof, g.sz, g.al);
            let img = header_image(a, 56, pk(&[48, e, 50], a[55]), true);
            let fr = frame_args(a, 35, &g, img.len() as u64);
            ("POSTCOPY", cat(cat(g.fields, fr), vec![hexs(&img)]))
        }
        "PREFLIGHT" => {
            let g = agreement_args(
                a,
                0,
                pk(&[3, 3, 0, 1, 2], a[53]),
                pk(&[0, 0, 8, 24, 40], a[54]),
                a[2],
                80,
            );
            let e = outer_extent(g.prof, g.sz, g.al);
            let img = header_image(a, 56, pk(&[48, e, e, e + 1], a[55]), true);
            let fr = frame_args(a, 35, &g, img.len() as u64);
            ("PREFLIGHT", cat(cat(g.fields, fr), vec![hexs(&img)]))
        }
        "INIT" => {
            let g = agreement_args(
                a,
                0,
                pk(&[0, 1, 2, 3, 3], a[35]),
                pk(&[0, 8, 24, a[37] % 64], a[36]),
                a[2],
                85,
            );
            let e = outer_extent(g.prof, g.sz, g.al);
            let t = if a[39] < 4 {
                transport_args(a, 40)
            } else {
                vec![s(a[46]), "0".into(), "0".into(), "0".into()]
            };
            let cap = pk(&[e, e, e, e + 1, a[48]], a[47]);
            let img = if a[49] < 5 {
                header_image(a, 51, e, false)
            } else if a[49] < 8 {
                header_image(a, 51, 48, true)
            } else {
                header_image(a, 51, if a[50] % 2 == 0 { e + 1 } else { a[50] / 2 }, true)
            };
            let tail = cat(
                cat(vec![s(pk(&[1, 1, 1, 1, 0, 2], a[38]))], t),
                vec![s(cap), hexs(&img)],
            );
            ("INIT", cat(g.fields, tail))
        }
        "INITR" => {
            let g = agreement_args(a, 0, pk(&[2, 3], a[35]), pk(&[0, 8, 24], a[36]), a[2], 100);
            let e = outer_extent(g.prof, g.sz, g.al);
            let r = pk(&[1, 2, 3], a[37]);
            let st = if r == 1 { 1 + a[38] % 16 } else { 10 };
            let mut bs = vec![0u64; 48];
            bs[7] = 48;
            bs[28] = 3;
            bs[29] = r;
            bs[30] = st / 256;
            bs[31] = st % 256;
            bs[32] = if r == 1 { 0 } else { 1 + a[39] % 7 };
            if a[40] < 2 {
                let pos = pk(&[5, 29, 31, 32, 35], a[41]) as usize;
                bs[pos] ^= 1;
            }
            let tail = vec![
                "1".into(),
                s(a[42] % 2),
                "0".into(),
                "0".into(),
                "0".into(),
                s(e),
                hexs(&bs),
            ];
            ("INIT", cat(g.fields, tail))
        }
        "STAGE" => (
            "STAGE",
            vec![hexs(&header_image(
                a,
                1,
                pk(&[48, 48, 48, 47, 49, 0], a[0]),
                true,
            ))],
        ),
        _ => ("UNKNOWN", vec![]),
    }
}

/// Branch label: the outcome class of the result (see `label` in `lean/Oracle.lean`).
fn label(op: &str, body: &str) -> String {
    let ws: Vec<&str> = body.split(' ').collect();
    match op {
        "OFFSET" => {
            if ws.last() == Some(&"1") {
                "ceiling".into()
            } else {
                "within".into()
            }
        }
        "JUDGED" | "KEY" | "WEXTENT" => "ok".into(),
        "WALL" => {
            if body == "-" {
                "-".into()
            } else {
                "some".into()
            }
        }
        "ADVANCE" => ws.last().copied().unwrap_or("").into(),
        _ => ws[0].split(':').take(2).collect::<Vec<_>>().join(":"),
    }
}

fn main() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let p: Vec<&str> = line.split('\t').collect();
        if p.len() < 2 {
            continue;
        }
        let a: Vec<u64> = p[2..].iter().map(|x| x.parse().unwrap_or(0)).collect();
        let (fam, fields) = expand(p[1], &a);
        let mut f: Vec<&str> = vec![fam];
        f.extend(fields.iter().map(String::as_str));
        let body = run(&f);
        let _ = writeln!(
            out,
            "{}\t{}\tin={}\tout={}\tbranch={}",
            p[0],
            p[1],
            fields.join(","),
            body,
            label(p[1], &body)
        );
    }
}
