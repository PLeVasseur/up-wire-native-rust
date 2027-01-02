-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Wire

/-!
# Protected Native Lease Issuance, Span-Origin Bridge, and Padding Invariance

Proves:
* Exact span-origin pre-shift bridge: `coveredSpansBytes (bs.drop h) (coveredSpansOf w) =
  Native.meaningful a h bs` and `spansValid (bs.drop h) 0 (coveredSpansOf w) = true`.
* `NativeLease::issue_protected` across `Topic`, `Request`, and `Response` against live
  `UPProtocol.Spec.Wires.Native.{ingress,verifyReplyWire,wireCheck,borrow}` and
  `UPProtocol.Spec.Wires.Rpc.checkEcho`.
* All `ProtectedLease` accessors and custody release (`key`, `owner`, `layout`, `header_len`,
  `verified`, `data_id`, `stamp`, `span_count`, `span`, `release`).
* Padding-byte invariance: mutating bytes outside the header and covered spans leaves
  `issue_protected` and every verified span slice invariant.
* End-to-end protected borrowing pipeline (`screen -> preflight -> issue_protected`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-! ## Span-origin pre-shift bridge (`coveredSpansBytes` = `Native.meaningful`) -/

private theorem coveredSpansBytes_eq_flatMap (bs : Bytes) (h gap : Nat)
    (cs : List up_wire_e2e.profile1.CoveredSpan) (rs : List Span)
    (hsh : SpansShifted cs gap rs) :
    coveredSpansBytes (bs.drop h) cs =
      rs.flatMap fun s => (bs.drop (h + (gap + s.offset))).take s.size := by
  induction cs generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp [SpansShifted] at hsh
  | cons c ct ih =>
    cases rs with
    | nil => simp [SpansShifted] at hsh
    | cons s st =>
      simp only [SpansShifted, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsh
      obtain ⟨⟨hoff, hlen⟩, hrest⟩ := hsh
      simp only [coveredSpansBytes, List.flatMap_cons, List.drop_drop, hoff, hlen]
      rw [Nat.add_comm h (gap + s.offset), Nat.add_comm (gap + s.offset) h]
      congr 1
      simpa [coveredSpansBytes] using ih st hrest

/-- Exact span-origin reconciliation: pre-shifted `CoveredSpan`s applied to the post-header slice
`bs.drop h` select the exact same byte sequence as live `Native.meaningful a h bs`. -/
theorem coveredSpansBytes_eq_meaningful (a : Agreement) (h : Nat) (bs : Bytes)
    (r : Release) (cs : List up_wire_e2e.profile1.CoveredSpan)
    (hrel : a.release = some r) (hle : h ≤ offset a h)
    (hsh : SpansShifted cs (offset a h - h) r.spans) :
    coveredSpansBytes (bs.drop h) cs = Native.meaningful a h bs := by
  rw [coveredSpansBytes_eq_flatMap bs h (offset a h - h) cs r.spans hsh]
  unfold Native.meaningful
  rw [hrel]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  funext s
  have hsum : h + (offset a h - h + s.offset) = offset a h + s.offset := by omega
  rw [hsum]

private theorem spansValid_of_ordered_aux (bs : Bytes) (gap size : Nat) :
    ∀ (cursor next : Nat) (cs : List up_wire_e2e.profile1.CoveredSpan) (rs : List Span),
      cursor ≤ gap + next →
      gap + size ≤ bs.length →
      ordered size next rs = true →
      SpansShifted cs gap rs →
      spansValid bs cursor cs = true
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, [], _ :: _, _, _, _, hsh => by simp [SpansShifted] at hsh
  | _, _, _ :: _, [], _, _, _, hsh => by simp [SpansShifted] at hsh
  | cursor, next, c :: ct, s :: st, hcur, hlen, hord, hsh => by
    simp only [SpansShifted, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsh
    obtain ⟨⟨hoff, hslen⟩, hrest⟩ := hsh
    unfold ordered at hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    obtain ⟨⟨h1, h2, h3⟩, hord_rest⟩ := hord
    unfold spansValid
    simp only [Bool.and_eq_true, decide_eq_true_eq, hoff, hslen]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact spansValid_of_ordered_aux bs gap size (gap + s.offset + s.size)
      (s.offset + s.size + 1) ct st (by omega) hlen hord_rest hrest

/-- Every ordered release span list pre-shifted by `offset a h - h` satisfies `spansValid` on the
post-header slice of any frame with `extent a h ≤ bs.length`. -/
theorem spansValid_of_ordered_shifted (a : Agreement) (h : Nat) (bs : Bytes)
    (r : Release) (cs : List up_wire_e2e.profile1.CoveredSpan)
    (hle : h ≤ offset a h)
    (hord : ordered a.expected.size 0 r.spans = true)
    (hsh : SpansShifted cs (offset a h - h) r.spans)
    (hext : extent a h ≤ bs.length) :
    spansValid (bs.drop h) 0 cs = true := by
  apply spansValid_of_ordered_aux (bs.drop h) (offset a h - h) a.expected.size 0 0 cs r.spans
    (by omega) ?_ hord hsh
  simp only [List.length_drop]
  unfold extent at hext
  omega

/-! ## Protected wire invariants -/

/-- A protected `NativeWire` matching `(m, a)` carries positive alignment and pre-shifted spans
agreeing with `a.release`. -/
def WireProtectedOf (w : layout.NativeWire) (m : Mode) (a : Agreement) : Prop :=
  WireOf w m a ∧ 0 < a.expected.alignment ∧
    ∃ r, a.release = some r ∧ ordered a.expected.size 0 r.spans = true ∧
      SpansShifted (coveredSpansOf w) (offset a (header m) - header m) r.spans

/-- A wire's declared sender table and carried `expected_sender` realize `E2E.bindSource`. -/
def WireNumbersOf (w : layout.NativeWire) (sender : up_wire_e2e.data_id.DataId)
    (plan : E2E.Plan) (raw : RawSource) : Prop :=
  ∃ n, E2E.bindSource plan raw = .bound n ∧
    n.expected = sender.raw.val ∧
    n.declared = (declaredSendersOf w).map (·.raw.val)

/-! ## `NativeLease::issue_protected` unconditional guards -/

/-- No screen, no protected lease. -/
theorem issue_protected_unscreened (x : arrival.AdmittedArrival) (hu : x.screened = false) :
    lease.NativeLease.impl.issue_protected x = ok (.Err .Unscreened) := by
  simp [lease.NativeLease.impl.issue_protected, hu]

/-- Plain routes are unconditionally rejected by `issue_protected`. -/
theorem issue_protected_plain (x : arrival.AdmittedArrival) (hp : x.wire.route_profile = .Plain) :
    lease.NativeLease.impl.issue_protected x =
      ok (.Err (if x.screened then .PlainProfile else .Unscreened)) := by
  cases hs : x.screened <;>
    simp [lease.NativeLease.impl.issue_protected, layout.NativeWire.impl.profile, hp, hs]

/-! ## `NativeLease::issue_protected` refinement on `Topic` and `Request` -/

private theorem preflight_ingress_len {t : Replay.Table} {a : Agreement} {f : Frame} {br : Branch}
    (hpre : Native.preflight (.ingress t) a f = .ok br) :
    f.packet.bytes.length = extent a (header (.ingress t)) := by
  obtain ⟨adm, hpc, _⟩ := preflight_ok_parts hpre
  unfold Native.precopy at hpc
  cases hset : setup a (header (.ingress t)) with
  | some issue => simp [hset, Bind.bind, Except.bind, throw] at hpc
  | none =>
    simp only [hset, Bind.bind, Except.bind] at hpc
    have hhdr : header (.ingress t) ≠ 0 := by
      unfold header; by_cases hk : t.plan.key.kind = .request <;> simp [hk]
    simp only [hhdr, ↓reduceIte] at hpc
    cases hst : storageOK a f <;> cases hpm : permitted a.path a f <;>
      simp [hst, hpm, throw] at hpc
    unfold admittedExtent at hpc
    by_cases hlen : f.packet.bytes.length = extent a (header (.ingress t))
    · exact hlen
    · simp [hlen] at hpc

/-- `NativeLease::issue_protected` on `Topic` and `Request` routes verifies Profile 1 CRC-64/XZ
over `Native.meaningful a (header m) (oct x.image)` and classifies the wire Data-ID against the
route's declared sender table, matching `Native.ingress` and `Native.borrow` (with stateful
`Replay.transact` remaining caller-driven). -/
theorem issue_protected_ingress_refines (x : arrival.AdmittedArrival)
    (t : Replay.Table) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireProtectedOf x.wire (.ingress t) a)
    (hx : ArrivalOf x (.ingress t) a f)
    (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight (.ingress t) a f = .ok (absBranch x.branch))
    (hs : x.screened = true)
    (hscr : ScreenedSpec (.ingress t) a f wait created ttl)
    (hcarry : ScreenedCarry x.wire x.expected_sender x.reply (.ingress t) f)
    (hnum : ∀ d, x.expected_sender = some d → WireNumbersOf x.wire d t.plan f.packet.sender) :
    ∃ r, lease.NativeLease.impl.issue_protected x = ok r ∧
      match r with
      | .Err e =>
          ∃ fault, absBorrowError e = some (.wire fault) ∧
            (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) ∧
            (Native.borrow (.ingress t) a f wait created ttl).loan = none
      | .Ok pl =>
          pl.verified.frame_octets = x.image ∧
          pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
          pl.lease.holder = .Held ∧
          E2E.integrity (Replay.incoming t.plan.key) (oct x.image)
            (Native.meaningful a (header (.ingress t)) (oct x.image)) true = true ∧
          (∀ n, E2E.bindSource t.plan f.packet.sender = .bound n →
            E2E.classifyID n (E2E.field (oct x.image) 0 4) = none) ∧
          (∀ n j, E2E.bindSource t.plan f.packet.sender = .bound n →
            Replay.eligible (t.policy n.expected) = true →
            Replay.onRoute t.plan.key (t.policy n.expected).route = true →
            (Replay.transact t n.expected (E2E.stamp (oct x.image))).stage = .committed j →
            j.refusal = none →
            ∃ v l, (Native.borrow (.ingress t) a f wait created ttl).loan = some (v, l) ∧
              LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path) := by
  obtain ⟨hw_wire, hal, rel, hrel, hord, hsh⟩ := hw
  obtain ⟨hkey, hlay, hprof, hlen_eq⟩ := hx
  obtain ⟨sender, hsender, _, _⟩ := hcarry
  obtain ⟨n, hbind, hn_exp, hn_decl⟩ := hnum sender hsender
  obtain ⟨_, hout_eq, hadm_eq⟩ := assessWithAge_of_screened hscr hpre
  have hmem : member t.plan f.packet.sender = true := hscr.2.1
  have hflen : (oct x.image).length = extent a (header (.ingress t)) := by
    rw [hb]; exact preflight_ingress_len hpre
  have hoff_ge : header (.ingress t) ≤ offset a (header (.ingress t)) := by
    rw [offset_of_layout hlay]
    exact roundUp_ge x.wire.agreed_layout.alignment_bytes.val _ (by rw [← hlay.2]; exact hal)
  obtain ⟨spSl, hspSl, hspVal⟩ := wire_covered_spans_spec x.wire
  obtain ⟨sdSl, hsdSl, hsdVal⟩ := wire_declared_senders_spec x.wire
  have hnum_eq : absNumbers sender sdSl = n := by
    unfold absNumbers
    rcases n with ⟨exp, decl⟩
    simp only [hsdVal] at hn_exp hn_decl ⊢
    simp [hn_exp, hn_decl]
  have hcov : coveredSpansBytes ((oct x.image).drop (header (.ingress t))) spSl.val =
      Native.meaningful a (header (.ingress t)) (oct x.image) := by
    rw [hspVal]
    exact coveredSpansBytes_eq_meaningful a (header (.ingress t)) (oct x.image) rel _ hrel hoff_ge hsh
  have hsv : spansValid ((oct x.image).drop (header (.ingress t))) 0 spSl.val = true := by
    rw [hspVal]
    exact spansValid_of_ordered_shifted a (header (.ingress t)) (oct x.image) rel _ hoff_ge hord hsh (by omega)
  have finish : ∀ (fk : up_wire_e2e.profile1.FrameKind) (np : profile.NativeProfile)
      (hfk : absFrameKind fk = Replay.incoming t.plan.key)
      (hhdr : E2E.headerSize (absFrameKind fk) = header (.ingress t))
      (hnp : x.wire.route_profile = np)
      (hhdrU : profile.NativeProfile.impl.header_len np = ok (hdrU np)),
      ∃ r,
        (do
          let r1 ← up_wire_e2e.profile1.E2eProfile1.impl.verify_spans fk sender sdSl x.image spSl
          match r1 with
          | .Ok vs =>
            let nl ← layout.NativeWire.impl.layout x.wire
            let i ← profile.NativeProfile.impl.header_len np
            ok (core.result.Result.Ok
              ({ lease := { lease_key := x.lease_key, holder := .Held, agreed_layout := nl, header_bytes := i },
                 verified := vs } : lease.ProtectedLease))
          | .Err err => ok (core.result.Result.Err (lease.BorrowError.Wire err))) = ok r ∧
        match r with
        | .Err e =>
            ∃ fault, absBorrowError e = some (.wire fault) ∧
              (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) ∧
              (Native.borrow (.ingress t) a f wait created ttl).loan = none
        | .Ok pl =>
            pl.verified.frame_octets = x.image ∧
            pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
            pl.lease.holder = .Held ∧
            E2E.integrity (Replay.incoming t.plan.key) (oct x.image)
              (Native.meaningful a (header (.ingress t)) (oct x.image)) true = true ∧
            (∀ n', E2E.bindSource t.plan f.packet.sender = .bound n' →
              E2E.classifyID n' (E2E.field (oct x.image) 0 4) = none) ∧
            (∀ n' j, E2E.bindSource t.plan f.packet.sender = .bound n' →
              Replay.eligible (t.policy n'.expected) = true →
              Replay.onRoute t.plan.key (t.policy n'.expected).route = true →
              (Replay.transact t n'.expected (E2E.stamp (oct x.image))).stage = .committed j →
              j.refusal = none →
              ∃ v l, (Native.borrow (.ingress t) a f wait created ttl).loan = some (v, l) ∧
                LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path) := by
    intro fk np hfk hhdr hnp hhdrU
    obtain ⟨rv, hrv, hspec⟩ := ok_of_spec (e2e_verify_spans_spec fk sender sdSl x.image spSl)
    simp only [hrv, bind_ok]
    dsimp only at hspec
    rw [hhdr, hcov, hsv, hnum_eq, hfk] at hspec
    cases rv with
    | Err err =>
      obtain ⟨fault, hfault, hcond⟩ := hspec
      refine ⟨.Err (.Wire err), rfl, fault, by simp [absBorrowError, hfault], ?_, ?_⟩
      · have hout_w : (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) := by
          unfold Native.wireCheck Native.ingress
          simp only [Id.run, hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hb,
            show E2E.headerSize (Replay.incoming t.plan.key) = header (.ingress t) by rw [← hfk, hhdr]]
          cases hint : E2E.integrity (Replay.incoming t.plan.key) (oct x.image)
              (Native.meaningful a (header (.ingress t)) (oct x.image)) true with
          | false =>
            simp only [hint, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
            subst hcond; simp [reject, Pure.pure]
          | true =>
            simp only [hint, Bool.true_and, ↓reduceIte] at hcond
            simp [hbind, hcond, reject, Pure.pure]
        exact hout_w
      · have hout_a : (assessWithAge (.ingress t) a f (wallReading wait)
            (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error (.wire fault) := by
          rw [hout_eq]
          unfold Native.wireCheck Native.ingress
          simp only [Id.run, hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hb,
            show E2E.headerSize (Replay.incoming t.plan.key) = header (.ingress t) by rw [← hfk, hhdr]]
          cases hint : E2E.integrity (Replay.incoming t.plan.key) (oct x.image)
              (Native.meaningful a (header (.ingress t)) (oct x.image)) true with
          | false =>
            simp only [hint, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
            subst hcond; simp [reject, Pure.pure]
          | true =>
            simp only [hint, Bool.true_and, ↓reduceIte] at hcond
            simp [hbind, hcond, reject, Pure.pure]
        unfold Native.borrow; dsimp only
        split
        · rename_i sh _ _ heq1 _; rw [hout_a] at heq1; cases heq1
        · rfl
    | Ok vs =>
      obtain ⟨_, hint, hcls, hfo, hcs, _⟩ := hspec
      simp only [layout.NativeWire.impl.layout, hhdrU, bind_ok]
      refine ⟨.Ok _, rfl, hfo, by rw [hcs, hspVal], rfl, hint, ?_, ?_⟩
      · intro n' hbn'
        have hn' : n' = n := by rw [hbind] at hbn'; cases hbn'; rfl
        subst hn'; exact hcls
      · intro n' j hbn' helig hon htr href
        have hn' : n' = n := by rw [hbind] at hbn'; cases hbn'; rfl
        subst n'
        have hshape : (Native.wireCheck (.ingress t) a f.packet).outcome =
            .ok (if (t.policy n.expected).route = .topic then .topicValue else .requestValue) := by
          unfold Native.wireCheck Native.ingress
          simp only [Id.run, hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hb,
            show E2E.headerSize (Replay.incoming t.plan.key) = header (.ingress t) by rw [← hfk, hhdr],
            hint, hbind, hcls, helig, hon, Bool.or_self, htr, href, Pure.pure]
        rw [hshape] at hout_eq
        have hloan := borrow_loan_of_ok hout_eq hadm_eq
        have hvalB : (if (t.policy n.expected).route = .topic then Shape.topicValue else .requestValue).value = true := by
          split <;> rfl
        simp only [hvalB, ↓reduceIte] at hloan
        obtain ⟨v, l, hln, h1, h2, h3, h4, h5, h6⟩ := hloan
        refine ⟨v, l, hln, ⟨h1.trans hkey.symm, h2, ?_, ?_, ?_⟩, h5.trans hb.symm, h6⟩
        · rw [h3]; exact hlay.1
        · rw [h3]; exact hlay.2
        · rw [h4, header_of_profile hprof, hnp, hdrU_val]
  unfold lease.NativeLease.impl.issue_protected
  simp only [hs, ↓reduceIte, layout.NativeWire.impl.profile, bind_ok]
  cases hrt : x.wire.route_profile with
  | Plain => rw [hrt] at hprof; cases hprof
  | Response => rw [hrt] at hprof; obtain ⟨c, tie, hc⟩ := hprof; cases hc
  | Topic =>
    rw [hrt] at hprof
    obtain ⟨t', ht', hne_req⟩ := hprof
    cases ht'
    simp only [hsender, hspSl, hsdSl, bind_ok]
    exact finish .Topic .Topic (by simp [absFrameKind, Replay.incoming, hne_req])
      (by simp [absFrameKind, E2E.headerSize, header, hne_req]) hrt (header_len_eq .Topic)
  | Request =>
    rw [hrt] at hprof
    obtain ⟨t', ht', heq_req⟩ := hprof
    cases ht'
    simp only [hsender, hspSl, hsdSl, bind_ok]
    exact finish .Request .Request (by simp [absFrameKind, Replay.incoming, heq_req])
      (by simp [absFrameKind, E2E.headerSize, header, heq_req]) hrt (header_len_eq .Request)

/-! ## `NativeLease::issue_protected` refinement on `Response` -/

private theorem preflight_response_branch {c : Rpc.Client} {tie : Rpc.Tenure} {a : Agreement}
    {f : Frame} {br : Branch} (hpre : Native.preflight (.reply c tie) a f = .ok br) :
    selectResponse (extent a 48) f.packet.bytes = some br ∧
      48 ≤ f.packet.bytes.length ∧
      (br = .value → f.packet.bytes.length = extent a 48) := by
  obtain ⟨adm, hpc, hpo⟩ := preflight_ok_parts hpre
  unfold Native.precopy at hpc
  simp only [header] at hpc
  cases hset : setup a 48 with
  | some _ => simp [hset, Bind.bind, Except.bind, throw] at hpc
  | none =>
    simp only [hset, Bind.bind, Except.bind, Nat.reduceEqDiff, ↓reduceIte] at hpc
    cases hst : storageOK a f <;> cases hpm : permitted a.path a f <;>
      simp [hst, hpm, throw] at hpc
    unfold admittedExtent at hpc
    simp only [header] at hpc
    unfold Native.postcopy at hpo
    by_cases h1 : f.packet.bytes.length = extent a 48
    · by_cases h2 : extent a 48 = 48
      · simp only [h1, h2, reduceCtorEq, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hpc
        subst hpc
        have hlen48 : f.packet.bytes.length = 48 := by omega
        unfold Native.AdmittedExtent.branch at hpo
        by_cases hpair : E2E.field f.packet.bytes 29 1 = 0 ∧ E2E.field f.packet.bytes 30 2 = 0
        · simp only [hpair, and_self, ↓reduceIte, Bind.bind, Except.bind] at hpo
          cases hvi : valueIdentity (.reply c tie) a f with
          | error _ => simp [hvi] at hpo
          | ok _ =>
            simp only [hvi, Pure.pure, Except.pure, Except.ok.injEq] at hpo
            subst hpo
            exact ⟨by simp [selectResponse, hlen48, h2, hpair], by omega, fun _ => h1⟩
        · simp only [hpair, ↓reduceIte, reduceCtorEq, and_false, Pure.pure, Except.pure, Except.ok.injEq] at hpo
          subst hpo
          exact ⟨by simp [selectResponse, hlen48, h2, hpair], by omega, fun h => by cases h⟩
      · simp [h1, h2] at hpc
        cases hvi : valueIdentity (.reply c tie) a f with
        | error _ => simp [hvi] at hpc
        | ok _ =>
          simp only [hvi, Pure.pure, Except.pure, Except.ok.injEq] at hpc
          subst hpc
          simp only [Native.AdmittedExtent.branch, reduceCtorEq, false_and, ↓reduceIte,
            Pure.pure, Except.pure, Except.ok.injEq] at hpo
          subst hpo
          have hge48 : 48 ≤ extent a 48 := by
            have hne0 : a.expected.alignment ≠ 0 := by
              intro hal
              unfold setup setupFor at hset
              simp [supportedHeader, hal] at hset
            have h48 := roundUp_ge a.expected.alignment 48 (by omega)
            have hoff : offset a 48 = roundUp a.expected.alignment 48 := by
              unfold offset roundUp; simp
            unfold extent; omega
          exact ⟨by simp [selectResponse, h1, h2],
            by omega, fun _ => h1⟩
    · by_cases h3 : f.packet.bytes.length = 48
      · have hne48 : extent a 48 ≠ 48 := fun e => h1 (by omega)
        simp [h3, hne48, Pure.pure, Except.pure] at hpc
        subst hpc
        simp only [Native.AdmittedExtent.branch, reduceCtorEq, false_and, ↓reduceIte,
          Pure.pure, Except.pure, Except.ok.injEq] at hpo
        subst hpo
        exact ⟨by simp [selectResponse, h3, hne48],
          by omega, fun h => by cases h⟩
      · simp [h1, h3] at hpc

/-- `NativeLease::issue_protected` on `Response` routes is an exact 1-to-1 refinement of live
`Native.verifyReplyWire`, `Rpc.checkEcho`, and `Native.borrow`:
* `Ok pl` iff `verifyReplyWire` produces `.ok .responseValue` (and `Native.borrow` yields a live loan);
* `Err (NonValueResponse o)` iff `verifyReplyWire` produces `.ok (outcomeShape o)` for a legal
  non-value response (`Failed`, `FinalRefusal`, `AdvisoryRefusal`) and `Native.borrow` yields no loan;
* any other `Err e` iff `verifyReplyWire` produces `.error why` with `absBorrowError e = some why`. -/
theorem issue_protected_response_refines (x : arrival.AdmittedArrival)
    (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame) (wait : Wait)
    (created ttl : Option Nat)
    (hw : WireProtectedOf x.wire (.reply c tie) a)
    (hx : ArrivalOf x (.reply c tie) a f)
    (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight (.reply c tie) a f = .ok (absBranch x.branch))
    (hs : x.screened = true)
    (hscr : ScreenedSpec (.reply c tie) a f wait created ttl)
    (hcarry : ScreenedCarry x.wire x.expected_sender x.reply (.reply c tie) f)
    (hnum : ∀ d, x.expected_sender = some d → WireNumbersOf x.wire d c.plan f.packet.sender) :
    ∃ r, lease.NativeLease.impl.issue_protected x = ok r ∧
      match r with
      | .Ok pl =>
          pl.verified.frame_octets = x.image ∧
          pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
          pl.lease.holder = .Held ∧
          (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue ∧
          ∃ v l, (Native.borrow (.reply c tie) a f wait created ttl).loan = some (v, l) ∧
            LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path
      | .Err (.NonValueResponse outcome) =>
          OutcomeWF outcome ∧ outcome ≠ .Value ∧
          (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) ∧
          (Native.borrow (.reply c tie) a f wait created ttl).loan = none
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (Native.verifyReplyWire c a f.packet).outcome = .error why ∧
            (Native.borrow (.reply c tie) a f wait created ttl).loan = none := by
  obtain ⟨hw_wire, hal, rel, hrel, hord, hsh⟩ := hw
  obtain ⟨hkey, hlay, hprof, _⟩ := hx
  obtain ⟨sender, rep, hsender, _, hrep, hcid, hsent, houter⟩ := hcarry
  obtain ⟨n, hbind, hn_exp, hn_decl⟩ := hnum sender hsender
  obtain ⟨_, hout_eq, hadm_eq⟩ := assessWithAge_of_screened hscr hpre
  have hmem : member c.plan f.packet.sender = true := hscr.2.2.1
  obtain ⟨hsel_resp, hlen48, hval_len⟩ := preflight_response_branch hpre
  have hrt : x.wire.route_profile = .Response := by
    cases h : x.wire.route_profile <;> simp [h, ProfileOf] at hprof ⊢
  have hcall_eq : absReplyExpectation rep = ⟨c.clientID, c.sent, f.packet.outer⟩ := by
    simp [absReplyExpectation, hcid, hsent, houter]
  have hoff_ge : 48 ≤ offset a 48 := by
    rw [offset_of_layout hlay]
    exact roundUp_ge x.wire.agreed_layout.alignment_bytes.val 48 (by rw [← hlay.2]; exact hal)
  have hilen : 48 ≤ x.image.length := by rw [← oct_length, hb]; exact hlen48
  have hnlt : ¬ UScalar.cast UScalarTy.U64 (Slice.len x.image) <
      core.convert.num.FromU64U32.from profile.METHOD_HEADER_LEN := by
    intro hlt
    have h1 : (UScalar.cast UScalarTy.U64 (Slice.len x.image)).val <
        (core.convert.num.FromU64U32.from profile.METHOD_HEADER_LEN).val := hlt
    rw [cast_u64_len, from_u64_u32_val] at h1
    simp [profile.METHOD_HEADER_LEN] at h1
    change x.image.val.length < 48 at h1
    simp [Slice.length] at hilen; omega
  obtain ⟨f29, hf29, hf29v⟩ := read_field_some_of_le x.image 29#usize 1#usize (by scalar_tac) (by scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at hf29v
  obtain ⟨spSl, hspSl, hspVal⟩ := wire_covered_spans_spec x.wire
  obtain ⟨sdSl, hsdSl, hsdVal⟩ := wire_declared_senders_spec x.wire
  have hnum_eq : absNumbers sender sdSl = n := by
    unfold absNumbers
    rcases n with ⟨exp, decl⟩
    simp only [hsdVal] at hn_exp hn_decl ⊢
    simp [hn_exp, hn_decl]
  have hloan_none_of_vrw : ∀ why, (Native.verifyReplyWire c a f.packet).outcome = .error why →
      (Native.borrow (.reply c tie) a f wait created ttl).loan = none := by
    intro why herr
    have hout_a : (assessWithAge (.reply c tie) a f (wallReading wait)
        (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error why := by
      rw [hout_eq]; exact herr
    unfold Native.borrow; dsimp only
    split
    · rename_i sh _ _ heq1 _; rw [hout_a] at heq1; cases heq1
    · rfl
  have hf29_zero : (f29 = 0#u128) ↔ E2E.field f.packet.bytes 29 1 = 0 := by
    rw [u128_eq_iff, hf29v, hb]; rfl
  have hresp_body : ∀ (isVal : Bool) (hisVal_eq : isVal = decide (absBranch x.branch = .value)),
      ∃ r,
        (do
          let i1 ← layout.usize_to_u64 (Slice.len x.image)
          let i2 ← layout.u32_to_u64 profile.METHOD_HEADER_LEN
          if i1 < i2 then
            ok (core.result.Result.Err (lease.BorrowError.Wire up_wire_e2e.profile1.E2eError.Corrupt))
          else
            let o ← profile.read_field x.image 29#usize 1#usize
            match o with
            | none => ok (core.result.Result.Err (lease.BorrowError.Wire up_wire_e2e.profile1.E2eError.Corrupt))
            | some val =>
              if (isVal != decide (val = 0#u128)) = true then
                ok (core.result.Result.Err (lease.BorrowError.Wire up_wire_e2e.profile1.E2eError.Corrupt))
              else
                let spans ←
                  if isVal = true then layout.NativeWire.impl.covered_spans x.wire
                  else ok (Array.to_slice (Std.Array.empty up_wire_e2e.profile1.CoveredSpan))
                let s ← layout.NativeWire.impl.declared_senders x.wire
                let r1 ← up_wire_e2e.profile1.E2eProfile1.impl.verify_spans
                  up_wire_e2e.profile1.FrameKind.Response sender s x.image spans
                match r1 with
                | core.result.Result.Ok vs =>
                  match x.reply with
                  | none => ok (core.result.Result.Err lease.BorrowError.Tie)
                  | some reply =>
                    let r2 ← up_wire_e2e.profile1.VerifiedSpans.impl.check_echo vs reply
                    match r2 with
                    | core.result.Result.Ok _ =>
                      if isVal = true then
                        let nl ← layout.NativeWire.impl.layout x.wire
                        let i3 ← profile.NativeProfile.impl.header_len profile.NativeProfile.Response
                        ok (core.result.Result.Ok
                          ({ lease := { lease_key := x.lease_key, holder := lease.ReturnStatus.Held,
                                        agreed_layout := nl, header_bytes := i3 },
                             verified := vs } : lease.ProtectedLease))
                      else
                        let o1 ← up_wire_e2e.profile1.VerifiedSpans.impl.reply_outcome vs
                        match o1 with
                        | none => ok (core.result.Result.Err (lease.BorrowError.Wire up_wire_e2e.profile1.E2eError.Corrupt))
                        | some outcome => ok (core.result.Result.Err (lease.BorrowError.NonValueResponse outcome))
                    | core.result.Result.Err echo_err =>
                      match echo_err with
                      | up_wire_e2e.response.EchoError.NotAResponse =>
                        ok (core.result.Result.Err (lease.BorrowError.Wire up_wire_e2e.profile1.E2eError.Corrupt))
                      | up_wire_e2e.response.EchoError.ClientMismatch =>
                        ok (core.result.Result.Err lease.BorrowError.Misaddressed)
                      | up_wire_e2e.response.EchoError.StampMismatch =>
                        let ss ← up_wire_e2e.profile1.VerifiedSpans.impl.stamp vs
                        let i3 ← up_wire_e2e.stamp.Incarnation.impl.get ss.incarnation
                        let i4 ← up_wire_e2e.stamp.Incarnation.impl.get reply.sent_stamp.incarnation
                        if (i3 != i4) = true then ok (core.result.Result.Err lease.BorrowError.Stale)
                        else ok (core.result.Result.Err lease.BorrowError.WrongCall)
                      | up_wire_e2e.response.EchoError.StatusMismatch =>
                        ok (core.result.Result.Err lease.BorrowError.OuterStatus)
                | core.result.Result.Err err =>
                  ok (core.result.Result.Err (lease.BorrowError.Wire err))) = ok r ∧
        match r with
        | .Ok pl =>
            pl.verified.frame_octets = x.image ∧
            pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
            pl.lease.holder = .Held ∧
            (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue ∧
            ∃ v l, (Native.borrow (.reply c tie) a f wait created ttl).loan = some (v, l) ∧
              LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path
        | .Err (.NonValueResponse outcome) =>
            OutcomeWF outcome ∧ outcome ≠ .Value ∧
            (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) ∧
            (Native.borrow (.reply c tie) a f wait created ttl).loan = none
        | .Err e =>
            ∃ why, absBorrowError e = some why ∧
              (Native.verifyReplyWire c a f.packet).outcome = .error why ∧
              (Native.borrow (.reply c tie) a f wait created ttl).loan = none := by
    intro isVal hisVal_eq
    simp only [usize_to_u64_eq, u32_to_u64_eq, hnlt, hf29, bind_ok]
    by_cases hrow : (absBranch x.branch = .value ↔ E2E.field f.packet.bytes 29 1 = 0)
    · have hrow_eq : (isVal != decide (f29 = 0#u128)) = false := by
        simp only [bne_eq_false_iff_eq, hisVal_eq]
        exact decide_eq_decide.mpr (hrow.trans hf29_zero.symm)
      simp only [hrow_eq, Bool.false_eq_true, ↓reduceIte]
      set emptySl : Slice up_wire_e2e.profile1.CoveredSpan :=
        Array.to_slice (Std.Array.empty up_wire_e2e.profile1.CoveredSpan)
      set activeSpans : Slice up_wire_e2e.profile1.CoveredSpan :=
        if isVal then spSl else emptySl
      have hsp_branch :
          (if isVal = true then layout.NativeWire.impl.covered_spans x.wire
           else ok (Array.to_slice (Std.Array.empty up_wire_e2e.profile1.CoveredSpan))) = ok activeSpans := by
        cases isVal <;> simp [activeSpans, emptySl, hspSl]
      rw [hsp_branch, bind_ok, hsdSl, bind_ok]
      obtain ⟨rv, hrv, hspec⟩ := ok_of_spec (e2e_verify_spans_spec .Response sender sdSl x.image activeSpans)
      rw [hrv, bind_ok]
      have hcov_act : coveredSpansBytes ((oct x.image).drop 48) activeSpans.val =
          if absBranch x.branch = .value then Native.meaningful a 48 f.packet.bytes else [] := by
        cases hbr : x.branch
        · have : isVal = true := by simpa [hbr, absBranch] using hisVal_eq
          simp only [activeSpans, this, ↓reduceIte, hspVal, absBranch, hb]
          exact coveredSpansBytes_eq_meaningful a 48 f.packet.bytes rel _ hrel hoff_ge hsh
        · have : isVal = false := by simpa [hbr, absBranch] using hisVal_eq
          simp [activeSpans, this, emptySl, Array.to_slice, Std.Array.empty, coveredSpansBytes, absBranch]
      have hsv_act : spansValid ((oct x.image).drop 48) 0 activeSpans.val = true := by
        cases hbr : x.branch
        · have : isVal = true := by simpa [hbr, absBranch] using hisVal_eq
          simp only [activeSpans, this, ↓reduceIte, hspVal, hb]
          have hlen_ext := hval_len (by simp [hbr, absBranch])
          exact spansValid_of_ordered_shifted a 48 f.packet.bytes rel _ hoff_ge hord hsh (by omega)
        · have : isVal = false := by simpa [hbr, absBranch] using hisVal_eq
          simp [activeSpans, this, emptySl, Array.to_slice, Std.Array.empty, spansValid]
      dsimp only at hspec
      simp only [absFrameKind, E2E.headerSize, hcov_act, hsv_act, hnum_eq, Bool.true_and] at hspec
      simp only [hb] at hspec
      cases rv with
      | Err err =>
        obtain ⟨fault, hfault, hcond⟩ := hspec
        have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error (.wire fault) := by
          unfold Native.verifyReplyWire
          simp only [Id.run, hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsel_resp,
            decide_eq_true hrow]
          cases hint : E2E.integrity .response f.packet.bytes
              (if absBranch x.branch = .value then Native.meaningful a 48 f.packet.bytes else []) true with
          | false =>
            simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
            subst hcond; simp [reject, Pure.pure]
          | true =>
            simp only [hint, ↓reduceIte] at hcond
            simp [hbind, hcond, reject, Pure.pure]
        exact ⟨.Err (.Wire err), rfl, .wire fault, by simp [absBorrowError, hfault], herr_vrw,
          hloan_none_of_vrw _ herr_vrw⟩
      | Ok vs =>
        obtain ⟨_, hint, hcls, hfo, hcs, hhk⟩ := hspec
        simp only [hrep]
        obtain ⟨recho, hrecho, hecho_spec⟩ := ok_of_spec (e2e_verified_spans_check_echo_spec vs rep)
        rw [hrecho, bind_ok]
        rw [hfo, hhk, hb, hcall_eq] at hecho_spec
        cases recho with
        | Err echo_err =>
          obtain ⟨_, hcause⟩ := hecho_spec
          cases echo_err with
          | NotAResponse => exact absurd rfl hcause
          | ClientMismatch =>
            unfold EchoCause at hcause
            have hce : Rpc.checkEcho ⟨c.clientID, c.sent, f.packet.outer⟩ f.packet.bytes =
                some .misaddressed := by simp [Rpc.checkEcho, hcause]
            have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error .misaddressed := by
              unfold Native.verifyReplyWire
              simp [Id.run, hmem, hsel_resp, decide_eq_true hrow, hint, hbind, hcls, hce, reject, Pure.pure]
            exact ⟨.Err .Misaddressed, rfl, .misaddressed, rfl, herr_vrw, hloan_none_of_vrw _ herr_vrw⟩
          | StatusMismatch =>
            unfold EchoCause at hcause
            obtain ⟨hc1, hc2, hc3⟩ := hcause
            have hce : Rpc.checkEcho ⟨c.clientID, c.sent, f.packet.outer⟩ f.packet.bytes =
                some .outerStatus := by simp [Rpc.checkEcho, hc1, hc2, hc3]
            have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error .outerStatus := by
              unfold Native.verifyReplyWire
              simp [Id.run, hmem, hsel_resp, decide_eq_true hrow, hint, hbind, hcls, hce, reject, Pure.pure]
            exact ⟨.Err .OuterStatus, rfl, .outerStatus, rfl, herr_vrw, hloan_none_of_vrw _ herr_vrw⟩
          | StampMismatch =>
            unfold EchoCause at hcause
            obtain ⟨hc1, hc2⟩ := hcause
            obtain ⟨ss, hss, hssv⟩ := ok_of_spec (e2e_verified_spans_stamp_spec vs)
            rw [hfo, hb] at hssv
            simp only [hss, up_wire_e2e.stamp.Incarnation.impl.get, bind_ok]
            have hinc_eq : ss.incarnation.raw.val = (E2E.stamp f.packet.bytes).incarnation := by
              have := congrArg E2E.Stamp.incarnation hssv; simpa [absStamp] using this
            have hcnt_eq : ss.counter.raw.val = (E2E.stamp f.packet.bytes).counter := by
              have := congrArg E2E.Stamp.counter hssv; simpa [absStamp] using this
            have hsinc_eq : rep.sent_stamp.incarnation.raw.val = c.sent.incarnation := by
              have := congrArg E2E.Stamp.incarnation hsent; simpa [absStamp] using this
            have hscnt_eq : rep.sent_stamp.counter.raw.val = c.sent.counter := by
              have := congrArg E2E.Stamp.counter hsent; simpa [absStamp] using this
            by_cases hinc : (E2E.stamp f.packet.bytes).incarnation ≠ c.sent.incarnation
            · have hne_u : (ss.incarnation.raw != rep.sent_stamp.incarnation.raw) = true := by
                rw [bne_true_val, hinc_eq, hsinc_eq]; exact hinc
              have hce : Rpc.checkEcho ⟨c.clientID, c.sent, f.packet.outer⟩ f.packet.bytes = some .stale := by
                simp [Rpc.checkEcho, hc1, hinc]
              have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error .stale := by
                unfold Native.verifyReplyWire
                simp [Id.run, hmem, hsel_resp, decide_eq_true hrow, hint, hbind, hcls, hce, reject, Pure.pure]
              simp only [hne_u, ↓reduceIte]
              exact ⟨.Err .Stale, rfl, .stale, rfl, herr_vrw, hloan_none_of_vrw _ herr_vrw⟩
            · have hinc_same : (E2E.stamp f.packet.bytes).incarnation = c.sent.incarnation :=
                Classical.not_not.mp hinc
              have hcnt_ne : (E2E.stamp f.packet.bytes).counter ≠ c.sent.counter := by
                intro hce_eq
                apply hc2
                cases h1 : E2E.stamp f.packet.bytes; cases h2 : c.sent
                simp_all
              have hne_u : (ss.incarnation.raw != rep.sent_stamp.incarnation.raw) = false := by
                rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hinc_eq, hsinc_eq, hinc_same])
              have hce : Rpc.checkEcho ⟨c.clientID, c.sent, f.packet.outer⟩ f.packet.bytes = some .wrongCall := by
                simp [Rpc.checkEcho, hc1, hinc_same, hcnt_ne]
              have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error .wrongCall := by
                unfold Native.verifyReplyWire
                simp [Id.run, hmem, hsel_resp, decide_eq_true hrow, hint, hbind, hcls, hce, reject, Pure.pure]
              simp only [hne_u, Bool.false_eq_true, ↓reduceIte]
              exact ⟨.Err .WrongCall, rfl, .wrongCall, rfl, herr_vrw, hloan_none_of_vrw _ herr_vrw⟩
        | Ok _ =>
          obtain ⟨_, hecho_true⟩ := hecho_spec
          have hce_none : Rpc.checkEcho ⟨c.clientID, c.sent, f.packet.outer⟩ f.packet.bytes = none := by
            unfold E2E.echoes at hecho_true
            simp only [decide_eq_true_eq] at hecho_true
            obtain ⟨h1, h2, h3⟩ := hecho_true
            unfold Rpc.checkEcho
            simp [h1, h2, h3]
          cases hbr : x.branch with
          | Value =>
            have hisT : isVal = true := by simpa [hbr, absBranch] using hisVal_eq
            have hres0 : E2E.field f.packet.bytes 29 1 = 0 := hrow.mp (by simp [hbr, absBranch])
            have hint' : E2E.integrity .response f.packet.bytes (Native.meaningful a 48 f.packet.bytes) true = true := by
              simpa [hbr, absBranch] using hint
            have hvrw_ok : (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue := by
              unfold Native.verifyReplyWire
              simp [Id.run, hmem, hsel_resp, hbr, absBranch, hint', hbind, hcls, hce_none, hres0, Pure.pure]
            rw [show (Native.wireCheck (.reply c tie) a f.packet).outcome = .ok .responseValue from hvrw_ok] at hout_eq
            have hloan := borrow_loan_of_ok hout_eq hadm_eq
            simp only [Shape.value, ↓reduceIte] at hloan
            obtain ⟨v, l, hln, h1, h2, h3, h4, h5, h6⟩ := hloan
            simp only [hisT, ↓reduceIte, layout.NativeWire.impl.layout, header_len_eq, bind_ok]
            refine ⟨.Ok _, rfl, hfo, by rw [hcs]; simp [activeSpans, hisT, hspVal], rfl, hvrw_ok,
              v, l, hln, ⟨h1.trans hkey.symm, h2, ?_, ?_, ?_⟩, h5.trans hb.symm, h6⟩
            · rw [h3]; exact hlay.1
            · rw [h3]; exact hlay.2
            · rw [h4]; rfl
          | HeaderOnly =>
            have hisF : isVal = false := by simpa [hbr, absBranch] using hisVal_eq
            have hres_ne0 : E2E.field f.packet.bytes 29 1 ≠ 0 := by
              intro h0; have := hrow.mpr h0; simp [hbr, absBranch] at this
            simp only [hisF, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (e2e_verified_spans_reply_outcome_spec vs)
            rw [hro, bind_ok]
            rw [hfo, hhk, hb] at hro_spec
            cases ro with
            | none =>
              have hrt_f := hro_spec rfl
              have hrt_t : E2E.responseTuple (E2E.field f.packet.bytes 29 1)
                  (E2E.field f.packet.bytes 30 2) (E2E.field f.packet.bytes 32 1) = true := by
                unfold E2E.integrity at hint
                simp only [Bool.and_eq_true] at hint
                have hm := hint.1.1.2
                unfold E2E.methodOK at hm
                simp only [Bool.and_eq_true] at hm
                exact hm.2
              rw [hrt_t] at hrt_f; cases hrt_f
            | some outcome =>
              obtain ⟨_, hwf, hrow_out⟩ := hro_spec
              have hres_eq : E2E.field f.packet.bytes 29 1 = (outcomeRow outcome).1 :=
                (congrArg Prod.fst hrow_out).symm
              have hne_val : outcome ≠ .Value := by
                intro h; rw [h] at hres_eq; exact hres_ne0 hres_eq
              have hvrw_ok : (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) := by
                unfold Native.verifyReplyWire
                simp only [Id.run, hmem, hsel_resp, decide_eq_true hrow, hint, hbind, hcls, hce_none,
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure]
                rw [hres_eq]
                cases outcome with
                | Value => exact absurd rfl hne_val
                | Failed rc => rfl
                | FinalRefusal rk => rfl
                | AdvisoryRefusal rk => rfl
              rw [show (Native.wireCheck (.reply c tie) a f.packet).outcome = .ok (outcomeShape outcome) from hvrw_ok] at hout_eq
              have hloan := borrow_loan_of_ok hout_eq hadm_eq
              have hnotv : (outcomeShape outcome).value = false := by
                cases outcome with
                | Value => exact absurd rfl hne_val
                | Failed _ => rfl
                | FinalRefusal _ => rfl
                | AdvisoryRefusal _ => rfl
              simp only [hnotv, Bool.false_eq_true, ↓reduceIte] at hloan
              exact ⟨.Err (.NonValueResponse outcome), rfl, hwf, hne_val, hvrw_ok, hloan⟩
    · have hrow_ne : (isVal != decide (f29 = 0#u128)) = true := by
        simp only [bne_iff_ne, ne_eq, hisVal_eq]
        intro hdec
        have hiff := decide_eq_decide.mp hdec
        exact hrow (hiff.trans hf29_zero)
      simp only [hrow_ne, ↓reduceIte]
      have herr_vrw : (Native.verifyReplyWire c a f.packet).outcome = .error (.wire .corrupt) := by
        unfold Native.verifyReplyWire
        simp [Id.run, hmem, hsel_resp, decide_eq_false hrow, E2E.integrity, reject, Pure.pure]
      exact ⟨.Err (.Wire .Corrupt), rfl, .wire .corrupt, rfl, herr_vrw, hloan_none_of_vrw _ herr_vrw⟩
  unfold lease.NativeLease.impl.issue_protected
  simp only [hs, ↓reduceIte, layout.NativeWire.impl.profile, hrt, hsender, bind_ok]
  cases hbr : x.branch with
  | Value =>
    rw [bind_ok]
    exact hresp_body true (by simp [hbr, absBranch])
  | HeaderOnly =>
    rw [bind_ok]
    exact hresp_body false (by simp [hbr, absBranch])

/-! ## `ProtectedLease` accessors and custody release -/

theorem protected_lease_key_refines (pl : lease.ProtectedLease) (l : Lease) (hl : LeaseOf pl.lease l) :
    ∃ k, lease.ProtectedLease.impl.key pl = ok k ∧ absKey k = l.identity :=
  lease_key_refines pl.lease l hl

theorem protected_lease_owner_refines (pl : lease.ProtectedLease) (l : Lease) (hl : LeaseOf pl.lease l) :
    ∃ o, lease.ProtectedLease.impl.owner pl = ok o ∧ absOwner o = l.owner :=
  lease_owner_refines pl.lease l hl

theorem protected_lease_layout_refines (pl : lease.ProtectedLease) (l : Lease) (hl : LeaseOf pl.lease l) :
    ∃ x, lease.ProtectedLease.impl.layout pl = ok x ∧ x.size_bytes.val = l.layout.size ∧
      x.alignment_bytes.val = l.layout.alignment :=
  lease_layout_refines pl.lease l hl

theorem protected_lease_header_len_refines (pl : lease.ProtectedLease) (l : Lease) (hl : LeaseOf pl.lease l) :
    ∃ h, lease.ProtectedLease.impl.header_len pl = ok h ∧ h.val = l.headerLen :=
  lease_header_len_refines pl.lease l hl

theorem protected_lease_verified_refines (pl : lease.ProtectedLease) :
    lease.ProtectedLease.impl.verified pl = ok pl.verified := rfl

theorem protected_lease_data_id_refines (pl : lease.ProtectedLease) :
    ∃ d, lease.ProtectedLease.impl.data_id pl = ok d ∧
      d.raw.val = E2E.field (oct pl.verified.frame_octets) 0 4 :=
  ok_of_spec (e2e_verified_spans_data_id_spec pl.verified)

theorem protected_lease_stamp_refines (pl : lease.ProtectedLease) :
    ∃ s, lease.ProtectedLease.impl.stamp pl = ok s ∧
      absStamp s = E2E.stamp (oct pl.verified.frame_octets) :=
  ok_of_spec (e2e_verified_spans_stamp_spec pl.verified)

theorem protected_lease_span_count_refines (pl : lease.ProtectedLease) :
    ∃ n, lease.ProtectedLease.impl.span_count pl = ok n ∧
      n.val = pl.verified.covered_spans.val.length :=
  ok_of_spec (e2e_verified_spans_span_count_spec pl.verified)

theorem protected_lease_span_refines (pl : lease.ProtectedLease) (idx : Usize) :
    ∃ r, lease.ProtectedLease.impl.span pl idx = ok r ∧
      let payload := (oct pl.verified.frame_octets).drop (E2E.headerSize (absFrameKind pl.verified.header_kind))
      match r with
      | some s =>
          ∃ hlt : idx.val < pl.verified.covered_spans.val.length,
            let sp := pl.verified.covered_spans.val[idx.val]'hlt
            E2E.headerSize (absFrameKind pl.verified.header_kind) ≤ (oct pl.verified.frame_octets).length ∧
            sp.offset.val + sp.len.val ≤ payload.length ∧
            oct s = (payload.drop sp.offset.val).take sp.len.val
      | none =>
          ∀ hlt : idx.val < pl.verified.covered_spans.val.length,
            let sp := pl.verified.covered_spans.val[idx.val]'hlt
            ¬ (E2E.headerSize (absFrameKind pl.verified.header_kind) ≤ (oct pl.verified.frame_octets).length ∧
               sp.offset.val + sp.len.val ≤ payload.length) :=
  ok_of_spec (e2e_verified_spans_span_spec pl.verified idx)

theorem protected_lease_release_refines (pl : lease.ProtectedLease) (t : lease.ReturnTiming) (l : Lease)
    (hl : LeaseOf pl.lease l) :
    ∃ r, lease.ProtectedLease.impl.release pl t = ok r ∧ LeaseOf r (Native.release l (immediateB t)) :=
  lease_release_refines pl.lease t l hl

/-! ## Padding-byte invariance for `issue_protected` and `ProtectedLease::span` -/

private theorem field_eq_of_take_eq {bs1 bs2 : Bytes} {h o w : Nat}
    (htake : bs1.take h = bs2.take h) (hbound : o + w ≤ h) :
    E2E.field bs1 o w = E2E.field bs2 o w := by
  unfold E2E.field
  have hslice : ∀ bs : Bytes, (bs.drop o).take w = ((bs.take h).drop o).take w := by
    intro bs
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hslice bs1, hslice bs2, htake]

private theorem stamp_eq_of_take_eq {bs1 bs2 : Bytes} {h : Nat}
    (htake : bs1.take h = bs2.take h) (h24 : 24 ≤ h) :
    E2E.stamp bs1 = E2E.stamp bs2 := by
  unfold E2E.stamp
  rw [field_eq_of_take_eq htake (by omega : 8 + 6 ≤ h),
      field_eq_of_take_eq htake (by omega : 14 + 10 ≤ h)]

private theorem methodOK_eq_of_take_eq {k : E2E.Kind} {bs1 bs2 : Bytes}
    (htake : bs1.take (E2E.headerSize k) = bs2.take (E2E.headerSize k)) :
    E2E.methodOK k bs1 = E2E.methodOK k bs2 := by
  cases k with
  | topic => rfl
  | request =>
    unfold E2E.methodOK
    have h48 : E2E.headerSize .request = 48 := rfl
    rw [h48] at htake
    rw [field_eq_of_take_eq htake (by omega : 24 + 4 ≤ 48),
        field_eq_of_take_eq htake (by omega : 0 + 4 ≤ 48),
        field_eq_of_take_eq htake (by omega : 28 + 1 ≤ 48),
        field_eq_of_take_eq htake (by omega : 29 + 11 ≤ 48)]
  | response =>
    unfold E2E.methodOK
    have h48 : E2E.headerSize .response = 48 := rfl
    rw [h48] at htake
    rw [field_eq_of_take_eq htake (by omega : 28 + 1 ≤ 48),
        field_eq_of_take_eq htake (by omega : 33 + 7 ≤ 48),
        field_eq_of_take_eq htake (by omega : 29 + 1 ≤ 48),
        field_eq_of_take_eq htake (by omega : 30 + 2 ≤ 48),
        field_eq_of_take_eq htake (by omega : 32 + 1 ≤ 48)]

private theorem stored_eq_of_take_eq {k : E2E.Kind} {bs1 bs2 : Bytes}
    (htake : bs1.take (E2E.headerSize k) = bs2.take (E2E.headerSize k)) :
    E2E.stored k bs1 = E2E.stored k bs2 := by
  unfold E2E.stored
  have hge : 8 ≤ E2E.headerSize k := by cases k <;> decide
  exact field_eq_of_take_eq htake (by omega)

private theorem spansValid_eq_of_len_eq {bs1 bs2 : Bytes} (hlen : bs1.length = bs2.length) :
    ∀ (cursor : Nat) (cs : List up_wire_e2e.profile1.CoveredSpan),
      spansValid bs1 cursor cs = spansValid bs2 cursor cs
  | _, [] => rfl
  | cursor, c :: rest => by
    unfold spansValid
    rw [hlen, spansValid_eq_of_len_eq hlen]

/-- Padding-byte invariance for Profile 1 multi-span verification: two frames of equal length that
agree on their `H`-byte header and on every byte inside `covered_spans` produce the exact same
`verify_spans` integrity and Data-ID decision, and identical verified span slices, regardless of
arbitrary mutations to alignment gap or internal/tail padding bytes outside `covered_spans`. -/
theorem verify_spans_padding_invariant (k : up_wire_e2e.profile1.FrameKind)
    (expected : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId)
    (f1 f2 : Slice U8) (spans : Slice up_wire_e2e.profile1.CoveredSpan)
    (hlen : (oct f1).length = (oct f2).length)
    (hhdr : (oct f1).take (E2E.headerSize (absFrameKind k)) =
      (oct f2).take (E2E.headerSize (absFrameKind k)))
    (hspans : ∀ s ∈ spans.val,
      (((oct f1).drop (E2E.headerSize (absFrameKind k))).drop s.offset.val).take s.len.val =
      (((oct f2).drop (E2E.headerSize (absFrameKind k))).drop s.offset.val).take s.len.val) :
    ∃ r1 r2,
      up_wire_e2e.profile1.E2eProfile1.impl.verify_spans k expected declared f1 spans = ok r1 ∧
      up_wire_e2e.profile1.E2eProfile1.impl.verify_spans k expected declared f2 spans = ok r2 ∧
      match r1, r2 with
      | .Ok v1, .Ok v2 =>
          (∀ idx, ∃ s1 s2,
            up_wire_e2e.profile1.VerifiedSpans.impl.span v1 idx = ok s1 ∧
            up_wire_e2e.profile1.VerifiedSpans.impl.span v2 idx = ok s2 ∧
            s1.map oct = s2.map oct)
      | .Err e1, .Err e2 => absFault? e1 = absFault? e2
      | _, _ => False := by
  obtain ⟨r1, hr1, hs1⟩ := ok_of_spec (e2e_verify_spans_spec k expected declared f1 spans)
  obtain ⟨r2, hr2, hs2⟩ := ok_of_spec (e2e_verify_spans_spec k expected declared f2 spans)
  have hge8 : 8 ≤ E2E.headerSize (absFrameKind k) := by cases k <;> decide
  have hfront : (oct f1).take (E2E.headerSize (absFrameKind k) - 8) =
      (oct f2).take (E2E.headerSize (absFrameKind k) - 8) := by
    have h1 := congrArg (List.take (E2E.headerSize (absFrameKind k) - 8)) hhdr
    simp only [List.take_take, Nat.min_eq_left (by omega : E2E.headerSize (absFrameKind k) - 8 ≤ E2E.headerSize (absFrameKind k))] at h1
    exact h1
  have hcov : coveredSpansBytes ((oct f1).drop (E2E.headerSize (absFrameKind k))) spans.val =
      coveredSpansBytes ((oct f2).drop (E2E.headerSize (absFrameKind k))) spans.val := by
    unfold coveredSpansBytes
    exact List.flatMap_congr hspans
  have hsv : spansValid ((oct f1).drop (E2E.headerSize (absFrameKind k))) 0 spans.val =
      spansValid ((oct f2).drop (E2E.headerSize (absFrameKind k))) 0 spans.val :=
    spansValid_eq_of_len_eq (by simp [hlen]) 0 spans.val
  have hint : E2E.integrity (absFrameKind k) (oct f1)
        (coveredSpansBytes ((oct f1).drop (E2E.headerSize (absFrameKind k))) spans.val) true =
      E2E.integrity (absFrameKind k) (oct f2)
        (coveredSpansBytes ((oct f2).drop (E2E.headerSize (absFrameKind k))) spans.val) true := by
    unfold E2E.integrity
    rw [hlen, field_eq_of_take_eq hhdr (by cases k <;> decide : 4 + 4 ≤ E2E.headerSize (absFrameKind k)),
      methodOK_eq_of_take_eq hhdr, hfront, hcov, stored_eq_of_take_eq hhdr]
  have hid : E2E.field (oct f1) 0 4 = E2E.field (oct f2) 0 4 :=
    field_eq_of_take_eq hhdr (by cases k <;> decide : 0 + 4 ≤ E2E.headerSize (absFrameKind k))
  refine ⟨r1, r2, hr1, hr2, ?_⟩
  cases r1 with
  | Ok v1 =>
    cases r2 with
    | Ok v2 =>
      intro idx
      obtain ⟨s1, hs1_sp, hsp1⟩ := ok_of_spec (e2e_verified_spans_span_spec v1 idx)
      obtain ⟨s2, hs2_sp, hsp2⟩ := ok_of_spec (e2e_verified_spans_span_spec v2 idx)
      refine ⟨s1, s2, hs1_sp, hs2_sp, ?_⟩
      obtain ⟨_, _, _, hfo1, hcs1, hhk1⟩ := hs1
      obtain ⟨_, _, _, hfo2, hcs2, hhk2⟩ := hs2
      rw [hfo1, hcs1, hhk1] at hsp1
      rw [hfo2, hcs2, hhk2] at hsp2
      cases s1 <;> cases s2
      · rfl
      · obtain ⟨hlt, hhe, hb, _⟩ := hsp2
        have hbad := hsp1 hlt
        exact absurd ⟨by rw [hlen]; exact hhe, by simp only [List.length_drop, hlen]; simpa using hb⟩ hbad
      · obtain ⟨hlt, hhe, hb, _⟩ := hsp1
        have hbad := hsp2 hlt
        exact absurd ⟨by rw [← hlen]; exact hhe, by simp only [List.length_drop, ← hlen]; simpa using hb⟩ hbad
      · rename_i sl1 sl2
        obtain ⟨hlt1, _, _, ho1⟩ := hsp1
        obtain ⟨hlt2, _, _, ho2⟩ := hsp2
        simp only [Option.map_some, Option.some.injEq]
        rw [ho1, ho2]
        exact hspans (spans.val[idx.val]'hlt1) (List.getElem_mem hlt1)
    | Err e2 =>
      obtain ⟨fault, _, hcond⟩ := hs2
      rw [← hsv, ← hint, ← hid, hs1.1, hs1.2.1, hs1.2.2.1] at hcond
      simp at hcond
  | Err e1 =>
    cases r2 with
    | Ok v2 =>
      obtain ⟨fault, _, hcond⟩ := hs1
      rw [hsv, hint, hid, hs2.1, hs2.2.1, hs2.2.2.1] at hcond
      simp at hcond
    | Err e2 =>
      obtain ⟨f1', hf1', hc1⟩ := hs1
      obtain ⟨f2', hf2', hc2⟩ := hs2
      rw [hsv, hint, hid] at hc1
      rw [hc1] at hc2
      cases hc2
      dsimp only
      rw [hf1', hf2']

/-! ## End-to-end protected borrowing pipeline (`screen -> preflight -> issue_protected`) -/

/-- Full protected borrowing pipeline (`NativeWire::screen` -> `ScreenedArrival::preflight` ->
`NativeLease::issue_protected`) against live `Native.borrow` across `Topic`, `Request`, and
`Response`. -/
theorem protected_borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireProtectedOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf w g m f wait created ttl)
    (hnum : match m with
      | .plain => False
      | .ingress t => ∀ d, g.sender = some d → d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) →
          WireNumbersOf w d t.plan f.packet.sender
      | .reply c _ => ∀ d, g.sender = some d → d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) →
          WireNumbersOf w d c.plan f.packet.sender) :
    ∃ r_scr, layout.NativeWire.impl.screen w rf g = ok r_scr ∧
      match r_scr with
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
            (Native.borrow m a f wait created ttl).loan = none
      | .Ok sa =>
          ∃ r_pre, arrival.ScreenedArrival.impl.preflight sa payload = ok r_pre ∧
            match r_pre with
            | .Err e =>
                ∃ why, absRefusal e = some why ∧
                  (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
                  (Native.borrow m a f wait created ttl).loan = none
            | .Ok adm =>
                adm.image = payload ∧ adm.screened = true ∧
                arrival.AdmittedArrival.impl.plain_image adm = ok none ∧
                ∃ r_prot, lease.NativeLease.impl.issue_protected adm = ok r_prot ∧
                  match m, r_prot with
                  | .ingress t, .Err e =>
                      ∃ fault, absBorrowError e = some (.wire fault) ∧
                        (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) ∧
                        (Native.borrow (.ingress t) a f wait created ttl).loan = none
                  | .ingress t, .Ok pl =>
                      pl.verified.frame_octets = payload ∧ pl.lease.holder = .Held ∧
                      E2E.integrity (Replay.incoming t.plan.key) (oct payload)
                        (Native.meaningful a (header (.ingress t)) (oct payload)) true = true ∧
                      (∀ n j, E2E.bindSource t.plan f.packet.sender = .bound n →
                        Replay.eligible (t.policy n.expected) = true →
                        Replay.onRoute t.plan.key (t.policy n.expected).route = true →
                        (Replay.transact t n.expected (E2E.stamp (oct payload))).stage = .committed j →
                        j.refusal = none →
                        ∃ v l, (Native.borrow (.ingress t) a f wait created ttl).loan = some (v, l) ∧
                          LeaseOf pl.lease l ∧ l.bytes = oct payload ∧ l.path = a.path)
                  | .reply c tie, .Ok pl =>
                      pl.verified.frame_octets = payload ∧ pl.lease.holder = .Held ∧
                      (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue ∧
                      ∃ v l, (Native.borrow (.reply c tie) a f wait created ttl).loan = some (v, l) ∧
                        LeaseOf pl.lease l ∧ l.bytes = oct payload ∧ l.path = a.path
                  | .reply c tie, .Err (.NonValueResponse outcome) =>
                      OutcomeWF outcome ∧ outcome ≠ .Value ∧
                      (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) ∧
                      (Native.borrow (.reply c tie) a f wait created ttl).loan = none
                  | .reply c tie, .Err e =>
                      ∃ why, absBorrowError e = some why ∧
                        (Native.verifyReplyWire c a f.packet).outcome = .error why ∧
                        (Native.borrow (.reply c tie) a f wait created ttl).loan = none
                  | .plain, _ => False := by
  obtain ⟨r_scr, hr_scr, hscr⟩ := wire_screen_refines w rf g m a f wait created ttl hw.1 hf hg
  refine ⟨r_scr, hr_scr, ?_⟩
  cases r_scr with
  | Err e => exact hscr
  | Ok sa =>
    obtain ⟨hw_eq, hf_eq, hw_sa, hf_sa, hscr_spec, hcarry_sa⟩ := hscr
    have hwr_sa : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer := by
      rw [hw_eq, hf_eq]; exact hwr
    obtain ⟨r_pre, hr_pre, _, hpre_rel⟩ :=
      screened_preflight_refines sa payload m a f hw_sa hf_sa hwr_sa hrng
    refine ⟨r_pre, hr_pre, ?_⟩
    have hpre_eq := hpre_rel hb
    rw [← preflight_eq_admission m a f hs] at hpre_eq
    cases r_pre with
    | Err e =>
      cases hpf : Native.preflight m a f with
      | ok br => simp [hpf, ExRel] at hpre_eq
      | error why =>
        simp only [hpf, ExRel] at hpre_eq
        obtain ⟨hout, hnone⟩ := assessWithAge_preflight_error hscr_spec hpf
        exact ⟨why, hpre_eq, hout, hnone⟩
    | Ok adm =>
      cases hpf : Native.preflight m a f with
      | error why => simp [hpf, ExRel] at hpre_eq
      | ok br =>
        simp only [hpf, ExRel] at hpre_eq
        obtain ⟨⟨hbr, himage, harr⟩, hwadm, hsc_true, hes_eq, hrp_eq⟩ := hpre_eq
        rw [← hbr] at hpf
        have hw_adm_w : adm.wire = w := hwadm.trans hw_eq
        have hplain_none : arrival.AdmittedArrival.impl.plain_image adm = ok none := by
          rw [admitted_arrival_plain_image_refines]
          cases hprof : adm.wire.route_profile with
          | Plain =>
            have hp := harr.2.2.1; rw [hprof] at hp; subst hp; exact hnum.elim
          | Topic => rfl
          | Request => rfl
          | Response => rfl
        have hcarry_adm : ScreenedCarry adm.wire adm.expected_sender adm.reply m f := by
          rw [hwadm, hes_eq, hrp_eq]; exact hcarry_sa
        have hsender_g : adm.expected_sender = g.sender := by
          rw [hes_eq]
          unfold layout.NativeWire.impl.screen at hr_scr
          cases hpr : w.route_profile with
          | Plain =>
            have hp := hw.1.1; rw [hpr] at hp; subst hp; exact hnum.elim
          | Topic =>
            rw [hpr] at hr_scr
            cases hgs : g.sender with
            | none => simp [hgs] at hr_scr
            | some d =>
              obtain ⟨b_mem, hb_mem⟩ : ∃ b, layout.NativeWire.impl.is_declared_sender w d = ok b :=
                ⟨_, wire_is_declared_sender_eq _ _⟩
              simp only [hgs, hb_mem, bind_ok] at hr_scr
              cases b_mem with
              | false => simp at hr_scr
              | true =>
                simp only [↓reduceIte] at hr_scr
                cases hev : profile.NativeProfile.impl.event_ok .Topic g.wait with
                | ret b =>
                  simp only [hev, bind_ok] at hr_scr
                  cases b with
                  | false => simp at hr_scr
                  | true =>
                    simp only [↓reduceIte] at hr_scr
                    cases hfp : rf.presence with
                    | Absent => simp [hfp, bind_ok, uncurry_apply_pair] at hr_scr
                    | Present =>
                      simp only [hfp, bind_ok, uncurry_apply_pair, ↓reduceIte] at hr_scr
                      split at hr_scr
                      · simp at hr_scr
                      · simp only [ok.injEq, core.result.Result.Ok.injEq] at hr_scr; subst hr_scr; rfl
                | _ => simp [hev] at hr_scr
          | Request =>
            rw [hpr] at hr_scr
            cases hgs : g.sender with
            | none => simp [hgs] at hr_scr
            | some d =>
              obtain ⟨b_mem, hb_mem⟩ : ∃ b, layout.NativeWire.impl.is_declared_sender w d = ok b :=
                ⟨_, wire_is_declared_sender_eq _ _⟩
              simp only [hgs, hb_mem, bind_ok] at hr_scr
              cases b_mem with
              | false => simp at hr_scr
              | true =>
                simp only [↓reduceIte] at hr_scr
                cases hev : profile.NativeProfile.impl.event_ok .Request g.wait with
                | ret b =>
                  simp only [hev, bind_ok] at hr_scr
                  cases b with
                  | false => simp at hr_scr
                  | true =>
                    simp only [↓reduceIte] at hr_scr
                    cases hfp : rf.presence with
                    | Absent => simp [hfp, bind_ok, uncurry_apply_pair] at hr_scr
                    | Present =>
                      simp only [hfp, bind_ok, uncurry_apply_pair, ↓reduceIte] at hr_scr
                      split at hr_scr
                      · simp at hr_scr
                      · simp only [ok.injEq, core.result.Result.Ok.injEq] at hr_scr; subst hr_scr; rfl
                | _ => simp [hev] at hr_scr
          | Response =>
            rw [hpr] at hr_scr
            cases hgr : g.response with
            | none => simp [hgr] at hr_scr
            | some resp =>
              obtain ⟨b_cor, hb_cor⟩ : ∃ b, arrival.PendingCall.impl.correlates resp.call resp.observed = ok b :=
                ⟨_, pending_call_correlates_eq _ _⟩
              simp only [hgr, hb_cor, bind_ok] at hr_scr
              cases b_cor with
              | false => simp at hr_scr
              | true =>
                simp only [↓reduceIte] at hr_scr
                cases hgs : g.sender with
                | none => simp [hgs] at hr_scr
                | some d =>
                  obtain ⟨b_mem, hb_mem⟩ : ∃ b, layout.NativeWire.impl.is_declared_sender w d = ok b :=
                    ⟨_, wire_is_declared_sender_eq _ _⟩
                  simp only [hgs, hb_mem, bind_ok] at hr_scr
                  cases b_mem with
                  | false => simp at hr_scr
                  | true =>
                    simp only [↓reduceIte] at hr_scr
                    cases hwr' : lease.WaitPolicy.impl.wall_reading g.wait with
                    | ret ow =>
                      simp only [hwr', bind_ok] at hr_scr
                      cases ow with
                      | none => simp at hr_scr
                      | some now =>
                        by_cases hdl : now > resp.call.deadline
                        · simp [hdl] at hr_scr
                        · simp only [hdl, ↓reduceIte] at hr_scr
                          have htail_s : ∀ (e : Bool),
                              (if e = true then
                                (do
                                  let (pp, b3) ← match rf.presence with
                                    | .Present => ok (view.PayloadPresence.Present, true)
                                    | .Absent => ok (view.PayloadPresence.Absent, false)
                                  if b3 = true then
                                    if (rf.encoding_id != w.encoding_raw) = true then
                                      ok (core.result.Result.Err lease.BorrowError.Unprotected)
                                    else ok (core.result.Result.Ok
                                      ({ wire := w, frame := { rf with presence := pp },
                                         expected_sender := some d, reply := some resp.call.reply } : arrival.ScreenedArrival))
                                  else ok (core.result.Result.Err lease.BorrowError.Unprotected))
                              else ok (core.result.Result.Err lease.BorrowError.Operation)) = ok (.Ok sa) →
                              sa.expected_sender = some d := by
                            intro e heq
                            cases e with
                            | false => simp at heq
                            | true =>
                              simp only [↓reduceIte] at heq
                              cases hfp : rf.presence with
                              | Absent => simp [hfp, bind_ok, uncurry_apply_pair] at heq
                              | Present =>
                                simp only [hfp, bind_ok, uncurry_apply_pair, ↓reduceIte] at heq
                                split at heq
                                · simp at heq
                                · simp only [ok.injEq, core.result.Result.Ok.injEq] at heq; subst heq; rfl
                          cases httl : resp.response_ttl with
                          | none =>
                            simp only [httl] at hr_scr
                            cases hev : profile.NativeProfile.impl.event_ok .Response g.wait with
                            | ret b2 => simp only [hev, bind_ok] at hr_scr; exact htail_s b2 hr_scr
                            | _ => simp [hev] at hr_scr
                          | some ttl =>
                            simp only [httl] at hr_scr
                            by_cases ht0 : ttl > 0#u64
                            · simp only [ht0, ↓reduceIte] at hr_scr
                              cases hcr : resp.response_created with
                              | none => simp [hcr] at hr_scr
                              | some created =>
                                simp only [hcr, lift, bind_ok] at hr_scr
                                cases hadd : U64.checked_add created ttl with
                                | none =>
                                  simp only [hadd, bind_ok, Bool.false_eq_true, ↓reduceIte] at hr_scr
                                  cases hev : profile.NativeProfile.impl.event_ok .Response g.wait with
                                  | ret b2 => simp only [hev, bind_ok] at hr_scr; exact htail_s b2 hr_scr
                                  | _ => simp [hev] at hr_scr
                                | some exp =>
                                  simp only [hadd, bind_ok] at hr_scr
                                  by_cases hage : exp < now
                                  · simp [hage] at hr_scr
                                  · simp only [hage, decide_false, Bool.false_eq_true, ↓reduceIte] at hr_scr
                                    cases hev : profile.NativeProfile.impl.event_ok .Response g.wait with
                                    | ret b2 => simp only [hev, bind_ok] at hr_scr; exact htail_s b2 hr_scr
                                    | _ => simp [hev] at hr_scr
                            · simp only [ht0, ↓reduceIte] at hr_scr
                              cases hev : profile.NativeProfile.impl.event_ok .Response g.wait with
                              | ret b2 => simp only [hev, bind_ok] at hr_scr; exact htail_s b2 hr_scr
                              | _ => simp [hev] at hr_scr
                    | _ => simp [hwr'] at hr_scr
        refine ⟨himage, hsc_true, hplain_none, ?_⟩
        cases m with
        | plain => exact hnum.elim
        | ingress t =>
          have hwp : WireProtectedOf adm.wire (.ingress t) a := by rw [hw_adm_w]; exact hw
          have hnum_adm : ∀ d, adm.expected_sender = some d → WireNumbersOf adm.wire d t.plan f.packet.sender := by
            intro d hd
            obtain ⟨d', hd', hmem', _⟩ := hcarry_adm
            rw [hd] at hd'; cases hd'
            rw [hw_adm_w] at hmem' ⊢
            exact hnum d (by rw [← hsender_g, hd]) hmem'
          obtain ⟨rp, hrp, hpost⟩ := issue_protected_ingress_refines adm t a f wait created ttl
            hwp harr (by rw [himage, hb]) hpf hsc_true hscr_spec hcarry_adm hnum_adm
          refine ⟨rp, hrp, ?_⟩
          cases rp with
          | Err e => exact hpost
          | Ok pl =>
            obtain ⟨h1, _, h3, h4, _, h6⟩ := hpost
            rw [himage] at h1 h4 h6
            exact ⟨h1, h3, h4, h6⟩
        | reply c tie =>
          have hwp : WireProtectedOf adm.wire (.reply c tie) a := by rw [hw_adm_w]; exact hw
          have hnum_adm : ∀ d, adm.expected_sender = some d → WireNumbersOf adm.wire d c.plan f.packet.sender := by
            intro d hd
            obtain ⟨d', _, hd', hmem', _⟩ := hcarry_adm
            rw [hd] at hd'; cases hd'
            rw [hw_adm_w] at hmem' ⊢
            exact hnum d (by rw [← hsender_g, hd]) hmem'
          obtain ⟨rp, hrp, hpost⟩ := issue_protected_response_refines adm c tie a f wait created ttl
            hwp harr (by rw [himage, hb]) hpf hsc_true hscr_spec hcarry_adm hnum_adm
          refine ⟨rp, hrp, ?_⟩
          cases rp with
          | Ok pl =>
            obtain ⟨h1, _, h3, h4, h5⟩ := hpost
            rw [himage] at h1 h5
            exact ⟨h1, h3, h4, h5⟩
          | Err e =>
            cases e with
            | NonValueResponse o => exact hpost
            | _ => exact hpost

end UpWireNativeCore
