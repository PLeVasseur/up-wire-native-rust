-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.WireSetup

/-!
# `layout::NativeWire`: getters, common screening, writer agreement and ordered native admission

Covers `NativeWire::{layout,profile,ceiling,encoding_id,access,matches_writer,value_identity,
screen,precopy,preflight}`, `ScreenedArrival::{precopy,preflight}`,
`PendingArrival::{extent,is_screened,postcopy}` and the `AdmittedArrival` getters against live
`UPProtocol.Spec.Wires.Native` (`matchesWriter`, `valueIdentity`, `screened`, `timedReply`,
`assessWithAge`, `precopy`, `postcopy`, `preflight`, `borrow`) and
`UPProtocol.Spec.Profile.Wires.Native` (`legalAccessOK`, `judge` overflow-checked inner address).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-! ## Getters -/

theorem wire_layout_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ l, layout.NativeWire.impl.layout w = ok l ∧ LayoutOf l a := ⟨_, rfl, hw.2.1⟩

theorem wire_profile_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ p, layout.NativeWire.impl.profile w = ok p ∧ ProfileOf p m := ⟨_, rfl, hw.1⟩

theorem wire_ceiling_refines (w : layout.NativeWire) (p : Native.NativeProfile) (q : layout.WireSetup)
    (m : Mode) (a : Agreement) (hs : SetupOf p q m a) (hw : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    ∃ c, layout.NativeWire.impl.ceiling w = ok c ∧ c = q.ceiling ∧
      (header m ≠ 0 → extent a (header m) ≤ c.max_octets.val) := by
  obtain ⟨r, hr, h⟩ := setup_refines p q m a hs
  rw [hw] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨hnone, _, _, hc⟩ := h
  exact ⟨_, rfl, hc, fun h0 => by rw [hc, ← hs.1]; exact extent_le_of_setupFor p a _ h0 hnone⟩

theorem wire_encoding_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ n, layout.NativeWire.impl.encoding_id w = ok n ∧ n.val = a.encoding := ⟨_, rfl, hw.2.2.1.symm⟩

theorem wire_access_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ p, layout.NativeWire.impl.access w = ok p ∧ absPath p = a.path := ⟨_, rfl, hw.2.2.2.1.symm⟩

/-! ## Common pre-admission screen (`NativeWire::screen`) -/

private theorem borrow_loan_none_of_error {m : Mode} {a : Agreement} {f : Frame} {w : Wait}
    {created ttl : Option Nat} {why : Refusal}
    (herr : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).outcome =
      .error why) :
    (Native.borrow m a f w created ttl).loan = none := by
  unfold Native.borrow
  dsimp only
  split
  · rename_i sh _ _ heq1 _
    rw [herr] at heq1; cases heq1
  · rfl

private theorem screened_outcome_missing (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal) (h : member p f.packet.sender = false) :
    (screened m a f p time late).outcome = .error .membership := by
  unfold screened; dsimp only
  have hq : Rpc.screen p f.packet.sender time
      (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .missing := by
    simp [Rpc.screen, h]
  split <;> rename_i heq <;> rw [hq] at heq <;> cases heq
  rfl

private theorem screened_outcome_expired (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal)
    (hm : member p f.packet.sender = true) (ht : time () = false) :
    (screened m a f p time late).outcome = .error (late ()) := by
  unfold screened; dsimp only
  have hq : Rpc.screen p f.packet.sender time
      (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .expired := by
    simp [Rpc.screen, hm, ht]
  split <;> rename_i heq <;> rw [hq] at heq <;> cases heq
  rfl

private theorem screened_outcome_unprotected (m : Mode) (a : Agreement) (f : Frame) (p : Plan)
    (time : Unit → Bool) (late : Unit → Refusal)
    (hm : member p f.packet.sender = true) (ht : time () = true)
    (hu : (f.packet.present && f.packet.encoding == a.encoding) = false) :
    (screened m a f p time late).outcome = .error .unprotected := by
  unfold screened; dsimp only
  have hq : Rpc.screen p f.packet.sender time
      (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .unprotected := by
    unfold Rpc.screen
    rw [hm, ht, hu]
    rfl
  split <;> rename_i heq <;> rw [hq] at heq <;> cases heq
  rfl

/-- Unconditionally (without spec relations), a protected `NativeWire::screen` with undeclared
sender membership (and matched call tie on `Response`) fails closed with `Membership`. -/
theorem wire_screen_protected_refuses_nonmember (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck)
    (hprot : headerOf w.route_profile ≠ 0)
    (hsender : g.sender = .Undeclared)
    (htie : w.route_profile = .Response → g.call_tie = .Matched) :
    layout.NativeWire.impl.screen w rf g = ok (.Err .Membership) := by
  unfold layout.NativeWire.impl.screen
  cases hp : w.route_profile with
  | Plain => simp [hp, headerOf] at hprot
  | Topic => simp [hsender]
  | Request => simp [hsender]
  | Response => simp [htie hp, hsender]

/-- Unconditionally (without spec relations), a protected `NativeWire::screen` never succeeds on
an absent payload or mismatched encoding identifier. -/
theorem wire_screen_protected_refuses_mismatch (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (sa : arrival.ScreenedArrival)
    (hprot : headerOf w.route_profile ≠ 0)
    (hbad : rf.presence = .Absent ∨ rf.encoding_id ≠ w.encoding_raw) :
    layout.NativeWire.impl.screen w rf g ≠ ok (.Ok sa) := by
  intro hok
  unfold layout.NativeWire.impl.screen at hok
  have hne : ∀ (h : rf.encoding_id ≠ w.encoding_raw), (rf.encoding_id != w.encoding_raw) = true :=
    fun h => by simpa using h
  cases hp : w.route_profile with
  | Plain => simp [hp, headerOf] at hprot
  | Topic =>
    rw [hp] at hok
    cases hs : g.sender <;> simp only [hs, bind_ok, ↓reduceIte, Bool.false_eq_true] at hok
    · cases he : profile.NativeProfile.impl.event_ok .Topic g.wait with
      | ret b =>
        simp only [he, bind_ok] at hok
        cases b with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          rcases hbad with hpres | henc
          · simp [hpres] at hok
          · cases hpr : rf.presence <;> simp [hpr, hne henc] at hok
      | _ => simp [he] at hok
    · simp at hok
  | Request =>
    rw [hp] at hok
    cases hs : g.sender <;> simp only [hs, bind_ok, ↓reduceIte, Bool.false_eq_true] at hok
    · cases he : profile.NativeProfile.impl.event_ok .Request g.wait with
      | ret b =>
        simp only [he, bind_ok] at hok
        cases b with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          rcases hbad with hpres | henc
          · simp [hpres] at hok
          · cases hpr : rf.presence <;> simp [hpr, hne henc] at hok
      | _ => simp [he] at hok
    · simp at hok
  | Response =>
    rw [hp] at hok
    cases ht : g.call_tie <;> simp only [ht, bind_ok, ↓reduceIte, Bool.false_eq_true] at hok
    · cases hs : g.sender <;> simp only [hs, bind_ok, ↓reduceIte, Bool.false_eq_true] at hok
      · obtain ⟨wr, hwr, _⟩ := wall_reading_refines g.wait
        simp only [hwr, bind_ok] at hok
        cases wr with
        | none => simp at hok
        | some now =>
          by_cases hdl : now > g.call_deadline
          · simp [hdl] at hok
          · simp only [hdl, ↓reduceIte] at hok
            have finish : ∀ (b2 : Bool),
                (if b2 = true then
                  (do
                    let (pp, b3) ← match rf.presence with
                      | .Present => ok (view.PayloadPresence.Present, true)
                      | .Absent => ok (view.PayloadPresence.Absent, false)
                    if b3 = true then
                      if (rf.encoding_id != w.encoding_raw) = true then
                        ok (core.result.Result.Err lease.BorrowError.Unprotected)
                      else ok (core.result.Result.Ok
                        ({ wire := w, frame := { rf with presence := pp } } : arrival.ScreenedArrival))
                    else ok (core.result.Result.Err lease.BorrowError.Unprotected))
                else ok (core.result.Result.Err lease.BorrowError.Operation)) ≠ ok (.Ok sa) := by
              intro b2 hfin
              cases b2 with
              | false => simp at hfin
              | true =>
                simp only [↓reduceIte] at hfin
                rcases hbad with hpres | henc
                · simp [hpres] at hfin
                · cases hpr : rf.presence <;> simp [hpr, hne henc] at hfin
            cases httl : g.response_ttl with
            | none =>
              simp only [httl] at hok
              cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
              | ret b2 => simp only [he, bind_ok] at hok; exact finish b2 hok
              | _ => simp [he] at hok
            | some ttl =>
              simp only [httl] at hok
              by_cases ht0 : ttl > 0#u64
              · simp only [ht0, ↓reduceIte] at hok
                cases hcr : g.response_created with
                | none => simp [hcr] at hok
                | some created =>
                  simp only [hcr, lift, bind_ok] at hok
                  cases hadd : U64.checked_add created ttl with
                  | none =>
                    simp only [hadd, bind_ok, Bool.false_eq_true, ↓reduceIte] at hok
                    cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                    | ret b2 => simp only [he, bind_ok] at hok; exact finish b2 hok
                    | _ => simp [he] at hok
                  | some exp =>
                    simp only [hadd, bind_ok] at hok
                    by_cases hage : exp < now
                    · simp [hage] at hok
                    · simp only [hage, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
                      cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                      | ret b2 => simp only [he, bind_ok] at hok; exact finish b2 hok
                      | _ => simp [he] at hok
              · simp only [ht0, ↓reduceIte] at hok
                cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                | ret b2 => simp only [he, bind_ok] at hok; exact finish b2 hok
                | _ => simp [he] at hok
      · simp at hok
    · simp at hok

/-- `NativeWire::screen` refines the exact common pre-admission gates of `Native.assessWithAge`
(`Rpc.correlate`, `E2E.member`, `Rpc.timeVerdict`, `eventOK`, and the single common protection
screen `Rpc.screen`) across all four profiles (`Plain`, `Topic`, `Request`, `Response`). -/
theorem wire_screen_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (g : arrival.ScreenCheck)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hf : FrameOf rf f) (hg : ScreenCheckOf g m f wait created ttl) :
    ∃ r, layout.NativeWire.impl.screen w rf g = ok r ∧
      match r with
      | .Ok sa => sa.wire = w ∧ sa.frame = rf ∧ ScreenedOf sa m a f wait created ttl
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (assessWithAge m a f (wallReading wait) (fun _ => eventOK m wait) created ttl).outcome =
              .error why ∧
            (Native.borrow m a f wait created ttl).loan = none := by
  have hw' := hw
  obtain ⟨hp, _, henc, _, _, _, _⟩ := hw'
  have hf' := hf
  obtain ⟨_, _, _, _, _, hpres, _, hencf⟩ := hf'
  obtain ⟨hwait, hgate⟩ := hg
  have hev := event_ok_refines w.route_profile g.wait m hp
  rw [hwait] at hev
  have hrf_pres : rf.presence = .Present → { rf with presence := .Present } = rf := by
    intro h; cases rf; simp_all
  unfold layout.NativeWire.impl.screen
  cases hpr : w.route_profile <;> simp only [hpr, ProfileOf] at hp
  · -- Plain
    subst hp
    rw [hpr] at hev
    simp only [hev, bind_ok]
    cases he : eventOK .plain wait with
    | false =>
      have herr : (assessWithAge .plain a f (wallReading wait) (fun _ => eventOK .plain wait)
          created ttl).outcome = .error .deadline := by
        simp [assessWithAge, assess, he, reject]
      exact ⟨.Err .Deadline, by simp, .deadline, rfl, by simpa [he] using herr,
        by simpa [he] using borrow_loan_none_of_error herr⟩
    | true =>
      exact ⟨.Ok { wire := w, frame := rf }, by simp, rfl, rfl, hw, hf, ⟨.inl rfl, he⟩⟩
  · -- Topic
    obtain ⟨t, rfl, hk⟩ := hp
    rw [hpr] at hev
    cases hsm : g.sender with
    | Undeclared =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = false := hgate.symm
      have herr : (assessWithAge (.ingress t) a f (wallReading wait)
          (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
        screened_outcome_missing _ _ _ _ _ _ hmem
      exact ⟨.Err .Membership, by simp, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
    | Declared =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = true := hgate.symm
      simp only [bind_ok, ↓reduceIte, hev]
      cases he : eventOK (.ingress t) wait with
      | false =>
        have herr : (assessWithAge (.ingress t) a f (wallReading wait)
            (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .deadline :=
          screened_outcome_expired _ _ _ _ _ _ hmem he
        exact ⟨.Err .Deadline, by simp, .deadline, rfl, by simpa [he] using herr,
          by simpa [he] using borrow_loan_none_of_error herr⟩
      | true =>
        simp only [↓reduceIte]
        cases hfp : rf.presence with
        | Absent =>
          rw [hfp] at hpres
          have herr : (assessWithAge (.ingress t) a f (wallReading wait)
              (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
            screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB])
          exact ⟨.Err .Unprotected, by simp, .unprotected, rfl, by simpa [he] using herr,
            by simpa [he] using borrow_loan_none_of_error herr⟩
        | Present =>
          rw [hfp] at hpres
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
          by_cases heq : rf.encoding_id = w.encoding_raw
          · have hfeq : f.packet.encoding = a.encoding := by rw [hencf, henc, heq]
            have hq : Rpc.screen t.plan f.packet.sender (fun _ => eventOK (.ingress t) wait)
                (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) =
                .checked () := by
              simp [Rpc.screen, hmem, he, hpres, presentB, hfeq]
            have hbn : (rf.encoding_id != w.encoding_raw) = false := by simp [heq]
            simp only [hbn, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.Ok { wire := w, frame := { rf with presence := .Present } }, rfl, rfl, hrf_pres hfp,
              by rw [hrf_pres hfp]; exact ⟨hw, hf,
                ⟨.inr ⟨t.plan, fun _ => eventOK (.ingress t) wait, hq⟩, hmem, he, hpres, hfeq⟩⟩⟩
          · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
              heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
            have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
            have herr : (assessWithAge (.ingress t) a f (wallReading wait)
                (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
              screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB, hfne])
            simp only [hbn, ↓reduceIte]
            exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
              by simpa [he] using borrow_loan_none_of_error herr⟩
  · -- Request
    obtain ⟨t, rfl, hk⟩ := hp
    rw [hpr] at hev
    cases hsm : g.sender with
    | Undeclared =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = false := hgate.symm
      have herr : (assessWithAge (.ingress t) a f (wallReading wait)
          (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
        screened_outcome_missing _ _ _ _ _ _ hmem
      exact ⟨.Err .Membership, by simp, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
    | Declared =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = true := hgate.symm
      simp only [bind_ok, ↓reduceIte, hev]
      cases he : eventOK (.ingress t) wait with
      | false =>
        have herr : (assessWithAge (.ingress t) a f (wallReading wait)
            (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .deadline :=
          screened_outcome_expired _ _ _ _ _ _ hmem he
        exact ⟨.Err .Deadline, by simp, .deadline, rfl, by simpa [he] using herr,
          by simpa [he] using borrow_loan_none_of_error herr⟩
      | true =>
        simp only [↓reduceIte]
        cases hfp : rf.presence with
        | Absent =>
          rw [hfp] at hpres
          have herr : (assessWithAge (.ingress t) a f (wallReading wait)
              (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
            screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB])
          exact ⟨.Err .Unprotected, by simp, .unprotected, rfl, by simpa [he] using herr,
            by simpa [he] using borrow_loan_none_of_error herr⟩
        | Present =>
          rw [hfp] at hpres
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
          by_cases heq : rf.encoding_id = w.encoding_raw
          · have hfeq : f.packet.encoding = a.encoding := by rw [hencf, henc, heq]
            have hq : Rpc.screen t.plan f.packet.sender (fun _ => eventOK (.ingress t) wait)
                (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) =
                .checked () := by
              simp [Rpc.screen, hmem, he, hpres, presentB, hfeq]
            have hbn : (rf.encoding_id != w.encoding_raw) = false := by simp [heq]
            simp only [hbn, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.Ok { wire := w, frame := { rf with presence := .Present } }, rfl, rfl, hrf_pres hfp,
              by rw [hrf_pres hfp]; exact ⟨hw, hf,
                ⟨.inr ⟨t.plan, fun _ => eventOK (.ingress t) wait, hq⟩, hmem, he, hpres, hfeq⟩⟩⟩
          · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
              heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
            have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
            have herr : (assessWithAge (.ingress t) a f (wallReading wait)
                (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
              screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB, hfne])
            simp only [hbn, ↓reduceIte]
            exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
              by simpa [he] using borrow_loan_none_of_error herr⟩
  · -- Response
    obtain ⟨c, tie, rfl⟩ := hp
    rw [hpr] at hev
    obtain ⟨htie, hmem_eq, hdl, hcr_eq, httl_eq⟩ := hgate
    cases hct : g.call_tie with
    | Unmatched =>
      rw [hct] at htie
      have hcor : Rpc.correlate c tie = none := by
        cases h : Rpc.correlate c tie with
        | none => rfl
        | some _ => rw [h] at htie; cases htie
      have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
          (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .tie := by
        simp [assessWithAge, timedReply, hcor, reject]
      exact ⟨.Err .Tie, by simp, .tie, rfl, herr, borrow_loan_none_of_error herr⟩
    | Matched =>
      rw [hct] at htie
      obtain ⟨tok, htok⟩ := Option.isSome_iff_exists.mp htie.symm
      simp only [bind_ok, ↓reduceIte]
      cases hsm : g.sender with
      | Undeclared =>
        rw [hsm] at hmem_eq
        have hmem : member c.plan f.packet.sender = false := hmem_eq.symm
        have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
            (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .membership := by
          simp only [assessWithAge, timedReply, htok]
          exact screened_outcome_missing _ _ _ _ _ _ hmem
        exact ⟨.Err .Membership, by simp, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
      | Declared =>
        rw [hsm] at hmem_eq
        have hmem : member c.plan f.packet.sender = true := hmem_eq.symm
        obtain ⟨wr, hwr, hwrv⟩ := wall_reading_refines g.wait
        rw [hwait] at hwrv
        simp only [bind_ok, ↓reduceIte, hwr]
        cases wr with
        | none =>
          have hwall : wallReading wait = none := hwrv.symm
          have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
              (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .clock := by
            have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                .clockFailed := by simp [Rpc.timeVerdict, hwall]
            simp only [assessWithAge, timedReply, htok]
            have h := screened_outcome_expired (.reply c tie) a f c.plan
              (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
              (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
              hmem (by simp [htv])
            simpa [htv, lateRefusal] using h
          exact ⟨.Err .Clock, rfl, .clock, rfl, herr, borrow_loan_none_of_error herr⟩
        | some now =>
          have hwall : wallReading wait = some now.val := hwrv.symm
          by_cases hgt : now > g.call_deadline
          · have hgt' : ¬ now.val ≤ c.deadline := by
              rw [← hdl]; scalar_tac
            have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                .callExpired := by
              simp [Rpc.timeVerdict, hwall, isWithinDeadline, hgt']
            have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .deadline := by
              simp only [assessWithAge, timedReply, htok]
              have h := screened_outcome_expired (.reply c tie) a f c.plan
                (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                hmem (by simp [htv])
              simpa [htv, lateRefusal] using h
            simp only [hgt, ↓reduceIte]
            exact ⟨.Err .Deadline, rfl, .deadline, rfl, herr, borrow_loan_none_of_error herr⟩
          · have hle : now.val ≤ c.deadline := by
              rw [← hdl]; scalar_tac
            simp only [hgt, ↓reduceIte]
            have tail :
                (ttl.any (fun t => 0 < t && created.all (fun cr => cr + t < now.val)) = false) →
                ∃ r,
                  (do
                    let b2 ← profile.NativeProfile.impl.event_ok .Response g.wait
                    if b2 = true then
                      let (pp, b3) ← match rf.presence with
                        | .Present => ok (view.PayloadPresence.Present, true)
                        | .Absent => ok (view.PayloadPresence.Absent, false)
                      if b3 = true then
                        if (rf.encoding_id != w.encoding_raw) = true then
                          ok (core.result.Result.Err lease.BorrowError.Unprotected)
                        else ok (core.result.Result.Ok
                          ({ wire := w, frame := { rf with presence := pp } } : arrival.ScreenedArrival))
                      else ok (core.result.Result.Err lease.BorrowError.Unprotected)
                    else ok (core.result.Result.Err lease.BorrowError.Operation)) = ok r ∧
                  match r with
                  | .Ok sa => sa.wire = w ∧ sa.frame = rf ∧ ScreenedOf sa (.reply c tie) a f wait created ttl
                  | .Err e =>
                      ∃ why, absBorrowError e = some why ∧
                        (assessWithAge (.reply c tie) a f (wallReading wait)
                          (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error why ∧
                        (Native.borrow (.reply c tie) a f wait created ttl).loan = none := by
              intro hnotAged
              simp only [hev, bind_ok]
              cases he : eventOK (.reply c tie) wait with
              | false =>
                have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                    .operationExpired := by
                  simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hnotAged, he]
                have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                    (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .operation := by
                  simp only [assessWithAge, timedReply, htok]
                  have h := screened_outcome_expired (.reply c tie) a f c.plan
                    (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                    (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                    hmem (by simp [htv])
                  simpa [htv, lateRefusal] using h
                exact ⟨.Err .Operation, by simp, .operation, rfl, by simpa [he] using herr,
                  by simpa [he] using borrow_loan_none_of_error herr⟩
              | true =>
                have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                    .onTime := by
                  simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hnotAged, he]
                simp only [↓reduceIte]
                cases hfp : rf.presence with
                | Absent =>
                  rw [hfp] at hpres
                  have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                      (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .unprotected := by
                    simp only [assessWithAge, timedReply, htok]
                    exact screened_outcome_unprotected _ _ _ _ _ _ hmem (by simp [htv]) (by simp [hpres, presentB])
                  exact ⟨.Err .Unprotected, by simp, .unprotected, rfl, by simpa [he] using herr,
                    by simpa [he] using borrow_loan_none_of_error herr⟩
                | Present =>
                  rw [hfp] at hpres
                  simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                  by_cases heq : rf.encoding_id = w.encoding_raw
                  · have hfeq : f.packet.encoding = a.encoding := by rw [hencf, henc, heq]
                    have hq : Rpc.screen c.plan f.packet.sender
                        (fun _ => (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩) == .onTime)
                        (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) =
                        .checked () := by
                      simp [Rpc.screen, hmem, htv, hpres, presentB, hfeq]
                    have hbn : (rf.encoding_id != w.encoding_raw) = false := by simp [heq]
                    simp only [hbn, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨.Ok { wire := w, frame := { rf with presence := .Present } }, rfl, rfl, hrf_pres hfp,
                      by rw [hrf_pres hfp]; exact ⟨hw, hf,
                        ⟨.inr ⟨c.plan, _, hq⟩, htie.symm, hmem, htv, hpres, hfeq⟩⟩⟩
                  · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
                      heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
                    have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
                    have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                        (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .unprotected := by
                      simp only [assessWithAge, timedReply, htok]
                      exact screened_outcome_unprotected _ _ _ _ _ _ hmem (by simp [htv]) (by simp [hpres, presentB, hfne])
                    simp only [hbn, ↓reduceIte]
                    exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
                      by simpa [he] using borrow_loan_none_of_error herr⟩
            cases httl : g.response_ttl with
            | none =>
              rw [httl] at httl_eq
              have htn : ttl = none := httl_eq.symm
              exact tail (by simp [htn])
            | some rttl =>
              rw [httl] at httl_eq
              have hts : ttl = some rttl.val := httl_eq.symm
              by_cases ht0 : rttl > 0#u64
              · have ht0' : 0 < rttl.val := by simpa using ht0
                simp only [ht0, ↓reduceIte]
                cases hcr : g.response_created with
                | none =>
                  rw [hcr] at hcr_eq
                  have hcn : created = none := hcr_eq.symm
                  have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                      .responseAged := by
                    simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hts, hcn, ht0']
                  have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                      (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .responseAge := by
                    simp only [assessWithAge, timedReply, htok]
                    have h := screened_outcome_expired (.reply c tie) a f c.plan
                      (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                      (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                      hmem (by simp [htv])
                    simpa [htv, lateRefusal] using h
                  exact ⟨.Err .ResponseAge, by simp, .responseAge, rfl, herr, borrow_loan_none_of_error herr⟩
                | some rcr =>
                  rw [hcr] at hcr_eq
                  have hcs : created = some rcr.val := hcr_eq.symm
                  simp only [lift, bind_ok]
                  rcases checked_add_cases rcr rttl with ⟨hadd, hgt_max⟩ | ⟨exp, hadd, hexp⟩
                  · simp only [hadd, bind_ok, Bool.false_eq_true, ↓reduceIte]
                    have hnow_le : now.val ≤ U64.max := by
                      have hb : now.val < 18446744073709551616 := by have := now.hBounds; simpa using this
                      rw [u64_max_eq]; omega
                    have hnage' : ¬ rcr.val + rttl.val < now.val := by omega
                    exact tail (by simp [hts, hcs, hnage'])
                  · simp only [hadd, bind_ok]
                    by_cases hage : exp < now
                    · have hage' : rcr.val + rttl.val < now.val := by
                        rw [← hexp]; exact hage
                      have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                          .responseAged := by
                        simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hts, hcs, ht0', hage']
                      have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                          (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .responseAge := by
                        simp only [assessWithAge, timedReply, htok]
                        have h := screened_outcome_expired (.reply c tie) a f c.plan
                          (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                          (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                          hmem (by simp [htv])
                        simpa [htv, lateRefusal] using h
                      simp only [hage, decide_true, ↓reduceIte]
                      exact ⟨.Err .ResponseAge, rfl, .responseAge, rfl, herr, borrow_loan_none_of_error herr⟩
                    · have hnage' : ¬ rcr.val + rttl.val < now.val := by
                        rw [← hexp]; exact hage
                      simp only [hage, decide_false, Bool.false_eq_true, ↓reduceIte]
                      exact tail (by simp [hts, hcs, hnage'])
              · have ht0' : ¬ 0 < rttl.val := by simpa using ht0
                simp only [ht0, ↓reduceIte]
                exact tail (by simp [hts, ht0'])

/-! ## Writer agreement and the identity rule -/

theorem matches_writer_refines (w : layout.NativeWire) (ev : view.WriterEvidence) (m : Mode) (a : Agreement)
    (wr : Writer) (hw : WireOf w m a) (hwr : WriterOf w.writer.fingerprint a (some ev) (some wr)) :
    layout.NativeWire.impl.matches_writer w ev = ok (matchesWriter a wr) := by
  obtain ⟨_, _, _, _, _, hgen, hsel⟩ := hw
  obtain ⟨hfp, hg, hhash⟩ := hwr
  unfold layout.NativeWire.impl.matches_writer matchesWriter
  obtain ⟨fp, gen, sel⟩ := ev
  simp only at hfp hg hhash
  have hid : decide (wr.identity = a.expected) = decide (fp = w.writer.fingerprint) :=
    decide_eq_decide.mpr hfp.symm
  simp only [hgen, hsel, hhash, hg, Bool.decide_and, hid]
  cases hs : w.writer.selector <;> cases sel
  · simp [u64_eq_iff]
  · simp [u64_eq_iff]
  · simp [u64_eq_iff]
  · rename_i s1 s2
    by_cases c1 : fp.val = w.writer.fingerprint.val <;> by_cases c2 : gen.val = w.writer.generation.val <;>
      by_cases c3 : s2.val = s1.val <;> simp [c1, c2, c3, u64_eq_iff]

/-- `NativeWire::value_identity` refines `Native.valueIdentity` when `judgedAddress + offset ≤ U64.max`,
and fails closed with `Storage` when `judgedAddress + offset` overflows `U64.max` (matching
`Profile.Wires.Native.judge` checked inner address). -/
theorem value_identity_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) :
    ∃ r, layout.NativeWire.impl.value_identity w rf = ok r ∧
      (judgedAddress a f + offset a (header m) ≤ U64.max →
        ExRel (fun (u v : Unit) => u = v) r (valueIdentity m a f)) ∧
      (U64.max < judgedAddress a f + offset a (header m) →
        r = .Err .Writer ∨ r = .Err .Storage) := by
  have hw' := hw
  obtain ⟨hp, hl, _, hpath, _⟩ := hw'
  have hh := header_of_profile hp
  obtain ⟨off, hoff, hoffv⟩ := value_offset_spec w.agreed_layout (hdrU w.route_profile)
  obtain ⟨addr, haddr, haddrv⟩ := judged_address_refines w.access_path rf a f hpath hf
  have hoff_spec : off.val = offset a (header m) := by
    rw [hoffv, ← offset_of_layout hl, hdrU_val, ← hh]
  unfold layout.NativeWire.impl.value_identity valueIdentity
  cases hrw : rf.writer <;> cases hfw : f.writer <;> rw [hrw, hfw] at hwr <;>
    simp only [WriterOf, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, false_and, and_false] at hwr
  · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩
  · rename_i ev wr
    have hm := matches_writer_refines w ev m a wr hw (by simpa [WriterOf] using hwr)
    simp only [hm, bind_ok, Option.any_some, uncurry_apply_pair]
    cases hmw : matchesWriter a wr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩
    · have haddr' : view.AccessPath.impl.judged_address w.access_path { rf with writer := some ev } = ok addr := by
        rw [← haddr]; cases w.access_path <;> rfl
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, haddr', header_len_eq, hoff, lift,
        bind_ok]
      rcases checked_add_cases addr off with ⟨hadd, hgt⟩ | ⟨inner, hadd, hinner⟩
      · simp only [hadd]
        refine ⟨.Err .Storage, rfl, fun hle => ?_, fun _ => Or.inr rfl⟩
        rw [← haddrv, ← hoff_spec] at hle; omega
      · simp only [hadd, layout.NativeLayout.impl.alignment, divisible_eq, from_u64_u32_val, bind_ok]
        have hin : inner.val = judgedAddress a f + offset a (header m) := by
          rw [hinner, haddrv, hoff_spec]
        rw [hin, ← hl.2]
        by_cases hd : (judgedAddress a f + offset a (header m)) % a.expected.alignment = 0
        · simp only [hd, decide_true, ↓reduceIte]
          refine ⟨.Ok (), rfl, fun _ => by simp, fun hgt => ?_⟩
          have hb : inner.val < 18446744073709551616 := by have := inner.hBounds; simpa using this
          rw [u64_max_eq] at hgt; omega
        · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.Err .Storage, rfl, fun _ => by simp [hd, absRefusal], fun _ => Or.inr rfl⟩

/-! ## Ordered admission -/

private theorem admittedExtent_cases {m : Mode} {a : Agreement} {n : Nat} {x : Native.AdmittedExtent}
    (h : admittedExtent m a n = some x) :
    (x = .value → n = extent a (header m)) ∧
    (x = .header → n = 48) ∧
    (x = .tie → n = extent a (header m) ∧ n = 48) := by
  unfold admittedExtent at h
  cases m with
  | plain =>
    dsimp only at h
    by_cases h1 : n = extent a (header .plain) <;> simp [h1] at h
    subst h; simp [h1]
  | ingress t =>
    dsimp only at h
    by_cases h1 : n = extent a (header (.ingress t)) <;> simp [h1] at h
    subst h; simp [h1]
  | reply c tie =>
    dsimp only at h
    by_cases h1 : n = extent a (header (.reply c tie)) <;>
      by_cases h2 : extent a (header (.reply c tie)) = 48 <;>
      by_cases h3 : n = 48 <;> simp [h1, h2, h3] at h
    all_goals subst h; simp [h1, h2, h3]

private theorem inner_addr_le_of_admitted {m : Mode} {a : Agreement} {f : Frame}
    (hrng : RangeSafe a f)
    (hst : storageOK a f = true) (hpm : permitted a.path a f = true)
    (hlen : f.packet.bytes.length = extent a (header m)) :
    judgedAddress a f + offset a (header m) ≤ U64.max := by
  have hoff_le : offset a (header m) ≤ extent a (header m) := by
    unfold extent; omega
  unfold RangeSafe judgedAddress at *
  cases hp : a.path with
  | direct t =>
    dsimp only
    unfold storageOK at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    have := hst.2.2.1
    omega
  | copy dest cap res safe =>
    simp only [hp] at hpm hrng ⊢
    unfold permitted at hpm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
    have hdest_cap := hrng.2
    have hlen_cap := hpm.2.2.2.2.1
    omega

theorem precopy_inner_admission (w : layout.NativeWire) (rf : view.ArrivalFrame) (scr : Bool)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.precopy_inner w rf scr = ok r ∧
      ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = scr)
        r (admission m a f) := by
  have hw' := hw
  obtain ⟨hp, hl, henc, hpath, hsvc, _, _⟩ := hw'
  have hh := header_of_profile hp
  have hst : view.ArrivalFrame.impl.storage_ok rf = ok (storageOK a f) := by
    rw [storage_ok_refines rf a f hf, decide_eq_true hrng.1, Bool.and_true]
  have hpm : view.AccessPath.impl.permits w.access_path w.agreed_layout rf w.service =
      ok (permitted a.path a f) := by
    rw [access_permits_refines w.access_path w.agreed_layout rf w.service a f hl hsvc hf, ← hpath]
    match hpth : w.access_path with
    | .Direct _ => simp
    | .PrivateCopy c =>
      have hcr : c.destination.val + c.capacity.val ≤ U64.max := by
        have := hrng.2; rw [hpath, hpth] at this; exact this
      dsimp only
      rw [decide_eq_true ⟨hcr, hrng.1⟩, Bool.and_true]
  have had := admitted_extent_refines w.route_profile w.agreed_layout rf.payload_len m a hp hl
  obtain ⟨vi, hvi, hviR, _⟩ := value_identity_refines w rf m a f hw hf hwr
  obtain ⟨hb, hc, hi, hg, hlen, hpres, hex, hencf⟩ := hf
  unfold layout.NativeWire.impl.precopy_inner admission
  simp only [header_len_eq, bind_ok, hh]
  by_cases h0 : headerOf w.route_profile = 0
  · have h0' : hdrU w.route_profile = 0#u32 := UScalar.eq_of_val_eq (by rw [hdrU_val, h0]; rfl)
    simp only [h0', h0, ↓reduceIte]
    cases hpr : rf.presence
    · simp only [Bool.false_eq_true, ↓reduceIte, hpres, hpr, presentB, Bool.not_true, bind_ok,
        uncurry_apply_pair]
      have hrf : { rf with presence := view.PayloadPresence.Present } = rf := by
        cases rf; simp_all
      rw [hrf]
      by_cases he : rf.encoding_id = w.encoding_raw
      · have he' : (f.packet.encoding != a.encoding) = false := by simp [hencf, henc, he]
        simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he', hst, hpm]
        cases hS : storageOK a f
        · simp [absRefusal]
        · cases hP : permitted a.path a f
          · simp [absRefusal]
          · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, had, hlen]
            cases hx : admittedExtent m a rf.payload_len.val
            · simp [absRefusal]
            · rename_i x
              cases x with
              | value =>
                have hle := inner_addr_le_of_admitted hrng hS hP
                  ((admittedExtent_cases (by rw [hlen]; exact hx)).1 rfl)
                have hvi' := hviR hle
                simp only [Option.map_some, concAdmitted, hvi, bind_ok, ↓reduceIte]
                cases vi <;> cases hV : valueIdentity m a f <;> simp_all [ExRel, absAdmitted]
              | header => simp [Option.map_some, concAdmitted, absAdmitted]
              | tie => simp [Option.map_some, concAdmitted, absAdmitted]
      · have he' : (f.packet.encoding != a.encoding) = true := by
          simp [hencf, henc]; intro e'; exact he (UScalar.eq_of_val_eq e')
        have he'' : (rf.encoding_id != w.encoding_raw) = true := by simpa using he
        simp [he'', he', absRefusal]
    · simp [hpres, hpr, presentB, absRefusal]
  · have h0' : ¬ hdrU w.route_profile = 0#u32 := fun e' => h0 (by rw [← hdrU_val, e']; rfl)
    simp only [h0', h0, ↓reduceIte, hst, hpm]
    cases hS : storageOK a f
    · simp [absRefusal]
    · cases hP : permitted a.path a f
      · simp [absRefusal]
      · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, had, hlen]
        cases hx : admittedExtent m a rf.payload_len.val
        · simp [absRefusal]
        · rename_i x
          cases x with
          | value =>
            have hle := inner_addr_le_of_admitted hrng hS hP
              ((admittedExtent_cases (by rw [hlen]; exact hx)).1 rfl)
            have hvi' := hviR hle
            simp only [Option.map_some, concAdmitted, hvi, bind_ok, ↓reduceIte]
            cases vi <;> cases hV : valueIdentity m a f <;> simp_all [ExRel, absAdmitted]
          | header => simp [Option.map_some, concAdmitted, absAdmitted]
          | tie => simp [Option.map_some, concAdmitted, absAdmitted]

theorem precopy_admission (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.precopy w rf = ok r ∧
      ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = false)
        r (admission m a f) :=
  precopy_inner_admission w rf false m a f hw hf hwr hrng

theorem screened_precopy_admission (sa : arrival.ScreenedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.precopy sa = ok r ∧
      ExRel (fun x y => x.wire = sa.wire ∧ x.frame = sa.frame ∧ absAdmitted x.extent = y ∧
        x.screened = true) r (admission m a f) :=
  precopy_inner_admission sa.wire sa.frame true m a f hw hf hwr hrng

/-- What a completed image records about the arrival it was admitted for. -/
def ImageRel (image : Slice U8) (m : Mode) (a : Agreement) (f : Frame) (x : arrival.AdmittedArrival)
    (br : Branch) : Prop :=
  absBranch x.branch = br ∧ x.image = image ∧ ArrivalOf x m a f

/-- On error the exact original descriptor is returned. The success case contains no
descriptor, so a Rust caller must start another screening transaction to retry after success. -/
def withRetry (pa : arrival.PendingArrival) :
    core.result.Result arrival.AdmittedArrival layout.NativeWireError →
    core.result.Result arrival.AdmittedArrival (arrival.PendingArrival × layout.NativeWireError)
  | .Ok x => .Ok x
  | .Err e => .Err (pa, e)

theorem postcopy_refines (pa : arrival.PendingArrival) (image : Slice U8) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf pa.wire m a) (hf : FrameOf pa.frame f)
    (hwr : WriterOf pa.wire.writer.fingerprint a pa.frame.writer f.writer)
    (hinner : judgedAddress a f + offset a (header m) ≤ U64.max) :
    ∃ r, arrival.PendingArrival.impl.postcopy pa image = ok (withRetry pa r) ∧
      ((oct image).length ≠ f.packet.bytes.length → r = .Err .Length) ∧
      ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → (oct image).length < 48 → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length →
        ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct image).length) →
        ExRel (fun x br => ImageRel image m a f x br ∧ x.screened = pa.screened) r
          (Native.postcopy m a f (absAdmitted pa.extent) (oct image))) := by
  obtain ⟨vi, hvi, hviR, _⟩ := value_identity_refines pa.wire pa.frame m a f hw hf hwr
  have hvi' := hviR hinner
  obtain ⟨k, hk, hkv⟩ := key_for_frame_refines pa.frame pa.wire.access_path f hf
  obtain ⟨hp, hl, _, hpath, _⟩ := hw
  have hlen : (UScalar.cast UScalarTy.U64 (Slice.len image)).val = (oct image).length := by
    rw [cast_u64_len, oct_length]
  have hpl := hf.2.2.2.2.1
  by_cases hL : (oct image).length = f.packet.bytes.length
  · have hg : (UScalar.cast UScalarTy.U64 (Slice.len image) != pa.frame.payload_len) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [hlen, hL, hpl]
    have hrel : ∀ br : profile.AccessBranch,
        ImageRel image m a f ⟨image, br, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩
          (absBranch br) ∧ pa.screened = pa.screened := fun br =>
      ⟨⟨rfl, rfl, by rw [hkv, hpath], hl, hp, hL⟩, rfl⟩
    unfold arrival.PendingArrival.impl.postcopy Native.postcopy
    simp only [usize_to_u64_eq, bind_ok, hg, Bool.false_eq_true, ↓reduceIte, branch_eq,
      layout.NativeWire.impl.access, hk, layout.NativeWire.impl.layout, layout.NativeWire.impl.profile]
    cases hext : pa.extent
    · exact ⟨.Ok ⟨image, .Value, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
        by simp [withRetry], fun h => absurd hL h, by simp, fun _ _ => hrel .Value⟩
    · by_cases hshort : image.length < 48
      · simp only [hshort, ↓reduceIte]
        exact ⟨.Err .Length, rfl, fun h => absurd hL h, fun _ _ => rfl,
          fun _ h48 => absurd (h48 (Or.inl trivial)) (by rw [oct_length]; omega)⟩
      · simp only [hshort, ↓reduceIte]
        exact ⟨.Ok ⟨image, .HeaderOnly, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
          by simp [withRetry], fun h => absurd hL h,
          fun _ hlt => absurd hlt (by rw [oct_length]; omega),
          fun _ _ => by simpa [absAdmitted, absBranch, Native.AdmittedExtent.branch] using hrel .HeaderOnly⟩
    · by_cases hshort : image.length < 48
      · simp only [hshort, ↓reduceIte]
        exact ⟨.Err .Length, rfl, fun h => absurd hL h, fun _ _ => rfl,
          fun _ h48 => absurd (h48 (Or.inr trivial)) (by rw [oct_length]; omega)⟩
      · simp only [hshort, ↓reduceIte, absAdmitted]
        cases hB : Native.AdmittedExtent.branch .tie (oct image)
        · simp only [concBranch, hvi, bind_ok, and_self, ↓reduceIte]
          cases vi <;> cases hV : valueIdentity m a f <;> simp only [hV, ExRel] at hvi'
          · exact ⟨.Ok ⟨image, .Value, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
              by simp [withRetry], fun h => absurd hL h,
              fun _ hlt => absurd hlt (by rw [oct_length]; omega),
              fun _ _ => hrel .Value⟩
          · exact ⟨.Err _, rfl, fun h => absurd hL h,
              fun _ hlt => absurd hlt (by rw [oct_length]; omega),
              fun _ _ => hvi'⟩
        · exact ⟨.Ok ⟨image, .HeaderOnly, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
            by simp [concBranch, withRetry], fun h => absurd hL h,
            fun _ hlt => absurd hlt (by rw [oct_length]; omega),
            fun _ _ => by simpa [absBranch] using hrel .HeaderOnly⟩
  · have hg : (UScalar.cast UScalarTy.U64 (Slice.len image) != pa.frame.payload_len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply hL; rw [← hlen, e, hpl]
    refine ⟨.Err .Length, ?_, fun _ => rfl, fun _ _ => rfl, fun h _ => absurd h hL⟩
    unfold arrival.PendingArrival.impl.postcopy
    simp only [usize_to_u64_eq, bind_ok, hg, ↓reduceIte, withRetry]

private theorem admission_ok_facts {m : Mode} {a : Agreement} {f : Frame} {x : Native.AdmittedExtent}
    (had : admission m a f = .ok x) :
    storageOK a f = true ∧ permitted a.path a f = true ∧
      admittedExtent m a f.packet.bytes.length = some x := by
  unfold admission at had
  by_cases h0 : header m = 0 <;> simp only [h0, ↓reduceIte] at had
  · by_cases hp : f.packet.present = true <;> by_cases he : f.packet.encoding = a.encoding <;>
    by_cases hs : storageOK a f = true <;> by_cases hpm : permitted a.path a f = true <;>
      simp [hp, he, hs, hpm, throw, Pure.pure, Except.pure, Bind.bind, Except.bind] at had
    cases hA : admittedExtent m a f.packet.bytes.length with
    | none => simp [hA] at had
    | some y =>
      simp only [hA] at had
      cases y with
      | value =>
        simp only [↓reduceIte] at had
        cases hV : valueIdentity m a f with
        | error e => simp [hV] at had
        | ok u => simp [hV] at had; subst had; exact ⟨hs, hpm, rfl⟩
      | header => cases had; exact ⟨hs, hpm, rfl⟩
      | tie => cases had; exact ⟨hs, hpm, rfl⟩
  · by_cases hs : storageOK a f = true <;> by_cases hpm : permitted a.path a f = true <;>
      simp [hs, hpm, throw, Pure.pure, Except.pure, Bind.bind, Except.bind] at had
    cases hA : admittedExtent m a f.packet.bytes.length with
    | none => simp [hA] at had
    | some y =>
      simp only [hA] at had
      cases y with
      | value =>
        simp only [↓reduceIte] at had
        cases hV : valueIdentity m a f with
        | error e => simp [hV] at had
        | ok u => simp [hV] at had; subst had; exact ⟨hs, hpm, rfl⟩
      | header => cases had; exact ⟨hs, hpm, rfl⟩
      | tie => cases had; exact ⟨hs, hpm, rfl⟩

private theorem admitted_tie_or_header_len48 {m : Mode} {a : Agreement} {f : Frame}
    {x : Native.AdmittedExtent}
    (had : admission m a f = .ok x) (hx : x = .header ∨ x = .tie) :
    f.packet.bytes.length = 48 := by
  obtain ⟨_, _, hA⟩ := admission_ok_facts had
  have hc := admittedExtent_cases hA
  rcases hx with rfl | rfl
  · exact hc.2.1 rfl
  · exact (hc.2.2 rfl).2

private theorem admission_ok_inner_le {m : Mode} {a : Agreement} {f : Frame}
    {x : Native.AdmittedExtent} (hrng : RangeSafe a f) (had : admission m a f = .ok x)
    (hx : x = .tie) :
    judgedAddress a f + offset a (header m) ≤ U64.max := by
  subst hx
  obtain ⟨hst, hpm, hA⟩ := admission_ok_facts had
  exact inner_addr_le_of_admitted hrng hst hpm ((admittedExtent_cases hA).2.2 rfl).1

private theorem postcopy_from_precopy {pa : arrival.PendingArrival} {payload : Slice U8}
    {m : Mode} {a : Agreement} {f : Frame} {x : Native.AdmittedExtent}
    (hw : WireOf pa.wire m a) (hf : FrameOf pa.frame f)
    (hwr : WriterOf pa.wire.writer.fingerprint a pa.frame.writer f.writer)
    (hrng : RangeSafe a f) (had : admission m a f = .ok x) (hext : absAdmitted pa.extent = x) :
    ∃ q, arrival.PendingArrival.impl.postcopy pa payload = ok (withRetry pa q) ∧
      ((oct payload).length ≠ f.packet.bytes.length → q = .Err .Length) ∧
      (f.packet.bytes = oct payload →
        ExRel (fun y br => ImageRel payload m a f y br ∧ y.screened = pa.screened) q
          (Native.postcopy m a f x f.packet.bytes)) := by
  by_cases htie : x = .tie
  · have hinner := admission_ok_inner_le hrng had htie
    obtain ⟨q, hq, hbad, _, hgood⟩ := postcopy_refines pa payload m a f hw hf hwr hinner
    refine ⟨q, hq, hbad, fun hb => ?_⟩
    have h48 : (pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct payload).length := by
      intro _
      have := admitted_tie_or_header_len48 had (Or.inr htie)
      rw [← hb]; omega
    simpa only [hext, hb] using hgood (by rw [hb]) h48
  · obtain ⟨k, hk, hkv⟩ := key_for_frame_refines pa.frame pa.wire.access_path f hf
    obtain ⟨hp, hl, _, hpath, _⟩ := hw
    have hlen : (UScalar.cast UScalarTy.U64 (Slice.len payload)).val = (oct payload).length := by
      rw [cast_u64_len, oct_length]
    have hpl := hf.2.2.2.2.1
    by_cases hL : (oct payload).length = f.packet.bytes.length
    · have hg : (UScalar.cast UScalarTy.U64 (Slice.len payload) != pa.frame.payload_len) = false := by
        simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [hlen, hL, hpl]
      have hrel : ∀ br : profile.AccessBranch,
          ImageRel payload m a f ⟨payload, br, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩
            (absBranch br) ∧ pa.screened = pa.screened := fun br =>
        ⟨⟨rfl, rfl, by rw [hkv, hpath], hl, hp, hL⟩, rfl⟩
      unfold arrival.PendingArrival.impl.postcopy Native.postcopy
      simp only [usize_to_u64_eq, bind_ok, hg, Bool.false_eq_true, ↓reduceIte, branch_eq,
        layout.NativeWire.impl.access, hk, layout.NativeWire.impl.layout, layout.NativeWire.impl.profile]
      cases hpe : pa.extent
      · rw [hpe] at hext; subst hext
        exact ⟨.Ok ⟨payload, .Value, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
          by simp [withRetry], fun h => absurd hL h, fun _ => hrel .Value⟩
      · rw [hpe] at hext; subst hext
        have h48 := admitted_tie_or_header_len48 had (Or.inl rfl)
        have hnshort : ¬ payload.length < 48 := by rw [← oct_length, hL]; omega
        simp only [hnshort, ↓reduceIte]
        exact ⟨.Ok ⟨payload, .HeaderOnly, k, pa.wire.agreed_layout, pa.wire.route_profile, pa.screened⟩,
          by simp [withRetry], fun h => absurd hL h,
          fun _ => by simpa [absAdmitted, absBranch, Native.AdmittedExtent.branch] using hrel .HeaderOnly⟩
      · rw [hpe] at hext; exact absurd hext.symm htie
    · have hg : (UScalar.cast UScalarTy.U64 (Slice.len payload) != pa.frame.payload_len) = true := by
        simp only [bne_iff_ne, ne_eq]; intro e; apply hL; rw [← hlen, e, hpl]
      refine ⟨.Err .Length, ?_, fun _ => rfl, fun hb => absurd (congrArg List.length hb.symm) hL⟩
      unfold arrival.PendingArrival.impl.postcopy
      simp only [usize_to_u64_eq, bind_ok, hg, ↓reduceIte, withRetry]

/-- `precopy` then `postcopy`: the live `Native.preflight` when the payload is the frame's own
image and `RangeSafe a f` holds, and a refusal whenever its length is not exactly the declared one. -/
theorem preflight_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.preflight w rf payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = false) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) := by
  obtain ⟨p, hp, hpR⟩ := precopy_admission w rf m a f hw hf hwr hrng
  unfold layout.NativeWire.impl.preflight
  simp only [hp, bind_ok]
  cases p with
  | Ok x =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    obtain ⟨h1, h2, hext, hsc⟩ := hpR
    rw [← h1] at hw
    rw [← h2] at hf
    rw [← h1, ← h2] at hwr
    obtain ⟨q, hq, hbad, hgood⟩ := postcopy_from_precopy hw hf hwr hrng hP hext
    refine ⟨q, ?_, fun h => ⟨_, hbad h⟩, fun hb => ?_⟩
    · cases q <;> simp only [hq, withRetry, bind_ok]; rfl
    rw [hsc] at hgood
    simpa [Bind.bind, Except.bind] using hgood hb
  | Err e =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, fun _ => hpR⟩

/-- Screened `precopy` then `postcopy`: carries `screened = true`. -/
theorem screened_preflight_refines (sa : arrival.ScreenedArrival) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.preflight sa payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = true) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) := by
  obtain ⟨p, hp, hpR⟩ := screened_precopy_admission sa m a f hw hf hwr hrng
  unfold arrival.ScreenedArrival.impl.preflight
  simp only [hp, bind_ok]
  cases p with
  | Ok x =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    obtain ⟨h1, h2, hext, hsc⟩ := hpR
    rw [← h1] at hw
    rw [← h2] at hf
    rw [← h1, ← h2] at hwr
    obtain ⟨q, hq, hbad, hgood⟩ := postcopy_from_precopy hw hf hwr hrng hP hext
    refine ⟨q, ?_, fun h => ⟨_, hbad h⟩, fun hb => ?_⟩
    · cases q <;> simp only [hq, withRetry, bind_ok]; rfl
    rw [hsc] at hgood
    simpa [Bind.bind, Except.bind] using hgood hb
  | Err e =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, fun _ => hpR⟩

theorem preflight_eq_admission (m : Mode) (a : Agreement) (f : Frame) (h : setup a (header m) = none) :
    Native.preflight m a f =
      (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes) := by
  unfold Native.preflight
  rw [precopy_eq_admission m a f h]

/-! ## End-to-end borrowing pipeline refinement (`Native.borrow`) -/

private theorem assessWithAge_preflight_error {m : Mode} {a : Agreement} {f : Frame} {w : Wait}
    {created ttl : Option Nat} {why : Refusal}
    (hscr : ScreenedSpec m a f w created ttl)
    (herr : Native.preflight m a f = .error why) :
    (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).outcome = .error why ∧
      (Native.borrow m a f w created ttl).loan = none := by
  have hinspect : ∀ ok : Native.Screened m a f, (inspectArrival m a f ok).outcome = .error why := by
    intro ok
    unfold Native.preflight at herr
    unfold inspectArrival
    cases hpre : Native.precopy m a f with
    | error e =>
      simp only [hpre, Bind.bind, Except.bind, Except.error.injEq] at herr
      subst herr
      cases m <;> cases e <;> rfl
    | ok x =>
      simp only [hpre, Bind.bind, Except.bind] at herr
      simp only [herr, reject]
  have hout : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).outcome = .error why := by
    cases m with
    | plain =>
      have hev : eventOK .plain w = true := hscr.2
      simp only [assessWithAge, assess, hev, ↓reduceIte]
      exact hinspect (.inl rfl)
    | ingress t =>
      obtain ⟨hmem, hev, hpres, henc⟩ := hscr.2
      have hq : Rpc.screen t.plan f.packet.sender (fun _ => eventOK (.ingress t) w)
          (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .checked () := by
        simp [Rpc.screen, hmem, hev, hpres, henc]
      simp only [assessWithAge, assess, screened]
      split
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; exact hinspect (.inr ⟨t.plan, fun _ => eventOK (.ingress t) w, heq⟩)
    | reply c tie =>
      obtain ⟨hcor, hmem, htv, hpres, henc⟩ := hscr.2
      obtain ⟨tok, htok⟩ := Option.isSome_iff_exists.mp hcor
      have hq : Rpc.screen c.plan f.packet.sender
          (fun _ => (Rpc.timeVerdict c.deadline ⟨wallReading w, created, ttl, eventOK (.reply c tie) w⟩) == .onTime)
          (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .checked () := by
        simp [Rpc.screen, hmem, htv, hpres, henc]
      simp only [assessWithAge, timedReply, htok, screened]
      split
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; rw [hq] at heq; cases heq
      · rename_i heq; exact hinspect (.inr ⟨c.plan, _, heq⟩)
  exact ⟨hout, borrow_loan_none_of_error hout⟩

/-- Common screening and native admission agree across all profiles against live `Native.borrow`.
Plain issuance refines the live loan; protected issuance refuses at the Profile 1 boundary. -/
theorem borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf g m f wait created ttl) :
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
                match m with
                | .plain =>
                  ∃ n v l, lease.NativeLease.impl.issue_plain adm = ok (.Ok n) ∧
                    (Native.borrow .plain a f wait created ttl).loan = some (v, l) ∧
                    n.holder = .Held ∧ LeaseOf n l ∧ l.bytes = oct payload ∧ l.path = a.path
                | .ingress _ | .reply _ _ =>
                  lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) := by
  obtain ⟨r_scr, hr_scr, hscr⟩ := wire_screen_refines w rf g m a f wait created ttl hw hf hg
  refine ⟨r_scr, hr_scr, ?_⟩
  cases r_scr with
  | Err e =>
    obtain ⟨why, habs, hout, hnone⟩ := hscr
    exact ⟨why, habs, hout, hnone⟩
  | Ok sa =>
    obtain ⟨hw_eq, hf_eq, hw_sa, hf_sa, hscr_spec⟩ := hscr
    have hwr_sa : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer := by
      rw [hw_eq, hf_eq]; exact hwr
    obtain ⟨r_pre, hr_pre, _, hpre_rel⟩ := screened_preflight_refines sa payload m a f hw_sa hf_sa hwr_sa hrng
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
        obtain ⟨⟨hbr, himage, harr⟩, hsc_true⟩ := hpre_eq
        rw [← hbr] at hpf
        refine ⟨himage, hsc_true, ?_⟩
        cases m with
        | plain =>
          rw [← himage]
          exact issue_plain_refines adm a f wait created ttl harr
            (by rw [himage, hb]) hpf hsc_true hscr_spec
        | ingress | reply =>
          have hp := harr.2.2.1
          have hn : adm.route_profile ≠ .Plain := by
            intro h
            rw [h] at hp
            cases hp
          simpa only [hsc_true, ↓reduceIte] using issue_protected adm hn

end UpWireNativeCore
