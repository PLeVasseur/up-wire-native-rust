-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.WireSetup

/-!
# `layout::NativeWire`: getters, common screening, writer agreement and ordered native admission

Covers `NativeWire::{layout,profile,ceiling,encoding_id,access,matches_writer,value_identity,
screen,precopy,preflight}`, `PendingCall::correlates`, `ScreenCheck::{plain,ingress,response}`,
`ScreenedArrival::{precopy,preflight}`, `PendingArrival::{extent,is_screened,postcopy}`,
`arrival.image_matches_judged_storage`, and `AdmittedArrival::{plain_image,image_len,branch,key,
layout,header_len,profile,is_screened}` against live `UPProtocol.Spec.Wires.Native`.

`UNPROVED_IN_AENEAS` boundary: `arrival.image_matches_judged_storage` compares the runtime slice
pointer address (`image.as_ptr() as usize`) against `expected_base..expected_base + expected_capacity`
under `#[cfg(not(charon))]`. In the Charon/Aeneas Lean extraction, `image_matches_judged_storage`
proves non-null `expected_base`, non-wrapping `expected_base + expected_capacity ≤ U64.max`, and
`image.len() ≤ expected_capacity`; the live pointer-address tie is covered by runtime tests and
Miri (Stacked Borrows and Tree Borrows).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-! ## Getters and `ScreenCheck` / `PendingCall` helpers -/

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
  obtain ⟨hnone, _, _, hc, _⟩ := h
  exact ⟨_, rfl, hc, fun h0 => by rw [hc, ← hs.1]; exact extent_le_of_setupFor p a _ h0 hnone⟩

theorem wire_encoding_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ n, layout.NativeWire.impl.encoding_id w = ok n ∧ n.val = a.encoding := ⟨_, rfl, hw.2.2.1.symm⟩

theorem wire_access_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ p, layout.NativeWire.impl.access w = ok p ∧ absPath p = a.path := ⟨_, rfl, hw.2.2.2.1.symm⟩

theorem pending_call_correlates_eq (pc : arrival.PendingCall) (obs : arrival.CallTenure) :
    arrival.PendingCall.impl.correlates pc obs =
      ok ((match pc.state with | .Open => true | .Claimed | .Closed => false) &&
        decide (obs.method.val = pc.tenure.method.val ∧
          obs.request_id.val = pc.tenure.request_id.val ∧
          obs.generation.val = pc.tenure.generation.val ∧
          pc.route_method.val = pc.tenure.method.val)) := by
  unfold arrival.PendingCall.impl.correlates
  cases hst : pc.state with
  | Claimed => simp
  | Closed => simp
  | Open =>
    simp only [bind_ok, Bool.true_and, ↓reduceIte]
    by_cases h1 : obs.method = pc.tenure.method
    · by_cases h2 : obs.request_id = pc.tenure.request_id
      · by_cases h3 : obs.generation = pc.tenure.generation
        · by_cases h4 : pc.route_method = pc.tenure.method
          · simp [h1, h2, h3, h4]
          · have h4v : pc.route_method.val ≠ pc.tenure.method.val := fun e => h4 (UScalar.eq_of_val_eq e)
            simp [h1, h2, h3, h4, h4v]
        · have h3v : obs.generation.val ≠ pc.tenure.generation.val := fun e => h3 (UScalar.eq_of_val_eq e)
          simp [h1, h2, h3, h3v]
      · have h2v : obs.request_id.val ≠ pc.tenure.request_id.val := fun e => h2 (UScalar.eq_of_val_eq e)
        simp [h1, h2, h2v]
    · have h1v : obs.method.val ≠ pc.tenure.method.val := fun e => h1 (UScalar.eq_of_val_eq e)
      simp [h1, h1v]

theorem pending_call_correlates_refines (pc : arrival.PendingCall) (obs : arrival.CallTenure)
    (c : Rpc.Client) (tie : Rpc.Tenure) (pkt : Rpc.Packet)
    (hpc : PendingCallOf pc c pkt) (htie : absTenure obs = tie) :
    arrival.PendingCall.impl.correlates pc obs = ok (Rpc.correlate c tie).isSome := by
  rw [pending_call_correlates_eq]
  obtain ⟨hten, hrm, hkind, hopen, _⟩ := hpc
  congr 1
  unfold Rpc.correlate
  split_ifs with h
  · obtain ⟨h1, h2, _, h4, h5⟩ := h
    have hst : pc.state = .Open := hopen.mpr ⟨h4, h5⟩
    have hobs : absTenure obs = absTenure pc.tenure := by rw [htie, hten, h1]
    simp only [absTenure, Rpc.Tenure.mk.injEq] at hobs
    obtain ⟨hobs1, hobs2, hobs3⟩ := hobs
    have hmeth : pc.route_method.val = pc.tenure.method.val := by
      have : (absTenure pc.tenure).method = c.tenure.method := congrArg Rpc.Tenure.method hten
      rw [hrm, h2, ← this]; rfl
    simp [hst, hobs1, hobs2, hobs3, hmeth]
  · simp only [Option.isSome_none]
    cases hst : pc.state with
    | Claimed => rfl
    | Closed => rfl
    | Open =>
      simp only [Bool.true_and, decide_eq_false_iff_not]
      intro ⟨hobs1, hobs2, hobs3, hmeth⟩
      apply h
      have ⟨ho, hcl⟩ := hopen.mp hst
      have hobs : absTenure obs = absTenure pc.tenure := by
        simp [absTenure, hobs1, hobs2, hobs3]
      have h1 : tie = c.tenure := by rw [← htie, hobs, hten]
      have h2 : c.plan.key.resource = c.tenure.method := by
        have : (absTenure pc.tenure).method = c.tenure.method := congrArg Rpc.Tenure.method hten
        rw [← hrm, hmeth]; exact this
      exact ⟨h1, h2, hkind, ho, hcl⟩

theorem screen_check_plain_spec (wait : lease.WaitPolicy) :
    arrival.ScreenCheck.impl.plain wait = ok { wait, sender := none, response := none } := rfl

theorem screen_check_ingress_spec (wait : lease.WaitPolicy) (sender : up_wire_e2e.data_id.DataId) :
    arrival.ScreenCheck.impl.ingress wait sender =
      ok { wait, sender := some sender, response := none } := rfl

theorem screen_check_response_spec (wait : lease.WaitPolicy) (sender : up_wire_e2e.data_id.DataId)
    (response : arrival.ResponseScreen) :
    arrival.ScreenCheck.impl.response wait sender response =
      ok { wait, sender := some sender, response := some response } := rfl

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

/-- Unconditionally (without spec relations), a protected `NativeWire::screen` whose sender is
absent or not in `w.declared_senders` (with correlated call tenure on `Response`) fails closed
with `Membership`. -/
theorem wire_screen_protected_refuses_nonmember (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck)
    (hprot : headerOf w.route_profile ≠ 0)
    (hsender : senderInWire w g.sender = false)
    (htie : w.route_profile = .Response →
      ∃ resp, g.response = some resp ∧ arrival.PendingCall.impl.correlates resp.call resp.observed = ok true) :
    layout.NativeWire.impl.screen w rf g = ok (.Err .Membership) := by
  unfold layout.NativeWire.impl.screen
  cases hp : w.route_profile with
  | Plain => simp [hp, headerOf] at hprot
  | Topic =>
    cases hs : g.sender with
    | none => rfl
    | some d =>
      rw [hs] at hsender
      simp only [senderInWire] at hsender
      simp only [wire_is_declared_sender_eq, hsender, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | Request =>
    cases hs : g.sender with
    | none => rfl
    | some d =>
      rw [hs] at hsender
      simp only [senderInWire] at hsender
      simp only [wire_is_declared_sender_eq, hsender, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | Response =>
    obtain ⟨resp, hresp, hcor⟩ := htie hp
    simp only [hresp, hcor, bind_ok, ↓reduceIte]
    cases hs : g.sender with
    | none => rfl
    | some d =>
      rw [hs] at hsender
      simp only [senderInWire] at hsender
      simp only [wire_is_declared_sender_eq, hsender, bind_ok, Bool.false_eq_true, ↓reduceIte]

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
  have finish : ∀ (es : Option up_wire_e2e.data_id.DataId)
      (rp : Option up_wire_e2e.response.ReplyExpectation),
      (do
        let (pp, b) ← match rf.presence with
          | .Present => ok (view.PayloadPresence.Present, true)
          | .Absent => ok (view.PayloadPresence.Absent, false)
        if b = true then
          if (rf.encoding_id != w.encoding_raw) = true then
            ok (core.result.Result.Err lease.BorrowError.Unprotected)
          else ok (core.result.Result.Ok
            ({ wire := w, frame := { rf with presence := pp },
               expected_sender := es, reply := rp } : arrival.ScreenedArrival))
        else ok (core.result.Result.Err lease.BorrowError.Unprotected)) ≠ ok (.Ok sa) := by
    intro es rp hfin
    rcases hbad with hpres | henc
    · simp [hpres] at hfin
    · cases hpr : rf.presence <;> simp [hpr, hne henc] at hfin
  cases hp : w.route_profile with
  | Plain => simp [hp, headerOf] at hprot
  | Topic =>
    rw [hp] at hok
    cases hs : g.sender with
    | none => simp [hs] at hok
    | some d =>
      simp only [hs, wire_is_declared_sender_eq, bind_ok] at hok
      split at hok
      · cases he : profile.NativeProfile.impl.event_ok .Topic g.wait with
        | ret b =>
          simp only [he, bind_ok] at hok
          cases b with
          | false => simp at hok
          | true => simp only [↓reduceIte] at hok; exact finish (some d) none hok
        | _ => simp [he] at hok
      · simp at hok
  | Request =>
    rw [hp] at hok
    cases hs : g.sender with
    | none => simp [hs] at hok
    | some d =>
      simp only [hs, wire_is_declared_sender_eq, bind_ok] at hok
      split at hok
      · cases he : profile.NativeProfile.impl.event_ok .Request g.wait with
        | ret b =>
          simp only [he, bind_ok] at hok
          cases b with
          | false => simp at hok
          | true => simp only [↓reduceIte] at hok; exact finish (some d) none hok
        | _ => simp [he] at hok
      · simp at hok
  | Response =>
    rw [hp] at hok
    cases hresp : g.response with
    | none => simp [hresp] at hok
    | some resp =>
      obtain ⟨b_cor, hb_cor⟩ : ∃ b, arrival.PendingCall.impl.correlates resp.call resp.observed = ok b :=
        ⟨_, pending_call_correlates_eq _ _⟩
      simp only [hresp, hb_cor, bind_ok] at hok
      cases b_cor with
      | false => simp at hok
      | true =>
        simp only [↓reduceIte] at hok
        cases hs : g.sender with
        | none => simp [hs] at hok
        | some d =>
          obtain ⟨b_mem, hb_mem⟩ : ∃ b, layout.NativeWire.impl.is_declared_sender w d = ok b :=
            ⟨_, wire_is_declared_sender_eq _ _⟩
          simp only [hs, hb_mem, bind_ok] at hok
          cases b_mem with
          | false => simp at hok
          | true =>
            simp only [↓reduceIte] at hok
            obtain ⟨wr, hwr, _⟩ := wall_reading_refines g.wait
            simp only [hwr, bind_ok] at hok
            cases wr with
            | none => simp at hok
            | some now =>
              by_cases hdl : now > resp.call.deadline
              · simp [hdl] at hok
              · simp only [hdl, ↓reduceIte] at hok
                have hbody : ∀ (b2 : Bool),
                    (if b2 = true then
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
                    else ok (core.result.Result.Err lease.BorrowError.Operation)) ≠ ok (.Ok sa) := by
                  intro b2 hb2
                  cases b2 with
                  | false => simp at hb2
                  | true => simp only [↓reduceIte] at hb2; exact finish (some d) (some resp.call.reply) hb2
                cases httl : resp.response_ttl with
                | none =>
                  simp only [httl] at hok
                  cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                  | ret b2 => simp only [he, bind_ok] at hok; exact hbody b2 hok
                  | _ => simp [he] at hok
                | some ttl =>
                  simp only [httl] at hok
                  by_cases ht0 : ttl > 0#u64
                  · simp only [ht0, ↓reduceIte] at hok
                    cases hcr : resp.response_created with
                    | none => simp [hcr] at hok
                    | some created =>
                      simp only [hcr, lift, bind_ok] at hok
                      cases hadd : U64.checked_add created ttl with
                      | none =>
                        simp only [hadd, bind_ok, Bool.false_eq_true, ↓reduceIte] at hok
                        cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                        | ret b2 => simp only [he, bind_ok] at hok; exact hbody b2 hok
                        | _ => simp [he] at hok
                      | some exp =>
                        simp only [hadd, bind_ok] at hok
                        by_cases hage : exp < now
                        · simp [hage] at hok
                        · simp only [hage, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
                          cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                          | ret b2 => simp only [he, bind_ok] at hok; exact hbody b2 hok
                          | _ => simp [he] at hok
                  · simp only [ht0, ↓reduceIte] at hok
                    cases he : profile.NativeProfile.impl.event_ok .Response g.wait with
                    | ret b2 => simp only [he, bind_ok] at hok; exact hbody b2 hok
                    | _ => simp [he] at hok

/-- `NativeWire::screen` refines the exact common pre-admission gates of `Native.assessWithAge`
(`Rpc.correlate`, `E2E.member`, `Rpc.timeVerdict`, `eventOK`, and the single common protection
screen `Rpc.screen`) across all four profiles (`Plain`, `Topic`, `Request`, `Response`),
checking sender membership directly against `w.declared_senders` and call tenure via
`PendingCall::correlates`. -/
theorem wire_screen_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (g : arrival.ScreenCheck)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hf : FrameOf rf f) (hg : ScreenCheckOf w g m f wait created ttl) :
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
      exact ⟨.Ok { wire := w, frame := rf, expected_sender := none, reply := none },
        by simp, rfl, rfl, hw, hf, ⟨.inl rfl, he⟩, ⟨rfl, rfl⟩⟩
  · -- Topic
    obtain ⟨t, rfl, hk⟩ := hp
    rw [hpr] at hev
    cases hsm : g.sender with
    | none =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = false := by simpa [senderInWire] using hgate.symm
      have herr : (assessWithAge (.ingress t) a f (wallReading wait)
          (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
        screened_outcome_missing _ _ _ _ _ _ hmem
      exact ⟨.Err .Membership, by simp, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
    | some d =>
      rw [hsm] at hgate
      simp only [wire_is_declared_sender_eq, bind_ok]
      by_cases hmemD : d.raw.val ∈ (declaredSendersOf w).map (·.raw.val)
      · have hmem : member t.plan f.packet.sender = true := by
          simpa [senderInWire, hmemD] using hgate.symm
        simp only [hmemD, decide_true, ↓reduceIte, hev, bind_ok]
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
              exact ⟨.Ok ⟨w, { rf with presence := .Present }, some d, none⟩, rfl, rfl, hrf_pres hfp,
                by rw [hrf_pres hfp]; exact ⟨hw, hf,
                  ⟨.inr ⟨t.plan, fun _ => eventOK (.ingress t) wait, hq⟩, hmem, he, hpres, hfeq⟩,
                  ⟨d, rfl, hmemD, rfl⟩⟩⟩
            · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
                heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
              have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
              have herr : (assessWithAge (.ingress t) a f (wallReading wait)
                  (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
                screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB, hfne])
              simp only [hbn, ↓reduceIte]
              exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
                by simpa [he] using borrow_loan_none_of_error herr⟩
      · have hmem : member t.plan f.packet.sender = false := by
          simpa [senderInWire, hmemD] using hgate.symm
        have herr : (assessWithAge (.ingress t) a f (wallReading wait)
            (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
          screened_outcome_missing _ _ _ _ _ _ hmem
        simp only [hmemD, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Err .Membership, rfl, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
  · -- Request
    obtain ⟨t, rfl, hk⟩ := hp
    rw [hpr] at hev
    cases hsm : g.sender with
    | none =>
      rw [hsm] at hgate
      have hmem : member t.plan f.packet.sender = false := by simpa [senderInWire] using hgate.symm
      have herr : (assessWithAge (.ingress t) a f (wallReading wait)
          (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
        screened_outcome_missing _ _ _ _ _ _ hmem
      exact ⟨.Err .Membership, by simp, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
    | some d =>
      rw [hsm] at hgate
      simp only [wire_is_declared_sender_eq, bind_ok]
      by_cases hmemD : d.raw.val ∈ (declaredSendersOf w).map (·.raw.val)
      · have hmem : member t.plan f.packet.sender = true := by
          simpa [senderInWire, hmemD] using hgate.symm
        simp only [hmemD, decide_true, ↓reduceIte, hev, bind_ok]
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
              exact ⟨.Ok ⟨w, { rf with presence := .Present }, some d, none⟩, rfl, rfl, hrf_pres hfp,
                by rw [hrf_pres hfp]; exact ⟨hw, hf,
                  ⟨.inr ⟨t.plan, fun _ => eventOK (.ingress t) wait, hq⟩, hmem, he, hpres, hfeq⟩,
                  ⟨d, rfl, hmemD, rfl⟩⟩⟩
            · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
                heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
              have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
              have herr : (assessWithAge (.ingress t) a f (wallReading wait)
                  (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .unprotected :=
                screened_outcome_unprotected _ _ _ _ _ _ hmem he (by simp [hpres, presentB, hfne])
              simp only [hbn, ↓reduceIte]
              exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
                by simpa [he] using borrow_loan_none_of_error herr⟩
      · have hmem : member t.plan f.packet.sender = false := by
          simpa [senderInWire, hmemD] using hgate.symm
        have herr : (assessWithAge (.ingress t) a f (wallReading wait)
            (fun _ => eventOK (.ingress t) wait) created ttl).outcome = .error .membership :=
          screened_outcome_missing _ _ _ _ _ _ hmem
        simp only [hmemD, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Err .Membership, rfl, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
  · -- Response
    obtain ⟨c, tie, rfl⟩ := hp
    rw [hpr] at hev
    obtain ⟨hmem_eq, hresp_gate⟩ := hgate
    cases hresp : g.response with
    | none =>
      rw [hresp] at hresp_gate
      have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
          (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .tie := by
        simp [assessWithAge, timedReply, hresp_gate, reject]
      exact ⟨.Err .Tie, rfl, .tie, rfl, herr, borrow_loan_none_of_error herr⟩
    | some resp =>
      rw [hresp] at hresp_gate
      obtain ⟨hpc, hobs, hcr_eq, httl_eq⟩ := hresp_gate
      have hcor := pending_call_correlates_refines resp.call resp.observed c tie f.packet hpc hobs
      obtain ⟨_, _, _, _, hdl, hcid, hsent, houter⟩ := hpc
      simp only [hcor, bind_ok]
      cases hct : Rpc.correlate c tie with
      | none =>
        have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
            (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .tie := by
          simp [assessWithAge, timedReply, hct, reject]
        exact ⟨.Err .Tie, by simp, .tie, rfl, herr, borrow_loan_none_of_error herr⟩
      | some tok =>
        simp only [Option.isSome_some, ↓reduceIte]
        cases hsm : g.sender with
        | none =>
          rw [hsm] at hmem_eq
          have hmem : member c.plan f.packet.sender = false := by simpa [senderInWire] using hmem_eq.symm
          have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
              (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .membership := by
            simp only [assessWithAge, timedReply, hct]
            exact screened_outcome_missing _ _ _ _ _ _ hmem
          exact ⟨.Err .Membership, rfl, .membership, rfl, herr, borrow_loan_none_of_error herr⟩
        | some d =>
          rw [hsm] at hmem_eq
          simp only [wire_is_declared_sender_eq, bind_ok]
          by_cases hmemD : d.raw.val ∈ (declaredSendersOf w).map (·.raw.val)
          · have hmem : member c.plan f.packet.sender = true := by
              simpa [senderInWire, hmemD] using hmem_eq.symm
            obtain ⟨wr, hwr, hwrv⟩ := wall_reading_refines g.wait
            rw [hwait] at hwrv
            simp only [hmemD, decide_true, ↓reduceIte, hwr, bind_ok]
            cases wr with
            | none =>
              have hwall : wallReading wait = none := hwrv.symm
              have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                  (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .clock := by
                have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                    .clockFailed := by simp [Rpc.timeVerdict, hwall]
                simp only [assessWithAge, timedReply, hct]
                have h := screened_outcome_expired (.reply c tie) a f c.plan
                  (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                  (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                  hmem (by simp [htv])
                simpa [htv, lateRefusal] using h
              exact ⟨.Err .Clock, rfl, .clock, rfl, herr, borrow_loan_none_of_error herr⟩
            | some now =>
              have hwall : wallReading wait = some now.val := hwrv.symm
              by_cases hgt : now > resp.call.deadline
              · have hgt' : ¬ now.val ≤ c.deadline := by rw [← hdl]; scalar_tac
                have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                    .callExpired := by simp [Rpc.timeVerdict, hwall, isWithinDeadline, hgt']
                have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                    (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .deadline := by
                  simp only [assessWithAge, timedReply, hct]
                  have h := screened_outcome_expired (.reply c tie) a f c.plan
                    (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                    (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                    hmem (by simp [htv])
                  simpa [htv, lateRefusal] using h
                simp only [hgt, ↓reduceIte]
                exact ⟨.Err .Deadline, rfl, .deadline, rfl, herr, borrow_loan_none_of_error herr⟩
              · have hle : now.val ≤ c.deadline := by rw [← hdl]; scalar_tac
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
                              ({ wire := w, frame := { rf with presence := pp },
                                 expected_sender := some d, reply := some resp.call.reply } : arrival.ScreenedArrival))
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
                      simp only [assessWithAge, timedReply, hct]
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
                        simp only [assessWithAge, timedReply, hct]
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
                        exact ⟨.Ok ⟨w, { rf with presence := .Present }, some d, some resp.call.reply⟩,
                          rfl, rfl, hrf_pres hfp,
                          by rw [hrf_pres hfp]; exact ⟨hw, hf,
                            ⟨.inr ⟨c.plan, _, hq⟩, by simp [hct], hmem, htv, hpres, hfeq⟩,
                            ⟨d, resp.call.reply, rfl, hmemD, rfl, hcid, hsent, houter⟩⟩⟩
                      · have hfne : f.packet.encoding ≠ a.encoding := fun e =>
                          heq (UScalar.eq_of_val_eq (by rw [← hencf, ← henc]; exact e))
                        have hbn : (rf.encoding_id != w.encoding_raw) = true := by simpa using heq
                        have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                            (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .unprotected := by
                          simp only [assessWithAge, timedReply, hct]
                          exact screened_outcome_unprotected _ _ _ _ _ _ hmem (by simp [htv]) (by simp [hpres, presentB, hfne])
                        simp only [hbn, ↓reduceIte]
                        exact ⟨.Err .Unprotected, rfl, .unprotected, rfl, by simpa [he] using herr,
                          by simpa [he] using borrow_loan_none_of_error herr⟩
                cases httl : resp.response_ttl with
                | none =>
                  rw [httl] at httl_eq
                  exact tail (by simp [httl_eq.symm])
                | some rttl =>
                  rw [httl] at httl_eq
                  have hts : ttl = some rttl.val := httl_eq.symm
                  by_cases ht0 : rttl > 0#u64
                  · have ht0' : 0 < rttl.val := by simpa using ht0
                    simp only [ht0, ↓reduceIte]
                    cases hcr : resp.response_created with
                    | none =>
                      rw [hcr] at hcr_eq
                      have hcn : created = none := hcr_eq.symm
                      have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                          .responseAged := by
                        simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hts, hcn, ht0']
                      have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                          (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .responseAge := by
                        simp only [assessWithAge, timedReply, hct]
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
                        · have hage' : rcr.val + rttl.val < now.val := by rw [← hexp]; exact hage
                          have htv : Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ =
                              .responseAged := by
                            simp [Rpc.timeVerdict, hwall, isWithinDeadline, hle, hts, hcs, ht0', hage']
                          have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                              (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .responseAge := by
                            simp only [assessWithAge, timedReply, hct]
                            have h := screened_outcome_expired (.reply c tie) a f c.plan
                              (fun _ => Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩ == .onTime)
                              (fun _ => lateRefusal (Rpc.timeVerdict c.deadline ⟨wallReading wait, created, ttl, eventOK (.reply c tie) wait⟩))
                              hmem (by simp [htv])
                            simpa [htv, lateRefusal] using h
                          simp only [hage, decide_true, ↓reduceIte]
                          exact ⟨.Err .ResponseAge, rfl, .responseAge, rfl, herr, borrow_loan_none_of_error herr⟩
                        · have hnage' : ¬ rcr.val + rttl.val < now.val := by rw [← hexp]; exact hage
                          simp only [hage, decide_false, Bool.false_eq_true, ↓reduceIte]
                          exact tail (by simp [hts, hcs, hnage'])
                  · have ht0' : ¬ 0 < rttl.val := by simpa using ht0
                    simp only [ht0, ↓reduceIte]
                    exact tail (by simp [hts, ht0'])
          · have hmem : member c.plan f.packet.sender = false := by
              simpa [senderInWire, hmemD] using hmem_eq.symm
            have herr : (assessWithAge (.reply c tie) a f (wallReading wait)
                (fun _ => eventOK (.reply c tie) wait) created ttl).outcome = .error .membership := by
              simp only [assessWithAge, timedReply, hct]
              exact screened_outcome_missing _ _ _ _ _ _ hmem
            simp only [hmemD, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.Err .Membership, rfl, .membership, rfl, herr, borrow_loan_none_of_error herr⟩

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

/-! ## Ordered admission and `postcopy` storage bounds -/

/-- `arrival.image_matches_judged_storage` in the Aeneas model checks non-null `expected_base`,
non-wrapping `expected_base + expected_capacity ≤ U64.max`, and `image.len ≤ expected_capacity`.
The runtime slice pointer-address tie (`image.as_ptr() as usize`) is gated under
`#[cfg(not(charon))]` and is `UNPROVED_IN_AENEAS`. -/
theorem image_matches_judged_storage_eq (expected_base expected_capacity : U64) (image : Slice U8) :
    arrival.image_matches_judged_storage expected_base expected_capacity image =
      ok (decide (expected_base.val ≠ 0 ∧ expected_base.val + expected_capacity.val ≤ U64.max ∧
        (oct image).length ≤ expected_capacity.val)) := by
  unfold arrival.image_matches_judged_storage
  simp only [usize_to_u64_eq, lift, bind_ok]
  have hlen : (UScalar.cast UScalarTy.U64 (Slice.len image)).val = (oct image).length := by
    rw [cast_u64_len, oct_length]
  rcases checked_add_cases expected_base expected_capacity with ⟨hadd, hgt⟩ | ⟨z, hadd, hz⟩
  · simp only [hadd]
    have hnot : ¬ (expected_base.val ≠ 0 ∧ expected_base.val + expected_capacity.val ≤ U64.max ∧
        (oct image).length ≤ expected_capacity.val) := by omega
    rw [decide_eq_false hnot]
  · have hsum : expected_base.val + expected_capacity.val ≤ U64.max := by
      rw [← hz]; scalar_tac
    simp only [hadd]
    by_cases h0 : expected_base = 0#u64
    · simp only [h0, ↓reduceIte]
      rw [decide_eq_false (fun hx => hx.1 rfl)]
    · have h0v : expected_base.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      simp only [h0, ↓reduceIte]
      by_cases hgt : UScalar.cast UScalarTy.U64 (Slice.len image) > expected_capacity
      · have hgt' : ¬ (oct image).length ≤ expected_capacity.val := by
          have : expected_capacity.val < (UScalar.cast UScalarTy.U64 (Slice.len image)).val := hgt
          rw [hlen] at this; omega
        simp only [hgt, ↓reduceIte]
        rw [decide_eq_false (by omega)]
      · have hle' : (oct image).length ≤ expected_capacity.val := by
          have : ¬ expected_capacity.val < (UScalar.cast UScalarTy.U64 (Slice.len image)).val := hgt
          rw [hlen] at this; omega
        simp only [hgt, ↓reduceIte]
        rw [decide_eq_true ⟨h0v, hsum, hle'⟩]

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
    (es : Option up_wire_e2e.data_id.DataId) (rp : Option up_wire_e2e.response.ReplyExpectation)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.precopy_inner w rf scr es rp = ok r ∧
      ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = scr ∧
        x.expected_sender = es ∧ x.reply = rp) r (admission m a f) := by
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
        r (admission m a f) := by
  obtain ⟨r, hr, hrel⟩ := precopy_inner_admission w rf false none none m a f hw hf hwr hrng
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok _ =>
    cases hA : admission m a f with
    | error _ => rw [hA] at hrel; exact hrel.elim
    | ok _ => rw [hA] at hrel; exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1⟩
  | Err _ =>
    cases hA : admission m a f with
    | error _ => rw [hA] at hrel; exact hrel
    | ok _ => rw [hA] at hrel; exact hrel.elim

theorem screened_precopy_admission (sa : arrival.ScreenedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.precopy sa = ok r ∧
      ExRel (fun x y => x.wire = sa.wire ∧ x.frame = sa.frame ∧ absAdmitted x.extent = y ∧
        x.screened = true ∧ x.expected_sender = sa.expected_sender ∧ x.reply = sa.reply)
        r (admission m a f) :=
  precopy_inner_admission sa.wire sa.frame true sa.expected_sender sa.reply m a f hw hf hwr hrng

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

private theorem judged_storage_safe_iff (p : view.AccessPath) (rf : view.ArrivalFrame)
    (image : Slice U8) (a : Agreement) (f : Frame)
    (hp : a.path = absPath p) (hf : FrameOf rf f) (hL : (oct image).length = f.packet.bytes.length) :
    ∃ eb ec b,
      view.AccessPath.impl.judged_storage p rf = ok (eb, ec) ∧
      arrival.image_matches_judged_storage eb ec image = ok b ∧
      (b = true ↔ judgedStorageSafe a f) := by
  obtain ⟨⟨eb, ec⟩, hjs, heb, hec⟩ := judged_storage_refines p rf a f hp hf
  refine ⟨eb, ec, _, hjs, image_matches_judged_storage_eq eb ec image, ?_⟩
  rw [decide_eq_true_iff, heb, hec, hL]
  unfold judgedStorageSafe judgedAddress
  cases a.path <;> simp

private theorem run_judged_storage {α : Type} {p : view.AccessPath} {rf : view.ArrivalFrame}
    {image : Slice U8} {eb ec : U64} {b : Bool} {k : Bool → Result α}
    (h1 : view.AccessPath.impl.judged_storage p rf = ok (eb, ec))
    (h2 : arrival.image_matches_judged_storage eb ec image = ok b) :
    (do
      let (eb', ec') ← view.AccessPath.impl.judged_storage p rf
      let okB ← arrival.image_matches_judged_storage eb' ec' image
      k okB) = k b := by
  have s1 : ∀ (x : Result (U64 × U64)) (f : U64 × U64 → Result α), x = ok (eb, ec) → (x >>= f) = f (eb, ec) := by
    intro x f hx; subst hx; exact bind_ok _ _
  have s2 : ∀ (x : Result Bool) (f : Bool → Result α), x = ok b → (x >>= f) = f b := by
    intro x f hx; subst hx; exact bind_ok _ _
  exact (s1 _ _ h1).trans (s2 _ _ h2)

theorem postcopy_refines (pa : arrival.PendingArrival) (image : Slice U8) (m : Mode) (a : Agreement)
    (f : Frame) (hw : WireOf pa.wire m a) (hf : FrameOf pa.frame f)
    (hwr : WriterOf pa.wire.writer.fingerprint a pa.frame.writer f.writer)
    (hinner : judgedAddress a f + offset a (header m) ≤ U64.max) :
    ∃ r, arrival.PendingArrival.impl.postcopy pa image = ok (withRetry pa r) ∧
      ((oct image).length ≠ f.packet.bytes.length → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length → ¬ judgedStorageSafe a f → r = .Err .Storage) ∧
      ((oct image).length = f.packet.bytes.length → judgedStorageSafe a f →
        (pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → (oct image).length < 48 → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length → judgedStorageSafe a f →
        ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct image).length) →
        ExRel (fun x br => ImageRel image m a f x br ∧ x.wire = pa.wire ∧ x.screened = pa.screened ∧
          x.expected_sender = pa.expected_sender ∧ x.reply = pa.reply) r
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
    obtain ⟨eb, ec, bjs, hjse, himg, hbiff⟩ :=
      judged_storage_safe_iff pa.wire.access_path pa.frame image a f hpath hf hL
    have hrel : ∀ br : profile.AccessBranch,
        ImageRel image m a f ⟨pa.wire, image, br, k, pa.screened, pa.expected_sender, pa.reply⟩
          (absBranch br) ∧ pa.wire = pa.wire ∧ pa.screened = pa.screened ∧
          pa.expected_sender = pa.expected_sender ∧ pa.reply = pa.reply := fun br =>
      ⟨⟨rfl, rfl, by rw [hkv, hpath], hl, hp, hL⟩, rfl, rfl, rfl, rfl⟩
    unfold arrival.PendingArrival.impl.postcopy Native.postcopy
    simp only [usize_to_u64_eq, bind_ok, hg, Bool.false_eq_true, ↓reduceIte,
      layout.NativeWire.impl.access]
    rw [run_judged_storage hjse himg]
    cases bjs with
    | true =>
      have hsafe : judgedStorageSafe a f := hbiff.mp rfl
      simp only [↓reduceIte, branch_eq, hk]
      cases hext : pa.extent
      · exact ⟨.Ok ⟨pa.wire, image, .Value, k, pa.screened, pa.expected_sender, pa.reply⟩,
          by simp [withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
          by simp, fun _ _ _ => hrel .Value⟩
      · by_cases hshort : image.length < 48
        · simp only [hshort, ↓reduceIte]
          exact ⟨.Err .Length, by simp [withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
            fun _ _ _ _ => rfl, fun _ _ h48 => absurd (h48 (Or.inl trivial)) (by rw [oct_length]; omega)⟩
        · simp only [hshort, ↓reduceIte]
          exact ⟨.Ok ⟨pa.wire, image, .HeaderOnly, k, pa.screened, pa.expected_sender, pa.reply⟩,
            by simp [withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
            fun _ _ _ hlt => absurd hlt (by rw [oct_length]; omega),
            fun _ _ _ => by simpa [absAdmitted, absBranch, Native.AdmittedExtent.branch] using hrel .HeaderOnly⟩
      · by_cases hshort : image.length < 48
        · simp only [hshort, ↓reduceIte]
          exact ⟨.Err .Length, by simp [withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
            fun _ _ _ _ => rfl, fun _ _ h48 => absurd (h48 (Or.inr trivial)) (by rw [oct_length]; omega)⟩
        · simp only [hshort, ↓reduceIte, absAdmitted]
          cases hB : Native.AdmittedExtent.branch .tie (oct image)
          · simp only [concBranch, hvi, bind_ok, and_self, ↓reduceIte]
            cases vi <;> cases hV : valueIdentity m a f <;> simp only [hV, ExRel] at hvi'
            · exact ⟨.Ok ⟨pa.wire, image, .Value, k, pa.screened, pa.expected_sender, pa.reply⟩,
                by simp [withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
                fun _ _ _ hlt => absurd hlt (by rw [oct_length]; omega),
                fun _ _ _ => hrel .Value⟩
            · exact ⟨.Err _, rfl, fun h => absurd hL h, fun _ h => absurd hsafe h,
                fun _ _ _ hlt => absurd hlt (by rw [oct_length]; omega),
                fun _ _ _ => hvi'⟩
          · exact ⟨.Ok ⟨pa.wire, image, .HeaderOnly, k, pa.screened, pa.expected_sender, pa.reply⟩,
              by simp [concBranch, withRetry], fun h => absurd hL h, fun _ h => absurd hsafe h,
              fun _ _ _ hlt => absurd hlt (by rw [oct_length]; omega),
              fun _ _ _ => by simpa [absBranch] using hrel .HeaderOnly⟩
    | false =>
      have hnsafe : ¬ judgedStorageSafe a f := fun hs => by
        have := hbiff.mpr hs; cases this
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨.Err .Storage, rfl, fun h => absurd hL h, fun _ _ => rfl,
        fun _ h => absurd h hnsafe, fun _ h => absurd h hnsafe⟩
  · have hg : (UScalar.cast UScalarTy.U64 (Slice.len image) != pa.frame.payload_len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply hL; rw [← hlen, e, hpl]
    refine ⟨.Err .Length, ?_, fun _ => rfl, fun h => absurd h hL,
      fun h => absurd h hL, fun h => absurd h hL⟩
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

private theorem judgedStorageSafe_of_admission {m : Mode} {a : Agreement} {f : Frame}
    {x : Native.AdmittedExtent} (hrng : RangeSafe a f) (had : admission m a f = .ok x) :
    judgedStorageSafe a f := by
  obtain ⟨hst, hpm, _⟩ := admission_ok_facts had
  unfold judgedStorageSafe RangeSafe at *
  cases hp : a.path with
  | direct t =>
    unfold storageOK at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    exact ⟨hst.2.1, hrng.1, hst.2.2.1⟩
  | copy dest cap res safe =>
    simp only [hp] at hpm hrng
    unfold permitted at hpm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
    exact ⟨hpm.2.1, hrng.2, hpm.2.2.2.2.1⟩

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
        ExRel (fun y br => ImageRel payload m a f y br ∧ y.wire = pa.wire ∧ y.screened = pa.screened ∧
          y.expected_sender = pa.expected_sender ∧ y.reply = pa.reply) q
          (Native.postcopy m a f x f.packet.bytes)) := by
  have hsafe := judgedStorageSafe_of_admission hrng had
  by_cases htie : x = .tie
  · have hinner := admission_ok_inner_le hrng had htie
    obtain ⟨q, hq, hbad, _, _, hgood⟩ := postcopy_refines pa payload m a f hw hf hwr hinner
    refine ⟨q, hq, hbad, fun hb => ?_⟩
    have h48 : (pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct payload).length := by
      intro _
      have := admitted_tie_or_header_len48 had (Or.inr htie)
      rw [← hb]; omega
    simpa only [hext, hb] using hgood (by rw [hb]) hsafe h48
  · obtain ⟨k, hk, hkv⟩ := key_for_frame_refines pa.frame pa.wire.access_path f hf
    obtain ⟨hp, hl, _, hpath, _⟩ := hw
    have hlen : (UScalar.cast UScalarTy.U64 (Slice.len payload)).val = (oct payload).length := by
      rw [cast_u64_len, oct_length]
    have hpl := hf.2.2.2.2.1
    by_cases hL : (oct payload).length = f.packet.bytes.length
    · have hg : (UScalar.cast UScalarTy.U64 (Slice.len payload) != pa.frame.payload_len) = false := by
        simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [hlen, hL, hpl]
      obtain ⟨eb, ec, bjs, hjse, himg, hbiff⟩ :=
        judged_storage_safe_iff pa.wire.access_path pa.frame payload a f hpath hf hL
      have hbtrue : bjs = true := hbiff.mpr hsafe
      subst hbtrue
      have hrel : ∀ br : profile.AccessBranch,
          ImageRel payload m a f ⟨pa.wire, payload, br, k, pa.screened, pa.expected_sender, pa.reply⟩
            (absBranch br) ∧ pa.wire = pa.wire ∧ pa.screened = pa.screened ∧
            pa.expected_sender = pa.expected_sender ∧ pa.reply = pa.reply := fun br =>
        ⟨⟨rfl, rfl, by rw [hkv, hpath], hl, hp, hL⟩, rfl, rfl, rfl, rfl⟩
      unfold arrival.PendingArrival.impl.postcopy Native.postcopy
      simp only [usize_to_u64_eq, bind_ok, hg, Bool.false_eq_true, ↓reduceIte,
        layout.NativeWire.impl.access]
      rw [run_judged_storage hjse himg]
      simp only [↓reduceIte, branch_eq, hk]
      cases hpe : pa.extent
      · rw [hpe] at hext; subst hext
        exact ⟨.Ok ⟨pa.wire, payload, .Value, k, pa.screened, pa.expected_sender, pa.reply⟩,
          by simp [withRetry], fun h => absurd hL h, fun _ => hrel .Value⟩
      · rw [hpe] at hext; subst hext
        have h48 := admitted_tie_or_header_len48 had (Or.inl rfl)
        have hnshort : ¬ payload.length < 48 := by rw [← oct_length, hL]; omega
        simp only [hnshort, ↓reduceIte]
        exact ⟨.Ok ⟨pa.wire, payload, .HeaderOnly, k, pa.screened, pa.expected_sender, pa.reply⟩,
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
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = w ∧ x.screened = false) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) := by
  obtain ⟨p, hp, hpR⟩ := precopy_admission w rf m a f hw hf hwr hrng
  unfold layout.NativeWire.impl.preflight
  simp only [hp, bind_ok]
  cases p with
  | Ok x =>
    cases hP : admission m a f with
    | error _ => rw [hP] at hpR; exact hpR.elim
    | ok y =>
      rw [hP] at hpR
      obtain ⟨h1, h2, hext, hsc⟩ := hpR
      rw [← h1] at hw
      rw [← h2] at hf
      rw [← h1, ← h2] at hwr
      obtain ⟨q, hq, hbad, hgood⟩ := postcopy_from_precopy hw hf hwr hrng hP hext
      refine ⟨q, ?_, fun h => ⟨_, hbad h⟩, fun hb => ?_⟩
      · cases q <;> simp only [hq, withRetry, bind_ok]; rfl
      have hg := hgood hb
      simp only [Bind.bind, Except.bind]
      cases q with
      | Ok _ =>
        cases hpo : Native.postcopy m a f y f.packet.bytes with
        | error _ => rw [hpo] at hg; exact hg.elim
        | ok _ =>
          rw [hpo] at hg
          exact ⟨hg.1, hg.2.1.trans h1, hg.2.2.1.trans hsc⟩
      | Err _ =>
        cases hpo : Native.postcopy m a f y f.packet.bytes with
        | error _ => rw [hpo] at hg; exact hg
        | ok _ => rw [hpo] at hg; exact hg.elim
  | Err e =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, fun _ => hpR⟩

/-- Screened `precopy` then `postcopy`: carries `screened = true`, `wire = sa.wire`,
`expected_sender = sa.expected_sender`, and `reply = sa.reply`. -/
theorem screened_preflight_refines (sa : arrival.ScreenedArrival) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.preflight sa payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = sa.wire ∧ x.screened = true ∧
          x.expected_sender = sa.expected_sender ∧ x.reply = sa.reply) r
          (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) := by
  obtain ⟨p, hp, hpR⟩ := screened_precopy_admission sa m a f hw hf hwr hrng
  unfold arrival.ScreenedArrival.impl.preflight
  simp only [hp, bind_ok]
  cases p with
  | Ok x =>
    cases hP : admission m a f with
    | error _ => rw [hP] at hpR; exact hpR.elim
    | ok y =>
      rw [hP] at hpR
      obtain ⟨h1, h2, hext, hsc, hes, hrp⟩ := hpR
      rw [← h1] at hw
      rw [← h2] at hf
      rw [← h1, ← h2] at hwr
      obtain ⟨q, hq, hbad, hgood⟩ := postcopy_from_precopy hw hf hwr hrng hP hext
      refine ⟨q, ?_, fun h => ⟨_, hbad h⟩, fun hb => ?_⟩
      · cases q <;> simp only [hq, withRetry, bind_ok]; rfl
      have hg := hgood hb
      simp only [Bind.bind, Except.bind]
      cases q with
      | Ok _ =>
        cases hpo : Native.postcopy m a f y f.packet.bytes with
        | error _ => rw [hpo] at hg; exact hg.elim
        | ok _ =>
          rw [hpo] at hg
          exact ⟨hg.1, hg.2.1.trans h1, hg.2.2.1.trans hsc, hg.2.2.2.1.trans hes, hg.2.2.2.2.trans hrp⟩
      | Err _ =>
        cases hpo : Native.postcopy m a f y f.packet.bytes with
        | error _ => rw [hpo] at hg; exact hg
        | ok _ => rw [hpo] at hg; exact hg.elim
  | Err e =>
    cases hP : admission m a f <;> simp only [hP, ExRel] at hpR
    exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, fun _ => hpR⟩

theorem preflight_eq_admission (m : Mode) (a : Agreement) (f : Frame) (h : setup a (header m) = none) :
    Native.preflight m a f =
      (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes) := by
  unfold Native.preflight
  rw [precopy_eq_admission m a f h]

/-! ## `AdmittedArrival::plain_image` (no value view before CRC) and `image_len` -/

/-- No-value-view-before-CRC rule: `AdmittedArrival::plain_image` exposes `some x.image` ONLY on
`NativeProfile.Plain`, and unconditionally returns `none` on `Topic`, `Request`, and `Response`. -/
theorem admitted_arrival_plain_image_refines (x : arrival.AdmittedArrival) :
    arrival.AdmittedArrival.impl.plain_image x =
      ok (match x.wire.route_profile with
        | .Plain => some x.image
        | .Topic | .Request | .Response => none) := by
  unfold arrival.AdmittedArrival.impl.plain_image layout.NativeWire.impl.profile
  cases x.wire.route_profile <;> simp [bind_ok]

theorem admitted_arrival_image_len_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ n, arrival.AdmittedArrival.impl.image_len x = ok n ∧ n.val = f.packet.bytes.length :=
  ⟨Slice.len x.image, rfl, by simpa [Slice.length, ← oct_length] using hx.2.2.2⟩

/-! ## End-to-end borrowing pipeline refinement (`Native.borrow`, plain & common gates) -/

theorem assessWithAge_preflight_error {m : Mode} {a : Agreement} {f : Frame} {w : Wait}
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
Plain issuance refines the live loan; `issue_plain` refuses protected profiles (which instead use
`NativeLease::issue_protected`, proved in `UpWireNativeCore.Protected`). -/
theorem borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf w g m f wait created ttl) :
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
    obtain ⟨hw_eq, hf_eq, hw_sa, hf_sa, hscr_spec, _⟩ := hscr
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
        obtain ⟨⟨hbr, himage, harr⟩, _, hsc_true, _, _⟩ := hpre_eq
        rw [← hbr] at hpf
        refine ⟨himage, hsc_true, ?_⟩
        cases m with
        | plain =>
          rw [← himage]
          exact issue_plain_refines adm a f wait created ttl harr
            (by rw [himage, hb]) hpf hsc_true hscr_spec
        | ingress | reply =>
          have hp := harr.2.2.1
          have hn : adm.wire.route_profile ≠ .Plain := by
            intro h
            rw [h] at hp
            cases hp
          simpa only [hsc_true, ↓reduceIte] using issue_protected adm hn

end UpWireNativeCore
