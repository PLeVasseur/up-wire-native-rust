-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Lease

/-!
# `layout::NativeWire::setup`: released-agreement setup precedence

Covers `NativeWire::setup` directly against live `UPProtocol.Spec.Wires.Native.setupFor` (and
`Native.setup` at `Native.NativeProfile.v1`), with zero shadow specs and zero `set_option`
overrides. Recursive placement (`Identity.structured`), declaration flattening (`flatten`), and
released span completeness (`completeFor`) enter as `DeclarationCheck` and `ReleaseCheck` evidence
(`SetupOf`). Also defines the admission result relation `ExRel`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-- The deployment registry evidence agrees with the spec deployment.
When `Registered n` carries an out-of-range identifier outside `0xf000..=0xfffe`, no valid
deployment can select `n`, so `RegistryOf` pairs it with an invalid deployment (`d.valid = false`,
e.g. the singleton `⟨some n.val, []⟩`). -/
def RegistryOf : layout.RegistryState → Rpc.Deployment → Prop
  | .Registered n, d =>
      d.native = some n.val ∧ (d.valid = true ↔ 0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)
  | .Unselected, d => d.valid = true ∧ d.native = none
  | .Invalid, d => d.valid = false

/-- Every `Registered n` (both inside and outside `0xf000..=0xfffe`) realizes the singleton
deployment `⟨some n.val, []⟩`, which is valid iff `0xf000 ≤ n.val ∧ n.val ≤ 0xfffe`. -/
theorem registryOf_singleton (n : U16) : RegistryOf (.Registered n) ⟨some n.val, []⟩ := by
  refine ⟨rfl, ?_⟩
  simp [Rpc.Deployment.valid, Rpc.privateGrammarsConsistent, Rpc.deploymentGrammars]

/-- The released span evidence agrees with the spec release and the checked leaves under live
`Native.completeFor`. -/
def ReleaseOf (p : Native.NativeProfile) : layout.ReleaseCheck → Agreement → Prop
  | .Missing, a => a.release = none
  | .Complete, a => ∃ r, a.release = some r ∧
      ∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs → completeFor p a r fs = true
  | .Inconsistent, a => ∃ r, a.release = some r ∧
      ∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs → completeFor p a r fs = false

/-- A Rust setup request stands for a spec agreement on mode `m` under live `Native.NativeProfile` `p`
with non-wrapping copy-destination bounds (`PathRangeSafe`). -/
def SetupOf (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement) : Prop :=
  p.ceiling = q.ceiling.max_octets.val ∧
    ProfileOf q.route m ∧ LayoutOf q.value_layout.value a ∧
    ((match q.value_layout.agreement with | .Matching => true | .Divergent => false) = true ↔
      a.expected = a.built) ∧
    a.encoding = q.encoding.encoding_id.val ∧ RegistryOf q.encoding.registry a.deployment ∧
    a.path = absPath q.access.path ∧ a.copyService = absService q.access.copy_service ∧
    (match q.access.path with | .Direct _ => True | .PrivateCopy c => c.destination.val + c.capacity.val ≤ U64.max) ∧
    ((match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (a.expected.structured && (flatten [] 0 a.expected.size a.expected.layout).isSome)) ∧
    ReleaseOf p q.value_layout.release a ∧ a.peerGeneration = q.writer.generation.val ∧
    a.requiredHash = q.writer.selector.map (·.val)

/-- Rust admission results agree with spec admission results; errors name the same refusal. -/
def ExRel {α β : Type} (R : α → β → Prop) :
    core.result.Result α layout.NativeWireError → Except Refusal β → Prop
  | .Ok x, .ok y => R x y
  | .Err e, .error why => absRefusal e = some why
  | _, _ => False

@[simp] theorem exrel_ok_pure {α β : Type} (R : α → β → Prop) (x : α) (y : β) :
    ExRel R (.Ok x) (pure y : Except Refusal β) = R x y := rfl
@[simp] theorem exrel_err_throw {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (why : Refusal) :
    ExRel R (.Err e : core.result.Result α _) (throw why : Except Refusal β) = (absRefusal e = some why) := rfl
@[simp] theorem exrel_ok_ok {α β : Type} (R : α → β → Prop) (x : α) (y : β) :
    ExRel R (.Ok x) (Except.ok y : Except Refusal β) = R x y := rfl
@[simp] theorem exrel_err_error {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (why : Refusal) :
    ExRel R (.Err e : core.result.Result α _) (Except.error why : Except Refusal β) =
      (absRefusal e = some why) := rfl
@[simp] theorem exrel_ok_throw {α β : Type} (R : α → β → Prop) (x : α) (why : Refusal) :
    ExRel R (.Ok x) (throw why : Except Refusal β) = False := rfl
@[simp] theorem exrel_err_pure {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (y : β) :
    ExRel R (.Err e : core.result.Result α _) (pure y : Except Refusal β) = False := rfl

@[simp] theorem except_ok_bind {ε α β : Type} (y : α) (f : α → Except ε β) :
    (Except.ok y >>= f : Except ε β) = f y := rfl
@[simp] theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = Except.error e := rfl
@[simp] theorem except_throw_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (throw e >>= f : Except ε β) = throw e := rfl

/-- Unconditional Bool predicate for `identifier_refused`: on a plain route (`h = 0`) the encoding
must be `0` or in `0xf000..=0xfffe`; on a protected route (`h ≠ 0`) the registry must select the
same identifier within `0xf000..=0xfffe`. -/
def identifierRefusedProp (h enc : Nat) (reg : layout.RegistryState) : Bool :=
  if h = 0 then
    !(decide (0xf000 ≤ enc ∧ enc ≤ 0xfffe) || decide (enc = 0))
  else
    match reg with
    | .Registered native =>
        decide (native.val ≠ enc) || !decide (0xf000 ≤ native.val ∧ native.val ≤ 0xfffe)
    | .Unselected | .Invalid => true

/-- Unconditional semantics of `layout.identifier_refused` without any `RegistryOf` premise. -/
theorem identifier_refused_uncond (h : U32) (enc : U16) (reg : layout.RegistryState) :
    layout.identifier_refused h enc reg = ok (identifierRefusedProp h.val enc.val reg) := by
  unfold layout.identifier_refused identifierRefusedProp
  by_cases h0 : h.val = 0
  · have h0' : h = 0#u32 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    simp only [h0', ↓reduceIte, ite_ok, ite_true_else, ite_then_false, ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp [u16_bne_eq]
    omega
  · have h0' : ¬ h = 0#u32 := fun e => h0 (by rw [e]; rfl)
    simp only [h0', h0, ↓reduceIte]
    cases reg with
    | Registered native =>
      simp only [ite_ok, ite_true_else, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp [u16_bne_eq]
    | Unselected => rfl
    | Invalid => rfl

theorem identifier_refused_eq (h : U32) (enc : U16) (reg : layout.RegistryState) (d : Rpc.Deployment)
    (hr : RegistryOf reg d) :
    layout.identifier_refused h enc reg =
      ok (decide ((h.val = 0 ∧ ¬(0xf000 ≤ enc.val ∧ enc.val ≤ 0xfffe ∨ enc.val = 0)) ∨
        (h.val ≠ 0 ∧ (¬d.valid = true ∨ d.native ≠ some enc.val)))) := by
  rw [identifier_refused_uncond]
  congr 1
  unfold identifierRefusedProp
  apply Bool.eq_iff_iff.mpr
  by_cases h0 : h.val = 0
  · simp [h0]
  · cases reg <;> simp only [RegistryOf] at hr
    · obtain ⟨hn, hv⟩ := hr
      simp [h0, hn, hv]
      tauto
    · obtain ⟨hv, hn⟩ := hr; simp [h0, hv, hn]
    · simp [h0, hr]

private theorem structured_implies_pow2 {i : Identity} (hs : i.structured = true) :
    0 < i.alignment ∧ (i.alignment &&& (i.alignment - 1)) = 0 := by
  unfold Identity.structured at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2⟩

/-- Helper for the post-path tail of `setup_refines`, eliminating combinatorial branching so
`setup_refines` proves cleanly well within default heartbeats. -/
private theorem setup_tail_refines (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode)
    (a : Agreement)
    (hwire : WireOf (⟨q.value_layout.value, q.route, q.ceiling, q.encoding.encoding_id, q.access.path,
      q.access.copy_service, q.writer⟩ : layout.NativeWire) m a)
    (hl : LayoutOf q.value_layout.value a)
    (hdecl : (match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (a.expected.structured && (flatten [] 0 a.expected.size a.expected.layout).isSome))
    (hrel : ReleaseOf p q.value_layout.release a) :
    ∃ r,
      (do
        let b5 ← match q.value_layout.declaration with
          | .Flattened => ok false
          | .Rejected => ok true
        if b5 = true then ok (core.result.Result.Err layout.NativeWireError.Layout)
        else
          let b6 ← layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes
          if b6 = true then
            if (hdrU q.route != 0#u32) = true then
              let b7 ← match q.value_layout.release with
                | .Complete => ok true
                | .Missing => ok false
                | .Inconsistent => ok false
              if b7 = true then
                ok (core.result.Result.Ok
                  ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                     extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                     access_path := q.access.path, service := q.access.copy_service,
                     writer := q.writer } : layout.NativeWire))
              else ok (core.result.Result.Err layout.NativeWireError.Spans)
            else
              ok (core.result.Result.Ok
                ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                   extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                   access_path := q.access.path, service := q.access.copy_service,
                   writer := q.writer } : layout.NativeWire))
          else ok (core.result.Result.Err layout.NativeWireError.Layout)) = ok r ∧
      match r with
      | .Ok w =>
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some fs =>
                if headerOf q.route = 0 then none
                else match a.release with
                  | none => some (SetupIssue.mk a.route a.expected.typeID .spans)
                  | some rel =>
                    if completeFor p a rel fs = true then none
                    else some (SetupIssue.mk a.route a.expected.typeID .spans)) = none ∧
          WireOf w m a ∧ w.writer = q.writer ∧ w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue,
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some fs =>
                if headerOf q.route = 0 then none
                else match a.release with
                  | none => some (SetupIssue.mk a.route a.expected.typeID .spans)
                  | some rel =>
                    if completeFor p a rel fs = true then none
                    else some (SetupIssue.mk a.route a.expected.typeID .spans)) = some issue ∧
          absCause e = some issue.cause := by
  have hU : (hdrU q.route != 0#u32) = decide (headerOf q.route ≠ 0) := by cases q.route <;> rfl
  cases hd : q.value_layout.declaration
  · -- Flattened
    rw [hd] at hdecl
    have hboth : a.expected.structured = true ∧ (flatten [] 0 a.expected.size a.expected.layout).isSome = true := by
      have := hdecl.symm; simp only [Bool.and_eq_true] at this; exact this
    obtain ⟨hstr, hfl_some⟩ := hboth
    obtain ⟨fs, hfl⟩ := Option.isSome_iff_exists.mp hfl_some
    obtain ⟨hpos, hpow⟩ := structured_implies_pow2 hstr
    have hpow_u : layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes = ok true := by
      rw [is_power_of_two_u32_eq, ← hl.2]
      simp [hpos, hpow]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hpow_u, hU, hstr, hfl]
    by_cases h0 : headerOf q.route = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, hwire, rfl, rfl⟩
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      cases hr : q.value_layout.release
      · rw [hr] at hrel
        obtain ⟨rel, hrel_eq, hcomp⟩ := hrel
        simp only [bind_ok, ↓reduceIte, hrel_eq, hcomp fs hfl]
        exact ⟨_, rfl, rfl, hwire, rfl, rfl⟩
      · rw [hr] at hrel
        simp only [ReleaseOf] at hrel
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hrel]
        exact ⟨_, rfl, _, rfl, rfl⟩
      · rw [hr] at hrel
        obtain ⟨rel, hrel_eq, hcomp⟩ := hrel
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hrel_eq, hcomp fs hfl]
        exact ⟨_, rfl, _, rfl, rfl⟩
  · -- Rejected
    rw [hd] at hdecl
    simp only [bind_ok, ↓reduceIte]
    refine ⟨.Err .Layout, rfl, ?_⟩
    cases hstr : a.expected.structured
    · exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp, rfl⟩
    · simp only [hstr, Bool.true_and] at hdecl
      have hfl : flatten [] 0 a.expected.size a.expected.layout = none := by
        cases hf : flatten [] 0 a.expected.size a.expected.layout with
        | none => rfl
        | some _ => simp [hf] at hdecl
      exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp [hfl], rfl⟩

/-- Setup under any live `Native.NativeProfile` `p`, and against `Native.setup` when `p = .v1`.
Every `Err e` names the exact `SetupIssue` returned by live `Native.setupFor` / `Native.setup`. -/
theorem setup_refines (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement)
    (hs : SetupOf p q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setupFor p a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue, setupFor p a (header m) = some issue ∧ absCause e = some issue.cause := by
  obtain ⟨hc, hp, hl, hag, henc, hreg, hpath, hsvc, hprng, hdecl, hrel, hgen, hsel⟩ := hs
  have hh := header_of_profile hp
  obtain ⟨e, he, ho⟩ := outer_extent q.route q.value_layout.value
  have hx : extent a (headerOf q.route) = e.outer_bytes.val := by rw [extent_of_layout hl, ho]
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have helig : view.AccessPath.impl.is_eligible q.access.path q.value_layout.value (hdrU q.route)
      q.access.copy_service = ok (eligiblePath a (headerOf q.route)) := by
    match hq : q.access.path with
    | .Direct d =>
      rw [hq] at hpath
      have h := access_is_eligible_refines (.Direct d) q.value_layout.value (hdrU q.route)
        q.access.copy_service a hl hpath hsvc
      rw [hdrU_val] at h
      simpa using h
    | .PrivateCopy c =>
      rw [hq] at hpath hprng
      have h := access_is_eligible_refines (.PrivateCopy c) q.value_layout.value (hdrU q.route)
        q.access.copy_service a hl hpath hsvc
      rw [hdrU_val] at h
      rw [h]; dsimp only; rw [decide_eq_true hprng, Bool.and_true]
  have hid := identifier_refused_eq (hdrU q.route) q.encoding.encoding_id q.encoding.registry a.deployment hreg
  rw [hdrU_val] at hid
  have hsupS : supportedHeader (headerOf q.route) = true := by cases q.route <;> rfl
  have hwire : WireOf (⟨q.value_layout.value, q.route, q.ceiling, q.encoding.encoding_id, q.access.path,
      q.access.copy_service, q.writer⟩ : layout.NativeWire) m a :=
    ⟨hp, hl, henc, hpath, hsvc, hgen, hsel⟩
  rw [hh]
  unfold layout.NativeWire.impl.setup setupFor
  simp only [header_len_eq, bind_ok, he, lift, hsup, hsupS, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, layout.NativeLayout.impl.alignment, hid, exceeds_ceiling_eq, helig, hl.2, henc, hx,
    hc, gt_iff_lt]
  -- Gate 1: agreement and nonzero alignment
  cases hagr : q.value_layout.agreement
  · -- Matching
    rw [hagr] at hag
    have heq_ab : a.built = a.expected := (hag.mp rfl).symm
    simp only [bind_ok, ↓reduceIte, heq_ab, ne_eq, not_true_eq_false, false_or]
    by_cases hal0 : q.value_layout.value.alignment_bytes.val = 0
    · have hal0' : q.value_layout.value.alignment_bytes = 0#u32 :=
        UScalar.eq_of_val_eq (by rw [hal0]; rfl)
      simp only [hal0', ↓reduceIte]
      exact ⟨_, rfl, _, rfl, rfl⟩
    · have hal0' : ¬ q.value_layout.value.alignment_bytes = 0#u32 :=
        fun h => hal0 (by rw [h]; rfl)
      simp only [hal0', hal0, ↓reduceIte]
      -- Gate 2: identifier
      by_cases hI : (headerOf q.route = 0 ∧ ¬(61440 ≤ q.encoding.encoding_id.val ∧
          q.encoding.encoding_id.val ≤ 65534 ∨ q.encoding.encoding_id.val = 0)) ∨
          (headerOf q.route ≠ 0 ∧ (¬a.deployment.valid = true ∨
            a.deployment.native ≠ some q.encoding.encoding_id.val))
      · simp only [hI, decide_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl⟩
      · simp only [hI, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Gate 3: extent (protected only) and Gate 4: path
        by_cases h0 : headerOf q.route = 0
        · have h0' : (hdrU q.route != 0#u32) = false := by
            cases hr : q.route <;> simp_all [headerOf, hdrU]
          simp only [h0', h0, not_true_eq_false, false_and, Bool.false_eq_true, ↓reduceIte]
          cases hel : eligiblePath a 0
          · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
            exact ⟨_, rfl, _, rfl, rfl⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have htail := setup_tail_refines p q m a hwire hl hdecl hrel
            simp only [h0', h0, Bool.false_eq_true, ↓reduceIte] at htail
            exact htail
        · have h0' : (hdrU q.route != 0#u32) = true := by
            cases hr : q.route <;> simp_all [headerOf, hdrU]
          simp only [h0', h0, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hext : q.ceiling.max_octets.val < e.outer_bytes.val
          · simp only [hext, decide_true, ↓reduceIte]
            exact ⟨_, rfl, _, rfl, rfl⟩
          · simp only [hext, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hel : eligiblePath a (headerOf q.route)
            · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
              exact ⟨_, rfl, _, rfl, rfl⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have htail := setup_tail_refines p q m a hwire hl hdecl hrel
              simp only [h0', h0, ↓reduceIte] at htail
              exact htail
  · -- Divergent
    rw [hagr] at hag
    have hne : a.expected ≠ a.built := by simpa using hag
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.Err .Layout, rfl, ⟨a.route, a.expected.typeID, .layout⟩, by simp [hne], rfl⟩

/-- At the live v1 profile `Native.NativeProfile.v1`, `setupFor .v1` is definitionally `Native.setup`. -/
theorem setup_refines_v1 (q : layout.WireSetup) (m : Mode) (a : Agreement)
    (hs : SetupOf .v1 q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setup a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue, setup a (header m) = some issue ∧ absCause e = some issue.cause :=
  setup_refines .v1 q m a hs

/-- Every protected route that passed live `Native.setupFor` under `p` has its Value extent within
`p.ceiling`. -/
theorem extent_le_of_setupFor (p : Native.NativeProfile) (a : Agreement) (h : Nat) (h0 : h ≠ 0)
    (hs : setupFor p a h = none) : extent a h ≤ p.ceiling := by
  by_contra hc
  have hc' : p.ceiling < extent a h := by omega
  unfold setupFor at hs
  simp only [h0, hc', ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hs
  split_ifs at hs

/-- Unconditionally (without any `RegistryOf` or `SetupOf` premise), a protected setup request
whose layout agreement and alignment pass and whose `Registered n` selection lies outside
`0xf000..=0xfffe` fails closed with `NativeWireError.Identifier`, preceding `Extent`, `Path`,
declaration and `Spans` checks. -/
theorem protected_setup_out_of_range_identifier (q : layout.WireSetup) (n : U16)
    (hprot : headerOf q.route ≠ 0)
    (hagr : q.value_layout.agreement = .Matching)
    (hal : q.value_layout.value.alignment_bytes.val ≠ 0)
    (hreg : q.encoding.registry = .Registered n)
    (hout : ¬(0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)) :
    layout.NativeWire.impl.setup q = ok (.Err .Identifier) := by
  obtain ⟨e, he, _⟩ := outer_extent q.route q.value_layout.value
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have hid := identifier_refused_uncond (hdrU q.route) q.encoding.encoding_id q.encoding.registry
  rw [hdrU_val] at hid
  have hidT : layout.identifier_refused (hdrU q.route) q.encoding.encoding_id q.encoding.registry = ok true := by
    rw [hid, hreg]
    simp [identifierRefusedProp, hprot, hout]
  have hal0 : ¬ q.value_layout.value.alignment_bytes = 0#u32 := fun h => hal (by rw [h]; rfl)
  unfold layout.NativeWire.impl.setup
  simp only [header_len_eq, bind_ok, he, lift, hsup, ↓reduceIte, hagr,
    layout.NativeLayout.impl.alignment, hal0, hidT]

/-- Unconditionally (without any `RegistryOf` or `SetupOf` premise), every protected setup that
succeeds returns a wire whose encoding identifier lies in `0xf000..=0xfffe`, equals
`q.encoding.encoding_id`, and is selected by `q.encoding.registry = .Registered w.encoding_raw`. -/
theorem protected_setup_ok_private_range (q : layout.WireSetup) (w : layout.NativeWire)
    (hprot : headerOf q.route ≠ 0)
    (hok : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    0xf000 ≤ w.encoding_raw.val ∧ w.encoding_raw.val ≤ 0xfffe ∧
      w.encoding_raw = q.encoding.encoding_id ∧
      q.encoding.registry = .Registered w.encoding_raw := by
  obtain ⟨e, he, _⟩ := outer_extent q.route q.value_layout.value
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have hne0 : (hdrU q.route != 0#u32) = true := by
    cases hr : q.route <;> simp_all [headerOf, hdrU]
  have hid := identifier_refused_uncond (hdrU q.route) q.encoding.encoding_id q.encoding.registry
  rw [hdrU_val] at hid
  unfold layout.NativeWire.impl.setup at hok
  simp only [header_len_eq, bind_ok, he, lift, hsup, ↓reduceIte,
    layout.NativeLayout.impl.alignment, hid, hne0, exceeds_ceiling_eq] at hok
  cases hagr : q.value_layout.agreement with
  | Divergent => simp [hagr] at hok
  | Matching =>
    simp only [hagr, bind_ok, ↓reduceIte] at hok
    by_cases hal : q.value_layout.value.alignment_bytes = 0#u32
    · simp [hal] at hok
    · simp only [hal, ↓reduceIte] at hok
      cases href : identifierRefusedProp (headerOf q.route) q.encoding.encoding_id.val q.encoding.registry with
      | true => simp [href] at hok
      | false =>
        simp only [href, Bool.false_eq_true, ↓reduceIte] at hok
        have hw_eq : w.encoding_raw = q.encoding.encoding_id := by
          cases hex : decide (q.ceiling.max_octets.val < e.outer_bytes.val) with
          | true => simp [hex] at hok
          | false =>
            simp only [hex, Bool.false_eq_true, ↓reduceIte] at hok
            cases hp : view.AccessPath.impl.is_eligible q.access.path q.value_layout.value
                (hdrU q.route) q.access.copy_service with
            | ret elig =>
              simp only [hp, bind_ok] at hok
              cases elig with
              | false => simp at hok
              | true =>
                simp only [↓reduceIte] at hok
                cases hd : q.value_layout.declaration with
                | Rejected => simp [hd] at hok
                | Flattened =>
                  simp only [hd, bind_ok, Bool.false_eq_true, ↓reduceIte] at hok
                  rw [is_power_of_two_u32_eq] at hok
                  simp only [bind_ok] at hok
                  by_cases hpw : 0 < q.value_layout.value.alignment_bytes.val ∧
                      (q.value_layout.value.alignment_bytes.val &&&
                        (q.value_layout.value.alignment_bytes.val - 1)) = 0
                  · simp only [hpw.1, hpw.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hok
                    cases hr : q.value_layout.release with
                    | Missing => simp [hr] at hok
                    | Inconsistent => simp [hr] at hok
                    | Complete =>
                      simp only [hr, bind_ok, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hok
                      subst hok; rfl
                  · simp [hpw] at hok
            | vis _ _ => simp [hp] at hok
            | div => simp [hp] at hok
        unfold identifierRefusedProp at href
        simp only [hprot, ↓reduceIte] at href
        cases hreg : q.encoding.registry with
        | Unselected => simp [hreg] at href
        | Invalid => simp [hreg] at href
        | Registered native =>
          simp only [hreg, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
            decide_eq_true_eq, not_not] at href
          obtain ⟨hval_eq, hlo, hhi⟩ := href
          have hnat_eq : native = w.encoding_raw := by
            rw [hw_eq]; exact UScalar.eq_of_val_eq hval_eq
          refine ⟨?_, ?_, hw_eq, ?_⟩
          · rw [← hnat_eq]; exact hlo
          · rw [← hnat_eq]; exact hhi
          · rw [hnat_eq]

end UpWireNativeCore
