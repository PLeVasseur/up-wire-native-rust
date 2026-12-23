-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Lease

/-!
# `layout::NativeWire::setup`: released-agreement setup precedence

Covers `NativeWire::setup` against the generic `setupFor` and, at the
v1 profile, the pinned `Native.setup`. Recursive declaration flattening and released
span completeness enter as the `DeclarationCheck` and `ReleaseCheck` evidence of the build-time
layout derive (`SetupOf`). Also defines the admission result relation `ExRel`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- The deployment registry evidence agrees with the spec deployment.
When `Registered n` carries an out-of-range identifier outside `0xf000..=0xfffe`, no valid
deployment can select `n`, so `RegistryOf` pairs it with an invalid deployment (`d.valid = false`,
e.g. the singleton `⟨some n.val, []⟩`) rather than excluding impossible registration claims with an
uninhabited `d.valid = true` premise. -/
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

/-- The released span evidence agrees with the spec release and the checked leaves. -/
def ReleaseOf (p : DeploymentProfile) : layout.ReleaseCheck → Agreement → Prop
  | .Missing, a => a.release = none
  | .Complete, a => ∃ r, a.release = some r ∧
      ∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs → completeFor p a r fs = true
  | .Inconsistent, a => ∃ r, a.release = some r ∧
      ∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs → completeFor p a r fs = false

/-- A Rust setup request stands for a spec agreement on mode `m` under deployment profile `p`. -/
def SetupOf (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement) : Prop :=
  p.ceiling = q.ceiling.max_octets.val ∧
    ProfileOf q.route m ∧ LayoutOf q.value_layout.value a ∧
    ((match q.value_layout.agreement with | .Matching => true | .Divergent => false) = true ↔
      a.expected = a.built) ∧
    a.encoding = q.encoding.encoding_id.val ∧ RegistryOf q.encoding.registry a.deployment ∧
    a.path = absPath q.access.path ∧ a.copyService = absService q.access.copy_service ∧
    ((match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (flatten [] 0 a.expected.size a.expected.layout).isSome) ∧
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
    simp only [h0', h0, ↓reduceIte, ite_ok, ite_true_else, ite_then_false, ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp [u16_eq_iff, u16_bne_eq]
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

set_option maxHeartbeats 4000000 in
theorem setup_refines (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement) (hs : SetupOf p q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setupFor p a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue, setupFor p a (header m) = some issue ∧ absCause e = some issue.cause := by
  obtain ⟨hc, hp, hl, hag, henc, hreg, hpath, hsvc, hdecl, hrel, hgen, hsel⟩ := hs
  have hh := header_of_profile hp
  obtain ⟨e, he, ho⟩ := outer_extent q.route q.value_layout.value
  have hx : extent a (headerOf q.route) = e.outer_bytes.val := by rw [extent_of_layout hl, ho]
  have hsup : profile.NativeProfile.impl.is_supported_header (UScalar.cast UScalarTy.U64 (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq]; cases q.route <;> rfl
  have helig := access_is_eligible_refines q.access.path q.value_layout.value (hdrU q.route) q.access.copy_service a hl hpath hsvc
  rw [hdrU_val] at helig
  have hid := identifier_refused_eq (hdrU q.route) q.encoding.encoding_id q.encoding.registry a.deployment hreg
  rw [hdrU_val] at hid
  have hsupS : supportedHeader (headerOf q.route) = true := by cases q.route <;> rfl
  have hwire : WireOf (⟨q.value_layout.value, q.route, q.ceiling, q.encoding.encoding_id, q.access.path,
      q.access.copy_service, q.writer⟩ : layout.NativeWire) m a :=
    ⟨hp, hl, henc, hpath, hsvc, hgen, hsel⟩
  rw [hh]
  have hU : (hdrU q.route != 0#u32) = decide (headerOf q.route ≠ 0) := by cases q.route <;> rfl
  have hal0 : (q.value_layout.value.alignment_bytes = 0#u32) = (q.value_layout.value.alignment_bytes.val = 0) := by
    simp [u32_eq_iff]
  unfold layout.NativeWire.impl.setup
  simp only [header_len_eq, bind_ok, he, lift, hsup, ↓reduceIte, layout.NativeLayout.impl.alignment, hid,
    exceeds_ceiling_eq, helig, hU, hal0, decide_eq_true_eq]
  have hA := hl.2
  clear helig hid hsup he hU hal0 hpath hsvc hgen hsel hreg hp
  have hSdef : setupFor p a (headerOf q.route) = setupFor p a (headerOf q.route) := rfl
  conv at hSdef => rhs; unfold setupFor
  simp only [hsupS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl.2, henc, hx, hc, gt_iff_lt] at hSdef
  rw [hSdef]
  set I := (headerOf q.route = 0 ∧ ¬(61440 ≤ q.encoding.encoding_id.val ∧ q.encoding.encoding_id.val ≤ 65534 ∨
    q.encoding.encoding_id.val = 0) ∨ headerOf q.route ≠ 0 ∧ (¬a.deployment.valid = true ∨
    a.deployment.native ≠ some q.encoding.encoding_id.val)) with hI
  cases hagr : q.value_layout.agreement <;> simp only [hagr] at hag
  case Divergent =>
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    refine ⟨_, rfl, ?_⟩
    clear hI hSdef
    have hne : a.expected ≠ a.built := by simpa using hag
    simp [hne, absCause]
  clear hx ho hsupS hA hh henc hl
  cases hd : q.value_layout.declaration <;> simp only [hd] at hdecl
  case Rejected =>
    have hf : flatten [] 0 a.expected.size a.expected.layout = none := by
      cases hf : flatten [] 0 a.expected.size a.expected.layout with
      | none => rfl
      | some x => simp [hf] at hdecl
    clear hrel
    simp only [hf] at hSdef ⊢
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    (try split_ifs at hSdef ⊢) <;>
      (first
          | exact ⟨_, rfl, _, rfl, rfl⟩
          | exact ⟨_, rfl, rfl, hwire, rfl, rfl⟩
          | (refine ⟨_, rfl, ?_⟩; all_goals (clear hI hSdef hwire; simp_all [absCause, -not_lt, -Nat.not_lt]); done))
  case Flattened =>
    obtain ⟨fs, hf⟩ := Option.isSome_iff_exists.mp hdecl.symm
    clear hdecl
    simp only [hf] at hSdef ⊢
    cases hr : q.value_layout.release <;> simp only [hr, ReleaseOf] at hrel <;>
    (try (obtain ⟨r, hr1, hr2⟩ := hrel; have hr3 := hr2 _ hf; clear hr2;
          simp only [hr1, hr3] at hSdef ⊢)) <;>
    (try simp only [hrel] at hSdef ⊢) <;>
    (try simp only [bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]) <;>
    (try split_ifs at hSdef ⊢) <;>
      (first
          | exact ⟨_, rfl, _, rfl, rfl⟩
          | exact ⟨_, rfl, rfl, hwire, rfl, rfl⟩
          | (refine ⟨_, rfl, ?_⟩; all_goals (clear hI hSdef hwire; simp_all [absCause, -not_lt, -Nat.not_lt]); done))

/-- At the v1 profile the same result is the pinned `Native.setup`. -/
theorem setup_refines_v1 (q : layout.WireSetup) (m : Mode) (a : Agreement)
    (hs : SetupOf .v1 q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setup a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue, setup a (header m) = some issue ∧ absCause e = some issue.cause := by
  simpa only [setupFor_v1] using setup_refines .v1 q m a hs

/-- Every protected route that passed setup under `p` has its Value extent within the ceiling. -/
theorem extent_le_of_setupFor (p : DeploymentProfile) (a : Agreement) (h : Nat) (h0 : h ≠ 0)
    (hs : setupFor p a h = none) : extent a h ≤ p.ceiling := by
  by_contra hc
  have hc' : p.ceiling < extent a h := by omega
  unfold setupFor at hs
  simp only [h0, hc', gt_iff_lt, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hs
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
  have hsup : profile.NativeProfile.impl.is_supported_header (UScalar.cast UScalarTy.U64 (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq]; cases q.route <;> rfl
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
  have hsup : profile.NativeProfile.impl.is_supported_header (UScalar.cast UScalarTy.U64 (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq]; cases q.route <;> rfl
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
          cases hex : decide (e.outer_bytes.val > q.ceiling.max_octets.val) with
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
                  cases hr : q.value_layout.release with
                  | Missing => simp [hr] at hok
                  | Inconsistent => simp [hr] at hok
                  | Complete =>
                    simp only [hr, bind_ok, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hok
                    subst hok; rfl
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
