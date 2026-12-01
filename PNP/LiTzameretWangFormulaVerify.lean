/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Algebra.Field.ZMod
import PNP.LiTzameretWangEABPBridge

/-!
# Li–Tzameret–Wang Non-Commutative Formula Zero Verification in `EF`

Completes the polynomial-size Extended Frege (`EF`) zero-verification bridge from an arbitrary
formally-zero non-commutative formula `F : NCFormula (ZMod 2) n` to `efIff (varAt w_F) (varAt w0)`:
1. **`efVertexDP` & `efAllVertexDPLoop`** combine `efAllLayersZeroLoop`, `efLineA`, `efTailShift`,
   and `efLineB` from `PNP.LiTzameretWangEABPBridge` to derive the vertex DP recurrence
   `z[v] ↔ (s₀[v] ⊕ linDot[v]) ⊕ gmEpsDiff[v]` for every vertex `v < ltwVerts F`, together with
   `efZZeroEqOne` (`z[0] ↔ w1`) and `efVertexPosDP` (`0 < v → z[v] ↔ linDot[v] ⊕ gmEpsDiff[v]`).
2. **`efAccGridEq` & `efEmbedBridge`** equate `z[V - 1]` with `accSum.out` via `accGrid` and prove
   structurally along `EABPEmbed (ltwEABP F) G off hOff` that
   `z[off + ltwVerts G - 1] ↔ z[off] ∧ w_G`, yielding the root identity `cf.outWire ↔ st.accSum.out`.
3. **`circNCFormulaZeroVerify` & `efVerifyNCFormulaZero`** verify every homogeneous slice
   `ltwToHomogSlice F k` (`k < ltwVerts F`) via `RazShpilkaBuildCert` in
   `O((n + 1) * (F.size + 1) ^ 5)` circuit gates and `EF` proof steps/symbols to prove
   `F.evalFormal = 0 → efIff (varAt w_F) (varAt w0)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LiTzameretWang

open scoped BigOperators
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PigeonholeTreeResolution
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedAndSubstitutionFrege
open PNP.ExtendedResAndPR
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.ProofComplexityGenerators

section FormulaVerify

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Uniform Bridge Bounds and Schema Helpers -/

private lemma fvSum2_mul_le {a b T K : Nat} (h : a + b ≤ T) :
    a * K + b * K ≤ T * K := by
  calc a * K + b * K = (a + b) * K := (Nat.add_mul a b K).symm
    _ ≤ T * K := Nat.mul_le_mul_right K h

private lemma fvSum3_mul_le {a b c T K : Nat} (h : a + b + c ≤ T) :
    a * K + (b * K + c * K) ≤ T * K := by
  calc a * K + (b * K + c * K) = (a + b + c) * K := by ring
    _ ≤ T * K := Nat.mul_le_mul_right K h

private lemma fvSum4_mul_le {a b c d T K : Nat} (h : a + b + c + d ≤ T) :
    a * K + (b * K + (c * K + d * K)) ≤ T * K := by
  calc a * K + (b * K + (c * K + d * K)) = (a + b + c + d) * K := by ring
    _ ≤ T * K := Nat.mul_le_mul_right K h

private lemma fvMulCombine_le {fs gs a1 a2 U0 U K : Nat}
    (hU : U = U0 * K) (hTail : a1 + a2 ≤ U0) :
    fs * U + (a1 * K + (gs * U + a2 * K)) ≤ (fs + gs + 1) * U := by
  subst hU
  calc fs * (U0 * K) + (a1 * K + (gs * (U0 * K) + a2 * K))
      = (fs + gs) * (U0 * K) + (a1 + a2) * K := by ring
    _ ≤ (fs + gs) * (U0 * K) + U0 * K :=
        Nat.add_le_add_left (Nat.mul_le_mul_right K hTail) _
    _ = (fs + gs + 1) * (U0 * K) := by ring

private lemma fvAddCombine_le {fs gs a1 a2 a3 U0 U K : Nat}
    (hU : U = U0 * K) (hTail : a1 + a2 + a3 ≤ U0) :
    a1 * K + (fs * U + (a2 * K + (gs * U + a3 * K))) ≤ (fs + gs + 1) * U := by
  subst hU
  calc a1 * K + (fs * (U0 * K) + (a2 * K + (gs * (U0 * K) + a3 * K)))
      = (fs + gs) * (U0 * K) + (a1 + a2 + a3) * K := by ring
    _ ≤ (fs + gs) * (U0 * K) + U0 * K :=
        Nat.add_le_add_left (Nat.mul_le_mul_right K hTail) _
    _ = (fs + gs + 1) * (U0 * K) := by ring

private lemma fvBound2_le {a0 a1 a2 d1 d2 B1 B2 T : Nat}
    (h2 : a2 ≤ a1 + d2) (h1 : a1 ≤ a0 + d1) (hd1 : d1 ≤ B1) (hd2 : d2 ≤ B2)
    (hm : B1 + B2 ≤ T) : a2 ≤ a0 + T := by omega

private lemma fvBound3_le {a0 a1 a2 a3 d1 d2 d3 B1 B2 B3 T : Nat}
    (h3 : a3 ≤ a2 + d3) (h2 : a2 ≤ a1 + d2) (h1 : a1 ≤ a0 + d1)
    (hd1 : d1 ≤ B1) (hd2 : d2 ≤ B2) (hd3 : d3 ≤ B3)
    (hm : B1 + B2 + B3 ≤ T) : a3 ≤ a0 + T := by omega

private lemma fvBound4_le {a0 a1 a2 a3 a4 d1 d2 d3 d4 B1 B2 B3 B4 T : Nat}
    (h4 : a4 ≤ a3 + d4) (h3 : a3 ≤ a2 + d3) (h2 : a2 ≤ a1 + d2) (h1 : a1 ≤ a0 + d1)
    (hd1 : d1 ≤ B1) (hd2 : d2 ≤ B2) (hd3 : d3 ≤ B3) (hd4 : d4 ≤ B4)
    (hm : B1 + B2 + B3 + B4 ≤ T) : a4 ≤ a0 + T := by omega

private lemma fvBound6_le {a0 a1 a2 a3 a4 a5 a6 d1 d2 d3 d4 d5 d6 B1 B2 B3 B4 B5 B6 T : Nat}
    (h6 : a6 ≤ a5 + d6) (h5 : a5 ≤ a4 + d5) (h4 : a4 ≤ a3 + d4)
    (h3 : a3 ≤ a2 + d3) (h2 : a2 ≤ a1 + d2) (h1 : a1 ≤ a0 + d1)
    (hd1 : d1 ≤ B1) (hd2 : d2 ≤ B2) (hd3 : d3 ≤ B3)
    (hd4 : d4 ≤ B4) (hd5 : d5 ≤ B5) (hd6 : d6 ≤ B6)
    (hm : B1 + B2 + B3 + B4 + B5 + B6 ≤ T) : a6 ≤ a0 + T := by omega

private noncomputable def fvClosedSchema (A : PForm)
    (hsem : ∀ ρ : Nat → Bool, A.eval ρ = true) : FDeriv [] A :=
  fDeriv_complete (fun ρ _ => hsem ρ)

private def fv0 : PForm := .var 0
private def fv1 : PForm := .var 1

private noncomputable def fvSchAndTopRight :
    FDeriv [] ((fv0.iff .top).imp ((fv1.and fv0).iff fv1)) :=
  fvClosedSchema _ fun ρ => by
    simp only [fv0, fv1, PForm.eval_iff, PForm.eval_and, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private lemma ex_fvSch_bound :
    ∃ s m : Nat, fderivStepsCount fvSchAndTopRight + 3 ≤ s ∧
      fderivMaxFormSize fvSchAndTopRight + 1 ≤ m :=
  ⟨_, _, le_rfl, le_rfl⟩

/-- Uniform step bound for `LiTzameretWangFormulaVerify`, extending `cLtwStep`. -/
noncomputable def cLtwBridgeStep : Nat :=
  cLtwStep + Classical.choose ex_fvSch_bound

/-- Uniform symbol bound (`M = 41`) for `LiTzameretWangFormulaVerify`, extending `cLtwSymM 41`. -/
noncomputable def cLtwBridgeSym : Nat :=
  cLtwSymM 41 +
    16 * (Classical.choose ex_fvSch_bound *
      Classical.choose (Classical.choose_spec ex_fvSch_bound) * 41)

/-- Monotonicity `cLtwStep ≤ cLtwBridgeStep`. -/
theorem cLtwStep_le_bridge : cLtwStep ≤ cLtwBridgeStep :=
  Nat.le_add_right _ _

/-- Monotonicity `cLtwSymM 41 ≤ cLtwBridgeSym`. -/
theorem cLtwSym_le_bridge : cLtwSymM 41 ≤ cLtwBridgeSym :=
  Nat.le_add_right _ _

/-- Lift a scaled `EqvRes` bound to `cLtwBridgeStep`/`cLtwBridgeSym`. -/
noncomputable def EqvRes.toBridge {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    {k : Nat} (r : EqvRes ctx φ (k * cLtwStep) (k * cLtwSymM 41)) :
    EqvRes ctx φ (k * cLtwBridgeStep) (k * cLtwBridgeSym) :=
  r.widen (Nat.mul_le_mul_left k cLtwStep_le_bridge) (Nat.mul_le_mul_left k cLtwSym_le_bridge)

/-- Lift a unit `EqvRes` bound to `cLtwBridgeStep`/`cLtwBridgeSym`. -/
noncomputable def EqvRes.toBridge1 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (r : EqvRes ctx φ cLtwStep (cLtwSymM 41)) :
    EqvRes ctx φ cLtwBridgeStep cLtwBridgeSym :=
  r.widen cLtwStep_le_bridge cLtwSym_le_bridge

private lemma fvSchStep_le : fderivStepsCount fvSchAndTopRight + 1 ≤ cLtwBridgeStep := by
  have hs := (Classical.choose_spec (Classical.choose_spec ex_fvSch_bound)).1
  have h1 : fderivStepsCount fvSchAndTopRight + 1 ≤ Classical.choose ex_fvSch_bound := by omega
  dsimp only [cLtwBridgeStep]
  exact le_trans h1 (Nat.le_add_left _ _)

private lemma fvSchSym_le :
    (fderivStepsCount fvSchAndTopRight + 1) * fderivMaxFormSize fvSchAndTopRight * 1 ≤
      cLtwBridgeSym := by
  have hs := (Classical.choose_spec (Classical.choose_spec ex_fvSch_bound)).1
  have hm := (Classical.choose_spec (Classical.choose_spec ex_fvSch_bound)).2
  have hS : fderivStepsCount fvSchAndTopRight + 1 ≤ Classical.choose ex_fvSch_bound := by omega
  have hM : fderivMaxFormSize fvSchAndTopRight ≤
      Classical.choose (Classical.choose_spec ex_fvSch_bound) := by omega
  have hSM : (fderivStepsCount fvSchAndTopRight + 1) * fderivMaxFormSize fvSchAndTopRight * 1 ≤
      Classical.choose ex_fvSch_bound *
        Classical.choose (Classical.choose_spec ex_fvSch_bound) * 41 := by
    rw [Nat.mul_one]
    exact le_trans (Nat.mul_le_mul hS hM) (Nat.le_mul_of_pos_right _ (by decide))
  have h16 : Classical.choose ex_fvSch_bound *
        Classical.choose (Classical.choose_spec ex_fvSch_bound) * 41 ≤
      16 * (Classical.choose ex_fvSch_bound *
        Classical.choose (Classical.choose_spec ex_fvSch_bound) * 41) :=
    Nat.le_mul_of_pos_left _ (by decide)
  dsimp only [cLtwBridgeSym]
  exact le_trans hSM (le_trans h16 (Nat.le_add_left _ _))

/-- Derive `(varAt a ∧ varAt w1) ↔ varAt a` inside `EF` (`WireCtx`). -/
noncomputable def efFormAndConst1Right_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1) (a : Nat) :
    EqvRes ctx (efIff (efAnd (varAt a) (varAt w1)) (varAt a)) cLtwBridgeStep cLtwBridgeSym :=
  let rU1 := efUnfoldGate ctx gw1
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt w1
    | _ => varAt a
  have hσ : ∀ v, (σ v).formSize ≤ 1 := fun v => by
    rcases v with _ | _ <;> simp [σ]
  let rOut := efApply1 rU1.out.b fvSchAndTopRight σ rU1.hasTarget
  let ctxOut : WireCtx hyps oldDefs c :=
    { rU1.out with
      b := rOut.builder
      gateOk := fun j hj => rOut.preserve (rU1.out.gateOk j hj) }
  let wOut : WirePushed ctx (efIff (efAnd (varAt a) (varAt w1)) (varAt a)) :=
    { out := ctxOut
      idx := rOut.idx
      hasTarget := by simpa [ctxOut, σ, fv0, fv1, pformToFrege, efAnd, efIff] using rOut.hasTarget
      preserve := fun h => rOut.preserve (rU1.preserve h)
      stepDelta := cLtwBridgeStep
      symDelta := cLtwBridgeSym
      stepsBound := by
        have h1 : rU1.out.b.steps.length ≤ ctx.b.steps.length + rU1.stepDelta := rU1.stepsBound
        have h1d : rU1.stepDelta = 0 := (efUnfoldGate_deltas ctx gw1).1
        have h2 : rOut.builder.steps.length ≤ rU1.out.b.steps.length + rOut.stepDelta :=
          rOut.stepsBound
        have h2d : rOut.stepDelta ≤ fderivStepsCount fvSchAndTopRight + 1 :=
          efApply1_stepDelta_le rU1.out.b fvSchAndTopRight σ rU1.hasTarget
        have hB : rOut.stepDelta ≤ cLtwBridgeStep := le_trans h2d fvSchStep_le
        change rOut.builder.steps.length ≤ ctx.b.steps.length + cLtwBridgeStep
        rw [h1d, Nat.add_zero] at h1
        exact le_trans h2 (Nat.add_le_add h1 hB)
      symBound := by
        have h1 : efLinesSymbolSum rU1.out.b.lines ≤
            efLinesSymbolSum ctx.b.lines + rU1.symDelta := rU1.symBound
        have h1d : rU1.symDelta = 0 := (efUnfoldGate_deltas ctx gw1).2
        have h2 : efLinesSymbolSum rOut.builder.lines ≤
            efLinesSymbolSum rU1.out.b.lines + rOut.symDelta := rOut.symBound
        have h2d : rOut.symDelta ≤
            (fderivStepsCount fvSchAndTopRight + 1) * fderivMaxFormSize fvSchAndTopRight * 1 :=
          efApply1_symDelta_le rU1.out.b fvSchAndTopRight σ 1 le_rfl hσ rU1.hasTarget
        have hB : rOut.symDelta ≤ cLtwBridgeSym := le_trans h2d fvSchSym_le
        change efLinesSymbolSum rOut.builder.lines ≤ efLinesSymbolSum ctx.b.lines + cLtwBridgeSym
        rw [h1d, Nat.add_zero] at h1
        exact le_trans h2 (Nat.add_le_add h1 hB) }
  EqvRes.ofWP wOut le_rfl le_rfl

private noncomputable def eqvUnfold {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w : Nat} {g : GateDef} (hw : IsGateAt c w g) :
    EqvRes ctx (efIff (varAt w) g.toFrege) 0 0 :=
  EqvRes.ofWP (efUnfoldGate ctx hw) le_rfl le_rfl

private noncomputable def eqvFormSymm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {i : Nat} (hi : ctx.b.HasLine i (efIff φ ψ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) :
    EqvRes ctx (efIff ψ φ) cLtwStep (cLtwSymM 41) :=
  let d := efFormIffSymm_deltas ctx hi hφ hψ
  EqvRes.ofWP (efFormIffSymm ctx hi hφ hψ)
    (d.1 ▸ cSchemaStep_le_cLtw) (d.2 ▸ cWireSym_le_cLtw)

private noncomputable def eqvFormTrans {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ χ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ ψ)) (h2 : ctx.b.HasLine i2 (efIff ψ χ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) (hχ : χ.formSize ≤ 41) :
    EqvRes ctx (efIff φ χ) cLtwStep (cLtwSymM 41) :=
  let d := efFormIffTrans_deltas ctx h1 h2 hφ hψ hχ
  EqvRes.ofWP (efFormIffTrans ctx h1 h2 hφ hψ hχ)
    (d.1 ▸ cSchemaStep_le_cLtw) (d.2 ▸ cWireSym_le_cLtw)

private noncomputable def eqvFormAndCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂)) (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    EqvRes ctx (efIff (efAnd φ₁ ψ₁) (efAnd φ₂ ψ₂)) cLtwStep (cLtwSymM 41) :=
  let d := efFormAndCongr_deltas ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂
  EqvRes.ofWP (efFormAndCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂)
    (d.1 ▸ cSchemaStep_le_cLtw) (d.2 ▸ cWireSym_le_cLtw)

private noncomputable def eqvFormXorCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂)) (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    EqvRes ctx (efIff (efXor φ₁ ψ₁) (efXor φ₂ ψ₂)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efFormXorCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂)
    cSchemaStep_le_cLtw cWireSym_le_cLtw

private noncomputable def eqvFormAndAssoc {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hd : d.formSize ≤ 41) :
    EqvRes ctx (efIff (efAnd (efAnd a b) d) (efAnd a (efAnd b d))) cLtwStep (cLtwSymM 41) :=
  let hb0 := efFormAndAssoc_bounds ctx a b d 41 (by decide) ha hb hd
  EqvRes.ofWP (efFormAndAssoc ctx a b d 41 (by decide) ha hb hd) hb0.1 hb0.2

private noncomputable def eqvFormAndDistribXorLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hd : d.formSize ≤ 41) :
    EqvRes ctx (efIff (efAnd a (efXor b d)) (efXor (efAnd a b) (efAnd a d)))
      cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efFormAndDistribXorLeft ctx a b d ha hb hd)
    cSchemaStep_le_cLtw cWireSym_le_cLtw

private noncomputable def eqvFormAndConst1Left {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    (a : FregeFormula (n + (ext0 + c.gates.length))) (ha : a.formSize ≤ 41) :
    EqvRes ctx (efIff (efAnd (varAt w1) a) a) cLtwStep (cLtwSymM 41) :=
  let hb0 := efFormAndConst1Left_bounds ctx gw1 a 41 (by decide) ha
  EqvRes.ofWP (efFormAndConst1Left ctx gw1 a 41 (by decide) ha) hb0.1 hb0.2

private noncomputable def eqvCancelXorRightZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lhs mid iEq : Nat}
    (gw0 : IsGateAt c w0 .const0)
    (hEq : ctx.b.HasLine iEq (efIff (varAt lhs) (efXor (varAt mid) (varAt w0)))) :
    EqvRes ctx (efIff (varAt lhs) (varAt mid)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireCancelXorRightZero ctx gw0 hEq) le_rfl (cLtwSymM_mono (by decide))

private noncomputable def eqvCancelXorLeftZeroForm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lhs iEq : Nat}
    (gw0 : IsGateAt c w0 .const0) (rhs : FregeFormula (n + (ext0 + c.gates.length)))
    (hEq : ctx.b.HasLine iEq (efIff (varAt lhs) (efXor (varAt w0) rhs)))
    (hrhs : rhs.formSize ≤ 41) :
    EqvRes ctx (efIff (varAt lhs) rhs) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireCancelXorLeftZeroForm ctx gw0 rhs hEq 41 (by decide) hrhs) le_rfl le_rfl

private noncomputable def eqvZ2GridZero {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (hZero : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = 0) :
    EqvRes ctx (efIff (varAt gm.finalDot.sum.out) (varAt w0))
      ((6 * C * R + 7 * C + 3 * R + 7) * cLtwStep)
      ((6 * C * R + 7 * C + 3 * R + 7) * cLtwSymM 41) :=
  let hb := efZ2GridZero_bounds ctx gw0 gw1 gm hExt hZero
  EqvRes.ofWP (efZ2GridZero ctx gw0 gw1 gm hExt hZero)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

private noncomputable def eqvFormAndZeroRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0) (a : Nat) :
    EqvRes ctx (efIff (efAnd (varAt a) (varAt w0)) (varAt w0))
      (6 * cLtwStep) (6 * cLtwSymM 41) :=
  let rU0 := eqvUnfold ctx gw0
  let rRa := eqvRefl rU0.w.out a
  let rCg := eqvFormAndCongr rRa.w.out rRa.w.hasTarget (rRa.w.preserve rU0.w.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  let rAz := EqvRes.ofWP (efFormAndZeroRight rCg.w.out (varAt a) (by simp))
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rTr1 := eqvFormTrans rAz.w.out (rAz.w.preserve rCg.w.hasTarget) rAz.w.hasTarget
    (by simp [formSize_efAnd]) (by simp [formSize_efAnd]) (by simp)
  let rU0S := eqvFormSymm rTr1.w.out (rTr1.w.preserve (rAz.w.preserve (rCg.w.preserve
    (rRa.w.preserve rU0.w.hasTarget)))) (by simp) (by simp)
  let rTr2 := eqvFormTrans rU0S.w.out (rU0S.w.preserve rTr1.w.hasTarget) rU0S.w.hasTarget
    (by simp [formSize_efAnd]) (by simp) (by simp)
  let rAll := rU0.bind (rRa.bind (rCg.bind (rAz.bind (rTr1.bind (rU0S.bind rTr2)))))
  rAll.widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def eqvCancelXorRightZeroForm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lhs iEq : Nat} (gw0 : IsGateAt c w0 .const0)
    (mid : FregeFormula (n + (ext0 + c.gates.length))) (hmid : mid.formSize ≤ 17)
    (hEq : ctx.b.HasLine iEq (efIff (varAt lhs) (efXor mid (varAt w0)))) :
    EqvRes ctx (efIff (varAt lhs) mid) (5 * cLtwStep) (5 * cLtwSymM 41) :=
  let rU0 := eqvUnfold ctx gw0
  let rRm := EqvRes.ofWP (efFormIffRefl rU0.w.out mid (le_trans hmid (by decide)))
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rCg := eqvFormXorCongr rRm.w.out rRm.w.hasTarget (rRm.w.preserve rU0.w.hasTarget)
    (le_trans hmid (by decide)) (by simp) (le_trans hmid (by decide)) (by simp)
  let rZr := EqvRes.ofWP (efFormXorZeroRight rCg.w.out mid (le_trans hmid (by decide)))
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rT1 := eqvFormTrans rZr.w.out (rZr.w.preserve rCg.w.hasTarget) rZr.w.hasTarget
    (by simp [formSize_efXor]; omega) (by simp [formSize_efXor]; omega) (le_trans hmid (by decide))
  let rT2 := eqvFormTrans rT1.w.out
    (rT1.w.preserve (rZr.w.preserve (rCg.w.preserve (rRm.w.preserve (rU0.w.preserve hEq)))))
    rT1.w.hasTarget (by simp) (by simp [formSize_efXor]; omega) (le_trans hmid (by decide))
  (rU0.bind (rRm.bind (rCg.bind (rZr.bind (rT1.bind rT2))))).widen
    (le_of_eq (by ring)) (le_of_eq (by ring))

/-! ## Section 2: Vertex DP Recurrence `efVertexDP`, `efAllVertexDPLoop`, & `efAccGridEq` -/

/-- Derive the vertex DP recurrence `z[v] ↔ (s₀[v] ⊕ linDot[v]) ⊕ gmEpsDiff[v]` from `s_V[v] ↔ w0`. -/
noncomputable def efVertexDP {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) {iV : Nat}
    (hV0 : ctx.b.HasLine iV (efIff (varAt (st.shared.sWires (ltwVerts F) le_rfl v)) (varAt w0))) :
    EqvRes ctx
      (efIff (varAt (st.z v))
        (efXor (efXor (varAt (st.shared.sWires 0 (Nat.zero_le _) v))
          (varAt (st.linDot v).sum.out)) (varAt (st.gmEpsDiff v).sum.out)))
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let s0v := st.shared.sWires 0 (Nat.zero_le _) v
  let gdv := (st.gmEpsDiff v).sum.out
  let rA := efLineA ctx gw0 gw1 st hExt v
  let rT := efTailShift rA.w.out gw0 st hExt v (rA.w.preserve hV0)
  let rB := efLineB rT.w.out gw0 gw1 st hExt v
  let rRfS := eqvRefl rB.w.out s0v
  let rCg1 := eqvFormXorCongr rRfS.w.out rRfS.w.hasTarget (rRfS.w.preserve rB.w.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  let rTr1 := eqvFormTrans rCg1.w.out
    (rCg1.w.preserve (rRfS.w.preserve (rB.w.preserve rT.w.hasTarget))) rCg1.w.hasTarget
    (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rRfD := eqvRefl rTr1.w.out gdv
  let rCg2 := eqvFormXorCongr rRfD.w.out (rRfD.w.preserve rTr1.w.hasTarget)
    rRfD.w.hasTarget (by simp) (by simp) (by simp [formSize_efXor]) (by simp)
  let rTr2 := eqvFormTrans rCg2.w.out
    (rCg2.w.preserve (rRfD.w.preserve (rTr1.w.preserve (rCg1.w.preserve
      (rRfS.w.preserve (rB.w.preserve (rT.w.preserve rA.w.hasTarget))))))) rCg2.w.hasTarget
    (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rFull := (rA.bind (rT.bind rB)).bind
    (rRfS.bind (rCg1.bind (rTr1.bind (rRfD.bind (rCg2.bind rTr2)))))
  have h2V : 2 ≤ V := two_le_ltwVerts F
  have hPoly : 23 * (V + 1) ^ 2 + 2 * (V + 1) + 57 * (n + 1) * (V + 1) ^ 2 + 6 ≤
      85 * (n + 1) * (V + 1) ^ 2 := by
    have hV2 : (V + 1) ^ 2 = V * V + 2 * V + 1 := by ring
    have h23 : 23 * (V + 1) ^ 2 ≤ 23 * (n + 1) * (V + 1) ^ 2 := by
      calc 23 * (V + 1) ^ 2 = 23 * 1 * (V + 1) ^ 2 := by ring
        _ ≤ 23 * (n + 1) * (V + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
    have h1 : 2 * (V + 1) + 6 ≤ 5 * (V + 1) ^ 2 := by rw [hV2]; omega
    have h5 : 2 * (V + 1) + 6 ≤ 5 * (n + 1) * (V + 1) ^ 2 := by
      calc _ ≤ 5 * (V + 1) ^ 2 := h1
        _ = 5 * 1 * (V + 1) ^ 2 := by ring
        _ ≤ 5 * (n + 1) * (V + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
    calc 23 * (V + 1) ^ 2 + 2 * (V + 1) + 57 * (n + 1) * (V + 1) ^ 2 + 6
        = 23 * (V + 1) ^ 2 + (2 * (V + 1) + 6) + 57 * (n + 1) * (V + 1) ^ 2 := by ring
      _ ≤ 23 * (n + 1) * (V + 1) ^ 2 + 5 * (n + 1) * (V + 1) ^ 2 +
          57 * (n + 1) * (V + 1) ^ 2 :=
          Nat.add_le_add (Nat.add_le_add h23 h5) le_rfl
      _ = 85 * (n + 1) * (V + 1) ^ 2 := by ring
  rFull.widen
    (by
      calc _ = (23 * (V + 1) ^ 2 + 2 * (V + 1) + 57 * (n + 1) * (V + 1) ^ 2 + 6) * cLtwStep := by
            dsimp only [V]
            ring
        _ ≤ 85 * (n + 1) * (V + 1) ^ 2 * cLtwStep := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwStep hPoly)
    (by
      calc _ = (23 * (V + 1) ^ 2 + 2 * (V + 1) + 57 * (n + 1) * (V + 1) ^ 2 + 6) *
            cLtwSymM 41 := by
            dsimp only [V]
            ring
        _ ≤ 85 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (cLtwSymM 41) hPoly)

/-- Derive `(st.linDot v).sum.out ↔ varAt w0` whenever every incoming `lin` edge to `v` is `0`. -/
noncomputable def efLinDotZeroAtVertex {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (hLinZ : ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u v = 0) :
    EqvRes ctx (efIff (varAt (st.linDot v).sum.out) (varAt w0))
      (12 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (12 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let ld := st.linDot v
  have hLDV : ld.sum.Valid c w0 := WireSum.mono hExt ld.sumValid
  have hLDLen : ld.sum.elems.length = n := by rw [ld.sumElems, ld.lenEq, finList_length]
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun i =>
    if hi : i < ld.sum.elems.length then efIff (varAt (ld.sum.elems[i]'hi)) (varAt w0) else .falsum
  let rEls := wireIdxLoopSY ctx tgt n (11 * (V + 1) ^ 2 * cLtwStep) (11 * (V + 1) ^ 2 * cLtwSymM 41)
    (fun ctx' i hi _ => by
      have hiL : i < ld.sum.elems.length := by rw [hLDLen]; exact hi
      dsimp only [tgt]; simp only [hiL, ↓reduceDIte]
      let fi : Fin n := ⟨i, hi⟩
      let gm := (st.gmLinC0 fi v).gm
      have hExtG : CircExtends gm.cOut c := (st.gmLinC0 fi v).ext.trans hExt
      have hZero : ∀ r : Fin V, (∑ u : Fin V, EABP.invSeries (ltwEABP F).epsMat r u *
          (ltwEABP F).lin fi u v) = 0 := fun r =>
        Finset.sum_eq_zero fun u _ => by rw [hLinZ fi u, mul_zero]
      let rG0 := eqvZ2GridZero ctx' gw0 gw1 gm hExtG hZero
      have hiP : i < ld.prods.length := by rw [← ld.sumElems]; exact hiL
      have hg0 := (ld.gatesOk i hiP).mono hExt
      have h1 : (finList fun j => (st.gmLinC0 j v).gm.finalDot.sum.out).getD i 0 =
          gm.finalDot.sum.out := by simp [finList, List.getD_eq_getElem?_getD, hi, fi, gm]
      have h2 : (finList xWires).getD i 0 = xWires fi := by
        simp [finList, List.getD_eq_getElem?_getD, hi, fi]
      have hg1 : IsGateAt c (ld.sum.elems[i]'hiL) (.and gm.finalDot.sum.out (xWires fi)) := by
        rw [h1, h2] at hg0
        simp only [List.getElem_of_eq ld.sumElems _]; exact hg0
      let rAnd := eqvAndLeftZero rG0.w.out gw0 hg1 rG0.w.hasTarget
      have hPoly : 6 * (V * V) + 7 * V + 3 * V + 7 + 2 ≤ 11 * (V + 1) ^ 2 := by
        have hV2 : 11 * (V + 1) ^ 2 = 11 * (V * V) + 22 * V + 11 := by ring
        rw [hV2]; omega
      exact (rG0.bind rAnd).widen
        (calc _ = (6 * (V * V) + 7 * V + 3 * V + 7 + 2) * cLtwStep := by dsimp only [V]; ring
          _ ≤ 11 * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hPoly)
        (calc _ = (6 * (V * V) + 7 * V + 3 * V + 7 + 2) * cLtwSymM 41 := by dsimp only [V]; ring
          _ ≤ 11 * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hPoly))
    n le_rfl
  have hZEq : ∀ (i : Nat) (hi : i < ld.sum.elems.length),
      rEls.ctxOut.b.HasLine (rEls.idxOut i) (efIff (varAt (ld.sum.elems[i]'hi)) (varAt w0)) :=
    fun i hi => by
      have hiN : i < n := by rw [hLDLen] at hi; exact hi
      have h1 := rEls.hasLine i hiN
      dsimp only [tgt] at h1; simp only [hi, ↓reduceDIte] at h1; exact h1
  let rAll := eqvSumAllZero rEls.ctxOut gw0 hLDV rEls.idxOut hZEq
  have hPoly : n * (11 * (V + 1) ^ 2) + (n + 1) ≤ 12 * (n + 1) * (V + 1) ^ 2 := by
    have h1 : n * (11 * (V + 1) ^ 2) ≤ 11 * (n + 1) * (V + 1) ^ 2 := by
      calc _ ≤ (n + 1) * (11 * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ n)
        _ = 11 * (n + 1) * (V + 1) ^ 2 := by ring
    have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
    have h2 : n + 1 ≤ (n + 1) * (V + 1) ^ 2 := Nat.le_mul_of_pos_right _ hV2
    calc _ ≤ 11 * (n + 1) * (V + 1) ^ 2 + (n + 1) * (V + 1) ^ 2 := Nat.add_le_add h1 h2
      _ = 12 * (n + 1) * (V + 1) ^ 2 := by ring
  let wp : WirePushed ctx (efIff (varAt ld.sum.out) (varAt w0)) :=
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 12 * (n + 1) * (V + 1) ^ 2 * cLtwStep
      symDelta := 12 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hLDLen] using rAll.hs)
        (calc _ = (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwStep := by ring
          _ ≤ 12 * (n + 1) * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hPoly)
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hLDLen] using rAll.hy)
        (calc _ = (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwSymM 41 := by ring
          _ ≤ 12 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hPoly) }
  EqvRes.ofWP wp le_rfl le_rfl

/-- Derive `(st.gmEpsDiff v).sum.out ↔ varAt w0` whenever every incoming `eps` edge to `v` is `0`. -/
noncomputable def efEpsZeroAtVertex {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (hEpsZ : ∀ u : Fin (ltwVerts F), (ltwEABP F).eps u v = 0) :
    EqvRes ctx (efIff (varAt (st.gmEpsDiff v).sum.out) (varAt w0))
      (3 * (ltwVerts F + 1) * cLtwStep) (3 * (ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let gd := st.gmEpsDiff v
  have hGDV : gd.sum.Valid c w0 := WireSum.mono hExt gd.sumValid
  have hGDLen : gd.sum.elems.length = V := by rw [gd.sumElems, gd.lenEq, finList_length]
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun u =>
    if hu : u < gd.sum.elems.length then efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0) else .falsum
  let rEls := wireIdxLoopSY ctx tgt V cLtwStep (cLtwSymM 41)
    (fun ctx' u hu _ => by
      have huG : u < gd.sum.elems.length := by rw [hGDLen]; exact hu
      dsimp only [tgt]; simp only [huG, ↓reduceDIte]
      have huP : u < gd.prods.length := by rw [← gd.sumElems]; exact huG
      have hg0 := (gd.gatesOk u huP).mono hExt
      have huV : u < ltwVerts F := hu
      have h1 : (finList fun q => (st.mvZ.cols q).sum.out).getD u 0 =
          (st.mvZ.cols ⟨u, hu⟩).sum.out := by simp [finList, List.getD_eq_getElem?_getD, huV]
      have h2 : (finList fun q => z2Wire w0 w1 ((ltwEABP F).eps q v)).getD u 0 = w0 := by
        simp [finList, List.getD_eq_getElem?_getD, huV, hEpsZ ⟨u, huV⟩, z2Wire]
      rw [h1, h2] at hg0
      have hg1 : IsGateAt c (gd.sum.elems[u]'huG) (.and (st.mvZ.cols ⟨u, hu⟩).sum.out w0) := by
        simp only [List.getElem_of_eq gd.sumElems _]; exact hg0
      exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hZEq : ∀ (u : Nat) (hu : u < gd.sum.elems.length),
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) :=
    fun u hu => by
      have huV : u < V := by rw [hGDLen] at hu; exact hu
      have h1 := rEls.hasLine u huV
      dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte] at h1; exact h1
  let rAll := eqvSumAllZero rEls.ctxOut gw0 hGDV rEls.idxOut hZEq
  let wp : WirePushed ctx (efIff (varAt gd.sum.out) (varAt w0)) :=
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs)
        (calc _ = (V + (V + 1)) * cLtwStep := by ring
          _ ≤ 3 * (V + 1) * cLtwStep := Nat.mul_le_mul_right _ (by omega))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy)
        (calc _ = (V + (V + 1)) * cLtwSymM 41 := by ring
          _ ≤ 3 * (V + 1) * cLtwSymM 41 := Nat.mul_le_mul_right _ (by omega)) }
  EqvRes.ofWP wp le_rfl le_rfl

/-- Derive `(st.gmEpsDiff v).sum.out ↔ varAt (st.z u0)` when `eps u v = 1` iff `u = u0`. -/
noncomputable def efEpsSingleAtVertex {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v u0 : Fin (ltwVerts F)) (hEpsOne : (ltwEABP F).eps u0 v = 1)
    (hEpsOther : ∀ u : Fin (ltwVerts F), u ≠ u0 → (ltwEABP F).eps u v = 0) :
    EqvRes ctx (efIff (varAt (st.gmEpsDiff v).sum.out) (varAt (st.z u0)))
      (3 * (ltwVerts F + 1) * cLtwStep) (3 * (ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let gd := st.gmEpsDiff v
  have hGDV : gd.sum.Valid c w0 := WireSum.mono hExt gd.sumValid
  have hGDLen : gd.sum.elems.length = V := by rw [gd.sumElems, gd.lenEq, finList_length]
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun u =>
    if hu : u < gd.sum.elems.length then
      efIff (varAt (gd.sum.elems[u]'hu)) (varAt (if u = u0.val then st.z u0 else w0))
    else .falsum
  let rEls := wireIdxLoopSY ctx tgt V cLtwStep (cLtwSymM 41)
    (fun ctx' u hu _ => by
      have huG : u < gd.sum.elems.length := by rw [hGDLen]; exact hu
      dsimp only [tgt]; simp only [huG, ↓reduceDIte]
      have huP : u < gd.prods.length := by rw [← gd.sumElems]; exact huG
      have hg0 := (gd.gatesOk u huP).mono hExt
      let uf : Fin V := ⟨u, hu⟩
      have huV : u < ltwVerts F := hu
      have h1 : (finList fun q => (st.mvZ.cols q).sum.out).getD u 0 =
          (st.mvZ.cols uf).sum.out := by simp [finList, List.getD_eq_getElem?_getD, huV, uf]
      have h2 : (finList fun q => z2Wire w0 w1 ((ltwEABP F).eps q v)).getD u 0 =
          z2Wire w0 w1 ((ltwEABP F).eps uf v) := by
        simp [finList, List.getD_eq_getElem?_getD, huV, uf]
      rw [h1, h2] at hg0
      have hg1 : IsGateAt c (gd.sum.elems[u]'huG)
          (.and (st.mvZ.cols uf).sum.out (z2Wire w0 w1 ((ltwEABP F).eps uf v))) := by
        simp only [List.getElem_of_eq gd.sumElems _]; exact hg0
      by_cases hu0 : u = u0.val
      · simp only [hu0, ↓reduceIte] at hg1 ⊢
        have huf : uf = u0 := Fin.ext hu0
        rw [huf, hEpsOne] at hg1
        have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        rw [hzw] at hg1
        exact efWireAndOneRight_ltw ctx' gw1 hg1
      · simp only [hu0, ↓reduceIte] at hg1 ⊢
        have huf : uf ≠ u0 := fun h => hu0 (congrArg Fin.val h)
        rw [hEpsOther uf huf] at hg1
        have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
        rw [hzw] at hg1
        exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hT : rEls.ctxOut.b.HasLine (rEls.idxOut u0.val)
      (efIff (varAt (gd.sum.elems[u0.val]'(by rw [hGDLen]; exact u0.isLt))) (varAt (st.z u0))) := by
    have h1 := rEls.hasLine u0.val u0.isLt
    have hu0G : u0.val < gd.sum.elems.length := by rw [hGDLen]; exact u0.isLt
    dsimp only [tgt] at h1; simp only [hu0G, ↓reduceDIte, ↓reduceIte] at h1; exact h1
  have hZ : ∀ (u : Nat) (hu : u < gd.sum.elems.length), u ≠ u0.val →
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) :=
    fun u hu hne => by
      have huV : u < V := by rw [hGDLen] at hu; exact hu
      have h1 := rEls.hasLine u huV
      dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte, hne, ↓reduceIte] at h1; exact h1
  let rAll := eqvSumSingleTerm rEls.ctxOut gw0 hGDV u0.val (by rw [hGDLen]; exact u0.isLt)
    (st.z u0) rEls.idxOut hT hZ
  let wp : WirePushed ctx (efIff (varAt gd.sum.out) (varAt (st.z u0))) :=
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs)
        (calc _ = (V + (V + 1)) * cLtwStep := by ring
          _ ≤ 3 * (V + 1) * cLtwStep := Nat.mul_le_mul_right _ (by omega))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy)
        (calc _ = (V + (V + 1)) * cLtwSymM 41 := by ring
          _ ≤ 3 * (V + 1) * cLtwSymM 41 := Nat.mul_le_mul_right _ (by omega)) }
  EqvRes.ofWP wp le_rfl le_rfl

/-- Derive `(st.gmEpsDiff v).sum.out ↔ st.z u1 ⊕ st.z u2` when `eps u v = 1` iff `u ∈ {u1, u2}`. -/
noncomputable def efEpsTwoAtVertex {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v u1 u2 : Fin (ltwVerts F)) (h12 : u1.val < u2.val)
    (hEps1 : (ltwEABP F).eps u1 v = 1) (hEps2 : (ltwEABP F).eps u2 v = 1)
    (hEpsOther : ∀ u : Fin (ltwVerts F), u ≠ u1 → u ≠ u2 → (ltwEABP F).eps u v = 0) :
    EqvRes ctx (efIff (varAt (st.gmEpsDiff v).sum.out) (efXor (varAt (st.z u1)) (varAt (st.z u2))))
      (3 * (ltwVerts F + 1) * cLtwStep) (3 * (ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let gd := st.gmEpsDiff v
  have hGDV : gd.sum.Valid c w0 := WireSum.mono hExt gd.sumValid
  have hGDLen : gd.sum.elems.length = V := by rw [gd.sumElems, gd.lenEq, finList_length]
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun u =>
    if hu : u < gd.sum.elems.length then
      efIff (varAt (gd.sum.elems[u]'hu))
        (varAt (if u = u1.val then st.z u1 else if u = u2.val then st.z u2 else w0))
    else .falsum
  let rEls := wireIdxLoopSY ctx tgt V cLtwStep (cLtwSymM 41)
    (fun ctx' u hu _ => by
      have huG : u < gd.sum.elems.length := by rw [hGDLen]; exact hu
      dsimp only [tgt]; simp only [huG, ↓reduceDIte]
      have huP : u < gd.prods.length := by rw [← gd.sumElems]; exact huG
      have hg0 := (gd.gatesOk u huP).mono hExt
      let uf : Fin V := ⟨u, hu⟩
      have huV : u < ltwVerts F := hu
      have h1 : (finList fun q => (st.mvZ.cols q).sum.out).getD u 0 =
          (st.mvZ.cols uf).sum.out := by simp [finList, List.getD_eq_getElem?_getD, huV, uf]
      have h2 : (finList fun q => z2Wire w0 w1 ((ltwEABP F).eps q v)).getD u 0 =
          z2Wire w0 w1 ((ltwEABP F).eps uf v) := by
        simp [finList, List.getD_eq_getElem?_getD, huV, uf]
      rw [h1, h2] at hg0
      have hg1 : IsGateAt c (gd.sum.elems[u]'huG)
          (.and (st.mvZ.cols uf).sum.out (z2Wire w0 w1 ((ltwEABP F).eps uf v))) := by
        simp only [List.getElem_of_eq gd.sumElems _]; exact hg0
      by_cases hu1 : u = u1.val
      · simp only [hu1, ↓reduceIte] at hg1 ⊢
        have huf : uf = u1 := Fin.ext hu1
        rw [huf, hEps1] at hg1
        have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        rw [hzw] at hg1
        exact efWireAndOneRight_ltw ctx' gw1 hg1
      · by_cases hu2 : u = u2.val
        · simp only [hu1, ↓reduceIte] at hg1 ⊢
          simp only [hu2, ↓reduceIte] at hg1 ⊢
          have huf : uf = u2 := Fin.ext hu2
          rw [huf, hEps2] at hg1
          have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
          rw [hzw] at hg1
          exact efWireAndOneRight_ltw ctx' gw1 hg1
        · simp only [hu1, hu2, ↓reduceIte] at hg1 ⊢
          have huf1 : uf ≠ u1 := fun h => hu1 (congrArg Fin.val h)
          have huf2 : uf ≠ u2 := fun h => hu2 (congrArg Fin.val h)
          rw [hEpsOther uf huf1 huf2] at hg1
          have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
          rw [hzw] at hg1
          exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hT1 : rEls.ctxOut.b.HasLine (rEls.idxOut u1.val)
      (efIff (varAt (gd.sum.elems[u1.val]'(by omega))) (varAt (st.z u1))) := by
    have h1 := rEls.hasLine u1.val u1.isLt
    have hu1G : u1.val < gd.sum.elems.length := by rw [hGDLen]; exact u1.isLt
    dsimp only [tgt] at h1; simp only [hu1G, ↓reduceDIte, ↓reduceIte] at h1; exact h1
  have hT2 : rEls.ctxOut.b.HasLine (rEls.idxOut u2.val)
      (efIff (varAt (gd.sum.elems[u2.val]'(by omega))) (varAt (st.z u2))) := by
    have h1 := rEls.hasLine u2.val u2.isLt
    have hu2G : u2.val < gd.sum.elems.length := by rw [hGDLen]; exact u2.isLt
    have hne : u2.val ≠ u1.val := by omega
    dsimp only [tgt] at h1; simp only [hu2G, ↓reduceDIte, hne, ↓reduceIte] at h1; exact h1
  have hZ : ∀ (u : Nat) (hu : u < gd.sum.elems.length), u ≠ u1.val → u ≠ u2.val →
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) :=
    fun u hu hn1 hn2 => by
      have huV : u < V := by rw [hGDLen] at hu; exact hu
      have h1 := rEls.hasLine u huV
      dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte, hn1, hn2, ↓reduceIte] at h1; exact h1
  let rAll := eqvSumTwoTerms rEls.ctxOut gw0 (st.z u1) (st.z u2) hGDV u1.val u2.val h12
    (by rw [hGDLen]; exact u2.isLt) rEls.idxOut hT1 hT2 hZ
  let wp : WirePushed ctx (efIff (varAt gd.sum.out) (efXor (varAt (st.z u1)) (varAt (st.z u2)))) :=
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs)
        (calc _ = (V + (V + 1)) * cLtwStep := by ring
          _ ≤ 3 * (V + 1) * cLtwStep := Nat.mul_le_mul_right _ (by omega))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy)
        (calc _ = (V + (V + 1)) * cLtwSymM 41 := by ring
          _ ≤ 3 * (V + 1) * cLtwSymM 41 := Nat.mul_le_mul_right _ (by omega)) }
  EqvRes.ofWP wp le_rfl le_rfl

private noncomputable def efZZeroTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 z0 ld ed iDP iLD iED : Nat}
    (gw0 : IsGateAt c w0 .const0)
    (hDP : ctx.b.HasLine iDP (efIff (varAt z0) (efXor (efXor (varAt w1) (varAt ld)) (varAt ed))))
    (hLD : ctx.b.HasLine iLD (efIff (varAt ld) (varAt w0)))
    (hED : ctx.b.HasLine iED (efIff (varAt ed) (varAt w0))) :
    EqvRes ctx (efIff (varAt z0) (varAt w1)) (9 * cLtwStep) (9 * cLtwSymM 41) :=
  let rRw1 := eqvRefl ctx w1
  let rCg1 := eqvFormXorCongr rRw1.w.out rRw1.w.hasTarget (rRw1.w.preserve hLD)
    (by simp) (by simp) (by simp) (by simp)
  let rU0 := eqvUnfold rCg1.w.out gw0
  let rCg1b := eqvFormXorCongr rU0.w.out (rU0.w.preserve (rCg1.w.preserve rRw1.w.hasTarget))
    rU0.w.hasTarget (by simp) (by simp) (by simp) (by simp)
  let rZ1 := EqvRes.ofWP (efFormXorZeroRight rCg1b.w.out (varAt w1) (by simp))
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rTrA := eqvFormTrans rZ1.w.out (rZ1.w.preserve rCg1b.w.hasTarget) rZ1.w.hasTarget
    (by simp [formSize_efXor]) (by simp [formSize_efXor]) (by simp)
  let rTrB := eqvFormTrans rTrA.w.out
    (rTrA.w.preserve (rZ1.w.preserve (rCg1b.w.preserve (rU0.w.preserve rCg1.w.hasTarget))))
    rTrA.w.hasTarget (by simp [formSize_efXor]) (by simp [formSize_efXor]) (by simp)
  let rC2 := eqvFormXorCongr rTrB.w.out rTrB.w.hasTarget (rTrB.w.preserve (rTrA.w.preserve
    (rZ1.w.preserve (rCg1b.w.preserve (rU0.w.preserve (rCg1.w.preserve (rRw1.w.preserve hED)))))))
    (by simp [formSize_efXor]) (by simp) (by simp) (by simp)
  let rTrC := eqvFormTrans rC2.w.out
    (rC2.w.preserve (rTrB.w.preserve (rTrA.w.preserve (rZ1.w.preserve (rCg1b.w.preserve
      (rU0.w.preserve (rCg1.w.preserve (rRw1.w.preserve hDP))))))))
    rC2.w.hasTarget (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rFin := eqvCancelXorRightZero rTrC.w.out gw0 rTrC.w.hasTarget
  let rAll := rRw1.bind (rCg1.bind (rU0.bind (rCg1b.bind (rZ1.bind (rTrA.bind (rTrB.bind
    (rC2.bind (rTrC.bind rFin))))))))
  rAll.widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efZZeroFromLines {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} {v0 : Fin (ltwVerts F)}
    (rDP0 : EqvRes ctx (efIff (varAt (st.z v0))
      (efXor (efXor (varAt w1) (varAt (st.linDot v0).sum.out))
        (varAt (st.gmEpsDiff v0).sum.out)))
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41))
    (rLD : EqvRes rDP0.w.out (efIff (varAt (st.linDot v0).sum.out) (varAt w0))
      (12 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (12 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41))
    (rED : EqvRes rLD.w.out (efIff (varAt (st.gmEpsDiff v0).sum.out) (varAt w0))
      (3 * (ltwVerts F + 1) * cLtwStep)
      (3 * (ltwVerts F + 1) * cLtwSymM 41)) :
    EqvRes ctx (efIff (varAt (st.z v0)) (varAt w1))
      (105 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (105 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let rTail := efZZeroTail rED.w.out gw0
    (rED.w.preserve (rLD.w.preserve rDP0.w.hasTarget))
    (rED.w.preserve rLD.w.hasTarget)
    rED.w.hasTarget
  let rAll := rDP0.bind (rLD.bind (rED.bind rTail))
  have hPoly : 85 * (n + 1) * (ltwVerts F + 1) ^ 2 + 12 * (n + 1) * (ltwVerts F + 1) ^ 2 +
      3 * (ltwVerts F + 1) + 9 ≤ 105 * (n + 1) * (ltwVerts F + 1) ^ 2 := by
    have hV2 : (ltwVerts F + 1) ^ 2 = ltwVerts F * ltwVerts F + 2 * ltwVerts F + 1 := by ring
    have h2V : 2 ≤ ltwVerts F := two_le_ltwVerts F
    have h1 : 3 * (ltwVerts F + 1) + 9 ≤ 8 * (ltwVerts F + 1) ^ 2 := by rw [hV2]; omega
    have h2 : 8 * (ltwVerts F + 1) ^ 2 ≤ 8 * (n + 1) * (ltwVerts F + 1) ^ 2 := by
      calc 8 * (ltwVerts F + 1) ^ 2 = 8 * 1 * (ltwVerts F + 1) ^ 2 := by ring
        _ ≤ 8 * (n + 1) * (ltwVerts F + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
    have h3 : 3 * (ltwVerts F + 1) + 9 ≤ 8 * (n + 1) * (ltwVerts F + 1) ^ 2 := le_trans h1 h2
    calc 85 * (n + 1) * (ltwVerts F + 1) ^ 2 + 12 * (n + 1) * (ltwVerts F + 1) ^ 2 +
          3 * (ltwVerts F + 1) + 9
        = 85 * (n + 1) * (ltwVerts F + 1) ^ 2 + 12 * (n + 1) * (ltwVerts F + 1) ^ 2 +
          (3 * (ltwVerts F + 1) + 9) := by ring
      _ ≤ 85 * (n + 1) * (ltwVerts F + 1) ^ 2 + 12 * (n + 1) * (ltwVerts F + 1) ^ 2 +
          8 * (n + 1) * (ltwVerts F + 1) ^ 2 := Nat.add_le_add le_rfl h3
      _ = 105 * (n + 1) * (ltwVerts F + 1) ^ 2 := by ring
  rAll.widen
    (fvSum4_mul_le (K := cLtwStep) hPoly)
    (fvSum4_mul_le (K := cLtwSymM 41) hPoly)

/-- Derive `st.z ⟨0, _⟩ ↔ varAt w1` from `s_V[0] ↔ w0`. -/
noncomputable def efZZeroEqOne {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c) {iV0 : Nat}
    (hV0 : ctx.b.HasLine iV0
      (efIff (varAt (st.shared.sWires (ltwVerts F) le_rfl ⟨0, Nat.lt_of_lt_of_le (by decide)
        (two_le_ltwVerts F)⟩)) (varAt w0))) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩)) (varAt w1))
      (105 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (105 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let v0 : Fin (ltwVerts F) := ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩
  have hs0 : st.shared.sWires 0 (Nat.zero_le _) v0 = w1 := by
    rw [st.shared.sZero v0]
    simp [ltwToHomogSlice, EABP.toHomogSlice, v0, z2Wire]
  let rDP := efVertexDP ctx gw0 gw1 st hExt v0 hV0
  let rDP0 : EqvRes ctx
      (efIff (varAt (st.z v0))
        (efXor (efXor (varAt w1) (varAt (st.linDot v0).sum.out))
          (varAt (st.gmEpsDiff v0).sum.out)))
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (85 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
    rDP.cast (by rw [hs0])
  let rLD := efLinDotZeroAtVertex rDP0.w.out gw0 gw1 st hExt v0 (fun i u =>
    (ltwEABP F).lin_upper i u v0 (by simp [v0]))
  let rED := efEpsZeroAtVertex rLD.w.out gw0 st hExt v0 (fun u =>
    (ltwEABP F).eps_upper u v0 (by simp [v0]))
  efZZeroFromLines gw0 rDP0 rLD rED

/-- Derive `st.z v ↔ (st.linDot v).sum.out ⊕ (st.gmEpsDiff v).sum.out` for `0 < v.val`. -/
noncomputable def efVertexPosDP {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (hv : 0 < v.val) {iV : Nat}
    (hV0 : ctx.b.HasLine iV (efIff (varAt (st.shared.sWires (ltwVerts F) le_rfl v)) (varAt w0))) :
    EqvRes ctx
      (efIff (varAt (st.z v))
        (efXor (varAt (st.linDot v).sum.out) (varAt (st.gmEpsDiff v).sum.out)))
      (90 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (90 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  have hs0 : st.shared.sWires 0 (Nat.zero_le _) v = w0 := by
    rw [st.shared.sZero v]
    have hne : v.val ≠ 0 := by omega
    simp [ltwToHomogSlice, EABP.toHomogSlice, hne, z2Wire]
  let rDP := efVertexDP ctx gw0 gw1 st hExt v hV0
  let rDP0 : EqvRes ctx (efIff (varAt (st.z v))
      (efXor (efXor (varAt w0) (varAt (st.linDot v).sum.out)) (varAt (st.gmEpsDiff v).sum.out)))
      (85 * (n + 1) * (V + 1) ^ 2 * cLtwStep) (85 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41) :=
    rDP.cast (by rw [hs0])
  let rU0 := eqvUnfold rDP0.w.out gw0
  let rR1 := eqvRefl rU0.w.out (st.linDot v).sum.out
  let rC1 := eqvFormXorCongr rR1.w.out (rR1.w.preserve rU0.w.hasTarget) rR1.w.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rZl := EqvRes.ofWP (efFormXorZeroLeft rC1.w.out (varAt (st.linDot v).sum.out) (by simp))
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rT1 := eqvFormTrans rZl.w.out (rZl.w.preserve rC1.w.hasTarget) rZl.w.hasTarget
    (by simp [formSize_efXor]) (by simp [formSize_efXor]) (by simp)
  let rR2 := eqvRefl rT1.w.out (st.gmEpsDiff v).sum.out
  let rC2 := eqvFormXorCongr rR2.w.out (rR2.w.preserve rT1.w.hasTarget) rR2.w.hasTarget
    (by simp [formSize_efXor]) (by simp) (by simp) (by simp)
  let rT2 := eqvFormTrans rC2.w.out
    (rC2.w.preserve (rR2.w.preserve (rT1.w.preserve (rZl.w.preserve (rC1.w.preserve (rR1.w.preserve
      (rU0.w.preserve rDP0.w.hasTarget))))))) rC2.w.hasTarget
    (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rTail : EqvRes rDP0.w.out
      (efIff (varAt (st.z v))
        (efXor (varAt (st.linDot v).sum.out) (varAt (st.gmEpsDiff v).sum.out)))
      (7 * cLtwStep) (7 * cLtwSymM 41) :=
    (rU0.bind (rR1.bind (rC1.bind (rZl.bind (rT1.bind (rR2.bind (rC2.bind rT2))))))).widen
      (le_of_eq (by ring)) (le_of_eq (by ring))
  have hPoly : 85 * (n + 1) * (V + 1) ^ 2 + 7 ≤ 90 * (n + 1) * (V + 1) ^ 2 := by
    have h2V : 2 ≤ V := two_le_ltwVerts F
    have hV2 : 9 ≤ (V + 1) ^ 2 := by
      have : 3 ≤ V + 1 := by omega
      calc 9 = 3 ^ 2 := by decide
        _ ≤ (V + 1) ^ 2 := Nat.pow_le_pow_left this 2
    have h7 : 7 ≤ 5 * (n + 1) * (V + 1) ^ 2 := by
      calc 7 ≤ 5 * 1 * 9 := by decide
        _ ≤ 5 * (n + 1) * (V + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_pos n)) hV2
    calc 85 * (n + 1) * (V + 1) ^ 2 + 7
        ≤ 85 * (n + 1) * (V + 1) ^ 2 + 5 * (n + 1) * (V + 1) ^ 2 := Nat.add_le_add le_rfl h7
      _ = 90 * (n + 1) * (V + 1) ^ 2 := by ring
  (rDP0.bind rTail).widen
    (fvSum2_mul_le (K := cLtwStep) hPoly)
    (fvSum2_mul_le (K := cLtwSymM 41) hPoly)

/-- Result bundle holding `z[0] ↔ w1` and `z[v] ↔ linDot[v] ⊕ gmEpsDiff[v]` for all `0 < v`. -/
structure AllDPRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) where
  ctxOut : WireCtx hyps oldDefs c
  idxZero : Nat
  idxDP : Fin (ltwVerts F) → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasZero0 : ctxOut.b.HasLine idxZero
    (efIff (varAt (st.z ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩)) (varAt w1))
  hasDPPos : ∀ v : Fin (ltwVerts F), 0 < v.val →
    ctxOut.b.HasLine (idxDP v)
      (efIff (varAt (st.z v))
        (efXor (varAt (st.linDot v).sum.out) (varAt (st.gmEpsDiff v).sum.out)))
  stepsBound : ctxOut.b.steps.length ≤
    ctx.b.steps.length + 150 * (n + 1) * (ltwVerts F + 1) ^ 3 * cLtwStep
  symBound : efLinesSymbolSum ctxOut.b.lines ≤
    efLinesSymbolSum ctx.b.lines + 150 * (n + 1) * (ltwVerts F + 1) ^ 3 * cLtwSymM 41

/-- Derive all vertex DP equations across `v < ltwVerts F` in one `O((n + 1) * V³)` pass. -/
noncomputable def efAllVertexDPLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c) :
    AllDPRes ctx st :=
  let V := ltwVerts F
  have hv0lt : (0 : Nat) < V := Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)
  let rAZ := efAllLayersZeroLoop ctx gw0 gw1 st hExt V le_rfl
  let rZ0 := efZZeroEqOne rAZ.ctxOut gw0 gw1 st hExt (rAZ.hasZero ⟨0, hv0lt⟩ hv0lt)
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun v =>
    if hv : v < V then
      if 0 < v then
        let vf : Fin V := ⟨v, hv⟩
        efIff (varAt (st.z vf)) (efXor (varAt (st.linDot vf).sum.out) (varAt (st.gmEpsDiff vf).sum.out))
      else efIff (varAt w0) (varAt w0)
    else .falsum
  let rLoop := wireIdxLoopSY rZ0.w.out tgt V
    (90 * (n + 1) * (V + 1) ^ 2 * cLtwStep) (90 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41)
    (fun ctx' v hv hPr => by
      dsimp only [tgt]; simp only [hv, ↓reduceDIte]
      by_cases hv0 : 0 < v
      · simp only [hv0, ↓reduceIte]
        exact efVertexPosDP ctx' gw0 gw1 st hExt ⟨v, hv⟩ hv0
          (hPr (rZ0.w.preserve (rAZ.hasZero ⟨v, hv⟩ hv)))
      · simp only [hv0, ↓reduceIte]
        have hPos : 1 ≤ 90 * (n + 1) * (V + 1) ^ 2 :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos n)) (Nat.succ_pos _)
        exact (eqvRefl ctx' w0).widen
          (Nat.le_mul_of_pos_left _ hPos)
          (Nat.le_mul_of_pos_left _ hPos))
    V le_rfl
  have h2V : 2 ≤ V := two_le_ltwVerts F
  have hPoly : V * (V * ((n + 1) * (3 * V + 4))) + 105 * (n + 1) * (V + 1) ^ 2 +
      V * (90 * (n + 1) * (V + 1) ^ 2) ≤ 150 * (n + 1) * (V + 1) ^ 3 := by
    have hV1 : V ≤ V + 1 := Nat.le_succ V
    have hAZ1 : V * (V * ((n + 1) * (3 * V + 4))) ≤ 4 * (n + 1) * (V + 1) ^ 3 := by
      have h1 : 3 * V + 4 ≤ 4 * (V + 1) := by omega
      have h2 : V * (V * ((n + 1) * (3 * V + 4))) ≤ (V + 1) * ((V + 1) * ((n + 1) * (4 * (V + 1)))) :=
        Nat.mul_le_mul hV1 (Nat.mul_le_mul hV1 (Nat.mul_le_mul_left _ h1))
      calc _ ≤ (V + 1) * ((V + 1) * ((n + 1) * (4 * (V + 1)))) := h2
        _ = 4 * (n + 1) * (V + 1) ^ 3 := by ring
    have hZ01 : 105 * (n + 1) * (V + 1) ^ 2 ≤ 35 * (n + 1) * (V + 1) ^ 3 := by
      have h3 : 3 ≤ V + 1 := by omega
      calc 105 * (n + 1) * (V + 1) ^ 2 = 35 * (n + 1) * (V + 1) ^ 2 * 3 := by ring
        _ ≤ 35 * (n + 1) * (V + 1) ^ 2 * (V + 1) := Nat.mul_le_mul_left _ h3
        _ = 35 * (n + 1) * (V + 1) ^ 3 := by ring
    have hL1 : V * (90 * (n + 1) * (V + 1) ^ 2) ≤ 90 * (n + 1) * (V + 1) ^ 3 := by
      calc V * (90 * (n + 1) * (V + 1) ^ 2) ≤ (V + 1) * (90 * (n + 1) * (V + 1) ^ 2) :=
          Nat.mul_le_mul_right _ hV1
        _ = 90 * (n + 1) * (V + 1) ^ 3 := by ring
    calc V * (V * ((n + 1) * (3 * V + 4))) + 105 * (n + 1) * (V + 1) ^ 2 +
          V * (90 * (n + 1) * (V + 1) ^ 2)
        ≤ 4 * (n + 1) * (V + 1) ^ 3 + 35 * (n + 1) * (V + 1) ^ 3 +
          90 * (n + 1) * (V + 1) ^ 3 :=
          Nat.add_le_add (Nat.add_le_add hAZ1 hZ01) hL1
      _ = 129 * ((n + 1) * (V + 1) ^ 3) := by ring
      _ ≤ 150 * ((n + 1) * (V + 1) ^ 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 150 * (n + 1) * (V + 1) ^ 3 := by ring
  { ctxOut := rLoop.ctxOut
    idxZero := rZ0.w.idx
    idxDP := fun v => rLoop.idxOut v.val
    preserve := fun h => rLoop.preserve (rZ0.w.preserve (rAZ.preserve h))
    hasZero0 := rLoop.preserve rZ0.w.hasTarget
    hasDPPos := fun v hv => by
      have hvV : v.val < V := v.isLt
      have h1 := rLoop.hasLine v.val v.isLt
      dsimp only [tgt] at h1
      simp only [hvV, hv, ↓reduceDIte, ↓reduceIte] at h1
      simpa [Fin.eta] using h1
    stepsBound := fvBound3_le rLoop.stepsBound rZ0.w.stepsBound rAZ.stepsBound le_rfl rZ0.hs le_rfl
      (by
        calc _ = (V * (V * ((n + 1) * (3 * V + 4))) + 105 * (n + 1) * (V + 1) ^ 2 +
              V * (90 * (n + 1) * (V + 1) ^ 2)) * cLtwStep := by dsimp only [V]; ring
          _ ≤ 150 * (n + 1) * (V + 1) ^ 3 * cLtwStep := by
              simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwStep hPoly)
    symBound := fvBound3_le rLoop.symBound rZ0.w.symBound rAZ.symBound le_rfl rZ0.hy le_rfl
      (by
        calc _ = (V * (V * ((n + 1) * (3 * V + 4))) + 105 * (n + 1) * (V + 1) ^ 2 +
              V * (90 * (n + 1) * (V + 1) ^ 2)) * cLtwSymM 41 := by dsimp only [V]; ring
          _ ≤ 150 * (n + 1) * (V + 1) ^ 3 * cLtwSymM 41 := by
              simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (cLtwSymM 41) hPoly) }

/-- Bridge the sink vertex `st.z ⟨V - 1, _⟩` to `st.accSum.out` via `st.accGrid`. -/
noncomputable def efAccGridEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (_gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨ltwVerts F - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩))
        (varAt st.accSum.out))
      (20 * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (20 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  have h2V : 2 ≤ V := two_le_ltwVerts F
  let vSnk : Fin V := ⟨V - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hAGV : st.accGrid.Valid c w0 := WireGrid.mono hExt st.accGridValid
  have hAGRowLen : st.accGrid.rowSums.length = V := by
    have h0 := congrArg List.length st.accGridRowElems
    simpa using h0
  let rGrid := eqvGridSumToColTot ctx gw0 st.accSum (WireSum.mono hExt st.accSumValid)
    (by rw [st.accSumElems, finList_length]) st.accGrid hAGV hAGRowLen
    (fun k => (st.sliceDots k).sum)
    (fun k => WireSum.mono hExt (st.sliceDots k).sumValid)
    (fun k => by rw [(st.sliceDots k).sumElems, (st.sliceDots k).lenEq, finList_length])
    (fun k hk => by
      have hkV : k < V := by rw [st.accSumElems, finList_length] at hk; exact hk
      simp [List.getElem_of_eq st.accSumElems _, finList, hkV])
    (fun k hk => by
      have hkV : k < V := by rw [hAGRowLen] at hk; exact hk
      rw [← List.getElem_map (f := WireSum.elems) (h := by simpa using hk)]
      simp only [List.getElem_of_eq st.accGridRowElems _, List.getElem_ofFn, DotVecAt.sumElems])
  let mvCol := st.mvZ.cols vSnk
  have hExtZ : CircExtends st.mvZ.cOut c := st.mvZExt.trans hExt
  have hMvColV : mvCol.sum.Valid c w0 := WireSum.mono hExtZ mvCol.sumValid
  have hColTotV : st.accGrid.colTot.Valid c w0 := ltwColTot_valid_of_valid hAGV
  have hColTotLen : st.accGrid.colTot.elems.length = V := by
    rw [ltwColTot_elems_of_valid hAGV, List.length_map, st.accGridColsLen]
  have hMvColLen : mvCol.sum.elems.length = V := by
    rw [mvCol.sumElems, mvCol.lenEq, finList_length]
  let colTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun u =>
    if hu : u < st.accGrid.colTot.elems.length then
      efIff (varAt (st.accGrid.colTot.elems[u]'hu)) (varAt (mvCol.sum.elems[u]'(by omega)))
    else .falsum
  let rCols := wireIdxLoopSY rGrid.w.out colTgt V ((2 * V + 7) * cLtwStep) ((2 * V + 7) * cLtwSymM 41)
    (fun ctx' u hu _ => by
      have huCT : u < st.accGrid.colTot.elems.length := by rw [hColTotLen]; exact hu
      have huG : u < st.accGrid.cols.length := by rw [st.accGridColsLen]; exact hu
      have huM : u < mvCol.sum.elems.length := by rw [hMvColLen]; exact hu
      dsimp only [colTgt]; simp only [huCT, ↓reduceDIte]
      have heCT : st.accGrid.colTot.elems[u]'huCT = (st.accGrid.cols[u]'huG).out := by
        rw [List.getElem_of_eq (ltwColTot_elems_of_valid hAGV) huCT]; simp
      let uf : Fin V := ⟨u, hu⟩
      have hGColV : (st.accGrid.cols[u]'huG).Valid c w0 := WireGrid.cols_valid_of_valid hAGV u huG
      have hGColLen : (st.accGrid.cols[u]'huG).elems.length = V := by
        rw [st.accGridColElems u huG, List.length_map, List.length_ofFn]
      have hSigV : (st.sigma uf).Valid c w0 := WireSum.mono hExt (st.sigmaValid uf)
      have hSigLen : (st.accGrid.cols[u]'huG).elems.length = (st.sigma uf).elems.length := by
        rw [hGColLen, st.sigmaElems, finList_length]
      let cW := z2Wire w0 w1 (EABP.invSeries (ltwEABP F).epsMat uf vSnk)
      let scTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun k =>
        if hk : k < (st.accGrid.cols[u]'huG).elems.length then
          efIff (varAt ((st.accGrid.cols[u]'huG).elems[k]'hk))
            (efAnd (varAt ((st.sigma uf).elems[k]'(by omega))) (varAt cW))
        else .falsum
      let rScEls := wireIdxLoopSY ctx' scTgt V cLtwStep (cLtwSymM 41)
        (fun ctx'' k hk _ => by
          have hkC : k < (st.accGrid.cols[u]'huG).elems.length := by rw [hGColLen]; exact hk
          dsimp only [scTgt]; simp only [hkC, ↓reduceDIte]
          let kf : Fin V := ⟨k, hk⟩
          have hkP : u < (st.sliceDots kf).prods.length := by
            rw [(st.sliceDots kf).lenEq, finList_length]; exact hu
          have heEnt : (st.accGrid.cols[u]'huG).elems[k]'hkC =
              (st.sliceDots kf).prods.getD u w0 := by
            rw [List.getElem_of_eq (st.accGridColElems u huG) hkC]
            simp [List.getElem_map, List.getElem_ofFn, kf]
          have hDotG := ((st.sliceDots kf).gatesOk u hkP).mono hExt
          have hProd : (st.sliceDots kf).prods.getD u w0 = (st.sliceDots kf).prods[u]'hkP := by
            simp [List.getD_eq_getElem?_getD, hkP]
          have huV : u < ltwVerts F := hu
          have hX1 : (finList (st.shared.sWires k (Nat.le_of_lt kf.isLt))).getD u 0 =
              (st.sigma uf).elems[k]'(by omega) := by
            simp [finList, List.getD_eq_getElem?_getD, huV,
              List.getElem_of_eq (st.sigmaElems uf) _, kf, uf]
          have hX2 : (finList fun q =>
              z2Wire w0 w1 ((ltwToHomogSlice F V).acceptVec q)).getD u 0 = cW := by
            have hSnk : (⟨ltwVerts F - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin V) =
                vSnk := Fin.ext rfl
            simp [finList, List.getD_eq_getElem?_getD, huV, uf, cW, ltwToHomogSlice,
              EABP.toHomogSlice, hSnk]
          rw [hX1, hX2] at hDotG
          have hgAnd : IsGateAt c ((st.accGrid.cols[u]'huG).elems[k]'hkC)
              (.and ((st.sigma uf).elems[k]'(by omega)) cW) := by
            rw [heEnt, hProd]; exact hDotG
          exact EqvRes.ofWP (efUnfoldGate ctx'' hgAnd) (Nat.zero_le _) (Nat.zero_le _))
        V le_rfl
      have hScEq : ∀ (k : Nat) (hk : k < (st.accGrid.cols[u]'huG).elems.length),
          rScEls.ctxOut.b.HasLine (rScEls.idxOut k)
            (efIff (varAt ((st.accGrid.cols[u]'huG).elems[k]'hk))
              (efAnd (varAt ((st.sigma uf).elems[k]'(by omega))) (varAt cW))) := fun k hk => by
        have hkV : k < V := by rw [hGColLen] at hk; exact hk
        have h1 := rScEls.hasLine k hkV
        dsimp only [scTgt] at h1; simp only [hk, ↓reduceDIte] at h1; exact h1
      let rScale := eqvSumScaleRight rScEls.ctxOut gw0 cW hSigV hGColV hSigLen rScEls.idxOut hScEq
      let rRef := eqvRefl rScale.w.out (st.sigma uf).out
      have huMP : u < mvCol.prods.length := by rw [mvCol.lenEq, finList_length]; exact hu
      have hgMv := (mvCol.gatesOk u huMP).mono hExtZ
      have huV : u < ltwVerts F := hu
      have hXM1 : (finList fun q => (st.sigma q).out).getD u 0 = (st.sigma uf).out := by
        simp [finList, List.getD_eq_getElem?_getD, huV, uf]
      have hXM2 : (finList fun q => z2Wire w0 w1
          ((EABP.invSeries (ltwEABP F).epsMat) q vSnk)).getD u 0 = cW := by
        simp [finList, List.getD_eq_getElem?_getD, huV, uf, cW]
      rw [hXM1, hXM2] at hgMv
      have hgMv' : IsGateAt c (mvCol.sum.elems[u]'huM) (.and (st.sigma uf).out cW) := by
        simp only [List.getElem_of_eq mvCol.sumElems _]; exact hgMv
      let rBr := efWireAndRightBridge rRef.w.out hgMv' (rRef.w.preserve rScale.w.hasTarget)
        rRef.w.hasTarget
      let rTail : EqvRes rScEls.ctxOut
          (efIff (varAt (st.accGrid.colTot.elems[u]'huCT)) (varAt (mvCol.sum.elems[u]'huM)))
          ((V + 7) * cLtwStep) ((V + 7) * cLtwSymM 41) :=
        ((rScale.bind (rRef.bind rBr)).cast
          (congrArg (fun x => efIff (varAt x) (varAt (mvCol.sum.elems[u]'huM))) heCT.symm)).widen
          (le_of_eq (calc ((st.accGrid.cols[u]'huG).elems.length + 1) * cLtwStep +
                (cLtwStep + 5 * cLtwStep)
              = (V + 1) * cLtwStep + (cLtwStep + 5 * cLtwStep) := by rw [hGColLen]
            _ = (V + 7) * cLtwStep := by dsimp only [V]; ring))
          (le_of_eq (calc ((st.accGrid.cols[u]'huG).elems.length + 1) * cLtwSymM 41 +
                (cLtwSymM 41 + 5 * cLtwSymM 41)
              = (V + 1) * cLtwSymM 41 + (cLtwSymM 41 + 5 * cLtwSymM 41) := by rw [hGColLen]
            _ = (V + 7) * cLtwSymM 41 := by dsimp only [V]; ring))
      exact EqvRes.ofWP
        { out := rTail.w.out
          idx := rTail.w.idx
          hasTarget := rTail.w.hasTarget
          preserve := fun h => rTail.w.preserve (rScEls.preserve h)
          stepDelta := (2 * V + 7) * cLtwStep
          symDelta := (2 * V + 7) * cLtwSymM 41
          stepsBound := fvBound2_le rTail.w.stepsBound rScEls.stepsBound le_rfl rTail.hs
            (by dsimp only [V]; exact le_of_eq (by ring))
          symBound := fvBound2_le rTail.w.symBound rScEls.symBound le_rfl rTail.hy
            (by dsimp only [V]; exact le_of_eq (by ring)) } le_rfl le_rfl)
    V le_rfl
  have hColEq : ∀ (u : Nat) (hu : u < st.accGrid.colTot.elems.length),
      rCols.ctxOut.b.HasLine (rCols.idxOut u)
        (efIff (varAt (st.accGrid.colTot.elems[u]'hu)) (varAt (mvCol.sum.elems[u]'(by omega)))) :=
    fun u hu => by
      have huV : u < V := by rw [hColTotLen] at hu; exact hu
      have h1 := rCols.hasLine u huV
      dsimp only [colTgt] at h1; simp only [hu, ↓reduceDIte] at h1; exact h1
  let rCong := eqvSumCongr rCols.ctxOut hColTotV hMvColV (by omega) rCols.idxOut hColEq
  let rTr := eqvTrans rCong.w.out (rCong.w.preserve (rCols.preserve rGrid.w.hasTarget))
    rCong.w.hasTarget
  let rSym := eqvSymm rTr.w.out rTr.w.hasTarget
  have hPoly : (V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1 ≤ 20 * (V + 1) ^ 2 := by
    have hl : (V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1 =
        5 * (V * V) + 17 * V + 9 := by ring
    have hr : 20 * (V + 1) ^ 2 = 20 * (V * V) + 40 * V + 20 := by ring
    rw [hl, hr]; omega
  let wp : WirePushed ctx (efIff (varAt (st.z vSnk)) (varAt st.accSum.out)) :=
    { out := rSym.w.out
      idx := rSym.w.idx
      hasTarget := by simpa [CircLayerState.z, mvCol, vSnk] using rSym.w.hasTarget
      preserve := fun h => rSym.w.preserve (rTr.w.preserve (rCong.w.preserve (rCols.preserve
        (rGrid.w.preserve h))))
      stepDelta := 20 * (V + 1) ^ 2 * cLtwStep
      symDelta := 20 * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := fvBound4_le rSym.w.stepsBound
        (fvBound2_le rTr.w.stepsBound rCong.w.stepsBound
          (by simpa [hColTotLen] using rCong.hs) rTr.hs le_rfl)
        rCols.stepsBound rGrid.w.stepsBound rGrid.hs le_rfl le_rfl rSym.hs
        (by
          calc _ = ((V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1) * cLtwStep := by
                dsimp only [V]; ring
            _ ≤ 20 * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hPoly)
      symBound := fvBound4_le rSym.w.symBound
        (fvBound2_le rTr.w.symBound rCong.w.symBound
          (by simpa [hColTotLen] using rCong.hy) rTr.hy le_rfl)
        rCols.symBound rGrid.w.symBound rGrid.hy le_rfl le_rfl rSym.hy
        (by
          calc _ = ((V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1) * cLtwSymM 41 := by
                dsimp only [V]; ring
            _ ≤ 20 * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hPoly) }
  EqvRes.ofWP wp le_rfl le_rfl

/-! ## Section 3: Structural Formula Embedding Bridge `efEmbedBridge` -/

/-- Lightweight witness holding the derived DP equations in `ctx` for `st`. -/
private structure DPLines {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) where
  idxZero : Nat
  idxDP : Fin (ltwVerts F) → Nat
  hasZero0 : ctx.b.HasLine idxZero
    (efIff (varAt (st.z ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩)) (varAt w1))
  hasDPPos : ∀ v : Fin (ltwVerts F), 0 < v.val →
    ctx.b.HasLine (idxDP v)
      (efIff (varAt (st.z v))
        (efXor (varAt (st.linDot v).sum.out) (varAt (st.gmEpsDiff v).sum.out)))

private def DPLines.ofAllDP {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} (dp : AllDPRes ctx0 st) :
    DPLines dp.ctxOut st where
  idxZero := dp.idxZero
  idxDP := dp.idxDP
  hasZero0 := dp.hasZero0
  hasDPPos := dp.hasDPPos

private def DPLines.mono {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx ctx' : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires}
    (hp : ∀ {i φ}, ctx.b.HasLine i φ → ctx'.b.HasLine i φ)
    (dp : DPLines ctx st) : DPLines ctx' st where
  idxZero := dp.idxZero
  idxDP := dp.idxDP
  hasZero0 := hp dp.hasZero0
  hasDPPos := fun v hv => hp (dp.hasDPPos v hv)

private noncomputable def efStepZeroAndSingleEps {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v u0 : Fin (ltwVerts F)) {iDP : Nat}
    (hDP : ctx.b.HasLine iDP
      (efIff (varAt (st.z v)) (efXor (varAt (st.linDot v).sum.out) (varAt (st.gmEpsDiff v).sum.out))))
    (hLinZ : ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u v = 0)
    (hEpsOne : (ltwEABP F).eps u0 v = 1)
    (hEpsOther : ∀ u : Fin (ltwVerts F), u ≠ u0 → (ltwEABP F).eps u v = 0) :
    EqvRes ctx (efIff (varAt (st.z v)) (varAt (st.z u0)))
      (20 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (20 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let rLD := efLinDotZeroAtVertex ctx gw0 gw1 st hExt v hLinZ
  let rED := efEpsSingleAtVertex rLD.w.out gw0 gw1 st hExt v u0 hEpsOne hEpsOther
  let rCg := eqvFormXorCongr rED.w.out (rED.w.preserve rLD.w.hasTarget) rED.w.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rTr := eqvFormTrans rCg.w.out (rCg.w.preserve (rED.w.preserve (rLD.w.preserve hDP)))
    rCg.w.hasTarget (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rFin := eqvCancelXorLeftZeroForm rTr.w.out gw0 (varAt (st.z u0)) rTr.w.hasTarget (by simp)
  let rAll := rLD.bind (rED.bind (rCg.bind (rTr.bind rFin)))
  have hPoly : 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3 ≤ 20 * (n + 1) * (V + 1) ^ 2 := by
    have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
    have h1 : 3 * (V + 1) + 3 ≤ 6 * (V + 1) ^ 2 := by
      have h2V : 2 ≤ V := two_le_ltwVerts F
      have hV2e : (V + 1) ^ 2 = V * V + 2 * V + 1 := by ring
      rw [hV2e]; omega
    have h2 : 6 * (V + 1) ^ 2 ≤ 6 * (n + 1) * (V + 1) ^ 2 := by
      calc 6 * (V + 1) ^ 2 = 6 * 1 * (V + 1) ^ 2 := by ring
        _ ≤ 6 * (n + 1) * (V + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
    have h3 : 3 * (V + 1) + 3 ≤ 6 * (n + 1) * (V + 1) ^ 2 := le_trans h1 h2
    calc 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3
        = 12 * (n + 1) * (V + 1) ^ 2 + (3 * (V + 1) + 3) := by ring
      _ ≤ 12 * (n + 1) * (V + 1) ^ 2 + 6 * (n + 1) * (V + 1) ^ 2 := Nat.add_le_add le_rfl h3
      _ = 18 * ((n + 1) * (V + 1) ^ 2) := by ring
      _ ≤ 20 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 20 * (n + 1) * (V + 1) ^ 2 := by ring
  rAll.widen
    (calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwStep := by dsimp only [V]; ring
      _ ≤ 20 * (n + 1) * (V + 1) ^ 2 * cLtwStep := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwStep hPoly)
    (calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwSymM 41 := by dsimp only [V]; ring
      _ ≤ 20 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (cLtwSymM 41) hPoly)

private noncomputable def efEmbedConst {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (dp : DPLines ctx st) (k : ZMod 2) {off : Nat}
    (hOff : off + ltwVerts (.const k) ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) (.const k) off hOff)
    {wG : Nat} (hW : NCFormulaWireAt c w0 w1 xWires (.const k) wG) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨off + ltwVerts (.const (n := n) k) - 1,
          by simp only [ltwVerts] at hOff ⊢; omega⟩))
        (efAnd (varAt (st.z ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)) (varAt wG)))
      (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeStep)
      (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeSym) := by
  let V := ltwVerts F
  let vOff : Fin V := ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩
  let vExit : Fin V := ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩
  have hExitEq : (⟨off + ltwVerts (.const (n := n) k) - 1,
      by simp only [ltwVerts] at hOff ⊢; omega⟩ : Fin V) =
      vExit := Fin.ext (by simp [ltwVerts, vExit])
  have hwGEq : wG = z2Wire w0 w1 k := hW
  have hDP := dp.hasDPPos vExit (by simp [vExit])
  have hLinZ : ∀ (i : Fin n) (u : Fin V), (ltwEABP F).lin i u vExit = 0 := fun i u => by
    let v1c : Fin (ltwVerts (.const (n := n) k)) := ⟨1, by simp [ltwVerts]⟩
    have hT : vExit = ⟨off + v1c.val, by simp only [ltwVerts, v1c] at hOff ⊢; omega⟩ := Fin.ext rfl
    rw [hT]
    by_cases hu : u.val < off ∨ off + ltwVerts (.const (n := n) k) ≤ u.val
    · exact (hE.outsideZero u v1c Nat.zero_lt_one hu).2 i
    · have huRange : off ≤ u.val ∧ u.val < off + 2 := by simp [ltwVerts] at hu; omega
      let u' : Fin (ltwVerts (.const (n := n) k)) := ⟨u.val - off, by simp [ltwVerts]; omega⟩
      have huEq : u = ⟨off + u'.val, by dsimp only [u']; simp only [ltwVerts] at hOff huRange ⊢; omega⟩ :=
        Fin.ext (by simp [u']; omega)
      rw [huEq, hE.linInside i u' v1c]; rfl
  by_cases hk0 : k = 0
  · subst hk0
    have hEpsZ : ∀ u : Fin V, (ltwEABP F).eps u vExit = 0 := fun u => by
      let v1c : Fin (ltwVerts (.const (n := n) 0)) := ⟨1, by simp [ltwVerts]⟩
      have hT : vExit = ⟨off + v1c.val, by simp only [ltwVerts, v1c] at hOff ⊢; omega⟩ :=
        Fin.ext rfl
      rw [hT]
      by_cases hu : u.val < off ∨ off + ltwVerts (.const (n := n) 0) ≤ u.val
      · exact (hE.outsideZero u v1c Nat.zero_lt_one hu).1
      · have huRange : off ≤ u.val ∧ u.val < off + 2 := by simp [ltwVerts] at hu; omega
        let u' : Fin (ltwVerts (.const (n := n) 0)) := ⟨u.val - off, by simp [ltwVerts]; omega⟩
        have huEq : u = ⟨off + u'.val, by dsimp only [u']; simp only [ltwVerts] at hOff huRange ⊢; omega⟩ :=
          Fin.ext (by simp [u']; omega)
        rw [huEq, hE.epsInside u' v1c]
        simp [ltwEABP, ltwEabpConst]
    have rAll : EqvRes ctx (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt w0)))
        (100 * (n + 1) * (V + 1) ^ 2 * cLtwStep) (100 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41) :=
      let rLD := efLinDotZeroAtVertex ctx gw0 gw1 st hExt vExit hLinZ
      let rED := efEpsZeroAtVertex rLD.w.out gw0 st hExt vExit hEpsZ
      let rCg := eqvFormXorCongr rED.w.out (rED.w.preserve rLD.w.hasTarget) rED.w.hasTarget
        (by simp) (by simp) (by simp) (by simp)
      let rU0 := eqvUnfold rCg.w.out gw0
      let rU0S := eqvFormSymm rU0.w.out rU0.w.hasTarget (by simp) (by simp)
      let rSelf := EqvRes.ofWP (efFormXorSelf rU0S.w.out (varAt w0) (by simp))
        cSchemaStep_le_cLtw cWireSym_le_cLtw
      let rZ0 := eqvFormTrans rSelf.w.out rSelf.w.hasTarget (rSelf.w.preserve rU0S.w.hasTarget)
        (by simp [formSize_efXor]) (by simp) (by simp)
      let rT1 := eqvFormTrans rZ0.w.out
        (rZ0.w.preserve (rSelf.w.preserve (rU0S.w.preserve (rU0.w.preserve rCg.w.hasTarget))))
        rZ0.w.hasTarget (by simp [formSize_efXor]) (by simp [formSize_efXor]) (by simp)
      let rT2 := eqvFormTrans rT1.w.out
        (rT1.w.preserve (rZ0.w.preserve (rSelf.w.preserve (rU0S.w.preserve (rU0.w.preserve
          (rCg.w.preserve (rED.w.preserve (rLD.w.preserve hDP))))))))
        rT1.w.hasTarget (by simp) (by simp [formSize_efXor]) (by simp)
      let rAz := eqvFormAndZeroRight rT2.w.out gw0 (st.z vOff)
      let rAzS := eqvFormSymm rAz.w.out rAz.w.hasTarget (by simp [formSize_efAnd]) (by simp)
      let rFin := eqvFormTrans rAzS.w.out (rAzS.w.preserve (rAz.w.preserve rT2.w.hasTarget))
        rAzS.w.hasTarget (by simp) (by simp) (by simp [formSize_efAnd])
      let rComb := rLD.bind (rED.bind (rCg.bind (rU0.bind (rU0S.bind (rSelf.bind (rZ0.bind
        (rT1.bind (rT2.bind (rAz.bind (rAzS.bind rFin))))))))))
      have hPoly : 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 14 ≤
          100 * (n + 1) * (V + 1) ^ 2 := by
        have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
        have hV1 : V + 1 ≤ (n + 1) * (V + 1) ^ 2 :=
          le_trans (Nat.le_self_pow (by decide) (V + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
        have h14 : 14 ≤ 14 * ((n + 1) * (V + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos n) hV2)
        have h3 : 3 * (V + 1) ≤ 3 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_left _ hV1
        calc 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 14
            ≤ 12 * ((n + 1) * (V + 1) ^ 2) + 3 * ((n + 1) * (V + 1) ^ 2) +
                14 * ((n + 1) * (V + 1) ^ 2) := by
              rw [Nat.mul_assoc 12]; exact Nat.add_le_add (Nat.add_le_add le_rfl h3) h14
          _ = 29 * ((n + 1) * (V + 1) ^ 2) := by ring
          _ ≤ 100 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 100 * (n + 1) * (V + 1) ^ 2 := by ring
      rComb.widen
        (by
          calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 14) * cLtwStep := by
                dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwStep := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwStep hPoly)
        (by
          calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 14) * cLtwSymM 41 := by
                dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (cLtwSymM 41) hPoly)
    exact (rAll.toBridge).cast (by rw [hExitEq, hwGEq]; simp [z2Wire, vOff])
  · have hk1 : k = 1 := by
      fin_cases k
      · exact absurd rfl hk0
      · rfl
    subst hk1
    have hEpsOne : (ltwEABP F).eps vOff vExit = 1 := by
      let v0c : Fin (ltwVerts (.const (n := n) 1)) := ⟨0, by simp [ltwVerts]⟩
      let v1c : Fin (ltwVerts (.const (n := n) 1)) := ⟨1, by simp [ltwVerts]⟩
      have hT1 : vOff = ⟨off + v0c.val, by simp only [ltwVerts, v0c] at hOff ⊢; omega⟩ :=
        Fin.ext rfl
      have hT2 : vExit = ⟨off + v1c.val, by simp only [ltwVerts, v1c] at hOff ⊢; omega⟩ :=
        Fin.ext rfl
      rw [hT1, hT2, hE.epsInside v0c v1c]
      rfl
    have hEpsOther : ∀ u : Fin V, u ≠ vOff → (ltwEABP F).eps u vExit = 0 := fun u huNe => by
      let v1c : Fin (ltwVerts (.const (n := n) 1)) := ⟨1, by simp [ltwVerts]⟩
      have hT : vExit = ⟨off + v1c.val, by simp only [ltwVerts, v1c] at hOff ⊢; omega⟩ :=
        Fin.ext rfl
      rw [hT]
      by_cases hu : u.val < off ∨ off + ltwVerts (.const (n := n) 1) ≤ u.val
      · exact (hE.outsideZero u v1c Nat.zero_lt_one hu).1
      · have huRange : off ≤ u.val ∧ u.val < off + 2 := by simp [ltwVerts] at hu; omega
        have hu1 : u.val ≠ off := fun h => huNe (Fin.ext h)
        let u' : Fin (ltwVerts (.const (n := n) 1)) := ⟨u.val - off, by simp [ltwVerts]; omega⟩
        have huEq : u = ⟨off + u'.val, by dsimp only [u']; simp only [ltwVerts] at hOff huRange ⊢; omega⟩ :=
          Fin.ext (by simp [u']; omega)
        rw [huEq, hE.epsInside u' v1c]
        have hu'1 : u'.val ≠ 0 := by simp [u']; omega
        dsimp only [ltwEABP, ltwEabpConst]
        simp [hu'1]
    have rAll : EqvRes ctx (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt w1)))
        (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeStep)
        (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeSym) :=
      let rSt := (efStepZeroAndSingleEps ctx gw0 gw1 st hExt vExit vOff hDP hLinZ hEpsOne
        hEpsOther).toBridge
      let rA1 := efFormAndConst1Right_ltw rSt.w.out gw1 (st.z vOff)
      let rA1S := (eqvFormSymm rA1.w.out rA1.w.hasTarget (by simp [formSize_efAnd]) (by simp)).toBridge1
      let rFin := (eqvFormTrans rA1S.w.out (rA1S.w.preserve (rA1.w.preserve rSt.w.hasTarget))
        rA1S.w.hasTarget (by simp) (by simp) (by simp [formSize_efAnd])).toBridge1
      have hPoly : 20 * (n + 1) * (V + 1) ^ 2 + 3 ≤ 100 * (n + 1) * (V + 1) ^ 2 := by
        have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
        have h3 : 3 ≤ 3 * ((n + 1) * (V + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos n) hV2)
        calc 20 * (n + 1) * (V + 1) ^ 2 + 3
            ≤ 20 * ((n + 1) * (V + 1) ^ 2) + 3 * ((n + 1) * (V + 1) ^ 2) := by
              rw [Nat.mul_assoc 20]; exact Nat.add_le_add le_rfl h3
          _ = 23 * ((n + 1) * (V + 1) ^ 2) := by ring
          _ ≤ 100 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 100 * (n + 1) * (V + 1) ^ 2 := by ring
      (rSt.bind (rA1.bind (rA1S.bind rFin))).widen
        (by
          calc _ = (20 * (n + 1) * (V + 1) ^ 2 + 3) * cLtwBridgeStep := by dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeStep := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwBridgeStep hPoly)
        (by
          calc _ = (20 * (n + 1) * (V + 1) ^ 2 + 3) * cLtwBridgeSym := by dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeSym := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwBridgeSym hPoly)
    exact rAll.cast (by rw [hExitEq, hwGEq]; simp [z2Wire, vOff])

private noncomputable def efEmbedVar {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (dp : DPLines ctx st) (i : Fin n) {off : Nat}
    (hOff : off + ltwVerts (.var i) ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) (.var i) off hOff)
    {wG : Nat} (hW : NCFormulaWireAt c w0 w1 xWires (.var i) wG) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨off + ltwVerts (.var i) - 1,
          by simp only [ltwVerts] at hOff ⊢; omega⟩))
        (efAnd (varAt (st.z ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)) (varAt wG)))
      (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeStep)
      (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeSym) := by
  let V := ltwVerts F
  let vOff : Fin V := ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩
  let vExit : Fin V := ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩
  have hExitEq : (⟨off + ltwVerts (.var i) - 1, by simp only [ltwVerts] at hOff ⊢; omega⟩ : Fin V) =
      vExit := Fin.ext (by simp [ltwVerts, vExit])
  have hwGEq : wG = xWires i := hW
  have hDP := dp.hasDPPos vExit (by simp [vExit])
  have hEpsZ : ∀ u : Fin V, (ltwEABP F).eps u vExit = 0 := fun u => by
    let v1v : Fin (ltwVerts (.var i)) := ⟨1, by simp [ltwVerts]⟩
    have hT : vExit = ⟨off + v1v.val, by simp only [ltwVerts, v1v] at hOff ⊢; omega⟩ := Fin.ext rfl
    rw [hT]
    by_cases hu : u.val < off ∨ off + ltwVerts (.var i) ≤ u.val
    · exact (hE.outsideZero u v1v Nat.zero_lt_one hu).1
    · have huRange : off ≤ u.val ∧ u.val < off + 2 := by simp [ltwVerts] at hu; omega
      let u' : Fin (ltwVerts (.var i)) := ⟨u.val - off, by simp [ltwVerts]; omega⟩
      have huEq : u = ⟨off + u'.val, by dsimp only [u']; simp only [ltwVerts] at hOff huRange ⊢; omega⟩ :=
        Fin.ext (by simp [u']; omega)
      rw [huEq, hE.epsInside u' v1v]; rfl
  have hLinOne : (ltwEABP F).lin i vOff vExit = 1 := by
    let v0v : Fin (ltwVerts (.var i)) := ⟨0, by simp [ltwVerts]⟩
    let v1v : Fin (ltwVerts (.var i)) := ⟨1, by simp [ltwVerts]⟩
    have hT1 : vOff = ⟨off + v0v.val, by simp only [ltwVerts, v0v] at hOff ⊢; omega⟩ :=
      Fin.ext rfl
    have hT2 : vExit = ⟨off + v1v.val, by simp only [ltwVerts, v1v] at hOff ⊢; omega⟩ :=
      Fin.ext rfl
    rw [hT1, hT2, hE.linInside i v0v v1v]
    dsimp only [ltwEABP, ltwEabpVar]
    split_ifs with h
    · rfl
    · exact absurd ⟨rfl, rfl, rfl⟩ h
  have hLinOther : ∀ (j : Fin n) (u : Fin V), (j ≠ i ∨ u ≠ vOff) →
      (ltwEABP F).lin j u vExit = 0 := fun j u hju => by
    let v1v : Fin (ltwVerts (.var i)) := ⟨1, by simp [ltwVerts]⟩
    have hT : vExit = ⟨off + v1v.val, by simp only [ltwVerts, v1v] at hOff ⊢; omega⟩ := Fin.ext rfl
    rw [hT]
    by_cases hu : u.val < off ∨ off + ltwVerts (.var i) ≤ u.val
    · exact (hE.outsideZero u v1v Nat.zero_lt_one hu).2 j
    · have huRange : off ≤ u.val ∧ u.val < off + 2 := by simp [ltwVerts] at hu; omega
      let u' : Fin (ltwVerts (.var i)) := ⟨u.val - off, by simp [ltwVerts]; omega⟩
      have huEq : u = ⟨off + u'.val, by dsimp only [u']; simp only [ltwVerts] at hOff huRange ⊢; omega⟩ :=
        Fin.ext (by simp [u']; omega)
      rw [huEq, hE.linInside j u' v1v]
      rcases hju with hj | huNe
      · dsimp only [ltwEABP, ltwEabpVar]; simp [hj]
      · have huGe : off ≤ u.val := Nat.le_of_not_lt fun hlt => hu (Or.inl hlt)
        have hu1 : u'.val ≠ 0 := by
          dsimp only [u']; intro he
          exact huNe (Fin.ext (show u.val = vOff.val by dsimp only [vOff]; omega))
        dsimp only [ltwEABP, ltwEabpVar]; simp [hu1]
  let rED := efEpsZeroAtVertex ctx gw0 st hExt vExit hEpsZ
  let ld := st.linDot vExit
  have hLDV : ld.sum.Valid c w0 := WireSum.mono hExt ld.sumValid
  have hLDLen : ld.sum.elems.length = n := by rw [ld.sumElems, ld.lenEq, finList_length]
  let gmI := (st.gmLinC0 i vExit).gm
  have hExtGI : CircExtends gmI.cOut c := (st.gmLinC0 i vExit).ext.trans hExt
  have hGMIv : gmI.finalDot.sum.Valid c w0 := WireSum.mono hExtGI gmI.finalDot.sumValid
  have hGMILen : gmI.finalDot.sum.elems.length = V := by
    rw [gmI.finalDot.sumElems, gmI.finalDot.lenEq, finList_length]
  let gmTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun r =>
    if hr : r < gmI.finalDot.sum.elems.length then
      efIff (varAt (gmI.finalDot.sum.elems[r]'hr)) (varAt (if r = vOff.val then st.z vOff else w0))
    else .falsum
  let rGMEls := wireIdxLoopSY rED.w.out gmTgt V cLtwStep (cLtwSymM 41)
    (fun ctx' r hr _ => by
      have hrG : r < gmI.finalDot.sum.elems.length := by rw [hGMILen]; exact hr
      dsimp only [gmTgt]; simp only [hrG, ↓reduceDIte]
      have hrP : r < gmI.finalDot.prods.length := by rw [← gmI.finalDot.sumElems]; exact hrG
      have hg0 := (gmI.finalDot.gatesOk r hrP).mono hExtGI
      let rf : Fin V := ⟨r, hr⟩
      have hrV : r < ltwVerts F := hr
      have h1 : (finList fun q => ((st.gmLinC0 i vExit).mv.cols q).sum.out).getD r 0 =
          (st.mvZ.cols rf).sum.out := by
        simp [finList, List.getD_eq_getElem?_getD, hrV, rf, (st.gmLinC0 i vExit).mvColOut]
      have h2 : (finList fun q => z2Wire w0 w1 ((ltwEABP F).lin i q vExit)).getD r 0 =
          z2Wire w0 w1 ((ltwEABP F).lin i rf vExit) := by
        simp [finList, List.getD_eq_getElem?_getD, hrV, rf]
      rw [h1, h2] at hg0
      have hg1 : IsGateAt c (gmI.finalDot.sum.elems[r]'hrG)
          (.and (st.mvZ.cols rf).sum.out (z2Wire w0 w1 ((ltwEABP F).lin i rf vExit))) := by
        simp only [List.getElem_of_eq gmI.finalDot.sumElems _]; exact hg0
      by_cases hrv : r = vOff.val
      · simp only [hrv, ↓reduceIte] at hg1 ⊢
        have hrf : rf = vOff := Fin.ext hrv
        rw [hrf, hLinOne] at hg1
        have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        rw [hzw] at hg1
        exact efWireAndOneRight_ltw ctx' gw1 hg1
      · simp only [hrv, ↓reduceIte] at hg1 ⊢
        have hrf : rf ≠ vOff := fun h => hrv (congrArg Fin.val h)
        rw [hLinOther i rf (Or.inr hrf)] at hg1
        have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
        rw [hzw] at hg1
        exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hGMT : rGMEls.ctxOut.b.HasLine (rGMEls.idxOut vOff.val)
      (efIff (varAt (gmI.finalDot.sum.elems[vOff.val]'(by rw [hGMILen]; exact vOff.isLt)))
        (varAt (st.z vOff))) := by
    have h1 := rGMEls.hasLine vOff.val vOff.isLt
    have hvG : vOff.val < gmI.finalDot.sum.elems.length := by rw [hGMILen]; exact vOff.isLt
    dsimp only [gmTgt] at h1; simp only [hvG, ↓reduceDIte, ↓reduceIte] at h1; exact h1
  have hGMZ : ∀ (r : Nat) (hr : r < gmI.finalDot.sum.elems.length), r ≠ vOff.val →
      rGMEls.ctxOut.b.HasLine (rGMEls.idxOut r)
        (efIff (varAt (gmI.finalDot.sum.elems[r]'hr)) (varAt w0)) := fun r hr hne => by
    have hrV : r < V := by rw [hGMILen] at hr; exact hr
    have h1 := rGMEls.hasLine r hrV
    dsimp only [gmTgt] at h1; simp only [hr, ↓reduceDIte, hne, ↓reduceIte] at h1; exact h1
  let rGMSing := eqvSumSingleTerm rGMEls.ctxOut gw0 hGMIv vOff.val
    (by rw [hGMILen]; exact vOff.isLt) (st.z vOff) rGMEls.idxOut hGMT hGMZ
  let ldTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < ld.sum.elems.length then
      efIff (varAt (ld.sum.elems[j]'hj))
        (varAt (if j = i.val then ld.sum.elems[j]'hj else w0))
    else .falsum
  let rLDEls := wireIdxLoopSY rGMSing.w.out ldTgt n (11 * (V + 1) ^ 2 * cLtwStep)
    (11 * (V + 1) ^ 2 * cLtwSymM 41)
    (fun ctx' j hj _ => by
      have hjL : j < ld.sum.elems.length := by rw [hLDLen]; exact hj
      dsimp only [ldTgt]; simp only [hjL, ↓reduceDIte]
      by_cases hji : j = i.val
      · simp only [hji, ↓reduceIte]
        exact (eqvRefl ctx' _).widen
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
      · simp only [hji, ↓reduceIte]
        let fj : Fin n := ⟨j, hj⟩
        have hfjNe : fj ≠ i := fun h => hji (congrArg Fin.val h)
        let gm := (st.gmLinC0 fj vExit).gm
        have hExtG : CircExtends gm.cOut c := (st.gmLinC0 fj vExit).ext.trans hExt
        have hZero : ∀ r : Fin V, (∑ u : Fin V, EABP.invSeries (ltwEABP F).epsMat r u *
            (ltwEABP F).lin fj u vExit) = 0 := fun r =>
          Finset.sum_eq_zero fun u _ => by rw [hLinOther fj u (Or.inl hfjNe), mul_zero]
        let rG0 := eqvZ2GridZero ctx' gw0 gw1 gm hExtG hZero
        have hjP : j < ld.prods.length := by rw [← ld.sumElems]; exact hjL
        have hg0 := (ld.gatesOk j hjP).mono hExt
        have h1 : (finList fun q => (st.gmLinC0 q vExit).gm.finalDot.sum.out).getD j 0 =
            gm.finalDot.sum.out := by simp [finList, List.getD_eq_getElem?_getD, hj, fj, gm]
        have h2 : (finList xWires).getD j 0 = xWires fj := by
          simp [finList, List.getD_eq_getElem?_getD, hj, fj]
        have hg1 : IsGateAt c (ld.sum.elems[j]'hjL) (.and gm.finalDot.sum.out (xWires fj)) := by
          rw [h1, h2] at hg0
          simp only [List.getElem_of_eq ld.sumElems _]; exact hg0
        let rAnd := eqvAndLeftZero rG0.w.out gw0 hg1 rG0.w.hasTarget
        have hPoly : 6 * (V * V) + 7 * V + 3 * V + 7 + 2 ≤ 11 * (V + 1) ^ 2 := by
          have hV2 : 11 * (V + 1) ^ 2 = 11 * (V * V) + 22 * V + 11 := by ring
          rw [hV2]; omega
        exact (rG0.bind rAnd).widen
          (calc _ = (6 * (V * V) + 7 * V + 3 * V + 7 + 2) * cLtwStep := by dsimp only [V]; ring
            _ ≤ 11 * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hPoly)
          (calc _ = (6 * (V * V) + 7 * V + 3 * V + 7 + 2) * cLtwSymM 41 := by dsimp only [V]; ring
            _ ≤ 11 * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hPoly))
    n le_rfl
  have hLDT : rLDEls.ctxOut.b.HasLine (rLDEls.idxOut i.val)
      (efIff (varAt (ld.sum.elems[i.val]'(by rw [hLDLen]; exact i.isLt)))
        (varAt (ld.sum.elems[i.val]'(by rw [hLDLen]; exact i.isLt)))) := by
    have h1 := rLDEls.hasLine i.val i.isLt
    have hiL : i.val < ld.sum.elems.length := by rw [hLDLen]; exact i.isLt
    dsimp only [ldTgt] at h1; simp only [hiL, ↓reduceDIte, ↓reduceIte] at h1; exact h1
  have hLDZ : ∀ (j : Nat) (hj : j < ld.sum.elems.length), j ≠ i.val →
      rLDEls.ctxOut.b.HasLine (rLDEls.idxOut j)
        (efIff (varAt (ld.sum.elems[j]'hj)) (varAt w0)) := fun j hj hne => by
    have hjN : j < n := by rw [hLDLen] at hj; exact hj
    have h1 := rLDEls.hasLine j hjN
    dsimp only [ldTgt] at h1; simp only [hj, ↓reduceDIte, hne, ↓reduceIte] at h1; exact h1
  let hiL : i.val < ld.sum.elems.length := by rw [hLDLen]; exact i.isLt
  let rLDSing := eqvSumSingleTerm rLDEls.ctxOut gw0 hLDV i.val hiL
    (ld.sum.elems[i.val]'hiL) rLDEls.idxOut hLDT hLDZ
  have hiLP : i.val < ld.prods.length := by rw [← ld.sumElems]; exact hiL
  have hgI0 := (ld.gatesOk i.val hiLP).mono hExt
  have hI1 : (finList fun q => (st.gmLinC0 q vExit).gm.finalDot.sum.out).getD i.val 0 =
      gmI.finalDot.sum.out := by simp [finList, List.getD_eq_getElem?_getD, i.isLt, gmI]
  have hI2 : (finList xWires).getD i.val 0 = xWires i := by
    simp [finList, List.getD_eq_getElem?_getD, i.isLt]
  have hgI : IsGateAt c (ld.sum.elems[i.val]'hiL) (.and gmI.finalDot.sum.out (xWires i)) := by
    rw [hI1, hI2] at hgI0; simp only [List.getElem_of_eq ld.sumElems _]; exact hgI0
  let rUI := eqvUnfold rLDSing.w.out hgI
  let rRx := eqvRefl rUI.w.out (xWires i)
  let rCgAnd := eqvFormAndCongr rRx.w.out
    (rRx.w.preserve (rUI.w.preserve (rLDSing.w.preserve (rLDEls.preserve rGMSing.w.hasTarget))))
    rRx.w.hasTarget (by simp) (by simp) (by simp) (by simp)
  let rTrAnd := eqvFormTrans rCgAnd.w.out
    (rCgAnd.w.preserve (rRx.w.preserve rUI.w.hasTarget)) rCgAnd.w.hasTarget
    (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rTrLD := eqvFormTrans rTrAnd.w.out
    (rTrAnd.w.preserve (rCgAnd.w.preserve (rRx.w.preserve (rUI.w.preserve rLDSing.w.hasTarget))))
    rTrAnd.w.hasTarget (by simp) (by simp) (by simp [formSize_efAnd])
  let rXor := eqvFormXorCongr rTrLD.w.out rTrLD.w.hasTarget
    (rTrLD.w.preserve (rTrAnd.w.preserve (rCgAnd.w.preserve (rRx.w.preserve (rUI.w.preserve
      (rLDSing.w.preserve (rLDEls.preserve (rGMSing.w.preserve (rGMEls.preserve rED.w.hasTarget)))))))))
    (by simp) (by simp) (by simp [formSize_efAnd]) (by simp)
  let rPre := eqvFormTrans rXor.w.out
    (rXor.w.preserve (rTrLD.w.preserve (rTrAnd.w.preserve (rCgAnd.w.preserve (rRx.w.preserve
      (rUI.w.preserve (rLDSing.w.preserve (rLDEls.preserve (rGMSing.w.preserve (rGMEls.preserve
        (rED.w.preserve hDP)))))))))))
    rXor.w.hasTarget (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor, formSize_efAnd])
  let rCan := eqvCancelXorRightZeroForm rPre.w.out gw0 (efAnd (varAt (st.z vOff)) (varAt (xWires i)))
    (by simp [formSize_efAnd]) rPre.w.hasTarget
  let rTail : EqvRes rLDSing.w.out
      (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt (xWires i))))
      (12 * cLtwStep) (12 * cLtwSymM 41) :=
    (rUI.bind (rRx.bind (rCgAnd.bind (rTrAnd.bind (rTrLD.bind
      (rXor.bind (rPre.bind rCan))))))).widen
      (by
        calc _ = 11 * cLtwStep := by ring
          _ ≤ 12 * cLtwStep := Nat.mul_le_mul_right _ (by decide))
      (by
        calc _ = 11 * cLtwSymM 41 := by ring
          _ ≤ 12 * cLtwSymM 41 := Nat.mul_le_mul_right _ (by decide))
  have hPoly : 3 * (V + 1) + V + (V + 1) + n * (11 * (V + 1) ^ 2) + (n + 1) + 12 ≤
      100 * (n + 1) * (V + 1) ^ 2 := by
    have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
    have h2V : 2 ≤ V := two_le_ltwVerts F
    have hV2e : (V + 1) ^ 2 = V * V + 2 * V + 1 := by ring
    have hn1 : n * (11 * (V + 1) ^ 2) ≤ 11 * (n + 1) * (V + 1) ^ 2 := by
      calc _ ≤ (n + 1) * (11 * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ n)
        _ = 11 * (n + 1) * (V + 1) ^ 2 := by ring
    have hSmall : 3 * (V + 1) + V + (V + 1) + (n + 1) + 12 ≤ 20 * (n + 1) * (V + 1) ^ 2 := by
      have ha : 5 * V + 16 ≤ 15 * (V + 1) ^ 2 := by rw [hV2e]; omega
      have hb : 5 * V + 16 ≤ 15 * (n + 1) * (V + 1) ^ 2 := by
        calc _ ≤ 15 * (V + 1) ^ 2 := ha
          _ = 15 * 1 * (V + 1) ^ 2 := by ring
          _ ≤ 15 * (n + 1) * (V + 1) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
      have hc : n + 1 ≤ 5 * (n + 1) * (V + 1) ^ 2 := by
        calc n + 1 ≤ (n + 1) * (V + 1) ^ 2 := Nat.le_mul_of_pos_right _ hV2
          _ ≤ 5 * ((n + 1) * (V + 1) ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
          _ = 5 * (n + 1) * (V + 1) ^ 2 := by ring
      calc 3 * (V + 1) + V + (V + 1) + (n + 1) + 12
          = (5 * V + 16) + (n + 1) := by ring
        _ ≤ 15 * (n + 1) * (V + 1) ^ 2 + 5 * (n + 1) * (V + 1) ^ 2 := Nat.add_le_add hb hc
        _ = 20 * (n + 1) * (V + 1) ^ 2 := by ring
    calc 3 * (V + 1) + V + (V + 1) + n * (11 * (V + 1) ^ 2) + (n + 1) + 12
        = (3 * (V + 1) + V + (V + 1) + (n + 1) + 12) + n * (11 * (V + 1) ^ 2) := by ring
      _ ≤ 20 * (n + 1) * (V + 1) ^ 2 + 11 * (n + 1) * (V + 1) ^ 2 :=
          Nat.add_le_add hSmall hn1
      _ = 31 * ((n + 1) * (V + 1) ^ 2) := by ring
      _ ≤ 100 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 100 * (n + 1) * (V + 1) ^ 2 := by ring
  let wp : WirePushed ctx (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt (xWires i)))) :=
    { out := rTail.w.out
      idx := rTail.w.idx
      hasTarget := rTail.w.hasTarget
      preserve := fun h => rTail.w.preserve (rLDSing.w.preserve (rLDEls.preserve
        (rGMSing.w.preserve (rGMEls.preserve (rED.w.preserve h)))))
      stepDelta := 100 * (n + 1) * (V + 1) ^ 2 * cLtwStep
      symDelta := 100 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := fvBound6_le rTail.w.stepsBound rLDSing.w.stepsBound rLDEls.stepsBound
        rGMSing.w.stepsBound rGMEls.stepsBound rED.w.stepsBound
        rED.hs le_rfl (by simpa [hGMILen] using rGMSing.hs) le_rfl
        (by simpa [hLDLen] using rLDSing.hs) rTail.hs
        (by
          calc _ = (3 * (V + 1) + V + (V + 1) + n * (11 * (V + 1) ^ 2) + (n + 1) + 12) *
                cLtwStep := by dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwStep := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cLtwStep hPoly)
      symBound := fvBound6_le rTail.w.symBound rLDSing.w.symBound rLDEls.symBound
        rGMSing.w.symBound rGMEls.symBound rED.w.symBound
        rED.hy le_rfl (by simpa [hGMILen] using rGMSing.hy) le_rfl
        (by simpa [hLDLen] using rLDSing.hy) rTail.hy
        (by
          calc _ = (3 * (V + 1) + V + (V + 1) + n * (11 * (V + 1) ^ 2) + (n + 1) + 12) *
                cLtwSymM 41 := by dsimp only [V]; ring
            _ ≤ 100 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := by
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (cLtwSymM 41) hPoly) }
  exact ((EqvRes.ofWP wp le_rfl le_rfl).toBridge).cast (by rw [hExitEq, hwGEq])

private lemma fvMulBlock_cases {Vf Vg : Nat} (u : Fin (Vf + Vg)) :
    (∃ a : Fin Vf, u = ⟨a.val, by omega⟩) ∨ (∃ b : Fin Vg, u = ⟨Vf + b.val, by omega⟩) := by
  by_cases hA : u.val < Vf
  · exact Or.inl ⟨⟨u.val, hA⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨u.val - Vf, by omega⟩, Fin.ext (by simp; omega)⟩

private noncomputable def efEmbedMulTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires}
    {vOff vMid vStartG : Fin (ltwVerts F)} {vExitNat : Nat} (hvExit : vExitNat < ltwVerts F)
    {wf wg wG : Nat} (hGate : IsGateAt c wG (.and wf wg))
    {sF kF sSt kSt sG kG : Nat}
    (rF : EqvRes ctx0 (efIff (varAt (st.z vMid)) (efAnd (varAt (st.z vOff)) (varAt wf))) sF kF)
    (rStep : EqvRes rF.w.out (efIff (varAt (st.z vStartG)) (varAt (st.z vMid))) sSt kSt)
    (rG : EqvRes rStep.w.out
      (efIff (varAt (st.z ⟨vExitNat, hvExit⟩)) (efAnd (varAt (st.z vStartG)) (varAt wg))) sG kG) :
    EqvRes rG.w.out (efIff (varAt (st.z ⟨vExitNat, hvExit⟩)) (efAnd (varAt (st.z vOff)) (varAt wG)))
      (12 * cLtwBridgeStep) (12 * cLtwBridgeSym) :=
  let rRw := eqvRefl rG.w.out wg
  let rC1 := eqvFormAndCongr rRw.w.out (rRw.w.preserve (rG.w.preserve rStep.w.hasTarget))
    rRw.w.hasTarget (by simp) (by simp) (by simp) (by simp)
  let rT1 := eqvFormTrans rC1.w.out (rC1.w.preserve (rRw.w.preserve rG.w.hasTarget))
    rC1.w.hasTarget (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rRw2 := eqvRefl rT1.w.out wg
  let rC2 := eqvFormAndCongr rRw2.w.out
    (rRw2.w.preserve (rT1.w.preserve (rC1.w.preserve (rRw.w.preserve
      (rG.w.preserve (rStep.w.preserve rF.w.hasTarget))))))
    rRw2.w.hasTarget (by simp) (by simp) (by simp [formSize_efAnd]) (by simp)
  let rT2 := eqvFormTrans rC2.w.out (rC2.w.preserve (rRw2.w.preserve rT1.w.hasTarget))
    rC2.w.hasTarget (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rMid : EqvRes rG.w.out
      (efIff (varAt (st.z ⟨vExitNat, hvExit⟩))
        (efAnd (efAnd (varAt (st.z vOff)) (varAt wf)) (varAt wg)))
      (6 * cLtwStep) (6 * cLtwSymM 41) :=
    (rRw.bind (rC1.bind (rT1.bind (rRw2.bind (rC2.bind rT2))))).widen
      (le_of_eq (by ring)) (le_of_eq (by ring))
  let rAsc := eqvFormAndAssoc rMid.w.out (varAt (st.z vOff)) (varAt wf) (varAt wg)
    (by simp) (by simp) (by simp)
  let rT3 := eqvFormTrans rAsc.w.out (rAsc.w.preserve rMid.w.hasTarget) rAsc.w.hasTarget
    (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rUg := eqvUnfold rT3.w.out hGate
  let rUgS := eqvFormSymm rUg.w.out rUg.w.hasTarget (by simp) (by simp [formSize_efAnd])
  let rRz := eqvRefl rUgS.w.out (st.z vOff)
  let rC3 := eqvFormAndCongr rRz.w.out rRz.w.hasTarget (rRz.w.preserve rUgS.w.hasTarget)
    (by simp) (by simp [formSize_efAnd]) (by simp) (by simp)
  let rFin := eqvFormTrans rC3.w.out
    (rC3.w.preserve (rRz.w.preserve (rUgS.w.preserve (rUg.w.preserve rT3.w.hasTarget))))
    rC3.w.hasTarget (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rRest : EqvRes rMid.w.out
      (efIff (varAt (st.z ⟨vExitNat, hvExit⟩)) (efAnd (varAt (st.z vOff)) (varAt wG)))
      (6 * cLtwStep) (6 * cLtwSymM 41) :=
    (rAsc.bind (rT3.bind (rUg.bind (rUgS.bind (rRz.bind (rC3.bind rFin)))))).widen
      (le_of_eq (calc cLtwStep + (cLtwStep + (0 + (cLtwStep + (cLtwStep + (cLtwStep + cLtwStep)))))
            = 6 * cLtwStep := by ring))
      (le_of_eq (calc cLtwSymM 41 + (cLtwSymM 41 + (0 + (cLtwSymM 41 +
            (cLtwSymM 41 + (cLtwSymM 41 + cLtwSymM 41))))) = 6 * cLtwSymM 41 := by ring))
  EqvRes.toBridge (k := 12)
    ((rMid.bind rRest).widen
      (by show 6 * cLtwStep + 6 * cLtwStep ≤ 12 * cLtwStep; exact le_of_eq (by ring))
      (by show 6 * cLtwSymM 41 + 6 * cLtwSymM 41 ≤ 12 * cLtwSymM 41; exact le_of_eq (by ring)))

private lemma fvAddBlock_cases {Vf Vg : Nat} (u : Fin (1 + Vf + Vg + 1)) :
    (u = ⟨0, by omega⟩) ∨ (∃ a : Fin Vf, u = ⟨1 + a.val, by omega⟩) ∨
      (∃ b : Fin Vg, u = ⟨1 + Vf + b.val, by omega⟩) ∨ (u = ⟨1 + Vf + Vg, by omega⟩) := by
  by_cases h0 : u.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hA : u.val < 1 + Vf
    · exact Or.inr (Or.inl ⟨⟨u.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
    · by_cases hB : u.val < 1 + Vf + Vg
      · exact Or.inr (Or.inr (Or.inl ⟨⟨u.val - (1 + Vf), by omega⟩, Fin.ext (by simp; omega)⟩))
      · have hsnk : u.val = 1 + Vf + Vg := by omega
        exact Or.inr (Or.inr (Or.inr (Fin.ext hsnk)))

private noncomputable def efEmbedAddSnkCan {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} (hExt : CircExtends st.cOut c)
    {vEndF vEndG vExit : Fin (ltwVerts F)} (hvEndF_lt_G : vEndF.val < vEndG.val)
    {iDP : Nat}
    (hDPExit : ctx.b.HasLine iDP
      (efIff (varAt (st.z vExit))
        (efXor (varAt (st.linDot vExit).sum.out) (varAt (st.gmEpsDiff vExit).sum.out))))
    (hLinSnk : ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vExit = 0)
    (hEpsSnk1 : (ltwEABP F).eps vEndF vExit = 1)
    (hEpsSnk2 : (ltwEABP F).eps vEndG vExit = 1)
    (hEpsSnkO : ∀ u : Fin (ltwVerts F), u ≠ vEndF → u ≠ vEndG → (ltwEABP F).eps u vExit = 0) :
    EqvRes ctx (efIff (varAt (st.z vExit)) (efXor (varAt (st.z vEndF)) (varAt (st.z vEndG))))
      ((12 * (n + 1) * (ltwVerts F + 1) ^ 2 + 3 * (ltwVerts F + 1) + 3) * cLtwStep)
      ((12 * (n + 1) * (ltwVerts F + 1) ^ 2 + 3 * (ltwVerts F + 1) + 3) * cLtwSymM 41) :=
  let V := ltwVerts F
  let rLD := efLinDotZeroAtVertex ctx gw0 gw1 st hExt vExit hLinSnk
  let rED := efEpsTwoAtVertex rLD.w.out gw0 gw1 st hExt vExit vEndF vEndG hvEndF_lt_G
    hEpsSnk1 hEpsSnk2 hEpsSnkO
  let rCgSnk := eqvFormXorCongr rED.w.out (rED.w.preserve rLD.w.hasTarget) rED.w.hasTarget
    (by simp) (by simp) (by simp) (by simp [formSize_efXor])
  let rTrSnk := eqvFormTrans rCgSnk.w.out (rCgSnk.w.preserve (rED.w.preserve
    (rLD.w.preserve hDPExit)))
    rCgSnk.w.hasTarget (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor])
  let rCan := eqvCancelXorLeftZeroForm rTrSnk.w.out gw0
    (efXor (varAt (st.z vEndF)) (varAt (st.z vEndG))) rTrSnk.w.hasTarget
    (by simp [formSize_efXor])
  (rLD.bind (rED.bind (rCgSnk.bind (rTrSnk.bind rCan)))).widen
    (by
      change 12 * (n + 1) * (V + 1) ^ 2 * cLtwStep +
        (3 * (V + 1) * cLtwStep + (cLtwStep + (cLtwStep + cLtwStep))) ≤ _
      calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwStep := by
            dsimp only [V]; ring
        _ ≤ _ := le_rfl)
    (by
      change 12 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 +
        (3 * (V + 1) * cLtwSymM 41 + (cLtwSymM 41 + (cLtwSymM 41 + cLtwSymM 41))) ≤ _
      calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwSymM 41 := by
            dsimp only [V]; ring
        _ ≤ _ := le_rfl)

private noncomputable def efEmbedAddLiftChild {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (wStart wEnd wOff wChild : Nat)
    {iStep iChild : Nat}
    (hStep : ctx.b.HasLine iStep (efIff (varAt wStart) (varAt wOff)))
    (hChild : ctx.b.HasLine iChild (efIff (varAt wEnd) (efAnd (varAt wStart) (varAt wChild)))) :
    EqvRes ctx (efIff (varAt wEnd) (efAnd (varAt wOff) (varAt wChild)))
      (3 * cLtwStep) (3 * cLtwSymM 41) :=
  let rRf := eqvRefl ctx wChild
  let rC := eqvFormAndCongr rRf.w.out (rRf.w.preserve hStep) rRf.w.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rT := eqvFormTrans rC.w.out (rC.w.preserve (rRf.w.preserve hChild)) rC.w.hasTarget
    (by simp) (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  (rRf.bind (rC.bind rT)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efEmbedAddXorTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (wOff wEndF wEndG wExit wf wg : Nat)
    {iCan iF iG : Nat}
    (hCan : ctx.b.HasLine iCan (efIff (varAt wExit) (efXor (varAt wEndF) (varAt wEndG))))
    (hF : ctx.b.HasLine iF (efIff (varAt wEndF) (efAnd (varAt wOff) (varAt wf))))
    (hG : ctx.b.HasLine iG (efIff (varAt wEndG) (efAnd (varAt wOff) (varAt wg)))) :
    EqvRes ctx (efIff (varAt wExit) (efAnd (varAt wOff) (efXor (varAt wf) (varAt wg))))
      (5 * cLtwStep) (5 * cLtwSymM 41) :=
  let rX := eqvFormXorCongr ctx hF hG
    (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
    (by simp [formSize_efAnd]) (by simp [formSize_efAnd])
  let rTrX := eqvFormTrans rX.w.out (rX.w.preserve hCan) rX.w.hasTarget
    (by simp) (by simp [formSize_efXor]) (by simp [formSize_efXor, formSize_efAnd])
  let rDist := eqvFormAndDistribXorLeft rTrX.w.out (varAt wOff) (varAt wf) (varAt wg)
    (by simp) (by simp) (by simp)
  let rDistS := eqvFormSymm rDist.w.out rDist.w.hasTarget
    (by simp [formSize_efAnd, formSize_efXor]) (by simp [formSize_efXor, formSize_efAnd])
  let rTrD := eqvFormTrans rDistS.w.out (rDistS.w.preserve (rDist.w.preserve rTrX.w.hasTarget))
    rDistS.w.hasTarget (by simp) (by simp [formSize_efXor, formSize_efAnd])
    (by simp [formSize_efAnd, formSize_efXor])
  (rX.bind (rTrX.bind (rDist.bind (rDistS.bind rTrD)))).widen
    (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efEmbedAddUnfold {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (wOff wExit wf wg wG : Nat)
    (hGate : IsGateAt c wG (.xor wf wg))
    {iTrD : Nat}
    (hTrD : ctx.b.HasLine iTrD
      (efIff (varAt wExit) (efAnd (varAt wOff) (efXor (varAt wf) (varAt wg))))) :
    EqvRes ctx (efIff (varAt wExit) (efAnd (varAt wOff) (varAt wG)))
      (4 * cLtwStep) (4 * cLtwSymM 41) :=
  let rUg := eqvUnfold ctx hGate
  let rUgS := eqvFormSymm rUg.w.out rUg.w.hasTarget (by simp) (by simp [formSize_efXor])
  let rRz := eqvRefl rUgS.w.out wOff
  let rC3 := eqvFormAndCongr rRz.w.out rRz.w.hasTarget (rRz.w.preserve rUgS.w.hasTarget)
    (by simp) (by simp [formSize_efXor]) (by simp) (by simp)
  let rFin := eqvFormTrans rC3.w.out
    (rC3.w.preserve (rRz.w.preserve (rUgS.w.preserve (rUg.w.preserve hTrD))))
    rC3.w.hasTarget (by simp) (by simp [formSize_efAnd, formSize_efXor]) (by simp [formSize_efAnd])
  (rUg.bind (rUgS.bind (rRz.bind (rC3.bind rFin)))).widen
    (le_of_eq (calc 0 + (cLtwStep + (cLtwStep + (cLtwStep + cLtwStep))) = 4 * cLtwStep := by ring))
    (le_of_eq (calc 0 + (cLtwSymM 41 + (cLtwSymM 41 + (cLtwSymM 41 + cLtwSymM 41))) =
          4 * cLtwSymM 41 := by ring))

private noncomputable def efEmbedAddTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} (hExt : CircExtends st.cOut c)
    {vOff vStartF vEndF vStartG vEndG vExit : Fin (ltwVerts F)}
    (hvEndF_lt_G : vEndF.val < vEndG.val)
    {wf wg wG : Nat} (hGate : IsGateAt c wG (.xor wf wg))
    {sSF kSF sF kF sSG kSG sG kG : Nat}
    (rStepF : EqvRes ctx0 (efIff (varAt (st.z vStartF)) (varAt (st.z vOff))) sSF kSF)
    (rF : EqvRes rStepF.w.out
      (efIff (varAt (st.z vEndF)) (efAnd (varAt (st.z vStartF)) (varAt wf))) sF kF)
    (rStepG : EqvRes rF.w.out (efIff (varAt (st.z vStartG)) (varAt (st.z vOff))) sSG kSG)
    (rG : EqvRes rStepG.w.out
      (efIff (varAt (st.z vEndG)) (efAnd (varAt (st.z vStartG)) (varAt wg))) sG kG)
    {iDP : Nat}
    (hDPExit : rG.w.out.b.HasLine iDP
      (efIff (varAt (st.z vExit))
        (efXor (varAt (st.linDot vExit).sum.out) (varAt (st.gmEpsDiff vExit).sum.out))))
    (hLinSnk : ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vExit = 0)
    (hEpsSnk1 : (ltwEABP F).eps vEndF vExit = 1)
    (hEpsSnk2 : (ltwEABP F).eps vEndG vExit = 1)
    (hEpsSnkO : ∀ u : Fin (ltwVerts F), u ≠ vEndF → u ≠ vEndG → (ltwEABP F).eps u vExit = 0) :
    EqvRes rG.w.out (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt wG)))
      ((12 * (n + 1) * (ltwVerts F + 1) ^ 2 + 3 * (ltwVerts F + 1) + 18) * cLtwBridgeStep)
      ((12 * (n + 1) * (ltwVerts F + 1) ^ 2 + 3 * (ltwVerts F + 1) + 18) * cLtwBridgeSym) :=
  let V := ltwVerts F
  let rSnkCan := efEmbedAddSnkCan rG.w.out gw0 gw1 hExt hvEndF_lt_G
    hDPExit hLinSnk hEpsSnk1 hEpsSnk2 hEpsSnkO
  let hStepF0 := rSnkCan.w.preserve (rG.w.preserve (rStepG.w.preserve (rF.w.preserve rStepF.w.hasTarget)))
  let hF0 := rSnkCan.w.preserve (rG.w.preserve (rStepG.w.preserve rF.w.hasTarget))
  let rF' := efEmbedAddLiftChild rSnkCan.w.out (st.z vStartF) (st.z vEndF) (st.z vOff) wf hStepF0 hF0
  let hStepG0 := rF'.w.preserve (rSnkCan.w.preserve (rG.w.preserve rStepG.w.hasTarget))
  let hG0 := rF'.w.preserve (rSnkCan.w.preserve rG.w.hasTarget)
  let rG' := efEmbedAddLiftChild rF'.w.out (st.z vStartG) (st.z vEndG) (st.z vOff) wg hStepG0 hG0
  let rMid := efEmbedAddXorTail rG'.w.out (st.z vOff) (st.z vEndF) (st.z vEndG) (st.z vExit) wf wg
    (rG'.w.preserve (rF'.w.preserve rSnkCan.w.hasTarget)) (rG'.w.preserve rF'.w.hasTarget) rG'.w.hasTarget
  let rEnd := efEmbedAddUnfold rMid.w.out (st.z vOff) (st.z vExit) wf wg wG hGate rMid.w.hasTarget
  let rAll := rSnkCan.bind (rF'.bind (rG'.bind (rMid.bind rEnd)))
  EqvRes.toBridge (k := 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18)
    (rAll.widen
      (by
        change (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwStep +
          (3 * cLtwStep + (3 * cLtwStep + (5 * cLtwStep + 4 * cLtwStep))) ≤ _
        calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18) * cLtwStep := by
              dsimp only [V]; ring
          _ ≤ _ := le_rfl)
      (by
        change (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 3) * cLtwSymM 41 +
          (3 * cLtwSymM 41 + (3 * cLtwSymM 41 + (5 * cLtwSymM 41 + 4 * cLtwSymM 41))) ≤ _
        calc _ = (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18) * cLtwSymM 41 := by
              dsimp only [V]; ring
          _ ≤ _ := le_rfl))

/-- Inductive structural bridge along `EABPEmbed (ltwEABP F) G off hOff`:
`st.z ⟨off + ltwVerts G - 1, _⟩ ↔ (st.z ⟨off, _⟩ ∧ varAt wG)`. -/
noncomputable def efEmbedBridge {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (dp : DPLines ctx st)
    (G : NCFormula (ZMod 2) n) (off : Nat) (hOff : off + ltwVerts G ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) G off hOff)
    {wG : Nat} (hW : NCFormulaWireAt c w0 w1 xWires G wG) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨off + ltwVerts G - 1,
          by have := two_le_ltwVerts G; omega⟩))
        (efAnd (varAt (st.z ⟨off, by have := two_le_ltwVerts G; omega⟩)) (varAt wG)))
      (G.size * (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeStep))
      (G.size * (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeSym)) := by
  let V := ltwVerts F
  match G with
  | .const k =>
      simpa [NCFormula.size, Nat.one_mul] using
        efEmbedConst ctx gw0 gw1 st hExt dp k hOff hE hW
  | .var i =>
      simpa [NCFormula.size, Nat.one_mul] using
        efEmbedVar ctx gw0 gw1 st hExt dp i hOff hE hW
  | .neg f =>
      have hOffF : off + ltwVerts f ≤ V := by simpa [ltwVerts] using hOff
      have rF := efEmbedBridge ctx gw0 gw1 st hExt dp f off hOffF (eabpEmbed_neg hE) hW
      have hSZ : f.size ≤ (NCFormula.neg f).size := by simp [NCFormula.size]
      exact (rF.cast (by simp [ltwVerts])).widen
        (Nat.mul_le_mul_right _ hSZ) (Nat.mul_le_mul_right _ hSZ)
  | .mul f g =>
      let wf := Classical.choose hW
      have hW1 := Classical.choose_spec hW
      let wg := Classical.choose hW1
      have hW2 := Classical.choose_spec hW1
      have hWf : NCFormulaWireAt c w0 w1 xWires f wf := hW2.1
      have hWg : NCFormulaWireAt c w0 w1 xWires g wg := hW2.2.1
      have hGate : IsGateAt c wG (.and wf wg) := hW2.2.2
      have h2Vf : 2 ≤ ltwVerts f := two_le_ltwVerts f
      have h2Vg : 2 ≤ ltwVerts g := two_le_ltwVerts g
      have hOffL : ltwVerts (.mul f g) = ltwVerts f + ltwVerts g := rfl
      have hOffF : off + ltwVerts f ≤ V := by omega
      have hOffG : (off + ltwVerts f) + ltwVerts g ≤ V := by omega
      let vOff : Fin V := ⟨off, by omega⟩
      let vMid : Fin V := ⟨off + ltwVerts f - 1, by omega⟩
      let vStartG : Fin V := ⟨off + ltwVerts f, by omega⟩
      let rF := efEmbedBridge ctx gw0 gw1 st hExt dp f off hOffF (eabpEmbed_mul_left hE) hWf
      have hLinZ : ∀ (i : Fin n) (u : Fin V), (ltwEABP F).lin i u vStartG = 0 := fun i u => by
        let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by simp [ltwVerts]; omega⟩
        have hT : vStartG = ⟨off + vg'.val, by omega⟩ := Fin.ext rfl
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.mul f g) ≤ u.val
        · exact (hE.outsideZero u vg' (by dsimp only [vg']; omega) hu).2 i
        · let u' : Fin (ltwVerts f + ltwVerts g) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.linInside i u' vg']
          dsimp only [ltwEABP, ltwEabpMul, ltwEabpMulLin]
          have hR : ltwMulBlock (vg' : Fin (ltwVerts f + ltwVerts g)) = .inr ⟨0, by omega⟩ := by
            simpa [vg', ltwVerts] using ltwMulBlock_inr (Vf := ltwVerts f) (Vg := ltwVerts g)
              ⟨0, by omega⟩
          rw [hR]
          rcases fvMulBlock_cases u' with ⟨a, ha⟩ | ⟨b, hb⟩
          · rw [ha, ltwMulBlock_inl]
          · rw [hb, ltwMulBlock_inr]; exact (ltwEABP g).lin_upper i b ⟨0, by omega⟩ (by simp)
      have hEpsOne : (ltwEABP F).eps vMid vStartG = 1 := by
        let vm' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f - 1, by simp [ltwVerts]; omega⟩
        let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by simp [ltwVerts]; omega⟩
        have hT1 : vMid = ⟨off + vm'.val, by omega⟩ := Fin.ext (by simp [vMid, vm']; omega)
        have hT2 : vStartG = ⟨off + vg'.val, by omega⟩ := Fin.ext rfl
        rw [hT1, hT2, hE.epsInside vm' vg']
        dsimp only [ltwEABP, ltwEabpMul, ltwEabpMulEps]
        have hL : ltwMulBlock (vm' : Fin (ltwVerts f + ltwVerts g)) =
            .inl ⟨ltwVerts f - 1, by omega⟩ := by
          simpa [vm', ltwVerts] using ltwMulBlock_inl (Vg := ltwVerts g) ⟨ltwVerts f - 1, by omega⟩
        have hR : ltwMulBlock (vg' : Fin (ltwVerts f + ltwVerts g)) = .inr ⟨0, by omega⟩ := by
          simpa [vg', ltwVerts] using ltwMulBlock_inr (Vf := ltwVerts f) (Vg := ltwVerts g)
            ⟨0, by omega⟩
        rw [hL, hR]; simp
      have hEpsOther : ∀ u : Fin V, u ≠ vMid → (ltwEABP F).eps u vStartG = 0 := fun u huNe => by
        let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by simp [ltwVerts]; omega⟩
        have hT : vStartG = ⟨off + vg'.val, by omega⟩ := Fin.ext rfl
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.mul f g) ≤ u.val
        · exact (hE.outsideZero u vg' (by dsimp only [vg']; omega) hu).1
        · let u' : Fin (ltwVerts f + ltwVerts g) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.epsInside u' vg']
          dsimp only [ltwEABP, ltwEabpMul, ltwEabpMulEps]
          have hR : ltwMulBlock (vg' : Fin (ltwVerts f + ltwVerts g)) = .inr ⟨0, by omega⟩ := by
            simpa [vg', ltwVerts] using ltwMulBlock_inr (Vf := ltwVerts f) (Vg := ltwVerts g)
              ⟨0, by omega⟩
          rw [hR]
          rcases fvMulBlock_cases u' with ⟨a, ha⟩ | ⟨b, hb⟩
          · rw [ha, ltwMulBlock_inl]
            have haNe : a.val ≠ ltwVerts f - 1 := fun h =>
              huNe (Fin.ext (by have := congrArg Fin.val ha; simp [u', vMid] at this ⊢; omega))
            simp [haNe]
          · rw [hb, ltwMulBlock_inr]; exact (ltwEABP g).eps_upper b ⟨0, by omega⟩ (by simp)
      let rStep := (efStepZeroAndSingleEps rF.w.out gw0 gw1 st hExt vStartG vMid
        (rF.w.preserve (dp.hasDPPos vStartG (by simp [vStartG]; omega)))
        hLinZ hEpsOne hEpsOther).toBridge
      let dpG : DPLines rStep.w.out st :=
        dp.mono (fun h => rStep.w.preserve (rF.w.preserve h))
      let rG := efEmbedBridge rStep.w.out gw0 gw1 st hExt dpG g (off + ltwVerts f) hOffG
        (eabpEmbed_mul_right hE) hWg
      let rTail : EqvRes rG.w.out
          (efIff (varAt (st.z ⟨(off + ltwVerts f) + ltwVerts g - 1, by omega⟩))
            (efAnd (varAt (st.z vOff)) (varAt wG)))
          (12 * cLtwBridgeStep) (12 * cLtwBridgeSym) :=
        efEmbedMulTail (hvExit := by omega) hGate rF rStep rG
      let rComb := rF.bind (rStep.bind (rG.bind rTail))
      let unit := 100 * (n + 1) * (V + 1) ^ 2
      have hTailLe : 20 * (n + 1) * (V + 1) ^ 2 + 12 ≤ unit := by
        have h1 : 12 ≤ 12 * ((n + 1) * (V + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _))
        calc 20 * (n + 1) * (V + 1) ^ 2 + 12
            ≤ 20 * (n + 1) * (V + 1) ^ 2 + 12 * ((n + 1) * (V + 1) ^ 2) :=
              Nat.add_le_add le_rfl h1
          _ = 32 * ((n + 1) * (V + 1) ^ 2) := by ring
          _ ≤ 100 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = unit := by dsimp only [unit]; ring
      exact (rComb.cast (by
        have hA : (⟨(off + ltwVerts f) + ltwVerts g - 1, by omega⟩ : Fin V) =
            ⟨off + ltwVerts (.mul f g) - 1, by simp [ltwVerts]; omega⟩ :=
          Fin.ext (by simp [ltwVerts]; omega)
        simp only [hA, vOff])).widen
        (by
          change _ ≤ (f.size + g.size + 1) * (unit * cLtwBridgeStep)
          exact fvMulCombine_le (K := cLtwBridgeStep) rfl hTailLe)
        (by
          change _ ≤ (f.size + g.size + 1) * (unit * cLtwBridgeSym)
          exact fvMulCombine_le (K := cLtwBridgeSym) rfl hTailLe)
  | .add f g =>
      let wf := Classical.choose hW
      have hW1 := Classical.choose_spec hW
      let wg := Classical.choose hW1
      have hW2 := Classical.choose_spec hW1
      have hWf : NCFormulaWireAt c w0 w1 xWires f wf := hW2.1
      have hWg : NCFormulaWireAt c w0 w1 xWires g wg := hW2.2.1
      have hGate : IsGateAt c wG (.xor wf wg) := hW2.2.2
      have h2Vf : 2 ≤ ltwVerts f := two_le_ltwVerts f
      have h2Vg : 2 ≤ ltwVerts g := two_le_ltwVerts g
      have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
      have hOffF : (off + 1) + ltwVerts f ≤ V := by omega
      have hOffG : (off + 1 + ltwVerts f) + ltwVerts g ≤ V := by omega
      let vOff : Fin V := ⟨off, by omega⟩
      let vStartF : Fin V := ⟨off + 1, by omega⟩
      let vEndF : Fin V := ⟨off + 1 + ltwVerts f - 1, by omega⟩
      let vStartG : Fin V := ⟨off + 1 + ltwVerts f, by omega⟩
      let vEndG : Fin V := ⟨off + 1 + ltwVerts f + ltwVerts g - 1, by omega⟩
      let vExit : Fin V := ⟨off + ltwVerts (.add f g) - 1, by omega⟩
      have hvEndF_lt_G : vEndF.val < vEndG.val := by simp [vEndF, vEndG]; omega
      have hLinF : ∀ (i : Fin n) (u : Fin V), (ltwEABP F).lin i u vStartF = 0 := fun i u => by
        let v1' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1, by omega⟩
        have hT : vStartF = ⟨off + v1'.val, by omega⟩ := Fin.ext rfl
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u v1' Nat.zero_lt_one hu).2 i
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.linInside i u' v1']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin]
          have hR : ltwAddBlock v1' = .inA ⟨0, by omega⟩ := by
            simpa [v1'] using ltwAddBlock_inA (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · rw [hu0, ltwAddBlock_src]
          · rw [ha, ltwAddBlock_inA]; exact (ltwEABP f).lin_upper i a ⟨0, by omega⟩ (by simp)
          · rw [hb, ltwAddBlock_inB]
          · rw [husnk, ltwAddBlock_snk]
      have hEpsF1 : (ltwEABP F).eps vOff vStartF = 1 := by
        let v0' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨0, by omega⟩
        let v1' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1, by omega⟩
        have hT1 : vOff = ⟨off + v0'.val, by omega⟩ := Fin.ext rfl
        have hT2 : vStartF = ⟨off + v1'.val, by omega⟩ := Fin.ext rfl
        rw [hT1, hT2, hE.epsInside v0' v1']
        dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
        have hL : ltwAddBlock v0' = .src := ltwAddBlock_src
        have hR : ltwAddBlock v1' = .inA ⟨0, by omega⟩ := by
          simpa [v1'] using ltwAddBlock_inA (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
        rw [hL, hR]; simp
      have hEpsFO : ∀ u : Fin V, u ≠ vOff → (ltwEABP F).eps u vStartF = 0 := fun u huNe => by
        let v1' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1, by omega⟩
        have hT : vStartF = ⟨off + v1'.val, by omega⟩ := Fin.ext rfl
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u v1' Nat.zero_lt_one hu).1
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.epsInside u' v1']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
          have hR : ltwAddBlock v1' = .inA ⟨0, by omega⟩ := by
            simpa [v1'] using ltwAddBlock_inA (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · have huGe : off ≤ u.val := Nat.le_of_not_lt fun hlt => hu (Or.inl hlt)
            have hu0Val : u.val - off = 0 := congrArg Fin.val hu0
            exact absurd (Fin.ext (show u.val = vOff.val by dsimp only [vOff]; omega)) huNe
          · rw [ha, ltwAddBlock_inA]; exact (ltwEABP f).eps_upper a ⟨0, by omega⟩ (by simp)
          · rw [hb, ltwAddBlock_inB]
          · rw [husnk, ltwAddBlock_snk]
      let rStepF := (efStepZeroAndSingleEps ctx gw0 gw1 st hExt vStartF vOff
        (dp.hasDPPos vStartF (by simp [vStartF])) hLinF hEpsF1 hEpsFO).toBridge
      let dp1 : DPLines rStepF.w.out st := dp.mono rStepF.w.preserve
      let rF := efEmbedBridge rStepF.w.out gw0 gw1 st hExt dp1 f (off + 1) hOffF
        (eabpEmbed_add_left hE) hWf
      have hLinG : ∀ (i : Fin n) (u : Fin V), (ltwEABP F).lin i u vStartG = 0 := fun i u => by
        let vg' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f, by omega⟩
        have hT : vStartG = ⟨off + vg'.val, by omega⟩ :=
          Fin.ext (by simp [vStartG, vg', Nat.add_assoc])
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u vg' (by dsimp only [vg']; omega) hu).2 i
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.linInside i u' vg']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin]
          have hR : ltwAddBlock vg' = .inB ⟨0, by omega⟩ := by
            simpa [vg'] using ltwAddBlock_inB (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · rw [hu0, ltwAddBlock_src]
          · rw [ha, ltwAddBlock_inA]
          · rw [hb, ltwAddBlock_inB]; exact (ltwEABP g).lin_upper i b ⟨0, by omega⟩ (by simp)
          · rw [husnk, ltwAddBlock_snk]
      have hEpsG1 : (ltwEABP F).eps vOff vStartG = 1 := by
        let v0' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨0, by omega⟩
        let vg' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f, by omega⟩
        have hT1 : vOff = ⟨off + v0'.val, by omega⟩ := Fin.ext rfl
        have hT2 : vStartG = ⟨off + vg'.val, by omega⟩ :=
          Fin.ext (by simp [vStartG, vg', Nat.add_assoc])
        rw [hT1, hT2, hE.epsInside v0' vg']
        dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
        have hL : ltwAddBlock v0' = .src := ltwAddBlock_src
        have hR : ltwAddBlock vg' = .inB ⟨0, by omega⟩ := by
          simpa [vg'] using ltwAddBlock_inB (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
        rw [hL, hR]; simp
      have hEpsGO : ∀ u : Fin V, u ≠ vOff → (ltwEABP F).eps u vStartG = 0 := fun u huNe => by
        let vg' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f, by omega⟩
        have hT : vStartG = ⟨off + vg'.val, by omega⟩ :=
          Fin.ext (by simp [vStartG, vg', Nat.add_assoc])
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u vg' (by dsimp only [vg']; omega) hu).1
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.epsInside u' vg']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
          have hR : ltwAddBlock vg' = .inB ⟨0, by omega⟩ := by
            simpa [vg'] using ltwAddBlock_inB (Vf := ltwVerts f) (Vg := ltwVerts g) ⟨0, by omega⟩
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · have huGe : off ≤ u.val := Nat.le_of_not_lt fun hlt => hu (Or.inl hlt)
            have hu0Val : u.val - off = 0 := congrArg Fin.val hu0
            exact absurd (Fin.ext (show u.val = vOff.val by dsimp only [vOff]; omega)) huNe
          · rw [ha, ltwAddBlock_inA]
          · rw [hb, ltwAddBlock_inB]; exact (ltwEABP g).eps_upper b ⟨0, by omega⟩ (by simp)
          · rw [husnk, ltwAddBlock_snk]
      let rStepG := (efStepZeroAndSingleEps rF.w.out gw0 gw1 st hExt vStartG vOff
        (rF.w.preserve (rStepF.w.preserve (dp.hasDPPos vStartG (by simp [vStartG]))))
        hLinG hEpsG1 hEpsGO).toBridge
      let dp2 : DPLines rStepG.w.out st :=
        dp1.mono (fun h => rStepG.w.preserve (rF.w.preserve h))
      let rG := efEmbedBridge rStepG.w.out gw0 gw1 st hExt dp2 g (off + 1 + ltwVerts f) hOffG
        (eabpEmbed_add_right hE) hWg
      have hLinSnk : ∀ (i : Fin n) (u : Fin V), (ltwEABP F).lin i u vExit = 0 := fun i u => by
        let vs' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f + ltwVerts g, by omega⟩
        have hT : vExit = ⟨off + vs'.val, by omega⟩ :=
          Fin.ext (by simp [vExit, ltwVerts, vs'])
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u vs' (by dsimp only [vs']; omega) hu).2 i
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.linInside i u' vs']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin]
          have hR : ltwAddBlock vs' = .snk := ltwAddBlock_snk
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · rw [hu0, ltwAddBlock_src]
          · rw [ha, ltwAddBlock_inA]
          · rw [hb, ltwAddBlock_inB]
          · rw [husnk, ltwAddBlock_snk]
      have hEpsSnk1 : (ltwEABP F).eps vEndF vExit = 1 := by
        let vf' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + (ltwVerts f - 1), by omega⟩
        let vs' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f + ltwVerts g, by omega⟩
        have hT1 : vEndF = ⟨off + vf'.val, by omega⟩ := Fin.ext (by simp [vEndF, vf']; omega)
        have hT2 : vExit = ⟨off + vs'.val, by omega⟩ :=
          Fin.ext (by simp [vExit, ltwVerts, vs'])
        rw [hT1, hT2, hE.epsInside vf' vs']
        dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
        have hL : ltwAddBlock vf' = .inA ⟨ltwVerts f - 1, by omega⟩ := by
          simpa [vf'] using ltwAddBlock_inA (Vf := ltwVerts f) (Vg := ltwVerts g)
            ⟨ltwVerts f - 1, by omega⟩
        have hR : ltwAddBlock vs' = .snk := ltwAddBlock_snk
        rw [hL, hR]; simp
      have hEpsSnk2 : (ltwEABP F).eps vEndG vExit = 1 := by
        let vg' : Fin (1 + ltwVerts f + ltwVerts g + 1) :=
          ⟨1 + ltwVerts f + (ltwVerts g - 1), by omega⟩
        let vs' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f + ltwVerts g, by omega⟩
        have hT1 : vEndG = ⟨off + vg'.val, by omega⟩ := Fin.ext (by simp [vEndG, vg']; omega)
        have hT2 : vExit = ⟨off + vs'.val, by omega⟩ :=
          Fin.ext (by simp [vExit, ltwVerts, vs'])
        rw [hT1, hT2, hE.epsInside vg' vs']
        dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
        have hL : ltwAddBlock vg' = .inB ⟨ltwVerts g - 1, by omega⟩ := by
          simpa [vg'] using ltwAddBlock_inB (Vf := ltwVerts f) (Vg := ltwVerts g)
            ⟨ltwVerts g - 1, by omega⟩
        have hR : ltwAddBlock vs' = .snk := ltwAddBlock_snk
        rw [hL, hR]; simp
      have hEpsSnkO : ∀ u : Fin V, u ≠ vEndF → u ≠ vEndG → (ltwEABP F).eps u vExit = 0 :=
        fun u hnF hnG => by
        let vs' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨1 + ltwVerts f + ltwVerts g, by omega⟩
        have hT : vExit = ⟨off + vs'.val, by omega⟩ :=
          Fin.ext (by simp [vExit, ltwVerts, vs'])
        rw [hT]
        by_cases hu : u.val < off ∨ off + ltwVerts (.add f g) ≤ u.val
        · exact (hE.outsideZero u vs' (by dsimp only [vs']; omega) hu).1
        · let u' : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u.val - off, by omega⟩
          have huEq : u = ⟨off + u'.val, by omega⟩ := Fin.ext (by simp [u']; omega)
          rw [huEq, hE.epsInside u' vs']
          dsimp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps]
          have hR : ltwAddBlock vs' = .snk := ltwAddBlock_snk
          rw [hR]
          rcases fvAddBlock_cases u' with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
          · rw [hu0, ltwAddBlock_src]
          · rw [ha, ltwAddBlock_inA]
            have haNe : a.val ≠ ltwVerts f - 1 := fun h =>
              hnF (Fin.ext (by have := congrArg Fin.val ha; simp [u', vEndF] at this ⊢; omega))
            simp [haNe]
          · rw [hb, ltwAddBlock_inB]
            have hbNe : b.val ≠ ltwVerts g - 1 := fun h =>
              hnG (Fin.ext (by have := congrArg Fin.val hb; simp [u', vEndG] at this ⊢; omega))
            simp [hbNe]
          · rw [husnk, ltwAddBlock_snk]
      let rSnk := efEmbedAddTail gw0 gw1 hExt hvEndF_lt_G hGate rStepF rF rStepG rG
        (rG.w.preserve (dp2.hasDPPos vExit (by simp [vExit, ltwVerts])))
        hLinSnk hEpsSnk1 hEpsSnk2 hEpsSnkO
      let rComb := rStepF.bind (rF.bind (rStepG.bind (rG.bind rSnk)))
      let unit := 100 * (n + 1) * (V + 1) ^ 2
      have hTailLe : 20 * (n + 1) * (V + 1) ^ 2 + 20 * (n + 1) * (V + 1) ^ 2 +
          (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18) ≤ unit := by
        have hV2 : 1 ≤ (V + 1) ^ 2 := Nat.succ_pos _
        have hV1 : V + 1 ≤ (n + 1) * (V + 1) ^ 2 :=
          le_trans (Nat.le_self_pow (by decide) (V + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
        have h3V : 3 * (V + 1) + 18 ≤ 21 * ((n + 1) * (V + 1) ^ 2) := by
          have h18 : 18 ≤ 18 * ((n + 1) * (V + 1) ^ 2) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos n) hV2)
          have h3 : 3 * (V + 1) ≤ 3 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_left _ hV1
          calc 3 * (V + 1) + 18 ≤ 3 * ((n + 1) * (V + 1) ^ 2) + 18 * ((n + 1) * (V + 1) ^ 2) :=
                Nat.add_le_add h3 h18
            _ = 21 * ((n + 1) * (V + 1) ^ 2) := by ring
        calc 20 * (n + 1) * (V + 1) ^ 2 + 20 * (n + 1) * (V + 1) ^ 2 +
              (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18)
            = 52 * ((n + 1) * (V + 1) ^ 2) + (3 * (V + 1) + 18) := by ring
          _ ≤ 52 * ((n + 1) * (V + 1) ^ 2) + 21 * ((n + 1) * (V + 1) ^ 2) :=
              Nat.add_le_add le_rfl h3V
          _ = 73 * ((n + 1) * (V + 1) ^ 2) := by ring
          _ ≤ 100 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = unit := by dsimp only [unit]; ring
      exact (rComb.cast (by
        have hEndF : (⟨(off + 1) + ltwVerts f - 1, by omega⟩ : Fin V) = vEndF :=
          Fin.ext (by simp [vEndF])
        have hEndG : (⟨(off + 1 + ltwVerts f) + ltwVerts g - 1, by omega⟩ : Fin V) = vEndG :=
          Fin.ext (by simp [vEndG])
        simp only [vExit, vOff])).widen
        (by
          change _ ≤ (f.size + g.size + 1) * (unit * cLtwBridgeStep)
          exact fvAddCombine_le (K := cLtwBridgeStep) rfl hTailLe)
        (by
          change _ ≤ (f.size + g.size + 1) * (unit * cLtwBridgeSym)
          exact fvAddCombine_le (K := cLtwBridgeSym) rfl hTailLe)

/-! ## Section 4: Polynomial-Size Formula Zero Verifier (`circNCFormulaZeroVerify`, `efVerifyNCFormulaZero`) -/

/-- Lift a `HomogABPWitness` along a `CircExtends` extension of `hw.cOut`. -/
def witnessMono {N₀ n d W : Nat} {A : HomogNCABP (ZMod 2) n d W}
    {cInit c' : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (hw : HomogABPWitness A cInit w0 w1 xWires) (hc : CircExtends hw.cOut c') :
    HomogABPWitness A cInit w0 w1 xWires where
  cOut := c'
  ext := hw.ext.trans hc
  sWires := hw.sWires
  sLt := fun t ht v => hc.lt_numWires (hw.sLt t ht v)
  sZero := hw.sZero
  steps := fun t => (hw.steps t).mono hc
  accDot := hw.accDot.mono hc

/-- Certificate entry for slice `k < ltwVerts F`, re-anchored at `cOut`. -/
structure SliceCertEntry {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (k : Fin (ltwVerts F))
    (cOut : CircBuilder N₀) where
  cBase : CircBuilder N₀
  extBase : CircExtends st.cOut cBase
  cv : CircCertVerifyRes (ltwToHomogSlice F k.val)
    (razShpilkaBuildCert (ltwToHomogSlice F k.val))
    (witnessMono (st.sliceWitness k) extBase)
  ext : CircExtends cv.cOut cOut

/-- Monotonicity of `SliceCertEntry` along `CircExtends`. -/
def SliceCertEntry.mono {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit cOut cOut' : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} {k : Fin (ltwVerts F)}
    (hc : CircExtends cOut cOut') (e : SliceCertEntry st k cOut) :
    SliceCertEntry st k cOut' where
  cBase := e.cBase
  extBase := e.extBase
  cv := e.cv
  ext := e.ext.trans hc

private structure CircSliceLoopRes {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (m : Nat) where
  cOut : CircBuilder N₀
  extSt : CircExtends st.cOut cOut
  entries : ∀ (k : Fin (ltwVerts F)), k.val < m → SliceCertEntry st k cOut
  gatesBound : cOut.gates.length ≤
    st.cOut.gates.length + m * (50 * (n + 1) * (ltwVerts F + 1) ^ 4)

private def circSliceVerifyLoop {N₀ n : Nat} (F : NCFormula (ZMod 2) n)
    {cInit : CircBuilder N₀} (w0 w1 : Nat) (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (st : CircLayerState F cInit w0 w1 xWires) :
    (m : Nat) → m ≤ ltwVerts F → CircSliceLoopRes st m
  | 0, _ =>
      { cOut := st.cOut
        extSt := CircExtends.refl st.cOut
        entries := fun k hk => by omega
        gatesBound := by simp }
  | m + 1, hm =>
      let ih := circSliceVerifyLoop F w0 w1 hw0 hw1 xWires hxW st m (Nat.le_of_succ_le hm)
      let km : Fin (ltwVerts F) := ⟨m, hm⟩
      let cv := circCertVerify (ltwToHomogSlice F m) (razShpilkaBuildCert (ltwToHomogSlice F m))
        w0 w1 hw0 hw1 xWires hxW (witnessMono (st.sliceWitness km) ih.extSt)
      let ent : SliceCertEntry st km cv.cOut :=
        { cBase := ih.cOut
          extBase := ih.extSt
          cv := cv
          ext := CircExtends.refl cv.cOut }
      { cOut := cv.cOut
        extSt := ih.extSt.trans cv.ext
        entries := fun k hk =>
          if hkm : k.val = m then
            have hkeq : k = km := Fin.ext hkm
            hkeq ▸ ent
          else
            (ih.entries k (by omega)).mono cv.ext
        gatesBound := by
          have hg0 := ih.gatesBound
          have hcv := circCertVerify_gates_poly_le cv
          have hStep : 50 * (n + 1) * (m + 1) * (ltwVerts F + 1) ^ 3 ≤
              50 * (n + 1) * (ltwVerts F + 1) ^ 4 := by
            have h1 : m + 1 ≤ ltwVerts F + 1 := by omega
            calc _ ≤ 50 * (n + 1) * (ltwVerts F + 1) * (ltwVerts F + 1) ^ 3 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
              _ = 50 * (n + 1) * (ltwVerts F + 1) ^ 4 := by ring
          have h1 : cv.cOut.gates.length ≤ ih.cOut.gates.length +
              50 * (n + 1) * (ltwVerts F + 1) ^ 4 := le_trans hcv (Nat.add_le_add_left hStep _)
          rw [Nat.succ_mul]; omega }

/-- Full Boolean verification circuit for `F : NCFormula (ZMod 2) n`, combining `circNCFormula`,
`circLayerState`, and `RazShpilkaBuildCert` circuits across all `ltwVerts F` homogeneous slices. -/
structure CircNCFormulaZeroRes {N₀ n : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (F : NCFormula (ZMod 2) n) where
  cf : CircNCFormulaRes cInit w0 w1 xWires F
  st : CircLayerState F cf.cOut w0 w1 xWires
  cOut : CircBuilder N₀
  extCf : CircExtends cf.cOut st.cOut
  extSt : CircExtends st.cOut cOut
  ext : CircExtends cInit cOut
  slices : ∀ k : Fin (ltwVerts F), SliceCertEntry st k cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + 4000 * (n + 1) * (F.size + 1) ^ 5

/-- Build the `O((n + 1) * (F.size + 1) ^ 5)`-gate verification circuit `CircNCFormulaZeroRes`. -/
def circNCFormulaZeroVerify {N₀ n : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (F : NCFormula (ZMod 2) n) : CircNCFormulaZeroRes cInit w0 w1 xWires F :=
  let cf := circNCFormula cInit w0 w1 hw0 hw1 xWires hxW F
  let hw0' : w0 < cf.cOut.numWires := cf.ext.lt_numWires hw0
  let hw1' : w1 < cf.cOut.numWires := cf.ext.lt_numWires hw1
  let hxW' : ∀ i, xWires i < cf.cOut.numWires := fun i => cf.ext.lt_numWires (hxW i)
  let stRes := circLayerState F cf.cOut w0 w1 hw0' hw1' xWires hxW'
  let st := stRes.fst
  let sl := circSliceVerifyLoop F w0 w1 hw0' hw1' xWires hxW' st (ltwVerts F) le_rfl
  { cf := cf
    st := st
    cOut := sl.cOut
    extCf := st.ext
    extSt := sl.extSt
    ext := cf.ext.trans (st.ext.trans sl.extSt)
    slices := fun k => sl.entries k k.isLt
    gatesBound := by
      let V := ltwVerts F
      have h1 := cf.gatesBound
      have h2 := le_trans stRes.snd (Nat.add_le_add_left (cLayerStateGates_poly_le n V) _)
      have h3 := sl.gatesBound
      have hV : V ≤ 2 * F.size := ltwVerts_le_two_mul_size F
      have hV1 : V + 1 ≤ 2 * (F.size + 1) := by omega
      have hS1 : 1 ≤ F.size + 1 := Nat.succ_pos _
      have hF1 : F.size ≤ (n + 1) * (F.size + 1) ^ 5 := by
        calc F.size ≤ (F.size + 1) := Nat.le_succ _
          _ ≤ (F.size + 1) * (F.size + 1) ^ 4 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hS1)
          _ = (F.size + 1) ^ 5 := by ring
          _ ≤ (n + 1) * (F.size + 1) ^ 5 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      have hSt1 : 50 * (n + 1) * (V + 1) ^ 3 ≤ 800 * (n + 1) * (F.size + 1) ^ 5 := by
        have hV3 : (V + 1) ^ 3 ≤ 8 * (F.size + 1) ^ 3 := by
          calc (V + 1) ^ 3 ≤ (2 * (F.size + 1)) ^ 3 := Nat.pow_le_pow_left hV1 3
            _ = 8 * (F.size + 1) ^ 3 := by ring
        have hS35 : (F.size + 1) ^ 3 ≤ (F.size + 1) ^ 5 :=
          Nat.pow_le_pow_right hS1 (by decide)
        calc 50 * (n + 1) * (V + 1) ^ 3
          _ ≤ 50 * (n + 1) * (8 * (F.size + 1) ^ 3) := Nat.mul_le_mul_left _ hV3
          _ = 400 * (n + 1) * (F.size + 1) ^ 3 := by ring
          _ ≤ 400 * (n + 1) * (F.size + 1) ^ 5 := Nat.mul_le_mul_left _ hS35
          _ = 400 * ((n + 1) * (F.size + 1) ^ 5) := by ring
          _ ≤ 800 * ((n + 1) * (F.size + 1) ^ 5) := Nat.mul_le_mul_right _ (by decide)
          _ = 800 * (n + 1) * (F.size + 1) ^ 5 := by ring
      have hSl1 : V * (50 * (n + 1) * (V + 1) ^ 4) ≤ 1600 * (n + 1) * (F.size + 1) ^ 5 := by
        have hV5 : (V + 1) ^ 5 ≤ 32 * (F.size + 1) ^ 5 := by
          calc (V + 1) ^ 5 ≤ (2 * (F.size + 1)) ^ 5 := Nat.pow_le_pow_left hV1 5
            _ = 32 * (F.size + 1) ^ 5 := by ring
        calc V * (50 * (n + 1) * (V + 1) ^ 4)
          _ ≤ (V + 1) * (50 * (n + 1) * (V + 1) ^ 4) := Nat.mul_le_mul_right _ (Nat.le_succ V)
          _ = 50 * (n + 1) * (V + 1) ^ 5 := by ring
          _ ≤ 50 * (n + 1) * (32 * (F.size + 1) ^ 5) := Nat.mul_le_mul_left _ hV5
          _ = 1600 * (n + 1) * (F.size + 1) ^ 5 := by ring
      have hTot : cf.cOut.gates.length + 50 * (n + 1) * (V + 1) ^ 3 +
          V * (50 * (n + 1) * (V + 1) ^ 4) ≤
          cInit.gates.length + 4000 * (n + 1) * (F.size + 1) ^ 5 :=
        calc cf.cOut.gates.length + 50 * (n + 1) * (V + 1) ^ 3 + V * (50 * (n + 1) * (V + 1) ^ 4)
            ≤ (cInit.gates.length + F.size) + 800 * (n + 1) * (F.size + 1) ^ 5 +
                1600 * (n + 1) * (F.size + 1) ^ 5 :=
              Nat.add_le_add (Nat.add_le_add h1 hSt1) hSl1
          _ ≤ cInit.gates.length + (n + 1) * (F.size + 1) ^ 5 +
                800 * (n + 1) * (F.size + 1) ^ 5 + 1600 * (n + 1) * (F.size + 1) ^ 5 := by
              have := Nat.add_le_add_left hF1 cInit.gates.length
              omega
          _ = cInit.gates.length + 2401 * ((n + 1) * (F.size + 1) ^ 5) := by ring
          _ ≤ cInit.gates.length + 4000 * ((n + 1) * (F.size + 1) ^ 5) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _
          _ = cInit.gates.length + 4000 * (n + 1) * (F.size + 1) ^ 5 := by ring
      exact le_trans h3 (le_trans (Nat.add_le_add_right h2 _) hTot) }

/-- Step-count multiplier for `efVerifyNCFormulaZero` in terms of `n` and `F.size`. -/
noncomputable def cVerifyNCFormulaZero (n s : Nat) : Nat :=
  80000 * (n + 1) * (s + 1) ^ 5 * cLtwBridgeStep

/-- Symbol-sum multiplier for `efVerifyNCFormulaZero` in terms of `n` and `F.size`. -/
noncomputable def cVerifyNCFormulaZeroSym (n s : Nat) : Nat :=
  80000 * (n + 1) * (s + 1) ^ 5 * cLtwBridgeSym

private noncomputable def efVerifyOneSlice {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {F : NCFormula (ZMod 2) n}
    (cv : CircNCFormulaZeroRes cInit w0 w1 xWires F) (hExtC : CircExtends cv.cOut c)
    (hF : F.evalFormal = 0) (k : Nat) (hk : k < ltwVerts F)
    (hAccLen : cv.st.accSum.elems.length = ltwVerts F) :
    EqvRes ctx (efIff (varAt (cv.st.accSum.elems.getD k 0)) (varAt w0))
      (100 * (n + 1) * (ltwVerts F + 1) ^ 4 * cLtwStep)
      (100 * (n + 1) * (ltwVerts F + 1) ^ 4 * cLtwSymM 41) :=
  let V := ltwVerts F
  have hkA : k < cv.st.accSum.elems.length := by rw [hAccLen]; exact hk
  let kf : Fin V := ⟨k, hk⟩
  let sl := cv.slices kf
  have hZeroA : (ltwToHomogSlice F kf.val).evalFormal = 0 :=
    evalFormal_ltwToHomogSlice_eq_zero F hF k hk
  have hZT : razShpilkaZeroTest (ltwToHomogSlice F kf.val) = true :=
    (raz_shpilka_ncabp_zero_iff (ltwToHomogSlice F kf.val)).mpr hZeroA
  have hVal : (razShpilkaBuildCert (ltwToHomogSlice F kf.val)).Valid :=
    razShpilkaBuildCert_valid (ltwToHomogSlice F kf.val) hZT
  let rV := efVerifyHomogNCABPZero ctx gw0 gw1 sl.cv (sl.ext.trans hExtC) hVal
  have hb := efVerifyHomogNCABPZero_bounds ctx gw0 gw1 sl.cv (sl.ext.trans hExtC) hVal
  have hOutEq : (witnessMono (cv.st.sliceWitness kf) sl.extBase).outWire =
      cv.st.accSum.elems.getD k 0 := by
    have hGet : cv.st.accSum.elems.getD k 0 = cv.st.accSum.elems[k]'hkA := by
      simp [List.getD_eq_getElem?_getD, hkA]
    rw [hGet]
    simp [HomogABPWitness.outWire, witnessMono, CircLayerState.sliceWitness, DotVecAt.mono,
      List.getElem_of_eq cv.st.accSumElems _, finList, kf]
  have hMonoD : cVerifyHomogNCABP n kf.val V ≤ 100 * (n + 1) * (V + 1) ^ 4 := by
    have h1 := cVerifyHomogNCABP_mono_d (n := n) (W := V) (Nat.le_of_lt hk)
    have h2 := cVerifyHomogNCABP_poly_le n V V
    calc cVerifyHomogNCABP n kf.val V ≤ cVerifyHomogNCABP n V V := h1
      _ ≤ 100 * (n + 1) * (V + 1) * (V + 1) ^ 3 := by simpa [Nat.mul_assoc] using h2
      _ = 100 * (n + 1) * (V + 1) ^ 4 := by ring
  let rVC : WirePushed ctx (efIff (varAt (cv.st.accSum.elems.getD k 0)) (varAt w0)) :=
    rV.cast (by rw [hOutEq])
  have hs1 : rVC.stepDelta ≤ 100 * (n + 1) * (V + 1) ^ 4 * cLtwStep :=
    le_trans hb.1 (Nat.mul_le_mul_right cLtwStep hMonoD)
  have hy1 : rVC.symDelta ≤ 100 * (n + 1) * (V + 1) ^ 4 * cLtwSymM 41 :=
    le_trans hb.2 (Nat.mul_le_mul_right (cLtwSymM 41) hMonoD)
  EqvRes.ofWP rVC hs1 hy1

private noncomputable def efVerifyNCFormulaZeroSlices {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {F : NCFormula (ZMod 2) n}
    (cv : CircNCFormulaZeroRes cInit w0 w1 xWires F) (hExtC : CircExtends cv.cOut c)
    (hExtSt : CircExtends cv.st.cOut c) (hF : F.evalFormal = 0) :
    EqvRes ctx (efIff (varAt cv.st.accSum.out) (varAt w0))
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) + (ltwVerts F + 1)) * cLtwBridgeStep)
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) + (ltwVerts F + 1)) * cLtwBridgeSym) :=
  let V := ltwVerts F
  let sliceTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun k =>
    efIff (varAt (cv.st.accSum.elems.getD k 0)) (varAt w0)
  have hAccLen : cv.st.accSum.elems.length = V := by rw [cv.st.accSumElems, finList_length]
  let rSlices := wireIdxLoopSY ctx sliceTgt V
    (100 * (n + 1) * (V + 1) ^ 4 * cLtwStep) (100 * (n + 1) * (V + 1) ^ 4 * cLtwSymM 41)
    (fun ctx' k hk _ => efVerifyOneSlice ctx' gw0 gw1 cv hExtC hF k hk hAccLen)
    V le_rfl
  have hAccZEq : ∀ (k : Nat) (hk : k < cv.st.accSum.elems.length),
      rSlices.ctxOut.b.HasLine (rSlices.idxOut k)
        (efIff (varAt (cv.st.accSum.elems[k]'hk)) (varAt w0)) := fun k hk => by
    have hkV : k < V := by rw [hAccLen] at hk; exact hk
    have h1 := rSlices.hasLine k hkV
    dsimp only [sliceTgt] at h1
    have hGet : cv.st.accSum.elems.getD k 0 = cv.st.accSum.elems[k]'hk := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hGet] at h1
    exact h1
  let rSumZ := (eqvSumAllZero rSlices.ctxOut gw0 (WireSum.mono hExtSt cv.st.accSumValid)
    rSlices.idxOut hAccZEq).toBridge
  have hd1 : V * (100 * (n + 1) * (V + 1) ^ 4 * cLtwStep) ≤
      V * (100 * (n + 1) * (V + 1) ^ 4) * cLtwBridgeStep := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left (V * (100 * (n + 1) * (V + 1) ^ 4)) cLtwStep_le_bridge
  have hy1 : V * (100 * (n + 1) * (V + 1) ^ 4 * cLtwSymM 41) ≤
      V * (100 * (n + 1) * (V + 1) ^ 4) * cLtwBridgeSym := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left (V * (100 * (n + 1) * (V + 1) ^ 4)) cLtwSym_le_bridge
  have hStepDelta : rSumZ.w.stepDelta ≤ (V + 1) * cLtwBridgeStep :=
    le_trans rSumZ.hs (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_of_eq hAccLen) 1))
  have hSumHs : rSumZ.w.out.b.steps.length ≤
      rSlices.ctxOut.b.steps.length + (V + 1) * cLtwBridgeStep :=
    le_trans rSumZ.w.stepsBound (Nat.add_le_add_left hStepDelta _)
  have hSymDelta : rSumZ.w.symDelta ≤ (V + 1) * cLtwBridgeSym :=
    le_trans rSumZ.hy (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_of_eq hAccLen) 1))
  have hSumHy : efLinesSymbolSum rSumZ.w.out.b.lines ≤
      efLinesSymbolSum rSlices.ctxOut.b.lines + (V + 1) * cLtwBridgeSym :=
    le_trans rSumZ.w.symBound (Nat.add_le_add_left hSymDelta _)
  let wp : WirePushed ctx (efIff (varAt cv.st.accSum.out) (varAt w0)) :=
    { out := rSumZ.w.out
      idx := rSumZ.w.idx
      hasTarget := rSumZ.w.hasTarget
      preserve := fun h => rSumZ.w.preserve (rSlices.preserve h)
      stepDelta := (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1)) * cLtwBridgeStep
      symDelta := (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1)) * cLtwBridgeSym
      stepsBound := fvBound2_le hSumHs rSlices.stepsBound hd1 le_rfl
        (by dsimp only [V]; exact le_of_eq (by ring))
      symBound := fvBound2_le hSumHy rSlices.symBound hy1 le_rfl
        (by dsimp only [V]; exact le_of_eq (by ring)) }
  EqvRes.ofWP wp le_rfl le_rfl

private noncomputable def efVerifyNCFormulaZeroAndOne {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    (wZero wOut : Nat) {iZero : Nat}
    (hZero : ctx.b.HasLine iZero (efIff (varAt wZero) (varAt w1))) :
    EqvRes ctx (efIff (efAnd (varAt wZero) (varAt wOut)) (varAt wOut))
      (4 * cLtwBridgeStep) (4 * cLtwBridgeSym) :=
  let rRfW := (eqvRefl ctx wOut).toBridge1
  let rC1 := (eqvFormAndCongr rRfW.w.out (rRfW.w.preserve hZero) rRfW.w.hasTarget
    (by simp) (by simp) (by simp) (by simp)).toBridge1
  let rA1L := (eqvFormAndConst1Left rC1.w.out gw1 (varAt wOut) (by simp)).toBridge1
  let rT1 := (eqvFormTrans rA1L.w.out (rA1L.w.preserve rC1.w.hasTarget) rA1L.w.hasTarget
    (by simp [formSize_efAnd]) (by simp [formSize_efAnd]) (by simp)).toBridge1
  (rRfW.bind (rC1.bind (rA1L.bind rT1))).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efVerifyNCFormulaZeroClose {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (w0 wZero wSnk wOut wAcc : Nat)
    {iEmb iAcc iSum iT1 : Nat}
    (hEmb : ctx.b.HasLine iEmb (efIff (varAt wSnk) (efAnd (varAt wZero) (varAt wOut))))
    (hAcc : ctx.b.HasLine iAcc (efIff (varAt wSnk) (varAt wAcc)))
    (hSum : ctx.b.HasLine iSum (efIff (varAt wAcc) (varAt w0)))
    (hT1 : ctx.b.HasLine iT1 (efIff (efAnd (varAt wZero) (varAt wOut)) (varAt wOut))) :
    EqvRes ctx (efIff (varAt wOut) (varAt w0))
      (4 * cLtwBridgeStep) (4 * cLtwBridgeSym) :=
  let rT2 := (eqvFormTrans ctx hEmb hT1 (by simp) (by simp [formSize_efAnd]) (by simp)).toBridge1
  let rT2S := (eqvFormSymm rT2.w.out rT2.w.hasTarget (by simp) (by simp)).toBridge1
  let rAccP := rT2S.w.preserve (rT2.w.preserve hAcc)
  let rSumP := rT2S.w.preserve (rT2.w.preserve hSum)
  let rT3 := (eqvFormTrans rT2S.w.out rT2S.w.hasTarget rAccP (by simp) (by simp) (by simp)).toBridge1
  let rFin := (eqvFormTrans rT3.w.out rT3.w.hasTarget (rT3.w.preserve rSumP)
    (by simp) (by simp) (by simp)).toBridge1
  (rT2.bind (rT2S.bind (rT3.bind rFin))).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efVerifyNCFormulaZeroTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {F : NCFormula (ZMod 2) n}
    (cv : CircNCFormulaZeroRes cInit w0 w1 xWires F) (hExtC : CircExtends cv.cOut c)
    (hExtSt : CircExtends cv.st.cOut c) (hF : F.evalFormal = 0)
    (iZero iEmb iAcc : Nat)
    (hZero0 : ctx.b.HasLine iZero
      (efIff (varAt (cv.st.z ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩)) (varAt w1)))
    (hEmb : ctx.b.HasLine iEmb
      (efIff (varAt (cv.st.z ⟨0 + ltwVerts F - 1,
          by have := two_le_ltwVerts F; omega⟩))
        (efAnd (varAt (cv.st.z ⟨0, by have := two_le_ltwVerts F; omega⟩)) (varAt cv.cf.outWire))))
    (hAcc : ctx.b.HasLine iAcc
      (efIff (varAt (cv.st.z ⟨ltwVerts F - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩))
        (varAt cv.st.accSum.out))) :
    EqvRes ctx (efIff (varAt cv.cf.outWire) (varAt w0))
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) +
        (ltwVerts F + 1) + 8) * cLtwBridgeStep)
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) +
        (ltwVerts F + 1) + 8) * cLtwBridgeSym) :=
  let V := ltwVerts F
  have hSnkEq : (⟨0 + ltwVerts F - 1, by have := two_le_ltwVerts F; omega⟩ : Fin (ltwVerts F)) =
      ⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩ :=
    Fin.ext (by simp [V])
  have hZeroEq : (⟨0, by have := two_le_ltwVerts F; omega⟩ : Fin (ltwVerts F)) =
      ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩ := Fin.ext rfl
  let vZero : Fin (ltwVerts F) := ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩
  let vSnk : Fin (ltwVerts F) :=
    ⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩
  have hEmbEq : (⟨0 + ltwVerts F - 1, by have := two_le_ltwVerts F; omega⟩ : Fin (ltwVerts F)) =
      vSnk := hSnkEq
  have hZEq : (⟨0, by have := two_le_ltwVerts F; omega⟩ : Fin (ltwVerts F)) = vZero := hZeroEq
  have hEmbCast : ctx.b.HasLine iEmb
      (efIff (varAt (cv.st.z vSnk)) (efAnd (varAt (cv.st.z vZero)) (varAt cv.cf.outWire))) := by
    rw [← hEmbEq, ← hZEq]; exact hEmb
  let rSlicesSum := efVerifyNCFormulaZeroSlices ctx gw0 gw1 cv hExtC hExtSt hF
  let rStep1 := efVerifyNCFormulaZeroAndOne rSlicesSum.w.out gw1 (cv.st.z vZero) cv.cf.outWire
    (rSlicesSum.w.preserve hZero0)
  let rStep2 := efVerifyNCFormulaZeroClose rStep1.w.out w0 (cv.st.z vZero) (cv.st.z vSnk)
    cv.cf.outWire cv.st.accSum.out
    (rStep1.w.preserve (rSlicesSum.w.preserve hEmbCast))
    (rStep1.w.preserve (rSlicesSum.w.preserve hAcc))
    (rStep1.w.preserve rSlicesSum.w.hasTarget)
    rStep1.w.hasTarget
  (rSlicesSum.bind (rStep1.bind rStep2)).widen
    (by
      change (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1)) * cLtwBridgeStep +
        (4 * cLtwBridgeStep + 4 * cLtwBridgeStep) ≤ _
      calc _ = (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeStep := by
            dsimp only [V]; ring
        _ ≤ _ := le_rfl)
    (by
      change (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1)) * cLtwBridgeSym +
        (4 * cLtwBridgeSym + 4 * cLtwBridgeSym) ≤ _
      calc _ = (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeSym := by
            dsimp only [V]; ring
        _ ≤ _ := le_rfl)

private noncomputable def efVerifyNCFormulaZeroCombine {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {F : NCFormula (ZMod 2) n}
    {cv : CircNCFormulaZeroRes cInit w0 w1 xWires F}
    (rDP : AllDPRes ctx cv.st)
    (rEmb : EqvRes rDP.ctxOut
      (efIff (varAt (cv.st.z ⟨0 + ltwVerts F - 1,
          by have := two_le_ltwVerts F; omega⟩))
        (efAnd (varAt (cv.st.z ⟨0, by have := two_le_ltwVerts F; omega⟩)) (varAt cv.cf.outWire)))
      (F.size * (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeStep))
      (F.size * (100 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwBridgeSym)))
    (rAcc : EqvRes rEmb.w.out
      (efIff (varAt (cv.st.z ⟨ltwVerts F - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩))
        (varAt cv.st.accSum.out))
      (20 * (ltwVerts F + 1) ^ 2 * cLtwBridgeStep)
      (20 * (ltwVerts F + 1) ^ 2 * cLtwBridgeSym))
    (rTail : EqvRes rAcc.w.out (efIff (varAt cv.cf.outWire) (varAt w0))
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) +
        (ltwVerts F + 1) + 8) * cLtwBridgeStep)
      ((ltwVerts F * (100 * (n + 1) * (ltwVerts F + 1) ^ 4) +
        (ltwVerts F + 1) + 8) * cLtwBridgeSym)) :
    EqvRes ctx (efIff (varAt cv.cf.outWire) (varAt w0))
      (cVerifyNCFormulaZero n F.size) (cVerifyNCFormulaZeroSym n F.size) :=
  let V := ltwVerts F
  have h2V : 2 ≤ V := two_le_ltwVerts F
  have hV : V ≤ 2 * F.size := ltwVerts_le_two_mul_size F
  have hV1 : V + 1 ≤ 2 * (F.size + 1) := by omega
  have hS1 : 1 ≤ F.size + 1 := Nat.succ_pos _
  have hPoly : 150 * (n + 1) * (V + 1) ^ 3 + F.size * (100 * (n + 1) * (V + 1) ^ 2) +
      20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) ≤
      80000 * (n + 1) * (F.size + 1) ^ 5 := by
    have h1 : 150 * (n + 1) * (V + 1) ^ 3 ≤ 1200 * (n + 1) * (F.size + 1) ^ 5 := by
      have hV3 : (V + 1) ^ 3 ≤ 8 * (F.size + 1) ^ 3 := by
        calc (V + 1) ^ 3 ≤ (2 * (F.size + 1)) ^ 3 := Nat.pow_le_pow_left hV1 3
          _ = 8 * (F.size + 1) ^ 3 := by ring
      have h35 : (F.size + 1) ^ 3 ≤ (F.size + 1) ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
      calc 150 * (n + 1) * (V + 1) ^ 3 ≤ 150 * (n + 1) * (8 * (F.size + 1) ^ 3) :=
            Nat.mul_le_mul_left _ hV3
        _ = 1200 * (n + 1) * (F.size + 1) ^ 3 := by ring
        _ ≤ 1200 * (n + 1) * (F.size + 1) ^ 5 := Nat.mul_le_mul_left _ h35
    have h2 : F.size * (100 * (n + 1) * (V + 1) ^ 2) ≤ 400 * (n + 1) * (F.size + 1) ^ 5 := by
      have hV2 : (V + 1) ^ 2 ≤ 4 * (F.size + 1) ^ 2 := by
        calc (V + 1) ^ 2 ≤ (2 * (F.size + 1)) ^ 2 := Nat.pow_le_pow_left hV1 2
          _ = 4 * (F.size + 1) ^ 2 := by ring
      have h35 : (F.size + 1) ^ 3 ≤ (F.size + 1) ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
      calc F.size * (100 * (n + 1) * (V + 1) ^ 2)
        _ ≤ (F.size + 1) * (100 * (n + 1) * (4 * (F.size + 1) ^ 2)) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ hV2)
        _ = 400 * (n + 1) * (F.size + 1) ^ 3 := by ring
        _ ≤ 400 * (n + 1) * (F.size + 1) ^ 5 := Nat.mul_le_mul_left _ h35
    have h3 : 20 * (V + 1) ^ 2 ≤ 80 * (n + 1) * (F.size + 1) ^ 5 := by
      have hV2 : (V + 1) ^ 2 ≤ 4 * (F.size + 1) ^ 2 := by
        calc (V + 1) ^ 2 ≤ (2 * (F.size + 1)) ^ 2 := Nat.pow_le_pow_left hV1 2
          _ = 4 * (F.size + 1) ^ 2 := by ring
      have h25 : (F.size + 1) ^ 2 ≤ (F.size + 1) ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
      calc 20 * (V + 1) ^ 2 ≤ 20 * (4 * (F.size + 1) ^ 2) := Nat.mul_le_mul_left _ hV2
        _ = 80 * 1 * (F.size + 1) ^ 2 := by ring
        _ ≤ 80 * (n + 1) * (F.size + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
        _ ≤ 80 * (n + 1) * (F.size + 1) ^ 5 := Nat.mul_le_mul_left _ h25
    have h4 : V * (100 * (n + 1) * (V + 1) ^ 4) ≤ 3200 * (n + 1) * (F.size + 1) ^ 5 := by
      have hV5 : (V + 1) ^ 5 ≤ 32 * (F.size + 1) ^ 5 := by
        calc (V + 1) ^ 5 ≤ (2 * (F.size + 1)) ^ 5 := Nat.pow_le_pow_left hV1 5
          _ = 32 * (F.size + 1) ^ 5 := by ring
      calc V * (100 * (n + 1) * (V + 1) ^ 4) ≤ (V + 1) * (100 * (n + 1) * (V + 1) ^ 4) :=
            Nat.mul_le_mul_right _ (Nat.le_succ V)
        _ = 100 * (n + 1) * (V + 1) ^ 5 := by ring
        _ ≤ 100 * (n + 1) * (32 * (F.size + 1) ^ 5) := Nat.mul_le_mul_left _ hV5
        _ = 3200 * (n + 1) * (F.size + 1) ^ 5 := by ring
    have h5 : (V + 1) + 8 ≤ 100 * (n + 1) * (F.size + 1) ^ 5 := by
      have h15 : 1 ≤ (n + 1) * (F.size + 1) ^ 5 := Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos hS1)
      have h8 : 8 ≤ 8 * ((n + 1) * (F.size + 1) ^ 5) := Nat.le_mul_of_pos_right _ h15
      have hV15 : V + 1 ≤ 2 * (n + 1) * (F.size + 1) ^ 5 := by
        calc V + 1 ≤ 2 * (F.size + 1) := hV1
          _ ≤ 2 * (F.size + 1) ^ 5 :=
              Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) (F.size + 1))
          _ = 2 * 1 * (F.size + 1) ^ 5 := by ring
          _ ≤ 2 * (n + 1) * (F.size + 1) ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
      calc (V + 1) + 8 ≤ 2 * (n + 1) * (F.size + 1) ^ 5 + 8 * ((n + 1) * (F.size + 1) ^ 5) :=
            Nat.add_le_add hV15 h8
        _ = 10 * ((n + 1) * (F.size + 1) ^ 5) := by ring
        _ ≤ 100 * ((n + 1) * (F.size + 1) ^ 5) := Nat.mul_le_mul_right _ (by decide)
        _ = 100 * (n + 1) * (F.size + 1) ^ 5 := by ring
    calc 150 * (n + 1) * (V + 1) ^ 3 + F.size * (100 * (n + 1) * (V + 1) ^ 2) +
          20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8)
        = 150 * (n + 1) * (V + 1) ^ 3 + F.size * (100 * (n + 1) * (V + 1) ^ 2) +
            20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + ((V + 1) + 8)) := by
          dsimp only [V]; ring
      _ ≤ 1200 * (n + 1) * (F.size + 1) ^ 5 + 400 * (n + 1) * (F.size + 1) ^ 5 +
            80 * (n + 1) * (F.size + 1) ^ 5 +
            (3200 * (n + 1) * (F.size + 1) ^ 5 + 100 * (n + 1) * (F.size + 1) ^ 5) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (Nat.add_le_add h4 h5)
      _ = 4980 * ((n + 1) * (F.size + 1) ^ 5) := by ring
      _ ≤ 80000 * ((n + 1) * (F.size + 1) ^ 5) := Nat.mul_le_mul_right _ (by decide)
      _ = 80000 * (n + 1) * (F.size + 1) ^ 5 := by ring
  have hStepTot : 150 * (n + 1) * (V + 1) ^ 3 * cLtwBridgeStep +
      F.size * (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeStep) +
      20 * (V + 1) ^ 2 * cLtwBridgeStep +
      (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeStep ≤
      80000 * (n + 1) * (F.size + 1) ^ 5 * cLtwBridgeStep := by
    calc 150 * (n + 1) * (V + 1) ^ 3 * cLtwBridgeStep +
          F.size * (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeStep) +
          20 * (V + 1) ^ 2 * cLtwBridgeStep +
          (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeStep
        = (150 * (n + 1) * (V + 1) ^ 3 + F.size * (100 * (n + 1) * (V + 1) ^ 2) +
            20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8)) *
            cLtwBridgeStep := by dsimp only [V]; ring
      _ ≤ 80000 * (n + 1) * (F.size + 1) ^ 5 * cLtwBridgeStep :=
          Nat.mul_le_mul_right cLtwBridgeStep hPoly
  have hSymTot : 150 * (n + 1) * (V + 1) ^ 3 * cLtwBridgeSym +
      F.size * (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeSym) +
      20 * (V + 1) ^ 2 * cLtwBridgeSym +
      (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeSym ≤
      80000 * (n + 1) * (F.size + 1) ^ 5 * cLtwBridgeSym := by
    calc 150 * (n + 1) * (V + 1) ^ 3 * cLtwBridgeSym +
          F.size * (100 * (n + 1) * (V + 1) ^ 2 * cLtwBridgeSym) +
          20 * (V + 1) ^ 2 * cLtwBridgeSym +
          (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * cLtwBridgeSym
        = (150 * (n + 1) * (V + 1) ^ 3 + F.size * (100 * (n + 1) * (V + 1) ^ 2) +
            20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8)) *
            cLtwBridgeSym := by dsimp only [V]; ring
      _ ≤ 80000 * (n + 1) * (F.size + 1) ^ 5 * cLtwBridgeSym :=
          Nat.mul_le_mul_right cLtwBridgeSym hPoly
  let wp : WirePushed ctx (efIff (varAt cv.cf.outWire) (varAt w0)) :=
    { out := rTail.w.out
      idx := rTail.w.idx
      hasTarget := rTail.w.hasTarget
      preserve := fun h => rTail.w.preserve (rAcc.w.preserve (rEmb.w.preserve (rDP.preserve h)))
      stepDelta := cVerifyNCFormulaZero n F.size
      symDelta := cVerifyNCFormulaZeroSym n F.size
      stepsBound := fvBound4_le rTail.w.stepsBound rAcc.w.stepsBound rEmb.w.stepsBound
        rDP.stepsBound (Nat.mul_le_mul_left (150 * (n + 1) * (V + 1) ^ 3) cLtwStep_le_bridge)
        rEmb.hs rAcc.hs rTail.hs hStepTot
      symBound := fvBound4_le rTail.w.symBound rAcc.w.symBound rEmb.w.symBound
        rDP.symBound (Nat.mul_le_mul_left (150 * (n + 1) * (V + 1) ^ 3) cLtwSym_le_bridge)
        rEmb.hy rAcc.hy rTail.hy hSymTot }
  EqvRes.ofWP wp le_rfl le_rfl

/-- Prove `efIff (varAt cv.cf.outWire) (varAt w0)` inside `EF` whenever `F.evalFormal = 0`. -/
noncomputable def efVerifyNCFormulaZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {F : NCFormula (ZMod 2) n}
    (cv : CircNCFormulaZeroRes cInit w0 w1 xWires F) (hExtC : CircExtends cv.cOut c)
    (hF : F.evalFormal = 0) :
    EqvRes ctx (efIff (varAt cv.cf.outWire) (varAt w0))
      (cVerifyNCFormulaZero n F.size) (cVerifyNCFormulaZeroSym n F.size) :=
  have hExtSt : CircExtends cv.st.cOut c := cv.extSt.trans hExtC
  let rDP := efAllVertexDPLoop ctx gw0 gw1 cv.st hExtSt
  let rEmb := efEmbedBridge rDP.ctxOut gw0 gw1 cv.st hExtSt (DPLines.ofAllDP rDP) F 0 (by omega)
    (eabpEmbed_root F) (cv.cf.wireAt.mono (cv.extCf.trans hExtSt))
  let rAcc := (efAccGridEq rEmb.w.out gw0 gw1 cv.st hExtSt).toBridge
  let rTail := efVerifyNCFormulaZeroTail rAcc.w.out gw0 gw1 cv hExtC hExtSt hF
    rDP.idxZero rEmb.w.idx rAcc.w.idx
    (rAcc.w.preserve (rEmb.w.preserve rDP.hasZero0))
    (rAcc.w.preserve rEmb.w.hasTarget)
    rAcc.w.hasTarget
  efVerifyNCFormulaZeroCombine rDP rEmb rAcc rTail

end FormulaVerify

end PNP.LiTzameretWang
