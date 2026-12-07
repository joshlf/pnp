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

private lemma fvSum2_mul_le {a b T K : Nat} (h : a + b ≤ T) : a * K + b * K ≤ T * K := by
  rw [← Nat.add_mul]; exact Nat.mul_le_mul_right K h

private lemma fvSum3_mul_le {a b c T K : Nat} (h : a + b + c ≤ T) :
    a * K + (b * K + c * K) ≤ T * K := by
  calc a * K + (b * K + c * K) = (a + b + c) * K := by ring
    _ ≤ T * K := Nat.mul_le_mul_right K h

private lemma fvSum4_mul_le {a b c d T K : Nat} (h : a + b + c + d ≤ T) :
    a * K + (b * K + (c * K + d * K)) ≤ T * K := by
  calc a * K + (b * K + (c * K + d * K)) = (a + b + c + d) * K := by ring
    _ ≤ T * K := Nat.mul_le_mul_right K h

private lemma fvMul_11_le_12 {K : Nat} : 11 * K ≤ 12 * K := Nat.mul_le_mul_right K (by decide)
private lemma fvSum3_unit_le {K : Nat} : K + (K + K) ≤ 3 * K := by omega

private lemma fvMulCombine_le {fs gs a1 a2 U0 U K : Nat} (hU : U = U0 * K) (hTail : a1 + a2 ≤ U0) :
    fs * U + (a1 * K + (gs * U + a2 * K)) ≤ (fs + gs + 1) * U := by
  subst hU
  calc _ = (fs + gs) * (U0 * K) + (a1 + a2) * K := by ring
    _ ≤ (fs + gs) * (U0 * K) + U0 * K := Nat.add_le_add_left (Nat.mul_le_mul_right K hTail) _
    _ = (fs + gs + 1) * (U0 * K) := by ring

private lemma fvAddCombine_le {fs gs a1 a2 a3 U0 U K : Nat} (hU : U = U0 * K)
    (hTail : a1 + a2 + a3 ≤ U0) :
    a1 * K + (fs * U + (a2 * K + (gs * U + a3 * K))) ≤ (fs + gs + 1) * U := by
  subst hU
  calc _ = (fs + gs) * (U0 * K) + (a1 + a2 + a3) * K := by ring
    _ ≤ (fs + gs) * (U0 * K) + U0 * K := Nat.add_le_add_left (Nat.mul_le_mul_right K hTail) _
    _ = (fs + gs + 1) * (U0 * K) := by ring

private lemma fvAddSucc_le_3succ (V : Nat) : V + (V + 1) ≤ 3 * (V + 1) := by omega

private lemma fvLinPolyStep_le (V : Nat) : 6 * V * V + 7 * V + 3 * V + 7 + 2 ≤ 11 * (V + 1) ^ 2 := by
  have : 11 * (V + 1) ^ 2 = 11 * (V * V) + 22 * V + 11 := by ring
  rw [this]; have : 6 * V * V = 6 * (V * V) := Nat.mul_assoc 6 V V; omega

private lemma fvLinPolyAll_le (n V : Nat) :
    n * (11 * (V + 1) ^ 2) + (n + 1) ≤ 12 * (n + 1) * (V + 1) ^ 2 := by
  have h1 : n * (11 * (V + 1) ^ 2) ≤ 11 * (n + 1) * (V + 1) ^ 2 := by
    rw [Nat.mul_comm 11 (n + 1), Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  calc _ ≤ 11 * (n + 1) * (V + 1) ^ 2 + (n + 1) * (V + 1) ^ 2 :=
        Nat.add_le_add h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    _ = 12 * (n + 1) * (V + 1) ^ 2 := by ring

private lemma fvPoly3_le {a b d T n V : Nat} (h2V : 2 ≤ V) (hb : b ≤ 3) (hd : d ≤ 18)
    (h : a + 3 ≤ T) :
    a * (n + 1) * (V + 1) ^ 2 + b * (V + 1) + d ≤ T * (n + 1) * (V + 1) ^ 2 := by
  let U := (n + 1) * (V + 1) ^ 2
  have h3 : 3 ≤ V + 1 := by omega
  have h9 : 9 ≤ U := le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul h3 h3)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hB : b * (V + 1) ≤ U := le_trans (Nat.mul_le_mul_right _ hb)
    (le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h3)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  have hM : (a + 3) * U ≤ T * U := Nat.mul_le_mul_right U h
  rw [Nat.add_mul] at hM
  rw [Nat.mul_assoc a, Nat.mul_assoc T]; change a * U + b * (V + 1) + d ≤ T * U; omega

private lemma fvPoly2_3_le {a1 a2 b d T n V : Nat} (h2V : 2 ≤ V) (hb : b ≤ 3) (hd : d ≤ 18)
    (h : a1 + a2 + 3 ≤ T) :
    a1 * (n + 1) * (V + 1) ^ 2 + a2 * (n + 1) * (V + 1) ^ 2 + b * (V + 1) + d ≤
      T * (n + 1) * (V + 1) ^ 2 := by
  have h1 := fvPoly3_le (n := n) h2V hb hd h
  rw [Nat.add_mul, Nat.add_mul] at h1; exact h1

private lemma fvVarPoly_le (n V : Nat) (h2V : 2 ≤ V) :
    3 * (V + 1) + (V + (V + 1)) + (n * (11 * (V + 1) ^ 2) + (n + 1)) + 12 ≤
      100 * (n + 1) * (V + 1) ^ 2 := by
  let U := (n + 1) * (V + 1) ^ 2
  have h1 := fvPoly3_le (n := n) (a := 12) (b := 3) (d := 12) (T := 100) h2V (by decide) (by decide) (by decide)
  have hU1 : V + 1 ≤ U := le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos V))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hU3 : 3 * (V + 1) ≤ U := by
    have h3 : 3 ≤ V + 1 := by omega
    exact le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h3)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hn1 : n * (11 * (V + 1) ^ 2) + (n + 1) ≤ 12 * U := by
    simpa [U, Nat.mul_assoc] using fvLinPolyAll_le n V
  have hU : 1 ≤ U := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _)
  rw [Nat.mul_assoc 100] at h1 ⊢; change _ ≤ 100 * U; omega

private lemma fvPoly0_le {a d T n V : Nat} (h2V : 2 ≤ V) (hd : d ≤ 18) (h : a + 3 ≤ T) :
    a * (n + 1) * (V + 1) ^ 2 + d ≤ T * (n + 1) * (V + 1) ^ 2 := by
  simpa using fvPoly3_le (n := n) (a := a) (b := 0) (d := d) (T := T) h2V (by decide) hd h

private lemma fvAddTail_le (n V : Nat) (h2V : 2 ≤ V) :
    20 * (n + 1) * (V + 1) ^ 2 + 20 * (n + 1) * (V + 1) ^ 2 +
      (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18) ≤ 100 * (n + 1) * (V + 1) ^ 2 := calc
  _ = 52 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18 := by ring
  _ ≤ _ := fvPoly3_le (n := n) (a := 52) (b := 3) (d := 18) (T := 100) h2V (by decide) (by decide) (by decide)

private lemma fvFs_const0_41 {N : Nat} : (GateDef.const0.toFrege (N := N)).formSize ≤ 41 := by simp
private lemma fvFs_var41 {N w : Nat} : (varAt (N := N) w).formSize ≤ 41 := by simp
private lemma fvFs_and17 {N a b : Nat} :
    (efAnd (varAt (N := N) a) (varAt b)).formSize ≤ 17 := by simp [formSize_efAnd]
private lemma fvFs_and41 {N a b : Nat} :
    (efAnd (varAt (N := N) a) (varAt b)).formSize ≤ 41 := by simp [formSize_efAnd]
private lemma fvFs_xor41 {N a b : Nat} :
    (efXor (varAt (N := N) a) (varAt b)).formSize ≤ 41 := by simp [formSize_efXor]
private lemma fvFs_xorConst0Var41 {N a : Nat} :
    (efXor GateDef.const0.toFrege (varAt (N := N) a)).formSize ≤ 41 := by simp [formSize_efXor]
private lemma fvFs_xorVarConst0_41 {N a : Nat} :
    (efXor (varAt (N := N) a) GateDef.const0.toFrege).formSize ≤ 41 := by simp [formSize_efXor]
private lemma fvFs_andAndVar41 {N a b d : Nat} :
    (efAnd (efAnd (varAt (N := N) a) (varAt b)) (varAt d)).formSize ≤ 41 := by simp [formSize_efAnd]
private lemma fvFs_andVarAnd41 {N a b d : Nat} :
    (efAnd (varAt (N := N) a) (efAnd (varAt b) (varAt d))).formSize ≤ 41 := by simp [formSize_efAnd]
private lemma fvFs_andVarXor41 {N a b d : Nat} :
    (efAnd (varAt (N := N) a) (efXor (varAt b) (varAt d))).formSize ≤ 41 := by
  simp [formSize_efAnd, formSize_efXor]
private lemma fvFs_xorAndVar41 {N a b d : Nat} :
    (efXor (efAnd (varAt (N := N) a) (varAt b)) (varAt d)).formSize ≤ 41 := by
  simp [formSize_efXor, formSize_efAnd]
private lemma fvFs_xorXorVar41 {N a b d : Nat} :
    (efXor (efXor (varAt (N := N) a) (varAt b)) (varAt d)).formSize ≤ 41 := by simp [formSize_efXor]
private lemma fvFs_xorVarXor41 {N a b d : Nat} :
    (efXor (varAt (N := N) a) (efXor (varAt b) (varAt d))).formSize ≤ 41 := by simp [formSize_efXor]
private lemma fvFs_xorAndAnd41 {N a b d e : Nat} :
    (efXor (efAnd (varAt (N := N) a) (varAt b)) (efAnd (varAt d) (varAt e))).formSize ≤ 41 := by
  simp [formSize_efXor, formSize_efAnd]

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

private lemma fvScaleEq_le {lhs A B K : Nat} (hLe : A ≤ B) (hEq : lhs = A * K) : lhs ≤ B * K := by
  rw [hEq]; exact Nat.mul_le_mul_right K hLe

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

private noncomputable def fvSubstLeftAnd {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    {φ a a' : FregeFormula (n + (ext0 + c.gates.length))} (b : Nat)
    {iEq iA : Nat}
    (hEq : ctx.b.HasLine iEq (efIff φ (efAnd a (varAt b))))
    (hA : ctx.b.HasLine iA (efIff a a'))
    (hφ : φ.formSize ≤ 41) (ha : a.formSize ≤ 41) (ha' : a'.formSize ≤ 41)
    (hab : (efAnd a (varAt b)).formSize ≤ 41)
    (hab' : (efAnd a' (varAt b)).formSize ≤ 41) :
    EqvRes ctx (efIff φ (efAnd a' (varAt b))) (3 * cLtwStep) (3 * cLtwSymM 41) :=
  let rRf := eqvRefl ctx b
  let rC := eqvFormAndCongr rRf.w.out (rRf.w.preserve hA) rRf.w.hasTarget ha fvFs_var41 ha' fvFs_var41
  let rT := eqvFormTrans rC.w.out (rC.w.preserve (rRf.w.preserve hEq)) rC.w.hasTarget hφ hab hab'
  (rRf.bind (rC.bind rT)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def fvSubstRightAnd {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    {φ b b' : FregeFormula (n + (ext0 + c.gates.length))} (a : Nat)
    {iEq iB : Nat}
    (hEq : ctx.b.HasLine iEq (efIff φ (efAnd (varAt a) b)))
    (hB : ctx.b.HasLine iB (efIff b b'))
    (hφ : φ.formSize ≤ 41) (hb : b.formSize ≤ 41) (hb' : b'.formSize ≤ 41)
    (hab : (efAnd (varAt a) b).formSize ≤ 41)
    (hab' : (efAnd (varAt a) b').formSize ≤ 41) :
    EqvRes ctx (efIff φ (efAnd (varAt a) b')) (3 * cLtwStep) (3 * cLtwSymM 41) :=
  let rRf := eqvRefl ctx a
  let rC := eqvFormAndCongr rRf.w.out rRf.w.hasTarget (rRf.w.preserve hB) fvFs_var41 hb fvFs_var41 hb'
  let rT := eqvFormTrans rC.w.out (rC.w.preserve (rRf.w.preserve hEq)) rC.w.hasTarget hφ hab hab'
  (rRf.bind (rC.bind rT)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def fvSubstLeftXor {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    {φ a a' : FregeFormula (n + (ext0 + c.gates.length))} (b : Nat)
    {iEq iA : Nat}
    (hEq : ctx.b.HasLine iEq (efIff φ (efXor a (varAt b))))
    (hA : ctx.b.HasLine iA (efIff a a'))
    (hφ : φ.formSize ≤ 41) (ha : a.formSize ≤ 41) (ha' : a'.formSize ≤ 41)
    (hab : (efXor a (varAt b)).formSize ≤ 41)
    (hab' : (efXor a' (varAt b)).formSize ≤ 41) :
    EqvRes ctx (efIff φ (efXor a' (varAt b))) (3 * cLtwStep) (3 * cLtwSymM 41) :=
  let rRf := eqvRefl ctx b
  let rC := eqvFormXorCongr rRf.w.out (rRf.w.preserve hA) rRf.w.hasTarget ha fvFs_var41 ha' fvFs_var41
  let rT := eqvFormTrans rC.w.out (rC.w.preserve (rRf.w.preserve hEq)) rC.w.hasTarget hφ hab hab'
  (rRf.bind (rC.bind rT)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def fvSubstRightXor {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    {φ a b b' : FregeFormula (n + (ext0 + c.gates.length))}
    {iEq iB : Nat}
    (hEq : ctx.b.HasLine iEq (efIff φ (efXor a b)))
    (hB : ctx.b.HasLine iB (efIff b b'))
    (hφ : φ.formSize ≤ 41) (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hb' : b'.formSize ≤ 41)
    (hab : (efXor a b).formSize ≤ 41) (hab' : (efXor a b').formSize ≤ 41) :
    EqvRes ctx (efIff φ (efXor a b')) (3 * cLtwStep) (3 * cLtwSymM 41) :=
  let rRf := EqvRes.ofWP (efFormIffRefl ctx a ha) cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rC := eqvFormXorCongr rRf.w.out rRf.w.hasTarget (rRf.w.preserve hB) ha hb ha hb'
  let rT := eqvFormTrans rC.w.out (rC.w.preserve (rRf.w.preserve hEq)) rC.w.hasTarget hφ hab hab'
  (rRf.bind (rC.bind rT)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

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
  let rS1 := fvSubstRightXor rB.w.out (rB.w.preserve rT.w.hasTarget) rB.w.hasTarget
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_var41 fvFs_xor41 fvFs_xor41
  let rS2 := fvSubstLeftXor rS1.w.out gdv (rS1.w.preserve (rB.w.preserve (rT.w.preserve rA.w.hasTarget)))
    rS1.w.hasTarget fvFs_var41 fvFs_var41 fvFs_xor41 fvFs_xor41 fvFs_xorXorVar41
  let rFull := (rA.bind (rT.bind rB)).bind (rS1.bind rS2)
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
            dsimp only [V]; ring
        _ ≤ 85 * (n + 1) * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hPoly)
    (by
      calc _ = (23 * (V + 1) ^ 2 + 2 * (V + 1) + 57 * (n + 1) * (V + 1) ^ 2 + 6) * cLtwSymM 41 := by
            dsimp only [V]; ring
        _ ≤ 85 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hPoly)

private noncomputable def efLinDotZeroStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx' : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (fj : Fin n) (hjL : fj.val < (st.linDot v).sum.elems.length)
    (hLinJ : ∀ u : Fin (ltwVerts F), (ltwEABP F).lin fj u v = 0) :
    EqvRes ctx' (efIff (varAt ((st.linDot v).sum.elems[fj.val]'hjL)) (varAt w0))
      (11 * (ltwVerts F + 1) ^ 2 * cLtwStep) (11 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let ld := st.linDot v
  let gm := (st.gmLinC0 fj v).gm
  have hExtG : CircExtends gm.cOut c := (st.gmLinC0 fj v).ext.trans hExt
  have hZero : ∀ r : Fin V, (∑ u : Fin V, EABP.invSeries (ltwEABP F).epsMat r u *
      (ltwEABP F).lin fj u v) = 0 := fun r =>
    Finset.sum_eq_zero fun u _ => by rw [hLinJ u, mul_zero]
  let rG0 := eqvZ2GridZero ctx' gw0 gw1 gm hExtG hZero
  have hjP : fj.val < ld.prods.length := by rw [← ld.sumElems]; exact hjL
  have hg0 := (ld.gatesOk fj.val hjP).mono hExt
  have h1 : (finList fun q => (st.gmLinC0 q v).gm.finalDot.sum.out).getD fj.val 0 =
      gm.finalDot.sum.out := by simp [finList, List.getD_eq_getElem?_getD, fj.isLt, gm]
  have h2 : (finList xWires).getD fj.val 0 = xWires fj := by
    simp [finList, List.getD_eq_getElem?_getD, fj.isLt]
  have hg1 : IsGateAt c (ld.sum.elems[fj.val]'hjL) (.and gm.finalDot.sum.out (xWires fj)) := by
    rw [h1, h2] at hg0; simp only [List.getElem_of_eq ld.sumElems _]; exact hg0
  let rAnd := eqvAndLeftZero rG0.w.out gw0 hg1 rG0.w.hasTarget
  have hPoly := fvLinPolyStep_le V
  (rG0.bind rAnd).widen
    (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwStep) hPoly)
    (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwSymM 41) hPoly)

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
      exact efLinDotZeroStep ctx' gw0 gw1 st hExt v ⟨i, hi⟩ hiL (hLinZ ⟨i, hi⟩))
    n le_rfl
  have hZEq : ∀ (i : Nat) (hi : i < ld.sum.elems.length),
      rEls.ctxOut.b.HasLine (rEls.idxOut i) (efIff (varAt (ld.sum.elems[i]'hi)) (varAt w0)) := fun i hi => by
    have hiN : i < n := by rw [hLDLen] at hi; exact hi
    have h1 := rEls.hasLine i hiN
    dsimp only [tgt] at h1; simp only [hi, ↓reduceDIte] at h1; exact h1
  let rAll := eqvSumAllZero rEls.ctxOut gw0 hLDV rEls.idxOut hZEq
  have hPoly := fvLinPolyAll_le n V
  EqvRes.ofWP
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 12 * (n + 1) * (V + 1) ^ 2 * cLtwStep
      symDelta := 12 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hLDLen] using rAll.hs) (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwStep) hPoly)
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hLDLen] using rAll.hy) (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwSymM 41) hPoly) }
    le_rfl le_rfl

private lemma efEpsDiffGateAt {n ext0 : Nat} {c : CircBuilder (n + ext0)} {w0 w1 : Nat}
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (u : Nat) (hu : u < ltwVerts F)
    (huG : u < (st.gmEpsDiff v).sum.elems.length) :
    IsGateAt c ((st.gmEpsDiff v).sum.elems[u]'huG)
      (.and (st.mvZ.cols ⟨u, hu⟩).sum.out (z2Wire w0 w1 ((ltwEABP F).eps ⟨u, hu⟩ v))) := by
  have huP : u < (st.gmEpsDiff v).prods.length := by rw [← (st.gmEpsDiff v).sumElems]; exact huG
  have hg0 := ((st.gmEpsDiff v).gatesOk u huP).mono hExt
  have h1 : (finList fun q => (st.mvZ.cols q).sum.out).getD u 0 = (st.mvZ.cols ⟨u, hu⟩).sum.out := by
    simp only [finList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu, ↓reduceDIte]; rfl
  have h2 : (finList fun q => z2Wire w0 w1 ((ltwEABP F).eps q v)).getD u 0 =
      z2Wire w0 w1 ((ltwEABP F).eps ⟨u, hu⟩ v) := by
    simp only [finList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu, ↓reduceDIte]; rfl
  rw [h1, h2] at hg0
  have heq : (st.gmEpsDiff v).prods[u]'huP = (st.gmEpsDiff v).sum.elems[u]'huG := by
    simp only [List.getElem_of_eq (st.gmEpsDiff v).sumElems _]
  rw [← heq]; exact hg0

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
      have hg1 := efEpsDiffGateAt st hExt v u hu huG
      have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
      rw [hEpsZ ⟨u, hu⟩, hzw] at hg1
      exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hZEq : ∀ (u : Nat) (hu : u < gd.sum.elems.length),
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) := fun u hu => by
    have huV : u < V := by rw [hGDLen] at hu; exact hu
    have h1 := rEls.hasLine u huV
    dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte] at h1; exact h1
  let rAll := eqvSumAllZero rEls.ctxOut gw0 hGDV rEls.idxOut hZEq
  EqvRes.ofWP
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs) (fvSum2_mul_le (fvAddSucc_le_3succ V))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy) (fvSum2_mul_le (fvAddSucc_le_3succ V)) } le_rfl le_rfl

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
      have hg1 := efEpsDiffGateAt st hExt v u hu huG
      by_cases hu0 : u = u0.val
      · simp only [hu0, ↓reduceIte] at hg1 ⊢
        have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        rw [show (⟨u, hu⟩ : Fin V) = u0 from Fin.ext hu0, hEpsOne, hzw] at hg1
        exact efWireAndOneRight_ltw ctx' gw1 hg1
      · simp only [hu0, ↓reduceIte] at hg1 ⊢
        have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
        rw [hEpsOther ⟨u, hu⟩ (fun h => hu0 (congrArg Fin.val h)), hzw] at hg1
        exact efWireAndZeroRight_ltw ctx' gw0 hg1)
    V le_rfl
  have hT : rEls.ctxOut.b.HasLine (rEls.idxOut u0.val)
      (efIff (varAt (gd.sum.elems[u0.val]'(by rw [hGDLen]; exact u0.isLt))) (varAt (st.z u0))) := by
    have h1 := rEls.hasLine u0.val u0.isLt
    have hu0G : u0.val < gd.sum.elems.length := by rw [hGDLen]; exact u0.isLt
    dsimp only [tgt] at h1; simp only [hu0G, ↓reduceDIte, ↓reduceIte] at h1; exact h1
  have hZ : ∀ (u : Nat) (hu : u < gd.sum.elems.length), u ≠ u0.val →
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) := fun u hu hne => by
    have huV : u < V := by rw [hGDLen] at hu; exact hu
    have h1 := rEls.hasLine u huV
    dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte, hne, ↓reduceIte] at h1; exact h1
  let rAll := eqvSumSingleTerm rEls.ctxOut gw0 hGDV u0.val (by rw [hGDLen]; exact u0.isLt)
    (st.z u0) rEls.idxOut hT hZ
  EqvRes.ofWP
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs) (fvSum2_mul_le (fvAddSucc_le_3succ V))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy) (fvSum2_mul_le (fvAddSucc_le_3succ V)) } le_rfl le_rfl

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
      have hg1 := efEpsDiffGateAt st hExt v u hu huG
      by_cases hu1 : u = u1.val
      · simp only [hu1, ↓reduceIte] at hg1 ⊢
        have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        rw [show (⟨u, hu⟩ : Fin V) = u1 from Fin.ext hu1, hEps1, hzw] at hg1
        exact efWireAndOneRight_ltw ctx' gw1 hg1
      · by_cases hu2 : u = u2.val
        · have hzw : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
          rw [show (⟨u, hu⟩ : Fin V) = u2 from Fin.ext hu2, hEps2, hzw] at hg1
          simp only [hu1, ↓reduceIte]; simp only [hu2, ↓reduceIte] at hg1 ⊢
          exact efWireAndOneRight_ltw ctx' gw1 hg1
        · simp only [hu1, hu2, ↓reduceIte]
          have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
          rw [hEpsOther ⟨u, hu⟩ (fun h => hu1 (congrArg Fin.val h))
            (fun h => hu2 (congrArg Fin.val h)), hzw] at hg1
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
      rEls.ctxOut.b.HasLine (rEls.idxOut u) (efIff (varAt (gd.sum.elems[u]'hu)) (varAt w0)) := fun u hu hn1 hn2 => by
    have huV : u < V := by rw [hGDLen] at hu; exact hu
    have h1 := rEls.hasLine u huV
    dsimp only [tgt] at h1; simp only [hu, ↓reduceDIte, hn1, hn2, ↓reduceIte] at h1; exact h1
  let rAll := eqvSumTwoTerms rEls.ctxOut gw0 (st.z u1) (st.z u2) hGDV u1.val u2.val h12
    (by rw [hGDLen]; exact u2.isLt) rEls.idxOut hT1 hT2 hZ
  EqvRes.ofWP
    { out := rAll.w.out
      idx := rAll.w.idx
      hasTarget := rAll.w.hasTarget
      preserve := fun h => rAll.w.preserve (rEls.preserve h)
      stepDelta := 3 * (V + 1) * cLtwStep
      symDelta := 3 * (V + 1) * cLtwSymM 41
      stepsBound := fvBound2_le rAll.w.stepsBound rEls.stepsBound le_rfl
        (by simpa [hGDLen] using rAll.hs) (fvSum2_mul_le (fvAddSucc_le_3succ V))
      symBound := fvBound2_le rAll.w.symBound rEls.symBound le_rfl
        (by simpa [hGDLen] using rAll.hy) (fvSum2_mul_le (fvAddSucc_le_3succ V)) } le_rfl le_rfl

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
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_var41
  let rU0 := eqvUnfold rCg1.w.out gw0
  let rCg1b := eqvFormXorCongr rU0.w.out (rU0.w.preserve (rCg1.w.preserve rRw1.w.hasTarget))
    rU0.w.hasTarget fvFs_var41 fvFs_var41 fvFs_var41 fvFs_const0_41
  let rZ1 := EqvRes.ofWP (efFormXorZeroRight rCg1b.w.out (varAt w1) fvFs_var41)
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rTrA := eqvFormTrans rZ1.w.out (rZ1.w.preserve rCg1b.w.hasTarget) rZ1.w.hasTarget
    fvFs_xor41 fvFs_xorVarConst0_41 fvFs_var41
  let rTrB := eqvFormTrans rTrA.w.out
    (rTrA.w.preserve (rZ1.w.preserve (rCg1b.w.preserve (rU0.w.preserve rCg1.w.hasTarget))))
    rTrA.w.hasTarget fvFs_xor41 fvFs_xor41 fvFs_var41
  let rC2 := eqvFormXorCongr rTrB.w.out rTrB.w.hasTarget (rTrB.w.preserve (rTrA.w.preserve
    (rZ1.w.preserve (rCg1b.w.preserve (rU0.w.preserve (rCg1.w.preserve (rRw1.w.preserve hED)))))))
    fvFs_xor41 fvFs_var41 fvFs_var41 fvFs_var41
  let rTrC := eqvFormTrans rC2.w.out
    (rC2.w.preserve (rTrB.w.preserve (rTrA.w.preserve (rZ1.w.preserve (rCg1b.w.preserve
      (rU0.w.preserve (rCg1.w.preserve (rRw1.w.preserve hDP))))))))
    rC2.w.hasTarget fvFs_var41 fvFs_xorXorVar41 fvFs_xor41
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
    (rED.w.preserve (rLD.w.preserve rDP0.w.hasTarget)) (rED.w.preserve rLD.w.hasTarget) rED.w.hasTarget
  have hPoly := fvPoly2_3_le (n := n) (a1 := 85) (a2 := 12) (b := 3) (d := 9) (T := 105)
    (two_le_ltwVerts F) (by decide) (by decide) (by decide)
  (rDP0.bind (rLD.bind (rED.bind rTail))).widen
    (fvScaleEq_le hPoly (by ring)) (fvScaleEq_le hPoly (by ring))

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

private noncomputable def efVertexPosDPTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (zv ld ed : Nat) {iDP : Nat}
    (hDP : ctx.b.HasLine iDP (efIff (varAt zv) (efXor (efXor (varAt w0) (varAt ld)) (varAt ed)))) :
    EqvRes ctx (efIff (varAt zv) (efXor (varAt ld) (varAt ed))) (7 * cLtwStep) (7 * cLtwSymM 41) :=
  let rU0 := eqvUnfold ctx gw0
  let rR1 := eqvRefl rU0.w.out ld
  let rC1 := eqvFormXorCongr rR1.w.out (rR1.w.preserve rU0.w.hasTarget) rR1.w.hasTarget
    fvFs_var41 fvFs_var41 fvFs_const0_41 fvFs_var41
  let rZl := EqvRes.ofWP (efFormXorZeroLeft rC1.w.out (varAt ld) fvFs_var41)
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rT1 := eqvFormTrans rZl.w.out (rZl.w.preserve rC1.w.hasTarget) rZl.w.hasTarget
    fvFs_xor41 fvFs_xorConst0Var41 fvFs_var41
  let rT2 := fvSubstLeftXor rT1.w.out ed
    (rT1.w.preserve (rZl.w.preserve (rC1.w.preserve (rR1.w.preserve (rU0.w.preserve hDP)))))
    rT1.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_var41 fvFs_xorXorVar41 fvFs_xor41
  (rU0.bind (rR1.bind (rC1.bind (rZl.bind (rT1.bind rT2))))).widen
    (le_of_eq (by ring)) (le_of_eq (by ring))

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
  let rTail := efVertexPosDPTail rDP0.w.out gw0 (st.z v) (st.linDot v).sum.out (st.gmEpsDiff v).sum.out
    rDP0.w.hasTarget
  have hPoly := fvPoly0_le (n := n) (a := 85) (d := 7) (T := 90)
    (two_le_ltwVerts F) (by decide) (by decide)
  (rDP0.bind rTail).widen
    (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwStep) hPoly)
    (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwSymM 41) hPoly)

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
    let U3 := (n + 1) * (V + 1) ^ 3
    have hV1 : V ≤ V + 1 := Nat.le_succ V
    have hAZ1 : V * (V * ((n + 1) * (3 * V + 4))) ≤ 4 * U3 := calc
      _ ≤ (V + 1) * ((V + 1) * ((n + 1) * (4 * (V + 1)))) :=
          Nat.mul_le_mul hV1 (Nat.mul_le_mul hV1 (Nat.mul_le_mul_left _ (by omega)))
      _ = 4 * U3 := by dsimp [U3]; ring
    have hZ01 : 105 * (n + 1) * (V + 1) ^ 2 ≤ 35 * U3 := calc
      _ = 35 * (n + 1) * (V + 1) ^ 2 * 3 := by ring
      _ ≤ 35 * (n + 1) * (V + 1) ^ 2 * (V + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 35 * U3 := by dsimp [U3]; ring
    have hL1 : V * (90 * (n + 1) * (V + 1) ^ 2) ≤ 90 * U3 := calc
      _ ≤ (V + 1) * (90 * (n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_right _ hV1
      _ = 90 * U3 := by dsimp [U3]; ring
    have hSum : 4 * U3 + 35 * U3 + 90 * U3 ≤ 150 * U3 := by rw [← Nat.add_mul, ← Nat.add_mul]; omega
    exact le_trans (Nat.add_le_add (Nat.add_le_add hAZ1 hZ01) hL1) (by simpa [U3, Nat.mul_assoc] using hSum)
  { ctxOut := rLoop.ctxOut
    idxZero := rZ0.w.idx
    idxDP := fun v => rLoop.idxOut v.val
    preserve := fun h => rLoop.preserve (rZ0.w.preserve (rAZ.preserve h))
    hasZero0 := rLoop.preserve rZ0.w.hasTarget
    hasDPPos := fun v hv => by
      have hvV : v.val < V := v.isLt
      have h1 := rLoop.hasLine v.val v.isLt
      dsimp only [tgt] at h1; simp only [hvV, hv, ↓reduceDIte, ↓reduceIte] at h1; simpa [Fin.eta] using h1
    stepsBound := fvBound3_le rLoop.stepsBound rZ0.w.stepsBound rAZ.stepsBound le_rfl rZ0.hs le_rfl
      (fvScaleEq_le hPoly (by dsimp only [V]; ring))
    symBound := fvBound3_le rLoop.symBound rZ0.w.symBound rAZ.symBound le_rfl rZ0.hy le_rfl
      (fvScaleEq_le hPoly (by dsimp only [V]; ring)) }

private noncomputable def efAccGridColStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx' : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (hAGV : st.accGrid.Valid c w0) (vSnk : Fin (ltwVerts F)) (hvSnk : vSnk.val = ltwVerts F - 1)
    (hExtZ : CircExtends st.mvZ.cOut c) (hMvColLen : (st.mvZ.cols vSnk).sum.elems.length = ltwVerts F)
    (hMvColGates : ∀ (u : Fin (ltwVerts F)) (_huMP : u.val < (st.mvZ.cols vSnk).prods.length),
      IsGateAt st.mvZ.cOut ((st.mvZ.cols vSnk).sum.elems[u.val]'(by rw [hMvColLen]; exact u.isLt))
        (.and (st.sigma u).out (z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat) u vSnk))))
    (u : Nat) (hu : u < ltwVerts F)
    (huCT : u < st.accGrid.colTot.elems.length) (huM : u < (st.mvZ.cols vSnk).sum.elems.length) :
    EqvRes ctx'
      (efIff (varAt (st.accGrid.colTot.elems[u]'huCT)) (varAt ((st.mvZ.cols vSnk).sum.elems[u]'huM)))
      ((2 * ltwVerts F + 7) * cLtwStep) ((2 * ltwVerts F + 7) * cLtwSymM 41) :=
  let V := ltwVerts F
  let mvCol := st.mvZ.cols vSnk
  have huG : u < st.accGrid.cols.length := by rw [st.accGridColsLen]; exact hu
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
      have heEnt : (st.accGrid.cols[u]'huG).elems[k]'hkC = (st.sliceDots kf).prods.getD u w0 := by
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
      have hX2 : (finList fun q => z2Wire w0 w1 ((ltwToHomogSlice F V).acceptVec q)).getD u 0 = cW := by
        have h2V : 2 ≤ V := two_le_ltwVerts F
        have hSnk : (⟨ltwVerts F - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin V) = vSnk :=
          Fin.ext hvSnk.symm
        simp [finList, List.getD_eq_getElem?_getD, huV, uf, cW, ltwToHomogSlice, EABP.toHomogSlice, hSnk]
      rw [hX1, hX2] at hDotG
      have hgAnd : IsGateAt c ((st.accGrid.cols[u]'huG).elems[k]'hkC)
          (.and ((st.sigma uf).elems[k]'(by omega)) cW) := by rw [heEnt, hProd]; exact hDotG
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
  have hgMv' : IsGateAt c (mvCol.sum.elems[u]'huM) (.and (st.sigma uf).out cW) :=
    (hMvColGates uf huMP).mono hExtZ
  let rBr := efWireAndRightBridge rRef.w.out hgMv' (rRef.w.preserve rScale.w.hasTarget) rRef.w.hasTarget
  have hTail : ((st.accGrid.cols[u]'huG).elems.length + 1) + (1 + 5) ≤ V + 7 := by rw [hGColLen]
  let rTail : EqvRes rScEls.ctxOut
      (efIff (varAt (st.accGrid.colTot.elems[u]'huCT)) (varAt (mvCol.sum.elems[u]'huM)))
      ((V + 7) * cLtwStep) ((V + 7) * cLtwSymM 41) :=
    ((rScale.bind (rRef.bind rBr)).cast
      (congrArg (fun x => efIff (varAt x) (varAt (mvCol.sum.elems[u]'huM))) heCT.symm)).widen
      (fvScaleEq_le hTail (by ring)) (fvScaleEq_le hTail (by ring))
  have hStepTot : V + (V + 7) ≤ 2 * V + 7 := by omega
  EqvRes.ofWP
    { out := rTail.w.out
      idx := rTail.w.idx
      hasTarget := rTail.w.hasTarget
      preserve := fun h => rTail.w.preserve (rScEls.preserve h)
      stepDelta := (2 * V + 7) * cLtwStep
      symDelta := (2 * V + 7) * cLtwSymM 41
      stepsBound := fvBound2_le rTail.w.stepsBound rScEls.stepsBound le_rfl rTail.hs
        (fvSum2_mul_le hStepTot)
      symBound := fvBound2_le rTail.w.symBound rScEls.symBound le_rfl rTail.hy
        (fvSum2_mul_le hStepTot) } le_rfl le_rfl

/-- Bridge the sink vertex `st.z ⟨V - 1, _⟩` to `st.accSum.out` via `st.accGrid`. -/
noncomputable def efAccGridEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c) :
    EqvRes ctx
      (efIff (varAt (st.z ⟨ltwVerts F - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩))
        (varAt st.accSum.out))
      (20 * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (20 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F; let _ := gw1
  have h2V : 2 ≤ V := two_le_ltwVerts F
  let vSnk : Fin V := ⟨V - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hAGV : st.accGrid.Valid c w0 := WireGrid.mono hExt st.accGridValid
  have hAGRowLen : st.accGrid.rowSums.length = V := by simpa using congrArg List.length st.accGridRowElems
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
  have hMvColLen : mvCol.sum.elems.length = V := by rw [mvCol.sumElems, mvCol.lenEq, finList_length]
  have hMvColGates : ∀ (u : Fin V) (huMP : u.val < mvCol.prods.length),
      IsGateAt st.mvZ.cOut (mvCol.sum.elems[u.val]'(by rw [hMvColLen]; exact u.isLt))
        (.and (st.sigma u).out (z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat) u vSnk))) :=
    fun u huMP => by
      have hgMv := mvCol.gatesOk u.val huMP
      have huV : u.val < ltwVerts F := u.isLt
      have hXM1 : (finList fun q => (st.sigma q).out).getD u.val 0 = (st.sigma u).out := by
        simp [finList, List.getD_eq_getElem?_getD, huV]
      have hXM2 : (finList fun q => z2Wire w0 w1
          ((EABP.invSeries (ltwEABP F).epsMat) q vSnk)).getD u.val 0 =
          z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat) u vSnk) := by
        simp [finList, List.getD_eq_getElem?_getD, huV]
      rw [hXM1, hXM2] at hgMv
      simpa only [List.getElem_of_eq mvCol.sumElems _] using hgMv
  let colTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun u =>
    if hu : u < st.accGrid.colTot.elems.length then
      efIff (varAt (st.accGrid.colTot.elems[u]'hu)) (varAt (mvCol.sum.elems[u]'(by omega)))
    else .falsum
  let rCols := wireIdxLoopSY rGrid.w.out colTgt V ((2 * V + 7) * cLtwStep) ((2 * V + 7) * cLtwSymM 41)
    (fun ctx' u hu _ => by
      have huCT : u < st.accGrid.colTot.elems.length := by rw [hColTotLen]; exact hu
      dsimp only [colTgt]; simp only [huCT, ↓reduceDIte]
      exact efAccGridColStep ctx' gw0 st hExt hAGV vSnk rfl hExtZ hMvColLen
        hMvColGates u hu huCT (by rw [hMvColLen]; exact hu))
    V le_rfl
  have hColEq : ∀ (u : Nat) (hu : u < st.accGrid.colTot.elems.length),
      rCols.ctxOut.b.HasLine (rCols.idxOut u)
        (efIff (varAt (st.accGrid.colTot.elems[u]'hu)) (varAt (mvCol.sum.elems[u]'(by omega)))) :=
    fun u hu => by
      have huV : u < V := by rw [hColTotLen] at hu; exact hu
      have h1 := rCols.hasLine u huV
      dsimp only [colTgt] at h1; simp only [hu, ↓reduceDIte] at h1; exact h1
  let rCong := eqvSumCongr rCols.ctxOut hColTotV hMvColV (by omega) rCols.idxOut hColEq
  let rTr := eqvTrans rCong.w.out (rCong.w.preserve (rCols.preserve rGrid.w.hasTarget)) rCong.w.hasTarget
  let rSym := eqvSymm rTr.w.out rTr.w.hasTarget
  have hPoly : (V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1 ≤ 20 * (V + 1) ^ 2 := by
    have hl : (V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 + 1 = 5 * (V * V) + 17 * V + 9 := by ring
    have hr : 20 * (V + 1) ^ 2 = 20 * (V * V) + 40 * V + 20 := by ring
    rw [hl, hr]; omega
  EqvRes.ofWP
    { out := rSym.w.out
      idx := rSym.w.idx
      hasTarget := by simpa [CircLayerState.z, mvCol, vSnk] using rSym.w.hasTarget
      preserve := fun h => rSym.w.preserve (rTr.w.preserve (rCong.w.preserve (rCols.preserve (rGrid.w.preserve h))))
      stepDelta := 20 * (V + 1) ^ 2 * cLtwStep
      symDelta := 20 * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := fvBound4_le rSym.w.stepsBound
        (fvBound2_le rTr.w.stepsBound rCong.w.stepsBound
          (by simpa [hColTotLen] using rCong.hs) rTr.hs le_rfl)
        rCols.stepsBound rGrid.w.stepsBound rGrid.hs le_rfl le_rfl rSym.hs
        (fvScaleEq_le hPoly (by dsimp only [V]; ring))
      symBound := fvBound4_le rSym.w.symBound
        (fvBound2_le rTr.w.symBound rCong.w.symBound
          (by simpa [hColTotLen] using rCong.hy) rTr.hy le_rfl)
        rCols.symBound rGrid.w.symBound rGrid.hy le_rfl le_rfl rSym.hy
        (fvScaleEq_le hPoly (by dsimp only [V]; ring)) } le_rfl le_rfl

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
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_var41
  let rTr := eqvFormTrans rCg.w.out (rCg.w.preserve (rED.w.preserve (rLD.w.preserve hDP)))
    rCg.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_xor41
  let rFin := eqvCancelXorLeftZeroForm rTr.w.out gw0 (varAt (st.z u0)) rTr.w.hasTarget fvFs_var41
  have hPoly := fvPoly3_le (n := n) (a := 12) (b := 3) (d := 3) (T := 20)
    (two_le_ltwVerts F) (by decide) (by decide) (by decide)
  (rLD.bind (rED.bind (rCg.bind (rTr.bind rFin)))).widen
    (fvScaleEq_le hPoly (by ring))
    (fvScaleEq_le hPoly (by ring))

private lemma fvEabp_linZero {n : Nat} {F G : NCFormula (ZMod 2) n} {off : Nat}
    {hOff : off + ltwVerts G ≤ ltwVerts F} (hE : EABPEmbed (ltwEABP F) G off hOff)
    (v' : Fin (ltwVerts G)) (hvPos : 0 < v'.val)
    (v : Fin (ltwVerts F)) (hv : v.val = off + v'.val) (i : Fin n) (u : Fin (ltwVerts F))
    (hIn : ∀ u' : Fin (ltwVerts G), u.val = off + u'.val → (ltwEABP G).lin i u' v' = 0) :
    (ltwEABP F).lin i u v = 0 := by
  have hvEq : v = ⟨off + v'.val, by omega⟩ := Fin.ext hv
  rw [hvEq]
  by_cases hu : u.val < off ∨ off + ltwVerts G ≤ u.val
  · exact (hE.outsideZero u v' hvPos hu).2 i
  · have huGe : off ≤ u.val := Nat.le_of_not_lt fun h => hu (Or.inl h)
    have huLt : u.val < off + ltwVerts G := Nat.lt_of_not_le fun h => hu (Or.inr h)
    let u' : Fin (ltwVerts G) := ⟨u.val - off, by omega⟩
    have huEq : u = ⟨off + u'.val, by dsimp only [u']; omega⟩ := Fin.ext (by dsimp only [u']; omega)
    rw [huEq, hE.linInside i u' v']; exact hIn u' (by dsimp only [u']; omega)

private lemma fvEabp_epsOne {n : Nat} {F G : NCFormula (ZMod 2) n} {off : Nat}
    {hOff : off + ltwVerts G ≤ ltwVerts F} (hE : EABPEmbed (ltwEABP F) G off hOff)
    (u' v' : Fin (ltwVerts G)) (u v : Fin (ltwVerts F))
    (hu : u.val = off + u'.val) (hv : v.val = off + v'.val)
    (hIn : (ltwEABP G).eps u' v' = 1) : (ltwEABP F).eps u v = 1 := by
  have huEq : u = ⟨off + u'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left u'.isLt off) hOff⟩ :=
    Fin.ext hu
  have hvEq : v = ⟨off + v'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left v'.isLt off) hOff⟩ :=
    Fin.ext hv
  exact (congrArg₂ (ltwEABP F).eps huEq hvEq).trans ((hE.epsInside u' v').trans hIn)

private lemma fvEabp_epsZero {n : Nat} {F G : NCFormula (ZMod 2) n} {off : Nat}
    {hOff : off + ltwVerts G ≤ ltwVerts F} (hE : EABPEmbed (ltwEABP F) G off hOff)
    (v' : Fin (ltwVerts G)) (hvPos : 0 < v'.val)
    (v : Fin (ltwVerts F)) (hv : v.val = off + v'.val) (u : Fin (ltwVerts F))
    (hIn : ∀ u' : Fin (ltwVerts G), u.val = off + u'.val → (ltwEABP G).eps u' v' = 0) :
    (ltwEABP F).eps u v = 0 := by
  have hvEq : v = ⟨off + v'.val, by omega⟩ := Fin.ext hv
  rw [hvEq]
  by_cases hu : u.val < off ∨ off + ltwVerts G ≤ u.val
  · exact (hE.outsideZero u v' hvPos hu).1
  · have huGe : off ≤ u.val := Nat.le_of_not_lt fun h => hu (Or.inl h)
    have huLt : u.val < off + ltwVerts G := Nat.lt_of_not_le fun h => hu (Or.inr h)
    let u' : Fin (ltwVerts G) := ⟨u.val - off, by omega⟩
    have huEq : u = ⟨off + u'.val, by dsimp only [u']; omega⟩ := Fin.ext (by dsimp only [u']; omega)
    rw [huEq, hE.epsInside u' v']; exact hIn u' (by dsimp only [u']; omega)

private lemma eabp_const_linZ {n : Nat} {F : NCFormula (ZMod 2) n} {k : ZMod 2} {off : Nat}
    (hOff : off + ltwVerts (.const k) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.const k) off hOff)
    (vExit : Fin (ltwVerts F)) (hv : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vExit = 0 := fun i u =>
  fvEabp_linZero hE ⟨1, by simp [ltwVerts]⟩ Nat.zero_lt_one vExit (by rw [hv]) i u fun _ _ => rfl

private lemma eabp_const_epsZ {n : Nat} {F : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.const (0 : ZMod 2)) ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) (.const (0 : ZMod 2)) off hOff)
    (vExit : Fin (ltwVerts F)) (hv : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), (ltwEABP F).eps u vExit = 0 := fun u =>
  fvEabp_epsZero hE ⟨1, by simp [ltwVerts]⟩ Nat.zero_lt_one vExit (by rw [hv]) u fun _ _ => by
    simp [ltwEABP, ltwEabpConst]

private lemma eabp_const_epsOne {n : Nat} {F : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.const (1 : ZMod 2)) ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) (.const (1 : ZMod 2)) off hOff)
    (vOff vExit : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hve : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vOff vExit = 1 :=
  fvEabp_epsOne hE ⟨0, by simp [ltwVerts]⟩ ⟨1, by simp [ltwVerts]⟩ vOff vExit
    (by rw [hvo]; simp) (by rw [hve]) rfl

private lemma eabp_const_epsOther {n : Nat} {F : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.const (1 : ZMod 2)) ≤ ltwVerts F)
    (hE : EABPEmbed (ltwEABP F) (.const (1 : ZMod 2)) off hOff)
    (vOff vExit : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hve : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), u ≠ vOff → (ltwEABP F).eps u vExit = 0 := fun u huNe =>
  fvEabp_epsZero hE ⟨1, by simp [ltwVerts]⟩ Nat.zero_lt_one vExit (by rw [hve]) u fun u' hu => by
    have hu'1 : u'.val ≠ 0 := fun h => huNe (Fin.ext (by rw [hu, hvo, h]; simp))
    dsimp only [ltwEABP, ltwEabpConst]; simp [hu'1]

private noncomputable def efEmbedConstZeroTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (zOff zExit ld ed : Nat) {iDP iLD iED : Nat}
    (hDP : ctx.b.HasLine iDP (efIff (varAt zExit) (efXor (varAt ld) (varAt ed))))
    (hLD : ctx.b.HasLine iLD (efIff (varAt ld) (varAt w0)))
    (hED : ctx.b.HasLine iED (efIff (varAt ed) (varAt w0))) :
    EqvRes ctx (efIff (varAt zExit) (efAnd (varAt zOff) (varAt w0)))
      (14 * cLtwStep) (14 * cLtwSymM 41) :=
  let rCg := eqvFormXorCongr ctx hLD hED fvFs_var41 fvFs_var41 fvFs_var41 fvFs_var41
  let rU0 := eqvUnfold rCg.w.out gw0
  let rU0S := eqvFormSymm rU0.w.out rU0.w.hasTarget fvFs_var41 fvFs_const0_41
  let rSelf := EqvRes.ofWP (efFormXorSelf rU0S.w.out (varAt w0) fvFs_var41)
    cSchemaStep_le_cLtw cWireSym_le_cLtw
  let rZ0 := eqvFormTrans rSelf.w.out rSelf.w.hasTarget (rSelf.w.preserve rU0S.w.hasTarget)
    fvFs_xor41 fvFs_const0_41 fvFs_var41
  let rT1 := eqvFormTrans rZ0.w.out
    (rZ0.w.preserve (rSelf.w.preserve (rU0S.w.preserve (rU0.w.preserve rCg.w.hasTarget))))
    rZ0.w.hasTarget fvFs_xor41 fvFs_xor41 fvFs_var41
  let rT2 := eqvFormTrans rT1.w.out
    (rT1.w.preserve (rZ0.w.preserve (rSelf.w.preserve (rU0S.w.preserve (rU0.w.preserve
      (rCg.w.preserve hDP))))))
    rT1.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_var41
  let rAz := eqvFormAndZeroRight rT2.w.out gw0 zOff
  let rAzS := eqvFormSymm rAz.w.out rAz.w.hasTarget fvFs_and41 fvFs_var41
  let rFin := eqvFormTrans rAzS.w.out (rAzS.w.preserve (rAz.w.preserve rT2.w.hasTarget))
    rAzS.w.hasTarget fvFs_var41 fvFs_var41 fvFs_and41
  (rCg.bind (rU0.bind (rU0S.bind (rSelf.bind (rZ0.bind
    (rT1.bind (rT2.bind (rAz.bind (rAzS.bind rFin))))))))).widen
    (le_of_eq (by ring)) (le_of_eq (by ring))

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
      by simp only [ltwVerts] at hOff ⊢; omega⟩ : Fin V) = vExit := Fin.ext (by simp [ltwVerts, vExit])
  have hwGEq : wG = z2Wire w0 w1 k := hW
  have hDP := dp.hasDPPos vExit (by simp [vExit])
  have hLinZ := eabp_const_linZ hOff hE vExit rfl
  by_cases hk0 : k = 0
  · subst hk0
    have hEpsZ := eabp_const_epsZ hOff hE vExit rfl
    let rLD := efLinDotZeroAtVertex ctx gw0 gw1 st hExt vExit hLinZ
    let rED := efEpsZeroAtVertex rLD.w.out gw0 st hExt vExit hEpsZ
    let rTail := efEmbedConstZeroTail rED.w.out gw0 (st.z vOff) (st.z vExit)
      (st.linDot vExit).sum.out (st.gmEpsDiff vExit).sum.out
      (rED.w.preserve (rLD.w.preserve hDP)) (rED.w.preserve rLD.w.hasTarget) rED.w.hasTarget
    have hPoly := fvPoly3_le (n := n) (a := 12) (b := 3) (d := 14) (T := 100)
      (two_le_ltwVerts F) (by decide) (by decide) (by decide)
    exact ((rLD.bind (rED.bind rTail)).widen
      (by simpa [Nat.mul_assoc] using fvSum3_mul_le (K := cLtwStep) hPoly)
      (by simpa [Nat.mul_assoc] using fvSum3_mul_le (K := cLtwSymM 41) hPoly)).toBridge.cast
      (by rw [hExitEq, hwGEq]; simp [z2Wire, vOff])
  · have hk1 : k = 1 := by
      fin_cases k
      · exact absurd rfl hk0
      · rfl
    subst hk1
    have hEpsOne := eabp_const_epsOne hOff hE vOff vExit rfl rfl
    have hEpsOther := eabp_const_epsOther hOff hE vOff vExit rfl rfl
    let rSt := (efStepZeroAndSingleEps ctx gw0 gw1 st hExt vExit vOff hDP hLinZ hEpsOne hEpsOther).toBridge
    let rA1 := efFormAndConst1Right_ltw rSt.w.out gw1 (st.z vOff)
    let rA1S := (eqvFormSymm rA1.w.out rA1.w.hasTarget fvFs_and41 fvFs_var41).toBridge1
    let rFin := (eqvFormTrans rA1S.w.out (rA1S.w.preserve (rA1.w.preserve rSt.w.hasTarget))
      rA1S.w.hasTarget fvFs_var41 fvFs_var41 fvFs_and41).toBridge1
    have hPoly := fvPoly0_le (n := n) (a := 20) (d := 3) (T := 100)
      (two_le_ltwVerts F) (by decide) (by decide)
    have hTail := (rA1.bind (rA1S.bind rFin)).widen fvSum3_unit_le fvSum3_unit_le
    exact ((rSt.bind hTail).widen
      (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwBridgeStep) hPoly)
      (by simpa [Nat.mul_assoc] using fvSum2_mul_le (K := cLtwBridgeSym) hPoly)).cast
      (by rw [hExitEq, hwGEq]; simp [z2Wire, vOff])

private lemma eabp_var_epsZ {n : Nat} {F : NCFormula (ZMod 2) n} (i : Fin n) {off : Nat}
    (hOff : off + ltwVerts (.var i) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.var i) off hOff)
    (vExit : Fin (ltwVerts F)) (hve : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), (ltwEABP F).eps u vExit = 0 := fun u =>
  fvEabp_epsZero hE ⟨1, by simp [ltwVerts]⟩ Nat.zero_lt_one vExit (by rw [hve]) u fun _ _ => rfl

private lemma eabp_var_linOne {n : Nat} {F : NCFormula (ZMod 2) n} (i : Fin n) {off : Nat}
    (hOff : off + ltwVerts (.var i) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.var i) off hOff)
    (vOff vExit : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hve : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).lin i vOff vExit = 1 := by
  let v0v : Fin (ltwVerts (.var i)) := ⟨0, by simp [ltwVerts]⟩
  let v1v : Fin (ltwVerts (.var i)) := ⟨1, by simp [ltwVerts]⟩
  rw [show vOff = ⟨off + v0v.val, by simp only [ltwVerts] at hOff ⊢; omega⟩ from Fin.ext (by rw [hvo]; simp [v0v])]
  rw [show vExit = ⟨off + v1v.val, by simp only [ltwVerts] at hOff ⊢; omega⟩ from Fin.ext (by rw [hve])]
  rw [hE.linInside i v0v v1v]; dsimp only [ltwEABP, ltwEabpVar]
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ h

private lemma eabp_var_linOther {n : Nat} {F : NCFormula (ZMod 2) n} (i : Fin n) {off : Nat}
    (hOff : off + ltwVerts (.var i) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.var i) off hOff)
    (vOff vExit : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hve : vExit = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (j : Fin n) (u : Fin (ltwVerts F)), (j ≠ i ∨ u ≠ vOff) → (ltwEABP F).lin j u vExit = 0 :=
  fun j u hju => fvEabp_linZero hE ⟨1, by simp [ltwVerts]⟩ Nat.zero_lt_one vExit
    (by rw [hve]) j u fun u' hu => by
      rcases hju with hj | huNe
      · dsimp only [ltwEABP, ltwEabpVar]; simp [hj]
      · have hu1 : u'.val ≠ 0 := fun h => huNe (Fin.ext (by rw [hu, hvo, h]; simp))
        dsimp only [ltwEABP, ltwEabpVar]; simp [hu1]

private noncomputable def efEmbedVarGMLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (i : Fin n) (vOff vExit : Fin (ltwVerts F))
    (hLinOne : (ltwEABP F).lin i vOff vExit = 1)
    (hLinOther : ∀ (j : Fin n) (u : Fin (ltwVerts F)), (j ≠ i ∨ u ≠ vOff) → (ltwEABP F).lin j u vExit = 0) :
    EqvRes ctx (efIff (varAt (st.gmLinC0 i vExit).gm.finalDot.sum.out) (varAt (st.z vOff)))
      ((ltwVerts F + (ltwVerts F + 1)) * cLtwStep) ((ltwVerts F + (ltwVerts F + 1)) * cLtwSymM 41) :=
  let V := ltwVerts F
  let gmI := (st.gmLinC0 i vExit).gm
  have hExtGI : CircExtends gmI.cOut c := (st.gmLinC0 i vExit).ext.trans hExt
  have hGMIv : gmI.finalDot.sum.Valid c w0 := WireSum.mono hExtGI gmI.finalDot.sumValid
  have hGMILen : gmI.finalDot.sum.elems.length = V := by
    rw [gmI.finalDot.sumElems, gmI.finalDot.lenEq, finList_length]
  let gmTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun r =>
    if hr : r < gmI.finalDot.sum.elems.length then
      efIff (varAt (gmI.finalDot.sum.elems[r]'hr)) (varAt (if r = vOff.val then st.z vOff else w0))
    else .falsum
  let rGMEls := wireIdxLoopSY ctx gmTgt V cLtwStep (cLtwSymM 41)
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
        rw [hzw] at hg1; exact efWireAndOneRight_ltw ctx' gw1 hg1
      · simp only [hrv, ↓reduceIte] at hg1 ⊢
        have hrf : rf ≠ vOff := fun h => hrv (congrArg Fin.val h)
        rw [hLinOther i rf (Or.inr hrf)] at hg1
        have hzw : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
        rw [hzw] at hg1; exact efWireAndZeroRight_ltw ctx' gw0 hg1)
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
  have hStep : gmI.finalDot.sum.elems.length + 1 ≤ V + 1 := by rw [hGMILen]
  EqvRes.ofWP
    { out := rGMSing.w.out
      idx := rGMSing.w.idx
      hasTarget := rGMSing.w.hasTarget
      preserve := fun h => rGMSing.w.preserve (rGMEls.preserve h)
      stepDelta := (V + (V + 1)) * cLtwStep
      symDelta := (V + (V + 1)) * cLtwSymM 41
      stepsBound := fvBound2_le rGMSing.w.stepsBound rGMEls.stepsBound le_rfl rGMSing.hs
        (fvSum2_mul_le (Nat.add_le_add_left hStep _))
      symBound := fvBound2_le rGMSing.w.symBound rGMEls.symBound le_rfl rGMSing.hy
        (fvSum2_mul_le (Nat.add_le_add_left hStep _)) } le_rfl le_rfl

private noncomputable def efEmbedVarLDLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (i : Fin n) (vOff vExit : Fin (ltwVerts F))
    (hLinOther : ∀ (j : Fin n) (u : Fin (ltwVerts F)), (j ≠ i ∨ u ≠ vOff) → (ltwEABP F).lin j u vExit = 0)
    (hLDLen : (st.linDot vExit).sum.elems.length = n) :
    EqvRes ctx
      (efIff (varAt (st.linDot vExit).sum.out)
        (varAt ((st.linDot vExit).sum.elems[i.val]'(by rw [hLDLen]; exact i.isLt))))
      ((n * (11 * (ltwVerts F + 1) ^ 2) + (n + 1)) * cLtwStep)
      ((n * (11 * (ltwVerts F + 1) ^ 2) + (n + 1)) * cLtwSymM 41) :=
  let V := ltwVerts F
  let ld := st.linDot vExit
  have hLDV : ld.sum.Valid c w0 := WireSum.mono hExt ld.sumValid
  let ldTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < ld.sum.elems.length then
      efIff (varAt (ld.sum.elems[j]'hj)) (varAt (if j = i.val then ld.sum.elems[j]'hj else w0))
    else .falsum
  let rLDEls := wireIdxLoopSY ctx ldTgt n (11 * (V + 1) ^ 2 * cLtwStep) (11 * (V + 1) ^ 2 * cLtwSymM 41)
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
        exact efLinDotZeroStep ctx' gw0 gw1 st hExt vExit fj hjL
          fun u => hLinOther fj u (Or.inl fun h => hji (congrArg Fin.val h)))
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
  have hLenLe : ld.sum.elems.length + 1 ≤ n + 1 := by rw [hLDLen]
  EqvRes.ofWP
    { out := rLDSing.w.out
      idx := rLDSing.w.idx
      hasTarget := rLDSing.w.hasTarget
      preserve := fun h => rLDSing.w.preserve (rLDEls.preserve h)
      stepDelta := (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwStep
      symDelta := (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwSymM 41
      stepsBound := fvBound2_le rLDSing.w.stepsBound rLDEls.stepsBound le_rfl rLDSing.hs
        (calc _ = (n * (11 * (V + 1) ^ 2) + (ld.sum.elems.length + 1)) * cLtwStep := by ring
          _ ≤ (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwStep :=
              Nat.mul_le_mul_right cLtwStep (Nat.add_le_add_left hLenLe _))
      symBound := fvBound2_le rLDSing.w.symBound rLDEls.symBound le_rfl rLDSing.hy
        (calc _ = (n * (11 * (V + 1) ^ 2) + (ld.sum.elems.length + 1)) * cLtwSymM 41 := by ring
          _ ≤ (n * (11 * (V + 1) ^ 2) + (n + 1)) * cLtwSymM 41 :=
              Nat.mul_le_mul_right (cLtwSymM 41) (Nat.add_le_add_left hLenLe _)) }
    le_rfl le_rfl

private noncomputable def efEmbedVarTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (i : Fin n) (vOff vExit : Fin (ltwVerts F))
    (hLDLen : (st.linDot vExit).sum.elems.length = n)
    {iED iGM iLD iDP : Nat}
    (hED : ctx.b.HasLine iED (efIff (varAt (st.gmEpsDiff vExit).sum.out) (varAt w0)))
    (hGM : ctx.b.HasLine iGM (efIff (varAt (st.gmLinC0 i vExit).gm.finalDot.sum.out) (varAt (st.z vOff))))
    (hLD : ctx.b.HasLine iLD
      (efIff (varAt (st.linDot vExit).sum.out)
        (varAt ((st.linDot vExit).sum.elems[i.val]'(by rw [hLDLen]; exact i.isLt)))))
    (hDP : ctx.b.HasLine iDP
      (efIff (varAt (st.z vExit))
        (efXor (varAt (st.linDot vExit).sum.out) (varAt (st.gmEpsDiff vExit).sum.out)))) :
    EqvRes ctx (efIff (varAt (st.z vExit)) (efAnd (varAt (st.z vOff)) (varAt (xWires i))))
      (12 * cLtwStep) (12 * cLtwSymM 41) :=
  let ld := st.linDot vExit
  let gmI := (st.gmLinC0 i vExit).gm
  let hiL : i.val < ld.sum.elems.length := by rw [hLDLen]; exact i.isLt
  have hgI : IsGateAt c (ld.sum.elems[i.val]'hiL) (.and gmI.finalDot.sum.out (xWires i)) := by
    have hiLP : i.val < ld.prods.length := by rw [← ld.sumElems]; exact hiL
    have hgI0 := (ld.gatesOk i.val hiLP).mono hExt
    have hI1 : (finList fun q => (st.gmLinC0 q vExit).gm.finalDot.sum.out).getD i.val 0 =
        gmI.finalDot.sum.out := by simp [finList, List.getD_eq_getElem?_getD, i.isLt, gmI]
    have hI2 : (finList xWires).getD i.val 0 = xWires i := by
      simp [finList, List.getD_eq_getElem?_getD, i.isLt]
    rw [hI1, hI2] at hgI0; simp only [List.getElem_of_eq ld.sumElems _]; exact hgI0
  let rUI := eqvUnfold ctx hgI
  let rCgAnd := fvSubstLeftAnd rUI.w.out (xWires i) rUI.w.hasTarget (rUI.w.preserve hGM)
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_and41 fvFs_and41
  let rTrLD := eqvFormTrans rCgAnd.w.out (rCgAnd.w.preserve (rUI.w.preserve hLD))
    rCgAnd.w.hasTarget fvFs_var41 fvFs_var41 fvFs_and41
  let rXor := eqvFormXorCongr rTrLD.w.out rTrLD.w.hasTarget
    (rTrLD.w.preserve (rCgAnd.w.preserve (rUI.w.preserve hED)))
    fvFs_var41 fvFs_var41 fvFs_and41 fvFs_var41
  let rPre := eqvFormTrans rXor.w.out
    (rXor.w.preserve (rTrLD.w.preserve (rCgAnd.w.preserve (rUI.w.preserve hDP))))
    rXor.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_xorAndVar41
  let rCan := eqvCancelXorRightZeroForm rPre.w.out gw0 (efAnd (varAt (st.z vOff)) (varAt (xWires i)))
    fvFs_and17 rPre.w.hasTarget
  (rUI.bind (rCgAnd.bind (rTrLD.bind (rXor.bind (rPre.bind rCan))))).widen
    (calc _ = 11 * cLtwStep := by ring
      _ ≤ 12 * cLtwStep := fvMul_11_le_12)
    (calc _ = 11 * cLtwSymM 41 := by ring
      _ ≤ 12 * cLtwSymM 41 := fvMul_11_le_12)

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
  have hEpsZ := eabp_var_epsZ i hOff hE vExit rfl
  have hLinOne := eabp_var_linOne i hOff hE vOff vExit rfl rfl
  have hLinOther := eabp_var_linOther i hOff hE vOff vExit rfl rfl
  let rED := efEpsZeroAtVertex ctx gw0 st hExt vExit hEpsZ
  let rGM := efEmbedVarGMLoop rED.w.out gw0 gw1 st hExt i vOff vExit hLinOne hLinOther
  have hLDLen : (st.linDot vExit).sum.elems.length = n := by
    rw [(st.linDot vExit).sumElems, (st.linDot vExit).lenEq, finList_length]
  let rLD := efEmbedVarLDLoop rGM.w.out gw0 gw1 st hExt i vOff vExit hLinOther hLDLen
  let rTail := efEmbedVarTail rLD.w.out gw0 st hExt i vOff vExit hLDLen
    (rLD.w.preserve (rGM.w.preserve rED.w.hasTarget)) (rLD.w.preserve rGM.w.hasTarget)
    rLD.w.hasTarget (rLD.w.preserve (rGM.w.preserve (rED.w.preserve hDP)))
  have hPoly := fvVarPoly_le n V (two_le_ltwVerts F)
  exact ((rED.bind (rGM.bind (rLD.bind rTail))).widen
    (by simpa [Nat.mul_assoc] using fvSum4_mul_le (K := cLtwStep) hPoly)
    (by simpa [Nat.mul_assoc] using fvSum4_mul_le (K := cLtwSymM 41) hPoly)).toBridge.cast
    (by rw [hExitEq, hwGEq])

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
  let r1 := fvSubstLeftAnd rG.w.out wg rG.w.hasTarget (rG.w.preserve rStep.w.hasTarget)
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_and41 fvFs_and41
  let r2 := fvSubstLeftAnd r1.w.out wg r1.w.hasTarget (r1.w.preserve (rG.w.preserve (rStep.w.preserve rF.w.hasTarget)))
    fvFs_var41 fvFs_var41 fvFs_and41 fvFs_and41 fvFs_andAndVar41
  let rMid : EqvRes rG.w.out
      (efIff (varAt (st.z ⟨vExitNat, hvExit⟩))
        (efAnd (efAnd (varAt (st.z vOff)) (varAt wf)) (varAt wg)))
      (6 * cLtwStep) (6 * cLtwSymM 41) :=
    (r1.bind r2).widen (le_of_eq (by ring)) (le_of_eq (by ring))
  let rAsc := eqvFormAndAssoc rMid.w.out (varAt (st.z vOff)) (varAt wf) (varAt wg)
    fvFs_var41 fvFs_var41 fvFs_var41
  let rT3 := eqvFormTrans rAsc.w.out (rAsc.w.preserve rMid.w.hasTarget) rAsc.w.hasTarget
    fvFs_var41 fvFs_andAndVar41 fvFs_andVarAnd41
  let rUg := eqvUnfold rT3.w.out hGate
  let rUgS := eqvFormSymm rUg.w.out rUg.w.hasTarget fvFs_var41 fvFs_and41
  let rC3Fin := fvSubstRightAnd rUgS.w.out (st.z vOff) (rUgS.w.preserve (rUg.w.preserve rT3.w.hasTarget))
    rUgS.w.hasTarget fvFs_var41 fvFs_and41 fvFs_var41 fvFs_andVarAnd41 fvFs_and41
  let rRest : EqvRes rMid.w.out
      (efIff (varAt (st.z ⟨vExitNat, hvExit⟩)) (efAnd (varAt (st.z vOff)) (varAt wG)))
      (6 * cLtwStep) (6 * cLtwSymM 41) :=
    (rAsc.bind (rT3.bind (rUg.bind (rUgS.bind rC3Fin)))).widen
      (le_of_eq (calc cLtwStep + (cLtwStep + (0 + (cLtwStep + 3 * cLtwStep))) = 6 * cLtwStep := by ring))
      (le_of_eq (calc cLtwSymM 41 + (cLtwSymM 41 + (0 + (cLtwSymM 41 + 3 * cLtwSymM 41))) = 6 * cLtwSymM 41 := by ring))
  EqvRes.toBridge (k := 12)
    ((rMid.bind rRest).widen
      (le_of_eq (by ring)) (le_of_eq (by ring)))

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
    fvFs_var41 fvFs_var41 fvFs_var41 fvFs_xor41
  let rTrSnk := eqvFormTrans rCgSnk.w.out (rCgSnk.w.preserve (rED.w.preserve (rLD.w.preserve hDPExit)))
    rCgSnk.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_xorVarXor41
  let rCan := eqvCancelXorLeftZeroForm rTrSnk.w.out gw0
    (efXor (varAt (st.z vEndF)) (varAt (st.z vEndG))) rTrSnk.w.hasTarget fvFs_xor41
  (rLD.bind (rED.bind (rCgSnk.bind (rTrSnk.bind rCan)))).widen
    (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efEmbedAddLiftChild {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (wStart wEnd wOff wChild : Nat)
    {iStep iChild : Nat}
    (hStep : ctx.b.HasLine iStep (efIff (varAt wStart) (varAt wOff)))
    (hChild : ctx.b.HasLine iChild (efIff (varAt wEnd) (efAnd (varAt wStart) (varAt wChild)))) :
    EqvRes ctx (efIff (varAt wEnd) (efAnd (varAt wOff) (varAt wChild)))
      (3 * cLtwStep) (3 * cLtwSymM 41) :=
  fvSubstLeftAnd ctx wChild hChild hStep fvFs_var41 fvFs_var41 fvFs_var41 fvFs_and41 fvFs_and41

private noncomputable def efEmbedAddXorTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (wOff wEndF wEndG wExit wf wg : Nat)
    {iCan iF iG : Nat}
    (hCan : ctx.b.HasLine iCan (efIff (varAt wExit) (efXor (varAt wEndF) (varAt wEndG))))
    (hF : ctx.b.HasLine iF (efIff (varAt wEndF) (efAnd (varAt wOff) (varAt wf))))
    (hG : ctx.b.HasLine iG (efIff (varAt wEndG) (efAnd (varAt wOff) (varAt wg)))) :
    EqvRes ctx (efIff (varAt wExit) (efAnd (varAt wOff) (efXor (varAt wf) (varAt wg))))
      (5 * cLtwStep) (5 * cLtwSymM 41) :=
  let rX := eqvFormXorCongr ctx hF hG fvFs_var41 fvFs_var41 fvFs_and41 fvFs_and41
  let rTrX := eqvFormTrans rX.w.out (rX.w.preserve hCan) rX.w.hasTarget
    fvFs_var41 fvFs_xor41 fvFs_xorAndAnd41
  let rDist := eqvFormAndDistribXorLeft rTrX.w.out (varAt wOff) (varAt wf) (varAt wg)
    fvFs_var41 fvFs_var41 fvFs_var41
  let rDistS := eqvFormSymm rDist.w.out rDist.w.hasTarget fvFs_andVarXor41 fvFs_xorAndAnd41
  let rTrD := eqvFormTrans rDistS.w.out (rDistS.w.preserve (rDist.w.preserve rTrX.w.hasTarget))
    rDistS.w.hasTarget fvFs_var41 fvFs_xorAndAnd41 fvFs_andVarXor41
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
  let rUgS := eqvFormSymm rUg.w.out rUg.w.hasTarget fvFs_var41 fvFs_xor41
  let rC3Fin := fvSubstRightAnd rUgS.w.out wOff (rUgS.w.preserve (rUg.w.preserve hTrD))
    rUgS.w.hasTarget fvFs_var41 fvFs_xor41 fvFs_var41 fvFs_andVarXor41 fvFs_and41
  (rUg.bind (rUgS.bind rC3Fin)).widen (le_of_eq (by ring)) (le_of_eq (by ring))

private noncomputable def efEmbedAddTail {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    {st : CircLayerState F cInit w0 w1 xWires} (hExt : CircExtends st.cOut c)
    {vOff vStartF vEndF vStartG vEndG vExit : Fin (ltwVerts F)} (hvEndF_lt_G : vEndF.val < vEndG.val)
    {wf wg wG : Nat} (hGate : IsGateAt c wG (.xor wf wg))
    {sSF kSF sF kF sSG kSG sG kG : Nat}
    (rStepF : EqvRes ctx0 (efIff (varAt (st.z vStartF)) (varAt (st.z vOff))) sSF kSF)
    (rF : EqvRes rStepF.w.out (efIff (varAt (st.z vEndF)) (efAnd (varAt (st.z vStartF)) (varAt wf))) sF kF)
    (rStepG : EqvRes rF.w.out (efIff (varAt (st.z vStartG)) (varAt (st.z vOff))) sSG kSG)
    (rG : EqvRes rStepG.w.out (efIff (varAt (st.z vEndG)) (efAnd (varAt (st.z vStartG)) (varAt wg))) sG kG)
    {iDP : Nat}
    (hDPExit : rG.w.out.b.HasLine iDP
      (efIff (varAt (st.z vExit)) (efXor (varAt (st.linDot vExit).sum.out) (varAt (st.gmEpsDiff vExit).sum.out))))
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
  EqvRes.toBridge (k := 12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18)
    ((rSnkCan.bind (rF'.bind (rG'.bind (rMid.bind rEnd)))).widen
      (le_of_eq (by ring)) (le_of_eq (by ring)))

private lemma fvMulBlock_inr0 {Vf Vg : Nat} (h0 : 0 < Vg) (h : Vf < Vf + Vg) :
    ltwMulBlock (⟨Vf, h⟩ : Fin (Vf + Vg)) = .inr ⟨0, h0⟩ := by
  convert ltwMulBlock_inr (Vf := Vf) (Vg := Vg) ⟨0, h0⟩

private lemma fvMulBlock_inlLast {Vf Vg : Nat} (hVf : 0 < Vf) (h : Vf - 1 < Vf + Vg) :
    ltwMulBlock (⟨Vf - 1, h⟩ : Fin (Vf + Vg)) = .inl ⟨Vf - 1, Nat.sub_lt hVf Nat.zero_lt_one⟩ := by
  convert ltwMulBlock_inl (Vg := Vg) ⟨Vf - 1, Nat.sub_lt hVf Nat.zero_lt_one⟩

private lemma fvAddBlock_inA0 {Vf Vg : Nat} (h0 : 0 < Vf) (h : 1 < 1 + Vf + Vg + 1) :
    ltwAddBlock (⟨1, h⟩ : Fin (1 + Vf + Vg + 1)) = .inA ⟨0, h0⟩ := by
  convert ltwAddBlock_inA (Vf := Vf) (Vg := Vg) ⟨0, h0⟩

private lemma fvAddBlock_inB0 {Vf Vg : Nat} (h0 : 0 < Vg) (h : 1 + Vf < 1 + Vf + Vg + 1) :
    ltwAddBlock (⟨1 + Vf, h⟩ : Fin (1 + Vf + Vg + 1)) = .inB ⟨0, h0⟩ := by
  convert ltwAddBlock_inB (Vf := Vf) (Vg := Vg) ⟨0, h0⟩

private lemma fvAddBlock_inALast {Vf Vg : Nat} (hVf : 0 < Vf) (h : 1 + (Vf - 1) < 1 + Vf + Vg + 1) :
    ltwAddBlock (⟨1 + (Vf - 1), h⟩ : Fin (1 + Vf + Vg + 1)) =
      .inA ⟨Vf - 1, Nat.sub_lt hVf Nat.zero_lt_one⟩ := by
  convert ltwAddBlock_inA (Vf := Vf) (Vg := Vg) ⟨Vf - 1, Nat.sub_lt hVf Nat.zero_lt_one⟩

private lemma fvAddBlock_inBLast {Vf Vg : Nat} (hVg : 0 < Vg) (h : 1 + Vf + (Vg - 1) < 1 + Vf + Vg + 1) :
    ltwAddBlock (⟨1 + Vf + (Vg - 1), h⟩ : Fin (1 + Vf + Vg + 1)) =
      .inB ⟨Vg - 1, Nat.sub_lt hVg Nat.zero_lt_one⟩ := by
  convert ltwAddBlock_inB (Vf := Vf) (Vg := Vg) ⟨Vg - 1, Nat.sub_lt hVg Nat.zero_lt_one⟩

private lemma eabp_mul_linZ {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.mul f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.mul f g) off hOff)
    (vStartG : Fin (ltwVerts F))
    (hv : vStartG = ⟨off + ltwVerts f, by have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vStartG = 0 := fun i u => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffM : ltwVerts (.mul f g) = ltwVerts f + ltwVerts g := rfl
  let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by rw [hOffM]; omega⟩
  exact fvEabp_linZero hE vg' (Nat.lt_of_lt_of_le (by decide) h2Vf) vStartG
    (by rw [hv]) i u fun u' _ => by
      let uM : Fin (ltwVerts f + ltwVerts g) := ⟨u'.val, by rw [← hOffM]; exact u'.isLt⟩
      change ltwEabpMulLin (ltwEABP f) (ltwEABP g) i uM ⟨ltwVerts f, by omega⟩ = 0
      dsimp only [ltwEabpMulLin]
      rw [fvMulBlock_inr0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]
      rcases fvMulBlock_cases uM with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha, ltwMulBlock_inl]
      · rw [hb, ltwMulBlock_inr]; exact (ltwEABP g).lin_upper i b ⟨0, by omega⟩ (by simp)

private lemma eabp_mul_epsOne {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.mul f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.mul f g) off hOff)
    (vMid vStartG : Fin (ltwVerts F))
    (hm : vMid = ⟨off + ltwVerts f - 1,
      by have := two_le_ltwVerts f; have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartG = ⟨off + ltwVerts f,
      by have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vMid vStartG = 1 := by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffM : ltwVerts (.mul f g) = ltwVerts f + ltwVerts g := rfl
  let vm' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f - 1, by rw [hOffM]; omega⟩
  let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by rw [hOffM]; omega⟩
  refine fvEabp_epsOne hE vm' vg' vMid vStartG (by rw [hm]; simp [vm']; omega) (by rw [hv]) ?_
  change ltwEabpMulEps (ltwEABP f) (ltwEABP g) ⟨ltwVerts f - 1, by omega⟩ ⟨ltwVerts f, by omega⟩ = 1
  dsimp only [ltwEabpMulEps]
  rw [fvMulBlock_inlLast (Nat.lt_of_lt_of_le (by decide) h2Vf),
    fvMulBlock_inr0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]
  simp

private lemma eabp_mul_epsOther {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.mul f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.mul f g) off hOff)
    (vMid vStartG : Fin (ltwVerts F))
    (hm : vMid = ⟨off + ltwVerts f - 1,
      by have := two_le_ltwVerts f; have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartG = ⟨off + ltwVerts f,
      by have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), u ≠ vMid → (ltwEABP F).eps u vStartG = 0 := fun u huNe => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffM : ltwVerts (.mul f g) = ltwVerts f + ltwVerts g := rfl
  let vg' : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f, by rw [hOffM]; omega⟩
  exact fvEabp_epsZero hE vg' (Nat.lt_of_lt_of_le (by decide) h2Vf) vStartG
    (by rw [hv]) u fun u' _ => by
      let uM : Fin (ltwVerts f + ltwVerts g) := ⟨u'.val, by rw [← hOffM]; exact u'.isLt⟩
      change ltwEabpMulEps (ltwEABP f) (ltwEABP g) uM ⟨ltwVerts f, by omega⟩ = 0
      dsimp only [ltwEabpMulEps]
      rw [fvMulBlock_inr0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]
      rcases fvMulBlock_cases uM with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha, ltwMulBlock_inl]
        have haNe : a.val ≠ ltwVerts f - 1 := fun h => huNe (Fin.ext (by
          have hav := congrArg Fin.val ha; rw [hm]; simp [uM] at hav ⊢; omega))
        simp [haNe]
      · rw [hb, ltwMulBlock_inr]; exact (ltwEABP g).eps_upper b ⟨0, by omega⟩ (by simp)

private lemma eabp_add_linF {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vStartF : Fin (ltwVerts F)) (hv : vStartF = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vStartF = 0 := fun i u => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let v1' : Fin (ltwVerts (.add f g)) := ⟨1, by rw [hOffL]; omega⟩
  exact fvEabp_linZero hE v1' Nat.zero_lt_one vStartF (by rw [hv]) i u fun u' _ => by
    let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
    change ltwEabpAddLin (ltwEABP f) (ltwEABP g) i uB ⟨1, by omega⟩ = 0
    dsimp only [ltwEabpAddLin]
    rw [fvAddBlock_inA0 (Nat.lt_of_lt_of_le (by decide) h2Vf)]
    rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
    · rw [hu0, ltwAddBlock_src]
    · rw [ha, ltwAddBlock_inA]; exact (ltwEABP f).lin_upper i a ⟨0, by omega⟩ (by simp)
    · rw [hb, ltwAddBlock_inB]
    · rw [husnk, ltwAddBlock_snk]

private lemma eabp_add_epsF1 {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vOff vStartF : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartF = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vOff vStartF = 1 := by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let v0' : Fin (ltwVerts (.add f g)) := ⟨0, by rw [hOffL]; omega⟩
  let v1' : Fin (ltwVerts (.add f g)) := ⟨1, by rw [hOffL]; omega⟩
  refine fvEabp_epsOne hE v0' v1' vOff vStartF (by rw [hvo]; simp [v0']) (by rw [hv]) ?_
  change ltwEabpAddEps (ltwEABP f) (ltwEABP g) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1
  dsimp only [ltwEabpAddEps]
  rw [ltwAddBlock_src, fvAddBlock_inA0 (Nat.lt_of_lt_of_le (by decide) h2Vf)]; simp

private lemma eabp_add_epsFO {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vOff vStartF : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartF = ⟨off + 1, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), u ≠ vOff → (ltwEABP F).eps u vStartF = 0 := fun u huNe => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let v1' : Fin (ltwVerts (.add f g)) := ⟨1, by rw [hOffL]; omega⟩
  exact fvEabp_epsZero hE v1' Nat.zero_lt_one vStartF (by rw [hv]) u fun u' hu => by
    let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
    change ltwEabpAddEps (ltwEABP f) (ltwEABP g) uB ⟨1, by omega⟩ = 0
    dsimp only [ltwEabpAddEps]
    rw [fvAddBlock_inA0 (Nat.lt_of_lt_of_le (by decide) h2Vf)]
    rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
    · exact absurd (Fin.ext (by have h0 := congrArg Fin.val hu0; rw [hvo]; simp [uB] at h0 ⊢; omega)) huNe
    · rw [ha, ltwAddBlock_inA]; exact (ltwEABP f).eps_upper a ⟨0, by omega⟩ (by simp)
    · rw [hb, ltwAddBlock_inB]
    · rw [husnk, ltwAddBlock_snk]

private lemma eabp_add_linG {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vStartG : Fin (ltwVerts F))
    (hv : vStartG = ⟨off + 1 + ltwVerts f, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vStartG = 0 := fun i u => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vg' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f, by rw [hOffL]; omega⟩
  exact fvEabp_linZero hE vg' (by dsimp [vg']; omega) vStartG
    (by rw [hv]; simp [vg', Nat.add_assoc]) i u fun u' _ => by
      let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
      change ltwEabpAddLin (ltwEABP f) (ltwEABP g) i uB ⟨1 + ltwVerts f, by omega⟩ = 0
      dsimp only [ltwEabpAddLin]
      rw [fvAddBlock_inB0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]
      rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
      · rw [hu0, ltwAddBlock_src]
      · rw [ha, ltwAddBlock_inA]
      · rw [hb, ltwAddBlock_inB]; exact (ltwEABP g).lin_upper i b ⟨0, by omega⟩ (by simp)
      · rw [husnk, ltwAddBlock_snk]

private lemma eabp_add_epsG1 {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vOff vStartG : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartG = ⟨off + 1 + ltwVerts f, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vOff vStartG = 1 := by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let v0' : Fin (ltwVerts (.add f g)) := ⟨0, by rw [hOffL]; omega⟩
  let vg' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f, by rw [hOffL]; omega⟩
  refine fvEabp_epsOne hE v0' vg' vOff vStartG
    (by rw [hvo]; simp [v0']) (by rw [hv]; simp [vg', Nat.add_assoc]) ?_
  change ltwEabpAddEps (ltwEABP f) (ltwEABP g) ⟨0, by omega⟩ ⟨1 + ltwVerts f, by omega⟩ = 1
  dsimp only [ltwEabpAddEps]
  rw [ltwAddBlock_src, fvAddBlock_inB0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]; simp

private lemma eabp_add_epsGO {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vOff vStartG : Fin (ltwVerts F))
    (hvo : vOff = ⟨off, by simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vStartG = ⟨off + 1 + ltwVerts f, by simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), u ≠ vOff → (ltwEABP F).eps u vStartG = 0 := fun u huNe => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vg' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f, by rw [hOffL]; omega⟩
  exact fvEabp_epsZero hE vg' (by dsimp [vg']; omega) vStartG
    (by rw [hv]; simp [vg', Nat.add_assoc]) u fun u' hu => by
      let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
      change ltwEabpAddEps (ltwEABP f) (ltwEABP g) uB ⟨1 + ltwVerts f, by omega⟩ = 0
      dsimp only [ltwEabpAddEps]
      rw [fvAddBlock_inB0 (Nat.lt_of_lt_of_le (by decide) h2Vg)]
      rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
      · exact absurd (Fin.ext (by have h0 := congrArg Fin.val hu0; rw [hvo]; simp [uB] at h0 ⊢; omega)) huNe
      · rw [ha, ltwAddBlock_inA]
      · rw [hb, ltwAddBlock_inB]; exact (ltwEABP g).eps_upper b ⟨0, by omega⟩ (by simp)
      · rw [husnk, ltwAddBlock_snk]

private lemma eabp_add_linSnk {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vExit : Fin (ltwVerts F))
    (hv : vExit = ⟨off + ltwVerts (.add f g) - 1,
      by have := two_le_ltwVerts (.add f g); simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ (i : Fin n) (u : Fin (ltwVerts F)), (ltwEABP F).lin i u vExit = 0 := fun i u => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vs' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + ltwVerts g, by rw [hOffL]; omega⟩
  exact fvEabp_linZero hE vs' (by dsimp [vs']; omega) vExit (by rw [hv]; simp [vs', hOffL]) i u fun u' _ => by
    let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
    change ltwEabpAddLin (ltwEABP f) (ltwEABP g) i uB ⟨1 + ltwVerts f + ltwVerts g, by omega⟩ = 0
    dsimp only [ltwEabpAddLin]
    rw [ltwAddBlock_snk]
    rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
    · rw [hu0, ltwAddBlock_src]
    · rw [ha, ltwAddBlock_inA]
    · rw [hb, ltwAddBlock_inB]
    · rw [husnk, ltwAddBlock_snk]

private lemma eabp_add_epsSnk1 {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vEndF vExit : Fin (ltwVerts F))
    (hf : vEndF = ⟨off + 1 + ltwVerts f - 1,
      by have := two_le_ltwVerts f; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vExit = ⟨off + ltwVerts (.add f g) - 1,
      by have := two_le_ltwVerts (.add f g); simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vEndF vExit = 1 := by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vf' : Fin (ltwVerts (.add f g)) := ⟨1 + (ltwVerts f - 1), by rw [hOffL]; omega⟩
  let vs' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + ltwVerts g, by rw [hOffL]; omega⟩
  refine fvEabp_epsOne hE vf' vs' vEndF vExit
    (by rw [hf]; simp [vf']; omega) (by rw [hv]; simp [vs', hOffL]) ?_
  change ltwEabpAddEps (ltwEABP f) (ltwEABP g) ⟨1 + (ltwVerts f - 1), by omega⟩
    ⟨1 + ltwVerts f + ltwVerts g, by omega⟩ = 1
  dsimp only [ltwEabpAddEps]
  rw [fvAddBlock_inALast (Nat.lt_of_lt_of_le (by decide) h2Vf), ltwAddBlock_snk]; simp

private lemma eabp_add_epsSnk2 {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vEndG vExit : Fin (ltwVerts F))
    (hg : vEndG = ⟨off + 1 + ltwVerts f + ltwVerts g - 1,
      by have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vExit = ⟨off + ltwVerts (.add f g) - 1,
      by have := two_le_ltwVerts (.add f g); simp only [ltwVerts] at hOff ⊢; omega⟩) :
    (ltwEABP F).eps vEndG vExit = 1 := by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vg' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + (ltwVerts g - 1), by rw [hOffL]; omega⟩
  let vs' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + ltwVerts g, by rw [hOffL]; omega⟩
  refine fvEabp_epsOne hE vg' vs' vEndG vExit
    (by rw [hg]; simp [vg']; omega) (by rw [hv]; simp [vs', hOffL]) ?_
  change ltwEabpAddEps (ltwEABP f) (ltwEABP g) ⟨1 + ltwVerts f + (ltwVerts g - 1), by omega⟩
    ⟨1 + ltwVerts f + ltwVerts g, by omega⟩ = 1
  dsimp only [ltwEabpAddEps]
  rw [fvAddBlock_inBLast (Nat.lt_of_lt_of_le (by decide) h2Vg), ltwAddBlock_snk]; simp

private lemma eabp_add_epsSnkO {n : Nat} {F f g : NCFormula (ZMod 2) n} {off : Nat}
    (hOff : off + ltwVerts (.add f g) ≤ ltwVerts F) (hE : EABPEmbed (ltwEABP F) (.add f g) off hOff)
    (vEndF vEndG vExit : Fin (ltwVerts F))
    (hf : vEndF = ⟨off + 1 + ltwVerts f - 1,
      by have := two_le_ltwVerts f; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hg : vEndG = ⟨off + 1 + ltwVerts f + ltwVerts g - 1,
      by have := two_le_ltwVerts g; simp only [ltwVerts] at hOff ⊢; omega⟩)
    (hv : vExit = ⟨off + ltwVerts (.add f g) - 1,
      by have := two_le_ltwVerts (.add f g); simp only [ltwVerts] at hOff ⊢; omega⟩) :
    ∀ u : Fin (ltwVerts F), u ≠ vEndF → u ≠ vEndG → (ltwEABP F).eps u vExit = 0 := fun u hnF hnG => by
  have h2Vf := two_le_ltwVerts f; have h2Vg := two_le_ltwVerts g
  have hOffL : ltwVerts (.add f g) = 1 + ltwVerts f + ltwVerts g + 1 := rfl
  let vs' : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + ltwVerts g, by rw [hOffL]; omega⟩
  exact fvEabp_epsZero hE vs' (by dsimp [vs']; omega) vExit (by rw [hv]; simp [vs', hOffL]) u
    fun u' hu => by
      let uB : Fin (1 + ltwVerts f + ltwVerts g + 1) := ⟨u'.val, by rw [← hOffL]; exact u'.isLt⟩
      change ltwEabpAddEps (ltwEABP f) (ltwEABP g) uB ⟨1 + ltwVerts f + ltwVerts g, by omega⟩ = 0
      dsimp only [ltwEabpAddEps]
      rw [ltwAddBlock_snk]
      rcases fvAddBlock_cases uB with hu0 | ⟨a, ha⟩ | ⟨b, hb⟩ | husnk
      · rw [hu0, ltwAddBlock_src]
      · rw [ha, ltwAddBlock_inA]
        have haNe : a.val ≠ ltwVerts f - 1 := fun h => hnF (Fin.ext (by
          have hav := congrArg Fin.val ha; rw [hf]; simp [uB] at hav ⊢; omega))
        simp [haNe]
      · rw [hb, ltwAddBlock_inB]
        have hbNe : b.val ≠ ltwVerts g - 1 := fun h => hnG (Fin.ext (by
          have hbv := congrArg Fin.val hb; rw [hg]; simp [uB] at hbv ⊢; omega))
        simp [hbNe]
      · rw [husnk, ltwAddBlock_snk]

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
      have hLinZ := eabp_mul_linZ hOff hE vStartG rfl
      have hEpsOne := eabp_mul_epsOne hOff hE vMid vStartG rfl rfl
      have hEpsOther := eabp_mul_epsOther hOff hE vMid vStartG rfl rfl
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
      have hTailLe : 20 * (n + 1) * (V + 1) ^ 2 + 12 ≤ unit :=
        fvPoly0_le (n := n) (a := 20) (d := 12) (T := 100)
          (two_le_ltwVerts F) (by decide) (by decide)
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
      have hLinF := eabp_add_linF hOff hE vStartF rfl
      have hEpsF1 := eabp_add_epsF1 hOff hE vOff vStartF rfl rfl
      have hEpsFO := eabp_add_epsFO hOff hE vOff vStartF rfl rfl
      let rStepF := (efStepZeroAndSingleEps ctx gw0 gw1 st hExt vStartF vOff
        (dp.hasDPPos vStartF (by simp [vStartF])) hLinF hEpsF1 hEpsFO).toBridge
      let dp1 : DPLines rStepF.w.out st := dp.mono rStepF.w.preserve
      let rF := efEmbedBridge rStepF.w.out gw0 gw1 st hExt dp1 f (off + 1) hOffF
        (eabpEmbed_add_left hE) hWf
      have hLinG := eabp_add_linG hOff hE vStartG rfl
      have hEpsG1 := eabp_add_epsG1 hOff hE vOff vStartG rfl rfl
      have hEpsGO := eabp_add_epsGO hOff hE vOff vStartG rfl rfl
      let rStepG := (efStepZeroAndSingleEps rF.w.out gw0 gw1 st hExt vStartG vOff
        (rF.w.preserve (rStepF.w.preserve (dp.hasDPPos vStartG (by simp [vStartG]))))
        hLinG hEpsG1 hEpsGO).toBridge
      let dp2 : DPLines rStepG.w.out st :=
        dp1.mono (fun h => rStepG.w.preserve (rF.w.preserve h))
      let rG := efEmbedBridge rStepG.w.out gw0 gw1 st hExt dp2 g (off + 1 + ltwVerts f) hOffG
        (eabpEmbed_add_right hE) hWg
      have hLinSnk := eabp_add_linSnk hOff hE vExit rfl
      have hEpsSnk1 := eabp_add_epsSnk1 hOff hE vEndF vExit rfl rfl
      have hEpsSnk2 := eabp_add_epsSnk2 hOff hE vEndG vExit rfl rfl
      have hEpsSnkO := eabp_add_epsSnkO hOff hE vEndF vEndG vExit rfl rfl rfl
      let rSnk := efEmbedAddTail gw0 gw1 hExt hvEndF_lt_G hGate rStepF rF rStepG rG
        (rG.w.preserve (dp2.hasDPPos vExit (by simp [vExit, ltwVerts])))
        hLinSnk hEpsSnk1 hEpsSnk2 hEpsSnkO
      let rComb := rStepF.bind (rF.bind (rStepG.bind (rG.bind rSnk)))
      let unit := 100 * (n + 1) * (V + 1) ^ 2
      have hTailLe : 20 * (n + 1) * (V + 1) ^ 2 + 20 * (n + 1) * (V + 1) ^ 2 +
          (12 * (n + 1) * (V + 1) ^ 2 + 3 * (V + 1) + 18) ≤ unit := fvAddTail_le n V (two_le_ltwVerts F)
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
  let vZero : Fin V := ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)⟩
  let vSnk : Fin V :=
    ⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_ltwVerts F)) Nat.zero_lt_one⟩
  have hEmbCast : ctx.b.HasLine iEmb
      (efIff (varAt (cv.st.z vSnk)) (efAnd (varAt (cv.st.z vZero)) (varAt cv.cf.outWire))) := by
    rw [show (⟨0 + ltwVerts F - 1, by have := two_le_ltwVerts F; omega⟩ : Fin V) = vSnk from
        Fin.ext (by dsimp [V, vSnk]; omega),
      show (⟨0, by have := two_le_ltwVerts F; omega⟩ : Fin V) = vZero from rfl] at hEmb
    exact hEmb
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
    (le_of_eq (by ring)) (le_of_eq (by ring))

private lemma fvCombineScale_le (n V S K : Nat) (hV : V ≤ 2 * S) :
    150 * (n + 1) * (V + 1) ^ 3 * K + S * (100 * (n + 1) * (V + 1) ^ 2 * K) +
      20 * (V + 1) ^ 2 * K + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) * K ≤
      80000 * (n + 1) * (S + 1) ^ 5 * K := by
  let U := S + 1; let M := (n + 1) * U ^ 5
  have hS : 1 ≤ U := Nat.succ_pos S
  have hV1 : V + 1 ≤ 2 * U := by omega
  have hM : 1 ≤ M := Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos hS)
  have hPow (k m : Nat) (hm : k ≤ m) : (V + 1) ^ k ≤ 2 ^ k * U ^ m := calc
    (V + 1) ^ k ≤ (2 * U) ^ k := Nat.pow_le_pow_left hV1 k
    _ = 2 ^ k * U ^ k := mul_pow 2 U k
    _ ≤ 2 ^ k * U ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS hm)
  have h1 : 150 * (n + 1) * (V + 1) ^ 3 ≤ 1200 * M := calc
    _ ≤ 150 * (n + 1) * (2 ^ 3 * U ^ 5) := Nat.mul_le_mul_left _ (hPow 3 5 (by decide))
    _ = 1200 * M := by dsimp [M]; ring
  have h2 : S * (100 * (n + 1) * (V + 1) ^ 2) ≤ 400 * M := calc
    _ ≤ U * (100 * (n + 1) * (2 ^ 2 * U ^ 4)) :=
        Nat.mul_le_mul (Nat.le_succ S) (Nat.mul_le_mul_left _ (hPow 2 4 (by decide)))
    _ = 400 * M := by dsimp [M]; ring
  have h3 : 20 * (V + 1) ^ 2 ≤ 80 * M := calc
    _ ≤ 20 * (2 ^ 2 * U ^ 5) := Nat.mul_le_mul_left 20 (hPow 2 5 (by decide))
    _ = 80 * (1 * U ^ 5) := by ring
    _ ≤ 80 * M := Nat.mul_le_mul_left 80 (Nat.mul_le_mul_right _ (Nat.succ_pos n))
  have h4 : V * (100 * (n + 1) * (V + 1) ^ 4) ≤ 3200 * M := calc
    _ ≤ (V + 1) * (100 * (n + 1) * (2 ^ 4 * U ^ 4)) :=
        Nat.mul_le_mul (Nat.le_succ V) (Nat.mul_le_mul_left _ (hPow 4 4 le_rfl))
    _ ≤ 2 * U * (100 * (n + 1) * (16 * U ^ 4)) := Nat.mul_le_mul_right _ hV1
    _ = 3200 * M := by dsimp [M]; ring
  have h5 : (V + 1) + 8 ≤ 10 * M := by
    have hU5 : U ≤ M :=
      le_trans (Nat.le_self_pow (by decide) U) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    omega
  have hPoly : 150 * (n + 1) * (V + 1) ^ 3 + S * (100 * (n + 1) * (V + 1) ^ 2) +
      20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8) ≤ 80000 * M := by omega
  calc _ = (150 * (n + 1) * (V + 1) ^ 3 + S * (100 * (n + 1) * (V + 1) ^ 2) +
        20 * (V + 1) ^ 2 + (V * (100 * (n + 1) * (V + 1) ^ 4) + (V + 1) + 8)) * K := by ring
    _ ≤ 80000 * M * K := Nat.mul_le_mul_right K hPoly
    _ = _ := by dsimp [M, U]; ring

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
  let V := ltwVerts F
  EqvRes.ofWP
    { out := rTail.w.out
      idx := rTail.w.idx
      hasTarget := rTail.w.hasTarget
      preserve := fun h => rTail.w.preserve (rAcc.w.preserve (rEmb.w.preserve (rDP.preserve h)))
      stepDelta := cVerifyNCFormulaZero n F.size
      symDelta := cVerifyNCFormulaZeroSym n F.size
      stepsBound := fvBound4_le rTail.w.stepsBound rAcc.w.stepsBound rEmb.w.stepsBound
        rDP.stepsBound (Nat.mul_le_mul_left (150 * (n + 1) * (V + 1) ^ 3) cLtwStep_le_bridge)
        rEmb.hs rAcc.hs rTail.hs
        (by dsimp only [cVerifyNCFormulaZero]
            exact fvCombineScale_le n V F.size cLtwBridgeStep (ltwVerts_le_two_mul_size F))
      symBound := fvBound4_le rTail.w.symBound rAcc.w.symBound rEmb.w.symBound
        rDP.symBound (Nat.mul_le_mul_left (150 * (n + 1) * (V + 1) ^ 3) cLtwSym_le_bridge)
        rEmb.hy rAcc.hy rTail.hy
        (by dsimp only [cVerifyNCFormulaZeroSym]
            exact fvCombineScale_le n V F.size cLtwBridgeSym (ltwVerts_le_two_mul_size F)) }
    le_rfl le_rfl

end FormulaVerify

end PNP.LiTzameretWang
