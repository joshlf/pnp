/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeqCPLSCombinators

/-!
# Structural `Π₁ᵇ` Solvers, Constructive Excluded Middle, & `SeqCPLS` Negation/Implication Rules

This module extends the compositional `SeqCPLS` combinator library in `PNP.SeqCPLSCombinators`
with structural `Π₁ᵇ` solvers, excluded-middle gadgets, and the right negation/implication rules
required for Krajíček–Skelley–Thapen (*JSL* 72(2):649–672, 2007, Theorem 8); the quantifier rules
(`allBL`, `allBR`, `allSharpL`, `allSharpR`), linear `Σ₂ᵇ`-induction chain, and full `T²₂`
witnessing theorem live downstream in `PNP.T22WitnessingCPLS`:

1. **Section 1 — Structural `Π₁ᵇ` Solvers (`Pi1Solver`) & Excluded Middle (`lemLower`):**
   - `Pi1Solver φ` for every `φ ∈ Π₁ᵇ` (`pi1SolverSigma0b`, `pi1SolverScan`, `pi1SolverConj`,
     `pi1SolverOr2`, `pi1SolverImpl0`, `pi1SolverExSharp`, `pi1SolverAllSharp`, `pi1Solver`).
   - Constructive excluded middle `lemLower φ : SeqCPLS [] [φ, .neg φ]` for `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ`.
2. **Section 2 — Right Negation & Implication Combinators (`scplsNegR`, `scplsImplR`):**
   - `scplsNegR` via `scplsCut` with `lemLower` and `scplsImplR` via witness tagging.

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. LMS 103(1), 106–138 (2011).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SeqCPLSPi1AndInd

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  notBoolFn andBoolFn orBoolFn
  evalPV1Pure_iteFn evalPV1Pure_notBoolFn evalPV1Pure_andBoolFn evalPV1Pure_orBoolFn
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.ColoredPLSAndT22Core
open PNP.Sigma2bNormalForm
open PNP.SeqCPLSCombinators

attribute [local simp] evalPV1Pure_proj evalPV1Pure_zero consEnv_zero consEnv_succ

/-! ## Section 2: Structural `Π₁ᵇ` Solvers (`Pi1Solver`) & Constructive Excluded Middle -/

/-- Structural `Π₁ᵇ` solver DAG `Pi1Solver φ`: an empty-antecedent unlevelled `CPLS` DAG whose root
carries ZERO colors (`root_empty`), whose `leafKind = 0` leaves emit a canonical `Π₁ᵇ`
counterexample (`pi1CexBool ρ (cexCol x) φ = true`), and whose `leafKind ≠ 0` leaves emit a
trimmed `Σ₂ᵇ` witness for `φ` with every `s2CexBool` counterexample colored! -/
structure Pi1Solver {ctx : Nat} (φ : BussForm ctx) where
  -- Node upper bound `M(ρ)` (the root node).
  nodeBound : PV1Func false ctx
  -- Color upper bound `C(ρ)`.
  colorBound : PV1Func false ctx
  -- Leaf predicate `isLeaf(x, ρ)`.
  isLeaf : PV1Func false (ctx + 1)
  -- Predecessor function `next(x, ρ)`.
  next : PV1Func false (ctx + 1)
  -- Color membership predicate `hasColor(y, x, ρ)`.
  hasColor : PV1Func false (ctx + 2)
  -- Leaf kind (`0` = canonical `Π₁ᵇ` counterexample leaf; `≠ 0` = `φ`-witness leaf).
  leafKind : PV1Func false (ctx + 1)
  -- Canonical `Π₁ᵇ` counterexample `cexCol(x, ρ)` at `leafKind = 0` leaves.
  cexCol : PV1Func false (ctx + 1)
  -- Witness `leafWit(x, ρ)` at `leafKind ≠ 0` leaves.
  leafWit : PV1Func false (ctx + 1)
  -- Strict decrease at every non-leaf node `x ≤ M(ρ)`.
  step_dec : ∀ ρ x, x ≤ evalPV1Pure nodeBound ρ →
    evalPV1Pure isLeaf (consEnv x ρ) = 0 → evalPV1Pure next (consEnv x ρ) < x
  -- Color monotonicity along edges `x → next(x)`.
  col_mono : ∀ ρ x y, x ≤ evalPV1Pure nodeBound ρ →
    evalPV1Pure isLeaf (consEnv x ρ) = 0 →
    evalPV1Pure hasColor (consEnv y (consEnv (evalPV1Pure next (consEnv x ρ)) ρ)) ≠ 0 →
    evalPV1Pure hasColor (consEnv y (consEnv x ρ)) ≠ 0
  -- Root node `M(ρ)` carries ZERO colors `y ≤ C(ρ)`.
  root_empty : ∀ ρ y, y ≤ evalPV1Pure colorBound ρ →
    evalPV1Pure hasColor (consEnv y (consEnv (evalPV1Pure nodeBound ρ) ρ)) = 0
  -- Every `leafKind = 0` leaf outputs a valid `pi1CexBool` counterexample for `φ`.
  cex_ok : ∀ ρ x, x ≤ evalPV1Pure nodeBound ρ →
    evalPV1Pure isLeaf (consEnv x ρ) ≠ 0 → evalPV1Pure leafKind (consEnv x ρ) = 0 →
    pi1CexBool ρ (evalPV1Pure cexCol (consEnv x ρ)) φ = true
  -- Every `leafKind ≠ 0` leaf witnesses `φ` within `s2WitPoly φ` with all `s2CexBool` colored.
  wit_ok : ∀ ρ x, x ≤ evalPV1Pure nodeBound ρ →
    evalPV1Pure isLeaf (consEnv x ρ) ≠ 0 → evalPV1Pure leafKind (consEnv x ρ) ≠ 0 →
    bitLen (evalPV1Pure leafWit (consEnv x ρ)) ≤ (s2WitPoly φ).eval (maxBitLen ρ) ∧
    ∀ y, s2CexBool ρ (evalPV1Pure leafWit (consEnv x ρ)) y φ = true →
      y ≤ evalPV1Pure colorBound ρ ∧ evalPV1Pure hasColor (consEnv y (consEnv x ρ)) ≠ 0

/-- Base `Pi1Solver` for any `Σ₀ᵇ` formula `φ`: 1-node decision DAG branching on `sigma0bFunc φ`. -/
def pi1SolverSigma0b {ctx : Nat} (φ : BussForm ctx) (h0 : IsSigma0b φ = true) : Pi1Solver φ where
  nodeBound := .zero ctx
  colorBound := .zero ctx
  isLeaf := onePV1 (ctx + 1)
  next := .zero (ctx + 1)
  hasColor := .zero (ctx + 2)
  leafKind := .comp (sigma0bFunc φ) (fun i => .proj i.succ)
  cexCol := .comp (sigma0bCexFn φ) (fun i => .proj i.succ)
  leafWit := .comp (sigma0bTrimWitFn φ) (fun i => .proj i.succ)
  step_dec := fun _ _ _ hL => by simp at hL
  col_mono := fun _ _ _ _ hL => by simp at hL
  root_empty := fun _ _ _ => evalPV1Pure_zero _
  cex_ok := fun ρ _ _ _ hK => by
    simp only [evalPV1Pure_comp_shift1, evalPV1Pure_sigma0bFunc φ h0] at hK ⊢
    cases hs : evalSigma0b ρ φ with
    | false => exact sigma0bCexFn_spec φ h0 ρ hs
    | true => simp [hs] at hK
  wit_ok := fun ρ _ _ _ hK => by
    simp only [evalPV1Pure_comp_shift1, evalPV1Pure_sigma0bFunc φ h0] at hK ⊢
    cases hs : evalSigma0b ρ φ with
    | true =>
        obtain ⟨hb, hno⟩ := sigma0bTrimWitFn_spec φ h0 ρ
        refine ⟨hb, fun y hy => ?_⟩
        rw [hno hs y] at hy; cases hy
    | false => simp [hs] at hK

/-- 1D linear-scan `Pi1Solver` scanning `z = B(ρ) + 1 → ... → 0` for a predicate `predFn(y, ρ)`
satisfying `predFn(y) ≠ 0 → pi1CexBool ρ y φ = true` and `s2CexBool ρ 0 y φ = true → y ≤ B ∧ predFn(y) ≠ 0`.
Solves both non-`Σ₀ᵇ` `.neg ψ` and `.allB t ψ` uniformly! -/
def pi1SolverScan {ctx : Nat} (φ : BussForm ctx)
    (boundFn : PV1Func false ctx) (predFn' : PV1Func false (ctx + 1))
    (hPred : ∀ ρ y, evalPV1Pure predFn' (consEnv y ρ) ≠ 0 → pi1CexBool ρ y φ = true)
    (hCex : ∀ ρ y, s2CexBool ρ 0 y φ = true →
      y ≤ evalPV1Pure boundFn ρ ∧ evalPV1Pure predFn' (consEnv y ρ) ≠ 0) :
    Pi1Solver φ where
  nodeBound := succFn boundFn
  colorBound := boundFn
  isLeaf := orBoolFn (eqBFn (.proj 0) (.zero (ctx + 1)))
    (.comp predFn' (Fin.cases (predFn (.proj 0)) (fun i => .proj i.succ)))
  next := predFn (.proj 0)
  hasColor := andBoolFn (leBFn (.proj 1) (.proj 0))
    (.comp predFn' (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  leafKind := eqBFn (.proj 0) (.zero (ctx + 1))
  cexCol := predFn (.proj 0)
  leafWit := .zero (ctx + 1)
  step_dec := fun ρ x _ hL => by
    simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_zero, evalPV1Pure_predFn] at hL ⊢
    by_cases hx0 : x = 0
    · simp [hx0] at hL
    · omega
  col_mono := fun ρ x y _ hL hC => by
    have harg1 : ∀ z, (fun i => evalPV1Pure (Fin.cases (predFn (.proj 0)) (fun j => .proj j.succ) i)
        (consEnv z ρ)) = consEnv (z - 1) ρ := by
      intro z; funext i; cases i using Fin.cases with
      | zero => simp
      | succ _ => rfl
    have harg2 : ∀ z, (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv z ρ))) = consEnv y ρ := by
      intro z; funext i; cases i using Fin.cases <;> rfl
    simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_zero, evalPV1Pure_comp, harg1] at hL
    have hx0 : x ≠ 0 := by intro h; simp [h] at hL
    have hpx : evalPV1Pure predFn' (consEnv (x - 1) ρ) = 0 := by
      by_cases hp : evalPV1Pure predFn' (consEnv (x - 1) ρ) = 0
      · exact hp
      · simp [hp] at hL
    simp only [evalPV1Pure_predFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_andBoolFn,
      evalPV1Pure_leBFn, consEnv_one, evalPV1Pure_comp, harg2] at hC ⊢
    have hle : x - 1 ≤ y := by
      by_cases h : x - 1 ≤ y
      · exact h
      · simp [h] at hC
    have hpy : evalPV1Pure predFn' (consEnv y ρ) ≠ 0 := by
      intro hz; simp [hz] at hC
    have hne : y ≠ x - 1 := fun heq => hpy (by rw [heq]; exact hpx)
    have hle' : x ≤ y := by omega
    simp [hle', hpy]
  root_empty := fun ρ y hy => by
    have hgt : ¬ (evalPV1Pure boundFn ρ + 1 ≤ y) := by omega
    simp [evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_succFn, hgt]
  cex_ok := fun ρ x _ hL hK => by
    have harg1 : (fun i => evalPV1Pure (Fin.cases (predFn (.proj 0)) (fun j => .proj j.succ) i)
        (consEnv x ρ)) = consEnv (x - 1) ρ := by
      funext i; cases i using Fin.cases with
      | zero => simp
      | succ _ => rfl
    simp only [evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero] at hK
    have hx0 : x ≠ 0 := by intro h; simp [h] at hK
    simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_zero, evalPV1Pure_comp, harg1, hx0, ite_false, ne_eq, not_true_eq_false,
      false_or] at hL
    have hp : evalPV1Pure predFn' (consEnv (x - 1) ρ) ≠ 0 := by
      intro hz; simp [hz] at hL
    simp only [evalPV1Pure_predFn, evalPV1Pure_proj, consEnv_zero]
    exact hPred ρ (x - 1) hp
  wit_ok := fun ρ x _ _ hK => by
    simp only [evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero] at hK
    have hx0 : x = 0 := by
      by_cases h : x = 0
      · exact h
      · simp [h] at hK
    refine ⟨by simp [bitLen], fun y hy => ?_⟩
    obtain ⟨hle, hpy⟩ := hCex ρ y hy
    refine ⟨hle, ?_⟩
    have harg2 : ∀ z, (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv z ρ))) = consEnv y ρ := by
      intro z; funext i; cases i using Fin.cases <;> rfl
    simp only [evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero,
      consEnv_one, evalPV1Pure_comp, harg2, hx0, Nat.zero_le, ite_true, ne_eq, Nat.one_ne_zero,
      not_false_eq_true, true_and]
    simp [hpy]

/-- Conjunction combinator for `Pi1Solver`: 2-stage `lexPackNat` running `S₁` (Stage 1) then `S₂`
(Stage 0) with `s2CexFn φ₁` on `trimS2Wit φ₁ w₁` unioned into Stage-0 colors. -/
def pi1SolverConj {ctx : Nat} {φ₁ φ₂ : BussForm ctx}
    (h1 : IsSigma2b φ₁ = true) (S₁ : Pi1Solver φ₁) (S₂ : Pi1Solver φ₂) :
    Pi1Solver (.conj φ₁ φ₂) :=
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2WitPoly φ₁)
  let mMask : PV1Func false ctx := maxFn S₁.nodeBound S₂.nodeBound
  let c1Ex : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2CexPoly φ₁)
  let cAll : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2CexPoly (.conj φ₁ φ₂))
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) := .comp mMask (fun i => .proj i.succ)
  let st1 : PV1Func false (ctx + 1) := lexStageFn wMask1 mMask1 (.proj 0)
  let w1 : PV1Func false (ctx + 1) := lexWitFn wMask1 mMask1 (.proj 0)
  let in1 : PV1Func false (ctx + 1) := lexInnerFn mMask1 (.proj 0)
  let env1 : Fin (ctx + 1) → PV1Func false (ctx + 1) := Fin.cases in1 (fun i => .proj i.succ)
  let isBridge : PV1Func false (ctx + 1) :=
    andBoolFn (.comp S₁.isLeaf env1) (.comp S₁.leafKind env1)
  let in1LeM2 : PV1Func false (ctx + 1) :=
    leBFn in1 (.comp S₂.nodeBound (fun i => .proj i.succ))
  let w1Trim : PV1Func false (ctx + 1) :=
    .comp (trimS2Wit φ₁) (Fin.cases w1 (fun i => .proj i.succ))
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask (fun i => .proj i.succ.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 1)
  let w2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 1)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 1)
  let env2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases (.proj 0) (Fin.cases in2 (fun i => .proj i.succ.succ))
  let c1_2 : PV1Func false (ctx + 2) := .comp S₁.colorBound (fun i => .proj i.succ.succ)
  let c2_2 : PV1Func false (ctx + 2) := .comp S₂.colorBound (fun i => .proj i.succ.succ)
  let in2LeM2 : PV1Func false (ctx + 2) :=
    leBFn in2 (.comp S₂.nodeBound (fun i => .proj i.succ.succ))
  let w2Trim : PV1Func false (ctx + 2) :=
    .comp (trimS2Wit φ₁) (Fin.cases w2 (fun i => .proj i.succ.succ))
  let aCex2 : PV1Func false (ctx + 2) :=
    .comp (s2CexFn φ₁) (Fin.cases (.proj 0) (Fin.cases w2Trim (fun i => .proj i.succ.succ)))
  let colSt1 : PV1Func false (ctx + 2) :=
    andBoolFn (leBFn (.proj 0) c1_2) (.comp S₁.hasColor env2)
  let colSt0 : PV1Func false (ctx + 2) :=
    iteFn in2LeM2
      (orBoolFn (andBoolFn (leBFn (.proj 0) c2_2) (.comp S₂.hasColor env2)) aCex2)
      (onePV1 (ctx + 2))
  have hM1_bl : ∀ ρ, bitLen (evalPV1Pure S₁.nodeBound ρ) ≤ bitLen (evalPV1Pure mMask ρ) :=
    fun ρ => by simp only [mMask, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_left _ _)
  have hM2_bl : ∀ ρ, bitLen (evalPV1Pure S₂.nodeBound ρ) ≤ bitLen (evalPV1Pure mMask ρ) :=
    fun ρ => by simp only [mMask, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_right _ _)
  have hEnv1 : ∀ ρ x, (fun i => evalPV1Pure (env1 i) (consEnv x ρ)) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ)) ρ := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => simp [env1, in1, mMask1]
    | succ _ => rfl
  have hEnv2 : ∀ ρ x y, (fun i => evalPV1Pure (env2 i) (consEnv y (consEnv x ρ))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ)) ρ) := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => change evalPV1Pure in2 (consEnv y (consEnv x ρ)) = _; simp [in2, mMask2]
      | succ _ => rfl
  have hTrim1 : ∀ ρ x, evalPV1Pure w1Trim (consEnv x ρ) =
      evalPV1Pure (trimS2Wit φ₁)
        (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ) := by
    intro ρ x; simp only [w1Trim, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp [w1, wMask1, mMask1]
    | succ _ => rfl
  have hACex2 : ∀ ρ x y, evalPV1Pure aCex2 (consEnv y (consEnv x ρ)) =
      if s2CexBool ρ (evalPV1Pure (trimS2Wit φ₁)
        (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
          2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) y φ₁ then 1 else 0 := by
    intro ρ x y; simp only [aCex2, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0) (Fin.cases w2Trim (fun j => .proj j.succ.succ)) i)
        (consEnv y (consEnv x ρ))) =
        consEnv y (consEnv (evalPV1Pure (trimS2Wit φ₁)
          (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
            2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) ρ) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero =>
            change evalPV1Pure w2Trim (consEnv y (consEnv x ρ)) = _
            simp only [w2Trim, evalPV1Pure_comp]
            congr 1; funext j; cases j using Fin.cases with
            | zero => simp [w2, wMask2, mMask2]
            | succ _ => rfl
        | succ _ => rfl
    rw [harg, evalPV1Pure_s2CexFn φ₁ h1]
  have hc1_2 : ∀ ρ z y, evalPV1Pure c1_2 (consEnv y (consEnv z ρ)) = evalPV1Pure S₁.colorBound ρ :=
    fun _ _ _ => rfl
  have hc2_2 : ∀ ρ z y, evalPV1Pure c2_2 (consEnv y (consEnv z ρ)) = evalPV1Pure S₂.colorBound ρ :=
    fun _ _ _ => rfl
  { nodeBound := lexPackFn wMask mMask (onePV1 ctx) (.zero ctx) S₁.nodeBound
    colorBound := maxFn (maxFn (maxFn S₁.colorBound S₂.colorBound) c1Ex) cAll
    isLeaf := iteFn st1
      (andBoolFn (.comp S₁.isLeaf env1) (notBoolFn isBridge))
      (iteFn in1LeM2 (.comp S₂.isLeaf env1) (onePV1 (ctx + 1)))
    next := iteFn st1
      (iteFn isBridge
        (lexPackFn wMask1 mMask1 (.zero (ctx + 1)) (.comp S₁.leafWit env1)
          (.comp S₂.nodeBound (fun i => .proj i.succ)))
        (lexPackFn wMask1 mMask1 (onePV1 (ctx + 1)) (.zero (ctx + 1)) (.comp S₁.next env1)))
      (lexPackFn wMask1 mMask1 (.zero (ctx + 1)) w1 (.comp S₂.next env1))
    hasColor := iteFn st2 colSt1 colSt0
    leafKind := iteFn st1 (.zero (ctx + 1))
      (iteFn in1LeM2 (.comp S₂.leafKind env1) (onePV1 (ctx + 1)))
    cexCol := iteFn st1
      (pairFn (.zero (ctx + 1)) (.comp S₁.cexCol env1))
      (pairFn (onePV1 (ctx + 1)) (.comp S₂.cexCol env1))
    leafWit := iteFn in1LeM2 (pairFn w1Trim (.comp S₂.leafWit env1)) (.zero (ctx + 1))
    step_dec := fun ρ x hx hL => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hrepack : x = lexPackNat wM mM st w inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hw1 : evalPV1Pure w1 (consEnv x ρ) = w := by simp [w1, wMask1, mMask1, w, wM, mM]
      have hwm1 : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1 : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      have hin1 : evalPV1Pure in1 (consEnv x ρ) = inn := by simp [in1, mMask1, inn, mM]
      rcases htri with ⟨hst1_eq, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, evalPV1Pure_zero,
          evalPV1Pure_onePV1] at hL ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
        · simp only [hbr, ite_false]
          have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnv1,
              hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
            by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0
            · exact h
            · simp [h] at hL; exact False.elim (hbr hL)
          have hdec := S₁.step_dec ρ inn hin_le hS1L0
          simp only [evalPV1Pure_comp, hEnv1, hin_def]
          conv_rhs => rw [hrepack, hst1_eq, hw0]
          exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM1_bl ρ)) hdec
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, hw1, evalPV1Pure_zero] at hL ⊢
        have hle2 : inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, h] at hL
        have hchk : evalPV1Pure in1LeM2 (consEnv x ρ) ≠ 0 := by
          simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, hle2]
        simp only [ne_eq, hchk, not_false_eq_true, ite_true, evalPV1Pure_comp, hEnv1, hin_def] at hL
        have hdec := S₂.step_dec ρ inn hle2 hL
        simp only [evalPV1Pure_comp, hEnv1, hin_def]
        conv_rhs => rw [hrepack, hst_eq]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hle2) (hM2_bl ρ)) hdec
    col_mono := fun ρ x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hst2 : ∀ z, evalPV1Pure st2 (consEnv y (consEnv z ρ)) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := by
        intro z; simp [st2, wMask2, mMask2, wM, mM]
      have hw1 : evalPV1Pure w1 (consEnv x ρ) = w := by simp [w1, wMask1, mMask1, w, wM, mM]
      have hwm1 : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1 : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      have hin1 : evalPV1Pure in1 (consEnv x ρ) = inn := by simp [in1, mMask1, inn, mM]
      rcases htri with ⟨hst1_eq, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_def, ne_eq, hst_ne, not_false_eq_true,
          ite_true, evalPV1Pure_lexPackFn, hwm1, hmm1, evalPV1Pure_comp_shift1, evalPV1Pure_zero,
          evalPV1Pure_onePV1] at hL hC ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true] at hC
          have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn ρ) ≠ 0 := by
            intro hz; simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv1, hin_def, hz] at hbr
          have hS1K : evalPV1Pure S₁.leafKind (consEnv inn ρ) ≠ 0 := by
            intro hz; simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv1, hin_def, hz] at hbr
          obtain ⟨hwb, hcex⟩ := S₁.wit_ok ρ inn hin_le hS1L hS1K
          let wB := evalPV1Pure S₁.leafWit (consEnv inn ρ)
          have hwB_def : evalPV1Pure S₁.leafWit (consEnv inn ρ) = wB := rfl
          have hwB_bl : bitLen wB ≤ bitLen wM := Nat.le_trans hwb (polyBound_le_bitLen_loc (s2WitPoly φ₁) ρ)
          simp only [evalPV1Pure_comp, hEnv1, hmM, hwM, hin_def, hin_m, hwB_def] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hwB_bl (hM2_bl ρ)
          have hchk2 : evalPV1Pure in2LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 wB
              (evalPV1Pure S₂.nodeBound ρ)) ρ)) ≠ 0 := by
            simp only [in2LeM2, evalPV1Pure_leBFn, in2, mMask2, evalPV1Pure_lexInnerFn,
              evalPV1Pure_proj, consEnv_one, evalPV1Pure_comp_shift2, hmM, hu1]; simp
          simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn,
            ne_eq, hchk2, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn,
            evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc2_2,
            evalPV1Pure_comp, hEnv2, hmM, hwM, hu1, hACex2, hu2] at hC
          cases ha : s2CexBool ρ (evalPV1Pure (trimS2Wit φ₁) (consEnv wB ρ)) y φ₁ with
          | true =>
              obtain ⟨hle1, hpc1⟩ := hcex y ((trimS2Wit_spec φ₁ ρ wB h1).2 y ha)
              simp only [colSt1, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
                consEnv_zero, hc1_2, evalPV1Pure_comp, hEnv2, hin_def]
              simp [hle1, hpc1]
          | false =>
              simp only [ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC
              by_cases hle2 : y ≤ evalPV1Pure S₂.colorBound ρ
              · simp [hle2, S₂.root_empty ρ y hle2] at hC
              · simp [hle2] at hC
        · simp only [hbr, ite_false] at hC
          have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnv1,
              hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
            by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0
            · exact h
            · simp [h] at hL; exact False.elim (hbr hL)
          have hdec := S₁.step_dec ρ inn hin_le hS1L0
          have hnxt_bl : bitLen (evalPV1Pure S₁.next (consEnv inn ρ)) ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le)) (hM1_bl ρ)
          simp only [evalPV1Pure_comp, hEnv1, hin_def, hmM, hwM] at hC
          obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
            (by rw [bitLen_zero]; exact Nat.zero_le _) hnxt_bl
          simp only [hu3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, colSt1,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc1_2,
            evalPV1Pure_comp, hEnv2, hmM, hwM, hu1, hin_def, hin_m] at hC ⊢
          by_cases hle1 : y ≤ evalPV1Pure S₁.colorBound ρ
          · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
            have hpn : evalPV1Pure S₁.hasColor (consEnv y (consEnv (evalPV1Pure S₁.next (consEnv inn ρ)) ρ)) ≠ 0 := by
              intro hz; simp [hz] at hC
            have hpm := S₁.col_mono ρ inn y hin_le hS1L0 hpn
            simp [hpm]
          · simp [hle1] at hC
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_def, hst_eq, ne_eq, not_true_eq_false,
          ite_false, evalPV1Pure_lexPackFn, hwm1, hmm1, evalPV1Pure_comp_shift1, hw1, evalPV1Pure_zero] at hL hC ⊢
        have hle2 : inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, h] at hL
        have hchk1 : evalPV1Pure in1LeM2 (consEnv x ρ) ≠ 0 := by
          simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, hle2]
        have hchk2_x : evalPV1Pure in2LeM2 (consEnv y (consEnv x ρ)) ≠ 0 := by
          simp [in2LeM2, in2, mMask2, evalPV1Pure_comp_shift2, hin_def, hle2]
        simp only [ne_eq, hchk1, not_false_eq_true, ite_true, evalPV1Pure_comp, hEnv1, hin_def] at hL
        have hdec := S₂.step_dec ρ inn hle2 hL
        have hw_bl : bitLen w ≤ bitLen wM := bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
        have hnxt_bl : bitLen (evalPV1Pure S₂.next (consEnv inn ρ)) ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hle2)) (hM2_bl ρ)
        simp only [evalPV1Pure_comp, hEnv1, hin_def, hmM, hwM] at hC
        obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hw_bl hnxt_bl
        have hchk2_n : evalPV1Pure in2LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 w
            (evalPV1Pure S₂.next (consEnv inn ρ))) ρ)) ≠ 0 := by
          simp only [in2LeM2, evalPV1Pure_leBFn, in2, mMask2, evalPV1Pure_lexInnerFn,
            evalPV1Pure_proj, consEnv_one, evalPV1Pure_comp_shift2, hmM, hu1]
          have hln : evalPV1Pure S₂.next (consEnv inn ρ) ≤ evalPV1Pure S₂.nodeBound ρ :=
            Nat.le_trans (Nat.le_of_lt hdec) hle2
          simp [hln]
        simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn,
          ne_eq, hchk2_n, hchk2_x, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
          evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc2_2,
          evalPV1Pure_comp, hEnv2, hmM, hwM, hu1, hACex2, hu2,
          hin_def, hw_def, hin_m, hw_m] at hC ⊢
        cases ha : s2CexBool ρ (evalPV1Pure (trimS2Wit φ₁) (consEnv w ρ)) y φ₁ with
        | true => simp
        | false =>
            simp only [ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC ⊢
            by_cases hlc : y ≤ evalPV1Pure S₂.colorBound ρ
            · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
              have hpn : evalPV1Pure S₂.hasColor (consEnv y (consEnv (evalPV1Pure S₂.next (consEnv inn ρ)) ρ)) ≠ 0 := by
                intro hz; simp [hz] at hC
              have hpm := S₂.col_mono ρ inn y hle2 hL hpn
              simp [hpm]
            · simp [hlc] at hC
    root_empty := fun ρ y _ => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero]
      obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
        (by rw [bitLen_zero]; exact Nat.zero_le _) (hM1_bl ρ)
      have hst2 : evalPV1Pure st2 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure S₁.nodeBound ρ)) ρ)) = 1 := by
        simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
          evalPV1Pure_comp_shift2, hmM, hwM]; exact hu3
      simp only [evalPV1Pure_iteFn, hst2, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true,
        colSt1, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc1_2,
        evalPV1Pure_comp, hEnv2, hmM, hwM, hu1]
      by_cases hle1 : y ≤ evalPV1Pure S₁.colorBound ρ
      · simp [hle1, S₁.root_empty ρ y hle1]
      · simp [hle1]
    cex_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hin1 : evalPV1Pure in1 (consEnv x ρ) = inn := by simp [in1, mMask1, inn, mM]
      rcases htri with ⟨hst1_eq, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_pairFn, evalPV1Pure_zero,
          evalPV1Pure_comp, hEnv1, hin_def] at hL ⊢
        have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn ρ) ≠ 0 := by intro hz; simp [hz] at hL
        have hS1K0 : evalPV1Pure S₁.leafKind (consEnv inn ρ) = 0 := by
          by_cases h : evalPV1Pure S₁.leafKind (consEnv inn ρ) = 0
          · exact h
          · have hbr1 : evalPV1Pure isBridge (consEnv x ρ) ≠ 0 := by
              simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv1, hin_def, hS1L, h]
            simp [hbr1] at hL
        simp only [pi1CexBool, fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and, ite_true]
        exact S₁.cex_ok ρ inn hin_le hS1L hS1K0
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_pairFn, evalPV1Pure_onePV1, evalPV1Pure_comp, hEnv1, hin_def] at hL hK ⊢
        have hle2 : inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, h] at hK
        have hchk : evalPV1Pure in1LeM2 (consEnv x ρ) ≠ 0 := by
          simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, hle2]
        simp only [ne_eq, hchk, not_false_eq_true, ite_true] at hL hK
        simp only [pi1CexBool, fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and,
          Nat.one_ne_zero, ite_false]
        exact S₂.cex_ok ρ inn hle2 hL hK
    wit_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hst2 : ∀ y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) = st := by
        intro y; simp [st2, wMask2, mMask2, st, wM, mM]
      have hin1 : evalPV1Pure in1 (consEnv x ρ) = inn := by simp [in1, mMask1, inn, mM]
      rcases htri with ⟨hst1_eq, _, _⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp [evalPV1Pure_iteFn, hst1, hst_ne] at hK
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_maxFn] at hL hK ⊢
        by_cases hle2 : inn ≤ evalPV1Pure S₂.nodeBound ρ
        · have hchk : evalPV1Pure in1LeM2 (consEnv x ρ) ≠ 0 := by
            simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, hle2]
          have hchk2 : ∀ y, evalPV1Pure in2LeM2 (consEnv y (consEnv x ρ)) ≠ 0 := by
            intro y; simp [in2LeM2, in2, mMask2, evalPV1Pure_comp_shift2, hin_def, hle2]
          simp only [ne_eq, hchk, not_false_eq_true, ite_true, evalPV1Pure_pairFn, hTrim1,
            hw_def, evalPV1Pure_comp, hEnv1, hin_def] at hL hK ⊢
          obtain ⟨hwb2, hcex2⟩ := S₂.wit_ok ρ inn hle2 hL hK
          refine ⟨bitLen_pairNat_le_pairPoly (trimS2Wit_spec φ₁ ρ w h1).1 hwb2, fun y hy => ?_⟩
          simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hy
          rcases hy with ha | hb
          · have ha_le : y ≤ evalPV1Pure c1Ex ρ :=
              le_polyBoundFunc_loc (s2CexPoly φ₁) ρ (s2CexBool_bitLen_le φ₁ ρ _ y ha)
            refine ⟨Nat.le_trans (Nat.le_trans ha_le (Nat.le_max_right _ _)) (Nat.le_max_left _ _), ?_⟩
            simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk2, not_false_eq_true, ite_true,
              evalPV1Pure_orBoolFn, hACex2, hw_def, ha]
            simp
          · obtain ⟨hle2C, hpc2⟩ := hcex2 y hb
            refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_trans hle2C (Nat.le_max_right _ _))
              (Nat.le_max_left _ _)) (Nat.le_max_left _ _), ?_⟩
            simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk2, not_false_eq_true, ite_true,
              evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
              consEnv_zero, hc2_2, evalPV1Pure_comp, hEnv2, hin_def]
            simp [hle2C, hpc2]
        · have hchk : ¬ (evalPV1Pure in1LeM2 (consEnv x ρ) ≠ 0) := by
            simp [in1LeM2, hin1, evalPV1Pure_comp_shift1, hle2]
          have hchk2 : ∀ y, ¬ (evalPV1Pure in2LeM2 (consEnv y (consEnv x ρ)) ≠ 0) := by
            intro y; simp [in2LeM2, in2, mMask2, evalPV1Pure_comp_shift2, hin_def, hle2]
          simp only [hchk, ite_false, evalPV1Pure_zero]
          refine ⟨by simp [bitLen], fun y hy => ?_⟩
          have hy_le : y ≤ evalPV1Pure cAll ρ :=
            le_polyBoundFunc_loc (s2CexPoly (.conj φ₁ φ₂)) ρ
              (s2CexBool_bitLen_le (.conj φ₁ φ₂) ρ 0 y hy)
          refine ⟨Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
          simp only [colSt0, evalPV1Pure_iteFn, hchk2, ite_false, evalPV1Pure_onePV1]
          exact Nat.one_ne_zero }

/-- Disjunction/implication 2-stage combinator `pi1SolverOr2`: runs `S₁ : Pi1Solver ψ₁` (Stage 1)
and on any `ψ₁`-counterexample leaf `y₁` transitions to `S₂ : Pi1Solver ψ₂` (Stage 0) carrying `y₁`,
validating `validY1` on Stage 0 with an unreachable-node witness fallback. Solves BOTH `.disj` and
non-`Σ₀ᵇ` `.impl` uniformly! -/
def pi1SolverOr2 {ctx : Nat} {ψ₁ ψ₂ φ : BussForm ctx}
    (hpi1 : IsPi1b ψ₁ = true) (S₁ : Pi1Solver ψ₁) (S₂ : Pi1Solver ψ₂)
    (hWit0 : ∀ (ρ : Fin ctx → Nat) (w₁ : Nat), bitLen w₁ ≤ (s2WitPoly ψ₁).eval (maxBitLen ρ) →
      bitLen (pairNat 0 w₁) ≤ (s2WitPoly φ).eval (maxBitLen ρ))
    (hWit1 : ∀ (ρ : Fin ctx → Nat) (w₂ : Nat), bitLen w₂ ≤ (s2WitPoly ψ₂).eval (maxBitLen ρ) →
      bitLen (pairNat 1 w₂) ≤ (s2WitPoly φ).eval (maxBitLen ρ))
    (hCex0 : ∀ (ρ : Fin ctx → Nat) (w₁ y : Nat),
      s2CexBool ρ (pairNat 0 w₁) y φ = true → s2CexBool ρ w₁ y ψ₁ = true)
    (hCex1 : ∀ (ρ : Fin ctx → Nat) (w₂ y : Nat),
      s2CexBool ρ (pairNat 1 w₂) y φ = true → s2CexBool ρ w₂ y ψ₂ = true)
    (hPiPair : ∀ (ρ : Fin ctx → Nat) (y₁ y₂ : Nat),
      pi1CexBool ρ y₁ ψ₁ = true → pi1CexBool ρ y₂ ψ₂ = true →
      pi1CexBool ρ (pairNat y₁ y₂) φ = true) :
    Pi1Solver φ :=
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx (pi1CexPoly ψ₁)
  let mMask : PV1Func false ctx := maxFn S₁.nodeBound S₂.nodeBound
  let cAll : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2CexPoly φ)
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) := .comp mMask (fun i => .proj i.succ)
  let st1 : PV1Func false (ctx + 1) := lexStageFn wMask1 mMask1 (.proj 0)
  let w1 : PV1Func false (ctx + 1) := lexWitFn wMask1 mMask1 (.proj 0)
  let in1 : PV1Func false (ctx + 1) := lexInnerFn mMask1 (.proj 0)
  let env1 : Fin (ctx + 1) → PV1Func false (ctx + 1) := Fin.cases in1 (fun i => .proj i.succ)
  let isBridge : PV1Func false (ctx + 1) :=
    andBoolFn (.comp S₁.isLeaf env1) (eqBFn (.comp S₁.leafKind env1) (.zero (ctx + 1)))
  let valid1 : PV1Func false (ctx + 1) :=
    andBoolFn (.comp (pi1CexFn ψ₁) (Fin.cases w1 (fun i => .proj i.succ)))
      (leBFn in1 (.comp S₂.nodeBound (fun i => .proj i.succ)))
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask (fun i => .proj i.succ.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 1)
  let w2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 1)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 1)
  let env2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases (.proj 0) (Fin.cases in2 (fun i => .proj i.succ.succ))
  let c1_2 : PV1Func false (ctx + 2) := .comp S₁.colorBound (fun i => .proj i.succ.succ)
  let c2_2 : PV1Func false (ctx + 2) := .comp S₂.colorBound (fun i => .proj i.succ.succ)
  let valid2 : PV1Func false (ctx + 2) :=
    andBoolFn (.comp (pi1CexFn ψ₁) (Fin.cases w2 (fun i => .proj i.succ.succ)))
      (leBFn in2 (.comp S₂.nodeBound (fun i => .proj i.succ.succ)))
  let colSt1 : PV1Func false (ctx + 2) :=
    andBoolFn (leBFn (.proj 0) c1_2) (.comp S₁.hasColor env2)
  let colSt0 : PV1Func false (ctx + 2) :=
    iteFn valid2 (andBoolFn (leBFn (.proj 0) c2_2) (.comp S₂.hasColor env2)) (onePV1 (ctx + 2))
  have hM1_bl : ∀ ρ, bitLen (evalPV1Pure S₁.nodeBound ρ) ≤ bitLen (evalPV1Pure mMask ρ) :=
    fun ρ => by simp only [mMask, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_left _ _)
  have hM2_bl : ∀ ρ, bitLen (evalPV1Pure S₂.nodeBound ρ) ≤ bitLen (evalPV1Pure mMask ρ) :=
    fun ρ => by simp only [mMask, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_right _ _)
  have hEnv1 : ∀ ρ x, (fun i => evalPV1Pure (env1 i) (consEnv x ρ)) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ)) ρ := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => simp [env1, in1, mMask1]
    | succ _ => rfl
  have hEnv2 : ∀ ρ x y, (fun i => evalPV1Pure (env2 i) (consEnv y (consEnv x ρ))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ)) ρ) := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => change evalPV1Pure in2 (consEnv y (consEnv x ρ)) = _; simp [in2, mMask2]
      | succ _ => rfl
  have hVal1 : ∀ ρ x, evalPV1Pure valid1 (consEnv x ρ) =
      if pi1CexBool ρ ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
          2 ^ bitLen (evalPV1Pure wMask ρ)) ψ₁ = true ∧
        x % 2 ^ bitLen (evalPV1Pure mMask ρ) ≤ evalPV1Pure S₂.nodeBound ρ then 1 else 0 := by
    intro ρ x; simp only [valid1, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_comp,
      evalPV1Pure_comp_shift1]
    have harg : (fun i => evalPV1Pure (Fin.cases w1 (fun j => .proj j.succ) i) (consEnv x ρ)) =
        consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
      funext i; cases i using Fin.cases with
      | zero => simp [w1, wMask1, mMask1]
      | succ _ => rfl
    have hi : evalPV1Pure in1 (consEnv x ρ) = x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
      simp [in1, mMask1]
    rw [harg, hi, evalPV1Pure_pi1CexFn ψ₁ hpi1]
    by_cases h1 : pi1CexBool ρ ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
        2 ^ bitLen (evalPV1Pure wMask ρ)) ψ₁ = true <;>
      by_cases h2 : x % 2 ^ bitLen (evalPV1Pure mMask ρ) ≤ evalPV1Pure S₂.nodeBound ρ <;>
      simp [h1, h2]
  have hVal2 : ∀ ρ x y, evalPV1Pure valid2 (consEnv y (consEnv x ρ)) =
      if pi1CexBool ρ ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
          2 ^ bitLen (evalPV1Pure wMask ρ)) ψ₁ = true ∧
        x % 2 ^ bitLen (evalPV1Pure mMask ρ) ≤ evalPV1Pure S₂.nodeBound ρ then 1 else 0 := by
    intro ρ x y; simp only [valid2, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_comp,
      evalPV1Pure_comp_shift2]
    have harg : (fun i => evalPV1Pure (Fin.cases w2 (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv x ρ))) =
        consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
      funext i; cases i using Fin.cases with
      | zero => simp [w2, wMask2, mMask2]
      | succ _ => rfl
    have hi : evalPV1Pure in2 (consEnv y (consEnv x ρ)) = x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
      simp [in2, mMask2]
    rw [harg, hi, evalPV1Pure_pi1CexFn ψ₁ hpi1]
    by_cases h1 : pi1CexBool ρ ((x / 2 ^ bitLen (evalPV1Pure mMask ρ)) %
        2 ^ bitLen (evalPV1Pure wMask ρ)) ψ₁ = true <;>
      by_cases h2 : x % 2 ^ bitLen (evalPV1Pure mMask ρ) ≤ evalPV1Pure S₂.nodeBound ρ <;>
      simp [h1, h2]
  have hc1_2 : ∀ ρ z y, evalPV1Pure c1_2 (consEnv y (consEnv z ρ)) = evalPV1Pure S₁.colorBound ρ :=
    fun _ _ _ => rfl
  have hc2_2 : ∀ ρ z y, evalPV1Pure c2_2 (consEnv y (consEnv z ρ)) = evalPV1Pure S₂.colorBound ρ :=
    fun _ _ _ => rfl
  { nodeBound := lexPackFn wMask mMask (onePV1 ctx) (.zero ctx) S₁.nodeBound
    colorBound := maxFn (maxFn S₁.colorBound S₂.colorBound) cAll
    isLeaf := iteFn st1
      (andBoolFn (.comp S₁.isLeaf env1) (notBoolFn isBridge))
      (iteFn valid1 (.comp S₂.isLeaf env1) (onePV1 (ctx + 1)))
    next := iteFn st1
      (iteFn isBridge
        (lexPackFn wMask1 mMask1 (.zero (ctx + 1)) (.comp S₁.cexCol env1)
          (.comp S₂.nodeBound (fun i => .proj i.succ)))
        (lexPackFn wMask1 mMask1 (onePV1 (ctx + 1)) (.zero (ctx + 1)) (.comp S₁.next env1)))
      (lexPackFn wMask1 mMask1 (.zero (ctx + 1)) w1 (.comp S₂.next env1))
    hasColor := iteFn st2 colSt1 colSt0
    leafKind := iteFn st1 (onePV1 (ctx + 1))
      (iteFn valid1 (.comp S₂.leafKind env1) (onePV1 (ctx + 1)))
    cexCol := pairFn w1 (.comp S₂.cexCol env1)
    leafWit := iteFn st1
      (pairFn (.zero (ctx + 1)) (.comp S₁.leafWit env1))
      (iteFn valid1 (pairFn (onePV1 (ctx + 1)) (.comp S₂.leafWit env1)) (.zero (ctx + 1)))
    step_dec := fun ρ x hx hL => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have hrepack : x = lexPackNat wM mM st w inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hw1 : evalPV1Pure w1 (consEnv x ρ) = w := by simp [w1, wMask1, mMask1, w, wM, mM]
      have hwm1 : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1 : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      rcases htri with ⟨hst1_eq, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, evalPV1Pure_zero,
          evalPV1Pure_onePV1] at hL ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
        · simp only [hbr, ite_false]
          have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnv1,
              hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
            by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0
            · exact h
            · simp [h] at hL; exact False.elim (hbr hL)
          have hdec := S₁.step_dec ρ inn hin_le hS1L0
          simp only [evalPV1Pure_comp, hEnv1, hin_def]
          conv_rhs => rw [hrepack, hst1_eq, hw0]
          exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM1_bl ρ)) hdec
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, hw1, evalPV1Pure_zero, hVal1,
          hin_def, hw_def] at hL ⊢
        have hv : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [h] at hL
        simp only [hv, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp,
          hEnv1, hin_def] at hL
        have hdec := S₂.step_dec ρ inn hv.2 hL
        simp only [evalPV1Pure_comp, hEnv1, hin_def]
        conv_rhs => rw [hrepack, hst_eq]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hv.2) (hM2_bl ρ)) hdec
    col_mono := fun ρ x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hst2 : ∀ z, evalPV1Pure st2 (consEnv y (consEnv z ρ)) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := by
        intro z; simp [st2, wMask2, mMask2, wM, mM]
      have hw1 : evalPV1Pure w1 (consEnv x ρ) = w := by simp [w1, wMask1, mMask1, w, wM, mM]
      have hwm1 : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1 : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      rcases htri with ⟨hst1_eq, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_def, ne_eq, hst_ne, not_false_eq_true,
          ite_true, evalPV1Pure_lexPackFn, hwm1, hmm1, evalPV1Pure_comp_shift1, evalPV1Pure_zero,
          evalPV1Pure_onePV1] at hL hC ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true] at hC
          have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn ρ) ≠ 0 := by
            intro hz; simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv1, hin_def, hz] at hbr
          have hS1K0 : evalPV1Pure S₁.leafKind (consEnv inn ρ) = 0 := by
            by_cases h : evalPV1Pure S₁.leafKind (consEnv inn ρ) = 0
            · exact h
            · simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
                evalPV1Pure_comp, hEnv1, hin_def, h] at hbr
          let y1 := evalPV1Pure S₁.cexCol (consEnv inn ρ)
          have hpi_y1 : pi1CexBool ρ y1 ψ₁ = true := S₁.cex_ok ρ inn hin_le hS1L hS1K0
          have hy1_def : evalPV1Pure S₁.cexCol (consEnv inn ρ) = y1 := rfl
          have hy1_bl : bitLen y1 ≤ bitLen wM :=
            Nat.le_trans (pi1CexBool_bitLen_le ψ₁ ρ y1 hpi_y1) (polyBound_le_bitLen_loc (pi1CexPoly ψ₁) ρ)
          simp only [evalPV1Pure_comp, hEnv1, hmM, hwM, hin_def, hin_m, hy1_def] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hy1_bl (hM2_bl ρ)
          simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn, hVal2,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc2_2,
            evalPV1Pure_comp, hEnv2, hmM, hwM, hu1, hu2, hpi_y1, Nat.le_refl, and_self, ite_true,
            Nat.one_ne_zero, not_false_eq_true] at hC
          by_cases hle2 : y ≤ evalPV1Pure S₂.colorBound ρ
          · simp [hle2, S₂.root_empty ρ y hle2] at hC
          · simp [hle2] at hC
        · simp only [hbr, ite_false] at hC
          have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnv1,
              hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
            by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn ρ) = 0
            · exact h
            · simp [h] at hL; exact False.elim (hbr hL)
          have hdec := S₁.step_dec ρ inn hin_le hS1L0
          have hnxt_bl : bitLen (evalPV1Pure S₁.next (consEnv inn ρ)) ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le)) (hM1_bl ρ)
          simp only [evalPV1Pure_comp, hEnv1, hin_def, hmM, hwM] at hC
          obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
            (by rw [bitLen_zero]; exact Nat.zero_le _) hnxt_bl
          simp only [hu3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, colSt1,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc1_2,
            evalPV1Pure_comp, hEnv2, hmM, hwM, hu1, hin_def, hin_m] at hC ⊢
          by_cases hle1 : y ≤ evalPV1Pure S₁.colorBound ρ
          · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
            have hpn : evalPV1Pure S₁.hasColor (consEnv y (consEnv (evalPV1Pure S₁.next (consEnv inn ρ)) ρ)) ≠ 0 := by
              intro hz; simp [hz] at hC
            have hpm := S₁.col_mono ρ inn y hin_le hS1L0 hpn
            simp [hpm]
          · simp [hle1] at hC
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_def, hst_eq, ne_eq, not_true_eq_false,
          ite_false, evalPV1Pure_lexPackFn, hwm1, hmm1, evalPV1Pure_comp_shift1, hw1, evalPV1Pure_zero,
          hVal1, hin_def, hw_def] at hL hC ⊢
        have hv : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [h] at hL
        simp only [hv, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp,
          hEnv1, hin_def] at hL
        have hdec := S₂.step_dec ρ inn hv.2 hL
        have hw_bl : bitLen w ≤ bitLen wM := bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
        have hnxt_bl : bitLen (evalPV1Pure S₂.next (consEnv inn ρ)) ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hv.2)) (hM2_bl ρ)
        simp only [evalPV1Pure_comp, hEnv1, hin_def, hmM, hwM] at hC
        obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hw_bl hnxt_bl
        have hln : evalPV1Pure S₂.next (consEnv inn ρ) ≤ evalPV1Pure S₂.nodeBound ρ :=
          Nat.le_trans (Nat.le_of_lt hdec) hv.2
        simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn, hVal2,
          hmM, hwM, hu1, hu2, hv.1, hv.2, hln, and_self, ite_true, Nat.one_ne_zero,
          not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, hc2_2, evalPV1Pure_comp, hEnv2, hin_def,
          hw_def, hin_m] at hC ⊢
        by_cases hlc : y ≤ evalPV1Pure S₂.colorBound ρ
        · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
          have hpn : evalPV1Pure S₂.hasColor (consEnv y (consEnv (evalPV1Pure S₂.next (consEnv inn ρ)) ρ)) ≠ 0 := by
            intro hz; simp [hz] at hC
          have hpm := S₂.col_mono ρ inn y hv.2 hL hpn
          simp [hpm]
        · simp [hlc] at hC
    root_empty := fun ρ y _ => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero]
      obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
        (by rw [bitLen_zero]; exact Nat.zero_le _) (hM1_bl ρ)
      have hst2 : evalPV1Pure st2 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure S₁.nodeBound ρ)) ρ)) = 1 := by
        simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
          evalPV1Pure_comp_shift2, hmM, hwM]; exact hu3
      simp only [evalPV1Pure_iteFn, hst2, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true,
        colSt1, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc1_2,
        evalPV1Pure_comp, hEnv2, hmM, hwM, hu1]
      by_cases hle1 : y ≤ evalPV1Pure S₁.colorBound ρ
      · simp [hle1, S₁.root_empty ρ y hle1]
      · simp [hle1]
    cex_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hw1 : evalPV1Pure w1 (consEnv x ρ) = w := by simp [w1, wMask1, mMask1, w, wM, mM]
      have hwm1 : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1 : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      rcases htri with ⟨hst1_eq, _, _⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp [evalPV1Pure_iteFn, hst1, hst_ne] at hK
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst_eq, ne_eq, not_true_eq_false, ite_false,
          hVal1, hin_def, hw_def, evalPV1Pure_pairFn, hw1, evalPV1Pure_comp, hEnv1] at hL hK ⊢
        have hv : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ := by
          by_cases h : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ
          · exact h
          · simp [h] at hK
        simp only [hv, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hL hK
        exact hPiPair ρ w _ hv.1 (S₂.cex_ok ρ inn hv.2 hL hK)
    wit_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure S₁.nodeBound ρ) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ) hx
      have hst1 : evalPV1Pure st1 (consEnv x ρ) = st := by simp [st1, wMask1, mMask1, st, wM, mM]
      have hst2 : ∀ y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) = st := by
        intro y; simp [st2, wMask2, mMask2, st, wM, mM]
      rcases htri with ⟨hst1_eq, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_pairFn, evalPV1Pure_zero,
          evalPV1Pure_comp, hEnv1, hin_def, evalPV1Pure_maxFn] at hL ⊢
        have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn ρ) ≠ 0 := by intro hz; simp [hz] at hL
        have hS1K : evalPV1Pure S₁.leafKind (consEnv inn ρ) ≠ 0 := by
          intro hz
          have hbr1 : evalPV1Pure isBridge (consEnv x ρ) ≠ 0 := by
            simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv1, hin_def, hS1L, hz]
          simp [hbr1] at hL
        obtain ⟨hwb1, hcex1⟩ := S₁.wit_ok ρ inn hin_le hS1L hS1K
        refine ⟨hWit0 ρ _ hwb1, fun y hy => ?_⟩
        obtain ⟨hle1, hpc1⟩ := hcex1 y (hCex0 ρ _ y hy)
        refine ⟨Nat.le_trans (Nat.le_trans hle1 (Nat.le_max_left _ _)) (Nat.le_max_left _ _), ?_⟩
        simp only [colSt1, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, hc1_2, evalPV1Pure_comp, hEnv2, hin_def]
        simp [hle1, hpc1]
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst1, hst2, hst_eq, ne_eq, not_true_eq_false, ite_false,
          hVal1, hin_def, hw_def, evalPV1Pure_maxFn] at hL hK ⊢
        by_cases hv : pi1CexBool ρ w ψ₁ = true ∧ inn ≤ evalPV1Pure S₂.nodeBound ρ
        · simp only [hv, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_pairFn,
            evalPV1Pure_onePV1, evalPV1Pure_comp, hEnv1, hin_def] at hL hK ⊢
          obtain ⟨hwb2, hcex2⟩ := S₂.wit_ok ρ inn hv.2 hL hK
          refine ⟨hWit1 ρ _ hwb2, fun y hy => ?_⟩
          obtain ⟨hle2C, hpc2⟩ := hcex2 y (hCex1 ρ _ y hy)
          refine ⟨Nat.le_trans (Nat.le_trans hle2C (Nat.le_max_right _ _)) (Nat.le_max_left _ _), ?_⟩
          simp only [colSt0, evalPV1Pure_iteFn, hVal2, hin_def, hw_def, hv, ite_true, ne_eq,
            Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
            evalPV1Pure_proj, consEnv_zero, hc2_2, evalPV1Pure_comp, hEnv2]
          simp [hle2C, hpc2]
        · simp only [hv, ite_false, ne_eq, not_true_eq_false, evalPV1Pure_zero]
          refine ⟨by simp [bitLen], fun y hy => ?_⟩
          have hy_le : y ≤ evalPV1Pure cAll ρ :=
            le_polyBoundFunc_loc (s2CexPoly φ) ρ (s2CexBool_bitLen_le φ ρ 0 y hy)
          refine ⟨Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
          simp only [colSt0, evalPV1Pure_iteFn, hVal2, hin_def, hw_def, hv, ite_false,
            ne_eq, not_true_eq_false, evalPV1Pure_onePV1]
          exact Nat.one_ne_zero }

/-- `Pi1Solver` for `.impl φ₁ φ₂` when `IsSigma0b φ₁ = true`: branches on `sigma0bFunc φ₁`. -/
def pi1SolverImpl0 {ctx : Nat} {φ₁ φ₂ : BussForm ctx}
    (h0 : IsSigma0b φ₁ = true) (S₂ : Pi1Solver φ₂) :
    Pi1Solver (.impl φ₁ φ₂) :=
  let cond1 : PV1Func false (ctx + 1) := .comp (sigma0bFunc φ₁) (fun i => .proj i.succ)
  let cond2 : PV1Func false (ctx + 2) := .comp (sigma0bFunc φ₁) (fun i => .proj i.succ.succ)
  { nodeBound := iteFn (sigma0bFunc φ₁) S₂.nodeBound (.zero ctx)
    colorBound := iteFn (sigma0bFunc φ₁) S₂.colorBound (.zero ctx)
    isLeaf := iteFn cond1 S₂.isLeaf (onePV1 (ctx + 1))
    next := iteFn cond1 S₂.next (.zero (ctx + 1))
    hasColor := iteFn cond2 S₂.hasColor (.zero (ctx + 2))
    leafKind := iteFn cond1 S₂.leafKind (onePV1 (ctx + 1))
    cexCol := S₂.cexCol
    leafWit := iteFn cond1 (pairFn (onePV1 (ctx + 1)) S₂.leafWit)
      (pairFn (.zero (ctx + 1)) (.zero (ctx + 1)))
    step_dec := fun ρ x hx hL => by
      simp only [evalPV1Pure_iteFn, cond1, evalPV1Pure_comp_shift1, evalPV1Pure_sigma0bFunc φ₁ h0] at hx hL ⊢
      cases hs : evalSigma0b ρ φ₁ with
      | true =>
          simp only [hs, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hx hL ⊢
          exact S₂.step_dec ρ x hx hL
      | false => simp [hs] at hL
    col_mono := fun ρ x y hx hL hC => by
      simp only [evalPV1Pure_iteFn, cond1, cond2, evalPV1Pure_comp_shift1, evalPV1Pure_comp_shift2,
        evalPV1Pure_sigma0bFunc φ₁ h0] at hx hL hC ⊢
      cases hs : evalSigma0b ρ φ₁ with
      | true =>
          simp only [hs, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hx hL hC ⊢
          exact S₂.col_mono ρ x y hx hL hC
      | false => simp [hs] at hL
    root_empty := fun ρ y hy => by
      simp only [evalPV1Pure_iteFn, cond2, evalPV1Pure_comp_shift2, evalPV1Pure_sigma0bFunc φ₁ h0] at hy ⊢
      cases hs : evalSigma0b ρ φ₁ with
      | true =>
          simp only [hs, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hy ⊢
          exact S₂.root_empty ρ y hy
      | false => simp [hs]
    cex_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_iteFn, cond1, evalPV1Pure_comp_shift1, evalPV1Pure_sigma0bFunc φ₁ h0] at hx hL hK
      cases hs : evalSigma0b ρ φ₁ with
      | true =>
          simp only [hs, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hx hL hK
          simp only [pi1CexBool, h0, ite_true, hs, Bool.true_and]
          exact S₂.cex_ok ρ x hx hL hK
      | false => simp [hs] at hK
    wit_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_iteFn, cond1, cond2, evalPV1Pure_comp_shift1, evalPV1Pure_comp_shift2,
        evalPV1Pure_sigma0bFunc φ₁ h0] at hx hL hK ⊢
      cases hs : evalSigma0b ρ φ₁ with
      | true =>
          simp only [hs, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_pairFn,
            evalPV1Pure_onePV1] at hx hL hK ⊢
          obtain ⟨hwb, hcex⟩ := S₂.wit_ok ρ x hx hL hK
          refine ⟨bitLen_pairNat_le_pairPoly (by simp [bitLen])
            (Nat.le_trans hwb (PolyBound.le_eval_max_right _ _ _)), fun y hy => ?_⟩
          simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero, ite_false] at hy
          exact hcex y hy
      | false =>
          simp only [hs, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
            evalPV1Pure_pairFn, evalPV1Pure_zero]
          refine ⟨bitLen_pairNat_le_pairPoly (by simp [bitLen]) (by simp [bitLen]), fun y hy => ?_⟩
          simp [s2CexBool, fstNat_pairNat, h0, hs] at hy }

/-! ### Prefix-Array Fit & Quantifier Helpers for `.exSharp` / `.allSharp` -/

/-- Exact bit-length identity `bitLen (allOnes t / 2 ^ (|t| + 1 - j)) = j` for `j ≤ |t| + 1`. -/
theorem bitLen_allOnes_shr_exact (t j : Nat) (hj : j ≤ bitLen t + 1) :
    bitLen (evalPV1Pure allOnesFunc (fun _ => t) / 2 ^ (bitLen t + 1 - j)) = j := by
  cases j with
  | zero =>
      rw [evalPV1Pure_allOnesFunc, Nat.sub_zero]
      have hlt : 2 ^ (bitLen t + 1) - 1 < 2 ^ (bitLen t + 1) := by
        have := Nat.two_pow_pos (bitLen t + 1); omega
      rw [Nat.div_eq_of_lt hlt, bitLen_zero]
  | succ k =>
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · have h0 : bitLen t + 1 - (k + 1) = 0 := by omega
        rw [h0, Nat.pow_zero, Nat.div_one, evalPV1Pure_allOnesFunc]
        have hlt2 : 2 ^ (bitLen t + 1) - 1 < 2 ^ (bitLen t + 1) := by
          have := Nat.two_pow_pos (bitLen t + 1); omega
        have hge2 : 2 ^ bitLen t ≤ 2 ^ (bitLen t + 1) - 1 := by
          rw [Nat.pow_succ]; have := Nat.two_pow_pos (bitLen t); omega
        have hle1 : bitLen (2 ^ (bitLen t + 1) - 1) ≤ bitLen t + 1 :=
          bitLen_le_iff_lt_two_pow.mpr hlt2
        have hge1 : bitLen t + 1 ≤ bitLen (2 ^ (bitLen t + 1) - 1) := by
          have hp := Nat.lt_of_le_of_lt hge2 (lt_two_pow_bitLen (2 ^ (bitLen t + 1) - 1))
          have hl := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hp
          omega
        omega
      · have h1 := bitLen_allOnes_shr t (k + 2) (by omega) (by omega)
        have hsub : bitLen t + 2 - (k + 2) = bitLen t + 1 - (k + 1) := by omega
        rw [hsub] at h1
        omega

/-- Bit-length bound for `padAppendNat`: appending one `|wm|`-bit entry adds at most `|wm|` bits. -/
theorem bitLen_padAppendNat_le (wm arr val : Nat) :
    bitLen (padAppendNat wm arr val) ≤ bitLen arr + bitLen wm := by
  apply bitLen_le_iff_lt_two_pow.mpr
  unfold padAppendNat; dsimp only
  have ha : arr < 2 ^ bitLen arr := lt_two_pow_bitLen arr
  have hv : val % 2 ^ bitLen wm < 2 ^ bitLen wm := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1 : (arr + 1) * 2 ^ bitLen wm ≤ 2 ^ bitLen arr * 2 ^ bitLen wm :=
    Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
  omega

/-- Pure `PV₁` smash-based prefix-array width checker `arrFitFn wm t j arr`: checks
`arr < smash (allOnes t / 2 ^ (|t| + 1 - j)) wm`, i.e., `bitLen arr ≤ j * bitLen wm`! -/
def arrFitFn {k : Nat} (wm t j arr : PV1Func false k) : PV1Func false k :=
  let sh := subFn (addFn (bitLenFn t) (onePV1 k)) j
  let maskJ := .comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t)) sh)
  ltBFn arr (.comp .smash (vec2 maskJ wm))

/-- Exact specification of `arrFitFn` whenever `j ≤ |t| + 1`. -/
theorem evalPV1Pure_arrFitFn {k : Nat} (wm t j arr : PV1Func false k) (xs : Fin k → Nat)
    (hj : evalPV1Pure j xs ≤ bitLen (evalPV1Pure t xs) + 1) :
    evalPV1Pure (arrFitFn wm t j arr) xs =
      if bitLen (evalPV1Pure arr xs) ≤ evalPV1Pure j xs * bitLen (evalPV1Pure wm xs)
      then 1 else 0 := by
  dsimp only [arrFitFn]
  rw [evalPV1Pure_ltBFn, evalPV1Pure_comp, evalPV1Pure_smash]
  have h0 : evalPV1Pure (vec2 (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
      (subFn (addFn (bitLenFn t) (onePV1 k)) j))) wm 0) xs =
      evalPV1Pure allOnesFunc (fun _ => evalPV1Pure t xs) /
        2 ^ (bitLen (evalPV1Pure t xs) + 1 - evalPV1Pure j xs) := by
    change evalPV1Pure (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
      (subFn (addFn (bitLenFn t) (onePV1 k)) j))) xs = _
    rw [evalPV1Pure_shrFn, evalPV1Pure_comp, evalPV1Pure_subFn, evalPV1Pure_addFn,
      evalPV1Pure_bitLenFn, evalPV1Pure_onePV1]
  have h1 : evalPV1Pure (vec2 (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
      (subFn (addFn (bitLenFn t) (onePV1 k)) j))) wm 1) xs = evalPV1Pure wm xs := rfl
  rw [h0, h1]
  unfold smash
  rw [bitLen_allOnes_shr_exact (evalPV1Pure t xs) (evalPV1Pure j xs) hj]
  by_cases h : bitLen (evalPV1Pure arr xs) ≤ evalPV1Pure j xs * bitLen (evalPV1Pure wm xs)
  · have hlt := bitLen_le_iff_lt_two_pow.mp h; simp [h, hlt]
  · have hnlt : ¬ (evalPV1Pure arr xs < 2 ^ (evalPV1Pure j xs * bitLen (evalPV1Pure wm xs))) :=
      fun hlt => h (bitLen_le_iff_lt_two_pow.mpr hlt)
    simp [h, hnlt]

/-- Evaluation congruence for `arrFitFn`: depends only on the evaluated arguments `(wm, t, j, arr)`. -/
theorem evalPV1Pure_arrFitFn_congr {k₁ k₂ : Nat}
    {wm₁ t₁ j₁ arr₁ : PV1Func false k₁} {wm₂ t₂ j₂ arr₂ : PV1Func false k₂}
    {xs₁ : Fin k₁ → Nat} {xs₂ : Fin k₂ → Nat}
    (hwm : evalPV1Pure wm₁ xs₁ = evalPV1Pure wm₂ xs₂)
    (ht : evalPV1Pure t₁ xs₁ = evalPV1Pure t₂ xs₂)
    (hj : evalPV1Pure j₁ xs₁ = evalPV1Pure j₂ xs₂)
    (harr : evalPV1Pure arr₁ xs₁ = evalPV1Pure arr₂ xs₂) :
    evalPV1Pure (arrFitFn wm₁ t₁ j₁ arr₁) xs₁ = evalPV1Pure (arrFitFn wm₂ t₂ j₂ arr₂) xs₂ := by
  dsimp only [arrFitFn]
  rw [evalPV1Pure_ltBFn, evalPV1Pure_ltBFn, evalPV1Pure_comp, evalPV1Pure_comp,
    evalPV1Pure_smash, evalPV1Pure_smash]
  have h1 : ∀ {k : Nat} (wm t j : PV1Func false k) (xs : Fin k → Nat),
      evalPV1Pure (vec2 (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
        (subFn (addFn (bitLenFn t) (onePV1 k)) j))) wm 0) xs =
      evalPV1Pure allOnesFunc (fun _ => evalPV1Pure t xs) /
        2 ^ (bitLen (evalPV1Pure t xs) + 1 - evalPV1Pure j xs) := by
    intro k wm t j xs
    change evalPV1Pure (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
      (subFn (addFn (bitLenFn t) (onePV1 k)) j))) xs = _
    rw [evalPV1Pure_shrFn, evalPV1Pure_comp, evalPV1Pure_subFn, evalPV1Pure_addFn,
      evalPV1Pure_bitLenFn, evalPV1Pure_onePV1]
  have h2 : ∀ {k : Nat} (wm t j : PV1Func false k) (xs : Fin k → Nat),
      evalPV1Pure (vec2 (.comp shrFunc (vec2 (.comp allOnesFunc (fun _ => t))
        (subFn (addFn (bitLenFn t) (onePV1 k)) j))) wm 1) xs = evalPV1Pure wm xs :=
    fun _ _ _ _ => rfl
  rw [h1, h1, h2, h2, hwm, ht, hj, harr]

private theorem evalLRN_andBool_spec (P : Nat → Bool) {base : Nat} {step : Nat → Nat → Nat}
    (hbase : base = if P 0 then 1 else 0)
    (hstep : ∀ m prev, step (m + 1) prev =
      if prev ≠ 0 ∧ (if P (bitLen (m + 1)) then 1 else 0) ≠ 0 then 1 else 0) :
    ∀ x : Nat, evalLRN base step step (fun _ => 1) x =
      if (List.range (bitLen x + 1)).all P then 1 else 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalLRN, bitLen_zero, hbase]; simp
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          rw [evalLRN, ite_self, hstep, ih ((m + 1) / 2) (by omega), hbl]
          rw [@List.range_succ (bitLen ((m + 1) / 2) + 1), List.all_append, List.all_cons,
            List.all_nil, Bool.and_true]
          cases h1 : (List.range (bitLen ((m + 1) / 2) + 1)).all P <;>
            cases h2 : P (bitLen ((m + 1) / 2) + 1) <;>
            simp [h1, h2]

private theorem evalLRN_orBool_spec (P : Nat → Bool) {base : Nat} {step : Nat → Nat → Nat}
    (hbase : base = if P 0 then 1 else 0)
    (hstep : ∀ m prev, step (m + 1) prev =
      if prev ≠ 0 ∨ (if P (bitLen (m + 1)) then 1 else 0) ≠ 0 then 1 else 0) :
    ∀ x : Nat, evalLRN base step step (fun _ => 1) x =
      if (List.range (bitLen x + 1)).any P then 1 else 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalLRN, bitLen_zero, hbase]; simp
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          rw [evalLRN, ite_self, hstep, ih ((m + 1) / 2) (by omega), hbl]
          rw [@List.range_succ (bitLen ((m + 1) / 2) + 1), List.any_append, List.any_cons,
            List.any_nil, Bool.or_false]
          cases h1 : (List.range (bitLen ((m + 1) / 2) + 1)).any P <;>
            cases h2 : P (bitLen ((m + 1) / 2) + 1) <;>
            simp [h1, h2]

private theorem list_all_range_prefix (P : Nat → Bool) {j N : Nat} (hj : j ≤ N) :
    (List.range N).all (fun j' => if j' < j then P j' else true) = (List.range j).all P := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h a ha
    have := h a (by omega)
    simpa [ha] using this
  · intro h a _
    by_cases ha : a < j
    · simp [ha, h a ha]
    · simp [ha]

private theorem list_any_range_prefix (P : Nat → Bool) {j N : Nat} (hj : j ≤ N) :
    (List.range N).any (fun j' => if j' < j then P j' else false) = (List.range j).any P := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, ha⟩
    by_cases hlt : a < j
    · simp only [hlt, ite_true] at ha; exact ⟨a, hlt, ha⟩
    · simp [hlt] at ha
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, by omega, by simp [ha, hp]⟩

/-- Pure `PV₁` prefix universal checker `allPrefixPi1Fn t wm φ₁ : PV1Func false (ctx + 2)` taking
`(j, arr, ρ)` and returning `1` iff `∀ j' < j, pi1CexBool (j' :: ρ) (seqPrefixGet wm arr j j') φ₁`. -/
def allPrefixPi1Fn {ctx : Nat} (t : PV1Term false ctx) (wm : PV1Func false ctx)
    (φ₁ : BussForm (ctx + 1)) : PV1Func false (ctx + 2) :=
  let wm2 : PV1Func false (ctx + 2) := .comp wm (fun i => .proj i.succ.succ)
  let t2 : PV1Func false (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let base : PV1Func false (ctx + 2) :=
    iteFn (ltBFn (.zero (ctx + 2)) (.proj 0))
      (.comp (pi1CexFn φ₁)
        (Fin.cases (seqPrefixGetFn wm2 t2 (.proj 1) (.proj 0) (.zero (ctx + 2)))
          (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ.succ))))
      (onePV1 (ctx + 2))
  let wm4 : PV1Func false (ctx + 4) := .comp wm (fun i => .proj i.succ.succ.succ.succ)
  let t4 : PV1Func false (ctx + 4) := .comp t.toFunc (fun i => .proj i.succ.succ.succ.succ)
  let jCur : PV1Func false (ctx + 4) := bitLenFn (.proj 0)
  let step : PV1Func false (ctx + 4) :=
    andBoolFn (.proj 1)
      (iteFn (ltBFn jCur (.proj 2))
        (.comp (pi1CexFn φ₁)
          (Fin.cases (seqPrefixGetFn wm4 t4 (.proj 3) (.proj 2) jCur)
            (Fin.cases jCur (fun i => .proj i.succ.succ.succ.succ))))
        (onePV1 (ctx + 4)))
  .comp (.lrn base step step (onePV1 (ctx + 3))) (Fin.cases t2 (fun i => .proj i))

/-- Specification of `allPrefixPi1Fn` whenever `j ≤ |t(ρ)| + 1`. -/
theorem evalPV1Pure_allPrefixPi1Fn {ctx : Nat} (t : PV1Term false ctx) (wm : PV1Func false ctx)
    (φ₁ : BussForm (ctx + 1)) (hpi : IsPi1b φ₁ = true) (ρ : Fin ctx → Nat)
    (j arr : Nat) (hj : j ≤ bitLen (evalTermPure ρ t) + 1) :
    evalPV1Pure (allPrefixPi1Fn t wm φ₁) (consEnv j (consEnv arr ρ)) =
      if (List.range j).all (fun j' =>
          pi1CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') φ₁)
      then 1 else 0 := by
  dsimp only [allPrefixPi1Fn]
  rw [evalPV1Pure_comp]
  have harg : (fun i => evalPV1Pure
      (Fin.cases (.comp t.toFunc (fun k => .proj k.succ.succ)) (fun k => .proj k) i)
      (consEnv j (consEnv arr ρ))) = consEnv (evalTermPure ρ t) (consEnv j (consEnv arr ρ)) := by
    funext i; cases i using Fin.cases with
    | zero => exact evalPV1Pure_termToFunc_loc t ρ
    | succ _ => rfl
  rw [harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
  let P : Nat → Bool := fun j' =>
    if j' < j then pi1CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') φ₁ else true
  rw [← list_all_range_prefix
    (fun j' => pi1CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') φ₁) hj]
  apply evalLRN_andBool_spec P
  · simp only [P, evalPV1Pure_iteFn, evalPV1Pure_ltBFn, evalPV1Pure_zero, evalPV1Pure_proj,
      consEnv_zero, evalPV1Pure_onePV1]
    by_cases h0 : 0 < j
    · simp only [h0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp]
      have harg0 : (fun i => evalPV1Pure
          (Fin.cases (seqPrefixGetFn (.comp wm (fun k => .proj k.succ.succ))
              (.comp t.toFunc (fun k => .proj k.succ.succ)) (.proj 1) (.proj 0) (.zero (ctx + 2)))
            (Fin.cases (.zero (ctx + 2)) (fun k => .proj k.succ.succ)) i)
          (consEnv j (consEnv arr ρ))) =
          consEnv (seqPrefixGet (evalPV1Pure wm ρ) arr j 0) (consEnv 0 ρ) := by
        funext i; cases i using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero]
            rw [evalPV1Pure_seqPrefixGetFn _ _ _ _ _ (consEnv j (consEnv arr ρ))
              (by simp; omega) (by simp [evalPV1Pure_termToFunc_loc]; exact hj)]
            simp
        | succ q => cases q using Fin.cases <;> rfl
      rw [harg0, evalPV1Pure_pi1CexFn φ₁ hpi]
    · simp [h0]
  · intro m prev
    simp only [P, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, evalPV1Pure_ltBFn, evalPV1Pure_bitLenFn,
      evalPV1Pure_proj, consEnv_zero, consEnv_one, consEnv_two, evalPV1Pure_onePV1]
    by_cases hlt : bitLen (m + 1) < j
    · simp only [hlt, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp]
      have hargm : (fun i => evalPV1Pure
          (Fin.cases (seqPrefixGetFn (.comp wm (fun k => .proj k.succ.succ.succ.succ))
              (.comp t.toFunc (fun k => .proj k.succ.succ.succ.succ))
              (.proj 3) (.proj 2) (bitLenFn (.proj 0)))
            (Fin.cases (bitLenFn (.proj 0)) (fun k => .proj k.succ.succ.succ.succ)) i)
          (consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ))))) =
          consEnv (seqPrefixGet (evalPV1Pure wm ρ) arr j (bitLen (m + 1)))
            (consEnv (bitLen (m + 1)) ρ) := by
        funext i; cases i using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero]
            have hwm4 : evalPV1Pure (.comp wm (fun k => .proj k.succ.succ.succ.succ))
                (consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ)))) = evalPV1Pure wm ρ := rfl
            have ht4 : evalPV1Pure (.comp t.toFunc (fun k => .proj k.succ.succ.succ.succ))
                (consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ)))) = evalTermPure ρ t :=
              evalPV1Pure_termToFunc_loc t ρ
            have h3 : consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ))) 3 = arr := rfl
            rw [evalPV1Pure_seqPrefixGetFn _ _ _ _ _
              (consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ))))
              (by simp; omega) (by simp [ht4]; exact hj)]
            simp [hwm4, h3]
        | succ q => cases q using Fin.cases with
          | zero =>
              change evalPV1Pure (bitLenFn (.proj 0))
                (consEnv (m + 1) (consEnv prev (consEnv j (consEnv arr ρ)))) = bitLen (m + 1)
              simp
          | succ _ => rfl
      rw [hargm, evalPV1Pure_pi1CexFn φ₁ hpi]
    · simp [hlt]

/-- Pure `PV₁` prefix existential counterexample checker `anyPrefixS2CexFn t wm φ₁ : PV1Func false (ctx + 3)`
taking `(y, j, arr, ρ)` and returning `1` iff
`∃ j' < j, s2CexBool (j' :: ρ) (seqPrefixGet wm arr j j') y φ₁ = true`. -/
def anyPrefixS2CexFn {ctx : Nat} (t : PV1Term false ctx) (wm : PV1Func false ctx)
    (φ₁ : BussForm (ctx + 1)) : PV1Func false (ctx + 3) :=
  let wm3 : PV1Func false (ctx + 3) := .comp wm (fun i => .proj i.succ.succ.succ)
  let t3 : PV1Func false (ctx + 3) := .comp t.toFunc (fun i => .proj i.succ.succ.succ)
  let base : PV1Func false (ctx + 3) :=
    iteFn (ltBFn (.zero (ctx + 3)) (.proj 1))
      (.comp (s2CexFn φ₁)
        (Fin.cases (.proj 0)
          (Fin.cases (seqPrefixGetFn wm3 t3 (.proj 2) (.proj 1) (.zero (ctx + 3)))
            (Fin.cases (.zero (ctx + 3)) (fun i => .proj i.succ.succ.succ)))))
      (.zero (ctx + 3))
  let wm5 : PV1Func false (ctx + 5) := .comp wm (fun i => .proj i.succ.succ.succ.succ.succ)
  let t5 : PV1Func false (ctx + 5) := .comp t.toFunc (fun i => .proj i.succ.succ.succ.succ.succ)
  let jCur : PV1Func false (ctx + 5) := bitLenFn (.proj 0)
  let step : PV1Func false (ctx + 5) :=
    orBoolFn (.proj 1)
      (iteFn (ltBFn jCur (.proj 3))
        (.comp (s2CexFn φ₁)
          (Fin.cases (.proj 2)
            (Fin.cases (seqPrefixGetFn wm5 t5 (.proj 4) (.proj 3) jCur)
              (Fin.cases jCur (fun i => .proj i.succ.succ.succ.succ.succ)))))
        (.zero (ctx + 5)))
  .comp (.lrn base step step (onePV1 (ctx + 4))) (Fin.cases t3 (fun i => .proj i))

/-- Specification of `anyPrefixS2CexFn` whenever `j ≤ |t(ρ)| + 1`. -/
theorem evalPV1Pure_anyPrefixS2CexFn {ctx : Nat} (t : PV1Term false ctx) (wm : PV1Func false ctx)
    (φ₁ : BussForm (ctx + 1)) (h2 : IsSigma2b φ₁ = true) (ρ : Fin ctx → Nat)
    (y j arr : Nat) (hj : j ≤ bitLen (evalTermPure ρ t) + 1) :
    evalPV1Pure (anyPrefixS2CexFn t wm φ₁) (consEnv y (consEnv j (consEnv arr ρ))) =
      if (List.range j).any (fun j' =>
          s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ₁)
      then 1 else 0 := by
  dsimp only [anyPrefixS2CexFn]
  rw [evalPV1Pure_comp]
  have harg : (fun i => evalPV1Pure
      (Fin.cases (.comp t.toFunc (fun k => .proj k.succ.succ.succ)) (fun k => .proj k) i)
      (consEnv y (consEnv j (consEnv arr ρ)))) =
      consEnv (evalTermPure ρ t) (consEnv y (consEnv j (consEnv arr ρ))) := by
    funext i; cases i using Fin.cases with
    | zero => exact evalPV1Pure_termToFunc_loc t ρ
    | succ _ => rfl
  rw [harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
  let P : Nat → Bool := fun j' =>
    if j' < j then s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ₁ else false
  rw [← list_any_range_prefix
    (fun j' => s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ₁) hj]
  apply evalLRN_orBool_spec P
  · simp only [P, evalPV1Pure_iteFn, evalPV1Pure_ltBFn, evalPV1Pure_zero, evalPV1Pure_proj,
      consEnv_zero, consEnv_one]
    by_cases h0 : 0 < j
    · simp only [h0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp]
      have harg0 : (fun i => evalPV1Pure
          (Fin.cases (.proj 0)
            (Fin.cases (seqPrefixGetFn (.comp wm (fun k => .proj k.succ.succ.succ))
                (.comp t.toFunc (fun k => .proj k.succ.succ.succ))
                (.proj 2) (.proj 1) (.zero (ctx + 3)))
              (Fin.cases (.zero (ctx + 3)) (fun k => .proj k.succ.succ.succ))) i)
          (consEnv y (consEnv j (consEnv arr ρ)))) =
          consEnv y (consEnv (seqPrefixGet (evalPV1Pure wm ρ) arr j 0) (consEnv 0 ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero =>
              have hwm3 : evalPV1Pure (.comp wm (fun k => .proj k.succ.succ.succ))
                  (consEnv y (consEnv j (consEnv arr ρ))) = evalPV1Pure wm ρ := rfl
              have ht3 : evalPV1Pure (.comp t.toFunc (fun k => .proj k.succ.succ.succ))
                  (consEnv y (consEnv j (consEnv arr ρ))) = evalTermPure ρ t :=
                evalPV1Pure_termToFunc_loc t ρ
              change evalPV1Pure (seqPrefixGetFn _ _ (.proj 2) (.proj 1) (.zero (ctx + 3)))
                (consEnv y (consEnv j (consEnv arr ρ))) = _
              rw [evalPV1Pure_seqPrefixGetFn _ _ _ _ _ (consEnv y (consEnv j (consEnv arr ρ)))
                (by simp; omega) (by simp [ht3]; exact hj)]
              simp [hwm3]
          | succ r => cases r using Fin.cases <;> rfl
      rw [harg0, evalPV1Pure_s2CexFn φ₁ h2]
    · simp [h0]
  · intro m prev
    simp only [P, evalPV1Pure_orBoolFn, evalPV1Pure_iteFn, evalPV1Pure_ltBFn, evalPV1Pure_bitLenFn,
      evalPV1Pure_proj, consEnv_zero, consEnv_one, consEnv_two]
    have h3 : consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ)))) 3 = j := rfl
    have h4 : consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ)))) 4 = arr := rfl
    simp only [h3]
    by_cases hlt : bitLen (m + 1) < j
    · simp only [hlt, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp]
      have hargm : (fun i => evalPV1Pure
          (Fin.cases (.proj 2)
            (Fin.cases (seqPrefixGetFn (.comp wm (fun k => .proj k.succ.succ.succ.succ.succ))
                (.comp t.toFunc (fun k => .proj k.succ.succ.succ.succ.succ))
                (.proj 4) (.proj 3) (bitLenFn (.proj 0)))
              (Fin.cases (bitLenFn (.proj 0)) (fun k => .proj k.succ.succ.succ.succ.succ))) i)
          (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ)))))) =
          consEnv y (consEnv (seqPrefixGet (evalPV1Pure wm ρ) arr j (bitLen (m + 1)))
            (consEnv (bitLen (m + 1)) ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero =>
              have hwm5 : evalPV1Pure (.comp wm (fun k => .proj k.succ.succ.succ.succ.succ))
                  (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ))))) =
                  evalPV1Pure wm ρ := rfl
              have ht5 : evalPV1Pure (.comp t.toFunc (fun k => .proj k.succ.succ.succ.succ.succ))
                  (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ))))) =
                  evalTermPure ρ t := evalPV1Pure_termToFunc_loc t ρ
              change evalPV1Pure (seqPrefixGetFn _ _ (.proj 4) (.proj 3) (bitLenFn (.proj 0)))
                (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ))))) = _
              rw [evalPV1Pure_seqPrefixGetFn _ _ _ _ _
                (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ)))))
                (by simp [h3]; omega) (by simp [h3, ht5]; exact hj)]
              simp [hwm5, h3, h4]
          | succ r => cases r using Fin.cases with
            | zero =>
                change evalPV1Pure (bitLenFn (.proj 0))
                  (consEnv (m + 1) (consEnv prev (consEnv y (consEnv j (consEnv arr ρ))))) =
                  bitLen (m + 1)
                simp
            | succ _ => rfl
      rw [hargm, evalPV1Pure_s2CexFn φ₁ h2]
    · simp [hlt]

/-- Every `Σ₀ᵇ` formula is `Π₁ᵇ`. -/
theorem isPi1b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx} (h : IsSigma0b φ = true) :
    IsPi1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg ψ _ => exact isSigma1b_of_isSigma0b h
  | conj ψ₁ ψ₂ ih1 ih2 | disj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsPi1b, ih1 h.1, ih2 h.2, Bool.and_self]
  | impl ψ₁ ψ₂ _ ih2 =>
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsPi1b, isSigma1b_of_isSigma0b h.1, ih2 h.2, Bool.and_self]
  | allB _ _ _ | exB _ _ _ => cases h
  | allSharp _ _ ih | exSharp _ _ ih => exact ih h

/-- Every `Π₁ᵇ` formula is `Σ₂ᵇ`. -/
theorem isSigma2b_of_isPi1b {ctx : Nat} {φ : BussForm ctx} (h : IsPi1b φ = true) :
    IsSigma2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg ψ _ =>
      simp only [IsPi1b] at h
      simp only [IsSigma2b, IsLowerKb, IsSigma1bOrPi1b, h, Bool.true_or]
  | conj ψ₁ ψ₂ ih1 ih2 | disj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, ih1 h.1, ih2 h.2, Bool.and_self]
  | impl ψ₁ ψ₂ _ ih2 =>
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, IsLowerKb, IsSigma1bOrPi1b, h.1, Bool.true_or, ih2 h.2, Bool.and_self]
  | allB _ _ _ =>
      simp only [IsPi1b] at h
      simp only [IsSigma2b, h]
  | exB _ _ _ => cases h
  | allSharp _ _ ih | exSharp _ _ ih => exact ih h

/-- Every formula that is simultaneously `Σ₁ᵇ` and `Π₁ᵇ` is `Σ₀ᵇ`. -/
theorem isSigma0b_of_isSigma1b_and_isPi1b {ctx : Nat} {φ : BussForm ctx}
    (h1 : IsSigma1b φ = true) (hp : IsPi1b φ = true) : IsSigma0b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg _ _ => exact h1
  | conj ψ₁ ψ₂ ih1 ih2 | disj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma1b, IsPi1b, Bool.and_eq_true] at h1 hp
      simp only [IsSigma0b, ih1 h1.1 hp.1, ih2 h1.2 hp.2, Bool.and_self]
  | impl ψ₁ ψ₂ _ ih2 =>
      simp only [IsSigma1b, IsPi1b, Bool.and_eq_true] at h1 hp
      simp only [IsSigma0b, h1.1, ih2 h1.2 hp.2, Bool.and_self]
  | allB _ _ _ => cases h1
  | exB _ _ _ => cases hp
  | allSharp _ _ ih | exSharp _ _ ih => exact ih h1 hp

/-- Sharp existential `Pi1Solver` combinator (`|t| + 1`-stage `lexPackNat` accumulating canonical
`Π₁ᵇ` counterexamples `y₀..y_{j-1}` via `padAppendPV1Func` and checking `arrFitFn ∧ allPrefixPi1Fn`). -/
def pi1SolverExSharp {ctx : Nat} (t : PV1Term false ctx) {φ₁ : BussForm (ctx + 1)}
    (hpi : IsPi1b φ₁ = true) (S₁ : Pi1Solver φ₁) : Pi1Solver (.exSharp t φ₁) :=
  let envP : PolyBound := (lenPoly t.toFunc).max PolyBound.id
  let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx ((pi1CexPoly φ₁).comp envP)
  let arrPoly : PolyBound := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul (lenPoly wm)
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx arrPoly
  let mMask : PV1Func false ctx := polyBoundFunc (b := false) ctx ((lenPoly S₁.nodeBound).comp envP)
  let c1Max : PV1Func false ctx := polyBoundFunc (b := false) ctx ((lenPoly S₁.colorBound).comp envP)
  let cAll : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2CexPoly (.exSharp t φ₁))
  let topSt : PV1Func false ctx := addFn (bitLenFn t.toFunc) (onePV1 ctx)
  let rootIn : PV1Func false ctx := .comp S₁.nodeBound (Fin.cases (.zero ctx) (fun i => .proj i))
  let wm1 : PV1Func false (ctx + 1) := .comp wm (fun i => .proj i.succ)
  let t1 : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) := .comp mMask (fun i => .proj i.succ)
  let topSt1 : PV1Func false (ctx + 1) := .comp topSt (fun i => .proj i.succ)
  let st1 : PV1Func false (ctx + 1) := lexStageFn wMask1 mMask1 (.proj 0)
  let arr1 : PV1Func false (ctx + 1) := lexWitFn wMask1 mMask1 (.proj 0)
  let in1 : PV1Func false (ctx + 1) := lexInnerFn mMask1 (.proj 0)
  let j1 : PV1Func false (ctx + 1) := subFn topSt1 st1
  let envJ1 : Fin (ctx + 1) → PV1Func false (ctx + 1) := Fin.cases j1 (fun i => .proj i.succ)
  let envS1 : Fin (ctx + 2) → PV1Func false (ctx + 1) := Fin.cases in1 envJ1
  let mJ1 : PV1Func false (ctx + 1) := .comp S₁.nodeBound envJ1
  let mNext1 : PV1Func false (ctx + 1) :=
    .comp S₁.nodeBound (Fin.cases (succFn j1) (fun i => .proj i.succ))
  let fit1 : PV1Func false (ctx + 1) := arrFitFn wm1 t1 j1 arr1
  let pre1 : PV1Func false (ctx + 1) :=
    .comp (allPrefixPi1Fn t wm φ₁) (Fin.cases j1 (Fin.cases arr1 (fun i => .proj i.succ)))
  let valid1 : PV1Func false (ctx + 1) :=
    andBoolFn fit1 (andBoolFn pre1 (iteFn st1 (leBFn in1 mJ1) (onePV1 (ctx + 1))))
  let isBridge : PV1Func false (ctx + 1) :=
    andBoolFn (.comp S₁.isLeaf envS1) (eqBFn (.comp S₁.leafKind envS1) (.zero (ctx + 1)))
  let wm2 : PV1Func false (ctx + 2) := .comp wm (fun i => .proj i.succ.succ)
  let t2 : PV1Func false (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask (fun i => .proj i.succ.succ)
  let topSt2 : PV1Func false (ctx + 2) := .comp topSt (fun i => .proj i.succ.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 1)
  let arr2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 1)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 1)
  let j2 : PV1Func false (ctx + 2) := subFn topSt2 st2
  let envJ2 : Fin (ctx + 1) → PV1Func false (ctx + 2) := Fin.cases j2 (fun i => .proj i.succ.succ)
  let envS2 : Fin (ctx + 3) → PV1Func false (ctx + 2) := Fin.cases (.proj 0) (Fin.cases in2 envJ2)
  let mJ2 : PV1Func false (ctx + 2) := .comp S₁.nodeBound envJ2
  let cJ2 : PV1Func false (ctx + 2) := .comp S₁.colorBound envJ2
  let fit2 : PV1Func false (ctx + 2) := arrFitFn wm2 t2 j2 arr2
  let pre2 : PV1Func false (ctx + 2) :=
    .comp (allPrefixPi1Fn t wm φ₁) (Fin.cases j2 (Fin.cases arr2 (fun i => .proj i.succ.succ)))
  let valid2 : PV1Func false (ctx + 2) :=
    andBoolFn fit2 (andBoolFn pre2 (iteFn st2 (leBFn in2 mJ2) (onePV1 (ctx + 2))))
  have hEnvJ_mb : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      maxBitLen (consEnv j ρ) ≤ envP.eval (maxBitLen ρ) := by
    intro ρ j hj
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    exact maxBitLen_cons_le_poly_loc ρ j (lenPoly t.toFunc)
      (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj) ht)
  have hM_bl : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      bitLen (evalPV1Pure S₁.nodeBound (consEnv j ρ)) ≤ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ j hj
    have h1 := pv1_poly_bitLen S₁.nodeBound (consEnv j ρ)
    have h2 := PolyBound.eval_mono (lenPoly S₁.nodeBound) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly S₁.nodeBound) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((lenPoly S₁.nodeBound).comp envP) ρ)
  have hC_le : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      evalPV1Pure S₁.colorBound (consEnv j ρ) ≤ evalPV1Pure c1Max ρ := by
    intro ρ j hj
    have h1 := pv1_poly_bitLen S₁.colorBound (consEnv j ρ)
    have h2 := PolyBound.eval_mono (lenPoly S₁.colorBound) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly S₁.colorBound) envP (maxBitLen ρ)
    exact le_polyBoundFunc_loc ((lenPoly S₁.colorBound).comp envP) ρ
      (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hY_bl : ∀ ρ j y, j ≤ bitLen (evalTermPure ρ t) → pi1CexBool (consEnv j ρ) y φ₁ = true →
      bitLen y ≤ bitLen (evalPV1Pure wm ρ) := by
    intro ρ j y hj hpy
    have h1 := pi1CexBool_bitLen_le φ₁ (consEnv j ρ) y hpy
    have h2 := PolyBound.eval_mono (pi1CexPoly φ₁) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (pi1CexPoly φ₁) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((pi1CexPoly φ₁).comp envP) ρ)
  have hArr_bl : ∀ ρ j arr, j ≤ bitLen (evalTermPure ρ t) + 1 →
      bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) → bitLen arr ≤ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ j arr hj hfit
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    have hL1 : bitLen (evalTermPure ρ t) + 1 ≤
        ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
      have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
      rw [PolyBound.eval_const] at ha; omega
    have hwm := pv1_poly_bitLen wm ρ
    have hm : j * bitLen (evalPV1Pure wm ρ) ≤ arrPoly.eval (maxBitLen ρ) := by
      dsimp only [arrPoly]; rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul (Nat.le_trans hj hL1) hwm
    exact Nat.le_trans (Nat.le_trans hfit hm) (polyBound_le_bitLen_loc arrPoly ρ)
  have hRootIn : ∀ ρ, evalPV1Pure rootIn ρ = evalPV1Pure S₁.nodeBound (consEnv 0 ρ) := by
    intro ρ; simp only [rootIn, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hTopSt : ∀ ρ, evalPV1Pure topSt ρ = bitLen (evalTermPure ρ t) + 1 := by
    intro ρ
    simp only [topSt, evalPV1Pure_addFn, evalPV1Pure_bitLenFn, evalPV1Pure_termToFunc_loc,
      evalPV1Pure_onePV1]
  have hSt1 : ∀ ρ x, evalPV1Pure st1 (consEnv x ρ) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [st1, wMask1, mMask1, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hArr1 : ∀ ρ x, evalPV1Pure arr1 (consEnv x ρ) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [arr1, wMask1, mMask1, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hIn1 : ∀ ρ x, evalPV1Pure in1 (consEnv x ρ) = x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ x
    simp only [in1, mMask1, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hJ1 : ∀ ρ x, evalPV1Pure j1 (consEnv x ρ) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [j1, topSt1, evalPV1Pure_subFn, evalPV1Pure_comp_shift1, hTopSt, hSt1]
  have hSt2 : ∀ ρ x y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hArr2 : ∀ ρ x y, evalPV1Pure arr2 (consEnv y (consEnv x ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [arr2, wMask2, mMask2, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hIn2 : ∀ ρ x y, evalPV1Pure in2 (consEnv y (consEnv x ρ)) =
      x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ x y
    simp only [in2, mMask2, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hJ2 : ∀ ρ x y, evalPV1Pure j2 (consEnv y (consEnv x ρ)) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [j2, topSt2, evalPV1Pure_subFn, evalPV1Pure_comp_shift2, hTopSt, hSt2]
  have hEnvJ1 : ∀ ρ x, (fun i => evalPV1Pure (envJ1 i) (consEnv x ρ)) =
      consEnv (bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => exact hJ1 ρ x
    | succ _ => rfl
  have hEnvS1 : ∀ ρ x, (fun i => evalPV1Pure (envS1 i) (consEnv x ρ)) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ))
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ) := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => exact hIn1 ρ x
    | succ q => exact congrFun (hEnvJ1 ρ x) q
  have hEnvJ2 : ∀ ρ x y, (fun i => evalPV1Pure (envJ2 i) (consEnv y (consEnv x ρ))) =
      consEnv (bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => exact hJ2 ρ x y
    | succ _ => rfl
  have hEnvS2 : ∀ ρ x y, (fun i => evalPV1Pure (envS2 i) (consEnv y (consEnv x ρ))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ))
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn2 ρ x y
      | succ r => exact congrFun (hEnvJ2 ρ x y) r
  have hVal1 : ∀ ρ x,
      let st := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)
      let arr := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)
      let inn := x % 2 ^ bitLen (evalPV1Pure mMask ρ)
      let j := bitLen (evalTermPure ρ t) + 1 - st
      st ≤ bitLen (evalTermPure ρ t) + 1 →
      (evalPV1Pure valid1 (consEnv x ρ) ≠ 0 ↔
        bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) ∧
        (List.range j).all (fun j' => pi1CexBool (consEnv j' ρ)
          (seqPrefixGet (evalPV1Pure wm ρ) arr j j') φ₁) = true ∧
        (st ≠ 0 → inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ))) := by
    intro ρ x st arr inn j hst_le
    have hj_le : j ≤ bitLen (evalTermPure ρ t) + 1 := Nat.sub_le _ _
    have hfit : evalPV1Pure fit1 (consEnv x ρ) =
        if bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) then 1 else 0 := by
      dsimp only [fit1]
      have ht1 : evalPV1Pure t1 (consEnv x ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc_loc t ρ
      have hj1 : evalPV1Pure j1 (consEnv x ρ) = j := hJ1 ρ x
      have ha1 : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hwm1 : evalPV1Pure wm1 (consEnv x ρ) = evalPV1Pure wm ρ := rfl
      rw [evalPV1Pure_arrFitFn wm1 t1 j1 arr1 (consEnv x ρ) (by rw [hj1, ht1]; exact hj_le),
        hj1, ha1, hwm1]
    have hpre : evalPV1Pure pre1 (consEnv x ρ) =
        if (List.range j).all (fun j' => pi1CexBool (consEnv j' ρ)
          (seqPrefixGet (evalPV1Pure wm ρ) arr j j') φ₁) then 1 else 0 := by
      simp only [pre1, evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure (Fin.cases j1 (Fin.cases arr1 (fun k => .proj k.succ)) i)
          (consEnv x ρ)) = consEnv j (consEnv arr ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact hJ1 ρ x
        | succ q => cases q using Fin.cases with
          | zero => exact hArr1 ρ x
          | succ _ => rfl
      rw [harg, evalPV1Pure_allPrefixPi1Fn t wm φ₁ hpi ρ j arr hj_le]
    have hst1_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
    have hin1_ev : evalPV1Pure in1 (consEnv x ρ) = inn := hIn1 ρ x
    have hmJ1_ev : evalPV1Pure mJ1 (consEnv x ρ) = evalPV1Pure S₁.nodeBound (consEnv j ρ) := by
      simp only [mJ1, evalPV1Pure_comp, hEnvJ1]; rfl
    have hite_ne : ∀ (p : Prop) [Decidable p], ((if p then (1 : Nat) else 0) ≠ 0) ↔ p := by
      intro p _; by_cases hp : p
      · simp only [hp, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
      · simp only [hp, ite_false, ne_eq, not_true_eq_false]
    have hst_iff : (if st ≠ 0 then
          if inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) then (1 : Nat) else 0
        else 1) ≠ 0 ↔ (st ≠ 0 → inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ)) := by
      by_cases hs : st = 0
      · simp only [hs, ne_eq, not_true_eq_false, ite_false, Nat.one_ne_zero, not_false_eq_true,
          true_iff]; intro h; exact False.elim h
      · simp only [ne_eq, hs, not_false_eq_true, ite_true, hite_ne]
        exact ⟨fun h _ => h, fun h => h trivial⟩
    simp only [valid1, evalPV1Pure_andBoolFn, hfit, hpre, evalPV1Pure_iteFn, hst1_ev,
      evalPV1Pure_leBFn, hin1_ev, hmJ1_ev, evalPV1Pure_onePV1, hite_ne, hst_iff]
  have hVal2 : ∀ ρ x y,
      evalPV1Pure valid2 (consEnv y (consEnv x ρ)) = evalPV1Pure valid1 (consEnv x ρ) := by
    intro ρ x y
    have hst : evalPV1Pure st2 (consEnv y (consEnv x ρ)) = evalPV1Pure st1 (consEnv x ρ) := by
      rw [hSt2, hSt1]
    have harr : evalPV1Pure arr2 (consEnv y (consEnv x ρ)) = evalPV1Pure arr1 (consEnv x ρ) := by
      rw [hArr2, hArr1]
    have hin : evalPV1Pure in2 (consEnv y (consEnv x ρ)) = evalPV1Pure in1 (consEnv x ρ) := by
      rw [hIn2, hIn1]
    have hj : evalPV1Pure j2 (consEnv y (consEnv x ρ)) = evalPV1Pure j1 (consEnv x ρ) := by
      rw [hJ2, hJ1]
    have hm : evalPV1Pure mJ2 (consEnv y (consEnv x ρ)) = evalPV1Pure mJ1 (consEnv x ρ) := by
      simp only [mJ2, mJ1, evalPV1Pure_comp, hEnvJ2, hEnvJ1]
    have hfit : evalPV1Pure fit2 (consEnv y (consEnv x ρ)) = evalPV1Pure fit1 (consEnv x ρ) :=
      evalPV1Pure_arrFitFn_congr
        (by rw [evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1])
        (by rw [evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]) hj harr
    have hpre : evalPV1Pure pre2 (consEnv y (consEnv x ρ)) = evalPV1Pure pre1 (consEnv x ρ) := by
      simp only [pre2, pre1, evalPV1Pure_comp]
      congr 1; funext i; cases i using Fin.cases with
      | zero => exact hj
      | succ q => cases q using Fin.cases with
        | zero => exact harr
        | succ _ => rfl
    simp only [valid2, valid1, evalPV1Pure_andBoolFn, hfit, hpre, evalPV1Pure_iteFn, hst,
      evalPV1Pure_leBFn, hin, hm, evalPV1Pure_onePV1]
  { nodeBound := lexPackFn wMask mMask topSt (.zero ctx) rootIn
    colorBound := maxFn c1Max cAll
    isLeaf := iteFn valid1
      (iteFn st1 (andBoolFn (.comp S₁.isLeaf envS1) (notBoolFn isBridge)) (onePV1 (ctx + 1)))
      (onePV1 (ctx + 1))
    next := iteFn isBridge
      (lexPackFn wMask1 mMask1 (predFn st1)
        (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.cexCol envS1)))
        (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
      (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))
    hasColor := iteFn valid2
      (iteFn st2 (andBoolFn (leBFn (.proj 0) cJ2) (.comp S₁.hasColor envS2)) (.zero (ctx + 2)))
      (onePV1 (ctx + 2))
    leafKind := iteFn valid1 (iteFn st1 (onePV1 (ctx + 1)) (.zero (ctx + 1))) (onePV1 (ctx + 1))
    cexCol := .comp canonSeqFunc (vec2 t1 (pairFn (pairFn wm1 t1) arr1))
    leafWit := iteFn valid1 (pairFn j1 (.comp S₁.leafWit envS1)) (.zero (ctx + 1))
    step_dec := fun ρ x hx hL => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hrepack : x = lexPackNat wM mM st arr inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_ne : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      obtain ⟨_, _, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
      have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
      simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true] at hL
      by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, evalPV1Pure_predFn, hst_ev]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_stage (by omega)
      · simp only [evalPV1Pure_iteFn, hbr, ite_false, evalPV1Pure_lexPackFn,
          evalPV1Pure_comp_shift1, hst_ev, harr_ev]
        have hbr0 : evalPV1Pure isBridge (consEnv x ρ) = 0 := by omega
        have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0 := by
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnvS1,
            hin_def, hj_def, hbr0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
          by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0
          · exact h
          · simp only [h, not_false_eq_true, ite_true] at hL; exact False.elim (Nat.one_ne_zero hL)
        have hdec := S₁.step_dec (consEnv j ρ) inn hin_le' hS1L0
        simp only [evalPV1Pure_comp, hEnvS1, hin_def, hj_def]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le') (hM_bl ρ j hj_le)) hdec
    col_mono := fun ρ x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hwm1_e : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1_e : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have harr_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = arr := rfl
      have hst_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have hst2_ev : ∀ z, evalPV1Pure st2 (consEnv y (consEnv z ρ)) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := fun z => hSt2 ρ z y
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hwm1 : evalPV1Pure wm1 (consEnv x ρ) = evalPV1Pure wm ρ := rfl
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_ne : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      obtain ⟨hfit_x, hpre_x, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
      simp only [harr_def, hst_def, hin_def, hj_def] at hfit_x hpre_x hin_le
      have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
      simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true] at hL
      by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
      · exfalso
        have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) ≠ 0 := by
          intro hz
          simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnvS1, hin_def, hj_def,
            hz, ne_eq, not_true_eq_false, false_and, ite_false] at hbr
        have hS1K0 : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) = 0 := by
          by_cases h : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) = 0
          · exact h
          · simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnvS1, hin_def, hj_def, h, ite_false, ne_eq, not_true_eq_false,
              and_false] at hbr
        let yJ := evalPV1Pure S₁.cexCol (consEnv inn (consEnv j ρ))
        have hyJ_pi : pi1CexBool (consEnv j ρ) yJ φ₁ = true := S₁.cex_ok (consEnv j ρ) inn hin_le' hS1L hS1K0
        have hyJ_bl : bitLen yJ ≤ bitLen (evalPV1Pure wm ρ) := hY_bl ρ j yJ hj_le hyJ_pi
        let arr' := padAppendNat (evalPV1Pure wm ρ) arr yJ
        have harr'_fit : bitLen arr' ≤ (j + 1) * bitLen (evalPV1Pure wm ρ) :=
          Nat.le_trans (bitLen_padAppendNat_le (evalPV1Pure wm ρ) arr yJ)
            (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right hfit_x _)
        have harr'_bl : bitLen arr' ≤ bitLen wM := hArr_bl ρ (j + 1) arr' (by omega) harr'_fit
        have hpre' : (List.range (j + 1)).all (fun j' =>
            pi1CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') φ₁) = true := by
          simp only [List.all_eq_true, List.mem_range] at hpre_x ⊢
          intro j' hj'
          rw [seqPrefixGet_padAppend hyJ_bl (Nat.lt_succ_iff.mp hj')]
          by_cases heq : j' = j
          · subst heq; simp only [ite_true]; exact hyJ_pi
          · simp only [heq, ite_false]; exact hpre_x j' (by omega)
        have hnxt_ev : evalPV1Pure (iteFn isBridge
            (lexPackFn wMask1 mMask1 (predFn st1)
              (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.cexCol envS1)))
              (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
            (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))) (consEnv x ρ) =
            lexPackNat wM mM (st - 1) arr' (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ)) := by
          simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
            evalPV1Pure_lexPackFn, hwm1_e, hmm1_e, evalPV1Pure_predFn, hst_ev,
            evalPV1Pure_padAppendFn, hwm1, harr_ev, evalPV1Pure_eqBFn, evalPV1Pure_onePV1,
            evalPV1Pure_zero]
          have hcex1 : evalPV1Pure (.comp S₁.cexCol envS1) (consEnv x ρ) = yJ := by
            simp only [evalPV1Pure_comp, hEnvS1, hin_def, hj_def]; rfl
          have hmN : evalPV1Pure mNext1 (consEnv x ρ) = evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ) := by
            simp only [mNext1, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_succFn, hJ1, hj_def]; rfl
            | succ _ => rfl
          rw [hcex1, hmN]
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]; rfl
          · simp only [hs1, ite_false, ne_eq, not_true_eq_false]; rfl
        rw [hnxt_ev] at hC
        have hin'_bl : bitLen (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ)) ≤ bitLen mM := by
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, bitLen_zero]; exact Nat.zero_le _
          · simp only [hs1, ite_false]; exact hM_bl ρ (j + 1) (by omega)
        obtain ⟨hu1, hu2, hu3⟩ :=
          lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st - 1) harr'_bl hin'_bl
        have hj'_eq : bitLen (evalTermPure ρ t) + 1 - (st - 1) = j + 1 := by omega
        have hv_nxt : evalPV1Pure valid1 (consEnv (lexPackNat wM mM (st - 1) arr'
            (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ))) ρ) ≠ 0 := by
          apply (hVal1 ρ _ (by rw [hmM, hwM, hu3]; omega)).mpr
          simp only [hmM, hwM, hu1, hu2, hu3, hj'_eq]
          refine ⟨harr'_fit, hpre', fun hne => ?_⟩
          have hs1 : st ≠ 1 := by omega
          simp only [hs1, ite_false]; exact Nat.le_refl _
        rw [evalPV1Pure_iteFn, hVal2] at hC
        simp only [ne_eq, hv_nxt, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst2_ev, hu3] at hC
        by_cases hs1 : st = 1
        · have hz : st - 1 = 0 := by omega
          simp only [hz, not_true_eq_false, ite_false, evalPV1Pure_zero] at hC
        · have hne : st - 1 ≠ 0 := by omega
          simp only [hne, not_false_eq_true, ite_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
            evalPV1Pure_proj, consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2] at hC
          simp only [hmM, hwM, hu1, hu3, hj'_eq] at hC
          simp only [hs1, ite_false] at hC
          by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv (j + 1) ρ)
          · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and,
              S₁.root_empty (consEnv (j + 1) ρ) y hlc, not_true_eq_false, ite_false] at hC
          · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
      · have hbr0 : evalPV1Pure isBridge (consEnv x ρ) = 0 := by omega
        have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0 := by
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnvS1,
            hin_def, hj_def, hbr0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
          by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0
          · exact h
          · simp only [h, not_false_eq_true, ite_true] at hL; exact False.elim (Nat.one_ne_zero hL)
        have hdec := S₁.step_dec (consEnv j ρ) inn hin_le' hS1L0
        have hnxt_ev : evalPV1Pure (iteFn isBridge
            (lexPackFn wMask1 mMask1 (predFn st1)
              (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.cexCol envS1)))
              (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
            (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))) (consEnv x ρ) =
            lexPackNat wM mM st arr (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) := by
          simp only [evalPV1Pure_iteFn, hbr, ite_false, evalPV1Pure_lexPackFn, hwm1_e, hmm1_e,
            hst_ev, harr_ev, evalPV1Pure_comp, hEnvS1, hin_def, hj_def]
        rw [hnxt_ev] at hC
        have harr_bl : bitLen arr ≤ bitLen wM := hArr_bl ρ j arr (by omega) hfit_x
        have hnxt_bl : bitLen (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le')) (hM_bl ρ j hj_le)
        obtain ⟨hu1, hu2, hu3⟩ :=
          lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st) harr_bl hnxt_bl
        have hv_nxt : evalPV1Pure valid1 (consEnv (lexPackNat wM mM st arr
            (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ)))) ρ) ≠ 0 := by
          apply (hVal1 ρ _ (by rw [hmM, hwM, hu3]; exact hst_le)).mpr
          simp only [hmM, hwM, hu1, hu2, hu3]
          exact ⟨hfit_x, hpre_x, fun _ => Nat.le_trans (Nat.le_of_lt hdec) hin_le'⟩
        simp only [evalPV1Pure_iteFn, hVal2, ne_eq, hv_nxt, hv1, not_false_eq_true, ite_true,
          hst2_ev, hu3, hst_ne] at hC ⊢
        have hst_x : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
        have hj_st : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
        simp only [hst_x, hst_ne, not_false_eq_true, ite_true, evalPV1Pure_andBoolFn,
          evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2] at hC ⊢
        simp only [hmM, hwM, hu1, hu3, hin_def, hin_m, hst_x, hj_st] at hC ⊢
        by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv j ρ)
        · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
          have hpn : evalPV1Pure S₁.hasColor (consEnv y (consEnv
              (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) (consEnv j ρ))) ≠ 0 := by
            intro hz; simp only [hz, not_true_eq_false, ite_false] at hC
          have hpm := S₁.col_mono (consEnv j ρ) inn y hin_le' hS1L0 hpn
          simp only [hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
        · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
    root_empty := fun ρ y _ => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn]
      obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM)
        (stage := bitLen (evalTermPure ρ t) + 1) (by rw [bitLen_zero]; exact Nat.zero_le _)
        (hM_bl ρ 0 (Nat.zero_le _))
      have hv_root : evalPV1Pure valid1 (consEnv (lexPackNat wM mM (bitLen (evalTermPure ρ t) + 1) 0
          (evalPV1Pure S₁.nodeBound (consEnv 0 ρ))) ρ) ≠ 0 := by
        apply (hVal1 ρ _ (by rw [hmM, hwM, hu3])).mpr
        simp only [hmM, hwM, hu1, hu2, hu3, Nat.sub_self, Nat.zero_mul, bitLen_zero, Nat.le_refl,
          List.range_zero, List.all_nil, true_and, implies_true]
      have hst_r : evalPV1Pure st2 (consEnv y (consEnv (lexPackNat wM mM
          (bitLen (evalTermPure ρ t) + 1) 0 (evalPV1Pure S₁.nodeBound (consEnv 0 ρ))) ρ)) =
          bitLen (evalTermPure ρ t) + 1 := by
        rw [hSt2, hmM, hwM]; exact hu3
      rw [evalPV1Pure_iteFn, hVal2]
      simp only [hmM, hwM, ne_eq, hv_root, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst_r,
        Nat.succ_ne_zero, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero,
        cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2]
      simp only [hmM, hwM, hu1, hu3, Nat.sub_self]
      by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv 0 ρ)
      · simp only [hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and,
          S₁.root_empty (consEnv 0 ρ) y hlc, not_true_eq_false, ite_false]
      · simp only [hlc, ite_false, not_true_eq_false, false_and]
    cex_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have harr_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = arr := rfl
      have hst_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = st := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hst0 : st = 0 := by
        by_cases h : st = 0
        · exact h
        · simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, h,
            evalPV1Pure_onePV1] at hK
          exact False.elim (Nat.one_ne_zero hK)
      obtain ⟨_, hpre_x, _⟩ := (hVal1 ρ x hst_le).mp hv1
      simp only [harr_def, hst_def, hst0, Nat.sub_zero, List.all_eq_true, List.mem_range] at hpre_x
      have hcex_ev : evalPV1Pure (.comp canonSeqFunc (vec2 t1 (pairFn (pairFn wm1 t1) arr1)))
          (consEnv x ρ) = canonSeqNat (evalTermPure ρ t)
            (pairNat (pairNat (evalPV1Pure wm ρ) (evalTermPure ρ t)) arr) := by
        rw [evalPV1Pure_comp]; simp only [canonSeqNat, vec2]
        congr 1; funext i; fin_cases i
        · exact evalPV1Pure_termToFunc_loc t ρ
        · change evalPV1Pure (pairFn (pairFn wm1 t1) arr1) (consEnv x ρ) = _
          simp only [evalPV1Pure_pairFn, harr_ev]
          have ht1 : evalPV1Pure t1 (consEnv x ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc_loc t ρ
          rw [ht1]; rfl
      rw [hcex_ev]
      simp only [pi1CexBool, canonSeqNat_idem, decide_true, Bool.true_and, List.all_eq_true,
        List.mem_range]
      intro j' hj'
      rw [seqGetNat_canonSeqNat (evalTermPure ρ t) _ j' (Nat.lt_succ_iff.mp hj'),
        ← seqPrefixGet_eq_seqGetNat (evalPV1Pure wm ρ) (evalTermPure ρ t) arr j']
      exact hpre_x j' hj'
    wit_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hst_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have hst2_ev : ∀ y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) = st := fun y => hSt2 ρ x y
      have hj1_ev : evalPV1Pure j1 (consEnv x ρ) = j := hJ1 ρ x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      by_cases hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0
      · have hst_ne : st ≠ 0 := by
          intro hz
          simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
            not_true_eq_false, ite_false, evalPV1Pure_zero] at hK
        have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
        obtain ⟨_, _, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
        have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_pairFn, hj1_ev,
          evalPV1Pure_comp, hEnvS1, hin_def, hj_def, evalPV1Pure_maxFn] at hL ⊢
        have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) ≠ 0 := by
          intro hz
          simp only [hz, not_true_eq_false, false_and, ite_false] at hL
        have hS1K : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) ≠ 0 := by
          intro hz
          have hbr1 : evalPV1Pure isBridge (consEnv x ρ) ≠ 0 := by
            simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnvS1, hin_def, hj_def, hS1L, hz, ne_eq, not_false_eq_true,
              ite_true, Nat.one_ne_zero, and_self]
          simp only [hbr1, not_false_eq_true, ite_true, not_true_eq_false, and_false,
            ite_false] at hL
        obtain ⟨hwb, hcex⟩ := S₁.wit_ok (consEnv j ρ) inn hin_le' hS1L hS1K
        refine ⟨?_, fun y hy => ?_⟩
        · have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
          have hj_bl : bitLen j ≤ ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
            have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
            rw [PolyBound.eval_const] at ha
            exact Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj_le) (by omega)
          have hwb' : bitLen (evalPV1Pure S₁.leafWit (consEnv inn (consEnv j ρ))) ≤
              ((s2WitPoly φ₁).comp envP).eval (maxBitLen ρ) :=
            Nat.le_trans hwb (Nat.le_trans (PolyBound.eval_mono _ (hEnvJ_mb ρ j hj_le))
              (PolyBound.le_eval_comp _ _ _))
          exact bitLen_pairNat_le_pairPoly hj_bl hwb'
        · simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, hj_le, ite_true] at hy
          obtain ⟨hlc, hpc⟩ := hcex y hy
          refine ⟨Nat.le_trans (Nat.le_trans hlc (hC_le ρ j hj_le)) (Nat.le_max_left _ _), ?_⟩
          rw [hVal2]
          simp only [ne_eq, hv1, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst2_ev, hst_ne,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ2,
            evalPV1Pure_comp, hEnvJ2, hEnvS2, hin_def, hj_def, hlc, hpc, Nat.one_ne_zero, and_self]
      · simp only [evalPV1Pure_iteFn, hv1, ite_false, evalPV1Pure_zero, evalPV1Pure_maxFn]
        refine ⟨by rw [bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
        have hy_le : y ≤ evalPV1Pure cAll ρ :=
          le_polyBoundFunc_loc (s2CexPoly (.exSharp t φ₁)) ρ
            (s2CexBool_bitLen_le (.exSharp t φ₁) ρ 0 y hy)
        refine ⟨Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
        rw [hVal2]
        simp only [hv1, ite_false, evalPV1Pure_onePV1, ne_eq, Nat.one_ne_zero, not_false_eq_true] }

/-- Sharp universal `Pi1Solver` combinator (`|t| + 1`-stage `lexPackNat` accumulating witnesses
`w₀..w_{j-1}` via `padAppendPV1Func` and unioning `anyPrefixS2CexFn` into colors). -/
def pi1SolverAllSharp {ctx : Nat} (t : PV1Term false ctx) {φ₁ : BussForm (ctx + 1)}
    (hpi : IsPi1b φ₁ = true) (S₁ : Pi1Solver φ₁) : Pi1Solver (.allSharp t φ₁) :=
  have h2φ : IsSigma2b φ₁ = true := isSigma2b_of_isPi1b hpi
  let envP : PolyBound := (lenPoly t.toFunc).max PolyBound.id
  let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx ((s2WitPoly φ₁).comp envP)
  let arrPoly : PolyBound := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul (lenPoly wm)
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx arrPoly
  let mMask : PV1Func false ctx := polyBoundFunc (b := false) ctx ((lenPoly S₁.nodeBound).comp envP)
  let c1Max : PV1Func false ctx := polyBoundFunc (b := false) ctx ((lenPoly S₁.colorBound).comp envP)
  let cAll : PV1Func false ctx := polyBoundFunc (b := false) ctx (s2CexPoly (.allSharp t φ₁))
  let topSt : PV1Func false ctx := addFn (bitLenFn t.toFunc) (onePV1 ctx)
  let rootIn : PV1Func false ctx := .comp S₁.nodeBound (Fin.cases (.zero ctx) (fun i => .proj i))
  let wm1 : PV1Func false (ctx + 1) := .comp wm (fun i => .proj i.succ)
  let t1 : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) := .comp mMask (fun i => .proj i.succ)
  let topSt1 : PV1Func false (ctx + 1) := .comp topSt (fun i => .proj i.succ)
  let st1 : PV1Func false (ctx + 1) := lexStageFn wMask1 mMask1 (.proj 0)
  let arr1 : PV1Func false (ctx + 1) := lexWitFn wMask1 mMask1 (.proj 0)
  let in1 : PV1Func false (ctx + 1) := lexInnerFn mMask1 (.proj 0)
  let j1 : PV1Func false (ctx + 1) := subFn topSt1 st1
  let envJ1 : Fin (ctx + 1) → PV1Func false (ctx + 1) := Fin.cases j1 (fun i => .proj i.succ)
  let envS1 : Fin (ctx + 2) → PV1Func false (ctx + 1) := Fin.cases in1 envJ1
  let mJ1 : PV1Func false (ctx + 1) := .comp S₁.nodeBound envJ1
  let mNext1 : PV1Func false (ctx + 1) :=
    .comp S₁.nodeBound (Fin.cases (succFn j1) (fun i => .proj i.succ))
  let fit1 : PV1Func false (ctx + 1) := arrFitFn wm1 t1 j1 arr1
  let valid1 : PV1Func false (ctx + 1) :=
    andBoolFn fit1 (iteFn st1 (leBFn in1 mJ1) (onePV1 (ctx + 1)))
  let isBridge : PV1Func false (ctx + 1) :=
    andBoolFn (.comp S₁.isLeaf envS1) (.comp S₁.leafKind envS1)
  let wm2 : PV1Func false (ctx + 2) := .comp wm (fun i => .proj i.succ.succ)
  let t2 : PV1Func false (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask (fun i => .proj i.succ.succ)
  let topSt2 : PV1Func false (ctx + 2) := .comp topSt (fun i => .proj i.succ.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 1)
  let arr2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 1)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 1)
  let j2 : PV1Func false (ctx + 2) := subFn topSt2 st2
  let envJ2 : Fin (ctx + 1) → PV1Func false (ctx + 2) := Fin.cases j2 (fun i => .proj i.succ.succ)
  let envS2 : Fin (ctx + 3) → PV1Func false (ctx + 2) := Fin.cases (.proj 0) (Fin.cases in2 envJ2)
  let mJ2 : PV1Func false (ctx + 2) := .comp S₁.nodeBound envJ2
  let cJ2 : PV1Func false (ctx + 2) := .comp S₁.colorBound envJ2
  let fit2 : PV1Func false (ctx + 2) := arrFitFn wm2 t2 j2 arr2
  let valid2 : PV1Func false (ctx + 2) :=
    andBoolFn fit2 (iteFn st2 (leBFn in2 mJ2) (onePV1 (ctx + 2)))
  let any2 : PV1Func false (ctx + 2) :=
    .comp (anyPrefixS2CexFn t wm φ₁)
      (Fin.cases (.proj 0) (Fin.cases j2 (Fin.cases arr2 (fun i => .proj i.succ.succ))))
  have hEnvJ_mb : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      maxBitLen (consEnv j ρ) ≤ envP.eval (maxBitLen ρ) := by
    intro ρ j hj
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    exact maxBitLen_cons_le_poly_loc ρ j (lenPoly t.toFunc)
      (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj) ht)
  have hM_bl : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      bitLen (evalPV1Pure S₁.nodeBound (consEnv j ρ)) ≤ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ j hj
    have h1 := pv1_poly_bitLen S₁.nodeBound (consEnv j ρ)
    have h2 := PolyBound.eval_mono (lenPoly S₁.nodeBound) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly S₁.nodeBound) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((lenPoly S₁.nodeBound).comp envP) ρ)
  have hC_le : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      evalPV1Pure S₁.colorBound (consEnv j ρ) ≤ evalPV1Pure c1Max ρ := by
    intro ρ j hj
    have h1 := pv1_poly_bitLen S₁.colorBound (consEnv j ρ)
    have h2 := PolyBound.eval_mono (lenPoly S₁.colorBound) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly S₁.colorBound) envP (maxBitLen ρ)
    exact le_polyBoundFunc_loc ((lenPoly S₁.colorBound).comp envP) ρ
      (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hW_bl : ∀ ρ j w, j ≤ bitLen (evalTermPure ρ t) →
      bitLen w ≤ (s2WitPoly φ₁).eval (maxBitLen (consEnv j ρ)) →
      bitLen w ≤ bitLen (evalPV1Pure wm ρ) := by
    intro ρ j w hj hw
    have h2 := PolyBound.eval_mono (s2WitPoly φ₁) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (s2WitPoly φ₁) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans hw h2) h3)
      (polyBound_le_bitLen_loc ((s2WitPoly φ₁).comp envP) ρ)
  have hArr_bl : ∀ ρ j arr, j ≤ bitLen (evalTermPure ρ t) + 1 →
      bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) → bitLen arr ≤ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ j arr hj hfit
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    have hL1 : bitLen (evalTermPure ρ t) + 1 ≤
        ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
      have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
      rw [PolyBound.eval_const] at ha; omega
    have hwm := pv1_poly_bitLen wm ρ
    have hm : j * bitLen (evalPV1Pure wm ρ) ≤ arrPoly.eval (maxBitLen ρ) := by
      dsimp only [arrPoly]; rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul (Nat.le_trans hj hL1) hwm
    exact Nat.le_trans (Nat.le_trans hfit hm) (polyBound_le_bitLen_loc arrPoly ρ)
  have hRootIn : ∀ ρ, evalPV1Pure rootIn ρ = evalPV1Pure S₁.nodeBound (consEnv 0 ρ) := by
    intro ρ; simp only [rootIn, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hTopSt : ∀ ρ, evalPV1Pure topSt ρ = bitLen (evalTermPure ρ t) + 1 := by
    intro ρ
    simp only [topSt, evalPV1Pure_addFn, evalPV1Pure_bitLenFn, evalPV1Pure_termToFunc_loc,
      evalPV1Pure_onePV1]
  have hSt1 : ∀ ρ x, evalPV1Pure st1 (consEnv x ρ) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [st1, wMask1, mMask1, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hArr1 : ∀ ρ x, evalPV1Pure arr1 (consEnv x ρ) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [arr1, wMask1, mMask1, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hIn1 : ∀ ρ x, evalPV1Pure in1 (consEnv x ρ) = x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ x
    simp only [in1, mMask1, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hJ1 : ∀ ρ x, evalPV1Pure j1 (consEnv x ρ) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x
    simp only [j1, topSt1, evalPV1Pure_subFn, evalPV1Pure_comp_shift1, hTopSt, hSt1]
  have hSt2 : ∀ ρ x y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hArr2 : ∀ ρ x y, evalPV1Pure arr2 (consEnv y (consEnv x ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [arr2, wMask2, mMask2, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hIn2 : ∀ ρ x y, evalPV1Pure in2 (consEnv y (consEnv x ρ)) =
      x % 2 ^ bitLen (evalPV1Pure mMask ρ) := by
    intro ρ x y
    simp only [in2, mMask2, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hJ2 : ∀ ρ x y, evalPV1Pure j2 (consEnv y (consEnv x ρ)) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ x y
    simp only [j2, topSt2, evalPV1Pure_subFn, evalPV1Pure_comp_shift2, hTopSt, hSt2]
  have hEnvJ1 : ∀ ρ x, (fun i => evalPV1Pure (envJ1 i) (consEnv x ρ)) =
      consEnv (bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => exact hJ1 ρ x
    | succ _ => rfl
  have hEnvS1 : ∀ ρ x, (fun i => evalPV1Pure (envS1 i) (consEnv x ρ)) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ))
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ) := by
    intro ρ x; funext i; cases i using Fin.cases with
    | zero => exact hIn1 ρ x
    | succ q => exact congrFun (hEnvJ1 ρ x) q
  have hEnvJ2 : ∀ ρ x y, (fun i => evalPV1Pure (envJ2 i) (consEnv y (consEnv x ρ))) =
      consEnv (bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => exact hJ2 ρ x y
    | succ _ => rfl
  have hEnvS2 : ∀ ρ x y, (fun i => evalPV1Pure (envS2 i) (consEnv y (consEnv x ρ))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask ρ))
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) := by
    intro ρ x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn2 ρ x y
      | succ r => exact congrFun (hEnvJ2 ρ x y) r
  have hAny2 : ∀ ρ x y,
      let st := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)
      let arr := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)
      let j := bitLen (evalTermPure ρ t) + 1 - st
      evalPV1Pure any2 (consEnv y (consEnv x ρ)) =
        if (List.range j).any (fun j' =>
            s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ₁)
        then 1 else 0 := by
    intro ρ x y st arr j
    simp only [any2, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0) (Fin.cases j2 (Fin.cases arr2 (fun k => .proj k.succ.succ))) i)
        (consEnv y (consEnv x ρ))) = consEnv y (consEnv j (consEnv arr ρ)) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero => exact hJ2 ρ x y
        | succ r => cases r using Fin.cases with
          | zero => exact hArr2 ρ x y
          | succ _ => rfl
    rw [harg, evalPV1Pure_anyPrefixS2CexFn t wm φ₁ h2φ ρ y j arr (Nat.sub_le _ _)]
  have hVal1 : ∀ ρ x,
      let st := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ)
      let arr := (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ)
      let inn := x % 2 ^ bitLen (evalPV1Pure mMask ρ)
      let j := bitLen (evalTermPure ρ t) + 1 - st
      st ≤ bitLen (evalTermPure ρ t) + 1 →
      (evalPV1Pure valid1 (consEnv x ρ) ≠ 0 ↔
        bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) ∧
        (st ≠ 0 → inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ))) := by
    intro ρ x st arr inn j hst_le
    have hj_le : j ≤ bitLen (evalTermPure ρ t) + 1 := Nat.sub_le _ _
    have hfit : evalPV1Pure fit1 (consEnv x ρ) =
        if bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) then 1 else 0 := by
      dsimp only [fit1]
      have ht1 : evalPV1Pure t1 (consEnv x ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc_loc t ρ
      have hj1 : evalPV1Pure j1 (consEnv x ρ) = j := hJ1 ρ x
      have ha1 : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hwm1 : evalPV1Pure wm1 (consEnv x ρ) = evalPV1Pure wm ρ := rfl
      rw [evalPV1Pure_arrFitFn wm1 t1 j1 arr1 (consEnv x ρ) (by rw [hj1, ht1]; exact hj_le),
        hj1, ha1, hwm1]
    have hst1_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
    have hin1_ev : evalPV1Pure in1 (consEnv x ρ) = inn := hIn1 ρ x
    have hmJ1_ev : evalPV1Pure mJ1 (consEnv x ρ) = evalPV1Pure S₁.nodeBound (consEnv j ρ) := by
      simp only [mJ1, evalPV1Pure_comp, hEnvJ1]; rfl
    have hite_ne : ∀ (p : Prop) [Decidable p], ((if p then (1 : Nat) else 0) ≠ 0) ↔ p := by
      intro p _; by_cases hp : p
      · simp only [hp, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
      · simp only [hp, ite_false, ne_eq, not_true_eq_false]
    have hst_iff : (if st ≠ 0 then
          if inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) then (1 : Nat) else 0
        else 1) ≠ 0 ↔ (st ≠ 0 → inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ)) := by
      by_cases hs : st = 0
      · simp only [hs, ne_eq, not_true_eq_false, ite_false, Nat.one_ne_zero, not_false_eq_true,
          true_iff]; intro h; exact False.elim h
      · simp only [ne_eq, hs, not_false_eq_true, ite_true, hite_ne]
        exact ⟨fun h _ => h, fun h => h trivial⟩
    simp only [valid1, evalPV1Pure_andBoolFn, hfit, evalPV1Pure_iteFn, hst1_ev,
      evalPV1Pure_leBFn, hin1_ev, hmJ1_ev, evalPV1Pure_onePV1, hite_ne, hst_iff]
  have hVal2 : ∀ ρ x y,
      evalPV1Pure valid2 (consEnv y (consEnv x ρ)) = evalPV1Pure valid1 (consEnv x ρ) := by
    intro ρ x y
    have hst : evalPV1Pure st2 (consEnv y (consEnv x ρ)) = evalPV1Pure st1 (consEnv x ρ) := by
      rw [hSt2, hSt1]
    have harr : evalPV1Pure arr2 (consEnv y (consEnv x ρ)) = evalPV1Pure arr1 (consEnv x ρ) := by
      rw [hArr2, hArr1]
    have hin : evalPV1Pure in2 (consEnv y (consEnv x ρ)) = evalPV1Pure in1 (consEnv x ρ) := by
      rw [hIn2, hIn1]
    have hj : evalPV1Pure j2 (consEnv y (consEnv x ρ)) = evalPV1Pure j1 (consEnv x ρ) := by
      rw [hJ2, hJ1]
    have hm : evalPV1Pure mJ2 (consEnv y (consEnv x ρ)) = evalPV1Pure mJ1 (consEnv x ρ) := by
      simp only [mJ2, mJ1, evalPV1Pure_comp, hEnvJ2, hEnvJ1]
    have hfit : evalPV1Pure fit2 (consEnv y (consEnv x ρ)) = evalPV1Pure fit1 (consEnv x ρ) :=
      evalPV1Pure_arrFitFn_congr
        (by rw [evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1])
        (by rw [evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]) hj harr
    simp only [valid2, valid1, evalPV1Pure_andBoolFn, hfit, evalPV1Pure_iteFn, hst,
      evalPV1Pure_leBFn, hin, hm, evalPV1Pure_onePV1]
  { nodeBound := lexPackFn wMask mMask topSt (.zero ctx) rootIn
    colorBound := maxFn c1Max cAll
    isLeaf := iteFn valid1
      (iteFn st1 (andBoolFn (.comp S₁.isLeaf envS1) (notBoolFn isBridge)) (onePV1 (ctx + 1)))
      (onePV1 (ctx + 1))
    next := iteFn isBridge
      (lexPackFn wMask1 mMask1 (predFn st1)
        (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.leafWit envS1)))
        (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
      (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))
    hasColor := iteFn valid2
      (iteFn st2 (orBoolFn (andBoolFn (leBFn (.proj 0) cJ2) (.comp S₁.hasColor envS2)) any2) any2)
      (onePV1 (ctx + 2))
    leafKind := iteFn valid1 (iteFn st1 (.zero (ctx + 1)) (onePV1 (ctx + 1))) (onePV1 (ctx + 1))
    cexCol := pairFn j1 (.comp S₁.cexCol envS1)
    leafWit := iteFn valid1
      (.comp (trimS2Wit (.allSharp t φ₁))
        (Fin.cases (pairFn (pairFn wm1 t1) arr1) (fun i => .proj i.succ)))
      (.zero (ctx + 1))
    step_dec := fun ρ x hx hL => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hrepack : x = lexPackNat wM mM st arr inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_ne : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      obtain ⟨_, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
      have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
      simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true] at hL
      by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, evalPV1Pure_comp_shift1, evalPV1Pure_predFn, hst_ev]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_stage (by omega)
      · simp only [evalPV1Pure_iteFn, hbr, ite_false, evalPV1Pure_lexPackFn,
          evalPV1Pure_comp_shift1, hst_ev, harr_ev]
        have hbr0 : evalPV1Pure isBridge (consEnv x ρ) = 0 := by omega
        have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0 := by
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnvS1,
            hin_def, hj_def, hbr0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
          by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0
          · exact h
          · simp only [h, not_false_eq_true, ite_true] at hL; exact False.elim (Nat.one_ne_zero hL)
        have hdec := S₁.step_dec (consEnv j ρ) inn hin_le' hS1L0
        simp only [evalPV1Pure_comp, hEnvS1, hin_def, hj_def]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le') (hM_bl ρ j hj_le)) hdec
    col_mono := fun ρ x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hwm1_e : evalPV1Pure wMask1 (consEnv x ρ) = wM := rfl
      have hmm1_e : evalPV1Pure mMask1 (consEnv x ρ) = mM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have harr_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = arr := rfl
      have hst_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have hst2_ev : ∀ z, evalPV1Pure st2 (consEnv y (consEnv z ρ)) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := fun z => hSt2 ρ z y
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have hwm1 : evalPV1Pure wm1 (consEnv x ρ) = evalPV1Pure wm ρ := rfl
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_ne : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      obtain ⟨hfit_x, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
      simp only [harr_def, hst_def, hin_def, hj_def] at hfit_x hin_le
      have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
      simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true] at hL
      by_cases hbr : evalPV1Pure isBridge (consEnv x ρ) ≠ 0
      · have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) ≠ 0 := by
          intro hz
          simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnvS1, hin_def, hj_def,
            hz, ne_eq, not_true_eq_false, false_and, ite_false] at hbr
        have hS1K : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) ≠ 0 := by
          intro hz
          simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnvS1, hin_def, hj_def,
            hz, ne_eq, not_true_eq_false, and_false, ite_false] at hbr
        let wJ := evalPV1Pure S₁.leafWit (consEnv inn (consEnv j ρ))
        obtain ⟨hwJ_p, hwJ_cex⟩ := S₁.wit_ok (consEnv j ρ) inn hin_le' hS1L hS1K
        have hwJ_bl : bitLen wJ ≤ bitLen (evalPV1Pure wm ρ) := hW_bl ρ j wJ hj_le hwJ_p
        let arr' := padAppendNat (evalPV1Pure wm ρ) arr wJ
        have harr'_fit : bitLen arr' ≤ (j + 1) * bitLen (evalPV1Pure wm ρ) :=
          Nat.le_trans (bitLen_padAppendNat_le (evalPV1Pure wm ρ) arr wJ)
            (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right hfit_x _)
        have harr'_bl : bitLen arr' ≤ bitLen wM := hArr_bl ρ (j + 1) arr' (by omega) harr'_fit
        have hnxt_ev : evalPV1Pure (iteFn isBridge
            (lexPackFn wMask1 mMask1 (predFn st1)
              (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.leafWit envS1)))
              (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
            (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))) (consEnv x ρ) =
            lexPackNat wM mM (st - 1) arr' (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ)) := by
          simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
            evalPV1Pure_lexPackFn, hwm1_e, hmm1_e, evalPV1Pure_predFn, hst_ev,
            evalPV1Pure_padAppendFn, hwm1, harr_ev, evalPV1Pure_eqBFn, evalPV1Pure_onePV1,
            evalPV1Pure_zero]
          have hwit1 : evalPV1Pure (.comp S₁.leafWit envS1) (consEnv x ρ) = wJ := by
            simp only [evalPV1Pure_comp, hEnvS1, hin_def, hj_def]; rfl
          have hmN : evalPV1Pure mNext1 (consEnv x ρ) = evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ) := by
            simp only [mNext1, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_succFn, hJ1, hj_def]; rfl
            | succ _ => rfl
          rw [hwit1, hmN]
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]; rfl
          · simp only [hs1, ite_false, ne_eq, not_true_eq_false]; rfl
        rw [hnxt_ev] at hC
        have hin'_bl : bitLen (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ)) ≤ bitLen mM := by
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, bitLen_zero]; exact Nat.zero_le _
          · simp only [hs1, ite_false]; exact hM_bl ρ (j + 1) (by omega)
        obtain ⟨hu1, hu2, hu3⟩ :=
          lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st - 1) harr'_bl hin'_bl
        have hj'_eq : bitLen (evalTermPure ρ t) + 1 - (st - 1) = j + 1 := by omega
        have hv_nxt : evalPV1Pure valid1 (consEnv (lexPackNat wM mM (st - 1) arr'
            (if st = 1 then 0 else evalPV1Pure S₁.nodeBound (consEnv (j + 1) ρ))) ρ) ≠ 0 := by
          apply (hVal1 ρ _ (by rw [hmM, hwM, hu3]; omega)).mpr
          simp only [hmM, hwM, hu1, hu2, hu3, hj'_eq]
          refine ⟨harr'_fit, fun hne => ?_⟩
          have hs1 : st ≠ 1 := by omega
          simp only [hs1, ite_false]; exact Nat.le_refl _
        have hany_nxt : (List.range (j + 1)).any (fun j' =>
            s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') y φ₁) = true := by
          rw [evalPV1Pure_iteFn, hVal2] at hC
          simp only [ne_eq, hv_nxt, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst2_ev, hu3] at hC
          by_cases hs1 : st = 1
          · have hz : st - 1 = 0 := by omega
            have hj1_eq : bitLen (evalTermPure ρ t) + 1 = j + 1 := by omega
            simp only [hz] at hu2 hu3
            simp only [hz, ne_eq, not_true_eq_false, ite_false, hAny2] at hC
            simp only [hmM, hwM, hu2, hu3, Nat.sub_zero, hj1_eq] at hC
            cases ha : (List.range (j + 1)).any (fun j' =>
                s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') y φ₁) with
            | true => rfl
            | false =>
                simp only [ha, Bool.false_eq_true, ite_false] at hC
                exact False.elim (hC trivial)
          · have hne : st - 1 ≠ 0 := by omega
            simp only [hne, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn,
              evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2,
              hAny2] at hC
            simp only [hmM, hwM, hu1, hu2, hu3, hj'_eq] at hC
            simp only [hs1, ite_false] at hC
            cases ha : (List.range (j + 1)).any (fun j' =>
                s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') y φ₁) with
            | true => rfl
            | false =>
                simp only [ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC
                by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv (j + 1) ρ)
                · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and,
                    S₁.root_empty (consEnv (j + 1) ρ) y hlc, not_true_eq_false, ite_false] at hC
                · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
        simp only [List.any_eq_true, List.mem_range] at hany_nxt
        rcases hany_nxt with ⟨j', hj', hcj'⟩
        rw [seqPrefixGet_padAppend hwJ_bl (Nat.lt_succ_iff.mp hj')] at hcj'
        rw [evalPV1Pure_iteFn, hVal2]
        have hst_x : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
        have hj_st : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
        simp only [ne_eq, hv1, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst2_ev, hst_x, hst_ne,
          evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2, hAny2]
        simp only [hin_def, harr_def, hst_def, hj_def, hj_st]
        by_cases heq : j' = j
        · subst heq
          simp only [ite_true] at hcj'
          obtain ⟨hlc, hpc⟩ := hwJ_cex y hcj'
          simp only [hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and, hpc, true_or]
        · simp only [heq, ite_false] at hcj'
          have hprev : (List.range j).any (fun k =>
              s2CexBool (consEnv k ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j k) y φ₁) = true := by
            simp only [List.any_eq_true, List.mem_range]; exact ⟨j', by omega, hcj'⟩
          simp only [hprev, ite_true, Nat.one_ne_zero, not_false_eq_true, or_true]
      · have hbr0 : evalPV1Pure isBridge (consEnv x ρ) = 0 := by omega
        have hS1L0 : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0 := by
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnvS1,
            hin_def, hj_def, hbr0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true] at hL
          by_cases h : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) = 0
          · exact h
          · simp only [h, not_false_eq_true, ite_true] at hL; exact False.elim (Nat.one_ne_zero hL)
        have hdec := S₁.step_dec (consEnv j ρ) inn hin_le' hS1L0
        have hnxt_ev : evalPV1Pure (iteFn isBridge
            (lexPackFn wMask1 mMask1 (predFn st1)
              (.comp padAppendPV1Func (vec3 wm1 arr1 (.comp S₁.leafWit envS1)))
              (iteFn (eqBFn st1 (onePV1 (ctx + 1))) (.zero (ctx + 1)) mNext1))
            (lexPackFn wMask1 mMask1 st1 arr1 (.comp S₁.next envS1))) (consEnv x ρ) =
            lexPackNat wM mM st arr (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) := by
          simp only [evalPV1Pure_iteFn, hbr, ite_false, evalPV1Pure_lexPackFn, hwm1_e, hmm1_e,
            hst_ev, harr_ev, evalPV1Pure_comp, hEnvS1, hin_def, hj_def]
        rw [hnxt_ev] at hC
        have harr_bl : bitLen arr ≤ bitLen wM := hArr_bl ρ j arr (by omega) hfit_x
        have hnxt_bl : bitLen (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le')) (hM_bl ρ j hj_le)
        obtain ⟨hu1, hu2, hu3⟩ :=
          lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st) harr_bl hnxt_bl
        have hv_nxt : evalPV1Pure valid1 (consEnv (lexPackNat wM mM st arr
            (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ)))) ρ) ≠ 0 := by
          apply (hVal1 ρ _ (by rw [hmM, hwM, hu3]; exact hst_le)).mpr
          simp only [hmM, hwM, hu1, hu2, hu3]
          exact ⟨hfit_x, fun _ => Nat.le_trans (Nat.le_of_lt hdec) hin_le'⟩
        have hst_x : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
        have hj_st : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
        have harr_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = arr := rfl
        simp only [evalPV1Pure_iteFn, hVal2, ne_eq, hv_nxt, hv1, not_false_eq_true, ite_true,
          hst2_ev, hu3, hst_x, hst_ne, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn,
          evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2,
          hAny2] at hC ⊢
        simp only [hmM, hwM, hu1, hu2, hu3, hin_def, hin_m, harr_def, harr_m, hst_x, hj_st] at hC ⊢
        cases ha : (List.range j).any (fun k =>
            s2CexBool (consEnv k ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j k) y φ₁) with
        | true => simp only [ite_true, Nat.one_ne_zero, not_false_eq_true, or_true]
        | false =>
            simp only [ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC ⊢
            by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv j ρ)
            · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
              have hpn : evalPV1Pure S₁.hasColor (consEnv y (consEnv
                  (evalPV1Pure S₁.next (consEnv inn (consEnv j ρ))) (consEnv j ρ))) ≠ 0 := by
                intro hz; simp only [hz, not_true_eq_false, ite_false] at hC
              have hpm := S₁.col_mono (consEnv j ρ) inn y hin_le' hS1L0 hpn
              simp only [hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
            · simp only [hlc, ite_false, not_true_eq_false, false_and] at hC
    root_empty := fun ρ y _ => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      have hmM : evalPV1Pure mMask ρ = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn]
      obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM)
        (stage := bitLen (evalTermPure ρ t) + 1) (by rw [bitLen_zero]; exact Nat.zero_le _)
        (hM_bl ρ 0 (Nat.zero_le _))
      have hv_root : evalPV1Pure valid1 (consEnv (lexPackNat wM mM (bitLen (evalTermPure ρ t) + 1) 0
          (evalPV1Pure S₁.nodeBound (consEnv 0 ρ))) ρ) ≠ 0 := by
        apply (hVal1 ρ _ (by rw [hmM, hwM, hu3])).mpr
        simp only [hmM, hwM, hu1, hu2, hu3, Nat.sub_self, Nat.zero_mul, bitLen_zero, Nat.le_refl,
          true_and, implies_true]
      have hst_r : evalPV1Pure st2 (consEnv y (consEnv (lexPackNat wM mM
          (bitLen (evalTermPure ρ t) + 1) 0 (evalPV1Pure S₁.nodeBound (consEnv 0 ρ))) ρ)) =
          bitLen (evalTermPure ρ t) + 1 := by
        rw [hSt2, hmM, hwM]; exact hu3
      rw [evalPV1Pure_iteFn, hVal2]
      simp only [hmM, hwM, ne_eq, hv_root, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst_r,
        Nat.succ_ne_zero, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
        evalPV1Pure_proj, consEnv_zero, cJ2, evalPV1Pure_comp, hEnvJ2, hEnvS2, hAny2]
      simp only [hmM, hwM, hu1, hu3, Nat.sub_self, List.range_zero, List.any_nil,
        Bool.false_eq_true, ite_false, not_true_eq_false, or_false]
      by_cases hlc : y ≤ evalPV1Pure S₁.colorBound (consEnv 0 ρ)
      · simp only [hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and,
          S₁.root_empty (consEnv 0 ρ) y hlc, not_true_eq_false, ite_false]
      · simp only [hlc, ite_false, not_true_eq_false, false_and]
    cex_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask ρ) = inn := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = j := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have hj1_ev : evalPV1Pure j1 (consEnv x ρ) = j := hJ1 ρ x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 := htri.elim (fun h => by omega) Nat.le_of_lt
      have hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hst_ne : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      obtain ⟨_, hin_le⟩ := (hVal1 ρ x hst_le).mp hv1
      have hin_le' : inn ≤ evalPV1Pure S₁.nodeBound (consEnv j ρ) := hin_le hst_ne
      simp only [evalPV1Pure_iteFn, ne_eq, hv1, hst_ev, hst_ne, not_false_eq_true, ite_true,
        evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp, hEnvS1, hin_def, hj_def] at hL
      have hS1L : evalPV1Pure S₁.isLeaf (consEnv inn (consEnv j ρ)) ≠ 0 := by
        intro hz; simp only [hz, not_true_eq_false, false_and, ite_false] at hL
      have hS1K0 : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) = 0 := by
        by_cases h : evalPV1Pure S₁.leafKind (consEnv inn (consEnv j ρ)) = 0
        · exact h
        · have hbr1 : evalPV1Pure isBridge (consEnv x ρ) ≠ 0 := by
            simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnvS1, hin_def, hj_def,
              hS1L, h, ne_eq, not_false_eq_true, and_self, ite_true, Nat.one_ne_zero]
          simp only [hbr1, not_false_eq_true, ite_true, not_true_eq_false, and_false,
            ite_false] at hL
      simp only [evalPV1Pure_pairFn, hj1_ev, evalPV1Pure_comp, hEnvS1, hin_def, hj_def, pi1CexBool,
        fstNat_pairNat, sndNat_pairNat, decide_true, hj_le, Bool.true_and]
      exact S₁.cex_ok (consEnv j ρ) inn hin_le' hS1L hS1K0
    wit_ok := fun ρ x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, hTopSt, evalPV1Pure_zero, hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask ρ
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have harr_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) % 2 ^ bitLen (evalPV1Pure wMask ρ) = arr := rfl
      have hst_def : (x / 2 ^ bitLen (evalPV1Pure mMask ρ)) / 2 ^ bitLen (evalPV1Pure wMask ρ) = st := rfl
      have hst_ev : evalPV1Pure st1 (consEnv x ρ) = st := hSt1 ρ x
      have hst2_ev : ∀ y, evalPV1Pure st2 (consEnv y (consEnv x ρ)) = st := fun y => hSt2 ρ x y
      have harr_ev : evalPV1Pure arr1 (consEnv x ρ) = arr := hArr1 ρ x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure S₁.nodeBound (consEnv 0 ρ)) ∨ st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ 0 (Nat.zero_le _)) hx
      by_cases hv1 : evalPV1Pure valid1 (consEnv x ρ) ≠ 0
      · have hst0 : st = 0 := by
          by_cases h : st = 0
          · exact h
          · simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, hst_ev, h,
              evalPV1Pure_zero] at hK
            exact False.elim (hK trivial)
        simp only [evalPV1Pure_iteFn, ne_eq, hv1, not_false_eq_true, ite_true, evalPV1Pure_maxFn]
        have htrim_ev : evalPV1Pure (.comp (trimS2Wit (.allSharp t φ₁))
            (Fin.cases (pairFn (pairFn wm1 t1) arr1) (fun i => .proj i.succ))) (consEnv x ρ) =
            evalPV1Pure (trimS2Wit (.allSharp t φ₁))
              (consEnv (pairNat (pairNat (evalPV1Pure wm ρ) (evalTermPure ρ t)) arr) ρ) := by
          simp only [evalPV1Pure_comp]
          congr 1; funext i; cases i using Fin.cases with
          | zero =>
              change evalPV1Pure (pairFn (pairFn wm1 t1) arr1) (consEnv x ρ) = _
              simp only [evalPV1Pure_pairFn, harr_ev]
              have ht1 : evalPV1Pure t1 (consEnv x ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc_loc t ρ
              rw [ht1]; rfl
          | succ _ => rfl
        rw [htrim_ev]
        obtain ⟨hwb, htr⟩ := trimS2Wit_spec (.allSharp t φ₁) ρ
          (pairNat (pairNat (evalPV1Pure wm ρ) (evalTermPure ρ t)) arr) h2φ
        refine ⟨hwb, fun y hy => ?_⟩
        have hy_raw := htr y hy
        have hy_le : y ≤ evalPV1Pure cAll ρ :=
          le_polyBoundFunc_loc (s2CexPoly (.allSharp t φ₁)) ρ
            (s2CexBool_bitLen_le (.allSharp t φ₁) ρ _ y hy_raw)
        refine ⟨Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
        rw [hVal2]
        simp only [ne_eq, hv1, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hst2_ev, hst0,
          not_true_eq_false, ite_false, hAny2, harr_def, hst_def, Nat.sub_zero]
        simp only [s2CexBool, List.any_eq_true, List.mem_range] at hy_raw
        have hany_t : (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun j' =>
            s2CexBool (consEnv j' ρ)
              (seqPrefixGet (evalPV1Pure wm ρ) arr (bitLen (evalTermPure ρ t) + 1) j') y φ₁) = true := by
          simp only [List.any_eq_true, List.mem_range]
          rcases hy_raw with ⟨j', hj', hcj'⟩
          rw [← seqPrefixGet_eq_seqGetNat (evalPV1Pure wm ρ) (evalTermPure ρ t) arr j'] at hcj'
          exact ⟨j', hj', hcj'⟩
        simp only [hany_t, ite_true, Nat.one_ne_zero, not_false_eq_true]
      · simp only [evalPV1Pure_iteFn, hv1, ite_false, evalPV1Pure_zero, evalPV1Pure_maxFn]
        refine ⟨by rw [bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
        have hy_le : y ≤ evalPV1Pure cAll ρ :=
          le_polyBoundFunc_loc (s2CexPoly (.allSharp t φ₁)) ρ
            (s2CexBool_bitLen_le (.allSharp t φ₁) ρ 0 y hy)
        refine ⟨Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
        rw [hVal2]
        simp only [hv1, ite_false, evalPV1Pure_onePV1, ne_eq, Nat.one_ne_zero, not_false_eq_true] }

/-- Full structural `Π₁ᵇ` solver `pi1Solver φ hpi : Pi1Solver φ` for every `φ ∈ Π₁ᵇ`! -/
def pi1Solver : ∀ {ctx : Nat} (φ : BussForm ctx), IsPi1b φ = true → Pi1Solver φ
  | _, .bot, _ => pi1SolverSigma0b .bot rfl
  | _, .top, _ => pi1SolverSigma0b .top rfl
  | _, .eq t₁ t₂, _ => pi1SolverSigma0b (.eq t₁ t₂) rfl
  | _, .le t₁ t₂, _ => pi1SolverSigma0b (.le t₁ t₂) rfl
  | ctx, .neg ψ, hpi =>
      if h0 : IsSigma0b ψ = true then
        pi1SolverSigma0b (.neg ψ) h0
      else
        have h0f : IsSigma0b ψ = false := Bool.eq_false_iff.mpr h0
        have h1 : IsSigma1b ψ = true := hpi
        pi1SolverScan (.neg ψ) (polyBoundFunc (b := false) ctx (s1CanonPoly ψ)) (s1CanonFn ψ)
          (fun ρ y hp => by
            rw [evalPV1Pure_s1CanonFn ψ h1] at hp
            cases hc : s1CanonBool ρ y ψ with
            | true => simp [pi1CexBool, h0f, hc]
            | false => simp [hc] at hp)
          (fun ρ y hc => by
            simp only [s2CexBool, h0f, Bool.false_eq_true, ite_false, h1, ite_true] at hc
            refine ⟨le_polyBoundFunc_loc (s1CanonPoly ψ) ρ (s1CanonBool_bitLen_le ψ ρ y hc), ?_⟩
            rw [evalPV1Pure_s1CanonFn ψ h1, hc]; exact Nat.one_ne_zero)
  | _, .conj φ₁ φ₂, hpi =>
      have h1 : IsPi1b φ₁ = true := (Bool.and_eq_true _ _).mp hpi |>.1
      have h2 : IsPi1b φ₂ = true := (Bool.and_eq_true _ _).mp hpi |>.2
      pi1SolverConj (isSigma2b_of_isPi1b h1) (pi1Solver φ₁ h1) (pi1Solver φ₂ h2)
  | _, .disj φ₁ φ₂, hpi =>
      have h1 : IsPi1b φ₁ = true := (Bool.and_eq_true _ _).mp hpi |>.1
      have h2 : IsPi1b φ₂ = true := (Bool.and_eq_true _ _).mp hpi |>.2
      pi1SolverOr2 h1 (pi1Solver φ₁ h1) (pi1Solver φ₂ h2)
        (fun ρ w₁ hw => bitLen_pairNat_le_pairPoly (by simp [bitLen])
          (Nat.le_trans hw (PolyBound.le_eval_max_left _ _ _)))
        (fun ρ w₂ hw => bitLen_pairNat_le_pairPoly (by simp [bitLen])
          (Nat.le_trans hw (PolyBound.le_eval_max_right _ _ _)))
        (fun _ _ _ hy => by simpa [s2CexBool, fstNat_pairNat, sndNat_pairNat] using hy)
        (fun _ _ _ hy => by simpa [s2CexBool, fstNat_pairNat, sndNat_pairNat] using hy)
        (fun _ _ _ hy1 hy2 => by
          simp [pi1CexBool, fstNat_pairNat, sndNat_pairNat, hy1, hy2])
  | ctx, .impl φ₁ φ₂, hpi =>
      have h1 : IsSigma1b φ₁ = true := (Bool.and_eq_true _ _).mp hpi |>.1
      have h2 : IsPi1b φ₂ = true := (Bool.and_eq_true _ _).mp hpi |>.2
      if h0 : IsSigma0b φ₁ = true then
        pi1SolverImpl0 h0 (pi1Solver φ₂ h2)
      else
        have h0f : IsSigma0b φ₁ = false := Bool.eq_false_iff.mpr h0
        let Sneg : Pi1Solver (.neg φ₁) :=
          pi1SolverScan (.neg φ₁) (polyBoundFunc (b := false) ctx (s1CanonPoly φ₁)) (s1CanonFn φ₁)
            (fun ρ y hp => by
              rw [evalPV1Pure_s1CanonFn φ₁ h1] at hp
              cases hc : s1CanonBool ρ y φ₁ with
              | true => simp [pi1CexBool, h0f, hc]
              | false => simp [hc] at hp)
            (fun ρ y hc => by
              simp only [s2CexBool, h0f, Bool.false_eq_true, ite_false, h1, ite_true] at hc
              refine ⟨le_polyBoundFunc_loc (s1CanonPoly φ₁) ρ (s1CanonBool_bitLen_le φ₁ ρ y hc), ?_⟩
              rw [evalPV1Pure_s1CanonFn φ₁ h1, hc]; exact Nat.one_ne_zero)
        pi1SolverOr2 (ψ₁ := .neg φ₁) h1 Sneg (pi1Solver φ₂ h2)
          (fun ρ w₁ hw => bitLen_pairNat_le_pairPoly (by simp [bitLen])
            (Nat.le_trans hw (PolyBound.le_eval_max_left _ _ _)))
          (fun ρ w₂ hw => bitLen_pairNat_le_pairPoly (by simp [bitLen])
            (Nat.le_trans hw (PolyBound.le_eval_max_right _ _ _)))
          (fun _ _ _ hy => by
            simpa [s2CexBool, fstNat_pairNat, sndNat_pairNat, h0f, h1] using hy)
          (fun _ _ _ hy => by simpa [s2CexBool, fstNat_pairNat, sndNat_pairNat] using hy)
          (fun _ _ _ hy1 hy2 => by
            simp only [pi1CexBool, h0f, Bool.false_eq_true, ite_false] at hy1 ⊢
            simp [fstNat_pairNat, sndNat_pairNat, hy1, hy2])
  | ctx, .allB t φ₁, hpi =>
      pi1SolverScan (.allB t φ₁) (polyBoundFunc (b := false) ctx (pi1CexPoly (.allB t φ₁)))
        (pi1CexFn (.allB t φ₁))
        (fun ρ y hp => by
          rw [evalPV1Pure_pi1CexFn (.allB t φ₁) hpi] at hp
          cases hc : pi1CexBool ρ y (.allB t φ₁) with
          | true => rfl
          | false => simp [hc] at hp)
        (fun ρ y hc => by
          have hpi_y : pi1CexBool ρ y (.allB t φ₁) = true := hc
          refine ⟨le_polyBoundFunc_loc (pi1CexPoly (.allB t φ₁)) ρ
            (pi1CexBool_bitLen_le (.allB t φ₁) ρ y hpi_y), ?_⟩
          rw [evalPV1Pure_pi1CexFn (.allB t φ₁) hpi, hpi_y]; exact Nat.one_ne_zero)
  | _, .exB _ _, hpi => by cases hpi
  | _, .exSharp t φ₁, hpi => pi1SolverExSharp t hpi (pi1Solver φ₁ hpi)
  | _, .allSharp t φ₁, hpi => pi1SolverAllSharp t hpi (pi1Solver φ₁ hpi)

/-- Constructive excluded middle `SeqCPLS [] [φ, .neg φ]` for non-`Σ₀ᵇ` `Σ₁ᵇ` formulas via a
1D linear scan over canonical `Σ₁ᵇ` witnesses `z = W(ρ) + 1 → ... → 0`. -/
def lemSigma1 {ctx : Nat} {φ : BussForm ctx} (h0 : IsSigma0b φ = false)
    (h1 : IsSigma1b φ = true) : SeqCPLS ([] : List (BussForm ctx)) [φ, .neg φ] :=
  let W : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s1CanonPoly φ)) (fun i => .proj i.succ)
  let chk2 : PV1Func false (ctx + 2) :=
    .comp (s1CanonFn φ) (Fin.cases (predFn (.proj 0)) (fun i => .proj i.succ.succ))
  let chk3 : PV1Func false (ctx + 3) :=
    .comp (s1CanonFn φ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))
  have h2φ : IsSigma2b φ = true := SeqCPLSCombinators.isSigma2b_of_isSigma1b h1
  have hChk2 : ∀ ρ u x, evalPV1Pure chk2 (consEnv x (consEnv u ρ)) =
      if s1CanonBool ρ (x - 1) φ then 1 else 0 := by
    intro ρ u x; simp only [chk2, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (predFn (.proj 0)) (fun j => .proj j.succ.succ) i)
        (consEnv x (consEnv u ρ))) = consEnv (x - 1) ρ := by
      funext i; cases i using Fin.cases with
      | zero => simp
      | succ _ => rfl
    rw [harg, evalPV1Pure_s1CanonFn φ h1]
  have hChk3 : ∀ ρ u x y, evalPV1Pure chk3 (consEnv y (consEnv x (consEnv u ρ))) =
      if s1CanonBool ρ y φ then 1 else 0 := by
    intro ρ u x y; simp only [chk3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y ρ := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_s1CanonFn φ h1]
  { nodeBound := succFn W
    colorBound := W
    isLeaf := orBoolFn (eqBFn (.proj 0) (.zero (ctx + 2))) chk2
    next := predFn (.proj 0)
    hasColor := andBoolFn (leBFn (.proj 1) (.proj 0)) chk3
    leafKind := onePV1 (ctx + 2)
    helperCol := .zero (ctx + 2)
    leafIdx := eqBFn (.proj 0) (.zero (ctx + 2))
    leafWit := iteFn (eqBFn (.proj 0) (.zero (ctx + 2))) (.zero (ctx + 2))
      (.comp (trimS2Wit φ) (Fin.cases (predFn (.proj 0)) (fun i => .proj i.succ.succ)))
    step_dec := fun ρ u x _ hL => by
      simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero, evalPV1Pure_predFn] at hL ⊢
      by_cases hx0 : x = 0
      · simp [hx0] at hL
      · omega
    col_mono := fun ρ u x y _ hL hC => by
      simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero, hChk2] at hL
      have hx0 : x ≠ 0 := by intro h; simp [h] at hL
      have hcf : s1CanonBool ρ (x - 1) φ = false := by
        cases hc : s1CanonBool ρ (x - 1) φ with
        | false => rfl
        | true => simp [hc] at hL
      simp only [evalPV1Pure_predFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_andBoolFn,
        evalPV1Pure_leBFn, consEnv_one, hChk3] at hC ⊢
      have hle : x - 1 ≤ y := by by_cases h : x - 1 ≤ y; exact h; simp [h] at hC
      have hcy : s1CanonBool ρ y φ = true := by
        cases hc : s1CanonBool ρ y φ with
        | true => rfl
        | false => simp [hc] at hC
      have hne : y ≠ x - 1 := fun heq => by rw [heq, hcf] at hcy; cases hcy
      have hle' : x ≤ y := by omega
      simp [hle', hcy]
    root_ub := fun ρ u y hy hC => by
      have hgt : ¬ (evalPV1Pure W (consEnv u ρ) + 1 ≤ y) := by omega
      simp [evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_succFn, hgt] at hC
    helper_ok := fun _ _ _ _ _ hK => by simp at hK
    delta_ok := fun ρ u x _ hL _ => by
      simp only [evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero,
        evalPV1Pure_iteFn]
      by_cases hx0 : x = 0
      · simp only [hx0, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_zero]
        refine ⟨by simp, by simp [bitLen], fun y hy => ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, s2CexBool, h0, Bool.false_eq_true,
          ite_false, h1, ite_true] at hy
        refine ⟨le_polyBoundFunc_loc (s1CanonPoly φ) ρ (s1CanonBool_bitLen_le φ ρ y hy), ?_⟩
        simp [evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hChk3, hy]
      · simp only [hx0, ite_false, ne_eq, not_true_eq_false]
        simp only [evalPV1Pure_orBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero, hx0, ite_false, ne_eq, not_true_eq_false, false_or, hChk2] at hL
        have hcx : s1CanonBool ρ (x - 1) φ = true := by
          cases hc : s1CanonBool ρ (x - 1) φ with
          | true => rfl
          | false => simp [hc] at hL
        have htr_ev : evalPV1Pure (.comp (trimS2Wit φ)
            (Fin.cases (predFn (.proj 0)) (fun j => .proj j.succ.succ))) (consEnv x (consEnv u ρ)) =
            evalPV1Pure (trimS2Wit φ) (consEnv (x - 1) ρ) := by
          simp only [evalPV1Pure_comp]
          congr 1; funext i; cases i using Fin.cases with
          | zero => simp
          | succ _ => rfl
        rw [htr_ev]
        obtain ⟨hwb, htr⟩ := trimS2Wit_spec φ ρ (x - 1) h2φ
        refine ⟨by simp, hwb, fun y hy => ?_⟩
        simp only [List.getElem_cons_zero] at hy
        have hbad := htr y hy
        rw [s1CanonBool_implies_no_s2Cex φ ρ (x - 1) y h1 hcx] at hbad; cases hbad }

/-- Constructive excluded middle `SeqCPLS [] [φ, .neg φ]` for every `φ ∈ Π₁ᵇ` via `pi1Solver φ`. -/
def lemPi1 {ctx : Nat} {φ : BussForm ctx} (hpi : IsPi1b φ = true) :
    SeqCPLS ([] : List (BussForm ctx)) [φ, .neg φ] :=
  if h0 : IsSigma0b φ = true then
    { nodeBound := .zero (ctx + 1)
      colorBound := .zero (ctx + 1)
      isLeaf := onePV1 (ctx + 2)
      next := .zero (ctx + 2)
      hasColor := .zero (ctx + 3)
      leafKind := onePV1 (ctx + 2)
      helperCol := .zero (ctx + 2)
      leafIdx := notBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ))
      leafWit := iteFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ))
        (.comp (sigma0bTrimWitFn φ) (fun i => .proj i.succ.succ))
        (.comp (sigma0bTrimWitFn (.neg φ)) (fun i => .proj i.succ.succ))
      step_dec := fun _ _ _ _ hL => by simp at hL
      col_mono := fun _ _ _ _ _ hL => by simp at hL
      root_ub := fun _ _ _ _ hC => by simp at hC
      helper_ok := fun _ _ _ _ _ hK => by simp at hK
      delta_ok := fun ρ u x _ _ _ => by
        have hs0 : evalPV1Pure (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ))
            (consEnv x (consEnv u ρ)) = if evalSigma0b ρ φ then 1 else 0 := by
          rw [evalPV1Pure_comp_shift2, evalPV1Pure_sigma0bFunc φ h0]
        have hw1 : evalPV1Pure (.comp (sigma0bTrimWitFn φ) (fun i => .proj i.succ.succ))
            (consEnv x (consEnv u ρ)) = evalPV1Pure (sigma0bTrimWitFn φ) ρ :=
          evalPV1Pure_comp_shift2 _ _ _ _
        have hw2 : evalPV1Pure (.comp (sigma0bTrimWitFn (.neg φ)) (fun i => .proj i.succ.succ))
            (consEnv x (consEnv u ρ)) = evalPV1Pure (sigma0bTrimWitFn (.neg φ)) ρ :=
          evalPV1Pure_comp_shift2 _ _ _ _
        rcases Bool.eq_false_or_eq_true (evalSigma0b ρ φ) with hs | hs
        · simp only [evalPV1Pure_notBoolFn, evalPV1Pure_iteFn, hs0, hw1, hw2, hs,
            ite_true, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true]
          obtain ⟨hwb, hno⟩ := sigma0bTrimWitFn_spec φ h0 ρ
          refine ⟨by simp, hwb, fun y hy => ?_⟩
          simp only [List.getElem_cons_zero] at hy
          rw [hno hs y] at hy; cases hy
        · simp only [evalPV1Pure_notBoolFn, evalPV1Pure_iteFn, hs0, hw1, hw2, hs,
            Bool.false_eq_true, ite_false, ite_true, ne_eq, not_true_eq_false]
          have h0n : IsSigma0b (.neg φ) = true := h0
          have hsn : evalSigma0b ρ (.neg φ) = true := by simp [evalSigma0b, hs]
          obtain ⟨hwb, hno⟩ := sigma0bTrimWitFn_spec (.neg φ) h0n ρ
          refine ⟨by simp, hwb, fun y hy => ?_⟩
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hy
          rw [hno hsn y] at hy; cases hy }
  else
    have h1f : IsSigma1b φ = false := by
      cases h1 : IsSigma1b φ with
      | false => rfl
      | true => exact False.elim (h0 (isSigma0b_of_isSigma1b_and_isPi1b h1 hpi))
    let S := pi1Solver φ hpi
    { nodeBound := .comp S.nodeBound (fun i => .proj i.succ)
      colorBound := .comp S.colorBound (fun i => .proj i.succ)
      isLeaf := .comp S.isLeaf (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
      next := .comp S.next (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
      hasColor := .comp S.hasColor
        (Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ)))
      leafKind := onePV1 (ctx + 2)
      helperCol := .zero (ctx + 2)
      leafIdx := eqBFn (.comp S.leafKind (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
        (.zero (ctx + 2))
      leafWit := iteFn (.comp S.leafKind (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
        (.comp S.leafWit (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
        (.comp S.cexCol (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      step_dec := fun ρ u x hx hL => by
        have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
            (consEnv x (consEnv u ρ))) = consEnv x ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, harg] at hL ⊢
        exact S.step_dec ρ x hx hL
      col_mono := fun ρ u x y hx hL hC => by
        have harg2 : ∀ z, (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
            (consEnv z (consEnv u ρ))) = consEnv z ρ := by
          intro z; funext i; cases i using Fin.cases <;> rfl
        have harg3 : ∀ z, (fun i => evalPV1Pure
            (Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun j => .proj j.succ.succ.succ)) i)
            (consEnv y (consEnv z (consEnv u ρ)))) = consEnv y (consEnv z ρ) := by
          intro z; funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, harg2, harg3] at hL hC ⊢
        exact S.col_mono ρ x y hx hL hC
      root_ub := fun ρ u y hy hC => by
        have harg3 : (fun i => evalPV1Pure
            (Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun j => .proj j.succ.succ.succ)) i)
            (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv u ρ)))) =
            consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hy
        rw [evalPV1Pure_comp_shift1, evalPV1Pure_comp, harg3] at hC
        exact False.elim (hC (S.root_empty ρ y hy))
      helper_ok := fun _ _ _ _ _ hK => by simp at hK
      delta_ok := fun ρ u x hx hL _ => by
        have harg2 : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
            (consEnv x (consEnv u ρ))) = consEnv x ρ := by
          funext i; cases i using Fin.cases <;> rfl
        have harg3 : ∀ y, (fun i => evalPV1Pure
            (Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun j => .proj j.succ.succ.succ)) i)
            (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv x ρ) := by
          intro y; funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hx
        rw [evalPV1Pure_comp_shift1]
        simp only [evalPV1Pure_comp, harg2, evalPV1Pure_eqBFn,
          evalPV1Pure_zero, evalPV1Pure_iteFn] at hL ⊢
        by_cases hk : evalPV1Pure S.leafKind (consEnv x ρ) = 0
        · simp only [hk, ite_true, ne_eq, not_true_eq_false, ite_false]
          have hcex_ok := S.cex_ok ρ x hx hL hk
          refine ⟨by simp, ?_, fun y hy => ?_⟩
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, s2WitPoly, h0, h1f,
              Bool.false_eq_true, ite_false]
            exact pi1CexBool_bitLen_le φ ρ _ hcex_ok
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, s2CexBool, h0, h1f,
              Bool.false_eq_true, ite_false, hcex_ok, Bool.not_true, Bool.and_false] at hy
        · simp only [hk, ite_false, ne_eq, not_false_eq_true, ite_true]
          obtain ⟨hwb, hcex⟩ := S.wit_ok ρ x hx hL hk
          refine ⟨by simp, hwb, fun y hy => ?_⟩
          simp only [List.getElem_cons_zero] at hy
          obtain ⟨hlc, hpc⟩ := hcex y hy
          exact ⟨hlc, by simp only [evalPV1Pure_comp, harg3]; exact hpc⟩ }

/-- Constructive excluded middle `lemLower hlo : SeqCPLS [] [φ, .neg φ]` for every
`φ ∈ Σ₁ᵇ ∪ Π₁ᵇ` (`IsLowerKb 2 φ = true`)! -/
def lemLower {ctx : Nat} {φ : BussForm ctx} (hlo : IsLowerKb 2 φ = true) :
    SeqCPLS ([] : List (BussForm ctx)) [φ, .neg φ] :=
  if hpi : IsPi1b φ = true then
    lemPi1 hpi
  else
    have h1 : IsSigma1b φ = true := by
      simp only [isLowerKb_two, IsSigma1bOrPi1b, Bool.or_eq_true] at hlo
      exact hlo.elim id (fun hp => False.elim (hpi hp))
    have h0 : IsSigma0b φ = false := by
      cases hc : IsSigma0b φ with
      | false => rfl
      | true => exact False.elim (hpi (isPi1b_of_isSigma0b hc))
    lemSigma1 h0 h1

/-! ## Section 2: Right Negation & Implication Combinators -/

/-- Right negation rule (`negR`): derives `SeqCPLS Γ (.neg φ :: Δ)` from `P : SeqCPLS (φ :: Γ) Δ`
for any `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ` (`IsLowerKb 2 φ = true`) via `scplsCut` with `lemLower hlo`. -/
def scplsNegR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (hΓ : AllSigmaKb 2 Γ) (hlo : IsLowerKb 2 φ = true)
    (P : SeqCPLS (φ :: Γ) Δ) : SeqCPLS Γ (.neg φ :: Δ) :=
  let L : SeqCPLS Γ (φ :: .neg φ :: Δ) :=
    scplsWeaken (lemLower hlo) (.zero (ctx + 1)) [0, 1]
      (fun _ _ _ h => by cases h) rfl
      (fun s hs => by
        match s, hs with
        | 0, _ => exact ⟨by simp, rfl⟩
        | 1, _ => exact ⟨by simp, rfl⟩)
  let P' : SeqCPLS (φ :: Γ) (.neg φ :: Δ) :=
    scplsWeaken P (.proj 0) ((List.range Δ.length).map (· + 1))
      (fun _ _ _ h => h) (by simp)
      (fun s hs => ⟨by simp [hs], by simp [hs]⟩)
  scplsCut hΓ L P'

/-- Right implication rule (`implR`): derives `SeqCPLS Γ (.impl φ ψ :: Δ)` from
`P : SeqCPLS (φ :: Γ) (ψ :: Δ)` for any `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ` (`IsLowerKb 2 φ = true`). -/
def scplsImplR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (hΓ : AllSigmaKb 2 Γ) (hlo : IsLowerKb 2 φ = true)
    (P : SeqCPLS (φ :: Γ) (ψ :: Δ)) : SeqCPLS Γ (.impl φ ψ :: Δ) :=
  let Q : SeqCPLS Γ (.neg φ :: ψ :: Δ) := scplsNegR hΓ hlo P
  { nodeBound := Q.nodeBound
    colorBound := Q.colorBound
    isLeaf := Q.isLeaf
    next := Q.next
    hasColor := Q.hasColor
    leafKind := Q.leafKind
    helperCol := Q.helperCol
    leafIdx := iteFn (eqBFn Q.leafIdx (.zero (ctx + 2))) (.zero (ctx + 2)) (predFn Q.leafIdx)
    leafWit := iteFn (eqBFn Q.leafIdx (.zero (ctx + 2)))
      (pairFn (.zero (ctx + 2)) Q.leafWit)
      (iteFn (eqBFn Q.leafIdx (onePV1 (ctx + 2))) (pairFn (onePV1 (ctx + 2)) Q.leafWit) Q.leafWit)
    step_dec := Q.step_dec
    col_mono := Q.col_mono
    root_ub := Q.root_ub
    helper_ok := Q.helper_ok
    delta_ok := fun ρ u x hx hL hK => by
      obtain ⟨hs, hwb, hcex⟩ := Q.delta_ok ρ u x hx hL hK
      let ΔQ : List (BussForm ctx) := .neg φ :: ψ :: Δ
      let ΔO : List (BussForm ctx) := .impl φ ψ :: Δ
      let idx := evalPV1Pure Q.leafIdx (consEnv x (consEnv u ρ))
      let w := evalPV1Pure Q.leafWit (consEnv x (consEnv u ρ))
      have hidx_def : evalPV1Pure Q.leafIdx (consEnv x (consEnv u ρ)) = idx := rfl
      have hw_def : evalPV1Pure Q.leafWit (consEnv x (consEnv u ρ)) = w := rfl
      simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_onePV1,
        evalPV1Pure_predFn, evalPV1Pure_pairFn, hidx_def, hw_def]
      match hidx : idx with
      | 0 =>
          simp only [ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
          have hwb0 : bitLen w ≤ (s2WitPoly (.neg φ)).eval (maxBitLen ρ) := by
            simpa [hidx_def, hw_def, hidx] using hwb
          refine ⟨Nat.zero_lt_succ _, ?_, fun y hy => ?_⟩
          · simp only [List.getElem_cons_zero]
            exact bitLen_pairNat_le_pairPoly (by rw [bitLen_zero]; exact Nat.zero_le _)
              (Nat.le_trans hwb0 (PolyBound.le_eval_max_left _ _ _))
          · simp only [List.getElem_cons_zero, s2CexBool, fstNat_pairNat, sndNat_pairNat,
              ite_true] at hy
            have hy0 : s2CexBool ρ w y (ΔQ[idx]'hs) = true := by
              simpa [ΔQ, hidx, s2CexBool] using hy
            exact hcex y hy0
      | 1 =>
          simp only [Nat.one_ne_zero, ite_false, ne_eq, not_true_eq_false, ite_true,
            not_false_eq_true, Nat.sub_self]
          have hwb1 : bitLen w ≤ (s2WitPoly ψ).eval (maxBitLen ρ) := by
            simpa [hidx_def, hw_def, hidx] using hwb
          refine ⟨Nat.zero_lt_succ _, ?_, fun y hy => ?_⟩
          · simp only [List.getElem_cons_zero]
            exact bitLen_pairNat_le_pairPoly (by simp [bitLen])
              (Nat.le_trans hwb1 (PolyBound.le_eval_max_right _ _ _))
          · simp only [List.getElem_cons_zero, s2CexBool, fstNat_pairNat, sndNat_pairNat,
              Nat.one_ne_zero, ite_false] at hy
            have hy1 : s2CexBool ρ w y (ΔQ[idx]'hs) = true := by
              simpa [ΔQ, hidx] using hy
            exact hcex y hy1
      | k + 2 =>
          simp only [Nat.succ_ne_zero, ite_false, ne_eq, not_true_eq_false,
            show k + 2 ≠ 1 by omega, Nat.succ_sub_one]
          have hlt : k + 1 < ΔO.length := by
            simp only [ΔO, List.length_cons] at hs ⊢; omega
          have heq : ΔO[k + 1]'hlt = ΔQ[idx]'hs := by
            simp [ΔO, ΔQ, hidx]
          refine ⟨hlt, ?_, fun y hy => ?_⟩
          · change bitLen w ≤ (s2WitPoly (ΔO[k + 1]'hlt)).eval (maxBitLen ρ)
            rw [heq]; exact hwb
          · change s2CexBool ρ w y (ΔO[k + 1]'hlt) = true at hy
            rw [heq] at hy; exact hcex y hy }

end PNP.SeqCPLSPi1AndInd
