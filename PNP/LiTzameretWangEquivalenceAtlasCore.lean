/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.NonCommutativeFormulaAndABPCore
import PNP.RazShpilkaDeterministicNCPIT
import PNP.NonCommutativeFormulaIPSAndEFSim
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.ExtendedAndSubstitutionFregeEquiv
import PNP.ExtendedResAndPRCore
import PNP.ExtendedResEquivEF
import PNP.IdealProofSystemCore
import PNP.IdealProofSystemSimulations
import PNP.RestrictedVsGeneralIPSSeparations
import PNP.ProofComplexityGenerators

/-!
# Li-Tzameret-Wang Reverse Simulation Core

This module provides the propositional Hilbert-schema compiler (`fderivCompileSteps`),
acyclic Tseitin circuit builder (`CircBuilder`), and `EF` wire-level `𝔽₂` algebraic
proof combinators (`WirePushed`, `WireSum`, `WireGrid`) supporting the reverse
polynomial simulation from `NCFormula-ExtIPS_{𝔽₂}` into Extended Frege (`EF`) in
`PNP.LiTzameretWangEquivalenceAtlas`.
-/

noncomputable section

namespace PNP.LiTzameretWang

open Classical
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedAndSubstitutionFrege
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ProofComplexityGenerators

section PropositionalHelpers

/-- Propositional XOR connective `φ ⊕ ψ := (φ → ψ) → ¬(ψ → φ)` on `PForm`. -/
def pXor (φ ψ : PForm) : PForm :=
  .imp (φ.imp ψ) ((ψ.imp φ).neg)

/-- Boolean evaluation of `pXor φ ψ` equals `xor (φ.eval ρ) (ψ.eval ρ)`. -/
@[simp] theorem eval_pXor (ρ : Nat → Bool) (φ ψ : PForm) :
    (pXor φ ψ).eval ρ = xor (φ.eval ρ) (ψ.eval ρ) := by
  simp only [pXor, PForm.eval_neg, PForm.eval]
  cases φ.eval ρ <;> cases ψ.eval ρ <;> rfl

/-- Propositional truth constant `⊤ := ⊥ → ⊥` on `FregeFormula N`. -/
def efTop {N : Nat} : FregeFormula N :=
  .imp .falsum .falsum

/-- Propositional conjunction `φ ∧ ψ := ¬(φ → ¬ψ)` on `FregeFormula N`. -/
def efAnd {N : Nat} (φ ψ : FregeFormula N) : FregeFormula N :=
  (φ.imp ψ.neg).neg

/-- Propositional biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` on `FregeFormula N`. -/
def efIff {N : Nat} (φ ψ : FregeFormula N) : FregeFormula N :=
  efAnd (φ.imp ψ) (ψ.imp φ)

/-- Propositional XOR connective `φ ⊕ ψ := (φ → ψ) → ¬(ψ → φ)` on `FregeFormula N`. -/
def efXor {N : Nat} (φ ψ : FregeFormula N) : FregeFormula N :=
  .imp (φ.imp ψ) ((ψ.imp φ).neg)

/-- Atomic formula referencing variable `w` when `w < N`, or `.falsum` otherwise. -/
def varAt {N : Nat} (w : Nat) : FregeFormula N :=
  if h : w < N then .var ⟨w, h⟩ else .falsum

/-- `varAt w` always has syntactic formula size `1`. -/
@[simp] theorem formSize_varAt {N : Nat} (w : Nat) : (varAt (N := N) w).formSize = 1 := by
  dsimp only [varAt]
  split_ifs <;> rfl

/-- Syntactic size of `efTop` is `3`. -/
@[simp] theorem formSize_efTop {N : Nat} : (efTop (N := N)).formSize = 3 := rfl

/-- Syntactic size of `φ.neg` is `φ.formSize + 2`. -/
@[simp] theorem formSize_fregeNeg {N : Nat} (φ : FregeFormula N) :
    φ.neg.formSize = φ.formSize + 2 := by
  simp [FregeFormula.neg, FregeFormula.formSize]; omega

/-- Syntactic size of `efAnd φ ψ` is `φ.formSize + ψ.formSize + 5`. -/
@[simp] theorem formSize_efAnd {N : Nat} (φ ψ : FregeFormula N) :
    (efAnd φ ψ).formSize = φ.formSize + ψ.formSize + 5 := by
  simp [efAnd, FregeFormula.formSize, formSize_fregeNeg]; omega

/-- Syntactic size of `efXor φ ψ` is `2 * φ.formSize + 2 * ψ.formSize + 5`. -/
@[simp] theorem formSize_efXor {N : Nat} (φ ψ : FregeFormula N) :
    (efXor φ ψ).formSize = 2 * φ.formSize + 2 * ψ.formSize + 5 := by
  simp [efXor, FregeFormula.formSize, formSize_fregeNeg]; omega

/-- Syntactic size of `efIff φ ψ` is `2 * φ.formSize + 2 * ψ.formSize + 7`. -/
@[simp] theorem formSize_efIff {N : Nat} (φ ψ : FregeFormula N) :
    (efIff φ ψ).formSize = 2 * φ.formSize + 2 * ψ.formSize + 7 := by
  simp [efIff, formSize_efAnd, FregeFormula.formSize]; omega

/-- `FregeFormula.falsum` has syntactic size `1`. -/
@[simp] theorem formSize_falsum {N : Nat} : (FregeFormula.falsum (n := N)).formSize = 1 := rfl

/-- Translate a `PForm` schema into `FregeFormula N` via variable instantiation `σ`. -/
def pformToFrege {N : Nat} (σ : Nat → FregeFormula N) : PForm → FregeFormula N
  | .var v => σ v
  | .bot => .falsum
  | .imp φ ψ => .imp (pformToFrege σ φ) (pformToFrege σ ψ)

/-- `pformToFrege` preserves variables. -/
@[simp] theorem pformToFrege_var {N : Nat} (σ : Nat → FregeFormula N) (v : Nat) :
    pformToFrege σ (.var v) = σ v := rfl

/-- `pformToFrege` preserves `⊥`. -/
@[simp] theorem pformToFrege_bot {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ .bot = .falsum := rfl

/-- `pformToFrege` preserves negation. -/
@[simp] theorem pformToFrege_neg {N : Nat} (σ : Nat → FregeFormula N) (φ : PForm) :
    pformToFrege σ φ.neg = (pformToFrege σ φ).neg := rfl

/-- `pformToFrege` preserves `⊤`. -/
@[simp] theorem pformToFrege_top {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ PForm.top = efTop := rfl

/-- `pformToFrege` preserves conjunction. -/
@[simp] theorem pformToFrege_and {N : Nat} (σ : Nat → FregeFormula N) (φ ψ : PForm) :
    pformToFrege σ (PForm.and φ ψ) = efAnd (pformToFrege σ φ) (pformToFrege σ ψ) := rfl

/-- `pformToFrege` preserves biconditional. -/
@[simp] theorem pformToFrege_iff {N : Nat} (σ : Nat → FregeFormula N) (φ ψ : PForm) :
    pformToFrege σ (PForm.iff φ ψ) = efIff (pformToFrege σ φ) (pformToFrege σ ψ) := rfl

/-- `pformToFrege` preserves XOR. -/
@[simp] theorem pformToFrege_pXor {N : Nat} (σ : Nat → FregeFormula N) (φ ψ : PForm) :
    pformToFrege σ (pXor φ ψ) = efXor (pformToFrege σ φ) (pformToFrege σ ψ) := rfl

/-- Every translated `PForm` has size at most `φ.formSize * M` when `∀ v, (σ v).formSize ≤ M`. -/
theorem pformToFrege_formSize_le {N : Nat} (σ : Nat → FregeFormula N) (M : Nat)
    (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M) :
    ∀ φ : PForm, (pformToFrege σ φ).formSize ≤ φ.formSize * M
  | .var v => by
      simpa [pformToFrege, PForm.formSize] using hσ v
  | .bot => by
      simpa [pformToFrege, FregeFormula.formSize, PForm.formSize] using hM
  | .imp φ ψ => by
      have ih1 := pformToFrege_formSize_le σ M hM hσ φ
      have ih2 := pformToFrege_formSize_le σ M hM hσ ψ
      simp only [pformToFrege, FregeFormula.formSize, PForm.formSize]
      nlinarith

/-- Number of primitive Hilbert steps in an `FDeriv` tree. -/
def fderivStepsCount {Γ : List PForm} : {φ : PForm} → FDeriv Γ φ → Nat
  | _, .hyp _ _ _ => 1
  | _, .axK _ _ _ => 1
  | _, .axS _ _ _ _ => 1
  | _, .axDN _ _ => 1
  | _, .mp d1 d2 => fderivStepsCount d1 + fderivStepsCount d2 + 1

/-- Maximum `PForm.formSize` occurring anywhere in an `FDeriv` tree. -/
def fderivMaxFormSize {Γ : List PForm} : {φ : PForm} → FDeriv Γ φ → Nat
  | _, .hyp _ φ _ => φ.formSize
  | _, .axK _ A B => (A.imp (B.imp A)).formSize
  | _, .axS _ A B C => ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize
  | _, .axDN _ A => (A.neg.neg.imp A).formSize
  | _, .mp d1 d2 => max (fderivMaxFormSize d1) (fderivMaxFormSize d2)

/-- The conclusion of an `FDeriv` has size at most `fderivMaxFormSize d`. -/
theorem fderiv_goal_formSize_le {Γ : List PForm} :
    {φ : PForm} → (d : FDeriv Γ φ) → φ.formSize ≤ fderivMaxFormSize d
  | _, .hyp _ _ _ => by dsimp [fderivMaxFormSize]; exact le_rfl
  | _, .axK _ _ _ => by dsimp [fderivMaxFormSize]; exact le_rfl
  | _, .axS _ _ _ _ => by dsimp [fderivMaxFormSize]; exact le_rfl
  | _, .axDN _ _ => by simp [fderivMaxFormSize, PForm.neg, PForm.formSize]
  | _, .mp (A := A) (B := B) d1 d2 => by
      have ih := fderiv_goal_formSize_le d1
      have hsub : B.formSize ≤ (A.imp B).formSize := by simp [PForm.formSize]
      dsimp [fderivMaxFormSize]
      exact le_trans (le_trans hsub ih) (le_max_left _ _)

/-- Number of primitive Hilbert steps in an `FDeriv` is positive (`1 ≤ fderivStepsCount d`). -/
theorem fderivStepsCount_pos {Γ : List PForm} :
    {φ : PForm} → (d : FDeriv Γ φ) → 1 ≤ fderivStepsCount d
  | _, .hyp _ _ _ => le_rfl
  | _, .axK _ _ _ => le_rfl
  | _, .axS _ _ _ _ => le_rfl
  | _, .axDN _ _ => le_rfl
  | _, .mp _ _ => by simp [fderivStepsCount]

/-- Sum of `FregeFormula.formSize` across an `EFBuilder`'s accumulated line list. -/
def efLinesSymbolSum {N : Nat} (lines : List (FregeFormula N)) : Nat :=
  lines.foldl (fun acc φ => acc + φ.formSize) 0

/-- `efLinesSymbolSum` equals `PNP.ExtendedResAndPR.fregeListFormSize`. -/
theorem efLinesSymbolSum_eq_fregeListFormSize {N : Nat} (lines : List (FregeFormula N)) :
    efLinesSymbolSum lines = PNP.ExtendedResAndPR.fregeListFormSize lines := rfl

private theorem efLinesSymbolSum_foldl_add {N : Nat} (xs : List (FregeFormula N)) (init : Nat) :
    xs.foldl (fun acc φ => acc + φ.formSize) init = init + efLinesSymbolSum xs := by
  induction xs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons φ rest ih =>
      have hcons : efLinesSymbolSum (φ :: rest) = φ.formSize + efLinesSymbolSum rest := by
        dsimp only [efLinesSymbolSum]
        simp only [List.foldl_cons, Nat.zero_add]
        exact ih φ.formSize
      simp only [List.foldl_cons]
      rw [ih (init + φ.formSize), hcons, Nat.add_assoc]

/-- Appending one formula adds its `formSize` to `efLinesSymbolSum`. -/
@[simp] theorem efLinesSymbolSum_append_singleton {N : Nat} (xs : List (FregeFormula N))
    (φ : FregeFormula N) :
    efLinesSymbolSum (xs ++ [φ]) = efLinesSymbolSum xs + φ.formSize := by
  simp [efLinesSymbolSum, List.foldl_append]

/-- Result of extending an `EFBuilder` to derive a target formula `φ`, carrying step and symbol bounds. -/
structure EFPushed {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (φ : FregeFormula (n + m)) where
  builder : EFBuilder hyps extDefs
  idx : Nat
  hasTarget : builder.HasLine idx φ
  preserve : ∀ {i ψ}, b.HasLine i ψ → builder.HasLine i ψ
  stepDelta : Nat
  symDelta : Nat
  stepsBound : builder.steps.length ≤ b.steps.length + stepDelta
  symBound : efLinesSymbolSum builder.lines ≤ efLinesSymbolSum b.lines + symDelta

/-- Weaken the step and symbol growth bounds recorded in an `EFPushed` certificate. -/
def EFPushed.weaken {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} (p : EFPushed b φ) {s' y' : Nat}
    (hs : p.stepDelta ≤ s') (hy : p.symDelta ≤ y') : EFPushed b φ where
  builder := p.builder
  idx := p.idx
  hasTarget := p.hasTarget
  preserve := p.preserve
  stepDelta := s'
  symDelta := y'
  stepsBound := le_trans p.stepsBound (Nat.add_le_add_left hs _)
  symBound := le_trans p.symBound (Nat.add_le_add_left hy _)

/-- Cast the target formula in an `EFPushed` certificate along propositional equality. -/
def EFPushed.cast {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {φ ψ : FregeFormula (n + m)} (h : φ = ψ) (p : EFPushed b φ) : EFPushed b ψ where
  builder := p.builder
  idx := p.idx
  hasTarget := h ▸ p.hasTarget
  preserve := p.preserve
  stepDelta := p.stepDelta
  symDelta := p.symDelta
  stepsBound := p.stepsBound
  symBound := p.symBound

/-- Push a single valid `EFStep` onto `b`. -/
def efPushStep {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    EFPushed b (s.formula extDefs b.lines) :=
  let b' := b.push s hs
  { builder := b'
    idx := b.lines.length
    hasTarget := b.hasLine_push_self s hs
    preserve := fun h => b.hasLine_push_old s hs h
    stepDelta := 1
    symDelta := (s.formula extDefs b.lines).formSize
    stepsBound := by simp [b', EFBuilder.push]
    symBound := by simp [b', EFBuilder.push] }

/-- Apply modus ponens inside `EFBuilder` from existing lines `iImp : A → B` and `iArg : A`. -/
def efPushMp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {iImp iArg : Nat} {A B : FregeFormula (n + m)}
    (hImp : b.HasLine iImp (A.imp B)) (hArg : b.HasLine iArg A) :
    EFPushed b B :=
  have hvalid : (EFStep.mp iArg iImp).isValid hyps extDefs b.lines = true := by
    simp only [EFStep.isValid, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨⟨hArg.1, hImp.1⟩, ?_⟩
    rw [hImp.2, hArg.2]
    simp
  have hform : (EFStep.mp iArg iImp).formula extDefs b.lines = B := by
    simp only [EFStep.formula, hImp.2]
  (efPushStep b (.mp iArg iImp) hvalid).cast hform

/-- Introduce a lifted hypothesis `liftFormula m φ` from `φ ∈ hyps`. -/
def efPushHyp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (φ : FregeFormula n) (hφ : φ ∈ hyps) :
    EFPushed b (liftFormula m φ) :=
  have hvalid : (EFStep.hyp (n := n) (m := m) φ).isValid hyps extDefs b.lines = true := by
    simp [EFStep.isValid, hφ]
  (efPushStep b (.hyp φ) hvalid).cast rfl

/-- Emit forward extension implication `x_{n+i} → extDefs[i]`. -/
def efPushExtFwd {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (i : Nat) (hi : i < m) (hlen : i < extDefs.length) :
    EFPushed b ((FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum)) :=
  have hvalid : (EFStep.extFwd (n := n) (m := m) i).isValid hyps extDefs b.lines = true := by
    simp [EFStep.isValid, hi, hlen]
  have hform : (EFStep.extFwd (n := n) (m := m) i).formula extDefs b.lines =
      (FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum) := by
    simp [EFStep.formula, hi]
  (efPushStep b (.extFwd i) hvalid).cast hform

/-- Emit backward extension implication `extDefs[i] → x_{n+i}`. -/
def efPushExtBwd {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (i : Nat) (hi : i < m) (hlen : i < extDefs.length) :
    EFPushed b ((extDefs.getD i .falsum).imp (.var ⟨n + i, by omega⟩)) :=
  have hvalid : (EFStep.extBwd (n := n) (m := m) i).isValid hyps extDefs b.lines = true := by
    simp [EFStep.isValid, hi, hlen]
  have hform : (EFStep.extBwd (n := n) (m := m) i).formula extDefs b.lines =
      (extDefs.getD i .falsum).imp (.var ⟨n + i, by omega⟩) := by
    simp [EFStep.formula, hi]
  (efPushStep b (.extBwd i) hvalid).cast hform

/-- Compile an assumption-free Hilbert derivation `d : FDeriv Γ φ` (`Γ = []`) into raw `EFStep`s
starting at line index `base`. -/
def fderivCompileSteps {n m : Nat} (σ : Nat → FregeFormula (n + m)) (base : Nat)
    {Γ : List PForm} : {φ : PForm} → FDeriv Γ φ → List (EFStep n m)
  | _, .hyp _ _ _ => []
  | _, .axK _ φ ψ => [.axK (pformToFrege σ φ) (pformToFrege σ ψ)]
  | _, .axS _ φ ψ χ => [.axS (pformToFrege σ φ) (pformToFrege σ ψ) (pformToFrege σ χ)]
  | _, .axDN _ φ => [.axDN (pformToFrege σ φ)]
  | _, .mp d1 d2 =>
      let n1 := fderivStepsCount d1
      let n2 := fderivStepsCount d2
      fderivCompileSteps σ base d1 ++
        fderivCompileSteps σ (base + n1) d2 ++
        [.mp (base + n1 + n2 - 1) (base + n1 - 1)]

/-- `fderivCompileSteps` produces exactly `fderivStepsCount d` steps when `Γ = []`. -/
theorem fderivCompileSteps_length {n m : Nat} (σ : Nat → FregeFormula (n + m)) (base : Nat)
    {Γ : List PForm} :
    {φ : PForm} → (d : FDeriv Γ φ) → Γ = [] →
      (fderivCompileSteps σ base d).length = fderivStepsCount d
  | _, .hyp _ _ h, hΓ => by exfalso; subst hΓ; exact (List.mem_nil_iff _).mp h
  | _, .axK _ _ _, _ => rfl
  | _, .axS _ _ _ _, _ => rfl
  | _, .axDN _ _, _ => rfl
  | _, .mp d1 d2, hΓ => by
      have ih1 := fderivCompileSteps_length σ base d1 hΓ
      have ih2 := fderivCompileSteps_length σ (base + fderivStepsCount d1) d2 hΓ
      simp only [fderivCompileSteps, List.length_append, List.length_singleton,
        fderivStepsCount, ih1, ih2]

private theorem list_getD_append_right' {α : Type*} (xs ys : List α) (d : α) (k : Nat) :
    (xs ++ ys).getD (xs.length + k) d = ys.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem efRun_getD_old {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (ss : List (EFStep n m)) (i : Nat)
    (hi : i < prev.length) :
    (efRun extDefs prev ss).getD i .falsum = prev.getD i .falsum := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s rest ih =>
      simp only [efRun]
      have hi' : i < (prev ++ [s.formula extDefs prev]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [ih _ hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi]

private theorem efLinesSymbolSum_efRun_ge {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (ss : List (EFStep n m)) :
    efLinesSymbolSum prev ≤ efLinesSymbolSum (efRun extDefs prev ss) := by
  induction ss generalizing prev with
  | nil => exact le_rfl
  | cons s rest ih =>
      simp only [efRun]
      have hstep : efLinesSymbolSum prev ≤ efLinesSymbolSum (prev ++ [s.formula extDefs prev]) := by
        rw [efLinesSymbolSum_append_singleton]
        exact Nat.le_add_right _ _
      exact le_trans hstep (ih _)

/-- Correctness, validity, and symbol size bound for `fderivCompileSteps` over any prefix `prev`. -/
theorem fderivCompileSteps_spec {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (σ : Nat → FregeFormula (n + m))
    {Γ : List PForm} :
    {φ : PForm} → (d : FDeriv Γ φ) → Γ = [] → (prev : List (FregeFormula (n + m))) →
      efStepsValid hyps extDefs prev (fderivCompileSteps σ prev.length d) = true ∧
      (efRun extDefs prev (fderivCompileSteps σ prev.length d)).getD
        (prev.length + fderivStepsCount d - 1) .falsum = pformToFrege σ φ ∧
      ∀ (M : Nat), 1 ≤ M → (∀ v, (σ v).formSize ≤ M) →
        efLinesSymbolSum (efRun extDefs prev (fderivCompileSteps σ prev.length d)) ≤
          efLinesSymbolSum prev + fderivStepsCount d * fderivMaxFormSize d * M
  | _, .hyp _ _ h, hΓ, _ => by exfalso; subst hΓ; exact (List.mem_nil_iff _).mp h
  | _, .axK _ φ ψ, _, prev => by
      simp only [fderivCompileSteps, fderivStepsCount, efStepsValid, EFStep.isValid, Bool.true_and,
        efRun, EFStep.formula, pformToFrege]
      refine ⟨trivial, ?_, ?_⟩
      · simp [List.getD_eq_getElem?_getD]
      · intro M hM hσ
        rw [efLinesSymbolSum_append_singleton]
        have hgoal := pformToFrege_formSize_le σ M hM hσ (φ.imp (ψ.imp φ))
        simp only [pformToFrege, fderivMaxFormSize, Nat.one_mul] at hgoal ⊢
        omega
  | _, .axS _ φ ψ χ, _, prev => by
      simp only [fderivCompileSteps, fderivStepsCount, efStepsValid, EFStep.isValid, Bool.true_and,
        efRun, EFStep.formula, pformToFrege]
      refine ⟨trivial, ?_, ?_⟩
      · simp [List.getD_eq_getElem?_getD]
      · intro M hM hσ
        rw [efLinesSymbolSum_append_singleton]
        have hgoal := pformToFrege_formSize_le σ M hM hσ
          ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
        simp only [pformToFrege, fderivMaxFormSize, Nat.one_mul] at hgoal ⊢
        omega
  | _, .axDN _ φ, _, prev => by
      simp only [fderivCompileSteps, fderivStepsCount, efStepsValid, EFStep.isValid, Bool.true_and,
        efRun, EFStep.formula, FregeFormula.neg, pformToFrege]
      refine ⟨trivial, ?_, ?_⟩
      · simp [List.getD_eq_getElem?_getD]
      · intro M hM hσ
        rw [efLinesSymbolSum_append_singleton]
        have hgoal := pformToFrege_formSize_le σ M hM hσ (φ.neg.neg.imp φ)
        simp only [pformToFrege] at hgoal
        simpa [pformToFrege, PForm.neg, fderivStepsCount, fderivMaxFormSize, Nat.one_mul] using
          Nat.add_le_add_left hgoal (efLinesSymbolSum prev)
  | _, .mp (A := A) (B := B) d1 d2, hΓ, prev => by
      set n1 := fderivStepsCount d1
      set n2 := fderivStepsCount d2
      have hn1 : 1 ≤ n1 := fderivStepsCount_pos d1
      have hn2 : 1 ≤ n2 := fderivStepsCount_pos d2
      let s1 := fderivCompileSteps σ prev.length d1
      let prev1 := efRun extDefs prev s1
      have hlen1 : s1.length = n1 := fderivCompileSteps_length σ prev.length d1 hΓ
      have hprev1_len : prev1.length = prev.length + n1 := by
        dsimp only [prev1]; rw [efRun_length, hlen1]
      have hsp1 := fderivCompileSteps_spec (hyps := hyps) (extDefs := extDefs) σ d1 hΓ prev
      let s2 := fderivCompileSteps σ prev1.length d2
      let prev2 := efRun extDefs prev1 s2
      have hlen2 : s2.length = n2 := fderivCompileSteps_length σ prev1.length d2 hΓ
      have hprev2_len : prev2.length = prev1.length + n2 := by
        dsimp only [prev2]; rw [efRun_length, hlen2]
      have hsp2 := fderivCompileSteps_spec (hyps := hyps) (extDefs := extDefs) σ d2 hΓ prev1
      have h1_idx_lt : prev.length + n1 - 1 < prev1.length := by omega
      have h2_idx_lt : prev1.length + n2 - 1 < prev2.length := by omega
      have h1_idx_in2 : prev.length + n1 - 1 < prev2.length := by omega
      have h1_eq : prev2.getD (prev.length + n1 - 1) .falsum =
          FregeFormula.imp (pformToFrege σ A) (pformToFrege σ B) := by
        rw [efRun_getD_old extDefs prev1 s2 _ h1_idx_lt, hsp1.2.1]
        rfl
      have h2_eq : prev2.getD (prev1.length + n2 - 1) .falsum = pformToFrege σ A := hsp2.2.1
      have hstep_valid : (EFStep.mp (prev.length + n1 + n2 - 1) (prev.length + n1 - 1)).isValid
          hyps extDefs prev2 = true := by
        have hidx2 : prev.length + n1 + n2 - 1 = prev1.length + n2 - 1 := by omega
        simp only [EFStep.isValid, decide_eq_true_eq, Bool.and_eq_true, hidx2]
        refine ⟨⟨h2_idx_lt, h1_idx_in2⟩, ?_⟩
        rw [h1_eq, h2_eq]
        simp
      have hstep_form : (EFStep.mp (prev.length + n1 + n2 - 1) (prev.length + n1 - 1)).formula
          extDefs prev2 = pformToFrege σ B := by
        simp only [EFStep.formula, h1_eq]
      have hcompile : fderivCompileSteps σ prev.length (d1.mp d2) =
          s1 ++ s2 ++ [.mp (prev.length + n1 + n2 - 1) (prev.length + n1 - 1)] := by
        simp only [fderivCompileSteps, s1, s2, hprev1_len, n1, n2]
      rw [hcompile]
      have hval : efStepsValid hyps extDefs prev
          (s1 ++ s2 ++ [.mp (prev.length + n1 + n2 - 1) (prev.length + n1 - 1)]) = true := by
        rw [efStepsValid_append, efStepsValid_append]
        simp only [efStepsValid, Bool.and_true, Bool.and_eq_true]
        refine ⟨⟨hsp1.1, ?_⟩, ?_⟩
        · simpa [prev1] using hsp2.1
        · simpa [efRun_append, prev1, prev2] using hstep_valid
      have hrun : efRun extDefs prev
          (s1 ++ s2 ++ [.mp (prev.length + n1 + n2 - 1) (prev.length + n1 - 1)]) =
          prev2 ++ [pformToFrege σ B] := by
        rw [efRun_append, efRun_append]
        simp only [efRun, prev1, prev2, hstep_form]
      refine ⟨hval, ?_, ?_⟩
      · rw [hrun]
        have hpos : prev.length + fderivStepsCount (d1.mp d2) - 1 = prev2.length := by
          simp only [fderivStepsCount]; omega
        rw [hpos]
        simp [List.getD_eq_getElem?_getD]
      · intro M hM hσ
        rw [hrun, efLinesSymbolSum_append_singleton]
        have hs1 := hsp1.2.2 M hM hσ
        have hs2 := hsp2.2.2 M hM hσ
        have hb : (pformToFrege σ B).formSize ≤ B.formSize * M :=
          pformToFrege_formSize_le σ M hM hσ B
        have hB1 : B.formSize ≤ fderivMaxFormSize d1 := by
          have hg := fderiv_goal_formSize_le d1
          have hsub : B.formSize ≤ (A.imp B).formSize := by simp [PForm.formSize]
          exact le_trans hsub hg
        set K := max (fderivMaxFormSize d1) (fderivMaxFormSize d2)
        have h1 : fderivMaxFormSize d1 ≤ K := le_max_left _ _
        have h2 : fderivMaxFormSize d2 ≤ K := le_max_right _ _
        have hle1 : n1 * fderivMaxFormSize d1 * M ≤ n1 * K * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ h1)
        have hle2 : n2 * fderivMaxFormSize d2 * M ≤ n2 * K * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ h2)
        have hleB : (pformToFrege σ B).formSize ≤ K * M :=
          le_trans hb (Nat.mul_le_mul_right M (le_trans hB1 h1))
        dsimp only [fderivStepsCount, fderivMaxFormSize]
        calc
          efLinesSymbolSum prev2 + (pformToFrege σ B).formSize
            ≤ (efLinesSymbolSum prev1 + n2 * fderivMaxFormSize d2 * M) + K * M :=
                Nat.add_le_add hs2 hleB
          _ ≤ (efLinesSymbolSum prev + n1 * fderivMaxFormSize d1 * M +
                n2 * fderivMaxFormSize d2 * M) + K * M :=
                Nat.add_le_add_right (Nat.add_le_add_right hs1 _) _
          _ ≤ efLinesSymbolSum prev + n1 * K * M + n2 * K * M + K * M := by omega
          _ = efLinesSymbolSum prev + (n1 + n2 + 1) * K * M := by ring

/-- Append any assumption-free Hilbert derivation `d : FDeriv [] φ` instantiated at `σ`
onto `b` using `EFBuilder.appendSteps`, with exact step and symbol growth bounds. -/
def efPushFDeriv {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (σ : Nat → FregeFormula (n + m)) {φ : PForm} (d : FDeriv [] φ) :
    EFPushed b (pformToFrege σ φ) :=
  let ss := fderivCompileSteps σ b.lines.length d
  have hspec := fderivCompileSteps_spec (hyps := hyps) (extDefs := extDefs) σ d rfl b.lines
  let b' := b.appendSteps ss hspec.1
  have hlen : ss.length = fderivStepsCount d := fderivCompileSteps_length σ b.lines.length d rfl
  have hb'_len : b'.lines.length = b.lines.length + fderivStepsCount d := by
    simp only [b', EFBuilder.appendSteps, efRun_length, hlen]
  have hdpos : 1 ≤ fderivStepsCount d := fderivStepsCount_pos d
  have hlast_idx : b.lines.length + fderivStepsCount d - 1 < b'.lines.length := by omega
  have hlast : b'.HasLine (b.lines.length + fderivStepsCount d - 1) (pformToFrege σ φ) :=
    ⟨hlast_idx, hspec.2.1⟩
  { builder := b'
    idx := b.lines.length + fderivStepsCount d - 1
    hasTarget := hlast
    preserve := fun h => b.hasLine_appendSteps_old ss hspec.1 h
    stepDelta := fderivStepsCount d
    symDelta := efLinesSymbolSum b'.lines - efLinesSymbolSum b.lines
    stepsBound := by
      simp only [b', EFBuilder.appendSteps, List.length_append, hlen, le_refl]
    symBound := by
      have hge := efLinesSymbolSum_efRun_ge extDefs b.lines ss
      dsimp only [b', EFBuilder.appendSteps] at hge ⊢
      omega }

/-- Exact step bound for `efPushFDeriv`. -/
theorem efPushFDeriv_stepDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (σ : Nat → FregeFormula (n + m)) {φ : PForm} (d : FDeriv [] φ) :
    (efPushFDeriv b σ d).stepDelta ≤ fderivStepsCount d :=
  le_rfl

/-- Uniform polynomial symbol bound for `efPushFDeriv` when every `σ v` has size `≤ M`. -/
theorem efPushFDeriv_symDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (σ : Nat → FregeFormula (n + m)) (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {φ : PForm} (d : FDeriv [] φ) :
    (efPushFDeriv b σ d).symDelta ≤ fderivStepsCount d * fderivMaxFormSize d * M := by
  have hspec := (fderivCompileSteps_spec (hyps := hyps) (extDefs := extDefs) σ d rfl b.lines).2.2
    M hM hσ
  dsimp only [efPushFDeriv, EFBuilder.appendSteps]
  omega

private def closedSchema (A : PForm) (hsem : ∀ ρ : Nat → Bool, A.eval ρ = true) :
    FDeriv [] A :=
  fDeriv_complete (fun ρ _ => hsem ρ)

private def v0 : PForm := .var 0
private def v1 : PForm := .var 1
private def v2 : PForm := .var 2
private def v3 : PForm := .var 3

@[simp] private theorem pformToFrege_v0 {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ v0 = σ 0 := rfl

@[simp] private theorem pformToFrege_v1 {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ v1 = σ 1 := rfl

@[simp] private theorem pformToFrege_v2 {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ v2 = σ 2 := rfl

@[simp] private theorem pformToFrege_v3 {N : Nat} (σ : Nat → FregeFormula N) :
    pformToFrege σ v3 = σ 3 := rfl

private def schIffRefl : FDeriv [] (v0.iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval]; cases ρ 0 <;> rfl

private def schIffSymm : FDeriv [] ((v0.iff v1).imp (v1.iff v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffTrans : FDeriv [] ((v0.iff v1).imp ((v1.iff v2).imp (v0.iff v2))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schIffIntro : FDeriv [] ((v0.imp v1).imp ((v1.imp v0).imp (v0.iff v1))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffMp : FDeriv [] ((v0.iff v1).imp (v0.imp v1)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffMpr : FDeriv [] ((v0.iff v1).imp (v1.imp v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schNotCongr : FDeriv [] ((v0.iff v1).imp (v0.neg.iff v1.neg)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schAndCongr : FDeriv [] ((v0.iff v2).imp ((v1.iff v3).imp ((v0.and v1).iff (v2.and v3)))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def schXorCongr :
    FDeriv [] ((v0.iff v2).imp ((v1.iff v3).imp ((pXor v0 v1).iff (pXor v2 v3)))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def schXorComm : FDeriv [] ((pXor v0 v1).iff (pXor v1 v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schXorAssoc : FDeriv [] ((pXor (pXor v0 v1) v2).iff (pXor v0 (pXor v1 v2))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schXorZeroRight : FDeriv [] ((pXor v0 .bot).iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorZeroLeft : FDeriv [] ((pXor .bot v0).iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorSelf : FDeriv [] ((pXor v0 v0).iff .bot) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorOneNot : FDeriv [] ((pXor PForm.top v0).iff v0.neg) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval_top, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorNotLeft : FDeriv [] ((pXor v0.neg v0).iff PForm.top) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval_top, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> rfl

private def schContradictSame :
    FDeriv [] ((v0.iff PForm.top).imp ((v0.iff .bot).imp .bot)) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorOneElim :
    FDeriv [] ((pXor v0 PForm.top).iff .bot |>.imp (v0.iff PForm.top)) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndComm : FDeriv [] ((v0.and v1).iff (v1.and v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schAndAssoc : FDeriv [] (((v0.and v1).and v2).iff (v0.and (v1.and v2))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schAndZeroRight : FDeriv [] ((v0.and .bot).iff .bot) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndZeroLeft : FDeriv [] ((PForm.bot.and v0).iff .bot) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndOneRight : FDeriv [] ((v0.and PForm.top).iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_and, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndOneLeft : FDeriv [] ((PForm.top.and v0).iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_and, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndIdem : FDeriv [] ((v0.and v0).iff v0) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> rfl

private def schAndDistribXorLeft :
    FDeriv [] ((v0.and (pXor v1 v2)).iff (pXor (v0.and v1) (v0.and v2))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, PForm.eval_and, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schAndDistribXorRight :
    FDeriv [] (((pXor v0 v1).and v2).iff (pXor (v0.and v2) (v1.and v2))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, PForm.eval_and, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schDoubleNegIff : FDeriv [] (v0.iff v0.neg.neg) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> rfl

private def schClauseConsZero :
    FDeriv [] (((PForm.var 4).iff (v2.and v3)).imp
      ((v2.iff v0.neg).imp ((v1.imp (v3.iff .bot)).imp ((v0.neg.imp v1).imp ((PForm.var 4).iff .bot))))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, PForm.eval_and, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> rfl

private def schImpFalsity :
    FDeriv [] ((v0.iff v2.neg).imp ((v1.iff v3.neg).imp (((v0.neg.and v1)).iff (v2.imp v3).neg))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, PForm.eval_and, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def schExtZeroCancel :
    FDeriv [] ((v0.iff v2).imp ((v1.iff v2.neg).imp ((pXor v0.neg v1).iff .bot))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, PForm.eval_iff, eval_pXor, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def schTopIffNotBot : FDeriv [] (PForm.top.iff PForm.bot.neg) :=
  closedSchema _ fun _ => by
    simp only [PForm.eval_iff, PForm.eval_top, PForm.eval_neg, PForm.eval]
    rfl

private def schBoolZero : FDeriv [] ((pXor (v0.and v0) v0).iff .bot) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, eval_pXor, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> rfl

private def schCommZero : FDeriv [] ((pXor (v0.and v1) (v1.and v0)).iff .bot) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schOneSubSelf : FDeriv [] ((pXor (pXor PForm.top v0) v1).iff (pXor v0.neg v1)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval_top, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schFalsumIffBot : FDeriv [] ((.bot : PForm).iff .bot) :=
  closedSchema _ fun _ => by
    simp only [PForm.eval_iff, PForm.eval]
    rfl

private def schClauseNilElim : FDeriv [] ((v0.iff PForm.top).imp (PForm.bot.imp (v0.iff .bot))) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorSwapMiddle :
    FDeriv [] ((pXor (pXor v0 v1) (pXor v2 v3)).iff (pXor (pXor v0 v2) (pXor v1 v3))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def schIffTopAndRight :
    FDeriv [] ((v1.iff PForm.top).imp ((v0.and v1).iff v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval_and, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffBotAndRight :
    FDeriv [] ((v1.iff .bot).imp ((v0.and v1).iff .bot)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffBotXorLeft :
    FDeriv [] ((v0.iff .bot).imp ((pXor v0 v1).iff v1)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffBotXorRight :
    FDeriv [] ((v1.iff .bot).imp ((pXor v0 v1).iff v0)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schIffTopNeg :
    FDeriv [] ((v0.iff .bot).imp (v0.neg.iff PForm.top)) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_top, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> rfl

private def schXorEqBot :
    FDeriv [] (((pXor v0 v1).iff .bot).imp (v0.iff v1)) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private def schXorCancelEq :
    FDeriv [] (((pXor v0 v1).iff v2).imp (((pXor v3 v1).iff v2).imp (v0.iff v3))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, v2, v3, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def schIffBotNotTop :
    FDeriv [] ((v0.iff PForm.top).imp (v0.neg.iff .bot)) :=
  closedSchema _ fun ρ => by
    simp only [v0, PForm.eval_iff, PForm.eval_top, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> rfl

private def schClauseSingletonZero :
    FDeriv [] ((v1.iff v0.neg).imp ((v0.neg.imp .bot).imp (v1.iff .bot))) :=
  closedSchema _ fun ρ => by
    simp only [v0, v1, PForm.eval_iff, PForm.eval_neg, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

attribute [irreducible]
  schIffRefl schIffSymm schIffTrans schIffIntro schIffMp schIffMpr
  schNotCongr schAndCongr schXorCongr schXorComm schXorAssoc schXorZeroRight
  schXorZeroLeft schXorSelf schXorOneNot schXorNotLeft schContradictSame
  schXorOneElim schAndComm schAndAssoc schAndZeroRight schAndZeroLeft
  schAndOneRight schAndOneLeft schAndIdem schAndDistribXorLeft
  schAndDistribXorRight schDoubleNegIff schClauseConsZero schImpFalsity
  schExtZeroCancel schTopIffNotBot schBoolZero schCommZero schOneSubSelf
  schFalsumIffBot schClauseNilElim schXorSwapMiddle schIffTopAndRight
  schIffBotAndRight schIffBotXorLeft schIffBotXorRight schIffTopNeg
  schXorEqBot schXorCancelEq schIffBotNotTop schClauseSingletonZero

/-- Bind two sequential `EFPushed` derivations together, accumulating step and symbol bounds. -/
def EFPushed.bind {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {φ ψ : FregeFormula (n + m)} (p : EFPushed b φ) (q : EFPushed p.builder ψ) :
    EFPushed b ψ where
  builder := q.builder
  idx := q.idx
  hasTarget := q.hasTarget
  preserve := fun h => q.preserve (p.preserve h)
  stepDelta := p.stepDelta + q.stepDelta
  symDelta := p.symDelta + q.symDelta
  stepsBound := by
    have := p.stepsBound; have := q.stepsBound; omega
  symBound := by
    have := p.symBound; have := q.symBound; omega

/-- Derive the conclusion `B` of `d : FDeriv [] (A → B)` from line `iA : pformToFrege σ A`. -/
def efApply1 {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B : PForm} (d : FDeriv [] (A.imp B)) (σ : Nat → FregeFormula (n + m))
    {iA : Nat} (hA : b.HasLine iA (pformToFrege σ A)) :
    EFPushed b (pformToFrege σ B) :=
  let r1 := efPushFDeriv b σ d
  have hImp : r1.builder.HasLine r1.idx ((pformToFrege σ A).imp (pformToFrege σ B)) := by
    simpa [pformToFrege] using r1.hasTarget
  let r2 := efPushMp r1.builder hImp (r1.preserve hA)
  r1.bind r2

/-- Bound on `stepDelta` for `efApply1`. -/
theorem efApply1_stepDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B : PForm} (d : FDeriv [] (A.imp B)) (σ : Nat → FregeFormula (n + m))
    {iA : Nat} (hA : b.HasLine iA (pformToFrege σ A)) :
    (efApply1 b d σ hA).stepDelta ≤ fderivStepsCount d + 1 := by
  have h1 := efPushFDeriv_stepDelta_le b σ d
  dsimp only [efApply1, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  omega

/-- Bound on `symDelta` for `efApply1` when `∀ v, (σ v).formSize ≤ M` (`1 ≤ M`). -/
theorem efApply1_symDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B : PForm} (d : FDeriv [] (A.imp B)) (σ : Nat → FregeFormula (n + m))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {iA : Nat} (hA : b.HasLine iA (pformToFrege σ A)) :
    (efApply1 b d σ hA).symDelta ≤ (fderivStepsCount d + 1) * fderivMaxFormSize d * M := by
  have h1 : (efPushFDeriv b σ d).symDelta ≤ fderivStepsCount d * fderivMaxFormSize d * M :=
    efPushFDeriv_symDelta_le b σ M hM hσ d
  have hb : (pformToFrege σ B).formSize ≤ B.formSize * M :=
    pformToFrege_formSize_le σ M hM hσ B
  have hB : B.formSize ≤ fderivMaxFormSize d := by
    have hg := fderiv_goal_formSize_le d
    have hsub : B.formSize ≤ (A.imp B).formSize := by simp [PForm.formSize]
    exact le_trans hsub hg
  have hleB : (pformToFrege σ B).formSize ≤ fderivMaxFormSize d * M :=
    le_trans hb (Nat.mul_le_mul_right M hB)
  have hImp : (efPushFDeriv b σ d).builder.HasLine (efPushFDeriv b σ d).idx
      ((pformToFrege σ A).imp (pformToFrege σ B)) := by
    simpa [pformToFrege] using (efPushFDeriv b σ d).hasTarget
  have hfm : (EFStep.formula extDefs (efPushFDeriv b σ d).builder.lines
      (EFStep.mp iA (efPushFDeriv b σ d).idx)) = pformToFrege σ B := by
    simp only [EFStep.formula, hImp.2]
  dsimp only [efApply1, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  rw [hfm]
  calc
    (efPushFDeriv b σ d).symDelta + (pformToFrege σ B).formSize
      ≤ fderivStepsCount d * fderivMaxFormSize d * M + fderivMaxFormSize d * M :=
        Nat.add_le_add h1 hleB
    _ = (fderivStepsCount d + 1) * fderivMaxFormSize d * M := by ring

/-- Derive the conclusion `C` of `d : FDeriv [] (A → B → C)` from `iA : A` and `iB : B`. -/
def efApply2 {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C))) (σ : Nat → FregeFormula (n + m))
    {iA iB : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B)) :
    EFPushed b (pformToFrege σ C) :=
  let r1 := efApply1 b d σ hA
  have hB' : r1.builder.HasLine iB (pformToFrege σ B) := r1.preserve hB
  have hImp : r1.builder.HasLine r1.idx ((pformToFrege σ B).imp (pformToFrege σ C)) := by
    simpa [pformToFrege] using r1.hasTarget
  let r2 := efPushMp r1.builder hImp hB'
  r1.bind r2

/-- Bound on `stepDelta` for `efApply2`. -/
theorem efApply2_stepDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C))) (σ : Nat → FregeFormula (n + m))
    {iA iB : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B)) :
    (efApply2 b d σ hA hB).stepDelta ≤ fderivStepsCount d + 2 := by
  have h1 := efApply1_stepDelta_le b d σ hA
  dsimp only [efApply2, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  omega

/-- Bound on `symDelta` for `efApply2` when `∀ v, (σ v).formSize ≤ M` (`1 ≤ M`). -/
theorem efApply2_symDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C))) (σ : Nat → FregeFormula (n + m))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {iA iB : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B)) :
    (efApply2 b d σ hA hB).symDelta ≤ (fderivStepsCount d + 2) * fderivMaxFormSize d * M := by
  have h1 : (efApply1 b d σ hA).symDelta ≤ (fderivStepsCount d + 1) * fderivMaxFormSize d * M :=
    efApply1_symDelta_le b d σ M hM hσ hA
  have hc : (pformToFrege σ C).formSize ≤ C.formSize * M :=
    pformToFrege_formSize_le σ M hM hσ C
  have hC : C.formSize ≤ fderivMaxFormSize d := by
    have hg := fderiv_goal_formSize_le d
    have hsub : C.formSize ≤ (A.imp (B.imp C)).formSize := by simp [PForm.formSize]; omega
    exact le_trans hsub hg
  have hleC : (pformToFrege σ C).formSize ≤ fderivMaxFormSize d * M :=
    le_trans hc (Nat.mul_le_mul_right M hC)
  have hImp : (efApply1 b d σ hA).builder.HasLine (efApply1 b d σ hA).idx
      ((pformToFrege σ B).imp (pformToFrege σ C)) := by
    simpa [pformToFrege] using (efApply1 b d σ hA).hasTarget
  have hfm : (EFStep.formula extDefs (efApply1 b d σ hA).builder.lines
      (EFStep.mp iB (efApply1 b d σ hA).idx)) = pformToFrege σ C := by
    simp only [EFStep.formula, hImp.2]
  dsimp only [efApply2, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  rw [hfm]
  calc
    (efApply1 b d σ hA).symDelta + (pformToFrege σ C).formSize
      ≤ (fderivStepsCount d + 1) * fderivMaxFormSize d * M + fderivMaxFormSize d * M :=
        Nat.add_le_add h1 hleC
    _ = (fderivStepsCount d + 2) * fderivMaxFormSize d * M := by ring

/-- Derive the conclusion `E` of `d : FDeriv [] (A → B → C → E)` from `iA, iB, iC`. -/
def efApply3 {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C E : PForm} (d : FDeriv [] (A.imp (B.imp (C.imp E)))) (σ : Nat → FregeFormula (n + m))
    {iA iB iC : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B))
    (hC : b.HasLine iC (pformToFrege σ C)) :
    EFPushed b (pformToFrege σ E) :=
  let r1 := efApply2 b d σ hA hB
  have hC' : r1.builder.HasLine iC (pformToFrege σ C) := r1.preserve hC
  have hImp : r1.builder.HasLine r1.idx ((pformToFrege σ C).imp (pformToFrege σ E)) := by
    simpa [pformToFrege] using r1.hasTarget
  let r2 := efPushMp r1.builder hImp hC'
  r1.bind r2

/-- Bound on `stepDelta` for `efApply3`. -/
theorem efApply3_stepDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C E : PForm} (d : FDeriv [] (A.imp (B.imp (C.imp E)))) (σ : Nat → FregeFormula (n + m))
    {iA iB iC : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B))
    (hC : b.HasLine iC (pformToFrege σ C)) :
    (efApply3 b d σ hA hB hC).stepDelta ≤ fderivStepsCount d + 3 := by
  have h1 := efApply2_stepDelta_le b d σ hA hB
  dsimp only [efApply3, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  omega

/-- Bound on `symDelta` for `efApply3` when `∀ v, (σ v).formSize ≤ M` (`1 ≤ M`). -/
theorem efApply3_symDelta_le {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {A B C E : PForm} (d : FDeriv [] (A.imp (B.imp (C.imp E)))) (σ : Nat → FregeFormula (n + m))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {iA iB iC : Nat} (hA : b.HasLine iA (pformToFrege σ A))
    (hB : b.HasLine iB (pformToFrege σ B))
    (hC : b.HasLine iC (pformToFrege σ C)) :
    (efApply3 b d σ hA hB hC).symDelta ≤ (fderivStepsCount d + 3) * fderivMaxFormSize d * M := by
  have h1 : (efApply2 b d σ hA hB).symDelta ≤ (fderivStepsCount d + 2) * fderivMaxFormSize d * M :=
    efApply2_symDelta_le b d σ M hM hσ hA hB
  have he : (pformToFrege σ E).formSize ≤ E.formSize * M :=
    pformToFrege_formSize_le σ M hM hσ E
  have hE : E.formSize ≤ fderivMaxFormSize d := by
    have hg := fderiv_goal_formSize_le d
    have hsub : E.formSize ≤ (A.imp (B.imp (C.imp E))).formSize := by
      simp [PForm.formSize]; omega
    exact le_trans hsub hg
  have hleE : (pformToFrege σ E).formSize ≤ fderivMaxFormSize d * M :=
    le_trans he (Nat.mul_le_mul_right M hE)
  have hImp : (efApply2 b d σ hA hB).builder.HasLine (efApply2 b d σ hA hB).idx
      ((pformToFrege σ C).imp (pformToFrege σ E)) := by
    simpa [pformToFrege] using (efApply2 b d σ hA hB).hasTarget
  have hfm : (EFStep.formula extDefs (efApply2 b d σ hA hB).builder.lines
      (EFStep.mp iC (efApply2 b d σ hA hB).idx)) = pformToFrege σ E := by
    simp only [EFStep.formula, hImp.2]
  dsimp only [efApply3, EFPushed.bind, efPushMp, efPushStep, EFPushed.cast]
  rw [hfm]
  calc
    (efApply2 b d σ hA hB).symDelta + (pformToFrege σ E).formSize
      ≤ (fderivStepsCount d + 2) * fderivMaxFormSize d * M + fderivMaxFormSize d * M :=
        Nat.add_le_add h1 hleE
    _ = (fderivStepsCount d + 3) * fderivMaxFormSize d * M := by ring

private def schemaStepsList : List Nat :=
  [ fderivStepsCount schIffRefl, fderivStepsCount schIffSymm, fderivStepsCount schIffTrans,
    fderivStepsCount schIffIntro, fderivStepsCount schIffMp, fderivStepsCount schIffMpr,
    fderivStepsCount schNotCongr, fderivStepsCount schAndCongr, fderivStepsCount schXorCongr,
    fderivStepsCount schXorComm, fderivStepsCount schXorAssoc, fderivStepsCount schXorZeroRight,
    fderivStepsCount schXorZeroLeft, fderivStepsCount schXorSelf, fderivStepsCount schXorOneNot,
    fderivStepsCount schXorNotLeft, fderivStepsCount schContradictSame,
    fderivStepsCount schXorOneElim, fderivStepsCount schAndComm, fderivStepsCount schAndAssoc,
    fderivStepsCount schAndZeroRight, fderivStepsCount schAndZeroLeft,
    fderivStepsCount schAndOneRight, fderivStepsCount schAndOneLeft, fderivStepsCount schAndIdem,
    fderivStepsCount schAndDistribXorLeft, fderivStepsCount schAndDistribXorRight,
    fderivStepsCount schDoubleNegIff, fderivStepsCount schClauseConsZero,
    fderivStepsCount schImpFalsity, fderivStepsCount schExtZeroCancel,
    fderivStepsCount schTopIffNotBot, fderivStepsCount schBoolZero, fderivStepsCount schCommZero,
    fderivStepsCount schOneSubSelf, fderivStepsCount schFalsumIffBot,
    fderivStepsCount schClauseNilElim, fderivStepsCount schXorSwapMiddle,
    fderivStepsCount schIffTopAndRight, fderivStepsCount schIffBotAndRight,
    fderivStepsCount schIffBotXorLeft, fderivStepsCount schIffBotXorRight,
    fderivStepsCount schIffTopNeg, fderivStepsCount schXorEqBot,
    fderivStepsCount schXorCancelEq, fderivStepsCount schIffBotNotTop,
    fderivStepsCount schClauseSingletonZero ]

private def schemaFormsList : List Nat :=
  [ fderivMaxFormSize schIffRefl, fderivMaxFormSize schIffSymm, fderivMaxFormSize schIffTrans,
    fderivMaxFormSize schIffIntro, fderivMaxFormSize schIffMp, fderivMaxFormSize schIffMpr,
    fderivMaxFormSize schNotCongr, fderivMaxFormSize schAndCongr, fderivMaxFormSize schXorCongr,
    fderivMaxFormSize schXorComm, fderivMaxFormSize schXorAssoc, fderivMaxFormSize schXorZeroRight,
    fderivMaxFormSize schXorZeroLeft, fderivMaxFormSize schXorSelf, fderivMaxFormSize schXorOneNot,
    fderivMaxFormSize schXorNotLeft, fderivMaxFormSize schContradictSame,
    fderivMaxFormSize schXorOneElim, fderivMaxFormSize schAndComm, fderivMaxFormSize schAndAssoc,
    fderivMaxFormSize schAndZeroRight, fderivMaxFormSize schAndZeroLeft,
    fderivMaxFormSize schAndOneRight, fderivMaxFormSize schAndOneLeft,
    fderivMaxFormSize schAndIdem, fderivMaxFormSize schAndDistribXorLeft,
    fderivMaxFormSize schAndDistribXorRight, fderivMaxFormSize schDoubleNegIff,
    fderivMaxFormSize schClauseConsZero, fderivMaxFormSize schImpFalsity,
    fderivMaxFormSize schExtZeroCancel, fderivMaxFormSize schTopIffNotBot,
    fderivMaxFormSize schBoolZero, fderivMaxFormSize schCommZero,
    fderivMaxFormSize schOneSubSelf, fderivMaxFormSize schFalsumIffBot,
    fderivMaxFormSize schClauseNilElim, fderivMaxFormSize schXorSwapMiddle,
    fderivMaxFormSize schIffTopAndRight, fderivMaxFormSize schIffBotAndRight,
    fderivMaxFormSize schIffBotXorLeft, fderivMaxFormSize schIffBotXorRight,
    fderivMaxFormSize schIffTopNeg, fderivMaxFormSize schXorEqBot,
    fderivMaxFormSize schXorCancelEq, fderivMaxFormSize schIffBotNotTop,
    fderivMaxFormSize schClauseSingletonZero ]

private theorem ex_schema_bounds :
    ∃ (S F : Nat), 3 ≤ S ∧ 1 ≤ F ∧
      (∀ (k : Nat) (hk : k < schemaStepsList.length), schemaStepsList[k] + 3 ≤ S) ∧
      (∀ (k : Nat) (hk : k < schemaFormsList.length), schemaFormsList[k] ≤ F) := by
  have hfold : ∀ (xs : List Nat) (init : Nat),
      init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons y rest ih =>
        intro init
        obtain ⟨hinit, hmem⟩ := ih (max init y)
        refine ⟨le_trans (le_max_left _ _) hinit, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact le_trans (le_max_right _ _) hinit
        · exact hmem x hrest
  refine ⟨3 + schemaStepsList.foldl max 0, schemaFormsList.foldl max 1,
    Nat.le_add_right 3 _, (hfold schemaFormsList 1).1, ?_, ?_⟩
  · intro k hk
    have hm := (hfold schemaStepsList 0).2 _ (List.getElem_mem hk)
    omega
  · intro k hk
    exact (hfold schemaFormsList 1).2 _ (List.getElem_mem hk)

/-- Fixed upper bound on `(fderivStepsCount d + 3)` across all schema instantiations. -/
noncomputable def cSchemaStep : Nat :=
  Classical.choose ex_schema_bounds

/-- Fixed upper bound on `fderivMaxFormSize d` across all schema instantiations. -/
noncomputable def cSchemaForm : Nat :=
  Classical.choose (Classical.choose_spec ex_schema_bounds)

/-- Uniform per-schema symbol constant for wire-level instantiations (`M ≤ 41`). -/
noncomputable def cWireSym : Nat :=
  cSchemaStep * cSchemaForm * 41

/-- Uniform constant upper bound on steps emitted by a single wire-algebra lemma. -/
noncomputable def cRuleStep : Nat :=
  16 * cSchemaStep

/-- Uniform constant upper bound on symbol size emitted by a single wire-algebra lemma. -/
noncomputable def cRuleSym : Nat :=
  16 * cWireSym

/-- Parametric symbol upper bound for arbitrary-size formula lemmas (`M`-scaled). -/
noncomputable def cRuleSymM (M : Nat) : Nat :=
  16 * (cSchemaStep * cSchemaForm * M)

private theorem cRuleSymM_le_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) : cRuleSymM M₁ ≤ cRuleSymM M₂ :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

/-- Two-slot wire substitution (`0 ↦ φ₀, 1 ↦ φ₁`) used by schema applications. -/
@[simp] def inst2 {N : Nat} (φ₀ φ₁ : FregeFormula N) : Nat → FregeFormula N
  | 0 => φ₀
  | _ => φ₁

/-- Three-slot wire substitution (`0 ↦ φ₀, 1 ↦ φ₁, 2 ↦ φ₂`). -/
@[simp] def inst3 {N : Nat} (φ₀ φ₁ φ₂ : FregeFormula N) : Nat → FregeFormula N
  | 0 => φ₀
  | 1 => φ₁
  | _ => φ₂

/-- Four-slot wire substitution (`0 ↦ φ₀, 1 ↦ φ₁, 2 ↦ φ₂, 3 ↦ φ₃`). -/
@[simp] def inst4 {N : Nat} (φ₀ φ₁ φ₂ φ₃ : FregeFormula N) : Nat → FregeFormula N
  | 0 => φ₀
  | 1 => φ₁
  | 2 => φ₂
  | _ => φ₃

/-- If all substituted slots have `formSize ≤ M`, then `inst2` does too. -/
theorem inst2_formSize_le {N : Nat} {φ₀ φ₁ : FregeFormula N} {M : Nat}
    (h0 : φ₀.formSize ≤ M) (h1 : φ₁.formSize ≤ M) :
    ∀ v, (inst2 φ₀ φ₁ v).formSize ≤ M
  | 0 => h0
  | _ + 1 => h1

/-- If all substituted slots have `formSize ≤ M`, then `inst3` does too. -/
theorem inst3_formSize_le {N : Nat} {φ₀ φ₁ φ₂ : FregeFormula N} {M : Nat}
    (h0 : φ₀.formSize ≤ M) (h1 : φ₁.formSize ≤ M) (h2 : φ₂.formSize ≤ M) :
    ∀ v, (inst3 φ₀ φ₁ φ₂ v).formSize ≤ M
  | 0 => h0
  | 1 => h1
  | _ + 2 => h2

/-- If all substituted slots have `formSize ≤ M`, then `inst4` does too. -/
theorem inst4_formSize_le {N : Nat} {φ₀ φ₁ φ₂ φ₃ : FregeFormula N} {M : Nat}
    (h0 : φ₀.formSize ≤ M) (h1 : φ₁.formSize ≤ M) (h2 : φ₂.formSize ≤ M) (h3 : φ₃.formSize ≤ M) :
    ∀ v, (inst4 φ₀ φ₁ φ₂ φ₃ v).formSize ≤ M
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ + 3 => h3

private theorem cSchemaBounds_spec :
    3 ≤ cSchemaStep ∧ 1 ≤ cSchemaForm ∧
      (∀ (k : Nat) (hk : k < schemaStepsList.length), schemaStepsList[k] + 3 ≤ cSchemaStep) ∧
      (∀ (k : Nat) (hk : k < schemaFormsList.length), schemaFormsList[k] ≤ cSchemaForm) :=
  Classical.choose_spec (Classical.choose_spec ex_schema_bounds)

private theorem schStep_le {φ : PForm} {d : FDeriv [] φ} (k : Nat)
    (hk : k < schemaStepsList.length) (heq : (schemaStepsList[k]'hk) = fderivStepsCount d) :
    fderivStepsCount d + 3 ≤ cSchemaStep :=
  heq ▸ cSchemaBounds_spec.2.2.1 k hk

private theorem schForm_le {φ : PForm} {d : FDeriv [] φ} (k : Nat)
    (hk : k < schemaFormsList.length) (heq : (schemaFormsList[k]'hk) = fderivMaxFormSize d) :
    fderivMaxFormSize d ≤ cSchemaForm :=
  heq ▸ cSchemaBounds_spec.2.2.2 k hk

/-- Fixed `1 ≤ cSchemaForm`. -/
private theorem one_le_cSchemaForm : 1 ≤ cSchemaForm :=
  cSchemaBounds_spec.2.1

private theorem cSchemaStep_pos : 3 ≤ cSchemaStep :=
  cSchemaBounds_spec.1

/-- Constant variable instantiation mapping all variables to `φ₀`. -/
@[simp] def inst1 {N : Nat} (φ₀ : FregeFormula N) : Nat → FregeFormula N
  | _ => φ₀

/-- Every variable under `inst1` has `formSize ≤ M` when `φ₀.formSize ≤ M`. -/
theorem inst1_formSize_le {N : Nat} {φ₀ : FregeFormula N} {M : Nat} (h0 : φ₀.formSize ≤ M) :
    ∀ v, (inst1 φ₀ v).formSize ≤ M := fun _ => h0

/-- Lift an extension definition from `n + e1` variables to `n + (e1 + e2)` variables. -/
def liftExtAdd {n e1 e2 : Nat} : FregeFormula (n + e1) → FregeFormula (n + (e1 + e2))
  | .var v => .var ⟨v.val, by omega⟩
  | .falsum => .falsum
  | .imp φ ψ => .imp (liftExtAdd φ) (liftExtAdd ψ)

/-- Lifting an extension definition preserves `formSize`. -/
@[simp] theorem formSize_liftExtAdd {n e1 e2 : Nat} (φ : FregeFormula (n + e1)) :
    (liftExtAdd (e2 := e2) φ).formSize = φ.formSize := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp φ ψ ih1 ih2 => simp [liftExtAdd, FregeFormula.formSize, ih1, ih2]

private theorem formulaUsesVarsLt_liftExtAdd {n e1 e2 k : Nat} (φ : FregeFormula (n + e1)) :
    formulaUsesVarsLt k (liftExtAdd (e2 := e2) φ) = formulaUsesVarsLt k φ := by
  induction φ with
  | var v => rfl
  | falsum => rfl
  | imp φ ψ ih1 ih2 => simp [liftExtAdd, formulaUsesVarsLt, ih1, ih2]

private theorem extDefsValid_append {n m : Nat}
    (xs ys : List (FregeFormula (n + m))) (idx : Nat) :
    extDefsValid n m idx (xs ++ ys) =
      (extDefsValid n m idx xs && extDefsValid n m (idx + xs.length) ys) := by
  induction xs generalizing idx with
  | nil => simp [extDefsValid]
  | cons φ rest ih =>
      simp only [List.cons_append, extDefsValid, List.length_cons]
      rw [ih (idx + 1)]
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [hidx, Bool.and_assoc]

private theorem extDefsValid_liftExtAdd {n e1 e2 : Nat} (xs : List (FregeFormula (n + e1)))
    (idx : Nat) :
    extDefsValid n (e1 + e2) idx (xs.map (liftExtAdd (e2 := e2))) =
      extDefsValid n e1 idx xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.map_cons, extDefsValid, formulaUsesVarsLt_liftExtAdd, ih]

end PropositionalHelpers

section WireCircuits

/-- Boolean Tseitin gate over previously allocated wire indices (`ℕ`). -/
inductive GateDef where
  | const0
  | const1
  | not (a : Nat)
  | and (a b : Nat)
  | xor (a b : Nat)
  deriving DecidableEq, Repr

/-- Acyclicity predicate requiring all wire inputs of a `GateDef` to be `< limit`. -/
def GateDef.wellFormed (limit : Nat) : GateDef → Bool
  | .const0 => true
  | .const1 => true
  | .not a => decide (a < limit)
  | .and a b => decide (a < limit) && decide (b < limit)
  | .xor a b => decide (a < limit) && decide (b < limit)

/-- Render a `GateDef` into a `FregeFormula N` using `varAt`. -/
def GateDef.toFrege {N : Nat} : GateDef → FregeFormula N
  | .const0 => .falsum
  | .const1 => efTop
  | .not a => (varAt a).neg
  | .and a b => efAnd (varAt a) (varAt b)
  | .xor a b => efXor (varAt a) (varAt b)

/-- Syntactic size of `GateDef.const0.toFrege` is `1`. -/
@[simp] theorem formSize_gateDef_const0 {N : Nat} :
    (GateDef.const0.toFrege (N := N)).formSize = 1 := rfl

/-- Syntactic size of `GateDef.const1.toFrege` is `3`. -/
@[simp] theorem formSize_gateDef_const1 {N : Nat} :
    (GateDef.const1.toFrege (N := N)).formSize = 3 := rfl

/-- Syntactic size of `(GateDef.not a).toFrege` is `3`. -/
@[simp] theorem formSize_gateDef_not {N a : Nat} :
    ((GateDef.not a).toFrege (N := N)).formSize = 3 := by
  simp [GateDef.toFrege, FregeFormula.neg, FregeFormula.formSize]

/-- Syntactic size of `(GateDef.and a b).toFrege` is `7`. -/
@[simp] theorem formSize_gateDef_and {N a b : Nat} :
    ((GateDef.and a b).toFrege (N := N)).formSize = 7 := by
  simp [GateDef.toFrege, efAnd, FregeFormula.neg, FregeFormula.formSize]

/-- Syntactic size of `(GateDef.xor a b).toFrege` is `9`. -/
@[simp] theorem formSize_gateDef_xor {N a b : Nat} :
    ((GateDef.xor a b).toFrege (N := N)).formSize = 9 := by
  simp [GateDef.toFrege, efXor, FregeFormula.neg, FregeFormula.formSize]

/-- Every Tseitin `GateDef.toFrege` has syntactic formula size at most `9`. -/
theorem formSize_gateDef_le {N : Nat} (g : GateDef) : (g.toFrege (N := N)).formSize ≤ 9 := by
  cases g <;> simp

private theorem formulaUsesVarsLt_varAt {N k w : Nat} (hw : w < k) :
    formulaUsesVarsLt k (varAt (N := N) w) = true := by
  dsimp only [varAt]
  split_ifs with hlt
  · simp [formulaUsesVarsLt, hw]
  · rfl

private theorem formulaUsesVarsLt_gateDef {N k : Nat} {g : GateDef}
    (hg : g.wellFormed k = true) :
    formulaUsesVarsLt k (g.toFrege (N := N)) = true := by
  cases g with
  | const0 => rfl
  | const1 => simp [GateDef.toFrege, efTop, formulaUsesVarsLt]
  | not a =>
      simp only [GateDef.wellFormed, decide_eq_true_eq] at hg
      simp only [GateDef.toFrege, FregeFormula.neg, formulaUsesVarsLt, Bool.and_true]
      exact formulaUsesVarsLt_varAt hg
  | and a b =>
      simp only [GateDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hg
      simp only [GateDef.toFrege, efAnd, FregeFormula.neg, formulaUsesVarsLt, Bool.and_true]
      simp [formulaUsesVarsLt_varAt hg.1, formulaUsesVarsLt_varAt hg.2]
  | xor a b =>
      simp only [GateDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hg
      simp only [GateDef.toFrege, efXor, FregeFormula.neg, formulaUsesVarsLt, Bool.and_true]
      have ha := formulaUsesVarsLt_varAt (N := N) hg.1
      have hb := formulaUsesVarsLt_varAt (N := N) hg.2
      simp [ha, hb]

/-- Acyclic Tseitin circuit builder extending `N₀` pre-existing wires. -/
structure CircBuilder (N₀ : Nat) where
  gates : List GateDef
  wf : ∀ (j : Nat) (hj : j < gates.length), (gates[j]).wellFormed (N₀ + j) = true

/-- Total wire count `N₀ + c.gates.length` of a `CircBuilder`. -/
def CircBuilder.numWires {N₀ : Nat} (c : CircBuilder N₀) : Nat :=
  N₀ + c.gates.length

/-- Empty `CircBuilder` over `N₀` initial wires. -/
def CircBuilder.empty (N₀ : Nat) : CircBuilder N₀ where
  gates := []
  wf _ hj := by simp at hj

private theorem addGate_wf {N₀ : Nat} (c : CircBuilder N₀) (g : GateDef)
    (hg : g.wellFormed (N₀ + c.gates.length) = true) :
    ∀ (j : Nat) (hj : j < (c.gates ++ [g]).length),
      ((c.gates ++ [g]).get ⟨j, hj⟩).wellFormed (N₀ + j) = true := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < c.gates.length
  · rw [List.get_eq_getElem, List.getElem_append_left hlt]
    exact c.wf j hlt
  · have heq : j = c.gates.length := by omega
    subst heq
    simp [List.get_eq_getElem, hg]

/-- Append one well-formed gate `g` to `c`, returning the updated builder and fresh wire `N₀ + c.gates.length`. -/
def CircBuilder.addGate {N₀ : Nat} (c : CircBuilder N₀) (g : GateDef)
    (hg : g.wellFormed (N₀ + c.gates.length) = true) :
    CircBuilder N₀ × Nat :=
  ({ gates := c.gates ++ [g], wf := fun j hj => by
      simpa [List.get_eq_getElem] using addGate_wf c g hg j hj },
    N₀ + c.gates.length)

/-- Extension relation recording that `c'` preserves every gate allocated in `c`. -/
structure CircExtends {N₀ : Nat} (c c' : CircBuilder N₀) : Prop where
  len_le : c.gates.length ≤ c'.gates.length
  get_eq : ∀ (j : Nat) (hj : j < c.gates.length),
    c'.gates[j]'(Nat.lt_of_lt_of_le hj len_le) = c.gates[j]

/-- Reflexivity of `CircExtends`. -/
theorem CircExtends.refl {N₀ : Nat} (c : CircBuilder N₀) : CircExtends c c :=
  ⟨le_rfl, fun _ _ => rfl⟩

/-- Transitivity of `CircExtends`. -/
theorem CircExtends.trans {N₀ : Nat} {c₁ c₂ c₃ : CircBuilder N₀}
    (h12 : CircExtends c₁ c₂) (h23 : CircExtends c₂ c₃) : CircExtends c₁ c₃ :=
  ⟨le_trans h12.len_le h23.len_le, fun j hj => by
    have h2 := h12.get_eq j hj
    have h3 := h23.get_eq j (Nat.lt_of_lt_of_le hj h12.len_le)
    exact h3.trans h2⟩

/-- `addGate` extends the circuit. -/
theorem CircBuilder.addGate_extends {N₀ : Nat} (c : CircBuilder N₀) (g : GateDef)
    (hg : g.wellFormed (N₀ + c.gates.length) = true) :
    CircExtends c (c.addGate g hg).1 := by
  refine ⟨by simp [CircBuilder.addGate], fun j hj => ?_⟩
  exact List.getElem_append_left hj

/-- Monotonicity of wire bounds under `CircExtends`. -/
theorem CircExtends.lt_numWires {N₀ : Nat} {c c' : CircBuilder N₀} (h : CircExtends c c')
    {w : Nat} (hw : w < c.numWires) : w < c'.numWires := by
  dsimp only [CircBuilder.numWires] at hw ⊢
  have := h.len_le
  omega

/-- Combined extension-definition list obtained by lifting `oldDefs` and appending `c.gates`. -/
def combinedExtDefs {n ext0 : Nat} (oldDefs : List (FregeFormula (n + ext0)))
    (c : CircBuilder (n + ext0)) : List (FregeFormula (n + (ext0 + c.gates.length))) :=
  oldDefs.map (liftExtAdd (e2 := c.gates.length)) ++
    c.gates.map (GateDef.toFrege (N := n + (ext0 + c.gates.length)))

/-- Length of `combinedExtDefs` equals `ext0 + c.gates.length`. -/
theorem combinedExtDefs_length {n ext0 : Nat} (oldDefs : List (FregeFormula (n + ext0)))
    (hLen : oldDefs.length = ext0) (c : CircBuilder (n + ext0)) :
    (combinedExtDefs oldDefs c).length = ext0 + c.gates.length := by
  simp [combinedExtDefs, hLen]

/-- `combinedExtDefs` satisfies `extDefsValid n (ext0 + c.gates.length) 0`. -/
theorem combinedExtDefs_valid {n ext0 : Nat} (oldDefs : List (FregeFormula (n + ext0)))
    (hLen : oldDefs.length = ext0) (hVal : extDefsValid n ext0 0 oldDefs = true)
    (c : CircBuilder (n + ext0)) :
    extDefsValid n (ext0 + c.gates.length) 0 (combinedExtDefs oldDefs c) = true := by
  unfold combinedExtDefs
  rw [extDefsValid_append]
  have h1 : extDefsValid n (ext0 + c.gates.length) 0
      (oldDefs.map (liftExtAdd (e2 := c.gates.length))) = true := by
    rw [extDefsValid_liftExtAdd]
    exact hVal
  have h2 : ∀ (gs : List GateDef) (k : Nat),
      (∀ (j : Nat) (hj : j < gs.length),
        (gs[j]).wellFormed ((n + ext0) + (k + j)) = true) →
      extDefsValid n (ext0 + c.gates.length) (ext0 + k)
        (gs.map (GateDef.toFrege (N := n + (ext0 + c.gates.length)))) = true := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g rest ih =>
        intro k hwf
        simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · have hg0 := hwf 0 (by simp)
          have hk : n + (ext0 + k) = (n + ext0) + (k + 0) := by omega
          rw [hk]
          exact formulaUsesVarsLt_gateDef hg0
        · have hidx : ext0 + k + 1 = ext0 + (k + 1) := by omega
          rw [hidx]
          apply ih (k + 1)
          intro j hj
          have hj' : j + 1 < (g :: rest).length := Nat.succ_lt_succ hj
          have hwf' := hwf (j + 1) hj'
          have hk : (n + ext0) + (k + (j + 1)) = (n + ext0) + ((k + 1) + j) := by omega
          rw [← hk]
          exact hwf'
  have h2' := h2 c.gates 0 fun j hj => by simpa using c.wf j hj
  have hlenMap : 0 + (oldDefs.map (liftExtAdd (e2 := c.gates.length))).length = ext0 + 0 := by
    simp [hLen]
  rw [hlenMap]
  simp only [Bool.and_eq_true]
  exact ⟨h1, h2'⟩

/-- Every extension formula in `combinedExtDefs` has bounded symbol sum. -/
theorem efLinesSymbolSum_combinedExtDefs {n ext0 : Nat}
    (oldDefs : List (FregeFormula (n + ext0))) (c : CircBuilder (n + ext0)) :
    efLinesSymbolSum (combinedExtDefs oldDefs c) ≤
      efLinesSymbolSum oldDefs + 9 * c.gates.length := by
  have hApp : ∀ (xs ys : List (FregeFormula (n + (ext0 + c.gates.length)))),
      efLinesSymbolSum (xs ++ ys) = efLinesSymbolSum xs + efLinesSymbolSum ys := by
    intro xs ys
    induction ys using List.reverseRecOn with
    | nil => simp [efLinesSymbolSum]
    | append_singleton ys y ih =>
        rw [← List.append_assoc, efLinesSymbolSum_append_singleton,
          efLinesSymbolSum_append_singleton, ih, Nat.add_assoc]
  have hMapOld : efLinesSymbolSum (oldDefs.map (liftExtAdd (e2 := c.gates.length))) =
      efLinesSymbolSum oldDefs := by
    induction oldDefs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
        rw [List.map_append, List.map_singleton, efLinesSymbolSum_append_singleton,
          efLinesSymbolSum_append_singleton, ih, formSize_liftExtAdd]
  have hMapNew : ∀ gs : List GateDef,
      efLinesSymbolSum (gs.map (GateDef.toFrege (N := n + (ext0 + c.gates.length)))) ≤
        9 * gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => simp [efLinesSymbolSum]
    | append_singleton gs g ih =>
        rw [List.map_append, List.map_singleton, efLinesSymbolSum_append_singleton,
          List.length_append, List.length_singleton]
        have hg := formSize_gateDef_le (N := n + (ext0 + c.gates.length)) g
        omega
  unfold combinedExtDefs
  rw [hApp, hMapOld]
  exact Nat.add_le_add_left (hMapNew c.gates) _

end WireCircuits

section WireEFEngine

/-- Predicate asserting that wire `w` holds gate `g` in `c`. -/
def IsGateAt {N₀ : Nat} (c : CircBuilder N₀) (w : Nat) (g : GateDef) : Prop :=
  ∃ (j : Nat) (hj : j < c.gates.length), w = N₀ + j ∧ c.gates[j] = g

/-- Monotonicity of `IsGateAt` under `CircExtends`. -/
theorem IsGateAt.mono {N₀ : Nat} {c c' : CircBuilder N₀} (h : CircExtends c c')
    {w : Nat} {g : GateDef} (hw : IsGateAt c w g) : IsGateAt c' w g := by
  rcases hw with ⟨j, hj, rfl, hget⟩
  refine ⟨j, Nat.lt_of_lt_of_le hj h.len_le, rfl, ?_⟩
  rw [h.get_eq j hj, hget]

/-- Every gate wire `w` satisfies `w < c.numWires`. -/
theorem IsGateAt.lt {N₀ : Nat} {c : CircBuilder N₀} {w : Nat} {g : GateDef}
    (hw : IsGateAt c w g) : w < c.numWires := by
  rcases hw with ⟨j, hj, rfl, _⟩
  dsimp only [CircBuilder.numWires]
  omega

/-- Append a `const0` gate to `c`. -/
def circConst0 {N₀ : Nat} (c : CircBuilder N₀) : CircBuilder N₀ × Nat :=
  c.addGate .const0 rfl

/-- Append a `const1` gate to `c`. -/
def circConst1 {N₀ : Nat} (c : CircBuilder N₀) : CircBuilder N₀ × Nat :=
  c.addGate .const1 rfl

/-- Append a `not a` gate to `c`. -/
def circNot {N₀ : Nat} (c : CircBuilder N₀) (a : Nat) (ha : a < c.numWires) :
    CircBuilder N₀ × Nat :=
  c.addGate (.not a) (by simp [GateDef.wellFormed]; exact ha)

/-- Append an `and a b` gate to `c`. -/
def circAnd {N₀ : Nat} (c : CircBuilder N₀) (a b : Nat)
    (ha : a < c.numWires) (hb : b < c.numWires) : CircBuilder N₀ × Nat :=
  c.addGate (.and a b) (by
    simp only [GateDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha, hb⟩)

/-- Append a `xor a b` gate to `c`. -/
def circXor {N₀ : Nat} (c : CircBuilder N₀) (a b : Nat)
    (ha : a < c.numWires) (hb : b < c.numWires) : CircBuilder N₀ × Nat :=
  c.addGate (.xor a b) (by
    simp only [GateDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha, hb⟩)

/-- Prove `IsGateAt` for the fresh wire added by `CircBuilder.addGate`. -/
theorem addGate_isGateAt {N₀ : Nat} (c : CircBuilder N₀) (g : GateDef)
    (hg : g.wellFormed (N₀ + c.gates.length) = true) :
    IsGateAt (c.addGate g hg).1 (c.addGate g hg).2 g := by
  refine ⟨c.gates.length, by simp [CircBuilder.addGate], rfl, ?_⟩
  simp [CircBuilder.addGate]

/-- Appending one gate increases `c.gates.length` by `1`. -/
theorem addGate_gate_count {N₀ : Nat} (c : CircBuilder N₀) (g : GateDef)
    (hg : g.wellFormed (N₀ + c.gates.length) = true) :
    (c.addGate g hg).1.gates.length = c.gates.length + 1 := by
  simp [CircBuilder.addGate]

/-- An `EFBuilder` state paired with pre-derived defining biconditionals for every gate in `c`. -/
structure WireCtx {n ext0 : Nat} (hyps : List (FregeFormula n))
    (oldDefs : List (FregeFormula (n + ext0))) (c : CircBuilder (n + ext0)) where
  b : EFBuilder hyps (combinedExtDefs oldDefs c)
  gateLine : Nat → Nat
  gateOk : ∀ (j : Nat) (hj : j < c.gates.length),
    b.HasLine (gateLine j) (efIff (varAt ((n + ext0) + j)) (c.gates[j].toFrege))

/-- Proof obligation returning an updated `WireCtx` and target formula line index with bounds. -/
structure WirePushed {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (φ : FregeFormula (n + (ext0 + c.gates.length))) where
  out : WireCtx hyps oldDefs c
  idx : Nat
  hasTarget : out.b.HasLine idx φ
  preserve : ∀ {i ψ}, ctx.b.HasLine i ψ → out.b.HasLine i ψ
  stepDelta : Nat
  symDelta : Nat
  stepsBound : out.b.steps.length ≤ ctx.b.steps.length + stepDelta
  symBound : efLinesSymbolSum out.b.lines ≤ efLinesSymbolSum ctx.b.lines + symDelta

/-- Wrap an `EFPushed ctx.b φ` result into `WirePushed ctx φ`. -/
def EFPushed.toWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : EFPushed ctx.b φ) : WirePushed ctx φ where
  out :=
    { b := p.builder
      gateLine := ctx.gateLine
      gateOk := fun j hj => p.preserve (ctx.gateOk j hj) }
  idx := p.idx
  hasTarget := p.hasTarget
  preserve := p.preserve
  stepDelta := p.stepDelta
  symDelta := p.symDelta
  stepsBound := p.stepsBound
  symBound := p.symBound

/-- Compose two sequential `WirePushed` proofs, adding step and symbol deltas. -/
def WirePushed.bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (q : WirePushed p.out ψ) : WirePushed ctx ψ where
  out := q.out
  idx := q.idx
  hasTarget := q.hasTarget
  preserve := fun h => q.preserve (p.preserve h)
  stepDelta := p.stepDelta + q.stepDelta
  symDelta := p.symDelta + q.symDelta
  stepsBound := by have := p.stepsBound; have := q.stepsBound; omega
  symBound := by have := p.symBound; have := q.symBound; omega

/-- Weaken the step and symbol delta bounds on a `WirePushed` result. -/
def WirePushed.weaken {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (s' y' : Nat) (hs : p.stepDelta ≤ s') (hy : p.symDelta ≤ y') :
    WirePushed ctx φ where
  out := p.out
  idx := p.idx
  hasTarget := p.hasTarget
  preserve := p.preserve
  stepDelta := s'
  symDelta := y'
  stepsBound := le_trans p.stepsBound (Nat.add_le_add_left hs _)
  symBound := le_trans p.symBound (Nat.add_le_add_left hy _)

/-- Step-delta equation for `WirePushed.weaken`. -/
@[simp] theorem WirePushed.stepDelta_weaken {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (s' y' : Nat) (hs : p.stepDelta ≤ s') (hy : p.symDelta ≤ y') :
    (p.weaken s' y' hs hy).stepDelta = s' := rfl

/-- Rewrite the target formula of a `WirePushed` along `h : φ = ψ` preserving deltas. -/
def WirePushed.cast {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (h : φ = ψ) : WirePushed ctx ψ where
  out := p.out
  idx := p.idx
  hasTarget := h ▸ p.hasTarget
  preserve := p.preserve
  stepDelta := p.stepDelta
  symDelta := p.symDelta
  stepsBound := p.stepsBound
  symBound := p.symBound

/-- Symbol-delta equation for `WirePushed.weaken`. -/
@[simp] theorem WirePushed.symDelta_weaken {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (s' y' : Nat) (hs : p.stepDelta ≤ s') (hy : p.symDelta ≤ y') :
    (p.weaken s' y' hs hy).symDelta = y' := rfl

/-- Step-delta equation for `WirePushed.bind`. -/
@[simp] theorem WirePushed.stepDelta_bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (q : WirePushed p.out ψ) :
    (p.bind q).stepDelta = p.stepDelta + q.stepDelta := rfl

/-- Symbol-delta equation for `WirePushed.bind`. -/
@[simp] theorem WirePushed.symDelta_bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (q : WirePushed p.out ψ) :
    (p.bind q).symDelta = p.symDelta + q.symDelta := rfl

private theorem varAt_eq_var_add {n ext0 g k : Nat} (hlt : n + (ext0 + k) < n + (ext0 + g)) :
    (FregeFormula.var ⟨n + (ext0 + k), hlt⟩ : FregeFormula (n + (ext0 + g))) =
      varAt ((n + ext0) + k) := by
  have hk' : (n + ext0) + k < n + (ext0 + g) := by omega
  simp only [varAt, hk', ↓reduceDIte]
  exact congrArg FregeFormula.var (Fin.ext (Nat.add_assoc n ext0 k).symm)

private theorem combinedExtDefs_getD {n ext0 : Nat}
    (oldDefs : List (FregeFormula (n + ext0))) (hLen : oldDefs.length = ext0)
    (c : CircBuilder (n + ext0)) (j : Nat) (hj : j < c.gates.length) :
    (combinedExtDefs oldDefs c).getD (ext0 + j) .falsum = c.gates[j].toFrege := by
  unfold combinedExtDefs
  have hL : (oldDefs.map (liftExtAdd (e2 := c.gates.length))).length = ext0 := by
    simp [hLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL,
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

private def efInitWireCtxAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    (oldDefs : List (FregeFormula (n + ext0))) (hLen : oldDefs.length = ext0)
    (c : CircBuilder (n + ext0)) (b0 : EFBuilder hyps (combinedExtDefs oldDefs c)) :
    ∀ (k : Nat) (hk : k ≤ c.gates.length),
      Σ' (b : EFBuilder hyps (combinedExtDefs oldDefs c)) (gateLine : Nat → Nat),
        (∀ j (hj : j < k), b.HasLine (gateLine j)
          (efIff (varAt ((n + ext0) + j)) (c.gates[j]'(Nat.lt_of_lt_of_le hj hk)).toFrege)) ∧
        (∀ {i φ}, b0.HasLine i φ → b.HasLine i φ) ∧
        b.steps.length ≤ b0.steps.length + k * (2 * cSchemaStep) ∧
        efLinesSymbolSum b.lines ≤ efLinesSymbolSum b0.lines + k * (2 * cWireSym)
  | 0, _ =>
      ⟨b0, fun _ => 0, fun _ hj => by omega, fun h => h, by simp, by simp⟩
  | k + 1, hk =>
      let ⟨b1, gl1, hok1, hpres1, hst1, hsy1⟩ := efInitWireCtxAux oldDefs hLen c b0 k (by omega)
      let g := c.gates[k]'(by omega)
      have hExtLen : ext0 + k < (combinedExtDefs oldDefs c).length := by
        rw [combinedExtDefs_length oldDefs hLen c]; omega
      let rFwd := efPushExtFwd b1 (ext0 + k) (by omega) hExtLen
      let rBwd := efPushExtBwd rFwd.builder (ext0 + k) (by omega) hExtLen
      have hgDef : (combinedExtDefs oldDefs c).getD (ext0 + k) .falsum = g.toFrege :=
        combinedExtDefs_getD oldDefs hLen c k (by omega)
      have hvar : (FregeFormula.var ⟨n + (ext0 + k), by omega⟩ :
          FregeFormula (n + (ext0 + c.gates.length))) = varAt ((n + ext0) + k) :=
        varAt_eq_var_add (by omega)
      let σ := inst2 (varAt ((n + ext0) + k)) g.toFrege
      have hFwdLine : rBwd.builder.HasLine rFwd.idx (pformToFrege σ (v0.imp v1)) := by
        have h1 := rBwd.preserve rFwd.hasTarget
        have h1' : rBwd.builder.HasLine rFwd.idx ((varAt ((n + ext0) + k)).imp g.toFrege) := by
          simpa only [hvar, hgDef] using h1
        simpa [σ, v0, v1, pformToFrege, inst2] using h1'
      have hBwdLine : rBwd.builder.HasLine rBwd.idx (pformToFrege σ (v1.imp v0)) := by
        have h1 := rBwd.hasTarget
        have h1' : rBwd.builder.HasLine rBwd.idx (g.toFrege.imp (varAt ((n + ext0) + k))) := by
          simpa only [hvar, hgDef] using h1
        simpa [σ, v0, v1, pformToFrege, inst2] using h1'
      let rIff := efApply2 rBwd.builder schIffIntro σ hFwdLine hBwdLine
      have hIffLine : rIff.builder.HasLine rIff.idx
          (efIff (varAt ((n + ext0) + k)) g.toFrege) := by
        simpa [σ, v0, v1, pformToFrege, inst2] using rIff.hasTarget
      have hstep : rIff.stepDelta ≤ cSchemaStep := by
        have h1 := efApply2_stepDelta_le rBwd.builder schIffIntro σ hFwdLine hBwdLine
        have h2 : fderivStepsCount schIffIntro + 3 ≤ cSchemaStep :=
          schStep_le 3 (by decide) rfl
        dsimp only [rIff]
        omega
      have hsym : rIff.symDelta ≤ cWireSym := by
        have hM : ∀ v, (σ v).formSize ≤ 41 := inst2_formSize_le (by simp)
          (le_trans (formSize_gateDef_le _) (by decide))
        have h1 := efApply2_symDelta_le rBwd.builder schIffIntro σ 41 (by decide) hM
          hFwdLine hBwdLine
        have h2 : fderivStepsCount schIffIntro + 3 ≤ cSchemaStep :=
          schStep_le 3 (by decide) rfl
        have hm1 : fderivStepsCount schIffIntro + 2 ≤ cSchemaStep := by omega
        have hm2 : fderivMaxFormSize schIffIntro ≤ cSchemaForm :=
          schForm_le 3 (by decide) rfl
        have hprod := Nat.mul_le_mul_right 41 (Nat.mul_le_mul hm1 hm2)
        exact le_trans h1 hprod
      have hrfwd_sym : rFwd.symDelta ≤ 12 := by
        dsimp only [rFwd, efPushExtFwd, EFPushed.cast, efPushStep]
        rw [EFStep.formula]
        have hlt : ext0 + k < ext0 + c.gates.length := by omega
        simp only [hlt, ↓reduceDIte, varAt_eq_var_add, hgDef, FregeFormula.formSize, formSize_varAt]
        have := formSize_gateDef_le (N := n + (ext0 + c.gates.length)) g
        omega
      have hrbwd_sym : rBwd.symDelta ≤ 12 := by
        dsimp only [rBwd, efPushExtBwd, EFPushed.cast, efPushStep]
        rw [EFStep.formula]
        have hlt : ext0 + k < ext0 + c.gates.length := by omega
        simp only [hlt, ↓reduceDIte, varAt_eq_var_add, hgDef, FregeFormula.formSize, formSize_varAt]
        have := formSize_gateDef_le (N := n + (ext0 + c.gates.length)) g
        omega
      have h12 : 24 ≤ cWireSym := by
        have h1 := cSchemaStep_pos
        have h2 := one_le_cSchemaForm
        have hc : 3 * 1 * 41 ≤ cSchemaStep * cSchemaForm * 41 :=
          Nat.mul_le_mul_right 41 (Nat.mul_le_mul h1 h2)
        exact le_trans (by decide) hc
      ⟨ rIff.builder,
        fun j => if j = k then rIff.idx else gl1 j,
        fun j hj => by
          by_cases hjk : j = k
          · subst hjk
            simpa using hIffLine
          · have hlt : j < k := by omega
            have h0 := hok1 j hlt
            have h1 := rFwd.preserve h0
            have h2 := rBwd.preserve h1
            have h3 := rIff.preserve h2
            simpa [hjk] using h3,
        fun h => rIff.preserve (rBwd.preserve (rFwd.preserve (hpres1 h))),
        by
          have hb1 := rFwd.stepsBound; have hb2 := rBwd.stepsBound; have hb3 := rIff.stepsBound
          have hc1 : rFwd.stepDelta = 1 := rfl
          have hc2 : rBwd.stepDelta = 1 := rfl
          have hc3 := cSchemaStep_pos
          rw [Nat.add_mul, Nat.one_mul]
          omega,
        by
          have hb1 := rFwd.symBound; have hb2 := rBwd.symBound; have hb3 := rIff.symBound
          rw [Nat.add_mul, Nat.one_mul]
          omega ⟩

/-- Initialize a `WireCtx` by proving the defining biconditionals of every gate in `c`. -/
def efInitWireCtx {n ext0 : Nat} {hyps : List (FregeFormula n)}
    (oldDefs : List (FregeFormula (n + ext0))) (hLen : oldDefs.length = ext0)
    (c : CircBuilder (n + ext0)) (b0 : EFBuilder hyps (combinedExtDefs oldDefs c)) :
    Σ' ctx : WireCtx hyps oldDefs c,
      (∀ {i φ}, b0.HasLine i φ → ctx.b.HasLine i φ) ∧
      ctx.b.steps.length ≤ b0.steps.length + c.gates.length * (2 * cSchemaStep) ∧
      efLinesSymbolSum ctx.b.lines ≤ efLinesSymbolSum b0.lines + c.gates.length * (2 * cWireSym) :=
  let ⟨b, gl, hok, hpres, hst, hsy⟩ := efInitWireCtxAux oldDefs hLen c b0 c.gates.length le_rfl
  ⟨ { b := b, gateLine := gl, gateOk := hok }, hpres, hst, hsy ⟩

/-- Derive a formula using a closed `PForm` schema under an arbitrary-size substitution `≤ M`. -/
def efWireApply0M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A : PForm} (d : FDeriv [] A)
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length))) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) :
    WirePushed ctx (pformToFrege σ A) :=
  let y := cSchemaStep * cSchemaForm * M
  have h1 : (efPushFDeriv ctx.b σ d).stepDelta ≤ cSchemaStep := by
    have := efPushFDeriv_stepDelta_le ctx.b σ d; omega
  have h2 : (efPushFDeriv ctx.b σ d).symDelta ≤ y := by
    have hy := efPushFDeriv_symDelta_le ctx.b σ M hM hσ d
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efPushFDeriv ctx.b σ d).toWire ctx).weaken cSchemaStep y h1 h2

/-- Derive `B` from `A` via `d : FDeriv [] (A.imp B)` under an arbitrary-size substitution `≤ M`. -/
def efWireApply1M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B : PForm} (d : FDeriv [] (A.imp B))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length))) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) {iA : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A)) :
    WirePushed ctx (pformToFrege σ B) :=
  let y := cSchemaStep * cSchemaForm * M
  have h1 : (efApply1 ctx.b d σ hA).stepDelta ≤ cSchemaStep := by
    have := efApply1_stepDelta_le ctx.b d σ hA; omega
  have h2 : (efApply1 ctx.b d σ hA).symDelta ≤ y := by
    have hy := efApply1_symDelta_le ctx.b d σ M hM hσ hA
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efApply1 ctx.b d σ hA).toWire ctx).weaken cSchemaStep y h1 h2

/-- Derive `C` from `A, B` via `d : FDeriv [] (A.imp (B.imp C))` with size bound `≤ M`. -/
def efWireApply2M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C)))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length))) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) {iA iB : Nat}
    (hA : ctx.b.HasLine iA (pformToFrege σ A)) (hB : ctx.b.HasLine iB (pformToFrege σ B)) :
    WirePushed ctx (pformToFrege σ C) :=
  let y := cSchemaStep * cSchemaForm * M
  have h1 : (efApply2 ctx.b d σ hA hB).stepDelta ≤ cSchemaStep := by
    have := efApply2_stepDelta_le ctx.b d σ hA hB; omega
  have h2 : (efApply2 ctx.b d σ hA hB).symDelta ≤ y := by
    have hy := efApply2_symDelta_le ctx.b d σ M hM hσ hA hB
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efApply2 ctx.b d σ hA hB).toWire ctx).weaken cSchemaStep y h1 h2

/-- Derive `E` from `A, B, C` via `d : FDeriv [] (A.imp (B.imp (C.imp E)))` with size `≤ M`. -/
def efWireApply3M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B C E : PForm}
    (d : FDeriv [] (A.imp (B.imp (C.imp E))))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length))) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) {iA iB iC : Nat}
    (hA : ctx.b.HasLine iA (pformToFrege σ A)) (hB : ctx.b.HasLine iB (pformToFrege σ B))
    (hC : ctx.b.HasLine iC (pformToFrege σ C)) :
    WirePushed ctx (pformToFrege σ E) :=
  let y := cSchemaStep * cSchemaForm * M
  have h1 : (efApply3 ctx.b d σ hA hB hC).stepDelta ≤ cSchemaStep := by
    have := efApply3_stepDelta_le ctx.b d σ hA hB hC; omega
  have h2 : (efApply3 ctx.b d σ hA hB hC).symDelta ≤ y := by
    have hy := efApply3_symDelta_le ctx.b d σ M hM hσ hA hB hC
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul hs hf))
  ((efApply3 ctx.b d σ hA hB hC).toWire ctx).weaken cSchemaStep y h1 h2

/-- Apply a zero-premise schema inside `WireCtx`, weakening to uniform bounds `cSchemaStep`, `cWireSym`. -/
def efWireApply0 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A : PForm} (d : FDeriv [] A)
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (hσ : ∀ v, (σ v).formSize ≤ 41) :
    WirePushed ctx (pformToFrege σ A) :=
  efWireApply0M ctx d hs hf σ 41 (by decide) hσ

/-- Apply a one-premise schema inside `WireCtx`. -/
def efWireApply1 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B : PForm} (d : FDeriv [] (A.imp B))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (hσ : ∀ v, (σ v).formSize ≤ 41)
    {iA : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A)) :
    WirePushed ctx (pformToFrege σ B) :=
  efWireApply1M ctx d hs hf σ 41 (by decide) hσ hA

/-- Apply a two-premise schema inside `WireCtx`. -/
def efWireApply2 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C)))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (hσ : ∀ v, (σ v).formSize ≤ 41)
    {iA iB : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A))
    (hB : ctx.b.HasLine iB (pformToFrege σ B)) :
    WirePushed ctx (pformToFrege σ C) :=
  efWireApply2M ctx d hs hf σ 41 (by decide) hσ hA hB

/-- Apply a three-premise schema inside `WireCtx`. -/
def efWireApply3 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B C E : PForm}
    (d : FDeriv [] (A.imp (B.imp (C.imp E))))
    (hs : fderivStepsCount d + 3 ≤ cSchemaStep) (hf : fderivMaxFormSize d ≤ cSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (hσ : ∀ v, (σ v).formSize ≤ 41)
    {iA iB iC : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A))
    (hB : ctx.b.HasLine iB (pformToFrege σ B))
    (hC : ctx.b.HasLine iC (pformToFrege σ C)) :
    WirePushed ctx (pformToFrege σ E) :=
  efWireApply3M ctx d hs hf σ 41 (by decide) hσ hA hB hC

/-- Look up the pre-derived defining biconditional `varAt w ↔ g.toFrege` in `0` steps. -/
def efUnfoldGate {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w : Nat} {g : GateDef} (hw : IsGateAt c w g) :
    WirePushed ctx (efIff (varAt w) g.toFrege) :=
  let j := w - (n + ext0)
  have hj : j < c.gates.length := by
    rcases hw with ⟨j0, hj0, rfl, _⟩
    dsimp only [j]; omega
  have hweq : (n + ext0) + j = w := by
    rcases hw with ⟨j0, _, rfl, _⟩
    dsimp only [j]; omega
  have hgeq : c.gates[j]'hj = g := by
    rcases hw with ⟨j0, hj0, h1, h2⟩
    have hj_eq : j = j0 := by dsimp only [j]; omega
    subst hj_eq
    exact h2
  { out := ctx
    idx := ctx.gateLine j
    hasTarget := by
      have h := ctx.gateOk j hj
      rwa [hweq, hgeq] at h
    preserve := fun h => h
    stepDelta := 0
    symDelta := 0
    stepsBound := Nat.le_add_right _ _
    symBound := Nat.le_add_right _ _ }

/-- Derive `φ ↔ φ` for any formula `φ` of size `≤ 41`. -/
def efFormIffRefl {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff φ φ) :=
  efWireApply0 ctx schIffRefl (schStep_le 0 (by decide) rfl) (schForm_le 0 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Symmetry of `efIff` for formulas of size `≤ 41`. -/
def efFormIffSymm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {i : Nat} (hi : ctx.b.HasLine i (efIff φ ψ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) :
    WirePushed ctx (efIff ψ φ) :=
  efWireApply1 ctx schIffSymm (schStep_le 1 (by decide) rfl) (schForm_le 1 (by decide) rfl)
    (inst2 φ ψ) (inst2_formSize_le hφ hψ) hi

/-- Transitivity of `efIff` for formulas of size `≤ 41`. -/
def efFormIffTrans {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ χ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ ψ)) (h2 : ctx.b.HasLine i2 (efIff ψ χ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) (hχ : χ.formSize ≤ 41) :
    WirePushed ctx (efIff φ χ) :=
  efWireApply2 ctx schIffTrans (schStep_le 2 (by decide) rfl) (schForm_le 2 (by decide) rfl)
    (inst3 φ ψ χ) (inst3_formSize_le hφ hψ hχ) h1 h2

/-- Reflexivity `varAt u ↔ varAt u`. -/
def efWireRefl {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    WirePushed ctx (efIff (varAt u) (varAt u)) :=
  efFormIffRefl ctx (varAt u) (by simp)

/-- Symmetry `varAt u ↔ varAt v` implies `varAt v ↔ varAt u`. -/
def efWireSymm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v i : Nat}
    (huv : ctx.b.HasLine i (efIff (varAt u) (varAt v))) :
    WirePushed ctx (efIff (varAt v) (varAt u)) :=
  efFormIffSymm ctx huv (by simp) (by simp)

/-- Transitivity `varAt u ↔ varAt v` and `varAt v ↔ varAt w`. -/
def efWireTrans {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v w i1 i2 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt u) (varAt v)))
    (h2 : ctx.b.HasLine i2 (efIff (varAt v) (varAt w))) :
    WirePushed ctx (efIff (varAt u) (varAt w)) :=
  efFormIffTrans ctx h1 h2 (by simp) (by simp) (by simp)

/-- Bridge `varAt u ↔ φ`, `φ ↔ ψ`, `varAt v ↔ ψ` into `varAt u ↔ varAt v` in `≤ cRuleStep`. -/
def efWireBridge {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v : Nat}
    {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 i3 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt u) φ))
    (h2 : ctx.b.HasLine i2 (efIff φ ψ))
    (h3 : ctx.b.HasLine i3 (efIff (varAt v) ψ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) :
    WirePushed ctx (efIff (varAt u) (varAt v)) :=
  let rSym := efFormIffSymm ctx h3 (by simp) hψ
  let rMid := efFormIffTrans rSym.out (rSym.preserve h2) rSym.hasTarget hφ hψ (by simp)
  let rFull := efFormIffTrans rMid.out (rMid.preserve (rSym.preserve h1)) rMid.hasTarget
    (by simp) hφ (by simp)
  have hst : (rSym.bind (rMid.bind rFull)).stepDelta ≤ 3 * cSchemaStep := by
    have heq : (rSym.bind (rMid.bind rFull)).stepDelta =
        cSchemaStep + (cSchemaStep + cSchemaStep) := rfl
    rw [heq]; omega
  have hsy : (rSym.bind (rMid.bind rFull)).symDelta ≤ 3 * cWireSym := by
    have heq : (rSym.bind (rMid.bind rFull)).symDelta =
        cWireSym + (cWireSym + cWireSym) := rfl
    rw [heq]; omega
  (rSym.bind (rMid.bind rFull)).weaken (3 * cSchemaStep) (3 * cWireSym) hst hsy

/-- Derive `(φ ⊕ φ) ↔ ⊥` for formulas of size `≤ 41`. -/
def efFormXorSelf {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff (efXor φ φ) .falsum) :=
  efWireApply0 ctx schXorSelf (schStep_le 13 (by decide) rfl) (schForm_le 13 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Derive `(⊥ ⊕ φ) ↔ φ` for formulas of size `≤ 41`. -/
def efFormXorZeroLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff (efXor .falsum φ) φ) :=
  efWireApply0 ctx schXorZeroLeft (schStep_le 12 (by decide) rfl) (schForm_le 12 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Derive `(φ ⊕ ⊥) ↔ φ` for formulas of size `≤ 41`. -/
def efFormXorZeroRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff (efXor φ .falsum) φ) :=
  efWireApply0 ctx schXorZeroRight (schStep_le 11 (by decide) rfl) (schForm_le 11 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Derive `((a ⊕ b) ⊕ (d ⊕ e)) ↔ ((a ⊕ d) ⊕ (b ⊕ e))` for formulas of size `≤ 41`. -/
def efFormXorSwapMiddle {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b d e : FregeFormula (n + (ext0 + c.gates.length)))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41)
    (hd : d.formSize ≤ 41) (he : e.formSize ≤ 41) :
    WirePushed ctx (efIff (efXor (efXor a b) (efXor d e)) (efXor (efXor a d) (efXor b e))) :=
  efWireApply0 ctx schXorSwapMiddle (schStep_le 37 (by decide) rfl) (schForm_le 37 (by decide) rfl)
    (inst4 a b d e) (inst4_formSize_le ha hb hd he)

/-- Derive `(φ ∧ ⊥) ↔ ⊥` for formulas of size `≤ 41`. -/
def efFormAndZeroRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff (efAnd φ .falsum) .falsum) :=
  efWireApply0 ctx schAndZeroRight (schStep_le 20 (by decide) rfl) (schForm_le 20 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Derive `(⊥ ∧ φ) ↔ ⊥` for formulas of size `≤ 41`. -/
def efFormAndZeroLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    WirePushed ctx (efIff (efAnd .falsum φ) .falsum) :=
  efWireApply0 ctx schAndZeroLeft (schStep_le 21 (by decide) rfl) (schForm_le 21 (by decide) rfl)
    (inst1 φ) (inst1_formSize_le hφ)

/-- Derive `(a ∧ (b ⊕ d)) ↔ ((a ∧ b) ⊕ (a ∧ d))` for formulas of size `≤ 41`. -/
def efFormAndDistribXorLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hd : d.formSize ≤ 41) :
    WirePushed ctx (efIff (efAnd a (efXor b d)) (efXor (efAnd a b) (efAnd a d))) :=
  efWireApply0 ctx schAndDistribXorLeft (schStep_le 25 (by decide) rfl)
    (schForm_le 25 (by decide) rfl) (inst3 a b d) (inst3_formSize_le ha hb hd)

/-- Derive `((a ⊕ b) ∧ d) ↔ ((a ∧ d) ⊕ (b ∧ d))` for formulas of size `≤ 41`. -/
def efFormAndDistribXorRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hd : d.formSize ≤ 41) :
    WirePushed ctx (efIff (efAnd (efXor a b) d) (efXor (efAnd a d) (efAnd b d))) :=
  efWireApply0 ctx schAndDistribXorRight (schStep_le 26 (by decide) rfl)
    (schForm_le 26 (by decide) rfl) (inst3 a b d) (inst3_formSize_le ha hb hd)

/-- Congruence of XOR on two formula pairs `(φ₁ ↔ φ₂, ψ₁ ↔ ψ₂ ↦ φ₁ ⊕ ψ₁ ↔ φ₂ ⊕ ψ₂)`. -/
def efFormXorCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂))
    (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    WirePushed ctx (efIff (efXor φ₁ ψ₁) (efXor φ₂ ψ₂)) :=
  efWireApply2 ctx schXorCongr (schStep_le 8 (by decide) rfl) (schForm_le 8 (by decide) rfl)
    (inst4 φ₁ ψ₁ φ₂ ψ₂) (inst4_formSize_le hφ₁ hψ₁ hφ₂ hψ₂) h1 h2

/-- Congruence of AND on two formula pairs `(φ₁ ↔ φ₂, ψ₁ ↔ ψ₂ ↦ φ₁ ∧ ψ₁ ↔ φ₂ ∧ ψ₂)`. -/
def efFormAndCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂))
    (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    WirePushed ctx (efIff (efAnd φ₁ ψ₁) (efAnd φ₂ ψ₂)) :=
  efWireApply2 ctx schAndCongr (schStep_le 7 (by decide) rfl) (schForm_le 7 (by decide) rfl)
    (inst4 φ₁ ψ₁ φ₂ ψ₂) (inst4_formSize_le hφ₁ hψ₁ hφ₂ hψ₂) h1 h2

/-- XOR gate congruence: `w₁ = a₁ ⊕ b₁`, `w₂ = a₂ ⊕ b₂`, `a₁ ↔ a₂`, `b₁ ↔ b₂` gives `w₁ ↔ w₂`. -/
def efWireXorCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w₁ w₂ a₁ b₁ a₂ b₂ i1 i2 : Nat}
    (gw1 : IsGateAt c w₁ (.xor a₁ b₁)) (gw2 : IsGateAt c w₂ (.xor a₂ b₂))
    (ha : ctx.b.HasLine i1 (efIff (varAt a₁) (varAt a₂)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b₁) (varAt b₂))) :
    WirePushed ctx (efIff (varAt w₁) (varAt w₂)) :=
  let rU1 := efUnfoldGate ctx gw1
  let rU2 := efUnfoldGate rU1.out gw2
  let rC := efFormXorCongr rU2.out
    (rU2.preserve (rU1.preserve ha)) (rU2.preserve (rU1.preserve hb))
    (by simp) (by simp) (by simp) (by simp)
  let rB := efWireBridge rC.out
    (rC.preserve (rU2.preserve rU1.hasTarget)) rC.hasTarget (rC.preserve rU2.hasTarget)
    (by simp) (by simp)
  (rU1.bind (rU2.bind (rC.bind rB))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + 3 * cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + 3 * cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- AND gate congruence: `w₁ = a₁ ∧ b₁`, `w₂ = a₂ ∧ b₂`, `a₁ ↔ a₂`, `b₁ ↔ b₂` gives `w₁ ↔ w₂`. -/
def efWireAndCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w₁ w₂ a₁ b₁ a₂ b₂ i1 i2 : Nat}
    (gw1 : IsGateAt c w₁ (.and a₁ b₁)) (gw2 : IsGateAt c w₂ (.and a₂ b₂))
    (ha : ctx.b.HasLine i1 (efIff (varAt a₁) (varAt a₂)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b₁) (varAt b₂))) :
    WirePushed ctx (efIff (varAt w₁) (varAt w₂)) :=
  let rU1 := efUnfoldGate ctx gw1
  let rU2 := efUnfoldGate rU1.out gw2
  let rC := efFormAndCongr rU2.out
    (rU2.preserve (rU1.preserve ha)) (rU2.preserve (rU1.preserve hb))
    (by simp) (by simp) (by simp) (by simp)
  let rB := efWireBridge rC.out
    (rC.preserve (rU2.preserve rU1.hasTarget)) rC.hasTarget (rC.preserve rU2.hasTarget)
    (by simp) (by simp)
  (rU1.bind (rU2.bind (rC.bind rB))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + 3 * cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + 3 * cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- `const0 ⊕ a ↔ a` on wires. -/
def efWireXorZeroLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor w0 a)) :
    WirePushed ctx (efIff (varAt w) (varAt a)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rZ := efWireApply1 rUw.out schIffBotXorLeft
    (schStep_le 40 (by decide) rfl) (schForm_le 40 (by decide) rfl)
    (inst2 (varAt w0) (varAt a)) (inst2_formSize_le (by simp) (by simp))
    (rUw.preserve rU0.hasTarget)
  let rT := efFormIffTrans rZ.out (rZ.preserve rUw.hasTarget) rZ.hasTarget
    (by simp) (by simp) (by simp [v1])
  (rU0.bind (rUw.bind (rZ.bind rT))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- `a ⊕ const0 ↔ a` on wires. -/
def efWireXorZeroRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor a w0)) :
    WirePushed ctx (efIff (varAt w) (varAt a)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rZ := efWireApply1 rUw.out schIffBotXorRight
    (schStep_le 41 (by decide) rfl) (schForm_le 41 (by decide) rfl)
    (inst2 (varAt a) (varAt w0)) (inst2_formSize_le (by simp) (by simp))
    (rUw.preserve rU0.hasTarget)
  let rT := efFormIffTrans rZ.out (rZ.preserve rUw.hasTarget) rZ.hasTarget
    (by simp) (by simp) (by simp [v0])
  (rU0.bind (rUw.bind (rZ.bind rT))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- `a ⊕ a ↔ const0` on wires. -/
def efWireXorSelf {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor a a)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rS := efWireApply0 rUw.out schXorSelf
    (schStep_le 13 (by decide) rfl) (schForm_le 13 (by decide) rfl)
    (inst1 (varAt a)) (inst1_formSize_le (by simp))
  let rB := efWireBridge rS.out
    (rS.preserve rUw.hasTarget) rS.hasTarget (rS.preserve (rUw.preserve rU0.hasTarget))
    (by simp) (by simp)
  (rU0.bind (rUw.bind (rS.bind rB))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + 3 * cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + 3 * cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- `(a ∧ a) ⊕ a ↔ const0` on wires (Boolean idempotence axiom). -/
def efWireBoolZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 aa w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gaa : IsGateAt c aa (.and a a))
    (gw : IsGateAt c w (.xor aa a)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUaa := efUnfoldGate rU0.out gaa
  let rUw := efUnfoldGate rUaa.out gw
  let rRa := efWireRefl rUw.out a
  let rCg := efFormXorCongr rRa.out
    (rRa.preserve (rUw.preserve rUaa.hasTarget)) rRa.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rBZ := efWireApply0 rCg.out schBoolZero
    (schStep_le 32 (by decide) rfl) (schForm_le 32 (by decide) rfl)
    (inst1 (varAt a)) (inst1_formSize_le (by simp))
  let rT1 := efFormIffTrans rBZ.out (rBZ.preserve rCg.hasTarget) rBZ.hasTarget
    (by simp) (by simp) (by simp)
  let rB := efWireBridge rT1.out
    (rT1.preserve (rBZ.preserve (rCg.preserve (rRa.preserve rUw.hasTarget))))
    rT1.hasTarget
    (rT1.preserve (rBZ.preserve (rCg.preserve (rRa.preserve (rUw.preserve (rUaa.preserve rU0.hasTarget))))))
    (by simp) (by simp)
  (rU0.bind (rUaa.bind (rUw.bind (rRa.bind (rCg.bind (rBZ.bind (rT1.bind rB))))))).weaken
    cRuleStep cRuleSym
    (by change 0 + (0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
          (cSchemaStep + 3 * cSchemaStep)))))) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (0 + (cWireSym + (cWireSym + (cWireSym +
          (cWireSym + 3 * cWireSym)))))) ≤ _; dsimp only [cRuleSym]; omega)

/-- `(a ∧ b) ⊕ (b ∧ a) ↔ const0` on wires (commutator axiom). -/
def efWireCommZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 ab ba w a b : Nat}
    (gw0 : IsGateAt c w0 .const0) (gab : IsGateAt c ab (.and a b))
    (gba : IsGateAt c ba (.and b a)) (gw : IsGateAt c w (.xor ab ba)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUab := efUnfoldGate rU0.out gab
  let rUba := efUnfoldGate rUab.out gba
  let rUw := efUnfoldGate rUba.out gw
  let rCg := efFormXorCongr rUw.out
    (rUw.preserve (rUba.preserve rUab.hasTarget)) (rUw.preserve rUba.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  let rCZ := efWireApply0 rCg.out schCommZero
    (schStep_le 33 (by decide) rfl) (schForm_le 33 (by decide) rfl)
    (inst2 (varAt a) (varAt b)) (inst2_formSize_le (by simp) (by simp))
  let rT1 := efFormIffTrans rCZ.out (rCZ.preserve rCg.hasTarget) rCZ.hasTarget
    (by simp) (by simp) (by simp)
  let rB := efWireBridge rT1.out
    (rT1.preserve (rCZ.preserve (rCg.preserve rUw.hasTarget)))
    rT1.hasTarget
    (rT1.preserve (rCZ.preserve (rCg.preserve (rUw.preserve (rUba.preserve (rUab.preserve rU0.hasTarget))))))
    (by simp) (by simp)
  (rU0.bind (rUab.bind (rUba.bind (rUw.bind (rCg.bind (rCZ.bind (rT1.bind rB))))))).weaken
    cRuleStep cRuleSym
    (by change 0 + (0 + (0 + (0 + (cSchemaStep + (cSchemaStep +
          (cSchemaStep + 3 * cSchemaStep)))))) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (0 + (0 + (cWireSym + (cWireSym +
          (cWireSym + 3 * cWireSym)))))) ≤ _; dsimp only [cRuleSym]; omega)

/-- Derive `(a ∧ const1) ↔ a` on wires (`≤ cRuleStep`, `≤ cRuleSym`). -/
def efWireAndOneRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.and a w1)) :
    WirePushed ctx (efIff (varAt w) (varAt a)) :=
  let rU1 := efUnfoldGate ctx gw1
  let rUw := efUnfoldGate rU1.out gw
  let rZ := efWireApply1 rUw.out schIffTopAndRight
    (schStep_le 38 (by decide) rfl) (schForm_le 38 (by decide) rfl)
    (inst2 (varAt a) (varAt w1)) (inst2_formSize_le (by simp) (by simp))
    (rUw.preserve rU1.hasTarget)
  let rT := efFormIffTrans rZ.out (rZ.preserve rUw.hasTarget) rZ.hasTarget
    (by simp) (by simp) (by simp)
  have hst : (rU1.bind (rUw.bind (rZ.bind rT))).stepDelta ≤ cRuleStep := by
    have heq : (rU1.bind (rUw.bind (rZ.bind rT))).stepDelta =
        0 + (0 + (cSchemaStep + cSchemaStep)) := rfl
    rw [heq]; dsimp only [cRuleStep]; omega
  have hsy : (rU1.bind (rUw.bind (rZ.bind rT))).symDelta ≤ cRuleSym := by
    have heq : (rU1.bind (rUw.bind (rZ.bind rT))).symDelta =
        0 + (0 + (cWireSym + cWireSym)) := rfl
    rw [heq]; dsimp only [cRuleSym]; omega
  (rU1.bind (rUw.bind (rZ.bind rT))).weaken cRuleStep cRuleSym hst hsy

/-- Derive `(const1 ∧ a) ↔ a` on wires (`≤ cRuleStep`, `≤ cRuleSym`). -/
def efWireAndOneLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.and w1 a)) :
    WirePushed ctx (efIff (varAt w) (varAt a)) :=
  let rU1 := efUnfoldGate ctx gw1
  let rUw := efUnfoldGate rU1.out gw
  let rRa := efWireRefl rUw.out a
  let rCg := efFormAndCongr rRa.out (rRa.preserve (rUw.preserve rU1.hasTarget)) rRa.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rA1 := efWireApply0 rCg.out schAndOneLeft
    (schStep_le 23 (by decide) rfl) (schForm_le 23 (by decide) rfl)
    (inst1 (varAt a)) (inst1_formSize_le (by simp))
  let rT1 := efFormIffTrans rA1.out (rA1.preserve rCg.hasTarget) rA1.hasTarget
    (by simp) (by simp) (by simp)
  let rT2 := efFormIffTrans rT1.out (rT1.preserve (rA1.preserve (rCg.preserve (rRa.preserve rUw.hasTarget))))
    rT1.hasTarget (by simp) (by simp) (by simp)
  have hst : (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rA1.bind (rT1.bind rT2)))))).stepDelta ≤ cRuleStep := by
    have heq : (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rA1.bind (rT1.bind rT2)))))).stepDelta =
        0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep))))) := rfl
    rw [heq]; dsimp only [cRuleStep]; omega
  have hsy : (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rA1.bind (rT1.bind rT2)))))).symDelta ≤ cRuleSym := by
    have heq : (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rA1.bind (rT1.bind rT2)))))).symDelta =
        0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym + cWireSym))))) := rfl
    rw [heq]; dsimp only [cRuleSym]; omega
  (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rA1.bind (rT1.bind rT2)))))).weaken
    cRuleStep cRuleSym hst hsy

/-- Derive `(a ∧ const0) ↔ const0` on wires (`≤ cRuleStep`, `≤ cRuleSym`). -/
def efWireAndZeroRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and a w0)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rZ := efWireApply1 rUw.out schIffBotAndRight
    (schStep_le 39 (by decide) rfl) (schForm_le 39 (by decide) rfl)
    (inst2 (varAt a) (varAt w0)) (inst2_formSize_le (by simp) (by simp))
    (rUw.preserve rU0.hasTarget)
  let rBr := efWireBridge rZ.out (rZ.preserve rUw.hasTarget) rZ.hasTarget
    (rZ.preserve (rUw.preserve rU0.hasTarget)) (by simp) (by simp)
  have hst : (rU0.bind (rUw.bind (rZ.bind rBr))).stepDelta ≤ cRuleStep := by
    have heq : (rU0.bind (rUw.bind (rZ.bind rBr))).stepDelta =
        0 + (0 + (cSchemaStep + 3 * cSchemaStep)) := rfl
    rw [heq]; dsimp only [cRuleStep]; omega
  have hsy : (rU0.bind (rUw.bind (rZ.bind rBr))).symDelta ≤ cRuleSym := by
    have heq : (rU0.bind (rUw.bind (rZ.bind rBr))).symDelta =
        0 + (0 + (cWireSym + 3 * cWireSym)) := rfl
    rw [heq]; dsimp only [cRuleSym]; omega
  (rU0.bind (rUw.bind (rZ.bind rBr))).weaken cRuleStep cRuleSym hst hsy

/-- Derive `(const0 ∧ a) ↔ const0` on wires (`≤ cRuleStep`, `≤ cRuleSym`). -/
def efWireAndZeroLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and w0 a)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rRa := efWireRefl rUw.out a
  let rCg := efFormAndCongr rRa.out (rRa.preserve (rUw.preserve rU0.hasTarget)) rRa.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rAZ := efWireApply0 rCg.out schAndZeroLeft
    (schStep_le 21 (by decide) rfl) (schForm_le 21 (by decide) rfl)
    (inst1 (varAt a)) (inst1_formSize_le (by simp))
  let rT1 := efFormIffTrans rAZ.out (rAZ.preserve rCg.hasTarget) rAZ.hasTarget
    (by simp) (by simp) (by simp)
  let rBr := efWireBridge rT1.out
    (rT1.preserve (rAZ.preserve (rCg.preserve (rRa.preserve rUw.hasTarget))))
    rT1.hasTarget
    (rT1.preserve (rAZ.preserve (rCg.preserve (rRa.preserve (rUw.preserve rU0.hasTarget)))))
    (by simp) (by simp)
  have hst : (rU0.bind (rUw.bind (rRa.bind (rCg.bind (rAZ.bind (rT1.bind rBr)))))).stepDelta ≤ cRuleStep := by
    have heq : (rU0.bind (rUw.bind (rRa.bind (rCg.bind (rAZ.bind (rT1.bind rBr)))))).stepDelta =
        0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + 3 * cSchemaStep))))) := rfl
    rw [heq]; dsimp only [cRuleStep]; omega
  have hsy : (rU0.bind (rUw.bind (rRa.bind (rCg.bind (rAZ.bind (rT1.bind rBr)))))).symDelta ≤ cRuleSym := by
    have heq : (rU0.bind (rUw.bind (rRa.bind (rCg.bind (rAZ.bind (rT1.bind rBr)))))).symDelta =
        0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym + 3 * cWireSym))))) := rfl
    rw [heq]; dsimp only [cRuleSym]; omega
  (rU0.bind (rUw.bind (rRa.bind (rCg.bind (rAZ.bind (rT1.bind rBr)))))).weaken
    cRuleStep cRuleSym hst hsy

/-- Apply modus ponens inside `WireCtx`. -/
def efWirePushMp {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {iImp iArg : Nat}
    {A B : FregeFormula (n + (ext0 + c.gates.length))}
    (hImp : ctx.b.HasLine iImp (A.imp B)) (hArg : ctx.b.HasLine iArg A) :
    WirePushed ctx B :=
  (efPushMp ctx.b hImp hArg).toWire ctx

/-- Introduce a lifted hypothesis `liftFormula (ext0 + c.gates.length) φ` inside `WireCtx`. -/
def efWirePushHyp {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula n) (hφ : φ ∈ hyps) :
    WirePushed ctx (liftFormula (ext0 + c.gates.length) φ) :=
  (efPushHyp ctx.b φ hφ).toWire ctx

/-- Derive `φ ↔ φ.neg.neg` for any formula `φ` of size `≤ M` (`1 ≤ M`). -/
def efWireDoubleNeg {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (hφ : φ.formSize ≤ M) :
    WirePushed ctx (efIff φ φ.neg.neg) :=
  efWireApply0M ctx schDoubleNegIff (schStep_le 27 (by decide) rfl)
    (schForm_le 27 (by decide) rfl) (inst1 φ) M hM (inst1_formSize_le hφ)

/-- Derive `varAt w ↔ varAt w1` when `w = ¬w0`, `w0 = const0`, `w1 = const1`. -/
def efWireNotConst0 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (gw : IsGateAt c w (.not w0)) :
    WirePushed ctx (efIff (varAt w) (varAt w1)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rU1 := efUnfoldGate rU0.out gw1
  let rUw := efUnfoldGate rU1.out gw
  let rNot := efWireApply1 rUw.out schIffTopNeg
    (schStep_le 42 (by decide) rfl) (schForm_le 42 (by decide) rfl)
    (inst1 (varAt w0)) (inst1_formSize_le (by simp))
    (rUw.preserve (rU1.preserve rU0.hasTarget))
  let rBr := efWireBridge rNot.out (rNot.preserve rUw.hasTarget) rNot.hasTarget
    (rNot.preserve (rUw.preserve rU1.hasTarget)) (by simp) (by simp)
  (rU0.bind (rU1.bind (rUw.bind (rNot.bind rBr)))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (0 + (cSchemaStep + 3 * cSchemaStep))) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (0 + (cWireSym + 3 * cWireSym))) ≤ _; dsimp only [cRuleSym]; omega)

/-- Derive `varAt w ↔ varAt w0` when `w = ¬w1`, `w0 = const0`, `w1 = const1`. -/
def efWireNotConst1 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (gw : IsGateAt c w (.not w1)) :
    WirePushed ctx (efIff (varAt w) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rU1 := efUnfoldGate rU0.out gw1
  let rUw := efUnfoldGate rU1.out gw
  let rNot := efWireApply1 rUw.out schIffBotNotTop
    (schStep_le 45 (by decide) rfl) (schForm_le 45 (by decide) rfl)
    (inst1 (varAt w1)) (inst1_formSize_le (by simp))
    (rUw.preserve rU1.hasTarget)
  let rBr := efWireBridge rNot.out (rNot.preserve rUw.hasTarget) rNot.hasTarget
    (rNot.preserve (rUw.preserve (rU1.preserve rU0.hasTarget))) (by simp) (by simp)
  (rU0.bind (rU1.bind (rUw.bind (rNot.bind rBr)))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (0 + (cSchemaStep + 3 * cSchemaStep))) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (0 + (cWireSym + 3 * cWireSym))) ≤ _; dsimp only [cRuleSym]; omega)

/-- Derive `.falsum` from `varAt w1 ↔ varAt w0` when `w0 = const0`, `w1 = const1`. -/
def efWireContradict {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 i : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (hEq : ctx.b.HasLine i (efIff (varAt w1) (varAt w0))) :
    WirePushed ctx .falsum :=
  let rU0 := efUnfoldGate ctx gw0
  let rU1 := efUnfoldGate rU0.out gw1
  let rBot := efFormIffTrans rU1.out (rU1.preserve (rU0.preserve hEq))
    (rU1.preserve rU0.hasTarget) (by simp) (by simp) (by simp)
  let rF := efWireApply2 rBot.out schContradictSame
    (schStep_le 16 (by decide) rfl) (schForm_le 16 (by decide) rfl)
    (inst1 (varAt w1)) (inst1_formSize_le (by simp))
    (rBot.preserve rU1.hasTarget) rBot.hasTarget
  (rU0.bind (rU1.bind (rBot.bind rF))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + cWireSym)) ≤ _; dsimp only [cRuleSym]; omega)

/-- Derive `efIff (varAt w) .falsum.neg` from `w = const1`. -/
def efWireTopIffNotBot {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1) :
    WirePushed ctx (efIff (varAt w1) FregeFormula.falsum.neg) :=
  let rU1 := efUnfoldGate ctx gw1
  let rTop := efWireApply0 rU1.out schTopIffNotBot
    (schStep_le 31 (by decide) rfl) (schForm_le 31 (by decide) rfl)
    (inst1 (varAt w1)) (inst1_formSize_le (by simp))
  let rT := efFormIffTrans rTop.out (rTop.preserve rU1.hasTarget) rTop.hasTarget
    (by simp) (by simp) (by simp)
  (rU1.bind (rTop.bind rT)).weaken cRuleStep cRuleSym
    (by change 0 + (cSchemaStep + cSchemaStep) ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + (cWireSym + cWireSym) ≤ _; dsimp only [cRuleSym]; omega)

/-- Cancel equal right summands: from `wXorA ↔ target`, `wXorB ↔ target`, `s1 ↔ s2`,
where `wXorA = wa ⊕ s1` and `wXorB = wb ⊕ s2`, derive `wa ↔ wb`. -/
def efWireXorEqCancel {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wa wb target s1 s2 wXorA wXorB : Nat}
    (ga : IsGateAt c wXorA (.xor wa s1)) (gb : IsGateAt c wXorB (.xor wb s2))
    {i1 i2 i3 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt wXorA) (varAt target)))
    (h2 : ctx.b.HasLine i2 (efIff (varAt wXorB) (varAt target)))
    (h3 : ctx.b.HasLine i3 (efIff (varAt s1) (varAt s2))) :
    WirePushed ctx (efIff (varAt wa) (varAt wb)) :=
  let rUa := efUnfoldGate ctx ga
  let rUb := efUnfoldGate rUa.out gb
  let rS1 := efFormIffSymm rUb.out (rUb.preserve rUa.hasTarget) (by simp) (by simp)
  let rAT := efFormIffTrans rS1.out rS1.hasTarget
    (rS1.preserve (rUb.preserve (rUa.preserve h1))) (by simp) (by simp) (by simp)
  let rS2 := efFormIffSymm rAT.out (rAT.preserve (rS1.preserve rUb.hasTarget))
    (by simp) (by simp)
  let rBT := efFormIffTrans rS2.out rS2.hasTarget
    (rS2.preserve (rAT.preserve (rS1.preserve (rUb.preserve (rUa.preserve h2)))))
    (by simp) (by simp) (by simp)
  let rRb := efWireRefl rBT.out wb
  let rS12 := rRb.preserve (rBT.preserve (rS2.preserve (rAT.preserve
    (rS1.preserve (rUb.preserve (rUa.preserve h3))))))
  let rCg := efFormXorCongr rRb.out rRb.hasTarget rS12 (by simp) (by simp) (by simp) (by simp)
  let rB1 := efFormIffTrans rCg.out rCg.hasTarget (rCg.preserve (rRb.preserve rBT.hasTarget))
    (by simp) (by simp) (by simp)
  let rA1 := rB1.preserve (rCg.preserve (rRb.preserve (rBT.preserve (rS2.preserve rAT.hasTarget))))
  let rCancel := efWireApply2 rB1.out schXorCancelEq
    (schStep_le 44 (by decide) rfl) (schForm_le 44 (by decide) rfl)
    (inst4 (varAt wa) (varAt s1) (varAt target) (varAt wb))
    (inst4_formSize_le (by simp) (by simp) (by simp) (by simp))
    rA1 rB1.hasTarget
  let rAll := rUa.bind (rUb.bind (rS1.bind (rAT.bind (rS2.bind
    (rBT.bind (rRb.bind (rCg.bind (rB1.bind rCancel))))))))
  rAll.weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep +
          (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep)))))))) ≤ _
        dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym +
          (cWireSym + (cWireSym + (cWireSym + cWireSym)))))))) ≤ _
        dsimp only [cRuleSym]; omega)

/-- From `wXor = wa ⊕ wb` and `wXor ↔ w0` (`const0`), derive `wa ↔ wb`. -/
def efWireXorEqBot {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 wXor wa wb i1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c wXor (.xor wa wb))
    (h1 : ctx.b.HasLine i1 (efIff (varAt wXor) (varAt w0))) :
    WirePushed ctx (efIff (varAt wa) (varAt wb)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rS := efFormIffSymm rUw.out rUw.hasTarget (by simp) (by simp)
  let rT1 := efFormIffTrans rS.out rS.hasTarget (rS.preserve (rUw.preserve (rU0.preserve h1)))
    (by simp) (by simp) (by simp)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget
    (rT1.preserve (rS.preserve (rUw.preserve rU0.hasTarget))) (by simp) (by simp) (by simp)
  let rEq := efWireApply1 rT2.out schXorEqBot
    (schStep_le 43 (by decide) rfl) (schForm_le 43 (by decide) rfl)
    (inst2 (varAt wa) (varAt wb)) (inst2_formSize_le (by simp) (by simp)) rT2.hasTarget
  (rU0.bind (rUw.bind (rS.bind (rT1.bind (rT2.bind rEq))))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep)))) ≤ _
        dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym + cWireSym)))) ≤ _
        dsimp only [cRuleSym]; omega)

/-- Introduce the defining biconditional `varAt (n + k) ↔ liftExtAdd oldDefs[k]` for
existing extension index `k < ext0`. -/
def efWireExtIff {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} (hLen : oldDefs.length = ext0)
    {c : CircBuilder (n + ext0)} (ctx : WireCtx hyps oldDefs c)
    (k : Nat) (hk : k < ext0) :
    WirePushed ctx (efIff (varAt (n + k)) (liftExtAdd (oldDefs[k]'(by omega)))) :=
  let φ := liftExtAdd (e2 := c.gates.length) (oldDefs[k]'(by omega))
  let M := φ.formSize + 5
  have hM : 1 ≤ M := by omega
  have hlenComb : k < (combinedExtDefs oldDefs c).length := by
    rw [combinedExtDefs_length oldDefs hLen c]; omega
  have hkExt : k < ext0 + c.gates.length := by omega
  have hgetD : (combinedExtDefs oldDefs c).getD k .falsum = φ := by
    unfold combinedExtDefs
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hLen]; omega),
      List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  have hvar : (FregeFormula.var ⟨n + k, by omega⟩ : FregeFormula (n + (ext0 + c.gates.length))) =
      varAt (n + k) := by
    have hk' : n + k < n + (ext0 + c.gates.length) := by omega
    simp [varAt, hk']
  let rFwd0 := (efPushExtFwd ctx.b k hkExt hlenComb).toWire ctx
  let rFwd : WirePushed ctx ((varAt (n + k)).imp φ) :=
    rFwd0.cast (by rw [hvar, hgetD])
  let rBwd0 := (efPushExtBwd rFwd.out.b k hkExt hlenComb).toWire rFwd.out
  let rBwd : WirePushed rFwd.out (φ.imp (varAt (n + k))) :=
    rBwd0.cast (by rw [hvar, hgetD])
  let rIff := efWireApply2M rBwd.out schIffIntro
    (schStep_le 3 (by decide) rfl) (schForm_le 3 (by decide) rfl)
    (inst2 (varAt (n + k)) φ) M hM (inst2_formSize_le (by simp [M]) (by omega))
    (rBwd.preserve rFwd.hasTarget) rBwd.hasTarget
  let rAll := rFwd.bind (rBwd.bind rIff)
  have hst : rAll.stepDelta ≤ cRuleStep := by
    have h3 : 3 ≤ cSchemaStep := cSchemaStep_pos
    change 1 + (1 + cSchemaStep) ≤ cRuleStep
    dsimp only [cRuleStep]; omega
  have hsy : rAll.symDelta ≤ cRuleSymM M := by
    have hS : 3 ≤ cSchemaStep := cSchemaStep_pos
    have hF : 1 ≤ cSchemaForm := one_le_cSchemaForm
    have h1 : 1 ≤ cSchemaStep * cSchemaForm := Nat.mul_pos (by omega) hF
    have hf1 : rFwd.symDelta ≤ M := by
      dsimp only [rFwd, rFwd0, WirePushed.cast, EFPushed.toWire, efPushExtFwd, efPushStep, EFPushed.cast]
      simp only [EFStep.formula, hkExt, ↓reduceDIte, hvar, hgetD, FregeFormula.formSize]
      simp [M]; omega
    have hf2 : rBwd.symDelta ≤ M := by
      dsimp only [rBwd, rBwd0, WirePushed.cast, EFPushed.toWire, efPushExtBwd, efPushStep, EFPushed.cast]
      simp only [EFStep.formula, hkExt, ↓reduceDIte, hvar, hgetD, FregeFormula.formSize]
      simp [M]; omega
    have hle : M ≤ cSchemaStep * cSchemaForm * M := by
      calc M = 1 * M := (Nat.one_mul M).symm
        _ ≤ cSchemaStep * cSchemaForm * M := Nat.mul_le_mul_right M h1
    have hsum : rAll.symDelta = rFwd.symDelta + (rBwd.symDelta + cSchemaStep * cSchemaForm * M) := rfl
    rw [hsum]
    dsimp only [cRuleSymM]; omega
  rAll.weaken cRuleStep (cRuleSymM M) hst hsy

/-- Derive `.falsum.imp (efIff (varAt w1) .falsum)` for empty clause `[]`. -/
def efWireClauseNilImp {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1) :
    WirePushed ctx ((.falsum : FregeFormula (n + (ext0 + c.gates.length))).imp
      (efIff (varAt w1) .falsum)) :=
  let rU1 := efUnfoldGate ctx gw1
  let rImp := efWireApply1 rU1.out schClauseNilElim
    (schStep_le 36 (by decide) rfl) (schForm_le 36 (by decide) rfl)
    (inst1 (varAt w1)) (inst1_formSize_le (by simp)) rU1.hasTarget
  (rU1.bind rImp).weaken cRuleStep cRuleSym
    (by change 0 + cSchemaStep ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + cWireSym ≤ _; dsimp only [cRuleSym]; omega)

/-- Inductive clause step: from `wOut = wLit ∧ wRest`, `wLit ↔ lF.neg`, `cF → (wRest ↔ ⊥)`,
derive `(lF.neg.imp cF) → (wOut ↔ ⊥)` under uniform size bound `M`. -/
def efWireClauseConsImp {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wLit wRest wOut iLit iRest : Nat}
    (gwOut : IsGateAt c wOut (.and wLit wRest))
    (lF cF : FregeFormula (n + (ext0 + c.gates.length)))
    (hLit : ctx.b.HasLine iLit (efIff (varAt wLit) lF.neg))
    (hRest : ctx.b.HasLine iRest (cF.imp (efIff (varAt wRest) .falsum)))
    (M : Nat) (hM : 1 ≤ M) (hlF : lF.formSize ≤ M) (hcF : cF.formSize ≤ M) :
    WirePushed ctx ((lF.neg.imp cF).imp (efIff (varAt wOut) .falsum)) :=
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => lF
    | 1 => cF
    | 2 => varAt wLit
    | 3 => varAt wRest
    | _ => varAt wOut
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ | _ | _ | _ <;> simp only [σ, formSize_varAt] <;> omega
  let rUw := efUnfoldGate ctx gwOut
  let rC := efWireApply3M rUw.out schClauseConsZero
    (schStep_le 28 (by decide) rfl) (schForm_le 28 (by decide) rfl)
    σ M hM hσ rUw.hasTarget (rUw.preserve hLit) (rUw.preserve hRest)
  (rUw.bind rC).weaken cRuleStep (cRuleSymM M)
    (by change 0 + cSchemaStep ≤ _; dsimp only [cRuleStep]; omega)
    (by change 0 + cSchemaStep * cSchemaForm * M ≤ _; dsimp only [cRuleSymM]; omega)

/-- Derive `varAt w ↔ (varAt a).neg` when `w1 = const1` and `w = w1 ⊕ a`. -/
def efWireXorOneNot {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.xor w1 a)) :
    WirePushed ctx (efIff (varAt w) (varAt a).neg) :=
  let rU1 := efUnfoldGate ctx gw1
  let rUw := efUnfoldGate rU1.out gw
  let rRa := efWireRefl rUw.out a
  let rCg := efFormXorCongr rRa.out (rRa.preserve (rUw.preserve rU1.hasTarget)) rRa.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rOne := efWireApply0 rCg.out schXorOneNot
    (schStep_le 14 (by decide) rfl) (schForm_le 14 (by decide) rfl)
    (inst1 (varAt a)) (inst1_formSize_le (by simp))
  let rT1 := efFormIffTrans rOne.out (rOne.preserve (rCg.preserve (rRa.preserve rUw.hasTarget)))
    (rOne.preserve rCg.hasTarget) (by simp) (by simp)
    (by simp [efXor, FregeFormula.neg, FregeFormula.formSize])
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rOne.hasTarget)
    (by simp) (by simp [efXor, FregeFormula.neg, FregeFormula.formSize]) (by simp)
  (rU1.bind (rUw.bind (rRa.bind (rCg.bind (rOne.bind (rT1.bind rT2)))))).weaken cRuleStep cRuleSym
    (by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep))))) ≤ _
        dsimp only [cRuleStep]; omega)
    (by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym + cWireSym))))) ≤ _
        dsimp only [cRuleSym]; omega)

/-- Singleton clause helper: from `wLit ↔ lF.neg`, derive `(lF.neg.imp ⊥) → (wLit ↔ ⊥)`. -/
def efWireClauseSingletonImp {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wLit iLit : Nat}
    (lF : FregeFormula (n + (ext0 + c.gates.length)))
    (hLit : ctx.b.HasLine iLit (efIff (varAt wLit) lF.neg))
    (M : Nat) (hM : 1 ≤ M) (hlF : lF.formSize ≤ M) :
    WirePushed ctx ((lF.neg.imp .falsum).imp (efIff (varAt wLit) .falsum)) :=
  let rC := efWireApply1M ctx schClauseSingletonZero
    (schStep_le 46 (by decide) rfl) (schForm_le 46 (by decide) rfl)
    (inst2 lF (varAt wLit)) M hM (inst2_formSize_le hlF (by simp; omega)) hLit
  rC.weaken cRuleStep (cRuleSymM M)
    (by change cSchemaStep ≤ _; dsimp only [cRuleStep]; omega)
    (by change cSchemaStep * cSchemaForm * M ≤ _; dsimp only [cRuleSymM]; omega)

/-- Implication falsity gate equivalence: from `w1 = const1`, `wNotPhi = w1 ⊕ wPhi`,
`wImp = wNotPhi ∧ wPsi`, `wPhi ↔ φ.neg`, `wPsi ↔ ψ.neg`, derive `varAt wImp ↔ (φ.imp ψ).neg`. -/
def efWireImpFalsity {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 wPhi wNotPhi wPsi wImp iPhi iPsi : Nat}
    (gw1 : IsGateAt c w1 .const1) (gwNot : IsGateAt c wNotPhi (.xor w1 wPhi))
    (gwImp : IsGateAt c wImp (.and wNotPhi wPsi))
    (φ ψ : FregeFormula (n + (ext0 + c.gates.length)))
    (hPhi : ctx.b.HasLine iPhi (efIff (varAt wPhi) φ.neg))
    (hPsi : ctx.b.HasLine iPsi (efIff (varAt wPsi) ψ.neg))
    (M : Nat) (hM : 1 ≤ M) (hφ : φ.formSize ≤ M) (hψ : ψ.formSize ≤ M)
    (hImpSz : (φ.imp ψ).neg.formSize ≤ M) :
    WirePushed ctx (efIff (varAt wImp) (φ.imp ψ).neg) :=
  let h10 : 1 ≤ M + 10 := by omega
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt wPhi
    | 1 => varAt wPsi
    | 2 => φ
    | _ => ψ
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ | _ | _ <;> simp only [σ, formSize_varAt] <;> omega
  let rUn := efWireXorOneNot ctx gw1 gwNot
  let rUi := efUnfoldGate rUn.out gwImp
  let rImp := efWireApply2M rUi.out schImpFalsity
    (schStep_le 29 (by decide) rfl) (schForm_le 29 (by decide) rfl)
    σ M hM hσ (rUi.preserve (rUn.preserve hPhi)) (rUi.preserve (rUn.preserve hPsi))
  let rR := efWireRefl rImp.out wPsi
  let rCg := efFormAndCongr rR.out
    (rR.preserve (rImp.preserve (rUi.preserve rUn.hasTarget))) rR.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rT1 := efWireApply2M rCg.out schIffTrans
    (schStep_le 2 (by decide) rfl) (schForm_le 2 (by decide) rfl)
    (inst3 (varAt wImp) (efAnd (varAt wNotPhi) (varAt wPsi))
      (efAnd (varAt wPhi).neg (varAt wPsi)))
    (M + 10) h10
    (inst3_formSize_le (by simp)
      (by simp [efAnd, FregeFormula.neg, FregeFormula.formSize])
      (by simp [efAnd, FregeFormula.neg, FregeFormula.formSize]))
    (rCg.preserve (rR.preserve (rImp.preserve rUi.hasTarget))) rCg.hasTarget
  let rT2 := efWireApply2M rT1.out schIffTrans
    (schStep_le 2 (by decide) rfl) (schForm_le 2 (by decide) rfl)
    (inst3 (varAt wImp) (efAnd (varAt wPhi).neg (varAt wPsi)) (φ.imp ψ).neg)
    (M + 10) h10
    (inst3_formSize_le (by simp)
      (by simp [efAnd, FregeFormula.neg, FregeFormula.formSize]) (by omega))
    rT1.hasTarget (rT1.preserve (rCg.preserve (rR.preserve rImp.hasTarget)))
  (rUn.bind (rUi.bind (rImp.bind (rR.bind (rCg.bind (rT1.bind rT2)))))).weaken
    (2 * cRuleStep) (2 * cRuleSymM (M + 41))
    (by have : 3 ≤ cSchemaStep := cSchemaStep_pos
        change cRuleStep + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
          (cSchemaStep + cSchemaStep))))) ≤ _
        dsimp only [cRuleStep]; omega)
    (by change cRuleSym + (0 + (cSchemaStep * cSchemaForm * M + (cWireSym + (cWireSym +
          (cSchemaStep * cSchemaForm * (M + 10) + cSchemaStep * cSchemaForm * (M + 10)))))) ≤ _
        have h1 : cSchemaStep * cSchemaForm * M ≤ cSchemaStep * cSchemaForm * (M + 41) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : cWireSym ≤ cSchemaStep * cSchemaForm * (M + 41) := by
          dsimp only [cWireSym]; exact Nat.mul_le_mul_left _ (by omega)
        have h3 : cSchemaStep * cSchemaForm * (M + 10) ≤ cSchemaStep * cSchemaForm * (M + 41) :=
          Nat.mul_le_mul_left _ (by omega)
        have h4 : cRuleSym ≤ cRuleSymM (M + 41) := by
          dsimp only [cRuleSym, cRuleSymM, cWireSym]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        dsimp only [cRuleSymM] at h4 ⊢; omega)

/-- Derive `varAt wOut ↔ varAt w0` for an extension axiom `(1 - x_{n+k}) ⊕ F(extDef)`
from `w1 = const1`, `wNot = w1 ⊕ (n+k)`, `wOut = wNot ⊕ wF`, `varAt (n+k) ↔ extDef`, and `wF ↔ extDef.neg`. -/
def efWireExtZeroCancel {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 wExt wNot wF wOut iExt iF : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (gwNot : IsGateAt c wNot (.xor w1 wExt)) (gwOut : IsGateAt c wOut (.xor wNot wF))
    (extDef : FregeFormula (n + (ext0 + c.gates.length)))
    (hExt : ctx.b.HasLine iExt (efIff (varAt wExt) extDef))
    (hF : ctx.b.HasLine iF (efIff (varAt wF) extDef.neg))
    (M : Nat) (hM : 1 ≤ M) (hextSz : extDef.formSize ≤ M) :
    WirePushed ctx (efIff (varAt wOut) (varAt w0)) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUn := efWireXorOneNot rU0.out gw1 gwNot
  let rUo := efUnfoldGate rUn.out gwOut
  let rCan := efWireApply2M rUo.out schExtZeroCancel
    (schStep_le 30 (by decide) rfl) (schForm_le 30 (by decide) rfl)
    (inst3 (varAt wExt) (varAt wF) extDef) M hM
    (inst3_formSize_le (by simp; omega) (by simp; omega) hextSz)
    (rUo.preserve (rUn.preserve (rU0.preserve hExt)))
    (rUo.preserve (rUn.preserve (rU0.preserve hF)))
  let rRf := efWireRefl rCan.out wF
  let rCg := efFormXorCongr rRf.out
    (rRf.preserve (rCan.preserve (rUo.preserve rUn.hasTarget))) rRf.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rT1 := efWireApply2M rCg.out schIffTrans
    (schStep_le 2 (by decide) rfl) (schForm_le 2 (by decide) rfl)
    (inst3 (varAt wOut) (efXor (varAt wNot) (varAt wF)) (efXor (varAt wExt).neg (varAt wF)))
    15 (by decide)
    (inst3_formSize_le (by simp)
      (by simp [efXor, FregeFormula.neg, FregeFormula.formSize])
      (by simp [efXor, FregeFormula.neg, FregeFormula.formSize]))
    (rCg.preserve (rRf.preserve (rCan.preserve rUo.hasTarget))) rCg.hasTarget
  let rT2 := efWireApply2M rT1.out schIffTrans
    (schStep_le 2 (by decide) rfl) (schForm_le 2 (by decide) rfl)
    (inst3 (varAt wOut) (efXor (varAt wExt).neg (varAt wF)) .falsum)
    15 (by decide)
    (inst3_formSize_le (by simp)
      (by simp [efXor, FregeFormula.neg, FregeFormula.formSize]) (by simp))
    rT1.hasTarget (rT1.preserve (rCg.preserve (rRf.preserve rCan.hasTarget)))
  let rS := efFormIffSymm rT2.out
    (rT2.preserve (rT1.preserve (rCg.preserve (rRf.preserve
      (rCan.preserve (rUo.preserve (rUn.preserve rU0.hasTarget)))))))
    (by simp) (by simp)
  let rT3 := efFormIffTrans rS.out (rS.preserve rT2.hasTarget) rS.hasTarget
    (by simp) (by simp) (by simp)
  (rU0.bind (rUn.bind (rUo.bind (rCan.bind (rRf.bind (rCg.bind (rT1.bind (rT2.bind (rS.bind rT3))))))))).weaken
    (2 * cRuleStep) (2 * cRuleSymM (M + 41))
    (by change 0 + (cRuleStep + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
          (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep)))))))) ≤ _
        dsimp only [cRuleStep]; omega)
    (by change 0 + (cRuleSym + (0 + (cSchemaStep * cSchemaForm * M + (cWireSym + (cWireSym +
          (cSchemaStep * cSchemaForm * 15 + (cSchemaStep * cSchemaForm * 15 +
            (cWireSym + cWireSym)))))))) ≤ _
        have h1 : cSchemaStep * cSchemaForm * M ≤ cSchemaStep * cSchemaForm * (M + 41) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : cWireSym ≤ cSchemaStep * cSchemaForm * (M + 41) := by
          dsimp only [cWireSym]; exact Nat.mul_le_mul_left _ (by omega)
        have h3 : cSchemaStep * cSchemaForm * 15 ≤ cSchemaStep * cSchemaForm * (M + 41) :=
          Nat.mul_le_mul_left _ (by omega)
        have h4 : cRuleSym ≤ cRuleSymM (M + 41) := by
          dsimp only [cRuleSym, cRuleSymM, cWireSym]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        dsimp only [cRuleSymM] at h4 ⊢; omega)

end WireEFEngine

end PNP.LiTzameretWang

end