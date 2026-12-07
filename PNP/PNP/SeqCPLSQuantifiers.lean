/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeqCPLSPi1AndInd

/-!
# Quantifier `SeqCPLS` Combinators (`scplsAllBL`..`scplsExSharpR`)

This module extends `PNP.SeqCPLSPi1AndInd` with the universal and existential quantifier witnessing
combinators for `SeqCPLS` over `Σ₂ᵇ` sequents:

1. **Renaming & `Σ₁ᵇ` Soundness Helpers:**
   - `evalPV1Pure_comp_shift3`: 3-variable weakening evaluation lemma.
   - `allΓCexBool_map_rename_succ`: renaming invariance of antecedent counterexample checking.
   - `s2CexBool_sigma1b_zero_false_implies_sat`: for every `Σ₁ᵇ` formula `φ`, `s2CexBool ρ w 0 φ = false`
     implies standard-model satisfaction `Sat ρ φ`.
   - `scplsRefuteLe`: shared false-branch refutation helper for bounded inequalities.
2. **Left & Right Universal Quantifier Rules:**
   - `scplsAllBL` and `scplsAllSharpL`: left bounded and sharp universal rules via `Pi1Solver` + `scplsCut`
     and `seqGetPV1Func` + `scplsBranch`.
   - `scplsAllBR`: right bounded universal rule via 2D even-hub / odd-worker `lexPackNat` DAG (`wMask = 0`)
     and `pi1ToS2Cex` helper leaves.
   - `scplsAllSharpR`: right sharp universal rule via `arrFitFn` + `anyPrefixS2CexFn` `lexPackNat` DAG
     accumulating `|t| + 1` trimmed `φ`-witnesses.
3. **Left & Right Existential Quantifier Rules:**
   - `scplsExLeftBounded`, `scplsExBL`, `scplsExSharpL`, `scplsExRightBounded`, `scplsExBR`, and
     `scplsExSharpR` over `Σ₂ᵇ` sequents.

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SeqCPLSQuantifiers

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  notBoolFn andBoolFn orBoolFn
  evalPV1Pure_iteFn evalPV1Pure_notBoolFn evalPV1Pure_andBoolFn evalPV1Pure_orBoolFn
open PNP.BoundedArithmeticCollapseCore hiding isSigma2b_of_isSigma1b
open PNP.BoundedArithHierarchyCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.ColoredPLSAndT22Core
open PNP.Sigma2bNormalForm
open PNP.SeqCPLSCombinators
open PNP.SeqCPLSPi1AndInd

attribute [local simp] evalPV1Pure_proj evalPV1Pure_zero consEnv_zero consEnv_succ

/-- Pure `PV₁` evaluation of a 3-variable weakened composition `.comp f (fun i => .proj i.succ.succ.succ)`. -/
@[simp] theorem evalPV1Pure_comp_shift3 {ctx : Nat} (f : PV1Func false ctx)
    (a b c : Nat) (ρ : Fin ctx → Nat) :
    evalPV1Pure (.comp f (fun i => .proj i.succ.succ.succ)) (consEnv a (consEnv b (consEnv c ρ))) =
      evalPV1Pure f ρ := by
  rw [evalPV1Pure_comp]; rfl

/-! ## Section 1: Universal Quantifiers, `Σ₂ᵇ`-Induction Chain, & Remaining `SeqCPLS` Rules -/

/-- Renaming invariance of `allΓCexBool` under `Fin.succ` weakening of the antecedent list `Γ`. -/
theorem allΓCexBool_map_rename_succ {ctx : Nat} (a : Nat) (ρ : Fin ctx → Nat) (u y : Nat) :
    ∀ Γ : List (BussForm ctx),
      allΓCexBool (Γ.map (·.rename Fin.succ)) (consEnv a ρ) u y = allΓCexBool Γ ρ u y
  | [] => rfl
  | φ :: Γ => by
      simp only [List.map_cons, allΓCexBool, s2CexBool_rename]
      rw [allΓCexBool_map_rename_succ a ρ (sndNat u) y Γ]
      rfl

/-- For every `Σ₁ᵇ` formula `φ`, if `s2CexBool ρ w 0 φ = false` then `Sat ρ φ` holds! -/
theorem s2CexBool_sigma1b_zero_false_implies_sat : ∀ {ctx : Nat} (φ : BussForm ctx)
    (ρ : Fin ctx → Nat) (w : Nat),
    IsSigma1b φ = true → s2CexBool ρ w 0 φ = false → Sat ρ φ
  | _, .bot, _, _, _, h => by simp [s2CexBool] at h
  | _, .top, _, _, _, _ => trivial
  | _, .eq t₁ t₂, ρ, _, _, h => by
      simp only [s2CexBool, decide_true, Bool.true_and, decide_eq_false_iff_not, not_not] at h
      exact h
  | _, .le t₁ t₂, ρ, _, _, h => by
      simp only [s2CexBool, decide_true, Bool.true_and, decide_eq_false_iff_not, not_not] at h
      exact h
  | _, .neg φ, ρ, _, h1, h => by
      have h0 : IsSigma0b φ = true := h1
      simp only [s2CexBool, h0, ite_true, decide_true, Bool.true_and] at h
      exact (evalSigma0b_iff_sat ρ (by exact h0 : IsSigma0b (.neg φ) = true)).mp (by simp [evalSigma0b, h])
  | _, .conj φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool, Bool.or_eq_false_iff] at h
      exact ⟨s2CexBool_sigma1b_zero_false_implies_sat φ ρ (fstNat w) h1.1 h.1,
        s2CexBool_sigma1b_zero_false_implies_sat ψ ρ (sndNat w) h1.2 h.2⟩
  | _, .disj φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      by_cases hf : fstNat w = 0
      · simp only [hf, ite_true] at h
        exact Or.inl (s2CexBool_sigma1b_zero_false_implies_sat φ ρ (sndNat w) h1.1 h)
      · simp only [hf, ite_false] at h
        exact Or.inr (s2CexBool_sigma1b_zero_false_implies_sat ψ ρ (sndNat w) h1.2 h)
  | _, .impl φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      by_cases hf : fstNat w = 0
      · simp only [hf, ite_true, h1.1, decide_true, Bool.true_and] at h
        intro hsat
        have ht := (evalSigma0b_iff_sat ρ h1.1).mpr hsat
        rw [h] at ht; cases ht
      · simp only [hf, ite_false] at h
        exact fun _ => s2CexBool_sigma1b_zero_false_implies_sat ψ ρ (sndNat w) h1.2 h
  | _, .exB t φ, ρ, w, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ evalTermPure ρ t
      · simp only [hle, ite_true] at h
        exact ⟨fstNat w, hle, s2CexBool_sigma1b_zero_false_implies_sat φ (consEnv (fstNat w) ρ)
          (sndNat w) h1 h⟩
      · simp only [hle, ite_false, decide_true] at h; cases h
  | _, .exSharp t φ, ρ, w, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ite_true] at h
        exact ⟨fstNat w, hle, s2CexBool_sigma1b_zero_false_implies_sat φ (consEnv (fstNat w) ρ)
          (sndNat w) h1 h⟩
      · simp only [hle, ite_false, decide_true] at h; cases h
  | _, .allSharp t φ, ρ, w, h1, h => by
      simp only [s2CexBool, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, not_exists,
        not_and] at h
      intro j hj
      have hfj : s2CexBool (consEnv j ρ) (seqGetNat w j) 0 φ = false := by
        cases hc : s2CexBool (consEnv j ρ) (seqGetNat w j) 0 φ with
        | false => rfl
        | true => exact False.elim (h j (Nat.lt_succ_of_le hj) hc)
      exact s2CexBool_sigma1b_zero_false_implies_sat φ (consEnv j ρ) (seqGetNat w j) h1 hfj
  | _, .allB _ _, _, _, h1, _ => by cases h1

/-- Shared false-branch helper: turns `P₁ : SeqCPLS Γ (.le a b :: Δ)` into
`SeqCPLS (.neg (.le a b) :: Γ') Δ` whenever `Γ ⊆ Γ'` via `uDrop`. -/
def scplsRefuteLe {ctx : Nat} {Γ Γ' Δ : List (BussForm ctx)} (a b : PV1Term false ctx)
    (P₁ : SeqCPLS Γ (.le a b :: Δ)) (uDrop : PV1Func false (ctx + 1))
    (hDrop : ∀ ρ u y, allΓCexBool Γ ρ (evalPV1Pure uDrop (consEnv u ρ)) y = true →
      allΓCexBool Γ' ρ u y = true) :
    SeqCPLS (.neg (.le a b) :: Γ') Δ :=
  let Δ₁ : List (BussForm ctx) := .le a b :: Δ
  scplsRefuteHead P₁ (.comp uDrop (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
    (andBoolFn (eqBFn (.proj 0) (.zero (ctx + 2)))
      (leBFn (.comp a.toFunc (fun i => .proj i.succ.succ))
        (.comp b.toFunc (fun i => .proj i.succ.succ))))
    (.zero (ctx + 1)) (.zero (ctx + 2))
    (fun ρ uW y h => by
      have harg : (fun i => evalPV1Pure (Fin.cases (sndFn (.proj 0)) (fun j => .proj j.succ) i)
          (consEnv uW ρ)) = consEnv (sndNat uW) ρ := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv uW ρ)
        | succ _ => rfl
      rw [evalPV1Pure_comp, harg] at h
      simp only [allΓCexBool, Bool.or_eq_true]
      exact Or.inr (hDrop ρ (sndNat uW) y h))
    (fun ρ uW y h => by
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero, evalPV1Pure_leBFn, evalPV1Pure_comp_shift2,
        evalPV1Pure_termToFunc_loc] at h
      by_cases hy0 : y = 0
      · by_cases hle : evalTermPure ρ a ≤ evalTermPure ρ b
        · simp only [allΓCexBool, s2CexBool, IsSigma0b, evalSigma0b, hy0, decide_true,
            ite_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl hle
        · simp [hy0, hle] at h
      · simp [hy0] at h)
    (fun ρ uW x hx hL hK hI => by
      have harg : (fun i => evalPV1Pure (Fin.cases (sndFn (.proj 0)) (fun j => .proj j.succ) i)
          (consEnv uW ρ)) = consEnv (sndNat uW) ρ := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv uW ρ)
        | succ _ => rfl
      rw [evalPV1Pure_comp, harg] at hx hL hK hI ⊢
      simp only [evalPV1Pure_zero]
      refine ⟨Nat.zero_le _, ?_⟩
      by_cases hle : evalTermPure ρ a ≤ evalTermPure ρ b
      · right
        simp [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_leBFn,
          evalPV1Pure_comp_shift2, evalPV1Pure_termToFunc_loc, hle]
      · left
        let u' := evalPV1Pure uDrop (consEnv (sndNat uW) ρ)
        obtain ⟨hs, _, hcex⟩ := P₁.delta_ok ρ u' x hx hL hK
        have h0 : s2CexBool ρ (evalPV1Pure P₁.leafWit (consEnv x (consEnv u' ρ)))
            0 (Δ₁[evalPV1Pure P₁.leafIdx (consEnv x (consEnv u' ρ))]'hs) = true := by
          have hI' : evalPV1Pure P₁.leafIdx (consEnv x (consEnv u' ρ)) = 0 := hI
          simp [Δ₁, hI', s2CexBool, hle]
        exact hcex 0 h0)

/-- Left bounded universal quantifier rule (`allBL`): derives `SeqCPLS (.allB t φ :: Γ) Δ` from
`P₁ : SeqCPLS Γ (.le u t :: Δ)` and `P₂ : SeqCPLS (φ.subst (substOne u) :: Γ) Δ` for `φ ∈ Π₁ᵇ`. -/
def scplsAllBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (hΓ : AllSigmaKb 2 Γ) (hpi : IsPi1b φ = true)
    (P₁ : SeqCPLS Γ (.le u t :: Δ))
    (P₂ : SeqCPLS (φ.subst (substOne u) :: Γ) Δ) :
    SeqCPLS (.allB t φ :: Γ) Δ :=
  let cond1 : PV1Func false (ctx + 1) :=
    leBFn (.comp u.toFunc (fun i => .proj i.succ)) (.comp t.toFunc (fun i => .proj i.succ))
  let S : Pi1Solver (φ.subst (substOne u)) := pi1Solver (φ.subst (substOne u)) (by rwa [isPi1b_subst])
  let cAllB : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (pi1CexPoly (.allB t φ))) (fun i => .proj i.succ)
  let cond2 : PV1Func false (ctx + 2) := .comp cond1 (fun i => .proj i.succ)
  let cond3 : PV1Func false (ctx + 3) := .comp cond1 (fun i => .proj i.succ.succ)
  let sArg2 : Fin (ctx + 1) → PV1Func false (ctx + 2) := Fin.cases (.proj 0) (fun i => .proj i.succ.succ)
  let sArg3 : Fin (ctx + 2) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))
  let cS3 : PV1Func false (ctx + 3) := .comp S.colorBound (fun i => .proj i.succ.succ.succ)
  let allBCol3 : PV1Func false (ctx + 3) :=
    .comp (pi1CexFn (.allB t φ)) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))
  let leRef3 : PV1Func false (ctx + 3) :=
    andBoolFn (eqBFn (.proj 0) (.zero (ctx + 3))) (notBoolFn cond3)
  let Qsolve : SeqCPLS (.le u t :: .allB t φ :: Γ) (φ.subst (substOne u) :: Δ) :=
    { nodeBound := .comp S.nodeBound (fun i => .proj i.succ)
      colorBound := maxFn (.comp S.colorBound (fun i => .proj i.succ)) cAllB
      isLeaf := .comp S.isLeaf sArg2
      next := .comp S.next sArg2
      hasColor := orBoolFn (andBoolFn (leBFn (.proj 0) cS3) (.comp S.hasColor sArg3))
        (orBoolFn allBCol3 leRef3)
      leafKind := .comp S.leafKind sArg2
      helperCol := iteFn cond2
        (pairFn (.comp u.toFunc (fun i => .proj i.succ.succ)) (.comp S.cexCol sArg2))
        (.zero (ctx + 2))
      leafIdx := .zero (ctx + 2)
      leafWit := .comp S.leafWit sArg2
      step_dec := fun ρ uW x hx hL => by
        have ha2 : (fun i => evalPV1Pure (sArg2 i) (consEnv x (consEnv uW ρ))) = consEnv x ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, ha2] at hL ⊢
        exact S.step_dec ρ x hx hL
      col_mono := fun ρ uW x y hx hL hC => by
        have ha2 : ∀ z, (fun i => evalPV1Pure (sArg2 i) (consEnv z (consEnv uW ρ))) = consEnv z ρ := by
          intro z; funext i; cases i using Fin.cases <;> rfl
        have ha3 : ∀ z, (fun i => evalPV1Pure (sArg3 i) (consEnv y (consEnv z (consEnv uW ρ)))) =
            consEnv y (consEnv z ρ) := by
          intro z; funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        have hal3 : ∀ z, evalPV1Pure allBCol3 (consEnv y (consEnv z (consEnv uW ρ))) =
            if pi1CexBool ρ y (.allB t φ) then 1 else 0 := by
          intro z; simp only [allBCol3, evalPV1Pure_comp]
          have h : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ) i)
              (consEnv y (consEnv z (consEnv uW ρ)))) = consEnv y ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [h, evalPV1Pure_pi1CexFn (.allB t φ) hpi]
        have hle3 : ∀ z, evalPV1Pure leRef3 (consEnv y (consEnv z (consEnv uW ρ))) =
            evalPV1Pure leRef3 (consEnv y (consEnv x (consEnv uW ρ))) := fun _ => rfl
        have hcS : ∀ z, evalPV1Pure cS3 (consEnv y (consEnv z (consEnv uW ρ))) =
            evalPV1Pure S.colorBound ρ := fun _ => rfl
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, ha2] at hL
        simp only [evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, hcS, evalPV1Pure_comp, ha2, ha3, hal3, hle3] at hC ⊢
        by_cases hright : (if pi1CexBool ρ y (.allB t φ) = true then 1 else 0) ≠ 0 ∨
            evalPV1Pure leRef3 (consEnv y (consEnv x (consEnv uW ρ))) ≠ 0
        · simp only [hright, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, or_true]
        · simp only [hright, ite_false, ne_eq, not_true_eq_false, or_false] at hC ⊢
          by_cases hlc : y ≤ evalPV1Pure S.colorBound ρ
          · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
            have hpn : evalPV1Pure S.hasColor
                (consEnv y (consEnv (evalPV1Pure S.next (consEnv x ρ)) ρ)) ≠ 0 := by
              intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
            have hpm := S.col_mono ρ x y hx hL hpn
            simp only [ne_eq, hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
          · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
      root_ub := fun ρ uW y _ hC => by
        have ha3 : (fun i => evalPV1Pure (sArg3 i)
            (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ)))) =
            consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        have hal3 : evalPV1Pure allBCol3
            (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ))) =
            if pi1CexBool ρ y (.allB t φ) then 1 else 0 := by
          simp only [allBCol3, evalPV1Pure_comp]
          have h : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ) i)
              (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ)))) = consEnv y ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [h, evalPV1Pure_pi1CexFn (.allB t φ) hpi]
        have hle3 : evalPV1Pure leRef3
            (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ))) =
            if y = 0 ∧ ¬ (evalTermPure ρ u ≤ evalTermPure ρ t) then 1 else 0 := by
          simp only [leRef3, cond3, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
            consEnv_zero, evalPV1Pure_zero, evalPV1Pure_notBoolFn]
          have hc_e : evalPV1Pure (.comp cond1 (fun i => .proj i.succ.succ))
              (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ))) =
              if evalTermPure ρ u ≤ evalTermPure ρ t then 1 else 0 := by
            rw [evalPV1Pure_comp_shift2]
            simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc]
          rw [hc_e]
          by_cases hy0 : y = 0 <;> by_cases hle : evalTermPure ρ u ≤ evalTermPure ρ t <;>
            simp [hy0, hle]
        have hcS : evalPV1Pure cS3
            (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) (consEnv uW ρ))) =
            evalPV1Pure S.colorBound ρ := rfl
        rw [evalPV1Pure_comp_shift1] at hC
        simp only [evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, hcS, evalPV1Pure_comp, ha3, hal3, hle3] at hC
        have hleft0 : (if (if y ≤ evalPV1Pure S.colorBound ρ then 1 else 0) ≠ 0 ∧
            evalPV1Pure S.hasColor (consEnv y (consEnv (evalPV1Pure S.nodeBound ρ) ρ)) ≠ 0
            then 1 else 0) = 0 := by
          by_cases hlc : y ≤ evalPV1Pure S.colorBound ρ
          · simp [hlc, S.root_empty ρ y hlc]
          · simp [hlc]
        simp only [hleft0, ne_eq, not_true_eq_false, false_or] at hC
        simp only [allΓCexBool, Bool.or_eq_true]
        by_cases hpi_y : pi1CexBool ρ y (.allB t φ) = true
        · exact Or.inr (Or.inl hpi_y)
        · by_cases hbad : y = 0 ∧ ¬ (evalTermPure ρ u ≤ evalTermPure ρ t)
          · left; simp [s2CexBool, hbad.1, hbad.2]
          · exfalso; simp [hpi_y] at hC; exact hbad ⟨hC.1, by omega⟩
      helper_ok := fun ρ uW x hx hL hK => by
        have ha2 : (fun i => evalPV1Pure (sArg2 i) (consEnv x (consEnv uW ρ))) = consEnv x ρ := by
          funext i; cases i using Fin.cases <;> rfl
        have hc2 : evalPV1Pure cond2 (consEnv x (consEnv uW ρ)) =
            if evalTermPure ρ u ≤ evalTermPure ρ t then 1 else 0 := by
          rw [evalPV1Pure_comp_shift1]
          simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc]
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, ha2] at hL hK
        by_cases hle : evalTermPure ρ u ≤ evalTermPure ρ t
        · have hcol : evalPV1Pure (iteFn cond2
              (pairFn (.comp u.toFunc (fun i => .proj i.succ.succ)) (.comp S.cexCol sArg2))
              (.zero (ctx + 2))) (consEnv x (consEnv uW ρ)) =
              pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ)) := by
            simp only [evalPV1Pure_iteFn, hc2, hle, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_pairFn, evalPV1Pure_comp_shift2,
              evalPV1Pure_termToFunc_loc, evalPV1Pure_comp, ha2]; rfl
          rw [hcol, evalPV1Pure_maxFn, evalPV1Pure_comp_shift1]
          have hcex := S.cex_ok ρ x hx hL hK
          rw [pi1CexBool_subst] at hcex
          have hsub : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hsub] at hcex
          have hpi_p : pi1CexBool ρ (pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ)))
              (.allB t φ) = true := by
            simp [pi1CexBool, fstNat_pairNat, sndNat_pairNat, hle, hcex]
          have hle_b : pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ)) ≤
              evalPV1Pure cAllB (consEnv uW ρ) :=
            le_polyBoundFunc_loc (pi1CexPoly (.allB t φ)) ρ (pi1CexBool_bitLen_le _ ρ _ hpi_p)
          refine ⟨Nat.le_trans hle_b (Nat.le_max_right _ _), ?_⟩
          have hal3 : evalPV1Pure allBCol3 (consEnv
              (pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ))) (consEnv x (consEnv uW ρ))) =
              if pi1CexBool ρ (pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ)))
                (.allB t φ) then 1 else 0 := by
            simp only [allBCol3, evalPV1Pure_comp]
            have h : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ) i)
                (consEnv (pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ)))
                  (consEnv x (consEnv uW ρ)))) =
                consEnv (pairNat (evalTermPure ρ u) (evalPV1Pure S.cexCol (consEnv x ρ))) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [h, evalPV1Pure_pi1CexFn (.allB t φ) hpi]
          simp only [evalPV1Pure_orBoolFn, hal3, hpi_p, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, true_or, or_true]
        · have hcol : evalPV1Pure (iteFn cond2
              (pairFn (.comp u.toFunc (fun i => .proj i.succ.succ)) (.comp S.cexCol sArg2))
              (.zero (ctx + 2))) (consEnv x (consEnv uW ρ)) = 0 := by
            simp only [evalPV1Pure_iteFn, hc2, hle, ite_false, ne_eq, not_true_eq_false,
              evalPV1Pure_zero]
          rw [hcol]
          refine ⟨Nat.zero_le _, ?_⟩
          have hle3 : evalPV1Pure leRef3 (consEnv 0 (consEnv x (consEnv uW ρ))) = 1 := by
            simp only [leRef3, cond3, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
              consEnv_zero, evalPV1Pure_zero, evalPV1Pure_notBoolFn]
            have hc3 : evalPV1Pure (.comp cond1 (fun i => .proj i.succ.succ))
                (consEnv 0 (consEnv x (consEnv uW ρ))) = 0 := by
              rw [evalPV1Pure_comp_shift2]
              simp [cond1, evalPV1Pure_leBFn, evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc, hle]
            simp [hc3]
          simp only [evalPV1Pure_orBoolFn, hle3, ne_eq, Nat.one_ne_zero, not_false_eq_true, or_true,
            ite_true]
      delta_ok := fun ρ uW x hx hL hK => by
        have ha2 : (fun i => evalPV1Pure (sArg2 i) (consEnv x (consEnv uW ρ))) = consEnv x ρ := by
          funext i; cases i using Fin.cases <;> rfl
        have ha3 : ∀ y, (fun i => evalPV1Pure (sArg3 i) (consEnv y (consEnv x (consEnv uW ρ)))) =
            consEnv y (consEnv x ρ) := by
          intro y; funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        rw [evalPV1Pure_comp_shift1] at hx
        simp only [evalPV1Pure_comp, ha2] at hL hK
        obtain ⟨hwb, hcex⟩ := S.wit_ok ρ x hx hL hK
        simp only [evalPV1Pure_zero, evalPV1Pure_comp, ha2, evalPV1Pure_maxFn, evalPV1Pure_comp_shift1]
        refine ⟨Nat.zero_lt_succ _, hwb, fun y hy => ?_⟩
        simp only [List.getElem_cons_zero] at hy
        obtain ⟨hlc, hpc⟩ := hcex y hy
        refine ⟨Nat.le_trans hlc (Nat.le_max_left _ _), ?_⟩
        have hcS : evalPV1Pure cS3 (consEnv y (consEnv x (consEnv uW ρ))) =
            evalPV1Pure S.colorBound ρ := rfl
        simp only [evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, hcS, evalPV1Pure_comp, ha3, hlc, hpc, ite_true, ne_eq, Nat.one_ne_zero,
          not_false_eq_true, and_self, true_or] }
  let P2' : SeqCPLS (φ.subst (substOne u) :: .le u t :: .allB t φ :: Γ) Δ :=
    scplsWeaken P₂ (pairFn (fstFn (.proj 0)) (sndFn (sndFn (sndFn (.proj 0))))) (List.range Δ.length)
      (fun ρ uW y h => by
        simp only [allΓCexBool, Bool.or_eq_true, evalPV1Pure_pairFn, evalPV1Pure_fstFn,
          evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat] at h ⊢
        exact h.elim Or.inl (fun h2 => Or.inr (Or.inr (Or.inr h2))))
      (List.length_range) (fun s hs => ⟨by simp [hs], by simp [hs]⟩)
  have hΓ_true : AllSigmaKb 2 (.le u t :: .allB t φ :: Γ) := by
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · rw [isSigmaKb_two]; rfl
    · rcases List.mem_cons.mp hψ' with rfl | hψ''
      · rw [isSigmaKb_two]; exact hpi
      · exact hΓ ψ hψ''
  let Ptrue : SeqCPLS (.le u t :: .allB t φ :: Γ) Δ := scplsCut hΓ_true Qsolve P2'
  let Pfalse : SeqCPLS (.neg (.le u t) :: .allB t φ :: Γ) Δ :=
    scplsRefuteLe u t P₁ (sndFn (.proj 0)) (fun ρ uW y h => by
      simp only [allΓCexBool, Bool.or_eq_true, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero] at h ⊢
      exact Or.inr h)
  scplsBranch cond1
    Ptrue (pairFn (.zero (ctx + 1)) (.proj 0))
    (fun ρ uW y hc h => by
      simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc] at hc
      have hle : evalTermPure ρ u ≤ evalTermPure ρ t := by
        by_cases h1 : evalTermPure ρ u ≤ evalTermPure ρ t
        · exact h1
        · simp [h1] at hc
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · simp [s2CexBool, hle] at h1
      · exact h2)
    Pfalse (pairFn (.zero (ctx + 1)) (.proj 0))
    (fun ρ uW y hc h => by
      simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc] at hc
      have hgt : ¬ (BussS12Witnessing.evalTermPure ρ u ≤ BussS12Witnessing.evalTermPure ρ t) := by
        intro h1; simp [show evalTermPure ρ u ≤ evalTermPure ρ t from h1] at hc
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · simp [s2CexBool, IsSigma0b, evalSigma0b, hgt] at h1
      · exact h2)

/-- Left sharp universal quantifier rule (`allSharpL`): derives `SeqCPLS (.allSharp t φ :: Γ) Δ`
from `P₁ : SeqCPLS Γ (.le u (bitLenTerm t) :: Δ)` and `P₂ : SeqCPLS (φ.subst (substOne u) :: Γ) Δ`. -/
def scplsAllSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (P₁ : SeqCPLS Γ (.le u (bitLenTerm t) :: Δ))
    (P₂ : SeqCPLS (φ.subst (substOne u) :: Γ) Δ) :
    SeqCPLS (.allSharp t φ :: Γ) Δ :=
  let cond1 : PV1Func false (ctx + 1) :=
    leBFn (.comp u.toFunc (fun i => .proj i.succ))
      (bitLenFn (.comp t.toFunc (fun i => .proj i.succ)))
  let uSlot : PV1Func false (ctx + 1) :=
    pairFn (.comp seqGetPV1Func (vec2 (fstFn (.proj 0)) (.comp u.toFunc (fun i => .proj i.succ))))
      (sndFn (.proj 0))
  let Pfalse : SeqCPLS (.neg (.le u (bitLenTerm t)) :: .allSharp t φ :: Γ) Δ :=
    scplsRefuteLe u (bitLenTerm t) P₁ (sndFn (.proj 0)) (fun ρ uW y h => by
      simp only [allΓCexBool, Bool.or_eq_true, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero] at h ⊢
      exact Or.inr h)
  scplsBranch cond1 P₂ uSlot
    (fun ρ uW y hc h => by
      simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_bitLenFn, evalPV1Pure_comp_shift1,
        evalPV1Pure_termToFunc_loc] at hc
      have hle : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
        by_cases h1 : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t)
        · exact h1
        · simp [h1] at hc
      simp only [allΓCexBool, uSlot, evalPV1Pure_pairFn, evalPV1Pure_seqGetFn, evalPV1Pure_fstFn,
        evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp_shift1,
        evalPV1Pure_termToFunc_loc, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · left
        rw [s2CexBool_subst] at h1
        have hsub : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hsub] at h1
        simp only [s2CexBool, List.any_eq_true, List.mem_range]
        exact ⟨evalTermPure ρ u, Nat.lt_succ_of_le hle, h1⟩
      · exact Or.inr h2)
    Pfalse (pairFn (.zero (ctx + 1)) (.proj 0))
    (fun ρ uW y hc h => by
      simp only [cond1, evalPV1Pure_leBFn, evalPV1Pure_bitLenFn, evalPV1Pure_comp_shift1,
        evalPV1Pure_termToFunc_loc] at hc
      have hgt : ¬ (BussS12Witnessing.evalTermPure ρ u ≤
          BussS12Witnessing.evalTermPure ρ (bitLenTerm t)) := by
        intro h1
        have h1' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
          have hb := evalTermPure_bitLenTerm ρ t
          rw [hb] at h1; exact h1
        simp [h1'] at hc
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · rw [evalTermPure_bitLenTerm] at hgt
        simp [s2CexBool, IsSigma0b, evalSigma0b, hgt] at h1
      · exact h2)

/-- Right bounded universal quantifier rule (`allBR`): derives `SeqCPLS Γ (.allB t φ :: Δ)` from
`P : SeqCPLS (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ))`
using a 2D even-hub / odd-worker `lexPackNat` DAG (`wMask = 0`) and `pi1ToS2Cex` helper leaves! -/
def scplsAllBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hΓ : AllSigmaKb 2 Γ) (hΔ : AllSigmaKb 2 Δ) (hpi : IsPi1b φ = true)
    (P : SeqCPLS (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    SeqCPLS Γ (.allB t φ :: Δ) :=
  let Y1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (pi1CexPoly (.allB t φ))) (fun i => .proj i.succ)
  let pEnv : PolyBound :=
    (pairPoly (PolyBound.const 0) PolyBound.id).max ((lenPoly t.toFunc).max PolyBound.id)
  let mMask1 : PV1Func false (ctx + 1) :=
    polyBoundFunc (b := false) (ctx + 1) ((lenPoly P.nodeBound).comp pEnv)
  let cPMax1 : PV1Func false (ctx + 1) :=
    polyBoundFunc (b := false) (ctx + 1) ((lenPoly P.colorBound).comp pEnv)
  let wMask1 : PV1Func false (ctx + 1) := .zero (ctx + 1)
  let topSt1 : PV1Func false (ctx + 1) := .comp .s0 (fun _ => succFn Y1)
  let wMask2 : PV1Func false (ctx + 2) := .zero (ctx + 2)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask1 (fun i => .proj i.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 0)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 0)
  let isOdd2 : PV1Func false (ctx + 2) :=
    notBoolFn (eqBFn (.comp .s0 (fun _ => .comp .half (fun _ => st2))) st2)
  let k2 : PV1Func false (ctx + 2) := .comp .half (fun _ => succFn st2)
  let y0_2 : PV1Func false (ctx + 2) := predFn k2
  let a2 : PV1Func false (ctx + 2) := fstFn y0_2
  let yφ2 : PV1Func false (ctx + 2) := sndFn y0_2
  let chk2 : PV1Func false (ctx + 2) :=
    .comp (pi1CexFn (.allB t φ)) (Fin.cases y0_2 (fun i => .proj i.succ.succ))
  let uP2 : PV1Func false (ctx + 2) := pairFn (.zero (ctx + 2)) (.proj 1)
  let envP1_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases uP2 (Fin.cases a2 (fun i => .proj i.succ.succ))
  let envP2_2 : Fin (ctx + 3) → PV1Func false (ctx + 2) := Fin.cases in2 envP1_2
  let mP2 : PV1Func false (ctx + 2) := .comp P.nodeBound envP1_2
  let valid2 : PV1Func false (ctx + 2) :=
    iteFn isOdd2 (andBoolFn chk2 (leBFn in2 mP2)) (eqBFn in2 (.zero (ctx + 2)))
  let isPhiLeaf2 : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P.isLeaf envP2_2)
      (andBoolFn (.comp P.leafKind envP2_2) (eqBFn (.comp P.leafIdx envP2_2) (.zero (ctx + 2))))
  let wMask3 : PV1Func false (ctx + 3) := .zero (ctx + 3)
  let mMask3 : PV1Func false (ctx + 3) := .comp mMask1 (fun i => .proj i.succ.succ)
  let st3 : PV1Func false (ctx + 3) := lexStageFn wMask3 mMask3 (.proj 1)
  let in3 : PV1Func false (ctx + 3) := lexInnerFn mMask3 (.proj 1)
  let isOdd3 : PV1Func false (ctx + 3) :=
    notBoolFn (eqBFn (.comp .s0 (fun _ => .comp .half (fun _ => st3))) st3)
  let k3 : PV1Func false (ctx + 3) := .comp .half (fun _ => succFn st3)
  let y0_3 : PV1Func false (ctx + 3) := predFn k3
  let a3 : PV1Func false (ctx + 3) := fstFn y0_3
  let chk3 : PV1Func false (ctx + 3) :=
    .comp (pi1CexFn (.allB t φ)) (Fin.cases y0_3 (fun i => .proj i.succ.succ.succ))
  let uP3 : PV1Func false (ctx + 3) := pairFn (.zero (ctx + 3)) (.proj 2)
  let envP1_3 : Fin (ctx + 2) → PV1Func false (ctx + 3) :=
    Fin.cases uP3 (Fin.cases a3 (fun i => .proj i.succ.succ.succ))
  let envP3 : Fin (ctx + 4) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 envP1_3)
  let mP3 : PV1Func false (ctx + 3) := .comp P.nodeBound envP1_3
  let cP3 : PV1Func false (ctx + 3) := .comp P.colorBound envP1_3
  let valid3 : PV1Func false (ctx + 3) :=
    iteFn isOdd3 (andBoolFn chk3 (leBFn in3 mP3)) (eqBFn in3 (.zero (ctx + 3)))
  let gam3 : PV1Func false (ctx + 3) :=
    .comp (allΓCexFn Γ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let hubCol3 : PV1Func false (ctx + 3) :=
    orBoolFn gam3 (andBoolFn (leBFn k3 (.proj 0))
      (.comp (pi1CexFn (.allB t φ)) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))))
  let oddCol3 : PV1Func false (ctx + 3) :=
    orBoolFn gam3 (andBoolFn (leBFn (.proj 0) cP3) (.comp P.hasColor envP3))
  have hEnv_mb : ∀ ρ u a, a ≤ evalTermPure ρ t →
      maxBitLen (consEnv (pairNat 0 u) (consEnv a ρ)) ≤ pEnv.eval (maxBitLen (consEnv u ρ)) := by
    intro ρ u a ha
    have hu_le : bitLen u ≤ PolyBound.id.eval (maxBitLen (consEnv u ρ)) := by
      rw [PolyBound.eval_id]
      exact Nat.le_trans (by rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _) (Nat.le_succ _)
    have hp_bl : bitLen (pairNat 0 u) ≤
        (pairPoly (PolyBound.const 0) PolyBound.id).eval (maxBitLen (consEnv u ρ)) :=
      bitLen_pairNat_le_pairPoly (by rw [bitLen_zero, PolyBound.eval_const]; exact Nat.zero_le _) hu_le
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    have hρ : maxBitLen ρ ≤ maxBitLen (consEnv u ρ) := by
      rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
    have ha_bl : bitLen a ≤ (lenPoly t.toFunc).eval (maxBitLen (consEnv u ρ)) :=
      Nat.le_trans (bitLen_mono ha) (Nat.le_trans ht (PolyBound.eval_mono _ hρ))
    rw [maxBitLen_consEnv, maxBitLen_consEnv]
    refine Nat.max_le.mpr ⟨Nat.le_trans hp_bl (PolyBound.le_eval_max_left _ _ _),
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans ha_bl (PolyBound.le_eval_max_left _ _ _))
        (PolyBound.le_eval_max_right _ _ _),
        Nat.le_trans hρ (Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
          (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
            (PolyBound.le_eval_max_right _ _ _)))⟩⟩
  have hM_bl : ∀ ρ u a, a ≤ evalTermPure ρ t →
      bitLen (evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv a ρ))) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u a ha
    have h1 := pv1_poly_bitLen P.nodeBound (consEnv (pairNat 0 u) (consEnv a ρ))
    have h2 := PolyBound.eval_mono (lenPoly P.nodeBound) (hEnv_mb ρ u a ha)
    have h3 := PolyBound.le_eval_comp (lenPoly P.nodeBound) pEnv (maxBitLen (consEnv u ρ))
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((lenPoly P.nodeBound).comp pEnv) (consEnv u ρ))
  have hC_le : ∀ ρ u a, a ≤ evalTermPure ρ t →
      evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv a ρ)) ≤
        evalPV1Pure cPMax1 (consEnv u ρ) := by
    intro ρ u a ha
    have h1 := pv1_poly_bitLen P.colorBound (consEnv (pairNat 0 u) (consEnv a ρ))
    have h2 := PolyBound.eval_mono (lenPoly P.colorBound) (hEnv_mb ρ u a ha)
    have h3 := PolyBound.le_eval_comp (lenPoly P.colorBound) pEnv (maxBitLen (consEnv u ρ))
    exact le_polyBoundFunc_loc ((lenPoly P.colorBound).comp pEnv) (consEnv u ρ)
      (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hTopSt : ∀ ρ u, evalPV1Pure topSt1 (consEnv u ρ) =
      2 * (evalPV1Pure Y1 (consEnv u ρ) + 1) := by
    intro ρ u
    simp only [topSt1, evalPV1Pure_comp, evalPV1Pure_s0, evalPV1Pure_succFn]
  have hSt2 : ∀ ρ u x, evalPV1Pure st2 (consEnv x (consEnv u ρ)) =
      x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x
    simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_zero, bitLen_zero, Nat.pow_zero, Nat.div_one, evalPV1Pure_comp_shift1]
  have hIn2 : ∀ ρ u x, evalPV1Pure in2 (consEnv x (consEnv u ρ)) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x
    simp only [in2, mMask2, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hOdd2 : ∀ ρ u x, evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) =
      if (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 = 1 then 1 else 0 := by
    intro ρ u x
    simp only [isOdd2, evalPV1Pure_notBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_comp, evalPV1Pure_s0,
      evalPV1Pure_half, hSt2]
    set s := x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))
    by_cases hm : s % 2 = 1
    · have hne : 2 * (s / 2) ≠ s := by omega
      simp only [hne, ite_false, ite_true, hm]
    · have heq : 2 * (s / 2) = s := by omega
      simp only [heq, ite_true, ite_false, hm, Nat.one_ne_zero]
  have hK2 : ∀ ρ u x, evalPV1Pure k2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 := by
    intro ρ u x
    simp only [k2, evalPV1Pure_comp, evalPV1Pure_half, evalPV1Pure_succFn, hSt2]
  have hY0_2 : ∀ ρ u x, evalPV1Pure y0_2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1 := by
    intro ρ u x; simp only [y0_2, evalPV1Pure_predFn, hK2]
  have hChk2 : ∀ ρ u x, evalPV1Pure chk2 (consEnv x (consEnv u ρ)) =
      if pi1CexBool ρ ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1)
          (.allB t φ) then 1 else 0 := by
    intro ρ u x
    simp only [chk2, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases y0_2 (fun j => .proj j.succ.succ) i)
        (consEnv x (consEnv u ρ))) =
        consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1) ρ := by
      funext i; cases i using Fin.cases with
      | zero => exact hY0_2 ρ u x
      | succ _ => rfl
    rw [harg, evalPV1Pure_pi1CexFn (.allB t φ) hpi]
  have hEnv1_2 : ∀ ρ u x, (fun i => evalPV1Pure (envP1_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (pairNat 0 u)
        (consEnv (fstNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1)) ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uP2 (consEnv x (consEnv u ρ)) = pairNat 0 u
        simp only [uP2, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_one]
    | succ q => cases q using Fin.cases with
      | zero =>
          change evalPV1Pure a2 (consEnv x (consEnv u ρ)) = _
          simp only [a2, evalPV1Pure_fstFn, hY0_2]; rfl
      | succ _ => rfl
  have hEnv2_2 : ∀ ρ u x, (fun i => evalPV1Pure (envP2_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat 0 u)
          (consEnv (fstNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1)) ρ)) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => exact hIn2 ρ u x
    | succ q => exact congrFun (hEnv1_2 ρ u x) q
  have hSt3 : ∀ ρ u x y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) =
      x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x y
    simp only [st3, wMask3, mMask3, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_zero, bitLen_zero, Nat.pow_zero, Nat.div_one, evalPV1Pure_comp_shift2]
  have hIn3 : ∀ ρ u x y, evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x y
    simp only [in3, mMask3, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hOdd3 : ∀ ρ u x y, evalPV1Pure isOdd3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y
    simp only [isOdd3, isOdd2, evalPV1Pure_notBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_comp,
      evalPV1Pure_s0, evalPV1Pure_half, hSt3, hSt2]
  have hK3 : ∀ ρ u x y, evalPV1Pure k3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 := by
    intro ρ u x y; simp only [k3, evalPV1Pure_comp, evalPV1Pure_half, evalPV1Pure_succFn, hSt3]
  have hY0_3 : ∀ ρ u x y, evalPV1Pure y0_3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1 := by
    intro ρ u x y; simp only [y0_3, evalPV1Pure_predFn, hK3]
  have hChk3 : ∀ ρ u x y, evalPV1Pure chk3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure chk2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y
    simp only [chk3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases y0_3 (fun j => .proj j.succ.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1) ρ := by
      funext i; cases i using Fin.cases with
      | zero => exact hY0_3 ρ u x y
      | succ _ => rfl
    rw [harg, evalPV1Pure_pi1CexFn (.allB t φ) hpi, hChk2]
  have hEnv1_3 : ∀ ρ u x y, (fun i => evalPV1Pure (envP1_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv (pairNat 0 u)
        (consEnv (fstNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1)) ρ) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uP3 (consEnv y (consEnv x (consEnv u ρ))) = pairNat 0 u
        simp only [uP3, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_two]
    | succ q => cases q using Fin.cases with
      | zero =>
          change evalPV1Pure a3 (consEnv y (consEnv x (consEnv u ρ))) = _
          simp only [a3, evalPV1Pure_fstFn, hY0_3]; rfl
      | succ _ => rfl
  have hEnv3 : ∀ ρ u x y, (fun i => evalPV1Pure (envP3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat 0 u)
          (consEnv (fstNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 - 1)) ρ))) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn3 ρ u x y
      | succ r => exact congrFun (hEnv1_3 ρ u x y) r
  have hVal3 : ∀ ρ u x y, evalPV1Pure valid3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure valid2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y
    have hm : evalPV1Pure mP3 (consEnv y (consEnv x (consEnv u ρ))) =
        evalPV1Pure mP2 (consEnv x (consEnv u ρ)) := by
      simp only [mP3, mP2, evalPV1Pure_comp, hEnv1_3, hEnv1_2]
    simp only [valid3, valid2, evalPV1Pure_iteFn, hOdd3, evalPV1Pure_andBoolFn, hChk3,
      evalPV1Pure_leBFn, hIn3, hIn2, hm, evalPV1Pure_eqBFn, evalPV1Pure_zero]
  have hGam3 : ∀ ρ u x y, evalPV1Pure gam3 (consEnv y (consEnv x (consEnv u ρ))) =
      if allΓCexBool Γ ρ u y then 1 else 0 := by
    intro ρ u x y
    simp only [gam3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv u ρ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_allΓCexFn Γ hΓ]
  have hHub3 : ∀ ρ u x y, evalPV1Pure hubCol3 (consEnv y (consEnv x (consEnv u ρ))) =
      if allΓCexBool Γ ρ u y = true ∨
          ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 ≤ y ∧
            pi1CexBool ρ y (.allB t φ) = true) then 1 else 0 := by
    intro ρ u x y
    have hpi_e : evalPV1Pure (.comp (pi1CexFn (.allB t φ))
        (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ)))
        (consEnv y (consEnv x (consEnv u ρ))) = if pi1CexBool ρ y (.allB t φ) then 1 else 0 := by
      rw [evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ) i)
          (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [harg, evalPV1Pure_pi1CexFn (.allB t φ) hpi]
    simp only [hubCol3, evalPV1Pure_orBoolFn, hGam3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
      hK3, evalPV1Pure_proj, consEnv_zero, hpi_e]
    cases hg : allΓCexBool Γ ρ u y <;>
      by_cases hk : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) + 1) / 2 ≤ y <;>
      cases hp : pi1CexBool ρ y (.allB t φ) <;>
      simp [hg, hk, hp]
  { nodeBound := lexPackFn wMask1 mMask1 topSt1 (.zero (ctx + 1)) (.zero (ctx + 1))
    colorBound := maxFn cPMax1 Y1
    isLeaf := iteFn valid2
      (iteFn isOdd2 (.comp P.isLeaf envP2_2) (eqBFn st2 (.zero (ctx + 2))))
      (onePV1 (ctx + 2))
    next := iteFn isOdd2
      (lexPackFn wMask2 mMask2 st2 (.zero (ctx + 2)) (.comp P.next envP2_2))
      (iteFn chk2
        (lexPackFn wMask2 mMask2 (predFn st2) (.zero (ctx + 2)) mP2)
        (lexPackFn wMask2 mMask2 (predFn (predFn st2)) (.zero (ctx + 2)) (.zero (ctx + 2))))
    hasColor := iteFn valid3 (iteFn isOdd3 oddCol3 hubCol3) (onePV1 (ctx + 3))
    leafKind := iteFn valid2
      (iteFn isOdd2 (iteFn isPhiLeaf2 (.zero (ctx + 2)) (.comp P.leafKind envP2_2)) (onePV1 (ctx + 2)))
      (onePV1 (ctx + 2))
    helperCol := iteFn isPhiLeaf2
      (.comp (pi1ToS2Cex φ)
        (Fin.cases yφ2 (Fin.cases (.comp P.leafWit envP2_2) (Fin.cases a2 (fun i => .proj i.succ.succ)))))
      (.comp P.helperCol envP2_2)
    leafIdx := iteFn valid2 (iteFn isOdd2 (.comp P.leafIdx envP2_2) (.zero (ctx + 2))) (.zero (ctx + 2))
    leafWit := iteFn valid2
      (iteFn isOdd2
        (.comp (trimDeltaFn Δ)
          (Fin.cases (predFn (.comp P.leafIdx envP2_2))
            (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
        (.zero (ctx + 2)))
      (.zero (ctx + 2))
    step_dec := fun ρ u x hx hL => by
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let st := x / 2 ^ bitLen mM
      let y0 := (st + 1) / 2 - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hst_def : x / 2 ^ bitLen mM = st := rfl
      have hy0_def : (st + 1) / 2 - 1 = y0 := rfl
      have hrepack : x = lexPackNat 0 mM st 0 inn := by
        have hr := (lexPackNat_repack 0 mM x).symm
        simp only [bitLen_zero, Nat.pow_zero, Nat.mod_one, Nat.div_one] at hr
        exact hr
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have hodd_ev : evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) = if st % 2 = 1 then 1 else 0 :=
        hOdd2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      by_cases hodd : st % 2 = 1
      · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
          Nat.one_ne_zero, evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def] at hL
        have hv_parts : pi1CexBool ρ y0 (.allB t φ) = true ∧
            inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) := by
          simp only [valid2, evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, evalPV1Pure_leBFn, hin_ev, mP2,
            evalPV1Pure_comp, hEnv1_2, hmM, hin_def, hst_def, hy0_def] at hv
          refine ⟨?_, ?_⟩
          · cases hc : pi1CexBool ρ y0 (.allB t φ) with
            | true => rfl
            | false => simp [hc] at hv
          · by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
            · exact hl
            · simp [hl] at hv
        have ha_le : fstNat y0 ≤ evalTermPure ρ t := by
          have hp := hv_parts.1; simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at hp
          exact hp.2.1
        have hdec := P.step_dec (consEnv (fstNat y0) ρ) (pairNat 0 u) inn hv_parts.2 hL
        simp only [evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
          not_false_eq_true, evalPV1Pure_lexPackFn, wMask2, evalPV1Pure_zero, hmM2, hst_ev,
          evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hv_parts.2) (hM_bl ρ u _ ha_le)) hdec
      · have hev : st ≠ 0 := by
          intro hz
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
            ite_false, not_true_eq_false, evalPV1Pure_eqBFn, hst_ev, hz, evalPV1Pure_zero] at hL
          exact Nat.one_ne_zero hL
        simp only [evalPV1Pure_iteFn, hodd_ev, hodd, ite_false, ne_eq, not_true_eq_false,
          evalPV1Pure_lexPackFn, wMask2, evalPV1Pure_zero, hmM2, evalPV1Pure_predFn, hst_ev]
        by_cases hchk : evalPV1Pure chk2 (consEnv x (consEnv u ρ)) ≠ 0
        · simp only [ne_eq, hchk, not_false_eq_true, ite_true]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
        · simp only [hchk, ite_false]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
    col_mono := fun ρ u x y hx hL hC => by
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let st := x / 2 ^ bitLen mM
      let y0 := (st + 1) / 2 - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hst_def : x / 2 ^ bitLen mM = st := rfl
      have hy0_def : (st + 1) / 2 - 1 = y0 := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have hodd_ev : evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) = if st % 2 = 1 then 1 else 0 :=
        hOdd2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      by_cases hodd : st % 2 = 1
      · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
          Nat.one_ne_zero, evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def] at hL
        have hv_parts : pi1CexBool ρ y0 (.allB t φ) = true ∧
            inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) := by
          simp only [valid2, evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, evalPV1Pure_leBFn, hin_ev, mP2,
            evalPV1Pure_comp, hEnv1_2, hmM, hin_def, hst_def, hy0_def] at hv
          refine ⟨?_, ?_⟩
          · cases hc : pi1CexBool ρ y0 (.allB t φ) with
            | true => rfl
            | false => simp [hc] at hv
          · by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
            · exact hl
            · simp [hl] at hv
        have ha_le : fstNat y0 ≤ evalTermPure ρ t := by
          have hp := hv_parts.1; simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at hp
          exact hp.2.1
        have hdec := P.step_dec (consEnv (fstNat y0) ρ) (pairNat 0 u) inn hv_parts.2 hL
        let nxtIn := evalPV1Pure P.next (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))
        have hnxt_ev : evalPV1Pure (iteFn isOdd2
            (lexPackFn wMask2 mMask2 st2 (.zero (ctx + 2)) (.comp P.next envP2_2))
            (iteFn chk2
              (lexPackFn wMask2 mMask2 (predFn st2) (.zero (ctx + 2)) mP2)
              (lexPackFn wMask2 mMask2 (predFn (predFn st2)) (.zero (ctx + 2)) (.zero (ctx + 2)))))
            (consEnv x (consEnv u ρ)) = lexPackNat 0 mM st 0 nxtIn := by
          simp only [evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, evalPV1Pure_lexPackFn, wMask2, evalPV1Pure_zero, hmM2, hst_ev,
            evalPV1Pure_comp, hEnv2_2]; rfl
        rw [hnxt_ev] at hC
        have hnxt_bl : bitLen nxtIn ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hv_parts.2)) (hM_bl ρ u _ ha_le)
        obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := 0) (mMask := mM) (stage := st)
          (Nat.le_refl _) hnxt_bl
        simp only [bitLen_zero, Nat.pow_zero, Nat.div_one] at hu3
        have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat 0 mM st 0 nxtIn) (consEnv u ρ)) ≠ 0 := by
          simp only [valid2, evalPV1Pure_iteFn, hOdd2, hmM, hu3, hodd, ite_true, ne_eq,
            Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, evalPV1Pure_leBFn,
            hIn2, hu1, mP2, evalPV1Pure_comp, hEnv1_2, hmM, hy0_def]
          have hle_n : nxtIn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) :=
            Nat.le_trans (Nat.le_of_lt hdec) hv_parts.2
          simp only [hv_parts.1, hle_n, ite_true, Nat.one_ne_zero, not_false_eq_true, and_self]
        rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
        simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hOdd2,
          hmM, hu3, hodd, Nat.one_ne_zero, oddCol3, evalPV1Pure_orBoolFn, hGam3,
          evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cP3,
          evalPV1Pure_comp, hEnv1_3, hEnv3, hmM, hu1, hin_def, hst_def, hy0_def] at hC ⊢
        cases hg : allΓCexBool Γ ρ u y with
        | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
        | false =>
            simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
            by_cases hlc : y ≤ evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
            · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
              have hpn : evalPV1Pure P.hasColor (consEnv y (consEnv nxtIn
                  (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))) ≠ 0 := by
                intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
              have hpm := P.col_mono (consEnv (fstNat y0) ρ) (pairNat 0 u) inn y hv_parts.2 hL hpn
              simp only [ne_eq, hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
            · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
      · have hst_ne : st ≠ 0 := by
          intro hz
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
            ite_false, not_true_eq_false, evalPV1Pure_eqBFn, hst_ev, hz, evalPV1Pure_zero] at hL
          exact Nat.one_ne_zero hL
        have hst_even : st % 2 = 0 := by omega
        have hk_ev : (st + 1) / 2 = st / 2 := by omega
        by_cases hchk : pi1CexBool ρ y0 (.allB t φ) = true
        · have hchk_ne : evalPV1Pure chk2 (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp only [hChk2, hmM, hst_def, hy0_def, hchk, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
          have ha_le : fstNat y0 ≤ evalTermPure ρ t := by
            have hp := hchk; simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at hp
            exact hp.2.1
          let rootP := evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
          have hnxt_ev : evalPV1Pure (iteFn isOdd2
              (lexPackFn wMask2 mMask2 st2 (.zero (ctx + 2)) (.comp P.next envP2_2))
              (iteFn chk2
                (lexPackFn wMask2 mMask2 (predFn st2) (.zero (ctx + 2)) mP2)
                (lexPackFn wMask2 mMask2 (predFn (predFn st2)) (.zero (ctx + 2)) (.zero (ctx + 2)))))
              (consEnv x (consEnv u ρ)) = lexPackNat 0 mM (st - 1) 0 rootP := by
            simp only [evalPV1Pure_iteFn, hodd_ev, hodd, ite_false, ne_eq, not_true_eq_false,
              hchk_ne, not_false_eq_true, ite_true, evalPV1Pure_lexPackFn, wMask2, evalPV1Pure_zero,
              hmM2, evalPV1Pure_predFn, hst_ev, mP2, evalPV1Pure_comp, hEnv1_2]; rfl
          rw [hnxt_ev] at hC
          obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := 0) (mMask := mM) (stage := st - 1)
            (w := 0) (inner := rootP) (Nat.le_refl _) (hM_bl ρ u _ ha_le)
          simp only [bitLen_zero, Nat.pow_zero, Nat.div_one] at hu3
          have hst1_odd : (st - 1) % 2 = 1 := by omega
          have hy0_eq : (st - 1 + 1) / 2 - 1 = y0 := by omega
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat 0 mM (st - 1) 0 rootP) (consEnv u ρ)) ≠ 0 := by
            have hroot_le : rootP ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) :=
              Nat.le_refl _
            simp only [valid2, evalPV1Pure_iteFn, hOdd2, hmM, hu3, hst1_odd, ite_true, ne_eq,
              Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, hy0_eq, hchk,
              evalPV1Pure_leBFn, hIn2, hu1, mP2, evalPV1Pure_comp, hEnv1_2, hroot_le, and_self]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hOdd2,
            hmM, hu3, hst1_odd, hodd, ite_false, not_true_eq_false, Nat.one_ne_zero, oddCol3,
            evalPV1Pure_orBoolFn, hGam3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, cP3, evalPV1Pure_comp, hEnv1_3, hEnv3, hmM, hu1, hin_def, hst_def,
            hy0_eq, hy0_def, hHub3] at hC ⊢
          have hgam : allΓCexBool Γ ρ u y = true := by
            cases hg : allΓCexBool Γ ρ u y with
            | true => rfl
            | false =>
                simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC
                by_cases hlc : y ≤ evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
                · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
                  have hpn : evalPV1Pure P.hasColor (consEnv y (consEnv rootP
                      (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))) ≠ 0 := by
                    intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                  have hrub := P.root_ub (consEnv (fstNat y0) ρ) (pairNat 0 u) y hlc hpn
                  simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, s2CexBool, evalTermPure,
                    evalTerm_var, evalTerm_rename, consEnv_zero, allΓCexBool_map_rename_succ,
                    Bool.or_eq_true] at hrub
                  rcases hrub with hbad | hg2
                  · have hle_r : fstNat y0 ≤ evalTerm defaultOracleFamily (fun i => ρ i) t := ha_le
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
                    exact False.elim (hbad.2 hle_r)
                  · rw [hg] at hg2; cases hg2
                · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
          simp only [ne_eq, hgam, true_or, ite_true, Nat.one_ne_zero, not_false_eq_true]
        · have hchk_f : pi1CexBool ρ y0 (.allB t φ) = false := Bool.eq_false_iff.mpr hchk
          have hchk0 : evalPV1Pure chk2 (consEnv x (consEnv u ρ)) = 0 := by
            simp only [hChk2, hmM, hst_def, hy0_def, hchk_f, Bool.false_eq_true, ite_false]
          have hnxt_ev : evalPV1Pure (iteFn isOdd2
              (lexPackFn wMask2 mMask2 st2 (.zero (ctx + 2)) (.comp P.next envP2_2))
              (iteFn chk2
                (lexPackFn wMask2 mMask2 (predFn st2) (.zero (ctx + 2)) mP2)
                (lexPackFn wMask2 mMask2 (predFn (predFn st2)) (.zero (ctx + 2)) (.zero (ctx + 2)))))
              (consEnv x (consEnv u ρ)) = lexPackNat 0 mM (st - 2) 0 0 := by
            simp only [evalPV1Pure_iteFn, hodd_ev, hodd, ite_false, ne_eq, not_true_eq_false,
              hchk0, evalPV1Pure_lexPackFn, wMask2, evalPV1Pure_zero, hmM2, evalPV1Pure_predFn,
              hst_ev]; congr 1
          rw [hnxt_ev] at hC
          obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := 0) (mMask := mM) (stage := st - 2)
            (Nat.le_refl _) (by rw [bitLen_zero]; exact Nat.zero_le _)
          simp only [bitLen_zero, Nat.pow_zero, Nat.div_one] at hu3
          have hst2_ev : (st - 2) % 2 ≠ 1 := by omega
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat 0 mM (st - 2) 0 0) (consEnv u ρ)) ≠ 0 := by
            simp only [valid2, evalPV1Pure_iteFn, hOdd2, hmM, hu3, hst2_ev, ite_false, ne_eq,
              not_true_eq_false, evalPV1Pure_eqBFn, hIn2, hu1, evalPV1Pure_zero, ite_true,
              Nat.one_ne_zero, not_false_eq_true]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hOdd2,
            hmM, hu3, hst_def, hst2_ev, hodd, ite_false, not_true_eq_false, hHub3] at hC ⊢
          have hk_prev : (st - 2 + 1) / 2 = y0 := by omega
          have hst_ge2 : (st + 1) / 2 = y0 + 1 := by omega
          rw [hk_prev] at hC
          rw [hst_ge2]
          by_cases h1 : allΓCexBool Γ ρ u y = true ∨ (y0 ≤ y ∧ pi1CexBool ρ y (.allB t φ) = true)
          · rcases h1 with hg | ⟨hle, hpy⟩
            · simp only [ne_eq, hg, true_or, ite_true, Nat.one_ne_zero, not_false_eq_true]
            · have hne : y ≠ y0 := fun heq => by rw [heq, hchk_f] at hpy; cases hpy
              have hle' : y0 + 1 ≤ y := by omega
              simp only [ne_eq, hle', hpy, and_self, or_true, ite_true, Nat.one_ne_zero, not_false_eq_true]
          · simp only [ne_eq, h1, ite_false, not_true_eq_false] at hC
    root_ub := fun ρ u y _ hC => by
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_zero, hTopSt] at hC
      obtain ⟨hu1, _, hu3⟩ := lexPackNat_unpack (wMask := 0) (mMask := mM)
        (stage := 2 * (evalPV1Pure Y1 (consEnv u ρ) + 1))
        (Nat.le_refl _) (by rw [bitLen_zero]; exact Nat.zero_le _)
      simp only [bitLen_zero, Nat.pow_zero, Nat.div_one] at hu3
      have hev : (2 * (evalPV1Pure Y1 (consEnv u ρ) + 1)) % 2 ≠ 1 := by omega
      have hv_r : evalPV1Pure valid2 (consEnv (lexPackNat 0 mM
          (2 * (evalPV1Pure Y1 (consEnv u ρ) + 1)) 0 0) (consEnv u ρ)) ≠ 0 := by
        simp only [valid2, evalPV1Pure_iteFn, hOdd2, hmM, hu3, hev, ite_false, ne_eq,
          not_true_eq_false, evalPV1Pure_eqBFn, hIn2, hu1, evalPV1Pure_zero, ite_true,
          Nat.one_ne_zero, not_false_eq_true]
      rw [evalPV1Pure_iteFn, hVal3] at hC
      simp only [hmM, ne_eq, hv_r, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hOdd2,
        hu3, hev, ite_false, not_true_eq_false, hHub3] at hC
      have hk_r : (2 * (evalPV1Pure Y1 (consEnv u ρ) + 1) + 1) / 2 =
          evalPV1Pure Y1 (consEnv u ρ) + 1 := by omega
      rw [hk_r] at hC
      cases hg : allΓCexBool Γ ρ u y with
      | true => rfl
      | false =>
          exfalso
          simp only [hg, Bool.false_eq_true, false_or] at hC
          by_cases hpy : pi1CexBool ρ y (.allB t φ) = true
          · have hleY : y ≤ evalPV1Pure Y1 (consEnv u ρ) :=
              le_polyBoundFunc_loc (pi1CexPoly (.allB t φ)) ρ (pi1CexBool_bitLen_le _ ρ y hpy)
            have hnot : ¬ (evalPV1Pure Y1 (consEnv u ρ) + 1 ≤ y) := by omega
            simp only [ne_eq, hnot, false_and, ite_false, not_true_eq_false] at hC
          · simp [hpy] at hC
    helper_ok := fun ρ u x _ hL hK => by
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let st := x / 2 ^ bitLen mM
      let y0 := (st + 1) / 2 - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hst_def : x / 2 ^ bitLen mM = st := rfl
      have hy0_def : (st + 1) / 2 - 1 = y0 := rfl
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have hodd_ev : evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) = if st % 2 = 1 then 1 else 0 :=
        hOdd2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hodd : st % 2 = 1 := by
        by_cases h : st % 2 = 1
        · exact h
        · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, h,
            ite_false, not_true_eq_false, evalPV1Pure_onePV1] at hK
          exact False.elim (Nat.one_ne_zero hK)
      have hv_parts : pi1CexBool ρ y0 (.allB t φ) = true ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) := by
        simp only [valid2, evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
          not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, evalPV1Pure_leBFn, hin_ev, mP2,
          evalPV1Pure_comp, hEnv1_2, hmM, hin_def, hst_def, hy0_def] at hv
        refine ⟨?_, ?_⟩
        · cases hc : pi1CexBool ρ y0 (.allB t φ) with
          | true => rfl
          | false => simp only [hc, Bool.false_eq_true, ite_false, not_true_eq_false, false_and] at hv
        · by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
          · exact hl
          · simp only [hl, ite_false, not_true_eq_false, and_false] at hv
      have hpi_parts : fstNat y0 ≤ evalTermPure ρ t ∧ pi1CexBool (consEnv (fstNat y0) ρ) (sndNat y0) φ = true := by
        have hp := hv_parts.1; simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hp.2
      simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
        Nat.one_ne_zero, evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def] at hL hK
      by_cases hphi : evalPV1Pure isPhiLeaf2 (consEnv x (consEnv u ρ)) ≠ 0
      · have hP_k : evalPV1Pure P.leafKind (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))) ≠ 0 ∧
            evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))) = 0 := by
          simp only [isPhiLeaf2, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
            evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def] at hphi
          refine ⟨?_, ?_⟩
          · intro hz; simp [hz] at hphi
          · by_cases hi : evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))) = 0
            · exact hi
            · simp [hi] at hphi
        obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok (consEnv (fstNat y0) ρ) (pairNat 0 u) inn hv_parts.2 hL hP_k.1
        let wφ := evalPV1Pure P.leafWit (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))
        let c := evalPV1Pure (pi1ToS2Cex φ) (consEnv (sndNat y0) (consEnv wφ (consEnv (fstNat y0) ρ)))
        have hc_ev : evalPV1Pure (iteFn isPhiLeaf2
            (.comp (pi1ToS2Cex φ)
              (Fin.cases yφ2 (Fin.cases (.comp P.leafWit envP2_2) (Fin.cases a2 (fun i => .proj i.succ.succ)))))
            (.comp P.helperCol envP2_2)) (consEnv x (consEnv u ρ)) = c := by
          simp only [evalPV1Pure_iteFn, ne_eq, hphi, not_false_eq_true, ite_true, evalPV1Pure_comp]
          congr 1; funext i; cases i using Fin.cases with
          | zero =>
              change evalPV1Pure yφ2 (consEnv x (consEnv u ρ)) = sndNat y0
              simp only [yφ2, evalPV1Pure_sndFn, hY0_2]; rfl
          | succ q => cases q using Fin.cases with
            | zero =>
                change evalPV1Pure (.comp P.leafWit envP2_2) (consEnv x (consEnv u ρ)) = wφ
                simp only [evalPV1Pure_comp, hEnv2_2]; rfl
            | succ r => cases r using Fin.cases with
              | zero =>
                  change evalPV1Pure a2 (consEnv x (consEnv u ρ)) = fstNat y0
                  simp only [a2, evalPV1Pure_fstFn, hY0_2]; rfl
              | succ _ => rfl
        have hc_s2 : s2CexBool (consEnv (fstNat y0) ρ) wφ c φ = true :=
          pi1ToS2Cex_spec φ hpi (consEnv (fstNat y0) ρ) wφ (sndNat y0) hpi_parts.2
        let ΔP : List (BussForm (ctx + 1)) := φ :: Δ.map (·.rename Fin.succ)
        have hc_s2' : s2CexBool (consEnv (fstNat y0) ρ) wφ c
            (ΔP[evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))]'hs_lt) =
            true := by simp [ΔP, hP_k.2, hc_s2]
        obtain ⟨hlc, hpc⟩ := hcex c hc_s2'
        rw [hc_ev]
        refine ⟨by
          rw [evalPV1Pure_maxFn]
          exact Nat.le_trans (Nat.le_trans hlc (hC_le ρ u _ hpi_parts.1)) (Nat.le_max_left _ _), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hodd_ev, hodd,
          Nat.one_ne_zero, oddCol3, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, cP3, evalPV1Pure_comp, hEnv1_3, hEnv3, hmM, hin_def, hst_def,
          hy0_def, hlc, hpc, and_self, or_true, ite_true]
      · have hphi0 : evalPV1Pure isPhiLeaf2 (consEnv x (consEnv u ρ)) = 0 := by omega
        simp only [hphi0, not_true_eq_false, ite_false] at hK
        obtain ⟨hlc, hpc⟩ := P.helper_ok (consEnv (fstNat y0) ρ) (pairNat 0 u) inn hv_parts.2 hL hK
        have hc_ev : evalPV1Pure (iteFn isPhiLeaf2
            (.comp (pi1ToS2Cex φ)
              (Fin.cases yφ2 (Fin.cases (.comp P.leafWit envP2_2) (Fin.cases a2 (fun i => .proj i.succ.succ)))))
            (.comp P.helperCol envP2_2)) (consEnv x (consEnv u ρ)) =
            evalPV1Pure P.helperCol (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))) := by
          simp only [evalPV1Pure_iteFn, hphi0, ne_eq, not_true_eq_false, ite_false, evalPV1Pure_comp, hEnv2_2]; rfl
        rw [hc_ev]
        refine ⟨by
          rw [evalPV1Pure_maxFn]
          exact Nat.le_trans (Nat.le_trans hlc (hC_le ρ u _ hpi_parts.1)) (Nat.le_max_left _ _), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hodd_ev, hodd,
          Nat.one_ne_zero, oddCol3, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, cP3, evalPV1Pure_comp, hEnv1_3, hEnv3, hmM, hin_def, hst_def,
          hy0_def, hlc, hpc, and_self, or_true, ite_true]
    delta_ok := fun ρ u x _ hL hK => by
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let st := x / 2 ^ bitLen mM
      let y0 := (st + 1) / 2 - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hst_def : x / 2 ^ bitLen mM = st := rfl
      have hy0_def : (st + 1) / 2 - 1 = y0 := rfl
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hodd_ev : evalPV1Pure isOdd2 (consEnv x (consEnv u ρ)) = if st % 2 = 1 then 1 else 0 :=
        hOdd2 ρ u x
      by_cases hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0
      · by_cases hodd : st % 2 = 1
        · have hv_parts : pi1CexBool ρ y0 (.allB t φ) = true ∧
              inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)) := by
            simp only [valid2, evalPV1Pure_iteFn, hodd_ev, hodd, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_andBoolFn, hChk2, evalPV1Pure_leBFn, hin_ev, mP2,
              evalPV1Pure_comp, hEnv1_2, hmM, hin_def, hst_def, hy0_def] at hv
            refine ⟨?_, ?_⟩
            · cases hc : pi1CexBool ρ y0 (.allB t φ) with
              | true => rfl
              | false => simp [hc] at hv
            · by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))
              · exact hl
              · simp [hl] at hv
          have ha_le : fstNat y0 ≤ evalTermPure ρ t := by
            have hp := hv_parts.1; simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at hp
            exact hp.2.1
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
            Nat.one_ne_zero, evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def] at hL hK
          have hnot_phi : ¬ (evalPV1Pure isPhiLeaf2 (consEnv x (consEnv u ρ)) ≠ 0) := by
            intro hphi
            simp only [ne_eq, hphi, not_false_eq_true, ite_true, evalPV1Pure_zero] at hK
            exact hK trivial
          have hphi0 : evalPV1Pure isPhiLeaf2 (consEnv x (consEnv u ρ)) = 0 := by omega
          simp only [hphi0, not_true_eq_false, ite_false] at hK
          obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok (consEnv (fstNat y0) ρ) (pairNat 0 u) inn hv_parts.2 hL hK
          let idx := evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))
          have hidx_ne : idx ≠ 0 := by
            intro h0
            apply hnot_phi
            have h0' : evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ))) = 0 := h0
            simp only [isPhiLeaf2, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2_2, hmM, hin_def, hst_def, hy0_def, hL, hK, h0', ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, and_self]
          have hs_sub : idx - 1 < Δ.length := by
            simp only [List.length_cons, List.length_map] at hs_lt; omega
          have hs_out : idx < (.allB t φ :: Δ).length := by
            simp only [List.length_cons, List.length_map] at hs_lt ⊢; exact hs_lt
          let wRaw := evalPV1Pure P.leafWit (consEnv inn (consEnv (pairNat 0 u) (consEnv (fstNat y0) ρ)))
          have htr_ev : evalPV1Pure (.comp (trimDeltaFn Δ)
              (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
              (consEnv x (consEnv u ρ)) =
              evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
            simp only [evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure (predFn (.comp P.leafIdx envP2_2)) (consEnv x (consEnv u ρ)) = idx - 1
                simp only [evalPV1Pure_predFn, evalPV1Pure_comp, hEnv2_2]; rfl
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure (.comp P.leafWit envP2_2) (consEnv x (consEnv u ρ)) = wRaw
                  simp only [evalPV1Pure_comp, hEnv2_2]; rfl
              | succ _ => rfl
          obtain ⟨hwb_tr, hcex_tr⟩ := evalPV1Pure_trimDeltaFn Δ hΔ (idx - 1) hs_sub ρ wRaw
          let ΔO : List (BussForm ctx) := .allB t φ :: Δ
          let ΔP : List (BussForm (ctx + 1)) := φ :: Δ.map (·.rename Fin.succ)
          have hδ_eq : ΔO[idx]'hs_out = Δ[idx - 1]'hs_sub := by
            rcases Nat.exists_eq_succ_of_ne_zero hidx_ne with ⟨k, hk⟩
            simp [ΔO, hk]
          have hδP_eq : ΔP[idx]'hs_lt = (Δ[idx - 1]'hs_sub).rename Fin.succ := by
            rcases Nat.exists_eq_succ_of_ne_zero hidx_ne with ⟨k, hk⟩
            simp [ΔP, hk]
          have hidx_eval : evalPV1Pure (iteFn valid2 (iteFn isOdd2 (.comp P.leafIdx envP2_2) (.zero (ctx + 2)))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = idx := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
              Nat.one_ne_zero, evalPV1Pure_comp, hEnv2_2]; rfl
          have hwit_eval : evalPV1Pure (iteFn valid2
              (iteFn isOdd2
                (.comp (trimDeltaFn Δ)
                  (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                    (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
                (.zero (ctx + 2)))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
              evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
              Nat.one_ne_zero]; exact htr_ev
          refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
          · simp only [hidx_eval, hwit_eval]
            change bitLen _ ≤ (s2WitPoly (ΔO[idx]'hs_out)).eval (maxBitLen ρ)
            rw [hδ_eq]; exact hwb_tr
          · simp only [hidx_eval, hwit_eval] at hy
            change s2CexBool ρ _ y (ΔO[idx]'hs_out) = true at hy
            rw [hδ_eq] at hy
            have hy_raw := hcex_tr y hy
            have hy_P : s2CexBool (consEnv (fstNat y0) ρ) wRaw y (ΔP[idx]'hs_lt) = true := by
              rw [hδP_eq, s2CexBool_rename]; exact hy_raw
            obtain ⟨hlc, hpc⟩ := hcex y hy_P
            refine ⟨by
              rw [evalPV1Pure_maxFn]
              exact Nat.le_trans (Nat.le_trans hlc (hC_le ρ u _ ha_le)) (Nat.le_max_left _ _), ?_⟩
            rw [evalPV1Pure_iteFn, hVal3]
            simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hodd_ev,
              hodd, Nat.one_ne_zero, oddCol3, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn,
              evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cP3, evalPV1Pure_comp, hEnv1_3,
              hEnv3, hmM, hin_def, hst_def, hy0_def, hlc, hpc, and_self, or_true, ite_true]
        · have hst0 : st = 0 := by
            by_cases h0 : st = 0
            · exact h0
            · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
                ite_false, not_true_eq_false, evalPV1Pure_eqBFn, hst_ev, h0, evalPV1Pure_zero] at hL
          have hidx0 : evalPV1Pure (iteFn valid2 (iteFn isOdd2 (.comp P.leafIdx envP2_2) (.zero (ctx + 2)))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
              ite_false, not_true_eq_false, evalPV1Pure_zero]
          have hwit0 : evalPV1Pure (iteFn valid2
              (iteFn isOdd2
                (.comp (trimDeltaFn Δ)
                  (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                    (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
                (.zero (ctx + 2)))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hodd_ev, hodd,
              ite_false, not_true_eq_false, evalPV1Pure_zero]
          refine ⟨by rw [hidx0]; exact Nat.zero_lt_succ _,
            by rw [hwit0, bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
          simp only [hidx0, hwit0, List.getElem_cons_zero] at hy
          have hpy : pi1CexBool ρ y (.allB t φ) = true := hy
          have hleY : y ≤ evalPV1Pure Y1 (consEnv u ρ) :=
            le_polyBoundFunc_loc (pi1CexPoly (.allB t φ)) ρ (pi1CexBool_bitLen_le _ ρ y hpy)
          refine ⟨by rw [evalPV1Pure_maxFn]; exact Nat.le_trans hleY (Nat.le_max_right _ _), ?_⟩
          rw [evalPV1Pure_iteFn, hVal3]
          simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_iteFn, hOdd3, hodd_ev, hodd,
            ite_false, not_true_eq_false, hHub3]
          simp only [hmM, hst_def, hst0, Nat.zero_add, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_le,
            hpy, and_self, or_true, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
      · have hidx0 : evalPV1Pure (iteFn valid2 (iteFn isOdd2 (.comp P.leafIdx envP2_2) (.zero (ctx + 2)))
            (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv, ite_false, evalPV1Pure_zero]
        have hwit0 : evalPV1Pure (iteFn valid2
            (iteFn isOdd2
              (.comp (trimDeltaFn Δ)
                (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                  (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
              (.zero (ctx + 2)))
            (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv, ite_false, evalPV1Pure_zero]
        refine ⟨by rw [hidx0]; exact Nat.zero_lt_succ _,
          by rw [hwit0, bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
        simp only [hidx0, hwit0, List.getElem_cons_zero] at hy
        have hpy : pi1CexBool ρ y (.allB t φ) = true := hy
        have hleY : y ≤ evalPV1Pure Y1 (consEnv u ρ) :=
          le_polyBoundFunc_loc (pi1CexPoly (.allB t φ)) ρ (pi1CexBool_bitLen_le _ ρ y hpy)
        refine ⟨by rw [evalPV1Pure_maxFn]; exact Nat.le_trans hleY (Nat.le_max_right _ _), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [hv, ite_false, evalPV1Pure_onePV1, ne_eq, Nat.one_ne_zero, not_false_eq_true] }


/-- Right sharp universal quantifier rule (`allSharpR`): derives `SeqCPLS Γ (.allSharp t φ :: Δ)`
from `P : SeqCPLS (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
(φ :: Δ.map (·.rename Fin.succ))` using an `arrFitFn` + `anyPrefixS2CexFn` `lexPackNat` DAG
accumulating `|t| + 1` witnesses `w_0, …, w_{|t|}`! -/
def scplsAllSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hΓ : AllSigmaKb 2 Γ) (hΔ : AllSigmaKb 2 Δ)
    (hφ : IsSigma2b φ = true)
    (P : SeqCPLS (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    SeqCPLS Γ (.allSharp t φ :: Δ) :=
  let envP : PolyBound := (lenPoly t.toFunc).max PolyBound.id
  let envPU : PolyBound := (pairPoly (PolyBound.const 0) PolyBound.id).max envP
  let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx ((s2WitPoly φ).comp envP)
  let arrPoly : PolyBound := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul (lenPoly wm)
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx arrPoly
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) :=
    polyBoundFunc (b := false) (ctx + 1) ((lenPoly P.nodeBound).comp envPU)
  let cPMax1 : PV1Func false (ctx + 1) :=
    polyBoundFunc (b := false) (ctx + 1) ((lenPoly P.colorBound).comp envPU)
  let cAll1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s2CexPoly (.allSharp t φ))) (fun i => .proj i.succ)
  let topSt1 : PV1Func false (ctx + 1) :=
    addFn (bitLenFn (.comp t.toFunc (fun i => .proj i.succ))) (onePV1 (ctx + 1))
  let rootIn1 : PV1Func false (ctx + 1) :=
    .comp P.nodeBound
      (Fin.cases (pairFn (.zero (ctx + 1)) (.proj 0))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let wm2 : PV1Func false (ctx + 2) := .comp wm (fun i => .proj i.succ.succ)
  let t2 : PV1Func false (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask1 (fun i => .proj i.succ)
  let topSt2 : PV1Func false (ctx + 2) := .comp topSt1 (fun i => .proj i.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 0)
  let arr2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 0)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 0)
  let j2 : PV1Func false (ctx + 2) := subFn topSt2 st2
  let uP2 : PV1Func false (ctx + 2) := pairFn (.zero (ctx + 2)) (.proj 1)
  let envP1_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases uP2 (Fin.cases j2 (fun i => .proj i.succ.succ))
  let envP2_2 : Fin (ctx + 3) → PV1Func false (ctx + 2) := Fin.cases in2 envP1_2
  let mJ2 : PV1Func false (ctx + 2) := .comp P.nodeBound envP1_2
  let mNext2 : PV1Func false (ctx + 2) :=
    .comp P.nodeBound (Fin.cases uP2 (Fin.cases (succFn j2) (fun i => .proj i.succ.succ)))
  let fit2 : PV1Func false (ctx + 2) := arrFitFn wm2 t2 j2 arr2
  let valid2 : PV1Func false (ctx + 2) :=
    andBoolFn fit2 (iteFn st2 (leBFn in2 mJ2) (onePV1 (ctx + 2)))
  let isBridge2 : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P.isLeaf envP2_2)
      (andBoolFn (.comp P.leafKind envP2_2) (eqBFn (.comp P.leafIdx envP2_2) (.zero (ctx + 2))))
  let wm3 : PV1Func false (ctx + 3) := .comp wm (fun i => .proj i.succ.succ.succ)
  let t3 : PV1Func false (ctx + 3) := .comp t.toFunc (fun i => .proj i.succ.succ.succ)
  let wMask3 : PV1Func false (ctx + 3) := .comp wMask (fun i => .proj i.succ.succ.succ)
  let mMask3 : PV1Func false (ctx + 3) := .comp mMask1 (fun i => .proj i.succ.succ)
  let topSt3 : PV1Func false (ctx + 3) := .comp topSt1 (fun i => .proj i.succ.succ)
  let st3 : PV1Func false (ctx + 3) := lexStageFn wMask3 mMask3 (.proj 1)
  let arr3 : PV1Func false (ctx + 3) := lexWitFn wMask3 mMask3 (.proj 1)
  let in3 : PV1Func false (ctx + 3) := lexInnerFn mMask3 (.proj 1)
  let j3 : PV1Func false (ctx + 3) := subFn topSt3 st3
  let uP3 : PV1Func false (ctx + 3) := pairFn (.zero (ctx + 3)) (.proj 2)
  let envP1_3 : Fin (ctx + 2) → PV1Func false (ctx + 3) :=
    Fin.cases uP3 (Fin.cases j3 (fun i => .proj i.succ.succ.succ))
  let envP3 : Fin (ctx + 4) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 envP1_3)
  let mJ3 : PV1Func false (ctx + 3) := .comp P.nodeBound envP1_3
  let cJ3 : PV1Func false (ctx + 3) := .comp P.colorBound envP1_3
  let fit3 : PV1Func false (ctx + 3) := arrFitFn wm3 t3 j3 arr3
  let valid3 : PV1Func false (ctx + 3) :=
    andBoolFn fit3 (iteFn st3 (leBFn in3 mJ3) (onePV1 (ctx + 3)))
  let gam3 : PV1Func false (ctx + 3) :=
    .comp (allΓCexFn Γ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let any3 : PV1Func false (ctx + 3) :=
    .comp (anyPrefixS2CexFn t wm φ)
      (Fin.cases (.proj 0) (Fin.cases j3 (Fin.cases arr3 (fun i => .proj i.succ.succ.succ))))
  have hEnvJ_mb : ∀ ρ j, j ≤ bitLen (evalTermPure ρ t) →
      maxBitLen (consEnv j ρ) ≤ envP.eval (maxBitLen ρ) := by
    intro ρ j hj
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    exact maxBitLen_cons_le_poly_loc ρ j (lenPoly t.toFunc)
      (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj) ht)
  have hEnvPU_mb : ∀ ρ u j, j ≤ bitLen (evalTermPure ρ t) →
      maxBitLen (consEnv (pairNat 0 u) (consEnv j ρ)) ≤ envPU.eval (maxBitLen (consEnv u ρ)) := by
    intro ρ u j hj
    have hu_le : bitLen u ≤ PolyBound.id.eval (maxBitLen (consEnv u ρ)) := by
      rw [PolyBound.eval_id]
      exact Nat.le_trans (by rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _) (Nat.le_succ _)
    have hp_bl : bitLen (pairNat 0 u) ≤
        (pairPoly (PolyBound.const 0) PolyBound.id).eval (maxBitLen (consEnv u ρ)) :=
      bitLen_pairNat_le_pairPoly (by rw [bitLen_zero, PolyBound.eval_const]; exact Nat.zero_le _) hu_le
    have hρ : maxBitLen ρ ≤ maxBitLen (consEnv u ρ) := by
      rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
    have hj_mb := Nat.le_trans (hEnvJ_mb ρ j hj) (PolyBound.eval_mono envP hρ)
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hp_bl (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans hj_mb (PolyBound.le_eval_max_right _ _ _)⟩
  have hM_bl : ∀ ρ u j, j ≤ bitLen (evalTermPure ρ t) →
      bitLen (evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u j hj
    have h1 := pv1_poly_bitLen P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))
    have h2 := PolyBound.eval_mono (lenPoly P.nodeBound) (hEnvPU_mb ρ u j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly P.nodeBound) envPU (maxBitLen (consEnv u ρ))
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((lenPoly P.nodeBound).comp envPU) (consEnv u ρ))
  have hC_le : ∀ ρ u j, j ≤ bitLen (evalTermPure ρ t) →
      evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv j ρ)) ≤
        evalPV1Pure cPMax1 (consEnv u ρ) := by
    intro ρ u j hj
    have h1 := pv1_poly_bitLen P.colorBound (consEnv (pairNat 0 u) (consEnv j ρ))
    have h2 := PolyBound.eval_mono (lenPoly P.colorBound) (hEnvPU_mb ρ u j hj)
    have h3 := PolyBound.le_eval_comp (lenPoly P.colorBound) envPU (maxBitLen (consEnv u ρ))
    exact le_polyBoundFunc_loc ((lenPoly P.colorBound).comp envPU) (consEnv u ρ)
      (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hW_bl : ∀ ρ j w, j ≤ bitLen (evalTermPure ρ t) →
      bitLen w ≤ (s2WitPoly φ).eval (maxBitLen (consEnv j ρ)) →
      bitLen w ≤ bitLen (evalPV1Pure wm ρ) := by
    intro ρ j w hj hw
    have h2 := PolyBound.eval_mono (s2WitPoly φ) (hEnvJ_mb ρ j hj)
    have h3 := PolyBound.le_eval_comp (s2WitPoly φ) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans hw h2) h3)
      (polyBound_le_bitLen_loc ((s2WitPoly φ).comp envP) ρ)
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
  have hRootIn : ∀ ρ u, evalPV1Pure rootIn1 (consEnv u ρ) =
      evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ)) := by
    intro ρ u; simp only [rootIn1, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure (pairFn (.zero (ctx + 1)) (.proj 0)) (consEnv u ρ) = pairNat 0 u
        simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_zero]
    | succ q => cases q using Fin.cases <;> rfl
  have hTopSt : ∀ ρ u, evalPV1Pure topSt1 (consEnv u ρ) = bitLen (evalTermPure ρ t) + 1 := by
    intro ρ u
    simp only [topSt1, evalPV1Pure_addFn, evalPV1Pure_bitLenFn, evalPV1Pure_comp_shift1,
      evalPV1Pure_termToFunc_loc, evalPV1Pure_onePV1]
  have hSt2 : ∀ ρ u x, evalPV1Pure st2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x
    simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]
  have hArr2 : ∀ ρ u x, evalPV1Pure arr2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x
    simp only [arr2, wMask2, mMask2, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]
  have hIn2 : ∀ ρ u x, evalPV1Pure in2 (consEnv x (consEnv u ρ)) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x
    simp only [in2, mMask2, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hJ2 : ∀ ρ u x, evalPV1Pure j2 (consEnv x (consEnv u ρ)) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x
    simp only [j2, topSt2, evalPV1Pure_subFn, evalPV1Pure_comp_shift1, hTopSt, hSt2]
  have hEnv1_2 : ∀ ρ u x, (fun i => evalPV1Pure (envP1_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (pairNat 0 u)
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uP2 (consEnv x (consEnv u ρ)) = pairNat 0 u
        simp only [uP2, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_one]
    | succ q => cases q using Fin.cases with
      | zero => exact hJ2 ρ u x
      | succ _ => rfl
  have hEnv2_2 : ∀ ρ u x, (fun i => evalPV1Pure (envP2_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat 0 u)
          (consEnv (bitLen (evalTermPure ρ t) + 1 -
            (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => exact hIn2 ρ u x
    | succ q => exact congrFun (hEnv1_2 ρ u x) q
  have hSt3 : ∀ ρ u x y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x y
    simp only [st3, wMask3, mMask3, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2]
  have hArr3 : ∀ ρ u x y, evalPV1Pure arr3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x y
    simp only [arr3, wMask3, mMask3, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2]
  have hIn3 : ∀ ρ u x y, evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x y
    simp only [in3, mMask3, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hJ3 : ∀ ρ u x y, evalPV1Pure j3 (consEnv y (consEnv x (consEnv u ρ))) =
      bitLen (evalTermPure ρ t) + 1 -
        (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x y
    simp only [j3, topSt3, evalPV1Pure_subFn, evalPV1Pure_comp_shift2, hTopSt, hSt3]
  have hEnv1_3 : ∀ ρ u x y, (fun i => evalPV1Pure (envP1_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv (pairNat 0 u)
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uP3 (consEnv y (consEnv x (consEnv u ρ))) = pairNat 0 u
        simp only [uP3, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_two]
    | succ q => cases q using Fin.cases with
      | zero => exact hJ3 ρ u x y
      | succ _ => rfl
  have hEnv3 : ∀ ρ u x y, (fun i => evalPV1Pure (envP3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat 0 u)
          (consEnv (bitLen (evalTermPure ρ t) + 1 -
            (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ)) ρ))) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn3 ρ u x y
      | succ r => exact congrFun (hEnv1_3 ρ u x y) r
  have hVal3 : ∀ ρ u x y, evalPV1Pure valid3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure valid2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y
    have hfit : evalPV1Pure fit3 (consEnv y (consEnv x (consEnv u ρ))) =
        evalPV1Pure fit2 (consEnv x (consEnv u ρ)) :=
      evalPV1Pure_arrFitFn_congr (by rw [evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2])
        (by rw [evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2])
        (by rw [hJ3, hJ2]) (by rw [hArr3, hArr2])
    have hm : evalPV1Pure mJ3 (consEnv y (consEnv x (consEnv u ρ))) =
        evalPV1Pure mJ2 (consEnv x (consEnv u ρ)) := by
      simp only [mJ3, mJ2, evalPV1Pure_comp, hEnv1_3, hEnv1_2]
    simp only [valid3, valid2, evalPV1Pure_andBoolFn, hfit, evalPV1Pure_iteFn, hSt3, hSt2,
      evalPV1Pure_leBFn, hIn3, hIn2, hm, evalPV1Pure_onePV1]
  have hFit2 : ∀ ρ u x,
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) ≤
        bitLen (evalTermPure ρ t) + 1 →
      evalPV1Pure fit2 (consEnv x (consEnv u ρ)) =
        if bitLen ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask ρ)) ≤
          (bitLen (evalTermPure ρ t) + 1 -
            (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ)) *
            bitLen (evalPV1Pure wm ρ) then 1 else 0 := by
    intro ρ u x hst_le
    have h1 := evalPV1Pure_arrFitFn wm2 t2 j2 arr2 (consEnv x (consEnv u ρ)) (by
      rw [hJ2, evalPV1Pure_comp_shift2, evalPV1Pure_termToFunc_loc]; exact Nat.sub_le _ _)
    rw [hJ2, hArr2, evalPV1Pure_comp_shift2] at h1
    exact h1
  have hGam3 : ∀ ρ u x y, evalPV1Pure gam3 (consEnv y (consEnv x (consEnv u ρ))) =
      if allΓCexBool Γ ρ u y then 1 else 0 := by
    intro ρ u x y
    simp only [gam3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun q => .proj q.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv u ρ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_allΓCexFn Γ hΓ]
  have hAny3 : ∀ ρ u x y, evalPV1Pure any3 (consEnv y (consEnv x (consEnv u ρ))) =
      if (List.range (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) /
            2 ^ bitLen (evalPV1Pure wMask ρ))).any (fun j' =>
        s2CexBool (consEnv j' ρ)
          (seqPrefixGet (evalPV1Pure wm ρ)
            ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
              2 ^ bitLen (evalPV1Pure wMask ρ))
            (bitLen (evalTermPure ρ t) + 1 -
              (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) /
                2 ^ bitLen (evalPV1Pure wMask ρ)) j')
          y φ) then 1 else 0 := by
    intro ρ u x y
    simp only [any3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0) (Fin.cases j3 (Fin.cases arr3 (fun q => .proj q.succ.succ.succ))) i)
        (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ))
          (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask ρ)) ρ)) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero => exact hJ3 ρ u x y
        | succ r => cases r using Fin.cases with
          | zero => exact hArr3 ρ u x y
          | succ _ => rfl
    rw [harg, evalPV1Pure_anyPrefixS2CexFn t wm φ hφ ρ y _ _ (Nat.sub_le _ _)]
  have hMNext2 : ∀ ρ u x, evalPV1Pure mNext2 (consEnv x (consEnv u ρ)) =
      evalPV1Pure P.nodeBound (consEnv (pairNat 0 u)
        (consEnv (bitLen (evalTermPure ρ t) + 1 -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) + 1) ρ)) := by
    intro ρ u x; simp only [mNext2, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uP2 (consEnv x (consEnv u ρ)) = pairNat 0 u
        simp only [uP2, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_one]
    | succ q => cases q using Fin.cases with
      | zero =>
          change evalPV1Pure (succFn j2) (consEnv x (consEnv u ρ)) = _
          simp only [evalPV1Pure_succFn, hJ2]; rfl
      | succ _ => rfl
  { nodeBound := lexPackFn wMask1 mMask1 topSt1 (.zero (ctx + 1)) rootIn1
    colorBound := maxFn cPMax1 cAll1
    isLeaf := iteFn valid2
      (iteFn st2 (iteFn isBridge2 (.zero (ctx + 2)) (.comp P.isLeaf envP2_2)) (onePV1 (ctx + 2)))
      (onePV1 (ctx + 2))
    next := iteFn isBridge2
      (lexPackFn wMask2 mMask2 (predFn st2)
        (.comp padAppendPV1Func (vec3 wm2 arr2 (.comp P.leafWit envP2_2)))
        (iteFn (eqBFn st2 (onePV1 (ctx + 2))) (.zero (ctx + 2)) mNext2))
      (lexPackFn wMask2 mMask2 st2 arr2 (.comp P.next envP2_2))
    hasColor := iteFn valid3
      (orBoolFn gam3 (orBoolFn any3
        (iteFn st3 (andBoolFn (leBFn (.proj 0) cJ3) (.comp P.hasColor envP3)) (.zero (ctx + 3)))))
      (onePV1 (ctx + 3))
    leafKind := iteFn valid2 (iteFn st2 (.comp P.leafKind envP2_2) (onePV1 (ctx + 2))) (onePV1 (ctx + 2))
    helperCol := .comp P.helperCol envP2_2
    leafIdx := iteFn valid2 (iteFn st2 (.comp P.leafIdx envP2_2) (.zero (ctx + 2))) (.zero (ctx + 2))
    leafWit := iteFn valid2
      (iteFn st2
        (.comp (trimDeltaFn Δ)
          (Fin.cases (predFn (.comp P.leafIdx envP2_2))
            (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
        (.comp (trimS2Wit (.allSharp t φ))
          (Fin.cases (pairFn (pairFn wm2 t2) arr2) (fun i => .proj i.succ.succ))))
      (.zero (ctx + 2))
    step_dec := fun ρ u x hx hL => by
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_comp_shift1, hTopSt, evalPV1Pure_zero,
        hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hwM2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := evalPV1Pure_comp_shift2 wMask x u ρ
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have harr_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = arr := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
      have hrepack : x = lexPackNat wM mM st arr inn := (lexPackNat_repack wM mM x).symm
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have harr_ev : evalPV1Pure arr2 (consEnv x (consEnv u ρ)) = arr := hArr2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ))) ∨
          st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ u 0 (Nat.zero_le _)) hx
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_pos : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      have hin_le : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ)) := by
        simp only [valid2, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, hst_ev, hst_pos, ne_eq,
          not_false_eq_true, ite_true, evalPV1Pure_leBFn, hin_ev, mJ2, evalPV1Pure_comp, hEnv1_2,
          hmM, hwM, hst_def, hj_def] at hv
        by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))
        · exact hl
        · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
      by_cases hbr : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) ≠ 0
      · simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwM2, hmM2, evalPV1Pure_predFn, hst_ev]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_stage (by omega)
      · have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by omega
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
          hbr0, not_true_eq_false, ite_false, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def,
          hst_def, hj_def] at hL
        have hdec := P.step_dec (consEnv j ρ) (pairNat 0 u) inn hin_le hL
        simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, harr_ev, evalPV1Pure_comp, hEnv2_2, hmM, hwM,
          hin_def, hst_def, hj_def]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM_bl ρ u j hj_le)) hdec
    col_mono := fun ρ u x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_comp_shift1, hTopSt, evalPV1Pure_zero,
        hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hwM2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := evalPV1Pure_comp_shift2 wMask x u ρ
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have harr_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = arr := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have harr_ev : evalPV1Pure arr2 (consEnv x (consEnv u ρ)) = arr := hArr2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ))) ∨
          st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ u 0 (Nat.zero_le _)) hx
      have hst_le : st ≤ bitLen (evalTermPure ρ t) + 1 :=
        htri.elim (fun h => Nat.le_of_eq h.1) Nat.le_of_lt
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hst_pos : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      have hfit_le : bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ) ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ)) := by
        simp only [valid2, evalPV1Pure_andBoolFn, hFit2 ρ u x (by rw [hmM, hwM, hst_def]; exact hst_le),
          evalPV1Pure_iteFn, hst_ev, hst_pos, ne_eq, not_false_eq_true, ite_true,
          evalPV1Pure_leBFn, hin_ev, mJ2, evalPV1Pure_comp, hEnv1_2, hmM, hwM, harr_def, hst_def,
          hj_def] at hv
        refine ⟨?_, ?_⟩
        · by_cases hf : bitLen arr ≤ j * bitLen (evalPV1Pure wm ρ)
          · exact hf
          · simp only [ne_eq, hf, ite_false, not_true_eq_false, and_false, false_and] at hv
        · by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))
          · exact hl
          · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
      by_cases hbr : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) ≠ 0
      · have hbr_parts : evalPV1Pure P.isLeaf (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) ≠ 0 ∧
            evalPV1Pure P.leafKind (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) ≠ 0 ∧
            evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) = 0 := by
          simp only [isBridge2, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
            evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def] at hbr
          refine ⟨?_, ?_, ?_⟩
          · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
          · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
          · by_cases hi : evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) = 0
            · exact hi
            · simp only [ne_eq, hi, ite_false, not_true_eq_false, and_false, false_and] at hbr
        obtain ⟨hs_lt, hwb, hcex⟩ := P.delta_ok (consEnv j ρ) (pairNat 0 u) inn hfit_le.2 hbr_parts.1 hbr_parts.2.1
        let ΔP : List (BussForm (ctx + 1)) := φ :: Δ.map (·.rename Fin.succ)
        have hwb' : bitLen (evalPV1Pure P.leafWit (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))) ≤
            (s2WitPoly φ).eval (maxBitLen (consEnv j ρ)) := by
          change bitLen _ ≤ (s2WitPoly (ΔP[evalPV1Pure P.leafIdx _]'hs_lt)).eval _ at hwb
          simp only [ΔP, hbr_parts.2.2, List.getElem_cons_zero] at hwb; exact hwb
        let wJ := evalPV1Pure P.leafWit (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))
        let arr' := padAppendNat (evalPV1Pure wm ρ) arr wJ
        let nxtIn := if st = 1 then 0 else evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (j + 1) ρ))
        have hnxt_ev : evalPV1Pure (iteFn isBridge2
            (lexPackFn wMask2 mMask2 (predFn st2)
              (.comp padAppendPV1Func (vec3 wm2 arr2 (.comp P.leafWit envP2_2)))
              (iteFn (eqBFn st2 (onePV1 (ctx + 2))) (.zero (ctx + 2)) mNext2))
            (lexPackFn wMask2 mMask2 st2 arr2 (.comp P.next envP2_2)))
            (consEnv x (consEnv u ρ)) = lexPackNat wM mM (st - 1) arr' nxtIn := by
          simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
            evalPV1Pure_lexPackFn, hwM2, hmM2, evalPV1Pure_predFn, hst_ev,
            evalPV1Pure_padAppendFn, harr_ev, evalPV1Pure_eqBFn, evalPV1Pure_onePV1,
            evalPV1Pure_zero, hMNext2]
          have hwm2_e : evalPV1Pure wm2 (consEnv x (consEnv u ρ)) = evalPV1Pure wm ρ := by
            rw [evalPV1Pure_comp_shift2]
          have hwJ_e : evalPV1Pure (.comp P.leafWit envP2_2) (consEnv x (consEnv u ρ)) = wJ := by
            simp only [evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def]; rfl
          rw [hwm2_e, hwJ_e]
          simp only [hmM, hwM, hst_def, hj_def]
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, arr', nxtIn, wJ]
          · simp only [hs1, ite_false, ne_eq, not_true_eq_false, arr', nxtIn, wJ]
        rw [hnxt_ev] at hC
        have hwJ_bl : bitLen wJ ≤ bitLen (evalPV1Pure wm ρ) := hW_bl ρ j wJ hj_le hwb'
        have harr'_fit : bitLen arr' ≤ (j + 1) * bitLen (evalPV1Pure wm ρ) := by
          have h1 := SeqCPLSPi1AndInd.bitLen_padAppendNat_le (evalPV1Pure wm ρ) arr wJ
          have h2 : j * bitLen (evalPV1Pure wm ρ) + bitLen (evalPV1Pure wm ρ) =
              (j + 1) * bitLen (evalPV1Pure wm ρ) := by
            rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_trans h1 (by rw [← h2]; exact Nat.add_le_add_right hfit_le.1 _)
        have harr'_bl : bitLen arr' ≤ bitLen wM := hArr_bl ρ (j + 1) arr' (by omega) harr'_fit
        have hnxtIn_bl : bitLen nxtIn ≤ bitLen mM := by
          dsimp only [nxtIn]
          by_cases hs1 : st = 1
          · simp only [hs1, ite_true, bitLen_zero]; exact Nat.zero_le _
          · simp only [hs1, ite_false]; exact hM_bl ρ u (j + 1) (by omega)
        obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st - 1)
          (w := arr') (inner := nxtIn) harr'_bl hnxtIn_bl
        have hj'_eq : bitLen (evalTermPure ρ t) + 1 - (st - 1) = j + 1 := by omega
        have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM (st - 1) arr' nxtIn) (consEnv u ρ)) ≠ 0 := by
          simp only [valid2, evalPV1Pure_andBoolFn,
            hFit2 ρ u _ (by rw [hmM, hwM, hu3]; omega),
            evalPV1Pure_iteFn, hSt2, hIn2, hmM, hwM, hu1, hu2, hu3, hj'_eq, harr'_fit, ite_true,
            ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and]
          by_cases hs1 : st = 1
          · have hsub0 : st - 1 = 0 := by omega
            simp only [ne_eq, hsub0, not_true_eq_false, ite_false, evalPV1Pure_onePV1,
              Nat.one_ne_zero, not_false_eq_true, ite_true]
          · have hsub_ne : st - 1 ≠ 0 := by omega
            have hnxt_le : nxtIn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (j + 1) ρ)) := by
              simp only [nxtIn, hs1, ite_false]; exact Nat.le_refl _
            simp only [ne_eq, hsub_ne, not_false_eq_true, ite_true, evalPV1Pure_leBFn, hIn2, mJ2,
              evalPV1Pure_comp, hEnv1_2, hmM, hwM, hu1, hu3, hj'_eq, hnxt_le, Nat.one_ne_zero]
        rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
        simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
          hAny3, evalPV1Pure_iteFn, hSt3, hmM, hwM, hu1, hu2, hu3, hj'_eq, hst_def, harr_def,
          hj_def, hst_pos] at hC ⊢
        cases hg : allΓCexBool Γ ρ u y with
        | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
        | false =>
            simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
            by_cases hany' : (List.range (j + 1)).any (fun j' =>
                s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') y φ) = true
            · simp only [List.any_eq_true, List.mem_range] at hany'
              rcases hany' with ⟨j', hj'lt, hcj'⟩
              by_cases hlt : j' < j
              · have hsp := seqPrefixGet_padAppend (arr := arr) (j := j) (j' := j') hwJ_bl (by omega)
                have hne_j : j' ≠ j := by omega
                simp only [hne_j, ite_false] at hsp
                change s2CexBool (consEnv j' ρ)
                  (seqPrefixGet (evalPV1Pure wm ρ) (padAppendNat (evalPV1Pure wm ρ) arr wJ) (j + 1) j')
                  y φ = true at hcj'
                rw [hsp] at hcj'
                have hany0 : (List.range j).any (fun j' =>
                    s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ) = true := by
                  simp only [List.any_eq_true, List.mem_range]; exact ⟨j', hlt, hcj'⟩
                simp only [ne_eq, hany0, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
              · have heq : j' = j := by omega
                subst heq
                have hsp := seqPrefixGet_padAppend (arr := arr) (j := j) (j' := j) hwJ_bl (Nat.le_refl j)
                simp only [ite_true] at hsp
                change s2CexBool (consEnv j ρ)
                  (seqPrefixGet (evalPV1Pure wm ρ) (padAppendNat (evalPV1Pure wm ρ) arr wJ) (j + 1) j)
                  y φ = true at hcj'
                rw [hsp] at hcj'
                have hcj_P : s2CexBool (consEnv j ρ) wJ y
                    (ΔP[evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))]'hs_lt) =
                    true := by simp only [ΔP, hbr_parts.2.2, List.getElem_cons_zero]; exact hcj'
                obtain ⟨hlc, hpc⟩ := hcex y hcj_P
                simp only [ne_eq, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
                  consEnv_zero, cJ3, evalPV1Pure_comp, hEnv1_3, hEnv3, hmM, hwM, hin_def, hst_def,
                  hj_def, hlc, hpc, ite_true, Nat.one_ne_zero, not_false_eq_true, and_self, or_true]
            · have hany'_f : (List.range (j + 1)).any (fun j' =>
                  s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr' (j + 1) j') y φ) = false :=
                Bool.eq_false_iff.mpr hany'
              simp only [ne_eq, hany'_f, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC
              exfalso
              by_cases hs1 : st = 1
              · have hsub0 : st - 1 = 0 := by omega
                simp only [ne_eq, hsub0, not_true_eq_false, ite_false, evalPV1Pure_zero] at hC
              · have hsub_ne : st - 1 ≠ 0 := by omega
                have hnxt_eq : nxtIn = evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (j + 1) ρ)) := by
                  simp only [nxtIn, hs1, ite_false]
                simp only [ne_eq, hsub_ne, not_false_eq_true, ite_true, evalPV1Pure_andBoolFn,
                  evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ3, evalPV1Pure_comp,
                  hEnv1_3, hEnv3, hmM, hwM, hu1, hu3, hj'_eq] at hC
                rw [hnxt_eq] at hC
                by_cases hlc : y ≤ evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv (j + 1) ρ))
                · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
                  have hpn : evalPV1Pure P.hasColor (consEnv y
                      (consEnv (evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv (j + 1) ρ)))
                        (consEnv (pairNat 0 u) (consEnv (j + 1) ρ)))) ≠ 0 := by
                    intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                  have hrub := P.root_ub (consEnv (j + 1) ρ) (pairNat 0 u) y hlc hpn
                  simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, s2CexBool,
                    evalTermPure_bitLenTerm, evalTermPure_rename,
                    allΓCexBool_map_rename_succ, Bool.or_eq_true] at hrub
                  rcases hrub with hbad | hg2
                  · have hle_j : evalTermPure (consEnv (j + 1) ρ) (.var 0) ≤
                        evalTermPure (consEnv (j + 1) ρ) (bitLenTerm (t.rename Fin.succ)) := by
                      have hbt : evalTermPure (consEnv (j + 1) ρ) (bitLenTerm (t.rename Fin.succ)) =
                          bitLen (evalTermPure ρ t) :=
                        (evalTermPure_bitLenTerm (consEnv (j + 1) ρ) (t.rename Fin.succ)).trans
                          (congrArg bitLen (evalTermPure_rename Fin.succ (consEnv (j + 1) ρ) t))
                      rw [hbt]
                      change j + 1 ≤ bitLen (evalTermPure ρ t); omega
                    simp only [Bool.and_eq_true] at hbad
                    exact (of_decide_eq_true hbad.2) hle_j
                  · rw [hg] at hg2; cases hg2
                · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
      · have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by omega
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
          hbr0, not_true_eq_false, ite_false, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def,
          hst_def, hj_def] at hL
        have hdec := P.step_dec (consEnv j ρ) (pairNat 0 u) inn hfit_le.2 hL
        let nxtIn := evalPV1Pure P.next (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))
        have hnxt_ev : evalPV1Pure (iteFn isBridge2
            (lexPackFn wMask2 mMask2 (predFn st2)
              (.comp padAppendPV1Func (vec3 wm2 arr2 (.comp P.leafWit envP2_2)))
              (iteFn (eqBFn st2 (onePV1 (ctx + 2))) (.zero (ctx + 2)) mNext2))
            (lexPackFn wMask2 mMask2 st2 arr2 (.comp P.next envP2_2)))
            (consEnv x (consEnv u ρ)) = lexPackNat wM mM st arr nxtIn := by
          simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
            evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, harr_ev, evalPV1Pure_comp, hEnv2_2, hmM,
            hwM, hin_def, hst_def, hj_def]; rfl
        rw [hnxt_ev] at hC
        have harr_bl : bitLen arr ≤ bitLen wM := hArr_bl ρ j arr (by omega) hfit_le.1
        have hnxt_bl : bitLen nxtIn ≤ bitLen mM :=
          Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hfit_le.2)) (hM_bl ρ u j hj_le)
        obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st)
          (w := arr) (inner := nxtIn) harr_bl hnxt_bl
        have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM st arr nxtIn) (consEnv u ρ)) ≠ 0 := by
          have hle_n : nxtIn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ)) :=
            Nat.le_trans (Nat.le_of_lt hdec) hfit_le.2
          simp only [valid2, evalPV1Pure_andBoolFn,
            hFit2 ρ u _ (by rw [hmM, hwM, hu3]; exact hst_le),
            evalPV1Pure_iteFn, hSt2, hIn2, hmM, hwM, hu1, hu2, hu3, hj_def, hfit_le.1, hst_pos,
            evalPV1Pure_leBFn, mJ2, evalPV1Pure_comp, hEnv1_2, hle_n, ite_true, ne_eq,
            Nat.one_ne_zero, not_false_eq_true, and_self]
        rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
        simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
          hAny3, evalPV1Pure_iteFn, hSt3, hmM, hwM, hu1, hu2, hu3, hst_def, harr_def, hj_def,
          hst_pos, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ3,
          evalPV1Pure_comp, hEnv1_3, hEnv3, hin_def] at hC ⊢
        cases hg : allΓCexBool Γ ρ u y with
        | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
        | false =>
            simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
            by_cases hany0 : (List.range j).any (fun j' =>
                s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ) = true
            · simp only [ne_eq, hany0, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
            · have hany_f : (List.range j).any (fun j' =>
                  s2CexBool (consEnv j' ρ) (seqPrefixGet (evalPV1Pure wm ρ) arr j j') y φ) = false :=
                Bool.eq_false_iff.mpr hany0
              simp only [ne_eq, hany_f, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv j ρ))
              · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
                have hpn : evalPV1Pure P.hasColor (consEnv y (consEnv nxtIn
                    (consEnv (pairNat 0 u) (consEnv j ρ)))) ≠ 0 := by
                  intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                have hpm := P.col_mono (consEnv j ρ) (pairNat 0 u) inn y hfit_le.2 hL hpn
                simp only [ne_eq, hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
              · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
    root_ub := fun ρ u y _ hC => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let rIn := evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ))
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_comp_shift1, hTopSt, evalPV1Pure_zero,
        hRootIn] at hC
      change evalPV1Pure (iteFn valid3 _ _)
        (consEnv y (consEnv (lexPackNat wM mM (bitLen (evalTermPure ρ t) + 1) 0 rIn) (consEnv u ρ))) ≠ 0 at hC
      obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM)
        (stage := bitLen (evalTermPure ρ t) + 1) (w := 0) (inner := rIn)
        (by rw [bitLen_zero]; exact Nat.zero_le _) (hM_bl ρ u 0 (Nat.zero_le _))
      have hv_r : evalPV1Pure valid2 (consEnv (lexPackNat wM mM
          (bitLen (evalTermPure ρ t) + 1) 0 rIn) (consEnv u ρ)) ≠ 0 := by
        have hr_le : rIn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ)) := Nat.le_refl _
        simp only [valid2, evalPV1Pure_andBoolFn,
          hFit2 ρ u _ (by rw [hmM, hwM, hu3]),
          evalPV1Pure_iteFn, hSt2, hIn2, hmM, hwM, hu1, hu2, hu3, Nat.sub_self, bitLen_zero,
          Nat.zero_le, Nat.succ_ne_zero, evalPV1Pure_leBFn, mJ2, evalPV1Pure_comp, hEnv1_2, hr_le,
          ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_self]
      rw [evalPV1Pure_iteFn, hVal3] at hC
      simp only [ne_eq, hv_r, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3, hAny3,
        evalPV1Pure_iteFn, hSt3, hmM, hwM, hu1, hu2, hu3, Nat.sub_self, List.range_zero,
        List.any_nil, Bool.false_eq_true, ite_false, not_true_eq_false, false_or, Nat.succ_ne_zero,
        evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ3,
        evalPV1Pure_comp, hEnv1_3, hEnv3] at hC
      cases hg : allΓCexBool Γ ρ u y with
      | true => rfl
      | false =>
          exfalso
          simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC
          by_cases hlc : y ≤ evalPV1Pure P.colorBound (consEnv (pairNat 0 u) (consEnv 0 ρ))
          · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
            have hpn : evalPV1Pure P.hasColor (consEnv y (consEnv rIn
                (consEnv (pairNat 0 u) (consEnv 0 ρ)))) ≠ 0 := by
              intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
            have hrub := P.root_ub (consEnv 0 ρ) (pairNat 0 u) y hlc hpn
            simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, s2CexBool, evalTermPure_bitLenTerm,
              evalTermPure, evalTerm_var, evalTerm_rename, consEnv_zero,
              allΓCexBool_map_rename_succ, Bool.or_eq_true] at hrub
            rcases hrub with hbad | hg2
            · simp only [Bool.and_eq_true] at hbad
              exact (of_decide_eq_true hbad.2) (Nat.zero_le _)
            · rw [hg] at hg2; cases hg2
          · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
    helper_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_comp_shift1, hTopSt, evalPV1Pure_zero,
        hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ))) ∨
          st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ u 0 (Nat.zero_le _)) hx
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hst_pos : st ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hz,
          not_true_eq_false, ite_false, evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
      have hin_le : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ)) := by
        simp only [valid2, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, hst_ev, hst_pos, ne_eq,
          not_false_eq_true, ite_true, evalPV1Pure_leBFn, hin_ev, mJ2, evalPV1Pure_comp, hEnv1_2,
          hmM, hwM, hst_def, hj_def] at hv
        by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))
        · exact hl
        · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
      simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
        evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def] at hK
      have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by
        simp only [isBridge2, evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def,
          hst_def, hj_def, hK, ne_eq, not_true_eq_false, false_and, and_false, ite_false]
      simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos, hbr0,
        not_true_eq_false, ite_false, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def,
        hj_def] at hL
      obtain ⟨hlc, hpc⟩ := P.helper_ok (consEnv j ρ) (pairNat 0 u) inn hin_le hL hK
      have hcol : evalPV1Pure (.comp P.helperCol envP2_2) (consEnv x (consEnv u ρ)) =
          evalPV1Pure P.helperCol (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) := by
        simp only [evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def]
      rw [hcol]
      refine ⟨by
        rw [evalPV1Pure_maxFn]
        exact Nat.le_trans (Nat.le_trans hlc (hC_le ρ u j hj_le)) (Nat.le_max_left _ _), ?_⟩
      rw [evalPV1Pure_iteFn, hVal3]
      simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_iteFn,
        hSt3, hmM, hwM, hst_def, hst_pos, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
        evalPV1Pure_proj, consEnv_zero, cJ3, evalPV1Pure_comp, hEnv1_3, hEnv3, hin_def, hj_def,
        hlc, hpc, Nat.one_ne_zero, and_self, or_true]
    delta_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, wMask1, evalPV1Pure_comp_shift1, hTopSt, evalPV1Pure_zero,
        hRootIn] at hx
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let arr := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let j := bitLen (evalTermPure ρ t) + 1 - st
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have harr_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = arr := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hj_def : bitLen (evalTermPure ρ t) + 1 - st = j := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have harr_ev : evalPV1Pure arr2 (consEnv x (consEnv u ρ)) = arr := hArr2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htri : (st = bitLen (evalTermPure ρ t) + 1 ∧ arr = 0 ∧
          inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv 0 ρ))) ∨
          st < bitLen (evalTermPure ρ t) + 1 :=
        lexPackNat_le_root (hM_bl ρ u 0 (Nat.zero_le _)) hx
      by_cases hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0
      · by_cases hst_pos : st ≠ 0
        · have hj_le : j ≤ bitLen (evalTermPure ρ t) := by omega
          have hin_le : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ)) := by
            simp only [valid2, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, hst_ev, hst_pos, ne_eq,
              not_false_eq_true, ite_true, evalPV1Pure_leBFn, hin_ev, mJ2, evalPV1Pure_comp, hEnv1_2,
              hmM, hwM, hst_def, hj_def] at hv
            by_cases hl : inn ≤ evalPV1Pure P.nodeBound (consEnv (pairNat 0 u) (consEnv j ρ))
            · exact hl
            · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
            evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def] at hK
          have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by
            by_cases hb : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0
            · exact hb
            · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev,
                hst_pos, hb, evalPV1Pure_zero] at hL
              exact False.elim (hL trivial)
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
            hbr0, not_true_eq_false, ite_false, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def,
            hst_def, hj_def] at hL
          obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok (consEnv j ρ) (pairNat 0 u) inn hin_le hL hK
          let idx := evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))
          have hidx_ne : idx ≠ 0 := by
            intro h0
            have h0' : evalPV1Pure P.leafIdx (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ))) = 0 := h0
            simp only [isBridge2, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def, hL, hK, h0', ite_true,
              ne_eq, Nat.one_ne_zero, not_false_eq_true, and_self] at hbr0
          have hs_sub : idx - 1 < Δ.length := by
            simp only [List.length_cons, List.length_map] at hs_lt; omega
          have hs_out : idx < (.allSharp t φ :: Δ).length := by
            simp only [List.length_cons, List.length_map] at hs_lt ⊢; exact hs_lt
          let wRaw := evalPV1Pure P.leafWit (consEnv inn (consEnv (pairNat 0 u) (consEnv j ρ)))
          have htr_ev : evalPV1Pure (.comp (trimDeltaFn Δ)
              (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
              (consEnv x (consEnv u ρ)) =
              evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
            simp only [evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure (predFn (.comp P.leafIdx envP2_2)) (consEnv x (consEnv u ρ)) = idx - 1
                simp only [evalPV1Pure_predFn, evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def,
                  hst_def, hj_def]; rfl
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure (.comp P.leafWit envP2_2) (consEnv x (consEnv u ρ)) = wRaw
                  simp only [evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def]; rfl
              | succ _ => rfl
          obtain ⟨hwb_tr, hcex_tr⟩ := evalPV1Pure_trimDeltaFn Δ hΔ (idx - 1) hs_sub ρ wRaw
          let ΔO : List (BussForm ctx) := .allSharp t φ :: Δ
          let ΔP : List (BussForm (ctx + 1)) := φ :: Δ.map (·.rename Fin.succ)
          have hδ_eq : ΔO[idx]'hs_out = Δ[idx - 1]'hs_sub := by
            rcases Nat.exists_eq_succ_of_ne_zero hidx_ne with ⟨k, hk⟩
            simp [ΔO, hk]
          have hδP_eq : ΔP[idx]'hs_lt = (Δ[idx - 1]'hs_sub).rename Fin.succ := by
            rcases Nat.exists_eq_succ_of_ne_zero hidx_ne with ⟨k, hk⟩
            simp [ΔP, hk]
          have hidx_eval : evalPV1Pure (iteFn valid2 (iteFn st2 (.comp P.leafIdx envP2_2)
              (.zero (ctx + 2))) (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = idx := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos,
              evalPV1Pure_comp, hEnv2_2, hmM, hwM, hin_def, hst_def, hj_def]; rfl
          have hwit_eval : evalPV1Pure (iteFn valid2
              (iteFn st2
                (.comp (trimDeltaFn Δ)
                  (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                    (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
                (.comp (trimS2Wit (.allSharp t φ))
                  (Fin.cases (pairFn (pairFn wm2 t2) arr2) (fun i => .proj i.succ.succ))))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
              evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst_pos]
            exact htr_ev
          refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
          · simp only [hidx_eval, hwit_eval]
            change bitLen _ ≤ (s2WitPoly (ΔO[idx]'hs_out)).eval (maxBitLen ρ)
            rw [hδ_eq]; exact hwb_tr
          · simp only [hidx_eval, hwit_eval] at hy
            change s2CexBool ρ _ y (ΔO[idx]'hs_out) = true at hy
            rw [hδ_eq] at hy
            have hy_raw := hcex_tr y hy
            have hy_P : s2CexBool (consEnv j ρ) wRaw y (ΔP[idx]'hs_lt) = true := by
              rw [hδP_eq, s2CexBool_rename]; exact hy_raw
            obtain ⟨hlc, hpc⟩ := hcex y hy_P
            refine ⟨by
              rw [evalPV1Pure_maxFn]
              exact Nat.le_trans (Nat.le_trans hlc (hC_le ρ u j hj_le)) (Nat.le_max_left _ _), ?_⟩
            rw [evalPV1Pure_iteFn, hVal3]
            simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
              evalPV1Pure_iteFn, hSt3, hmM, hwM, hst_def, hst_pos, evalPV1Pure_andBoolFn,
              evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cJ3, evalPV1Pure_comp, hEnv1_3,
              hEnv3, hin_def, hj_def, hlc, hpc, Nat.one_ne_zero, and_self, or_true]
        · have hst0 : st = 0 := by omega
          have hidx0 : evalPV1Pure (iteFn valid2 (iteFn st2 (.comp P.leafIdx envP2_2)
              (.zero (ctx + 2))) (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst0,
              not_true_eq_false, ite_false, evalPV1Pure_zero]
          have htrim_ev : evalPV1Pure (iteFn valid2
              (iteFn st2
                (.comp (trimDeltaFn Δ)
                  (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                    (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
                (.comp (trimS2Wit (.allSharp t φ))
                  (Fin.cases (pairFn (pairFn wm2 t2) arr2) (fun i => .proj i.succ.succ))))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
              evalPV1Pure (trimS2Wit (.allSharp t φ))
                (consEnv (pairNat (pairNat (evalPV1Pure wm ρ) (evalTermPure ρ t)) arr) ρ) := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hst_ev, hst0,
              not_true_eq_false, ite_false, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure (pairFn (pairFn wm2 t2) arr2) (consEnv x (consEnv u ρ)) = _
                simp only [evalPV1Pure_pairFn, harr_ev]
                have ht2_e : evalPV1Pure t2 (consEnv x (consEnv u ρ)) = evalTermPure ρ t := by
                  rw [evalPV1Pure_comp_shift2, evalPV1Pure_termToFunc_loc]
                have hwm2_e : evalPV1Pure wm2 (consEnv x (consEnv u ρ)) = evalPV1Pure wm ρ :=
                  evalPV1Pure_comp_shift2 wm x u ρ
                rw [ht2_e, hwm2_e, consEnv_zero]
            | succ _ => rfl
          obtain ⟨hwb, htr⟩ := trimS2Wit_spec (.allSharp t φ) ρ
            (pairNat (pairNat (evalPV1Pure wm ρ) (evalTermPure ρ t)) arr) hφ
          refine ⟨by rw [hidx0]; exact Nat.zero_lt_succ _, by simp only [hidx0, htrim_ev]; exact hwb,
            fun y hy => ?_⟩
          simp only [hidx0, htrim_ev, List.getElem_cons_zero] at hy
          have hy_raw := htr y hy
          have hy_le : y ≤ evalPV1Pure cAll1 (consEnv u ρ) :=
            le_polyBoundFunc_loc (s2CexPoly (.allSharp t φ)) ρ
              (s2CexBool_bitLen_le (.allSharp t φ) ρ _ y hy_raw)
          refine ⟨by rw [evalPV1Pure_maxFn]; exact Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
          rw [evalPV1Pure_iteFn, hVal3]
          simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hAny3, hmM, hwM,
            harr_def, hst_def, hst0, Nat.sub_zero]
          simp only [s2CexBool, List.any_eq_true, List.mem_range] at hy_raw
          have hany_t : (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun j' =>
              s2CexBool (consEnv j' ρ)
                (seqPrefixGet (evalPV1Pure wm ρ) arr (bitLen (evalTermPure ρ t) + 1) j') y φ) =
              true := by
            simp only [List.any_eq_true, List.mem_range]
            rcases hy_raw with ⟨j', hj', hcj'⟩
            rw [← seqPrefixGet_eq_seqGetNat (evalPV1Pure wm ρ) (evalTermPure ρ t) arr j'] at hcj'
            exact ⟨j', hj', hcj'⟩
          simp only [ne_eq, hany_t, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or, or_true]
      · have hv0 : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) = 0 := by omega
        have hidx0 : evalPV1Pure (iteFn valid2 (iteFn st2 (.comp P.leafIdx envP2_2)
            (.zero (ctx + 2))) (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv0, ne_eq, not_true_eq_false, ite_false, evalPV1Pure_zero]
        have hwit0 : evalPV1Pure (iteFn valid2
            (iteFn st2
              (.comp (trimDeltaFn Δ)
                (Fin.cases (predFn (.comp P.leafIdx envP2_2))
                  (Fin.cases (.comp P.leafWit envP2_2) (fun i => .proj i.succ.succ))))
              (.comp (trimS2Wit (.allSharp t φ))
                (Fin.cases (pairFn (pairFn wm2 t2) arr2) (fun i => .proj i.succ.succ))))
            (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv0, ne_eq, not_true_eq_false, ite_false, evalPV1Pure_zero]
        refine ⟨by rw [hidx0]; exact Nat.zero_lt_succ _,
          by rw [hwit0, bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
        simp only [hidx0, hwit0, List.getElem_cons_zero] at hy
        have hy_le : y ≤ evalPV1Pure cAll1 (consEnv u ρ) :=
          le_polyBoundFunc_loc (s2CexPoly (.allSharp t φ)) ρ
            (s2CexBool_bitLen_le (.allSharp t φ) ρ 0 y hy)
        refine ⟨by rw [evalPV1Pure_maxFn]; exact Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [hv0, not_true_eq_false, ite_false, evalPV1Pure_onePV1, ne_eq, Nat.one_ne_zero,
          not_false_eq_true] }

/-! ## Section 2: Left & Right Existential Quantifier `SeqCPLS` Rules -/

/-- Unified left existential helper (`scplsExLeftBounded`): instantiates free variable `0` of `P`
with `a = fstNat (fstNat u)` when `a ≤ bTerm(ρ)` (trimming `Δ`-leaves via `trimDeltaFn Δ`) and
emits a color-`0` helper leaf when `¬ (a ≤ bTerm(ρ))`. -/
def scplsExLeftBounded {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (bTerm : PV1Term false ctx) (bRen : PV1Term false (ctx + 1))
    (exForm : BussForm ctx) (φ : BussForm (ctx + 1))
    (hbRen : ∀ ρ a, evalTermPure (consEnv a ρ) bRen = evalTermPure ρ bTerm)
    (hExCex : ∀ ρ w y, s2CexBool ρ w y exForm =
      if fstNat w ≤ evalTermPure ρ bTerm then s2CexBool (consEnv (fstNat w) ρ) (sndNat w) y φ
      else decide (y = 0))
    (hΔ : AllSigmaKb 2 Δ)
    (P : SeqCPLS (.le (.var 0) bRen :: φ :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    SeqCPLS (exForm :: Γ) Δ :=
  let a1 : PV1Func false (ctx + 1) := fstFn (fstFn (.proj 0))
  let uP1 : PV1Func false (ctx + 1) :=
    pairFn (.zero (ctx + 1)) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
  let cond1 : PV1Func false (ctx + 1) :=
    leBFn a1 (.comp bTerm.toFunc (fun i => .proj i.succ))
  let cond2 : PV1Func false (ctx + 2) := .comp cond1 (fun i => .proj i.succ)
  let cond3 : PV1Func false (ctx + 3) := .comp cond1 (fun i => .proj i.succ.succ)
  let env1 : Fin (ctx + 2) → PV1Func false (ctx + 1) :=
    Fin.cases uP1 (Fin.cases a1 (fun i => .proj i.succ))
  let env2 : Fin (ctx + 3) → PV1Func false (ctx + 2) :=
    Fin.cases (.proj 0) (fun i => .comp (env1 i) (fun j => .proj j.succ))
  let env3 : Fin (ctx + 4) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun i => .comp (env1 i) (fun j => .proj j.succ.succ)))
  have hCond1 : ∀ ρ u, evalPV1Pure cond1 (consEnv u ρ) =
      if fstNat (fstNat u) ≤ evalTermPure ρ bTerm then 1 else 0 := by
    intro ρ u
    simp only [cond1, a1, evalPV1Pure_leBFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1, evalPV1Pure_termToFunc_loc]
  have hEnv1 : ∀ ρ u, (fun i => evalPV1Pure (env1 i) (consEnv u ρ)) =
      consEnv (pairNat 0 (pairNat (sndNat (fstNat u)) (sndNat u)))
        (consEnv (fstNat (fstNat u)) ρ) := by
    intro ρ u; funext i; cases i using Fin.cases with
    | zero =>
        simp only [env1, uP1, Fin.cases_zero, evalPV1Pure_pairFn, evalPV1Pure_zero,
          evalPV1Pure_sndFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
    | succ q => cases q using Fin.cases with
      | zero =>
          simp only [env1, a1, Fin.cases_succ, Fin.cases_zero, evalPV1Pure_fstFn,
            evalPV1Pure_proj, consEnv_zero]; rfl
      | succ _ => rfl
  have hEnv2 : ∀ ρ u x, (fun i => evalPV1Pure (env2 i) (consEnv x (consEnv u ρ))) =
      consEnv x (consEnv (pairNat 0 (pairNat (sndNat (fstNat u)) (sndNat u)))
        (consEnv (fstNat (fstNat u)) ρ)) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q =>
        dsimp only [env2, Fin.cases_succ]
        rw [evalPV1Pure_comp_shift1]
        exact congrFun (hEnv1 ρ u) q
  have hEnv3 : ∀ ρ u x y, (fun i => evalPV1Pure (env3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv x (consEnv (pairNat 0 (pairNat (sndNat (fstNat u)) (sndNat u)))
        (consEnv (fstNat (fstNat u)) ρ))) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ r =>
          dsimp only [env3, Fin.cases_succ]
          rw [evalPV1Pure_comp_shift2]
          exact congrFun (hEnv1 ρ u) r
  { nodeBound := iteFn cond1 (.comp P.nodeBound env1) (.zero (ctx + 1))
    colorBound := iteFn cond1 (.comp P.colorBound env1) (.zero (ctx + 1))
    isLeaf := iteFn cond2 (.comp P.isLeaf env2) (onePV1 (ctx + 2))
    next := iteFn cond2 (.comp P.next env2) (.zero (ctx + 2))
    hasColor := iteFn cond3 (.comp P.hasColor env3) (eqBFn (.proj 0) (.zero (ctx + 3)))
    leafKind := iteFn cond2 (.comp P.leafKind env2) (.zero (ctx + 2))
    helperCol := iteFn cond2 (.comp P.helperCol env2) (.zero (ctx + 2))
    leafIdx := iteFn cond2 (.comp P.leafIdx env2) (.zero (ctx + 2))
    leafWit := iteFn cond2
      (.comp (trimDeltaFn Δ)
        (Fin.cases (.comp P.leafIdx env2)
          (Fin.cases (.comp P.leafWit env2) (fun i => .proj i.succ.succ))))
      (.zero (ctx + 2))
    step_dec := fun ρ u x hx hL => by
      have hc2 : evalPV1Pure cond2 (consEnv x (consEnv u ρ)) = evalPV1Pure cond1 (consEnv u ρ) :=
        evalPV1Pure_comp_shift1 cond1 x (consEnv u ρ)
      by_cases hc : evalPV1Pure cond1 (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnv1, hEnv2] at hx hL ⊢
        exact P.step_dec _ _ x hx hL
      · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, ite_false, evalPV1Pure_onePV1] at hL
        exact False.elim (Nat.one_ne_zero hL)
    col_mono := fun ρ u x y hx hL hC => by
      have hc2 : evalPV1Pure cond2 (consEnv x (consEnv u ρ)) = evalPV1Pure cond1 (consEnv u ρ) :=
        evalPV1Pure_comp_shift1 cond1 x (consEnv u ρ)
      have hc3 : ∀ z, evalPV1Pure cond3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure cond1 (consEnv u ρ) :=
        fun z => evalPV1Pure_comp_shift2 cond1 y z (consEnv u ρ)
      by_cases hc : evalPV1Pure cond1 (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnv1, hEnv2, hEnv3] at hx hL hC ⊢
        exact P.col_mono _ _ x y hx hL hC
      · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, ite_false, evalPV1Pure_onePV1] at hL
        exact False.elim (Nat.one_ne_zero hL)
    root_ub := fun ρ u y hy hC => by
      have hc3 : ∀ z, evalPV1Pure cond3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure cond1 (consEnv u ρ) :=
        fun z => evalPV1Pure_comp_shift2 cond1 y z (consEnv u ρ)
      by_cases hle : fstNat (fstNat u) ≤ evalTermPure ρ bTerm
      · have hc : evalPV1Pure cond1 (consEnv u ρ) = 1 := by rw [hCond1]; simp only [hle, ite_true]
        simp only [evalPV1Pure_iteFn, hc3, hc, ne_eq, Nat.one_ne_zero, not_false_eq_true,
          ite_true, evalPV1Pure_comp, hEnv1, hEnv3] at hy hC
        have hrub := P.root_ub _ _ y hy hC
        simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat,
          allΓCexBool_map_rename_succ, Bool.or_eq_true] at hrub
        rcases hrub with hbad | hφ_c | hg_c
        · exfalso
          simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at hbad
          have hle_ren : evalTermPure (consEnv (fstNat (fstNat u)) ρ) (.var 0) ≤
              evalTermPure (consEnv (fstNat (fstNat u)) ρ) bRen := by
            rw [hbRen]; exact hle
          exact hbad.2 hle_ren
        · simp only [allΓCexBool, hExCex, hle, ite_true, hφ_c, Bool.true_or]
        · simp only [allΓCexBool, hg_c, Bool.or_true]
      · have hc : evalPV1Pure cond1 (consEnv u ρ) = 0 := by rw [hCond1]; simp only [hle, ite_false]
        simp only [evalPV1Pure_iteFn, hc3, hc, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero] at hC
        have hy0 : y = 0 := by
          by_cases hz : y = 0
          · exact hz
          · simp only [hz, ite_false, not_true_eq_false] at hC
        subst hy0
        simp only [allΓCexBool, hExCex, hle, ite_false, decide_true, Bool.true_or]
    helper_ok := fun ρ u x hx hL hK => by
      have hc2 : evalPV1Pure cond2 (consEnv x (consEnv u ρ)) = evalPV1Pure cond1 (consEnv u ρ) :=
        evalPV1Pure_comp_shift1 cond1 x (consEnv u ρ)
      have hc3 : ∀ c, evalPV1Pure cond3 (consEnv c (consEnv x (consEnv u ρ))) =
          evalPV1Pure cond1 (consEnv u ρ) :=
        fun c => evalPV1Pure_comp_shift2 cond1 c x (consEnv u ρ)
      by_cases hc : evalPV1Pure cond1 (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnv1, hEnv2, hEnv3] at hx hL hK ⊢
        exact P.helper_ok _ _ x hx hL hK
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, ite_false, evalPV1Pure_zero,
          evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, ite_true]
        exact ⟨Nat.le_refl 0, Nat.one_ne_zero⟩
    delta_ok := fun ρ u x hx hL hK => by
      have hc2 : evalPV1Pure cond2 (consEnv x (consEnv u ρ)) = evalPV1Pure cond1 (consEnv u ρ) :=
        evalPV1Pure_comp_shift1 cond1 x (consEnv u ρ)
      have hc3 : ∀ y, evalPV1Pure cond3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure cond1 (consEnv u ρ) :=
        fun y => evalPV1Pure_comp_shift2 cond1 y x (consEnv u ρ)
      have hc : evalPV1Pure cond1 (consEnv u ρ) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hc2, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_zero] at hK
      simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
        evalPV1Pure_comp, hEnv1, hEnv2] at hx hL hK
      obtain ⟨hs, _, hcex⟩ := P.delta_ok _ _ x hx hL hK
      let a := fstNat (fstNat u)
      let uP := pairNat 0 (pairNat (sndNat (fstNat u)) (sndNat u))
      let idx := evalPV1Pure P.leafIdx (consEnv x (consEnv uP (consEnv a ρ)))
      let wRaw := evalPV1Pure P.leafWit (consEnv x (consEnv uP (consEnv a ρ)))
      have hs_base : idx < Δ.length := by
        simp only [List.length_map] at hs; exact hs
      have hidx_ev : evalPV1Pure (iteFn cond2 (.comp P.leafIdx env2) (.zero (ctx + 2)))
          (consEnv x (consEnv u ρ)) = idx := by
        simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnv2]; rfl
      have hwit_ev : evalPV1Pure (iteFn cond2
          (.comp (trimDeltaFn Δ)
            (Fin.cases (.comp P.leafIdx env2)
              (Fin.cases (.comp P.leafWit env2) (fun i => .proj i.succ.succ))))
          (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
          evalPV1Pure (trimDeltaFn Δ) (consEnv idx (consEnv wRaw ρ)) := by
        simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp]
        congr 1; funext i; cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalPV1Pure_comp, hEnv2]; rfl
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_comp, hEnv2]; rfl
          | succ _ => rfl
      obtain ⟨hwb_tr, hcex_tr⟩ := evalPV1Pure_trimDeltaFn Δ hΔ idx hs_base ρ wRaw
      refine ⟨by rw [hidx_ev]; exact hs_base, ?_, fun y hy => ?_⟩
      · simp only [hidx_ev, hwit_ev]; exact hwb_tr
      · simp only [hidx_ev, hwit_ev] at hy
        have hy_raw := hcex_tr y hy
        let ΔR : List (BussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
        have hy_ren : s2CexBool (consEnv a ρ) wRaw y (ΔR[idx]'hs) = true := by
          simp only [ΔR, List.getElem_map, s2CexBool_rename]; exact hy_raw
        obtain ⟨hlc, hpc⟩ := hcex y hy_ren
        simp only [evalPV1Pure_iteFn, hc3, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnv1, hEnv3]
        exact ⟨hlc, hpc⟩ }

/-- Left bounded existential rule (`exBL`). -/
def scplsExBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hΔ : AllSigmaKb 2 Δ)
    (P : SeqCPLS (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    SeqCPLS (.exB t φ :: Γ) Δ :=
  scplsExLeftBounded t (t.rename Fin.succ) (.exB t φ) φ
    (fun ρ a => evalTermPure_rename Fin.succ (consEnv a ρ) t)
    (fun _ _ _ => rfl) hΔ P

/-- Left sharply bounded existential rule (`exSharpL`). -/
def scplsExSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hΔ : AllSigmaKb 2 Δ)
    (P : SeqCPLS (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    SeqCPLS (.exSharp t φ :: Γ) Δ :=
  scplsExLeftBounded (bitLenTerm t) (bitLenTerm (t.rename Fin.succ)) (.exSharp t φ) φ
    (fun ρ a => by
      have h1 := evalTermPure_bitLenTerm (consEnv a ρ) (t.rename Fin.succ)
      have h2 := evalTermPure_rename Fin.succ (consEnv a ρ) t
      have h3 := evalTermPure_bitLenTerm ρ t
      exact h1.trans ((congrArg bitLen h2).trans h3.symm))
    (fun ρ w y => by
      have h3 : evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
        evalTermPure_bitLenTerm ρ t
      dsimp only [s2CexBool]
      change (if fstNat w ≤ bitLen (evalTermPure ρ t) then _ else _) =
        (if fstNat w ≤ evalTermPure ρ (bitLenTerm t) then _ else _)
      rw [h3])
    hΔ P

/-- Unified right existential helper (`scplsExRightBounded`): combines `P₁ : SeqCPLS Γ (.le u bTerm :: Δ)`
and `P₂ : SeqCPLS Γ (φ.subst (substOne u) :: Δ)` into `SeqCPLS Γ (exForm :: Δ)`. -/
def scplsExRightBounded {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (t u bTerm : PV1Term false ctx) (exForm : BussForm ctx) (φ : BussForm (ctx + 1))
    (hφ : IsSigma2b φ = true)
    (hbLen : ∀ ρ, evalTermPure ρ u ≤ evalTermPure ρ bTerm →
      bitLen (evalTermPure ρ u) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ))
    (hWitPoly : s2WitPoly exForm =
      pairPoly ((lenPoly t.toFunc).add (PolyBound.const 1))
        ((s2WitPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)))
    (hExCex : ∀ ρ w y, s2CexBool ρ w y exForm =
      if fstNat w ≤ evalTermPure ρ bTerm then s2CexBool (consEnv (fstNat w) ρ) (sndNat w) y φ
      else decide (y = 0))
    (P₁ : SeqCPLS Γ (.le u bTerm :: Δ))
    (P₂ : SeqCPLS Γ (φ.subst (substOne u) :: Δ)) :
    SeqCPLS Γ (exForm :: Δ) :=
  let cond0 : PV1Func false ctx := leBFn u.toFunc bTerm.toFunc
  let cond1 : PV1Func false (ctx + 1) := .comp cond0 (fun i => .proj i.succ)
  let cond2 : PV1Func false (ctx + 2) := .comp cond0 (fun i => .proj i.succ.succ)
  let cond3 : PV1Func false (ctx + 3) := .comp cond0 (fun i => .proj i.succ.succ.succ)
  let envP1 : Fin (ctx + 1) → PV1Func false (ctx + 1) :=
    Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)
  let envP2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))
  let envP3 : Fin (ctx + 3) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0)
      (Fin.cases (.proj 1) (Fin.cases (sndFn (.proj 2)) (fun i => .proj i.succ.succ.succ)))
  let uTerm2 : PV1Func false (ctx + 2) := .comp u.toFunc (fun i => .proj i.succ.succ)
  let trimPhi2 : PV1Func false (ctx + 2) :=
    .comp (trimS2Wit φ)
      (Fin.cases (.comp P₂.leafWit envP2) (Fin.cases uTerm2 (fun i => .proj i.succ.succ)))
  have hCond0 : ∀ ρ, evalPV1Pure cond0 ρ =
      if evalTermPure ρ u ≤ evalTermPure ρ bTerm then 1 else 0 := by
    intro ρ
    simp only [cond0, evalPV1Pure_leBFn, evalPV1Pure_termToFunc_loc]
  have hEnvP1 : ∀ ρ uQ, (fun i => evalPV1Pure (envP1 i) (consEnv uQ ρ)) =
      consEnv (sndNat uQ) ρ := by
    intro ρ uQ; funext i; cases i using Fin.cases with
    | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv uQ ρ)
    | succ _ => rfl
  have hEnvP2 : ∀ ρ uQ x, (fun i => evalPV1Pure (envP2 i) (consEnv x (consEnv uQ ρ))) =
      consEnv x (consEnv (sndNat uQ) ρ) := by
    intro ρ uQ x; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv x (consEnv uQ ρ))
      | succ _ => rfl
  have hEnvP3 : ∀ ρ uQ x y,
      (fun i => evalPV1Pure (envP3 i) (consEnv y (consEnv x (consEnv uQ ρ)))) =
      consEnv y (consEnv x (consEnv (sndNat uQ) ρ)) := by
    intro ρ uQ x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ r => cases r using Fin.cases with
        | zero => exact evalPV1Pure_sndFn (.proj 2) (consEnv y (consEnv x (consEnv uQ ρ)))
        | succ _ => rfl
  let Q : SeqCPLS (.le u bTerm :: Γ) (exForm :: Δ) :=
    { nodeBound := iteFn cond1 (.comp P₂.nodeBound envP1) (.zero (ctx + 1))
      colorBound := iteFn cond1 (.comp P₂.colorBound envP1) (.zero (ctx + 1))
      isLeaf := iteFn cond2 (.comp P₂.isLeaf envP2) (onePV1 (ctx + 2))
      next := iteFn cond2 (.comp P₂.next envP2) (.zero (ctx + 2))
      hasColor := iteFn cond3 (.comp P₂.hasColor envP3) (eqBFn (.proj 0) (.zero (ctx + 3)))
      leafKind := iteFn cond2 (.comp P₂.leafKind envP2) (.zero (ctx + 2))
      helperCol := iteFn cond2 (.comp P₂.helperCol envP2) (.zero (ctx + 2))
      leafIdx := iteFn cond2 (.comp P₂.leafIdx envP2) (.zero (ctx + 2))
      leafWit := iteFn cond2
        (iteFn (eqBFn (.comp P₂.leafIdx envP2) (.zero (ctx + 2)))
          (pairFn uTerm2 trimPhi2)
          (.comp P₂.leafWit envP2))
        (.zero (ctx + 2))
      step_dec := fun ρ uQ x hx hL => by
        have hc1 : evalPV1Pure cond1 (consEnv uQ ρ) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift1 cond0 uQ ρ
        have hc2 : evalPV1Pure cond2 (consEnv x (consEnv uQ ρ)) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift2 cond0 x uQ ρ
        by_cases hc : evalPV1Pure cond0 ρ ≠ 0
        · simp only [evalPV1Pure_iteFn, hc1, hc2, ne_eq, hc, not_false_eq_true, ite_true,
            evalPV1Pure_comp, hEnvP1, hEnvP2] at hx hL ⊢
          exact P₂.step_dec ρ (sndNat uQ) x hx hL
        · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, ite_false, evalPV1Pure_onePV1] at hL
          exact False.elim (Nat.one_ne_zero hL)
      col_mono := fun ρ uQ x y hx hL hC => by
        have hc1 : evalPV1Pure cond1 (consEnv uQ ρ) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift1 cond0 uQ ρ
        have hc2 : evalPV1Pure cond2 (consEnv x (consEnv uQ ρ)) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift2 cond0 x uQ ρ
        have hc3 : ∀ z, evalPV1Pure cond3 (consEnv y (consEnv z (consEnv uQ ρ))) =
            evalPV1Pure cond0 ρ :=
          fun z => evalPV1Pure_comp_shift3 cond0 y z uQ ρ
        by_cases hc : evalPV1Pure cond0 ρ ≠ 0
        · simp only [evalPV1Pure_iteFn, hc1, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true,
            evalPV1Pure_comp, hEnvP1, hEnvP2, hEnvP3] at hx hL hC ⊢
          exact P₂.col_mono ρ (sndNat uQ) x y hx hL hC
        · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, ite_false, evalPV1Pure_onePV1] at hL
          exact False.elim (Nat.one_ne_zero hL)
      root_ub := fun ρ uQ y hy hC => by
        have hc1 : evalPV1Pure cond1 (consEnv uQ ρ) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift1 cond0 uQ ρ
        have hc3 : ∀ z, evalPV1Pure cond3 (consEnv y (consEnv z (consEnv uQ ρ))) =
            evalPV1Pure cond0 ρ :=
          fun z => evalPV1Pure_comp_shift3 cond0 y z uQ ρ
        by_cases hle : evalTermPure ρ u ≤ evalTermPure ρ bTerm
        · have hc : evalPV1Pure cond0 ρ = 1 := by rw [hCond0]; simp only [hle, ite_true]
          simp only [evalPV1Pure_iteFn, hc1, hc3, hc, ne_eq, Nat.one_ne_zero, not_false_eq_true,
            ite_true, evalPV1Pure_comp, hEnvP1, hEnvP3] at hy hC
          have hrub := P₂.root_ub ρ (sndNat uQ) y hy hC
          simp only [allΓCexBool, hrub, Bool.or_true]
        · have hc : evalPV1Pure cond0 ρ = 0 := by rw [hCond0]; simp only [hle, ite_false]
          simp only [evalPV1Pure_iteFn, hc3, hc, ne_eq, not_true_eq_false, ite_false,
            evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero] at hC
          have hy0 : y = 0 := by
            by_cases hz : y = 0
            · exact hz
            · simp only [hz, ite_false, not_true_eq_false] at hC
          subst hy0
          simp only [allΓCexBool, s2CexBool, decide_true, Bool.true_and, decide_eq_true hle,
            Bool.true_or]
      helper_ok := fun ρ uQ x hx hL hK => by
        have hc1 : evalPV1Pure cond1 (consEnv uQ ρ) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift1 cond0 uQ ρ
        have hc2 : evalPV1Pure cond2 (consEnv x (consEnv uQ ρ)) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift2 cond0 x uQ ρ
        have hc3 : ∀ c, evalPV1Pure cond3 (consEnv c (consEnv x (consEnv uQ ρ))) =
            evalPV1Pure cond0 ρ :=
          fun c => evalPV1Pure_comp_shift3 cond0 c x uQ ρ
        by_cases hc : evalPV1Pure cond0 ρ ≠ 0
        · simp only [evalPV1Pure_iteFn, hc1, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true,
            evalPV1Pure_comp, hEnvP1, hEnvP2, hEnvP3] at hx hL hK ⊢
          exact P₂.helper_ok ρ (sndNat uQ) x hx hL hK
        · simp only [evalPV1Pure_iteFn, hc1, hc2, hc3, ne_eq, hc, ite_false, evalPV1Pure_zero,
            evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, ite_true]
          exact ⟨Nat.le_refl 0, Nat.one_ne_zero⟩
      delta_ok := fun ρ uQ x hx hL hK => by
        have hc1 : evalPV1Pure cond1 (consEnv uQ ρ) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift1 cond0 uQ ρ
        have hc2 : evalPV1Pure cond2 (consEnv x (consEnv uQ ρ)) = evalPV1Pure cond0 ρ :=
          evalPV1Pure_comp_shift2 cond0 x uQ ρ
        have hc3 : ∀ y, evalPV1Pure cond3 (consEnv y (consEnv x (consEnv uQ ρ))) =
            evalPV1Pure cond0 ρ :=
          fun y => evalPV1Pure_comp_shift3 cond0 y x uQ ρ
        have hc : evalPV1Pure cond0 ρ ≠ 0 := by
          intro hz
          simp only [evalPV1Pure_iteFn, hc2, hz, ne_eq, not_true_eq_false, ite_false,
            evalPV1Pure_zero] at hK
        have hle : evalTermPure ρ u ≤ evalTermPure ρ bTerm := by
          rw [hCond0] at hc
          by_cases h : evalTermPure ρ u ≤ evalTermPure ρ bTerm
          · exact h
          · simp only [h, ite_false] at hc; exact False.elim (hc rfl)
        simp only [evalPV1Pure_iteFn, hc1, hc2, ne_eq, hc, not_false_eq_true, ite_true,
          evalPV1Pure_comp, hEnvP1, hEnvP2] at hx hL hK
        obtain ⟨hs, hwb, hcex⟩ := P₂.delta_ok ρ (sndNat uQ) x hx hL hK
        let idx := evalPV1Pure P₂.leafIdx (consEnv x (consEnv (sndNat uQ) ρ))
        let wRaw := evalPV1Pure P₂.leafWit (consEnv x (consEnv (sndNat uQ) ρ))
        have hidx_ev : evalPV1Pure (iteFn cond2 (.comp P₂.leafIdx envP2) (.zero (ctx + 2)))
            (consEnv x (consEnv uQ ρ)) = idx := by
          simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
            evalPV1Pure_comp, hEnvP2]; rfl
        have hs_out : idx < (exForm :: Δ).length := hs
        by_cases hidx0 : idx = 0
        · let uVal := evalTermPure ρ u
          let wTr := evalPV1Pure (trimS2Wit φ) (consEnv wRaw (consEnv uVal ρ))
          have htr_ev : evalPV1Pure trimPhi2 (consEnv x (consEnv uQ ρ)) = wTr := by
            simp only [trimPhi2, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_comp, hEnvP2]; rfl
            | succ q => cases q using Fin.cases with
              | zero =>
                  simp only [Fin.cases_succ, Fin.cases_zero, uTerm2, evalPV1Pure_comp_shift2,
                    evalPV1Pure_termToFunc_loc]; rfl
              | succ _ => rfl
          have hwit_ev : evalPV1Pure (iteFn cond2
              (iteFn (eqBFn (.comp P₂.leafIdx envP2) (.zero (ctx + 2)))
                (pairFn uTerm2 trimPhi2)
                (.comp P₂.leafWit envP2))
              (.zero (ctx + 2))) (consEnv x (consEnv uQ ρ)) = pairNat uVal wTr := by
            have h0' : evalPV1Pure P₂.leafIdx (consEnv x (consEnv (sndNat uQ) ρ)) = 0 := hidx0
            simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
              evalPV1Pure_eqBFn, evalPV1Pure_comp, hEnvP2, h0', evalPV1Pure_zero, Nat.one_ne_zero,
              evalPV1Pure_pairFn, uTerm2, evalPV1Pure_comp_shift2, evalPV1Pure_termToFunc_loc,
              htr_ev]; rfl
          obtain ⟨hwb_tr, hcex_tr⟩ := trimS2Wit_spec φ (consEnv uVal ρ) wRaw hφ
          have hu_bl : bitLen uVal ≤
              ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
            have h1 : bitLen uVal ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := hbLen ρ hle
            have h2 := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
            rw [PolyBound.eval_const] at h2
            exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.add_le_add_right h1 2) h2)
          have hwTr_bl : bitLen wTr ≤
              ((s2WitPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) := by
            have hmb := maxBitLen_cons_le_poly_loc ρ uVal (lenPoly t.toFunc) (hbLen ρ hle)
            have h2 := PolyBound.eval_mono (s2WitPoly φ) hmb
            have h3 := PolyBound.le_eval_comp (s2WitPoly φ)
              ((lenPoly t.toFunc).max PolyBound.id) (maxBitLen ρ)
            exact Nat.le_trans (Nat.le_trans hwb_tr h2) h3
          refine ⟨by rw [hidx_ev]; exact hs_out, ?_, fun y hy => ?_⟩
          · simp only [hidx_ev, hidx0, hwit_ev, List.getElem_cons_zero, hWitPoly]
            exact bitLen_pairNat_le_pairPoly hu_bl hwTr_bl
          · have hle_u : uVal ≤ evalTermPure ρ bTerm := hle
            simp only [hidx_ev, hidx0, hwit_ev, List.getElem_cons_zero, hExCex, fstNat_pairNat,
              sndNat_pairNat, hle_u, ite_true] at hy
            have hy_raw := hcex_tr y hy
            have hy_sub : s2CexBool ρ wRaw y (φ.subst (substOne u)) = true := by
              rw [s2CexBool_subst]
              have heq : (fun i => evalTermPure ρ (substOne u i)) = consEnv uVal ρ := by
                funext i; cases i using Fin.cases <;> rfl
              rwa [heq]
            let Δ2 : List (BussForm ctx) := φ.subst (substOne u) :: Δ
            have h0' : evalPV1Pure P₂.leafIdx (consEnv x (consEnv (sndNat uQ) ρ)) = 0 := hidx0
            have hy2 : s2CexBool ρ wRaw y
                (Δ2[evalPV1Pure P₂.leafIdx (consEnv x (consEnv (sndNat uQ) ρ))]'hs) = true := by
              simp only [Δ2, h0', List.getElem_cons_zero]; exact hy_sub
            obtain ⟨hlc, hpc⟩ := hcex y hy2
            simp only [evalPV1Pure_iteFn, hc1, hc3, ne_eq, hc, not_false_eq_true, ite_true,
              evalPV1Pure_comp, hEnvP1, hEnvP3]
            exact ⟨hlc, hpc⟩
        · have hwit_ev : evalPV1Pure (iteFn cond2
              (iteFn (eqBFn (.comp P₂.leafIdx envP2) (.zero (ctx + 2)))
                (pairFn uTerm2 trimPhi2)
                (.comp P₂.leafWit envP2))
              (.zero (ctx + 2))) (consEnv x (consEnv uQ ρ)) = wRaw := by
            have hne' : evalPV1Pure P₂.leafIdx (consEnv x (consEnv (sndNat uQ) ρ)) ≠ 0 := hidx0
            simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true,
              evalPV1Pure_eqBFn, evalPV1Pure_comp, hEnvP2, evalPV1Pure_zero, hne', ite_false,
              not_true_eq_false]; rfl
          let ΔO : List (BussForm ctx) := exForm :: Δ
          let Δ2 : List (BussForm ctx) := φ.subst (substOne u) :: Δ
          have hδ_eq : ΔO[idx]'hs_out = Δ2[idx]'hs := by
            rcases Nat.exists_eq_succ_of_ne_zero hidx0 with ⟨m, hm⟩
            simp [ΔO, Δ2, hm]
          refine ⟨by rw [hidx_ev]; exact hs_out, ?_, fun y hy => ?_⟩
          · simp only [hidx_ev, hwit_ev]
            change bitLen _ ≤ (s2WitPoly (ΔO[idx]'hs_out)).eval (maxBitLen ρ)
            rw [hδ_eq]; exact hwb
          · simp only [hidx_ev, hwit_ev] at hy
            change s2CexBool ρ wRaw y (ΔO[idx]'hs_out) = true at hy
            rw [hδ_eq] at hy
            obtain ⟨hlc, hpc⟩ := hcex y hy
            simp only [evalPV1Pure_iteFn, hc1, hc3, ne_eq, hc, not_false_eq_true, ite_true,
              evalPV1Pure_comp, hEnvP1, hEnvP3]
            exact ⟨hlc, hpc⟩ }
  let R0 : SeqCPLS (.neg (.le u bTerm) :: Γ) Δ :=
    scplsRefuteLe u bTerm P₁ (.proj 0) (fun _ _ _ h => h)
  let R : SeqCPLS (.neg (.le u bTerm) :: Γ) (exForm :: Δ) :=
    scplsWeaken R0 (.proj 0) ((List.range Δ.length).map (· + 1))
      (fun _ _ _ h => h) (by simp)
      (fun s hs => ⟨by simp [hs], by simp [hs]⟩)
  scplsBranch cond1
    Q (pairFn (.zero (ctx + 1)) (.proj 0))
    (fun ρ uG y hc h => by
      have hle : evalTermPure ρ u ≤ evalTermPure ρ bTerm := by
        rw [evalPV1Pure_comp_shift1, hCond0] at hc
        by_cases hl : evalTermPure ρ u ≤ evalTermPure ρ bTerm
        · exact hl
        · simp only [hl, ite_false] at hc; exact False.elim (hc rfl)
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj,
        consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, hle, not_true_eq_false,
        decide_false, Bool.and_false, Bool.false_or] at h
      exact h)
    R (pairFn (.zero (ctx + 1)) (.proj 0))
    (fun ρ uG y hc h => by
      have hnle : ¬ (evalTermPure ρ u ≤ evalTermPure ρ bTerm) := by
        intro hl
        rw [evalPV1Pure_comp_shift1, hCond0] at hc; simp only [hl, ite_true] at hc
        exact Nat.one_ne_zero hc
      have hev0 : evalSigma0b ρ (.le u bTerm) = false := by
        simp only [evalSigma0b]
        exact decide_eq_false hnle
      have h0le : IsSigma0b (.le u bTerm) = true := rfl
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj,
        consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, h0le, ite_true, hev0,
        Bool.and_false, Bool.false_or] at h
      exact h)

/-- Right bounded existential rule (`exBR`). -/
def scplsExBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) (hφ : IsSigma2b φ = true)
    (P₁ : SeqCPLS Γ (.le u t :: Δ))
    (P₂ : SeqCPLS Γ (φ.subst (substOne u) :: Δ)) :
    SeqCPLS Γ (.exB t φ :: Δ) :=
  scplsExRightBounded t u t (.exB t φ) φ hφ
    (fun ρ hle => by
      have ht := pv1_poly_bitLen t.toFunc ρ
      rw [evalPV1Pure_termToFunc_loc] at ht
      exact Nat.le_trans (bitLen_mono hle) ht)
    rfl (fun _ _ _ => rfl) P₁ P₂

/-- Right sharply bounded existential rule (`exSharpR`). -/
def scplsExSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) (hφ : IsSigma2b φ = true)
    (P₁ : SeqCPLS Γ (.le u (bitLenTerm t) :: Δ))
    (P₂ : SeqCPLS Γ (φ.subst (substOne u) :: Δ)) :
    SeqCPLS Γ (.exSharp t φ :: Δ) :=
  scplsExRightBounded t u (bitLenTerm t) (.exSharp t φ) φ hφ
    (fun ρ hle => by
      have hbt : evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
        evalTermPure_bitLenTerm ρ t
      rw [hbt] at hle
      have ht := pv1_poly_bitLen t.toFunc ρ
      rw [evalPV1Pure_termToFunc_loc] at ht
      exact Nat.le_trans (Nat.le_trans (bitLen_le_self _) hle) ht)
    rfl
    (fun ρ w y => by
      have hbt : evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
        evalTermPure_bitLenTerm ρ t
      dsimp only [s2CexBool]
      change (if fstNat w ≤ bitLen (evalTermPure ρ t) then _ else _) =
        (if fstNat w ≤ evalTermPure ρ (bitLenTerm t) then _ else _)
      rw [hbt])
    P₁ P₂

end PNP.SeqCPLSQuantifiers
