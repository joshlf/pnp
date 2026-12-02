/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannBussLocalImprovementCore
import PNP.T22WitnessingCPLS
import PNP.KNTConservationAndVTC0Search

/-!
# Bounded-Arithmetic Provability Hierarchy for Local Improvement (`V¹`/`T¹₂`, `V²`/`T²₂`)

This module establishes the bounded-arithmetic provability theorems for Beckmann & Buss's
local-improvement principles formalized in `PNP.BeckmannBussLocalImprovementCore`
(Beckmann & Buss, *ACM Trans. Comput. Logic* 15(1):2, 2014, `doi:10.1145/2559950`;
Skelley & Thapen, *Proc. London Math. Soc.* 103(1):106–138, 2011;
Krajíček, Skelley, & Thapen, *J. Symbolic Logic* 72(2):649–672, 2007):

1. **Section 1 — First-Order `T¹₂`/`S²₂` and `T²₂`/`S³₂` Provability:**
   - Encodes `PV1LMinInstance.totalityBussForm` and `PV1LLIInstance.totalityBussForm` as `Σ₁ᵇ`
     sentences and proves `t12_proves_lmin`, `s22_proves_lmin`, `t12_proves_lli`, and
     `s22_proves_lli`.
   - Encodes `PV1LIInstance.totalityBussForm` (`Σ₁ᵇ`) and proves `t22_proves_li` (`Ti2Proof 2`,
     via linear `Σ₂ᵇ-IND` on `∃ x ≤ b, ∀ y ≤ c, board(i, x, y)`) and `s32_proves_li`
     (`Si2Proof 3`). (The arbitrary-dimension `T^k_2`/`S^{k+1}_2` generalization `tk2_proves_liK`
     and `sk12_proves_liK` lives in `PNP.BeckmannBussImprovedWitnessing`.)
2. **Section 2 — Second-Order `V¹` and `V²` Provability:**
   - Proves general `V0ExtProof` substitution–comprehension bridges
     (`v0Ext_substStr_substNum_iff`, `v0Ext_substStr_rename_gen`, `v0Ext_substNum_comp_var`).
   - Proves `v1_proves_lmin` / `vi1_proves_lmin` and `v1_proves_lli_exact` (`ViProof 1`, via
     genuine `Σ^B_1`-induction in Cook–Nguyen `V¹`).
   - Proves `v2_proves_li_exact` (`ViProof 2 [] [] [I.totalitySO]`, via genuine `Σ^B_2`-induction
     in `V²` on `∃ X (|X| = xLen), ∀ Y (|Y| = yLen), boardForm(s, X, Y)`).
3. **Section 3 — Second-Order & First-Order Local-Improvement Theory Extensions & Upward Chain:**
   - Defines Gentzen sequent calculi `V0PlusLIProof` (for `.lmin`, `.lli`, `.li`) and proves
     standard-model soundness and the upward containment chain `V⁰ + LMIN ⊆ V¹`, `V⁰ + LLI ⊆ V¹`,
     and `V⁰ + LI ⊆ V²`.
   - Defines first-order `PV1PlusLIProof` (for `.lmin`, `.lli`, `.li`) and proves
     `PV₁ + LMIN ⊆ T¹₂`, `PV₁ + LLI ⊆ T¹₂`, and `PV₁ + LI ⊆ T²₂ ⊆ S³₂`.

## References

- A. Beckmann and S. R. Buss, *Improved witnessing and local improvement principles for
  second-order bounded arithmetic*, ACM Trans. Comput. Logic 15(1), Article 2, 1–35 (2014),
  `doi:10.1145/2559950`.
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. London Math. Soc. 103(1), 106–138 (2011).
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, J. Symbolic Logic 72(2), 649–672 (2007).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace PNP.BeckmannBussLocalImprovement

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat Word
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithHierarchyCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.T22WitnessingCPLS
open PNP.GameInductionAndKTurnSearchCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.KNTSecondOrder
open PNP.SecondOrderPHHierarchy (SOFormula IsSigmaB IsPiB IsSigmaOrPiB AllSigmaOrPiB
  ViProof VFullProof satSO satSOLenCtx satSOSequent viProof_sound v1_embeds_in_v1_calc
  v0_embeds_in_vi vi_embeds_in_v_mono isSigmaB_mono isSigmaOrPiB_mono allSigmaOrPiB_mono)

/-! ## Section 1: First-Order `T¹₂`, `T²₂`/`S³₂`, and All-`k` `T^k_2`/`S^{k+1}_2` Provability -/

private theorem pv1Term_rename_zeroTerm' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (zeroTerm (b := false) (ctx := c₁)).rename r = zeroTerm := by
  simp only [zeroTerm, PV1Term.rename]; congr 1; funext j; exact Fin.elim0 j

private theorem pv1Term_subst_zeroTerm' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm (b := false) (ctx := c₁)).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst]; congr 1; funext j; exact Fin.elim0 j

private theorem pv1Term_rename_oneTerm' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (oneTerm (b := false) (ctx := c₁)).rename r = oneTerm := by
  simp only [oneTerm, PV1Term.rename]; congr 1; funext j; fin_cases j
  exact pv1Term_rename_zeroTerm' r

private theorem pv1Term_subst_oneTerm' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (oneTerm (b := false) (ctx := c₁)).subst σ = oneTerm := by
  simp only [oneTerm, PV1Term.subst]; congr 1; funext j; fin_cases j
  exact pv1Term_subst_zeroTerm' σ

private theorem pv1Term_subst_succTerm' {c₁ c₂ : Nat} (t : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (succTerm t).subst σ = succTerm (t.subst σ) := by
  simp only [succTerm, PV1Term.subst]

private theorem pv1Term_rename_succTerm' {c₁ c₂ : Nat} (t : PV1Term false c₁)
    (r : Fin c₁ → Fin c₂) :
    (succTerm t).rename r = succTerm (t.rename r) := by
  simp only [succTerm, PV1Term.rename]

private theorem pv1Term_subst_addTerm' {c₁ c₂ : Nat} (t₁ t₂ : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (addTerm t₁ t₂).subst σ = addTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [addTerm, PV1Term.subst]; congr 1; funext j; fin_cases j <;> rfl

private theorem pv1Term_rename_addTerm' {c₁ c₂ : Nat} (t₁ t₂ : PV1Term false c₁)
    (r : Fin c₁ → Fin c₂) :
    (addTerm t₁ t₂).rename r = addTerm (t₁.rename r) (t₂.rename r) := by
  simp only [addTerm, PV1Term.rename]; congr 1; funext j; fin_cases j <;> rfl

private theorem pv1Term_subst_minTerm' {c₁ c₂ : Nat} (t₁ t₂ : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (minTerm t₁ t₂).subst σ = minTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [minTerm, condTerm, PV1Term.subst]
  congr 1; funext j; fin_cases j
  · simp only [vec3, ↓reduceIte, PV1Term.subst]
    congr 1; funext k; fin_cases k <;> rfl
  · rfl
  · rfl

private theorem pv1Term_subst_lift_substOne_rename2' {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false ctx) :
    ((t.rename Fin.succ).rename Fin.succ).subst (liftSubst (substOne u)) = t.rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ)]
  rfl

private theorem pv1Term_subst_substZeroInPlace_rename_succ' {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false (ctx + 1)) :
    (t.rename Fin.succ).subst (substZeroInPlace u) = t.rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ)]; rfl

private theorem pv1Term_subst_lift_substZeroInPlace_rename2' {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false (ctx + 1)) :
    ((t.rename Fin.succ).rename Fin.succ).subst (liftSubst (substZeroInPlace u)) =
      (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
    pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ ∘ Fin.succ)]
  rfl

private theorem pv1Term_rename_liftRen_succ_rename_succ' {ctx : Nat} (t : PV1Term false ctx) :
    ((t.rename Fin.succ).rename Fin.succ).rename (liftRen Fin.succ) =
      ((t.rename Fin.succ).rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_rename_rename_pub, pv1Term_rename_rename_pub, pv1Term_rename_rename_pub,
    pv1Term_rename_rename_pub]; rfl

private theorem lkb_leTrans' {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (a b c : PV1Term false ctx)
    (h1 : LKBProof mode fLvl indLvl Γ (.le a b :: Δ))
    (h2 : LKBProof mode fLvl indLvl Γ (.le b c :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le a c :: Δ) := by
  have hImpl : LKBProof mode fLvl indLvl Γ
      (.impl (.conj (.le a b) (.le b c)) (.le a c) :: .le a c :: Δ) :=
    .basicAx (.leTrans a b c) List.mem_cons_self
  apply LKBProof.cut (.impl (.conj (.le a b) (.le b c)) (.le a c))
    (isSigmaKb_of_isSigma0b fLvl rfl) hImpl
  apply LKBProof.implL (isLowerKb_of_isSigma0b fLvl rfl)
  · apply LKBProof.conjR (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ)
    · exact .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
        (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) h1
    · exact .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
        (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) h2
  · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b fLvl rfl)

/-- Right-hand equality substitution inside an inequality `a ≤ b` in `LKBProof`. -/
theorem lkb_eqSubst_le_right {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (a b c : PV1Term false ctx)
    (heq : LKBProof mode fLvl indLvl Γ (.eq b c :: Δ))
    (hle : LKBProof mode fLvl indLvl Γ (.le a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le a c :: Δ) := by
  have h1 : LKBProof mode fLvl indLvl (.eq b c :: .le a b :: Γ) (.le a c :: Δ) := by
    let φ : BussForm (ctx + 1) := .le (a.rename Fin.succ) (.var 0)
    have hs1 : φ.subst (substOne b) = .le a b := by
      simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
    have hs2 : φ.subst (substOne c) = .le a c := by
      simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
    rw [← hs1, ← hs2]
    exact .eqSubst b c φ (isSigmaKb_of_isSigma0b fLvl rfl)
  have hΔ' : AllSigmaKb fLvl (.le a c :: Δ) := allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ
  have heq' : LKBProof mode fLvl indLvl Γ (.eq b c :: .le a c :: Δ) :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) heq
  have hle' : LKBProof mode fLvl indLvl (.eq b c :: Γ) (.le a b :: .le a c :: Δ) :=
    .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) hle
  exact .cut (.eq b c) (isSigmaKb_of_isSigma0b fLvl rfl) heq'
    (.cut (.le a b) (isSigmaKb_of_isSigma0b fLvl rfl) hle'
      (.weaken (fun γ h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
        (fun _ h => h) hΔ' h1))

private theorem lkb_eqSubst_le_left {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (a b c : PV1Term false ctx)
    (heq : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ))
    (hle : LKBProof mode fLvl indLvl Γ (.le a c :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le b c :: Δ) := by
  have h1 : LKBProof mode fLvl indLvl (.eq a b :: .le a c :: Γ) (.le b c :: Δ) := by
    let φ : BussForm (ctx + 1) := .le (.var 0) (c.rename Fin.succ)
    have hs1 : φ.subst (substOne a) = .le a c := by
      simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
    have hs2 : φ.subst (substOne b) = .le b c := by
      simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
    rw [← hs1, ← hs2]
    exact .eqSubst a b φ (isSigmaKb_of_isSigma0b fLvl rfl)
  have hΔ' : AllSigmaKb fLvl (.le b c :: Δ) := allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ
  have heq' : LKBProof mode fLvl indLvl Γ (.eq a b :: .le b c :: Δ) :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) heq
  have hle' : LKBProof mode fLvl indLvl (.eq a b :: Γ) (.le a c :: .le b c :: Δ) :=
    .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) hle
  exact .cut (.eq a b) (isSigmaKb_of_isSigma0b fLvl rfl) heq'
    (.cut (.le a c) (isSigmaKb_of_isSigma0b fLvl rfl) hle'
      (.weaken (fun γ h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
        (fun _ h => h) hΔ' h1))

private theorem lkb_addMonoLeft {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (a b c : PV1Term false ctx)
    (hle : LKBProof mode fLvl indLvl Γ (.le a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le (addTerm a c) (addTerm b c) :: Δ) := by
  have hle' : LKBProof mode fLvl indLvl Γ (.le a b :: .le (addTerm a c) (addTerm b c) :: Δ) :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) hle
  apply LKBProof.cut (.impl (.le a b) (.le (addTerm a c) (addTerm b c)))
    (isSigmaKb_of_isSigma0b fLvl rfl) (.arithAx (.addMonoLeft a b c) List.mem_cons_self)
  exact .implL (isLowerKb_of_isSigma0b fLvl rfl) hle'
    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b fLvl rfl))

-- Clean symmetric-equality and congruence helpers for `LKBProof`:
private theorem lkb_eqSym {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx)
    (heq : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq b a :: Δ) := by
  let φ : BussForm (ctx + 1) := .eq (.var 0) (a.rename Fin.succ)
  have hs1 : φ.subst (substOne a) = .eq a a := by
    simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
  have hs2 : φ.subst (substOne b) = .eq b a := by
    simp only [φ, BussForm.subst, pv1Term_substOne_rename_pub]; rfl
  have hΔ' : AllSigmaKb fLvl (.eq b a :: Δ) := allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ
  have heq' : LKBProof mode fLvl indLvl Γ (.eq a b :: .eq b a :: Δ) :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) heq
  have hSub : LKBProof mode fLvl indLvl (.eq a b :: .eq a a :: Γ) (.eq b a :: Δ) := by
    rw [← hs1, ← hs2]
    exact .eqSubst a b φ (isSigmaKb_of_isSigma0b fLvl rfl)
  apply LKBProof.cut (.eq a b) (isSigmaKb_of_isSigma0b fLvl rfl) heq'
  apply LKBProof.cut (.eq a a) (isSigmaKb_of_isSigma0b fLvl rfl) (.eqRefl a List.mem_cons_self)
  exact .weaken (fun γ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
    (fun _ h => h) hΔ' hSub

private theorem lkb_substOne_of_eq {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (a b : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigmaKb fLvl φ = true)
    (heq : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ))
    (h1 : LKBProof mode fLvl indLvl Γ (φ.subst (substOne a) :: Δ)) :
    LKBProof mode fLvl indLvl Γ (φ.subst (substOne b) :: Δ) := by
  have hφa : IsSigmaKb fLvl (φ.subst (substOne a)) = true := by rw [isSigmaKb_subst]; exact hφ
  have hφb : IsSigmaKb fLvl (φ.subst (substOne b)) = true := by rw [isSigmaKb_subst]; exact hφ
  have hΔ' : AllSigmaKb fLvl (φ.subst (substOne b) :: Δ) := allSigmaKb_cons hφb hΔ
  have heq' : LKBProof mode fLvl indLvl Γ (.eq a b :: φ.subst (substOne b) :: Δ) :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) heq
  have h1' : LKBProof mode fLvl indLvl (.eq a b :: Γ) (φ.subst (substOne a) :: φ.subst (substOne b) :: Δ) :=
    .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
      (allSigmaKb_cons hφa hΔ) h1
  have hSub : LKBProof mode fLvl indLvl (.eq a b :: φ.subst (substOne a) :: Γ)
      (φ.subst (substOne b) :: Δ) := .eqSubst a b φ hφ
  apply LKBProof.cut (.eq a b) (isSigmaKb_of_isSigma0b fLvl rfl) heq'
  apply LKBProof.cut (φ.subst (substOne a)) hφa h1'
  exact .weaken (fun γ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
    (fun _ h => h) hΔ' hSub

private theorem lkb_addSucc_le {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ)
    (v₁ v₂ i b : PV1Term false ctx)
    (hdrop : LKBProof mode fLvl indLvl Γ (.le (succTerm v₂) v₁ :: Δ))
    (hsum : LKBProof mode fLvl indLvl Γ (.le (addTerm v₁ i) b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le (addTerm v₂ (succTerm i)) b :: Δ) := by
  have h1 : LKBProof mode fLvl indLvl Γ (.le (addTerm (succTerm v₂) i) b :: Δ) :=
    lkb_leTrans' hΔ _ _ _ (lkb_addMonoLeft hΔ (succTerm v₂) v₁ i hdrop) hsum
  have h2 : LKBProof mode fLvl indLvl Γ (.le (addTerm (addTerm v₂ oneTerm) i) b :: Δ) := by
    let φ : BussForm (ctx + 1) := .le (addTerm (.var 0) (i.rename Fin.succ)) (b.rename Fin.succ)
    have ha : φ.subst (substOne (succTerm v₂)) = .le (addTerm (succTerm v₂) i) b := by
      simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
    have hb : φ.subst (substOne (addTerm v₂ oneTerm)) = .le (addTerm (addTerm v₂ oneTerm) i) b := by
      simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
    rw [← hb]
    exact lkb_substOne_of_eq hΔ (succTerm v₂) (addTerm v₂ oneTerm) φ
      (isSigmaKb_of_isSigma0b fLvl rfl)
      (lkb_eqSym hΔ _ _ (.arithAx (.addOneSucc v₂) List.mem_cons_self)) (ha ▸ h1)
  have h3 : LKBProof mode fLvl indLvl Γ (.le (addTerm v₂ (addTerm oneTerm i)) b :: Δ) :=
    lkb_eqSubst_le_left hΔ _ _ b (.arithAx (.addAssoc v₂ oneTerm i) List.mem_cons_self) h2
  have h4 : LKBProof mode fLvl indLvl Γ (.le (addTerm v₂ (addTerm i oneTerm)) b :: Δ) := by
    let φ : BussForm (ctx + 1) := .le (addTerm (v₂.rename Fin.succ) (.var 0)) (b.rename Fin.succ)
    have ha : φ.subst (substOne (addTerm oneTerm i)) = .le (addTerm v₂ (addTerm oneTerm i)) b := by
      simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
    have hb : φ.subst (substOne (addTerm i oneTerm)) = .le (addTerm v₂ (addTerm i oneTerm)) b := by
      simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
    rw [← hb]
    exact lkb_substOne_of_eq hΔ (addTerm oneTerm i) (addTerm i oneTerm) φ
      (isSigmaKb_of_isSigma0b fLvl rfl) (.arithAx (.addComm oneTerm i) List.mem_cons_self) (ha ▸ h3)
  let φ : BussForm (ctx + 1) := .le (addTerm (v₂.rename Fin.succ) (.var 0)) (b.rename Fin.succ)
  have ha : φ.subst (substOne (addTerm i oneTerm)) = .le (addTerm v₂ (addTerm i oneTerm)) b := by
    simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
  have hb : φ.subst (substOne (succTerm i)) = .le (addTerm v₂ (succTerm i)) b := by
    simp only [φ, BussForm.subst, pv1Term_subst_addTerm', pv1Term_substOne_rename_pub]; rfl
  rw [← hb]
  exact lkb_substOne_of_eq hΔ (addTerm i oneTerm) (succTerm i) φ
    (isSigmaKb_of_isSigma0b fLvl rfl) (.arithAx (.addOneSucc i) List.mem_cons_self) (ha ▸ h4)

/-! ### `T¹₂` / `S²₂` Provability of `LMIN` and `LLI` -/

/-- `Σ₁ᵇ` totality sentence of `PV1LMinInstance ctx`:
`∃ x ≤ a, val(x) ≤ val(step(x))`. -/
def PV1LMinInstance.totalityBussForm {ctx : Nat} (I : PV1LMinInstance ctx) : BussForm ctx :=
  .exB I.aBound (.le I.val (I.val.subst (substZeroInPlace I.step)))

/-- `PV1LMinInstance.totalityBussForm` is syntactically `Σ₁ᵇ`. -/
theorem PV1LMinInstance.isSigma1b_totalityBussForm {ctx : Nat} (I : PV1LMinInstance ctx) :
    IsSigma1b I.totalityBussForm = true := rfl

/-- **First-Order `T¹₂` Provability of `LMIN` (`t12_proves_lmin`):**
Every `PV1LMinInstance` is provably total in `T¹₂` (`Ti2Proof 1 [] [I.totalityBussForm]`) via
linear `Σ₁ᵇ-IND` on `Φ(k) := ∃ x ≤ a, val(x) + k ≤ b`. -/
theorem t12_proves_lmin {ctx : Nat} (I : PV1LMinInstance ctx) :
    Ti2Proof 1 [] [I.totalityBussForm] := by
  let Δ : List (BussForm ctx) := [I.totalityBussForm]
  have hΔ : AllSigmaKb 1 Δ := allSigmaKb_cons (by rw [isSigmaKb_one]; rfl) (allSigmaKb_nil 1 ctx)
  -- Invariant `Φ(k)` (`var 0 = k`, `var 0` under `exB` = `x`, `var 1` under `exB` = `k`):
  let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
  let a1 : PV1Term false (ctx + 1) := I.aBound.rename Fin.succ
  let b2 : PV1Term false (ctx + 2) := (I.bBound.rename Fin.succ).rename Fin.succ
  let valAt2 : PV1Term false (ctx + 2) := I.val.subst (Fin.cases (.var 0) p2)
  let Φ : BussForm (ctx + 1) := .exB a1 (.le (addTerm valAt2 (.var 1)) b2)
  have hΦ : IsSigmaKb 1 Φ = true := by rw [isSigmaKb_one]; rfl
  -- Induct up to `succTerm I.bBound`!
  have hInd : Ti2Proof 1 [] (Φ.subst (substOne (succTerm I.bBound)) :: Δ) := by
    apply LKBProof.ind Φ (succTerm I.bBound) rfl hΦ hΔ
    · -- Base `k = 0`: witness `x = I.init`!
      have hsub0 : Φ.subst (substOne zeroTerm) =
          .exB I.aBound (.le (addTerm I.val zeroTerm) (I.bBound.rename Fin.succ)) := by
        simp only [Φ, a1, b2, valAt2, BussForm.subst, pv1Term_subst_addTerm',
          pv1Term_substOne_rename_pub, pv1Term_subst_lift_substOne_rename2',
          pv1Term_subst_subst_pub]
        congr 1; congr 1; congr 1
        · have hid : (fun j : Fin (ctx + 1) =>
              (Fin.cases (motive := fun _ => PV1Term false (ctx + 2)) (.var 0) p2 j).subst
                (liftSubst (substOne zeroTerm))) = (fun i => PV1Term.var (id i)) := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hid, pv1Term_subst_var_pub (r := id)]
          exact pv1Term_rename_id_pub I.val
        · exact pv1Term_rename_zeroTerm' Fin.succ
      rw [hsub0]
      apply LKBProof.exBR I.init (by omega) hΔ
      · exact lkb_minLeRight hΔ I.initRaw I.aBound
      · have hsubI : (BussForm.le (addTerm I.val zeroTerm) (I.bBound.rename Fin.succ)).subst
            (substOne I.init) = .le (addTerm (I.val.subst (substOne I.init)) zeroTerm) I.bBound := by
          simp only [BussForm.subst, pv1Term_subst_addTerm', pv1Term_subst_zeroTerm',
            pv1Term_substOne_rename_pub]
        rw [hsubI]
        have hvalLe : Ti2Proof 1 [] (.le (I.val.subst (substOne I.init)) I.bBound :: Δ) := by
          have hveq : I.val.subst (substOne I.init) =
              minTerm (I.valRaw.subst (substOne I.init)) I.bBound := by
            simp only [PV1LMinInstance.val, pv1Term_subst_minTerm', pv1Term_substOne_rename_pub]
          rw [hveq]; exact lkb_minLeRight hΔ _ I.bBound
        exact lkb_eqSubst_le_left hΔ _ _ I.bBound
          (lkb_eqSym hΔ _ _ (.arithAx (.addZeroRight _) List.mem_cons_self)) hvalLe
    · -- Step `Φ(k), k + 1 ≤ b + 1 ⊢ Φ(k + 1) :: Δ↑`:
      let Δ1 := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      apply LKBProof.exBL (by omega)
      -- Context `ctx + 2`: `var 0 = x`, `var 1 = k`, tail `= ρ`.
      let Δ2 := Δ1.map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb 1 Δ2 := allSigmaKb_map_rename Fin.succ hΔ1
      let a2 : PV1Term false (ctx + 2) := a1.rename Fin.succ
      let xStep : PV1Term false (ctx + 2) := I.step.subst (Fin.cases (.var 0) p2)
      let vCur : PV1Term false (ctx + 2) := valAt2
      let vNext : PV1Term false (ctx + 2) := I.val.subst (Fin.cases xStep p2)
      -- Case split on `vCur ≤ vNext ∨ succTerm vNext ≤ vCur`:
      apply LKBProof.cut (.disj (.le vCur vNext) (.le (succTerm vNext) vCur))
        (isSigmaKb_of_isSigma0b 1 rfl) (.arithAx (.ltSucc vCur vNext) List.mem_cons_self)
      apply LKBProof.disjL (isSigmaKb_of_isSigma0b 1 rfl) (isSigmaKb_of_isSigma0b 1 rfl)
      · -- Case 1: `vCur ≤ vNext` → witness `I.totalityBussForm` in `Δ2` with `x = .var 0`!
        have hT_mem : (I.totalityBussForm.rename Fin.succ).rename Fin.succ ∈ Δ2 :=
          List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
        have hT_ok : IsSigmaKb 1 ((I.totalityBussForm.rename Fin.succ).rename Fin.succ) = true := by
          simp only [isSigmaKb_rename]; exact hΔ _ List.mem_cons_self
        have hΦ2 : IsSigmaKb 1 ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ) = true := by
          rw [isSigmaKb_rename, isSigmaKb_subst]; exact hΦ
        change Ti2Proof 1 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
        refine .weaken (fun _ h => h) (fun δ hδ => ?_)
          (allSigmaKb_cons hT_ok (allSigmaKb_cons hΦ2 hΔ2)) ?_
        · rcases List.mem_cons.mp hδ with rfl | h'
          · exact List.mem_cons_of_mem _ hT_mem
          · exact h'
        · have hTren : (I.totalityBussForm.rename Fin.succ).rename Fin.succ =
              .exB a2 (.le (I.val.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))
                ((I.val.subst (substZeroInPlace I.step)).subst
                  (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))) := by
            simp only [PV1LMinInstance.totalityBussForm, BussForm.rename, a2, a1]
            congr 1; congr 1
            · rw [pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := liftRen Fin.succ ∘ liftRen Fin.succ)]
              congr 1; funext j; cases j using Fin.cases <;> rfl
            · rw [pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := liftRen Fin.succ ∘ liftRen Fin.succ)]
              congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [hTren]
          apply LKBProof.exBR (.var 0) (by omega) (allSigmaKb_cons hΦ2 hΔ2)
          · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_of_isSigma0b 1 rfl)
          · have hsub0 : (BussForm.le (I.val.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))
                ((I.val.subst (substZeroInPlace I.step)).subst
                  (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))).subst (substOne (.var 0)) =
                .le vCur vNext := by
              simp only [BussForm.subst, vCur, vNext, valAt2, xStep, pv1Term_subst_subst_pub]
              congr 1
              · congr 1; funext j; cases j using Fin.cases <;> rfl
              · congr 1; funext j; cases j using Fin.cases with
                | zero =>
                    simp only [substZeroInPlace, Fin.cases_zero, pv1Term_subst_subst_pub]
                    congr 1; funext q; cases q using Fin.cases <;> rfl
                | succ j1 => rfl
            rw [hsub0]
            exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
      · -- Case 2: `succTerm vNext ≤ vCur` → witness `Φ(k + 1)` with `x' = xStep`!
        have hGoal : (Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
            .exB a2 (.le (addTerm (I.val.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))
              (succTerm (.var 2))) (b2.rename Fin.succ)) := by
          simp only [Φ, a1, a2, b2, valAt2, BussForm.subst, BussForm.rename,
            pv1Term_subst_addTerm', pv1Term_rename_addTerm',
            pv1Term_subst_substZeroInPlace_rename_succ',
            pv1Term_subst_lift_substZeroInPlace_rename2',
            pv1Term_rename_liftRen_succ_rename_succ', pv1Term_subst_subst_pub]
          congr 1; congr 1; congr 1
          rw [← pv1Term_subst_var_pub (r := liftRen Fin.succ), pv1Term_subst_subst_pub]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        change Ti2Proof 1 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
        rw [hGoal]
        apply LKBProof.exBR xStep (by omega) hΔ2
        · have hxEq : xStep = minTerm (I.stepRaw.subst (Fin.cases (.var 0) p2)) a2 := by
            simp only [xStep, PV1LMinInstance.step, pv1Term_subst_minTerm', a2, a1]
            congr 1; rw [pv1Term_subst_rename_pub, pv1Term_rename_rename_pub,
              ← pv1Term_subst_var_pub (r := Fin.succ ∘ Fin.succ)]; rfl
          rw [hxEq]; exact lkb_minLeRight hΔ2 _ a2
        · have hsubS : (BussForm.le (addTerm (I.val.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ)))
              (succTerm (.var 2))) (b2.rename Fin.succ)).subst (substOne xStep) =
              .le (addTerm vNext (succTerm (.var 1))) b2 := by
            simp only [BussForm.subst, pv1Term_subst_addTerm', pv1Term_subst_succTerm',
              pv1Term_substOne_rename_pub, pv1Term_subst_subst_pub, vNext]
            congr 1; congr 1; congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [hsubS]
          exact lkb_addSucc_le hΔ2 vCur vNext (.var 1) b2
            (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl))
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl))
  -- At `k = b + 1`: `val(x) + (b + 1) ≤ b` is impossible (`b + 1 ≤ val(x) + (b + 1) ≤ b`)!
  apply LKBProof.cut (Φ.subst (substOne (succTerm I.bBound)))
    (by rw [isSigmaKb_subst]; exact hΦ) hInd
  have hsubEnd : Φ.subst (substOne (succTerm I.bBound)) =
      .exB I.aBound (.le (addTerm I.val (succTerm (I.bBound.rename Fin.succ)))
        (I.bBound.rename Fin.succ)) := by
    simp only [Φ, a1, b2, valAt2, BussForm.subst, pv1Term_subst_addTerm',
      pv1Term_substOne_rename_pub, pv1Term_subst_lift_substOne_rename2',
      pv1Term_subst_subst_pub, liftSubst, substOne, Fin.cases_succ, Fin.cases_zero,
      pv1Term_rename_succTerm']
    congr 1; congr 1; congr 1
    have hid : (fun j : Fin (ctx + 1) =>
        (Fin.cases (motive := fun _ => PV1Term false (ctx + 2)) (.var 0) p2 j).subst
          (liftSubst (substOne (succTerm I.bBound)))) = (fun i => PV1Term.var (id i)) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hid, pv1Term_subst_var_pub (r := id)]
    exact pv1Term_rename_id_pub I.val
  rw [hsubEnd]
  apply LKBProof.exBL (by omega)
  let Δ1 := Δ.map (·.rename Fin.succ)
  have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
  let b1 := I.bBound.rename Fin.succ
  have hle1 : Ti2Proof 1
      [.le (.var 0) (I.aBound.rename Fin.succ), .le (addTerm I.val (succTerm b1)) b1]
      (.le (succTerm b1) (addTerm I.val (succTerm b1)) :: Δ1) :=
    lkb_eqSubst_le_right hΔ1 (succTerm b1) (addTerm (succTerm b1) I.val)
      (addTerm I.val (succTerm b1)) (.arithAx (.addComm (succTerm b1) I.val) List.mem_cons_self)
      (.arithAx (.addLeLeft (succTerm b1) I.val) List.mem_cons_self)
  have hcontr : Ti2Proof 1
      [.le (.var 0) (I.aBound.rename Fin.succ), .le (addTerm I.val (succTerm b1)) b1]
      (.le (succTerm b1) b1 :: Δ1) :=
    lkb_leTrans' hΔ1 (succTerm b1) (addTerm I.val (succTerm b1)) b1 hle1
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (isSigmaKb_of_isSigma0b 1 rfl))
  apply LKBProof.cut (.neg (.le (succTerm b1) b1)) (isSigmaKb_of_isSigma0b 1 rfl)
    (.arithAx (.succGtSelf b1) List.mem_cons_self)
  exact .negL (isLowerKb_of_isSigma0b 1 rfl)
    (.weaken (fun _ h => h) (fun _ h => h)
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b 1 rfl) hΔ1) hcontr)

/-- **First-Order `S²₂` Provability of `LMIN` (`s22_proves_lmin`):**
Every `PV1LMinInstance` is provably total in `S²₂` (`Si2Proof 2`) via `T¹₂ ⊆ S²₂`. -/
theorem s22_proves_lmin {ctx : Nat} (I : PV1LMinInstance ctx) :
    Si2Proof 2 [] [I.totalityBussForm] :=
  ti2_to_si2_succ (t12_proves_lmin I)

/-- Helper `Σ₀ᵇ` formula `goodBuss pMap i x` asserting `goodPred(x, i, pMap) = 1`. -/
def PV1LLIInstance.goodBuss {ctx ctx' : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (i x : PV1Term false ctx') : BussForm ctx' :=
  .eq (I.goodPred.subst (Fin.cases x (Fin.cases i pMap))) oneTerm

/-- Helper step term `stepAt pMap i x`. -/
def PV1LLIInstance.stepAt {ctx ctx' : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (i x : PV1Term false ctx') : PV1Term false ctx' :=
  I.step.subst (Fin.cases x (Fin.cases i pMap))

/-- Type-1 `LLI` violation formula `¬ good(0, init)`. -/
def PV1LLIInstance.type1Buss {ctx : Nat} (I : PV1LLIInstance ctx) : BussForm ctx :=
  .neg (I.goodBuss PV1Term.var zeroTerm I.init)

/-- Type-2 `LLI` violation formula `∃ i ≤ a, ∃ x ≤ b, i+1 ≤ a ∧ good(i, x) ∧ ¬ good(i+1, step(i, x))`. -/
def PV1LLIInstance.type2Buss {ctx : Nat} (I : PV1LLIInstance ctx) : BussForm ctx :=
  let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
  .exB I.aBound (.exB (I.bBound.rename Fin.succ)
    (.conj (.le (succTerm (.var 1)) ((I.aBound.rename Fin.succ).rename Fin.succ))
      (.conj (I.goodBuss p2 (.var 1) (.var 0))
        (.neg (I.goodBuss p2 (succTerm (.var 1)) (I.stepAt p2 (.var 1) (.var 0)))))))

/-- Type-3 `LLI` violation formula `∃ x ≤ b, good(a, x)`. -/
def PV1LLIInstance.type3Buss {ctx : Nat} (I : PV1LLIInstance ctx) : BussForm ctx :=
  .exB I.bBound (I.goodBuss (fun j => .var j.succ) (I.aBound.rename Fin.succ) (.var 0))

/-- Full `Σ₁ᵇ` totality sentence of `PV1LLIInstance ctx`. -/
def PV1LLIInstance.totalityBussForm {ctx : Nat} (I : PV1LLIInstance ctx) : BussForm ctx :=
  .disj I.type1Buss (.disj I.type2Buss I.type3Buss)

/-- `PV1LLIInstance.totalityBussForm` is syntactically `Σ₁ᵇ`. -/
theorem PV1LLIInstance.isSigma1b_totalityBussForm {ctx : Nat} (I : PV1LLIInstance ctx) :
    IsSigma1b I.totalityBussForm = true := rfl

private theorem lli_goodBuss_subst {ctx c₁ c₂ : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.goodBuss pMap i x).subst σ =
      I.goodBuss (fun j => (pMap j).subst σ) (i.subst σ) (x.subst σ) := by
  simp only [PV1LLIInstance.goodBuss, BussForm.subst, pv1Term_subst_oneTerm',
    pv1Term_subst_subst_pub]
  congr 1; congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem lli_goodBuss_rename {ctx c₁ c₂ : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.goodBuss pMap i x).rename r =
      I.goodBuss (fun j => (pMap j).rename r) (i.rename r) (x.rename r) := by
  simp only [PV1LLIInstance.goodBuss, BussForm.rename, pv1Term_rename_oneTerm']
  congr 1
  rw [← pv1Term_subst_var_pub (r := r), pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => exact pv1Term_subst_var_pub r _
  | succ j1 => cases j1 using Fin.cases <;> exact pv1Term_subst_var_pub r _

private theorem lli_stepAt_subst {ctx c₁ c₂ : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepAt pMap i x).subst σ =
      I.stepAt (fun j => (pMap j).subst σ) (i.subst σ) (x.subst σ) := by
  simp only [PV1LLIInstance.stepAt, pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem lli_stepAt_rename {ctx c₁ c₂ : Nat} (I : PV1LLIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.stepAt pMap i x).rename r =
      I.stepAt (fun j => (pMap j).rename r) (i.rename r) (x.rename r) := by
  rw [← pv1Term_subst_var_pub (r := r)]
  simpa only [pv1Term_subst_var_pub] using
    lli_stepAt_subst I pMap i x (fun q => .var (r q))

/-- **First-Order `T¹₂` Provability of `LLI` (`t12_proves_lli`):**
Every `PV1LLIInstance` is provably total in `T¹₂` (`Ti2Proof 1 [] [I.totalityBussForm]`) via
linear `Σ₁ᵇ-IND` on `Φ(i) := ∃ x ≤ b, good(i, x)`. -/
theorem t12_proves_lli {ctx : Nat} (I : PV1LLIInstance ctx) :
    Ti2Proof 1 [] [I.totalityBussForm] := by
  let Δ : List (BussForm ctx) := [I.type1Buss, I.type2Buss, I.type3Buss]
  have hΔ : AllSigmaKb 1 Δ := fun φ hφ => by
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> (rw [isSigmaKb_one]; rfl)
  let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
  let Φ : BussForm (ctx + 1) := .exB (I.bBound.rename Fin.succ) (I.goodBuss p2 (.var 1) (.var 0))
  have hΦ : IsSigmaKb 1 Φ = true := by rw [isSigmaKb_one]; rfl
  have hInd : Ti2Proof 1 [] (Φ.subst (substOne I.aBound) :: Δ) := by
    apply LKBProof.ind Φ I.aBound rfl hΦ hΔ
    · -- Base `i = 0`: witness `x = I.init`, case split on `good(0, init)`.
      have hsub0 : Φ.subst (substOne zeroTerm) =
          .exB I.bBound (I.goodBuss (fun j => .var j.succ) zeroTerm (.var 0)) := by
        simp only [Φ, BussForm.subst, lli_goodBuss_subst, pv1Term_substOne_rename_pub]
        congr 1; congr 1
        exact pv1Term_rename_zeroTerm' Fin.succ
      rw [hsub0]
      apply LKBProof.exBR I.init (by omega) hΔ
      · exact lkb_minLeRight hΔ I.initRaw I.bBound
      · have hsubI : (I.goodBuss (fun j => .var j.succ) zeroTerm (.var 0)).subst
            (substOne I.init) = I.goodBuss PV1Term.var zeroTerm I.init := by
          simp only [lli_goodBuss_subst, pv1Term_subst_zeroTerm']; rfl
        rw [hsubI]
        have hNeg : Ti2Proof 1 []
            (.neg (I.goodBuss PV1Term.var zeroTerm I.init) ::
              I.goodBuss PV1Term.var zeroTerm I.init :: Δ) :=
          .negR (isLowerKb_of_isSigma0b 1 rfl)
            (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl))
        exact .weaken (fun _ h => h) (fun δ hδ => by
            rcases List.mem_cons.mp hδ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ h'')
          (allSigmaKb_cons (isSigmaKb_of_isSigma0b 1 rfl)
            (allSigmaKb_cons (isSigmaKb_of_isSigma0b 1 rfl) hΔ)) hNeg
    · -- Inductive step `Φ(i), i + 1 ≤ a ⊢ Φ(i + 1) :: Δ↑`:
      let Δ1 := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      apply LKBProof.exBL (by omega)
      let Δ2 := Δ1.map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb 1 Δ2 := allSigmaKb_map_rename Fin.succ hΔ1
      let a2 := (I.aBound.rename Fin.succ).rename Fin.succ
      let b2 := (I.bBound.rename Fin.succ).rename Fin.succ
      let xNext := I.stepAt p2 (.var 1) (.var 0)
      have hGoal : (Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
          .exB b2 (I.goodBuss (fun j => .var j.succ.succ.succ) (succTerm (.var 2)) (.var 0)) := by
        simp only [Φ, BussForm.subst, BussForm.rename, lli_goodBuss_subst, lli_goodBuss_rename,
          pv1Term_subst_substZeroInPlace_rename_succ', pv1Term_rename_succTerm']
        rfl
      change Ti2Proof 1 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
      rw [hGoal]
      apply LKBProof.exBR xNext (by omega) hΔ2
      · have hxEq : xNext = minTerm (I.stepRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) p2))) b2 := by
          simp only [xNext, PV1LLIInstance.stepAt, PV1LLIInstance.step, pv1Term_subst_minTerm', b2]
          congr 1; rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
            pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ ∘ Fin.succ)]; rfl
        rw [hxEq]; exact lkb_minLeRight hΔ2 _ b2
      · have hsubN : (I.goodBuss (fun j => .var j.succ.succ.succ) (succTerm (.var 2)) (.var 0)).subst
            (substOne xNext) = I.goodBuss p2 (succTerm (.var 1)) xNext := by
          simp only [lli_goodBuss_subst, pv1Term_subst_succTerm']; rfl
        rw [hsubN]
        -- Case split on `good(i+1, xNext)`: if false, witness `type2Buss` in `Δ2` with `(i, x)`!
        have hT2_mem : (I.type2Buss.rename Fin.succ).rename Fin.succ ∈ Δ2 :=
          List.mem_map_of_mem (List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        have hT2_ok : IsSigmaKb 1 ((I.type2Buss.rename Fin.succ).rename Fin.succ) = true := by
          simp only [isSigmaKb_rename]; exact hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        apply LKBProof.cut (.neg (I.goodBuss p2 (succTerm (.var 1)) xNext))
          (isSigmaKb_of_isSigma0b 1 rfl)
        · exact .negR (isLowerKb_of_isSigma0b 1 rfl)
            (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl))
        · have hΔ2' : AllSigmaKb 1 (I.goodBuss p2 (succTerm (.var 1)) xNext :: Δ2) :=
            allSigmaKb_cons (isSigmaKb_of_isSigma0b 1 rfl) hΔ2
          refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT2_ok hΔ2') ?_
          · rcases List.mem_cons.mp hδ with rfl | h'
            · exact List.mem_cons_of_mem _ hT2_mem
            · exact h'
          · have hT2_ren : (I.type2Buss.rename Fin.succ).rename Fin.succ =
                .exB a2 (.exB (b2.rename Fin.succ)
                  (.conj (.le (succTerm (.var 1)) ((a2.rename Fin.succ).rename Fin.succ))
                    (.conj (I.goodBuss (fun j => .var j.succ.succ.succ.succ) (.var 1) (.var 0))
                      (.neg (I.goodBuss (fun j => .var j.succ.succ.succ.succ)
                        (succTerm (.var 1)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                          (.var 1) (.var 0))))))) := by
              simp only [PV1LLIInstance.type2Buss, BussForm.rename, lli_goodBuss_rename,
                lli_stepAt_rename, pv1Term_rename_succTerm', a2, b2, pv1Term_rename_rename_pub]
              rfl
            rw [hT2_ren]
            let Δ2' := I.goodBuss p2 (succTerm (.var 1)) xNext :: Δ2
            have hi_le_a2 : Ti2Proof 1
                (.neg (I.goodBuss p2 (succTerm (.var 1)) xNext) ::
                  .le (.var 0) b2 :: I.goodBuss p2 (.var 1) (.var 0) ::
                  ([.le (succTerm (.var 0)) (I.aBound.rename Fin.succ)] : List (BussForm (ctx + 1))).map
                    (BussForm.rename Fin.succ))
                (.le (.var 1) a2 :: Δ2') := by
              apply lkb_leTrans' hΔ2' (.var 1) (succTerm (.var 1)) a2
              · exact .arithAx (.succLe (.var 1)) List.mem_cons_self
              · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (by simp only [List.map_cons, BussForm.rename, pv1Term_rename_succTerm', a2]
                      exact List.mem_cons_self))))
                  List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
            apply LKBProof.exBR (.var 1) (by omega) hΔ2' hi_le_a2
            have hsub1 : (BussForm.exB (b2.rename Fin.succ)
                (.conj (.le (succTerm (.var 1)) ((a2.rename Fin.succ).rename Fin.succ))
                  (.conj (I.goodBuss (fun j => .var j.succ.succ.succ.succ) (.var 1) (.var 0))
                    (.neg (I.goodBuss (fun j => .var j.succ.succ.succ.succ)
                      (succTerm (.var 1)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                        (.var 1) (.var 0))))))).subst (substOne (.var 1)) =
                .exB b2 (.conj (.le (succTerm (.var 2)) (a2.rename Fin.succ))
                  (.conj (I.goodBuss (fun j => .var j.succ.succ.succ) (.var 2) (.var 0))
                    (.neg (I.goodBuss (fun j => .var j.succ.succ.succ)
                      (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ)
                        (.var 2) (.var 0)))))) := by
              simp only [BussForm.subst, lli_goodBuss_subst, lli_stepAt_subst,
                pv1Term_subst_succTerm', pv1Term_substOne_rename_pub,
                pv1Term_subst_lift_substOne_rename2']; rfl
            rw [hsub1]
            apply LKBProof.exBR (.var 0) (by omega) hΔ2'
            · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                (isSigmaKb_of_isSigma0b 1 rfl)
            · have hsub2 : (BussForm.conj (.le (succTerm (.var 2)) (a2.rename Fin.succ))
                  (.conj (I.goodBuss (fun j => .var j.succ.succ.succ) (.var 2) (.var 0))
                    (.neg (I.goodBuss (fun j => .var j.succ.succ.succ)
                      (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ)
                        (.var 2) (.var 0)))))).subst (substOne (.var 0)) =
                  .conj (.le (succTerm (.var 1)) a2)
                    (.conj (I.goodBuss p2 (.var 1) (.var 0))
                      (.neg (I.goodBuss p2 (succTerm (.var 1)) xNext))) := by
                simp only [BussForm.subst, lli_goodBuss_subst, lli_stepAt_subst,
                  pv1Term_subst_succTerm', pv1Term_substOne_rename_pub, xNext]; rfl
              rw [hsub2]
              refine .conjR hΔ2' ?_ (.conjR hΔ2' ?_ ?_)
              · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (by simp only [List.map_cons, BussForm.rename, pv1Term_rename_succTerm', a2]
                      exact List.mem_cons_self))))
                  List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
              · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
              · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
  -- At `i = a`: `Φ(a)` IS literally `type3Buss ∈ Δ`!
  have hsubA : Φ.subst (substOne I.aBound) = I.type3Buss := by
    simp only [Φ, PV1LLIInstance.type3Buss, BussForm.subst, lli_goodBuss_subst,
      pv1Term_substOne_rename_pub]; rfl
  rw [hsubA] at hInd
  have hClean : Ti2Proof 1 [] Δ :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact h') (allSigmaKb_cons (hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))) hΔ) hInd
  have hStep1 : Ti2Proof 1 [] [I.type2Buss, I.type3Buss, I.type1Buss] :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h'' with rfl | h'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases h''') hΔ hClean
  have hStep2 : Ti2Proof 1 [] [.disj I.type2Buss I.type3Buss, I.type1Buss] := .disjR hStep1
  have hStep3 : Ti2Proof 1 [] [I.type1Buss, .disj I.type2Buss I.type3Buss] :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact List.mem_cons_self
          · cases h'')
      (allSigmaKb_cons (by rw [isSigmaKb_one]; rfl) (allSigmaKb_cons (by rw [isSigmaKb_one]; rfl)
        (allSigmaKb_nil 1 ctx))) hStep2
  exact .disjR hStep3

/-- **First-Order `S²₂` Provability of `LLI` (`s22_proves_lli`):**
Every `PV1LLIInstance` is provably total in `S²₂` (`Si2Proof 2`) via `T¹₂ ⊆ S²₂`. -/
theorem s22_proves_lli {ctx : Nat} (I : PV1LLIInstance ctx) :
    Si2Proof 2 [] [I.totalityBussForm] :=
  ti2_to_si2_succ (t12_proves_lli I)

/-! ### `T²₂` / `S³₂` Provability of 2D `LI` & Converse Reduction `LI ≤_m CPLS` -/

/-- Helper `Σ₀ᵇ` formula `boardBuss pMap i x y` asserting `boardPred(y, x, i, pMap) = 1`. -/
def PV1LIInstance.boardBuss {ctx ctx' : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (i x y : PV1Term false ctx') : BussForm ctx' :=
  .eq (I.boardPred.subst (Fin.cases y (Fin.cases x (Fin.cases i pMap)))) oneTerm

/-- Helper forward move term `stepXAt pMap i x`. -/
def PV1LIInstance.stepXAt {ctx ctx' : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (i x : PV1Term false ctx') : PV1Term false ctx' :=
  I.stepX.subst (Fin.cases x (Fin.cases i pMap))

/-- Helper backward counter-move term `stepYAt pMap i x y`. -/
def PV1LIInstance.stepYAt {ctx ctx' : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (i x y : PV1Term false ctx') : PV1Term false ctx' :=
  I.stepY.subst (Fin.cases y (Fin.cases x (Fin.cases i pMap)))

/-- Helper terminal counter-move term `termYAt pMap x`. -/
def PV1LIInstance.termYAt {ctx ctx' : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (x : PV1Term false ctx') : PV1Term false ctx' :=
  I.termY.subst (Fin.cases x pMap)

/-- Type-1 `LI` violation formula `∃ y ≤ c, ¬ board(0, initX, y)`. -/
def PV1LIInstance.type1Buss {ctx : Nat} (I : PV1LIInstance ctx) : BussForm ctx :=
  .exB I.cBound (.neg (I.boardBuss (fun j => .var j.succ) zeroTerm (I.initX.rename Fin.succ) (.var 0)))

/-- Type-2 `LI` violation formula
`∃ i ≤ a, ∃ x ≤ b, ∃ y ≤ c, i+1 ≤ a ∧ board(i, x, stepY(i, x, y)) ∧ ¬ board(i+1, stepX(i, x), y)`. -/
def PV1LIInstance.type2Buss {ctx : Nat} (I : PV1LIInstance ctx) : BussForm ctx :=
  let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
  .exB I.aBound (.exB (I.bBound.rename Fin.succ) (.exB ((I.cBound.rename Fin.succ).rename Fin.succ)
    (.conj (.le (succTerm (.var 2)) (((I.aBound.rename Fin.succ).rename Fin.succ).rename Fin.succ))
      (.conj (I.boardBuss p3 (.var 2) (.var 1) (I.stepYAt p3 (.var 2) (.var 1) (.var 0)))
        (.neg (I.boardBuss p3 (succTerm (.var 2)) (I.stepXAt p3 (.var 2) (.var 1)) (.var 0)))))))

/-- Type-3 `LI` violation formula `∃ x ≤ b, board(a, x, termY(x))`. -/
def PV1LIInstance.type3Buss {ctx : Nat} (I : PV1LIInstance ctx) : BussForm ctx :=
  let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  .exB I.bBound (I.boardBuss p1 (I.aBound.rename Fin.succ) (.var 0) (I.termYAt p1 (.var 0)))

/-- Full `Σ₁ᵇ` totality sentence of 2-dimensional `PV1LIInstance ctx`. -/
def PV1LIInstance.totalityBussForm {ctx : Nat} (I : PV1LIInstance ctx) : BussForm ctx :=
  .disj I.type1Buss (.disj I.type2Buss I.type3Buss)

/-- `PV1LIInstance.totalityBussForm` is syntactically `Σ₁ᵇ`. -/
theorem PV1LIInstance.isSigma1b_totalityBussForm {ctx : Nat} (I : PV1LIInstance ctx) :
    IsSigma1b I.totalityBussForm = true := rfl

private theorem li_boardBuss_subst {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x y : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.boardBuss pMap i x y).subst σ =
      I.boardBuss (fun j => (pMap j).subst σ) (i.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [PV1LIInstance.boardBuss, BussForm.subst, pv1Term_subst_oneTerm',
    pv1Term_subst_subst_pub]
  congr 1; congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 =>
      cases j1 using Fin.cases with
      | zero => rfl
      | succ j2 => cases j2 using Fin.cases <;> rfl

private theorem li_boardBuss_rename {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x y : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.boardBuss pMap i x y).rename r =
      I.boardBuss (fun j => (pMap j).rename r) (i.rename r) (x.rename r) (y.rename r) := by
  simp only [PV1LIInstance.boardBuss, BussForm.rename, pv1Term_rename_oneTerm']
  congr 1
  rw [← pv1Term_subst_var_pub (r := r), pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => exact pv1Term_subst_var_pub r y
  | succ j1 =>
      cases j1 using Fin.cases with
      | zero => exact pv1Term_subst_var_pub r x
      | succ j2 =>
          cases j2 using Fin.cases with
          | zero => exact pv1Term_subst_var_pub r i
          | succ j3 => exact pv1Term_subst_var_pub r (pMap j3)

private theorem li_stepXAt_subst {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepXAt pMap i x).subst σ =
      I.stepXAt (fun j => (pMap j).subst σ) (i.subst σ) (x.subst σ) := by
  simp only [PV1LIInstance.stepXAt, pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem li_stepXAt_rename {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.stepXAt pMap i x).rename r =
      I.stepXAt (fun j => (pMap j).rename r) (i.rename r) (x.rename r) := by
  rw [← pv1Term_subst_var_pub (r := r)]
  simpa only [pv1Term_subst_var_pub] using li_stepXAt_subst I pMap i x (fun q => .var (r q))

private theorem li_stepYAt_subst {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x y : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepYAt pMap i x y).subst σ =
      I.stepYAt (fun j => (pMap j).subst σ) (i.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [PV1LIInstance.stepYAt, pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 =>
      cases j1 using Fin.cases with
      | zero => rfl
      | succ j2 => cases j2 using Fin.cases <;> rfl

private theorem li_stepYAt_rename {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (i x y : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.stepYAt pMap i x y).rename r =
      I.stepYAt (fun j => (pMap j).rename r) (i.rename r) (x.rename r) (y.rename r) := by
  rw [← pv1Term_subst_var_pub (r := r)]
  simpa only [pv1Term_subst_var_pub] using li_stepYAt_subst I pMap i x y (fun q => .var (r q))

private theorem li_termYAt_subst {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (x : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.termYAt pMap x).subst σ =
      I.termYAt (fun j => (pMap j).subst σ) (x.subst σ) := by
  simp only [PV1LIInstance.termYAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem li_termYAt_rename {ctx c₁ c₂ : Nat} (I : PV1LIInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (x : PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (I.termYAt pMap x).rename r =
      I.termYAt (fun j => (pMap j).rename r) (x.rename r) := by
  rw [← pv1Term_subst_var_pub (r := r)]
  simpa only [pv1Term_subst_var_pub] using li_termYAt_subst I pMap x (fun q => .var (r q))

private theorem pv1Term_subst_lift2_substOne_rename3' {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false ctx) :
    (((t.rename Fin.succ).rename Fin.succ).rename Fin.succ).subst
        (liftSubst (liftSubst (substOne u))) =
      (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
    pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ ∘ Fin.succ)]
  rfl

/-- Clean disjunctive packing of a 3-formula sequent `[A, B, C]` into `[.disj A (.disj B C)]`. -/
private theorem lkb_packDisj3 {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ : List (BussForm ctx)} {A B C : BussForm ctx}
    (hA : IsSigmaKb fLvl A = true) (hB : IsSigmaKb fLvl B = true) (hC : IsSigmaKb fLvl C = true)
    (h : LKBProof mode fLvl indLvl Γ [A, B, C]) :
    LKBProof mode fLvl indLvl Γ [.disj A (.disj B C)] := by
  have hBC : IsSigmaKb fLvl (.disj B C) = true := by rw [isSigmaKb_disj_eq, hB, hC]; rfl
  have h2 : LKBProof mode fLvl indLvl Γ [.disj B C, A] :=
    .disjR (.weaken (fun _ hm => hm) (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ ⊢
      rcases hδ with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
      (allSigmaKb_cons hA (allSigmaKb_cons hB (allSigmaKb_cons hC (allSigmaKb_nil fLvl ctx)))) h)
  exact .disjR (.weaken (fun _ hm => hm) (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ ⊢
      rcases hδ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl)
      (allSigmaKb_cons hBC (allSigmaKb_cons hA (allSigmaKb_nil fLvl ctx))) h2)

/-- **First-Order `T²₂` Provability of 2D `LI` (`t22_proves_li`):**
Every 2-dimensional `PV1LIInstance` is provably total in `T²₂` (`Ti2Proof 2 [] [I.totalityBussForm]`)
via linear `Σ₂ᵇ-IND` on `Φ(i) := ∃ x ≤ b, ∀ y ≤ c, board(i, x, y)`. -/
theorem t22_proves_li {ctx : Nat} (I : PV1LIInstance ctx) :
    Ti2Proof 2 [] [I.totalityBussForm] := by
  let Δ : List (BussForm ctx) := [I.type1Buss, I.type2Buss, I.type3Buss]
  have hΔ : AllSigmaKb 2 Δ := fun φ hφ => by
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> exact isSigmaKb_succ (by rw [isSigmaKb_one]; rfl)
  apply lkb_packDisj3 (hΔ _ List.mem_cons_self)
    (hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
  let Φ : BussForm (ctx + 1) :=
    .exB (I.bBound.rename Fin.succ)
      (.allB ((I.cBound.rename Fin.succ).rename Fin.succ)
        (I.boardBuss p3 (.var 2) (.var 1) (.var 0)))
  have hΦ : IsSigmaKb 2 Φ = true := rfl
  have hInd : Ti2Proof 2 [] (Φ.subst (substOne I.aBound) :: Δ) := by
    apply LKBProof.ind Φ I.aBound rfl hΦ hΔ
    · -- Base `i = 0`: witness `x = I.initX`!
      have hsub0 : Φ.subst (substOne zeroTerm) =
          .exB I.bBound (.allB (I.cBound.rename Fin.succ)
            (I.boardBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0))) := by
        simp only [Φ, BussForm.subst, li_boardBuss_subst, pv1Term_substOne_rename_pub,
          pv1Term_subst_lift_substOne_rename2']
        congr 1; congr 1; congr 1
        change ((zeroTerm (b := false) (ctx := ctx)).rename Fin.succ).rename Fin.succ = zeroTerm
        simp only [pv1Term_rename_zeroTerm']
      rw [hsub0]
      apply LKBProof.exBR I.initX (by omega) hΔ
      · exact lkb_minLeRight hΔ I.initXRaw I.bBound
      · have hsubX : (BussForm.allB (I.cBound.rename Fin.succ)
            (I.boardBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0))).subst
            (substOne I.initX) =
            .allB I.cBound (I.boardBuss (fun j => .var j.succ) zeroTerm
              (I.initX.rename Fin.succ) (.var 0)) := by
          simp only [BussForm.subst, li_boardBuss_subst, pv1Term_substOne_rename_pub,
            pv1Term_subst_zeroTerm']; rfl
        rw [hsubX]
        apply LKBProof.allBR (by omega) rfl hΔ
        let Δ1 := Δ.map (·.rename Fin.succ)
        have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
        have hT1_mem : I.type1Buss.rename Fin.succ ∈ Δ1 := List.mem_map_of_mem List.mem_cons_self
        have hT1_ok : IsSigmaKb 2 (I.type1Buss.rename Fin.succ) = true := by
          rw [isSigmaKb_rename]; exact hΔ _ List.mem_cons_self
        let b0 := I.boardBuss (fun j => .var j.succ) zeroTerm (I.initX.rename Fin.succ) (.var 0)
        have hb0 : IsSigmaKb 2 b0 = true := isSigmaKb_of_isSigma0b 2 rfl
        apply LKBProof.cut (.neg b0) (isSigmaKb_of_isSigma0b 2 rfl)
        · exact .negR (isLowerKb_of_isSigma0b 2 rfl)
            (.ax List.mem_cons_self List.mem_cons_self hb0)
        · refine .weaken (fun _ h => h) (fun δ hδ => ?_)
            (allSigmaKb_cons hT1_ok (allSigmaKb_cons hb0 hΔ1)) ?_
          · rcases List.mem_cons.mp hδ with rfl | h'
            · exact List.mem_cons_of_mem _ hT1_mem
            · exact h'
          · have hT1_ren : I.type1Buss.rename Fin.succ =
                .exB (I.cBound.rename Fin.succ)
                  (.neg (I.boardBuss (fun j => .var j.succ.succ) zeroTerm
                    ((I.initX.rename Fin.succ).rename Fin.succ) (.var 0))) := by
              simp only [PV1LIInstance.type1Buss, BussForm.rename, li_boardBuss_rename,
                pv1Term_rename_zeroTerm', pv1Term_rename_rename_pub]; rfl
            rw [hT1_ren]
            apply LKBProof.exBR (.var 0) (by omega) (allSigmaKb_cons hb0 hΔ1)
            · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                (isSigmaKb_of_isSigma0b 2 rfl)
            · have hsubY : (BussForm.neg (I.boardBuss (fun j => .var j.succ.succ) zeroTerm
                  ((I.initX.rename Fin.succ).rename Fin.succ) (.var 0))).subst (substOne (.var 0)) =
                  .neg b0 := by
                simp only [BussForm.subst, li_boardBuss_subst, pv1Term_subst_zeroTerm',
                  pv1Term_substOne_rename_pub, b0]; rfl
              rw [hsubY]
              exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
    · -- Inductive step `Φ(i), i + 1 ≤ a ⊢ Φ(i + 1) :: Δ↑`:
      let Δ1 := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      apply LKBProof.exBL (by omega)
      -- Context `ctx + 2`: `var 0 = x`, `var 1 = i`, tail `= ρ`.
      let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
      let a2 := (I.aBound.rename Fin.succ).rename Fin.succ
      let b2 := (I.bBound.rename Fin.succ).rename Fin.succ
      let c2 := (I.cBound.rename Fin.succ).rename Fin.succ
      let Δ2 := Δ1.map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb 2 Δ2 := allSigmaKb_map_rename Fin.succ hΔ1
      let xNext : PV1Term false (ctx + 2) := I.stepXAt p2 (.var 1) (.var 0)
      have hGoal_eq : (Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
          .exB b2 (.allB (c2.rename Fin.succ)
            (I.boardBuss (fun j => .var j.succ.succ.succ.succ) (succTerm (.var 3)) (.var 1) (.var 0))) := by
        simp only [Φ, BussForm.subst, BussForm.rename, li_boardBuss_subst, li_boardBuss_rename,
          pv1Term_subst_substZeroInPlace_rename_succ', pv1Term_subst_lift_substZeroInPlace_rename2',
          pv1Term_rename_liftRen_succ_rename_succ', pv1Term_rename_succTerm']
        rfl
      change Ti2Proof 2 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
      rw [hGoal_eq]
      apply LKBProof.exBR xNext (by omega) hΔ2
      · have hstep_eq : xNext = minTerm (I.stepXRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) p2))) b2 := by
          simp only [xNext, PV1LIInstance.stepXAt, PV1LIInstance.stepX, pv1Term_subst_minTerm', b2]
          congr 1
          rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
            pv1Term_rename_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ ∘ Fin.succ)]; rfl
        rw [hstep_eq]; exact lkb_minLeRight hΔ2 _ b2
      · have hsubN : (BussForm.allB (c2.rename Fin.succ)
            (I.boardBuss (fun j => .var j.succ.succ.succ.succ) (succTerm (.var 3)) (.var 1) (.var 0))).subst
            (substOne xNext) =
            .allB c2 (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) := by
          simp only [BussForm.subst, li_boardBuss_subst, pv1Term_substOne_rename_pub,
            pv1Term_subst_succTerm']; rfl
        rw [hsubN]
        apply LKBProof.allBR (by omega) rfl hΔ2
        -- Context `ctx + 3`: `var 0 = y`, `var 1 = x`, `var 2 = i`, tail `= ρ`.
        let Δ3 := Δ2.map (·.rename Fin.succ)
        have hΔ3 : AllSigmaKb 2 Δ3 := allSigmaKb_map_rename Fin.succ hΔ2
        let a3 := a2.rename Fin.succ
        let b3 := b2.rename Fin.succ
        let c3 := c2.rename Fin.succ
        have hxN_ren : xNext.rename Fin.succ = I.stepXAt p3 (.var 2) (.var 1) := by
          rw [li_stepXAt_rename]; rfl
        let yPrev : PV1Term false (ctx + 3) := I.stepYAt p3 (.var 2) (.var 1) (.var 0)
        let Γ3 : List (BussForm (ctx + 3)) :=
          (.le (.var 0) c3) ::
          (([BussForm.le (.var 0) b2,
             BussForm.allB c2 (I.boardBuss p3 (.var 2) (.var 1) (.var 0))] ++
            ([BussForm.le (succTerm (.var 0)) (I.aBound.rename Fin.succ)] : List (BussForm (ctx + 1))).map
              (BussForm.rename Fin.succ)).map (BussForm.rename Fin.succ))
        let Δ3' := I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0) :: Δ3
        have hΔ3' : AllSigmaKb 2 Δ3' := allSigmaKb_cons (isSigmaKb_of_isSigma0b 2 rfl) hΔ3
        have hAll_mem : BussForm.allB c3 (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0)) ∈ Γ3 := by
          apply List.mem_cons_of_mem
          rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons]
          apply List.mem_cons_of_mem
          have hr : (BussForm.allB c2 (I.boardBuss p3 (.var 2) (.var 1) (.var 0))).rename Fin.succ =
              .allB c3 (I.boardBuss (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2) (.var 0)) := by
            simp only [BussForm.rename, li_boardBuss_rename]; rfl
          rw [hr]; exact List.mem_cons_self
        have hFromPrev : Ti2Proof 2 (I.boardBuss p3 (.var 2) (.var 1) yPrev :: Γ3) Δ3' := by
          apply LKBProof.cut (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)))
            (isSigmaKb_of_isSigma0b 2 rfl)
          · exact .negR (isLowerKb_of_isSigma0b 2 rfl)
              (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl))
          · have hT2_mem : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ ∈ Δ3 :=
              List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            have hT2_ok : IsSigmaKb 2 (((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ) = true := by
              simp only [isSigmaKb_rename]; exact hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self)
            refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT2_ok hΔ3') ?_
            · rcases List.mem_cons.mp hδ with rfl | h'
              · exact List.mem_cons_of_mem _ hT2_mem
              · exact h'
            · have hT2_ren : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ =
                  .exB a3 (.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
                    (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                      (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                          (.var 2) (.var 1)
                          (I.stepYAt (fun j => .var j.succ.succ.succ.succ.succ.succ) (.var 2) (.var 1) (.var 0)))
                        (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                          (succTerm (.var 2))
                          (I.stepXAt (fun j => .var j.succ.succ.succ.succ.succ.succ) (.var 2) (.var 1))
                          (.var 0))))))) := by
                simp only [PV1LIInstance.type2Buss, BussForm.rename, li_boardBuss_rename,
                  li_stepXAt_rename, li_stepYAt_rename, pv1Term_rename_succTerm', a3, a2, b3, b2,
                  c3, c2, pv1Term_rename_rename_pub]; rfl
              rw [hT2_ren]
              have hi_le_a3 : Ti2Proof 2
                  (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
                    I.boardBuss p3 (.var 2) (.var 1) yPrev :: Γ3) (.le (.var 2) a3 :: Δ3') := by
                apply lkb_leTrans' hΔ3' (.var 2) (succTerm (.var 2)) a3
                · exact .arithAx (.succLe (.var 2)) List.mem_cons_self
                · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                      (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
                        I.boardBuss p3 (.var 2) (.var 1) yPrev :: Γ3) := by
                    simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                      BussForm.rename, pv1Term_rename_succTerm', a3, a2]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
              apply LKBProof.exBR (.var 2) (by omega) hΔ3' hi_le_a3
              have hsub1 : (BussForm.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
                  (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                    (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (.var 2) (.var 1)
                        (I.stepYAt (fun j => .var j.succ.succ.succ.succ.succ.succ) (.var 2) (.var 1) (.var 0)))
                      (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (succTerm (.var 2))
                        (I.stepXAt (fun j => .var j.succ.succ.succ.succ.succ.succ) (.var 2) (.var 1))
                        (.var 0))))))).subst (substOne (.var 2)) =
                  .exB b3 (.exB (c3.rename Fin.succ)
                    (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                      (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ)
                          (.var 4) (.var 1)
                          (I.stepYAt (fun j => .var j.succ.succ.succ.succ.succ) (.var 4) (.var 1) (.var 0)))
                        (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ)
                          (succTerm (.var 4))
                          (I.stepXAt (fun j => .var j.succ.succ.succ.succ.succ) (.var 4) (.var 1))
                          (.var 0)))))) := by
                simp only [BussForm.subst, li_boardBuss_subst, li_stepXAt_subst, li_stepYAt_subst,
                  pv1Term_subst_succTerm', pv1Term_substOne_rename_pub,
                  pv1Term_subst_lift_substOne_rename2', pv1Term_subst_lift2_substOne_rename3']; rfl
              rw [hsub1]
              apply LKBProof.exBR (.var 1) (by omega) hΔ3'
              · have hmem : BussForm.le (.var 1) b3 ∈
                    (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
                      I.boardBuss p3 (.var 2) (.var 1) yPrev :: Γ3) := by
                  simp only [Γ3, List.cons_append, List.map_cons, BussForm.rename, b3]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self))
                exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
              · have hsub2 : (BussForm.exB (c3.rename Fin.succ)
                    (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                      (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ)
                          (.var 4) (.var 1)
                          (I.stepYAt (fun j => .var j.succ.succ.succ.succ.succ) (.var 4) (.var 1) (.var 0)))
                        (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ.succ)
                          (succTerm (.var 4))
                          (I.stepXAt (fun j => .var j.succ.succ.succ.succ.succ) (.var 4) (.var 1))
                          (.var 0)))))).subst (substOne (.var 1)) =
                    .exB c3 (.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
                      (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
                          (.var 3) (.var 2)
                          (I.stepYAt (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2) (.var 0)))
                        (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
                          (succTerm (.var 3))
                          (I.stepXAt (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2))
                          (.var 0))))) := by
                  simp only [BussForm.subst, li_boardBuss_subst, li_stepXAt_subst, li_stepYAt_subst,
                    pv1Term_subst_succTerm', pv1Term_substOne_rename_pub,
                    pv1Term_subst_lift_substOne_rename2']; rfl
                rw [hsub2]
                apply LKBProof.exBR (.var 0) (by omega) hΔ3'
                · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
                · have hsub3 : (BussForm.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
                      (.conj (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
                          (.var 3) (.var 2)
                          (I.stepYAt (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2) (.var 0)))
                        (.neg (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
                          (succTerm (.var 3))
                          (I.stepXAt (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2))
                          (.var 0))))).subst (substOne (.var 0)) =
                      .conj (.le (succTerm (.var 2)) a3)
                        (.conj (I.boardBuss p3 (.var 2) (.var 1) yPrev)
                          (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)))) := by
                    simp only [BussForm.subst, li_boardBuss_subst, li_stepXAt_subst, li_stepYAt_subst,
                      pv1Term_subst_succTerm', pv1Term_substOne_rename_pub, hxN_ren, yPrev]; rfl
                  rw [hsub3]
                  refine .conjR hΔ3' ?_ (.conjR hΔ3' ?_ ?_)
                  · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                        (.neg (I.boardBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
                          I.boardBuss p3 (.var 2) (.var 1) yPrev :: Γ3) := by
                      simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                        BussForm.rename, pv1Term_rename_succTerm', a3, a2]
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                    exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
                  · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                      (isSigmaKb_of_isSigma0b 2 rfl)
                  · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
        have hAllPrev : Ti2Proof 2
            (.allB c3 (I.boardBuss (fun j => .var j.succ.succ.succ.succ) (.var 3) (.var 2) (.var 0)) :: Γ3)
            Δ3' := by
          apply LKBProof.allBL (φ := I.boardBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0)) yPrev (by omega) rfl hΔ3'
          · have hyEq : yPrev = minTerm (I.stepYRaw.subst
                (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2) p3)))) c3 := by
              simp only [yPrev, PV1LIInstance.stepYAt, PV1LIInstance.stepY, pv1Term_subst_minTerm', c3, c2]
              congr 1
              rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
                pv1Term_rename_rename_pub, pv1Term_rename_rename_pub,
                ← pv1Term_subst_var_pub (r := (Fin.succ ∘ Fin.succ) ∘ Fin.succ)]; rfl
            rw [hyEq]; exact lkb_minLeRight hΔ3' _ c3
          · have hsubY : (I.boardBuss (fun j => .var j.succ.succ.succ.succ)
                (.var 3) (.var 2) (.var 0)).subst (substOne yPrev) =
                I.boardBuss p3 (.var 2) (.var 1) yPrev := by
              simp only [li_boardBuss_subst]; rfl
            rw [hsubY]; exact hFromPrev
        exact .weaken (fun γ h => by
            rcases List.mem_cons.mp h with rfl | h'
            · exact hAll_mem
            · exact h')
          (fun _ h => h) hΔ3' hAllPrev
  -- Terminal `i = a`: cut `Φ(a)` into `Δ` via `allBL` at `termY(x)`, witnessing `type3Buss ∈ Δ`!
  apply LKBProof.cut (Φ.subst (substOne I.aBound)) (by rw [isSigmaKb_subst]; exact hΦ) hInd
  have hsubA : Φ.subst (substOne I.aBound) =
      .exB I.bBound (.allB (I.cBound.rename Fin.succ)
        (I.boardBuss (fun j => .var j.succ.succ) ((I.aBound.rename Fin.succ).rename Fin.succ)
          (.var 1) (.var 0))) := by
    simp only [Φ, BussForm.subst, li_boardBuss_subst, pv1Term_substOne_rename_pub,
      pv1Term_subst_lift_substOne_rename2']; rfl
  rw [hsubA]
  apply LKBProof.exBL (by omega)
  let Δ1 := Δ.map (·.rename Fin.succ)
  have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
  let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let yTerm : PV1Term false (ctx + 1) := I.termYAt p1 (.var 0)
  have hT3_mem : I.type3Buss.rename Fin.succ ∈ Δ1 :=
    List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hT3_ok : IsSigmaKb 2 (I.type3Buss.rename Fin.succ) = true := by
    rw [isSigmaKb_rename]; exact hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hAllTerm : Ti2Proof 2
      (.allB (I.cBound.rename Fin.succ)
        (I.boardBuss (fun j => .var j.succ.succ) ((I.aBound.rename Fin.succ).rename Fin.succ)
          (.var 1) (.var 0)) ::
        .le (.var 0) (I.bBound.rename Fin.succ) ::
        .allB (I.cBound.rename Fin.succ)
          (I.boardBuss (fun j => .var j.succ.succ) ((I.aBound.rename Fin.succ).rename Fin.succ)
            (.var 1) (.var 0)) :: [])
      Δ1 := by
    apply LKBProof.allBL (φ := I.boardBuss (fun j => .var j.succ.succ)
      ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) yTerm (by omega) rfl hΔ1
    · have hyEq : yTerm = minTerm (I.termYRaw.subst (Fin.cases (.var 0) p1)) (I.cBound.rename Fin.succ) := by
        simp only [yTerm, PV1LIInstance.termYAt, PV1LIInstance.termY, pv1Term_subst_minTerm']
        congr 1; rw [pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub (r := Fin.succ)]; rfl
      rw [hyEq]; exact lkb_minLeRight hΔ1 _ (I.cBound.rename Fin.succ)
    · have hsubY : (I.boardBuss (fun j => .var j.succ.succ) ((I.aBound.rename Fin.succ).rename Fin.succ)
          (.var 1) (.var 0)).subst (substOne yTerm) =
          I.boardBuss p1 (I.aBound.rename Fin.succ) (.var 0) yTerm := by
        simp only [li_boardBuss_subst, pv1Term_substOne_rename_pub]; rfl
      rw [hsubY]
      refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT3_ok hΔ1) ?_
      · rcases List.mem_cons.mp hδ with rfl | h'
        · exact hT3_mem
        · exact h'
      · have hT3_ren : I.type3Buss.rename Fin.succ =
            .exB (I.bBound.rename Fin.succ)
              (I.boardBuss (fun j => .var j.succ.succ) ((I.aBound.rename Fin.succ).rename Fin.succ)
                (.var 0) (I.termYAt (fun j => .var j.succ.succ) (.var 0))) := by
          simp only [PV1LIInstance.type3Buss, BussForm.rename, li_boardBuss_rename,
            li_termYAt_rename, pv1Term_rename_rename_pub]; rfl
        rw [hT3_ren]
        apply LKBProof.exBR (.var 0) (by omega) hΔ1
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b 2 rfl)
        · have hsubX : (I.boardBuss (fun j => .var j.succ.succ)
              ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 0)
              (I.termYAt (fun j => .var j.succ.succ) (.var 0))).subst (substOne (.var 0)) =
              I.boardBuss p1 (I.aBound.rename Fin.succ) (.var 0) yTerm := by
            simp only [li_boardBuss_subst, li_termYAt_subst, pv1Term_substOne_rename_pub, yTerm]; rfl
          rw [hsubX]
          exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
  exact .weaken (fun γ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact h')
    (fun _ h => h) hΔ1 hAllTerm

/-- **First-Order `S³₂` Provability of 2D `LI` (`s32_proves_li`):**
Every `PV1LIInstance` is provably total in `S³₂` (`Si2Proof 3`) via `T²₂ ⊆ S³₂`. -/
theorem s32_proves_li {ctx : Nat} (I : PV1LIInstance ctx) :
    Si2Proof 3 [] [I.totalityBussForm] :=
  ti2_to_si2_succ (t22_proves_li I)

/-! ## Section 2: Second-Order `V¹` and `V²` Provability -/

open PNP.SecondOrderBoundedArith
open PNP.KNTSecondOrder
open PNP.SecondOrderPHHierarchy (SOFormula IsSigmaB IsPiB IsSigmaOrPiB AllSigmaOrPiB ViProof
  v1_embeds_in_v1_calc vi_embeds_in_v_mono viProof_sound
  viStruct viStructL viStructR viCut1 viV0Ext viRewriteR viRewriteL v0Ext_freshen_iff
  v0Ext_substStr_extCong isSigmaB_succ_exStr isSigmaB_succ_allStr isPiB_succ_allStr)

/-! ### `V¹` Provability of `LMIN` (`v1_proves_lmin`, `vi1_proves_lmin`) -/

/-- **Second-Order `V¹` Provability of `LMIN` (`v1_proves_lmin`):**
Every `AC⁰` local-minimization instance `L : LMinAC0Instance` is provably total in Cook–Nguyen
`V¹` (`V1Proof`) via `KNTSecondOrder.v1_proves_localSearch_exact L.toLocalSearch`. -/
def v1_proves_lmin (L : LMinAC0Instance) :
    V1Proof [] [] [.bExStr 1 L.stateLen L.toLocalSearch.exactLenVer] :=
  v1_proves_localSearch_exact L.toLocalSearch

/-- **`ViProof 1` Embedding of `LMIN` Totality (`vi1_proves_lmin`):**
Embeds `v1_proves_lmin L` into the unified `ViProof 1` hierarchy calculus via
`v1_embeds_in_v1_calc`. -/
def vi1_proves_lmin (L : LMinAC0Instance) :
    ViProof 1 [] [] [.exStr 1 L.stateLen (.s0 L.toLocalSearch.exactLenVer)] :=
  v1_embeds_in_v1_calc (v1_proves_lmin L)

/-! ### `V⁰`-Extended Substitution–Comprehension Toolkit -/

private theorem numTerm_substNum_closed : ∀ (t : NumTerm),
    numTermFreeVarsIn [] t = true → ∀ (x : Nat) (s : NumTerm), t.substNum x s = t
  | .var _, h, _, _ => by simp [numTermFreeVarsIn] at h
  | .zero, _, _, _ | .one, _, _, _ | .len _, _, _, _ => rfl
  | .add t₁ t₂, h, x, s => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp only [NumTerm.substNum, numTerm_substNum_closed t₁ h.1 x s,
        numTerm_substNum_closed t₂ h.2 x s]
  | .mul t₁ t₂, h, x, s => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp only [NumTerm.substNum, numTerm_substNum_closed t₁ h.1 x s,
        numTerm_substNum_closed t₂ h.2 x s]

/-- Capture-free substitution of number term `s` for variable `x` inside a `Σ^B_0` string
definition `F`, freshening `F.bitVar` strictly above `max F.maxVar (max x s.maxVar)`. -/
def strDefSubstNum (F : SigmaB0StrDef) (x : Nat) (s : NumTerm) : SigmaB0StrDef :=
  let b' := max F.maxVar (max x s.maxVar) + 1
  { lenTerm := F.lenTerm.substNum x s
    bitVar := b'
    bitForm := (F.bitForm.substNum F.bitVar (.var b')).substNum x s }

private theorem numTerm_substStrLen_unused (Y : Nat) (u : NumTerm) :
    ∀ t : NumTerm, t.hasStrVar Y = false → t.substStrLen Y u = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [NumTerm.substStrLen, h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp [NumTerm.substStrLen, numTerm_substStrLen_unused Y u t₁ h.1,
        numTerm_substStrLen_unused Y u t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp [NumTerm.substStrLen, numTerm_substStrLen_unused Y u t₁ h.1,
        numTerm_substStrLen_unused Y u t₂ h.2]

private theorem evalSub_substTermMap_eq' (env : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (substTermMap env t).evalLen ρ L = evalSub env ρ L t
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by
      simp only [substTermMap, NumTerm.evalLen, evalSub]
      exact congrArg₂ (· + ·) (evalSub_substTermMap_eq' env ρ L t₁) (evalSub_substTermMap_eq' env ρ L t₂)
  | .mul t₁ t₂ => by
      simp only [substTermMap, NumTerm.evalLen, evalSub]
      exact congrArg₂ (· * ·) (evalSub_substTermMap_eq' env ρ L t₁) (evalSub_substTermMap_eq' env ρ L t₂)

private theorem evalSub_mapVar_eq' (ren : Nat → Nat) (env : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, evalSub env ρ L (t.mapVar ren) = evalSub (fun v => env (ren v)) ρ L t
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by
      simp only [NumTerm.mapVar, evalSub, NumTerm.evalLen]
      exact congrArg₂ (· + ·) (evalSub_mapVar_eq' ren env ρ L t₁) (evalSub_mapVar_eq' ren env ρ L t₂)
  | .mul t₁ t₂ => by
      simp only [NumTerm.mapVar, evalSub, NumTerm.evalLen]
      exact congrArg₂ (· * ·) (evalSub_mapVar_eq' ren env ρ L t₁) (evalSub_mapVar_eq' ren env ρ L t₂)

private theorem evalLen_congr_maxVar_bb (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ v ≤ t.maxVar, ρ₁ v = ρ₂ v) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var v, h => h v (Nat.le_refl _)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h =>
      congrArg₂ (· + ·)
        (evalLen_congr_maxVar_bb ρ₁ ρ₂ L t₁ fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
        (evalLen_congr_maxVar_bb ρ₁ ρ₂ L t₂ fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))
  | .mul t₁ t₂, h =>
      congrArg₂ (· * ·)
        (evalLen_congr_maxVar_bb ρ₁ ρ₂ L t₁ fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
        (evalLen_congr_maxVar_bb ρ₁ ρ₂ L t₂ fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))

private theorem evalSub_numTerm_substNum_maxVar (x : Nat) (s : NumTerm) (M : Nat)
    (env₁ env₂ : Nat → NumTerm) (ρ L : Nat → Nat)
    (hEnv : ∀ v ≤ M, (env₁ v).evalLen ρ L =
      if v = x then evalSub env₂ ρ L s else (env₂ v).evalLen ρ L) :
    ∀ t : NumTerm, t.maxVar ≤ M → evalSub env₁ ρ L t = evalSub env₂ ρ L (t.substNum x s)
  | .var v, hv => by
      dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]; rw [hEnv v hv]
      by_cases h : v = x <;> simp [h, evalSub, NumTerm.evalLen]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, ht => by
      dsimp only [NumTerm.maxVar] at ht; dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
      exact congrArg₂ (· + ·)
        (evalSub_numTerm_substNum_maxVar x s M env₁ env₂ ρ L hEnv t₁ (by omega))
        (evalSub_numTerm_substNum_maxVar x s M env₁ env₂ ρ L hEnv t₂ (by omega))
  | .mul t₁ t₂, ht => by
      dsimp only [NumTerm.maxVar] at ht; dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
      exact congrArg₂ (· * ·)
        (evalSub_numTerm_substNum_maxVar x s M env₁ env₂ ρ L hEnv t₁ (by omega))
        (evalSub_numTerm_substNum_maxVar x s M env₁ env₂ ρ L hEnv t₂ (by omega))

private theorem evalSub_substStrLen_substNum_free (Y x : Nat) (s lenT : NumTerm) (doSub : Bool)
    (L_free : List Nat) (hYs : s.hasStrVar Y = false) (ren₁ ren₂ ren₃ : Nat → Nat)
    (env₁ env₂ : Nat → NumTerm) (ρ L : Nat → Nat)
    (hLen : evalSub env₁ ρ L lenT = evalSub env₂ ρ L (lenT.substNum x s))
    (hsEnv : ∀ u ≤ s.maxVar, (env₂ (ren₃ u)).evalLen ρ L = (env₂ u).evalLen ρ L)
    (hEnv : ∀ v ∈ L_free, (env₁ (ren₁ v)).evalLen ρ L =
      if doSub && decide (ren₂ v = x) then evalSub env₂ ρ L s else (env₂ (ren₃ (ren₂ v))).evalLen ρ L) :
    ∀ t : NumTerm, numTermFreeVarsIn L_free t = true →
      evalSub env₁ ρ L ((t.mapVar ren₁).substStrLen Y lenT) =
        evalSub env₂ ρ L
          (((if doSub then (t.mapVar ren₂).substNum x s else t.mapVar ren₂).mapVar ren₃).substStrLen Y
            (lenT.substNum x s))
  | .var v, hv => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq] at hv
      dsimp only [NumTerm.mapVar, NumTerm.substStrLen, evalSub, NumTerm.evalLen]
      rw [hEnv v hv]
      cases doSub with
      | false => simp [NumTerm.mapVar, NumTerm.substStrLen, evalSub, NumTerm.evalLen]
      | true =>
          dsimp only [↓reduceIte, Bool.true_and, NumTerm.substNum]
          by_cases hvx : ren₂ v = x
          · simp only [hvx, decide_true, ↓reduceIte]
            have hs : (s.mapVar ren₃).substStrLen Y (lenT.substNum x s) = s.mapVar ren₃ := by
              apply numTerm_substStrLen_unused
              have hm : ∀ w : NumTerm, (w.mapVar ren₃).hasStrVar Y = w.hasStrVar Y := by
                intro w; induction w with
                | var _ | zero | one | len _ => rfl
                | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [NumTerm.mapVar, NumTerm.hasStrVar, ih1, ih2]
              rw [hm]; exact hYs
            rw [hs]
            change evalSub env₂ ρ L s = evalSub env₂ ρ L (s.mapVar ren₃)
            rw [evalSub_mapVar_eq']
            exact (evalLen_congr_maxVar_bb _ _ L s fun u hu => hsEnv u hu).symm
          · simp only [hvx, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              NumTerm.mapVar, NumTerm.substStrLen, evalSub, NumTerm.evalLen]
  | .zero, _ | .one, _ => by cases doSub <;> rfl
  | .len Z, _ => by
      cases doSub with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, NumTerm.mapVar, NumTerm.substStrLen,
            evalSub, NumTerm.evalLen]
          by_cases hZ : Z = Y
          · subst hZ; simp only [↓reduceIte]; exact hLen
          · simp only [hZ, ↓reduceIte, NumTerm.evalLen]
      | true =>
          simp only [↓reduceIte, NumTerm.mapVar, NumTerm.substNum, NumTerm.substStrLen,
            evalSub, NumTerm.evalLen]
          by_cases hZ : Z = Y
          · subst hZ; simp only [↓reduceIte]; exact hLen
          · simp only [hZ, ↓reduceIte, NumTerm.evalLen]
  | .add t₁ t₂, ht => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at ht
      have i1 := evalSub_substStrLen_substNum_free Y x s lenT doSub L_free hYs ren₁ ren₂ ren₃
        env₁ env₂ ρ L hLen hsEnv hEnv t₁ ht.1
      have i2 := evalSub_substStrLen_substNum_free Y x s lenT doSub L_free hYs ren₁ ren₂ ren₃
        env₁ env₂ ρ L hLen hsEnv hEnv t₂ ht.2
      cases doSub <;> (
        dsimp only [↓reduceIte, NumTerm.mapVar, NumTerm.substNum, NumTerm.substStrLen,
          evalSub, NumTerm.evalLen] at i1 i2 ⊢
        exact congrArg₂ (· + ·) i1 i2)
  | .mul t₁ t₂, ht => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at ht
      have i1 := evalSub_substStrLen_substNum_free Y x s lenT doSub L_free hYs ren₁ ren₂ ren₃
        env₁ env₂ ρ L hLen hsEnv hEnv t₁ ht.1
      have i2 := evalSub_substStrLen_substNum_free Y x s lenT doSub L_free hYs ren₁ ren₂ ren₃
        env₁ env₂ ρ L hLen hsEnv hEnv t₂ ht.2
      cases doSub <;> (
        dsimp only [↓reduceIte, NumTerm.mapVar, NumTerm.substNum, NumTerm.substStrLen,
          evalSub, NumTerm.evalLen] at i1 i2 ⊢
        exact congrArg₂ (· * ·) i1 i2)

private theorem freshen_snd_ge' (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n : Nat), n ≤ (φ.freshen ren n).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Nat.le_refl _
  | .neg φ, n => freshen_snd_ge' ren φ n
  | .and φ ψ, n | .or φ ψ, n =>
      Nat.le_trans (freshen_snd_ge' ren φ n) (freshen_snd_ge' ren ψ _)
  | .bAll x _ φ, n | .bEx x _ φ, n =>
      Nat.le_trans (Nat.le_succ n) (freshen_snd_ge' (updateEnv ren x n) φ (n + 1))

private theorem sameArithShapeEnv_freshen_substStr_substNum (Y x : Nat) (s : NumTerm)
    (hYs : s.hasStrVar Y = false) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (doSub : Bool) (L_free : List Nat) (ren₁ ren₂ ren₃ : Nat → Nat)
      (n₁ n₂ n₃ : Nat) (env₁ env₂ : Nat → NumTerm),
      sigmaB0FreeVarsIn L_free φ = true →
      F.maxVar < n₁ → s.maxVar < n₂ →
      max (strDefSubstNum F x s).maxVar (max F.maxVar (max x s.maxVar)) < n₃ →
      (∀ v ∈ L_free, ren₁ v < n₁) →
      (∀ v ∈ L_free, ren₂ v < n₂) →
      (∀ v ∈ L_free, (doSub && decide (ren₂ v = x)) = false → ren₃ (ren₂ v) < n₃) →
      (∀ v ≤ s.maxVar, ren₃ v < n₃) →
      (∀ v ≤ F.maxVar, ∀ ρ L, (env₁ v).evalLen ρ L =
        if v = x then evalSub env₂ ρ L s else (env₂ v).evalLen ρ L) →
      (∀ v ≤ s.maxVar, ∀ ρ L, (env₂ (ren₃ v)).evalLen ρ L = (env₂ v).evalLen ρ L) →
      (∀ v ∈ L_free, ∀ ρ L, (env₁ (ren₁ v)).evalLen ρ L =
        if doSub && decide (ren₂ v = x) then evalSub env₂ ρ L s
        else (env₂ (ren₃ (ren₂ v))).evalLen ρ L) →
      SameArithShapeEnv [] env₁ env₂
        ((φ.freshen ren₁ n₁).1.substStrRaw Y F)
        (((if doSub then (φ.freshen ren₂ n₂).1.substNumRaw x s else (φ.freshen ren₂ n₂).1).freshen
          ren₃ n₃).1.substStrRaw Y (strDefSubstNum F x s)) := by
  intro φ; induction φ with
  | eq a b | le a b | lt a b =>
      intro doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hfr
      have hLen : ∀ ρ L, evalSub env₁ ρ L F.lenTerm = evalSub env₂ ρ L (F.lenTerm.substNum x s) :=
        fun ρ L => evalSub_numTerm_substNum_maxVar x s F.maxVar env₁ env₂ ρ L
          (fun v hv => hFenv v hv ρ L) F.lenTerm (Nat.le_max_left _ _)
      have ha : ∀ ρ L, evalSub env₁ ρ L ((a.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub env₂ ρ L
            (((if doSub then (a.mapVar ren₂).substNum x s else a.mapVar ren₂).mapVar ren₃).substStrLen Y
              (F.lenTerm.substNum x s)) := fun ρ L =>
        evalSub_substStrLen_substNum_free Y x s F.lenTerm doSub L_free hYs ren₁ ren₂ ren₃
          env₁ env₂ ρ L (hLen ρ L) (fun u hu => hsEnv u hu ρ L) (fun v hv => hEnv v hv ρ L) a hfr.1
      have hb : ∀ ρ L, evalSub env₁ ρ L ((b.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub env₂ ρ L
            (((if doSub then (b.mapVar ren₂).substNum x s else b.mapVar ren₂).mapVar ren₃).substStrLen Y
              (F.lenTerm.substNum x s)) := fun ρ L =>
        evalSub_substStrLen_substNum_free Y x s F.lenTerm doSub L_free hYs ren₁ ren₂ ren₃
          env₁ env₂ ρ L (hLen ρ L) (fun u hu => hsEnv u hu ρ L) (fun v hv => hEnv v hv ρ L) b hfr.2
      cases doSub with
      | false =>
          intro ρ L _
          simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.freshen, SigmaB0Form.substStrRaw,
            SameArithShapeEnv, strDefSubstNum] at ha hb ⊢
          rw [ha ρ L, hb ρ L]
      | true =>
          intro ρ L _
          simp only [↓reduceIte, SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw,
            SameArithShapeEnv, strDefSubstNum] at ha hb ⊢
          rw [ha ρ L, hb ρ L]
  | mem t Z =>
      intro doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      have hLen : ∀ ρ L, evalSub env₁ ρ L F.lenTerm = evalSub env₂ ρ L (F.lenTerm.substNum x s) :=
        fun ρ L => evalSub_numTerm_substNum_maxVar x s F.maxVar env₁ env₂ ρ L
          (fun v hv => hFenv v hv ρ L) F.lenTerm (Nat.le_max_left _ _)
      have htEq : ∀ ρ L, evalSub env₁ ρ L ((t.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub env₂ ρ L
            (((if doSub then (t.mapVar ren₂).substNum x s else t.mapVar ren₂).mapVar ren₃).substStrLen Y
              (F.lenTerm.substNum x s)) :=
        fun ρ L => evalSub_substStrLen_substNum_free Y x s F.lenTerm doSub L_free hYs ren₁ ren₂ ren₃
          env₁ env₂ ρ L (hLen ρ L) (fun u hu => hsEnv u hu ρ L) (fun v hv => hEnv v hv ρ L) t hfr
      have hCore : SameArithShapeEnv [] env₁ env₂
          ((SigmaB0Form.mem (t.mapVar ren₁) Z).substStrRaw Y F)
          ((SigmaB0Form.mem ((if doSub then (t.mapVar ren₂).substNum x s else t.mapVar ren₂).mapVar ren₃) Z).substStrRaw
            Y (strDefSubstNum F x s)) := by
        dsimp only [SigmaB0Form.substStrRaw]
        by_cases hZ : Z = Y
        · subst hZ; simp only [↓reduceIte]; dsimp only [strDefSubstNum, SameArithShapeEnv]
          refine ⟨fun ρ L _ => by rw [htEq ρ L, hLen ρ L], ?_⟩
          let b' := max F.maxVar (max x s.maxVar) + 1
          refine sameArithShapeEnv_substNum_any F.bitVar ((t.mapVar ren₁).substStrLen Z F.lenTerm)
            F.bitForm _ env₁ env₂ ?_
          refine sameArithShapeEnv_symm_pub ?_
          refine sameArithShapeEnv_substNum_any b' _ ((F.bitForm.substNum F.bitVar (.var b')).substNum x s)
            F.bitForm env₂ _ ?_
          refine sameArithShapeEnv_substNum_any x s (F.bitForm.substNum F.bitVar (.var b')) F.bitForm _ _ ?_
          refine sameArithShapeEnv_substNum_any F.bitVar (.var b') F.bitForm F.bitForm _ _ ?_
          refine sameArithShapeEnv_self [] F.bitForm _ _ fun v hv ρ L _ => ?_
          have hvF : v ≤ F.maxVar := Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hvb : v = F.bitVar
          · subst hvb
            simp only [updateEnv_same, evalSub_substTermMap_eq', evalSub, NumTerm.evalLen]
            have hbx : b' ≠ x := by omega
            simp only [updateEnv_ne _ _ hbx, updateEnv_same, evalSub_substTermMap_eq']
            exact (htEq ρ L).symm
          · simp only [updateEnv_ne _ _ hvb]
            by_cases hvx : v = x
            · subst hvx
              simp only [updateEnv_same, evalSub_substTermMap_eq']
              rw [hFenv v hvF ρ L]; simp only [↓reduceIte, evalSub]
              refine evalLen_congr_maxVar_bb _ _ L s fun u hu => ?_
              have hub' : u ≠ b' := by omega
              simp only [updateEnv_ne _ _ hub']
            · simp only [updateEnv_ne _ _ hvx]
              have hvb' : v ≠ b' := by omega
              simp only [updateEnv_ne _ _ hvb']
              rw [hFenv v hvF ρ L]; simp only [hvx, ↓reduceIte]
        · simp only [hZ, ↓reduceIte]; exact ⟨rfl, fun ρ L _ => htEq ρ L⟩
      cases doSub <;> exact hCore
  | const _ => intro doSub; cases doSub <;> (intros; rfl)
  | neg φ ih =>
      intro doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      have h := ih doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      cases doSub <;> exact h
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      intro doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hfr
      have hge1 := freshen_snd_ge' ren₁ φ n₁
      have hge2 := freshen_snd_ge' ren₂ φ n₂
      have hge3 := freshen_snd_ge' ren₃
        (if doSub then (φ.freshen ren₂ n₂).1.substNumRaw x s else (φ.freshen ren₂ n₂).1) n₃
      have h1 := ih1 doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr.1 hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      have h2 := ih2 doSub L_free ren₁ ren₂ ren₃ _ _ _ env₁ env₂ hfr.2 (by omega) (by omega) (by omega)
        (fun v hv => Nat.lt_of_lt_of_le (hr1 v hv) hge1)
        (fun v hv => Nat.lt_of_lt_of_le (hr2 v hv) hge2)
        (fun v hv hne => Nat.lt_of_lt_of_le (hr3 v hv hne) hge3)
        (fun v hv => Nat.lt_of_lt_of_le (hs3 v hv) hge3) hFenv hsEnv hEnv
      cases doSub <;> exact ⟨h1, h2⟩
  | bAll w bd φ ih | bEx w bd φ ih =>
      intro doSub L_free ren₁ ren₂ ren₃ n₁ n₂ n₃ env₁ env₂ hfr hF1 hs2 hF3 hr1 hr2 hr3 hs3 hFenv hsEnv hEnv
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hfr
      have hBd : ∀ ρ L, evalSub env₁ ρ L ((bd.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub env₂ ρ L
            (((if doSub then (bd.mapVar ren₂).substNum x s else bd.mapVar ren₂).mapVar ren₃).substStrLen Y
              (F.lenTerm.substNum x s)) := fun ρ L =>
        evalSub_substStrLen_substNum_free Y x s F.lenTerm doSub L_free hYs ren₁ ren₂ ren₃ env₁ env₂ ρ L
          (evalSub_numTerm_substNum_maxVar x s F.maxVar env₁ env₂ ρ L (fun v hv => hFenv v hv ρ L)
            F.lenTerm (Nat.le_max_left _ _))
          (fun q hq => hsEnv q hq ρ L) (fun v hv => hEnv v hv ρ L) bd hfr.1
      let nextSub : Bool := doSub && decide (n₂ ≠ x)
      have hBody : ∀ u : NumTerm,
          SameArithShapeEnv [] (updateEnv env₁ n₁ u) (updateEnv env₂ n₃ u)
            ((φ.freshen (updateEnv ren₁ w n₁) (n₁ + 1)).1.substStrRaw Y F)
            (((if nextSub then (φ.freshen (updateEnv ren₂ w n₂) (n₂ + 1)).1.substNumRaw x s
               else (φ.freshen (updateEnv ren₂ w n₂) (n₂ + 1)).1).freshen
              (updateEnv ren₃ n₂ n₃) (n₃ + 1)).1.substStrRaw Y (strDefSubstNum F x s)) := fun u => by
        refine ih nextSub (w :: L_free) (updateEnv ren₁ w n₁) (updateEnv ren₂ w n₂)
          (updateEnv ren₃ n₂ n₃) (n₁ + 1) (n₂ + 1) (n₃ + 1) (updateEnv env₁ n₁ u) (updateEnv env₂ n₃ u)
          hfr.2 (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro v hv; by_cases hvw : v = w
          · subst hvw; simp [updateEnv]
          · simp only [List.mem_cons, hvw, false_or] at hv
            simp only [updateEnv_ne _ _ hvw]; exact Nat.lt_succ_of_lt (hr1 v hv)
        · intro v hv; by_cases hvw : v = w
          · subst hvw; simp [updateEnv]
          · simp only [List.mem_cons, hvw, false_or] at hv
            simp only [updateEnv_ne _ _ hvw]; exact Nat.lt_succ_of_lt (hr2 v hv)
        · intro v hv hne; by_cases hvw : v = w
          · subst hvw; simp [updateEnv]
          · simp only [List.mem_cons, hvw, false_or] at hv
            simp only [updateEnv_ne _ _ hvw] at hne ⊢
            have hne2 : ren₂ v ≠ n₂ := Nat.ne_of_lt (hr2 v hv)
            simp only [updateEnv_ne _ _ hne2]
            have hne' : (doSub && decide (ren₂ v = x)) = false := by
              by_cases hnx : n₂ = x
              · have hrx : ren₂ v ≠ x := hnx ▸ hne2
                simp [hrx]
              · simp only [nextSub, hnx, ne_eq, not_false_eq_true, decide_true, Bool.and_true] at hne
                exact hne
            exact Nat.lt_succ_of_lt (hr3 v hv hne')
        · intro v hv
          have hne : v ≠ n₂ := by omega
          simp only [updateEnv_ne _ _ hne]; exact Nat.lt_succ_of_lt (hs3 v hv)
        · intro v hv ρ L
          have hv1 : v ≠ n₁ := by omega
          have hv3 : v ≠ n₃ := by omega
          simp only [updateEnv_ne _ _ hv1, updateEnv_ne _ _ hv3, hFenv v hv ρ L]
          by_cases hvx : v = x
          · simp only [hvx, ↓reduceIte, evalSub]
            exact evalLen_congr_maxVar_bb _ _ L s fun q hq => by
              have hqn : q ≠ n₃ := by omega
              simp only [updateEnv_ne _ _ hqn]
          · simp only [hvx, ↓reduceIte]
        · intro v hv ρ L
          have hv2 : v ≠ n₂ := by omega
          have hv3 : v ≠ n₃ := by omega
          have hr3n : ren₃ v ≠ n₃ := Nat.ne_of_lt (hs3 v hv)
          simp only [updateEnv_ne _ _ hv2, updateEnv_ne _ _ hr3n, updateEnv_ne _ _ hv3]
          exact hsEnv v hv ρ L
        · intro v hv ρ L; by_cases hvw : v = w
          · subst hvw
            have hfl : (nextSub && decide (n₂ = x)) = false := by
              dsimp only [nextSub]; by_cases h : n₂ = x <;> simp [h]
            simp only [updateEnv_same, hfl, Bool.false_eq_true, ↓reduceIte]
          · simp only [List.mem_cons, hvw, false_or] at hv
            simp only [updateEnv_ne _ _ hvw]
            have hv1 : ren₁ v ≠ n₁ := Nat.ne_of_lt (hr1 v hv)
            have hv2 : ren₂ v ≠ n₂ := Nat.ne_of_lt (hr2 v hv)
            have hcond : (nextSub && decide (ren₂ v = x)) = (doSub && decide (ren₂ v = x)) := by
              dsimp only [nextSub]
              by_cases hnx : n₂ = x
              · have hrx : ren₂ v ≠ x := hnx ▸ hv2
                simp [hrx]
              · simp [hnx]
            rw [hcond]; simp only [updateEnv_ne _ _ hv1, updateEnv_ne _ _ hv2, hEnv v hv ρ L]
            cases hc : doSub && decide (ren₂ v = x) with
            | true =>
                simp only [↓reduceIte, evalSub]
                exact evalLen_congr_maxVar_bb _ _ L s fun q hq => by
                  have hqn : q ≠ n₃ := by omega
                  simp only [updateEnv_ne _ _ hqn]
            | false =>
                have hv3 : ren₃ (ren₂ v) ≠ n₃ := Nat.ne_of_lt (hr3 v hv hc)
                simp only [Bool.false_eq_true, ↓reduceIte, updateEnv_ne _ _ hv3]
      cases doSub with
      | false =>
          dsimp only [nextSub, Bool.false_and, Bool.false_eq_true, ↓reduceIte, SigmaB0Form.freshen,
            SigmaB0Form.substStrRaw, SameArithShapeEnv] at hBd hBody ⊢
          exact ⟨fun ρ L _ => hBd ρ L, hBody⟩
      | true =>
          dsimp only [nextSub, Bool.true_and, ↓reduceIte, SigmaB0Form.freshen,
            SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw, SameArithShapeEnv] at hBd hBody ⊢
          by_cases hnx : n₂ = x
          · simp only [hnx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
            exact ⟨fun ρ L _ => hBd ρ L, hBody⟩
          · simp only [hnx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBody ⊢
            exact ⟨fun ρ L _ => hBd ρ L, hBody⟩

/-- **Constructive `V0ExtProof` Commutation of `substStr` and `substNum` (`v0Ext_substStr_substNum_iff`):**
For any `φ : SigmaB0Form` with free numeric variables in `[x]`, any `Y : Nat`, `F : SigmaB0StrDef`,
and `s : NumTerm` with `s.hasStrVar Y = false`, `(φ.substStr Y F).substNum x s` and
`(φ.substNum x s).substStr Y (strDefSubstNum F x s)` are provably equivalent in `V0ExtProof`. -/
def v0Ext_substStr_substNum_iff (Y x : Nat) (s : NumTerm) (hYs : s.hasStrVar Y = false)
    (F : SigmaB0StrDef) (φ : SigmaB0Form) (hfr : sigmaB0FreeVarsIn [x] φ = true) :
    V0ExtProof [(φ.substStr Y F).substNum x s] [(φ.substNum x s).substStr Y (strDefSubstNum F x s)] ×
    V0ExtProof [(φ.substNum x s).substStr Y (strDefSubstNum F x s)] [(φ.substStr Y F).substNum x s] := by
  refine v0ShapeEq _ _ ?_
  refine sameArithShapeEnv_substNum_any x s (φ.substStr Y F)
    ((φ.substNum x s).substStr Y (strDefSubstNum F x s)) NumTerm.var NumTerm.var ?_
  have hsb : substTermMap NumTerm.var s = s := by
    have aux : ∀ u : NumTerm, substTermMap NumTerm.var u = u := by
      intro u; induction u with
      | var _ | zero | one | len _ => rfl
      | add _ _ ih1 ih2 => simp [substTermMap, ih1, ih2]
      | mul _ _ ih1 ih2 => simp [substTermMap, ih1, ih2]
    exact aux s
  rw [hsb]
  dsimp only [SigmaB0Form.substStr, SigmaB0Form.substNum]
  have hfm : max F.maxVar (max x s.maxVar) < (strDefSubstNum F x s).maxVar := by
    dsimp only [strDefSubstNum, SigmaB0StrDef.maxVar]; omega
  by_cases hxm : x ≤ φ.maxVar
  · exact sameArithShapeEnv_freshen_substStr_substNum Y x s hYs F φ true [x] id id id
      (max φ.maxVar F.maxVar + 1) (max φ.maxVar s.maxVar + 1) _
      (updateEnv NumTerm.var x s) NumTerm.var hfr
      (by omega) (by omega) (by omega)
      (fun v hv => by rcases List.mem_singleton.mp hv with rfl; dsimp [id]; omega)
      (fun v hv => by rcases List.mem_singleton.mp hv with rfl; dsimp [id]; omega)
      (fun v hv hne => by rcases List.mem_singleton.mp hv with rfl; simp at hne)
      (fun v hv => by dsimp [id]; omega)
      (fun v _ ρ L => by by_cases hvx : v = x <;> simp [updateEnv, hvx, evalSub])
      (fun _ _ _ _ => rfl)
      (fun v _ ρ L => by dsimp [id]; by_cases hvx : v = x <;> simp [updateEnv, hvx, evalSub])
  · have hfr0 : ∀ (L₀ : List Nat) (ψ : SigmaB0Form), ψ.maxVar < x →
        sigmaB0FreeVarsIn (L₀ ++ [x]) ψ = true → sigmaB0FreeVarsIn L₀ ψ = true := by
      have hT : ∀ (L₀ : List Nat) (u : NumTerm), u.maxVar < x →
          numTermFreeVarsIn (L₀ ++ [x]) u = true → numTermFreeVarsIn L₀ u = true := by
        intro L₀ u; induction u with
        | var v =>
            intro hl h; simp only [NumTerm.maxVar] at hl
            simp only [numTermFreeVarsIn, decide_eq_true_eq, List.mem_append, List.mem_singleton] at h ⊢
            rcases h with h | rfl <;> [exact h; omega]
        | zero | one | len _ => intros; rfl
        | add _ _ i1 i2 | mul _ _ i1 i2 =>
            intro hl h; simp only [NumTerm.maxVar] at hl
            simp only [numTermFreeVarsIn, Bool.and_eq_true] at h ⊢
            exact ⟨i1 (by omega) h.1, i2 (by omega) h.2⟩
      intro L₀ ψ; induction ψ generalizing L₀ with
      | eq a b | le a b | lt a b =>
          intro hl h; simp only [SigmaB0Form.maxVar] at hl
          simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
          exact ⟨hT L₀ a (by omega) h.1, hT L₀ b (by omega) h.2⟩
      | mem u _ => intro hl h; exact hT L₀ u hl h
      | const _ => intros; rfl
      | neg _ ih => intro hl h; exact ih L₀ hl h
      | and _ _ i1 i2 | or _ _ i1 i2 =>
          intro hl h; simp only [SigmaB0Form.maxVar] at hl
          simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
          exact ⟨i1 L₀ (by omega) h.1, i2 L₀ (by omega) h.2⟩
      | bAll w bd _ ih | bEx w bd _ ih =>
          intro hl h; simp only [SigmaB0Form.maxVar] at hl
          simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
          exact ⟨hT L₀ bd (by omega) h.1, ih (w :: L₀) (by omega) h.2⟩
    exact sameArithShapeEnv_freshen_substStr_substNum Y x s hYs F φ true [] id id id
      (max φ.maxVar F.maxVar + 1) (max φ.maxVar s.maxVar + 1) _
      (updateEnv NumTerm.var x s) NumTerm.var (hfr0 [] φ (by omega) hfr)
      (by omega) (by omega) (by omega)
      (fun _ hv => by cases hv) (fun _ hv => by cases hv) (fun _ hv _ => by cases hv)
      (fun v hv => by dsimp [id]; omega)
      (fun v _ ρ L => by by_cases hvx : v = x <;> simp [updateEnv, hvx, evalSub])
      (fun _ _ _ _ => rfl) (fun _ hv => by cases hv)

/-- General comprehension-to-renaming bridge in `V0ExtProof`: given a fresh string variable `Z`
with `|Z| = t` and `∀ j < t, j ∈ Z ↔ F.bitForm[j/bitVar]` (where `F.lenTerm = t`), derives
`(φ.substStr Y F) ↔ (sigmaB0RenameStr Y Z φ)` for any `Y` and `φ`. -/
def v0Ext_substStr_rename_gen (Y Z jVar : Nat) (t : NumTerm) (F : SigmaB0StrDef)
    (hF_len : F.lenTerm = t) (hj : max F.maxVar t.maxVar < jVar) (φ : SigmaB0Form) :
    V0ExtProof [.bAll jVar t (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar))),
      .eq (.len Z) t] [(φ.substStr Y F).iff (sigmaB0RenameStr Y Z φ)] := by
  let defZ := SigmaB0Form.bAll jVar t
    (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar)))
  let eqZ := SigmaB0Form.eq (.len Z) t
  let Γ₀ := [defZ, eqZ]
  have hLen : V0ExtProof Γ₀ [.eq F.lenTerm (idStrDef Z).lenTerm] := by
    have hlenId : (idStrDef Z).lenTerm = .len Z := rfl
    rw [hF_len, hlenId]
    exact .struct
      (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hm => hm) (V0ExtProof.basicArith (Γ := [eqZ]) (Δ := [.eq t (.len Z)])
        (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl <;> rfl)
        fun ρ L' h => ⟨.eq t (.len Z), List.mem_cons_self, by
          have he := h eqZ List.mem_cons_self
          dsimp [eqZ, satArithAtom, NumTerm.evalLen] at he ⊢
          exact decide_eq_true (of_decide_eq_true he).symm⟩)
  have hBit : ∀ s : NumTerm, V0ExtProof (.lt s F.lenTerm :: Γ₀)
      [(F.bitForm.substNum F.bitVar s).iff ((idStrDef Z).bitForm.substNum 0 s)] := fun s => by
    have hfb : F.bitForm.maxVar < jVar := by dsimp [SigmaB0StrDef.maxVar] at hj; omega
    have hm : SameArithShapeEnv [] (updateEnv NumTerm.var jVar s) NumTerm.var
        (.mem (.var jVar) Z) (.mem s Z) :=
      ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
    have hf : SameArithShapeEnv [] (updateEnv NumTerm.var jVar s) NumTerm.var
        (F.bitForm.substNum F.bitVar (.var jVar)) (F.bitForm.substNum F.bitVar s) := by
      refine sameArithShapeEnv_substNum_any F.bitVar (.var jVar) F.bitForm _ _ _ ?_
      refine sameArithShapeEnv_symm_pub ?_
      refine sameArithShapeEnv_substNum_any F.bitVar s F.bitForm F.bitForm _ _ ?_
      refine sameArithShapeEnv_self [] F.bitForm _ _ fun v hv ρ L _ => ?_
      by_cases hvb : v = F.bitVar
      · subst hvb; simp [updateEnv, evalSub_substTermMap_eq', evalSub]
      · have hvj : v ≠ jVar := by omega
        simp [updateEnv, hvb, hvj]
    have hsh := v0SubstShape jVar s
      (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar)))
      (.iff (.mem s Z) (F.bitForm.substNum F.bitVar s)) ⟨⟨hm, hf⟩, ⟨hf, hm⟩⟩
    have huse : V0ExtProof (.lt s F.lenTerm :: Γ₀)
        [(SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)] := by
      rw [hF_len]
      refine .struct (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ h'') (fun _ h => h)
        (.bAllL jVar t s _ (.struct (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h') (fun _ h => h)
          (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
            (fun _ h => h) hsh.1)))
    have hmid : (idStrDef Z).bitForm.substNum 0 s = .mem s Z := by
      simp [idStrDef, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
        NumTerm.mapVar, NumTerm.substNum]
    rw [hmid]
    exact v0Cut1 ((SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)) huse
      (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
        (fun _ h => h) (v0IffSymm (SigmaB0Form.mem s Z) (F.bitForm.substNum F.bitVar s)))
  have hExt := v0Ext_substStr_extCong Y F (idStrDef Z) Γ₀ hLen hBit φ
  have hId := v0Ext_substStr_idStrDef_iff Y Z φ
  exact v0Cut1 ((φ.substStr Y F).iff (φ.substStr Y (idStrDef Z))) hExt
    (v0Cut1 ((φ.substStr Y (idStrDef Z)).iff (sigmaB0RenameStr Y Z φ))
      (.struct (fun _ hm => by cases hm) (fun _ h => h) (v0IffR _ _ hId.1 hId.2))
      (.struct (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · cases h'') (fun _ h => h)
        (v0IffTrans (φ.substStr Y F) (φ.substStr Y (idStrDef Z)) (sigmaB0RenameStr Y Z φ))))

/-- Constructive `V0ExtProof` variable-substitution composition: when `φ.maxVar < y`,
`(φ.substNum x (.var y)).substNum y t` and `φ.substNum x t` are equivalent in `V0ExtProof`. -/
def v0Ext_substNum_comp_var (x y : Nat) (t : NumTerm) (φ : SigmaB0Form) (hy : φ.maxVar < y) :
    V0ExtProof [(φ.substNum x (.var y)).substNum y t] [φ.substNum x t] ×
    V0ExtProof [φ.substNum x t] [(φ.substNum x (.var y)).substNum y t] := by
  refine v0ShapeEq _ _ ?_
  refine sameArithShapeEnv_substNum_any y t (φ.substNum x (.var y)) (φ.substNum x t)
    NumTerm.var NumTerm.var ?_
  refine sameArithShapeEnv_substNum_any x (.var y) φ (φ.substNum x t) _ NumTerm.var ?_
  refine sameArithShapeEnv_symm_pub ?_
  refine sameArithShapeEnv_substNum_any x t φ φ NumTerm.var _ ?_
  refine sameArithShapeEnv_self [] φ _ _ fun v hv ρ L _ => ?_
  have hvy : v ≠ y := by omega
  have hst : ∀ u : NumTerm, substTermMap NumTerm.var u = u := by
    intro u; induction u with
    | var _ | zero | one | len _ => rfl
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [substTermMap, i1, i2]
  by_cases hvx : v = x
  · subst hvx; simp only [updateEnv_same, substTermMap, hst, evalSub, NumTerm.evalLen]
  · simp only [updateEnv_ne _ _ hvx, updateEnv_ne _ _ hvy]

private theorem evalSub_freeVarsIn_self_bb (env₁ env₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ (allowed : List Nat) (t : NumTerm), numTermFreeVarsIn allowed t = true →
      (∀ v ∈ allowed, (env₁ v).evalLen ρ L = (env₂ v).evalLen ρ L) →
      evalSub env₁ ρ L t = evalSub env₂ ρ L t
  | allowed, .var v, hv, h => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq] at hv; exact h v hv
  | _, .zero, _, _ | _, .one, _, _ | _, .len _, _, _ => rfl
  | allowed, .add a b, hab, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hab
      exact congrArg₂ (· + ·) (evalSub_freeVarsIn_self_bb env₁ env₂ ρ L allowed a hab.1 h)
        (evalSub_freeVarsIn_self_bb env₁ env₂ ρ L allowed b hab.2 h)
  | allowed, .mul a b, hab, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hab
      exact congrArg₂ (· * ·) (evalSub_freeVarsIn_self_bb env₁ env₂ ρ L allowed a hab.1 h)
        (evalSub_freeVarsIn_self_bb env₁ env₂ ρ L allowed b hab.2 h)

private theorem sameArithShapeEnv_freeVarsIn_self :
    ∀ (allowed : List Nat) (φ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      sigmaB0FreeVarsIn allowed φ = true →
      (∀ v ∈ allowed, ∀ ρ L, (s₁ v).evalLen ρ L = (s₂ v).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ φ φ
  | allowed, .eq a b, s₁, s₂, h, hs | allowed, .le a b, s₁, s₂, h, hs
  | allowed, .lt a b, s₁, s₂, h, hs => fun ρ L _ => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      rw [evalSub_freeVarsIn_self_bb s₁ s₂ ρ L allowed a h.1 (fun v hv => hs v hv ρ L),
          evalSub_freeVarsIn_self_bb s₁ s₂ ρ L allowed b h.2 (fun v hv => hs v hv ρ L)]
  | allowed, .mem t _, s₁, s₂, h, hs =>
      ⟨rfl, fun ρ L _ => evalSub_freeVarsIn_self_bb s₁ s₂ ρ L allowed t h (fun v hv => hs v hv ρ L)⟩
  | _, .const _, _, _, _, _ => rfl
  | allowed, .neg φ, s₁, s₂, h, hs => sameArithShapeEnv_freeVarsIn_self allowed φ s₁ s₂ h hs
  | allowed, .and φ ψ, s₁, s₂, h, hs | allowed, .or φ ψ, s₁, s₂, h, hs => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      exact ⟨sameArithShapeEnv_freeVarsIn_self allowed φ s₁ s₂ h.1 hs,
             sameArithShapeEnv_freeVarsIn_self allowed ψ s₁ s₂ h.2 hs⟩
  | allowed, .bAll x bd φ, s₁, s₂, h, hs | allowed, .bEx x bd φ, s₁, s₂, h, hs => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      refine ⟨fun ρ L _ => evalSub_freeVarsIn_self_bb s₁ s₂ ρ L allowed bd h.1 (fun v hv => hs v hv ρ L),
        fun u => sameArithShapeEnv_freeVarsIn_self (x :: allowed) φ (updateEnv s₁ x u) (updateEnv s₂ x u) h.2
          fun v hv ρ L => by
            by_cases hvx : v = x
            · subst hvx; simp [updateEnv]
            · simp only [List.mem_cons, hvx, false_or] at hv
              simp only [updateEnv_ne _ _ hvx, hs v hv ρ L]⟩

private theorem numTermFreeVarsIn_mono_bb {a₁ a₂ : List Nat} (h : ∀ v ∈ a₁, v ∈ a₂) :
    ∀ t : NumTerm, numTermFreeVarsIn a₁ t = true → numTermFreeVarsIn a₂ t = true
  | .var v, hv => by simp only [numTermFreeVarsIn, decide_eq_true_eq] at hv ⊢; exact h v hv
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, ht | .mul t₁ t₂, ht => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at ht ⊢
      exact ⟨numTermFreeVarsIn_mono_bb h t₁ ht.1, numTermFreeVarsIn_mono_bb h t₂ ht.2⟩

private theorem sigmaB0FreeVarsIn_mono_bb :
    ∀ {a₁ a₂ : List Nat}, (∀ v ∈ a₁, v ∈ a₂) →
      ∀ φ : SigmaB0Form, sigmaB0FreeVarsIn a₁ φ = true → sigmaB0FreeVarsIn a₂ φ = true
  | _, _, h, .eq a b, hp | _, _, h, .le a b, hp | _, _, h, .lt a b, hp => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hp ⊢
      exact ⟨numTermFreeVarsIn_mono_bb h a hp.1, numTermFreeVarsIn_mono_bb h b hp.2⟩
  | _, _, h, .mem t _, hp => numTermFreeVarsIn_mono_bb h t hp
  | _, _, _, .const _, _ => rfl
  | _, _, h, .neg φ, hp => sigmaB0FreeVarsIn_mono_bb h φ hp
  | _, _, h, .and φ ψ, hp | _, _, h, .or φ ψ, hp => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hp ⊢
      exact ⟨sigmaB0FreeVarsIn_mono_bb h φ hp.1, sigmaB0FreeVarsIn_mono_bb h ψ hp.2⟩
  | _, _, h, .bAll w bd φ, hp | _, _, h, .bEx w bd φ, hp => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hp ⊢
      exact ⟨numTermFreeVarsIn_mono_bb h bd hp.1,
        sigmaB0FreeVarsIn_mono_bb (fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h v hr)) φ hp.2⟩

private theorem numTermFreeVarsIn_mapVar_bb (ren : Nat → Nat) (a₁ a₂ : List Nat) :
    ∀ t : NumTerm, numTermFreeVarsIn a₁ t = true → (∀ v ∈ a₁, ren v ∈ a₂) →
      numTermFreeVarsIn a₂ (t.mapVar ren) = true
  | .var v, hv, hr => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq] at hv
      simp [NumTerm.mapVar, numTermFreeVarsIn, hr v hv]
  | .zero, _, _ | .one, _, _ | .len _, _, _ => rfl
  | .add t₁ t₂, h, hr | .mul t₁ t₂, h, hr => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp [NumTerm.mapVar, numTermFreeVarsIn,
        numTermFreeVarsIn_mapVar_bb ren a₁ a₂ t₁ h.1 hr,
        numTermFreeVarsIn_mapVar_bb ren a₁ a₂ t₂ h.2 hr]

private theorem sigmaB0FreeVarsIn_freshen_bb :
    ∀ (ψ : SigmaB0Form) (ren : Nat → Nat) (n : Nat) (a₁ a₂ : List Nat),
      sigmaB0FreeVarsIn a₁ ψ = true → (∀ v ∈ a₁, ren v ∈ a₂) →
      sigmaB0FreeVarsIn a₂ (ψ.freshen ren n).1 = true
  | .eq a b, ren, _, a₁, a₂, h, hr | .le a b, ren, _, a₁, a₂, h, hr | .lt a b, ren, _, a₁, a₂, h, hr => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp [SigmaB0Form.freshen, sigmaB0FreeVarsIn,
        numTermFreeVarsIn_mapVar_bb ren a₁ a₂ a h.1 hr, numTermFreeVarsIn_mapVar_bb ren a₁ a₂ b h.2 hr]
  | .mem t _, ren, _, a₁, a₂, h, hr => numTermFreeVarsIn_mapVar_bb ren a₁ a₂ t h hr
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, n, a₁, a₂, h, hr => sigmaB0FreeVarsIn_freshen_bb φ ren n a₁ a₂ h hr
  | .and φ ψ, ren, n, a₁, a₂, h, hr | .or φ ψ, ren, n, a₁, a₂, h, hr => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp [SigmaB0Form.freshen, sigmaB0FreeVarsIn,
        sigmaB0FreeVarsIn_freshen_bb φ ren n a₁ a₂ h.1 hr,
        sigmaB0FreeVarsIn_freshen_bb ψ ren _ a₁ a₂ h.2 hr]
  | .bAll w bd φ, ren, n, a₁, a₂, h, hr | .bEx w bd φ, ren, n, a₁, a₂, h, hr => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp only [SigmaB0Form.freshen, sigmaB0FreeVarsIn, Bool.and_eq_true]
      refine ⟨numTermFreeVarsIn_mapVar_bb ren a₁ a₂ bd h.1 hr,
        sigmaB0FreeVarsIn_freshen_bb φ (updateEnv ren w n) (n + 1) (w :: a₁) (n :: a₂) h.2 fun v hv => ?_⟩
      by_cases hvw : v = w
      · subst hvw; simp [updateEnv]
      · simp only [List.mem_cons, hvw, false_or] at hv
        simp only [updateEnv_ne _ _ hvw]; exact List.mem_cons_of_mem _ (hr v hv)

private theorem numTermFreeVarsIn_substStrLen_bb (Y : Nat) (lenT : NumTerm)
    (hlen : numTermFreeVarsIn [] lenT = true) :
    ∀ (t : NumTerm) (a : List Nat), numTermFreeVarsIn a t = true →
      numTermFreeVarsIn a (t.substStrLen Y lenT) = true
  | .var _, _, h => h
  | .zero, _, _ | .one, _, _ => rfl
  | .len Z, a, _ => by
      dsimp only [NumTerm.substStrLen]; split_ifs
      · exact numTermFreeVarsIn_mono_bb (fun _ h => by cases h) lenT hlen
      · rfl
  | .add t₁ t₂, a, h | .mul t₁ t₂, a, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp [NumTerm.substStrLen, numTermFreeVarsIn,
        numTermFreeVarsIn_substStrLen_bb Y lenT hlen t₁ a h.1,
        numTermFreeVarsIn_substStrLen_bb Y lenT hlen t₂ a h.2]

private theorem sigmaB0FreeVarsIn_substNum_bb (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (a : List Nat)
    (hφ : sigmaB0FreeVarsIn (x :: a) φ = true) (hs : numTermFreeVarsIn a s = true) :
    sigmaB0FreeVarsIn a (φ.substNum x s) = true := by
  have hT : ∀ (t : NumTerm) (a' : List Nat), numTermFreeVarsIn (x :: a') t = true →
      numTermFreeVarsIn a' s = true → numTermFreeVarsIn a' (t.substNum x s) = true := by
    intro t; induction t with
    | var v =>
        intro a' hv hs'; simp only [numTermFreeVarsIn, decide_eq_true_eq, List.mem_cons] at hv
        dsimp only [NumTerm.substNum]; split_ifs with h
        · exact hs'
        · simp [numTermFreeVarsIn, hv.resolve_left h]
    | zero | one | len _ => intros; rfl
    | add _ _ i1 i2 | mul _ _ i1 i2 =>
        intro a' h hs'; simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
        simp [NumTerm.substNum, numTermFreeVarsIn, i1 a' h.1 hs', i2 a' h.2 hs']
  have hR : ∀ (ψ : SigmaB0Form) (a' : List Nat), sigmaB0FreeVarsIn (x :: a') ψ = true →
      numTermFreeVarsIn a' s = true → ψ.boundVarsGe (s.maxVar + 1) →
      sigmaB0FreeVarsIn a' (ψ.substNumRaw x s) = true := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ =>
        intro a' h hs' _; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, hT _ a' h.1 hs', hT _ a' h.2 hs']
    | mem _ _ => intro a' h hs' _; exact hT _ a' h hs'
    | const _ => intros; rfl
    | neg _ ih => intro a' h hs' hbv; exact ih a' h hs' hbv
    | and _ _ i1 i2 | or _ _ i1 i2 =>
        intro a' h hs' hbv; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, i1 a' h.1 hs' hbv.1, i2 a' h.2 hs' hbv.2]
    | bAll w _ _ ih | bEx w _ _ ih =>
        intro a' h hs' hbv; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp only [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
        refine ⟨hT _ a' h.1 hs', ?_⟩
        split_ifs with hwx
        · subst hwx; exact sigmaB0FreeVarsIn_mono_bb (fun v hv => by
            simp only [List.mem_cons] at hv ⊢; rcases hv with rfl | rfl | hr <;> simp [*]) _ h.2
        · exact ih (w :: a') (sigmaB0FreeVarsIn_mono_bb (fun v hv => by
              simp only [List.mem_cons] at hv ⊢; rcases hv with rfl | rfl | hr <;> simp [*]) _ h.2)
            (numTermFreeVarsIn_mono_bb (fun v hv => List.mem_cons_of_mem _ hv) _ hs') hbv.2
  dsimp only [SigmaB0Form.substNum]
  exact hR _ a (sigmaB0FreeVarsIn_freshen_bb φ id _ (x :: a) (x :: a) hφ fun _ h => h) hs
    (boundVarsGe_mono (by omega) _ (φ.freshen_boundVarsGe id _))

private theorem sigmaB0FreeVarsIn_substStr_bb (Y : Nat) (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true) (a₀ : List Nat)
    (hbit : sigmaB0FreeVarsIn (F.bitVar :: a₀) F.bitForm = true) :
    ∀ (φ : SigmaB0Form) (a : List Nat), (∀ v ∈ a₀, v ∈ a) →
      sigmaB0FreeVarsIn a φ = true → sigmaB0FreeVarsIn a (φ.substStr Y F) = true := by
  have hR : ∀ (ψ : SigmaB0Form) (a : List Nat), (∀ v ∈ a₀, v ∈ a) →
      sigmaB0FreeVarsIn a ψ = true → sigmaB0FreeVarsIn a (ψ.substStrRaw Y F) = true := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ =>
        intro a ha h; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn,
          numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen _ a h.1,
          numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen _ a h.2]
    | mem t Z =>
        intro a ha h; dsimp only [SigmaB0Form.substStrRaw]; split_ifs
        · simp only [sigmaB0FreeVarsIn, Bool.and_eq_true]
          refine ⟨⟨numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen t a h,
            numTermFreeVarsIn_mono_bb (fun _ hc => by cases hc) F.lenTerm hlen⟩, ?_⟩
          exact sigmaB0FreeVarsIn_substNum_bb F.bitVar (t.substStrLen Y F.lenTerm) F.bitForm a
            (sigmaB0FreeVarsIn_mono_bb (fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ha v hr)) _ hbit)
            (numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen t a h)
        · exact numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen t a h
    | const _ => intros; rfl
    | neg _ ih => intro a ha h; exact ih a ha h
    | and _ _ i1 i2 | or _ _ i1 i2 =>
        intro a ha h; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn, i1 a ha h.1, i2 a ha h.2]
    | bAll w _ _ ih | bEx w _ _ ih =>
        intro a ha h; simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
        simp [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn,
          numTermFreeVarsIn_substStrLen_bb Y F.lenTerm hlen _ a h.1,
          ih (w :: a) (fun v hv => List.mem_cons_of_mem _ (ha v hv)) h.2]
  intro φ a ha hφ; dsimp only [SigmaB0Form.substStr]
  exact hR _ a ha (sigmaB0FreeVarsIn_freshen_bb φ id _ a a hφ fun _ h => h)

private theorem sigmaB0RenameStr_maxVar_bb (Y Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr Y Z φ).maxVar = φ.maxVar := by
  have hT : ∀ t : NumTerm, (numTermRenameStr Y Z t).maxVar = t.maxVar := by
    intro t; induction t with
    | var _ | zero | one | len _ => rfl
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [numTermRenameStr, NumTerm.maxVar, i1, i2]
  intro φ; induction φ with
  | eq _ _ | le _ _ | lt _ _ => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, hT]
  | mem _ _ => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, hT]
  | const _ => rfl
  | neg _ ih => exact ih
  | and _ _ i1 i2 | or _ _ i1 i2 => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, i1, i2]
  | bAll _ _ _ ih | bEx _ _ _ ih => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, hT, ih]

private theorem sigmaB0RenameStr_substNum_bb (Y Z x : Nat) (s : NumTerm) (hs : s.hasStrVar Y = false)
    (φ : SigmaB0Form) :
    sigmaB0RenameStr Y Z (φ.substNum x s) = (sigmaB0RenameStr Y Z φ).substNum x s := by
  have hT : ∀ t : NumTerm, numTermRenameStr Y Z (t.substNum x s) = (numTermRenameStr Y Z t).substNum x s := by
    intro t; induction t with
    | var v =>
        dsimp only [NumTerm.substNum, numTermRenameStr]
        split_ifs
        · exact numTermRenameStr_unused Y Z s hs
        · rfl
    | zero | one => rfl
    | len W => by_cases hW : W = Y <;> simp [hW, NumTerm.substNum, numTermRenameStr]
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [NumTerm.substNum, numTermRenameStr, i1, i2]
  have hM : ∀ (ren : Nat → Nat) (t : NumTerm),
      numTermRenameStr Y Z (t.mapVar ren) = (numTermRenameStr Y Z t).mapVar ren := by
    intro ren t; induction t with
    | var _ | zero | one => rfl
    | len W => by_cases hW : W = Y <;> simp [hW, NumTerm.mapVar, numTermRenameStr]
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [NumTerm.mapVar, numTermRenameStr, i1, i2]
  have hF : ∀ (ψ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      ((sigmaB0RenameStr Y Z ψ).freshen ren n).1 = sigmaB0RenameStr Y Z (ψ.freshen ren n).1 ∧
      ((sigmaB0RenameStr Y Z ψ).freshen ren n).2 = (ψ.freshen ren n).2 := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ => intro ren n; simp [sigmaB0RenameStr, SigmaB0Form.freshen, hM]
    | mem _ W => intro ren n; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; split_ifs <;> simp [hM]
    | const _ => intros; exact ⟨rfl, rfl⟩
    | neg _ ih =>
        intro ren n; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
        rw [(ih ren n).1, (ih ren n).2]; exact ⟨rfl, rfl⟩
    | and _ _ i1 i2 | or _ _ i1 i2 =>
        intro ren n; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
        rw [(i1 ren n).1, (i1 ren n).2, (i2 ren _).1, (i2 ren _).2]; exact ⟨rfl, rfl⟩
    | bAll w _ _ ih | bEx w _ _ ih =>
        intro ren n; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
        rw [hM, (ih (updateEnv ren w n) (n + 1)).1, (ih (updateEnv ren w n) (n + 1)).2]; exact ⟨rfl, rfl⟩
  have hR : ∀ ψ : SigmaB0Form, sigmaB0RenameStr Y Z (ψ.substNumRaw x s) =
      (sigmaB0RenameStr Y Z ψ).substNumRaw x s := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, hT]
    | mem _ W => dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]; split_ifs <;> simp [hT]
    | const _ => rfl
    | neg _ ih => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, ih]
    | and _ _ i1 i2 | or _ _ i1 i2 => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, i1, i2]
    | bAll w _ _ ih | bEx w _ _ ih =>
        dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]; rw [hT]; split_ifs <;> simp [ih]
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0RenameStr_maxVar_bb, (hF φ id _).1, hR]

private def v0Or13 {a b c : SigmaB0Form} : V0ExtProof [a] [.or a (.or b c)] := .orR₁ _ _ (.ax a)
private def v0Or23 {a b c : SigmaB0Form} : V0ExtProof [b] [.or a (.or b c)] := .orR₂ _ _ (.orR₁ _ _ (.ax b))
private def v0Or33 {a b c : SigmaB0Form} : V0ExtProof [c] [.or a (.or b c)] := .orR₂ _ _ (.orR₂ _ _ (.ax c))

private def v0Ext_closedStrDef_substNum (Y x : Nat) (s : NumTerm) (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true)
    (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true) (φ : SigmaB0Form) :
    V0ExtProof [] [(φ.substStr Y (strDefSubstNum F x s)).iff (φ.substStr Y F)] := by
  have hL : (strDefSubstNum F x s).lenTerm = F.lenTerm := by
    simp [strDefSubstNum, numTerm_substNum_closed F.lenTerm hlen]
  refine v0Ext_substStr_extCong Y (strDefSubstNum F x s) F []
    (by
      rw [hL]
      exact .basicArith
        (fun _ hm => by simp only [List.nil_append, List.mem_singleton] at hm; subst hm; rfl)
        (fun _ _ _ => ⟨_, List.mem_cons_self, decide_eq_true rfl⟩))
    (fun u => by
      let b' := max F.maxVar (max x s.maxVar) + 1
      have hsh : SameArithShapeEnv [] NumTerm.var NumTerm.var
          ((strDefSubstNum F x s).bitForm.substNum (strDefSubstNum F x s).bitVar u)
          (F.bitForm.substNum F.bitVar u) := by
        dsimp only [strDefSubstNum]
        refine sameArithShapeEnv_substNum_any b' u ((F.bitForm.substNum F.bitVar (.var b')).substNum x s)
          _ NumTerm.var NumTerm.var ?_
        refine sameArithShapeEnv_substNum_any x s (F.bitForm.substNum F.bitVar (.var b')) _ _ NumTerm.var ?_
        refine sameArithShapeEnv_substNum_any F.bitVar (.var b') F.bitForm _ _ NumTerm.var ?_
        refine sameArithShapeEnv_symm_pub
          (sameArithShapeEnv_substNum_any F.bitVar u F.bitForm F.bitForm NumTerm.var _ ?_)
        refine sameArithShapeEnv_freeVarsIn_self [F.bitVar] F.bitForm _ _ hbit fun v hv ρ L => ?_
        rcases List.mem_singleton.mp hv with rfl
        have hst : ∀ w : NumTerm, substTermMap NumTerm.var w = w := by
          intro w; induction w with
          | var _ | zero | one | len _ => rfl
          | add _ _ i1 i2 | mul _ _ i1 i2 => simp [substTermMap, i1, i2]
        have hne : b' ≠ x := by omega
        simp [substTermMap, updateEnv, hst, hne, evalSub]
      exact v0w_ (v0IffR _ _ (v0ShapeEq _ _ hsh).1 (v0ShapeEq _ _ hsh).2)) φ

/-! ### `V¹` Provability of `LLI` (`v1_proves_lli_exact`) -/

/-- **Second-Order `V¹` Provability of `LLI` (`v1_proves_lli_exact`):**
Every second-order `AC⁰` Linear Local Improvement instance `I : LLIAC0Instance` is provably total
in Cook–Nguyen `V¹` (`ViProof 1`) by a single `Σ^B_1`-induction on
`∃ Y (|Y| = stateLen), goodForm(s, Y)`. -/
def v1_proves_lli_exact (I : LLIAC0Instance) :
    ViProof 1 [] [] [.exStr 1 I.stateLen (.s0 I.exactLenVer)] := by
  let tot : SOFormula := .exStr 1 I.stateLen (.s0 I.exactLenVer)
  let sV : Nat := max I.stageIdxVar (max I.exactLenVer.maxVar (max I.initMap.maxVar
    (max I.stepMap.maxVar (max I.stageBound.maxVar (max I.stateLen.maxVar I.goodForm.maxVar))))) + 2
  let φ : SOFormula := .exStr 1 I.stateLen (.s0 (I.goodForm.substNum I.sVar (.var sV)))
  have hst0 : ∀ Y, 0 < Y → I.stateLen.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [I.stateLen_str0]; exact hY)
  have hsb0 : ∀ Y, 0 < Y → I.stageBound.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [I.stageBound_str0]; exact hY)
  have hsubφ : ∀ t : NumTerm, t.hasStrVar 1 = false →
      φ.substNum sV t = .exStr 1 I.stateLen (.s0 ((I.goodForm.substNum I.sVar (.var sV)).substNum sV t)) := by
    intro t ht; dsimp only [φ, SOFormula.substNum]
    rw [ht, numTerm_substNum_closed I.stateLen I.stateLen_closed sV t]; rfl
  -- Base case `sV = 0`: comprehension `Z = 1` for `I.initMap`.
  have hbase : ViProof 1 [] [] [φ.substNum sV .zero, tot] := by
    rw [hsubφ .zero rfl]
    let jV : Nat := max I.initMap.maxVar I.stateLen.maxVar + 1
    let psiI := I.initMap.bitForm.substNum I.initMap.bitVar (.var jV)
    have hpsiI1 : psiI.hasStrVar 1 = false :=
      sigmaB0_hasStrVar_substNum 1 _ _ rfl _ (sigmaB0_hasStrVar_of_gt _ (by
        have := I.initMap_str0; unfold strDefMaxStrVar at this; omega))
    let def1 := SigmaB0Form.bAll jV I.stateLen (.iff (.mem (.var jV) 1) psiI)
    refine viCut1 (.exStr 1 I.stateLen (.s0 def1)) (by rfl)
      (.comp 1 I.stateLen psiI jV (by omega) (hst0 1 (by omega)) hpsiI1) ?_
    refine .exStrL 1 1 I.stateLen (.s0 def1) (fun _ h => by cases h) (hst0 1 (by omega))
      (fun _ h => by cases h) (fun δ hδ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl <;> simp [tot, SOFormula.hasFreeStrVar, hst0 1 (by omega)]) (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viCut1 (.s0 (.eq (.len 1) I.stateLen)) (by rfl) (.lenAx 1 I.stateLen List.mem_cons_self) ?_
    refine .exStrRename 1 1 I.stateLen _ List.mem_cons_self (Or.inl rfl) ?_
    refine viStructR (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrRename 1 1 I.stateLen _ List.mem_cons_self (Or.inl rfl) ?_)
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self, sigmaB0RenameStr_self]
    refine viV0Ext (Γ := [def1, .eq (.len 1) I.stateLen])
      (Δ := [I.exactLenVer, (I.goodForm.substNum I.sVar (.var sV)).substNum sV .zero]) ?_
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
    have hcomp := v0Ext_substNum_comp_var I.sVar sV .zero I.goodForm (by omega)
    have hren := v0Ext_substStr_rename_gen 1 1 jV I.stateLen I.initMap I.initMap_len (by omega)
      (I.goodForm.substNum I.sVar .zero)
    rw [sigmaB0RenameStr_self] at hren
    have hcomm := v0Ext_substStr_substNum_iff 1 I.sVar .zero rfl I.initMap I.goodForm I.goodForm_closed
    have hcl := v0Ext_closedStrDef_substNum 1 I.sVar .zero I.initMap
      (I.initMap_len ▸ I.stateLen_closed) I.initMap_closed (I.goodForm.substNum I.sVar .zero)
    let g0 := (I.goodForm.substStr 1 I.initMap).substNum I.sVar .zero
    have hfail : V0ExtProof [.eq (.len 1) I.stateLen, .neg g0] [I.exactLenVer] := by
      dsimp only [LLIAC0Instance.exactLenVer]
      exact .andR _ _ (v0w_ (.ax _)) (v0w_ (v0Or13 (a := .neg g0)))
    exact .cut g0
      (.cut (.neg g0) (v0w_ (buildV0ExtTT (v0EnvOf [g0]) 1 [] [.neg (.atom 0), .atom 0] rfl)) (v0w_ hfail))
      (v0Cut1 _ (v0w_ hcomm.1) (v0Cut1 _ (v0w_ hcl) (v0Cut1 _ (v0w_ hren)
        (v0Cut1 (I.goodForm.substNum I.sVar .zero)
          (v0w_ (buildV0ExtTT (v0EnvOf [
            (I.goodForm.substNum I.sVar .zero).substStr 1 (strDefSubstNum I.initMap I.sVar .zero),
            (I.goodForm.substNum I.sVar .zero).substStr 1 I.initMap, I.goodForm.substNum I.sVar .zero]) 3
            [.atom 0, .iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.atom 2] rfl))
          (v0w_ hcomp.2)))))
  -- Step case `sV → sV + 1`: unpack `φ(sV)` (`Z = 1`), comprehend `Z = 2 := step(sV + 1, 1)`.
  have hstep : ViProof 1 [] [.s0 (.lt (.var sV) I.stageBound), φ] [φ.substNum sV (.add (.var sV) .one), tot] := by
    rw [hsubφ (.add (.var sV) .one) rfl]
    refine viStructL (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrL 1 1 I.stateLen _ (fun _ h => by cases h) (hst0 1 (by omega))
        (fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl
          simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsb0 1 (by omega)])
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | h'
          · simp [SOFormula.hasFreeStrVar, hst0 1 (by omega)]
          · rcases List.mem_singleton.mp h' with rfl
            simp [tot, SOFormula.hasFreeStrVar, hst0 1 (by omega)])
        (Or.inl rfl) ?_)
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    let Fstep := strDefSubstNum I.stepMap I.sVar (.add (.var sV) .one)
    let jV : Nat := max Fstep.maxVar I.stateLen.maxVar + 1
    have hFstep_len : Fstep.lenTerm = I.stateLen := by
      simp [Fstep, strDefSubstNum, I.stepMap_len, numTerm_substNum_closed I.stateLen I.stateLen_closed]
    have hFstep_mv : max Fstep.maxVar I.stateLen.maxVar < jV := Nat.lt_succ_self _
    let psiS := Fstep.bitForm.substNum Fstep.bitVar (.var jV)
    have hpsiS2 : psiS.hasStrVar 2 = false :=
      sigmaB0_hasStrVar_substNum 2 _ (.var jV) rfl _
        (sigmaB0_hasStrVar_substNum 2 _ (.add (.var sV) .one) rfl _
          (sigmaB0_hasStrVar_substNum 2 _ (.var _) rfl _
            (sigmaB0_hasStrVar_of_gt _ (by have := I.stepMap_str01; unfold strDefMaxStrVar at this; omega))))
    let def2 := SigmaB0Form.bAll jV I.stateLen (.iff (.mem (.var jV) 2) psiS)
    refine viCut1 (.exStr 2 I.stateLen (.s0 def2)) (by rfl)
      (.comp 2 I.stateLen psiS jV (by omega) (hst0 2 (by omega)) hpsiS2) ?_
    refine .exStrL 2 2 I.stateLen (.s0 def2)
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by simp, hst0 2 (by omega)⟩)
      (hst0 2 (by omega))
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact sigmaB0_hasStrVar_substNum 2 I.sVar (.var sV) rfl I.goodForm
            (sigmaB0_hasStrVar_of_gt _ (by have := I.goodForm_str01; omega))
        · rcases List.mem_singleton.mp h' with rfl
          simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsb0 2 (by omega)])
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · simp [SOFormula.hasFreeStrVar, hst0 2 (by omega),
            sigmaB0_hasStrVar_substNum 2 sV (.add (.var sV) .one) rfl _
              (sigmaB0_hasStrVar_substNum 2 I.sVar (.var sV) rfl I.goodForm
                (sigmaB0_hasStrVar_of_gt _ (by have := I.goodForm_str01; omega)))]
        · rcases List.mem_singleton.mp h' with rfl
          simp [tot, SOFormula.hasFreeStrVar, hst0 2 (by omega),
            @sigmaB0_hasStrVar_of_gt 2 I.exactLenVer (by have := I.exactLenVer_str01; omega)])
      (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viCut1 (.s0 (.eq (.len 1) I.stateLen)) (by rfl)
      (.lenAx 1 I.stateLen (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    refine viCut1 (.s0 (.eq (.len 2) I.stateLen)) (by rfl) (.lenAx 2 I.stateLen List.mem_cons_self) ?_
    refine .exStrRename 1 2 I.stateLen _ List.mem_cons_self (Or.inr rfl) ?_
    refine viStructR (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrRename 1 1 I.stateLen _ (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inl rfl) ?_)
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viV0Ext (Γ := [def2, .eq (.len 2) I.stateLen, .eq (.len 1) I.stateLen,
        I.goodForm.substNum I.sVar (.var sV), .lt (.var sV) I.stageBound])
      (Δ := [I.exactLenVer, sigmaB0RenameStr 1 2
        ((I.goodForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one))]) ?_
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
    let nx := (I.goodForm.substStr 1 I.stepMap).substNum I.sVar (.add (.var sV) .one)
    have hcomp := v0Ext_substNum_comp_var I.sVar sV (.add (.var sV) .one)
      (sigmaB0RenameStr 1 2 I.goodForm) (by rw [sigmaB0RenameStr_maxVar_bb]; omega)
    have hren := v0Ext_substStr_rename_gen 1 2 jV I.stateLen Fstep hFstep_len hFstep_mv
      (I.goodForm.substNum I.sVar (.add (.var sV) .one))
    have hcomm := v0Ext_substStr_substNum_iff 1 I.sVar (.add (.var sV) .one) rfl I.stepMap I.goodForm I.goodForm_closed
    have hrnEq : sigmaB0RenameStr 1 2 ((I.goodForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one)) =
        ((sigmaB0RenameStr 1 2 I.goodForm).substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one) := by
      rw [sigmaB0RenameStr_substNum_bb 1 2 _ _ rfl, sigmaB0RenameStr_substNum_bb 1 2 _ _ rfl]
    have hnxToGoal : V0ExtProof [def2, .eq (.len 2) I.stateLen, nx]
        [sigmaB0RenameStr 1 2 ((I.goodForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one))] := by
      rw [hrnEq]
      refine v0Cut1 _ (v0w_ hcomm.1) (v0Cut1 _ (v0w_ hren)
        (v0Cut1 (sigmaB0RenameStr 1 2 (I.goodForm.substNum I.sVar (.add (.var sV) .one)))
          (v0w_ (buildV0ExtTT (v0EnvOf [
            (I.goodForm.substNum I.sVar (.add (.var sV) .one)).substStr 1 Fstep,
            sigmaB0RenameStr 1 2 (I.goodForm.substNum I.sVar (.add (.var sV) .one))]) 2
            [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl))
          (by rw [sigmaB0RenameStr_substNum_bb 1 2 _ _ rfl]; exact v0w_ hcomp.2)))
    have hstepFail : V0ExtProof [.eq (.len 1) I.stateLen, I.goodForm.substNum I.sVar (.var sV),
        .lt (.var sV) I.stageBound, .neg nx] [I.exactLenVer] := by
      dsimp only [LLIAC0Instance.exactLenVer]
      refine .andR _ _ (v0w_ (.ax _)) (.orR₂ _ _ (.orR₁ _ _ ?_))
      refine .struct (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_singleton.mp h'' with rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun _ h => h) (.bExR I.stageIdxVar I.stageBound (.var sV) _ ?_)
      have hsf := sigmaB0FreeVarsIn_substStr_bb 1 I.stepMap (I.stepMap_len ▸ I.stateLen_closed)
        [I.sVar] I.stepMap_closed I.goodForm [I.sVar] (fun _ h => h) I.goodForm_closed
      have hsub := v0SubstShape I.stageIdxVar (.var sV)
        (.and (I.goodForm.substNum I.sVar (.var I.stageIdxVar))
          (.neg ((I.goodForm.substStr 1 I.stepMap).substNum I.sVar (.add (.var I.stageIdxVar) .one))))
        (.and (I.goodForm.substNum I.sVar (.var sV)) (.neg nx))
        ⟨sameArithShapeEnv_substNum_any I.sVar (.var I.stageIdxVar) I.goodForm _ _ _ (sameArithShapeEnv_symm_pub
          (sameArithShapeEnv_substNum_any I.sVar (.var sV) I.goodForm I.goodForm _ _
            (sameArithShapeEnv_freeVarsIn_self [I.sVar] I.goodForm _ _ I.goodForm_closed fun v hv _ _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [substTermMap, updateEnv, evalSub]))),
         sameArithShapeEnv_substNum_any I.sVar (.add (.var I.stageIdxVar) .one)
          (I.goodForm.substStr 1 I.stepMap) _ _ _ (sameArithShapeEnv_symm_pub
          (sameArithShapeEnv_substNum_any I.sVar (.add (.var sV) .one)
            (I.goodForm.substStr 1 I.stepMap) (I.goodForm.substStr 1 I.stepMap) _ _
            (sameArithShapeEnv_freeVarsIn_self [I.sVar] (I.goodForm.substStr 1 I.stepMap) _ _ hsf fun v hv _ _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [substTermMap, updateEnv, evalSub])))⟩
      exact v0Cut1 (.and (I.goodForm.substNum I.sVar (.var sV)) (.neg nx))
        (.andR _ _ (v0w_ (.ax (I.goodForm.substNum I.sVar (.var sV)))) (v0w_ (.ax (.neg nx))))
        (v0w_ hsub.2)
    exact .cut nx
      (.cut (.neg nx) (v0w_ (buildV0ExtTT (v0EnvOf [nx]) 1 [] [.neg (.atom 0), .atom 0] rfl)) (v0w_ hstepFail))
      (v0w_ hnxToGoal)
  -- Conclude via `Σ^B_1-IND` on `sV ≤ I.stageBound` and `termFail`.
  have hind : ViProof 1 [] [] [φ.substNum sV I.stageBound, tot] :=
    .ind sV I.stageBound φ rfl rfl (by simp [AllSigmaOrPiB, IsSigmaOrPiB, tot, isSigmaB_succ_exStr])
      ⟨(fun _ h => by cases h), (by omega), (fun _ h => by cases h),
       (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [tot, SOFormula.maxNumVar]; omega)⟩
      hbase hstep
  rw [hsubφ I.stageBound (hsb0 1 (by omega))] at hind
  refine .cut _ (by rfl) hind ?_
  refine .exStrL 1 1 I.stateLen _ (fun _ h => by cases h) (hst0 1 (by omega))
    (fun _ h => by cases h) (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl; simp [tot, SOFormula.hasFreeStrVar, hst0 1 (by omega)])
    (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  refine viCut1 (.s0 (.eq (.len 1) I.stateLen)) (by rfl) (.lenAx 1 I.stateLen List.mem_cons_self) ?_
  refine .exStrRename 1 1 I.stateLen _ List.mem_cons_self (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  refine viV0Ext (Γ := [.eq (.len 1) I.stateLen, (I.goodForm.substNum I.sVar (.var sV)).substNum sV I.stageBound])
    (Δ := [I.exactLenVer]) ?_
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h'
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
  dsimp only [LLIAC0Instance.exactLenVer]
  exact .andR _ _ (v0w_ (.ax _))
    (v0Cut1 _ (v0w_ (v0Ext_substNum_comp_var I.sVar sV I.stageBound I.goodForm (by omega)).1) (v0w_ v0Or33))

/-! ### `V²` Provability of 2D `LI` (`v2_proves_li_exact`) -/

private theorem sigmaB0_hasStrVar_substStr_self_bb (Y : Nat) (F : SigmaB0StrDef)
    (hFl : F.lenTerm.hasStrVar Y = false) (hFb : F.bitForm.hasStrVar Y = false) :
    ∀ φ : SigmaB0Form, (φ.substStr Y F).hasStrVar Y = false := by
  have hT : ∀ t : NumTerm, (t.substStrLen Y F.lenTerm).hasStrVar Y = false := by
    intro t; induction t with
    | var _ | zero | one => rfl
    | len Z => by_cases hZ : Z = Y <;> simp [NumTerm.substStrLen, NumTerm.hasStrVar, hZ, hFl]
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [NumTerm.substStrLen, NumTerm.hasStrVar, i1, i2]
  have hR : ∀ ψ : SigmaB0Form, (ψ.substStrRaw Y F).hasStrVar Y = false := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ => simp [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, hT]
    | mem u Z =>
        dsimp only [SigmaB0Form.substStrRaw]; by_cases hZ : Z = Y
        · simp only [hZ, ↓reduceIte, SigmaB0Form.hasStrVar, hT, hFl, Bool.or_self, Bool.false_or]
          exact sigmaB0_hasStrVar_substNum Y F.bitVar _ (hT u) F.bitForm hFb
        · simp [hZ, SigmaB0Form.hasStrVar, hT]
    | const _ => rfl
    | neg _ ih => exact ih
    | and _ _ i1 i2 | or _ _ i1 i2 => simp [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, i1, i2]
    | bAll _ _ _ ih | bEx _ _ _ ih => simp [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, hT, ih]
  intro φ; exact hR _

/-- **Second-Order `V²` Provability of 2D `LI` (`v2_proves_li_exact`):**
Every second-order `AC⁰` 2-dimensional Local Improvement instance `I : LIAC0Instance` is provably
total in Cook–Nguyen `V²` (`ViProof 2 [] [] [I.totalitySO]`) via genuine `Σ^B_2`-induction on
`∃ X (|X| = xLen), ∀ Y (|Y| = yLen), boardForm(s, X, Y)`. -/
def v2_proves_li_exact (I : LIAC0Instance) :
    ViProof 2 [] [] [I.totalitySO] := by
  let tot : SOFormula := I.totalitySO
  let sV : Nat := max I.stageIdxVar (max I.verForm.maxVar (max I.initXMap.maxVar
    (max I.stepXMap.maxVar (max I.stepYMap.maxVar (max I.termYMap.maxVar
      (max I.stageBound.maxVar (max I.xLen.maxVar (max I.yLen.maxVar I.boardForm.maxVar)))))))) + 2
  let φ : SOFormula := .exStr 1 I.xLen (.allStr 2 I.yLen (.s0 (I.boardForm.substNum I.sVar (.var sV))))
  have hx0 : ∀ Y, 0 < Y → I.xLen.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [I.xLen_str0]; exact hY)
  have hy0 : ∀ Y, 0 < Y → I.yLen.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [I.yLen_str0]; exact hY)
  have hsb0 : ∀ Y, 0 < Y → I.stageBound.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [I.stageBound_str0]; exact hY)
  have hsubφ : ∀ t : NumTerm, t.hasStrVar 1 = false → t.hasStrVar 2 = false →
      φ.substNum sV t = .exStr 1 I.xLen (.allStr 2 I.yLen
        (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV t))) := by
    intro t ht1 ht2; dsimp only [φ, SOFormula.substNum]
    rw [ht1, ht2, numTerm_substNum_closed I.xLen I.xLen_closed sV t,
      numTerm_substNum_closed I.yLen I.yLen_closed sV t]; rfl
  have hver_str02 : sigmaB0MaxStrVar I.verForm ≤ 2 := by
    have h1 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 1 I.initXMap) I.sVar .zero
    have h2 := sigmaB0MaxStrVar_substStr I.boardForm 1 I.initXMap
    have h3 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 2 I.stepYMap) I.sVar (.var I.stageIdxVar)
    have h4 := sigmaB0MaxStrVar_substStr I.boardForm 2 I.stepYMap
    have h5 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 1 I.stepXMap) I.sVar (.add (.var I.stageIdxVar) .one)
    have h6 := sigmaB0MaxStrVar_substStr I.boardForm 1 I.stepXMap
    have h7 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 2 I.termYMap) I.sVar I.stageBound
    have h8 := sigmaB0MaxStrVar_substStr I.boardForm 2 I.termYMap
    have hb := I.boardForm_str02; have hi := I.initXMap_str0; have hsx := I.stepXMap_str01
    have hsy := I.stepYMap_str02; have ht := I.termYMap_str01; have hsb := I.stageBound_str0
    simp only [numTermMaxStrVar, hsb] at h1 h3 h5 h7
    dsimp only [LIAC0Instance.verForm]; simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hsb]; omega
  -- Base case `sV = 0`: comprehension `Z = 3 := initX`, `Z = 2 := Y`, excluded middle on `board[0, initX, Y]`.
  have hbase : ViProof 2 [] [] [φ.substNum sV .zero, tot] := by
    rw [hsubφ .zero rfl rfl]
    let jV : Nat := max I.initXMap.maxVar I.xLen.maxVar + 1
    let psiI := I.initXMap.bitForm.substNum I.initXMap.bitVar (.var jV)
    have hpsiI : ∀ Z, 0 < Z → psiI.hasStrVar Z = false := fun Z hZ =>
      sigmaB0_hasStrVar_substNum Z _ _ rfl _ (sigmaB0_hasStrVar_of_gt _ (by
        have := I.initXMap_str0; unfold strDefMaxStrVar at this; omega))
    let def3 := SigmaB0Form.bAll jV I.xLen (.iff (.mem (.var jV) 3) psiI)
    refine viCut1 (.exStr 3 I.xLen (.s0 def3)) (by rfl)
      (.comp 3 I.xLen psiI jV (by omega) (hx0 3 (by omega)) (hpsiI 3 (by omega))) ?_
    refine .exStrL 3 3 I.xLen (.s0 def3) (fun _ h => by cases h) (hx0 3 (by omega))
      (fun _ h => by cases h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · simp [SOFormula.hasFreeStrVar, hx0 3 (by omega), hy0 3 (by omega),
            sigmaB0_hasStrVar_substNum 3 sV .zero rfl _
              (sigmaB0_hasStrVar_substNum 3 I.sVar (.var sV) rfl I.boardForm
                (sigmaB0_hasStrVar_of_gt _ (by have := I.boardForm_str02; omega)))]
        · rcases List.mem_singleton.mp h' with rfl
          simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 3 (by omega),
            hy0 3 (by omega), @sigmaB0_hasStrVar_of_gt 3 I.verForm (by omega)])
      (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viCut1 (.s0 (.eq (.len 3) I.xLen)) (by rfl) (.lenAx 3 I.xLen List.mem_cons_self) ?_
    refine .exStrRename 1 3 I.xLen _ List.mem_cons_self (Or.inr rfl) ?_
    dsimp only [SOFormula.renameStr]
    rw [numTermRenameStr_unused 1 3 I.yLen (hy0 1 (by omega))]
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine .allStrR 2 2 I.yLen _
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by simp, hx0 2 (by omega)⟩)
      (hy0 2 (by omega))
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hx0 2 (by omega)]
        · rcases List.mem_singleton.mp h' with rfl
          simp [def3, SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp,
            NumTerm.hasStrVar, hx0 2 (by omega), hpsiI 2 (by omega)])
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 2 (by omega), hy0 2 (by omega)])
      (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viStructR (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrRename 1 3 I.xLen _ (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inr rfl) ?_)
    dsimp only [SOFormula.renameStr]
    rw [numTermRenameStr_unused 1 3 I.yLen (hy0 1 (by omega))]
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine .exStrRename 2 2 I.yLen _ List.mem_cons_self (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viV0Ext (Γ := [def3, .eq (.len 3) I.xLen])
      (Δ := [sigmaB0RenameStr 1 3 I.verForm,
        sigmaB0RenameStr 1 3 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV .zero)]) ?_
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
    let g0 := (I.boardForm.substStr 1 I.initXMap).substNum I.sVar .zero
    have hg0_no1 : g0.hasStrVar 1 = false :=
      sigmaB0_hasStrVar_substNum 1 _ _ rfl _ (sigmaB0_hasStrVar_substStr_self_bb 1 I.initXMap
        (I.initXMap_len ▸ hx0 1 (by omega))
        (sigmaB0_hasStrVar_of_gt _ (by have := I.initXMap_str0; unfold strDefMaxStrVar at this; omega)) I.boardForm)
    have hrenVer : sigmaB0RenameStr 1 3 I.verForm =
        .or (.neg g0) (sigmaB0RenameStr 1 3 (.or (.bEx I.stageIdxVar I.stageBound
          (.and ((I.boardForm.substStr 2 I.stepYMap).substNum I.sVar (.var I.stageIdxVar))
            (.neg ((I.boardForm.substStr 1 I.stepXMap).substNum I.sVar (.add (.var I.stageIdxVar) .one)))))
          ((I.boardForm.substStr 2 I.termYMap).substNum I.sVar I.stageBound))) := by
      dsimp only [LIAC0Instance.verForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_unused 1 3 g0 hg0_no1]
    have hcomp := v0Ext_substNum_comp_var I.sVar sV .zero (sigmaB0RenameStr 1 3 I.boardForm)
      (by rw [sigmaB0RenameStr_maxVar_bb]; omega)
    have hren := v0Ext_substStr_rename_gen 1 3 jV I.xLen I.initXMap I.initXMap_len (by omega)
      (I.boardForm.substNum I.sVar .zero)
    have hcomm := v0Ext_substStr_substNum_iff 1 I.sVar .zero rfl I.initXMap I.boardForm I.boardForm_closed
    have hcl := v0Ext_closedStrDef_substNum 1 I.sVar .zero I.initXMap
      (I.initXMap_len ▸ I.xLen_closed) I.initXMap_closed (I.boardForm.substNum I.sVar .zero)
    rw [hrenVer, sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl, sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl]
    exact .cut g0
      (.cut (.neg g0) (v0w_ (buildV0ExtTT (v0EnvOf [g0]) 1 [] [.neg (.atom 0), .atom 0] rfl))
        (v0w_ (.orR₁ (.neg g0) _ (.ax _))))
      (v0Cut1 _ (v0w_ hcomm.1) (v0Cut1 _ (v0w_ hcl) (v0Cut1 _ (v0w_ hren)
        (v0Cut1 (sigmaB0RenameStr 1 3 (I.boardForm.substNum I.sVar .zero))
          (v0w_ (buildV0ExtTT (v0EnvOf [
            (I.boardForm.substNum I.sVar .zero).substStr 1 (strDefSubstNum I.initXMap I.sVar .zero),
            (I.boardForm.substNum I.sVar .zero).substStr 1 I.initXMap,
            sigmaB0RenameStr 1 3 (I.boardForm.substNum I.sVar .zero)]) 3
            [.atom 0, .iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.atom 2] rfl))
          (by rw [sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl]; exact v0w_ hcomp.2)))))
  -- Step case `sV → sV + 1`: unpack `X = 1`, comprehend `Z = 3 := stepX(sV + 1, 1)`, introduce `Y = 2`,
  -- instantiate `∀ Y` with `F_Y := stepY(sV, 1, 2)`, and split on `nextBoard`.
  have hstep : ViProof 2 [] [.s0 (.lt (.var sV) I.stageBound), φ] [φ.substNum sV (.add (.var sV) .one), tot] := by
    rw [hsubφ (.add (.var sV) .one) rfl rfl]
    refine viStructL (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrL 1 1 I.xLen _ (fun _ h => by cases h) (hx0 1 (by omega))
        (fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl
          simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsb0 1 (by omega)])
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | h' <;> [skip; rcases List.mem_singleton.mp h' with rfl] <;>
            simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 1 (by omega)])
        (Or.inl rfl) ?_)
    dsimp only [SOFormula.renameStr]
    rw [numTermRenameStr_unused 1 1 I.yLen (hy0 1 (by omega))]
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, sigmaB0RenameStr_self]
    let FX := strDefSubstNum I.stepXMap I.sVar (.add (.var sV) .one)
    let FY := strDefSubstNum I.stepYMap I.sVar (.var sV)
    have hFX_len : FX.lenTerm = I.xLen := by
      simp [FX, strDefSubstNum, I.stepXMap_len, numTerm_substNum_closed I.xLen I.xLen_closed]
    have hFY_len : FY.lenTerm = I.yLen := by
      simp [FY, strDefSubstNum, I.stepYMap_len, numTerm_substNum_closed I.yLen I.yLen_closed]
    let jV : Nat := max FX.maxVar I.xLen.maxVar + 1
    let psiX := FX.bitForm.substNum FX.bitVar (.var jV)
    have hpsiX : ∀ Z, 1 < Z → psiX.hasStrVar Z = false := fun Z hZ =>
      sigmaB0_hasStrVar_substNum Z _ (.var jV) rfl _
        (sigmaB0_hasStrVar_substNum Z _ (.add (.var sV) .one) rfl _
          (sigmaB0_hasStrVar_substNum Z _ (.var _) rfl _
            (sigmaB0_hasStrVar_of_gt _ (by have := I.stepXMap_str01; unfold strDefMaxStrVar at this; omega))))
    let def3 := SigmaB0Form.bAll jV I.xLen (.iff (.mem (.var jV) 3) psiX)
    refine viCut1 (.exStr 3 I.xLen (.s0 def3)) (by rfl)
      (.comp 3 I.xLen psiX jV (by omega) (hx0 3 (by omega)) (hpsiX 3 (by omega))) ?_
    refine .exStrL 3 3 I.xLen (.s0 def3)
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by simp, hx0 3 (by omega)⟩)
      (hx0 3 (by omega))
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · simp [SOFormula.hasFreeStrVar, hy0 3 (by omega),
            sigmaB0_hasStrVar_substNum 3 I.sVar (.var sV) rfl I.boardForm
              (sigmaB0_hasStrVar_of_gt _ (by have := I.boardForm_str02; omega))]
        · rcases List.mem_singleton.mp h' with rfl
          simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsb0 3 (by omega)])
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · simp [SOFormula.hasFreeStrVar, hx0 3 (by omega), hy0 3 (by omega),
            sigmaB0_hasStrVar_substNum 3 sV (.add (.var sV) .one) rfl _
              (sigmaB0_hasStrVar_substNum 3 I.sVar (.var sV) rfl I.boardForm
                (sigmaB0_hasStrVar_of_gt _ (by have := I.boardForm_str02; omega)))]
        · rcases List.mem_singleton.mp h' with rfl
          simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 3 (by omega),
            hy0 3 (by omega), @sigmaB0_hasStrVar_of_gt 3 I.verForm (by omega)])
      (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viCut1 (.s0 (.eq (.len 3) I.xLen)) (by rfl) (.lenAx 3 I.xLen List.mem_cons_self) ?_
    refine .exStrRename 1 3 I.xLen _ List.mem_cons_self (Or.inr rfl) ?_
    dsimp only [SOFormula.renameStr]
    rw [numTermRenameStr_unused 1 3 I.yLen (hy0 1 (by omega))]
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine .allStrR 2 2 I.yLen _
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h'
        · exact ⟨by simp, hx0 2 (by omega)⟩
        · rcases List.mem_singleton.mp h' with rfl; exact ⟨by simp, hx0 2 (by omega)⟩)
      (hy0 2 (by omega))
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl | rfl
        · simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hx0 2 (by omega)]
        · simp [def3, SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp,
            NumTerm.hasStrVar, hx0 2 (by omega), hpsiX 2 (by omega)]
        · simp [SOFormula.hasFreeStrVar, hy0 2 (by omega)]
        · simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsb0 2 (by omega)])
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 2 (by omega), hy0 2 (by omega)])
      (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viStructL (Γ₁ := [.allStr 2 I.yLen (.s0 (I.boardForm.substNum I.sVar (.var sV))),
        .s0 (.eq (.len 3) I.xLen), .s0 def3, .s0 (.lt (.var sV) I.stageBound)])
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | rfl <;> simp)
      (.allStrL 2 I.yLen _ FY hFY_len ?_)
    dsimp only [SOFormula.substStr]
    refine viStructR (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (.exStrRename 1 1 I.xLen _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (Or.inl rfl) ?_)
    dsimp only [SOFormula.renameStr]
    rw [numTermRenameStr_unused 1 1 I.yLen (hy0 1 (by omega))]
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, sigmaB0RenameStr_self]
    refine .exStrRename 2 2 I.yLen _ List.mem_cons_self (Or.inl rfl) ?_
    dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
    refine viV0Ext (Γ := [def3, .eq (.len 3) I.xLen,
        (I.boardForm.substNum I.sVar (.var sV)).substStr 2 FY, .lt (.var sV) I.stageBound])
      (Δ := [I.verForm,
        sigmaB0RenameStr 1 3 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one))]) ?_
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | rfl <;> simp)
      (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
    let pr := (I.boardForm.substStr 2 I.stepYMap).substNum I.sVar (.var sV)
    let nx := (I.boardForm.substStr 1 I.stepXMap).substNum I.sVar (.add (.var sV) .one)
    have hcommY := v0Ext_substStr_substNum_iff 2 I.sVar (.var sV) rfl I.stepYMap I.boardForm I.boardForm_closed
    have hcommX := v0Ext_substStr_substNum_iff 1 I.sVar (.add (.var sV) .one) rfl
      I.stepXMap I.boardForm I.boardForm_closed
    have hrenX := v0Ext_substStr_rename_gen 1 3 jV I.xLen FX hFX_len (Nat.lt_succ_self _)
      (I.boardForm.substNum I.sVar (.add (.var sV) .one))
    have hcompX := v0Ext_substNum_comp_var I.sVar sV (.add (.var sV) .one) (sigmaB0RenameStr 1 3 I.boardForm)
      (by rw [sigmaB0RenameStr_maxVar_bb]; omega)
    have hnxToGoal : V0ExtProof [def3, .eq (.len 3) I.xLen, nx]
        [sigmaB0RenameStr 1 3 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one))] := by
      rw [sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl, sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl]
      refine v0Cut1 _ (v0w_ hcommX.1) (v0Cut1 _ (v0w_ hrenX)
        (v0Cut1 (sigmaB0RenameStr 1 3 (I.boardForm.substNum I.sVar (.add (.var sV) .one)))
          (v0w_ (buildV0ExtTT (v0EnvOf [
            (I.boardForm.substNum I.sVar (.add (.var sV) .one)).substStr 1 FX,
            sigmaB0RenameStr 1 3 (I.boardForm.substNum I.sVar (.add (.var sV) .one))]) 2
            [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl))
          (by rw [sigmaB0RenameStr_substNum_bb 1 3 _ _ rfl]; exact v0w_ hcompX.2)))
    have hstepFail : V0ExtProof [pr, .lt (.var sV) I.stageBound, .neg nx] [I.verForm] := by
      dsimp only [LIAC0Instance.verForm]
      refine .orR₂ _ _ (.orR₁ _ _ ?_)
      refine .struct (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · rcases List.mem_singleton.mp h'' with rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => h) (.bExR I.stageIdxVar I.stageBound (.var sV) _ ?_)
      have hsfY := sigmaB0FreeVarsIn_substStr_bb 2 I.stepYMap (I.stepYMap_len ▸ I.yLen_closed) [I.sVar]
        I.stepYMap_closed I.boardForm [I.sVar] (fun _ h => h) I.boardForm_closed
      have hsfX := sigmaB0FreeVarsIn_substStr_bb 1 I.stepXMap (I.stepXMap_len ▸ I.xLen_closed) [I.sVar]
        I.stepXMap_closed I.boardForm [I.sVar] (fun _ h => h) I.boardForm_closed
      have hsub := v0SubstShape I.stageIdxVar (.var sV)
        (.and ((I.boardForm.substStr 2 I.stepYMap).substNum I.sVar (.var I.stageIdxVar))
          (.neg ((I.boardForm.substStr 1 I.stepXMap).substNum I.sVar (.add (.var I.stageIdxVar) .one))))
        (.and pr (.neg nx))
        ⟨sameArithShapeEnv_substNum_any I.sVar (.var I.stageIdxVar) (I.boardForm.substStr 2 I.stepYMap) _ _ _
          (sameArithShapeEnv_symm_pub (sameArithShapeEnv_substNum_any I.sVar (.var sV) _ _ _ _
            (sameArithShapeEnv_freeVarsIn_self [I.sVar] _ _ _ hsfY fun v hv _ _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [substTermMap, updateEnv, evalSub]))),
         sameArithShapeEnv_substNum_any I.sVar (.add (.var I.stageIdxVar) .one)
          (I.boardForm.substStr 1 I.stepXMap) _ _ _
          (sameArithShapeEnv_symm_pub (sameArithShapeEnv_substNum_any I.sVar (.add (.var sV) .one) _ _ _ _
            (sameArithShapeEnv_freeVarsIn_self [I.sVar] _ _ _ hsfX fun v hv _ _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [substTermMap, updateEnv, evalSub])))⟩
      exact v0Cut1 (.and pr (.neg nx))
        (.andR _ _ (v0w_ (.ax pr)) (v0w_ (.ax (.neg nx)))) (v0w_ hsub.2)
    exact v0Cut1 pr (v0w_ hcommY.2) (.cut nx
      (.cut (.neg nx) (v0w_ (buildV0ExtTT (v0EnvOf [nx]) 1 [] [.neg (.atom 0), .atom 0] rfl))
        (v0w_ hstepFail)) (v0w_ hnxToGoal))
  -- Apply `Σ^B_2-IND` on `sV` up to `I.stageBound`, then extract `termFail`:
  have hind : ViProof 2 [] [] [φ.substNum sV I.stageBound, tot] :=
    .ind sV I.stageBound φ rfl rfl
      (by simp [AllSigmaOrPiB, IsSigmaOrPiB, tot, LIAC0Instance.totalitySO, isSigmaB_succ_exStr])
      ⟨(fun _ h => by cases h), (by omega), (fun _ h => by cases h),
       (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        dsimp only [tot, LIAC0Instance.totalitySO, SOFormula.maxNumVar]; omega)⟩
      hbase hstep
  rw [hsubφ I.stageBound (hsb0 1 (by omega)) (hsb0 2 (by omega))] at hind
  refine .cut _ (by rfl) hind ?_
  refine .exStrL 1 1 I.xLen _ (fun _ h => by cases h) (hx0 1 (by omega))
    (fun _ h => by cases h) (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 1 (by omega)])
    (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]
  rw [numTermRenameStr_unused 1 1 I.yLen (hy0 1 (by omega))]
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, sigmaB0RenameStr_self]
  let jV : Nat := max I.termYMap.maxVar I.yLen.maxVar + 1
  let psiT := I.termYMap.bitForm.substNum I.termYMap.bitVar (.var jV)
  have hpsiT2 : psiT.hasStrVar 2 = false :=
    sigmaB0_hasStrVar_substNum 2 _ (.var jV) rfl _ (sigmaB0_hasStrVar_of_gt _ (by
      have := I.termYMap_str01; unfold strDefMaxStrVar at this; omega))
  let def2 := SigmaB0Form.bAll jV I.yLen (.iff (.mem (.var jV) 2) psiT)
  refine viCut1 (.exStr 2 I.yLen (.s0 def2)) (by rfl)
    (.comp 2 I.yLen psiT jV (by omega) (hy0 2 (by omega)) hpsiT2) ?_
  refine .exStrL 2 2 I.yLen (.s0 def2)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by simp, hx0 2 (by omega)⟩)
    (hy0 2 (by omega))
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; simp [SOFormula.hasFreeStrVar, hy0 2 (by omega)])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp [tot, LIAC0Instance.totalitySO, SOFormula.hasFreeStrVar, hx0 2 (by omega), hy0 2 (by omega)])
    (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  refine viCut1 (.s0 (.eq (.len 2) I.yLen)) (by rfl) (.lenAx 2 I.yLen List.mem_cons_self) ?_
  refine viStructL (Γ₁ := [.allStr 2 I.yLen (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound)),
      .s0 (.eq (.len 2) I.yLen), .s0 def2])
    (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
      rcases hγ with rfl | rfl | rfl <;> simp)
    (.allStrRename 2 2 I.yLen _ List.mem_cons_self (Or.inl rfl) ?_)
  dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  refine .exStrRename 1 1 I.xLen _ (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]
  rw [numTermRenameStr_unused 1 1 I.yLen (hy0 1 (by omega))]
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, sigmaB0RenameStr_self]
  refine .exStrRename 2 2 I.yLen _ List.mem_cons_self (Or.inl rfl) ?_
  dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  refine viV0Ext (Γ := [def2, .eq (.len 2) I.yLen,
      (I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound]) (Δ := [I.verForm]) ?_
    (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
      rcases hγ with rfl | rfl | rfl <;> simp)
    (fun δ hδ => List.mem_map.mpr ⟨δ, hδ, rfl⟩)
  have hcomp := v0Ext_substNum_comp_var I.sVar sV I.stageBound I.boardForm (by omega)
  have hren := v0Ext_substStr_rename_gen 2 2 jV I.yLen I.termYMap I.termYMap_len (by omega)
    (I.boardForm.substNum I.sVar I.stageBound)
  rw [sigmaB0RenameStr_self] at hren
  have hcl := v0Ext_closedStrDef_substNum 2 I.sVar I.stageBound I.termYMap
    (I.termYMap_len ▸ I.yLen_closed) I.termYMap_closed (I.boardForm.substNum I.sVar I.stageBound)
  have hcomm := v0Ext_substStr_substNum_iff 2 I.sVar I.stageBound (hsb0 2 (by omega))
    I.termYMap I.boardForm I.boardForm_closed
  dsimp only [LIAC0Instance.verForm]
  exact v0Cut1 (I.boardForm.substNum I.sVar I.stageBound) (v0w_ hcomp.1)
    (v0Cut1 _ (v0w_ hren) (v0Cut1 _ (v0w_ hcl)
      (v0Cut1 ((I.boardForm.substNum I.sVar I.stageBound).substStr 2 (strDefSubstNum I.termYMap I.sVar I.stageBound))
        (v0w_ (buildV0ExtTT (v0EnvOf [
          I.boardForm.substNum I.sVar I.stageBound,
          (I.boardForm.substNum I.sVar I.stageBound).substStr 2 I.termYMap,
          (I.boardForm.substNum I.sVar I.stageBound).substStr 2 (strDefSubstNum I.termYMap I.sVar I.stageBound)]) 3
          [.atom 0, .iff (.atom 1) (.atom 0), .iff (.atom 2) (.atom 1)] [.atom 2] rfl))
        (v0Cut1 _ (v0w_ hcomm.2) (v0w_ v0Or33)))))

/-! ## Section 3: Second-Order & First-Order Local-Improvement Theory Extensions & Upward Chain -/

/-- Selector for the three base local-improvement search axioms (`LMIN`, `LLI`, and 2D `LI`). -/
inductive LIPrincipleKind where
  | lmin
  | lli
  | li
  deriving DecidableEq, Repr

/-- Second-order Gentzen sequent calculus **`V⁰ + P` (`V0PlusLIProof k`)** for
`k ∈ {.lmin, .lli, .li}`: extends Cook–Nguyen `V⁰` (`ViProof 0`) with the multi-use totality
axiom schema for `LMIN`, `LLI`, or 2D `LI` and full structural / `Σ^B_1 ∪ Π^B_1` cut closure. -/
inductive V0PlusLIProof (k : LIPrincipleKind) :
    List (Nat × NumTerm) → List SOFormula → List SOFormula → Type where
  | ofV0 {L Γ Δ} : ViProof 0 L Γ Δ → V0PlusLIProof k L Γ Δ
  | lminAx {L Γ Δ} (hk : k = .lmin) (I : LMinAC0Instance) :
      V0PlusLIProof k L Γ (.exStr 1 I.stateLen (.s0 I.toLocalSearch.exactLenVer) :: Δ)
  | lliAx {L Γ Δ} (hk : k = .lli) (I : LLIAC0Instance) :
      V0PlusLIProof k L Γ (.exStr 1 I.stateLen (.s0 I.exactLenVer) :: Δ)
  | liAx {L Γ Δ} (hk : k = .li) (I : LIAC0Instance) :
      V0PlusLIProof k L Γ (I.totalitySO :: Δ)
  | weakLen {L Γ Δ} (p : Nat × NumTerm) : V0PlusLIProof k L Γ Δ → V0PlusLIProof k (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SOFormula) : V0PlusLIProof k L Γ Δ → V0PlusLIProof k L (φ :: Γ) Δ
  | weakR {L Γ Δ} (φ : SOFormula) : V0PlusLIProof k L Γ Δ → V0PlusLIProof k L Γ (φ :: Δ)
  | contrL {L Γ Δ} (φ : SOFormula) : V0PlusLIProof k L (φ :: φ :: Γ) Δ → V0PlusLIProof k L (φ :: Γ) Δ
  | contrR {L Γ Δ} (φ : SOFormula) : V0PlusLIProof k L Γ (φ :: φ :: Δ) → V0PlusLIProof k L Γ (φ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SOFormula) :
      V0PlusLIProof k L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0PlusLIProof k L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (φ ψ : SOFormula) :
      V0PlusLIProof k L Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0PlusLIProof k L Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cutSO {L Γ Δ} (φ : SOFormula) (hcut : IsSigmaOrPiB 1 φ = true) :
      V0PlusLIProof k L Γ (φ :: Δ) → V0PlusLIProof k L (φ :: Γ) Δ → V0PlusLIProof k L Γ Δ

private def viWeakLenList {i : Nat} : ∀ (L : List (Nat × NumTerm)) {Γ Δ : List SOFormula},
    ViProof i [] Γ Δ → ViProof i L Γ Δ
  | [], _, _, π => π
  | p :: L, _, _, π => .weakLen p (viWeakLenList L π)

/-- **Upward Containment `V⁰ + LMIN ⊆ V¹` (`v0PlusLMin_subseteq_v1`):**
Every `V⁰ + LMIN` derivation translates constructively into `V¹` (`ViProof 1`). -/
def v0PlusLMin_subseteq_v1 {L Γ Δ} (π : V0PlusLIProof .lmin L Γ Δ) : ViProof 1 L Γ Δ :=
  match π with
  | .ofV0 π => vi_embeds_in_v_mono (by omega) π
  | .lminAx _ I => viStruct (fun _ h => by cases h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viWeakLenList L (vi1_proves_lmin I))
  | .lliAx hk _ => nomatch hk
  | .liAx hk _ => nomatch hk
  | .weakLen p π => .weakLen p (v0PlusLMin_subseteq_v1 π)
  | .weakL φ π => .weakL φ (v0PlusLMin_subseteq_v1 π)
  | .weakR φ π => .weakR φ (v0PlusLMin_subseteq_v1 π)
  | .contrL φ π => .contrL φ (v0PlusLMin_subseteq_v1 π)
  | .contrR φ π => .contrR φ (v0PlusLMin_subseteq_v1 π)
  | .exchL φ ψ π => .exchL φ ψ (v0PlusLMin_subseteq_v1 π)
  | .exchR φ ψ π => .exchR φ ψ (v0PlusLMin_subseteq_v1 π)
  | .cutSO φ hc p₁ p₂ => .cut φ hc (v0PlusLMin_subseteq_v1 p₁) (v0PlusLMin_subseteq_v1 p₂)

/-- **Upward Containment `V⁰ + LLI ⊆ V¹` (`v0PlusLLI_subseteq_v1`):**
Every `V⁰ + LLI` derivation translates constructively into `V¹` (`ViProof 1`). -/
def v0PlusLLI_subseteq_v1 {L Γ Δ} (π : V0PlusLIProof .lli L Γ Δ) : ViProof 1 L Γ Δ :=
  match π with
  | .ofV0 π => vi_embeds_in_v_mono (by omega) π
  | .lminAx hk _ => nomatch hk
  | .lliAx _ I => viStruct (fun _ h => by cases h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viWeakLenList L (v1_proves_lli_exact I))
  | .liAx hk _ => nomatch hk
  | .weakLen p π => .weakLen p (v0PlusLLI_subseteq_v1 π)
  | .weakL φ π => .weakL φ (v0PlusLLI_subseteq_v1 π)
  | .weakR φ π => .weakR φ (v0PlusLLI_subseteq_v1 π)
  | .contrL φ π => .contrL φ (v0PlusLLI_subseteq_v1 π)
  | .contrR φ π => .contrR φ (v0PlusLLI_subseteq_v1 π)
  | .exchL φ ψ π => .exchL φ ψ (v0PlusLLI_subseteq_v1 π)
  | .exchR φ ψ π => .exchR φ ψ (v0PlusLLI_subseteq_v1 π)
  | .cutSO φ hc p₁ p₂ => .cut φ hc (v0PlusLLI_subseteq_v1 p₁) (v0PlusLLI_subseteq_v1 p₂)

/-- **Upward Containment `V⁰ + LI ⊆ V²` (`v0PlusLI_subseteq_v2`):**
Every `V⁰ + LI` derivation translates constructively into `V²` (`ViProof 2`). -/
def v0PlusLI_subseteq_v2 {L Γ Δ} (π : V0PlusLIProof .li L Γ Δ) : ViProof 2 L Γ Δ :=
  match π with
  | .ofV0 π => vi_embeds_in_v_mono (by omega) π
  | .lminAx hk _ => nomatch hk
  | .lliAx hk _ => nomatch hk
  | .liAx _ I => viStruct (fun _ h => by cases h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viWeakLenList L (v2_proves_li_exact I))
  | .weakLen p π => .weakLen p (v0PlusLI_subseteq_v2 π)
  | .weakL φ π => .weakL φ (v0PlusLI_subseteq_v2 π)
  | .weakR φ π => .weakR φ (v0PlusLI_subseteq_v2 π)
  | .contrL φ π => .contrL φ (v0PlusLI_subseteq_v2 π)
  | .contrR φ π => .contrR φ (v0PlusLI_subseteq_v2 π)
  | .exchL φ ψ π => .exchL φ ψ (v0PlusLI_subseteq_v2 π)
  | .exchR φ ψ π => .exchR φ ψ (v0PlusLI_subseteq_v2 π)
  | .cutSO φ hc p₁ p₂ =>
      .cut φ (isSigmaOrPiB_mono (by omega) hc) (v0PlusLI_subseteq_v2 p₁) (v0PlusLI_subseteq_v2 p₂)

/-- Standard-model soundness of `V0PlusLIProof k` in `(ℕ, Word)` for all `k ∈ {.lmin, .lli, .li}`. -/
theorem v0PlusLI_sound {k : LIPrincipleKind} {L Γ Δ} (π : V0PlusLIProof k L Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) : satSOSequent ρ σ L Γ Δ := by
  cases k with
  | lmin => exact viProof_sound (v0PlusLMin_subseteq_v1 π) ρ σ
  | lli => exact viProof_sound (v0PlusLLI_subseteq_v1 π) ρ σ
  | li => exact viProof_sound (v0PlusLI_subseteq_v2 π) ρ σ

/-- First-order Gentzen sequent calculus **`PV₁ + P` (`PV1PlusLIProof k`)** for
`k ∈ {.lmin, .lli, .li}`: extends `PV₁` (`LKBProof .pind 1 0`) with the multi-use totality
axiom schema under arbitrary `PV₁` parameter substitutions and full `Σ₁ᵇ` cut/logical closure. -/
inductive PV1PlusLIProof (k : LIPrincipleKind) :
    ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | pv1Base {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      LKBProof .pind 1 0 Γ Δ → PV1PlusLIProof k Γ Δ
  | lminAx {ic ctx : Nat} {Γ Δ : List (BussForm ctx)} (hk : k = .lmin)
      (I : PV1LMinInstance ic) (σ : Fin ic → PV1Term false ctx) :
      I.totalityBussForm.subst σ ∈ Δ → PV1PlusLIProof k Γ Δ
  | lliAx {ic ctx : Nat} {Γ Δ : List (BussForm ctx)} (hk : k = .lli)
      (I : PV1LLIInstance ic) (σ : Fin ic → PV1Term false ctx) :
      I.totalityBussForm.subst σ ∈ Δ → PV1PlusLIProof k Γ Δ
  | liAx {ic ctx : Nat} {Γ Δ : List (BussForm ctx)} (hk : k = .li)
      (I : PV1LIInstance ic) (σ : Fin ic → PV1Term false ctx) :
      I.totalityBussForm.subst σ ∈ Δ → PV1PlusLIProof k Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → AllSigmaKb 1 Δ₁ →
      PV1PlusLIProof k Γ₁ Δ₁ → PV1PlusLIProof k Γ₂ Δ₂
  | cutSigma1b {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigmaKb 1 A = true → PV1PlusLIProof k Γ (A :: Δ) → PV1PlusLIProof k (A :: Γ) Δ →
      PV1PlusLIProof k Γ Δ
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusLIProof k (φ :: ψ :: Γ) Δ → PV1PlusLIProof k (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigmaKb 1 Δ → PV1PlusLIProof k Γ (φ :: Δ) → PV1PlusLIProof k Γ (ψ :: Δ) →
      PV1PlusLIProof k Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigmaKb 1 φ = true → IsSigmaKb 1 ψ = true →
      PV1PlusLIProof k (φ :: Γ) Δ → PV1PlusLIProof k (ψ :: Γ) Δ →
      PV1PlusLIProof k (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusLIProof k Γ (φ :: ψ :: Δ) → PV1PlusLIProof k Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true → PV1PlusLIProof k Γ (φ :: Δ) → PV1PlusLIProof k (ψ :: Γ) Δ →
      PV1PlusLIProof k (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true → PV1PlusLIProof k (φ :: Γ) (ψ :: Δ) →
      PV1PlusLIProof k Γ (.impl φ ψ :: Δ)
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)} :
      PV1PlusLIProof k (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) → PV1PlusLIProof k (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
      (u : PV1Term false ctx) :
      AllSigmaKb 1 Δ → PV1PlusLIProof k Γ (.le u t :: Δ) →
      PV1PlusLIProof k Γ (φ.subst (substOne u) :: Δ) → PV1PlusLIProof k Γ (.exB t φ :: Δ)
  | pindSigma0b {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma0b φ = true → AllSigmaKb 1 Δ →
      PV1PlusLIProof k Γ (φ.subst (substOne zeroTerm) :: Δ) →
      PV1PlusLIProof k (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) → PV1PlusLIProof k Γ (φ.subst (substOne t) :: Δ)

/-- Every `PV₁ + LMIN` derivation embeds into `T¹₂` (`Ti2Proof 1`). -/
theorem pv1PlusLMin_to_t12 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIProof .lmin Γ Δ) : Ti2Proof 1 Γ Δ := by
  induction π with
  | pv1Base h => exact si2_to_ti2 (lkb_mono (by omega) (by omega) h)
  | lminAx _ I σ hmem =>
      have htot := lkb_subst (t12_proves_lmin I) σ
      have h1 : IsSigmaKb 1 (I.totalityBussForm.subst σ) = true := by
        rw [isSigmaKb_subst, isSigmaKb_one]; exact I.isSigma1b_totalityBussForm
      exact .weaken (fun _ h => by cases h)
        (fun _ h => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; exact h ▸ hmem)
        (allSigmaKb_cons h1 (allSigmaKb_nil 1 _)) htot
  | lliAx hk _ _ _ => cases hk
  | liAx hk _ _ _ => cases hk
  | weaken hG hD hΔ _ ih => exact .weaken hG hD hΔ ih
  | cutSigma1b A hA _ _ ih₁ ih₂ => exact .cut A hA ih₁ ih₂
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih₁ ih₂ => exact .conjR hΔ ih₁ ih₂
  | disjL h₁ h₂ _ _ ih₁ ih₂ => exact .disjL h₁ h₂ ih₁ ih₂
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih₁ ih₂ => exact .implL (isLowerKb_of_isSigma0b 1 h0) ih₁ ih₂
  | implR h0 _ ih => exact .implR (isLowerKb_of_isSigma0b 1 h0) ih
  | exBL _ ih => exact .exBL (by omega) ih
  | exBR u hΔ _ _ ih₁ ih₂ => exact .exBR u (by omega) hΔ ih₁ ih₂
  | pindSigma0b φ t h0 hΔ _ _ ih₀ ihstep =>
      exact ti2_pind_derived φ t (isSigmaKb_of_isSigma0b 1 h0) hΔ ih₀ ihstep

/-- Every `PV₁ + LLI` derivation embeds into `T¹₂` (`Ti2Proof 1`). -/
theorem pv1PlusLLI_to_t12 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIProof .lli Γ Δ) : Ti2Proof 1 Γ Δ := by
  induction π with
  | pv1Base h => exact si2_to_ti2 (lkb_mono (by omega) (by omega) h)
  | lminAx hk _ _ _ => cases hk
  | lliAx _ I σ hmem =>
      have htot := lkb_subst (t12_proves_lli I) σ
      have h1 : IsSigmaKb 1 (I.totalityBussForm.subst σ) = true := by
        rw [isSigmaKb_subst, isSigmaKb_one]; exact I.isSigma1b_totalityBussForm
      exact .weaken (fun _ h => by cases h)
        (fun _ h => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; exact h ▸ hmem)
        (allSigmaKb_cons h1 (allSigmaKb_nil 1 _)) htot
  | liAx hk _ _ _ => cases hk
  | weaken hG hD hΔ _ ih => exact .weaken hG hD hΔ ih
  | cutSigma1b A hA _ _ ih₁ ih₂ => exact .cut A hA ih₁ ih₂
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih₁ ih₂ => exact .conjR hΔ ih₁ ih₂
  | disjL h₁ h₂ _ _ ih₁ ih₂ => exact .disjL h₁ h₂ ih₁ ih₂
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih₁ ih₂ => exact .implL (isLowerKb_of_isSigma0b 1 h0) ih₁ ih₂
  | implR h0 _ ih => exact .implR (isLowerKb_of_isSigma0b 1 h0) ih
  | exBL _ ih => exact .exBL (by omega) ih
  | exBR u hΔ _ _ ih₁ ih₂ => exact .exBR u (by omega) hΔ ih₁ ih₂
  | pindSigma0b φ t h0 hΔ _ _ ih₀ ihstep =>
      exact ti2_pind_derived φ t (isSigmaKb_of_isSigma0b 1 h0) hΔ ih₀ ihstep

/-- Every `PV₁ + LI` derivation embeds into `T²₂` (`Ti2Proof 2`). -/
theorem pv1PlusLI_to_t22 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIProof .li Γ Δ) : Ti2Proof 2 Γ Δ := by
  induction π with
  | pv1Base h => exact si2_to_ti2 (lkb_mono (by omega) (by omega) h)
  | lminAx hk _ _ _ => cases hk
  | lliAx hk _ _ _ => cases hk
  | liAx _ I σ hmem =>
      have htot := lkb_subst (t22_proves_li I) σ
      have h2 : IsSigmaKb 2 (I.totalityBussForm.subst σ) = true := by
        rw [isSigmaKb_subst]; exact isSigmaKb_succ (by rw [isSigmaKb_one]; exact I.isSigma1b_totalityBussForm)
      exact .weaken (fun _ h => by cases h)
        (fun _ h => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; exact h ▸ hmem)
        (allSigmaKb_cons h2 (allSigmaKb_nil 2 _)) htot
  | weaken hG hD hΔ _ ih => exact .weaken hG hD (allSigmaKb_mono (by omega) hΔ) ih
  | cutSigma1b A hA _ _ ih₁ ih₂ => exact .cut A (isSigmaKb_succ hA) ih₁ ih₂
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih₁ ih₂ => exact .conjR (allSigmaKb_mono (by omega) hΔ) ih₁ ih₂
  | disjL h₁ h₂ _ _ ih₁ ih₂ => exact .disjL (isSigmaKb_succ h₁) (isSigmaKb_succ h₂) ih₁ ih₂
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih₁ ih₂ => exact .implL (isLowerKb_of_isSigma0b 2 h0) ih₁ ih₂
  | implR h0 _ ih => exact .implR (isLowerKb_of_isSigma0b 2 h0) ih
  | exBL _ ih => exact .exBL (by omega) ih
  | exBR u hΔ _ _ ih₁ ih₂ => exact .exBR u (by omega) (allSigmaKb_mono (by omega) hΔ) ih₁ ih₂
  | pindSigma0b φ t h0 hΔ _ _ ih₀ ihstep =>
      exact ti2_pind_derived φ t (isSigmaKb_of_isSigma0b 2 h0) (allSigmaKb_mono (by omega) hΔ) ih₀ ihstep

/-- Every `PV₁ + LI` derivation embeds into `S³₂` (`Si2Proof 3`) via `T²₂ ⊆ S³₂`. -/
theorem pv1PlusLI_to_s32 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIProof .li Γ Δ) : Si2Proof 3 Γ Δ :=
  ti2_to_si2_succ (pv1PlusLI_to_t22 π)

/-- Standard-model soundness of `PV1PlusLIProof k` in `Nat` for all `k ∈ {.lmin, .lli, .li}`. -/
theorem pv1PlusLI_sound {k : LIPrincipleKind} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIProof k Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat ρ Γ) : AnySat ρ Δ := by
  cases k with
  | lmin => exact lkb_sound (pv1PlusLMin_to_t12 π) ρ hΓ
  | lli => exact lkb_sound (pv1PlusLLI_to_t12 π) ρ hΓ
  | li => exact lkb_sound (pv1PlusLI_to_t22 π) ρ hΓ

end PNP.BeckmannBussLocalImprovement
