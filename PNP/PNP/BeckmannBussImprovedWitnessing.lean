/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannBussSecondOrderLIK
import PNP.SkelleyThapenGIHierarchyBounds
import PNP.ViHierarchyWitnessing

/-!
# Improved Witnessing, All-`k` `LI_k` Provability, and Black-Box Hierarchy for Local Improvement

This module formalizes Beckmann & Buss's (*ACM Trans. Comput. Logic* 15(1):2, 2014,
`doi:10.1145/2559950`) witnessing extraction theorems, the arbitrary-dimension first-order `LI_k`
provability hierarchy (`T^k_2`/`S^{k+1}_2`), and the black-box relativized strict hierarchy
`∀ k ≥ 1, LI_k^O ⊊ LI_{k+1}^O ⊊ PSPACE^O` (after Skelley & Thapen, *Proc. London Math. Soc.*
103(1):106–138, 2011):

1. **Section 1 — All-`k` First-Order `T^k_2` / `S^{k+1}_2` Provability of `LI_k`:**
   - Syntactically encodes `PV1LIKInstance k` totality in `BussForm` (`totalityBussForm`) and
     proves `tk2_proves_liK` (`∀ k ≥ 1, T^k_2 ⊢ LI_k`), `sk12_proves_liK` (`S^{k+1}_2 ⊢ LI_k`),
     and `pv1PlusLIK_to_tk2` (`PV₁ + LI_k ⊆ T^k_2 ⊆ S^{k+1}_2`).
2. **Section 2 — First-Order Beckmann–Buss Witnessing (`T¹₂ ↔ PV₁ + LLI`, `T²₂ ↔ PV₁ + LI`,
   `CPLS ≡_m LI ≡_m PLI ≡_m GI_2`):**
   - Proves `t12_sigma1b_witnessed_by_lmin`, `t12_sigma1b_witnessed_by_lli`,
     `t12_search_manyOneReduces_to_lli`, and `t12_iff_pv1_plus_lli_sigma1b`.
   - Proves `t22_sigma1b_witnessed_by_li`, `t22_sigma0b_manyOneReduces_to_li`,
     `t22_sigma0b_manyOneReduces_to_pli`, the converse syntactic reduction `li_reduces_to_cpls`
     (directly from `t22_proves_li` via `ti2_sequent_witnessing_seqCpls` and `seqCplsToUnlevelled`),
     exact equivalences `li_equiv_cpls` and `gi2_equiv_cpls` (completing
     `CPLS ≡_m LI ≡_m PLI ≡_m GI_2`), and the full bidirectional characterization
     `t22_iff_pv1_plus_li_sigma1b`.
3. **Section 3 — Second-Order Local-Improvement Strategy Witnessing & Multi-Cut `V^k` Bridge:**
   - Formalizes `BBV1IndSpec` (explicit `V⁰`-backed single `Σ^B_1`-IND derivation with side
     `Σ^B_1` target) and `bb_v1_ind_witnessed_by_lliAC0`, compiling directly into an
     `LLIAC0Instance` together with a constructive `AC0ManyOneReduces` witness-recovery map.
   - Formalizes `BBV2IndSpec` (explicit `V⁰`-backed single `Σ^B_2`-IND derivation with side
     `Σ^B_1` target) and `bb_v2_ind_witnessed_by_liAC0`, compiling directly into an
     `LIAC0Instance` together with a constructive `AC0ManyOneReduces` witness-recovery map.
   - Connects arbitrary multi-cut `ViProof k` derivations (`k ≥ 1`) to `InBM_FP_SigmaP (k - 1)`
     witnessing (`vk_multicut_sigmaB_witnessing`) alongside `V⁰ + LI_k ⊆ V^k`.
4. **Section 4 — Black-Box Relativized Strict Hierarchy (`∀ k ≥ 1, LI_k^O ⊊ LI_{k+1}^O ⊊ PSPACE^O`):**
   - Transfers the Skelley–Thapen oracle separations across `LI_k ≡_m GI_k` to obtain
     `li1_strictly_below_li2_oracle`, `liK_strictly_below_succ_oracle`,
     `liK_exponential_query_separation`, and `liK_strictly_below_pspace_oracle`.

## Scope Note

In Section 2, first-order `T¹₂` and `T²₂` witnessing covers arbitrary multi-cut proofs in
`T12Proof` and `Ti2Proof 2`, yielding unconditional `PV₁` reductions to `LMIN`/`LLI` and
`LI`/`PLI`/`CPLS`. In Section 3, direct second-order `AC⁰` local-improvement compilation
(`bb_v1_ind_witnessed_by_lliAC0`, `bb_v2_ind_witnessed_by_liAC0`) covers explicit `V⁰`-backed
single-induction `Σ^B_1`-IND and `Σ^B_2`-IND derivations (`BBV1IndSpec`, `BBV2IndSpec`), while
arbitrary multi-cut second-order `ViProof k` derivations (`k ≥ 1`) are witnessed unconditionally
in `InBM_FP_SigmaP (k - 1)` via `ViHierarchyWitnessing.vi_sigmaB_i_witnessing`.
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
open PNP.Sigma2bNormalForm (s2CexBool)
open PNP.SeqCPLSQuantifiers (s2CexBool_sigma1b_zero_false_implies_sat)
open PNP.T22WitnessingCPLS
open PNP.GameInductionAndKTurnSearchCore
open PNP.SkelleyThapenGIHierarchyBounds
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.KNTSecondOrder
open PNP.SecondOrderPHHierarchy (SOFormula IsSigmaB IsPiB IsSigmaOrPiB AllSigmaOrPiB
  ViProof VFullProof satSO satSOLenCtx satSOSequent viProof_sound v1_embeds_in_v1_calc
  v0_embeds_in_vi vi_embeds_in_v_mono isSigmaB_mono isSigmaOrPiB_mono allSigmaOrPiB_mono
  isPiB_to_isSigmaB_succ isSigmaB_to_isPiB_succ
  viStruct viStructL viStructR viCut1 viV0Ext viRewriteR viRewriteL v0Ext_freshen_iff
  v0Ext_substStr_extCong vi_sigmaB_i_witnessing InBM_FP_SigmaP numEnvOf strEnvOf)

/-! ## Section 1: All-`k` First-Order `T^k_2` / `S^{k+1}_2` Provability of `LI_k` -/

private theorem pv1Term_rename_zeroTerm' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (zeroTerm (b := false) (ctx := c₁)).rename r = zeroTerm := by
  simp only [zeroTerm, PV1Term.rename]; congr 1; funext j; exact Fin.elim0 j

private theorem pv1Term_subst_zeroTerm' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm (b := false) (ctx := c₁)).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst]; congr 1; funext j; exact Fin.elim0 j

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

private theorem pv1Term_subst_minTerm' {c₁ c₂ : Nat} (t₁ t₂ : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (minTerm t₁ t₂).subst σ = minTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [minTerm, condTerm, PV1Term.subst]
  congr 1; funext j; fin_cases j
  · simp only [vec3, ↓reduceIte, PV1Term.subst]
    congr 1; funext k; fin_cases k <;> rfl
  · rfl
  · rfl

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

/-! ### All-`k` First-Order `T^k_2` / `S^{k+1}_2` Provability of `LI_k` -/

private theorem lkb_zeroLe {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) (b : PV1Term false ctx) :
    LKBProof mode fLvl indLvl Γ (.le zeroTerm b :: Δ) :=
  lkb_eqSubst_le_right hΔ zeroTerm (addTerm zeroTerm b) b
    (.arithAx (.addZeroLeft b) List.mem_cons_self)
    (.arithAx (.addLeLeft zeroTerm b) List.mem_cons_self)

private theorem lkb_rename' {mode : IndMode} {fLvl indLvl c₁ c₂ : Nat}
    {Γ Δ : List (BussForm c₁)} (r : Fin c₁ → Fin c₂)
    (h : LKBProof mode fLvl indLvl Γ Δ) :
    LKBProof mode fLvl indLvl (Γ.map (·.rename r)) (Δ.map (·.rename r)) := by
  have h1 := lkb_subst h (fun i => PV1Term.var (r i))
  have hm : ∀ L : List (BussForm c₁),
      L.map (·.subst (fun i => PV1Term.var (r i))) = L.map (·.rename r) := fun L => by
    refine List.map_congr_left fun φ _ => bussForm_subst_var_pub r φ
  rw [hm Γ, hm Δ] at h1
  exact h1

private theorem pv1Term_subst_rename_lift' {c₁ c₂ : Nat} (t : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (t.rename Fin.succ).subst (liftSubst σ) = (t.subst σ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub]
  have h1 : liftSubst σ ∘ Fin.succ = (fun i => (σ i).rename Fin.succ) := rfl
  rw [h1, ← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
  congr 1; funext i; exact (pv1Term_subst_var_pub Fin.succ (σ i)).symm

private theorem packMovesTerm_subst {k c₁ c₂ : Nat}
    (ts : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (packMovesTerm ts).subst σ = packMovesTerm (fun j => (ts j).subst σ) := by
  induction k with
  | zero => exact pv1Term_subst_zeroTerm' σ
  | succ k ih =>
      simp only [packMovesTerm]
      rw [show (pairTerm (ts 0) (packMovesTerm (fun j => ts j.succ))).subst σ =
            pairTerm ((ts 0).subst σ) ((packMovesTerm (fun j => ts j.succ)).subst σ) from by
          simp only [pairTerm, PV1Term.subst]; congr 1; funext j; fin_cases j <;> rfl]
      rw [ih (fun j => ts j.succ)]

private theorem packMovesTerm_rename {k c₁ c₂ : Nat}
    (ts : Fin k → PV1Term false c₁) (r : Fin c₁ → Fin c₂) :
    (packMovesTerm ts).rename r = packMovesTerm (fun j => (ts j).rename r) := by
  rw [← pv1Term_subst_var_pub (r := r), packMovesTerm_subst]
  congr 1; funext j; exact pv1Term_subst_var_pub r _

/-- Pad a partial move prefix `acc : Fin r → PV1Term false c` to length `k` with zeros and pack. -/
def liKPadPrefix (k : Nat) {r c : Nat} (acc : Fin r → PV1Term false c) : PV1Term false c :=
  packMovesTerm (fun j : Fin k => if hj : j.1 < r then acc ⟨j.1, hj⟩ else zeroTerm)

private theorem liKPadPrefix_subst (k : Nat) {r c₁ c₂ : Nat}
    (acc : Fin r → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (liKPadPrefix k acc).subst σ = liKPadPrefix k (fun j => (acc j).subst σ) := by
  dsimp only [liKPadPrefix]; rw [packMovesTerm_subst]
  congr 1; funext j; split <;> [rfl; exact pv1Term_subst_zeroTerm' σ]

private theorem liKPadPrefix_rename (k : Nat) {r c₁ c₂ : Nat}
    (acc : Fin r → PV1Term false c₁) (ren : Fin c₁ → Fin c₂) :
    (liKPadPrefix k acc).rename ren = liKPadPrefix k (fun j => (acc j).rename ren) := by
  dsimp only [liKPadPrefix]; rw [packMovesTerm_rename]
  congr 1; funext j; split <;> [rfl; exact pv1Term_rename_zeroTerm' ren]

/-- Feasibility-capped initial strategy term at coordinate `r` under `pMap` and prefix `u`. -/
def PV1LIKInstance.initStratAt {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (r : Fin k) (u : PV1Term false c) : PV1Term false c :=
  (I.toPV1GIK.rootWhite r).subst (Fin.cases u pMap)

/-- Feasibility-capped step strategy term at coordinate `r` under `pMap`, stage `i`, prefix `u`. -/
def PV1LIKInstance.stepStratAt {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c) (r : Fin k)
    (u : PV1Term false c) : PV1Term false c :=
  (I.toPV1GIK.stepRed r).subst (Fin.cases u (Fin.cases iT pMap))

/-- Feasibility-capped terminal strategy term at coordinate `r` under `pMap` and prefix `u`. -/
def PV1LIKInstance.termStratAt {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (r : Fin k) (u : PV1Term false c) : PV1Term false c :=
  (I.toPV1GIK.termBlack r).subst (Fin.cases u pMap)

/-- Atomic `Σ₀ᵇ` board validity formula `boardPred(packMoves acc, i, ρ) = 1`. -/
def PV1LIKInstance.boardAt {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (acc : Fin k → PV1Term false c) : BussForm c :=
  .eq (I.boardPred.subst (Fin.cases (packMovesTerm acc) (Fin.cases iT pMap))) oneTerm

private theorem lik_initStratAt_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (r : Fin k) (u : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.initStratAt pMap r u).subst σ =
      I.initStratAt (fun j => (pMap j).subst σ) r (u.subst σ) := by
  simp only [PV1LIKInstance.initStratAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem lik_initStratAt_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (r : Fin k) (u : PV1Term false c₁)
    (ren : Fin c₁ → Fin c₂) :
    (I.initStratAt pMap r u).rename ren =
      I.initStratAt (fun j => (pMap j).rename ren) r (u.rename ren) := by
  rw [← pv1Term_subst_var_pub (r := ren), lik_initStratAt_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _

private theorem lik_stepStratAt_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁) (r : Fin k)
    (u : PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepStratAt pMap iT r u).subst σ =
      I.stepStratAt (fun j => (pMap j).subst σ) (iT.subst σ) r (u.subst σ) := by
  simp only [PV1LIKInstance.stepStratAt, pv1Term_subst_subst_pub]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem lik_stepStratAt_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁) (r : Fin k)
    (u : PV1Term false c₁) (ren : Fin c₁ → Fin c₂) :
    (I.stepStratAt pMap iT r u).rename ren =
      I.stepStratAt (fun j => (pMap j).rename ren) (iT.rename ren) r (u.rename ren) := by
  rw [← pv1Term_subst_var_pub (r := ren), lik_stepStratAt_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _

private theorem lik_termStratAt_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (r : Fin k) (u : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.termStratAt pMap r u).subst σ =
      I.termStratAt (fun j => (pMap j).subst σ) r (u.subst σ) := by
  simp only [PV1LIKInstance.termStratAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem lik_termStratAt_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (r : Fin k) (u : PV1Term false c₁)
    (ren : Fin c₁ → Fin c₂) :
    (I.termStratAt pMap r u).rename ren =
      I.termStratAt (fun j => (pMap j).rename ren) r (u.rename ren) := by
  rw [← pv1Term_subst_var_pub (r := ren), lik_termStratAt_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _

private theorem lik_boardAt_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (acc : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.boardAt pMap iT acc).subst σ =
      I.boardAt (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (acc j).subst σ) := by
  simp only [PV1LIKInstance.boardAt, BussForm.subst, pv1Term_subst_oneTerm',
    pv1Term_subst_subst_pub]
  congr 1; congr 1; funext j
  cases j using Fin.cases with
  | zero => exact packMovesTerm_subst acc σ
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem lik_boardAt_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (acc : Fin k → PV1Term false c₁) (ren : Fin c₁ → Fin c₂) :
    (I.boardAt pMap iT acc).rename ren =
      I.boardAt (fun j => (pMap j).rename ren) (iT.rename ren) (fun j => (acc j).rename ren) := by
  rw [← bussForm_subst_var_pub (r := ren), lik_boardAt_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _
  · funext j; exact pv1Term_subst_var_pub ren _

/-- Prefix-recursive initial play vector of length `t ≤ k`: even rounds play `initStratAt`
against the preceding vector; odd rounds copy from the counter-move vector `m`. -/
def liKInitPlayVec {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (m : Fin k → PV1Term false c) :
    (t : Nat) → (t ≤ k) → (Fin t → PV1Term false c)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := liKInitPlayVec I pMap m t (Nat.le_of_succ_le ht)
      let r : Fin k := ⟨t, ht⟩
      let mv := if t % 2 = 0 then I.initStratAt pMap r (liKPadPrefix k prev) else m r
      fun j => if hj : j.1 < t then prev ⟨j.1, hj⟩ else mv

/-- Prefix-recursive terminal play vector of length `t ≤ k`: even rounds copy from `m`;
odd rounds play `termStratAt` against the preceding vector. -/
def liKTermPlayVec {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (m : Fin k → PV1Term false c) :
    (t : Nat) → (t ≤ k) → (Fin t → PV1Term false c)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := liKTermPlayVec I pMap m t (Nat.le_of_succ_le ht)
      let r : Fin k := ⟨t, ht⟩
      let mv := if t % 2 = 0 then m r else I.termStratAt pMap r (liKPadPrefix k prev)
      fun j => if hj : j.1 < t then prev ⟨j.1, hj⟩ else mv

/-- Stage-`i` (top) play vector induced by master move vector `m : Fin k → PV1Term false c`. -/
def liKTopPlayVec {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (m : Fin k → PV1Term false c) : Fin k → PV1Term false c :=
  fun r =>
    if r.1 % 2 = 0 then m r
    else I.stepStratAt pMap iT r
      (liKPadPrefix k (fun j : Fin (r.1 + 1) => m ⟨j.1, by omega⟩))

/-- Stage-`i+1` (bottom) play vector induced by master move vector `m : Fin k → PV1Term false c`. -/
def liKBotPlayVec {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (m : Fin k → PV1Term false c) : Fin k → PV1Term false c :=
  fun r =>
    if r.1 % 2 = 0 then
      I.stepStratAt pMap iT r
        (liKPadPrefix k (fun j : Fin (r.1 + 1) => m ⟨j.1, by omega⟩))
    else m r

private theorem liKInitPlayVec_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (m : Fin k → PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    ∀ (t : Nat) (ht : t ≤ k) (j : Fin t),
      (liKInitPlayVec I pMap m t ht j).subst σ =
        liKInitPlayVec I (fun q => (pMap q).subst σ) (fun q => (m q).subst σ) t ht j
  | 0, _, j => Fin.elim0 j
  | t + 1, ht, j => by
      dsimp only [liKInitPlayVec]
      split
      · exact liKInitPlayVec_subst I pMap m σ t (Nat.le_of_succ_le ht) _
      · split
        · rw [lik_initStratAt_subst, liKPadPrefix_subst]
          congr 2; funext q; exact liKInitPlayVec_subst I pMap m σ t (Nat.le_of_succ_le ht) q
        · rfl

private theorem liKInitPlayVec_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (m : Fin k → PV1Term false c₁)
    (ren : Fin c₁ → Fin c₂) (t : Nat) (ht : t ≤ k) (j : Fin t) :
    (liKInitPlayVec I pMap m t ht j).rename ren =
      liKInitPlayVec I (fun q => (pMap q).rename ren) (fun q => (m q).rename ren) t ht j := by
  rw [← pv1Term_subst_var_pub (r := ren), liKInitPlayVec_subst]
  congr 1
  · funext q; exact pv1Term_subst_var_pub ren _
  · funext q; exact pv1Term_subst_var_pub ren _

private theorem liKTermPlayVec_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (m : Fin k → PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    ∀ (t : Nat) (ht : t ≤ k) (j : Fin t),
      (liKTermPlayVec I pMap m t ht j).subst σ =
        liKTermPlayVec I (fun q => (pMap q).subst σ) (fun q => (m q).subst σ) t ht j
  | 0, _, j => Fin.elim0 j
  | t + 1, ht, j => by
      dsimp only [liKTermPlayVec]
      split
      · exact liKTermPlayVec_subst I pMap m σ t (Nat.le_of_succ_le ht) _
      · split
        · rfl
        · rw [lik_termStratAt_subst, liKPadPrefix_subst]
          congr 2; funext q; exact liKTermPlayVec_subst I pMap m σ t (Nat.le_of_succ_le ht) q

private theorem liKTermPlayVec_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (m : Fin k → PV1Term false c₁)
    (ren : Fin c₁ → Fin c₂) (t : Nat) (ht : t ≤ k) (j : Fin t) :
    (liKTermPlayVec I pMap m t ht j).rename ren =
      liKTermPlayVec I (fun q => (pMap q).rename ren) (fun q => (m q).rename ren) t ht j := by
  rw [← pv1Term_subst_var_pub (r := ren), liKTermPlayVec_subst]
  congr 1
  · funext q; exact pv1Term_subst_var_pub ren _
  · funext q; exact pv1Term_subst_var_pub ren _

private theorem liKTopPlayVec_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) (r : Fin k) :
    (liKTopPlayVec I pMap iT m r).subst σ =
      liKTopPlayVec I (fun q => (pMap q).subst σ) (iT.subst σ) (fun q => (m q).subst σ) r := by
  dsimp only [liKTopPlayVec]
  split
  · rfl
  · rw [lik_stepStratAt_subst, liKPadPrefix_subst]

private theorem liKTopPlayVec_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (ren : Fin c₁ → Fin c₂) (r : Fin k) :
    (liKTopPlayVec I pMap iT m r).rename ren =
      liKTopPlayVec I (fun q => (pMap q).rename ren) (iT.rename ren) (fun q => (m q).rename ren) r := by
  dsimp only [liKTopPlayVec]
  split
  · rfl
  · rw [lik_stepStratAt_rename, liKPadPrefix_rename]

private theorem liKBotPlayVec_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) (r : Fin k) :
    (liKBotPlayVec I pMap iT m r).subst σ =
      liKBotPlayVec I (fun q => (pMap q).subst σ) (iT.subst σ) (fun q => (m q).subst σ) r := by
  dsimp only [liKBotPlayVec]
  split
  · rw [lik_stepStratAt_subst, liKPadPrefix_subst]
  · rfl

private theorem liKBotPlayVec_rename {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (ren : Fin c₁ → Fin c₂) (r : Fin k) :
    (liKBotPlayVec I pMap iT m r).rename ren =
      liKBotPlayVec I (fun q => (pMap q).rename ren) (iT.rename ren) (fun q => (m q).rename ren) r := by
  dsimp only [liKBotPlayVec]
  split
  · rw [lik_stepStratAt_rename, liKPadPrefix_rename]
  · rfl

/-- Parametric `m`-fold existential move-binder (`m + r = k`) accumulating `acc : Fin r → PV1Term false c`
and evaluating a substitution-natural matrix `mat` at `m = 0`. -/
def exBMovesAux {k ctx : Nat}
    (mat : {c' : Nat} → (Fin ctx → PV1Term false c') → PV1Term false c' →
      (Fin k → PV1Term false c') → BussForm c') :
    (m r : Nat) → (h : m + r = k) → {c : Nat} →
    (Fin ctx → PV1Term false c) → PV1Term false c → PV1Term false c →
    (Fin r → PV1Term false c) → BussForm c
  | 0, _, h, _, pMap, iT, _, acc =>
      mat pMap iT (fun j : Fin k => acc ⟨j.1, by omega⟩)
  | m + 1, r, h, _, pMap, iT, bT, acc =>
      .exB bT (exBMovesAux mat m (r + 1) (by omega)
        (fun j => (pMap j).rename Fin.succ) (iT.rename Fin.succ) (bT.rename Fin.succ)
        (fun j : Fin (r + 1) =>
          if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0))

private theorem exBMovesAux_isSigma1b {k ctx : Nat}
    (mat : {c' : Nat} → (Fin ctx → PV1Term false c') → PV1Term false c' →
      (Fin k → PV1Term false c') → BussForm c')
    (hmat0 : ∀ {c' : Nat} (pMap : Fin ctx → PV1Term false c') (iT : PV1Term false c')
      (acc : Fin k → PV1Term false c'), IsSigma0b (mat pMap iT acc) = true) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat}
      (pMap : Fin ctx → PV1Term false c) (iT bT : PV1Term false c)
      (acc : Fin r → PV1Term false c),
      IsSigmaKb 1 (exBMovesAux mat m r h pMap iT bT acc) = true
  | 0, _, _, _, pMap, iT, _, acc => isSigmaKb_of_isSigma0b 1 (hmat0 pMap iT _)
  | m + 1, r, h, _, pMap, iT, bT, acc => by
      dsimp only [exBMovesAux]; rw [isSigmaKb_exB_succ_eq]
      exact exBMovesAux_isSigma1b mat hmat0 m (r + 1) (by omega) _ _ _ _

private theorem exBMovesAux_subst {k ctx : Nat}
    (mat : {c' : Nat} → (Fin ctx → PV1Term false c') → PV1Term false c' →
      (Fin k → PV1Term false c') → BussForm c')
    (hmatS : ∀ {c₁ c₂ : Nat} (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
      (acc : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂),
      (mat pMap iT acc).subst σ =
        mat (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (acc j).subst σ)) :
    ∀ (m r : Nat) (h : m + r = k) {c₁ c₂ : Nat}
      (pMap : Fin ctx → PV1Term false c₁) (iT bT : PV1Term false c₁)
      (acc : Fin r → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂),
      (exBMovesAux mat m r h pMap iT bT acc).subst σ =
        exBMovesAux mat m r h (fun j => (pMap j).subst σ) (iT.subst σ) (bT.subst σ)
          (fun j => (acc j).subst σ)
  | 0, _, _, _, _, pMap, iT, _, acc, σ => hmatS pMap iT _ σ
  | m + 1, r, h, _, _, pMap, iT, bT, acc, σ => by
      simp only [exBMovesAux, BussForm.subst]
      rw [exBMovesAux_subst mat hmatS m (r + 1) (by omega) _ _ _ _ (liftSubst σ)]
      congr 1; congr 1
      · funext j; exact pv1Term_subst_rename_lift' (pMap j) σ
      · exact pv1Term_subst_rename_lift' iT σ
      · exact pv1Term_subst_rename_lift' bT σ
      · funext j; split
        · exact pv1Term_subst_rename_lift' _ σ
        · rfl

private theorem lkb_exBMovesAuxR {k ctx : Nat} {mode : IndMode} {fLvl indLvl : Nat}
    (hf : 1 ≤ fLvl)
    (mat : {c' : Nat} → (Fin ctx → PV1Term false c') → PV1Term false c' →
      (Fin k → PV1Term false c') → BussForm c')
    (hmatS : ∀ {c₁ c₂ : Nat} (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
      (acc : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂),
      (mat pMap iT acc).subst σ =
        mat (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (acc j).subst σ)) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat} {Γ Δ : List (BussForm c)}
      (hΔ : AllSigmaKb fLvl Δ)
      (pMap : Fin ctx → PV1Term false c) (iT bT : PV1Term false c)
      (acc : Fin r → PV1Term false c) (ext : Fin k → PV1Term false c),
      (∀ j : Fin r, acc j = ext ⟨j.1, by omega⟩) →
      (∀ j : Fin k, LKBProof mode fLvl indLvl Γ (.le (ext j) bT :: Δ)) →
      LKBProof mode fLvl indLvl Γ (mat pMap iT ext :: Δ) →
      LKBProof mode fLvl indLvl Γ (exBMovesAux mat m r h pMap iT bT acc :: Δ)
  | 0, r, h, _, _, _, _, pMap, iT, _, acc, ext, hagree, _, hleaf => by
      dsimp only [exBMovesAux]
      have heq : (fun j : Fin k => acc ⟨j.1, by omega⟩) = ext := by
        funext j; exact hagree ⟨j.1, by omega⟩
      rw [heq]; exact hleaf
  | m + 1, r, h, _, _, _, hΔ, pMap, iT, bT, acc, ext, hagree, hle, hleaf => by
      dsimp only [exBMovesAux]
      let wr := ext ⟨r, by omega⟩
      apply LKBProof.exBR wr hf hΔ (hle ⟨r, by omega⟩)
      rw [exBMovesAux_subst mat hmatS m (r + 1) (by omega) _ _ _ _ (substOne wr)]
      have h1 : (fun j => ((pMap j).rename Fin.succ).subst (substOne wr)) = pMap := by
        funext j; exact pv1Term_substOne_rename_pub (pMap j) wr
      have h2 : (iT.rename Fin.succ).subst (substOne wr) = iT := pv1Term_substOne_rename_pub iT wr
      have h3 : (bT.rename Fin.succ).subst (substOne wr) = bT := pv1Term_substOne_rename_pub bT wr
      rw [h1, h2, h3]
      refine lkb_exBMovesAuxR hf mat hmatS m (r + 1) (by omega) hΔ pMap iT bT _ ext
        (fun j => by
          split
          · rename_i hj; rw [pv1Term_substOne_rename_pub]; exact hagree ⟨j.1, hj⟩
          · have hjeq : j.1 = r := by omega
            simp only [PV1Term.subst, substOne, Fin.cases_zero, wr]; congr 1; exact Fin.ext hjeq.symm)
        hle hleaf

/-- Leaf matrix for `PV1LIKInstance.initFailBuss`. -/
def PV1LIKInstance.initFailMat {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (_ : PV1Term false c)
    (m : Fin k → PV1Term false c) : BussForm c :=
  .neg (I.boardAt pMap zeroTerm (liKInitPlayVec I pMap m k (Nat.le_refl k)))

/-- Leaf matrix for `PV1LIKInstance.stepFailBuss`. -/
def PV1LIKInstance.stepFailMat {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (m : Fin k → PV1Term false c) : BussForm c :=
  .conj (.le (succTerm iT) (I.aBound.subst pMap))
    (.conj (I.boardAt pMap iT (liKTopPlayVec I pMap iT m))
      (.neg (I.boardAt pMap (succTerm iT) (liKBotPlayVec I pMap iT m))))

/-- Leaf matrix for `PV1LIKInstance.termFailBuss`. -/
def PV1LIKInstance.termFailMat {k ctx c : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (m : Fin k → PV1Term false c) : BussForm c :=
  I.boardAt pMap iT (liKTermPlayVec I pMap m k (Nat.le_refl k))

private theorem lik_initFailMat_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.initFailMat pMap iT m).subst σ =
      I.initFailMat (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (m j).subst σ) := by
  simp only [PV1LIKInstance.initFailMat, BussForm.subst, lik_boardAt_subst, pv1Term_subst_zeroTerm']
  congr 2; funext j; exact liKInitPlayVec_subst I pMap m σ k (Nat.le_refl k) j

private theorem lik_stepFailMat_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepFailMat pMap iT m).subst σ =
      I.stepFailMat (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (m j).subst σ) := by
  simp only [PV1LIKInstance.stepFailMat, BussForm.subst, pv1Term_subst_succTerm',
    pv1Term_subst_subst_pub, lik_boardAt_subst]
  congr 2
  · congr 1; funext j; exact liKTopPlayVec_subst I pMap iT m σ j
  · congr 2; funext j; exact liKBotPlayVec_subst I pMap iT m σ j

private theorem lik_termFailMat_subst {k ctx c₁ c₂ : Nat} (I : PV1LIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false c₁) (iT : PV1Term false c₁)
    (m : Fin k → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂) :
    (I.termFailMat pMap iT m).subst σ =
      I.termFailMat (fun j => (pMap j).subst σ) (iT.subst σ) (fun j => (m j).subst σ) := by
  simp only [PV1LIKInstance.termFailMat, lik_boardAt_subst]
  congr 1; funext j; exact liKTermPlayVec_subst I pMap m σ k (Nat.le_refl k) j

/-- Type-1 (`initFail`) `Σ₁ᵇ` Buss formula for `PV1LIKInstance k ctx`. -/
def PV1LIKInstance.initFailBuss {k ctx : Nat} (I : PV1LIKInstance k ctx) : BussForm ctx :=
  exBMovesAux (I.initFailMat) k 0 (Nat.add_zero k) PV1Term.var zeroTerm I.bBound Fin.elim0

/-- Type-2 (`stepFail`) `Σ₁ᵇ` Buss formula for `PV1LIKInstance k ctx`. -/
def PV1LIKInstance.stepFailBuss {k ctx : Nat} (I : PV1LIKInstance k ctx) : BussForm ctx :=
  .exB I.aBound
    (exBMovesAux (I.stepFailMat) k 0 (Nat.add_zero k)
      (fun j => .var j.succ) (.var 0) (I.bBound.rename Fin.succ) Fin.elim0)

/-- Type-3 (`termFail`) `Σ₁ᵇ` Buss formula for `PV1LIKInstance k ctx`. -/
def PV1LIKInstance.termFailBuss {k ctx : Nat} (I : PV1LIKInstance k ctx) : BussForm ctx :=
  exBMovesAux (I.termFailMat) k 0 (Nat.add_zero k) PV1Term.var I.aBound I.bBound Fin.elim0

/-- Full `Σ₁ᵇ` totality sentence `initFail ∨ (stepFail ∨ termFail)` for `PV1LIKInstance k ctx`. -/
def PV1LIKInstance.totalityBussForm {k ctx : Nat} (I : PV1LIKInstance k ctx) : BussForm ctx :=
  .disj I.initFailBuss (.disj I.stepFailBuss I.termFailBuss)

/-- `PV1LIKInstance.totalityBussForm` is syntactically `Σ₁ᵇ` for every `k`. -/
theorem PV1LIKInstance.totalityBussForm_isSigma1b {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    IsSigmaKb 1 I.totalityBussForm = true := by
  have h1 : IsSigmaKb 1 I.initFailBuss = true :=
    exBMovesAux_isSigma1b I.initFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
  have h2 : IsSigmaKb 1 I.stepFailBuss = true := by
    dsimp only [PV1LIKInstance.stepFailBuss]; rw [isSigmaKb_exB_succ_eq]
    exact exBMovesAux_isSigma1b I.stepFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
  have h3 : IsSigmaKb 1 I.termFailBuss = true :=
    exBMovesAux_isSigma1b I.termFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
  dsimp only [PV1LIKInstance.totalityBussForm]
  rw [isSigmaKb_disj_eq, isSigmaKb_disj_eq, h1, h2, h3]; rfl

/-- `m`-round remaining alternating winning formula for `PV1LIKInstance k ctx` starting at turn `r`
(`m + r = k`) with accumulated moves `acc : Fin r → PV1Term false c`: even turns bind `∃ x ≤ b`,
odd turns bind `∀ x ≤ b`, and at `m = 0` evaluates `boardAt pMap iT acc`. -/
def liKWinFormAux {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    (m r : Nat) → (h : m + r = k) → {c : Nat} →
    (Fin ctx → PV1Term false c) → PV1Term false c → PV1Term false c →
    (Fin r → PV1Term false c) → BussForm c
  | 0, r, h, _, pMap, iT, _, acc =>
      I.boardAt pMap iT (fun j : Fin k => acc ⟨j.1, by omega⟩)
  | m + 1, r, h, _, pMap, iT, bT, acc =>
      let body := liKWinFormAux I m (r + 1) (by omega)
        (fun j => (pMap j).rename Fin.succ)
        (iT.rename Fin.succ)
        (bT.rename Fin.succ)
        (fun j : Fin (r + 1) =>
          if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)
      if r % 2 = 0 then .exB bT body else .allB bT body

private theorem liKWinFormAux_rank {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat}
      (pMap : Fin ctx → PV1Term false c) (iT bT : PV1Term false c)
      (acc : Fin r → PV1Term false c),
      (r % 2 = 0 → IsSigmaKb m (liKWinFormAux I m r h pMap iT bT acc) = true) ∧
      (r % 2 ≠ 0 → IsPiKb m (liKWinFormAux I m r h pMap iT bT acc) = true)
  | 0, _, _, _, _, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | m + 1, r, h, _, pMap, iT, bT, acc => by
      have ih := liKWinFormAux_rank I m (r + 1) (by omega)
        (fun j => (pMap j).rename Fin.succ) (iT.rename Fin.succ) (bT.rename Fin.succ)
        (fun j => if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)
      constructor
      · intro hev
        dsimp only [liKWinFormAux]; simp only [hev, ↓reduceIte, isSigmaKb_exB_succ_eq]
        exact isSigmaKb_succ_of_isPiKb (ih.2 (by omega))
      · intro hodd
        dsimp only [liKWinFormAux]; simp only [hodd, ↓reduceIte, isPiKb_allB_succ_eq]
        exact isPiKb_succ_of_isSigmaKb (ih.1 (by omega))

private theorem liKWinFormAux_subst {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    ∀ (m r : Nat) (h : m + r = k) {c₁ c₂ : Nat}
      (pMap : Fin ctx → PV1Term false c₁) (iT bT : PV1Term false c₁)
      (acc : Fin r → PV1Term false c₁) (σ : Fin c₁ → PV1Term false c₂),
      (liKWinFormAux I m r h pMap iT bT acc).subst σ =
        liKWinFormAux I m r h (fun j => (pMap j).subst σ) (iT.subst σ) (bT.subst σ)
          (fun j => (acc j).subst σ)
  | 0, _, _, _, _, pMap, iT, _, acc, σ => lik_boardAt_subst I pMap iT _ σ
  | m + 1, r, h, _, _, pMap, iT, bT, acc, σ => by
      dsimp only [liKWinFormAux]
      split <;> (
        simp only [BussForm.subst]
        rw [liKWinFormAux_subst I m (r + 1) (by omega) _ _ _ _ (liftSubst σ)]
        congr 1; congr 1
        · funext j; exact pv1Term_subst_rename_lift' (pMap j) σ
        · exact pv1Term_subst_rename_lift' iT σ
        · exact pv1Term_subst_rename_lift' bT σ
        · funext j; split
          · exact pv1Term_subst_rename_lift' _ σ
          · rfl)

private theorem liKWinFormAux_rename {k ctx : Nat} (I : PV1LIKInstance k ctx)
    (m r : Nat) (h : m + r = k) {c₁ c₂ : Nat}
    (pMap : Fin ctx → PV1Term false c₁) (iT bT : PV1Term false c₁)
    (acc : Fin r → PV1Term false c₁) (ren : Fin c₁ → Fin c₂) :
    (liKWinFormAux I m r h pMap iT bT acc).rename ren =
      liKWinFormAux I m r h (fun j => (pMap j).rename ren) (iT.rename ren) (bT.rename ren)
        (fun j => (acc j).rename ren) := by
  rw [← bussForm_subst_var_pub (r := ren), liKWinFormAux_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _
  · exact pv1Term_subst_var_pub ren _
  · funext j; exact pv1Term_subst_var_pub ren _

private theorem lik_initStratAt_le {k ctx c fLvl indLvl : Nat}
    {Γ Δ : List (BussForm c)} (hΔ : AllSigmaKb fLvl Δ)
    (I : PV1LIKInstance k ctx) (pMap : Fin ctx → PV1Term false c) (r : Fin k)
    (u : PV1Term false c) :
    LKBProof .ind fLvl indLvl Γ (.le (I.initStratAt pMap r u) (I.bBound.subst pMap) :: Δ) := by
  have heq : I.initStratAt pMap r u =
      minTerm ((I.initStratRaw r).subst (Fin.cases u pMap)) (I.bBound.subst pMap) := by
    simp only [PV1LIKInstance.initStratAt, PV1GIKInstance.rootWhite, PV1LIKInstance.toPV1GIK,
      pv1Term_subst_minTerm', pv1Term_subst_rename_pub]; rfl
  rw [heq]; exact lkb_minLeRight hΔ _ _

private theorem lik_stepStratAt_le {k ctx c fLvl indLvl : Nat}
    {Γ Δ : List (BussForm c)} (hΔ : AllSigmaKb fLvl Δ)
    (I : PV1LIKInstance k ctx) (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
    (r : Fin k) (u : PV1Term false c) :
    LKBProof .ind fLvl indLvl Γ (.le (I.stepStratAt pMap iT r u) (I.bBound.subst pMap) :: Δ) := by
  have heq : I.stepStratAt pMap iT r u =
      minTerm ((I.stepStratRaw r).subst (Fin.cases u (Fin.cases iT pMap))) (I.bBound.subst pMap) := by
    simp only [PV1LIKInstance.stepStratAt, PV1GIKInstance.stepRed, PV1LIKInstance.toPV1GIK,
      pv1Term_subst_minTerm', pv1Term_subst_rename_pub]; rfl
  rw [heq]; exact lkb_minLeRight hΔ _ _

private theorem lik_termStratAt_le {k ctx c fLvl indLvl : Nat}
    {Γ Δ : List (BussForm c)} (hΔ : AllSigmaKb fLvl Δ)
    (I : PV1LIKInstance k ctx) (pMap : Fin ctx → PV1Term false c) (r : Fin k)
    (u : PV1Term false c) :
    LKBProof .ind fLvl indLvl Γ (.le (I.termStratAt pMap r u) (I.bBound.subst pMap) :: Δ) := by
  have heq : I.termStratAt pMap r u =
      minTerm ((I.termStratRaw r).subst (Fin.cases u pMap)) (I.bBound.subst pMap) := by
    simp only [PV1LIKInstance.termStratAt, PV1GIKInstance.termBlack, PV1LIKInstance.toPV1GIK,
      pv1Term_subst_minTerm', pv1Term_subst_rename_pub]; rfl
  rw [heq]; exact lkb_minLeRight hΔ _ _

private theorem liK_init_deriv {k ctx : Nat} (hk : 1 ≤ k) (I : PV1LIKInstance k ctx) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat}
      (Γ Δ : List (BussForm c)) (hΔ : AllSigmaKb k Δ)
      (pMap : Fin ctx → PV1Term false c)
      (hInitMem : I.initFailBuss.subst pMap ∈ Δ)
      (wPre : Fin r → PV1Term false c)
      (hwPre : ∀ j : Fin r, LKBProof .ind k k Γ (.le (wPre j) (I.bBound.subst pMap) :: Δ))
      (acc : Fin r → PV1Term false c)
      (hacc : ∀ (ext : Fin k → PV1Term false c),
        (∀ j : Fin r, ext ⟨j.1, by omega⟩ = wPre j) →
        ∀ j : Fin r, acc j = liKInitPlayVec I pMap ext r (by omega) j),
      Ti2Proof k Γ (liKWinFormAux I m r h pMap zeroTerm (I.bBound.subst pMap) acc :: Δ)
  | 0, r, h, c, Γ, Δ, hΔ, pMap, hInitMem, wPre, hwPre, acc, hacc => by
      have hrk : r = k := by omega
      subst hrk
      dsimp only [liKWinFormAux]
      let ext : Fin r → PV1Term false c := fun j => wPre j
      have haccEq : (fun j : Fin r => acc j) =
          liKInitPlayVec I pMap ext r (Nat.le_refl r) := by
        funext j; exact hacc ext (fun _ => rfl) j
      rw [haccEq]
      let mat := I.boardAt pMap zeroTerm (liKInitPlayVec I pMap ext r (Nat.le_refl r))
      have hInitOk : IsSigmaKb r (I.initFailBuss.subst pMap) = true := by
        rw [isSigmaKb_subst]
        exact isSigmaKb_mono hk (exBMovesAux_isSigma1b I.initFailMat (fun _ _ _ => rfl) r 0
          (Nat.add_zero r) _ _ _ _)
      have hΔ' : AllSigmaKb r (mat :: Δ) := allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ
      apply LKBProof.cut (.neg mat) (isSigmaKb_of_isSigma0b r rfl)
      · exact .negR (isLowerKb_of_isSigma0b r rfl)
          (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b r rfl))
      · refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hInitOk hΔ') ?_
        · rcases List.mem_cons.mp hδ with rfl | h'
          · exact List.mem_cons_of_mem _ hInitMem
          · exact h'
        · dsimp only [PV1LIKInstance.initFailBuss]
          rw [exBMovesAux_subst I.initFailMat (lik_initFailMat_subst I), pv1Term_subst_zeroTerm']
          refine lkb_exBMovesAuxR hk I.initFailMat (lik_initFailMat_subst I) r 0 (Nat.add_zero r)
            hΔ' pMap zeroTerm (I.bBound.subst pMap) _ ext (fun j => Fin.elim0 j)
            (fun j => .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
              (allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ) (hwPre j)) ?_
          exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b r rfl)
  | m + 1, r, h, c, Γ, Δ, hΔ, pMap, hInitMem, wPre, hwPre, acc, hacc => by
      dsimp only [liKWinFormAux]
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte]
        let rFin : Fin k := ⟨r, by omega⟩
        let mv : PV1Term false c := I.initStratAt pMap rFin (liKPadPrefix k acc)
        apply LKBProof.exBR mv hk hΔ (lik_initStratAt_le hΔ I pMap rFin _)
        rw [liKWinFormAux_subst]
        have hEq1 : (fun j => ((pMap j).rename Fin.succ).subst (substOne mv)) = pMap := by
          funext j; exact pv1Term_substOne_rename_pub (pMap j) mv
        have hEq2 : (zeroTerm.rename Fin.succ).subst (substOne mv) = zeroTerm :=
          pv1Term_substOne_rename_pub zeroTerm mv
        have hEq3 : ((I.bBound.subst pMap).rename Fin.succ).subst (substOne mv) =
            I.bBound.subst pMap := pv1Term_substOne_rename_pub _ mv
        rw [hEq1, hEq2, hEq3]
        refine liK_init_deriv hk I m (r + 1) (by omega) Γ Δ hΔ pMap hInitMem
          (fun j : Fin (r + 1) => if hj : j.1 < r then wPre ⟨j.1, hj⟩ else zeroTerm)
          (fun j => by
            split
            · exact hwPre _
            · exact lkb_zeroLe hΔ (I.bBound.subst pMap))
          (fun j => ((if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)).subst
            (substOne mv))
          (fun ext hext j => by
            dsimp only [liKInitPlayVec]
            split
            · rename_i hj
              rw [pv1Term_substOne_rename_pub]
              exact hacc ext (fun q => by simpa [q.2] using hext ⟨q.1, by omega⟩) ⟨j.1, hj⟩
            · simp only [PV1Term.subst, substOne, Fin.cases_zero, hev, ↓reduceIte, mv]
              congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
              split
              · exact hacc ext (fun q' => by simpa [q'.2] using hext ⟨q'.1, by omega⟩) _
              · rfl)
      · simp only [hev, ↓reduceIte]
        have hbodyRk : IsPiKb (k - 1) (liKWinFormAux I m (r + 1) (by omega)
            (fun j => (pMap j).rename Fin.succ) (zeroTerm.rename Fin.succ)
            ((I.bBound.subst pMap).rename Fin.succ)
            (fun j => if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)) = true :=
          isPiKb_mono (by omega)
            (isPiKb_succ_of_isSigmaKb ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).1 (by omega)))
        apply LKBProof.allBR (by omega) hbodyRk hΔ
        rw [pv1Term_rename_zeroTerm' Fin.succ]
        have hbRen : (I.bBound.subst pMap).rename Fin.succ =
            I.bBound.subst (fun j => (pMap j).rename Fin.succ) := by
          rw [← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
          congr 1; funext j; exact pv1Term_subst_var_pub Fin.succ _
        rw [hbRen]
        refine liK_init_deriv hk I m (r + 1) (by omega)
          (.le (.var 0) (I.bBound.subst (fun j => (pMap j).rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
          (Δ.map (·.rename Fin.succ)) (allSigmaKb_map_rename Fin.succ hΔ)
          (fun j => (pMap j).rename Fin.succ)
          (by
            have hsr : I.initFailBuss.subst (fun j => (pMap j).rename Fin.succ) =
                (I.initFailBuss.subst pMap).rename Fin.succ := by
              rw [← bussForm_subst_var_pub (r := Fin.succ), bussForm_subst_subst_pub]
              congr 1; funext j; exact (pv1Term_subst_var_pub Fin.succ _).symm
            rw [hsr]; exact List.mem_map_of_mem hInitMem)
          (fun j : Fin (r + 1) => if hj : j.1 < r then (wPre ⟨j.1, hj⟩).rename Fin.succ else .var 0)
          (fun j => by
            split
            · rename_i hj
              have hren := lkb_rename' Fin.succ (hwPre ⟨j.1, hj⟩)
              simp only [List.map_cons, BussForm.rename, hbRen] at hren
              exact .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm)
                (allSigmaKb_cons (isSigmaKb_of_isSigma0b k rfl) (allSigmaKb_map_rename Fin.succ hΔ))
                hren
            · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b k rfl))
          (fun j => if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)
          (fun ext hext j => by
            dsimp only [liKInitPlayVec]
            split
            · rename_i hj
              have h1 := hacc (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                (fun q => by simp [q.2]) ⟨j.1, hj⟩
              rw [h1, liKInitPlayVec_rename]
              have hmatch : ∀ (t : Nat) (ht : t ≤ r) (u : Fin t),
                  liKInitPlayVec I (fun q => (pMap q).rename Fin.succ)
                    (fun q => (if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm).rename Fin.succ)
                    t (by omega) u =
                  liKInitPlayVec I (fun q => (pMap q).rename Fin.succ) ext t (by omega) u := by
                intro t; induction t with
                | zero => intro _ u; exact Fin.elim0 u
                | succ t' iht =>
                    intro ht u; dsimp only [liKInitPlayVec]
                    split
                    · exact iht (Nat.le_of_succ_le ht) _
                    · split
                      · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                        split
                        · exact iht (Nat.le_of_succ_le ht) _
                        · rfl
                      · have hlt : t' < r := by omega
                        have hq := hext ⟨t', by omega⟩
                        simp only [hlt, ↓reduceDIte] at hq ⊢; exact hq.symm
              exact hmatch r (Nat.le_refl r) ⟨j.1, hj⟩
            · have hlast := hext ⟨r, by omega⟩
              simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast; exact hlast.symm)

private theorem liK_step_deriv {k ctx : Nat} (hk : 1 ≤ k) (I : PV1LIKInstance k ctx) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat}
      (Γ Δ : List (BussForm c)) (hΔ : AllSigmaKb k Δ)
      (pMap : Fin ctx → PV1Term false c) (iT : PV1Term false c)
      (hStepMem : I.stepFailBuss.subst pMap ∈ Δ)
      (hiLe : LKBProof .ind k k Γ (.le (succTerm iT) (I.aBound.subst pMap) :: Δ))
      (wPre : Fin r → PV1Term false c)
      (hwPre : ∀ j : Fin r, LKBProof .ind k k Γ (.le (wPre j) (I.bBound.subst pMap) :: Δ))
      (accTop accBot : Fin r → PV1Term false c)
      (hTop : ∀ (ext : Fin k → PV1Term false c),
        (∀ j : Fin r, ext ⟨j.1, by omega⟩ = wPre j) →
        ∀ j : Fin r, accTop j = liKTopPlayVec I pMap iT ext ⟨j.1, by omega⟩)
      (hBot : ∀ (ext : Fin k → PV1Term false c),
        (∀ j : Fin r, ext ⟨j.1, by omega⟩ = wPre j) →
        ∀ j : Fin r, accBot j = liKBotPlayVec I pMap iT ext ⟨j.1, by omega⟩),
      Ti2Proof k
        (liKWinFormAux I m r h pMap iT (I.bBound.subst pMap) accTop :: Γ)
        (liKWinFormAux I m r h pMap (succTerm iT) (I.bBound.subst pMap) accBot :: Δ)
  | 0, r, h, c, Γ, Δ, hΔ, pMap, iT, hStepMem, hiLe, wPre, hwPre, accTop, accBot, hTop, hBot => by
      have hrk : r = k := by omega
      subst hrk
      dsimp only [liKWinFormAux]
      let ext : Fin r → PV1Term false c := fun j => wPre j
      have hT : (fun j : Fin r => accTop j) = liKTopPlayVec I pMap iT ext := by
        funext j; exact hTop ext (fun _ => rfl) j
      have hB : (fun j : Fin r => accBot j) = liKBotPlayVec I pMap iT ext := by
        funext j; exact hBot ext (fun _ => rfl) j
      rw [hT, hB]
      let topB := I.boardAt pMap iT (liKTopPlayVec I pMap iT ext)
      let botB := I.boardAt pMap (succTerm iT) (liKBotPlayVec I pMap iT ext)
      have hStepOk : IsSigmaKb r (I.stepFailBuss.subst pMap) = true := by
        rw [isSigmaKb_subst]; apply isSigmaKb_mono hk
        dsimp only [PV1LIKInstance.stepFailBuss]; rw [isSigmaKb_exB_succ_eq]
        exact exBMovesAux_isSigma1b I.stepFailMat (fun _ _ _ => rfl) r 0 (Nat.add_zero r) _ _ _ _
      have hΔ' : AllSigmaKb r (botB :: Δ) := allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ
      apply LKBProof.cut (.neg botB) (isSigmaKb_of_isSigma0b r rfl)
      · exact .negR (isLowerKb_of_isSigma0b r rfl)
          (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b r rfl))
      · refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hStepOk hΔ') ?_
        · rcases List.mem_cons.mp hδ with rfl | h'
          · exact List.mem_cons_of_mem _ hStepMem
          · exact h'
        · dsimp only [PV1LIKInstance.stepFailBuss, BussForm.subst]
          have hiLe' : Ti2Proof r (.neg botB :: topB :: Γ)
              (.le (succTerm iT) (I.aBound.subst pMap) :: botB :: Δ) :=
            .weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
              (allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ) hiLe
          apply LKBProof.exBR iT hk hΔ'
            (lkb_leTrans' hΔ' iT (succTerm iT) (I.aBound.subst pMap)
              (.arithAx (.succLe iT) List.mem_cons_self) hiLe')
          rw [exBMovesAux_subst I.stepFailMat (lik_stepFailMat_subst I),
            exBMovesAux_subst I.stepFailMat (lik_stepFailMat_subst I)]
          have hpEq : (fun j : Fin ctx =>
              ((PV1Term.var j.succ : PV1Term false (ctx + 1)).subst (liftSubst pMap)).subst
                (substOne iT)) = pMap := by
            funext j; exact pv1Term_substOne_rename_pub (pMap j) iT
          have hbEq : ((I.bBound.rename Fin.succ).subst (liftSubst pMap)).subst (substOne iT) =
              I.bBound.subst pMap := by
            rw [pv1Term_subst_rename_lift', pv1Term_substOne_rename_pub]
          rw [hpEq, hbEq]
          refine lkb_exBMovesAuxR hk I.stepFailMat (lik_stepFailMat_subst I) r 0 (Nat.add_zero r)
            hΔ' pMap iT (I.bBound.subst pMap) _ ext (fun j => Fin.elim0 j)
            (fun j => .weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
              (allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ) (hwPre j)) ?_
          refine .conjR hΔ' hiLe' (.conjR hΔ' ?_ ?_)
          · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_of_isSigma0b r rfl)
          · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b r rfl)
  | m + 1, r, h, c, Γ, Δ, hΔ, pMap, iT, hStepMem, hiLe, wPre, hwPre, accTop, accBot, hTop, hBot => by
      dsimp only [liKWinFormAux]
      have hΔ1 : AllSigmaKb k (Δ.map (·.rename Fin.succ)) := allSigmaKb_map_rename Fin.succ hΔ
      have hbRen : (I.bBound.subst pMap).rename Fin.succ =
          I.bBound.subst (fun j => (pMap j).rename Fin.succ) := by
        rw [← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
        congr 1; funext j; exact pv1Term_subst_var_pub Fin.succ _
      let pMap1 : Fin ctx → PV1Term false (c + 1) := fun j => (pMap j).rename Fin.succ
      let iT1 : PV1Term false (c + 1) := iT.rename Fin.succ
      let wPre1 : Fin (r + 1) → PV1Term false (c + 1) :=
        fun j => if hj : j.1 < r then (wPre ⟨j.1, hj⟩).rename Fin.succ else .var 0
      let rFin : Fin k := ⟨r, by omega⟩
      let mv : PV1Term false (c + 1) := I.stepStratAt pMap1 iT1 rFin (liKPadPrefix k wPre1)
      have hStepMem1 : I.stepFailBuss.subst pMap1 ∈ Δ.map (·.rename Fin.succ) := by
        have hsr : I.stepFailBuss.subst pMap1 = (I.stepFailBuss.subst pMap).rename Fin.succ := by
          rw [← bussForm_subst_var_pub (r := Fin.succ), bussForm_subst_subst_pub]
          congr 1; funext j; exact (pv1Term_subst_var_pub Fin.succ _).symm
        rw [hsr]; exact List.mem_map_of_mem hStepMem
      have hiLe1 : Ti2Proof k
          (.le (.var 0) ((I.bBound.subst pMap).rename Fin.succ) :: Γ.map (·.rename Fin.succ))
          (.le (succTerm iT1) (I.aBound.subst pMap1) :: Δ.map (·.rename Fin.succ)) := by
        have hr1 := lkb_rename' Fin.succ hiLe
        simp only [List.map_cons, BussForm.rename, pv1Term_rename_succTerm'] at hr1
        have haR : (I.aBound.subst pMap).rename Fin.succ = I.aBound.subst pMap1 := by
          rw [← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
          congr 1; funext j; exact pv1Term_subst_var_pub Fin.succ _
        rw [haR] at hr1
        exact .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm)
          (allSigmaKb_cons (isSigmaKb_of_isSigma0b k rfl) hΔ1) hr1
      have hwPre1 : ∀ j : Fin (r + 1),
          Ti2Proof k (.le (.var 0) ((I.bBound.subst pMap).rename Fin.succ) :: Γ.map (·.rename Fin.succ))
            (.le (wPre1 j) (I.bBound.subst pMap1) :: Δ.map (·.rename Fin.succ)) := fun j => by
        dsimp only [wPre1]; split
        · rename_i hj
          have hr1 := lkb_rename' Fin.succ (hwPre ⟨j.1, hj⟩)
          simp only [List.map_cons, BussForm.rename, hbRen] at hr1
          exact .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm)
            (allSigmaKb_cons (isSigmaKb_of_isSigma0b k rfl) hΔ1) hr1
        · rw [← hbRen]
          exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b k rfl)
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte]
        apply LKBProof.exBL hk
        rw [List.map_cons, BussForm.rename]
        apply LKBProof.exBR mv hk hΔ1
          (by rw [hbRen]; exact lik_stepStratAt_le hΔ1 I pMap1 iT1 rFin _)
        rw [liKWinFormAux_rename, liKWinFormAux_subst]
        have hSub1 : (fun j : Fin ctx => ((pMap1 j).rename (liftRen Fin.succ)).subst (substOne mv)) = pMap1 := by
          funext j
          rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
            ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub]
        have hSubI : (((succTerm iT).rename Fin.succ).rename (liftRen Fin.succ)).subst (substOne mv) =
            succTerm iT1 := by
          rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
            ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub, pv1Term_rename_succTerm']
        have hSubB : (((I.bBound.subst pMap).rename Fin.succ).rename (liftRen Fin.succ)).subst (substOne mv) =
            I.bBound.subst pMap1 := by
          rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
            ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub, hbRen]
        have hSubAcc : (fun j : Fin (r + 1) =>
            ((if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0).rename
              (liftRen Fin.succ)).subst (substOne mv)) =
            (fun j : Fin (r + 1) => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else mv) := by
          funext j; split
          · rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
              ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub]
          · rfl
        rw [hSub1, hSubI, hSubB, hSubAcc]
        have hRec := liK_step_deriv hk I m (r + 1) (by omega)
          (.le (.var 0) ((I.bBound.subst pMap).rename Fin.succ) :: Γ.map (·.rename Fin.succ))
          (Δ.map (·.rename Fin.succ)) hΔ1 pMap1 iT1 hStepMem1 hiLe1 wPre1 hwPre1
          (fun j => if hj : j.1 < r then (accTop ⟨j.1, hj⟩).rename Fin.succ else .var 0)
          (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else mv)
          (fun ext hext j => by
            split
            · rename_i hj
              have h1 := hTop (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                (fun q => by simp [q.2]) ⟨j.1, hj⟩
              rw [h1, liKTopPlayVec_rename]; dsimp only [liKTopPlayVec]
              split
              · have hq := hext ⟨j.1, by omega⟩; dsimp only [wPre1] at hq
                simp only [hj, ↓reduceDIte] at hq ⊢; exact hq.symm
              · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                split
                · rename_i hq1; have hqr : q.1 < r := by omega
                  have hq := hext ⟨q.1, by omega⟩; dsimp only [wPre1] at hq
                  simp only [hqr, ↓reduceDIte] at hq ⊢; exact hq.symm
                · rfl
            · dsimp only [liKTopPlayVec]
              have hjeq : j.1 = r := by omega
              simp only [hjeq, hev, ↓reduceIte]
              have hlast := hext ⟨r, by omega⟩; dsimp only [wPre1] at hlast
              simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast; exact hlast.symm)
          (fun ext hext j => by
            split
            · rename_i hj
              have h1 := hBot (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                (fun q => by simp [q.2]) ⟨j.1, hj⟩
              rw [h1, liKBotPlayVec_rename]; dsimp only [liKBotPlayVec]
              split
              · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                split
                · rename_i hq1; have hqr : q.1 < r := by omega
                  have hq := hext ⟨q.1, by omega⟩; dsimp only [wPre1] at hq
                  simp only [hqr, ↓reduceDIte] at hq ⊢; exact hq.symm
                · rfl
              · have hq := hext ⟨j.1, by omega⟩; dsimp only [wPre1] at hq
                simp only [hj, ↓reduceDIte] at hq ⊢; exact hq.symm
            · dsimp only [liKBotPlayVec]
              have hjeq : j.1 = r := by omega
              simp only [hjeq, hev, ↓reduceIte, mv]
              congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
              simp only [hjeq]
              split
              · rename_i hq1; exact (hext ⟨q.1, hq1⟩).symm
              · rfl)
        have hRecOk : IsSigmaKb k (liKWinFormAux I m (r + 1) (by omega) pMap1 (succTerm iT1)
            (I.bBound.subst pMap1)
            (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else mv)) = true :=
          isSigmaKb_mono (by omega)
            (isSigmaKb_succ_of_isPiKb ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).2 (by omega)))
        exact .weaken (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · rw [← hbRen]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
          (fun _ hm => hm) (allSigmaKb_cons hRecOk hΔ1) hRec
      · simp only [hev, ↓reduceIte]
        have hbodyPi : IsPiKb (k - 1) (liKWinFormAux I m (r + 1) (by omega) pMap1
            ((succTerm iT).rename Fin.succ) ((I.bBound.subst pMap).rename Fin.succ)
            (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0)) = true :=
          isPiKb_mono (by omega)
            (isPiKb_succ_of_isSigmaKb ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).1 (by omega)))
        have hbodyRk : IsSigmaKb k (liKWinFormAux I m (r + 1) (by omega) pMap1
            ((succTerm iT).rename Fin.succ) ((I.bBound.subst pMap).rename Fin.succ)
            (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0)) = true :=
          isSigmaKb_mono (by omega) ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).1 (by omega))
        apply LKBProof.allBR (by omega) hbodyPi hΔ
        have hΔ1' : AllSigmaKb k (liKWinFormAux I m (r + 1) (by omega) pMap1
            ((succTerm iT).rename Fin.succ) ((I.bBound.subst pMap).rename Fin.succ)
            (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0) ::
            Δ.map (·.rename Fin.succ)) := allSigmaKb_cons hbodyRk hΔ1
        let lhsBody := (liKWinFormAux I m (r + 1) (by omega) pMap1 iT1
          ((I.bBound.subst pMap).rename Fin.succ)
          (fun j => if hj : j.1 < r then (accTop ⟨j.1, hj⟩).rename Fin.succ else .var 0)).rename
          (liftRen Fin.succ)
        have hLhsBodyRk : IsPiKb (k - 1) lhsBody = true := by
          rw [isPiKb_rename]
          exact isPiKb_mono (by omega)
            (isPiKb_succ_of_isSigmaKb ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).1 (by omega)))
        have hAllL : Ti2Proof k
            (.allB ((I.bBound.subst pMap).rename Fin.succ) lhsBody ::
              .le (.var 0) ((I.bBound.subst pMap).rename Fin.succ) :: Γ.map (·.rename Fin.succ))
            (liKWinFormAux I m (r + 1) (by omega) pMap1 ((succTerm iT).rename Fin.succ)
              ((I.bBound.subst pMap).rename Fin.succ)
              (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0) ::
              Δ.map (·.rename Fin.succ)) := by
          apply LKBProof.allBL (φ := lhsBody) mv (by omega) hLhsBodyRk hΔ1'
          · rw [hbRen] at hΔ1' ⊢; exact lik_stepStratAt_le hΔ1' I pMap1 iT1 rFin _
          · dsimp only [lhsBody]
            rw [liKWinFormAux_rename, liKWinFormAux_subst]
            have hSub1 : (fun j : Fin ctx => ((pMap1 j).rename (liftRen Fin.succ)).subst (substOne mv)) = pMap1 := by
              funext j
              rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
                ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub]
            have hSubI : (iT1.rename (liftRen Fin.succ)).subst (substOne mv) = iT1 := by
              rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
                ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub]
            have hSubB : (((I.bBound.subst pMap).rename Fin.succ).rename (liftRen Fin.succ)).subst (substOne mv) =
                I.bBound.subst pMap1 := by
              rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
                ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub, hbRen]
            have hSubAcc : (fun j : Fin (r + 1) =>
                ((if hj : j.1 < r then (accTop ⟨j.1, hj⟩).rename Fin.succ else .var 0).rename
                  (liftRen Fin.succ)).subst (substOne mv)) =
                (fun j : Fin (r + 1) => if hj : j.1 < r then (accTop ⟨j.1, hj⟩).rename Fin.succ else mv) := by
              funext j; split
              · rw [pv1Term_rename_rename_pub, show liftRen Fin.succ ∘ Fin.succ = Fin.succ ∘ Fin.succ from rfl,
                  ← pv1Term_rename_rename_pub, pv1Term_substOne_rename_pub]
              · rfl
            rw [hSub1, hSubI, hSubB, hSubAcc, pv1Term_rename_succTerm', hbRen]
            exact liK_step_deriv hk I m (r + 1) (by omega)
              (.le (.var 0) (I.bBound.subst pMap1) :: Γ.map (·.rename Fin.succ))
              (Δ.map (·.rename Fin.succ)) hΔ1 pMap1 iT1 hStepMem1
              (by rw [← hbRen]; exact hiLe1) wPre1
              (fun j => .weaken (fun γ hγ => by
                  rcases List.mem_cons.mp hγ with rfl | h'
                  · rw [hbRen]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ h')
                (fun _ hm => hm) (allSigmaKb_cons (isSigmaKb_of_isSigma0b k rfl) hΔ1) (hwPre1 j))
              (fun j => if hj : j.1 < r then (accTop ⟨j.1, hj⟩).rename Fin.succ else mv)
              (fun j => if hj : j.1 < r then (accBot ⟨j.1, hj⟩).rename Fin.succ else .var 0)
              (fun ext hext j => by
                split
                · rename_i hj
                  have h1 := hTop (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                    (fun q => by simp [q.2]) ⟨j.1, hj⟩
                  rw [h1, liKTopPlayVec_rename]; dsimp only [liKTopPlayVec]
                  split
                  · have hq := hext ⟨j.1, by omega⟩; dsimp only [wPre1] at hq
                    simp only [hj, ↓reduceDIte] at hq ⊢; exact hq.symm
                  · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                    split
                    · rename_i hq1; have hqr : q.1 < r := by omega
                      have hq := hext ⟨q.1, by omega⟩; dsimp only [wPre1] at hq
                      simp only [hqr, ↓reduceDIte] at hq ⊢; exact hq.symm
                    · rfl
                · dsimp only [liKTopPlayVec]
                  have hjeq : j.1 = r := by omega
                  simp only [hjeq, hev, ↓reduceIte, mv]
                  congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                  simp only [hjeq]
                  split
                  · rename_i hq1; exact (hext ⟨q.1, hq1⟩).symm
                  · rfl)
              (fun ext hext j => by
                split
                · rename_i hj
                  have h1 := hBot (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                    (fun q => by simp [q.2]) ⟨j.1, hj⟩
                  rw [h1, liKBotPlayVec_rename]; dsimp only [liKBotPlayVec]
                  split
                  · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                    split
                    · rename_i hq1; have hqr : q.1 < r := by omega
                      have hq := hext ⟨q.1, by omega⟩; dsimp only [wPre1] at hq
                      simp only [hqr, ↓reduceDIte] at hq ⊢; exact hq.symm
                    · rfl
                  · have hq := hext ⟨j.1, by omega⟩; dsimp only [wPre1] at hq
                    simp only [hj, ↓reduceDIte] at hq ⊢; exact hq.symm
                · dsimp only [liKBotPlayVec]
                  have hjeq : j.1 = r := by omega
                  simp only [hjeq, hev, ↓reduceIte]
                  have hlast := hext ⟨r, by omega⟩; dsimp only [wPre1] at hlast
                  simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast; exact hlast.symm)
        exact .weaken (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
          (fun _ hm => hm) hΔ1' hAllL

private theorem liK_term_deriv {k ctx : Nat} (hk : 1 ≤ k) (I : PV1LIKInstance k ctx) :
    ∀ (m r : Nat) (h : m + r = k) {c : Nat}
      (Γ Δ : List (BussForm c)) (hΔ : AllSigmaKb k Δ)
      (pMap : Fin ctx → PV1Term false c)
      (hTermMem : I.termFailBuss.subst pMap ∈ Δ)
      (wPre : Fin r → PV1Term false c)
      (hwPre : ∀ j : Fin r, LKBProof .ind k k Γ (.le (wPre j) (I.bBound.subst pMap) :: Δ))
      (acc : Fin r → PV1Term false c)
      (hacc : ∀ (ext : Fin k → PV1Term false c),
        (∀ j : Fin r, ext ⟨j.1, by omega⟩ = wPre j) →
        ∀ j : Fin r, acc j = liKTermPlayVec I pMap ext r (by omega) j),
      Ti2Proof k (liKWinFormAux I m r h pMap (I.aBound.subst pMap) (I.bBound.subst pMap) acc :: Γ) Δ
  | 0, r, h, c, Γ, Δ, hΔ, pMap, hTermMem, wPre, hwPre, acc, hacc => by
      have hrk : r = k := by omega
      subst hrk
      dsimp only [liKWinFormAux]
      let ext : Fin r → PV1Term false c := fun j => wPre j
      have haccEq : (fun j : Fin r => acc j) =
          liKTermPlayVec I pMap ext r (Nat.le_refl r) := by
        funext j; exact hacc ext (fun _ => rfl) j
      rw [haccEq]
      have hTermOk : IsSigmaKb r (I.termFailBuss.subst pMap) = true := by
        rw [isSigmaKb_subst]
        exact isSigmaKb_mono hk (exBMovesAux_isSigma1b I.termFailMat (fun _ _ _ => rfl) r 0
          (Nat.add_zero r) _ _ _ _)
      refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hTermOk hΔ) ?_
      · rcases List.mem_cons.mp hδ with rfl | h'
        · exact hTermMem
        · exact h'
      · dsimp only [PV1LIKInstance.termFailBuss]
        rw [exBMovesAux_subst I.termFailMat (lik_termFailMat_subst I)]
        refine lkb_exBMovesAuxR hk I.termFailMat (lik_termFailMat_subst I) r 0 (Nat.add_zero r)
          hΔ pMap (I.aBound.subst pMap) (I.bBound.subst pMap) _ ext (fun j => Fin.elim0 j)
          (fun j => .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm)
            (allSigmaKb_cons (isSigmaKb_of_isSigma0b r rfl) hΔ) (hwPre j)) ?_
        exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b r rfl)
  | m + 1, r, h, c, Γ, Δ, hΔ, pMap, hTermMem, wPre, hwPre, acc, hacc => by
      dsimp only [liKWinFormAux]
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte]
        apply LKBProof.exBL hk
        have hΔ1 : AllSigmaKb k (Δ.map (·.rename Fin.succ)) := allSigmaKb_map_rename Fin.succ hΔ
        have haRen : (I.aBound.subst pMap).rename Fin.succ =
            I.aBound.subst (fun j => (pMap j).rename Fin.succ) := by
          rw [← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
          congr 1; funext j; exact pv1Term_subst_var_pub Fin.succ _
        have hbRen : (I.bBound.subst pMap).rename Fin.succ =
            I.bBound.subst (fun j => (pMap j).rename Fin.succ) := by
          rw [← pv1Term_subst_var_pub (r := Fin.succ), pv1Term_subst_subst_pub]
          congr 1; funext j; exact pv1Term_subst_var_pub Fin.succ _
        let pMap1 : Fin ctx → PV1Term false (c + 1) := fun j => (pMap j).rename Fin.succ
        let wPre1 : Fin (r + 1) → PV1Term false (c + 1) :=
          fun j => if hj : j.1 < r then (wPre ⟨j.1, hj⟩).rename Fin.succ else .var 0
        have hRec := liK_term_deriv hk I m (r + 1) (by omega)
          (.le (.var 0) ((I.bBound.subst pMap).rename Fin.succ) :: Γ.map (·.rename Fin.succ))
          (Δ.map (·.rename Fin.succ)) hΔ1 pMap1
          (by
            have hsr : I.termFailBuss.subst pMap1 = (I.termFailBuss.subst pMap).rename Fin.succ := by
              rw [← bussForm_subst_var_pub (r := Fin.succ), bussForm_subst_subst_pub]
              congr 1; funext j; exact (pv1Term_subst_var_pub Fin.succ _).symm
            rw [hsr]; exact List.mem_map_of_mem hTermMem)
          wPre1
          (fun j => by
            dsimp only [wPre1]; split
            · rename_i hj
              have hr1 := lkb_rename' Fin.succ (hwPre ⟨j.1, hj⟩)
              simp only [List.map_cons, BussForm.rename, hbRen] at hr1
              exact .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm)
                (allSigmaKb_cons (isSigmaKb_of_isSigma0b k rfl) hΔ1) hr1
            · rw [← hbRen]
              exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b k rfl))
          (fun j => if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)
          (fun ext hext j => by
            dsimp only [liKTermPlayVec]
            split
            · rename_i hj
              have h1 := hacc (fun q => if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm)
                (fun q => by simp [q.2]) ⟨j.1, hj⟩
              rw [h1, liKTermPlayVec_rename]
              have hmatch : ∀ (t : Nat) (ht : t ≤ r) (u : Fin t),
                  liKTermPlayVec I pMap1
                    (fun q => (if hq : q.1 < r then wPre ⟨q.1, hq⟩ else zeroTerm).rename Fin.succ)
                    t (by omega) u =
                  liKTermPlayVec I pMap1 ext t (by omega) u := by
                intro t; induction t with
                | zero => intro _ u; exact Fin.elim0 u
                | succ t' iht =>
                    intro ht u; dsimp only [liKTermPlayVec]
                    split
                    · exact iht (Nat.le_of_succ_le ht) _
                    · split
                      · have hlt : t' < r := by omega
                        have hq := hext ⟨t', by omega⟩; dsimp only [wPre1] at hq
                        simp only [hlt, ↓reduceDIte] at hq ⊢; exact hq.symm
                      · congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
                        split
                        · exact iht (Nat.le_of_succ_le ht) _
                        · rfl
              exact hmatch r (Nat.le_refl r) ⟨j.1, hj⟩
            · have hlast := hext ⟨r, by omega⟩; dsimp only [wPre1] at hlast
              simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast; exact hlast.symm)
        rw [← haRen, ← hbRen] at hRec
        exact .weaken (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
          (fun _ hm => hm) hΔ1 hRec
      · simp only [hev, ↓reduceIte]
        let rFin : Fin k := ⟨r, by omega⟩
        let mv : PV1Term false c := I.termStratAt pMap rFin (liKPadPrefix k acc)
        have hbodyRk : IsPiKb (k - 1) (liKWinFormAux I m (r + 1) (by omega)
            (fun j => (pMap j).rename Fin.succ) ((I.aBound.subst pMap).rename Fin.succ)
            ((I.bBound.subst pMap).rename Fin.succ)
            (fun j => if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)) = true :=
          isPiKb_mono (by omega)
            (isPiKb_succ_of_isSigmaKb ((liKWinFormAux_rank I m (r + 1) (by omega) _ _ _ _).1 (by omega)))
        apply LKBProof.allBL mv (by omega) hbodyRk hΔ (lik_termStratAt_le hΔ I pMap rFin _)
        rw [liKWinFormAux_subst]
        have hEq1 : (fun j => ((pMap j).rename Fin.succ).subst (substOne mv)) = pMap := by
          funext j; exact pv1Term_substOne_rename_pub (pMap j) mv
        have hEqA : ((I.aBound.subst pMap).rename Fin.succ).subst (substOne mv) =
            I.aBound.subst pMap := pv1Term_substOne_rename_pub _ mv
        have hEqB : ((I.bBound.subst pMap).rename Fin.succ).subst (substOne mv) =
            I.bBound.subst pMap := pv1Term_substOne_rename_pub _ mv
        rw [hEq1, hEqA, hEqB]
        exact liK_term_deriv hk I m (r + 1) (by omega) Γ Δ hΔ pMap hTermMem
          (fun j : Fin (r + 1) => if hj : j.1 < r then wPre ⟨j.1, hj⟩ else zeroTerm)
          (fun j => by
            split
            · exact hwPre _
            · exact lkb_zeroLe hΔ (I.bBound.subst pMap))
          (fun j => ((if hj : j.1 < r then (acc ⟨j.1, hj⟩).rename Fin.succ else .var 0)).subst
            (substOne mv))
          (fun ext hext j => by
            dsimp only [liKTermPlayVec]
            split
            · rename_i hj
              rw [pv1Term_substOne_rename_pub]
              exact hacc ext (fun q => by simpa [q.2] using hext ⟨q.1, by omega⟩) ⟨j.1, hj⟩
            · simp only [PV1Term.subst, substOne, Fin.cases_zero, hev, ↓reduceIte, mv]
              congr 1; dsimp only [liKPadPrefix]; congr 1; funext q
              split
              · exact hacc ext (fun q' => by simpa [q'.2] using hext ⟨q'.1, by omega⟩) _
              · rfl)

/-- **All-`k` First-Order `T^k_2` Provability of `LI_k` (`tk2_proves_liK`):**
For every `k ≥ 1`, every `k`-dimensional `PV1LIKInstance k ctx` is provably total in Buss's
`T^k_2` (`Ti2Proof k [] [I.totalityBussForm]`) via genuine `k`-alternating linear `Σ_k^b-IND`. -/
theorem tk2_proves_liK {k ctx : Nat} (hk : 1 ≤ k) (I : PV1LIKInstance k ctx) :
    Ti2Proof k [] [I.totalityBussForm] := by
  let Δ : List (BussForm ctx) := [I.initFailBuss, I.stepFailBuss, I.termFailBuss]
  have h1 : IsSigmaKb k I.initFailBuss = true :=
    isSigmaKb_mono hk (exBMovesAux_isSigma1b I.initFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _)
  have h2 : IsSigmaKb k I.stepFailBuss = true := by
    apply isSigmaKb_mono hk
    dsimp only [PV1LIKInstance.stepFailBuss]; rw [isSigmaKb_exB_succ_eq]
    exact exBMovesAux_isSigma1b I.stepFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
  have h3 : IsSigmaKb k I.termFailBuss = true :=
    isSigmaKb_mono hk (exBMovesAux_isSigma1b I.termFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _)
  have hΔ : AllSigmaKb k Δ := fun φ hφ => by
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> assumption
  let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let Φ : BussForm (ctx + 1) :=
    liKWinFormAux I k 0 (Nat.add_zero k) p1 (.var 0) (I.bBound.subst p1) Fin.elim0
  have hΦ : IsSigmaKb k Φ = true :=
    (liKWinFormAux_rank I k 0 (Nat.add_zero k) p1 (.var 0) (I.bBound.subst p1) Fin.elim0).1 rfl
  have hClean : Ti2Proof k [] Δ := by
    have hInd : Ti2Proof k [] (Φ.subst (substOne I.aBound) :: Δ) := by
      apply LKBProof.ind Φ I.aBound rfl hΦ hΔ
      · dsimp only [Φ]; rw [liKWinFormAux_subst]
        have hp0 : (fun j : Fin ctx => (p1 j).subst (substOne zeroTerm)) = PV1Term.var := rfl
        have hb0 : (I.bBound.subst p1).subst (substOne zeroTerm) = I.bBound.subst PV1Term.var := by
          rw [pv1Term_subst_subst_pub]; rfl
        have he0 : (fun j : Fin 0 => (Fin.elim0 j : PV1Term false (ctx + 1)).subst (substOne zeroTerm)) =
            Fin.elim0 := funext (fun j => Fin.elim0 j)
        rw [hp0, hb0, he0]
        exact liK_init_deriv hk I k 0 (Nat.add_zero k) [] Δ hΔ PV1Term.var
          (by rw [bussForm_subst_id_pub]; exact List.mem_cons_self) Fin.elim0 (fun j => Fin.elim0 j)
          (fun j => Fin.elim0 j) (fun _ _ j => Fin.elim0 j)
      · have hΔ1 : AllSigmaKb k (Δ.map (·.rename Fin.succ)) := allSigmaKb_map_rename Fin.succ hΔ
        dsimp only [Φ]; rw [liKWinFormAux_subst]
        have hpS : (fun j : Fin ctx => (p1 j).subst (substZeroInPlace (succTerm (.var 0)))) = p1 := rfl
        have hbS : (I.bBound.subst p1).subst (substZeroInPlace (succTerm (.var 0))) =
            I.bBound.subst p1 := by rw [pv1Term_subst_subst_pub]; rfl
        have ha1 : I.aBound.subst p1 = I.aBound.rename Fin.succ := pv1Term_subst_var_pub Fin.succ I.aBound
        have heS : (fun j : Fin 0 => (Fin.elim0 j : PV1Term false (ctx + 1)).subst
            (substZeroInPlace (succTerm (.var 0)))) = Fin.elim0 := funext (fun j => Fin.elim0 j)
        rw [hpS, hbS, heS]
        have hStep := liK_step_deriv hk I k 0 (Nat.add_zero k)
          [.le (succTerm (.var 0)) (I.aBound.rename Fin.succ)] (Δ.map (·.rename Fin.succ))
          hΔ1 p1 (.var 0)
          (by
            rw [bussForm_subst_var_pub Fin.succ]
            exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (by rw [ha1]; exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b k rfl))
          Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
          (fun _ _ j => Fin.elim0 j) (fun _ _ j => Fin.elim0 j)
        exact .weaken (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h'')
          (fun _ hm => hm)
          (allSigmaKb_cons ((liKWinFormAux_rank I k 0 (Nat.add_zero k) p1 (succTerm (.var 0))
            (I.bBound.subst p1) Fin.elim0).1 rfl) hΔ1) hStep
    apply LKBProof.cut (Φ.subst (substOne I.aBound)) (by rw [isSigmaKb_subst]; exact hΦ) hInd
    dsimp only [Φ]; rw [liKWinFormAux_subst]
    have hpA : (fun j : Fin ctx => (p1 j).subst (substOne I.aBound)) = PV1Term.var := rfl
    have hbA : (I.bBound.subst p1).subst (substOne I.aBound) = I.bBound.subst PV1Term.var := by
      rw [pv1Term_subst_subst_pub]; rfl
    have haA : I.aBound = I.aBound.subst PV1Term.var := by
      change I.aBound = I.aBound.subst (fun i => .var (id i))
      rw [pv1Term_subst_var_pub, pv1Term_rename_id_pub]
    have heA : (fun j : Fin 0 => (Fin.elim0 j : PV1Term false (ctx + 1)).subst (substOne I.aBound)) =
        Fin.elim0 := funext (fun j => Fin.elim0 j)
    rw [hpA, hbA, heA]
    change Ti2Proof k
      (liKWinFormAux I k 0 (Nat.add_zero k) PV1Term.var I.aBound (I.bBound.subst PV1Term.var)
        Fin.elim0 :: []) Δ
    rw [haA]
    exact liK_term_deriv hk I k 0 (Nat.add_zero k) [] Δ hΔ PV1Term.var
      (by rw [bussForm_subst_id_pub]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun _ _ j => Fin.elim0 j)
  have hStep1 : Ti2Proof k [] [I.stepFailBuss, I.termFailBuss, I.initFailBuss] :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h'' with rfl | h'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases h''') hΔ hClean
  have hStep2 : Ti2Proof k [] [.disj I.stepFailBuss I.termFailBuss, I.initFailBuss] := .disjR hStep1
  have h23 : IsSigmaKb k (.disj I.stepFailBuss I.termFailBuss) = true := by
    rw [isSigmaKb_disj_eq, h2, h3]; rfl
  have hStep3 : Ti2Proof k [] [I.initFailBuss, .disj I.stepFailBuss I.termFailBuss] :=
    .weaken (fun _ h => h) (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact List.mem_cons_self
          · cases h'')
      (allSigmaKb_cons h23 (allSigmaKb_cons h1 (allSigmaKb_nil k ctx))) hStep2
  exact .disjR hStep3

/-- **All-`k` First-Order `S^{k+1}_2` Provability of `LI_k` (`sk12_proves_liK`):**
For every `k ≥ 1`, every `k`-dimensional `PV1LIKInstance k ctx` is provably total in `S^{k+1}_2`
(`Si2Proof (k + 1) [] [I.totalityBussForm]`) via `T^k_2 ⊆ S^{k+1}_2`. -/
theorem sk12_proves_liK {k ctx : Nat} (hk : 1 ≤ k) (I : PV1LIKInstance k ctx) :
    Si2Proof (k + 1) [] [I.totalityBussForm] :=
  ti2_to_si2_succ (tk2_proves_liK hk I)

/-- First-order Gentzen sequent calculus **`PV₁ + LI_k` (`PV1PlusLIKProof k`)**: extends `PV₁`
(`LKBProof .pind 1 0`) with the multi-use `k`-dimensional local-improvement totality axiom schema
`liKAx` under arbitrary `PV₁` substitutions and full `Σ^b_k` cut/logical closure. -/
inductive PV1PlusLIKProof (k : Nat) :
    ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | pv1Base {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      LKBProof .pind 1 0 Γ Δ → PV1PlusLIKProof k Γ Δ
  | liKAx {ic ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (I : PV1LIKInstance k ic) (σ : Fin ic → PV1Term false ctx) :
      I.totalityBussForm.subst σ ∈ Δ → PV1PlusLIKProof k Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → AllSigmaKb k Δ₁ →
      PV1PlusLIKProof k Γ₁ Δ₁ → PV1PlusLIKProof k Γ₂ Δ₂
  | cutSigmaKb {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigmaKb k A = true → PV1PlusLIKProof k Γ (A :: Δ) → PV1PlusLIKProof k (A :: Γ) Δ →
      PV1PlusLIKProof k Γ Δ
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusLIKProof k (φ :: ψ :: Γ) Δ → PV1PlusLIKProof k (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigmaKb k Δ → PV1PlusLIKProof k Γ (φ :: Δ) → PV1PlusLIKProof k Γ (ψ :: Δ) →
      PV1PlusLIKProof k Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigmaKb k φ = true → IsSigmaKb k ψ = true →
      PV1PlusLIKProof k (φ :: Γ) Δ → PV1PlusLIKProof k (ψ :: Γ) Δ →
      PV1PlusLIKProof k (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusLIKProof k Γ (φ :: ψ :: Δ) → PV1PlusLIKProof k Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true → PV1PlusLIKProof k Γ (φ :: Δ) → PV1PlusLIKProof k (ψ :: Γ) Δ →
      PV1PlusLIKProof k (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true → PV1PlusLIKProof k (φ :: Γ) (ψ :: Δ) →
      PV1PlusLIKProof k Γ (.impl φ ψ :: Δ)
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)} :
      PV1PlusLIKProof k (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) → PV1PlusLIKProof k (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
      (u : PV1Term false ctx) :
      AllSigmaKb k Δ → PV1PlusLIKProof k Γ (.le u t :: Δ) →
      PV1PlusLIKProof k Γ (φ.subst (substOne u) :: Δ) → PV1PlusLIKProof k Γ (.exB t φ :: Δ)
  | pindSigma0b {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma0b φ = true → AllSigmaKb k Δ →
      PV1PlusLIKProof k Γ (φ.subst (substOne zeroTerm) :: Δ) →
      PV1PlusLIKProof k (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) → PV1PlusLIKProof k Γ (φ.subst (substOne t) :: Δ)

/-- **All-`k` First-Order Containment `PV₁ + LI_k ⊆ T^k_2` (`pv1PlusLIK_to_tk2`):**
For every `k ≥ 1`, every `PV₁ + LI_k` derivation embeds constructively into `T^k_2`. -/
theorem pv1PlusLIK_to_tk2 {k ctx : Nat} (hk : 1 ≤ k) {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIKProof k Γ Δ) : Ti2Proof k Γ Δ := by
  induction π with
  | pv1Base h => exact si2_to_ti2 (lkb_mono (by omega) (by omega) h)
  | liKAx I σ hmem =>
      have htot := lkb_subst (tk2_proves_liK hk I) σ
      have h1 : IsSigmaKb k (I.totalityBussForm.subst σ) = true := by
        rw [isSigmaKb_subst]
        have hi1 : IsSigmaKb 1 I.initFailBuss = true :=
          exBMovesAux_isSigma1b I.initFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
        have hi2 : IsSigmaKb 1 I.stepFailBuss = true := by
          dsimp only [PV1LIKInstance.stepFailBuss]; rw [isSigmaKb_exB_succ_eq]
          exact exBMovesAux_isSigma1b I.stepFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
        have hi3 : IsSigmaKb 1 I.termFailBuss = true :=
          exBMovesAux_isSigma1b I.termFailMat (fun _ _ _ => rfl) k 0 (Nat.add_zero k) _ _ _ _
        have htot1 : IsSigmaKb 1 I.totalityBussForm = true := by
          dsimp only [PV1LIKInstance.totalityBussForm]
          rw [isSigmaKb_disj_eq, isSigmaKb_disj_eq, hi1, hi2, hi3]; rfl
        exact isSigmaKb_mono hk htot1
      exact .weaken (fun _ h => by cases h)
        (fun _ h => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; exact h ▸ hmem)
        (allSigmaKb_cons h1 (allSigmaKb_nil k _)) htot
  | weaken hG hD hΔ _ ih => exact .weaken hG hD hΔ ih
  | cutSigmaKb A hA _ _ ih₁ ih₂ => exact .cut A hA ih₁ ih₂
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih₁ ih₂ => exact .conjR hΔ ih₁ ih₂
  | disjL h₁ h₂ _ _ ih₁ ih₂ => exact .disjL h₁ h₂ ih₁ ih₂
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih₁ ih₂ => exact .implL (isLowerKb_of_isSigma0b k h0) ih₁ ih₂
  | implR h0 _ ih => exact .implR (isLowerKb_of_isSigma0b k h0) ih
  | exBL _ ih => exact .exBL (by omega) ih
  | exBR u hΔ _ _ ih₁ ih₂ => exact .exBR u (by omega) hΔ ih₁ ih₂
  | pindSigma0b φ t h0 hΔ _ _ ih₀ ihstep =>
      exact ti2_pind_derived φ t (isSigmaKb_of_isSigma0b k h0) hΔ ih₀ ihstep

/-- Every `PV₁ + LI_k` derivation embeds into `S^{k+1}_2` via `T^k_2 ⊆ S^{k+1}_2`. -/
theorem pv1PlusLIK_to_sk12 {k ctx : Nat} (hk : 1 ≤ k) {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIKProof k Γ Δ) : Si2Proof (k + 1) Γ Δ :=
  ti2_to_si2_succ (pv1PlusLIK_to_tk2 hk π)

/-- Standard-model soundness of `PV₁ + LI_k` in `Nat` (`k ≥ 1`). -/
theorem pv1PlusLIK_sound {k ctx : Nat} (hk : 1 ≤ k) {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusLIKProof k Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat ρ Γ) : AnySat ρ Δ :=
  lkb_sound (pv1PlusLIK_to_tk2 hk π) ρ hΓ

/-! ## Section 2: First-Order Beckmann–Buss Witnessing (`T¹₂ ↔ LLI`, `T²₂ ↔ LI ≡ CPLS`) -/

/-- **`T¹₂` `Σ₁ᵇ`-Witnessing by Local Minimization (`t12_sigma1b_witnessed_by_lmin`):**
Every `T¹₂`-provable bounded existential `[] ⊢ [∃ y ≤ b(ρ), φ(y, ρ)]` (`φ ∈ Σ₁ᵇ`) is constructively
witnessed by a `PV1LMinInstance ctx` together with a `PV₁` witness-recovery function compiling to a
clocked `BinaryMachine` (`BMPolyTimeFn`). -/
theorem t12_sigma1b_witnessed_by_lmin {ctx : Nat} {b : PV1Term false ctx}
    {φ : Sigma1bFormula (ctx + 1)} (π : T12Proof [] [.bEx b φ]) :
    ∃ (I : PV1LMinInstance ctx) (witMap : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.IsSolution ρ sol →
        evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ b ∧
        evalSigma1b (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) φ) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w))) := by
  obtain ⟨P, hP⟩ := t12_sigma1b_witnessing_pls π
  refine ⟨plsToLMin P, P.proj.toFunc, fun ρ sol hsol => ?_,
    pv1_to_bmPolyTimeFn P.proj.toFunc⟩
  have hsol' : (plsToLMin P).toSearchProblem.IsSolution ρ sol :=
    ((plsToLMin P).toSearchProblem_isSolution_iff ρ sol).mpr hsol
  have hopt := (plsToSearchProblem_isSolution_iff P ρ sol).mp
    ((pls_reduces_to_lmin P).sound ρ sol hsol')
  rw [evalPV1Pure_toFunc]
  exact hP ρ sol hopt

/-- **`T¹₂` `Σ₁ᵇ`-Witnessing by Linear Local Improvement (`t12_sigma1b_witnessed_by_lli`):**
Every `T¹₂`-provable bounded existential `[] ⊢ [∃ y ≤ b(ρ), φ(y, ρ)]` (`φ ∈ Σ₁ᵇ`) is constructively
witnessed by a `PV1LLIInstance ctx` together with a `PV₁` witness-recovery function compiling to a
clocked `BinaryMachine` (`BMPolyTimeFn`). -/
theorem t12_sigma1b_witnessed_by_lli {ctx : Nat} {b : PV1Term false ctx}
    {φ : Sigma1bFormula (ctx + 1)} (π : T12Proof [] [.bEx b φ]) :
    ∃ (I : PV1LLIInstance ctx) (witMap : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.toSearchProblem.IsSolution ρ sol →
        evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ b ∧
        evalSigma1b (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) φ) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w))) := by
  obtain ⟨P, hP⟩ := t12_sigma1b_witnessing_pls π
  let red := pls_reduces_to_lli P
  let wMap : PV1Func false (ctx + 1) :=
    .comp P.proj.toFunc (Fin.cases red.witMap (fun j => .proj j.succ))
  refine ⟨lminToLLI (plsToLMin P), wMap, fun ρ sol hsol => ?_,
    pv1_to_bmPolyTimeFn wMap⟩
  have hopt := (plsToSearchProblem_isSolution_iff P ρ _).mp (red.sound ρ sol hsol)
  have hEval : evalPV1Pure wMap (consEnv sol ρ) =
      evalTermPure (consEnv (evalPV1Pure red.witMap (consEnv sol ρ)) ρ) P.proj := by
    dsimp only [wMap]
    rw [evalPV1Pure_comp, evalPV1Pure_toFunc]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  rw [hEval]
  exact hP ρ _ hopt

/-- Every `T¹₂`-provable `PV1SearchProblem` many-one reduces in `PV₁` to a `PV1LMinInstance`. -/
theorem t12_search_manyOneReduces_to_lmin {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : T12Proof [] [R.toSigma1b]) :
    ∃ I : PV1LMinInstance ctx, Nonempty (ManyOneReduces R I.toSearchProblem) := by
  obtain ⟨P, ⟨r1⟩⟩ := t12_iff_pls_bridge.2.1 R π
  exact ⟨plsToLMin P, ⟨r1.trans (pls_reduces_to_lmin P)⟩⟩

/-- Every `T¹₂`-provable `PV1SearchProblem` many-one reduces in `PV₁` to a `PV1LLIInstance`. -/
theorem t12_search_manyOneReduces_to_lli {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : T12Proof [] [R.toSigma1b]) :
    ∃ I : PV1LLIInstance ctx, Nonempty (ManyOneReduces R I.toSearchProblem) := by
  obtain ⟨P, ⟨r1⟩⟩ := t12_iff_pls_bridge.2.1 R π
  exact ⟨lminToLLI (plsToLMin P), ⟨r1.trans (pls_reduces_to_lli P)⟩⟩

/-- **Bidirectional `T¹₂ ↔ PV₁ + LLI` Characterization (`t12_iff_pv1_plus_lli_sigma1b`):**
Unites:
1. Provability of `PV1LLIInstance` and `PV1LMinInstance` totality in `PV₁ + LLI` / `PV₁ + LMIN`,
   `T¹₂`, and `S²₂`, plus constructive choice-free totality;
2. Theory embeddings `PV₁ + LMIN ⊆ T¹₂` and `PV₁ + LLI ⊆ T¹₂`;
3. `T¹₂` `∀Σ₁ᵇ`-witnessing by `PV1LLIInstance` with `BMPolyTimeFn` recovery;
4. Syntactic `PV₁` many-one reductions from every `T¹₂`-provable `PV1SearchProblem` to `LLI`. -/
theorem t12_iff_pv1_plus_lli_sigma1b :
    (∀ {ctx : Nat} (I : PV1LLIInstance ctx),
      PV1PlusLIProof .lli [] [I.totalityBussForm] ∧
      Ti2Proof 1 [] [I.totalityBussForm] ∧
      Si2Proof 2 [] [I.totalityBussForm] ∧
      (∀ ρ : Fin ctx → Nat, ∃ sol : Nat, I.IsSolution ρ sol)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      PV1PlusLIProof .lli Γ Δ → Ti2Proof 1 Γ Δ) ∧
    (∀ {ctx : Nat} {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)},
      T12Proof [] [.bEx b φ] →
      ∃ (I : PV1LLIInstance ctx) (witMap : PV1Func false (ctx + 1)),
        (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.toSearchProblem.IsSolution ρ sol →
          evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ b ∧
          evalSigma1b (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) φ) ∧
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (R : PV1SearchProblem ctx), T12Proof [] [R.toSigma1b] →
      ∃ I : PV1LLIInstance ctx, Nonempty (ManyOneReduces R I.toSearchProblem)) := by
  refine ⟨fun I => ?_, fun π => pv1PlusLLI_to_t12 π,
    fun π => t12_sigma1b_witnessed_by_lli π, fun R π => t12_search_manyOneReduces_to_lli R π⟩
  refine ⟨?_, t12_proves_lli I, s22_proves_lli I, fun ρ =>
    ⟨I.encodeSolution ρ (lli_total (I.toAbstract ρ)),
      (I.encodeSolution_spec ρ (lli_total (I.toAbstract ρ))).2⟩⟩
  have hid : I.totalityBussForm.subst PV1Term.var = I.totalityBussForm :=
    bussForm_subst_id_pub I.totalityBussForm
  exact hid ▸ PV1PlusLIProof.lliAx rfl I PV1Term.var List.mem_cons_self

/-- **`T²₂` `Σ₁ᵇ`-Witnessing by 2D Local Improvement (`t22_sigma1b_witnessed_by_li`):**
Every `T²₂`-provable `∀Σ₁ᵇ` sentence `[] ⊢ [∃ z ≤ t(ρ), θ(z, ρ)]` is constructively witnessed by
a single `PV1LIInstance ctx` together with a `PV₁` witness-recovery function compiling to a clocked
`BinaryMachine` (`BMPolyTimeFn`). -/
theorem t22_sigma1b_witnessed_by_li {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (hθ : IsSigma1b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) :
    ∃ (I : PV1LIInstance ctx) (witMap : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.toSearchProblem.IsSolution ρ sol →
        evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ t ∧
        Sat (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) θ) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w))) := by
  obtain ⟨C, cwMap, hwit, _⟩ := t22_sigma1b_witnessed_by_cpls hθ π
  let red := cpls_reduces_to_li C
  let wMap : PV1Func false (ctx + 1) :=
    .comp cwMap (Fin.cases red.witMap (fun j => .proj j.succ))
  refine ⟨cplsToLI C, wMap, fun ρ sol hsol => ?_, pv1_to_bmPolyTimeFn wMap⟩
  have hcSol := (C.toSearchProblem_isSolution_iff ρ _).mp (red.sound ρ sol hsol)
  have hEval : evalPV1Pure wMap (consEnv sol ρ) =
      evalPV1Pure cwMap (consEnv (evalPV1Pure red.witMap (consEnv sol ρ)) ρ) := by
    dsimp only [wMap]
    rw [evalPV1Pure_comp]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  rw [hEval]
  exact hwit ρ _ hcSol.2

/-- **Syntactic `PV₁` Many-One Reduction `T²₂ → LI` (`t22_sigma0b_manyOneReduces_to_li`):**
Every `T²₂`-provable total `TFNP` search problem `∃ z ≤ t(ρ), θ(z, ρ)` (`θ ∈ Σ₀ᵇ`) many-one
reduces in `PV₁` to an explicit `PV1LIInstance`. -/
theorem t22_sigma0b_manyOneReduces_to_li {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (h0 : IsSigma0b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) :
    ∃ I : PV1LIInstance ctx,
      Nonempty (ManyOneReduces (sigma0bTheoremToSearchProblem h0 π) I.toSearchProblem) := by
  obtain ⟨C, ⟨r1⟩⟩ := t22_sigma0b_manyOneReduces_to_cpls h0 π
  exact ⟨cplsToLI C, ⟨r1.trans (cpls_reduces_to_li C)⟩⟩

/-- **Syntactic `PV₁` Many-One Reduction `T²₂ → PLI` (`t22_sigma0b_manyOneReduces_to_pli`):**
Every `T²₂`-provable `Σ₀ᵇ`-matrix search problem many-one reduces in `PV₁` to `PV1PLIInstance`. -/
theorem t22_sigma0b_manyOneReduces_to_pli {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (h0 : IsSigma0b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) :
    ∃ I : PV1PLIInstance ctx,
      Nonempty (ManyOneReduces (sigma0bTheoremToSearchProblem h0 π) I.toSearchProblem) := by
  obtain ⟨I, ⟨r1⟩⟩ := t22_sigma0b_manyOneReduces_to_li h0 π
  exact ⟨liToPLI I, ⟨r1.trans (li_reduces_to_pli I)⟩⟩

private def bFstTerm {m : Nat} (t : PV1Term false m) : PV1Term false m :=
  .app (fstFn (.proj (0 : Fin 1))) (fun _ => t)

private def bSndTerm {m : Nat} (t : PV1Term false m) : PV1Term false m :=
  .app (sndFn (.proj (0 : Fin 1))) (fun _ => t)

private theorem evalTermPure_bFstTerm {m : Nat} (e : Fin m → Nat) (t : PV1Term false m) :
    evalTermPure e (bFstTerm t) = BussS12Witnessing.fstNat (evalTermPure e t) := by
  change evalPV1Pure (fstFn (.proj (0 : Fin 1))) (fun _ => evalTermPure e t) = _
  rw [evalPV1Pure_fstFn]; rfl

private theorem evalTermPure_bSndTerm {m : Nat} (e : Fin m → Nat) (t : PV1Term false m) :
    evalTermPure e (bSndTerm t) = BussS12Witnessing.sndNat (evalTermPure e t) := by
  change evalPV1Pure (sndFn (.proj (0 : Fin 1))) (fun _ => evalTermPure e t) = _
  rw [evalPV1Pure_sndFn]; rfl

private theorem s2CexBool_exB_zero_false {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat)
    (b : PV1Term false ctx) (ψ : BussForm (ctx + 1))
    (h : s2CexBool ρ w 0 (.exB b ψ) = false) :
    BussS12Witnessing.fstNat w ≤ evalTermPure ρ b ∧
    s2CexBool (consEnv (BussS12Witnessing.fstNat w) ρ) (BussS12Witnessing.sndNat w) 0 ψ = false := by
  change (if BussS12Witnessing.fstNat w ≤ evalTermPure ρ b then
    s2CexBool (consEnv (BussS12Witnessing.fstNat w) ρ) (BussS12Witnessing.sndNat w) 0 ψ
    else decide (0 = 0)) = false at h
  by_cases hle : BussS12Witnessing.fstNat w ≤ evalTermPure ρ b
  · simp only [hle, ite_true] at h; exact ⟨hle, h⟩
  · simp only [hle, ite_false, decide_true] at h; cases h

/-- **Converse Syntactic `PV₁` Reduction `LI ≤_m CPLS` (`li_reduces_to_cpls`):**
Every 2-dimensional `PV1LIInstance ctx` many-one reduces in `PV₁` to an explicit
`PV1CPLSInstance ctx` (extracting a `SeqCPLS` directly from `t22_proves_li I` via
`ti2_sequent_witnessing_seqCpls` and decoding the `s2CexBool` disjunctive witness via `PV₁`). -/
theorem li_reduces_to_cpls {ctx : Nat} (I : PV1LIInstance ctx) :
    ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem C.toSearchProblem) := by
  have htot2 : IsSigmaKb 2 I.totalityBussForm = true :=
    isSigmaKb_succ (by rw [isSigmaKb_one]; exact I.isSigma1b_totalityBussForm)
  obtain ⟨S⟩ := ti2_sequent_witnessing_seqCpls (allSigmaKb_nil 2 ctx)
    (allSigmaKb_cons htot2 (allSigmaKb_nil 2 ctx)) (t22_proves_li I)
  let U := seqCplsToUnlevelled S
  let C := U.toLevelled
  let kTerm : PV1Term false (ctx + 1) := sndTerm U.decodeFromLevelled
  let w0Term : PV1Term false (ctx + 1) :=
    .app S.leafWit (Fin.cases kTerm (Fin.cases zeroTerm (fun j => .var j.succ)))
  let tag0 := bFstTerm w0Term
  let w1 := bSndTerm w0Term
  let y1 := bFstTerm w1
  let tag23 := bFstTerm w1
  let w23 := bSndTerm w1
  let i2 := bFstTerm w23
  let x2 := bFstTerm (bSndTerm w23)
  let y2 := bFstTerm (bSndTerm (bSndTerm w23))
  let x3 := bFstTerm w23
  let witT : PV1Term false (ctx + 1) :=
    iteTerm (eqBTerm tag0 zeroTerm)
      (pairTerm zeroTerm y1)
      (iteTerm (eqBTerm tag23 zeroTerm)
        (pairTerm oneTerm (pairTerm i2 (pairTerm x2 y2)))
        (pairTerm twoTerm x3))
  refine ⟨C, ⟨{
    instMap := fun j => .proj j
    witMap := witT.toFunc
    sound := fun ρ sol hsol => by
      have hsol' := (C.toSearchProblem_isSolution_iff ρ sol).mp hsol
      have hdec := (U.decodeFromLevelled_spec ρ sol hsol'.2).2
      have hsp := seqCplsToUnlevelled_spec S ρ (evalTermPure (consEnv sol ρ) U.decodeFromLevelled) hdec
      set k := sndNat (evalTermPure (consEnv sol ρ) U.decodeFromLevelled)
      set w0 := evalPV1Pure S.leafWit (consEnv k (consEnv 0 ρ))
      have hw0Eq : evalTermPure (consEnv sol ρ) w0Term = w0 := by
        change evalPV1Pure S.leafWit
          (fun j => evalTermPure (consEnv sol ρ)
            (Fin.cases kTerm (Fin.cases zeroTerm (fun q => .var q.succ)) j)) = _
        congr 1; funext j
        cases j using Fin.cases with
        | zero => simp [kTerm, k]
        | succ j1 => cases j1 using Fin.cases <;> simp [evalTermPure_zeroTerm]
      have hc0 : s2CexBool ρ w0 0 (.disj I.type1Buss (.disj I.type2Buss I.type3Buss)) = false :=
        hsp.2.2
      change (if BussS12Witnessing.fstNat w0 = 0 then
          s2CexBool ρ (BussS12Witnessing.sndNat w0) 0 I.type1Buss
        else s2CexBool ρ (BussS12Witnessing.sndNat w0) 0 (.disj I.type2Buss I.type3Buss)) = false at hc0
      rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
      have heq_ev : ∀ {c : Nat} (e : Fin c → Nat) (t : PV1Term false c),
          BussS12Witnessing.evalTermPure e t = evalTermPure e t := fun _ _ => rfl
      by_cases ht0 : BussS12Witnessing.fstNat w0 = 0
      · simp only [ht0, ite_true] at hc0
        obtain ⟨hy, hneg⟩ := s2CexBool_exB_zero_false ρ (BussS12Witnessing.sndNat w0) _ _ hc0
        have hsat := s2CexBool_sigma1b_zero_false_implies_sat _ _ _ rfl hneg
        have hbf : (I.toAbstract ρ).board 0 (I.toAbstract ρ).initX
            (BussS12Witnessing.fstNat (BussS12Witnessing.sndNat w0)) = false := by
          simp only [Sat, PV1LIInstance.boardBuss, heq_ev, evalTermPure_oneTerm,
            evalTermPure_subst] at hsat
          refine decide_eq_false fun heq => hsat (Eq.trans ?_ heq)
          congr 1; funext j
          cases j using Fin.cases with
          | zero => rfl
          | succ j1 =>
              cases j1 using Fin.cases with
              | zero => exact evalTermPure_weaken _ ρ I.initX
              | succ j2 => cases j2 using Fin.cases <;> simp [evalTermPure_zeroTerm]
        let s : LISolution (I.toAbstract ρ) :=
          .initFail (BussS12Witnessing.fstNat (BussS12Witnessing.sndNat w0)) hy hbf
        have hout : evalTermPure (consEnv sol ρ) witT = I.encodeSolution ρ s := by
          simp only [witT, tag0, w1, y1, evalTermPure_iteTerm, evalTermPure_eqBTerm,
            evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_bFstTerm,
            evalTermPure_bSndTerm, hw0Eq, ht0, ↓reduceIte, Nat.one_ne_zero]
          rfl
        rw [hout]; exact I.encodeSolution_spec ρ s
      · simp only [ht0, ite_false] at hc0
        set w1v := BussS12Witnessing.sndNat w0
        change (if BussS12Witnessing.fstNat w1v = 0 then
            s2CexBool ρ (BussS12Witnessing.sndNat w1v) 0 I.type2Buss
          else s2CexBool ρ (BussS12Witnessing.sndNat w1v) 0 I.type3Buss) = false at hc0
        by_cases ht23 : BussS12Witnessing.fstNat w1v = 0
        · simp only [ht23, ite_true] at hc0
          set w2v := BussS12Witnessing.sndNat w1v
          obtain ⟨_, hm1⟩ := s2CexBool_exB_zero_false ρ w2v _ _ hc0
          obtain ⟨hx, hm2⟩ := s2CexBool_exB_zero_false _ (BussS12Witnessing.sndNat w2v) _ _ hm1
          obtain ⟨hy, hm3⟩ := s2CexBool_exB_zero_false _
            (BussS12Witnessing.sndNat (BussS12Witnessing.sndNat w2v)) _ _ hm2
          have hsat := s2CexBool_sigma1b_zero_false_implies_sat _ _ _ rfl hm3
          set iv := BussS12Witnessing.fstNat w2v
          set xv := BussS12Witnessing.fstNat (BussS12Witnessing.sndNat w2v)
          set yv := BussS12Witnessing.fstNat (BussS12Witnessing.sndNat (BussS12Witnessing.sndNat w2v))
          have hxLe : xv ≤ evalTermPure ρ I.bBound := by
            simpa only [evalTermPure_weaken] using hx
          have hyLe : yv ≤ evalTermPure ρ I.cBound := by
            simpa only [evalTermPure_weaken] using hy
          have hia : iv + 1 ≤ evalTermPure ρ I.aBound := by
            have h := hsat.1
            simp only [Sat] at h
            rw [evalTermPure_succTerm] at h
            simpa [heq_ev, evalTermPure_weaken] using h
          have hprev : (I.toAbstract ρ).board iv xv ((I.toAbstract ρ).stepY iv xv yv) = true := by
            have h := hsat.2.1
            simp only [Sat, PV1LIInstance.boardBuss, PV1LIInstance.stepYAt, heq_ev,
              evalTermPure_oneTerm, evalTermPure_subst] at h
            refine decide_eq_true (Eq.trans ?_ h)
            congr 1; funext j
            cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, consEnv_zero, evalTermPure_subst, PV1LIInstance.toAbstract]
                congr 1; funext q
                cases q using Fin.cases with
                | zero => rfl
                | succ q1 =>
                    cases q1 using Fin.cases with
                    | zero => rfl
                    | succ q2 => cases q2 using Fin.cases <;> rfl
            | succ j1 =>
                cases j1 using Fin.cases with
                | zero => rfl
                | succ j2 => cases j2 using Fin.cases <;> rfl
          have hnext : (I.toAbstract ρ).board (iv + 1) ((I.toAbstract ρ).stepX iv xv) yv = false := by
            have h := hsat.2.2
            simp only [Sat, PV1LIInstance.boardBuss, PV1LIInstance.stepXAt, heq_ev,
              evalTermPure_oneTerm, evalTermPure_subst] at h
            refine decide_eq_false fun heq => h (Eq.trans ?_ heq)
            congr 1; funext j
            cases j using Fin.cases with
            | zero => rfl
            | succ j1 =>
                cases j1 using Fin.cases with
                | zero =>
                    simp only [Fin.cases_succ, Fin.cases_zero, consEnv_succ, consEnv_zero,
                      evalTermPure_subst, PV1LIInstance.toAbstract]
                    congr 1; funext q
                    cases q using Fin.cases with
                    | zero => rfl
                    | succ q1 => cases q1 using Fin.cases <;> rfl
                | succ j2 =>
                    cases j2 using Fin.cases with
                    | zero => simp [evalTermPure_succTerm]
                    | succ j3 => rfl
          let s : LISolution (I.toAbstract ρ) := .stepFail iv xv yv hia hxLe hyLe hprev hnext
          have ht23' : BussS12Witnessing.fstNat (BussS12Witnessing.sndNat w0) = 0 := ht23
          have hout : evalTermPure (consEnv sol ρ) witT = I.encodeSolution ρ s := by
            simp only [witT, tag0, tag23, w1, w23, i2, x2, y2, evalTermPure_iteTerm,
              evalTermPure_eqBTerm, evalTermPure_pairTerm, evalTermPure_zeroTerm,
              evalTermPure_oneTerm, evalTermPure_bFstTerm, evalTermPure_bSndTerm, hw0Eq, ht0,
              ht23', ↓reduceIte, Nat.one_ne_zero]
            rfl
          rw [hout]; exact I.encodeSolution_spec ρ s
        · simp only [ht23, ite_false] at hc0
          set w3v := BussS12Witnessing.sndNat w1v
          obtain ⟨hx, hbm⟩ := s2CexBool_exB_zero_false ρ w3v _ _ hc0
          have hsat := s2CexBool_sigma1b_zero_false_implies_sat _ _ _ rfl hbm
          set xv := BussS12Witnessing.fstNat w3v
          have hbt : (I.toAbstract ρ).board (I.toAbstract ρ).a xv ((I.toAbstract ρ).termY xv) = true := by
            simp only [Sat, PV1LIInstance.boardBuss, PV1LIInstance.termYAt, heq_ev,
              evalTermPure_oneTerm, evalTermPure_subst] at hsat
            refine decide_eq_true (Eq.trans ?_ hsat)
            congr 1; funext j
            cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, consEnv_zero, evalTermPure_subst, PV1LIInstance.toAbstract]
                congr 1; funext q; cases q using Fin.cases <;> rfl
            | succ j1 =>
                cases j1 using Fin.cases with
                | zero => rfl
                | succ j2 =>
                    cases j2 using Fin.cases with
                    | zero => exact (evalTermPure_weaken _ ρ I.aBound).symm
                    | succ j3 => rfl
          let s : LISolution (I.toAbstract ρ) := .termFail xv hx hbt
          have ht23' : BussS12Witnessing.fstNat (BussS12Witnessing.sndNat w0) ≠ 0 := ht23
          have hout : evalTermPure (consEnv sol ρ) witT = I.encodeSolution ρ s := by
            simp only [witT, tag0, tag23, w1, w23, x3, evalTermPure_iteTerm,
              evalTermPure_eqBTerm, evalTermPure_pairTerm, evalTermPure_zeroTerm,
              evalTermPure_twoTerm, evalTermPure_bFstTerm, evalTermPure_bSndTerm, hw0Eq, ht0,
              ht23', ↓reduceIte]
            rfl
          rw [hout]; exact I.encodeSolution_spec ρ s }⟩⟩

/-- **Exact Bidirectional Equivalence `LI ≡_m CPLS` (`li_equiv_cpls`):**
2-dimensional Local Improvement (`PV1LIInstance`) and Colored Polynomial Local Search
(`PV1CPLSInstance`) are mutually `PV₁` many-one reducible. -/
theorem li_equiv_cpls {ctx : Nat} :
    (∀ I : PV1LIInstance ctx,
      ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem C.toSearchProblem)) ∧
    (∀ C : PV1CPLSInstance ctx,
      Nonempty (ManyOneReduces C.toSearchProblem (cplsToLI C).toSearchProblem)) :=
  ⟨fun I => li_reduces_to_cpls I, fun C => ⟨cpls_reduces_to_li C⟩⟩

/-- **Exact Bidirectional Equivalence `GI_2 ≡_m CPLS` (`gi2_equiv_cpls`):**
Uniting `li_equiv_gi2` and `li_equiv_cpls` closes the four-way equivalence
`CPLS ≡_m LI ≡_m PLI ≡_m GI_2`. -/
theorem gi2_equiv_cpls {ctx : Nat} :
    (∀ G : PV1GIKInstance 2 ctx,
      ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces G.toSearchProblem C.toSearchProblem)) ∧
    (∀ C : PV1CPLSInstance ctx,
      Nonempty (ManyOneReduces C.toSearchProblem (cplsToGI2 C).toSearchProblem)) :=
  ⟨fun G =>
      let ⟨C, ⟨r2⟩⟩ := li_reduces_to_cpls (gi2ToLI G)
      ⟨C, ⟨(gi2_reduces_to_li G).trans r2⟩⟩,
   fun C => ⟨cpls_reduces_to_gi2 C⟩⟩

/-- **Bidirectional `T²₂ ↔ PV₁ + LI` `∀Σ₁ᵇ`-Characterization (`t22_iff_pv1_plus_li_sigma1b`):**
Unites:
1. Provability of `PV1LIInstance` totality in `PV₁ + LI`, `T²₂`, and `S³₂`, plus totality;
2. Theory embeddings `PV₁ + LI ⊆ T²₂ ⊆ S³₂`;
3. `T²₂` `∀Σ₁ᵇ`-witnessing by a single `PV1LIInstance` with `BMPolyTimeFn` recovery;
4. Syntactic `PV₁` many-one reductions from every `T²₂`-provable `Σ₀ᵇ` problem to `LI`;
5. Exact equivalence `CPLS ≡_m LI ≡_m PLI ≡_m GI_2`. -/
theorem t22_iff_pv1_plus_li_sigma1b :
    (∀ {ctx : Nat} (I : PV1LIInstance ctx),
      PV1PlusLIProof .li [] [I.totalityBussForm] ∧
      Ti2Proof 2 [] [I.totalityBussForm] ∧
      Si2Proof 3 [] [I.totalityBussForm] ∧
      (∀ ρ : Fin ctx → Nat, ∃ sol : Nat, I.IsSolution ρ sol)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      PV1PlusLIProof .li Γ Δ → Ti2Proof 2 Γ Δ ∧ Si2Proof 3 Γ Δ) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {θ : BussForm (ctx + 1)},
      IsSigma1b θ = true → Ti2Proof 2 [] [.exB t θ] →
      ∃ (I : PV1LIInstance ctx) (witMap : PV1Func false (ctx + 1)),
        (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.toSearchProblem.IsSolution ρ sol →
          evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ t ∧
          Sat (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) θ) ∧
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {θ : BussForm (ctx + 1)}
      (h0 : IsSigma0b θ = true) (π : Ti2Proof 2 [] [.exB t θ]),
      ∃ I : PV1LIInstance ctx,
        Nonempty (ManyOneReduces (sigma0bTheoremToSearchProblem h0 π) I.toSearchProblem)) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1LIInstance ctx,
        ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem C.toSearchProblem)) ∧
      (∀ C : PV1CPLSInstance ctx,
        Nonempty (ManyOneReduces C.toSearchProblem (cplsToLI C).toSearchProblem))) := by
  refine ⟨fun I => ?_, fun π => ⟨pv1PlusLI_to_t22 π, pv1PlusLI_to_s32 π⟩,
    fun hθ π => t22_sigma1b_witnessed_by_li hθ π, fun h0 π => t22_sigma0b_manyOneReduces_to_li h0 π,
    fun {_ctx} => li_equiv_cpls⟩
  refine ⟨?_, t22_proves_li I, s32_proves_li I, fun ρ =>
    ⟨I.encodeSolution ρ (li_total (I.toAbstract ρ)),
      (I.encodeSolution_spec ρ (li_total (I.toAbstract ρ))).2⟩⟩
  have hid : I.totalityBussForm.subst PV1Term.var = I.totalityBussForm :=
    bussForm_subst_id_pub I.totalityBussForm
  exact hid ▸ PV1PlusLIProof.liAx rfl I PV1Term.var List.mem_cons_self

/-! ## Section 3: Second-Order Local-Improvement Strategy Witnessing & Multi-Cut `V^k` Bridge -/

private theorem nat_exists_least (P : Nat → Bool) :
    ∀ {n : Nat}, (∃ i < n, P i = true) → ∃ i < n, P i = true ∧ ∀ j < i, P j = false := by
  intro n; induction n with
  | zero => rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
      rintro ⟨i, hi, hPi⟩
      by_cases hex : ∃ j < m, P j = true
      · obtain ⟨j, hjm, hPj, hmin⟩ := ih hex
        exact ⟨j, by omega, hPj, hmin⟩
      · have him : i = m := by
          by_contra hne; exact hex ⟨i, by omega, hPi⟩
        subst i
        refine ⟨m, Nat.lt_succ_self m, hPi, fun j hjm => ?_⟩
        cases hPj : P j with
        | false => rfl
        | true => exact False.elim (hex ⟨j, hjm, hPj⟩)

private theorem bb_strDef_eval_closed_num (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true)
    (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) : F.eval ρ₁ σ = F.eval ρ₂ σ := by
  have hl : F.lenTerm.eval ρ₁ σ = F.lenTerm.eval ρ₂ σ :=
    numTerm_freeVarsIn_congr ρ₁ ρ₂ (fun X => (σ X).length) [] F.lenTerm hlen (fun _ h => by cases h)
  dsimp only [SigmaB0StrDef.eval]; rw [hl]
  refine List.map_congr_left fun b _ => ?_
  exact satSigmaB0_freeVarsIn_congr σ F.bitForm [F.bitVar] _ _ hbit fun q hq => by
    rcases List.mem_singleton.mp hq with rfl; simp [updateEnv]

/-- Explicit `V⁰`-backed single `Σ^B_1`-IND derivation (`BBV1IndSpec`) targeting a `Σ^B_1` search
problem `∃ W (|W| = targetLen), targetForm(X, W)`: captures the base, step, and terminal `V0ExtProof`
sequents of a free-cut-free `Σ^B_1`-induction proof together with their `Σ^B_0`-definable witnessing
strategies. -/
structure BBV1IndSpec where
  -- Stage upper bound `a(X)` (depends only on input string `0`, closed in number vars).
  stageBound : NumTerm
  stageBound_str0 : numTermMaxStrVar stageBound = 0
  stageBound_closed : numTermFreeVarsIn [] stageBound = true
  -- Induction witness string length `stateLen(X)`.
  stateLen : NumTerm
  stateLen_str0 : numTermMaxStrVar stateLen = 0
  stateLen_closed : numTermFreeVarsIn [] stateLen = true
  -- Target witness string length `targetLen(X)`.
  targetLen : NumTerm
  targetLen_str0 : numTermMaxStrVar targetLen = 0
  targetLen_closed : numTermFreeVarsIn [] targetLen = true
  -- Stage number variable `sVar`.
  sVar : Nat
  -- Induction matrix `goodForm(sVar, X, Y)` (`Y` = string `1`).
  goodForm : SigmaB0Form
  goodForm_str01 : sigmaB0MaxStrVar goodForm ≤ 1
  goodForm_closed : sigmaB0FreeVarsIn [sVar] goodForm = true
  -- Target matrix `targetForm(X, W)` (`W` = string `1`, closed in number vars).
  targetForm : SigmaB0Form
  targetForm_str01 : sigmaB0MaxStrVar targetForm ≤ 1
  targetForm_closed : sigmaB0FreeVarsIn [] targetForm = true
  -- Base stage-`0` induction witness `initMap(X)` and side target witness `baseWit(X)`.
  initMap : SigmaB0StrDef
  initMap_len : initMap.lenTerm = stateLen
  initMap_str0 : strDefMaxStrVar initMap = 0
  initMap_closed : sigmaB0FreeVarsIn [initMap.bitVar] initMap.bitForm = true
  baseWit : SigmaB0StrDef
  baseWit_len : baseWit.lenTerm = targetLen
  baseWit_str01 : strDefMaxStrVar baseWit ≤ 1
  baseWit_closed : sigmaB0FreeVarsIn [baseWit.bitVar] baseWit.bitForm = true
  -- Step transition `stepMap(sVar, X, Y)` and side target witness `stepWit(sVar, X, Y)`.
  stepMap : SigmaB0StrDef
  stepMap_len : stepMap.lenTerm = stateLen
  stepMap_str01 : strDefMaxStrVar stepMap ≤ 1
  stepMap_bitVar_ne : stepMap.bitVar ≠ sVar
  stepMap_closed : sigmaB0FreeVarsIn [stepMap.bitVar, sVar] stepMap.bitForm = true
  stepWit : SigmaB0StrDef
  stepWit_len : stepWit.lenTerm = targetLen
  stepWit_str01 : strDefMaxStrVar stepWit ≤ 1
  stepWit_bitVar_ne : stepWit.bitVar ≠ sVar
  stepWit_closed : sigmaB0FreeVarsIn [stepWit.bitVar, sVar] stepWit.bitForm = true
  -- Terminal side target witness `termWit(X, Y)`.
  termWit : SigmaB0StrDef
  termWit_len : termWit.lenTerm = targetLen
  termWit_str01 : strDefMaxStrVar termWit ≤ 1
  termWit_closed : sigmaB0FreeVarsIn [termWit.bitVar] termWit.bitForm = true
  -- `V⁰` proof of base sequent: `⊢ good(0, init), target(baseWit)`.
  baseProof : V0ExtProof []
    [(goodForm.substStr 1 initMap).substNum sVar .zero, targetForm.substStr 1 baseWit]
  -- `V⁰` proof of step sequent: `s < a, good(s, Y) ⊢ good(s+1, step(s+1, Y)), target(stepWit(s, Y))`.
  stepProof : V0ExtProof [.lt (.var sVar) stageBound, goodForm]
    [(goodForm.substStr 1 stepMap).substNum sVar (.add (.var sVar) .one),
      targetForm.substStr 1 stepWit]
  -- `V⁰` proof of terminal sequent: `good(a, Y) ⊢ target(termWit(Y))`.
  termProof : V0ExtProof [goodForm.substNum sVar stageBound]
    [targetForm.substStr 1 termWit]

/-- Target `AC0SearchProblem` (`∃ W (|W| ≤ targetLen), |W| = targetLen ∧ targetForm(X, W)`)
of a `BBV1IndSpec`. -/
def BBV1IndSpec.targetProblem (S : BBV1IndSpec) : AC0SearchProblem where
  witLen := S.targetLen
  witLen_str0 := S.targetLen_str0
  ver := .and (.eq (.len 1) S.targetLen) S.targetForm
  ver_str01 := by
    simp only [sigmaB0MaxStrVar, numTermMaxStrVar, S.targetLen_str0]
    have := S.targetForm_str01; omega

/-- Compile a `BBV1IndSpec` directly into a second-order `LLIAC0Instance`. -/
def BBV1IndSpec.toLLIAC0 (S : BBV1IndSpec) : LLIAC0Instance where
  stageBound := S.stageBound
  stageBound_str0 := S.stageBound_str0
  stageBound_closed := S.stageBound_closed
  stateLen := S.stateLen
  stateLen_str0 := S.stateLen_str0
  stateLen_closed := S.stateLen_closed
  sVar := S.sVar
  initMap := S.initMap
  initMap_len := S.initMap_len
  initMap_str0 := S.initMap_str0
  initMap_closed := S.initMap_closed
  stepMap := S.stepMap
  stepMap_len := S.stepMap_len
  stepMap_str01 := S.stepMap_str01
  stepMap_bitVar_ne := S.stepMap_bitVar_ne
  stepMap_closed := S.stepMap_closed
  goodForm := S.goodForm
  goodForm_str01 := S.goodForm_str01
  goodForm_closed := S.goodForm_closed

/-- **Beckmann–Buss Second-Order `Σ^B_1`-IND → `LLI` `AC⁰` Witnessing Compilation
(`bb_v1_ind_witnessed_by_lliAC0`):**
Any `V⁰`-backed single `Σ^B_1`-IND derivation `S : BBV1IndSpec` compiles constructively into
`S.toLLIAC0 : LLIAC0Instance` together with an exact `AC0ManyOneReduces` witness-recovery reduction
from `S.targetProblem` to `S.toLLIAC0.toSearchProblem` (and `V¹`-provable totality of `S.toLLIAC0`). -/
def bb_v1_ind_witnessed_by_lliAC0 (S : BBV1IndSpec) :
    AC0ManyOneReduces S.targetProblem S.toLLIAC0.toSearchProblem :=
  let I := S.toLLIAC0
  let iv := I.stageIdxVar
  let jv := iv + 1
  let bFresh := max jv (max S.baseWit.maxVar (max S.stepWit.maxVar (max S.termWit.maxVar
    (max S.targetLen.maxVar I.exactLenVer.maxVar)))) + 5
  let initFail : SigmaB0Form :=
    .neg ((S.goodForm.substStr 1 S.initMap).substNum S.sVar .zero)
  let stepAt (v : Nat) : SigmaB0Form :=
    .and (S.goodForm.substNum S.sVar (.var v))
      (.neg ((S.goodForm.substStr 1 S.stepMap).substNum S.sVar (.add (.var v) .one)))
  let stepFail : SigmaB0Form := .bEx iv S.stageBound (stepAt iv)
  let bBase : SigmaB0Form := S.baseWit.bitForm.substNum S.baseWit.bitVar (.var bFresh)
  let bStep : SigmaB0Form :=
    (S.stepWit.bitForm.substNum S.stepWit.bitVar (.var bFresh)).substNum S.sVar (.var iv)
  let bTerm : SigmaB0Form := S.termWit.bitForm.substNum S.termWit.bitVar (.var bFresh)
  let stepBranch : SigmaB0Form :=
    .bEx iv S.stageBound (.and (stepAt iv) (.and (.bAll jv (.var iv) (.neg (stepAt jv))) bStep))
  let witDef : SigmaB0StrDef :=
    { lenTerm := S.targetLen
      bitVar := bFresh
      bitForm :=
        .or (.and initFail bBase)
          (.or (.and (.neg initFail) (.and stepFail stepBranch))
            (.and (.neg initFail) (.and (.neg stepFail) bTerm))) }
  { instMap := idStrFn 0
    instMap_str0 := idStrFn_maxStrVar 0
    witMap := strDefToAC0StrFn witDef
    witMap_str01 := by
      rw [strDefToAC0StrFn_maxStrVar]
      have hif : sigmaB0MaxStrVar initFail ≤ 1 := by
        have h1 := sigmaB0MaxStrVar_substStr S.goodForm 1 S.initMap
        have h2 := sigmaB0MaxStrVar_substNum (S.goodForm.substStr 1 S.initMap) S.sVar .zero
        have hg := S.goodForm_str01; have hi := S.initMap_str0
        simp only [numTermMaxStrVar] at h2; dsimp only [initFail, sigmaB0MaxStrVar]; omega
      have hst : ∀ v, sigmaB0MaxStrVar (stepAt v) ≤ 1 := fun v => by
        have h1 := sigmaB0MaxStrVar_substNum S.goodForm S.sVar (.var v)
        have h2 := sigmaB0MaxStrVar_substStr S.goodForm 1 S.stepMap
        have h3 := sigmaB0MaxStrVar_substNum (S.goodForm.substStr 1 S.stepMap) S.sVar (.add (.var v) .one)
        have hg := S.goodForm_str01; have hs := S.stepMap_str01
        simp only [numTermMaxStrVar] at h1 h3; dsimp only [stepAt, sigmaB0MaxStrVar]; omega
      have hbb : sigmaB0MaxStrVar bBase ≤ 1 := by
        have h1 := sigmaB0MaxStrVar_substNum S.baseWit.bitForm S.baseWit.bitVar (.var bFresh)
        have h2 := S.baseWit_str01; unfold strDefMaxStrVar at h2
        simp only [numTermMaxStrVar] at h1; dsimp only [bBase]; omega
      have hbs : sigmaB0MaxStrVar bStep ≤ 1 := by
        have h1 := sigmaB0MaxStrVar_substNum S.stepWit.bitForm S.stepWit.bitVar (.var bFresh)
        have h2 := sigmaB0MaxStrVar_substNum
          (S.stepWit.bitForm.substNum S.stepWit.bitVar (.var bFresh)) S.sVar (.var iv)
        have h3 := S.stepWit_str01; unfold strDefMaxStrVar at h3
        simp only [numTermMaxStrVar] at h1 h2; dsimp only [bStep]; omega
      have hbt : sigmaB0MaxStrVar bTerm ≤ 1 := by
        have h1 := sigmaB0MaxStrVar_substNum S.termWit.bitForm S.termWit.bitVar (.var bFresh)
        have h2 := S.termWit_str01; unfold strDefMaxStrVar at h2
        simp only [numTermMaxStrVar] at h1; dsimp only [bTerm]; omega
      have hsf : sigmaB0MaxStrVar stepFail ≤ 1 := by
        dsimp only [stepFail, sigmaB0MaxStrVar]; rw [S.stageBound_str0]; have := hst iv; omega
      have hsb : sigmaB0MaxStrVar stepBranch ≤ 1 := by
        dsimp only [stepBranch, sigmaB0MaxStrVar, numTermMaxStrVar]
        rw [S.stageBound_str0]; have := hst iv; have := hst jv; omega
      dsimp only [witDef, strDefMaxStrVar, sigmaB0MaxStrVar]
      rw [S.targetLen_str0]; omega
    correct := fun x y hy => by
      simp only [idStrFn_eval, pairStrEnv_zero, strDefToAC0StrFn_eval] at hy ⊢
      have hyVer : satSigmaB0 zeroNumEnv (pairStrEnv x y) I.exactLenVer = true := by
        dsimp only [AC0SearchProblem.Sol, LLIAC0Instance.toSearchProblem] at hy
        exact (Bool.and_eq_true _ _).mp hy |>.2
      have hcases := (I.sat_exactLenVer_iff x y).mp hyVer
      let σ := pairStrEnv x y
      let a := S.stageBound.eval zeroNumEnv (pairStrEnv x [])
      have hsb : ∀ ρ' w', S.stageBound.eval ρ' (pairStrEnv x w') = a := fun ρ' w' =>
        numTerm_closed_eval_pair S.stageBound S.stageBound_str0 S.stageBound_closed ρ' x w'
      have htl : ∀ ρ' w', S.targetLen.eval ρ' (pairStrEnv x w') =
          S.targetLen.eval zeroNumEnv (pairStrEnv x []) := fun ρ' w' =>
        numTerm_closed_eval_pair S.targetLen S.targetLen_str0 S.targetLen_closed ρ' x w'
      have hgf_sub : ∀ ρ' v w, ρ' S.sVar = v →
          satSigmaB0 ρ' (pairStrEnv x w) S.goodForm = I.good x v w := fun ρ' v w hv => by
        dsimp only [LLIAC0Instance.good, I, BBV1IndSpec.toLLIAC0]
        exact satSigmaB0_freeVarsIn_congr (pairStrEnv x w) S.goodForm [S.sVar] _ _ S.goodForm_closed
          fun q hq => by rcases List.mem_singleton.mp hq with rfl; rw [hv, updateEnv_same]
      have hinit_eval : ∀ ρ', S.initMap.eval ρ' σ = I.init x := fun ρ' => by
        rw [bb_strDef_eval_closed_num S.initMap (S.initMap_len ▸ S.stateLen_closed) S.initMap_closed
          ρ' zeroNumEnv σ]
        exact strDef_eval_congr_str zeroNumEnv σ (pairStrEnv x []) S.initMap fun q hq => by
          have : q = 0 := by rw [S.initMap_str0] at hq; omega
          subst this; rfl
      have hstep_eval : ∀ ρ' v, ρ' S.sVar = v → S.stepMap.eval ρ' σ = I.step x v y := fun ρ' v hv => by
        dsimp only [LLIAC0Instance.step, I, BBV1IndSpec.toLLIAC0, SigmaB0StrDef.eval]
        have hlenEq : S.stepMap.lenTerm.eval ρ' σ =
            S.stepMap.lenTerm.eval (updateEnv zeroNumEnv S.sVar v) σ := by
          rw [S.stepMap_len,
            numTerm_closed_eval_pair S.stateLen S.stateLen_str0 S.stateLen_closed ρ' x y,
            numTerm_closed_eval_pair S.stateLen S.stateLen_str0 S.stateLen_closed _ x y]
        rw [hlenEq]
        refine List.map_congr_left fun b _ => ?_
        exact satSigmaB0_freeVarsIn_congr σ S.stepMap.bitForm
          [S.stepMap.bitVar, S.sVar] _ _ S.stepMap_closed fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · simp [updateEnv]
            · simp [updateEnv, S.stepMap_bitVar_ne.symm, hv]
      have hif_eval : ∀ ρ', satSigmaB0 ρ' σ initFail = !(I.good x 0 (I.init x)) := fun ρ' => by
        dsimp only [initFail, satSigmaB0]
        rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hinit_eval]
        rw [hgf_sub _ 0 _ (by simp [NumTerm.eval, updateEnv])]
      have hsatAt : ∀ (v : Nat) (ρ' : Nat → Nat),
          satSigmaB0 ρ' σ (stepAt v) =
            (I.good x (ρ' v) y && !(I.good x (ρ' v + 1) (I.step x (ρ' v + 1) y))) := fun v ρ' => by
        dsimp only [stepAt, satSigmaB0]
        rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one]
        have hval : (NumTerm.add (.var v) .one).eval ρ' σ = ρ' v + 1 := by
          simp [NumTerm.eval, NumTerm.evalLen]
        rw [hstep_eval _ (ρ' v + 1) (by rw [updateEnv_same, hval])]
        rw [hgf_sub _ (ρ' v) _ (by simp [NumTerm.eval, updateEnv]),
          hgf_sub _ (ρ' v + 1) _ (by rw [updateEnv_same, hval])]
      have hsf_eval : ∀ ρ', satSigmaB0 ρ' σ stepFail = true ↔
          ∃ i < a, I.good x i y = true ∧ I.good x (i + 1) (I.step x (i + 1) y) = false := fun ρ' => by
        dsimp only [stepFail, satSigmaB0]
        rw [hsb, List.any_eq_true]
        constructor
        · rintro ⟨i, hi, hsi⟩
          rw [List.mem_range] at hi
          rw [hsatAt iv _, updateEnv_same, Bool.and_eq_true, Bool.not_eq_true'] at hsi
          exact ⟨i, hi, hsi⟩
        · rintro ⟨i, hi, h1, h2⟩
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          rw [hsatAt iv _, updateEnv_same, h1, h2]; rfl
      have hTargetSound : ∀ w : Word, w.length = S.targetLen.eval zeroNumEnv (pairStrEnv x []) →
          satSigmaB0 zeroNumEnv (pairStrEnv x w) S.targetForm = true →
          S.targetProblem.Sol x w = true := fun w hlen hsat => by
        dsimp only [AC0SearchProblem.Sol, BBV1IndSpec.targetProblem, satSigmaB0]
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, htl, htl]
        simp only [NumTerm.eval, NumTerm.evalLen, pairStrEnv_one, hlen, le_refl, true_and, hsat]
      have htar_num : ∀ ρ' w, satSigmaB0 ρ' (pairStrEnv x w) S.targetForm =
          satSigmaB0 zeroNumEnv (pairStrEnv x w) S.targetForm := fun ρ' w =>
        satSigmaB0_freeVarsIn_congr (pairStrEnv x w) S.targetForm [] ρ' zeroNumEnv S.targetForm_closed
          (fun _ h => by cases h)
      have hEvalLen : (witDef.eval zeroNumEnv σ).length =
          S.targetLen.eval zeroNumEnv (pairStrEnv x []) := by
        rw [SigmaB0StrDef.eval_length]; exact htl zeroNumEnv y
      by_cases h0 : I.good x 0 (I.init x) = false
      · have hEq : witDef.eval zeroNumEnv σ = S.baseWit.eval zeroNumEnv σ := by
          dsimp only [witDef, SigmaB0StrDef.eval]; rw [S.baseWit_len]
          refine List.map_congr_left fun b _ => ?_
          simp only [satSigmaB0, hif_eval, h0, Bool.not_false, Bool.true_and, Bool.not_true,
            Bool.false_and, Bool.or_false]
          dsimp only [bBase]
          rw [satSigmaB0_substNum]
          exact satSigmaB0_freeVarsIn_congr σ S.baseWit.bitForm [S.baseWit.bitVar] _ _
            S.baseWit_closed fun q hq => by
              rcases List.mem_singleton.mp hq with rfl
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
        rw [hEq]
        have hsnd := v0ExtProof_sound S.baseProof zeroNumEnv σ (fun _ h => by cases h)
        rcases hsnd with ⟨δ, hδ, hδt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl
        · rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hinit_eval] at hδt
          rw [hgf_sub _ 0 _ (by simp [NumTerm.eval, updateEnv]), h0] at hδt; cases hδt
        · rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one] at hδt
          exact hTargetSound _ (by rw [← hEq]; exact hEvalLen) hδt
      · have h0t : I.good x 0 (I.init x) = true := by
          cases hg : I.good x 0 (I.init x); exact absurd hg h0; rfl
        by_cases hstepEx : ∃ i < a, I.good x i y = true ∧ I.good x (i + 1) (I.step x (i + 1) y) = false
        · obtain ⟨i₀, hi₀, hi₀T, hi₀Min⟩ := nat_exists_least
            (fun i => I.good x i y && !(I.good x (i + 1) (I.step x (i + 1) y)))
            (let ⟨i, hi, h1, h2⟩ := hstepEx; ⟨i, hi, by simp [h1, h2]⟩)
          have hEq : witDef.eval zeroNumEnv σ =
              S.stepWit.eval (updateEnv zeroNumEnv S.sVar i₀) σ := by
            dsimp only [witDef, SigmaB0StrDef.eval]
            rw [S.stepWit_len, htl zeroNumEnv y, htl (updateEnv zeroNumEnv S.sVar i₀) y]
            refine List.map_congr_left fun b _ => ?_
            have hsfT : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail = true :=
              (hsf_eval _).mpr hstepEx
            simp only [satSigmaB0, hif_eval, h0t, Bool.not_true, Bool.false_and, Bool.not_false,
              Bool.true_and, hsfT, Bool.false_or, Bool.or_false]
            have hbr : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepBranch =
                satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.sVar i₀) S.stepWit.bitVar b) σ
                  S.stepWit.bitForm := by
              dsimp only [stepBranch, satSigmaB0]
              rw [hsb]
              have hbsAt : ∀ i : Nat,
                  satSigmaB0 (updateEnv (updateEnv zeroNumEnv bFresh b) iv i) σ bStep =
                  satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.sVar i) S.stepWit.bitVar b) σ
                    S.stepWit.bitForm := fun i => by
                dsimp only [bStep]
                rw [satSigmaB0_substNum, satSigmaB0_substNum]
                refine satSigmaB0_freeVarsIn_congr σ S.stepWit.bitForm
                  [S.stepWit.bitVar, S.sVar] _ _ S.stepWit_closed fun q hq => ?_
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · have hne : bFresh ≠ iv := by omega
                  have hne2 : bFresh ≠ S.sVar := by
                    dsimp only [bFresh, jv, iv, LLIAC0Instance.stageIdxVar, I, BBV1IndSpec.toLLIAC0]
                    omega
                  simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hne, hne2]
                · have hne : S.sVar ≠ S.stepWit.bitVar := S.stepWit_bitVar_ne.symm
                  simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hne]
              cases hres : satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.sVar i₀) S.stepWit.bitVar b) σ
                  S.stepWit.bitForm with
              | true =>
                  refine List.any_eq_true.mpr ⟨i₀, List.mem_range.mpr hi₀, ?_⟩
                  simp only [satSigmaB0, Bool.and_eq_true, hsatAt iv _, updateEnv_same, hi₀T,
                    true_and, List.all_eq_true, List.mem_range, Bool.not_eq_true',
                    NumTerm.eval, NumTerm.evalLen]
                  refine ⟨fun j hj => ?_, ?_⟩
                  · rw [hsatAt jv _, updateEnv_same]; exact hi₀Min j hj
                  · rw [hbsAt i₀]; exact hres
              | false =>
                  refine List.any_eq_false.mpr fun i hi ht => ?_
                  rw [List.mem_range] at hi
                  simp only [satSigmaB0, Bool.and_eq_true, hsatAt iv _, updateEnv_same,
                    List.all_eq_true, List.mem_range, Bool.not_eq_true',
                    NumTerm.eval, NumTerm.evalLen] at ht
                  have hii₀ : i = i₀ := by
                    by_contra hne
                    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                    · have hfl := hi₀Min i hlt; rw [ht.1.1, ht.1.2] at hfl; cases hfl
                    · have hfl := ht.2.1 i₀ hgt
                      rw [hsatAt jv _, updateEnv_same, hi₀T] at hfl; cases hfl
                  subst i
                  rw [hbsAt i₀, hres] at ht; cases ht.2.2
            exact hbr
          rw [hEq]
          have h12 := (Bool.and_eq_true _ _).mp hi₀T
          have hsnd := v0ExtProof_sound S.stepProof (updateEnv zeroNumEnv S.sVar i₀) σ fun γ hγ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with rfl | rfl
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, decide_eq_true_eq]
              change i₀ < S.stageBound.eval (updateEnv zeroNumEnv S.sVar i₀) σ
              rw [hsb (updateEnv zeroNumEnv S.sVar i₀) y]
              exact hi₀
            · rw [hgf_sub _ i₀ _ (updateEnv_same _ _ _)]; exact h12.1
          rcases hsnd with ⟨δ, hδ, hδt⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one] at hδt
            have hval : (NumTerm.add (.var S.sVar) .one).eval (updateEnv zeroNumEnv S.sVar i₀) σ = i₀ + 1 := by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
            rw [hstep_eval _ (i₀ + 1) (by rw [updateEnv_same, hval]),
              hgf_sub _ (i₀ + 1) _ (by rw [updateEnv_same, hval]),
              (Bool.not_eq_true' _).mp h12.2] at hδt
            cases hδt
          · rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one, htar_num] at hδt
            exact hTargetSound _ (by rw [← hEq]; exact hEvalLen) hδt
        · have htermT : I.good x a y = true := by
            rcases hcases.2 with h1 | h2 | h3
            · exact absurd h1 h0
            · exact absurd h2 hstepEx
            · exact h3
          have hEq : witDef.eval zeroNumEnv σ = S.termWit.eval zeroNumEnv σ := by
            dsimp only [witDef, SigmaB0StrDef.eval]; rw [S.termWit_len]
            refine List.map_congr_left fun b _ => ?_
            have hsfF : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail = false := by
              cases h : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail
              · rfl
              · exact absurd ((hsf_eval _).mp h) hstepEx
            simp only [satSigmaB0, hif_eval, h0t, Bool.not_true, Bool.false_and, Bool.not_false,
              Bool.true_and, hsfF, Bool.false_or]
            dsimp only [bTerm]
            rw [satSigmaB0_substNum]
            exact satSigmaB0_freeVarsIn_congr σ S.termWit.bitForm [S.termWit.bitVar] _ _
              S.termWit_closed fun q hq => by
                rcases List.mem_singleton.mp hq with rfl
                simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
          rw [hEq]
          have hsnd := v0ExtProof_sound S.termProof zeroNumEnv σ fun γ hγ => by
            rcases List.mem_singleton.mp hγ with rfl
            rw [satSigmaB0_substNum]
            rw [hgf_sub _ a _ (by rw [updateEnv_same, hsb])]
            exact htermT
          rcases hsnd with ⟨δ, hδ, hδt⟩
          rcases List.mem_singleton.mp hδ with rfl
          rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one] at hδt
          exact hTargetSound _ (by rw [← hEq]; exact hEvalLen) hδt }

/-- Explicit `V⁰`-backed single `Σ^B_2`-IND derivation (`BBV2IndSpec`) over
`∃ X (|X| = xLen), ∀ Y (|Y| = yLen), boardForm(sVar, input, X, Y)` targeting a `Σ^B_1` search
problem `∃ W (|W| = targetLen), targetForm(input, W)`. -/
structure BBV2IndSpec where
  -- Stage bound `a(input)`.
  stageBound : NumTerm
  stageBound_str0 : numTermMaxStrVar stageBound = 0
  stageBound_closed : numTermFreeVarsIn [] stageBound = true
  -- Row string length `xLen(input)`.
  xLen : NumTerm
  xLen_str0 : numTermMaxStrVar xLen = 0
  xLen_closed : numTermFreeVarsIn [] xLen = true
  -- Counter-move string length `yLen(input)`.
  yLen : NumTerm
  yLen_str0 : numTermMaxStrVar yLen = 0
  yLen_closed : numTermFreeVarsIn [] yLen = true
  -- Target witness string length `targetLen(input)`.
  targetLen : NumTerm
  targetLen_str0 : numTermMaxStrVar targetLen = 0
  targetLen_closed : numTermFreeVarsIn [] targetLen = true
  -- Stage variable `sVar`.
  sVar : Nat
  -- 2D board predicate `boardForm(sVar, input, X, Y)`.
  boardForm : SigmaB0Form
  boardForm_str02 : sigmaB0MaxStrVar boardForm ≤ 2
  boardForm_closed : sigmaB0FreeVarsIn [sVar] boardForm = true
  -- Target predicate `targetForm(input, W)` (`W` = string `1`, closed in number vars).
  targetForm : SigmaB0Form
  targetForm_str01 : sigmaB0MaxStrVar targetForm ≤ 1
  targetForm_closed : sigmaB0FreeVarsIn [] targetForm = true
  -- Initial row `initXMap`, forward row step `stepXMap`, backward counter-move `stepYMap`, terminal `termYMap`.
  initXMap : SigmaB0StrDef
  initXMap_len : initXMap.lenTerm = xLen
  initXMap_str0 : strDefMaxStrVar initXMap = 0
  initXMap_closed : sigmaB0FreeVarsIn [initXMap.bitVar] initXMap.bitForm = true
  stepXMap : SigmaB0StrDef
  stepXMap_len : stepXMap.lenTerm = xLen
  stepXMap_str01 : strDefMaxStrVar stepXMap ≤ 1
  stepXMap_bitVar_ne : stepXMap.bitVar ≠ sVar
  stepXMap_closed : sigmaB0FreeVarsIn [stepXMap.bitVar, sVar] stepXMap.bitForm = true
  stepYMap : SigmaB0StrDef
  stepYMap_len : stepYMap.lenTerm = yLen
  stepYMap_str02 : strDefMaxStrVar stepYMap ≤ 2
  stepYMap_bitVar_ne : stepYMap.bitVar ≠ sVar
  stepYMap_closed : sigmaB0FreeVarsIn [stepYMap.bitVar, sVar] stepYMap.bitForm = true
  termYMap : SigmaB0StrDef
  termYMap_len : termYMap.lenTerm = yLen
  termYMap_str01 : strDefMaxStrVar termYMap ≤ 1
  termYMap_closed : sigmaB0FreeVarsIn [termYMap.bitVar] termYMap.bitForm = true
  -- Side target witness strategies `baseWit(input, X, Y)`, `stepWit(sVar, input, X, Y)`, `termWit(input, X, Y)`.
  baseWit : SigmaB0StrDef
  baseWit_len : baseWit.lenTerm = targetLen
  baseWit_str02 : strDefMaxStrVar baseWit ≤ 2
  baseWit_closed : sigmaB0FreeVarsIn [baseWit.bitVar] baseWit.bitForm = true
  stepWit : SigmaB0StrDef
  stepWit_len : stepWit.lenTerm = targetLen
  stepWit_str02 : strDefMaxStrVar stepWit ≤ 2
  stepWit_bitVar_ne : stepWit.bitVar ≠ sVar
  stepWit_closed : sigmaB0FreeVarsIn [stepWit.bitVar, sVar] stepWit.bitForm = true
  termWit : SigmaB0StrDef
  termWit_len : termWit.lenTerm = targetLen
  termWit_str02 : strDefMaxStrVar termWit ≤ 2
  termWit_closed : sigmaB0FreeVarsIn [termWit.bitVar] termWit.bitForm = true
  -- `V⁰` proof of base sequent: `|Y| = yLen ⊢ board(0, initX, Y), target(baseWit)`.
  baseProof : V0ExtProof [.eq (.len 2) yLen]
    [(boardForm.substStr 1 initXMap).substNum sVar .zero, targetForm.substStr 1 baseWit]
  -- `V⁰` proof of step sequent:
  -- `s < a, |X| = xLen, |Y| = yLen, board(s, X, stepY) ⊢ board(s+1, stepX, Y), target(stepWit)`.
  stepProof : V0ExtProof
    [.lt (.var sVar) stageBound, .eq (.len 1) xLen, .eq (.len 2) yLen,
      boardForm.substStr 2 stepYMap]
    [(boardForm.substStr 1 stepXMap).substNum sVar (.add (.var sVar) .one),
      targetForm.substStr 1 stepWit]
  -- `V⁰` proof of terminal sequent:
  -- `|X| = xLen, |Y| = yLen, board(a, X, termY) ⊢ target(termWit)`.
  termProof : V0ExtProof
    [.eq (.len 1) xLen, .eq (.len 2) yLen, (boardForm.substStr 2 termYMap).substNum sVar stageBound]
    [targetForm.substStr 1 termWit]

/-- Target `AC0SearchProblem` of a `BBV2IndSpec`. -/
def BBV2IndSpec.targetProblem (S : BBV2IndSpec) : AC0SearchProblem where
  witLen := S.targetLen
  witLen_str0 := S.targetLen_str0
  ver := .and (.eq (.len 1) S.targetLen) S.targetForm
  ver_str01 := by
    simp only [sigmaB0MaxStrVar, numTermMaxStrVar, S.targetLen_str0]
    have := S.targetForm_str01; omega

/-- Compile a `BBV2IndSpec` directly into a second-order 2-dimensional `LIAC0Instance`. -/
def BBV2IndSpec.toLIAC0 (S : BBV2IndSpec) : LIAC0Instance where
  stageBound := S.stageBound
  stageBound_str0 := S.stageBound_str0
  stageBound_closed := S.stageBound_closed
  xLen := S.xLen
  xLen_str0 := S.xLen_str0
  xLen_closed := S.xLen_closed
  yLen := S.yLen
  yLen_str0 := S.yLen_str0
  yLen_closed := S.yLen_closed
  sVar := S.sVar
  initXMap := S.initXMap
  initXMap_len := S.initXMap_len
  initXMap_str0 := S.initXMap_str0
  initXMap_closed := S.initXMap_closed
  stepXMap := S.stepXMap
  stepXMap_len := S.stepXMap_len
  stepXMap_str01 := S.stepXMap_str01
  stepXMap_bitVar_ne := S.stepXMap_bitVar_ne
  stepXMap_closed := S.stepXMap_closed
  stepYMap := S.stepYMap
  stepYMap_len := S.stepYMap_len
  stepYMap_str02 := S.stepYMap_str02
  stepYMap_bitVar_ne := S.stepYMap_bitVar_ne
  stepYMap_closed := S.stepYMap_closed
  termYMap := S.termYMap
  termYMap_len := S.termYMap_len
  termYMap_str01 := S.termYMap_str01
  termYMap_closed := S.termYMap_closed
  boardForm := S.boardForm
  boardForm_str02 := S.boardForm_str02
  boardForm_closed := S.boardForm_closed

/-- **Beckmann–Buss Second-Order `Σ^B_2`-IND → 2D `LI` `AC⁰` Witnessing Compilation
(`bb_v2_ind_witnessed_by_liAC0`):**
Any `V⁰`-backed single `Σ^B_2`-IND derivation `S : BBV2IndSpec` compiles constructively into
`S.toLIAC0 : LIAC0Instance` together with an exact `AC0ManyOneReduces` witness-recovery reduction
from `S.targetProblem` to `S.toLIAC0.toSearchProblem` (and `V²`-provable totality via
`v2_proves_li_exact`). -/
def bb_v2_ind_witnessed_by_liAC0 (S : BBV2IndSpec) :
    AC0ManyOneReduces S.targetProblem S.toLIAC0.toSearchProblem :=
  let I := S.toLIAC0
  let iv := I.stageIdxVar
  let jv := iv + 1
  let bFresh := max jv (max S.baseWit.maxVar (max S.stepWit.maxVar (max S.termWit.maxVar
    (max S.targetLen.maxVar (max S.xLen.maxVar (max S.yLen.maxVar I.verForm.maxVar)))))) + 5
  let pVar := max S.xLen.maxVar S.yLen.maxVar + 1
  let projX : SigmaB0StrDef :=
    { lenTerm := S.xLen, bitVar := pVar, bitForm := .mem (.var pVar) 1 }
  let projY : SigmaB0StrDef :=
    { lenTerm := S.yLen, bitVar := pVar, bitForm := .mem (.add S.xLen (.var pVar)) 1 }
  let initFail : SigmaB0Form :=
    .neg ((S.boardForm.substStr 1 S.initXMap).substNum S.sVar .zero)
  let stepAt (v : Nat) : SigmaB0Form :=
    .and ((S.boardForm.substStr 2 S.stepYMap).substNum S.sVar (.var v))
      (.neg ((S.boardForm.substStr 1 S.stepXMap).substNum S.sVar (.add (.var v) .one)))
  let stepFail : SigmaB0Form := .bEx iv S.stageBound (stepAt iv)
  let bBase : SigmaB0Form := S.baseWit.bitForm.substNum S.baseWit.bitVar (.var bFresh)
  let bStep : SigmaB0Form :=
    (S.stepWit.bitForm.substNum S.stepWit.bitVar (.var bFresh)).substNum S.sVar (.var iv)
  let bTerm : SigmaB0Form := S.termWit.bitForm.substNum S.termWit.bitVar (.var bFresh)
  let stepBranch : SigmaB0Form :=
    .bEx iv S.stageBound (.and (stepAt iv) (.and (.bAll jv (.var iv) (.neg (stepAt jv))) bStep))
  let rawBit : SigmaB0Form :=
    .or (.and initFail bBase)
      (.or (.and (.neg initFail) (.and stepFail stepBranch))
        (.and (.neg initFail) (.and (.neg stepFail) bTerm)))
  let witDef : SigmaB0StrDef :=
    { lenTerm := S.targetLen
      bitVar := bFresh
      bitForm := substPair12 rawBit S.xLen S.yLen }
  { instMap := idStrFn 0
    instMap_str0 := idStrFn_maxStrVar 0
    witMap := strDefToAC0StrFn witDef
    witMap_str01 := by
      rw [strDefToAC0StrFn_maxStrVar]
      have hif : sigmaB0MaxStrVar initFail ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.initXMap
        have h2 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.initXMap) S.sVar .zero
        have hb := S.boardForm_str02; have hi := S.initXMap_str0
        simp only [numTermMaxStrVar] at h2; dsimp only [initFail, sigmaB0MaxStrVar]; omega
      have hst : ∀ v, sigmaB0MaxStrVar (stepAt v) ≤ 2 := fun v => by
        have h1 := sigmaB0MaxStrVar_substStr S.boardForm 2 S.stepYMap
        have h2 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 2 S.stepYMap) S.sVar (.var v)
        have h3 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.stepXMap
        have h4 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.stepXMap) S.sVar (.add (.var v) .one)
        have hb := S.boardForm_str02; have hsx := S.stepXMap_str01; have hsy := S.stepYMap_str02
        simp only [numTermMaxStrVar] at h2 h4; dsimp only [stepAt, sigmaB0MaxStrVar]; omega
      have hbb : sigmaB0MaxStrVar bBase ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substNum S.baseWit.bitForm S.baseWit.bitVar (.var bFresh)
        have h2 := S.baseWit_str02; unfold strDefMaxStrVar at h2
        simp only [numTermMaxStrVar] at h1; dsimp only [bBase]; omega
      have hbs : sigmaB0MaxStrVar bStep ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substNum S.stepWit.bitForm S.stepWit.bitVar (.var bFresh)
        have h2 := sigmaB0MaxStrVar_substNum
          (S.stepWit.bitForm.substNum S.stepWit.bitVar (.var bFresh)) S.sVar (.var iv)
        have h3 := S.stepWit_str02; unfold strDefMaxStrVar at h3
        simp only [numTermMaxStrVar] at h1 h2; dsimp only [bStep]; omega
      have hbt : sigmaB0MaxStrVar bTerm ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substNum S.termWit.bitForm S.termWit.bitVar (.var bFresh)
        have h2 := S.termWit_str02; unfold strDefMaxStrVar at h2
        simp only [numTermMaxStrVar] at h1; dsimp only [bTerm]; omega
      have hraw : sigmaB0MaxStrVar rawBit ≤ 2 := by
        have hsf : sigmaB0MaxStrVar stepFail ≤ 2 := by
          dsimp only [stepFail, sigmaB0MaxStrVar]; rw [S.stageBound_str0]; have := hst iv; omega
        have hsb : sigmaB0MaxStrVar stepBranch ≤ 2 := by
          dsimp only [stepBranch, sigmaB0MaxStrVar, numTermMaxStrVar]
          rw [S.stageBound_str0]; have := hst iv; have := hst jv; omega
        dsimp only [rawBit, sigmaB0MaxStrVar]; omega
      have hsp := sigmaB0MaxStrVar_substPair12 rawBit S.xLen S.yLen S.xLen_str0 S.yLen_str0 hraw
      dsimp only [witDef, strDefMaxStrVar]; rw [S.targetLen_str0]; omega
    correct := fun x z hz => by
      simp only [idStrFn_eval, pairStrEnv_zero, strDefToAC0StrFn_eval] at hz ⊢
      have hrawMax : sigmaB0MaxStrVar rawBit ≤ 2 := by
        have hif : sigmaB0MaxStrVar initFail ≤ 2 := by
          have h1 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.initXMap
          have h2 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.initXMap) S.sVar .zero
          have hb := S.boardForm_str02; have hi := S.initXMap_str0
          simp only [numTermMaxStrVar] at h2; dsimp only [initFail, sigmaB0MaxStrVar]; omega
        have hst : ∀ v, sigmaB0MaxStrVar (stepAt v) ≤ 2 := fun v => by
          have h1 := sigmaB0MaxStrVar_substStr S.boardForm 2 S.stepYMap
          have h2 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 2 S.stepYMap) S.sVar (.var v)
          have h3 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.stepXMap
          have h4 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.stepXMap) S.sVar (.add (.var v) .one)
          have hb := S.boardForm_str02; have hsx := S.stepXMap_str01; have hsy := S.stepYMap_str02
          simp only [numTermMaxStrVar] at h2 h4; dsimp only [stepAt, sigmaB0MaxStrVar]; omega
        have hbb : sigmaB0MaxStrVar bBase ≤ 2 := by
          have h1 := sigmaB0MaxStrVar_substNum S.baseWit.bitForm S.baseWit.bitVar (.var bFresh)
          have h2 := S.baseWit_str02; unfold strDefMaxStrVar at h2
          simp only [numTermMaxStrVar] at h1; dsimp only [bBase]; omega
        have hbs : sigmaB0MaxStrVar bStep ≤ 2 := by
          have h1 := sigmaB0MaxStrVar_substNum S.stepWit.bitForm S.stepWit.bitVar (.var bFresh)
          have h2 := sigmaB0MaxStrVar_substNum
            (S.stepWit.bitForm.substNum S.stepWit.bitVar (.var bFresh)) S.sVar (.var iv)
          have h3 := S.stepWit_str02; unfold strDefMaxStrVar at h3
          simp only [numTermMaxStrVar] at h1 h2; dsimp only [bStep]; omega
        have hbt : sigmaB0MaxStrVar bTerm ≤ 2 := by
          have h1 := sigmaB0MaxStrVar_substNum S.termWit.bitForm S.termWit.bitVar (.var bFresh)
          have h2 := S.termWit_str02; unfold strDefMaxStrVar at h2
          simp only [numTermMaxStrVar] at h1; dsimp only [bTerm]; omega
        have hsf : sigmaB0MaxStrVar stepFail ≤ 2 := by
          dsimp only [stepFail, sigmaB0MaxStrVar]; rw [S.stageBound_str0]; have := hst iv; omega
        have hsb : sigmaB0MaxStrVar stepBranch ≤ 2 := by
          dsimp only [stepBranch, sigmaB0MaxStrVar, numTermMaxStrVar]
          rw [S.stageBound_str0]; have := hst iv; have := hst jv; omega
        dsimp only [rawBit, sigmaB0MaxStrVar]; omega
      have hvfMax : sigmaB0MaxStrVar I.verForm ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.initXMap
        have h2 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.initXMap) S.sVar .zero
        have h3 := sigmaB0MaxStrVar_substStr S.boardForm 2 S.stepYMap
        have h4 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 2 S.stepYMap) S.sVar (.var I.stageIdxVar)
        have h5 := sigmaB0MaxStrVar_substStr S.boardForm 1 S.stepXMap
        have h6 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 1 S.stepXMap) S.sVar (.add (.var I.stageIdxVar) .one)
        have h7 := sigmaB0MaxStrVar_substStr S.boardForm 2 S.termYMap
        have h8 := sigmaB0MaxStrVar_substNum (S.boardForm.substStr 2 S.termYMap) S.sVar S.stageBound
        have hb := S.boardForm_str02; have hi := S.initXMap_str0
        have hsx := S.stepXMap_str01; have hsy := S.stepYMap_str02; have hty := S.termYMap_str01
        have hsb0 := S.stageBound_str0
        simp only [numTermMaxStrVar, hsb0] at h2 h4 h6 h8
        dsimp only [LIAC0Instance.verForm, I, BBV2IndSpec.toLIAC0] at h4 h6 ⊢
        simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hsb0]
        omega
      let u : Word := projX.eval zeroNumEnv (pairStrEnv x z)
      let v : Word := projY.eval zeroNumEnv (pairStrEnv x z)
      let σ : Nat → Word := updateEnv (updateEnv (pairStrEnv x z) 1 u) 2 v
      have hxl : ∀ ρ' σ', σ' 0 = x → S.xLen.eval ρ' σ' = S.xLen.eval zeroNumEnv (pairStrEnv x []) :=
        fun ρ' σ' h0 => by
          have h1 := numTerm_freeVarsIn_congr ρ' zeroNumEnv (fun X => (σ' X).length) [] S.xLen
            S.xLen_closed (fun _ h => by cases h)
          change S.xLen.evalLen ρ' (fun X => (σ' X).length) = _
          rw [h1]
          exact numTerm_eval_congr_str zeroNumEnv σ' (pairStrEnv x []) S.xLen fun q hq => by
            have : q = 0 := by rw [S.xLen_str0] at hq; omega
            subst this; exact h0
      have hyl : ∀ ρ' σ', σ' 0 = x → S.yLen.eval ρ' σ' = S.yLen.eval zeroNumEnv (pairStrEnv x []) :=
        fun ρ' σ' h0 => by
          have h1 := numTerm_freeVarsIn_congr ρ' zeroNumEnv (fun X => (σ' X).length) [] S.yLen
            S.yLen_closed (fun _ h => by cases h)
          change S.yLen.evalLen ρ' (fun X => (σ' X).length) = _
          rw [h1]
          exact numTerm_eval_congr_str zeroNumEnv σ' (pairStrEnv x []) S.yLen fun q hq => by
            have : q = 0 := by rw [S.yLen_str0] at hq; omega
            subst this; exact h0
      have hsb : ∀ ρ' σ', σ' 0 = x →
          S.stageBound.eval ρ' σ' = S.stageBound.eval zeroNumEnv (pairStrEnv x []) :=
        fun ρ' σ' h0 => by
          have h1 := numTerm_freeVarsIn_congr ρ' zeroNumEnv (fun X => (σ' X).length) [] S.stageBound
            S.stageBound_closed (fun _ h => by cases h)
          change S.stageBound.evalLen ρ' (fun X => (σ' X).length) = _
          rw [h1]
          exact numTerm_eval_congr_str zeroNumEnv σ' (pairStrEnv x []) S.stageBound fun q hq => by
            have : q = 0 := by rw [S.stageBound_str0] at hq; omega
            subst this; exact h0
      have htl : ∀ ρ' σ', σ' 0 = x →
          S.targetLen.eval ρ' σ' = S.targetLen.eval zeroNumEnv (pairStrEnv x []) :=
        fun ρ' σ' h0 => by
          have h1 := numTerm_freeVarsIn_congr ρ' zeroNumEnv (fun X => (σ' X).length) [] S.targetLen
            S.targetLen_closed (fun _ h => by cases h)
          change S.targetLen.evalLen ρ' (fun X => (σ' X).length) = _
          rw [h1]
          exact numTerm_eval_congr_str zeroNumEnv σ' (pairStrEnv x []) S.targetLen fun q hq => by
            have : q = 0 := by rw [S.targetLen_str0] at hq; omega
            subst this; exact h0
      let a := S.stageBound.eval zeroNumEnv (pairStrEnv x [])
      have huLen : u.length = S.xLen.eval zeroNumEnv (pairStrEnv x []) := by
        dsimp only [u, projX]; rw [SigmaB0StrDef.eval_length]; exact hxl zeroNumEnv _ rfl
      have hvLen : v.length = S.yLen.eval zeroNumEnv (pairStrEnv x []) := by
        dsimp only [v, projY]; rw [SigmaB0StrDef.eval_length]; exact hyl zeroNumEnv _ rfl
      have hprojX_eq : ∀ ρ', projX.eval ρ' (pairStrEnv x z) = u := fun ρ' => by
        dsimp only [u, projX, SigmaB0StrDef.eval]
        rw [hxl ρ' (pairStrEnv x z) rfl, hxl zeroNumEnv (pairStrEnv x z) rfl]
        refine List.map_congr_left fun b _ => ?_
        simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv]
      have hprojY_eq : ∀ ρ', projY.eval ρ' (pairStrEnv x z) = v := fun ρ' => by
        dsimp only [v, projY, SigmaB0StrDef.eval]
        rw [hyl ρ' (pairStrEnv x z) rfl, hyl zeroNumEnv (pairStrEnv x z) rfl]
        refine List.map_congr_left fun b _ => ?_
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
        have h1 := hxl (updateEnv ρ' pVar b) (pairStrEnv x z) rfl
        have h2 := hxl (updateEnv zeroNumEnv pVar b) (pairStrEnv x z) rfl
        change OracleCircuit.lookup z (S.xLen.eval (updateEnv ρ' pVar b) (pairStrEnv x z) + b) =
          OracleCircuit.lookup z (S.xLen.eval (updateEnv zeroNumEnv pVar b) (pairStrEnv x z) + b)
        rw [h1, h2]
      have hVerSat : satSigmaB0 zeroNumEnv σ I.verForm = true := by
        dsimp only [AC0SearchProblem.Sol, LIAC0Instance.toSearchProblem, satSigmaB0] at hz
        have hv := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hz).2).2
        change satSigmaB0 zeroNumEnv (pairStrEnv x z) (substPair12 I.verForm S.xLen S.yLen) = true at hv
        rw [satSigmaB0_substPair12 I.verForm S.xLen S.yLen S.xLen_str0 S.yLen_str0 hvfMax] at hv
        exact hv
      have hWitRaw : witDef.eval zeroNumEnv (pairStrEnv x z) =
          ({ lenTerm := S.targetLen, bitVar := bFresh, bitForm := rawBit : SigmaB0StrDef }).eval
            zeroNumEnv σ := by
        dsimp only [witDef, SigmaB0StrDef.eval]
        rw [htl zeroNumEnv (pairStrEnv x z) rfl, htl zeroNumEnv σ rfl]
        refine List.map_congr_left fun b _ => ?_
        rw [satSigmaB0_substPair12 rawBit S.xLen S.yLen S.xLen_str0 S.yLen_str0 hrawMax]
        change satSigmaB0 (updateEnv zeroNumEnv bFresh b)
          (updateEnv (updateEnv (pairStrEnv x z) 1 (projX.eval (updateEnv zeroNumEnv bFresh b) (pairStrEnv x z)))
            2 (projY.eval (updateEnv zeroNumEnv bFresh b) (pairStrEnv x z))) rawBit =
          satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ rawBit
        rw [hprojX_eq, hprojY_eq]
      have hEvalLen : (witDef.eval zeroNumEnv (pairStrEnv x z)).length =
          S.targetLen.eval zeroNumEnv (pairStrEnv x []) := by
        rw [SigmaB0StrDef.eval_length]; exact htl zeroNumEnv _ rfl
      have hTargetSound : ∀ w : Word, w.length = S.targetLen.eval zeroNumEnv (pairStrEnv x []) →
          satSigmaB0 zeroNumEnv (updateEnv σ 1 w) S.targetForm = true →
          S.targetProblem.Sol x w = true := fun w hlen hsat => by
        dsimp only [AC0SearchProblem.Sol, BBV2IndSpec.targetProblem, satSigmaB0]
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
          htl zeroNumEnv _ rfl, htl zeroNumEnv _ rfl]
        simp only [NumTerm.eval, NumTerm.evalLen, pairStrEnv_one, hlen, le_refl, true_and]
        rw [← hsat]
        refine satSigmaB0_congr_str zeroNumEnv _ _ S.targetForm fun q hq => ?_
        have hq2 : q = 0 ∨ q = 1 := by have := S.targetForm_str01; omega
        rcases hq2 with rfl | rfl <;> rfl
      have htar_num : ∀ ρ' w, satSigmaB0 ρ' (updateEnv σ 1 w) S.targetForm =
          satSigmaB0 zeroNumEnv (updateEnv σ 1 w) S.targetForm := fun ρ' w =>
        satSigmaB0_freeVarsIn_congr (updateEnv σ 1 w) S.targetForm [] ρ' zeroNumEnv
          S.targetForm_closed (fun _ h => by cases h)
      have hif_num : ∀ ρ', satSigmaB0 ρ' σ initFail = satSigmaB0 zeroNumEnv σ initFail := fun ρ' => by
        dsimp only [initFail, satSigmaB0]
        rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substStr, satSigmaB0_substStr]
        have him : S.initXMap.eval (updateEnv ρ' S.sVar 0) σ =
            S.initXMap.eval (updateEnv zeroNumEnv S.sVar 0) σ :=
          bb_strDef_eval_closed_num S.initXMap (S.initXMap_len ▸ S.xLen_closed) S.initXMap_closed _ _ σ
        simp only [NumTerm.eval, NumTerm.evalLen]
        rw [him]
        congr 1
        exact satSigmaB0_freeVarsIn_congr _ S.boardForm [S.sVar] _ _ S.boardForm_closed fun q hq => by
          rcases List.mem_singleton.mp hq with rfl; simp [updateEnv]
      let P : Nat → Bool := fun i =>
        satSigmaB0 (updateEnv zeroNumEnv S.sVar i) σ (S.boardForm.substStr 2 S.stepYMap) &&
        !(satSigmaB0 (updateEnv zeroNumEnv S.sVar i) σ
          ((S.boardForm.substStr 1 S.stepXMap).substNum S.sVar (.add (.var S.sVar) .one)))
      have hsatAt : ∀ (vVar : Nat) (ρ' : Nat → Nat),
          satSigmaB0 ρ' σ (stepAt vVar) = P (ρ' vVar) := fun vVar ρ' => by
        dsimp only [stepAt, P, satSigmaB0]
        have h1 : satSigmaB0 ρ' σ ((S.boardForm.substStr 2 S.stepYMap).substNum S.sVar (.var vVar)) =
            satSigmaB0 (updateEnv zeroNumEnv S.sVar (ρ' vVar)) σ (S.boardForm.substStr 2 S.stepYMap) := by
          rw [satSigmaB0_substNum, satSigmaB0_substStr, satSigmaB0_substStr]
          have hsy : S.stepYMap.eval (updateEnv ρ' S.sVar (ρ' vVar)) σ =
              S.stepYMap.eval (updateEnv zeroNumEnv S.sVar (ρ' vVar)) σ := by
            dsimp only [SigmaB0StrDef.eval]
            rw [S.stepYMap_len, hyl (updateEnv ρ' S.sVar (ρ' vVar)) σ rfl,
              hyl (updateEnv zeroNumEnv S.sVar (ρ' vVar)) σ rfl]
            refine List.map_congr_left fun b _ => ?_
            exact satSigmaB0_freeVarsIn_congr σ S.stepYMap.bitForm [S.stepYMap.bitVar, S.sVar] _ _
              S.stepYMap_closed fun q hq => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · simp [updateEnv]
                · simp [updateEnv, S.stepYMap_bitVar_ne.symm]
          simp only [NumTerm.eval, NumTerm.evalLen] at hsy ⊢
          rw [hsy]
          exact satSigmaB0_freeVarsIn_congr _ S.boardForm [S.sVar] _ _ S.boardForm_closed fun q hq => by
            rcases List.mem_singleton.mp hq with rfl; simp [updateEnv]
        have h2 : satSigmaB0 ρ' σ
              ((S.boardForm.substStr 1 S.stepXMap).substNum S.sVar (.add (.var vVar) .one)) =
            satSigmaB0 (updateEnv zeroNumEnv S.sVar (ρ' vVar)) σ
              ((S.boardForm.substStr 1 S.stepXMap).substNum S.sVar (.add (.var S.sVar) .one)) := by
          rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substStr, satSigmaB0_substStr]
          have hv1 : (NumTerm.add (.var vVar) .one).eval ρ' σ = ρ' vVar + 1 := by
            simp [NumTerm.eval, NumTerm.evalLen]
          have hv2 : (NumTerm.add (.var S.sVar) .one).eval (updateEnv zeroNumEnv S.sVar (ρ' vVar)) σ =
              ρ' vVar + 1 := by
            simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
          rw [hv1, hv2]
          have hsx : S.stepXMap.eval (updateEnv ρ' S.sVar (ρ' vVar + 1)) σ =
              S.stepXMap.eval (updateEnv (updateEnv zeroNumEnv S.sVar (ρ' vVar)) S.sVar (ρ' vVar + 1)) σ := by
            dsimp only [SigmaB0StrDef.eval]
            rw [S.stepXMap_len, hxl (updateEnv ρ' S.sVar (ρ' vVar + 1)) σ rfl,
              hxl (updateEnv (updateEnv zeroNumEnv S.sVar (ρ' vVar)) S.sVar (ρ' vVar + 1)) σ rfl]
            refine List.map_congr_left fun b _ => ?_
            exact satSigmaB0_freeVarsIn_congr σ S.stepXMap.bitForm [S.stepXMap.bitVar, S.sVar] _ _
              S.stepXMap_closed fun q hq => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · simp [updateEnv]
                · simp [updateEnv, S.stepXMap_bitVar_ne.symm]
          rw [hsx]
          exact satSigmaB0_freeVarsIn_congr _ S.boardForm [S.sVar] _ _ S.boardForm_closed fun q hq => by
            rcases List.mem_singleton.mp hq with rfl; simp [updateEnv]
        rw [h1, h2]
      have hsf_eval : ∀ ρ', satSigmaB0 ρ' σ stepFail = true ↔ ∃ i < a, P i = true := fun ρ' => by
        dsimp only [stepFail, satSigmaB0]
        rw [hsb _ _ rfl, List.any_eq_true]
        constructor
        · rintro ⟨i, hi, hsi⟩
          rw [List.mem_range] at hi; rw [hsatAt iv _, updateEnv_same] at hsi
          exact ⟨i, hi, hsi⟩
        · rintro ⟨i, hi, hPi⟩
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          rw [hsatAt iv _, updateEnv_same]; exact hPi
      have hVerCases : satSigmaB0 zeroNumEnv σ initFail = true ∨ (∃ i < a, P i = true) ∨
          satSigmaB0 zeroNumEnv σ ((S.boardForm.substStr 2 S.termYMap).substNum S.sVar S.stageBound) = true := by
        dsimp only [LIAC0Instance.verForm, I, BBV2IndSpec.toLIAC0, satSigmaB0] at hVerSat
        simp only [Bool.or_eq_true] at hVerSat
        rcases hVerSat with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl ((hsf_eval zeroNumEnv).mp h2))
        · exact Or.inr (Or.inr h3)
      rw [hWitRaw]
      cases h0 : satSigmaB0 zeroNumEnv σ initFail with
      | true =>
          have hEq : ({ lenTerm := S.targetLen, bitVar := bFresh, bitForm := rawBit : SigmaB0StrDef }).eval
              zeroNumEnv σ = S.baseWit.eval zeroNumEnv σ := by
            dsimp only [SigmaB0StrDef.eval]; rw [S.baseWit_len]
            refine List.map_congr_left fun b _ => ?_
            simp only [rawBit, satSigmaB0, hif_num, h0, Bool.true_and, Bool.not_true,
              Bool.false_and, Bool.or_false]
            dsimp only [bBase]
            rw [satSigmaB0_substNum]
            exact satSigmaB0_freeVarsIn_congr σ S.baseWit.bitForm [S.baseWit.bitVar] _ _
              S.baseWit_closed fun q hq => by
                rcases List.mem_singleton.mp hq with rfl
                simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
          rw [hEq]
          have hsnd := v0ExtProof_sound S.baseProof zeroNumEnv σ fun γ hγ => by
            rcases List.mem_singleton.mp hγ with rfl
            change decide (v.length = S.yLen.eval zeroNumEnv σ) = true
            rw [decide_eq_true_eq, hvLen, hyl zeroNumEnv σ rfl]
          rcases hsnd with ⟨δ, hδ, hδt⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · dsimp only [initFail, satSigmaB0] at h0; rw [hδt] at h0; cases h0
          · rw [satSigmaB0_substStr] at hδt
            exact hTargetSound _ (by rw [← hEq, ← hWitRaw]; exact hEvalLen) hδt
      | false =>
          by_cases hstepEx : ∃ i < a, P i = true
          · obtain ⟨i₀, hi₀, hi₀T, hi₀Min⟩ := nat_exists_least P hstepEx
            have hEq : ({ lenTerm := S.targetLen, bitVar := bFresh, bitForm := rawBit : SigmaB0StrDef }).eval
                zeroNumEnv σ = S.stepWit.eval (updateEnv zeroNumEnv S.sVar i₀) σ := by
              dsimp only [SigmaB0StrDef.eval]
              rw [S.stepWit_len, htl zeroNumEnv σ rfl, htl (updateEnv zeroNumEnv S.sVar i₀) σ rfl]
              refine List.map_congr_left fun b _ => ?_
              have hsfT : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail = true :=
                (hsf_eval _).mpr hstepEx
              simp only [rawBit, satSigmaB0, hif_num, h0, Bool.false_and, Bool.not_false,
                Bool.true_and, hsfT, Bool.not_true, Bool.false_or, Bool.or_false]
              dsimp only [stepBranch, satSigmaB0]
              rw [hsb _ _ rfl]
              have hbsAt : ∀ i : Nat,
                  satSigmaB0 (updateEnv (updateEnv zeroNumEnv bFresh b) iv i) σ bStep =
                  satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.sVar i) S.stepWit.bitVar b) σ
                    S.stepWit.bitForm := fun i => by
                dsimp only [bStep]
                rw [satSigmaB0_substNum, satSigmaB0_substNum]
                refine satSigmaB0_freeVarsIn_congr σ S.stepWit.bitForm
                  [S.stepWit.bitVar, S.sVar] _ _ S.stepWit_closed fun q hq => ?_
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · have hne : bFresh ≠ iv := by omega
                  have hne2 : bFresh ≠ S.sVar := by
                    dsimp only [bFresh, jv, iv, LIAC0Instance.stageIdxVar, I, BBV2IndSpec.toLIAC0]
                    omega
                  simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hne, hne2]
                · simp [NumTerm.eval, NumTerm.evalLen, updateEnv, S.stepWit_bitVar_ne.symm]
              cases hres : satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.sVar i₀) S.stepWit.bitVar b) σ
                  S.stepWit.bitForm with
              | true =>
                  refine List.any_eq_true.mpr ⟨i₀, List.mem_range.mpr hi₀, ?_⟩
                  simp only [satSigmaB0, Bool.and_eq_true, hsatAt iv _, updateEnv_same, hi₀T,
                    true_and, List.all_eq_true, List.mem_range, Bool.not_eq_true',
                    NumTerm.eval, NumTerm.evalLen]
                  refine ⟨fun j hj => ?_, ?_⟩
                  · rw [hsatAt jv _, updateEnv_same]; exact hi₀Min j hj
                  · rw [hbsAt i₀]; exact hres
              | false =>
                  refine List.any_eq_false.mpr fun i hi ht => ?_
                  rw [List.mem_range] at hi
                  simp only [satSigmaB0, Bool.and_eq_true, hsatAt iv _, updateEnv_same,
                    List.all_eq_true, List.mem_range, Bool.not_eq_true',
                    NumTerm.eval, NumTerm.evalLen] at ht
                  have hii₀ : i = i₀ := by
                    by_contra hne
                    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                    · have hfl := hi₀Min i hlt; rw [ht.1] at hfl; cases hfl
                    · have hfl := ht.2.1 i₀ hgt
                      rw [hsatAt jv _, updateEnv_same, hi₀T] at hfl; cases hfl
                  subst i
                  rw [hbsAt i₀, hres] at ht; cases ht.2.2
            rw [hEq]
            have h12 := (Bool.and_eq_true _ _).mp hi₀T
            have hsnd := v0ExtProof_sound S.stepProof (updateEnv zeroNumEnv S.sVar i₀) σ fun γ hγ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
              rcases hγ with rfl | rfl | rfl | rfl
              · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, decide_eq_true_eq]
                change i₀ < S.stageBound.eval (updateEnv zeroNumEnv S.sVar i₀) σ
                rw [hsb (updateEnv zeroNumEnv S.sVar i₀) σ rfl]; exact hi₀
              · change decide (u.length = S.xLen.eval (updateEnv zeroNumEnv S.sVar i₀) σ) = true
                rw [decide_eq_true_eq, huLen, hxl (updateEnv zeroNumEnv S.sVar i₀) σ rfl]
              · change decide (v.length = S.yLen.eval (updateEnv zeroNumEnv S.sVar i₀) σ) = true
                rw [decide_eq_true_eq, hvLen, hyl (updateEnv zeroNumEnv S.sVar i₀) σ rfl]
              · exact h12.1
            rcases hsnd with ⟨δ, hδ, hδt⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
            rcases hδ with rfl | rfl
            · rw [(Bool.not_eq_true' _).mp h12.2] at hδt; cases hδt
            · rw [satSigmaB0_substStr, htar_num] at hδt
              exact hTargetSound _ (by rw [← hEq, ← hWitRaw]; exact hEvalLen) hδt
          · have htermT : satSigmaB0 zeroNumEnv σ
                ((S.boardForm.substStr 2 S.termYMap).substNum S.sVar S.stageBound) = true := by
              rcases hVerCases with h1 | h2 | h3
              · rw [h0] at h1; cases h1
              · exact absurd h2 hstepEx
              · exact h3
            have hEq : ({ lenTerm := S.targetLen, bitVar := bFresh, bitForm := rawBit : SigmaB0StrDef }).eval
                zeroNumEnv σ = S.termWit.eval zeroNumEnv σ := by
              dsimp only [SigmaB0StrDef.eval]; rw [S.termWit_len]
              refine List.map_congr_left fun b _ => ?_
              have hsfF : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail = false := by
                cases h : satSigmaB0 (updateEnv zeroNumEnv bFresh b) σ stepFail
                · rfl
                · exact absurd ((hsf_eval _).mp h) hstepEx
              simp only [rawBit, satSigmaB0, hif_num, h0, Bool.false_and, Bool.not_false,
                Bool.true_and, hsfF, Bool.false_or]
              dsimp only [bTerm]
              rw [satSigmaB0_substNum]
              exact satSigmaB0_freeVarsIn_congr σ S.termWit.bitForm [S.termWit.bitVar] _ _
                S.termWit_closed fun q hq => by
                  rcases List.mem_singleton.mp hq with rfl
                  simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
            rw [hEq]
            have hsnd := v0ExtProof_sound S.termProof zeroNumEnv σ fun γ hγ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
              rcases hγ with rfl | rfl | rfl
              · change decide (u.length = S.xLen.eval zeroNumEnv σ) = true
                rw [decide_eq_true_eq, huLen, hxl zeroNumEnv σ rfl]
              · change decide (v.length = S.yLen.eval zeroNumEnv σ) = true
                rw [decide_eq_true_eq, hvLen, hyl zeroNumEnv σ rfl]
              · exact htermT
            rcases hsnd with ⟨δ, hδ, hδt⟩
            rcases List.mem_singleton.mp hδ with rfl
            rw [satSigmaB0_substStr] at hδt
            exact hTargetSound _ (by rw [← hEq, ← hWitRaw]; exact hEvalLen) hδt }

/-- **Multi-Cut Second-Order `V^k` Witnessing & Containment Bridge (`vk_multicut_sigmaB_witnessing`):**
Unites:
1. Arbitrary multi-cut Cook–Nguyen `V^k` witnessing (`ViHierarchyWitnessing.vi_sigmaB_i_witnessing`)
   extracting a clocked `InBM_FP_SigmaP (k - 1)` (`FP^{Σᵖ_{k-1}}`) transducer for every `k ≥ 1` and
   every `V^k`-provable `Σ^B_k` existential;
2. Exact all-`k` second-order provability `V^k ⊢ LI_k` (`vk_proves_liK_exact`) and theory
   containment `V⁰ + LI_k ⊆ V^k` (`v0PlusLIK_subseteq_vk`). -/
theorem vk_multicut_sigmaB_witnessing {k : Nat} (hk : 1 ≤ k) :
    (∀ (Y : Nat) (t : NumTerm) (ψ : SOFormula),
      IsSigmaB k ψ = true → ViProof k [] [] [.exStr Y t ψ] →
      ∃ f : Word → Word, InBM_FP_SigmaP (k - 1) f ∧
        ∀ (u : Word),
          (f u).length = t.eval (numEnvOf u) (strEnvOf u) ∧
          satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (f u)) ψ) ∧
    (∀ I : LIKAC0Instance k, Nonempty (ViProof k [] [] [I.totalitySO])) ∧
    (∀ {L Γ Δ}, V0PlusLIKProof k L Γ Δ → Nonempty (ViProof k L Γ Δ)) :=
  ⟨fun Y t ψ hψ pf => vi_sigmaB_i_witnessing hk Y t ψ hψ pf,
   fun I => ⟨vk_proves_liK_exact hk I⟩,
   fun π => ⟨v0PlusLIK_subseteq_vk hk π⟩⟩

/-! ## Section 4: Black-Box Relativized Strict Hierarchy (`∀ k ≥ 1, LI_k^O ⊊ LI_{k+1}^O ⊊ PSPACE^O`) -/

/-- **Base Oracle Separation `LI_1^O ⊊ LI_2^O` (`li1_strictly_below_li2_oracle`):**
Transfers the relativized `PV₁(α)` separation (`CPLS ≡_m LI_2` cannot reduce to `PLS ≡_m LI_1`)
and the `k = 1` alternating-slice query lower bound across `LI_1 ≡_m LLI ≡_m PLS ≡_m GI_1` and
`LI_2 ≡_m LI ≡_m CPLS ≡_m GI_2`. -/
theorem li1_strictly_below_li2_oracle (N q : Nat) (hN : 0 < N) (hq : q < N) :
    (∀ {ctx : Nat},
      (∀ I : PV1LIKInstance 1 ctx,
        ∃ J : PV1LLIInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem J.toSearchProblem)) ∧
      (∀ J : PV1LLIInstance ctx,
        ∃ I : PV1LIKInstance 1 ctx, Nonempty (ManyOneReduces J.toSearchProblem I.toSearchProblem))) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1LIKInstance 2 ctx,
        Nonempty (ManyOneReduces I.toSearchProblem (gi2ToLI I.toPV1GIK).toSearchProblem)) ∧
      (∀ J : PV1LIInstance ctx,
        Nonempty (ManyOneReduces J.toSearchProblem (pv1GIKToLIK (liToGI2 J)).toSearchProblem))) ∧
    (∀ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
      ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N' s : Nat),
        P.IsLocalOpt α (fun _ => N') s ∧
        ¬ PNP.RelativizedS22AndT22Calculi.RelCplsSolution α N'
          (P.evalProj α (fun _ => N') s)) ∧
    (∀ 𝒜 : GIMOracleAlg 2 N q,
      ∃ O_true O_false : (Fin 2 → Fin N) → Bool,
        (altGame 2 N hN O_true).zermeloValue = true ∧
        (altGame 2 N hN O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false) :=
  ⟨fun {_ctx} => li1_equiv_lli, fun {_ctx} => li2_equiv_li,
   (gi1_strictly_below_gi2_query N q hN hq).1, (gi1_strictly_below_gi2_query N q hN hq).2⟩

/-- **Unconditional All-`k` Black-Box Hierarchy `LI_k^O ⊊ LI_{k+1}^O`
(`liK_strictly_below_succ_oracle`):**
For every `k ≥ 1`, `N > 0`, and slice-query budget `q < N`, packages:
1. Syntactic upward inclusion `LI_k ≤_m LI_{k+1}` and exact equivalence `LI_k ≡_m GI_k`;
2. Determinacy upper bound for `(k + 1)`-turn oracle games (`LI_{k+1}^O`);
3. Unconditional query lower bound showing no `GIMOracleAlg (k + 1) N q` (`q < N`) can decide
   `(altGame (k + 1) N hN O).zermeloValue`. -/
theorem liK_strictly_below_succ_oracle (k N q : Nat) (hN : 0 < N) (hq : q < N) :
    (∀ {ctx : Nat} (I : PV1LIKInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem I.liftSucc.toSearchProblem)) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1LIKInstance k ctx,
        Nonempty (ManyOneReduces I.toSearchProblem I.toPV1GIK.toSearchProblem)) ∧
      (∀ G : PV1GIKInstance k ctx,
        Nonempty (ManyOneReduces G.toSearchProblem (pv1GIKToLIK G).toSearchProblem))) ∧
    (∀ O : (Fin (k + 1) → Fin N) → Bool,
      let G := altGame (k + 1) N hN O
      (G.zermeloValue = true →
        ∃ σ : CausalStrat (k + 1), StratBounded G.b σ ∧
          ∀ τ, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
      (G.zermeloValue = false →
        ∃ τ : CausalStrat (k + 1), StratBounded G.b τ ∧
          ∀ σ, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false)) ∧
    (∀ 𝒜 : GIMOracleAlg (k + 1) N q,
      ∃ O_true O_false : (Fin (k + 1) → Fin N) → Bool,
        (altGame (k + 1) N hN O_true).zermeloValue = true ∧
        (altGame (k + 1) N hN O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false) :=
  ⟨fun I => ⟨liK_reduces_to_succ I⟩, fun {_ctx} => liK_equiv_giK k,
   (giK_strictly_below_succ_oracle k N q hN hq).1, (giK_strictly_below_succ_oracle k N q hN hq).2⟩

/-- **Exponential `2^n` Query Separation for `LI_k^O ⊊ LI_{k+1}^O`
(`liK_exponential_query_separation`):**
At input bit-width `n` (`N = 2^n`), every `GIMOracleAlg (k + 1) (2 ^ n) q` with `q < 2 ^ n` fails
on `altGame (k + 1) (2 ^ n)`. -/
theorem liK_exponential_query_separation (k n q : Nat) (hq : q < 2 ^ n) :
    ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
      ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
        (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
        (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false :=
  giK_exponential_query_separation k n q hq

/-- **All-`k` Sub-`PSPACE` Separation `LI_k^O ⊊ PSPACE^O` (`liK_strictly_below_pspace_oracle`):**
Combines `liK_in_bm_fpspace` (`∀ k, LI_k ⊆ FPSPACE`) with the exponential `2^n` lower bound
against `k`-slice oracle algorithms deciding `(k + 1)`-turn `PSPACE` games. -/
theorem liK_strictly_below_pspace_oracle :
    (∀ (k : Nat) {ctx : Nat} (I : PV1LIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1LIKInstance k ctx),
      ∃ L : List Bool → Bool, InBM_PSPACE L ∧
        ∀ x : List Bool, ∃ sol : Nat,
          I.toSearchProblem.IsSolution (decodeNatVec x) sol ∧
          (natToBits sol).headD false = L x) ∧
    (∀ (k n q : Nat), q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) :=
  ⟨fun k {_ctx} I => liK_in_bm_fpspace k I,
   fun k {_ctx} I => giK_solutionBit_in_bm_pspace k I.toPV1GIK,
   fun k n q hq 𝒜 => liK_exponential_query_separation k n q hq 𝒜⟩

end PNP.BeckmannBussLocalImprovement
