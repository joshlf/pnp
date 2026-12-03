/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import PNP.AHIMyopicDrunkenDPLLCore
import PNP.BSWWidthSizeAndExpanderRes
import PNP.ABSRWBoundaryExpansion

/-!
# Satisfiable Planted `𝔽₂`-Expander Linear-System CNFs, Affine Indistinguishability, & Wrong-Branch Hardness

Constructs the satisfiable planted linear-system CNF family of Alekhnovich, Hirsch, and Itsykson
(*ICALP* 2004 / *J. Automated Reasoning* 35(1–3):51–72, 2006, `doi:10.1007/s10817-005-9006-x`)
and establishes all four structural hardness pillars over `𝔽₂`:

1. **Full-Column-Rank Stretching Boundary Expander (`explicitFullRankExpanderMat`, `Section 1`):**
   - Unlike the unweighted explicit `8`-regular expander `explicitExpanderMat n` (whose even row weight
     places the all-ones vector in `ker A`), a pinned finite probabilistic construction over `72 * n`
     rows of exact odd weight `9` establishes for every `n ≥ 2000` an explicit `(72 * n) × n`
     binary matrix `explicitFullRankExpanderMat n` with:
     - exact row weight `9` (`explicitFullRankExpanderMat_exactRowWeight`),
     - `(n / 40000000, 6)`-vertex expansion (`explicitFullRankExpanderMat_vertex_expander`),
     - `(n / 40000000, 3)`-boundary expansion (`explicitFullRankExpanderMat_boundary_expander`), and
     - **full column rank (`Function.Injective (f2MatVec _)`, `explicitFullRankExpanderMat_injective`)**.

2. **Planted Linear CNFs & Clause-Skeleton Invariance (`plantedLinearCNF`, `Section 2`):**
   - Defines `plantedLinearCNF A α* := f2LinearSystemCNF A (f2MatVec A α*)`.
   - Proves unconditional satisfiability (`plantedLinearCNF_sat`), unique satisfiability when `A` has
     full column rank (`plantedLinearCNF_unique_sat`), width/size bounds (`plantedLinearCNF_props`),
     unsigned skeleton invariance (`f2LinearSystemCNF_skel_eq`), and deterministic row lookup
     `clauseRowIdx` preserving clauses on matching RHS coordinates.

3. **Forced-Variable Closure, Exact `1/2` Affine Indistinguishability, & Boundary Bound (`Section 3`):**
   - Defines `ForcedVar A V Q j` (whether `e_j` lies in `rowspan(A_Q)` modulo coordinates `V`).
   - Using `f2_inconsistent_has_dual_cert`, proves `not_forcedVar_exists_flip` and
     **Exact Local Indistinguishability (`ahi_local_indistinguishability`)**: whenever
     `¬ ForcedVar A (domFinset ρ) Q j`, the affine subspace `affSubspace A ρ α* Q` splits
     **exactly `50/50`** on variable `j` (`2 * card(α j = true) = card(affSubspace)`).
   - Via constructive pivot-column extraction (`exists_row_comb_high_weight`), proves the linear
     boundary-expansion closure bound `forcedVar_card_bound`: `(c - 1) * |ForcedVar(V, Q)| ≤ |V|`
     whenever `|Q| ≤ r` in any `(r, c)`-boundary expander (`2 ≤ c`).

4. **Expander Core & Exponential `DAGRes`/`TreeRes` Wrong-Branch Lower Bound (`Section 4`):**
   - Formalizes `unitRows A ρ` (`R_unit` with `2 * |unitRows| ≤ |V|`) and the greedy maximal
     non-expanding core `greedyExpandCore A V I₀ r` (`3 * |I*| ≤ 2 * |V|`).
   - Proves **`planted_wrong_branch_dagRes_exp_lb`**: for any `ρ` consistent with `α*`
     (`|dom(ρ)| ≤ r / 2`) and any unassigned `v ∉ ForcedVar A (domFinset ρ) I*`, flipping `v ← ¬α*(v)`
     produces an unsatisfiable residual formula whose `ValidRowBlockSystem` forces `DAGRes` width
     `≥ r / 4 + 1`, `TreeRes` size `≥ 2 ^ (r / 4 + 1 - 9)`, `DAGRes` size
     `≥ 2 ^ ((r / 4 + 1 - 9) ^ 2 / (8 * n))`, and failed `DPLLSatTree` step count `≥ 2 ^ (r / 4 - 8)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AHIPlantedLinearSatHardnessCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BKPSDPLLOrderedAverageCase
open PNP.AHIMyopicDrunkenDPLLCore

/-! ## Section 1: Explicit Full-Column-Rank `(n / 40000000, 3)`-Boundary Expander -/

private def pinnedCol {n : Nat} (hn : 2000 ≤ n) (i : Fin (72 * n)) : Fin n :=
  ⟨i.val % n, Nat.mod_lt i.val (by omega)⟩

private abbrev PinnedElem {n : Nat} (hn : 2000 ≤ n) (i : Fin (72 * n)) : Type :=
  { R : Finset (Fin n) // R ∈ (Finset.univ.erase (pinnedCol hn i)).powersetCard 8 }

private abbrev PinnedSpace {n : Nat} (hn : 2000 ≤ n) : Type :=
  ∀ i : Fin (72 * n), PinnedElem hn i

private lemma card_pinnedElem {n : Nat} (hn : 2000 ≤ n) (i : Fin (72 * n)) :
    Fintype.card (PinnedElem hn i) = Nat.choose (n - 1) 8 := by
  simp only [PinnedElem, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma card_pinnedSpace {n : Nat} (hn : 2000 ≤ n) :
    Fintype.card (PinnedSpace hn) = (Nat.choose (n - 1) 8) ^ (72 * n) := by
  rw [Fintype.card_pi]
  simp only [card_pinnedElem, Finset.prod_const, Finset.card_fin]

private lemma card_pinned_restricted_prod {n : Nat} (hn : 2000 ≤ n)
    (I : Finset (Fin (72 * n)))
    (P : (i : Fin (72 * n)) → PinnedElem hn i → Prop) [∀ i x, Decidable (P i x)] :
    ((Finset.univ : Finset (PinnedSpace hn)).filter (fun f => ∀ i ∈ I, P i (f i))).card =
      (∏ i ∈ I, ((Finset.univ : Finset (PinnedElem hn i)).filter (P i)).card) *
        (Nat.choose (n - 1) 8) ^ (72 * n - I.card) := by
  classical
  let SubT : Fin (72 * n) → Type := fun i => { x : PinnedElem hn i // i ∈ I → P i x }
  let e : (∀ i : Fin (72 * n), SubT i) ≃
      { f : PinnedSpace hn // ∀ i ∈ I, P i (f i) } :=
    { toFun := fun g => ⟨fun i => (g i).1, fun i hi => (g i).2 hi⟩
      invFun := fun f i => ⟨f.1 i, fun hi => f.2 i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ((Finset.univ : Finset (PinnedSpace hn)).filter (fun f => ∀ i ∈ I, P i (f i))).card =
      Fintype.card { f : PinnedSpace hn // ∀ i ∈ I, P i (f i) } :=
    (Fintype.card_subtype _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_pi, ← Finset.prod_mul_prod_compl I]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [hi]
  · have hcc : Iᶜ.card = 72 * n - I.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcc, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hnin : i ∉ I := Finset.mem_compl.mp hi
    rw [← card_pinnedElem hn i, Fintype.card_subtype]
    have hs : (Finset.univ.filter fun x : PinnedElem hn i => i ∈ I → P i x) = Finset.univ := by
      ext x; simp [hnin]
    rw [hs, Finset.card_univ]

private lemma prod_le_pow_nat {ι : Type} (s : Finset ι) (g : ι → Nat) (B : Nat)
    (hB : ∀ i ∈ s, g i ≤ B) : (∏ i ∈ s, g i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact Nat.mul_le_mul (hB a (Finset.mem_insert_self a s))
        (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

private lemma prod_le_pow_real {ι : Type} (s : Finset ι) (g : ι → ℝ) (B : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hB : ∀ i ∈ s, g i ≤ B) : (∏ i ∈ s, g i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hB a (Finset.mem_insert_self a s))
        (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hB i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (le_trans (hg a (Finset.mem_insert_self a s)) (hB a (Finset.mem_insert_self a s)))

private lemma card_pinned_restricted {n : Nat} (hn : 2000 ≤ n)
    (I : Finset (Fin (72 * n)))
    (P : (i : Fin (72 * n)) → PinnedElem hn i → Prop) [∀ i x, Decidable (P i x)]
    (B : Nat) (hB : ∀ i ∈ I, ((Finset.univ : Finset (PinnedElem hn i)).filter (P i)).card ≤ B) :
    ((Finset.univ : Finset (PinnedSpace hn)).filter (fun f => ∀ i ∈ I, P i (f i))).card ≤
      B ^ I.card * (Nat.choose (n - 1) 8) ^ (72 * n - I.card) := by
  rw [card_pinned_restricted_prod hn I P]
  exact Nat.mul_le_mul_right _ (prod_le_pow_nat I _ B hB)

private lemma pinnedElem_notMem {n : Nat} (hn : 2000 ≤ n) {i : Fin (72 * n)}
    (x : PinnedElem hn i) : pinnedCol hn i ∉ x.1 := by
  have hx := Finset.mem_powersetCard.mp x.2
  intro hmem
  exact (Finset.mem_erase.mp (hx.1 hmem)).1 rfl

private lemma pinnedElem_card {n : Nat} (hn : 2000 ≤ n) {i : Fin (72 * n)}
    (x : PinnedElem hn i) : x.1.card = 8 :=
  (Finset.mem_powersetCard.mp x.2).2

private lemma real_exp_one_le_ten_ninths : Real.exp 1 ≤ (10 / 9 : ℝ) ^ 10 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (- (1 / 10 : ℝ)) := by
    have h := Real.add_one_le_exp (- (1 / 10 : ℝ))
    linarith
  have h2 : Real.exp (1 / 10 : ℝ) ≤ (10 / 9 : ℝ) := by
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by positivity) hpos] at h1
    linarith
  have hpow : (Real.exp (1 / 10 : ℝ)) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 10
  have heq : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rwa [heq] at hpow

private lemma choose_real_le_exp_div {M K : Nat} (hK : 1 ≤ K) :
    (Nat.choose M K : ℝ) ≤ ((M : ℝ) * Real.exp 1 / (K : ℝ)) ^ K := by
  have hdesc : Nat.choose M K * K.factorial = M.descFactorial K := by
    rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hpow_nat : Nat.choose M K * K.factorial ≤ M ^ K := by
    rw [hdesc]; exact Nat.descFactorial_le_pow M K
  have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hchoose_le : (Nat.choose M K : ℝ) ≤ (M : ℝ) ^ K / (K.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]; exact_mod_cast hpow_nat
  have hterm_le_exp : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (K : ℝ)) (by positivity) (K + 1)
    have hmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
    exact le_trans (Finset.single_le_sum (f := fun j : Nat => (K : ℝ) ^ j / (j.factorial : ℝ))
      (fun _ _ => by positivity) hmem) hsum
  have hexp_eq : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_eq] at hterm_le_exp
  have hinv_fact : (1 : ℝ) / (K.factorial : ℝ) ≤ (Real.exp 1) ^ K / (K : ℝ) ^ K := by
    rw [div_le_div_iff₀ hfact_pos (pow_pos hKpos K)]
    have h2 : (K : ℝ) ^ K ≤ (Real.exp 1) ^ K * (K.factorial : ℝ) := by
      rw [← div_le_iff₀ hfact_pos]; exact hterm_le_exp
    linarith
  calc (Nat.choose M K : ℝ)
      ≤ (M : ℝ) ^ K / (K.factorial : ℝ) := hchoose_le
    _ = (M : ℝ) ^ K * (1 / (K.factorial : ℝ)) := by ring
    _ ≤ (M : ℝ) ^ K * ((Real.exp 1) ^ K / (K : ℝ) ^ K) := by gcongr
    _ = ((M : ℝ) * Real.exp 1 / (K : ℝ)) ^ K := by rw [div_pow, mul_pow]; ring

private lemma choose_ratio_le_pow {M N K : Nat} (hN : K ≤ N) (_hMN : M ≤ N) :
    (Nat.choose M K : ℝ) / (Nat.choose N K : ℝ) ≤ ((M : ℝ) / ((N - K + 1 : Nat) : ℝ)) ^ K := by
  by_cases hMK : M < K
  · rw [Nat.choose_eq_zero_of_lt hMK, Nat.cast_zero, zero_div]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) K
  have hK_le_M : K ≤ M := Nat.le_of_not_lt hMK
  have h1 : (Nat.choose M K : ℝ) / (Nat.choose N K : ℝ) =
      (M.descFactorial K : ℝ) / (N.descFactorial K : ℝ) := by
    have hfact_ne : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
    rw [Nat.descFactorial_eq_factorial_mul_choose M K,
      Nat.descFactorial_eq_factorial_mul_choose N K]
    push_cast
    field_simp [hfact_ne]
  rw [h1]
  have hdesc_pos : (0 : ℝ) < (N.descFactorial K : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hN
  have hlow_pos : (0 : ℝ) < ((N - K + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - K + 1)
  have hpow_low_nat : (N - K + 1) ^ K ≤ N.descFactorial K := by
    clear h1 hdesc_pos hlow_pos hK_le_M hMK
    induction K with
    | zero => simp
    | succ k ih =>
        have hk_le_N : k ≤ N := Nat.le_of_succ_le hN
        have hstep := ih hk_le_N
        have hbase : (N - (k + 1) + 1) ^ k ≤ (N - k + 1) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have ih_step : (N - (k + 1) + 1) ^ k ≤ N.descFactorial k := le_trans hbase hstep
        have hinc : N - (k + 1) + 1 ≤ N - k := by omega
        rw [Nat.descFactorial_succ, Nat.pow_succ]
        rw [Nat.mul_comm (N - k)]
        exact Nat.mul_le_mul ih_step hinc
  have hpow_low_le : ((N - K + 1 : Nat) : ℝ) ^ K ≤ (N.descFactorial K : ℝ) := by
    exact_mod_cast hpow_low_nat
  have hnum_le : (M.descFactorial K : ℝ) ≤ (M : ℝ) ^ K := by
    exact_mod_cast Nat.descFactorial_le_pow M K
  rw [div_pow, div_le_div_iff₀ hdesc_pos (pow_pos hlow_pos K)]
  exact mul_le_mul hnum_le hpow_low_le (by positivity) (by positivity)

private lemma mul_choose_pred_eq {m k : Nat} (_hm : k + 1 ≤ m + 1) :
    (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
  have hdesc_id : ∀ a b : Nat, (a + 1) * a.descFactorial b = (a + 1).descFactorial (b + 1) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have heq : a + 1 - (b + 1) = a - b := by omega
        rw [heq, ← ih]; ring
  have hfact_pos : 0 < k.factorial := Nat.factorial_pos k
  have hlhs : k.factorial * ((m + 1) * Nat.choose m k) = (m + 1).descFactorial (k + 1) := by
    calc k.factorial * ((m + 1) * Nat.choose m k)
        = (m + 1) * (k.factorial * Nat.choose m k) := by ring
      _ = (m + 1) * m.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (m + 1).descFactorial (k + 1) := hdesc_id m k
  have hrhs : k.factorial * ((k + 1) * Nat.choose (m + 1) (k + 1)) =
      (m + 1).descFactorial (k + 1) := by
    calc k.factorial * ((k + 1) * Nat.choose (m + 1) (k + 1))
        = (k + 1).factorial * Nat.choose (m + 1) (k + 1) := by
          rw [Nat.factorial_succ]; ring
      _ = (m + 1).descFactorial (k + 1) :=
          (Nat.descFactorial_eq_factorial_mul_choose (m + 1) (k + 1)).symm
  exact Nat.eq_of_mul_eq_mul_left hfact_pos (hlhs.trans hrhs.symm)

private lemma card_pinned_badExp_lt {n : Nat} (hn : 2000 ≤ n) :
    4 * ((Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      ∃ I : Finset (Fin (72 * n)), 1 ≤ I.card ∧ I.card ≤ n / 40000000 ∧
        ∃ J : Finset (Fin n), J.card = 6 * I.card ∧
          ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J).card <
      Fintype.card (PinnedSpace hn) := by
  classical
  set r : Nat := n / 40000000
  let badSet : Finset (PinnedSpace hn) := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ I : Finset (Fin (72 * n)), 1 ≤ I.card ∧ I.card ≤ r ∧
      ∃ J : Finset (Fin n), J.card = 6 * I.card ∧
        ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J
  change 4 * badSet.card < Fintype.card (PinnedSpace hn)
  by_cases hr0 : r = 0
  · have hbad_empty : badSet = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨_, ⟨I, hI1, hIr, _⟩⟩ := Finset.mem_filter.mp hf
      omega
    rw [hbad_empty, Finset.card_empty, Nat.mul_zero, card_pinnedSpace]
    exact pow_pos (Nat.choose_pos (by omega)) (72 * n)
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hn_big : 40000000 ≤ n := by
    by_contra hlt
    exact hr0 (Nat.div_eq_of_lt (Nat.lt_of_not_le hlt))
  have htot_pos : (0 : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    rw [card_pinnedSpace]
    exact_mod_cast pow_pos (Nat.choose_pos (by omega)) (72 * n)
  let levelSet : Nat → Finset (PinnedSpace hn) := fun s =>
    (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      ∃ I ∈ (Finset.univ : Finset (Fin (72 * n))).powersetCard s,
        ∃ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * s),
          ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J
  have hsub_union : badSet ⊆ (Finset.Icc 2 r).biUnion levelSet := by
    intro f hf
    obtain ⟨_, I, hI1, hIr, J, hJlen, hIJ⟩ := Finset.mem_filter.mp hf
    have hI2 : 2 ≤ I.card := by
      by_contra hlt
      have hcard1 : I.card = 1 := by omega
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hsub := hIJ i₀ (Finset.mem_singleton_self i₀)
      have hcard_ins : (insert (pinnedCol hn i₀) (f i₀).1).card = 9 := by
        rw [Finset.card_insert_of_notMem (pinnedElem_notMem hn (f i₀)), pinnedElem_card hn (f i₀)]
      have hle := Finset.card_le_card hsub
      rw [hcard_ins, hJlen] at hle
      simp at hle
    simp only [levelSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_powersetCard]
    exact ⟨I.card, ⟨hI2, hIr⟩, I, ⟨Finset.subset_univ _, rfl⟩, J, ⟨Finset.subset_univ _, hJlen⟩, hIJ⟩
  have hlevel_bound : ∀ s ∈ Finset.Icc 2 r,
      ((levelSet s).card : ℝ) ≤ (1 / 4 : ℝ) ^ s * (Fintype.card (PinnedSpace hn) : ℝ) := by
    intro s hs
    obtain ⟨hs2, hsr⟩ := Finset.mem_Icc.mp hs
    have hperIJ : ∀ I ∈ (Finset.univ : Finset (Fin (72 * n))).powersetCard s,
        ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * s),
          ((Finset.univ : Finset (PinnedSpace hn)).filter
            (fun f => ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J)).card ≤
          (Nat.choose (6 * s) 8) ^ s * (Nat.choose (n - 1) 8) ^ (72 * n - s) := by
      intro I hI J hJ
      have hIcard : I.card = s := (Finset.mem_powersetCard.mp hI).2
      have hJcard : J.card = 6 * s := (Finset.mem_powersetCard.mp hJ).2
      have hcard := card_pinned_restricted hn I (fun i x => insert (pinnedCol hn i) x.1 ⊆ J)
        (Nat.choose (6 * s) 8) (fun i _ => by
          have hinj : ∀ x ∈ (Finset.univ : Finset (PinnedElem hn i)).filter
              (fun x => insert (pinnedCol hn i) x.1 ⊆ J), x.1 ∈ J.powersetCard 8 := by
            intro x hx
            obtain ⟨_, hsub⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_powersetCard.mpr
              ⟨Finset.Subset.trans (Finset.subset_insert _ _) hsub, pinnedElem_card hn x⟩
          have hcard_le : ((Finset.univ : Finset (PinnedElem hn i)).filter
              (fun x => insert (pinnedCol hn i) x.1 ⊆ J)).card ≤ (J.powersetCard 8).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) hinj ?_
            intro x _ y _ heq; exact Subtype.ext heq
          rwa [Finset.card_powersetCard, hJcard] at hcard_le)
      rwa [hIcard] at hcard
    have hlev_nat : (levelSet s).card ≤
        Nat.choose (72 * n) s * Nat.choose n (6 * s) *
          ((Nat.choose (6 * s) 8) ^ s * (Nat.choose (n - 1) 8) ^ (72 * n - s)) := by
      have hbi : levelSet s =
          ((Finset.univ : Finset (Fin (72 * n))).powersetCard s).biUnion fun I =>
            ((Finset.univ : Finset (Fin n)).powersetCard (6 * s)).biUnion fun J =>
              (Finset.univ : Finset (PinnedSpace hn)).filter
                (fun f => ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J) := by
        ext f
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      rw [hbi]
      refine le_trans Finset.card_biUnion_le ?_
      have hsum1 : (∑ I ∈ (Finset.univ : Finset (Fin (72 * n))).powersetCard s,
          (((Finset.univ : Finset (Fin n)).powersetCard (6 * s)).biUnion fun J =>
            (Finset.univ : Finset (PinnedSpace hn)).filter
              (fun f => ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J)).card) ≤
          ∑ I ∈ (Finset.univ : Finset (Fin (72 * n))).powersetCard s,
            Nat.choose n (6 * s) *
              ((Nat.choose (6 * s) 8) ^ s * (Nat.choose (n - 1) 8) ^ (72 * n - s)) := by
        refine Finset.sum_le_sum fun I hI => le_trans Finset.card_biUnion_le ?_
        calc (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * s),
              ((Finset.univ : Finset (PinnedSpace hn)).filter
                (fun f => ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J)).card)
            ≤ ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * s),
                (Nat.choose (6 * s) 8) ^ s * (Nat.choose (n - 1) 8) ^ (72 * n - s) :=
              Finset.sum_le_sum fun J hJ => hperIJ I hI J hJ
          _ = Nat.choose n (6 * s) *
                ((Nat.choose (6 * s) 8) ^ s * (Nat.choose (n - 1) 8) ^ (72 * n - s)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
      refine le_trans hsum1 ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
      exact le_of_eq (by ring)
    have hhs_le : s ≤ 72 * n := by omega
    have hpow_split : (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n) =
        (Nat.choose (n - 1) 8 : ℝ) ^ s * (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - s) := by
      rw [← pow_add, Nat.add_sub_of_le hhs_le]
    have h6s_le : 6 * s ≤ n - 1 := by omega
    have h8_le : 8 ≤ n - 1 := by omega
    have hc_ratio : (Nat.choose (6 * s) 8 : ℝ) / (Nat.choose (n - 1) 8 : ℝ) ≤
        ((6 * s : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 8 := by
      have hr := choose_ratio_le_pow (M := 6 * s) (N := n - 1) (K := 8) h8_le h6s_le
      have hsub_eq : n - 1 - 8 + 1 = n - 8 := by omega
      rw [hsub_eq] at hr
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hr
    have hc1 : (Nat.choose (72 * n) s : ℝ) ≤ ((72 * n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_real_le_exp_div (M := 72 * n) (K := s) (by omega)
    have hc2 : (Nat.choose n (6 * s) : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (6 * s : ℝ)) ^ (6 * s) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_real_le_exp_div (M := n) (K := 6 * s) (by omega)
    have hn8_pos : (0 : ℝ) < ((n - 8 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 8)
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hcn_pos : (0 : ℝ) < (Nat.choose (n - 1) 8 : ℝ) := by exact_mod_cast Nat.choose_pos h8_le
    have hcore_pos :
        ((Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
          ((Nat.choose (6 * s) 8 : ℝ) ^ s)) / (Nat.choose (n - 1) 8 : ℝ) ^ s ≤
        (1 / 4 : ℝ) ^ s := by
      have hpow_ratio : ((Nat.choose (6 * s) 8 : ℝ) ^ s) / (Nat.choose (n - 1) 8 : ℝ) ^ s ≤
          (((6 * s : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 8) ^ s := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hc_ratio s
      have hmul_le :
          (Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
            ((Nat.choose (6 * s) 8 : ℝ) ^ s / (Nat.choose (n - 1) 8 : ℝ) ^ s) ≤
          ((72 * n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            ((n : ℝ) * Real.exp 1 / (6 * s : ℝ)) ^ (6 * s) *
            (((6 * s : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 8) ^ s :=
        mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hpow_ratio
          (by positivity) (by positivity)
      have hcollapse :
          ((72 * n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            ((n : ℝ) * Real.exp 1 / (6 * s : ℝ)) ^ (6 * s) *
            (((6 * s : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 8) ^ s =
          (72 * (Real.exp 1) ^ 7 * 36 *
            ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7 *
            ((s : ℝ) / ((n - 8 : Nat) : ℝ))) ^ s := by
        have h6s_pow : ((n : ℝ) * Real.exp 1 / (6 * s : ℝ)) ^ (6 * s) =
            (((n : ℝ) * Real.exp 1 / (6 * s : ℝ)) ^ 6) ^ s := by
          rw [← pow_mul, mul_comm 6 s]
        rw [h6s_pow, ← mul_pow, ← mul_pow]
        congr 1
        have h6s_ne : (6 * (s : ℝ)) ≠ 0 := by positivity
        field_simp [hs_posR.ne', hn8_pos.ne', h6s_ne]
        ring
      have hbase_le :
          72 * (Real.exp 1) ^ 7 * 36 *
            ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7 *
            ((s : ℝ) / ((n - 8 : Nat) : ℝ)) ≤ 1 / 4 := by
        have h_e7 : (Real.exp 1) ^ 7 ≤ ((10 / 9 : ℝ) ^ 10) ^ 7 :=
          pow_le_pow_left₀ (by positivity) real_exp_one_le_ten_ninths 7
        have h_n8 : (n : ℝ) / ((n - 8 : Nat) : ℝ) ≤ (2000 : ℝ) / 1992 := by
          rw [div_le_div_iff₀ hn8_pos (by norm_num : (0 : ℝ) < 1992)]
          have hsub : ((n - 8 : Nat) : ℝ) = (n : ℝ) - 8 := by
            rw [Nat.cast_sub (by omega : 8 ≤ n)]; norm_num
          rw [hsub]
          have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h_n8_7 : ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7 ≤ 2 := by
          calc ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7
              ≤ ((2000 : ℝ) / 1992) ^ 7 := pow_le_pow_left₀ (by positivity) h_n8 7
            _ ≤ 2 := by norm_num
        have h_s_n8 : (s : ℝ) / ((n - 8 : Nat) : ℝ) ≤ 100 / (99 * 40000000 : ℝ) := by
          rw [div_le_div_iff₀ hn8_pos (by norm_num)]
          have hs_nat : 40000000 * s ≤ n :=
            Nat.le_trans (Nat.mul_le_mul_left 40000000 hsr) (Nat.mul_div_le n 40000000)
          have hn99 : 99 * n ≤ 100 * (n - 8) := by omega
          have hR : (99 : ℝ) * (40000000 * (s : ℝ)) ≤ 100 * ((n - 8 : Nat) : ℝ) := by
            exact_mod_cast Nat.le_trans (Nat.mul_le_mul_left 99 hs_nat) hn99
          linarith
        have hprod1 : 72 * (Real.exp 1) ^ 7 * 36 * ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7 ≤
            72 * ((10 / 9 : ℝ) ^ 10) ^ 7 * 36 * 2 := by gcongr
        have hprod2 : 72 * (Real.exp 1) ^ 7 * 36 * ((n : ℝ) / ((n - 8 : Nat) : ℝ)) ^ 7 *
            ((s : ℝ) / ((n - 8 : Nat) : ℝ)) ≤
            (72 * ((10 / 9 : ℝ) ^ 10) ^ 7 * 36 * 2) * (100 / (99 * 40000000 : ℝ)) := by gcongr
        linarith [show (72 * ((10 / 9 : ℝ) ^ 10) ^ 7 * 36 * 2) *
          (100 / (99 * 40000000 : ℝ)) ≤ 1 / 4 by norm_num]
      calc ((Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
              (Nat.choose (6 * s) 8 : ℝ) ^ s) / (Nat.choose (n - 1) 8 : ℝ) ^ s
          = (Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
              ((Nat.choose (6 * s) 8 : ℝ) ^ s / (Nat.choose (n - 1) 8 : ℝ) ^ s) := by ring
        _ ≤ _ := hmul_le
        _ = _ := hcollapse
        _ ≤ (1 / 4 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
    have h1 : ((levelSet s).card : ℝ) ≤
        (Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
          ((Nat.choose (6 * s) 8 : ℝ) ^ s * (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - s)) := by
      exact_mod_cast hlev_nat
    have hsplit2 : ((levelSet s).card : ℝ) ≤
        (((Nat.choose (72 * n) s : ℝ) * (Nat.choose n (6 * s) : ℝ) *
          (Nat.choose (6 * s) 8 : ℝ) ^ s) / (Nat.choose (n - 1) 8 : ℝ) ^ s) *
        ((Nat.choose (n - 1) 8 : ℝ) ^ s * (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - s)) := by
      refine le_trans h1 (le_of_eq ?_)
      have hpos_pow : (Nat.choose (n - 1) 8 : ℝ) ^ s ≠ 0 := (pow_pos hcn_pos s).ne'
      field_simp [hpos_pow]
    have h2 := le_trans hsplit2 (mul_le_mul_of_nonneg_right hcore_pos (by positivity))
    have hcardR : (Fintype.card (PinnedSpace hn) : ℝ) = (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n) := by
      rw [card_pinnedSpace hn]; push_cast; rfl
    rw [← hpow_split, ← hcardR] at h2
    exact h2
  have hgeom : (∑ s ∈ Finset.Icc 2 r, (1 / 4 : ℝ) ^ s) < 1 / 4 := by
    have hsplit : (∑ s ∈ Finset.Icc 2 r, (1 / 4 : ℝ) ^ s) ≤
        ∑ s ∈ Finset.Ico 2 (r + 1), (1 / 4 : ℝ) ^ s := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => ?_) (fun _ _ _ => by positivity)
      obtain ⟨h2, hr'⟩ := Finset.mem_Icc.mp hx
      exact Finset.mem_Ico.mpr ⟨h2, Nat.lt_succ_of_le hr'⟩
    have hge_id : ∀ M : Nat, 1 ≤ M →
        (3 : ℝ) / 4 * (∑ s ∈ Finset.Ico 2 (M + 1), (1 / 4 : ℝ) ^ s) =
          (1 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ (M + 1) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp [Finset.sum_Ico_succ_top]
      | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), mul_add, ih, pow_succ]; ring
    have hge_id_r := hge_id r hr_pos
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (r + 1) := by positivity
    linarith
  have hbad_real : (badSet.card : ℝ) ≤
      (∑ s ∈ Finset.Icc 2 r, (1 / 4 : ℝ) ^ s) * (Fintype.card (PinnedSpace hn) : ℝ) := by
    have h1 : (badSet.card : ℝ) ≤ ∑ s ∈ Finset.Icc 2 r, ((levelSet s).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    calc (badSet.card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 2 r, ((levelSet s).card : ℝ) := h1
      _ ≤ ∑ s ∈ Finset.Icc 2 r, (1 / 4 : ℝ) ^ s * (Fintype.card (PinnedSpace hn) : ℝ) :=
          Finset.sum_le_sum fun s hs => hlevel_bound s hs
      _ = (∑ s ∈ Finset.Icc 2 r, (1 / 4 : ℝ) ^ s) * (Fintype.card (PinnedSpace hn) : ℝ) := by
          rw [Finset.sum_mul]
  have h4_real : 4 * (badSet.card : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    have hlt := mul_lt_mul_of_pos_right hgeom htot_pos
    linarith
  exact_mod_cast h4_real

private def pinnedMat {n : Nat} (hn : 2000 ≤ n) (f : PinnedSpace hn) :
    F2Matrix (72 * n) n :=
  fun i j => decide (j = pinnedCol hn i ∨ j ∈ (f i).1)

private lemma pinnedCol_fiber_card {n : Nat} (hn : 2000 ≤ n) (W : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin (72 * n))).filter (fun i => pinnedCol hn i ∈ W)).card =
      72 * W.card := by
  classical
  let e : (Fin 72 × { j : Fin n // j ∈ W }) ≃
      { i : Fin (72 * n) // pinnedCol hn i ∈ W } :=
    { toFun := fun ⟨q, j⟩ =>
        ⟨⟨q.val * n + j.1.val, by
            have hq : q.val ≤ 71 := Nat.lt_succ_iff.mp q.isLt
            have hj : j.1.val < n := j.1.isLt
            nlinarith⟩, by
          show (⟨(q.val * n + j.1.val) % n, _⟩ : Fin n) ∈ W
          have hmod : (q.val * n + j.1.val) % n = j.1.val := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt j.1.isLt]
          have hfin : (⟨(q.val * n + j.1.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j.1 :=
            Fin.ext hmod
          rw [hfin]
          exact j.2⟩
      invFun := fun i =>
        (⟨i.1.val / n, Nat.div_lt_of_lt_mul (by linarith [i.1.isLt])⟩,
         ⟨pinnedCol hn i.1, i.2⟩)
      left_inv := fun ⟨q, j⟩ => by
        ext
        · dsimp only
          have hj : j.1.val < n := j.1.isLt
          have hn0 : 0 < n := by omega
          calc (q.val * n + j.1.val) / n
              = q.val + j.1.val / n := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn0, Nat.add_comm]
            _ = q.val + 0 := by rw [Nat.div_eq_of_lt hj]
            _ = q.val := Nat.add_zero q.val
        · dsimp only [pinnedCol]
          rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt j.1.isLt]
      right_inv := fun i => by
        apply Subtype.ext; apply Fin.ext
        dsimp only [pinnedCol]
        have hdm := Nat.div_add_mod i.1.val n
        rw [Nat.mul_comm] at hdm
        exact hdm }
  have h1 : ((Finset.univ : Finset (Fin (72 * n))).filter (fun i => pinnedCol hn i ∈ W)).card =
      Fintype.card { i : Fin (72 * n) // pinnedCol hn i ∈ W } :=
    (Fintype.card_subtype _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

private lemma xor_pinnedRow_parity {n : Nat} (hn : 2000 ≤ n) (f : PinnedSpace hn)
    (i : Fin (72 * n)) (v : Fin n → Bool) :
    f2Dot (pinnedMat hn f i) v =
      xor (v (pinnedCol hn i))
        (decide (((f i).1.filter (fun j => v j = true)).card % 2 = 1)) := by
  rw [f2Dot_eq_xorList]
  have hxor_finset : ∀ (S : Finset (Fin n)),
      xorList (fun j => decide (j ∈ S) && v j) (List.finRange n) =
        decide ((S.filter (fun j => v j = true)).card % 2 = 1) := by
    intro S
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.notMem_empty, decide_false, Bool.false_and, Finset.filter_empty,
          Finset.card_empty, Nat.zero_mod, Nat.zero_ne_one]
        clear * -
        induction (List.finRange n) with
        | nil => rfl
        | cons a as ih => rw [xorList, Bool.false_xor, ih]
    | @insert a S ha ih =>
        have hpt : ∀ j : Fin n,
            (decide (j ∈ insert a S) && v j) =
              xor (decide (j ∈ S) && v j) (if j = a then v a else false) := fun j => by
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        have hcongr : xorList (fun j => decide (j ∈ insert a S) && v j) (List.finRange n) =
            xor (xorList (fun j => decide (j ∈ S) && v j) (List.finRange n))
                (xorList (fun j => if j = a then v a else false) (List.finRange n)) := by
          have hc : xorList (fun j => decide (j ∈ insert a S) && v j) (List.finRange n) =
              xorList (fun j => xor (decide (j ∈ S) && v j) (if j = a then v a else false))
                (List.finRange n) := by
            clear ih
            suffices h : ∀ l : List (Fin n),
                xorList (fun j => decide (j ∈ insert a S) && v j) l =
                  xorList (fun j => xor (decide (j ∈ S) && v j) (if j = a then v a else false)) l from
              h (List.finRange n)
            intro l
            induction l with
            | nil => rfl
            | cons y ys ihl => rw [xorList, xorList, hpt y, ihl]
          rw [hc]
          clear hc hpt ha ih
          induction (List.finRange n) with
          | nil => rfl
          | cons y ys ihl =>
              rw [xorList, xorList, xorList, ihl]
              cases decide (y ∈ S) && v y <;> cases (if y = a then v a else false) <;>
                cases xorList (fun j => decide (j ∈ S) && v j) ys <;>
                cases xorList (fun j => if j = a then v a else false) ys <;> rfl
        have hsingle : xorList (fun j => if j = a then v a else false) (List.finRange n) = v a := by
          suffices hgen : ∀ l : List (Fin n), l.Nodup →
              xorList (fun j => if j = a then v a else false) l = if a ∈ l then v a else false from
            by simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)
          intro l hnd
          induction l with
          | nil => simp [xorList]
          | cons y ys ihl =>
              obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
              rw [xorList, ihl hys_nd]
              by_cases hya : y = a
              · subst hya; simp [hy_nin]
              · have hne : a ≠ y := Ne.symm hya
                simp [hya, hne]
        rw [hcongr, ih, hsingle, Finset.filter_insert]
        cases hva : v a with
        | false => simp
        | true =>
            have ha_nin : a ∉ S.filter (fun j => v j = true) := fun hm =>
              ha (Finset.mem_filter.mp hm).1
            simp only [↓reduceIte, Finset.card_insert_of_notMem ha_nin]
            by_cases h1 : (S.filter (fun j => v j = true)).card % 2 = 1
            · have h0 : ((S.filter (fun j => v j = true)).card + 1) % 2 ≠ 1 := by omega
              simp [h1, h0]
            · have h0 : ((S.filter (fun j => v j = true)).card + 1) % 2 = 1 := by omega
              simp [h1, h0]
  have h1 : xorList (fun j => pinnedMat hn f i j && v j) (List.finRange n) =
      xorList (fun j => decide (j ∈ insert (pinnedCol hn i) (f i).1) && v j) (List.finRange n) := by
    suffices h : ∀ l : List (Fin n),
        xorList (fun j => pinnedMat hn f i j && v j) l =
          xorList (fun j => decide (j ∈ insert (pinnedCol hn i) (f i).1) && v j) l from
      h (List.finRange n)
    intro l
    induction l with
    | nil => rfl
    | cons y ys ih =>
        rw [xorList, xorList, ih]
        congr 1
        dsimp only [pinnedMat]
        cases v y <;> simp [Finset.mem_insert]
  rw [h1, hxor_finset]
  have hnin : pinnedCol hn i ∉ (f i).1.filter (fun j => v j = true) := fun hm =>
    pinnedElem_notMem hn (f i) (Finset.mem_filter.mp hm).1
  rw [Finset.filter_insert]
  cases hv : v (pinnedCol hn i) with
  | false => simp
  | true =>
      simp only [↓reduceIte, Finset.card_insert_of_notMem hnin]
      by_cases h1 : ((f i).1.filter (fun j => v j = true)).card % 2 = 1
      · have h0 : (((f i).1.filter (fun j => v j = true)).card + 1) % 2 ≠ 1 := by omega
        simp [h1, h0]
      · have h0 : (((f i).1.filter (fun j => v j = true)).card + 1) % 2 = 1 := by omega
        simp [h1, h0]

private lemma card_pinnedElem_inter_nonempty {n : Nat} (hn : 2000 ≤ n) (i : Fin (72 * n))
    (T : Finset (Fin n)) (hT_sub : T ⊆ Finset.univ.erase (pinnedCol hn i)) :
    (n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter
      (fun x => (x.1 ∩ T).Nonempty)).card ≤
      8 * T.card * Nat.choose (n - 1) 8 := by
  classical
  let Free := Finset.univ.erase (pinnedCol hn i)
  have hFree_card : Free.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hsub_union : ((Finset.univ : Finset (PinnedElem hn i)).filter
      (fun x => (x.1 ∩ T).Nonempty)).image Subtype.val ⊆
      T.biUnion (fun t => (Free.erase t).powersetCard 7 |>.image (insert t)) := by
    intro R hR
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht_R, ht_T⟩ := Finset.mem_inter.mp ht
    refine Finset.mem_biUnion.mpr ⟨t, ht_T, Finset.mem_image.mpr ⟨x.1.erase t, ?_, ?_⟩⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨hne, hyR⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_powersetCard.mp x.2).1 hyR⟩
      · rw [Finset.card_erase_of_mem ht_R, pinnedElem_card hn x]
    · exact Finset.insert_erase ht_R
  have hinj : (((Finset.univ : Finset (PinnedElem hn i)).filter
      (fun x => (x.1 ∩ T).Nonempty)).image Subtype.val).card =
      ((Finset.univ : Finset (PinnedElem hn i)).filter (fun x => (x.1 ∩ T).Nonempty)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hcount : ((Finset.univ : Finset (PinnedElem hn i)).filter
      (fun x => (x.1 ∩ T).Nonempty)).card ≤ T.card * Nat.choose (n - 2) 7 := by
    rw [← hinj]
    refine le_trans (Finset.card_le_card hsub_union) (le_trans Finset.card_biUnion_le ?_)
    calc (∑ t ∈ T, ((Free.erase t).powersetCard 7 |>.image (insert t)).card)
        ≤ ∑ t ∈ T, ((Free.erase t).powersetCard 7).card :=
          Finset.sum_le_sum fun t _ => Finset.card_image_le
      _ = ∑ _t ∈ T, Nat.choose (n - 2) 7 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem (hT_sub ht), hFree_card]
          have hsub2 : n - 1 - 1 = n - 2 := by omega
          rw [hsub2]
      _ = T.card * Nat.choose (n - 2) 7 := by rw [Finset.sum_const, smul_eq_mul]
  have hpas : (n - 1) * Nat.choose (n - 2) 7 = 8 * Nat.choose (n - 1) 8 := by
    have h := mul_choose_pred_eq (m := n - 2) (k := 7) (by omega)
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    rwa [hn1] at h
  calc (n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter
          (fun x => (x.1 ∩ T).Nonempty)).card
      ≤ (n - 1) * (T.card * Nat.choose (n - 2) 7) := Nat.mul_le_mul_left _ hcount
    _ = T.card * ((n - 1) * Nat.choose (n - 2) 7) := by ring
    _ = T.card * (8 * Nat.choose (n - 1) 8) := by rw [hpas]
    _ = 8 * T.card * Nat.choose (n - 1) 8 := by ring

private lemma card_pinned_badKer_low_lt {n : Nat} (hn : 2000 ≤ n) :
    4 * ((Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      ∃ v : Fin n → Bool,
        2 ≤ (Finset.univ.filter fun j => v j = true).card ∧
        (Finset.univ.filter fun j => v j = true).card ≤ n / 40 ∧
        f2MatVec (pinnedMat hn f) v = fun _ => false).card <
      Fintype.card (PinnedSpace hn) := by
  classical
  let badLow : Finset (PinnedSpace hn) := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      2 ≤ (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card ≤ n / 40 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  change 4 * badLow.card < Fintype.card (PinnedSpace hn)
  let badForVec : (Fin n → Bool) → Finset (PinnedSpace hn) := fun v =>
    (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      f2MatVec (pinnedMat hn f) v = fun _ => false
  let vecsW : Nat → Finset (Fin n → Bool) := fun w =>
    (Finset.univ : Finset (Fin n → Bool)).filter fun v =>
      (Finset.univ.filter fun j => v j = true).card = w
  have hvecsW_card : ∀ w : Nat, (vecsW w).card = Nat.choose n w := by
    intro w
    let e : { v : Fin n → Bool // (Finset.univ.filter fun j => v j = true).card = w } ≃
        { W : Finset (Fin n) // W ∈ (Finset.univ : Finset (Fin n)).powersetCard w } :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨Finset.univ.filter (fun j => v j = true),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩⟩
        invFun := fun ⟨W, hW⟩ =>
          ⟨fun j => decide (j ∈ W), by
            simpa using (Finset.mem_powersetCard.mp hW).2⟩
        left_inv := fun ⟨v, _⟩ => by ext j; simp
        right_inv := fun ⟨W, _⟩ => by ext j; simp }
    have h1 : (vecsW w).card = Fintype.card
        { v : Fin n → Bool // (Finset.univ.filter fun j => v j = true).card = w } :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  have hsub_union : badLow ⊆ (Finset.Icc 2 (n / 40)).biUnion (fun w => (vecsW w).biUnion badForVec) := by
    intro f hf
    obtain ⟨_, v, hw2, hw40, hzero⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hw2, hw40⟩,
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩⟩
  have hperVec : ∀ w : Nat, 2 ≤ w → w ≤ n / 40 → ∀ v ∈ vecsW w,
      ((badForVec v).card : ℝ) ≤
        (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w)) * (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n) := by
    intro w hw2 hw40 v hv
    have hW_card : (Finset.univ.filter fun j => v j = true).card = w :=
      (Finset.mem_filter.mp hv).2
    let W := Finset.univ.filter fun j => v j = true
    let I := (Finset.univ : Finset (Fin (72 * n))).filter (fun i => pinnedCol hn i ∈ W)
    have hI_card : I.card = 72 * w := by rw [pinnedCol_fiber_card hn W, hW_card]
    let rowPred : (i : Fin (72 * n)) → PinnedElem hn i → Prop :=
      fun i x => (x.1 ∩ (W.erase (pinnedCol hn i))).Nonempty
    have hsub_restr : badForVec v ⊆
        (Finset.univ : Finset (PinnedSpace hn)).filter (fun f => ∀ i ∈ I, rowPred i (f i)) := by
      intro f hf
      have hzero := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hiW : pinnedCol hn i ∈ W := (Finset.mem_filter.mp hi).2
      have hvp : v (pinnedCol hn i) = true := (Finset.mem_filter.mp hiW).2
      have hdot : f2Dot (pinnedMat hn f i) v = false := congrFun hzero i
      rw [xor_pinnedRow_parity hn f i v, hvp] at hdot
      have hmod1 : ((f i).1.filter (fun j => v j = true)).card % 2 = 1 := by
        by_contra hne; simp [hne] at hdot
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ((f i).1.filter (fun j => v j = true)).card)
      obtain ⟨hj_f, hj_v⟩ := Finset.mem_filter.mp hj
      have hj_ne : j ≠ pinnedCol hn i := fun heq => pinnedElem_notMem hn (f i) (heq ▸ hj_f)
      exact ⟨j, Finset.mem_inter.mpr ⟨hj_f, Finset.mem_erase.mpr ⟨hj_ne,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_v⟩⟩⟩⟩
    have hB_real : ∀ i ∈ I,
        (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ) ≤
          ((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (Nat.choose (n - 1) 8 : ℝ) := by
      intro i _
      have h1 := card_pinnedElem_inter_nonempty hn i (W.erase (pinnedCol hn i))
        (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have hcard_le : (W.erase (pinnedCol hn i)).card ≤ w := by
        rw [← hW_card]; exact Finset.card_erase_le
      have h2 : (n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card ≤
          8 * w * Nat.choose (n - 1) 8 := by
        calc (n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card
            ≤ 8 * (W.erase (pinnedCol hn i)).card * Nat.choose (n - 1) 8 := h1
          _ ≤ 8 * w * Nat.choose (n - 1) 8 := by gcongr
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsub1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hcast : ((n : ℝ) - 1) *
          (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ) ≤
          (8 * (w : ℝ)) * (Nat.choose (n - 1) 8 : ℝ) := by
        rw [← hsub1]; exact_mod_cast h2
      have hdiv : (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ) ≤
          (8 * (w : ℝ) * (Nat.choose (n - 1) 8 : ℝ)) / ((n : ℝ) - 1) :=
        (le_div_iff₀ hn1_pos).mpr (by linarith)
      linarith [show (8 * (w : ℝ) * (Nat.choose (n - 1) 8 : ℝ)) / ((n : ℝ) - 1) =
        ((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (Nat.choose (n - 1) 8 : ℝ) by ring]
    have h_le : (badForVec v).card ≤
        (∏ i ∈ I, ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card) *
        (Nat.choose (n - 1) 8) ^ (72 * n - I.card) := by
      rw [← card_pinned_restricted_prod hn I rowPred]
      exact Finset.card_le_card hsub_restr
    have hR : ((badForVec v).card : ℝ) ≤
        (∏ i ∈ I, (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ)) *
        (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) := by exact_mod_cast h_le
    have hI_le_tot : I.card ≤ 72 * n := by
      rw [hI_card]; have : w ≤ n := by omega
      exact Nat.mul_le_mul_left 72 this
    calc ((badForVec v).card : ℝ)
        ≤ (∏ i ∈ I, (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ)) *
            (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) := hR
      _ ≤ (((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (Nat.choose (n - 1) 8 : ℝ)) ^ I.card *
            (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) :=
          mul_le_mul_of_nonneg_right
            (prod_le_pow_real I _ _ (fun _ _ => Nat.cast_nonneg _) (fun i hi => hB_real i hi))
            (by positivity)
      _ = (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ I.card) *
            ((Nat.choose (n - 1) 8 : ℝ) ^ I.card *
              (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card)) := by
          rw [mul_pow]; ring
      _ = (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w)) * (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n) := by
          rw [← pow_add, Nat.add_sub_of_le hI_le_tot, hI_card]
  have hlev_le : ∀ w ∈ Finset.Icc 2 (n / 40),
      (((vecsW w).biUnion badForVec).card : ℝ) ≤
        (1 / 16 : ℝ) ^ w * (Fintype.card (PinnedSpace hn) : ℝ) := by
    intro w hw
    obtain ⟨hw2, hw40⟩ := Finset.mem_Icc.mp hw
    have hw_posR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hc_nw : (Nat.choose n w : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (w : ℝ)) ^ w :=
      choose_real_le_exp_div (by omega : 1 ≤ w)
    have hratio : (8 * (w : ℝ)) / ((n : ℝ) - 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 4)]
      have h40 : 40 * w ≤ n := Nat.le_trans (Nat.mul_le_mul_left 40 hw40) (Nat.mul_div_le n 40)
      have hnat : 32 * w ≤ n - 1 := by omega
      have hsub1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hR : 32 * (w : ℝ) ≤ (n : ℝ) - 1 := by rw [← hsub1]; exact_mod_cast hnat
      linarith
    have hpow72 : (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w)) ≤
        (((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (1 / 4 : ℝ) ^ 71) ^ w := by
      have hsp : 72 * w = w + 71 * w := by ring
      rw [hsp, pow_add, pow_mul, mul_pow]
      have h71 : (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ 71) ^ w ≤ ((1 / 4 : ℝ) ^ 71) ^ w :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hratio 71) w
      gcongr
    have hbase : ((n : ℝ) * Real.exp 1 / (w : ℝ)) * (((8 * (w : ℝ)) / ((n : ℝ) - 1)) *
        (1 / 4 : ℝ) ^ 71) ≤ 1 / 16 := by
      have hexp3 : Real.exp 1 ≤ 3 := by linarith [real_exp_one_le_ten_ninths, show ((10 / 9 : ℝ) ^ 10 ≤ 3) by norm_num]
      have hn_ratio : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn1_pos]
        have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have heq : ((n : ℝ) * Real.exp 1 / (w : ℝ)) * (((8 * (w : ℝ)) / ((n : ℝ) - 1)) *
          (1 / 4 : ℝ) ^ 71) =
          (Real.exp 1 * 8 * ((n : ℝ) / ((n : ℝ) - 1))) * (1 / 4 : ℝ) ^ 71 := by
        field_simp [hw_posR.ne', hn1_pos.ne']
      rw [heq]
      have hmul_le : Real.exp 1 * 8 * ((n : ℝ) / ((n : ℝ) - 1)) ≤ 3 * 8 * 2 := by gcongr
      have htot : (Real.exp 1 * 8 * ((n : ℝ) / ((n : ℝ) - 1))) * (1 / 4 : ℝ) ^ 71 ≤
          (48 : ℝ) * (1 / 4 : ℝ) ^ 71 := by nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 71 by positivity]
      linarith [show (48 : ℝ) * (1 / 4 : ℝ) ^ 71 ≤ 1 / 16 by norm_num]
    have hsum_real : (((vecsW w).biUnion badForVec).card : ℝ) ≤
        ∑ v ∈ vecsW w, ((badForVec v).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    calc (((vecsW w).biUnion badForVec).card : ℝ)
        ≤ ∑ v ∈ vecsW w, ((badForVec v).card : ℝ) := hsum_real
      _ ≤ ∑ _v ∈ vecsW w,
            ((((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w)) *
              (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n)) := Finset.sum_le_sum fun v hv => hperVec w hw2 hw40 v hv
      _ = (Nat.choose n w : ℝ) *
            ((((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w)) *
              (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n)) := by
          rw [Finset.sum_const, hvecsW_card, nsmul_eq_mul]
      _ = ((Nat.choose n w : ℝ) * (((8 * (w : ℝ)) / ((n : ℝ) - 1)) ^ (72 * w))) *
            (Fintype.card (PinnedSpace hn) : ℝ) := by
          rw [card_pinnedSpace hn]; push_cast; ring
      _ ≤ ((((n : ℝ) * Real.exp 1 / (w : ℝ)) ^ w) *
            ((((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (1 / 4 : ℝ) ^ 71) ^ w)) *
            (Fintype.card (PinnedSpace hn) : ℝ) := by gcongr
      _ = ((((n : ℝ) * Real.exp 1 / (w : ℝ)) *
            (((8 * (w : ℝ)) / ((n : ℝ) - 1)) * (1 / 4 : ℝ) ^ 71)) ^ w) *
            (Fintype.card (PinnedSpace hn) : ℝ) := by rw [← mul_pow]
      _ ≤ (1 / 16 : ℝ) ^ w * (Fintype.card (PinnedSpace hn) : ℝ) := by gcongr
  have hgeom : (∑ w ∈ Finset.Icc 2 (n / 40), (1 / 16 : ℝ) ^ w) < 1 / 4 := by
    have h50 : 2 ≤ n / 40 := by omega
    have hsplit : (∑ w ∈ Finset.Icc 2 (n / 40), (1 / 16 : ℝ) ^ w) ≤
        ∑ w ∈ Finset.Ico 2 (n / 40 + 1), (1 / 16 : ℝ) ^ w := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => ?_) (fun _ _ _ => by positivity)
      obtain ⟨h2, hhi⟩ := Finset.mem_Icc.mp hx
      exact Finset.mem_Ico.mpr ⟨h2, Nat.lt_succ_of_le hhi⟩
    have hid : ∀ M : Nat, 2 ≤ M →
        (15 : ℝ) / 16 * (∑ w ∈ Finset.Ico 2 (M + 1), (1 / 16 : ℝ) ^ w) =
          (1 / 16 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ (M + 1) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp [Finset.sum_Ico_succ_top]; ring
      | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), mul_add, ih, pow_succ]; ring
    have hid_n := hid (n / 40) h50
    have hpow_pos : (0 : ℝ) < (1 / 16 : ℝ) ^ (n / 40 + 1) := by positivity
    linarith
  have htot_pos : (0 : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    rw [card_pinnedSpace hn]
    exact_mod_cast pow_pos (Nat.choose_pos (by omega : 8 ≤ n - 1)) (72 * n)
  have hbad_real : (badLow.card : ℝ) ≤
      (∑ w ∈ Finset.Icc 2 (n / 40), (1 / 16 : ℝ) ^ w) * (Fintype.card (PinnedSpace hn) : ℝ) := by
    have h1 : (badLow.card : ℝ) ≤
        ∑ w ∈ Finset.Icc 2 (n / 40), (((vecsW w).biUnion badForVec).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    calc (badLow.card : ℝ)
        ≤ ∑ w ∈ Finset.Icc 2 (n / 40), (((vecsW w).biUnion badForVec).card : ℝ) := h1
      _ ≤ ∑ w ∈ Finset.Icc 2 (n / 40), (1 / 16 : ℝ) ^ w * (Fintype.card (PinnedSpace hn) : ℝ) :=
          Finset.sum_le_sum fun w hw => hlev_le w hw
      _ = (∑ w ∈ Finset.Icc 2 (n / 40), (1 / 16 : ℝ) ^ w) * (Fintype.card (PinnedSpace hn) : ℝ) := by
          rw [Finset.sum_mul]
  have hlt_real : 4 * (badLow.card : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    have hlt := mul_lt_mul_of_pos_right hgeom htot_pos
    linarith
  exact_mod_cast hlt_real

private lemma card_pinned_badKer_high_lt {n : Nat} (hn : 2000 ≤ n) :
    4 * ((Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      ∃ v : Fin n → Bool,
        39 * n / 40 ≤ (Finset.univ.filter fun j => v j = true).card ∧
        (Finset.univ.filter fun j => v j = true).card ≤ n - 1 ∧
        f2MatVec (pinnedMat hn f) v = fun _ => false).card <
      Fintype.card (PinnedSpace hn) := by
  classical
  let badHigh : Finset (PinnedSpace hn) := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      39 * n / 40 ≤ (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card ≤ n - 1 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  change 4 * badHigh.card < Fintype.card (PinnedSpace hn)
  let highVecs : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).filter fun v =>
    39 * n / 40 ≤ (Finset.univ.filter fun j => v j = true).card ∧
    (Finset.univ.filter fun j => v j = true).card ≤ n - 1
  let badForVec : (Fin n → Bool) → Finset (PinnedSpace hn) := fun v =>
    (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      f2MatVec (pinnedMat hn f) v = fun _ => false
  have hsub_union : badHigh ⊆ highVecs.biUnion badForVec := by
    intro f hf
    obtain ⟨_, v, hw_lo, hw_hi, hz⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hperVec : ∀ v ∈ highVecs,
      ((badForVec v).card : ℝ) ≤ (1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ) := by
    intro v hv
    obtain ⟨_, hw_lo, hw_hi⟩ := Finset.mem_filter.mp hv
    let W := Finset.univ.filter fun j => v j = true
    let Z := Finset.univ.filter fun j => v j = false
    have hW_lo : 39 * n / 40 ≤ W.card := hw_lo
    have hW_hi : W.card ≤ n - 1 := hw_hi
    have hWZ_compl : Z = Wᶜ := by ext j; simp [Z, W]
    have hZ_card : Z.card = n - W.card := by
      rw [hWZ_compl, Finset.card_compl, Fintype.card_fin]
    have hZ_le : Z.card ≤ n / 40 + 1 := by
      have h40 : 40 * (n / 40) ≤ n := Nat.mul_div_le n 40
      have h39 : 40 * (39 * n / 40) ≤ 39 * n := Nat.mul_div_le (39 * n) 40
      omega
    let I := (Finset.univ : Finset (Fin (72 * n))).filter (fun i => pinnedCol hn i ∈ W)
    have hI_card : I.card = 72 * W.card := pinnedCol_fiber_card hn W
    have hI_ge : 69 * n ≤ I.card := by
      rw [hI_card]
      have h39 : 40 * (39 * n / 40) ≤ 39 * n := Nat.mul_div_le (39 * n) 40
      omega
    let rowPred : (i : Fin (72 * n)) → PinnedElem hn i → Prop := fun i x => (x.1 ∩ Z).Nonempty
    have hsub_restr : badForVec v ⊆
        (Finset.univ : Finset (PinnedSpace hn)).filter (fun f => ∀ i ∈ I, rowPred i (f i)) := by
      intro f hf
      have hzero := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hiW : pinnedCol hn i ∈ W := (Finset.mem_filter.mp hi).2
      have hvp : v (pinnedCol hn i) = true := (Finset.mem_filter.mp hiW).2
      have hdot : f2Dot (pinnedMat hn f i) v = false := congrFun hzero i
      rw [xor_pinnedRow_parity hn f i v, hvp] at hdot
      have hmod1 : ((f i).1.filter (fun j => v j = true)).card % 2 = 1 := by
        by_contra hne; simp [hne] at hdot
      have hdisj : Disjoint ((f i).1.filter (fun j => v j = true))
          ((f i).1.filter (fun j => v j = false)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => by rw [h1] at h2; cases h2
      have hun : ((f i).1.filter (fun j => v j = true)) ∪
          ((f i).1.filter (fun j => v j = false)) = (f i).1 := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        cases v j <;> simp
      have hpart : ((f i).1.filter (fun j => v j = true)).card +
          ((f i).1.filter (fun j => v j = false)).card = 8 := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, pinnedElem_card hn (f i)]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ((f i).1.filter (fun j => v j = false)).card)
      obtain ⟨hj_f, hj_v⟩ := Finset.mem_filter.mp hj
      exact ⟨j, Finset.mem_inter.mpr ⟨hj_f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_v⟩⟩⟩
    have hB_real : ∀ i ∈ I,
        (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ) ≤
          (1 / 4 : ℝ) * (Nat.choose (n - 1) 8 : ℝ) := by
      intro i hi
      have hiW : pinnedCol hn i ∈ W := (Finset.mem_filter.mp hi).2
      have hZ_sub : Z ⊆ Finset.univ.erase (pinnedCol hn i) := fun j hj => by
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ j⟩
        have hjt := (Finset.mem_filter.mp hiW).2
        have hjf := (Finset.mem_filter.mp hj).2
        rw [heq, hjt] at hjf; cases hjf
      have h1 := card_pinnedElem_inter_nonempty hn i Z hZ_sub
      have h2 : (n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card ≤
          8 * (n / 40 + 1) * Nat.choose (n - 1) 8 :=
        le_trans h1 (by gcongr)
      have h3 : 4 * (8 * (n / 40 + 1)) ≤ n - 1 := by
        have h40 : 40 * (n / 40) ≤ n := Nat.mul_div_le n 40
        omega
      have h4 : (n - 1) * (4 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card) ≤
          (n - 1) * Nat.choose (n - 1) 8 := by
        calc (n - 1) * (4 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card)
            = 4 * ((n - 1) * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card) := by ring
          _ ≤ 4 * (8 * (n / 40 + 1) * Nat.choose (n - 1) 8) := Nat.mul_le_mul_left 4 h2
          _ = (4 * (8 * (n / 40 + 1))) * Nat.choose (n - 1) 8 := by ring
          _ ≤ (n - 1) * Nat.choose (n - 1) 8 := Nat.mul_le_mul_right _ h3
      have h5 : 4 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card ≤
          Nat.choose (n - 1) 8 := Nat.le_of_mul_le_mul_left h4 (by omega : 0 < n - 1)
      have h5R : (4 : ℝ) * (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ) ≤
          (Nat.choose (n - 1) 8 : ℝ) := by exact_mod_cast h5
      linarith
    have h_le : (badForVec v).card ≤
        (∏ i ∈ I, ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card) *
        (Nat.choose (n - 1) 8) ^ (72 * n - I.card) := by
      rw [← card_pinned_restricted_prod hn I rowPred]
      exact Finset.card_le_card hsub_restr
    have hR : ((badForVec v).card : ℝ) ≤
        (∏ i ∈ I, (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ)) *
        (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) := by exact_mod_cast h_le
    have hI_le_tot : I.card ≤ 72 * n := by rw [hI_card]; exact Nat.mul_le_mul_left 72 (by omega)
    calc ((badForVec v).card : ℝ)
        ≤ (∏ i ∈ I, (((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card : ℝ)) *
            (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) := hR
      _ ≤ ((1 / 4 : ℝ) * (Nat.choose (n - 1) 8 : ℝ)) ^ I.card *
            (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card) :=
          mul_le_mul_of_nonneg_right
            (prod_le_pow_real I _ _ (fun _ _ => Nat.cast_nonneg _) (fun i hi => hB_real i hi))
            (by positivity)
      _ = (1 / 4 : ℝ) ^ I.card * ((Nat.choose (n - 1) 8 : ℝ) ^ I.card *
            (Nat.choose (n - 1) 8 : ℝ) ^ (72 * n - I.card)) := by
          rw [mul_pow]; ring
      _ = (1 / 4 : ℝ) ^ I.card * (Fintype.card (PinnedSpace hn) : ℝ) := by
          rw [← pow_add, Nat.add_sub_of_le hI_le_tot, card_pinnedSpace hn]; push_cast; rfl
      _ ≤ (1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ) := by
          have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1) hI_ge
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hhigh_le : highVecs.card ≤ 2 ^ n := by
    have h1 : highVecs.card ≤ Fintype.card (Fin n → Bool) := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n → Bool)) _
    rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  have hsum_real : (badHigh.card : ℝ) ≤
      (2 : ℝ) ^ n * ((1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ)) := by
    have h1 : (badHigh.card : ℝ) ≤ ∑ v ∈ highVecs, ((badForVec v).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    calc (badHigh.card : ℝ)
        ≤ ∑ v ∈ highVecs, ((badForVec v).card : ℝ) := h1
      _ ≤ ∑ _v ∈ highVecs, ((1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ)) :=
          Finset.sum_le_sum hperVec
      _ = (highVecs.card : ℝ) *
            ((1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * ((1 / 4 : ℝ) ^ (69 * n) * (Fintype.card (PinnedSpace hn) : ℝ)) := by
          gcongr; exact_mod_cast hhigh_le
  have h2_lt : 4 * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (69 * n)) < 1 := by
    have heq : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (69 * n) = (2 * (1 / 4 : ℝ) ^ 69) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm 69 n]
    have hbase : 2 * (1 / 4 : ℝ) ^ 69 ≤ 1 / 2 := by norm_num
    have hpow : (2 * (1 / 4 : ℝ) ^ 69) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    have hn_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 10 ≤ n)
    linarith [show 4 * (1 / 2 : ℝ) ^ 10 < 1 by norm_num]
  have htot_pos : (0 : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    rw [card_pinnedSpace hn]
    exact_mod_cast pow_pos (Nat.choose_pos (by omega : 8 ≤ n - 1)) (72 * n)
  have hlt_real : 4 * (badHigh.card : ℝ) < (Fintype.card (PinnedSpace hn) : ℝ) := by
    calc 4 * (badHigh.card : ℝ)
        ≤ (4 * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (69 * n))) * (Fintype.card (PinnedSpace hn) : ℝ) := by
          linarith
      _ < 1 * (Fintype.card (PinnedSpace hn) : ℝ) := mul_lt_mul_of_pos_right h2_lt htot_pos
      _ = Fintype.card (PinnedSpace hn) := one_mul _
  exact_mod_cast hlt_real

private lemma card_pinned_badKer_mid_lt {n : Nat} (hn : 2000 ≤ n) :
    4 * ((Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      ∃ v : Fin n → Bool,
        n / 40 < (Finset.univ.filter fun j => v j = true).card ∧
        (Finset.univ.filter fun j => v j = true).card < 39 * n / 40 ∧
        f2MatVec (pinnedMat hn f) v = fun _ => false).card <
      Fintype.card (PinnedSpace hn) := by
  classical
  let badMid : Finset (PinnedSpace hn) := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      n / 40 < (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card < 39 * n / 40 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  change 4 * badMid.card < Fintype.card (PinnedSpace hn)
  let midVecs : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).filter fun v =>
    n / 40 < (Finset.univ.filter fun j => v j = true).card ∧
    (Finset.univ.filter fun j => v j = true).card < 39 * n / 40
  let badForVec : (Fin n → Bool) → Finset (PinnedSpace hn) := fun v =>
    (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
      f2MatVec (pinnedMat hn f) v = fun _ => false
  have hsub_union : badMid ⊆ midVecs.biUnion badForVec := by
    intro f hf
    obtain ⟨_, v, hw_lo, hw_hi, hz⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hperRow : ∀ v ∈ midVecs, ∀ i : Fin (72 * n),
      50 * ((Finset.univ : Finset (PinnedElem hn i)).filter fun x =>
        xor (v (pinnedCol hn i))
          (decide ((x.1.filter (fun j => v j = true)).card % 2 = 1)) = false).card ≤
        49 * Nat.choose (n - 1) 8 := by
    intro v hv i
    obtain ⟨_, hw_lo, hw_hi⟩ := Finset.mem_filter.mp hv
    let W := Finset.univ.filter fun j => v j = true
    let Z := Finset.univ.filter fun j => v j = false
    have hW_lo : n / 40 < W.card := hw_lo
    have hW_card : W.card < 39 * n / 40 := hw_hi
    have hZ_card : Z.card ≤ 39 * n / 40 := by
      have hZW : Z = Wᶜ := by ext j; simp [Z, W]
      rw [hZW, Finset.card_compl, Fintype.card_fin]
      have h40 : 40 * (n / 40) ≤ n := Nat.mul_div_le n 40
      have h39 : 40 * (39 * n / 40) ≤ 39 * n := Nat.mul_div_le (39 * n) 40
      omega
    let Free := Finset.univ.erase (pinnedCol hn i)
    let Si := (Finset.univ : Finset (PinnedElem hn i)).filter fun x =>
      xor (v (pinnedCol hn i)) (decide ((x.1.filter (fun j => v j = true)).card % 2 = 1)) = false
    let tgt : Finset (Fin n) → Finset (Fin n) := fun R7 =>
      if xor (v (pinnedCol hn i)) (decide ((R7.filter (fun j => v j = true)).card % 2 = 1)) = false
      then Z else W
    have hcard_Si : 8 * Si.card ≤ (Free.powersetCard 7).card * max W.card Z.card := by
      let lhs := Si.sigma (fun x => x.1)
      let rhs := (Free.powersetCard 7).sigma (fun R7 => tgt R7)
      have hlhs : lhs.card = 8 * Si.card := by
        rw [Finset.card_sigma]
        calc ∑ x ∈ Si, x.1.card
            = ∑ _x ∈ Si, 8 := Finset.sum_congr rfl fun x _ => pinnedElem_card hn x
          _ = 8 * Si.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hrhs : rhs.card ≤ (Free.powersetCard 7).card * max W.card Z.card := by
        rw [Finset.card_sigma]
        calc ∑ R7 ∈ Free.powersetCard 7, (tgt R7).card
            ≤ ∑ _R7 ∈ Free.powersetCard 7, max W.card Z.card := by
              refine Finset.sum_le_sum fun R7 _ => ?_
              dsimp only [tgt]; split_ifs <;> simp [le_max_left, le_max_right]
          _ = (Free.powersetCard 7).card * max W.card Z.card := by
              rw [Finset.sum_const, smul_eq_mul]
      have hmap : ∀ p ∈ lhs, (⟨p.1.1.erase p.2, p.2⟩ : Sigma fun _ => Fin n) ∈ rhs := by
        intro ⟨x, u⟩ hp
        obtain ⟨hx_Si, hu_x⟩ := Finset.mem_sigma.mp hp
        have hbad := (Finset.mem_filter.mp hx_Si).2
        have hR7_mem : x.1.erase u ∈ Free.powersetCard 7 := by
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro y hy
            exact (Finset.mem_powersetCard.mp x.2).1 (Finset.mem_erase.mp hy).2
          · rw [Finset.card_erase_of_mem hu_x, pinnedElem_card hn x]
        refine Finset.mem_sigma.mpr ⟨hR7_mem, ?_⟩
        let R7 := x.1.erase u
        have hu_nin : u ∉ R7 := Finset.notMem_erase u x.1
        have hsplit_eq : (x.1.filter (fun j => v j = true)) =
            if v u = true then insert u (R7.filter (fun j => v j = true))
            else R7.filter (fun j => v j = true) := by
          have hx_ins : x.1 = insert u R7 := (Finset.insert_erase hu_x).symm
          rw [hx_ins, Finset.filter_insert]
        have hu_nin_f : u ∉ R7.filter (fun j => v j = true) := fun hm =>
          hu_nin (Finset.mem_filter.mp hm).1
        dsimp only [tgt]
        cases hvu : v u <;> cases hpar7 :
            xor (v (pinnedCol hn i)) (decide ((R7.filter (fun j => v j = true)).card % 2 = 1))
        · simp only [↓reduceIte, Z, Finset.mem_filter, Finset.mem_univ, true_and, hvu]
        · exfalso; rw [hsplit_eq, hvu] at hbad; simp [hpar7] at hbad
        · exfalso
          rw [hsplit_eq, hvu] at hbad
          simp only [↓reduceIte, Finset.card_insert_of_notMem hu_nin_f] at hbad
          by_cases hpar : (R7.filter (fun j => v j = true)).card % 2 = 1
          · have h0 : ((R7.filter (fun j => v j = true)).card + 1) % 2 ≠ 1 := by omega
            simp only [hpar, decide_true] at hpar7
            simp only [h0, decide_false] at hbad
            cases v (pinnedCol hn i) <;> simp_all
          · have h0 : ((R7.filter (fun j => v j = true)).card + 1) % 2 = 1 := by omega
            simp only [hpar, decide_false] at hpar7
            simp only [h0, decide_true] at hbad
            cases v (pinnedCol hn i) <;> simp_all
        · simp only [Bool.true_eq_false, ↓reduceIte, W, Finset.mem_filter, Finset.mem_univ,
            true_and, hvu]
      have hinj : Set.InjOn (fun p : Sigma (fun _ : PinnedElem hn i => Fin n) =>
          (⟨p.1.1.erase p.2, p.2⟩ : Sigma (fun _ : Finset (Fin n) => Fin n))) (↑lhs) := by
        intro ⟨x₁, u₁⟩ hx₁ ⟨x₂, u₂⟩ hx₂ heq
        obtain ⟨_, hu₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx₁)
        obtain ⟨_, hu₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx₂)
        have hu : u₁ = u₂ := congrArg Sigma.snd heq
        subst hu
        have her : x₁.1.erase u₁ = x₂.1.erase u₁ := congrArg Sigma.fst heq
        have hx_eq : x₁.1 = x₂.1 := by
          calc x₁.1 = insert u₁ (x₁.1.erase u₁) := (Finset.insert_erase hu₁).symm
            _ = insert u₁ (x₂.1.erase u₁) := by rw [her]
            _ = x₂.1 := Finset.insert_erase hu₂
        exact Sigma.ext (Subtype.ext hx_eq) (heq_of_eq rfl)
      rw [← hlhs]
      exact le_trans (Finset.card_le_card_of_injOn _ (fun p hp => hmap p hp) hinj) hrhs
    have hFree_card : Free.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hpas : 8 * Nat.choose (n - 1) 8 = (n - 8) * Nat.choose (n - 1) 7 := by
      have h := Nat.choose_succ_right_eq (n - 1) 7
      have hsub : (n - 1) - 7 = n - 8 := by omega
      rw [hsub] at h; linarith
    have hmax_le : max W.card Z.card ≤ 39 * n / 40 := max_le (Nat.le_of_lt hW_card) hZ_card
    have hpow7 : (Free.powersetCard 7).card = Nat.choose (n - 1) 7 := by
      rw [Finset.card_powersetCard, hFree_card]
    have hcomb : 8 * (n - 8) * Si.card ≤ 8 * (39 * n / 40) * Nat.choose (n - 1) 8 := by
      calc 8 * (n - 8) * Si.card
          = (n - 8) * (8 * Si.card) := by ring
        _ ≤ (n - 8) * (Nat.choose (n - 1) 7 * (39 * n / 40)) := by
            rw [← hpow7]
            exact Nat.mul_le_mul_left _ (le_trans hcard_Si (Nat.mul_le_mul_left _ hmax_le))
        _ = ((n - 8) * Nat.choose (n - 1) 7) * (39 * n / 40) := by ring
        _ = (8 * Nat.choose (n - 1) 8) * (39 * n / 40) := by rw [hpas]
        _ = 8 * (39 * n / 40) * Nat.choose (n - 1) 8 := by ring
    have hdiv8 : (n - 8) * Si.card ≤ (39 * n / 40) * Nat.choose (n - 1) 8 :=
      Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < 8)
    have h50 : 50 * (39 * n / 40) ≤ 49 * (n - 8) := by
      have h40 : 40 * (39 * n / 40) ≤ 39 * n := Nat.mul_div_le (39 * n) 40
      omega
    have hmul50 : (n - 8) * (50 * Si.card) ≤ (n - 8) * (49 * Nat.choose (n - 1) 8) := by
      calc (n - 8) * (50 * Si.card)
          = 50 * ((n - 8) * Si.card) := by ring
        _ ≤ 50 * ((39 * n / 40) * Nat.choose (n - 1) 8) := Nat.mul_le_mul_left 50 hdiv8
        _ = (50 * (39 * n / 40)) * Nat.choose (n - 1) 8 := by ring
        _ ≤ (49 * (n - 8)) * Nat.choose (n - 1) 8 := Nat.mul_le_mul_right _ h50
        _ = (n - 8) * (49 * Nat.choose (n - 1) 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmul50 (by omega : 0 < n - 8)
  have hperVec : ∀ v ∈ midVecs,
      50 ^ (72 * n) * (badForVec v).card ≤ 49 ^ (72 * n) * Fintype.card (PinnedSpace hn) := by
    intro v hv
    let rowPred : (i : Fin (72 * n)) → PinnedElem hn i → Prop := fun i x =>
      xor (v (pinnedCol hn i)) (decide ((x.1.filter (fun j => v j = true)).card % 2 = 1)) = false
    have hsub_restr : badForVec v ⊆
        (Finset.univ : Finset (PinnedSpace hn)).filter
          (fun f => ∀ i ∈ (Finset.univ : Finset (Fin (72 * n))), rowPred i (f i)) := by
      intro f hf
      have hz := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => ?_⟩
      have hdot : f2Dot (pinnedMat hn f i) v = false := congrFun hz i
      rwa [xor_pinnedRow_parity hn f i v] at hdot
    have hcard_eq :
        ((Finset.univ : Finset (PinnedSpace hn)).filter
          (fun f => ∀ i ∈ (Finset.univ : Finset (Fin (72 * n))), rowPred i (f i))).card =
        ∏ i : Fin (72 * n), ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card := by
      have hcr := card_pinned_restricted_prod hn Finset.univ rowPred
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hcr
      exact hcr
    have hmul_prod : 50 ^ (72 * n) * (badForVec v).card ≤
        ∏ i : Fin (72 * n), (50 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← hcard_eq]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card hsub_restr)
    have hprod_bound :
        (∏ i : Fin (72 * n),
          (50 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card)) ≤
        (49 * Nat.choose (n - 1) 8) ^ (72 * n) := by
      have hle := prod_le_pow_nat (Finset.univ : Finset (Fin (72 * n)))
        (fun i => 50 * ((Finset.univ : Finset (PinnedElem hn i)).filter (rowPred i)).card)
        (49 * Nat.choose (n - 1) 8) (fun i _ => hperRow v hv i)
      simpa [Finset.card_univ, Fintype.card_fin] using hle
    rw [Nat.mul_pow, ← card_pinnedSpace hn] at hprod_bound
    exact le_trans hmul_prod hprod_bound
  have hmid_le : midVecs.card ≤ 2 ^ n := by
    have h1 : midVecs.card ≤ Fintype.card (Fin n → Bool) := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n → Bool)) _
    rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  have hbad_pow : 50 ^ (72 * n) * badMid.card ≤
      2 ^ n * 49 ^ (72 * n) * Fintype.card (PinnedSpace hn) := by
    have h1 : 50 ^ (72 * n) * badMid.card ≤ 50 ^ (72 * n) * ∑ v ∈ midVecs, (badForVec v).card :=
      Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le)
    rw [Finset.mul_sum] at h1
    have h2 : (∑ v ∈ midVecs, 50 ^ (72 * n) * (badForVec v).card) ≤
        ∑ _v ∈ midVecs, (49 ^ (72 * n) * Fintype.card (PinnedSpace hn)) :=
      Finset.sum_le_sum fun v hv => hperVec v hv
    rw [Finset.sum_const, smul_eq_mul] at h2
    calc 50 ^ (72 * n) * badMid.card
        ≤ midVecs.card * (49 ^ (72 * n) * Fintype.card (PinnedSpace hn)) := le_trans h1 h2
      _ ≤ 2 ^ n * (49 ^ (72 * n) * Fintype.card (PinnedSpace hn)) := Nat.mul_le_mul_right _ hmid_le
      _ = 2 ^ n * 49 ^ (72 * n) * Fintype.card (PinnedSpace hn) := by ring
  have hpow_strict : 4 * (2 ^ n * 49 ^ (72 * n)) < 50 ^ (72 * n) := by
    have h4_le_2 : 4 * 2 ^ 2 ≤ 4 ^ 2 := by norm_num
    have hn_le : 4 * 2 ^ n ≤ 4 ^ n := by
      have h2n : 2 ≤ n := by omega
      clear * - h2n
      induction n, h2n using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [Nat.pow_succ, Nat.pow_succ]; omega
    have h2 : 4 * (2 ^ n * 49 ^ (72 * n)) ≤ (4 * 49 ^ 72) ^ n := by
      calc 4 * (2 ^ n * 49 ^ (72 * n))
          = (4 * 2 ^ n) * 49 ^ (72 * n) := by ring
        _ ≤ 4 ^ n * 49 ^ (72 * n) := Nat.mul_le_mul_right _ hn_le
        _ = (4 * 49 ^ 72) ^ n := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 72 n]
    have hlt50 : (4 * 49 ^ 72) ^ n < (50 ^ 72) ^ n :=
      Nat.pow_lt_pow_left (by norm_num : 4 * 49 ^ 72 < 50 ^ 72) (by omega : n ≠ 0)
    have h50_eq : (50 ^ 72) ^ n = 50 ^ (72 * n) := by rw [← Nat.pow_mul, Nat.mul_comm 72 n]
    exact lt_of_le_of_lt h2 (h50_eq ▸ hlt50)
  have htot_pos : 0 < Fintype.card (PinnedSpace hn) := by
    rw [card_pinnedSpace hn]; exact pow_pos (Nat.choose_pos (by omega : 8 ≤ n - 1)) _
  have hlt_mul : 50 ^ (72 * n) * (4 * badMid.card) < 50 ^ (72 * n) * Fintype.card (PinnedSpace hn) := by
    calc 50 ^ (72 * n) * (4 * badMid.card)
        = 4 * (50 ^ (72 * n) * badMid.card) := by ring
      _ ≤ 4 * (2 ^ n * 49 ^ (72 * n) * Fintype.card (PinnedSpace hn)) :=
          Nat.mul_le_mul_left 4 hbad_pow
      _ = (4 * (2 ^ n * 49 ^ (72 * n))) * Fintype.card (PinnedSpace hn) := by ring
      _ < 50 ^ (72 * n) * Fintype.card (PinnedSpace hn) :=
          Nat.mul_lt_mul_of_pos_right hpow_strict htot_pos
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-- Existence of a full-column-rank `(72 * n) × n` binary matrix over `𝔽₂` with exact row weight `9`
and `(n / 40000000, 6)`-vertex expansion (for all `n ≥ 2000`). -/
theorem exists_fullRank_boundary_expander (n : Nat) (hn : 2000 ≤ n) :
    ∃ A : F2Matrix (72 * n) n,
      HasExactRowWeight A 9 ∧
      IsVertexExpander A (n / 40000000) 6 ∧
      Function.Injective (f2MatVec A) := by
  classical
  let badExp := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ I : Finset (Fin (72 * n)), 1 ≤ I.card ∧ I.card ≤ n / 40000000 ∧
      ∃ J : Finset (Fin n), J.card = 6 * I.card ∧
        ∀ i ∈ I, insert (pinnedCol hn i) (f i).1 ⊆ J
  let badLow := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      2 ≤ (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card ≤ n / 40 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  let badHigh := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      39 * n / 40 ≤ (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card ≤ n - 1 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  let badMid := (Finset.univ : Finset (PinnedSpace hn)).filter fun f =>
    ∃ v : Fin n → Bool,
      n / 40 < (Finset.univ.filter fun j => v j = true).card ∧
      (Finset.univ.filter fun j => v j = true).card < 39 * n / 40 ∧
      f2MatVec (pinnedMat hn f) v = fun _ => false
  have hunion_lt : (badExp ∪ badLow ∪ badHigh ∪ badMid).card < Fintype.card (PinnedSpace hn) := by
    have h1 : 4 * badExp.card < Fintype.card (PinnedSpace hn) := card_pinned_badExp_lt hn
    have h2 : 4 * badLow.card < Fintype.card (PinnedSpace hn) := card_pinned_badKer_low_lt hn
    have h3 : 4 * badHigh.card < Fintype.card (PinnedSpace hn) := card_pinned_badKer_high_lt hn
    have h4 : 4 * badMid.card < Fintype.card (PinnedSpace hn) := card_pinned_badKer_mid_lt hn
    have hsum : (badExp ∪ badLow ∪ badHigh ∪ badMid).card ≤
        badExp.card + badLow.card + badHigh.card + badMid.card := by
      have hu1 := Finset.card_union_le (badExp ∪ badLow ∪ badHigh) badMid
      have hu2 := Finset.card_union_le (badExp ∪ badLow) badHigh
      have hu3 := Finset.card_union_le badExp badLow
      omega
    omega
  have hex_good : ∃ f : PinnedSpace hn, f ∉ (badExp ∪ badLow ∪ badHigh ∪ badMid) := by
    by_contra hnone
    have hall : (badExp ∪ badLow ∪ badHigh ∪ badMid) = Finset.univ := by
      ext f; simp only [Finset.mem_univ, iff_true]
      by_contra hn_f; exact hnone ⟨f, hn_f⟩
    rw [hall, Finset.card_univ] at hunion_lt
    exact Nat.lt_irrefl _ hunion_lt
  obtain ⟨f, hf_good⟩ := hex_good
  simp only [Finset.mem_union, not_or] at hf_good
  obtain ⟨⟨⟨hf_exp, hf_low⟩, hf_high⟩, hf_mid⟩ := hf_good
  refine ⟨pinnedMat hn f, ?_, ?_, ?_⟩
  · intro i
    have hnd := rowSupport_nodup (pinnedMat hn f) i
    rw [← List.toFinset_card_of_nodup hnd]
    have hfin : (rowSupport (pinnedMat hn f) i).toFinset = insert (pinnedCol hn i) (f i).1 := by
      ext j
      rw [List.mem_toFinset, mem_rowSupport_iff]
      dsimp only [pinnedMat]
      simp [Finset.mem_insert]
    rw [hfin, Finset.card_insert_of_notMem (pinnedElem_notMem hn (f i)), pinnedElem_card hn (f i)]
  · intro I hnd hlen
    by_cases hI0 : I = []
    · subst hI0; simp
    let Ifin : Finset (Fin (72 * n)) := I.toFinset
    have hIfin_card : Ifin.card = I.length := List.toFinset_card_of_nodup hnd
    have hIpos : 1 ≤ Ifin.card := by rw [hIfin_card]; exact List.length_pos_of_ne_nil hI0
    have hIle : Ifin.card ≤ n / 40000000 := by rwa [hIfin_card]
    let Nfin : Finset (Fin n) := (neighbors (pinnedMat hn f) I).toFinset
    have hN_card : Nfin.card = (neighbors (pinnedMat hn f) I).length :=
      List.toFinset_card_of_nodup (neighbors_nodup (pinnedMat hn f) I)
    by_contra hlt
    have hN_le : Nfin.card ≤ 6 * Ifin.card := by rw [hN_card, hIfin_card]; omega
    have h6_le_n : 6 * Ifin.card ≤ n := by omega
    have hcomp_le : 6 * Ifin.card - Nfin.card ≤ (Finset.univ \ Nfin).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hcomp_le
    let J := Nfin ∪ K
    have hNJ : Nfin ⊆ J := Finset.subset_union_left
    have hdisj_NK : Disjoint Nfin K := Finset.disjoint_left.mpr fun x hxN hxK =>
      (Finset.mem_sdiff.mp (hK_sub hxK)).2 hxN
    have hJcard : J.card = 6 * Ifin.card := by
      rw [Finset.card_union_of_disjoint hdisj_NK, hK_card]; omega
    apply hf_exp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ifin, hIpos, hIle, J, hJcard, fun i hi j hj => ?_⟩
    apply hNJ
    rw [List.mem_toFinset, mem_neighbors_iff]
    refine ⟨i, List.mem_toFinset.mp hi, ?_⟩
    dsimp only [pinnedMat]
    rcases Finset.mem_insert.mp hj with rfl | hjf
    · simp
    · simp [hjf]
  · intro a₁ a₂ heq
    let v : Fin n → Bool := fun j => xor (a₁ j) (a₂ j)
    have hzero : f2MatVec (pinnedMat hn f) v = fun _ => false := by
      funext i
      dsimp only [f2MatVec, v]
      have hlin : f2Dot (pinnedMat hn f i) (fun j => xor (a₁ j) (a₂ j)) =
          xor (f2Dot (pinnedMat hn f i) a₁) (f2Dot (pinnedMat hn f i) a₂) := by
        rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList]
        clear * -
        suffices h : ∀ l : List (Fin n),
            xorList (fun j => pinnedMat hn f i j && xor (a₁ j) (a₂ j)) l =
              xor (xorList (fun j => pinnedMat hn f i j && a₁ j) l)
                  (xorList (fun j => pinnedMat hn f i j && a₂ j) l) from h (List.finRange n)
        intro l
        induction l with
        | nil => rfl
        | cons y ys ih =>
            rw [xorList, xorList, xorList, ih]
            cases pinnedMat hn f i y <;> cases a₁ y <;> cases a₂ y <;>
              cases xorList (fun j => pinnedMat hn f i j && a₁ j) ys <;>
              cases xorList (fun j => pinnedMat hn f i j && a₂ j) ys <;> rfl
      have h12 : f2Dot (pinnedMat hn f i) a₁ = f2Dot (pinnedMat hn f i) a₂ := congrFun heq i
      rw [hlin, h12, Bool.xor_self]
    by_contra hne
    have hv_nz : ∃ j₀ : Fin n, v j₀ = true := by
      by_contra hall
      apply hne
      funext j
      have hj : v j = false := Bool.eq_false_iff.mpr fun ht => hall ⟨j, ht⟩
      dsimp only [v] at hj
      cases ha1 : a₁ j <;> cases ha2 : a₂ j <;> simp_all
    obtain ⟨j₀, hj₀⟩ := hv_nz
    let W := Finset.univ.filter fun j => v j = true
    have hw_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hw_le : W.card ≤ n := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
    by_cases hw1 : W.card = 1
    · obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp hw1
      have hj1_v : v j1 = true := by
        have hm : j1 ∈ W := by rw [hj1_eq]; exact Finset.mem_singleton_self j1
        exact (Finset.mem_filter.mp hm).2
      have hother_v : ∀ j : Fin n, j ≠ j1 → v j = false := fun j hne_j => by
        by_contra hvt
        have hm : j ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hvt⟩
        rw [hj1_eq, Finset.mem_singleton] at hm
        exact hne_j hm
      let i₀ : Fin (72 * n) := ⟨j1.val, by have := j1.isLt; omega⟩
      have hpin : pinnedCol hn i₀ = j1 := Fin.ext (Nat.mod_eq_of_lt j1.isLt)
      have hall0 : ((f i₀).1.filter (fun j => v j = true)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨hj_f, hj_vt⟩ := Finset.mem_filter.mp hj
        have hj_eq : j = j1 := by
          by_contra hne_j
          have hvf := hother_v j hne_j
          rw [hvf] at hj_vt; cases hj_vt
        subst hj_eq
        rw [← hpin] at hj_f
        exact pinnedElem_notMem hn (f i₀) hj_f
      have hdot1 : f2Dot (pinnedMat hn f i₀) v = false := congrFun hzero i₀
      have hv_pin : v (pinnedCol hn i₀) = true := by rw [hpin]; exact hj1_v
      rw [xor_pinnedRow_parity hn f i₀ v, hv_pin, hall0] at hdot1
      simp at hdot1
    · by_cases hwn : W.card = n
      · have hall_v : ∀ j : Fin n, v j = true := fun j => by
          have heq_univ : W = Finset.univ := Finset.eq_univ_of_card W (by simpa using hwn)
          have hm : j ∈ W := by rw [heq_univ]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hm).2
        let i0 : Fin (72 * n) := ⟨0, by omega⟩
        have hdot0 : f2Dot (pinnedMat hn f i0) v = false := congrFun hzero i0
        rw [xor_pinnedRow_parity hn f i0 v, hall_v (pinnedCol hn i0)] at hdot0
        have hfilt_eq : (f i0).1.filter (fun j => v j = true) = (f i0).1 := by
          ext j; simp [hall_v j]
        rw [hfilt_eq, pinnedElem_card hn (f i0)] at hdot0
        simp at hdot0
      · have hw_lt_n : W.card ≤ n - 1 := by omega
        have hw_ge_2 : 2 ≤ W.card := by omega
        by_cases hlo : W.card ≤ n / 40
        · exact hf_low (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hw_ge_2, hlo, hzero⟩)
        · by_cases hhi : 39 * n / 40 ≤ W.card
          · exact hf_high (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hhi, hw_lt_n, hzero⟩)
          · exact hf_mid (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
              Nat.lt_of_not_le hlo, Nat.lt_of_not_le hhi, hzero⟩)

/-- **Explicit Full-Column-Rank `(72 * n) × n` Binary Expander (`explicitFullRankExpanderMat`):**
for `n ≥ 2000`, selects a full-column-rank matrix over `𝔽₂` with exact row weight `9`,
`(n / 40000000, 6)`-vertex expansion, and `(n / 40000000, 3)`-boundary expansion. -/
noncomputable def explicitFullRankExpanderMat (n : Nat) : F2Matrix (72 * n) n :=
  if hn : 2000 ≤ n then Classical.choose (exists_fullRank_boundary_expander n hn)
  else fun _ _ => false

/-- Every row of `explicitFullRankExpanderMat n` (`2000 ≤ n`) has exact Hamming weight `9`. -/
theorem explicitFullRankExpanderMat_exactRowWeight (n : Nat) (hn : 2000 ≤ n) :
    HasExactRowWeight (explicitFullRankExpanderMat n) 9 := by
  dsimp only [explicitFullRankExpanderMat]
  simp only [hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_fullRank_boundary_expander n hn)).1

/-- Every row of `explicitFullRankExpanderMat n` (`2000 ≤ n`) has Hamming weight at most `9`. -/
theorem explicitFullRankExpanderMat_rowWeight_le_9 (n : Nat) (hn : 2000 ≤ n) :
    HasBoundedRowWeight (explicitFullRankExpanderMat n) 9 := fun i =>
  le_of_eq (explicitFullRankExpanderMat_exactRowWeight n hn i)

/-- `explicitFullRankExpanderMat n` (`2000 ≤ n`) is an `(n / 40000000, 6)`-vertex expander. -/
theorem explicitFullRankExpanderMat_vertex_expander (n : Nat) (hn : 2000 ≤ n) :
    IsVertexExpander (explicitFullRankExpanderMat n) (n / 40000000) 6 := by
  dsimp only [explicitFullRankExpanderMat]
  simp only [hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_fullRank_boundary_expander n hn)).2.1

/-- `explicitFullRankExpanderMat n` (`2000 ≤ n`) is an `(n / 40000000, 3)`-boundary expander. -/
theorem explicitFullRankExpanderMat_boundary_expander (n : Nat) (hn : 2000 ≤ n) :
    IsBoundaryExpander (explicitFullRankExpanderMat n) (n / 40000000) 3 := by
  have h := vertexExpander_to_boundaryExpander (explicitFullRankExpanderMat n)
    (explicitFullRankExpanderMat_rowWeight_le_9 n hn)
    (explicitFullRankExpanderMat_vertex_expander n hn)
  simpa using h

/-- `explicitFullRankExpanderMat n` (`2000 ≤ n`) has full column rank (`f2MatVec` injective). -/
theorem explicitFullRankExpanderMat_injective (n : Nat) (hn : 2000 ≤ n) :
    Function.Injective (f2MatVec (explicitFullRankExpanderMat n)) := by
  dsimp only [explicitFullRankExpanderMat]
  simp only [hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_fullRank_boundary_expander n hn)).2.2

/-- Every column of `explicitFullRankExpanderMat n` (`2000 ≤ n`) has at least one `true` entry. -/
theorem explicitFullRankExpanderMat_colNonempty (n : Nat) (hn : 2000 ≤ n) (j : Fin n) :
    ∃ i : Fin (72 * n), explicitFullRankExpanderMat n i j = true := by
  by_contra hnone
  have hall0 : ∀ i : Fin (72 * n), explicitFullRankExpanderMat n i j = false := fun i =>
    Bool.eq_false_iff.mpr fun ht => hnone ⟨i, ht⟩
  have heq : f2MatVec (explicitFullRankExpanderMat n) (fun _ => false) =
      f2MatVec (explicitFullRankExpanderMat n) (fun k => decide (k = j)) := by
    funext i
    dsimp only [f2MatVec]
    have hflip : (fun k : Fin n => decide (k = j)) = flipBit (fun _ : Fin n => false) j := by
      funext k; dsimp only [flipBit]; by_cases h : k = j <;> simp [h]
    rw [hflip, f2Dot_flipBit, f2Dot_eq_xorList]
    have h0 : xorList (fun k => explicitFullRankExpanderMat n i k && false) (List.finRange n) = false := by
      clear * -
      induction List.finRange n with
      | nil => rfl
      | cons x xs ih => rw [xorList, Bool.and_false, Bool.false_xor, ih]
    rw [h0, Bool.false_xor, hall0 i]
  have hinj := explicitFullRankExpanderMat_injective n hn heq
  have hj := congrFun hinj j
  simp at hj

/-! ## Section 2: Planted Linear CNFs, Properties, Skeleton Invariance, & Row Lookup -/

/-- Planted `𝔽₂` linear-system CNF `F(A, α*)` encoding `A · x = A · α*` over `n` variables. -/
def plantedLinearCNF {m n : Nat} (A : F2Matrix m n) (αStar : Assignment n) : CNF n :=
  f2LinearSystemCNF A (f2MatVec A αStar)

/-- `plantedLinearCNF A αStar` is always satisfied by the planted assignment `αStar`. -/
theorem plantedLinearCNF_sat {m n : Nat} (A : F2Matrix m n) (αStar : Assignment n) :
    (plantedLinearCNF A αStar).eval αStar = true :=
  (f2LinearSystemCNF_eval_iff A (f2MatVec A αStar) αStar).mpr rfl

/-- When `A` has full column rank (`Function.Injective (f2MatVec A)`), `αStar` is the UNIQUE
satisfying assignment of `plantedLinearCNF A αStar`. -/
theorem plantedLinearCNF_unique_sat {m n : Nat} {A : F2Matrix m n}
    (hinj : Function.Injective (f2MatVec A)) {αStar a : Assignment n}
    (hsat : (plantedLinearCNF A αStar).eval a = true) : a = αStar :=
  hinj ((f2LinearSystemCNF_eval_iff A (f2MatVec A αStar) a).mp hsat)

/-- Structural properties of `plantedLinearCNF A αStar` when every row of `A` has weight `≤ D`:
every clause is duplicate-free (`Nodup`) of length `≤ D`, `cnfWidth ≤ D`, and total clause count is
at most `2 ^ D * m`. -/
theorem plantedLinearCNF_props {m n D : Nat} (A : F2Matrix m n) (αStar : Assignment n)
    (hwt : HasBoundedRowWeight A D) :
    (∀ c ∈ plantedLinearCNF A αStar, c.Nodup ∧ c.length ≤ D) ∧
    cnfWidth (plantedLinearCNF A αStar) ≤ D ∧
    (plantedLinearCNF A αStar).length ≤ 2 ^ D * m := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨hnd, _, hlen⟩ := parityClausesAux_nodup (rowSupport_nodup A i) _ hci
    exact ⟨hnd, hlen ▸ hwt i⟩
  · exact f2LinearSystemCNF_width_le A (f2MatVec A αStar) D hwt
  · dsimp only [plantedLinearCNF, f2LinearSystemCNF]
    have hsum : ∀ l : List (Fin m),
        (l.flatMap fun i => parityClausesAux (rowSupport A i) (f2MatVec A αStar i)).length ≤
          2 ^ D * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := parityClausesAux_length_le_pow (rowSupport A i) (f2MatVec A αStar i)
          have hpow : 2 ^ (rowSupport A i).length ≤ 2 ^ D :=
            Nat.pow_le_pow_right (by decide) (hwt i)
          calc (parityClausesAux (rowSupport A i) (f2MatVec A αStar i)).length +
                (is.flatMap fun i => parityClausesAux (rowSupport A i) (f2MatVec A αStar i)).length
              ≤ 2 ^ D + 2 ^ D * is.length := Nat.add_le_add (le_trans h1 hpow) ih
            _ = 2 ^ D * (is.length + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have htot := hsum (List.finRange m)
    rwa [List.length_finRange] at htot

/-- For every nonempty variable list `vs` and parity bit `b`, `parityClausesAux vs b` has exact
length `2 ^ (vs.length - 1)` and every clause maps under `List.map Lit.var` to `vs`. -/
theorem parityClausesAux_varList_and_len {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool), vs ≠ [] →
      (parityClausesAux vs b).length = 2 ^ (vs.length - 1) ∧
      (parityClausesAux vs b).map (List.map Lit.var) =
        List.replicate (2 ^ (vs.length - 1)) vs
  | [], _, hne => False.elim (hne rfl)
  | [v], false, _ => by simp [parityClausesAux]
  | [v], true, _ => by simp [parityClausesAux]
  | v :: u :: us, b, _ => by
      have hne : u :: us ≠ [] := List.cons_ne_nil u us
      obtain ⟨hL1, hM1⟩ := parityClausesAux_varList_and_len (u :: us) (!b) hne
      obtain ⟨hL2, hM2⟩ := parityClausesAux_varList_and_len (u :: us) b hne
      have hpow_add : 2 ^ ((u :: us).length - 1) + 2 ^ ((u :: us).length - 1) =
          2 ^ ((v :: u :: us).length - 1) := by
        have hlen_sub : ((u :: us).length - 1) + 1 = (v :: u :: us).length - 1 := by simp
        rw [← hlen_sub, Nat.pow_succ]; omega
      have hunf : parityClausesAux (v :: u :: us) b =
          (parityClausesAux (u :: us) (!b)).map (fun c => (⟨v, false⟩ : Lit n) :: c) ++
          (parityClausesAux (u :: us) b).map (fun c => (⟨v, true⟩ : Lit n) :: c) := rfl
      have hmap_cons : ∀ (xs : List (Clause n)) (k : Nat) (s : Bool),
          xs.map (List.map Lit.var) = List.replicate k (u :: us) →
          (xs.map fun c => (⟨v, s⟩ : Lit n) :: c).map (List.map Lit.var) =
            List.replicate k (v :: u :: us) := by
        intro xs k s hx
        rw [List.map_map]
        have hcomp : ((List.map Lit.var) ∘ fun c => (⟨v, s⟩ : Lit n) :: c) =
            ((v :: ·) ∘ List.map Lit.var) := rfl
        rw [hcomp, ← List.map_map, hx, List.map_replicate]
      refine ⟨?_, ?_⟩
      · rw [hunf, List.length_append, List.length_map, List.length_map, hL1, hL2, hpow_add]
      · rw [hunf, List.map_append, hmap_cons _ _ false hM1, hmap_cons _ _ true hM2,
          ← List.replicate_add, hpow_add]

/-- Every clause in `parityClausesAux vs b` (`vs ≠ []`) maps under `List.map Lit.var` to `vs`. -/
theorem mem_parityClausesAux_map_var {n : Nat} {vs : List (Fin n)} {b : Bool} (hne : vs ≠ [])
    {c : Clause n} (hc : c ∈ parityClausesAux vs b) : c.map Lit.var = vs := by
  have hm : c.map Lit.var ∈ (parityClausesAux vs b).map (List.map Lit.var) :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [(parityClausesAux_varList_and_len vs b hne).2] at hm
  exact (List.mem_replicate.mp hm).2

/-- When every row of `A` has nonempty support, `f2LinearSystemCNF A b` has length and
unsigned variable skeleton `cnfSkel` independent of `b`. -/
theorem f2LinearSystemCNF_skel_eq {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) (b₁ b₂ : Fin m → Bool) :
    (f2LinearSystemCNF A b₁).length = (f2LinearSystemCNF A b₂).length ∧
    cnfSkel (f2LinearSystemCNF A b₁) = cnfSkel (f2LinearSystemCNF A b₂) := by
  dsimp only [f2LinearSystemCNF, cnfSkel]
  suffices hgen : ∀ l : List (Fin m),
      (l.flatMap fun i => parityClausesAux (rowSupport A i) (b₁ i)).length =
        (l.flatMap fun i => parityClausesAux (rowSupport A i) (b₂ i)).length ∧
      (l.flatMap fun i => parityClausesAux (rowSupport A i) (b₁ i)).map (List.map Lit.var) =
        (l.flatMap fun i => parityClausesAux (rowSupport A i) (b₂ i)).map (List.map Lit.var) from
    hgen (List.finRange m)
  intro l
  induction l with
  | nil => simp
  | cons i is ih =>
      obtain ⟨hL1, hM1⟩ := parityClausesAux_varList_and_len (rowSupport A i) (b₁ i) (hne i)
      obtain ⟨hL2, hM2⟩ := parityClausesAux_varList_and_len (rowSupport A i) (b₂ i) (hne i)
      refine ⟨?_, ?_⟩
      · simp only [List.flatMap_cons, List.length_append, hL1, hL2, ih.1]
      · simp only [List.flatMap_cons, List.map_append, hM1, hM2, ih.2]

private def clauseRowIdxAux {m n : Nat} (A : F2Matrix m n) :
    List (Fin m) → Nat → Option (Fin m)
  | [], _ => none
  | i :: is, idx =>
      let len := 2 ^ ((rowSupport A i).length - 1)
      if idx < len then some i else clauseRowIdxAux A is (idx - len)

/-- Deterministic row index of the `idx`-th clause in `f2LinearSystemCNF A b` (independent of `b`
whenever all rows of `A` have nonempty support). -/
def clauseRowIdx {m n : Nat} (A : F2Matrix m n) (idx : Nat) : Option (Fin m) :=
  clauseRowIdxAux A (List.finRange m) idx

private theorem f2LinearSystemCNF_getElem_aux {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) :
    ∀ (l : List (Fin m)) (idx : Nat) (b₁ b₂ : Fin m → Bool),
      let c₁ := l.flatMap fun i => parityClausesAux (rowSupport A i) (b₁ i)
      let c₂ := l.flatMap fun i => parityClausesAux (rowSupport A i) (b₂ i)
      (match clauseRowIdxAux A l idx with
       | none => c₁[idx]? = none ∧ c₂[idx]? = none
       | some i₀ =>
           i₀ ∈ l ∧
           (∀ c, c₁[idx]? = some c → c ∈ parityClausesAux (rowSupport A i₀) (b₁ i₀)) ∧
           (b₁ i₀ = b₂ i₀ → c₁[idx]? = c₂[idx]?))
  | [], idx, b₁, b₂ => by
      simp [clauseRowIdxAux]
  | i :: is, idx, b₁, b₂ => by
      dsimp only [clauseRowIdxAux]
      have hL1 := (parityClausesAux_varList_and_len (rowSupport A i) (b₁ i) (hne i)).1
      have hL2 := (parityClausesAux_varList_and_len (rowSupport A i) (b₂ i) (hne i)).1
      by_cases hlt : idx < 2 ^ ((rowSupport A i).length - 1)
      · simp only [hlt, ↓reduceIte]
        have hlt1 : idx < (parityClausesAux (rowSupport A i) (b₁ i)).length := by omega
        have hlt2 : idx < (parityClausesAux (rowSupport A i) (b₂ i)).length := by omega
        refine ⟨List.mem_cons_self, fun c hc => ?_, fun heq => ?_⟩
        · rw [List.flatMap_cons, List.getElem?_append_left hlt1] at hc
          exact List.mem_of_getElem? hc
        · rw [List.flatMap_cons, List.flatMap_cons,
            List.getElem?_append_left hlt1, List.getElem?_append_left hlt2, heq]
      · simp only [hlt, ↓reduceIte]
        have hge1 : (parityClausesAux (rowSupport A i) (b₁ i)).length ≤ idx := by omega
        have hge2 : (parityClausesAux (rowSupport A i) (b₂ i)).length ≤ idx := by omega
        have ih := f2LinearSystemCNF_getElem_aux A hne is (idx - 2 ^ ((rowSupport A i).length - 1)) b₁ b₂
        cases hrec : clauseRowIdxAux A is (idx - 2 ^ ((rowSupport A i).length - 1)) with
        | none =>
            rw [hrec] at ih
            dsimp only at ih ⊢
            rw [List.flatMap_cons, List.flatMap_cons,
              List.getElem?_append_right hge1, List.getElem?_append_right hge2, hL1, hL2]
            exact ih
        | some i₀ =>
            rw [hrec] at ih
            dsimp only at ih ⊢
            obtain ⟨hi₀_mem, hc_mem, heq_c⟩ := ih
            refine ⟨List.mem_cons_of_mem i hi₀_mem, fun c hc => ?_, fun heq => ?_⟩
            · rw [List.flatMap_cons, List.getElem?_append_right hge1, hL1] at hc
              exact hc_mem c hc
            · rw [List.flatMap_cons, List.flatMap_cons,
                List.getElem?_append_right hge1, List.getElem?_append_right hge2, hL1, hL2]
              exact heq_c heq

/-- Clause-lookup specification for `clauseRowIdx`: when every row of `A` is nonempty,
`(f2LinearSystemCNF A b₁)[idx]?` either returns `none` for all `b`, or resolves to row
`i₀ = clauseRowIdx A idx` whose parity block agrees whenever `b₁ i₀ = b₂ i₀`. -/
theorem f2LinearSystemCNF_getElem_spec {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) (idx : Nat) (b₁ b₂ : Fin m → Bool) :
    let c₁ := f2LinearSystemCNF A b₁
    let c₂ := f2LinearSystemCNF A b₂
    match clauseRowIdx A idx with
    | none => c₁[idx]? = none ∧ c₂[idx]? = none
    | some i₀ =>
        (∀ c, c₁[idx]? = some c → c ∈ parityClausesAux (rowSupport A i₀) (b₁ i₀)) ∧
        (b₁ i₀ = b₂ i₀ → c₁[idx]? = c₂[idx]?) := by
  have h := f2LinearSystemCNF_getElem_aux A hne (List.finRange m) idx b₁ b₂
  dsimp only [clauseRowIdx, f2LinearSystemCNF] at h ⊢
  cases hrow : clauseRowIdxAux A (List.finRange m) idx with
  | none => rw [hrow] at h; exact h
  | some i₀ => rw [hrow] at h; exact h.2

/-! ## Section 3: Forced-Variable Closure, Exact `1/2` Indistinguishability, & Boundary Bound -/

/-- `xorList` of the constant `false` function is `false`. -/
theorem ahi_xorList_const_false {α : Type} :
    ∀ (l : List α), xorList (fun _ => false) l = false
  | [] => rfl
  | _ :: xs => by rw [xorList, Bool.false_xor, ahi_xorList_const_false xs]

/-- Pointwise agreement on list elements preserves `xorList`. -/
theorem ahi_xorList_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → xorList f l = xorList g l
  | [], _ => rfl
  | x :: xs, h => by
      rw [xorList, xorList, h x List.mem_cons_self,
        ahi_xorList_congr fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- Permutation invariance for `xorList`. -/
theorem ahi_xorList_perm {α : Type} (f : α → Bool) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    xorList f l₁ = xorList f l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [xorList, ih]
  | swap x y l =>
      simp only [xorList]
      cases f x <;> cases f y <;> cases xorList f l <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Distributivity of `xorList` over list append (`++`). -/
theorem ahi_xorList_append {α : Type} (f : α → Bool) :
    ∀ (l₁ l₂ : List α), xorList f (l₁ ++ l₂) = xor (xorList f l₁) (xorList f l₂)
  | [], _ => by simp [xorList]
  | x :: xs, l₂ => by
      rw [List.cons_append, xorList, xorList, ahi_xorList_append f xs l₂, Bool.xor_assoc]

/-- Additivity of `xorList` under pointwise `xor`. -/
theorem ahi_xorList_xor {α : Type} (f g : α → Bool) :
    ∀ (l : List α), xorList (fun x => xor (f x) (g x)) l = xor (xorList f l) (xorList g l)
  | [] => rfl
  | x :: xs => by
      rw [xorList, xorList, xorList, ahi_xorList_xor f g xs]
      cases f x <;> cases g x <;> cases xorList f xs <;> cases xorList g xs <;> rfl

/-- Left scalar associativity `c && xorList f l = xorList (c && f ·) l`. -/
theorem ahi_xorList_and_left {α : Type} (c : Bool) (f : α → Bool) :
    ∀ (l : List α), xorList (fun x => c && f x) l = (c && xorList f l)
  | [] => by cases c <;> rfl
  | x :: xs => by
      rw [xorList, xorList, ahi_xorList_and_left c f xs]
      cases c <;> simp

/-- Filter identity for `xorList`: `xorList f (l.filter p) = xorList (p && f) l`. -/
theorem ahi_xorList_filter_eq {α : Type} (p f : α → Bool) :
    ∀ (l : List α), xorList f (l.filter p) = xorList (fun x => p x && f x) l
  | [] => rfl
  | x :: xs => by
      rw [List.filter_cons]
      cases hpx : p x with
      | true => simp [xorList, hpx, ahi_xorList_filter_eq p f xs]
      | false => simp [xorList, hpx, ahi_xorList_filter_eq p f xs]

private lemma xorList_point_ite_nin {α : Type} [DecidableEq α] (a : α) (val : Bool) :
    ∀ (l : List α), a ∉ l → xorList (fun x => if x = a then val else false) l = false
  | [], _ => rfl
  | x :: xs, hn => by
      have hne : x ≠ a := fun h => hn (h ▸ List.mem_cons_self)
      rw [xorList]
      simp only [hne, ↓reduceIte, Bool.false_xor]
      exact xorList_point_ite_nin a val xs (fun hm => hn (List.mem_cons_of_mem x hm))

/-- Singleton evaluation for `xorList` on an `if · = a then val else false` indicator. -/
theorem ahi_xorList_point_ite {α : Type} [DecidableEq α] (a : α) (val : Bool) :
    ∀ {l : List α}, l.Nodup → a ∈ l → xorList (fun x => if x = a then val else false) l = val
  | [], _, ha => by cases ha
  | x :: xs, hnd, ha => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [xorList]
      rcases List.mem_cons.mp ha with rfl | hxs
      · simp only [↓reduceIte]
        rw [xorList_point_ite_nin a val xs hx_nin, Bool.xor_false]
      · have hne : x ≠ a := fun h => hx_nin (h ▸ hxs)
        simp only [hne, ↓reduceIte, Bool.false_xor]
        exact ahi_xorList_point_ite a val hxs_nd hxs

/-- Singleton evaluation for `xorList` on `g x && decide (x = a)`. -/
theorem ahi_xorList_point_decide {α : Type} [DecidableEq α] (g : α → Bool) (a : α)
    {l : List α} (hnd : l.Nodup) (ha : a ∈ l) :
    xorList (fun x => g x && decide (x = a)) l = g a := by
  have hc : xorList (fun x => g x && decide (x = a)) l =
      xorList (fun x => if x = a then g a else false) l :=
    ahi_xorList_congr fun x _ => by by_cases hx : x = a <;> simp [hx]
  rw [hc, ahi_xorList_point_ite a (g a) hnd ha]

/-- Adjointness / transpose identity `⟨u, A a⟩ = ⟨a, Aᵀ u⟩` over `𝔽₂`. -/
theorem f2Dot_transpose_linear {m n : Nat} (A : F2Matrix m n) (u : Fin m → Bool)
    (a : Fin n → Bool) :
    f2Dot u (f2MatVec A a) = f2Dot a (fun k => f2Dot u (fun i => A i k)) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
  have hL : xorList (fun i => u i && f2MatVec A a i) (List.finRange m) =
      xorList (fun i => xorList (fun k => u i && (A i k && a k)) (List.finRange n))
        (List.finRange m) := ahi_xorList_congr fun i _ => by
    dsimp only [f2MatVec]; rw [f2Dot_eq_xorList, ahi_xorList_and_left]
  have hR : xorList (fun k => a k && f2Dot u (fun i => A i k)) (List.finRange n) =
      xorList (fun k => xorList (fun i => u i && (A i k && a k)) (List.finRange m))
        (List.finRange n) := ahi_xorList_congr fun k _ => by
    rw [f2Dot_eq_xorList]
    have hcomm : xorList (fun i => u i && (A i k && a k)) (List.finRange m) =
        xorList (fun i => a k && (u i && A i k)) (List.finRange m) :=
      ahi_xorList_congr fun i _ => by cases u i <;> cases A i k <;> cases a k <;> rfl
    rw [hcomm, ahi_xorList_and_left (a k)]
  have hswap : ∀ (f : Fin m → Fin n → Bool) (lm : List (Fin m)) (ln : List (Fin n)),
      xorList (fun i => xorList (fun k => f i k) ln) lm =
        xorList (fun k => xorList (fun i => f i k) lm) ln := by
    intro f lm ln
    induction lm with
    | nil => simp only [xorList]; exact (ahi_xorList_const_false ln).symm
    | cons i is ih =>
        rw [xorList, ih, ← ahi_xorList_xor]
        refine ahi_xorList_congr fun k _ => by rw [xorList]
  rw [hL, hR, hswap]

/-- Finset of variables currently assigned (`isSome`) by partial assignment `ρ`. -/
def domFinset {n : Nat} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- Membership characterization for `domFinset ρ`. -/
@[simp] theorem mem_domFinset_iff {n : Nat} (ρ : PartialAssign n) (v : Fin n) :
    v ∈ domFinset ρ ↔ (ρ v).isSome = true := by
  simp [domFinset]

/-- `domFinset (emptyAssign n) = ∅`. -/
@[simp] theorem domFinset_emptyAssign (n : Nat) : domFinset (emptyAssign n) = ∅ := by
  ext v; simp [emptyAssign]

/-- `domFinset (assignSet ρ v b) = insert v (domFinset ρ)`. -/
@[simp] theorem domFinset_assignSet {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) :
    domFinset (assignSet ρ v b) = insert v (domFinset ρ) := by
  ext u
  by_cases huv : u = v
  · subst huv; simp [assignSet_self]
  · simp [assignSet_ne ρ huv b, huv]

/-- Exact complement partition: `(domFinset ρ).card + unassignedCount ρ = n`. -/
theorem domFinset_card_add_unassignedCount {n : Nat} (ρ : PartialAssign n) :
    (domFinset ρ).card + unassignedCount ρ = n := by
  have hun : unassignedCount ρ = (Finset.univ.filter fun v => (ρ v).isNone).card := by
    dsimp only [unassignedCount]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext v; simp [List.mem_filter, List.mem_finRange]
  have hdisj : Disjoint (domFinset ρ) (Finset.univ.filter fun v => (ρ v).isNone) :=
    Finset.disjoint_filter.mpr fun v _ h1 h2 => by cases hρ : ρ v <;> simp_all
  have hall : (domFinset ρ) ∪ (Finset.univ.filter fun v => (ρ v).isNone) = Finset.univ := by
    ext v; cases hρ : ρ v <;> simp [domFinset, hρ]
  rw [hun, ← Finset.card_union_of_disjoint hdisj, hall, Finset.card_univ, Fintype.card_fin]

/-- Affine subspace of total assignments extending `ρ` and matching `A · αStar` on row set `Q`. -/
def affSubspace {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n) (αStar : Assignment n)
    (Q : Finset (Fin m)) : Finset (Assignment n) :=
  Finset.univ.filter fun a =>
    assignAgreesBool a ρ && decide (∀ i ∈ Q, f2MatVec A a i = f2MatVec A αStar i)

/-- Membership characterization for `affSubspace A ρ αStar Q`. -/
theorem mem_affSubspace_iff {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n)
    (αStar : Assignment n) (Q : Finset (Fin m)) (a : Assignment n) :
    a ∈ affSubspace A ρ αStar Q ↔
      assignAgrees a ρ ∧ ∀ i ∈ Q, f2MatVec A a i = f2MatVec A αStar i := by
  simp [affSubspace, assignAgreesBool_iff]

/-- If `αStar` extends `ρ`, then `αStar ∈ affSubspace A ρ αStar Q`. -/
theorem mem_affSubspace_self {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n)
    (αStar : Assignment n) (Q : Finset (Fin m)) (hag : assignAgrees αStar ρ) :
    αStar ∈ affSubspace A ρ αStar Q :=
  (mem_affSubspace_iff A ρ αStar Q αStar).mpr ⟨hag, fun _ _ => rfl⟩

/-- `ForcedVar A V Q j` holds iff `e_j` lies in the `𝔽₂`-row-span of rows `Q` modulo the
assigned variable set `V` (equivalently, some `Q`-supported linear combination of rows of `A`
equals `e_j` on all coordinates outside `V`). -/
def ForcedVar {m n : Nat} (A : F2Matrix m n) (V : Finset (Fin n)) (Q : Finset (Fin m))
    (j : Fin n) : Prop :=
  ∃ I : List (Fin m), I.Nodup ∧ (∀ i ∈ I, i ∈ Q) ∧
    ∀ k : Fin n, k ∉ V → xorList (fun i => A i k) I = decide (k = j)

/-- Vector-indicator characterization of `ForcedVar A V Q j`. -/
theorem forcedVar_iff_vec {m n : Nat} (A : F2Matrix m n) (V : Finset (Fin n))
    (Q : Finset (Fin m)) (j : Fin n) :
    ForcedVar A V Q j ↔
      ∃ u : Fin m → Bool, (∀ i : Fin m, u i = true → i ∈ Q) ∧
        ∀ k : Fin n, k ∉ V → f2Dot u (fun i => A i k) = decide (k = j) := by
  constructor
  · rintro ⟨I, hnd, hIQ, hsum⟩
    refine ⟨fun i => decide (i ∈ I), fun i hi => hIQ i (of_decide_eq_true hi), fun k hk => ?_⟩
    rw [← hsum k hk, f2Dot_eq_xorList, ← ahi_xorList_filter_eq (fun i => decide (i ∈ I))]
    refine ahi_xorList_perm _ ((List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) hnd).mpr ?_)
    intro x; simp [List.mem_filter, List.mem_finRange]
  · rintro ⟨u, huQ, hdot⟩
    refine ⟨(List.finRange m).filter u, (List.nodup_finRange m).filter u,
      fun i hi => huQ i (List.mem_filter.mp hi).2, fun k hk => ?_⟩
    rw [← hdot k hk, f2Dot_eq_xorList, ahi_xorList_filter_eq]

/-- Monotonicity of `ForcedVar` in both the known-variable set `V` and observed-row set `Q`. -/
theorem forcedVar_mono {m n : Nat} {A : F2Matrix m n} {V₁ V₂ : Finset (Fin n)}
    {Q₁ Q₂ : Finset (Fin m)} (hV : V₁ ⊆ V₂) (hQ : Q₁ ⊆ Q₂) {j : Fin n}
    (hf : ForcedVar A V₁ Q₁ j) : ForcedVar A V₂ Q₂ j := by
  obtain ⟨I, hnd, hIQ, hsum⟩ := hf
  exact ⟨I, hnd, fun i hi => hQ (hIQ i hi), fun k hk => hsum k fun hk1 => hk (hV hk1)⟩

/-- Idempotence of `ForcedVar`: if every variable in `V \ U` is already forced by `(U, Q)`,
then `ForcedVar A V Q j` implies `ForcedVar A U Q j`. -/
theorem forcedVar_idempotent {m n : Nat} (A : F2Matrix m n) (U V : Finset (Fin n))
    (Q : Finset (Fin m)) (hsub : ∀ v ∈ V, v ∈ U ∨ ForcedVar A U Q v) {j : Fin n}
    (hj : ForcedVar A V Q j) : ForcedVar A U Q j := by
  classical
  by_cases hjU : j ∈ U
  · rw [forcedVar_iff_vec]
    refine ⟨fun _ => false, fun _ h => False.elim (Bool.false_ne_true h), fun k hk => ?_⟩
    have hne : k ≠ j := fun heq => hk (heq ▸ hjU)
    rw [decide_eq_false hne, f2Dot_eq_xorList]
    exact ahi_xorList_congr (fun _ _ => Bool.false_and _) |>.trans (ahi_xorList_const_false _)
  · by_cases hjV : j ∈ V
    · exact (hsub j hjV).elim (fun hU => False.elim (hjU hU)) id
    · have hj_union : j ∉ U ∪ V := fun hm => (Finset.mem_union.mp hm).elim hjU hjV
      have hVU : ForcedVar A (U ∪ V) Q j :=
        forcedVar_mono Finset.subset_union_right (Finset.Subset.refl Q) hj
      have hSU : U ∪ (V \ U) = U ∪ V := by ext x; simp
      rw [← hSU] at hVU hj_union
      have hrec : ∀ S : Finset (Fin n),
          (∀ v ∈ S, v ∉ U ∧ ForcedVar A U Q v) →
          ForcedVar A (U ∪ S) Q j → j ∉ U ∪ S → ForcedVar A U Q j := by
        intro S
        induction S using Finset.induction with
        | empty => intro _ hF _; simpa using hF
        | @insert v S' _ ih =>
            intro hS_spec hF_S hj_US
            have hv_spec := hS_spec v (Finset.mem_insert_self v S')
            have hS'_spec : ∀ w ∈ S', w ∉ U ∧ ForcedVar A U Q w :=
              fun w hw => hS_spec w (Finset.mem_insert_of_mem hw)
            have hStep : ForcedVar A (U ∪ S') Q j := by
              obtain ⟨u₀, hu₀Q, hu₀_dot⟩ := (forcedVar_iff_vec A (U ∪ insert v S') Q j).mp hF_S
              obtain ⟨uv, huvQ, huv_dot⟩ := (forcedVar_iff_vec A U Q v).mp hv_spec.2
              let c : Bool := f2Dot u₀ (fun i => A i v)
              let u' : Fin m → Bool := fun i => xor (u₀ i) (c && uv i)
              rw [forcedVar_iff_vec]
              refine ⟨u', fun i hi => ?_, fun k hk => ?_⟩
              · by_cases hu0 : u₀ i = true
                · exact hu₀Q i hu0
                · have hu0f : u₀ i = false := Bool.eq_false_iff.mpr hu0
                  simp only [u', hu0f, Bool.false_xor, Bool.and_eq_true] at hi
                  exact huvQ i hi.2
              · have hlin : f2Dot u' (fun i => A i k) =
                    xor (f2Dot u₀ (fun i => A i k)) (c && f2Dot uv (fun i => A i k)) := by
                  rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList,
                    ← ahi_xorList_and_left c, ← ahi_xorList_xor]
                  refine ahi_xorList_congr fun i _ => ?_
                  dsimp only [u']
                  cases u₀ i <;> cases c <;> cases uv i <;> cases A i k <;> rfl
                have hkU : k ∉ U := fun hm => hk (Finset.mem_union_left S' hm)
                rw [hlin, huv_dot k hkU]
                by_cases hkv : k = v
                · subst hkv
                  have hkj : k ≠ j := fun heq => hj_US (heq ▸
                    Finset.mem_union_right U (Finset.mem_insert_self k S'))
                  simp only [decide_true, Bool.and_true, decide_eq_false hkj]
                  exact Bool.xor_self _
                · have hk_ins : k ∉ U ∪ insert v S' := fun hm =>
                    (Finset.mem_union.mp hm).elim hkU fun hvs =>
                      (Finset.mem_insert.mp hvs).elim hkv fun hs =>
                        hk (Finset.mem_union_right U hs)
                  rw [decide_eq_false hkv, Bool.and_false, Bool.xor_false, hu₀_dot k hk_ins]
            exact ih hS'_spec hStep (fun hm => hj_US (by
              rcases Finset.mem_union.mp hm with h_u | h_s
              · exact Finset.mem_union_left _ h_u
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h_s)))
      exact hrec (V \ U) (fun v hv => by
        obtain ⟨hvV, hvU⟩ := Finset.mem_sdiff.mp hv
        exact ⟨hvU, (hsub v hvV).elim (fun hU => False.elim (hvU hU)) id⟩) hVU hj_union

/-- **Unforced-Variable Perturbation (`not_forcedVar_exists_flip`):**
if `¬ ForcedVar A V Q j`, then `f2_inconsistent_has_dual_cert` constructs a perturbation vector
`z : Fin n → Bool` that vanishes on `V`, lies in `ker(A_Q)`, and satisfies `z j = true`. -/
theorem not_forcedVar_exists_flip {m n : Nat} (A : F2Matrix m n) (V : Finset (Fin n))
    (Q : Finset (Fin m)) (j : Fin n) (hnf : ¬ ForcedVar A V Q j) :
    ∃ z : Fin n → Bool,
      (∀ v ∈ V, z v = false) ∧ (∀ i ∈ Q, f2Dot (A i) z = false) ∧ z j = true := by
  let vL := V.toList
  let qL := Q.toList
  let B : F2Matrix n (vL.length + qL.length) := fun k idx =>
    if h : idx.val < vL.length then
      decide (k = vL[idx.val]'h)
    else
      A (qL[idx.val - vL.length]'(by have := idx.isLt; omega)) k
  let rhs : Fin n → Bool := fun k => decide (k = j)
  have hfinRange_add : ∀ a b : Nat, List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    intro a b
    refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
    simp only [List.getElem_finRange]
    by_cases hlt : idx < a
    · rw [List.getElem_append_left (by simp [hlt])]; simp [Fin.castAdd]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
      ext; simp; omega
  have hunsat : ∀ x : Fin (vL.length + qL.length) → Bool, f2MatVec B x ≠ rhs := by
    intro x hsol
    apply hnf
    rw [forcedVar_iff_vec]
    let u : Fin m → Bool := fun i =>
      (List.finRange qL.length).any fun t => decide (qL[t] = i) && x ⟨vL.length + t.val, by omega⟩
    have hqL_nd : qL.Nodup := Finset.nodup_toList Q
    refine ⟨u, fun i hi => ?_, fun k hk => ?_⟩
    · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rw [← ht.1]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    · have hk_eq := congrFun hsol k
      dsimp only [f2MatVec, rhs] at hk_eq
      rw [← hk_eq, f2Dot_eq_xorList, f2Dot_eq_xorList]
      have hV0 : ∀ i : Fin vL.length, B k (Fin.castAdd qL.length i) = false := fun i => by
        dsimp only [B]
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
        exact decide_eq_false fun heq => hk (heq ▸ Finset.mem_toList.mp (List.getElem_mem _))
      have hB_eq : xorList (fun idx => B k idx && x idx) (List.finRange (vL.length + qL.length)) =
          xorList (fun t : Fin qL.length =>
            A (qL[t.val]) k && x ⟨vL.length + t.val, by omega⟩) (List.finRange qL.length) := by
        rw [hfinRange_add, ahi_xorList_append]
        have hmap_v : xorList (fun idx => B k idx && x idx)
              ((List.finRange vL.length).map (Fin.castAdd qL.length)) = false := by
          have hm : ∀ l : List (Fin vL.length),
              xorList (fun idx => B k idx && x idx) (l.map (Fin.castAdd qL.length)) = false := by
            intro l
            induction l with
            | nil => rfl
            | cons i is ih =>
                rw [List.map_cons, xorList, hV0 i, Bool.false_and, Bool.false_xor, ih]
          exact hm (List.finRange vL.length)
        rw [hmap_v, Bool.false_xor]
        have hm : ∀ l : List (Fin qL.length),
            xorList (fun idx => B k idx && x idx) (l.map (Fin.natAdd vL.length)) =
              xorList (fun t : Fin qL.length =>
                A (qL[t.val]) k && x ⟨vL.length + t.val, by omega⟩) l := by
          intro l
          induction l with
          | nil => rfl
          | cons t ts ih =>
              rw [List.map_cons, xorList, xorList, ih]
              congr 1
              dsimp only [B]
              have hnot : ¬ (Fin.natAdd vL.length t).val < vL.length := by
                simp [Fin.val_natAdd]
              have heq_idx : Fin.natAdd vL.length t = ⟨vL.length + t.val, by omega⟩ :=
                Fin.ext (Fin.val_natAdd vL.length t)
              rw [heq_idx]
              dsimp only [B]
              have hnot2 : ¬ vL.length + t.val < vL.length := by omega
              simp only [hnot2, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact hm (List.finRange qL.length)
      rw [hB_eq]
      have hu_eq : ∀ t : Fin qL.length, u qL[t.val] = x ⟨vL.length + t.val, by omega⟩ := by
        intro t
        dsimp only [u]
        cases hx : x ⟨vL.length + t.val, by omega⟩ with
        | true =>
            refine List.any_eq_true.mpr ⟨t, List.mem_finRange t, ?_⟩
            simp [hx]
        | false =>
            refine Bool.eq_false_iff.mpr fun htrue => ?_
            obtain ⟨t', _, ht'⟩ := List.any_eq_true.mp htrue
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
            have hidx_eq : t' = t := Fin.ext ((List.Nodup.getElem_inj_iff hqL_nd).mp ht'.1)
            subst hidx_eq
            rw [hx] at ht'
            cases ht'.2
      have hother : ∀ i : Fin m, i ∉ qL → u i = false := fun i hi => by
        refine Bool.eq_false_iff.mpr fun htrue => ?_
        obtain ⟨t, _, ht⟩ := List.any_eq_true.mp htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hi (ht.1 ▸ List.getElem_mem _)
      have hsplit_u : xorList (fun i => u i && A i k) (List.finRange m) =
          xorList (fun i => u i && A i k) ((List.finRange m).filter (fun i => decide (i ∈ qL))) := by
        rw [ahi_xorList_filter_eq]
        refine (ahi_xorList_congr fun i _ => ?_).symm
        by_cases hiq : i ∈ qL
        · simp [hiq]
        · simp [hiq, hother i hiq]
      have hl_filt : ((List.finRange m).filter (fun i => decide (i ∈ qL))).Perm qL := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) hqL_nd).mpr fun i => ?_
        simp [List.mem_filter, List.mem_finRange]
      rw [hsplit_u, ahi_xorList_perm _ hl_filt]
      have hmap_q : qL = (List.finRange qL.length).map (fun t : Fin qL.length => qL[t.val]) :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      conv_lhs => rw [hmap_q]
      have hmap_xor : ∀ l' : List (Fin qL.length),
          xorList (fun i => u i && A i k) (l'.map (fun t : Fin qL.length => qL[t.val])) =
            xorList (fun t : Fin qL.length =>
              A qL[t.val] k && x ⟨vL.length + t.val, by omega⟩) l' := by
        intro l'
        induction l' with
        | nil => rfl
        | cons t ts ih =>
            rw [List.map_cons, xorList, xorList, ih, hu_eq t, Bool.and_comm]
      exact hmap_xor (List.finRange qL.length)
  obtain ⟨z, hker, hz_rhs⟩ := f2_inconsistent_has_dual_cert B rhs hunsat
  refine ⟨z, fun v hv => ?_, fun i hi => ?_, ?_⟩
  · have hv_mem : v ∈ vL := Finset.mem_toList.mpr hv
    obtain ⟨idx, hidx, hv_get⟩ := List.mem_iff_getElem.mp hv_mem
    have hker_idx := hker ⟨idx, by omega⟩
    have hcol_eq : (fun k => B k ⟨idx, by omega⟩) = (fun k => decide (k = v)) := by
      funext k; dsimp only [B]; simp [hidx, hv_get]
    rw [hcol_eq, f2Dot_eq_xorList,
      ahi_xorList_point_decide z v (List.nodup_finRange n) (List.mem_finRange v)] at hker_idx
    exact hker_idx
  · have hi_mem : i ∈ qL := Finset.mem_toList.mpr hi
    obtain ⟨t, _, hi_get⟩ := List.mem_iff_getElem.mp hi_mem
    have hker_idx := hker ⟨vL.length + t, by omega⟩
    have hcol_eq : (fun k => B k ⟨vL.length + t, by omega⟩) = A i := by
      funext k; dsimp only [B]
      have hnot : ¬ vL.length + t < vL.length := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hi_get]
    rw [hcol_eq] at hker_idx
    rw [← hker_idx, f2Dot_eq_xorList, f2Dot_eq_xorList]
    exact ahi_xorList_congr fun k _ => Bool.and_comm _ _
  · have hsingle : f2Dot z rhs = z j := by
      dsimp only [rhs]; rw [f2Dot_eq_xorList]
      exact ahi_xorList_point_decide z j (List.nodup_finRange n) (List.mem_finRange j)
    rwa [hsingle] at hz_rhs

/-- **Exact `1/2` Affine-Subspace Local Indistinguishability (`ahi_local_indistinguishability`):**
whenever variable `j` is not forced by `(domFinset ρ, Q)` (`¬ ForcedVar A (domFinset ρ) Q j`),
the affine subspace `affSubspace A ρ αStar Q` partitions **exactly `50/50`** between
`a j = true` and `a j = false`. -/
theorem ahi_local_indistinguishability {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n)
    (αStar : Assignment n) (Q : Finset (Fin m)) (j : Fin n)
    (hnf : ¬ ForcedVar A (domFinset ρ) Q j) :
    2 * ((affSubspace A ρ αStar Q).filter (fun a => a j = true)).card =
      (affSubspace A ρ αStar Q).card ∧
    2 * ((affSubspace A ρ αStar Q).filter (fun a => a j = false)).card =
      (affSubspace A ρ αStar Q).card := by
  classical
  obtain ⟨z, hzV, hzQ, hzj⟩ := not_forcedVar_exists_flip A (domFinset ρ) Q j hnf
  let Tset := (affSubspace A ρ αStar Q).filter (fun a => a j = true)
  let Fset := (affSubspace A ρ αStar Q).filter (fun a => a j = false)
  let toggle : Assignment n → Assignment n := fun a k => xor (a k) (z k)
  have htoggle_in : ∀ a ∈ affSubspace A ρ αStar Q, toggle a ∈ affSubspace A ρ αStar Q := by
    intro a ha
    obtain ⟨ha_ag, ha_row⟩ := (mem_affSubspace_iff A ρ αStar Q a).mp ha
    refine (mem_affSubspace_iff A ρ αStar Q (toggle a)).mpr ⟨?_, fun i hi => ?_⟩
    · intro v b hv
      have hzv : z v = false := hzV v ((mem_domFinset_iff ρ v).mpr (by rw [hv]; rfl))
      dsimp only [toggle]; rw [hzv, Bool.xor_false]; exact ha_ag v b hv
    · have hlin : f2MatVec A (toggle a) i = xor (f2MatVec A a i) (f2Dot (A i) z) := by
        dsimp only [f2MatVec, toggle]
        rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
        refine ahi_xorList_congr fun k _ => ?_
        cases A i k <;> cases a k <;> cases z k <;> rfl
      rw [hlin, hzQ i hi, Bool.xor_false]
      exact ha_row i hi
  have htoggle_inv : ∀ a : Assignment n, toggle (toggle a) = a := fun a => by
    funext k; dsimp only [toggle]; cases a k <;> cases z k <;> rfl
  have hcard_eq : Tset.card = Fset.card := by
    refine Finset.card_bij (fun a _ => toggle a) (fun a ha => ?_) (fun a₁ _ a₂ _ heq => ?_)
      (fun b hb => ⟨toggle b, ?_, htoggle_inv b⟩)
    · obtain ⟨ha_aff, haj⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨htoggle_in a ha_aff, ?_⟩
      dsimp only [toggle]; rw [haj, hzj]; rfl
    · calc a₁ = toggle (toggle a₁) := (htoggle_inv a₁).symm
        _ = toggle (toggle a₂) := congrArg toggle heq
        _ = a₂ := htoggle_inv a₂
    · obtain ⟨hb_aff, hbj⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨htoggle_in b hb_aff, ?_⟩
      dsimp only [toggle]; rw [hbj, hzj]; rfl
  have hdisj : Disjoint Tset Fset :=
    Finset.disjoint_filter.mpr fun a _ h1 h2 => by rw [h1] at h2; cases h2
  have hun : Tset ∪ Fset = affSubspace A ρ αStar Q := by
    ext a; simp only [Tset, Fset, Finset.mem_union, Finset.mem_filter]
    cases a j <;> simp
  have hsum : Tset.card + Fset.card = (affSubspace A ρ αStar Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  dsimp only [Tset, Fset] at hcard_eq hsum
  omega

/-- **Constructive Pivot-Column High-Weight Combination (`exists_row_comb_high_weight`):**
for any `s × q` binary matrix `M` over `𝔽₂` whose `s` rows are linearly independent, there
exists a linear combination `coeff : Fin s → Bool` of rows of `M` having Hamming weight `≥ s`. -/
theorem exists_row_comb_high_weight :
    ∀ {s q : Nat} (M : Fin s → Fin q → Bool),
      (∀ c : Fin s → Bool, (∀ j : Fin q, f2Dot c (fun i => M i j) = false) → ∀ i, c i = false) →
      ∃ coeff : Fin s → Bool,
        s ≤ (Finset.univ.filter (fun j : Fin q => f2Dot coeff (fun i => M i j) = true)).card := by
  suffices hgen : ∀ {s q : Nat} (M : Fin s → Fin q → Bool),
      (∀ c : Fin s → Bool, (∀ j : Fin q, f2Dot c (fun i => M i j) = false) → ∀ i, c i = false) →
      ∃ cols : Fin s → Fin q, Function.Injective cols ∧
        ∀ target : Fin s → Bool, ∃ coeff : Fin s → Bool,
          ∀ t : Fin s, f2Dot coeff (fun i => M i (cols t)) = target t by
    intro s q M hli
    obtain ⟨cols, hinj, hsurj⟩ := hgen M hli
    obtain ⟨coeff, hcoeff⟩ := hsurj (fun _ => true)
    refine ⟨coeff, ?_⟩
    let S : Finset (Fin q) := (Finset.univ : Finset (Fin s)).image cols
    have hS_card : S.card = s := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin q => f2Dot coeff (fun i => M i j) = true) := by
      intro j hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoeff t⟩
    exact le_trans (le_of_eq hS_card.symm) (Finset.card_le_card hS_sub)
  intro s
  induction s with
  | zero =>
      intro q M _
      refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ => ⟨Fin.elim0, fun t => Fin.elim0 t⟩⟩
  | succ s ih =>
      intro q M hli
      let M' : Fin s → Fin q → Bool := fun i j => M i.castSucc j
      have hf2Dot_snoc : ∀ (c' : Fin s → Bool) (clast : Bool) (col : Fin (s + 1) → Bool),
          f2Dot (Fin.snoc c' clast) col =
            xor (f2Dot c' (fun i => col i.castSucc)) (clast && col (Fin.last s)) := by
        intro c' clast col
        rw [f2Dot_eq_xorList, f2Dot_eq_xorList, List.finRange_succ_last, ahi_xorList_append]
        congr 1
        · let sc : Fin (s + 1) → Bool := Fin.snoc c' clast
          have hmap : ∀ l : List (Fin s),
              xorList (fun i => sc i && col i) (l.map Fin.castSucc) =
                xorList (fun i => c' i && col i.castSucc) l := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx =>
                rw [List.map_cons, xorList, xorList, ihx]
                simp [sc, Fin.snoc_castSucc]
          exact hmap (List.finRange s)
        · simp [xorList, Fin.snoc_last]
      have hli' : ∀ c' : Fin s → Bool,
          (∀ j : Fin q, f2Dot c' (fun i => M' i j) = false) → ∀ i, c' i = false := by
        intro c' hc j_i
        have hfull := hli (Fin.snoc c' false) (fun j => by
          rw [hf2Dot_snoc]; simp [hc j, M']) j_i.castSucc
        simpa [Fin.snoc_castSucc] using hfull
      obtain ⟨cols', hinj', hsurj'⟩ := ih M' hli'
      obtain ⟨c', hc'⟩ := hsurj' (fun t => M (Fin.last s) (cols' t))
      let coeff_u : Fin (s + 1) → Bool := Fin.snoc c' true
      let u : Fin q → Bool := fun j => f2Dot coeff_u (fun i => M i j)
      have hu_nz : ∃ j_new : Fin q, u j_new = true := by
        by_contra hnone
        have hall0 : ∀ j : Fin q, u j = false := fun j =>
          Bool.eq_false_iff.mpr fun ht => hnone ⟨j, ht⟩
        have hbad := hli coeff_u hall0 (Fin.last s)
        simp [coeff_u, Fin.snoc_last] at hbad
      obtain ⟨j_new, hj_new⟩ := hu_nz
      have hj_nin : ∀ t : Fin s, j_new ≠ cols' t := fun t heq => by
        have hzero : u (cols' t) = false := by
          dsimp only [u, coeff_u]
          rw [hf2Dot_snoc, hc' t]
          cases M (Fin.last s) (cols' t) <;> rfl
        rw [← heq, hj_new] at hzero
        cases hzero
      refine ⟨Fin.snoc cols' j_new, ?_, ?_⟩
      · intro a₁ a₂ heq
        refine Fin.lastCases ?_ (fun a₁' => ?_) a₁ heq <;>
          refine Fin.lastCases ?_ (fun a₂' => ?_) a₂
        · intro _; rfl
        · intro heq'
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
          exact False.elim (hj_nin a₂' heq')
        · intro heq'
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
          exact False.elim (hj_nin a₁' heq'.symm)
        · intro heq'
          simp only [Fin.snoc_castSucc] at heq'
          exact congrArg Fin.castSucc (hinj' heq')
      · intro target
        obtain ⟨c₁, hc₁⟩ := hsurj' (fun t => target t.castSucc)
        let d : Bool := xor (target (Fin.last s)) (f2Dot c₁ (fun i => M' i j_new))
        let c₁ext : Fin (s + 1) → Bool := Fin.snoc c₁ false
        let coeff : Fin (s + 1) → Bool := fun i => xor (c₁ext i) (d && coeff_u i)
        refine ⟨coeff, fun t => ?_⟩
        have hlin_c : ∀ j : Fin q,
            f2Dot coeff (fun i => M i j) =
              xor (f2Dot c₁ (fun i => M' i j)) (d && u j) := by
          intro j
          have h1 : f2Dot coeff (fun i => M i j) =
              xor (f2Dot c₁ext (fun i => M i j))
                  (d && f2Dot coeff_u (fun i => M i j)) := by
            rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList,
              ← ahi_xorList_and_left d, ← ahi_xorList_xor]
            refine ahi_xorList_congr fun i _ => ?_
            dsimp only [coeff]
            cases c₁ext i <;> cases d <;> cases coeff_u i <;> cases M i j <;> rfl
          rw [h1]
          dsimp only [c₁ext]
          rw [hf2Dot_snoc]
          simp [M', u]
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]
          rw [hlin_c j_new, hj_new, Bool.and_true]
          dsimp only [d]
          cases target (Fin.last s) <;> cases f2Dot c₁ (fun i => M' i j_new) <;> rfl
        · simp only [Fin.snoc_castSucc]
          rw [hlin_c (cols' t')]
          have hu0 : u (cols' t') = false := by
            dsimp only [u, coeff_u]
            rw [hf2Dot_snoc, hc' t']
            cases M (Fin.last s) (cols' t') <;> rfl
          rw [hu0, Bool.and_false, Bool.xor_false, hc₁ t']

/-- **Linear Boundary-Expansion Closure Bound (`forcedVar_card_bound`):**
in any `(r, c)`-boundary expander `A` (`2 ≤ c`), every observed row subset `Q` of size at most `r`
and every subset `F` of columns disjoint from `V` forced by `(V, Q)` satisfies
`(c - 1) * F.card ≤ V.card`. -/
theorem forcedVar_card_bound {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (_hc : 2 ≤ c) (V : Finset (Fin n)) (Q : Finset (Fin m))
    (hQr : Q.card ≤ r) (F : Finset (Fin n)) (hF : ∀ j ∈ F, j ∉ V ∧ ForcedVar A V Q j) :
    (c - 1) * F.card ≤ V.card := by
  classical
  let sL := F.toList
  have hsL_nd : sL.Nodup := Finset.nodup_toList F
  have hsL_len : sL.length = F.card := Finset.length_toList F
  have hrow_ex : ∀ t : Fin sL.length, ∃ u : Fin m → Bool,
      (∀ i, u i = true → i ∈ Q) ∧
      ∀ k : Fin n, k ∉ V → f2Dot u (fun i => A i k) = decide (k = sL[t.val]) := by
    intro t
    have hm : sL[t.val] ∈ F := Finset.mem_toList.mp (List.getElem_mem _)
    exact (forcedVar_iff_vec A V Q sL[t.val]).mp (hF _ hm).2
  let W : Fin sL.length → Fin m → Bool := fun t => Classical.choose (hrow_ex t)
  have hW_Q : ∀ t i, W t i = true → i ∈ Q := fun t i hi =>
    (Classical.choose_spec (hrow_ex t)).1 i hi
  have hW_dot : ∀ t k, k ∉ V → f2Dot (W t) (fun i => A i k) = decide (k = sL[t.val]) :=
    fun t k hk => (Classical.choose_spec (hrow_ex t)).2 k hk
  have hli : ∀ coeff : Fin sL.length → Bool,
      (∀ i : Fin m, f2Dot coeff (fun t => W t i) = false) → ∀ t, coeff t = false := by
    intro coeff hzero t₀
    let k := sL[t₀.val]
    have hk_nin : k ∉ V := (hF _ (Finset.mem_toList.mp (List.getElem_mem _))).1
    have hdot_k : f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) = false := by
      have hswap : f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) =
          f2Dot (fun i => f2Dot coeff (fun t => W t i)) (fun i => A i k) := by
        have ht := f2Dot_transpose_linear (fun i t => W t i) (fun i => A i k) coeff
        have h1 : f2Dot (fun i => A i k) (f2MatVec (fun i t => W t i) coeff) =
            f2Dot (fun i => f2Dot coeff (fun t => W t i)) (fun i => A i k) := by
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          refine ahi_xorList_congr fun i _ => ?_
          dsimp only [f2MatVec]
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList, Bool.and_comm]
          congr 1
          exact ahi_xorList_congr fun t _ => Bool.and_comm _ _
        have h2 : f2Dot coeff (fun t => f2Dot (fun i => A i k) (fun i => W t i)) =
            f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) := by
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          refine ahi_xorList_congr fun t _ => ?_
          congr 1
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          exact ahi_xorList_congr fun i _ => Bool.and_comm _ _
        rw [← h1, ← h2, ht]
      rw [hswap]
      have hzero_fn : (fun i => f2Dot coeff (fun t => W t i)) = (fun _ => false) := funext hzero
      rw [hzero_fn, f2Dot_eq_xorList]
      exact (ahi_xorList_congr fun _ _ => Bool.false_and _).trans (ahi_xorList_const_false _)
    have hcol_k : (fun t : Fin sL.length => f2Dot (W t) (fun i => A i k)) =
        (fun t => decide (t = t₀)) := by
      funext t
      rw [hW_dot t k hk_nin]
      have heq : (k = sL[t.val]) ↔ t = t₀ :=
        ⟨fun h => Fin.ext ((List.Nodup.getElem_inj_iff hsL_nd).mp h.symm), fun h => h ▸ rfl⟩
      exact decide_eq_decide.mpr heq
    rw [hcol_k, f2Dot_eq_xorList,
      ahi_xorList_point_decide coeff t₀ (List.nodup_finRange sL.length) (List.mem_finRange t₀)] at hdot_k
    exact hdot_k
  obtain ⟨coeff, hhw⟩ := exists_row_comb_high_weight W hli
  let uBig : Fin m → Bool := fun i => f2Dot coeff (fun t => W t i)
  let IBig : Finset (Fin m) := Finset.univ.filter fun i => uBig i = true
  have hIBig_sub : IBig ⊆ Q := by
    intro i hi
    have hu_t : f2Dot coeff (fun t => W t i) = true := (Finset.mem_filter.mp hi).2
    by_contra hiQ
    have hall0 : ∀ t : Fin sL.length, W t i = false := fun t =>
      Bool.eq_false_iff.mpr fun ht => hiQ (hW_Q t i ht)
    have hdot0 : f2Dot coeff (fun t => W t i) = false := by
      rw [f2Dot_eq_xorList]
      exact (ahi_xorList_congr fun t _ => by rw [hall0 t, Bool.and_false]).trans
        (ahi_xorList_const_false _)
    rw [hdot0] at hu_t; cases hu_t
  have hIBig_card_le : IBig.card ≤ r := le_trans (Finset.card_le_card hIBig_sub) hQr
  have hs_le_IBig : F.card ≤ IBig.card := hsL_len ▸ hhw
  have hexp_IBig := hexp IBig.toList (Finset.nodup_toList IBig)
    (by rw [Finset.length_toList]; exact hIBig_card_le)
  rw [Finset.length_toList] at hexp_IBig
  have huniq_sub : (uniqueNeighbors A IBig.toList).toFinset ⊆ V ∪ F := by
    intro k hk
    rw [List.mem_toFinset] at hk
    by_cases hkV : k ∈ V
    · exact Finset.mem_union_left F hkV
    · refine Finset.mem_union_right V ?_
      obtain ⟨i₀, hi₀_mem, hAi₀, hother, _⟩ := uniqueNeighbor_unique_row A hk
      have hxor_u : f2Dot uBig (fun i => A i k) = true := by
        have hsplit : f2Dot uBig (fun i => A i k) = xorList (fun i => A i k) IBig.toList := by
          rw [f2Dot_eq_xorList, ← ahi_xorList_filter_eq]
          refine ahi_xorList_perm _
            ((List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _)
              (Finset.nodup_toList IBig)).mpr fun i => ?_)
          simp [IBig, List.mem_filter, List.mem_finRange]
        rw [hsplit]
        have hsing : ∀ (l : List (Fin m)), l.Nodup → i₀ ∈ l →
            (∀ y ∈ l, y ≠ i₀ → A y k = false) →
            xorList (fun i => A i k) l = A i₀ k := by
          intro l hnd hi₀l ho
          induction l with
          | nil => cases hi₀l
          | cons i is ih =>
              obtain ⟨hi_nin, his_nd⟩ := List.nodup_cons.mp hnd
              rw [xorList]
              rcases List.mem_cons.mp hi₀l with rfl | his
              · have hz : xorList (fun j => A j k) is = false := by
                  have hc : xorList (fun j => A j k) is = xorList (fun _ => false) is :=
                    ahi_xorList_congr fun y hy =>
                      ho y (List.mem_cons_of_mem _ hy) fun heq => hi_nin (heq ▸ hy)
                  rw [hc, ahi_xorList_const_false]
                rw [hz, Bool.xor_false]
              · have hne : i ≠ i₀ := fun heq => hi_nin (heq ▸ his)
                rw [ho i List.mem_cons_self hne, Bool.false_xor,
                  ih his_nd his fun y hy => ho y (List.mem_cons_of_mem i hy)]
        rw [hsing IBig.toList (Finset.nodup_toList IBig) hi₀_mem hother, hAi₀]
      have hswap2 : f2Dot uBig (fun i => A i k) =
          f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) := by
        have ht := f2Dot_transpose_linear (fun i t => W t i) (fun i => A i k) coeff
        have h1 : f2Dot (fun i => A i k) (f2MatVec (fun i t => W t i) coeff) =
            f2Dot uBig (fun i => A i k) := by
          dsimp only [uBig, f2MatVec]
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          refine ahi_xorList_congr fun i _ => ?_
          dsimp only [f2MatVec]
          rw [Bool.and_comm, f2Dot_eq_xorList, f2Dot_eq_xorList]
          congr 1
          exact ahi_xorList_congr fun t _ => Bool.and_comm _ _
        have h2 : f2Dot coeff (fun t => f2Dot (fun i => A i k) (fun i => W t i)) =
            f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) := by
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          refine ahi_xorList_congr fun t _ => ?_
          congr 1
          rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
          exact ahi_xorList_congr fun i _ => Bool.and_comm _ _
        rw [← h1, ← h2, ht]
      rw [hswap2] at hxor_u
      have hcol_k : ∀ t : Fin sL.length, f2Dot (W t) (fun i => A i k) = decide (k = sL[t.val]) :=
        fun t => hW_dot t k hkV
      have hex_t : ∃ t : Fin sL.length, coeff t = true ∧ k = sL[t.val] := by
        by_contra hnone
        have hzero : f2Dot coeff (fun t => f2Dot (W t) (fun i => A i k)) = false := by
          rw [f2Dot_eq_xorList]
          refine (ahi_xorList_congr fun t _ => ?_).trans (ahi_xorList_const_false _)
          rw [hcol_k t]
          by_cases hct : coeff t = true ∧ k = sL[t.val]
          · exact False.elim (hnone ⟨t, hct⟩)
          · cases hco : coeff t <;> cases hdec : decide (k = sL[t.val]) <;> simp_all
        rw [hzero] at hxor_u; cases hxor_u
      obtain ⟨t, _, hk_eq⟩ := hex_t
      rw [hk_eq]
      exact Finset.mem_toList.mp (List.getElem_mem _)
  have huniq_card : (uniqueNeighbors A IBig.toList).length ≤ V.card + F.card := by
    calc (uniqueNeighbors A IBig.toList).length
        = (uniqueNeighbors A IBig.toList).toFinset.card :=
          (List.toFinset_card_of_nodup (uniqueNeighbors_nodup A IBig.toList)).symm
      _ ≤ (V ∪ F).card := Finset.card_le_card huniq_sub
      _ ≤ V.card + F.card := Finset.card_union_le V F
  have hmul_le : c * F.card ≤ c * IBig.card := Nat.mul_le_mul_left c hs_le_IBig
  have hcomb : c * F.card ≤ V.card + F.card := le_trans hmul_le (le_trans hexp_IBig huniq_card)
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-! ## Section 4: `unitRows`, `greedyExpandCore`, & `planted_wrong_branch_dagRes_exp_lb` -/

/-- Finset of rows of `A` having at most `1` unassigned variable under partial assignment `ρ`. -/
def unitRows {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n) : Finset (Fin m) :=
  Finset.univ.filter fun i => ((rowSupport A i).filter (fun j => (ρ j).isNone)).length ≤ 1

/-- `unitRows A ρ` grows monotonically when partial assignment `ρ` is extended. -/
theorem unitRows_assignSet_subset {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n)
    (v : Fin n) (b : Bool) : unitRows A ρ ⊆ unitRows A (assignSet ρ v b) := by
  intro i hi
  simp only [unitRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hsub : ∀ l : List (Fin n),
      (l.filter (fun j => ((assignSet ρ v b) j).isNone)).length ≤
        (l.filter (fun j => (ρ j).isNone)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hxv : x = v
        · subst hxv; simp only [assignSet_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          cases (ρ x).isNone <;> simp <;> omega
        · rw [assignSet_ne ρ hxv b]
          cases (ρ x).isNone <;> simp <;> omega
  exact le_trans (hsub (rowSupport A i)) hi

/-- **Boundary Bound on `unitRows A ρ` (`unitRows_card_bound`):**
in any `(r, c)`-boundary expander `A` (`2 ≤ c`), if `(domFinset ρ).card < (c - 1) * r`, then
`(unitRows A ρ).card < r` and `(c - 1) * (unitRows A ρ).card ≤ (domFinset ρ).card`. -/
theorem unitRows_card_bound {m n r c : Nat} (A : F2Matrix m n) (hexp : IsBoundaryExpander A r c)
    (_hc : 2 ≤ c) (ρ : PartialAssign n) (hV : (domFinset ρ).card < (c - 1) * r) :
    (unitRows A ρ).card < r ∧ (c - 1) * (unitRows A ρ).card ≤ (domFinset ρ).card := by
  classical
  have hbound_I : ∀ I : Finset (Fin m), I ⊆ unitRows A ρ → I.card ≤ r →
      (c - 1) * I.card ≤ (domFinset ρ).card := by
    intro I hIU hIr
    have hexp_I := hexp I.toList (Finset.nodup_toList I) (by rw [Finset.length_toList]; exact hIr)
    rw [Finset.length_toList] at hexp_I
    let U := (uniqueNeighbors A I.toList).toFinset
    have hU_card : U.card = (uniqueNeighbors A I.toList).length :=
      List.toFinset_card_of_nodup (uniqueNeighbors_nodup A I.toList)
    have hsplit : U.card ≤ (U ∩ domFinset ρ).card + (U \ domFinset ρ).card := by
      have hsub : U ⊆ (U ∩ domFinset ρ) ∪ (U \ domFinset ρ) := fun j hj => by
        by_cases hd : j ∈ domFinset ρ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hd⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hUV : (U ∩ domFinset ρ).card ≤ (domFinset ρ).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hU_diff : (U \ domFinset ρ).card ≤ I.card := by
      have hinj : ∀ j₁ ∈ U \ domFinset ρ, ∀ j₂ ∈ U \ domFinset ρ,
          uniqueRowOf A I.toList j₁ = uniqueRowOf A I.toList j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        obtain ⟨hj₁U, hj₁V⟩ := Finset.mem_sdiff.mp hj₁
        obtain ⟨hj₂U, _⟩ := Finset.mem_sdiff.mp hj₂
        obtain ⟨i₁, hi₁I, hA₁, _, hu₁⟩ := uniqueNeighbor_unique_row A (List.mem_toFinset.mp hj₁U)
        obtain ⟨i₂, hi₂I, hA₂, _, hu₂⟩ := uniqueNeighbor_unique_row A (List.mem_toFinset.mp hj₂U)
        rw [hu₁, hu₂] at heq
        have hi_eq : i₁ = i₂ := Option.some.inj heq
        subst hi_eq
        have hi₁_unit : i₁ ∈ unitRows A ρ := hIU (Finset.mem_toList.mp hi₁I)
        have hlen1 : ((rowSupport A i₁).filter (fun j => (ρ j).isNone)).length ≤ 1 :=
          (Finset.mem_filter.mp hi₁_unit).2
        have hj₁_in : j₁ ∈ (rowSupport A i₁).filter (fun j => (ρ j).isNone) :=
          List.mem_filter.mpr ⟨(mem_rowSupport_iff A i₁ j₁).mpr hA₁, by
            by_contra hnot
            apply hj₁V
            rw [mem_domFinset_iff]
            cases hρ : ρ j₁ <;> simp_all⟩
        have hj₂_in : j₂ ∈ (rowSupport A i₁).filter (fun j => (ρ j).isNone) :=
          List.mem_filter.mpr ⟨(mem_rowSupport_iff A i₁ j₂).mpr hA₂, by
            by_contra hnot
            apply (Finset.mem_sdiff.mp hj₂).2
            rw [mem_domFinset_iff]
            cases hρ : ρ j₂ <;> simp_all⟩
        by_contra hne
        have h2 : 2 ≤ ((rowSupport A i₁).filter (fun j => (ρ j).isNone)).length := by
          have hsub : ∀ x ∈ [j₁, j₂], x ∈ (rowSupport A i₁).filter (fun j => (ρ j).isNone) := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact hj₁_in
            · obtain rfl := List.mem_singleton.mp hx2; exact hj₂_in
          exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (by simp [hne]) hsub
        omega
      have himg : (U \ domFinset ρ).image (uniqueRowOf A I.toList) ⊆ I.image some := by
        intro o ho
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
        have hjU : j ∈ uniqueNeighbors A I.toList :=
          List.mem_toFinset.mp (Finset.mem_sdiff.mp hj).1
        obtain ⟨i₀, hi₀I, _, _, hu⟩ := uniqueNeighbor_unique_row A hjU
        rw [hu]
        exact Finset.mem_image.mpr ⟨i₀, Finset.mem_toList.mp hi₀I, rfl⟩
      calc (U \ domFinset ρ).card
          = ((U \ domFinset ρ).image (uniqueRowOf A I.toList)).card :=
            (Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)).symm
        _ ≤ (I.image some).card := Finset.card_le_card himg
        _ ≤ I.card := Finset.card_image_le
    rw [← hU_card] at hexp_I
    have hcomb : c * I.card ≤ (domFinset ρ).card + I.card := by omega
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hlt_r : (unitRows A ρ).card < r := by
    by_contra hge
    have hr_le : r ≤ (unitRows A ρ).card := Nat.le_of_not_lt hge
    obtain ⟨I, hIU, hIr⟩ := Finset.exists_subset_card_eq hr_le
    have h1 := hbound_I I hIU (le_of_eq hIr)
    rw [hIr] at h1
    omega
  exact ⟨hlt_r, hbound_I (unitRows A ρ) (Finset.Subset.refl _) (Nat.le_of_lt hlt_r)⟩

/-- Finset of columns adjacent to row subset `I : Finset (Fin m)` in `A`. -/
noncomputable def neighborsFinset {m n : Nat} (A : F2Matrix m n) (I : Finset (Fin m)) : Finset (Fin n) :=
  (neighbors A I.toList).toFinset

/-- Membership characterization for `neighborsFinset A I`. -/
@[simp] theorem mem_neighborsFinset_iff {m n : Nat} (A : F2Matrix m n) (I : Finset (Fin m))
    (j : Fin n) : j ∈ neighborsFinset A I ↔ ∃ i ∈ I, A i j = true := by
  simp [neighborsFinset, mem_neighbors_iff]

/-- Greedy maximal non-expanding core extending `I₀` up to size `r` relative to `V`. -/
noncomputable def greedyExpandCore {m n : Nat} (A : F2Matrix m n) (V : Finset (Fin n))
    (I₀ : Finset (Fin m)) (r : Nat) : Finset (Fin m) :=
  let feas : Finset (Finset (Fin m)) := Finset.univ.filter fun I =>
    I₀ ⊆ I ∧ I.card ≤ r ∧ 2 * ((neighborsFinset A I) \ V).card ≤ 9 * I.card
  if hne : feas.Nonempty then Classical.choose (Finset.exists_max_image feas Finset.card hne)
  else I₀

/-- **Maximal Non-Expanding Core Specification (`greedyExpandCore_spec`):**
if `I₀` is feasible (`I₀.card ≤ r` and `2 * |N(I₀) \ V| ≤ 9 * |I₀|`), `A` has row weight `≤ 9`
and `(r, 6)`-vertex expansion, and `V.card ≤ r / 2`, then `I* := greedyExpandCore A V I₀ r`
satisfies `I₀ ⊆ I*`, `3 * I*.card ≤ 2 * V.card` (hence `I*.card ≤ r / 3`), and every disjoint
row subset `J` (`1 ≤ |J| ≤ r / 2`) has at least `(3 * |J| + 1) / 2` unique neighbors outside
`V ∪ N(I*)`. -/
theorem greedyExpandCore_spec {m n r : Nat} (A : F2Matrix m n)
    (hwt : HasBoundedRowWeight A 9) (hv : IsVertexExpander A r 6)
    (V : Finset (Fin n)) (hVr : V.card ≤ r / 2) (I₀ : Finset (Fin m))
    (hI₀_r : I₀.card ≤ r) (hI₀_e : 2 * ((neighborsFinset A I₀) \ V).card ≤ 9 * I₀.card) :
    let IStar := greedyExpandCore A V I₀ r
    I₀ ⊆ IStar ∧
    IStar.card ≤ r ∧
    2 * ((neighborsFinset A IStar) \ V).card ≤ 9 * IStar.card ∧
    3 * IStar.card ≤ 2 * V.card ∧
    (∀ J : List (Fin m), J.Nodup → 1 ≤ J.length → J.length ≤ r / 2 →
      (∀ i ∈ J, i ∉ IStar) →
      (3 * J.length + 1) / 2 ≤
        ((uniqueNeighbors A J).filter fun j =>
          decide (j ∉ V ∧ j ∉ neighborsFinset A IStar)).length) := by
  classical
  let feas : Finset (Finset (Fin m)) := Finset.univ.filter fun I =>
    I₀ ⊆ I ∧ I.card ≤ r ∧ 2 * ((neighborsFinset A I) \ V).card ≤ 9 * I.card
  have hne : feas.Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _,
    hI₀_r, hI₀_e⟩⟩
  let IStar := greedyExpandCore A V I₀ r
  have hIStar_eq : IStar = Classical.choose (Finset.exists_max_image feas Finset.card hne) := by
    dsimp only [IStar, greedyExpandCore]
    split_ifs with h
    · rfl
    · exact False.elim (h hne)
  have hspec := hIStar_eq ▸ Classical.choose_spec (Finset.exists_max_image feas Finset.card hne)
  obtain ⟨hmem_I, hmax_I⟩ := hspec
  obtain ⟨_, hI0_sub, hI_r, hI_e⟩ := Finset.mem_filter.mp hmem_I
  have h32 : 3 * IStar.card ≤ 2 * V.card := by
    have hv_I := hv IStar.toList (Finset.nodup_toList IStar) (by rw [Finset.length_toList]; exact hI_r)
    rw [Finset.length_toList] at hv_I
    have hN_eq : (neighborsFinset A IStar).card = (neighbors A IStar.toList).length :=
      List.toFinset_card_of_nodup (neighbors_nodup A IStar.toList)
    have hsplit : (neighborsFinset A IStar).card ≤ V.card + ((neighborsFinset A IStar) \ V).card := by
      have hsub : neighborsFinset A IStar ⊆ V ∪ ((neighborsFinset A IStar) \ V) := fun j hj => by
        by_cases hjV : j ∈ V
        · exact Finset.mem_union_left _ hjV
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hjV⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  refine ⟨hI0_sub, hI_r, hI_e, h32, fun J hJ_nd hJ_pos hJ_len hJ_disj => ?_⟩
  let Jfin := J.toFinset
  have hJfin_card : Jfin.card = J.length := List.toFinset_card_of_nodup hJ_nd
  have hdisj_IJ : Disjoint IStar Jfin := Finset.disjoint_left.mpr fun i hiI hiJ =>
    hJ_disj i (List.mem_toFinset.mp hiJ) hiI
  let IJ := IStar ∪ Jfin
  have hIJ_card : IJ.card = IStar.card + J.length := by
    rw [Finset.card_union_of_disjoint hdisj_IJ, hJfin_card]
  have hIJ_r : IJ.card ≤ r := by rw [hIJ_card]; omega
  have hIJ_lt : IStar.card < IJ.card := by rw [hIJ_card]; omega
  have hIJ_not_feas : IJ ∉ feas := fun hfeas => by
    have hle := hmax_I IJ hfeas
    omega
  have hIJ_sub : I₀ ⊆ IJ := Finset.Subset.trans hI0_sub Finset.subset_union_left
  have hIJ_gt : 9 * IJ.card < 2 * ((neighborsFinset A IJ) \ V).card := by
    by_contra hle
    exact hIJ_not_feas (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIJ_sub, hIJ_r, Nat.le_of_not_lt hle⟩)
  have hN_union : (neighborsFinset A IJ) \ V ⊆
      ((neighborsFinset A IStar) \ V) ∪ ((neighborsFinset A Jfin) \ (V ∪ neighborsFinset A IStar)) := by
    intro j hj
    obtain ⟨hjN, hjV⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i, hiIJ, hAij⟩ := (mem_neighborsFinset_iff A IJ j).mp hjN
    by_cases hjNI : j ∈ neighborsFinset A IStar
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjNI, hjV⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩)
      · rcases Finset.mem_union.mp hiIJ with hiI | hiJ
        · exact False.elim (hjNI ((mem_neighborsFinset_iff A IStar j).mpr ⟨i, hiI, hAij⟩))
        · exact (mem_neighborsFinset_iff A Jfin j).mpr ⟨i, hiJ, hAij⟩
      · rcases Finset.mem_union.mp hm with h1 | h2
        · exact hjV h1
        · exact hjNI h2
  have hN_card_sub : ((neighborsFinset A IJ) \ V).card ≤
      ((neighborsFinset A IStar) \ V).card +
      ((neighborsFinset A Jfin) \ (V ∪ neighborsFinset A IStar)).card :=
    le_trans (Finset.card_le_card hN_union) (Finset.card_union_le _ _)
  let W := V ∪ neighborsFinset A IStar
  let NJ := neighborsFinset A Jfin
  let M' := (NJ \ W).card
  have hM'_eq : ((neighborsFinset A Jfin) \ (V ∪ neighborsFinset A IStar)).card = M' := rfl
  have hM'_gt : 9 * J.length < 2 * M' := by
    rw [hIJ_card] at hIJ_gt
    rw [hM'_eq] at hN_card_sub
    omega
  have hv_J : 6 * J.length ≤ NJ.card := by
    have h1 := hv J hJ_nd (by omega : J.length ≤ r)
    have hN_set : NJ = (neighbors A J).toFinset := by
      ext j; simp only [NJ, mem_neighborsFinset_iff, List.mem_toFinset, mem_neighbors_iff, Jfin]
    rw [hN_set, List.toFinset_card_of_nodup (neighbors_nodup A J)]
    exact h1
  let a' := (NJ ∩ W).card
  have hNJ_part : NJ.card = a' + M' := by
    have hdisj : Disjoint (NJ ∩ W) (NJ \ W) := Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hun : (NJ ∩ W) ∪ (NJ \ W) = NJ := by
      ext j; by_cases hjW : j ∈ W <;> simp [hjW]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  let Uout := (uniqueNeighbors A J).filter fun j => decide (j ∉ V ∧ j ∉ neighborsFinset A IStar)
  let B := Uout.length
  have hdeg_sum : a' + B + 2 * (M' - B) ≤ 9 * J.length ∧ B ≤ M' := by
    have hsum_row : ((J.map fun i => (rowSupport A i).length).sum) ≤ 9 * J.length := by
      clear * - hwt
      induction J with
      | nil => simp
      | cons i is ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have := hwt i; omega
    rw [sum_rowSupport_eq_sum_colDegIn] at hsum_row
    have hfin_sum : ((List.finRange n).map (colDegIn A J)).sum =
        ∑ j : Fin n, colDegIn A J j := by
      clear * -
      have h1 : ∀ l : List (Fin n), l.Nodup →
          (l.map (colDegIn A J)).sum = ∑ j ∈ l.toFinset, colDegIn A J j := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons,
              Finset.sum_insert (fun hm => hx_nin (List.mem_toFinset.mp hm)), ih hxs_nd]
      simpa [List.toFinset_finRange] using h1 (List.finRange n) (List.nodup_finRange n)
    rw [hfin_sum] at hsum_row
    let UoutFin := Uout.toFinset
    have hUout_card : UoutFin.card = B :=
      List.toFinset_card_of_nodup ((uniqueNeighbors_nodup A J).filter _)
    have hU_sub : UoutFin ⊆ NJ \ W := by
      intro j hj
      have hjU : j ∈ uniqueNeighbors A J ∧ j ∉ V ∧ j ∉ neighborsFinset A IStar := by
        simpa [UoutFin, Uout, List.mem_filter] using hj
      refine Finset.mem_sdiff.mpr ⟨?_, fun hm => by
        rcases Finset.mem_union.mp hm with hV | hN
        · exact hjU.2.1 hV
        · exact hjU.2.2 hN⟩
      exact (mem_neighborsFinset_iff A Jfin j).mpr (by
        have hm := uniqueNeighbors_subset_neighbors A J hjU.1
        rw [mem_neighbors_iff] at hm
        obtain ⟨i, hiJ, hAij⟩ := hm
        exact ⟨i, List.mem_toFinset.mpr hiJ, hAij⟩)
    have hB_le_M' : B ≤ M' := by rw [← hUout_card]; exact Finset.card_le_card hU_sub
    have hdisj_U : Disjoint (NJ ∩ W) (NJ \ W) := Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    let NonUniq := (NJ \ W) \ UoutFin
    have hdisj_UB : Disjoint UoutFin NonUniq := Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 h1
    have hun_UB : UoutFin ∪ NonUniq = NJ \ W := Finset.union_sdiff_of_subset hU_sub
    have hNonUniq_card : NonUniq.card = M' - B := by
      have := Finset.card_union_of_disjoint hdisj_UB
      rw [hun_UB, hUout_card] at this
      omega
    have hdisj_all : Disjoint (NJ ∩ W) (UoutFin ∪ NonUniq) := by
      rw [hun_UB]; exact hdisj_U
    have hsub_tot : ((NJ ∩ W) ∪ (UoutFin ∪ NonUniq)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg (f := colDegIn A J) hsub_tot
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj_all, Finset.sum_union hdisj_UB] at hsum_sub
    have ha_lb : a' ≤ ∑ j ∈ NJ ∩ W, colDegIn A J j := by
      calc a' = ∑ _j ∈ NJ ∩ W, 1 := by simp [a']
        _ ≤ ∑ j ∈ NJ ∩ W, colDegIn A J j := Finset.sum_le_sum fun j hj => by
            obtain ⟨i, hiJ, hAij⟩ := (mem_neighborsFinset_iff A Jfin j).mp
              (Finset.mem_inter.mp hj).1
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_toFinset.mp hiJ, hAij⟩)
    have hB_lb : B ≤ ∑ j ∈ UoutFin, colDegIn A J j := by
      calc B = ∑ _j ∈ UoutFin, 1 := by simp [B, hUout_card]
        _ ≤ ∑ j ∈ UoutFin, colDegIn A J j := Finset.sum_le_sum fun j hj => by
            have hjU : j ∈ uniqueNeighbors A J :=
              (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
            rw [mem_uniqueNeighbors_iff] at hjU
            omega
    have hNU_lb : 2 * (M' - B) ≤ ∑ j ∈ NonUniq, colDegIn A J j := by
      calc 2 * (M' - B) = ∑ _j ∈ NonUniq, 2 := by
            rw [Finset.sum_const, hNonUniq_card, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ NonUniq, colDegIn A J j := Finset.sum_le_sum fun j hj => by
            obtain ⟨hjNW, hj_nin⟩ := Finset.mem_sdiff.mp hj
            obtain ⟨hjN, hjW⟩ := Finset.mem_sdiff.mp hjNW
            obtain ⟨i, hiJ, hAij⟩ := (mem_neighborsFinset_iff A Jfin j).mp hjN
            have hge1 : 1 ≤ colDegIn A J j :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_toFinset.mp hiJ, hAij⟩)
            have hne1 : colDegIn A J j ≠ 1 := fun heq1 => by
              apply hj_nin
              rw [List.mem_toFinset]
              refine List.mem_filter.mpr ⟨(mem_uniqueNeighbors_iff A J j).mpr heq1, ?_⟩
              simp only [decide_eq_true_eq]
              exact ⟨fun hV => hjW (Finset.mem_union_left _ hV),
                fun hN => hjW (Finset.mem_union_right _ hN)⟩
            omega
    exact ⟨by omega, hB_le_M'⟩
  have hB_eq : ((uniqueNeighbors A J).filter fun j =>
      decide (j ∉ V ∧ j ∉ neighborsFinset A IStar)).length = B := rfl
  rw [hB_eq]
  have hdeg_lin : a' + 2 * M' ≤ 9 * J.length + B := by omega
  have ha_lt_B : a' + 1 ≤ B := by omega
  have hsumB : 3 * J.length ≤ a' + B := by omega
  omega

/-- **Main Hardness Engine (`planted_wrong_branch_dagRes_exp_lb`):**
for any full-column-rank `(r, 6)`-vertex expander `A` (`36 ≤ r`) of row weight `≤ 9`, any planted
assignment `αStar`, any partial assignment `ρ` consistent with `αStar` with
`(domFinset ρ).card ≤ r / 2`, any greedy maximal non-expanding core extending `I₀`, and any
unassigned variable `v` outside `ForcedVar A (domFinset ρ) IStar`, setting `v ← ¬αStar(v)` produces
an unsatisfiable residual CNF forcing `DAGRes` width `≥ r / 4 + 1`, `DAGRes` size
`≥ 2 ^ ((r / 4 + 1 - 9) ^ 2 / (8 * n))`, `TreeRes` size & leaves `≥ 2 ^ (r / 4 + 1 - 9)`, and
every failed `DPLLSatTree` step count `≥ 2 ^ (r / 4 + 1 - 9)`. -/
theorem planted_wrong_branch_dagRes_exp_lb {m n r : Nat} (A : F2Matrix m n)
    (hinj : Function.Injective (f2MatVec A))
    (hwt : HasBoundedRowWeight A 9) (hv : IsVertexExpander A r 6) (hr : 36 ≤ r)
    (αStar : Assignment n) (ρ : PartialAssign n) (hag : assignAgrees αStar ρ)
    (hVr : (domFinset ρ).card ≤ r / 2) (I₀ : Finset (Fin m))
    (hI₀_r : I₀.card ≤ r) (hI₀_e : 2 * ((neighborsFinset A I₀) \ (domFinset ρ)).card ≤ 9 * I₀.card)
    (v : Fin n) (hv_none : ρ v = none)
    (hvf : ¬ ForcedVar A (domFinset ρ) (greedyExpandCore A (domFinset ρ) I₀ r) v) :
    let ρSub := assignSet ρ v (!(αStar v))
    let cnfSub := restrictCNF ρSub (plantedLinearCNF A αStar)
    cnfSub.Unsatisfiable ∧
    (∀ π : DAGResProof cnfSub, r / 4 + 1 ≤ π.width ∧
      2 ^ ((r / 4 + 1 - 9) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ tr : TreeResProof cnfSub, 2 ^ (r / 4 + 1 - 9) ≤ tr.tree.leaves ∧
      2 ^ (r / 4 + 1 - 9) ≤ tr.tree.size) ∧
    (∀ sub : DPLLSatTree n, sub.isValid (plantedLinearCNF A αStar) ρSub = true →
      sub.result = false → 2 ^ (r / 4 + 1 - 9) ≤ sub.steps) := by
  classical
  intro ρSub cnfSub
  have hunsat : cnfSub.Unsatisfiable := by
    rw [restrictCNF_unsat_iff]
    intro a hag_sub
    cases hev : (plantedLinearCNF A αStar).eval a with
    | false => rfl
    | true =>
        exfalso
        have ha_eq : a = αStar := plantedLinearCNF_unique_sat hinj hev
        have hav : a v = !(αStar v) := hag_sub v (!(αStar v)) (assignSet_self ρ v (!(αStar v)))
        rw [ha_eq] at hav
        cases hbv : αStar v <;> simp [hbv] at hav
  let V := domFinset ρ
  let IStar := greedyExpandCore A V I₀ r
  obtain ⟨_, hI_r, hI_e, hI32, hJ_exp⟩ := greedyExpandCore_spec A hwt hv V hVr I₀ hI₀_r hI₀_e
  obtain ⟨z, hzV, hzI, hzv⟩ := not_forcedVar_exists_flip A V IStar v hvf
  let a₀ : Assignment n := fun k => xor (αStar k) (z k)
  have ha₀_ag : assignAgrees a₀ ρSub := by
    rw [assignAgrees_assignSet_iff hv_none]
    refine ⟨fun u b hu => ?_, ?_⟩
    · have hzu : z u = false := hzV u ((mem_domFinset_iff ρ u).mpr (by rw [hu]; rfl))
      dsimp only [a₀]; rw [hzu, Bool.xor_false]; exact hag u b hu
    · dsimp only [a₀]; rw [hzv]; cases αStar v <;> rfl
  have ha₀_I : ∀ i ∈ IStar, f2Dot (A i) a₀ = f2MatVec A αStar i := by
    intro i hi
    have hlin : f2Dot (A i) a₀ = xor (f2Dot (A i) αStar) (f2Dot (A i) z) := by
      dsimp only [a₀]
      rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
      refine ahi_xorList_congr fun k _ => ?_
      cases A i k <;> cases αStar k <;> cases z k <;> rfl
    rw [hlin, hzI i hi, Bool.xor_false]; rfl
  let remRows : List (Fin m) := (List.finRange m).filter (fun i => decide (i ∉ IStar))
  let remCols : List (Fin n) := (List.finRange n).filter
    (fun j => decide (j ∉ V ∧ j ∉ neighborsFinset A IStar ∧ j ≠ v))
  have hremRows_nd : remRows.Nodup := (List.nodup_finRange m).filter _
  have hremCols_nd : remCols.Nodup := (List.nodup_finRange n).filter _
  let mat' : F2Matrix remRows.length remCols.length :=
    fun ri ci => A (remRows[ri.val]'ri.isLt) (remCols[ci.val]'ci.isLt)
  have hbound' : IsBoundaryExpander mat' (r / 2) 1 := by
    intro I' hI'_nd hI'_len
    by_cases hI'0 : I' = []
    · subst hI'0; simp
    let J : List (Fin m) := I'.map fun ri => remRows[ri.val]'ri.isLt
    have hJ_nd : J.Nodup := hI'_nd.map fun ri₁ ri₂ heq =>
      Fin.ext ((List.Nodup.getElem_inj_iff hremRows_nd).mp heq)
    have hJ_len : J.length = I'.length := List.length_map _
    have hJ_pos : 1 ≤ J.length := by rw [hJ_len]; exact List.length_pos_of_ne_nil hI'0
    have hJ_disj : ∀ i ∈ J, i ∉ IStar := fun i hi => by
      obtain ⟨ri, _, rfl⟩ := List.mem_map.mp hi
      have hm := List.getElem_mem (l := remRows) ri.isLt
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have hJ_exp' := hJ_exp J hJ_nd hJ_pos (by omega : J.length ≤ r / 2) hJ_disj
    let UJ := (uniqueNeighbors A J).filter fun j =>
      decide (j ∉ V ∧ j ∉ neighborsFinset A IStar)
    let UJ_nv := UJ.filter fun j => decide (j ≠ v)
    change (3 * J.length + 1) / 2 ≤ UJ.length at hJ_exp'
    have hUJ_nv_len : UJ.length ≤ UJ_nv.length + 1 := by
      have hnd_uj : UJ.Nodup := (uniqueNeighbors_nodup A J).filter _
      have hsub_len : ∀ l : List (Fin n), l.Nodup →
          l.length ≤ (l.filter fun j => decide (j ≠ v)).length + 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons]
            by_cases hxv : x = v
            · subst hxv
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hcongr : xs.filter (fun j => decide (j ≠ x)) = xs := by
                rw [List.filter_eq_self]
                intro y hy
                exact decide_eq_true fun heq => hx_nin (heq ▸ hy)
              rw [hcongr, List.length_cons]
            · simp only [decide_eq_true hxv, ↓reduceIte, List.length_cons]
              have := ih hxs_nd
              omega
      exact hsub_len UJ hnd_uj
    have hlen_sub : I'.length ≤ UJ_nv.length := by omega
    have hinj_cols : UJ_nv.toFinset ⊆
        (uniqueNeighbors mat' I').toFinset.image (fun ci : Fin remCols.length => remCols[ci.val]'ci.isLt) := by
      intro j hj
      rw [List.mem_toFinset] at hj
      have hj_p := List.mem_filter.mp hj
      have hj_nv : j ≠ v := of_decide_eq_true hj_p.2
      have hj_u := List.mem_filter.mp hj_p.1
      have hj_uniq : j ∈ uniqueNeighbors A J := hj_u.1
      have hj_nv_ni : j ∉ V ∧ j ∉ neighborsFinset A IStar := of_decide_eq_true hj_u.2
      have hj_rem : j ∈ remCols := List.mem_filter.mpr
        ⟨List.mem_finRange j, decide_eq_true ⟨hj_nv_ni.1, hj_nv_ni.2, hj_nv⟩⟩
      obtain ⟨ci_val, hci_lt, hci_eq⟩ := List.mem_iff_getElem.mp hj_rem
      let ci : Fin remCols.length := ⟨ci_val, hci_lt⟩
      refine Finset.mem_image.mpr ⟨ci, List.mem_toFinset.mpr ((mem_uniqueNeighbors_iff mat' I' ci).mpr ?_), hci_eq⟩
      have hdeg1 : colDegIn A J j = 1 := (mem_uniqueNeighbors_iff A J j).mp hj_uniq
      dsimp only [colDegIn, J] at hdeg1 ⊢
      rw [List.filter_map] at hdeg1
      have hcomp_eq : ((fun r => A r j) ∘ fun ri : Fin remRows.length => remRows[ri.val]'ri.isLt) =
          fun ri => mat' ri ci := by
        funext ri; simp [Function.comp, mat', ci, hci_eq]
      rw [hcomp_eq, List.length_map] at hdeg1
      exact hdeg1
    have hnd_nv : UJ_nv.Nodup := ((uniqueNeighbors_nodup A J).filter _).filter _
    have hcard_le : UJ_nv.length ≤ (uniqueNeighbors mat' I').length := by
      calc UJ_nv.length
          = UJ_nv.toFinset.card := (List.toFinset_card_of_nodup hnd_nv).symm
        _ ≤ ((uniqueNeighbors mat' I').toFinset.image
              (fun ci : Fin remCols.length => remCols[ci.val]'ci.isLt)).card :=
            Finset.card_le_card hinj_cols
        _ ≤ (uniqueNeighbors mat' I').toFinset.card := Finset.card_image_le
        _ = (uniqueNeighbors mat' I').length :=
            List.toFinset_card_of_nodup (uniqueNeighbors_nodup mat' I')
    rw [Nat.one_mul]; exact le_trans hlen_sub hcard_le
  let colMap : Fin n → Option (Fin remCols.length) := fun w =>
    (List.finRange remCols.length).find? (fun ci => decide (remCols[ci.val]'ci.isLt = w))
  have hcolMap_some : ∀ w ci, colMap w = some ci → remCols[ci.val]'ci.isLt = w := fun w ci hf =>
    of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
  have hcolMap_self : ∀ ci : Fin remCols.length, colMap (remCols[ci.val]'ci.isLt) = some ci := by
    intro ci
    cases hf : colMap (remCols[ci.val]'ci.isLt) with
    | none =>
        exfalso
        have hbad := List.find?_eq_none.mp hf ci (List.mem_finRange ci)
        simp at hbad
    | some ci' =>
        have heq := hcolMap_some (remCols[ci.val]'ci.isLt) ci' hf
        exact congrArg some (Fin.ext ((List.Nodup.getElem_inj_iff hremCols_nd).mp heq))
  have hcolMap_none_of_not_rem : ∀ w, w ∉ remCols → colMap w = none := by
    intro w hnin
    cases hf : colMap w with
    | none => rfl
    | some ci =>
        exfalso
        have heq := hcolMap_some w ci hf
        exact hnin (heq ▸ List.getElem_mem _)
  let S : ValidRowBlockSystem n remRows.length remCols.length cnfSub :=
    { Valid := fun a => assignAgrees a ρSub ∧ ∀ i ∈ IStar, f2Dot (A i) a = f2MatVec A αStar i
      RowSat := fun ri a =>
        f2Dot (A (remRows[ri.val]'ri.isLt)) a = f2MatVec A αStar (remRows[ri.val]'ri.isLt)
      mat := mat'
      r := r / 2
      cExp := 1
      blameDeg := 1
      blameCols := fun w => match colMap w with | some ci => [ci] | none => []
      blameDeg_le := fun w => by cases colMap w <;> simp
      boundary_exp := hbound'
      axiom_covered := fun c' hc' => by
        dsimp only [cnfSub, restrictCNF] at hc'
        obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨hc_in, hnf⟩ := List.mem_filter.mp hc_mem
        have hnf' : clauseFixedTrue (restrictVarMap ρSub) c = false := by simpa using hnf
        dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc_in
        obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc_in
        have heval_c' : ∀ a : Assignment n, assignAgrees a ρSub →
            f2Dot (A i) a = f2MatVec A αStar i → (restrictClause ρSub c).eval a = true := by
          intro a hag_a hdot_a
          have hrow_cnf : (parityClausesAux (rowSupport A i) (f2MatVec A αStar i)).eval a = true := by
            rw [parityClausesAux_eval]
            have hxor : xorList a (rowSupport A i) = f2Dot (A i) a := by
              rw [f2Dot_eq_xorList]
              dsimp only [rowSupport]
              rw [ahi_xorList_filter_eq (fun j => A i j) a (List.finRange n)]
            rw [hxor, hdot_a]
            exact beq_self_eq_true _
          have hc_eval : c.eval a = true := (CNF.eval_eq_true_iff _ a).mp hrow_cnf c hci
          have hag_eq : (restrictClause ρSub c).eval a = c.eval a := by
            cases hce : (restrictClause ρSub c).eval a with
            | true => exact hc_eval.symm
            | false =>
                exfalso
                obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff c a).mp hc_eval
                have hnot_fix : ρSub l.var ≠ some l.sign := fun hρl => by
                  have hft : clauseFixedTrue (restrictVarMap ρSub) c = true := by
                    dsimp only [clauseFixedTrue]
                    refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
                    simp [litFixedTrue, restrictVarMap, hρl]
                  rw [hft] at hnf'; cases hnf'
                have hnone_l : ρSub l.var = none := by
                  cases hρl : ρSub l.var with
                  | none => rfl
                  | some b =>
                      exfalso
                      have hab := hag_a l.var b hρl
                      dsimp only [Lit.eval] at hla
                      rw [hab] at hla
                      exact hnot_fix ((beq_iff_eq.mp hla) ▸ hρl)
                have hmem_l : l ∈ restrictClause ρSub c :=
                  List.mem_filterMap.mpr ⟨l, hl, by simp [restrictVarMap, hnone_l]⟩
                have hct : (restrictClause ρSub c).eval a = true :=
                  (Clause.eval_eq_true_iff _ a).mpr ⟨l, hmem_l, hla⟩
                rw [hct] at hce; cases hce
          rwa [hag_eq]
        by_cases hiI : i ∈ IStar
        · left
          intro a hval _
          exact heval_c' a hval.1 (hval.2 i hiI)
        · right
          have hi_rem : i ∈ remRows :=
            List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hiI⟩
          obtain ⟨ri_val, hri_lt, hri_eq⟩ := List.mem_iff_getElem.mp hi_rem
          refine ⟨⟨ri_val, hri_lt⟩, fun a hval ha => ?_⟩
          have hdot_a := ha ⟨ri_val, hri_lt⟩ List.mem_cons_self
          dsimp only at hdot_a
          rw [hri_eq] at hdot_a
          exact heval_c' a hval.1 hdot_a
      local_sat := fun I hI_nd hI_len => by
        let rhs' : Fin remRows.length → Bool := fun ri =>
          xor (f2MatVec A αStar (remRows[ri.val]'ri.isLt))
            (f2Dot (A (remRows[ri.val]'ri.isLt)) a₀)
        obtain ⟨x, hx⟩ := boundaryExpander_subsys_sat mat' hbound' (by decide : 1 ≤ 1) rhs' I hI_nd hI_len
        let a : Assignment n := fun w => match colMap w with
          | some ci => xor (a₀ w) (x ci)
          | none => a₀ w
        have ha_outside : ∀ w : Fin n, w ∉ remCols → a w = a₀ w := fun w hnin => by
          dsimp only [a]; rw [hcolMap_none_of_not_rem w hnin]
        refine ⟨a, ⟨?_, fun i hi => ?_⟩, fun ri hri => ?_⟩
        · intro u bu hu
          have hu_nin : u ∉ remCols := by
            intro hm
            have hprop := of_decide_eq_true (List.mem_filter.mp hm).2
            by_cases huv : u = v
            · exact hprop.2.2 huv
            · apply hprop.1
              rw [mem_domFinset_iff]
              have hu' : ρ u = some bu := by
                change assignSet ρ v (!(αStar v)) u = some bu at hu
                rwa [assignSet_ne ρ huv (!(αStar v))] at hu
              rw [hu']; rfl
          rw [ha_outside u hu_nin]
          exact ha₀_ag u bu hu
        · have hdot_eq : f2Dot (A i) a = f2Dot (A i) a₀ := by
            rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
            refine ahi_xorList_congr fun k _ => ?_
            cases hAik : A i k with
            | false => simp
            | true =>
                have hk_nin : k ∉ remCols := fun hm => by
                  have hprop := of_decide_eq_true (List.mem_filter.mp hm).2
                  exact hprop.2.1 ((mem_neighborsFinset_iff A IStar k).mpr ⟨i, hi, hAik⟩)
                rw [ha_outside k hk_nin]
          rw [hdot_eq]
          exact ha₀_I i hi
        · let i := remRows[ri.val]'ri.isLt
          have hlin : f2Dot (A i) a = xor (f2Dot (A i) a₀) (f2Dot (mat' ri) x) := by
            rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList]
            have h1 : xorList (fun k => A i k && a k) (List.finRange n) =
                xor (xorList (fun k => A i k && a₀ k) (List.finRange n))
                    (xorList (fun k => match colMap k with | some ci => A i k && x ci | none => false)
                      (List.finRange n)) := by
              rw [← ahi_xorList_xor]
              refine ahi_xorList_congr fun k _ => ?_
              dsimp only [a]
              cases colMap k with
              | none => simp
              | some ci => cases A i k <;> cases a₀ k <;> cases x ci <;> rfl
            rw [h1]
            congr 1
            have hsplit_rem : xorList (fun k => match colMap k with | some ci => A i k && x ci | none => false)
                  (List.finRange n) =
                xorList (fun k => match colMap k with | some ci => A i k && x ci | none => false)
                  ((List.finRange n).filter (fun k => decide (k ∈ remCols))) := by
              rw [ahi_xorList_filter_eq]
              refine (ahi_xorList_congr fun k _ => ?_).symm
              by_cases hk : k ∈ remCols
              · simp [hk]
              · simp [hk, hcolMap_none_of_not_rem k hk]
            have hfilt_perm : ((List.finRange n).filter (fun k => decide (k ∈ remCols))).Perm remCols := by
              refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hremCols_nd).mpr ?_
              intro k; simp [List.mem_filter, List.mem_finRange]
            have hmap_rc : remCols = (List.finRange remCols.length).map
                (fun ci : Fin remCols.length => remCols[ci.val]'ci.isLt) :=
              List.ext_getElem (by simp) fun _ _ _ => by simp
            rw [hsplit_rem, ahi_xorList_perm _ hfilt_perm]
            rw [show xorList (fun k => match colMap k with | some ci => A i k && x ci | none => false)
                remCols = xorList (fun ci : Fin remCols.length => mat' ri ci && x ci)
                (List.finRange remCols.length) from by
              let g : Fin n → Bool := fun k =>
                match colMap k with | some ci => A i k && x ci | none => false
              have hcongr_rc : xorList g remCols = xorList g
                  ((List.finRange remCols.length).map
                    (fun ci : Fin remCols.length => remCols[ci.val]'ci.isLt)) :=
                congrArg (xorList g) hmap_rc
              change xorList g remCols = _
              rw [hcongr_rc]
              have hgen : ∀ l' : List (Fin remCols.length),
                  xorList g (l'.map (fun ci : Fin remCols.length => remCols[ci.val]'ci.isLt)) =
                  xorList (fun ci => mat' ri ci && x ci) l' := by
                intro l'
                induction l' with
                | nil => rfl
                | cons ci cis ih =>
                    rw [List.map_cons, xorList, xorList]
                    simp only [g, hcolMap_self ci]
                    rw [ih]
              exact hgen (List.finRange remCols.length)]
          have hxr := hx ri hri
          change f2Dot (A i) a = f2MatVec A αStar i
          rw [hlin, hxr]
          dsimp only [rhs', i]
          cases f2MatVec A αStar (remRows[ri.val]'ri.isLt) <;>
            cases f2Dot (A (remRows[ri.val]'ri.isLt)) a₀ <;> rfl
      unique_flip_repair := fun I cj ri₀ _ hmat0 hother a hval ha_other => by
        by_cases hsat0 : f2Dot (A (remRows[ri₀.val]'ri₀.isLt)) a =
            f2MatVec A αStar (remRows[ri₀.val]'ri₀.isLt)
        · exact ⟨a, hval, fun ri hri => by
            by_cases heq : ri = ri₀
            · subst heq; exact hsat0
            · exact ha_other ri hri heq, fun w hne => False.elim (hne rfl)⟩
        · let jCol := remCols[cj.val]'cj.isLt
          have hj_prop : jCol ∉ V ∧ jCol ∉ neighborsFinset A IStar ∧ jCol ≠ v :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := remCols) cj.isLt)).2
          let a' := flipBit a jCol
          refine ⟨a', ⟨?_, fun i hi => ?_⟩, fun ri hri => ?_, fun w hw => ?_⟩
          · intro u bu hu
            have hu_ne : u ≠ jCol := fun heq => by
              subst heq
              by_cases hvj : jCol = v
              · exact hj_prop.2.2 hvj
              · apply hj_prop.1
                rw [mem_domFinset_iff]
                have hu' : ρ jCol = some bu := by
                  change assignSet ρ v (!(αStar v)) jCol = some bu at hu
                  rwa [assignSet_ne ρ hvj (!(αStar v))] at hu
                rw [hu']; rfl
            dsimp only [a']
            rw [flipBit_ne a hu_ne]
            exact hval.1 u bu hu
          · have hA0 : A i jCol = false := Bool.eq_false_iff.mpr fun ht =>
              hj_prop.2.1 ((mem_neighborsFinset_iff A IStar jCol).mpr ⟨i, hi, ht⟩)
            dsimp only [a']
            rw [f2Dot_flipBit, hA0, Bool.xor_false]
            exact hval.2 i hi
          · by_cases heq : ri = ri₀
            · subst heq
              dsimp only [a']
              rw [f2Dot_flipBit]
              have htrue : A (remRows[ri.val]'ri.isLt) jCol = true := hmat0
              rw [htrue]
              cases h1 : f2Dot (A (remRows[ri.val]'ri.isLt)) a <;>
                cases h2 : f2MatVec A αStar (remRows[ri.val]'ri.isLt) <;> simp_all
            · dsimp only [a']
              rw [f2Dot_flipBit]
              have hfalse : A (remRows[ri.val]'ri.isLt) jCol = false := hother ri hri heq
              rw [hfalse, Bool.xor_false]
              exact ha_other ri hri heq
          · by_cases hwj : w = jCol
            · subst hwj
              dsimp only [jCol]
              rw [hcolMap_self cj]
              exact List.mem_singleton_self cj
            · exfalso
              apply hw
              dsimp only [a']
              exact (flipBit_ne a hwj).symm }
  have hcnf_w : cnfWidth cnfSub ≤ 9 := by
    refine cnfWidth_le_of_all fun c' hc' => ?_
    dsimp only [cnfSub, restrictCNF] at hc'
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hc'
    have hc_in := (List.mem_filter.mp hc_mem).1
    have hc_w := clauseWidth_le_cnfWidth (n := n) (cnf := plantedLinearCNF A αStar) hc_in
    have hproj_le := clauseWidth_projClause_le (restrictVarMap ρSub) c
    have hpw := (plantedLinearCNF_props A αStar hwt).2.1
    exact le_trans hproj_le (le_trans hc_w hpw)
  have hSr : S.r = r / 2 := rfl
  have hSc : S.cExp = 1 := rfl
  have hSb : S.blameDeg = 1 := rfl
  have hdag_bound : ∀ π : DAGResProof cnfSub,
      r / 4 + 1 ≤ π.width ∧ 2 ^ ((r / 4 + 1 - 9) ^ 2 / (8 * n)) ≤ π.size := by
    intro π
    have hw := bsw_expander_width_lb S (by omega : 2 ≤ S.r) π
    have hw_div : r / 4 + 1 ≤ π.width := by
      have : S.cExp * (S.r / 2 + 1) = r / 4 + 1 := by
        rw [hSc, hSr, Nat.one_mul, Nat.div_div_eq_div_mul]
      have hbd1 : S.blameDeg * π.width = π.width := by rw [hSb, Nat.one_mul]
      omega
    have hs := bsw_dag_width_to_size (cnf := cnfSub) (w := r / 4 + 1)
      (fun π' => by
        have hw' := bsw_expander_width_lb S (by omega : 2 ≤ S.r) π'
        have : S.cExp * (S.r / 2 + 1) = r / 4 + 1 := by
          rw [hSc, hSr, Nat.one_mul, Nat.div_div_eq_div_mul]
        have hbd1 : S.blameDeg * π'.width = π'.width := by rw [hSb, Nat.one_mul]
        omega) π
    refine ⟨hw_div, le_trans (Nat.pow_le_pow_right (by decide) ?_) hs⟩
    have hsub : r / 4 + 1 - 9 ≤ r / 4 + 1 - cnfWidth cnfSub := by omega
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  have htr_bound : ∀ tr : TreeResProof cnfSub,
      2 ^ (r / 4 + 1 - 9) ≤ tr.tree.leaves ∧ 2 ^ (r / 4 + 1 - 9) ≤ tr.tree.size := by
    intro tr
    have hw_tr := bsw_tree_width_to_size (cnf := cnfSub) (w := r / 4 + 1)
      (fun tr' => by
        obtain ⟨π, _, hπw⟩ := treeRes_embeds_in_dagRes tr'
        have h := (hdag_bound π).1
        omega) tr
    refine ⟨le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hw_tr.1,
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hw_tr.2.1⟩
  refine ⟨hunsat, hdag_bound, htr_bound, fun sub hv_sub hfail => ?_⟩
  obtain ⟨_, ⟨tr, htr_lv, _⟩, _⟩ := failed_dpllSatTree_gives_res_proofs hv_sub hfail
  exact le_trans (htr_bound tr).1 htr_lv

end PNP.AHIPlantedLinearSatHardnessCore

