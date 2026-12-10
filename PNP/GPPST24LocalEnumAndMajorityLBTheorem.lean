/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.Boppana86ThresholdCollapseCore
import PNP.GPPST24TransversalTreeCore
import PNP.GPPST24MonotoneAndFullnessRecurrence

/-!
# Local Enumeration (`Enum(3, t)`), `Σ_3^3(Maj_n)` Lower Bound, and Bounded-Negative SAT (`GPPST '24`)

This module proves the main theorems of Gurumukhani, Paturi, Pudlák, Saks, and Talebanfard,
*"Local Enumeration and Majority Lower Bounds"*, *39th Computational Complexity Conference
(CCC 2024)*, LIPIcs Vol. 300, Art. 17 (`https://doi.org/10.4230/LIPIcs.CCC.2024.17`,
`https://doi.org/10.48550/arXiv.2403.09134`), combining the transversal-tree survival framework
(`PNP.GPPST24TransversalTreeCore`) and the `ℚ(√3)` recurrence bounds
(`PNP.GPPST24MonotoneAndFullnessRecurrence`):

1. **Bounded-Positive and Bounded-Negative Minimal-Assignment Enumeration (`Section 1`, `Theorem 6`):**
   - `posVarsSel` gives a valid `3`-selector for any CNF formula whose clauses each contain at
     most `3` positive literals, yielding `card_minTransversalsLe_le_MPrime_of_posVars_le`:
     `(minTransversalsLe F tMax).card ≤ MPrime (3 * tMax - n) tMax`.
   - Partitioning minimal transversals at threshold `⌊122n / 171⌋` combines `thm6_low_weight_bound`
     and `thm6_high_weight_bound` to prove `gppst24_theorem6_bounded_pos_enum` (`≤ 1.8204^n * (2n + 2)`),
     and literal complementation (`shiftCNF (fun _ => true)`) yields the dual
     `gppst24_theorem6_bounded_neg_enum` for CNFs with at most `3` negative literals per clause.

2. **Two-Phase Canonical Transversal Tree and `Enum(3, t)` (`Section 2`, `Lemma 41`, `Theorem 4`):**
   - `buildTree_canonical_spec` proves `IsKTree 3`, `CoversMinTransversals F tMax`, and `rootLabel = ∅`
     for the canonical `Section 5.1` selector `canonicalSel F (maximalMono3Disjoint F)`.
   - Phase 2 (`sigmaUpperBound_canonical_noCase1_le_G` and `sigmaUpperBound_canonical_phase2_le_H`)
     plus Phase 1 (`3^m` initial disjoint monotone branching) yield
     `gppst24_theorem4_local_enum_3` (`canonicalSigma F ≤ 3^t` for `3t ≤ n` and
     `canonicalSigma F ≤ (15982 / 10000)^n * (n + 1)` for `2t ≤ n`), together with the refined
     `7t ≤ 3n` and `2t ≤ n` bounds and XOR-shifted `Enum(3, t)` enumeration from any `α`.

3. **Depth-3 Majority Lower Bound and Hypergraph Turán `R^+(n, t, 3)` (`Section 3`, `Prop 3`, `Cor 5`):**
   - `Sigma3KCircuit n k` models depth-3 `OR-AND-OR` circuits of bottom fan-in at most `k` over
     `PNP.IPZSparsificationCore.CNF n`.
   - `gppst24_proposition3_sigma3_cover` covers all weight-`m` inputs of `Maj_{2m}` by minimum-size
     transversals of subformulas with `τ(φ) = m`.
   - `gppst24_corollary5_maj_sigma3_3_lb` proves `Σ_3^3(Maj_n) ≥ (1251 / 1000)^n / (6 * (n + 1)^2)`
     for ALL `n : ℕ`, handling odd `n = 2m + 1` cleanly via the restriction `x_{last} := true`.
   - `gppst24_turan_RPlus_three_bound` bounds the hypergraph Turán extremal count `R^+(n, t, 3)`.
-/

set_option autoImplicit false

namespace PNP.GPPST24LocalEnumAndMajorityLBTheorem

open Finset
open PNP.IPZSparsificationCore
open PNP.GPPST24TransversalTreeCore
open PNP.GPPST24MonotoneAndFullnessRecurrence
open PNP.Boppana86

/-! ## Section 1: List/Penalty Helpers, `posVarsSel`, and `Theorem 6` -/

private theorem buildTreeAux_succ' {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n))
    (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))) :
    buildTreeAux F tMax sel (fuel + 1) Q hist =
      if _ : IsTransversal F Q then .leaf Q false
      else if _ : hasBotClause F Q then .leaf Q true
      else if _ : Q.card < tMax then
        let S := sel Q hist
        let labs := finsetToSortedList S
        let hist' := hist ++ [S]
        .node Q labs.length (fun i => labs[i]) fun i =>
          let Q' := insert labs[i] Q
          if hasBotClause F Q' then .leaf Q' true else buildTreeAux F tMax sel fuel Q' hist'
      else .leaf Q false := rfl

private theorem buildTreeAux_rootLabel' {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      (buildTreeAux F tMax sel fuel Q hist).rootLabel = Q
  | 0, _, _ => rfl
  | _ + 1, _, _ => by unfold buildTreeAux; split_ifs <;> rfl

private theorem mem_finsetToSortedList' {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ finsetToSortedList S ↔ v ∈ S := by
  simp [finsetToSortedList]

private theorem finsetToSortedList_nodup' {n : ℕ} (S : Finset (Fin n)) :
    (finsetToSortedList S).Nodup :=
  (List.nodup_finRange n).filter _

private theorem length_finsetToSortedList' {n : ℕ} (S : Finset (Fin n)) :
    (finsetToSortedList S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (finsetToSortedList_nodup' S)]
  congr 1; ext v; rw [List.mem_toFinset, mem_finsetToSortedList']

private theorem image_finsetToSortedList {n : ℕ} (S : Finset (Fin n)) :
    let labs := finsetToSortedList S
    (Finset.univ : Finset (Fin labs.length)).image (fun i => labs[i]) = S := by
  intro labs
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
  · intro hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((mem_finsetToSortedList' S v).mpr hv)
    exact ⟨⟨idx, hidx⟩, rfl⟩

private theorem sum_finsetToSortedList {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    let labs := finsetToSortedList S
    (∑ i : Fin labs.length, f labs[i]) = ∑ v ∈ S, f v := by
  intro labs
  have hnod := finsetToSortedList_nodup' S
  rw [List.nodup_iff_injective_getElem] at hnod
  refine Finset.sum_bij (fun i _ => labs[i]) ?_ ?_ ?_ ?_
  · intro i _
    exact (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
  · intro i _ j _ heq
    exact hnod heq
  · intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((mem_finsetToSortedList' S v).mpr hv)
    exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- `lam` from `GPPST24TransversalTreeCore` equals `lamVal` from `GPPST24MonotoneAndFullnessRecurrence`. -/
theorem lam_eq_lamVal : lam = lamVal := rfl

private theorem edgePenalty_nonneg (occ : ℕ) : 0 ≤ edgePenalty occ := by
  unfold edgePenalty
  have hlam : 0 < lamVal := lamVal_props.1
  rw [lam_eq_lamVal]
  split_ifs <;> positivity

private theorem edgePenalty_le_one (occ : ℕ) : edgePenalty occ ≤ 1 := by
  unfold edgePenalty
  have hlam := lamVal_props
  rw [lam_eq_lamVal]
  split_ifs
  · exact pow_le_one₀ hlam.1.le hlam.2.1.le
  · exact hlam.2.1.le
  · exact le_rfl

private theorem edgePenalty_le_lamVal_of_pos {occ : ℕ} (hocc : 1 ≤ occ) :
    edgePenalty occ ≤ lamVal := by
  unfold edgePenalty
  have hlam := lamVal_props
  rw [lam_eq_lamVal]
  split_ifs with h2
  · rw [sq]
    exact mul_le_of_le_one_right hlam.1.le hlam.2.1.le
  · exact le_rfl

private theorem edgePenalty_zero : edgePenalty 0 = 1 := by
  simp [edgePenalty]

private theorem edgePenalty_one : edgePenalty 1 = lamVal := by
  simp [edgePenalty, lam_eq_lamVal]

private theorem edgePenalty_ge_two {occ : ℕ} (hocc : 2 ≤ occ) :
    edgePenalty occ = lamVal ^ 2 := by
  simp [edgePenalty, hocc, lam_eq_lamVal]

private theorem card_filter_marked_compl {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) :
    (S.filter fun x => ¬ (1 ≤ occCount hist x)).card =
      S.card - (S.filter fun x => decide (1 ≤ occCount hist x)).card := by
  have hpart := Finset.card_filter_add_card_filter_not (fun x => 1 ≤ occCount hist x) (s := S)
  have heq : (S.filter fun x => 1 ≤ occCount hist x) =
      (S.filter fun x => decide (1 ≤ occCount hist x)) := by
    ext x; simp
  rw [heq] at hpart
  omega

private theorem sum_edgePenalty_le_linear {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) :
    let m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
    (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ (m : ℝ) * lamVal + ((S.card - m : ℕ) : ℝ) := by
  intro m
  have hpt : ∀ x ∈ S, edgePenalty (occCount hist x) ≤
      if 1 ≤ occCount hist x then lamVal else 1 := fun x _ => by
    split_ifs with hx
    · exact edgePenalty_le_lamVal_of_pos hx
    · exact edgePenalty_le_one _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hm_eq : (S.filter fun x => 1 ≤ occCount hist x).card = m := by
    dsimp only [m]; congr 1; ext x; simp
  rw [hm_eq, card_filter_marked_compl]

private theorem sum_edgePenalty_MPrime_step {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) (hS1 : 1 ≤ S.card) (hS3 : S.card ≤ 3)
    {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d)
    (hwk : w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)) ≤
      3 * (d - 1)) :
    (∑ x ∈ S, edgePenalty (occCount hist x)) *
        MPrime (w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)))
          (d - 1) ≤
      MPrime w d := by
  have hb := base_order_props
  have hlam := lamVal_props
  set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
  set k := m + (3 - S.card)
  have hm_le : m ≤ S.card := Finset.card_filter_le _ _
  have hsum_le := sum_edgePenalty_le_linear S hist
  change (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ (m : ℝ) * lamVal + ((S.card - m : ℕ) : ℝ)
    at hsum_le
  have hM_nn : 0 ≤ MPrime (w - k) (d - 1) := (MPrime_pos _ _).le
  have hk_le : k ≤ 3 := by dsimp only [k]; omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with hk0 | hk1 | hk2 | hk3
  · have hm0 : m = 0 := by omega
    have hSc : S.card = 3 := by omega
    have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ 3 :=
      hsum_le.trans (by rw [hm0, hSc]; norm_num)
    rw [hk0, Nat.sub_zero] at hwk hM_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hM_nn).trans (three_mul_MPrime_pred_le hd hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A1 := by
      refine hsum_le.trans ?_
      have hSc_m : (S.card - m : ℕ) ≤ 2 := by omega
      have hm_1 : m ≤ 1 := by omega
      have hm_r : (m : ℝ) * lamVal ≤ 1 * lamVal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_1) hlam.1.le
      have hsm_r : ((S.card - m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hSc_m
      unfold A1; linarith
    rw [hk1] at hwk hM_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hM_nn).trans (A1_mul_MPrime_le hd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A2 := by
      refine hsum_le.trans ?_
      have hSc_m : (S.card - m : ℕ) ≤ 1 := by omega
      have hm_2 : m ≤ 2 := by omega
      have hm_r : (m : ℝ) * lamVal ≤ 2 * lamVal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_2) hlam.1.le
      have hsm_r : ((S.card - m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hSc_m
      unfold A2; linarith
    rw [hk2] at hwk hM_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hM_nn).trans (A2_mul_MPrime_le hd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A3 := by
      refine hsum_le.trans ?_
      have hSc_m : S.card - m = 0 := by omega
      have hm_3 : m ≤ 3 := by omega
      have hm_r : (m : ℝ) * lamVal ≤ 3 * lamVal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_3) hlam.1.le
      rw [hSc_m, Nat.cast_zero, add_zero]
      unfold A3; exact hm_r
    rw [hk3] at hM_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hM_nn).trans (A3_mul_MPrime_le hd hw)

/-- Positive-literal clause selector choosing `posVars C` for an arbitrary unsatisfied
clause `C ∈ F` (independent of ancestor history). -/
noncomputable def posVarsSel {n : ℕ} (F : CNF n) :
    Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n) :=
  open Classical in
  fun Q _ =>
    if h : ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C then posVars h.choose else ∅

/-- `posVarsSel F` is a `ValidSelector F 3` whenever every clause of `F` has at most `3`
positive literals. -/
theorem posVarsSel_validSelector {n : ℕ} {F : CNF n} (hpos : ∀ C ∈ F, (posVars C).card ≤ 3) :
    ValidSelector F 3 (posVarsSel F) := by
  classical
  intro Q _ hT _
  have hex : ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C := by
    by_contra hno
    apply hT
    intro C hCF
    by_contra hQ
    exact hno ⟨C, hCF, hQ⟩
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, ?_, hpos _ hex.choose_spec.1⟩
  unfold posVarsSel
  simp [hex]

/-- Generalized `MPrime` bound on `sigmaUpperBound` for any selector `sel` satisfying a reachability
invariant `Inv`. -/
theorem sigmaUpperBound_inv_le_MPrime {n tMax : ℕ} {F : CNF n}
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n))
    (Inv : Finset (Fin n) → List (Finset (Fin n)) → Prop)
    (hInv_step : ∀ Q hist, Inv Q hist → ¬ IsTransversal F Q → ¬ hasBotClause F Q →
      (∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C ∧ sel Q hist = posVars C ∧
        (posVars C).card ≤ 3) ∧
      ∀ v ∈ sel Q hist, Inv (insert v Q) (hist ++ [sel Q hist])) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      Inv Q hist → Q.card + fuel = tMax → Q.card = hist.length → (∀ T ∈ hist, T.card ≤ 3) →
      sigmaUpperBound (buildTreeAux F tMax sel fuel Q hist) hist ≤
        MPrime (3 * tMax - n - (shootCounters hist).2.2) fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro Q hist _ _ _ _
      simp [buildTreeAux, sigmaUpperBound, one_le_MPrime]
  | succ fuel ih =>
      intro Q hist hInv hsum hlen hhist
      rw [buildTreeAux_succ']
      split_ifs with hT hB hlt
      · simp [sigmaUpperBound, one_le_MPrime]
      · simp [sigmaUpperBound, one_le_MPrime]
      · obtain ⟨⟨C, hCF, hQ, hS, hC3⟩, hnext⟩ := hInv_step Q hist hInv hT hB
        set S := sel Q hist
        set labs := finsetToSortedList S
        set hist' := hist ++ [S]
        have hS3 : S.card ≤ 3 := hS ▸ hC3
        have hSpos : 1 ≤ S.card := by
          by_contra h0
          have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
          exact hB ⟨C, hCF, hQ, hS ▸ hSe⟩
        have hdisj : Disjoint S Q := hS ▸ posVars_disjoint_of_not_clauseHolds hQ
        have hhist' : ∀ T ∈ hist', T.card ≤ 3 := fun T hTmem => by
          rcases List.mem_append.mp hTmem with h | h
          · exact hhist T h
          · rw [List.mem_singleton] at h; subst h; exact hS3
        have hinv := shootCounters_global_invariant hist hhist
        have hinv' := shootCounters_global_invariant hist' hhist'
        have happ := shootCounters_append_singleton hist S
        dsimp only at happ
        set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
        set k := m + (3 - S.card)
        have hc22 : (shootCounters hist').2.2 = (shootCounters hist).2.2 + k := by
          change (shootCounters (hist ++ [S])).2.2 = _
          rw [happ]
          dsimp only [k, m]
          omega
        set w := 3 * tMax - n - (shootCounters hist).2.2
        have hw' : 3 * tMax - n - (shootCounters hist').2.2 = w - k := by
          rw [hc22, Nat.sub_add_eq]
        have hw_le : w ≤ 3 * (fuel + 1) := by have := hinv.2.2; omega
        have hwk_le : w - k ≤ 3 * fuel := by
          have := hinv'.2.2
          have hlen' : hist'.length = hist.length + 1 := by simp [hist']
          omega
        have hchild_le : ∀ i : Fin labs.length,
            sigmaUpperBound
              (let Q' := insert labs[i] Q
               if hasBotClause F Q' then .leaf Q' true
               else buildTreeAux F tMax sel fuel Q' hist')
              (hist ++ [(Finset.univ : Finset (Fin labs.length)).image (fun j => labs[j])]) ≤
              MPrime (w - k) fuel := by
          intro i
          rw [image_finsetToSortedList]
          dsimp only
          have hi_S : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
          have hi_not_Q : labs[i] ∉ Q := Finset.disjoint_left.mp hdisj hi_S
          have hcard' : (insert labs[i] Q).card = Q.card + 1 :=
            Finset.card_insert_of_notMem hi_not_Q
          split_ifs with hb'
          · simp [sigmaUpperBound, one_le_MPrime]
          · have hih := ih (insert labs[i] Q) hist' (hnext _ hi_S) (by omega)
              (by change (insert labs[i] Q).card = hist'.length; rw [hcard', hlen]; simp [hist'])
              hhist'
            rwa [hw'] at hih
        simp only [sigmaUpperBound]
        have hsum_child : (∑ i : Fin labs.length,
            edgePenalty (occCount hist labs[i]) *
              sigmaUpperBound
                (if hasBotClause F (insert labs[i] Q) then .leaf (insert labs[i] Q) true
                 else buildTreeAux F tMax sel fuel (insert labs[i] Q) hist')
                (hist ++ [(Finset.univ : Finset (Fin labs.length)).image fun j => labs[j]])) ≤
            (∑ i : Fin labs.length,
              edgePenalty (occCount hist labs[i]) * MPrime (w - k) fuel) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hchild_le i) (edgePenalty_nonneg _)
        refine hsum_child.trans ?_
        dsimp only [labs]
        rw [← Finset.sum_mul, sum_finsetToSortedList S (fun x => edgePenalty (occCount hist x))]
        exact sum_edgePenalty_MPrime_step S hist hSpos hS3 (Nat.succ_pos fuel) hw_le hwk_le
      · simp [sigmaUpperBound, one_le_MPrime]

/-- Inductive `MPrime` upper bound on `sigmaUpperBound` for any valid `3`-selector `sel`. -/
theorem sigmaUpperBound_aux_le_MPrime {n tMax : ℕ} {F : CNF n}
    {sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)}
    (hsel : ValidSelector F 3 sel) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      Q.card + fuel = tMax → Q.card = hist.length → (∀ T ∈ hist, T.card ≤ 3) →
      sigmaUpperBound (buildTreeAux F tMax sel fuel Q hist) hist ≤
        MPrime (3 * tMax - n - (shootCounters hist).2.2) fuel := fun fuel Q hist hsum hlen hhist =>
  sigmaUpperBound_inv_le_MPrime sel (fun _ _ => True)
    (fun Q' hist' _ hT hB => ⟨hsel Q' hist' hT hB, fun _ _ => trivial⟩)
    fuel Q hist trivial hsum hlen hhist

/-- Root `MPrime` bound for `buildTree F tMax sel` whenever `sel` is a `ValidSelector F 3`. -/
theorem sigmaUpperBound_buildTree_le_MPrime {n tMax : ℕ} {F : CNF n}
    {sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)}
    (hsel : ValidSelector F 3 sel) :
    sigmaUpperBound (buildTree F tMax sel) [] ≤ MPrime (3 * tMax - n) tMax := by
  unfold buildTree
  split_ifs with hb
  · simp [sigmaUpperBound, one_le_MPrime]
  · simpa [shootCounters] using
      sigmaUpperBound_aux_le_MPrime (tMax := tMax) hsel tMax ∅ [] (by simp) rfl (by simp)

/-- Every formula `F` whose clauses each have at most `3` positive literals has at most
`MPrime (3 * tMax - n) tMax` minimal transversals of cardinality at most `tMax`. -/
theorem card_minTransversalsLe_le_MPrime_of_posVars_le {n : ℕ} (F : CNF n) (tMax : ℕ)
    (hpos : ∀ C ∈ F, (posVars C).card ≤ 3) :
    ((minTransversalsLe F tMax).card : ℝ) ≤ MPrime (3 * tMax - n) tMax := by
  have hspec := buildTree_spec (F := F) tMax (posVarsSel_validSelector hpos)
  have h1 := card_minTransversalsLe_le_sigmaTree hspec.1 hspec.2.1 hspec.2.2
  have h2 := sigmaTree_le_sigmaUpperBound hspec.1
  have h3 := sigmaUpperBound_buildTree_le_MPrime (tMax := tMax) (posVarsSel_validSelector hpos)
  exact h1.trans (h2.trans h3)

/-- Negative variable indices appearing in a clause `C`. -/
def negVars {n : ℕ} (C : Clause n) : Finset (Fin n) :=
  (C.filter fun l => l.val = false).image Lit.var

/-- `negVars C` has cardinality at most `C.card`. -/
theorem card_negVars_le {n : ℕ} (C : Clause n) : (negVars C).card ≤ C.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Collection of all minimal transversals of `F`. -/
noncomputable def allMinimalTransversals {n : ℕ} (F : CNF n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsMinimalTransversal F)

/-- `S` is a maximal satisfying set of `F` if `assignOfSet S` satisfies `F` and no strict
superset `T ⊃ S` satisfies `F`. -/
def IsMaximalSatSet {n : ℕ} (F : CNF n) (S : Finset (Fin n)) : Prop :=
  IsTransversal F S ∧ ∀ T : Finset (Fin n), S ⊂ T → ¬ IsTransversal F T

/-- Decidable `IsMaximalSatSet` predicate. -/
instance instDecidableIsMaximalSatSet {n : ℕ} (F : CNF n) (S : Finset (Fin n)) :
    Decidable (IsMaximalSatSet F S) := by
  unfold IsMaximalSatSet
  exact instDecidableAnd

/-- Collection of all maximal satisfying sets of `F` (minimal relative to `1^n`). -/
noncomputable def allMaximalSatSets {n : ℕ} (F : CNF n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsMaximalSatSet F)

/-- **`Theorem 6` (Tight Bounded-Positive Minimal-Transversal Enumeration):**
Any CNF formula on `n` variables with at most `3` positive literals per clause has at most
`(n + 2) * (18204 / 10000)^n` minimal transversals. -/
theorem gppst24_theorem6_bounded_pos_enum_tight {n : ℕ} (F : CNF n)
    (hpos : ∀ C ∈ F, (posVars C).card ≤ 3) :
    ((allMinimalTransversals F).card : ℝ) ≤ ((n : ℝ) + 2) * (18204 / 10000 : ℝ) ^ n := by
  classical
  let tMax := 122 * n / 171
  let low := (allMinimalTransversals F).filter fun S => S.card ≤ tMax
  let high := (allMinimalTransversals F).filter fun S => ¬ (S.card ≤ tMax)
  have hpart : (allMinimalTransversals F).card = low.card + high.card :=
    (Finset.card_filter_add_card_filter_not (fun S => S.card ≤ tMax)
      (s := allMinimalTransversals F)).symm
  have hlow_eq : low = minTransversalsLe F tMax := by
    ext S
    simp [low, allMinimalTransversals, minTransversalsLe]
  have hlow_le : (low.card : ℝ) ≤ (18204 / 10000 : ℝ) ^ n := by
    rw [hlow_eq]
    have hM := card_minTransversalsLe_le_MPrime_of_posVars_le F tMax hpos
    have ht : 171 * tMax ≤ 122 * n := Nat.mul_div_le (122 * n) 171
    exact hM.trans (thm6_low_weight_bound ht)
  have hhigh_sub : high ⊆
      ((Finset.range (n + 1)).filter fun k => 122 * n < 171 * k).biUnion
        (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro S hS
    simp only [high, Finset.mem_filter, allMinimalTransversals, Finset.mem_univ, true_and] at hS
    have hcard_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hlt_mul : 122 * n < 171 * S.card := by
      have h1 : tMax < S.card := Nat.lt_of_not_le hS.2
      have h2 := Nat.lt_div_mul_add (by decide : 0 < 171) (a := 122 * n)
      dsimp only [tMax] at h1
      nlinarith
    rw [Finset.mem_biUnion]
    exact ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_le),
      hlt_mul⟩, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
  have hhigh_card : high.card ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k), n.choose k := by
    refine (Finset.card_le_card hhigh_sub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hhigh_le : (high.card : ℝ) ≤ ((n : ℝ) + 1) * (18204 / 10000 : ℝ) ^ n := by
    have hr : (high.card : ℝ) ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k), (n.choose k : ℝ) := by
      exact_mod_cast hhigh_card
    exact hr.trans (thm6_high_weight_bound n)
  rw [hpart, Nat.cast_add]
  linarith

/-- **`Theorem 6` (Bounded-Positive Minimal-Transversal Enumeration):**
Any CNF formula on `n` variables with at most `3` positive literals per clause has at most
`(18204 / 10000)^n * (2 * n + 2)` minimal transversals. -/
theorem gppst24_theorem6_bounded_pos_enum {n : ℕ} (F : CNF n)
    (hpos : ∀ C ∈ F, (posVars C).card ≤ 3) :
    ((allMinimalTransversals F).card : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2) := by
  have h := gppst24_theorem6_bounded_pos_enum_tight F hpos
  have hnn : (0 : ℝ) ≤ (18204 / 10000 : ℝ) ^ n := by positivity
  have hn : (n : ℝ) + 2 ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  calc ((allMinimalTransversals F).card : ℝ)
      ≤ ((n : ℝ) + 2) * (18204 / 10000 : ℝ) ^ n := h
    _ ≤ (2 * (n : ℝ) + 2) * (18204 / 10000 : ℝ) ^ n := mul_le_mul_of_nonneg_right hn hnn
    _ = (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2) := mul_comm _ _

private theorem posVars_shiftClause_allTrue {n : ℕ} (C : Clause n) :
    posVars (shiftClause (fun _ => true) C) = negVars C := by
  ext v
  simp only [posVars, negVars, shiftClause, shiftLit, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨l', ⟨⟨l, hlC, rfl⟩, hl'val⟩, rfl⟩
    refine ⟨l, ⟨hlC, ?_⟩, rfl⟩
    simpa using hl'val
  · rintro ⟨l, ⟨hlC, hlval⟩, rfl⟩
    refine ⟨⟨l.var, !l.val⟩, ⟨⟨l, hlC, ?_⟩, ?_⟩, rfl⟩
    · simp
    · simp [hlval]

private theorem isTransversal_shiftCNF_allTrue_iff {n : ℕ} (F : CNF n) (S : Finset (Fin n)) :
    IsTransversal (shiftCNF (fun _ => true) F) (Finset.univ \ S) ↔ IsTransversal F S := by
  unfold IsTransversal
  rw [cnfHolds_shiftCNF_iff]
  have hfun : (fun i : Fin n => xor (assignOfSet (Finset.univ \ S) i) true) = assignOfSet S := by
    funext i
    simp only [assignOfSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hfun]

/-- **`Theorem 6` (Bounded-Negative Minimal-Assignment Enumeration):**
Any CNF formula on `n` variables with at most `3` negative literals per clause has at most
`(18204 / 10000)^n * (2 * n + 2)` maximal satisfying assignments (minimal in Hamming distance from
`1^n`, bijective via literal negation with minimal transversals of `shiftCNF (fun _ => true) F`). -/
theorem gppst24_theorem6_bounded_neg_enum {n : ℕ} (F : CNF n)
    (hneg : ∀ C ∈ F, (negVars C).card ≤ 3) :
    ((allMaximalSatSets F).card : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2) := by
  let F' := shiftCNF (fun _ => true) F
  have hpos' : ∀ C' ∈ F', (posVars C').card ≤ 3 := by
    intro C' hC'
    obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hC'
    rw [posVars_shiftClause_allTrue]
    exact hneg C hCF
  have hcard : (allMaximalSatSets F).card = (allMinimalTransversals F').card := by
    refine Finset.card_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_
    · intro S hS
      simp only [allMaximalSatSets, Finset.mem_filter, Finset.mem_univ, true_and,
        IsMaximalSatSet] at hS
      simp only [allMinimalTransversals, Finset.mem_filter, Finset.mem_univ, true_and,
        IsMinimalTransversal]
      refine ⟨(isTransversal_shiftCNF_allTrue_iff F S).mpr hS.1, fun T hTsub hTtr => ?_⟩
      have hss : S ⊂ Finset.univ \ T := by
        rw [Finset.ssubset_iff_subset_ne] at hTsub ⊢
        refine ⟨fun x hxS => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxT => ?_⟩, ?_⟩
        · have hx1 := hTsub.1 hxT
          rw [Finset.mem_sdiff] at hx1
          exact hx1.2 hxS
        · intro heq
          apply hTsub.2
          calc T = Finset.univ \ (Finset.univ \ T) :=
                (Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)).symm
            _ = Finset.univ \ S := by rw [heq]
      have htr_comp : IsTransversal F (Finset.univ \ T) := by
        rw [← isTransversal_shiftCNF_allTrue_iff,
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
        exact hTtr
      exact hS.2 _ hss htr_comp
    · intro S₁ _ S₂ _ heq
      calc S₁ = Finset.univ \ (Finset.univ \ S₁) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁)).symm
        _ = Finset.univ \ (Finset.univ \ S₂) := by rw [heq]
        _ = S₂ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂)
    · intro T hT
      simp only [allMinimalTransversals, Finset.mem_filter, Finset.mem_univ, true_and,
        IsMinimalTransversal] at hT
      refine ⟨Finset.univ \ T, ?_, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩
      simp only [allMaximalSatSets, Finset.mem_filter, Finset.mem_univ, true_and, IsMaximalSatSet]
      refine ⟨?_, fun U hUss hUtr => ?_⟩
      · rw [← isTransversal_shiftCNF_allTrue_iff,
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
        exact hT.1
      · have hss' : Finset.univ \ U ⊂ T := by
          rw [Finset.ssubset_iff_subset_ne] at hUss ⊢
          refine ⟨fun x hx => by
            rw [Finset.mem_sdiff] at hx
            by_contra hxT
            exact hx.2 (hUss.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩)), ?_⟩
          intro heq
          apply hUss.2
          calc Finset.univ \ T = Finset.univ \ (Finset.univ \ U) := by rw [heq]
            _ = U := Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)
        exact hT.2 _ hss' ((isTransversal_shiftCNF_allTrue_iff F U).mpr hUtr)
  rw [hcard]
  exact gppst24_theorem6_bounded_pos_enum F' hpos'

/-! ## Section 2: Canonical `Section 5.1` Tree, Phase 1/Phase 2 Bounds, and `Theorem 4` -/

/-- Reachability invariant along `buildTreeAux` using `canonicalSel F D`: maintains depth
`Q.card = hist.length`, width `≤ 3`, exact prefix `hist = D.take Q.card` during Phase 1
(`Q.card ≤ D.length`), and `D <+: hist` throughout Phase 2 (`D.length ≤ Q.card`). -/
def CanonicalState {n : ℕ} (D : List (Finset (Fin n)))
    (Q : Finset (Fin n)) (hist : List (Finset (Fin n))) : Prop :=
  Q.card = hist.length ∧
  (∀ T ∈ hist, T.card ≤ 3) ∧
  (∀ _ : Q.card ≤ D.length, hist = D.take Q.card ∧ Q ⊆ (D.take Q.card).foldl (· ∪ ·) ∅) ∧
  (D.length ≤ Q.card → D <+: hist)

private theorem mem_foldl_union_iff {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (acc : Finset (Fin n)) (x : Fin n),
      x ∈ L.foldl (· ∪ ·) acc ↔ x ∈ acc ∨ ∃ S ∈ L, x ∈ S := by
  intro L
  induction L with
  | nil => intro acc x; simp
  | cons a t ih =>
      intro acc x
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((hacc | ha) | ⟨S, hSt, hxS⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨a, Or.inl rfl, ha⟩
        · exact Or.inr ⟨S, Or.inr hSt, hxS⟩
      · rintro (hacc | ⟨S, rfl | hSt, hxS⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr hxS)
        · exact Or.inr ⟨S, hSt, hxS⟩

private theorem foldl_union_eq_union {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (acc : Finset (Fin n)),
      L.foldl (· ∪ ·) acc = acc ∪ L.foldl (· ∪ ·) ∅ := by
  intro L acc
  ext x
  simp only [mem_foldl_union_iff, Finset.mem_union]
  tauto

private theorem card_foldl_union_eq_three_mul {n : ℕ} :
    ∀ (L : List (Finset (Fin n))),
      (∀ S ∈ L, S.card = 3) → L.Pairwise Disjoint →
      (L.foldl (· ∪ ·) ∅).card = 3 * L.length := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a t ih =>
      intro h3 hPair
      rw [List.pairwise_cons] at hPair
      have hdisj : Disjoint a (t.foldl (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxt
        rcases (mem_foldl_union_iff t ∅ x).mp hxt with h0 | ⟨S, hSt, hxS⟩
        · exact Finset.notMem_empty x h0
        · exact Finset.disjoint_left.mp (hPair.1 S hSt) hxa hxS
      rw [List.foldl_cons, foldl_union_eq_union, Finset.empty_union,
        Finset.card_union_of_disjoint hdisj]
      have ha3 : a.card = 3 := h3 a List.mem_cons_self
      have iht := ih (fun S hS => h3 S (List.mem_cons_of_mem _ hS)) hPair.2
      simp only [List.length_cons, Nat.mul_succ]
      omega

private theorem canonicalState_root {n : ℕ} (D : List (Finset (Fin n))) :
    CanonicalState D ∅ [] := by
  refine ⟨rfl, by simp, fun _ => ⟨rfl, Finset.empty_subset _⟩, fun h => ?_⟩
  have hD : D = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  subst hD
  exact List.prefix_refl []

private theorem canonicalState_disjoint_next {n : ℕ} {D : List (Finset (Fin n))}
    (hPair : D.Pairwise Disjoint) {Q : Finset (Fin n)} {hist : List (Finset (Fin n))}
    (hSt : CanonicalState D Q hist) (hlen : Q.card < D.length) :
    Disjoint (D[Q.card]'hlen) Q := by
  have hsub := (hSt.2.2.1 hlen.le).2
  rw [Finset.disjoint_left]
  intro x hxD hxQ
  have hxfold := (mem_foldl_union_iff (D.take Q.card) ∅ x).mp (hsub hxQ)
  rcases hxfold with h0 | ⟨S, hSmem, hxS⟩
  · exact Finset.notMem_empty x h0
  · obtain ⟨j, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hSmem
    have hj_take : j < Q.card := by
      have := hjlt
      rw [List.length_take] at this
      exact (lt_min_iff.mp this).1
    have hDj : D[j]'(lt_trans hj_take hlen) = S := by
      rw [← hjeq, List.getElem_take]
    rw [List.pairwise_iff_getElem] at hPair
    have hdisj := hPair j Q.card (lt_trans hj_take hlen) hlen hj_take
    rw [hDj] at hdisj
    exact Finset.disjoint_left.mp hdisj hxS hxD

private theorem canonicalState_step {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) :
    let D := maximalMono3Disjoint F
    ∀ {Q : Finset (Fin n)} {hist : List (Finset (Fin n))},
      CanonicalState D Q hist → ¬ IsTransversal F Q → ¬ hasBotClause F Q →
      let S := canonicalSel F D Q hist
      (∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C ∧ S = posVars C ∧ S.card ≤ 3) ∧
      1 ≤ S.card ∧ Disjoint S Q ∧
      ∀ v ∈ S, CanonicalState D (insert v Q) (hist ++ [S]) := by
  intro D Q hist hSt hT hB S
  have hspec := maximalMono3Disjoint_spec F
  have hdisjD : ∀ hlen : Q.card < D.length, Disjoint (D[Q.card]'hlen) Q :=
    canonicalState_disjoint_next hspec.2.1 hSt
  obtain ⟨C, hCF, hQ, hS, hC3⟩ := canonicalSel_step_spec hF Q hist hT hB hdisjD
  have hS3 : S.card ≤ 3 := by dsimp only [S]; rw [hS]; exact hC3
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [S] at hSe
    rw [hS] at hSe
    exact hB ⟨C, hCF, hQ, hSe⟩
  have hdisjSQ : Disjoint S Q := by
    dsimp only [S]; rw [hS]; exact posVars_disjoint_of_not_clauseHolds hQ
  refine ⟨⟨C, hCF, hQ, hS, hS3⟩, hS1, hdisjSQ, fun v hvS => ?_⟩
  have hvQ : v ∉ Q := Finset.disjoint_left.mp hdisjSQ hvS
  have hcard' : (insert v Q).card = Q.card + 1 := Finset.card_insert_of_notMem hvQ
  have hlen' : (hist ++ [S]).length = hist.length + 1 := by simp
  refine ⟨by rw [hcard', hlen', hSt.1], fun T hTmem => ?_, fun hle' => ?_, fun hge' => ?_⟩
  · rcases List.mem_append.mp hTmem with h | h
    · exact hSt.2.1 T h
    · rw [List.mem_singleton] at h; subst h; exact hS3
  · have hlt : Q.card < D.length := by omega
    have hSD : S = D[Q.card]'hlt := by
      dsimp only [S, canonicalSel]
      simp only [hlt, ↓reduceDIte]
    have hpre := hSt.2.2.1 hlt.le
    have htake : D.take (Q.card + 1) = D.take Q.card ++ [D[Q.card]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hhist_eq : hist ++ [S] = D.take (insert v Q).card := by
      rw [hcard', htake, hpre.1, hSD]
    refine ⟨hhist_eq, ?_⟩
    rw [hcard', htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · exact Finset.mem_union_right _ (by rw [← hSD]; exact hvS)
    · exact Finset.mem_union_left _ (hpre.2 hxQ)
  · by_cases hlt : Q.card < D.length
    · have hEq : Q.card + 1 = D.length := by omega
      have hSD : S = D[Q.card]'hlt := by
        dsimp only [S, canonicalSel]; simp only [hlt, ↓reduceDIte]
      have hpre := (hSt.2.2.1 hlt.le).1
      have htake : D.take (Q.card + 1) = D.take Q.card ++ [D[Q.card]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      have hfull : D.take D.length = D := List.take_length
      have heqD : hist ++ [S] = D := by rw [hpre, hSD, ← htake, hEq, hfull]
      simp [heqD]
    · have hDpre : D <+: hist := hSt.2.2.2 (by omega)
      exact hDpre.trans (List.prefix_append hist [S])

private theorem buildTreeAux_canonical_isKTree {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) (tMax : ℕ) :
    let D := maximalMono3Disjoint F
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      CanonicalState D Q hist → (buildTreeAux F tMax (canonicalSel F D) fuel Q hist).IsKTree 3 := by
  intro D fuel
  induction fuel with
  | zero => intro Q hist _; simp [buildTreeAux, PTree.IsKTree]
  | succ fuel ih =>
      intro Q hist hSt
      rw [buildTreeAux_succ']
      split_ifs with hT hB hlt
      · simp [PTree.IsKTree]
      · simp [PTree.IsKTree]
      · obtain ⟨⟨_, _, _, hS, hC3⟩, hS1, hdisj, hnext⟩ := canonicalState_step hF hSt hT hB
        set S := canonicalSel F D Q hist
        set labs := finsetToSortedList S
        have hlen_labs : labs.length = S.card := length_finsetToSortedList' S
        have hlen1 : 1 ≤ labs.length := by rw [hlen_labs]; exact hS1
        have hlen3 : labs.length ≤ 3 := by rw [hlen_labs]; exact hC3
        simp only [PTree.IsKTree]
        refine ⟨hlen1, hlen3, ?_, ?_, ?_, ?_⟩
        · have hnod := finsetToSortedList_nodup' S
          rw [List.nodup_iff_injective_getElem] at hnod
          exact hnod
        · intro i
          exact Finset.disjoint_left.mp hdisj
            ((mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt))
        · intro i
          split_ifs
          · rfl
          · exact buildTreeAux_rootLabel' F tMax (canonicalSel F D) fuel _ _
        · intro i
          split_ifs
          · simp [PTree.IsKTree]
          · have hvS : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
            exact ih _ _ (hnext _ hvS)
      · simp [PTree.IsKTree]

private theorem buildTreeAux_canonical_covers {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) (tMax : ℕ) :
    let D := maximalMono3Disjoint F
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      CanonicalState D Q hist → Q.card + fuel = tMax → ¬ hasBotClause F Q →
      (buildTreeAux F tMax (canonicalSel F D) fuel Q hist).CoversMinTransversals F tMax := by
  intro D fuel
  induction fuel with
  | zero =>
      intro Q hist _ hsum _
      simp [buildTreeAux, PTree.CoversMinTransversals]
      omega
  | succ fuel ih =>
      intro Q hist hSt hsum hnbot
      by_cases hT : IsTransversal F Q
      · rw [buildTreeAux_succ', dite_eq_left_of_eq_true (eq_true hT)]
        simp only [PTree.CoversMinTransversals]
        exact ⟨by omega, Or.inr hT⟩
      · by_cases hlt : Q.card < tMax
        · rw [buildTreeAux_succ']
          rw [dite_eq_right_of_eq_false (eq_false hT),
            dite_eq_right_of_eq_false (eq_false hnbot),
            dite_eq_left_of_eq_true (eq_true hlt)]
          dsimp only [PTree.CoversMinTransversals]
          obtain ⟨⟨C, hCF, hQ, hS, _⟩, _, hdisj, hnext⟩ := canonicalState_step hF hSt hT hnbot
          set S := canonicalSel F D Q hist
          set labs := finsetToSortedList S
          refine ⟨hlt, hT, ?_, ?_⟩
          · intro Y hY _ hQY
            obtain ⟨v, hv, hvY⟩ := exists_mem_posVars_of_transversal hCF hQ hQY hY.1
            have hvS : v ∈ S := by rw [hS]; exact hv
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp
              ((mem_finsetToSortedList' S v).mpr hvS)
            exact ⟨⟨idx, hidx⟩, hvY⟩
          · intro i
            have hvS : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
            have hvQ : labs[i] ∉ Q := Finset.disjoint_left.mp hdisj hvS
            split_ifs with hb'
            · exact not_transversal_of_hasBotClause hb'
            · refine ih _ _ (hnext _ hvS) ?_ hb'
              rw [Finset.card_insert_of_notMem hvQ]
              omega
        · rw [buildTreeAux_succ']
          rw [dite_eq_right_of_eq_false (eq_false hT),
            dite_eq_right_of_eq_false (eq_false hnbot),
            dite_eq_right_of_eq_false (eq_false hlt)]
          simp [PTree.CoversMinTransversals]
          omega

/-- Canonical `Section 5.1` transversal tree for `F` up to cardinality `tMax`. -/
noncomputable def canonicalTree {n : ℕ} (F : CNF n) (tMax : ℕ) : PTree n :=
  buildTree F tMax (canonicalSel F (maximalMono3Disjoint F))

/-- `canonicalTree F tMax` is a valid `(3, X)`-tree covering all minimal transversals of size at
most `tMax` with `rootLabel = ∅` whenever `IsKCNF 3 F`. -/
theorem buildTree_canonical_spec {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) (tMax : ℕ) :
    let T := canonicalTree F tMax
    T.IsKTree 3 ∧ T.CoversMinTransversals F tMax ∧ T.rootLabel = ∅ := by
  dsimp only [canonicalTree, buildTree]
  split_ifs with hb
  · refine ⟨by simp [PTree.IsKTree], not_transversal_of_hasBotClause hb, rfl⟩
  · refine ⟨buildTreeAux_canonical_isKTree hF tMax tMax ∅ [] (canonicalState_root _),
      buildTreeAux_canonical_covers hF tMax tMax ∅ [] (canonicalState_root _) (by simp) hb, ?_⟩
    exact buildTreeAux_rootLabel' F tMax _ tMax ∅ []

private theorem mem_seenVars_of_prefix {n : ℕ} {D hist : List (Finset (Fin n))}
    (hpre : D <+: hist) {x : Fin n} (hx : x ∈ D.foldl (· ∪ ·) ∅) :
    1 ≤ occCount hist x := by
  rw [← mem_seenVars_iff_one_le_occCount]
  obtain ⟨tail, rfl⟩ := hpre
  change x ∈ (D ++ tail).foldl (· ∪ ·) ∅
  rw [List.foldl_append]
  exact (mem_foldl_union_iff tail _ x).mpr (Or.inl hx)

private theorem occCount_take_eq_zero {n : ℕ} {D : List (Finset (Fin n))}
    (hPair : D.Pairwise Disjoint) {k : ℕ} (hk : k < D.length) {x : Fin n} (hx : x ∈ D[k]) :
    occCount (D.take k) x = 0 := by
  by_contra hne
  have hge1 : 1 ≤ occCount (D.take k) x := Nat.pos_of_ne_zero hne
  rw [← mem_seenVars_iff_one_le_occCount] at hge1
  unfold seenVars at hge1
  rcases (mem_foldl_union_iff (D.take k) ∅ x).mp hge1 with h0 | ⟨S, hSmem, hxS⟩
  · exact Finset.notMem_empty x h0
  · obtain ⟨j, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hSmem
    have hj_k : j < k := by
      have := hjlt
      rw [List.length_take] at this
      exact (lt_min_iff.mp this).1
    have hDj : D[j]'(lt_trans hj_k hk) = S := by rw [← hjeq, List.getElem_take]
    rw [List.pairwise_iff_getElem] at hPair
    have hdisj := hPair j k (lt_trans hj_k hk) hk hj_k
    rw [hDj] at hdisj
    exact Finset.disjoint_left.mp hdisj hxS hx

private theorem shootCounters_take_D {n : ℕ} {D : List (Finset (Fin n))}
    (hD3 : ∀ S ∈ D, S.card = 3) (hPair : D.Pairwise Disjoint) :
    ∀ k : ℕ, k ≤ D.length → shootCounters (D.take k) = (0, 3 * k, 0) := by
  intro k
  induction k with
  | zero => intro _; simp [shootCounters]
  | succ k ih =>
      intro hk
      have htake : D.take (k + 1) = D.take k ++ [D[k]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      rw [htake, shootCounters_append_singleton, ih (by omega)]
      have hcard3 : (D[k]'(by omega)).card = 3 := hD3 _ (List.getElem_mem (by omega))
      have hm0 : ((D[k]'(by omega)).filter fun x =>
          decide (1 ≤ occCount (D.take k) x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hxDk hocc
        rw [decide_eq_true_eq] at hocc
        have h0 := occCount_take_eq_zero hPair hk hxDk
        omega
      dsimp only
      rw [hm0, hcard3]
      simp [Nat.mul_succ]

private theorem sum_edgePenalty_B_step_mono {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) (hS3 : S.card = 3)
    (hx0 : ∃ x ∈ S, 2 ≤ occCount hist x)
    {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d)
    (hwk : w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)) ≤
      3 * (d - 1)) :
    (∑ x ∈ S, edgePenalty (occCount hist x)) *
        G (w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)))
          (d - 1) ≤
      G w d := by
  have hb := base_order_props
  have hlam := lamVal_props
  set m1 := (S.filter fun x => decide (occCount hist x = 1)).card
  set m2 := (S.filter fun x => decide (2 ≤ occCount hist x)).card
  set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
  have hm_eq : m = m1 + m2 := by
    dsimp only [m, m1, m2]
    have hdisj : Disjoint (S.filter fun x => decide (occCount hist x = 1))
        (S.filter fun x => decide (2 ≤ occCount hist x)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, decide_eq_true_eq] at hx1 hx2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_union, decide_eq_true_eq]
    (by_cases hx : x ∈ S <;> simp [hx]); omega
  have hm2_pos : 1 ≤ m2 := by
    obtain ⟨x, hxS, hx2⟩ := hx0
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, decide_eq_true hx2⟩⟩
  have hm_le : m ≤ 3 := (Finset.card_filter_le _ _).trans_eq hS3
  have hsum_eq : (∑ x ∈ S, edgePenalty (occCount hist x)) =
      ((3 - m1 - m2 : ℕ) : ℝ) + (m1 : ℝ) * lamVal + (m2 : ℝ) * lamVal ^ 2 := by
    have hsplit : ∀ x ∈ S, edgePenalty (occCount hist x) =
        (if occCount hist x = 0 then (1 : ℝ) else 0) +
        (if occCount hist x = 1 then lamVal else 0) +
        (if 2 ≤ occCount hist x then lamVal ^ 2 else 0) := fun x _ => by
      by_cases h2 : 2 ≤ occCount hist x
      · rw [edgePenalty_ge_two h2]
        simp [show occCount hist x ≠ 0 by omega, show occCount hist x ≠ 1 by omega, h2]
      · by_cases h1 : occCount hist x = 1
        · rw [h1, edgePenalty_one]; simp
        · have h0 : occCount hist x = 0 := by omega
          rw [h0, edgePenalty_zero]; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, add_zero, mul_zero, nsmul_eq_mul, mul_one]
    have hm0 : (S.filter fun x => occCount hist x = 0).card = 3 - m1 - m2 := by
      have hp := Finset.card_filter_add_card_filter_not (fun x => occCount hist x = 0) (s := S)
      have heq : (S.filter fun x => ¬ (occCount hist x = 0)) =
          (S.filter fun x => decide (1 ≤ occCount hist x)) := by
        ext x; simp only [Finset.mem_filter, decide_eq_true_eq]
        (by_cases hx : x ∈ S <;> simp [hx]); omega
      rw [heq] at hp
      change (S.filter fun x => occCount hist x = 0).card + m = S.card at hp
      omega
    have hm1' : (S.filter fun x => occCount hist x = 1).card = m1 := by
      dsimp only [m1]; congr 1; ext x; simp
    have hm2' : (S.filter fun x => 2 ≤ occCount hist x).card = m2 := by
      dsimp only [m2]; congr 1; ext x; simp
    rw [hm0, hm1', hm2']
  have hk_eq : m + (3 - S.card) = m := by rw [hS3]; omega
  rw [hk_eq] at hwk ⊢
  have hG_nn : 0 ≤ G (w - m) (d - 1) := (one_le_G _ _).trans' zero_le_one
  have hlam_sq_le : lamVal ^ 2 ≤ lamVal := by
    rw [sq]; exact mul_le_of_le_one_right hlam.1.le hlam.2.1.le
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with hm1_val | hm2_val | hm3_val
  · have hm1z : m1 = 0 := by omega
    have hm2o : m2 = 1 := by omega
    have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) = B1 := by
      rw [hsum_eq, hm1z, hm2o]; unfold B1; norm_num
    rw [hm1_val] at hwk hG_nn ⊢
    rw [hcoef]
    exact B1_mul_G_le hd hw hwk
  · have h3m : 3 - m1 - m2 = 1 := by omega
    have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ B2 := by
      rw [hsum_eq, h3m, Nat.cast_one]
      have hsum2 : (m1 : ℝ) * lamVal + (m2 : ℝ) * lamVal ^ 2 ≤ lamVal + lamVal ^ 2 := by
        rcases (by omega : (m1 = 0 ∧ m2 = 2) ∨ (m1 = 1 ∧ m2 = 1)) with ⟨h0, h2⟩ | ⟨h1, h1'⟩
        · rw [h0, h2]; norm_num; linarith
        · rw [h1, h1']; norm_num
      unfold B2; linarith
    rw [hm2_val] at hwk hG_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hG_nn).trans (B2_mul_G_le hd hw hwk)
  · have h3m : 3 - m1 - m2 = 0 := by omega
    have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ B3 := by
      rw [hsum_eq, h3m, Nat.cast_zero, zero_add]
      have hsum3 : (m1 : ℝ) * lamVal + (m2 : ℝ) * lamVal ^ 2 ≤ 2 * lamVal + lamVal ^ 2 := by
        rcases (by omega : (m1 = 0 ∧ m2 = 3) ∨ (m1 = 1 ∧ m2 = 2) ∨ (m1 = 2 ∧ m2 = 1)) with
            ⟨h0, h3⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rw [h0, h3]; norm_num; linarith
        · rw [h1, h2]; norm_num; linarith
        · rw [h2, h1]; norm_num
      unfold B3; linarith
    rw [hm3_val] at hG_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hG_nn).trans (B3_mul_G_le hd hw)

private theorem sum_edgePenalty_B_step_other {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) (hS1 : 1 ≤ S.card) (hS2 : S.card ≤ 2)
    {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d)
    (hwk : w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)) ≤
      3 * (d - 1)) :
    (∑ x ∈ S, edgePenalty (occCount hist x)) *
        G (w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)))
          (d - 1) ≤
      G w d := by
  have hb := base_order_props
  have hlam := lamVal_props
  set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
  set k := m + (3 - S.card)
  have hm_le : m ≤ S.card := Finset.card_filter_le _ _
  have hsum_le := sum_edgePenalty_le_linear S hist
  change (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ (m : ℝ) * lamVal + ((S.card - m : ℕ) : ℝ)
    at hsum_le
  have hk_range : 1 ≤ k ∧ k ≤ 3 := by dsimp only [k]; omega
  have hG_nn : 0 ≤ G (w - k) (d - 1) := (one_le_G _ _).trans' zero_le_one
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with hk1 | hk2 | hk3
  · have hSc : S.card = 2 := by omega
    have hm0 : m = 0 := by omega
    have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ B1 := by
      refine hsum_le.trans ?_
      rw [hm0, hSc]; unfold B1; norm_num; exact sq_nonneg lamVal
    rw [hk1] at hwk hG_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hG_nn).trans (B1_mul_G_le hd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ B2 := by
      refine hsum_le.trans ?_
      have hSc_m : (S.card - m : ℕ) ≤ 1 := by omega
      have hm1 : m ≤ 1 := by omega
      have hm_r : (m : ℝ) * lamVal ≤ 1 * lamVal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) hlam.1.le
      have hsm_r : ((S.card - m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hSc_m
      unfold B2; linarith [sq_nonneg lamVal]
    rw [hk2] at hwk hG_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hG_nn).trans (B2_mul_G_le hd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ B3 := by
      refine hsum_le.trans ?_
      have hSc_m : S.card - m = 0 := by omega
      have hm2 : m ≤ 2 := by omega
      have hm_r : (m : ℝ) * lamVal ≤ 2 * lamVal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hlam.1.le
      rw [hSc_m, Nat.cast_zero, add_zero]
      unfold B3; linarith [sq_nonneg lamVal]
    rw [hk3] at hG_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hG_nn).trans (B3_mul_G_le hd hw)

/-- Phase-2 `G(w, d)` bound once no unmarked monotone width-3 clause (`hcase1`) remains. -/
theorem sigmaUpperBound_canonical_noCase1_le_G {n tMax : ℕ} {F : CNF n} (hF : IsKCNF 3 F) :
    let D := maximalMono3Disjoint F
    let XD := D.foldl (· ∪ ·) ∅
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      CanonicalState D Q hist → Q.card + fuel = tMax → D.length ≤ Q.card →
      (¬ ∃ S ∈ mono3Sets F, Disjoint S Q ∧ (∀ x ∈ S ∩ XD, occCount hist x < 2)) →
      sigmaUpperBound (buildTreeAux F tMax (canonicalSel F D) fuel Q hist) hist ≤
        G (3 * tMax - n - (shootCounters hist).2.2) fuel := by
  intro D XD fuel
  induction fuel with
  | zero =>
      intro Q hist _ _ _ _
      simp [buildTreeAux, sigmaUpperBound, one_le_G]
  | succ fuel ih =>
      intro Q hist hSt hsum hge hno1
      rw [buildTreeAux_succ']
      split_ifs with hT hB hlt
      · simp [sigmaUpperBound, one_le_G]
      · simp [sigmaUpperBound, one_le_G]
      · obtain ⟨⟨C, hCF, hQ, hS, hC3⟩, hS1, hdisj, hnext⟩ := canonicalState_step hF hSt hT hB
        set S := canonicalSel F D Q hist
        set labs := finsetToSortedList S
        set hist' := hist ++ [S]
        have hS3 : S.card ≤ 3 := hC3
        have hhist' : ∀ T ∈ hist', T.card ≤ 3 := fun T hTmem => by
          rcases List.mem_append.mp hTmem with h | h
          · exact hSt.2.1 T h
          · rw [List.mem_singleton] at h; subst h; exact hS3
        have hinv := shootCounters_global_invariant hist hSt.2.1
        have hinv' := shootCounters_global_invariant hist' hhist'
        have happ := shootCounters_append_singleton hist S
        dsimp only at happ
        set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
        set k := m + (3 - S.card)
        have hc22 : (shootCounters hist').2.2 = (shootCounters hist).2.2 + k := by
          change (shootCounters (hist ++ [S])).2.2 = _
          rw [happ]; dsimp only [k, m]; omega
        set w := 3 * tMax - n - (shootCounters hist).2.2
        have hw' : 3 * tMax - n - (shootCounters hist').2.2 = w - k := by
          rw [hc22, Nat.sub_add_eq]
        have hw_le : w ≤ 3 * (fuel + 1) := by have := hinv.2.2; have := hSt.1; omega
        have hwk_le : w - k ≤ 3 * fuel := by
          have := hinv'.2.2
          have hlen' : hist'.length = hist.length + 1 := by simp [hist']
          have := hSt.1
          omega
        have hno1' : ∀ v ∈ S,
            ¬ ∃ S' ∈ mono3Sets F, Disjoint S' (insert v Q) ∧
              (∀ x ∈ S' ∩ XD, occCount hist' x < 2) := by
          rintro v _ ⟨S', hS'mono, hS'disj, hS'occ⟩
          apply hno1
          refine ⟨S', hS'mono, Disjoint.mono_right (Finset.subset_insert _ _) hS'disj, ?_⟩
          intro x hx
          exact lt_of_le_of_lt (occCount_le_append hist [S] x) (hS'occ x hx)
        have hchild_le : ∀ i : Fin labs.length,
            sigmaUpperBound
              (let Q' := insert labs[i] Q
               if hasBotClause F Q' then .leaf Q' true
               else buildTreeAux F tMax (canonicalSel F D) fuel Q' hist')
              (hist ++ [(Finset.univ : Finset (Fin labs.length)).image (fun j => labs[j])]) ≤
              G (w - k) fuel := by
          intro i
          rw [image_finsetToSortedList]
          dsimp only
          have hi_S : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
          have hi_not_Q : labs[i] ∉ Q := Finset.disjoint_left.mp hdisj hi_S
          have hcard' : (insert labs[i] Q).card = Q.card + 1 :=
            Finset.card_insert_of_notMem hi_not_Q
          split_ifs with hb'
          · simp [sigmaUpperBound, one_le_G]
          · have hih := ih (insert labs[i] Q) hist' (hnext _ hi_S) (by omega)
              (by change D.length ≤ (insert labs[i] Q).card; rw [hcard']; omega)
              (hno1' _ hi_S)
            rwa [hw'] at hih
        simp only [sigmaUpperBound]
        have hsum_child : (∑ i : Fin labs.length,
            edgePenalty (occCount hist labs[i]) *
              sigmaUpperBound
                (if hasBotClause F (insert labs[i] Q) then .leaf (insert labs[i] Q) true
                 else buildTreeAux F tMax (canonicalSel F D) fuel (insert labs[i] Q) hist')
                (hist ++ [(Finset.univ : Finset (Fin labs.length)).image fun j => labs[j]])) ≤
            (∑ i : Fin labs.length, edgePenalty (occCount hist labs[i]) * G (w - k) fuel) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hchild_le i) (edgePenalty_nonneg _)
        refine hsum_child.trans ?_
        dsimp only [labs]
        rw [← Finset.sum_mul, sum_finsetToSortedList S (fun x => edgePenalty (occCount hist x))]
        have hlen_not : ¬ Q.card < D.length := by omega
        by_cases hmono : ∃ S' ∈ mono3Sets F, Disjoint S' Q
        · have hS_eq : S = hmono.choose := by
            have hno1' : ¬ ∃ S ∈ mono3Sets F, Disjoint S Q ∧
                (∀ x ∈ S ∩ D.foldl (· ∪ ·) ∅, occCount hist x < 2) := hno1
            dsimp only [S, canonicalSel]
            rw [dite_eq_right_of_eq_false (eq_false hlen_not),
              dite_eq_right_of_eq_false (eq_false hno1'),
              dite_eq_left_of_eq_true (eq_true hmono)]
          have hSspec := mem_mono3Sets_spec hmono.choose_spec.1
          have hS3' : S.card = 3 := by rw [hS_eq]; exact hSspec.1
          have hSmono : S ∈ mono3Sets F := by rw [hS_eq]; exact hmono.choose_spec.1
          have hSdisj : Disjoint S Q := by rw [hS_eq]; exact hmono.choose_spec.2
          have hx0 : ∃ x ∈ S, 2 ≤ occCount hist x := by
            by_contra hlt2
            apply hno1
            refine ⟨S, hSmono, hSdisj, fun x hx => ?_⟩
            by_contra hge2
            exact hlt2 ⟨x, (Finset.mem_inter.mp hx).1, by omega⟩
          exact sum_edgePenalty_B_step_mono S hist hS3' hx0 (Nat.succ_pos fuel) hw_le hwk_le
        · have hS2 : S.card ≤ 2 := by
            rw [hS]
            exact card_posVars_le_two_of_no_mono3 hF hmono hCF hQ
          exact sum_edgePenalty_B_step_other S hist hS1 hS2 (Nat.succ_pos fuel) hw_le hwk_le
      · simp [sigmaUpperBound, one_le_G]

/-- Unfull variables remaining in `XD \ Q` (`occCount hist x = 1`). -/
def unfullXD {n : ℕ} (D : List (Finset (Fin n))) (Q : Finset (Fin n))
    (hist : List (Finset (Fin n))) : Finset (Fin n) :=
  (D.foldl (· ∪ ·) ∅ \ Q).filter fun x => occCount hist x = 1

private theorem sum_edgePenalty_A_step_case1 {n : ℕ} (S : Finset (Fin n))
    (hist : List (Finset (Fin n))) (hS3 : S.card = 3)
    (h1 : 1 ≤ (S.filter fun x => decide (1 ≤ occCount hist x)).card)
    {w d y : ℕ} (hy1 : 1 ≤ y) (hyd : y ≤ d) (hw : w ≤ 3 * d)
    (hwk : w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)) ≤
      3 * (d - 1)) :
    (∑ x ∈ S, edgePenalty (occCount hist x)) *
        H (w - ((S.filter fun x => decide (1 ≤ occCount hist x)).card + (3 - S.card)))
          (d - 1) (y - 1) ≤
      H w d y := by
  have hb := base_order_props
  have hlam := lamVal_props
  set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
  have hm_le : m ≤ 3 := (Finset.card_filter_le _ _).trans_eq hS3
  have hk_eq : m + (3 - S.card) = m := by rw [hS3]; omega
  rw [hk_eq] at hwk ⊢
  have hsum_le := sum_edgePenalty_le_linear S hist
  change (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ (m : ℝ) * lamVal + ((S.card - m : ℕ) : ℝ)
    at hsum_le
  rw [hS3] at hsum_le
  have hH_nn : 0 ≤ H (w - m) (d - 1) (y - 1) := (one_le_H _ _ _).trans' zero_le_one
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with hm1 | hm2 | hm3
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A1 := by
      refine hsum_le.trans ?_; rw [hm1]; unfold A1; norm_num; linarith
    rw [hm1] at hwk hH_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hH_nn).trans (A1_mul_H_le hy1 hyd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A2 := by
      refine hsum_le.trans ?_; rw [hm2]; unfold A2; norm_num; linarith
    rw [hm2] at hwk hH_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hH_nn).trans (A2_mul_H_le hy1 hyd hw hwk)
  · have hcoef : (∑ x ∈ S, edgePenalty (occCount hist x)) ≤ A3 := by
      refine hsum_le.trans ?_; rw [hm3]; unfold A3; norm_num
    rw [hm3] at hH_nn ⊢
    exact (mul_le_mul_of_nonneg_right hcoef hH_nn).trans (A3_mul_H_le hy1 hyd hw)

/-- Phase-2 `H(w, d, y)` bound in `buildTreeAux` (`canonicalSel`) whenever `(unfullXD D Q hist).card ≤ fuel`. -/
theorem sigmaUpperBound_canonical_phase2_le_H {n tMax : ℕ} {F : CNF n} (hF : IsKCNF 3 F) :
    let D := maximalMono3Disjoint F
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      CanonicalState D Q hist → Q.card + fuel = tMax → D.length ≤ Q.card →
      (unfullXD D Q hist).card ≤ fuel →
      sigmaUpperBound (buildTreeAux F tMax (canonicalSel F D) fuel Q hist) hist ≤
        H (3 * tMax - n - (shootCounters hist).2.2) fuel (unfullXD D Q hist).card := by
  intro D fuel
  induction fuel with
  | zero =>
      intro Q hist _ _ _ _
      simp [buildTreeAux, sigmaUpperBound, one_le_H]
  | succ fuel ih =>
      intro Q hist hSt hsum hge hy_le
      by_cases hcase1 : ∃ S ∈ mono3Sets F,
          Disjoint S Q ∧ (∀ x ∈ S ∩ D.foldl (· ∪ ·) ∅, occCount hist x < 2)
      · rw [buildTreeAux_succ']
        split_ifs with hT hB hlt
        · simp [sigmaUpperBound, one_le_H]
        · simp [sigmaUpperBound, one_le_H]
        · obtain ⟨_, _, hdisj, hnext⟩ := canonicalState_step hF hSt hT hB
          set S := canonicalSel F D Q hist
          set labs := finsetToSortedList S
          set hist' := hist ++ [S]
          have hlen_not : ¬ Q.card < D.length := by omega
          have hS_eq : S = hcase1.choose := by
            dsimp only [S, canonicalSel]
            simp only [hlen_not, ↓reduceDIte, hcase1]
          have hSmono : S ∈ mono3Sets F := by rw [hS_eq]; exact hcase1.choose_spec.1
          have hSdisj : Disjoint S Q := by rw [hS_eq]; exact hcase1.choose_spec.2.1
          have hSocc : ∀ x ∈ S ∩ D.foldl (· ∪ ·) ∅, occCount hist x < 2 := by
            intro x hx
            rw [hS_eq] at hx
            exact hcase1.choose_spec.2.2 x hx
          have hS3 : S.card = 3 := (mem_mono3Sets_spec hSmono).1
          have hDspec := maximalMono3Disjoint_spec F
          obtain ⟨x₀, hx₀⟩ := hDspec.2.2.1 S hSmono
          have hx₀S : x₀ ∈ S := (Finset.mem_inter.mp hx₀).1
          have hx₀XD : x₀ ∈ D.foldl (· ∪ ·) ∅ := (Finset.mem_inter.mp hx₀).2
          have hDpre : D <+: hist := hSt.2.2.2 hge
          have hx₀_occ1 : occCount hist x₀ = 1 := by
            have hge1 := mem_seenVars_of_prefix hDpre hx₀XD
            have hlt2 := hSocc x₀ hx₀
            omega
          have hx₀_notQ : x₀ ∉ Q := Finset.disjoint_left.mp hSdisj hx₀S
          have hx₀_unfull : x₀ ∈ unfullXD D Q hist := by
            rw [unfullXD, Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨⟨hx₀XD, hx₀_notQ⟩, hx₀_occ1⟩
          have hy_pos : 1 ≤ (unfullXD D Q hist).card := Finset.card_pos.mpr ⟨x₀, hx₀_unfull⟩
          have hm_pos : 1 ≤ (S.filter fun x => decide (1 ≤ occCount hist x)).card :=
            Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, decide_eq_true (by omega)⟩⟩
          have hhist' : ∀ T ∈ hist', T.card ≤ 3 := fun T hTmem => by
            rcases List.mem_append.mp hTmem with h | h
            · exact hSt.2.1 T h
            · rw [List.mem_singleton] at h; subst h; omega
          have hinv := shootCounters_global_invariant hist hSt.2.1
          have hinv' := shootCounters_global_invariant hist' hhist'
          have happ := shootCounters_append_singleton hist S
          dsimp only at happ
          set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
          set k := m + (3 - S.card)
          have hc22 : (shootCounters hist').2.2 = (shootCounters hist).2.2 + k := by
            change (shootCounters (hist ++ [S])).2.2 = _
            rw [happ]; dsimp only [k, m]; omega
          set w := 3 * tMax - n - (shootCounters hist).2.2
          have hw' : 3 * tMax - n - (shootCounters hist').2.2 = w - k := by
            rw [hc22, Nat.sub_add_eq]
          have hw_le : w ≤ 3 * (fuel + 1) := by have := hinv.2.2; have := hSt.1; omega
          have hwk_le : w - k ≤ 3 * fuel := by
            have := hinv'.2.2
            have hlen' : hist'.length = hist.length + 1 := by simp [hist']
            have := hSt.1
            omega
          have hunfull_sub : ∀ v ∈ S,
              unfullXD D (insert v Q) hist' ⊆ (unfullXD D Q hist).erase x₀ := by
            intro v _ z hz
            rw [unfullXD, Finset.mem_filter, Finset.mem_sdiff] at hz
            rcases hz with ⟨⟨hzXD, hznotQ'⟩, hzocc'⟩
            have hznotQ : z ∉ Q := fun h => hznotQ' (Finset.mem_insert_of_mem h)
            have hzocc_ge1 : 1 ≤ occCount hist z := mem_seenVars_of_prefix hDpre hzXD
            have hzapp : occCount hist' z = occCount hist z + (if z ∈ S then 1 else 0) :=
              occCount_append_singleton hist S z
            have hzocc1 : occCount hist z = 1 ∧ z ∉ S := by
              rw [hzapp] at hzocc'
              by_cases hzS : z ∈ S
              · simp [hzS] at hzocc'; omega
              · simp [hzS] at hzocc'; exact ⟨hzocc', hzS⟩
            have hne : z ≠ x₀ := by
              rintro rfl
              exact hzocc1.2 hx₀S
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzXD, hznotQ⟩, hzocc1.1⟩⟩
          have hy'_le : ∀ v ∈ S,
              (unfullXD D (insert v Q) hist').card ≤ (unfullXD D Q hist).card - 1 := by
            intro v hvS
            calc (unfullXD D (insert v Q) hist').card
                ≤ ((unfullXD D Q hist).erase x₀).card := Finset.card_le_card (hunfull_sub v hvS)
              _ = (unfullXD D Q hist).card - 1 := Finset.card_erase_of_mem hx₀_unfull
          have hchild_le : ∀ i : Fin labs.length,
              sigmaUpperBound
                (let Q' := insert labs[i] Q
                 if hasBotClause F Q' then .leaf Q' true
                 else buildTreeAux F tMax (canonicalSel F D) fuel Q' hist')
                (hist ++ [(Finset.univ : Finset (Fin labs.length)).image (fun j => labs[j])]) ≤
                H (w - k) fuel ((unfullXD D Q hist).card - 1) := by
            intro i
            rw [image_finsetToSortedList]
            dsimp only
            have hi_S : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
            have hi_not_Q : labs[i] ∉ Q := Finset.disjoint_left.mp hdisj hi_S
            have hcard' : (insert labs[i] Q).card = Q.card + 1 :=
              Finset.card_insert_of_notMem hi_not_Q
            have hy_i : (unfullXD D (insert labs[i] Q) hist').card ≤ fuel :=
              (hy'_le _ hi_S).trans (by omega)
            split_ifs with hb'
            · simp [sigmaUpperBound, one_le_H]
            · have hih := ih (insert labs[i] Q) hist' (hnext _ hi_S) (by omega)
                (by change D.length ≤ (insert labs[i] Q).card; rw [hcard']; omega) hy_i
              rw [hw'] at hih
              exact hih.trans (H_mono_y (hy'_le _ hi_S) (by omega))
          simp only [sigmaUpperBound]
          have hsum_child : (∑ i : Fin labs.length,
              edgePenalty (occCount hist labs[i]) *
                sigmaUpperBound
                  (if hasBotClause F (insert labs[i] Q) then .leaf (insert labs[i] Q) true
                   else buildTreeAux F tMax (canonicalSel F D) fuel (insert labs[i] Q) hist')
                  (hist ++ [(Finset.univ : Finset (Fin labs.length)).image fun j => labs[j]])) ≤
              (∑ i : Fin labs.length,
                edgePenalty (occCount hist labs[i]) *
                  H (w - k) fuel ((unfullXD D Q hist).card - 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (hchild_le i) (edgePenalty_nonneg _)
          refine hsum_child.trans ?_
          dsimp only [labs]
          rw [← Finset.sum_mul, sum_finsetToSortedList S (fun x => edgePenalty (occCount hist x))]
          exact sum_edgePenalty_A_step_case1 S hist hS3 hm_pos hy_pos hy_le hw_le hwk_le
        · simp [sigmaUpperBound, one_le_H]
      · exact (sigmaUpperBound_canonical_noCase1_le_G hF (fuel + 1) Q hist hSt hsum hge
          hcase1).trans (G_le_H hy_le)

private theorem canonical_phase1_bound {n tMax : ℕ} {F : CNF n} (hF : IsKCNF 3 F)
    (hm_le : (maximalMono3Disjoint F).length ≤ tMax) :
    let D := maximalMono3Disjoint F
    let m := D.length
    ∀ (k : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      CanonicalState D Q hist → Q.card + k = m →
      sigmaUpperBound (buildTreeAux F tMax (canonicalSel F D) (tMax - Q.card) Q hist) hist ≤
        (3 : ℝ) ^ k *
          (if tMax ≤ 3 * m then MPrime (3 * tMax - n) (tMax - m)
           else H (3 * tMax - n) (tMax - m) (2 * m)) := by
  intro D m k
  have hm_le' : m ≤ tMax := hm_le
  have hDspec := maximalMono3Disjoint_spec F
  induction k with
  | zero =>
      intro Q hist hSt hsum
      have hQm : Q.card = m := by omega
      have hpre := hSt.2.2.1 (by omega : Q.card ≤ D.length)
      have hhist_D : hist = D := by rw [hpre.1, hQm, List.take_length]
      have hshoot0 : (shootCounters hist).2.2 = 0 := by
        rw [hhist_D]
        have ht := shootCounters_take_D (fun S hS => (hDspec.1 S hS).1) hDspec.2.1 m (le_refl m)
        rw [List.take_length] at ht
        rw [ht]
      rw [pow_zero, one_mul, hQm]
      split_ifs with h3m
      · have hM := sigmaUpperBound_inv_le_MPrime (tMax := tMax) (F := F)
          (canonicalSel F D) (CanonicalState D)
          (fun Q' hist' hSt' hT hB => by
            obtain ⟨⟨C, hCF, hQ', hS', hS3⟩, _, _, hnext⟩ := canonicalState_step hF hSt' hT hB
            exact ⟨⟨C, hCF, hQ', hS', by rwa [← hS']⟩, hnext⟩)
          (tMax - Q.card) Q hist hSt (by omega) hSt.1 hSt.2.1
        rw [hshoot0, Nat.sub_zero, hQm] at hM
        exact hM
      · have hXD_card : (D.foldl (· ∪ ·) ∅).card = 3 * m :=
          card_foldl_union_eq_three_mul D (fun S hS => (hDspec.1 S hS).1) hDspec.2.1
        have hQ_sub : Q ⊆ D.foldl (· ∪ ·) ∅ := by
          have := hpre.2
          rwa [hQm, List.take_length] at this
        have hunfull_le : (unfullXD D Q hist).card ≤ 2 * m := by
          calc (unfullXD D Q hist).card
              ≤ (D.foldl (· ∪ ·) ∅ \ Q).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = (D.foldl (· ∪ ·) ∅).card - Q.card := Finset.card_sdiff_of_subset hQ_sub
            _ = 2 * m := by omega
        have hy_le : (unfullXD D Q hist).card ≤ tMax - Q.card := by omega
        have hH := sigmaUpperBound_canonical_phase2_le_H (tMax := tMax) hF
          (tMax - Q.card) Q hist hSt (by dsimp only [m] at *; omega) hQm.ge hy_le
        rw [hshoot0, Nat.sub_zero, hQm] at hH
        exact hH.trans (H_mono_y hunfull_le (by dsimp only [m] at *; omega))
  | succ k ih =>
      intro Q hist hSt hsum
      have hQ_lt_m : Q.card < m := by omega
      have hQ_lt_t : Q.card < tMax := by omega
      have hfuel_eq : tMax - Q.card = (tMax - (Q.card + 1)) + 1 := by omega
      let target := if tMax ≤ 3 * m then MPrime (3 * tMax - n) (tMax - m)
        else H (3 * tMax - n) (tMax - m) (2 * m)
      change sigmaUpperBound
          (buildTreeAux F tMax (canonicalSel F D) (tMax - Q.card) Q hist) hist ≤
        (3 : ℝ) ^ (k + 1) * target
      have htarget_ge1 : 1 ≤ target := by
        dsimp only [target]
        split_ifs
        · exact one_le_MPrime _ _
        · exact one_le_H _ _ _
      rw [hfuel_eq, buildTreeAux_succ']
      split_ifs with hT hB
      · simp only [sigmaUpperBound]
        have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      · simp only [sigmaUpperBound]
        have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      · obtain ⟨_, _, hdisj, hnext⟩ := canonicalState_step hF hSt hT hB
        set S := canonicalSel F D Q hist
        set labs := finsetToSortedList S
        set hist' := hist ++ [S]
        have hQ_lt_D : Q.card < D.length := hQ_lt_m
        have hS_eq : S = D[Q.card]'hQ_lt_m := by
          dsimp only [S, canonicalSel]
          simp only [hQ_lt_D, ↓reduceDIte]
        have hS3 : S.card = 3 := by
          rw [hS_eq]; exact (hDspec.1 _ (List.getElem_mem hQ_lt_m)).1
        have hlen_labs : labs.length = 3 := by rw [length_finsetToSortedList', hS3]
        have hpre_hist : hist = D.take Q.card := (hSt.2.2.1 hQ_lt_m.le).1
        have hchild_le : ∀ i : Fin labs.length,
            edgePenalty (occCount hist labs[i]) *
              sigmaUpperBound
                (let Q' := insert labs[i] Q
                 if hasBotClause F Q' then .leaf Q' true
                 else buildTreeAux F tMax (canonicalSel F D) (tMax - (Q.card + 1)) Q' hist')
                (hist ++ [(Finset.univ : Finset (Fin labs.length)).image (fun j => labs[j])]) ≤
              (3 : ℝ) ^ k * target := by
          intro i
          rw [image_finsetToSortedList]
          dsimp only
          have hi_S : labs[i] ∈ S := (mem_finsetToSortedList' S _).mp (List.getElem_mem i.isLt)
          have hi_D : labs[i] ∈ D[Q.card]'hQ_lt_m := by rw [← hS_eq]; exact hi_S
          have hocc0 : occCount hist labs[i] = 0 := by
            have h0 := occCount_take_eq_zero hDspec.2.1 hQ_lt_m hi_D
            rwa [← hpre_hist] at h0
          rw [hocc0, edgePenalty_zero, one_mul]
          have hi_not_Q : labs[i] ∉ Q := Finset.disjoint_left.mp hdisj hi_S
          have hcard' : (insert labs[i] Q).card = Q.card + 1 :=
            Finset.card_insert_of_notMem hi_not_Q
          split_ifs with hb'
          · simp only [sigmaUpperBound]
            have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            nlinarith
          · have hih := ih (insert labs[i] Q) hist' (hnext _ hi_S) (by omega)
            rwa [hcard'] at hih
        simp only [sigmaUpperBound]
        calc (∑ i : Fin labs.length,
              edgePenalty (occCount hist labs[i]) *
                sigmaUpperBound
                  (if hasBotClause F (insert labs[i] Q) then .leaf (insert labs[i] Q) true
                   else buildTreeAux F tMax (canonicalSel F D)
                     (tMax - (Q.card + 1)) (insert labs[i] Q) hist')
                  (hist ++ [(Finset.univ : Finset (Fin labs.length)).image fun j => labs[j]]))
            ≤ ∑ _i : Fin labs.length, (3 : ℝ) ^ k * target :=
                Finset.sum_le_sum fun i _ => hchild_le i
          _ = (labs.length : ℝ) * ((3 : ℝ) ^ k * target) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (3 : ℝ) ^ (k + 1) * target := by
                rw [hlen_labs]; push_cast; rw [pow_succ']; ring

private theorem pairwise_disjoint_hit_le_card {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (Y : Finset (Fin n)),
      L.Pairwise Disjoint → (∀ S ∈ L, (S ∩ Y).Nonempty) → L.length ≤ Y.card := by
  intro L
  induction L with
  | nil => intro Y _ _; simp
  | cons a t ih =>
      intro Y hPair hhit
      rw [List.pairwise_cons] at hPair
      obtain ⟨y, hy⟩ := hhit a List.mem_cons_self
      have hya : y ∈ a := (Finset.mem_inter.mp hy).1
      have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
      have hhit' : ∀ S ∈ t, (S ∩ Y.erase y).Nonempty := by
        intro S hSt
        obtain ⟨z, hz⟩ := hhit S (List.mem_cons_of_mem _ hSt)
        have hzS := (Finset.mem_inter.mp hz).1
        have hzY := (Finset.mem_inter.mp hz).2
        have hne : z ≠ y := by
          rintro rfl
          exact Finset.disjoint_left.mp (hPair.1 S hSt) hya hzS
        exact ⟨z, Finset.mem_inter.mpr ⟨hzS, Finset.mem_erase.mpr ⟨hne, hzY⟩⟩⟩
      have iht := ih (Y.erase y) hPair.2 hhit'
      have hcard_erase : (Y.erase y).card = Y.card - 1 := Finset.card_erase_of_mem hyY
      have hy_pos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨y, hyY⟩
      simp only [List.length_cons]
      omega

private theorem maximalMono3Disjoint_length_le_of_transversal {n : ℕ} {F : CNF n}
    {Y : Finset (Fin n)} (hY : IsTransversal F Y) :
    (maximalMono3Disjoint F).length ≤ Y.card := by
  have hDspec := maximalMono3Disjoint_spec F
  refine pairwise_disjoint_hit_le_card (maximalMono3Disjoint F) Y hDspec.2.1 fun S hS => ?_
  have hCF := (hDspec.1 S hS).2
  obtain ⟨l, hlC, hlY⟩ := hY _ hCF
  obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hlC
  have hvY : v ∈ Y := by simpa [assignOfSet] using hlY
  exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvY⟩⟩

private theorem canonicalSigma_le_lemma41_rhs {n t : ℕ} {F : CNF n} (hF : IsKCNF 3 F)
    (hm_le : (maximalMono3Disjoint F).length ≤ t) (htn : t ≤ n) :
    sigmaUpperBound (canonicalTree F t) [] ≤
      (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) := by
  set D := maximalMono3Disjoint F
  set m := D.length
  have hDspec := maximalMono3Disjoint_spec F
  have hbase : sigmaUpperBound (canonicalTree F t) [] ≤
      (3 : ℝ) ^ m *
        (if t ≤ 3 * m then MPrime (3 * t - n) (t - m)
         else H (3 * t - n) (t - m) (2 * m)) := by
    unfold canonicalTree buildTree
    by_cases hb : hasBotClause F ∅
    · simp only [hb, ↓reduceIte, sigmaUpperBound]
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤
          (if t ≤ 3 * m then MPrime (3 * t - n) (t - m)
           else H (3 * t - n) (t - m) (2 * m)) := by
        split_ifs
        · exact one_le_MPrime _ _
        · exact one_le_H _ _ _
      nlinarith
    · simp only [hb, ↓reduceIte]
      have hph := canonical_phase1_bound hF hm_le m ∅ [] (canonicalState_root D) (by simp [m, D])
      simp only [Finset.card_empty, Nat.sub_zero] at hph
      dsimp only [m, D] at *
      exact hph
  refine hbase.trans ?_
  split_ifs with h3m
  · exact lemma41_m_ge_t_div_3 h3m hDspec.2.2.2 hm_le
  · exact lemma41_m_lt_t_div_3 (by omega) htn

/-- Expected survival bound `canonicalSigma F` of the canonical `Section 5.1` transversal tree
`canonicalTree F (tau F)` at depth `tau F`. -/
noncomputable def canonicalSigma {n : ℕ} (F : CNF n) : ℝ :=
  sigmaUpperBound (canonicalTree F (tau F)) []

/-- `(minTransversals F).card ≤ canonicalSigma F` (`Fact 20` + `Lemma 39` combined). -/
theorem card_minTransversals_le_canonicalSigma {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) :
    ((minTransversals F).card : ℝ) ≤ canonicalSigma F := by
  have hspec := buildTree_canonical_spec hF (tau F)
  have hsub : (minTransversals F).card ≤ (minTransversalsLe F (tau F)).card :=
    Finset.card_le_card (minTransversals_subset_le F)
  have hsub_r : ((minTransversals F).card : ℝ) ≤ ((minTransversalsLe F (tau F)).card : ℝ) := by
    exact_mod_cast hsub
  exact hsub_r.trans ((card_minTransversalsLe_le_sigmaTree hspec.1 hspec.2.1 hspec.2.2).trans
    (sigmaTree_le_sigmaUpperBound hspec.1))

/-- **`Theorem 4` (Local Enumeration `Enum(3, t)` Survival Bound):**
For every `3`-CNF `F` on `n` variables with `tau F = t` and `2 * t ≤ n`,
`canonicalSigma F ≤ 3^t` when `3 * t ≤ n`, and `canonicalSigma F ≤ (15982 / 10000)^n * (n + 1)`
uniformly across all `2 * t ≤ n`. -/
theorem gppst24_theorem4_local_enum_3 :
    ∀ (n t : ℕ) (F : CNF n),
      IsKCNF 3 F → tau F = t → 2 * t ≤ n →
      (3 * t ≤ n → canonicalSigma F ≤ (3 : ℝ) ^ t) ∧
      (canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) := by
  intro n t F hF htau h2t
  by_cases hsat : Satisfiable F
  · obtain ⟨Y, hY, hYcard⟩ := exists_transversal_card_tau hsat
    have hm_le : (maximalMono3Disjoint F).length ≤ t := by
      have := maximalMono3Disjoint_length_le_of_transversal hY
      omega
    have h41 : canonicalSigma F ≤ (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) := by
      unfold canonicalSigma
      rw [htau]
      exact canonicalSigma_le_lemma41_rhs hF hm_le (by omega)
    refine ⟨fun h3t => ?_, ?_⟩
    · have hsub : 3 * t - n = 0 := by omega
      have hdiv : t / 3 + (t - t / 3) = t := by omega
      have h41' := h41
      rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
      exact h41'
    · by_cases h3t : 3 * t ≤ n
      · have hsub : 3 * t - n = 0 := by omega
        have hdiv : t / 3 + (t - t / 3) = t := by omega
        have h41' := h41
        rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
        have hc1 := (thm4_case1_bound h3t).2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
        calc canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n := h41'.trans hc1
          _ ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1) :=
            le_mul_of_one_le_right (pow_nonneg (by norm_num) n) hn1
      · exact h41.trans (thm4_half_bound h2t (by omega))
  · have ht0 : t = 0 := by
      rw [← htau]
      unfold tau
      have h_emp : { k : ℕ | ∃ S : Finset (Fin n), IsTransversal F S ∧ S.card = k } = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro S hS _
        exact hsat ⟨assignOfSet S, hS⟩
      rw [h_emp, Nat.sInf_empty]
    subst ht0
    have hsig : canonicalSigma F = 1 := by
      unfold canonicalSigma canonicalTree buildTree
      rw [htau]
      split_ifs <;> simp [buildTreeAux, sigmaUpperBound]
    rw [hsig]
    refine ⟨fun _ => by norm_num, ?_⟩
    have hp1 : (1 : ℝ) ≤ (15982 / 10000 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hp2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    nlinarith

/-- Refined parameter-dependent `Theorem 4` bounds on `minTransversalsLe F t` for all `2 * t ≤ n`
(including `7 * t ≤ 3 * n` and `n < 3 * t`). -/
theorem card_minTransversalsLe_le_thm4_refined {n t : ℕ} {F : CNF n} (hF : IsKCNF 3 F)
    (h2t : 2 * t ≤ n) :
    (3 * t ≤ n → ((minTransversalsLe F t).card : ℝ) ≤ (3 : ℝ) ^ t) ∧
    (7 * t ≤ 3 * n → ((minTransversalsLe F t).card : ℝ) ≤
      (1164 / 1000 : ℝ) ^ n * (19023 / 10000 : ℝ) ^ t) ∧
    ((minTransversalsLe F t).card : ℝ) ≤
      2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t ∧
    ((minTransversalsLe F t).card : ℝ) ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1) := by
  by_cases hm_le : (maximalMono3Disjoint F).length ≤ t
  · have hspec := buildTree_canonical_spec hF t
    have hcard_le : ((minTransversalsLe F t).card : ℝ) ≤
        sigmaUpperBound (canonicalTree F t) [] :=
      (card_minTransversalsLe_le_sigmaTree hspec.1 hspec.2.1 hspec.2.2).trans
        (sigmaTree_le_sigmaUpperBound hspec.1)
    have h41 : ((minTransversalsLe F t).card : ℝ) ≤
        (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) :=
      hcard_le.trans (canonicalSigma_le_lemma41_rhs hF hm_le (by omega))
    refine ⟨fun h3t => ?_, fun h7t => ?_, ?_, ?_⟩
    · have hsub : 3 * t - n = 0 := by omega
      have hdiv : t / 3 + (t - t / 3) = t := by omega
      have h41' := h41
      rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
      exact h41'
    · by_cases h3t : 3 * t ≤ n
      · have hsub : 3 * t - n = 0 := by omega
        have hdiv : t / 3 + (t - t / 3) = t := by omega
        have h41' := h41
        rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
        exact h41'.trans (thm4_case1_bound h3t).1
      · exact h41.trans (thm4_case2_bound h2t (by omega) h7t)
    · by_cases h3t : 3 * t ≤ n
      · have hsub : 3 * t - n = 0 := by omega
        have hdiv : t / 3 + (t - t / 3) = t := by omega
        have h41' := h41
        rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
        have hb1 : (3 : ℝ) ≤ (11962 / 10000 : ℝ) ^ 3 * (17851 / 10000 : ℝ) := by norm_num
        have hn : n = 3 * t + (n - 3 * t) := by omega
        have hpow : (3 : ℝ) ^ t ≤ 2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by
          calc (3 : ℝ) ^ t
              ≤ ((11962 / 10000 : ℝ) ^ 3 * (17851 / 10000 : ℝ)) ^ t :=
                pow_le_pow_left₀ (by norm_num) hb1 t
            _ = (11962 / 10000 : ℝ) ^ (3 * t) * (17851 / 10000 : ℝ) ^ t := by
                rw [mul_pow, ← pow_mul, mul_comm 3 t]
            _ ≤ (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact pow_le_pow_right₀ (by norm_num) h3t
            _ ≤ 2 * ((11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t) := by
                have hp : 0 ≤ (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by positivity
                linarith
            _ = 2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by ring
        exact h41'.trans hpow
      · exact h41.trans (thm4_case3_bound h2t (by omega))
    · by_cases h3t : 3 * t ≤ n
      · have hsub : 3 * t - n = 0 := by omega
        have hdiv : t / 3 + (t - t / 3) = t := by omega
        have h41' := h41
        rw [hsub, MPrime_zero_left, ← pow_add, hdiv] at h41'
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
        exact h41'.trans ((thm4_case1_bound h3t).2.trans
          (le_mul_of_one_le_right (pow_nonneg (by norm_num) n) hn1))
      · exact h41.trans (thm4_half_bound h2t (by omega))
  · have hemp : minTransversalsLe F t = ∅ := by
      ext S
      simp only [mem_minTransversalsLe, Finset.notMem_empty, iff_false, not_and, not_le]
      intro hS
      have := maximalMono3Disjoint_length_le_of_transversal hS.1
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    refine ⟨fun _ => by positivity, fun _ => by positivity, by positivity, by positivity⟩

/-- XOR-shifted local enumeration (`Enum(3, t)`) from any initial assignment `α`:
the number of `α`-minimal satisfying assignments of `F` within Hamming distance `t` of `α` is
bounded by `(15982 / 10000)^n * (n + 1)` whenever `2 * t ≤ n`. -/
theorem card_alphaMinimal_le_thm4 {n t : ℕ} (F : CNF n) (α : Assignment n)
    (hF : IsKCNF 3 F) (h2t : 2 * t ≤ n) :
    ((Finset.univ.filter fun β : Assignment n =>
        cnfHolds β F ∧ hammingDist β α ≤ t ∧
        IsMinimalTransversal (shiftCNF α F) (Finset.univ.filter fun i => β i ≠ α i)).card : ℝ) ≤
      (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1) := by
  have hcard_le : (Finset.univ.filter fun β : Assignment n =>
      cnfHolds β F ∧ hammingDist β α ≤ t ∧
      IsMinimalTransversal (shiftCNF α F) (Finset.univ.filter fun i => β i ≠ α i)).card ≤
      (minTransversalsLe (shiftCNF α F) t).card := by
    refine Finset.card_le_card_of_injOn
      (fun β => Finset.univ.filter fun i => β i ≠ α i) ?_ ?_
    · intro β hβ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hβ
      rw [Finset.mem_coe, mem_minTransversalsLe]
      exact ⟨hβ.2.2, hβ.2.1⟩
    · intro β₁ _ β₂ _ heq
      funext i
      have hmem := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : β₁ i <;> cases h2 : β₂ i <;> cases ha : α i <;> simp_all
  have hr : ((Finset.univ.filter fun β : Assignment n =>
      cnfHolds β F ∧ hammingDist β α ≤ t ∧
      IsMinimalTransversal (shiftCNF α F) (Finset.univ.filter fun i => β i ≠ α i)).card : ℝ) ≤
      ((minTransversalsLe (shiftCNF α F) t).card : ℝ) := by
    exact_mod_cast hcard_le
  exact hr.trans (card_minTransversalsLe_le_thm4_refined (shiftCNF_kcnf α hF) h2t).2.2.2

/-! ## Section 3: `Sigma3KCircuit`, `Proposition 3`, `Corollary 5`, and `R^+(n, t, 3)` -/

/-- Depth-3 OR-AND-OR Boolean circuit with bottom fan-in at most `k` (`Σ_3^k`), represented as
a list of `k`-CNF subformulas whose disjunction forms the top `OR` gate. -/
structure Sigma3KCircuit (n k : ℕ) where
  -- The list of middle `k`-CNF subformulas fed into the top `OR` gate.
  clauses : List (CNF n)
  -- Bottom fan-in bound: every clause in every subformula has width at most `k`.
  fanin_le : ∀ φ ∈ clauses, IsKCNF k φ

/-- Evaluate a `Sigma3KCircuit n k` on Boolean assignment `x : Assignment n`. -/
def Sigma3KCircuit.eval {n k : ℕ} (C : Sigma3KCircuit n k) (x : Assignment n) : Bool :=
  C.clauses.any fun φ => decide (cnfHolds x φ)

/-- Characterization of `Sigma3KCircuit.eval x = true` as satisfaction of some subformula `φ`. -/
theorem Sigma3KCircuit.eval_eq_true_iff {n k : ℕ} (C : Sigma3KCircuit n k) (x : Assignment n) :
    C.eval x = true ↔ ∃ φ ∈ C.clauses, cnfHolds x φ := by
  simp [Sigma3KCircuit.eval]

/-- Top fan-in size of `C : Sigma3KCircuit n k` (number of middle `k`-CNF subformulas). -/
def Sigma3KCircuit.size {n k : ℕ} (C : Sigma3KCircuit n k) : ℕ :=
  C.clauses.length

/-- Total size of `C : Sigma3KCircuit n k` counting middle subformulas plus all bottom clauses. -/
def Sigma3KCircuit.totalSize {n k : ℕ} (C : Sigma3KCircuit n k) : ℕ :=
  C.clauses.length + (C.clauses.map Finset.card).sum

/-- `C.size ≤ C.totalSize`. -/
theorem Sigma3KCircuit.size_le_totalSize {n k : ℕ} (C : Sigma3KCircuit n k) :
    C.size ≤ C.totalSize :=
  Nat.le_add_right _ _

/-- Hamming weight of `assignOfSet S` equals `S.card`. -/
theorem hammingWeight_assignOfSet {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (assignOfSet S) = S.card := by
  unfold hammingWeight assignOfSet
  have h : (Finset.univ.filter fun i : Fin n => decide (i ∈ S) = true) = S := by
    ext i; simp
  rw [h]

/-- **`Proposition 3` (`GPPST '24`):** Any `Σ_3^3` circuit computing `Maj_{2m}` covers every
weight-`m` input `S` as a minimum-size transversal of some `3`-CNF subformula `φ ∈ C.clauses`
having `tau φ = m`. -/
theorem gppst24_proposition3_sigma3_cover {m : ℕ} (C : Sigma3KCircuit (2 * m) 3)
    (hcomp : ∀ x : Fin (2 * m) → Bool, C.eval x = maj (2 * m) x) :
    (∀ S : Finset (Fin (2 * m)), S.card = m →
      ∃ φ ∈ C.clauses, tau φ = m ∧ S ∈ minTransversals φ) ∧
    (2 * m).choose m ≤
      ∑ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m), (minTransversals φ).card := by
  have hcov : ∀ S : Finset (Fin (2 * m)), S.card = m →
      ∃ φ ∈ C.clauses, tau φ = m ∧ S ∈ minTransversals φ := by
    intro S hS
    have hmaj : maj (2 * m) (assignOfSet S) = true := by
      unfold maj thK
      rw [hammingWeight_assignOfSet, hS]
      simp [show (2 * m + 1) / 2 = m by omega]
    have hev : C.eval (assignOfSet S) = true := (hcomp (assignOfSet S)).trans hmaj
    obtain ⟨φ, hφC, hφholds⟩ := (C.eval_eq_true_iff (assignOfSet S)).mp hev
    have hS_tr : IsTransversal φ S := hφholds
    have hsat : Satisfiable φ := ⟨assignOfSet S, hφholds⟩
    have hge_m : ∀ T : Finset (Fin (2 * m)), IsTransversal φ T → m ≤ T.card := by
      intro T hT
      have hCT : C.eval (assignOfSet T) = true :=
        (C.eval_eq_true_iff _).mpr ⟨φ, hφC, hT⟩
      have hmajT : maj (2 * m) (assignOfSet T) = true := (hcomp _).symm.trans hCT
      unfold maj thK at hmajT
      rw [hammingWeight_assignOfSet, decide_eq_true_eq] at hmajT
      omega
    obtain ⟨T₀, hT₀, hT₀_tau⟩ := exists_transversal_card_tau hsat
    have htau_ge : m ≤ tau φ := hT₀_tau ▸ hge_m T₀ hT₀
    have htau_le : tau φ ≤ m := (tau_le_card hS_tr).trans_eq hS
    have htau : tau φ = m := by omega
    refine ⟨φ, hφC, htau, (mem_minTransversals_iff hsat).mpr ⟨hS_tr, by omega⟩⟩
  refine ⟨hcov, ?_⟩
  have hsub : (Finset.univ : Finset (Fin (2 * m))).powersetCard m ⊆
      (C.clauses.toFinset.filter (fun φ => tau φ = m)).biUnion minTransversals := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨φ, hφC, htau, hSmem⟩ := hcov S hS.2
    rw [Finset.mem_biUnion]
    exact ⟨φ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hφC, htau⟩, hSmem⟩
  calc (2 * m).choose m
      = ((Finset.univ : Finset (Fin (2 * m))).powersetCard m).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((C.clauses.toFinset.filter (fun φ => tau φ = m)).biUnion minTransversals).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m), (minTransversals φ).card :=
        Finset.card_biUnion_le

/-- Even-`n` `Corollary 5` lower bound for `Maj_{2m}` on `Sigma3KCircuit (2 * m) 3`. -/
theorem gppst24_corollary5_even_maj_lb (m : ℕ) (C : Sigma3KCircuit (2 * m) 3)
    (hcomp : ∀ x : Fin (2 * m) → Bool, C.eval x = maj (2 * m) x) :
    (1251 / 1000 : ℝ) ^ (2 * m) / (4 * ((2 * m : ℝ) + 1) ^ 2) ≤ (C.size : ℝ) := by
  have hprop := (gppst24_proposition3_sigma3_cover C hcomp).2
  have hprop_r : ((2 * m).choose m : ℝ) ≤
      ∑ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m),
        ((minTransversals φ).card : ℝ) := by
    exact_mod_cast hprop
  have hterm : ∀ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m),
      ((minTransversals φ).card : ℝ) ≤ (15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1) := by
    intro φ hφ
    rw [Finset.mem_filter, List.mem_toFinset] at hφ
    have hK := C.fanin_le φ hφ.1
    have h4 := (gppst24_theorem4_local_enum_3 (2 * m) m φ hK hφ.2 (le_refl _)).2
    push_cast at h4
    exact (card_minTransversals_le_canonicalSigma hK).trans h4
  have hsum_le : ((2 * m).choose m : ℝ) ≤
      (C.size : ℝ) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1)) := by
    calc ((2 * m).choose m : ℝ)
        ≤ ∑ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m),
            ((minTransversals φ).card : ℝ) := hprop_r
      _ ≤ ∑ _φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m),
            ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1)) := Finset.sum_le_sum hterm
      _ = ((C.clauses.toFinset.filter (fun φ => tau φ = m)).card : ℝ) *
            ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.size : ℝ) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (C.clauses.toFinset.filter (fun φ => tau φ = m)).card ≤ C.size :=
            (Finset.card_filter_le _ _).trans (List.toFinset_card_le C.clauses)
          exact_mod_cast hc
  have hmid := two_pow_le_mul_choose_middle (2 * m)
  rw [show (2 * m) / 2 = m by omega] at hmid
  have hmid_r : (2 : ℝ) ^ (2 * m) ≤ ((2 * m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hmid
  have h2_le : (2 : ℝ) ^ (2 * m) ≤
      (C.size : ℝ) * (((2 * m : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1))) := by
    calc (2 : ℝ) ^ (2 * m)
        ≤ ((2 * m : ℝ) + 1) * ((2 * m).choose m : ℝ) := hmid_r
      _ ≤ ((2 * m : ℝ) + 1) *
            ((C.size : ℝ) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (C.size : ℝ) * (((2 * m : ℝ) + 1) *
            ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1))) := by ring
  have hden_pos : 0 < ((2 * m : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1)) := by
    positivity
  have hdiv_le : (2 : ℝ) ^ (2 * m) /
      (((2 * m : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ (2 * m) * ((2 * m : ℝ) + 1))) ≤
      (C.size : ℝ) :=
    (div_le_iff₀ hden_pos).mpr h2_le
  have hc := cor5_arith_step (2 * m)
  push_cast at hc
  exact hc.trans hdiv_le

private def embLit {n : ℕ} (l : Lit n) : Lit (n + 1) :=
  ⟨l.var.castSucc, l.val⟩

private theorem embLit_injective {n : ℕ} : Function.Injective (embLit (n := n)) := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  simp only [embLit, Lit.mk.injEq] at h
  have hv : v₁ = v₂ := Fin.castSucc_injective n h.1
  rw [hv, h.2]

private def restrictClauseLastTrue {n : ℕ} (cl : Clause (n + 1)) : Option (Clause n) :=
  if (⟨Fin.last n, true⟩ : Lit (n + 1)) ∈ cl then none
  else some ((Finset.univ : Finset (Lit n)).filter fun l => embLit l ∈ cl)

private theorem restrictClauseLastTrue_none_holds {n : ℕ} {cl : Clause (n + 1)} :
    restrictClauseLastTrue cl = none → ∀ y : Fin n → Bool, clauseHolds (Fin.snoc y true) cl := by
  intro hnone y
  unfold restrictClauseLastTrue at hnone
  split_ifs at hnone with hmem
  exact ⟨⟨Fin.last n, true⟩, hmem, by simp⟩

private theorem restrictClauseLastTrue_some_spec {n : ℕ} {cl : Clause (n + 1)} {cl' : Clause n}
    (hsome : restrictClauseLastTrue cl = some cl') :
    cl'.card ≤ cl.card ∧
    ∀ y : Fin n → Bool, clauseHolds y cl' ↔ clauseHolds (Fin.snoc y true) cl := by
  unfold restrictClauseLastTrue at hsome
  by_cases hmem : (⟨Fin.last n, true⟩ : Lit (n + 1)) ∈ cl
  · simp [hmem] at hsome
  · simp only [hmem, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    refine ⟨?_, fun y => ?_⟩
    · have himg : ((Finset.univ : Finset (Lit n)).filter fun l => embLit l ∈ cl).image embLit ⊆
          cl := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
        exact (Finset.mem_filter.mp hl').2
      calc ((Finset.univ : Finset (Lit n)).filter fun l => embLit l ∈ cl).card
          = (((Finset.univ : Finset (Lit n)).filter fun l => embLit l ∈ cl).image embLit).card :=
            (Finset.card_image_of_injective _ embLit_injective).symm
        _ ≤ cl.card := Finset.card_le_card himg
    · constructor
      · rintro ⟨l', hl', hly⟩
        rw [Finset.mem_filter] at hl'
        refine ⟨embLit l', hl'.2, ?_⟩
        simpa [embLit, Fin.snoc_castSucc] using hly
      · rintro ⟨⟨v, val⟩, hl, hly⟩
        dsimp only at hly
        by_cases hv : v = Fin.last n
        · subst hv
          rw [Fin.snoc_last] at hly
          subst hly
          exact absurd hl hmem
        · let i : Fin n := ⟨v.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt)
            (fun h => hv (Fin.ext h))⟩
          have hi : i.castSucc = v := Fin.ext rfl
          rw [← hi, Fin.snoc_castSucc] at hly
          exact ⟨⟨i, val⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [embLit, hi] using hl⟩,
            hly⟩

private def restrictCNFLastTrue {n : ℕ} (φ : CNF (n + 1)) : CNF n :=
  φ.biUnion fun cl =>
    match restrictClauseLastTrue cl with
    | none => ∅
    | some cl' => {cl'}

private theorem restrictCNFLastTrue_kcnf {n k : ℕ} {φ : CNF (n + 1)} (hφ : IsKCNF k φ) :
    IsKCNF k (restrictCNFLastTrue φ) := by
  intro cl' hcl'
  unfold restrictCNFLastTrue at hcl'
  rw [Finset.mem_biUnion] at hcl'
  obtain ⟨cl, hcl, hmem⟩ := hcl'
  cases hres : restrictClauseLastTrue cl with
  | none => rw [hres] at hmem; simp at hmem
  | some cl'' =>
      rw [hres] at hmem
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      exact (restrictClauseLastTrue_some_spec hres).1.trans (hφ cl hcl)

private theorem cnfHolds_restrictCNFLastTrue_iff {n : ℕ} (φ : CNF (n + 1)) (y : Fin n → Bool) :
    cnfHolds y (restrictCNFLastTrue φ) ↔ cnfHolds (Fin.snoc y true) φ := by
  constructor
  · intro hy cl hcl
    cases hres : restrictClauseLastTrue cl with
    | none => exact restrictClauseLastTrue_none_holds hres y
    | some cl' =>
        have hmem : cl' ∈ restrictCNFLastTrue φ := by
          unfold restrictCNFLastTrue
          rw [Finset.mem_biUnion]
          exact ⟨cl, hcl, by rw [hres]; simp⟩
        exact ((restrictClauseLastTrue_some_spec hres).2 y).mp (hy cl' hmem)
  · intro hsnoc cl' hcl'
    unfold restrictCNFLastTrue at hcl'
    rw [Finset.mem_biUnion] at hcl'
    obtain ⟨cl, hcl, hmem⟩ := hcl'
    cases hres : restrictClauseLastTrue cl with
    | none => rw [hres] at hmem; simp at hmem
    | some cl'' =>
        rw [hres] at hmem
        simp only [Finset.mem_singleton] at hmem
        subst hmem
        exact ((restrictClauseLastTrue_some_spec hres).2 y).mpr (hsnoc cl hcl)

/-- Restrict a `Sigma3KCircuit (n + 1) k` by fixing the last coordinate `x_n := true`. -/
def restrictCircuitLastTrue {n k : ℕ} (C : Sigma3KCircuit (n + 1) k) : Sigma3KCircuit n k where
  clauses := C.clauses.map restrictCNFLastTrue
  fanin_le := by
    intro φ' hφ'
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    exact restrictCNFLastTrue_kcnf (C.fanin_le φ hφ)

/-- Evaluation of `restrictCircuitLastTrue C` on `y` equals `C.eval (Fin.snoc y true)`. -/
theorem restrictCircuitLastTrue_eval {n k : ℕ} (C : Sigma3KCircuit (n + 1) k) (y : Fin n → Bool) :
    (restrictCircuitLastTrue C).eval y = C.eval (Fin.snoc y true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Sigma3KCircuit.eval_eq_true_iff, restrictCircuitLastTrue, List.mem_map]
  constructor
  · rintro ⟨φ', ⟨φ, hφ, rfl⟩, hholds⟩
    exact ⟨φ, hφ, (cnfHolds_restrictCNFLastTrue_iff φ y).mp hholds⟩
  · rintro ⟨φ, hφ, hholds⟩
    exact ⟨restrictCNFLastTrue φ, ⟨φ, hφ, rfl⟩, (cnfHolds_restrictCNFLastTrue_iff φ y).mpr hholds⟩

/-- `restrictCircuitLastTrue` preserves top fan-in `.size`. -/
theorem restrictCircuitLastTrue_size {n k : ℕ} (C : Sigma3KCircuit (n + 1) k) :
    (restrictCircuitLastTrue C).size = C.size := by
  simp [Sigma3KCircuit.size, restrictCircuitLastTrue]

/-- Fixing `x_{last} := true` adds `1` to `hammingWeight`. -/
theorem hammingWeight_snoc_true {n : ℕ} (y : Fin n → Bool) :
    hammingWeight (Fin.snoc y true) = hammingWeight y + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter fun i : Fin (n + 1) =>
      (Fin.snoc y true : Fin (n + 1) → Bool) i = true) =
      insert (Fin.last n) ((Finset.univ.filter fun j : Fin n => y j = true).image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · let j : Fin n := ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        (fun h => hi (Fin.ext h))⟩
      have hj : j.castSucc = i := Fin.ext rfl
      rw [← hj, Fin.snoc_castSucc]
      simp only [Fin.castSucc_ne_last, false_or]
      constructor
      · intro hy; exact ⟨j, hy, rfl⟩
      · rintro ⟨j', hy', hj'⟩
        rw [← Fin.castSucc_injective n hj']
        exact hy'
  have hnot : Fin.last n ∉
      (Finset.univ.filter fun j : Fin n => y j = true).image Fin.castSucc := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last j hj
  rw [hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

/-- Odd-`n` majority reduces to even-`n` majority upon restricting `x_{2m} := true`
(`[P2-GPPST24-ODD-N-COR5]`). -/
theorem maj_odd_snoc_true {m : ℕ} (y : Fin (2 * m) → Bool) :
    maj (2 * m + 1) (Fin.snoc y true) = maj (2 * m) y := by
  unfold maj thK
  rw [hammingWeight_snoc_true]
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  simp

/-- Explicit **`Corollary 5`** (`GPPST '24`): for ALL `n : ℕ` (both even and odd), any `Σ_3^3`
circuit computing `Maj_n` has top fan-in size at least `(1251 / 1000)^n / (6 * (n + 1)^2)`. -/
theorem gppst24_corollary5_maj_sigma3_3_lb_explicit (n : ℕ) (C : Sigma3KCircuit n 3)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = maj n x) :
    (1251 / 1000 : ℝ) ^ n / (6 * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev := gppst24_corollary5_even_maj_lb m C hcomp
    refine le_trans ?_ hev
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    push_cast
    nlinarith [sq_nonneg (2 * (m : ℝ) + 1)]
  · let C' := restrictCircuitLastTrue C
    have hcomp' : ∀ y : Fin (2 * m) → Bool, C'.eval y = maj (2 * m) y := fun y => by
      dsimp only [C']
      rw [restrictCircuitLastTrue_eval, hcomp (Fin.snoc y true), maj_odd_snoc_true]
    have hev := gppst24_corollary5_even_maj_lb m C' hcomp'
    rw [show C'.size = C.size from restrictCircuitLastTrue_size C] at hev
    refine le_trans ?_ hev
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : ((2 * m : ℝ) + 1) ^ 2 ≤ ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 := by
      have h1 : (2 * m : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have h0 : (0 : ℝ) ≤ (2 * m : ℝ) + 1 := by positivity
      exact pow_le_pow_left₀ h0 h1 2
    have hpow_eq : (1251 / 1000 : ℝ) ^ (2 * m + 1) =
        (1251 / 1000 : ℝ) ^ (2 * m) * (1251 / 1000 : ℝ) := pow_succ _ _
    rw [hpow_eq]
    have hp_nn : 0 ≤ (1251 / 1000 : ℝ) ^ (2 * m) := by positivity
    calc (1251 / 1000 : ℝ) ^ (2 * m) * (1251 / 1000 : ℝ) * (4 * ((2 * m : ℝ) + 1) ^ 2)
        = (1251 / 1000 : ℝ) ^ (2 * m) * (5004 / 1000 : ℝ) * ((2 * m : ℝ) + 1) ^ 2 := by ring
      _ ≤ (1251 / 1000 : ℝ) ^ (2 * m) * 6 * ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 := by
          have h1 : (5004 / 1000 : ℝ) * ((2 * m : ℝ) + 1) ^ 2 ≤
              6 * ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((2 * m : ℝ) + 1)]
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hp_nn
      _ = (1251 / 1000 : ℝ) ^ (2 * m) * (6 * (((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2) := by ring

/-- **`Corollary 5` (`GPPST '24`, Canonical Existential Signature):**
`Σ_3^3(Maj_n) ≥ (1251 / 1000)^n / (c₀ * (n + 1)^2)` for all `n ≥ n₀`. -/
theorem gppst24_corollary5_maj_sigma3_3_lb :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ) :=
  ⟨6, 0, by norm_num, fun n C _ hcomp => gppst24_corollary5_maj_sigma3_3_lb_explicit n C hcomp⟩

/-- Hypergraph on `n` vertices (`Finset` of edges `Finset (Fin n)`). -/
abbrev Hypergraph (n : ℕ) : Type := Finset (Finset (Fin n))

/-- A hypergraph `H` has rank at most `k` if every edge has cardinality at most `k`. -/
def IsRankLe {n : ℕ} (k : ℕ) (H : Hypergraph n) : Prop :=
  ∀ e ∈ H, e.card ≤ k

/-- `S` is a hitting set (transversal) of hypergraph `H` iff `S` intersects every edge `e ∈ H`. -/
def IsHittingSet {n : ℕ} (H : Hypergraph n) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ H, (S ∩ e).Nonempty

/-- `S` is a minimal hitting set of `H` iff `S` hits `H` and no proper subset `T ⊂ S` does. -/
def IsMinimalHittingSet {n : ℕ} (H : Hypergraph n) (S : Finset (Fin n)) : Prop :=
  IsHittingSet H S ∧ ∀ T ⊂ S, ¬ IsHittingSet H T

/-- Decidable `IsHittingSet` predicate. -/
instance instDecidableIsHittingSet {n : ℕ} (H : Hypergraph n) (S : Finset (Fin n)) :
    Decidable (IsHittingSet H S) := by
  unfold IsHittingSet; infer_instance

/-- Decidable `IsMinimalHittingSet` predicate. -/
instance instDecidableIsMinimalHittingSet {n : ℕ} (H : Hypergraph n) (S : Finset (Fin n)) :
    Decidable (IsMinimalHittingSet H S) := by
  unfold IsMinimalHittingSet; exact instDecidableAnd

/-- Collection of all minimal hitting sets of `H` with cardinality at most `t`. -/
noncomputable def minHittingSetsLe {n : ℕ} (H : Hypergraph n) (t : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => IsMinimalHittingSet H S ∧ S.card ≤ t

/-- Monotone CNF associated with a hypergraph `H`: each edge `e ∈ H` becomes the positive
clause `e.image (⟨·, true⟩)`. -/
def monotoneCNFOfHypergraph {n : ℕ} (H : Hypergraph n) : CNF n :=
  H.image fun e => e.image fun v => (⟨v, true⟩ : Lit n)

private theorem monotoneCNFOfHypergraph_kcnf {n k : ℕ} {H : Hypergraph n}
    (hH : IsRankLe k H) : IsKCNF k (monotoneCNFOfHypergraph H) := by
  intro C hC
  obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.card_image_le.trans (hH e heH)

private theorem isTransversal_monotoneCNF_iff {n : ℕ} (H : Hypergraph n) (S : Finset (Fin n)) :
    IsTransversal (monotoneCNFOfHypergraph H) S ↔ IsHittingSet H S := by
  constructor
  · intro htr e heH
    have hC : e.image (fun v => (⟨v, true⟩ : Lit n)) ∈ monotoneCNFOfHypergraph H :=
      Finset.mem_image_of_mem _ heH
    obtain ⟨l, hl, hhold⟩ := htr _ hC
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    have hvS : v ∈ S := by simpa [assignOfSet] using hhold
    exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hv⟩⟩
  · intro hhit C hC
    obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v, hv⟩ := hhit e heH
    rw [Finset.mem_inter] at hv
    exact ⟨⟨v, true⟩, Finset.mem_image_of_mem _ hv.2, by simpa [assignOfSet] using hv.1⟩

private theorem minHittingSetsLe_eq_minTransversalsLe {n : ℕ} (H : Hypergraph n) (t : ℕ) :
    minHittingSetsLe H t = minTransversalsLe (monotoneCNFOfHypergraph H) t := by
  ext S
  unfold minHittingSetsLe minTransversalsLe IsMinimalHittingSet IsMinimalTransversal
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTransversal_monotoneCNF_iff]

/-- Extremal hypergraph Turán / transversal function `R^+(n, t, k)`: maximum number of minimal
hitting sets of size at most `t` across all `n`-vertex hypergraphs of rank at most `k`. -/
noncomputable def RPlus (n t k : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ H : Hypergraph n, IsRankLe k H ∧ (minHittingSetsLe H t).card = c }

private theorem RPlus_exists_attaining (n t k : ℕ) :
    ∃ H : Hypergraph n, IsRankLe k H ∧ (minHittingSetsLe H t).card = RPlus n t k := by
  let S := { c : ℕ | ∃ H : Hypergraph n, IsRankLe k H ∧ (minHittingSetsLe H t).card = c }
  have hne : S.Nonempty := ⟨(minHittingSetsLe (∅ : Hypergraph n) t).card, ∅, by simp [IsRankLe], rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro c ⟨H, _, rfl⟩
    exact (Finset.card_le_univ _).trans_eq (rfl)
  exact Nat.sSup_mem hne hbdd

/-- **Hypergraph Turán `R^+(n, t, 3)` Upper Bounds:**
1. `RPlus n t 3 ≤ 3^t` when `3 * t ≤ n`;
2. `RPlus n t 3 ≤ (15982 / 10000)^n * (n + 1)` when `2 * t ≤ n`;
3. `RPlus n t 3 ≤ (18204 / 10000)^n * (2 * n + 2)` for ALL `t : ℕ`. -/
theorem gppst24_turan_RPlus_three_bound (n t : ℕ) :
    (3 * t ≤ n → (RPlus n t 3 : ℝ) ≤ (3 : ℝ) ^ t) ∧
    (2 * t ≤ n → (RPlus n t 3 : ℝ) ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
    ((RPlus n t 3 : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2)) := by
  obtain ⟨H, hHrank, hHcard⟩ := RPlus_exists_attaining n t 3
  let F := monotoneCNFOfHypergraph H
  have hF3 : IsKCNF 3 F := monotoneCNFOfHypergraph_kcnf hHrank
  have heq : (minHittingSetsLe H t).card = (minTransversalsLe F t).card := by
    rw [minHittingSetsLe_eq_minTransversalsLe]
  rw [← hHcard, heq]
  refine ⟨fun h3t => (card_minTransversalsLe_le_thm4_refined hF3 (by omega)).1 h3t,
    fun h2t => (card_minTransversalsLe_le_thm4_refined hF3 h2t).2.2.2, ?_⟩
  have hsub : minTransversalsLe F t ⊆ allMinimalTransversals F := by
    intro S hS
    rw [mem_minTransversalsLe] at hS
    simp [allMinimalTransversals, hS.1]
  have hle : ((minTransversalsLe F t).card : ℝ) ≤ ((allMinimalTransversals F).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (gppst24_theorem6_bounded_pos_enum F fun C hC => (card_posVars_le C).trans (hF3 C hC))

/-- Exact `binEntropy (1 / 2) = 1` identity (`[P2-GPPST24-PROOF-TYPOS]`). -/
theorem binEntropy_half_eq_one : binEntropy (1 / 2) = 1 := by
  unfold binEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [h1, hlog]
  norm_num

/-- Sign-typo contrast: replacing `-` with `+` in `Prop 57` produces `0 ≠ 1` at `x = 1 / 2`. -/
theorem binEntropy_plus_sign_half_eq_zero :
    -(1 / 2 : ℝ) * Real.logb 2 (1 / 2) + (1 - 1 / 2) * Real.logb 2 (1 - 1 / 2) = 0 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [h1, hlog]
  norm_num

end PNP.GPPST24LocalEnumAndMajorityLBTheorem
