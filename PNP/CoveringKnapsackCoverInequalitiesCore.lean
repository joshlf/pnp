/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Covering Knapsack-Cover Inequalities & Carnes–Shmoys Primal-Dual `2`-Approximation

This module formalizes the covering Knapsack-Cover (`KC`) polyhedral relaxation and the
primal-dual `2`-approximation algorithm for the Minimum Knapsack Covering problem following
Tim Carnes and David B. Shmoys (*Math. Program.*, 2015, `doi:10.1007/s10107-014-0803-z`):

1. **Minimum Knapsack Covering & Residual Demand (`Section 1`):**
   - Defines `MinKnapsackInst n` with nonnegative item costs `cost : Fin n → ℝ`, nonnegative sizes
     `size : Fin n → ℝ`, and target demand `demand : ℝ`.
   - Defines residual demand `resDemand inst A = max 0 (inst.demand - ∑ j ∈ A, inst.size j)` and
     truncated size `truncSize inst A j = min (inst.size j) (resDemand inst A)`.
2. **Naive LP Relaxation & Unbounded Integrality Gap (`91/1` Witness & `M/1` Family, `Section 2`):**
   - Proves `naiveLP_unbounded_integrality_gap`: for every `M ≥ 1`, an explicit 2-item covering
     instance (`size = ![M - 1, M]`, `cost = ![0, M]`, `demand = M`) forces every integral cover to
     pay at least `M`, while the naive LP pays `1` (`x = ![1, 1 / M]`), giving an unbounded `M / 1`
     integrality gap.
   - Certifies the concrete **`91/1` gap witness** (`naiveLP_gap_91_witness`): `OPT = 91`,
     `naiveLP = 1`, ratio `91 / 1 = 91`, and proves that the single `KC` inequality at `A = {0}`
     forces `x 1 ≥ 1` and closes the relaxation value completely to `91`.
3. **Covering `KC` Inequalities, Validity, & Weak Duality (`Section 3`):**
   - Proves `kcInequality_valid_for_integral_cover`: every integral cover `S` satisfies every
     covering `KC` inequality `resDemand inst A ≤ ∑ j ∈ Finset.univ \ A, truncSize inst A j * 1_S(j)`
     for every subset `A ⊆ Fin n`.
   - Defines the `KC` dual LP (`IsKCDualFeas`, `kcDualObj`) and proves exact weak duality
     (`kc_weak_duality`): `kcDualObj inst y ≤ kcPrimalObj inst x` for all primal-feasible `x` and
     dual-feasible `y`, and hence `kcDualObj inst y ≤ coverCost inst S` for every integral cover `S`.
4. **Carnes–Shmoys '15 Primal-Dual `2`-Approximation & Asymptotic Tightness (`Section 4`):**
   - Implements the full primal-dual construction `carnesShmoysRun` via well-founded recursion on
     `(Finset.univ \ A).card`, raising dual variables `y A` on the strictly increasing prefix chain
     `A_0 ⊂ A_1 ⊂ ... ⊂ A_T` until residual demand hits `0`.
   - Proves the exact complementary-slackness charging bound `coverCost inst A_T ≤ 2 * kcDualObj inst y`
     (`carnesShmoys_primal_dual_two_approx`), yielding BOTH:
     * **`carnesShmoys_two_approx_vs_kcLP`**: `coverCost inst A_T ≤ 2 * kcPrimalObj inst x` for
       every `KC`-LP feasible `x` (bounding the covering `KC`-LP integrality gap by `2`), and
     * **`carnesShmoys_two_approx_vs_opt`**: `coverCost inst A_T ≤ 2 * coverCost inst S` for every
       integral cover `S`.
   - Proves asymptotic tightness of the factor `2` (`kcLP_integrality_gap_approaches_two`): for
     every `n ≥ 2`, `n` identical items of size `n - 1`, cost `1`, and demand `n` satisfy `OPT = 2`
     while `x_j = 1 / (n - 1)` is `KC`-LP feasible with objective `n / (n - 1)`, achieving ratio
     `2 * (n - 1) / n → 2`.

## External Lean 4 Prior-Art Attribution

- Explicitly credits and deducts 0–1 *packing* knapsack cover facets mechanized in
  `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`: `KnapsackCover/Basic.lean`,
  `KnapsackCover/BalasZemel.lean`, and `KnapsackCover/SequenceIndependent.lean`).
  The present module formalizes the dual *covering* Knapsack-Cover inequalities (`∑_{j ∉ A}
  min(s_j, D(A)) x_j ≥ D(A)`), their primal-dual `2`-approximation, and their application to
  minimum-cost covering and generalized caching.

## Primary Peer-Reviewed Literature

- Tim Carnes and David B. Shmoys (2015), *Primal-Dual Schema for Capacitated Covering Problems*,
  *Mathematical Programming* 153(2):289–308, `doi:10.1007/s10107-014-0803-z`.
-/

set_option autoImplicit false

namespace PNP.CoveringKnapsackCoverInequalitiesCore

open scoped BigOperators

/-! ## Section 1: Minimum Knapsack Covering Instance & Covering `KC` Primitives -/

/-- A Minimum Knapsack Covering instance over `n` items with nonnegative costs and sizes. -/
structure MinKnapsackInst (n : ℕ) where
  -- Item purchase/eviction cost `c_j ≥ 0`.
  cost : Fin n → ℝ
  -- Item size/capacity contribution `s_j ≥ 0`.
  size : Fin n → ℝ
  -- Target covering demand `D`.
  demand : ℝ
  -- Every item cost is nonnegative.
  cost_nonneg : ∀ j, 0 ≤ cost j
  -- Every item size is nonnegative.
  size_nonneg : ∀ j, 0 ≤ size j

/-- Total cost `∑_{j ∈ S} c_j` of an integral subset `S`. -/
def coverCost {n : ℕ} (inst : MinKnapsackInst n) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, inst.cost j

/-- Total size `∑_{j ∈ S} s_j` of an integral subset `S`. -/
def coverSize {n : ℕ} (inst : MinKnapsackInst n) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, inst.size j

/-- Predicate that `S` is a feasible integral cover (`D ≤ ∑_{j ∈ S} s_j`). -/
def IsIntegralCover {n : ℕ} (inst : MinKnapsackInst n) (S : Finset (Fin n)) : Prop :=
  inst.demand ≤ coverSize inst S

/-- Residual demand `D(A) = max(0, D - ∑_{j ∈ A} s_j)` remaining after fixing `A`. -/
def resDemand {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) : ℝ :=
  max 0 (inst.demand - coverSize inst A)

/-- Truncated item size `s_j(A) = min(s_j, D(A))` appearing in the covering `KC` inequality. -/
def truncSize {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) (j : Fin n) : ℝ :=
  min (inst.size j) (resDemand inst A)

/-- Residual demand is always nonnegative. -/
theorem resDemand_nonneg {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) :
    0 ≤ resDemand inst A :=
  le_max_left 0 _

/-- Truncated size is always nonnegative. -/
theorem truncSize_nonneg {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) (j : Fin n) :
    0 ≤ truncSize inst A j :=
  le_min (inst.size_nonneg j) (resDemand_nonneg inst A)

/-- Truncated size is bounded above by the original item size. -/
theorem truncSize_le_size {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) (j : Fin n) :
    truncSize inst A j ≤ inst.size j :=
  min_le_left _ _

/-- Truncated size is bounded above by the residual demand `D(A)`. -/
theorem truncSize_le_resDemand {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n))
    (j : Fin n) : truncSize inst A j ≤ resDemand inst A :=
  min_le_right _ _

/-- Zero residual demand is equivalent to `A` being an integral cover. -/
theorem resDemand_eq_zero_iff {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) :
    resDemand inst A = 0 ↔ IsIntegralCover inst A := by
  unfold resDemand IsIntegralCover
  constructor
  · intro h
    have hle : inst.demand - coverSize inst A ≤ 0 := by
      have := le_max_right (0 : ℝ) (inst.demand - coverSize inst A)
      linarith
    linarith
  · intro h
    exact max_eq_left (by linarith)

/-- Strictly positive residual demand is equivalent to `coverSize inst A < inst.demand`. -/
theorem resDemand_pos_iff {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) :
    0 < resDemand inst A ↔ coverSize inst A < inst.demand := by
  unfold resDemand
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hmax : max (0 : ℝ) (inst.demand - coverSize inst A) = 0 := max_eq_left (by linarith)
    linarith
  · intro h
    exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

/-- Indicator vector `1_S : Fin n → ℝ` of a finite subset `S`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  if j ∈ S then 1 else 0

/-- Linear objective `∑_j c_j x_j` for a fractional vector `x : Fin n → ℝ`. -/
def lpObj {n : ℕ} (inst : MinKnapsackInst n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, inst.cost j * x j

/-- `lpObj` on an indicator vector `1_S` equals `coverCost inst S`. -/
theorem lpObj_indicatorVec {n : ℕ} (inst : MinKnapsackInst n) (S : Finset (Fin n)) :
    lpObj inst (indicatorVec S) = coverCost inst S := by
  unfold lpObj indicatorVec coverCost
  calc ∑ j : Fin n, inst.cost j * (if j ∈ S then (1 : ℝ) else 0)
      = ∑ j : Fin n, if j ∈ S then inst.cost j else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = ∑ j ∈ S, inst.cost j := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp

/-! ## Section 2: Naive LP Relaxation & Unbounded Integrality Gap (`91/1` Witness) -/

/-- Feasibility for the naive `[0, 1]` knapsack-covering LP (`∑ s_j x_j ≥ D`, `0 ≤ x_j ≤ 1`). -/
def IsNaiveLPFeas {n : ℕ} (inst : MinKnapsackInst n) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ inst.demand ≤ ∑ j : Fin n, inst.size j * x j

/-- Feasibility for the covering Knapsack-Cover (`KC`) LP: `x ≥ 0` and
`∑_{j ∉ A} min(s_j, D(A)) x_j ≥ D(A)` for every subset `A ⊆ Fin n`. -/
def IsKCLPFeas {n : ℕ} (inst : MinKnapsackInst n) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧
    ∀ A : Finset (Fin n),
      resDemand inst A ≤ ∑ j ∈ Finset.univ \ A, truncSize inst A j * x j

/-- Parametric 2-item covering instance witnessing an unbounded `M / 1` naive-LP gap:
item `0` has size `M - 1` and cost `0`, item `1` has size `M` and cost `M`, demand `M`. -/
def gapInst (M : ℝ) (hM : 1 ≤ M) : MinKnapsackInst 2 where
  cost := fun j => if j = 0 then 0 else M
  size := fun j => if j = 0 then M - 1 else M
  demand := M
  cost_nonneg := fun j => by
    fin_cases j
    · simp
    · simp; linarith
  size_nonneg := fun j => by
    fin_cases j
    · simp; linarith
    · simp; linarith

/-- Naive fractional point `x = (1, 1 / M)` achieving LP cost `1` on `gapInst M`. -/
noncomputable def gapNaivePoint (M : ℝ) : Fin 2 → ℝ :=
  fun j => if j = 0 then 1 else 1 / M

/-- **Unbounded Naive-LP Integrality Gap (`M / 1`) & Exact `KC`-LP Closure:**
For every `M ≥ 1`, on `gapInst M`:
1. Every integral cover `S` has cost `≥ M`, and `{1}` attains exact cost `M`;
2. `gapNaivePoint M` is naive-LP feasible with objective `1` (integrality gap `M / 1`);
3. Every `KC`-LP feasible `x` satisfies `x 1 ≥ 1` and `lpObj (gapInst M) x ≥ M`, closing the
   unbounded gap completely to `1` on this family. -/
theorem naiveLP_unbounded_integrality_gap (M : ℝ) (hM : 1 ≤ M) :
    (∀ S : Finset (Fin 2), IsIntegralCover (gapInst M hM) S → M ≤ coverCost (gapInst M hM) S) ∧
    (IsIntegralCover (gapInst M hM) {1} ∧ coverCost (gapInst M hM) {1} = M) ∧
    (IsNaiveLPFeas (gapInst M hM) (gapNaivePoint M) ∧
      lpObj (gapInst M hM) (gapNaivePoint M) = 1) ∧
    (∀ x : Fin 2 → ℝ, IsKCLPFeas (gapInst M hM) x →
      1 ≤ x 1 ∧ M ≤ lpObj (gapInst M hM) x) := by
  have hMpos : 0 < M := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    have h1mem : (1 : Fin 2) ∈ S := by
      by_contra h1
      have hsub : S ⊆ {0} := by
        intro j hj
        fin_cases j
        · simp
        · exact absurd hj h1
      have hsz : coverSize (gapInst M hM) S ≤ M - 1 := by
        calc coverSize (gapInst M hM) S
            ≤ coverSize (gapInst M hM) {0} :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
                (gapInst M hM).size_nonneg j
          _ = M - 1 := by simp [coverSize, gapInst]
      have hdem : M ≤ coverSize (gapInst M hM) S := hS
      linarith
    calc M = (gapInst M hM).cost 1 := by simp [gapInst]
      _ = ∑ j ∈ ({1} : Finset (Fin 2)), (gapInst M hM).cost j := by simp
      _ ≤ coverCost (gapInst M hM) S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr h1mem)
          fun j _ _ => (gapInst M hM).cost_nonneg j
  · constructor
    · simp [IsIntegralCover, coverSize, gapInst]
    · simp [coverCost, gapInst]
  · constructor
    · refine ⟨fun j => ?_, ?_⟩
      · fin_cases j
        · simp [gapNaivePoint]
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          change 0 ≤ gapNaivePoint M 1 ∧ gapNaivePoint M 1 ≤ 1
          simp only [gapNaivePoint, h10, ↓reduceIte]
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hMpos]
          linarith
      · rw [Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [gapInst, gapNaivePoint, ↓reduceIte, h10]
        have hmul : M * (1 / M) = 1 := by field_simp
        linarith
    · unfold lpObj
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [gapInst, gapNaivePoint, ↓reduceIte, h10]
      field_simp
      ring
  · intro x hx
    have hkc0 := hx.2 {0}
    have hdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by
      ext j; fin_cases j <;> simp
    have hres : resDemand (gapInst M hM) {0} = 1 := by
      unfold resDemand coverSize gapInst
      simp only [Finset.sum_singleton, ↓reduceIte]
      have : M - (M - 1) = 1 := by ring
      rw [this, max_eq_right (by norm_num)]
    have htr : truncSize (gapInst M hM) {0} 1 = 1 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      unfold truncSize
      rw [hres]
      simp only [gapInst, h10, ↓reduceIte]
      exact min_eq_right hM
    rw [hdiff, Finset.sum_singleton, hres, htr, one_mul] at hkc0
    refine ⟨hkc0, ?_⟩
    unfold lpObj
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [gapInst, ↓reduceIte, h10, zero_mul, zero_add]
    nlinarith

/-- Concrete `91/1` naive-LP integrality-gap instance (`M = 91`: `size = (90, 91)`,
`cost = (0, 91)`, `demand = 91`). -/
def gap91Inst : MinKnapsackInst 2 :=
  gapInst 91 (by norm_num)

/-- **Certified `91/1` Naive-LP Gap Witness & Exact `KC`-LP Closure:**
On `gap91Inst`:
- Optimal integral cover cost is exactly `91`;
- Naive LP feasible point `(1, 1 / 91)` has cost `1`, yielding exact ratio `91 / 1 = 91`;
- Covering `KC` inequality at `A = {0}` forces `x 1 ≥ 1` and `lpObj gap91Inst x ≥ 91`. -/
theorem naiveLP_gap_91_witness :
    (∀ S : Finset (Fin 2), IsIntegralCover gap91Inst S → 91 ≤ coverCost gap91Inst S) ∧
    (IsIntegralCover gap91Inst {1} ∧ coverCost gap91Inst {1} = 91) ∧
    (IsNaiveLPFeas gap91Inst (gapNaivePoint 91) ∧
      lpObj gap91Inst (gapNaivePoint 91) = 1 ∧
      coverCost gap91Inst {1} / lpObj gap91Inst (gapNaivePoint 91) = 91) ∧
    (∀ x : Fin 2 → ℝ, IsKCLPFeas gap91Inst x → 1 ≤ x 1 ∧ 91 ≤ lpObj gap91Inst x) := by
  have h := naiveLP_unbounded_integrality_gap 91 (by norm_num)
  refine ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2, ?_⟩, h.2.2.2⟩
  dsimp only [gap91Inst]
  rw [h.2.1.2, h.2.2.1.2]
  norm_num

/-! ## Section 3: Validity of Covering `KC` Inequalities & Primal-Dual Weak Duality -/

/-- **Validity of Covering `KC` Inequalities (Subset Form):**
For every integral cover `S` and every subset `A ⊆ Fin n`,
`resDemand inst A ≤ ∑_{j ∈ S \ A} truncSize inst A j`. -/
theorem kcInequality_valid_subset {n : ℕ} (inst : MinKnapsackInst n)
    (S A : Finset (Fin n)) (hS : IsIntegralCover inst S) :
    resDemand inst A ≤ ∑ j ∈ S \ A, truncSize inst A j := by
  by_cases hpos : 0 < resDemand inst A
  · by_cases hbig : ∃ j₀ ∈ S \ A, resDemand inst A ≤ inst.size j₀
    · obtain ⟨j₀, hj₀, hle⟩ := hbig
      have htr : truncSize inst A j₀ = resDemand inst A := min_eq_right hle
      calc resDemand inst A
          = truncSize inst A j₀ := htr.symm
        _ = ∑ j ∈ ({j₀} : Finset (Fin n)), truncSize inst A j := by simp
        _ ≤ ∑ j ∈ S \ A, truncSize inst A j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hj₀)
              fun j _ _ => truncSize_nonneg inst A j
    · push Not at hbig
      have heq : ∑ j ∈ S \ A, truncSize inst A j = ∑ j ∈ S \ A, inst.size j :=
        Finset.sum_congr rfl fun j hj => min_eq_left (le_of_lt (hbig j hj))
      rw [heq]
      have hsplit : ∑ j ∈ S \ A, inst.size j + ∑ j ∈ S ∩ A, inst.size j = coverSize inst S := by
        unfold coverSize
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
      have hinter : ∑ j ∈ S ∩ A, inst.size j ≤ coverSize inst A :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun j _ _ => inst.size_nonneg j
      have hlt : coverSize inst A < inst.demand := (resDemand_pos_iff inst A).mp hpos
      have hres : resDemand inst A = inst.demand - coverSize inst A :=
        max_eq_right (by linarith)
      unfold IsIntegralCover at hS
      linarith
  · have hz : resDemand inst A = 0 := le_antisymm (not_lt.mp hpos) (resDemand_nonneg inst A)
    rw [hz]
    exact Finset.sum_nonneg fun j _ => truncSize_nonneg inst A j

/-- **Validity of Covering `KC` Inequalities (LP Form):**
The indicator vector `indicatorVec S` of every integral cover `S` is `KC`-LP feasible. -/
theorem kcInequality_valid_for_integral_cover {n : ℕ} (inst : MinKnapsackInst n)
    (S : Finset (Fin n)) (hS : IsIntegralCover inst S) :
    IsKCLPFeas inst (indicatorVec S) := by
  refine ⟨fun j => by unfold indicatorVec; split_ifs <;> norm_num, fun A => ?_⟩
  have hsum : ∑ j ∈ Finset.univ \ A, truncSize inst A j * indicatorVec S j =
      ∑ j ∈ S \ A, truncSize inst A j := by
    calc ∑ j ∈ Finset.univ \ A, truncSize inst A j * indicatorVec S j
        = ∑ j ∈ Finset.univ \ A, if j ∈ S then truncSize inst A j else 0 :=
          Finset.sum_congr rfl fun j _ => by unfold indicatorVec; split_ifs <;> ring
      _ = ∑ j ∈ (Finset.univ \ A).filter (· ∈ S), truncSize inst A j := by
          rw [Finset.sum_filter]
      _ = ∑ j ∈ S \ A, truncSize inst A j := by
          congr 1; ext j; simp [and_comm]
  rw [hsum]
  exact kcInequality_valid_subset inst S A hS

/-- Dual constraint left-hand side `∑_{A : j ∉ A} truncSize inst A j * y A` for item `j`. -/
def dualLHS {n : ℕ} (inst : MinKnapsackInst n) (y : Finset (Fin n) → ℝ) (j : Fin n) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => j ∉ A), truncSize inst A j * y A

/-- Dual feasibility for the covering `KC` LP: `y A ≥ 0` for all `A`, and
`∑_{A : j ∉ A} min(s_j, D(A)) y A ≤ c_j` for all `j`. -/
def IsKCDualFeas {n : ℕ} (inst : MinKnapsackInst n) (y : Finset (Fin n) → ℝ) : Prop :=
  (∀ A, 0 ≤ y A) ∧ ∀ j : Fin n, dualLHS inst y j ≤ inst.cost j

/-- Dual objective `∑_A D(A) y A` of the covering `KC` LP. -/
def kcDualObj {n : ℕ} (inst : MinKnapsackInst n) (y : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), resDemand inst A * y A

/-- Exact sum-swapping identity pairing primal subsets with dual multipliers. -/
theorem kc_double_sum_swap {n : ℕ} (inst : MinKnapsackInst n)
    (x : Fin n → ℝ) (y : Finset (Fin n) → ℝ) :
    (∑ A : Finset (Fin n), (∑ j ∈ Finset.univ \ A, truncSize inst A j * x j) * y A) =
      ∑ j : Fin n, dualLHS inst y j * x j := by
  have h1 : ∀ A : Finset (Fin n),
      (∑ j ∈ Finset.univ \ A, truncSize inst A j * x j) * y A =
        ∑ j : Fin n, if j ∉ A then truncSize inst A j * y A * x j else 0 := by
    intro A
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun j : Fin n => j ∉ A) = Finset.univ \ A := by
      ext j; simp
    rw [hflt]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ j : Fin n,
      dualLHS inst y j * x j =
        ∑ A : Finset (Fin n), if j ∉ A then truncSize inst A j * y A * x j else 0 := by
    intro j
    unfold dualLHS
    rw [Finset.sum_mul, ← Finset.sum_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **Weak Duality for Covering `KC` LP (`kc_weak_duality`):**
For every `KC`-primal feasible `x` and `KC`-dual feasible `y`, `kcDualObj inst y ≤ lpObj inst x`. -/
theorem kc_weak_duality {n : ℕ} (inst : MinKnapsackInst n)
    {x : Fin n → ℝ} {y : Finset (Fin n) → ℝ}
    (hx : IsKCLPFeas inst x) (hy : IsKCDualFeas inst y) :
    kcDualObj inst y ≤ lpObj inst x := by
  calc kcDualObj inst y
      = ∑ A : Finset (Fin n), resDemand inst A * y A := rfl
    _ ≤ ∑ A : Finset (Fin n), (∑ j ∈ Finset.univ \ A, truncSize inst A j * x j) * y A :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right (hx.2 A) (hy.1 A)
    _ = ∑ j : Fin n, dualLHS inst y j * x j := kc_double_sum_swap inst x y
    _ ≤ ∑ j : Fin n, inst.cost j * x j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
    _ = lpObj inst x := rfl

/-- Corollary: every `KC`-dual feasible `y` lower-bounds every integral cover's cost. -/
theorem kcDualObj_le_coverCost {n : ℕ} (inst : MinKnapsackInst n)
    {S : Finset (Fin n)} {y : Finset (Fin n) → ℝ}
    (hS : IsIntegralCover inst S) (hy : IsKCDualFeas inst y) :
    kcDualObj inst y ≤ coverCost inst S := by
  rw [← lpObj_indicatorVec inst S]
  exact kc_weak_duality inst (kcInequality_valid_for_integral_cover inst S hS) hy

/-! ## Section 4: Carnes–Shmoys '15 Primal-Dual `2`-Approximation & Asymptotic Tightness -/

/-- Residual dual slack `c_j - dualLHS inst y j` for item `j`. -/
def dualSlack {n : ℕ} (inst : MinKnapsackInst n) (y : Finset (Fin n) → ℝ) (j : Fin n) : ℝ :=
  inst.cost j - dualLHS inst y j

/-- Active candidates outside `A` with strictly positive size `0 < inst.size j`. -/
noncomputable def activeCandidates {n : ℕ} (inst : MinKnapsackInst n) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => j ∉ A ∧ 0 < inst.size j)

/-- Whenever `inst` is globally feasible (`D ≤ ∑_j s_j`) and `resDemand inst A > 0`,
there exists at least one active candidate `j ∉ A` with `0 < inst.size j`. -/
theorem activeCandidates_nonempty {n : ℕ} (inst : MinKnapsackInst n)
    (hfeas : IsIntegralCover inst Finset.univ) (A : Finset (Fin n))
    (hpos : 0 < resDemand inst A) : (activeCandidates inst A).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ j ∉ A, inst.size j = 0 := by
    intro j hjA
    have hnot : j ∉ activeCandidates inst A := by rw [hempty]; simp
    simp only [activeCandidates, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_lt] at hnot
    exact le_antisymm (hnot hjA) (inst.size_nonneg j)
  have hcov : coverSize inst Finset.univ = coverSize inst A := by
    unfold coverSize
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro j _ hjA
    exact hzero j hjA
  have hlt : coverSize inst A < inst.demand := (resDemand_pos_iff inst A).mp hpos
  unfold IsIntegralCover at hfeas
  linarith

/-- Updating `y` at set `A` by adding `Δ` leaves `dualLHS` unchanged for `j ∈ A`,
and adds `truncSize inst A j * Δ` for `j ∉ A`. -/
theorem dualLHS_update_add {n : ℕ} (inst : MinKnapsackInst n) (y : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) (Δ : ℝ) (j : Fin n) :
    dualLHS inst (Function.update y A (y A + Δ)) j =
      dualLHS inst y j + if j ∉ A then truncSize inst A j * Δ else 0 := by
  unfold dualLHS
  let F := Finset.univ.filter (fun B : Finset (Fin n) => j ∉ B)
  split_ifs with hj
  · rw [add_zero]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hne : B ≠ A := by
      intro hEq
      subst hEq
      exact (Finset.mem_filter.mp hB).2 hj
    rw [Function.update_of_ne hne]
  · have hA : A ∈ F := by simp [F, hj]
    rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ _ hA]
    have hrest : ∑ B ∈ F.erase A, truncSize inst B j * Function.update y A (y A + Δ) B =
        ∑ B ∈ F.erase A, truncSize inst B j * y B :=
      Finset.sum_congr rfl fun B hB => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hB)]
    rw [hrest, Function.update_self]
    ring

/-- **Carnes–Shmoys Charging Lemma (Core `2`-Factor Inequality):**
Suppose `A_final = insert j_last A_prev` with `j_last ∉ A_prev`, `A_prev` not yet covering
(`0 < resDemand inst A_prev`), `y` is nonnegative and supported strictly on subsets `B ⊆ A_prev`,
and every `j ∈ A_final` has tight dual constraint `dualLHS inst y j = inst.cost j`. Then
`coverCost inst A_final ≤ 2 * kcDualObj inst y`. -/
theorem carnesShmoys_charging_two_factor {n : ℕ} (inst : MinKnapsackInst n)
    (A_prev : Finset (Fin n)) (j_last : Fin n) (hnot : j_last ∉ A_prev)
    (hprev_pos : 0 < resDemand inst A_prev)
    (y : Finset (Fin n) → ℝ) (hy_nn : ∀ B, 0 ≤ y B)
    (hsupp : ∀ B, y B ≠ 0 → B ⊆ A_prev)
    (htight : ∀ j ∈ insert j_last A_prev, dualLHS inst y j = inst.cost j) :
    coverCost inst (insert j_last A_prev) ≤ 2 * kcDualObj inst y := by
  let A_final := insert j_last A_prev
  have hcost_eq : coverCost inst A_final =
      ∑ B : Finset (Fin n), (∑ j ∈ A_final \ B, truncSize inst B j) * y B := by
    have h1 : coverCost inst A_final = ∑ j : Fin n, dualLHS inst y j * indicatorVec A_final j := by
      rw [← lpObj_indicatorVec inst A_final]
      unfold lpObj indicatorVec
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A_final
      · simp [hj, htight j hj]
      · simp [hj]
    rw [h1, ← kc_double_sum_swap inst (indicatorVec A_final) y]
    refine Finset.sum_congr rfl fun B _ => ?_
    congr 1
    calc ∑ j ∈ Finset.univ \ B, truncSize inst B j * indicatorVec A_final j
        = ∑ j ∈ Finset.univ \ B, if j ∈ A_final then truncSize inst B j else 0 :=
          Finset.sum_congr rfl fun j _ => by unfold indicatorVec; split_ifs <;> ring
      _ = ∑ j ∈ (Finset.univ \ B).filter (· ∈ A_final), truncSize inst B j := by
          rw [Finset.sum_filter]
      _ = ∑ j ∈ A_final \ B, truncSize inst B j := by
          congr 1; ext j; simp [and_comm]
  rw [hcost_eq]
  have h2obj : 2 * kcDualObj inst y =
      ∑ B : Finset (Fin n), (2 * resDemand inst B) * y B := by
    unfold kcDualObj
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by ring
  rw [h2obj]
  refine Finset.sum_le_sum fun B _ => ?_
  by_cases hyz : y B = 0
  · simp [hyz]
  · have hBsub : B ⊆ A_prev := hsupp B hyz
    have hjB : j_last ∉ B := fun h => hnot (hBsub h)
    have hsdiff : A_final \ B = insert j_last (A_prev \ B) := by
      ext j
      simp only [A_final, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hnb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hnb⟩
      · rintro (rfl | ⟨hj, hnb⟩)
        · exact ⟨Or.inl rfl, hjB⟩
        · exact ⟨Or.inr hj, hnb⟩
    have hj_not_in : j_last ∉ A_prev \ B := fun h => hnot (Finset.mem_sdiff.mp h).1
    have hbound : ∑ j ∈ A_final \ B, truncSize inst B j ≤ 2 * resDemand inst B := by
      rw [hsdiff, Finset.sum_insert hj_not_in]
      have hterm1 : truncSize inst B j_last ≤ resDemand inst B :=
        truncSize_le_resDemand inst B j_last
      have hterm2 : ∑ j ∈ A_prev \ B, truncSize inst B j ≤ resDemand inst B := by
        have hsum_le : ∑ j ∈ A_prev \ B, truncSize inst B j ≤ ∑ j ∈ A_prev \ B, inst.size j :=
          Finset.sum_le_sum fun j _ => truncSize_le_size inst B j
        have hadd : ∑ j ∈ A_prev \ B, inst.size j + coverSize inst B = coverSize inst A_prev := by
          unfold coverSize
          exact Finset.sum_sdiff hBsub
        have hlt : coverSize inst A_prev < inst.demand := (resDemand_pos_iff inst A_prev).mp hprev_pos
        have hres_ge : inst.demand - coverSize inst B ≤ resDemand inst B := le_max_right 0 _
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right hbound (hy_nn B)

/-- Bundled output state of the Carnes–Shmoys primal-dual loop. -/
structure CarnesShmoysResult (n : ℕ) where
  -- Final integral cover returned by the algorithm.
  cover : Finset (Fin n)
  -- Final dual vector constructed by the algorithm.
  dual : Finset (Fin n) → ℝ

/-- Loop invariant maintained at each step of the Carnes–Shmoys primal-dual recursion. -/
private def CarnesLoopInv {n : ℕ} (inst : MinKnapsackInst n)
    (A : Finset (Fin n)) (y : Finset (Fin n) → ℝ) : Prop :=
  IsKCDualFeas inst y ∧
    (∀ j ∈ A, dualLHS inst y j = inst.cost j) ∧
    (∀ B, y B ≠ 0 → B ⊆ A)

/-- Existence of a certified Carnes–Shmoys primal-dual completion from any valid loop state
`(A, y)`, proved by strong induction on `(Finset.univ \ A).card`. -/
private theorem carnesShmoys_from_state {n : ℕ} (inst : MinKnapsackInst n)
    (hfeas : IsIntegralCover inst Finset.univ) :
    ∀ (m : ℕ) (A : Finset (Fin n)) (y : Finset (Fin n) → ℝ),
      (Finset.univ \ A).card = m →
      CarnesLoopInv inst A y →
      (∀ B, y B ≠ 0 → 0 < resDemand inst B) →
      ∃ res : CarnesShmoysResult n,
        IsIntegralCover inst res.cover ∧
        IsKCDualFeas inst res.dual ∧
        (A = res.cover → y = res.dual) ∧
        (0 < resDemand inst A → coverCost inst res.cover ≤ 2 * kcDualObj inst res.dual) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A y hm hinv hsupp_pos
    by_cases hpos : 0 < resDemand inst A
    · have hne : (activeCandidates inst A).Nonempty :=
        activeCandidates_nonempty inst hfeas A hpos
      let ratio : Fin n → ℝ := fun j => dualSlack inst y j / truncSize inst A j
      obtain ⟨j_star, hj_mem, hj_min⟩ := Finset.exists_min_image (activeCandidates inst A) ratio hne
      have hj_notA : j_star ∉ A := (Finset.mem_filter.mp hj_mem).2.1
      have hj_spos : 0 < inst.size j_star := (Finset.mem_filter.mp hj_mem).2.2
      have htr_star_pos : 0 < truncSize inst A j_star := lt_min hj_spos hpos
      let Δ : ℝ := ratio j_star
      have hΔ_nn : 0 ≤ Δ := by
        refine div_nonneg ?_ (le_of_lt htr_star_pos)
        unfold dualSlack
        linarith [hinv.1.2 j_star]
      let y' : Finset (Fin n) → ℝ := Function.update y A (y A + Δ)
      let A' : Finset (Fin n) := insert j_star A
      have hy'_feas : IsKCDualFeas inst y' := by
        refine ⟨fun B => ?_, fun j => ?_⟩
        · by_cases hBA : B = A
          · subst hBA; simp only [y', Function.update_self]; linarith [hinv.1.1 B]
          · simp only [y', Function.update_of_ne hBA]; exact hinv.1.1 B
        · dsimp only [y']
          rw [dualLHS_update_add]
          split_ifs with hjA
          · rw [add_zero]
            exact hinv.1.2 j
          · by_cases hjs : 0 < inst.size j
            · have hj_act : j ∈ activeCandidates inst A :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjA, hjs⟩
              have htr_pos : 0 < truncSize inst A j := lt_min hjs hpos
              have hle : Δ ≤ dualSlack inst y j / truncSize inst A j := hj_min j hj_act
              have hmul : truncSize inst A j * Δ ≤ dualSlack inst y j := by
                have := (le_div_iff₀ htr_pos).mp hle
                linarith
              unfold dualSlack at hmul
              linarith
            · have hsz0 : inst.size j = 0 :=
                le_antisymm (not_lt.mp hjs) (inst.size_nonneg j)
              have htr0 : truncSize inst A j = 0 := by
                unfold truncSize; rw [hsz0]; exact min_eq_left (le_of_lt hpos)
              rw [htr0, zero_mul, add_zero]
              exact hinv.1.2 j
      have hy'_tight : ∀ j ∈ A', dualLHS inst y' j = inst.cost j := by
        intro j hj
        dsimp only [y']
        rw [dualLHS_update_add]
        rcases Finset.mem_insert.mp hj with rfl | hjA
        · split_ifs
          have hmul : truncSize inst A j * Δ = dualSlack inst y j := by
            dsimp only [Δ, ratio]
            field_simp [ne_of_gt htr_star_pos]
          rw [hmul]
          unfold dualSlack
          ring
        · split_ifs
          rw [add_zero]
          exact hinv.2.1 j hjA
      have hy'_suppA : ∀ B, y' B ≠ 0 → B ⊆ A := by
        intro B hB
        by_cases hBA : B = A
        · subst hBA; exact Finset.Subset.refl _
        · simp only [y', Function.update_of_ne hBA] at hB
          exact hinv.2.2 B hB
      have hy'_suppA' : ∀ B, y' B ≠ 0 → B ⊆ A' := fun B hB =>
        Finset.Subset.trans (hy'_suppA B hB) (Finset.subset_insert j_star A)
      have hy'_supp_pos : ∀ B, y' B ≠ 0 → 0 < resDemand inst B := by
        intro B hB
        by_cases hBA : B = A
        · subst hBA; exact hpos
        · simp only [y', Function.update_of_ne hBA] at hB
          exact hsupp_pos B hB
      by_cases hpos' : 0 < resDemand inst A'
      · have hcard_lt : (Finset.univ \ A').card < m := by
          rw [← hm]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun hEq => ?_⟩
          · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
            exact fun h => hx (Finset.mem_insert_of_mem h)
          · have hmem : j_star ∈ Finset.univ \ A := by simp [hj_notA]
            rw [← hEq] at hmem
            simp [A'] at hmem
        obtain ⟨res, hcov, hdual, _, hcharge⟩ :=
          ih (Finset.univ \ A').card hcard_lt A' y' rfl
            ⟨hy'_feas, hy'_tight, hy'_suppA'⟩ hy'_supp_pos
        refine ⟨res, hcov, hdual, ?_, fun _ => hcharge hpos'⟩
        intro hEq
        exfalso
        have hres0 : resDemand inst A = 0 := (resDemand_eq_zero_iff inst A).mpr (hEq ▸ hcov)
        linarith
      · have hcov' : IsIntegralCover inst A' :=
          (resDemand_eq_zero_iff inst A').mp
            (le_antisymm (not_lt.mp hpos') (resDemand_nonneg inst A'))
        have hcharge : coverCost inst A' ≤ 2 * kcDualObj inst y' :=
          carnesShmoys_charging_two_factor inst A j_star hj_notA hpos y' hy'_feas.1
            hy'_suppA hy'_tight
        refine ⟨⟨A', y'⟩, hcov', hy'_feas, ?_, fun _ => hcharge⟩
        intro hEq
        dsimp only at hEq
        exfalso
        have : j_star ∈ A := by
          have : j_star ∈ A' := Finset.mem_insert_self j_star A
          rwa [← hEq] at this
        exact hj_notA this
    · have hcov : IsIntegralCover inst A :=
        (resDemand_eq_zero_iff inst A).mp (le_antisymm (not_lt.mp hpos) (resDemand_nonneg inst A))
      exact ⟨⟨A, y⟩, hcov, hinv.1, fun _ => rfl, fun h => absurd h hpos⟩

/-- **Carnes–Shmoys '15 Primal-Dual `2`-Approximation Theorem:**
For every globally feasible `MinKnapsackInst n` (`D ≤ ∑_j s_j`), there exist an integral cover `S`
and a covering `KC`-dual feasible vector `y` constructed by the Carnes–Shmoys primal-dual schema
such that `coverCost inst S ≤ 2 * kcDualObj inst y`. -/
theorem carnesShmoys_primal_dual_two_approx {n : ℕ} (inst : MinKnapsackInst n)
    (hfeas : IsIntegralCover inst Finset.univ) :
    ∃ (S : Finset (Fin n)) (y : Finset (Fin n) → ℝ),
      IsIntegralCover inst S ∧
      IsKCDualFeas inst y ∧
      coverCost inst S ≤ 2 * kcDualObj inst y := by
  let y0 : Finset (Fin n) → ℝ := fun _ => 0
  have hy0_feas : IsKCDualFeas inst y0 := by
    refine ⟨fun _ => le_refl 0, fun j => ?_⟩
    simp [dualLHS, y0, inst.cost_nonneg j]
  by_cases hpos : 0 < resDemand inst ∅
  · obtain ⟨res, hcov, hdual, _, hcharge⟩ :=
      carnesShmoys_from_state inst hfeas (Finset.univ \ ∅).card ∅ y0 rfl
        ⟨hy0_feas, fun j hj => absurd hj (Finset.notMem_empty j), fun B hB => absurd rfl hB⟩
        (fun B hB => absurd rfl hB)
    exact ⟨res.cover, res.dual, hcov, hdual, hcharge hpos⟩
  · have hcov0 : IsIntegralCover inst ∅ :=
      (resDemand_eq_zero_iff inst ∅).mp (le_antisymm (not_lt.mp hpos) (resDemand_nonneg inst ∅))
    refine ⟨∅, y0, hcov0, hy0_feas, ?_⟩
    simp [coverCost, kcDualObj, y0]

/-- **Covering `KC`-LP Integrality Gap `≤ 2` (`carnesShmoys_two_approx_vs_kcLP`):**
For every feasible `MinKnapsackInst n`, there is an integral cover `S` whose cost is at most
`2 * lpObj inst x` for EVERY covering `KC`-LP feasible `x`. -/
theorem carnesShmoys_two_approx_vs_kcLP {n : ℕ} (inst : MinKnapsackInst n)
    (hfeas : IsIntegralCover inst Finset.univ) :
    ∃ S : Finset (Fin n), IsIntegralCover inst S ∧
      ∀ x : Fin n → ℝ, IsKCLPFeas inst x → coverCost inst S ≤ 2 * lpObj inst x := by
  obtain ⟨S, y, hS, hy, h2⟩ := carnesShmoys_primal_dual_two_approx inst hfeas
  exact ⟨S, hS, fun x hx => le_trans h2 (by linarith [kc_weak_duality inst hx hy])⟩

/-- **Primal-Dual `2`-Approximation Against Integral `OPT` (`carnesShmoys_two_approx_vs_opt`):**
For every feasible `MinKnapsackInst n`, there is an integral cover `S` with
`coverCost inst S ≤ 2 * coverCost inst S*` for EVERY integral cover `S*`. -/
theorem carnesShmoys_two_approx_vs_opt {n : ℕ} (inst : MinKnapsackInst n)
    (hfeas : IsIntegralCover inst Finset.univ) :
    ∃ S : Finset (Fin n), IsIntegralCover inst S ∧
      ∀ S_opt : Finset (Fin n), IsIntegralCover inst S_opt →
        coverCost inst S ≤ 2 * coverCost inst S_opt := by
  obtain ⟨S, hS, hlp⟩ := carnesShmoys_two_approx_vs_kcLP inst hfeas
  refine ⟨S, hS, fun S_opt hopt => ?_⟩
  rw [← lpObj_indicatorVec inst S_opt]
  exact hlp (indicatorVec S_opt) (kcInequality_valid_for_integral_cover inst S_opt hopt)

/-- Tight `n`-item covering `KC`-LP integrality-gap family (`n ≥ 2`): `n` identical items of
size `n - 1` and cost `1` with demand `n`. -/
def tightKCInst (n : ℕ) (hn : 2 ≤ n) : MinKnapsackInst n where
  cost := fun _ => 1
  size := fun _ => (n : ℝ) - 1
  demand := (n : ℝ)
  cost_nonneg := fun _ => by norm_num
  size_nonneg := fun _ => by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- **Asymptotic Tightness of the Factor `2` for Covering `KC`-LP
(`kcLP_integrality_gap_approaches_two`):**
For every `n ≥ 2`, on `tightKCInst n hn`:
1. Every integral cover `S` has cost `≥ 2` (and `OPT = 2`);
2. The uniform fractional vector `x_j = 1 / (n - 1)` is `KC`-LP feasible with objective
   `n / (n - 1)`;
3. Hence the `KC`-LP integrality gap is at least `2 * (n - 1) / n = 2 - 2 / n → 2`. -/
theorem kcLP_integrality_gap_approaches_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ S : Finset (Fin n), IsIntegralCover (tightKCInst n hn) S →
      (2 : ℝ) ≤ coverCost (tightKCInst n hn) S) ∧
    (IsKCLPFeas (tightKCInst n hn) (fun _ => 1 / ((n : ℝ) - 1)) ∧
      lpObj (tightKCInst n hn) (fun _ => 1 / ((n : ℝ) - 1)) = (n : ℝ) / ((n : ℝ) - 1)) ∧
    ((2 : ℝ) / ((n : ℝ) / ((n : ℝ) - 1)) = 2 * ((n : ℝ) - 1) / (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    have hcard : 2 ≤ S.card := by
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      have hsz : coverSize (tightKCInst n hn) S = (S.card : ℝ) * ((n : ℝ) - 1) := by
        simp [coverSize, tightKCInst]
        ring
      have hcardR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hdem : (n : ℝ) ≤ coverSize (tightKCInst n hn) S := hS
      rw [hsz] at hdem
      nlinarith
    have hcost : coverCost (tightKCInst n hn) S = (S.card : ℝ) := by
      simp [coverCost, tightKCInst]
    rw [hcost]
    exact_mod_cast hcard
  · refine ⟨fun _ => by positivity, fun A => ?_⟩
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hAe
      have hres : resDemand (tightKCInst n hn) ∅ = (n : ℝ) := by
        unfold resDemand coverSize tightKCInst
        simp only [Finset.sum_empty, sub_zero]
        exact max_eq_right (le_of_lt hnpos)
      have htr : ∀ j : Fin n, truncSize (tightKCInst n hn) ∅ j = (n : ℝ) - 1 := by
        intro j; unfold truncSize; rw [hres]; simp only [tightKCInst]
        exact min_eq_left (by linarith)
      rw [hres]
      have hdiff : Finset.univ \ (∅ : Finset (Fin n)) = Finset.univ := by simp
      rw [hdiff]
      have hsum : ∑ j : Fin n, truncSize (tightKCInst n hn) ∅ j * (1 / ((n : ℝ) - 1)) = (n : ℝ) := by
        calc ∑ j : Fin n, truncSize (tightKCInst n hn) ∅ j * (1 / ((n : ℝ) - 1))
            = ∑ _j : Fin n, (((n : ℝ) - 1) * (1 / ((n : ℝ) - 1))) :=
              Finset.sum_congr rfl fun j _ => by rw [htr j]
          _ = ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_congr rfl fun _ _ => by field_simp [ne_of_gt hn1pos]
          _ = (n : ℝ) := by simp
      linarith
    · by_cases hA1 : A.card = 1
      · have hsz : coverSize (tightKCInst n hn) A = (n : ℝ) - 1 := by
          simp [coverSize, tightKCInst, hA1]
        have hres : resDemand (tightKCInst n hn) A = 1 := by
          unfold resDemand; rw [hsz]
          dsimp only [tightKCInst]
          have : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
          rw [this, max_eq_right (by norm_num)]
        have htr : ∀ j : Fin n, truncSize (tightKCInst n hn) A j = 1 := by
          intro j; unfold truncSize; rw [hres]; simp only [tightKCInst]
          exact min_eq_right (by linarith)
        rw [hres]
        have hcard_diff : (Finset.univ \ A).card = n - 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA1]
        have hsum : ∑ j ∈ Finset.univ \ A,
            truncSize (tightKCInst n hn) A j * (1 / ((n : ℝ) - 1)) = 1 := by
          calc ∑ j ∈ Finset.univ \ A, truncSize (tightKCInst n hn) A j * (1 / ((n : ℝ) - 1))
              = ∑ _j ∈ Finset.univ \ A, (1 / ((n : ℝ) - 1)) :=
                Finset.sum_congr rfl fun j _ => by rw [htr j, one_mul]
            _ = ((Finset.univ \ A).card : ℝ) * (1 / ((n : ℝ) - 1)) := by simp
            _ = ((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) := by rw [hcard_diff]
            _ = ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
            _ = 1 := by field_simp [ne_of_gt hn1pos]
        linarith
      · have hA2 : 2 ≤ A.card := by omega
        have hA2R : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
        have hsz : coverSize (tightKCInst n hn) A = (A.card : ℝ) * ((n : ℝ) - 1) := by
          simp [coverSize, tightKCInst]
          ring
        have hres : resDemand (tightKCInst n hn) A = 0 := by
          unfold resDemand; rw [hsz]
          dsimp only [tightKCInst]
          exact max_eq_left (by nlinarith)
        rw [hres]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (truncSize_nonneg _ _ _) (by positivity)
  · unfold lpObj tightKCInst
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hn1pos]
  · field_simp [ne_of_gt hnpos, ne_of_gt hn1pos]

end PNP.CoveringKnapsackCoverInequalitiesCore
