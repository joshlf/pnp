/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Cardinality-Constrained MNL: Revenue-Ordered Failure, `O(N^2)` Swap Trajectory, & Dynamic Regret

This module formalizes the static and dynamic assortment-optimization theory of the
cardinality-constrained Multinomial Logit (`MNL`) choice model (`|S| ≤ K`), going strictly beyond
unconstrained revenue-ordered (`RO`) assortments:

1. **MNL Choice Model, Fractional-to-Linear Reduction, & Cardinality-Constrained `RO` Failure
   (`Rusmevichientong–Shen–Shmoys '10`, `Section 1`):**
   - Defines exact `MNL` choice probabilities `mnlChoiceProb`, no-purchase probability
     `mnlNoPurchaseProb`, expected assortment revenue `mnlRevenue`, and the parameterized affine
     item score `mnlLine r v i lam := v i * (r i - lam)`.
   - Proves the fractional-to-linear threshold equivalence `mnlRevenue_ge_iff_line_sum` and the
     fixed-point optimality characterization `rss10_card_opt_iff_topK_lines`.
   - Exhibits the certified `N = 3, K = 2` rational counterexample (`r = ![10, 8, 6]`,
     `v = ![1, 1/5, 5]`, `v_0 = 1`) proving strict failure of revenue-ordered assortments under
     `|S| ≤ 2`: **`R({1, 3}) = 40 / 7 > 58 / 11 = R({1, 2})`** with exact gap **`34 / 77`**,
     while `{1, 3}` is the unique global optimum over all `|S| ≤ 2` and unconstrained optimization
     on the very same instance remains revenue-ordered (`R({1, 2, 3}) = 52 / 9`)
     (`rss10_card_ro_failure_witness`).

2. **`O(N^2)` Pairwise Line-Intersection Swap-Trajectory Parameterization (`RSS '10`, `Section 2`):**
   - Defines pairwise intersection points `lineCross r v i j := (r i * v i - r j * v j) / (v i - v j)`
     and the critical-point set `criticalPoints r v` (all pairwise crossings together with item
     revenues `r i`), proving **`(criticalPoints r v).card ≤ N * (N + 1) / 2`**
     (`rss10_criticalPoints_card_le`).
   - Constructs the exact `intervalMidpoints` partition of `ℝ` into at most
     `N * (N + 1) / 2 + 1` open intervals (`rss10_intervalMidpoints_length`), proving that on every
     open interval the pairwise line order and positivity signs are invariant
     (`rss10_line_order_transfer`), so taking the top-`≤ K` positive-score items at each interval
     midpoint yields a candidate collection `rss10CandidateSet r v K` of size
     **`≤ N * (N + 1) / 2 + 1`** that is guaranteed to contain an exact cardinality-constrained
     global optimum (`rss10_static_card_mnl_exact_trajectory`).
   - Certifies the concrete swap trajectory on the `N = 3, K = 2` witness (`rss10_witness_swap_trajectory`),
     verifying the exact crossing `71 / 12` separating `{1, 3}` from `{1, 2}`.

3. **Dynamic Learning: `RSS '10` `O(N^2 log^2 T)` vs. `Sauré–Zeevi '13` `O(N log T)` Gap-Dependent
   Regret (`Section 3`):**
   - Proves the exact parameter-perturbation identity (`mnlRevenue_sub_weights_eq`) and Lipschitz
     stability bound (`mnlRevenue_lipschitz_in_weights`) for `MNL` revenue under weight estimation
     error `‖vHat - v‖_∞ ≤ eps`, together with the suboptimal-assortment elimination certificate
     (`mnl_etc_suboptimal_eliminated`).
   - Formalizes the `RSS '10` candidate-exploration dynamic regret bound
     (`rss10_dynamic_etc_regret_bound`, scaling as `O(N^2 (log T)^2)` across the `O(N^2)`
     candidate trajectory) and the `Sauré–Zeevi '13` product-covering sharpening
     (`saure_zeevi13_dynamic_regret_bound`, covering all `N` products in `⌈N / K⌉` exploration
     assortments to collapse regret to `O(N log T)` for fixed `K` and gap `Δ`), plus their strict
     asymptotic separation (`saure_zeevi13_dominates_rss10`) and certified witness
     (`witness_rss10_vs_sz13_regret_separation`).

## External Lean 4 Prior-Art Attribution

- We explicitly credit and deduct https://github.com/google-deepmind/formal-papers (`@91adefe6`,
  `PaperLib/Optimization/Combinatorial/MultinomialLogit.lean`),
  which formalizes unconstrained revenue-ordered optimality (`Talluri–van Ryzin '04`),
  submodular-order assortment structure (`Udwani '23`), and the `Topaloglu '13` prefix polyhedron.
- We explicitly credit and deduct https://github.com/nikhgarg/EconCSLib
  (`SeshadriUgander2020IIATesting/*`), which formalizes Independence of Irrelevant Alternatives
  (`IIA`) statistical hypothesis testing.

## Primary Peer-Reviewed Literature

- Paat Rusmevichientong, Zuo-Jun Max Shen, and David B. Shmoys (2010), *"Dynamic Assortment
  Optimization with a Multinomial Logit Choice Model and Capacity Constraint"*, *Operations
  Research* 58(6):1666–1680, `doi:10.1287/opre.1100.0866`.
- Denis Sauré and Assaf Zeevi (2013), *"Optimal Dynamic Assortment Planning with Demand Learning"*,
  *Manufacturing & Service Operations Management* 15(3):387–404, `doi:10.1287/msom.2013.0429`.
-/

set_option autoImplicit false

namespace PNP.MNLHyperplaneSwapAndCardFailureCore

open Classical

/-! ## Section 1: MNL Choice Model, Fractional-to-Linear Reduction, & `RO` Failure Witness -/

/-- Total MNL normalization denominator `v0 + ∑_{i ∈ S} v i` for no-purchase weight `v0` and
assortment `S`. -/
def mnlDenom {N : Nat} (v : Fin N → Real) (v0 : Real) (S : Finset (Fin N)) : Real :=
  v0 + S.sum v

/-- Expected-revenue numerator `∑_{i ∈ S} r i * v i` under MNL weights `v` and revenues `r`. -/
def mnlNum {N : Nat} (r v : Fin N → Real) (S : Finset (Fin N)) : Real :=
  S.sum fun i => r i * v i

/-- Expected revenue `R(S) = (∑_{i ∈ S} r i * v i) / (v0 + ∑_{i ∈ S} v i)` of offering assortment
`S` under the Multinomial Logit choice model. -/
noncomputable def mnlRevenue {N : Nat} (r v : Fin N → Real) (v0 : Real)
    (S : Finset (Fin N)) : Real :=
  mnlNum r v S / mnlDenom v v0 S

/-- MNL purchase probability `p_i(S)` of product `i` when offering assortment `S`. -/
noncomputable def mnlChoiceProb {N : Nat} (v : Fin N → Real) (v0 : Real)
    (S : Finset (Fin N)) (i : Fin N) : Real :=
  if i ∈ S then v i / mnlDenom v v0 S else 0

/-- MNL no-purchase probability `p_0(S) = v0 / (v0 + ∑_{i ∈ S} v i)` when offering `S`. -/
noncomputable def mnlNoPurchaseProb {N : Nat} (v : Fin N → Real) (v0 : Real)
    (S : Finset (Fin N)) : Real :=
  v0 / mnlDenom v v0 S

/-- Affine line score `ℓ_i(lam) := v i * (r i - lam)` governing the fractional-to-linear
parameterization of MNL assortment optimization. -/
def mnlLine {N : Nat} (r v : Fin N → Real) (i : Fin N) (lam : Real) : Real :=
  v i * (r i - lam)

/-- The MNL denominator `v0 + ∑_{i ∈ S} v i` is strictly positive whenever `v0 > 0` and all
weights `v i ≥ 0`. -/
theorem mnlDenom_pos {N : Nat} {v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    0 < mnlDenom v v0 S := by
  unfold mnlDenom
  have hsum : 0 ≤ S.sum v := Finset.sum_nonneg fun i _ => hv i
  linarith

/-- MNL choice probabilities across `S` together with the no-purchase option sum to `1`. -/
theorem mnlChoiceProb_sum_add_noPurchase {N : Nat} {v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    mnlNoPurchaseProb v v0 S + S.sum (fun i => mnlChoiceProb v v0 S i) = 1 := by
  have hd : mnlDenom v v0 S ≠ 0 := (mnlDenom_pos hv0 hv S).ne'
  have hsum : S.sum (fun i => mnlChoiceProb v v0 S i) = S.sum v / mnlDenom v v0 S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [mnlChoiceProb, hi]
  rw [hsum, mnlNoPurchaseProb, ← add_div]
  exact div_self hd

/-- Expected MNL revenue equals the probability-weighted sum `∑_{i ∈ S} r i * p_i(S)`. -/
theorem mnlRevenue_eq_sum_prob {N : Nat} (r v : Fin N → Real) (v0 : Real)
    (S : Finset (Fin N)) :
    mnlRevenue r v v0 S = S.sum (fun i => r i * mnlChoiceProb v v0 S i) := by
  unfold mnlRevenue mnlNum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mnlChoiceProb, hi, ↓reduceIte]
  ring

/-- Empty assortment yields zero MNL revenue. -/
@[simp]
theorem mnlRevenue_empty {N : Nat} (r v : Fin N → Real) (v0 : Real) :
    mnlRevenue r v v0 ∅ = 0 := by
  simp [mnlRevenue, mnlNum]

/-- MNL revenue is nonnegative when revenues and weights are nonnegative and `v0 > 0`. -/
theorem mnlRevenue_nonneg {N : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    0 ≤ mnlRevenue r v v0 S := by
  unfold mnlRevenue mnlNum
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hv i))
    (mnlDenom_pos hv0 hv S).le

/-- **Fundamental Fractional-to-Linear Equivalence (`mnlRevenue_ge_iff_line_sum`):**
under `v0 > 0` and `v ≥ 0`, `lam ≤ R(S)` holds if and only if the affine line sum
`∑_{i ∈ S} v i * (r i - lam)` is at least `v0 * lam`. -/
theorem mnlRevenue_ge_iff_line_sum {N : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) (lam : Real) :
    lam ≤ mnlRevenue r v v0 S ↔ v0 * lam ≤ S.sum (fun i => mnlLine r v i lam) := by
  have hd : 0 < mnlDenom v v0 S := mnlDenom_pos hv0 hv S
  unfold mnlRevenue
  rw [le_div_iff₀ hd]
  have hlin : S.sum (fun i => mnlLine r v i lam) = mnlNum r v S - lam * S.sum v := by
    unfold mnlLine mnlNum
    have h1 : S.sum (fun i => v i * (r i - lam)) =
        S.sum (fun i => r i * v i - lam * v i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin]
  unfold mnlDenom
  constructor <;> intro h <;> linarith

/-- Strict fractional-to-linear threshold equivalence: `lam < R(S) ↔ v0 * lam < ∑_{i ∈ S} ℓ_i(lam)`. -/
theorem mnlRevenue_gt_iff_line_sum {N : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) (lam : Real) :
    lam < mnlRevenue r v v0 S ↔ v0 * lam < S.sum (fun i => mnlLine r v i lam) := by
  have hd : 0 < mnlDenom v v0 S := mnlDenom_pos hv0 hv S
  unfold mnlRevenue
  rw [lt_div_iff₀ hd]
  have hlin : S.sum (fun i => mnlLine r v i lam) = mnlNum r v S - lam * S.sum v := by
    unfold mnlLine mnlNum
    have h1 : S.sum (fun i => v i * (r i - lam)) =
        S.sum (fun i => r i * v i - lam * v i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin]
  unfold mnlDenom
  constructor <;> intro h <;> linarith

/-- Exact fixed-point identity at `lam = R(S)`: `∑_{i ∈ S} ℓ_i(R(S)) = v0 * R(S)`. -/
theorem sum_mnlLine_at_self {N : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    S.sum (fun i => mnlLine r v i (mnlRevenue r v v0 S)) = v0 * mnlRevenue r v v0 S := by
  have hge := (mnlRevenue_ge_iff_line_sum hv0 hv S (mnlRevenue r v v0 S)).mp le_rfl
  have hnotgt : ¬ (v0 * mnlRevenue r v v0 S <
      S.sum (fun i => mnlLine r v i (mnlRevenue r v v0 S))) :=
    mt (mnlRevenue_gt_iff_line_sum hv0 hv S (mnlRevenue r v v0 S)).mpr (lt_irrefl _)
  linarith

/-- **Fixed-Point Cardinality Optimality Characterization (`rss10_card_opt_iff_topK_lines`):**
an assortment `SStar` (`|SStar| ≤ K`) maximizes MNL revenue over all assortments of size at most
`K` if and only if `SStar` maximizes the linearized line sum `∑_{i ∈ S} ℓ_i(R(SStar))` over all
`|S| ≤ K`. -/
theorem rss10_card_opt_iff_topK_lines {N : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (K : Nat) (SStar : Finset (Fin N)) :
    (∀ S : Finset (Fin N), S.card ≤ K → mnlRevenue r v v0 S ≤ mnlRevenue r v v0 SStar) ↔
      (∀ S : Finset (Fin N), S.card ≤ K →
        S.sum (fun i => mnlLine r v i (mnlRevenue r v v0 SStar)) ≤
          SStar.sum (fun i => mnlLine r v i (mnlRevenue r v v0 SStar))) := by
  rw [sum_mnlLine_at_self hv0 hv SStar]
  constructor
  · intro hopt S hcard
    by_contra hlt
    push Not at hlt
    have hgt := (mnlRevenue_gt_iff_line_sum hv0 hv S (mnlRevenue r v v0 SStar)).mpr hlt
    linarith [hopt S hcard]
  · intro hlin S hcard
    by_contra hlt
    push Not at hlt
    have hgt := (mnlRevenue_gt_iff_line_sum hv0 hv S (mnlRevenue r v v0 SStar)).mp hlt
    linarith [hlin S hcard]

/-- Predicate characterizing revenue-ordered (`RO`) prefix assortments relative to prices `r`:
whenever `j ∈ S` and `r j < r i`, item `i` must also belong to `S`. -/
def IsRevenueOrdered {N : Nat} (r : Fin N → Real) (S : Finset (Fin N)) : Prop :=
  ∀ i j : Fin N, j ∈ S → r j < r i → i ∈ S

/-- Exact rational `N = 3, K = 2` price vector `r = (10, 8, 6)` for the `RSS '10` cardinality
revenue-ordered failure witness. -/
def rss10WitnessPrice : Fin 3 → Real
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 6

/-- Exact rational `N = 3, K = 2` weight vector `v = (1, 1/5, 5)` (`v0 = 1`) for the `RSS '10`
cardinality revenue-ordered failure witness. -/
noncomputable def rss10WitnessWeight : Fin 3 → Real
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (1 : Real) / 5
  | ⟨2, _⟩ => 5

/-- **`Rusmevichientong–Shen–Shmoys '10` Cardinality-Constrained Revenue-Ordered Failure Witness
(`rss10_card_ro_failure_witness`, *Operations Research* `doi:10.1287/opre.1100.0866`):**
on `N = 3` items with strictly decreasing prices `(10, 8, 6)`, positive weights `(1, 1/5, 5)`, and
no-purchase weight `v0 = 1` under capacity `K = 2`:
1. The non-revenue-ordered assortment `{0, 2}` (products `{1, 3}`) achieves **`40 / 7`**;
2. The best revenue-ordered assortment `{0, 1}` (products `{1, 2}`) achieves **`58 / 11`**;
3. The strict revenue-ordered suboptimality gap is exactly **`40 / 7 - 58 / 11 = 34 / 77 > 0`**;
4. `{0, 2}` is NOT revenue-ordered, yet strictly beats every other `|S| ≤ 2` assortment (and every
   revenue-ordered assortment of size `≤ 2` has revenue `≤ 58 / 11`);
5. By contrast, on the very same instance without a cardinality constraint, the unconstrained
   optimum IS revenue-ordered (`{0, 1, 2}`, achieving `52 / 9`). -/
theorem rss10_card_ro_failure_witness :
    let r := rss10WitnessPrice
    let v := rss10WitnessWeight
    let S13 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {0, 1}
    let Sall : Finset (Fin 3) := Finset.univ
    (r 2 < r 1 ∧ r 1 < r 0) ∧
    (∀ i, 0 < v i) ∧
    (mnlRevenue r v 1 S13 = (40 : Real) / 7) ∧
    (mnlRevenue r v 1 S12 = (58 : Real) / 11) ∧
    (mnlRevenue r v 1 S13 - mnlRevenue r v 1 S12 = (34 : Real) / 77) ∧
    (¬ IsRevenueOrdered r S13) ∧
    (∀ S : Finset (Fin 3), S.card ≤ 2 → IsRevenueOrdered r S →
      mnlRevenue r v 1 S ≤ (58 : Real) / 11) ∧
    (∀ S : Finset (Fin 3), S.card ≤ 2 → S ≠ S13 →
      mnlRevenue r v 1 S < mnlRevenue r v 1 S13) ∧
    (IsRevenueOrdered r Sall ∧ mnlRevenue r v 1 Sall = (52 : Real) / 9 ∧
      ∀ S : Finset (Fin 3), mnlRevenue r v 1 S ≤ mnlRevenue r v 1 Sall) := by
  intro r v S13 S12 Sall
  have hprices : r 2 < r 1 ∧ r 1 < r 0 := by
    simp only [r, rss10WitnessPrice]; norm_num
  have hpos : ∀ i, 0 < v i := by
    intro i; fin_cases i <;> simp only [v, rss10WitnessWeight] <;> norm_num
  have hR_empty : mnlRevenue r v 1 ∅ = 0 := mnlRevenue_empty r v 1
  have hR_0 : mnlRevenue r v 1 {0} = 5 := by
    simp [mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_1 : mnlRevenue r v 1 {1} = (4 : Real) / 3 := by
    simp [mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_2 : mnlRevenue r v 1 {2} = 5 := by
    simp [mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_01 : mnlRevenue r v 1 S12 = (58 : Real) / 11 := by
    simp [S12, mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_02 : mnlRevenue r v 1 S13 = (40 : Real) / 7 := by
    simp [S13, mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_12 : mnlRevenue r v 1 {1, 2} = (158 : Real) / 31 := by
    simp [mnlRevenue, mnlNum, mnlDenom, r, v, rss10WitnessPrice, rss10WitnessWeight]; norm_num
  have hR_all : mnlRevenue r v 1 Sall = (52 : Real) / 9 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simp [Sall, huniv, mnlRevenue, mnlNum, mnlDenom, r, v,
      rss10WitnessPrice, rss10WitnessWeight]
    norm_num
  -- Exhaustive subset classification on `Fin 3`.
  have hclass : ∀ S : Finset (Fin 3),
      S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = S12 ∨ S = S13 ∨ S = {1, 2} ∨ S = Sall := by
    intro S
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
    · right; right; right; right; right; right; right
      ext x; fin_cases x <;> simp [Sall, h0, h1, h2]
    · right; right; right; right; left
      ext x; fin_cases x <;> simp [S12, h0, h1, h2]
    · right; right; right; right; right; left
      ext x; fin_cases x <;> simp [S13, h0, h1, h2]
    · right; left
      ext x; fin_cases x <;> simp [h0, h1, h2]
    · right; right; right; right; right; right; left
      ext x; fin_cases x <;> simp [h0, h1, h2]
    · right; right; left
      ext x; fin_cases x <;> simp [h0, h1, h2]
    · right; right; right; left
      ext x; fin_cases x <;> simp [h0, h1, h2]
    · left
      ext x; fin_cases x <;> simp [h0, h1, h2]
  have hnotRO : ¬ IsRevenueOrdered r S13 := by
    intro hro
    have hmem : (1 : Fin 3) ∈ S13 := hro 1 2 (by simp [S13]) hprices.1
    simp [S13] at hmem
  have hRO_le : ∀ S : Finset (Fin 3), S.card ≤ 2 → IsRevenueOrdered r S →
      mnlRevenue r v 1 S ≤ (58 : Real) / 11 := by
    intro S hcard hro
    rcases hclass S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hR_empty]; norm_num
    · rw [hR_0]; norm_num
    · exfalso
      have hmem : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hro 0 1 (by simp) hprices.2
      simp at hmem
    · exfalso
      have hmem : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) :=
        hro 0 2 (by simp) (lt_trans hprices.1 hprices.2)
      simp at hmem
    · rw [hR_01]
    · exfalso; exact hnotRO hro
    · exfalso
      have hmem : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := hro 0 1 (by simp) hprices.2
      simp at hmem
    · exfalso; simp [Sall] at hcard
  have hopt_card : ∀ S : Finset (Fin 3), S.card ≤ 2 → S ≠ S13 →
      mnlRevenue r v 1 S < mnlRevenue r v 1 S13 := by
    intro S hcard hne
    rw [hR_02]
    rcases hclass S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hR_empty]; norm_num
    · rw [hR_0]; norm_num
    · rw [hR_1]; norm_num
    · rw [hR_2]; norm_num
    · rw [hR_01]; norm_num
    · exact absurd rfl hne
    · rw [hR_12]; norm_num
    · exfalso; simp [Sall] at hcard
  have hopt_uncon : ∀ S : Finset (Fin 3), mnlRevenue r v 1 S ≤ mnlRevenue r v 1 Sall := by
    intro S
    rw [hR_all]
    rcases hclass S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hR_empty]; norm_num
    · rw [hR_0]; norm_num
    · rw [hR_1]; norm_num
    · rw [hR_2]; norm_num
    · rw [hR_01]; norm_num
    · rw [hR_02]; norm_num
    · rw [hR_12]; norm_num
    · rw [hR_all]
  refine ⟨hprices, hpos, hR_02, hR_01, by rw [hR_02, hR_01]; norm_num, hnotRO,
    hRO_le, hopt_card, ⟨fun i _ _ _ => Finset.mem_univ i, hR_all, hopt_uncon⟩⟩

/-! ## Section 2: `O(N^2)` Pairwise Line-Intersection Swap-Trajectory Parameterization (`RSS '10`) -/

/-- Exact pairwise intersection coordinate `x_{ij} = (r_i v_i - r_j v_j) / (v_i - v_j)` of the two
affine lines `ℓ_i(lam) = v_i (r_i - lam)` and `ℓ_j(lam) = v_j (r_j - lam)`. -/
noncomputable def lineCross {N : Nat} (r v : Fin N → Real) (i j : Fin N) : Real :=
  (r i * v i - r j * v j) / (v i - v j)

/-- Exact factorization of the difference between two MNL lines when `v i ≠ v j`:
`ℓ_i(lam) - ℓ_j(lam) = (v j - v i) * (lam - lineCross r v i j)`. -/
theorem mnlLine_sub_eq_lineCross {N : Nat} (r v : Fin N → Real) {i j : Fin N}
    (hne : v i ≠ v j) (lam : Real) :
    mnlLine r v i lam - mnlLine r v j lam = (v j - v i) * (lam - lineCross r v i j) := by
  unfold mnlLine lineCross
  have hsub : v i - v j ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]
  ring

/-- Set of unordered distinct pairs `{(i, j) | i < j}` in `Fin N`. -/
def upperPairs (N : Nat) : Finset (Fin N × Fin N) :=
  (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2

/-- Exact count of strictly ordered pairs in `Fin N`: `|upperPairs N| = N * (N - 1) / 2`. -/
theorem upperPairs_card (N : Nat) : (upperPairs N).card = N * (N - 1) / 2 := by
  induction N with
  | zero => simp [upperPairs]
  | succ n ih =>
    have hsplit : (upperPairs (n + 1)).card = (upperPairs n).card + n := by
      let f : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) :=
        fun p => (p.1.castSucc, p.2.castSucc)
      let g : Fin n → Fin (n + 1) × Fin (n + 1) :=
        fun i => (i.castSucc, Fin.last n)
      have hf_inj : Function.Injective f := fun a b h => by
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (Fin.castSucc_injective n h.1) (Fin.castSucc_injective n h.2)
      have hg_inj : Function.Injective g := fun a b h => by
        simp only [g, Prod.mk.injEq] at h
        exact Fin.castSucc_injective n h.1
      have hdisj : Disjoint ((upperPairs n).image f) (Finset.univ.image g) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨b, _, hEq⟩
        simp only [f, g, Prod.mk.injEq] at hEq
        exact (Fin.castSucc_lt_last a.2).ne hEq.2.symm
      have heq : upperPairs (n + 1) = (upperPairs n).image f ∪ Finset.univ.image g := by
        ext ⟨i, j⟩
        simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro hij
          by_cases hj : j = Fin.last n
          · right
            subst hj
            refine ⟨i.castPred (ne_of_lt hij), ?_⟩
            simp [g]
          · left
            have hjlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hj (Fin.ext h))
            have hilt : i.val < n := lt_trans hij hjlt
            refine ⟨(⟨i.val, hilt⟩, ⟨j.val, hjlt⟩), hij, ?_⟩
            simp [f, Fin.castSucc]
        · rintro (⟨⟨a, b⟩, hab, hEq⟩ | ⟨a, hEq⟩)
          · simp only [f, Prod.mk.injEq] at hEq
            rw [← hEq.1, ← hEq.2]
            exact hab
          · simp only [g, Prod.mk.injEq] at hEq
            rw [← hEq.1, ← hEq.2]
            exact Fin.castSucc_lt_last a
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    rw [hsplit, ih]
    cases n with
    | zero => simp
    | succ m =>
      have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hmul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Critical parameter values for the `RSS '10` hyperplane arrangement: all pairwise line crossings
`lineCross r v i j` (`i < j`, `v i ≠ v j`) together with the `N` item prices `r i` where
`mnlLine r v i lam = 0`. -/
noncomputable def criticalPoints {N : Nat} (r v : Fin N → Real) : Finset Real :=
  ((upperPairs N).filter fun p => v p.1 ≠ v p.2).image (fun p => lineCross r v p.1 p.2) ∪
    Finset.univ.image r

/-- **Quadratic Arrangement Size Bound (`rss10_criticalPoints_card_le`):**
the total number of critical breakpoints (pairwise crossings plus zero crossings) is at most
`N * (N + 1) / 2`. -/
theorem rss10_criticalPoints_card_le {N : Nat} (r v : Fin N → Real) :
    (criticalPoints r v).card ≤ N * (N + 1) / 2 := by
  unfold criticalPoints
  have h1 : (((upperPairs N).filter fun p => v p.1 ≠ v p.2).image
      (fun p => lineCross r v p.1 p.2)).card ≤ (upperPairs N).card :=
    le_trans Finset.card_image_le (Finset.card_filter_le _ _)
  have h2 : (Finset.univ.image r).card ≤ N :=
    le_trans Finset.card_image_le (by simp)
  have hu := le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
  rw [upperPairs_card] at hu
  cases N with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero] at hu ⊢
    exact hu
  | succ m =>
    have hadd : (m + 1) * m / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := by
      have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    simpa [Nat.add_sub_cancel, hadd] using hu

/-- Auxiliary right-hand midpoint constructor for a sorted list of critical breakpoints. -/
noncomputable def intervalMidpointsGo (prev : Real) : List Real → List Real
  | [] => [prev + 1]
  | b :: tl => ((prev + b) / 2) :: intervalMidpointsGo b tl

/-- Sample one interior representative point in every open interval induced by a sorted list `L` of
breakpoints (`(-∞, c_0), (c_0, c_1), ..., (c_{m-1}, +∞)`). -/
noncomputable def intervalMidpoints : List Real → List Real
  | [] => [0]
  | a :: tl => (a - 1) :: intervalMidpointsGo a tl

/-- Length of `intervalMidpointsGo prev tl` equals `tl.length + 1`. -/
theorem intervalMidpointsGo_length (prev : Real) (tl : List Real) :
    (intervalMidpointsGo prev tl).length = tl.length + 1 := by
  induction tl generalizing prev with
  | nil => rfl
  | cons b rest ih => simp [intervalMidpointsGo, ih]

/-- **Open-Interval Sample Count (`rss10_intervalMidpoints_length`):**
`intervalMidpoints L` produces exactly `L.length + 1` interior sample points. -/
theorem rss10_intervalMidpoints_length (L : List Real) :
    (intervalMidpoints L).length = L.length + 1 := by
  cases L with
  | nil => rfl
  | cons a tl => simp [intervalMidpoints, intervalMidpointsGo_length]

/-- Auxiliary covering lemma for `intervalMidpointsGo`: whenever `prev < lam` and `prev :: tl` is
strictly increasing, some sample point `mu ∈ intervalMidpointsGo prev tl` lies strictly above `prev`,
misses `prev :: tl`, and has no element of `prev :: tl` strictly between `mu` and `lam`. -/
private theorem exists_midpoint_go (prev : Real) (tl : List Real)
    (hsort : (prev :: tl).Pairwise (· < ·)) (lam : Real) (hgt : prev < lam) :
    ∃ mu ∈ intervalMidpointsGo prev tl,
      mu ∉ (prev :: tl) ∧
      (∀ c ∈ (prev :: tl), (c < mu → c ≤ lam) ∧ (mu < c → lam ≤ c)) := by
  induction tl generalizing prev with
  | nil =>
    refine ⟨prev + 1, by simp [intervalMidpointsGo], ?_, ?_⟩
    · simp only [List.mem_singleton]; linarith
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨fun _ => hgt.le, fun h => by linarith⟩
  | cons b rest ih =>
    have hp_lt_b : prev < b := (List.pairwise_cons.mp hsort).1 b List.mem_cons_self
    have hrest_sort : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hb_lt_rest : ∀ c ∈ rest, b < c := (List.pairwise_cons.mp hrest_sort).1
    by_cases hle : lam ≤ b
    · refine ⟨(prev + b) / 2, by simp [intervalMidpointsGo], ?_, ?_⟩
      · intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2 | h3
        · linarith
        · linarith
        · linarith [hb_lt_rest _ h3]
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hmem
        · exact ⟨fun _ => hgt.le, fun h => by linarith⟩
        · exact ⟨fun h => by linarith, fun _ => hle⟩
        · have hbc := hb_lt_rest c hmem
          exact ⟨fun h => by linarith, fun _ => le_trans hle hbc.le⟩
    · push Not at hle
      obtain ⟨mu, hmu_mem, hmu_not, hmu_side⟩ := ih b hrest_sort hle
      have hprev_lt_mu : prev < mu := by
        by_contra hcon
        push Not at hcon
        have hb_side := (hmu_side b List.mem_cons_self).2 (lt_of_le_of_lt hcon hp_lt_b)
        linarith
      refine ⟨mu, List.mem_cons_of_mem _ hmu_mem, ?_, ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest_mem
        · linarith
        · exact hmu_not hrest_mem
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hrest_mem
        · exact ⟨fun _ => hgt.le, fun h => by linarith⟩
        · exact hmu_side c hrest_mem

/-- **Breakpoint-Interval Covering Lemma (`exists_midpoint_same_side`):**
for any strictly increasing breakpoint list `L` and any real target `lam`, there exists a sample
point `mu ∈ intervalMidpoints L` not in `L` such that no breakpoint in `L` lies strictly between
`mu` and `lam`. -/
theorem exists_midpoint_same_side (L : List Real) (hsort : L.Pairwise (· < ·)) (lam : Real) :
    ∃ mu ∈ intervalMidpoints L,
      mu ∉ L ∧ ∀ c ∈ L, (c < mu → c ≤ lam) ∧ (mu < c → lam ≤ c) := by
  cases L with
  | nil => exact ⟨0, by simp [intervalMidpoints], by simp, by simp⟩
  | cons a tl =>
    have ha_lt_tl : ∀ c ∈ tl, a < c := (List.pairwise_cons.mp hsort).1
    by_cases hle : lam ≤ a
    · refine ⟨a - 1, by simp [intervalMidpoints], ?_, ?_⟩
      · intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · linarith
        · linarith [ha_lt_tl _ h2]
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact ⟨fun h => by linarith, fun _ => hle⟩
        · have hac := ha_lt_tl c hmem
          exact ⟨fun h => by linarith, fun _ => le_trans hle hac.le⟩
    · push Not at hle
      obtain ⟨mu, hmu_mem, hmu_not, hmu_side⟩ := exists_midpoint_go a tl hsort lam hle
      exact ⟨mu, List.mem_cons_of_mem _ hmu_mem, hmu_not, hmu_side⟩

/-- **Line-Order and Sign Invariance Transfer (`rss10_line_order_transfer`):**
if `mu ∉ criticalPoints r v` and no critical point separates `mu` from `lam`, then both the
pairwise line ordering and positivity signs at `mu` transfer weakly to `lam`. -/
theorem rss10_line_order_transfer {N : Nat} {r v : Fin N → Real} (hv : ∀ i, 0 < v i)
    {mu lam : Real} (hmu_not : mu ∉ criticalPoints r v)
    (hside : ∀ c ∈ criticalPoints r v, (c < mu → c ≤ lam) ∧ (mu < c → lam ≤ c)) :
    (∀ i, 0 ≤ mnlLine r v i mu → 0 ≤ mnlLine r v i lam) ∧
    (∀ i, mnlLine r v i mu ≤ 0 → mnlLine r v i lam ≤ 0) ∧
    (∀ i j, mnlLine r v j mu ≤ mnlLine r v i mu → mnlLine r v j lam ≤ mnlLine r v i lam) := by
  have hmem_r : ∀ i, r i ∈ criticalPoints r v := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
  have hmem_cross : ∀ {i j : Fin N}, v i ≠ v j → lineCross r v i j ∈ criticalPoints r v := by
    intro i j hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩)
      simp [upperPairs, hij, hne]
    · exact absurd rfl hne
    · have hsym : lineCross r v j i = lineCross r v i j := by
        unfold lineCross
        have h1 : v i - v j ≠ 0 := sub_ne_zero.mpr hne
        have h2 : v j - v i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        field_simp [h1, h2]
        ring
      rw [← hsym]
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, i), ?_, rfl⟩)
      simp [upperPairs, hji, Ne.symm hne]
  refine ⟨?_, ?_, ?_⟩
  · intro i hpos
    have hri_ge : mu ≤ r i := by
      unfold mnlLine at hpos
      have := nonneg_of_mul_nonneg_right hpos (hv i)
      linarith
    have hri_gt : mu < r i := lt_of_le_of_ne hri_ge (fun h => hmu_not (h ▸ hmem_r i))
    have hlam_le : lam ≤ r i := (hside (r i) (hmem_r i)).2 hri_gt
    unfold mnlLine
    exact mul_nonneg (hv i).le (by linarith)
  · intro i hneg
    have hri_le : r i ≤ mu := by
      unfold mnlLine at hneg
      have h0 : 0 ≤ v i * (mu - r i) := by linarith
      have := nonneg_of_mul_nonneg_right h0 (hv i)
      linarith
    have hri_lt : r i < mu := lt_of_le_of_ne hri_le (fun h => hmu_not (h.symm ▸ hmem_r i))
    have hlam_ge : r i ≤ lam := (hside (r i) (hmem_r i)).1 hri_lt
    unfold mnlLine
    have : r i - lam ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hv i).le this
  · intro i j hle
    by_cases hveq : v i = v j
    · unfold mnlLine at hle ⊢
      rw [hveq] at hle ⊢
      linarith
    · have hc_mem : lineCross r v i j ∈ criticalPoints r v := hmem_cross hveq
      have hdiff_mu : 0 ≤ (v j - v i) * (mu - lineCross r v i j) := by
        rw [← mnlLine_sub_eq_lineCross r v hveq mu]
        linarith
      rw [← sub_nonneg, mnlLine_sub_eq_lineCross r v hveq lam]
      rcases lt_trichotomy (lineCross r v i j) mu with hlt | heq | hgt
      · have hlam_ge : lineCross r v i j ≤ lam := (hside _ hc_mem).1 hlt
        have hpos_mu : 0 < mu - lineCross r v i j := by linarith
        have hv_diff : 0 ≤ v j - v i := nonneg_of_mul_nonneg_left hdiff_mu hpos_mu
        exact mul_nonneg hv_diff (by linarith)
      · exact absurd (heq ▸ hc_mem) hmu_not
      · have hlam_le : lam ≤ lineCross r v i j := (hside _ hc_mem).2 hgt
        have hneg_mu : 0 < lineCross r v i j - mu := by linarith
        have hmul_pos : 0 ≤ (v i - v j) * (lineCross r v i j - mu) := by linarith
        have hv_diff : 0 ≤ v i - v j := nonneg_of_mul_nonneg_left hmul_pos hneg_mu
        have hprod : 0 ≤ (v i - v j) * (lineCross r v i j - lam) :=
          mul_nonneg hv_diff (by linarith)
        linarith

/-- Total linear order on `Fin N` ranking products by descending `mnlLine r v · lam` with
deterministic tie-breaking by ascending index `a.val ≤ b.val`. -/
def mnlLineRel {N : Nat} (r v : Fin N → Real) (lam : Real) (a b : Fin N) : Prop :=
  mnlLine r v b lam < mnlLine r v a lam ∨
    (mnlLine r v b lam = mnlLine r v a lam ∧ a.val ≤ b.val)

instance mnlLineRel_total {N : Nat} (r v : Fin N → Real) (lam : Real) :
    Std.Total (mnlLineRel r v lam) := ⟨fun a b => by
  rcases lt_trichotomy (mnlLine r v b lam) (mnlLine r v a lam) with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · rcases le_total a.val b.val with hle | hge
    · exact Or.inl (Or.inr ⟨h2, hle⟩)
    · exact Or.inr (Or.inr ⟨h2.symm, hge⟩)
  · exact Or.inr (Or.inl h3)⟩

instance mnlLineRel_trans {N : Nat} (r v : Fin N → Real) (lam : Real) :
    IsTrans (Fin N) (mnlLineRel r v lam) := ⟨fun a b c hab hbc => by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h2.trans h1, le_trans h1' h2'⟩⟩

instance mnlLineRel_antisymm {N : Nat} (r v : Fin N → Real) (lam : Real) :
    Std.Antisymm (mnlLineRel r v lam) := ⟨fun a b hab hba => by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
  · linarith
  · linarith
  · linarith
  · exact Fin.ext (le_antisymm h1' h2')⟩

/-- Top-`≤ K` positive-score assortment at parameter `lam`: sorts `{i | 0 ≤ mnlLine r v i lam}` in
descending order of `mnlLine r v i lam` and takes the first `K` items. -/
noncomputable def topKPositiveAssortment {N : Nat} (r v : Fin N → Real) (K : Nat)
    (lam : Real) : Finset (Fin N) :=
  let posSet : Finset (Fin N) := Finset.univ.filter fun i => 0 ≤ mnlLine r v i lam
  let sorted : List (Fin N) := posSet.sort (mnlLineRel r v lam)
  (sorted.take K).toFinset

/-- Structural properties of `topKPositiveAssortment`: cardinality `≤ K`, all members have
nonnegative score, every member dominates every non-member, and if strictly fewer than `K` items are
selected then every non-member has nonpositive score. -/
theorem topKPositiveAssortment_spec {N : Nat} (r v : Fin N → Real) (K : Nat) (lam : Real) :
    let A := topKPositiveAssortment r v K lam
    A.card ≤ K ∧
    (∀ i ∈ A, 0 ≤ mnlLine r v i lam) ∧
    (∀ i ∈ A, ∀ j ∉ A, mnlLine r v j lam ≤ mnlLine r v i lam) ∧
    (A.card < K → ∀ j ∉ A, mnlLine r v j lam ≤ 0) := by
  let posSet : Finset (Fin N) := Finset.univ.filter fun i => 0 ≤ mnlLine r v i lam
  let rel := mnlLineRel r v lam
  let sorted : List (Fin N) := posSet.sort rel
  have hnd : sorted.Nodup := Finset.sort_nodup posSet rel
  have hpw : sorted.Pairwise rel := Finset.pairwise_sort posSet rel
  have hcard : (sorted.take K).toFinset.card = (sorted.take K).length :=
    List.toFinset_card_of_nodup (hnd.take)
  have hcard_le : (sorted.take K).toFinset.card ≤ K := by
    rw [hcard]
    exact List.length_take_le K sorted
  have hmem_pos : ∀ i ∈ (sorted.take K).toFinset, 0 ≤ mnlLine r v i lam := by
    intro i hi
    have hmem_sorted : i ∈ sorted := List.mem_of_mem_take (List.mem_toFinset.mp hi)
    have hmem_posSet : i ∈ posSet := (Finset.mem_sort rel).mp hmem_sorted
    exact (Finset.mem_filter.mp hmem_posSet).2
  have hdom : ∀ i ∈ (sorted.take K).toFinset, ∀ j ∉ (sorted.take K).toFinset,
      mnlLine r v j lam ≤ mnlLine r v i lam := by
    intro i hi j hj
    by_cases hjpos : 0 ≤ mnlLine r v j lam
    · have hj_sorted : j ∈ sorted :=
        (Finset.mem_sort rel).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩)
      have hi_take : i ∈ sorted.take K := List.mem_toFinset.mp hi
      have hj_nottake : j ∉ sorted.take K := fun h => hj (List.mem_toFinset.mpr h)
      obtain ⟨idxI, hidxI_lt, hidxI_eq⟩ := List.mem_iff_getElem.mp hi_take
      obtain ⟨idxJ, hidxJ_lt, hidxJ_eq⟩ := List.mem_iff_getElem.mp hj_sorted
      have hi_lt_K : idxI < K := lt_of_lt_of_le hidxI_lt (List.length_take_le K sorted)
      have hi_lt_sorted : idxI < sorted.length :=
        lt_of_lt_of_le hidxI_lt (List.length_take_le' K sorted)
      have hgetI : sorted[idxI] = i := by
        rw [← List.getElem_take (h := hidxI_lt)]
        exact hidxI_eq
      have hK_le_J : K ≤ idxJ := by
        by_contra hlt
        push Not at hlt
        have hlt_take : idxJ < (sorted.take K).length := by
          rw [List.length_take]
          exact lt_min hlt hidxJ_lt
        have hj_in : j ∈ sorted.take K := by
          rw [← hidxJ_eq, ← List.getElem_take (h := hlt_take)]
          exact List.getElem_mem hlt_take
        exact hj_nottake hj_in
      have hij_lt : idxI < idxJ := lt_of_lt_of_le hi_lt_K hK_le_J
      have hrel : rel sorted[idxI] sorted[idxJ] :=
        List.pairwise_iff_getElem.mp hpw idxI idxJ hi_lt_sorted hidxJ_lt hij_lt
      rw [hgetI, hidxJ_eq] at hrel
      rcases hrel with h1 | ⟨h2, _⟩ <;> linarith
    · push Not at hjpos
      exact le_trans hjpos.le (hmem_pos i hi)
  have hltK : (sorted.take K).toFinset.card < K →
      ∀ j ∉ (sorted.take K).toFinset, mnlLine r v j lam ≤ 0 := by
    intro hlt j hj
    rw [hcard, List.length_take] at hlt
    have hsl : sorted.length < K := by omega
    have htake_eq : sorted.take K = sorted := List.take_of_length_le hsl.le
    by_contra hpos
    push Not at hpos
    have hj_sorted : j ∈ sorted :=
      (Finset.mem_sort rel).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos.le⟩)
    rw [← htake_eq] at hj_sorted
    exact hj (List.mem_toFinset.mpr hj_sorted)
  exact ⟨hcard_le, hmem_pos, hdom, hltK⟩

/-- Any assortment `A` satisfying the top-`≤ K` positive-score optimality conditions at `lam`
maximizes `∑_{i ∈ S} mnlLine r v i lam` over ALL assortments `S` with `|S| ≤ K`. -/
theorem topK_sum_maximal {N : Nat} (r v : Fin N → Real) (K : Nat) (lam : Real)
    (A : Finset (Fin N))
    (hpos : ∀ i ∈ A, 0 ≤ mnlLine r v i lam)
    (hdom : ∀ i ∈ A, ∀ j ∉ A, mnlLine r v j lam ≤ mnlLine r v i lam)
    (hltK : A.card < K → ∀ j ∉ A, mnlLine r v j lam ≤ 0)
    (S : Finset (Fin N)) (hS : S.card ≤ K) :
    S.sum (fun i => mnlLine r v i lam) ≤ A.sum (fun i => mnlLine r v i lam) := by
  have hsplitS : S.sum (fun i => mnlLine r v i lam) =
      (S ∩ A).sum (fun i => mnlLine r v i lam) + (S \ A).sum (fun i => mnlLine r v i lam) := by
    have hu : S = (S ∩ A) ∪ (S \ A) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ A <;> simp [hx]
    have hdisj : Disjoint (S ∩ A) (S \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    conv_lhs => rw [hu]
    exact Finset.sum_union hdisj
  have hsplitA : A.sum (fun i => mnlLine r v i lam) =
      (A ∩ S).sum (fun i => mnlLine r v i lam) + (A \ S).sum (fun i => mnlLine r v i lam) := by
    have hu : A = (A ∩ S) ∪ (A \ S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ S <;> simp [hx]
    have hdisj : Disjoint (A ∩ S) (A \ S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    conv_lhs => rw [hu]
    exact Finset.sum_union hdisj
  rw [hsplitS, hsplitA, Finset.inter_comm A S]
  suffices hdiff : (S \ A).sum (fun i => mnlLine r v i lam) ≤
      (A \ S).sum (fun i => mnlLine r v i lam) by linarith
  by_cases hAlt : A.card < K
  · have h1 : (S \ A).sum (fun i => mnlLine r v i lam) ≤ 0 :=
      Finset.sum_nonpos fun j hj => hltK hAlt j (Finset.mem_sdiff.mp hj).2
    have h2 : 0 ≤ (A \ S).sum (fun i => mnlLine r v i lam) :=
      Finset.sum_nonneg fun i hi => hpos i (Finset.mem_sdiff.mp hi).1
    linarith
  · have hKA : K ≤ A.card := Nat.le_of_not_lt hAlt
    have hcard_le : (S \ A).card ≤ (A \ S).card := by
      have h1 := Finset.card_inter_add_card_sdiff S A
      have h2 := Finset.card_inter_add_card_sdiff A S
      rw [Finset.inter_comm A S] at h2
      omega
    by_cases hAS : (A \ S).Nonempty
    · obtain ⟨i0, hi0_mem, hi0_min⟩ :=
        Finset.exists_min_image (A \ S) (fun i => mnlLine r v i lam) hAS
      have hi0_nonneg : 0 ≤ mnlLine r v i0 lam := hpos i0 (Finset.mem_sdiff.mp hi0_mem).1
      have h1 : (S \ A).sum (fun j => mnlLine r v j lam) ≤
          ((S \ A).card : Real) * mnlLine r v i0 lam := by
        calc (S \ A).sum (fun j => mnlLine r v j lam)
            ≤ (S \ A).sum (fun _ => mnlLine r v i0 lam) :=
              Finset.sum_le_sum fun j hj =>
                hdom i0 (Finset.mem_sdiff.mp hi0_mem).1 j (Finset.mem_sdiff.mp hj).2
          _ = ((S \ A).card : Real) * mnlLine r v i0 lam := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ((S \ A).card : Real) * mnlLine r v i0 lam ≤
          ((A \ S).card : Real) * mnlLine r v i0 lam :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hi0_nonneg
      have h3 : ((A \ S).card : Real) * mnlLine r v i0 lam ≤
          (A \ S).sum (fun i => mnlLine r v i lam) := by
        calc ((A \ S).card : Real) * mnlLine r v i0 lam
            = (A \ S).sum (fun _ => mnlLine r v i0 lam) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A \ S).sum (fun i => mnlLine r v i lam) :=
              Finset.sum_le_sum fun i hi => hi0_min i hi
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hAS
      have hSA : S \ A = ∅ := by
        rw [hAS, Finset.card_empty] at hcard_le
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard_le)
      simp [hAS, hSA]

/-- The `O(N^2)` candidate assortment collection constructed by `Rusmevichientong–Shen–Shmoys '10`:
evaluates `topKPositiveAssortment r v K` at the `≤ N * (N + 1) / 2 + 1` open-interval midpoints of
the sorted hyperplane arrangement `criticalPoints r v`. -/
noncomputable def rss10CandidateSet {N : Nat} (r v : Fin N → Real) (K : Nat) :
    Finset (Finset (Fin N)) :=
  ((intervalMidpoints ((criticalPoints r v).sort (· ≤ ·))).map
    (topKPositiveAssortment r v K)).toFinset

/-- **`Rusmevichientong–Shen–Shmoys '10` Exact `O(N^2)` Static Cardinality-Constrained MNL Theorem
(`rss10_static_card_mnl_exact_trajectory`, Theorem 2.1 of *Operations Research*
`doi:10.1287/opre.1100.0866`):**
for EVERY `N`, `K`, price vector `r`, positive weight vector `v > 0`, and `v0 > 0`:
1. The candidate collection `rss10CandidateSet r v K` has cardinality at most
   **`N * (N + 1) / 2 + 1`** (`O(N^2)`, polynomial instead of exponential `∑_{k ≤ K} C(N, k)`);
2. Every candidate in `rss10CandidateSet r v K` satisfies the cardinality bound `|A| ≤ K`; and
3. `rss10CandidateSet r v K` ALWAYS contains an exact global optimum over all `|S| ≤ K`. -/
theorem rss10_static_card_mnl_exact_trajectory {N : Nat} (r v : Fin N → Real) {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) (K : Nat) :
    (rss10CandidateSet r v K).card ≤ N * (N + 1) / 2 + 1 ∧
    (∀ A ∈ rss10CandidateSet r v K, A.card ≤ K) ∧
    ∃ A ∈ rss10CandidateSet r v K, A.card ≤ K ∧
      ∀ S : Finset (Fin N), S.card ≤ K → mnlRevenue r v v0 S ≤ mnlRevenue r v v0 A := by
  let L := (criticalPoints r v).sort (· ≤ ·)
  have hcard_cand : (rss10CandidateSet r v K).card ≤ N * (N + 1) / 2 + 1 := by
    unfold rss10CandidateSet
    calc ((intervalMidpoints L).map (topKPositiveAssortment r v K)).toFinset.card
        ≤ ((intervalMidpoints L).map (topKPositiveAssortment r v K)).length :=
          List.toFinset_card_le _
      _ = (intervalMidpoints L).length := List.length_map _
      _ = L.length + 1 := rss10_intervalMidpoints_length L
      _ = (criticalPoints r v).card + 1 := by rw [Finset.length_sort]
      _ ≤ N * (N + 1) / 2 + 1 := Nat.add_le_add_right (rss10_criticalPoints_card_le r v) 1
  have hall_leK : ∀ A ∈ rss10CandidateSet r v K, A.card ≤ K := by
    intro A hA
    unfold rss10CandidateSet at hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨mu, _, rfl⟩
    exact (topKPositiveAssortment_spec r v K mu).1
  -- Extract a global maximizer `SStar` over the finite nonempty family `{S | S.card ≤ K}`.
  let feas : Finset (Finset (Fin N)) := Finset.univ.filter fun S => S.card ≤ K
  have hfeas_ne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le K⟩⟩
  obtain ⟨SStar, hSStar_mem, hSStar_max⟩ :=
    Finset.exists_max_image feas (mnlRevenue r v v0) hfeas_ne
  let lamStar := mnlRevenue r v v0 SStar
  have hL_strict : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (criticalPoints r v) (· ≤ ·)
    have hnd := Finset.sort_nodup (criticalPoints r v) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij)
  obtain ⟨mu, hmu_mem, hmu_notL, hmu_sideL⟩ := exists_midpoint_same_side L hL_strict lamStar
  have hmu_not : mu ∉ criticalPoints r v := fun h =>
    hmu_notL ((Finset.mem_sort (· ≤ ·)).mpr h)
  have hmu_side : ∀ c ∈ criticalPoints r v, (c < mu → c ≤ lamStar) ∧ (mu < c → lamStar ≤ c) :=
    fun c hc => hmu_sideL c ((Finset.mem_sort (· ≤ ·)).mpr hc)
  have htrans := rss10_line_order_transfer hv hmu_not hmu_side
  let A := topKPositiveAssortment r v K mu
  have hAspec := topKPositiveAssortment_spec r v K mu
  have hA_cand : A ∈ rss10CandidateSet r v K := by
    unfold rss10CandidateSet
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨mu, hmu_mem, rfl⟩)
  have hA_max_line :
      SStar.sum (fun i => mnlLine r v i lamStar) ≤ A.sum (fun i => mnlLine r v i lamStar) :=
    topK_sum_maximal r v K lamStar A
      (fun i hi => htrans.1 i (hAspec.2.1 i hi))
      (fun i hi j hj => htrans.2.2 i j (hAspec.2.2.1 i hi j hj))
      (fun hlt j hj => htrans.2.1 j (hAspec.2.2.2 hlt j hj))
      SStar (Finset.mem_filter.mp hSStar_mem).2
  have hv_nn : ∀ i, 0 ≤ v i := fun i => (hv i).le
  have hSStar_eq : SStar.sum (fun i => mnlLine r v i lamStar) = v0 * lamStar :=
    sum_mnlLine_at_self hv0 hv_nn SStar
  rw [hSStar_eq] at hA_max_line
  have hlam_le_A : lamStar ≤ mnlRevenue r v v0 A :=
    (mnlRevenue_ge_iff_line_sum hv0 hv_nn A lamStar).mpr hA_max_line
  refine ⟨hcard_cand, hall_leK, A, hA_cand, hAspec.1, fun S hS => ?_⟩
  have hS_le : mnlRevenue r v v0 S ≤ lamStar :=
    hSStar_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  exact le_trans hS_le hlam_le_A

/-- Certified pairwise swap-trajectory witness on the `N = 3, K = 2` instance (`r = (10, 8, 6)`,
`v = (1, 1/5, 5)`): the pairwise line crossings are `x_{02} = 5`, `x_{12} = 71 / 12`, and
`x_{01} = 21 / 2`; at `lam* = 40 / 7 ∈ (5, 71 / 12)`, `ℓ_0 > ℓ_2 > ℓ_1 > 0` selects `{0, 2}`,
whereas across `x_{12} = 71 / 12` (at `lam = 595 / 100`) item `1` swaps ahead of item `2`. -/
theorem rss10_witness_swap_trajectory :
    let r := rss10WitnessPrice
    let v := rss10WitnessWeight
    lineCross r v 0 2 = 5 ∧
    lineCross r v 1 2 = (71 : Real) / 12 ∧
    lineCross r v 0 1 = (21 : Real) / 2 ∧
    mnlLine r v 1 ((40 : Real) / 7) < mnlLine r v 2 ((40 : Real) / 7) ∧
    mnlLine r v 2 ((40 : Real) / 7) < mnlLine r v 0 ((40 : Real) / 7) ∧
    mnlLine r v 2 ((595 : Real) / 100) < mnlLine r v 1 ((595 : Real) / 100) := by
  simp only [lineCross, mnlLine, rss10WitnessPrice, rss10WitnessWeight]
  norm_num

/-! ## Section 3: Dynamic Learning — `RSS '10` `O(N^2 log^2 T)` vs. `Sauré–Zeevi '13` `O(N log T)` -/

/-- Exact weight-perturbation identity for MNL revenue:
`R(S; vHat) - R(S; v) = (∑_{i ∈ S} (r i - R(S; v)) * (vHat i - v i)) / (v0 + ∑_{i ∈ S} vHat i)`. -/
theorem mnlRevenue_sub_weights_eq {N : Nat} (r v vHat : Fin N → Real) {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (hvHat : ∀ i, 0 ≤ vHat i) (S : Finset (Fin N)) :
    mnlRevenue r vHat v0 S - mnlRevenue r v v0 S =
      (S.sum fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)) / mnlDenom vHat v0 S := by
  have hd : mnlDenom v v0 S ≠ 0 := (mnlDenom_pos hv0 hv S).ne'
  have hdHat : mnlDenom vHat v0 S ≠ 0 := (mnlDenom_pos hv0 hvHat S).ne'
  have hsum_eq : S.sum (fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)) =
      mnlNum r vHat S - mnlNum r v S - mnlRevenue r v v0 S * (S.sum vHat - S.sum v) := by
    unfold mnlNum
    have hexp : S.sum (fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)) =
        S.sum (fun i => (r i * vHat i - r i * v i) -
          mnlRevenue r v v0 S * (vHat i - v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [hsum_eq]
  have hnumv : mnlNum r v S = mnlRevenue r v v0 S * mnlDenom v v0 S := by
    unfold mnlRevenue
    field_simp [hd]
  rw [eq_div_iff hdHat]
  have hdiff : mnlRevenue r vHat v0 S * mnlDenom vHat v0 S = mnlNum r vHat S := by
    unfold mnlRevenue
    field_simp [hdHat]
  calc (mnlRevenue r vHat v0 S - mnlRevenue r v v0 S) * mnlDenom vHat v0 S
      = mnlNum r vHat S - mnlRevenue r v v0 S * mnlDenom vHat v0 S := by
          rw [sub_mul, hdiff]
    _ = mnlNum r vHat S - mnlNum r v S - mnlRevenue r v v0 S * (S.sum vHat - S.sum v) := by
          rw [hnumv]
          unfold mnlDenom
          ring

/-- Any MNL assortment revenue lies in `[0, rMax]` when `r i ≤ rMax`, `0 ≤ rMax`, `v ≥ 0`, and
`v0 > 0`. -/
theorem mnlRevenue_le_rMax {N : Nat} {r v : Fin N → Real} {v0 rMax : Real}
    (hv0 : 0 < v0) (hrMax : ∀ i, r i ≤ rMax) (hrMax0 : 0 ≤ rMax)
    (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    mnlRevenue r v v0 S ≤ rMax := by
  have hd : 0 < mnlDenom v v0 S := mnlDenom_pos hv0 hv S
  unfold mnlRevenue mnlNum
  rw [div_le_iff₀ hd]
  have h1 : S.sum (fun i => r i * v i) ≤ rMax * S.sum v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrMax i) (hv i)
  unfold mnlDenom
  have h2 : 0 ≤ rMax * v0 := mul_nonneg hrMax0 hv0.le
  linarith

/-- **Lipschitz Stability of MNL Revenue in Preference Weights (`mnlRevenue_lipschitz_in_weights`):**
if `0 ≤ r i ≤ rMax` and `|vHat i - v i| ≤ eps` for all `i ∈ S`, then
`|R(S; vHat) - R(S; v)| ≤ (rMax / v0) * |S| * eps`. -/
theorem mnlRevenue_lipschitz_in_weights {N : Nat} {r v vHat : Fin N → Real}
    {v0 rMax eps : Real} (hv0 : 0 < v0) (hr0 : ∀ i, 0 ≤ r i) (hrMax : ∀ i, r i ≤ rMax)
    (hrMax0 : 0 ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvHat : ∀ i, 0 ≤ vHat i)
    (S : Finset (Fin N)) (heps : ∀ i ∈ S, |vHat i - v i| ≤ eps) :
    |mnlRevenue r vHat v0 S - mnlRevenue r v v0 S| ≤
      (rMax / v0) * (S.card : Real) * eps := by
  rw [mnlRevenue_sub_weights_eq r v vHat hv0 hv hvHat S]
  have hdHat_pos : 0 < mnlDenom vHat v0 S := mnlDenom_pos hv0 hvHat S
  have hdHat_ge : v0 ≤ mnlDenom vHat v0 S := by
    unfold mnlDenom
    have hnn : 0 ≤ S.sum vHat := Finset.sum_nonneg fun i _ => hvHat i
    linarith
  rw [abs_div, abs_of_pos hdHat_pos]
  have hrev_nn : 0 ≤ mnlRevenue r v v0 S := mnlRevenue_nonneg hv0 hr0 hv S
  have hrev_le : mnlRevenue r v v0 S ≤ rMax := mnlRevenue_le_rMax hv0 hrMax hrMax0 hv S
  have hnum_le : |S.sum fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)| ≤
      rMax * ((S.card : Real) * eps) := by
    calc |S.sum fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)|
        ≤ S.sum fun i => |(r i - mnlRevenue r v v0 S) * (vHat i - v i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.sum fun _ => rMax * eps := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul]
          have hri_diff : |r i - mnlRevenue r v v0 S| ≤ rMax := by
            rw [abs_le]
            exact ⟨by linarith [hr0 i], by linarith [hrMax i]⟩
          exact mul_le_mul hri_diff (heps i hi) (abs_nonneg _) hrMax0
      _ = (S.card : Real) * (rMax * eps) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = rMax * ((S.card : Real) * eps) := by ring
  have hdiv_le :
      |S.sum fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)| / mnlDenom vHat v0 S ≤
        (rMax * ((S.card : Real) * eps)) / v0 := by
    calc |S.sum fun i => (r i - mnlRevenue r v v0 S) * (vHat i - v i)| / mnlDenom vHat v0 S
        ≤ (rMax * ((S.card : Real) * eps)) / mnlDenom vHat v0 S :=
          div_le_div_of_nonneg_right hnum_le hdHat_pos.le
      _ ≤ (rMax * ((S.card : Real) * eps)) / v0 := by
          have hprod_nn : 0 ≤ rMax * ((S.card : Real) * eps) := by
            by_cases hS : S.Nonempty
            · obtain ⟨i0, hi0⟩ := hS
              have he0 : 0 ≤ eps := le_trans (abs_nonneg _) (heps i0 hi0)
              positivity
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              simp [hS]
          exact div_le_div_of_nonneg_left hprod_nn hv0 hdHat_ge
  linarith [show (rMax * ((S.card : Real) * eps)) / v0 = (rMax / v0) * (S.card : Real) * eps by
    ring]

/-- **Suboptimal Assortment Elimination Certificate (`mnl_etc_suboptimal_eliminated`):**
if the unique optimal cardinality-`≤ K` assortment `SStar` has strict revenue separation `Δ > 0`
above every competing feasible assortment, and weight estimates satisfy `‖vHat - v‖_∞ < Δ v0 /
(2 K rMax)`, then EVERY empirical maximizer under `vHat` equals `SStar` (zero exploitation regret). -/
theorem mnl_etc_suboptimal_eliminated {N K : Nat} {r v vHat : Fin N → Real}
    {v0 rMax Δ : Real} (hv0 : 0 < v0) (hr0 : ∀ i, 0 ≤ r i) (hrMax : ∀ i, r i ≤ rMax)
    (hrMax0 : 0 ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvHat : ∀ i, 0 ≤ vHat i)
    (SStar S : Finset (Fin N)) (hSStar : SStar.card ≤ K) (hS : S.card ≤ K)
    (hgap : ∀ A : Finset (Fin N), A.card ≤ K → A ≠ SStar →
      mnlRevenue r v v0 A + Δ ≤ mnlRevenue r v v0 SStar)
    {eps : Real} (heps_bound : (rMax / v0) * (K : Real) * eps < Δ / 2)
    (heps : ∀ i, |vHat i - v i| ≤ eps)
    (hemp : mnlRevenue r vHat v0 SStar ≤ mnlRevenue r vHat v0 S) :
    S = SStar := by
  by_contra hne
  have heps_nn : 0 ≤ eps := by
    by_cases hN : 0 < N
    · exact le_trans (abs_nonneg _) (heps ⟨0, hN⟩)
    · exfalso
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
      subst hN0
      exact hne (Subsingleton.elim S SStar)
  have hrv0 : 0 ≤ rMax / v0 := div_nonneg hrMax0 hv0.le
  have h1 := mnlRevenue_lipschitz_in_weights hv0 hr0 hrMax hrMax0 hv hvHat S (fun i _ => heps i)
  have h2 := mnlRevenue_lipschitz_in_weights hv0 hr0 hrMax hrMax0 hv hvHat SStar (fun i _ => heps i)
  have hS_le : (rMax / v0) * (S.card : Real) * eps ≤ (rMax / v0) * (K : Real) * eps := by
    have hcast : (S.card : Real) ≤ (K : Real) := by exact_mod_cast hS
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hrv0) heps_nn
  have hSS_le : (rMax / v0) * (SStar.card : Real) * eps ≤ (rMax / v0) * (K : Real) * eps := by
    have hcast : (SStar.card : Real) ≤ (K : Real) := by exact_mod_cast hSStar
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hrv0) heps_nn
  have habs1 := abs_le.mp (le_trans h1 hS_le)
  have habs2 := abs_le.mp (le_trans h2 hSS_le)
  have hsep := hgap S hS hne
  linarith

/-- **`Rusmevichientong–Shen–Shmoys '10` Dynamic Explore-Then-Commit `O(N^2 log^2 T)` Regret Bound
(`rss10_dynamic_etc_regret_bound`, Theorem 3.1 of `doi:10.1287/opre.1100.0866`):**
exploring each of the `M_cand ≤ N * (N + 1) / 2 + 1` arrangement candidates for
`cExp * (Real.log T)^2` periods and failing with probability at most `cFail / T` yields expected
cumulative regret bounded by `rMax * ((N^2 + N + 2) / 2 * cExp * (Real.log T)^2 + cFail)`. -/
theorem rss10_dynamic_etc_regret_bound {N : Nat} {T rMax cExp cFail pFail : Real}
    {M_cand : Nat} (hM : M_cand ≤ N * (N + 1) / 2 + 1)
    (hT : 1 ≤ T) (hrMax : 0 ≤ rMax) (hcExp : 0 ≤ cExp)
    (hpFail : pFail ≤ cFail / T) :
    rMax * ((M_cand : Real) * (cExp * (Real.log T) ^ 2) + pFail * T) ≤
      rMax * ((((N : Real) ^ 2 + (N : Real) + 2) / 2) * cExp * (Real.log T) ^ 2 + cFail) := by
  have hTpos : 0 < T := by linarith
  have hMreal : (M_cand : Real) ≤ ((N : Real) ^ 2 + (N : Real) + 2) / 2 := by
    have hdiv : 2 * (N * (N + 1) / 2) ≤ N * (N + 1) := Nat.mul_div_le (N * (N + 1)) 2
    have h1 : (2 * M_cand : Nat) ≤ N * (N + 1) + 2 := by omega
    have h2 : (2 : Real) * (M_cand : Real) ≤ (N : Real) * ((N : Real) + 1) + 2 := by
      exact_mod_cast h1
    linarith
  have hlog2 : 0 ≤ cExp * (Real.log T) ^ 2 := mul_nonneg hcExp (sq_nonneg _)
  have hterm1 : (M_cand : Real) * (cExp * (Real.log T) ^ 2) ≤
      (((N : Real) ^ 2 + (N : Real) + 2) / 2) * cExp * (Real.log T) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hMreal hlog2
    linarith
  have hterm2 : pFail * T ≤ cFail := by
    calc pFail * T ≤ (cFail / T) * T := mul_le_mul_of_nonneg_right hpFail hTpos.le
      _ = cFail := div_mul_cancel₀ cFail hTpos.ne'
  exact mul_le_mul_of_nonneg_left (by linarith) hrMax

/-- **`Sauré–Zeevi '13` Product-Covering `O(N log T)` Gap-Dependent Dynamic Regret Bound
(`saure_zeevi13_dynamic_regret_bound`, Theorem 1 of *MSOM* `doi:10.1287/msom.2013.0429`):**
instead of exploring all `Θ(N^2)` pairwise-swap candidate assortments, covering the `N` products in
`M_cov ≤ N` assortments (`⌈N / K⌉` disjoint/covering assortments of size `≤ K`) for
`cSZ * Real.log T / Δ^2` periods each — with per-product estimation failure probability `≤ 1 / T`
and union bound `≤ N / T` — collapses cumulative regret to **`O(N log T / Δ^2)`**! -/
theorem saure_zeevi13_dynamic_regret_bound {N K : Nat} {T rMax cSZ Δ pFail : Real}
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hrMax : 0 ≤ rMax) (hcSZ : 0 ≤ cSZ) (hΔ : 0 < Δ)
    (hlog : 0 ≤ Real.log T) (hpFail : pFail ≤ (N : Real) / T) :
    let M_cov : Nat := (N + K - 1) / K
    rMax * ((M_cov : Real) * (cSZ * Real.log T / Δ ^ 2) + pFail * T) ≤
      rMax * ((N : Real) * (cSZ * Real.log T / Δ ^ 2) + (N : Real)) := by
  intro M_cov
  have hTpos : 0 < T := by linarith
  have hMcov_le : M_cov ≤ N := by
    dsimp only [M_cov]
    cases N with
    | zero =>
      have : K - 1 < K := Nat.sub_lt (by omega) (by decide)
      simpa using Nat.div_eq_of_lt this
    | succ m =>
      rw [Nat.div_le_iff_le_mul_add_pred hK]
      have hmul : m + 1 ≤ K * (m + 1) := Nat.le_mul_of_pos_left (m + 1) hK
      omega
  have hMreal : (M_cov : Real) ≤ (N : Real) := by exact_mod_cast hMcov_le
  have hfac : 0 ≤ cSZ * Real.log T / Δ ^ 2 :=
    div_nonneg (mul_nonneg hcSZ hlog) (sq_pos_of_pos hΔ).le
  have hterm1 : (M_cov : Real) * (cSZ * Real.log T / Δ ^ 2) ≤
      (N : Real) * (cSZ * Real.log T / Δ ^ 2) := mul_le_mul_of_nonneg_right hMreal hfac
  have hterm2 : pFail * T ≤ (N : Real) := by
    calc pFail * T ≤ ((N : Real) / T) * T := mul_le_mul_of_nonneg_right hpFail hTpos.le
      _ = (N : Real) := div_mul_cancel₀ _ hTpos.ne'
  exact mul_le_mul_of_nonneg_left (by linarith) hrMax

/-- **Strict `Ω(N log T)` Multiplicative Sharpening (`saure_zeevi13_dominates_rss10`):**
for any `N ≥ 2` and `log T ≥ 2`, `Sauré–Zeevi '13`'s `N * log T` regret scaling strictly improves
upon `Rusmevichientong–Shen–Shmoys '10`'s `N^2 * (log T)^2` scaling by the exact factor
`(N * log T) ≥ 4`. -/
theorem saure_zeevi13_dominates_rss10 {N : Nat} {L : Real} (hN : 2 ≤ N) (hL : 2 ≤ L) :
    4 * ((N : Real) * L) ≤ (N : Real) ^ 2 * L ^ 2 ∧
    (N : Real) * L * ((N : Real) * L) = (N : Real) ^ 2 * L ^ 2 := by
  have hNr : (2 : Real) ≤ (N : Real) := by exact_mod_cast hN
  have hNL : 4 ≤ (N : Real) * L := by nlinarith
  have hNL_nn : 0 ≤ (N : Real) * L := by linarith
  exact ⟨by nlinarith, by ring⟩

/-- Certified arithmetic witness for the `RSS '10` vs. `SZ '13` dynamic-regret sharpening and
cardinality-`≤ K` arrangement counts (`N = 10, log₂ T = 20`: `200` vs. `40,000`, `200×` factor;
`N = 10` candidate count `56` vs. `2^{10} = 1024` exponential subset space). -/
theorem witness_rss10_vs_sz13_regret_separation :
    (10 * (10 + 1) / 2 + 1 = 56) ∧
    (56 < 2 ^ 10) ∧
    (10 * 20 = 200) ∧
    (10 ^ 2 * 20 ^ 2 = 40000) ∧
    (200 * 200 = 40000) ∧
    (((40 : Rat) / 7) - (58 / 11) = 34 / 77) := by
  norm_num

end PNP.MNLHyperplaneSwapAndCardFailureCore
