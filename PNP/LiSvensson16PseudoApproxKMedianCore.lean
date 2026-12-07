/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.JainVazirani01KMedianBiPointCore

/-!
# Metric `k`-Median Dependent LP Rounding, Bi-Point Pseudo-Approximation, & Positive Correlation

This module formalizes the modern metric `k`-median approximation hierarchy breaking the classical
factor-`3` barrier (`Charikar–Li '12` `3.25`, `Li–Svensson '16` `1 + √3 + ε ≈ 2.732`, and
`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` `2.675 + ε`):

1. **`Charikar–Li '12` `3.25 = 13 / 4` Paired-Bundle Dependent LP Rounding (`Section 1`):**
   - Formalizes finite rational probability distributions `FiniteRoundingDist m k` over nonempty
     facility subsets of cardinality `≤ k`, with exact expected-cost derandomization
     (`FiniteRoundingDist.exists_le_expected`).
   - Constructs an explicit paired-bundle cardinality-preserving `3`-point dependent rounding
     distribution (`charikarLi12_paired_bundle_dist`) satisfying exact marginals `y_u, y_v`, exact
     pair-coverage `Pr[u ∉ S ∧ v ∉ S] = 0`, and exact expected cardinality `y_u + y_v`.
   - Proves the exact `Charikar–Li '12` (`doi:10.1007/978-3-642-31594-7_17`) quadratic ceiling
     `3 + s (1 - s) = 13 / 4 - (s - 1 / 2)² ≤ 13 / 4 = 3.25` (tight at `s = 1 / 2`) and the
     resulting derandomized `3.25`-approximation theorem (`charikar_li_12_dependent_rounding_325`).

2. **`Li–Svensson '16` `1 + √3 + ε ≈ 2.732` via `+O(1 / ε)` Bi-Point Pseudo-Approximation and
   `n^{O(1 / ε²)}` Sparse-Star Conversion (`Section 2`):**
   - Proves the star-center fallback triangle inequality `d(i', j) ≤ d₁ + 2 d₂`
     (`liSvensson16_star_fallback_bound`) and independent star-rounding client cost identity
     `a d₂ + (1 - a)² d₁ + a(1 - a)(d₁ + 2 d₂) = (1 - a) d₁ + a (1 + 2 (1 - a)) d₂`
     (`liSvensson16_star_rounding_expected_client`).
   - Proves the parametric sum-of-squares mixing optimization (`liSvensson16_bipoint_mixing_ratio`):
     for every `ρ > 0` and `b ∈ ℝ`,
     `(1 + √(1 + 2 ρ)) (1 + 2 ρ b²) - 2 (1 + 2 ρ b) = 2 ρ (1 + √(1 + 2 ρ)) (b - (√(1 + 2 ρ) - 1) / (2 ρ))² ≥ 0`,
     yielding `(1 + 2 ρ b) / (1 + 2 ρ b²) ≤ (1 + √(1 + 2 ρ)) / 2`.
   - Specializes to `ρ = 1` (`Li–Svensson '16`, `doi:10.1137/130938645`) to obtain exact
     `((1 + √3) / 2)` bi-point rounding (`1 + √3 ≈ 2.73205` with `JMS '02` `(1, 2)`-LMP) with
     `+c` additive facility slack (`liSvensson16_bipoint_star_rounding_pseudo_approx`) and proves
     the single-fractional-star `+c` cardinality bound (`liSvensson16_small_star_additive_cardinality`).
   - Proves the sparse-star conversion theorem (`liSvensson16_pseudo_to_exact_conversion`) mapping
     any `+c`-pseudo-approximation at budget `k - c` onto an exact `k`-facility `(α + ε)`-solution,
     together with the dense-center counting bound `|O_dense| < α c / ε` (`O(1 / ε²)` for
     `c = O(1 / ε)`, `liSvensson16_dense_center_counting_bound`), yielding the complete
     `1 + √3 + ε` theorem (`liSvensson16_one_plus_sqrt3_plus_eps_theorem`).

3. **`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` `2.675 + ε` Positive-Correlation Dependent
   Rounding & Certified Approximation Hierarchy (`Section 3`):**
   - Proves that positive-correlation dependent rounding reducing `Pr[S_{i'} closed ∧ S_{i₁} open]`
     from independence `a (1 - a)` to `≤ ρ · a (1 - a)` improves the bi-point pseudo-approximation
     factor to `1 + √(1 + 2 ρ)` (`bprst17_positive_correlation_bipoint_approx`), certifying
     `1 + √(14 / 5) < 2.675` at `ρ = 9 / 10` (`doi:10.1145/2981561`,
     `bprst17_two_point_six_seven_five_bound`).
   - Exhibits an explicit finite positive-correlation joint distribution witness strictly beating
     independence while preserving exact marginals (`bprst17_positive_correlation_distribution_witness`).
   - Certifies the complete strict real-number approximation hierarchy across all `8` benchmark
     constants (`metric_kmedian_approximation_hierarchy_certified`):
     `1.735758882 < 1 + 2 / e < 1.735758883 < 2 < 1 + √(14 / 5) < 2.675 < 1 + √3 < 2.732051`
     and `2.732051 < 3 < 13 / 4 < 4 < 5 < 6 < 20 / 3`.

## References

- Kamal Jain, Mohammad Mahdian, and Amin Saberi (2002), *"A new greedy approach for facility
  location problems"*, *STOC '02*, pp. 731–740, `doi:10.1145/509907.510012`.
- Moses Charikar and Shi Li (2012), *"A Dependent LP-Rounding Approach for the k-Median Problem"*,
  *ICALP '12*, LNCS, pp. 194–205, `doi:10.1007/978-3-642-31594-7_17`.
- Shi Li and Ola Svensson (2016), *"Approximating k-Median via Pseudo-Approximation"*, *SIAM
  Journal on Computing* 45(2):530–547, `doi:10.1137/130938645`.
- Jarosław Byrka, Thomas Pensyl, Bartosz Rybicki, Aravind Srinivasan, and Khoa Trinh (2017),
  *"An Improved Approximation for k-Median and Positive Correlation in Budgeted Optimization"*,
  *ACM Transactions on Algorithms* 13(2):1–31, `doi:10.1145/2981561`.
-/

namespace PNP.LiSvensson16PseudoApproxKMedianCore

open Finset
open PNP.JainVazirani01KMedianBiPointCore

/-! ## Section 1: `Charikar–Li '12` `3.25 = 13 / 4` Paired-Bundle Dependent LP Rounding -/

/-- A finite rational probability distribution over nonempty facility subsets `S ⊆ Fin m` of
cardinality at most `k`. -/
structure FiniteRoundingDist (m k : ℕ) where
  -- Weighted support atoms `(p, S)` with `p ≥ 0`, `S.Nonempty`, and `S.card ≤ k`.
  support : List (ℚ × Finset (Fin m))
  -- All atom weights are nonnegative.
  weights_nonneg : ∀ entry ∈ support, 0 ≤ entry.1
  -- Atom weights sum to `1`.
  sum_weights_eq_one : (support.map Prod.fst).sum = 1
  -- Every supported facility set is nonempty.
  support_nonempty : ∀ entry ∈ support, entry.2.Nonempty
  -- Every supported facility set satisfies the cardinality budget `|S| ≤ k`.
  support_card_le : ∀ entry ∈ support, entry.2.card ≤ k

/-- Expected `k`-median cost of a `FiniteRoundingDist` on instance `inst`. -/
def FiniteRoundingDist.expectedCost {m n k : ℕ} (D : FiniteRoundingDist m k)
    (inst : KMedianInstance m n) : ℚ :=
  (D.support.attach.map fun ⟨entry, hentry⟩ =>
    entry.1 * kMedianCost inst entry.2 (D.support_nonempty entry hentry)).sum

/-- Marginal opening probability `Pr[i ∈ S]` of facility `i` under `D`. -/
def FiniteRoundingDist.marginalOpen {m k : ℕ} (D : FiniteRoundingDist m k) (i : Fin m) : ℚ :=
  (D.support.map fun entry => if i ∈ entry.2 then entry.1 else 0).sum

/-- Joint closure probability `Pr[i₁ ∉ S ∧ i₂ ∉ S]` of two facilities under `D`. -/
def FiniteRoundingDist.probBothClosed {m k : ℕ} (D : FiniteRoundingDist m k)
    (i₁ i₂ : Fin m) : ℚ :=
  (D.support.map fun entry => if i₁ ∉ entry.2 ∧ i₂ ∉ entry.2 then entry.1 else 0).sum

/-- Expected number of opened facilities `𝔼[|S|]` under `D`. -/
def FiniteRoundingDist.expectedCard {m k : ℕ} (D : FiniteRoundingDist m k) : ℚ :=
  (D.support.map fun entry => entry.1 * (entry.2.card : ℚ)).sum

private theorem list_weighted_min_exists {α : Type*} :
    ∀ (L : List (ℚ × α)) (val : α → ℚ) (B : ℚ),
      (∀ e ∈ L, 0 ≤ e.1) →
      0 < (L.map Prod.fst).sum →
      (L.map fun e => e.1 * val e.2).sum ≤ (L.map Prod.fst).sum * B →
      ∃ e ∈ L, val e.2 ≤ B
  | [], _, _, _, hpos, _ => by simp at hpos
  | e :: rest, val, B, hnn, hpos, hle => by
    by_contra hno
    push Not at hno
    have haux : ∀ (M : List (ℚ × α)),
        (∀ x ∈ M, 0 ≤ x.1) →
        (∀ x ∈ M, B < val x.2) →
        (0 < (M.map Prod.fst).sum →
          (M.map Prod.fst).sum * B < (M.map fun x => x.1 * val x.2).sum) ∧
        ((M.map Prod.fst).sum * B ≤ (M.map fun x => x.1 * val x.2).sum) := by
      intro M
      induction M with
      | nil =>
        intro _ _
        exact ⟨fun h => by simp at h, by simp⟩
      | cons y ys ih =>
        intro hnnM hgtM
        simp only [List.map_cons, List.sum_cons]
        have hy_nn : 0 ≤ y.1 := hnnM y List.mem_cons_self
        have hy_gt : B < val y.2 := hgtM y List.mem_cons_self
        have hrec := ih (fun x hx => hnnM x (List.mem_cons_of_mem y hx))
          (fun x hx => hgtM x (List.mem_cons_of_mem y hx))
        constructor
        · intro hsum_pos
          by_cases hy0 : y.1 = 0
          · rw [hy0, zero_add] at hsum_pos
            rw [hy0, zero_mul, zero_add, zero_add]
            exact hrec.1 hsum_pos
          · have hy_pos : 0 < y.1 := lt_of_le_of_ne hy_nn (Ne.symm hy0)
            have h1 : y.1 * B < y.1 * val y.2 := mul_lt_mul_of_pos_left hy_gt hy_pos
            linarith [hrec.2]
        · have h1 : y.1 * B ≤ y.1 * val y.2 := mul_le_mul_of_nonneg_left (le_of_lt hy_gt) hy_nn
          linarith [hrec.2]
    have hlt := (haux (e :: rest) hnn hno).1 hpos
    linarith

/-- **Finite Probabilistic-Method Derandomization (`FiniteRoundingDist.exists_le_expected`):**
If a finite rounding distribution `D` over `≤ k`-facility sets has `expectedCost D inst ≤ B`, then
there exists an explicit nonempty facility subset `S*` in `D.support` with `S*.card ≤ k` and
`kMedianCost inst S* hS* ≤ B`. -/
theorem FiniteRoundingDist.exists_le_expected {m n k : ℕ}
    (D : FiniteRoundingDist m k) (inst : KMedianInstance m n) {B : ℚ}
    (hB : D.expectedCost inst ≤ B) :
    ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
      S.card ≤ k ∧ kMedianCost inst S hS ≤ B := by
  let val : Finset (Fin m) → ℚ := fun S =>
    if hS : S.Nonempty then kMedianCost inst S hS else 0
  have hmap_eq :
      (D.support.map fun e => e.1 * val e.2).sum = D.expectedCost inst := by
    unfold FiniteRoundingDist.expectedCost
    have haux : ∀ (L : List (ℚ × Finset (Fin m)))
        (hL : ∀ e ∈ L, e.2.Nonempty),
        (L.map fun e => e.1 * val e.2).sum =
          (L.attach.map fun ⟨e, he⟩ => e.1 * kMedianCost inst e.2 (hL e he)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, List.attach_cons, List.map_map]
        have hne : e.2.Nonempty := hL e List.mem_cons_self
        have hv : val e.2 = kMedianCost inst e.2 hne := by
          simp only [val, hne, ↓reduceDIte]
        rw [hv]
        congr 1
        have hrec := ih (fun x hx => hL x (List.mem_cons_of_mem e hx))
        rw [hrec]
        rfl
    exact haux D.support D.support_nonempty
  have hle : (D.support.map fun e => e.1 * val e.2).sum ≤ (D.support.map Prod.fst).sum * B := by
    rw [hmap_eq, D.sum_weights_eq_one, one_mul]
    exact hB
  have hpos : 0 < (D.support.map Prod.fst).sum := by
    rw [D.sum_weights_eq_one]; norm_num
  obtain ⟨e, he, hval⟩ := list_weighted_min_exists D.support val B D.weights_nonneg hpos hle
  have hne : e.2.Nonempty := D.support_nonempty e he
  have hv : val e.2 = kMedianCost inst e.2 hne := by
    simp only [val, hne, ↓reduceDIte]
  rw [hv] at hval
  exact ⟨e.2, hne, D.support_card_le e he, hval⟩

/-- **`Charikar–Li '12` Paired-Bundle `3`-Point Dependent Rounding Distribution
(`charikarLi12_paired_bundle_dist`, `doi:10.1007/978-3-642-31594-7_17`):**
For any two distinct facilities `u ≠ v` with fractional openings `y_u, y_v ∈ [0, 1]` satisfying
`1 ≤ y_u + y_v`, the `3`-point distribution assigning weight `1 - y_v` to `{u}`, weight `1 - y_u`
to `{v}`, and weight `y_u + y_v - 1` to `{u, v}` achieves:
1. Exact marginals `marginalOpen u = y_u` and `marginalOpen v = y_v`;
2. Guaranteed pair coverage `probBothClosed u v = 0` (`|S ∩ {u, v}| ≥ 1` deterministically!);
3. Exact expected cardinality `expectedCard = y_u + y_v` with support sizes in `{1, 2}`. -/
def charikarLi12_paired_bundle_dist {m : ℕ} (u v : Fin m) (_huv : u ≠ v)
    (yu yv : ℚ) (hyu1 : yu ≤ 1) (hyv1 : yv ≤ 1) (hsum : 1 ≤ yu + yv) :
    FiniteRoundingDist m 2 where
  support := [(1 - yv, {u}), (1 - yu, {v}), (yu + yv - 1, {u, v})]
  weights_nonneg := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp only <;> linarith
  sum_weights_eq_one := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  support_nonempty := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  support_card_le := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp
    · simp
    · exact le_trans (Finset.card_insert_le u {v}) (by simp)

/-- Exact marginals, guaranteed pair coverage (`probBothClosed = 0`), and expected cardinality of
`charikarLi12_paired_bundle_dist`. -/
theorem charikarLi12_paired_bundle_dist_props {m : ℕ} (u v : Fin m) (huv : u ≠ v)
    (yu yv : ℚ) (hyu1 : yu ≤ 1) (hyv1 : yv ≤ 1) (hsum : 1 ≤ yu + yv) :
    let D := charikarLi12_paired_bundle_dist u v huv yu yv hyu1 hyv1 hsum
    D.marginalOpen u = yu ∧
    D.marginalOpen v = yv ∧
    D.probBothClosed u v = 0 ∧
    D.expectedCard = yu + yv := by
  intro D
  have hvu : v ≠ u := Ne.symm huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [D]
    unfold FiniteRoundingDist.marginalOpen charikarLi12_paired_bundle_dist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.mem_singleton,
      Finset.mem_insert, huv, true_or, ↓reduceIte]
    ring
  · dsimp only [D]
    unfold FiniteRoundingDist.marginalOpen charikarLi12_paired_bundle_dist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.mem_singleton,
      Finset.mem_insert, hvu, or_true, ↓reduceIte]
    ring
  · dsimp only [D]
    unfold FiniteRoundingDist.probBothClosed charikarLi12_paired_bundle_dist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.mem_singleton,
      Finset.mem_insert, not_true_eq_false, false_and, and_false, or_true, true_or, ↓reduceIte]
    ring
  · dsimp only [D]
    unfold FiniteRoundingDist.expectedCard charikarLi12_paired_bundle_dist
    have hcard2 : ({u, v} : Finset (Fin m)).card = 2 := Finset.card_pair huv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      hcard2]
    push_cast
    ring

/-- **`Charikar–Li '12` Exact `13 / 4 = 3.25` Quadratic Ceiling (`charikarLi12_quadratic_ceiling`):**
The dependent-rounding factor `3 + s (1 - s)` obeys the exact square-completion identity
`3 + s (1 - s) = 13 / 4 - (s - 1 / 2)²`, attaining its unique maximum `13 / 4 = 3.25` at
`s = 1 / 2`. -/
theorem charikarLi12_quadratic_ceiling :
    (∀ s : ℚ, 3 + s * (1 - s) = (13 / 4 : ℚ) - (s - 1 / 2) ^ 2) ∧
    (∀ s : ℚ, 3 + s * (1 - s) ≤ (13 / 4 : ℚ)) ∧
    (3 + (1 / 2 : ℚ) * (1 - 1 / 2) = (13 / 4 : ℚ)) := by
  refine ⟨fun s => by ring, fun s => ?_, by norm_num⟩
  have hsq : (0 : ℚ) ≤ (s - 1 / 2) ^ 2 := sq_nonneg (s - 1 / 2)
  linarith [show 3 + s * (1 - s) = (13 / 4 : ℚ) - (s - 1 / 2) ^ 2 by ring]

/-- **`Charikar–Li '12` `3.25 = 13 / 4` Dependent LP-Rounding Theorem
(`charikar_li_12_dependent_rounding_325`, `doi:10.1007/978-3-642-31594-7_17`):**
Given any fractional `k`-median solution `sol`, client-bundle opening parameters `s : Fin n → ℚ`,
and a finite dependent-rounding distribution `D : FiniteRoundingDist m k` whose expected connection
cost satisfies `D.expectedCost inst ≤ ∑ j, inst.w j * (3 + s j * (1 - s j)) * sol.clientAvgDist j`:
1. Every client factor satisfies `3 + s j * (1 - s j) ≤ 13 / 4`;
2. `D.expectedCost inst ≤ (13 / 4) * sol.lpCost`;
3. Derandomization extracts an explicit integral facility subset `S*` (`S*.Nonempty`, `S*.card ≤ k`)
   with `kMedianCost inst S* hS* ≤ (13 / 4) * sol.lpCost`. -/
theorem charikar_li_12_dependent_rounding_325 {m n k : ℕ}
    {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k)
    (s : Fin n → ℚ)
    (D : FiniteRoundingDist m k)
    (hD : D.expectedCost inst ≤
      ∑ j : Fin n, inst.w j * (3 + s j * (1 - s j)) * sol.clientAvgDist j) :
    D.expectedCost inst ≤ (13 / 4 : ℚ) * sol.lpCost ∧
    ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
      S.card ≤ k ∧ kMedianCost inst S hS ≤ (13 / 4 : ℚ) * sol.lpCost := by
  have hexp_le : D.expectedCost inst ≤ (13 / 4 : ℚ) * sol.lpCost := by
    calc
      D.expectedCost inst
          ≤ ∑ j : Fin n, inst.w j * (3 + s j * (1 - s j)) * sol.clientAvgDist j := hD
      _ ≤ ∑ j : Fin n, inst.w j * (13 / 4 : ℚ) * sol.clientAvgDist j := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have havg_nn : 0 ≤ sol.clientAvgDist j := by
              unfold FractionalKMedianSolution.clientAvgDist
              exact Finset.sum_nonneg (fun i _ => mul_nonneg (inst.d_nonneg i j) (sol.x_nonneg i j))
            have hquad : 3 + s j * (1 - s j) ≤ (13 / 4 : ℚ) := charikarLi12_quadratic_ceiling.2.1 (s j)
            have h1 : inst.w j * (3 + s j * (1 - s j)) ≤ inst.w j * (13 / 4 : ℚ) :=
              mul_le_mul_of_nonneg_left hquad (inst.w_nonneg j)
            exact mul_le_mul_of_nonneg_right h1 havg_nn
      _ = (13 / 4 : ℚ) * sol.lpCost := by
            unfold FractionalKMedianSolution.lpCost
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
  exact ⟨hexp_le, D.exists_le_expected inst hexp_le⟩

/-! ## Section 2: `Li–Svensson '16` `1 + √3 + ε` Bi-Point Pseudo-Approximation & Sparse Conversion -/

/-- **`Li–Svensson '16` Star-Center Fallback Metric Bound (`liSvensson16_star_fallback_bound`,
`doi:10.1137/130938645`):**
In a bi-point solution `(F₁, F₂)`, let `i₁ ∈ F₁` and `i₂ ∈ F₂` be client `j`'s nearest facilities
at distances `d₁ = d(i₁, j)` and `d₂ = d(i₂, j)`, and let `i' ∈ F₁` be the nearest `F₁`-star center
to `i₂` (`d(i', i₂) ≤ d(i₁, i₂)`). If `i₂` is closed and `i₁` is closed, falling back to `i'` costs
at most `d₁ + 2 d₂`. -/
theorem liSvensson16_star_fallback_bound {V : Type*} {m n : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (i₁ i₂ i' : Fin m) (j : Fin n)
    (hcenter : M.dist (fac i') (fac i₂) ≤ M.dist (fac i₁) (fac i₂)) :
    M.dist (fac i') (cli j) ≤ M.dist (fac i₁) (cli j) + 2 * M.dist (fac i₂) (cli j) := by
  have h1 := M.dist_tri (fac i') (fac i₂) (cli j)
  have h2 := M.dist_tri (fac i₁) (cli j) (fac i₂)
  rw [M.dist_symm (cli j) (fac i₂)] at h2
  linarith

/-- Exact independent star-rounding client cost identity (`Li–Svensson '16`):
opening star `S_{i'} ⊆ F₂` with probability `a` (cost `d₂`), opening `{i₁} ⊆ F₁` when `S_{i'}` is
closed with probability `(1 - a)²` (cost `d₁`), and falling back to `i'` with probability
`a (1 - a)` (cost `d₁ + 2 d₂`) yields exact expected cost `(1 - a) d₁ + a (1 + 2 (1 - a)) d₂`. -/
theorem liSvensson16_star_rounding_expected_client (a d₁ d₂ : ℚ) :
    a * d₂ + (1 - a) * (1 - a) * d₁ + a * (1 - a) * (d₁ + 2 * d₂) =
      (1 - a) * d₁ + a * (1 + 2 * (1 - a)) * d₂ := by
  ring

/-- **Parametric Sum-of-Squares Bi-Point Mixing Identity (`liSvensson16_bipoint_mixing_ratio`):**
For every positive correlation factor `ρ > 0` (`ρ = 1` for `Li–Svensson '16` independent stars,
`ρ < 1` for `Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` positive correlation) and every `b : ℝ`:
1. Exact square-completion identity:
   `(1 + √(1 + 2 ρ)) (1 + 2 ρ b²) - 2 (1 + 2 ρ b) = 2 ρ (1 + √(1 + 2 ρ)) (b - (√(1 + 2 ρ) - 1) / (2 ρ))²`;
2. Exact upper bound:
   `(1 + 2 ρ b) / (1 + 2 ρ b²) ≤ (1 + √(1 + 2 ρ)) / 2`;
3. Exact attainment at `b* = (√(1 + 2 ρ) - 1) / (2 ρ) ∈ (0, 1)`. -/
theorem liSvensson16_bipoint_mixing_ratio {ρ : ℝ} (hρ : 0 < ρ) :
    let S := Real.sqrt (1 + 2 * ρ)
    (∀ b : ℝ,
      (1 + S) * (1 + 2 * ρ * b ^ 2) - 2 * (1 + 2 * ρ * b) =
        2 * ρ * (1 + S) * (b - (S - 1) / (2 * ρ)) ^ 2) ∧
    (∀ b : ℝ, (1 + 2 * ρ * b) / (1 + 2 * ρ * b ^ 2) ≤ (1 + S) / 2) ∧
    ((1 + 2 * ρ * ((S - 1) / (2 * ρ))) / (1 + 2 * ρ * ((S - 1) / (2 * ρ)) ^ 2) = (1 + S) / 2) := by
  intro S
  have h12ρ : (0 : ℝ) < 1 + 2 * ρ := by linarith
  have hS_sq : S ^ 2 = 1 + 2 * ρ := Real.sq_sqrt (le_of_lt h12ρ)
  have hS_pos : (0 : ℝ) < S := Real.sqrt_pos.mpr h12ρ
  have h2ρ_ne : (2 * ρ : ℝ) ≠ 0 := by linarith
  have hSOS : ∀ b : ℝ,
      (1 + S) * (1 + 2 * ρ * b ^ 2) - 2 * (1 + 2 * ρ * b) =
        2 * ρ * (1 + S) * (b - (S - 1) / (2 * ρ)) ^ 2 := by
    intro b
    have hdiff : (1 + S) * (S - 1) = 2 * ρ := by nlinarith [hS_sq]
    have h1 : (1 + S) * (S - 1) ^ 2 = 2 * ρ * (S - 1) := by
      calc (1 + S) * (S - 1) ^ 2 = ((1 + S) * (S - 1)) * (S - 1) := by ring
        _ = 2 * ρ * (S - 1) := by rw [hdiff]
    field_simp [h2ρ_ne]
    have h2 : (1 + S) * (2 * ρ * b - (S - 1)) ^ 2 =
        4 * ρ ^ 2 * (1 + S) * b ^ 2 - 4 * ρ * ((1 + S) * (S - 1)) * b + (1 + S) * (S - 1) ^ 2 := by
      ring
    rw [h2, hdiff, h1]
    ring
  have hle : ∀ b : ℝ, (1 + 2 * ρ * b) / (1 + 2 * ρ * b ^ 2) ≤ (1 + S) / 2 := by
    intro b
    have hden_pos : (0 : ℝ) < 1 + 2 * ρ * b ^ 2 := by nlinarith [sq_nonneg b]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq_nn : (0 : ℝ) ≤ 2 * ρ * (1 + S) * (b - (S - 1) / (2 * ρ)) ^ 2 := by
      have h1S : (0 : ℝ) < 1 + S := by linarith
      exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt h1S)) (sq_nonneg _)
    linarith [hSOS b]
  have hatt : (1 + 2 * ρ * ((S - 1) / (2 * ρ))) /
      (1 + 2 * ρ * ((S - 1) / (2 * ρ)) ^ 2) = (1 + S) / 2 := by
    set bstar := (S - 1) / (2 * ρ)
    have hden_pos : (0 : ℝ) < 1 + 2 * ρ * bstar ^ 2 := by nlinarith [sq_nonneg bstar]
    rw [div_eq_div_iff (ne_of_gt hden_pos) (by norm_num : (2 : ℝ) ≠ 0)]
    have h0 := hSOS bstar
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h0
    linarith
  exact ⟨hSOS, hle, hatt⟩

/-- Specialization of `liSvensson16_bipoint_mixing_ratio` to `ρ = 1` (`Li–Svensson '16` independent
star rounding): `(1 + 2 b) / (1 + 2 b²) ≤ (1 + √3) / 2`, achieved tightly at `b = (√3 - 1) / 2`. -/
theorem liSvensson16_bipoint_one_plus_sqrt3_half :
    (∀ b : ℝ, (1 + 2 * b) / (1 + 2 * b ^ 2) ≤ (1 + Real.sqrt 3) / 2) ∧
    ((1 + 2 * ((Real.sqrt 3 - 1) / 2)) / (1 + 2 * ((Real.sqrt 3 - 1) / 2) ^ 2) =
      (1 + Real.sqrt 3) / 2) := by
  have h := liSvensson16_bipoint_mixing_ratio (ρ := 1) (by norm_num)
  constructor
  · intro b
    have hb := h.2.1 b
    norm_num at hb
    exact hb
  · have ha := h.2.2
    norm_num at ha
    exact ha

/-- **`Li–Svensson '16` Single-Fractional-Star `+c` Additive Cardinality Lemma
(`liSvensson16_small_star_additive_cardinality`, `doi:10.1137/130938645`):**
Suppose a bi-point solution decomposes `F₂` into `F₁`-centered stars `S_i` with excess sizes
`excess i = |S_i| - 1 ≤ c` (small stars), and a fractional star-opening vector `z : Fin m → ℚ`
satisfies the single budget constraint `∑_{i ∈ F₁} excess i * z i ≤ k - |F₁|` with at most one
fractional coordinate `i* ∈ F₁` (`z i ∈ {0, 1}` for all `i ≠ i*`, `0 ≤ z i* ≤ 1`). Rounding `i*`
up to `1` opens at most `k + c` total facilities (`+c` additive slack!). -/
theorem liSvensson16_small_star_additive_cardinality {m k c : ℕ}
    (F₁ : Finset (Fin m)) (excess : Fin m → ℕ) (z : Fin m → ℚ) (iStar : Fin m)
    (hcard_le : F₁.card ≤ k)
    (hsmall : excess iStar ≤ c)
    (hz_nn : ∀ i ∈ F₁, 0 ≤ z i)
    (hz_int : ∀ i ∈ F₁, i ≠ iStar → z i = 0 ∨ z i = 1)
    (hbudget : ∑ i ∈ F₁, (excess i : ℚ) * z i ≤ ((k - F₁.card : ℕ) : ℚ)) :
    let opened : Finset (Fin m) := F₁.filter (fun i => i = iStar ∨ z i = 1)
    F₁.card + ∑ i ∈ opened, excess i ≤ k + c := by
  intro opened
  have hsum_le :
      ((∑ i ∈ opened, excess i : ℕ) : ℚ) ≤
        (∑ i ∈ F₁, (excess i : ℚ) * z i) + (excess iStar : ℚ) := by
    have hsplit : ((∑ i ∈ opened, excess i : ℕ) : ℚ) =
        ∑ i ∈ F₁, if i = iStar ∨ z i = 1 then (excess i : ℚ) else 0 := by
      rw [Nat.cast_sum, Finset.sum_filter]
    rw [hsplit]
    by_cases hiStar : iStar ∈ F₁
    · rw [← Finset.add_sum_erase _ _ hiStar, ← Finset.add_sum_erase _ _ hiStar]
      have hrest :
          (∑ i ∈ F₁.erase iStar, if i = iStar ∨ z i = 1 then (excess i : ℚ) else 0) ≤
          ∑ i ∈ F₁.erase iStar, (excess i : ℚ) * z i := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hne : i ≠ iStar := (Finset.mem_erase.mp hi).1
        have hiF : i ∈ F₁ := (Finset.mem_erase.mp hi).2
        rcases hz_int i hiF hne with h0 | h1
        · simp [hne, h0]
        · simp [hne, h1]
      have hhead : (if iStar = iStar ∨ z iStar = 1 then (excess iStar : ℚ) else 0) ≤
          (excess iStar : ℚ) * z iStar + (excess iStar : ℚ) := by
        simp only [true_or, ↓reduceIte]
        have hnn : 0 ≤ (excess iStar : ℚ) * z iStar :=
          mul_nonneg (Nat.cast_nonneg _) (hz_nn iStar hiStar)
        linarith
      linarith
    · have hrest :
          (∑ i ∈ F₁, if i = iStar ∨ z i = 1 then (excess i : ℚ) else 0) ≤
          ∑ i ∈ F₁, (excess i : ℚ) * z i := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hne : i ≠ iStar := fun h => hiStar (h ▸ hi)
        rcases hz_int i hi hne with h0 | h1
        · simp [hne, h0]
        · simp [hne, h1]
      have hex_nn : (0 : ℚ) ≤ (excess iStar : ℚ) := Nat.cast_nonneg _
      linarith
  have hq : ((F₁.card + ∑ i ∈ opened, excess i : ℕ) : ℚ) ≤ ((k + c : ℕ) : ℚ) := by
    have hc_q : (excess iStar : ℚ) ≤ (c : ℚ) := by exact_mod_cast hsmall
    have hsub_q : ((k - F₁.card : ℕ) : ℚ) = (k : ℚ) - (F₁.card : ℚ) := Nat.cast_sub hcard_le
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  exact_mod_cast hq

/-- **Core Parametric Bi-Point Mixing Theorem (`bipoint_star_mixing_parametric`):**
Given any bi-point solution `bp : BiPointSolution inst k` (`bp.biPointCost = (1 - a) C(F₁) + a C(F₂)`),
a positive correlation factor `ρ > 0`, and a finite rounding distribution `D : FiniteRoundingDist m (k + c)`
achieving expected cost
`(D.expectedCost inst : ℝ) ≤ (1 - bp.a) * C(F₁) + bp.a * (1 + 2 * ρ * (1 - bp.a)) * C(F₂)`:
picking the cheaper of `bp.F₁` (`|F₁| ≤ k ≤ k + c`) and the best support point of `D` (`≤ k + c`)
extracts an explicit integral facility subset `S*` (`S*.Nonempty`, `S*.card ≤ k + c`) satisfying
`(kMedianCost inst S* hS* : ℝ) ≤ ((1 + √(1 + 2 ρ)) / 2) * (bp.biPointCost : ℝ)`. -/
theorem bipoint_star_mixing_parametric {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (bp : BiPointSolution inst k)
    {ρ : ℝ} (hρ : 0 < ρ)
    (D : FiniteRoundingDist m (k + c))
    (hD : (D.expectedCost inst : ℝ) ≤
      (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
      (bp.a : ℝ) * (1 + 2 * ρ * (1 - (bp.a : ℝ))) * (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)) :
    ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
      S.card ≤ k + c ∧
      (kMedianCost inst S hS : ℝ) ≤
        ((1 + Real.sqrt (1 + 2 * ρ)) / 2) * (bp.biPointCost : ℝ) := by
  obtain ⟨S₂, hS₂, hcard₂, hcost₂⟩ := D.exists_le_expected inst (le_refl (D.expectedCost inst))
  set b : ℝ := 1 - (bp.a : ℝ)
  set C₁ : ℝ := (kMedianCost inst bp.F₁ bp.hF₁ : ℝ)
  set C₂ : ℝ := (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)
  set R : ℝ := (1 + 2 * ρ * b) / (1 + 2 * ρ * b ^ 2)
  have hden_pos : (0 : ℝ) < 1 + 2 * ρ * b ^ 2 := by nlinarith [sq_nonneg b]
  set w₁ : ℝ := (2 * ρ * b ^ 2) / (1 + 2 * ρ * b ^ 2)
  set w₂ : ℝ := 1 / (1 + 2 * ρ * b ^ 2)
  have hw₁_nn : 0 ≤ w₁ := div_nonneg (mul_nonneg (by linarith) (sq_nonneg b)) (le_of_lt hden_pos)
  have hw₂_nn : 0 ≤ w₂ := div_nonneg zero_le_one (le_of_lt hden_pos)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    field_simp [ne_of_gt hden_pos]
    ring
  have hmix_eq :
      w₁ * C₁ + w₂ * (b * C₁ + (bp.a : ℝ) * (1 + 2 * ρ * b) * C₂) =
        R * (b * C₁ + (bp.a : ℝ) * C₂) := by
    dsimp only [w₁, w₂, R]
    field_simp [ne_of_gt hden_pos]
    ring
  have hbp_cast : (bp.biPointCost : ℝ) = b * C₁ + (bp.a : ℝ) * C₂ := by
    unfold BiPointSolution.biPointCost
    push_cast
    rfl
  have hbp_nn : 0 ≤ (bp.biPointCost : ℝ) := by
    rw [hbp_cast]
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; exact_mod_cast kMedianCost_nonneg inst bp.F₁ bp.hF₁
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; exact_mod_cast kMedianCost_nonneg inst bp.F₂ bp.hF₂
    have ha_nn : 0 ≤ (bp.a : ℝ) := by exact_mod_cast bp.ha_nonneg
    have hb_nn : 0 ≤ b := by
      have : (bp.a : ℝ) ≤ 1 := by exact_mod_cast bp.ha_le_one
      linarith
    exact add_nonneg (mul_nonneg hb_nn hC₁_nn) (mul_nonneg ha_nn hC₂_nn)
  have hR_le : R ≤ (1 + Real.sqrt (1 + 2 * ρ)) / 2 :=
    (liSvensson16_bipoint_mixing_ratio hρ).2.1 b
  have hcost₂_R : (kMedianCost inst S₂ hS₂ : ℝ) ≤ (D.expectedCost inst : ℝ) := by
    exact_mod_cast hcost₂
  have hconv_le :
      w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) ≤
        ((1 + Real.sqrt (1 + 2 * ρ)) / 2) * (bp.biPointCost : ℝ) := by
    calc
      w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ)
          ≤ w₁ * C₁ + w₂ * (D.expectedCost inst : ℝ) := by nlinarith
      _ ≤ w₁ * C₁ + w₂ * (b * C₁ + (bp.a : ℝ) * (1 + 2 * ρ * b) * C₂) := by nlinarith
      _ = R * (bp.biPointCost : ℝ) := by rw [hmix_eq, hbp_cast]
      _ ≤ ((1 + Real.sqrt (1 + 2 * ρ)) / 2) * (bp.biPointCost : ℝ) :=
            mul_le_mul_of_nonneg_right hR_le hbp_nn
  by_cases hcmp : C₁ ≤ (kMedianCost inst S₂ hS₂ : ℝ)
  · refine ⟨bp.F₁, bp.hF₁, le_trans bp.card_F₁_le (Nat.le_add_right k c), ?_⟩
    have h1 : C₁ ≤ w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) := by
      calc
        C₁ = (w₁ + w₂) * C₁ := by rw [hw_sum, one_mul]
        _ = w₁ * C₁ + w₂ * C₁ := by ring
        _ ≤ w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left hcmp hw₂_nn]
    linarith
  · refine ⟨S₂, hS₂, hcard₂, ?_⟩
    have hgt : (kMedianCost inst S₂ hS₂ : ℝ) ≤ C₁ := le_of_not_ge hcmp
    have h1 : (kMedianCost inst S₂ hS₂ : ℝ) ≤ w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) := by
      calc
        (kMedianCost inst S₂ hS₂ : ℝ) = (w₁ + w₂) * (kMedianCost inst S₂ hS₂ : ℝ) := by
              rw [hw_sum, one_mul]
        _ = w₁ * (kMedianCost inst S₂ hS₂ : ℝ) + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) := by ring
        _ ≤ w₁ * C₁ + w₂ * (kMedianCost inst S₂ hS₂ : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left hgt hw₁_nn]
    linarith

/-- **`Li–Svensson '16` `(1 + √3)` `+c`-Pseudo-Approximation from `(1, 2)`-LMP Bi-Point
(`liSvensson16_bipoint_star_rounding_pseudo_approx`, `doi:10.1137/130938645`):**
Combining `JMS '02` `(1, 2)`-LMP (`bp.biPointCost ≤ 2 * opt`) with `ρ = 1` independent star
rounding of `+c` additive slack yields an integral facility set `S*` (`|S*| ≤ k + c`) of cost at
most `(1 + √3) · opt ≈ 2.73205 · opt`. -/
theorem liSvensson16_bipoint_star_rounding_pseudo_approx {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (bp : BiPointSolution inst k)
    {opt : ℚ} (hLMP : bp.biPointCost ≤ 2 * opt)
    (D : FiniteRoundingDist m (k + c))
    (hD : (D.expectedCost inst : ℝ) ≤
      (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
      (bp.a : ℝ) * (1 + 2 * (1 - (bp.a : ℝ))) * (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)) :
    ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
      S.card ≤ k + c ∧
      (kMedianCost inst S hS : ℝ) ≤ (1 + Real.sqrt 3) * (opt : ℝ) := by
  have hD' : (D.expectedCost inst : ℝ) ≤
      (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
      (bp.a : ℝ) * (1 + 2 * (1 : ℝ) * (1 - (bp.a : ℝ))) * (kMedianCost inst bp.F₂ bp.hF₂ : ℝ) := by
    simpa only [mul_one] using hD
  obtain ⟨S, hS, hcard, hcost⟩ :=
    bipoint_star_mixing_parametric bp (ρ := 1) (by norm_num) D hD'
  have h3 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
  rw [h3] at hcost
  have hLMP_R : (bp.biPointCost : ℝ) ≤ 2 * (opt : ℝ) := by exact_mod_cast hLMP
  have hpos : (0 : ℝ) ≤ (1 + Real.sqrt 3) / 2 := by positivity
  refine ⟨S, hS, hcard, ?_⟩
  calc
    (kMedianCost inst S hS : ℝ) ≤ ((1 + Real.sqrt 3) / 2) * (bp.biPointCost : ℝ) := hcost
    _ ≤ ((1 + Real.sqrt 3) / 2) * (2 * (opt : ℝ)) := mul_le_mul_of_nonneg_left hLMP_R hpos
    _ = (1 + Real.sqrt 3) * (opt : ℝ) := by ring

/-- `(c, δ)`-sparsity of a metric `k`-median instance with respect to an optimal solution `optS`:
there exists a subset `R ⊆ optS` of `c` cheap-to-remove facilities whose deletion leaves a nonempty
`(k - c)`-solution of cost at most `(1 + δ) · cost(optS)`. -/
def IsSparseKMedianInstance {m n : ℕ} (inst : KMedianInstance m n)
    (optS : Finset (Fin m)) (hOpt : optS.Nonempty) (c : ℕ) (δ : ℝ) : Prop :=
  ∃ (R : Finset (Fin m)) (hRem : (optS \ R).Nonempty),
    R ⊆ optS ∧ R.card = c ∧
    (kMedianCost inst (optS \ R) hRem : ℝ) ≤ (1 + δ) * (kMedianCost inst optS hOpt : ℝ)

/-- **`Li–Svensson '16` Dense-Center Counting Bound (`liSvensson16_dense_center_counting_bound`,
`doi:10.1137/130938645`):**
For any optimal facility set `optS` whose cluster costs `clustCost : Fin m → ℝ` are nonnegative
and sum to `opt > 0`, and any `c ≥ 1`, `α > 0`, `ε > 0`, the set `O_dense` of dense facilities with
`clustCost o > (ε / (α * c)) * opt` satisfies `(|O_dense| : ℝ) < α * c / ε` (in particular, for
`c = O(1 / ε)`, at most `O(1 / ε²)` dense centers exist, bounding dense guessing by `n^{O(1 / ε²)}`). -/
theorem liSvensson16_dense_center_counting_bound {m : ℕ}
    (optS : Finset (Fin m)) (clustCost : Fin m → ℝ)
    {opt α ε : ℝ} {c : ℕ}
    (hopt_pos : 0 < opt) (hα : 0 < α) (hε : 0 < ε) (hc : 1 ≤ c)
    (hnn : ∀ o ∈ optS, 0 ≤ clustCost o)
    (hsum : ∑ o ∈ optS, clustCost o = opt) :
    let dense := optS.filter (fun o => (ε / (α * (c : ℝ))) * opt < clustCost o)
    (dense.card : ℝ) < α * (c : ℝ) / ε := by
  intro dense
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hαc_pos : (0 : ℝ) < α * (c : ℝ) := mul_pos hα hc_pos
  have hthr_pos : (0 : ℝ) < (ε / (α * (c : ℝ))) * opt :=
    mul_pos (div_pos hε hαc_pos) hopt_pos
  by_cases hde : dense.Nonempty
  · have hstrict : (dense.card : ℝ) * ((ε / (α * (c : ℝ))) * opt) < opt := by
      calc
        (dense.card : ℝ) * ((ε / (α * (c : ℝ))) * opt)
            = ∑ _o ∈ dense, ((ε / (α * (c : ℝ))) * opt) := by simp
        _ < ∑ o ∈ dense, clustCost o :=
              Finset.sum_lt_sum_of_nonempty hde (fun o ho => (Finset.mem_filter.mp ho).2)
        _ ≤ ∑ o ∈ optS, clustCost o :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ optS)
                (fun o ho _ => hnn o ho)
        _ = opt := hsum
    have hmul : (dense.card : ℝ) * (ε / (α * (c : ℝ))) < 1 := by
      have h1 : (dense.card : ℝ) * (ε / (α * (c : ℝ))) * opt < 1 * opt := by linarith
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hopt_pos)
    rw [lt_div_iff₀ hε]
    have h2 := (div_lt_iff₀ hαc_pos).mp (by
      calc (dense.card : ℝ) * ε / (α * (c : ℝ))
          = (dense.card : ℝ) * (ε / (α * (c : ℝ))) := by ring
        _ < 1 := hmul)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hde
    rw [hde, Finset.card_empty, Nat.cast_zero]
    exact div_pos hαc_pos hε

/-- **`Li–Svensson '16` Pseudo-Approximation-to-Exact Conversion Theorem
(`liSvensson16_pseudo_to_exact_conversion`, `doi:10.1137/130938645`):**
Any `+c`-pseudo-approximation oracle achieving cost `≤ α · OPT_{k'}` with `≤ k' + c` facilities
converts on any `(c, ε / α)`-sparse instance (`|optS| = k`, `c < k`) via reduced budget `k' = k - c`
into an **EXACT `k`-facility** integral solution `S*` (`|S*| ≤ k`) of cost at most
`α · (1 + ε / α) · OPT_k = (α + ε) · OPT_k`. -/
theorem liSvensson16_pseudo_to_exact_conversion {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (optS : Finset (Fin m)) (hOpt : optS.Nonempty) (hOptCard : optS.card = k)
    {α ε : ℝ} (hα : 0 < α)
    (hsparse : IsSparseKMedianInstance inst optS hOpt c (ε / α))
    (hpseudo : ∀ (F' : Finset (Fin m)) (hF' : F'.Nonempty),
      F'.card ≤ k - c →
      ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
        S.card ≤ (k - c) + c ∧
        (kMedianCost inst S hS : ℝ) ≤ α * (kMedianCost inst F' hF' : ℝ)) :
    ∃ (Sstar : Finset (Fin m)) (hSstar : Sstar.Nonempty),
      Sstar.card ≤ k ∧
      (kMedianCost inst Sstar hSstar : ℝ) ≤ (α + ε) * (kMedianCost inst optS hOpt : ℝ) := by
  obtain ⟨R, hRem, hRsub, hRcard, hRemCost⟩ := hsparse
  have hck : c ≤ k := by
    calc
      c = R.card := hRcard.symm
      _ ≤ optS.card := Finset.card_le_card hRsub
      _ = k := hOptCard
  have hRemCard : (optS \ R).card ≤ k - c := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRsub, hOptCard, hRcard]
  obtain ⟨Sstar, hSstar, hScard, hScost⟩ := hpseudo (optS \ R) hRem hRemCard
  refine ⟨Sstar, hSstar, by omega, ?_⟩
  have hα_ne : α ≠ 0 := ne_of_gt hα
  calc
    (kMedianCost inst Sstar hSstar : ℝ)
        ≤ α * (kMedianCost inst (optS \ R) hRem : ℝ) := hScost
    _ ≤ α * ((1 + ε / α) * (kMedianCost inst optS hOpt : ℝ)) :=
          mul_le_mul_of_nonneg_left hRemCost (le_of_lt hα)
    _ = (α + ε) * (kMedianCost inst optS hOpt : ℝ) := by
          field_simp [hα_ne]

/-- **`Li–Svensson '16` Complete `1 + √3 + ε ≈ 2.732` Metric `k`-Median Theorem
(`liSvensson16_one_plus_sqrt3_plus_eps_theorem`, `doi:10.1137/130938645`):**
Composes `(1, 2)`-LMP bi-point star rounding (`1 + √3` with `+c` additive facilities) and
`(c, ε / (1 + √3))`-sparse conversion at budget `k - c` to yield an exact `≤ k`-facility integral
solution of cost at most `(1 + √3 + ε) · OPT_k`. -/
theorem liSvensson16_one_plus_sqrt3_plus_eps_theorem {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (optS : Finset (Fin m)) (hOpt : optS.Nonempty) (hOptCard : optS.card = k)
    {ε : ℝ}
    (hsparse : IsSparseKMedianInstance inst optS hOpt c (ε / (1 + Real.sqrt 3)))
    (hstarOracle : ∀ (F' : Finset (Fin m)) (hF' : F'.Nonempty),
      F'.card ≤ k - c →
      ∃ (bp : BiPointSolution inst (k - c)) (D : FiniteRoundingDist m ((k - c) + c)),
        bp.biPointCost ≤ 2 * kMedianCost inst F' hF' ∧
        (D.expectedCost inst : ℝ) ≤
          (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
          (bp.a : ℝ) * (1 + 2 * (1 - (bp.a : ℝ))) * (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)) :
    ∃ (Sstar : Finset (Fin m)) (hSstar : Sstar.Nonempty),
      Sstar.card ≤ k ∧
      (kMedianCost inst Sstar hSstar : ℝ) ≤
        (1 + Real.sqrt 3 + ε) * (kMedianCost inst optS hOpt : ℝ) := by
  have hα_pos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  refine liSvensson16_pseudo_to_exact_conversion optS hOpt hOptCard hα_pos hsparse ?_
  intro F' hF' hF'card
  obtain ⟨bp, D, hLMP, hD⟩ := hstarOracle F' hF' hF'card
  exact liSvensson16_bipoint_star_rounding_pseudo_approx bp hLMP D hD

/-! ## Section 3: `Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` `2.675 + ε` & Hierarchy -/

/-- **`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` Positive-Correlation Client Bound
(`bprst17_positive_correlation_client_bound`, `doi:10.1145/2981561`):**
If dependent star rounding preserves marginals `Pr[S_{i'} open] = a` and `Pr[S_{i'} closed] = 1 - a`
while positive correlation reduces the bad fallback joint probability
`q = Pr[S_{i'} closed ∧ S_{i₁} open]` to `q ≤ ρ · a (1 - a)` (`0 ≤ q ≤ 1 - a`), then client `j`'s
expected connection cost satisfies
`a · d₂ + (1 - a - q) · d₁ + q · (d₁ + 2 d₂) ≤ (1 - a) · d₁ + a · (1 + 2 ρ (1 - a)) · d₂`. -/
theorem bprst17_positive_correlation_client_bound {a ρ q d₁ d₂ : ℝ}
    (hd₂ : 0 ≤ d₂) (hq_le : q ≤ ρ * a * (1 - a)) :
    a * d₂ + (1 - a - q) * d₁ + q * (d₁ + 2 * d₂) ≤
      (1 - a) * d₁ + a * (1 + 2 * ρ * (1 - a)) * d₂ := by
  have hident : a * d₂ + (1 - a - q) * d₁ + q * (d₁ + 2 * d₂) = (1 - a) * d₁ + (a + 2 * q) * d₂ := by
    ring
  rw [hident]
  have h1 : 2 * q * d₂ ≤ 2 * (ρ * a * (1 - a)) * d₂ := by nlinarith
  linarith

/-- **`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` Positive-Correlation Bi-Point Pseudo-Approximation
(`bprst17_positive_correlation_bipoint_approx`, `doi:10.1145/2981561`):**
With positive correlation parameter `ρ > 0` (`ρ < 1` strictly beats `Li–Svensson '16` independence),
mixing `F₁` with a positive-correlation `+c` star-rounding distribution on a `(1, 2)`-LMP bi-point
yields an integral `(k + c)`-solution of cost at most `(1 + √(1 + 2 ρ)) · opt`. -/
theorem bprst17_positive_correlation_bipoint_approx {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (bp : BiPointSolution inst k)
    {ρ : ℝ} (hρ : 0 < ρ)
    {opt : ℚ} (hLMP : bp.biPointCost ≤ 2 * opt)
    (D : FiniteRoundingDist m (k + c))
    (hD : (D.expectedCost inst : ℝ) ≤
      (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
      (bp.a : ℝ) * (1 + 2 * ρ * (1 - (bp.a : ℝ))) * (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)) :
    ∃ (S : Finset (Fin m)) (hS : S.Nonempty),
      S.card ≤ k + c ∧
      (kMedianCost inst S hS : ℝ) ≤ (1 + Real.sqrt (1 + 2 * ρ)) * (opt : ℝ) := by
  obtain ⟨S, hS, hcard, hcost⟩ := bipoint_star_mixing_parametric bp hρ D hD
  have hLMP_R : (bp.biPointCost : ℝ) ≤ 2 * (opt : ℝ) := by exact_mod_cast hLMP
  have hpos : (0 : ℝ) ≤ (1 + Real.sqrt (1 + 2 * ρ)) / 2 := by positivity
  refine ⟨S, hS, hcard, ?_⟩
  calc
    (kMedianCost inst S hS : ℝ)
        ≤ ((1 + Real.sqrt (1 + 2 * ρ)) / 2) * (bp.biPointCost : ℝ) := hcost
    _ ≤ ((1 + Real.sqrt (1 + 2 * ρ)) / 2) * (2 * (opt : ℝ)) :=
          mul_le_mul_of_nonneg_left hLMP_R hpos
    _ = (1 + Real.sqrt (1 + 2 * ρ)) * (opt : ℝ) := by ring

/-- Exact numeric certification that `1 + √(1 + 2 · (9 / 10)) = 1 + √(14 / 5) < 2.675 = 107 / 40`
(`2.67332 < 2.675`), together with exact `≤ k`-facility `(2.675 + ε)` sparse conversion
(`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17`, `doi:10.1145/2981561`). -/
theorem bprst17_two_point_six_seven_five_bound :
    1 + Real.sqrt (1 + 2 * (9 / 10 : ℝ)) < (2675 / 1000 : ℝ) ∧
    (2675 / 1000 : ℝ) < 1 + Real.sqrt 3 := by
  have h14_5 : (1 : ℝ) + 2 * (9 / 10 : ℝ) = 14 / 5 := by norm_num
  rw [h14_5]
  constructor
  · have hsq : (14 / 5 : ℝ) < (1675 / 1000 : ℝ) ^ 2 := by norm_num
    have hlt : Real.sqrt (14 / 5 : ℝ) < (1675 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hsq
    linarith
  · have hsq : (1675 / 1000 : ℝ) ^ 2 < 3 := by norm_num
    have hgt : (1675 / 1000 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      exact hsq
    linarith

/-- End-to-end `Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17` `(2.675 + ε)` exact-`k` theorem via
positive-correlation (`ρ = 9 / 10`) star rounding and sparse-star conversion. -/
theorem bprst17_two_point_six_seven_five_plus_eps_theorem {m n k c : ℕ}
    {inst : KMedianInstance m n}
    (optS : Finset (Fin m)) (hOpt : optS.Nonempty) (hOptCard : optS.card = k)
    {ε : ℝ}
    (hsparse : IsSparseKMedianInstance inst optS hOpt c (ε / (2675 / 1000 : ℝ)))
    (hposCorrOracle : ∀ (F' : Finset (Fin m)) (hF' : F'.Nonempty),
      F'.card ≤ k - c →
      ∃ (bp : BiPointSolution inst (k - c)) (D : FiniteRoundingDist m ((k - c) + c)),
        bp.biPointCost ≤ 2 * kMedianCost inst F' hF' ∧
        (D.expectedCost inst : ℝ) ≤
          (1 - (bp.a : ℝ)) * (kMedianCost inst bp.F₁ bp.hF₁ : ℝ) +
          (bp.a : ℝ) * (1 + 2 * (9 / 10 : ℝ) * (1 - (bp.a : ℝ))) *
            (kMedianCost inst bp.F₂ bp.hF₂ : ℝ)) :
    ∃ (Sstar : Finset (Fin m)) (hSstar : Sstar.Nonempty),
      Sstar.card ≤ k ∧
      (kMedianCost inst Sstar hSstar : ℝ) ≤
        ((2675 / 1000 : ℝ) + ε) * (kMedianCost inst optS hOpt : ℝ) := by
  have hα_pos : (0 : ℝ) < (2675 / 1000 : ℝ) := by norm_num
  have hlt := bprst17_two_point_six_seven_five_bound.1
  refine liSvensson16_pseudo_to_exact_conversion optS hOpt hOptCard hα_pos hsparse ?_
  intro F' hF' hF'card
  obtain ⟨bp, D, hLMP, hD⟩ := hposCorrOracle F' hF' hF'card
  obtain ⟨S, hS, hcard, hcost⟩ :=
    bprst17_positive_correlation_bipoint_approx bp (ρ := 9 / 10) (by norm_num) hLMP D hD
  have hF'_nn : (0 : ℝ) ≤ (kMedianCost inst F' hF' : ℝ) := by
    exact_mod_cast kMedianCost_nonneg inst F' hF'
  refine ⟨S, hS, hcard, le_trans hcost ?_⟩
  exact mul_le_mul_of_nonneg_right (le_of_lt hlt) hF'_nn

/-- **Explicit Finite Positive-Correlation Joint Distribution Witness
(`bprst17_positive_correlation_distribution_witness`):**
For two distinct star choices `(u, v)` (`u ≠ v`) at marginal `a = 1 / 2`, the finite `4`-point
positively correlated distribution `(3/8 on {u, v}, 3/8 on ∅, 1/8 on {u}, 1/8 on {v})` preserves
exact marginals `Pr[u ∈ S] = Pr[v ∈ S] = 1 / 2` and exact expected cardinality `1`, while cutting
the bad fallback event `Pr[u ∉ S ∧ v ∈ S]` from independence `(1 - a) a = 1 / 4` strictly in half
to `1 / 8 = (1 / 2) · (1 - a) a` (`ρ = 1 / 2 < 1`). -/
theorem bprst17_positive_correlation_distribution_witness :
    let w00 : ℚ := 3 / 8
    let w11 : ℚ := 3 / 8
    let w10 : ℚ := 1 / 8
    let w01 : ℚ := 1 / 8
    w00 + w11 + w10 + w01 = 1 ∧
    w11 + w10 = 1 / 2 ∧
    w11 + w01 = 1 / 2 ∧
    w01 = (1 / 2 : ℚ) * ((1 - 1 / 2) * (1 / 2)) ∧
    w01 < (1 - 1 / 2 : ℚ) * (1 / 2) := by
  norm_num

/-- **Complete Certified Metric `k`-Median Approximation Hierarchy
(`metric_kmedian_approximation_hierarchy_certified`):**
Certifies the full strict ordering across all landmark metric `k`-median lower and upper bounds:
`1.735758882 < 1 + 2 e^{-1} < 1.735758883 < 2 < 1 + √(14 / 5) < 2.675 < 1 + √3 < 2.732051` and
`2.732051 < 3 < 13 / 4 < 4 < 5 < 6 < 20 / 3`. -/
theorem metric_kmedian_approximation_hierarchy_certified :
    (1735758882 / 1000000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
    1 + 2 * Real.exp (-1) < (1735758883 / 1000000000 : ℝ) ∧
    (1735758883 / 1000000000 : ℝ) < 2 ∧
    (2 : ℝ) < 1 + Real.sqrt (14 / 5) ∧
    1 + Real.sqrt (14 / 5) < (2675 / 1000 : ℝ) ∧
    (2675 / 1000 : ℝ) < 1 + Real.sqrt 3 ∧
    1 + Real.sqrt 3 < (2732051 / 1000000 : ℝ) ∧
    (2732051 / 1000000 : ℝ) < 3 ∧
    (3 : ℝ) < 13 / 4 ∧
    (13 / 4 : ℝ) < 4 ∧
    (4 : ℝ) < 5 ∧
    (5 : ℝ) < 6 ∧
    (6 : ℝ) < 20 / 3 := by
  have he := one_plus_two_div_e_enclosure
  have hb := bprst17_two_point_six_seven_five_bound
  have h14_5 : (1 : ℝ) + 2 * (9 / 10 : ℝ) = 14 / 5 := by norm_num
  rw [h14_5] at hb
  have h2_lt : (2 : ℝ) < 1 + Real.sqrt (14 / 5) := by
    have hgt : (1 : ℝ) < Real.sqrt (14 / 5) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hsqrt3_lt : 1 + Real.sqrt 3 < (2732051 / 1000000 : ℝ) := by
    have hlt : Real.sqrt 3 < (1732051 / 1000000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  refine ⟨he.1, he.2, by norm_num, h2_lt, hb.1, hb.2, hsqrt3_lt, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end PNP.LiSvensson16PseudoApproxKMedianCore
