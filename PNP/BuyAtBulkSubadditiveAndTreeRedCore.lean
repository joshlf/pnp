/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subadditive Concave-Linearization, Parametric `O(α)` Tree Reduction, & Single-Sink Acyclicity

This module formalizes the foundational structural theory of Buy-at-Bulk network design:

1. **Subadditive & Concave Economy-of-Scale Cost Functions (`Section 1`):**
   - Formalizes `SubadditiveCost` and `ConcaveNonnegCost`, proving unconditionally that every
     monotone concave nonnegative function vanishing at zero is subadditive
     (`concave_implies_subadditive`) and that finite pointwise minima of concave costs remain
     concave (`minConcaveCost`).
   - Instantiates fixed-charge Steiner costs (`fixedChargeCost`), linear shortest-path costs
     (`linearCost`), fixed-plus-linear cables (`fixedPlusLinearCost`), discrete capacity-ceiling
     cables (`cableCeilingCost`), and multi-cable concave envelopes (`cableConcaveEnvelope`).
   - Exhibits the superadditive counterexample `f(x) = x ^ 2` (`superadditive_square_failure_witness`),
     violating subadditivity (`4 > 2`), doubling bounds (`4 > 2 * 1`), and inducing a `3 > 3 / 2`
     (`2x`) tree-aggregation cost blowup.

2. **`Awerbuch–Azar '97` `f ≤ g ≤ 2 f` Subadditive Concave-Linearization (`Section 2`,
   `doi:10.1109/sfcs.1997.646143`):**
   - Proves the `α`-scale capacity-doubling step envelope theorem
     (`aa97_subadditive_doubling_envelope_sandwich`): `f(x) ≤ g(x) ≤ 2 * f(x)` for any monotone
     subadditive `f`.
   - Proves the concave piecewise-linear `2`-approximation theorem
     (`aa97_concave_linearization_two_approx`) and the two-piece max-cable envelope theorem
     (`aa97_max_cable_envelope_sandwich`), certifying exact `f(x) ≤ g(x) ≤ 2 * f(x)` sandwiches
     together with concrete rational witnesses (`aa97_rational_concave_witness`).

3. **`Awerbuch–Azar '97` Parametric `O(α)` Tree Reduction (`Section 3`,
   `doi:10.1109/sfcs.1997.646143`):**
   - Models finite graphs `BBGraph n`, general splittable multicommodity path routings, and rooted
     trees `RootedTree n` via symmetric differences of ancestor sets (`symmDiff`).
   - Proves unique-path tree optimality (`aa97_tree_routing_optimal`), the expected `α`-stretch
     domination upper bound (`aa97_tree_embedding_expected_cost_le_alpha_opt`), reverse lifting back
     to `G` (`aa97_lifted_tree_cost_le_tree_cost`), and the combined `O(α)` tree-reduction theorem
     (`aa97_parametric_o_alpha_approx`) parametrized over any `α`-stretch tree distribution.

4. **`Salman–Cheriyan–Ravi–Subramanian '01` Single-Sink `≤ 2 OPT` Acyclic/Tree Near-Optimality &
   `8 / 7` Cyclic Separation (`Section 4`, `doi:10.1137/s1052623497321432`):**
   - Proves constructive cycle elimination for single-sink flows under any concave cost
     (`concave_single_sink_acyclic_opt`), yielding an acyclic (tree) flow of cost at most `OPT`.
   - Proves the `2`-factor cable-bundle concave-envelope sandwich (`cable_envelope_le_two_mul_bundle`)
     and combines it with cycle elimination to prove **`scrs01_cable_buy_at_bulk_two_approx_tree`**:
     every single-sink multi-cable Buy-at-Bulk instance admits an acyclic tree solution within
     `2 * OPT`.
   - Certifies the exact `3`-vertex `8 / 7` cyclic-vs-tree separation witness
     (`scrs01_eight_sevenths_cyclic_separation_witness`): best acyclic tree cost is `8`, while a
     cyclic flow achieves `7` (`OPT_tree / OPT_cyclic = 8 / 7 > 1`).

## Scope Fence & Prior-Art Deductions

- **Strict `[W25-A9]` Fence:** Probabilistic tree embeddings (`Bartal '96` and `FRT '04`) are
  **not** re-proved or re-cited here; expected `α`-stretch tree distributions are taken as an
  explicit parameter `AlphaTreeDist`.
- **External Lean 4 Prior Art Deducted:**
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `PaperLib/Optimization/Combinatorial/TreeMetricEmbedding.lean`,
    `PaperLib/Optimization/Combinatorial/ObliviousTreeRouting.lean`, and
    `PaperLib/Optimization/Combinatorial/RobustNetworkApprox.lean` formalize **linear-cost**
    oblivious tree routing (`144 * log (max 2 |V|)`) only, with zero subadditive concave
    Buy-at-Bulk cost functions, concave-linearizations, or single-sink tree reductions.
-/

set_option autoImplicit false

namespace PNP.BuyAtBulkSubadditiveAndTreeRedCore

open scoped BigOperators
open Finset

/-! ## Section 1: Subadditive & Concave Cost Functions & Superadditive Failure -/

/-- A monotone nonnegative rational cost function vanishing at zero and satisfying subadditivity
`f (x + y) ≤ f x + f y` for all `0 ≤ x, y`. -/
structure SubadditiveCost where
  -- Cost evaluated at flow `x`.
  val : ℚ → ℚ
  -- Zero flow incurs zero cost.
  zero_eq : val 0 = 0
  -- Nonnegative flow incurs nonnegative cost.
  nonneg : ∀ x, 0 ≤ x → 0 ≤ val x
  -- Cost is monotone nondecreasing on `ℚ≥0`.
  mono : ∀ x y, 0 ≤ x → x ≤ y → val x ≤ val y
  -- Economies of scale: combining flows never costs more than routing separately.
  subadd : ∀ x y, 0 ≤ x → 0 ≤ y → val (x + y) ≤ val x + val y

/-- A monotone nonnegative concave rational cost function vanishing at zero. -/
structure ConcaveNonnegCost where
  -- Cost evaluated at flow `x`.
  val : ℚ → ℚ
  -- Zero flow incurs zero cost.
  zero_eq : val 0 = 0
  -- Nonnegative flow incurs nonnegative cost.
  nonneg : ∀ x, 0 ≤ x → 0 ≤ val x
  -- Cost is monotone nondecreasing on `ℚ≥0`.
  mono : ∀ x y, 0 ≤ x → x ≤ y → val x ≤ val y
  -- Concavity on `ℚ≥0`.
  concave : ∀ x y t, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 →
    (1 - t) * val x + t * val y ≤ val ((1 - t) * x + t * y)

/-- Concave nonnegative functions vanishing at zero are unconditionally subadditive:
`(x / (x + y))` convex combinations with `0` yield `f(x + y) ≤ f x + f y`. -/
theorem concave_implies_subadditive (f : ConcaveNonnegCost) :
    ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → f.val (x + y) ≤ f.val x + f.val y := by
  intro x y hx hy
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simp [f.zero_eq]
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    let tx : ℚ := x / (x + y)
    let ty : ℚ := y / (x + y)
    have htx0 : 0 ≤ tx := div_nonneg hx (le_of_lt hpos)
    have htx1 : tx ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hty0 : 0 ≤ ty := div_nonneg hy (le_of_lt hpos)
    have hty1 : ty ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1 : (1 - tx) * f.val 0 + tx * f.val (x + y) ≤
        f.val ((1 - tx) * 0 + tx * (x + y)) :=
      f.concave 0 (x + y) tx le_rfl (le_of_lt hpos) htx0 htx1
    have h2 : (1 - ty) * f.val 0 + ty * f.val (x + y) ≤
        f.val ((1 - ty) * 0 + ty * (x + y)) :=
      f.concave 0 (x + y) ty le_rfl (le_of_lt hpos) hty0 hty1
    have harg1 : (1 - tx) * 0 + tx * (x + y) = x := by
      dsimp [tx]; field_simp [ne_of_gt hpos]; ring
    have harg2 : (1 - ty) * 0 + ty * (x + y) = y := by
      dsimp [ty]; field_simp [ne_of_gt hpos]; ring
    rw [harg1, f.zero_eq, mul_zero, zero_add] at h1
    rw [harg2, f.zero_eq, mul_zero, zero_add] at h2
    have hsum : tx + ty = 1 := by dsimp [tx, ty]; field_simp [ne_of_gt hpos]
    have hadd := add_le_add h1 h2
    have hmul : tx * f.val (x + y) + ty * f.val (x + y) = f.val (x + y) := by
      calc tx * f.val (x + y) + ty * f.val (x + y)
          = (tx + ty) * f.val (x + y) := by ring
        _ = 1 * f.val (x + y) := by rw [hsum]
        _ = f.val (x + y) := one_mul _
    linarith

/-- Package any `ConcaveNonnegCost` as a `SubadditiveCost`. -/
def ConcaveNonnegCost.toSubadditive (f : ConcaveNonnegCost) : SubadditiveCost where
  val := f.val
  zero_eq := f.zero_eq
  nonneg := f.nonneg
  mono := f.mono
  subadd := concave_implies_subadditive f

/-- Midpoint concavity identity `f(a + δ) + f(a - δ) ≤ 2 * f(a)` on `ℚ≥0`. -/
theorem concave_midpoint (f : ConcaveNonnegCost) {a δ : ℚ}
    (hm : 0 ≤ a - δ) (hp : 0 ≤ a + δ) :
    f.val (a + δ) + f.val (a - δ) ≤ 2 * f.val a := by
  have hc := f.concave (a + δ) (a - δ) (1 / 2) hp hm (by norm_num) (by norm_num)
  have harg : (1 - (1 / 2 : ℚ)) * (a + δ) + (1 / 2 : ℚ) * (a - δ) = a := by ring
  rw [harg] at hc
  linarith

/-- Asymmetric weighted concavity identity: for `λ = δm / (δp + δm)`,
`λ * f(a + δp) + (1 - λ) * f(a - δm) ≤ f(a)` whenever `0 ≤ a - δm`, `0 ≤ a + δp`,
and `0 < δp, 0 < δm`. -/
theorem concave_weighted_perturbation (f : ConcaveNonnegCost) {a δp δm : ℚ}
    (hdp : 0 < δp) (hdm : 0 < δm) (hm : 0 ≤ a - δm) (hp : 0 ≤ a + δp) :
    let lam : ℚ := δm / (δp + δm)
    lam * f.val (a + δp) + (1 - lam) * f.val (a - δm) ≤ f.val a := by
  intro lam
  have hden : 0 < δp + δm := add_pos hdp hdm
  have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hdm) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hc := f.concave (a - δm) (a + δp) lam hm hp hlam0 hlam1
  have harg : (1 - lam) * (a - δm) + lam * (a + δp) = a := by
    dsimp [lam]; field_simp [ne_of_gt hden]; ring
  rw [harg] at hc
  linarith

/-- Pointwise minimum over a non-empty `Fin k` family of `ConcaveNonnegCost` functions
is itself a `ConcaveNonnegCost`. -/
def minConcaveCost {k : ℕ} (hk : 0 < k) (fs : Fin k → ConcaveNonnegCost) :
    ConcaveNonnegCost where
  val x := (Finset.univ.image fun j : Fin k => (fs j).val x).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
  zero_eq := by
    apply le_antisymm
    · exact Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, (fs ⟨0, hk⟩).zero_eq⟩)
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [(fs j).zero_eq]
  nonneg x hx := by
    apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact (fs j).nonneg x hx
  mono x y hx hxy := by
    apply Finset.le_min'
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    have hj_le : (Finset.univ.image fun i : Fin k => (fs i).val x).min' _ ≤ (fs j).val x :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    exact le_trans hj_le ((fs j).mono x y hx hxy)
  concave x y t hx hy ht0 ht1 := by
    apply Finset.le_min'
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    have hxj : (Finset.univ.image fun i : Fin k => (fs i).val x).min' _ ≤ (fs j).val x :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hyj : (Finset.univ.image fun i : Fin k => (fs i).val y).min' _ ≤ (fs j).val y :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have h1 : 0 ≤ 1 - t := by linarith
    have hcomb : (1 - t) * (Finset.univ.image fun i : Fin k => (fs i).val x).min' _ +
        t * (Finset.univ.image fun i : Fin k => (fs i).val y).min' _ ≤
        (1 - t) * (fs j).val x + t * (fs j).val y :=
      add_le_add (mul_le_mul_of_nonneg_left hxj h1) (mul_le_mul_of_nonneg_left hyj ht0)
    exact le_trans hcomb ((fs j).concave x y t hx hy ht0 ht1)

/-- Pure fixed-charge Steiner Tree/Forest cost `x ↦ if x ≤ 0 then 0 else c`. -/
def fixedChargeCost (c : ℚ) (hc : 0 ≤ c) : ConcaveNonnegCost where
  val x := if x ≤ 0 then 0 else c
  zero_eq := by simp
  nonneg x _ := by split_ifs <;> linarith
  mono x y hx hxy := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hc
    · exfalso; linarith
    · exact le_rfl
  concave x y t hx hy ht0 ht1 := by
    by_cases hx0 : x ≤ 0 <;> by_cases hy0 : y ≤ 0
    · have h1 : (1 - t) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx0
      have h2 : t * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hy0
      have hcomb : (1 - t) * x + t * y ≤ 0 := by linarith
      simp [hx0, hy0, hcomb]
    · have hypos : 0 < y := lt_of_not_ge hy0
      by_cases htzero : t = 0
      · subst htzero; simp [hx0]
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
        have hxzero : x = 0 := le_antisymm hx0 hx
        have hcomb : 0 < (1 - t) * x + t * y := by
          rw [hxzero, mul_zero, zero_add]
          exact mul_pos htpos hypos
        have hnot : ¬ ((1 - t) * x + t * y ≤ 0) := not_le.mpr hcomb
        simp only [hx0, ↓reduceIte, hy0, hnot]
        nlinarith
    · have hxpos : 0 < x := lt_of_not_ge hx0
      by_cases htone : t = 1
      · subst htone; simp [hy0]
      · have h1pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 htone)
        have hyzero : y = 0 := le_antisymm hy0 hy
        have hcomb : 0 < (1 - t) * x + t * y := by
          rw [hyzero, mul_zero, add_zero]
          exact mul_pos h1pos hxpos
        have hnot : ¬ ((1 - t) * x + t * y ≤ 0) := not_le.mpr hcomb
        simp only [hx0, ↓reduceIte, hy0, hnot]
        nlinarith
    · have hxpos : 0 < x := lt_of_not_ge hx0
      have hypos : 0 < y := lt_of_not_ge hy0
      have hcomb : 0 < (1 - t) * x + t * y := by
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · simp [hxpos]
        · have h1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx
          have h2 : 0 < t * y := mul_pos htpos hypos
          linarith
      have hnot : ¬ ((1 - t) * x + t * y ≤ 0) := not_le.mpr hcomb
      simp only [hx0, ↓reduceIte, hy0, hnot]
      nlinarith

/-- Pure linear shortest-path routing cost `x ↦ if x ≤ 0 then 0 else s * x`. -/
def linearCost (s : ℚ) (hs : 0 ≤ s) : ConcaveNonnegCost where
  val x := if x ≤ 0 then 0 else s * x
  zero_eq := by simp
  nonneg x hx := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hs hx
  mono x y hx hxy := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact mul_nonneg hs (le_trans hx hxy)
    · exfalso; linarith
    · exact mul_le_mul_of_nonneg_left hxy hs
  concave x y t hx hy ht0 ht1 := by
    have hx_eq : (if x ≤ 0 then (0 : ℚ) else s * x) = s * x := by
      split_ifs with h
      · have : x = 0 := le_antisymm h hx
        subst this; simp
      · rfl
    have hy_eq : (if y ≤ 0 then (0 : ℚ) else s * y) = s * y := by
      split_ifs with h
      · have : y = 0 := le_antisymm h hy
        subst this; simp
      · rfl
    have hcomb_nonneg : 0 ≤ (1 - t) * x + t * y :=
      add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg ht0 hy)
    have hc_eq : (if (1 - t) * x + t * y ≤ 0 then (0 : ℚ) else s * ((1 - t) * x + t * y)) =
        s * ((1 - t) * x + t * y) := by
      split_ifs with h
      · have : (1 - t) * x + t * y = 0 := le_antisymm h hcomb_nonneg
        rw [this, mul_zero]
      · rfl
    rw [hx_eq, hy_eq, hc_eq]
    linarith

/-- Fixed-plus-linear cable cost `x ↦ if x ≤ 0 then 0 else c + s * x`. -/
def fixedPlusLinearCost (c s : ℚ) (hc : 0 ≤ c) (hs : 0 ≤ s) : ConcaveNonnegCost where
  val x := if x ≤ 0 then 0 else c + s * x
  zero_eq := by simp
  nonneg x hx := by
    split_ifs
    · exact le_rfl
    · linarith [mul_nonneg hs hx]
  mono x y hx hxy := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [mul_nonneg hs (le_trans hx hxy)]
    · exfalso; linarith
    · linarith [mul_le_mul_of_nonneg_left hxy hs]
  concave x y t hx hy ht0 ht1 := by
    have hsplit : ∀ z : ℚ, (if z ≤ 0 then (0 : ℚ) else c + s * z) =
        (fixedChargeCost c hc).val z + (linearCost s hs).val z := by
      intro z
      dsimp [fixedChargeCost, linearCost]
      split_ifs <;> ring
    rw [hsplit, hsplit, hsplit]
    have h1 := (fixedChargeCost c hc).concave x y t hx hy ht0 ht1
    have h2 := (linearCost s hs).concave x y t hx hy ht0 ht1
    linarith

/-- Discrete link-installation cost `x ↦ c * ⌈x / u⌉` for one cable of capacity `u > 0`
and unit cost `c ≥ 0` (subadditive, though not concave). -/
def cableCeilingCost (u c : ℚ) (hu : 0 < u) (hc : 0 ≤ c) : SubadditiveCost where
  val x := if x ≤ 0 then 0 else c * (Nat.ceil (x / u) : ℚ)
  zero_eq := by simp
  nonneg x _ := by
    split_ifs
    · exact le_rfl
    · positivity
  mono x y hx hxy := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · positivity
    · exfalso; linarith
    · apply mul_le_mul_of_nonneg_left _ hc
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hxy (le_of_lt hu))
  subadd x y hx hy := by
    by_cases hx0 : x ≤ 0
    · have hxz : x = 0 := le_antisymm hx0 hx
      subst hxz; simp
    · by_cases hy0 : y ≤ 0
      · have hyz : y = 0 := le_antisymm hy0 hy
        subst hyz; simp
      · have hpos : ¬ (x + y ≤ 0) := by linarith
        simp only [hx0, hy0, hpos, ↓reduceIte]
        have hdiv : (x + y) / u = x / u + y / u := by ring
        have hceil : Nat.ceil ((x + y) / u) ≤ Nat.ceil (x / u) + Nat.ceil (y / u) := by
          rw [hdiv]
          exact Nat.ceil_add_le (x / u) (y / u)
        have hceil_q : (Nat.ceil ((x + y) / u) : ℚ) ≤
            (Nat.ceil (x / u) : ℚ) + (Nat.ceil (y / u) : ℚ) := by
          exact_mod_cast hceil
        calc c * (Nat.ceil ((x + y) / u) : ℚ)
            ≤ c * ((Nat.ceil (x / u) : ℚ) + (Nat.ceil (y / u) : ℚ)) :=
              mul_le_mul_of_nonneg_left hceil_q hc
          _ = c * (Nat.ceil (x / u) : ℚ) + c * (Nat.ceil (y / u) : ℚ) := by ring

/-- Cable specification `(cap, cost)` with positive capacity and nonnegative cost. -/
structure CableSpec where
  -- Capacity of one cable copy.
  cap : ℚ
  -- Purchase cost of one cable copy.
  cost : ℚ
  -- Capacity is strictly positive.
  cap_pos : 0 < cap
  -- Cost is nonnegative.
  cost_nonneg : 0 ≤ cost

/-- Concave buy-or-rent linearization envelope of a finite family of cables:
`min_j (c_j + (c_j / u_j) * x)` for `x > 0` and `0` for `x ≤ 0`. -/
def cableConcaveEnvelope {k : ℕ} (hk : 0 < k) (cables : Fin k → CableSpec) :
    ConcaveNonnegCost :=
  minConcaveCost hk fun j =>
    fixedPlusLinearCost (cables j).cost ((cables j).cost / (cables j).cap)
      (cables j).cost_nonneg (div_nonneg (cables j).cost_nonneg (le_of_lt (cables j).cap_pos))

/-- Concrete superadditive quadratic cost `f(x) = x^2` breaks subadditivity, breaks doubling,
and causes a `3 > 3 / 2` (`2x`) aggregation blowup on two unit demands over a shared trunk
of length `3 / 4`. -/
theorem superadditive_square_failure_witness :
    let f : ℚ → ℚ := fun x => x ^ 2
    (f 1 + f 1 < f (1 + 1)) ∧
    (2 * f 1 < f 2) ∧
    ((3 / 4 : ℚ) * (f 1 + f 1) = (3 / 2 : ℚ) ∧
      (3 / 4 : ℚ) * f (1 + 1) = (3 : ℚ) ∧
      (3 / 2 : ℚ) < (3 : ℚ)) ∧
    (∀ k : ℕ, 2 ≤ k → (k : ℚ) * ((3 / 4 : ℚ) * f 1) < (3 / 4 : ℚ) * f (k : ℚ)) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro k hk
  have hk_q : (2 : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk
  nlinarith

/-! ## Section 2: `Awerbuch–Azar '97` `f ≤ g ≤ 2 f` Subadditive Concave-Linearization -/

/-- A geometric `α`-scale capacity grid `0 < u 0 < u 1 < ... < u (α-1)` satisfying the doubling
bound `u (i + 1) ≤ 2 * u i`. -/
structure DoublingCapacityGrid (α : ℕ) where
  -- At least one scale exists.
  alpha_pos : 0 < α
  -- Capacity thresholds indexed by `Fin α`.
  u : Fin α → ℚ
  -- Smallest capacity scale is positive.
  u_zero_pos : 0 < u ⟨0, alpha_pos⟩
  -- Grid points strictly increase.
  strict_mono : ∀ i j : Fin α, i < j → u i < u j
  -- Adjacent scales grow by at most a factor of `2`.
  doubling : ∀ (i : ℕ) (hi : i + 1 < α),
    u ⟨i + 1, hi⟩ ≤ 2 * u ⟨i, Nat.lt_of_succ_lt hi⟩

/-- Every capacity threshold in a `DoublingCapacityGrid` is strictly positive. -/
theorem DoublingCapacityGrid.u_pos {α : ℕ} (G : DoublingCapacityGrid α) (i : Fin α) :
    0 < G.u i := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi : i = ⟨0, G.alpha_pos⟩ := Fin.ext h0
    rw [hi]; exact G.u_zero_pos
  · exact lt_trans G.u_zero_pos (G.strict_mono ⟨0, G.alpha_pos⟩ i hpos)

/-- Minimal grid index `j` satisfying `x ≤ G.u j` over `Fin α` (defaults to `α - 1` above range). -/
def ceilingGridIdx {α : ℕ} (G : DoublingCapacityGrid α) (x : ℚ) : Fin α :=
  let s := Finset.univ.filter fun j : Fin α => x ≤ G.u j
  if h : s.Nonempty then s.min' h
  else ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩

/-- When `x ≤ G.u (α - 1)`, `ceilingGridIdx G x` returns the minimal `j` with `x ≤ G.u j`. -/
theorem ceilingGridIdx_spec {α : ℕ} (G : DoublingCapacityGrid α) (x : ℚ)
    (hx_top : x ≤ G.u ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩) :
    x ≤ G.u (ceilingGridIdx G x) ∧
    ∀ k : Fin α, k < ceilingGridIdx G x → G.u k < x := by
  let s := Finset.univ.filter fun j : Fin α => x ≤ G.u j
  have hex : s.Nonempty :=
    ⟨⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_top⟩⟩
  have hdef : ceilingGridIdx G x = s.min' hex := by
    unfold ceilingGridIdx
    dsimp only
    split_ifs with hs
    · rfl
    · exact absurd hex hs
  rw [hdef]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem s hex)).2, fun k hk => ?_⟩
  by_contra hge
  push Not at hge
  have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hle := Finset.min'_le s k hk_mem
  exact absurd hk (not_lt.mpr hle)

/-- **`Awerbuch–Azar '97` `α`-Scale Subadditive Doubling Step Envelope:**
approximates a monotone subadditive cost function `f` by evaluating `f` only at the `α` grid
scales `G.u`. -/
def doublingStepEnvelope (f : SubadditiveCost) {α : ℕ} (G : DoublingCapacityGrid α)
    (x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else f.val (G.u (ceilingGridIdx G x))

/-- **`Awerbuch–Azar '97` `f ≤ g ≤ 2 f` Subadditive Doubling Envelope Theorem
(`aa97_subadditive_doubling_envelope_sandwich`):**
For every monotone subadditive `f` and every `x` in the `α`-scale range `[G.u 0, G.u (α - 1)]`,
`f(x) ≤ doublingStepEnvelope f G x ≤ 2 * f(x)`. -/
theorem aa97_subadditive_doubling_envelope_sandwich (f : SubadditiveCost)
    {α : ℕ} (G : DoublingCapacityGrid α) {x : ℚ}
    (hx_bot : G.u ⟨0, G.alpha_pos⟩ ≤ x)
    (hx_top : x ≤ G.u ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩) :
    f.val x ≤ doublingStepEnvelope f G x ∧ doublingStepEnvelope f G x ≤ 2 * f.val x := by
  have hx_pos : 0 < x := lt_of_lt_of_le G.u_zero_pos hx_bot
  have hx_not : ¬ (x ≤ 0) := not_le.mpr hx_pos
  simp only [doublingStepEnvelope, hx_not, ↓reduceIte]
  obtain ⟨hj_ge, hj_min⟩ := ceilingGridIdx_spec G x hx_top
  let j := ceilingGridIdx G x
  refine ⟨f.mono x (G.u j) (le_of_lt hx_pos) hj_ge, ?_⟩
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hju : G.u j = G.u ⟨0, G.alpha_pos⟩ := by
      congr 1; exact Fin.ext hj0
    have hx_le : G.u j ≤ x := hju ▸ hx_bot
    have hfx : f.val (G.u j) ≤ f.val x := f.mono (G.u j) x (le_of_lt (G.u_pos j)) hx_le
    have hfx0 := f.nonneg x (le_of_lt hx_pos)
    linarith
  · have hpred_lt : j.val - 1 < α := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    let prev : Fin α := ⟨j.val - 1, hpred_lt⟩
    have hprev_lt_j : prev < j := by
      change prev.val < j.val; dsimp [prev]; omega
    have hprev_lt_x : G.u prev < x := hj_min prev hprev_lt_j
    have hj_succ : prev.val + 1 = j.val := by dsimp [prev]; omega
    have hdoub : G.u j ≤ 2 * G.u prev := by
      have hj_eq : j = ⟨prev.val + 1, hj_succ.symm ▸ j.isLt⟩ := Fin.ext hj_succ.symm
      rw [hj_eq]
      exact G.doubling prev.val (hj_succ.symm ▸ j.isLt)
    have hle_2x : G.u j ≤ 2 * x := by linarith
    have hm := f.mono (G.u j) (2 * x) (le_of_lt (G.u_pos j)) hle_2x
    have hsa := f.subadd x x (le_of_lt hx_pos) (le_of_lt hx_pos)
    have h2x : x + x = 2 * x := by ring
    rw [h2x] at hsa
    linarith

/-- Piecewise-linear chord value interpolating `(G.u prev, f(G.u prev))` and
`(G.u j, f(G.u j))` on each doubling bracket. -/
noncomputable def pwlLowerEnvelope (f : ConcaveNonnegCost) {α : ℕ} (G : DoublingCapacityGrid α)
    (x : ℚ) : ℚ :=
  if x ≤ 0 then 0
  else if x ≤ G.u ⟨0, G.alpha_pos⟩ then (f.val (G.u ⟨0, G.alpha_pos⟩) / G.u ⟨0, G.alpha_pos⟩) * x
  else
    let j := ceilingGridIdx G x
    if j.val = 0 then f.val (G.u j)
    else
      let prev : Fin α := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      let t : ℚ := (x - G.u prev) / (G.u j - G.u prev)
      (1 - t) * f.val (G.u prev) + t * f.val (G.u j)

/-- **`Awerbuch–Azar '97` `f ≤ g ≤ 2 f` Concave Piecewise-Linearization Theorem
(`aa97_concave_linearization_two_approx`):**
Defining `g(x) = 2 * pwlLowerEnvelope f G x` yields a piecewise-linear concave approximation
satisfying `f(x) ≤ g(x) ≤ 2 * f(x)` across the entire `α`-scale range `[G.u 0, G.u (α - 1)]`. -/
theorem aa97_concave_linearization_two_approx (f : ConcaveNonnegCost)
    {α : ℕ} (G : DoublingCapacityGrid α) {x : ℚ}
    (hx_bot : G.u ⟨0, G.alpha_pos⟩ ≤ x)
    (hx_top : x ≤ G.u ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩) :
    let g : ℚ → ℚ := fun y => 2 * pwlLowerEnvelope f G y
    f.val x ≤ g x ∧ g x ≤ 2 * f.val x := by
  intro g
  have hx_pos : 0 < x := lt_of_lt_of_le G.u_zero_pos hx_bot
  have hx_not0 : ¬ (x ≤ 0) := not_le.mpr hx_pos
  obtain ⟨hj_ge, hj_min⟩ := ceilingGridIdx_spec G x hx_top
  let j := ceilingGridIdx G x
  by_cases hx_eq0 : x ≤ G.u ⟨0, G.alpha_pos⟩
  · have hx_val : x = G.u ⟨0, G.alpha_pos⟩ := le_antisymm hx_eq0 hx_bot
    have hpwl : pwlLowerEnvelope f G x = f.val x := by
      simp only [pwlLowerEnvelope, hx_not0, ↓reduceIte, hx_eq0]
      have hu0_ne : G.u ⟨0, G.alpha_pos⟩ ≠ 0 := ne_of_gt G.u_zero_pos
      rw [hx_val]
      field_simp [hu0_ne]
    dsimp [g]
    rw [hpwl]
    have hf0 := f.nonneg x (le_of_lt hx_pos)
    exact ⟨by linarith, by linarith⟩
  · have hj_ne0 : j.val ≠ 0 := by
      intro h0
      have hj_eq : j = ⟨0, G.alpha_pos⟩ := Fin.ext h0
      exact hx_eq0 (hj_eq ▸ hj_ge)
    let prev : Fin α := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hprev_lt_j : prev < j := by
      change prev.val < j.val; dsimp [prev]; omega
    have hprev_lt_x : G.u prev < x := hj_min prev hprev_lt_j
    have hden_pos : 0 < G.u j - G.u prev := sub_pos.mpr (G.strict_mono prev j hprev_lt_j)
    let t : ℚ := (x - G.u prev) / (G.u j - G.u prev)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden_pos)
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have harg : (1 - t) * G.u prev + t * G.u j = x := by
      dsimp [t]; field_simp [ne_of_gt hden_pos]; ring
    have hpwl_eq : pwlLowerEnvelope f G x = (1 - t) * f.val (G.u prev) + t * f.val (G.u j) := by
      simp only [pwlLowerEnvelope, hx_not0, ↓reduceIte, hx_eq0, j, hj_ne0, prev, t]
    have hpwl_le_f : pwlLowerEnvelope f G x ≤ f.val x := by
      rw [hpwl_eq]
      have hc := f.concave (G.u prev) (G.u j) t (le_of_lt (G.u_pos prev))
        (le_of_lt (G.u_pos j)) ht0 ht1
      rwa [harg] at hc
    have hmono_prev : f.val (G.u prev) ≤ pwlLowerEnvelope f G x := by
      rw [hpwl_eq]
      have hfu : f.val (G.u prev) ≤ f.val (G.u j) :=
        f.mono (G.u prev) (G.u j) (le_of_lt (G.u_pos prev))
          (le_of_lt (G.strict_mono prev j hprev_lt_j))
      nlinarith
    have hj_succ : prev.val + 1 = j.val := by dsimp [prev]; omega
    have hdoub : G.u j ≤ 2 * G.u prev := by
      have hj_eq : j = ⟨prev.val + 1, hj_succ.symm ▸ j.isLt⟩ := Fin.ext hj_succ.symm
      rw [hj_eq]
      exact G.doubling prev.val (hj_succ.symm ▸ j.isLt)
    have hx_le_2prev : x ≤ 2 * G.u prev := le_trans hj_ge hdoub
    have hf_le_2prev : f.val x ≤ f.val (2 * G.u prev) :=
      f.mono x (2 * G.u prev) (le_of_lt hx_pos) hx_le_2prev
    have hf_sub : f.val (2 * G.u prev) ≤ 2 * f.val (G.u prev) := by
      have hsa := concave_implies_subadditive f (G.u prev) (G.u prev)
        (le_of_lt (G.u_pos prev)) (le_of_lt (G.u_pos prev))
      have h2u : G.u prev + G.u prev = 2 * G.u prev := by ring
      rw [h2u] at hsa
      linarith
    dsimp [g]
    exact ⟨by linarith, by linarith⟩

/-- Two-piece linear max-cable envelope `min_{j : Fin α} max(f(u_j), (f(u_j)/u_j) * x)`
for a monotone concave cost function `f`. -/
def aa97MaxCableEnvelope (f : ConcaveNonnegCost) {α : ℕ} (G : DoublingCapacityGrid α)
    (x : ℚ) : ℚ :=
  if x ≤ 0 then 0
  else
    (Finset.univ.image fun j : Fin α =>
      max (f.val (G.u j)) ((f.val (G.u j) / G.u j) * x)).min'
      (Finset.image_nonempty.mpr ⟨⟨0, G.alpha_pos⟩, Finset.mem_univ _⟩)

/-- For any monotone concave `f` (`f(0) = 0`) and any `u > 0`, `f(x) ≤ max(f(u), (f(u)/u) * x)`
for all `x ≥ 0`. -/
theorem concave_le_max_cable_piece (f : ConcaveNonnegCost) {u x : ℚ}
    (hu : 0 < u) (hx : 0 ≤ x) :
    f.val x ≤ max (f.val u) ((f.val u / u) * x) := by
  by_cases hxu : x ≤ u
  · exact le_trans (f.mono x u hx hxu) (le_max_left _ _)
  · have hux : u < x := lt_of_not_ge hxu
    have hx_pos : 0 < x := lt_trans hu hux
    let t : ℚ := u / x
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hu) (le_of_lt hx_pos)
    have ht1 : t ≤ 1 := (div_le_one hx_pos).mpr (le_of_lt hux)
    have hc := f.concave 0 x t le_rfl hx ht0 ht1
    have harg : (1 - t) * 0 + t * x = u := by
      dsimp [t]; field_simp [ne_of_gt hx_pos]; ring
    rw [harg, f.zero_eq, mul_zero, zero_add] at hc
    have hfx_le : f.val x ≤ (f.val u / u) * x := by
      have hmul := mul_le_mul_of_nonneg_right hc (div_nonneg (le_of_lt hx_pos) (le_of_lt hu))
      have h1 : t * f.val x * (x / u) = f.val x := by
        dsimp [t]; field_simp [ne_of_gt hu, ne_of_gt hx_pos]
      have h2 : f.val u * (x / u) = (f.val u / u) * x := by ring
      rw [h1, h2] at hmul
      exact hmul
    exact le_trans hfx_le (le_max_right _ _)

/-- **`Awerbuch–Azar '97` Two-Piece Max-Cable Sandwich (`aa97_max_cable_envelope_sandwich`):**
For every monotone concave `f` (`f 0 = 0`) and `x ∈ [G.u 0, G.u (α - 1)]`,
`f(x) ≤ aa97MaxCableEnvelope f G x ≤ 2 * f(x)`. -/
theorem aa97_max_cable_envelope_sandwich (f : ConcaveNonnegCost)
    {α : ℕ} (G : DoublingCapacityGrid α) {x : ℚ}
    (hx_bot : G.u ⟨0, G.alpha_pos⟩ ≤ x)
    (hx_top : x ≤ G.u ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩) :
    f.val x ≤ aa97MaxCableEnvelope f G x ∧ aa97MaxCableEnvelope f G x ≤ 2 * f.val x := by
  have hx_pos : 0 < x := lt_of_lt_of_le G.u_zero_pos hx_bot
  have hx_not : ¬ (x ≤ 0) := not_le.mpr hx_pos
  simp only [aa97MaxCableEnvelope, hx_not, ↓reduceIte]
  constructor
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact concave_le_max_cable_piece f (G.u_pos j) (le_of_lt hx_pos)
  · obtain ⟨hj_ge, hj_min⟩ := ceilingGridIdx_spec G x hx_top
    let j := ceilingGridIdx G x
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, G.alpha_pos⟩ := Fin.ext hj0
      have hux : G.u j ≤ x := hj_eq ▸ hx_bot
      have hxu : x = G.u j := le_antisymm hj_ge hux
      have hle : (Finset.univ.image fun i : Fin α =>
          max (f.val (G.u i)) ((f.val (G.u i) / G.u i) * x)).min' _ ≤
          max (f.val (G.u j)) ((f.val (G.u j) / G.u j) * x) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hval : (f.val (G.u j) / G.u j) * x = f.val x := by
        rw [hxu]; field_simp [ne_of_gt (G.u_pos j)]
      have hmax_eq : max (f.val (G.u j)) ((f.val (G.u j) / G.u j) * x) = f.val x := by
        rw [hval, hxu, max_self]
      have hf0 := f.nonneg x (le_of_lt hx_pos)
      linarith
    · let prev : Fin α := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hprev_lt_j : prev < j := by
        change prev.val < j.val; dsimp [prev]; omega
      have hprev_lt_x : G.u prev < x := hj_min prev hprev_lt_j
      have hj_succ : prev.val + 1 = j.val := by dsimp [prev]; omega
      have hdoub : G.u j ≤ 2 * G.u prev := by
        have hj_eq : j = ⟨prev.val + 1, hj_succ.symm ▸ j.isLt⟩ := Fin.ext hj_succ.symm
        rw [hj_eq]
        exact G.doubling prev.val (hj_succ.symm ▸ j.isLt)
      have hx_le_2prev : x ≤ 2 * G.u prev := le_trans hj_ge hdoub
      have hprev_le_x : G.u prev ≤ x := le_of_lt hprev_lt_x
      have hf_prev_le : f.val (G.u prev) ≤ f.val x :=
        f.mono (G.u prev) x (le_of_lt (G.u_pos prev)) hprev_le_x
      have hslope_le : (f.val (G.u prev) / G.u prev) * x ≤ 2 * f.val x := by
        have h1 : (f.val (G.u prev) / G.u prev) * x ≤
            (f.val (G.u prev) / G.u prev) * (2 * G.u prev) :=
          mul_le_mul_of_nonneg_left hx_le_2prev
            (div_nonneg (f.nonneg _ (le_of_lt (G.u_pos prev))) (le_of_lt (G.u_pos prev)))
        have h2 : (f.val (G.u prev) / G.u prev) * (2 * G.u prev) = 2 * f.val (G.u prev) := by
          field_simp [ne_of_gt (G.u_pos prev)]
        linarith
      have hmax_le : max (f.val (G.u prev)) ((f.val (G.u prev) / G.u prev) * x) ≤ 2 * f.val x := by
        apply max_le
        · have hf0 := f.nonneg x (le_of_lt hx_pos)
          linarith
        · exact hslope_le
      have hmem := Finset.min'_le
        (Finset.univ.image fun i : Fin α =>
          max (f.val (G.u i)) ((f.val (G.u i) / G.u i) * x))
        (max (f.val (G.u prev)) ((f.val (G.u prev) / G.u prev) * x))
        (Finset.mem_image.mpr ⟨prev, Finset.mem_univ _, rfl⟩)
      exact le_trans hmem hmax_le

/-- Concrete rational witness verifying `f ≤ g ≤ 2 f` on `f(x) = min(x, 1 + (x-1)/2, 3/2 + (x-2)/4)`
over `u = [1, 2, 4]` at intermediate flows `x = 3/2` and `x = 3`. -/
theorem aa97_rational_concave_witness :
    let uGrid : DoublingCapacityGrid 3 :=
      { alpha_pos := by decide
        u := ![1, 2, 4]
        u_zero_pos := by norm_num
        strict_mono := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> (simp_all; try norm_num)
        doubling := by
          intro i hi
          rcases i with _ | _ | _
          · norm_num
          · norm_num
          · omega }
    let f1 : ConcaveNonnegCost := linearCost 1 (by norm_num)
    let f2 : ConcaveNonnegCost := fixedPlusLinearCost (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    let f3 : ConcaveNonnegCost := fixedPlusLinearCost 1 (1 / 4) (by norm_num) (by norm_num)
    let f : ConcaveNonnegCost := minConcaveCost (by decide : 0 < 3) ![f1, f2, f3]
    (f.val (3 / 2) ≤ aa97MaxCableEnvelope f uGrid (3 / 2) ∧
      aa97MaxCableEnvelope f uGrid (3 / 2) ≤ 2 * f.val (3 / 2)) ∧
    (f.val 3 ≤ aa97MaxCableEnvelope f uGrid 3 ∧
      aa97MaxCableEnvelope f uGrid 3 ≤ 2 * f.val 3) := by
  intro uGrid f1 f2 f3 f
  exact ⟨aa97_max_cable_envelope_sandwich f uGrid (by dsimp [uGrid]; norm_num)
      (by dsimp [uGrid]; norm_num),
    aa97_max_cable_envelope_sandwich f uGrid (by dsimp [uGrid]; norm_num)
      (by dsimp [uGrid]; norm_num)⟩

/-! ## Section 3: `Awerbuch–Azar '97` Parametric `O(α)` Tree Reduction -/

/-- Weighted undirected edge in a Buy-at-Bulk network on `Fin n`. -/
structure BBEdge (n : ℕ) where
  -- First endpoint.
  u : Fin n
  -- Second endpoint.
  v : Fin n
  -- Nonnegative physical edge length.
  len : ℚ
  -- Length is nonnegative.
  len_nonneg : 0 ≤ len

/-- Finite undirected Buy-at-Bulk graph on `n` vertices. -/
structure BBGraph (n : ℕ) where
  -- List of edges.
  edges : List (BBEdge n)

/-- Demand pair `(src, dst, amt)` requesting nonnegative flow `amt` from `src` to `dst`. -/
structure BBDemand (n : ℕ) where
  -- Source vertex.
  src : Fin n
  -- Destination vertex.
  dst : Fin n
  -- Nonnegative demand magnitude.
  amt : ℚ
  -- Demand is nonnegative.
  amt_nonneg : 0 ≤ amt

/-- Valid undirected edge walk connecting `a` to `b` in `G`. -/
def isWalkBetween {n : ℕ} (G : BBGraph n) : Fin n → Fin n → List (Fin G.edges.length) → Prop
  | a, b, [] => a = b
  | a, b, eIdx :: rest =>
    let e := G.edges.get eIdx
    (e.u = a ∧ isWalkBetween G e.v b rest) ∨ (e.v = a ∧ isWalkBetween G e.u b rest)

/-- Weighted path decomposition routing a demand `d` across valid walks in `G`. -/
structure DemandPathFlow {n : ℕ} (G : BBGraph n) (d : BBDemand n) where
  -- List of `(flow_weight, edge_walk)` components.
  paths : List (ℚ × List (Fin G.edges.length))
  -- Every path carries nonnegative flow.
  weights_nonneg : ∀ p ∈ paths, 0 ≤ p.1
  -- Flow weights sum to the full demand `d.amt`.
  total_flow : (paths.map Prod.fst).sum = d.amt
  -- Every path is a valid `d.src`-to-`d.dst` walk in `G`.
  paths_valid : ∀ p ∈ paths, isWalkBetween G d.src d.dst p.2

/-- Total flow load induced on edge `eIdx` by a multicommodity path routing. -/
def routingEdgeLoad {n : ℕ} {G : BBGraph n} {k : ℕ} {demands : Fin k → BBDemand n}
    (R : ∀ i : Fin k, DemandPathFlow G (demands i)) (eIdx : Fin G.edges.length) : ℚ :=
  ∑ i : Fin k, ((R i).paths.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum

/-- Total edge load is nonnegative. -/
theorem routingEdgeLoad_nonneg {n : ℕ} {G : BBGraph n} {k : ℕ} {demands : Fin k → BBDemand n}
    (R : ∀ i : Fin k, DemandPathFlow G (demands i)) (eIdx : Fin G.edges.length) :
    0 ≤ routingEdgeLoad R eIdx := by
  unfold routingEdgeLoad
  apply Finset.sum_nonneg
  intro i _
  have hmap : ∀ l : List (ℚ × List (Fin G.edges.length)),
      (∀ p ∈ l, 0 ≤ p.1) →
      0 ≤ (l.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : 0 ≤ a.1 := hl a List.mem_cons_self
      have h1 : 0 ≤ (if eIdx ∈ a.2 then a.1 else 0) := by split_ifs <;> linarith
      have h2 := ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
      linarith
  exact hmap (R i).paths (R i).weights_nonneg

/-- Total Buy-at-Bulk objective `∑_e len(e) * f(load(e))` of routing `R` in `G`. -/
def bbGraphCost {n : ℕ} (G : BBGraph n) (f : SubadditiveCost) {k : ℕ}
    {demands : Fin k → BBDemand n} (R : ∀ i : Fin k, DemandPathFlow G (demands i)) : ℚ :=
  ∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len * f.val (routingEdgeLoad R eIdx)

/-- A finite rooted tree on `Fin n` where every non-root vertex `v` carries one parent edge
`{v, parent v}` of length `edgeLen v ≥ 0`, with acyclic depth decrease `depth (parent v) < depth v`. -/
structure RootedTree (n : ℕ) where
  -- Nonempty vertex set.
  n_pos : 0 < n
  -- Designated tree root.
  root : Fin n
  -- Parent pointer (`parent root = root`).
  parent : Fin n → Fin n
  -- Depth function witnessing acyclicity.
  depth : Fin n → ℕ
  -- Root maps to itself.
  parent_root : parent root = root
  -- Every non-root vertex strictly decreases depth toward the root.
  depth_parent_lt : ∀ v, v ≠ root → depth (parent v) < depth v
  -- Nonnegative length of edge `{v, parent v}` (`0` at root).
  edgeLen : Fin n → ℚ
  -- Edge lengths are nonnegative.
  edgeLen_nonneg : ∀ v, 0 ≤ edgeLen v
  -- Root self-loop carries zero length.
  edgeLen_root : edgeLen root = 0

/-- Ancestor edge-vertex set from `v` up to (excluding) `T.root`, computed by recursion on
`T.depth v`. Each `w ∈ ancestors T v` represents the tree edge `{w, T.parent w}`. -/
def ancestors {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  if h : v = T.root then ∅
  else
    have : T.depth (T.parent v) < T.depth v := T.depth_parent_lt v h
    insert v (ancestors T (T.parent v))
termination_by T.depth v

/-- The root has empty ancestor set, and for `v ≠ root` the ancestor set inserts `v`. -/
theorem ancestors_eq_insert {n : ℕ} (T : RootedTree n) (v : Fin n) (hv : v ≠ T.root) :
    ancestors T v = insert v (ancestors T (T.parent v)) := by
  rw [ancestors]
  split_ifs with h
  · exact absurd h hv
  · rfl

/-- The root itself never belongs to `ancestors T v`. -/
theorem root_not_mem_ancestors {n : ℕ} (T : RootedTree n) (v : Fin n) :
    T.root ∉ ancestors T v := by
  by_cases hv : v = T.root
  · subst hv; rw [ancestors]; simp
  · have : T.depth (T.parent v) < T.depth v := T.depth_parent_lt v hv
    rw [ancestors_eq_insert T v hv, Finset.mem_insert]
    rintro (rfl | hm)
    · exact hv rfl
    · exact root_not_mem_ancestors T (T.parent v) hm
termination_by T.depth v

/-- Unique simple-path edge set between `s` and `t` in `T`, defined as `symmDiff` of
ancestor sets. -/
def treePathEdges {n : ℕ} (T : RootedTree n) (s t : Fin n) : Finset (Fin n) :=
  symmDiff (ancestors T s) (ancestors T t)

/-- Tree edge `{x, T.parent x}` has identical ancestor symmetric difference `{x}` (for `x ≠ root`,
empty if `x = root`). -/
theorem treePathEdges_parent_edge {n : ℕ} (T : RootedTree n) (x : Fin n) :
    treePathEdges T x (T.parent x) ⊆ ({x} : Finset (Fin n)) := by
  by_cases hx : x = T.root
  · subst hx
    rw [T.parent_root, treePathEdges, symmDiff_self]
    exact Finset.empty_subset _
  · unfold treePathEdges
    rw [ancestors_eq_insert T x hx]
    intro w hw
    simp only [Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton] at hw ⊢
    rcases hw with ⟨rfl | h1, h2⟩ | ⟨h1, h2⟩
    · rfl
    · exact absurd h1 h2
    · exact absurd h1 (fun h => h2 (Or.inr h))

/-- Triangle inclusion for `symmDiff` path edge sets: `path(a, c) ⊆ path(a, b) ∪ path(b, c)`. -/
theorem treePathEdges_triangle {n : ℕ} (T : RootedTree n) (a b c : Fin n) :
    treePathEdges T a c ⊆ treePathEdges T a b ∪ treePathEdges T b c := by
  unfold treePathEdges
  intro w hw
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hw ⊢
  by_cases hb : w ∈ ancestors T b
  · rcases hw with ⟨ha, hc⟩ | ⟨hc, ha⟩
    · exact Or.inr (Or.inl ⟨hb, hc⟩)
    · exact Or.inl (Or.inr ⟨hb, ha⟩)
  · rcases hw with ⟨ha, hc⟩ | ⟨hc, ha⟩
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr ⟨hc, hb⟩)

/-- Canonical `T`-distance between `u` and `v`: sum of tree edge lengths along `treePathEdges T u v`. -/
def treeDist {n : ℕ} (T : RootedTree n) (u v : Fin n) : ℚ :=
  ∑ w ∈ treePathEdges T u v, T.edgeLen w

/-- Underlying graph of a `RootedTree n`, with one edge `(v, T.parent v)` per vertex `v : Fin n`. -/
def RootedTree.toBBGraph {n : ℕ} (T : RootedTree n) : BBGraph n where
  edges := (List.finRange n).map fun v => ⟨v, T.parent v, T.edgeLen v, T.edgeLen_nonneg v⟩

/-- Exact length and element lookup for `T.toBBGraph.edges`. -/
theorem toBBGraph_edges_length {n : ℕ} (T : RootedTree n) : T.toBBGraph.edges.length = n := by
  simp [RootedTree.toBBGraph]

/-- Exact element lookup in `T.toBBGraph.edges` at `eIdx`. -/
theorem toBBGraph_get {n : ℕ} (T : RootedTree n) (eIdx : Fin T.toBBGraph.edges.length) :
    let v : Fin n := ⟨eIdx.val, Nat.lt_of_lt_of_eq eIdx.isLt (toBBGraph_edges_length T)⟩
    T.toBBGraph.edges.get eIdx = ⟨v, T.parent v, T.edgeLen v, T.edgeLen_nonneg v⟩ := by
  intro v
  have h0 : T.toBBGraph.edges.get eIdx = T.toBBGraph.edges[eIdx.val]'eIdx.isLt := rfl
  rw [h0]
  simp only [RootedTree.toBBGraph, List.getElem_map, List.getElem_finRange]
  rfl

/-- Cut-necessity theorem on `RootedTree`: if `walk` is any valid walk from `a` to `b` in
`T.toBBGraph`, then every tree edge `w ∈ treePathEdges T a b` is traversed by `walk`. -/
theorem rootedTree_walk_covers_path {n : ℕ} (T : RootedTree n) :
    ∀ (a b : Fin n) (walk : List (Fin T.toBBGraph.edges.length)),
      isWalkBetween T.toBBGraph a b walk →
      ∀ w ∈ treePathEdges T a b,
        ∃ eIdx ∈ walk, (T.toBBGraph.edges.get eIdx).u = w := by
  intro a b walk hw w hw_mem
  induction walk generalizing a with
  | nil =>
    simp only [isWalkBetween] at hw
    subst hw
    simp [treePathEdges] at hw_mem
  | cons eIdx rest ih =>
    simp only [isWalkBetween] at hw
    let v : Fin n := ⟨eIdx.val, Nat.lt_of_lt_of_eq eIdx.isLt (toBBGraph_edges_length T)⟩
    have hget := toBBGraph_get T eIdx
    have hedge_u : (T.toBBGraph.edges.get eIdx).u = v := congrArg BBEdge.u hget
    have hedge_v : (T.toBBGraph.edges.get eIdx).v = T.parent v := congrArg BBEdge.v hget
    rcases hw with ⟨hu, hrest⟩ | ⟨hv, hrest⟩
    · rw [hedge_u] at hu; rw [hedge_v] at hrest
      have ha_eq : a = v := hu.symm
      rw [ha_eq] at hw_mem
      have htri := treePathEdges_triangle T v (T.parent v) b
      rcases Finset.mem_union.mp (htri hw_mem) with hstep | htail
      · have hwv : w = v := Finset.mem_singleton.mp (treePathEdges_parent_edge T v hstep)
        exact ⟨eIdx, List.mem_cons_self, hedge_u.trans hwv.symm⟩
      · obtain ⟨e', he'_mem, he'_u⟩ := ih (T.parent v) hrest htail
        exact ⟨e', List.mem_cons_of_mem eIdx he'_mem, he'_u⟩
    · rw [hedge_v] at hv; rw [hedge_u] at hrest
      have ha_eq : a = T.parent v := hv.symm
      rw [ha_eq] at hw_mem
      have htri := treePathEdges_triangle T (T.parent v) v b
      rcases Finset.mem_union.mp (htri hw_mem) with hstep | htail
      · have hsym : treePathEdges T (T.parent v) v = treePathEdges T v (T.parent v) := by
          unfold treePathEdges; exact symmDiff_comm _ _
        rw [hsym] at hstep
        have hwv : w = v := Finset.mem_singleton.mp (treePathEdges_parent_edge T v hstep)
        exact ⟨eIdx, List.mem_cons_self, hedge_u.trans hwv.symm⟩
      · obtain ⟨e', he'_mem, he'_u⟩ := ih v hrest htail
        exact ⟨e', List.mem_cons_of_mem eIdx he'_mem, he'_u⟩

/-- Canonical demand load on tree edge `w` along `treePathEdges T`. -/
def canonicalTreeLoad {n : ℕ} (T : RootedTree n) {k : ℕ} (demands : Fin k → BBDemand n)
    (w : Fin n) : ℚ :=
  ∑ i : Fin k, if w ∈ treePathEdges T (demands i).src (demands i).dst then (demands i).amt else 0

/-- Canonical tree objective `∑_w edgeLen(w) * f(canonicalTreeLoad T demands w)`. -/
def canonicalTreeCost {n : ℕ} (T : RootedTree n) (f : SubadditiveCost) {k : ℕ}
    (demands : Fin k → BBDemand n) : ℚ :=
  ∑ w : Fin n, T.edgeLen w * f.val (canonicalTreeLoad T demands w)

/-- **`Awerbuch–Azar '97` Tree Unique-Path Optimality (`aa97_tree_routing_optimal`):**
On any rooted tree `T`, **every** valid fractional or multi-path routing `R` in `T.toBBGraph`
has Buy-at-Bulk cost at least `canonicalTreeCost T f demands`. -/
theorem aa97_tree_routing_optimal {n : ℕ} (T : RootedTree n) (f : SubadditiveCost)
    {k : ℕ} (demands : Fin k → BBDemand n)
    (R : ∀ i : Fin k, DemandPathFlow T.toBBGraph (demands i)) :
    canonicalTreeCost T f demands ≤ bbGraphCost T.toBBGraph f R := by
  unfold canonicalTreeCost bbGraphCost
  have hlen := toBBGraph_edges_length T
  have hsum_eq :
      ∑ eIdx : Fin T.toBBGraph.edges.length,
        (T.toBBGraph.edges.get eIdx).len * f.val (routingEdgeLoad R eIdx) =
      ∑ w : Fin n, T.edgeLen w * f.val (routingEdgeLoad R ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hlen.symm⟩) := by
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun eIdx => ?_
    have helen : (T.toBBGraph.edges.get eIdx).len =
        T.edgeLen ⟨eIdx.val, Nat.lt_of_lt_of_eq eIdx.isLt hlen⟩ :=
      congrArg BBEdge.len (toBBGraph_get T eIdx)
    rw [helen]
    rfl
  rw [hsum_eq]
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (T.edgeLen_nonneg w)
  apply f.mono
  · apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact (demands i).amt_nonneg
    · exact le_rfl
  · unfold canonicalTreeLoad routingEdgeLoad
    apply Finset.sum_le_sum
    intro i _
    let eW : Fin T.toBBGraph.edges.length := ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hlen.symm⟩
    by_cases hw : w ∈ treePathEdges T (demands i).src (demands i).dst
    · simp only [hw, ↓reduceIte]
      rw [← (R i).total_flow]
      have hsub : ∀ l : List (ℚ × List (Fin T.toBBGraph.edges.length)),
          (∀ p ∈ l, 0 ≤ p.1) →
          (∀ p ∈ l, isWalkBetween T.toBBGraph (demands i).src (demands i).dst p.2) →
          (l.map Prod.fst).sum ≤ (l.map fun p => if eW ∈ p.2 then p.1 else 0).sum := by
        intro l hnn hval
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp_valid := hval p List.mem_cons_self
          obtain ⟨e', he'_mem, he'_u⟩ :=
            rootedTree_walk_covers_path T (demands i).src (demands i).dst p.2 hp_valid w hw
          have he'_eq : e' = eW := by
            have hu_eq : (T.toBBGraph.edges.get e').u =
                ⟨e'.val, Nat.lt_of_lt_of_eq e'.isLt hlen⟩ :=
              congrArg BBEdge.u (toBBGraph_get T e')
            rw [hu_eq] at he'_u
            have hval : e'.val = w.val := congrArg Fin.val he'_u
            exact Fin.ext hval
          rw [he'_eq] at he'_mem
          simp only [he'_mem, ↓reduceIte]
          have htail := ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
            (fun q hq => hval q (List.mem_cons_of_mem p hq))
          linarith
      exact hsub (R i).paths (R i).weights_nonneg (R i).paths_valid
    · simp only [hw, ↓reduceIte]
      have hnn : ∀ l : List (ℚ × List (Fin T.toBBGraph.edges.length)),
          (∀ p ∈ l, 0 ≤ p.1) →
          0 ≤ (l.map fun p => if eW ∈ p.2 then p.1 else 0).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp0 : 0 ≤ p.1 := hl p List.mem_cons_self
          have h1 : 0 ≤ (if eW ∈ p.2 then p.1 else 0) := by split_ifs <;> linarith
          linarith [ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
      exact hnn (R i).paths (R i).weights_nonneg

/-- For any valid walk in `G` from `a` to `b`, every edge `w` of `treePathEdges T a b` lies on
`treePathEdges T e.u e.v` for at least one edge `e` traversed by the walk. -/
theorem graph_walk_covered_by_tree_edges {n : ℕ} (G : BBGraph n) (T : RootedTree n) :
    ∀ (a b : Fin n) (walk : List (Fin G.edges.length)),
      isWalkBetween G a b walk →
      ∀ w ∈ treePathEdges T a b,
        ∃ eIdx ∈ walk, w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v := by
  intro a b walk hw w hw_mem
  induction walk generalizing a with
  | nil =>
    simp only [isWalkBetween] at hw
    subst hw
    simp [treePathEdges] at hw_mem
  | cons eIdx rest ih =>
    simp only [isWalkBetween] at hw
    rcases hw with ⟨hu, hrest⟩ | ⟨hv, hrest⟩
    · have ha_eq : a = (G.edges.get eIdx).u := hu.symm
      rw [ha_eq] at hw_mem
      have htri := treePathEdges_triangle T (G.edges.get eIdx).u (G.edges.get eIdx).v b
      rcases Finset.mem_union.mp (htri hw_mem) with h1 | h2
      · exact ⟨eIdx, List.mem_cons_self, h1⟩
      · obtain ⟨e', he'_mem, he'_w⟩ := ih (G.edges.get eIdx).v hrest h2
        exact ⟨e', List.mem_cons_of_mem eIdx he'_mem, he'_w⟩
    · have ha_eq : a = (G.edges.get eIdx).v := hv.symm
      rw [ha_eq] at hw_mem
      have htri := treePathEdges_triangle T (G.edges.get eIdx).v (G.edges.get eIdx).u b
      rcases Finset.mem_union.mp (htri hw_mem) with h1 | h2
      · have hcomm : treePathEdges T (G.edges.get eIdx).v (G.edges.get eIdx).u =
            treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v := by
          unfold treePathEdges; exact symmDiff_comm _ _
        rw [hcomm] at h1
        exact ⟨eIdx, List.mem_cons_self, h1⟩
      · obtain ⟨e', he'_mem, he'_w⟩ := ih (G.edges.get eIdx).u hrest h2
        exact ⟨e', List.mem_cons_of_mem eIdx he'_mem, he'_w⟩

/-- Subadditivity over a `Finset` sum: `f(∑_{x ∈ s} g x) ≤ ∑_{x ∈ s} f(g x)` for nonnegative `g`. -/
theorem subadd_finset_sum {ι : Type} (f : SubadditiveCost) (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    f.val (∑ x ∈ s, g x) ≤ ∑ x ∈ s, f.val (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f.zero_eq]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s')
    have hs0 : 0 ≤ ∑ x ∈ s', g x := Finset.sum_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have h1 := f.subadd (g a) (∑ x ∈ s', g x) ha0 hs0
    have h2 := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    linarith

/-- Single-tree distortion upper bound: for **any** `RootedTree T` and **any** valid routing `R`
in `G`, `canonicalTreeCost T f demands ≤ ∑ e, f(load_R(e)) * treeDist T e.u e.v`. -/
theorem aa97_single_tree_cost_le_distortion_weighted_opt {n : ℕ} (G : BBGraph n) (T : RootedTree n)
    (f : SubadditiveCost) {k : ℕ} (demands : Fin k → BBDemand n)
    (R : ∀ i : Fin k, DemandPathFlow G (demands i)) :
    canonicalTreeCost T f demands ≤
      ∑ eIdx : Fin G.edges.length,
        f.val (routingEdgeLoad R eIdx) * treeDist T (G.edges.get eIdx).u (G.edges.get eIdx).v := by
  have hload : ∀ w : Fin n,
      canonicalTreeLoad T demands w ≤
        ∑ eIdx : Fin G.edges.length,
          if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
            routingEdgeLoad R eIdx
          else 0 := by
    intro w
    unfold canonicalTreeLoad routingEdgeLoad
    have hpull : ∀ eIdx : Fin G.edges.length,
        (if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
          ∑ i : Fin k, ((R i).paths.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum
        else 0) =
        ∑ i : Fin k,
          if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
            ((R i).paths.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum
          else 0 := by
      intro eIdx
      split_ifs
      · rfl
      · simp
    simp_rw [hpull]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    by_cases hw : w ∈ treePathEdges T (demands i).src (demands i).dst
    · simp only [hw, ↓reduceIte]
      rw [← (R i).total_flow]
      have hlist : ∀ l : List (ℚ × List (Fin G.edges.length)),
          (∀ p ∈ l, 0 ≤ p.1) →
          (∀ p ∈ l, isWalkBetween G (demands i).src (demands i).dst p.2) →
          (l.map Prod.fst).sum ≤
            ∑ eIdx : Fin G.edges.length,
              if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                (l.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum
              else 0 := by
        intro l hnn hval
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp_nn : 0 ≤ p.1 := hnn p List.mem_cons_self
          have hp_val := hval p List.mem_cons_self
          obtain ⟨e', he'_mem, he'_w⟩ :=
            graph_walk_covered_by_tree_edges G T (demands i).src (demands i).dst p.2 hp_val w hw
          have hstep : p.1 ≤
              ∑ eIdx : Fin G.edges.length,
                if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                  if eIdx ∈ p.2 then p.1 else 0
                else 0 := by
            let g : Fin G.edges.length → ℚ := fun eIdx =>
              if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                if eIdx ∈ p.2 then p.1 else 0
              else 0
            have hsingle : p.1 = g e' := by
              simp only [g, he'_w, he'_mem, ↓reduceIte]
            have hle_sum : g e' ≤ ∑ eIdx : Fin G.edges.length, g eIdx :=
              Finset.single_le_sum (fun eIdx _ => by dsimp [g]; split_ifs <;> linarith)
                (Finset.mem_univ e')
            exact le_trans (le_of_eq hsingle) hle_sum
          have htail := ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
            (fun q hq => hval q (List.mem_cons_of_mem p hq))
          have hsplit :
              (∑ eIdx : Fin G.edges.length,
                if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                  (if eIdx ∈ p.2 then p.1 else 0) +
                    (ps.map fun q => if eIdx ∈ q.2 then q.1 else 0).sum
                else 0) =
              (∑ eIdx : Fin G.edges.length,
                if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                  if eIdx ∈ p.2 then p.1 else 0
                else 0) +
              (∑ eIdx : Fin G.edges.length,
                if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                  (ps.map fun q => if eIdx ∈ q.2 then q.1 else 0).sum
                else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro eIdx _
            split_ifs <;> ring
          rw [hsplit]
          linarith
      exact hlist (R i).paths (R i).weights_nonneg (R i).paths_valid
    · simp only [hw, ↓reduceIte]
      apply Finset.sum_nonneg
      intro eIdx _
      split_ifs
      · have hnn : ∀ l : List (ℚ × List (Fin G.edges.length)),
            (∀ p ∈ l, 0 ≤ p.1) → 0 ≤ (l.map fun p => if eIdx ∈ p.2 then p.1 else 0).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons]
            have hq0 : 0 ≤ q.1 := hl q List.mem_cons_self
            have h1 : 0 ≤ (if eIdx ∈ q.2 then q.1 else 0) := by split_ifs <;> linarith
            linarith [ih (fun r hr => hl r (List.mem_cons_of_mem q hr))]
        exact hnn (R i).paths (R i).weights_nonneg
      · exact le_rfl
  calc canonicalTreeCost T f demands
      = ∑ w : Fin n, T.edgeLen w * f.val (canonicalTreeLoad T demands w) := rfl
    _ ≤ ∑ w : Fin n, T.edgeLen w * f.val (∑ eIdx : Fin G.edges.length,
          if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
            routingEdgeLoad R eIdx else 0) := by
        apply Finset.sum_le_sum
        intro w _
        apply mul_le_mul_of_nonneg_left _ (T.edgeLen_nonneg w)
        apply f.mono
        · unfold canonicalTreeLoad
          apply Finset.sum_nonneg
          intro i _
          split_ifs
          · exact (demands i).amt_nonneg
          · exact le_rfl
        · exact hload w
    _ ≤ ∑ w : Fin n, T.edgeLen w * ∑ eIdx : Fin G.edges.length,
          f.val (if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
            routingEdgeLoad R eIdx else 0) := by
        apply Finset.sum_le_sum
        intro w _
        apply mul_le_mul_of_nonneg_left _ (T.edgeLen_nonneg w)
        apply subadd_finset_sum
        intro eIdx _
        split_ifs
        · exact routingEdgeLoad_nonneg R eIdx
        · exact le_rfl
    _ = ∑ w : Fin n, ∑ eIdx : Fin G.edges.length,
          T.edgeLen w * (if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
            f.val (routingEdgeLoad R eIdx) else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro eIdx _
        split_ifs <;> simp [f.zero_eq]
    _ = ∑ eIdx : Fin G.edges.length,
          f.val (routingEdgeLoad R eIdx) * treeDist T (G.edges.get eIdx).u (G.edges.get eIdx).v := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro eIdx _
        unfold treeDist
        rw [Finset.mul_sum]
        have hpull : ∀ w : Fin n,
            T.edgeLen w *
              (if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
                f.val (routingEdgeLoad R eIdx) else 0) =
            if w ∈ treePathEdges T (G.edges.get eIdx).u (G.edges.get eIdx).v then
              f.val (routingEdgeLoad R eIdx) * T.edgeLen w else 0 := by
          intro w
          split_ifs
          · exact mul_comm _ _
          · exact mul_zero _
        simp_rw [hpull]
        rw [← Finset.sum_filter]
        congr 1
        ext w; simp

/-- Parametric `α`-stretch probabilistic tree-embedding interface (`[W25-A9]` fenced): a finite
probability distribution over dominating `RootedTree n` instances whose expected stretch on every
`G`-edge is at most `α`, and whose tree edges map back to paths in `G` without exceeding `edgeLen`. -/
structure AlphaTreeDist {n : ℕ} (G : BBGraph n) (α : ℚ) where
  -- Number of trees in the finite support.
  numTrees : ℕ
  -- Support is non-empty.
  numTrees_pos : 0 < numTrees
  -- Family of rooted trees on `Fin n`.
  trees : Fin numTrees → RootedTree n
  -- Probability weights summing to `1`.
  prob : Fin numTrees → ℚ
  -- Probabilities are nonnegative.
  prob_nonneg : ∀ t, 0 ≤ prob t
  -- Probabilities sum to `1`.
  prob_sum : ∑ t : Fin numTrees, prob t = 1
  -- Expected tree stretch on every `G`-edge is at most `α`.
  expected_stretch : ∀ eIdx : Fin G.edges.length,
    ∑ t : Fin numTrees, prob t * treeDist (trees t) (G.edges.get eIdx).u (G.edges.get eIdx).v ≤
      α * (G.edges.get eIdx).len
  -- Realization of each tree edge `{v, parent v}` as a walk in `G`.
  liftWalk : Fin numTrees → Fin n → List (Fin G.edges.length)
  -- Each lifted walk connects `v` to `(trees t).parent v`.
  liftWalk_valid : ∀ (t : Fin numTrees) (v : Fin n),
    isWalkBetween G v ((trees t).parent v) (liftWalk t v)
  -- Lifted walk length in `G` does not exceed the tree edge length (domination).
  liftWalk_len_le : ∀ (t : Fin numTrees) (v : Fin n),
    ((liftWalk t v).map fun eIdx => (G.edges.get eIdx).len).sum ≤ (trees t).edgeLen v

/-- **`Awerbuch–Azar '97` Expected Tree Cost `≤ α · OPT_G`
(`aa97_tree_embedding_expected_cost_le_alpha_opt`):**
Given any `α`-stretch tree distribution `D` and any valid routing `R` in `G`, the expected
canonical tree Buy-at-Bulk cost satisfies `𝔼[canonicalTreeCost] ≤ α * bbGraphCost G f R`. -/
theorem aa97_tree_embedding_expected_cost_le_alpha_opt {n : ℕ} (G : BBGraph n) (α : ℚ)
    (D : AlphaTreeDist G α) (f : SubadditiveCost) {k : ℕ} (demands : Fin k → BBDemand n)
    (R : ∀ i : Fin k, DemandPathFlow G (demands i)) :
    ∑ t : Fin D.numTrees, D.prob t * canonicalTreeCost (D.trees t) f demands ≤
      α * bbGraphCost G f R := by
  have hsingle := fun t : Fin D.numTrees =>
    aa97_single_tree_cost_le_distortion_weighted_opt G (D.trees t) f demands R
  calc ∑ t : Fin D.numTrees, D.prob t * canonicalTreeCost (D.trees t) f demands
      ≤ ∑ t : Fin D.numTrees, D.prob t *
          ∑ eIdx : Fin G.edges.length,
            f.val (routingEdgeLoad R eIdx) *
              treeDist (D.trees t) (G.edges.get eIdx).u (G.edges.get eIdx).v := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hsingle t) (D.prob_nonneg t)
    _ = ∑ eIdx : Fin G.edges.length,
          f.val (routingEdgeLoad R eIdx) *
            ∑ t : Fin D.numTrees,
              D.prob t * treeDist (D.trees t) (G.edges.get eIdx).u (G.edges.get eIdx).v := by
        have hexp : ∀ t : Fin D.numTrees,
            D.prob t *
              ∑ eIdx : Fin G.edges.length,
                f.val (routingEdgeLoad R eIdx) *
                  treeDist (D.trees t) (G.edges.get eIdx).u (G.edges.get eIdx).v =
            ∑ eIdx : Fin G.edges.length,
              f.val (routingEdgeLoad R eIdx) *
                (D.prob t * treeDist (D.trees t) (G.edges.get eIdx).u (G.edges.get eIdx).v) := by
          intro t
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro eIdx _; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro eIdx _
        rw [← Finset.mul_sum]
    _ ≤ ∑ eIdx : Fin G.edges.length,
          f.val (routingEdgeLoad R eIdx) * (α * (G.edges.get eIdx).len) := by
        apply Finset.sum_le_sum
        intro eIdx _
        apply mul_le_mul_of_nonneg_left (D.expected_stretch eIdx)
          (f.nonneg _ (routingEdgeLoad_nonneg R eIdx))
    _ = α * bbGraphCost G f R := by
        unfold bbGraphCost
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro eIdx _; ring

/-- Helper: lifting a walk along tree edges `{w, T.parent w}` back to `G` via `D.liftWalk t`,
accumulating `G`-edge loads bounded by `canonicalTreeLoad`. -/
theorem aa97_lifted_tree_cost_le_tree_cost {n : ℕ} (G : BBGraph n) (α : ℚ)
    (D : AlphaTreeDist G α) (f : SubadditiveCost) {k : ℕ} (demands : Fin k → BBDemand n)
    (t : Fin D.numTrees) :
    ∀ gLoad : Fin G.edges.length → ℚ,
      (∀ eIdx, 0 ≤ gLoad eIdx) →
      (∀ eIdx, gLoad eIdx ≤ ∑ w : Fin n,
        if eIdx ∈ D.liftWalk t w then canonicalTreeLoad (D.trees t) demands w else 0) →
      (∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len * f.val (gLoad eIdx)) ≤
        canonicalTreeCost (D.trees t) f demands := by
  intro gLoad hg_nn hg_le
  calc (∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len * f.val (gLoad eIdx))
      ≤ ∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len *
          f.val (∑ w : Fin n,
            if eIdx ∈ D.liftWalk t w then canonicalTreeLoad (D.trees t) demands w else 0) := by
        apply Finset.sum_le_sum
        intro eIdx _
        exact mul_le_mul_of_nonneg_left
          (f.mono _ _ (hg_nn eIdx) (hg_le eIdx)) (G.edges.get eIdx).len_nonneg
    _ ≤ ∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len *
          ∑ w : Fin n,
            f.val (if eIdx ∈ D.liftWalk t w then canonicalTreeLoad (D.trees t) demands w else 0) := by
        apply Finset.sum_le_sum
        intro eIdx _
        apply mul_le_mul_of_nonneg_left _ (G.edges.get eIdx).len_nonneg
        apply subadd_finset_sum
        intro w _
        split_ifs
        · unfold canonicalTreeLoad
          apply Finset.sum_nonneg
          intro i _
          split_ifs
          · exact (demands i).amt_nonneg
          · exact le_rfl
        · exact le_rfl
    _ = ∑ w : Fin n,
          (∑ eIdx : Fin G.edges.length,
            (G.edges.get eIdx).len * (if eIdx ∈ D.liftWalk t w then 1 else 0)) *
            f.val (canonicalTreeLoad (D.trees t) demands w) := by
        have hswap :
            (∑ eIdx : Fin G.edges.length, (G.edges.get eIdx).len *
              ∑ w : Fin n, f.val (if eIdx ∈ D.liftWalk t w then
                canonicalTreeLoad (D.trees t) demands w else 0)) =
            ∑ eIdx : Fin G.edges.length, ∑ w : Fin n,
              ((G.edges.get eIdx).len * (if eIdx ∈ D.liftWalk t w then 1 else 0)) *
                f.val (canonicalTreeLoad (D.trees t) demands w) := by
          apply Finset.sum_congr rfl
          intro eIdx _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          split_ifs
          · ring
          · simp [f.zero_eq]
        rw [hswap, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_mul]
    _ ≤ canonicalTreeCost (D.trees t) f demands := by
        unfold canonicalTreeCost
        apply Finset.sum_le_sum
        intro w _
        have htree_nn : 0 ≤ f.val (canonicalTreeLoad (D.trees t) demands w) := by
          apply f.nonneg
          unfold canonicalTreeLoad
          apply Finset.sum_nonneg
          intro i _
          split_ifs
          · exact (demands i).amt_nonneg
          · exact le_rfl
        apply mul_le_mul_of_nonneg_right _ htree_nn
        have hwalk_sum :
            ∑ eIdx : Fin G.edges.length,
              (G.edges.get eIdx).len * (if eIdx ∈ D.liftWalk t w then (1 : ℚ) else 0) ≤
              ((D.liftWalk t w).map fun eIdx => (G.edges.get eIdx).len).sum := by
          have hsub : ∀ l : List (Fin G.edges.length),
              ∑ eIdx : Fin G.edges.length,
                (if eIdx ∈ l then (G.edges.get eIdx).len else 0) ≤
              (l.map fun eIdx => (G.edges.get eIdx).len).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              have hpt : ∀ eIdx : Fin G.edges.length,
                  (if eIdx ∈ a :: as then (G.edges.get eIdx).len else 0) ≤
                  (if eIdx = a then (G.edges.get a).len else 0) +
                    (if eIdx ∈ as then (G.edges.get eIdx).len else 0) := by
                intro eIdx
                by_cases hea : eIdx = a
                · subst hea
                  by_cases heas : eIdx ∈ as
                  · simp only [List.mem_cons, true_or, heas, ↓reduceIte]
                    linarith [(G.edges.get eIdx).len_nonneg]
                  · simp only [List.mem_cons, true_or, heas, ↓reduceIte, add_zero]
                    exact le_rfl
                · by_cases heas : eIdx ∈ as
                  · simp only [List.mem_cons, hea, heas, or_true, ↓reduceIte, zero_add]
                    exact le_rfl
                  · simp only [List.mem_cons, hea, heas, or_self, ↓reduceIte, add_zero]
                    exact le_rfl
              have hsum_pt := Finset.sum_le_sum fun eIdx (_ : eIdx ∈ Finset.univ) => hpt eIdx
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_pt
              simp only [Finset.mem_univ, ↓reduceIte] at hsum_pt
              linarith
          have heq : (∑ eIdx : Fin G.edges.length,
              (G.edges.get eIdx).len * (if eIdx ∈ D.liftWalk t w then (1 : ℚ) else 0)) =
              ∑ eIdx : Fin G.edges.length,
                if eIdx ∈ D.liftWalk t w then (G.edges.get eIdx).len else 0 := by
            apply Finset.sum_congr rfl
            intro eIdx _
            split_ifs <;> ring
          rw [heq]
          exact hsub (D.liftWalk t w)
        exact le_trans hwalk_sum (D.liftWalk_len_le t w)

/-- **`Awerbuch–Azar '97` Parametric `O(α)` Tree Reduction (`aa97_parametric_o_alpha_approx`):**
For any `α`-stretch tree distribution `D`, there exists a tree `t` in the support of `D` whose
canonical tree Buy-at-Bulk cost is at most `α * bbGraphCost G f R`. -/
theorem aa97_parametric_o_alpha_approx {n : ℕ} (G : BBGraph n) (α : ℚ)
    (D : AlphaTreeDist G α) (f : SubadditiveCost) {k : ℕ} (demands : Fin k → BBDemand n)
    (R : ∀ i : Fin k, DemandPathFlow G (demands i)) :
    ∃ t : Fin D.numTrees,
      canonicalTreeCost (D.trees t) f demands ≤ α * bbGraphCost G f R := by
  have hexp := aa97_tree_embedding_expected_cost_le_alpha_opt G α D f demands R
  by_contra hnone
  push Not at hnone
  have hgt : α * bbGraphCost G f R <
      ∑ t : Fin D.numTrees, D.prob t * canonicalTreeCost (D.trees t) f demands := by
    let B := α * bbGraphCost G f R
    have hprob_pos : ∃ t₀ : Fin D.numTrees, 0 < D.prob t₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ t : Fin D.numTrees, D.prob t ≤ 0 :=
        Finset.sum_nonpos fun t _ => hall t
      linarith [D.prob_sum]
    obtain ⟨t₀, ht₀⟩ := hprob_pos
    have hterm_ge : ∀ t : Fin D.numTrees, D.prob t * B ≤
        D.prob t * canonicalTreeCost (D.trees t) f demands := fun t =>
      mul_le_mul_of_nonneg_left (le_of_lt (hnone t)) (D.prob_nonneg t)
    have ht₀_gt : D.prob t₀ * B < D.prob t₀ * canonicalTreeCost (D.trees t₀) f demands :=
      mul_lt_mul_of_pos_left (hnone t₀) ht₀
    have hsum_lt : ∑ t : Fin D.numTrees, D.prob t * B <
        ∑ t : Fin D.numTrees, D.prob t * canonicalTreeCost (D.trees t) f demands :=
      Finset.sum_lt_sum (fun t _ => hterm_ge t) ⟨t₀, Finset.mem_univ t₀, ht₀_gt⟩
    have hconst : ∑ t : Fin D.numTrees, D.prob t * B = B := by
      rw [← Finset.sum_mul, D.prob_sum, one_mul]
    linarith
  linarith

/-! ## Section 4: `SCRS '01` Single-Sink `≤ 2 OPT` Acyclicity & `8 / 7` Cyclic Separation -/

/-- A single-sink directed edge flow on `Fin n` routing demands `dem v ≥ 0` (`v ≠ sink`)
to `sink`, with `flow u v = 0` when `(u, v)` is not an allowed edge (`allowed u v = false`). -/
structure SingleSinkFlow (n : ℕ) (allowed : Fin n → Fin n → Bool) (sink : Fin n)
    (dem : Fin n → ℚ) where
  -- Directed flow from `u` to `v`.
  flow : Fin n → Fin n → ℚ
  -- All edge flows are nonnegative.
  nonneg : ∀ u v, 0 ≤ flow u v
  -- Zero self-flow.
  no_self : ∀ u, flow u u = 0
  -- Flow only traverses allowed undirected edges.
  support_allowed : ∀ u v, allowed u v = false → flow u v = 0
  -- Net outflow equals `dem u` at every non-sink vertex `u ≠ sink`.
  conserve : ∀ u, u ≠ sink → (∑ v : Fin n, flow u v) - (∑ v : Fin n, flow v u) = dem u

/-- Symmetric undirected load on edge `{u, v}` (`flow u v + flow v u`). -/
def edgeUndirLoad {n : ℕ} (flow : Fin n → Fin n → ℚ) (u v : Fin n) : ℚ :=
  flow u v + flow v u

/-- Undirected edge cost over unordered pairs `u < v`: `∑_{u < v} len u v * f(flow u v + flow v u)`. -/
def singleSinkUndirCost {n : ℕ} (len : Fin n → Fin n → ℚ) (f : ℚ → ℚ)
    (flow : Fin n → Fin n → ℚ) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then len u v * f (edgeUndirLoad flow u v) else 0

/-- Positive-load unordered edge pairs `(u, v)` with `u < v` and `0 < flow u v + flow v u`. -/
def positiveUndirEdges {n : ℕ} (flow : Fin n → Fin n → ℚ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ 0 < edgeUndirLoad flow p.1 p.2

/-- A simple undirected cycle on `Fin n` of length `m ≥ 3` (`cyc : Fin m → Fin n`) with
distinct vertices and consecutive edges in `positiveUndirEdges flow`. -/
structure UndirFlowCycle {n : ℕ} (flow : Fin n → Fin n → ℚ) where
  -- Cycle length.
  m : ℕ
  -- At least 3 vertices form an undirected cycle.
  m_ge_three : 3 ≤ m
  -- Vertices around the cycle.
  verts : Fin m → Fin n
  -- Cycle vertices are pairwise distinct.
  verts_inj : Function.Injective verts
  -- Every consecutive pair `(verts i, verts (i + 1))` carries positive undirected load.
  edges_pos : ∀ i : Fin m,
    0 < edgeUndirLoad flow (verts i) (verts ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)

/-- Predicate stating that a single-sink flow is acyclic (contains no undirected cycle of
length `≥ 3` and has no bidirectional antiparallel flow on any edge). -/
def IsAcyclicSingleSinkFlow {n : ℕ} (flow : Fin n → Fin n → ℚ) : Prop :=
  (∀ u v, flow u v = 0 ∨ flow v u = 0) ∧ IsEmpty (UndirFlowCycle flow)

/-- Canceling antiparallel flow `(flow u v, flow v u) ↦ (flow u v - min, flow v u - min)` preserves
flow conservation and only decreases cost for any monotone `f`. -/
def cancelAntiparallel {n : ℕ} (allowed : Fin n → Fin n → Bool) (sink : Fin n)
    (dem : Fin n → ℚ) (F : SingleSinkFlow n allowed sink dem) :
    SingleSinkFlow n allowed sink dem where
  flow u v := F.flow u v - min (F.flow u v) (F.flow v u)
  nonneg u v := sub_nonneg.mpr (min_le_left _ _)
  no_self u := by simp [F.no_self u]
  support_allowed u v huv := by
    have h0 : F.flow u v = 0 := F.support_allowed u v huv
    have hmin : min (F.flow u v) (F.flow v u) = 0 :=
      le_antisymm (le_trans (min_le_left _ _) (le_of_eq h0)) (le_min (F.nonneg u v) (F.nonneg v u))
    linarith
  conserve u hu := by
    have hsym : ∀ v : Fin n, min (F.flow u v) (F.flow v u) = min (F.flow v u) (F.flow u v) :=
      fun v => min_comm _ _
    calc (∑ v : Fin n, (F.flow u v - min (F.flow u v) (F.flow v u))) -
          (∑ v : Fin n, (F.flow v u - min (F.flow v u) (F.flow u v)))
        = ((∑ v : Fin n, F.flow u v) - ∑ v : Fin n, min (F.flow u v) (F.flow v u)) -
          ((∑ v : Fin n, F.flow v u) - ∑ v : Fin n, min (F.flow u v) (F.flow v u)) := by
          simp_rw [Finset.sum_sub_distrib, hsym]
      _ = (∑ v : Fin n, F.flow u v) - (∑ v : Fin n, F.flow v u) := by ring
      _ = dem u := F.conserve u hu

/-- `cancelAntiparallel` leaves every edge unidirectional (`f(u, v) = 0 ∨ f(v, u) = 0`) and never
increases monotone `singleSinkUndirCost`. -/
theorem cancelAntiparallel_spec {n : ℕ} {allowed : Fin n → Fin n → Bool} {sink : Fin n}
    {dem : Fin n → ℚ} (F : SingleSinkFlow n allowed sink dem)
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v) (f : SubadditiveCost) :
    (∀ u v, (cancelAntiparallel allowed sink dem F).flow u v = 0 ∨
      (cancelAntiparallel allowed sink dem F).flow v u = 0) ∧
    (positiveUndirEdges (cancelAntiparallel allowed sink dem F).flow).card ≤
      (positiveUndirEdges F.flow).card ∧
    singleSinkUndirCost len f.val (cancelAntiparallel allowed sink dem F).flow ≤
      singleSinkUndirCost len f.val F.flow := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    dsimp [cancelAntiparallel]
    rcases le_total (F.flow u v) (F.flow v u) with h | h
    · left; linarith [min_eq_left h]
    · right; linarith [min_eq_left h]
  · apply Finset.card_le_card
    intro p hp
    simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    dsimp [edgeUndirLoad, cancelAntiparallel] at hp ⊢
    have hnn : 0 ≤ min (F.flow p.1 p.2) (F.flow p.2 p.1) :=
      le_min (F.nonneg _ _) (F.nonneg _ _)
    rw [min_comm (F.flow p.2 p.1) (F.flow p.1 p.2)] at hp
    linarith
  · unfold singleSinkUndirCost
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (hlen u v)
      apply f.mono
      · dsimp [edgeUndirLoad, cancelAntiparallel]
        have h1 : 0 ≤ F.flow u v - min (F.flow u v) (F.flow v u) :=
          sub_nonneg.mpr (min_le_left _ _)
        have h2 : 0 ≤ F.flow v u - min (F.flow v u) (F.flow u v) :=
          sub_nonneg.mpr (min_le_left _ _)
        linarith
      · dsimp [edgeUndirLoad, cancelAntiparallel]
        have hnn : 0 ≤ min (F.flow u v) (F.flow v u) := le_min (F.nonneg _ _) (F.nonneg _ _)
        have hnn2 : 0 ≤ min (F.flow v u) (F.flow u v) := le_min (F.nonneg _ _) (F.nonneg _ _)
        linarith
    · exact le_rfl

/-- Shared helper for cycle indexing: next vertex index `(i + 1) % m`. -/
private def cycNxt (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Shared helper for cycle indexing: previous vertex index `(i + m - 1) % m`. -/
private def cycPrv (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private theorem cycNxt_prv (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycNxt m hm (cycPrv m hm i) = i := by
  ext; dsimp [cycNxt, cycPrv]
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0, zero_add]
    have hlt : m - 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : m - 1 + 1 = m := by omega
    rw [hsum, Nat.mod_self]
  · have hsum : i.val + m - 1 = m + (i.val - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]
    have h1 : i.val - 1 + 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

private theorem cycPrv_nxt (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycPrv m hm (cycNxt m hm i) = i := by
  ext; dsimp [cycNxt, cycPrv]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)]
    have hsum : i.val + 1 + m - 1 = m + i.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

private theorem cycNxt_ne (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycNxt m hm i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [cycNxt] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega

private theorem cycNxt_two_ne (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycNxt m hm (cycNxt m hm i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [cycNxt] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 = m
  · rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv
    by_cases h2 : i.val + 1 + 1 = m
    · rw [h2, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < m)] at hv; omega

/-- Shared helper for pure directed cycle elimination (when all cycle edges carry positive flow
in the forward orientation `verts i → verts (nxt i)`). -/
private theorem eliminate_directed_fwd_cycle {n : ℕ} {allowed : Fin n → Fin n → Bool}
    (hallowed_sym : ∀ u v, allowed u v = allowed v u)
    {sink : Fin n} {dem : Fin n → ℚ}
    (F : SingleSinkFlow n allowed sink dem)
    (huni : ∀ u v, F.flow u v = 0 ∨ F.flow v u = 0)
    (C : UndirFlowCycle F.flow)
    (hAllFwd : ∀ i : Fin C.m, 0 < F.flow (C.verts i) (C.verts (cycNxt C.m C.m_ge_three i)))
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v) (h : ConcaveNonnegCost) :
    ∃ F' : SingleSinkFlow n allowed sink dem,
      (positiveUndirEdges F'.flow).card < (positiveUndirEdges F.flow).card ∧
      singleSinkUndirCost len h.val F'.flow ≤ singleSinkUndirCost len h.val F.flow := by
  let nxt := cycNxt C.m C.m_ge_three
  let prv := cycPrv C.m C.m_ge_three
  let fwdEdge : Fin C.m → ℚ := fun i => F.flow (C.verts i) (C.verts (nxt i))
  let bwdEdge : Fin C.m → ℚ := fun i => F.flow (C.verts (nxt i)) (C.verts i)
  have hm_three := C.m_ge_three
  have hm_pos : 0 < C.m := by omega
  let δ : ℚ := (Finset.univ.image fwdEdge).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩)
  have hδ_pos : 0 < δ := by
    obtain ⟨i_min, _, hi_min⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fwdEdge) _)
    have hi_eq : δ = fwdEdge i_min := hi_min.symm
    rw [hi_eq]
    exact hAllFwd i_min
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fwdEdge) _)
  have hδ_le : ∀ i : Fin C.m, δ ≤ fwdEdge i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hbwd0 : ∀ i : Fin C.m, bwdEdge i = 0 := fun i => by
    rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
    · exfalso; exact ne_of_gt (hAllFwd i) h0
    · exact h0
  have hnxt_ne : ∀ i : Fin C.m, C.verts i ≠ C.verts (nxt i) := fun i heq =>
    cycNxt_ne C.m C.m_ge_three i (C.verts_inj heq).symm
  let drop : Fin n → Fin n → ℚ := fun u v =>
    if ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then δ else 0
  have hdrop_le : ∀ u v, drop u v ≤ F.flow u v := by
    intro u v; dsimp [drop]
    split_ifs with hex
    · rcases hex with ⟨i, rfl, rfl⟩; exact hδ_le i
    · exact F.nonneg u v
  let F' : SingleSinkFlow n allowed sink dem :=
    { flow := fun u v => F.flow u v - drop u v
      nonneg := fun u v => sub_nonneg.mpr (hdrop_le u v)
      no_self := fun u => by
        have hdrop0 : drop u u = 0 := by
          dsimp [drop]; split_ifs with hex
          · rcases hex with ⟨i, h1, h2⟩; exact absurd (h1.trans h2.symm) (hnxt_ne i)
          · rfl
        rw [F.no_self u, hdrop0, sub_zero]
      support_allowed := fun u v huv => by
        have hz : F.flow u v = 0 := F.support_allowed u v huv
        have hd : drop u v = 0 := by
          dsimp [drop]; split_ifs with hex
          · rcases hex with ⟨i, rfl, rfl⟩
            have hpos := C.edges_pos i
            have hf1 : F.flow (C.verts i) (C.verts (nxt i)) = 0 := F.support_allowed _ _ huv
            have hf2 : F.flow (C.verts (nxt i)) (C.verts i) = 0 :=
              F.support_allowed _ _ (hallowed_sym _ _ ▸ huv)
            dsimp [edgeUndirLoad] at hpos
            change 0 < F.flow (C.verts i) (C.verts (nxt i)) +
              F.flow (C.verts (nxt i)) (C.verts i) at hpos
            linarith
          · rfl
        linarith
      conserve := fun u hu => by
        have hbal : (∑ v : Fin n, drop u v) = ∑ v : Fin n, drop v u := by
          by_cases hu_mem : ∃ i : Fin C.m, C.verts i = u
          · rcases hu_mem with ⟨i, rfl⟩
            have h1 : (∑ v : Fin n, drop (C.verts i) v) = δ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (C.verts (nxt i)))]
              have ha : drop (C.verts i) (C.verts (nxt i)) = δ := by
                have hex_i : ∃ j : Fin C.m,
                    C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) := ⟨i, rfl, rfl⟩
                dsimp [drop]; simp only [hex_i, ↓reduceIte]
              have hrest : ∑ v ∈ Finset.univ.erase (C.verts (nxt i)), drop (C.verts i) v = 0 := by
                apply Finset.sum_eq_zero; intro v hv; dsimp [drop]
                split_ifs with hex
                · rcases hex with ⟨j, hji, hjv⟩
                  have hij : j = i := C.verts_inj hji
                  subst hij
                  exact absurd hjv.symm (Finset.mem_erase.mp hv).1
                · rfl
              rw [ha, hrest, add_zero]
            have h2 : (∑ v : Fin n, drop v (C.verts i)) = δ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (C.verts (prv i)))]
              have hn_p : nxt (prv i) = i := cycNxt_prv C.m C.m_ge_three i
              have ha : drop (C.verts (prv i)) (C.verts i) = δ := by
                have hex_p : ∃ j : Fin C.m,
                    C.verts j = C.verts (prv i) ∧ C.verts (nxt j) = C.verts i :=
                  ⟨prv i, rfl, by rw [hn_p]⟩
                dsimp [drop]; simp only [hex_p, ↓reduceIte]
              have hrest : ∑ v ∈ Finset.univ.erase (C.verts (prv i)), drop v (C.verts i) = 0 := by
                apply Finset.sum_eq_zero; intro v hv; dsimp [drop]
                split_ifs with hex
                · rcases hex with ⟨j, hjv, hji⟩
                  have hnj : nxt j = i := C.verts_inj hji
                  have hp_n : prv (nxt j) = j := cycPrv_nxt C.m C.m_ge_three j
                  have hjp : j = prv i := by rw [← hp_n, hnj]
                  rw [hjp] at hjv
                  exact absurd hjv.symm (Finset.mem_erase.mp hv).1
                · rfl
              rw [ha, hrest, add_zero]
            rw [h1, h2]
          · have h1 : (∑ v : Fin n, drop u v) = 0 := by
              apply Finset.sum_eq_zero; intro v _; dsimp [drop]
              split_ifs with hex
              · rcases hex with ⟨i, hi, _⟩; exact absurd ⟨i, hi⟩ hu_mem
              · rfl
            have h2 : (∑ v : Fin n, drop v u) = 0 := by
              apply Finset.sum_eq_zero; intro v _; dsimp [drop]
              split_ifs with hex
              · rcases hex with ⟨i, _, hi⟩; exact absurd ⟨nxt i, hi⟩ hu_mem
              · rfl
            rw [h1, h2]
        simp_rw [Finset.sum_sub_distrib]
        linarith [F.conserve u hu, hbal] }
  refine ⟨F', ?_, ?_⟩
  · let u0 := C.verts i₀
    let v0 := C.verts (nxt i₀)
    let p0 : Fin n × Fin n := if u0 < v0 then (u0, v0) else (v0, u0)
    have hpos0 : 0 < F.flow u0 v0 + F.flow v0 u0 := C.edges_pos i₀
    have hp0_mem : p0 ∈ positiveUndirEdges F.flow := by
      simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [p0, edgeUndirLoad]
      rcases lt_trichotomy u0 v0 with hlt | heq | hgt
      · simp [hlt, hpos0]
      · exact absurd heq (hnxt_ne i₀)
      · have hnot : ¬ (u0 < v0) := not_lt.mpr (le_of_lt hgt)
        simp only [hnot, ↓reduceIte]; exact ⟨hgt, by linarith⟩
    have hp0_not : p0 ∉ positiveUndirEdges F'.flow := by
      simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      intro _
      have hfwd0 : F.flow u0 v0 = δ := hi₀
      have hbwd0' : F.flow v0 u0 = 0 := hbwd0 i₀
      have hd1 : drop u0 v0 = δ := by
        have hex0 : ∃ j : Fin C.m, C.verts j = u0 ∧ C.verts (nxt j) = v0 := ⟨i₀, rfl, rfl⟩
        dsimp [drop]; simp only [hex0, ↓reduceIte]
      have hd2 : drop v0 u0 = 0 := by
        dsimp [drop]; split_ifs with hex
        · rcases hex with ⟨j, hju, hjv⟩
          have h1 : nxt j = i₀ := C.verts_inj hjv
          have h2 : j = nxt i₀ := C.verts_inj hju
          have hnxt2 : nxt (nxt i₀) ≠ i₀ := cycNxt_two_ne C.m C.m_ge_three i₀
          exact absurd (by rw [← h2, h1]) hnxt2
        · rfl
      have hz1 : F'.flow u0 v0 = 0 := by dsimp [F']; linarith
      have hz2 : F'.flow v0 u0 = 0 := by dsimp [F']; linarith
      dsimp [edgeUndirLoad, p0]
      split_ifs <;> linarith
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨p0, hp0_mem, hp0_not⟩
    · intro p hp
      simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hp.1, ?_⟩
      dsimp [edgeUndirLoad, F', drop] at hp ⊢
      have hnn1 : 0 ≤ (if ∃ i : Fin C.m, C.verts i = p.1 ∧ C.verts (nxt i) = p.2 then δ else 0) := by
        split_ifs <;> linarith
      have hnn2 : 0 ≤ (if ∃ i : Fin C.m, C.verts i = p.2 ∧ C.verts (nxt i) = p.1 then δ else 0) := by
        split_ifs <;> linarith
      linarith
  · unfold singleSinkUndirCost
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (hlen u v)
      apply h.mono
      · exact add_nonneg (F'.nonneg u v) (F'.nonneg v u)
      · dsimp [edgeUndirLoad, F', drop]
        have hnn1 : 0 ≤ (if ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then δ else 0) := by
          split_ifs <;> linarith
        have hnn2 : 0 ≤ (if ∃ i : Fin C.m, C.verts i = v ∧ C.verts (nxt i) = u then δ else 0) := by
          split_ifs <;> linarith
        linarith
    · exact le_rfl

/-- Given a unidirectional single-sink flow with an undirected cycle `C`, either subtracting along
a directed cycle or convexly perturbing `(+δ₊, -δ₋)` eliminates at least one positive edge
strictly without increasing any concave `singleSinkUndirCost`. -/
theorem concave_eliminate_one_cycle {n : ℕ} {allowed : Fin n → Fin n → Bool}
    (hallowed_sym : ∀ u v, allowed u v = allowed v u)
    {sink : Fin n} {dem : Fin n → ℚ}
    (F : SingleSinkFlow n allowed sink dem)
    (huni : ∀ u v, F.flow u v = 0 ∨ F.flow v u = 0)
    (C : UndirFlowCycle F.flow)
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v) (h : ConcaveNonnegCost) :
    ∃ F' : SingleSinkFlow n allowed sink dem,
      (positiveUndirEdges F'.flow).card < (positiveUndirEdges F.flow).card ∧
      singleSinkUndirCost len h.val F'.flow ≤ singleSinkUndirCost len h.val F.flow := by
  let nxt := cycNxt C.m C.m_ge_three
  let prv := cycPrv C.m C.m_ge_three
  let fwdEdge : Fin C.m → ℚ := fun i => F.flow (C.verts i) (C.verts (nxt i))
  let bwdEdge : Fin C.m → ℚ := fun i => F.flow (C.verts (nxt i)) (C.verts i)
  have hload_pos : ∀ i : Fin C.m, 0 < fwdEdge i + bwdEdge i := C.edges_pos
  have hnxt_ne : ∀ i : Fin C.m, C.verts i ≠ C.verts (nxt i) := fun i heq =>
    cycNxt_ne C.m C.m_ge_three i (C.verts_inj heq).symm
  have hall_allowed : ∀ i : Fin C.m,
      allowed (C.verts i) (C.verts (nxt i)) = true ∧
      allowed (C.verts (nxt i)) (C.verts i) = true := by
    intro i
    have hpos := hload_pos i
    have h1 : allowed (C.verts i) (C.verts (nxt i)) = true := by
      by_contra hf
      have hf' : allowed (C.verts i) (C.verts (nxt i)) = false := Bool.eq_false_iff.mpr hf
      have hz1 := F.support_allowed _ _ hf'
      have hz2 := F.support_allowed _ _ (hallowed_sym _ _ ▸ hf')
      dsimp [fwdEdge, bwdEdge] at hpos; linarith
    exact ⟨h1, hallowed_sym _ _ ▸ h1⟩
  by_cases hAllFwd : ∀ i : Fin C.m, 0 < fwdEdge i
  · exact eliminate_directed_fwd_cycle hallowed_sym F huni C hAllFwd len hlen h
  · push Not at hAllFwd
    obtain ⟨i_bwd, hi_bwd⟩ := hAllFwd
    have hi_bwd_eq0 : fwdEdge i_bwd = 0 := le_antisymm hi_bwd (F.nonneg _ _)
    have hi_bwd_pos : 0 < bwdEdge i_bwd := by linarith [hload_pos i_bwd]
    by_cases hAllBwd : ∀ i : Fin C.m, 0 < bwdEdge i
    · -- Reverse the cycle orientation and apply `eliminate_directed_fwd_cycle`
      let revIdx : Fin C.m → Fin C.m := fun i => ⟨C.m - 1 - i.val, by omega⟩
      have hrev_inj : Function.Injective revIdx := by
        intro a b hab; ext
        have hv := congrArg Fin.val hab; dsimp [revIdx] at hv
        have ha := a.isLt; have hb := b.isLt; omega
      have hrev_nxt : ∀ i : Fin C.m, revIdx (cycNxt C.m C.m_ge_three i) =
          cycPrv C.m C.m_ge_three (revIdx i) := by
        intro i; ext; dsimp [revIdx, cycNxt, cycPrv]
        have hm := C.m_ge_three; have hi := i.isLt
        by_cases hlast : i.val + 1 = C.m
        · rw [hlast, Nat.mod_self, Nat.sub_zero]
          have h1 : C.m - 1 - i.val = 0 := by omega
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < C.m)]
          have hsum : C.m - 1 - i.val + C.m - 1 = C.m + (C.m - 1 - (i.val + 1)) := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      let Crev : UndirFlowCycle F.flow :=
        { m := C.m
          m_ge_three := C.m_ge_three
          verts := fun i => C.verts (revIdx i)
          verts_inj := C.verts_inj.comp hrev_inj
          edges_pos := fun i => by
            have h1 := hrev_nxt i
            have hprv : cycNxt C.m C.m_ge_three (cycPrv C.m C.m_ge_three (revIdx i)) = revIdx i :=
              cycNxt_prv C.m C.m_ge_three (revIdx i)
            -- Let j = revIdx (cycNxt i) = prv (revIdx i); then cycNxt j = revIdx i
            have hp_eq : cycNxt C.m C.m_ge_three (revIdx (cycNxt C.m C.m_ge_three i)) = revIdx i := by
              rw [h1, hprv]
            have hpos := C.edges_pos (revIdx (cycNxt C.m C.m_ge_three i))
            dsimp [edgeUndirLoad] at hpos ⊢
            change 0 < F.flow (C.verts (revIdx (cycNxt C.m C.m_ge_three i)))
              (C.verts (cycNxt C.m C.m_ge_three (revIdx (cycNxt C.m C.m_ge_three i)))) +
              F.flow (C.verts (cycNxt C.m C.m_ge_three (revIdx (cycNxt C.m C.m_ge_three i))))
              (C.verts (revIdx (cycNxt C.m C.m_ge_three i))) at hpos
            rw [hp_eq] at hpos
            change 0 < F.flow (C.verts (revIdx i))
              (C.verts (revIdx (cycNxt C.m C.m_ge_three i))) +
              F.flow (C.verts (revIdx (cycNxt C.m C.m_ge_three i))) (C.verts (revIdx i))
            linarith }
      have hCrev_fwd : ∀ i : Fin Crev.m,
          0 < F.flow (Crev.verts i) (Crev.verts (cycNxt Crev.m Crev.m_ge_three i)) := by
        intro i
        have hp_eq : cycNxt C.m C.m_ge_three (revIdx (cycNxt C.m C.m_ge_three i)) = revIdx i := by
          rw [hrev_nxt i, cycNxt_prv]
        have hb := hAllBwd (revIdx (cycNxt C.m C.m_ge_three i))
        dsimp [bwdEdge, nxt] at hb
        dsimp [Crev]
        rw [← hp_eq]
        convert hb using 2
      exact eliminate_directed_fwd_cycle hallowed_sym F huni Crev hCrev_fwd len hlen h
    · -- Mixed cycle: convex combination of `(+δ₊)` and `(-δ₋)` perturbations
      push Not at hAllBwd
      obtain ⟨i_fwd, hi_fwd⟩ := hAllBwd
      have hi_fwd_pos : 0 < fwdEdge i_fwd := by linarith [hload_pos i_fwd]
      let fwdSet : Finset (Fin C.m) := Finset.univ.filter fun i => 0 < fwdEdge i
      let bwdSet : Finset (Fin C.m) := Finset.univ.filter fun i => 0 < bwdEdge i
      have hfwd_ne : fwdSet.Nonempty := ⟨i_fwd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_fwd_pos⟩⟩
      have hbwd_ne : bwdSet.Nonempty := ⟨i_bwd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_bwd_pos⟩⟩
      let δm : ℚ := (fwdSet.image fwdEdge).min' (Finset.image_nonempty.mpr hfwd_ne)
      let δp : ℚ := (bwdSet.image bwdEdge).min' (Finset.image_nonempty.mpr hbwd_ne)
      have hδm_pos : 0 < δm := by
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.min'_mem (fwdSet.image fwdEdge) _)
        have hk_eq : δm = fwdEdge k := hkeq.symm
        rw [hk_eq]; exact (Finset.mem_filter.mp hk).2
      have hδp_pos : 0 < δp := by
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.min'_mem (bwdSet.image bwdEdge) _)
        have hk_eq : δp = bwdEdge k := hkeq.symm
        rw [hk_eq]; exact (Finset.mem_filter.mp hk).2
      obtain ⟨j_fwd, hj_fwd_mem, hj_fwd_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (fwdSet.image fwdEdge) _)
      obtain ⟨j_bwd, hj_bwd_mem, hj_bwd_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (bwdSet.image bwdEdge) _)
      have hδm_le : ∀ i ∈ fwdSet, δm ≤ fwdEdge i := fun i hi =>
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have hδp_le : ∀ i ∈ bwdSet, δp ≤ bwdEdge i := fun i hi =>
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have hdisj_orient : ∀ (i j : Fin C.m),
          (C.verts i = C.verts (nxt j) ∧ C.verts (nxt i) = C.verts j) → False := by
        intro i j ⟨h1, h2⟩
        have h1' : i = nxt j := C.verts_inj h1
        have h2' : nxt i = j := C.verts_inj h2
        have hnxt2 : nxt (nxt j) ≠ j := cycNxt_two_ne C.m C.m_ge_three j
        exact hnxt2 (by rw [← h1', h2'])
      let stepPlus (u v : Fin n) : ℚ :=
        if h1 : ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then
          if 0 < fwdEdge (Classical.choose h1) then F.flow u v + δp else 0
        else if h2 : ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v then
          if 0 < fwdEdge (Classical.choose h2) then 0 else F.flow u v - δp
        else F.flow u v
      let stepMinus (u v : Fin n) : ℚ :=
        if h1 : ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then
          if 0 < fwdEdge (Classical.choose h1) then F.flow u v - δm else 0
        else if h2 : ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v then
          if 0 < fwdEdge (Classical.choose h2) then 0 else F.flow u v + δm
        else F.flow u v
      have stepPlus_fwd : ∀ i : Fin C.m,
          stepPlus (C.verts i) (C.verts (nxt i)) =
            if 0 < fwdEdge i then fwdEdge i + δp else 0 := by
        intro i
        have hex : ∃ j : Fin C.m, C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) :=
          ⟨i, rfl, rfl⟩
        have hc : ∀ h : ∃ j : Fin C.m,
            C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i),
            Classical.choose h = i := fun h => C.verts_inj (Classical.choose_spec h).1
        dsimp [stepPlus]
        simp only [hex, ↓reduceDIte]
        rw [hc]
      have stepPlus_bwd : ∀ i : Fin C.m,
          stepPlus (C.verts (nxt i)) (C.verts i) =
            if 0 < fwdEdge i then 0 else bwdEdge i - δp := by
        intro i
        have hnot : ¬ ∃ j : Fin C.m,
            C.verts j = C.verts (nxt i) ∧ C.verts (nxt j) = C.verts i := fun ⟨j, h1, h2⟩ =>
          hdisj_orient j i ⟨h1, h2⟩
        have hex : ∃ j : Fin C.m,
            C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i := ⟨i, rfl, rfl⟩
        have hc : ∀ h : ∃ j : Fin C.m,
            C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i,
            Classical.choose h = i := fun h => C.verts_inj (Classical.choose_spec h).2
        dsimp [stepPlus]
        simp only [hnot, hex, ↓reduceDIte]
        rw [hc]
      have stepMinus_fwd : ∀ i : Fin C.m,
          stepMinus (C.verts i) (C.verts (nxt i)) =
            if 0 < fwdEdge i then fwdEdge i - δm else 0 := by
        intro i
        have hex : ∃ j : Fin C.m, C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) :=
          ⟨i, rfl, rfl⟩
        have hc : ∀ h : ∃ j : Fin C.m,
            C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i),
            Classical.choose h = i := fun h => C.verts_inj (Classical.choose_spec h).1
        dsimp [stepMinus]
        simp only [hex, ↓reduceDIte]
        rw [hc]
      have stepMinus_bwd : ∀ i : Fin C.m,
          stepMinus (C.verts (nxt i)) (C.verts i) =
            if 0 < fwdEdge i then 0 else bwdEdge i + δm := by
        intro i
        have hnot : ¬ ∃ j : Fin C.m,
            C.verts j = C.verts (nxt i) ∧ C.verts (nxt j) = C.verts i := fun ⟨j, h1, h2⟩ =>
          hdisj_orient j i ⟨h1, h2⟩
        have hex : ∃ j : Fin C.m,
            C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i := ⟨i, rfl, rfl⟩
        have hc : ∀ h : ∃ j : Fin C.m,
            C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i,
            Classical.choose h = i := fun h => C.verts_inj (Classical.choose_spec h).2
        dsimp [stepMinus]
        simp only [hnot, hex, ↓reduceDIte]
        rw [hc]
      have hplus_diff : ∀ u v, stepPlus u v - stepPlus v u =
          if ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then
            F.flow u v - F.flow v u + δp
          else if ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v then
            F.flow u v - F.flow v u - δp
          else F.flow u v - F.flow v u := by
        intro u v
        by_cases h1 : ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v
        · rcases h1 with ⟨i, rfl, rfl⟩
          have hex_f : ∃ j : Fin C.m,
              C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) := ⟨i, rfl, rfl⟩
          simp only [hex_f, ↓reduceIte]
          rw [stepPlus_fwd i, stepPlus_bwd i]
          split_ifs with hf
          · have hb0 : bwdEdge i = 0 := by
              rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
              · exact absurd h0 (ne_of_gt hf)
              · exact h0
            dsimp [fwdEdge, bwdEdge] at *; linarith
          · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
            dsimp [fwdEdge, bwdEdge] at *; linarith
        · by_cases h2 : ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v
          · rcases h2 with ⟨i, rfl, rfl⟩
            have hex_b : ∃ j : Fin C.m,
                C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i := ⟨i, rfl, rfl⟩
            simp only [h1, ↓reduceIte, hex_b]
            rw [stepPlus_bwd i, stepPlus_fwd i]
            split_ifs with hf
            · have hb0 : bwdEdge i = 0 := by
                rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
                · exact absurd h0 (ne_of_gt hf)
                · exact h0
              dsimp [fwdEdge, bwdEdge] at *; linarith
            · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
              dsimp [fwdEdge, bwdEdge] at *; linarith
          · have h1' : ¬ ∃ i : Fin C.m, C.verts i = v ∧ C.verts (nxt i) = u :=
              fun ⟨i, ha, hb⟩ => h2 ⟨i, hb, ha⟩
            have h2' : ¬ ∃ i : Fin C.m, C.verts (nxt i) = v ∧ C.verts i = u :=
              fun ⟨i, ha, hb⟩ => h1 ⟨i, hb, ha⟩
            dsimp [stepPlus]
            simp only [h1, h2, h1', h2', ↓reduceIte, ↓reduceDIte]
      have hminus_diff : ∀ u v, stepMinus u v - stepMinus v u =
          if ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then
            F.flow u v - F.flow v u - δm
          else if ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v then
            F.flow u v - F.flow v u + δm
          else F.flow u v - F.flow v u := by
        intro u v
        by_cases h1 : ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v
        · rcases h1 with ⟨i, rfl, rfl⟩
          have hex_f : ∃ j : Fin C.m,
              C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) := ⟨i, rfl, rfl⟩
          simp only [hex_f, ↓reduceIte]
          rw [stepMinus_fwd i, stepMinus_bwd i]
          split_ifs with hf
          · have hb0 : bwdEdge i = 0 := by
              rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
              · exact absurd h0 (ne_of_gt hf)
              · exact h0
            dsimp [fwdEdge, bwdEdge] at *; linarith
          · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
            dsimp [fwdEdge, bwdEdge] at *; linarith
        · by_cases h2 : ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v
          · rcases h2 with ⟨i, rfl, rfl⟩
            have hex_b : ∃ j : Fin C.m,
                C.verts (nxt j) = C.verts (nxt i) ∧ C.verts j = C.verts i := ⟨i, rfl, rfl⟩
            simp only [h1, ↓reduceIte, hex_b]
            rw [stepMinus_bwd i, stepMinus_fwd i]
            split_ifs with hf
            · have hb0 : bwdEdge i = 0 := by
                rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
                · exact absurd h0 (ne_of_gt hf)
                · exact h0
              dsimp [fwdEdge, bwdEdge] at *; linarith
            · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
              dsimp [fwdEdge, bwdEdge] at *; linarith
          · have h1' : ¬ ∃ i : Fin C.m, C.verts i = v ∧ C.verts (nxt i) = u :=
              fun ⟨i, ha, hb⟩ => h2 ⟨i, hb, ha⟩
            have h2' : ¬ ∃ i : Fin C.m, C.verts (nxt i) = v ∧ C.verts i = u :=
              fun ⟨i, ha, hb⟩ => h1 ⟨i, hb, ha⟩
            dsimp [stepMinus]
            simp only [h1, h2, h1', h2', ↓reduceIte, ↓reduceDIte]
      have hconserve_shift : ∀ (shift : Fin n → Fin n → ℚ) (t : ℚ),
          (∀ u v, shift u v - shift v u =
            if ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v then
              F.flow u v - F.flow v u + t
            else if ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v then
              F.flow u v - F.flow v u - t
            else F.flow u v - F.flow v u) →
          ∀ u, u ≠ sink → (∑ v : Fin n, shift u v) - (∑ v : Fin n, shift v u) = dem u := by
        intro shift t hdiff u hu
        rw [← Finset.sum_sub_distrib]
        simp_rw [hdiff u]
        by_cases hu_mem : ∃ i : Fin C.m, C.verts i = u
        · rcases hu_mem with ⟨i, rfl⟩
          have hne_np : C.verts (nxt i) ≠ C.verts (prv i) := by
            intro heq
            have h1' : nxt i = prv i := C.verts_inj heq
            have hn_p : nxt (prv i) = i := cycNxt_prv C.m C.m_ge_three i
            have h2 : nxt (nxt i) = i := by rw [h1', hn_p]
            exact cycNxt_two_ne C.m C.m_ge_three i h2
          have h1 : ∀ v : Fin n,
              (if ∃ j : Fin C.m, C.verts j = C.verts i ∧ C.verts (nxt j) = v then
                F.flow (C.verts i) v - F.flow v (C.verts i) + t
              else if ∃ j : Fin C.m, C.verts (nxt j) = C.verts i ∧ C.verts j = v then
                F.flow (C.verts i) v - F.flow v (C.verts i) - t
              else F.flow (C.verts i) v - F.flow v (C.verts i)) =
              (F.flow (C.verts i) v - F.flow v (C.verts i)) +
                (if v = C.verts (nxt i) then t else 0) -
                (if v = C.verts (prv i) then t else 0) := by
            intro v
            by_cases hvn : v = C.verts (nxt i)
            · subst hvn
              have hex1 : ∃ j : Fin C.m, C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (nxt i) :=
                ⟨i, rfl, rfl⟩
              simp [hex1, hne_np]
            · by_cases hvp : v = C.verts (prv i)
              · subst hvp
                have hnot1 : ¬ ∃ j : Fin C.m,
                    C.verts j = C.verts i ∧ C.verts (nxt j) = C.verts (prv i) := by
                  rintro ⟨j, hj1, hj2⟩
                  have hij := C.verts_inj hj1; subst hij
                  exact hne_np hj2
                have hn_p : nxt (prv i) = i := cycNxt_prv C.m C.m_ge_three i
                have hex2 : ∃ j : Fin C.m,
                    C.verts (nxt j) = C.verts i ∧ C.verts j = C.verts (prv i) :=
                  ⟨prv i, by rw [hn_p], rfl⟩
                simp [hnot1, hex2, Ne.symm hne_np]
              · have hnot1 : ¬ ∃ j : Fin C.m, C.verts j = C.verts i ∧ C.verts (nxt j) = v := by
                  rintro ⟨j, hj1, hj2⟩
                  have hij := C.verts_inj hj1; subst hij
                  exact hvn hj2.symm
                have hnot2 : ¬ ∃ j : Fin C.m, C.verts (nxt j) = C.verts i ∧ C.verts j = v := by
                  rintro ⟨j, hj1, hj2⟩
                  have hnj : nxt j = i := C.verts_inj hj1
                  have hp_n : prv (nxt j) = j := cycPrv_nxt C.m C.m_ge_three j
                  have hjp : j = prv i := by rw [← hp_n, hnj]
                  rw [hjp] at hj2
                  exact hvp hj2.symm
                simp [hnot1, hnot2, hvn, hvp]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hsum_base := F.conserve (C.verts i) hu
          rw [← Finset.sum_sub_distrib] at hsum_base
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          linarith
        · have h1 : ∀ v : Fin n,
              (if ∃ j : Fin C.m, C.verts j = u ∧ C.verts (nxt j) = v then
                F.flow u v - F.flow v u + t
              else if ∃ j : Fin C.m, C.verts (nxt j) = u ∧ C.verts j = v then
                F.flow u v - F.flow v u - t
              else F.flow u v - F.flow v u) = F.flow u v - F.flow v u := by
            intro v
            have hnot1 : ¬ ∃ j : Fin C.m, C.verts j = u ∧ C.verts (nxt j) = v :=
              fun ⟨j, hj, _⟩ => hu_mem ⟨j, hj⟩
            have hnot2 : ¬ ∃ j : Fin C.m, C.verts (nxt j) = u ∧ C.verts j = v :=
              fun ⟨j, hj, _⟩ => hu_mem ⟨nxt j, hj⟩
            simp [hnot1, hnot2]
          simp_rw [h1, Finset.sum_sub_distrib]
          exact F.conserve u hu
      let Fplus : SingleSinkFlow n allowed sink dem :=
        { flow := stepPlus
          nonneg := fun u v => by
            dsimp [stepPlus]
            split_ifs with h1 h1p h2 h2p
            · linarith [F.nonneg u v]
            · exact le_rfl
            · exact le_rfl
            · let j := Classical.choose h2
              have hj_spec := Classical.choose_spec h2
              have hbwd_pos : 0 < bwdEdge j := by
                have hpos := hload_pos j
                have hf0 : fwdEdge j = 0 := le_antisymm (not_lt.mp h2p) (F.nonneg _ _)
                linarith
              have hj_mem : j ∈ bwdSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd_pos⟩
              have hle := hδp_le j hj_mem
              dsimp [bwdEdge] at hle
              rw [hj_spec.1, hj_spec.2] at hle
              linarith
            · exact F.nonneg u v
          no_self := fun u => by
            dsimp [stepPlus]
            split_ifs with h1 h1p h2 h2p
            · exfalso; rcases h1 with ⟨i, ha, hb⟩; exact hnxt_ne i (ha.trans hb.symm)
            · exact rfl
            · exact rfl
            · exfalso; rcases h2 with ⟨i, ha, hb⟩; exact hnxt_ne i (hb.trans ha.symm)
            · exact F.no_self u
          support_allowed := fun u v huv => by
            dsimp [stepPlus]
            split_ifs with h1 h1p h2 h2p
            · exfalso
              let i := Classical.choose h1
              have hs := Classical.choose_spec h1
              have ha := (hall_allowed i).1
              rw [hs.1, hs.2, huv] at ha; cases ha
            · rfl
            · rfl
            · exfalso
              let i := Classical.choose h2
              have hs := Classical.choose_spec h2
              have ha := (hall_allowed i).2
              rw [hs.1, hs.2, huv] at ha; cases ha
            · exact F.support_allowed u v huv
          conserve := hconserve_shift stepPlus δp hplus_diff }
      let Fminus : SingleSinkFlow n allowed sink dem :=
        { flow := stepMinus
          nonneg := fun u v => by
            dsimp [stepMinus]
            split_ifs with h1 h1p h2 h2p
            · let j := Classical.choose h1
              have hj_spec := Classical.choose_spec h1
              have hj_mem : j ∈ fwdSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1p⟩
              have hle := hδm_le j hj_mem
              dsimp [fwdEdge] at hle
              rw [hj_spec.1, hj_spec.2] at hle
              linarith
            · exact le_rfl
            · exact le_rfl
            · linarith [F.nonneg u v]
            · exact F.nonneg u v
          no_self := fun u => by
            dsimp [stepMinus]
            split_ifs with h1 h1p h2 h2p
            · exfalso; rcases h1 with ⟨i, ha, hb⟩; exact hnxt_ne i (ha.trans hb.symm)
            · exact rfl
            · exact rfl
            · exfalso; rcases h2 with ⟨i, ha, hb⟩; exact hnxt_ne i (hb.trans ha.symm)
            · exact F.no_self u
          support_allowed := fun u v huv => by
            dsimp [stepMinus]
            split_ifs with h1 h1p h2 h2p
            · exfalso
              let i := Classical.choose h1
              have hs := Classical.choose_spec h1
              have ha := (hall_allowed i).1
              rw [hs.1, hs.2, huv] at ha; cases ha
            · rfl
            · rfl
            · exfalso
              let i := Classical.choose h2
              have hs := Classical.choose_spec h2
              have ha := (hall_allowed i).2
              rw [hs.1, hs.2, huv] at ha; cases ha
            · exact F.support_allowed u v huv
          conserve := hconserve_shift stepMinus (-δm) (by
            intro u v
            have := hminus_diff u v
            simpa [sub_eq_add_neg] using this) }
      have hloads_plus_minus : ∀ u v : Fin n,
          (edgeUndirLoad Fplus.flow u v = edgeUndirLoad F.flow u v ∧
            edgeUndirLoad Fminus.flow u v = edgeUndirLoad F.flow u v) ∨
          (edgeUndirLoad Fplus.flow u v = edgeUndirLoad F.flow u v + δp ∧
            edgeUndirLoad Fminus.flow u v = edgeUndirLoad F.flow u v - δm ∧
            0 < edgeUndirLoad F.flow u v) ∨
          (edgeUndirLoad Fplus.flow u v = edgeUndirLoad F.flow u v - δp ∧
            edgeUndirLoad Fminus.flow u v = edgeUndirLoad F.flow u v + δm ∧
            0 < edgeUndirLoad F.flow u v) := by
        intro u v
        by_cases h1 : ∃ i : Fin C.m, C.verts i = u ∧ C.verts (nxt i) = v
        · rcases h1 with ⟨i, rfl, rfl⟩
          have hpos_i : 0 < edgeUndirLoad F.flow (C.verts i) (C.verts (nxt i)) := C.edges_pos i
          dsimp [edgeUndirLoad, Fplus, Fminus]
          rw [stepPlus_fwd i, stepPlus_bwd i, stepMinus_fwd i, stepMinus_bwd i]
          split_ifs with hf
          · have hb0 : bwdEdge i = 0 := by
              rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
              · exact absurd h0 (ne_of_gt hf)
              · exact h0
            right; left
            dsimp [fwdEdge, bwdEdge, edgeUndirLoad] at *; refine ⟨by linarith, by linarith, hpos_i⟩
          · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
            right; right
            dsimp [fwdEdge, bwdEdge, edgeUndirLoad] at *; refine ⟨by linarith, by linarith, hpos_i⟩
        · by_cases h2 : ∃ i : Fin C.m, C.verts (nxt i) = u ∧ C.verts i = v
          · rcases h2 with ⟨i, rfl, rfl⟩
            have hpos_i : 0 < edgeUndirLoad F.flow (C.verts (nxt i)) (C.verts i) := by
              have h := C.edges_pos i
              change 0 < F.flow (C.verts i) (C.verts (nxt i)) + F.flow (C.verts (nxt i)) (C.verts i) at h
              dsimp [edgeUndirLoad] at *; linarith
            dsimp [edgeUndirLoad, Fplus, Fminus]
            rw [stepPlus_bwd i, stepPlus_fwd i, stepMinus_bwd i, stepMinus_fwd i]
            split_ifs with hf
            · have hb0 : bwdEdge i = 0 := by
                rcases huni (C.verts i) (C.verts (nxt i)) with h0 | h0
                · exact absurd h0 (ne_of_gt hf)
                · exact h0
              right; left
              dsimp [fwdEdge, bwdEdge, edgeUndirLoad] at *; refine ⟨by linarith, by linarith, hpos_i⟩
            · have hf0 : fwdEdge i = 0 := le_antisymm (not_lt.mp hf) (F.nonneg _ _)
              right; right
              dsimp [fwdEdge, bwdEdge, edgeUndirLoad] at *; refine ⟨by linarith, by linarith, hpos_i⟩
          · left
            have h1' : ¬ ∃ i : Fin C.m, C.verts i = v ∧ C.verts (nxt i) = u :=
              fun ⟨i, ha, hb⟩ => h2 ⟨i, hb, ha⟩
            have h2' : ¬ ∃ i : Fin C.m, C.verts (nxt i) = v ∧ C.verts i = u :=
              fun ⟨i, ha, hb⟩ => h1 ⟨i, hb, ha⟩
            dsimp [edgeUndirLoad, Fplus, Fminus, stepPlus, stepMinus]
            simp [h1, h2, h1', h2']
      let lam : ℚ := δm / (δp + δm)
      have hden_pos : 0 < δp + δm := add_pos hδp_pos hδm_pos
      have hlam_pos : 0 < lam := div_pos hδm_pos hden_pos
      have h1lam_pos : 0 < 1 - lam := by
        have : 1 - lam = δp / (δp + δm) := by
          dsimp [lam]; field_simp [ne_of_gt hden_pos]; ring
        rw [this]; exact div_pos hδp_pos hden_pos
      have hconvex : lam * singleSinkUndirCost len h.val Fplus.flow +
          (1 - lam) * singleSinkUndirCost len h.val Fminus.flow ≤
          singleSinkUndirCost len h.val F.flow := by
        unfold singleSinkUndirCost
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro u _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro v _
        split_ifs with huv
        · have hnn_len := hlen u v
          have hp_nn : 0 ≤ edgeUndirLoad Fplus.flow u v :=
            add_nonneg (Fplus.nonneg u v) (Fplus.nonneg v u)
          have hm_nn : 0 ≤ edgeUndirLoad Fminus.flow u v :=
            add_nonneg (Fminus.nonneg u v) (Fminus.nonneg v u)
          have hterm : lam * h.val (edgeUndirLoad Fplus.flow u v) +
              (1 - lam) * h.val (edgeUndirLoad Fminus.flow u v) ≤
              h.val (edgeUndirLoad F.flow u v) := by
            rcases hloads_plus_minus u v with ⟨heq1, heq2⟩ | ⟨heq1, heq2, _⟩ | ⟨heq1, heq2, _⟩
            · rw [heq1, heq2]; ring_nf; exact le_rfl
            · rw [heq1, heq2]
              exact concave_weighted_perturbation h hδp_pos hδm_pos
                (heq2 ▸ hm_nn) (heq1 ▸ hp_nn)
            · rw [heq1, heq2]
              have hc := concave_weighted_perturbation h hδm_pos hδp_pos
                (heq1 ▸ hp_nn) (heq2 ▸ hm_nn)
              have hsym : δp / (δm + δp) = 1 - lam := by
                dsimp [lam]; field_simp [ne_of_gt hden_pos]; ring
              dsimp at hc
              rw [hsym] at hc
              have hsym2 : 1 - (1 - lam) = lam := by ring
              rw [hsym2] at hc
              linarith
          have hmul := mul_le_mul_of_nonneg_left hterm hnn_len
          linarith
        · simp
      have hcard_plus : (positiveUndirEdges Fplus.flow).card < (positiveUndirEdges F.flow).card := by
        let u0 := C.verts j_bwd
        let v0 := C.verts (nxt j_bwd)
        let p0 : Fin n × Fin n := if u0 < v0 then (u0, v0) else (v0, u0)
        have hjb_pos : 0 < bwdEdge j_bwd := (Finset.mem_filter.mp hj_bwd_mem).2
        have hjb_fwd0 : fwdEdge j_bwd = 0 := by
          rcases huni u0 v0 with h0 | h0
          · exact h0
          · exfalso; exact ne_of_gt hjb_pos h0
        have hp0_mem : p0 ∈ positiveUndirEdges F.flow := by
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpos0 : 0 < F.flow u0 v0 + F.flow v0 u0 := hload_pos j_bwd
          dsimp [p0, edgeUndirLoad]
          rcases lt_trichotomy u0 v0 with hlt | heq | hgt
          · simp [hlt, hpos0]
          · exact absurd heq (hnxt_ne j_bwd)
          · have hnot : ¬ (u0 < v0) := not_lt.mpr (le_of_lt hgt)
            simp only [hnot, ↓reduceIte]; exact ⟨hgt, by linarith⟩
        have hp0_not : p0 ∉ positiveUndirEdges Fplus.flow := by
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
          intro _
          have hb_eq : bwdEdge j_bwd = δp := hj_bwd_eq
          have hnot_f : ¬ (0 < fwdEdge j_bwd) := by rw [hjb_fwd0]; exact lt_irrefl _
          have h1 : Fplus.flow u0 v0 = 0 := by
            dsimp [Fplus]; rw [stepPlus_fwd j_bwd]; simp only [hnot_f, ↓reduceIte]
          have h2 : Fplus.flow v0 u0 = 0 := by
            dsimp [Fplus]; rw [stepPlus_bwd j_bwd]; simp only [hnot_f, ↓reduceIte, hb_eq, sub_self]
          dsimp [edgeUndirLoad, p0]; split_ifs <;> linarith
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p0, hp0_mem, hp0_not⟩
        · intro p hp
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          rcases hloads_plus_minus p.1 p.2 with ⟨heq, _⟩ | ⟨_, _, hposF⟩ | ⟨_, _, hposF⟩
          · rw [← heq]; exact hp.2
          · exact hposF
          · exact hposF
      have hcard_minus : (positiveUndirEdges Fminus.flow).card < (positiveUndirEdges F.flow).card := by
        let u0 := C.verts j_fwd
        let v0 := C.verts (nxt j_fwd)
        let p0 : Fin n × Fin n := if u0 < v0 then (u0, v0) else (v0, u0)
        have hjf_pos : 0 < fwdEdge j_fwd := (Finset.mem_filter.mp hj_fwd_mem).2
        have hjf_bwd0 : bwdEdge j_fwd = 0 := by
          rcases huni u0 v0 with h0 | h0
          · exfalso; exact ne_of_gt hjf_pos h0
          · exact h0
        have hp0_mem : p0 ∈ positiveUndirEdges F.flow := by
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpos0 : 0 < F.flow u0 v0 + F.flow v0 u0 := hload_pos j_fwd
          dsimp [p0, edgeUndirLoad]
          rcases lt_trichotomy u0 v0 with hlt | heq | hgt
          · simp [hlt, hpos0]
          · exact absurd heq (hnxt_ne j_fwd)
          · have hnot : ¬ (u0 < v0) := not_lt.mpr (le_of_lt hgt)
            simp only [hnot, ↓reduceIte]; exact ⟨hgt, by linarith⟩
        have hp0_not : p0 ∉ positiveUndirEdges Fminus.flow := by
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
          intro _
          have hf_eq : fwdEdge j_fwd = δm := hj_fwd_eq
          have h1 : Fminus.flow u0 v0 = 0 := by
            dsimp [Fminus]; rw [stepMinus_fwd j_fwd, hf_eq]; (split_ifs; linarith)
          have h2 : Fminus.flow v0 u0 = 0 := by
            dsimp [Fminus]; rw [stepMinus_bwd j_fwd]; (split_ifs; linarith [hjf_bwd0])
          dsimp [edgeUndirLoad, p0]; split_ifs <;> linarith
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p0, hp0_mem, hp0_not⟩
        · intro p hp
          simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          rcases hloads_plus_minus p.1 p.2 with ⟨_, heq⟩ | ⟨_, _, hposF⟩ | ⟨_, _, hposF⟩
          · rw [← heq]; exact hp.2
          · exact hposF
          · exact hposF
      rcases le_total (singleSinkUndirCost len h.val Fplus.flow)
          (singleSinkUndirCost len h.val Fminus.flow) with hpm | hmp
      · refine ⟨Fplus, hcard_plus, ?_⟩; nlinarith
      · refine ⟨Fminus, hcard_minus, ?_⟩; nlinarith

/-- Helper induction on edge count eliminating all cycles under any `ConcaveNonnegCost`. -/
theorem concave_acyclic_aux {n : ℕ} {allowed : Fin n → Fin n → Bool}
    (hallowed_sym : ∀ u v, allowed u v = allowed v u)
    {sink : Fin n} {dem : Fin n → ℚ}
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v) (h : ConcaveNonnegCost) :
    ∀ (k : ℕ) (F : SingleSinkFlow n allowed sink dem),
      (positiveUndirEdges F.flow).card ≤ k →
      ∃ F' : SingleSinkFlow n allowed sink dem,
        IsAcyclicSingleSinkFlow F'.flow ∧
        singleSinkUndirCost len h.val F'.flow ≤ singleSinkUndirCost len h.val F.flow := by
  intro k
  induction k with
  | zero =>
    intro F hk
    let F1 := cancelAntiparallel allowed sink dem F
    obtain ⟨huni, hcard1, hcost1⟩ := cancelAntiparallel_spec F len hlen h.toSubadditive
    change (positiveUndirEdges F1.flow).card ≤ (positiveUndirEdges F.flow).card at hcard1
    have hcard0 : (positiveUndirEdges F1.flow).card = 0 := by omega
    have hno_cyc : IsEmpty (UndirFlowCycle F1.flow) := by
      refine ⟨fun C => ?_⟩
      have hm := C.m_ge_three
      have hpos0 := C.edges_pos ⟨0, by omega⟩
      let u0 := C.verts ⟨0, by omega⟩
      let v0 := C.verts ⟨1 % C.m, Nat.mod_lt _ (by omega)⟩
      have hne0 : u0 ≠ v0 := by
        intro heq
        have hinj := C.verts_inj heq
        have hval := congrArg Fin.val hinj
        dsimp at hval
        rw [Nat.mod_eq_of_lt (by omega : 1 < C.m)] at hval
        omega
      let p0 : Fin n × Fin n := if u0 < v0 then (u0, v0) else (v0, u0)
      have hpos0' : 0 < F1.flow u0 v0 + F1.flow v0 u0 := hpos0
      have hp0 : p0 ∈ positiveUndirEdges F1.flow := by
        simp only [positiveUndirEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [p0, edgeUndirLoad]
        rcases lt_trichotomy u0 v0 with hlt | heq | hgt
        · simp [hlt, hpos0']
        · exact absurd heq hne0
        · have hnot : ¬ (u0 < v0) := not_lt.mpr (le_of_lt hgt)
          simp only [hnot, ↓reduceIte]; exact ⟨hgt, by linarith⟩
      rw [Finset.card_eq_zero.mp hcard0] at hp0
      exact Finset.notMem_empty p0 hp0
    exact ⟨F1, ⟨huni, hno_cyc⟩, hcost1⟩
  | succ k ih =>
    intro F hk
    let F1 := cancelAntiparallel allowed sink dem F
    obtain ⟨huni1, hcard1, hcost1⟩ := cancelAntiparallel_spec F len hlen h.toSubadditive
    change (positiveUndirEdges F1.flow).card ≤ (positiveUndirEdges F.flow).card at hcard1
    by_cases hcyc : Nonempty (UndirFlowCycle F1.flow)
    · rcases hcyc with ⟨C⟩
      obtain ⟨F2, hcard2, hcost2⟩ :=
        concave_eliminate_one_cycle hallowed_sym F1 huni1 C len hlen h
      have hle_k : (positiveUndirEdges F2.flow).card ≤ k := by omega
      obtain ⟨F', hacyc', hcost'⟩ := ih F2 hle_k
      exact ⟨F', hacyc', le_trans hcost' (le_trans hcost2 hcost1)⟩
    · rw [not_nonempty_iff] at hcyc
      exact ⟨F1, ⟨huni1, hcyc⟩, hcost1⟩

/-- **Concave Single-Sink Acyclicity Theorem (`concave_single_sink_acyclic_opt`):**
Under any monotone concave cost `h`, **every** single-sink flow `F` can be converted into an
acyclic (tree-supported) single-sink flow `F'` without increasing cost. -/
theorem concave_single_sink_acyclic_opt {n : ℕ} {allowed : Fin n → Fin n → Bool}
    (hallowed_sym : ∀ u v, allowed u v = allowed v u)
    {sink : Fin n} {dem : Fin n → ℚ}
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v) (h : ConcaveNonnegCost)
    (F : SingleSinkFlow n allowed sink dem) :
    ∃ F' : SingleSinkFlow n allowed sink dem,
      IsAcyclicSingleSinkFlow F'.flow ∧
      singleSinkUndirCost len h.val F'.flow ≤ singleSinkUndirCost len h.val F.flow :=
  concave_acyclic_aux hallowed_sym len hlen h (positiveUndirEdges F.flow).card F le_rfl

/-- Cost of purchasing an integer bundle `mult : Fin k → ℕ` of cables `(cables j).cost`. -/
def cableBundleCost {k : ℕ} (cables : Fin k → CableSpec) (mult : Fin k → ℕ) : ℚ :=
  ∑ j : Fin k, (mult j : ℚ) * (cables j).cost

/-- Total capacity provided by cable bundle `mult`. -/
def cableBundleCap {k : ℕ} (cables : Fin k → CableSpec) (mult : Fin k → ℕ) : ℚ :=
  ∑ j : Fin k, (mult j : ℚ) * (cables j).cap

/-- A valid integral cable assignment for flow `x`: `x ≤ cableBundleCap cables mult`. -/
def IsValidCableBundle {k : ℕ} (cables : Fin k → CableSpec) (mult : Fin k → ℕ) (x : ℚ) : Prop :=
  x ≤ cableBundleCap cables mult

/-- **Single-Type Integral Realization of `cableConcaveEnvelope`:**
For any `x ≥ 0`, there exists an integral cable multiplicity using a single cable type whose
bundle cost is at most `(cableConcaveEnvelope hk cables).val x`. -/
theorem cable_bundle_exists_le_envelope {k : ℕ} (hk : 0 < k) (cables : Fin k → CableSpec)
    {x : ℚ} (hx : 0 ≤ x) :
    ∃ mult : Fin k → ℕ, IsValidCableBundle cables mult x ∧
      cableBundleCost cables mult ≤ (cableConcaveEnvelope hk cables).val x := by
  by_cases hx0 : x ≤ 0
  · have hxz : x = 0 := le_antisymm hx0 hx
    subst hxz
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [IsValidCableBundle, cableBundleCap]
    · simp [cableBundleCost, (cableConcaveEnvelope hk cables).zero_eq]
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    let vals := Finset.univ.image fun j : Fin k =>
      (fixedPlusLinearCost (cables j).cost ((cables j).cost / (cables j).cap)
        (cables j).cost_nonneg (div_nonneg (cables j).cost_nonneg (le_of_lt (cables j).cap_pos))).val x
    have hne : vals.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem vals hne)
    let m : ℕ := Nat.ceil (x / (cables j₀).cap)
    let mult : Fin k → ℕ := fun j => if j = j₀ then m else 0
    refine ⟨mult, ?_, ?_⟩
    · unfold IsValidCableBundle cableBundleCap
      have hsum : (∑ j : Fin k, (mult j : ℚ) * (cables j).cap) = (m : ℚ) * (cables j₀).cap := by
        rw [Finset.sum_eq_single j₀]
        · simp [mult]
        · intro b _ hb; simp [mult, hb]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hsum]
      have hceil : x / (cables j₀).cap ≤ (m : ℚ) := Nat.le_ceil (x / (cables j₀).cap)
      exact (div_le_iff₀ (cables j₀).cap_pos).mp hceil
    · unfold cableBundleCost
      have hsum : (∑ j : Fin k, (mult j : ℚ) * (cables j).cost) = (m : ℚ) * (cables j₀).cost := by
        rw [Finset.sum_eq_single j₀]
        · simp [mult]
        · intro b _ hb; simp [mult, hb]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hsum]
      have hlt_one : (m : ℚ) < x / (cables j₀).cap + 1 := by
        have hx_nn : 0 ≤ x / (cables j₀).cap :=
          div_nonneg (le_of_lt hx_pos) (le_of_lt (cables j₀).cap_pos)
        exact Nat.ceil_lt_add_one hx_nn
      have hmul_le : (m : ℚ) * (cables j₀).cost ≤
          (cables j₀).cost + ((cables j₀).cost / (cables j₀).cap) * x := by
        have h1 : (m : ℚ) * (cables j₀).cost ≤
            (x / (cables j₀).cap + 1) * (cables j₀).cost :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt_one) (cables j₀).cost_nonneg
        have h2 : (x / (cables j₀).cap + 1) * (cables j₀).cost =
            (cables j₀).cost + ((cables j₀).cost / (cables j₀).cap) * x := by ring
        linarith
      have hmin_eq : (cableConcaveEnvelope hk cables).val x =
          (cables j₀).cost + ((cables j₀).cost / (cables j₀).cap) * x := by
        change vals.min' hne = _
        rw [← hj₀]
        simp [fixedPlusLinearCost, hx0]
      linarith

/-- **Multi-Cable `2`-Approximation Envelope Lemma (`cable_envelope_le_two_mul_bundle`):**
For **every** valid integral cable bundle `mult : Fin k → ℕ` serving flow `x ≥ 0`,
`(cableConcaveEnvelope hk cables).val x ≤ 2 * cableBundleCost cables mult`. -/
theorem cable_envelope_le_two_mul_bundle {k : ℕ} (hk : 0 < k) (cables : Fin k → CableSpec)
    {x : ℚ} (hx : 0 ≤ x) (mult : Fin k → ℕ) (hvalid : IsValidCableBundle cables mult x) :
    (cableConcaveEnvelope hk cables).val x ≤ 2 * cableBundleCost cables mult := by
  by_cases hx0 : x ≤ 0
  · have hxz : x = 0 := le_antisymm hx0 hx
    subst hxz
    rw [(cableConcaveEnvelope hk cables).zero_eq]
    apply mul_nonneg (by norm_num)
    unfold cableBundleCost
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (cables j).cost_nonneg
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    have hS_ne : (Finset.univ.filter fun j : Fin k => 0 < mult j).Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hcap0 : cableBundleCap cables mult = 0 := by
        unfold cableBundleCap
        apply Finset.sum_eq_zero
        intro j _
        have hmj : mult j = 0 := by
          by_contra hpos
          have hm : j ∈ Finset.univ.filter fun i : Fin k => 0 < mult i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hpos⟩
          rw [hmt] at hm
          exact Finset.notMem_empty j hm
        simp [hmj]
      unfold IsValidCableBundle at hvalid
      linarith
    let active := Finset.univ.filter fun j : Fin k => 0 < mult j
    let slopes := active.image fun j : Fin k => (cables j).cost / (cables j).cap
    have hsl_ne : slopes.Nonempty := Finset.image_nonempty.mpr hS_ne
    obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.mem_image.mp (Finset.min'_mem slopes hsl_ne)
    have hjstar_pos : 1 ≤ mult jstar := (Finset.mem_filter.mp hjstar_mem).2
    have hslope_le : ∀ j ∈ active,
        (cables jstar).cost / (cables jstar).cap ≤ (cables j).cost / (cables j).cap := by
      intro j hj
      have := Finset.min'_le slopes _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rwa [← hjstar_eq] at this
    have hc_le : (cables jstar).cost ≤ cableBundleCost cables mult := by
      unfold cableBundleCost
      have hterm : (cables jstar).cost ≤ (mult jstar : ℚ) * (cables jstar).cost := by
        have h1 : (1 : ℚ) ≤ (mult jstar : ℚ) := by exact_mod_cast hjstar_pos
        nlinarith [(cables jstar).cost_nonneg]
      have hsingle := Finset.single_le_sum
        (fun j _ => mul_nonneg (Nat.cast_nonneg (mult j)) (cables j).cost_nonneg)
        (Finset.mem_univ jstar)
      linarith
    have hlin_le : ((cables jstar).cost / (cables jstar).cap) * x ≤
        cableBundleCost cables mult := by
      have hslope_nn : 0 ≤ (cables jstar).cost / (cables jstar).cap :=
        div_nonneg (cables jstar).cost_nonneg (le_of_lt (cables jstar).cap_pos)
      have hcap_active : x ≤ ∑ j ∈ active, (mult j : ℚ) * (cables j).cap := by
        have hcap_eq : cableBundleCap cables mult =
            ∑ j ∈ active, (mult j : ℚ) * (cables j).cap := by
          unfold cableBundleCap
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun j : Fin k => 0 < mult j)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ 0 < mult j),
              (mult j : ℚ) * (cables j).cap = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have h0 : mult j = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
            simp [h0]
          rw [hzero, add_zero]
        rw [← hcap_eq]; exact hvalid
      calc ((cables jstar).cost / (cables jstar).cap) * x
          ≤ ((cables jstar).cost / (cables jstar).cap) *
              ∑ j ∈ active, (mult j : ℚ) * (cables j).cap :=
            mul_le_mul_of_nonneg_left hcap_active hslope_nn
        _ = ∑ j ∈ active, ((mult j : ℚ) * (cables j).cap) *
              ((cables jstar).cost / (cables jstar).cap) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ j ∈ active, ((mult j : ℚ) * (cables j).cap) *
              ((cables j).cost / (cables j).cap) := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hslope_le j hj)
              (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (cables j).cap_pos))
        _ = ∑ j ∈ active, (mult j : ℚ) * (cables j).cost := by
            apply Finset.sum_congr rfl
            intro j _
            field_simp [ne_of_gt (cables j).cap_pos]
        _ ≤ cableBundleCost cables mult := by
            unfold cableBundleCost
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (cables j).cost_nonneg)
    have henv_le : (cableConcaveEnvelope hk cables).val x ≤
        (cables jstar).cost + ((cables jstar).cost / (cables jstar).cap) * x := by
      let g : Fin k → ConcaveNonnegCost := fun j =>
        fixedPlusLinearCost (cables j).cost ((cables j).cost / (cables j).cap)
          (cables j).cost_nonneg
          (div_nonneg (cables j).cost_nonneg (le_of_lt (cables j).cap_pos))
      have hmin : (cableConcaveEnvelope hk cables).val x ≤ (g jstar).val x := by
        change (Finset.univ.image fun j : Fin k => (g j).val x).min'
            (Finset.image_nonempty.mpr ⟨jstar, Finset.mem_univ _⟩) ≤ (g jstar).val x
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨jstar, Finset.mem_univ _, rfl⟩)
      have hj_eq : (g jstar).val x =
          (cables jstar).cost + ((cables jstar).cost / (cables jstar).cap) * x := by
        simp only [g, fixedPlusLinearCost, hx0, ↓reduceIte]
      linarith
    linarith

/-- **`Salman–Cheriyan–Ravi–Subramanian '01` Single-Sink `≤ 2 OPT` Acyclic Theorem
(`scrs01_cable_buy_at_bulk_two_approx_tree`):**
For any single-sink multi-cable Buy-at-Bulk instance `(allowed, sink, dem, len, cables)` and any
(possibly cyclic!) flow `F` equipped with valid edge cable bundles `mult`, there exists an
**acyclic** single-sink flow `F'` and valid edge cable bundles `mult'` whose total cable cost is
at most **`2`** times the total cable cost of `(F, mult)`. -/
theorem scrs01_cable_buy_at_bulk_two_approx_tree {n k : ℕ} (hk : 0 < k)
    (cables : Fin k → CableSpec) {allowed : Fin n → Fin n → Bool}
    (hallowed_sym : ∀ u v, allowed u v = allowed v u)
    {sink : Fin n} {dem : Fin n → ℚ}
    (len : Fin n → Fin n → ℚ) (hlen : ∀ u v, 0 ≤ len u v)
    (F : SingleSinkFlow n allowed sink dem)
    (mult : Fin n → Fin n → Fin k → ℕ)
    (hmult : ∀ u v, u < v → IsValidCableBundle cables (mult u v) (edgeUndirLoad F.flow u v)) :
    ∃ (F' : SingleSinkFlow n allowed sink dem) (mult' : Fin n → Fin n → Fin k → ℕ),
      IsAcyclicSingleSinkFlow F'.flow ∧
      (∀ u v, u < v → IsValidCableBundle cables (mult' u v) (edgeUndirLoad F'.flow u v)) ∧
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then len u v * cableBundleCost cables (mult' u v) else 0) ≤
      2 * (∑ u : Fin n, ∑ v : Fin n,
        if u < v then len u v * cableBundleCost cables (mult u v) else 0) := by
  let hEnv := cableConcaveEnvelope hk cables
  obtain ⟨F', hacyc', hcost'⟩ :=
    concave_single_sink_acyclic_opt hallowed_sym len hlen hEnv F
  have hex_bundle : ∀ u v : Fin n,
      ∃ b : Fin k → ℕ, IsValidCableBundle cables b (edgeUndirLoad F'.flow u v) ∧
        cableBundleCost cables b ≤ hEnv.val (edgeUndirLoad F'.flow u v) := fun u v =>
    cable_bundle_exists_le_envelope hk cables (add_nonneg (F'.nonneg u v) (F'.nonneg v u))
  let mult' : Fin n → Fin n → Fin k → ℕ := fun u v => Classical.choose (hex_bundle u v)
  refine ⟨F', mult', hacyc', ?_, ?_⟩
  · intro u v _
    exact (Classical.choose_spec (hex_bundle u v)).1
  · have hstep1 : (∑ u : Fin n, ∑ v : Fin n,
        if u < v then len u v * cableBundleCost cables (mult' u v) else 0) ≤
        singleSinkUndirCost len hEnv.val F'.flow := by
      unfold singleSinkUndirCost
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (Classical.choose_spec (hex_bundle u v)).2 (hlen u v)
      · exact le_rfl
    have hstep2 : singleSinkUndirCost len hEnv.val F.flow ≤
        2 * (∑ u : Fin n, ∑ v : Fin n,
          if u < v then len u v * cableBundleCost cables (mult u v) else 0) := by
      unfold singleSinkUndirCost
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      split_ifs with huv
      · have h2 := cable_envelope_le_two_mul_bundle hk cables
          (add_nonneg (F.nonneg u v) (F.nonneg v u)) (mult u v) (hmult u v huv)
        have hmul := mul_le_mul_of_nonneg_left h2 (hlen u v)
        dsimp [edgeUndirLoad]
        linarith
      · simp
    linarith

/-- **`Salman–Cheriyan–Ravi–Subramanian '01` Exact `8 / 7` Cyclic Separation Witness
(`scrs01_eight_sevenths_cyclic_separation_witness`):**
On the `3`-vertex triangle `{0, 1, 2}` with sink `2`, demands `dem 0 = 3, dem 1 = 3`, edge
lengths `ℓ(0, 2) = 2, ℓ(1, 2) = 2, ℓ(0, 1) = 1`, and capacity-`2` link cost `f(x) = ⌈x / 2⌉`:
1. Every valid acyclic (tree-supported) single-sink flow incurs cost at least `8`;
2. The cyclic split flow (`0 → 1: 1`, `0 → 2: 2`, `1 → 2: 4`) is valid and incurs cost `7`;
3. Exact acyclic-to-cyclic separation ratio is `8 / 7` (`1 < 8 / 7 < 2`). -/
theorem scrs01_eight_sevenths_cyclic_separation_witness :
    let allowed : Fin 3 → Fin 3 → Bool := fun u v => decide (u ≠ v)
    let len : Fin 3 → Fin 3 → ℚ := fun u v =>
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 2
    let dem : Fin 3 → ℚ := ![3, 3, 0]
    let f := cableCeilingCost 2 1 (by norm_num) (by norm_num)
    (∀ F : SingleSinkFlow 3 allowed 2 dem,
      IsAcyclicSingleSinkFlow F.flow →
      8 ≤ singleSinkUndirCost len f.val F.flow) ∧
    (∃ F_cyc : SingleSinkFlow 3 allowed 2 dem,
      singleSinkUndirCost len f.val F_cyc.flow = 7) ∧
    ((1 : ℚ) < 8 / 7 ∧ (8 : ℚ) / 7 < 2) := by
  intro allowed len dem f
  refine ⟨?_, ?_, by norm_num⟩
  · intro F hacyc
    have hc0 := F.conserve 0 (by decide)
    have hc1 := F.conserve 1 (by decide)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, F.no_self 0] at hc0
    rw [Fin.sum_univ_three, Fin.sum_univ_three, F.no_self 1] at hc1
    have hc0' : F.flow 0 1 + F.flow 0 2 - (F.flow 1 0 + F.flow 2 0) = 3 := by
      dsimp [dem] at hc0; linarith
    have hc1' : F.flow 1 0 + F.flow 1 2 - (F.flow 0 1 + F.flow 2 1) = 3 := by
      dsimp [dem] at hc1; linarith
    have hcost_eq : singleSinkUndirCost len f.val F.flow =
        1 * f.val (F.flow 0 1 + F.flow 1 0) +
        2 * f.val (F.flow 0 2 + F.flow 2 0) +
        2 * f.val (F.flow 1 2 + F.flow 2 1) := by
      unfold singleSinkUndirCost edgeUndirLoad
      rw [Fin.sum_univ_three]
      simp [Fin.sum_univ_three, len]
    rw [hcost_eq]
    have h01_nn := F.nonneg 0 1
    have h10_nn := F.nonneg 1 0
    have h02_nn := F.nonneg 0 2
    have h20_nn := F.nonneg 2 0
    have h12_nn := F.nonneg 1 2
    have h21_nn := F.nonneg 2 1
    have hceil_ge2 : ∀ x : ℚ, 2 < x → 2 ≤ f.val x := by
      intro x hx
      have hxnot : ¬ (x ≤ 0) := by linarith
      simp only [f, cableCeilingCost, hxnot, ↓reduceIte, one_mul]
      have hlt : ((1 : ℕ) : ℚ) < x / 2 := by norm_num; linarith
      have h2 : 1 < Nat.ceil (x / 2) := (Nat.lt_ceil).mpr hlt
      exact_mod_cast h2
    have hceil_ge3 : ∀ x : ℚ, 4 < x → 3 ≤ f.val x := by
      intro x hx
      have hxnot : ¬ (x ≤ 0) := by linarith
      simp only [f, cableCeilingCost, hxnot, ↓reduceIte, one_mul]
      have hlt : ((2 : ℕ) : ℚ) < x / 2 := by norm_num; linarith
      have h3 : 2 < Nat.ceil (x / 2) := (Nat.lt_ceil).mpr hlt
      exact_mod_cast h3
    have hf_nn : ∀ x : ℚ, 0 ≤ x → 0 ≤ f.val x := f.nonneg
    have hnot_all3 : ¬ (0 < edgeUndirLoad F.flow 0 1 ∧
        0 < edgeUndirLoad F.flow 1 2 ∧ 0 < edgeUndirLoad F.flow 2 0) := by
      rintro ⟨hp01, hp12, hp20⟩
      let C : UndirFlowCycle F.flow :=
        { m := 3
          m_ge_three := le_rfl
          verts := ![0, 1, 2]
          verts_inj := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
          edges_pos := by
            intro i
            fin_cases i
            · exact hp01
            · exact hp12
            · exact hp20 }
      exact hacyc.2.false C
    have hsum_23 : 6 ≤ (F.flow 0 2 - F.flow 2 0) + (F.flow 1 2 - F.flow 2 1) := by linarith
    by_cases h01 : 0 < F.flow 0 1 + F.flow 1 0
    · by_cases h02 : 0 < F.flow 0 2 + F.flow 2 0
      · have h12_0 : F.flow 1 2 + F.flow 2 1 = 0 := by
          by_contra hne
          have hpos12 : 0 < edgeUndirLoad F.flow 1 2 :=
            lt_of_le_of_ne (add_nonneg h12_nn h21_nn) (Ne.symm hne)
          have hpos20 : 0 < edgeUndirLoad F.flow 2 0 := by
            dsimp [edgeUndirLoad]; linarith
          exact hnot_all3 ⟨h01, hpos12, hpos20⟩
        have h12_z : F.flow 1 2 = 0 := by linarith
        have h21_z : F.flow 2 1 = 0 := by linarith
        have h01_gt2 : 2 < F.flow 0 1 + F.flow 1 0 := by linarith
        have h02_gt4 : 4 < F.flow 0 2 + F.flow 2 0 := by linarith
        have hf01 := hceil_ge2 _ h01_gt2
        have hf02 := hceil_ge3 _ h02_gt4
        have hf12 := hf_nn _ (add_nonneg h12_nn h21_nn)
        linarith
      · have h02_z : F.flow 0 2 = 0 := by linarith
        have h20_z : F.flow 2 0 = 0 := by linarith
        have h01_gt2 : 2 < F.flow 0 1 + F.flow 1 0 := by linarith
        have h12_gt4 : 4 < F.flow 1 2 + F.flow 2 1 := by linarith
        have hf01 := hceil_ge2 _ h01_gt2
        have hf02 := hf_nn _ (add_nonneg h02_nn h20_nn)
        have hf12 := hceil_ge3 _ h12_gt4
        linarith
    · have h01_z : F.flow 0 1 = 0 := by linarith
      have h10_z : F.flow 1 0 = 0 := by linarith
      have h02_gt2 : 2 < F.flow 0 2 + F.flow 2 0 := by linarith
      have h12_gt2 : 2 < F.flow 1 2 + F.flow 2 1 := by linarith
      have hf01 := hf_nn _ (add_nonneg h01_nn h10_nn)
      have hf02 := hceil_ge2 _ h02_gt2
      have hf12 := hceil_ge2 _ h12_gt2
      linarith
  · let F_cyc : SingleSinkFlow 3 allowed 2 dem :=
      { flow := fun u v =>
          if u = 0 ∧ v = 1 then 1
          else if u = 0 ∧ v = 2 then 2
          else if u = 1 ∧ v = 2 then 4
          else 0
        nonneg := fun u v => by split_ifs <;> norm_num
        no_self := fun u => by fin_cases u <;> simp
        support_allowed := fun u v huv => by
          fin_cases u <;> fin_cases v <;> simp_all [allowed]
        conserve := fun u hu => by
          fin_cases u
          · simp [Fin.sum_univ_three, dem]; norm_num
          · simp [dem]; norm_num
          · exact absurd rfl hu }
    refine ⟨F_cyc, ?_⟩
    have hc_half : (Nat.ceil ((1 : ℚ) / 2) : ℚ) = 1 := by
      have hceil_eq : Nat.ceil ((1 : ℚ) / 2) = 1 :=
        le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
      exact_mod_cast hceil_eq
    unfold singleSinkUndirCost edgeUndirLoad
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, F_cyc, len, f, cableCeilingCost]
    norm_num [hc_half]

end PNP.BuyAtBulkSubadditiveAndTreeRedCore
