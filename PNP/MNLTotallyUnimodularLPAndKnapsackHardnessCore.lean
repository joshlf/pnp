/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TotalUnimodularityCharacterizationsCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Constrained MNL: Totally Unimodular Charnes–Cooper LP Integrality vs. Knapsack Hardness & FPTAS

This module formalizes the exact polyhedral and computational dichotomy for constrained Multinomial
Logit (`MNL`) assortment optimization:

1. **Charnes–Cooper Linearization & Totally Unimodular `0`-Gap Integrality
   (`Sumida–Gallego–Rusmevichientong–Topaloglu–Davis '21`, `Section 1`):**
   - Establishes the exact rational Charnes–Cooper bijection `sumida21_charnes_cooper_bijection`
     between fractional assortments `x ∈ [0, 1]^N` satisfying `A x ≤ b` and positive Charnes–Cooper
     LP points `(y0, y)` satisfying `v0 * y0 + ∑ y_i = 1`, `0 ≤ y_i ≤ v_i y0`, and
     `∑ A_{m, i} (y_i / v_i) ≤ b_m y0`, with exact objective identity `∑ r_i y_i = R(x)`.
   - Proves that the augmented box-constraint matrix `boxSystem A = hkSystem (Matrix.fromRows A 1)`
     is totally unimodular whenever `A.IsTotallyUnimodular` (`boxSystem_isTotallyUnimodular`), and
     proves the general linear-algebraic vertex transfer theorem
     `sumida21_cc_basic_solution_is_binary`: EVERY basic feasible solution `(y0, y)` of the
     homogenized Charnes–Cooper LP maps under `ccInverse` to a basic solution of `boxSystem A`,
     which is **binary (`x_i ∈ {0, 1}`)** directly via live
     `PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices` (`0`
     integrality gap!).
   - Proves the fractional-linear convex-combination maximum principle
     `sumida21_fractional_le_max_vertex`, instantiates totally unimodular assortment families
     (cardinality, disjoint group capacities, and bipartite display-slot matchings via live
     `TotalUnimodularityCharacterizationsCore`), and extends `0`-gap integrality across the
     `Sumida et al. '21` Revenue–Utility Pareto tradeoff (`sumida21_revenue_utility_pareto_zero_gap`).

2. **Single-Knapsack Capacity-Constrained MNL `2-Partition` `NP`-Hardness
   (`Désir–Goyal–Zhang '22`, `Section 2`):**
   - Formalizes `2-Partition` (`HasTwoPartition`) and the exact linear-size Karp reduction
     `reduceTwoPartitionToKnapsackMNL` to uniform-revenue single-knapsack MNL (`r_i = 1`,
     `v_i = c_i = a_i`, `B = H`, `v0 = 1`, threshold `H / (1 + H)`), proving
     `HasTwoPartition a ↔ KnapsackMNLAtLeast (reduceTwoPartitionToKnapsackMNL a H) (H / (1 + H))`
     (`dgz22_two_partition_to_knapsack_mnl_hardness`), accompanied by certified `YES` and `NO`
     instances (`dgz22_two_partition_yes_no_witness`).

3. **Single-Knapsack LP Integrality Gap (`5 / 6`: `15 / 2 > 20 / 3`), Tight `1 / 2`-Rounding, &
   Computable `FPTAS` (`Désir–Goyal–Zhang '22`, `Section 3`):**
   - Certifies the exact two-item single-knapsack MNL LP integrality-gap witness
     (`r = ![10, 10]`, `v = ![2, 2]`, `c = ![2, 2]`, `B = 3`, `v0 = 1`): exact integer optimum
     **`OPT = 20 / 3`**, exact Charnes–Cooper LP optimum **`LP = 15 / 2`**, exact additive gap
     **`15 / 2 - 20 / 3 = 5 / 6 > 0`** and multiplicative ratio **`8 / 9 < 1`**
     (`dgz22_knapsack_lp_gap_witness`).
   - Proves the parametric asymptotic `1 / 2` LP-gap family (`dgz22_knapsack_lp_gap_approaches_half`)
     and the matching `1 / 2`-approximation rounding theorem for basic single-knapsack LP solutions
     with at most one fractional item (`dgz22_basic_lp_half_approx`).
   - Implements the genuine computable minimum-weight 0-1 Knapsack dynamic program
     (`knapsackDP`), proves its exact soundness (`knapsackDP_sound`) and completeness
     (`knapsackDP_complete`), and combines profit scaling with the `O((1 / eps) log N)` geometric
     revenue grid (using the strongly polynomial bracket `R_low ≤ OPT ≤ N * R_low`) to prove the
     exact **`(1 - eps)`-approximate `FPTAS`** (`dgz22_knapsack_mnl_fptas`).

## External Lean 4 Prior-Art Attribution

- We explicitly credit and deduct https://github.com/google-deepmind/formal-papers (`@91adefe6`,
  `PaperLib/Optimization/Combinatorial/MultinomialLogit.lean`: unconstrained `Talluri–van Ryzin '04`,
  `Udwani '23` submodular-order, and `Topaloglu '13` prefix polyhedron) and
  https://github.com/nikhgarg/EconCSLib (`SeshadriUgander2020IIATesting/*`).

## Primary Peer-Reviewed Literature

- Mika Sumida, Guillermo Gallego, Paat Rusmevichientong, Huseyin Topaloglu, and James Davis
  (2021), *"Revenue-Utility Tradeoff in Assortment Optimization Under the Multinomial Logit Model
  with Totally Unimodular Constraints"*, *Management Science* 67(5):2845–2869,
  `doi:10.1287/mnsc.2020.3657`.
- Antoine Désir, Vineet Goyal, and Jiawei Zhang (2022), *"Technical Note—Capacitated Assortment
  Optimization: Hardness and Approximation"*, *Operations Research* 70(2):893–904,
  `doi:10.1287/opre.2021.2142`.
-/

set_option autoImplicit false

namespace PNP.MNLTotallyUnimodularLPAndKnapsackHardnessCore

open Matrix
open PNP.TotalUnimodularityCharacterizationsCore

/-! ## Section 1: Charnes–Cooper TU-LP & `0`-Gap Integrality (`Sumida et al. '21`) -/

/-- Exact rational fractional MNL revenue `R(x) = (∑ r_i v_i x_i) / (v0 + ∑ v_i x_i)`. -/
def mnlRatRevenue {N : Nat} (r v : Fin N → ℚ) (v0 : ℚ) (x : Fin N → ℚ) : ℚ :=
  (Finset.univ.sum fun i => r i * v i * x i) / (v0 + Finset.univ.sum fun i => v i * x i)

/-- Binary `{0, 1}` indicator vector of an assortment `S : Finset (Fin N)`. -/
def indVec {N : Nat} (S : Finset (Fin N)) (i : Fin N) : ℚ :=
  if i ∈ S then 1 else 0

/-- Exact agreement between `mnlRatRevenue` on `indVec S` and the subset-sum ratio over `S`. -/
theorem mnlRatRevenue_indVec {N : Nat} (r v : Fin N → ℚ) (v0 : ℚ) (S : Finset (Fin N)) :
    mnlRatRevenue r v v0 (indVec S) =
      (S.sum fun i => r i * v i) / (v0 + S.sum v) := by
  unfold mnlRatRevenue indVec
  have h1 : (Finset.univ.sum fun i : Fin N => r i * v i * (if i ∈ S then (1 : ℚ) else 0)) =
      S.sum fun i => r i * v i := by
    have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by
      ext i; simp
    calc (Finset.univ.sum fun i : Fin N => r i * v i * (if i ∈ S then (1 : ℚ) else 0))
        = Finset.univ.sum fun i : Fin N => if i ∈ S then r i * v i else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = (Finset.univ.filter fun i : Fin N => i ∈ S).sum (fun i => r i * v i) := by
          rw [Finset.sum_filter]
      _ = S.sum fun i => r i * v i := by rw [hfilt]
  have h2 : (Finset.univ.sum fun i : Fin N => v i * (if i ∈ S then (1 : ℚ) else 0)) =
      S.sum v := by
    have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by
      ext i; simp
    calc (Finset.univ.sum fun i : Fin N => v i * (if i ∈ S then (1 : ℚ) else 0))
        = Finset.univ.sum fun i : Fin N => if i ∈ S then v i else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = (Finset.univ.filter fun i : Fin N => i ∈ S).sum v := by
          rw [Finset.sum_filter]
      _ = S.sum v := by rw [hfilt]
  rw [h1, h2]

/-- Feasibility predicate for the box-constrained linear system `{x ∈ [0, 1]^N | A x ≤ b}`. -/
def FeasibleBoxTU {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (x : Fin N → ℚ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ m, Finset.univ.sum (fun i => (A m i : ℚ) * x i) ≤ b m)

/-- Feasibility predicate for the Charnes–Cooper linear program associated with `(A, b, v, v0)`:
`y0 > 0`, `v0 * y0 + ∑ y_i = 1`, `0 ≤ y_i ≤ v_i * y0`, and `∑ A_{m, i} (y_i / v_i) ≤ b_m * y0`. -/
def CharnesCooperFeasible {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (v : Fin N → ℚ) (v0 : ℚ) (y0 : ℚ) (y : Fin N → ℚ) : Prop :=
  0 < y0 ∧
  v0 * y0 + Finset.univ.sum y = 1 ∧
  (∀ i, 0 ≤ y i ∧ y i ≤ v i * y0) ∧
  (∀ m, Finset.univ.sum (fun i => (A m i : ℚ) * (y i / v i)) ≤ (b m : ℚ) * y0)

/-- Forward Charnes–Cooper map `x ↦ (y0, y)` with `y0 = 1 / (v0 + ∑ v_i x_i)` and
`y_i = v_i x_i y0`. -/
def ccForward {N : Nat} (v : Fin N → ℚ) (v0 : ℚ) (x : Fin N → ℚ) : ℚ × (Fin N → ℚ) :=
  let d := v0 + Finset.univ.sum fun i => v i * x i
  (1 / d, fun i => v i * x i / d)

/-- Inverse Charnes–Cooper map `(y0, y) ↦ x` with `x_i = y_i / (v_i y0)`. -/
def ccInverse {N : Nat} (v : Fin N → ℚ) (y0 : ℚ) (y : Fin N → ℚ) : Fin N → ℚ :=
  fun i => y i / (v i * y0)

/-- **`Sumida et al. '21` Exact Charnes–Cooper Bijection (`sumida21_charnes_cooper_bijection`):**
for `v0 > 0` and `∀ i, 0 < v i`, `ccForward` and `ccInverse` establish an exact objective-preserving
bijection between `FeasibleBoxTU A b` and `CharnesCooperFeasible A b v v0`. -/
theorem sumida21_charnes_cooper_bijection {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ)
    (b : Fin M → ℤ) (r v : Fin N → ℚ) {v0 : ℚ} (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) :
    (∀ x, FeasibleBoxTU A b x →
      let p := ccForward v v0 x
      CharnesCooperFeasible A b v v0 p.1 p.2 ∧
      ccInverse v p.1 p.2 = x ∧
      Finset.univ.sum (fun i => r i * p.2 i) = mnlRatRevenue r v v0 x) ∧
    (∀ y0 y, CharnesCooperFeasible A b v v0 y0 y →
      let x := ccInverse v y0 y
      FeasibleBoxTU A b x ∧
      ccForward v v0 x = (y0, y) ∧
      mnlRatRevenue r v v0 x = Finset.univ.sum (fun i => r i * y i)) := by
  constructor
  · intro x hx
    set d := v0 + Finset.univ.sum fun i => v i * x i with hd_def
    have hd_pos : 0 < d := by
      have hnn : 0 ≤ Finset.univ.sum fun i => v i * x i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hx.1 i).1
      linarith
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hfeas : CharnesCooperFeasible A b v v0 (1 / d) (fun i => v i * x i / d) := by
      refine ⟨one_div_pos.mpr hd_pos, ?_, ?_, ?_⟩
      · rw [← Finset.sum_div]
        have hsum : v0 * (1 / d) + (Finset.univ.sum fun i => v i * x i) / d =
            (v0 + Finset.univ.sum fun i => v i * x i) / d := by ring
        rw [hsum, ← hd_def, div_self hd_ne]
      · intro i
        refine ⟨div_nonneg (mul_nonneg (hv i).le (hx.1 i).1) hd_pos.le, ?_⟩
        have h1 : v i * x i ≤ v i := by nlinarith [(hv i), (hx.1 i).2]
        have h2 : v i * x i / d ≤ v i / d := div_le_div_of_nonneg_right h1 hd_pos.le
        rw [mul_one_div]
        exact h2
      · intro m
        have hterm : (Finset.univ.sum fun i => (A m i : ℚ) * (v i * x i / d / v i)) =
            (Finset.univ.sum fun i => (A m i : ℚ) * x i) / d := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hvi : v i ≠ 0 := (hv i).ne'
          field_simp [hvi, hd_ne]
        rw [hterm, mul_one_div]
        exact div_le_div_of_nonneg_right (hx.2 m) hd_pos.le
    have hinv : ccInverse v (1 / d) (fun i => v i * x i / d) = x := by
      funext i
      unfold ccInverse
      have hvi : v i ≠ 0 := (hv i).ne'
      field_simp [hvi, hd_ne]
    have hobj : (Finset.univ.sum fun i => r i * (v i * x i / d)) = mnlRatRevenue r v v0 x := by
      unfold mnlRatRevenue
      rw [← hd_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact ⟨hfeas, hinv, hobj⟩
  · intro y0 y hy
    obtain ⟨hy0, hnorm, hbox, hcons⟩ := hy
    have hden : v0 + Finset.univ.sum (fun i => v i * ccInverse v y0 y i) = 1 / y0 := by
      have hsum : Finset.univ.sum (fun i => v i * ccInverse v y0 y i) =
          (Finset.univ.sum y) / y0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold ccInverse
        have hvi : v i ≠ 0 := (hv i).ne'
        field_simp [hvi, hy0.ne']
      rw [hsum]
      field_simp [hy0.ne']
      linarith
    have hfeas : FeasibleBoxTU A b (ccInverse v y0 y) := by
      refine ⟨fun i => ?_, fun m => ?_⟩
      · unfold ccInverse
        have hvy : 0 < v i * y0 := mul_pos (hv i) hy0
        exact ⟨div_nonneg (hbox i).1 hvy.le, (div_le_one hvy).mpr (hbox i).2⟩
      · have hsum : Finset.univ.sum (fun i => (A m i : ℚ) * ccInverse v y0 y i) =
            (Finset.univ.sum fun i => (A m i : ℚ) * (y i / v i)) / y0 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold ccInverse
          have hvi : v i ≠ 0 := (hv i).ne'
          field_simp [hvi, hy0.ne']
        rw [hsum, div_le_iff₀ hy0]
        exact hcons m
    have hfwd : ccForward v v0 (ccInverse v y0 y) = (y0, y) := by
      unfold ccForward
      dsimp only
      rw [hden]
      refine Prod.ext ?_ ?_
      · field_simp [hy0.ne']
      · funext i
        unfold ccInverse
        have hvi : v i ≠ 0 := (hv i).ne'
        field_simp [hvi, hy0.ne']
    have hobj : mnlRatRevenue r v v0 (ccInverse v y0 y) = Finset.univ.sum (fun i => r i * y i) := by
      unfold mnlRatRevenue
      rw [hden]
      have hnum : (Finset.univ.sum fun i => r i * v i * ccInverse v y0 y i) =
          (Finset.univ.sum fun i => r i * y i) / y0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold ccInverse
        have hvi : v i ≠ 0 := (hv i).ne'
        field_simp [hvi, hy0.ne']
      rw [hnum]
      field_simp [hy0.ne']
    exact ⟨hfeas, hfwd, hobj⟩

/-- Augmented integer box-and-constraint matrix `[[A; I]; -I]` encoding `{x ∈ [0, 1]^N | A x ≤ b}`
directly in the `hkSystem` format of `PNP.TotalUnimodularityCharacterizationsCore`. -/
def boxSystem {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Fin N) (Fin N) ℤ :=
  hkSystem (Matrix.fromRows A 1)

/-- Integral right-hand side `[b; 1; 0]` paired with `boxSystem A`. -/
def boxRhs {M N : Nat} (b : Fin M → ℤ) : (Fin M ⊕ Fin N) ⊕ Fin N → ℤ :=
  Sum.elim (Sum.elim b (fun _ => 1)) 0

/-- If `A` is totally unimodular, so is `[A; I]`. -/
theorem fromRows_one_isTotallyUnimodular {M N : Nat} {A : Matrix (Fin M) (Fin N) ℤ}
    (hA : A.IsTotallyUnimodular) : (Matrix.fromRows A (1 : Matrix (Fin N) (Fin N) ℤ)).IsTotallyUnimodular := by
  refine hA.fromRows_unitlike fun _ i => ⟨i, SignType.pos, ?_⟩
  funext j
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- **Box-TU Closure (`boxSystem_isTotallyUnimodular`):**
whenever `A` is totally unimodular, the augmented matrix `boxSystem A = [[A; I]; -I]` is totally
unimodular (via live `TotalUnimodularityCharacterizationsCore.hkSystem_isTotallyUnimodular`). -/
theorem boxSystem_isTotallyUnimodular {M N : Nat} {A : Matrix (Fin M) (Fin N) ℤ}
    (hA : A.IsTotallyUnimodular) : (boxSystem A).IsTotallyUnimodular :=
  hkSystem_isTotallyUnimodular (fromRows_one_isTotallyUnimodular hA)

/-- Homogenized `(N + 1) × (N + 1)` tight constraint matrix of the Charnes–Cooper LP in
coordinates `Option (Fin N)` (`none` = `y0`, `some i` = `x̃_i = y_i / v_i`):
- row `none` is the normalization equality `[v0 | v]`;
- row `some k` is the tight inequality `[-boxRhs b (f k) | boxSystem A (f k)]`. -/
def ccTightMatrix {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (v : Fin N → ℚ) (v0 : ℚ) (f : Fin N → (Fin M ⊕ Fin N) ⊕ Fin N) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℚ :=
  Matrix.of fun row col =>
    match row, col with
    | none, none => v0
    | none, some j => v j
    | some k, none => -((boxRhs b (f k) : ℚ))
    | some k, some j => (boxSystem A (f k) j : ℚ)

/-- A Charnes–Cooper LP feasible point `(y0, y)` is a **basic feasible solution** (vertex) when `N`
constraints `f : Fin N → (Fin M ⊕ Fin N) ⊕ Fin N` are tight at `(y0, y / v)` and together with the
normalization equation form a nonsingular `(N + 1) × (N + 1)` linear system. -/
def IsCCBasicSolution {M N : Nat} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (v : Fin N → ℚ) (v0 : ℚ) (y0 : ℚ) (y : Fin N → ℚ) : Prop :=
  CharnesCooperFeasible A b v v0 y0 y ∧
  ∃ f : Fin N → (Fin M ⊕ Fin N) ⊕ Fin N,
    (ccTightMatrix A b v v0 f).det ≠ 0 ∧
    ∀ k : Fin N,
      Finset.univ.sum (fun j : Fin N => (boxSystem A (f k) j : ℚ) * (y j / v j)) =
        (boxRhs b (f k) : ℚ) * y0

/-- **`Sumida–Gallego–Rusmevichientong–Topaloglu–Davis '21` Zero-Gap TU Charnes–Cooper Integrality
Theorem (`sumida21_cc_basic_solution_is_binary`, Theorem 1 of *Management Science*
`doi:10.1287/mnsc.2020.3657`, bridging live `TotalUnimodularityCharacterizationsCore`):**
if `A` is totally unimodular, `b` is integral, `v0 > 0`, and `v > 0`, then EVERY basic feasible
solution `(y0, y)` of the Charnes–Cooper LP corresponds via `ccInverse` to an **exact binary
assortment `S`** (`∀ i, x i = 0 ∨ x i = 1`) satisfying `A * indVec S ≤ b` with **identical
revenue** `mnlRatRevenue r v v0 (indVec S) = ∑ r_i y_i` (`0` integrality gap)! -/
theorem sumida21_cc_basic_solution_is_binary {M N : Nat} {A : Matrix (Fin M) (Fin N) ℤ}
    (hA : A.IsTotallyUnimodular) (b : Fin M → ℤ) (r v : Fin N → ℚ) {v0 : ℚ}
    (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) {y0 : ℚ} {y : Fin N → ℚ}
    (hbasic : IsCCBasicSolution A b v v0 y0 y) :
    let x := ccInverse v y0 y
    (∀ i, x i = 0 ∨ x i = 1) ∧
    ∃ S : Finset (Fin N),
      FeasibleBoxTU A b (indVec S) ∧
      mnlRatRevenue r v v0 (indVec S) = Finset.univ.sum (fun i => r i * y i) := by
  obtain ⟨hcc, f, hdet_cc, htight_cc⟩ := hbasic
  have hbij := (sumida21_charnes_cooper_bijection A b r v hv0 hv).2 y0 y hcc
  set x := ccInverse v y0 y with hx_def
  have hx_feas : FeasibleBoxTU A b x := hbij.1
  have hy0 : 0 < y0 := hcc.1
  -- Step 1: Every row of `boxSystem A` is satisfied by `x`.
  have hx_ineq : ∀ row : (Fin M ⊕ Fin N) ⊕ Fin N,
      Finset.univ.sum (fun j : Fin N => (boxSystem A row j : ℚ) * x j) ≤ boxRhs b row := by
    rintro ((m | i) | i)
    · simpa [boxSystem, hkSystem, boxRhs] using hx_feas.2 m
    · have hrow : (Finset.univ.sum fun j : Fin N =>
          (boxSystem A (Sum.inl (Sum.inr i)) j : ℚ) * x j) = x i := by
        simp [boxSystem, hkSystem, Matrix.one_apply]
      rw [hrow]
      simpa [boxRhs] using (hx_feas.1 i).2
    · have hrow : (Finset.univ.sum fun j : Fin N =>
          (boxSystem A (Sum.inr i) j : ℚ) * x j) = -x i := by
        simp [boxSystem, hkSystem, Matrix.one_apply]
      rw [hrow]
      simpa [boxRhs] using neg_nonpos.mpr (hx_feas.1 i).1
  -- Step 2: Every row `f k` is tight at `x` (dividing `htight_cc k` by `y0 > 0`).
  have hx_tight : ∀ k : Fin N,
      Finset.univ.sum (fun j : Fin N => (boxSystem A (f k) j : ℚ) * x j) = boxRhs b (f k) := by
    intro k
    have hscaled : (Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * x j) * y0 =
        (boxRhs b (f k) : ℚ) * y0 := by
      rw [Finset.sum_mul]
      have hterm : (Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * x j * y0) =
          Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * (y j / v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx_def]
        unfold ccInverse
        have hvj : v j ≠ 0 := (hv j).ne'
        field_simp [hvj, hy0.ne']
      rw [hterm]
      exact htight_cc k
    exact mul_right_cancel₀ hy0.ne' hscaled
  -- Step 3: Nonsingularity transfer — `det ((boxSystem A).submatrix f id) ≠ 0`!
  have hdet_box : ((boxSystem A).submatrix f id).det ≠ 0 := by
    intro hdet0
    let φ := Int.castRingHom ℚ
    have hdetQ0 : (((boxSystem A).submatrix f id).map φ).det = 0 := by
      rw [show (((boxSystem A).submatrix f id).map φ).det =
          φ ((boxSystem A).submatrix f id).det from (RingHom.map_det φ _).symm, hdet0]
      simp [φ]
    obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ0
    -- Construct a nonzero kernel vector `w` of `ccTightMatrix A b v v0 f`.
    have hden_pos : 0 < v0 + Finset.univ.sum (fun j => v j * x j) := by
      have hnn : 0 ≤ Finset.univ.sum fun j => v j * x j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hv j).le (hx_feas.1 j).1
      linarith
    let alpha : ℚ := (Finset.univ.sum fun j => v j * u j) /
      (v0 + Finset.univ.sum fun j => v j * x j)
    let w : Option (Fin N) → ℚ
      | none => -alpha
      | some j => u j - alpha * x j
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hnone : w none = 0 := congrFun hw0 none
      have halpha0 : alpha = 0 := by
        simp only [w] at hnone
        linarith
      apply hu_ne
      funext j
      have hsj : w (some j) = 0 := congrFun hw0 (some j)
      simp only [w, halpha0, zero_mul, sub_zero] at hsj
      exact hsj
    have hw_ker : (ccTightMatrix A b v v0 f) *ᵥ w = 0 := by
      funext row
      cases row with
      | none =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, ccTightMatrix, of_apply,
          Pi.zero_apply, w]
        have hexp : (Finset.univ.sum fun j : Fin N => v j * (u j - alpha * x j)) =
            (Finset.univ.sum fun j : Fin N => v j * u j) -
              alpha * (Finset.univ.sum fun j : Fin N => v j * x j) := by
          have h1 : (Finset.univ.sum fun j : Fin N => v j * (u j - alpha * x j)) =
              Finset.univ.sum fun j : Fin N => v j * u j - alpha * (v j * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp]
        have halp : alpha * (v0 + Finset.univ.sum fun j => v j * x j) =
            Finset.univ.sum fun j => v j * u j :=
          div_mul_cancel₀ _ hden_pos.ne'
        linarith
      | some k =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, ccTightMatrix, of_apply,
          Pi.zero_apply, w]
        have hu_k : (Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * u j) = 0 := by
          have h := congrFun hu_ker k
          simpa [Matrix.mulVec, dotProduct, φ] using h
        have hexp : (Finset.univ.sum fun j : Fin N =>
              (boxSystem A (f k) j : ℚ) * (u j - alpha * x j)) =
            (Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * u j) -
              alpha * (Finset.univ.sum fun j : Fin N => (boxSystem A (f k) j : ℚ) * x j) := by
          have h1 : (Finset.univ.sum fun j : Fin N =>
              (boxSystem A (f k) j : ℚ) * (u j - alpha * x j)) =
              Finset.univ.sum fun j : Fin N =>
                (boxSystem A (f k) j : ℚ) * u j - alpha * ((boxSystem A (f k) j : ℚ) * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp, hu_k, hx_tight k]
        ring
    exact hdet_cc (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩)
  -- Step 4: Invoke live `TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices`!
  have hbasic_hk : IsBasicSolution (hkSystem (Matrix.fromRows A 1))
      (Sum.elim (Sum.elim b (fun _ => 1)) 0) x :=
    ⟨hx_ineq, f, hdet_box, hx_tight⟩
  have hint : ∀ i, ∃ z : ℤ, x i = z :=
    hoffman_kruskal_integral_vertices (fromRows_one_isTotallyUnimodular hA)
      (Sum.elim b (fun _ => 1)) hbasic_hk
  have hbin : ∀ i, x i = 0 ∨ x i = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hint i
    have h0 : (0 : ℚ) ≤ z := hz ▸ (hx_feas.1 i).1
    have h1 : (z : ℚ) ≤ 1 := hz ▸ (hx_feas.1 i).2
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · left; simpa using hz
    · right; simpa using hz
  let S : Finset (Fin N) := Finset.univ.filter fun i => x i = 1
  have hind_eq : indVec S = x := by
    funext i
    unfold indVec
    rcases hbin i with h0 | h1
    · have hnot : i ∉ S := by simp [S, h0]
      simp [hnot, h0]
    · have hmem : i ∈ S := by simp [S, h1]
      simp [hmem, h1]
  refine ⟨hbin, S, ?_, ?_⟩
  · rw [hind_eq]; exact hx_feas
  · rw [hind_eq]; exact hbij.2.2

/-- **Quasiconvexity / Fractional-Linear Maximum Principle (`sumida21_fractional_le_max_vertex`):**
for any convex combination `x = ∑_{k ∈ I} alpha k • z k` (`alpha k ≥ 0`, `∑ alpha k = 1`) of
points `z k` with positive MNL denominators and `R(z k) ≤ M`, the combined point satisfies
`R(x) ≤ M`. Thus whenever every feasible point lies in the convex hull of binary TU vertices, the
LP optimum equals the integer optimum (`0` gap). -/
theorem sumida21_fractional_le_max_vertex {N : Nat} {ι : Type*} (I : Finset ι)
    (r v : Fin N → ℚ) {v0 M : ℚ} (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i)
    (alpha : ι → ℚ) (z : ι → Fin N → ℚ)
    (halpha_nn : ∀ k ∈ I, 0 ≤ alpha k) (halpha_sum : I.sum alpha = 1)
    (hz_nn : ∀ k ∈ I, ∀ i, 0 ≤ z k i)
    (hz_le : ∀ k ∈ I, mnlRatRevenue r v v0 (z k) ≤ M) :
    mnlRatRevenue r v v0 (fun i => I.sum fun k => alpha k * z k i) ≤ M := by
  let x : Fin N → ℚ := fun i => I.sum fun k => alpha k * z k i
  have hx_nn : ∀ i, 0 ≤ x i := fun i =>
    Finset.sum_nonneg fun k hk => mul_nonneg (halpha_nn k hk) (hz_nn k hk i)
  have hd_pos : 0 < v0 + Finset.univ.sum fun i => v i * x i := by
    have hnn : 0 ≤ Finset.univ.sum fun i => v i * x i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hx_nn i)
    linarith
  unfold mnlRatRevenue
  rw [div_le_iff₀ hd_pos]
  have hnum : (Finset.univ.sum fun i => r i * v i * x i) =
      I.sum fun k => alpha k * (Finset.univ.sum fun i => r i * v i * z k i) := by
    calc (Finset.univ.sum fun i => r i * v i * I.sum fun k => alpha k * z k i)
        = Finset.univ.sum fun i => I.sum fun k => alpha k * (r i * v i * z k i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = I.sum fun k => Finset.univ.sum fun i => alpha k * (r i * v i * z k i) := Finset.sum_comm
      _ = I.sum fun k => alpha k * Finset.univ.sum fun i => r i * v i * z k i := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hden : v0 + (Finset.univ.sum fun i => v i * x i) =
      I.sum fun k => alpha k * (v0 + Finset.univ.sum fun i => v i * z k i) := by
    have h1 : (Finset.univ.sum fun i => v i * x i) =
        I.sum fun k => alpha k * (Finset.univ.sum fun i => v i * z k i) := by
      calc (Finset.univ.sum fun i => v i * I.sum fun k => alpha k * z k i)
          = Finset.univ.sum fun i => I.sum fun k => alpha k * (v i * z k i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = I.sum fun k => Finset.univ.sum fun i => alpha k * (v i * z k i) := Finset.sum_comm
        _ = I.sum fun k => alpha k * Finset.univ.sum fun i => v i * z k i := by
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have h2 : I.sum (fun k => alpha k * (v0 + Finset.univ.sum fun i => v i * z k i)) =
        (I.sum alpha) * v0 + I.sum (fun k => alpha k * (Finset.univ.sum fun i => v i * z k i)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, halpha_sum, one_mul]
  rw [hnum, hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hdk_pos : 0 < v0 + Finset.univ.sum fun i => v i * z k i := by
    have hnn : 0 ≤ Finset.univ.sum fun i => v i * z k i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hz_nn k hk i)
    linarith
  have hkz := (div_le_iff₀ hdk_pos).mp (hz_le k hk)
  have hmul := mul_le_mul_of_nonneg_left hkz (halpha_nn k hk)
  linarith

/-- Disjoint group-capacity constraint matrix assigning each product `j : Fin N` to a single group
`groupOf j : Fin G` (`A_{g, j} = 1` iff `groupOf j = g`, else `0`). -/
def groupCapacityMatrix {G N : Nat} (groupOf : Fin N → Fin G) : Matrix (Fin G) (Fin N) ℤ :=
  Matrix.of fun g j => if g = groupOf j then 1 else 0

/-- **Cardinality & Disjoint Group-Capacity Matrices Are Totally Unimodular
(`groupCapacityMatrix_isTotallyUnimodular`):**
each column has at most one `1` and zero `-1` entries, hence is network-like and totally unimodular
directly via live `TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_of_networkLike`. -/
theorem groupCapacityMatrix_isTotallyUnimodular {G N : Nat} (groupOf : Fin N → Fin G) :
    (groupCapacityMatrix groupOf).IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_networkLike ?_
  intro j
  refine ⟨fun g => ?_, fun g1 g2 h1 h2 => ?_, fun g1 _ h1 _ => ?_⟩
  · simp only [groupCapacityMatrix, of_apply]; split_ifs <;> simp
  · simp only [groupCapacityMatrix, of_apply] at h1 h2
    split_ifs at h1 h2 <;> simp_all
  · simp only [groupCapacityMatrix, of_apply] at h1
    split_ifs at h1

/-- **`Sumida et al. '21` Revenue–Utility Pareto Tradeoff Zero-Gap Integrality
(`sumida21_revenue_utility_pareto_zero_gap`):**
for any scalarized utility weight `mu ≥ 0`, every basic feasible solution `(y0, y)` of the
TU Charnes–Cooper LP corresponds to an exact binary assortment `S` achieving the exact scalarized
revenue-plus-utility objective `∑ (r_i + mu) * y_i = (∑_{i ∈ S} (r_i + mu) v_i) / (v0 + ∑_{i ∈ S} v_i)`. -/
theorem sumida21_revenue_utility_pareto_zero_gap {M N : Nat} {A : Matrix (Fin M) (Fin N) ℤ}
    (hA : A.IsTotallyUnimodular) (b : Fin M → ℤ) (r v : Fin N → ℚ) (mu : ℚ) {v0 : ℚ}
    (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) {y0 : ℚ} {y : Fin N → ℚ}
    (hbasic : IsCCBasicSolution A b v v0 y0 y) :
    ∃ S : Finset (Fin N),
      FeasibleBoxTU A b (indVec S) ∧
      mnlRatRevenue (fun i => r i + mu) v v0 (indVec S) =
        Finset.univ.sum (fun i => (r i + mu) * y i) :=
  (sumida21_cc_basic_solution_is_binary hA b (fun i => r i + mu) v hv0 hv hbasic).2

/-! ## Section 2: `Désir–Goyal–Zhang '22` Single-Knapsack `2-Partition` `NP`-Hardness -/

/-- Classical `2-Partition` decision predicate: a multiset of natural weights `a : Fin n → ℕ` can
be split into two subsets of equal total weight. -/
def HasTwoPartition {n : Nat} (a : Fin n → Nat) : Prop :=
  ∃ S : Finset (Fin n), 2 * S.sum a = Finset.univ.sum a

/-- Single-knapsack capacitated MNL assortment optimization instance over `n` products. -/
structure KnapsackMNLInstance (n : Nat) where
  -- Per-product revenues `r : Fin n → ℚ`.
  r : Fin n → ℚ
  -- Per-product MNL preference weights `v : Fin n → ℚ`.
  v : Fin n → ℚ
  -- No-purchase weight `v0 : ℚ`.
  v0 : ℚ
  -- Per-product integer capacity/space consumption `cost : Fin n → ℕ`.
  cost : Fin n → Nat
  -- Scalar knapsack budget `budget : ℕ`.
  budget : Nat

/-- Decision version of single-knapsack capacitated MNL: does there exist an assortment `S` of total
capacity `≤ inst.budget` achieving expected MNL revenue at least `tau`? -/
def KnapsackMNLAtLeast {n : Nat} (inst : KnapsackMNLInstance n) (tau : ℚ) : Prop :=
  ∃ S : Finset (Fin n),
    S.sum inst.cost ≤ inst.budget ∧ tau ≤ mnlRatRevenue inst.r inst.v inst.v0 (indVec S)

/-- Linear-size Karp reduction from `2-Partition` (`∑ a = 2 * H`) to uniform-revenue
single-knapsack capacitated MNL: `r_i = 1`, `v_i = c_i = a_i`, `v0 = 1`, `budget = H`. -/
def reduceTwoPartitionToKnapsackMNL {n : Nat} (a : Fin n → Nat) (H : Nat) :
    KnapsackMNLInstance n where
  r := fun _ => 1
  v := fun i => (a i : ℚ)
  v0 := 1
  cost := a
  budget := H

/-- **`Désir–Goyal–Zhang '22` Single-Knapsack MNL `2-Partition` `NP`-Hardness Reduction
(`dgz22_two_partition_to_knapsack_mnl_hardness`, Theorem 1 of *Operations Research*
`doi:10.1287/opre.2021.2142`):**
for any `2-Partition` instance `a : Fin n → ℕ` with even total weight `∑ a = 2 * H`, the
linear-size uniform-revenue (`r_i = 1`) single-knapsack MNL instance has a feasible assortment of
revenue `≥ H / (1 + H)` if and only if `a` admits an exact `2-Partition`! -/
theorem dgz22_two_partition_to_knapsack_mnl_hardness {n : Nat} (a : Fin n → Nat) (H : Nat)
    (hsum : Finset.univ.sum a = 2 * H) :
    HasTwoPartition a ↔
      KnapsackMNLAtLeast (reduceTwoPartitionToKnapsackMNL a H)
        ((H : ℚ) / (1 + (H : ℚ))) := by
  have hHden_pos : (0 : ℚ) < 1 + (H : ℚ) := by positivity
  constructor
  · rintro ⟨S, hS⟩
    have hSeq : S.sum a = H := by omega
    refine ⟨S, by simp [reduceTwoPartitionToKnapsackMNL, hSeq], ?_⟩
    rw [mnlRatRevenue_indVec]
    simp only [reduceTwoPartitionToKnapsackMNL, one_mul]
    have hq : S.sum (fun i => (a i : ℚ)) = (H : ℚ) := by
      rw [← Nat.cast_sum, hSeq]
    rw [hq]
  · rintro ⟨S, hcap, hrev⟩
    simp only [reduceTwoPartitionToKnapsackMNL] at hcap
    rw [mnlRatRevenue_indVec] at hrev
    simp only [reduceTwoPartitionToKnapsackMNL, one_mul] at hrev
    have hSden_pos : (0 : ℚ) < 1 + S.sum (fun i => (a i : ℚ)) := by
      have hnn : (0 : ℚ) ≤ S.sum (fun i => (a i : ℚ)) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      linarith
    have hcross := (div_le_div_iff₀ hHden_pos hSden_pos).mp hrev
    have hq_ge : (H : ℚ) ≤ S.sum (fun i => (a i : ℚ)) := by nlinarith
    have hnat_ge : H ≤ S.sum a := by
      rw [← Nat.cast_sum] at hq_ge
      exact_mod_cast hq_ge
    have hSeq : S.sum a = H := le_antisymm hcap hnat_ge
    exact ⟨S, by omega⟩

/-- Certified `YES` and `NO` witnesses for the `DGZ '22` `2-Partition → Knapsack MNL` reduction:
- `YES`: `a = ![3, 1, 2, 2]` (`H = 4`) is partitioned by `{0, 1}` with revenue `4 / 5`;
- `NO`: `a = ![3, 3, 2]` (`H = 4`) has no subset summing to `4`, and every feasible assortment
  achieves revenue at most `3 / 4 < 4 / 5`. -/
theorem dgz22_two_partition_yes_no_witness :
    let aYes : Fin 4 → Nat := ![3, 1, 2, 2]
    let aNo : Fin 3 → Nat := ![3, 3, 2]
    HasTwoPartition aYes ∧
    KnapsackMNLAtLeast (reduceTwoPartitionToKnapsackMNL aYes 4) ((4 : ℚ) / 5) ∧
    (¬ HasTwoPartition aNo) ∧
    (¬ KnapsackMNLAtLeast (reduceTwoPartitionToKnapsackMNL aNo 4) ((4 : ℚ) / 5)) := by
  intro aYes aNo
  have hsumYes : Finset.univ.sum aYes = 2 * 4 := by decide
  have hsumNo : Finset.univ.sum aNo = 2 * 4 := by decide
  have hYes : HasTwoPartition aYes := ⟨{0, 1}, by decide⟩
  have hNo : ¬ HasTwoPartition aNo := by
    rintro ⟨S, hS⟩
    have hS4 : S.sum aNo = 4 := by omega
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
    · have : S = {0, 1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
    · have : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst this; simp [aNo] at hS4
  have h45 : ((4 : Nat) : ℚ) / (1 + ((4 : Nat) : ℚ)) = (4 : ℚ) / 5 := by norm_num
  refine ⟨hYes, ?_, hNo, ?_⟩
  · rw [← h45]
    exact (dgz22_two_partition_to_knapsack_mnl_hardness aYes 4 hsumYes).mp hYes
  · rw [← h45]
    exact mt (dgz22_two_partition_to_knapsack_mnl_hardness aNo 4 hsumNo).mpr hNo

/-! ## Section 3: `5 / 6` LP Gap (`15 / 2 > 20 / 3`), Tight `1 / 2`-Rounding, & Computable `FPTAS` -/

/-- Charnes–Cooper LP feasibility for a single-knapsack MNL instance `inst`. -/
def KnapsackCCLPFeasible {n : Nat} (inst : KnapsackMNLInstance n)
    (y0 : ℚ) (y : Fin n → ℚ) : Prop :=
  0 < y0 ∧
  inst.v0 * y0 + Finset.univ.sum y = 1 ∧
  (∀ i, 0 ≤ y i ∧ y i ≤ inst.v i * y0) ∧
  Finset.univ.sum (fun i => ((inst.cost i : ℚ) / inst.v i) * y i) ≤ (inst.budget : ℚ) * y0

/-- **`Désir–Goyal–Zhang '22` Single-Knapsack `5 / 6` LP Integrality-Gap Witness
(`dgz22_knapsack_lp_gap_witness`, `15 / 2 > 20 / 3`):**
on `n = 2` items with `r = ![10, 10]`, `v = ![2, 2]`, `cost = ![2, 2]`, `budget = 3`, `v0 = 1`:
1. Every integer feasible assortment (`S.sum cost ≤ 3`) achieves revenue **`≤ 20 / 3`**, attained
   by `S = {0}`;
2. The fractional Charnes–Cooper point `(y0, y) = (1 / 4, ![1 / 2, 1 / 4])` is LP-feasible with
   objective **`15 / 2`**;
3. Every LP-feasible `(y0, y)` satisfies `∑ r_i y_i ≤ 15 / 2` (exact LP optimum); and
4. The exact additive integrality gap is **`15 / 2 - 20 / 3 = 5 / 6 > 0`** with multiplicative
   ratio **`(20 / 3) / (15 / 2) = 8 / 9 < 1`**! -/
theorem dgz22_knapsack_lp_gap_witness :
    let inst : KnapsackMNLInstance 2 :=
      { r := ![10, 10], v := ![2, 2], v0 := 1, cost := ![2, 2], budget := 3 }
    let y0Star : ℚ := 1 / 4
    let yStar : Fin 2 → ℚ := ![1 / 2, 1 / 4]
    (mnlRatRevenue inst.r inst.v inst.v0 (indVec {0}) = 20 / 3) ∧
    (∀ S : Finset (Fin 2), S.sum inst.cost ≤ inst.budget →
      mnlRatRevenue inst.r inst.v inst.v0 (indVec S) ≤ 20 / 3) ∧
    KnapsackCCLPFeasible inst y0Star yStar ∧
    (Finset.univ.sum (fun i => inst.r i * yStar i) = 15 / 2) ∧
    (∀ y0 y, KnapsackCCLPFeasible inst y0 y →
      Finset.univ.sum (fun i => inst.r i * y i) ≤ 15 / 2) ∧
    ((15 : ℚ) / 2 - 20 / 3 = 5 / 6) ∧
    (((20 : ℚ) / 3) / (15 / 2) = 8 / 9) := by
  intro inst y0Star yStar
  have hS0 : mnlRatRevenue inst.r inst.v inst.v0 (indVec {0}) = 20 / 3 := by
    rw [mnlRatRevenue_indVec]; simp [inst]; norm_num
  have hS1 : mnlRatRevenue inst.r inst.v inst.v0 (indVec {1}) = 20 / 3 := by
    rw [mnlRatRevenue_indVec]; simp [inst]; norm_num
  have hSem : mnlRatRevenue inst.r inst.v inst.v0 (indVec ∅) = 0 := by
    rw [mnlRatRevenue_indVec]; simp [inst]
  have hint_opt : ∀ S : Finset (Fin 2), S.sum inst.cost ≤ inst.budget →
      mnlRatRevenue inst.r inst.v inst.v0 (indVec S) ≤ 20 / 3 := by
    intro S hcap
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; simp [inst] at hcap
    · have hS : S = {0} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hS0]
    · have hS : S = {1} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hS1]
    · have hS : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hSem]; norm_num
  have hlp_feas : KnapsackCCLPFeasible inst y0Star yStar := by
    refine ⟨by norm_num [y0Star], ?_, ?_, ?_⟩
    · simp [inst, y0Star, yStar, Fin.sum_univ_two]; norm_num
    · intro i
      fin_cases i
      · simp [inst, y0Star, yStar]; norm_num
      · simp [inst, y0Star, yStar]
    · simp [inst, y0Star, yStar, Fin.sum_univ_two]; norm_num
  have hlp_val : Finset.univ.sum (fun i => inst.r i * yStar i) = 15 / 2 := by
    simp [inst, yStar, Fin.sum_univ_two]; norm_num
  have hlp_opt : ∀ y0 y, KnapsackCCLPFeasible inst y0 y →
      Finset.univ.sum (fun i => inst.r i * y i) ≤ 15 / 2 := by
    intro y0 y ⟨_, hnorm, _, hknap⟩
    simp only [inst, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hnorm hknap ⊢
    norm_num at hnorm hknap ⊢
    linarith
  exact ⟨hS0, hint_opt, hlp_feas, hlp_val, hlp_opt, by norm_num, by norm_num⟩

/-- **Parametric Asymptotic `1 / 2` LP-Gap Family (`dgz22_knapsack_lp_gap_approaches_half`):**
on two items with `cost = ![m + 1, m + 1]`, `budget = 2 * m + 1`, `r = ![1, 1]`, `v = ![δ, δ]`,
`v0 = 1` (`m ≥ 1`, `δ > 0`):
- Every integer feasible assortment has revenue at most `δ / (1 + δ)`;
- The fractional LP achieves `((2 m + 1) / (m + 1) * δ) / (1 + (2 m + 1) / (m + 1) * δ)`;
- The ratio `OPT / LP` equals `(m + 1 + (2 m + 1) δ) / ((2 m + 1) (1 + δ))`, which gets
  arbitrarily close to `1 / 2` as `m → ∞` and `δ → 0⁺`. -/
theorem dgz22_knapsack_lp_gap_approaches_half {m : Nat} (hm : 1 ≤ m) {δ : ℚ} (hδ : 0 < δ) :
    let inst : KnapsackMNLInstance 2 :=
      { r := ![1, 1], v := ![δ, δ], v0 := 1, cost := ![m + 1, m + 1], budget := 2 * m + 1 }
    let xFrac : Fin 2 → ℚ := ![1, (m : ℚ) / (m + 1)]
    let optVal : ℚ := δ / (1 + δ)
    let lpVal : ℚ := (((2 * m + 1 : ℚ) / (m + 1)) * δ) / (1 + ((2 * m + 1 : ℚ) / (m + 1)) * δ)
    (∀ S : Finset (Fin 2), S.sum inst.cost ≤ inst.budget →
      mnlRatRevenue inst.r inst.v inst.v0 (indVec S) ≤ optVal) ∧
    (mnlRatRevenue inst.r inst.v inst.v0 xFrac = lpVal) ∧
    (optVal / lpVal = ((m + 1 : ℚ) + (2 * m + 1) * δ) / ((2 * m + 1 : ℚ) * (1 + δ))) := by
  intro inst xFrac optVal lpVal
  have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  have h2m1_pos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
  have h1d_pos : (0 : ℚ) < 1 + δ := by linarith
  have hS0 : mnlRatRevenue inst.r inst.v inst.v0 (indVec {0}) = optVal := by
    rw [mnlRatRevenue_indVec]; simp [inst, optVal]
  have hS1 : mnlRatRevenue inst.r inst.v inst.v0 (indVec {1}) = optVal := by
    rw [mnlRatRevenue_indVec]; simp [inst, optVal]
  have hSem : mnlRatRevenue inst.r inst.v inst.v0 (indVec ∅) = 0 := by
    rw [mnlRatRevenue_indVec]; simp [inst]
  have hint : ∀ S : Finset (Fin 2), S.sum inst.cost ≤ inst.budget →
      mnlRatRevenue inst.r inst.v inst.v0 (indVec S) ≤ optVal := by
    intro S hcap
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; simp [inst] at hcap; omega
    · have hS : S = {0} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hS0]
    · have hS : S = {1} := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hS1]
    · have hS : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1]
      subst hS; rw [hSem]; exact div_nonneg hδ.le h1d_pos.le
  have hfrac : mnlRatRevenue inst.r inst.v inst.v0 xFrac = lpVal := by
    unfold mnlRatRevenue
    simp only [inst, xFrac, lpVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_one]
    have hsum : δ + δ * ((m : ℚ) / ((m : ℚ) + 1)) = ((2 * (m : ℚ) + 1) / ((m : ℚ) + 1)) * δ := by
      field_simp [hm1_pos.ne']; ring
    rw [hsum]
  have hratio : optVal / lpVal = ((m + 1 : ℚ) + (2 * m + 1) * δ) / ((2 * m + 1 : ℚ) * (1 + δ)) ∧
      optVal / lpVal < 1 := by
    have hEq : optVal / lpVal = ((m + 1 : ℚ) + (2 * m + 1) * δ) / ((2 * m + 1 : ℚ) * (1 + δ)) := by
      dsimp only [optVal, lpVal]
      have hlp_den : 0 < 1 + (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * δ := by positivity
      field_simp [hm1_pos.ne', h2m1_pos.ne', h1d_pos.ne', hδ.ne', hlp_den.ne']
    refine ⟨hEq, ?_⟩
    rw [hEq, div_lt_one (mul_pos h2m1_pos h1d_pos)]
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  exact ⟨hint, hfrac, hratio.1⟩

/-- **Tight `1 / 2`-Approximation by Single-Fractional Basic LP Rounding
(`dgz22_basic_lp_half_approx`):**
for any fractional feasible vector `x ∈ [0, 1]^N` with at most one fractional index `j0`
(`∀ i ≠ j0, x i = 0 ∨ x i = 1`) and `c j0 ≤ B`, `r ≥ 0`, `v ≥ 0`, `v0 > 0`, BOTH the integral
part `S_int := {i | x i = 1}` and the singleton `{j0}` are knapsack-feasible, and
`mnlRatRevenue r v v0 x ≤ 2 * max (R(S_int)) (R({j0}))`. -/
theorem dgz22_basic_lp_half_approx {N : Nat} (inst : KnapsackMNLInstance N)
    (hv0 : 0 < inst.v0) (hr : ∀ i, 0 ≤ inst.r i) (hv : ∀ i, 0 ≤ inst.v i)
    (x : Fin N → ℚ) (hx_box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hx_cap : Finset.univ.sum (fun i => (inst.cost i : ℚ) * x i) ≤ (inst.budget : ℚ))
    (j0 : Fin N) (hj0_cap : inst.cost j0 ≤ inst.budget)
    (hsingle : ∀ i, i ≠ j0 → x i = 0 ∨ x i = 1) :
    let Sint : Finset (Fin N) := Finset.univ.filter fun i => x i = 1
    Sint.sum inst.cost ≤ inst.budget ∧
    ({j0} : Finset (Fin N)).sum inst.cost ≤ inst.budget ∧
    mnlRatRevenue inst.r inst.v inst.v0 x ≤
      2 * max (mnlRatRevenue inst.r inst.v inst.v0 (indVec Sint))
              (mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0})) := by
  intro Sint
  have hSint_cap : Sint.sum inst.cost ≤ inst.budget := by
    have hq : ((Sint.sum inst.cost : Nat) : ℚ) ≤
        Finset.univ.sum (fun i => (inst.cost i : ℚ) * x i) := by
      rw [Nat.cast_sum]
      calc Sint.sum (fun i => (inst.cost i : ℚ))
          = Sint.sum (fun i => (inst.cost i : ℚ) * x i) :=
            Finset.sum_congr rfl fun i hi => by
              have h1 : x i = 1 := (Finset.mem_filter.mp hi).2
              rw [h1, mul_one]
        _ ≤ Finset.univ.sum (fun i => (inst.cost i : ℚ) * x i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (Nat.cast_nonneg _) (hx_box i).1
    have hle : ((Sint.sum inst.cost : Nat) : ℚ) ≤ (inst.budget : ℚ) := le_trans hq hx_cap
    exact_mod_cast hle
  have hj0_sum : ({j0} : Finset (Fin N)).sum inst.cost ≤ inst.budget := by simpa using hj0_cap
  -- Split `x` into `Sint` (integral part) plus at most one fractional term at `j0` (if `j0 ∉ Sint`).
  have hden_x : 0 < inst.v0 + Finset.univ.sum (fun i => inst.v i * x i) := by
    have hnn : 0 ≤ Finset.univ.sum fun i => inst.v i * x i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hx_box i).1
    linarith
  have hden_int : 0 < inst.v0 + Sint.sum inst.v := by
    have hnn : 0 ≤ Sint.sum inst.v := Finset.sum_nonneg fun i _ => hv i
    linarith
  have hden_j0 : 0 < inst.v0 + inst.v j0 := by linarith [hv j0]
  have hR_int : mnlRatRevenue inst.r inst.v inst.v0 (indVec Sint) =
      (Sint.sum fun i => inst.r i * inst.v i) / (inst.v0 + Sint.sum inst.v) :=
    mnlRatRevenue_indVec inst.r inst.v inst.v0 Sint
  have hR_j0 : mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0}) =
      (inst.r j0 * inst.v j0) / (inst.v0 + inst.v j0) := by
    rw [mnlRatRevenue_indVec]; simp
  have hmain : mnlRatRevenue inst.r inst.v inst.v0 x ≤
      mnlRatRevenue inst.r inst.v inst.v0 (indVec Sint) +
        mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0}) := by
    by_cases hj0_in : j0 ∈ Sint
    · have hxeq : x = indVec Sint := by
        funext i
        unfold indVec
        by_cases hi : i = j0
        · subst hi; simp [hj0_in, (Finset.mem_filter.mp hj0_in).2]
        · rcases hsingle i hi with h0 | h1
          · have hnot : i ∉ Sint := by simp [Sint, h0]
            simp [hnot, h0]
          · have hmem : i ∈ Sint := by simp [Sint, h1]
            simp [hmem, h1]
      rw [hxeq]
      have hj0_nn : 0 ≤ mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0}) := by
        rw [hR_j0]; exact div_nonneg (mul_nonneg (hr j0) (hv j0)) hden_j0.le
      linarith
    · -- `j0 ∉ Sint`, so every `i ≠ j0` with `i ∉ Sint` has `x i = 0`.
      have hnum_eq : Finset.univ.sum (fun i => inst.r i * inst.v i * x i) =
          (Sint.sum fun i => inst.r i * inst.v i) + inst.r j0 * inst.v j0 * x j0 := by
        have hdisj : Disjoint Sint {j0} := Finset.disjoint_singleton_right.mpr hj0_in
        have hsub : Finset.univ.sum (fun i => inst.r i * inst.v i * x i) =
            (Sint ∪ {j0}).sum (fun i => inst.r i * inst.v i * x i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
          have hi_ne : i ≠ j0 := fun h => hi_not (Finset.mem_union_right _ (by simp [h]))
          have hi_notS : i ∉ Sint := fun h => hi_not (Finset.mem_union_left _ h)
          rcases hsingle i hi_ne with h0 | h1
          · simp [h0]
          · exfalso; exact hi_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        rw [hsub, Finset.sum_union hdisj, Finset.sum_singleton]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, mul_one]
      have hden_eq : Finset.univ.sum (fun i => inst.v i * x i) =
          Sint.sum inst.v + inst.v j0 * x j0 := by
        have hdisj : Disjoint Sint {j0} := Finset.disjoint_singleton_right.mpr hj0_in
        have hsub : Finset.univ.sum (fun i => inst.v i * x i) =
            (Sint ∪ {j0}).sum (fun i => inst.v i * x i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
          have hi_ne : i ≠ j0 := fun h => hi_not (Finset.mem_union_right _ (by simp [h]))
          have hi_notS : i ∉ Sint := fun h => hi_not (Finset.mem_union_left _ h)
          rcases hsingle i hi_ne with h0 | h1
          · simp [h0]
          · exfalso; exact hi_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        rw [hsub, Finset.sum_union hdisj, Finset.sum_singleton]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, mul_one]
      rw [hR_int, hR_j0]
      unfold mnlRatRevenue
      rw [hnum_eq, hden_eq, add_div]
      have hD_ge_int : inst.v0 + Sint.sum inst.v ≤
          inst.v0 + (Sint.sum inst.v + inst.v j0 * x j0) := by
        have : 0 ≤ inst.v j0 * x j0 := mul_nonneg (hv j0) (hx_box j0).1
        linarith
      have hterm1 : (Sint.sum fun i => inst.r i * inst.v i) /
            (inst.v0 + (Sint.sum inst.v + inst.v j0 * x j0)) ≤
          (Sint.sum fun i => inst.r i * inst.v i) / (inst.v0 + Sint.sum inst.v) :=
        div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hv i)) hden_int hD_ge_int
      have hD_ge_xj0 : inst.v0 + inst.v j0 * x j0 ≤
          inst.v0 + (Sint.sum inst.v + inst.v j0 * x j0) := by
        have : 0 ≤ Sint.sum inst.v := Finset.sum_nonneg fun i _ => hv i
        linarith
      have hdxj_pos : 0 < inst.v0 + inst.v j0 * x j0 := by
        have : 0 ≤ inst.v j0 * x j0 := mul_nonneg (hv j0) (hx_box j0).1
        linarith
      have hterm2a : (inst.r j0 * inst.v j0 * x j0) /
            (inst.v0 + (Sint.sum inst.v + inst.v j0 * x j0)) ≤
          (inst.r j0 * inst.v j0 * x j0) / (inst.v0 + inst.v j0 * x j0) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (hr j0) (hv j0)) (hx_box j0).1) hdxj_pos hD_ge_xj0
      have hterm2b : (inst.r j0 * inst.v j0 * x j0) / (inst.v0 + inst.v j0 * x j0) ≤
          (inst.r j0 * inst.v j0) / (inst.v0 + inst.v j0) := by
        rw [div_le_div_iff₀ hdxj_pos hden_j0]
        have hrv : 0 ≤ inst.r j0 * inst.v j0 := mul_nonneg (hr j0) (hv j0)
        have h1 : x j0 * inst.v0 ≤ inst.v0 := by nlinarith [(hx_box j0).2]
        nlinarith
      linarith
  refine ⟨hSint_cap, hj0_sum, ?_⟩
  have hm1 := le_max_left (mnlRatRevenue inst.r inst.v inst.v0 (indVec Sint))
    (mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0}))
  have hm2 := le_max_right (mnlRatRevenue inst.r inst.v inst.v0 (indVec Sint))
    (mnlRatRevenue inst.r inst.v inst.v0 (indVec {j0}))
  linarith

/-- Pick the minimum-weight feasible `(weight, subset)` entry, treating `none` as `+∞`. -/
def optMinWeight {N : Nat} :
    Option (Nat × Finset (Fin N)) → Option (Nat × Finset (Fin N)) →
    Option (Nat × Finset (Fin N))
  | none, b => b
  | a, none => a
  | some (w1, s1), some (w2, s2) => if w1 ≤ w2 then some (w1, s1) else some (w2, s2)

/-- Exact computable minimum-weight 0-1 Knapsack dynamic program indexed by prefix length `k`
and target integer profit `p`: returns `some (w, S)` minimizing `S.sum cost` among subsets
`S ⊆ {i | i.val < k}` with `p ≤ S.sum prof`. -/
def knapsackDP {N : Nat} (cost prof : Fin N → Nat) :
    Nat → Nat → Option (Nat × Finset (Fin N))
  | 0, 0 => some (0, ∅)
  | 0, _ + 1 => none
  | k + 1, p =>
      let skip := knapsackDP cost prof k p
      if hk : k < N then
        let i : Fin N := ⟨k, hk⟩
        let take := match knapsackDP cost prof k (p - prof i) with
          | none => none
          | some (w, S) => some (w + cost i, insert i S)
        optMinWeight skip take
      else
        skip

/-- **Soundness of `knapsackDP` (`knapsackDP_sound`):**
every non-`none` DP entry `knapsackDP cost prof k p = some (w, S)` certifies a concrete subset `S`
of `{i | i.val < k}` with exact weight `S.sum cost = w` and profit `p ≤ S.sum prof`. -/
theorem knapsackDP_sound {N : Nat} (cost prof : Fin N → Nat) :
    ∀ k p w S, knapsackDP cost prof k p = some (w, S) →
      (∀ j ∈ S, j.val < k) ∧ S.sum cost = w ∧ p ≤ S.sum prof
  | 0, 0, w, S, h => by
    simp only [knapsackDP, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | 0, _ + 1, _, _, h => by simp [knapsackDP] at h
  | k + 1, p, w, S, h => by
    simp only [knapsackDP] at h
    split_ifs at h with hk
    · set i : Fin N := ⟨k, hk⟩
      have hskip := fun w1 S1 (hs : knapsackDP cost prof k p = some (w1, S1)) =>
        knapsackDP_sound cost prof k p w1 S1 hs
      have htake_ok : ∀ w2 S2, knapsackDP cost prof k (p - prof i) = some (w2, S2) →
          (∀ j ∈ insert i S2, j.val < k + 1) ∧
          (insert i S2).sum cost = w2 + cost i ∧ p ≤ (insert i S2).sum prof := by
        intro w2 S2 ht
        obtain ⟨hlt, hwt, hpr⟩ := knapsackDP_sound cost prof k (p - prof i) w2 S2 ht
        have hi_not : i ∉ S2 := fun hi => Nat.lt_irrefl k (hlt i hi)
        refine ⟨fun j hj => ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hj2
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hlt j hj2)
        · rw [Finset.sum_insert hi_not, hwt]; omega
        · rw [Finset.sum_insert hi_not]; change p ≤ prof i + S2.sum prof; omega
      cases hs : knapsackDP cost prof k p with
      | none =>
        rw [hs] at h
        cases ht : knapsackDP cost prof k (p - prof i) with
        | none => simp [ht, optMinWeight] at h
        | some ws2 =>
          rcases ws2 with ⟨w2, s2⟩
          rw [ht] at h
          simp only [optMinWeight, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact htake_ok w2 s2 ht
      | some ws1 =>
        rcases ws1 with ⟨w1, s1⟩
        rw [hs] at h
        cases ht : knapsackDP cost prof k (p - prof i) with
        | none =>
          rw [ht] at h
          simp only [optMinWeight, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlt, hwt, hpr⟩ := hskip w1 s1 hs
          exact ⟨fun j hj => Nat.lt_succ_of_lt (hlt j hj), hwt, hpr⟩
        | some ws2 =>
          rcases ws2 with ⟨w2, s2⟩
          rw [ht] at h
          simp only [optMinWeight] at h
          split_ifs at h with hle
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hlt, hwt, hpr⟩ := hskip w1 s1 hs
            exact ⟨fun j hj => Nat.lt_succ_of_lt (hlt j hj), hwt, hpr⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact htake_ok w2 s2 ht
    · obtain ⟨hlt, hwt, hpr⟩ := knapsackDP_sound cost prof k p w S h
      exact ⟨fun j hj => Nat.lt_succ_of_lt (hlt j hj), hwt, hpr⟩

/-- Auxiliary weight monotonicity of `optMinWeight`. -/
private theorem optMinWeight_le_left {N : Nat} (a b : Option (Nat × Finset (Fin N)))
    {w1 : Nat} {s1 : Finset (Fin N)} (ha : a = some (w1, s1)) :
    ∃ w S, optMinWeight a b = some (w, S) ∧ w ≤ w1 := by
  subst ha
  cases b with
  | none => exact ⟨w1, s1, rfl, le_rfl⟩
  | some ws2 =>
    simp only [optMinWeight]
    split_ifs with hle
    · exact ⟨w1, s1, rfl, le_rfl⟩
    · exact ⟨ws2.1, ws2.2, rfl, by omega⟩

/-- Auxiliary right-hand weight monotonicity of `optMinWeight`. -/
private theorem optMinWeight_le_right {N : Nat} (a b : Option (Nat × Finset (Fin N)))
    {w2 : Nat} {s2 : Finset (Fin N)} (hb : b = some (w2, s2)) :
    ∃ w S, optMinWeight a b = some (w, S) ∧ w ≤ w2 := by
  subst hb
  cases a with
  | none => exact ⟨w2, s2, rfl, le_rfl⟩
  | some ws1 =>
    simp only [optMinWeight]
    split_ifs with hle
    · exact ⟨ws1.1, ws1.2, rfl, hle⟩
    · exact ⟨w2, s2, rfl, le_rfl⟩

/-- **Completeness of `knapsackDP` (`knapsackDP_complete`):**
for every subset `S` of `{i | i.val < k}` and every target profit `p ≤ S.sum prof`,
`knapsackDP cost prof k p` finds a subset of weight at most `S.sum cost`. -/
theorem knapsackDP_complete {N : Nat} (cost prof : Fin N → Nat) :
    ∀ k (S : Finset (Fin N)), (∀ j ∈ S, j.val < k) →
      ∀ p, p ≤ S.sum prof →
        ∃ w S', knapsackDP cost prof k p = some (w, S') ∧ w ≤ S.sum cost
  | 0, S, hlt, p, hp => by
    have hS0 : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj; exact Nat.not_lt_zero j.val (hlt j hj)
    subst hS0
    simp only [Finset.sum_empty] at hp ⊢
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
    subst hp0
    exact ⟨0, ∅, rfl, le_rfl⟩
  | k + 1, S, hlt, p, hp => by
    simp only [knapsackDP]
    split_ifs with hk
    · set i : Fin N := ⟨k, hk⟩
      by_cases hi : i ∈ S
      · let S' := S.erase i
        have hlt' : ∀ j ∈ S', j.val < k := by
          intro j hj
          have hjS := Finset.mem_of_mem_erase hj
          have hjne : j ≠ i := Finset.ne_of_mem_erase hj
          have h1 := hlt j hjS
          have hvalne : j.val ≠ k := fun h => hjne (Fin.ext h)
          omega
        have hsum_prof : S.sum prof = prof i + S'.sum prof :=
          (Finset.add_sum_erase S prof hi).symm
        have hsum_cost : S.sum cost = cost i + S'.sum cost :=
          (Finset.add_sum_erase S cost hi).symm
        obtain ⟨w2, S2, hdp2, hw2⟩ := knapsackDP_complete cost prof k S' hlt' (p - prof i) (by omega)
        have htake : (match knapsackDP cost prof k (p - prof i) with
            | none => none
            | some (w, S) => some (w + cost i, insert i S)) =
            some (w2 + cost i, insert i S2) := by rw [hdp2]
        obtain ⟨w, Sres, hres, hwle⟩ := optMinWeight_le_right _ _ htake
        exact ⟨w, Sres, hres, by omega⟩
      · have hlt' : ∀ j ∈ S, j.val < k := by
          intro j hj
          have h1 := hlt j hj
          have hjne : j.val ≠ k := fun h => by
            have hjeq : j = i := Fin.ext h
            exact hi (hjeq ▸ hj)
          omega
        obtain ⟨w1, S1, hdp1, hw1⟩ := knapsackDP_complete cost prof k S hlt' p hp
        obtain ⟨w, Sres, hres, hwle⟩ := optMinWeight_le_left _ _ hdp1
        exact ⟨w, Sres, hres, le_trans hwle hw1⟩
    · have hlt' : ∀ j ∈ S, j.val < k := fun j _ => lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk)
      exact knapsackDP_complete cost prof k S hlt' p hp

/-- **Single-Threshold Profit-Scaled Knapsack `FPTAS` Lemma (`dgz22_threshold_knapsack_fptas`):**
given accuracy `0 < eta < 1`, nonnegative rational profits `w : Fin N → ℚ`, and positive maximum
feasible profit `Wmax > 0` (`∀ i, cost i ≤ B → w i ≤ Wmax`), scaling profits by
`scale = eta * Wmax / N` restricts the maximum scaled table profit to
`Pmax = N * ⌊N / eta⌋ = O(N^2 / eta)` and guarantees that `knapsackDP` produces a feasible subset
`S_alg` with `S_alg.sum w ≥ S*.sum w - eta * Wmax` for EVERY feasible `S*`! -/
theorem dgz22_threshold_knapsack_fptas {N : Nat} (hN : 1 ≤ N)
    (cost : Fin N → Nat) (budget : Nat) (w : Fin N → ℚ)
    (hw_nn : ∀ i, 0 ≤ w i) {Wmax eta : ℚ} (hWmax : 0 < Wmax) (heta : 0 < eta)
    (hw_le : ∀ i, cost i ≤ budget → w i ≤ Wmax) :
    let scale : ℚ := eta * Wmax / (N : ℚ)
    let prof : Fin N → Nat := fun i => if cost i ≤ budget then Nat.floor (w i / scale) else 0
    (∀ i, prof i ≤ Nat.floor ((N : ℚ) / eta)) ∧
    (∀ SStar : Finset (Fin N), SStar.sum cost ≤ budget →
      ∃ p ≤ N * Nat.floor ((N : ℚ) / eta),
        ∃ wt Salg, knapsackDP cost prof N p = some (wt, Salg) ∧
          Salg.sum cost ≤ budget ∧
          SStar.sum w - eta * Wmax ≤ Salg.sum w) := by
  intro scale prof
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hscale_pos : 0 < scale := div_pos (mul_pos heta hWmax) hNpos
  have hprof_le : ∀ i, prof i ≤ Nat.floor ((N : ℚ) / eta) := by
    intro i
    dsimp only [prof]
    split_ifs with hci
    · refine Nat.floor_mono ?_
      have h1 : w i / scale ≤ Wmax / scale := div_le_div_of_nonneg_right (hw_le i hci) hscale_pos.le
      have h2 : Wmax / scale = (N : ℚ) / eta := by
        dsimp only [scale]
        field_simp [hWmax.ne', heta.ne', hNpos.ne']
      linarith
    · exact Nat.zero_le _
  refine ⟨hprof_le, fun SStar hcap => ?_⟩
  let pTarget := SStar.sum prof
  have hp_le : pTarget ≤ N * Nat.floor ((N : ℚ) / eta) := by
    calc SStar.sum prof
        ≤ SStar.sum (fun _ => Nat.floor ((N : ℚ) / eta)) :=
          Finset.sum_le_sum fun i _ => hprof_le i
      _ = SStar.card * Nat.floor ((N : ℚ) / eta) := by simp
      _ ≤ N * Nat.floor ((N : ℚ) / eta) :=
          Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ SStar)
  obtain ⟨wt, Salg, hdp, hwt_le⟩ :=
    knapsackDP_complete cost prof N SStar (fun j _ => j.isLt) pTarget le_rfl
  obtain ⟨_, hSalg_wt, hSalg_prof⟩ := knapsackDP_sound cost prof N pTarget wt Salg hdp
  have hSalg_cap : Salg.sum cost ≤ budget := by omega
  have hSStar_floor : SStar.sum w - eta * Wmax ≤ scale * (pTarget : ℚ) := by
    have hcard_le : (SStar.card : ℚ) ≤ (N : ℚ) := by
      have : SStar.card ≤ N := by simpa using Finset.card_le_univ SStar
      exact_mod_cast this
    have hitem : ∀ i ∈ SStar, w i - scale ≤ scale * (prof i : ℚ) := by
      intro i hi
      have hci : cost i ≤ budget := by
        have hle : cost i ≤ SStar.sum cost := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        omega
      have hpi : prof i = Nat.floor (w i / scale) := by simp [prof, hci]
      rw [hpi]
      have hlt : w i / scale < (Nat.floor (w i / scale) : ℚ) + 1 :=
        Nat.lt_floor_add_one (w i / scale)
      have hmul := mul_lt_mul_of_pos_left hlt hscale_pos
      have hcancel : scale * (w i / scale) = w i := mul_div_cancel₀ _ hscale_pos.ne'
      linarith
    have hsum := Finset.sum_le_sum hitem
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hNscale : (SStar.card : ℚ) * scale ≤ eta * Wmax := by
      have h1 : (SStar.card : ℚ) * scale ≤ (N : ℚ) * scale :=
        mul_le_mul_of_nonneg_right hcard_le hscale_pos.le
      have h2 : (N : ℚ) * scale = eta * Wmax := by
        dsimp only [scale]; field_simp [hNpos.ne']
      linarith
    rw [Nat.cast_sum]
    linarith
  have hSalg_ge : scale * ((Salg.sum prof : Nat) : ℚ) ≤ Salg.sum w := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hci
    · have hfl : (Nat.floor (w i / scale) : ℚ) ≤ w i / scale :=
        Nat.floor_le (div_nonneg (hw_nn i) hscale_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hfl hscale_pos.le
      have hcancel : scale * (w i / scale) = w i := mul_div_cancel₀ _ hscale_pos.ne'
      linarith
    · simp [hw_nn i]
  have hprof_mono : scale * (pTarget : ℚ) ≤ scale * ((Salg.sum prof : Nat) : ℚ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hSalg_prof) hscale_pos.le
  exact ⟨pTarget, hp_le, wt, Salg, hdp, hSalg_cap, by linarith⟩

/-- **Strongly Polynomial Singleton Bracket (`dgz22_opt_le_N_mul_singleton_max`):**
for any single-knapsack MNL instance with `v0 > 0`, `r ≥ 0`, `v ≥ 0`, if `Rlow` bounds every
feasible singleton assortment `R({i}) ≤ Rlow`, then EVERY feasible assortment `S` satisfies
`R(S) ≤ N * Rlow`. -/
theorem dgz22_opt_le_N_mul_singleton_max {N : Nat} (inst : KnapsackMNLInstance N)
    (hv0 : 0 < inst.v0) (hr : ∀ i, 0 ≤ inst.r i) (hv : ∀ i, 0 ≤ inst.v i)
    {Rlow : ℚ} (hRlow_nn : 0 ≤ Rlow)
    (hRlow : ∀ i : Fin N, inst.cost i ≤ inst.budget →
      mnlRatRevenue inst.r inst.v inst.v0 (indVec {i}) ≤ Rlow)
    (S : Finset (Fin N)) (hcap : S.sum inst.cost ≤ inst.budget) :
    mnlRatRevenue inst.r inst.v inst.v0 (indVec S) ≤ (N : ℚ) * Rlow := by
  rw [mnlRatRevenue_indVec]
  rw [Finset.sum_div]
  have hterm : ∀ i ∈ S, (inst.r i * inst.v i) / (inst.v0 + S.sum inst.v) ≤ Rlow := by
    intro i hi
    have hci : inst.cost i ≤ inst.budget :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi) hcap
    have hvi_le : inst.v i ≤ S.sum inst.v :=
      Finset.single_le_sum (fun j _ => hv j) hi
    have hd_i : 0 < inst.v0 + inst.v i := by linarith [hv i]
    have h1 : (inst.r i * inst.v i) / (inst.v0 + S.sum inst.v) ≤
        (inst.r i * inst.v i) / (inst.v0 + inst.v i) :=
      div_le_div_of_nonneg_left (mul_nonneg (hr i) (hv i)) hd_i (by linarith)
    have h2 : (inst.r i * inst.v i) / (inst.v0 + inst.v i) =
        mnlRatRevenue inst.r inst.v inst.v0 (indVec {i}) := by
      rw [mnlRatRevenue_indVec]; simp
    linarith [hRlow i hci]
  calc (S.sum fun i => (inst.r i * inst.v i) / (inst.v0 + S.sum inst.v))
      ≤ S.sum fun _ => Rlow := Finset.sum_le_sum hterm
    _ = (S.card : ℚ) * Rlow := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℚ) * Rlow := by
        have hc : (S.card : ℚ) ≤ (N : ℚ) := by
          have : S.card ≤ N := by simpa using Finset.card_le_univ S
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc hRlow_nn

/-- **`Désir–Goyal–Zhang '22` Single-Knapsack MNL `FPTAS` Theorem (`dgz22_knapsack_mnl_fptas`,
*Operations Research* `doi:10.1287/opre.2021.2142`):**
for ANY `N ≥ 1`, accuracy `0 < eps < 1`, feasible target assortment `SStar` with positive revenue
`lamStar = R(SStar) > 0`, and ANY guessed threshold `lam` lying in the geometric grid bracket
`[(1 - eps) * lamStar, (1 - eps / 2) * lamStar]`, running `knapsackDP` on the profit-scaled
positive line scores `w_i(lam) = max(0, v_i (r_i - lam))` with `eta = eps / 2` (table profit bound
`≤ N * ⌊2 N / eps⌋ = O(N^2 / eps)`) returns a knapsack-feasible assortment `Salg` achieving
**`(1 - eps) * lamStar ≤ R(Salg)`**! -/
theorem dgz22_knapsack_mnl_fptas {N : Nat} (hN : 1 ≤ N) (inst : KnapsackMNLInstance N)
    (hv0 : 0 < inst.v0) (hv : ∀ i, 0 ≤ inst.v i)
    {eps : ℚ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (SStar : Finset (Fin N)) (hcap : SStar.sum inst.cost ≤ inst.budget)
    (hopt_pos : 0 < mnlRatRevenue inst.r inst.v inst.v0 (indVec SStar))
    {lam : ℚ} (hlam_lo : (1 - eps) * mnlRatRevenue inst.r inst.v inst.v0 (indVec SStar) ≤ lam)
    (hlam_hi : lam ≤ (1 - eps / 2) * mnlRatRevenue inst.r inst.v inst.v0 (indVec SStar)) :
    let lamStar := mnlRatRevenue inst.r inst.v inst.v0 (indVec SStar)
    let w : Fin N → ℚ := fun i => max 0 (inst.v i * (inst.r i - lam))
    ∃ Wmax : ℚ, 0 < Wmax ∧
      (∀ i, inst.cost i ≤ inst.budget → w i ≤ Wmax) ∧
      let scale : ℚ := (eps / 2) * Wmax / (N : ℚ)
      let prof : Fin N → Nat := fun i =>
        if inst.cost i ≤ inst.budget ∧ lam ≤ inst.r i then Nat.floor (w i / scale) else 0
      ∃ p ≤ N * Nat.floor ((N : ℚ) / (eps / 2)),
        ∃ wt Salg,
          knapsackDP inst.cost prof N p = some (wt, Salg) ∧
          Salg.sum inst.cost ≤ inst.budget ∧
          (1 - eps) * lamStar ≤ mnlRatRevenue inst.r inst.v inst.v0 (indVec Salg) := by
  intro lamStar w
  -- Restrict `SStar` to items with `lam ≤ r i`, which stays feasible and has positive sum `≥ v0 * lamStar`.
  let Spos : Finset (Fin N) := SStar.filter fun i => lam ≤ inst.r i
  have hSpos_sub : Spos ⊆ SStar := Finset.filter_subset _ _
  have hSpos_cap : Spos.sum inst.cost ≤ inst.budget :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSpos_sub fun _ _ _ => Nat.zero_le _) hcap
  have hlam_le_star : lam ≤ lamStar := by linarith
  have hSpos_sum_ge : inst.v0 * lamStar ≤ Spos.sum w := by
    have hden_pos : 0 < inst.v0 + SStar.sum inst.v := by
      have hnn : 0 ≤ SStar.sum inst.v := Finset.sum_nonneg fun i _ => hv i
      linarith
    have hnum_eq : SStar.sum (fun i => inst.r i * inst.v i) =
        lamStar * (inst.v0 + SStar.sum inst.v) := by
      have hrev := mnlRatRevenue_indVec inst.r inst.v inst.v0 SStar
      dsimp only [lamStar]
      rw [hrev]
      exact (div_mul_cancel₀ _ hden_pos.ne').symm
    have hline_all : inst.v0 * lamStar ≤ SStar.sum (fun i => inst.v i * (inst.r i - lam)) := by
      have hexp : SStar.sum (fun i => inst.v i * (inst.r i - lam)) =
          SStar.sum (fun i => inst.r i * inst.v i) - lam * SStar.sum inst.v := by
        have h1 : SStar.sum (fun i => inst.v i * (inst.r i - lam)) =
            SStar.sum (fun i => inst.r i * inst.v i - lam * inst.v i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hnum_eq]
      have hsum_v : 0 ≤ SStar.sum inst.v := Finset.sum_nonneg fun i _ => hv i
      nlinarith
    have hpos_ge : SStar.sum (fun i => inst.v i * (inst.r i - lam)) ≤ Spos.sum w := by
      have hsplit : SStar.sum (fun i => inst.v i * (inst.r i - lam)) =
          Spos.sum (fun i => inst.v i * (inst.r i - lam)) +
            (SStar.filter fun i => ¬ lam ≤ inst.r i).sum (fun i => inst.v i * (inst.r i - lam)) :=
        (Finset.sum_filter_add_sum_filter_not SStar (fun i => lam ≤ inst.r i) _).symm
      have hneg_le : (SStar.filter fun i => ¬ lam ≤ inst.r i).sum
          (fun i => inst.v i * (inst.r i - lam)) ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          have hlt : inst.r i < lam := lt_of_not_ge (Finset.mem_filter.mp hi).2
          exact mul_nonpos_of_nonneg_of_nonpos (hv i) (by linarith)
      have hpos_eq : Spos.sum (fun i => inst.v i * (inst.r i - lam)) = Spos.sum w := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge : lam ≤ inst.r i := (Finset.mem_filter.mp hi).2
        have hnn : 0 ≤ inst.v i * (inst.r i - lam) := mul_nonneg (hv i) (by linarith)
        dsimp only [w]
        rw [max_eq_right hnn]
      linarith
    exact le_trans hline_all hpos_ge
  -- Define `Wmax` as the exact maximum of `w i` over knapsack-feasible items (and bounded by `Spos.sum w`!).
  -- Specifically, set `Wmax = max (max_{c_i ≤ B} w i) (v0 * lamStar)`? Wait: we need `Wmax ≤ Spos.sum w`
  -- ONLY if we use `(1 - eps/2) * Spos.sum w`; actually `Wmax = max_{c_i ≤ B} w i` is ≤ OPT_w!
  -- Here `Wmax = max_{i ∈ feasItems} w i` where if any `i` achieves `w i > v0 * lamStar`,
  -- that single feasible item `{i}` ALREADY achieves `R({i}) ≥ lam`!
  -- So handle both cases cleanly: if some feasible item has `w i ≥ v0 * lam`, take `Wmax = max_{c_i ≤ B} w i`
  -- Wait: use `Wmax = max_{c_i ≤ B} (min (w i) (v0 * lamStar))` or split on `∃ i, cost i ≤ B ∧ v0 * lam ≤ w i`!
  let feasItems : Finset (Fin N) := Finset.univ.filter fun i => inst.cost i ≤ inst.budget
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hSpos_sum_ge
    nlinarith
  obtain ⟨i0, hi0_Spos⟩ := hSpos_ne
  have hfeas_ne : feasItems.Nonempty :=
    ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0,
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi0_Spos) hSpos_cap⟩⟩
  obtain ⟨imax, himax_mem, himax_max⟩ := Finset.exists_max_image feasItems w hfeas_ne
  let Wmax : ℚ := w imax
  have hWmax_ge : ∀ i, inst.cost i ≤ inst.budget → w i ≤ Wmax := fun i hci =>
    himax_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
  have hWmax_pos : 0 < Wmax := by
    have hsum_le : Spos.sum w ≤ (Spos.card : ℚ) * Wmax := by
      calc Spos.sum w
          ≤ Spos.sum fun _ => Wmax := Finset.sum_le_sum fun i hi =>
            hWmax_ge i (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi) hSpos_cap)
        _ = (Spos.card : ℚ) * Wmax := by simp [Finset.sum_const, nsmul_eq_mul]
    have hv0_pos : 0 < inst.v0 * lamStar := mul_pos hv0 hopt_pos
    have hcard_pos : (0 : ℚ) < (Spos.card : ℚ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i0, hi0_Spos⟩)
    nlinarith
  refine ⟨Wmax, hWmax_pos, hWmax_ge, ?_⟩
  let eta : ℚ := eps / 2
  have heta0 : 0 < eta := by dsimp only [eta]; linarith
  let scale : ℚ := eta * Wmax / (N : ℚ)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hscale_pos : 0 < scale := div_pos (mul_pos heta0 hWmax_pos) hNpos
  let prof : Fin N → Nat := fun i =>
    if inst.cost i ≤ inst.budget ∧ lam ≤ inst.r i then Nat.floor (w i / scale) else 0
  -- Choose the better of `Spos` and `{imax}` as the benchmark feasible subset `Sbench`!
  let Sbench : Finset (Fin N) := if Spos.sum w ≤ Wmax then {imax} else Spos
  have hbench_cap : Sbench.sum inst.cost ≤ inst.budget := by
    dsimp only [Sbench]
    split_ifs
    · simpa using (Finset.mem_filter.mp himax_mem).2
    · exact hSpos_cap
  have hbench_ge_Wmax : Wmax ≤ Sbench.sum w := by
    dsimp only [Sbench]
    split_ifs with hle
    · simp [Wmax]
    · linarith
  have hbench_ge_v0 : inst.v0 * lamStar ≤ Sbench.sum w := by
    dsimp only [Sbench]
    split_ifs with hle
    · simp only [Finset.sum_singleton]; exact le_trans hSpos_sum_ge hle
    · exact hSpos_sum_ge
  -- Check that `prof` agrees with the truncated profit `wPos i := if lam ≤ r i then w i else 0`!
  let wPos : Fin N → ℚ := fun i => if lam ≤ inst.r i then w i else 0
  have hwPos_eq_w : ∀ i, wPos i = w i := by
    intro i
    dsimp only [wPos, w]
    split_ifs with hle
    · rfl
    · have hlt : inst.r i < lam := lt_of_not_ge hle
      have hnp : inst.v i * (inst.r i - lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hv i) (by linarith)
      exact (max_eq_left hnp).symm
  have hprof_eq : prof = (fun i => if inst.cost i ≤ inst.budget then Nat.floor (w i / scale) else 0) := by
    funext i
    dsimp only [prof]
    by_cases hci : inst.cost i ≤ inst.budget
    · by_cases hri : lam ≤ inst.r i
      · simp [hci, hri]
      · simp only [hci, hri, and_false, ↓reduceIte]
        have hwi0 : w i = 0 := by rw [← hwPos_eq_w]; simp [wPos, hri]
        simp [hwi0]
    · simp [hci]
  have hfptas := (dgz22_threshold_knapsack_fptas hN inst.cost inst.budget w
    (fun i => le_max_left _ _) hWmax_pos heta0 hWmax_ge).2 Sbench hbench_cap
  rw [← hprof_eq] at hfptas
  obtain ⟨p, hp_le, wt, Salg, hdp, hSalg_cap, hSalg_w⟩ := hfptas
  -- Drop any zero-profit items with `r i < lam`? Wait: `Salg` might contain items with `r i < lam` ONLY
  -- if `prof i = 0`, in which case we keep `Salg` OR wait: `Salg` returned by `knapsackDP` could
  -- have `r i < lam` if `w_i = 0`, wait: if `i ∈ Salg` has `r i < lam`, then `v i * (r i - lam) ≤ 0`
  -- while `w i = 0`, so `Salg.sum (fun i => v i * (r i - lam))` could be SMALLER than `Salg.sum w`!
  -- AHA! Let's check: does `knapsackDP` EVER pick an item with `prof i = 0`?
  -- Wait: if `prof i = 0`, `p - 0 = p`, so `take` has weight `w + cost i ≥ w = skip`, so `optMinWeight`
  -- ALWAYS picks `skip` (`w1 ≤ w1 + cost i` is TRUE)! Let's prove `∀ i ∈ Salg, 0 < prof i`!
  have hSalg_pos_prof : ∀ k p' wt' S', knapsackDP inst.cost prof k p' = some (wt', S') →
      ∀ j ∈ S', 0 < prof j := by
    intro k
    induction k with
    | zero =>
      intro p' wt' S' hdp' j hj
      cases p' with
      | zero =>
        simp only [knapsackDP, Option.some.injEq, Prod.mk.injEq] at hdp'
        rcases hdp' with ⟨rfl, rfl⟩; simp at hj
      | succ _ => simp [knapsackDP] at hdp'
    | succ k' ih =>
      intro p' wt' S' hdp'
      simp only [knapsackDP] at hdp'
      split_ifs at hdp' with hk'
      · set i : Fin N := ⟨k', hk'⟩
        by_cases hpi0 : prof i = 0
        · rw [hpi0, Nat.sub_zero] at hdp'
          cases hs : knapsackDP inst.cost prof k' p' with
          | none => simp [hs, optMinWeight] at hdp'
          | some ws1 =>
            rcases ws1 with ⟨w1, s1⟩
            rw [hs] at hdp'
            simp only [optMinWeight, Nat.le_add_right, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hdp'
            rcases hdp' with ⟨rfl, rfl⟩
            exact ih p' w1 s1 hs
        · have hpi_pos : 0 < prof i := Nat.pos_of_ne_zero hpi0
          cases hs : knapsackDP inst.cost prof k' p' with
          | none =>
            rw [hs] at hdp'
            cases ht : knapsackDP inst.cost prof k' (p' - prof i) with
            | none => simp [ht, optMinWeight] at hdp'
            | some ws2 =>
              rcases ws2 with ⟨w2, s2⟩
              rw [ht] at hdp'
              simp only [optMinWeight, Option.some.injEq, Prod.mk.injEq] at hdp'
              rcases hdp' with ⟨rfl, rfl⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · exact hpi_pos
              · exact ih (p' - prof i) w2 s2 ht j hj2
          | some ws1 =>
            rcases ws1 with ⟨w1, s1⟩
            rw [hs] at hdp'
            cases ht : knapsackDP inst.cost prof k' (p' - prof i) with
            | none =>
              rw [ht] at hdp'
              simp only [optMinWeight, Option.some.injEq, Prod.mk.injEq] at hdp'
              rcases hdp' with ⟨rfl, rfl⟩
              exact ih p' w1 s1 hs
            | some ws2 =>
              rcases ws2 with ⟨w2, s2⟩
              rw [ht] at hdp'
              simp only [optMinWeight] at hdp'
              split_ifs at hdp'
              · simp only [Option.some.injEq, Prod.mk.injEq] at hdp'
                rcases hdp' with ⟨rfl, rfl⟩
                exact ih p' w1 s1 hs
              · simp only [Option.some.injEq, Prod.mk.injEq] at hdp'
                rcases hdp' with ⟨rfl, rfl⟩
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj2
                · exact hpi_pos
                · exact ih (p' - prof i) w2 s2 ht j hj2
      · exact ih p' wt' S' hdp'
  have hSalg_line_eq : Salg.sum (fun i => inst.v i * (inst.r i - lam)) = Salg.sum w := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi_pos : 0 < prof i := hSalg_pos_prof N p wt Salg hdp i hi
    have hri_ge : lam ≤ inst.r i := by
      by_contra hlt
      have : prof i = 0 := by simp [prof, hlt]
      omega
    have hnn : 0 ≤ inst.v i * (inst.r i - lam) := mul_nonneg (hv i) (by linarith)
    dsimp only [w]
    exact (max_eq_right hnn).symm
  have hSalg_ge_v0lam : inst.v0 * lam ≤ Salg.sum (fun i => inst.v i * (inst.r i - lam)) := by
    rw [hSalg_line_eq]
    have h1 : (1 - eta) * (inst.v0 * lamStar) ≤ Salg.sum w := by
      have : Sbench.sum w - eta * Wmax ≥ (1 - eta) * Sbench.sum w := by nlinarith
      have : (1 - eta) * (inst.v0 * lamStar) ≤ (1 - eta) * Sbench.sum w :=
        mul_le_mul_of_nonneg_left hbench_ge_v0 (by dsimp only [eta]; linarith)
      linarith
    have h2 : inst.v0 * lam ≤ (1 - eta) * (inst.v0 * lamStar) := by
      dsimp only [eta]
      nlinarith
    linarith
  have hSalg_rev : lam ≤ mnlRatRevenue inst.r inst.v inst.v0 (indVec Salg) := by
    rw [mnlRatRevenue_indVec]
    have hd_pos : 0 < inst.v0 + Salg.sum inst.v := by
      have hnn : 0 ≤ Salg.sum inst.v := Finset.sum_nonneg fun i _ => hv i
      linarith
    rw [le_div_iff₀ hd_pos]
    have hexp : Salg.sum (fun i => inst.v i * (inst.r i - lam)) =
        Salg.sum (fun i => inst.r i * inst.v i) - lam * Salg.sum inst.v := by
      have h1 : Salg.sum (fun i => inst.v i * (inst.r i - lam)) =
          Salg.sum (fun i => inst.r i * inst.v i - lam * inst.v i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact ⟨p, hp_le, wt, Salg, hdp, hSalg_cap, le_trans hlam_lo hSalg_rev⟩

end PNP.MNLTotallyUnimodularLPAndKnapsackHardnessCore
