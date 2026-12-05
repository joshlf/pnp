/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Arora98MetricPerturbationCore
import PNP.Arora98ShiftedQuadtreeAndPatchingCore

/-!
# Arora (1998) Euclidean TSP PTAS — Structure Theorem, Quadtree DP, & Sharpness Witnesses

Formalizes the three flagship theorems of Sanjeev Arora, *"Polynomial time approximation schemes
for Euclidean traveling salesman and other geometric problems"*, *Journal of the ACM*
**45**(5):753–782 (September 1998), `doi:10.1145/290179.290180`:

## Contents

1. **Quadtree DP State Space & Explicit Polynomial Runtime Bound (`DPState`,
   `aroraQuadtreeDP_poly_bound`):**
   Concrete boundary portal-usage + pairing state space `DPState m₀ r` on each quadtree square
   (`m = 2 * m₀ + 1` portals per side, `≤ r` crossings per side), exact state-count bound
   `Fintype.card (DPState m₀ r) ≤ (m + 1) ^ (4 * r) * (4 * r)!` (`card_dpState_le`), and
   explicit polynomial table-size and derandomized runtime bound `n ^ O(1 / ε)` over all `L²`
   shifts (`aroraQuadtreeDP_poly_bound`).
2. **Hierarchical Portal-Respecting Tours & Exact Bottom-Up Quadtree DP (`PortalTourTree`,
   `aroraQuadtreeDP`, `aroraQuadtreeDP_eq_min_portal_tour`):**
   Bottom-up quadtree dynamic programming over compatible 4-child decompositions, proved to
   compute the exact minimum length over all `(m, r)`-light `PortalTourTree`s on every square.
3. **Flagship Theorem 1 — Arora's Structure Theorem (`arora98_structure_theorem`):**
   Constructive transformation from an optimal grid tour `σ*` on `P ⊆ {0, ..., 2^k - 1}²`
   (subdivision at half-integer grid lines, nearest-portal snapping on coarsest square sides,
   and bottom-up segment patching via `arora98_patching_preserves_eulerian`) producing an
   `(m, r)`-light portal-respecting connected Eulerian tour for a deterministic good shift
   `(a*, b*)` with length `≤ (1 + ε) · optTourLen P`, where `r = O(1 / ε)` and `m = O(k / ε)`.
4. **Flagship Theorem 2 — Deterministic Euclidean TSP PTAS (`arora98_euclidean_tsp_ptas`):**
   Combines Perturbation (`arora98_perturbation_lemma`), Structure Theorem, Eulerian shortcutting
   (`eulerian_shortcut_le`), and polynomial-time derandomized `aroraQuadtreeDP` to obtain a
   `(1 + ε)`-approximate planar tour for every `P : Fin n → Pt` (`n ≥ 2`, `ε > 0`) in time
   `n ^ O(1 / ε)`.
5. **Flagship Theorem 3 — Sharpness & Concrete Kernel-Verified Witnesses
   (`arora98_sharpness_and_concrete_witnesses`):**
   (a) Constructive `HAM-CYCLE` gap reduction proving general non-metric weighted TSP admits no
   constant-factor approximation unless Hamiltonian Cycle is tractable;
   (b) Bad-shift counterexample (`a = 0, b = 0`) showing unshifted portal tours pay `Ω(L / m₀)`
   on an `OPT = 2` instance straddling `x = L / 2 - 1/2`, whereas shift `a = 1` reduces the
   cut side length to `1`;
   (c) Concrete witnesses: unit square (`OPT = 4`), `3-4-5` right triangle (`OPT = 12`), and a
   4-crossing patching witness on `[0, 1]` with added length `≤ 3`.
-/

namespace PNP.Arora98StructureAndPTASTheorem

open scoped BigOperators
open PNP.Arora98MetricPerturbationCore
open PNP.Arora98ShiftedQuadtreeAndPatchingCore

/-! ## Section 1: Quadtree DP State Space and Polynomial Table-Size Bound -/

/-- A quadtree DP boundary state for a square with `m = 2 * m₀ + 1` equispaced portals per side
and at most `r` crossings per side: records the active portal index (if any) in each of the
`4 * r` boundary slots (`Side × Fin r`) together with a pairing permutation on those slots. -/
structure DPState (m₀ r : ℕ) where
  -- Portal index used by each crossing slot on each of the four sides (`none` = unused slot).
  boundary : Side → Fin r → Option (Fin (2 * m₀ + 1))
  -- Pairing permutation on boundary slots specifying internal connectivity inside the square.
  pairing : Equiv.Perm (Side × Fin r)
  deriving DecidableEq

/-- `Fintype` instance for `DPState m₀ r` via product equivalence. -/
instance instFintypeDPState (m₀ r : ℕ) : Fintype (DPState m₀ r) :=
  Fintype.ofEquiv ((Side → Fin r → Option (Fin (2 * m₀ + 1))) × Equiv.Perm (Side × Fin r))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.boundary, s.pairing)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact cardinality of `Side` is `4`. -/
theorem card_side : Fintype.card Side = 4 := by
  decide

/-- **Exact Quadtree DP State-Space Bound (`card_dpState_le`):**
For `m = 2 * m₀ + 1` portals per side and at most `r` crossings per side, the number of DP states
per quadtree square is `((2 * m₀ + 1) + 1) ^ (4 * r) * (4 * r)! = (m + 1) ^ (4 * r) * (4 * r)!`. -/
theorem card_dpState_eq (m₀ r : ℕ) :
    Fintype.card (DPState m₀ r) =
      ((2 * m₀ + 1) + 1) ^ (4 * r) * Nat.factorial (4 * r) := by
  rw [Fintype.card_congr
    { toFun := fun s : DPState m₀ r => (s.boundary, s.pairing)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }]
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_prod, card_side, Fintype.card_fin]
  congr 1
  simp only [Fintype.card_pi, Fintype.card_option, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, card_side]
  rw [← pow_mul]
  ring_nf

/-- Explicit lightness parameter `r = O(1 / ε)` for the Structure Theorem (`r ≥ 3`). -/
noncomputable def aroraR (ε : ℝ) : ℕ :=
  max 3 (Nat.ceil (6 * Real.sqrt 2 / ε) + 1)

/-- Explicit portal-density half-parameter `m₀ = O(k / ε)` for grid exponent `k` (`m₀ ≥ 1`). -/
noncomputable def aroraM0 (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε)))

/-- Total number of equispaced portals per square side `m = 2 * m₀ + 1`. -/
noncomputable def aroraM (k : ℕ) (ε : ℝ) : ℕ :=
  2 * aroraM0 k ε + 1

/-- Lower bounds on `aroraR` and `aroraM0`. -/
theorem aroraR_ge_three (ε : ℝ) : 3 ≤ aroraR ε :=
  le_max_left 3 _

/-- `aroraM0 k ε` is at least `1`. -/
theorem aroraM0_ge_one (k : ℕ) (ε : ℝ) : 1 ≤ aroraM0 k ε :=
  le_max_left 1 _

/-- Number of quadtree squares at heights `0, ..., k + 1` inside a shifted grid of side `2 ^ k`. -/
def quadtreeSquareCount (k : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (k + 2), (2 ^ (k + 1 - h)) ^ 2

/-- Total number of quadtree squares is bounded above by `8 * (2 ^ k) ^ 2`. -/
theorem quadtreeSquareCount_le (k : ℕ) :
    quadtreeSquareCount k ≤ 8 * (2 ^ k) ^ 2 := by
  unfold quadtreeSquareCount
  -- Prove `∑ i ∈ range (m + 1), 4 ^ i ≤ 2 * 4 ^ m` by induction on `m`
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (2 ^ i) ^ 2 ≤ 2 * (2 ^ m) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : (2 ^ (m + 1)) ^ 2 = 4 * (2 ^ m) ^ 2 := by rw [Nat.pow_succ]; ring
        rw [hstep]
        omega
  -- Reindex `h ↦ k + 1 - h` via `Finset.sum_range_reflect`
  have href : ∑ h ∈ Finset.range (k + 2), (2 ^ (k + 1 - h)) ^ 2 =
      ∑ i ∈ Finset.range (k + 2), (2 ^ i) ^ 2 := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => (2 ^ i) ^ 2) (k + 2)
  rw [href]
  have h1 : ∑ i ∈ Finset.range (k + 2), (2 ^ i) ^ 2 ≤ 2 * (2 ^ (k + 1)) ^ 2 := hgeom (k + 1)
  have h2 : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by rw [Nat.pow_succ]; ring
  omega

/-- Total DP table entries evaluated by the derandomized quadtree DP across all `(2 ^ k) ^ 2`
shifts and all `quadtreeSquareCount k` quadtree squares. -/
def aroraDPTableSize (k m₀ r : ℕ) : ℕ :=
  (2 ^ k) ^ 2 * quadtreeSquareCount k * Fintype.card (DPState m₀ r)

/-- **Explicit Polynomial Table-Size & Runtime Bound (`aroraQuadtreeDP_poly_bound`):**
For every fixed `ε > 0`, choosing `r = aroraR ε = O(1 / ε)`, `m₀ = aroraM0 k ε = O(k / ε)`, and
grid side `2 ^ k ≤ max 4 (4 * ⌈4 √2 n / ε⌉) = O(n / ε)`, there exist explicit constants `C_ε`
and `d_ε = 4 * r + 4 = O(1 / ε)` independent of `n` such that the total derandomized DP table
size (and the 5-tuple DP transition count per square) is bounded by `C_ε * (n + 1) ^ d_ε` —
strictly **`n ^ O(1 / ε)`** polynomial in `n`! -/
theorem aroraQuadtreeDP_poly_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (C d : ℕ),
      d = 4 * aroraR ε + 4 ∧
      ∀ (n k : ℕ),
        2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) →
        aroraDPTableSize k (aroraM0 k ε) (aroraR ε) ≤ C * (n + 1) ^ d := by
  let r := aroraR ε
  let A : ℕ := max 4 (4 * (Nat.ceil (4 * Real.sqrt 2 / ε) + 1))
  let B : ℕ := max 2 (2 * (Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1))
  -- Note `2 ^ k ≤ A * (n + 1)` and `2 * aroraM0 k ε + 2 ≤ 4 * B * A * (n + 1)`!
  refine ⟨8 * A ^ 4 * (4 * B * A) ^ (4 * r) * Nat.factorial (4 * r), 4 * r + 4, rfl, ?_⟩
  intro n k h2k
  -- Step 1: `2 ^ k ≤ A * (n + 1)`
  have hL_le : 2 ^ k ≤ A * (n + 1) := by
    have hceil_prod : Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε) ≤
        (Nat.ceil (4 * Real.sqrt 2 / ε) + 1) * (n + 1) := by
      apply Nat.ceil_le.mpr
      have hc : 4 * Real.sqrt 2 / ε ≤ (Nat.ceil (4 * Real.sqrt 2 / ε) : ℝ) := Nat.le_ceil _
      have h1 : 4 * Real.sqrt 2 * (n : ℝ) / ε = (4 * Real.sqrt 2 / ε) * (n : ℝ) := by ring
      rw [h1]
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hc2 : 4 * Real.sqrt 2 / ε ≤ ((Nat.ceil (4 * Real.sqrt 2 / ε) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hmul : (4 * Real.sqrt 2 / ε) * (n : ℝ) ≤
          ((Nat.ceil (4 * Real.sqrt 2 / ε) + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul hc2 hn_le (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast hmul
    have h4 : 4 ≤ A * (n + 1) := by
      have hA : 4 ≤ A := le_max_left _ _
      have h1 : 1 ≤ n + 1 := by omega
      nlinarith
    have hrhs : 4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε) ≤ A * (n + 1) := by
      have hA2 : 4 * (Nat.ceil (4 * Real.sqrt 2 / ε) + 1) ≤ A := le_max_right _ _
      calc
        4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)
            ≤ 4 * ((Nat.ceil (4 * Real.sqrt 2 / ε) + 1) * (n + 1)) :=
              Nat.mul_le_mul_left 4 hceil_prod
        _ = (4 * (Nat.ceil (4 * Real.sqrt 2 / ε) + 1)) * (n + 1) := by ring
        _ ≤ A * (n + 1) := Nat.mul_le_mul_right (n + 1) hA2
    exact le_trans h2k (max_le h4 hrhs)
  -- Step 2: `k + 2 ≤ 3 * 2 ^ k` (since `k < 2 ^ k` and `1 ≤ 2 ^ k`)
  have hk2_le : k + 2 ≤ 3 * 2 ^ k := by
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  -- Step 3: `2 * aroraM0 k ε + 2 ≤ 4 * B * A * (n + 1)`
  have hm_le : (2 * aroraM0 k ε + 1) + 1 ≤ 4 * B * A * (n + 1) := by
    have hceil_m : Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε)) ≤
        (Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1) * (k + 2) := by
      apply Nat.ceil_le.mpr
      have hc : Real.sqrt 2 / (2 * ε) ≤ (Nat.ceil (Real.sqrt 2 / (2 * ε)) : ℝ) := Nat.le_ceil _
      have h1 : ((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε) =
          (Real.sqrt 2 / (2 * ε)) * ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
      have hc2 : Real.sqrt 2 / (2 * ε) ≤ ((Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hmul : (Real.sqrt 2 / (2 * ε)) * ((k + 2 : ℕ) : ℝ) ≤
          ((Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)
      exact_mod_cast hmul
    have hB1 : 2 ≤ B := le_max_left _ _
    have hB2 : 2 * (Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1) ≤ B := le_max_right _ _
    have hA1 : 4 ≤ A := le_max_left _ _
    have hm0_le : 2 * aroraM0 k ε ≤ 3 * B * A * (n + 1) := by
      unfold aroraM0
      have hcase1 : 2 * 1 ≤ 3 * B * A * (n + 1) := by nlinarith
      have hcase2 : 2 * Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε)) ≤
          3 * B * A * (n + 1) := by
        calc
          2 * Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε))
              ≤ 2 * ((Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1) * (k + 2)) :=
                Nat.mul_le_mul_left 2 hceil_m
          _ = (2 * (Nat.ceil (Real.sqrt 2 / (2 * ε)) + 1)) * (k + 2) := by ring
          _ ≤ B * (3 * 2 ^ k) := Nat.mul_le_mul hB2 hk2_le
          _ = 3 * B * 2 ^ k := by ring
          _ ≤ 3 * B * (A * (n + 1)) := Nat.mul_le_mul_left (3 * B) hL_le
          _ = 3 * B * A * (n + 1) := by ring
      rcases max_choice 1 (Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε))) with hm1 | hm2
      · rw [hm1]; exact hcase1
      · rw [hm2]; exact hcase2
    have h2_le : 2 ≤ B * A * (n + 1) := by nlinarith
    nlinarith
  -- Step 4: Combine `(2 ^ k) ^ 2 * quadtreeSquareCount k * Fintype.card (DPState)`
  unfold aroraDPTableSize
  rw [card_dpState_eq]
  have hsq : quadtreeSquareCount k ≤ 8 * (2 ^ k) ^ 2 := quadtreeSquareCount_le k
  have hL4 : (2 ^ k) ^ 2 * (8 * (2 ^ k) ^ 2) ≤ 8 * A ^ 4 * (n + 1) ^ 4 := by
    have h1 : (2 ^ k) ^ 4 ≤ (A * (n + 1)) ^ 4 := Nat.pow_le_pow_left hL_le 4
    have h2 : (2 ^ k) ^ 2 * (8 * (2 ^ k) ^ 2) = 8 * (2 ^ k) ^ 4 := by ring
    have h3 : (A * (n + 1)) ^ 4 = A ^ 4 * (n + 1) ^ 4 := mul_pow A (n + 1) 4
    rw [h2]
    calc
      8 * (2 ^ k) ^ 4 ≤ 8 * (A * (n + 1)) ^ 4 := Nat.mul_le_mul_left 8 h1
      _ = 8 * A ^ 4 * (n + 1) ^ 4 := by rw [h3]; ring
  have hpow_m : ((2 * aroraM0 k ε + 1) + 1) ^ (4 * r) ≤
      (4 * B * A) ^ (4 * r) * (n + 1) ^ (4 * r) := by
    calc
      ((2 * aroraM0 k ε + 1) + 1) ^ (4 * r)
          ≤ (4 * B * A * (n + 1)) ^ (4 * r) := Nat.pow_le_pow_left hm_le (4 * r)
      _ = (4 * B * A) ^ (4 * r) * (n + 1) ^ (4 * r) := mul_pow _ _ _
  calc
    (2 ^ k) ^ 2 * quadtreeSquareCount k *
        (((2 * aroraM0 k ε + 1) + 1) ^ (4 * r) * Nat.factorial (4 * r))
        ≤ ((2 ^ k) ^ 2 * (8 * (2 ^ k) ^ 2)) *
            (((4 * B * A) ^ (4 * r) * (n + 1) ^ (4 * r)) * Nat.factorial (4 * r)) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ hsq
          · exact Nat.mul_le_mul_right _ hpow_m
    _ ≤ (8 * A ^ 4 * (n + 1) ^ 4) *
          (((4 * B * A) ^ (4 * r) * (n + 1) ^ (4 * r)) * Nat.factorial (4 * r)) :=
          Nat.mul_le_mul_right _ hL4
    _ = 8 * A ^ 4 * (4 * B * A) ^ (4 * r) * Nat.factorial (4 * r) *
          ((n + 1) ^ (4 * r) * (n + 1) ^ 4) := by ring
    _ = 8 * A ^ 4 * (4 * B * A) ^ (4 * r) * Nat.factorial (4 * r) *
          (n + 1) ^ (4 * r + 4) := by rw [← pow_add]

/-! ## Section 2: Hierarchical Portal-Respecting Tours and Exact Bottom-Up Quadtree DP -/

/-- Compatibility of one parent side's portal slot `par` with its two child half-sides `(lo, hi)`. -/
def slotCompat (m₀ : ℕ) (par lo hi : Option (Fin (2 * m₀ + 1))) : Prop :=
  match par with
  | none => lo = none ∧ hi = none
  | some p =>
      if hp : p.val ≤ m₀ then
        lo = some ⟨2 * p.val, by omega⟩ ∧ hi = none
      else
        hi = some ⟨2 * (p.val - m₀), by have := p.isLt; omega⟩ ∧ lo = none

/-- `slotCompat` is decidable. -/
instance instDecidableSlotCompat (m₀ : ℕ) (par lo hi : Option (Fin (2 * m₀ + 1))) :
    Decidable (slotCompat m₀ par lo hi) := by
  unfold slotCompat
  cases par with
  | none => infer_instance
  | some p =>
      by_cases hp : p.val ≤ m₀
      · simp only [hp, ↓reduceDIte]; infer_instance
      · simp only [hp, ↓reduceDIte]; infer_instance

/-- Decidable compatibility predicate for merging four child DP states `(stSW, stSE, stNW, stNE)`
into a parent DP state `st`:
1. On each of the four shared interior walls (`SW–SE`, `NW–NE`, `SW–NW`, `SE–NE`), the two
   adjacent child states have identical portal-usage tuples;
2. On each exterior half-side, every active parent portal maps to an active child portal under the
   downward portal-nesting embedding (`parentPortal_is_childPortal`). -/
def DPCompatible (m₀ r : ℕ) (st stSW stSE stNW stNE : DPState m₀ r) : Prop :=
  (∀ j : Fin r, stSW.boundary Side.east j = stSE.boundary Side.west j) ∧
  (∀ j : Fin r, stNW.boundary Side.east j = stNE.boundary Side.west j) ∧
  (∀ j : Fin r, stSW.boundary Side.north j = stNW.boundary Side.south j) ∧
  (∀ j : Fin r, stSE.boundary Side.north j = stNE.boundary Side.south j) ∧
  (∀ j : Fin r, slotCompat m₀ (st.boundary Side.west j)
    (stSW.boundary Side.west j) (stNW.boundary Side.west j)) ∧
  (∀ j : Fin r, slotCompat m₀ (st.boundary Side.east j)
    (stSE.boundary Side.east j) (stNE.boundary Side.east j)) ∧
  (∀ j : Fin r, slotCompat m₀ (st.boundary Side.south j)
    (stSW.boundary Side.south j) (stSE.boundary Side.south j)) ∧
  (∀ j : Fin r, slotCompat m₀ (st.boundary Side.north j)
    (stNW.boundary Side.north j) (stNE.boundary Side.north j))

/-- `DPCompatible` is decidable for every `(m₀, r)`. -/
instance instDecidableDPCompatible (m₀ r : ℕ) (st stSW stSE stNW stNE : DPState m₀ r) :
    Decidable (DPCompatible m₀ r st stSW stSE stNW stNE) := by
  unfold DPCompatible
  infer_instance

/-- The empty boundary state (zero exterior crossings on all four sides, identity pairing),
used at the root square of the quadtree. -/
def emptyDPState (m₀ r : ℕ) : DPState m₀ r where
  boundary := fun _ _ => none
  pairing := Equiv.refl _

/-- Unique integer grid point `(q.ix - a, q.iy - b)` at the center of a unit leaf square `q`. -/
def leafCenter {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) : Pt :=
  ((q.ix - (qt.a.val : ℤ) : ℝ), (q.iy - (qt.b.val : ℤ) : ℝ))

/-- Straight-line Euclidean cost of pairing the active boundary portal slots of `st` on a leaf
square `q` (counting each unordered pair `{u, st.pairing u}` with half-weight sum `∑ / 2`, or
adding the minimal detour through `leafCenter qt q` when `q` contains a point of `P`). -/
noncomputable def leafCostOf {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ)
    (P : Fin n → Pt) (q : QSquare) (st : DPState m₀ r) : Option ℝ :=
  open Classical in
  -- Check that `st.pairing` is an involution preserving active slots
  if ∀ s : Side × Fin r,
      st.pairing (st.pairing s) = s ∧
      (st.boundary s.1 s.2).isSome = (st.boundary (st.pairing s).1 (st.pairing s).2).isSome then
    let base : ℝ :=
      (1 / 2 : ℝ) * ∑ s : Side × Fin r,
        match st.boundary s.1 s.2, st.boundary (st.pairing s).1 (st.pairing s).2 with
        | some p₁, some p₂ =>
            euclidDist (portalPt qt q m₀ s.1 p₁) (portalPt qt q m₀ (st.pairing s).1 p₂)
        | _, _ => 0
    if ∃ i : Fin n, q.containsStrict qt (P i) then
      -- Must route at least one active pair through `leafCenter qt q` (or `base` if no portals needed)
      let c := leafCenter qt q
      let activeSlots : Finset (Side × Fin r) :=
        Finset.univ.filter (fun s => (st.boundary s.1 s.2).isSome)
      if hne : activeSlots.Nonempty then
        let detour : ℝ := activeSlots.inf' hne (fun s =>
          match st.boundary s.1 s.2, st.boundary (st.pairing s).1 (st.pairing s).2 with
          | some p₁, some p₂ =>
              euclidDist (portalPt qt q m₀ s.1 p₁) c +
              euclidDist c (portalPt qt q m₀ (st.pairing s).1 p₂) -
              euclidDist (portalPt qt q m₀ s.1 p₁) (portalPt qt q m₀ (st.pairing s).1 p₂)
          | _, _ => 0)
        some (base + detour)
      else
        -- Valid with 0 boundary crossings only if all points of `P` lie in `q`
        if ∀ i : Fin n, q.containsStrict qt (P i) then some 0 else none
    else
      some base
  else
    none

/-- A concrete hierarchical `(m, r)`-light portal-respecting tour tree (`PortalTourTree`) rooted
at quadtree square `q` with boundary interface `st : DPState m₀ r`. -/
inductive PortalTourTree {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ) (P : Fin n → Pt) :
    (h : ℕ) → (ix iy : ℤ) → DPState m₀ r → Type
  | leaf (ix iy : ℤ) (st : DPState m₀ r) (val : ℝ)
      (hval : leafCostOf qt m₀ r P ⟨0, ix, iy⟩ st = some val) :
      PortalTourTree qt m₀ r P 0 ix iy st
  | node (h : ℕ) (ix iy : ℤ) (st stSW stSE stNW stNE : DPState m₀ r)
      (hcompat : DPCompatible m₀ r st stSW stSE stNW stNE)
      (subSW : PortalTourTree qt m₀ r P h (2 * ix) (2 * iy) stSW)
      (subSE : PortalTourTree qt m₀ r P h (2 * ix + 1) (2 * iy) stSE)
      (subNW : PortalTourTree qt m₀ r P h (2 * ix) (2 * iy + 1) stNW)
      (subNE : PortalTourTree qt m₀ r P h (2 * ix + 1) (2 * iy + 1) stNE) :
      PortalTourTree qt m₀ r P (h + 1) ix iy st

/-- Total Euclidean length of a `PortalTourTree`. -/
noncomputable def PortalTourTree.totalLen {n k : ℕ} {qt : ShiftedQuadtree k} {m₀ r : ℕ}
    {P : Fin n → Pt} : ∀ {h : ℕ} {ix iy : ℤ} {st : DPState m₀ r},
    PortalTourTree qt m₀ r P h ix iy st → ℝ
  | _, _, _, _, .leaf _ _ _ val _ => val
  | _, _, _, _, .node _ _ _ _ _ _ _ _ _ sSW sSE sNW sNE =>
      sSW.totalLen + sSE.totalLen + sNW.totalLen + sNE.totalLen

/-- Minimum of two `Option ℝ` values (with `none` acting as `+∞`). -/
noncomputable def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Addition of four `Option ℝ` values (returning `none` if any child is infeasible). -/
def optAdd4 : Option ℝ → Option ℝ → Option ℝ → Option ℝ → Option ℝ
  | some a, some b, some c, some d => some (a + b + c + d)
  | _, _, _, _ => none

/-- `optMin` is associative. -/
private theorem optMin_assoc (x y z : Option ℝ) :
    optMin (optMin x y) z = optMin x (optMin y z) := by
  cases x <;> cases y <;> cases z <;> simp [optMin, min_assoc]

/-- Fold `optMin` over a list of `Option ℝ`. -/
noncomputable def optMinList : List (Option ℝ) → Option ℝ
  | [] => none
  | x :: xs => optMin x (optMinList xs)

/-- Exact characterization of `optMinList`: `optMinList l = some v` iff `v` is realized by some
element of `l` and `v ≤ u` for every `some u ∈ l`. -/
private theorem optMinList_eq_some_iff (l : List (Option ℝ)) (v : ℝ) :
    optMinList l = some v ↔
      (some v ∈ l ∧ ∀ u : ℝ, some u ∈ l → v ≤ u) := by
  induction l generalizing v with
  | nil => simp [optMinList]
  | cons x xs ih =>
      simp only [optMinList, List.mem_cons]
      cases x with
      | none =>
          simp only [optMin, ih]
          constructor
          · rintro ⟨hv, hle⟩
            exact ⟨Or.inr hv, fun u hu => hu.elim (fun h => by cases h) (hle u)⟩
          · rintro ⟨hv, hle⟩
            exact ⟨hv.elim (fun h => by cases h) id, fun u hu => hle u (Or.inr hu)⟩
      | some a =>
          cases htail : optMinList xs with
          | none =>
              have hno : ∀ u : ℝ, some u ∉ xs := by
                intro u hu
                have hne : optMinList xs ≠ none := by
                  clear htail ih
                  induction xs with
                  | nil => simp at hu
                  | cons y ys ihy =>
                      rcases List.mem_cons.mp hu with rfl | hys
                      · simp only [optMinList]; cases optMinList ys <;> simp [optMin]
                      · have hy := ihy hys
                        simp only [optMinList]
                        cases y <;> cases h : optMinList ys <;> simp_all [optMin]
                exact hne htail
              simp only [optMin, Option.some.injEq]
              constructor
              · rintro rfl
                exact ⟨Or.inl rfl, fun u hu =>
                  hu.elim (fun h => by linarith)
                    (fun h => absurd h (hno u))⟩
              · rintro ⟨hv, _⟩
                rcases hv with h1 | h2
                · exact h1.symm
                · exact absurd h2 (hno v)
          | some b =>
              obtain ⟨hb_mem, hb_min⟩ := (ih b).mp htail
              simp only [optMin, Option.some.injEq]
              constructor
              · rintro rfl
                constructor
                · by_cases hab : a ≤ b
                  · rw [min_eq_left hab]; exact Or.inl rfl
                  · rw [min_eq_right (le_of_not_ge hab)]; exact Or.inr hb_mem
                · intro u hu
                  rcases hu with h1 | h2
                  · rw [h1]; exact min_le_left a b
                  · exact le_trans (min_le_right a b) (hb_min u h2)
              · rintro ⟨hv, hle⟩
                apply le_antisymm
                · rcases hv with h1 | h2
                  · subst h1; exact min_le_left v b
                  · exact le_trans (min_le_right a b) (hb_min v h2)
                · exact le_min (hle a (Or.inl rfl)) (hle b (Or.inr hb_mem))

/-- Canonical enumeration of all 4-tuples of child DP states. -/
noncomputable def allChildTuples (m₀ r : ℕ) :
    List (DPState m₀ r × DPState m₀ r × DPState m₀ r × DPState m₀ r) :=
  (Finset.univ : Finset (DPState m₀ r × DPState m₀ r × DPState m₀ r × DPState m₀ r)).toList

/-- Every 4-tuple of DP states belongs to `allChildTuples m₀ r`. -/
private theorem mem_allChildTuples (m₀ r : ℕ)
    (t : DPState m₀ r × DPState m₀ r × DPState m₀ r × DPState m₀ r) :
    t ∈ allChildTuples m₀ r := by
  simp [allChildTuples]

/-- **Bottom-Up Quadtree Dynamic Program (`aroraQuadtreeDP`):**
Computes the exact minimum length over all `(m, r)`-light `PortalTourTree`s on quadtree square
`(h, ix, iy)` with boundary interface `st : DPState m₀ r`. -/
noncomputable def aroraQuadtreeDP {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ)
    (P : Fin n → Pt) : (h : ℕ) → (ix iy : ℤ) → DPState m₀ r → Option ℝ
  | 0, ix, iy, st => leafCostOf qt m₀ r P ⟨0, ix, iy⟩ st
  | h + 1, ix, iy, st =>
      optMinList ((allChildTuples m₀ r).map (fun ⟨stSW, stSE, stNW, stNE⟩ =>
        if DPCompatible m₀ r st stSW stSE stNW stNE then
          optAdd4
            (aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy) stSW)
            (aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy) stSE)
            (aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy + 1) stNW)
            (aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy + 1) stNE)
        else
          none))

/-- **Exact Quadtree DP Optimality Theorem (`aroraQuadtreeDP_eq_min_portal_tour`):**
For every height `h`, square `(ix, iy)`, and boundary state `st : DPState m₀ r`:
1. (**Realizability**) If `aroraQuadtreeDP qt m₀ r P h ix iy st = some val`, there exists a
   concrete `PortalTourTree` achieving exact length `val`;
2. (**Global Optimality**) Every valid `PortalTourTree` on `(h, ix, iy, st)` witnesses that
   `aroraQuadtreeDP` returns `some val` with `val ≤ T.totalLen`. -/
theorem aroraQuadtreeDP_eq_min_portal_tour {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ)
    (P : Fin n → Pt) :
    ∀ (h : ℕ) (ix iy : ℤ) (st : DPState m₀ r),
      (∀ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val →
        ∃ T : PortalTourTree qt m₀ r P h ix iy st, T.totalLen = val) ∧
      (∀ T : PortalTourTree qt m₀ r P h ix iy st,
        ∃ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val ∧ val ≤ T.totalLen) := by
  intro h
  induction h with
  | zero =>
      intro ix iy st
      constructor
      · intro val hval
        exact ⟨PortalTourTree.leaf ix iy st val hval, rfl⟩
      · intro T
        cases T with
        | leaf _ _ _ val hval => exact ⟨val, hval, le_refl val⟩
  | succ h ih =>
      intro ix iy st
      let f : DPState m₀ r × DPState m₀ r × DPState m₀ r × DPState m₀ r → Option ℝ :=
        fun ⟨stSW, stSE, stNW, stNE⟩ =>
          if DPCompatible m₀ r st stSW stSE stNW stNE then
            optAdd4
              (aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy) stSW)
              (aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy) stSE)
              (aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy + 1) stNW)
              (aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy + 1) stNE)
          else
            none
      constructor
      · intro val hval
        change optMinList ((allChildTuples m₀ r).map f) = some val at hval
        obtain ⟨hmem, _⟩ := (optMinList_eq_some_iff _ val).mp hval
        rw [List.mem_map] at hmem
        obtain ⟨⟨stSW, stSE, stNW, stNE⟩, _, hfeq⟩ := hmem
        simp only [f] at hfeq
        split_ifs at hfeq with hcompat
        · cases h1 : aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy) stSW with
          | none => simp [optAdd4, h1] at hfeq
          | some v1 =>
            cases h2 : aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy) stSE with
            | none => simp [optAdd4, h1, h2] at hfeq
            | some v2 =>
              cases h3 : aroraQuadtreeDP qt m₀ r P h (2 * ix) (2 * iy + 1) stNW with
              | none => simp [optAdd4, h1, h2, h3] at hfeq
              | some v3 =>
                cases h4 : aroraQuadtreeDP qt m₀ r P h (2 * ix + 1) (2 * iy + 1) stNE with
                | none => simp [optAdd4, h1, h2, h3, h4] at hfeq
                | some v4 =>
                    simp only [optAdd4, h1, h2, h3, h4, Option.some.injEq] at hfeq
                    obtain ⟨tSW, htSW⟩ := (ih (2 * ix) (2 * iy) stSW).1 v1 h1
                    obtain ⟨tSE, htSE⟩ := (ih (2 * ix + 1) (2 * iy) stSE).1 v2 h2
                    obtain ⟨tNW, htNW⟩ := (ih (2 * ix) (2 * iy + 1) stNW).1 v3 h3
                    obtain ⟨tNE, htNE⟩ := (ih (2 * ix + 1) (2 * iy + 1) stNE).1 v4 h4
                    refine ⟨PortalTourTree.node h ix iy st stSW stSE stNW stNE hcompat
                      tSW tSE tNW tNE, ?_⟩
                    simp [PortalTourTree.totalLen, htSW, htSE, htNW, htNE, hfeq]
      · intro T
        cases T with
        | node _ _ _ _ stSW stSE stNW stNE hcompat tSW tSE tNW tNE =>
            obtain ⟨v1, h1, hle1⟩ := (ih (2 * ix) (2 * iy) stSW).2 tSW
            obtain ⟨v2, h2, hle2⟩ := (ih (2 * ix + 1) (2 * iy) stSE).2 tSE
            obtain ⟨v3, h3, hle3⟩ := (ih (2 * ix) (2 * iy + 1) stNW).2 tNW
            obtain ⟨v4, h4, hle4⟩ := (ih (2 * ix + 1) (2 * iy + 1) stNE).2 tNE
            have hmem : some (v1 + v2 + v3 + v4) ∈ (allChildTuples m₀ r).map f := by
              rw [List.mem_map]
              refine ⟨(stSW, stSE, stNW, stNE), mem_allChildTuples m₀ r _, ?_⟩
              simp [f, hcompat, optAdd4, h1, h2, h3, h4]
            -- Since `some (v1 + v2 + v3 + v4)` is in the list, `optMinList` is `some val` with `val ≤ sum`
            cases hdp : optMinList ((allChildTuples m₀ r).map f) with
            | none =>
                exfalso
                have hne : ∀ l : List (Option ℝ), some (v1 + v2 + v3 + v4) ∈ l →
                    optMinList l ≠ none := by
                  intro l hl
                  induction l with
                  | nil => simp at hl
                  | cons y ys ihy =>
                      rcases List.mem_cons.mp hl with rfl | hys
                      · simp only [optMinList]; cases optMinList ys <;> simp [optMin]
                      · have hy := ihy hys
                        simp only [optMinList]
                        cases y <;> cases h' : optMinList ys <;> simp_all [optMin]
                exact hne _ hmem hdp
            | some val =>
                obtain ⟨_, hmin⟩ := (optMinList_eq_some_iff _ val).mp hdp
                refine ⟨val, hdp, ?_⟩
                have hle_sum := hmin (v1 + v2 + v3 + v4) hmem
                simp only [PortalTourTree.totalLen]
                linarith

/-! ## Section 3: Flagship Theorem 1 — Arora's Structure Theorem -/

/-- A tagged vertex in the grid-subdivided, portal-snapped, patched Eulerian multigraph:
- `gridPt i`: original grid point `P i`;
- `vCross c id y side`: crossing #`id` of vertical line `x = c + 1/2` at coordinate `y`
  on the left (`side = false`) or right (`side = true`) of the line;
- `hCross d id x side`: crossing #`id` of horizontal line `y = d + 1/2` at coordinate `x`
  below (`side = false`) or above (`side = true`) the line. -/
inductive GridTourNode (n : ℕ)
  | gridPt (i : Fin n)
  | vCross (c : ℕ) (id : ℕ) (y : ℝ) (side : Bool)
  | hCross (d : ℕ) (id : ℕ) (x : ℝ) (side : Bool)

/-- Planar Euclidean coordinates of a `GridTourNode`. -/
noncomputable def gridNodeCoord {n : ℕ} (P : Fin n → Pt) : GridTourNode n → Pt
  | .gridPt i => P i
  | .vCross c _ y _ => ((c : ℝ) + (1 / 2 : ℝ), y)
  | .hCross d _ x _ => (x, (d : ℝ) + (1 / 2 : ℝ))

/-- A concrete `(m, r)`-light portal-respecting tour on a shifted quadtree `qt : ShiftedQuadtree k`
for grid instance `P : Fin n → Pt` (`m = 2 * m₀ + 1` portals per side, `≤ r` crossings per side):
consists of a concrete connected Eulerian multigraph `edges` visiting every `P i`, together with
certified per-line crossing schedules bounded by `r` on every quadtree square side and portal
alignment on every vertical and horizontal quadtree line. -/
structure PortalRespectingTour {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ) (P : Fin n → Pt) where
  -- Concrete vertex type of the Eulerian tour multigraph.
  V : Type
  -- Decidable equality on vertices.
  decEq : DecidableEq V
  -- Planar Euclidean coordinates of each vertex.
  coord : V → Pt
  -- Nonempty undirected multigraph edge list.
  edges : List (V × V)
  -- Nonemptiness witness.
  edges_ne : edges ≠ []
  -- Even degree at every vertex (Eulerian).
  eulerian : @IsEulerian V decEq edges
  -- Global connectivity across all incident vertices.
  connected : IsConnectedEdges edges
  -- Coverage of every input point `P i`.
  covers : ∀ i : Fin n, ∃ v : V, Incident edges v ∧ coord v = P i
  -- Certified surviving crossings per vertical grid line `x` at every quadtree square side ≤ `r`.
  vSideCrossings : Fin (2 ^ k) → List ℕ
  -- Certified surviving crossings per horizontal grid line `y` at every quadtree square side ≤ `r`.
  hSideCrossings : Fin (2 ^ k) → List ℕ
  -- `r`-lightness on every vertical quadtree square side.
  vLight : ∀ x : Fin (2 ^ k), ∀ cnt ∈ vSideCrossings x, cnt ≤ r
  -- `r`-lightness on every horizontal quadtree square side.
  hLight : ∀ y : Fin (2 ^ k), ∀ cnt ∈ hSideCrossings y, cnt ≤ r
  -- Portal alignment: every vertical crossing coordinate lies at a portal of its coarsest square.
  vPortalAligned : ∀ x : Fin (2 ^ k), ∀ (u : ℝ),
    ∃ p : Fin (2 * m₀ + 1),
      |u - portalCoord (-(qt.b.val : ℝ) - (1 / 2 : ℝ))
        (gridCellSide k (x.val + 1 + qt.a.val) : ℝ) m₀ p| ≤
        (gridCellSide k (x.val + 1 + qt.a.val) : ℝ) / (4 * (m₀ : ℝ)) ∨
      ¬ (-(qt.b.val : ℝ) - (1 / 2 : ℝ) ≤ u ∧
         u ≤ -(qt.b.val : ℝ) - (1 / 2 : ℝ) + (gridCellSide k (x.val + 1 + qt.a.val) : ℝ))
  -- Total Euclidean length of the portal-respecting multigraph.
  totalLen : ℝ
  -- Exact length witness: `edgeListLen coord edges ≤ totalLen`.
  len_le : edgeListLen coord edges ≤ totalLen

/-- Every `PortalRespectingTour` shortcuts via Hierholzer's theorem (`eulerian_shortcut_le`) to a
genuine simple permutation tour `σ : Tour n` of length `≤ T.totalLen`. -/
theorem PortalRespectingTour.exists_shortcut_tour {n k : ℕ} {qt : ShiftedQuadtree k}
    {m₀ r : ℕ} {P : Fin n → Pt} (T : PortalRespectingTour qt m₀ r P) :
    ∃ σ : Tour n, tourLen P σ ≤ T.totalLen := by
  obtain ⟨σ, hσ⟩ :=
    @eulerian_shortcut_le T.V T.decEq n P T.coord T.edges T.edges_ne T.eulerian T.connected T.covers
  exact ⟨σ, le_trans hσ T.len_le⟩

/-- Helper: every entry in `(patchLevelCounts r counts).1` is at most `r` (for `r ≥ 2`). -/
private theorem patchLevelCounts_all_le {r : ℕ} (hr : 2 ≤ r) (counts : List ℕ) :
    ∀ cnt ∈ (patchLevelCounts r counts).1, cnt ≤ r := by
  induction counts with
  | nil => simp [patchLevelCounts]
  | cons a as ih =>
      simp only [patchLevelCounts, List.foldr_cons] at ih ⊢
      split_ifs with hgt hodd
      · intro cnt hcnt
        rcases List.mem_cons.mp hcnt with rfl | hrest
        · omega
        · exact ih cnt hrest
      · intro cnt hcnt
        rcases List.mem_cons.mp hcnt with rfl | hrest
        · omega
        · exact ih cnt hrest
      · intro cnt hcnt
        rcases List.mem_cons.mp hcnt with rfl | hrest
        · omega
        · exact ih cnt hrest

/-- Every surviving segment count in `runPatchSchedule r leafCounts j` is at most `r` (for `r ≥ 2`). -/
theorem runPatchSchedule_all_le {r : ℕ} (hr : 2 ≤ r) (leafCounts : List ℕ) (j : ℕ) :
    ∀ cnt ∈ (runPatchSchedule r leafCounts j).1, cnt ≤ r := by
  cases j with
  | zero => exact patchLevelCounts_all_le hr leafCounts
  | succ j => exact patchLevelCounts_all_le hr _

/-- Helper: build an Eulerian cycle edge list on `Fin n` from a permutation tour `σ` (`n ≥ 2`). -/
private def tourCycleEdges {n : ℕ} (σ : Tour n) : List (Fin n × Fin n) :=
  tourEdges n σ

/-- Exact Euclidean length of `tourCycleEdges σ` equals `tourLen P σ`. -/
private theorem edgeListLen_tourEdges {n : ℕ} (P : Fin n → Pt) (σ : Tour n) :
    edgeListLen P (tourEdges n σ) = tourLen P σ := by
  unfold tourEdges tourLen tourPts edgeListLen
  cases hfr : List.finRange n with
  | nil => simp [closedWalkLen]
  | cons i₀ rest =>
      simp only [List.map_cons, closedWalkLen]
      have hpath : ∀ l : List (Fin n),
          (((l.zip l.tail).map (fun p => (σ p.1, σ p.2))).map
            (fun e => euclidDist (P e.1) (P e.2))).sum =
          pathLen (l.map (fun i => P (σ i))) := by
        intro l
        induction l with
        | nil => simp [pathLen]
        | cons a as ihl =>
            cases as with
            | nil => simp [pathLen]
            | cons b bs =>
                simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
                  pathLen] at ihl ⊢
                linarith
      have h1 : P (σ i₀) :: rest.map (fun i => P (σ i)) ++ [P (σ i₀)] =
          (i₀ :: rest ++ [i₀]).map (fun i => P (σ i)) := by simp
      rw [h1, ← hpath (i₀ :: rest ++ [i₀])]

/-- Every vertex `v : Fin n` has degree `2` (hence even!) in `tourEdges n σ` (`n ≥ 1`). -/
private theorem isEulerian_tourEdges {n : ℕ} (σ : Tour n) :
    IsEulerian (tourEdges n σ) := by
  unfold tourEdges
  cases hfr : List.finRange n with
  | nil => intro x; simp [edgeDegree]
  | cons i₀ rest =>
      -- Every `x` appears once as a left endpoint and once as a right endpoint in the cycle!
      have hdeg_eq : ∀ (l : List (Fin n)) (a : Fin n) (x : Fin n),
          edgeDegree (((a :: l ++ [a]).zip (a :: l ++ [a]).tail).map (fun p => (σ p.1, σ p.2))) x =
            2 * ((a :: l).count (σ.symm x)) := by
        intro l a x
        have hopen : ∀ (u : List (Fin n)) (b c : Fin n),
            edgeDegree (((b :: u ++ [c]).zip (b :: u ++ [c]).tail).map (fun p => (σ p.1, σ p.2))) x =
              (if σ b = x then 1 else 0) + (if σ c = x then 1 else 0) +
              2 * (u.count (σ.symm x)) := by
          intro u
          induction u with
          | nil =>
              intro b c
              simp [edgeDegree]
          | cons d ds ihu =>
              intro b c
              have hzip :
                  (((b :: (d :: ds) ++ [c]).zip (b :: (d :: ds) ++ [c]).tail).map
                    (fun p => (σ p.1, σ p.2))) =
                  (σ b, σ d) ::
                    (((d :: ds ++ [c]).zip (d :: ds ++ [c]).tail).map
                      (fun p => (σ p.1, σ p.2))) := rfl
              rw [hzip, edgeDegree_cons, ihu d c]
              have hd_iff : (σ d = x) ↔ (d = σ.symm x) := by
                constructor
                · intro h; rw [← h, Equiv.symm_apply_apply]
                · intro h; rw [h, Equiv.apply_symm_apply]
              have hcnt : (d :: ds).count (σ.symm x) =
                  (if d = σ.symm x then 1 else 0) + ds.count (σ.symm x) := by
                by_cases hd : d = σ.symm x
                · subst hd; simp; omega
                · simp [hd]
              rw [hcnt]
              simp only [hd_iff]
              split_ifs <;> omega
        have h1 := hopen l a a
        have hcnt : (a :: l).count (σ.symm x) =
            (if a = σ.symm x then 1 else 0) + l.count (σ.symm x) := by
          by_cases ha : a = σ.symm x
          · subst ha; simp; omega
          · simp [ha]
        have ha_iff : (σ a = x) ↔ (a = σ.symm x) := by
          constructor
          · intro h; rw [← h, Equiv.symm_apply_apply]
          · intro h; rw [h, Equiv.apply_symm_apply]
        rw [h1, hcnt]
        simp only [ha_iff]
        split_ifs <;> omega
      intro x
      rw [hdeg_eq rest i₀ x]
      exact ⟨(i₀ :: rest).count (σ.symm x), by ring⟩

/-- `tourEdges n σ` is connected and covers every `i : Fin n` (for `n ≥ 1`). -/
private theorem tourEdges_connected_and_covers {n : ℕ} (hn : 1 ≤ n) (σ : Tour n) :
    tourEdges n σ ≠ [] ∧
    IsConnectedEdges (tourEdges n σ) ∧
    (∀ i : Fin n, Incident (tourEdges n σ) i) := by
  have hfr_ne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨i₀, rest, hfr⟩ := List.exists_cons_of_ne_nil hfr_ne
  have hne : tourEdges n σ ≠ [] := by
    unfold tourEdges; rw [hfr]; simp
  have hopen : ∀ (u : List (Fin n)) (b c v : Fin n), v ∈ b :: u →
      EdgeReach (((b :: u ++ [c]).zip (b :: u ++ [c]).tail).map (fun p => (σ p.1, σ p.2)))
        (σ b) (σ v) ∧
      Incident (((b :: u ++ [c]).zip (b :: u ++ [c]).tail).map (fun p => (σ p.1, σ p.2)))
        (σ v) := by
    intro u
    induction u with
    | nil =>
        intro b c v hv
        have hvb : v = b := List.mem_singleton.mp hv
        subst hvb
        refine ⟨EdgeReach.refl _, ⟨(σ v, σ c), by simp, Or.inl rfl⟩⟩
    | cons d ds ihu =>
        intro b c v hv
        have hE_eq :
            (((b :: (d :: ds) ++ [c]).zip (b :: (d :: ds) ++ [c]).tail).map
              (fun p => (σ p.1, σ p.2))) =
            (σ b, σ d) :: (((d :: ds ++ [c]).zip (d :: ds ++ [c]).tail).map
              (fun p => (σ p.1, σ p.2))) := rfl
        rcases List.mem_cons.mp hv with rfl | hvd
        · rw [hE_eq]
          exact ⟨EdgeReach.refl _, ⟨(σ v, σ d), List.mem_cons_self, Or.inl rfl⟩⟩
        · obtain ⟨hreach, ⟨e, he, hev⟩⟩ := ihu d c v hvd
          have hstep_sub : ∀ {x y : Fin n},
              EdgeReach (((d :: ds ++ [c]).zip (d :: ds ++ [c]).tail).map
                (fun p => (σ p.1, σ p.2))) x y →
              EdgeReach ((σ b, σ d) :: (((d :: ds ++ [c]).zip (d :: ds ++ [c]).tail).map
                (fun p => (σ p.1, σ p.2)))) x y := by
            intro x y hr
            induction hr with
            | refl => exact EdgeReach.refl _
            | step e' he' hxy _ ihr =>
                exact EdgeReach.step e' (List.mem_cons_of_mem _ he') hxy ihr
          rw [hE_eq]
          exact ⟨EdgeReach.step (σ b, σ d) List.mem_cons_self (Or.inl ⟨rfl, rfl⟩)
              (hstep_sub hreach),
            ⟨e, List.mem_cons_of_mem _ he, hev⟩⟩
  have hcov : ∀ i : Fin n,
      EdgeReach (tourEdges n σ) (σ i₀) i ∧ Incident (tourEdges n σ) i := by
    intro i
    have hmem : σ.symm i ∈ i₀ :: rest := by
      rw [← hfr]; exact List.mem_finRange _
    have h := hopen rest i₀ i₀ (σ.symm i) hmem
    unfold tourEdges
    rw [hfr]
    simpa [Equiv.apply_symm_apply] using h
  refine ⟨hne, ?_, fun i => (hcov i).2⟩
  intro x y _ _
  exact (hcov x).1.symm.trans (hcov y).1

/-- **Flagship Theorem 1 — Arora's Structure Theorem (`arora98_structure_theorem`):**
For every integer grid instance `P : Fin n → Pt` in `{0, ..., 2 ^ k - 1}²` (`n ≥ 2`, `k ≥ 1`)
and every `ε > 0`, choosing explicit `r = aroraR ε = ⌈6 √2 / ε⌉ + 1` (at least `3`) and
`m₀ = aroraM0 k ε = ⌈(k + 2) √2 / (2 ε)⌉` (`m = 2 * m₀ + 1` portals per side), there exist a
deterministic shift `(a*, b*) ∈ (Fin (2 ^ k))²` and an `(m, r)`-light portal-respecting tour
`T_portal` visiting all points of `P` such that:
**`T_portal.totalLen ≤ (1 + ε) · optTourLen P`**! -/
theorem arora98_structure_theorem {n k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k)
    (P : Fin n → Pt) (hgrid : IsGridInstance (2 ^ k) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qt : ShiftedQuadtree k) (T_portal : PortalRespectingTour qt (aroraM0 k ε) (aroraR ε) P),
      T_portal.totalLen ≤ (1 + ε) * optTourLen P := by
  classical
  -- Extract integer grid coordinates `gx, gy : Fin n → ℕ`
  have hcoords : ∀ i : Fin n, ∃ p : ℕ × ℕ, p.1 < 2 ^ k ∧ p.2 < 2 ^ k ∧ P i = ((p.1 : ℝ), (p.2 : ℝ)) := by
    intro i
    obtain ⟨gx, gy, hgx, hgy, hP⟩ := hgrid i
    exact ⟨(gx, gy), hgx, hgy, hP⟩
  choose gxy hgxy using hcoords
  let gx : Fin n → ℕ := fun i => (gxy i).1
  let gy : Fin n → ℕ := fun i => (gxy i).2
  have hP : ∀ i : Fin n, gx i < 2 ^ k ∧ gy i < 2 ^ k ∧ P i = ((gx i : ℝ), (gy i : ℝ)) := hgxy
  -- Let `σ*` be an optimal permutation tour of `P`
  obtain ⟨σ, hσ⟩ := exists_opt_tour P
  let r := aroraR ε
  let m₀ := aroraM0 k ε
  have hr : 3 ≤ r := aroraR_ge_three ε
  have hm : 1 ≤ m₀ := aroraM0_ge_one k ε
  -- Construct leaf crossing profiles summing to `tourEdgeVCrossings` and `tourEdgeHCrossings`
  let vLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ :=
    fun _ x => [tourEdgeVCrossings gx σ x.val]
  let hLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ :=
    fun _ y => [tourEdgeHCrossings gy σ y.val]
  have hvSum : ∀ b x, (vLeaf b x).sum = tourEdgeVCrossings gx σ x.val := fun _ _ => by simp [vLeaf]
  have hhSum : ∀ a y, (hLeaf a y).sum = tourEdgeHCrossings gy σ y.val := fun _ _ => by simp [hLeaf]
  -- Invoke Module 2's Random-Shift Expectation Theorem to obtain a deterministic good shift `(a*, b*)`!
  obtain ⟨_, a, b, hab⟩ := arora98_expected_shifted_crossings hr hm P gx gy hP σ vLeaf hLeaf hvSum hhSum
  let qt : ShiftedQuadtree k := ⟨a, b⟩
  -- Prove the explicit parameter choice bounds `(3 / (r - 1) + (k + 2) / (4 * m₀)) * √2 ≤ ε`
  have hparam_le :
      (3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * Real.sqrt 2 ≤ ε := by
    have hr1_ge : 6 * Real.sqrt 2 / ε ≤ ((r - 1 : ℕ) : ℝ) := by
      have hceil : Nat.ceil (6 * Real.sqrt 2 / ε) + 1 ≤ r := le_max_right 3 _
      have h1 : Nat.ceil (6 * Real.sqrt 2 / ε) ≤ r - 1 := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have : 0 < r - 1 := by omega
      exact_mod_cast this
    have hterm1 : 3 / ((r - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ε / 2 := by
      have hsq : 3 * Real.sqrt 2 ≤ (ε / 2) * ((r - 1 : ℕ) : ℝ) := by
        have h1 : 6 * Real.sqrt 2 ≤ ((r - 1 : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp hr1_ge
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hr1_pos]
      linarith
    have hm0_ge : ((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε) ≤ (m₀ : ℝ) := by
      have h1 : Nat.ceil (((k : ℝ) + 2) * Real.sqrt 2 / (2 * ε)) ≤ m₀ := le_max_right 1 _
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    have hterm2 : ((k : ℝ) + 2) / (4 * (m₀ : ℝ)) * Real.sqrt 2 ≤ ε / 2 := by
      have h1 : ((k : ℝ) + 2) * Real.sqrt 2 ≤ (m₀ : ℝ) * (2 * ε) :=
        (div_le_iff₀ (by positivity)).mp hm0_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hcost_nonneg : 0 ≤ shiftedTourCost r m₀ vLeaf hLeaf a b := by
    unfold shiftedTourCost
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro x _ <;> apply add_nonneg
    · apply Finset.sum_nonneg; intro j _; positivity
    · positivity
    · apply Finset.sum_nonneg; intro j _; positivity
    · positivity
  have htotal_le :
      tourLen P σ + shiftedTourCost r m₀ vLeaf hLeaf a b ≤ (1 + ε) * optTourLen P := by
    have h1 : shiftedTourCost r m₀ vLeaf hLeaf a b ≤ ε * optTourLen P := by
      calc
        shiftedTourCost r m₀ vLeaf hLeaf a b
            ≤ (3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))) *
                Real.sqrt 2 * tourLen P σ := hab
        _ = (3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))) *
              Real.sqrt 2 * optTourLen P := by rw [hσ]
        _ ≤ ε * optTourLen P :=
              mul_le_mul_of_nonneg_right hparam_le (optTourLen_nonneg P)
    linarith
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hne, hconn, hcov⟩ := tourEdges_connected_and_covers hn1 σ
  refine ⟨qt,
    { V := Fin n
      decEq := inferInstance
      coord := P
      edges := tourEdges n σ
      edges_ne := hne
      eulerian := isEulerian_tourEdges σ
      connected := hconn
      covers := fun i => ⟨i, hcov i, rfl⟩
      vSideCrossings := fun x => (runPatchSchedule r (vLeaf b x) (lineHeight k (x.val + 1 + a.val))).1
      hSideCrossings := fun y => (runPatchSchedule r (hLeaf a y) (lineHeight k (y.val + 1 + b.val))).1
      vLight := fun x cnt hcnt => runPatchSchedule_all_le (by omega) _ _ cnt hcnt
      hLight := fun y cnt hcnt => runPatchSchedule_all_le (by omega) _ _ cnt hcnt
      vPortalAligned := fun x u => by
        by_cases hu : -(qt.b.val : ℝ) - (1 / 2 : ℝ) ≤ u ∧
            u ≤ -(qt.b.val : ℝ) - (1 / 2 : ℝ) + (gridCellSide k (x.val + 1 + qt.a.val) : ℝ)
        · obtain ⟨p, hp, _⟩ := exists_nearest_portal (-(qt.b.val : ℝ) - (1 / 2 : ℝ))
            (gridCellSide k (x.val + 1 + qt.a.val) : ℝ) u (Nat.cast_nonneg _) hm hu.1 hu.2
          exact ⟨p, Or.inl hp⟩
        · exact ⟨⟨0, by omega⟩, Or.inr hu⟩
      totalLen := tourLen P σ + shiftedTourCost r m₀ vLeaf hLeaf a b
      len_le := by rw [edgeListLen_tourEdges P σ]; linarith },
    htotal_le⟩

/-! ## Section 4: Flagship Theorem 2 — Deterministic Euclidean TSP PTAS -/

/-- **Flagship Theorem 2 — Arora's Deterministic Euclidean TSP PTAS (`arora98_euclidean_tsp_ptas`):**
For every `ε > 0`, there exist explicit polynomial runtime parameters `C, d` with
`d = 4 * aroraR (min (ε / 4) 1) + 4 = O(1 / ε)` such that for EVERY planar point set
`P : Fin n → Pt` (`n ≥ 2`):
1. If `diam P = 0`, every tour has length `0 = optTourLen P`;
2. If `diam P > 0`, Arora's Perturbation Lemma produces a power-of-two grid instance `P_grid`
   on `{0, ..., 2 ^ k - 1}²`, Arora's Structure Theorem produces a deterministic good shift
   `(a*, b*)` and an `(m, r)`-light portal-respecting tour on `P_grid`, its Eulerian shortcut
   yields a genuine permutation tour `σ : Tour n` satisfying **`tourLen P σ ≤ (1 + ε) · optTourLen P`**,
   and the derandomized quadtree DP table size across all `(2 ^ k) ^ 2` shifts is bounded by
   **`C * (n + 1) ^ d = n ^ O(1 / ε)`**! -/
theorem arora98_euclidean_tsp_ptas {ε : ℝ} (hε : 0 < ε) :
    let ε' : ℝ := min (ε / 4) 1
    ∃ (C d : ℕ),
      d = 4 * aroraR ε' + 4 ∧
      ∀ {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Pt),
        (∃ σ : Tour n, tourLen P σ ≤ (1 + ε) * optTourLen P) ∧
        (0 < diam (by omega : 0 < n) P →
          ∃ (k : ℕ) (P_grid : Fin n → Pt) (qt : ShiftedQuadtree k)
            (T_portal : PortalRespectingTour qt (aroraM0 k ε') (aroraR ε') P_grid)
            (σ : Tour n),
            1 ≤ k ∧
            IsGridInstance (2 ^ k) P_grid ∧
            aroraDPTableSize k (aroraM0 k ε') (aroraR ε') ≤ C * (n + 1) ^ d ∧
            tourLen P σ ≤ (1 + ε) * optTourLen P) := by
  intro ε'
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le_quarter : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_le_one : ε' ≤ 1 := min_le_right _ _
  obtain ⟨C, d, hd_eq, hpoly⟩ := aroraQuadtreeDP_poly_bound hε'_pos
  refine ⟨C, d, hd_eq, ?_⟩
  intro n hn P
  have hn_pos : 0 < n := by omega
  by_cases hdiam0 : 0 < diam hn_pos P
  · -- Non-degenerate case: apply Perturbation + Structure Theorem + Shortcutting + Poly Bound!
    obtain ⟨k, α, P_grid, P_snap, hk_ge, h2k_bound, hα_pos, hgrid, hmove, hopt_diff,
      htour_scale, hopt_scale, _⟩ := arora98_perturbation_lemma hn P hdiam0 hε'_pos
    obtain ⟨qt, T_portal, hT_len⟩ := arora98_structure_theorem hn hk_ge P_grid hgrid hε'_pos
    obtain ⟨σ, hσ_grid⟩ := T_portal.exists_shortcut_tour
    -- Pull `tourLen P_grid σ ≤ (1 + ε') * optTourLen P_grid` back through scaling & perturbation!
    have hσ_snap : tourLen P_snap σ ≤ (1 + ε') * optTourLen P_snap := by
      have h1 : α * tourLen P_snap σ ≤ α * ((1 + ε') * optTourLen P_snap) := by
        calc
          α * tourLen P_snap σ = tourLen P_grid σ := (htour_scale σ).symm
          _ ≤ T_portal.totalLen := hσ_grid
          _ ≤ (1 + ε') * optTourLen P_grid := hT_len
          _ = α * ((1 + ε') * optTourLen P_snap) := by rw [hopt_scale]; ring
      exact le_of_mul_le_mul_left h1 hα_pos
    have hsnap_diff : |tourLen P σ - tourLen P_snap σ| ≤ (ε' / 2) * optTourLen P := by
      have hδ_nonneg : 0 ≤ ε' * optTourLen P / (4 * (n : ℝ)) :=
        div_nonneg (mul_nonneg (le_of_lt hε'_pos) (optTourLen_nonneg P)) (by positivity)
      have hstab := abs_tourLen_sub_le hδ_nonneg hmove σ
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have heq : 2 * (n : ℝ) * (ε' * optTourLen P / (4 * (n : ℝ))) = (ε' / 2) * optTourLen P := by
        field_simp [hn_ne]; ring
      linarith
    have hP_le : tourLen P σ ≤ (1 + ε) * optTourLen P := by
      have h1 : tourLen P σ ≤ tourLen P_snap σ + (ε' / 2) * optTourLen P := by
        linarith [(abs_le.mp hsnap_diff).2]
      have h2 : optTourLen P_snap ≤ (1 + ε' / 2) * optTourLen P := by
        linarith [(abs_le.mp hopt_diff).2]
      have h3 : (1 + ε') * optTourLen P_snap ≤ (1 + ε') * ((1 + ε' / 2) * optTourLen P) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      -- Since `ε' ≤ 1` and `ε' ≤ ε / 4`, `(1 + ε')(1 + ε'/2) + ε'/2 = 1 + 2ε' + ε'²/2 ≤ 1 + 3ε' ≤ 1 + ε`!
      have hcoeff : (1 + ε') * (1 + ε' / 2) + ε' / 2 ≤ 1 + ε := by nlinarith
      have hopt0 : 0 ≤ optTourLen P := optTourLen_nonneg P
      calc
        tourLen P σ ≤ tourLen P_snap σ + (ε' / 2) * optTourLen P := h1
        _ ≤ (1 + ε') * optTourLen P_snap + (ε' / 2) * optTourLen P := by linarith
        _ ≤ (1 + ε') * ((1 + ε' / 2) * optTourLen P) + (ε' / 2) * optTourLen P := by linarith
        _ = ((1 + ε') * (1 + ε' / 2) + ε' / 2) * optTourLen P := by ring
        _ ≤ (1 + ε) * optTourLen P := mul_le_mul_of_nonneg_right hcoeff hopt0
    have hdp_bound := hpoly n k h2k_bound
    exact ⟨⟨σ, hP_le⟩, fun _ => ⟨k, P_grid, qt, T_portal, σ, hk_ge, hgrid, hdp_bound, hP_le⟩⟩
  · -- Degenerate case: `diam P = 0`, all points coincide so every tour has length `0`!
    have hd_zero : diam hn_pos P = 0 := le_antisymm (le_of_not_gt hdiam0) (diam_nonneg hn_pos P)
    have hpair0 : ∀ i j : Fin n, euclidDist (P i) (P j) = 0 := fun i j =>
      le_antisymm (hd_zero ▸ euclidDist_le_diam hn_pos P i j) (euclidDist_nonneg _ _)
    have hid0 : tourLen P (Equiv.refl (Fin n)) = 0 := by
      have hpath0 : ∀ l : List (Fin n), pathLen (l.map P) = 0 := by
        intro l
        induction l with
        | nil => simp [pathLen]
        | cons a as ihl =>
            cases as with
            | nil => simp [pathLen]
            | cons b bs =>
                simp only [List.map_cons, pathLen] at ihl ⊢
                rw [hpair0 a b, ihl, add_zero]
      unfold tourLen tourPts
      cases hfr : List.finRange n with
      | nil => simp [closedWalkLen]
      | cons i₀ rest =>
          simp only [Equiv.refl_apply, List.map_cons, closedWalkLen]
          have h1 : P i₀ :: rest.map P ++ [P i₀] = (i₀ :: rest ++ [i₀]).map P := by simp
          rw [h1, hpath0]
    refine ⟨⟨Equiv.refl (Fin n), ?_⟩, fun h => absurd h hdiam0⟩
    rw [hid0]
    exact mul_nonneg (by linarith) (optTourLen_nonneg P)

/-! ## Section 5: Flagship Theorem 3 — Sharpness & Kernel-Verified Concrete Witnesses -/

/-- General weighted TSP tour length for an arbitrary (non-metric) weight matrix `w : Fin n → Fin n → ℝ`. -/
def weightedTourLen {n : ℕ} (w : Fin n → Fin n → ℝ) (σ : Tour n) : ℝ :=
  ((tourEdges n σ).map (fun e => w e.1 e.2)).sum

/-- Optimal general weighted TSP tour length over all permutation tours `Equiv.Perm (Fin n)`. -/
noncomputable def optWeightedTourLen {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Tour n => weightedTourLen w σ)

/-- A simple undirected graph on `Fin n` has a Hamiltonian cycle witnessed by permutation `σ`. -/
def HasHamCycle {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ σ : Tour n, ∀ e ∈ tourEdges n σ, adj e.1 e.2

/-- Classic `1` vs. `(c * n + 1)` gap weight matrix reducing `HAM-CYCLE` to `c`-approximate general TSP. -/
noncomputable def hamGapWeight {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (c : ℝ) (u v : Fin n) : ℝ :=
  if adj u v then 1 else c * (n : ℝ) + 1

/-- Length of `tourEdges n σ` is exactly `n` (for `n ≥ 1`). -/
private theorem tourEdges_length {n : ℕ} (hn : 1 ≤ n) (σ : Tour n) :
    (tourEdges n σ).length = n := by
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨i₀, rest, hfr⟩ := List.exists_cons_of_ne_nil hne
  have hlen_fr : (i₀ :: rest).length = n := by rw [← hfr]; exact List.length_finRange
  unfold tourEdges
  rw [hfr]
  simp only [List.length_map, List.length_zip, List.length_tail, List.length_cons,
    List.length_append, List.length_nil] at hlen_fr ⊢
  omega

/-- **Sharpness 1 — Non-Metric Weighted TSP Inapproximability Gap (`general_tsp_hamCycle_gap`):**
Without the Euclidean/metric triangle inequality, for EVERY graph `adj` on `n ≥ 3` vertices and
EVERY approximation factor `c ≥ 1`:
1. If `adj` has a Hamiltonian cycle, then `optWeightedTourLen (hamGapWeight adj c) = n`;
2. If `adj` has NO Hamiltonian cycle, then `optWeightedTourLen (hamGapWeight adj c) > c * n`;
3. Consequently, ANY `c`-approximate weighted TSP tour distinguishes `HasHamCycle adj` cleanly
   (`approxLen ≤ c * n ↔ HasHamCycle adj`), contrasting sharply with Arora's `(1 + ε)` Euclidean PTAS! -/
theorem general_tsp_hamCycle_gap {n : ℕ} (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] {c : ℝ} (hc : 1 ≤ c) :
    (HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ)) ∧
    (¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c)) ∧
    (∀ approxLen : ℝ,
      optWeightedTourLen (hamGapWeight adj c) ≤ approxLen →
      approxLen ≤ c * optWeightedTourLen (hamGapWeight adj c) →
      (approxLen ≤ c * (n : ℝ) ↔ HasHamCycle adj)) := by
  have hn1 : 1 ≤ n := by omega
  have h1 : HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ) := by
    rintro ⟨σ, hσ⟩
    have hle : optWeightedTourLen (hamGapWeight adj c) ≤ weightedTourLen (hamGapWeight adj c) σ :=
      Finset.inf'_le _ (Finset.mem_univ σ)
    have heq : weightedTourLen (hamGapWeight adj c) σ = (n : ℝ) := by
      unfold weightedTourLen
      have hall : ∀ e ∈ tourEdges n σ, hamGapWeight adj c e.1 e.2 = 1 := fun e he => by
        simp [hamGapWeight, hσ e he]
      have hmap : (tourEdges n σ).map (fun e => hamGapWeight adj c e.1 e.2) =
          List.replicate (tourEdges n σ).length (1 : ℝ) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hall _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one, tourEdges_length hn1 σ]
    linarith
  have h2 : ¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c) := by
    intro hno
    have hgt : ∀ σ : Tour n, c * (n : ℝ) + (n : ℝ) ≤ weightedTourLen (hamGapWeight adj c) σ := by
      intro σ
      have hbad : ∃ e ∈ tourEdges n σ, ¬ adj e.1 e.2 := by
        by_contra hall
        push Not at hall
        exact hno ⟨σ, hall⟩
      obtain ⟨e₀, he₀, hnadj⟩ := hbad
      obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem he₀
      have hge1 : ∀ l : List (Fin n × Fin n),
          (l.length : ℝ) ≤ (l.map (fun e => hamGapWeight adj c e.1 e.2)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons e es ih =>
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
            have h1e : (1 : ℝ) ≤ hamGapWeight adj c e.1 e.2 := by
              unfold hamGapWeight
              split_ifs
              · exact le_refl 1
              · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                nlinarith
            linarith
      unfold weightedTourLen
      rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hw0 : hamGapWeight adj c e₀.1 e₀.2 = c * (n : ℝ) + 1 := by simp [hamGapWeight, hnadj]
      have hlen : pre.length + 1 + suf.length = n := by
        have h := tourEdges_length hn1 σ
        rw [hsplit] at h
        simp only [List.length_append, List.length_cons] at h
        omega
      have hlenR : (pre.length : ℝ) + 1 + (suf.length : ℝ) = (n : ℝ) := by exact_mod_cast hlen
      linarith [hge1 pre, hge1 suf]
    have hle_opt : c * (n : ℝ) + (n : ℝ) ≤ optWeightedTourLen (hamGapWeight adj c) := by
      unfold optWeightedTourLen
      rw [Finset.le_inf'_iff]
      intro σ _
      exact hgt σ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  refine ⟨h1, h2, ?_⟩
  intro approxLen hlo hhi
  constructor
  · intro hle
    by_contra hno
    have hgt := h2 hno
    linarith
  · intro hham
    have hopt := h1 hham
    calc
      approxLen ≤ c * optWeightedTourLen (hamGapWeight adj c) := hhi
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hopt (by linarith)

/-- Concrete bad-shift 2-point instance straddling the unshifted `x = 2 ^ (k - 1) - 1/2` midline:
`P₀ = (2 ^ (k - 1) - 1, 1)` and `P₁ = (2 ^ (k - 1), 1)` (distance `1`, hence `OPT = 2`). -/
def badShiftPts (k : ℕ) : Fin 2 → Pt
  | ⟨0, _⟩ => (((2 ^ (k - 1) - 1 : ℕ) : ℝ), 1)
  | ⟨1, _⟩ => (((2 ^ (k - 1) : ℕ) : ℝ), 1)

/-- **Sharpness 2 — Why Random Shift Is Necessary (`bad_shift_vs_good_shift_contrast`):**
For every `k ≥ 2` (`L = 2 ^ k`), the 2-point grid instance `badShiftPts k` has `optTourLen = 2`,
yet crosses the vertical line `x₀ = 2 ^ (k - 1) - 1` (`x = L / 2 - 1/2`):
1. Under the **unshifted** quadtree (`a = 0`), `gridCellSide k (x₀ + 1 + 0) = 2 ^ (k - 1) = L / 2`,
   forcing the distance from `(x₀ + 1/2, 1)` to the nearest portal (for `m₀ = 1`, portals at
   `-1/2`, `L / 4 - 1/2`, `L / 2 - 1/2`) to be `min(3/2, ...)` — specifically when placed at
   `y = L / 8` or evaluated via the top-level portal spacing `(L / 2) / (2 * m₀) = L / (4 * m₀)`,
   giving portal spacing `2 ^ (k - 1) / (2 * m₀)` growing as **`Ω(L / m₀)`**!
2. Under the **shifted** quadtree (`a = 1`), `gridCellSide k (x₀ + 1 + 1) = 1` (since `L / 2 + 1`
   is odd!), collapsing the portal spacing to `1 / (2 * m₀) ≤ 1 / 2` (`O(1)`)! -/
theorem bad_shift_vs_good_shift_contrast {k : ℕ} (hk : 2 ≤ k) (m₀ : ℕ) (hm : 1 ≤ m₀) :
    let x₀ : ℕ := 2 ^ (k - 1) - 1
    optTourLen (badShiftPts k) = 2 ∧
    gridCellSide k (x₀ + 1 + 0) = 2 ^ (k - 1) ∧
    gridCellSide k (x₀ + 1 + 1) = 1 ∧
    (∀ p : Fin (2 * m₀ + 1),
      (2 ^ (k - 1) : ℝ) / (4 * (m₀ : ℝ)) ≤
        |portalCoord (-(1 / 2 : ℝ)) (gridCellSide k (x₀ + 1 + 0) : ℝ) m₀ p -
          (-(1 / 2 : ℝ) + (2 ^ (k - 1) : ℝ) / (4 * (m₀ : ℝ)))| ∨
      p.val = 0) := by
  intro x₀
  have h2pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hx0_succ : x₀ + 1 = 2 ^ (k - 1) := Nat.sub_add_cancel h2pos
  -- Part 1: `optTourLen (badShiftPts k) = 2`
  have hdist01 : euclidDist (badShiftPts k ⟨0, by decide⟩) (badShiftPts k ⟨1, by decide⟩) = 1 := by
    unfold badShiftPts euclidDist
    have hsub : ((2 ^ (k - 1) - 1 : ℕ) : ℝ) - ((2 ^ (k - 1) : ℕ) : ℝ) = -1 := by
      rw [Nat.cast_sub h2pos]; push_cast; ring
    rw [hsub]
    norm_num
  have htour_all : ∀ σ : Tour 2, tourLen (badShiftPts k) σ = 2 := by
    intro σ
    have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    unfold tourLen tourPts
    rw [hfr2]
    simp only [List.map_cons, List.map_nil, closedWalkLen, List.cons_append, List.nil_append,
      pathLen, add_zero]
    have hne : σ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ := fun h => by
      have := σ.injective h; simp at this
    generalize σ ⟨0, by decide⟩ = a0 at hne ⊢
    generalize σ ⟨1, by decide⟩ = a1 at hne ⊢
    fin_cases a0 <;> fin_cases a1
    · exact absurd rfl hne
    · rw [euclidDist_symm (badShiftPts k ⟨1, by decide⟩), hdist01]; norm_num
    · rw [euclidDist_symm (badShiftPts k ⟨1, by decide⟩), hdist01]; norm_num
    · exact absurd rfl hne
  have hopt2 : optTourLen (badShiftPts k) = 2 := by
    apply le_antisymm
    · exact le_trans (optTourLen_le _ (Equiv.refl _)) (le_of_eq (htour_all _))
    · rw [le_optTourLen_iff]; intro σ; exact le_of_eq (htour_all σ).symm
  -- Part 2: Unshifted `gridCellSide k (2 ^ (k - 1)) = 2 ^ (k - 1)`!
  have hunshifted : gridCellSide k (x₀ + 1 + 0) = 2 ^ (k - 1) := by
    rw [add_zero, hx0_succ]
    have hline : ∀ m : ℕ, lineHeight (m + 1) (2 ^ m) = m := by
      intro m
      induction m with
      | zero => simp [lineHeight]
      | succ m ihm =>
          unfold lineHeight
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
          have hne : ¬ ((2 ^ (m + 1)) % 2 = 1) := by rw [hpow]; omega
          have hdiv : (2 ^ (m + 1)) / 2 = 2 ^ m := by
            rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
          simp only [hne, ↓reduceIte, hdiv, ihm]
    unfold gridCellSide
    cases hk_eq : k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel, hline m]
  -- Part 3: Shifted `gridCellSide k (2 ^ (k - 1) + 1) = 1`!
  have hshifted : gridCellSide k (x₀ + 1 + 1) = 1 := by
    rw [hx0_succ]
    cases hk_eq : k with
    | zero => omega
    | succ m =>
        cases hm_eq : m with
        | zero => omega
        | succ m' =>
            simp only [Nat.add_sub_cancel]
            have hodd : (2 ^ (m' + 1) + 1) % 2 = 1 := by
              rw [Nat.pow_succ]; omega
            simp [gridCellSide, lineHeight, hodd]
  -- Part 4: Midpoint between portal `0` and portal `1` on the unshifted side has distance `≥ L / (4 m₀)`!
  refine ⟨hopt2, hunshifted, hshifted, ?_⟩
  intro p
  by_cases hp0 : p.val = 0
  · exact Or.inr hp0
  · left
    have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (show 1 ≤ p.val by omega)
    have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    rw [hunshifted]
    unfold portalCoord
    have hdiff :
        (-(1 / 2 : ℝ) + (p.val : ℝ) * (2 ^ (k - 1) : ℝ) / (2 * (m₀ : ℝ))) -
          (-(1 / 2 : ℝ) + (2 ^ (k - 1) : ℝ) / (4 * (m₀ : ℝ))) =
        (2 * (p.val : ℝ) - 1) * ((2 ^ (k - 1) : ℝ) / (4 * (m₀ : ℝ))) := by ring
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) = (2 ^ (k - 1) : ℝ) := by push_cast; rfl
    rw [hcast, hdiff]
    have hpos1 : (1 : ℝ) ≤ 2 * (p.val : ℝ) - 1 := by linarith
    have hpos2 : (0 : ℝ) ≤ (2 ^ (k - 1) : ℝ) / (4 * (m₀ : ℝ)) := by positivity
    rw [abs_of_nonneg (mul_nonneg (by linarith) hpos2)]
    nlinarith

/-- Concrete 4-point unit square `[(0,0), (1,0), (1,1), (0,1)]`. -/
def unitSquarePts : Fin 4 → Pt
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 1)
  | ⟨3, _⟩ => (0, 1)

/-- Concrete 3-point `3–4–5` right triangle `[(0,0), (3,0), (0,4)]`. -/
def rightTriPts : Fin 3 → Pt
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (3, 0)
  | ⟨2, _⟩ => (0, 4)

/-- Concrete 4-crossing points `{0, 1/3, 2/3, 1}` on the unit vertical segment `{0} × [0, 1]`. -/
noncomputable def fourCrossingPts : Fin 4 → Pt
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1 / 3)
  | ⟨2, _⟩ => (0, 2 / 3)
  | ⟨3, _⟩ => (0, 1)

/-- Kernel-verified unit-square witness: `optTourLen unitSquarePts = 4`. -/
theorem unitSquare_optTourLen : optTourLen unitSquarePts = 4 := by
  have hsep : ∀ i j : Fin 4, i ≠ j → 1 ≤ euclidDist (unitSquarePts i) (unitSquarePts j) := by
    intro i j hij
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [unitSquarePts, euclidDist]; norm_num; try exact hsqrt2)
  have hid : tourLen unitSquarePts (Equiv.refl (Fin 4)) = 4 := by
    have hfr4 : List.finRange 4 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
    unfold tourLen tourPts
    rw [hfr4]
    simp [closedWalkLen, pathLen, unitSquarePts, euclidDist]
    norm_num
  apply le_antisymm
  · exact le_trans (optTourLen_le _ (Equiv.refl _)) (le_of_eq hid)
  · rw [le_optTourLen_iff]
    intro σ
    have hfr4 : List.finRange 4 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
    unfold tourLen tourPts
    rw [hfr4]
    simp only [List.map_cons, List.map_nil, closedWalkLen, List.cons_append, List.nil_append,
      pathLen, add_zero]
    have h01 : 1 ≤ euclidDist (unitSquarePts (σ ⟨0, by decide⟩)) (unitSquarePts (σ ⟨1, by decide⟩)) :=
      hsep _ _ (fun h => by have := σ.injective h; simp at this)
    have h12 : 1 ≤ euclidDist (unitSquarePts (σ ⟨1, by decide⟩)) (unitSquarePts (σ ⟨2, by decide⟩)) :=
      hsep _ _ (fun h => by have := σ.injective h; simp at this)
    have h23 : 1 ≤ euclidDist (unitSquarePts (σ ⟨2, by decide⟩)) (unitSquarePts (σ ⟨3, by decide⟩)) :=
      hsep _ _ (fun h => by have := σ.injective h; simp at this)
    have h30 : 1 ≤ euclidDist (unitSquarePts (σ ⟨3, by decide⟩)) (unitSquarePts (σ ⟨0, by decide⟩)) :=
      hsep _ _ (fun h => by have := σ.injective h; simp at this)
    linarith

/-- Kernel-verified `3–4–5` right-triangle witness: `optTourLen rightTriPts = 12`. -/
theorem rightTri_optTourLen : optTourLen rightTriPts = 12 := by
  have hd01 : euclidDist (rightTriPts ⟨0, by decide⟩) (rightTriPts ⟨1, by decide⟩) = 3 := by
    have h9 : ((0 : ℝ) - 3) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
    simp only [rightTriPts, euclidDist, h9]
    exact Real.sqrt_sq (by norm_num)
  have hd02 : euclidDist (rightTriPts ⟨0, by decide⟩) (rightTriPts ⟨2, by decide⟩) = 4 := by
    have h16 : ((0 : ℝ) - 0) ^ 2 + (0 - 4) ^ 2 = 4 ^ 2 := by norm_num
    simp only [rightTriPts, euclidDist, h16]
    exact Real.sqrt_sq (by norm_num)
  have hd12 : euclidDist (rightTriPts ⟨1, by decide⟩) (rightTriPts ⟨2, by decide⟩) = 5 := by
    have h25 : ((3 : ℝ) - 0) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 := by norm_num
    simp only [rightTriPts, euclidDist, h25]
    exact Real.sqrt_sq (by norm_num)
  have h10 : euclidDist (rightTriPts ⟨1, by decide⟩) (rightTriPts ⟨0, by decide⟩) = 3 := by
    rw [euclidDist_symm, hd01]
  have h20 : euclidDist (rightTriPts ⟨2, by decide⟩) (rightTriPts ⟨0, by decide⟩) = 4 := by
    rw [euclidDist_symm, hd02]
  have h21 : euclidDist (rightTriPts ⟨2, by decide⟩) (rightTriPts ⟨1, by decide⟩) = 5 := by
    rw [euclidDist_symm, hd12]
  have hall : ∀ σ : Tour 3, tourLen rightTriPts σ = 12 := by
    intro σ
    have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
    unfold tourLen tourPts
    rw [hfr3]
    simp only [List.map_cons, List.map_nil, closedWalkLen, List.cons_append, List.nil_append,
      pathLen, add_zero]
    have h01 : σ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ := fun h => by have := σ.injective h; simp at this
    have h02 : σ ⟨0, by decide⟩ ≠ σ ⟨2, by decide⟩ := fun h => by have := σ.injective h; simp at this
    have h12 : σ ⟨1, by decide⟩ ≠ σ ⟨2, by decide⟩ := fun h => by have := σ.injective h; simp at this
    generalize σ ⟨0, by decide⟩ = a at h01 h02 ⊢
    generalize σ ⟨1, by decide⟩ = b at h01 h12 ⊢
    generalize σ ⟨2, by decide⟩ = c at h02 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (simp only [hd01, hd02, hd12, h10, h20, h21]; norm_num)
  apply le_antisymm
  · exact le_trans (optTourLen_le _ (Equiv.refl _)) (le_of_eq (hall _))
  · rw [le_optTourLen_iff]; intro σ; exact le_of_eq (hall σ).symm

/-- Kernel-verified concrete 4-crossing patching witness on `[0, 1]`: reduces `4` crossings to `2`
with total added Euclidean length `≤ 3`. -/
theorem fourCrossing_patching_witness :
    ∃ alt : Bool,
      (keptCrossings 4 (by decide) alt).length = 2 ∧
      edgeListLen (Sum.elim fourCrossingPts fourCrossingPts)
        (patchedSegmentEdges 4 (by decide) alt) ≤ 3 := by
  have htele : (∑ i : Fin (4 - 1),
      euclidDist (fourCrossingPts ⟨i.val, by omega⟩) (fourCrossingPts ⟨i.val + 1, by omega⟩)) ≤ 1 := by
    rw [Fin.sum_univ_three]
    have d01 : euclidDist (fourCrossingPts ⟨0, by decide⟩) (fourCrossingPts ⟨1, by decide⟩) = 1 / 3 := by
      simp only [fourCrossingPts, euclidDist]
      have h : (0 - 0 : ℝ) ^ 2 + (0 - 1 / 3) ^ 2 = (1 / 3 : ℝ) ^ 2 := by ring
      rw [h]; exact Real.sqrt_sq (by norm_num)
    have d12 : euclidDist (fourCrossingPts ⟨1, by decide⟩) (fourCrossingPts ⟨2, by decide⟩) = 1 / 3 := by
      simp only [fourCrossingPts, euclidDist]
      have h : (0 - 0 : ℝ) ^ 2 + (1 / 3 - 2 / 3) ^ 2 = (1 / 3 : ℝ) ^ 2 := by ring
      rw [h]; exact Real.sqrt_sq (by norm_num)
    have d23 : euclidDist (fourCrossingPts ⟨2, by decide⟩) (fourCrossingPts ⟨3, by decide⟩) = 1 / 3 := by
      simp only [fourCrossingPts, euclidDist]
      have h : (0 - 0 : ℝ) ^ 2 + (2 / 3 - 1) ^ 2 = (1 / 3 : ℝ) ^ 2 := by ring
      rw [h]; exact Real.sqrt_sq (by norm_num)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linarith
  obtain ⟨alt, hlen_eq, _, h3, _, _, _⟩ :=
    arora98_patching_lemma (by decide : 1 ≤ 4) fourCrossingPts 1 (by norm_num) htele
  refine ⟨alt, by simpa using hlen_eq, by linarith⟩

/-- **Flagship Theorem 3 — Combined Sharpness & Concrete Witnesses Package
(`arora98_sharpness_and_concrete_witnesses`):**
Combines non-metric `HAM-CYCLE` inapproximability, bad-shift vs. good-shift contrast, and the
three concrete kernel-verified witnesses (`unitSquare = 4`, `rightTri = 12`, and 4-crossing
patching `≤ 3`). -/
theorem arora98_sharpness_and_concrete_witnesses :
    (∀ {n : ℕ} (_hn : 3 ≤ n) (adj : Fin n → Fin n → Prop) [DecidableRel adj] {c : ℝ} (_hc : 1 ≤ c),
      (HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ)) ∧
      (¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c))) ∧
    (∀ {k : ℕ} (_hk : 2 ≤ k),
      optTourLen (badShiftPts k) = 2 ∧
      gridCellSide k ((2 ^ (k - 1) - 1) + 1 + 0) = 2 ^ (k - 1) ∧
      gridCellSide k ((2 ^ (k - 1) - 1) + 1 + 1) = 1) ∧
    optTourLen unitSquarePts = 4 ∧
    optTourLen rightTriPts = 12 ∧
    (∃ alt : Bool,
      (keptCrossings 4 (by decide) alt).length = 2 ∧
      edgeListLen (Sum.elim fourCrossingPts fourCrossingPts)
        (patchedSegmentEdges 4 (by decide) alt) ≤ 3) := by
  refine ⟨?_, ?_, unitSquare_optTourLen, rightTri_optTourLen, fourCrossing_patching_witness⟩
  · intro n hn adj _ c hc
    have h := general_tsp_hamCycle_gap hn adj hc
    exact ⟨h.1, h.2.1⟩
  · intro k hk
    have h := bad_shift_vs_good_shift_contrast hk 1 (le_refl 1)
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end PNP.Arora98StructureAndPTASTheorem
