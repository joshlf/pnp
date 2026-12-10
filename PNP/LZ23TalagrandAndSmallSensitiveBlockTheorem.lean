/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LZ23FractionalCertificateIntegralityCore

/-!
# LZ '23 Module 3: Discrete Talagrand Convex Distance & Small Sensitive Blocks Theorem

This module proves the convex-geometric connection between fractional certificate complexity and
small sensitive blocks, a self-contained proof of Talagrand's `L_2` convex-distance concentration
inequality on `{0, 1}^n`, and the small-sensitive-block theorems for high-variance `[0, 1]`-bounded
functions and low-degree polynomials from Shachar Lovett and Jiapeng Zhang,
*"Fractional Certificates for Bounded Functions"*, *14th Innovations in Theoretical Computer
Science Conference (ITCS 2023)*, LIPIcs Vol. 251, Art. 84, pp. 84:1–84:13,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.84` (Sections 1.1 and 4):

1. **Small-Block Sensitivity & Compact Cube Convex Hulls (`Section 1`):**
   - `(r, ε)`-sensitivity `IsSmallBlockSensitive` / `IsSmallBlockInsensitive` (Definition 26),
     simplex barycenters `barycenter`, `convHull Y ⊆ [0, 1]^n`, compactness and convexity from
     `DruckerMinimaxSymmetricDistCore.isCompact_distSet`, and attained `L_2` and `L_∞` convex-hull
     distances `dist2Conv` and `distInfConv`.
2. **Convex-Hull Separation via Fractional Certificates & Hamming Balls (`Section 2`):**
   - **`Lemma 28`:** `d_∞(x, conv(Y)) ≥ 1 / FC_ε(f, x) ≥ 1 / FC_ε(f)` for
     `Y = {y : |f(x) - f(y)| ≥ ε}` nonempty.
   - **`Lemma 29`:** `d_2(x, conv(Z)) ≥ d_∞(x, conv(Y)) · √r` via `r`-step coordinate zeroing along
     the Hamming-ball hierarchy `B_0(Z) ⊆ B_1(Z) ⊆ ⋯ ⊆ B_r(Z) ⊆ Y`.
3. **Self-Contained Theorem 31 — Talagrand's Convex-Distance Inequality (`Section 3`):**
   - Proves `∑_{x ∈ {0, 1}^n} exp(d_2(x, conv(Y))² / 4) ≤ 4^n / |Y|` by induction on `n` using
     weighted AM-GM and the universal convex weight `θ = 1 - r` (`r = |Y_0| / |Y_1| ∈ (0, 1]`),
     discharging `1 + e^{(1-r)²/4} r^{-r} ≤ 4 / (1 + r)` purely algebraically from
     `Real.quadratic_le_exp_of_nonneg` and `Real.add_one_le_exp`, and deducing **`Theorem 31`**:
     `|X| · |Y| / 2^{2n} ≤ exp(-λ² / 4)`.
4. **Claim 30, Theorem 27, & Corollary 4 (`Section 4`):**
   - **`Claim 30`:** `Var[f] ≤ 2 (a + b)` whenever `Pr[f ≥ E[f] + a] ≤ b` on `[0, 1]`-bounded `f`,
     plus the lower-tail variance bound `Var[f] ≤ 2 Pr[f ≤ E[f]]`.
   - **`Theorem 27`:** `Var[f] ≥ 9ε` implies at least an `ε`-fraction of inputs are
     `(r, ε)`-sensitive whenever `r ≥ 8 · FC_ε(f)² · ln(1 / ε)`.
   - **`Corollary 4`:** for `[0, 1]`-bounded degree-`≤ d` polynomials with `Var[f] ≥ 9ε`, at least
     an `ε`-fraction of inputs have an `ε`-sensitive block of size
     `r = O(d^{16} · max(log_2 n, 1)^{32} · ln(1 / ε) / ε^8)`.
-/

set_option autoImplicit false

namespace PNP.LZ23TalagrandAndSmallSensitiveBlockTheorem

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false DegLe)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem)
open PNP.DruckerStatisticalConcealingCore (IsDist)
open PNP.DruckerMinimaxSymmetricDistCore (distSet convex_distSet isCompact_distSet
  diracDist isDist_diracDist)
open PNP.LZ23SmoothCoverAndBlockMarkovCore
open PNP.LZ23FractionalCertificateIntegralityCore

/-! ## Section 1: Small-Block Sensitivity (`Definition 26`), `conv(Y)`, & `L_2` / `L_∞` Distances -/

section ConvexGeometry

variable {n : ℕ}

/-- **Definition 26 (`(r, ε)`-sensitive input):** `x ∈ {0, 1}^n` admits a block `B ⊆ [n]` of size
`|B| ≤ r` such that `|f(x) - f(x ⊕ B)| ≥ ε` (Lovett–Zhang Section 4). -/
def IsSmallBlockSensitive (f : Assignment n → ℝ) (r : ℕ) (ε : ℝ) (x : Assignment n) : Prop :=
  ∃ B : Finset (Fin n), B.card ≤ r ∧ ε ≤ |f x - f (flipBlock x B)|

/-- **Definition 26 (`(r, ε)`-insensitive input):** no block `B` of size `≤ r` changes `f(x)` by at
least `ε`. -/
def IsSmallBlockInsensitive (f : Assignment n → ℝ) (r : ℕ) (ε : ℝ) (x : Assignment n) : Prop :=
  ¬ IsSmallBlockSensitive f r ε x

/-- Characterization of `(r, ε)`-insensitivity: `|f(x) - f(x ⊕ B)| < ε` for all `|B| ≤ r`. -/
theorem isSmallBlockInsensitive_iff (f : Assignment n → ℝ) (r : ℕ) (ε : ℝ) (x : Assignment n) :
    IsSmallBlockInsensitive f r ε x ↔
      ∀ B : Finset (Fin n), B.card ≤ r → |f x - f (flipBlock x B)| < ε := by
  unfold IsSmallBlockInsensitive IsSmallBlockSensitive
  push Not
  rfl

/-- Upward monotonicity of `(r, ε)`-sensitivity in the radius `r`. -/
theorem IsSmallBlockSensitive.mono_radius {f : Assignment n → ℝ} {r₁ r₂ : ℕ} {ε : ℝ}
    {x : Assignment n} (h : IsSmallBlockSensitive f r₁ ε x) (hr : r₁ ≤ r₂) :
    IsSmallBlockSensitive f r₂ ε x := by
  obtain ⟨B, hcard, hsens⟩ := h
  exact ⟨B, le_trans hcard hr, hsens⟩

/-- Finite set of all `(r, ε)`-sensitive inputs `x ∈ {0, 1}^n`. -/
noncomputable def smallSensPoints (f : Assignment n → ℝ) (r : ℕ) (ε : ℝ) :
    Finset (Assignment n) := by
  classical
  exact Finset.univ.filter (IsSmallBlockSensitive f r ε)

/-- Membership in `smallSensPoints f r ε`. -/
@[simp] theorem mem_smallSensPoints {f : Assignment n → ℝ} {r : ℕ} {ε : ℝ} {x : Assignment n} :
    x ∈ smallSensPoints f r ε ↔ IsSmallBlockSensitive f r ε x := by
  classical
  simp [smallSensPoints]

/-- Embedding `{0, 1}^n ↪ [0, 1]^n ⊆ ℝ^n` mapping `x` to `i ↦ bitVal ℝ (x i)`. -/
def embedCube (x : Assignment n) : Fin n → ℝ :=
  fun i => bitVal ℝ (x i)

/-- Barycenter `∑_{y ∈ Y} w(y) · embedCube(y) ∈ ℝ^n` of a probability distribution `w` on `↥Y`. -/
noncomputable def barycenter {Y : Finset (Assignment n)} (w : ↥Y → ℝ) : Fin n → ℝ :=
  fun i => ∑ y : ↥Y, w y * bitVal ℝ (y.1 i)

/-- `barycenter` is continuous on `(↥Y → ℝ)`. -/
theorem continuous_barycenter (Y : Finset (Assignment n)) :
    Continuous (barycenter (Y := Y)) :=
  continuous_pi fun _i =>
    continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const

/-- Convex hull `conv(Y) ⊆ [0, 1]^n` of a finite subset `Y ⊆ {0, 1}^n`, defined as the image of
the probability simplex `distSet ↥Y` under `barycenter`. -/
def convHull (Y : Finset (Assignment n)) : Set (Fin n → ℝ) :=
  barycenter '' distSet ↥Y

/-- Membership characterization for `convHull Y`. -/
theorem mem_convHull_iff {Y : Finset (Assignment n)} {u : Fin n → ℝ} :
    u ∈ convHull Y ↔ ∃ w : ↥Y → ℝ, IsDist w ∧ barycenter w = u :=
  Iff.rfl

/-- Every vertex `y ∈ Y` has `embedCube y ∈ convHull Y`. -/
theorem embedCube_mem_convHull {Y : Finset (Assignment n)} {y : Assignment n} (hy : y ∈ Y) :
    embedCube y ∈ convHull Y := by
  classical
  refine ⟨diracDist (⟨y, hy⟩ : ↥Y), isDist_diracDist _, ?_⟩
  funext i
  unfold barycenter embedCube diracDist
  rw [Finset.sum_eq_single (⟨y, hy⟩ : ↥Y)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `convHull Y` is nonempty whenever `Y` is nonempty. -/
theorem convHull_nonempty {Y : Finset (Assignment n)} (hY : Y.Nonempty) :
    (convHull Y).Nonempty := by
  obtain ⟨y, hy⟩ := hY
  exact ⟨embedCube y, embedCube_mem_convHull hy⟩

/-- `convHull Y` is compact for every `Y : Finset (Assignment n)`. -/
theorem isCompact_convHull (Y : Finset (Assignment n)) : IsCompact (convHull Y) :=
  isCompact_distSet.image (continuous_barycenter Y)

/-- `convHull Y` is convex for every `Y : Finset (Assignment n)`. -/
theorem convex_convHull (Y : Finset (Assignment n)) : Convex ℝ (convHull Y) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, convex_distSet hw₁ hw₂ ha hb hab, ?_⟩
  funext i
  unfold barycenter
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Monotonicity of `convHull` under subset inclusion `Y₁ ⊆ Y₂`. -/
theorem convHull_mono {Y₁ Y₂ : Finset (Assignment n)} (hsub : Y₁ ⊆ Y₂) :
    convHull Y₁ ⊆ convHull Y₂ := by
  classical
  rintro _ ⟨w, hw, rfl⟩
  let w' : ↥Y₂ → ℝ := fun z => if h : z.1 ∈ Y₁ then w ⟨z.1, h⟩ else 0
  have hw'_dist : IsDist w' := by
    refine IsDist.mk (fun z => by
      dsimp only [w']; split_ifs with h <;> [exact hw.nonneg ⟨z.1, h⟩; exact le_rfl]) ?_
    rw [← hw.sum_eq_one]
    symm
    refine Finset.sum_bij_ne_zero
      (fun (y : ↥Y₁) _ _ => (⟨y.1, hsub y.2⟩ : ↥Y₂))
      (fun _ _ _ => Finset.mem_univ _)
      (fun y₁ _ _ y₂ _ _ h => Subtype.ext (congrArg (fun z : ↥Y₂ => z.1) h))
      (fun z _ hz => ?_)
      (fun y _ _ => by dsimp only [w']; rw [dite_eq_left y.2])
    have hz₁ : z.1 ∈ Y₁ := by
      by_contra hnot
      dsimp only [w'] at hz
      rw [dite_eq_right hnot] at hz
      exact hz rfl
    exact ⟨⟨z.1, hz₁⟩, Finset.mem_univ _, by simpa [w', dite_eq_left hz₁] using hz,
      Subtype.ext rfl⟩
  refine ⟨w', hw'_dist, ?_⟩
  funext i
  unfold barycenter
  symm
  refine Finset.sum_bij_ne_zero
    (fun (y : ↥Y₁) _ _ => (⟨y.1, hsub y.2⟩ : ↥Y₂))
    (fun _ _ _ => Finset.mem_univ _)
    (fun y₁ _ _ y₂ _ _ h => Subtype.ext (congrArg (fun z : ↥Y₂ => z.1) h))
    (fun z _ hz => ?_)
    (fun y _ _ => by dsimp only [w']; rw [dite_eq_left y.2])
  have hz₁ : z.1 ∈ Y₁ := by
    by_contra hnot
    dsimp only [w'] at hz
    rw [dite_eq_right hnot, zero_mul] at hz
    exact hz rfl
  exact ⟨⟨z.1, hz₁⟩, Finset.mem_univ _, by simpa [w', dite_eq_left hz₁] using hz,
    Subtype.ext rfl⟩

/-- Squared Euclidean distance `‖u - v‖_2² = ∑_i (u_i - v_i)²` on `ℝ^n`. -/
def l2Sq (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i - v i) ^ 2

/-- Euclidean `L_2` distance `‖u - v‖_2 = √(∑_i (u_i - v_i)²)` on `ℝ^n`. -/
noncomputable def l2Dist (u v : Fin n → ℝ) : ℝ :=
  Real.sqrt (l2Sq u v)

/-- `l2Sq u v ≥ 0`. -/
theorem l2Sq_nonneg (u v : Fin n → ℝ) : 0 ≤ l2Sq u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `l2Dist u v ≥ 0`. -/
theorem l2Dist_nonneg (u v : Fin n → ℝ) : 0 ≤ l2Dist u v :=
  Real.sqrt_nonneg _

/-- `(l2Dist u v)² = l2Sq u v`. -/
theorem sq_l2Dist (u v : Fin n → ℝ) : (l2Dist u v) ^ 2 = l2Sq u v :=
  Real.sq_sqrt (l2Sq_nonneg u v)

/-- `l2Sq v₀` is continuous in its second argument. -/
theorem continuous_l2Sq_right (v₀ : Fin n → ℝ) : Continuous fun u : Fin n → ℝ => l2Sq v₀ u :=
  continuous_finsetSum _ fun i _ => (continuous_const.sub (continuous_apply i)).pow 2

/-- `l2Dist v₀` is continuous in its second argument. -/
theorem continuous_l2Dist_right (v₀ : Fin n → ℝ) : Continuous fun u : Fin n → ℝ => l2Dist v₀ u :=
  Real.continuous_sqrt.comp (continuous_l2Sq_right v₀)

/-- `L_∞` distance `‖u - v‖_∞ = max_{i ∈ [n]} |u_i - v_i|` on `ℝ^n` (`0` when `n = 0`). -/
def linfDist (u v : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i => |u i - v i|
  else 0

/-- Every coordinate difference is bounded by `linfDist u v`. -/
theorem abs_sub_le_linfDist (u v : Fin n → ℝ) (i : Fin n) : |u i - v i| ≤ linfDist u v := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold linfDist
  rw [dite_eq_left hn]
  exact Finset.le_sup' (fun j : Fin n => |u j - v j|) (Finset.mem_univ i)

/-- `linfDist u v ≥ 0`. -/
theorem linfDist_nonneg (u v : Fin n → ℝ) : 0 ≤ linfDist u v := by
  unfold linfDist
  split_ifs with hn
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j : Fin n => |u j - v j|) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

/-- For `0 < n`, `linfDist u v` is attained at some coordinate `i ∈ [n]`. -/
theorem exists_coord_eq_linfDist (u v : Fin n → ℝ) (hn : 0 < n) :
    ∃ i : Fin n, |u i - v i| = linfDist u v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun j : Fin n => |u j - v j|
  refine ⟨i, ?_⟩
  unfold linfDist
  rw [dite_eq_left hn]
  exact hi.symm

/-- `linfDist v₀` is continuous in its second argument. -/
theorem continuous_linfDist_right (v₀ : Fin n → ℝ) :
    Continuous fun u : Fin n → ℝ => linfDist v₀ u := by
  classical
  unfold linfDist
  split_ifs with hn
  · have haux : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Continuous fun u : Fin n → ℝ => s.sup' hs fun i => |v₀ i - u i| := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
          simpa using (continuous_const.sub (continuous_apply a)).abs
      | cons a t hat hne ih =>
          have hrew : (fun u : Fin n → ℝ =>
              (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
                fun i => |v₀ i - u i|) =
              fun u => max |v₀ a - u a| (t.sup' hne fun i => |v₀ i - u i|) := by
            funext u
            exact Finset.sup'_cons hne (fun i => |v₀ i - u i|)
          rw [hrew]
          exact ((continuous_const.sub (continuous_apply a)).abs).max ih
    exact haux Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  · exact continuous_const

/-- Euclidean distance `d_2(x, conv(Y)) = min_{u ∈ conv(Y)} ‖x - u‖_2` (`0` if `Y = ∅`). -/
noncomputable def dist2Conv (x : Assignment n) (Y : Finset (Assignment n)) : ℝ := by
  classical
  exact if Y.Nonempty then sInf ((fun u => l2Dist (embedCube x) u) '' convHull Y) else 0

/-- `L_∞` distance `d_∞(x, conv(Y)) = min_{u ∈ conv(Y)} ‖x - u‖_∞` (`0` if `Y = ∅`). -/
noncomputable def distInfConv (x : Assignment n) (Y : Finset (Assignment n)) : ℝ := by
  classical
  exact if Y.Nonempty then sInf ((fun u => linfDist (embedCube x) u) '' convHull Y) else 0

/-- `dist2Conv x Y` is attained at a point `u ∈ convHull Y` whenever `Y.Nonempty`. -/
theorem exists_mem_convHull_l2Dist_eq (x : Assignment n) {Y : Finset (Assignment n)}
    (hY : Y.Nonempty) :
    ∃ u ∈ convHull Y,
      l2Dist (embedCube x) u = dist2Conv x Y ∧
        (∀ v ∈ convHull Y, dist2Conv x Y ≤ l2Dist (embedCube x) v) := by
  classical
  obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_convHull Y).exists_isMinOn
    (convHull_nonempty hY) (continuous_l2Dist_right (embedCube x)).continuousOn
  have heq : dist2Conv x Y = l2Dist (embedCube x) u := by
    unfold dist2Conv
    rw [ite_eq_left hY]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ l2Dist_nonneg _ v⟩ ⟨u, hu_mem, rfl⟩
    · exact le_csInf ⟨l2Dist (embedCube x) u, u, hu_mem, rfl⟩
        fun _ ⟨v, hv_mem, hv_eq⟩ => hv_eq ▸ isMinOn_iff.mp hu_min v hv_mem
  exact ⟨u, hu_mem, heq.symm, fun v hv => heq ▸ isMinOn_iff.mp hu_min v hv⟩

/-- `0 ≤ dist2Conv x Y`. -/
theorem dist2Conv_nonneg (x : Assignment n) (Y : Finset (Assignment n)) :
    0 ≤ dist2Conv x Y := by
  classical
  by_cases hY : Y.Nonempty
  · obtain ⟨u, _, hu_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hY
    rw [← hu_eq]
    exact l2Dist_nonneg _ _
  · unfold dist2Conv
    rw [ite_eq_right hY]

/-- For every `v ∈ convHull Y`, `dist2Conv x Y ≤ l2Dist (embedCube x) v` and
`(dist2Conv x Y)² ≤ l2Sq (embedCube x) v`. -/
theorem dist2Conv_sq_le_of_mem_convHull (x : Assignment n) {Y : Finset (Assignment n)}
    {v : Fin n → ℝ} (hv : v ∈ convHull Y) :
    dist2Conv x Y ≤ l2Dist (embedCube x) v ∧
      (dist2Conv x Y) ^ 2 ≤ l2Sq (embedCube x) v := by
  have hY : Y.Nonempty := by
    obtain ⟨w, hw, _⟩ := hv
    obtain ⟨⟨y, hy⟩⟩ := hw.nonempty
    exact ⟨y, hy⟩
  obtain ⟨_, _, _, hmin⟩ := exists_mem_convHull_l2Dist_eq x hY
  have hle := hmin v hv
  refine ⟨hle, ?_⟩
  calc (dist2Conv x Y) ^ 2 ≤ (l2Dist (embedCube x) v) ^ 2 :=
        pow_le_pow_left₀ (dist2Conv_nonneg x Y) hle 2
    _ = l2Sq (embedCube x) v := sq_l2Dist _ _

/-- `distInfConv x Y` is attained at a point `u ∈ convHull Y` whenever `Y.Nonempty`. -/
theorem exists_mem_convHull_linfDist_eq (x : Assignment n) {Y : Finset (Assignment n)}
    (hY : Y.Nonempty) :
    ∃ u ∈ convHull Y,
      linfDist (embedCube x) u = distInfConv x Y ∧
        (∀ v ∈ convHull Y, distInfConv x Y ≤ linfDist (embedCube x) v) := by
  classical
  obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_convHull Y).exists_isMinOn
    (convHull_nonempty hY) (continuous_linfDist_right (embedCube x)).continuousOn
  have heq : distInfConv x Y = linfDist (embedCube x) u := by
    unfold distInfConv
    rw [ite_eq_left hY]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ linfDist_nonneg _ v⟩ ⟨u, hu_mem, rfl⟩
    · exact le_csInf ⟨linfDist (embedCube x) u, u, hu_mem, rfl⟩
        fun _ ⟨v, hv_mem, hv_eq⟩ => hv_eq ▸ isMinOn_iff.mp hu_min v hv_mem
  exact ⟨u, hu_mem, heq.symm, fun v hv => heq ▸ isMinOn_iff.mp hu_min v hv⟩

/-- `0 ≤ distInfConv x Y`. -/
theorem distInfConv_nonneg (x : Assignment n) (Y : Finset (Assignment n)) :
    0 ≤ distInfConv x Y := by
  classical
  by_cases hY : Y.Nonempty
  · obtain ⟨u, _, hu_eq, _⟩ := exists_mem_convHull_linfDist_eq x hY
    rw [← hu_eq]
    exact linfDist_nonneg _ _
  · unfold distInfConv
    rw [ite_eq_right hY]

/-- Antitonicity of `distInfConv` under subset inclusion `Y₁ ⊆ Y₂` (for `Y₁.Nonempty`). -/
theorem distInfConv_anti_subset (x : Assignment n) {Y₁ Y₂ : Finset (Assignment n)}
    (hY₁ : Y₁.Nonempty) (hsub : Y₁ ⊆ Y₂) :
    distInfConv x Y₂ ≤ distInfConv x Y₁ := by
  obtain ⟨u₁, hu₁_mem, hu₁_eq, _⟩ := exists_mem_convHull_linfDist_eq x hY₁
  obtain ⟨_, _, _, hmin₂⟩ := exists_mem_convHull_linfDist_eq x (hY₁.mono hsub)
  rw [← hu₁_eq]
  exact hmin₂ u₁ (convHull_mono hsub hu₁_mem)

end ConvexGeometry

/-! ## Section 2: Lemma 28 (`L_∞` vs `FC_ε`) & Lemma 29 (`L_2` vs `L_∞` via Small Blocks) -/

section Lemma28And29

variable {n : ℕ}

/-- **Lemma 28 (Lovett–Zhang Section 4):** for `f : {0, 1}^n → ℝ`, `x ∈ {0, 1}^n`, `ε > 0`, and
`Y = {y ∈ {0, 1}^n : |f(x) - f(y)| ≥ ε}` nonempty,
`0 < FC_ε(f, x)` and `1 / FC_ε(f) ≤ 1 / FC_ε(f, x) ≤ d_∞(x, conv(Y))`. -/
theorem lemma28_distInfConv_ge_inv_fcEps (f : Assignment n → ℝ) (x : Assignment n) {ε : ℝ}
    (hε : 0 < ε)
    {Y : Finset (Assignment n)}
    (hY_sub : ∀ y ∈ Y, ε ≤ |f x - f y|)
    (hY : Y.Nonempty) :
    0 < fcEpsAt f x ε ∧
      1 / fcEps f ε ≤ 1 / fcEpsAt f x ε ∧
      1 / fcEpsAt f x ε ≤ distInfConv x Y := by
  have hS_ne : (sensBlocks f x ε).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY
    refine ⟨diffSet x y₀, ?_⟩
    rw [mem_sensBlocks, flipBlock_diffSet, abs_sub_comm]
    exact hY_sub y₀ hy₀
  obtain ⟨hfc_pos, π, hπ, hcov, _⟩ := exists_cover_dist_for_fcEpsAt hε hS_ne
  refine ⟨hfc_pos, one_div_le_one_div_of_le hfc_pos (fcEpsAt_le_fcEps f x ε), ?_⟩
  obtain ⟨u, hu_mem, hu_eq, _⟩ := exists_mem_convHull_linfDist_eq x hY
  rw [← hu_eq]
  obtain ⟨w, hw, rfl⟩ := hu_mem
  let s : Fin n → ℝ := fun i => if x i then -1 else 1
  have hs_bit : ∀ (y : Assignment n) (i : Fin n),
      s i * (bitVal ℝ (y i) - bitVal ℝ (x i)) = if i ∈ diffSet x y then 1 else 0 := by
    intro y i
    dsimp only [s]
    cases hx : x i <;> cases hy : y i <;> simp [mem_diffSet, hx, hy]
  have hy_lb : ∀ y : ↥Y,
      1 / fcEpsAt f x ε ≤ ∑ i : Fin n, π i * (s i * (bitVal ℝ (y.1 i) - bitVal ℝ (x i))) := by
    intro y
    have hmem : diffSet x y.1 ∈ sensBlocks f x ε := by
      rw [mem_sensBlocks, flipBlock_diffSet, abs_sub_comm]
      exact hY_sub y.1 y.2
    calc 1 / fcEpsAt f x ε
        ≤ ∑ i : Fin n, if i ∈ diffSet x y.1 then π i else 0 := hcov _ hmem
      _ = ∑ i : Fin n, π i * (s i * (bitVal ℝ (y.1 i) - bitVal ℝ (x i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hs_bit y.1 i]
          split_ifs <;> ring
  calc 1 / fcEpsAt f x ε
      = ∑ y : ↥Y, w y * (1 / fcEpsAt f x ε) := by
        rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
    _ ≤ ∑ y : ↥Y, w y * ∑ i : Fin n, π i * (s i * (bitVal ℝ (y.1 i) - bitVal ℝ (x i))) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy_lb y) (hw.nonneg y)
    _ = ∑ i : Fin n, π i * (s i * (barycenter w i - bitVal ℝ (x i))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold barycenter
        have h1 : (∑ y : ↥Y, w y * (π i * (s i * (bitVal ℝ (y.1 i) - bitVal ℝ (x i))))) =
            π i * (s i * ((∑ y : ↥Y, w y * bitVal ℝ (y.1 i)) -
              (∑ y : ↥Y, w y) * bitVal ℝ (x i))) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h1, hw.sum_eq_one, one_mul]
    _ ≤ ∑ i : Fin n, π i * |embedCube x i - barycenter w i| := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hπ.nonneg i)
        have habs_s : |s i| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        calc s i * (barycenter w i - bitVal ℝ (x i))
            ≤ |s i * (barycenter w i - bitVal ℝ (x i))| := le_abs_self _
          _ = |s i| * |barycenter w i - bitVal ℝ (x i)| := abs_mul _ _
          _ = |embedCube x i - barycenter w i| := by
              rw [habs_s, one_mul, abs_sub_comm]; rfl
    _ ≤ ∑ i : Fin n, π i * linfDist (embedCube x) (barycenter w) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (abs_sub_le_linfDist (embedCube x) (barycenter w) i) (hπ.nonneg i)
    _ = linfDist (embedCube x) (barycenter w) := by
        rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Hamming ball `B_ℓ(Z) = {z ⊕ B : z ∈ Z, |B| ≤ ℓ}` of radius `ℓ` around `Z ⊆ {0, 1}^n`
(Lovett–Zhang Lemma 29). -/
noncomputable def hammingBall (Z : Finset (Assignment n)) (ℓ : ℕ) : Finset (Assignment n) := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ z ∈ Z, ∃ B : Finset (Fin n), B.card ≤ ℓ ∧ y = flipBlock z B

/-- Membership characterization for `hammingBall Z ℓ`. -/
theorem mem_hammingBall {Z : Finset (Assignment n)} {ℓ : ℕ} {y : Assignment n} :
    y ∈ hammingBall Z ℓ ↔ ∃ z ∈ Z, ∃ B : Finset (Fin n), B.card ≤ ℓ ∧ y = flipBlock z B := by
  classical
  simp [hammingBall]

/-- `B_0(Z) = Z`. -/
@[simp] theorem hammingBall_zero (Z : Finset (Assignment n)) : hammingBall Z 0 = Z := by
  ext y
  rw [mem_hammingBall]
  constructor
  · rintro ⟨z, hz, B, hcard, rfl⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), flipBlock_empty]
    exact hz
  · intro hy
    exact ⟨y, hy, ∅, Nat.le_refl 0, (flipBlock_empty y).symm⟩

/-- `Z ⊆ B_ℓ(Z)` for every radius `ℓ`. -/
theorem subset_hammingBall (Z : Finset (Assignment n)) (ℓ : ℕ) : Z ⊆ hammingBall Z ℓ := by
  intro z hz
  exact mem_hammingBall.mpr ⟨z, hz, ∅, by simp, (flipBlock_empty z).symm⟩

/-- **Lemma 29 (Lovett–Zhang Section 4):** for `f : {0, 1}^n → ℝ`, `x ∈ {0, 1}^n`, `t ≥ f(x)`,
`ε > 0`, `r : ℕ`,
`Y = {y ∈ {0, 1}^n : f(y) ≥ t + ε}`, and
`Z = {z ∈ {0, 1}^n : f(z) ≥ t + 2ε ∧ z is (r, ε)-insensitive}`:
whenever `Z` is nonempty, `Y` is nonempty and
`d_∞(x, conv(Y)) · √r ≤ d_2(x, conv(Z))`. -/
theorem lemma29_dist2Conv_ge_distInfConv_mul_sqrt (f : Assignment n → ℝ) (x : Assignment n)
    {t ε : ℝ} (hfx : f x ≤ t) (hε : 0 < ε) (r : ℕ)
    {Y Z : Finset (Assignment n)}
    (hY_mem : ∀ y : Assignment n, t + ε ≤ f y → y ∈ Y)
    (hZ_sub : ∀ z ∈ Z, t + 2 * ε ≤ f z ∧ IsSmallBlockInsensitive f r ε z)
    (hZ : Z.Nonempty) :
    Y.Nonempty ∧ distInfConv x Y * Real.sqrt (r : ℝ) ≤ dist2Conv x Z := by
  classical
  -- Step 1: For every `ℓ ≤ r`, `hammingBall Z ℓ ⊆ Y`.
  have hball_sub_Y : ∀ ℓ : ℕ, ℓ ≤ r → hammingBall Z ℓ ⊆ Y := by
    intro ℓ hℓr y hy
    obtain ⟨z, hz, B, hBcard, rfl⟩ := mem_hammingBall.mp hy
    obtain ⟨hfz, hins⟩ := hZ_sub z hz
    have hlt : |f z - f (flipBlock z B)| < ε :=
      (isSmallBlockInsensitive_iff f r ε z).mp hins B (le_trans hBcard hℓr)
    have hfy : t + ε ≤ f (flipBlock z B) := by
      have h1 := (abs_lt.mp hlt).2
      linarith
    exact hY_mem _ hfy
  have hY_ne : Y.Nonempty := hZ.mono (le_trans (subset_hammingBall Z 0) (hball_sub_Y 0 (Nat.zero_le r)))
  refine ⟨hY_ne, ?_⟩
  -- Also deduce `0 < n` because `f x ≤ t < t + 2ε ≤ f z₀` forces `x ≠ z₀`.
  have hn : 0 < n := by
    obtain ⟨z₀, hz₀⟩ := hZ
    have hfz₀ := (hZ_sub z₀ hz₀).1
    have hne : x ≠ z₀ := fun h => by rw [h] at hfx; linarith
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    exact hne (funext fun i => Fin.elim0 i)
  set p : ℝ := distInfConv x Y
  have hp_nn : 0 ≤ p := distInfConv_nonneg x Y
  -- Step 2: Prove `p² + d_2(x, conv(B_{ℓ+1}(Z)))² ≤ d_2(x, conv(B_ℓ(Z)))²` for all `ℓ < r`.
  have hstep : ∀ ℓ : ℕ, ℓ < r →
      p ^ 2 + (dist2Conv x (hammingBall Z (ℓ + 1))) ^ 2 ≤
        (dist2Conv x (hammingBall Z ℓ)) ^ 2 := by
    intro ℓ hℓ
    have hBℓ_ne : (hammingBall Z ℓ).Nonempty := hZ.mono (subset_hammingBall Z ℓ)
    obtain ⟨u, hu_mem, hu_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hBℓ_ne
    have hu_in_Y : u ∈ convHull Y :=
      convHull_mono (hball_sub_Y ℓ (Nat.le_of_lt hℓ)) hu_mem
    obtain ⟨_, _, _, hmin_inf⟩ := exists_mem_convHull_linfDist_eq x hY_ne
    have hp_le_linf : p ≤ linfDist (embedCube x) u := hmin_inf u hu_in_Y
    obtain ⟨i₀, hi₀⟩ := exists_coord_eq_linfDist (embedCube x) u hn
    have hp_coord : p ≤ |embedCube x i₀ - u i₀| := by rwa [hi₀]
    let wVec : Fin n → ℝ := fun j => if j = i₀ then embedCube x i₀ else u j
    -- Compare `l2Sq (embedCube x) u` and `l2Sq (embedCube x) wVec`.
    have hl2_drop : p ^ 2 + l2Sq (embedCube x) wVec ≤ l2Sq (embedCube x) u := by
      unfold l2Sq
      rw [← Finset.add_sum_erase Finset.univ (fun j => (embedCube x j - u j) ^ 2)
            (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun j => (embedCube x j - wVec j) ^ 2)
            (Finset.mem_univ i₀)]
      have hw0 : (embedCube x i₀ - wVec i₀) ^ 2 = 0 := by simp [wVec]
      have herase : (∑ j ∈ Finset.univ.erase i₀, (embedCube x j - wVec j) ^ 2) =
          ∑ j ∈ Finset.univ.erase i₀, (embedCube x j - u j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [wVec, Finset.ne_of_mem_erase hj]
      have hp_sq : p ^ 2 ≤ (embedCube x i₀ - u i₀) ^ 2 := by
        calc p ^ 2 ≤ |embedCube x i₀ - u i₀| ^ 2 := pow_le_pow_left₀ hp_nn hp_coord 2
          _ = (embedCube x i₀ - u i₀) ^ 2 := sq_abs _
      rw [hw0, zero_add, herase]
      linarith
    -- Show `wVec ∈ convHull (hammingBall Z (ℓ + 1))`.
    have hw_mem : wVec ∈ convHull (hammingBall Z (ℓ + 1)) := by
      obtain ⟨α, hα, hα_eq⟩ := hu_mem
      let g : ↥(hammingBall Z ℓ) → Assignment n :=
        fun b j => if j = i₀ then x i₀ else b.1 j
      have hg_mem : ∀ b : ↥(hammingBall Z ℓ), g b ∈ hammingBall Z (ℓ + 1) := by
        intro b
        obtain ⟨z, hz, C, hC, hb_eq⟩ := mem_hammingBall.mp b.2
        by_cases hsame : b.1 i₀ = x i₀
        · have hgb : g b = b.1 := by
            funext j
            dsimp only [g]
            split_ifs with hj
            · rw [hj, hsame]
            · rfl
          rw [hgb]
          exact mem_hammingBall.mpr ⟨z, hz, C, Nat.le_succ_of_le hC, hb_eq⟩
        · have hgb : g b = flipBlock b.1 {i₀} := by
            funext j
            dsimp only [g]
            by_cases hj : j = i₀
            · subst hj
              simp only [↓reduceIte, flipBlock, Finset.mem_singleton]
              cases h1 : b.1 j <;> cases h2 : x j <;> simp_all
            · simp [flipBlock, hj]
          rw [hgb, hb_eq, flipBlock_symmDiff]
          have hcard_sd : (symmDiff C {i₀}).card ≤ ℓ + 1 := by
            have hsub : symmDiff C {i₀} ⊆ C ∪ {i₀} := symmDiff_subset_union
            calc (symmDiff C {i₀}).card
                ≤ (C ∪ {i₀}).card := Finset.card_le_card hsub
              _ ≤ C.card + ({i₀} : Finset (Fin n)).card := Finset.card_union_le C {i₀}
              _ = C.card + 1 := by simp
              _ ≤ ℓ + 1 := Nat.add_le_add_right hC 1
          exact mem_hammingBall.mpr ⟨z, hz, symmDiff C {i₀}, hcard_sd, rfl⟩
      let α' : ↥(hammingBall Z (ℓ + 1)) → ℝ :=
        fun c => ∑ b : ↥(hammingBall Z ℓ), if g b = c.1 then α b else 0
      have hα'_dist : IsDist α' := by
        refine IsDist.mk (fun c => Finset.sum_nonneg fun b _ => by
          split_ifs <;> [exact hα.nonneg b; exact le_rfl]) ?_
        dsimp only [α']
        rw [Finset.sum_comm]
        have h1 : ∀ b : ↥(hammingBall Z ℓ),
            (∑ c : ↥(hammingBall Z (ℓ + 1)), if g b = c.1 then α b else 0) = α b := by
          intro b
          rw [Finset.sum_eq_single (⟨g b, hg_mem b⟩ : ↥(hammingBall Z (ℓ + 1)))]
          · simp
          · intro c _ hc
            exact ite_eq_right fun h => hc (Subtype.ext h.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        exact hα.sum_eq_one
      refine ⟨α', hα'_dist, ?_⟩
      funext j
      unfold barycenter
      dsimp only [α']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ b : ↥(hammingBall Z ℓ),
          (∑ c : ↥(hammingBall Z (ℓ + 1)),
            (if g b = c.1 then α b else 0) * bitVal ℝ (c.1 j)) =
            α b * bitVal ℝ (g b j) := by
        intro b
        rw [Finset.sum_eq_single (⟨g b, hg_mem b⟩ : ↥(hammingBall Z (ℓ + 1)))]
        · simp
        · intro c _ hc
          rw [ite_eq_right (fun h => hc (Subtype.ext h.symm)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      dsimp only [wVec, g]
      by_cases hj : j = i₀
      · subst hj
        simp only [↓reduceIte, ← Finset.sum_mul, hα.sum_eq_one, one_mul, embedCube]
      · simp only [hj, ↓reduceIte]
        rw [← hα_eq]
        rfl
    have hnext_le : (dist2Conv x (hammingBall Z (ℓ + 1))) ^ 2 ≤ l2Sq (embedCube x) wVec :=
      (dist2Conv_sq_le_of_mem_convHull x hw_mem).2
    have hu_sq : l2Sq (embedCube x) u = (dist2Conv x (hammingBall Z ℓ)) ^ 2 := by
      rw [← hu_eq, sq_l2Dist]
    linarith
  -- Step 3: Telescope from `ℓ = 0` to `r`.
  have htele : ∀ k : ℕ, k ≤ r →
      (k : ℝ) * p ^ 2 + (dist2Conv x (hammingBall Z k)) ^ 2 ≤
        (dist2Conv x (hammingBall Z 0)) ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hmr
        have hm := ih (Nat.le_of_succ_le hmr)
        have hs := hstep m (Nat.lt_of_succ_le hmr)
        push_cast
        linarith
  have hr_sq : (p * Real.sqrt (r : ℝ)) ^ 2 ≤ (dist2Conv x Z) ^ 2 := by
    have h0 := htele r le_rfl
    rw [hammingBall_zero] at h0
    have hnn : 0 ≤ (dist2Conv x (hammingBall Z r)) ^ 2 := sq_nonneg _
    calc (p * Real.sqrt (r : ℝ)) ^ 2
        = (r : ℝ) * p ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_comm]
      _ ≤ (dist2Conv x Z) ^ 2 := by linarith
  have hlhs_nn : 0 ≤ p * Real.sqrt (r : ℝ) := mul_nonneg hp_nn (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ dist2Conv x Z := dist2Conv_nonneg x Z
  nlinarith

end Lemma28And29

/-! ## Section 3: Self-Contained Theorem 31 (Talagrand's Convex-Distance Inequality on `{0, 1}^n`) -/

section TalagrandInequality

/-- **Weighted AM-GM Inequality (`A^r · B^{1 - r} ≤ r A + (1 - r) B`):**
proved in 8 lines directly from `Real.add_one_le_exp` for `A, B > 0` and `r ∈ (0, 1)`. -/
theorem weighted_am_gm_rpow {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr0 : 0 < r) (hr1 : r < 1) :
    A ^ r * B ^ (1 - r) ≤ r * A + (1 - r) * B := by
  set M : ℝ := r * A + (1 - r) * B
  have h1r : 0 < 1 - r := by linarith
  have hM : 0 < M := by positivity
  have hAM_pos : 0 < A / M := div_pos hA hM
  have hBM_pos : 0 < B / M := div_pos hB hM
  have hlogA : Real.log (A / M) ≤ A / M - 1 := by
    have h1 := Real.add_one_le_exp (A / M - 1)
    have h2 : A / M ≤ Real.exp (A / M - 1) := by linarith
    simpa [Real.log_exp] using Real.log_le_log hAM_pos h2
  have hlogB : Real.log (B / M) ≤ B / M - 1 := by
    have h1 := Real.add_one_le_exp (B / M - 1)
    have h2 : B / M ≤ Real.exp (B / M - 1) := by linarith
    simpa [Real.log_exp] using Real.log_le_log hBM_pos h2
  have hcomb : r * Real.log (A / M) + (1 - r) * Real.log (B / M) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlogA hr0.le
    have h2 := mul_le_mul_of_nonneg_left hlogB h1r.le
    have hsum : r * (A / M - 1) + (1 - r) * (B / M - 1) = 0 := by
      have hMeq : r * A + (1 - r) * B = M := rfl
      field_simp [hM.ne']
      linarith
    linarith
  have hexp : (A / M) ^ r * (B / M) ^ (1 - r) ≤ 1 := by
    rw [Real.rpow_def_of_pos hAM_pos, Real.rpow_def_of_pos hBM_pos, ← Real.exp_add,
      mul_comm (Real.log (A / M)) r, mul_comm (Real.log (B / M)) (1 - r)]
    simpa using Real.exp_le_exp.mpr hcomb
  have hscale : A ^ r * B ^ (1 - r) = M * ((A / M) ^ r * (B / M) ^ (1 - r)) := by
    rw [Real.div_rpow hA.le hM.le, Real.div_rpow hB.le hM.le]
    have hMpow : M ^ r * M ^ (1 - r) = M := by
      rw [← Real.rpow_add hM]
      norm_num
    field_simp [hM.ne', (Real.rpow_pos_of_pos hM r).ne', (Real.rpow_pos_of_pos hM (1 - r)).ne']
    exact hMpow
  rw [hscale]
  calc M * ((A / M) ^ r * (B / M) ^ (1 - r)) ≤ M * 1 :=
        mul_le_mul_of_nonneg_left hexp hM.le
    _ = M := mul_one M

/-- **Normalized Sum-of-Powers Bound (Finite Young / Hölder Step):**
if `f, g : α → ℝ` are strictly positive with `∑_a f(a) ≤ α` and `∑_a g(a) ≤ β` (`α, β > 0`),
then for every `r ∈ (0, 1]`, `∑_a f(a)^r · g(a)^{1 - r} ≤ α^r · β^{1 - r}`. -/
theorem sum_rpow_mul_le {α_ty : Type*} [Fintype α_ty] {f g : α_ty → ℝ} {α β r : ℝ}
    (hf : ∀ a, 0 < f a) (hg : ∀ a, 0 < g a) (hα : 0 < α) (hβ : 0 < β)
    (hf_sum : ∑ a, f a ≤ α) (hg_sum : ∑ a, g a ≤ β)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ a, (f a) ^ r * (g a) ^ (1 - r)) ≤ α ^ r * β ^ (1 - r) := by
  rcases lt_or_eq_of_le hr1 with hr_lt | rfl
  · have hpt : ∀ a, (f a / α) ^ r * (g a / β) ^ (1 - r) ≤
        r * (f a / α) + (1 - r) * (g a / β) := fun a =>
      weighted_am_gm_rpow (div_pos (hf a) hα) (div_pos (hg a) hβ) hr0 hr_lt
    have hsum_norm : (∑ a, (f a / α) ^ r * (g a / β) ^ (1 - r)) ≤ 1 := by
      calc (∑ a, (f a / α) ^ r * (g a / β) ^ (1 - r))
          ≤ ∑ a, (r * (f a / α) + (1 - r) * (g a / β)) :=
            Finset.sum_le_sum fun a _ => hpt a
        _ = r * ((∑ a, f a) / α) + (1 - r) * ((∑ a, g a) / β) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_div, Finset.sum_div]
        _ ≤ r * 1 + (1 - r) * 1 := by
            have h1 : (∑ a, f a) / α ≤ 1 := (div_le_one hα).mpr hf_sum
            have h2 : (∑ a, g a) / β ≤ 1 := (div_le_one hβ).mpr hg_sum
            have h1r : 0 ≤ 1 - r := by linarith
            linarith [mul_le_mul_of_nonneg_left h1 hr0.le, mul_le_mul_of_nonneg_left h2 h1r]
        _ = 1 := by ring
    have hfac : (∑ a, (f a) ^ r * (g a) ^ (1 - r)) =
        (α ^ r * β ^ (1 - r)) * (∑ a, (f a / α) ^ r * (g a / β) ^ (1 - r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.div_rpow (hf a).le hα.le, Real.div_rpow (hg a).le hβ.le]
      field_simp [(Real.rpow_pos_of_pos hα r).ne', (Real.rpow_pos_of_pos hβ (1 - r)).ne']
    rw [hfac]
    calc (α ^ r * β ^ (1 - r)) * (∑ a, (f a / α) ^ r * (g a / β) ^ (1 - r))
        ≤ (α ^ r * β ^ (1 - r)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_norm
            (mul_nonneg (Real.rpow_nonneg hα.le r) (Real.rpow_nonneg hβ.le (1 - r)))
      _ = α ^ r * β ^ (1 - r) := mul_one _
  · simpa [sub_self, Real.rpow_zero, mul_one, Real.rpow_one] using hf_sum

/-- **Zero-Calculus Talagrand Weight Inequality (`1 + e^{(1-r)²/4} r^{-r} ≤ 4 / (1 + r)`):**
proved for all `r ∈ (0, 1]` purely algebraically from `Real.quadratic_le_exp_of_nonneg`
(`S² - 1 - 2 t S = t^4 / 4 ≥ 0` on `S = 1 + t + t²/2`, `t = -ln r`) and `Real.add_one_le_exp`
(`(1 + u)(1 - u + u²/2)² - (1 - u) = (u^3 / 4)((u - 3/2)² + 7/4) ≥ 0` on `u = (1 - r) / 2`). -/
theorem talagrand_weight_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 + Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r) ≤ 4 / (1 + r) := by
  -- Step 1: Bound `-r * ln r ≤ (1 - r^2) / 2` via `S = 1 + t + t^2 / 2 ≤ e^t = 1 / r`.
  set t : ℝ := -Real.log r
  have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have hexp_t : Real.exp t = 1 / r := by
    dsimp only [t]
    rw [Real.exp_neg, Real.exp_log hr0, one_div]
  set S : ℝ := 1 + t + t ^ 2 / 2
  have hS_pos : 0 < S := by positivity
  have hS_le_inv : S ≤ 1 / r := by
    rw [← hexp_t]
    exact Real.quadratic_le_exp_of_nonneg ht0
  have hr_le_invS : r ≤ 1 / S := by
    have h1 := one_div_le_one_div_of_le hS_pos hS_le_inv
    rwa [one_div_one_div] at h1
  have ht_le_S : t ≤ (S - 1 / S) / 2 := by
    have hid : S ^ 2 - 1 - 2 * t * S = t ^ 4 / 4 := by
      dsimp only [S]; ring
    have hnn : 0 ≤ S ^ 2 - 1 - 2 * t * S := by
      rw [hid]; positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmul : 2 * t * S ≤ (S - 1 / S) * S := by
      have h2 : (S - 1 / S) * S = S ^ 2 - 1 := by field_simp [hS_pos.ne']
      linarith
    exact le_of_mul_le_mul_right (by linarith) hS_pos
  have hneg_rlog : (-r) * Real.log r ≤ (1 - r ^ 2) / 2 := by
    have ht_le_r : t ≤ (1 / r - r) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left ht_le_r hr0.le
    have hrt : r * t = (-r) * Real.log r := by dsimp only [t]; ring
    have hrhs : r * ((1 / r - r) / 2) = (1 - r ^ 2) / 2 := by
      field_simp [hr0.ne']
    linarith
  -- Step 2: Combine exponents `(1 - r)^2 / 4 + (1 - r^2) / 2 = 2 u - u^2` where `u = (1 - r) / 2`.
  set u : ℝ := (1 - r) / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu_half : u < 1 / 2 := by dsimp only [u]; linarith
  have hexp_prod :
      Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r) ≤ Real.exp (2 * u - u ^ 2) := by
    rw [Real.rpow_def_of_pos hr0, mul_comm (Real.log r) (-r), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have halg : (1 - r) ^ 2 / 4 + (1 - r ^ 2) / 2 = 2 * u - u ^ 2 := by
      dsimp only [u]; ring
    linarith
  -- Step 3: Prove `exp(2 u - u^2) ≤ (1 + u) / (1 - u) = (3 - r) / (1 + r)`.
  set P : ℝ := 1 - u + u ^ 2 / 2
  have hP_pos : 0 < P := by dsimp only [P]; nlinarith
  have hP_le_exp : P ≤ Real.exp (-(u - u ^ 2 / 2)) := by
    have h1 := Real.add_one_le_exp (-(u - u ^ 2 / 2))
    dsimp only [P]
    linarith
  have hP2_le_exp : P ^ 2 ≤ Real.exp (-(2 * u - u ^ 2)) := by
    calc P ^ 2 ≤ (Real.exp (-(u - u ^ 2 / 2))) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le_exp 2
      _ = Real.exp (-(u - u ^ 2 / 2)) * Real.exp (-(u - u ^ 2 / 2)) := sq _
      _ = Real.exp (-(2 * u - u ^ 2)) := by rw [← Real.exp_add]; ring_nf
  have frat_le_P2 : (1 - u) / (1 + u) ≤ P ^ 2 := by
    have h1u_pos : 0 < 1 + u := by linarith
    rw [div_le_iff₀ h1u_pos]
    have hid : P ^ 2 * (1 + u) - (1 - u) = u ^ 3 / 4 * ((u - 3 / 2) ^ 2 + 7 / 4) := by
      dsimp only [P]; ring
    have hnn : 0 ≤ P ^ 2 * (1 + u) - (1 - u) := by rw [hid]; positivity
    linarith
  have hexp_ub : Real.exp (2 * u - u ^ 2) ≤ (3 - r) / (1 + r) := by
    have h1 : (1 - u) / (1 + u) ≤ 1 / Real.exp (2 * u - u ^ 2) := by
      have hneg : Real.exp (-(2 * u - u ^ 2)) = 1 / Real.exp (2 * u - u ^ 2) := by
        rw [Real.exp_neg, one_div]
      linarith
    have hrat_pos : 0 < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
    have hinv := one_div_le_one_div_of_le hrat_pos h1
    rw [one_div_one_div, one_div_div] at hinv
    have hrat_eq : (1 + u) / (1 - u) = (3 - r) / (1 + r) := by
      dsimp only [u]
      have h1r_ne : (1 + r : ℝ) ≠ 0 := by linarith
      have h1u_ne : (1 - (1 - r) / 2 : ℝ) ≠ 0 := by linarith
      rw [div_eq_div_iff h1u_ne h1r_ne]
      ring
    linarith
  have hfinal : 1 + (3 - r) / (1 + r) = 4 / (1 + r) := by
    have h1r_ne : (1 + r : ℝ) ≠ 0 := by linarith
    rw [one_add_div h1r_ne]
    congr 1
    ring
  linarith

/-- Prepend a Boolean head bit `b` to an `n`-bit assignment `x` (`Fin.cases b x`). -/
def consAssign {n : ℕ} (b : Bool) (x : Assignment n) : Assignment (n + 1) :=
  Fin.cases b x

/-- Drop coordinate `0` of an `(n + 1)`-bit assignment (`i ↦ z i.succ`). -/
def tailAssign {n : ℕ} (z : Assignment (n + 1)) : Assignment n :=
  fun i => z i.succ

/-- Reconstruct `z : Assignment (n + 1)` from `z 0` and `tailAssign z`. -/
theorem consAssign_head_tail {n : ℕ} (z : Assignment (n + 1)) :
    consAssign (z 0) (tailAssign z) = z := by
  funext j
  refine Fin.cases rfl (fun _ => rfl) j

/-- `tailAssign (consAssign b x) = x`. -/
@[simp] theorem tailAssign_consAssign {n : ℕ} (b : Bool) (x : Assignment n) :
    tailAssign (consAssign b x) = x :=
  rfl

/-- Injectivity of `consAssign b`. -/
theorem consAssign_injective {n : ℕ} (b : Bool) :
    Function.Injective (consAssign (n := n) b) := by
  intro x₁ x₂ h
  simpa using congrArg tailAssign h

/-- Sum over `Assignment (n + 1)` split into `false` and `true` slices on coordinate `0`. -/
theorem sum_assignment_succ {n : ℕ} (φ : Assignment (n + 1) → ℝ) :
    (∑ z : Assignment (n + 1), φ z) =
      (∑ x : Assignment n, φ (consAssign false x)) +
      (∑ x : Assignment n, φ (consAssign true x)) := by
  classical
  let S0 : Finset (Assignment (n + 1)) := Finset.univ.filter fun z => z 0 = false
  let S1 : Finset (Assignment (n + 1)) := Finset.univ.filter fun z => z 0 = true
  have hdisj : Disjoint S0 S1 :=
    Finset.disjoint_filter.mpr fun z _ h0 h1 => by rw [h0] at h1; cases h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext z
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z 0 <;> simp
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · symm
    refine Finset.sum_bij (fun x _ => consAssign false x)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun x₁ _ x₂ _ h => consAssign_injective false h)
      (fun z hz => ⟨tailAssign z, Finset.mem_univ _, ?_⟩)
      (fun _ _ => rfl)
    have hz0 : z 0 = false := (Finset.mem_filter.mp hz).2
    simpa [hz0] using consAssign_head_tail z
  · symm
    refine Finset.sum_bij (fun x _ => consAssign true x)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun x₁ _ x₂ _ h => consAssign_injective true h)
      (fun z hz => ⟨tailAssign z, Finset.mem_univ _, ?_⟩)
      (fun _ _ => rfl)
    have hz0 : z 0 = true := (Finset.mem_filter.mp hz).2
    simpa [hz0] using consAssign_head_tail z

/-- Coordinate-`0` slice `{x ∈ {0, 1}^n : (b, x) ∈ Y}` of `Y ⊆ {0, 1}^{n + 1}`. -/
def sliceAssign {n : ℕ} (Y : Finset (Assignment (n + 1))) (b : Bool) : Finset (Assignment n) :=
  Finset.univ.filter fun x => consAssign b x ∈ Y

/-- Membership in `sliceAssign Y b`. -/
@[simp] theorem mem_sliceAssign {n : ℕ} {Y : Finset (Assignment (n + 1))} {b : Bool}
    {x : Assignment n} :
    x ∈ sliceAssign Y b ↔ consAssign b x ∈ Y := by
  simp [sliceAssign]

/-- Cardinality decomposition `|Y| = |Y_false| + |Y_true|`. -/
theorem card_eq_add_card_sliceAssign {n : ℕ} (Y : Finset (Assignment (n + 1))) :
    Y.card = (sliceAssign Y false).card + (sliceAssign Y true).card := by
  classical
  let Y0 : Finset (Assignment (n + 1)) := Y.filter fun z => z 0 = false
  let Y1 : Finset (Assignment (n + 1)) := Y.filter fun z => z 0 = true
  have hpart : Y0 ∪ Y1 = Y := by
    ext z
    simp only [Y0, Y1, Finset.mem_union, Finset.mem_filter]
    cases z 0 <;> simp
  have hdisj : Disjoint Y0 Y1 :=
    Finset.disjoint_filter.mpr fun z _ h0 h1 => by rw [h0] at h1; cases h1
  conv_lhs => rw [← hpart]
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun z _ => tailAssign z)
      (fun z hz => by
        obtain ⟨hzY, hz0⟩ := Finset.mem_filter.mp hz
        rw [mem_sliceAssign, ← hz0, consAssign_head_tail]
        exact hzY)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        rw [← consAssign_head_tail z₁, ← consAssign_head_tail z₂, h1, h2, h])
      (fun x hx => ⟨consAssign false x,
        Finset.mem_filter.mpr ⟨mem_sliceAssign.mp hx, rfl⟩, rfl⟩)
  · refine Finset.card_bij (fun z _ => tailAssign z)
      (fun z hz => by
        obtain ⟨hzY, hz0⟩ := Finset.mem_filter.mp hz
        rw [mem_sliceAssign, ← hz0, consAssign_head_tail]
        exact hzY)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        rw [← consAssign_head_tail z₁, ← consAssign_head_tail z₂, h1, h2, h])
      (fun x hx => ⟨consAssign true x,
        Finset.mem_filter.mpr ⟨mem_sliceAssign.mp hx, rfl⟩, rfl⟩)

/-- Lifting a convex-hull point `u ∈ conv(Y_b)` to `(bitVal b, u) ∈ conv(Y)`. -/
theorem cons_mem_convHull_of_mem_slice {n : ℕ} {Y : Finset (Assignment (n + 1))} (b : Bool)
    {u : Fin n → ℝ} (hu : u ∈ convHull (sliceAssign Y b)) :
    (Fin.cases (bitVal ℝ b) u : Fin (n + 1) → ℝ) ∈ convHull Y := by
  classical
  obtain ⟨w, hw, rfl⟩ := hu
  let w' : ↥Y → ℝ := fun z =>
    if h : z.1 0 = b ∧ tailAssign z.1 ∈ sliceAssign Y b then
      w ⟨tailAssign z.1, h.2⟩
    else 0
  have hw'_eq : ∀ x : ↥(sliceAssign Y b),
      w' ⟨consAssign b x.1, mem_sliceAssign.mp x.2⟩ = w x := by
    intro x
    have hcond : (consAssign b x.1) 0 = b ∧ tailAssign (consAssign b x.1) ∈ sliceAssign Y b :=
      ⟨rfl, x.2⟩
    dsimp only [w']
    rw [dite_eq_left hcond]
    rfl
  have hw'_zero : ∀ z : ↥Y, z.1 0 ≠ b → w' z = 0 := by
    intro z hne
    dsimp only [w']
    exact dite_eq_right fun h => hne h.1
  have hsum_transfer : ∀ φ : Assignment (n + 1) → ℝ,
      (∑ z : ↥Y, w' z * φ z.1) = ∑ x : ↥(sliceAssign Y b), w x * φ (consAssign b x.1) := by
    intro φ
    symm
    refine Finset.sum_bij_ne_zero
      (fun (x : ↥(sliceAssign Y b)) _ _ => (⟨consAssign b x.1, mem_sliceAssign.mp x.2⟩ : ↥Y))
      (fun _ _ _ => Finset.mem_univ _)
      (fun x₁ _ _ x₂ _ _ h =>
        Subtype.ext (consAssign_injective b (congrArg (fun z : ↥Y => z.1) h)))
      (fun z _ hz => ?_)
      (fun x _ _ => by rw [hw'_eq x])
    have hz0 : z.1 0 = b := by
      by_contra hne
      rw [hw'_zero z hne, zero_mul] at hz
      exact hz rfl
    have htail : tailAssign z.1 ∈ sliceAssign Y b := by
      rw [mem_sliceAssign, ← hz0, consAssign_head_tail]
      exact z.2
    have hzeq : (⟨consAssign b (tailAssign z.1), mem_sliceAssign.mp htail⟩ : ↥Y) = z := by
      ext i
      have := congrFun (consAssign_head_tail z.1) i
      simpa [hz0] using this
    exact ⟨⟨tailAssign z.1, htail⟩, Finset.mem_univ _,
      by
        have hcong := congrArg (fun u : ↥Y => w' u * φ u.1) hzeq
        dsimp only at hcong
        rw [hw'_eq ⟨tailAssign z.1, htail⟩] at hcong
        rwa [hcong],
      hzeq⟩
  have hw'_dist : IsDist w' := by
    refine IsDist.mk (fun z => by
      dsimp only [w']; split_ifs with h <;> [exact hw.nonneg _; exact le_rfl]) ?_
    have h1 := hsum_transfer (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, hw.sum_eq_one]
  refine ⟨w', hw'_dist, ?_⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    unfold barycenter
    rw [hsum_transfer (fun z => bitVal ℝ (z 0))]
    dsimp only [consAssign, Fin.cases_zero]
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  · simp only [Fin.cases_succ]
    unfold barycenter
    rw [hsum_transfer (fun z => bitVal ℝ (z i.succ))]
    rfl

/-- Coordinate-`0` reflection `z ↦ z ⊕ {0}` on `Assignment (n + 1)` preserves the exponential moment
sum `∑_z exp(d_2(z, conv(Y))² / 4)` while swapping `sliceAssign Y false` and `sliceAssign Y true`. -/
theorem talagrand_moment_flipZero_symm {n : ℕ} (Y : Finset (Assignment (n + 1))) :
    let Y' : Finset (Assignment (n + 1)) := Y.image (fun z => flipBlock z {0})
    Y'.card = Y.card ∧
      sliceAssign Y' false = sliceAssign Y true ∧
      sliceAssign Y' true = sliceAssign Y false ∧
      (∑ z : Assignment (n + 1), Real.exp ((dist2Conv z Y') ^ 2 / 4)) =
        ∑ z : Assignment (n + 1), Real.exp ((dist2Conv z Y) ^ 2 / 4) := by
  classical
  let τ : Assignment (n + 1) → Assignment (n + 1) := fun z => flipBlock z {0}
  have hτ_inv : ∀ z, τ (τ z) = z := fun z => flipBlock_self z {0}
  have hτ_inj : Function.Injective τ := Function.LeftInverse.injective hτ_inv
  have hτ_cons : ∀ (b : Bool) (x : Assignment n), τ (consAssign b x) = consAssign (!b) x := by
    intro b x
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [τ, flipBlock, consAssign]
    · have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [τ, flipBlock, consAssign, hne]
  let Y' : Finset (Assignment (n + 1)) := Y.image τ
  have hcard : Y'.card = Y.card := Finset.card_image_of_injective Y hτ_inj
  have hmem_Y' : ∀ z, z ∈ Y' ↔ τ z ∈ Y := by
    intro z
    simp only [Y', Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, hτ_inv]; exact hw,
      fun h => ⟨τ z, h, hτ_inv z⟩⟩
  have hslice_f : sliceAssign Y' false = sliceAssign Y true := by
    ext x; simp [mem_sliceAssign, hmem_Y', hτ_cons]
  have hslice_t : sliceAssign Y' true = sliceAssign Y false := by
    ext x; simp [mem_sliceAssign, hmem_Y', hτ_cons]
  -- Isometric reflection on `ℝ^{n+1}`: `ρ u = (1 - u 0, u 1, ..., u n)`.
  let ρ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun u => Fin.cases (1 - u 0) (fun i => u i.succ)
  have hρ_embed : ∀ z, embedCube (τ z) = ρ (embedCube z) := by
    intro z
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · dsimp only [embedCube, τ, ρ]
      rw [Fin.cases_zero, flipBlock_of_mem (Finset.mem_singleton_self 0)]
      cases z 0 <;> norm_num
    · have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [embedCube, τ, ρ, flipBlock_of_not_mem (Finset.notMem_singleton.mpr hne)]
  have hρ_l2Sq : ∀ u v, l2Sq (ρ u) (ρ v) = l2Sq u v := by
    intro u v
    unfold l2Sq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [ρ, Fin.cases_zero, Fin.cases_succ]
    congr 1
    ring
  have hρ_conv : ∀ {A : Finset (Assignment (n + 1))} {u : Fin (n + 1) → ℝ},
      u ∈ convHull A → ρ u ∈ convHull (A.image τ) := by
    rintro A _ ⟨w, hw, rfl⟩
    let eA : ↥A ≃ ↥(A.image τ) :=
      { toFun := fun a => ⟨τ a.1, Finset.mem_image_of_mem τ a.2⟩
        invFun := fun b => ⟨τ b.1, by
          obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
          rwa [← hab, hτ_inv]⟩
        left_inv := fun a => Subtype.ext (hτ_inv a.1)
        right_inv := fun b => Subtype.ext (hτ_inv b.1) }
    let w' : ↥(A.image τ) → ℝ := fun b => w (eA.symm b)
    have hw' : IsDist w' := by
      refine IsDist.mk (fun b => hw.nonneg _) ?_
      dsimp only [w']
      rw [Fintype.sum_equiv eA.symm _ (fun a => w a) (fun _ => rfl)]
      exact hw.sum_eq_one
    refine ⟨w', hw', ?_⟩
    funext j
    unfold barycenter
    dsimp only [w', ρ]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero]
      have h1 : (∑ b : ↥(A.image τ), w (eA.symm b) * bitVal ℝ (b.1 0)) =
          ∑ a : ↥A, w a * bitVal ℝ ((τ a.1) 0) :=
        Fintype.sum_equiv eA.symm _ _ fun b => by
          have hb : (τ (eA.symm b).1) = b.1 := hτ_inv b.1
          rw [hb]
      rw [h1]
      have h2 : ∀ a : ↥A, bitVal ℝ ((τ a.1) 0) = 1 - bitVal ℝ (a.1 0) := by
        intro a
        have := congrFun (hρ_embed a.1) 0
        simpa [embedCube, ρ] using this
      simp_rw [h2, mul_sub, mul_one, Finset.sum_sub_distrib, hw.sum_eq_one]
    · simp only [Fin.cases_succ]
      exact Fintype.sum_equiv eA.symm _ _ fun b => by
        have hb : (eA.symm b).1 i.succ = b.1 i.succ :=
          flipBlock_of_not_mem (Finset.notMem_singleton.mpr (Fin.succ_ne_zero i))
        rw [hb]
  have hdist_eq : ∀ z : Assignment (n + 1), dist2Conv (τ z) Y' = dist2Conv z Y := by
    intro z
    by_cases hY : Y.Nonempty
    · have hY' : Y'.Nonempty := hY.image τ
      refine le_antisymm ?_ ?_
      · obtain ⟨u, hu_mem, hu_eq, _⟩ := exists_mem_convHull_l2Dist_eq z hY
        have hle := (dist2Conv_sq_le_of_mem_convHull (τ z) (hρ_conv hu_mem)).1
        unfold l2Dist at hle hu_eq
        rw [hρ_embed z, hρ_l2Sq] at hle
        exact le_trans hle (le_of_eq hu_eq)
      · obtain ⟨u', hu'_mem, hu'_eq, _⟩ := exists_mem_convHull_l2Dist_eq (τ z) hY'
        have hY'' : Y'.image τ = Y := by
          ext w
          simp only [Y', Finset.mem_image]
          constructor
          · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩
            rwa [hτ_inv]
          · intro hw
            exact ⟨τ w, ⟨w, hw, rfl⟩, hτ_inv w⟩
        have hmem_Y : ρ u' ∈ convHull Y := hY'' ▸ hρ_conv hu'_mem
        have hle := (dist2Conv_sq_le_of_mem_convHull z hmem_Y).1
        unfold l2Dist at hle hu'_eq
        have hemb : embedCube z = ρ (embedCube (τ z)) := by
          rw [← hτ_inv z, hρ_embed (τ z), hτ_inv]
        rw [hemb, hρ_l2Sq] at hle
        exact le_trans hle (le_of_eq hu'_eq)
    · have hY' : ¬ Y'.Nonempty := fun ⟨_, hw⟩ =>
        hY ⟨(Finset.mem_image.mp hw).choose, (Finset.mem_image.mp hw).choose_spec.1⟩
      unfold dist2Conv
      rw [ite_eq_right hY', ite_eq_right hY]
  refine ⟨hcard, hslice_f, hslice_t, ?_⟩
  let eτ : Assignment (n + 1) ≃ Assignment (n + 1) :=
    { toFun := τ, invFun := τ, left_inv := hτ_inv, right_inv := hτ_inv }
  refine (Fintype.sum_equiv eτ
    (fun z => Real.exp ((dist2Conv z Y) ^ 2 / 4))
    (fun z => Real.exp ((dist2Conv z Y') ^ 2 / 4)) ?_).symm
  intro z
  change Real.exp ((dist2Conv z Y) ^ 2 / 4) = Real.exp ((dist2Conv (τ z) Y') ^ 2 / 4)
  rw [hdist_eq z]

/-- **Talagrand Exponential Moment Inequality on `{0, 1}^n`:**
for every `n : ℕ` and every nonempty `Y ⊆ {0, 1}^n`,
`∑_{x ∈ {0, 1}^n} exp(d_2(x, conv(Y))² / 4) ≤ 4^n / |Y|`. -/
theorem talagrand_exp_moment_bound :
    ∀ (n : ℕ) {Y : Finset (Assignment n)}, Y.Nonempty →
      (∑ x : Assignment n, Real.exp ((dist2Conv x Y) ^ 2 / 4)) ≤ (4 : ℝ) ^ n / (Y.card : ℝ)
  | 0, Y, hY => by
      obtain ⟨y₀, hy₀⟩ := hY
      have huniv : (Finset.univ : Finset (Assignment 0)) = {y₀} := by
        ext x
        rw [Finset.mem_singleton]
        exact (iff_of_true (funext fun i => Fin.elim0 i) (Finset.mem_univ x)).symm
      have hY_eq : Y = {y₀} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun h => h ▸ hy₀⟩
      have hd0 : dist2Conv y₀ Y = 0 := by
        refine le_antisymm ?_ (dist2Conv_nonneg y₀ Y)
        have hle := (dist2Conv_sq_le_of_mem_convHull y₀ (embedCube_mem_convHull hy₀)).1
        have hl20 : l2Dist (embedCube y₀) (embedCube y₀) = 0 := by
          unfold l2Dist l2Sq; simp
        rwa [hl20] at hle
      rw [huniv, Finset.sum_singleton, hd0, hY_eq, Finset.card_singleton]
      norm_num
  | n + 1, Y, hY => by
      -- WLOG helper assuming `(sliceAssign W false).card ≤ (sliceAssign W true).card`.
      have hwlog : ∀ (W : Finset (Assignment (n + 1))), W.Nonempty →
          (sliceAssign W false).card ≤ (sliceAssign W true).card →
          (∑ z : Assignment (n + 1), Real.exp ((dist2Conv z W) ^ 2 / 4)) ≤
            (4 : ℝ) ^ (n + 1) / (W.card : ℝ) := by
        intro W hW hle_cards
        let W0 := sliceAssign W false
        let W1 := sliceAssign W true
        have hW_card : W.card = W0.card + W1.card := card_eq_add_card_sliceAssign W
        have hW1_pos : 0 < W1.card := by
          have hpos : 0 < W.card := Finset.card_pos.mpr hW
          dsimp only [W0, W1] at hW_card ⊢
          omega
        have hW1_ne : W1.Nonempty := Finset.card_pos.mp hW1_pos
        have hW1_real_pos : (0 : ℝ) < (W1.card : ℝ) := Nat.cast_pos.mpr hW1_pos
        have ih1 := talagrand_exp_moment_bound n hW1_ne
        -- Upper-bound the `true` half (`z 0 = true`).
        have htrue_sum : (∑ x : Assignment n,
              Real.exp ((dist2Conv (consAssign true x) W) ^ 2 / 4)) ≤
            (4 : ℝ) ^ n / (W1.card : ℝ) := by
          refine le_trans (Finset.sum_le_sum fun x _ => ?_) ih1
          obtain ⟨u₁, hu₁_mem, hu₁_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hW1_ne
          have hmem : (Fin.cases (bitVal ℝ true) u₁ : Fin (n + 1) → ℝ) ∈ convHull W :=
            cons_mem_convHull_of_mem_slice true hu₁_mem
          have hd_le := (dist2Conv_sq_le_of_mem_convHull (consAssign true x) hmem).2
          have hl2_eq : l2Sq (embedCube (consAssign true x)) (Fin.cases (bitVal ℝ true) u₁) =
              (dist2Conv x W1) ^ 2 := by
            rw [← hu₁_eq, sq_l2Dist]
            unfold l2Sq embedCube consAssign
            rw [Fin.sum_univ_succ]
            simp
          rw [hl2_eq] at hd_le
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hd_le (by norm_num))
        -- Split on whether `W0` is empty or nonempty.
        rcases Nat.eq_zero_or_pos W0.card with hW0_zero | hW0_pos
        · -- Subcase A: `W0 = ∅`, so `W.card = W1.card` and `d_2((0, x), conv(W))² ≤ 1 + d_2(x, conv(W1))²`.
          have hfalse_sum : (∑ x : Assignment n,
                Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4)) ≤
              Real.exp (1 / 4) * ((4 : ℝ) ^ n / (W1.card : ℝ)) := by
            refine le_trans (Finset.sum_le_sum fun x _ =>
              show Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4) ≤
                Real.exp (1 / 4) * Real.exp ((dist2Conv x W1) ^ 2 / 4) from ?_) ?_
            · obtain ⟨u₁, hu₁_mem, hu₁_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hW1_ne
              have hmem : (Fin.cases (bitVal ℝ true) u₁ : Fin (n + 1) → ℝ) ∈ convHull W :=
                cons_mem_convHull_of_mem_slice true hu₁_mem
              have hd_le := (dist2Conv_sq_le_of_mem_convHull (consAssign false x) hmem).2
              have hl2_eq : l2Sq (embedCube (consAssign false x)) (Fin.cases (bitVal ℝ true) u₁) =
                  1 + (dist2Conv x W1) ^ 2 := by
                rw [← hu₁_eq, sq_l2Dist]
                unfold l2Sq embedCube consAssign
                rw [Fin.sum_univ_succ]
                simp
              rw [hl2_eq] at hd_le
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              linarith
            · rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left ih1 (Real.exp_nonneg _)
          have hexp_quarter : 1 + Real.exp (1 / 4) ≤ 4 := by
            have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
            have h2 : (3 / 4 : ℝ) ≤ 1 / Real.exp (1 / 4) := by
              rw [Real.exp_neg, ← one_div] at h1
              linarith
            have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) h2
            rw [one_div_one_div] at h3
            linarith
          have hW_eq_W1 : (W.card : ℝ) = (W1.card : ℝ) := by
            have : W.card = W1.card := by omega
            exact_mod_cast this
          rw [sum_assignment_succ, hW_eq_W1, pow_succ]
          calc (∑ x : Assignment n, Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4)) +
                (∑ x : Assignment n, Real.exp ((dist2Conv (consAssign true x) W) ^ 2 / 4))
              ≤ Real.exp (1 / 4) * ((4 : ℝ) ^ n / (W1.card : ℝ)) +
                  (4 : ℝ) ^ n / (W1.card : ℝ) := add_le_add hfalse_sum htrue_sum
            _ = (1 + Real.exp (1 / 4)) * ((4 : ℝ) ^ n / (W1.card : ℝ)) := by ring
            _ ≤ 4 * ((4 : ℝ) ^ n / (W1.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hexp_quarter (by positivity)
            _ = (4 : ℝ) ^ n * 4 / (W1.card : ℝ) := by ring
        · -- Subcase B: `0 < W0.card ≤ W1.card`; set `r = W0.card / W1.card ∈ (0, 1]` and `θ = 1 - r`.
          have hW0_ne : W0.Nonempty := Finset.card_pos.mp hW0_pos
          have hW0_real_pos : (0 : ℝ) < (W0.card : ℝ) := Nat.cast_pos.mpr hW0_pos
          have ih0 := talagrand_exp_moment_bound n hW0_ne
          set r : ℝ := (W0.card : ℝ) / (W1.card : ℝ)
          have hr0 : 0 < r := div_pos hW0_real_pos hW1_real_pos
          have hr1 : r ≤ 1 := (div_le_one hW1_real_pos).mpr (Nat.cast_le.mpr hle_cards)
          set θ : ℝ := 1 - r
          have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
          -- Pointwise convex-combination bound at `(false, x)` with weight `θ = 1 - r`.
          have hfalse_pt : ∀ x : Assignment n,
              Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4) ≤
                Real.exp (θ ^ 2 / 4) *
                  ((Real.exp ((dist2Conv x W0) ^ 2 / 4)) ^ r *
                    (Real.exp ((dist2Conv x W1) ^ 2 / 4)) ^ (1 - r)) := by
            intro x
            obtain ⟨u₀, hu₀_mem, hu₀_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hW0_ne
            obtain ⟨u₁, hu₁_mem, hu₁_eq, _⟩ := exists_mem_convHull_l2Dist_eq x hW1_ne
            let U₀ : Fin (n + 1) → ℝ := Fin.cases (bitVal ℝ false) u₀
            let U₁ : Fin (n + 1) → ℝ := Fin.cases (bitVal ℝ true) u₁
            have hU_mem : (r • U₀ + θ • U₁) ∈ convHull W :=
              convex_convHull W (cons_mem_convHull_of_mem_slice false hu₀_mem)
                (cons_mem_convHull_of_mem_slice true hu₁_mem) hr0.le hθ0 (by dsimp [θ]; ring)
            have hd_le := (dist2Conv_sq_le_of_mem_convHull (consAssign false x) hU_mem).2
            have hl2_conv : l2Sq (embedCube (consAssign false x)) (r • U₀ + θ • U₁) ≤
                θ ^ 2 + r * (dist2Conv x W0) ^ 2 + θ * (dist2Conv x W1) ^ 2 := by
              have h0_sq : l2Sq (embedCube x) u₀ = (dist2Conv x W0) ^ 2 := by
                rw [← hu₀_eq, sq_l2Dist]
              have h1_sq : l2Sq (embedCube x) u₁ = (dist2Conv x W1) ^ 2 := by
                rw [← hu₁_eq, sq_l2Dist]
              rw [← h0_sq, ← h1_sq]
              unfold l2Sq
              rw [Fin.sum_univ_succ]
              have hhead : (embedCube (consAssign false x) 0 - (r • U₀ + θ • U₁) 0) ^ 2 = θ ^ 2 := by
                simp [embedCube, consAssign, U₀, U₁]
              rw [hhead, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
              refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
              simp only [embedCube, consAssign, Fin.cases_succ, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, U₀, U₁]
              set a : ℝ := bitVal ℝ (x i) - u₀ i
              set b : ℝ := bitVal ℝ (x i) - u₁ i
              have hquad : (r * a ^ 2 + θ * b ^ 2) - (bitVal ℝ (x i) - (r * u₀ i + θ * u₁ i)) ^ 2 =
                  r * θ * (a - b) ^ 2 := by
                have hrθ : r + θ = 1 := by dsimp [θ]; ring
                calc (r * a ^ 2 + θ * b ^ 2) - (bitVal ℝ (x i) - (r * u₀ i + θ * u₁ i)) ^ 2
                    = (r + θ) * (r * a ^ 2 + θ * b ^ 2) - (r * a + θ * b) ^ 2 := by
                      have hlin : bitVal ℝ (x i) - (r * u₀ i + θ * u₁ i) = r * a + θ * b := by
                        calc bitVal ℝ (x i) - (r * u₀ i + θ * u₁ i)
                            = (r + θ) * bitVal ℝ (x i) - (r * u₀ i + θ * u₁ i) := by
                              rw [hrθ, one_mul]
                          _ = r * a + θ * b := by dsimp [a, b]; ring
                      rw [hrθ, one_mul, hlin]
                  _ = r * θ * (a - b) ^ 2 := by ring
              have hnn : 0 ≤ r * θ * (a - b) ^ 2 := by positivity
              linarith
            have htot := le_trans hd_le hl2_conv
            have hrpow_eq :
                Real.exp (θ ^ 2 / 4) *
                  ((Real.exp ((dist2Conv x W0) ^ 2 / 4)) ^ r *
                    (Real.exp ((dist2Conv x W1) ^ 2 / 4)) ^ (1 - r)) =
                  Real.exp ((θ ^ 2 + r * (dist2Conv x W0) ^ 2 + θ * (dist2Conv x W1) ^ 2) / 4) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
                Real.log_exp, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
              congr 1
              dsimp only [θ]
              ring
            rw [hrpow_eq]
            exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right htot (by norm_num))
          -- Sum over `x : Assignment n` and apply `sum_rpow_mul_le` + `talagrand_weight_ineq`!
          have hfalse_sum : (∑ x : Assignment n,
                Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4)) ≤
              Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r) * ((4 : ℝ) ^ n / (W1.card : ℝ)) := by
            have h1 : (∑ x : Assignment n,
                  Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4)) ≤
                Real.exp (θ ^ 2 / 4) *
                  ∑ x : Assignment n,
                    (Real.exp ((dist2Conv x W0) ^ 2 / 4)) ^ r *
                      (Real.exp ((dist2Conv x W1) ^ 2 / 4)) ^ (1 - r) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun x _ => hfalse_pt x
            have h2 := sum_rpow_mul_le
              (fun x => Real.exp_pos ((dist2Conv x W0) ^ 2 / 4))
              (fun x => Real.exp_pos ((dist2Conv x W1) ^ 2 / 4))
              (div_pos (pow_pos (by norm_num) n) hW0_real_pos)
              (div_pos (pow_pos (by norm_num) n) hW1_real_pos)
              ih0 ih1 hr0 hr1
            have hpow_alg : ((4 : ℝ) ^ n / (W0.card : ℝ)) ^ r *
                ((4 : ℝ) ^ n / (W1.card : ℝ)) ^ (1 - r) =
                r ^ (-r) * ((4 : ℝ) ^ n / (W1.card : ℝ)) := by
              have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
              have hW0_eq : (W0.card : ℝ) = r * (W1.card : ℝ) := by
                dsimp only [r]; field_simp [hW1_real_pos.ne']
              have hfrac : (4 : ℝ) ^ n / (W0.card : ℝ) =
                  ((4 : ℝ) ^ n / (W1.card : ℝ)) * (1 / r) := by
                rw [hW0_eq]; field_simp [hW1_real_pos.ne', hr0.ne']
              rw [hfrac, Real.mul_rpow (div_pos h4_pos hW1_real_pos).le (one_div_nonneg.mpr hr0.le),
                mul_comm (((4 : ℝ) ^ n / (W1.card : ℝ)) ^ r) ((1 / r) ^ r),
                mul_assoc, ← Real.rpow_add (div_pos h4_pos hW1_real_pos)]
              have hexp1 : r + (1 - r) = 1 := by ring
              have hinv_r : (1 / r) ^ r = r ^ (-r) := by
                rw [one_div, ← Real.rpow_neg_one r, ← Real.rpow_mul hr0.le]
                norm_num
              rw [hexp1, Real.rpow_one, hinv_r]
            calc (∑ x : Assignment n,
                  Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4))
                ≤ Real.exp (θ ^ 2 / 4) *
                    (((4 : ℝ) ^ n / (W0.card : ℝ)) ^ r *
                      ((4 : ℝ) ^ n / (W1.card : ℝ)) ^ (1 - r)) :=
                  le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
              _ = Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r) * ((4 : ℝ) ^ n / (W1.card : ℝ)) := by
                  rw [hpow_alg]; dsimp only [θ]; ring
          have hwt := talagrand_weight_ineq hr0 hr1
          have hW_real : (W.card : ℝ) = (1 + r) * (W1.card : ℝ) := by
            have hcast : (W.card : ℝ) = (W0.card : ℝ) + (W1.card : ℝ) := by
              exact_mod_cast hW_card
            rw [hcast]
            dsimp only [r]
            field_simp [hW1_real_pos.ne']
            ring
          rw [sum_assignment_succ, hW_real, pow_succ]
          calc (∑ x : Assignment n, Real.exp ((dist2Conv (consAssign false x) W) ^ 2 / 4)) +
                (∑ x : Assignment n, Real.exp ((dist2Conv (consAssign true x) W) ^ 2 / 4))
              ≤ Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r) * ((4 : ℝ) ^ n / (W1.card : ℝ)) +
                  (4 : ℝ) ^ n / (W1.card : ℝ) := add_le_add hfalse_sum htrue_sum
            _ = (1 + Real.exp ((1 - r) ^ 2 / 4) * r ^ (-r)) *
                  ((4 : ℝ) ^ n / (W1.card : ℝ)) := by ring
            _ ≤ (4 / (1 + r)) * ((4 : ℝ) ^ n / (W1.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hwt (by positivity)
            _ = (4 : ℝ) ^ n * 4 / ((1 + r) * (W1.card : ℝ)) := by
                field_simp [hW1_real_pos.ne', show (1 + r : ℝ) ≠ 0 by linarith]
      -- Discharge WLOG by coordinate-0 reflection if `|Y_true| < |Y_false|`.
      by_cases hle : (sliceAssign Y false).card ≤ (sliceAssign Y true).card
      · exact hwlog Y hY hle
      · obtain ⟨hcard, hsf, hst, hsum_eq⟩ := talagrand_moment_flipZero_symm Y
        let Y' := Y.image (fun z => flipBlock z {0})
        have hY'_ne : Y'.Nonempty := hY.image _
        have hle' : (sliceAssign Y' false).card ≤ (sliceAssign Y' true).card := by
          rw [hsf, hst]; omega
        have hres := hwlog Y' hY'_ne hle'
        rwa [hcard, hsum_eq] at hres

/-- **Theorem 31 (Talagrand's Convex-Distance Inequality on `{0, 1}^n`, Lovett–Zhang Section 4):**
for any `X, Y ⊆ {0, 1}^n` and any `λ ≥ 0`, if `d_2(x, conv(Y)) ≥ λ` for all `x ∈ X`, then
`(|X| · |Y|) / 2^{2n} ≤ exp(-λ² / 4)`. -/
theorem theorem31_talagrand_convex_distance {n : ℕ} (X Y : Finset (Assignment n)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hsep : ∀ x ∈ X, lam ≤ dist2Conv x Y) :
    ((X.card : ℝ) * (Y.card : ℝ)) / (2 : ℝ) ^ (2 * n) ≤ Real.exp (-(lam ^ 2 / 4)) := by
  by_cases hY : Y.Nonempty
  · have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
    have hmom := talagrand_exp_moment_bound n hY
    have hX_sum : (X.card : ℝ) * Real.exp (lam ^ 2 / 4) ≤ (4 : ℝ) ^ n / (Y.card : ℝ) := by
      calc (X.card : ℝ) * Real.exp (lam ^ 2 / 4)
          = ∑ _x ∈ X, Real.exp (lam ^ 2 / 4) := by simp
        _ ≤ ∑ x ∈ X, Real.exp ((dist2Conv x Y) ^ 2 / 4) := by
            refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact pow_le_pow_left₀ hlam0 (hsep x hx) 2
        _ ≤ ∑ x : Assignment n, Real.exp ((dist2Conv x Y) ^ 2 / 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
              fun _ _ _ => Real.exp_nonneg _
        _ ≤ (4 : ℝ) ^ n / (Y.card : ℝ) := hmom
    have h4_eq : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    rw [h4_eq, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) n)]
    rw [le_div_iff₀ hY_pos] at hX_sum
    have hmul := mul_le_mul_of_nonneg_right hX_sum (Real.exp_nonneg (-(lam ^ 2 / 4)))
    have hexp_cancel : Real.exp (lam ^ 2 / 4) * Real.exp (-(lam ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (X.card : ℝ) * (Y.card : ℝ)
        = ((X.card : ℝ) * Real.exp (lam ^ 2 / 4) * (Y.card : ℝ)) *
            Real.exp (-(lam ^ 2 / 4)) := by
          have : (X.card : ℝ) * Real.exp (lam ^ 2 / 4) * (Y.card : ℝ) *
              Real.exp (-(lam ^ 2 / 4)) =
              (X.card : ℝ) * (Y.card : ℝ) *
                (Real.exp (lam ^ 2 / 4) * Real.exp (-(lam ^ 2 / 4))) := by ring
          rw [this, hexp_cancel, mul_one]
      _ ≤ (4 : ℝ) ^ n * Real.exp (-(lam ^ 2 / 4)) := hmul
      _ = Real.exp (-(lam ^ 2 / 4)) * (4 : ℝ) ^ n := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hY
    subst hY
    simp [Real.exp_nonneg]

end TalagrandInequality

/-! ## Section 4: Claim 30, Theorem 27, & Corollary 4 (Many Small Sensitive Blocks) -/

section SmallSensitiveBlockTheorems

variable {n : ℕ}

/-- Uniform expectation `E_{x ∈ {0, 1}^n}[f(x)]` on the Boolean cube. -/
noncomputable def cubeMean (f : Assignment n → ℝ) : ℝ :=
  (∑ x : Assignment n, f x) / (2 : ℝ) ^ n

/-- Uniform variance `Var_{x ∈ {0, 1}^n}[f(x)] = E[(f(x) - E[f])²]` on the Boolean cube. -/
noncomputable def cubeVar (f : Assignment n → ℝ) : ℝ :=
  (∑ x : Assignment n, (f x - cubeMean f) ^ 2) / (2 : ℝ) ^ n

/-- Cardinality of `Assignment n` as a real number is `2^n`. -/
theorem card_assignment_real (n : ℕ) :
    ((Finset.univ : Finset (Assignment n)).card : ℝ) = (2 : ℝ) ^ n := by
  simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

/-- For a `[0, 1]`-bounded function, `0 ≤ cubeMean f ≤ 1` and `0 ≤ cubeVar f ≤ 1`. -/
theorem cubeMean_and_cubeVar_bounds {f : Assignment n → ℝ} (hf : IsUnitBounded f) :
    (0 ≤ cubeMean f ∧ cubeMean f ≤ 1) ∧ (0 ≤ cubeVar f ∧ cubeVar f ≤ 1) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hm0 : 0 ≤ cubeMean f :=
    div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) h2_pos.le
  have hm1 : cubeMean f ≤ 1 := by
    unfold cubeMean
    rw [div_le_one h2_pos]
    calc (∑ x : Assignment n, f x) ≤ ∑ _x : Assignment n, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hf x).2
      _ = (2 : ℝ) ^ n := by simp
  have hv0 : 0 ≤ cubeVar f :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2_pos.le
  have hv1 : cubeVar f ≤ 1 := by
    unfold cubeVar
    rw [div_le_one h2_pos]
    calc (∑ x : Assignment n, (f x - cubeMean f) ^ 2)
        ≤ ∑ _x : Assignment n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hx := hf x
          have habs : |f x - cubeMean f| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc (f x - cubeMean f) ^ 2 = |f x - cubeMean f| ^ 2 := (sq_abs _).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 1 := one_pow 2
      _ = (2 : ℝ) ^ n := by simp
  exact ⟨⟨hm0, hm1⟩, ⟨hv0, hv1⟩⟩

/-- **Claim 30 (Lovett–Zhang Section 4):** if `f : {0, 1}^n → [0, 1]` satisfies
`Pr_{x ∈ {0, 1}^n}[f(x) ≥ E[f] + a] ≤ b` for some `a ≥ 0` and `b ≥ 0`, then
`Var[f] ≤ 2 (a + b)`. -/
theorem claim30_cubeVar_le_two_add {f : Assignment n → ℝ} (hf : IsUnitBounded f)
    {a b : ℝ} (ha : 0 ≤ a)
    (htail : (((Finset.univ.filter fun x : Assignment n => cubeMean f + a ≤ f x).card : ℝ) /
      (2 : ℝ) ^ n) ≤ b) :
    cubeVar f ≤ 2 * (a + b) := by
  classical
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  obtain ⟨⟨hm0, hm1⟩, _⟩ := cubeMean_and_cubeVar_bounds hf
  let Y : Assignment n → ℝ := fun x => f x - cubeMean f
  have hY_sum_zero : ∑ x : Assignment n, Y x = 0 := by
    dsimp only [Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_assignment_real]
    unfold cubeMean
    rw [mul_div_cancel₀ _ h2_pos.ne', sub_self]
  -- Decompose `Y x = max (Y x) 0 - max (-Y x) 0` and `|Y x| = max (Y x) 0 + max (-Y x) 0`.
  have hpos_eq_neg :
      (∑ x : Assignment n, max (Y x) 0) = ∑ x : Assignment n, max (-Y x) 0 := by
    have hdiff : ∀ x : Assignment n, Y x = max (Y x) 0 - max (-Y x) 0 := by
      intro x
      by_cases hx : 0 ≤ Y x
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith)]; ring
    have h0 : ∑ x : Assignment n, (max (Y x) 0 - max (-Y x) 0) = 0 := by
      rw [← Finset.sum_congr rfl fun x _ => hdiff x]
      exact hY_sum_zero
    rw [Finset.sum_sub_distrib] at h0
    linarith
  let S : Finset (Assignment n) := Finset.univ.filter fun x => cubeMean f + a ≤ f x
  have hS_card : (S.card : ℝ) ≤ b * (2 : ℝ) ^ n := (div_le_iff₀ h2_pos).mp htail
  have hpos_ub : (∑ x : Assignment n, max (Y x) 0) ≤ (a + b) * (2 : ℝ) ^ n := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => cubeMean f + a ≤ f x)]
    have h1 : (∑ x ∈ S, max (Y x) 0) ≤ (S.card : ℝ) := by
      calc (∑ x ∈ S, max (Y x) 0) ≤ ∑ _x ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => max_le ?_ zero_le_one
            dsimp only [Y]; linarith [(hf x).2]
        _ = (S.card : ℝ) := by simp
    have h2 : (∑ x ∈ Finset.univ.filter (fun x => ¬ (cubeMean f + a ≤ f x)), max (Y x) 0) ≤
        a * (2 : ℝ) ^ n := by
      calc (∑ x ∈ Finset.univ.filter (fun x => ¬ (cubeMean f + a ≤ f x)), max (Y x) 0)
          ≤ ∑ _x ∈ Finset.univ.filter (fun x => ¬ (cubeMean f + a ≤ f x)), a := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt : f x < cubeMean f + a := lt_of_not_ge (Finset.mem_filter.mp hx).2
            exact max_le (by dsimp only [Y]; linarith) ha
        _ ≤ ∑ _x : Assignment n, a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ha
        _ = a * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul, card_assignment_real, mul_comm]
    dsimp only [S] at h1 hS_card
    linarith
  have hvar_le : ∑ x : Assignment n, (Y x) ^ 2 ≤ 2 * (∑ x : Assignment n, max (Y x) 0) := by
    have hpt : ∀ x : Assignment n, (Y x) ^ 2 ≤ max (Y x) 0 + max (-Y x) 0 := by
      intro x
      have hx := hf x
      have habs1 : |Y x| ≤ 1 := abs_le.mpr ⟨by dsimp [Y]; linarith, by dsimp [Y]; linarith⟩
      have hsq : (Y x) ^ 2 ≤ |Y x| := by
        calc (Y x) ^ 2 = |Y x| * |Y x| := by rw [← sq, sq_abs]
          _ ≤ 1 * |Y x| := mul_le_mul_of_nonneg_right habs1 (abs_nonneg _)
          _ = |Y x| := one_mul _
      have habs_eq : |Y x| = max (Y x) 0 + max (-Y x) 0 := by
        by_cases h0 : 0 ≤ Y x
        · rw [abs_of_nonneg h0, max_eq_left h0, max_eq_right (by linarith), add_zero]
        · rw [abs_of_neg (lt_of_not_ge h0), max_eq_right (le_of_not_ge h0),
            max_eq_left (by linarith), zero_add]
      linarith
    calc ∑ x : Assignment n, (Y x) ^ 2
        ≤ ∑ x : Assignment n, (max (Y x) 0 + max (-Y x) 0) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : Assignment n, max (Y x) 0) + (∑ x : Assignment n, max (-Y x) 0) :=
          Finset.sum_add_distrib
      _ = 2 * (∑ x : Assignment n, max (Y x) 0) := by rw [← hpos_eq_neg]; ring
  unfold cubeVar
  rw [div_le_iff₀ h2_pos]
  dsimp only [Y] at hvar_le hpos_ub
  linarith

/-- Lower-tail corollary of Claim 30 (applied to `1 - f` at `a = 0`):
`Var[f] ≤ 2 · Pr_{x ∈ {0, 1}^n}[f(x) ≤ E[f]]`. -/
theorem cubeVar_le_two_prob_le_mean {f : Assignment n → ℝ} (hf : IsUnitBounded f) :
    cubeVar f ≤
      2 * (((Finset.univ.filter fun x : Assignment n => f x ≤ cubeMean f).card : ℝ) /
        (2 : ℝ) ^ n) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  let g : Assignment n → ℝ := fun x => 1 - f x
  have hg_mean : cubeMean g = 1 - cubeMean f := by
    unfold cubeMean
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_assignment_real, mul_one,
      sub_div, div_self h2_pos.ne']
  have hg_var : cubeVar g = cubeVar f := by
    unfold cubeVar
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg_mean]
    dsimp only [g]
    ring
  have hflt : (Finset.univ.filter fun x : Assignment n => cubeMean g + 0 ≤ g x) =
      Finset.univ.filter fun x : Assignment n => f x ≤ cubeMean f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg_mean, g, add_zero]
    constructor <;> intro h <;> linarith
  have hc30 := claim30_cubeVar_le_two_add hf.one_sub (a := 0)
    (b := ((Finset.univ.filter fun x : Assignment n => f x ≤ cubeMean f).card : ℝ) / (2 : ℝ) ^ n)
    le_rfl (by rw [hflt])
  rw [hg_var, zero_add] at hc30
  exact hc30

/-- **Theorem 27 (Many Small Sensitive Blocks from Small Fractional Certificates,
Lovett–Zhang Section 4):**
let `f : {0, 1}^n → [0, 1]` and `ε > 0`, and assume `Var[f] ≥ 9ε`. Then for every radius `r : ℕ`
with `8 · FC_ε(f)² · ln(1 / ε) ≤ r`, at least an `ε`-fraction of inputs `x ∈ {0, 1}^n` are
`(r, ε)`-sensitive (`ε · 2^n ≤ |smallSensPoints f r ε|`). -/
theorem theorem27_small_sensitive_blocks_of_fcEps {f : Assignment n → ℝ} (hf : IsUnitBounded f)
    {ε : ℝ} (hε : 0 < ε) (hvar : 9 * ε ≤ cubeVar f) {r : ℕ}
    (hr : 8 * (fcEps f ε) ^ 2 * Real.log (1 / ε) ≤ (r : ℝ)) :
    ε * (2 : ℝ) ^ n ≤ ((smallSensPoints f r ε).card : ℝ) := by
  classical
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  -- `9ε ≤ cubeVar f ≤ 1` forces `ε < 1`.
  have hε_lt1 : ε < 1 := by
    have hv1 := (cubeMean_and_cubeVar_bounds hf).2.2
    linarith
  set t : ℝ := cubeMean f
  let X : Finset (Assignment n) := Finset.univ.filter fun x => f x ≤ t
  let Y : Finset (Assignment n) := Finset.univ.filter fun y => t + ε ≤ f y
  let Z : Finset (Assignment n) := Finset.univ.filter fun z => t + 2 * ε ≤ f z
  let W : Finset (Assignment n) :=
    Finset.univ.filter fun w => t + 2 * ε ≤ f w ∧ IsSmallBlockInsensitive f r ε w
  -- Step 1: Lower-bound `|X| ≥ 2ε · 2^n` and `|Z| ≥ 2ε · 2^n` via Claim 30.
  have hX_lb : 2 * ε * (2 : ℝ) ^ n ≤ (X.card : ℝ) := by
    have h1 := cubeVar_le_two_prob_le_mean hf
    have h2 : 9 * ε ≤ 2 * ((X.card : ℝ) / (2 : ℝ) ^ n) := le_trans hvar h1
    have h3 : 2 * ε ≤ (X.card : ℝ) / (2 : ℝ) ^ n := by linarith
    exact (le_div_iff₀ h2_pos).mp h3
  have hZ_lb : 2 * ε * (2 : ℝ) ^ n ≤ (Z.card : ℝ) := by
    have h1 := claim30_cubeVar_le_two_add hf (a := 2 * ε)
      (b := (Z.card : ℝ) / (2 : ℝ) ^ n) (by linarith) le_rfl
    have h2 : 9 * ε ≤ 2 * (2 * ε + (Z.card : ℝ) / (2 : ℝ) ^ n) := le_trans hvar h1
    have h3 : 2 * ε ≤ (Z.card : ℝ) / (2 : ℝ) ^ n := by linarith
    exact (le_div_iff₀ h2_pos).mp h3
  -- Step 2: Upper-bound `|W| ≤ ε · 2^n` via Lemmas 28–29 and Talagrand (Theorem 31).
  have hW_ub : (W.card : ℝ) ≤ ε * (2 : ℝ) ^ n := by
    by_cases hW_ne : W.Nonempty
    · have hX_pos : 0 < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hX_lb
      have hZ_sub_Y : Z ⊆ Y := fun z hz => by
        have hfz := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by linarith⟩
      have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (Z.card : ℝ) := lt_of_lt_of_le (by positivity) hZ_lb
        exact_mod_cast this)
      have hY_ne : Y.Nonempty := hZ_ne.mono hZ_sub_Y
      set k : ℝ := fcEps f ε
      -- Since `X` and `Y` are nonempty, `k = fcEps f ε > 0`.
      have hX_ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX_pos)
      obtain ⟨x₀, hx₀⟩ := hX_ne
      have hk_pos : 0 < k := by
        have hYx₀ : ∀ y ∈ Y, ε ≤ |f x₀ - f y| := fun y hy => by
          have hfx₀ := (Finset.mem_filter.mp hx₀).2
          have hfy := (Finset.mem_filter.mp hy).2
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        obtain ⟨hpos_at, _, _⟩ := lemma28_distInfConv_ge_inv_fcEps f x₀ hε hYx₀ hY_ne
        exact lt_of_lt_of_le hpos_at (fcEpsAt_le_fcEps f x₀ ε)
      -- For every `x ∈ X`, `√r / k ≤ dist2Conv x W` by Lemma 28 + Lemma 29.
      have hsep : ∀ x ∈ X, Real.sqrt (r : ℝ) / k ≤ dist2Conv x W := by
        intro x hx
        have hfx : f x ≤ t := (Finset.mem_filter.mp hx).2
        have hYx : ∀ y ∈ Y, ε ≤ |f x - f y| := fun y hy => by
          have hfy := (Finset.mem_filter.mp hy).2
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have h28 : 1 / k ≤ distInfConv x Y := by
          obtain ⟨_, h1, h2⟩ := lemma28_distInfConv_ge_inv_fcEps f x hε hYx hY_ne
          exact le_trans h1 h2
        have h29 : distInfConv x Y * Real.sqrt (r : ℝ) ≤ dist2Conv x W :=
          (lemma29_dist2Conv_ge_distInfConv_mul_sqrt f x hfx hε r
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
            (fun w hw => (Finset.mem_filter.mp hw).2) hW_ne).2
        calc Real.sqrt (r : ℝ) / k = (1 / k) * Real.sqrt (r : ℝ) := by ring
          _ ≤ distInfConv x Y * Real.sqrt (r : ℝ) :=
              mul_le_mul_of_nonneg_right h28 (Real.sqrt_nonneg _)
          _ ≤ dist2Conv x W := h29
      -- Apply Talagrand (Theorem 31) with `λ = √r / k`.
      have htal := theorem31_talagrand_convex_distance X W
        (div_nonneg (Real.sqrt_nonneg _) hk_pos.le) hsep
      have hexp_le_eps2 : Real.exp (-((Real.sqrt (r : ℝ) / k) ^ 2 / 4)) ≤ ε ^ 2 := by
        have hsq : (Real.sqrt (r : ℝ) / k) ^ 2 / 4 = (r : ℝ) / (4 * k ^ 2) := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r), div_div]
          ring
        rw [hsq]
        have hk2_pos : 0 < 4 * k ^ 2 := by positivity
        have hratio : 2 * Real.log (1 / ε) ≤ (r : ℝ) / (4 * k ^ 2) := by
          rw [le_div_iff₀ hk2_pos]
          linarith
        have heps2 : ε ^ 2 = Real.exp (-(2 * Real.log (1 / ε))) := by
          rw [one_div, Real.log_inv, mul_neg, neg_neg,
            show (2 : ℝ) * Real.log ε = Real.log (ε ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos hε 2)]
        rw [heps2]
        exact Real.exp_le_exp.mpr (neg_le_neg hratio)
      have hprod_le : ((X.card : ℝ) / (2 : ℝ) ^ n) * ((W.card : ℝ) / (2 : ℝ) ^ n) ≤ ε ^ 2 := by
        have hrew : ((X.card : ℝ) / (2 : ℝ) ^ n) * ((W.card : ℝ) / (2 : ℝ) ^ n) =
            ((X.card : ℝ) * (W.card : ℝ)) / (2 : ℝ) ^ (2 * n) := by
          rw [div_mul_div_comm, two_mul, pow_add]
        rw [hrew]
        exact le_trans htal hexp_le_eps2
      have hX_frac : 2 * ε ≤ (X.card : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ h2_pos).mpr hX_lb
      have hW_frac : (W.card : ℝ) / (2 : ℝ) ^ n ≤ ε := by
        have hmul : (2 * ε) * ((W.card : ℝ) / (2 : ℝ) ^ n) ≤ ε ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right hX_frac (by positivity)) hprod_le
        have hhalf : (W.card : ℝ) / (2 : ℝ) ^ n ≤ ε / 2 := by
          have h1 : ((W.card : ℝ) / (2 : ℝ) ^ n) * (2 * ε) ≤ (ε / 2) * (2 * ε) := by
            linarith
          exact le_of_mul_le_mul_right h1 (by positivity : 0 < 2 * ε)
        linarith
      exact (div_le_iff₀ h2_pos).mp hW_frac
    · rw [Finset.not_nonempty_iff_eq_empty] at hW_ne
      rw [hW_ne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Step 3: Every `z ∈ Z \ W` is `(r, ε)`-sensitive, and `|Z \ W| ≥ |Z| - |W| ≥ ε · 2^n`.
  have hZW_sub : Z \ W ⊆ smallSensPoints f r ε := by
    intro z hz
    obtain ⟨hzZ, hzW⟩ := Finset.mem_sdiff.mp hz
    have hfz : t + 2 * ε ≤ f z := (Finset.mem_filter.mp hzZ).2
    rw [mem_smallSensPoints]
    by_contra hnot_sens
    exact hzW (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hfz, hnot_sens⟩)
  have hW_sub_Z : W ⊆ Z := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
  have hcard_sdiff : (Z.card : ℝ) - (W.card : ℝ) ≤ ((Z \ W).card : ℝ) := by
    have heq := Finset.card_sdiff_add_card_eq_card hW_sub_Z
    have hcast : (((Z \ W).card + W.card : ℕ) : ℝ) = (Z.card : ℝ) := by exact_mod_cast heq
    push_cast at hcast
    linarith
  have hle_sens : ((Z \ W).card : ℝ) ≤ ((smallSensPoints f r ε).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hZW_sub)
  linarith

/-- **Corollary 4 (Many Small Sensitive Blocks in Bounded Low-Degree Polynomials,
Lovett–Zhang Section 1.1):**
for every `[0, 1]`-bounded function `f : {0, 1}^n → [0, 1]` computed by a degree-`≤ d` real
polynomial, every `ε > 0` with `Var[f] ≥ 9ε`, and every integer radius `r` satisfying
`8 · (1679616 · d^8 · max(log_2 n, 1)^{16} / ε^4)² · ln(1 / ε) ≤ r`
(`r = O(d^{16} · max(log_2 n, 1)^{32} · ln(1 / ε) / ε^8)`),
at least an `ε`-fraction of inputs `x ∈ {0, 1}^n` have an `ε`-sensitive block `B ⊆ [n]` of size
`|B| ≤ r` (`ε · 2^n ≤ |smallSensPoints f r ε|`). -/
theorem corollary4_low_deg_bounded_poly_small_sensitive_block {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) {ε : ℝ} (hε : 0 < ε)
    (hvar : 9 * ε ≤ cubeVar f) {r : ℕ}
    (hr : 8 * (1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4) ^ 2 *
      Real.log (1 / ε) ≤ (r : ℝ)) :
    ε * (2 : ℝ) ^ n ≤ ((smallSensPoints f r ε).card : ℝ) := by
  have hε_lt1 : ε < 1 := by
    have hv1 := (cubeMean_and_cubeVar_bounds hbnd).2.2
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hε_lt1.le)
  have hfc_ub : fcEps f ε ≤
      1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 :=
    (theorem13_bounded_poly_fcEps_ub hbnd hdeg hε).2
  have hfc_sq : (fcEps f ε) ^ 2 ≤
      (1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4) ^ 2 :=
    pow_le_pow_left₀ (fcEps_nonneg f ε) hfc_ub 2
  have hr_fc : 8 * (fcEps f ε) ^ 2 * Real.log (1 / ε) ≤ (r : ℝ) := by
    refine le_trans ?_ hr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfc_sq (by norm_num)) hlog_nn
  exact theorem27_small_sensitive_blocks_of_fcEps hbnd hε hvar hr_fc

/-- Concrete `Nat.ceil` radius specialization of **Corollary 4**: setting
`r = ⌈8 · (1679616 · d^8 · max(log_2 n, 1)^{16} / ε^4)² · ln(1 / ε)⌉₊` guarantees at least an
`ε`-fraction of `(r, ε)`-sensitive inputs whenever `Var[f] ≥ 9ε`. -/
theorem corollary4_explicit_ceil_radius {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) {ε : ℝ} (hε : 0 < ε)
    (hvar : 9 * ε ≤ cubeVar f) :
    let r : ℕ := Nat.ceil
      (8 * (1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4) ^ 2 *
        Real.log (1 / ε))
    ε * (2 : ℝ) ^ n ≤ ((smallSensPoints f r ε).card : ℝ) :=
  corollary4_low_deg_bounded_poly_small_sensitive_block hbnd hdeg hε hvar (Nat.le_ceil _)

end SmallSensitiveBlockTheorems

end PNP.LZ23TalagrandAndSmallSensitiveBlockTheorem
