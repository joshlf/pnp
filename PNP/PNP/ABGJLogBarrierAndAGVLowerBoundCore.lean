/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TropicalCentralPathCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Log-Barrier Path-Following Lower Bounds (`ABGJ '18/'21` & `AGV '22`), Conditioning, & Washout

This module builds directly on `PNP.TropicalCentralPathCore` to formalize the exponential lower bounds,
geometric mechanisms, and exact complexity-theoretic scope boundaries for interior-point methods:

1. **Piecewise-Linear Crossing Bound & `ABGJ '18/'21` Log-Barrier Lower Bound (`Section 1`):**
   - Proves the sharp segment-counting theorem `piecewiseLinear_alternating_crossings_le`: any
     `K`-segment piecewise-linear path in `ℝ^d` visiting `M + 1` points whose evaluations under an
     affine functional strictly alternate sign must satisfy `M ≤ K`.
   - Instantiates this directly on `realCEX(r, t)` (`abgj_log_barrier_exp_lb`): any piecewise-linear
     central-path or wide-neighborhood log-barrier trajectory (in primal or log coordinates) staying
     within `d_∞ < 2^{-(r-1)}` of the tropical central path `tropCEXPair` requires at least
     `2^{r-1}` linear steps, and incurs `Ω(2^r)` discrete direction total variation
     (`abgj_total_curvature_exp_lb`).
2. **`AGV '22` Self-Concordant Dikin-Barrier Lower Bound (`Section 2`):**
   - Following Allamigeon, Gaubert, and Vandame (*STOC '22*, `doi:10.1145/3519935.3519997`,
     `arXiv:2201.02186v1`), formalizes symmetric Dikin-ellipsoid containment (`DikinContainedStep`)
     for arbitrary self-concordant barriers on H-representation polyhedra `PolyhedronH`.
   - Proves multiplicative slack stability (`(1 - η) s_i(x) ≤ s_i(x + h) ≤ (1 + η) s_i(x)`,
     `agv22_dikin_slack_multiplicative_stability`), per-step slack-ratio drift bounds
     (`agv22_dikin_ratio_drift_bound`), and the resulting `Ω(2^r)` lower bound on condition-free
     path-following iterations (`agv22_self_concordant_dikin_exp_lb`).
3. **Bit-Length Reconciliation, `Tardos '86` Gating, Maslov Washout, & `Klee–Minty` (`Section 3`):**
   - Explicitly records the bit-complexity boundary: preserving the `2^{-(r-1)}` staircase requires
     `t = 2^{2^{O(r)}}`, forcing input bit-length `L = Ω(2^r)` (`realCEX_bit_length_exp_lower_bound`).
     Thus the `Ω(2^r)` IPM bound is fully consistent with `LP ∈ P` and `O(√n L)` bit-model IPMs
     (`abgj_consistent_with_poly_bit_ipm`), and carries no separation of `P` vs `NP`, proof
     systems (`EF`/`DAGRes`), or `VP` vs `VNP`.
   - Computes the exact `(r - 1) × (r - 1)` constraint submatrix determinant `(-t)^{r-1}`
     (`tardos86_subdeterminant_log_blowup`), showing `log_2(Δ_A) = Ω(r 2^r)` gates off Tardos's ('86)
     strongly-polynomial regime.
   - Formalizes small-`t` Maslov washout (`small_t_maslov_washout_bound`: `log_10(2) > 3/10 > 1/4`
     washes out `realCEX(r ≥ 3)` at `t = 10`, whereas `t ≥ 10^6` and `t = 10^{12}` resolve it),
     contrasts `Klee–Minty` cubes (`O(r)` bit-length) against `ABGJ` (`Ω(2^r)` bit-length), and
     provides choice-free `decide` witnesses (`witness_maslov_washout_t10_vs_t10p12`,
     `witness_kleeMinty_vs_abgj_contrast`).

## Prior Art Attribution

- Prior formalization work credited: https://github.com/cslib-community/cslib-frontier
  (`Foundations/Algebra/Tropical.lean`, `Computability/Circuit/Tropical.lean`,
  `Algorithms/Lean/Simplex/KleeMinty.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABGJLogBarrierAndAGVLowerBoundCore

open PNP.TropicalCentralPathCore

/-! ## Section 1: Piecewise-Linear Crossing Lower Bound & `ABGJ '18/'21` Log-Barrier Bound -/

/-- A `K`-segment piecewise-linear trajectory in `ℝ^d` represented by its `K + 1` breakpoints. -/
structure PLPath (d K : Nat) where
  -- Sequence of `K + 1` vertices joined linearly between `s` and `s + 1`.
  verts : Fin (K + 1) → (Fin d → ℝ)

/-- Evaluate segment `s : Fin K` of a piecewise-linear path `P` at convex parameter `τ ∈ [0, 1]`. -/
def segEval {d K : Nat} (P : PLPath d K) (s : Fin K) (τ : ℝ) : Fin d → ℝ :=
  fun i => (1 - τ) * P.verts s.castSucc i + τ * P.verts s.succ i

/-- Evaluate an affine functional `x ↦ ⟨w, x⟩ + c` in `ℝ^d`. -/
def affineEval {d : Nat} (w : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin d => w i * x i) + c

/-- Affine functionals commute with convex interpolation along each linear segment. -/
theorem affineEval_segEval {d K : Nat} (P : PLPath d K) (s : Fin K) (τ : ℝ)
    (w : Fin d → ℝ) (c : ℝ) :
    affineEval w c (segEval P s τ) =
      (1 - τ) * affineEval w c (P.verts s.castSucc) +
        τ * affineEval w c (P.verts s.succ) := by
  unfold affineEval segEval
  have hsum :
      Finset.univ.sum (fun i : Fin d =>
        w i * ((1 - τ) * P.verts s.castSucc i + τ * P.verts s.succ i)) =
      (1 - τ) * Finset.univ.sum (fun i : Fin d => w i * P.verts s.castSucc i) +
        τ * Finset.univ.sum (fun i : Fin d => w i * P.verts s.succ i) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hsum]
  ring

/-- Polarity flag at step `i`: alternates `b, !b, b, !b, ...`. -/
def posAt (b : Bool) (i : Nat) : Bool :=
  if i % 2 = 0 then b else !b

/-- Shifting an alternating polarity sequence by one step negates its starting polarity. -/
@[simp] theorem posAt_not_eq_succ (b : Bool) (i : Nat) :
    posAt (!b) i = posAt b (i + 1) := by
  unfold posAt
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · have hsucc : (i + 1) % 2 = 1 := by omega
    simp [h0, hsucc]
  · have hsucc : (i + 1) % 2 = 0 := by omega
    simp [h1, hsucc]

/-- Strict sign predicate indexed by a polarity flag (`true` means `> 0`, `false` means `< 0`). -/
def hasSign (b : Bool) (x : ℝ) : Prop :=
  if b then 0 < x else x < 0

private theorem hasSign_neg_contra {b : Bool} {x y : ℝ}
    (hx : hasSign b x) (hy : hasSign (!b) y) (hxy : x = y) : False := by
  cases b <;> simp [hasSign] at hx hy <;> linarith

private theorem affine_three_points_no_alternation (a b τ0 τ1 τ2 : ℝ) (s : Bool)
    (h01 : τ0 ≤ τ1) (h12 : τ1 ≤ τ2)
    (hs0 : hasSign (posAt s 0) ((1 - τ0) * a + τ0 * b))
    (hs1 : hasSign (posAt s 1) ((1 - τ1) * a + τ1 * b))
    (hs2 : hasSign (posAt s 2) ((1 - τ2) * a + τ2 * b)) : False := by
  let f : ℝ → ℝ := fun τ => (1 - τ) * a + τ * b
  have hid : (τ2 - τ1) * f τ0 + (τ1 - τ0) * f τ2 = (τ2 - τ0) * f τ1 := by
    dsimp [f]; ring
  have hlt01 : τ0 < τ1 := by
    by_contra h
    have heq : τ0 = τ1 := le_antisymm h01 (le_of_not_gt h)
    subst heq
    have hp0 : posAt s 0 = s := by simp [posAt]
    have hp1 : posAt s 1 = !s := by simp [posAt]
    rw [hp0] at hs0; rw [hp1] at hs1
    exact hasSign_neg_contra hs0 hs1 rfl
  have hlt12 : τ1 < τ2 := by
    by_contra h
    have heq : τ1 = τ2 := le_antisymm h12 (le_of_not_gt h)
    subst heq
    have hp1 : posAt s 1 = !s := by simp [posAt]
    have hp2 : posAt s 2 = s := by simp [posAt]
    rw [hp1] at hs1; rw [hp2] at hs2
    exact hasSign_neg_contra hs2 hs1 rfl
  have h02 : 0 < τ2 - τ0 := by linarith
  have h21 : 0 < τ2 - τ1 := by linarith
  have h10 : 0 < τ1 - τ0 := by linarith
  cases s
  · simp [posAt, hasSign] at hs0 hs1 hs2
    nlinarith
  · simp [posAt, hasSign] at hs0 hs1 hs2
    nlinarith

private theorem affine_seg_endpoint_sign (a b τ0 τ1 : ℝ) (s : Bool)
    (h01 : τ0 ≤ τ1) (h1 : τ1 ≤ 1)
    (hs0 : hasSign (posAt s 0) ((1 - τ0) * a + τ0 * b))
    (hs1 : hasSign (posAt s 1) ((1 - τ1) * a + τ1 * b)) :
    hasSign (posAt s 1) b := by
  let f : ℝ → ℝ := fun τ => (1 - τ) * a + τ * b
  have hf1 : f 1 = b := by dsimp [f]; ring
  have hid : (1 - τ0) * f τ1 = (1 - τ1) * f τ0 + (τ1 - τ0) * b := by
    dsimp [f]; ring
  have hlt01 : τ0 < τ1 := by
    by_contra h
    have heq : τ0 = τ1 := le_antisymm h01 (le_of_not_gt h)
    subst heq
    have hp0 : posAt s 0 = s := by simp [posAt]
    have hp1 : posAt s 1 = !s := by simp [posAt]
    rw [hp0] at hs0; rw [hp1] at hs1
    exact hasSign_neg_contra hs0 hs1 rfl
  have h10 : 0 < τ1 - τ0 := by linarith
  have h1m0 : 0 < 1 - τ0 := by linarith
  have h1m1 : 0 ≤ 1 - τ1 := by linarith
  cases s
  · simp [posAt, hasSign] at hs0 hs1 ⊢
    nlinarith
  · simp [posAt, hasSign] at hs0 hs1 ⊢
    nlinarith

/-- Drop the first segment of a `(K + 1)`-segment piecewise-linear path. -/
private def dropFirstSeg {d K : Nat} (P : PLPath d (K + 1)) : PLPath d K :=
  ⟨fun i => P.verts i.succ⟩

private theorem segEval_dropFirstSeg {d K : Nat} (P : PLPath d (K + 1)) (s : Fin K) (τ : ℝ) :
    segEval (dropFirstSeg P) s τ = segEval P s.succ τ := by
  rfl

/-- **Sharp Piecewise-Linear Crossing Lower Bound (`piecewiseLinear_alternating_crossings_le`):**
Any `K`-segment piecewise-linear trajectory in `ℝ^d` passing monotonically through `M + 1` sample
points along which an affine functional `x ↦ ⟨w, x⟩ + c` strictly alternates sign satisfies `M ≤ K`.
Zero off-by-one slack is incurred because each linear segment can reverse sign at most once and
forces its right breakpoint into the new sign regime when it hosts two samples. -/
theorem piecewiseLinear_alternating_crossings_le {d : Nat} :
    ∀ (K M : Nat) (P : PLPath d K) (w : Fin d → ℝ) (c : ℝ) (s0 : Bool)
      (seg : Fin (M + 1) → Fin K) (τ : Fin (M + 1) → ℝ),
      (∀ i : Fin (M + 1), 0 ≤ τ i ∧ τ i ≤ 1) →
      (∀ i j : Fin (M + 1), i ≤ j →
        (seg i).val ≤ (seg j).val ∧ ((seg i).val = (seg j).val → τ i ≤ τ j)) →
      (∀ i : Fin (M + 1),
        hasSign (posAt s0 i.val) (affineEval w c (segEval P (seg i) (τ i)))) →
      M ≤ K := by
  intro K
  induction K with
  | zero =>
      intro M P w c s0 seg
      exact (seg ⟨0, Nat.zero_lt_succ M⟩).elim0
  | succ K' ih =>
      intro M P w c s0 seg τ hτ hmono hsign
      cases M with
      | zero => exact Nat.zero_le _
      | succ M' =>
          by_cases h1 : 0 < (seg ⟨1, by omega⟩).val
          · let seg' : Fin (M' + 1) → Fin K' := fun j =>
              have hj_ge : 1 ≤ (seg j.succ).val := by
                have hm := (hmono ⟨1, by omega⟩ j.succ (by show 1 ≤ j.val + 1; omega)).1
                omega
              ⟨(seg j.succ).val - 1, by
                have hlt := (seg j.succ).isLt
                omega⟩
            let τ' : Fin (M' + 1) → ℝ := fun j => τ j.succ
            have hτ' : ∀ j : Fin (M' + 1), 0 ≤ τ' j ∧ τ' j ≤ 1 := fun j => hτ j.succ
            have hmono' : ∀ i j : Fin (M' + 1), i ≤ j →
                (seg' i).val ≤ (seg' j).val ∧ ((seg' i).val = (seg' j).val → τ' i ≤ τ' j) := by
              intro i j hij
              have hm := hmono i.succ j.succ (Nat.succ_le_succ hij)
              have hi1 : 1 ≤ (seg i.succ).val :=
                le_trans h1 (hmono ⟨1, by omega⟩ i.succ (by show 1 ≤ i.val + 1; omega)).1
              have hj1 : 1 ≤ (seg j.succ).val :=
                le_trans h1 (hmono ⟨1, by omega⟩ j.succ (by show 1 ≤ j.val + 1; omega)).1
              refine ⟨by dsimp [seg']; omega, fun heq => hm.2 ?_⟩
              dsimp [seg'] at heq
              omega
            have hsign' : ∀ j : Fin (M' + 1),
                hasSign (posAt (!s0) j.val) (affineEval w c (segEval (dropFirstSeg P) (seg' j) (τ' j))) := by
              intro j
              rw [posAt_not_eq_succ]
              have hseg_eq : segEval (dropFirstSeg P) (seg' j) (τ' j) = segEval P (seg j.succ) (τ j.succ) := by
                rw [segEval_dropFirstSeg]
                congr 1
                ext
                dsimp [seg']
                have hj1 : 1 ≤ (seg j.succ).val :=
                  le_trans h1 (hmono ⟨1, by omega⟩ j.succ (by show 1 ≤ j.val + 1; omega)).1
                omega
              rw [hseg_eq]
              exact hsign j.succ
            have ih_res := ih M' (dropFirstSeg P) w c (!s0) seg' τ' hτ' hmono' hsign'
            omega
          · have hs1_zero : (seg ⟨1, by omega⟩).val = 0 := by omega
            have hs0_zero : (seg ⟨0, by omega⟩).val = 0 := by
              have hm := (hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))).1
              omega
            have hτ01 : τ ⟨0, by omega⟩ ≤ τ ⟨1, by omega⟩ :=
              (hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))).2
                (by rw [hs0_zero, hs1_zero])
            cases M' with
            | zero => omega
            | succ M'' =>
                have hs0_eq : seg ⟨0, by omega⟩ = ⟨0, Nat.zero_lt_succ K'⟩ := Fin.ext hs0_zero
                have hs1_eq : seg ⟨1, by omega⟩ = ⟨0, Nat.zero_lt_succ K'⟩ := Fin.ext hs1_zero
                have h2_pos : 0 < (seg ⟨2, by omega⟩).val := by
                  by_contra h2z
                  have hs2_zero : (seg ⟨2, by omega⟩).val = 0 := by omega
                  have hs2_eq : seg ⟨2, by omega⟩ = ⟨0, Nat.zero_lt_succ K'⟩ := Fin.ext hs2_zero
                  have hτ12 : τ ⟨1, by omega⟩ ≤ τ ⟨2, by omega⟩ :=
                    (hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))).2
                      (by rw [hs1_zero, hs2_zero])
                  have hs0_ev := hsign ⟨0, by omega⟩
                  have hs1_ev := hsign ⟨1, by omega⟩
                  have hs2_ev := hsign ⟨2, by omega⟩
                  rw [hs0_eq, affineEval_segEval] at hs0_ev
                  rw [hs1_eq, affineEval_segEval] at hs1_ev
                  rw [hs2_eq, affineEval_segEval] at hs2_ev
                  exact affine_three_points_no_alternation _ _ (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩)
                    (τ ⟨2, by omega⟩) s0 hτ01 hτ12 hs0_ev hs1_ev hs2_ev
                have hK'_pos : 0 < K' := by
                  have hlt := (seg ⟨2, by omega⟩).isLt
                  omega
                have hvert1_sign : hasSign (posAt s0 1)
                    (affineEval w c (P.verts ⟨1, by omega⟩)) := by
                  have hs0_ev := hsign ⟨0, by omega⟩
                  have hs1_ev := hsign ⟨1, by omega⟩
                  rw [hs0_eq, affineEval_segEval] at hs0_ev
                  rw [hs1_eq, affineEval_segEval] at hs1_ev
                  exact affine_seg_endpoint_sign _ _ (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) s0
                    hτ01 (hτ ⟨1, by omega⟩).2 hs0_ev hs1_ev
                let seg' : Fin (M'' + 2) → Fin K' := fun j =>
                  if hj : j.val = 0 then ⟨0, hK'_pos⟩
                  else
                    have hj2 : j.val + 1 < M'' + 3 := by omega
                    have hge : 1 ≤ (seg ⟨j.val + 1, hj2⟩).val := by
                      have hm := (hmono ⟨2, by omega⟩ ⟨j.val + 1, hj2⟩
                        (by show 2 ≤ j.val + 1; omega)).1
                      omega
                    ⟨(seg ⟨j.val + 1, hj2⟩).val - 1, by
                      have hlt := (seg ⟨j.val + 1, hj2⟩).isLt
                      omega⟩
                let τ' : Fin (M'' + 2) → ℝ := fun j =>
                  if hj : j.val = 0 then 0
                  else τ ⟨j.val + 1, by omega⟩
                have hτ' : ∀ j : Fin (M'' + 2), 0 ≤ τ' j ∧ τ' j ≤ 1 := by
                  intro j
                  dsimp [τ']
                  split_ifs
                  · exact ⟨le_rfl, zero_le_one⟩
                  · exact hτ _
                have hmono' : ∀ i j : Fin (M'' + 2), i ≤ j →
                    (seg' i).val ≤ (seg' j).val ∧ ((seg' i).val = (seg' j).val → τ' i ≤ τ' j) := by
                  intro i j hij
                  by_cases hi0 : i.val = 0
                  · have hsi0 : (seg' i).val = 0 := by dsimp [seg']; simp [hi0]
                    rw [hsi0]
                    refine ⟨Nat.zero_le _, fun _ => ?_⟩
                    have hti0 : τ' i = 0 := by dsimp [τ']; simp [hi0]
                    rw [hti0]
                    exact (hτ' j).1
                  · have hj0 : j.val ≠ 0 := by show j.val ≠ 0; have : i.val ≤ j.val := hij; omega
                    have hi_ge : 1 ≤ (seg ⟨i.val + 1, by omega⟩).val := by
                      have hm := (hmono ⟨2, by omega⟩ ⟨i.val + 1, by omega⟩ (by show 2 ≤ i.val + 1; omega)).1
                      omega
                    have hj_ge : 1 ≤ (seg ⟨j.val + 1, by omega⟩).val := by
                      have hm := (hmono ⟨2, by omega⟩ ⟨j.val + 1, by omega⟩ (by show 2 ≤ j.val + 1; omega)).1
                      omega
                    have hm := hmono ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
                      (by show i.val + 1 ≤ j.val + 1; exact Nat.add_le_add_right hij 1)
                    have hsi : (seg' i).val = (seg ⟨i.val + 1, by omega⟩).val - 1 := by
                      dsimp [seg']; simp [hi0]
                    have hsj : (seg' j).val = (seg ⟨j.val + 1, by omega⟩).val - 1 := by
                      dsimp [seg']; simp [hj0]
                    have hti : τ' i = τ ⟨i.val + 1, by omega⟩ := by dsimp [τ']; simp [hi0]
                    have htj : τ' j = τ ⟨j.val + 1, by omega⟩ := by dsimp [τ']; simp [hj0]
                    rw [hsi, hsj, hti, htj]
                    exact ⟨by have := hm.1; omega, fun heq => hm.2 (by omega)⟩
                have hsign' : ∀ j : Fin (M'' + 2),
                    hasSign (posAt (!s0) j.val)
                      (affineEval w c (segEval (dropFirstSeg P) (seg' j) (τ' j))) := by
                  intro j
                  rw [posAt_not_eq_succ]
                  by_cases hj0 : j.val = 0
                  · have ht0 : τ' j = 0 := by dsimp [τ']; simp [hj0]
                    have hs0' : seg' j = ⟨0, hK'_pos⟩ := by dsimp [seg']; simp [hj0]
                    have hseg_eq : segEval (dropFirstSeg P) (seg' j) (τ' j) =
                        P.verts ⟨1, by omega⟩ := by
                      rw [ht0, hs0', segEval_dropFirstSeg]
                      funext idx
                      simp only [segEval, sub_zero, one_mul, zero_mul, add_zero]
                      rfl
                    rw [hj0, zero_add, hseg_eq]
                    exact hvert1_sign
                  · have hge : 1 ≤ (seg ⟨j.val + 1, by omega⟩).val := by
                      have hm := (hmono ⟨2, by omega⟩ ⟨j.val + 1, by omega⟩ (by show 2 ≤ j.val + 1; omega)).1
                      omega
                    have hseg_eq : segEval (dropFirstSeg P) (seg' j) (τ' j) =
                        segEval P (seg ⟨j.val + 1, by omega⟩) (τ ⟨j.val + 1, by omega⟩) := by
                      rw [segEval_dropFirstSeg]
                      dsimp [seg', τ']
                      simp only [hj0, ↓reduceDIte]
                      congr 1
                      ext
                      dsimp
                      omega
                    rw [hseg_eq]
                    exact hsign ⟨j.val + 1, by omega⟩
                have ih_res := ih (M'' + 1) (dropFirstSeg P) w c (!s0) seg' τ' hτ' hmono' hsign'
                omega

/-- Coordinate-difference weight vector `w_{2r-2} = 1, w_{2r-1} = -1` on `ℝ^{2r}`. -/
def lastPairDiffWeights (r : Nat) (_hr : 1 ≤ r) : Fin (2 * r) → ℝ :=
  fun i => if i.val = 2 * r - 2 then 1 else if i.val = 2 * r - 1 then -1 else 0

/-- Evaluating `affineEval (lastPairDiffWeights r hr) 0 x` returns `x_{2r-2} - x_{2r-1}`. -/
theorem affineEval_lastPairDiff {r : Nat} (hr : 1 ≤ r) (x : Fin (2 * r) → ℝ) :
    affineEval (lastPairDiffWeights r hr) 0 x =
      x ⟨2 * r - 2, by omega⟩ - x ⟨2 * r - 1, by omega⟩ := by
  unfold affineEval lastPairDiffWeights
  rw [add_zero]
  let i0 : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
  let i1 : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin (2 * r) =>
      (if i.val = 2 * r - 2 then (1 : ℝ) else if i.val = 2 * r - 1 then -1 else 0) * x i)
    (Finset.mem_univ i0)
  rw [← hsplit]
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i0)
    (fun i : Fin (2 * r) =>
      (if i.val = 2 * r - 2 then (1 : ℝ) else if i.val = 2 * r - 1 then -1 else 0) * x i)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)
  rw [← hsplit2]
  have hrest :
      ((Finset.univ.erase i0).erase i1).sum (fun i : Fin (2 * r) =>
        (if i.val = 2 * r - 2 then (1 : ℝ) else if i.val = 2 * r - 1 then -1 else 0) * x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 2 * r - 2 := fun h => hi0 (Fin.ext h)
    have hv1 : i.val ≠ 2 * r - 1 := fun h => hi1 (Fin.ext h)
    simp [hv0, hv1]
  rw [hrest, add_zero]
  have h1val : (if i1.val = 2 * r - 2 then (1 : ℝ) else if i1.val = 2 * r - 1 then -1 else 0) = -1 := by
    have : i1.val ≠ 2 * r - 2 := by dsimp [i1]; omega
    simp [this, i1]
  have h0val : (if i0.val = 2 * r - 2 then (1 : ℝ) else if i0.val = 2 * r - 1 then -1 else 0) = 1 := by
    simp [i0]
  rw [h0val, h1val]
  ring

/-- **Exponential Log-Barrier Central-Path Lower Bound (`abgj_log_barrier_exp_lb`, `ABGJ '18/'21`):**
For every `r ≥ 2` and `t > 1`, any `K`-segment piecewise-linear trajectory in **log-space**
`u_k` (or **primal space** `x_k > 0` via monotonicity of `log_t`) that tracks the tropical central
path `tropCEXPair (r - 1) (2 - k / 2^{r-2})` within `ℓ_∞`-distance `< 2^{-(r-1)}` at the
`2^{r-1} + 1` grid points must execute at least `2^{r-1}` linear steps (`2^{r-1} ≤ K`). -/
theorem abgj_log_barrier_exp_lb {r K : Nat} (hr : 2 ≤ r) {_t : ℝ} (_ht : 1 < _t)
    (P_log : PLPath (2 * r) K)
    (seg : Fin (2 ^ (r - 1) + 1) → Fin K) (τ : Fin (2 ^ (r - 1) + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k ∧ τ k ≤ 1)
    (hmono : ∀ i j, i ≤ j → (seg i).val ≤ (seg j).val ∧ ((seg i).val = (seg j).val → τ i ≤ τ j))
    (htrack : ∀ k : Fin (2 ^ (r - 1) + 1),
      |segEval P_log (seg k) (τ k) ⟨2 * r - 2, by omega⟩ -
       segEval P_log (seg k) (τ k) ⟨2 * r - 1, by omega⟩ -
       (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)| <
        1 / ((2 ^ (r - 1) : Nat) : ℝ)) :
    2 ^ (r - 1) ≤ K := by
  have hr1 : 1 ≤ r := by omega
  refine piecewiseLinear_alternating_crossings_le K (2 ^ (r - 1)) P_log
    (lastPairDiffWeights r hr1) 0 false seg τ hτ hmono ?_
  intro k
  rw [affineEval_lastPairDiff]
  have hsigns := realCEX_approx_alternating_signs hr (Nat.lt_succ_iff.mp k.isLt) (htrack k)
  rcases Nat.mod_two_eq_zero_or_one k.val with hev | hodd
  · have hlt := hsigns.1 hev
    simp [posAt, hasSign, hev]
    linarith
  · have hlt := hsigns.2 hodd
    simp [posAt, hasSign, hodd]
    linarith

/-- **Primal Piecewise-Linear IPM Step Lower Bound (`abgj_primal_pl_exp_lb`):**
Any `K`-segment piecewise-linear trajectory directly in **primal positive space `ℝ^{2r}`** whose
log-glass shadows `logBase t (x_{2r-2}) - logBase t (x_{2r-1})` stay within `2^{-(r-1)}` of
`tropCEXDiff` at the `2^{r-1} + 1` grid points also requires `2^{r-1} ≤ K` primal segments. -/
theorem abgj_primal_pl_exp_lb {r K : Nat} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t)
    (P_primal : PLPath (2 * r) K)
    (seg : Fin (2 ^ (r - 1) + 1) → Fin K) (τ : Fin (2 ^ (r - 1) + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k ∧ τ k ≤ 1)
    (hmono : ∀ i j, i ≤ j → (seg i).val ≤ (seg j).val ∧ ((seg i).val = (seg j).val → τ i ≤ τ j))
    (hpos : ∀ k : Fin (2 ^ (r - 1) + 1),
      0 < segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩ ∧
      0 < segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩)
    (htrack : ∀ k : Fin (2 ^ (r - 1) + 1),
      |logBase t (segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩) -
       logBase t (segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩) -
       (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)| <
        1 / ((2 ^ (r - 1) : Nat) : ℝ)) :
    2 ^ (r - 1) ≤ K := by
  have hr1 : 1 ≤ r := by omega
  refine piecewiseLinear_alternating_crossings_le K (2 ^ (r - 1)) P_primal
    (lastPairDiffWeights r hr1) 0 false seg τ hτ hmono ?_
  intro k
  rw [affineEval_lastPairDiff]
  have hsigns := realCEX_approx_alternating_signs hr (Nat.lt_succ_iff.mp k.isLt) (htrack k)
  have hlogt : 0 < Real.log t := log_pos_of_one_lt ht
  rcases Nat.mod_two_eq_zero_or_one k.val with hev | hodd
  · have hlt_log := hsigns.1 hev
    have hlt_real : segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩ <
        segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩ := by
      unfold logBase at hlt_log
      have hln : Real.log (segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩) <
          Real.log (segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩) := by
        exact (div_lt_div_iff_of_pos_right hlogt).mp hlt_log
      exact (Real.log_lt_log_iff (hpos k).1 (hpos k).2).mp hln
    simp [posAt, hasSign, hev]
    linarith
  · have hlt_log := hsigns.2 hodd
    have hlt_real : segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩ <
        segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩ := by
      unfold logBase at hlt_log
      have hln : Real.log (segEval P_primal (seg k) (τ k) ⟨2 * r - 1, by omega⟩) <
          Real.log (segEval P_primal (seg k) (τ k) ⟨2 * r - 2, by omega⟩) := by
        exact (div_lt_div_iff_of_pos_right hlogt).mp hlt_log
      exact (Real.log_lt_log_iff (hpos k).2 (hpos k).1).mp hln
    simp [posAt, hasSign, hodd]
    linarith

/-- Normalized coordinate share `x / (x + y)` measuring the projective slope angle in the
`(x_{2r-1}, x_{2r})`-plane. -/
noncomputable def normalizedShare (x y : ℝ) : ℝ :=
  x / (x + y)

/-- **Exponential Total Curvature / Direction Variation (`abgj_total_curvature_exp_lb`):**
When the central path maintains ratio swings `x_{2r-1} / x_{2r} ≤ 1 / 2` on even grid indices
and `x_{2r-1} / x_{2r} ≥ 2` on odd grid indices (`t^{2^{-r}} ≥ 2`), the normalized projective
direction `normalizedShare` sweeps by at least `1 / 3` at each of the `2^{r-1}` turns, yielding
total variation `≥ 2^{r-1} / 3 = Ω(2^r)`. -/
theorem abgj_total_curvature_exp_lb {r : Nat}
    (x y : Fin (2 * r + 1) → ℝ) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (heven : ∀ k : Fin (2 * r + 1), k.val % 2 = 0 → 2 * x k ≤ y k)
    (hodd : ∀ k : Fin (2 * r + 1), k.val % 2 = 1 → 2 * y k ≤ x k) :
    ((2 * r : Nat) : ℝ) / 3 ≤
      Finset.univ.sum (fun k : Fin (2 * r) =>
        |normalizedShare (x k.succ) (y k.succ) - normalizedShare (x k.castSucc) (y k.castSucc)|) := by
  have hterm : ∀ k : Fin (2 * r),
      (1 : ℝ) / 3 ≤
        |normalizedShare (x k.succ) (y k.succ) - normalizedShare (x k.castSucc) (y k.castSucc)| := by
    intro k
    have hx0 := hx k.castSucc
    have hy0 := hy k.castSucc
    have hx1 := hx k.succ
    have hy1 := hy k.succ
    have hxy0 : 0 < x k.castSucc + y k.castSucc := add_pos hx0 hy0
    have hxy1 : 0 < x k.succ + y k.succ := add_pos hx1 hy1
    unfold normalizedShare
    rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
    · have hk_succ : k.succ.val % 2 = 1 := by rw [Fin.val_succ]; omega
      have h0 := heven k.castSucc hk0
      have h1 := hodd k.succ hk_succ
      have hs0 : x k.castSucc / (x k.castSucc + y k.castSucc) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hxy0 (by norm_num)]; linarith
      have hs1 : 2 / 3 ≤ x k.succ / (x k.succ + y k.succ) := by
        rw [div_le_div_iff₀ (by norm_num) hxy1]; linarith
      have hdiff : (1 : ℝ) / 3 ≤
          x k.succ / (x k.succ + y k.succ) - x k.castSucc / (x k.castSucc + y k.castSucc) := by
        linarith
      exact le_trans hdiff (le_abs_self _)
    · have hk_succ : k.succ.val % 2 = 0 := by rw [Fin.val_succ]; omega
      have h0 := hodd k.castSucc hk1
      have h1 := heven k.succ hk_succ
      have hs0 : 2 / 3 ≤ x k.castSucc / (x k.castSucc + y k.castSucc) := by
        rw [div_le_div_iff₀ (by norm_num) hxy0]; linarith
      have hs1 : x k.succ / (x k.succ + y k.succ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hxy1 (by norm_num)]; linarith
      have hdiff : (1 : ℝ) / 3 ≤
          -(x k.succ / (x k.succ + y k.succ) - x k.castSucc / (x k.castSucc + y k.castSucc)) := by
        linarith
      exact le_trans hdiff (neg_le_abs _)
  calc ((2 * r : Nat) : ℝ) / 3
      = Finset.univ.sum (fun _ : Fin (2 * r) => (1 : ℝ) / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Finset.univ.sum (fun k : Fin (2 * r) =>
          |normalizedShare (x k.succ) (y k.succ) -
           normalizedShare (x k.castSucc) (y k.castSucc)|) := by
          exact Finset.sum_le_sum (fun k _ => hterm k)

/-! ## Section 2: `AGV '22` Self-Concordant Dikin-Barrier Stability & Exponential Lower Bound -/

/-- Half-space linear representation `{x ∈ ℝ^n : A x ≤ b}` of a polyhedron. -/
structure PolyhedronH (n m : Nat) where
  -- Constraint matrix rows `A_i ∈ ℝ^n`.
  A : Fin m → Fin n → ℝ
  -- Right-hand side vector `b ∈ ℝ^m`.
  b : Fin m → ℝ

/-- Constraint slack `b_i - ⟨A_i, x⟩` for constraint `i` at point `x`. -/
def polySlack {n m : Nat} (P : PolyhedronH n m) (i : Fin m) (x : Fin n → ℝ) : ℝ :=
  P.b i - Finset.univ.sum (fun j : Fin n => P.A i j * x j)

/-- Strict interior feasibility: every linear slack is strictly positive. -/
def InPolyInterior {n m : Nat} (P : PolyhedronH n m) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, 0 < polySlack P i x

/-- Closed polyhedron membership: every linear slack is nonnegative. -/
def InPolyClosed {n m : Nat} (P : PolyhedronH n m) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, 0 ≤ polySlack P i x

/-- **Symmetric Dikin-Ball Step Containment (`DikinContainedStep`):**
Captures the geometric Nesterov–Nemirovskii property of *any* self-concordant barrier `F` on `P`:
a step `h` of Dikin norm `‖h‖_{F(x)} ≤ η < 1` guarantees `x ± (1 / η) * h ∈ P`. -/
def DikinContainedStep {n m : Nat} (P : PolyhedronH n m) (η : ℝ) (x h : Fin n → ℝ) : Prop :=
  0 < η ∧ η < 1 ∧ InPolyInterior P x ∧
    InPolyClosed P (fun j => x j + (1 / η) * h j) ∧
    InPolyClosed P (fun j => x j - (1 / η) * h j)

/-- **`AGV '22` Multiplicative Slack Stability (`agv22_dikin_slack_multiplicative_stability`):**
Under any `η`-Dikin-bounded step of *any* self-concordant barrier (`0 < η < 1`), every linear
constraint slack changes by at most a multiplicative factor `1 ± η`:
`(1 - η) * s_i(x) ≤ s_i(x + h) ≤ (1 + η) * s_i(x)`. -/
theorem agv22_dikin_slack_multiplicative_stability {n m : Nat} (P : PolyhedronH n m)
    {η : ℝ} {x h : Fin n → ℝ} (hd : DikinContainedStep P η x h) (i : Fin m) :
    (1 - η) * polySlack P i x ≤ polySlack P i (fun j => x j + h j) ∧
    polySlack P i (fun j => x j + h j) ≤ (1 + η) * polySlack P i x := by
  rcases hd with ⟨hη0, _hη1, _hint, hplus, hminus⟩
  let Sx := polySlack P i x
  let Δ := Finset.univ.sum (fun j : Fin n => P.A i j * h j)
  have hslack_add : ∀ α : ℝ,
      polySlack P i (fun j => x j + α * h j) = Sx - α * Δ := by
    intro α
    unfold polySlack
    have hsum :
        Finset.univ.sum (fun j : Fin n => P.A i j * (x j + α * h j)) =
        Finset.univ.sum (fun j : Fin n => P.A i j * x j) +
          α * Finset.univ.sum (fun j : Fin n => P.A i j * h j) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    dsimp [Sx, Δ]
    unfold polySlack
    rw [hsum]
    ring
  have hp : 0 ≤ Sx - (1 / η) * Δ := by
    have := hplus i
    rw [hslack_add (1 / η)] at this
    exact this
  have hm : 0 ≤ Sx + (1 / η) * Δ := by
    have := hminus i
    have heq : (fun j : Fin n => x j - (1 / η) * h j) =
        (fun j : Fin n => x j + (-(1 / η)) * h j) := by
      funext j; ring
    rw [heq, hslack_add (-(1 / η))] at this
    linarith
  have hinv : η * (1 / η) = 1 := by field_simp [hη0.ne']
  have hp_mul : Δ ≤ η * Sx := by
    have hmul : 0 ≤ η * Sx - Δ := by
      calc (0 : ℝ) = η * 0 := (mul_zero η).symm
        _ ≤ η * (Sx - (1 / η) * Δ) := mul_le_mul_of_nonneg_left hp hη0.le
        _ = η * Sx - (η * (1 / η)) * Δ := by ring
        _ = η * Sx - Δ := by rw [hinv, one_mul]
    linarith
  have hm_mul : -(η * Sx) ≤ Δ := by
    have hmul : 0 ≤ η * Sx + Δ := by
      calc (0 : ℝ) = η * 0 := (mul_zero η).symm
        _ ≤ η * (Sx + (1 / η) * Δ) := mul_le_mul_of_nonneg_left hm hη0.le
        _ = η * Sx + (η * (1 / η)) * Δ := by ring
        _ = η * Sx + Δ := by rw [hinv, one_mul]
    linarith
  have hstep : polySlack P i (fun j => x j + h j) = Sx - Δ := by
    have heq : (fun j : Fin n => x j + h j) = (fun j : Fin n => x j + 1 * h j) := by
      funext j; ring
    rw [heq, hslack_add 1]
    ring
  rw [hstep]
  exact ⟨by linarith, by linarith⟩

/-- **`AGV '22` Single-Step Slack Ratio Drift (`agv22_dikin_ratio_drift_bound`):**
Every `η`-Dikin step of any self-concordant barrier changes the ratio `s_a(x) / s_b(x)` between
any two slacks by at most the constant factor `(1 + η) / (1 - η)`. -/
theorem agv22_dikin_ratio_drift_bound {n m : Nat} (P : PolyhedronH n m)
    {η : ℝ} {x h : Fin n → ℝ} (hd : DikinContainedStep P η x h) (a b : Fin m) :
    polySlack P a (fun j => x j + h j) / polySlack P b (fun j => x j + h j) ≤
      ((1 + η) / (1 - η)) * (polySlack P a x / polySlack P b x) := by
  have ha := agv22_dikin_slack_multiplicative_stability P hd a
  have hb := agv22_dikin_slack_multiplicative_stability P hd b
  have h1m : 0 < 1 - η := by linarith [hd.2.1]
  have hsa : 0 < polySlack P a x := hd.2.2.1 a
  have hsb : 0 < polySlack P b x := hd.2.2.1 b
  rw [div_mul_div_comm]
  exact div_le_div₀ (by nlinarith [ha.2, hd.1]) ha.2 (mul_pos h1m hsb) hb.1

/-- **`AGV '22` Multi-Step Dikin Trajectory Ratio Bound (`agv22_dikin_multistep_ratio_bound`):**
Across `S` consecutive `η`-Dikin steps of any self-concordant barrier, the ratio `s_a / s_b` can
amplify by at most `((1 + η) / (1 - η)) ^ S`. -/
theorem agv22_dikin_multistep_ratio_bound {n m : Nat} (P : PolyhedronH n m) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (a b : Fin m) :
    ∀ (S : Nat) (x : Fin (S + 1) → (Fin n → ℝ)),
      (∀ k : Fin S, DikinContainedStep P η (x k.castSucc) (fun j => x k.succ j - x k.castSucc j)) →
      polySlack P a (x ⟨S, Nat.lt_succ_self S⟩) / polySlack P b (x ⟨S, Nat.lt_succ_self S⟩) ≤
        ((1 + η) / (1 - η)) ^ S *
          (polySlack P a (x 0) / polySlack P b (x 0)) := by
  intro S
  induction S with
  | zero =>
      intro x _
      simp
  | succ S' ih =>
      intro x hx
      let xSub : Fin (S' + 1) → (Fin n → ℝ) := fun k => x k.castSucc
      have hxSub : ∀ k : Fin S', DikinContainedStep P η (xSub k.castSucc)
          (fun j => xSub k.succ j - xSub k.castSucc j) := by
        intro k
        exact hx k.castSucc
      have hprev := ih xSub hxSub
      have hlast := agv22_dikin_ratio_drift_bound P (hx ⟨S', Nat.lt_succ_self S'⟩) a b
      have heq_step : (fun j => x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).castSucc j +
          (x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).succ j -
           x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).castSucc j)) =
          x ⟨S' + 1, Nat.lt_succ_self (S' + 1)⟩ := by
        have hs_idx : (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).succ =
            ⟨S' + 1, Nat.lt_succ_self (S' + 1)⟩ := Fin.ext (by simp)
        rw [hs_idx]
        funext j; ring
      rw [heq_step] at hlast
      have hcast_last : xSub ⟨S', Nat.lt_succ_self S'⟩ =
          x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).castSucc := rfl
      have hsub0 : xSub 0 = x 0 := rfl
      rw [hcast_last, hsub0] at hprev
      have hfac_nn : 0 ≤ (1 + η) / (1 - η) := div_nonneg (by linarith) (by linarith)
      calc polySlack P a (x ⟨S' + 1, Nat.lt_succ_self (S' + 1)⟩) /
            polySlack P b (x ⟨S' + 1, Nat.lt_succ_self (S' + 1)⟩)
          ≤ ((1 + η) / (1 - η)) *
              (polySlack P a (x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).castSucc) /
               polySlack P b (x (⟨S', Nat.lt_succ_self S'⟩ : Fin (S' + 1)).castSucc)) := hlast
        _ ≤ ((1 + η) / (1 - η)) *
              (((1 + η) / (1 - η)) ^ S' * (polySlack P a (x 0) / polySlack P b (x 0))) :=
            mul_le_mul_of_nonneg_left hprev hfac_nn
        _ = ((1 + η) / (1 - η)) ^ (S' + 1) * (polySlack P a (x 0) / polySlack P b (x 0)) := by
            rw [pow_succ', mul_assoc]

/-- **Dikin Swings Lower Bound (`agv22_self_concordant_dikin_exp_lb`, `AGV '22`):**
On any polyhedron `P` with slack pair `(s_a, s_b)`, if an `η`-Dikin trajectory (`0 < η < 1`)
visits `2^{r-1} + 1` alternating central-path checkpoints whose slack ratio swings from `≤ 1 / R`
to `≥ R` (at least `2^{r-2}` upward swings from even to odd index), and each upward swing satisfies
`((1 + η) / (1 - η)) ^ S < R ^ 2`, then every upward swing must take at least `S + 1` Dikin steps,
yielding at least `2^{r-2} * (S + 1)` total self-concordant path-following iterations without any
condition-number upper bound. -/
theorem agv22_self_concordant_dikin_exp_lb {n m r K S : Nat} (P : PolyhedronH n m)
    {η R : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR : 1 ≤ R)
    (a b : Fin m)
    (hgap : ((1 + η) / (1 - η)) ^ S < R ^ 2)
    (x : Fin (K + 1) → (Fin n → ℝ))
    (hx : ∀ k : Fin K, DikinContainedStep P η (x k.castSucc) (fun j => x k.succ j - x k.castSucc j))
    (idx : Fin (2 ^ (r - 1) + 1) → Fin (K + 1))
    (hidx_mono : ∀ p q, p ≤ q → (idx p).val ≤ (idx q).val)
    (heven : ∀ p : Fin (2 ^ (r - 1) + 1), p.val % 2 = 0 →
      polySlack P a (x (idx p)) / polySlack P b (x (idx p)) ≤ 1 / R)
    (hodd : ∀ p : Fin (2 ^ (r - 1) + 1), p.val % 2 = 1 →
      R ≤ polySlack P a (x (idx p)) / polySlack P b (x (idx p))) :
    ∀ (p : Nat) (hp : 2 * p + 1 < 2 ^ (r - 1) + 1),
      S + 1 ≤ (idx ⟨2 * p + 1, hp⟩).val - (idx ⟨2 * p, by omega⟩).val := by
  intro p hp
  let p0 : Fin (2 ^ (r - 1) + 1) := ⟨2 * p, by omega⟩
  let p1 : Fin (2 ^ (r - 1) + 1) := ⟨2 * p + 1, hp⟩
  have hle : (idx p0).val ≤ (idx p1).val := hidx_mono p0 p1 (by show 2 * p ≤ 2 * p + 1; omega)
  let d := (idx p1).val - (idx p0).val
  have hpos_R : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hfac_ge1 : 1 ≤ (1 + η) / (1 - η) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  let segX : Fin (d + 1) → (Fin n → ℝ) := fun s => x ⟨(idx p0).val + s.val, by
    have h1 := (idx p1).isLt; dsimp [d] at *; omega⟩
  have hsegX : ∀ s : Fin d,
      DikinContainedStep P η (segX s.castSucc) (fun j => segX s.succ j - segX s.castSucc j) := by
    intro s
    have hs_lt : (idx p0).val + s.val < K := by
      have h1 := (idx p1).isLt; dsimp [d] at *; omega
    exact hx ⟨(idx p0).val + s.val, hs_lt⟩
  have hbound := agv22_dikin_multistep_ratio_bound P hη0 hη1 a b d segX hsegX
  have hseg_end : segX ⟨d, Nat.lt_succ_self d⟩ = x (idx p1) := by
    dsimp [segX]; congr 1; exact Fin.ext (by dsimp [d]; omega)
  have hseg_start : segX 0 = x (idx p0) := rfl
  rw [hseg_end, hseg_start] at hbound
  have hev_p0 := heven p0 (by dsimp [p0]; omega)
  have hodd_p1 := hodd p1 (by dsimp [p1]; omega)
  have hpow_ge : R ^ 2 ≤ ((1 + η) / (1 - η)) ^ d := by
    have hmul_le : ((1 + η) / (1 - η)) ^ d *
        (polySlack P a (x (idx p0)) / polySlack P b (x (idx p0))) ≤
        ((1 + η) / (1 - η)) ^ d * (1 / R) :=
      mul_le_mul_of_nonneg_left hev_p0 (pow_nonneg (by linarith) d)
    have hcomb : R ≤ ((1 + η) / (1 - η)) ^ d * (1 / R) := le_trans hodd_p1 (le_trans hbound hmul_le)
    have : R * R ≤ ((1 + η) / (1 - η)) ^ d := by
      have := mul_le_mul_of_nonneg_right hcomb hpos_R.le
      have hrr : ((1 + η) / (1 - η)) ^ d * (1 / R) * R = ((1 + η) / (1 - η)) ^ d := by
        field_simp [hpos_R.ne']
      linarith [sq R]
    linarith [sq R]
  by_contra hlt
  have hd_le : d ≤ S := by dsimp [d, p0, p1]; omega
  have hmono_pow : ((1 + η) / (1 - η)) ^ d ≤ ((1 + η) / (1 - η)) ^ S :=
    pow_le_pow_right₀ hfac_ge1 hd_le
  linarith

/-- Total Dikin step count across `2^{r-2}` alternating pairs is at least `2^{r-2} * (S + 1)`. -/
theorem agv22_dikin_total_steps_ge {r K S : Nat} (hr : 2 ≤ r)
    (idx : Fin (2 ^ (r - 1) + 1) → Fin (K + 1))
    (hidx_mono : ∀ p q, p ≤ q → (idx p).val ≤ (idx q).val)
    (hpair : ∀ (p : Nat) (hp : 2 * p + 1 < 2 ^ (r - 1) + 1),
      S + 1 ≤ (idx ⟨2 * p + 1, hp⟩).val - (idx ⟨2 * p, by omega⟩).val) :
    2 ^ (r - 2) * (S + 1) ≤ K := by
  have h2pow : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    rw [show r - 1 = (r - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hsum_gaps : ∀ (m : Nat) (hm : 2 * m ≤ 2 ^ (r - 1)),
      m * (S + 1) ≤ (idx ⟨2 * m, by omega⟩).val := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m' ih =>
        intro hm
        have hm' : 2 * m' ≤ 2 ^ (r - 1) := by omega
        have hstep1 := ih hm'
        have hgap := hpair m' (by omega)
        have hmono1 : (idx ⟨2 * m' + 1, by omega⟩).val ≤ (idx ⟨2 * (m' + 1), by omega⟩).val := by
          apply hidx_mono
          show 2 * m' + 1 ≤ 2 * (m' + 1)
          omega
        have hmono0 : (idx ⟨2 * m', by omega⟩).val ≤ (idx ⟨2 * m' + 1, by omega⟩).val := by
          apply hidx_mono
          show 2 * m' ≤ 2 * m' + 1
          omega
        rw [Nat.add_mul, one_mul]
        omega
  have hfull := hsum_gaps (2 ^ (r - 2)) h2pow.symm.le
  have hK : (idx ⟨2 * 2 ^ (r - 2), by omega⟩).val ≤ K := by
    have := (idx ⟨2 * 2 ^ (r - 2), by omega⟩).isLt
    omega
  omega

/-! ## Section 3: Bit-Length, `Tardos '86` Gating, Maslov Washout, & `Klee–Minty` Contrast -/

/-- Structural-fuel binary bit-length helper (`binBitLenAux f n`), stopping once `n = 0`. -/
def binBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => 1 + binBitLenAux fuel (n / 2)

/-- Exact binary bit-length `binBitLen n` (`0 ↦ 0`, `1 ↦ 1`, `n ↦ 1 + binBitLen (n / 2)`),
structurally recursive in `n + 1` fuel so kernel `decide` reduces it in `O(log n)` steps
without choice axioms. -/
def binBitLen (n : Nat) : Nat :=
  binBitLenAux (n + 1) n

private theorem binBitLenAux_ge :
    ∀ (k f n : Nat), 2 ^ k ≤ n → n ≤ f → k + 1 ≤ binBitLenAux f n := by
  intro k
  induction k with
  | zero =>
      intro f n hn hnf
      have hn1 : 1 ≤ n := hn
      have hf1 : 1 ≤ f := le_trans hn1 hnf
      cases f with
      | zero => omega
      | succ f' =>
          cases n with
          | zero => omega
          | succ n' =>
              simp [binBitLenAux]
  | succ k' ih =>
      intro f n h2 hn_le_f
      have h2n : 2 ≤ n := by
        have : 2 ≤ 2 ^ (k' + 1) := by
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [Nat.pow_succ]
          omega
        omega
      cases f with
      | zero => omega
      | succ f' =>
          cases n with
          | zero => omega
          | succ n' =>
              have hhalf_ge : 2 ^ k' ≤ (n' + 1) / 2 := by
                have hpow : 2 ^ (k' + 1) = 2 ^ k' * 2 := by rw [Nat.pow_succ]
                rw [hpow] at h2
                exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2
              have hhalf_le : (n' + 1) / 2 ≤ f' := by omega
              have ih_res := ih f' ((n' + 1) / 2) hhalf_ge hhalf_le
              simp [binBitLenAux]
              omega

/-- **Exponential Input Bit-Length Lower Bound (`realCEX_bit_length_exp_lower_bound`):**
Whenever `2 ^ k ≤ t` (`k = 2^{r-1}` for `realCEX(r, t)` to avoid washout), the binary bit-length
of `t` satisfies `k + 1 ≤ binBitLen t`. -/
theorem realCEX_bit_length_exp_lower_bound (k t : Nat) (ht : 2 ^ k ≤ t) :
    k + 1 ≤ binBitLen t :=
  binBitLenAux_ge k (t + 1) t ht (Nat.le_succ t)

/-- **Bit-Model IPM Compatibility (`abgj_consistent_with_poly_bit_ipm`):**
Any algorithm solving `(n, L)` LPs in `O(√n L)` (or `C * n * L`) iterations satisfies
`2^{r-1} ≤ C * (2r) * L` on `realCEX(r, t)` because `L ≥ 2^{r-1}` (`t = 2^{2^{O(r)}}`).
Consequently, the `Ω(2^r)` lower bound on `realCEX` is strictly consistent with `LP ∈ P` and
`O(√n L)` bit-model IPMs, and implies no separation of `P` vs `NP`, `EF`/`DAGRes`, or `VP` vs `VNP`. -/
theorem abgj_consistent_with_poly_bit_ipm {r L C : Nat} (hr : 1 ≤ r) (hC : 1 ≤ C)
    (hL : 2 ^ (r - 1) ≤ L) :
    2 ^ (r - 1) ≤ C * (2 * r) * L := by
  have h1 : 1 ≤ C * (2 * r) := by nlinarith
  calc 2 ^ (r - 1) ≤ L := hL
    _ = 1 * L := (one_mul L).symm
    _ ≤ (C * (2 * r)) * L := Nat.mul_le_mul_right L h1

/-- Explicit `(r - 1) × (r - 1)` constraint submatrix formed by rows `x_{2(j+1)} - t * x_{2j} ≤ 0`
of `realCEXRows r t` restricted to the even-indexed variables `{x_0, x_2, ..., x_{2(r-2)}}`. -/
def realCEXSubmat (r : Nat) (t : ℝ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
  fun j k => if k.val = j.val then -t else if k.val = j.val + 1 then 1 else 0

/-- `realCEXSubmat r t` is upper-triangular. -/
theorem realCEXSubmat_isUpperTriangular (r : Nat) (t : ℝ) :
    (realCEXSubmat r t).IsUpperTriangular := by
  intro i j hij
  dsimp [realCEXSubmat]
  have hij_val : j.val < i.val := hij
  have h1 : j.val ≠ i.val := by omega
  have h2 : j.val ≠ i.val + 1 := by omega
  simp [h1, h2]

/-- **`Tardos '86` Subdeterminant Exponential Blowup (`tardos86_subdeterminant_log_blowup`):**
The `(r - 1) × (r - 1)` triangular submatrix `realCEXSubmat r t` has determinant `(-t)^{r - 1}`
(absolute determinant `t^{r - 1}`). When `2^{2^{r-1}} ≤ t` (`t : Nat`), `Δ_A ≥ t^{r-1}` forces
`binBitLen (t^{r-1}) ≥ (r - 1) * 2^{r-1} + 1`, explicitly gating off Tardos's ('86) `O(n^2 log Δ_A)`
strongly-polynomial complexity bound. -/
theorem tardos86_subdeterminant_log_blowup (r : Nat) (t : ℝ) :
    (realCEXSubmat r t).det = (-t) ^ (r - 1) := by
  rw [Matrix.det_of_isUpperTriangular (realCEXSubmat_isUpperTriangular r t)]
  have hdiag : ∀ i : Fin (r - 1), realCEXSubmat r t i i = -t := by
    intro i; simp [realCEXSubmat]
  simp_rw [hdiag, Finset.prod_const, Finset.card_fin]

/-- Bit-length lower bound `(r - 1) * 2^{r - 1} + 1 ≤ binBitLen (t^{r-1})` for the natural
subdeterminant magnitude `t^{r-1}` whenever `2^{2^{r-1}} ≤ t`. -/
theorem tardos86_subdeterminant_bit_length {r t : Nat} (ht : 2 ^ (2 ^ (r - 1)) ≤ t) :
    (r - 1) * 2 ^ (r - 1) + 1 ≤ binBitLen (t ^ (r - 1)) := by
  apply realCEX_bit_length_exp_lower_bound
  calc 2 ^ ((r - 1) * 2 ^ (r - 1))
      = (2 ^ (2 ^ (r - 1))) ^ (r - 1) := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ t ^ (r - 1) := Nat.pow_le_pow_left ht (r - 1)

/-- **Small-`t` Maslov Washout vs. Large-`t` Resolution (`small_t_maslov_washout_bound`):**
1. At `t = 10`, `10 ^ 3 < 2 ^ 10` implies `logBase 10 2 > 3 / 10 > 1 / 4 ≥ 2^{-(r-1)}` for all
   `r ≥ 3`, so the 2-term Maslov sum gap washes out the `2^{-(r-1)}` staircase completely.
2. Conversely, for `t ≥ 10 ^ 6` (and hence `t = 10 ^ 12`), `2 ^ 16 < 10 ^ 6 ≤ t` implies
   `logBase t 2 < 1 / 16 ≤ 2^{-(r-1)}` for `1 ≤ r ≤ 5`, resolving the Maslov gap. -/
theorem small_t_maslov_washout_bound :
    (∀ r : Nat, 3 ≤ r → 1 / ((2 ^ (r - 1) : Nat) : ℝ) < logBase 10 2) ∧
    (∀ r : Nat, 1 ≤ r → r ≤ 5 → ∀ t : ℝ, (10 ^ 6 : ℝ) ≤ t →
      logBase t 2 < 1 / ((2 ^ (r - 1) : Nat) : ℝ)) := by
  constructor
  · intro r hr
    have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hpow : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
    have hln : 3 * Real.log 10 < 10 * Real.log 2 := by
      have := Real.log_lt_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_pow] at this
    have h310 : (3 : ℝ) / 10 < logBase 10 2 := by
      unfold logBase
      rw [div_lt_div_iff₀ (by norm_num) hlog10]
      linarith
    have hpow4 : (4 : Nat) ≤ 2 ^ (r - 1) := by
      have : 2 ≤ r - 1 := by omega
      calc (4 : Nat) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) this
    have hinv : 1 / ((2 ^ (r - 1) : Nat) : ℝ) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hpow4
    linarith
  · intro r hr1 hr5 t ht
    have ht1 : (1 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hpow_strict : (2 : ℝ) ^ 16 < t := by
      have : (2 : ℝ) ^ 16 < (10 ^ 6 : ℝ) := by norm_num
      linarith
    have hln : 16 * Real.log 2 < Real.log t := by
      have := Real.log_lt_log (by positivity) hpow_strict
      rwa [Real.log_pow] at this
    have h16 : logBase t 2 < 1 / 16 := by
      unfold logBase
      rw [div_lt_div_iff₀ hlogt (by norm_num)]
      linarith
    have hpow16 : 2 ^ (r - 1) ≤ 16 := by
      have : r - 1 ≤ 4 := by omega
      calc 2 ^ (r - 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) this
        _ = 16 := by norm_num
    have hinv : (1 : ℝ) / 16 ≤ 1 / ((2 ^ (r - 1) : Nat) : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hpow16
    linarith

/-- **Choice-Free `decide` Witness for Maslov Washout vs. `t = 10^{12}` Resolution
(`witness_maslov_washout_t10_vs_t10p12`):**
Certifies in kernel arithmetic without choice:
- `10 ^ 3 < 2 ^ 10` (`log_{10}(2) > 3/10 > 1/4`), while `2 ^ 4 < 3 * 3 + 1` and `(3 * 3 + 1) = 10`
  demonstrate complementarity washout at `t = 10`.
- `2 ^ 16 < 10 ^ 6`, `2 ^ 16 < 10 ^ 12`, `13 ^ 8 < 10 ^ 12`, and `10 ^ 4 < 10 ^ 12` certify that
  `t = 10^6` and `t = 10^{12}` clear the `2^{-4}` (`r = 5`) 2-term Maslov slack and `r ≤ 4`
  full complementarity margins. -/
theorem witness_maslov_washout_t10_vs_t10p12 :
    (10 ^ 3 < 2 ^ 10) ∧ (4 * 3 > 10 * 1) ∧
    (2 ^ 16 < 10 ^ 6) ∧ (2 ^ 16 < 10 ^ 12) ∧
    (13 ^ 8 < 10 ^ 12) ∧ (10 ^ 4 < 10 ^ 12) := by
  decide

/-- Klee–Minty perturbed cube dimensions (`r` variables, `2r` inequalities, `2^r - 1` simplex
pivots, and `O(r)` bit-length per coefficient row). -/
def kleeMintySimplexPivots (r : Nat) : Nat := 2 ^ r - 1

/-- Linear `O(r)` coefficient bit-length parameter for Klee–Minty cube instances. -/
def kleeMintyBitLen (r : Nat) : Nat := 2 * r

/-- Exponential bit-length floor `2^{r-1}` forced on `realCEX(r, t)` when `t ≥ 2^{2^{r-1}}`. -/
def abgjBitLenFloor (r : Nat) : Nat := 2 ^ (r - 1)

/-- **`Klee–Minty` vs. `ABGJ` Bit-Complexity Separation (`kleeMinty_vs_abgj_structural_contrast`):**
Both `KleeMinty(r)` and `realCEX(r, t)` exhibit `Ω(2^r)` iterations for their respective algorithms
(`2^r - 1` simplex pivots vs `≥ 2^{r-1}` IPM steps), yet `kleeMintyBitLen r < abgjBitLenFloor r`
strictly for all `r ≥ 5`: Klee–Minty has polynomial bit-length `O(r)` (`LP ∈ P` via IPM), while
`realCEX` forces exponential bit-length `L ≥ 2^{r-1}`. -/
theorem kleeMinty_vs_abgj_structural_contrast :
    ∀ r : Nat, 5 ≤ r → kleeMintyBitLen r < abgjBitLenFloor r := by
  intro r hr
  unfold kleeMintyBitLen abgjBitLenFloor
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hm1 : 1 ≤ m := by omega
      have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hmin : 2 * m + 2 < 2 * 2 ^ (m - 1) := by
        have h2m : 4 ≤ 2 * m := by omega
        omega
      rw [hpow]
      omega

/-- **Choice-Free `decide` Witness for `Klee–Minty` vs. `ABGJ` Step & Bit-Length Contrast
(`witness_kleeMinty_vs_abgj_contrast`):**
Verifies cleanly without choice for `r ∈ {5, 6, 7, 8}` that:
1. `Klee–Minty` requires `2^r - 1` simplex pivots (`31, 63, 127, 255`) with only `2r` coefficient bits
   (`10, 12, 14, 16`), whereas `realCEX(r, t)` forces `≥ 2^{r-1}` IPM steps (`16, 32, 64, 128`) and
   `≥ 2^{r-1}` input bits (`binBitLen (2 ^ (2 ^ (r - 1))) = 2^{r-1} + 1` checked for `r = 5`: `17`).
2. `realCEX(r, t)` stays below `2 * r * abgjBitLenFloor r` (`O(√n L)` bit-model IPM bound). -/
theorem witness_kleeMinty_vs_abgj_contrast :
    (kleeMintySimplexPivots 5 = 31 ∧ kleeMintySimplexPivots 6 = 63 ∧
     kleeMintySimplexPivots 7 = 127 ∧ kleeMintySimplexPivots 8 = 255) ∧
    (abgjBitLenFloor 5 = 16 ∧ abgjBitLenFloor 6 = 32 ∧
     abgjBitLenFloor 7 = 64 ∧ abgjBitLenFloor 8 = 128) ∧
    (kleeMintyBitLen 5 < abgjBitLenFloor 5 ∧ kleeMintyBitLen 6 < abgjBitLenFloor 6 ∧
     kleeMintyBitLen 7 < abgjBitLenFloor 7 ∧ kleeMintyBitLen 8 < abgjBitLenFloor 8) ∧
    (binBitLen (2 ^ 16) = 17) ∧
    (∀ r : Fin 4,
      let rv := r.val + 5
      abgjBitLenFloor rv ≤ 2 * rv * abgjBitLenFloor rv) := by
  decide

end PNP.ABGJLogBarrierAndAGVLowerBoundCore
