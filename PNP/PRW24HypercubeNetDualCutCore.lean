/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRW24ExactMaxCutTreeDimCore
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.IK10MomentMethodChernoffCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PRW '24 Module 2: LP Reductions (`Lemmas 3.5–3.7`) & Hypercube `ℓ₁` Net (`Lemma 3.8`, `App F`)

This module formalizes Sections 3.1–3.4 and Appendices F.3–F.6 of Orestis Plevrakis, Seyoon
Ragavan, and S. Matthew Weinberg, *On the Cut-Query Complexity of Approximating Max-Cut*,
*51st ICALP (2024)*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20
(`https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`):

1. **LP1, Matrix LP, & LP2 (`Section 3.1–3.3`, `App F.3–F.4`):**
   - `pm1Vec`, `matM`, `matDot`, `NearMaxCut`, `LP1Feasible`, `MatrixLPFeasible`, `LP2Feasible`.
   - `lem35_lp1_iff_matrixLP` and `lem36_lp2_implies_matrixLP`.
2. **Inline Dual Characterization (`Lemma 3.7`, `App F.5`):**
   - `lem37_lp_weak_duality`, `lem37_lp_strong_duality_strict`, and `lem37_lp_dual_l1_dist`
     proved directly from `ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` via `ℝ^{d+1}`
     cone homogenization and compactness of the hypercube slice.
3. **Hypercube `ℓ₁` Covering Lower Bound (`Lemma 3.8`, `Lemmas F.1–F.3`, `App F.6`):**
   - `lemF1_l1_packing_bound` using open `ℓ₁` balls, strict disjointness, and linear pullback
     to `MeasureTheory.volume` (`addHaar_smul_of_nonneg`).
   - `lemF2_hypercube_discrepancy_prob` via `ik10_hoeffding_two_sided` and natural `Real.log`.
   - `lemF3_hypercube_l1_ball_prob` via inline 1D `[0, 2]` Hoeffding MGF (`convexOn_exp` and
     `Real.cosh_le_exp_half_sq`).
   - `lem38_hypercube_not_covered` for all `n ≥ N₀`.

## References

- Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg (2024), *On the Cut-Query Complexity
  of Approximating Max-Cut*, *51st ICALP*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20,
  `https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PRW24HypercubeNetDualCutCore

open scoped BigOperators ENNReal Pointwise
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.IK10MomentMethodChernoffCore
open PNP.PRW24ExactMaxCutTreeDimCore

/-! ## Section 1: `±1` Cut Indicators, Matrix `M_S`, and `LP1` / Matrix LP / `LP2` -/

section LPReductions

/-- Scalar `±1` encoding of a Boolean value (`true ↦ 1`, `false ↦ -1`). -/
def pm1OfBool (b : Bool) : ℝ := if b then 1 else -1

/-- Vector `u_S ∈ {-1, 1}^n` associated with a vertex subset `S : Finset (Fin n)`. -/
def pm1Vec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else -1

/-- Vector `u_p ∈ {-1, 1}^n` associated with a Boolean signature `p : Fin n → Bool`. -/
def pm1VecOfBool {n : ℕ} (p : Fin n → Bool) : Fin n → ℝ :=
  fun i => pm1OfBool (p i)

/-- Vertex subset `{i : Fin n | p i = true}` whose `pm1Vec` equals `pm1VecOfBool p`. -/
def cutOfBoolVec {n : ℕ} (p : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i = true

/-- `pm1Vec (cutOfBoolVec p)` equals `pm1VecOfBool p`. -/
@[simp] theorem pm1Vec_cutOfBoolVec {n : ℕ} (p : Fin n → Bool) :
    pm1Vec (cutOfBoolVec p) = pm1VecOfBool p := by
  ext i
  simp [pm1Vec, cutOfBoolVec, pm1VecOfBool, pm1OfBool]

/-- Symmetric cut-indicator matrix `M_S = (1 1ᵀ - u_S u_Sᵀ) / 2 ∈ ℝ^{n × n}`. -/
noncomputable def matM {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin n → ℝ :=
  fun i j => (1 - pm1Vec S i * pm1Vec S j) / 2

/-- Frobenius inner product `⟨A, B⟩ = ∑ i j, A i j * B i j`. -/
def matDot {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Edge-slot dot product `∑ e : EdgeSlot n, u e * v e`. -/
noncomputable def edgeDot {n : ℕ} (u v : EdgeSlot n → ℝ) : ℝ :=
  ∑ e : EdgeSlot n, u e * v e

/-- Every diagonal entry of `matM S` is `0`. -/
@[simp] theorem matM_diag_zero {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    matM S i i = 0 := by
  unfold matM pm1Vec
  split_ifs <;> norm_num

/-- Symmetry of `matM S`. -/
theorem matM_symm {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    matM S i j = matM S j i := by
  unfold matM
  ring

/-- Off-diagonal entry `(i, j)` (`i < j`) of `matM S` equals the cut-crossing indicator of `S`. -/
theorem matM_eq_edgeCrosses {n : ℕ} (S : Finset (Fin n)) (e : EdgeSlot n) :
    matM S e.1.1 e.1.2 = (if edgeCrosses S e then 1 else 0) := by
  unfold matM pm1Vec edgeCrosses
  by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]

/-- Symmetric off-diagonal entry `(e.2, e.1)` of `matM S` also equals the cut-crossing
indicator of `S`. -/
theorem matM_eq_edgeCrosses_swap {n : ℕ} (S : Finset (Fin n)) (e : EdgeSlot n) :
    matM S e.1.2 e.1.1 = (if edgeCrosses S e then 1 else 0) := by
  rw [matM_symm]
  exact matM_eq_edgeCrosses S e

/-- Sum over all ordered pairs `(i, j)` of a zero-diagonal function equals the sum over
unordered pairs `e : EdgeSlot n` of `f e.1.1 e.1.2 + f e.1.2 e.1.1`. -/
theorem sum_ordered_pairs_eq_sum_edgeSlot {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hdiag : ∀ i : Fin n, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      ∑ e : EdgeSlot n, (f e.1.1 e.1.2 + f e.1.2 e.1.1) := by
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · simp [hdiag]
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp [hgt, hnot]
  have hprod : ∀ g : Fin n → Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) =
        ∑ e : EdgeSlot n, g e.1.1 e.1.2 := by
    intro g
    have hfilt : (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), g p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ e : EdgeSlot n, f e.1.2 e.1.1 := by
    calc (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0)
        = ∑ j : Fin n, ∑ i : Fin n, if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ e : EdgeSlot n, f e.1.2 e.1.1 := hprod (fun j i => f i j)
  rw [hsplit, hprod f, hswap, ← Finset.sum_add_distrib]

/-- **Definition 3.3 (`NearMaxCut`):** `C ⊆ Fin n` is a near-max cut if
`|(C.card : ℝ) - n / 2| ≤ √(n * log n)` (natural logarithm `Real.log`, `[PRW24-P2-3]`). -/
def NearMaxCut {n : ℕ} (C : Finset (Fin n)) : Prop :=
  |(C.card : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

/-- `∑ i, pm1Vec C i = 2 * C.card - n`. -/
theorem sum_pm1Vec {n : ℕ} (C : Finset (Fin n)) :
    (∑ i : Fin n, pm1Vec C i) = 2 * (C.card : ℝ) - (n : ℝ) := by
  calc ∑ i : Fin n, pm1Vec C i
      = ∑ i : Fin n, ((if i ∈ C then (2 : ℝ) else 0) - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold pm1Vec; split_ifs <;> norm_num
    _ = (∑ i : Fin n, if i ∈ C then (2 : ℝ) else 0) - (∑ _i : Fin n, (1 : ℝ)) := by
        simp only [Finset.sum_sub_distrib]
    _ = 2 * (C.card : ℝ) - (n : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Equivalence `NearMaxCut C ↔ |∑ i, pm1Vec C i| ≤ 2 * √(n * log n)`. -/
theorem nearMaxCut_iff_sum_pm1Vec {n : ℕ} (C : Finset (Fin n)) :
    NearMaxCut C ↔ |∑ i : Fin n, pm1Vec C i| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  unfold NearMaxCut
  rw [sum_pm1Vec, show 2 * (C.card : ℝ) - (n : ℝ) = 2 * ((C.card : ℝ) - (n : ℝ) / 2) by ring,
    abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  constructor <;> intro h <;> linarith

/-- Feasibility predicate for `LP1` (`Section 3.1`): `z ∈ ℝ^{EdgeSlot n}` satisfies
`zᵀ v_{Q_j} = 0` for all queries `j : Fin q` and `z ≥ -1`. -/
def LP1Feasible {n q : ℕ} (Q : Fin q → Finset (Fin n)) (z : EdgeSlot n → ℝ) : Prop :=
  (∀ j : Fin q, edgeDot z (cutSlotVec (Q j)) = 0) ∧ (∀ e : EdgeSlot n, -1 ≤ z e)

/-- Feasibility predicate for the Matrix LP (`Lemma 3.5`): `Z ∈ ℝ^{n × n}` satisfies
`⟨Z, M_{Q_j}⟩ = 0` for all `j : Fin q` and `Z ≥ -1`. -/
def MatrixLPFeasible {n q : ℕ} (Q : Fin q → Finset (Fin n)) (Z : Fin n → Fin n → ℝ) : Prop :=
  (∀ j : Fin q, matDot Z (matM (Q j)) = 0) ∧ (∀ i j : Fin n, -1 ≤ Z i j)

/-- Feasibility predicate for `LP2` (`Section 3.3`): `y ∈ ℝ^n` satisfies `yᵀ u_{Q_j} = 0` for all
`j : Fin q`, `yᵀ 1 = 0`, and `-1 ≤ y ≤ 1`. -/
def LP2Feasible {n q : ℕ} (Q : Fin q → Finset (Fin n)) (y : Fin n → ℝ) : Prop :=
  (∀ j : Fin q, (∑ i : Fin n, y i * pm1Vec (Q j) i) = 0) ∧
  (∑ i : Fin n, y i) = 0 ∧
  (∀ i : Fin n, |y i| ≤ 1)

/-- **Lemma 3.5 (`lem35_lp1_iff_matrixLP`, `App F.3`):** for any `C` and threshold `θ`, `LP1` has a
feasible point with `edgeDot z (cutSlotVec C) ≥ θ` iff the Matrix LP has a feasible point with
`matDot Z (matM C) ≥ 2 * θ`. -/
theorem lem35_lp1_iff_matrixLP {n q : ℕ} (Q : Fin q → Finset (Fin n))
    (C : Finset (Fin n)) (θ : ℝ) :
    (∃ z : EdgeSlot n → ℝ, LP1Feasible Q z ∧ θ ≤ edgeDot z (cutSlotVec C)) ↔
    (∃ Z : Fin n → Fin n → ℝ, MatrixLPFeasible Q Z ∧ 2 * θ ≤ matDot Z (matM C)) := by
  constructor
  · rintro ⟨z, hz, hobj⟩
    let Z : Fin n → Fin n → ℝ := fun i j =>
      if h : i = j then 0
      else if hlt : i < j then z ⟨(i, j), hlt⟩
      else z ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩
    have hdot : ∀ S : Finset (Fin n), matDot Z (matM S) = 2 * edgeDot z (cutSlotVec S) := by
      intro S
      unfold matDot
      rw [sum_ordered_pairs_eq_sum_edgeSlot _ (fun i => by simp [matM_diag_zero])]
      unfold edgeDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne1 : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      have hne2 : e.1.2 ≠ e.1.1 := hne1.symm
      have hnlt : ¬ e.1.2 < e.1.1 := not_lt.mpr e.2.le
      have hZ12 : Z e.1.1 e.1.2 = z e := by
        dsimp only [Z]
        simp only [hne1, ↓reduceDIte, e.2]
      have hZ21 : Z e.1.2 e.1.1 = z e := by
        dsimp only [Z]
        simp only [hne2, ↓reduceDIte, hnlt]
      rw [hZ12, hZ21, matM_eq_edgeCrosses, matM_eq_edgeCrosses_swap]
      unfold cutSlotVec
      ring
    refine ⟨Z, ⟨fun j => ?_, fun i j => ?_⟩, ?_⟩
    · rw [hdot (Q j), hz.1 j, mul_zero]
    · dsimp only [Z]
      split_ifs
      · norm_num
      · exact hz.2 _
      · exact hz.2 _
    · rw [hdot C]; linarith
  · rintro ⟨Z, hZ, hobj⟩
    let z : EdgeSlot n → ℝ := fun e => (Z e.1.1 e.1.2 + Z e.1.2 e.1.1) / 2
    have hdot : ∀ S : Finset (Fin n), edgeDot z (cutSlotVec S) = matDot Z (matM S) / 2 := by
      intro S
      unfold matDot
      rw [sum_ordered_pairs_eq_sum_edgeSlot _ (fun i => by simp [matM_diag_zero])]
      unfold edgeDot
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [matM_eq_edgeCrosses, matM_eq_edgeCrosses_swap]
      dsimp only [z, cutSlotVec]
      ring
    refine ⟨z, ⟨fun j => ?_, fun e => ?_⟩, ?_⟩
    · rw [hdot (Q j), hZ.1 j, zero_div]
    · dsimp only [z]
      linarith [hZ.2 e.1.1 e.1.2, hZ.2 e.1.2 e.1.1]
    · rw [hdot C]; linarith

/-- **Lemma 3.6 (`lem36_lp2_implies_matrixLP`, `App F.4`):** if `y` is `LP2`-feasible for `Q`
and attains `θ ≤ ∑ i, y i * pm1Vec C i` with `0 ≤ θ`, then `Z = -y yᵀ` is Matrix-LP-feasible
and attains `θ^2 / 2 ≤ matDot Z (matM C)`. -/
theorem lem36_lp2_implies_matrixLP {n q : ℕ} (Q : Fin q → Finset (Fin n))
    (C : Finset (Fin n)) {y : Fin n → ℝ} (hy : LP2Feasible Q y)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hobj : θ ≤ ∑ i : Fin n, y i * pm1Vec C i) :
    let Z : Fin n → Fin n → ℝ := fun i j => -(y i * y j)
    MatrixLPFeasible Q Z ∧ θ ^ 2 / 2 ≤ matDot Z (matM C) := by
  intro Z
  have hmat : ∀ S : Finset (Fin n),
      matDot Z (matM S) = (∑ i : Fin n, y i * pm1Vec S i) ^ 2 / 2 := by
    intro S
    unfold matDot Z matM
    have h1 : ∀ i j : Fin n,
        -(y i * y j) * ((1 - pm1Vec S i * pm1Vec S j) / 2) =
          (-(y i * y j) + (y i * pm1Vec S i) * (y j * pm1Vec S j)) / 2 := fun i j => by ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib]
    have hsum1 : (∑ i : Fin n, ∑ j : Fin n, -(y i * y j)) = -(∑ i : Fin n, y i) ^ 2 := by
      have hfac : (∑ i : Fin n, ∑ j : Fin n, y i * y j) = (∑ i : Fin n, y i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      calc (∑ i : Fin n, ∑ j : Fin n, -(y i * y j))
          = ∑ i : Fin n, -(∑ j : Fin n, y i * y j) := by
            simp only [Finset.sum_neg_distrib]
        _ = -∑ i : Fin n, ∑ j : Fin n, y i * y j := by simp only [Finset.sum_neg_distrib]
        _ = -(∑ i : Fin n, y i) ^ 2 := by rw [hfac]
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, (y i * pm1Vec S i) * (y j * pm1Vec S j)) =
        (∑ i : Fin n, y i * pm1Vec S i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hsum1, hsum2, hy.2.1]
    ring
  refine ⟨⟨fun j => ?_, fun i j => ?_⟩, ?_⟩
  · rw [hmat (Q j), hy.1 j]; norm_num
  · have hmul : |y i * y j| ≤ 1 := by
      rw [abs_mul]
      calc |y i| * |y j| ≤ 1 * |y j| := mul_le_mul_of_nonneg_right (hy.2.2 i) (abs_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hy.2.2 j) zero_le_one
        _ = 1 := one_mul 1
    have hle := (abs_le.mp hmul).2
    dsimp only [Z]
    linarith
  · rw [hmat C]
    have hsq : θ ^ 2 ≤ (∑ i : Fin n, y i * pm1Vec C i) ^ 2 := by nlinarith
    linarith

end LPReductions

/-! ## Section 2: Inline LP Duality via Cone Homogenization (`Lemma 3.7`, `App F.5`) -/

section LPDuality

/-- `ℓ₁` norm on `Fin d → ℝ`: `∑ j, |x j|`. -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |x j|

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (x j) (y j)

/-- Symmetry of `l1Norm (-x) = l1Norm x`. -/
@[simp] theorem l1Norm_neg {d : ℕ} (x : Fin d → ℝ) :
    l1Norm (-x) = l1Norm x := by
  unfold l1Norm
  simp [abs_neg]

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Homogeneity of `l1Norm`: `l1Norm (c • x) = |c| * l1Norm x`. -/
theorem l1Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by
  unfold l1Norm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [abs_mul]

/-- Subadditivity of `l1Norm (x - y)`. -/
theorem l1Norm_sub_le {d : ℕ} (x y z : Fin d → ℝ) :
    l1Norm (x - z) ≤ l1Norm (x - y) + l1Norm (y - z) := by
  have h := l1Norm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

/-- **Lemma 3.7 (Weak Duality):** if `z` is orthogonal to every generator in `W` and satisfies
`|z j| ≤ 1`, then for any vector `v ∈ Submodule.span ℝ (W : Set _)`, `∑ j, z j * w j ≤ l1Norm (v - w)`. -/
theorem lem37_lp_weak_duality {d : ℕ} (W : List (Fin d → ℝ)) (w z : Fin d → ℝ)
    (horth : ∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0)
    (hbox : ∀ j : Fin d, |z j| ≤ 1)
    {v : Fin d → ℝ} (hv : v ∈ Submodule.span ℝ {u | u ∈ W}) :
    (∑ j : Fin d, z j * w j) ≤ l1Norm (v - w) := by
  have hv_orth : (∑ j : Fin d, z j * v j) = 0 := by
    induction hv using Submodule.span_induction with
    | mem u hu => exact horth u hu
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin d, z j * (a * x j)
            = a * ∑ j : Fin d, z j * x j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hx, mul_zero]
  calc (∑ j : Fin d, z j * w j)
      = (∑ j : Fin d, z j * w j) - (∑ j : Fin d, z j * v j) := by rw [hv_orth, sub_zero]
    _ = ∑ j : Fin d, -(z j * (v j - w j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin d, |v j - w j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc -(z j * (v j - w j))
            ≤ |-(z j * (v j - w j))| := le_abs_self _
          _ = |z j| * |v j - w j| := by rw [abs_neg, abs_mul]
          _ ≤ 1 * |v j - w j| := mul_le_mul_of_nonneg_right (hbox j) (abs_nonneg _)
          _ = |v j - w j| := one_mul _

/-- Helper: append `a` as the `(d)`-th coordinate of `u : Fin d → ℝ`. -/
private def appendCoord {d : ℕ} (u : Fin d → ℝ) (a : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u a

private theorem vecDot_appendCoord {d : ℕ} (u v : Fin d → ℝ) (a b : ℝ) :
    vecDot (appendCoord u a) (appendCoord v b) =
      (∑ j : Fin d, u j * v j) + a * b := by
  unfold vecDot appendCoord
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Lemma 3.7 (Strict Strong Duality via Farkas):** if `t < l1Norm (v - w)` for every
`v ∈ span(W)`, then there exists feasible `z` with `t < ∑ j, z j * w j`. Proved directly from
`ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` in `ℝ^{d+1}`. -/
theorem lem37_lp_strong_duality_strict {d : ℕ} (W : List (Fin d → ℝ)) (w : Fin d → ℝ) {t : ℝ}
    (hlt : ∀ v ∈ Submodule.span ℝ {u | u ∈ W}, t < l1Norm (v - w)) :
    ∃ z : Fin d → ℝ,
      (∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0) ∧
      (∀ j : Fin d, |z j| ≤ 1) ∧
      t < (∑ j : Fin d, z j * w j) := by
  let gensW : List (Fin (d + 1) → ℝ) :=
    (W.map fun u => appendCoord u 0) ++ (W.map fun u => appendCoord (-u) 0)
  let gensBox : List (Fin (d + 1) → ℝ) :=
    (List.finRange d).flatMap fun j =>
      [appendCoord (Pi.single j 1) (-1), appendCoord (Pi.single j (-1)) (-1)]
  let gens : List (Fin (d + 1) → ℝ) := gensW ++ gensBox ++ [appendCoord 0 (-1)]
  let target : Fin (d + 1) → ℝ := appendCoord w (-t)
  have hnot_cone : ¬ InCone ℝ gens target := by
    intro hcone
    have hsplit : ∀ {y : Fin (d + 1) → ℝ}, InCone ℝ gens y →
        ∃ (v : Fin d → ℝ) (r l : Fin d → ℝ) (γ : ℝ),
          v ∈ Submodule.span ℝ {u | u ∈ W} ∧
          (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ l j) ∧ 0 ≤ γ ∧
          (∀ j, y j.castSucc = v j + r j - l j) ∧
          y (Fin.last d) = - (∑ j : Fin d, (r j + l j)) - γ := by
      intro y hy
      induction hy with
      | zero =>
          exact ⟨0, 0, 0, 0, Submodule.zero_mem _, fun _ => le_rfl, fun _ => le_rfl, le_rfl,
            fun _ => by simp, by simp⟩
      | add _ _ ih1 ih2 =>
          obtain ⟨v1, r1, l1, γ1, hv1, hr1, hl1, hγ1, h1c, h1l⟩ := ih1
          obtain ⟨v2, r2, l2, γ2, hv2, hr2, hl2, hγ2, h2c, h2l⟩ := ih2
          refine ⟨v1 + v2, r1 + r2, l1 + l2, γ1 + γ2,
            Submodule.add_mem _ hv1 hv2,
            fun j => add_nonneg (hr1 j) (hr2 j),
            fun j => add_nonneg (hl1 j) (hl2 j),
            add_nonneg hγ1 hγ2,
            fun j => ?_, ?_⟩
          · simp [h1c j, h2c j]; ring
          · simp [h1l, h2l, Finset.sum_add_distrib]; ring
      | @smul_mem c _ hc hg =>
          rcases List.mem_append.mp hg with hwb | hs
          · rcases List.mem_append.mp hwb with hw | hbox
            · rcases List.mem_append.mp hw with hwp | hwn
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwp
                refine ⟨c • u, 0, 0, 0, Submodule.smul_mem _ c (Submodule.subset_span hu),
                  fun _ => le_rfl, fun _ => le_rfl, le_rfl, fun j => ?_, ?_⟩
                · simp [appendCoord, Fin.snoc_castSucc]
                · simp [appendCoord, Fin.snoc_last]
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwn
                refine ⟨(-c) • u, 0, 0, 0, Submodule.smul_mem _ (-c) (Submodule.subset_span hu),
                  fun _ => le_rfl, fun _ => le_rfl, le_rfl, fun j => ?_, ?_⟩
                · simp [appendCoord, Fin.snoc_castSucc]
                · simp [appendCoord, Fin.snoc_last]
            · obtain ⟨j₀, _, hmem⟩ := List.mem_flatMap.mp hbox
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · refine ⟨0, Pi.single j₀ c, 0, 0, Submodule.zero_mem _,
                  fun j => by by_cases hj : j = j₀ <;> simp [hj, hc],
                  fun _ => le_rfl, le_rfl, fun j => ?_, ?_⟩
                · simp [appendCoord, Fin.snoc_castSucc]
                  by_cases hj : j = j₀ <;> simp [hj, Pi.single_apply]
                · simp [appendCoord, Fin.snoc_last, Finset.sum_pi_single]
              · refine ⟨0, 0, Pi.single j₀ c, 0, Submodule.zero_mem _,
                  fun _ => le_rfl,
                  fun j => by by_cases hj : j = j₀ <;> simp [hj, hc],
                  le_rfl, fun j => ?_, ?_⟩
                · simp [appendCoord, Fin.snoc_castSucc]
                  by_cases hj : j = j₀ <;> simp [hj, Pi.single_apply]
                · simp [appendCoord, Fin.snoc_last, Finset.sum_pi_single]
          · rcases List.mem_singleton.mp hs with rfl
            exact ⟨0, 0, 0, c, Submodule.zero_mem _, fun _ => le_rfl, fun _ => le_rfl, hc,
              fun j => by simp [appendCoord, Fin.snoc_castSucc],
              by simp [appendCoord, Fin.snoc_last]⟩
    obtain ⟨v, r, l, γ, hv, hr, hl, hγ, hc, hlast⟩ := hsplit hcone
    have hsum_abs : l1Norm (v - w) ≤ ∑ j : Fin d, (r j + l j) := by
      unfold l1Norm
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hc j
      simp only [target, appendCoord, Fin.snoc_castSucc] at hj
      have heq : (v - w) j = l j - r j := by
        dsimp only [Pi.sub_apply]
        linarith
      rw [heq]
      linarith [abs_sub_le_of_nonneg (hl j) (hr j)]
    have hlt_v := hlt v hv
    simp only [target, appendCoord, Fin.snoc_last] at hlast
    linarith
  have hex : ∃ ψ : Fin (d + 1) → ℝ,
      (∀ w ∈ gens, vecDot w ψ ≤ 0) ∧ 0 < vecDot target ψ := by
    by_contra hnone
    exact hnot_cone ((farkas_cone_dichotomy gens target).mpr hnone)
  obtain ⟨ψ, hψ_le, hψ_pos⟩ := hex
  let z' : Fin d → ℝ := fun j => ψ j.castSucc
  let s : ℝ := ψ (Fin.last d)
  have hψ_eq : ψ = appendCoord z' s := by
    ext idx
    refine Fin.lastCases ?_ (fun j => ?_) idx
    · simp [s, appendCoord, Fin.snoc_last]
    · simp [z', appendCoord, Fin.snoc_castSucc]
  have hs_nn : 0 ≤ s := by
    have hmem : appendCoord (0 : Fin d → ℝ) (-1) ∈ gens := by
      simp [gens]
    have hle := hψ_le _ hmem
    rw [hψ_eq, vecDot_appendCoord] at hle
    simp at hle
    linarith
  have hz'_box : ∀ j : Fin d, |z' j| ≤ s := by
    intro j
    have hm1 : appendCoord (Pi.single j (1 : ℝ)) (-1) ∈ gens := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩
    have hm2 : appendCoord (Pi.single j (-1 : ℝ)) (-1) ∈ gens := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩
    have h1 := hψ_le _ hm1
    have h2 := hψ_le _ hm2
    have hsingle : ∀ a : ℝ, (∑ j₁ : Fin d, Pi.single (M := fun _ => ℝ) j a j₁ * z' j₁) = a * z' j :=
      fun a => by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hk; exact absurd (Finset.mem_univ j) hk
    rw [hψ_eq, vecDot_appendCoord, hsingle 1] at h1
    rw [hψ_eq, vecDot_appendCoord, hsingle (-1)] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne hs_nn ?_
    intro hs0
    have hz0 : ∀ j, z' j = 0 := fun j => by
      have := hz'_box j
      rw [← hs0] at this
      exact abs_nonpos_iff.mp this
    rw [hψ_eq, vecDot_appendCoord] at hψ_pos
    simp [hz0, ← hs0] at hψ_pos
  let z : Fin d → ℝ := fun j => z' j / s
  refine ⟨z, fun u hu => ?_, fun j => ?_, ?_⟩
  · have hm1 : appendCoord u 0 ∈ gens :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨u, hu, rfl⟩)))
    have hm2 : appendCoord (-u) 0 ∈ gens :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨u, hu, rfl⟩)))
    have h1 := hψ_le _ hm1
    have h2 := hψ_le _ hm2
    rw [hψ_eq, vecDot_appendCoord] at h1 h2
    simp only [mul_zero, add_zero, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h1 h2
    have hsum0 : (∑ j : Fin d, u j * z' j) = 0 := by linarith
    calc ∑ j : Fin d, z j * u j
        = (∑ j : Fin d, u j * z' j) / s := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [z]; ring
      _ = 0 := by rw [hsum0, zero_div]
  · dsimp only [z]
    rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_one hs_pos).mpr (hz'_box j)
  · rw [hψ_eq, vecDot_appendCoord] at hψ_pos
    have hmul : t * s < ∑ j : Fin d, w j * z' j := by linarith
    have hdiv : t < (∑ j : Fin d, w j * z' j) / s := (lt_div_iff₀ hs_pos).mpr hmul
    calc t < (∑ j : Fin d, w j * z' j) / s := hdiv
      _ = ∑ j : Fin d, z j * w j := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [z]; ring
where
  abs_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith

/-- **Lemma 3.7 (`lem37_lp_dual_l1_dist`, `App F.5`):** the maximum of `zᵀ w` over
`{z | (∀ u ∈ W, zᵀ u = 0) ∧ ∀ j, |z j| ≤ 1}` equals `sInf {l1Norm (v - w) | v ∈ span(W)}`
and is attained by a feasible `z*`. -/
theorem lem37_lp_dual_l1_dist {d : ℕ} (W : List (Fin d → ℝ)) (w : Fin d → ℝ) :
    let K : Set (Fin d → ℝ) :=
      {z | (∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0) ∧ ∀ j : Fin d, |z j| ≤ 1}
    let opt := sInf {r : ℝ | ∃ v ∈ Submodule.span ℝ {u | u ∈ W}, r = l1Norm (v - w)}
    ∃ zStar ∈ K,
      (∑ j : Fin d, zStar j * w j) = opt ∧
      ∀ z ∈ K, (∑ j : Fin d, z j * w j) ≤ opt := by
  intro K opt
  let S : Set ℝ := {r : ℝ | ∃ v ∈ Submodule.span ℝ {u | u ∈ W}, r = l1Norm (v - w)}
  have hS_ne : S.Nonempty := ⟨l1Norm (0 - w), 0, Submodule.zero_mem _, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact l1Norm_nonneg _⟩
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {z : Fin d → ℝ | ∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0} := by
      have hpre : {z : Fin d → ℝ | ∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0} =
          ⋂ u ∈ W, {z : Fin d → ℝ | (∑ j : Fin d, z j * u j) = 0} := by
        ext z; simp
      rw [hpre]
      refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
      have hcont : Continuous fun z : Fin d → ℝ => ∑ j : Fin d, z j * u j :=
        continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
      exact isClosed_eq hcont continuous_const
    have hK_eq : K =
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 : ℝ) 1) ∩
        {z : Fin d → ℝ | ∀ u ∈ W, (∑ j : Fin d, z j * u j) = 0} := by
      ext z
      simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left, Set.mem_ofPred_eq, abs_le]
      tauto
    rw [hK_eq]
    exact hbox.inter_right hclosed
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hobj_cont : ContinuousOn (fun z : Fin d → ℝ => ∑ j : Fin d, z j * w j) K :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousOn
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := hK_compact.exists_isMaxOn hK_ne hobj_cont
  have hle_opt : ∀ z ∈ K, (∑ j : Fin d, z j * w j) ≤ opt := by
    intro z hz
    refine le_csInf hS_ne ?_
    rintro _ ⟨v, hv, rfl⟩
    exact lem37_lp_weak_duality W w z hz.1 hz.2 hv
  have hge_opt : opt ≤ ∑ j : Fin d, zStar j * w j := by
    refine le_of_forall_lt fun t ht => ?_
    have hstrict : ∀ v ∈ Submodule.span ℝ {u | u ∈ W}, t < l1Norm (v - w) := fun v hv =>
      lt_of_lt_of_le ht (csInf_le hS_bdd ⟨v, hv, rfl⟩)
    obtain ⟨z, hz1, hz2, htz⟩ := lem37_lp_strong_duality_strict W w hstrict
    exact lt_of_lt_of_le htz (hzStar_max ⟨hz1, hz2⟩)
  exact ⟨zStar, hzStar_mem, le_antisymm (hle_opt zStar hzStar_mem) hge_opt, hle_opt⟩

end LPDuality

/-! ## Section 3: Hypercube `ℓ₁` Packing, Volume Bound (`Lem F.1`), & Concentration (`Lem F.2–F.3`, `Lem 3.8`) -/

section HypercubeNet

/-- Open `ℓ₁` ball of radius `r` in `Fin n → ℝ`: `{x | l1Norm x < r}`. -/
def openL1Ball {n : ℕ} (r : ℝ) : Set (Fin n → ℝ) :=
  {x | l1Norm x < r}

/-- Closed `ℓ₁` ball of radius `r` in `Fin n → ℝ`: `{x | l1Norm x ≤ r}`. -/
def closedL1Ball {n : ℕ} (r : ℝ) : Set (Fin n → ℝ) :=
  {x | l1Norm x ≤ r}

/-- Set of balanced-cut `±1` vectors `H' = {p : Fin n → Bool | |∑ j, pm1OfBool (p j)| ≤ 2 √(n log n)}`. -/
noncomputable def balancedHypercube {n : ℕ} : Finset (Fin n → Bool) :=
  Finset.univ.filter fun p => |∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

/-- **Lemma F.1 (`lemF1_l1_packing_bound`, `App F.6`):** for any subspace `D : Submodule ℝ (Fin n → ℝ)`,
`ε > 0`, `λ > 0` with `λ ≤ 2 * (1 + ε)` (and `1 + ε - λ / 2 ≥ 0`), any `(2 * λ * n)`-separated
`Finset` `P` inside `closedL1Ball ((1 + ε) * n) ∩ D` satisfies
`(P.card : ℝ) ≤ (2 * (1 + ε) / λ) ^ Module.finrank ℝ D`. -/
theorem lemF1_l1_packing_bound {n : ℕ} (hn : 0 < n) (D : Submodule ℝ (Fin n → ℝ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hlam_le : lam ≤ 2 * (1 + ε))
    (P : Finset (Fin n → ℝ))
    (hP_sub : ∀ x ∈ P, x ∈ closedL1Ball ((1 + ε) * (n : ℝ)) ∧ x ∈ D)
    (hP_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * (lam * (n : ℝ)) ≤ l1Norm (x - y)) :
    (P.card : ℝ) ≤ (2 * (1 + ε) / lam) ^ Module.finrank ℝ D := by
  let d : ℕ := Module.finrank ℝ D
  let r : ℝ := lam * (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < r := mul_pos hlam hn_pos
  have h1e_pos : 0 < 1 + ε := by linarith
  have h21e_lam : 1 ≤ 2 * (1 + ε) / lam := (one_le_div hlam).mpr hlam_le
  by_cases hd0 : d = 0
  · have hsub : Subsingleton D := Module.finrank_zero_iff.mp hd0
    have hcard_le1 : P.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have hxD : (⟨x, (hP_sub x hx).2⟩ : D) = ⟨y, (hP_sub y hy).2⟩ := Subsingleton.elim _ _
      exact congrArg Subtype.val hxD
    change (P.card : ℝ) ≤ (2 * (1 + ε) / lam) ^ d
    rw [hd0, pow_zero]
    exact_mod_cast hcard_le1
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let b := Module.finBasis ℝ D
    let Φ : (Fin d → ℝ) ≃ₗ[ℝ] D := b.equivFun.symm
    let ι : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) := D.subtype.comp Φ.toLinearMap
    have hι_inj : Function.Injective ι := Subtype.val_injective.comp Φ.injective
    have hι_ker : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.mpr hι_inj
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective ι hι_ker
    have hι_cont : Continuous ι := ι.continuous_of_finiteDimensional
    have hl1_cont : Continuous (fun u : Fin d → ℝ => l1Norm (ι u)) :=
      continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hι_cont).abs
    let unitOpenD : Set (Fin d → ℝ) := {u | l1Norm (ι u) < 1}
    let scaleSet : ℝ → Set (Fin d → ℝ) := fun t => {u | l1Norm (ι u) < t}
    let scaledClD : Set (Fin d → ℝ) := {u | l1Norm (ι u) ≤ (1 + ε) * (n : ℝ)}
    have hscale_eq : ∀ t : ℝ, 0 < t → scaleSet t = t • unitOpenD := by
      intro t ht
      ext u
      constructor
      · intro hu
        refine ⟨t⁻¹ • u, ?_, by simp [ht.ne']⟩
        change l1Norm (ι (t⁻¹ • u)) < 1
        rw [ι.map_smul, l1Norm_smul, abs_of_pos (inv_pos.mpr ht)]
        have hu' : l1Norm (ι u) < t := hu
        exact (inv_mul_lt_one₀ ht).mpr (by simpa [mul_comm] using hu')
      · rintro ⟨v, hv, rfl⟩
        change l1Norm (ι (t • v)) < t
        rw [ι.map_smul, l1Norm_smul, abs_of_pos ht]
        calc t * l1Norm (ι v) < t * 1 := mul_lt_mul_of_pos_left hv ht
          _ = t := mul_one t
    have hunit_open : IsOpen unitOpenD := isOpen_lt hl1_cont continuous_const
    have hunit_meas : MeasurableSet unitOpenD := hunit_open.measurableSet
    have hunit_pos : 0 < MeasureTheory.volume unitOpenD := by
      let C : ℝ := (∑ i : Fin d, l1Norm (ι (Pi.single i 1))) + 1
      have hC_pos : 0 < C := by
        have hnn : 0 ≤ ∑ i : Fin d, l1Norm (ι (Pi.single i 1)) :=
          Finset.sum_nonneg fun i _ => l1Norm_nonneg _
        linarith
      let δ : ℝ := 1 / (2 * C)
      have hδ_pos : 0 < δ := by positivity
      let box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Ioo (-δ) δ
      have hbox_sub : box ⊆ unitOpenD := by
        intro u hu
        have hu_le : ∀ i : Fin d, |u i| ≤ δ := fun i => by
          have hi := hu i (Set.mem_univ i)
          exact (abs_lt.mpr hi).le
        have hdecomp : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hbd : l1Norm (ι u) ≤ ∑ i : Fin d, |u i| * l1Norm (ι (Pi.single i 1)) := by
          conv_lhs => rw [hdecomp, map_sum]
          have hsum_bd : ∀ s : Finset (Fin d),
              l1Norm (∑ i ∈ s, ι (u i • Pi.single i (1 : ℝ))) ≤
                ∑ i ∈ s, |u i| * l1Norm (ι (Pi.single i 1)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [l1Norm]
            | @insert i s' hi ih =>
                rw [Finset.sum_insert hi, Finset.sum_insert hi]
                refine (l1Norm_add_le _ _).trans ?_
                have hsmul : l1Norm (ι (u i • Pi.single i (1 : ℝ))) =
                    |u i| * l1Norm (ι (Pi.single i (1 : ℝ))) := by
                  rw [ι.map_smul, l1Norm_smul]
                linarith
          exact hsum_bd Finset.univ
        have hbd2 : (∑ i : Fin d, |u i| * l1Norm (ι (Pi.single i 1))) ≤ δ * (C - 1) := by
          calc (∑ i : Fin d, |u i| * l1Norm (ι (Pi.single i 1)))
              ≤ ∑ i : Fin d, δ * l1Norm (ι (Pi.single i 1)) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu_le i) (l1Norm_nonneg _)
            _ = δ * ∑ i : Fin d, l1Norm (ι (Pi.single i 1)) := (Finset.mul_sum _ _ _).symm
            _ = δ * (C - 1) := by dsimp only [C]; ring
        have hlt1 : δ * (C - 1) < 1 := by
          dsimp only [δ]
          have : (C - 1) / (2 * C) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          linarith [show (1 / (2 * C)) * (C - 1) = (C - 1) / (2 * C) by ring]
        exact lt_of_le_of_lt (le_trans hbd hbd2) hlt1
      have hvol_box : 0 < MeasureTheory.volume box := by
        rw [Real.volume_pi_Ioo]
        simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [pos_iff_ne_zero, ne_eq, pow_eq_zero_iff hd0, ENNReal.ofReal_eq_zero]
        linarith
      exact lt_of_lt_of_le hvol_box (MeasureTheory.measure_mono hbox_sub)
    have hunit_lt_top : MeasureTheory.volume unitOpenD < ⊤ := by
      let M : ℝ := (∑ j : Fin d, ∑ k : Fin n, |Ψ (Pi.single k 1) j|) + 1
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ j : Fin d, ∑ k : Fin n, |Ψ (Pi.single k 1) j| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      let bigBox : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Icc (-M) M
      have hsub_big : unitOpenD ⊆ bigBox := by
        intro u hu j _
        have hΨu : u = Ψ (ι u) := (LinearMap.ext_iff.mp hΨ u).symm
        have hι_decomp : ι u = ∑ k : Fin n, (ι u) k • Pi.single k (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hu_j : u j = ∑ k : Fin n, (ι u) k * Ψ (Pi.single k 1) j := by
          calc u j = Ψ (ι u) j := congrFun hΨu j
            _ = Ψ (∑ k : Fin n, (ι u) k • Pi.single k (1 : ℝ)) j := by rw [← hι_decomp]
            _ = (∑ k : Fin n, (ι u) k • Ψ (Pi.single k 1)) j := by simp [map_sum, map_smul]
            _ = ∑ k : Fin n, (ι u) k * Ψ (Pi.single k 1) j := by
                simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have habs_j : |u j| ≤ M := by
          calc |u j| = |∑ k : Fin n, (ι u) k * Ψ (Pi.single k 1) j| := by rw [hu_j]
            _ ≤ ∑ k : Fin n, |(ι u) k * Ψ (Pi.single k 1) j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k : Fin n, |(ι u) k| * |Ψ (Pi.single k 1) j| := by simp_rw [abs_mul]
            _ ≤ ∑ k : Fin n, l1Norm (ι u) * |Ψ (Pi.single k 1) j| := by
                refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact Finset.single_le_sum (f := fun m : Fin n => |(ι u) m|)
                  (fun m _ => abs_nonneg ((ι u) m)) (Finset.mem_univ k)
            _ ≤ ∑ k : Fin n, 1 * |Ψ (Pi.single k 1) j| := by
                refine Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_right (le_of_lt hu) (abs_nonneg _)
            _ = ∑ k : Fin n, |Ψ (Pi.single k 1) j| := by simp
            _ ≤ ∑ j' : Fin d, ∑ k : Fin n, |Ψ (Pi.single k 1) j'| :=
                Finset.single_le_sum (f := fun j' : Fin d => ∑ k : Fin n, |Ψ (Pi.single k 1) j'|)
                  (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.mem_univ j)
            _ ≤ M := by dsimp only [M]; linarith
        exact Set.mem_Icc.mpr (abs_le.mp habs_j)
      have hvol_big : MeasureTheory.volume bigBox < ⊤ := by
        have hpi := MeasureTheory.volume_pi_pi (fun _ : Fin d => Set.Icc (-M) M)
        change MeasureTheory.volume bigBox < ⊤
        rw [show bigBox = Set.univ.pi (fun _ : Fin d => Set.Icc (-M) M) from rfl, hpi]
        exact ENNReal.prod_lt_top fun _ _ => by simp
      exact lt_of_le_of_lt (MeasureTheory.measure_mono hsub_big) hvol_big
    have hvol_unit_ne0 : MeasureTheory.volume unitOpenD ≠ 0 := hunit_pos.ne'
    have hvol_unit_ne_top : MeasureTheory.volume unitOpenD ≠ ⊤ := hunit_lt_top.ne
    let preimageBall : (Fin d → ℝ) → ℝ → Set (Fin d → ℝ) := fun c rad =>
      {u | l1Norm (ι u - ι c) < rad}
    have hpre_eq : ∀ c : Fin d → ℝ, ∀ rad : ℝ, 0 < rad →
        preimageBall c rad = (c + ·) '' (rad • unitOpenD) := by
      intro c rad hrad
      rw [← hscale_eq rad hrad]
      ext u
      simp only [preimageBall, scaleSet, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hu
        refine ⟨u - c, ?_, by abel⟩
        simpa [map_sub] using hu
      · rintro ⟨v, hv, rfl⟩
        simpa [map_add] using hv
    have hvol_ball : ∀ c : Fin d → ℝ, ∀ rad : ℝ, 0 < rad →
        MeasureTheory.volume (preimageBall c rad) =
          ENNReal.ofReal (rad ^ d) * MeasureTheory.volume unitOpenD := by
      intro c rad hrad
      rw [hpre_eq c rad hrad, Set.image_add_left, MeasureTheory.measure_preimage_add,
        MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hrad.le unitOpenD,
        Module.finrank_fin_fun]
    have hfin_disj :
        (P : Set (Fin n → ℝ)).PairwiseDisjoint
          (fun x => {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)}) := by
      intro x hx y hy hxy
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro u ⟨hux, _⟩ ⟨huy, _⟩
      have hsep := hP_sep x hx y hy hxy
      have htri : l1Norm (x - y) ≤ l1Norm (ι u - x) + l1Norm (ι u - y) := by
        calc l1Norm (x - y) = l1Norm ((x - ι u) + (ι u - y)) := by rw [sub_add_sub_cancel]
          _ ≤ l1Norm (x - ι u) + l1Norm (ι u - y) := l1Norm_add_le _ _
          _ = l1Norm (ι u - x) + l1Norm (ι u - y) := by
              rw [show x - ι u = -(ι u - x) by abel, l1Norm_neg]
      linarith
    have hmeas_piece : ∀ x : Fin n → ℝ,
        MeasurableSet {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)} := by
      intro x
      have h1 : Continuous fun u : Fin d → ℝ => l1Norm (ι u - x) :=
        continuous_finsetSum _ fun j _ => (((continuous_apply j).comp hι_cont).sub continuous_const).abs
      exact (isOpen_lt h1 continuous_const).measurableSet.inter
        (isOpen_lt hl1_cont continuous_const).measurableSet
    have hsub_tot : (⋃ x ∈ P,
        {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)}) ⊆
        scaleSet ((1 + ε) * (n : ℝ)) := by
      intro u hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      obtain ⟨_, _, _, hu2⟩ := hu
      exact hu2
    have hsum_le_tot :
        ∑ x ∈ P, MeasureTheory.volume
          {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)} ≤
          MeasureTheory.volume (scaleSet ((1 + ε) * (n : ℝ))) := by
      rw [← MeasureTheory.measure_biUnion_finset hfin_disj (fun x _ => hmeas_piece x)]
      exact MeasureTheory.measure_mono hsub_tot
    have hpiece_lb : ∀ x ∈ P,
        MeasureTheory.volume (preimageBall 0 (r / 2)) ≤
          MeasureTheory.volume
            {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)} := by
      intro x hx
      let targetNorm : ℝ := (1 + ε - lam / 2) * (n : ℝ)
      have ht_nn : 0 ≤ targetNorm := by
        dsimp only [targetNorm]
        have : 0 ≤ 1 + ε - lam / 2 := by linarith
        exact mul_nonneg this hn_pos.le
      let xD : D := ⟨x, (hP_sub x hx).2⟩
      let yVec : Fin n → ℝ :=
        if l1Norm x ≤ targetNorm then x else (targetNorm / l1Norm x) • x
      have hy_in_D : yVec ∈ D := by
        dsimp only [yVec]
        split_ifs
        · exact (hP_sub x hx).2
        · exact D.smul_mem _ (hP_sub x hx).2
      let yPre : Fin d → ℝ := Φ.symm ⟨yVec, hy_in_D⟩
      have hι_yPre : ι yPre = yVec := by
        change (Φ yPre : Fin n → ℝ) = yVec
        simp [yPre]
      have hy_norm : l1Norm yVec ≤ targetNorm := by
        dsimp only [yVec]
        split_ifs with hle
        · exact hle
        · have hx_pos : 0 < l1Norm x := lt_of_le_of_lt ht_nn (not_le.mp hle)
          rw [l1Norm_smul, abs_of_nonneg (div_nonneg ht_nn hx_pos.le),
            div_mul_cancel₀ _ hx_pos.ne']
      have hy_diff : l1Norm (yVec - x) ≤ r / 2 := by
        dsimp only [yVec]
        split_ifs with hle
        · simp [l1Norm]; linarith
        · have hx_pos : 0 < l1Norm x := lt_of_le_of_lt ht_nn (not_le.mp hle)
          have hx_ub : l1Norm x ≤ (1 + ε) * (n : ℝ) := (hP_sub x hx).1
          have hfac : targetNorm / l1Norm x - 1 ≤ 0 := by
            rw [sub_nonpos, div_le_one hx_pos]
            exact le_of_lt (not_le.mp hle)
          rw [show (targetNorm / l1Norm x) • x - x = (targetNorm / l1Norm x - 1) • x by
            rw [sub_smul, one_smul]]
          rw [l1Norm_smul, abs_of_nonpos hfac]
          calc -(targetNorm / l1Norm x - 1) * l1Norm x
              = (1 - targetNorm / l1Norm x) * l1Norm x := by ring
            _ = l1Norm x - targetNorm := by field_simp [hx_pos.ne']
            _ ≤ (1 + ε) * (n : ℝ) - targetNorm := by linarith
            _ = r / 2 := by dsimp only [targetNorm, r]; ring
      have hsub_y : preimageBall yPre (r / 2) ⊆
          {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)} := by
        intro u hu
        have hu' : l1Norm (ι u - yVec) < r / 2 := by
          simpa [preimageBall, map_sub, hι_yPre] using hu
        refine ⟨?_, ?_⟩
        · calc l1Norm (ι u - x)
              = l1Norm ((ι u - yVec) + (yVec - x)) := by rw [sub_add_sub_cancel]
            _ ≤ l1Norm (ι u - yVec) + l1Norm (yVec - x) := l1Norm_add_le _ _
            _ < r / 2 + r / 2 := by linarith
            _ = r := add_halves r
        · calc l1Norm (ι u)
              = l1Norm (yVec + (ι u - yVec)) := by rw [add_sub_cancel]
            _ ≤ l1Norm yVec + l1Norm (ι u - yVec) := l1Norm_add_le _ _
            _ < targetNorm + r / 2 := by linarith
            _ = (1 + ε) * (n : ℝ) := by dsimp only [targetNorm, r]; ring
      have hvol_eq : MeasureTheory.volume (preimageBall yPre (r / 2)) =
          MeasureTheory.volume (preimageBall 0 (r / 2)) := by
        rw [hvol_ball yPre (r / 2) (by linarith), hvol_ball 0 (r / 2) (by linarith)]
      rw [← hvol_eq]
      exact MeasureTheory.measure_mono hsub_y
    have hcard_mul :
        (P.card : ℝ≥0∞) * MeasureTheory.volume (preimageBall 0 (r / 2)) ≤
          MeasureTheory.volume (scaleSet ((1 + ε) * (n : ℝ))) := by
      calc (P.card : ℝ≥0∞) * MeasureTheory.volume (preimageBall 0 (r / 2))
          = ∑ _x ∈ P, MeasureTheory.volume (preimageBall 0 (r / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ P, MeasureTheory.volume
              {u : Fin d → ℝ | l1Norm (ι u - x) < r ∧ l1Norm (ι u) < (1 + ε) * (n : ℝ)} :=
            Finset.sum_le_sum hpiece_lb
        _ ≤ MeasureTheory.volume (scaleSet ((1 + ε) * (n : ℝ))) := hsum_le_tot
    rw [hvol_ball 0 (r / 2) (by linarith)] at hcard_mul
    have hvol_tot : MeasureTheory.volume (scaleSet ((1 + ε) * (n : ℝ))) =
        ENNReal.ofReal (((1 + ε) * (n : ℝ)) ^ d) * MeasureTheory.volume unitOpenD := by
      rw [hscale_eq ((1 + ε) * (n : ℝ)) (mul_pos h1e_pos hn_pos),
        MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume
          (mul_pos h1e_pos hn_pos).le unitOpenD,
        Module.finrank_fin_fun]
    rw [hvol_tot] at hcard_mul
    have hcard_enn :
        (P.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) ≤
          ENNReal.ofReal (((1 + ε) * (n : ℝ)) ^ d) := by
      have hmul' :
          ((P.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d)) * MeasureTheory.volume unitOpenD ≤
            ENNReal.ofReal (((1 + ε) * (n : ℝ)) ^ d) * MeasureTheory.volume unitOpenD := by
        simpa [mul_assoc] using hcard_mul
      exact (ENNReal.mul_le_mul_iff_left hvol_unit_ne0 hvol_unit_ne_top).mp hmul'
    have hcard_real :
        (P.card : ℝ) * (r / 2) ^ d ≤ ((1 + ε) * (n : ℝ)) ^ d := by
      have hr2_nn : 0 ≤ (r / 2) ^ d := pow_nonneg (by positivity) d
      have htot_nn : 0 ≤ ((1 + ε) * (n : ℝ)) ^ d := pow_nonneg (by positivity) d
      have hle_enn :
          ENNReal.ofReal ((P.card : ℝ) * (r / 2) ^ d) ≤
            ENNReal.ofReal (((1 + ε) * (n : ℝ)) ^ d) := by
        rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal_iff htot_nn).mp hle_enn
    have hr2_pow_pos : 0 < (r / 2) ^ d := pow_pos (by positivity) d
    have hdiv := (le_div_iff₀ hr2_pow_pos).mpr hcard_real
    have hratio : ((1 + ε) * (n : ℝ)) ^ d / (r / 2) ^ d = (2 * (1 + ε) / lam) ^ d := by
      rw [← div_pow]
      congr 1
      dsimp only [r]
      field_simp [hn_pos.ne', hlam.ne']
    rwa [hratio] at hdiv

/-- **Lemma F.2 (`lemF2_hypercube_discrepancy_prob`):** under uniform `p : Fin n → Bool`,
`|(unifProbDist).prob (|∑ j, pm1OfBool (p j)| ≤ 2 √(n log n))| ≥ 1 - 2 / n^2` for `n ≥ 1`. -/
theorem lemF2_hypercube_discrepancy_prob {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 / (n : ℝ) ^ 2 ≤
      ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hn1 : n = 1
  · subst hn1
    have hle0 : (1 : ℝ) - 2 / ((1 : ℕ) : ℝ) ^ 2 ≤ 0 := by norm_num
    exact le_trans hle0 (div_nonneg (Nat.cast_nonneg _) (by positivity))
  · by_cases hn8 : n ≤ 8
    · have hn2 : 2 ≤ n := by omega
      have hexp_lt : Real.exp (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpow_le : (Real.exp 1) ^ n ≤ (2.72 : ℝ) ^ n :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1.le n
        have he_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
          rw [← Real.exp_nat_mul, mul_one]
        have hnum : (2.72 : ℝ) ^ n ≤ (n : ℝ) ^ 4 := by
          interval_cases n <;> norm_num
        linarith
      have hlog_ge : (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have h1 : Real.log (Real.exp (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 4) :=
          Real.log_le_log (Real.exp_pos _) hexp_lt
        rw [Real.log_exp, Real.log_pow] at h1
        exact h1
      have hnsq : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
      have hroot : (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
          exact mul_nonneg hn_pos.le (Real.log_nonneg (by exact_mod_cast hn))
        rw [show (4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) =
          (2 : ℝ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) by ring] at hnsq
        calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
          _ ≤ Real.sqrt ((2 : ℝ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ))) := Real.sqrt_le_sqrt hnsq
          _ = 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hall : balancedHypercube (n := n) = Finset.univ := by
        ext p
        simp only [balancedHypercube, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hsum_le : |∑ j : Fin n, pm1OfBool (p j)| ≤ (n : ℝ) := by
          calc |∑ j : Fin n, pm1OfBool (p j)|
              ≤ ∑ j : Fin n, |pm1OfBool (p j)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _j : Fin n, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                cases p j <;> simp [pm1OfBool]
            _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        exact le_trans hsum_le hroot
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_self hpos.ne']
      have hnonneg : 0 ≤ 2 / (n : ℝ) ^ 2 := by positivity
      linarith
    · have hn9 : 9 ≤ n := by omega
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
        let f : ℝ → ℝ := fun x => x / 4 - Real.log x
        have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (1 / 4 - x⁻¹) x := fun x hx =>
          ((hasDerivAt_id x).div_const 4).sub (Real.hasDerivAt_log (ne_of_gt hx))
        have hf_mono : MonotoneOn f (Set.Ici (9 : ℝ)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 9) ?_ ?_ ?_
          · intro x hx
            exact (hf_deriv x (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hx))).continuousAt.continuousWithinAt
          · intro x hx
            have hx' : (9 : ℝ) ≤ x := interior_subset hx
            exact (hf_deriv x (lt_of_lt_of_le (by norm_num) hx')).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx' : (9 : ℝ) ≤ x := interior_subset hx
            have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx'
            rw [(hf_deriv x hx_pos).deriv, sub_nonneg, one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
        have hf9 : 0 ≤ f 9 := by
          dsimp only [f]
          have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hexp9 : (9 : ℝ) ^ 4 ≤ Real.exp 9 := by
            have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h9]
            have hpow : (2.71 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he1.le 9
            have hnum : ((9 : ℝ) ^ 4) ≤ (2.71 : ℝ) ^ 9 := by norm_num
            linarith
          have h4log : 4 * Real.log 9 ≤ 9 := by
            have h := Real.log_le_log (by positivity : (0 : ℝ) < 9 ^ 4) hexp9
            rwa [Real.log_pow, Real.log_exp] at h
          linarith
        have hfn : 0 ≤ f (n : ℝ) :=
          le_trans hf9 (hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by exact_mod_cast hn9))
            (by exact_mod_cast hn9))
        dsimp only [f] at hfn
        linarith
      let D : ProbDist (Fin n → Bool) := unifProbDist (Fin n → Bool)
      let X : Fin n → (Fin n → Bool) → Bool := fun j p => p j
      have hsubset_half : ∀ (b : Bool) (S : Finset (Fin n)),
          expect D (subsetProd (fun j p => if b then X j p else !X j p) S) = (1 / 2 : ℝ) ^ S.card := by
        intro b S
        induction S using Finset.induction_on with
        | empty =>
            simp only [subsetProd, Finset.prod_empty, Finset.card_empty, pow_zero]
            exact expect_const D 1
        | @insert j₀ S' hj₀ ih =>
            rw [Finset.card_insert_of_notMem hj₀, pow_succ]
            let flip : (Fin n → Bool) → (Fin n → Bool) := fun p j => if j = j₀ then !p j else p j
            have hflip_inv : Function.Involutive flip := by
              intro p; ext j; dsimp only [flip]; split_ifs <;> simp
            have hflip_rest : ∀ p (j : Fin n), j ∈ S' →
                (if b then X j (flip p) else !X j (flip p)) = if b then X j p else !X j p := by
              intro p j hj
              have hjne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
              simp [X, flip, hjne]
            have hflip_j0 : ∀ p,
                (if b then X j₀ (flip p) else !X j₀ (flip p)) =
                  !(if b then X j₀ p else !X j₀ p) := by
              intro p
              cases b <;> cases p j₀ <;> simp [X, flip]
            have hsum_flip : ∀ (f : (Fin n → Bool) → ℝ), ∑ p, f (flip p) = ∑ p, f p := fun f =>
              Fintype.sum_bijective flip hflip_inv.bijective (fun p => f (flip p)) f (fun _ => rfl)
            have hprod_flip : ∀ p,
                subsetProd (fun j p => if b then X j p else !X j p) S' (flip p) =
                  subsetProd (fun j p => if b then X j p else !X j p) S' p := by
              intro p
              unfold subsetProd
              refine Finset.prod_congr rfl fun j hj => ?_
              dsimp only
              rw [hflip_rest p j hj]
            have hsum_split :
                2 * expect D (subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S')) =
                  expect D (subsetProd (fun j p => if b then X j p else !X j p) S') := by
              unfold expect D unifProbDist
              have h1 :
                  ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                    subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p =
                  ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                    subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p) :=
                (hsum_flip _).symm
              have hadd : ∀ p,
                  subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p +
                  subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p) =
                  subsetProd (fun j p => if b then X j p else !X j p) S' p := by
                intro p
                have hpf := hprod_flip p
                unfold subsetProd at hpf ⊢
                rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀]
                dsimp only at hpf ⊢
                rw [hpf, hflip_j0 p]
                cases (if b then X j₀ p else !X j₀ p) <;>
                  simp [IK10MomentMethodChernoffCore.boolInd]
              calc 2 * ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                    subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p
                  = (∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                      subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p) +
                    (∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                      subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p)) := by
                      conv_rhs => rw [← h1]
                      ring
                _ = ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                      (subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p +
                       subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p)) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun p _ => by ring
                _ = ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                      subsetProd (fun j p => if b then X j p else !X j p) S' p := by
                      refine Finset.sum_congr rfl fun p _ => by rw [hadd p]
            linarith
      let η : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
      have hη_sq : η ^ 2 = Real.log (n : ℝ) / (n : ℝ) := Real.sq_sqrt (div_nonneg hlog_nn hn_pos.le)
      have hη_half : η ≤ 1 / 2 := by
        have hdiv : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hn_pos]
          linarith
        calc η = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := rfl
          _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 1 / 2 := Real.sqrt_sq (by norm_num)
      have htail := ik10_hoeffding_two_sided D X (δ := 1 / 2) (η := η) hη_nn hη_half (by linarith)
        (fun S => by
          rw [expect_subsetProd_eq_prob, ← expect_subsetProd_eq_prob]
          exact le_of_eq (by simpa using hsubset_half true S))
        (fun S => by
          rw [expect_subsetProd_eq_prob, ← expect_subsetProd_eq_prob]
          have h1 := hsubset_half false S
          have hfun : (fun j p => if false = true then X j p else !X j p) =
              (fun j p => !X j p) := by funext j p; rfl
          rw [hfun] at h1
          have hhalf : (1 - (1 / 2 : ℝ)) ^ S.card = (1 / 2 : ℝ) ^ S.card := by norm_num
          rw [hhalf]
          exact le_of_eq h1)
      have hexp_eq : 2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) = 2 / (n : ℝ) ^ 2 := by
        have harg : -2 * η ^ 2 * (n : ℝ) = -2 * Real.log (n : ℝ) := by
          rw [hη_sq]
          field_simp [hn_pos.ne']
        rw [harg, show (-2 : ℝ) * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 2) by
          rw [Real.log_pow]; ring, Real.exp_neg, Real.exp_log (by positivity)]
        ring
      rw [hexp_eq] at htail
      have hbad_le : probEvent D (fun p =>
            2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|) ≤
          probEvent D (fun p => η * (n : ℝ) ≤ |(hitCount X p : ℝ) - (1 / 2 : ℝ) * (n : ℝ)|) := by
        refine probEvent_mono D fun p hp => ?_
        have hsum_pm1 : ∑ j : Fin n, pm1OfBool (p j) = 2 * (hitCount X p : ℝ) - (n : ℝ) := by
          have hcut : pm1VecOfBool p = pm1Vec (cutOfBoolVec p) := (pm1Vec_cutOfBoolVec p).symm
          have hcard : (cutOfBoolVec p).card = hitCount X p := by
            unfold cutOfBoolVec hitCount hitSet X
            rfl
          calc ∑ j : Fin n, pm1OfBool (p j)
              = ∑ j : Fin n, pm1Vec (cutOfBoolVec p) j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                exact congrFun hcut j
            _ = 2 * ((cutOfBoolVec p).card : ℝ) - (n : ℝ) := sum_pm1Vec _
            _ = 2 * (hitCount X p : ℝ) - (n : ℝ) := by rw [hcard]
        have hsqrt_eq : η * (n : ℝ) = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          calc η * (n : ℝ)
              = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) ^ 2) := by
                rw [Real.sqrt_sq hn_pos.le]
            _ = Real.sqrt ((Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2) :=
                (Real.sqrt_mul (div_nonneg hlog_nn hn_pos.le) ((n : ℝ) ^ 2)).symm
            _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
                congr 1; field_simp [hn_pos.ne']
        rw [hsum_pm1, show 2 * (hitCount X p : ℝ) - (n : ℝ) =
          2 * ((hitCount X p : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) by ring,
          abs_mul, show |(2 : ℝ)| = 2 by norm_num, ← hsqrt_eq] at hp
        linarith
      have hgood_eq : ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) =
          1 - probEvent D (fun p =>
            2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|) := by
        have hp_unif : ∀ p, D.p p = ((2 ^ n : ℕ) : ℝ)⁻¹ := fun _ => by
          simp [D, unifProbDist]
        unfold probEvent
        simp_rw [hp_unif]
        have hsum_compl :
            (∑ p : Fin n → Bool,
              if 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|
              then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0) +
            ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) = 1 := by
          have hb : ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) =
              ∑ p : Fin n → Bool,
                if |∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
                then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0 := by
            rw [← Finset.sum_filter]
            change ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) =
              ∑ _p ∈ balancedHypercube (n := n), ((2 ^ n : ℕ) : ℝ)⁻¹
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
            push_cast; ring
          have hp_compl : ∀ p : Fin n → Bool,
              (if 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|
                then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0) +
              (if |∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
                then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0) = ((2 ^ n : ℕ) : ℝ)⁻¹ := fun p => by
            by_cases hlt :
                2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|
            · simp only [hlt, ↓reduceIte, not_le.mpr hlt, add_zero]
            · simp only [hlt, ↓reduceIte, not_false_eq_true, le_of_not_gt hlt, zero_add]
          rw [hb, ← Finset.sum_add_distrib]
          calc ∑ p : Fin n → Bool,
                ((if 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |∑ j : Fin n, pm1OfBool (p j)|
                  then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0) +
                 (if |∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
                  then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0))
              = ∑ _p : Fin n → Bool, ((2 ^ n : ℕ) : ℝ)⁻¹ :=
                Finset.sum_congr rfl fun p _ => hp_compl p
            _ = (Fintype.card (Fin n → Bool) : ℝ) * ((2 ^ n : ℕ) : ℝ)⁻¹ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = 1 := by
                rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
                exact mul_inv_cancel₀ (by positivity)
        push_cast at hsum_compl ⊢
        linarith
      rw [hgood_eq]
      linarith [hbad_le.trans htail]

/-- **1D `[0, 2]` Hoeffding MGF Lemma (inline, zero external BB):** for any balanced two-point
distribution supported on `{a0, a1} ⊆ [0, 2]` with `(a0 + a1) / 2 = 1`, the centered MGF at
parameter `t : ℝ` satisfies `(exp(t * (1 - a0)) + exp(t * (1 - a1))) / 2 ≤ exp(t^2 / 2)`. -/
private theorem hoeffding_two_point_mgf {a0 a1 t : ℝ} (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 2)
    (ha1 : 0 ≤ a1) (ha1' : a1 ≤ 2) (havg : (a0 + a1) / 2 = 1) :
    (Real.exp (t * (1 - a0)) + Real.exp (t * (1 - a1))) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hconv : ∀ y : ℝ, 0 ≤ y → y ≤ 2 →
      Real.exp (t * (1 - y)) ≤ (y / 2) * Real.exp (-t) + (1 - y / 2) * Real.exp t := by
    intro y hy0 hy2
    have hpt := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ t)
      (by linarith : 0 ≤ y / 2) (by linarith : 0 ≤ 1 - y / 2) (by ring : y / 2 + (1 - y / 2) = 1)
    have hlin : (y / 2) • (-t) + (1 - y / 2) • t = t * (1 - y) := by
      simp only [smul_eq_mul]; ring
    rw [hlin] at hpt
    simpa only [smul_eq_mul] using hpt
  have h0 := hconv a0 ha0 ha0'
  have h1 := hconv a1 ha1 ha1'
  have hsum_y : a0 / 2 + a1 / 2 = 1 := by linarith
  have hcosh : (Real.exp (-t) + Real.exp t) / 2 = Real.cosh t := by
    rw [Real.cosh_eq, add_comm]
  calc (Real.exp (t * (1 - a0)) + Real.exp (t * (1 - a1))) / 2
      ≤ ((a0 / 2 + a1 / 2) * Real.exp (-t) + (2 - (a0 / 2 + a1 / 2)) * Real.exp t) / 2 := by
        linarith
    _ = (Real.exp (-t) + Real.exp t) / 2 := by rw [hsum_y]; ring
    _ = Real.cosh t := hcosh
    _ ≤ Real.exp (t ^ 2 / 2) := Real.cosh_le_exp_half_sq t

/-- Exact factorization of coordinatewise product expectations over `Fin n → Bool`. -/
private theorem sum_prod_fin_bool {n : ℕ} (f : Fin n → Bool → ℝ) :
    (∑ p : Fin n → Bool, ∏ j : Fin n, f j (p j)) =
      ∏ j : Fin n, (f j false + f j true) := by
  induction n with
  | zero => simp
  | succ m ih =>
      let eEquiv : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun p => (p 0, fun j => p j.succ)
          invFun := fun q => Fin.cons q.1 q.2
          left_inv := fun p => by ext j; refine Fin.cases rfl (fun _ => rfl) j
          right_inv := fun ⟨b, r⟩ => rfl }
      rw [Fintype.sum_equiv eEquiv (fun p => ∏ j : Fin (m + 1), f j (p j))
        (fun q => f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j)) ?_]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        simp_rw [← Finset.mul_sum]
        rw [ih (fun j b => f j.succ b), ← add_mul, Fin.prod_univ_succ]
      · intro p
        dsimp only [eEquiv]
        rw [Fin.prod_univ_succ]
        rfl

/-- **Lemma F.3 (`lemF3_hypercube_l1_ball_prob`, `App F.6`):** for every center `x : Fin n → ℝ`
and radius `γ ≤ 1`,
`|{p : Fin n → Bool | l1Norm (pm1VecOfBool p - x) ≤ γ * n}| / 2^n ≤ exp(-n * (1 - γ)^2 / 2)`. -/
theorem lemF3_hypercube_l1_ball_prob {n : ℕ} (x : Fin n → ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    ((Finset.univ.filter fun p : Fin n → Bool =>
        l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ) ≤
      Real.exp (-(n : ℝ) * (1 - γ) ^ 2 / 2) := by
  let a : Fin n → Bool → ℝ := fun j b => |pm1OfBool b - x j|
  let a' : Fin n → Bool → ℝ := fun j b =>
    if |x j| ≤ 1 then |pm1OfBool b - x j|
    else if 1 < x j then (if b then 0 else 2)
    else (if b then 2 else 0)
  have ha'_le : ∀ j b, a' j b ≤ a j b := by
    intro j b
    dsimp only [a, a']
    by_cases hle : |x j| ≤ 1
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hgt_abs := not_le.mp hle
      by_cases hx1 : 1 < x j
      · simp only [hx1, ↓reduceIte]
        cases b <;> simp only [pm1OfBool, Bool.false_eq_true, ↓reduceIte]
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      · have hxm1 : x j < -1 := by
          rcases lt_or_ge (x j) 0 with hxneg | hxnn
          · rw [abs_of_neg hxneg] at hgt_abs; linarith
          · rw [abs_of_nonneg hxnn] at hgt_abs; exact False.elim (hx1 hgt_abs)
        simp only [hx1, ↓reduceIte]
        cases b <;> simp only [pm1OfBool, Bool.false_eq_true, ↓reduceIte]
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
  have ha'_bounds : ∀ j b, 0 ≤ a' j b ∧ a' j b ≤ 2 := by
    intro j b
    dsimp only [a']
    by_cases hle : |x j| ≤ 1
    · simp only [hle, ↓reduceIte]
      have hbx := abs_le.mp hle
      cases b <;> simp only [pm1OfBool, Bool.false_eq_true, ↓reduceIte]
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    · simp only [hle, ↓reduceIte]
      by_cases hx1 : 1 < x j <;> cases b <;> simp [hx1]
  have ha'_avg : ∀ j, (a' j false + a' j true) / 2 = 1 := by
    intro j
    dsimp only [a']
    by_cases hle : |x j| ≤ 1
    · simp only [hle, ↓reduceIte, pm1OfBool, Bool.false_eq_true]
      have hbx := abs_le.mp hle
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    · simp only [hle, ↓reduceIte]
      by_cases hx1 : 1 < x j
      · simp [hx1]
      · simp [hx1]
  let t : ℝ := 1 - γ
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  let D : ProbDist (Fin n → Bool) := unifProbDist (Fin n → Bool)
  let rv : (Fin n → Bool) → ℝ := fun p => ∏ j : Fin n, Real.exp (t * (1 - a' j (p j)))
  have hrv_nn : ∀ p, 0 ≤ rv p := fun p => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hmarkov := markov_ineq D rv hrv_nn (Real.exp_pos (t * t * (n : ℝ)))
  have hmono :
      probEvent D (fun p => l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)) ≤
        probEvent D (fun p => Real.exp (t * t * (n : ℝ)) ≤ rv p) := by
    refine probEvent_mono D fun p hp => ?_
    have hsum_a'_le : ∑ j : Fin n, a' j (p j) ≤ γ * (n : ℝ) := by
      have hle : ∑ j : Fin n, a' j (p j) ≤ ∑ j : Fin n, a j (p j) :=
        Finset.sum_le_sum (fun j _ => ha'_le j (p j))
      exact le_trans hle hp
    have hsum_sub : t * (n : ℝ) ≤ ∑ j : Fin n, (1 - a' j (p j)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      dsimp only [t]
      linarith
    have harg : t * t * (n : ℝ) ≤ ∑ j : Fin n, t * (1 - a' j (p j)) := by
      rw [← Finset.mul_sum]
      nlinarith
    calc Real.exp (t * t * (n : ℝ))
        ≤ Real.exp (∑ j : Fin n, t * (1 - a' j (p j))) := Real.exp_le_exp.mpr harg
      _ = ∏ j : Fin n, Real.exp (t * (1 - a' j (p j))) := Real.exp_sum _ _
      _ = rv p := rfl
  have hex_mgf : expect D rv ≤ Real.exp ((n : ℝ) * t ^ 2 / 2) := by
    unfold expect D unifProbDist
    rw [← Finset.mul_sum]
    have hsum_eq : (∑ p : Fin n → Bool, rv p) =
        ∏ j : Fin n, (Real.exp (t * (1 - a' j false)) + Real.exp (t * (1 - a' j true))) :=
      sum_prod_fin_bool (fun j b => Real.exp (t * (1 - a' j b)))
    rw [hsum_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hprod_div :
        ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∏ j : Fin n, (Real.exp (t * (1 - a' j false)) + Real.exp (t * (1 - a' j true))) =
        ∏ j : Fin n, ((Real.exp (t * (1 - a' j false)) + Real.exp (t * (1 - a' j true))) / 2) := by
      have h2n : ((2 ^ n : ℕ) : ℝ)⁻¹ = ∏ _j : Fin n, (1 / 2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, Nat.cast_pow,
          Nat.cast_ofNat, ← inv_pow]
      rw [h2n, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod_div]
    have hprod_le_univ : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
      intro s f g hf0 hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s' hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (hfg j (Finset.mem_insert_self _ _))
            (ih (fun k hk => hf0 k (Finset.mem_insert_of_mem hk))
                (fun k hk => hfg k (Finset.mem_insert_of_mem hk)))
            (Finset.prod_nonneg fun k hk => hf0 k (Finset.mem_insert_of_mem hk))
            (le_trans (hf0 j (Finset.mem_insert_self _ _)) (hfg j (Finset.mem_insert_self _ _)))
    calc ∏ j : Fin n, ((Real.exp (t * (1 - a' j false)) + Real.exp (t * (1 - a' j true))) / 2)
        ≤ ∏ _j : Fin n, Real.exp (t ^ 2 / 2) := by
          refine hprod_le_univ Finset.univ _ _ (fun j _ => by positivity) (fun j _ => ?_)
          exact hoeffding_two_point_mgf (ha'_bounds j false).1 (ha'_bounds j false).2
            (ha'_bounds j true).1 (ha'_bounds j true).2 (ha'_avg j)
      _ = (Real.exp (t ^ 2 / 2)) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((n : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp ((n : ℝ) * t ^ 2 / 2) := by ring_nf
  have hprob_eq : probEvent D (fun p => l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)) =
      ((Finset.univ.filter fun p : Fin n → Bool =>
          l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ) := by
    unfold probEvent D unifProbDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, div_eq_mul_inv]
    push_cast; ring
  have hratio : Real.exp ((n : ℝ) * t ^ 2 / 2) / Real.exp (t * t * (n : ℝ)) =
      Real.exp (-(n : ℝ) * (1 - γ) ^ 2 / 2) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [t]
    ring
  calc ((Finset.univ.filter fun p : Fin n → Bool =>
          l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ)
      = probEvent D (fun p => l1Norm (pm1VecOfBool p - x) ≤ γ * (n : ℝ)) := hprob_eq.symm
    _ ≤ probEvent D (fun p => Real.exp (t * t * (n : ℝ)) ≤ rv p) := hmono
    _ ≤ expect D rv / Real.exp (t * t * (n : ℝ)) := hmarkov
    _ ≤ Real.exp ((n : ℝ) * t ^ 2 / 2) / Real.exp (t * t * (n : ℝ)) :=
        div_le_div_of_nonneg_right hex_mgf (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * (1 - γ) ^ 2 / 2) := hratio

/-- **Lemma 3.8 (`lem38_hypercube_not_covered`, `App F.6`, `[PRW24-P2-3]`):**
for `ε ∈ (0, 1)` and `α' < (1 - ε)^3 / (108 * (1 + ε))`, there exists `N₀ : ℕ` (`2 ≤ N₀`) such
that for every `n ≥ N₀` and every subspace `D : Submodule ℝ (Fin n → ℝ)` with
`Module.finrank ℝ D ≤ α' * n`, there exists `p : Fin n → Bool` such that:
1. `∀ v ∈ D, ε * (n : ℝ) < l1Norm (pm1VecOfBool p - v)` (`u_p ∉ D + closedL1Ball (ε n)`), and
2. `|∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))` (`p ∈ H'`). -/
theorem lem38_hypercube_not_covered {ε α' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα' : α' < (1 - ε) ^ 3 / (108 * (1 + ε))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ D : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ D : ℝ) ≤ α' * (n : ℝ) →
      ∃ p : Fin n → Bool,
        (∀ v ∈ D, ε * (n : ℝ) < l1Norm (pm1VecOfBool p - v)) ∧
        |∑ j : Fin n, pm1OfBool (p j)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  classical
  let lam : ℝ := (1 - ε) / 3
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  have h1e_lam : lam ≤ 2 * (1 + ε) := by dsimp only [lam]; linarith
  have hgam_le1 : ε + 2 * lam ≤ 1 := by dsimp only [lam]; linarith
  have hcoef_eq : (1 - ε - 2 * lam) ^ 2 / 2 = (1 - ε) ^ 2 / 18 := by
    dsimp only [lam]; ring
  have hratio_eq : 2 * (1 + ε) / lam = 6 * (1 + ε) / (1 - ε) := by
    dsimp only [lam]
    field_simp [(by linarith : (1 - ε) ≠ 0)]
    ring
  let baseRatio : ℝ := 2 * (1 + ε) / lam
  have hbase_ge1 : 1 < baseRatio := by
    dsimp only [baseRatio]
    rw [one_lt_div hlam_pos]
    linarith
  have hlog_pos : 0 < Real.log baseRatio := Real.log_pos hbase_ge1
  let gap : ℝ := (1 - ε - 2 * lam) ^ 2 / 2 - max 0 α' * Real.log baseRatio
  have hgap_pos : 0 < gap := by
    have hlog_le : Real.log baseRatio ≤ baseRatio := by
      have h1 := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hbase_ge1)
      linarith
    have hmax_lt : max 0 α' * Real.log baseRatio < (1 - ε) ^ 2 / 18 := by
      rcases le_or_gt α' 0 with hα0 | hαpos
      · rw [max_eq_left hα0, zero_mul]
        have : 0 < 1 - ε := by linarith
        positivity
      · rw [max_eq_right hαpos.le]
        calc α' * Real.log baseRatio
            ≤ α' * baseRatio := mul_le_mul_of_nonneg_left hlog_le hαpos.le
          _ < ((1 - ε) ^ 3 / (108 * (1 + ε))) * baseRatio :=
              mul_lt_mul_of_pos_right hα' (lt_trans zero_lt_one hbase_ge1)
          _ = (1 - ε) ^ 2 / 18 := by
              dsimp only [baseRatio, lam]
              field_simp [(by linarith : (1 - ε) ≠ 0), h1e_pos.ne']
              ring
    dsimp only [gap]
    linarith
  let N₀ : ℕ := max 3 (Nat.ceil (2 / gap) + 1)
  refine ⟨N₀, by omega, fun n hn D hdim => ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hngap : 2 < gap * (n : ℝ) := by
    have hceil : 2 / gap < (n : ℝ) := by
      have h1 : (Nat.ceil (2 / gap) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / gap) < n)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    exact ((div_lt_iff₀ hgap_pos).mp hceil).trans_eq (mul_comm _ _)
  by_contra hcov
  push Not at hcov
  have hcov_ball : ∀ p ∈ balancedHypercube (n := n),
      ∃ d ∈ D, l1Norm (pm1VecOfBool p - d) ≤ ε * (n : ℝ) := by
    intro p hp
    simp only [balancedHypercube, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot := hcov p
    have hex := hnot
    by_contra hnone
    push Not at hnone
    exact absurd hp (by simpa using hcov p hnone)
  have hS_norm : ∀ p ∈ balancedHypercube (n := n),
      ∃ d ∈ D, l1Norm d ≤ (1 + ε) * (n : ℝ) ∧ l1Norm (pm1VecOfBool p - d) ≤ ε * (n : ℝ) := by
    intro p hp
    obtain ⟨d, hdD, hdp⟩ := hcov_ball p hp
    have hp_norm : l1Norm (pm1VecOfBool p) = (n : ℝ) := by
      unfold l1Norm
      calc ∑ j : Fin n, |pm1VecOfBool p j|
          = ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold pm1VecOfBool pm1OfBool
            split_ifs <;> norm_num
        _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hd_norm : l1Norm d ≤ (1 + ε) * (n : ℝ) := by
      calc l1Norm d = l1Norm (pm1VecOfBool p + (d - pm1VecOfBool p)) := by rw [add_sub_cancel]
        _ ≤ l1Norm (pm1VecOfBool p) + l1Norm (d - pm1VecOfBool p) := l1Norm_add_le _ _
        _ = (n : ℝ) + l1Norm (pm1VecOfBool p - d) := by
            rw [hp_norm, show d - pm1VecOfBool p = -(pm1VecOfBool p - d) by abel, l1Norm_neg]
        _ ≤ (n : ℝ) + ε * (n : ℝ) := by linarith
        _ = (1 + ε) * (n : ℝ) := by ring
    exact ⟨d, hdD, hd_norm, hdp⟩
  let r : ℝ := lam * (n : ℝ)
  let Valid : Finset (Fin n → ℝ) → Prop := fun P =>
    (∀ x ∈ P, l1Norm x ≤ (1 + ε) * (n : ℝ) ∧ x ∈ D) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * r ≤ l1Norm (x - y))
  have hvalid_bd : ∀ P : Finset (Fin n → ℝ), Valid P →
      (P.card : ℝ) ≤ baseRatio ^ Module.finrank ℝ D := by
    intro P hP
    exact lemF1_l1_packing_bound hn_pos D hε0 hlam_pos h1e_lam P hP.1 hP.2
  let M : ℕ := Nat.floor (baseRatio ^ Module.finrank ℝ D)
  have hM_ge : ∀ P : Finset (Fin n → ℝ), Valid P → P.card ≤ M := fun P hP =>
    Nat.le_floor (hvalid_bd P hP)
  let sizes : Finset ℕ := (Finset.range (M + 1)).filter fun m => ∃ P : Finset (Fin n → ℝ), Valid P ∧ P.card = m
  have h0_mem : 0 ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), ∅,
      ⟨fun _ hx => False.elim (Finset.notMem_empty _ hx),
       fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩, Finset.card_empty⟩
  let mMax : ℕ := sizes.max' ⟨0, h0_mem⟩
  obtain ⟨P, hP_val, hP_card⟩ := (Finset.mem_filter.mp (Finset.max'_mem sizes ⟨0, h0_mem⟩)).2
  have hP_net : ∀ x : Fin n → ℝ, l1Norm x ≤ (1 + ε) * (n : ℝ) → x ∈ D →
      ∃ y ∈ P, l1Norm (x - y) < 2 * r := by
    intro x hx1 hxD
    by_contra hno
    push Not at hno
    have hx_notP : x ∉ P := fun hxP => by
      have h0 := hno x hxP
      simp [l1Norm] at h0
      linarith [mul_pos hlam_pos hn_r_pos]
    let P' := insert x P
    have hP'_val : Valid P' := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact ⟨hx1, hxD⟩
        · exact hP_val.1 z hzP
      · intro z1 hz1 z2 hz2 hne
        rcases Finset.mem_insert.mp hz1 with rfl | hz1P <;>
          rcases Finset.mem_insert.mp hz2 with rfl | hz2P
        · exact absurd rfl hne
        · exact hno z2 hz2P
        · rw [show z1 - z2 = -(z2 - z1) by abel, l1Norm_neg]
          exact hno z1 hz1P
        · exact hP_val.2 z1 hz1P z2 hz2P hne
    have hm1_le : mMax + 1 ≤ M := by
      have hle := hM_ge P' hP'_val
      rw [Finset.card_insert_of_notMem hx_notP, hP_card] at hle
      exact hle
    have hm1_mem : mMax + 1 ∈ sizes :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le),
        P', hP'_val, by rw [Finset.card_insert_of_notMem hx_notP, hP_card]⟩
    have hm1_le_max : mMax + 1 ≤ mMax := Finset.le_max' sizes _ hm1_mem
    omega
  have hP_cover : balancedHypercube (n := n) ⊆
      P.biUnion fun y => Finset.univ.filter fun p : Fin n → Bool =>
        l1Norm (pm1VecOfBool p - y) ≤ (ε + 2 * lam) * (n : ℝ) := by
    intro p hp
    obtain ⟨d, hdD, hd1, hdp⟩ := hS_norm p hp
    obtain ⟨y, hyP, hdy⟩ := hP_net d hd1 hdD
    refine Finset.mem_biUnion.mpr ⟨y, hyP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    calc l1Norm (pm1VecOfBool p - y)
        ≤ l1Norm (pm1VecOfBool p - d) + l1Norm (d - y) := l1Norm_sub_le _ d _
      _ ≤ ε * (n : ℝ) + 2 * r := by linarith
      _ = (ε + 2 * lam) * (n : ℝ) := by dsimp only [r]; ring
  have hcard_cover :
      ((balancedHypercube (n := n)).card : ℝ) / (2 ^ n : ℝ) ≤
        ∑ y ∈ P, ((Finset.univ.filter fun p : Fin n → Bool =>
          l1Norm (pm1VecOfBool p - y) ≤ (ε + 2 * lam) * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ) := by
    have hcard_le : (balancedHypercube (n := n)).card ≤
        ∑ y ∈ P, (Finset.univ.filter fun p : Fin n → Bool =>
          l1Norm (pm1VecOfBool p - y) ≤ (ε + 2 * lam) * (n : ℝ)).card :=
      (Finset.card_le_card hP_cover).trans Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hsum_tail :
      (∑ y ∈ P, ((Finset.univ.filter fun p : Fin n → Bool =>
          l1Norm (pm1VecOfBool p - y) ≤ (ε + 2 * lam) * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ)) ≤
        (P.card : ℝ) * Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) := by
    calc (∑ y ∈ P, ((Finset.univ.filter fun p : Fin n → Bool =>
            l1Norm (pm1VecOfBool p - y) ≤ (ε + 2 * lam) * (n : ℝ)).card : ℝ) / (2 ^ n : ℝ))
        ≤ ∑ _y ∈ P, Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) :=
          Finset.sum_le_sum fun y _ => lemF3_hypercube_l1_ball_prob y hgam_le1
      _ = (P.card : ℝ) * Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hP_exp : (P.card : ℝ) ≤ Real.exp (max 0 α' * Real.log baseRatio * (n : ℝ)) := by
    have h1 := hvalid_bd P hP_val
    have hdim_max : (Module.finrank ℝ D : ℝ) ≤ max 0 α' * (n : ℝ) :=
      le_trans hdim (mul_le_mul_of_nonneg_right (le_max_right 0 α') hn_r_pos.le)
    have hbase_rpow : baseRatio ^ Module.finrank ℝ D =
        Real.exp ((Module.finrank ℝ D : ℝ) * Real.log baseRatio) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_trans zero_lt_one hbase_ge1)]
      ring_nf
    rw [hbase_rpow] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hmul : (Module.finrank ℝ D : ℝ) * Real.log baseRatio ≤
        max 0 α' * (n : ℝ) * Real.log baseRatio :=
      mul_le_mul_of_nonneg_right hdim_max hlog_pos.le
    linarith
  have hprod_le :
      (P.card : ℝ) * Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) ≤
        Real.exp (-gap * (n : ℝ)) := by
    calc (P.card : ℝ) * Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2)
        ≤ Real.exp (max 0 α' * Real.log baseRatio * (n : ℝ)) *
            Real.exp (-(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hP_exp (Real.exp_pos _).le
      _ = Real.exp (max 0 α' * Real.log baseRatio * (n : ℝ) +
            -(n : ℝ) * (1 - (ε + 2 * lam)) ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-gap * (n : ℝ)) := by
          congr 1; dsimp only [gap]; ring
  have hexp_lt : Real.exp (-gap * (n : ℝ)) < 1 / 2 := by
    have hexp2 : Real.exp (2 : ℝ) > 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hlt_neg2 : -gap * (n : ℝ) < -2 := by linarith
    have h1 : Real.exp (-gap * (n : ℝ)) < Real.exp (-2) := Real.exp_lt_exp.mpr hlt_neg2
    have h2 : Real.exp (-2 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
    exact lt_trans h1 h2
  have hlhs_ge : (1 / 2 : ℝ) ≤ 1 - 2 / (n : ℝ) ^ 2 := by
    have hnsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2n : 2 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hf2 := lemF2_hypercube_discrepancy_prob (n := n) (by omega)
  linarith

end HypercubeNet

end PNP.PRW24HypercubeNetDualCutCore
