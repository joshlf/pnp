/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingSplitAndPureClosureCore

/-!
# Mixing Inequalities: Basis Denominators and Bounded Term Counts

This module formalizes the bounded-denominator theorems of Section 4.2 of Sanjeeb Dash and Oktay
Günlük, *"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*, *SIAM Journal on
Optimization* **20**(2):1090–1109 (2009), `doi:10.1137/080735473`.

The paper bounds the denominators of an optimal basis of the separation linear program
`Mix-Sep-LP-I` through a block-arrow LU factorization. We instead argue directly about vertices:

* `exists_vertex_of_list` moves any feasible point of a pointed polyhedron, bounded above by an
  affine objective, to a vertex without decreasing the objective.
* `blockEq_denominators` shows that the unique solution of a block-structured integer system
  (one block of unknowns per mixing row, plus the shared vector `δ`) has coordinates that are
  integer multiples of `1 / (blockDenBound m Δ)!`, uniformly in the number of blocks.
* `mixSepSol_drop_tie` deletes a row whose `β` ties with its predecessor without changing either
  separation objective, so a violated inequality with the fewest terms yields a vertex whose
  monotonicity constraints are strict.
* `theorem4_4_mix1_bounded_terms` and `corollary4_5_mix2_bounded_terms` then bound the number of
  terms by `mixTermBound A b`, which depends only on the entries of `[A | b]`.

Erratum `[DashG09-E3]`: the published bound is stated in terms of `A` alone, but the column `b`
can enter a basis. Section 8 records an explicit basis with determinant `-11` for `A = [[1], [0]]`
and `b = (0, -11)`, together with the correct scaling identity `D⁻¹ = f • (f • D)⁻¹` that replaces
the published `f ^ m` factor.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingViolationAndMIRProofsCore
open PNP.DashG09MixingBoundsAndProofLengthCore
open PNP.DashG09MixingSplitAndPureClosureCore

namespace PNP.DashG09MixingBasisDenominatorCore

/-! ## Section 1: Vertices of Pointed Polyhedra Given by Lists of Inequalities -/

section VertexLemma

variable {ι : Type*} [Fintype ι]

/-- Directions `d` keeping every inequality of `L` that is tight at `X` tight. -/
def tightKer (L : List ((ι → ℚ) × ℚ)) (X : ι → ℚ) : Submodule ℚ (ι → ℚ) where
  carrier := {d | ∀ g ∈ L, g.1 ⬝ᵥ X = g.2 → g.1 ⬝ᵥ d = 0}
  zero_mem' := fun g _ _ => by simp
  add_mem' := fun ha hc g hg hgX => by rw [dotProduct_add, ha g hg hgX, hc g hg hgX, add_zero]
  smul_mem' := fun s _ hd g hg hgX => by rw [dotProduct_smul, hd g hg hgX, smul_zero]

/-- **Constructive vertex theorem.** Let `L` describe a pointed polyhedron
`{X | ∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2}` and let `f` be an affine function bounded above on it. Starting
from any feasible `X₀`, there is a feasible `X` with `f X₀ ≤ f X` at which the inequalities tight
at `X` allow only the zero direction (so `X` is a vertex). -/
theorem exists_vertex_of_list (L : List ((ι → ℚ) × ℚ)) (f : (ι → ℚ) → ℚ)
    (hf : ∀ (X Y : ι → ℚ) (s : ℚ), f (X + s • Y) = f X + s * (f Y - f 0))
    (X₀ : ι → ℚ) (hX₀ : ∀ g ∈ L, g.1 ⬝ᵥ X₀ ≤ g.2)
    (hker : ∀ d : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ d = 0) → d = 0)
    (hbound : ∃ UB : ℚ, ∀ X : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2) → f X ≤ UB) :
    ∃ X : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2) ∧ f X₀ ≤ f X ∧
      ∀ d : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X = g.2 → g.1 ⬝ᵥ d = 0) → d = 0 := by
  classical
  obtain ⟨UB, hUB⟩ := hbound
  have hslope_neg : ∀ d : ι → ℚ, f (-d) - f 0 = -(f d - f 0) := fun d => by
    have h := hf 0 d (-1)
    simp only [zero_add, neg_one_smul] at h
    linarith
  have hray : ∀ (X d : ι → ℚ), (∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2) → 0 < f d - f 0 →
      ∃ g ∈ L, 0 < g.1 ⬝ᵥ d := by
    intro X d hX hpos
    by_contra hnone
    push Not at hnone
    let s : ℚ := (UB - f X + 1) / (f d - f 0)
    have hs : 0 ≤ s := div_nonneg (by linarith [hUB X hX]) hpos.le
    have hfeas : ∀ g ∈ L, g.1 ⬝ᵥ (X + s • d) ≤ g.2 := fun g hg => by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hX g hg, mul_nonpos_of_nonneg_of_nonpos hs (hnone g hg)]
    have hmul : s * (f d - f 0) = UB - f X + 1 := div_mul_cancel₀ _ hpos.ne'
    have hval : f (X + s • d) = UB + 1 := by rw [hf]; linarith
    linarith [hUB _ hfeas]
  have hind : ∀ (k : ℕ) (X : ι → ℚ), (∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2) → f X₀ ≤ f X →
      Module.finrank ℚ (tightKer L X) = k →
      ∃ X' : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X' ≤ g.2) ∧ f X₀ ≤ f X' ∧
        ∀ d : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X' = g.2 → g.1 ⬝ᵥ d = 0) → d = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro X hX hfX hrank
      by_cases hbot : tightKer L X = ⊥
      · refine ⟨X, hX, hfX, fun d hd => ?_⟩
        have hmem : d ∈ tightKer L X := hd
        rw [hbot] at hmem
        exact (Submodule.mem_bot ℚ).mp hmem
      · obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hdir : ∃ d ∈ tightKer L X, 0 ≤ f d - f 0 ∧ ∃ g ∈ L, 0 < g.1 ⬝ᵥ d := by
          rcases lt_trichotomy (f d₀ - f 0) 0 with hneg | hzero | hpos
          · have hpos' : 0 < f (-d₀) - f 0 := by rw [hslope_neg]; linarith
            exact ⟨-d₀, (tightKer L X).neg_mem hd₀_mem, hpos'.le, hray X (-d₀) hX hpos'⟩
          · have hex : ∃ g ∈ L, g.1 ⬝ᵥ d₀ ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hd₀_ne (hker d₀ hall)
            obtain ⟨g, hg, hgne⟩ := hex
            rcases lt_or_gt_of_ne hgne with hlt | hgt
            · refine ⟨-d₀, (tightKer L X).neg_mem hd₀_mem, ?_, g, hg, ?_⟩
              · rw [hslope_neg]; linarith
              · rw [dotProduct_neg]; linarith
            · exact ⟨d₀, hd₀_mem, hzero.ge, g, hg, hgt⟩
          · exact ⟨d₀, hd₀_mem, hpos.le, hray X d₀ hX hpos⟩
        obtain ⟨d, hd_mem, hfd, g₀, hg₀, hg₀d⟩ := hdir
        let posSet : Finset ((ι → ℚ) × ℚ) := L.toFinset.filter fun g => 0 < g.1 ⬝ᵥ d
        have hpos_ne : posSet.Nonempty :=
          ⟨g₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg₀, hg₀d⟩⟩
        let ratio : (ι → ℚ) × ℚ → ℚ := fun g => (g.2 - g.1 ⬝ᵥ X) / (g.1 ⬝ᵥ d)
        obtain ⟨gs, hgs_mem, hgs_min⟩ := Finset.exists_min_image posSet ratio hpos_ne
        have hgs_L : gs ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hgs_mem).1
        have hgs_pos : 0 < gs.1 ⬝ᵥ d := (Finset.mem_filter.mp hgs_mem).2
        have hgs_slack : gs.1 ⬝ᵥ X < gs.2 := by
          refine lt_of_le_of_ne (hX gs hgs_L) fun heq => ?_
          have := hd_mem gs hgs_L heq
          linarith
        let a : ℚ := ratio gs
        have ha_pos : 0 < a := div_pos (sub_pos.mpr hgs_slack) hgs_pos
        let X' : ι → ℚ := X + a • d
        have hX'_feas : ∀ g ∈ L, g.1 ⬝ᵥ X' ≤ g.2 := fun g hg => by
          change g.1 ⬝ᵥ (X + a • d) ≤ g.2
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          by_cases hgd : 0 < g.1 ⬝ᵥ d
          · have hmem : g ∈ posSet := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, hgd⟩
            have hle : a ≤ (g.2 - g.1 ⬝ᵥ X) / (g.1 ⬝ᵥ d) := hgs_min g hmem
            have hmul : a * (g.1 ⬝ᵥ d) ≤ g.2 - g.1 ⬝ᵥ X := (le_div_iff₀ hgd).mp hle
            linarith
          · push Not at hgd
            linarith [hX g hg, mul_nonpos_of_nonneg_of_nonpos ha_pos.le hgd]
        have hfX' : f X₀ ≤ f X' := by
          change f X₀ ≤ f (X + a • d)
          rw [hf]
          linarith [mul_nonneg ha_pos.le hfd]
        have hgs_tight : gs.1 ⬝ᵥ X' = gs.2 := by
          change gs.1 ⬝ᵥ (X + a • d) = gs.2
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hcancel : a * (gs.1 ⬝ᵥ d) = gs.2 - gs.1 ⬝ᵥ X := div_mul_cancel₀ _ hgs_pos.ne'
          linarith
        have hlt : tightKer L X' < tightKer L X := by
          refine lt_of_le_of_ne (fun z hz g hg hgX => ?_) fun heq => ?_
          · have hgX' : g.1 ⬝ᵥ X' = g.2 := by
              change g.1 ⬝ᵥ (X + a • d) = g.2
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd_mem g hg hgX, mul_zero,
                add_zero, hgX]
            exact hz g hg hgX'
          · have hd' : d ∈ tightKer L X' := by rw [heq]; exact hd_mem
            have := hd' gs hgs_L hgs_tight
            linarith
        have hrank_lt : Module.finrank ℚ (tightKer L X') < k := by
          rw [← hrank]; exact Submodule.finrank_lt_finrank_of_lt hlt
        exact ih _ hrank_lt X' hX'_feas hfX' rfl
  exact hind _ X₀ hX₀ le_rfl rfl

end VertexLemma

/-! ## Section 2: Integer Matrices, Cramer's Rule, and Determinant Bounds -/

section IntegerMatrices

/-- Casting commutes with `mulVec` for integer matrices and vectors. -/
theorem intMatrixToRat_mulVec {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (v : Fin d → ℤ) :
    intMatrixToRat M *ᵥ intVecToRat v = intVecToRat (M *ᵥ v) := by
  ext i; simp [intMatrixToRat, intVecToRat, Matrix.mulVec, dotProduct]

/-- Casting commutes with `vecMul` for integer matrices and vectors. -/
theorem intVecToRat_vecMul {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (v : Fin m → ℤ) :
    intVecToRat v ᵥ* intMatrixToRat M = intVecToRat (v ᵥ* M) := by
  ext j; simp [intMatrixToRat, intVecToRat, Matrix.vecMul, dotProduct]

/-- Casting commutes with dot products of integer vectors. -/
theorem intVecToRat_dotProduct {d : ℕ} (v w : Fin d → ℤ) :
    intVecToRat v ⬝ᵥ intVecToRat w = ((v ⬝ᵥ w : ℤ) : ℚ) := by
  simp [intVecToRat, dotProduct]

/-- Casting commutes with the adjugate of an integer matrix. -/
theorem adjugate_intMatrixToRat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (intMatrixToRat M).adjugate = intMatrixToRat M.adjugate :=
  ((Int.castRingHom ℚ).map_adjugate M).symm

/-- Cramer's rule in adjugate form: `det M • y = adj M *ᵥ (M *ᵥ y)`. -/
theorem det_smul_eq_adjugate_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (y : Fin m → ℚ) :
    M.det • y = M.adjugate *ᵥ (M *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Every adjugate entry of an integer matrix whose rows have `ℓ₁` norm at most `L ≥ 1` is
bounded by `L ^ m` in absolute value. -/
theorem natAbs_adjugate_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (L : ℕ) (hL1 : 1 ≤ L)
    (hL : ∀ i, ∑ j, (M i j).natAbs ≤ L) (i j : Fin m) : (M.adjugate i j).natAbs ≤ L ^ m := by
  rw [Matrix.adjugate_apply]
  refine det_natAbs_le_pow_of_row_l1_le _ L fun r => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    have hpt : ∀ c, ((Pi.single i (1 : ℤ) : Fin m → ℤ) c).natAbs = if c = i then 1 else 0 :=
      fun c => by
      by_cases h : c = i <;> simp [h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hL1
  · simp only [Matrix.updateRow_ne hr]; exact hL r

/-- From any rational matrix `P` with trivial kernel and `m` columns one can select `m` rows
forming a nonsingular square submatrix. -/
theorem exists_rows_det_ne_zero {q m : ℕ} (P : Matrix (Fin q) (Fin m) ℚ)
    (hker : ∀ z : Fin m → ℚ, P *ᵥ z = 0 → z = 0) :
    ∃ rows : Fin m ↪ Fin q, (P.submatrix rows id).det ≠ 0 := by
  classical
  obtain ⟨r, rows, cols, _, hdet, _, hrank⟩ := exists_nonsingular_rank_submatrix P
  have hbot : LinearMap.ker P.mulVecLin = ⊥ := by
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
    exact ⟨hker z, fun h => by rw [h, Matrix.mulVec_zero]⟩
  rw [hbot, finrank_bot, zero_add] at hrank
  subst hrank
  have hbij : Function.Bijective cols :=
    (Fintype.bijective_iff_injective_and_card cols).mpr ⟨cols.injective, by simp⟩
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective cols hbij
  refine ⟨rows, fun hzero => hdet ?_⟩
  have hsub : (P.submatrix rows id).submatrix id σ = P.submatrix rows cols := by ext i j; rfl
  rw [← hsub, Matrix.det_permute', hzero, mul_zero]

/-- If `z * x` is an integer for a nonzero integer `z` with `|z| ≤ B`, then `B! * x` is an
integer. -/
theorem factorial_mul_int_of_mul_int {B : ℕ} {z : ℤ} (hz : z ≠ 0) (hzB : z.natAbs ≤ B) {x : ℚ}
    (hx : ∃ w : ℤ, (z : ℚ) * x = w) : ∃ w : ℤ, (B.factorial : ℚ) * x = w := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hz) hzB
  have hfac : (B.factorial : ℚ) = ((z.natAbs : ℕ) : ℚ) * (c : ℚ) := by rw [hc]; push_cast; ring
  have habs : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rcases le_or_gt 0 z with h | h
  · have hz' : ((z.natAbs : ℕ) : ℚ) = (z : ℚ) := by
      rw [habs, abs_of_nonneg (by exact_mod_cast h)]
    refine ⟨(c : ℤ) * w, ?_⟩
    rw [hfac, hz']; push_cast; rw [← hw]; ring
  · have hz' : ((z.natAbs : ℕ) : ℚ) = -(z : ℚ) := by
      rw [habs, abs_of_neg (by exact_mod_cast h)]
    refine ⟨-((c : ℤ) * w), ?_⟩
    rw [hfac, hz']; push_cast; rw [← hw]; ring

end IntegerMatrices

/-! ## Section 3: Block-Structured Linear Systems -/

section BlockSystems

/-- A block-structured integer equation `a ⬝ᵥ y_slot + c ⬝ᵥ δ = r` in unknowns
`y : Fin t → Fin m → ℚ` and `δ : Fin m → ℚ`. -/
structure BlockEq (t m : ℕ) where
  slot : Fin t
  a : Fin m → ℤ
  c : Fin m → ℤ
  r : ℤ

/-- Left-hand side of a block equation at `(y, δ)`. -/
def BlockEq.eval {t m : ℕ} (e : BlockEq t m) (y : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) : ℚ :=
  intVecToRat e.a ⬝ᵥ y e.slot + intVecToRat e.c ⬝ᵥ δ

/-- Determinant and adjugate bound for one slot of a block system with entries at most `Δ`. -/
def blockDetBound (m Δ : ℕ) : ℕ :=
  (m * Δ + 1) ^ m

/-- Row `ℓ₁` bound for the eliminated `δ`-system of a block system with entries at most `Δ`. -/
def blockRowBound (m Δ : ℕ) : ℕ :=
  m * (blockDetBound m Δ * Δ + m * (m * Δ * blockDetBound m Δ) * Δ) + 1

/-- Denominator bound for every coordinate of the unique solution of a block system. -/
def blockDenBound (m Δ : ℕ) : ℕ :=
  blockDetBound m Δ * blockRowBound m Δ ^ m

end BlockSystems

/-! ## Section 4: Deleting Tied Rows of Separation Solutions -/

section TieDrop


/-- Index map that skips position `j`: sends `i : Fin (t - 1)` to `i` if `i < j`, else `i + 1`. -/
private def tieIdx {t : ℕ} (j : ℕ) (i : Fin (t - 1)) : Fin t :=
  if i.val < j then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem tieIdx_val {t : ℕ} (j : ℕ) (i : Fin (t - 1)) :
    (tieIdx j i).val = if i.val < j then i.val else i.val + 1 := by
  unfold tieIdx; split_ifs <;> rfl

private theorem tieIdx_mono {t : ℕ} (j : ℕ) : Monotone (tieIdx (t := t) j) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  show (tieIdx j a).val ≤ (tieIdx j b).val
  rw [tieIdx_val, tieIdx_val]; split_ifs <;> omega

/-- Extension of a finite sequence to `ℕ` by zero. -/
private def tieExt {t : ℕ} (f : Fin t → ℚ) (k : ℕ) : ℚ := if h : k < t then f ⟨k, h⟩ else 0

private theorem tieExt_of_lt {t : ℕ} (f : Fin t → ℚ) (k : ℕ) (h : k < t) :
    tieExt f k = f ⟨k, h⟩ := by
  simp only [tieExt, h, ↓reduceDIte]

/-- The telescoping tail sum shared by both mixing-separation objectives. -/
private def tieTail {t : ℕ} (β z : Fin t → ℚ) : ℚ :=
  ∑ k : Fin t, if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * z k

private theorem tieTail_eq_range {t : ℕ} (β z : Fin t → ℚ) :
    tieTail β z = ∑ k ∈ Finset.range t,
      if k = 0 then 0 else (tieExt β k - tieExt β (k - 1)) * tieExt z k := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => if k = 0 then (0 : ℚ) else (tieExt β k - tieExt β (k - 1)) * tieExt z k) t]
  unfold tieTail
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [tieExt_of_lt β k.val k.isLt, tieExt_of_lt z k.val k.isLt,
      tieExt_of_lt β (k.val - 1) (by omega)]

private theorem tieTail_drop {t j : ℕ} (hj : 0 < j) (hjt : j < t) (β z : Fin t → ℚ)
    (htie : β ⟨j, hjt⟩ = β ⟨j - 1, by omega⟩) :
    tieTail (fun i => β (tieIdx j i)) (fun i => z (tieIdx j i)) = tieTail β z := by
  rw [tieTail_eq_range, tieTail_eq_range]
  have hD : ∀ f : Fin t → ℚ, ∀ k, k < t - 1 →
      tieExt (fun i => f (tieIdx j i)) k = if k < j then tieExt f k else tieExt f (k + 1) := by
    intro f k hk
    rw [tieExt_of_lt _ k hk]
    unfold tieIdx
    split_ifs with h
    · rw [tieExt_of_lt f k (by omega)]
    · rw [tieExt_of_lt f (k + 1) (by omega)]
  have htieB : tieExt β j = tieExt β (j - 1) := by
    rw [tieExt_of_lt β j hjt, tieExt_of_lt β (j - 1) (by omega)]; exact htie
  rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ t - 1 by omega),
    ← Finset.sum_range_add_sum_Ico _ (show j ≤ t by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < j := Finset.mem_range.mp hk
    split_ifs with h0
    · rfl
    · rw [hD β k (by omega), hD β (k - 1) (by omega), hD z k (by omega)]
      simp only [hk', show k - 1 < j by omega, ↓reduceIte]
  · rw [Finset.sum_eq_sum_Ico_succ_bot hjt]
    simp only [show j ≠ 0 by omega, ↓reduceIte, htieB, sub_self, zero_mul, zero_add]
    rw [show Finset.Ico (j + 1) t = Finset.Ico (j + 1) (t - 1 + 1) by congr 1; omega,
      ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [hD β k (by omega), hD β (k - 1) (by omega), hD z k (by omega)]
    simp only [show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, show ¬ k < j by omega,
      ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkj : k = j
    · subst hkj
      simp only [show k - 1 < k by omega, ↓reduceIte, ← htieB]
    · simp only [show ¬ k - 1 < j by omega, ↓reduceIte, show k - 1 + 1 = k by omega]

private theorem tie_mix1Obj_eq {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) :
    sol.mix1Obj ht A b xhat = sol.beta ⟨t - 1, by omega⟩ - sol.delta ⬝ᵥ (A *ᵥ xhat - b) -
      sol.beta ⟨0, ht⟩ * sol.z ⟨0, ht⟩ - tieTail sol.beta sol.z := rfl

private theorem tie_mix2Obj_eq {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) :
    sol.mix2Obj ht A b xhat = sol.beta ⟨t - 1, by omega⟩ - sol.delta ⬝ᵥ (A *ᵥ xhat - b) -
      (sol.beta ⟨0, ht⟩ + 1 - sol.beta ⟨t - 1, by omega⟩) * sol.z ⟨0, ht⟩ -
      tieTail sol.beta sol.z := rfl

/-- If two consecutive rows `j - 1` and `j` of a feasible mixing-separation solution with
`t > 1` rows have the same `β` value, then deleting row `j` gives a feasible solution with
`t - 1` rows whose Type I and Type II objective values are unchanged. -/
theorem mixSepSol_drop_tie {m n t : ℕ} (ht : 1 < t) {I : Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {xhat : Fin n → ℚ}
    (sol : MixSepSol m n t) (hfeas : IsMixSepFeas I A b xhat sol)
    (j : Fin t) (hj : 0 < j.val) (htie : sol.beta j = sol.beta ⟨j.val - 1, by omega⟩) :
    ∃ sol' : MixSepSol m n (t - 1), IsMixSepFeas I A b xhat sol' ∧
      sol'.mix1Obj (by omega) A b xhat = sol.mix1Obj (by omega) A b xhat ∧
      sol'.mix2Obj (by omega) A b xhat = sol.mix2Obj (by omega) A b xhat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfeas
  have hsum := tieTail_drop hj j.isLt sol.beta sol.z htie
  have h0 : tieIdx (t := t) j.val ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    unfold tieIdx; simp only [hj, ↓reduceIte]
  have hlast : sol.beta (tieIdx j.val ⟨t - 1 - 1, by omega⟩) = sol.beta ⟨t - 1, by omega⟩ := by
    unfold tieIdx
    split_ifs with h
    · have h' : t - 1 - 1 < j.val := h
      rw [show (⟨t - 1, by omega⟩ : Fin t) = j from Fin.ext (by dsimp only; omega), htie]
      exact congrArg sol.beta (Fin.ext (by dsimp only; omega))
    · exact congrArg sol.beta (Fin.ext (by dsimp only; omega))
  refine ⟨⟨fun i => sol.lam (tieIdx j.val i), fun i => sol.alpha (tieIdx j.val i),
    fun i => sol.theta (tieIdx j.val i), fun i => sol.z (tieIdx j.val i),
    fun i => sol.beta (tieIdx j.val i), sol.delta⟩,
    ⟨fun _ => h1 _, fun _ => h2 _, fun _ => h3 _, fun _ => h4 _, h5.comp (tieIdx_mono _),
      fun _ => h6 _, h7, fun _ => h8 _⟩, ?_, ?_⟩
  · rw [tie_mix1Obj_eq, tie_mix1Obj_eq]
    dsimp only
    rw [hsum, hlast, h0]
  · rw [tie_mix2Obj_eq, tie_mix2Obj_eq]
    dsimp only
    rw [hsum, hlast, h0]

end TieDrop


/-! ## Section 5: Uniform Denominators of Block-Structured Solutions -/

section BlockDenominators

/-- The `y`-coefficient rows of the selected equations. -/
private def selA {t m q : ℕ} (E : Fin q → BlockEq t m) (rows : Fin m ↪ Fin q) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun l j => (E (rows l)).a j

/-- The `δ`-coefficient rows of the selected equations. -/
private def selC {t m q : ℕ} (E : Fin q → BlockEq t m) (rows : Fin m ↪ Fin q) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun l j => (E (rows l)).c j

/-- The right-hand sides of the selected equations. -/
private def selR {t m q : ℕ} (E : Fin q → BlockEq t m) (rows : Fin m ↪ Fin q) : Fin m → ℤ :=
  fun l => (E (rows l)).r

/-- The `δ`-row obtained by eliminating the `y`-variables from row `(a, c)`. -/
private def rhoVec {m : ℕ} (S C : Matrix (Fin m) (Fin m) ℤ) (a c : Fin m → ℤ) : Fin m → ℤ :=
  S.det • c - (a ᵥ* S.adjugate) ᵥ* C

/-- The right-hand side obtained by eliminating the `y`-variables from row `(a, r)`. -/
private def sVal {m : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) (rs a : Fin m → ℤ) (r : ℤ) : ℤ :=
  S.det * r - (a ᵥ* S.adjugate) ⬝ᵥ rs

/-- The eliminated `δ`-system matrix. -/
private def Rmat {t m q : ℕ} (E : Fin q → BlockEq t m) (rows : Fin t → Fin m ↪ Fin q) :
    Matrix (Fin q) (Fin m) ℤ :=
  Matrix.of fun i => rhoVec (selA E (rows (E i).slot)) (selC E (rows (E i).slot)) (E i).a (E i).c

/-- The eliminated `δ`-system right-hand side. -/
private def sVec {t m q : ℕ} (E : Fin q → BlockEq t m) (rows : Fin t → Fin m ↪ Fin q) :
    Fin q → ℤ :=
  fun i => sVal (selA E (rows (E i).slot)) (selR E (rows (E i).slot)) (E i).a (E i).r

private theorem det_intMatrixToRat' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (intMatrixToRat M).det = (M.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det M).symm

private theorem intVecToRat_rhoVec {m : ℕ} (S C : Matrix (Fin m) (Fin m) ℤ) (a c : Fin m → ℤ) :
    intVecToRat (rhoVec S C a c) = (intMatrixToRat S).det • intVecToRat c -
      (intVecToRat a ᵥ* (intMatrixToRat S).adjugate) ᵥ* intMatrixToRat C := by
  rw [det_intMatrixToRat', adjugate_intMatrixToRat, intVecToRat_vecMul, intVecToRat_vecMul]
  ext j; simp [rhoVec, intVecToRat]

private theorem cast_sVal {m : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) (rs a : Fin m → ℤ) (r : ℤ) :
    (sVal S rs a r : ℚ) = (intMatrixToRat S).det * r -
      (intVecToRat a ᵥ* (intMatrixToRat S).adjugate) ⬝ᵥ intVecToRat rs := by
  rw [det_intMatrixToRat', adjugate_intMatrixToRat, intVecToRat_vecMul, intVecToRat_dotProduct]
  simp [sVal]

private theorem rho_identity {m : ℕ} (S C : Matrix (Fin m) (Fin m) ℚ) (rs a c y δ : Fin m → ℚ)
    (r : ℚ) (hsys : S *ᵥ y + C *ᵥ δ = rs) (hrow : a ⬝ᵥ y + c ⬝ᵥ δ = r) :
    (S.det • c - (a ᵥ* S.adjugate) ᵥ* C) ⬝ᵥ δ = S.det * r - (a ᵥ* S.adjugate) ⬝ᵥ rs := by
  have h1 : S.det • y = S.adjugate *ᵥ (rs - C *ᵥ δ) := by
    rw [det_smul_eq_adjugate_mulVec, ← hsys, add_sub_cancel_right]
  have h2 : a ⬝ᵥ (S.det • y) = (a ᵥ* S.adjugate) ⬝ᵥ (rs - C *ᵥ δ) := by
    rw [h1, Matrix.dotProduct_mulVec]
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, Matrix.dotProduct_mulVec] at h2
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ← hrow]
  linarith

private theorem kernel_identity {m : ℕ} (S C : Matrix (Fin m) (Fin m) ℚ) (hS : S.det ≠ 0)
    (a c δ : Fin m → ℚ) :
    a ⬝ᵥ (-(S.det⁻¹) • (S.adjugate *ᵥ (C *ᵥ δ))) + c ⬝ᵥ δ =
      S.det⁻¹ * ((S.det • c - (a ᵥ* S.adjugate) ᵥ* C) ⬝ᵥ δ) := by
  rw [dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS,
    one_mul]
  ring

private theorem slot_select {t m q : ℕ} (E : Fin q → BlockEq t m)
    (huniq : ∀ (y' : Fin t → Fin m → ℚ) (δ' : Fin m → ℚ),
      (∀ i, (E i).eval y' δ' = 0) → y' = 0 ∧ δ' = 0) (k : Fin t) :
    ∃ rows : Fin m ↪ Fin q, (∀ l, (E (rows l)).slot = k) ∧ (selA E rows).det ≠ 0 := by
  classical
  let P : Matrix (Fin q) (Fin m) ℚ :=
    Matrix.of fun i j => if (E i).slot = k then ((E i).a j : ℚ) else 0
  have hker : ∀ z : Fin m → ℚ, P *ᵥ z = 0 → z = 0 := by
    intro z hz
    have h := (huniq (Pi.single k z) 0 fun i => ?_).1
    · simpa using congrFun h k
    · have hzi := congrFun hz i
      by_cases hi : (E i).slot = k
      · simpa [BlockEq.eval, hi, P, Matrix.mulVec, dotProduct, intVecToRat] using hzi
      · simp [BlockEq.eval, hi]
  obtain ⟨rows, hdet⟩ := exists_rows_det_ne_zero P hker
  have hslot : ∀ l, (E (rows l)).slot = k := by
    intro l
    by_contra hl
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero l fun j => by simp [P, hl])
  refine ⟨rows, hslot, fun h0 => hdet ?_⟩
  have hsub : P.submatrix rows id = intMatrixToRat (selA E rows) := by
    ext l j; simp [P, hslot l, intMatrixToRat, selA]
  rw [hsub, det_intMatrixToRat', h0, Int.cast_zero]

private theorem slot_system {t m q : ℕ} (E : Fin q → BlockEq t m) (y : Fin t → Fin m → ℚ)
    (δ : Fin m → ℚ) (hsol : ∀ i, (E i).eval y δ = ((E i).r : ℚ)) (k : Fin t)
    (rows : Fin m ↪ Fin q) (hslot : ∀ l, (E (rows l)).slot = k) :
    intMatrixToRat (selA E rows) *ᵥ y k + intMatrixToRat (selC E rows) *ᵥ δ =
      intVecToRat (selR E rows) := by
  ext l
  have h := hsol (rows l)
  rw [BlockEq.eval, hslot l] at h
  simpa [Matrix.mulVec, intMatrixToRat, selA, selC, selR, intVecToRat, dotProduct] using h

private theorem natAbs_dotProduct_le {m : ℕ} (v w : Fin m → ℤ) (A B : ℕ)
    (hv : ∀ j, (v j).natAbs ≤ A) (hw : ∀ j, (w j).natAbs ≤ B) :
    (v ⬝ᵥ w).natAbs ≤ m * (A * B) := by
  unfold dotProduct
  calc (∑ j, v j * w j).natAbs ≤ ∑ j, (v j * w j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j : Fin m, A * B := Finset.sum_le_sum fun j _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hv j) (hw j)
    _ = m * (A * B) := by simp

private theorem row_l1_le {m Δ : ℕ} (S : Matrix (Fin m) (Fin m) ℤ)
    (hS : ∀ l j, (S l j).natAbs ≤ Δ) (l : Fin m) : ∑ j, (S l j).natAbs ≤ m * Δ + 1 :=
  calc ∑ j, (S l j).natAbs ≤ ∑ _j : Fin m, Δ := Finset.sum_le_sum fun j _ => hS l j
    _ = m * Δ := by simp
    _ ≤ m * Δ + 1 := Nat.le_succ _

private theorem rhoVec_row_le {m Δ : ℕ} (S C : Matrix (Fin m) (Fin m) ℤ) (a c : Fin m → ℤ)
    (hS : ∀ l j, (S l j).natAbs ≤ Δ) (hC : ∀ l j, (C l j).natAbs ≤ Δ)
    (ha : ∀ j, (a j).natAbs ≤ Δ) (hc : ∀ j, (c j).natAbs ≤ Δ) :
    ∑ j, (rhoVec S C a c j).natAbs ≤ blockRowBound m Δ := by
  have hadj : ∀ p l, (S.adjugate p l).natAbs ≤ blockDetBound m Δ :=
    natAbs_adjugate_le S _ (by omega) (row_l1_le S hS)
  have hdet : S.det.natAbs ≤ blockDetBound m Δ :=
    det_natAbs_le_pow_of_row_l1_le S _ (row_l1_le S hS)
  have hw : ∀ l, ((a ᵥ* S.adjugate) l).natAbs ≤ m * Δ * blockDetBound m Δ := fun l =>
    (natAbs_dotProduct_le a (fun p => S.adjugate p l) Δ _ ha fun p => hadj p l).trans
      (le_of_eq (Nat.mul_assoc _ _ _).symm)
  have hentry : ∀ j, (rhoVec S C a c j).natAbs ≤
      blockDetBound m Δ * Δ + m * (m * Δ * blockDetBound m Δ) * Δ := fun j => by
    have h2 := natAbs_dotProduct_le (a ᵥ* S.adjugate) (fun l => C l j) _ Δ hw fun l => hC l j
    rw [← Nat.mul_assoc] at h2
    calc (rhoVec S C a c j).natAbs
        = (S.det * c j - (a ᵥ* S.adjugate) ⬝ᵥ (fun l => C l j)).natAbs := rfl
      _ ≤ (S.det * c j).natAbs + ((a ᵥ* S.adjugate) ⬝ᵥ (fun l => C l j)).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ blockDetBound m Δ * Δ + m * (m * Δ * blockDetBound m Δ) * Δ := by
          rw [Int.natAbs_mul]; exact Nat.add_le_add (Nat.mul_le_mul hdet (hc j)) h2
  calc ∑ j, (rhoVec S C a c j).natAbs
      ≤ ∑ _j : Fin m, (blockDetBound m Δ * Δ + m * (m * Δ * blockDetBound m Δ) * Δ) :=
        Finset.sum_le_sum fun j _ => hentry j
    _ = m * (blockDetBound m Δ * Δ + m * (m * Δ * blockDetBound m Δ) * Δ) := by simp
    _ ≤ blockRowBound m Δ := Nat.le_succ _

/-- **Denominators of block systems.** Consider a system of block equations
`a_i ⬝ᵥ y_{slot i} + c_i ⬝ᵥ δ = r_i` with integer coefficients of absolute value at most `Δ` whose
homogeneous version has only the trivial solution. Then every coordinate of its solution
`(y, δ)` becomes an integer after multiplication by `(blockDenBound m Δ)!`. -/
theorem blockEq_denominators {t m q Δ : ℕ} (E : Fin q → BlockEq t m)
    (hΔ : ∀ i j, ((E i).a j).natAbs ≤ Δ ∧ ((E i).c j).natAbs ≤ Δ)
    (y : Fin t → Fin m → ℚ) (δ : Fin m → ℚ)
    (hsol : ∀ i, (E i).eval y δ = ((E i).r : ℚ))
    (huniq : ∀ (y' : Fin t → Fin m → ℚ) (δ' : Fin m → ℚ),
      (∀ i, (E i).eval y' δ' = 0) → y' = 0 ∧ δ' = 0) :
    (∀ k j, ∃ w : ℤ, ((blockDenBound m Δ).factorial : ℚ) * y k j = w) ∧
    (∀ j, ∃ w : ℤ, ((blockDenBound m Δ).factorial : ℚ) * δ j = w) := by
  classical
  choose rows hslot hdetS using fun k => slot_select E huniq k
  have hSq : ∀ k, (intMatrixToRat (selA E (rows k))).det ≠ 0 := fun k => by
    rw [det_intMatrixToRat']; exact_mod_cast hdetS k
  have hRδ : intMatrixToRat (Rmat E rows) *ᵥ δ = intVecToRat (sVec E rows) := by
    ext i
    have hsys := slot_system E y δ hsol _ (rows (E i).slot) (hslot _)
    have hrow := hsol i
    rw [BlockEq.eval] at hrow
    have h := rho_identity _ _ _ _ _ _ _ _ hsys hrow
    rw [← intVecToRat_rhoVec, ← cast_sVal] at h
    exact h
  have hRker : ∀ δ' : Fin m → ℚ, intMatrixToRat (Rmat E rows) *ᵥ δ' = 0 → δ' = 0 := by
    intro δ' hδ'
    refine (huniq (fun k => -((intMatrixToRat (selA E (rows k))).det⁻¹) •
      ((intMatrixToRat (selA E (rows k))).adjugate *ᵥ
        (intMatrixToRat (selC E (rows k)) *ᵥ δ'))) δ' fun i => ?_).2
    rw [BlockEq.eval, kernel_identity _ _ (hSq _), ← intVecToRat_rhoVec]
    have h : intVecToRat (rhoVec (selA E (rows (E i).slot)) (selC E (rows (E i).slot))
        (E i).a (E i).c) ⬝ᵥ δ' = 0 := congrFun hδ' i
    rw [h, mul_zero]
  obtain ⟨rowsT, hT⟩ := exists_rows_det_ne_zero (intMatrixToRat (Rmat E rows)) hRker
  have hT' : ((Rmat E rows).submatrix rowsT id).det ≠ 0 := fun h0 => hT (by
    change (intMatrixToRat ((Rmat E rows).submatrix rowsT id)).det = 0
    rw [det_intMatrixToRat', h0, Int.cast_zero])
  set T := (Rmat E rows).submatrix rowsT id with hTdef
  have hTδ : intMatrixToRat T *ᵥ δ = intVecToRat (sVec E rows ∘ rowsT) := by
    ext l; exact congrFun hRδ (rowsT l)
  have hvT : (T.det : ℚ) • δ = intVecToRat (T.adjugate *ᵥ (sVec E rows ∘ rowsT)) := by
    have h := det_smul_eq_adjugate_mulVec (intMatrixToRat T) δ
    rwa [hTδ, det_intMatrixToRat', adjugate_intMatrixToRat, intMatrixToRat_mulVec] at h
  have hTbound : T.det.natAbs ≤ blockRowBound m Δ ^ m := by
    refine det_natAbs_le_pow_of_row_l1_le T _ fun l => ?_
    exact rhoVec_row_le _ _ _ _ (fun l' j => (hΔ _ j).1) (fun l' j => (hΔ _ j).2)
      (fun j => (hΔ _ j).1) (fun j => (hΔ _ j).2)
  have hBpos : 0 < blockDetBound m Δ := pow_pos (Nat.succ_pos _) _
  refine ⟨fun k j => ?_, fun j => ?_⟩
  · have hD := det_natAbs_le_pow_of_row_l1_le (selA E (rows k)) _
      (row_l1_le (selA E (rows k)) fun l j => (hΔ _ j).1)
    refine factorial_mul_int_of_mul_int (z := T.det * (selA E (rows k)).det)
      (mul_ne_zero hT' (hdetS k)) ?_ ?_
    · rw [Int.natAbs_mul, blockDenBound, Nat.mul_comm]
      exact Nat.mul_le_mul hD hTbound
    · have hsys := slot_system E y δ hsol k (rows k) (hslot k)
      have h1 := det_smul_eq_adjugate_mulVec (intMatrixToRat (selA E (rows k))) (y k)
      rw [eq_sub_of_add_eq hsys, det_intMatrixToRat', adjugate_intMatrixToRat] at h1
      have hcast : intVecToRat (T.det • selR E (rows k) -
          selC E (rows k) *ᵥ (T.adjugate *ᵥ (sVec E rows ∘ rowsT))) =
          (T.det : ℚ) • (intVecToRat (selR E (rows k)) -
            intMatrixToRat (selC E (rows k)) *ᵥ δ) := by
        rw [smul_sub, ← Matrix.mulVec_smul, hvT, intMatrixToRat_mulVec]
        ext l; simp [intVecToRat]
      have h2 : ((T.det * (selA E (rows k)).det : ℤ) : ℚ) • y k =
          intVecToRat ((selA E (rows k)).adjugate *ᵥ (T.det • selR E (rows k) -
            selC E (rows k) *ᵥ (T.adjugate *ᵥ (sVec E rows ∘ rowsT)))) := by
        rw [← intMatrixToRat_mulVec, hcast, Matrix.mulVec_smul, ← h1, smul_smul, Int.cast_mul]
      exact ⟨_, congrFun h2 j⟩
  · refine factorial_mul_int_of_mul_int (z := T.det) hT' ?_ ⟨_, congrFun hvT j⟩
    rw [blockDenBound]
    exact hTbound.trans (Nat.le_mul_of_pos_left _ hBpos)
end BlockDenominators


/-! ## Section 6: The Separation Linear Program with Fixed Integer Data -/

section SeparationLP

/-- Variables `(Λ, δ)` of the separation linear program with `t` mixing rows. -/
abbrev MixVar (t m : ℕ) : Type := (Fin t × Fin m) ⊕ Fin m

/-- The multiplier row `λ_k` stored in a variable vector. -/
def getLam {t m : ℕ} (X : MixVar t m → ℚ) (k : Fin t) : Fin m → ℚ :=
  fun j => X (Sum.inl (k, j))

/-- The vector `δ` stored in a variable vector. -/
def getDel {t m : ℕ} (X : MixVar t m → ℚ) : Fin m → ℚ :=
  fun j => X (Sum.inr j)

/-- Pack multiplier rows `y` and a vector `δ` into one variable vector. -/
def packVar {t m : ℕ} (y : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) : MixVar t m → ℚ :=
  Sum.elim (fun p => y p.1 p.2) δ

/-- Unpacking the multiplier rows of a packed vector. -/
@[simp]
theorem getLam_packVar {t m : ℕ} (y : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) :
    getLam (packVar y δ) = y := rfl

/-- Unpacking the vector `δ` of a packed vector. -/
@[simp]
theorem getDel_packVar {t m : ℕ} (y : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) :
    getDel (packVar y δ) = δ := rfl

/-- The coefficient vector of a block equation acting on packed variables. -/
def BlockEq.vec {t m : ℕ} (e : BlockEq t m) : MixVar t m → ℚ :=
  Sum.elim (fun p => if p.1 = e.slot then (e.a p.2 : ℚ) else 0) fun j => (e.c j : ℚ)

/-- Evaluating a block equation is a dot product with its coefficient vector. -/
theorem BlockEq.vec_dotProduct {t m : ℕ} (e : BlockEq t m) (X : MixVar t m → ℚ) :
    e.vec ⬝ᵥ X = e.eval (getLam X) (getDel X) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, BlockEq.vec, Sum.elim_inl,
    Sum.elim_inr, BlockEq.eval, intVecToRat, getLam, getDel, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Integer unit vector `e_j`. -/
def unitZ {m : ℕ} (j : Fin m) : Fin m → ℤ :=
  Pi.single j 1

private theorem intVecToRat_zero' {m : ℕ} : intVecToRat (0 : Fin m → ℤ) = 0 := by
  ext j; simp [intVecToRat]

private theorem intVecToRat_neg' {m : ℕ} (v : Fin m → ℤ) :
    intVecToRat (-v) = -intVecToRat v := by
  ext j; simp [intVecToRat]

private theorem unitZ_dotProduct {m : ℕ} (j : Fin m) (v : Fin m → ℚ) :
    intVecToRat (unitZ j) ⬝ᵥ v = v j := by
  simp [intVecToRat, unitZ, dotProduct, Pi.single_apply]

private theorem col_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin n)
    (v : Fin m → ℚ) : intVecToRat (fun j => A j i) ⬝ᵥ v = ((intMatToRat A)ᵀ *ᵥ v) i := by
  simp [intVecToRat, dotProduct, Matrix.mulVec, Matrix.transpose_apply]

private theorem negCol_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin n)
    (v : Fin m → ℚ) : intVecToRat (fun j => -A j i) ⬝ᵥ v = -((intMatToRat A)ᵀ *ᵥ v) i := by
  simp [intVecToRat, dotProduct, Matrix.mulVec, Matrix.transpose_apply]

/-- The single-slot constraints of row `k`: `λ_k A = α_k`, `0 ≤ λ_k b - θ_k ≤ 1`,
`λ_k + δ ≥ 0`, and `δ ≥ 0`, each written as `eval ≤ r`. -/
def slotRows {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (k : Fin t) : List (BlockEq t m) :=
  ((List.finRange n).flatMap fun i =>
      [⟨k, fun j => A j i, 0, α k i⟩, ⟨k, fun j => -A j i, 0, -α k i⟩]) ++
    [⟨k, b, 0, θ k + 1⟩, ⟨k, -b, 0, -θ k⟩] ++
    ((List.finRange m).flatMap fun j => [⟨k, -unitZ j, -unitZ j, 0⟩, ⟨k, 0, -unitZ j, 0⟩])

/-- All single-slot constraints of the separation linear program. -/
def blockRows {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) : List (BlockEq t m) :=
  (List.finRange t).flatMap (slotRows A b α θ)

/-- The monotonicity constraint `β_k ≤ β_{k+1}` in packed form. -/
def monoRow {m t : ℕ} (b : Fin m → ℤ) (θ : Fin t → ℤ) (k : Fin (t - 1)) :
    (MixVar t m → ℚ) × ℚ :=
  ((⟨⟨k.val, by omega⟩, b, 0, 0⟩ : BlockEq t m).vec -
      (⟨⟨k.val + 1, by omega⟩, b, 0, 0⟩ : BlockEq t m).vec,
    (θ ⟨k.val, by omega⟩ : ℚ) - θ ⟨k.val + 1, by omega⟩)

/-- Constraint list of the separation linear program for fixed `(α, θ)`. -/
def lpRows {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) : List ((MixVar t m → ℚ) × ℚ) :=
  (blockRows A b α θ).map (fun e => (e.vec, (e.r : ℚ))) ++
    (List.finRange (t - 1)).map (monoRow b θ)

/-- The value `β_k = λ_k ⬝ b - θ_k` at a packed point. -/
def lpBeta {m t : ℕ} (b : Fin m → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ) (k : Fin t) : ℚ :=
  getLam X k ⬝ᵥ intVecToRat b - θ k

private theorem monoRow_dotProduct {m t : ℕ} (b : Fin m → ℤ) (θ : Fin t → ℤ)
    (k : Fin (t - 1)) (X : MixVar t m → ℚ) :
    (monoRow b θ k).1 ⬝ᵥ X - (monoRow b θ k).2 =
      lpBeta b θ X ⟨k.val, by omega⟩ - lpBeta b θ X ⟨k.val + 1, by omega⟩ := by
  simp only [monoRow, sub_dotProduct, BlockEq.vec_dotProduct, BlockEq.eval, intVecToRat_zero',
    zero_dotProduct, add_zero, lpBeta, dotProduct_comm (intVecToRat b)]
  ring

private theorem forall_mem_flatMap' {α β : Type*} (l : List α) (f : α → List β) (p : β → Prop) :
    (∀ x ∈ l.flatMap f, p x) ↔ ∀ a ∈ l, ∀ x ∈ f a, p x := by
  simp only [List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

/-- Feasibility of the single-slot constraints of row `k`, written out. -/
theorem slotRows_feasible_iff {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (k : Fin t) (y : Fin t → Fin m → ℚ)
    (δ : Fin m → ℚ) :
    (∀ e ∈ slotRows A b α θ k, e.eval y δ ≤ e.r) ↔
      ((∀ i, ((intMatToRat A)ᵀ *ᵥ y k) i = (α k i : ℚ)) ∧
        (0 ≤ y k ⬝ᵥ intVecToRat b - θ k ∧ y k ⬝ᵥ intVecToRat b - θ k ≤ 1) ∧
        (∀ j, 0 ≤ δ j ∧ -y k j ≤ δ j)) := by
  simp only [slotRows, List.forall_mem_append, forall_mem_flatMap', List.forall_mem_cons,
    List.mem_finRange, forall_const, BlockEq.eval, intVecToRat_zero', zero_dotProduct, add_zero,
    intVecToRat_neg', neg_dotProduct, col_dotProduct, unitZ_dotProduct, zero_add,
    dotProduct_comm (intVecToRat b), Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_zero,
    negCol_dotProduct, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨⟨h1, hb1, hb2⟩, h3⟩
    exact ⟨fun i => le_antisymm (h1 i).1 (by linarith [(h1 i).2]), ⟨by linarith, by linarith⟩,
      fun j => ⟨by linarith [(h3 j).2], by linarith [(h3 j).1]⟩⟩
  · rintro ⟨h1, ⟨hb1, hb2⟩, h3⟩
    exact ⟨⟨fun i => ⟨(h1 i).le, by rw [h1 i]⟩, by linarith, by linarith⟩,
      fun j => ⟨by linarith [(h3 j).2], by linarith [(h3 j).1]⟩⟩

/-- Feasibility of the constraint list, written out. -/
theorem lpRows_feasible_iff {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ) :
    (∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X ≤ g.2) ↔
      ((∀ k i, ((intMatToRat A)ᵀ *ᵥ getLam X k) i = (α k i : ℚ)) ∧
        (∀ k, 0 ≤ lpBeta b θ X k ∧ lpBeta b θ X k ≤ 1) ∧
        (∀ k : Fin (t - 1), lpBeta b θ X ⟨k.val, by omega⟩ ≤ lpBeta b θ X ⟨k.val + 1, by omega⟩) ∧
        (∀ j, 0 ≤ getDel X j) ∧ (∀ k j, -getLam X k j ≤ getDel X j)) := by
  have hblk : (∀ g ∈ (blockRows A b α θ).map (fun e => (e.vec, (e.r : ℚ))), g.1 ⬝ᵥ X ≤ g.2) ↔
      ∀ k, ∀ e ∈ slotRows A b α θ k, e.eval (getLam X) (getDel X) ≤ e.r := by
    simp only [List.forall_mem_map, blockRows, forall_mem_flatMap', List.mem_finRange,
      forall_const, BlockEq.vec_dotProduct]
  have hmono : (∀ g ∈ (List.finRange (t - 1)).map (monoRow b θ), g.1 ⬝ᵥ X ≤ g.2) ↔
      ∀ k : Fin (t - 1), lpBeta b θ X ⟨k.val, by omega⟩ ≤ lpBeta b θ X ⟨k.val + 1, by omega⟩ := by
    simp only [List.forall_mem_map, List.mem_finRange, forall_const]
    refine forall_congr' fun k => ?_
    have := monoRow_dotProduct b θ k X
    constructor <;> intro h <;> linarith
  rw [lpRows, List.forall_mem_append, hblk, hmono]
  simp only [slotRows_feasible_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (h1 k).1, fun k => (h1 k).2.1, h2, fun j => ((h1 ⟨0, ht⟩).2.2 j).1,
      fun k j => ((h1 k).2.2 j).2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun k => ⟨h1 k, h2 k, fun j => ⟨h4 j, h5 k j⟩⟩, h3⟩


/-- The separation-problem solution determined by a packed point, with `(α, θ)` fixed and
`z_k = α_k ⬝ x̂ - θ_k`. -/
def solOf {m n t : ℕ} (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ)
    (xhat : Fin n → ℚ) (X : MixVar t m → ℚ) : MixSepSol m n t where
  lam := getLam X
  alpha := α
  theta := θ
  z := fun k => (fun i => (α k i : ℚ)) ⬝ᵥ xhat - θ k
  beta := lpBeta b θ X
  delta := getDel X

private theorem monotone_iff_adjacent {t : ℕ} (ht : 0 < t) (f : Fin t → ℚ) :
    (∀ k : Fin (t - 1), f ⟨k.val, by omega⟩ ≤ f ⟨k.val + 1, by omega⟩) ↔ Monotone f := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [Fin.monotone_iff_le_succ]
  exact ⟨fun h k => h ⟨k.val, by simp⟩, fun h k => h ⟨k.val, by have := k.isLt; omega⟩⟩

private theorem strictMono_of_adjacent {t : ℕ} (ht : 0 < t) (f : Fin t → ℚ)
    (h : ∀ k : Fin (t - 1), f ⟨k.val, by omega⟩ < f ⟨k.val + 1, by omega⟩) : StrictMono f := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [Fin.strictMono_iff_lt_succ]
  exact fun k => h ⟨k.val, by simp⟩

/-- For `α` vanishing outside `I`, feasibility of the constraint list is exactly feasibility of
the associated separation-problem solution. -/
theorem lpRows_feasible_iff_mixSepFeas {m n t : ℕ} (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {α : Fin t → Fin n → ℤ} (θ : Fin t → ℤ)
    (hαI : ∀ k, ∀ i ∉ I, α k i = 0) (xhat : Fin n → ℚ) (X : MixVar t m → ℚ) :
    (∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X ≤ g.2) ↔
      IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat (solOf b α θ xhat X) := by
  rw [lpRows_feasible_iff ht, monotone_iff_adjacent ht]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, hαI, fun k => ?_, fun _ => rfl, h3, h2, h4, h5⟩
    change (fun i => (α k i : ℚ)) ⬝ᵥ xhat - θ k = ((intMatToRat A)ᵀ *ᵥ getLam X k) ⬝ᵥ xhat - θ k
    rw [show (intMatToRat A)ᵀ *ᵥ getLam X k = fun i => (α k i : ℚ) from funext (h1 k)]
  · rintro ⟨h1, -, -, -, h5, h6, h7, h8⟩
    exact ⟨h1, h6, h5, h7, h8⟩

/-- A feasible separation-problem solution is recovered from its packed `(Λ, δ)`. -/
theorem solOf_packVar_eq {m n t : ℕ} {I : Finset (Fin n)} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) {xhat : Fin n → ℚ} {sol : MixSepSol m n t}
    (hfeas : IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat sol) :
    solOf b sol.alpha sol.theta xhat (packVar sol.lam sol.delta) = sol := by
  obtain ⟨h1, -, h3, h4, -⟩ := hfeas
  cases sol with
  | mk lam alpha theta z beta delta =>
    dsimp only at h1 h3 h4
    simp only [solOf, getLam_packVar, getDel_packVar, MixSepSol.mk.injEq, true_and, and_true]
    constructor
    · funext k
      rw [h3 k, show (intMatToRat A)ᵀ *ᵥ lam k = fun i => (alpha k i : ℚ) from funext (h1 k)]
    · funext k
      exact (h4 k).symm

private theorem mem_lpRows_of_mem_slotRows {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {α : Fin t → Fin n → ℤ} {θ : Fin t → ℤ} {k : Fin t} {e : BlockEq t m}
    (he : e ∈ slotRows A b α θ k) : (e.vec, (e.r : ℚ)) ∈ lpRows A b α θ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, he⟩,
    rfl⟩)

/-- The feasible region of the separation linear program is pointed. -/
theorem lpRows_pointed {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (d : MixVar t m → ℚ)
    (hd : ∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ d = 0) : d = 0 := by
  have hslot : ∀ k, ∀ e ∈ slotRows A b α θ k, e.eval (getLam d) (getDel d) = 0 :=
    fun k e he => by rw [← BlockEq.vec_dotProduct]; exact hd _ (mem_lpRows_of_mem_slotRows he)
  have hmem1 : ∀ k j, (⟨k, 0, -unitZ j, 0⟩ : BlockEq t m) ∈ slotRows A b α θ k := fun k j =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)
  have hmem2 : ∀ k j, (⟨k, -unitZ j, -unitZ j, 0⟩ : BlockEq t m) ∈ slotRows A b α θ k :=
    fun k j => List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩)
  have hdel : ∀ j, getDel d j = 0 := fun j => by
    have h := hslot ⟨0, ht⟩ _ (hmem1 ⟨0, ht⟩ j)
    simp only [BlockEq.eval, intVecToRat_zero', zero_dotProduct, intVecToRat_neg', neg_dotProduct,
      unitZ_dotProduct, zero_add, neg_eq_zero] at h
    exact h
  have hlam : ∀ k j, getLam d k j = 0 := fun k j => by
    have h := hslot k _ (hmem2 k j)
    simp only [BlockEq.eval, intVecToRat_neg', neg_dotProduct, unitZ_dotProduct, hdel j] at h
    linarith
  funext p
  rcases p with ⟨k, j⟩ | j
  · exact hlam k j
  · exact hdel j

/-! ### Both mixing types at once -/

/-- Objective of `Mix-Sep-I` (`ty = true`) or `Mix-Sep-II` (`ty = false`). -/
def _root_.PNP.DashG09MixingBoundsAndProofLengthCore.MixSepSol.mixObj {m n t : ℕ} (ty : Bool)
    (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) : ℚ :=
  bif ty then sol.mix1Obj ht A b xhat else sol.mix2Obj ht A b xhat

/-- Type I (`ty = true`) or Type II (`ty = false`) mixing inequality generated by `Λ`. -/
def mixGenIneq {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) : GeIneq n :=
  bif ty then mix1GenIneq ht A b Λ else mix2GenIneq ht A b Λ

/-- Mixing matrices give separation-problem solutions of the same objective value. -/
theorem mixSep_sol_of_matrix {m n t : ℕ} (ty : Bool) (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b)
    (t₀ : ℕ) (ht₀ : 0 < t₀) (hle : t₀ ≤ t) (Λ₀ : Fin t₀ → Fin m → ℚ)
    (hΛ₀ : IsMixingMatrix I A b Λ₀) :
    ∃ sol : MixSepSol m n t, IsMixSepFeas I A b xhat sol ∧
      sol.mixObj ty ht A b xhat = violGeIneq (mixGenIneq ty ht₀ A b Λ₀) xhat := by
  cases ty
  · exact (lemma3_4_mixSepII_equiv ht A b hx).1 t₀ ht₀ hle Λ₀ hΛ₀
  · exact (lemma3_3_mixSepI_equiv ht A b hx).1 t₀ ht₀ hle Λ₀ hΛ₀

/-- Feasible separation-problem solutions are dominated by mixing inequalities. -/
theorem mixSep_matrix_of_sol {m n t : ℕ} (ty : Bool) (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b)
    (sol : MixSepSol m n t) (hfeas : IsMixSepFeas I A b xhat sol) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ) (hΛ' : IsMixingMatrix I A b Λ'),
      t' ≤ t ∧ sol.mixObj ty ht A b xhat ≤ violGeIneq (mixGenIneq ty hΛ'.1 A b Λ') xhat := by
  cases ty
  · exact (lemma3_4_mixSepII_equiv ht A b hx).2 sol hfeas
  · exact (lemma3_3_mixSepI_equiv ht A b hx).2 sol hfeas

/-- Mixing inequalities are violated by at most `1` on `gePoly A b`. -/
theorem mixGenIneq_viol_le_one {m n t : ℕ} (ty : Bool) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    violGeIneq (mixGenIneq ty hΛ.1 A b Λ) x ≤ 1 := by
  have h0 : ∀ s : ℚ, 0 ≤ s → (1 / 2 : ℚ) * (1 - 1 / s) ≤ 1 := fun s hs => by
    have : 0 ≤ 1 / s := div_nonneg zero_le_one hs
    linarith
  cases ty
  · exact le_trans (corollary3_2_mix2_violation_le A b hΛ hx) (h0 _ (Nat.cast_nonneg _))
  · exact le_trans (corollary3_2_mix1_violation_le A b hΛ hx) (h0 _ (by positivity))

/-- Deleting a tied row preserves feasibility and both objectives. -/
theorem mixSepSol_drop_tie' {m n t : ℕ} (ty : Bool) (ht : 1 < t) {I : Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {xhat : Fin n → ℚ}
    (sol : MixSepSol m n t) (hfeas : IsMixSepFeas I A b xhat sol)
    (j : Fin t) (hj : 0 < j.val) (htie : sol.beta j = sol.beta ⟨j.val - 1, by omega⟩) :
    ∃ sol' : MixSepSol m n (t - 1), IsMixSepFeas I A b xhat sol' ∧
      sol'.mixObj ty (by omega) A b xhat = sol.mixObj ty (by omega) A b xhat := by
  obtain ⟨sol', hf, h1, h2⟩ := mixSepSol_drop_tie ht sol hfeas j hj htie
  exact ⟨sol', hf, by cases ty; exacts [h2, h1]⟩

private theorem sum_affine {t : ℕ} (F G H K : Fin t → ℚ) (s : ℚ)
    (h : ∀ k, F k = G k + s * (H k - K k)) :
    ∑ k, F k = ∑ k, G k + s * (∑ k, H k - ∑ k, K k) := by
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- Both objectives are affine in `(β, δ)` when `z` is fixed. -/
theorem mixObj_affine {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (S X Y Z : MixSepSol m n t) (s : ℚ)
    (hzS : S.z = X.z) (hzY : Y.z = X.z) (hzZ : Z.z = X.z)
    (hb : ∀ k, S.beta k = X.beta k + s * (Y.beta k - Z.beta k))
    (hd : ∀ j, S.delta j = X.delta j + s * (Y.delta j - Z.delta j)) :
    S.mixObj ty ht A b xhat = X.mixObj ty ht A b xhat +
      s * (Y.mixObj ty ht A b xhat - Z.mixObj ty ht A b xhat) := by
  have hdv : S.delta ⬝ᵥ (A *ᵥ xhat - b) = X.delta ⬝ᵥ (A *ᵥ xhat - b) +
      s * (Y.delta ⬝ᵥ (A *ᵥ xhat - b) - Z.delta ⬝ᵥ (A *ᵥ xhat - b)) :=
    sum_affine _ _ _ _ s fun j => by rw [hd]; ring
  have hsum : (∑ k : Fin t, if k.val = 0 then 0 else
        (S.beta k - S.beta ⟨k.val - 1, by omega⟩) * S.z k) =
      (∑ k : Fin t, if k.val = 0 then 0 else (X.beta k - X.beta ⟨k.val - 1, by omega⟩) * X.z k) +
      s * ((∑ k : Fin t, if k.val = 0 then 0 else
          (Y.beta k - Y.beta ⟨k.val - 1, by omega⟩) * Y.z k) -
        ∑ k : Fin t, if k.val = 0 then 0 else
          (Z.beta k - Z.beta ⟨k.val - 1, by omega⟩) * Z.z k) :=
    sum_affine _ _ _ _ s fun k => by
      split_ifs
      · ring
      · rw [hb, hb, hzS, hzY, hzZ]; ring
  cases ty
  · simp only [MixSepSol.mixObj, Bool.cond_false, MixSepSol.mix2Obj]
    rw [hdv, hsum, hb, hb, hzS, hzY, hzZ]
    ring
  · simp only [MixSepSol.mixObj, Bool.cond_true, MixSepSol.mix1Obj]
    rw [hdv, hsum, hb, hb, hzS, hzY, hzZ]
    ring

/-- Objective of the separation linear program at a packed point. -/
def lpObj {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (xhat : Fin n → ℚ) (X : MixVar t m → ℚ) : ℚ :=
  (solOf b α θ xhat X).mixObj ty ht (intMatToRat A) (intVecToRat b) xhat

/-- The linear-program objective is affine. -/
theorem lpObj_affine {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (xhat : Fin n → ℚ)
    (X Y : MixVar t m → ℚ) (s : ℚ) :
    lpObj ty ht A b α θ xhat (X + s • Y) =
      lpObj ty ht A b α θ xhat X +
        s * (lpObj ty ht A b α θ xhat Y - lpObj ty ht A b α θ xhat 0) := by
  refine mixObj_affine ty ht (intMatToRat A) (intVecToRat b) xhat (solOf b α θ xhat (X + s • Y))
    (solOf b α θ xhat X) (solOf b α θ xhat Y) (solOf b α θ xhat 0) s rfl rfl rfl
    (fun k => ?_) (fun j => ?_)
  · change (getLam X k + s • getLam Y k) ⬝ᵥ intVecToRat b - θ k =
      (getLam X k ⬝ᵥ intVecToRat b - θ k) +
        s * ((getLam Y k ⬝ᵥ intVecToRat b - θ k) - ((0 : Fin m → ℚ) ⬝ᵥ intVecToRat b - θ k))
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct]
    ring
  · change X (Sum.inr j) + s * Y (Sum.inr j) = X (Sum.inr j) + s * (Y (Sum.inr j) - 0)
    ring

/-- On `gePoly`, the linear-program objective is at most `1` at feasible points. -/
theorem lpObj_le_one {m n t : ℕ} (ty : Bool) (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {α : Fin t → Fin n → ℤ} (θ : Fin t → ℤ)
    (hαI : ∀ k, ∀ i ∉ I, α k i = 0) {xhat : Fin n → ℚ}
    (hx : xhat ∈ gePoly (intMatToRat A) (intVecToRat b)) (X : MixVar t m → ℚ)
    (hX : ∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X ≤ g.2) : lpObj ty ht A b α θ xhat X ≤ 1 := by
  have hf := (lpRows_feasible_iff_mixSepFeas ht A b θ hαI xhat X).mp hX
  obtain ⟨t', Λ', hΛ', -, hle⟩ := mixSep_matrix_of_sol ty ht _ _ hx _ hf
  exact le_trans hle (mixGenIneq_viol_le_one ty _ _ hΛ' hx)

end SeparationLP

/-! ## Section 7: Vertices Have Bounded Denominators (`Theorem 4.4`, `Corollary 4.5`) -/

section TermBound

/-- Uniform bound on the number of terms needed to separate with mixing inequalities. -/
def mixTermBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  (blockDenBound m (pureIntMaxAbs A b + 1)).factorial + 1

private theorem unitZ_natAbs_le {m : ℕ} (j j' : Fin m) : (unitZ j j').natAbs ≤ 1 := by
  unfold unitZ
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

/-- Every entry of a single-slot constraint is at most `pureIntMaxAbs A b + 1`. -/
theorem blockRows_entry_le {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) {e : BlockEq t m} (he : e ∈ blockRows A b α θ)
    (j : Fin m) :
    (e.a j).natAbs ≤ pureIntMaxAbs A b + 1 ∧ (e.c j).natAbs ≤ pureIntMaxAbs A b + 1 := by
  have hA : ∀ i, (A j i).natAbs ≤ pureIntMaxAbs A b + 1 := fun i =>
    le_trans (natAbs_entry_le_pureIntMaxAbs A b j i) (Nat.le_succ _)
  have hb : (b j).natAbs ≤ pureIntMaxAbs A b + 1 :=
    le_trans (natAbs_rhs_le_pureIntMaxAbs A b j) (Nat.le_succ _)
  have hu : ∀ j', (unitZ j' j).natAbs ≤ pureIntMaxAbs A b + 1 := fun j' =>
    le_trans (unitZ_natAbs_le j' j) (Nat.le_add_left _ _)
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp he
  simp only [slotRows, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with ((⟨i, rfl | rfl⟩ | rfl | rfl) | ⟨j', rfl | rfl⟩) <;>
    simp only [Pi.zero_apply, Pi.neg_apply, Int.natAbs_zero, Int.natAbs_neg] <;>
    exact ⟨by first | exact hA i | exact hb | exact hu j' | exact Nat.zero_le _,
      by first | exact hu j' | exact Nat.zero_le _⟩

/-- **Pigeonhole for bounded denominators.** A strictly increasing sequence in `[0, 1]` whose
entries are integer multiples of `1 / D` has at most `D + 1` terms. -/
theorem card_le_of_strictMono_den {t D : ℕ} (hD : 0 < D) (β : Fin t → ℚ) (hmono : StrictMono β)
    (h01 : ∀ k, 0 ≤ β k ∧ β k ≤ 1) (hden : ∀ k, ∃ w : ℤ, (D : ℚ) * β k = w) : t ≤ D + 1 := by
  classical
  choose w hw using hden
  have hw_mem : ∀ k, w k ∈ Finset.Icc (0 : ℤ) D := fun k => by
    have h0 : (0 : ℚ) ≤ w k := by rw [← hw]; exact mul_nonneg (Nat.cast_nonneg _) (h01 k).1
    have h1 : (w k : ℚ) ≤ D := by
      rw [← hw]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h01 k).2
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hinj : Function.Injective w := fun k1 k2 h => hmono.injective (by
    have h' : (D : ℚ) * β k1 = D * β k2 := by rw [hw, hw, h]
    exact mul_left_cancel₀ (by exact_mod_cast hD.ne') h')
  have hcard := Finset.card_le_card_of_injOn w (s := Finset.univ) (t := Finset.Icc (0 : ℤ) D)
    (fun k _ => hw_mem k) hinj.injOn
  simpa using hcard

/-- **Denominators of vertices.** At a vertex of the separation linear program whose
monotonicity constraints are all strict, every `β_k` is an integer multiple of
`1 / (blockDenBound m (pureIntMaxAbs A b + 1))!`. -/
theorem lp_vertex_beta_den {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ)
    (hvert : ∀ d, (∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X = g.2 → g.1 ⬝ᵥ d = 0) → d = 0)
    (hstrict : ∀ k : Fin (t - 1),
      lpBeta b θ X ⟨k.val, by omega⟩ < lpBeta b θ X ⟨k.val + 1, by omega⟩) (k : Fin t) :
    ∃ w : ℤ, ((blockDenBound m (pureIntMaxAbs A b + 1)).factorial : ℚ) * lpBeta b θ X k = w := by
  classical
  let rows := (blockRows A b α θ).filter fun e => decide (e.eval (getLam X) (getDel X) = e.r)
  let E : Fin rows.length → BlockEq t m := fun i => rows.get i
  have hEmem : ∀ i, E i ∈ blockRows A b α θ ∧ (E i).eval (getLam X) (getDel X) = (E i).r :=
    fun i => by
      have h := List.mem_filter.mp (List.get_mem rows i)
      simp only [decide_eq_true_eq] at h
      exact h
  have huniq : ∀ (y' : Fin t → Fin m → ℚ) (δ' : Fin m → ℚ),
      (∀ i, (E i).eval y' δ' = 0) → y' = 0 ∧ δ' = 0 := by
    intro y' δ' h
    have hd := hvert (packVar y' δ') fun g hg htight => by
      rcases List.mem_append.mp hg with hb | hm
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
        have herows : e ∈ rows := List.mem_filter.mpr
          ⟨he, by simpa [BlockEq.vec_dotProduct] using htight⟩
        obtain ⟨i, hi⟩ := List.get_of_mem herows
        rw [BlockEq.vec_dotProduct, getLam_packVar, getDel_packVar, ← hi]
        exact h i
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
        have h1 := monoRow_dotProduct b θ k X
        have h2 := hstrict k
        exact absurd htight (by intro heq; linarith)
    exact ⟨funext fun k => funext fun j => congrFun hd (Sum.inl (k, j)),
      funext fun j => congrFun hd (Sum.inr j)⟩
  obtain ⟨hy, -⟩ := blockEq_denominators E
    (fun i j => blockRows_entry_le A b α θ (hEmem i).1 j) (getLam X) (getDel X)
    (fun i => (hEmem i).2) huniq
  choose w hw using hy
  refine ⟨∑ j, w k j * b j - (blockDenBound m (pureIntMaxAbs A b + 1)).factorial * θ k, ?_⟩
  simp only [lpBeta, dotProduct, intVecToRat, mul_sub, Finset.mul_sum, ← mul_assoc, hw]
  push_cast
  ring

/-- **Term bound at vertices.** A vertex of the separation linear program whose monotonicity
constraints are all strict has at most `mixTermBound A b` rows. -/
theorem lp_vertex_card_le {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ)
    (hX : ∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X ≤ g.2)
    (hvert : ∀ d, (∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X = g.2 → g.1 ⬝ᵥ d = 0) → d = 0)
    (hstrict : ∀ k : Fin (t - 1),
      lpBeta b θ X ⟨k.val, by omega⟩ < lpBeta b θ X ⟨k.val + 1, by omega⟩) :
    t ≤ mixTermBound A b :=
  card_le_of_strictMono_den (Nat.factorial_pos _) _ (strictMono_of_adjacent ht _ hstrict)
    ((lpRows_feasible_iff ht A b α θ X).mp hX).2.1 (lp_vertex_beta_den A b α θ X hvert hstrict)

/-- Shared proof of `Theorem 4.4` and `Corollary 4.5`. -/
theorem bounded_terms_of_violated {m n : ℕ} (ty : Bool) (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {x : Fin n → ℚ}
    (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b)) {t : ℕ} (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ)
    (hviol : ¬ (mixGenIneq ty hΛ.1 (intMatToRat A) (intVecToRat b) Λ).Satisfies x) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ)
      (hΛ' : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ'),
      t' ≤ mixTermBound A b ∧
        ¬ (mixGenIneq ty hΛ'.1 (intMatToRat A) (intVecToRat b) Λ').Satisfies x := by
  classical
  let Aq := intMatToRat A
  let bq := intVecToRat b
  have hP : ∃ s, ∃ (Λ' : Fin s → Fin m → ℚ) (hΛ' : IsMixingMatrix I Aq bq Λ'),
      ¬ (mixGenIneq ty hΛ'.1 Aq bq Λ').Satisfies x := ⟨t, Λ, hΛ, hviol⟩
  obtain ⟨Λ₀, hΛ₀, hv₀⟩ := Nat.find_spec hP
  refine ⟨_, Λ₀, hΛ₀, ?_, hv₀⟩
  have ht₀ : 0 < Nat.find hP := hΛ₀.1
  obtain ⟨sol, hfeas, hobj⟩ :=
    mixSep_sol_of_matrix ty ht₀ Aq bq hx (Nat.find hP) ht₀ le_rfl Λ₀ hΛ₀
  have hpos : 0 < sol.mixObj ty ht₀ Aq bq x := by
    rw [hobj]; exact (violGeIneq_pos_iff _ _).mpr hv₀
  have hαI : ∀ k, ∀ i ∉ I, sol.alpha k i = 0 := hfeas.2.1
  have hX₀ : ∀ g ∈ lpRows A b sol.alpha sol.theta, g.1 ⬝ᵥ packVar sol.lam sol.delta ≤ g.2 := by
    rw [lpRows_feasible_iff_mixSepFeas ht₀ A b _ hαI x, solOf_packVar_eq A b hfeas]
    exact hfeas
  obtain ⟨X, hXf, hXobj, hXv⟩ := exists_vertex_of_list (lpRows A b sol.alpha sol.theta)
    (lpObj ty ht₀ A b sol.alpha sol.theta x) (lpObj_affine ty ht₀ A b sol.alpha sol.theta x)
    _ hX₀ (lpRows_pointed ht₀ A b sol.alpha sol.theta)
    ⟨1, lpObj_le_one ty ht₀ A b sol.theta hαI hx⟩
  have hobj₀ : lpObj ty ht₀ A b sol.alpha sol.theta x (packVar sol.lam sol.delta) =
      sol.mixObj ty ht₀ Aq bq x := by
    unfold lpObj; rw [solOf_packVar_eq A b hfeas]
  refine lp_vertex_card_le ht₀ A b _ _ X hXf hXv fun k => ?_
  by_contra hle
  push Not at hle
  have hfX := (lpRows_feasible_iff_mixSepFeas ht₀ A b sol.theta hαI x X).mp hXf
  have hmono : Monotone (solOf b sol.alpha sol.theta x X).beta := hfX.2.2.2.2.1
  have hk1 : 1 < Nat.find hP := by have := k.isLt; omega
  have hidx : (⟨k.val + 1 - 1, by omega⟩ : Fin (Nat.find hP)) = ⟨k.val, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel _ _)
  have htie : (solOf b sol.alpha sol.theta x X).beta ⟨k.val + 1, by omega⟩ =
      (solOf b sol.alpha sol.theta x X).beta ⟨k.val + 1 - 1, by omega⟩ := by
    rw [hidx]
    exact le_antisymm hle (hmono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  obtain ⟨sol', hf', hob'⟩ := mixSepSol_drop_tie' ty hk1 _ hfX ⟨k.val + 1, by omega⟩
    (Nat.succ_pos _) htie
  obtain ⟨t', Λ', hΛ', ht'le, hle'⟩ := mixSep_matrix_of_sol ty (by omega) Aq bq hx sol' hf'
  have hv' : ¬ (mixGenIneq ty hΛ'.1 Aq bq Λ').Satisfies x := by
    refine (violGeIneq_pos_iff _ _).mp ?_
    have : sol'.mixObj ty (by omega) Aq bq x = lpObj ty ht₀ A b sol.alpha sol.theta x X := hob'
    linarith
  have := Nat.find_min' hP ⟨Λ', hΛ', hv'⟩
  omega

/-- **`Theorem 4.4` (`DashG09`, §4.2, term bound).** For integer data `(A, b)`, if `x ∈ P`
violates a Type I mixing inequality, then it violates one with at most `mixTermBound A b`
terms. The bound depends only on `(A, b)`; it uses the entries of `[A | b]`, as the
`[DashG09-E3]` erratum requires. -/
theorem theorem4_4_mix1_bounded_terms {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {x : Fin n → ℚ}
    (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b)) {t : ℕ} (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ)
    (hviol : ¬ (mix1GenIneq hΛ.1 (intMatToRat A) (intVecToRat b) Λ).Satisfies x) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ)
      (hΛ' : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ'),
      t' ≤ mixTermBound A b ∧
        ¬ (mix1GenIneq hΛ'.1 (intMatToRat A) (intVecToRat b) Λ').Satisfies x :=
  bounded_terms_of_violated true I A b hx Λ hΛ hviol

/-- **`Corollary 4.5` (`DashG09`, §4.2, term bound).** The Type II analogue of
`theorem4_4_mix1_bounded_terms`, with the same bound `mixTermBound A b`. -/
theorem corollary4_5_mix2_bounded_terms {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {x : Fin n → ℚ}
    (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b)) {t : ℕ} (Λ : Fin t → Fin m → ℚ)
    (hΛ : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ)
    (hviol : ¬ (mix2GenIneq hΛ.1 (intMatToRat A) (intVecToRat b) Λ).Satisfies x) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ)
      (hΛ' : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ'),
      t' ≤ mixTermBound A b ∧
        ¬ (mix2GenIneq hΛ'.1 (intMatToRat A) (intVecToRat b) Λ').Satisfies x :=
  bounded_terms_of_violated false I A b hx Λ hΛ hviol

end TermBound

/-! ## Section 8: Erratum Witnesses for the Published Basis-Denominator Bound -/

section ErratumE3

/-- Constraint matrix of the separation linear program for Type I mixing inequalities in the
smallest instance `A = [[1], [0]]`, `b = (0, -11)` (`m = 2`, `n = 1`, `t = 1`). Rows are the
variables `λ₁₁, λ₁₂, δ₁, δ₂, β₁`; columns are the constraints `λ₁ A = λ̄₁ A`,
`λ₁ b - β₁ = ⌈λ̄₁ b⌉ - 1`, `λ₁₁ + δ₁ ≥ 0`, `λ₁₂ + δ₂ ≥ 0`, `δ₁ ≥ 0`, `δ₂ ≥ 0`, `β₁ ≥ 0`,
and `β₁ ≤ 1`, in that order. -/
def erratumE3_constraintMatrix : Matrix (Fin 5) (Fin 8) ℚ :=
  !![1, 0, 1, 0, 0, 0, 0, 0;
     0, -11, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 0, 0;
     0, -1, 0, 0, 0, 0, 1, -1]

/-- A basis matrix of the separation linear program in the instance `A = [[1], [0]]`,
`b = (0, -11)`: the columns of the constraint matrix for `λ₁ A = λ̄₁ A`, `λ₁₂ + δ₂ ≥ 0`,
`δ₁ ≥ 0`, `λ₁ b - β₁ = ⌈λ̄₁ b⌉ - 1`, and `β₁ ≤ 1`. Because `β₁ ≤ 1` is tight, the column of `b`
enters the basis, so its determinant depends on `b` and not only on `A`. -/
def erratumE3_basis : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, -11, 0;
     0, 0, 1, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, -1, -1]

/-- The explicit inverse of `erratumE3_basis`. -/
def erratumE3_basisInv : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 1, 0, 0;
     0, -1/11, 0, 1/11, 0;
     0, 1/11, 0, -1/11, -1]

/-- `erratumE3_basis` consists of the first, fourth, fifth, second, and eighth columns of the
constraint matrix. -/
theorem erratumE3_basis_eq_submatrix :
    erratumE3_basis = erratumE3_constraintMatrix.submatrix id ![0, 3, 4, 1, 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The basis matrix has determinant `-11`, so it is nonsingular. -/
theorem erratumE3_basis_det : erratumE3_basis.det = -11 := by
  rw [Matrix.det_succ_row_zero]
  simp [erratumE3_basis, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix,
    Fin.succAbove]

/-- `erratumE3_basisInv` is a right inverse of the basis matrix. -/
theorem erratumE3_basis_mul_inv : erratumE3_basis * erratumE3_basisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [erratumE3_basis, erratumE3_basisInv, Matrix.mul_apply, Fin.sum_univ_five]

/-- `erratumE3_basisInv` is the matrix inverse of the basis matrix. -/
theorem erratumE3_basis_inv : erratumE3_basis⁻¹ = erratumE3_basisInv :=
  Matrix.inv_eq_right_inv erratumE3_basis_mul_inv

/-- The inverse of the basis matrix has the entry `-1/11`. -/
theorem erratumE3_basisInv_entry : erratumE3_basis⁻¹ 3 1 = -1 / 11 := by
  rw [erratumE3_basis_inv]
  rfl

/-- `1/11` is not an integer multiple of `1/40320`. The published theorem claims that every entry
of the inverse of an optimal basis is an integer multiple of `1 / (Ω f(A)²)`, where the
quantities are computed from `A` alone; for `A = [[1], [0]]` that number is `1/40320`, yet the
basis above has an inverse entry `-1/11`. The bound must be computed from `[A | b]`. -/
theorem erratumE3_not_multiple : ¬ ∃ w : ℤ, (40320 : ℚ) * (1 / 11) = w := by
  rintro ⟨w, hw⟩
  have h : (40320 : ℚ) = 11 * w := by linarith
  have h' : (40320 : ℤ) = 11 * w := by exact_mod_cast h
  omega

/-- The inverse entry `-1/11` of the basis matrix is not an integer multiple of `1/40320`. -/
theorem erratumE3_entry_not_multiple : ¬ ∃ w : ℤ, erratumE3_basis⁻¹ 3 1 = w / 40320 := by
  rintro ⟨w, hw⟩
  rw [erratumE3_basisInv_entry] at hw
  exact erratumE3_not_multiple ⟨-w, by push_cast; linarith⟩

/-- Correct scaling identity for inverses: for any square rational matrix `D` and nonzero `f`,
`D⁻¹ = f • (f • D)⁻¹`. -/
theorem inv_eq_smul_inv_smul {k : ℕ} (D : Matrix (Fin k) (Fin k) ℚ) {f : ℚ} (hf : f ≠ 0) :
    D⁻¹ = f • (f • D)⁻¹ := by
  by_cases hD : IsUnit D.det
  · have hinv := Matrix.inv_smul' D (Units.mk0 f hf) hD
    rw [Units.smul_def, Units.val_mk0] at hinv
    rw [hinv, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0,
      mul_inv_cancel₀ hf, one_smul]
  · have hD0 : D.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hD
    have hfD : ¬ IsUnit (f • D).det := by
      rw [Matrix.det_smul, hD0, mul_zero]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hD, Matrix.nonsing_inv_apply_not_isUnit _ hfD,
      smul_zero]

/-- The published scaling `D⁻¹ = f^m • (f • D)⁻¹` is false: it fails for the `2 × 2` identity
matrix and `f = 2`. -/
theorem erratumE3_pow_scaling_false :
    (1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ ≠
      (2 : ℚ) ^ 2 • ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))⁻¹ := by
  intro h
  rw [show (2 : ℚ) ^ 2 = 2 * 2 by norm_num, ← smul_smul,
    ← inv_eq_smul_inv_smul (1 : Matrix (Fin 2) (Fin 2) ℚ) two_ne_zero, inv_one] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

end ErratumE3

end PNP.DashG09MixingBasisDenominatorCore
