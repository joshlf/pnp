/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FRT12YannakakisAndRegularFoldCore
import PNP.FRT12GenericPolygonTranscendenceCore

/-!
# Extended Formulations for Polygons — Rounding Lemma & `Ω(√(n / log n))` Grid Lower Bound (FRT12)

This module formalizes Section 5 (Lemma 4, Lemma 5 with Claims 6–7, and Theorem 8) of Samuel
Fiorini, Thomas Rothvoß, and Hans Raj Tiwary, *Extended Formulations for Polygons*,
*Discrete & Computational Geometry* 48(3):658–668 (2012),
`https://doi.org/10.1007/s00454-012-9421-9` (`https://arxiv.org/abs/1107.0371`), with `0`
`MeasureTheory` and `0` external black boxes:

1. **Lemma 4 — Rothvoß Normalization (`Section 1`):**
   - Defines infinity norms `vecInfNorm` and `matInfNorm` and proves
     `exists_normalized_nonnegFactorization` and **`frt12_lemma4_rothvoss_normalization`**:
     for any normalized nonnegative factorization `S = T * U`,
     `max (matInfNorm T) (matInfNorm U) ≤ Real.sqrt (matInfNorm S)`.
2. **`0`-`MeasureTheory` Global Max-`|det|` Cramer Row-Basis Lemma (`Section 2`):**
   - Proves **`exists_max_det_row_basis`** via `Matrix.det_updateRow_sum` and finite maximization
     over `k × k` submatrices (`k = dim(rowSpan M)`): every row `M ℓ` is a linear combination
     `∑ a, lam a • M (I a)` with `|lam a| ≤ 1`, avoiding Gram matrices and `MeasureTheory`.
3. **Lemma 5 — Integral Polytope Rounding (`Section 3`):**
   - Defines bounded rounded systems `RoundedExtensionCode d r Δ` and `roundedLatticeSet`.
   - Proves **`frt12_lemma5_claim6`** (`X ⊆ Y`), **`frt12_lemma5_claim7`** (`Y ⊆ X`), and
     **`frt12_lemma5_rounding`** (`X = Y`) using floor quantization on the `1 / (4 r (d + r) Δ)`
     mesh.
4. **Parabola Grid Polygons & Exact Recovery (`Section 4`):**
   - Constructs the sharp reduced integral H-description `parabolaPolytopeRep` for every `n`-subset
     `S ⊆ {1, ..., 2n}` (`n ≥ 3`), proves the sharp `4 n^2` facet/RHS/slack bound
     (`parabolaPolytopeRep_sharp_bounds`), proves exact parabola recovery
     `(P ∩ ℤ^2) ∩ Z_n = V_S` (`parabolaPolytopeRep_recover_subset`), and verifies the explicit
     interior lattice point witness `(2, 5) ∈ (conv({(1,1),(3,9),(4,16)}) ∩ ℤ^2) \ V`
     (`frt12_e2_interior_lattice_point_witness`).
5. **Theorem 8 — `Ω(√(n / log n))` Grid Polygon Lower Bound (`Section 5`):**
   - Proves `2 ^ n ≤ Nat.choose (2 * n) n`, builds the fixed-`r` padded counting injection,
     proves `1 / 2 ≤ Real.log 2` and `1 < Real.log 3` directly from `Real.add_one_le_exp`
     (`0`-`MeasureTheory`), and proves **`frt12_thm8_grid_polygon_xc_lower_bound`**:
     for every `n ≥ 3`, there exists a convex `n`-gon `P` with vertices in `{1..2n} × {1..4n^2}`
     satisfying `n ≤ 27 * (Nat.log 2 n + 1) * (xc P) ^ 2` and
     `(1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (xc P : ℝ)`.
-/

set_option autoImplicit false

namespace PNP.FRT12GridPolygonRoundingTheorem

open scoped BigOperators Matrix
open Finset PNP.KS86Chan96OutputSensitiveHullCore
open PNP.FRT12YannakakisAndRegularFoldCore
open PNP.FRT12GenericPolygonTranscendenceCore

/-! ## Section 1: Infinity Norms & Lemma 4 (Rothvoß Normalization) -/

/-- Infinity norm `‖v‖_∞ = max_i |v i|` of a finite real vector (`0` when `m = 0`). -/
noncomputable def vecInfNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i => |v i|)
  else 0

/-- `vecInfNorm v` is always nonnegative. -/
theorem vecInfNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecInfNorm v := by
  unfold vecInfNorm
  split_ifs with h
  · exact (abs_nonneg (v ⟨0, h⟩)).trans
      (Finset.le_sup' (fun i => |v i|) (Finset.mem_univ (⟨0, h⟩ : Fin m)))
  · exact le_rfl

/-- Every entry satisfies `|v i| ≤ vecInfNorm v`. -/
theorem abs_le_vecInfNorm {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ vecInfNorm v := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  simp only [vecInfNorm, hm, ↓reduceDIte]
  exact Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

/-- Upper bound criterion for `vecInfNorm`. -/
theorem vecInfNorm_le {m : ℕ} (v : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i : Fin m, |v i| ≤ B) : vecInfNorm v ≤ B := by
  unfold vecInfNorm
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ => hle i
  · exact hB

/-- Nonempty vectors attain `vecInfNorm` at some coordinate. -/
theorem exists_abs_eq_vecInfNorm {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    ∃ i : Fin m, |v i| = vecInfNorm v := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  refine ⟨i, le_antisymm (abs_le_vecInfNorm v i) ?_⟩
  exact vecInfNorm_le v (abs_nonneg (v i)) fun j => himax j (Finset.mem_univ j)

/-- Positive-scalar homogeneity of `vecInfNorm`. -/
theorem vecInfNorm_smul_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin m → ℝ) :
    vecInfNorm (fun i => c * v i) = c * vecInfNorm v := by
  refine le_antisymm ?_ ?_
  · refine vecInfNorm_le _ (mul_nonneg hc (vecInfNorm_nonneg v)) fun i => ?_
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_le_vecInfNorm v i) hc
  · by_cases hm : 0 < m
    · obtain ⟨i, hi⟩ := exists_abs_eq_vecInfNorm hm v
      calc c * vecInfNorm v = c * |v i| := by rw [hi]
        _ = |c * v i| := by rw [abs_mul, abs_of_nonneg hc]
        _ ≤ vecInfNorm (fun j => c * v j) := abs_le_vecInfNorm (fun j => c * v j) i
    · have h0 : vecInfNorm v = 0 := by simp only [vecInfNorm, hm, ↓reduceDIte]
      rw [h0, mul_zero]
      exact vecInfNorm_nonneg _

/-- Entrywise infinity norm `‖M‖_∞ = max_{i, j} |M i j|` of an `m × n` real matrix. -/
noncomputable def matInfNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : 0 < m ∧ 0 < n then
    (Finset.univ ×ˢ Finset.univ).sup'
      ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      (fun p : Fin m × Fin n => |M p.1 p.2|)
  else 0

/-- `matInfNorm M` is always nonnegative. -/
theorem matInfNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matInfNorm M := by
  unfold matInfNorm
  split_ifs with h
  · have hmem : ((⟨0, h.1⟩ : Fin m), (⟨0, h.2⟩ : Fin n)) ∈
        (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin n)) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    exact (abs_nonneg (M ⟨0, h.1⟩ ⟨0, h.2⟩)).trans
      (Finset.le_sup' (fun p : Fin m × Fin n => |M p.1 p.2|) hmem)
  · exact le_rfl

/-- Every matrix entry satisfies `|M i j| ≤ matInfNorm M`. -/
theorem abs_le_matInfNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ matInfNorm M := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hmn : 0 < m ∧ 0 < n := ⟨hm, hn⟩
  simp only [matInfNorm, hmn]
  have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin n)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun p : Fin m × Fin n => |M p.1 p.2|) hmem

/-- Upper bound criterion for `matInfNorm`. -/
theorem matInfNorm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i j, |M i j| ≤ B) : matInfNorm M ≤ B := by
  unfold matInfNorm
  split_ifs with h
  · exact Finset.sup'_le _ _ fun p _ => hle p.1 p.2
  · exact hB

/-- A nonnegative factorization `(T, U)` is **normalized** (FRT12 Section 5, p. 6) when every
column `ℓ` of `T` and corresponding row `ℓ` of `U` have equal `ℓ_∞`-norm. -/
def IsNormalizedFactorization {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFactorization S r) : Prop :=
  ∀ l : Fin r, vecInfNorm (fun i => F.T i l) = vecInfNorm (fun j => F.U l j)

/-- **Lemma 4 (Rothvoß Normalization Bound, FRT12 Lemma 4):**
If a nonnegative factorization `S = T * U` is normalized (`‖T^ℓ‖_∞ = ‖U_ℓ‖_∞` for every `ℓ`),
then `max ‖T‖_∞ ‖U‖_∞ ≤ √(‖S‖_∞)`. -/
theorem frt12_lemma4_rothvoss_normalization {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFactorization S r) (hnorm : IsNormalizedFactorization F) :
    max (matInfNorm F.T) (matInfNorm F.U) ≤ Real.sqrt (matInfNorm S) ∧
    (∀ i l, F.T i l ≤ Real.sqrt (matInfNorm S)) ∧
    (∀ l j, F.U l j ≤ Real.sqrt (matInfNorm S)) := by
  have hcol_le : ∀ l : Fin r, vecInfNorm (fun i => F.T i l) ≤ Real.sqrt (matInfNorm S) := by
    intro l
    let v : ℝ := vecInfNorm (fun i => F.T i l)
    have hv_nn : 0 ≤ v := vecInfNorm_nonneg _
    by_cases hv0 : v = 0
    · rw [show vecInfNorm (fun i => F.T i l) = 0 from hv0]; exact Real.sqrt_nonneg _
    · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have hm : 0 < m := by
        by_contra h0
        have : v = 0 := by dsimp only [v]; simp only [vecInfNorm, h0, ↓reduceDIte]
        exact hv0 this
      have hn : 0 < n := by
        by_contra h0
        have : vecInfNorm (fun j => F.U l j) = 0 := by simp only [vecInfNorm, h0, ↓reduceDIte]
        rw [← hnorm l] at this
        exact hv0 this
      obtain ⟨i₀, hi₀⟩ := exists_abs_eq_vecInfNorm hm (fun i => F.T i l)
      obtain ⟨j₀, hj₀⟩ := exists_abs_eq_vecInfNorm hn (fun j => F.U l j)
      rw [abs_of_nonneg (F.T_nonneg i₀ l)] at hi₀
      rw [abs_of_nonneg (F.U_nonneg l j₀), ← hnorm l] at hj₀
      have hsq : v ^ 2 ≤ matInfNorm S := by
        have hterm : F.T i₀ l * F.U l j₀ ≤ S i₀ j₀ := by
          have hSij : S i₀ j₀ = ∑ l' : Fin r, F.T i₀ l' * F.U l' j₀ :=
            (congrFun (congrFun F.mul_eq i₀) j₀).symm
          rw [hSij]
          exact Finset.single_le_sum (f := fun l' : Fin r => F.T i₀ l' * F.U l' j₀)
            (fun l' _ => mul_nonneg (F.T_nonneg i₀ l') (F.U_nonneg l' j₀)) (Finset.mem_univ l)
        have hS_le : S i₀ j₀ ≤ matInfNorm S :=
          (le_abs_self _).trans (abs_le_matInfNorm S i₀ j₀)
        have hprod : v ^ 2 = F.T i₀ l * F.U l j₀ := by rw [hi₀, hj₀, sq]
        linarith
      exact Real.le_sqrt_of_sq_le hsq
  have hT_entry : ∀ i l, F.T i l ≤ Real.sqrt (matInfNorm S) := fun i l => by
    have h1 : F.T i l ≤ vecInfNorm (fun i' => F.T i' l) := by
      simpa [abs_of_nonneg (F.T_nonneg i l)] using abs_le_vecInfNorm (fun i' => F.T i' l) i
    exact h1.trans (hcol_le l)
  have hU_entry : ∀ l j, F.U l j ≤ Real.sqrt (matInfNorm S) := fun l j => by
    have h1 : F.U l j ≤ vecInfNorm (fun j' => F.U l j') := by
      simpa [abs_of_nonneg (F.U_nonneg l j)] using abs_le_vecInfNorm (fun j' => F.U l j') j
    rw [← hnorm l] at h1
    exact h1.trans (hcol_le l)
  refine ⟨max_le ?_ ?_, hT_entry, hU_entry⟩
  · refine matInfNorm_le F.T (Real.sqrt_nonneg _) fun i l => ?_
    rw [abs_of_nonneg (F.T_nonneg i l)]; exact hT_entry i l
  · refine matInfNorm_le F.U (Real.sqrt_nonneg _) fun l j => ?_
    rw [abs_of_nonneg (F.U_nonneg l j)]; exact hU_entry l j

/-- Any rank-`r` nonnegative factorization `S = T * U` can be rescaled (zeroing degenerate pairs)
into a normalized rank-`r` nonnegative factorization of `S`. -/
theorem exists_normalized_nonnegFactorization {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFactorization S r) :
    ∃ F' : NonnegFactorization S r, IsNormalizedFactorization F' := by
  let tN : Fin r → ℝ := fun l => vecInfNorm (fun i => F.T i l)
  let uN : Fin r → ℝ := fun l => vecInfNorm (fun j => F.U l j)
  let sc : Fin r → ℝ := fun l => Real.sqrt (uN l / tN l)
  let T' : Matrix (Fin m) (Fin r) ℝ := fun i l =>
    if 0 < tN l ∧ 0 < uN l then sc l * F.T i l else 0
  let U' : Matrix (Fin r) (Fin n) ℝ := fun l j =>
    if 0 < tN l ∧ 0 < uN l then (sc l)⁻¹ * F.U l j else 0
  have hT'0 : ∀ i l, 0 ≤ T' i l := fun i l => by
    dsimp only [T']
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (F.T_nonneg i l)
    · exact le_rfl
  have hU'0 : ∀ l j, 0 ≤ U' l j := fun l j => by
    dsimp only [U']
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (F.U_nonneg l j)
    · exact le_rfl
  have hmul : T' * U' = S := by
    rw [← F.mul_eq]
    ext i j
    change (∑ l : Fin r, T' i l * U' l j) = ∑ l : Fin r, F.T i l * F.U l j
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [T', U']
    by_cases hpos : 0 < tN l ∧ 0 < uN l
    · simp only [hpos]
      have hsc_pos : 0 < sc l := Real.sqrt_pos.mpr (div_pos hpos.2 hpos.1)
      calc (sc l * F.T i l) * ((sc l)⁻¹ * F.U l j)
          = (sc l * (sc l)⁻¹) * (F.T i l * F.U l j) := by ring
        _ = F.T i l * F.U l j := by rw [mul_inv_cancel₀ hsc_pos.ne', one_mul]
    · simp only [hpos, ↓reduceIte, mul_zero]
      have hzero : tN l = 0 ∨ uN l = 0 := by
        by_contra hne
        push Not at hne
        exact hpos ⟨lt_of_le_of_ne (vecInfNorm_nonneg _) (Ne.symm hne.1),
          lt_of_le_of_ne (vecInfNorm_nonneg _) (Ne.symm hne.2)⟩
      rcases hzero with ht0 | hu0
      · have hTi0 : F.T i l = 0 := by
          have h1 : |F.T i l| ≤ 0 := ht0 ▸ abs_le_vecInfNorm (fun i' => F.T i' l) i
          exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        rw [hTi0, zero_mul]
      · have hUj0 : F.U l j = 0 := by
          have h1 : |F.U l j| ≤ 0 := hu0 ▸ abs_le_vecInfNorm (fun j' => F.U l j') j
          exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        rw [hUj0, mul_zero]
  refine ⟨⟨T', U', hT'0, hU'0, hmul⟩, fun l => ?_⟩
  change vecInfNorm (fun i => T' i l) = vecInfNorm (fun j => U' l j)
  by_cases hpos : 0 < tN l ∧ 0 < uN l
  · have hTfun : (fun i => T' i l) = (fun i => sc l * F.T i l) := by
      funext i; simp [T', hpos]
    have hUfun : (fun j => U' l j) = (fun j => (sc l)⁻¹ * F.U l j) := by
      funext j; simp [U', hpos]
    rw [hTfun, hUfun, vecInfNorm_smul_nonneg (Real.sqrt_nonneg _),
      vecInfNorm_smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    change sc l * tN l = (sc l)⁻¹ * uN l
    have hsc_pos : 0 < sc l := Real.sqrt_pos.mpr (div_pos hpos.2 hpos.1)
    have hsq : (sc l) ^ 2 = uN l / tN l := Real.sq_sqrt (div_nonneg hpos.2.le hpos.1.le)
    have hmul_eq : sc l * (sc l * tN l) = uN l := by
      calc sc l * (sc l * tN l) = (sc l) ^ 2 * tN l := by ring
        _ = (uN l / tN l) * tN l := by rw [hsq]
        _ = uN l := div_mul_cancel₀ _ hpos.1.ne'
    have h1 := congrArg ((sc l)⁻¹ * ·) hmul_eq
    simpa [← mul_assoc, inv_mul_cancel₀ hsc_pos.ne'] using h1
  · have hTfun : (fun i => T' i l) = fun _ => 0 := by funext i; simp [T', hpos]
    have hUfun : (fun j => U' l j) = fun _ => 0 := by funext j; simp [U', hpos]
    rw [hTfun, hUfun]
    have h0m : vecInfNorm (fun _ : Fin m => (0 : ℝ)) = 0 :=
      le_antisymm (vecInfNorm_le _ le_rfl fun _ => by simp) (vecInfNorm_nonneg _)
    have h0n : vecInfNorm (fun _ : Fin n => (0 : ℝ)) = 0 :=
      le_antisymm (vecInfNorm_le _ le_rfl fun _ => by simp) (vecInfNorm_nonneg _)
    rw [h0m, h0n]

/-! ## Section 2: `0`-`MeasureTheory` Global Max-`|det|` Cramer Row-Basis Lemma -/

/-- **`0`-`MeasureTheory` Global Max-`|det|` Cramer Row-Basis Lemma (`exists_max_det_row_basis`):**
For any matrix `M : Matrix (Fin m) (Fin N) ℝ`, there exist `k ≤ N` (with `k ≤ m`) and row/column
selections `I : Fin k → Fin m`, `J : Fin k → Fin N` with `(M.submatrix I J).det ≠ 0` such that
every row `M ℓ` is a linear combination `∑ a : Fin k, lam a • M (I a)` with `|lam a| ≤ 1` for
all `a`. Proved solely from `Matrix.det_updateRow_sum` and finite maximization over `(I, J)`. -/
theorem exists_max_det_row_basis {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ) :
    ∃ (k : ℕ) (I : Fin k → Fin m) (J : Fin k → Fin N),
      k ≤ N ∧ k ≤ m ∧ (M.submatrix I J).det ≠ 0 ∧
      ∀ ℓ : Fin m, ∃ lam : Fin k → ℝ,
        (∀ a : Fin k, |lam a| ≤ 1) ∧ M ℓ = ∑ a : Fin k, lam a • M (I a) := by
  classical
  let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range M)
  let k : ℕ := Module.finrank ℝ W
  have hkN : k ≤ N := by
    have h := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using h
  -- Step 1: Extract a row basis `I₀ : Fin k → Fin m` spanning `W`.
  obtain ⟨t_row, ht_row_sub, ht_row_span, ht_row_li⟩ := exists_linearIndependent ℝ (Set.range M)
  have ht_row_fin : t_row.Finite := (Set.finite_range M).subset ht_row_sub
  let _ : Fintype t_row := ht_row_fin.fintype
  have ht_row_top :
      Submodule.span ℝ (Set.range (fun x : t_row => (⟨x.1, Submodule.subset_span (ht_row_sub x.2)⟩ : W))) =
        ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w.1 ∈ Submodule.span ℝ t_row := by
      rw [ht_row_span]; exact w.2
    refine Submodule.span_induction (p := fun y hy =>
        (⟨y, by dsimp only [W]; rw [← ht_row_span]; exact hy⟩ : W) ∈
          Submodule.span ℝ (Set.range fun x : t_row =>
            (⟨x.1, Submodule.subset_span (ht_row_sub x.2)⟩ : W))) ?_ ?_ ?_ ?_ hw
    · intro y hy
      exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy hx' hy'
      exact Submodule.add_mem _ hx' hy'
    · intro c x hx hx'
      exact Submodule.smul_mem _ c hx'
  have ht_row_li_W :
      LinearIndependent ℝ (fun x : t_row => (⟨x.1, Submodule.subset_span (ht_row_sub x.2)⟩ : W)) :=
    LinearIndependent.of_comp W.subtype ht_row_li
  let bW0 : Module.Basis t_row ℝ W := Module.Basis.mk ht_row_li_W (le_of_eq ht_row_top.symm)
  have ht_row_card : Fintype.card t_row = k := (Module.finrank_eq_card_basis bW0).symm
  let e_row : Fin k ≃ t_row := (Fintype.equivFinOfCardEq ht_row_card).symm
  have hchoose_I0 : ∀ a : Fin k, ∃ i : Fin m, M i = (e_row a).1 := fun a => ht_row_sub (e_row a).2
  choose I₀ hI₀ using hchoose_I0
  have hMI0_li : LinearIndependent ℝ (fun a : Fin k => M (I₀ a)) := by
    have heq : (fun a : Fin k => M (I₀ a)) = (fun x : t_row => x.1) ∘ e_row := by
      funext a; exact hI₀ a
    rw [heq]
    exact ht_row_li.comp e_row e_row.injective
  have hI0_inj : Function.Injective I₀ := fun a b h =>
    hMI0_li.injective (by simp [h])
  have hkm : k ≤ m := by
    have := Fintype.card_le_of_injective I₀ hI0_inj
    simpa using this
  -- Step 2: Extract `J₀ : Fin k → Fin N` such that `(M.submatrix I₀ J₀).det ≠ 0`.
  let M₀ : Matrix (Fin k) (Fin N) ℝ := M.submatrix I₀ id
  have hM0T_inj : Function.Injective (Matrix.mulVecLin M₀ᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hsum0 : (∑ a : Fin k, c a • M (I₀ a)) = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        M₀, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hj
    exact funext (Fintype.linearIndependent_iff.mp hMI0_li c hsum0)
  have hM0_rank : M₀.rank = k := by
    rw [← Matrix.rank_transpose M₀, Matrix.rank]
    rw [LinearMap.finrank_range_of_inj hM0T_inj, Module.finrank_fin_fun]
  have hcol_span_top : Submodule.span ℝ (Set.range M₀.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols M₀, hM0_rank, Module.finrank_fin_fun]
  obtain ⟨t_col, ht_col_sub, ht_col_span, ht_col_li⟩ :=
    exists_linearIndependent ℝ (Set.range M₀.col)
  have ht_col_fin : t_col.Finite := (Set.finite_range M₀.col).subset ht_col_sub
  let _ : Fintype t_col := ht_col_fin.fintype
  have ht_col_top : Submodule.span ℝ (Set.range (Subtype.val : t_col → Fin k → ℝ)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    change Submodule.span ℝ t_col = ⊤
    rw [ht_col_span]; exact hcol_span_top
  let bC0 : Module.Basis t_col ℝ (Fin k → ℝ) := Module.Basis.mk ht_col_li (le_of_eq ht_col_top.symm)
  have ht_col_card : Fintype.card t_col = k := by
    have h := Module.finrank_eq_card_basis bC0
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let e_col : Fin k ≃ t_col := (Fintype.equivFinOfCardEq ht_col_card).symm
  have hchoose_J0 : ∀ b : Fin k, ∃ j : Fin N, M₀.col j = (e_col b).1 :=
    fun b => ht_col_sub (e_col b).2
  choose J₀ hJ₀ using hchoose_J0
  have hdet0_ne : (M.submatrix I₀ J₀).det ≠ 0 := by
    let B₀ : Matrix (Fin k) (Fin k) ℝ := M.submatrix I₀ J₀
    have hB0_col_li : LinearIndependent ℝ B₀.col := by
      have heq : B₀.col = (fun x : t_col => x.1) ∘ e_col := by
        funext b a
        change M (I₀ a) (J₀ b) = (e_col b).1 a
        have hb := congrFun (hJ₀ b) a
        simpa [M₀, Matrix.col_apply] using hb
      rw [heq]
      exact ht_col_li.comp e_col e_col.injective
    have hinj : Function.Injective (Matrix.mulVecLin B₀) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hsum0 : (∑ b : Fin k, c b • B₀.col b) = 0 := by
        ext a
        have ha := congrFun hc a
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
        simpa [mul_comm] using ha
      exact funext (Fintype.linearIndependent_iff.mp hB0_col_li c hsum0)
    have hsurj : Function.Surjective (Matrix.mulVecLin B₀) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    intro h0
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin B₀) ⟨hinj, hsurj⟩
    let Binv : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul1 : B₀ * Binv = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      dsimp only [Binv]
      rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
      apply LinearMap.ext
      intro v
      exact e.apply_symm_apply v
    have hdet1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  -- Step 3: Maximize `|(M.submatrix I J).det|` over ALL `(I, J) : (Fin k → Fin m) × (Fin k → Fin N)`.
  have huniv_ne :
      (Finset.univ : Finset ((Fin k → Fin m) × (Fin k → Fin N))).Nonempty :=
    ⟨(I₀, J₀), Finset.mem_univ _⟩
  obtain ⟨⟨IStar, JStar⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ((Fin k → Fin m) × (Fin k → Fin N)))
      (fun p => |(M.submatrix p.1 p.2).det|) huniv_ne
  let BStar : Matrix (Fin k) (Fin k) ℝ := M.submatrix IStar JStar
  have hdetStar_pos : 0 < |BStar.det| :=
    lt_of_lt_of_le (abs_pos.mpr hdet0_ne) (hmax (I₀, J₀) (Finset.mem_univ _))
  have hdetStar_ne : BStar.det ≠ 0 := abs_pos.mp hdetStar_pos
  -- Step 4: The rows `a ↦ M (IStar a)` are linearly independent in `W`, hence form a basis of `W`.
  have hMIStar_li : LinearIndependent ℝ (fun a : Fin k => M (IStar a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hBTc : BStarᵀ *ᵥ c = 0 := by
      ext b
      have hb := congrFun hc (JStar b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BStar, Matrix.submatrix_apply,
        Pi.zero_apply]
      simpa [mul_comm] using hb
    have hunitT : IsUnit BStarᵀ.det := isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose]; exact hdetStar_ne)
    have h1 := congrArg (BStarᵀ⁻¹ *ᵥ ·) hBTc
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact fun a => congrFun h1 a
  let vW : Fin k → W := fun a => ⟨M (IStar a), Submodule.subset_span ⟨IStar a, rfl⟩⟩
  have hvW_li : LinearIndependent ℝ vW := LinearIndependent.of_comp W.subtype hMIStar_li
  have hvW_span : Submodule.span ℝ (Set.range vW) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hvW_li, Fintype.card_fin]
  let bWStar : Module.Basis (Fin k) ℝ W := Module.Basis.mk hvW_li (le_of_eq hvW_span.symm)
  -- Step 5: Expand any row `M ℓ` in `bWStar` and bound `|lam a| ≤ 1` via `Matrix.det_updateRow_sum`.
  refine ⟨k, IStar, JStar, hkN, hkm, hdetStar_ne, fun ℓ => ?_⟩
  let wℓ : W := ⟨M ℓ, Submodule.subset_span ⟨ℓ, rfl⟩⟩
  let lam : Fin k → ℝ := bWStar.repr wℓ
  have hMℓ_eq : M ℓ = ∑ a : Fin k, lam a • M (IStar a) := by
    have hrep := congrArg Subtype.val (bWStar.sum_repr wℓ)
    rw [AddSubmonoidClass.coe_finsetSum] at hrep
    simpa only [lam, bWStar, Module.Basis.coe_mk, vW, wℓ, SetLike.val_smul] using hrep.symm
  refine ⟨lam, fun a₀ => ?_, hMℓ_eq⟩
  let I' : Fin k → Fin m := Function.update IStar a₀ ℓ
  have hsub_eq : M.submatrix I' JStar =
      BStar.updateRow a₀ (∑ a : Fin k, lam a • BStar a) := by
    ext a b
    by_cases ha : a = a₀
    · subst ha
      simp only [Matrix.submatrix_apply, I', Function.update_self, Matrix.updateRow_self,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BStar]
      have h := congrFun hMℓ_eq (JStar b)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    · simp only [Matrix.submatrix_apply, I', Function.update_of_ne ha, Matrix.updateRow_ne ha,
        BStar]
  have hdet_eq : (M.submatrix I' JStar).det = lam a₀ * BStar.det := by
    rw [hsub_eq, Matrix.det_updateRow_sum, smul_eq_mul]
  have hle_max : |lam a₀| * |BStar.det| ≤ |BStar.det| := by
    rw [← abs_mul, ← hdet_eq]
    exact hmax (I', JStar) (Finset.mem_univ _)
  nlinarith [hdetStar_pos]

/-! ## Section 3: Lemma 5 — Integral Polytope Rounding (Claim 6 & Claim 7) -/

/-- A bounded quantized extension system `(Ā, b̄, T_int)` with `d + r` rows on the mesh
`1 / (4 r (d + r) Δ)`, encoding `T̄ = T_int / (4 r (d + r) Δ)` (FRT12 Lemma 5). -/
structure RoundedExtensionCode (d r Δ : ℕ) where
  -- Rounded/selected integral constraint matrix `Ā ∈ ℤ^{(d+r) × d}`.
  A_bar : Matrix (Fin (d + r)) (Fin d) ℤ
  -- Rounded/selected integral RHS vector `b̄ ∈ ℤ^{d+r}`.
  b_bar : Fin (d + r) → ℤ
  -- Nonnegative integer numerators `T_int ∈ ℕ^{(d+r) × r}` for `T̄ = T_int / (4 r (d + r) Δ)`.
  T_int : Matrix (Fin (d + r)) (Fin r) ℕ
  -- Entrywise bound `|Ā_{p,c}| ≤ Δ`.
  A_bound : ∀ p c, |A_bar p c| ≤ (Δ : ℤ)
  -- Entrywise bound `|b̄_p| ≤ Δ`.
  b_bound : ∀ p, |b_bar p| ≤ (Δ : ℤ)
  -- Entrywise bound `T_int_{p,l} ≤ 4 r (d + r) Δ^2`.
  T_bound : ∀ p l, T_int p l ≤ 4 * r * (d + r) * Δ ^ 2

/-- Integer lattice points `X = P ∩ ℤ^d` belonging to a polytope representation `P`. -/
def polytopeLatticeSet {d m n : ℕ} (P : PolytopeRep d m 0 n) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | (fun c => (x c : ℝ)) ∈ P.set}

/-- Approximate integer feasibility set `Y` defined by a `RoundedExtensionCode d r Δ`
(FRT12 Lemma 5, p. 6–7):
`Y = {x ∈ ℤ^d | ∃ y ∈ [0, Δ]^r, ‖Ā x + T̄ y - b̄‖_∞ ≤ 1 / (4 (d + r))}`. -/
def roundedLatticeSet {d r Δ : ℕ} (code : RoundedExtensionCode d r Δ) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | ∃ y : Fin r → ℝ,
    (∀ l : Fin r, 0 ≤ y l ∧ y l ≤ (Δ : ℝ)) ∧
    ∀ p : Fin (d + r),
      |(∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) +
        (∑ l : Fin r,
          ((code.T_int p l : ℝ) / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * y l) -
        (code.b_bar p : ℝ)| ≤ 1 / (4 * ((d + r : ℕ) : ℝ))}

/-- Helper: floor-quantizing `t ∈ [0, Δ]` onto the mesh `1 / Q` (`Q = 4 r (d + r) Δ`). -/
private theorem floor_quant_bounds {Q_nat Δ : ℕ} (hQ : 0 < Q_nat) {t : ℝ}
    (ht0 : 0 ≤ t) (htΔ : t ≤ (Δ : ℝ)) :
    let q : ℕ := Nat.floor ((Q_nat : ℝ) * t)
    q ≤ Q_nat * Δ ∧
    |t - (q : ℝ) / (Q_nat : ℝ)| ≤ 1 / (Q_nat : ℝ) := by
  intro q
  have hQr : (0 : ℝ) < (Q_nat : ℝ) := by exact_mod_cast hQ
  have hQt0 : 0 ≤ (Q_nat : ℝ) * t := mul_nonneg hQr.le ht0
  have hq_le : (q : ℝ) ≤ (Q_nat : ℝ) * t := Nat.floor_le hQt0
  have hlt_q1 : (Q_nat : ℝ) * t < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have hle_real : (q : ℝ) ≤ ((Q_nat * Δ : ℕ) : ℝ) := by
      push_cast
      exact hq_le.trans (mul_le_mul_of_nonneg_left htΔ hQr.le)
    exact_mod_cast hle_real
  · have h1 : 0 ≤ t - (q : ℝ) / (Q_nat : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hQr]
      linarith
    have h2 : t - (q : ℝ) / (Q_nat : ℝ) ≤ 1 / (Q_nat : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hQr]
      linarith
    rw [abs_of_nonneg h1]
    exact h2

/-- **Lemma 5, Claim 6 (`frt12_lemma5_claim6`):**
Every lattice point `x ∈ P ∩ ℤ^d` satisfies the rounded feasibility condition
`‖Ā x + T̄ y - b̄‖_∞ ≤ 1 / (4 (d + r))` for some `y ∈ [0, Δ]^r`. -/
theorem frt12_lemma5_claim6 {d m n r Δ : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ)
    (P : PolytopeRep d m 0 n) (F : NonnegFactorization (slackMatrix P) r)
    (hU_le : ∀ l j, F.U l j ≤ (Δ : ℝ))
    (code : RoundedExtensionCode d r Δ)
    (hrow_match : ∀ p : Fin (d + r),
      (∃ i : Fin m,
        (∀ c, (code.A_bar p c : ℝ) = P.A i c) ∧
        (code.b_bar p : ℝ) = P.b i ∧
        (∀ l, |F.T i l -
          (code.T_int p l : ℝ) / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))| ≤
            1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ)))) ∨
      ((∀ c, code.A_bar p c = 0) ∧ code.b_bar p = 0 ∧ (∀ l, code.T_int p l = 0))) :
    polytopeLatticeSet P ⊆ roundedLatticeSet code := by
  intro x hxP
  obtain ⟨lam, hlam0, hlam1, hxcomb⟩ := P.exists_convex_comb hxP
  let y : Fin r → ℝ := fun l => ∑ j : Fin n, F.U l j * lam j
  have hy_bd : ∀ l : Fin r, 0 ≤ y l ∧ y l ≤ (Δ : ℝ) := fun l => by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (F.U_nonneg l j) (hlam0 j), ?_⟩
    calc ∑ j : Fin n, F.U l j * lam j
        ≤ ∑ j : Fin n, (Δ : ℝ) * lam j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hU_le l j) (hlam0 j)
      _ = (Δ : ℝ) := by rw [← Finset.mul_sum, hlam1, mul_one]
  refine ⟨y, hy_bd, fun p => ?_⟩
  have hQ_pos : (0 : ℝ) < 4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ) := by
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hdr' : (0 : ℝ) < ((d + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < d + r by omega)
    have hΔ' : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    positivity
  rcases hrow_match p with ⟨i, hA, hb, hTdiff⟩ | ⟨hA0, hb0, hT0⟩
  · -- Exact identity `A_i x + T_i y = b_i`.
    have hexact : (∑ c : Fin d, P.A i c * (x c : ℝ)) + (∑ l : Fin r, F.T i l * y l) = P.b i := by
      have hAx : (∑ c : Fin d, P.A i c * (x c : ℝ)) =
          ∑ j : Fin n, lam j * (P.A i ⬝ᵥ P.verts j) := by
        calc ∑ c : Fin d, P.A i c * (x c : ℝ)
            = ∑ c : Fin d, P.A i c * (∑ j : Fin n, lam j * P.verts j c) :=
              Finset.sum_congr rfl fun c _ => by rw [hxcomb c]
          _ = ∑ c : Fin d, ∑ j : Fin n, lam j * (P.A i c * P.verts j c) :=
              Finset.sum_congr rfl fun c _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, lam j * (P.A i ⬝ᵥ P.verts j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
      have hTy : (∑ l : Fin r, F.T i l * y l) = ∑ j : Fin n, lam j * slackMatrix P i j := by
        calc ∑ l : Fin r, F.T i l * (∑ j : Fin n, F.U l j * lam j)
            = ∑ l : Fin r, ∑ j : Fin n, lam j * (F.T i l * F.U l j) :=
              Finset.sum_congr rfl fun l _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, lam j * (∑ l : Fin r, F.T i l * F.U l j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
          _ = ∑ j : Fin n, lam j * slackMatrix P i j :=
              Finset.sum_congr rfl fun j _ => by
                have h := congrFun (congrFun F.mul_eq i) j
                exact congrArg (lam j * ·) h
      rw [hAx, hTy, ← Finset.sum_add_distrib]
      calc ∑ j : Fin n, (lam j * (P.A i ⬝ᵥ P.verts j) + lam j * slackMatrix P i j)
          = ∑ j : Fin n, lam j * P.b i :=
            Finset.sum_congr rfl fun j _ => by simp only [slackMatrix]; ring
        _ = P.b i := by rw [← Finset.sum_mul, hlam1, one_mul]
    let Tbar : Fin r → ℝ := fun l =>
      (code.T_int p l : ℝ) / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))
    have hrewrite :
        (∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) + (∑ l : Fin r, Tbar l * y l) -
          (code.b_bar p : ℝ) = ∑ l : Fin r, (Tbar l - F.T i l) * y l := by
      have hAsum : (∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) =
          ∑ c : Fin d, P.A i c * (x c : ℝ) :=
        Finset.sum_congr rfl fun c _ => by rw [hA c]
      rw [hAsum, hb]
      have hdiff : (∑ l : Fin r, (Tbar l - F.T i l) * y l) =
          (∑ l : Fin r, Tbar l * y l) - (∑ l : Fin r, F.T i l * y l) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [show (∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) +
        (∑ l : Fin r, ((code.T_int p l : ℝ) /
          (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * y l) - (code.b_bar p : ℝ) =
        ∑ l : Fin r, (Tbar l - F.T i l) * y l from hrewrite]
    calc |∑ l : Fin r, (Tbar l - F.T i l) * y l|
        ≤ ∑ l : Fin r, |(Tbar l - F.T i l) * y l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin r, (1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * (Δ : ℝ) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (hy_bd l).1]
          exact mul_le_mul (hTdiff l) (hy_bd l).2 (hy_bd l).1 (by positivity)
      _ = (r : ℝ) * ((1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * (Δ : ℝ)) := by
          simp
      _ = 1 / (4 * ((d + r : ℕ) : ℝ)) := by
          have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdr' : ((d + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hΔ' : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hr', hdr', hΔ']
  · simp [hA0, hb0, hT0]
    positivity

/-- **Lemma 5, Claim 7 (`frt12_lemma5_claim7`):**
Every lattice point `x ∈ ℤ^d` satisfying the rounded feasibility condition belongs to `P ∩ ℤ^d`. -/
theorem frt12_lemma5_claim7 {d m n r Δ k : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) (hk : k ≤ d + r)
    (P : PolytopeRep d m 0 n)
    (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (hA_int : ∀ i c, P.A i c = (A_int i c : ℝ)) (hb_int : ∀ i, P.b i = (b_int i : ℝ))
    (F : NonnegFactorization (slackMatrix P) r)
    (I : Fin k → Fin m)
    (hcomb : ∀ ℓ : Fin m, ∃ lam : Fin k → ℝ,
      (∀ a : Fin k, |lam a| ≤ 1) ∧
      (∀ c : Fin d, P.A ℓ c = ∑ a : Fin k, lam a * P.A (I a) c) ∧
      (∀ l : Fin r, F.T ℓ l = ∑ a : Fin k, lam a * F.T (I a) l))
    (code : RoundedExtensionCode d r Δ)
    (hfirst_k : ∀ a : Fin k,
      let p : Fin (d + r) := ⟨a.val, lt_of_lt_of_le a.isLt hk⟩
      (∀ c, (code.A_bar p c : ℝ) = P.A (I a) c) ∧
      (code.b_bar p : ℝ) = P.b (I a) ∧
      (∀ l, |F.T (I a) l -
        (code.T_int p l : ℝ) / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))| ≤
          1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ)))) :
    roundedLatticeSet code ⊆ polytopeLatticeSet P := by
  intro x hxY
  rcases hxY with ⟨y, hy_bd, hy_approx⟩
  by_contra hx_notP
  have hviol : ∃ ℓ : Fin m, P.b ℓ < P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) := by
    by_contra hall
    push Not at hall
    apply hx_notP
    change (fun c => (x c : ℝ)) ∈ P.set
    rw [PolytopeRep.set, P.hrep_eq_vrep]
    exact ⟨fun r0 => r0.elim0, hall⟩
  rcases hviol with ⟨ℓ, hℓ_lt⟩
  -- Integral gap: `A_ℓ · x - b_ℓ ≥ 1`.
  have hgap1 : (1 : ℝ) ≤ P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) - P.b ℓ := by
    have hdot_int : P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) = ((∑ c : Fin d, A_int ℓ c * x c : ℤ) : ℝ) := by
      simp only [dotProduct, hA_int, Int.cast_sum, Int.cast_mul]
    rw [hdot_int, hb_int ℓ] at hℓ_lt ⊢
    have hlt_int : b_int ℓ < ∑ c : Fin d, A_int ℓ c * x c := by exact_mod_cast hℓ_lt
    have hge_int : b_int ℓ + 1 ≤ ∑ c : Fin d, A_int ℓ c * x c := by omega
    have hge_r : ((b_int ℓ + 1 : ℤ) : ℝ) ≤ ((∑ c : Fin d, A_int ℓ c * x c : ℤ) : ℝ) := by
      exact_mod_cast hge_int
    rw [Int.cast_add, Int.cast_one] at hge_r
    linarith
  obtain ⟨lam, hlam_le, hlamA, hlamT⟩ := hcomb ℓ
  -- Nonemptiness of `P` forces `P.b ℓ = ∑ a, lam a * P.b (I a)`.
  have hlamb : P.b ℓ = ∑ a : Fin k, lam a * P.b (I a) := by
    let j0 : Fin n := ⟨0, P.nonempty⟩
    let v0 : Fin d → ℝ := P.verts j0
    let y0 : Fin r → ℝ := fun l => F.U l j0
    have hrow_eq : ∀ i : Fin m, P.b i = P.A i ⬝ᵥ v0 + ∑ l : Fin r, F.T i l * y0 l := by
      intro i
      have hS := congrFun (congrFun F.mul_eq i) j0
      change (∑ l : Fin r, F.T i l * F.U l j0) = P.b i - P.A i ⬝ᵥ v0 at hS
      linarith
    rw [hrow_eq ℓ]
    have h1 : P.A ℓ ⬝ᵥ v0 = ∑ a : Fin k, lam a * (P.A (I a) ⬝ᵥ v0) := by
      simp only [dotProduct]
      calc ∑ c : Fin d, P.A ℓ c * v0 c
          = ∑ c : Fin d, (∑ a : Fin k, lam a * P.A (I a) c) * v0 c :=
            Finset.sum_congr rfl fun c _ => by rw [hlamA c]
        _ = ∑ a : Fin k, lam a * (∑ c : Fin d, P.A (I a) c * v0 c) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have h2 : (∑ l : Fin r, F.T ℓ l * y0 l) =
        ∑ a : Fin k, lam a * (∑ l : Fin r, F.T (I a) l * y0 l) := by
      calc ∑ l : Fin r, F.T ℓ l * y0 l
          = ∑ l : Fin r, (∑ a : Fin k, lam a * F.T (I a) l) * y0 l :=
            Finset.sum_congr rfl fun l _ => by rw [hlamT l]
        _ = ∑ a : Fin k, lam a * (∑ l : Fin r, F.T (I a) l * y0 l) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_add, ← hrow_eq (I a)]
  -- Bound each unrounded residual `|A_{I a} x + T_{I a} y - b_{I a}| ≤ 2 / (4 (d + r))`.
  have hres_le : ∀ a : Fin k,
      |P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T (I a) l * y l) - P.b (I a)| ≤
        2 / (4 * ((d + r : ℕ) : ℝ)) := by
    intro a
    let p : Fin (d + r) := ⟨a.val, lt_of_lt_of_le a.isLt hk⟩
    obtain ⟨hAp, hbp, hTp⟩ := hfirst_k a
    let Tbar : Fin r → ℝ := fun l =>
      (code.T_int p l : ℝ) / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))
    have hsplit :
        P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T (I a) l * y l) - P.b (I a) =
        ((∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) +
          (∑ l : Fin r, Tbar l * y l) - (code.b_bar p : ℝ)) +
        ∑ l : Fin r, (F.T (I a) l - Tbar l) * y l := by
      have hAsum : P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) =
          ∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ) :=
        Finset.sum_congr rfl fun c _ => by rw [hAp c]
      rw [hAsum, hbp]
      have hdiff : (∑ l : Fin r, (F.T (I a) l - Tbar l) * y l) =
          (∑ l : Fin r, F.T (I a) l * y l) - (∑ l : Fin r, Tbar l * y l) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hpert : |∑ l : Fin r, (F.T (I a) l - Tbar l) * y l| ≤ 1 / (4 * ((d + r : ℕ) : ℝ)) := by
      calc |∑ l : Fin r, (F.T (I a) l - Tbar l) * y l|
          ≤ ∑ l : Fin r, |(F.T (I a) l - Tbar l) * y l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin r, (1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * (Δ : ℝ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (hy_bd l).1]
            exact mul_le_mul (hTp l) (hy_bd l).2 (hy_bd l).1 (by positivity)
        _ = (r : ℝ) * ((1 / (4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ))) * (Δ : ℝ)) := by
            simp
        _ = 1 / (4 * ((d + r : ℕ) : ℝ)) := by
            have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hdr' : ((d + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hΔ' : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hr', hdr', hΔ']
    rw [hsplit]
    have htri := abs_add_le
      ((∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) +
        (∑ l : Fin r, Tbar l * y l) - (code.b_bar p : ℝ))
      (∑ l : Fin r, (F.T (I a) l - Tbar l) * y l)
    have happrox : |(∑ c : Fin d, (code.A_bar p c : ℝ) * (x c : ℝ)) +
        (∑ l : Fin r, Tbar l * y l) - (code.b_bar p : ℝ)| ≤ 1 / (4 * ((d + r : ℕ) : ℝ)) :=
      hy_approx p
    have htwo : (1 : ℝ) / (4 * ((d + r : ℕ) : ℝ)) + 1 / (4 * ((d + r : ℕ) : ℝ)) =
        2 / (4 * ((d + r : ℕ) : ℝ)) := by ring
    linarith
  -- Combine `1 ≤ A_ℓ x - b_ℓ + T_ℓ y = ∑ a, lam a * (A_{I a} x + T_{I a} y - b_{I a}) ≤ 1/2`.
  have hTℓ_nn : 0 ≤ ∑ l : Fin r, F.T ℓ l * y l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (F.T_nonneg ℓ l) (hy_bd l).1
  have h1_le : (1 : ℝ) ≤
      |P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T ℓ l * y l) - P.b ℓ| := by
    have hge : (1 : ℝ) ≤ P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T ℓ l * y l) - P.b ℓ := by
      linarith
    exact hge.trans (le_abs_self _)
  have hlin_comb :
      P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T ℓ l * y l) - P.b ℓ =
      ∑ a : Fin k, lam a *
        (P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T (I a) l * y l) - P.b (I a)) := by
    have h1 : P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) =
        ∑ a : Fin k, lam a * (P.A (I a) ⬝ᵥ (fun c => (x c : ℝ))) := by
      simp only [dotProduct]
      calc ∑ c : Fin d, P.A ℓ c * (x c : ℝ)
          = ∑ c : Fin d, (∑ a : Fin k, lam a * P.A (I a) c) * (x c : ℝ) :=
            Finset.sum_congr rfl fun c _ => by rw [hlamA c]
        _ = ∑ a : Fin k, lam a * (∑ c : Fin d, P.A (I a) c * (x c : ℝ)) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have h2 : (∑ l : Fin r, F.T ℓ l * y l) =
        ∑ a : Fin k, lam a * (∑ l : Fin r, F.T (I a) l * y l) := by
      calc ∑ l : Fin r, F.T ℓ l * y l
          = ∑ l : Fin r, (∑ a : Fin k, lam a * F.T (I a) l) * y l :=
            Finset.sum_congr rfl fun l _ => by rw [hlamT l]
        _ = ∑ a : Fin k, lam a * (∑ l : Fin r, F.T (I a) l * y l) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, hlamb]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hle_half :
      |P.A ℓ ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T ℓ l * y l) - P.b ℓ| ≤ 1 / 2 := by
    rw [hlin_comb]
    have hdr_pos : (0 : ℝ) < ((d + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < d + r by omega)
    have hk_r : (k : ℝ) ≤ ((d + r : ℕ) : ℝ) := by exact_mod_cast hk
    calc |∑ a : Fin k, lam a *
            (P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T (I a) l * y l) - P.b (I a))|
        ≤ ∑ a : Fin k, |lam a *
            (P.A (I a) ⬝ᵥ (fun c => (x c : ℝ)) + (∑ l : Fin r, F.T (I a) l * y l) - P.b (I a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin k, 1 * (2 / (4 * ((d + r : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hlam_le a) (hres_le a) (abs_nonneg _) zero_le_one
      _ = (k : ℝ) * (2 / (4 * ((d + r : ℕ) : ℝ))) := by simp
      _ ≤ ((d + r : ℕ) : ℝ) * (2 / (4 * ((d + r : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_r (by positivity)
      _ = 1 / 2 := by
          have hdr_ne : ((d + r : ℕ) : ℝ) ≠ 0 := hdr_pos.ne'
          field_simp [hdr_ne]; ring
  linarith

/-- **Lemma 5 (Integral Polytope Rounding Lemma, FRT12 Lemma 5, `0`-`MeasureTheory`):**
Given a bounded polytope `P` with integral H-description `A x ≤ b` bounded by `Δ ≥ 1`, slack
entries bounded by `Δ^2`, and a size-`r` (`r ≥ 1`) bounded linear extension, there exists a
`RoundedExtensionCode d r Δ` whose approximate integer feasibility set equals `P ∩ ℤ^d`. -/
theorem frt12_lemma5_rounding {d m n r Δ : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ)
    (P : PolytopeRep d m 0 n)
    (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (hA_int : ∀ i c, P.A i c = (A_int i c : ℝ)) (hb_int : ∀ i, P.b i = (b_int i : ℝ))
    (hA_bd : ∀ i c, |A_int i c| ≤ (Δ : ℤ)) (hb_bd : ∀ i, |b_int i| ≤ (Δ : ℤ))
    (hS_bd : ∀ i j, slackMatrix P i j ≤ (Δ : ℝ) ^ 2)
    (hxc : HasXcLe P.set r) :
    ∃ code : RoundedExtensionCode d r Δ, polytopeLatticeSet P = roundedLatticeSet code := by
  -- Step 1: Yannakakis converse + Lemma 4 Rothvoß normalization.
  rcases hxc with ⟨ext⟩
  obtain ⟨F0⟩ := hasNonnegRankLe_of_extension P ext
  obtain ⟨F, hFnorm⟩ := exists_normalized_nonnegFactorization F0
  have hS_norm : matInfNorm (slackMatrix P) ≤ (Δ : ℝ) ^ 2 :=
    matInfNorm_le (slackMatrix P) (sq_nonneg _) fun i j => by
      rw [abs_of_nonneg (slackMatrix_nonneg P i j)]; exact hS_bd i j
  have hsqrt_le : Real.sqrt (matInfNorm (slackMatrix P)) ≤ (Δ : ℝ) := by
    calc Real.sqrt (matInfNorm (slackMatrix P))
        ≤ Real.sqrt ((Δ : ℝ) ^ 2) := Real.sqrt_le_sqrt hS_norm
      _ = (Δ : ℝ) := Real.sqrt_sq (Nat.cast_nonneg Δ)
  have hL4 := frt12_lemma4_rothvoss_normalization F hFnorm
  have hT_le : ∀ i l, F.T i l ≤ (Δ : ℝ) := fun i l => (hL4.2.1 i l).trans hsqrt_le
  have hU_le : ∀ l j, F.U l j ≤ (Δ : ℝ) := fun l j => (hL4.2.2 l j).trans hsqrt_le
  -- Step 2: Global max-`|det|` Cramer row-basis selection on `M = [A | T]`.
  let M : Matrix (Fin m) (Fin (d + r)) ℝ := fun i j =>
    if hj : j.val < d then P.A i ⟨j.val, hj⟩ else F.T i ⟨j.val - d, by omega⟩
  obtain ⟨k, I, _, hk_le, _, _, hcombM⟩ := exists_max_det_row_basis M
  have hcomb : ∀ ℓ : Fin m, ∃ lam : Fin k → ℝ,
      (∀ a : Fin k, |lam a| ≤ 1) ∧
      (∀ c : Fin d, P.A ℓ c = ∑ a : Fin k, lam a * P.A (I a) c) ∧
      (∀ l : Fin r, F.T ℓ l = ∑ a : Fin k, lam a * F.T (I a) l) := by
    intro ℓ
    obtain ⟨lam, hlam_le, hMℓ⟩ := hcombM ℓ
    refine ⟨lam, hlam_le, fun c => ?_, fun l => ?_⟩
    · have h := congrFun hMℓ ⟨c.val, by omega⟩
      simp only [M, c.isLt, ↓reduceDIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h
    · have h := congrFun hMℓ ⟨d + l.val, by omega⟩
      have hnot : ¬ (d + l.val < d) := by omega
      have hsub : (⟨d + l.val - d, by omega⟩ : Fin r) = l := Fin.ext (by dsimp only; omega)
      simp only [M, hnot, ↓reduceDIte, hsub, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h
  -- Step 3: Floor-quantize `T_I` onto the `1 / (4 r (d + r) Δ)` grid and zero-pad to `d + r` rows.
  let Q_nat : ℕ := 4 * r * (d + r) * Δ
  have hQ_pos : 0 < Q_nat := by
    dsimp only [Q_nat]
    have h1 : 0 < 4 * r := by omega
    have h2 : 0 < d + r := by omega
    have h3 : 0 < Δ := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hQ_cast : (Q_nat : ℝ) = 4 * (r : ℝ) * ((d + r : ℕ) : ℝ) * (Δ : ℝ) := by
    dsimp only [Q_nat]; push_cast; ring
  let A_bar : Matrix (Fin (d + r)) (Fin d) ℤ := fun p c =>
    if hp : p.val < k then A_int (I ⟨p.val, hp⟩) c else 0
  let b_bar : Fin (d + r) → ℤ := fun p =>
    if hp : p.val < k then b_int (I ⟨p.val, hp⟩) else 0
  let T_int : Matrix (Fin (d + r)) (Fin r) ℕ := fun p l =>
    if hp : p.val < k then Nat.floor ((Q_nat : ℝ) * F.T (I ⟨p.val, hp⟩) l) else 0
  let code : RoundedExtensionCode d r Δ :=
    { A_bar := A_bar
      b_bar := b_bar
      T_int := T_int
      A_bound := fun p c => by
        dsimp only [A_bar]
        split_ifs with hp
        · exact hA_bd (I ⟨p.val, hp⟩) c
        · simp
      b_bound := fun p => by
        dsimp only [b_bar]
        split_ifs with hp
        · exact hb_bd (I ⟨p.val, hp⟩)
        · simp
      T_bound := fun p l => by
        dsimp only [T_int]
        split_ifs with hp
        · have hq := floor_quant_bounds hQ_pos (F.T_nonneg (I ⟨p.val, hp⟩) l)
            (hT_le (I ⟨p.val, hp⟩) l)
          have heq : Q_nat * Δ = 4 * r * (d + r) * Δ ^ 2 := by dsimp only [Q_nat]; ring
          exact heq ▸ hq.1
        · exact Nat.zero_le _ }
  refine ⟨code, Set.Subset.antisymm ?_ ?_⟩
  · refine frt12_lemma5_claim6 hr hΔ P F hU_le code fun p => ?_
    by_cases hp : p.val < k
    · left
      refine ⟨I ⟨p.val, hp⟩, fun c => ?_, ?_, fun l => ?_⟩
      · simp [code, A_bar, hp, hA_int]
      · simp [code, b_bar, hp, hb_int]
      · simp only [code, T_int, hp, ↓reduceDIte, ← hQ_cast]
        exact (floor_quant_bounds hQ_pos (F.T_nonneg (I ⟨p.val, hp⟩) l)
          (hT_le (I ⟨p.val, hp⟩) l)).2
    · right
      refine ⟨fun c => by simp [code, A_bar, hp], by simp [code, b_bar, hp],
        fun l => by simp [code, T_int, hp]⟩
  · refine frt12_lemma5_claim7 hr hΔ hk_le P A_int b_int hA_int hb_int F I hcomb code fun a => ?_
    have ha : a.val < k := a.isLt
    have hfin : (⟨a.val, ha⟩ : Fin k) = a := Fin.ext rfl
    refine ⟨fun c => ?_, ?_, fun l => ?_⟩
    · simp [code, A_bar, ha, hfin, hA_int]
    · simp [code, b_bar, ha, hfin, hb_int]
    · simp only [code, T_int, ha, ↓reduceDIte, hfin, ← hQ_cast]
      exact (floor_quant_bounds hQ_pos (F.T_nonneg (I a) l) (hT_le (I a) l)).2

/-! ## Section 4: Parabola Grid Polygons, Sharp `4 n^2` Bounds & Exact Recovery -/

/-- The `n` planar vertices `(xs k, (xs k)^2)` along the parabola `y = x^2` for a strictly
increasing sequence `xs : Fin n → ℕ`. -/
def parabolaPolyArray {n : ℕ} (xs : Fin n → ℕ) : Array (ℝ × ℝ) :=
  Array.ofFn fun k : Fin n => ((xs k : ℝ), ((xs k : ℝ) ^ 2))

/-- Size of `parabolaPolyArray xs` is `n`. -/
@[simp]
theorem parabolaPolyArray_size {n : ℕ} (xs : Fin n → ℕ) : (parabolaPolyArray xs).size = n := by
  simp [parabolaPolyArray]

/-- Every strictly increasing parabola vertex sequence (`n ≥ 3`) is `CyclicConvex` with `s = -1`. -/
theorem parabolaPolyArray_cyclicConvex {n : ℕ} (hn : 3 ≤ n) {xs : Fin n → ℕ}
    (hmono : StrictMono xs) :
    CyclicConvex (parabolaPolyArray xs) ∧
    ∀ i j : Fin (parabolaPolyArray xs).size,
      0 ≤ (-1 : ℝ) * direction (parabolaPolyArray xs)[i]
        (parabolaPolyArray xs)[cyclicNext i] (parabolaPolyArray xs)[j] := by
  have htri : ∀ i j k : Fin (parabolaPolyArray xs).size, i < j → j < k →
      direction (parabolaPolyArray xs)[i] (parabolaPolyArray xs)[j] (parabolaPolyArray xs)[k] < 0 := by
    intro i j k hij hjk
    have hi : i.val < n := lt_of_lt_of_eq i.isLt (parabolaPolyArray_size xs)
    have hj : j.val < n := lt_of_lt_of_eq j.isLt (parabolaPolyArray_size xs)
    have hk : k.val < n := lt_of_lt_of_eq k.isLt (parabolaPolyArray_size xs)
    have hget : ∀ (u : Fin (parabolaPolyArray xs).size) (hu : u.val < n),
        (parabolaPolyArray xs)[u] = ((xs ⟨u.val, hu⟩ : ℝ), (xs ⟨u.val, hu⟩ : ℝ) ^ 2) := by
      intro u hu
      change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[u.val]'(by simpa using hu) = _
      rw [Array.getElem_ofFn]
    rw [hget i hi, hget j hj, hget k hk, direction_parabola]
    have hxij : (xs ⟨i.val, hi⟩ : ℝ) < (xs ⟨j.val, hj⟩ : ℝ) := by
      exact_mod_cast hmono (show (⟨i.val, hi⟩ : Fin n) < ⟨j.val, hj⟩ from hij)
    have hxjk : (xs ⟨j.val, hj⟩ : ℝ) < (xs ⟨k.val, hk⟩ : ℝ) := by
      exact_mod_cast hmono (show (⟨j.val, hj⟩ : Fin n) < ⟨k.val, hk⟩ from hjk)
    have h1 : 0 < (xs ⟨j.val, hj⟩ : ℝ) - (xs ⟨i.val, hi⟩ : ℝ) := sub_pos.mpr hxij
    have h2 : 0 < (xs ⟨k.val, hk⟩ : ℝ) - (xs ⟨i.val, hi⟩ : ℝ) := sub_pos.mpr (hxij.trans hxjk)
    have h3 : 0 < (xs ⟨k.val, hk⟩ : ℝ) - (xs ⟨j.val, hj⟩ : ℝ) := sub_pos.mpr hxjk
    have hprod : 0 < ((xs ⟨j.val, hj⟩ : ℝ) - (xs ⟨i.val, hi⟩ : ℝ)) *
        ((xs ⟨k.val, hk⟩ : ℝ) - (xs ⟨i.val, hi⟩ : ℝ)) *
        ((xs ⟨k.val, hk⟩ : ℝ) - (xs ⟨j.val, hj⟩ : ℝ)) := mul_pos (mul_pos h1 h2) h3
    linarith
  exact cyclicConvex_of_neg_triples (parabolaPolyArray xs) (by simp [hn]) htri

/-- Sharp reduced integral facet matrix `A_int ∈ ℤ^{n × 2}` of a parabola `n`-gon (`n ≥ 3`):
- lower edge `k < n - 1`: `(x_k + x_{k+1}) x - y ≤ x_k x_{k+1}`,
- closing upper chord `k = n - 1`: `-(x_0 + x_{n-1}) x + y ≤ -x_0 x_{n-1}`. -/
def parabolaAInt {n : ℕ} (hn : 3 ≤ n) (xs : Fin n → ℕ) : Matrix (Fin n) (Fin 2) ℤ :=
  fun k =>
    if hk : k.val + 1 < n then
      ![((xs k + xs ⟨k.val + 1, hk⟩ : ℕ) : ℤ), -1]
    else
      ![-((xs ⟨0, by omega⟩ + xs ⟨n - 1, by omega⟩ : ℕ) : ℤ), 1]

/-- Sharp reduced integral facet RHS `b_int ∈ ℤ^n` of a parabola `n`-gon (`n ≥ 3`). -/
def parabolaBInt {n : ℕ} (hn : 3 ≤ n) (xs : Fin n → ℕ) : Fin n → ℤ :=
  fun k =>
    if hk : k.val + 1 < n then
      ((xs k * xs ⟨k.val + 1, hk⟩ : ℕ) : ℤ)
    else
      -((xs ⟨0, by omega⟩ * xs ⟨n - 1, by omega⟩ : ℕ) : ℤ)

/-- Sharp reduced integral `PolytopeRep 2 n 0 n` for a parabola `n`-gon (`n ≥ 3`), obtained by
dividing each edge inequality of `cyclicConvexToPolytopeRep` by its positive horizontal span
`x_{k+1} - x_k` (resp. `x_{n-1} - x_0`). -/
noncomputable def parabolaPolytopeRep {n : ℕ} (hn : 3 ≤ n) {xs : Fin n → ℕ}
    (hmono : StrictMono xs) : PolytopeRep 2 n 0 n where
  A := fun k c => (parabolaAInt hn xs k c : ℝ)
  b := fun k => (parabolaBInt hn xs k : ℝ)
  C := fun r => r.elim0
  g := fun r => r.elim0
  verts := fun j => ![(xs j : ℝ), (xs j : ℝ) ^ 2]
  nonempty := by omega
  hrep_eq_vrep := by
    let v := parabolaPolyArray xs
    have hv_sz : v.size = n := parabolaPolyArray_size xs
    have hcc := parabolaPolyArray_cyclicConvex hn hmono
    let P0 := cyclicConvexToPolytopeRep v (by omega) hcc.1.1 (Or.inr rfl) hcc.2
    have hverts_eq : Set.range (fun j : Fin n => (![(xs j : ℝ), (xs j : ℝ) ^ 2] : Fin 2 → ℝ)) =
        Set.range P0.verts := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        let j0 : Fin v.size := ⟨j.val, by omega⟩
        refine ⟨j0, ?_⟩
        ext c
        have hget : v[j0] = ((xs j : ℝ), (xs j : ℝ) ^ 2) := by
          change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[j.val]'(by
            simp [j.isLt]) = _
          rw [Array.getElem_ofFn]
        change pairToVec2 v[j0] c = _
        rw [hget]
        fin_cases c <;> rfl
      · rintro ⟨j, rfl⟩
        have hj : j.val < n := lt_of_lt_of_eq j.isLt hv_sz
        refine ⟨⟨j.val, hj⟩, ?_⟩
        ext c
        have hget : v[j] = ((xs ⟨j.val, hj⟩ : ℝ), (xs ⟨j.val, hj⟩ : ℝ) ^ 2) := by
          change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[j.val]'(by
            simpa using hj) = _
          rw [Array.getElem_ofFn]
        change _ = pairToVec2 v[j] c
        rw [hget]
        fin_cases c <;> rfl
    rw [hverts_eq, P0.hrep_eq_vrep]
    ext x
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]
    -- Each edge inequality of `P0` is a positive scalar multiple of the reduced parabola inequality.
    have hscale : ∀ k : Fin n,
        let k0 : Fin v.size := ⟨k.val, by omega⟩
        ∃ α : ℝ, 0 < α ∧
          P0.b k0 - P0.A k0 ⬝ᵥ x =
            α * ((parabolaBInt hn xs k : ℝ) -
              (fun c => (parabolaAInt hn xs k c : ℝ)) ⬝ᵥ x) := by
      intro k k0
      have hsd := scaled_direction_eq_sub_dotProduct (-1 : ℝ) v[k0] v[cyclicNext k0] (vec2ToPair x)
      rw [pairToVec2_vec2ToPair] at hsd
      have hLHS : P0.b k0 - P0.A k0 ⬝ᵥ x =
          (-1 : ℝ) * direction v[k0] v[cyclicNext k0] (vec2ToPair x) := hsd.symm
      have hget : ∀ (u : Fin v.size) (hu : u.val < n),
          v[u] = ((xs ⟨u.val, hu⟩ : ℝ), (xs ⟨u.val, hu⟩ : ℝ) ^ 2) := by
        intro u hu
        change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[u.val]'(by
          simpa using hu) = _
        rw [Array.getElem_ofFn]
      by_cases hk : k.val + 1 < n
      · have hcn_val : (cyclicNext k0).val = k.val + 1 := by
          simp [cyclicNext, k0, hv_sz, Nat.mod_eq_of_lt hk]
        have hcn_lt : (cyclicNext k0).val < n := by omega
        have hcn_fin : (⟨(cyclicNext k0).val, hcn_lt⟩ : Fin n) = ⟨k.val + 1, hk⟩ :=
          Fin.ext hcn_val
        have hα : (0 : ℝ) < (xs ⟨k.val + 1, hk⟩ : ℝ) - (xs k : ℝ) := by
          have : xs k < xs ⟨k.val + 1, hk⟩ := hmono (show k < ⟨k.val + 1, hk⟩ by
            change k.val < k.val + 1; omega)
          exact sub_pos.mpr (by exact_mod_cast this)
        refine ⟨(xs ⟨k.val + 1, hk⟩ : ℝ) - (xs k : ℝ), hα, ?_⟩
        rw [hLHS, hget k0 k.isLt, hget (cyclicNext k0) hcn_lt, hcn_fin]
        simp only [direction_apply, vec2ToPair, parabolaAInt, parabolaBInt, hk, ↓reduceDIte,
          dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast
        ring
      · have hk_eq : k.val = n - 1 := by omega
        have hk_fin : k = ⟨n - 1, by omega⟩ := Fin.ext hk_eq
        have hcn_val : (cyclicNext k0).val = 0 := by
          simp [cyclicNext, k0, hv_sz, show k.val + 1 = n by omega]
        have hcn_lt : (cyclicNext k0).val < n := by omega
        have hcn_fin : (⟨(cyclicNext k0).val, hcn_lt⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext hcn_val
        have hα : (0 : ℝ) < (xs ⟨n - 1, by omega⟩ : ℝ) - (xs ⟨0, by omega⟩ : ℝ) := by
          have : xs ⟨0, by omega⟩ < xs ⟨n - 1, by omega⟩ :=
            hmono (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
              change 0 < n - 1; omega)
          exact sub_pos.mpr (by exact_mod_cast this)
        refine ⟨(xs ⟨n - 1, by omega⟩ : ℝ) - (xs ⟨0, by omega⟩ : ℝ), hα, ?_⟩
        rw [hLHS, hget k0 k.isLt, hget (cyclicNext k0) hcn_lt, hcn_fin]
        have hkf : (⟨k0.val, k.isLt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hk_eq
        rw [hkf]
        simp only [direction_apply, vec2ToPair, parabolaAInt, parabolaBInt, hk, ↓reduceDIte,
          dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast
        ring
    constructor
    · intro h i
      obtain ⟨α, hα, heq⟩ := hscale i
      have h0 : 0 ≤ P0.b ⟨i.val, by omega⟩ - P0.A ⟨i.val, by omega⟩ ⬝ᵥ x :=
        sub_nonneg.mpr (h ⟨i.val, by omega⟩)
      rw [heq] at h0
      have hge0 : 0 ≤ (parabolaBInt hn xs i : ℝ) -
          (fun c => (parabolaAInt hn xs i c : ℝ)) ⬝ᵥ x := by
        nlinarith
      linarith
    · intro h i0
      have hi : i0.val < n := lt_of_lt_of_eq i0.isLt hv_sz
      obtain ⟨α, hα, heq⟩ := hscale ⟨i0.val, hi⟩
      have hfin : (⟨(⟨i0.val, hi⟩ : Fin n).val, by omega⟩ : Fin v.size) = i0 := Fin.ext rfl
      rw [hfin] at heq
      have hge0 : 0 ≤ (parabolaBInt hn xs ⟨i0.val, hi⟩ : ℝ) -
          (fun c => (parabolaAInt hn xs ⟨i0.val, hi⟩ c : ℝ)) ⬝ᵥ x :=
        sub_nonneg.mpr (h ⟨i0.val, hi⟩)
      have hmul : 0 ≤ P0.b i0 - P0.A i0 ⬝ᵥ x := by rw [heq]; exact mul_nonneg hα.le hge0
      linarith
  tight := fun k => by
    by_cases hk : k.val + 1 < n
    · refine ⟨k, ?_⟩
      simp only [parabolaAInt, parabolaBInt, hk, ↓reduceDIte, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; ring
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [parabolaAInt, parabolaBInt, hk, ↓reduceDIte, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; ring

/-- The set of `parabolaPolytopeRep` coincides with the `CyclicConvex` polygon of
`parabolaPolyArray xs`. -/
theorem parabolaPolytopeRep_set_eq_cyclic {n : ℕ} (hn : 3 ≤ n) {xs : Fin n → ℕ}
    (hmono : StrictMono xs) :
    (parabolaPolytopeRep hn hmono).set =
      (cyclicConvexToPolytopeRep (parabolaPolyArray xs) (by simp [hn])
        (parabolaPolyArray_cyclicConvex hn hmono).1.1 (Or.inr rfl)
        (parabolaPolyArray_cyclicConvex hn hmono).2).set := by
  simp only [PolytopeRep.set]
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    let j0 : Fin (parabolaPolyArray xs).size := ⟨j.val, by simp [j.isLt]⟩
    refine ⟨j0, ?_⟩
    have hget : (parabolaPolyArray xs)[j0] = ((xs j : ℝ), (xs j : ℝ) ^ 2) := by
      change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[j.val]'(by
        simp [j.isLt]) = _
      rw [Array.getElem_ofFn]
    ext c
    change pairToVec2 (parabolaPolyArray xs)[j0] c = _
    rw [hget]
    fin_cases c <;> rfl
  · rintro ⟨j, rfl⟩
    have hj : j.val < n := lt_of_lt_of_eq j.isLt (parabolaPolyArray_size xs)
    refine ⟨⟨j.val, hj⟩, ?_⟩
    have hget : (parabolaPolyArray xs)[j] = ((xs ⟨j.val, hj⟩ : ℝ), (xs ⟨j.val, hj⟩ : ℝ) ^ 2) := by
      change (Array.ofFn fun r : Fin n => ((xs r : ℝ), (xs r : ℝ) ^ 2))[j.val]'(by
        simpa using hj) = _
      rw [Array.getElem_ofFn]
    ext c
    change _ = pairToVec2 (parabolaPolyArray xs)[j] c
    rw [hget]
    fin_cases c <;> simp [parabolaPolytopeRep, pairToVec2]

/-- **Sharp `4 n^2` Parabola Facet, RHS & Slack Bounds (`parabolaPolytopeRep_sharp_bounds`):**
For every strictly increasing `xs : Fin n → ℕ` inside `{1, ..., 2n}` (`n ≥ 3`), every entry of
`parabolaAInt`, `parabolaBInt`, and `slackMatrix (parabolaPolytopeRep hn hmono)` is bounded in
magnitude by `4 * n ^ 2`. -/
theorem parabolaPolytopeRep_sharp_bounds {n : ℕ} (hn : 3 ≤ n) {xs : Fin n → ℕ}
    (hmono : StrictMono xs) (hbd : ∀ j : Fin n, 1 ≤ xs j ∧ xs j ≤ 2 * n) :
    (∀ k c, |parabolaAInt hn xs k c| ≤ ((4 * n ^ 2 : ℕ) : ℤ)) ∧
    (∀ k, |parabolaBInt hn xs k| ≤ ((4 * n ^ 2 : ℕ) : ℤ)) ∧
    (∀ k j, slackMatrix (parabolaPolytopeRep hn hmono) k j ≤ ((4 * n ^ 2 : ℕ) : ℝ)) := by
  have h4n_le : 4 * n ≤ 4 * n ^ 2 := by nlinarith
  refine ⟨fun k c => ?_, fun k => ?_, fun k j => ?_⟩
  · dsimp only [parabolaAInt]
    split_ifs with hk
    · fin_cases c
      · change |((xs k + xs ⟨k.val + 1, hk⟩ : ℕ) : ℤ)| ≤ ((4 * n ^ 2 : ℕ) : ℤ)
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have h1 := (hbd k).2
        have h2 := (hbd ⟨k.val + 1, hk⟩).2
        have : xs k + xs ⟨k.val + 1, hk⟩ ≤ 4 * n ^ 2 := by omega
        exact_mod_cast this
      · change |(-1 : ℤ)| ≤ ((4 * n ^ 2 : ℕ) : ℤ)
        rw [abs_neg, abs_one]
        have : 1 ≤ 4 * n ^ 2 := by nlinarith
        exact_mod_cast this
    · fin_cases c
      · change |-((xs ⟨0, by omega⟩ + xs ⟨n - 1, by omega⟩ : ℕ) : ℤ)| ≤ ((4 * n ^ 2 : ℕ) : ℤ)
        rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
        have h1 := (hbd ⟨0, by omega⟩).2
        have h2 := (hbd ⟨n - 1, by omega⟩).2
        have : xs ⟨0, by omega⟩ + xs ⟨n - 1, by omega⟩ ≤ 4 * n ^ 2 := by omega
        exact_mod_cast this
      · change |(1 : ℤ)| ≤ ((4 * n ^ 2 : ℕ) : ℤ)
        rw [abs_one]
        have : 1 ≤ 4 * n ^ 2 := by nlinarith
        exact_mod_cast this
  · dsimp only [parabolaBInt]
    split_ifs with hk
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 := (hbd k).2
      have h2 := (hbd ⟨k.val + 1, hk⟩).2
      have : xs k * xs ⟨k.val + 1, hk⟩ ≤ 4 * n ^ 2 := by nlinarith
      exact_mod_cast this
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 := (hbd ⟨0, by omega⟩).2
      have h2 := (hbd ⟨n - 1, by omega⟩).2
      have : xs ⟨0, by omega⟩ * xs ⟨n - 1, by omega⟩ ≤ 4 * n ^ 2 := by nlinarith
      exact_mod_cast this
  · simp only [slackMatrix, parabolaPolytopeRep, parabolaAInt, parabolaBInt]
    split_ifs with hk
    · have hfact :
          (((xs k * xs ⟨k.val + 1, hk⟩ : ℕ) : ℤ) : ℝ) -
            (fun c : Fin 2 =>
              ((![((xs k + xs ⟨k.val + 1, hk⟩ : ℕ) : ℤ), -1] c : ℤ) : ℝ)) ⬝ᵥ
              ![(xs j : ℝ), (xs j : ℝ) ^ 2] =
          ((xs j : ℝ) - (xs k : ℝ)) * ((xs j : ℝ) - (xs ⟨k.val + 1, hk⟩ : ℝ)) := by
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast; ring
      rw [hfact]
      have hxj_pos : (0 : ℝ) ≤ (xs j : ℝ) := Nat.cast_nonneg _
      have hxk_pos : (0 : ℝ) ≤ (xs k : ℝ) := Nat.cast_nonneg _
      have hxk1_pos : (0 : ℝ) ≤ (xs ⟨k.val + 1, hk⟩ : ℝ) := Nat.cast_nonneg _
      have hxj_le : (xs j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (hbd j).2
      have hxk_le : (xs k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (hbd k).2
      have hxk1_le : (xs ⟨k.val + 1, hk⟩ : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (hbd ⟨k.val + 1, hk⟩).2
      have hbound : ((xs j : ℝ) - (xs k : ℝ)) * ((xs j : ℝ) - (xs ⟨k.val + 1, hk⟩ : ℝ)) ≤
          (2 * (n : ℝ)) * (2 * (n : ℝ)) := by
        by_cases hj : j.val ≤ k.val
        · have h1 : (xs j : ℝ) ≤ (xs k : ℝ) := by
            exact_mod_cast hmono.monotone (show j ≤ k from hj)
          have h2 : (xs j : ℝ) ≤ (xs ⟨k.val + 1, hk⟩ : ℝ) := by
            exact_mod_cast hmono.monotone (show j ≤ ⟨k.val + 1, hk⟩ by
              change j.val ≤ k.val + 1; omega)
          nlinarith
        · have h1 : (xs ⟨k.val + 1, hk⟩ : ℝ) ≤ (xs j : ℝ) := by
            exact_mod_cast hmono.monotone (show (⟨k.val + 1, hk⟩ : Fin n) ≤ j by
              change k.val + 1 ≤ j.val; omega)
          have h2 : (xs k : ℝ) ≤ (xs j : ℝ) := by
            exact_mod_cast hmono.monotone (show k ≤ j by change k.val ≤ j.val; omega)
          nlinarith
      push_cast
      linarith
    · have hfact :
          ((-((xs ⟨0, by omega⟩ * xs ⟨n - 1, by omega⟩ : ℕ) : ℤ) : ℝ)) -
            (fun c : Fin 2 =>
              ((![-((xs ⟨0, by omega⟩ + xs ⟨n - 1, by omega⟩ : ℕ) : ℤ), 1] c : ℤ) : ℝ)) ⬝ᵥ
              ![(xs j : ℝ), (xs j : ℝ) ^ 2] =
          ((xs j : ℝ) - (xs ⟨0, by omega⟩ : ℝ)) *
            ((xs ⟨n - 1, by omega⟩ : ℝ) - (xs j : ℝ)) := by
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast; ring
      rw [Int.cast_neg, hfact]
      have hx0_le_j : (xs ⟨0, by omega⟩ : ℝ) ≤ (xs j : ℝ) := by
        exact_mod_cast hmono.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j by
          change 0 ≤ j.val; omega)
      have hxj_le_last : (xs j : ℝ) ≤ (xs ⟨n - 1, by omega⟩ : ℝ) := by
        exact_mod_cast hmono.monotone (show j ≤ (⟨n - 1, by omega⟩ : Fin n) by
          change j.val ≤ n - 1; omega)
      have hxj_le : (xs j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (hbd j).2
      have hxlast_le : (xs ⟨n - 1, by omega⟩ : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (hbd ⟨n - 1, by omega⟩).2
      have hx0_nn : (0 : ℝ) ≤ (xs ⟨0, by omega⟩ : ℝ) := Nat.cast_nonneg _
      have hxj_nn : (0 : ℝ) ≤ (xs j : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith

/-- **Exact Parabola Vertex Recovery (`parabolaPolytopeRep_recover_subset`):**
Intersecting `polytopeLatticeSet (parabolaPolytopeRep hn hmono)` with the parabola locus
`Z_n = {(z, z^2) | z ∈ {1..2n}}` recovers `Set.range xs` with zero ambiguity
(`(conv(V) ∩ ℤ^2) ∩ Z = V`). -/
theorem parabolaPolytopeRep_recover_subset {n : ℕ} (hn : 3 ≤ n) {xs : Fin n → ℕ}
    (hmono : StrictMono xs) (z : ℕ) :
    (![(z : ℤ), ((z ^ 2 : ℕ) : ℤ)] : Fin 2 → ℤ) ∈
      polytopeLatticeSet (parabolaPolytopeRep hn hmono) ↔ z ∈ Set.range xs := by
  constructor
  · intro hzP
    have hle := fun k => (parabolaPolytopeRep hn hmono).le_of_mem hzP k
    -- Upper closing chord `k = n - 1` yields `xs 0 ≤ z ≤ xs (n - 1)`.
    have hlast := hle ⟨n - 1, by omega⟩
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp only [parabolaPolytopeRep, parabolaAInt, parabolaBInt, hnot, ↓reduceDIte, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlast
    push_cast at hlast
    have hquad_last : ((z : ℝ) - (xs ⟨0, by omega⟩ : ℝ)) *
        ((z : ℝ) - (xs ⟨n - 1, by omega⟩ : ℝ)) ≤ 0 := by linarith
    have hz_ge0 : xs ⟨0, by omega⟩ ≤ z := by
      by_contra hlt
      have h1 : (z : ℝ) < (xs ⟨0, by omega⟩ : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hlt)
      have h0l : (xs ⟨0, by omega⟩ : ℝ) < (xs ⟨n - 1, by omega⟩ : ℝ) := by
        exact_mod_cast hmono (show (⟨0, by omega⟩ : Fin n) < (⟨n - 1, by omega⟩ : Fin n) by
          change 0 < n - 1; omega)
      nlinarith
    have hz_le_last : z ≤ xs ⟨n - 1, by omega⟩ := by
      by_contra hlt
      have h1 : (xs ⟨n - 1, by omega⟩ : ℝ) < (z : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hlt)
      have h0l : (xs ⟨0, by omega⟩ : ℝ) < (xs ⟨n - 1, by omega⟩ : ℝ) := by
        exact_mod_cast hmono (show (⟨0, by omega⟩ : Fin n) < (⟨n - 1, by omega⟩ : Fin n) by
          change 0 < n - 1; omega)
      nlinarith
    by_contra hnot_mem
    have hne : ∀ j : Fin n, xs j ≠ z := fun j hj => hnot_mem ⟨j, hj⟩
    -- Find the first index `j` with `z < xs j`.
    have hex_gt : ∃ j : ℕ, ∃ hj : j < n, z < xs ⟨j, hj⟩ :=
      ⟨n - 1, by omega, lt_of_le_of_ne hz_le_last (Ne.symm (hne ⟨n - 1, by omega⟩))⟩
    let jMin : ℕ := Nat.find hex_gt
    obtain ⟨hjMin_lt, hz_lt_jMin⟩ := Nat.find_spec hex_gt
    have hjMin_pos : 0 < jMin := by
      by_contra h0
      have hj0 : jMin = 0 := by omega
      have : z < xs ⟨0, by omega⟩ := by
        have hfin : (⟨jMin, hjMin_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hj0
        rwa [hfin] at hz_lt_jMin
      omega
    let k : Fin n := ⟨jMin - 1, by omega⟩
    have hk_lt : k.val + 1 < n := by dsimp only [k]; omega
    have hxk_lt_z : xs k < z := by
      have hnot_lt : ¬ z < xs k := fun hlt =>
        Nat.find_min hex_gt (show k.val < jMin by dsimp only [k]; omega) ⟨k.isLt, hlt⟩
      exact lt_of_le_of_ne (Nat.le_of_not_lt hnot_lt) (hne k)
    have hfin_k1 : (⟨k.val + 1, hk_lt⟩ : Fin n) = ⟨jMin, hjMin_lt⟩ := Fin.ext (by dsimp only [k]; omega)
    have hz_lt_k1 : z < xs ⟨k.val + 1, hk_lt⟩ := by rwa [hfin_k1]
    have hfk := hle k
    simp only [parabolaPolytopeRep, parabolaAInt, parabolaBInt, hk_lt, ↓reduceDIte, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfk
    push_cast at hfk
    have h1 : (xs k : ℝ) < (z : ℝ) := by exact_mod_cast hxk_lt_z
    have h2 : (z : ℝ) < (xs ⟨k.val + 1, hk_lt⟩ : ℝ) := by exact_mod_cast hz_lt_k1
    nlinarith
  · rintro ⟨j, rfl⟩
    change (fun c : Fin 2 => ((![(xs j : ℤ), ((xs j ^ 2 : ℕ) : ℤ)] c : ℤ) : ℝ)) ∈
      (parabolaPolytopeRep hn hmono).set
    have heq : (fun c : Fin 2 => ((![(xs j : ℤ), ((xs j ^ 2 : ℕ) : ℤ)] c : ℤ) : ℝ)) =
        (parabolaPolytopeRep hn hmono).verts j := by
      ext c
      fin_cases c
      · simp [parabolaPolytopeRep]
      · simp [parabolaPolytopeRep]
    rw [heq]
    exact (parabolaPolytopeRep hn hmono).verts_mem j

/-- **Interior Lattice Point Negative-Control Witness (`frt12_e2_interior_lattice_point_witness`):**
For the parabola triangle `V = {(1, 1), (3, 9), (4, 16)}` (`n = 3`, `S = {1, 3, 4} ⊆ {1..6}`),
the lattice point `(2, 5) = (1/2)(1, 1) + (1/2)(3, 9)` belongs to `conv(V) ∩ ℤ^2` while lying
outside `V` and outside the parabola `y = x^2`, demonstrating why Theorem 8 recovers `V` via
`(conv(V) ∩ ℤ^2) ∩ Z_n = V` rather than `conv(V) ∩ ℤ^2 = V`. -/
theorem frt12_e2_interior_lattice_point_witness :
    let xs : Fin 3 → ℕ := ![1, 3, 4]
    have hmono : StrictMono xs := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [xs]
    let P := parabolaPolytopeRep (le_refl 3) hmono
    (![(2 : ℤ), 5] : Fin 2 → ℤ) ∈ polytopeLatticeSet P ∧
    (∀ j : Fin 3, (![(2 : ℤ), 5] : Fin 2 → ℤ) ≠ ![(xs j : ℤ), ((xs j ^ 2 : ℕ) : ℤ)]) ∧
    (5 : ℤ) ≠ (2 : ℤ) ^ 2 := by
  intro xs hmono P
  refine ⟨?_, fun j h => ?_, by norm_num⟩
  · change (fun c : Fin 2 => ((![(2 : ℤ), 5] c : ℤ) : ℝ)) ∈ P.set
    rw [PolytopeRep.set, P.hrep_eq_vrep]
    refine ⟨fun r => r.elim0, fun k => ?_⟩
    fin_cases k
    · simp only [P, parabolaPolytopeRep, parabolaAInt, parabolaBInt, xs,
        show (0 : ℕ) + 1 < 3 by omega, ↓reduceDIte, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp only [P, parabolaPolytopeRep, parabolaAInt, parabolaBInt, xs,
        show (1 : ℕ) + 1 < 3 by omega, ↓reduceDIte, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp only [P, parabolaPolytopeRep, parabolaAInt, parabolaBInt, xs,
        show ¬ ((2 : ℕ) + 1 < 3) by omega, ↓reduceDIte, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  · have h0 := congrFun h 0
    fin_cases j <;> simp [xs] at h0

/-! ## Section 5: Theorem 8 — `Ω(√(n / log n))` Grid Polygon Lower Bound -/

/-- Elementary central-binomial lower bound `2 ^ n ≤ Nat.choose (2 * n) n` for all `n : ℕ`. -/
theorem two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
          (2 * (n + 1)) * Nat.choose (2 * n + 1) n := by
        have h := Nat.add_one_mul_choose_eq (2 * n + 1) n
        have heq : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [heq]
        linarith
      have hge1 : Nat.choose (2 * n) n ≤ Nat.choose (2 * n + 1) n :=
        Nat.choose_le_choose n (by omega)
      have hge2 : (n + 1) * (2 * Nat.choose (2 * n) n) ≤
          (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by
        rw [hmul]
        have : 2 * (n + 1) * Nat.choose (2 * n) n ≤ 2 * (n + 1) * Nat.choose (2 * n + 1) n :=
          Nat.mul_le_mul_left _ hge1
        linarith
      have hstep : 2 * Nat.choose (2 * n) n ≤ Nat.choose (2 * (n + 1)) (n + 1) :=
        Nat.le_of_mul_le_mul_left hge2 (by omega)
      calc 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        _ ≤ 2 * Nat.choose (2 * n) n := Nat.mul_le_mul_left 2 ih
        _ ≤ Nat.choose (2 * (n + 1)) (n + 1) := hstep

/-- `0`-`MeasureTheory` elementary bound `1 / 2 ≤ Real.log 2` from `Real.add_one_le_exp`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

/-- `0`-`MeasureTheory` elementary bound `1 < Real.log 3` from `Real.add_one_le_exp (-1/6)`. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 6 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp1 : Real.exp 1 < 3 := by
    have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    calc (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ)
        ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hexp6 6
      _ < 3 := by norm_num
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp1

/-- For every `n ≥ 3`, `(Nat.log 2 n : ℝ) + 1 ≤ 3 * Real.log (n : ℝ)` (`0`-`MeasureTheory`). -/
theorem nat_log_add_one_le_three_real_log {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog3 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_pow : ((Nat.log 2 n : ℝ) * Real.log 2) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h
  have hnat_log : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg _)
    linarith
  push_cast
  linarith

/-- Padded fixed-`r` encoding target used in Theorem 8's counting injection: stores the exact
extension complexity `r ∈ {1..R}` together with zero-padded `(Ā, b̄, T_int)` arrays of uniform
ambient size `2 + R` and entry bounds at `Δ = 4 n^2`. -/
abbrev Thm8CodeSpace (n R : ℕ) :=
  Fin R ×
  (Fin (2 + R) → Fin 2 → Fin (8 * n ^ 2 + 1)) ×
  (Fin (2 + R) → Fin (8 * n ^ 2 + 1)) ×
  (Fin (2 + R) → Fin R → Fin (4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1))

/-- Cardinality upper bound `Fintype.card (Thm8CodeSpace n R) ≤ 2 ^ (27 * (Nat.log 2 n + 1) * R^2)`
for all `n ≥ 3` and `3 ≤ R ≤ n`. -/
theorem card_thm8CodeSpace_le {n R : ℕ} (hn : 3 ≤ n) (hR3 : 3 ≤ R) (hRn : R ≤ n) :
    Fintype.card (Thm8CodeSpace n R) ≤ 2 ^ (27 * (Nat.log 2 n + 1) * R ^ 2) := by
  let L : ℕ := Nat.log 2 n + 1
  have hL2 : 2 ≤ L := by
    have hlog1 : 1 ≤ Nat.log 2 n := by
      have : 2 ^ 1 ≤ n := by omega
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
    omega
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hn_le : n ≤ 2 ^ L := hn_lt.le
  have hR_le : R ≤ 2 ^ L := hRn.trans hn_le
  have hMA : 8 * n ^ 2 + 1 ≤ 2 ^ (4 * L) := by
    have h1 : 8 * n ^ 2 + 1 ≤ 16 * n ^ 2 := by nlinarith
    have h2 : 16 * n ^ 2 ≤ 2 ^ 4 * (2 ^ L) ^ 2 := by
      have hnsq : n ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hn_le 2
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this]
      exact Nat.mul_le_mul_left (2 ^ 4) hnsq
    have h3 : 2 ^ 4 * (2 ^ L) ^ 2 = 2 ^ (4 + 2 * L) := by
      rw [← pow_mul, ← pow_add, mul_comm L 2]
    have h4 : 4 + 2 * L ≤ 4 * L := by omega
    exact h1.trans (h2.trans (h3.le.trans (Nat.pow_le_pow_right (by norm_num) h4)))
  have hMT : 4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1 ≤ 2 ^ (10 * L) := by
    have h2R : 2 + R ≤ 2 * n := by omega
    have hstep1 : 4 * R * (2 + R) ≤ 8 * n ^ 2 := by
      have h1 : R * (2 + R) ≤ n * (2 * n) := Nat.mul_le_mul hRn h2R
      nlinarith
    have hstep2 : 4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1 ≤ 256 * n ^ 6 := by
      have h1 : 4 * R * (2 + R) * (4 * n ^ 2) ^ 2 ≤ (8 * n ^ 2) * (16 * n ^ 4) := by
        have hsq : (4 * n ^ 2) ^ 2 = 16 * n ^ 4 := by ring
        rw [hsq]
        exact Nat.mul_le_mul_right _ hstep1
      have hpos6 : 1 ≤ 128 * n ^ 6 := by
        have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by omega)
        omega
      linarith [show (8 * n ^ 2) * (16 * n ^ 4) = 128 * n ^ 6 by ring]
    have hstep3 : 256 * n ^ 6 ≤ 2 ^ 8 * (2 ^ L) ^ 6 := by
      have : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [this]
      exact Nat.mul_le_mul_left (2 ^ 8) (Nat.pow_le_pow_left hn_le 6)
    have hstep4 : 2 ^ 8 * (2 ^ L) ^ 6 = 2 ^ (8 + 6 * L) := by
      rw [← pow_mul, ← pow_add, mul_comm L 6]
    have hstep5 : 8 + 6 * L ≤ 10 * L := by omega
    exact hstep2.trans (hstep3.trans (hstep4.le.trans (Nat.pow_le_pow_right (by norm_num) hstep5)))
  have hcard_eq :
      Fintype.card (Thm8CodeSpace n R) =
        R * (8 * n ^ 2 + 1) ^ (2 * (2 + R)) * (8 * n ^ 2 + 1) ^ (2 + R) *
          (4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1) ^ (R * (2 + R)) := by
    simp only [Thm8CodeSpace, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← pow_mul]
    ring
  rw [hcard_eq]
  have hMA_comb : (8 * n ^ 2 + 1) ^ (2 * (2 + R)) * (8 * n ^ 2 + 1) ^ (2 + R) =
      (8 * n ^ 2 + 1) ^ (3 * (2 + R)) := by
    rw [← pow_add]
    congr 1; ring
  rw [mul_assoc R, hMA_comb]
  have h1 : R * (8 * n ^ 2 + 1) ^ (3 * (2 + R)) *
      (4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1) ^ (R * (2 + R)) ≤
      2 ^ L * (2 ^ (4 * L)) ^ (3 * (2 + R)) * (2 ^ (10 * L)) ^ (R * (2 + R)) := by
    refine Nat.mul_le_mul (Nat.mul_le_mul hR_le (Nat.pow_le_pow_left hMA _))
      (Nat.pow_le_pow_left hMT _)
  have h2 : 2 ^ L * (2 ^ (4 * L)) ^ (3 * (2 + R)) * (2 ^ (10 * L)) ^ (R * (2 + R)) =
      2 ^ (L + 4 * L * (3 * (2 + R)) + 10 * L * (R * (2 + R))) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hexp : L + 4 * L * (3 * (2 + R)) + 10 * L * (R * (2 + R)) ≤ 27 * L * R ^ 2 := by
    have hfactor : L + 4 * L * (3 * (2 + R)) + 10 * L * (R * (2 + R)) =
        L * (25 + 32 * R + 10 * R ^ 2) := by ring
    have hpoly : 25 + 32 * R + 10 * R ^ 2 ≤ 27 * R ^ 2 := by nlinarith
    have hmul : L * (25 + 32 * R + 10 * R ^ 2) ≤ L * (27 * R ^ 2) :=
      Nat.mul_le_mul_left L hpoly
    linarith [show L * (27 * R ^ 2) = 27 * L * R ^ 2 by ring]
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by norm_num) hexp))

/-- **Theorem 8 (Grid Polygon `Ω(√(n / log n))` Lower Bound, FRT12 Theorem 8, `0`-BB & `0`-MT):**
For every `n ≥ 3`, there exists a strictly increasing `n`-subset `xs : Fin n → ℕ` of `{1, ..., 2n}`
whose convex parabola `n`-gon `P = parabolaPolytopeRep hn hmono` (all vertices in
`{1, ..., 2n} × {1, ..., 4n^2}`) satisfies:
1. `n ≤ 27 * (Nat.log 2 n + 1) * (xc P) ^ 2`, and
2. `(1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (xc P : ℝ)`. -/
theorem frt12_thm8_grid_polygon_xc_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ (xs : Fin n → ℕ) (hmono : StrictMono xs),
      (∀ j : Fin n, 1 ≤ xs j ∧ xs j ≤ 2 * n) ∧
      let P := parabolaPolytopeRep hn hmono
      n ≤ 27 * (Nat.log 2 n + 1) * (xc P) ^ 2 ∧
      (1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (xc P : ℝ) := by
  classical
  -- Enumerate all `n`-element subsets of `{1, ..., 2n}` (`powersetCard n (Icc 1 (2 * n))`).
  let Dom : Finset (Finset ℕ) := (Finset.Icc 1 (2 * n)).powersetCard n
  have hDom_card : Dom.card = Nat.choose (2 * n) n := by
    simp [Dom, Finset.card_powersetCard]
  have hDom_ne : Dom.Nonempty := by
    refine ⟨Finset.Icc 1 n, Finset.mem_powersetCard.mpr ⟨?_, by simp⟩⟩
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  -- Associate to each `S ∈ Dom` its sorted parabola polygon `polyOf S`.
  let xsOf (S : Dom) : Fin n → ℕ :=
    fun j => S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j
  have hmonoOf : ∀ S : Dom, StrictMono (xsOf S) := fun S =>
    (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).strictMono
  have hbdOf : ∀ S : Dom, ∀ j : Fin n, 1 ≤ xsOf S j ∧ xsOf S j ≤ 2 * n := fun S j => by
    have hmem : xsOf S j ∈ S.1 := Finset.orderEmbOfFin_mem S.1 _ j
    have hsub := (Finset.mem_powersetCard.mp S.2).1 hmem
    exact Finset.mem_Icc.mp hsub
  have hrangeOf : ∀ S : Dom, Set.range (xsOf S) = (S.1 : Set ℕ) := fun S =>
    Finset.range_orderEmbOfFin S.1 (Finset.mem_powersetCard.mp S.2).2
  let polyOf (S : Dom) : PolytopeRep 2 n 0 n := parabolaPolytopeRep hn (hmonoOf S)
  -- Maximize `xc (polyOf S)` over `S ∈ Dom`.
  have huniv_ne : (Finset.univ : Finset Dom).Nonempty := by
    rcases hDom_ne with ⟨S0, hS0⟩; exact ⟨⟨S0, hS0⟩, Finset.mem_univ _⟩
  obtain ⟨SStar, _, hRmax⟩ := Finset.exists_max_image (Finset.univ : Finset Dom)
    (fun S : Dom => xc (polyOf S)) huniv_ne
  let R : ℕ := xc (polyOf SStar)
  -- Bounds `3 ≤ R ≤ n` and `1 ≤ xc (polyOf S) ≤ R` for every `S : Dom`.
  have hxc_ge3 : ∀ S : Dom, 3 ≤ xc (polyOf S) := by
    intro S
    have hcc := parabolaPolyArray_cyclicConvex hn (hmonoOf S)
    have hlog := frt12_sec1_polygon_xc_ge_log_faces (parabolaPolyArray (xsOf S))
      (by simp [hn]) hcc.1.1 (Or.inr rfl) hcc.2
    have hset_eq := parabolaPolytopeRep_set_eq_cyclic hn (hmonoOf S)
    have hxc_eq : xc (polyOf S) =
        xc (cyclicConvexToPolytopeRep (parabolaPolyArray (xsOf S)) (by simp [hn])
          hcc.1.1 (Or.inr rfl) hcc.2) := by
      unfold xc
      congr 1; funext k; rw [hset_eq]
    have hpow : 2 * n + 2 ≤ 2 ^ xc (polyOf S) := by
      have h := hlog.2.1
      rw [← hxc_eq] at h
      rwa [parabolaPolyArray_size] at h
    by_contra hlt
    have hle2 : xc (polyOf S) ≤ 2 := by omega
    have : 2 ^ xc (polyOf S) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle2
    omega
  have hxc_le_n : ∀ S : Dom, xc (polyOf S) ≤ n := by
    intro S
    have h1 := frt12_thm1_yannakakis (polyOf S)
    have h2 : nonnegRank (slackMatrix (polyOf S)) (slackMatrix_nonneg (polyOf S)) ≤ n :=
      nonnegRank_le (slackMatrix_nonneg (polyOf S)) (hasNonnegRankLe_cols (slackMatrix_nonneg _))
    omega
  have hR3 : 3 ≤ R := hxc_ge3 SStar
  have hRn : R ≤ n := hxc_le_n SStar
  -- Apply Lemma 5 at `Δ = 4 * n ^ 2` to every `S : Dom` to construct an injection into `Thm8CodeSpace`.
  let Δ : ℕ := 4 * n ^ 2
  have hΔ1 : 1 ≤ Δ := by dsimp only [Δ]; nlinarith
  have hcodeOf : ∀ S : Dom,
      ∃ code : RoundedExtensionCode 2 (xc (polyOf S)) Δ,
        polytopeLatticeSet (polyOf S) = roundedLatticeSet code := by
    intro S
    have hsharp := parabolaPolytopeRep_sharp_bounds hn (hmonoOf S) (hbdOf S)
    have hS_sq : ∀ i j, slackMatrix (polyOf S) i j ≤ (Δ : ℝ) ^ 2 := fun i j => by
      have h1 := hsharp.2.2 i j
      have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      have hle : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
      exact h1.trans hle
    exact frt12_lemma5_rounding (by have := hxc_ge3 S; omega) hΔ1 (polyOf S)
      (parabolaAInt hn (xsOf S)) (parabolaBInt hn (xsOf S))
      (fun _ _ => rfl) (fun _ => rfl) hsharp.1 hsharp.2.1 hS_sq (xc_spec (polyOf S))
  choose codeOf hcodeEq using hcodeOf
  -- Pack `(xc (polyOf S), codeOf S)` into `Thm8CodeSpace n R` via zero-padding.
  let encodeInt (z : ℤ) (hz : |z| ≤ (Δ : ℤ)) : Fin (8 * n ^ 2 + 1) :=
    ⟨(z + (Δ : ℤ)).toNat, by
      have h1 : -(Δ : ℤ) ≤ z ∧ z ≤ (Δ : ℤ) := abs_le.mp hz
      dsimp only [Δ] at h1 ⊢
      omega⟩
  have hencodeInt_inj : ∀ {z₁ z₂ : ℤ} (h1 : |z₁| ≤ (Δ : ℤ)) (h2 : |z₂| ≤ (Δ : ℤ)),
      encodeInt z₁ h1 = encodeInt z₂ h2 → z₁ = z₂ := by
    intro z₁ z₂ h1 h2 heq
    have hv := congrArg Fin.val heq
    dsimp only [encodeInt] at hv
    have hb1 := abs_le.mp h1
    have hb2 := abs_le.mp h2
    omega
  let Φ : Dom → Thm8CodeSpace n R := fun S =>
    let r := xc (polyOf S)
    have hr1 : 1 ≤ r := by have := hxc_ge3 S; omega
    have hrR : r ≤ R := hRmax S (Finset.mem_univ S)
    let rFin : Fin R := ⟨r - 1, by omega⟩
    let c := codeOf S
    let A_pad : Fin (2 + R) → Fin 2 → Fin (8 * n ^ 2 + 1) := fun p col =>
      if hp : p.val < 2 + r then
        encodeInt (c.A_bar ⟨p.val, hp⟩ col) (c.A_bound ⟨p.val, hp⟩ col)
      else ⟨0, by omega⟩
    let b_pad : Fin (2 + R) → Fin (8 * n ^ 2 + 1) := fun p =>
      if hp : p.val < 2 + r then
        encodeInt (c.b_bar ⟨p.val, hp⟩) (c.b_bound ⟨p.val, hp⟩)
      else ⟨0, by omega⟩
    let T_pad : Fin (2 + R) → Fin R → Fin (4 * R * (2 + R) * (4 * n ^ 2) ^ 2 + 1) := fun p l =>
      if hpl : p.val < 2 + r ∧ l.val < r then
        ⟨c.T_int ⟨p.val, hpl.1⟩ ⟨l.val, hpl.2⟩, by
          have hb := c.T_bound ⟨p.val, hpl.1⟩ ⟨l.val, hpl.2⟩
          have hmono_bd : 4 * r * (2 + r) * Δ ^ 2 ≤ 4 * R * (2 + R) * (4 * n ^ 2) ^ 2 := by
            have h1 : r * (2 + r) ≤ R * (2 + R) := Nat.mul_le_mul hrR (by omega)
            have h2 : 4 * r * (2 + r) ≤ 4 * R * (2 + R) := by nlinarith
            exact Nat.mul_le_mul_right _ h2
          exact Nat.lt_succ_of_le (hb.trans hmono_bd)⟩
      else ⟨0, by omega⟩
    (rFin, A_pad, b_pad, T_pad)
  have hΦ_inj : Function.Injective Φ := by
    intro S₁ S₂ heq
    have h1 := congrArg Prod.fst heq
    have hr_eq : xc (polyOf S₁) = xc (polyOf S₂) := by
      have hv := congrArg Fin.val h1
      dsimp only [Φ] at hv
      have h1' := hxc_ge3 S₁
      have h2' := hxc_ge3 S₂
      omega
    have h2 := congrArg (fun t => t.2.1) heq
    have h3 := congrArg (fun t => t.2.2.1) heq
    have h4 := congrArg (fun t => t.2.2.2) heq
    -- Reconstruct `roundedLatticeSet (codeOf S₁) = roundedLatticeSet (codeOf S₂)`.
    have hset_eq : polytopeLatticeSet (polyOf S₁) = polytopeLatticeSet (polyOf S₂) := by
      rw [hcodeEq S₁, hcodeEq S₂]
      let r₁ := xc (polyOf S₁)
      let r₂ := xc (polyOf S₂)
      have hr1R : r₁ ≤ R := hRmax S₁ (Finset.mem_univ S₁)
      have hA_eq : ∀ (p : Fin (2 + r₁)) (col : Fin 2),
          (codeOf S₁).A_bar p col = (codeOf S₂).A_bar ⟨p.val, by omega⟩ col := by
        intro p col
        have hpR : p.val < 2 + R := by omega
        have h := congrFun (congrFun h2 ⟨p.val, hpR⟩) col
        dsimp only [Φ] at h
        have hp1 : p.val < 2 + xc (polyOf S₁) := p.isLt
        have hp2 : p.val < 2 + xc (polyOf S₂) := by omega
        simp only [hp1, hp2, ↓reduceDIte] at h
        exact hencodeInt_inj ((codeOf S₁).A_bound _ _) ((codeOf S₂).A_bound _ _) h
      have hb_eq : ∀ (p : Fin (2 + r₁)),
          (codeOf S₁).b_bar p = (codeOf S₂).b_bar ⟨p.val, by omega⟩ := by
        intro p
        have hpR : p.val < 2 + R := by omega
        have h := congrFun h3 ⟨p.val, hpR⟩
        dsimp only [Φ] at h
        have hp1 : p.val < 2 + xc (polyOf S₁) := p.isLt
        have hp2 : p.val < 2 + xc (polyOf S₂) := by omega
        simp only [hp1, hp2, ↓reduceDIte] at h
        exact hencodeInt_inj ((codeOf S₁).b_bound _) ((codeOf S₂).b_bound _) h
      have hT_eq : ∀ (p : Fin (2 + r₁)) (l : Fin r₁),
          (codeOf S₁).T_int p l = (codeOf S₂).T_int ⟨p.val, by omega⟩ ⟨l.val, by omega⟩ := by
        intro p l
        have hpR : p.val < 2 + R := by omega
        have hlR : l.val < R := by omega
        have h := congrArg Fin.val (congrFun (congrFun h4 ⟨p.val, hpR⟩) ⟨l.val, hlR⟩)
        dsimp only [Φ] at h
        have hpl1 : p.val < 2 + xc (polyOf S₁) ∧ l.val < xc (polyOf S₁) := ⟨p.isLt, l.isLt⟩
        have hpl2 : p.val < 2 + xc (polyOf S₂) ∧ l.val < xc (polyOf S₂) := ⟨by omega, by omega⟩
        simp only [hpl1, hpl2] at h
        exact h
      have hdenom :
          (4 * (xc (polyOf S₂) : ℝ) * ((2 + xc (polyOf S₂) : ℕ) : ℝ) * (Δ : ℝ)) =
          (4 * (xc (polyOf S₁) : ℝ) * ((2 + xc (polyOf S₁) : ℕ) : ℝ) * (Δ : ℝ)) := by
        rw [hr_eq]
      have hrhs :
          (1 : ℝ) / (4 * ((2 + xc (polyOf S₂) : ℕ) : ℝ)) =
          1 / (4 * ((2 + xc (polyOf S₁) : ℕ) : ℝ)) := by
        rw [hr_eq]
      ext x
      simp only [roundedLatticeSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy_bd, hy_ok⟩
        refine ⟨fun l => y ⟨l.val, by omega⟩, fun l => hy_bd ⟨l.val, by omega⟩, fun p => ?_⟩
        have hok := hy_ok ⟨p.val, by omega⟩
        have hAs : (∑ c : Fin 2, ((codeOf S₂).A_bar p c : ℝ) * (x c : ℝ)) =
            ∑ c : Fin 2, ((codeOf S₁).A_bar ⟨p.val, by omega⟩ c : ℝ) * (x c : ℝ) :=
          Finset.sum_congr rfl fun c _ => by rw [hA_eq ⟨p.val, by omega⟩ c]
        have hbs : ((codeOf S₂).b_bar p : ℝ) = ((codeOf S₁).b_bar ⟨p.val, by omega⟩ : ℝ) := by
          rw [hb_eq ⟨p.val, by omega⟩]
        have hTs :
            (∑ l : Fin (xc (polyOf S₂)),
              (((codeOf S₂).T_int p l : ℝ) /
                (4 * (xc (polyOf S₂) : ℝ) * ((2 + xc (polyOf S₂) : ℕ) : ℝ) * (Δ : ℝ))) *
              y ⟨l.val, by omega⟩) =
            ∑ l : Fin (xc (polyOf S₁)),
              (((codeOf S₁).T_int ⟨p.val, by omega⟩ l : ℝ) /
                (4 * (xc (polyOf S₁) : ℝ) * ((2 + xc (polyOf S₁) : ℕ) : ℝ) * (Δ : ℝ))) * y l := by
          refine Finset.sum_bij (fun l _ => (⟨l.val, by omega⟩ : Fin (xc (polyOf S₁))))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l _ => ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun l _ => ?_
          have hTe := hT_eq ⟨p.val, by omega⟩ ⟨l.val, by omega⟩
          have hpf : (⟨(⟨p.val, by omega⟩ : Fin (2 + r₁)).val, by omega⟩ :
              Fin (2 + xc (polyOf S₂))) = p := Fin.ext rfl
          have hlf : (⟨(⟨l.val, by omega⟩ : Fin r₁).val, by omega⟩ :
              Fin (xc (polyOf S₂))) = l := Fin.ext rfl
          rw [hpf, hlf] at hTe
          rw [← hTe, hdenom]
        rw [hAs, hbs, hTs, hrhs]
        exact hok
      · rintro ⟨y, hy_bd, hy_ok⟩
        refine ⟨fun l => y ⟨l.val, by omega⟩, fun l => hy_bd ⟨l.val, by omega⟩, fun p => ?_⟩
        have hok := hy_ok ⟨p.val, by omega⟩
        have hAs : (∑ c : Fin 2, ((codeOf S₁).A_bar p c : ℝ) * (x c : ℝ)) =
            ∑ c : Fin 2, ((codeOf S₂).A_bar ⟨p.val, by omega⟩ c : ℝ) * (x c : ℝ) :=
          Finset.sum_congr rfl fun c _ => by rw [hA_eq p c]
        have hbs : ((codeOf S₁).b_bar p : ℝ) = ((codeOf S₂).b_bar ⟨p.val, by omega⟩ : ℝ) := by
          rw [hb_eq p]
        have hTs :
            (∑ l : Fin (xc (polyOf S₁)),
              (((codeOf S₁).T_int p l : ℝ) /
                (4 * (xc (polyOf S₁) : ℝ) * ((2 + xc (polyOf S₁) : ℕ) : ℝ) * (Δ : ℝ))) *
              y ⟨l.val, by omega⟩) =
            ∑ l : Fin (xc (polyOf S₂)),
              (((codeOf S₂).T_int ⟨p.val, by omega⟩ l : ℝ) /
                (4 * (xc (polyOf S₂) : ℝ) * ((2 + xc (polyOf S₂) : ℕ) : ℝ) * (Δ : ℝ))) * y l := by
          refine Finset.sum_bij (fun l _ => (⟨l.val, by omega⟩ : Fin (xc (polyOf S₂))))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l _ => ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun l _ => ?_
          rw [hT_eq p l, hdenom]
        rw [hAs, hbs, hTs, ← hrhs]
        exact hok
    -- Recover `S₁ = S₂` by intersecting with the parabola locus `{(z, z^2)}`.
    apply Subtype.ext
    ext z
    have hz1 := parabolaPolytopeRep_recover_subset hn (hmonoOf S₁) z
    have hz2 := parabolaPolytopeRep_recover_subset hn (hmonoOf S₂) z
    have hmem1 : z ∈ S₁.1 ↔ z ∈ Set.range (xsOf S₁) := by rw [hrangeOf S₁]; rfl
    have hmem2 : z ∈ S₂.1 ↔ z ∈ Set.range (xsOf S₂) := by rw [hrangeOf S₂]; rfl
    rw [hmem1, hmem2, ← hz1, ← hz2, hset_eq]
  -- Counting chain: `2^n ≤ choose (2n) n = #Dom ≤ #Thm8CodeSpace ≤ 2^(27 * (Nat.log 2 n + 1) * R^2)`.
  have hpow_le : 2 ^ n ≤ 2 ^ (27 * (Nat.log 2 n + 1) * R ^ 2) := by
    calc 2 ^ n ≤ Nat.choose (2 * n) n := two_pow_le_central_binom n
      _ = Dom.card := hDom_card.symm
      _ = Fintype.card Dom := (Fintype.card_coe Dom).symm
      _ ≤ Fintype.card (Thm8CodeSpace n R) := Fintype.card_le_of_injective Φ hΦ_inj
      _ ≤ 2 ^ (27 * (Nat.log 2 n + 1) * R ^ 2) := card_thm8CodeSpace_le hn hR3 hRn
  have hnat_bd : n ≤ 27 * (Nat.log 2 n + 1) * R ^ 2 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  -- Convert to the real lower bound `(1 / 9) * √(n / log n) ≤ R`.
  have hreal_bd : (1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (R : ℝ) := by
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
    have h1 : (n : ℝ) ≤ 27 * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (R : ℝ) ^ 2 := by
      exact_mod_cast hnat_bd
    have h2 : 27 * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (R : ℝ) ^ 2 ≤
        81 * Real.log (n : ℝ) * (R : ℝ) ^ 2 := by
      have hl := nat_log_add_one_le_three_real_log hn
      have hR2 : 0 ≤ (R : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : (n : ℝ) / Real.log (n : ℝ) ≤ (9 * (R : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hlog_pos]
      nlinarith
    have hsqrt : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ 9 * (R : ℝ) := by
      calc Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
          ≤ Real.sqrt ((9 * (R : ℝ)) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = 9 * (R : ℝ) := Real.sqrt_sq (by positivity)
    linarith
  exact ⟨xsOf SStar, hmonoOf SStar, hbdOf SStar, hnat_bd, hreal_bd⟩

end PNP.FRT12GridPolygonRoundingTheorem
