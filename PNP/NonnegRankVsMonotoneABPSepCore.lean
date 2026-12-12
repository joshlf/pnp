/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MonotoneAlgebraicCore
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.NonnegRankWeakRankMeasuresCore
import PNP.RankTwoMonotoneABPTightnessCore

/-!
# Monotone vs. Nonnegative-Rank ABP Separation (`§3.2`) & Commutative Support Bounds (`§4.1–4.2`)

Formalizes Sections 3.2, 4.1, and 4.2 (up to Proposition 9) of Fournier, Malod, Szusterman, and
Tavenas (*Nonnegative rank measures and monotone algebraic branching programs*, ECCC `TR19-100`):

1. **Monotone vs. Nonnegative-Rank Separation (`§3.2`, `Lemma 3`, `Theorem 6`, `Corollary 1`):**
   Explicit `4 × 2 × 4` degree-`3` polynomial `hPoly F` (`rank = rkw = rk+ = [1, 3, 3, 1]`, sum `8`,
   monotone `NCABP` size `9`), `4`-variable collapse `pPoly F` (`Theorem 6`), `4n`-variable degree-`3m`
   amplification `qPoly F m n` (`8mn - n + 2` monotone vs. `7mn - n + 2`, `Corollary 1`), and
   `[TR19-100-E3]` weakly monotone size-`8`/`7mn - n + 2` witnesses refuting TR19-100's weakly
   monotone impossibility claims.
2. **Commutative Projections (`§4.1`, `Prop 7`, `Thm 7`, `Cor 2`, `[TR19-100-E4]`):**
   Defines `CommMonomial`, `ValidDecompMatrixSet P ℓ`, `supportMatrix P a b`, and
   `abelianizedNisanMat Q d ℓ`, proves `Proposition 7` (with `[TR19-100-E4]` `(x₀x₁ - x₁x₀)²`
   refuting the non-nonnegative converse), `Theorem 7`, and `Corollary 2`.
3. **Galvin Bridge (`§4.2`, `Proposition 9`):** Defines `elemSymmPoly` and `disjointnessMat` and
   bridges `Corollary 2` rectangle covers of `e_{n,k}` to exact-intersection Galvin families.
-/

namespace PNP.NonnegRankVsMonotoneABPSepCore

open scoped BigOperators
open Matrix
open PNP.MonotoneAlgebraicCore (Monomial)
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)
open PNP.ConicalJuntaAndNonnegRankCore (HasNonnegRank nonnegRank nonnegRank_spec
  nonnegRank_le_of_hasNonnegRank matrix_rank_le_nonnegRank)
open PNP.NonnegRankWeakRankMeasuresCore
open PNP.RankTwoMonotoneABPTightnessCore

/-! ## Section 1: `Lemma 3` (`4 × 2 × 4` Ordered Polynomial `H`) & `[TR19-100-E3]` -/

/-- Left block variable `x_i` (`i : Fin 4`) inside `Fin 10`. -/
def xVar (i : Fin 4) : Fin 10 := ⟨i.val, by omega⟩

/-- Middle block variable `y_j` (`j : Fin 2`) inside `Fin 10`. -/
def yVar (j : Fin 2) : Fin 10 := ⟨4 + j.val, by omega⟩

/-- Right block variable `z_k` (`k : Fin 4`) inside `Fin 10`. -/
def zVar (k : Fin 4) : Fin 10 := ⟨6 + k.val, by omega⟩

/-- Inverse decoder for `xVar`. -/
def decodeX (a : Fin 10) : Option (Fin 4) :=
  if ha : a.val < 4 then some ⟨a.val, ha⟩ else none

/-- Inverse decoder for `yVar`. -/
def decodeY (b : Fin 10) : Option (Fin 2) :=
  if hb : 4 ≤ b.val ∧ b.val < 6 then some ⟨b.val - 4, by omega⟩ else none

/-- Inverse decoder for `zVar`. -/
def decodeZ (c : Fin 10) : Option (Fin 4) :=
  if hc : 6 ≤ c.val then some ⟨c.val - 6, by have := c.isLt; omega⟩ else none

@[simp] private theorem decodeX_xVar (i : Fin 4) : decodeX (xVar i) = some i := by
  simp [decodeX, xVar, i.isLt]

@[simp] private theorem decodeY_yVar (j : Fin 2) : decodeY (yVar j) = some j := by
  have hj : 4 ≤ 4 + j.val ∧ 4 + j.val < 6 := by have := j.isLt; omega
  simp [decodeY, yVar, hj]

@[simp] private theorem decodeZ_zVar (k : Fin 4) : decodeZ (zVar k) = some k := by
  simp [decodeZ, zVar]

private theorem xVar_eq_decodeX {a : Fin 10} {i : Fin 4} : decodeX a = some i ↔ a = xVar i := by
  refine ⟨fun h => ?_, fun h => by subst h; exact decodeX_xVar i⟩
  by_cases ha : a.val < 4
  · simp only [decodeX] at h; rw [dite_eq_left_of_eq_true (eq_true ha)] at h
    injection h with h''; exact Fin.ext (by have hv := congrArg Fin.val h''; dsimp [xVar] at *; exact hv)
  · simp [decodeX, ha] at h

private theorem yVar_eq_decodeY {b : Fin 10} {j : Fin 2} : decodeY b = some j ↔ b = yVar j := by
  refine ⟨fun h => ?_, fun h => by subst h; exact decodeY_yVar j⟩
  by_cases hb : 4 ≤ b.val ∧ b.val < 6
  · simp only [decodeY] at h; rw [dite_eq_left_of_eq_true (eq_true hb)] at h
    injection h with h''; exact Fin.ext (by have hv := congrArg Fin.val h''; dsimp [yVar] at *; omega)
  · simp [decodeY, hb] at h

private theorem zVar_eq_decodeZ {c : Fin 10} {k : Fin 4} : decodeZ c = some k ↔ c = zVar k := by
  refine ⟨fun h => ?_, fun h => by subst h; exact decodeZ_zVar k⟩
  by_cases hc : 6 ≤ c.val
  · simp only [decodeZ, hc, ↓reduceDIte, Option.some.injEq] at h
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [zVar] at *; omega)
  · simp [decodeZ, hc] at h

/-- Column `A = [1, 0, 0, 1]ᵀ` of `cohenRothblumR`. -/
def vecA (F : Type) [Zero F] [One F] : Fin 4 → F := ![1, 0, 0, 1]

/-- Column `B = [0, 1, 1, 0]ᵀ` of `cohenRothblumR`. -/
def vecB (F : Type) [Zero F] [One F] : Fin 4 → F := ![0, 1, 1, 0]

/-- Column `C = [1, 0, 1, 0]ᵀ` of `cohenRothblumR`. -/
def vecC (F : Type) [Zero F] [One F] : Fin 4 → F := ![1, 0, 1, 0]

/-- Column `D = [0, 1, 0, 1]ᵀ` of `cohenRothblumR`. -/
def vecD (F : Type) [Zero F] [One F] : Fin 4 → F := ![0, 1, 0, 1]

/-- Ordered `4 × 2 × 4` coefficient tensor `hMat F i j k` matching `M` and `N` in `Lemma 3` of TR19-100. -/
def hMat (F : Type) [Field F] (i : Fin 4) (j : Fin 2) (k : Fin 4) : F :=
  if j.val = 0 then
    if k.val = 0 then vecA F i
    else if k.val = 1 then vecB F i
    else if k.val = 2 then (vecA F i + vecC F i) / 2
    else (vecB F i + vecC F i) / 2
  else
    if k.val = 0 ∨ k.val = 1 then vecC F i
    else (vecC F i + vecD F i) / 2

/-- Every entry of `hMat F` is nonnegative over any linearly ordered field `F`. -/
theorem hMat_nonneg (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (i : Fin 4) (j : Fin 2) (k : Fin 4) : 0 ≤ hMat F i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hMat, vecA, vecB, vecC, vecD]

/-- Ordered degree-`3` polynomial `H ∈ F[X, Y, Z]` separating monotone size `9` from `sum rk+ = 8` (`Lemma 3`). -/
noncomputable def hPoly (F : Type) [Field F] : NCPoly F 10 :=
  ∑ i : Fin 4, ∑ j : Fin 2, ∑ k : Fin 4, ncMonomial [xVar i, yVar j, zVar k] (hMat F i j k)

/-- `hPoly F` is homogeneous of degree `3`. -/
theorem hPoly_isHomog (F : Type) [Field F] : IsHomogNCPoly 3 (hPoly F) := by
  refine isHomogNCPoly_sum Finset.univ _ fun i _ =>
    isHomogNCPoly_sum Finset.univ _ fun j _ =>
      isHomogNCPoly_sum Finset.univ _ fun k _ => ?_
  simpa using isHomogNCPoly_ncMonomial [xVar i, yVar j, zVar k] (hMat F i j k)

/-- Exact coefficient formula for `hPoly F` on triples `[a, b, c]`. -/
theorem ncCoeff_hPoly_triple (F : Type) [Field F] (a b c : Fin 10) :
    ncCoeff [a, b, c] (hPoly F) =
      match decodeX a, decodeY b, decodeZ c with
      | some i, some j, some k => hMat F i j k
      | _, _, _ => 0 := by
  simp only [hPoly, ncCoeff_sum, ncCoeff_ncMonomial]
  have hiff : ∀ i j k, ([xVar i, yVar j, zVar k] = [a, b, c]) ↔
      (decodeX a = some i ∧ decodeY b = some j ∧ decodeZ c = some k) := by
    intro i j k
    simp only [List.cons.injEq, and_true, eq_comm (a := xVar i), eq_comm (a := yVar j),
      eq_comm (a := zVar k), ← xVar_eq_decodeX, ← yVar_eq_decodeY, ← zVar_eq_decodeZ]
  have hterm : ∀ i j k, (if [xVar i, yVar j, zVar k] = [a, b, c] then hMat F i j k else 0) =
      if decodeX a = some i then
        if decodeY b = some j then
          if decodeZ c = some k then hMat F i j k else 0
        else 0
      else 0 := by
    intro i j k; by_cases h1 : decodeX a = some i <;> by_cases h2 : decodeY b = some j <;>
      by_cases h3 : decodeZ c = some k <;> simp [(hiff i j k).mpr, mt (hiff i j k).mp, h1, h2, h3]
  simp_rw [hterm]
  cases decodeX a <;> cases decodeY b <;> cases decodeZ c <;> simp

/-- Exact coefficient of `hPoly F` at `[xVar i, yVar j, zVar k]`. -/
@[simp] theorem ncCoeff_hPoly_xyz (F : Type) [Field F] (i : Fin 4) (j : Fin 2) (k : Fin 4) :
    ncCoeff [xVar i, yVar j, zVar k] (hPoly F) = hMat F i j k := by
  rw [ncCoeff_hPoly_triple, decodeX_xVar, decodeY_yVar, decodeZ_zVar]

/-- Every coefficient of `hPoly F` is nonnegative over any linearly ordered field `F`. -/
theorem hPoly_nonneg (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (w : List (Fin 10)) : 0 ≤ ncCoeff w (hPoly F) := by
  by_cases hlen : w.length = 3
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hlen
    rw [ncCoeff_hPoly_triple]
    cases decodeX a <;> cases decodeY b <;> cases decodeZ c <;> simp [hMat_nonneg]
  · have h0 : ncCoeff w (hPoly F) = 0 := by
      by_contra hne; exact hlen (hPoly_isHomog F w hne)
    rw [h0]

/-- `hPoly F` is nonzero over every field `F`. -/
theorem hPoly_ne_zero (F : Type) [Field F] : hPoly F ≠ 0 := by
  intro hz
  have h0 := congrArg (ncCoeff [xVar 0, yVar 0, zVar 0]) hz
  rw [ncCoeff_hPoly_xyz] at h0
  simp [hMat, vecA] at h0

private theorem list_ofFn_1 {α : Type*} (f : Fin 1 → α) : List.ofFn f = [f 0] := by apply List.ext_getElem <;> simp
private theorem list_ofFn_2 {α : Type*} (f : Fin 2 → α) : List.ofFn f = [f 0, f 1] := by
  apply List.ext_getElem <;> simp
private theorem list_ofFn_3 {α : Type*} (f : Fin 3 → α) : List.ofFn f = [f 0, f 1, f 2] := by
  apply List.ext_getElem <;> simp

private theorem rank_submatrix_le {F X Y X' Y' : Type} [Field F] [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    (M : Matrix X Y F) (φ : X' → X) (ψ : Y' → Y) : (M.submatrix φ ψ).rank ≤ M.rank := by
  obtain ⟨u, v, hM⟩ := hasFactorRank_of_rank M
  exact Matrix.rank_le_of_hasFactorRank ⟨fun t x => u t (φ x), fun t y => v t (ψ y), by
    ext x y; simp [hM, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]⟩

private theorem rank_ge_three_of_submatrix {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X Y F) (φ : Fin 3 → X) (ψ : Fin 3 → Y)
    (hdet : (M.submatrix φ ψ).det ≠ 0) : 3 ≤ M.rank := by
  have hr3 : (M.submatrix φ ψ).rank = 3 := by
    simpa only [Fintype.card_fin] using
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact hr3 ▸ rank_submatrix_le M φ ψ

/-- Over any linearly ordered field `F`, all four rank measures of `nisanMat (hPoly F) 3` equal
`[1, 3, 3, 1]` and `minNCABPSize F 3 (hPoly F) = 8`. -/
theorem hPoly_exact_layer_ranks (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (nisanMat (hPoly F) 3 0).rank = 1 ∧
    (nisanMat (hPoly F) 3 1).rank = 3 ∧
    (nisanMat (hPoly F) 3 2).rank = 3 ∧
    (nisanMat (hPoly F) 3 3).rank = 1 ∧
    (∀ k : Fin 4,
      (nisanMat (hPoly F) 3 k.val).rank = weakNonnegRank (nisanMat (hPoly F) 3 k.val) ∧
      weakNonnegRank (nisanMat (hPoly F) 3 k.val) = nonnegRank (nisanMat (hPoly F) 3 k.val)) ∧
    minNCABPSize F 3 (hPoly F) = 8 := by
  have hr0 := nisanMat_rank_zero_eq_one_of_ne_zero (hPoly_isHomog F) (hPoly_ne_zero F)
  have hr3 := nisanMat_rank_deg_eq_one_of_ne_zero (hPoly_isHomog F) (hPoly_ne_zero F)
  have h1_ge : 3 ≤ (nisanMat (hPoly F) 3 1).rank := by
    let φ : Fin 3 → (Fin 1 → Fin 10) := fun r _ => xVar ⟨r.val, by omega⟩
    let ψ : Fin 3 → (Fin 2 → Fin 10) := ![ ![yVar 0, zVar 0], ![yVar 0, zVar 1], ![yVar 1, zVar 0] ]
    refine rank_ge_three_of_submatrix _ φ ψ ?_
    have hsub : (nisanMat (hPoly F) 3 1).submatrix φ ψ = !![1, 0, 1; 0, 1, 0; 0, 1, 1] := by
      ext r c; rw [Matrix.submatrix_apply, nisanMat, list_ofFn_1, list_ofFn_2]
      fin_cases r <;> fin_cases c <;>
        simp [φ, ψ, ncCoeff_hPoly_triple, hMat, vecA, vecB, vecC, decodeX_xVar, decodeY_yVar, decodeZ_zVar]
    rw [hsub, Matrix.det_fin_three]; norm_num
  have h1_nn : nonnegRank (nisanMat (hPoly F) 3 1) ≤ 3 := by
    let u : Fin 3 → (Fin 1 → Fin 10) → F := fun t x =>
      match decodeX (x 0) with
      | some i => if t.val = 0 then vecA F i else if t.val = 1 then vecB F i else vecC F i | none => 0
    let v : Fin 3 → (Fin 2 → Fin 10) → F := fun t y =>
      match decodeY (y 0), decodeZ (y 1) with
      | some j, some k =>
          if j.val = 0 then
            if k.val = 0 then (if t.val = 0 then 1 else 0)
            else if k.val = 1 then (if t.val = 1 then 1 else 0)
            else if k.val = 2 then (if t.val = 0 ∨ t.val = 2 then (1 / 2 : F) else 0)
            else (if t.val = 1 ∨ t.val = 2 then (1 / 2 : F) else 0)
          else if k.val = 0 ∨ k.val = 1 then (if t.val = 2 then 1 else 0)
          else (if t.val = 0 ∨ t.val = 1 then (1 / 2 : F) else 0)
      | _, _ => 0
    refine nonnegRank_le_of_hasNonnegRank ⟨u, v, fun t x => ?_, fun t y => ?_, funext fun x => funext fun y => ?_⟩
    · dsimp only [u]; cases decodeX (x 0) with
      | none => exact le_rfl | some i => split_ifs <;> fin_cases i <;> simp [vecA, vecB, vecC]
    · dsimp only [v]; cases decodeY (y 0) with
      | none => exact le_rfl | some j => cases decodeZ (y 1) with
        | none => exact le_rfl | some k => fin_cases j <;> fin_cases k <;> dsimp only <;> split_ifs <;> norm_num
    · simp only [nisanMat, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [show List.ofFn x ++ List.ofFn y = [x 0, y 0, y 1] from by rw [list_ofFn_1 x, list_ofFn_2 y]; rfl,
        ncCoeff_hPoly_triple]; dsimp only [u, v]
      cases hx : decodeX (x 0) <;> [simp; cases hy : decodeY (y 0) <;> [simp; cases hz : decodeZ (y 1)]]
      · simp
      · rename_i i j k
        have hd : vecC F i + vecD F i = vecA F i + vecB F i := by fin_cases i <;> simp [vecA, vecB, vecC, vecD]
        fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, hMat, hd] <;> ring
  have h2_ge : 3 ≤ (nisanMat (hPoly F) 3 2).rank := by
    let φ : Fin 3 → (Fin 2 → Fin 10) := ![ ![xVar 0, yVar 0], ![xVar 1, yVar 0], ![xVar 3, yVar 1] ]
    let ψ : Fin 3 → (Fin 1 → Fin 10) := fun c _ => zVar ⟨c.val, by omega⟩
    refine rank_ge_three_of_submatrix _ φ ψ ?_
    have hsub : (nisanMat (hPoly F) 3 2).submatrix φ ψ = !![1, 0, 1; 0, 1, 0; 0, 0, (1 / 2 : F)] := by
      ext r c; rw [Matrix.submatrix_apply, nisanMat, list_ofFn_2, list_ofFn_1]
      fin_cases r <;> fin_cases c <;> simp [φ, ψ, ncCoeff_hPoly_xyz, hMat, vecA, vecB, vecC, vecD]
    rw [hsub, Matrix.det_fin_three]; norm_num
  have h2_nn : nonnegRank (nisanMat (hPoly F) 3 2) ≤ 3 := by
    let u : Fin 3 → (Fin 2 → Fin 10) → F := fun t x =>
      match decodeX (x 0), decodeY (x 1) with
      | some i, some j =>
          if t.val = 0 then (if j.val = 0 then vecA F i else vecC F i)
          else if t.val = 1 then (if j.val = 0 then vecB F i else vecC F i)
          else (if j.val = 0 then vecC F i else vecD F i)
      | _, _ => 0
    let v : Fin 3 → (Fin 1 → Fin 10) → F := fun t y =>
      match decodeZ (y 0) with
      | some k =>
          if k.val = 0 then (if t.val = 0 then 1 else 0) else if k.val = 1 then (if t.val = 1 then 1 else 0)
          else if k.val = 2 then (if t.val = 0 ∨ t.val = 2 then (1 / 2 : F) else 0)
          else (if t.val = 1 ∨ t.val = 2 then (1 / 2 : F) else 0)
      | none => 0
    refine nonnegRank_le_of_hasNonnegRank ⟨u, v, fun t x => ?_, fun t y => ?_, funext fun x => funext fun y => ?_⟩
    · dsimp only [u]; cases decodeX (x 0) with
      | none => exact le_rfl | some i => cases decodeY (x 1) with
        | none => exact le_rfl
        | some j => fin_cases i <;> fin_cases j <;> dsimp only <;> split_ifs <;> simp [vecA, vecB, vecC, vecD]
    · dsimp only [v]; cases decodeZ (y 0) with
      | none => exact le_rfl | some k => fin_cases k <;> dsimp only <;> split_ifs <;> norm_num
    · simp only [nisanMat, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [show List.ofFn x ++ List.ofFn y = [x 0, x 1, y 0] from by rw [list_ofFn_2 x, list_ofFn_1 y]; rfl,
        ncCoeff_hPoly_triple]; dsimp only [u, v]
      cases hx : decodeX (x 0) <;> [simp; cases hy : decodeY (x 1) <;> [simp; cases hz : decodeZ (y 0)]]
      · simp
      · rename_i i j k; fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, hMat] <;> ring
  have h1_eq : (nisanMat (hPoly F) 3 1).rank = 3 :=
    have := (matrix_rank_le_nonnegRank (nisanMat (hPoly F) 3 1) (fun _ _ => hPoly_nonneg F _)).trans h1_nn; by omega
  have h2_eq : (nisanMat (hPoly F) 3 2).rank = 3 :=
    have := (matrix_rank_le_nonnegRank (nisanMat (hPoly F) 3 2) (fun _ _ => hPoly_nonneg F _)).trans h2_nn; by omega
  have hall : ∀ k : Fin 4, (nisanMat (hPoly F) 3 k.val).rank = weakNonnegRank (nisanMat (hPoly F) 3 k.val) ∧
      weakNonnegRank (nisanMat (hPoly F) 3 k.val) = nonnegRank (nisanMat (hPoly F) 3 k.val) := fun k => by
    have hrw := matrix_rank_le_weakNonnegRank (nisanMat (hPoly F) 3 k.val)
    have hwn := prop2_weakNonnegRank_le_nonnegRank (nisanMat (hPoly F) 3 k.val) (fun _ _ => hPoly_nonneg F _)
    fin_cases k
    · have h0 := nonnegRank_eq_rank_of_rank_le_two (nisanMat (hPoly F) 3 0) (fun _ _ => hPoly_nonneg F _) (by omega)
      dsimp only at hrw hwn ⊢; omega
    · dsimp only at hrw hwn ⊢; omega
    · dsimp only at hrw hwn ⊢; omega
    · have h3 := nonnegRank_eq_rank_of_rank_le_two (nisanMat (hPoly F) 3 3) (fun _ _ => hPoly_nonneg F _) (by omega)
      dsimp only at hrw hwn ⊢; omega
  have hmin : minNCABPSize F 3 (hPoly F) = 8 := by
    rw [minNCABPSize_eq_sum_ranks F (hPoly_isHomog F), Fin.sum_univ_four]
    change (nisanMat (hPoly F) 3 0).rank + (nisanMat (hPoly F) 3 1).rank +
      (nisanMat (hPoly F) 3 2).rank + (nisanMat (hPoly F) 3 3).rank = 8
    rw [hr0, h1_eq, hr3, h2_eq]
  exact ⟨hr0, h1_eq, h2_eq, hr3, hall, hmin⟩

-- Sum over `Fin m` via `Fin.cast` equals sum over `Fin n`.
private theorem sum_fin_cast_eq {M : Type*} [AddCommMonoid M] {m n : Nat} (h : m = n) (f : Fin n → M) :
    (∑ i : Fin m, f (Fin.cast h i)) = ∑ j : Fin n, f j := by subst h; rfl

-- Swap inner 3 nested sums `[a, b, c, d] -> [a, d, c, b]`.
private theorem sum4_swap {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M]
    (f : A → B → C → D → M) : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (f := fun b c => ∑ d, f a b c d)]
  simp_rw [fun c : C => (Finset.sum_comm : (∑ b : B, ∑ d : D, f a b c d) = _)]
  exact Finset.sum_comm

-- Explicit 4-layer coefficient expansion of any degree-3 `NCABP`.
private theorem ncCoeff_evalPoly_deg3 {F : Type} [Semiring F] {n : Nat} (B : NCABP F n 3) (w : Fin 3 → Fin n) :
    ncCoeff (List.ofFn w) B.evalPoly =
      ∑ s : Fin (B.width ⟨0, by omega⟩), ∑ r : Fin (B.width ⟨1, by omega⟩),
        ∑ p : Fin (B.width ⟨2, by omega⟩), ∑ q : Fin (B.width ⟨3, by omega⟩),
          B.init s * B.edge 0 (by omega) (w 0) s r * B.edge 1 (by omega) (w 1) r p *
            B.edge 2 (by omega) (w 2) p q * B.final q := by
  rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
  have h1 : ∀ (s : Fin (B.width ⟨0, by omega⟩)) (r : Fin (B.width ⟨1, by omega⟩)),
      B.evalPrefix 1 (by omega) (fun j : Fin 1 => (fun j : Fin 2 => w j.castSucc) j.castSucc) s r =
        B.edge 0 (by omega) (w 0) s r := fun s r => by rw [NCABP.evalPrefix, NCABP.evalPrefix, Matrix.one_mul]; rfl
  have h2 : ∀ (s : Fin (B.width ⟨0, by omega⟩)) (p : Fin (B.width ⟨2, by omega⟩)),
      B.evalPrefix 2 (by omega) (fun j : Fin 2 => w j.castSucc) s p =
        ∑ r, B.edge 0 (by omega) (w 0) s r * B.edge 1 (by omega) (w 1) r p := fun s p => by
    rw [NCABP.evalPrefix, Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ => by rw [h1]; rfl
  have h3 : ∀ (s : Fin (B.width ⟨0, by omega⟩)) (q : Fin (B.width ⟨3, by omega⟩)),
      B.evalPrefix 3 (le_refl 3) w s q =
        ∑ p, (∑ r, B.edge 0 (by omega) (w 0) s r * B.edge 1 (by omega) (w 1) r p) *
          B.edge 2 (by omega) (w 2) p q := fun s q => by
    rw [NCABP.evalPrefix, Matrix.mul_apply]; exact Finset.sum_congr rfl fun p _ => by rw [h2]; rfl
  simp only [dotProduct, mulVec, h3, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [sum4_swap]

-- Specialized 4-layer expansion for single-source/single-sink `NCABP F n 3`.
private theorem ncCoeff_evalPoly_deg3_unit {F : Type} [Semiring F] {n : Nat} (B : NCABP F n 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1)
    (hinit : ∀ s, B.init s = 1) (hfin : ∀ q, B.final q = 1) (w : Fin 3 → Fin n) :
    ncCoeff (List.ofFn w) B.evalPoly =
      ∑ p : Fin (B.width ⟨1, by omega⟩), ∑ q : Fin (B.width ⟨2, by omega⟩),
        B.edge 0 (by omega) (w 0) ⟨0, by rw [hw0]; omega⟩ p * B.edge 1 (by omega) (w 1) p q *
          B.edge 2 (by omega) (w 2) q ⟨0, by rw [hw3]; omega⟩ := by
  rw [ncCoeff_evalPoly_deg3, Finset.sum_eq_single ⟨0, by rw [hw0]; omega⟩]
  · simp only [hinit, one_mul]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single ⟨0, by rw [hw3]; omega⟩]; · simp only [hfin, mul_one]
    · intro q' _ hq'; exact absurd (Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq q'.isLt hw3))) hq'
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro s _ hs; exact absurd (Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq s.isLt hw0))) hs
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Explicit monotone `NCABP F 10 3` of width `[1, 4, 3, 1]` (total size `9`) computing `hPoly F`. -/
def hMonABP9 (F : Type) [Field F] : NCABP F 10 3 where
  width k := if k.val = 1 then 4 else if k.val = 2 then 3 else 1
  init := fun _ => 1
  final := fun _ => 1
  edge k hk a :=
    if hk0 : k = 0 then
      fun _ q =>
        match decodeX a with
        | none => 0
        | some i =>
            let t : Fin 4 := Fin.cast (by simp [hk0]) q
            if t.val = 0 then vecA F i / 2
            else if t.val = 1 then vecB F i / 2
            else if t.val = 2 then vecC F i / 2
            else vecD F i / 2
    else if hk1 : k = 1 then
      fun p q =>
        match decodeY a with
        | none => 0
        | some j =>
            let tp : Fin 4 := Fin.cast (by simp [hk1]) p
            let tq : Fin 3 := Fin.cast (by simp [hk1]) q
            if j.val = 0 then
              if (tp.val = 0 ∧ tq.val = 0) ∨ (tp.val = 1 ∧ tq.val = 1) ∨
                  (tp.val = 2 ∧ tq.val = 2) then 1 else 0
            else
              if (tp.val = 2 ∧ (tq.val = 0 ∨ tq.val = 1)) ∨ (tp.val = 3 ∧ tq.val = 2)
              then 1 else 0
    else
      have hk2 : k = 2 := by omega
      fun p _ =>
        match decodeZ a with
        | none => 0
        | some idx =>
            let tp : Fin 3 := Fin.cast (by simp [hk2]) p
            if tp.val = 0 then (if idx.val = 0 then 2 else if idx.val = 2 then 1 else 0)
            else if tp.val = 1 then (if idx.val = 1 then 2 else if idx.val = 3 then 1 else 0)
            else (if idx.val = 2 ∨ idx.val = 3 then 1 else 0)

/-- Total size of `hMonABP9 F` is `9`. -/
theorem hMonABP9_totalSize (F : Type) [Field F] : (hMonABP9 F).totalSize = 9 := by
  simp [NCABP.totalSize, Fin.sum_univ_four, hMonABP9]

/-- `hMonABP9 F` is monotone over every linearly ordered field `F`. -/
theorem hMonABP9_isMonotone (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsMonotoneNCABP (hMonABP9 F) := by
  refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk a p q => ?_⟩
  have hite : ∀ {P : Prop} [Decidable P] {a b : F}, 0 ≤ a → 0 ≤ b → 0 ≤ (if P then a else b) := by
    intro P _ a b ha hb; split_ifs <;> assumption
  dsimp only [hMonABP9]; by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceDIte]; cases decodeX a with
    | none => exact le_rfl
    | some i => dsimp only; refine hite ?_ (hite ?_ (hite ?_ ?_)) <;>
        exact div_nonneg (by fin_cases i <;> simp [vecA, vecB, vecC, vecD]) (by norm_num)
  · simp only [hk0, ↓reduceDIte]; by_cases hk1 : k = 1
    · subst hk1; simp only [↓reduceDIte]; cases decodeY a <;>
        [exact le_rfl; (dsimp only; repeat apply hite <;> norm_num)]
    · simp only [hk1, ↓reduceDIte]; cases decodeZ a <;>
        [exact le_rfl; (dsimp only; repeat apply hite <;> norm_num)]

/-- `hMonABP9 F` computes `hPoly F`. -/
theorem hMonABP9_evalPoly (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (hMonABP9 F).evalPoly = hPoly F := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog _) (hPoly_isHomog F); intro w
  rw [ncCoeff_evalPoly_deg3_unit _ rfl rfl (fun _ => rfl) (fun _ => rfl)]
  have hwL : List.ofFn w = [w 0, w 1, w 2] := by apply List.ext_getElem <;> simp
  rw [hwL, ncCoeff_hPoly_triple]; dsimp only [hMonABP9]; change (∑ p : Fin 4, ∑ q : Fin 3, _) = _
  simp only [↓reduceDIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
  cases decodeX (w 0) with
  | none => simp
  | some i => cases decodeY (w 1) with
    | none => simp
    | some j => cases decodeZ (w 2) with
      | none => simp
      | some k => fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, hMat] <;> ring

/-- **`[TR19-100-E3]` Weakly Monotone Size-`8` `NCABP` (`hWeakMonABP8`):**
Explicit `[1, 3, 3, 1]` `NCABP F 10 3` with `y₁`-transition `[[0, 0, 1], [0, 0, 1], [1, 1, -1]]`
that computes `hPoly F` weakly monotonically in size `8`, refuting TR19-100's weakly monotone
impossibility claims in `Lemma 3`, `Theorem 6`, and `Corollary 1`. -/
def hWeakMonABP8 (F : Type) [Field F] : NCABP F 10 3 where
  width k := if k.val = 1 ∨ k.val = 2 then 3 else 1
  init := fun _ => 1
  final := fun _ => 1
  edge k hk a :=
    if hk0 : k = 0 then
      fun _ q =>
        match decodeX a with
        | none => 0
        | some i =>
            let t : Fin 3 := Fin.cast (by simp [hk0]) q
            if t.val = 0 then vecA F i / 2
            else if t.val = 1 then vecB F i / 2
            else vecC F i / 2
    else if hk1 : k = 1 then
      fun p q =>
        match decodeY a with
        | none => 0
        | some j =>
            let tp : Fin 3 := Fin.cast (by simp [hk1]) p
            let tq : Fin 3 := Fin.cast (by simp [hk1]) q
            if j.val = 0 then (if tp = tq then 1 else 0)
            else !![0, 0, 1; 0, 0, 1; 1, 1, -1] tp tq
    else
      have hk2 : k = 2 := by omega
      fun p _ =>
        match decodeZ a with
        | none => 0
        | some idx =>
            let tp : Fin 3 := Fin.cast (by simp [hk2]) p
            if tp.val = 0 then (if idx.val = 0 then 2 else if idx.val = 2 then 1 else 0)
            else if tp.val = 1 then (if idx.val = 1 then 2 else if idx.val = 3 then 1 else 0)
            else (if idx.val = 2 ∨ idx.val = 3 then 1 else 0)

/-- Total size of `hWeakMonABP8 F` is `8`. -/
theorem hWeakMonABP8_totalSize (F : Type) [Field F] : (hWeakMonABP8 F).totalSize = 8 := by
  simp [NCABP.totalSize, Fin.sum_univ_four, hWeakMonABP8]

/-- `hWeakMonABP8 F` computes `hPoly F`. -/
theorem hWeakMonABP8_evalPoly (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (hWeakMonABP8 F).evalPoly = hPoly F := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog _) (hPoly_isHomog F); intro w
  rw [ncCoeff_evalPoly_deg3_unit _ rfl rfl (fun _ => rfl) (fun _ => rfl)]
  have hwL : List.ofFn w = [w 0, w 1, w 2] := by apply List.ext_getElem <;> simp
  rw [hwL, ncCoeff_hPoly_triple]; dsimp only [hWeakMonABP8]; change (∑ p : Fin 3, ∑ q : Fin 3, _) = _
  simp only [↓reduceDIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
  cases decodeX (w 0) with | none => simp | some i => cases decodeY (w 1) with | none => simp | some j =>
    cases decodeZ (w 2) with
    | none => simp
    | some k =>
        have hd : vecD F i = vecA F i + vecB F i - vecC F i := by fin_cases i <;> simp [vecA, vecB, vecC, vecD]
        fin_cases j
        · fin_cases k <;> simp [Fin.sum_univ_three, hMat] <;> (simp only [div_eq_mul_inv]; ring)
        · fin_cases k <;> simp [Fin.sum_univ_three, hMat] <;> ((try rw [hd]); simp only [div_eq_mul_inv]; ring)

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

/-- `hWeakMonABP8 F` is weakly monotone over every ordered field `F` (`[TR19-100-E3]`). -/
theorem hWeakMonABP8_isWeaklyMonotone (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsWeaklyMonotoneNCABP (hWeakMonABP8 F) := by
  intro q w hpath
  have hwL : List.ofFn w = [w 0, w 1, w 2] := by apply List.ext_getElem <;> simp
  rw [hWeakMonABP8_evalPoly, hwL, ncCoeff_hPoly_triple]
  have hs0 : (hWeakMonABP8 F).edge 0 (by omega) (w 0) (q 0) (q 1) ≠ 0 := hpath.2.2 0 (by omega)
  have hs1 : (hWeakMonABP8 F).edge 1 (by omega) (w 1) (q 1) (q 2) ≠ 0 := hpath.2.2 1 (by omega)
  have hs2 : (hWeakMonABP8 F).edge 2 (by omega) (w 2) (q 2) (q 3) ≠ 0 := hpath.2.2 2 (by omega)
  dsimp only [hWeakMonABP8] at hs0 hs1 hs2
  simp only [↓reduceDIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega] at hs0 hs1 hs2
  cases hx : decodeX (w 0) with | none => rw [hx] at hs0; simp at hs0 | some i => cases hy : decodeY (w 1) with
    | none => rw [hy] at hs1; simp at hs1 | some j => cases hz : decodeZ (w 2) with
      | none => rw [hz] at hs2; simp at hs2
      | some k =>
          rw [hx] at hs0; rw [hy] at hs1; rw [hz] at hs2; dsimp only at hs0 hs1 hs2
          let p1 : Fin 3 := Fin.cast (by simp [hWeakMonABP8]) (q 1)
          let p2 : Fin 3 := Fin.cast (by simp [hWeakMonABP8]) (q 2)
          change (if p1.val = 0 then vecA F i / 2 else if p1.val = 1 then vecB F i / 2 else vecC F i / 2) ≠ 0 at hs0
          change (if j.val = 0 then (if p1 = p2 then (1 : F) else 0)
            else !![0, 0, 1; 0, 0, 1; 1, 1, -1] p1 p2) ≠ 0 at hs1
          change (if p2.val = 0 then (if k.val = 0 then 2 else if k.val = 2 then 1 else 0)
            else if p2.val = 1 then (if k.val = 1 then 2 else if k.val = 3 then 1 else 0)
            else (if k.val = 2 ∨ k.val = 3 then (1 : F) else 0)) ≠ 0 at hs2
          by_cases hm : hMat F i j k = 0
          · exfalso; fin_cases j <;> dsimp only at hm hs1
            · have hp12 : p1 = p2 := by by_contra hne; simp [hne] at hs1
              rw [hp12] at hs0
              rcases fin3_cases p2 with hp2 | hp2 | hp2 <;> simp only [hp2] at hs0 hs2 <;>
                fin_cases k <;> dsimp only at hm hs2 <;> simp at hs2 <;>
                fin_cases i <;> simp [hMat, vecA, vecB, vecC] at hm hs0
            · fin_cases k <;> dsimp only at hm hs2
              · have hp2 : p2 = 0 := by rcases fin3_cases p2 with h | h | h <;> first | exact h | (simp [h] at hs2)
                rw [hp2] at hs1
                have hp1 : p1 = 2 := by rcases fin3_cases p1 with h | h | h <;> first | exact h | (simp [h] at hs1)
                rw [hp1] at hs0; simp [hMat] at hm; simp [hm] at hs0
              · have hp2 : p2 = 1 := by rcases fin3_cases p2 with h | h | h <;> first | exact h | (simp [h] at hs2)
                rw [hp2] at hs1
                have hp1 : p1 = 2 := by rcases fin3_cases p1 with h | h | h <;> first | exact h | (simp [h] at hs1)
                rw [hp1] at hs0; simp [hMat] at hm; simp [hm] at hs0
              · fin_cases i <;> norm_num [hMat, vecC, vecD] at hm
              · fin_cases i <;> norm_num [hMat, vecC, vecD] at hm
          · exact hm

-- Every element of `Fin 3` equals one of three distinct elements.
private theorem fin3_eq_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

-- Permute sum over `Fin 3` given 3 distinct indices.
private theorem fin3_sum_perm {F : Type*} [CommRing F]
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 3 → F) :
    ∑ q : Fin 3, f q = f a + f b + f c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Fin.sum_univ_three] <;> ring

private theorem exists_pos_factors_fin3 {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {f g : Fin 3 → F}
    (hf : ∀ q, 0 ≤ f q) (hg : ∀ q, 0 ≤ g q) {t : F} (ht : 0 < t)
    (hsum : ∑ q : Fin 3, f q * g q = t) : ∃ q : Fin 3, 0 < f q ∧ 0 < g q := by
  obtain ⟨q, hq⟩ : ∃ q, 0 < f q * g q := by
    by_contra hn; push Not at hn
    exact (Finset.sum_nonpos fun q _ => hn q).not_gt (hsum ▸ ht)
  exact ⟨q, lt_of_le_of_ne (hf q) fun h0 => by rw [← h0, zero_mul] at hq; exact hq.false,
    lt_of_le_of_ne (hg q) fun h0 => by rw [← h0, mul_zero] at hq; exact hq.false⟩

-- Left-layer column-witness step for monotone size-8 impossibility on `hPoly F`.
private theorem hPoly_width_1331_col_witness {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c : F} (hc : 0 < c) (P₁ : Fin 3 → Fin 4 → F) (lvec : Fin 2 → Fin 4 → Fin 3 → F)
    (hP_nn : ∀ p i, 0 ≤ P₁ p i) (hl_nn : ∀ j k p, 0 ≤ lvec j k p)
    (hcol : ∀ i j k, c * hMat F i j k = ∑ p : Fin 3, lvec j k p * P₁ p i) :
    ∃ pA pB pC : Fin 3,
      (0 < P₁ pA 0 ∧ P₁ pA 1 = 0 ∧ P₁ pA 2 = 0 ∧ 0 < P₁ pA 3) ∧
      (P₁ pB 0 = 0 ∧ 0 < P₁ pB 1 ∧ 0 < P₁ pB 2 ∧ P₁ pB 3 = 0) ∧
      (0 < P₁ pC 0 ∧ P₁ pC 1 = 0 ∧ 0 < P₁ pC 2 ∧ P₁ pC 3 = 0) := by
  have hPlane₁ : ∀ p : Fin 3, P₁ p 0 + P₁ p 1 = P₁ p 2 + P₁ p 3 := by
    let C3 : Matrix (Fin 3) (Fin 3) F := fun p t => P₁ p ⟨t.val, by omega⟩
    let L3 : Matrix (Fin 3) (Fin 3) F := !![lvec 0 0 0, lvec 0 0 1, lvec 0 0 2;
      lvec 0 1 0, lvec 0 1 1, lvec 0 1 2; lvec 1 0 0, lvec 1 0 1, lvec 1 0 2]
    have hmul : L3 * C3 = c • !![1, 0, 0; 0, 1, 1; 1, 0, 1] := by
      let rowJ : Fin 3 → Fin 2 := ![0, 0, 1]; let rowK : Fin 3 → Fin 4 := ![0, 1, 0]
      ext r t; rw [Matrix.mul_apply, Matrix.smul_apply]
      have hsum : (∑ p : Fin 3, L3 r p * C3 p t) = c * hMat F ⟨t.val, by omega⟩ (rowJ r) (rowK r) := by
        rw [hcol]; refine Finset.sum_congr rfl fun p _ => by fin_cases r <;> fin_cases p <;> simp [L3, C3, rowJ, rowK]
      rw [hsum, smul_eq_mul]; fin_cases r <;> fin_cases t <;> simp [rowJ, rowK, hMat, vecA, vecB, vecC]
    let D_row : Fin 3 → F := fun p => P₁ p 0 + P₁ p 1 - P₁ p 2 - P₁ p 3
    have hLD : L3 *ᵥ D_row = 0 := by
      ext r; simp only [mulVec, dotProduct, D_row, Pi.zero_apply]
      have hsum : ∀ j k, ∑ p : Fin 3, lvec j k p * (P₁ p 0 + P₁ p 1 - P₁ p 2 - P₁ p 3) = 0 := by
        intro j k; simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hcol]
        fin_cases j <;> fin_cases k <;> (simp [hMat, vecA, vecB, vecC, vecD]; try ring)
      fin_cases r <;> [rw [← hsum 0 0]; rw [← hsum 0 1]; rw [← hsum 1 0]] <;>
        exact Finset.sum_congr rfl fun p _ => by fin_cases p <;> rfl
    have hdet_mul : L3.det * C3.det = c ^ 3 := by
      have hd := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hd
      rwa [show (!![1, 0, 0; 0, 1, 1; 1, 0, 1] : Matrix (Fin 3) (Fin 3) F).det = 1 by
        rw [Matrix.det_fin_three]; norm_num, mul_one] at hd
    have hL_det : L3.det ≠ 0 := fun hd0 => by rw [hd0, zero_mul] at hdet_mul; exact (pow_pos hc 3).ne' hdet_mul.symm
    have hD0 : D_row = 0 := by
      have := congrArg (L3⁻¹ *ᵥ ·) hLD
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    intro p; have hp := congrFun hD0 p; dsimp only [D_row, Pi.zero_apply] at hp; linarith
  have hcol_nz : ∀ j k i0, hMat F i0 j k = 1 →
      ∃ p : Fin 3, 0 < P₁ p i0 ∧ ∀ idx : Fin 4, hMat F idx j k = 0 → P₁ p idx = 0 := fun j k i0 hi0 => by
    obtain ⟨p, hlpos, hPpos⟩ := exists_pos_factors_fin3 (hl_nn j k) (fun q => hP_nn q i0) hc
      (by have h := hcol i0 j k; rw [hi0, mul_one] at h; exact h.symm)
    refine ⟨p, hPpos, fun idx hz => ?_⟩
    have hsum0 : ∑ q : Fin 3, lvec j k q * P₁ q idx = 0 := by rw [← hcol idx j k, hz, mul_zero]
    have hge := Finset.single_le_sum (f := fun q : Fin 3 => lvec j k q * P₁ q idx)
      (fun q _ => mul_nonneg (hl_nn j k q) (hP_nn q idx)) (Finset.mem_univ p)
    exact (mul_eq_zero.mp (le_antisymm (hsum0 ▸ hge) (mul_nonneg (hl_nn j k p) (hP_nn p idx)))).resolve_left hlpos.ne'
  obtain ⟨pA, hpA0, hAz⟩ := hcol_nz 0 0 0 (by simp [hMat, vecA])
  obtain ⟨pB, hpB1, hBz⟩ := hcol_nz 0 1 1 (by simp [hMat, vecB])
  obtain ⟨pC, hpC0, hCz⟩ := hcol_nz 1 0 0 (by simp [hMat, vecC])
  exact ⟨pA, pB, pC,
    ⟨hpA0, hAz 1 (by simp [hMat, vecA]), hAz 2 (by simp [hMat, vecA]),
      by linarith [hPlane₁ pA, hAz 1 (by simp [hMat, vecA]), hAz 2 (by simp [hMat, vecA])]⟩,
    ⟨hBz 0 (by simp [hMat, vecB]), hpB1,
      by linarith [hPlane₁ pB, hBz 0 (by simp [hMat, vecB]), hBz 3 (by simp [hMat, vecB])],
      hBz 3 (by simp [hMat, vecB])⟩,
    ⟨hpC0, hCz 1 (by simp [hMat, vecC]),
      by linarith [hPlane₁ pC, hCz 1 (by simp [hMat, vecC]), hCz 3 (by simp [hMat, vecC])],
      hCz 3 (by simp [hMat, vecC])⟩⟩

-- Abstract matrix contradiction for `3 × 3` nonnegative factorization of `c • hPoly F`.
private theorem hPoly_width_1331_row_false {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c : F} (hc : 0 < c) (P₁ : Fin 3 → Fin 4 → F) (E₁ : Fin 3 → Fin 3 → F) (R₂ : Fin 3 → Fin 4 → F)
    (μ : Fin 3 → Fin 4 → Fin 2 → F) (hP_nn : ∀ p i, 0 ≤ P₁ p i) (hE1_nn : ∀ p q, 0 ≤ E₁ p q)
    (hR_nn : ∀ q k, 0 ≤ R₂ q k) (hμ_nn : ∀ q i j, 0 ≤ μ q i j)
    (hμ1 : ∀ q i, μ q i 1 = ∑ p : Fin 3, P₁ p i * E₁ p q)
    (hrow : ∀ i j k, c * hMat F i j k = ∑ q : Fin 3, μ q i j * R₂ q k) {pA pB pC : Fin 3}
    (hpA : 0 < P₁ pA 0 ∧ P₁ pA 1 = 0 ∧ P₁ pA 2 = 0 ∧ 0 < P₁ pA 3)
    (hpB : P₁ pB 0 = 0 ∧ 0 < P₁ pB 1 ∧ 0 < P₁ pB 2 ∧ P₁ pB 3 = 0)
    (hpC : 0 < P₁ pC 0 ∧ P₁ pC 1 = 0 ∧ 0 < P₁ pC 2 ∧ P₁ pC 3 = 0) : False := by
  obtain ⟨hpA0, _, _, _⟩ := hpA; obtain ⟨_, hpB1, hpB2, _⟩ := hpB; obtain ⟨hpC0, _, _, _⟩ := hpC
  have hPlane₂ : ∀ q : Fin 3, (μ q 0 0 + μ q 1 0 = μ q 2 0 + μ q 3 0) ∧
      (μ q 0 1 + μ q 1 1 = μ q 2 1 + μ q 3 1) ∧
      (μ q 0 0 + μ q 1 0 + μ q 2 0 + μ q 3 0 = μ q 0 1 + μ q 1 1 + μ q 2 1 + μ q 3 1) := by
    let idx3 : Fin 3 → Fin 4 × Fin 2 := ![(0, 0), (1, 0), (3, 1)]
    let N3 : Matrix (Fin 3) (Fin 3) F := fun r q => μ q (idx3 r).1 (idx3 r).2
    let RR : Matrix (Fin 3) (Fin 3) F := fun q t => R₂ q ⟨t.val, by omega⟩
    have hmul : N3 * RR = c • !![1, 0, 1; 0, 1, 0; 0, 0, (1 / 2 : F)] := by
      ext r t; rw [Matrix.mul_apply, Matrix.smul_apply, show (∑ q : Fin 3, N3 r q * RR q t) =
          c * hMat F (idx3 r).1 (idx3 r).2 ⟨t.val, by omega⟩ from (hrow _ _ _).symm, smul_eq_mul]
      fin_cases r <;> fin_cases t <;> simp [idx3, hMat, vecA, vecB, vecC, vecD]
    have hR_det : RR.det ≠ 0 := fun hd0 => by
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hd0, mul_zero] at hd
      rw [show (!![1, 0, 1; 0, 1, 0; 0, 0, (1 / 2 : F)] : Matrix (Fin 3) (Fin 3) F).det = 1 / 2 by
        rw [Matrix.det_fin_three]; norm_num] at hd
      exact (mul_pos (pow_pos hc 3) (by norm_num)).ne' hd.symm
    have hDR : ∀ D : Fin 3 → F, (∀ k : Fin 3, ∑ q : Fin 3, D q * R₂ q ⟨k.val, by omega⟩ = 0) →
        ∀ q, D q = 0 := fun D hD q => by
      have hD0 := congrArg (· ᵥ* RR⁻¹) (by ext k; exact hD k : D ᵥ* RR = 0)
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_det),
        Matrix.vecMul_one, Matrix.zero_vecMul] at hD0; exact congrFun hD0 q
    have hD10 := hDR (fun q => μ q 0 0 + μ q 1 0 - μ q 2 0 - μ q 3 0) fun k => by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hrow]
      fin_cases k <;> (simp [hMat, vecA, vecB, vecC]; try ring)
    have hD20 := hDR (fun q => μ q 0 1 + μ q 1 1 - μ q 2 1 - μ q 3 1) fun k => by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hrow]
      fin_cases k <;> (simp [hMat, vecC, vecD]; try ring)
    have hD30 := hDR (fun q => μ q 0 0 + μ q 1 0 + μ q 2 0 + μ q 3 0 -
        (μ q 0 1 + μ q 1 1 + μ q 2 1 + μ q 3 1)) fun k => by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hrow]
      fin_cases k <;> (simp [hMat, vecA, vecB, vecC, vecD]; try ring)
    intro q; exact ⟨by linarith [hD10 q], by linarith [hD20 q], by linarith [hD30 q]⟩
  have hkill : ∀ q i j k, hMat F i j k = 0 → 0 < R₂ q k → μ q i j = 0 := fun q i j k hm0 hrpos => by
    have hge := Finset.single_le_sum (f := fun q' : Fin 3 => μ q' i j * R₂ q' k)
      (fun q' _ => mul_nonneg (hμ_nn q' i j) (hR_nn q' k)) (Finset.mem_univ q)
    rw [← hrow i j k, hm0, mul_zero] at hge
    exact (mul_eq_zero.mp (le_antisymm hge (mul_nonneg (hμ_nn q i j) (hR_nn q k)))).resolve_right hrpos.ne'
  obtain ⟨qA, hμA00, hRA0⟩ := exists_pos_factors_fin3 (fun q => hμ_nn q 0 0) (fun q => hR_nn q 0) hc
    (by have h := hrow 0 0 0; simp [hMat, vecA] at h; exact h.symm)
  have hμA10 := hkill qA 1 0 0 (by simp [hMat, vecA]) hRA0; have hμA20 := hkill qA 2 0 0 (by simp [hMat, vecA]) hRA0
  have hμA11 := hkill qA 1 1 0 (by simp [hMat, vecC]) hRA0; have hμA31 := hkill qA 3 1 0 (by simp [hMat, vecC]) hRA0
  obtain ⟨hp1, hp2, hp3⟩ := hPlane₂ qA
  have hμA30 : μ qA 3 0 = μ qA 0 0 := by linarith
  have hμA01 : μ qA 0 1 = μ qA 0 0 := by linarith
  have hμA21 : μ qA 2 1 = μ qA 0 0 := by linarith
  obtain ⟨qB, hμB10, hRB1⟩ := exists_pos_factors_fin3 (fun q => hμ_nn q 1 0) (fun q => hR_nn q 1) hc
    (by have h := hrow 1 0 1; simp [hMat, vecB] at h; exact h.symm)
  have hμB00 := hkill qB 0 0 1 (by simp [hMat, vecB]) hRB1; have hμB30 := hkill qB 3 0 1 (by simp [hMat, vecB]) hRB1
  have hμB11 := hkill qB 1 1 1 (by simp [hMat, vecC]) hRB1; have hμB31 := hkill qB 3 1 1 (by simp [hMat, vecC]) hRB1
  have hqAB : qA ≠ qB := fun h => by subst h; linarith
  obtain ⟨q₂, hμ2_31, hR2_pos⟩ := exists_pos_factors_fin3 (fun q => hμ_nn q 3 1) (fun q => hR_nn q 2)
    (by positivity : 0 < c / 2) (by have h := hrow 3 1 2; simp [hMat, vecC, vecD] at h; linarith)
  have hne2A : q₂ ≠ qA := fun h => by subst h; exact hμ2_31.ne' hμA31
  have hne2B : q₂ ≠ qB := fun h => by subst h; exact hμ2_31.ne' hμB31
  have hq2_R3 : 0 < R₂ q₂ 3 := by
    have hsum : ∑ q : Fin 3, μ q 3 1 * R₂ q 3 = c / 2 := by
      have h := hrow 3 1 3; simp [hMat, vecC, vecD] at h; linarith
    rw [fin3_sum_perm hqAB hne2A.symm hne2B.symm (fun q => μ q 3 1 * R₂ q 3), hμA31, hμB31] at hsum
    by_contra hle; have := mul_nonpos_of_nonneg_of_nonpos (hμ_nn q₂ 3 1) (not_lt.mp hle); linarith
  have hμ2_10 := hkill q₂ 1 0 2 (by simp [hMat, vecA, vecC]) hR2_pos
  have hμ2_30 := hkill q₂ 3 0 3 (by simp [hMat, vecB, vecC]) hq2_R3
  have hRB2 : R₂ qB 2 = 0 := by
    have h1 := hrow 1 0 2; simp [hMat, vecA, vecC] at h1
    rw [fin3_sum_perm hqAB hne2A.symm hne2B.symm (fun q => μ q 1 0 * R₂ q 2), hμA10, hμ2_10] at h1
    exact (mul_eq_zero.mp (by linarith : μ qB 1 0 * R₂ qB 2 = 0)).resolve_left hμB10.ne'
  have hRA2 : μ qA 0 0 * R₂ qA 2 = c / 2 := by
    have h3 := hrow 3 0 2; simp [hMat, vecA, vecC] at h3
    rw [fin3_sum_perm hqAB hne2A.symm hne2B.symm (fun q => μ q 3 0 * R₂ q 2), hμB30, hμ2_30, hμA30] at h3; linarith
  have hμ2_01 : μ q₂ 0 1 = 0 := by
    have h0 := hrow 0 1 2; simp [hMat, vecC, vecD] at h0
    rw [fin3_sum_perm hqAB hne2A.symm hne2B.symm (fun q => μ q 0 1 * R₂ q 2), hRB2, hμA01] at h0
    exact (mul_eq_zero.mp (by linarith : μ q₂ 0 1 * R₂ q₂ 2 = 0)).resolve_right hR2_pos.ne'
  have hμ2_21 : μ q₂ 2 1 = 0 := by
    have h2 := hrow 2 1 2; simp [hMat, vecC, vecD] at h2
    rw [fin3_sum_perm hqAB hne2A.symm hne2B.symm (fun q => μ q 2 1 * R₂ q 2), hRB2, hμA21] at h2
    exact (mul_eq_zero.mp (by linarith : μ q₂ 2 1 * R₂ q₂ 2 = 0)).resolve_right hR2_pos.ne'
  have hpAB : pA ≠ pB := fun h => by subst h; linarith
  have hpAC : pA ≠ pC := fun h => by subst h; linarith
  have hpBC : pB ≠ pC := fun h => by subst h; linarith
  have hkillE1 : ∀ p i, 0 < P₁ p i → μ q₂ i 1 = 0 → E₁ p q₂ = 0 := fun p i hPi hμ0 => by
    have hge := Finset.single_le_sum (f := fun p' : Fin 3 => P₁ p' i * E₁ p' q₂)
      (fun p' _ => mul_nonneg (hP_nn p' i) (hE1_nn p' q₂)) (Finset.mem_univ p)
    rw [hμ1] at hμ0
    exact (mul_eq_zero.mp (le_antisymm (hμ0 ▸ hge) (mul_nonneg (hP_nn p i) (hE1_nn p q₂)))).resolve_left hPi.ne'
  have hμ2_31_zero : μ q₂ 3 1 = 0 := by
    rw [hμ1 q₂ 3, fin3_sum_perm hpAB hpAC hpBC, hkillE1 pA 0 hpA0 hμ2_01,
      hkillE1 pB 2 hpB2 hμ2_21, hkillE1 pC 0 hpC0 hμ2_01]; simp
  linarith

-- Monotone size-8 impossibility core: no monotone `NCABP` with widths `[1, 3, 3, 1]` computes `c • hPoly F`.
private theorem hPoly_no_monotone_width_1331 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {B : NCABP F 10 3} (hB : IsMonotoneNCABP B) {c : F} (hc : 0 < c) (hev : B.evalPoly = c • hPoly F)
    (hw1 : B.width ⟨1, by omega⟩ = 3) (hw2 : B.width ⟨2, by omega⟩ = 3) : False := by
  let P₁ : Fin 3 → Fin 4 → F := fun p i =>
    ∑ s : Fin (B.width ⟨0, by omega⟩), B.init s * B.edge 0 (by omega) (xVar i) s (Fin.cast hw1.symm p)
  let E₀ : Fin 3 → Fin 3 → F := fun p q => B.edge 1 (by omega) (yVar 0) (Fin.cast hw1.symm p) (Fin.cast hw2.symm q)
  let E₁ : Fin 3 → Fin 3 → F := fun p q => B.edge 1 (by omega) (yVar 1) (Fin.cast hw1.symm p) (Fin.cast hw2.symm q)
  let R₂ : Fin 3 → Fin 4 → F := fun q k =>
    ∑ r' : Fin (B.width ⟨3, by omega⟩), B.edge 2 (by omega) (zVar k) (Fin.cast hw2.symm q) r' * B.final r'
  have hP_nn : ∀ p i, 0 ≤ P₁ p i := fun p i => Finset.sum_nonneg fun s _ => mul_nonneg (hB.1 s) (hB.2.2 0 _ _ s _)
  have hE0_nn : ∀ p q, 0 ≤ E₀ p q := fun p q => hB.2.2 1 (by omega) (yVar 0) _ _
  have hE1_nn : ∀ p q, 0 ≤ E₁ p q := fun p q => hB.2.2 1 (by omega) (yVar 1) _ _
  have hR_nn : ∀ q k, 0 ≤ R₂ q k := fun q k => Finset.sum_nonneg fun r' _ => mul_nonneg (hB.2.2 2 _ _ _ r') (hB.2.1 r')
  have hEval : ∀ i j k,
      c * hMat F i j k = ∑ p : Fin 3, ∑ q : Fin 3, P₁ p i * (if j.val = 0 then E₀ p q else E₁ p q) * R₂ q k := by
    intro i j k; have hcoeff : ncCoeff [xVar i, yVar j, zVar k] B.evalPoly = c * hMat F i j k := by
      rw [hev, ncCoeff_smul, ncCoeff_hPoly_xyz]
    have happ : List.ofFn (![xVar i, yVar j, zVar k] : Fin 3 → Fin 10) = [xVar i, yVar j, zVar k] := by
      apply List.ext_getElem <;> simp
    rw [← hcoeff, ← happ, ncCoeff_evalPoly_deg3, Finset.sum_comm, ← sum_fin_cast_eq hw1.symm]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm, ← sum_fin_cast_eq hw2.symm]
    refine Finset.sum_congr rfl fun q _ => ?_; dsimp only [P₁, R₂, E₀, E₁]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r' _ => ?_; fin_cases j <;> simp [mul_assoc]
  let lvec : Fin 2 → Fin 4 → Fin 3 → F := fun j k p => ∑ q : Fin 3, (if j.val = 0 then E₀ p q else E₁ p q) * R₂ q k
  have hl_nn : ∀ j k p, 0 ≤ lvec j k p := fun j k p =>
    Finset.sum_nonneg fun q _ => mul_nonneg (by split_ifs; exact hE0_nn _ _; exact hE1_nn _ _) (hR_nn q k)
  have hcol : ∀ i j k, c * hMat F i j k = ∑ p : Fin 3, lvec j k p * P₁ p i := fun i j k => by
    rw [hEval i j k]; refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lvec, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
  let μ : Fin 3 → Fin 4 → Fin 2 → F := fun q i j => ∑ p : Fin 3, P₁ p i * (if j.val = 0 then E₀ p q else E₁ p q)
  have hμ_nn : ∀ q i j, 0 ≤ μ q i j := fun q i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hP_nn p i) (by split_ifs; exact hE0_nn _ _; exact hE1_nn _ _)
  have hrow : ∀ i j k, c * hMat F i j k = ∑ q : Fin 3, μ q i j * R₂ q k := fun i j k => by
    rw [hEval i j k, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by simp only [μ, Finset.sum_mul]
  obtain ⟨pA, pB, pC, hpA, hpB, hpC⟩ := hPoly_width_1331_col_witness hc P₁ lvec hP_nn hl_nn hcol
  exact hPoly_width_1331_row_false hc P₁ E₁ R₂ μ hP_nn hE1_nn hR_nn hμ_nn (fun q i => by simp [μ]) hrow hpA hpB hpC

/-- Lower bound `9 ≤ B.totalSize` for any monotone `NCABP` computing `c • hPoly F` (`0 < c`). -/
theorem hPoly_monotone_size_ge_nine_of_smul {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {B : NCABP F 10 3} (hB : IsMonotoneNCABP B) {c : F} (hc : 0 < c) (hev : B.evalPoly = c • hPoly F) :
    9 ≤ B.totalSize := by
  have hks := hPoly_exact_layer_ranks F
  have hne0 : c • hPoly F ≠ 0 := fun h => hPoly_ne_zero F (smul_eq_zero.mp h |>.resolve_left hc.ne')
  have hev_hom : IsHomogNCPoly 3 (c • hPoly F) := by rw [← hev]; exact NCABP.evalPoly_isHomog B
  have hw0 : 1 ≤ B.width ⟨0, by omega⟩ :=
    (nisanMat_rank_zero_eq_one_of_ne_zero hev_hom hne0).symm.trans_le (nisan91_abp_width_ge_rank B hev ⟨0, by omega⟩)
  have hw3 : 1 ≤ B.width ⟨3, by omega⟩ :=
    (nisanMat_rank_deg_eq_one_of_ne_zero hev_hom hne0).symm.trans_le (nisan91_abp_width_ge_rank B hev ⟨3, by omega⟩)
  have rank_smul_eq (k : Nat) : (c • nisanMat (hPoly F) 3 k).rank = (nisanMat (hPoly F) 3 k).rank := by
    obtain ⟨u, v, hM⟩ := hasFactorRank_of_rank (nisanMat (hPoly F) 3 k)
    have hle1 : (c • nisanMat (hPoly F) 3 k).rank ≤ (nisanMat (hPoly F) 3 k).rank :=
      Matrix.rank_le_of_hasFactorRank ⟨fun t x => c * u t x, v, by
        ext x y; simp [hM, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]⟩
    obtain ⟨u', v', hM'⟩ := hasFactorRank_of_rank (c • nisanMat (hPoly F) 3 k)
    have hle2 : (nisanMat (hPoly F) 3 k).rank ≤ (c • nisanMat (hPoly F) 3 k).rank :=
      Matrix.rank_le_of_hasFactorRank ⟨fun t x => c⁻¹ * u' t x, v', by
        ext x y; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
        calc nisanMat (hPoly F) 3 k x y = c⁻¹ * ((c • nisanMat (hPoly F) 3 k) x y) :=
              (inv_mul_cancel_left₀ hc.ne' _).symm
          _ = ∑ t, vecMulVec (fun x' => c⁻¹ * u' t x') (v' t) x y := by
              have hm := congrFun (congrFun hM' x) y
              simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hm ⊢
              rw [hm, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring⟩
    omega
  have hr1 : (nisanMat (c • hPoly F) 3 1).rank = 3 := by rw [nisanMat_smul, rank_smul_eq 1]; exact hks.2.1
  have hr2 : (nisanMat (c • hPoly F) 3 2).rank = 3 := by rw [nisanMat_smul, rank_smul_eq 2]; exact hks.2.2.1
  have hw1 : 3 ≤ B.width ⟨1, by omega⟩ :=
    calc 3 = (nisanMat (c • hPoly F) 3 1).rank := hr1.symm
      _ ≤ B.width ⟨1, by omega⟩ := nisan91_abp_width_ge_rank B hev ⟨1, by omega⟩
  have hw2 : 3 ≤ B.width ⟨2, by omega⟩ :=
    calc 3 = (nisanMat (c • hPoly F) 3 2).rank := hr2.symm
      _ ≤ B.width ⟨2, by omega⟩ := nisan91_abp_width_ge_rank B hev ⟨2, by omega⟩
  by_contra hlt; have hlt' : B.totalSize ≤ 8 := by omega
  rw [NCABP.totalSize, Fin.sum_univ_four] at hlt'
  change B.width ⟨0, by omega⟩ + B.width ⟨1, by omega⟩ + B.width ⟨2, by omega⟩ + B.width ⟨3, by omega⟩ ≤ 8 at hlt'
  exact hPoly_no_monotone_width_1331 hB hc hev (by omega) (by omega)

/-- **`Lemma 3` (Monotone ABP Size `9` vs. Sum-of-Ranks `8` Separation on `hPoly F`):**
Over every linearly ordered field `F`:
1. All four rank measures (`rank`, `weakNonnegRank`, `nonnegRank`) of `nisanMat (hPoly F) 3` equal
   `[1, 3, 3, 1]` and sum to `minNCABPSize F 3 (hPoly F) = 8`.
2. Monotone minimum ABP size strictly exceeds the sum of nonnegative ranks:
   `minMonNCABPSize F 3 (hPoly F) = 9 > 8`. -/
theorem lemma3_monotone_vs_nonneg_rank_sep (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∑ k : Fin 4, nonnegRank (nisanMat (hPoly F) 3 k.val)) = 8 ∧
    minNCABPSize F 3 (hPoly F) = 8 ∧ minMonNCABPSize F 3 (hPoly F) = 9 := by
  obtain ⟨hr0, hr1, hr2, hr3, hall, hmin⟩ := hPoly_exact_layer_ranks F
  have hsum : ∑ k : Fin 4, nonnegRank (nisanMat (hPoly F) 3 k.val) = 8 := by
    rw [Fin.sum_univ_four]
    change nonnegRank (nisanMat (hPoly F) 3 0) + nonnegRank (nisanMat (hPoly F) 3 1) +
      nonnegRank (nisanMat (hPoly F) 3 2) + nonnegRank (nisanMat (hPoly F) 3 3) = 8
    have h0 := (hall ⟨0, by omega⟩).1.trans (hall ⟨0, by omega⟩).2
    have h1 := (hall ⟨1, by omega⟩).1.trans (hall ⟨1, by omega⟩).2
    have h2 := (hall ⟨2, by omega⟩).1.trans (hall ⟨2, by omega⟩).2
    have h3 := (hall ⟨3, by omega⟩).1.trans (hall ⟨3, by omega⟩).2
    dsimp only at h0 h1 h2 h3; rw [← h0, ← h1, ← h2, ← h3, hr0, hr1, hr2, hr3]
  refine ⟨hsum, hmin, le_antisymm
    (Nat.sInf_le ⟨hMonABP9 F, hMonABP9_isMonotone F, hMonABP9_evalPoly F, hMonABP9_totalSize F⟩)
    (le_csInf ⟨9, hMonABP9 F, hMonABP9_isMonotone F, hMonABP9_evalPoly F, hMonABP9_totalSize F⟩ ?_)⟩
  rintro s ⟨B, hB, hev, rfl⟩; exact hPoly_monotone_size_ge_nine_of_smul hB zero_lt_one (by simpa using hev)

/-- **`[TR19-100-E3]` Weakly Monotone Witness on `hPoly F`:**
Over every linearly ordered field `F`, `minWeakMonNCABPSize F 3 (hPoly F) = 8`, refuting TR19-100's
claim that no weakly monotone ABP of size `8` computes `H`. -/
theorem tr19100_e3_hPoly_weaklyMonotone_size_8 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    minWeakMonNCABPSize F 3 (hPoly F) = 8 ∧
    (∑ k : Fin 4, weakNonnegRank (nisanMat (hPoly F) 3 k.val)) = 8 := by
  obtain ⟨hr0, hr1, hr2, hr3, hall, _⟩ := hPoly_exact_layer_ranks F
  have hsum : ∑ k : Fin 4, weakNonnegRank (nisanMat (hPoly F) 3 k.val) = 8 := by
    rw [Fin.sum_univ_four]
    change weakNonnegRank (nisanMat (hPoly F) 3 0) + weakNonnegRank (nisanMat (hPoly F) 3 1) +
      weakNonnegRank (nisanMat (hPoly F) 3 2) + weakNonnegRank (nisanMat (hPoly F) 3 3) = 8
    have h0 := (hall ⟨0, by omega⟩).1; have h1 := (hall ⟨1, by omega⟩).1
    have h2 := (hall ⟨2, by omega⟩).1; have h3 := (hall ⟨3, by omega⟩).1
    dsimp only at h0 h1 h2 h3; rw [← h0, ← h1, ← h2, ← h3, hr0, hr1, hr2, hr3]
  refine ⟨le_antisymm
    (Nat.sInf_le ⟨hWeakMonABP8 F, hWeakMonABP8_isWeaklyMonotone F, hWeakMonABP8_evalPoly F,
      hWeakMonABP8_totalSize F⟩)
    (le_csInf ⟨8, hWeakMonABP8 F, hWeakMonABP8_isWeaklyMonotone F, hWeakMonABP8_evalPoly F,
      hWeakMonABP8_totalSize F⟩ ?_), hsum⟩
  rintro s ⟨B, hB, hev, rfl⟩; have hge := (prop3_weaklyMonotone_width_ge_weakNonnegRank B hB hev).2
  rwa [hsum] at hge

/-! ## Section 2: Faithful `4`-Variable Collapse (`Theorem 6`) -/

/-- The `4`-variable homogeneous degree-`3` polynomial `P = H(x₀..x₃, x₀..x₁, x₀..x₃)`
from `Theorem 6` of TR19-100. -/
noncomputable def pPoly (F : Type) [Field F] : NCPoly F 4 :=
  ∑ i : Fin 4, ∑ j : Fin 2, ∑ k : Fin 4, ncMonomial [i, j.castAdd 2, k] (hMat F i j k)

/-- `pPoly F` is homogeneous of degree `3`. -/
theorem pPoly_isHomog (F : Type) [Field F] : IsHomogNCPoly 3 (pPoly F) := by
  refine isHomogNCPoly_sum Finset.univ _ fun i _ =>
    isHomogNCPoly_sum Finset.univ _ fun j _ =>
      isHomogNCPoly_sum Finset.univ _ fun k _ => ?_
  simpa using isHomogNCPoly_ncMonomial [i, j.castAdd 2, k] (hMat F i j k)

/-- Exact coefficient formula for `pPoly F` on triples `[i, j', k]`. -/
theorem ncCoeff_pPoly_triple (F : Type) [Field F] (i j' k : Fin 4) :
    ncCoeff [i, j', k] (pPoly F) = if hj : j'.val < 2 then hMat F i ⟨j'.val, hj⟩ k else 0 := by
  simp only [pPoly, ncCoeff_sum, ncCoeff_ncMonomial]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j'.val < 2
    · let j0 : Fin 2 := ⟨j'.val, hj⟩
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k]
        · have hj' : j0.castAdd 2 = j' := Fin.ext rfl; simp only [hj', hj, ↓reduceIte, ↓reduceDIte]; rfl
        · intro k' _ hk
          have hne : [i, j0.castAdd 2, k'] ≠ [i, j', k] := fun h => by
            injection h with _ h1; injection h1 with _ h2; injection h2 with h3 _; exact hk h3
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hjne; refine Finset.sum_eq_zero fun k' _ => ?_
        have hne : [i, j.castAdd 2, k'] ≠ [i, j', k] := fun h => by
          injection h with _ h1; injection h1 with h2 _
          exact hjne (Fin.ext (by simpa [j0] using congrArg Fin.val h2))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hj, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k' _ => ?_
      have hne : [i, j.castAdd 2, k'] ≠ [i, j', k] := fun h => by
        injection h with _ h1; injection h1 with h2 _; exact hj (by rw [← h2]; exact j.isLt)
      simp [hne]
  · intro i' _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k' _ => ?_
    exact by simp [show [i', j.castAdd 2, k'] ≠ [i, j', k] from fun h => by injection h with h1 _; exact hi h1]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Every coefficient of `pPoly F` is nonnegative over any linearly ordered field `F`. -/
theorem pPoly_nonneg (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (w : List (Fin 4)) : 0 ≤ ncCoeff w (pPoly F) := by
  by_cases hlen : w.length = 3
  · rcases w with _ | ⟨i, _ | ⟨j', _ | ⟨k, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hlen
    rw [ncCoeff_pPoly_triple]
    split_ifs <;> simp [hMat_nonneg]
  · have h0 : ncCoeff w (pPoly F) = 0 := by
      by_contra hne; exact hlen (pPoly_isHomog F w hne)
    rw [h0]

/-- `pPoly F` is nonzero over every field `F`. -/
theorem pPoly_ne_zero (F : Type) [Field F] : pPoly F ≠ 0 := by
  intro hz
  have h0 := congrArg (ncCoeff [0, 0, 0]) hz
  rw [ncCoeff_pPoly_triple] at h0
  simp [hMat, vecA] at h0

/-- Lift a `4`-variable degree-`3` `NCABP` to `10` variables (`X, Y, Z`) layerwise. -/
def liftToH {F : Type} [Zero F] (B : NCABP F 4 3) : NCABP F 10 3 where
  width := B.width; init := B.init; final := B.final
  edge k hk a :=
    if k = 0 then match decodeX a with | some i => B.edge k hk i | none => 0
    else if k = 1 then match decodeY a with | some j => B.edge k hk (j.castAdd 2) | none => 0
    else match decodeZ a with | some idx => B.edge k hk idx | none => 0

/-- Restrict a `10`-variable degree-`3` `NCABP` to `4` variables via `X -> 0..3`, `Y -> 0..1`, `Z -> 0..3`. -/
def restrictFromH {F : Type} [Zero F] (A : NCABP F 10 3) : NCABP F 4 3 where
  width := A.width; init := A.init; final := A.final
  edge k hk a := if k = 0 then A.edge k hk (xVar a)
    else if k = 1 then (if ha : a.val < 2 then A.edge k hk (yVar ⟨a.val, ha⟩) else 0) else A.edge k hk (zVar a)

private theorem liftToH_isMonotone {F : Type} [Semiring F] [Preorder F] {B : NCABP F 4 3}
    (hB : IsMonotoneNCABP B) : IsMonotoneNCABP (liftToH B) := by
  refine ⟨hB.1, hB.2.1, fun k hk a p q => ?_⟩; dsimp only [liftToH]; split_ifs
  · cases decodeX a <;> [exact le_rfl; exact hB.2.2 k hk _ p q]
  · cases decodeY a <;> [exact le_rfl; exact hB.2.2 k hk _ p q]
  · cases decodeZ a <;> [exact le_rfl; exact hB.2.2 k hk _ p q]

private theorem restrictFromH_isMonotone {F : Type} [Semiring F] [Preorder F] {A : NCABP F 10 3}
    (hA : IsMonotoneNCABP A) : IsMonotoneNCABP (restrictFromH A) := by
  refine ⟨hA.1, hA.2.1, fun k hk a p q => ?_⟩; dsimp only [restrictFromH]
  split_ifs with hk0 hk1 ha <;>
    [exact hA.2.2 _ hk _ p q; exact hA.2.2 _ hk _ p q; exact le_rfl; exact hA.2.2 _ hk _ p q]

private theorem liftToH_evalPoly {F : Type} [Field F] {B : NCABP F 4 3}
    {c : F} (hev : B.evalPoly = c • pPoly F) : (liftToH B).evalPoly = c • hPoly F := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog _)
    (fun w hw => hPoly_isHomog F w (right_ne_zero_of_mul (by rwa [← ncCoeff_smul])))
  intro w; rw [ncCoeff_evalPoly_deg3, ncCoeff_smul, list_ofFn_3, ncCoeff_hPoly_triple]; dsimp only [liftToH]
  simp only [↓reduceIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
  cases hx : decodeX (w 0) <;> [simp; cases hy : decodeY (w 1) <;> [simp; cases hz : decodeZ (w 2)]]
  · simp
  · rename_i i j k
    have hc : ncCoeff [i, j.castAdd 2, k] B.evalPoly = c * hMat F i j k := by
      rw [hev, ncCoeff_smul, ncCoeff_pPoly_triple]; simp [j.isLt]
    have hrhs := ncCoeff_evalPoly_deg3 B ![i, j.castAdd 2, k]; rw [list_ofFn_3] at hrhs
    change ncCoeff [i, j.castAdd 2, k] B.evalPoly = _ at hrhs; rwa [hrhs] at hc

private theorem restrictFromH_evalPoly {F : Type} [Field F] {A : NCABP F 10 3}
    (hev : A.evalPoly = hPoly F) : (restrictFromH A).evalPoly = pPoly F := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog _) (pPoly_isHomog F)
  intro w; rw [ncCoeff_evalPoly_deg3, list_ofFn_3, ncCoeff_pPoly_triple]; dsimp only [restrictFromH]
  simp only [↓reduceIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
  by_cases hj : (w 1).val < 2
  · simp only [hj, ↓reduceDIte]
    have hc : ncCoeff [xVar (w 0), yVar ⟨(w 1).val, hj⟩, zVar (w 2)] A.evalPoly =
        hMat F (w 0) ⟨(w 1).val, hj⟩ (w 2) := by rw [hev, ncCoeff_hPoly_xyz]
    have hrhs := ncCoeff_evalPoly_deg3 A ![xVar (w 0), yVar ⟨(w 1).val, hj⟩, zVar (w 2)]
    rw [list_ofFn_3] at hrhs; change ncCoeff [xVar (w 0), yVar ⟨(w 1).val, hj⟩, zVar (w 2)] A.evalPoly = _ at hrhs
    rwa [hrhs] at hc
  · simp [hj]

/-- Exact monotone size `9` lower bound for `c • pPoly F` (`0 < c`). -/
theorem pPoly_monotone_size_ge_nine_of_smul {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {B : NCABP F 4 3} (hB : IsMonotoneNCABP B) {c : F} (hc : 0 < c) (hev : B.evalPoly = c • pPoly F) :
    9 ≤ B.totalSize := hPoly_monotone_size_ge_nine_of_smul (liftToH_isMonotone hB) hc (liftToH_evalPoly hev)

private theorem pPoly_layer_nonnegRank_le_three (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : nonnegRank (nisanMat (pPoly F) 3 r) ≤ 3 := by
  have hrk_h := hPoly_exact_layer_ranks F; have hnotY : decodeY (xVar 0) = none := by simp [decodeY, xVar]
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · have hsub : nisanMat (pPoly F) 3 1 = (nisanMat (hPoly F) 3 1).submatrix (fun x t => xVar (x t)) (fun y t =>
        if t.val = 0 then (if hy : (y 0).val < 2 then yVar ⟨(y 0).val, hy⟩ else xVar 0) else zVar (y 1)) := by
      ext x y; simp only [Matrix.submatrix_apply, nisanMat, list_ofFn_1, list_ofFn_2, List.cons_append, List.nil_append]
      rw [ncCoeff_pPoly_triple, ncCoeff_hPoly_triple]
      by_cases hy : (y 0).val < 2 <;> simp [hy, hnotY, decodeX_xVar, decodeY_yVar, decodeZ_zVar]
    rw [hsub]
    calc nonnegRank _ ≤ nonnegRank (nisanMat (hPoly F) 3 1) :=
        nonnegRank_submatrix_le _ (fun _ _ => hPoly_nonneg F _) _ _
      _ = 3 := ((hrk_h.2.2.2.2.1 ⟨1, by omega⟩).1.trans (hrk_h.2.2.2.2.1 ⟨1, by omega⟩).2).symm.trans hrk_h.2.1
  · have hsub : nisanMat (pPoly F) 3 2 = (nisanMat (hPoly F) 3 2).submatrix (fun x t => if t.val = 0 then xVar (x 0)
        else if hy : (x 1).val < 2 then yVar ⟨(x 1).val, hy⟩ else xVar 0) (fun y t => zVar (y t)) := by
      ext x y; simp only [Matrix.submatrix_apply, nisanMat, list_ofFn_2, list_ofFn_1, List.cons_append, List.nil_append]
      rw [ncCoeff_pPoly_triple, ncCoeff_hPoly_triple]
      by_cases hy : (x 1).val < 2 <;> simp [hy, hnotY, decodeX_xVar, decodeY_yVar, decodeZ_zVar]
    rw [hsub]
    calc nonnegRank _ ≤ nonnegRank (nisanMat (hPoly F) 3 2) :=
        nonnegRank_submatrix_le _ (fun _ _ => hPoly_nonneg F _) _ _
      _ = 3 := ((hrk_h.2.2.2.2.1 ⟨2, by omega⟩).1.trans (hrk_h.2.2.2.2.1 ⟨2, by omega⟩).2).symm.trans hrk_h.2.2.1

/-- **`Theorem 6` (`4`-Variable Monotone vs. Sum-of-Ranks Separation):**
Over every linearly ordered field `F`:
1. `rank`, `weakNonnegRank`, and `nonnegRank` of `nisanMat (pPoly F) 3` equal `[1, 3, 3, 1]`
   and sum to `minNCABPSize F 3 (pPoly F) = 8`.
2. Monotone minimum ABP size is strictly larger: `minMonNCABPSize F 3 (pPoly F) = 9 > 8`. -/
theorem thm6_four_var_monotone_vs_nonneg_rank_sep (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∑ k : Fin 4, nonnegRank (nisanMat (pPoly F) 3 k.val)) = 8 ∧
    minNCABPSize F 3 (pPoly F) = 8 ∧ minMonNCABPSize F 3 (pPoly F) = 9 := by
  let B9 := restrictFromH (hMonABP9 F); have hB9_mon := restrictFromH_isMonotone (hMonABP9_isMonotone F)
  have hB9_eval : B9.evalPoly = pPoly F := restrictFromH_evalPoly (hMonABP9_evalPoly F)
  have hB9_sz : B9.totalSize = 9 := hMonABP9_totalSize F
  have hmon : minMonNCABPSize F 3 (pPoly F) = 9 := by
    refine le_antisymm (Nat.sInf_le ⟨B9, hB9_mon, hB9_eval, hB9_sz⟩) (le_csInf ⟨9, B9, hB9_mon, hB9_eval, hB9_sz⟩ ?_)
    rintro s ⟨B, hB, hev, rfl⟩; exact pPoly_monotone_size_ge_nine_of_smul hB zero_lt_one (by simpa using hev)
  let B8 := restrictFromH (hWeakMonABP8 F)
  have hB8_eval : B8.evalPoly = pPoly F := restrictFromH_evalPoly (hWeakMonABP8_evalPoly F)
  have hr1_ge : 3 ≤ (nisanMat (pPoly F) 3 1).rank := by
    let φ : Fin 3 → (Fin 1 → Fin 4) := fun r _ => ⟨r.val, by omega⟩
    let ψ : Fin 3 → (Fin 2 → Fin 4) := ![ ![0, 0], ![0, 1], ![1, 0] ]
    refine rank_ge_three_of_submatrix _ φ ψ ?_
    have hsub : (nisanMat (pPoly F) 3 1).submatrix φ ψ = !![1, 0, 1; 0, 1, 0; 0, 1, 1] := by
      ext r c; rw [Matrix.submatrix_apply, nisanMat, list_ofFn_1, list_ofFn_2]
      fin_cases r <;> fin_cases c <;> simp [φ, ψ, ncCoeff_pPoly_triple, hMat, vecA, vecB, vecC]
    rw [hsub, Matrix.det_fin_three]; norm_num
  have hr2_ge : 3 ≤ (nisanMat (pPoly F) 3 2).rank := by
    let φ : Fin 3 → (Fin 2 → Fin 4) := ![ ![0, 0], ![1, 0], ![3, 1] ]
    let ψ : Fin 3 → (Fin 1 → Fin 4) := fun c _ => ⟨c.val, by omega⟩
    refine rank_ge_three_of_submatrix _ φ ψ ?_
    have hsub : (nisanMat (pPoly F) 3 2).submatrix φ ψ = !![1, 0, 1; 0, 1, 0; 0, 0, (1 / 2 : F)] := by
      ext r c; rw [Matrix.submatrix_apply, nisanMat, list_ofFn_2, list_ofFn_1]
      fin_cases r <;> fin_cases c <;> simp [φ, ψ, ncCoeff_pPoly_triple, hMat, vecA, vecB, vecC, vecD]
    rw [hsub, Matrix.det_fin_three]; norm_num
  have hr0 := nisanMat_rank_zero_eq_one_of_ne_zero (pPoly_isHomog F) (pPoly_ne_zero F)
  have hr3 := nisanMat_rank_deg_eq_one_of_ne_zero (pPoly_isHomog F) (pPoly_ne_zero F)
  have hr1_eq : (nisanMat (pPoly F) 3 1).rank = 3 := by
    have hle := nisan91_abp_width_ge_rank B8 hB8_eval ⟨1, by omega⟩
    change (nisanMat (pPoly F) 3 1).rank ≤ B8.width ⟨1, by omega⟩ at hle
    rw [show B8.width ⟨1, by omega⟩ = 3 from rfl] at hle; omega
  have hr2_eq : (nisanMat (pPoly F) 3 2).rank = 3 := by
    have hle := nisan91_abp_width_ge_rank B8 hB8_eval ⟨2, by omega⟩
    change (nisanMat (pPoly F) 3 2).rank ≤ B8.width ⟨2, by omega⟩ at hle
    rw [show B8.width ⟨2, by omega⟩ = 3 from rfl] at hle; omega
  have hmin : minNCABPSize F 3 (pPoly F) = 8 := by
    rw [minNCABPSize_eq_sum_ranks F (pPoly_isHomog F), Fin.sum_univ_four]
    change (nisanMat (pPoly F) 3 0).rank + (nisanMat (pPoly F) 3 1).rank +
      (nisanMat (pPoly F) 3 2).rank + (nisanMat (pPoly F) 3 3).rank = 8; rw [hr0, hr1_eq, hr2_eq, hr3]
  have hnn_sum : ∑ k : Fin 4, nonnegRank (nisanMat (pPoly F) 3 k.val) = 8 := by
    have hge : 8 ≤ ∑ k : Fin 4, nonnegRank (nisanMat (pPoly F) 3 k.val) := by
      rw [← hmin, minNCABPSize_eq_sum_ranks F (pPoly_isHomog F)]
      exact Finset.sum_le_sum fun k _ => matrix_rank_le_nonnegRank _ (fun _ _ => pPoly_nonneg F _)
    have hnn1 := pPoly_layer_nonnegRank_le_three F (le_refl 1) (by omega)
    have hnn2 := pPoly_layer_nonnegRank_le_three F (by omega) (le_refl 2)
    have h0 := nonnegRank_eq_rank_of_rank_le_two (nisanMat (pPoly F) 3 0) (fun _ _ => pPoly_nonneg F _) (by omega)
    have h3 := nonnegRank_eq_rank_of_rank_le_two (nisanMat (pPoly F) 3 3) (fun _ _ => pPoly_nonneg F _) (by omega)
    rw [Fin.sum_univ_four] at hge ⊢
    change 8 ≤ nonnegRank (nisanMat (pPoly F) 3 0) + nonnegRank (nisanMat (pPoly F) 3 1) +
      nonnegRank (nisanMat (pPoly F) 3 2) + nonnegRank (nisanMat (pPoly F) 3 3) at hge
    change nonnegRank (nisanMat (pPoly F) 3 0) + nonnegRank (nisanMat (pPoly F) 3 1) +
      nonnegRank (nisanMat (pPoly F) 3 2) + nonnegRank (nisanMat (pPoly F) 3 3) = 8
    rw [h0, hr0, h3, hr3] at hge ⊢; omega
  exact ⟨hnn_sum, hmin, hmon⟩

private theorem pPoly_weaklyMonotone_restrict (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : IsWeaklyMonotoneNCABP (restrictFromH (hWeakMonABP8 F)) := by
  intro q w hpath
  rw [restrictFromH_evalPoly (hWeakMonABP8_evalPoly F), list_ofFn_3, ncCoeff_pPoly_triple]
  have hs1 := hpath.2.2 1 (by omega)
  dsimp only [restrictFromH] at hs1; simp only [Nat.one_ne_zero, ↓reduceIte] at hs1
  rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl] at hs1
  by_cases hj : (w 1).val < 2
  · simp only [hj, ↓reduceDIte] at hs1 ⊢
    let w' : Fin 3 → Fin 10 := ![xVar (w 0), yVar ⟨(w 1).val, hj⟩, zVar (w 2)]
    have hpath' : ncAbpPathNonzero (hWeakMonABP8 F) q w' := by
      refine ⟨hpath.1, hpath.2.1, fun k hk => ?_⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have hs0 := hpath.2.2 0 (by omega)
        dsimp only [restrictFromH] at hs0; simp only [↓reduceIte] at hs0; exact hs0
      · change (hWeakMonABP8 F).edge 1 (by omega) (yVar ⟨(w 1).val, hj⟩) _ _ ≠ 0; exact hs1
      · have hs2 := hpath.2.2 2 (by omega); dsimp only [restrictFromH] at hs2
        simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte] at hs2; exact hs2
    have hnz := hWeakMonABP8_isWeaklyMonotone F q w' hpath'
    have hwL' : List.ofFn w' = [xVar (w 0), yVar ⟨(w 1).val, hj⟩, zVar (w 2)] := by simp [w']
    rw [hWeakMonABP8_evalPoly, hwL', ncCoeff_hPoly_xyz] at hnz; exact hnz
  · simp only [hj, ↓reduceDIte] at hs1; exact False.elim (hs1 rfl)

/-- **`[TR19-100-E3]` Weakly Monotone Witness on `pPoly F` (`4` variables):**
Over every linearly ordered field `F`, `minWeakMonNCABPSize F 3 (pPoly F) = 8`. -/
theorem tr19100_e3_pPoly_weaklyMonotone_size_8 (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : minWeakMonNCABPSize F 3 (pPoly F) = 8 := by
  let B8 := restrictFromH (hWeakMonABP8 F)
  refine le_antisymm
    (Nat.sInf_le ⟨B8, pPoly_weaklyMonotone_restrict F,
      restrictFromH_evalPoly (hWeakMonABP8_evalPoly F), hWeakMonABP8_totalSize F⟩)
    (le_csInf ⟨8, B8, pPoly_weaklyMonotone_restrict F,
      restrictFromH_evalPoly (hWeakMonABP8_evalPoly F), hWeakMonABP8_totalSize F⟩ ?_)
  rintro s ⟨B, _, hev, rfl⟩
  rw [← (thm6_four_var_monotone_vs_nonneg_rank_sep F).2.1, minNCABPSize_eq_sum_ranks F (pPoly_isHomog F)]
  exact nisan91_abp_size_ge_sum_ranks B hev

/-! ## Section 3: Arbitrary-Variable / Arbitrary-Degree Amplification (`Corollary 1`) -/

/-- Block variable embedding `(j, k) ↦ 4 * j + k` from `n` disjoint `4`-variable blocks
into `Fin (4 * n)`. -/
def blockVar (n : Nat) (j : Fin n) (k : Fin 4) : Fin (4 * n) :=
  ⟨4 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩

/-- Recover block index `a / 4` from `a : Fin (4 * n)`. -/
def blockOf (n : Nat) (a : Fin (4 * n)) : Fin n :=
  ⟨a.val / 4, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using a.isLt)⟩

/-- Recover within-block coordinate `a % 4` from `a : Fin (4 * n)`. -/
def varOf (n : Nat) (a : Fin (4 * n)) : Fin 4 :=
  ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩

@[simp] private theorem blockOf_blockVar (n : Nat) (j : Fin n) (k : Fin 4) :
    blockOf n (blockVar n j k) = j := Fin.ext (by dsimp [blockOf, blockVar]; have := k.isLt; omega)

@[simp] private theorem varOf_blockVar (n : Nat) (j : Fin n) (k : Fin 4) :
    varOf n (blockVar n j k) = k := Fin.ext (by dsimp [varOf, blockVar]; have := k.isLt; omega)

@[simp] private theorem blockVar_blockOf_varOf (n : Nat) (a : Fin (4 * n)) :
    blockVar n (blockOf n a) (varOf n a) = a := Fin.ext (by dsimp [blockVar, blockOf, varOf]; omega)

private theorem blockVar_inj {n : Nat} {j₁ j₂ : Fin n} {k₁ k₂ : Fin 4}
    (h : blockVar n j₁ k₁ = blockVar n j₂ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hj := congrArg (blockOf n) h; have hk := congrArg (varOf n) h
  simp only [blockOf_blockVar, varOf_blockVar] at hj hk; exact ⟨hj, hk⟩

private theorem blockVar_injective (n : Nat) (j : Fin n) :
    Function.Injective (blockVar n j) := fun _ _ h => (blockVar_inj h).2

/-- Algebra homomorphism `ncRename σ : NCPoly F n₁ →ₐ[F] NCPoly F n₂` induced by renaming
non-commuting variables along `σ : Fin n₁ → Fin n₂`. -/
noncomputable def ncRename {F : Type*} [CommSemiring F] {n₁ n₂ : Nat} (σ : Fin n₁ → Fin n₂) :
    NCPoly F n₁ →ₐ[F] NCPoly F n₂ :=
  MonoidAlgebra.lift F (NCPoly F n₂) (FreeMonoid (Fin n₁))
    (FreeMonoid.lift (fun i => ncVar F (σ i)))

private theorem ncMonomial_eq_smul {F : Type*} [CommSemiring F] {n : Nat}
    (u : List (Fin n)) (c : F) : ncMonomial u c = c • ncMonomial u 1 := by
  apply ncCoeff_ext; intro w; simp only [ncCoeff_smul, ncCoeff_ncMonomial]; split_ifs <;> simp

private theorem ncRename_ncMonomial_one {F : Type*} [CommSemiring F] {n₁ n₂ : Nat}
    (σ : Fin n₁ → Fin n₂) : ∀ u : List (Fin n₁),
    ncRename σ (ncMonomial u (1 : F)) = ncMonomial (u.map σ) (1 : F)
  | [] => by rw [show ncMonomial ([] : List (Fin n₁)) (1 : F) = 1 from rfl, map_one, List.map_nil]; rfl
  | a :: t => by
      have hsplit : ncMonomial (a :: t) (1 : F) = ncVar F a * ncMonomial t (1 : F) := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      have hsplit2 : ncMonomial (σ a :: t.map σ) (1 : F) = ncVar F (σ a) * ncMonomial (t.map σ) (1 : F) := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      have hva : ncRename σ (ncVar F a) = ncVar F (σ a) := by simp [ncRename, ncVar, ncMonomial]
      rw [hsplit, map_mul, hva, ncRename_ncMonomial_one σ t, List.map_cons, hsplit2]

/-- `ncRename σ` sends `ncMonomial u c` to `ncMonomial (u.map σ) c`. -/
theorem ncRename_ncMonomial {F : Type*} [CommSemiring F] {n₁ n₂ : Nat} (σ : Fin n₁ → Fin n₂)
    (u : List (Fin n₁)) (c : F) : ncRename σ (ncMonomial u c) = ncMonomial (u.map σ) c := by
  rw [ncMonomial_eq_smul, map_smul, ncRename_ncMonomial_one, ← ncMonomial_eq_smul]

/-- Every homogeneous degree-`d` non-commutative polynomial equals the finite sum of its
degree-`d` monomials. -/
theorem eq_sum_ncMonomial_of_isHomog {F : Type*} [Semiring F] {n d : Nat} {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) : f = ∑ u : Fin d → Fin n, ncMonomial (List.ofFn u) (ncCoeff (List.ofFn u) f) := by
  refine eq_of_isHomog_of_ncCoeff_ofFn hf
    (isHomogNCPoly_sum Finset.univ _ fun u _ => by
      simpa using isHomogNCPoly_ncMonomial (List.ofFn u) (ncCoeff (List.ofFn u) f)) ?_
  intro w; rw [ncCoeff_sum, Finset.sum_eq_single w]
  · simp
  · intro u _ hu; simp [show List.ofFn u ≠ List.ofFn w from fun h => hu (List.ofFn_injective h)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Homogeneity is preserved by polynomial multiplication (`deg f + deg g`). -/
theorem isHomogNCPoly_mul {F : Type*} [Semiring F] {n d₁ d₂ : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) : IsHomogNCPoly (d₁ + d₂) (f * g) := by
  intro w hw; rw [ncCoeff_mul] at hw
  have hex : ∃ k : Fin (w.length + 1), ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val) g ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (Finset.sum_eq_zero fun k _ => hall k)
  obtain ⟨k, hk⟩ := hex
  have h1 := hf _ (left_ne_zero_of_mul hk); have h2 := hg _ (right_ne_zero_of_mul hk)
  rw [List.length_take] at h1; rw [List.length_drop] at h2; omega

/-- Homogeneity is preserved by powers `f ^ m` (`deg f * m`). -/
theorem isHomogNCPoly_pow {F : Type*} [Semiring F] {n d : Nat} {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) : ∀ m : Nat, IsHomogNCPoly (d * m) (f ^ m)
  | 0 => fun w hw => by
      rw [pow_zero] at hw; have h1 : (1 : NCPoly F n) = ncConst 1 := rfl; rw [h1, ncCoeff_ncConst] at hw
      split_ifs at hw with h <;> [simp [h]; exact absurd rfl hw]
  | m + 1 => by rw [pow_succ, Nat.mul_succ]; exact isHomogNCPoly_mul (isHomogNCPoly_pow hf m) hf

/-- Nonnegativity of word coefficients is preserved under `NCPoly` multiplication. -/
theorem ncCoeff_mul_nonneg {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n : Nat} {f g : NCPoly F n} (hf : ∀ w, 0 ≤ ncCoeff w f) (hg : ∀ w, 0 ≤ ncCoeff w g)
    (w : List (Fin n)) : 0 ≤ ncCoeff w (f * g) := by
  rw [ncCoeff_mul]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hf _) (hg _)

/-- Nonnegativity of word coefficients is preserved under `NCPoly` powers. -/
theorem ncCoeff_pow_nonneg {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n : Nat} {f : NCPoly F n} (hf : ∀ w, 0 ≤ ncCoeff w f) :
    ∀ m (w : List (Fin n)), 0 ≤ ncCoeff w (f ^ m)
  | 0, w => by
      have h1 : (1 : NCPoly F n) = ncConst 1 := rfl; rw [pow_zero, h1, ncCoeff_ncConst]
      split_ifs <;> [exact zero_le_one; exact le_rfl]
  | m + 1, w => by rw [pow_succ]; exact ncCoeff_mul_nonneg (ncCoeff_pow_nonneg hf m) hf w

/-- Multiplicative splitting of homogeneous product coefficients `ncCoeff (u ++ v) (f * g)`. -/
theorem ncCoeff_homog_mul {F : Type*} [Semiring F] {n d₁ d₂ : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g)
    {u v : List (Fin n)} (hu : u.length = d₁) (hv : v.length = d₂) :
    ncCoeff (u ++ v) (f * g) = ncCoeff u f * ncCoeff v g := by
  rw [ncCoeff_mul, Finset.sum_eq_single ⟨d₁, by simp [hu]⟩]
  · simp [hu]
  · intro k _ hk
    by_cases hklt : k.val < d₁
    · have hz : ncCoeff ((u ++ v).take k.val) f = 0 := by
        by_contra hnz; have := hf _ hnz; simp [hu] at this; omega
      rw [hz, zero_mul]
    · have hz : ncCoeff ((u ++ v).drop k.val) g = 0 := by
        by_contra hnz; have := hg _ hnz
        have hk_lt : k.val < d₁ + d₂ + 1 := lt_of_lt_of_eq k.isLt (by simp [hu, hv])
        simp only [List.length_drop, List.length_append, hu, hv] at this
        exact hk (Fin.ext (by dsimp only; omega))
      rw [hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Repeat a word `w` `k` times by right-concatenation. -/
def repWord {n : Nat} : Nat → List (Fin n) → List (Fin n)
  | 0, _ => []
  | k + 1, w => repWord k w ++ w

private theorem repWord_length {n : Nat} (k : Nat) (w : List (Fin n)) :
    (repWord k w).length = k * w.length := by
  induction k with | zero => simp [repWord] | succ k ih => simp [repWord, ih, Nat.succ_mul]

@[simp] private theorem repWord_zero_length (t : Nat) :
    (repWord t [(0 : Fin 4), 0, 0]).length = 3 * t := by simp [repWord_length, Nat.mul_comm]

private theorem map_repWord {n₁ n₂ : Nat} (σ : Fin n₁ → Fin n₂) (k : Nat) (w : List (Fin n₁)) :
    (repWord k w).map σ = repWord k (w.map σ) := by induction k with | zero => rfl | succ k ih => simp [repWord, ih]

private theorem ncCoeff_homog_pow_repWord {F : Type*} [Semiring F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) {w : List (Fin n)} (hw : w.length = d) :
    ∀ k : Nat, ncCoeff (repWord k w) (f ^ k) = (ncCoeff w f) ^ k
  | 0 => by have h1 : (1 : NCPoly F n) = ncConst 1 := rfl; simp [repWord, h1]
  | k + 1 => by rw [pow_succ, pow_succ, repWord, ncCoeff_homog_mul (isHomogNCPoly_pow hf k) hf
      (by simp [repWord_length, hw, Nat.mul_comm]) hw, ncCoeff_homog_pow_repWord hf hw k]

private theorem isHomogNCPoly_ncRename {F : Type*} [CommSemiring F] {n₁ n₂ d : Nat}
    (σ : Fin n₁ → Fin n₂) {f : NCPoly F n₁} (hf : IsHomogNCPoly d f) : IsHomogNCPoly d (ncRename σ f) := by
  rw [eq_sum_ncMonomial_of_isHomog hf, map_sum]; refine isHomogNCPoly_sum Finset.univ _ fun u _ => ?_
  rw [ncRename_ncMonomial]; simpa using isHomogNCPoly_ncMonomial ((List.ofFn u).map σ) _

private theorem ncCoeff_ncRename_eq_zero_of_not_range {F : Type*} [CommSemiring F]
    {n₁ n₂ d : Nat} (σ : Fin n₁ → Fin n₂) {f : NCPoly F n₁} (hf : IsHomogNCPoly d f)
    {w : List (Fin n₂)} {a : Fin n₂} (ha : a ∈ w) (hnot : ∀ i : Fin n₁, σ i ≠ a) : ncCoeff w (ncRename σ f) = 0 := by
  rw [eq_sum_ncMonomial_of_isHomog hf, map_sum, ncCoeff_sum]; refine Finset.sum_eq_zero fun u _ => ?_
  rw [ncRename_ncMonomial, ncCoeff_ncMonomial]; split_ifs with h
  · exfalso; rw [← h] at ha; rcases List.mem_map.mp ha with ⟨i, _, hi⟩; exact hnot i hi
  · rfl

private theorem ncCoeff_ncRename_map {F : Type*} [CommSemiring F] {n₁ n₂ d : Nat}
    {σ : Fin n₁ → Fin n₂} (hσ : Function.Injective σ) {f : NCPoly F n₁} (hf : IsHomogNCPoly d f)
    (u : List (Fin n₁)) : ncCoeff (u.map σ) (ncRename σ f) = ncCoeff u f := by
  by_cases hlen : u.length = d
  · subst hlen; let u₀ : Fin u.length → Fin n₁ := fun t => u[t]; have hu : u = List.ofFn u₀ := by simp [u₀]
    nth_rw 1 [hu, eq_sum_ncMonomial_of_isHomog hf]; rw [map_sum, ncCoeff_sum, Finset.sum_eq_single u₀]
    · rw [ncRename_ncMonomial, ncCoeff_ncMonomial]; simp only [↓reduceIte, ← hu]
    · intro v _ hv; rw [ncRename_ncMonomial, ncCoeff_ncMonomial, ite_eq_right_iff]
      intro h; exact absurd (List.ofFn_injective ((List.map_injective_iff.mpr hσ) h)) hv
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have h1 : ncCoeff (u.map σ) (ncRename σ f) = 0 := by
      by_contra hnz; have hl := isHomogNCPoly_ncRename σ hf _ hnz; simp at hl; exact hlen hl
    have h2 : ncCoeff u f = 0 := by by_contra hnz; exact hlen (hf _ hnz)
    rw [h1, h2]

/-- Single `4`-variable block `pPolyBlock F n j := ncRename (blockVar n j) (pPoly F)`. -/
noncomputable def pPolyBlock (F : Type) [Field F] (n : Nat) (j : Fin n) : NCPoly F (4 * n) :=
  ncRename (blockVar n j) (pPoly F)

/-- Amplified `4n`-variable, degree-`3m` block-sum polynomial
`qPoly F m n = ∑ j : Fin n, (pPolyBlock F n j) ^ m` from `Corollary 1` of TR19-100. -/
noncomputable def qPoly (F : Type) [Field F] (m n : Nat) : NCPoly F (4 * n) :=
  ∑ j : Fin n, pPolyBlock F n j ^ m

/-- `qPoly F m n` is homogeneous of degree `3 * m`. -/
theorem qPoly_isHomog (F : Type) [Field F] (m n : Nat) : IsHomogNCPoly (3 * m) (qPoly F m n) :=
  isHomogNCPoly_sum Finset.univ _ fun _ _ => isHomogNCPoly_pow (isHomogNCPoly_ncRename _ (pPoly_isHomog F)) m

/-- Every coefficient of `qPoly F m n` is nonnegative over any linearly ordered field `F`. -/
theorem qPoly_nonneg (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (m n : Nat) (w : List (Fin (4 * n))) :
    0 ≤ ncCoeff w (qPoly F m n) := by
  rw [qPoly, ncCoeff_sum]; refine Finset.sum_nonneg fun j _ => ncCoeff_pow_nonneg (fun u => ?_) m w
  by_cases hlen : u.length = 3
  · rw [pPolyBlock]
    by_cases hblk : ∃ a ∈ u, blockOf n a ≠ j
    · obtain ⟨a, ha, hne⟩ := hblk
      rw [ncCoeff_ncRename_eq_zero_of_not_range _ (pPoly_isHomog F) ha (fun i hi => by
        apply hne; rw [← hi]; exact blockOf_blockVar n j i)]
    · push Not at hblk
      have hu : u = (u.map (varOf n)).map (blockVar n j) := by
        apply List.ext_getElem; · simp
        · intro s hs _; simp only [List.getElem_map]
          have hmem : u[s] ∈ u := List.getElem_mem hs
          exact (by rw [← hblk _ hmem, blockVar_blockOf_varOf] : u[s] = blockVar n j (varOf n u[s]))
      rw [hu, ncCoeff_ncRename_map (blockVar_injective n j) (pPoly_isHomog F)]; exact pPoly_nonneg F _
  · have h0 : ncCoeff u (pPolyBlock F n j) = 0 := by
      by_contra hnz; exact hlen (isHomogNCPoly_ncRename _ (pPoly_isHomog F) u hnz)
    rw [h0]

/-- Coefficient formula for `qPoly F m n` on any nonempty word inside block `j` (`1 ≤ m`). -/
theorem ncCoeff_qPoly_map_block {F : Type} [Field F] {m n : Nat} (_hm : 1 ≤ m) (j : Fin n) {u : List (Fin 4)}
    (hu : u ≠ []) : ncCoeff (u.map (blockVar n j)) (qPoly F m n) = ncCoeff u (pPoly F ^ m) := by
  rcases List.exists_cons_of_ne_nil hu with ⟨a₀, t, hat⟩
  have hmem : blockVar n j a₀ ∈ u.map (blockVar n j) := by rw [hat]; exact List.mem_cons_self
  rw [qPoly, ncCoeff_sum, Finset.sum_eq_single j]
  · rw [pPolyBlock, ← map_pow, ncCoeff_ncRename_map (blockVar_injective n j) (isHomogNCPoly_pow (pPoly_isHomog F) m)]
  · intro j' _ hjne
    rw [pPolyBlock, ← map_pow, ncCoeff_ncRename_eq_zero_of_not_range _ (isHomogNCPoly_pow (pPoly_isHomog F) m) hmem]
    intro i hi; exact hjne (blockVar_inj hi).1
  · intro hmemj; exact absurd (Finset.mem_univ _) hmemj

/-- Any word containing variables from two distinct blocks has zero coefficient in `qPoly F m n`. -/
theorem ncCoeff_qPoly_mixed_eq_zero {F : Type} [Field F] (m n : Nat) {w : List (Fin (4 * n))} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) {a₁ a₂ : Fin (4 * n)} (ha₁ : a₁ ∈ w) (ha₂ : a₂ ∈ w)
    (hb₁ : blockOf n a₁ = j₁) (hb₂ : blockOf n a₂ = j₂) : ncCoeff w (qPoly F m n) = 0 := by
  rw [qPoly, ncCoeff_sum]; refine Finset.sum_eq_zero fun j _ => ?_; rw [pPolyBlock, ← map_pow]
  by_cases hj1 : j = j₁
  · subst hj1; exact ncCoeff_ncRename_eq_zero_of_not_range _ (isHomogNCPoly_pow (pPoly_isHomog F) m) ha₂
      fun i hi => by apply hne; rw [← hb₂, ← hi, blockOf_blockVar]
  · exact ncCoeff_ncRename_eq_zero_of_not_range _ (isHomogNCPoly_pow (pPoly_isHomog F) m) ha₁
      fun i hi => by apply hj1; rw [← hb₁, ← hi, blockOf_blockVar]

/-- `qPoly F m n` is nonzero whenever `1 ≤ m` and `1 ≤ n`. -/
theorem qPoly_ne_zero (F : Type) [Field F] {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) : qPoly F m n ≠ 0 := by
  intro hz
  have h1 : (repWord m [(0 : Fin 4), 0, 0]).length = 3 * m := by simp [Nat.mul_comm]
  have hne : repWord m [(0 : Fin 4), 0, 0] ≠ [] := by
    intro hnil; have := congrArg List.length hnil; rw [h1] at this; simp at this; omega
  have hc := congrArg (ncCoeff ((repWord m [(0 : Fin 4), 0, 0]).map (blockVar n ⟨0, hn⟩))) hz
  rw [ncCoeff_qPoly_map_block hm ⟨0, hn⟩ hne, ncCoeff_zero,
    ncCoeff_homog_pow_repWord (pPoly_isHomog F) rfl, ncCoeff_pPoly_triple] at hc
  simp [hMat, vecA] at hc

-- Degree cast helper for `NCABP`.
private def castDegNCABP {F : Type*} {n d₁ d₂ : Nat} (hd : d₁ = d₂) (B : NCABP F n d₁) : NCABP F n d₂ := hd ▸ B
private theorem castDegNCABP_width {F : Type*} {n d₁ d₂ : Nat} (hd : d₁ = d₂) (B : NCABP F n d₁)
    (k : Fin (d₂ + 1)) : (castDegNCABP hd B).width k = B.width ⟨k.val, by omega⟩ := by subst hd; rfl
private theorem castDegNCABP_totalSize {F : Type*} {n d₁ d₂ : Nat} (hd : d₁ = d₂) (B : NCABP F n d₁) :
    (castDegNCABP hd B).totalSize = B.totalSize := by subst hd; rfl
private theorem castDegNCABP_evalPoly {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (hd : d₁ = d₂) (B : NCABP F n d₁) :
    (castDegNCABP hd B).evalPoly = B.evalPoly := by subst hd; rfl
private theorem castDegNCABP_isMonotone {F : Type*} [Semiring F] [LE F] {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    {B : NCABP F n d₁} (hB : IsMonotoneNCABP B) : IsMonotoneNCABP (castDegNCABP hd B) := by subst hd; exact hB
private theorem castDegNCABP_isWeaklyMonotone {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    {B : NCABP F n d₁} (hB : IsWeaklyMonotoneNCABP B) :
    IsWeaklyMonotoneNCABP (castDegNCABP hd B) := by subst hd; exact hB
private theorem dep_fin_val_eq' {α : Type*} {w : α → Nat} {f : ∀ a, Fin (w a)} {a b : α} (h : a = b) :
    (f a).val = (f b).val := by subst h; rfl

private theorem ncabp_edge_congr' {F : Type*} {n d : Nat} (B : NCABP F n d)
    {k₁ k₂ : Nat} (hk₁ : k₁ < d) (hk₂ : k₂ < d) (hk : k₁ = k₂) {a₁ a₂ : Fin n} (ha : a₁ = a₂)
    {p₁ : Fin (B.width ⟨k₁, Nat.lt_succ_of_lt hk₁⟩)} {p₂ : Fin (B.width ⟨k₂, Nat.lt_succ_of_lt hk₂⟩)}
    (hp : p₁.val = p₂.val) {q₁ : Fin (B.width ⟨k₁ + 1, Nat.succ_lt_succ hk₁⟩)}
    {q₂ : Fin (B.width ⟨k₂ + 1, Nat.succ_lt_succ hk₂⟩)} (hq : q₁.val = q₂.val) :
    B.edge k₁ hk₁ a₁ p₁ q₁ = B.edge k₂ hk₂ a₂ p₂ q₂ := by
  subst hk; subst ha; have := Fin.ext hp; have := Fin.ext hq; subst_vars; rfl

-- Gluing preserves `IsWeaklyMonotoneNCABP` when endpoints have width `1` and weights `1`.
private theorem isWeaklyMonotoneNCABP_glue {F : Type*} [Field F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {L : NCABP F n i} {R : NCABP F n j}
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    (hwL : L.width ⟨i, Nat.lt_succ_self i⟩ = 1)
    (hfL : ∀ q, L.final q = 1) (hiR : ∀ q, R.init q = 1)
    (hL : IsWeaklyMonotoneNCABP L) (hR : IsWeaklyMonotoneNCABP R) :
    IsWeaklyMonotoneNCABP (glueNCABP hi hj L R hw) := by
  intro q w hpath
  let wu : Fin i → Fin n := fun t => w ⟨t.val, by omega⟩; let wv : Fin j → Fin n := fun t => w ⟨i + t.val, by omega⟩
  have hw_app : List.ofFn w = List.ofFn wu ++ List.ofFn wv := by
    apply List.ext_getElem; · simp
    · intro t ht1 _; simp only [List.length_ofFn] at ht1
      by_cases ht : t < i
      · simp [wu, List.getElem_append_left, ht]
      · rw [List.getElem_append_right (by simp [Nat.le_of_not_lt ht])]; simp [wv, show i + (t - i) = t by omega]
  let qL : ∀ k : Fin (i + 1), Fin (L.width k) := fun k =>
    Fin.cast (by simp [glueNCABP, Nat.le_of_lt_succ k.isLt]) (q ⟨k.val, by omega⟩)
  let qR : ∀ k : Fin (j + 1), Fin (R.width k) := fun k =>
    if hk0 : k.val = 0 then Fin.cast (congrArg R.width (Fin.ext hk0.symm)) (Fin.cast hw (qL ⟨i, Nat.lt_succ_self i⟩))
    else Fin.cast (by simp [glueNCABP, show ¬ (i + k.val ≤ i) by omega, show i + k.val - i = k.val by omega])
      (q ⟨i + k.val, by omega⟩)
  have hpathL : ncAbpPathNonzero L qL wu := by
    refine ⟨hpath.1, by rw [hfL]; exact one_ne_zero, fun k hk => ?_⟩
    have hs := hpath.2.2 k (by omega)
    dsimp only [glueNCABP] at hs; rw [dite_eq_left_of_eq_true (eq_true (show k + 1 ≤ i by omega))] at hs
    exact (ncabp_edge_congr' L (by omega) hk rfl rfl rfl rfl).symm ▸ hs
  have hpathR : ncAbpPathNonzero R qR wv := by
    refine ⟨by rw [hiR]; exact one_ne_zero, ?_, fun k hk => ?_⟩
    · have hqR_last : qR ⟨j, Nat.lt_succ_self j⟩ = Fin.cast
          (by simp [glueNCABP, show ¬ (i + j ≤ i) by omega, show i + j - i = j by omega])
          (q ⟨i + j, Nat.lt_succ_self (i + j)⟩) := by
        dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false (Nat.ne_of_gt hj))]
      rw [hqR_last]; exact hpath.2.1
    · by_cases hk0 : k = 0
      · subst hk0; have hs := hpath.2.2 i (by omega); dsimp only [glueNCABP] at hs
        rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i + 1 ≤ i))),
          dite_eq_left_of_eq_true (eq_true rfl)] at hs
        have hq0 : (Fin.cast hw (Fin.cast (by simp [glueNCABP]) (q ⟨i, by omega⟩))).val =
            (qR ⟨0, Nat.zero_lt_succ j⟩).val := by simp [qR, qL]
        have hq1 : (Fin.cast (by simp [glueNCABP, show ¬ (i + 1 ≤ i) by omega, show i + 1 - i = 1 by omega])
            (q ⟨i + 1, by omega⟩) : Fin (R.width ⟨1, Nat.succ_lt_succ hk⟩)).val =
            (qR ⟨1, Nat.succ_lt_succ hk⟩).val := by
          dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false Nat.one_ne_zero)]
        exact (ncabp_edge_congr' R (by omega) hk rfl rfl hq0 hq1) ▸ right_ne_zero_of_mul hs
      · have hs := hpath.2.2 (i + k) (by omega); dsimp only [glueNCABP] at hs
        rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i + k + 1 ≤ i))),
          dite_eq_right_of_eq_false (eq_false (by omega : i + k ≠ i))] at hs
        have hpv : (Fin.cast (by simp [glueNCABP, show ¬ (i + k ≤ i) by omega])
            (q ⟨i + k, by omega⟩) : Fin (R.width ⟨i + k - i, by omega⟩)).val =
            (qR ⟨k, Nat.lt_succ_of_lt hk⟩).val := by
          dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false hk0)]; rfl
        have hqv : (Fin.cast (by
              dsimp only [glueNCABP]; rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i + k + 1 ≤ i)))]
              exact congrArg R.width (Fin.ext (by dsimp only; omega)))
            (q ⟨i + k + 1, by omega⟩) : Fin (R.width ⟨i + k - i + 1, by omega⟩)).val =
            (qR ⟨k + 1, Nat.succ_lt_succ hk⟩).val := by
          dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k))]
          exact dep_fin_val_eq' (f := q) (Fin.ext (Nat.add_assoc i k 1))
        exact (ncabp_edge_congr' R (by omega) hk (by omega) rfl hpv hqv) ▸ hs
  rw [glueNCABP_evalPoly_eq_mul hi hj L R hw hwL hfL hiR, hw_app,
    ncCoeff_homog_mul L.evalPoly_isHomog R.evalPoly_isHomog (by simp) (by simp)]
  exact mul_ne_zero (hL qL wu hpathL) (hR qR wv hpathR)

private def glueChainStep {F : Type*} [Semiring F] {v : Nat}
    (B : NCABP F v 3) (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1)
    {d : Nat} (hd : 1 ≤ d) (prev : { P : NCABP F v d // P.width ⟨0, by omega⟩ = 1 ∧ P.width ⟨d, by omega⟩ = 1 }) :
    { P' : NCABP F v (d + 3) // P'.width ⟨0, by omega⟩ = 1 ∧ P'.width ⟨d + 3, by omega⟩ = 1 } :=
  ⟨glueNCABP hd (by omega : 1 ≤ 3) prev.1 B (prev.2.2.trans hw0.symm),
    by dsimp only [glueNCABP]; rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _))]; exact prev.2.1,
    by dsimp only [glueNCABP]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
       rw [show (⟨d + 3 - d, by omega⟩ : Fin 4) = ⟨3, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hw3⟩

private def chainPowerAuxData {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) :
    (k : Nat) → { B' : NCABP F v (3 * (k + 1)) // B'.width ⟨0, by omega⟩ = 1 ∧ B'.width ⟨3 * (k + 1), by omega⟩ = 1 } :=
  Nat.rec ⟨B, hw0, hw3⟩ fun k prev => glueChainStep B hw0 hw3 (by omega) prev

private def chainPowerAux {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (k : Nat) :
    NCABP F v (3 * (k + 1)) := (chainPowerAuxData B hw0 hw3 k).1
private theorem chainPowerAux_width_zero {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (k : Nat) :
    (chainPowerAux B hw0 hw3 k).width ⟨0, by omega⟩ = 1 := (chainPowerAuxData B hw0 hw3 k).2.1
private theorem chainPowerAux_width_last {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (k : Nat) :
    (chainPowerAux B hw0 hw3 k).width ⟨3 * (k + 1), by omega⟩ = 1 := (chainPowerAuxData B hw0 hw3 k).2.2
private theorem chainPowerAux_init_one {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (hinit : ∀ q, B.init q = 1) :
    ∀ (k : Nat) q, (chainPowerAux B hw0 hw3 k).init q = 1
  | 0, q => hinit q
  | k + 1, _ => chainPowerAux_init_one B hw0 hw3 hinit k _
private theorem chainPowerAux_final_one {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (hfin : ∀ q, B.final q = 1) :
    ∀ (k : Nat) q, (chainPowerAux B hw0 hw3 k).final q = 1
  | 0, q => hfin q
  | _ + 1, _ => hfin _
private theorem chainPowerAux_totalSize {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) :
    ∀ k : Nat, (chainPowerAux B hw0 hw3 k).totalSize + k = (k + 1) * B.totalSize
  | 0 => by change B.totalSize + 0 = (0 + 1) * B.totalSize; omega
  | k + 1 => by
      have ih := chainPowerAux_totalSize B hw0 hw3 k
      have hg := glueNCABP_totalSize (by omega : 1 ≤ 3 * (k + 1)) (by omega : 1 ≤ 3)
        (chainPowerAux B hw0 hw3 k) B ((chainPowerAux_width_last B hw0 hw3 k).trans hw0.symm)
      have hb0 : B.width ⟨0, Nat.zero_lt_succ 3⟩ = 1 := hw0
      have hm : (k + 1 + 1) * B.totalSize = (k + 1) * B.totalSize + B.totalSize := Nat.succ_mul (k + 1) B.totalSize
      change (glueNCABP (by omega : 1 ≤ 3 * (k + 1)) (by omega : 1 ≤ 3)
        (chainPowerAux B hw0 hw3 k) B _).totalSize + (k + 1) = (k + 1 + 1) * B.totalSize; omega
private theorem chainPowerAux_evalPoly {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (hinit : ∀ q, B.init q = 1)
    (hfin : ∀ q, B.final q = 1) : ∀ k : Nat, (chainPowerAux B hw0 hw3 k).evalPoly = B.evalPoly ^ (k + 1)
  | 0 => by change B.evalPoly = B.evalPoly ^ 1; rw [pow_one]
  | k + 1 => by
      have ih := chainPowerAux_evalPoly B hw0 hw3 hinit hfin k
      have hstep : chainPowerAux B hw0 hw3 (k + 1) = glueNCABP (by omega : 1 ≤ 3 * (k + 1)) (by omega : 1 ≤ 3)
          (chainPowerAux B hw0 hw3 k) B ((chainPowerAux_width_last B hw0 hw3 k).trans hw0.symm) := rfl
      rw [hstep, glueNCABP_evalPoly_eq_mul _ _ _ _ _ (chainPowerAux_width_last B hw0 hw3 k)
        (chainPowerAux_final_one B hw0 hw3 hfin k) hinit, ih, ← pow_succ]
private theorem chainPowerAux_isMonotone {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {v : Nat}
    (B : NCABP F v 3) (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1) (hB : IsMonotoneNCABP B) :
    ∀ k : Nat, IsMonotoneNCABP (chainPowerAux B hw0 hw3 k)
  | 0 => hB
  | k + 1 => isMonotoneNCABP_glue (by omega) (by omega) _ (chainPowerAux_isMonotone B hw0 hw3 hB k) hB
private theorem chainPowerAux_isWeaklyMonotone {F : Type*} [Field F] {v : Nat} (B : NCABP F v 3)
    (hw0 : B.width ⟨0, by omega⟩ = 1) (hw3 : B.width ⟨3, by omega⟩ = 1)
    (hinit : ∀ q, B.init q = 1) (hfin : ∀ q, B.final q = 1) (hB : IsWeaklyMonotoneNCABP B) :
    ∀ k : Nat, IsWeaklyMonotoneNCABP (chainPowerAux B hw0 hw3 k)
  | 0 => hB
  | k + 1 => isWeaklyMonotoneNCABP_glue (by omega) (by omega) _ (chainPowerAux_width_last B hw0 hw3 k)
      (chainPowerAux_final_one B hw0 hw3 hfin k) hinit (chainPowerAux_isWeaklyMonotone B hw0 hw3 hinit hfin hB k) hB

private def parWidth {F : Type*} {d : Nat} (n : Nat) (B0 : NCABP F 4 d) (k : Fin (d + 1)) : Nat :=
  if k.val = 0 ∨ k.val = d then 1 else n * B0.width k

private noncomputable def parEquiv {F : Type*} {d : Nat} (n : Nat) (B0 : NCABP F 4 d)
    (k : Fin (d + 1)) (h0 : k.val ≠ 0) (hd : k.val ≠ d) :
    Fin n × Fin (B0.width k) ≃ Fin (parWidth n B0 k) :=
  finProdFinEquiv.trans (finCongr (by simp [parWidth, h0, hd]))

/-- Place `n` disjoint `4`-variable blocks of a degree-`d` (`d ≥ 2`) single-source/single-sink
`NCABP` in parallel, sharing source `0` and sink `d`. -/
noncomputable def parallelBlocksABP {F : Type*} [Semiring F] (n : Nat) {d : Nat}
    (hd : 2 ≤ d) (B0 : NCABP F 4 d)
    (hw0 : B0.width ⟨0, by omega⟩ = 1) (hwd : B0.width ⟨d, by omega⟩ = 1) :
    NCABP F (4 * n) d where
  width := parWidth n B0
  init := fun _ => 1
  final := fun _ => 1
  edge k hk a := fun p q =>
    let j := blockOf n a
    let i := varOf n a
    if hk0 : k = 0 then
      let pq := (parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm q
      if pq.1 = j then
        B0.edge k hk i (Fin.cast (congrArg B0.width (Fin.ext hk0.symm)) ⟨0, by rw [hw0]; omega⟩) pq.2
      else 0
    else if hkd : k + 1 = d then
      let pq := (parEquiv n B0 ⟨k, by omega⟩ (by dsimp; exact hk0) (by dsimp; omega)).symm p
      if pq.1 = j then
        B0.edge k hk i pq.2 (Fin.cast (congrArg B0.width (Fin.ext hkd.symm)) ⟨0, by rw [hwd]; omega⟩)
      else 0
    else
      let pp := (parEquiv n B0 ⟨k, by omega⟩ (by dsimp; exact hk0) (by dsimp; omega)).symm p
      let pq := (parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; exact hkd)).symm q
      if pp.1 = j ∧ pq.1 = j then B0.edge k hk i pp.2 pq.2 else 0

private theorem parallelBlocksABP_edge_zero {F : Type*} [Semiring F] (n : Nat) {d : Nat} (hd : 2 ≤ d)
    (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1) (hwd : B0.width ⟨d, by omega⟩ = 1) (a : Fin (4 * n))
    (p : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨0, by omega⟩))
    (q : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨1, by omega⟩)) :
    (parallelBlocksABP n hd B0 hw0 hwd).edge 0 (by omega) a p q =
      let pq := (parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm q
      if pq.1 = blockOf n a then B0.edge 0 (by omega) (varOf n a) ⟨0, by rw [hw0]; omega⟩ pq.2 else 0 := rfl

private theorem parallelBlocksABP_edge_last {F : Type*} [Semiring F] (n : Nat) {d : Nat} (hd : 2 ≤ d)
    (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1) (hwd : B0.width ⟨d, by omega⟩ = 1) (a : Fin (4 * n))
    (p : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨d - 1, by omega⟩))
    (q : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨d - 1 + 1, by omega⟩)) :
    (parallelBlocksABP n hd B0 hw0 hwd).edge (d - 1) (by omega) a p q =
      let pp := (parEquiv n B0 ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm p
      if pp.1 = blockOf n a then B0.edge (d - 1) (by omega) (varOf n a) pp.2
        (Fin.cast (congrArg B0.width (show (⟨d, by omega⟩ : Fin (d + 1)) = ⟨d - 1 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega))) ⟨0, by rw [hwd]; omega⟩) else 0 := by
  dsimp only [parallelBlocksABP]
  rw [dite_eq_right_of_eq_false (eq_false (by omega : d - 1 ≠ 0)),
    dite_eq_left_of_eq_true (eq_true (by omega : d - 1 + 1 = d))]

private theorem parallelBlocksABP_edge_mid {F : Type*} [Semiring F] (n : Nat) {d : Nat} (hd : 2 ≤ d)
    (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1) (hwd : B0.width ⟨d, by omega⟩ = 1) {k : Nat} (hk0 : k ≠ 0)
    (hkd : k + 1 < d) (a : Fin (4 * n)) (p : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨k, by omega⟩))
    (q : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨k + 1, by omega⟩)) :
    (parallelBlocksABP n hd B0 hw0 hwd).edge k (by omega) a p q =
      let pp := (parEquiv n B0 ⟨k, by omega⟩ hk0 (by dsimp; omega)).symm p
      let pq := (parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm q
      if pp.1 = blockOf n a ∧ pq.1 = blockOf n a then B0.edge k (by omega) (varOf n a) pp.2 pq.2 else 0 := by
  dsimp only [parallelBlocksABP]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false (by omega : k + 1 ≠ d))]

private theorem parallelBlocksABP_totalSize {F : Type*} [Semiring F] (n : Nat) {d : Nat} (hd : 2 ≤ d)
    (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1) (hwd : B0.width ⟨d, by omega⟩ = 1) :
    (parallelBlocksABP n hd B0 hw0 hwd).totalSize + 2 * n = n * B0.totalSize + 2 := by
  unfold NCABP.totalSize; obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hd; subst hd'
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hw0' : B0.width 0 = 1 := hw0
  have hwd' : B0.width (Fin.last (d' + 1)).succ = 1 := by
    rwa [show (Fin.last (d' + 1)).succ = ⟨d' + 2, by omega⟩ from Fin.ext (by simp)]
  have h1 : B0.totalSize = 2 + ∑ x : Fin (d' + 1), B0.width x.castSucc.succ := by
    unfold NCABP.totalSize; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hw0', hwd']; omega
  have hmid : (∑ x : Fin (d' + 1), parWidth n B0 x.castSucc.succ) =
      n * ∑ x : Fin (d' + 1), B0.width x.castSucc.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; have hx := x.isLt
    simp only [parWidth, ite_eq_right_iff]; exact fun h => absurd h (by simp; omega)
  change parWidth n B0 0 + ((∑ x : Fin (d' + 1), parWidth n B0 x.castSucc.succ) +
    parWidth n B0 (Fin.last (d' + 1)).succ) + 2 * n = n * B0.totalSize + 2
  rw [show parWidth n B0 0 = 1 by simp [parWidth],
    show parWidth n B0 (Fin.last (d' + 1)).succ = 1 by simp [parWidth], hmid, h1]; ring

private theorem parallelBlocksABP_isMonotone {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    (n : Nat) {d : Nat} (hd : 2 ≤ d) {B0 : NCABP F 4 d} (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hwd : B0.width ⟨d, by omega⟩ = 1) (hB0 : IsMonotoneNCABP B0) :
    IsMonotoneNCABP (parallelBlocksABP n hd B0 hw0 hwd) := by
  refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk a p q => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [parallelBlocksABP_edge_zero]; dsimp only; split_ifs <;> [exact hB0.2.2 0 hk _ _ _; exact le_rfl]
  · by_cases hkd : k + 1 = d
    · have hk_eq : k = d - 1 := by omega
      subst hk_eq; rw [parallelBlocksABP_edge_last]; dsimp only
      split_ifs <;> [exact hB0.2.2 (d - 1) hk _ _ _; exact le_rfl]
    · rw [parallelBlocksABP_edge_mid _ _ _ _ _ hk0 (by omega)]; dsimp only
      split_ifs <;> [exact hB0.2.2 k hk _ _ _; exact le_rfl]

private theorem parallelBlocksABP_prefixVec {F : Type*} [Semiring F] (n : Nat) {d : Nat}
    (hd : 2 ≤ d) (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hwd : B0.width ⟨d, by omega⟩ = 1) (hinit : ∀ q, B0.init q = 1) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : k < d) (u : Fin k → Fin (4 * n))
      (q : Fin ((parallelBlocksABP n hd B0 hw0 hwd).width ⟨k, by omega⟩)),
      let pq := (parEquiv n B0 ⟨k, by omega⟩ (Nat.ne_of_gt hk1) (Nat.ne_of_lt hkd)).symm q
      (parallelBlocksABP n hd B0 hw0 hwd).prefixVec k (by omega) u q =
        if ∀ t : Fin k, blockOf n (u t) = pq.1 then B0.prefixVec k (by omega) (varOf n ∘ u) pq.2 else 0
  | 0, hk1, _, _, _ => absurd hk1 (by omega)
  | 1, _, hkd, u, q => by
      dsimp only; simp only [NCABP.prefixVec, NCABP.evalPrefix, Matrix.one_mul, vecMul, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by simp [parallelBlocksABP, parWidth]⟩]
      · have hi1 : (parallelBlocksABP n hd B0 hw0 hwd).init ⟨0, by simp [parallelBlocksABP, parWidth]⟩ = 1 := rfl
        rw [hi1, one_mul, parallelBlocksABP_edge_zero, Finset.sum_eq_single ⟨0, by rw [hw0]; omega⟩]
        · rw [hinit, one_mul]; dsimp only
          by_cases hc : ((parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).1 =
              blockOf n (u ⟨0, by omega⟩)
          · have ha : ∀ t : Fin 1, blockOf n (u t) =
                ((parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).1 :=
              fun t => by rw [Fin.eq_zero t]; exact hc.symm
            rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd ha h)]; rfl
          · have ha : ¬ ∀ t : Fin 1, blockOf n (u t) =
                ((parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).1 :=
              fun h => hc (h 0).symm
            rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h ha)]
        · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq r.isLt hw0))) hr
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro r _ hr; exfalso; apply hr; apply Fin.ext; have hlt := r.isLt
        have hwz : (parallelBlocksABP n hd B0 hw0 hwd).width ⟨0, by omega⟩ = 1 := by simp [parallelBlocksABP, parWidth]
        omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | k + 2, _, hkd, u, q => by
      dsimp only
      have ih := parallelBlocksABP_prefixVec n hd B0 hw0 hwd hinit (k + 1) (by omega) (by omega) (fun t => u t.castSucc)
      have hL : (parallelBlocksABP n hd B0 hw0 hwd).prefixVec (k + 2) (by omega) u q =
          vecMul ((parallelBlocksABP n hd B0 hw0 hwd).prefixVec (k + 1) (by omega) (fun t => u t.castSucc))
            ((parallelBlocksABP n hd B0 hw0 hwd).edge (k + 1) (by omega) (u ⟨k + 1, Nat.lt_succ_self _⟩)) q := by
        unfold NCABP.prefixVec; rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
      have hR : B0.prefixVec (k + 2) (by omega) (varOf n ∘ u)
            ((parEquiv n B0 ⟨k + 2, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).2 =
          vecMul (B0.prefixVec (k + 1) (by omega) (varOf n ∘ fun t => u t.castSucc))
            (B0.edge (k + 1) (by omega) (varOf n (u ⟨k + 1, Nat.lt_succ_self _⟩)))
            ((parEquiv n B0 ⟨k + 2, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).2 := by
        unfold NCABP.prefixVec; rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]; rfl
      rw [hL, hR]; simp only [vecMul, dotProduct]
      let eP := parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      let fsum : Fin (parWidth n B0 ⟨k + 1, by omega⟩) → F := fun p =>
        (parallelBlocksABP n hd B0 hw0 hwd).prefixVec (k + 1) (by omega) (fun t => u t.castSucc) p *
        (parallelBlocksABP n hd B0 hw0 hwd).edge (k + 1) (by omega) (u ⟨k + 1, Nat.lt_succ_self _⟩) p q
      have hsum_eq : (∑ p, fsum p) = ∑ pq : Fin n × Fin (B0.width ⟨k + 1, by omega⟩), fsum (eP pq) :=
        (Fintype.sum_equiv eP _ _ fun _ => rfl).symm
      change (∑ p, fsum p) = _; rw [hsum_eq, Fintype.sum_prod_type]
      set jq := ((parEquiv n B0 ⟨k + 2, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).1
      set q' := ((parEquiv n B0 ⟨k + 2, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm q).2
      have hterm : ∀ jp p', fsum (eP (jp, p')) =
          if jp = jq ∧ jq = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩) ∧
              (∀ t : Fin (k + 1), blockOf n (u t.castSucc) = jq) then
            B0.prefixVec (k + 1) (by omega) (varOf n ∘ fun t => u t.castSucc) p' *
              B0.edge (k + 1) (by omega) (varOf n (u ⟨k + 1, Nat.lt_succ_self _⟩)) p' q'
          else 0 := by
        intro jp p'; dsimp only [fsum]
        rw [ih (eP (jp, p')), parallelBlocksABP_edge_mid n hd B0 hw0 hwd (by omega : k + 1 ≠ 0) (by omega)
          (u ⟨k + 1, Nat.lt_succ_self _⟩) (eP (jp, p')) q]
        have hq1 : ((parEquiv n B0 ⟨k + 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm q).1 = jq := rfl
        have hq2 : ((parEquiv n B0 ⟨k + 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm q).2 = q' := rfl
        dsimp only; rw [eP.symm_apply_apply]; dsimp only; rw [hq1, hq2]
        by_cases hjp : jp = jq
        · subst hjp; by_cases hju : jq = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩)
          · by_cases hall : ∀ t : Fin (k + 1), blockOf n (u t.castSucc) = jq
            · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), ite_eq_left_iff.mpr (fun h => absurd ⟨hju, hju⟩ h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hju, hall⟩ h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hall), zero_mul,
                ite_eq_right_iff.mpr (fun h => absurd h.2.2 hall)]
          · have he0 : (if jq = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩) ∧
                  jq = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩) then
                B0.edge (k + 1) (by omega) (varOf n (u ⟨k + 1, Nat.lt_succ_self _⟩)) p' q' else 0) = 0 :=
              ite_eq_right_iff.mpr fun h => absurd h.1 hju
            rw [he0, mul_zero, ite_eq_right_iff.mpr (fun h => absurd h.2.1 hju)]
        · by_cases hc : jp = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩) ∧ jq = blockOf n (u ⟨k + 1, Nat.lt_succ_self _⟩)
          · exact absurd (hc.1.trans hc.2.symm) hjp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), mul_zero, ite_eq_right_iff.mpr (fun h => absurd h.1 hjp)]
      simp_rw [hterm]
      by_cases hall : ∀ t : Fin (k + 2), blockOf n (u t) = jq
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), Finset.sum_eq_single jq]
        · refine Finset.sum_congr rfl fun p' _ => ?_
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, (hall _).symm, fun t => hall t.castSucc⟩ h)]
        · intro jp _ hjp; exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 hjp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
        refine Finset.sum_eq_zero fun jp _ => Finset.sum_eq_zero fun p' _ => ?_
        split_ifs with hc
        · exact absurd (fun t => Fin.lastCases hc.2.1.symm (fun t' => hc.2.2 t') t) hall
        · rfl

private theorem evalWordCoeff_split_last {F : Type} [Semiring F] {v d : Nat} (hd : 1 ≤ d)
    (B : NCABP F v d) (hwd : B.width ⟨d, Nat.lt_succ_self d⟩ = 1) (hfin : ∀ q, B.final q = 1) (w : Fin d → Fin v) :
    B.evalWordCoeff w = ∑ p : Fin (B.width ⟨d - 1, by omega⟩),
      B.prefixVec (d - 1) (by omega) (fun t => w ⟨t.val, by omega⟩) p *
      B.edge (d - 1) (by omega) (w ⟨d - 1, by omega⟩) p ⟨0, by rw [show (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) =
        ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by dsimp; omega), hwd]; exact Nat.zero_lt_one⟩ := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hw_app : List.ofFn w = List.ofFn (fun t : Fin d' => w ⟨t.val, by omega⟩) ++
      List.ofFn (fun _ : Fin (d' + 1 - d') => w ⟨d', by omega⟩) := by
    apply List.ext_getElem; · simp
    · intro s hs _; simp only [List.length_ofFn, List.getElem_ofFn] at hs ⊢
      by_cases hlt : s < d'
      · simp [List.getElem_append_left, hlt]
      · rw [List.getElem_append_right (by simp; omega)]; simp [show d' = s by omega]
  have h1 : B.evalWordCoeff w = dotProduct (B.prefixVec d' (by omega) (fun t => w ⟨t.val, by omega⟩))
      (B.suffixVec d' (by omega) (fun _ => w ⟨d', by omega⟩)) := by
    rw [← B.ncCoeff_evalPoly_ofFn, hw_app, B.ncCoeff_evalPoly_append d' (by omega)]
  rw [h1, dotProduct]; refine Finset.sum_congr rfl fun p _ => congrArg (B.prefixVec d' _ _ p * ·) ?_
  have he1 : (⟨d' + (d' + 1 - d'), by omega⟩ : Fin (d' + 2)) = ⟨d' + 1, Nat.lt_succ_self _⟩ :=
    Fin.ext (by dsimp; omega)
  let q0' : Fin (B.width ⟨d' + 1, Nat.lt_succ_self _⟩) := ⟨0, by rw [hwd]; omega⟩
  let q0 : Fin (B.width ⟨d' + (d' + 1 - d'), by omega⟩) := Fin.cast (congrArg B.width he1.symm) q0'
  have heval1 : B.evalSeg d' (d' + 1 - d') (by omega) (fun _ => w ⟨d', by omega⟩) p q0 =
      B.edge d' (by omega) (w ⟨d', by omega⟩) p q0' := by
    have : ∀ (m : Nat) (hm : m = 1) (hk : d' + m ≤ d' + 1) (u' : Fin m → Fin v)
        (hu' : ∀ i, u' i = w ⟨d', by omega⟩) (q : Fin (B.width ⟨d' + m, by omega⟩)),
        B.evalSeg d' m hk u' p q = B.edge d' (by omega) (w ⟨d', by omega⟩) p
          (Fin.cast (congrArg B.width (Fin.ext (by simp [hm]))) q) := by
      intro m hm hk u' hu' q; subst hm; have : u' = fun _ => w ⟨d', by omega⟩ := funext hu'; subst this
      simp [NCABP.evalSeg, Matrix.one_mul]
    exact this _ (by omega) _ _ (fun _ => rfl) q0
  have hsuf : B.suffixVec d' (by omega) (fun _ => w ⟨d', by omega⟩) p =
      B.edge d' (by omega) (w ⟨d', by omega⟩) p q0' := by
    unfold NCABP.suffixVec; simp only [mulVec, dotProduct]; rw [Finset.sum_eq_single q0]
    · rw [heval1]
      have hfin0 : B.final (Fin.cast (congrArg B.width he1) q0) = 1 := hfin _
      have hq0eq : Fin.cast (congrArg B.width he1) q0 = q0' := Fin.ext (by simp [q0])
      rw [hq0eq] at hfin0
      have hfin_q0 : B.final (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q0) = 1 := by convert hfin0
      rw [hfin_q0, mul_one]
    · intro q _ hq
      have hq_val : q.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (Fin.cast (congrArg B.width he1) q).isLt hwd)
      exact absurd (Fin.ext (hq_val.trans (by simp [q0, q0']))) hq
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hsuf

private theorem ncCoeff_sum_block_uniform {F : Type} [Field F] {n d : Nat} (hd : 0 < d)
    (B0 : NCABP F 4 d) (w : Fin d → Fin (4 * n)) (j0 : Fin n)
    (hw_all : ∀ t : Fin d, blockOf n (w t) = j0) :
    ncCoeff (List.ofFn w) (∑ j : Fin n, ncRename (blockVar n j) B0.evalPoly) =
      ncCoeff (List.ofFn (varOf n ∘ w)) B0.evalPoly := by
  have hmap : List.ofFn w = (List.ofFn (varOf n ∘ w)).map (blockVar n j0) := by
    apply List.ext_getElem; · simp
    · intro t ht _; simp only [List.length_ofFn] at ht
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
      exact (blockVar_blockOf_varOf n _).symm.trans (congrArg (fun j => blockVar n j _) (hw_all ⟨t, ht⟩))
  rw [ncCoeff_sum, hmap, Finset.sum_eq_single j0]
  · exact ncCoeff_ncRename_map (blockVar_injective n j0) B0.evalPoly_isHomog _
  · intro j' _ hjne
    have hmem : blockVar n j0 (varOf n (w ⟨0, hd⟩)) ∈
        (List.ofFn (varOf n ∘ w)).map (blockVar n j0) := by
      rw [← hmap]; exact List.mem_ofFn.mpr ⟨⟨0, hd⟩, by rw [← hw_all ⟨0, hd⟩]; simp⟩
    exact ncCoeff_ncRename_eq_zero_of_not_range _ B0.evalPoly_isHomog hmem
      fun i hi => hjne (blockVar_inj hi).1
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem parallelBlocksABP_evalPoly {F : Type} [Field F] (n : Nat) {d : Nat}
    (hd : 2 ≤ d) (B0 : NCABP F 4 d) (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hwd : B0.width ⟨d, by omega⟩ = 1) (hinit : ∀ q, B0.init q = 1) (hfin : ∀ q, B0.final q = 1) :
    (parallelBlocksABP n hd B0 hw0 hwd).evalPoly = ∑ j : Fin n, ncRename (blockVar n j) B0.evalPoly := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (parallelBlocksABP n hd B0 hw0 hwd).evalPoly_isHomog
    (isHomogNCPoly_sum Finset.univ _ fun j _ => isHomogNCPoly_ncRename _ B0.evalPoly_isHomog)
  intro w; rw [(parallelBlocksABP n hd B0 hw0 hwd).ncCoeff_evalPoly_ofFn]
  have hwd_pos : 0 < d := by omega
  have hPpar_wd : (parallelBlocksABP n hd B0 hw0 hwd).width ⟨d, Nat.lt_succ_self d⟩ = 1 := by
    simp [parallelBlocksABP, parWidth]
  have hcoef_w : (parallelBlocksABP n hd B0 hw0 hwd).evalWordCoeff w =
      if ∀ t : Fin d, blockOf n (w t) = blockOf n (w ⟨0, hwd_pos⟩) then
        B0.evalWordCoeff (varOf n ∘ w)
      else 0 := by
    rw [evalWordCoeff_split_last (by omega) (parallelBlocksABP n hd B0 hw0 hwd) hPpar_wd (fun _ => rfl) w,
      evalWordCoeff_split_last (by omega) B0 hwd hfin (varOf n ∘ w)]
    let eP := parEquiv n B0 ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    let fsum : Fin (parWidth n B0 ⟨d - 1, by omega⟩) → F := fun p =>
      (parallelBlocksABP n hd B0 hw0 hwd).prefixVec (d - 1) (by omega) (fun t => w ⟨t.val, by omega⟩) p *
      (parallelBlocksABP n hd B0 hw0 hwd).edge (d - 1) (by omega) (w ⟨d - 1, by omega⟩) p
        ⟨0, by rw [show (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
          Fin.ext (by dsimp; omega), hPpar_wd]; exact Nat.zero_lt_one⟩
    have hsum_eq : (∑ p, fsum p) = ∑ pq : Fin n × Fin (B0.width ⟨d - 1, by omega⟩), fsum (eP pq) :=
      (Fintype.sum_equiv eP _ _ fun _ => rfl).symm
    change (∑ p, fsum p) = _
    rw [hsum_eq, Fintype.sum_prod_type]
    have hterm : ∀ jp p', fsum (eP (jp, p')) =
        if jp = blockOf n (w ⟨d - 1, by omega⟩) ∧
            (∀ t : Fin (d - 1), blockOf n (w ⟨t.val, by omega⟩) = jp) then
          B0.prefixVec (d - 1) (by omega) (varOf n ∘ fun t => w ⟨t.val, by omega⟩) p' *
          B0.edge (d - 1) (by omega) (varOf n (w ⟨d - 1, by omega⟩)) p'
            ⟨0, by rw [show (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
              Fin.ext (by dsimp; omega), hwd]; exact Nat.zero_lt_one⟩
        else 0 := by
      intro jp p'; dsimp only [fsum]
      have hpv := parallelBlocksABP_prefixVec n hd B0 hw0 hwd hinit (d - 1) (by omega) (by omega)
        (fun t => w ⟨t.val, by omega⟩) (eP (jp, p'))
      have he := parallelBlocksABP_edge_last n hd B0 hw0 hwd (w ⟨d - 1, by omega⟩) (eP (jp, p'))
        ⟨0, by rw [show (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
          Fin.ext (by dsimp; omega), hPpar_wd]; exact Nat.zero_lt_one⟩
      rw [hpv, he]; dsimp only; rw [eP.symm_apply_apply]
      by_cases hj : jp = blockOf n (w ⟨d - 1, by omega⟩) <;>
        by_cases ha : ∀ t : Fin (d - 1), blockOf n (w ⟨t.val, by omega⟩) = jp <;> simp [hj, ha]
    simp_rw [hterm]
    by_cases hw_all : ∀ t : Fin d, blockOf n (w t) = blockOf n (w ⟨0, hwd_pos⟩)
    · have ha : ∀ t : Fin (d - 1), blockOf n (w ⟨t.val, by omega⟩) = blockOf n (w ⟨d - 1, by omega⟩) :=
        fun t => (hw_all _).trans (hw_all ⟨d - 1, by omega⟩).symm
      rw [ite_eq_left_iff.mpr (fun h => absurd hw_all h),
        Finset.sum_eq_single (blockOf n (w ⟨d - 1, by omega⟩))]
      · simp only [eq_true ha, and_self, ↓reduceIte]; rfl
      · intro jp _ hjp; exact Finset.sum_eq_zero fun _ _ =>
          ite_eq_right_iff.mpr fun h => absurd h.1 hjp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hw_all]
      refine Finset.sum_eq_zero fun jp _ => Finset.sum_eq_zero fun p' _ => ?_
      split_ifs with hc
      · exfalso; apply hw_all; intro t; by_cases ht : t.val < d - 1
        · exact (hc.2 ⟨t.val, ht⟩).trans (hc.2 ⟨0, by omega⟩).symm
        · have ht_eq : t = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
          rw [ht_eq]; exact hc.1.symm.trans (hc.2 ⟨0, by omega⟩).symm
      · rfl
  rw [hcoef_w]
  by_cases hw_all : ∀ t : Fin d, blockOf n (w t) = blockOf n (w ⟨0, hwd_pos⟩)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hw_all h),
      ncCoeff_sum_block_uniform hwd_pos B0 w (blockOf n (w ⟨0, hwd_pos⟩)) hw_all, B0.ncCoeff_evalPoly_ofFn]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hw_all), ncCoeff_sum]; symm
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨t, ht⟩ : ∃ t : Fin d, blockOf n (w t) ≠ j := by
      by_contra hall; push Not at hall; apply hw_all; intro t; rw [hall t, hall ⟨0, hwd_pos⟩]
    exact ncCoeff_ncRename_eq_zero_of_not_range _ B0.evalPoly_isHomog
      (List.mem_ofFn.mpr ⟨t, rfl⟩) fun i hi => ht (by rw [← hi, blockOf_blockVar])

private theorem parallelBlocksABP_isWeaklyMonotone {F : Type} [Field F] (n : Nat) {d : Nat}
    (hd : 2 ≤ d) {B0 : NCABP F 4 d} (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hwd : B0.width ⟨d, by omega⟩ = 1) (hinit : ∀ q, B0.init q = 1)
    (hfin : ∀ q, B0.final q = 1) (hB0 : IsWeaklyMonotoneNCABP B0) :
    IsWeaklyMonotoneNCABP (parallelBlocksABP n hd B0 hw0 hwd) := by
  intro q w hpath; rw [parallelBlocksABP_evalPoly n hd B0 hw0 hwd hinit hfin]
  let e1 := parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  let j0 := (e1.symm (q ⟨1, by omega⟩)).1
  have hblk0 : blockOf n (w ⟨0, by omega⟩) = j0 := by
    have hs := hpath.2.2 0 (by omega); rw [parallelBlocksABP_edge_zero] at hs; dsimp only at hs
    by_contra hne; exact hne (by split_ifs at hs with h; exact h.symm; exact absurd rfl hs)
  have hblk_step : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : k + 1 < d),
      ((parEquiv n B0 ⟨k, by omega⟩ (Nat.ne_of_gt hk1) (by dsimp; omega)).symm (q ⟨k, by omega⟩)).1 = j0 →
      ((parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (Nat.ne_of_lt hkd)).symm (q ⟨k + 1, by omega⟩)).1 = j0 ∧
      blockOf n (w ⟨k, by omega⟩) = j0 := by
    intro k hk1 hkd hpk; have hs := hpath.2.2 k (by omega)
    rw [parallelBlocksABP_edge_mid _ _ _ _ _ (Nat.ne_of_gt hk1) hkd] at hs; dsimp only at hs
    by_contra hnot; split_ifs at hs with hc
    · rw [hpk] at hc; exact hnot ⟨hc.2.trans hc.1.symm, hc.1.symm⟩
    · exact hs rfl
  have hchain : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : k < d),
      ((parEquiv n B0 ⟨k, by omega⟩ (Nat.ne_of_gt hk1) (Nat.ne_of_lt hkd)).symm (q ⟨k, by omega⟩)).1 = j0 := by
    intro k; induction k with
    | zero => intro h0; omega
    | succ k' ih =>
        intro _ hkd; by_cases hk0 : k' = 0
        · subst hk0; rfl
        · exact (hblk_step k' (by omega) hkd (ih (by omega) (by omega))).1
  have hblk_all : ∀ t : Fin d, blockOf n (w t) = j0 := by
    intro t; by_cases ht0 : t.val = 0
    · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0]; exact hblk0
    · by_cases htd : t.val + 1 < d
      · exact (hblk_step t.val (by omega) htd (hchain t.val (by omega) (by omega))).2
      · have hs := hpath.2.2 (d - 1) (by omega); rw [parallelBlocksABP_edge_last] at hs; dsimp only at hs
        have hc := hchain (d - 1) (by omega) (by omega); by_contra hne; split_ifs at hs with hjp
        · rw [show t = ⟨d - 1, by omega⟩ from Fin.ext (by dsimp only; have := t.isLt; omega)] at hne
          exact hne (hjp.symm.trans hc)
        · exact hs rfl
  let q0 : ∀ k : Fin (d + 1), Fin (B0.width k) := fun k =>
    if hk0 : k.val = 0 then Fin.cast (congrArg B0.width (Fin.ext hk0.symm)) ⟨0, by rw [hw0]; omega⟩
    else if hkd : k.val = d then Fin.cast (congrArg B0.width (Fin.ext hkd.symm)) ⟨0, by rw [hwd]; omega⟩
    else ((parEquiv n B0 k hk0 hkd).symm (q k)).2
  have hpath0 : ncAbpPathNonzero B0 q0 (varOf n ∘ w) := by
    refine ⟨by rw [hinit]; exact one_ne_zero, by rw [hfin]; exact one_ne_zero, fun k hk => ?_⟩
    have hs := hpath.2.2 k hk; by_cases hk0 : k = 0
    · subst hk0; rw [parallelBlocksABP_edge_zero] at hs
      have hblk0' : ((parEquiv n B0 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
          (q ⟨1, by omega⟩)).1 = blockOf n (w ⟨0, hk⟩) := (hblk_all ⟨0, hk⟩).symm
      simp only [hblk0', ↓reduceIte] at hs
      have hq0 : q0 ⟨0, by omega⟩ = ⟨0, by rw [hw0]; omega⟩ := by simp [q0]
      have hq1 : q0 ⟨1, by omega⟩ = (e1.symm (q ⟨1, by omega⟩)).2 := by simp [q0, show (1 : Nat) ≠ d by omega, e1]
      rw [hq0, hq1]; exact hs
    · by_cases hkd : k + 1 = d
      · have hke : k = d - 1 := by omega
        subst hke; rw [parallelBlocksABP_edge_last] at hs
        have hblkl : ((parEquiv n B0 ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
            (q ⟨d - 1, by omega⟩)).1 = blockOf n (w ⟨d - 1, hk⟩) :=
          (hchain (d - 1) (by omega) hk).trans (hblk_all ⟨d - 1, hk⟩).symm
        simp only [hblkl, ↓reduceIte] at hs
        have hqk : q0 ⟨d - 1, by omega⟩ = ((parEquiv n B0 ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
            (q ⟨d - 1, by omega⟩)).2 := by simp [q0, show d - 1 ≠ 0 by omega, show d - 1 ≠ d by omega]
        have hqd : q0 ⟨d - 1 + 1, by omega⟩ = Fin.cast (congrArg B0.width (show (⟨d, by omega⟩ : Fin (d + 1)) =
            ⟨d - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega))) ⟨0, by rw [hwd]; omega⟩ := Fin.ext (by
          dsimp only [q0]; rw [dite_eq_right_of_eq_false (eq_false (by omega : d - 1 + 1 ≠ 0)),
            dite_eq_left_of_eq_true (eq_true (by omega : d - 1 + 1 = d))])
        rw [hqk, hqd]; exact hs
      · rw [parallelBlocksABP_edge_mid _ _ _ _ _ hk0 (by omega)] at hs
        have hbm : ((parEquiv n B0 ⟨k, by omega⟩ hk0 (by dsimp; omega)).symm (q ⟨k, by omega⟩)).1 =
              blockOf n (w ⟨k, hk⟩) ∧
            ((parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm (q ⟨k + 1, by omega⟩)).1 =
              blockOf n (w ⟨k, hk⟩) :=
          ⟨(hchain k (by omega) hk).trans (hblk_all ⟨k, hk⟩).symm,
           (hchain (k + 1) (by omega) (by omega)).trans (hblk_all ⟨k, hk⟩).symm⟩
        dsimp only at hs; rw [ite_eq_left_iff.mpr fun h => absurd hbm h] at hs
        have hqk : q0 ⟨k, by omega⟩ = ((parEquiv n B0 ⟨k, by omega⟩ hk0 (by dsimp; omega)).symm
            (q ⟨k, by omega⟩)).2 := by simp [q0, hk0, show k ≠ d by omega]
        have hqk1 : q0 ⟨k + 1, by omega⟩ = ((parEquiv n B0 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
            (q ⟨k + 1, by omega⟩)).2 := by simp [q0, hkd]
        rw [hqk, hqk1]; exact hs
  rw [ncCoeff_sum_block_uniform (by omega) B0 w j0 hblk_all]; exact hB0 q0 (varOf n ∘ w) hpath0

-- Sum decomposition of `3 * (m' + 1) + 1` ABP layers into endpoints, block boundaries, and triples.
private theorem sum_block_layers (f : Nat → Nat) : ∀ m' : Nat,
    (∑ k : Fin (3 * (m' + 1) + 1), f k.val) = f 0 + f (3 * (m' + 1)) +
      (∑ t : Fin (m' + 1), (f (3 * t.val + 1) + f (3 * t.val + 2))) + (∑ t : Fin m', f (3 * (t.val + 1)))
  | 0 => by simp [Fin.sum_univ_four]; omega
  | m' + 1 => by
      have ih := sum_block_layers f m'
      have hsplit1 : (∑ k : Fin (3 * (m' + 2) + 1), f k.val) =
          (∑ k : Fin (3 * (m' + 1) + 1), f k.val) +
            f (3 * (m' + 1) + 1) + f (3 * (m' + 1) + 2) + f (3 * (m' + 2)) := by
        have he : (∑ k : Fin (3 * (m' + 2) + 1), f k.val) = ∑ k : Fin ((3 * (m' + 1) + 1) + 3), f k.val :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
        rw [he, Fin.sum_univ_add, Fin.sum_univ_three]
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
        rw [show 3 * (m' + 1) + 1 + 1 = 3 * (m' + 1) + 2 by omega,
          show 3 * (m' + 1) + 1 + 2 = 3 * (m' + 2) by omega]
        ring
      have hs1 : (∑ t : Fin (m' + 2), (f (3 * t.val + 1) + f (3 * t.val + 2))) =
          (∑ t : Fin (m' + 1), (f (3 * t.val + 1) + f (3 * t.val + 2))) +
            (f (3 * (m' + 1) + 1) + f (3 * (m' + 1) + 2)) := by rw [Fin.sum_univ_castSucc (n := m' + 1)]; simp
      have hs2 : (∑ t : Fin (m' + 1), f (3 * (t.val + 1))) =
          (∑ t : Fin m', f (3 * (t.val + 1))) + f (3 * (m' + 1)) := by rw [Fin.sum_univ_castSucc (n := m')]; simp
      rw [hsplit1, ih, hs1, hs2]; ring

private theorem repWord_getElem_opt (t s : Nat) :
    getElem? (repWord t [(0 : Fin 4), 0, 0]) s = if s < 3 * t then some 0 else none := by
  induction t generalizing s with
  | zero => simp [repWord]
  | succ t' ih =>
      let l := repWord t' [(0 : Fin 4), 0, 0]
      change getElem? (l ++ [0, 0, 0]) s = _
      rw [List.getElem?_append]; simp only [l, repWord_zero_length]
      by_cases hlt : s < 3 * t'
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
          ite_eq_left_iff.mpr (fun h => absurd (show s < 3 * (t' + 1) by omega) h),
          ih s, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      · simp only [hlt, ↓reduceIte]
        rcases (show s - 3 * t' = 0 ∨ s - 3 * t' = 1 ∨ s - 3 * t' = 2 ∨ 3 ≤ s - 3 * t' by omega)
          with h | h | h | h
        · simp [h, show s < 3 * (t' + 1) by omega]
        · simp [h, show s < 3 * (t' + 1) by omega]
        · simp [h, show s < 3 * (t' + 1) by omega]
        · have hge : [(0 : Fin 4), 0, 0].length ≤ s - 3 * t' := by simp; omega
          simp [List.getElem?_eq_none hge, show ¬ s < 3 * (t' + 1) by omega]

private theorem repWord_getElem_zero (t s : Nat) (hs : s < 3 * t)
    (hlen : s < (repWord t [(0 : Fin 4), 0, 0]).length := by simp [hs]) :
    GetElem.getElem (repWord t [(0 : Fin 4), 0, 0]) s hlen = 0 := by
  have h1 : getElem? (repWord t [(0 : Fin 4), 0, 0]) s =
      some (GetElem.getElem (repWord t [(0 : Fin 4), 0, 0]) s hlen) := List.getElem?_eq_getElem hlen
  rw [repWord_getElem_opt, ite_eq_left_iff.mpr fun h => absurd hs h] at h1
  exact (Option.some.inj h1).symm

private theorem pPoly_pow_allZero_coeff {F : Type} [Field F] (q : Nat) :
    ncCoeff (repWord q [(0 : Fin 4), 0, 0]) (pPoly F ^ q) = 1 := by
  rw [ncCoeff_homog_pow_repWord (pPoly_isHomog F) rfl, ncCoeff_pPoly_triple]
  simp [hMat, vecA]

private theorem pPoly_pow_split_ncCoeff {F : Type} [Field F] {m a b : Nat}
    {u v : List (Fin 4)} (hab : a + b = m) (hu : u.length = 3 * a) (hv : v.length = 3 * b) :
    ncCoeff (u ++ v) (pPoly F ^ m) = ncCoeff u (pPoly F ^ a) * ncCoeff v (pPoly F ^ b) := by
  rw [← hab, pow_add]
  exact ncCoeff_homog_mul (isHomogNCPoly_pow (pPoly_isHomog F) a)
    (isHomogNCPoly_pow (pPoly_isHomog F) b) hu hv

private theorem blockDiag_mul_eq_one {F : Type} [Field F] {n : Nat} (A B : Matrix (Fin 3) (Fin 3) F)
    (hAB : A * B = 1) :
    (Matrix.of fun (x y : Fin n × Fin 3) => if x.1 = y.1 then A x.2 y.2 else 0) *
    (Matrix.of fun (x y : Fin n × Fin 3) => if x.1 = y.1 then B x.2 y.2 else 0) = 1 := by
  ext ⟨j₁, c₁⟩ ⟨j₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [true_and, ite_mul, zero_mul, mul_ite, mul_zero]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X : Matrix (Fin 3) (Fin 3) F => X c₁ c₂) hAB
  · simp only [hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h1 h2 <;> [exact absurd (h1.trans h2) hj; simp; simp; simp]

private theorem blockDiagMatrix_rank {F : Type} [Field F] {n : Nat}
    (M : Matrix (Fin n × Fin 3) (Fin n × Fin 3) F) (A Ainv : Matrix (Fin 3) (Fin 3) F)
    (hM : ∀ j₁ c₁ j₂ c₂, M (j₁, c₁) (j₂, c₂) = if j₁ = j₂ then A c₁ c₂ else 0)
    (h1 : A * Ainv = 1) (h2 : Ainv * A = 1) : M.rank = 3 * n := by
  let M' : Matrix (Fin n × Fin 3) (Fin n × Fin 3) F := Matrix.of fun x y => if x.1 = y.1 then A x.2 y.2 else 0
  let B : Matrix (Fin n × Fin 3) (Fin n × Fin 3) F := Matrix.of fun x y => if x.1 = y.1 then Ainv x.2 y.2 else 0
  have hMeq : M = M' := by ext ⟨j₁, c₁⟩ ⟨j₂, c₂⟩; exact hM j₁ c₁ j₂ c₂
  have hu : IsUnit M' := ⟨⟨M', B, blockDiag_mul_eq_one A Ainv h1, blockDiag_mul_eq_one Ainv A h2⟩, rfl⟩
  rw [hMeq]; simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using Matrix.rank_of_isUnit M' hu

private theorem nisanMat_qPoly_shift_submatrix {F : Type} [Field F] {m n r t : Nat}
    (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (htm : t < m)
    (φ₀ : Fin 3 → (Fin r → Fin 4)) (ψ₀ : Fin 3 → (Fin (3 - r) → Fin 4)) :
    let φ : Fin n × Fin 3 → (Fin (3 * t + r) → Fin (4 * n)) := fun ⟨j, c⟩ s =>
      blockVar n j (if hs : s.val < 3 * t then 0 else φ₀ c ⟨s.val - 3 * t, by omega⟩)
    let ψ : Fin n × Fin 3 → (Fin (3 * m - (3 * t + r)) → Fin (4 * n)) := fun ⟨j, c⟩ s =>
      blockVar n j (if hs : s.val < 3 - r then ψ₀ c ⟨s.val, hs⟩ else 0)
    ∀ j₁ c₁ j₂ c₂,
      (nisanMat (qPoly F m n) (3 * m) (3 * t + r)).submatrix φ ψ (j₁, c₁) (j₂, c₂) =
        if j₁ = j₂ then nisanMat (pPoly F) 3 r (φ₀ c₁) (ψ₀ c₂) else 0 := by
  intro φ ψ j₁ c₁ j₂ c₂
  rw [Matrix.submatrix_apply, nisanMat]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte]
    let uL : List (Fin 4) := repWord t [0, 0, 0] ++ List.ofFn (φ₀ c₁)
    let vL : List (Fin 4) := List.ofFn (ψ₀ c₂) ++ repWord (m - 1 - t) [0, 0, 0]
    have hu_eq : List.ofFn (φ (j₁, c₁)) = uL.map (blockVar n j₁) := by
      apply List.ext_getElem; · simp [uL]
      · intro s hs _; simp only [List.length_ofFn, List.getElem_map, List.getElem_ofFn, φ, uL] at hs ⊢
        by_cases hslt : s < 3 * t
        · rw [dite_eq_left_of_eq_true (eq_true hslt),
            List.getElem_append_left (by simp [hslt]), repWord_getElem_zero t s hslt (by simp [hslt])]
        · rw [dite_eq_right_of_eq_false (eq_false hslt), List.getElem_append_right (by simp; omega)]; simp
    have hv_eq : List.ofFn (ψ (j₁, c₂)) = vL.map (blockVar n j₁) := by
      apply List.ext_getElem; · simp [vL]; omega
      · intro s hs _; simp only [List.length_ofFn, List.getElem_map, List.getElem_ofFn, ψ, vL] at hs ⊢
        by_cases hs2 : s < 3 - r
        · rw [dite_eq_left_of_eq_true (eq_true hs2), List.getElem_append_left (by simp [hs2])]; simp
        · rw [dite_eq_right_of_eq_false (eq_false hs2), List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          exact congrArg (blockVar n j₁) (repWord_getElem_zero (m - 1 - t) (s - (3 - r)) (by omega)
            (by simp; omega)).symm
    have hne : uL ++ vL ≠ [] := by intro h; have := congrArg List.length h; simp [uL, vL] at this; omega
    rw [hu_eq, hv_eq, ← List.map_append, ncCoeff_qPoly_map_block hm j₁ hne]
    have huv : uL ++ vL =
        repWord t [0, 0, 0] ++ ((List.ofFn (φ₀ c₁) ++ List.ofFn (ψ₀ c₂)) ++
          repWord (m - 1 - t) [0, 0, 0]) := by simp [uL, vL, List.append_assoc]
    rw [huv, pPoly_pow_split_ncCoeff (by omega : t + (m - t) = m) (by simp) (by simp; omega),
      pPoly_pow_allZero_coeff t, one_mul]
    have hsp2 := pPoly_pow_split_ncCoeff (F := F) (m := m - t) (by omega : 1 + (m - 1 - t) = m - t)
      (u := List.ofFn (φ₀ c₁) ++ List.ofFn (ψ₀ c₂)) (v := repWord (m - 1 - t) [0, 0, 0])
      (by simp; omega) (by simp)
    rw [pow_one] at hsp2; rw [hsp2, pPoly_pow_allZero_coeff (m - 1 - t), mul_one]; rfl
  · simp only [hj, ↓reduceIte]
    exact ncCoeff_qPoly_mixed_eq_zero m n hj
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)) (by simp [φ]) (by simp [ψ])

private noncomputable def qPolyBlockChain {F : Type} [Field F] {m : Nat} (hm : 1 ≤ m)
    (n : Nat) (B0 : NCABP F 4 3) (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hw3 : B0.width ⟨3, by omega⟩ = 1) : NCABP F (4 * n) (3 * m) :=
  castDegNCABP (by omega : 3 * ((m - 1) + 1) = 3 * m)
    (parallelBlocksABP n (by omega : 2 ≤ 3 * ((m - 1) + 1)) (chainPowerAux B0 hw0 hw3 (m - 1))
      (chainPowerAux_width_zero B0 hw0 hw3 (m - 1)) (chainPowerAux_width_last B0 hw0 hw3 (m - 1)))

private theorem qPolyBlockChain_evalPoly {F : Type} [Field F] {m n : Nat} (hm : 1 ≤ m)
    {B0 : NCABP F 4 3} (hw0 : B0.width ⟨0, by omega⟩ = 1) (hw3 : B0.width ⟨3, by omega⟩ = 1)
    (hinit : ∀ q, B0.init q = 1) (hfin : ∀ q, B0.final q = 1) (hev : B0.evalPoly = pPoly F) :
    (qPolyBlockChain hm n B0 hw0 hw3).evalPoly = qPoly F m n := by
  dsimp only [qPolyBlockChain]
  rw [castDegNCABP_evalPoly, parallelBlocksABP_evalPoly n _ _ _ _
    (fun _ => chainPowerAux_init_one B0 hw0 hw3 hinit _ _)
    (fun _ => chainPowerAux_final_one B0 hw0 hw3 hfin _ _),
    chainPowerAux_evalPoly _ _ _ hinit hfin, hev, show m - 1 + 1 = m by omega]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [pPolyBlock, map_pow]

private theorem qPolyBlockChain_totalSize {F : Type} [Field F] {m n : Nat} (hm : 1 ≤ m)
    {B0 : NCABP F 4 3} (hw0 : B0.width ⟨0, by omega⟩ = 1) (hw3 : B0.width ⟨3, by omega⟩ = 1) :
    (qPolyBlockChain hm n B0 hw0 hw3).totalSize + n * (m + 1) = m * n * B0.totalSize + 2 := by
  dsimp only [qPolyBlockChain]; rw [castDegNCABP_totalSize]
  have hp := parallelBlocksABP_totalSize n (by omega : 2 ≤ 3 * (m - 1 + 1))
    (chainPowerAux B0 hw0 hw3 (m - 1))
    (chainPowerAux_width_zero B0 hw0 hw3 (m - 1)) (chainPowerAux_width_last B0 hw0 hw3 (m - 1))
  have hc := chainPowerAux_totalSize B0 hw0 hw3 (m - 1)
  have hm1 : (m - 1 + 1) * B0.totalSize = m * B0.totalSize :=
    congrArg (· * B0.totalSize) (by omega)
  rw [hm1] at hc
  have hnc := congrArg (n * ·) hc; simp only [Nat.mul_add] at hnc
  have h2n : n * (m - 1) + n = n * m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  linarith [show n * (m * B0.totalSize) = m * n * B0.totalSize by ring,
    show n * (m + 1) = n * m + n by ring]

private theorem qPolyBlockChain_isMonotone {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : Nat} (hm : 1 ≤ m) {B0 : NCABP F 4 3} (hw0 : B0.width ⟨0, by omega⟩ = 1)
    (hw3 : B0.width ⟨3, by omega⟩ = 1) (hB0 : IsMonotoneNCABP B0) :
    IsMonotoneNCABP (qPolyBlockChain hm n B0 hw0 hw3) :=
  castDegNCABP_isMonotone _ (parallelBlocksABP_isMonotone _ _ _ _ (chainPowerAux_isMonotone B0 hw0 hw3 hB0 _))

private theorem qPolyBlockChain_isWeaklyMonotone {F : Type} [Field F] {m n : Nat} (hm : 1 ≤ m)
    {B0 : NCABP F 4 3} (hw0 : B0.width ⟨0, by omega⟩ = 1) (hw3 : B0.width ⟨3, by omega⟩ = 1)
    (hinit : ∀ q, B0.init q = 1) (hfin : ∀ q, B0.final q = 1) (hB0 : IsWeaklyMonotoneNCABP B0) :
    IsWeaklyMonotoneNCABP (qPolyBlockChain hm n B0 hw0 hw3) :=
  castDegNCABP_isWeaklyMonotone _ (parallelBlocksABP_isWeaklyMonotone _ _ _ _
    (fun _ => chainPowerAux_init_one B0 hw0 hw3 hinit _ _)
    (fun _ => chainPowerAux_final_one B0 hw0 hw3 hfin _ _)
    (chainPowerAux_isWeaklyMonotone B0 hw0 hw3 hinit hfin hB0 _))

private theorem qPoly_rank_3n_of_3x3 {F : Type} [Field F] {m n r t : Nat}
    (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (htm : t < m)
    (φ₀ : Fin 3 → (Fin r → Fin 4)) (ψ₀ : Fin 3 → (Fin (3 - r) → Fin 4))
    (A Ainv : Matrix (Fin 3) (Fin 3) F)
    (hA : ∀ c₁ c₂, nisanMat (pPoly F) 3 r (φ₀ c₁) (ψ₀ c₂) = A c₁ c₂)
    (hAA1 : A * Ainv = 1) (hAA2 : Ainv * A = 1) :
    3 * n ≤ (nisanMat (qPoly F m n) (3 * m) (3 * t + r)).rank := by
  have hsub := nisanMat_qPoly_shift_submatrix (F := F) (n := n) hm hr1 hr2 htm φ₀ ψ₀
  simp only [hA] at hsub
  have hr3n := blockDiagMatrix_rank _ A Ainv hsub hAA1 hAA2
  exact hr3n ▸ rank_submatrix_le _ _ _

private theorem qPoly_layer_rank_exact {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank =
      if k.val = 0 ∨ k.val = 3 * m then 1 else if k.val % 3 = 0 then n else 3 * n) ∧
    (∑ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank) + n = 7 * m * n + 2 := by
  let B80 := restrictFromH (hWeakMonABP8 F); let P8 := qPolyBlockChain hm n B80 rfl rfl
  have hP8_eval : P8.evalPoly = qPoly F m n :=
    qPolyBlockChain_evalPoly hm rfl rfl (fun _ => rfl) (fun _ => rfl) (restrictFromH_evalPoly (hWeakMonABP8_evalPoly F))
  have hrk : ∀ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank =
      if k.val = 0 ∨ k.val = 3 * m then 1 else if k.val % 3 = 0 then n else 3 * n := fun k => by
    by_cases hke : k.val = 0 ∨ k.val = 3 * m
    · simp only [hke, ↓reduceIte]; rcases hke with h0 | hl
      · rw [h0]; exact nisanMat_rank_zero_eq_one_of_ne_zero (qPoly_isHomog F m n) (qPoly_ne_zero F hm hn)
      · rw [hl]; exact nisanMat_rank_deg_eq_one_of_ne_zero (qPoly_isHomog F m n) (qPoly_ne_zero F hm hn)
    · simp only [hke, ↓reduceIte]
      have hub : (nisanMat (qPoly F m n) (3 * m) k.val).rank ≤ P8.width k := nisan91_abp_width_ge_rank P8 hP8_eval k
      have hC8_w : (chainPowerAux B80 rfl rfl (m - 1)).width ⟨k.val, by omega⟩ = if k.val % 3 = 0 then 1 else 3 := by
        have haux : ∀ (r k' : Nat) (hk1 : 1 ≤ k') (hk3 : k' < 3 * (r + 1)),
            (chainPowerAux B80 rfl rfl r).width ⟨k', by omega⟩ = if k' % 3 = 0 then 1 else 3 := fun r => by
          induction r with
          | zero => intro k' hk1 hk3; rcases (show k' = 1 ∨ k' = 2 by omega) with rfl | rfl <;> rfl
          | succ r' ih =>
              intro k' hk1 hk3
              change (glueNCABP (by omega : 1 ≤ 3 * (r' + 1)) (by omega : 1 ≤ 3)
                (chainPowerAux B80 rfl rfl r') B80 _).width ⟨k', by omega⟩ = _; dsimp only [glueNCABP]
              by_cases hle : k' ≤ 3 * (r' + 1)
              · rw [dite_eq_left_of_eq_true (eq_true hle)]
                by_cases heq : k' = 3 * (r' + 1)
                · simp only [show k' % 3 = 0 by omega, ↓reduceIte]
                  rw [show (⟨k', by omega⟩ : Fin (3 * (r' + 1) + 1)) = ⟨3 * (r' + 1), by omega⟩ from Fin.ext heq]
                  exact chainPowerAux_width_last B80 rfl rfl r'
                · exact ih k' hk1 (by omega)
              · rw [dite_eq_right_of_eq_false (eq_false hle)]
                rcases (show k' - 3 * (r' + 1) = 1 ∨ k' - 3 * (r' + 1) = 2 by omega) with h1 | h2 <;>
                  simp [show k' % 3 ≠ 0 by omega, B80, restrictFromH, hWeakMonABP8, *]
        exact haux (m - 1) k.val (by omega) (by omega)
      have hPw : P8.width k = if k.val % 3 = 0 then n else 3 * n := by
        dsimp only [P8, qPolyBlockChain]; rw [castDegNCABP_width]; dsimp only [parallelBlocksABP, parWidth]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hC8_w]; split_ifs <;> ring
      rw [hPw] at hub
      have hlb : (if k.val % 3 = 0 then n else 3 * n) ≤ (nisanMat (qPoly F m n) (3 * m) k.val).rank := by
        by_cases hmod0 : k.val % 3 = 0
        · simp only [hmod0, ↓reduceIte]; obtain ⟨t, ht, _, _⟩ : ∃ t, k.val = 3 * t ∧ 1 ≤ t ∧ t < m :=
            ⟨k.val / 3, by omega, by omega, by omega⟩
          let φ : Fin n → (Fin k.val → Fin (4 * n)) := fun j _ => blockVar n j 0
          let ψ : Fin n → (Fin (3 * m - k.val) → Fin (4 * n)) := fun j _ => blockVar n j 0
          have hsub : (nisanMat (qPoly F m n) (3 * m) k.val).submatrix φ ψ = 1 := by
            ext j₁ j₂; rw [Matrix.submatrix_apply, nisanMat, Matrix.one_apply]
            by_cases hj : j₁ = j₂
            · subst hj
              have hu_eq : List.ofFn (φ j₁) = (repWord t [0, 0, 0]).map (blockVar n j₁) := by
                apply List.ext_getElem; · simp [ht]
                · intro s hs _; simp only [List.length_ofFn, ht] at hs
                  simp only [List.getElem_map, List.getElem_ofFn, φ]
                  exact congrArg (blockVar n j₁) (repWord_getElem_zero t s hs (by simp [hs])).symm
              have hv_eq : List.ofFn (ψ j₁) = (repWord (m - t) [0, 0, 0]).map (blockVar n j₁) := by
                apply List.ext_getElem; · simp [ht]; omega
                · intro s hs _; simp only [List.length_ofFn, ht] at hs
                  simp only [List.getElem_map, List.getElem_ofFn, ψ]
                  exact congrArg (blockVar n j₁) (repWord_getElem_zero (m - t) s (by omega) (by simp; omega)).symm
              have hne : repWord t [(0 : Fin 4), 0, 0] ++ repWord (m - t) [0, 0, 0] ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              rw [hu_eq, hv_eq, ← List.map_append, ncCoeff_qPoly_map_block hm j₁ hne,
                pPoly_pow_split_ncCoeff (by omega : t + (m - t) = m) (by simp) (by simp),
                pPoly_pow_allZero_coeff t, pPoly_pow_allZero_coeff (m - t), one_mul]; simp
            · simp only [hj, ↓reduceIte]
              exact ncCoeff_qPoly_mixed_eq_zero m n hj (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
                (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)) (by simp [φ]) (by simp [ψ])
          have hrn : ((nisanMat (qPoly F m n) (3 * m) k.val).submatrix φ ψ).rank = n := by
            rw [hsub]; simp [Matrix.rank_of_isUnit (1 : Matrix (Fin n) (Fin n) F) isUnit_one]
          exact hrn.symm.trans_le (rank_submatrix_le _ φ ψ)
        · simp only [hmod0, ↓reduceIte]; by_cases hmod1 : k.val % 3 = 1
          · obtain ⟨t, ht1, htm⟩ : ∃ t, k.val = 3 * t + 1 ∧ t < m := ⟨k.val / 3, by omega, by omega⟩; rw [ht1]
            let φ₀ : Fin 3 → (Fin 1 → Fin 4) := fun r _ => ![0, 1, 2] r
            let ψ₀ : Fin 3 → (Fin 2 → Fin 4) := ![ ![0, 0], ![0, 1], ![1, 0] ]
            let A₁ : Matrix (Fin 3) (Fin 3) F := !![1, 0, 1; 0, 1, 0; 0, 1, 1]
            let A₁inv : Matrix (Fin 3) (Fin 3) F := !![1, 1, -1; 0, 1, 0; 0, -1, 1]
            exact qPoly_rank_3n_of_3x3 hm (le_refl 1) (by omega) htm φ₀ ψ₀ A₁ A₁inv
              (fun c₁ c₂ => by rw [nisanMat, list_ofFn_1, list_ofFn_2]; fin_cases c₁ <;> fin_cases c₂ <;>
                simp [φ₀, ψ₀, ncCoeff_pPoly_triple, hMat, vecA, vecB, vecC, A₁])
              (by ext r c; fin_cases r <;> fin_cases c <;> simp [A₁, A₁inv, Matrix.mul_apply, Fin.sum_univ_three])
              (by ext r c; fin_cases r <;> fin_cases c <;> simp [A₁, A₁inv, Matrix.mul_apply, Fin.sum_univ_three])
          · obtain ⟨t, ht2, htm⟩ : ∃ t, k.val = 3 * t + 2 ∧ t < m := ⟨k.val / 3, by omega, by omega⟩; rw [ht2]
            let φ₀ : Fin 3 → (Fin 2 → Fin 4) := ![ ![0, 0], ![1, 0], ![3, 1] ]
            let ψ₀ : Fin 3 → (Fin 1 → Fin 4) := fun c _ => ![0, 1, 2] c
            let A₂ : Matrix (Fin 3) (Fin 3) F := !![1, 0, 1; 0, 1, 0; 0, 0, (1 / 2 : F)]
            let A₂inv : Matrix (Fin 3) (Fin 3) F := !![1, 0, -2; 0, 1, 0; 0, 0, 2]
            exact qPoly_rank_3n_of_3x3 hm (by omega) (le_refl 2) htm φ₀ ψ₀ A₂ A₂inv
              (fun c₁ c₂ => by rw [nisanMat, list_ofFn_2, list_ofFn_1]; fin_cases c₁ <;> fin_cases c₂ <;>
                simp [φ₀, ψ₀, ncCoeff_pPoly_triple, hMat, vecA, vecB, vecC, vecD, A₂])
              (by ext r c; fin_cases r <;> fin_cases c <;> simp [A₂, A₂inv, Matrix.mul_apply, Fin.sum_univ_three])
              (by ext r c; fin_cases r <;> fin_cases c <;> simp [A₂, A₂inv, Matrix.mul_apply, Fin.sum_univ_three])
      omega
  refine ⟨hrk, ?_⟩; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_congr rfl fun k _ => hrk k, sum_block_layers (fun x =>
    if x = 0 ∨ x = 3 * (m' + 1) then 1 else if x % 3 = 0 then n else 3 * n) m']
  have h1 : (∑ t : Fin (m' + 1), ((if 3 * t.val + 1 = 0 ∨ 3 * t.val + 1 = 3 * (m' + 1) then 1
        else if (3 * t.val + 1) % 3 = 0 then n else 3 * n) +
       (if 3 * t.val + 2 = 0 ∨ 3 * t.val + 2 = 3 * (m' + 1) then 1
        else if (3 * t.val + 2) % 3 = 0 then n else 3 * n))) = (m' + 1) * (6 * n) := by
    calc _ = ∑ _ : Fin (m' + 1), 6 * n := Finset.sum_congr rfl fun t _ => by
          have := t.isLt; simp only [show ¬ (3 * t.val + 1 = 0 ∨ 3 * t.val + 1 = 3 * (m' + 1)) by omega,
            show ¬ (3 * t.val + 2 = 0 ∨ 3 * t.val + 2 = 3 * (m' + 1)) by omega,
            show (3 * t.val + 1) % 3 ≠ 0 by omega, show (3 * t.val + 2) % 3 ≠ 0 by omega, ↓reduceIte]; ring
      _ = (m' + 1) * (6 * n) := by simp
  have h2 : (∑ t : Fin m', if 3 * (t.val + 1) = 0 ∨ 3 * (t.val + 1) = 3 * (m' + 1) then 1
      else if (3 * (t.val + 1)) % 3 = 0 then n else 3 * n) = m' * n := by
    calc _ = ∑ _ : Fin m', n := Finset.sum_congr rfl fun t _ => by
          have := t.isLt; simp only [show ¬ (3 * (t.val + 1) = 0 ∨ 3 * (t.val + 1) = 3 * (m' + 1)) by omega,
            show (3 * (t.val + 1)) % 3 = 0 by omega, ↓reduceIte]
      _ = m' * n := by simp
  rw [h1, h2]; simp only [true_or, or_true, ↓reduceIte]; nlinarith

-- Left/right decomposition of `evalSeg` over segment lengths `m₁ + m₂`.
private theorem ncabp_evalSeg_add {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) (k m₁ : Nat) :
    ∀ (m₂ : Nat) (hkm : k + (m₁ + m₂) ≤ d) (u : Fin m₁ → Fin n) (v : Fin m₂ → Fin n) p q,
    B.evalSeg k (m₁ + m₂) hkm (finWordAppend u v) p q =
      ∑ r : Fin (B.width ⟨k + m₁, by omega⟩), B.evalSeg k m₁ (by omega) u p r * B.evalSeg (k + m₁) m₂
        (by omega) v r (Fin.cast (congrArg B.width (Fin.ext (Nat.add_assoc k m₁ m₂).symm)) q)
  | 0, hkm, u, v, p, q => by
      rw [show finWordAppend u v = u from funext fun i => by simp [finWordAppend]]
      simp only [NCABP.evalSeg, Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.cast (congrArg B.width (Fin.ext (Nat.add_assoc k m₁ 0).symm)) q)]
      · simp
      · intro r _ hr; rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | m₂ + 1, hkm, u, v, p, q => by
      have ih := ncabp_evalSeg_add B k m₁ m₂ (by omega) u (fun t => v t.castSucc) p
      have hcast : (fun j : Fin (m₁ + m₂) => finWordAppend u v j.castSucc) = finWordAppend u (fun t => v t.castSucc) :=
        funext fun j => by simp only [finWordAppend, Fin.val_castSucc]; split_ifs <;> rfl
      have hlast : finWordAppend u v ⟨m₁ + m₂, Nat.lt_succ_self _⟩ = v ⟨m₂, Nat.lt_succ_self _⟩ := by
        simp [finWordAppend]
      change (∑ r', B.evalSeg k (m₁ + m₂) (by omega) (fun j => finWordAppend u v j.castSucc) p r' *
        B.edge (k + (m₁ + m₂)) hkm (finWordAppend u v ⟨m₁ + m₂, Nat.lt_succ_self _⟩) r' q) = _
      rw [hcast, hlast]; simp_rw [ih, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; simp only [mul_assoc, ← Finset.mul_sum]; congr 1
      refine Fintype.sum_equiv (finCongr (congrArg B.width (Fin.ext (Nat.add_assoc k m₁ m₂).symm))) _ _ fun r' => ?_
      exact congrArg₂ (· * ·) rfl (ncabp_edge_congr' B hkm (by omega) (Nat.add_assoc k m₁ m₂).symm rfl rfl (by simp))

-- Single-step left peeling of `NCABP.suffixVec`.
private theorem ncabp_suffixVec_step {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k + 1 ≤ d) (u : Fin (d - k) → Fin n) (v : Fin (B.width ⟨k, by omega⟩)) :
    B.suffixVec k (by omega) u v = ∑ r : Fin (B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩),
      B.edge k hk (u ⟨0, by omega⟩) v r * B.suffixVec (k + 1) hk (fun s => u ⟨s.val + 1, by omega⟩) r := by
  let a₁ : Fin 1 → Fin n := fun _ => u ⟨0, by omega⟩
  let z : Fin (d - (k + 1)) → Fin n := fun s => u ⟨s.val + 1, by omega⟩
  have hseg := ncabp_evalSeg_add B k 1 (d - (k + 1)) (by omega) a₁ z v
  have hu_gen : ∀ (m : Nat) (hm : m = d - k) (w' : Fin m → Fin n) (hw' : ∀ i, w' i = u ⟨i.val, by omega⟩)
      (q : Fin (B.width ⟨k + m, by omega⟩)), B.evalSeg k m (by omega) w' v q =
      B.evalSeg k (d - k) (by omega) u v (Fin.cast (congrArg B.width (Fin.ext (by dsimp only; omega))) q) := by
    intro m hm w' hw' q; subst hm; have : w' = u := funext hw'; subst this; rfl
  have hsm : ∀ q : Fin (B.width ⟨k + (d - k), by omega⟩), B.evalSeg k (d - k) (by omega) u v q =
      ∑ r : Fin (B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩), B.edge k hk (u ⟨0, by omega⟩) v r *
        B.evalSeg (k + 1) (d - (k + 1)) (by omega) z r
          (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q) := fun q => by
    have hq_idx : (⟨k + (1 + (d - (k + 1))), by omega⟩ : Fin (d + 1)) = ⟨k + (d - k), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h1 := hu_gen (1 + (d - (k + 1))) (by omega) (finWordAppend a₁ z)
      (fun i => by simp only [finWordAppend, a₁, z]; split_ifs with h
                   · simp [show i.val = 0 by omega]
                   · exact congrArg u (Fin.ext (by dsimp; omega)))
      (Fin.cast (congrArg B.width hq_idx.symm) q)
    rw [show Fin.cast (congrArg B.width hq_idx) (Fin.cast (congrArg B.width hq_idx.symm) q) = q from Fin.ext rfl,
      hseg] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_; simp only [NCABP.evalSeg, Matrix.one_mul, a₁]
    exact congrArg₂ (· * ·) (ncabp_edge_congr' B (by omega) hk (by omega) rfl rfl rfl) (congrArg _ (Fin.ext rfl))
  unfold NCABP.suffixVec; simp only [mulVec, dotProduct]; simp_rw [hsm, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (finCongr (congrArg B.width (Fin.ext (by dsimp; omega)))) _ _ fun q => rfl

/-- Monotone total size lower bound `(8 * m * n - n + 2) ≤ B.totalSize` for `qPoly F m n`. -/
theorem qPoly_monotone_size_ge {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : Nat}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {B : NCABP F (4 * n) (3 * m)} (hB : IsMonotoneNCABP B)
    (hev : B.evalPoly = qPoly F m n) : 8 * m * n - n + 2 ≤ B.totalSize := by
  let S (j : Fin n) (k : Nat) (hk : k ≤ 3 * m) : Finset (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) :=
    Finset.univ.filter fun v => (∃ u : Fin k → Fin 4, 0 < B.prefixVec k hk (blockVar n j ∘ u) v) ∧
      (∃ w : Fin (3 * m - k) → Fin 4, 0 < B.suffixVec k hk (blockVar n j ∘ w) v)
  have hS_disj : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 3 * m) (j₁ j₂ : Fin n),
      j₁ ≠ j₂ → Disjoint (S j₁ k (Nat.le_of_lt hk2)) (S j₂ k (Nat.le_of_lt hk2)) := by
    intro k hk1 hk2 j₁ j₂ hne; rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv1).2.1; obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv2).2.2
    have hnn := prefixMat_suffixMat_nonneg B hB k (Nat.le_of_lt hk2)
    have hpos : 0 < dotProduct (B.prefixVec k (Nat.le_of_lt hk2) (blockVar n j₁ ∘ u))
        (B.suffixVec k (Nat.le_of_lt hk2) (blockVar n j₂ ∘ w)) := lt_of_lt_of_le (mul_pos hu hw)
      (Finset.single_le_sum (f := fun v' => B.prefixVec k (Nat.le_of_lt hk2) (blockVar n j₁ ∘ u) v' *
        B.suffixVec k (Nat.le_of_lt hk2) (blockVar n j₂ ∘ w) v')
        (fun v' _ => mul_nonneg (hnn.1 _ _) (hnn.2 _ _)) (Finset.mem_univ v))
    rw [← B.ncCoeff_evalPoly_append k (Nat.le_of_lt hk2), hev,
      ncCoeff_qPoly_mixed_eq_zero m n hne (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, hk1⟩, rfl⟩))
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)) (by simp) (by simp)] at hpos
    exact hpos.false
  have hsum_S_le : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 3 * m),
      ∑ j : Fin n, (S j k (Nat.le_of_lt hk2)).card ≤ B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk2)⟩ := by
    intro k hk1 hk2
    have hbu := Finset.card_le_univ ((Finset.univ : Finset (Fin n)).biUnion fun j => S j k (Nat.le_of_lt hk2))
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hS_disj k hk1 hk2 j₁ j₂ hne)] at hbu
    simpa [Fintype.card_fin] using hbu
  have hzero_coeff : ∀ j : Fin n, ∀ a b : Nat, a + b = 3 * m →
      ncCoeff (List.ofFn (fun _ : Fin a => blockVar n j 0) ++
        List.ofFn (fun _ : Fin b => blockVar n j 0)) (qPoly F m n) = 1 := by
    intro j a b hab
    have hl : (List.ofFn (fun _ : Fin a => (0 : Fin 4)) ++ List.ofFn (fun _ : Fin b => (0 : Fin 4))) =
        repWord m [0, 0, 0] := by
      apply List.ext_getElem; · simp [hab]
      · intro s hs _; simp only [List.length_append, List.length_ofFn] at hs
        rw [repWord_getElem_zero m s (by omega) (by simp; omega)]
        by_cases hsa : s < a; · simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
    have hmap : List.ofFn (fun _ : Fin a => blockVar n j 0) ++ List.ofFn (fun _ : Fin b => blockVar n j 0) =
        (List.ofFn (fun _ : Fin a => (0 : Fin 4)) ++ List.ofFn (fun _ : Fin b => (0 : Fin 4))).map (blockVar n j) := by
      rw [List.map_append]; congr 1 <;> (apply List.ext_getElem <;> simp)
    rw [hmap, hl, ncCoeff_qPoly_map_block hm j (fun h => by have := congrArg List.length h; simp at this; omega),
      pPoly_pow_allZero_coeff m]
  have hw_end_pos : ∀ (k : Nat) (hk : k ≤ 3 * m), 1 ≤ B.width ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk; by_contra hlt; have hwz : B.width ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := by omega
    have h0 := hzero_coeff ⟨0, hn⟩ k (3 * m - k) (by omega)
    rw [← hev, B.ncCoeff_evalPoly_append k hk, dotProduct, show (Finset.univ :
      Finset (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩))) = ∅ from
        Finset.univ_eq_empty_iff.mpr ⟨fun x => by have := x.isLt; omega⟩, Finset.sum_empty] at h0
    exact zero_ne_one h0
  have hS_mid_ge : ∀ (t : Nat) (ht1 : 1 ≤ t) (htm : t < m) (j : Fin n),
      1 ≤ (S j (3 * t) (by omega)).card := fun t ht1 htm j => by
    let u₀ : Fin (3 * t) → Fin 4 := fun _ => 0; let w₀ : Fin (3 * m - 3 * t) → Fin 4 := fun _ => 0
    have hc : 0 < ncCoeff (List.ofFn (blockVar n j ∘ u₀) ++ List.ofFn (blockVar n j ∘ w₀)) B.evalPoly := by
      rw [hev]; exact (hzero_coeff j (3 * t) (3 * m - 3 * t) (by omega)).symm ▸ zero_lt_one
    rw [B.ncCoeff_evalPoly_append (3 * t) (by omega)] at hc
    obtain ⟨v, hv⟩ : ∃ v : Fin (B.width ⟨3 * t, by omega⟩),
        0 < B.prefixVec (3 * t) (by omega) (blockVar n j ∘ u₀) v *
          B.suffixVec (3 * t) (by omega) (blockVar n j ∘ w₀) v := by
      by_contra hall; push Not at hall; exact not_lt_of_ge (Finset.sum_nonpos fun v' _ => hall v') hc
    have hnn := prefixMat_suffixMat_nonneg B hB (3 * t) (by omega)
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u₀, lt_of_le_of_ne (hnn.1 _ _) fun h0 => by rw [← h0, zero_mul] at hv; exact hv.false⟩,
      ⟨w₀, lt_of_le_of_ne (hnn.2 _ _) fun h0 => by rw [← h0, mul_zero] at hv; exact hv.false⟩⟩⟩
  have hS_pair_ge : ∀ (t : Fin m) (j : Fin n),
      7 ≤ (S j (3 * t.val + 1) (by have := t.isLt; omega)).card +
        (S j (3 * t.val + 2) (by have := t.isLt; omega)).card := by
    intro t j; have htm := t.isLt
    let k₀ := 3 * t.val; let k₁ := 3 * t.val + 1; let k₂ := 3 * t.val + 2; let k₃ := 3 * t.val + 3
    let S₁ := S j k₁ (by omega); let S₂ := S j k₂ (by omega)
    let e₁ := (Finset.equivFin S₁).symm; let e₂ := (Finset.equivFin S₂).symm
    let zPre : Fin k₀ → Fin (4 * n) := fun _ => blockVar n j 0
    let zSuf : Fin (3 * m - k₃) → Fin (4 * n) := fun _ => blockVar n j 0
    let Bjt : NCABP F 4 3 :=
      { width := fun l => if l.val = 0 ∨ l.val = 3 then 1 else if l.val = 1 then S₁.card else S₂.card
        init := fun _ => 1
        final := fun _ => 1
        edge := fun l _ a p q =>
          if hl0 : l = 0 then ∑ v₀, B.prefixVec k₀ (by omega) zPre v₀ * B.edge k₀ (by omega) (blockVar n j a) v₀
              (e₁ (Fin.cast (by simp [hl0]) q)).1
          else if hl1 : l = 1 then B.edge k₁ (by omega) (blockVar n j a)
              (e₁ (Fin.cast (by simp [hl1]) p)).1 (e₂ (Fin.cast (by simp [hl1]) q)).1
          else have hl2 : l = 2 := by omega
            ∑ v₃, B.edge k₂ (by omega) (blockVar n j a) (e₂ (Fin.cast (by simp [hl2]) p)).1 v₃ *
              B.suffixVec k₃ (by omega) zSuf v₃ }
    have hnn0 := prefixMat_suffixMat_nonneg B hB k₀ (by omega)
    have hnn3 := prefixMat_suffixMat_nonneg B hB k₃ (by omega)
    have hBjt_mon : IsMonotoneNCABP Bjt := ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun l _ a p q => by
      dsimp only [Bjt]; by_cases hl0 : l = 0
      · rw [dite_eq_left_of_eq_true (eq_true hl0)]
        exact Finset.sum_nonneg fun v₀ _ => mul_nonneg (hnn0.1 _ _) (hB.2.2 _ _ _ _ _)
      · rw [dite_eq_right_of_eq_false (eq_false hl0)]; by_cases hl1 : l = 1
        · rw [dite_eq_left_of_eq_true (eq_true hl1)]; exact hB.2.2 _ _ _ _ _
        · rw [dite_eq_right_of_eq_false (eq_false hl1)]
          exact Finset.sum_nonneg fun v₃ _ => mul_nonneg (hB.2.2 _ _ _ _ _) (hnn3.2 _ _)⟩
    have hBjt_eval : Bjt.evalPoly = pPoly F := by
      apply eq_of_isHomog_of_ncCoeff_ofFn Bjt.evalPoly_isHomog (pPoly_isHomog F)
      intro w; rw [ncCoeff_evalPoly_deg3_unit _ rfl rfl (fun _ => rfl) (fun _ => rfl)]
      let P_w : Fin (B.width ⟨k₁, by omega⟩) → F := fun v₁ =>
        ∑ v₀, B.prefixVec k₀ (by omega) zPre v₀ * B.edge k₀ (by omega) (blockVar n j (w 0)) v₀ v₁
      let E_w : Fin (B.width ⟨k₁, by omega⟩) → Fin (B.width ⟨k₂, by omega⟩) → F := fun v₁ v₂ =>
        B.edge k₁ (by omega) (blockVar n j (w 1)) v₁ v₂
      let R_w : Fin (B.width ⟨k₂, by omega⟩) → F := fun v₂ =>
        ∑ v₃, B.edge k₂ (by omega) (blockVar n j (w 2)) v₂ v₃ * B.suffixVec k₃ (by omega) zSuf v₃
      let W₀ : Fin (3 * m) → Fin (4 * n) := fun s =>
        if hs0 : s.val < k₀ then blockVar n j 0
        else if hs3 : s.val < k₃ then blockVar n j (w ⟨s.val - k₀, by omega⟩) else blockVar n j 0
      have hW_eval : ncCoeff (List.ofFn W₀) B.evalPoly = ncCoeff (List.ofFn w) (pPoly F) := by
        let wL : List (Fin 4) := repWord t.val [0, 0, 0] ++ (List.ofFn w ++ repWord (m - 1 - t.val) [0, 0, 0])
        have hW_map : List.ofFn W₀ = wL.map (blockVar n j) := by
          apply List.ext_getElem; · simp [wL]; omega
          · intro s hs _; simp only [List.length_ofFn, List.getElem_map, List.getElem_ofFn, W₀, wL] at hs ⊢
            by_cases hs0 : s < k₀
            · have hs0' : s < (repWord t.val [(0 : Fin 4), 0, 0]).length := by rw [repWord_zero_length]; exact hs0
              rw [dite_eq_left_of_eq_true (eq_true hs0), List.getElem_append_left hs0',
                repWord_getElem_zero t.val s hs0 hs0']
            · have hs0' : (repWord t.val [(0 : Fin 4), 0, 0]).length ≤ s := by simp; exact Nat.le_of_not_lt hs0
              rw [dite_eq_right_of_eq_false (eq_false hs0), List.getElem_append_right hs0']
              by_cases hs3 : s < k₃
              · have hk3' : s - (repWord t.val [(0 : Fin 4), 0, 0]).length < (List.ofFn w).length := by
                  simp [k₃] at hs0 hs3 ⊢; omega
                rw [dite_eq_left_of_eq_true (eq_true hs3), List.getElem_append_left hk3', List.getElem_ofFn]
                congr 1; exact Fin.ext (by simp [k₀])
              · have hk3' : (List.ofFn w).length ≤ s - (repWord t.val [(0 : Fin 4), 0, 0]).length := by
                  simp [k₃] at hs3 ⊢; omega
                rw [dite_eq_right_of_eq_false (eq_false hs3), List.getElem_append_right hk3']
                simp only [repWord_zero_length, List.length_ofFn]
                exact congrArg (blockVar n j) (repWord_getElem_zero (m - 1 - t.val) (s - 3 * t.val - 3)
                  (by simp [k₃] at hs3; omega) (by rw [repWord_zero_length]; simp [k₃] at hs3; omega)).symm
        rw [hev, hW_map, ncCoeff_qPoly_map_block hm j (fun h => by have := congrArg List.length h; simp [wL] at this)]
        dsimp only [wL]
        rw [pPoly_pow_split_ncCoeff (by omega : t.val + (m - t.val) = m) (by simp) (by simp; omega),
          pPoly_pow_allZero_coeff t.val, one_mul]
        have hsp2 := pPoly_pow_split_ncCoeff (F := F) (m := m - t.val) (by omega : 1 + (m - 1 - t.val) = m - t.val)
          (u := List.ofFn w) (v := repWord (m - 1 - t.val) [0, 0, 0]) (by simp) (by simp)
        rw [pow_one] at hsp2; rw [hsp2, pPoly_pow_allZero_coeff (m - 1 - t.val), mul_one]
      let uPre : Fin k₁ → Fin (4 * n) := wordSnoc zPre (blockVar n j (w 0))
      let uSuf : Fin (3 * m - k₁) → Fin (4 * n) := fun i =>
        finWordAppend (fun t' : Fin 2 => blockVar n j (w ⟨t'.val + 1, by omega⟩)) zSuf
          (Fin.cast (by dsimp only [k₁, k₃]; omega) i)
      have hP_pre : ∀ v₁,
          B.prefixVec k₁ (by omega) (blockVar n j ∘ wordSnoc (fun _ => 0) (w 0)) v₁ = P_w v₁ := fun v₁ => by
        have hev1 : B.evalPrefix k₁ (by omega) (blockVar n j ∘ wordSnoc (fun _ => 0) (w 0)) =
            B.evalPrefix k₀ (by omega) zPre * B.edge k₀ (by omega) (blockVar n j (w 0)) := by
          rw [NCABP.evalPrefix]; congr 2
          · funext s; simp [wordSnoc, zPre]
          · dsimp only [Function.comp_apply, wordSnoc]; exact congrArg (blockVar n j) (Fin.snoc_last _ _)
        unfold NCABP.prefixVec; rw [hev1, ← Matrix.vecMul_vecMul]; rfl
      have hP_eq : ∀ v₁, B.prefixVec k₁ (by omega) uPre v₁ = P_w v₁ := fun v₁ => by
        rw [← hP_pre v₁]; congr 1; funext s; simp only [Function.comp_apply, uPre, wordSnoc, Fin.snoc]
        split_ifs <;> simp [zPre]
      have hR_eq : ∀ v₁, B.suffixVec k₁ (by omega) uSuf v₁ = ∑ v₂, E_w v₁ v₂ * R_w v₂ := fun v₁ => by
        rw [ncabp_suffixVec_step B k₁ (by omega) uSuf v₁,
          show uSuf ⟨0, by omega⟩ = blockVar n j (w 1) from by simp [uSuf, finWordAppend]]
        refine Finset.sum_congr rfl fun v₂ _ => congrArg (E_w v₁ v₂ * ·) ?_
        rw [ncabp_suffixVec_step B k₂ (by omega)]; dsimp only
        rw [show uSuf ⟨1, by omega⟩ = blockVar n j (w 2) from by simp [uSuf, finWordAppend],
          show (fun s' : Fin (3 * m - (k₂ + 1)) => uSuf ⟨s'.val + 1 + 1, by omega⟩) = zSuf from
            funext fun s' => by simp [uSuf, finWordAppend, zSuf]]
      have hB_split : ncCoeff (List.ofFn W₀) B.evalPoly = ∑ v₁, ∑ v₂, P_w v₁ * E_w v₁ v₂ * R_w v₂ := by
        have hW_app : List.ofFn W₀ = List.ofFn uPre ++ List.ofFn uSuf := by
          apply List.ext_getElem; · simp; omega
          · intro s hs _; simp only [List.length_ofFn] at hs; by_cases hs1 : s < k₁
            · have hs1' : s < (List.ofFn uPre).length := by simp; omega
              rw [List.getElem_append_left hs1']; simp only [List.getElem_ofFn, uPre, wordSnoc, Fin.snoc]
              by_cases hs0 : s < k₀
              · rw [dite_eq_left_of_eq_true (eq_true hs0)]; simp [W₀, zPre, hs0]
              · have hs_eq : s = k₀ := by omega
                have hsk3 : s < k₃ := by omega
                rw [dite_eq_right_of_eq_false (eq_false hs0)]; dsimp only [W₀]
                rw [dite_eq_right_of_eq_false (eq_false hs0), dite_eq_left_of_eq_true (eq_true hsk3)]; simp [hs_eq, k₀]
            · have hs1' : (List.ofFn uPre).length ≤ s := by simp; omega
              rw [List.getElem_append_right hs1']
              simp only [List.getElem_ofFn, List.length_ofFn, uSuf, finWordAppend, Fin.val_cast]
              by_cases hs2 : s - k₁ < 2
              · rw [dite_eq_left_of_eq_true (eq_true hs2)]; dsimp only [W₀]
                rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
                exact congrArg (blockVar n j) (congrArg w (Fin.ext (by dsimp [k₀, k₁]; omega)))
              · rw [dite_eq_right_of_eq_false (eq_false hs2)]
                simp [W₀, show ¬ (s < k₀) by omega, show ¬ (s < k₃) by omega, zSuf]
        rw [hW_app, B.ncCoeff_evalPoly_append k₁ (by omega), dotProduct]
        simp only [hP_eq, hR_eq, Finset.mul_sum, mul_assoc]
      have hS_drop : ∀ v₁ v₂, (v₁ ∉ S₁ ∨ v₂ ∉ S₂) → P_w v₁ * E_w v₁ v₂ * R_w v₂ = 0 := by
        intro v₁ v₂ hnot
        have hPnn : 0 ≤ P_w v₁ := Finset.sum_nonneg fun v₀ _ => mul_nonneg (hnn0.1 _ _) (hB.2.2 _ _ _ _ _)
        have hEnn : 0 ≤ E_w v₁ v₂ := hB.2.2 _ _ _ _ _
        have hRnn : 0 ≤ R_w v₂ := Finset.sum_nonneg fun v₃ _ => mul_nonneg (hB.2.2 _ _ _ _ _) (hnn3.2 _ _)
        rcases hnot with hv1 | hv2
        · by_cases hp0 : P_w v₁ = 0; · simp [hp0]
          · have hws := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨wordSnoc (fun _ => 0) (w 0), hP_pre v₁ ▸ lt_of_le_of_ne hPnn (Ne.symm hp0)⟩, h⟩) hv1
            push Not at hws
            let wSuf : Fin (3 * m - k₁) → Fin 4 := fun s => if s.val = 0 then w 1 else if s.val = 1 then w 2 else 0
            have hmap : blockVar n j ∘ wSuf = uSuf := funext fun s => by
              simp only [Function.comp_apply, wSuf, uSuf, finWordAppend, zSuf]
              by_cases hs0 : s.val = 0
              · simp [hs0]
              · by_cases hs1 : s.val = 1
                · simp [hs1]
                · simp [hs0, hs1, show ¬ (s.val < 2) by omega]
            have hsuf_le := hws wSuf; rw [hmap, hR_eq] at hsuf_le
            have hge := Finset.single_le_sum (f := fun v₂' => E_w v₁ v₂' * R_w v₂')
              (fun v₂' _ => mul_nonneg (hB.2.2 _ _ _ _ _)
                (Finset.sum_nonneg fun v₃ _ => mul_nonneg (hB.2.2 _ _ _ _ _) (hnn3.2 _ _))) (Finset.mem_univ v₂)
            rw [mul_assoc, le_antisymm (hge.trans hsuf_le) (mul_nonneg hEnn hRnn), mul_zero]
        · by_cases hr0 : R_w v₂ = 0; · simp [hr0]
          · let wSuf₂ : Fin (3 * m - k₂) → Fin 4 := fun s => if s.val = 0 then w 2 else 0
            have hR2 : B.suffixVec k₂ (by omega) (blockVar n j ∘ wSuf₂) v₂ = R_w v₂ := by
              rw [ncabp_suffixVec_step B k₂ (by omega),
                show (fun s : Fin (3 * m - k₃) => (blockVar n j ∘ wSuf₂) ⟨s.val + 1, by omega⟩) = zSuf from
                  funext fun s => by simp [wSuf₂, zSuf]]
              simp only [Function.comp_apply, wSuf₂, ↓reduceIte]; rfl
            have hwp := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
              ⟨wSuf₂, hR2 ▸ lt_of_le_of_ne hRnn (Ne.symm hr0)⟩⟩) hv2
            push Not at hwp
            let wPre₂ : Fin k₂ → Fin 4 := wordSnoc (wordSnoc (fun _ => 0) (w 0)) (w 1)
            have hP2 : B.prefixVec k₂ (by omega) (blockVar n j ∘ wPre₂) v₂ = ∑ v₁', P_w v₁' * E_w v₁' v₂ := by
              have hev2 : B.evalPrefix k₂ (by omega) (blockVar n j ∘ wPre₂) =
                  B.evalPrefix k₁ (by omega) (blockVar n j ∘ wordSnoc (fun _ => 0) (w 0)) *
                  B.edge k₁ (by omega) (blockVar n j (w 1)) := by
                rw [NCABP.evalPrefix]; congr 2
                · funext s; simp [wPre₂, wordSnoc]
                · dsimp only [Function.comp_apply, wPre₂, wordSnoc]; exact congrArg (blockVar n j) (Fin.snoc_last _ _)
              unfold NCABP.prefixVec; rw [hev2, ← Matrix.vecMul_vecMul]; simp only [Matrix.vecMul, dotProduct]
              exact Finset.sum_congr rfl fun v₁' _ =>
                congrArg (· * E_w v₁' v₂) (by simpa [NCABP.prefixVec, Matrix.vecMul, dotProduct] using hP_pre v₁')
            have hpre_le := hwp wPre₂; rw [hP2] at hpre_le
            have hge := Finset.single_le_sum (f := fun v₁' => P_w v₁' * E_w v₁' v₂)
              (fun v₁' _ => mul_nonneg (Finset.sum_nonneg fun v₀ _ =>
                mul_nonneg (hnn0.1 _ _) (hB.2.2 _ _ _ _ _)) (hB.2.2 _ _ _ _ _)) (Finset.mem_univ v₁)
            rw [le_antisymm (hge.trans hpre_le) (mul_nonneg hPnn hEnn), zero_mul]
      rw [← hW_eval, hB_split]
      have hsub1 : (∑ v₁, ∑ v₂, P_w v₁ * E_w v₁ v₂ * R_w v₂) = ∑ v₁ ∈ S₁, ∑ v₂ ∈ S₂, P_w v₁ * E_w v₁ v₂ * R_w v₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ S₁) fun v₁ _ hv1 =>
          Finset.sum_eq_zero fun v₂ _ => hS_drop v₁ v₂ (Or.inl hv1)]
        exact Finset.sum_congr rfl fun v₁ _ =>
          (Finset.sum_subset (Finset.subset_univ S₂) fun v₂ _ hv2 => hS_drop v₁ v₂ (Or.inr hv2)).symm
      rw [hsub1, ← Finset.sum_coe_sort S₁, (Fintype.sum_equiv e₁ _ _ fun _ => rfl).symm,
        (Fintype.sum_equiv (finCongr (rfl : Bjt.width ⟨1, by omega⟩ = S₁.card)) _ _ fun _ => rfl).symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_coe_sort S₂, (Fintype.sum_equiv e₂ _ _ fun _ => rfl).symm,
        (Fintype.sum_equiv (finCongr (rfl : Bjt.width ⟨2, by omega⟩ = S₂.card)) _ _ fun _ => rfl).symm]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Bjt, P_w, E_w, R_w]; simp only [↓reduceDIte, Nat.one_ne_zero]; rfl
    have h9 := pPoly_monotone_size_ge_nine_of_smul hBjt_mon zero_lt_one (by simpa using hBjt_eval)
    have hsz : Bjt.totalSize = 1 + S₁.card + S₂.card + 1 := by
      unfold NCABP.totalSize; rw [Fin.sum_univ_four]; dsimp [Bjt]
    dsimp only [S₁, S₂, k₁, k₂] at hsz; omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdec := sum_block_layers (fun k => if hk : k ≤ 3 * (m' + 1) then B.width ⟨k, Nat.lt_succ_of_le hk⟩ else 0) m'
  have htot : B.totalSize = ∑ k : Fin (3 * (m' + 1) + 1),
      (if hk : k.val ≤ 3 * (m' + 1) then B.width ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0) := by
    unfold NCABP.totalSize; refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left_of_eq_true (eq_true (Nat.le_of_lt_succ k.isLt))]
  rw [htot, hdec]; simp only [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _)),
    dite_eq_left_of_eq_true (eq_true (le_refl (3 * (m' + 1))))]
  have hpair_sum : 7 * (m' + 1) * n ≤ ∑ t : Fin (m' + 1),
      ((if hk : 3 * t.val + 1 ≤ 3 * (m' + 1) then B.width ⟨3 * t.val + 1, Nat.lt_succ_of_le hk⟩ else 0) +
       (if hk : 3 * t.val + 2 ≤ 3 * (m' + 1) then B.width ⟨3 * t.val + 2, Nat.lt_succ_of_le hk⟩ else 0)) := by
    calc 7 * (m' + 1) * n = ∑ _ : Fin (m' + 1), ∑ _ : Fin n, 7 := by simp; ring
      _ ≤ ∑ t : Fin (m' + 1), ∑ j : Fin n, ((S j (3 * t.val + 1) (by have := t.isLt; omega)).card +
            (S j (3 * t.val + 2) (by have := t.isLt; omega)).card) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hS_pair_ge t j
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
          have ht := t.isLt
          rw [Finset.sum_add_distrib, dite_eq_left_of_eq_true (eq_true (by omega : 3 * t.val + 1 ≤ _)),
            dite_eq_left_of_eq_true (eq_true (by omega : 3 * t.val + 2 ≤ _))]
          exact Nat.add_le_add (hsum_S_le (3 * t.val + 1) (by omega) (by omega))
            (hsum_S_le (3 * t.val + 2) (by omega) (by omega))
  have hmid_sum : m' * n ≤ ∑ t : Fin m',
      if hk : 3 * (t.val + 1) ≤ 3 * (m' + 1) then B.width ⟨3 * (t.val + 1), Nat.lt_succ_of_le hk⟩ else 0 := by
    calc m' * n = ∑ _ : Fin m', ∑ _ : Fin n, 1 := by simp [Nat.mul_comm]
      _ ≤ ∑ t : Fin m', ∑ j : Fin n, (S j (3 * (t.val + 1)) (by have := t.isLt; omega)).card :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hS_mid_ge (t.val + 1) (by omega) (by omega) j
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
          have ht := t.isLt; rw [dite_eq_left_of_eq_true (eq_true (by omega : 3 * (t.val + 1) ≤ _))]
          exact hsum_S_le (3 * (t.val + 1)) (by omega) (by omega)
  have hb0 := hw_end_pos 0 (Nat.zero_le _); have hbl := hw_end_pos (3 * (m' + 1)) (le_refl _)
  have heq : 8 * (m' + 1) * n - n + 2 = 1 + 1 + 7 * (m' + 1) * n + m' * n := by
    have hnn : n ≤ 8 * (m' + 1) * n := by nlinarith
    zify [hnn]; ring
  omega

-- Shared block-sum identity proving block-diagonal rank upper bounds for `nisanMat (qPoly F m n)`.
private theorem nisanMat_qPoly_blockSum_eq {F : Type} [Field F] {m n k : Nat} {ι : Type} [Fintype ι]
    (hk1 : 1 ≤ k) (hkm : k < 3 * m) (U : Fin n → ι → (Fin k → Fin (4 * n)) → F)
    (V : Fin n → ι → (Fin (3 * m - k) → Fin (4 * n)) → F)
    (hU0 : ∀ j s x, (∃ i, blockOf n (x i) ≠ j) → U j s x = 0)
    (hV0 : ∀ j s y, (∃ i, blockOf n (y i) ≠ j) → V j s y = 0)
    (hMatch : ∀ j (x : Fin k → Fin 4) (y : Fin (3 * m - k) → Fin 4),
      (∑ s : ι, U j s (blockVar n j ∘ x) * V j s (blockVar n j ∘ y)) =
        ncCoeff (List.ofFn x ++ List.ofFn y) (pPoly F ^ m)) :
    nisanMat (qPoly F m n) (3 * m) k =
      ∑ c : Fin n × ι, Matrix.vecMulVec (fun x => U c.1 c.2 x) (fun y => V c.1 c.2 y) := by
  ext x y; simp only [nisanMat, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type]
  by_cases hx : ∃ j₁, ∀ i, blockOf n (x i) = j₁
  · obtain ⟨j₁, hj₁⟩ := hx; by_cases hy : ∃ j₂, ∀ i, blockOf n (y i) = j₂
    · obtain ⟨j₂, hj₂⟩ := hy; by_cases hj : j₁ = j₂
      · subst hj
        rw [Finset.sum_eq_single j₁ (fun j' _ hj' => Finset.sum_eq_zero fun s _ => by
          rw [hU0 j' s x ⟨⟨0, hk1⟩, fun h => hj' (h.symm.trans (hj₁ ⟨0, hk1⟩))⟩, zero_mul])
          (fun hm => absurd (Finset.mem_univ _) hm)]
        have mk_map : ∀ {l : Nat} (z : Fin l → Fin (4 * n)), (∀ i, blockOf n (z i) = j₁) →
            List.ofFn z = (List.ofFn (varOf n ∘ z)).map (blockVar n j₁) := fun z hz => by
          apply List.ext_getElem; · simp
          · intro s hs _; simp only [List.length_ofFn, List.getElem_map, List.getElem_ofFn, Function.comp_apply] at hs ⊢
            exact (blockVar_blockOf_varOf n _).symm.trans (congrArg (fun j => blockVar n j _) (hz ⟨s, hs⟩))
        rw [mk_map x hj₁, mk_map y hj₂, ← List.map_append, ncCoeff_qPoly_map_block (by omega : 1 ≤ m) j₁
          (by intro h; have := congrArg List.length h; simp at this; omega)]
        conv_rhs => rw [show x = blockVar n j₁ ∘ (varOf n ∘ x) from funext fun i => by simp [← hj₁ i],
          show y = blockVar n j₁ ∘ (varOf n ∘ y) from funext fun i => by simp [← hj₂ i],
          hMatch j₁ (varOf n ∘ x) (varOf n ∘ y)]
      · rw [ncCoeff_qPoly_mixed_eq_zero m n hj (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, hk1⟩, rfl⟩))
          (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)) (hj₁ _) (hj₂ _)]
        symm; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases hj' : j = j₁
        · subst hj'; rw [hV0 j s y ⟨⟨0, by omega⟩, fun h => hj (h.symm.trans (hj₂ _))⟩, mul_zero]
        · rw [hU0 j s x ⟨⟨0, hk1⟩, fun h => hj' (h.symm.trans (hj₁ _))⟩, zero_mul]
    · push Not at hy; obtain ⟨s₁, hs₁⟩ := hy (blockOf n (y ⟨0, by omega⟩))
      rw [ncCoeff_qPoly_mixed_eq_zero m n (Ne.symm hs₁)
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨s₁, rfl⟩)) rfl rfl]
      symm; exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => by rw [hV0 j s y (hy j), mul_zero]
  · push Not at hx; obtain ⟨s₁, hs₁⟩ := hx (blockOf n (x ⟨0, hk1⟩))
    rw [ncCoeff_qPoly_mixed_eq_zero m n (Ne.symm hs₁)
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, hk1⟩, rfl⟩))
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨s₁, rfl⟩)) rfl rfl]
    symm; exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => by rw [hU0 j s x (hx j), zero_mul]

private theorem qPoly_layer_nonnegRank_le {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : Fin (3 * m + 1)) :
    nonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) ≤
      if k.val = 0 ∨ k.val = 3 * m then 1 else if k.val % 3 = 0 then n else 3 * n := by
  by_cases hke : k.val = 0 ∨ k.val = 3 * m
  · simp only [hke, ↓reduceIte]
    have hr := (qPoly_layer_rank_exact (F := F) hm hn).1 k; simp only [hke, ↓reduceIte] at hr
    rw [nonnegRank_eq_rank_of_rank_le_two (nisanMat (qPoly F m n) (3 * m) k.val)
      (fun _ _ => qPoly_nonneg F m n _) (by omega), hr]
  · simp only [hke, ↓reduceIte]; have hk1 : 1 ≤ k.val := by omega
    have hkm : k.val < 3 * m := by have := k.isLt; omega
    by_cases hmod0 : k.val % 3 = 0
    · simp only [hmod0, ↓reduceIte]; obtain ⟨t, ht, _⟩ : ∃ t, k.val = 3 * t ∧ t ≤ m := ⟨k.val / 3, by omega, by omega⟩
      let u : Fin n → Fin 1 → (Fin k.val → Fin (4 * n)) → F := fun j _ x =>
        if ∀ s, blockOf n (x s) = j then ncCoeff (List.ofFn (varOf n ∘ x)) (pPoly F ^ t) else 0
      let v : Fin n → Fin 1 → (Fin (3 * m - k.val) → Fin (4 * n)) → F := fun j _ y =>
        if ∀ s, blockOf n (y s) = j then ncCoeff (List.ofFn (varOf n ∘ y)) (pPoly F ^ (m - t)) else 0
      have hM := nisanMat_qPoly_blockSum_eq hk1 hkm u v (fun j _ x hx => by simp [u, hx])
        (fun j _ y hy => by simp [v, hy]) fun j x y => by
          have hx0 : ∀ s, blockOf n ((blockVar n j ∘ x) s) = j := fun _ => by simp
          have hy0 : ∀ s, blockOf n ((blockVar n j ∘ y) s) = j := fun _ => by simp
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u, v, eq_true hx0, eq_true hy0,
            ↓reduceIte, show varOf n ∘ (blockVar n j ∘ x) = x from funext fun _ => by simp,
            show varOf n ∘ (blockVar n j ∘ y) = y from funext fun _ => by simp]
          exact (pPoly_pow_split_ncCoeff (F := F) (by omega : t + (m - t) = m) (u := List.ofFn x) (v := List.ofFn y)
            (by simp [ht]) (by simp only [List.length_ofFn, ht]; omega)).symm
      let e1 : Fin n ≃ Fin n × Fin 1 :=
        ⟨fun j => (j, 0), fun p => p.1, fun _ => rfl, fun ⟨_, s⟩ => Prod.ext rfl (Fin.ext (by omega))⟩
      refine nonnegRank_le_of_hasNonnegRank ⟨fun j x => u j 0 x, fun j y => v j 0 y,
        fun j x => by dsimp only [u]; split_ifs <;> [exact ncCoeff_pow_nonneg (pPoly_nonneg F) t _; exact le_rfl],
        fun j y => by dsimp only [v]; split_ifs <;> [exact ncCoeff_pow_nonneg (pPoly_nonneg F) (m - t) _; exact le_rfl],
        by rw [hM]; ext x y; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
           exact (Fintype.sum_equiv e1 _ _ fun _ => rfl).symm⟩
    · simp only [hmod0, ↓reduceIte]; let r := k.val % 3; let t := k.val / 3
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ 2 := by omega
      have hkt : k.val = 3 * t + r := by omega
      obtain ⟨up₀, vp₀, hup₀, hvp₀, hp₀⟩ := (nonnegRank_spec (nisanMat (pPoly F) 3 r) (fun _ _ => pPoly_nonneg F _)).1
      let rp := nonnegRank (nisanMat (pPoly F) 3 r); have hrp := pPoly_layer_nonnegRank_le_three F hr1 hr2
      let up : Fin 3 → (Fin r → Fin 4) → F := fun s x => if hs : s.val < rp then up₀ ⟨s.val, hs⟩ x else 0
      let vp : Fin 3 → (Fin (3 - r) → Fin 4) → F := fun s y => if hs : s.val < rp then vp₀ ⟨s.val, hs⟩ y else 0
      have hp_eq : ∀ x y, (∑ s : Fin 3, up s x * vp s y) = nisanMat (pPoly F) 3 r x y := fun x y => by
        let g : Nat → F := fun i => if hi : i < rp then up₀ ⟨i, hi⟩ x * vp₀ ⟨i, hi⟩ y else 0
        have h1 : (∑ s : Fin 3, up s x * vp s y) = ∑ i ∈ Finset.range 3, g i := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun s _ => by
            dsimp only [up, vp, g]; by_cases hs : s.val < rp <;> simp [hs]
        have h2 : (∑ s : Fin rp, up₀ s x * vp₀ s y) = ∑ i ∈ Finset.range rp, g i := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun s _ => by simp [g, s.isLt]
        rw [h1, ← Finset.sum_subset (Finset.range_mono hrp) fun i _ hi => by
          rw [Finset.mem_range] at hi; dsimp only [g]; rw [dite_eq_right_of_eq_false (eq_false hi)], ← h2]
        simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using (congrArg (fun M : Matrix _ _ F => M x y) hp₀).symm
      let splitX {α : Type} (x : Fin k.val → α) : (Fin (3 * t) → α) × (Fin r → α) :=
        (fun s => x ⟨s.val, by omega⟩, fun s => x ⟨3 * t + s.val, by omega⟩)
      let splitY {α : Type} (y : Fin (3 * m - k.val) → α) : (Fin (3 - r) → α) × (Fin (3 * (m - 1 - t)) → α) :=
        (fun s => y ⟨s.val, by omega⟩, fun s => y ⟨3 - r + s.val, by omega⟩)
      let U : Fin n → Fin 3 → (Fin k.val → Fin (4 * n)) → F := fun j s x => if ∀ i, blockOf n (x i) = j then
          ncCoeff (List.ofFn (varOf n ∘ (splitX x).1)) (pPoly F ^ t) * up s (varOf n ∘ (splitX x).2) else 0
      let V : Fin n → Fin 3 → (Fin (3 * m - k.val) → Fin (4 * n)) → F := fun j s y => if ∀ i, blockOf n (y i) = j then
          vp s (varOf n ∘ (splitY y).1) * ncCoeff (List.ofFn (varOf n ∘ (splitY y).2)) (pPoly F ^ (m - 1 - t)) else 0
      have hM := nisanMat_qPoly_blockSum_eq hk1 hkm U V (fun j s x hx => by simp [U, hx])
        (fun j s y hy => by simp [V, hy]) fun j x y => by
          have hx0 : ∀ i, blockOf n ((blockVar n j ∘ x) i) = j := fun _ => by simp
          have hy0 : ∀ i, blockOf n ((blockVar n j ∘ y) i) = j := fun _ => by simp
          simp only [U, V, eq_true hx0, eq_true hy0, ↓reduceIte,
            show varOf n ∘ (splitX (blockVar n j ∘ x)).1 = (splitX x).1 from funext fun _ => by simp [splitX],
            show varOf n ∘ (splitX (blockVar n j ∘ x)).2 = (splitX x).2 from funext fun _ => by simp [splitX],
            show varOf n ∘ (splitY (blockVar n j ∘ y)).1 = (splitY y).1 from funext fun _ => by simp [splitY],
            show varOf n ∘ (splitY (blockVar n j ∘ y)).2 = (splitY y).2 from funext fun _ => by simp [splitY]]
          have hsum3 : (∑ s : Fin 3, (ncCoeff (List.ofFn (splitX x).1) (pPoly F ^ t) * up s (splitX x).2) *
              (vp s (splitY y).1 * ncCoeff (List.ofFn (splitY y).2) (pPoly F ^ (m - 1 - t)))) =
              ncCoeff (List.ofFn (splitX x).1) (pPoly F ^ t) * ((∑ s : Fin 3, up s (splitX x).2 * vp s (splitY y).1) *
               ncCoeff (List.ofFn (splitY y).2) (pPoly F ^ (m - 1 - t))) := by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
          rw [hsum3, hp_eq, nisanMat]
          have happ : List.ofFn x ++ List.ofFn y = List.ofFn (splitX x).1 ++
              ((List.ofFn (splitX x).2 ++ List.ofFn (splitY y).1) ++ List.ofFn (splitY y).2) := by
            apply List.ext_getElem; · simp [hkt]; omega
            · intro i hi _; have hiL : i < 3 * m := by simp [hkt] at hi; omega
              by_cases h1 : i < 3 * t
              · simp [List.getElem_append_left, h1, splitX, show i < k.val by omega]
              · by_cases h2 : i < k.val
                · rw [List.getElem_append_left (by simp [h2]), List.getElem_append_right (by simp; omega),
                    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
                  simp [splitX, show 3 * t + (i - 3 * t) = i by omega]
                · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
                  by_cases h3 : i - k.val < 3 - r
                  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                    simp [splitY, show i - 3 * t - r = i - k.val by omega]
                  · rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_append, List.length_ofFn, List.getElem_ofFn, splitY]
                    exact congrArg y (Fin.ext (by dsimp only; omega))
          rw [happ, pPoly_pow_split_ncCoeff (by omega : t + (m - t) = m) (by simp)
            (by simp only [List.length_append, List.length_ofFn]; omega)]
          have hsp2 := pPoly_pow_split_ncCoeff (F := F) (m := m - t) (by omega : 1 + (m - 1 - t) = m - t)
            (u := List.ofFn (splitX x).2 ++ List.ofFn (splitY y).1) (v := List.ofFn (splitY y).2)
            (by simp only [List.length_append, List.length_ofFn]; omega) (by simp)
          rw [pow_one] at hsp2; rw [hsp2]
      let e3n : Fin (3 * n) ≃ Fin n × Fin 3 := (finCongr (by ring)).trans finProdFinEquiv.symm
      refine nonnegRank_le_of_hasNonnegRank ⟨fun c x => U (e3n c).1 (e3n c).2 x, fun c y => V (e3n c).1 (e3n c).2 y,
        fun c x => by
          dsimp only [U]; split_ifs
          · refine mul_nonneg (ncCoeff_pow_nonneg (pPoly_nonneg F) t _) ?_
            dsimp only [up]; split_ifs <;> [exact hup₀ _ _; exact le_rfl]
          · exact le_rfl,
        fun c y => by
          dsimp only [V]; split_ifs
          · refine mul_nonneg ?_ (ncCoeff_pow_nonneg (pPoly_nonneg F) (m - 1 - t) _)
            dsimp only [vp]; split_ifs <;> [exact hvp₀ _ _; exact le_rfl]
          · exact le_rfl,
        by rw [hM]; ext x y; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
           exact (Fintype.sum_equiv e3n _ _ fun _ => rfl).symm⟩

/-- **`Corollary 1` (`4n`-Variable Degree-`3m` Monotone vs. Nonnegative-Rank Gap):**
Over every linearly ordered field `F` and for all `m ≥ 1`, `n ≥ 1`, `qPoly F m n` satisfies:
1. All layer rank measures collapse to `[1, n, 3n, ...]` and sum to `7 * m * n - n + 2 = minNCABPSize`.
2. Monotone minimum ABP size is strictly larger: `minMonNCABPSize F (3 * m) (qPoly F m n) = 8 * m * n - n + 2`. -/
theorem cor1_monotone_vs_rank_gap (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : Nat}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank) = 7 * m * n - n + 2 ∧
    (∀ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank =
        weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) ∧
      weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) = nonnegRank (nisanMat (qPoly F m n) (3 * m) k.val)) ∧
    minNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2 ∧
    minMonNCABPSize F (3 * m) (qPoly F m n) = 8 * m * n - n + 2 := by
  have hrk := qPoly_layer_rank_exact (F := F) hm hn
  have hsum_rk : (∑ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank) = 7 * m * n - n + 2 := by
    have hge : n ≤ 7 * m * n := by nlinarith
    have h2 := hrk.2; zify [hge] at h2 ⊢; linarith
  have hcoll : ∀ k : Fin (3 * m + 1), (nisanMat (qPoly F m n) (3 * m) k.val).rank =
        weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) ∧
      weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) =
        nonnegRank (nisanMat (qPoly F m n) (3 * m) k.val) := fun k => by
    have h1 := matrix_rank_le_weakNonnegRank (nisanMat (qPoly F m n) (3 * m) k.val)
    have h2 := prop2_weakNonnegRank_le_nonnegRank (nisanMat (qPoly F m n) (3 * m) k.val)
      (fun _ _ => qPoly_nonneg F m n _)
    have h3 := (qPoly_layer_nonnegRank_le (F := F) hm hn k).trans (hrk.1 k).symm.le; omega
  have hmin : minNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2 := by
    rw [minNCABPSize_eq_sum_ranks F (qPoly_isHomog F m n), hsum_rk]
  let B90 := restrictFromH (hMonABP9 F); let P9 := qPolyBlockChain hm n B90 rfl rfl
  have hP9_mon := qPolyBlockChain_isMonotone (n := n) hm rfl rfl (restrictFromH_isMonotone (hMonABP9_isMonotone F))
  have hP9_eval : P9.evalPoly = qPoly F m n :=
    qPolyBlockChain_evalPoly hm rfl rfl (fun _ => rfl) (fun _ => rfl) (restrictFromH_evalPoly (hMonABP9_evalPoly F))
  have hP9_sz : P9.totalSize = 8 * m * n - n + 2 := by
    have htot := qPolyBlockChain_totalSize (F := F) hm (n := n) (B0 := B90) rfl rfl
    have hB90 : B90.totalSize = 9 := hMonABP9_totalSize F; rw [hB90] at htot
    have hnn : n ≤ 8 * m * n := by nlinarith
    zify [hnn] at htot ⊢; linarith
  refine ⟨hsum_rk, hcoll, hmin, le_antisymm (Nat.sInf_le ⟨P9, hP9_mon, hP9_eval, hP9_sz⟩)
    (le_csInf ⟨8 * m * n - n + 2, P9, hP9_mon, hP9_eval, hP9_sz⟩ ?_)⟩
  rintro s ⟨B, hB, hev, rfl⟩; exact qPoly_monotone_size_ge hm hn hB hev

/-- **`[TR19-100-E3]` Weakly Monotone Witness on `qPoly F m n` (`4n` variables, degree `3m`):**
Over every linearly ordered field `F` and for all `m ≥ 1`, `n ≥ 1`,
`minWeakMonNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2`. -/
theorem tr19100_e3_qPoly_weaklyMonotone (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) : minWeakMonNCABPSize F (3 * m) (qPoly F m n) = 7 * m * n - n + 2 := by
  let B80 := restrictFromH (hWeakMonABP8 F); let P8 := qPolyBlockChain hm n B80 rfl rfl
  have hP8_wm : IsWeaklyMonotoneNCABP P8 :=
    qPolyBlockChain_isWeaklyMonotone hm rfl rfl (fun _ => rfl) (fun _ => rfl) (pPoly_weaklyMonotone_restrict F)
  have hP8_eval : P8.evalPoly = qPoly F m n :=
    qPolyBlockChain_evalPoly hm rfl rfl (fun _ => rfl) (fun _ => rfl) (restrictFromH_evalPoly (hWeakMonABP8_evalPoly F))
  have hP8_sz : P8.totalSize = 7 * m * n - n + 2 := by
    have htot := qPolyBlockChain_totalSize (F := F) hm (n := n) (B0 := B80) rfl rfl
    have hB80 : B80.totalSize = 8 := hWeakMonABP8_totalSize F; rw [hB80] at htot
    have hnn : n ≤ 7 * m * n := by nlinarith
    zify [hnn] at htot ⊢; linarith
  refine le_antisymm (Nat.sInf_le ⟨P8, hP8_wm, hP8_eval, hP8_sz⟩)
    (le_csInf ⟨7 * m * n - n + 2, P8, hP8_wm, hP8_eval, hP8_sz⟩ ?_)
  rintro s ⟨B, _, hev, rfl⟩
  rw [← (cor1_monotone_vs_rank_gap F hm hn).2.2.1, minNCABPSize_eq_sum_ranks F (qPoly_isHomog F m n)]
  exact nisan91_abp_size_ge_sum_ranks B hev

/-! ## Section 4: Commutative Projections (`Prop 7`, `[TR19-100-E4]`, `Theorem 7`, `Corollary 2`) -/

/-- Multidegree vector `Fin n →₀ Nat` of a non-commutative word `w : List (Fin n)`. -/
noncomputable def wordDeg {n : Nat} (w : List (Fin n)) : Fin n →₀ Nat :=
  (w.map fun i => Finsupp.single i 1).sum

private theorem wordDeg_cons {n : Nat} (a : Fin n) (t : List (Fin n)) :
    wordDeg (a :: t) = Finsupp.single a 1 + wordDeg t := rfl

private theorem wordDeg_append {n : Nat} (u v : List (Fin n)) :
    wordDeg (u ++ v) = wordDeg u + wordDeg v := by simp [wordDeg, List.map_append, List.sum_append]

private theorem finsupp_sum_single_eval {n : Nat} (g : Fin n → Nat) (j : Fin n) :
    (∑ i : Fin n, Finsupp.single i (g i)) j = g j := by
  have hlin : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Finsupp.single i (g i)) j = ∑ i ∈ s, Finsupp.single i (g i) j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]; change Finsupp.single a (g a) j + _ = _; rw [ih, Finset.sum_insert ha]
  rw [hlin, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem wordDeg_sum {n : Nat} (w : List (Fin n)) : (∑ i : Fin n, wordDeg w i) = w.length := by
  induction w with | nil => simp [wordDeg] | cons a t ih =>
    simp only [wordDeg_cons, Finsupp.add_apply, Finset.sum_add_distrib, ih, List.length_cons]
    rw [Finset.sum_eq_single a]
    · simp [Nat.add_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem prod_map_X_eq_monomial {F : Type*} [CommSemiring F] {n : Nat} (w : List (Fin n)) :
    (w.map (MvPolynomial.X (R := F))).prod = MvPolynomial.monomial (wordDeg w) (1 : F) := by
  induction w with | nil => simp [wordDeg] | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, wordDeg_cons]
    rw [show (MvPolynomial.X a : MvPolynomial (Fin n) F) = MvPolynomial.monomial (Finsupp.single a 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- Commutative degree-`d` multidegrees `α : Fin n →₀ Nat` summing to `d`. -/
abbrev CommMonomial (n d : Nat) : Type := { α : Fin n →₀ Nat // (∑ i : Fin n, α i) = d }

private noncomputable def commMonomialEquiv (n d : Nat) :
    { f : Fin n → Fin (d + 1) // (∑ i : Fin n, (f i).val) = d } ≃ CommMonomial n d where
  toFun f := ⟨∑ i : Fin n, Finsupp.single i (f.1 i).val, by simp only [finsupp_sum_single_eval]; exact f.2⟩
  invFun α := ⟨fun i => ⟨α.1 i, Nat.lt_succ_of_le
    (calc α.1 i ≤ ∑ j : Fin n, α.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = d := α.2)⟩, α.2⟩
  left_inv f := Subtype.ext (funext fun j => Fin.ext (by simp [finsupp_sum_single_eval]))
  right_inv α := Subtype.ext (Finsupp.ext fun j => finsupp_sum_single_eval _ j)

noncomputable instance (n d : Nat) : Fintype (CommMonomial n d) := Fintype.ofEquiv _ (commMonomialEquiv n d)
noncomputable instance (n d : Nat) : DecidableEq (CommMonomial n d) := Classical.decEq _

/-- Map a length-`k` word `x : Fin k → Fin n` to its degree-`k` commutative multidegree. -/
noncomputable def wordCommMon {n k : Nat} (x : Fin k → Fin n) : CommMonomial n k :=
  ⟨wordDeg (List.ofFn x), (wordDeg_sum _).trans (List.length_ofFn)⟩

/-- Commutative coefficient expansion for `ncToMvPoly f` when `f` is homogeneous of degree `d`. -/
theorem ncToMvPoly_coeff_of_isHomog {F : Type*} [CommSemiring F] {n d : Nat} {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) (α : Fin n →₀ Nat) :
    (ncToMvPoly f).coeff α =
      by classical exact ∑ w : Fin d → Fin n, if wordDeg (List.ofFn w) = α then ncCoeff (List.ofFn w) f else 0 := by
  classical
  conv_lhs => rw [eq_sum_ncMonomial_of_isHomog hf, map_sum]
  rw [MvPolynomial.coeff_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [ncToMvPoly_ncMonomial, prod_map_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases h : wordDeg (List.ofFn w) = α <;> simp [h]

/-- Valid commutative decomposition matrices `M` at cut `ℓ ≤ d`: `(α)`-diagonal sums match `P.coeff α.1`. -/
def ValidDecompMatrixSet {F : Type*} [CommSemiring F] {n d : Nat} (P : MvPolynomial (Fin n) F) (ℓ : Nat) :
    Set (Matrix (CommMonomial n ℓ) (CommMonomial n (d - ℓ)) F) :=
  { M | ∀ α : CommMonomial n d,
    by classical exact (∑ u : CommMonomial n ℓ, ∑ v : CommMonomial n (d - ℓ),
      if u.1 + v.1 = α.1 then M u v else 0) = P.coeff α.1 }

/-- Binary `{0, 1}` support matrix of `P` indexed by degree-`a` and degree-`b` multidegrees. -/
noncomputable def supportMatrix {F : Type*} [CommSemiring F] {n : Nat} (P : MvPolynomial (Fin n) F)
    (a b : Nat) : Matrix (CommMonomial n a) (CommMonomial n b) F :=
  fun u v => by classical exact if P.coeff (u.1 + v.1) ≠ 0 then 1 else 0

/-- Abelianized Nisan matrix at cut `ℓ`, summing `nisanMat Q d ℓ` over fixed commutative multidegrees. -/
noncomputable def abelianizedNisanMat {F : Type*} [Semiring F] {n : Nat} (Q : NCPoly F n)
    (d ℓ : Nat) : Matrix (CommMonomial n ℓ) (CommMonomial n (d - ℓ)) F :=
  fun u v => by classical exact ∑ x : Fin ℓ → Fin n, ∑ y : Fin (d - ℓ) → Fin n,
    (if wordCommMon x = u ∧ wordCommMon y = v then nisanMat Q d ℓ x y else 0)

/-- For `Q` homogeneous of degree `d` projecting to `P` and `ℓ ≤ d`, `abelianizedNisanMat Q d ℓ`
lies in `ValidDecompMatrixSet P ℓ`. -/
theorem abelianizedNisanMat_mem_validDecomp {F : Type*} [CommSemiring F] {n d ℓ : Nat} (hℓ : ℓ ≤ d)
    {Q : NCPoly F n} (hQ : IsHomogNCPoly d Q) {P : MvPolynomial (Fin n) F} (hQP : ncToMvPoly Q = P) :
    abelianizedNisanMat Q d ℓ ∈ ValidDecompMatrixSet P ℓ := by
  classical
  intro α
  let e : (Fin ℓ → Fin n) × (Fin (d - ℓ) → Fin n) ≃ (Fin d → Fin n) :=
    { toFun := fun p i => finWordAppend p.1 p.2 (Fin.cast (Nat.add_sub_of_le hℓ).symm i)
      invFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨ℓ + j.val, by omega⟩)
      left_inv := fun p => Prod.ext (funext fun i => by simp [finWordAppend, i.isLt]) (funext fun j => by
        have hnot : ¬ (ℓ + j.val < ℓ) := by omega
        simp only [Fin.val_cast, finWordAppend, hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega)))
      right_inv := fun w => funext fun i => by
        by_cases hi : i.val < ℓ
        · simp only [Fin.val_cast, finWordAppend, hi, ↓reduceDIte]
        · simp only [Fin.val_cast, finWordAppend, hi, ↓reduceDIte]; exact congrArg w (Fin.ext (by dsimp; omega)) }
  have hof : ∀ x y, List.ofFn (e (x, y)) = List.ofFn x ++ List.ofFn y := fun x y => by
    apply List.ext_getElem; · simp; omega
    · intro s hs _; simp only [List.length_ofFn] at hs; by_cases hsℓ : s < ℓ
      · simp [List.getElem_append_left, hsℓ, e, finWordAppend]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, List.length_ofFn]
        change finWordAppend x y (Fin.cast _ _) = y _
        simp only [Fin.val_cast, finWordAppend, hsℓ, ↓reduceDIte]
  have h1 : (∑ u : CommMonomial n ℓ, ∑ v : CommMonomial n (d - ℓ),
      if u.1 + v.1 = α.1 then abelianizedNisanMat Q d ℓ u v else 0) =
      ∑ uv : CommMonomial n ℓ × CommMonomial n (d - ℓ), ∑ xy : (Fin ℓ → Fin n) × (Fin (d - ℓ) → Fin n),
        if uv.1.1 + uv.2.1 = α.1 ∧ wordCommMon xy.1 = uv.1 ∧ wordCommMon xy.2 = uv.2 then
          nisanMat Q d ℓ xy.1 xy.2 else 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u.1 + v.1 = α.1
    · simp only [huv, ↓reduceIte, abelianizedNisanMat, true_and, Fintype.sum_prod_type]
    · simp [huv]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ xy : (Fin ℓ → Fin n) × (Fin (d - ℓ) → Fin n),
      ∑ uv : CommMonomial n ℓ × CommMonomial n (d - ℓ),
        if uv.1.1 + uv.2.1 = α.1 ∧ wordCommMon xy.1 = uv.1 ∧ wordCommMon xy.2 = uv.2 then
          nisanMat Q d ℓ xy.1 xy.2 else 0) =
      ∑ xy : (Fin ℓ → Fin n) × (Fin (d - ℓ) → Fin n),
        if wordDeg (List.ofFn (e xy)) = α.1 then ncCoeff (List.ofFn (e xy)) Q else 0 := by
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.sum_eq_single (wordCommMon xy.1, wordCommMon xy.2)]
    · simp [hof, wordCommMon, wordDeg_append, nisanMat]
    · intro uv _ huv; split_ifs with h <;> [exact absurd (Prod.ext h.2.1.symm h.2.2.symm) huv; rfl]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h2, Fintype.sum_equiv e _ (fun w => if wordDeg (List.ofFn w) = α.1 then ncCoeff (List.ofFn w) Q else 0)
    fun _ => rfl, ← ncToMvPoly_coeff_of_isHomog hQ, hQP]

/-- **`Proposition 7` (Commutative Non-Cancellation for Nonnegative Lift):**
if `Q` is homogeneous of degree `d`, entrywise nonnegative, and projects to `P`, then for every
`ℓ ≤ d`, `abelianizedNisanMat Q d ℓ` is a nonnegative matrix in `ValidDecompMatrixSet P ℓ` whose
support lies inside `supportMatrix P ℓ (d - ℓ)`. -/
theorem prop7_comm_noncancel {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n d ℓ : Nat}
    (hℓ : ℓ ≤ d) {Q : NCPoly F n} (hQ : IsHomogNCPoly d Q) (hnn : ∀ w, 0 ≤ ncCoeff w Q)
    {P : MvPolynomial (Fin n) F} (hQP : ncToMvPoly Q = P) :
    abelianizedNisanMat Q d ℓ ∈ ValidDecompMatrixSet P ℓ ∧
    (∀ u v, 0 ≤ abelianizedNisanMat Q d ℓ u v) ∧
    (∀ u v, abelianizedNisanMat Q d ℓ u v ≠ 0 → supportMatrix P ℓ (d - ℓ) u v ≠ 0) := by
  classical
  have hmem := abelianizedNisanMat_mem_validDecomp hℓ hQ hQP
  have hab_nn : ∀ u v, 0 ≤ abelianizedNisanMat Q d ℓ u v := fun u v =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact hnn _; exact le_rfl
  refine ⟨hmem, hab_nn, fun u v huv hsupp0 => ?_⟩
  have hdeg : (∑ i : Fin n, (u.1 + v.1) i) = d := by
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, u.2, v.2]; exact Nat.add_sub_of_le hℓ
  have hsum_eq := hmem ⟨u.1 + v.1, hdeg⟩
  have hcoeff0 : P.coeff (u.1 + v.1) = 0 := by
    dsimp only [supportMatrix] at hsupp0; split_ifs at hsupp0 with h
    · exact absurd hsupp0 one_ne_zero
    · exact not_ne_iff.mp h
  rw [hcoeff0] at hsum_eq
  have hle0 := Finset.single_le_sum (f := fun u' : CommMonomial n ℓ =>
      ∑ v' : CommMonomial n (d - ℓ), if u'.1 + v'.1 = u.1 + v.1 then abelianizedNisanMat Q d ℓ u' v' else 0)
    (fun u' _ => Finset.sum_nonneg fun v' _ => by split_ifs; exact hab_nn _ _; exact le_rfl) (Finset.mem_univ u)
  have hle1 := Finset.single_le_sum (f := fun v' : CommMonomial n (d - ℓ) =>
      if u.1 + v'.1 = u.1 + v.1 then abelianizedNisanMat Q d ℓ u v' else 0)
    (fun v' _ => by split_ifs; exact hab_nn _ _; exact le_rfl) (Finset.mem_univ v)
  simp only [↓reduceIte] at hle1; rw [hsum_eq] at hle0
  exact huv (le_antisymm (hle1.trans hle0) (hab_nn u v))

/-- **`[TR19-100-E4]` Commutative Cancellation Witness:** `(x₀ x₁ - x₁ x₀)^2`. -/
noncomputable def e4Poly (F : Type) [CommRing F] : NCPoly F 2 :=
  (ncVar F 0 * ncVar F 1 - ncVar F 1 * ncVar F 0) ^ 2

private theorem e4Poly_expanded (F : Type) [CommRing F] :
    e4Poly F = (ncMonomial [(0 : Fin 2), 1, 0, 1] 1 - ncMonomial [0, 1, 1, 0] 1) -
      (ncMonomial [1, 0, 0, 1] 1 - ncMonomial [1, 0, 1, 0] 1) := by
  have hc : ncVar F 0 * ncVar F 1 - ncVar F 1 * ncVar F 0 =
      ncMonomial [(0 : Fin 2), 1] 1 - ncMonomial [1, 0] 1 := by simp [ncVar, ncMonomial_mul_ncMonomial]
  rw [e4Poly, sq, hc, sub_mul, mul_sub, mul_sub]
  simp only [ncMonomial_mul_ncMonomial, one_mul, List.cons_append, List.nil_append]

/-- **`[TR19-100-E4]` Refutation of Converse to `Proposition 7` without Nonnegativity:**
`e4Poly F` is homogeneous of degree `4` and nonzero (its cut-`2` Nisan matrix is nonzero), yet
its commutative projection vanishes (`ncToMvPoly (e4Poly F) = 0`) and `abelianizedNisanMat (e4Poly F) 4 2 = 0`. -/
theorem tr19100_e4_comm_cancel_counterexample (F : Type) [Field F] :
    IsHomogNCPoly 4 (e4Poly F) ∧ e4Poly F ≠ 0 ∧ nisanMat (e4Poly F) 4 2 ≠ 0 ∧
    ncToMvPoly (e4Poly F) = 0 ∧ abelianizedNisanMat (e4Poly F) 4 2 = 0 := by
  have hsub_hom : ∀ {d} {f g : NCPoly F 2}, IsHomogNCPoly d f → IsHomogNCPoly d g → IsHomogNCPoly d (f - g) := by
    intro d f g hf hg w hw
    by_cases h1 : ncCoeff w f = 0
    · exact hg w fun h2 => hw (by simp [ncCoeff_sub, h1, h2])
    · exact hf w h1
  have hhom : IsHomogNCPoly 4 (e4Poly F) := by
    rw [e4Poly_expanded]
    exact hsub_hom (hsub_hom (isHomogNCPoly_ncMonomial _ _) (isHomogNCPoly_ncMonomial _ _))
      (hsub_hom (isHomogNCPoly_ncMonomial _ _) (isHomogNCPoly_ncMonomial _ _))
  have hc01 : ncCoeff [0, 1, 0, 1] (e4Poly F) = 1 := by
    rw [e4Poly_expanded]; simp [ncCoeff_sub, ncCoeff_ncMonomial]
  have hne : e4Poly F ≠ 0 := fun h => by rw [h, ncCoeff_zero] at hc01; exact zero_ne_one hc01
  have hnm : nisanMat (e4Poly F) 4 2 ≠ 0 := fun h => by
    have h0 := congrFun (congrFun h ![0, 1]) ![0, 1]; simp only [nisanMat, Matrix.zero_apply] at h0
    rw [show List.ofFn ![0, 1] ++ List.ofFn ![0, 1] = [(0 : Fin 2), 1, 0, 1] from by simp, hc01] at h0
    exact one_ne_zero h0
  have hmv : ncToMvPoly (e4Poly F) = 0 := by simp [e4Poly, mul_comm]
  have hab : abelianizedNisanMat (e4Poly F) 4 2 = 0 := by
    let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
      ⟨fun p => ![p.1, p.2], fun x => (x 0, x 1), fun _ => rfl, fun x => funext fun i => by fin_cases i <;> rfl⟩
    have hsum2 (g : (Fin 2 → Fin 2) → F) :
        (∑ x : Fin 2 → Fin 2, g x) = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
      rw [← Fintype.sum_equiv e2 _ _ fun _ => rfl, Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]
      change g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) = _; ring
    have hw01 : wordCommMon (![1, 0] : Fin 2 → Fin 2) = wordCommMon ![0, 1] := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [wordCommMon, wordDeg]
    have hl00 : List.ofFn (![0, 0] : Fin 2 → Fin 2) = [0, 0] := by apply List.ext_getElem <;> simp
    have hl01 : List.ofFn (![0, 1] : Fin 2 → Fin 2) = [0, 1] := by apply List.ext_getElem <;> simp
    have hl10 : List.ofFn (![1, 0] : Fin 2 → Fin 2) = [1, 0] := by apply List.ext_getElem <;> simp
    have hl11 : List.ofFn (![1, 1] : Fin 2 → Fin 2) = [1, 1] := by apply List.ext_getElem <;> simp
    have hc_head : ∀ (a : Fin 2) (t : List (Fin 2)) (P : Prop) [Decidable P],
        (if P then ncCoeff (a :: a :: t) (e4Poly F) else 0) = 0 := fun a t P _ => by
      have hz : ncCoeff (a :: a :: t) (e4Poly F) = 0 := by
        rw [e4Poly_expanded]; fin_cases a <;> simp [ncCoeff_sub, ncCoeff_ncMonomial]
      rw [hz, ite_self]
    have hc_tail : ∀ (x0 x1 b : Fin 2) (P : Prop) [Decidable P],
        (if P then ncCoeff [x0, x1, b, b] (e4Poly F) else 0) = 0 := fun x0 x1 b P _ => by
      have hz : ncCoeff [x0, x1, b, b] (e4Poly F) = 0 := by
        rw [e4Poly_expanded]; fin_cases b <;> simp [ncCoeff_sub, ncCoeff_ncMonomial]
      rw [hz, ite_self]
    have hc_pm : ncCoeff [0, 1, 1, 0] (e4Poly F) = -1 := by
      rw [e4Poly_expanded]; simp [ncCoeff_sub, ncCoeff_ncMonomial]
    have hc_mp : ncCoeff [1, 0, 0, 1] (e4Poly F) = -1 := by
      rw [e4Poly_expanded]; simp [ncCoeff_sub, ncCoeff_ncMonomial]
    have hc_mm : ncCoeff [1, 0, 1, 0] (e4Poly F) = 1 := by
      rw [e4Poly_expanded]; simp [ncCoeff_sub, ncCoeff_ncMonomial]
    ext u v; dsimp only [abelianizedNisanMat, Matrix.zero_apply]; simp_rw [hsum2, nisanMat]
    rw [hl00, hl01, hl10, hl11]; simp only [List.cons_append, List.nil_append]
    simp only [hc01, hc_pm, hc_mp, hc_mm, hw01, hc_head, hc_tail, add_zero, zero_add]
    split_ifs <;> ring
  exact ⟨hhom, hne, hnm, hmv, hab⟩

/-- **Weakly Monotone Commutative Algebraic Branching Program (`Definition 8` of TR19-100):**
layered ABP `B : NCABP F n d` projecting to `P = ncToMvPoly B.evalPoly` with no zero-cancellation
of any commutative monomial realized along a nonzero path. -/
def IsWeaklyMonotoneCommABP {F : Type*} [Field F] {n d : Nat} (B : NCABP F n d)
    (P : MvPolynomial (Fin n) F) : Prop :=
  ncToMvPoly B.evalPoly = P ∧ ∀ q w, ncAbpPathNonzero B q w → P.coeff (wordDeg (List.ofFn w)) ≠ 0

private theorem exists_prefixPath_comm {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) :
    ∀ (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n) q₀ (qk : Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)),
      B.evalPrefix k hk u q₀ qk ≠ 0 →
      ∃ q : ∀ j : Fin (k + 1), Fin (B.width ⟨j.val, by omega⟩), q ⟨0, Nat.zero_lt_succ k⟩ = q₀ ∧
        q ⟨k, Nat.lt_succ_self k⟩ = qk ∧
        ∀ (j : Nat) (hj : j < k), B.edge j (by omega) (u ⟨j, hj⟩) (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) ≠ 0
  | 0, _, _, q₀, qk, hne => by
      simp only [NCABP.evalPrefix, Matrix.one_apply] at hne; split_ifs at hne with h
      · subst h; exact ⟨fun _ => Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q₀,
          Fin.ext rfl, Fin.ext rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · exact absurd rfl hne
  | k + 1, hk, u, q₀, qk, hne => by
      simp only [NCABP.evalPrefix, Matrix.mul_apply] at hne
      obtain ⟨r, hr⟩ : ∃ r, B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => u j.castSucc) q₀ r *
          B.edge k hk (u ⟨k, Nat.lt_succ_self k⟩) r qk ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨q', hq0, hqk, hstep⟩ := exists_prefixPath_comm B k (Nat.le_of_succ_le hk)
        (fun j => u j.castSucc) q₀ r (left_ne_zero_of_mul hr)
      refine ⟨fun j => if hj : j.val ≤ k then Fin.cast (congrArg B.width (Fin.ext rfl))
            (q' ⟨j.val, Nat.lt_succ_of_le hj⟩)
          else Fin.cast (congrArg B.width (Fin.ext (by dsimp; have := j.isLt; omega))) qk,
        Fin.ext (by exact congrArg Fin.val hq0), Fin.ext (by simp [show ¬ (k + 1 ≤ k) by omega]), fun j hj => ?_⟩
      by_cases hjk : j < k
      · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, ↓reduceDIte]; exact hstep j hjk
      · have hjeq : j = k := by omega
        subst hjeq; have hj1 : j ≤ j := le_rfl; have hj2 : ¬ (j + 1 ≤ j) := by omega
        simp only [hj1, hj2, ↓reduceDIte]
        have he : B.edge j (by omega) (u ⟨j, hj⟩)
              (Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j, Nat.lt_succ_of_le hj1⟩))
              (Fin.cast (congrArg B.width (Fin.ext rfl)) qk) =
            B.edge j hk (u ⟨j, Nat.lt_succ_self j⟩) r qk :=
          ncabp_edge_congr' B (by omega) hk rfl rfl (congrArg Fin.val hqk) rfl
        rw [he]; exact right_ne_zero_of_mul hr

private theorem exists_suffixPath_comm {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) (k : Nat) :
    ∀ (m : Nat) (hkm : k + m ≤ d) (v : Fin m → Fin n) qk (qm : Fin (B.width ⟨k + m, by omega⟩)),
      B.evalSeg k m hkm v qk qm ≠ 0 →
      ∃ q : ∀ j : Fin (m + 1), Fin (B.width ⟨k + j.val, by omega⟩), q ⟨0, Nat.zero_lt_succ m⟩ = qk ∧
        q ⟨m, Nat.lt_succ_self m⟩ = qm ∧ ∀ (j : Nat) (hj : j < m),
          B.edge (k + j) (by omega) (v ⟨j, hj⟩) (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) ≠ 0
  | 0, _, _, qk, qm, hne => by
      simp only [NCABP.evalSeg, Matrix.one_apply] at hne; split_ifs at hne with h
      · exact ⟨fun _ => Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qk,
          Fin.ext rfl, Fin.ext (by simpa using congrArg Fin.val h), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · exact absurd rfl hne
  | m + 1, hkm, v, qk, qm, hne => by
      simp only [NCABP.evalSeg, Matrix.mul_apply] at hne
      obtain ⟨r, hr⟩ : ∃ r, B.evalSeg k m (by omega) (fun j => v j.castSucc) qk r *
          B.edge (k + m) hkm (v ⟨m, Nat.lt_succ_self m⟩) r qm ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨q', hq0, hqm, hstep⟩ := exists_suffixPath_comm B k m (by omega)
        (fun j => v j.castSucc) qk r (left_ne_zero_of_mul hr)
      refine ⟨fun j => if hj : j.val ≤ m then Fin.cast (congrArg B.width (Fin.ext rfl))
            (q' ⟨j.val, Nat.lt_succ_of_le hj⟩)
          else Fin.cast (congrArg B.width (Fin.ext (by dsimp; have := j.isLt; omega))) qm,
        Fin.ext (by exact congrArg Fin.val hq0), Fin.ext (by simp [show ¬ (m + 1 ≤ m) by omega]), fun j hj => ?_⟩
      by_cases hjm : j < m
      · simp only [show j ≤ m by omega, show j + 1 ≤ m by omega, ↓reduceDIte]; exact hstep j hjm
      · have hjeq : j = m := by omega
        subst hjeq; have hj1 : j ≤ j := le_rfl; have hj2 : ¬ (j + 1 ≤ j) := by omega
        have hkj : k + j < d := by omega
        simp only [hj1, hj2, ↓reduceDIte]
        have he : B.edge (k + j) hkj (v ⟨j, hj⟩)
              (Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j, Nat.lt_succ_of_le hj1⟩))
              (Fin.cast (congrArg B.width (Fin.ext rfl)) qm) =
            B.edge (k + j) hkm (v ⟨j, Nat.lt_succ_self j⟩) r qm :=
          ncabp_edge_congr' B hkj hkm rfl rfl (congrArg Fin.val hqm) rfl
        rw [he]; exact right_ne_zero_of_mul hr

private theorem prefix_suffix_path_comm {F : Type} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n) (v : Fin (d - k) → Fin n) q
    (hpu : B.prefixMat k hk u q ≠ 0) (hqv : B.suffixMat k hk q v ≠ 0) :
    ∃ (qfull : ∀ j : Fin (d + 1), Fin (B.width j)) (w : Fin d → Fin n),
      ncAbpPathNonzero B qfull w ∧ List.ofFn w = List.ofFn u ++ List.ofFn v := by
  simp only [NCABP.prefixMat, NCABP.prefixVec, vecMul, dotProduct] at hpu
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, B.init q₀ * B.evalPrefix k hk u q₀ q ≠ 0 := by
    by_contra hall; push Not at hall; exact hpu (Finset.sum_eq_zero fun r _ => hall r)
  simp only [NCABP.suffixMat, NCABP.suffixVec, mulVec, dotProduct] at hqv
  obtain ⟨qd, hqd⟩ : ∃ qd, B.evalSeg k (d - k) (by omega) v q qd *
      B.final (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qd) ≠ 0 := by
    by_contra hall; push Not at hall; exact hqv (Finset.sum_eq_zero fun r _ => hall r)
  obtain ⟨qp, hqp0, hqpk, hstep_p⟩ := exists_prefixPath_comm B k hk u q₀ q (right_ne_zero_of_mul hq₀)
  obtain ⟨qs, hqs0, hqsm, hstep_s⟩ := exists_suffixPath_comm B k (d - k) (by omega) v q qd (left_ne_zero_of_mul hqd)
  have hkd : k + (d - k) = d := Nat.add_sub_of_le hk
  let w : Fin d → Fin n := fun j => finWordAppend u v (Fin.cast hkd.symm j)
  let qfull : ∀ j : Fin (d + 1), Fin (B.width j) := fun j =>
    if hj : j.val ≤ k then Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j.val, Nat.lt_succ_of_le hj⟩)
    else Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) (qs ⟨j.val - k, by omega⟩)
  refine ⟨qfull, w, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show qfull ⟨0, Nat.zero_lt_succ d⟩ = q₀ from Fin.ext (by simpa [qfull] using congrArg Fin.val hqp0)]
    exact left_ne_zero_of_mul hq₀
  · have hfeq : qfull ⟨d, Nat.lt_succ_self d⟩ = Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qd := by
      by_cases hkd_le : d ≤ k
      · have hkeq : (⟨d, Nat.lt_succ_of_le hkd_le⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          Fin.ext (by dsimp; omega)
        have h0eq : (⟨0, Nat.zero_lt_succ (d - k)⟩ : Fin (d - k + 1)) =
            ⟨d - k, Nat.lt_succ_self (d - k)⟩ := Fin.ext (by dsimp; omega)
        have hq1 := (dep_fin_val_eq' (f := qp) hkeq).trans (congrArg Fin.val hqpk)
        have hq2 := (congrArg Fin.val hqs0).symm.trans ((dep_fin_val_eq' (f := qs) h0eq).trans (congrArg Fin.val hqsm))
        simp only [qfull, hkd_le, ↓reduceDIte]; exact Fin.ext (hq1.trans hq2)
      · simp only [qfull, hkd_le, ↓reduceDIte]
        exact Fin.ext ((dep_fin_val_eq' (f := qs) (Fin.ext rfl)).trans (congrArg Fin.val hqsm))
    rw [hfeq]; exact right_ne_zero_of_mul hqd
  · intro j hj; by_cases hjk : j < k
    · have hj1 : j ≤ k := Nat.le_of_lt hjk
      have hj2 : j + 1 ≤ k := hjk
      simp only [qfull, hj1, hj2, ↓reduceDIte]
      have hwj : w ⟨j, hj⟩ = u ⟨j, hjk⟩ := by simp [w, finWordAppend, Fin.val_cast, hjk]
      have he : B.edge j hj (w ⟨j, hj⟩)
            (Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j, Nat.lt_succ_of_le hj1⟩))
            (Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j + 1, Nat.lt_succ_of_le hj2⟩)) =
          B.edge j (by omega) (u ⟨j, hjk⟩) (qp ⟨j, Nat.lt_succ_of_le hj1⟩) (qp ⟨j + 1, Nat.lt_succ_of_le hj2⟩) :=
        ncabp_edge_congr' B hj (by omega) rfl hwj rfl rfl
      rw [he]; exact hstep_p j hjk
    · have hjn : ¬ (j + 1 ≤ k) := by omega
      have hjm : j - k < d - k := by omega
      have hwj : w ⟨j, hj⟩ = v ⟨j - k, hjm⟩ := by simp [w, finWordAppend, Fin.val_cast, hjk]
      by_cases hj1 : j ≤ k
      · have hjk_eq : j = k := by omega
        have hk_lt : k < d := hjk_eq ▸ hj
        have hkj0 : k + 0 < d := hk_lt
        have h1_lt : 1 < d - k + 1 := Nat.succ_lt_succ (Nat.sub_pos_of_lt hk_lt)
        have hv1 : (qfull ⟨j, Nat.lt_succ_of_lt hj⟩).val = (qs ⟨0, Nat.zero_lt_succ (d - k)⟩).val := by
          simp only [qfull, hj1, ↓reduceDIte]
          exact (dep_fin_val_eq' (f := qp) (Fin.ext hjk_eq)).trans
            ((congrArg Fin.val hqpk).trans (congrArg Fin.val hqs0.symm))
        have hv2 : (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩).val = (qs ⟨1, h1_lt⟩).val := by
          simp only [qfull, hjn, ↓reduceDIte]
          exact dep_fin_val_eq' (f := qs) (Fin.ext (by dsimp; omega))
        have he : B.edge j hj (w ⟨j, hj⟩) (qfull ⟨j, Nat.lt_succ_of_lt hj⟩) (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩) =
            B.edge (k + 0) hkj0 (v ⟨0, Nat.sub_pos_of_lt hk_lt⟩) (qs ⟨0, Nat.zero_lt_succ (d - k)⟩)
              (qs ⟨1, h1_lt⟩) :=
          ncabp_edge_congr' B hj hkj0 hjk_eq (hwj.trans (congrArg v (Fin.ext (by dsimp; omega)))) hv1 hv2
        rw [he]; exact hstep_s 0 (Nat.sub_pos_of_lt hk_lt)
      · have hkj : k + (j - k) < d := by omega
        have hv1 : (qfull ⟨j, Nat.lt_succ_of_lt hj⟩).val = (qs ⟨j - k, Nat.lt_succ_of_lt hjm⟩).val := by
          simp only [qfull, hj1, ↓reduceDIte]; rfl
        have hv2 : (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩).val = (qs ⟨j - k + 1, Nat.succ_lt_succ hjm⟩).val := by
          simp only [qfull, hjn, ↓reduceDIte]
          exact dep_fin_val_eq' (f := qs) (Fin.ext (by dsimp; omega))
        have he : B.edge j hj (w ⟨j, hj⟩) (qfull ⟨j, Nat.lt_succ_of_lt hj⟩) (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩) =
            B.edge (k + (j - k)) hkj (v ⟨j - k, hjm⟩) (qs ⟨j - k, Nat.lt_succ_of_lt hjm⟩)
              (qs ⟨j - k + 1, Nat.succ_lt_succ hjm⟩) :=
          ncabp_edge_congr' B hj hkj (by omega) hwj hv1 hv2
        rw [he]; exact hstep_s (j - k) hjm
  · apply List.ext_getElem; · simp; omega
    · intro s hs _; simp only [List.length_ofFn] at hs; by_cases hsk : s < k
      · simp [List.getElem_append_left, hsk, w, finWordAppend]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, w, Fin.val_cast, finWordAppend, hsk, ↓reduceDIte]

private theorem monotone_ncabp_evalPoly_nonneg {F : Type} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) (w : List (Fin n)) : 0 ≤ ncCoeff w B.evalPoly := by
  by_cases hlen : w.length = d
  · let u : Fin d → Fin n := fun i => w[i.val]'(hlen.symm ▸ i.isLt)
    have hw : w = List.ofFn u := List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [u]
    rw [hw]
    have hm := congrFun (congrFun (nisanMat_evalPoly_eq_mul B 0 (Nat.zero_le _)) Fin.elim0)
      (fun i : Fin (d - 0) => u ⟨i.val, i.isLt⟩)
    simp only [nisanMat, Matrix.mul_apply, List.ofFn_zero, List.nil_append] at hm
    have hnn := prefixMat_suffixMat_nonneg B hB 0 (Nat.zero_le _)
    have hu : (List.ofFn fun i : Fin (d - 0) => u ⟨i.val, i.isLt⟩) = List.ofFn u :=
      List.ext_getElem (by simp) fun _ _ _ => rfl
    rw [hu] at hm; exact hm ▸ Finset.sum_nonneg fun q _ => mul_nonneg (hnn.1 _ _) (hnn.2 _ _)
  · have h0 : ncCoeff w B.evalPoly = 0 := by by_contra hne; exact hlen (B.evalPoly_isHomog w hne)
    rw [h0]

private theorem abelianizedNisanMat_factor {F : Type} [Semiring F] {n d : Nat} (B : NCABP F n d) (k : Fin (d + 1)) :
    let hk := Nat.le_of_lt_succ k.isLt
    let L : Fin (B.width k) → CommMonomial n k.val → F := fun q u => by
      classical exact ∑ x : Fin k.val → Fin n, if wordCommMon x = u then B.prefixMat k.val hk x q else 0
    let R : Fin (B.width k) → CommMonomial n (d - k.val) → F := fun q v => by
      classical exact ∑ y : Fin (d - k.val) → Fin n, if wordCommMon y = v then B.suffixMat k.val hk q y else 0
    abelianizedNisanMat B.evalPoly d k.val = ∑ q : Fin (B.width k), Matrix.vecMulVec (L q) (R q) := by
  classical
  intro hk L R; ext u v
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, abelianizedNisanMat, L, R, Finset.sum_mul, Finset.mul_sum]
  have hxy : ∀ x : Fin k.val → Fin n, ∀ y : Fin (d - k.val) → Fin n,
      (∑ q : Fin (B.width k), (if wordCommMon x = u then B.prefixMat k.val hk x q else 0) *
        (if wordCommMon y = v then B.suffixMat k.val hk q y else 0)) =
      if wordCommMon x = u ∧ wordCommMon y = v then nisanMat B.evalPoly d k.val x y else 0 := fun x y => by
    by_cases hx : wordCommMon x = u <;> by_cases hy : wordCommMon y = v <;>
      simp only [hx, hy, ↓reduceIte, and_self, and_true, and_false, zero_mul, mul_zero, Finset.sum_const_zero]
    simpa [Matrix.mul_apply] using (congrFun (congrFun (nisanMat_evalPoly_eq_mul B k.val hk) x) y).symm
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hxy x y).symm]
  calc _ = ∑ x : Fin k.val → Fin n, ∑ q : Fin (B.width k), ∑ y : Fin (d - k.val) → Fin n,
        (if wordCommMon x = u then B.prefixMat k.val hk x q else 0) *
          (if wordCommMon y = v then B.suffixMat k.val hk q y else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q : Fin (B.width k), ∑ x : Fin k.val → Fin n, ∑ y : Fin (d - k.val) → Fin n,
        (if wordCommMon x = u then B.prefixMat k.val hk x q else 0) *
          (if wordCommMon y = v then B.suffixMat k.val hk q y else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **`Theorem 7` (Monotone Commutative ABP Lower Bound):**
every monotone `NCABP` `B` projecting to `P = ncToMvPoly B.evalPoly` yields at every layer `k`
a nonnegative `M ∈ ValidDecompMatrixSet P k` inside `supp(P)` with `nonnegRank M ≤ B.width k`. -/
theorem thm7_monotone_commutative_abp_lower_bound {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) {P : MvPolynomial (Fin n) F}
    (hBP : ncToMvPoly B.evalPoly = P) :
    (∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
      (∀ u v, 0 ≤ abelianizedNisanMat B.evalPoly d k.val u v) ∧
      (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 → supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
      nonnegRank (abelianizedNisanMat B.evalPoly d k.val) ≤ B.width k) ∧
    ∑ k : Fin (d + 1), nonnegRank (abelianizedNisanMat B.evalPoly d k.val) ≤ B.totalSize := by
  classical
  have hlayer : ∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
      (∀ u v, 0 ≤ abelianizedNisanMat B.evalPoly d k.val u v) ∧
      (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 → supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
      nonnegRank (abelianizedNisanMat B.evalPoly d k.val) ≤ B.width k := fun k => by
    have hk := Nat.le_of_lt_succ k.isLt
    have hp7 := prop7_comm_noncancel hk B.evalPoly_isHomog (monotone_ncabp_evalPoly_nonneg B hB) hBP
    have hnn := prefixMat_suffixMat_nonneg B hB k.val hk
    refine ⟨hp7.1, hp7.2.1, hp7.2.2, nonnegRank_le_of_hasNonnegRank ⟨_, _,
      fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn.1 _ _; exact le_rfl,
      fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn.2 _ _; exact le_rfl,
      abelianizedNisanMat_factor B k⟩⟩
  exact ⟨hlayer, Finset.sum_le_sum fun k _ => (hlayer k).2.2.2⟩

/-- **`Theorem 7` (Weakly Monotone Commutative ABP Lower Bound):**
every weakly monotone commutative ABP `B` computing `P` satisfies
`weakNonnegRankPair M (supportMatrix P k (d - k)) ≤ B.width k` at every layer `k` for
`M = abelianizedNisanMat B.evalPoly d k ∈ ValidDecompMatrixSet P k`. -/
theorem thm7_weaklyMonotone_commutative_abp_lower_bound {F : Type} [Field F] {n d : Nat}
    (B : NCABP F n d) {P : MvPolynomial (Fin n) F} (hB : IsWeaklyMonotoneCommABP B P) :
    (∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
      (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 → supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
      weakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val) (supportMatrix P k.val (d - k.val)) ≤ B.width k) ∧
    ∑ k : Fin (d + 1), weakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val)
      (supportMatrix P k.val (d - k.val)) ≤ B.totalSize := by
  classical
  have hlayer : ∀ k : Fin (d + 1), abelianizedNisanMat B.evalPoly d k.val ∈ ValidDecompMatrixSet P k.val ∧
      (∀ u v, abelianizedNisanMat B.evalPoly d k.val u v ≠ 0 → supportMatrix P k.val (d - k.val) u v ≠ 0) ∧
      weakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val) (supportMatrix P k.val (d - k.val)) ≤
        B.width k := fun k => by
    have hk := Nat.le_of_lt_succ k.isLt; have hmem := abelianizedNisanMat_mem_validDecomp hk B.evalPoly_isHomog hB.1
    have hpair_supp : ∀ q u v, (∑ x, if wordCommMon x = u then B.prefixMat k.val hk x q else 0) *
        (∑ y, if wordCommMon y = v then B.suffixMat k.val hk q y else 0) ≠ 0 →
        supportMatrix P k.val (d - k.val) u v ≠ 0 := fun q u v hprod => by
      have hex_x : ∃ x, wordCommMon x = u ∧ B.prefixMat k.val hk x q ≠ 0 := by
        by_contra hall; push Not at hall
        exact left_ne_zero_of_mul hprod (Finset.sum_eq_zero fun x _ => by split_ifs with h; exact hall x h; rfl)
      have hex_y : ∃ y, wordCommMon y = v ∧ B.suffixMat k.val hk q y ≠ 0 := by
        by_contra hall; push Not at hall
        exact right_ne_zero_of_mul hprod (Finset.sum_eq_zero fun y _ => by split_ifs with h; exact hall y h; rfl)
      obtain ⟨x, rfl, hx⟩ := hex_x; obtain ⟨y, rfl, hy⟩ := hex_y
      obtain ⟨qfull, w, hpath, hw⟩ := prefix_suffix_path_comm B k.val hk x y q hx hy
      have hc := hB.2 qfull w hpath
      rw [show wordDeg (List.ofFn w) = (wordCommMon x).1 + (wordCommMon y).1 from by rw [hw, wordDeg_append]; rfl] at hc
      dsimp only [supportMatrix]; simp [hc]
    have hwk : HasWeakNonnegRankPair (abelianizedNisanMat B.evalPoly d k.val)
        (supportMatrix P k.val (d - k.val)) (B.width k) := ⟨_, _, hpair_supp, abelianizedNisanMat_factor B k⟩
    refine ⟨hmem, fun u v huv => ?_, weakNonnegRankPair_le_of hwk⟩
    rw [abelianizedNisanMat_factor B k, Matrix.sum_apply] at huv
    obtain ⟨q, hq⟩ : ∃ q, (∑ x, if wordCommMon x = u then B.prefixMat k.val hk x q else 0) *
        (∑ y, if wordCommMon y = v then B.suffixMat k.val hk q y else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact huv (Finset.sum_eq_zero fun q _ => hall q)
    exact hpair_supp q u v hq
  exact ⟨hlayer, Finset.sum_le_sum fun k _ => (hlayer k).2.2⟩

/-- **`Corollary 2` (Rectangle-Cover Lower Bound for Commutative Weakly Monotone ABPs):**
under `IsWeaklyMonotoneCommABP B P`, `covPairRank M (supportMatrix P k (d - k)) ≤ B.width k` at
every layer `k`, and the sum of rectangle-cover ranks is bounded by `B.totalSize`. -/
theorem cor2_weaklyMonotone_commutative_cov_lower_bound {F : Type} [Field F] {n d : Nat}
    (B : NCABP F n d) {P : MvPolynomial (Fin n) F} (hB : IsWeaklyMonotoneCommABP B P) :
    (∀ k : Fin (d + 1),
      covPairRank (abelianizedNisanMat B.evalPoly d k.val) (supportMatrix P k.val (d - k.val)) ≤ B.width k) ∧
    ∑ k : Fin (d + 1),
      covPairRank (abelianizedNisanMat B.evalPoly d k.val) (supportMatrix P k.val (d - k.val)) ≤ B.totalSize := by
  have ht := thm7_weaklyMonotone_commutative_abp_lower_bound B hB
  have hlayer : ∀ k : Fin (d + 1),
      covPairRank (abelianizedNisanMat B.evalPoly d k.val) (supportMatrix P k.val (d - k.val)) ≤ B.width k := fun k =>
    (prop8_covPairRank_le_weakNonnegRankPair _ _ (ht.1 k).2.1).trans (ht.1 k).2.2
  exact ⟨hlayer, Finset.sum_le_sum fun k _ => hlayer k⟩

/-! ## Section 5: Galvin Subset-Intersection Bridge (`Proposition 9`) -/

/-- Type of `k`-element subsets of `Fin n`. -/
abbrev SubsetIndex (n k : Nat) : Type := { S : Finset (Fin n) // S.card = k }

private theorem finsupp_sum_single_finset {n : Nat} (S : Finset (Fin n)) (j : Fin n) :
    (∑ i ∈ S, Finsupp.single i 1) j = if j ∈ S then 1 else 0 := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; change Finsupp.single a 1 j + (∑ i ∈ s, Finsupp.single i 1) j = _; rw [ih]
      by_cases hja : a = j
      · subst hja; simp [ha]
      · simp [Finset.mem_insert, Ne.symm hja]

/-- Multilinear degree-`k` monomial `∏_{i ∈ S} X_i` corresponding to `S : SubsetIndex n k`. -/
noncomputable def subsetToMonomial {n k : Nat} (S : SubsetIndex n k) : CommMonomial n k :=
  ⟨∑ i ∈ S.1, Finsupp.single i 1, by
    have hlin : ∀ s : Finset (Fin n), (∑ i : Fin n, (∑ a ∈ s, Finsupp.single a 1) i) = s.card := fun s => by
      classical induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          simp only [Finset.sum_insert ha, Finsupp.add_apply, Finset.sum_add_distrib, ih,
            Finset.card_insert_of_notMem ha]
          rw [Finset.sum_eq_single a]
          · simp [Nat.add_comm]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
    exact (hlin S.1).trans S.2⟩

private theorem sum_indicator_card {n : Nat} (s : Finset (Fin n)) :
    (∑ i : Fin n, if i ∈ s then 1 else 0) = s.card := by
  simp_rw [← finsupp_sum_single_finset s]; exact (subsetToMonomial ⟨s, rfl⟩).2

private theorem subsetToMonomial_injective {n k : Nat} : Function.Injective (@subsetToMonomial n k) := by
  intro S₁ S₂ h; apply Subtype.ext; ext j
  have h1 := congrArg (fun α : CommMonomial n k => α.1 j) h
  simp only [subsetToMonomial, finsupp_sum_single_finset] at h1
  by_cases hj1 : j ∈ S₁.1 <;> by_cases hj2 : j ∈ S₂.1 <;> simp [hj1, hj2] at h1 <;> simp [hj1, hj2]

/-- Elementary symmetric polynomial `e_{n, k} = ∑_{|S| = k} ∏_{i ∈ S} X_i`. -/
noncomputable def elemSymmPoly (F : Type) [CommSemiring F] (n k : Nat) : MvPolynomial (Fin n) F :=
  ∑ S : SubsetIndex n k, ∏ i ∈ S.1, MvPolynomial.X i

private theorem prod_X_finset {F : Type*} [CommSemiring F] {n : Nat} (s : Finset (Fin n)) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha,
        show (MvPolynomial.X a : MvPolynomial (Fin n) F) = MvPolynomial.monomial (Finsupp.single a 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, mul_one]

/-- Disjointness matrix `DISJ_{n, a, b}` on `SubsetIndex n a × SubsetIndex n b`. -/
noncomputable def disjointnessMat (F : Type) [Zero F] [One F] (n a b : Nat) :
    Matrix (SubsetIndex n a) (SubsetIndex n b) F :=
  fun A B => by classical exact if Disjoint A.1 B.1 then 1 else 0

/-- **`Proposition 9` (`TR19-100` Galvin Subset-Intersection Cover Bridge):**
any decomposition `M ∈ ValidDecompMatrixSet (elemSymmPoly F n k) j` (`j ≤ k ≤ n`) whose
multilinear restriction `M.submatrix subsetToMonomial subsetToMonomial` is covered by `m`
rectangles inside `disjointnessMat F n j (k - j)` induces `m` subsets `A : Fin m → Finset (Fin n)`
such that every `k`-subset `S` meets some `A t` in exact cardinality `j`. -/
theorem prop9_elemSymm_galvin_cover_bridge {F : Type} [Field F] {n k j m : Nat}
    (_hj : j ≤ k) (_hk : k ≤ n) {M : Matrix (CommMonomial n j) (CommMonomial n (k - j)) F}
    (hM : M ∈ ValidDecompMatrixSet (elemSymmPoly F n k) j)
    (hcov : HasRectPairCover (M.submatrix subsetToMonomial subsetToMonomial) (disjointnessMat F n j (k - j)) m) :
    ∃ A : Fin m → Finset (Fin n), ∀ S : SubsetIndex n k, ∃ t : Fin m, (A t ∩ S.1).card = j := by
  classical
  obtain ⟨R, C, hsupp, hcover⟩ := hcov
  refine ⟨fun t => Finset.univ.filter fun i => ∃ X : SubsetIndex n j, R t X ∧ i ∈ X.1, fun S₀ => ?_⟩
  have hcoeff1 : (elemSymmPoly F n k).coeff (subsetToMonomial S₀).1 = 1 := by
    rw [elemSymmPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single S₀]
    · simp [prod_X_finset, subsetToMonomial, MvPolynomial.coeff_monomial]
    · intro S _ hne; rw [prod_X_finset, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact absurd (subsetToMonomial_injective (Subtype.ext h)) hne
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum1 := hM (subsetToMonomial S₀); rw [hcoeff1] at hsum1
  obtain ⟨u, v, huv, hMuv⟩ : ∃ u v, u.1 + v.1 = (subsetToMonomial S₀).1 ∧ M u v ≠ 0 := by
    by_contra hall; push Not at hall
    have hz : (∑ u : CommMonomial n j, ∑ v : CommMonomial n (k - j),
        if u.1 + v.1 = (subsetToMonomial S₀).1 then M u v else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by split_ifs with h; exact hall u v h; rfl
    rw [hz] at hsum1; exact zero_ne_one hsum1
  have hbd : ∀ i, u.1 i + v.1 i = if i ∈ S₀.1 then 1 else 0 := fun i => by
    simpa [subsetToMonomial, finsupp_sum_single_finset] using congrArg (fun α : Fin n →₀ Nat => α i) huv
  let X₀ := Finset.univ.filter fun i : Fin n => u.1 i = 1
  let Y₀ := Finset.univ.filter fun i : Fin n => v.1 i = 1
  have hu_ind : ∀ i, u.1 i = if i ∈ X₀ then 1 else 0 := fun i => by
    have := hbd i; by_cases hi : i ∈ S₀.1 <;> simp only [hi, ↓reduceIte] at this <;>
      simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and] <;> split_ifs <;> omega
  have hv_ind : ∀ i, v.1 i = if i ∈ Y₀ then 1 else 0 := fun i => by
    have := hbd i; by_cases hi : i ∈ S₀.1 <;> simp only [hi, ↓reduceIte] at this <;>
      simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and] <;> split_ifs <;> omega
  let X : SubsetIndex n j := ⟨X₀, calc X₀.card = ∑ i, (if i ∈ X₀ then 1 else 0) := (sum_indicator_card X₀).symm
    _ = ∑ i, u.1 i := Finset.sum_congr rfl fun i _ => (hu_ind i).symm
    _ = j := u.2⟩
  let Y : SubsetIndex n (k - j) := ⟨Y₀, calc Y₀.card = ∑ i, (if i ∈ Y₀ then 1 else 0) := (sum_indicator_card Y₀).symm
    _ = ∑ i, v.1 i := Finset.sum_congr rfl fun i _ => (hv_ind i).symm
    _ = k - j := v.2⟩
  have hu_eq : u = subsetToMonomial X := Subtype.ext (Finsupp.ext fun i => by
    simp [subsetToMonomial, finsupp_sum_single_finset, hu_ind, X])
  have hv_eq : v = subsetToMonomial Y := Subtype.ext (Finsupp.ext fun i => by
    simp [subsetToMonomial, finsupp_sum_single_finset, hv_ind, Y])
  rw [hu_eq, hv_eq] at hMuv; obtain ⟨t, htR, htC⟩ := hcover X Y hMuv; refine ⟨t, ?_⟩
  have hinter : (Finset.univ.filter fun i => ∃ X' : SubsetIndex n j, R t X' ∧ i ∈ X'.1) ∩ S₀.1 = X.1 := by
    ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨⟨X', hRX', hiX'⟩, hiS⟩
      have hdisj : Disjoint X'.1 Y.1 := by
        have hd := hsupp t X' Y hRX' htC; dsimp only [disjointnessMat] at hd
        split_ifs at hd with h; exact h; exact absurd rfl hd
      have hv0 : v.1 i = 0 := by rw [hv_ind]; simp [show i ∉ Y₀ from Finset.disjoint_left.mp hdisj hiX']
      have hb := hbd i; simp only [hiS, ↓reduceIte] at hb
      simp only [X, X₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro hiX; refine ⟨⟨X, htR, hiX⟩, ?_⟩
      have hb := hbd i; have hu1 : u.1 i = 1 := by rw [hu_ind]; simp [show i ∈ X₀ from hiX]
      by_contra hiS; simp only [hiS, ↓reduceIte] at hb; omega
  rw [hinter, X.2]

/-- End-to-end `Corollary 2 + Proposition 9` bridge for commutative weakly monotone ABPs
computing `elemSymmPoly F n k`: every cut `j ≤ k ≤ n` produces `B.width ⟨j, _⟩` Galvin sets. -/
theorem prop9_cor2_elemSymm_abp_galvin_bridge {F : Type} [Field F] {n k j : Nat}
    (hj : j ≤ k) (hk : k ≤ n) (B : NCABP F n k) (hB : IsWeaklyMonotoneCommABP B (elemSymmPoly F n k)) :
    ∃ A : Fin (B.width ⟨j, Nat.lt_succ_of_le hj⟩) → Finset (Fin n),
      ∀ S : SubsetIndex n k, ∃ t, (A t ∩ S.1).card = j := by
  classical
  let kfin : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hthm := thm7_weaklyMonotone_commutative_abp_lower_bound B hB
  have hcov := hasRectPairCover_mono ((cor2_weaklyMonotone_commutative_cov_lower_bound B hB).1 kfin)
    (covPairRank_spec _ _ (hthm.1 kfin).2.1).1
  obtain ⟨R, C, hsupp, hcover⟩ := hasRectPairCover_submatrix hcov
    (subsetToMonomial (n := n) (k := j)) (subsetToMonomial (n := n) (k := k - j))
  refine prop9_elemSymm_galvin_cover_bridge hj hk (hthm.1 kfin).1 ⟨R, C, fun t X Y hRX hCY => ?_, hcover⟩
  have hs := hsupp t X Y hRX hCY; simp only [Matrix.submatrix_apply, supportMatrix] at hs
  have hdisj : Disjoint X.1 Y.1 := by
    by_contra hnd; obtain ⟨i, hiX, hiY⟩ := Finset.not_disjoint_iff.mp hnd
    have hcoeff0 : (elemSymmPoly F n k).coeff ((subsetToMonomial X).1 + (subsetToMonomial Y).1) = 0 := by
      rw [elemSymmPoly, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun S _ => ?_
      rw [prod_X_finset, MvPolynomial.coeff_monomial]; split_ifs with heq
      · exfalso; have hci := congrArg (fun α : Fin n →₀ Nat => α i) heq
        simp only [Finsupp.add_apply, subsetToMonomial, finsupp_sum_single_finset, hiX, hiY, ↓reduceIte] at hci
        split_ifs at hci; omega
      · rfl
    simp [hcoeff0] at hs
  simp [disjointnessMat, hdisj]

/-- **Unified `TR19-100` Core Results Bundle (for Atlas Integration):**
packages `Prop 1..4`, `Prop 6`, `Prop 7`, `Prop 8`, `Prop 9`, `Lemma 3`, `Theorem 5`, `Theorem 6`,
`Theorem 7`, `Corollary 1`, `Corollary 2`, and the four falsification witnesses `[TR19-100-E1..E4]`. -/
theorem tr19100_core_results_bundle :
    (minNCABPSize ℚ 3 (hPoly ℚ) = 8 ∧ minWeakMonNCABPSize ℚ 3 (hPoly ℚ) = 8 ∧ minMonNCABPSize ℚ 3 (hPoly ℚ) = 9) ∧
    (minNCABPSize ℚ 3 (pPoly ℚ) = 8 ∧ minWeakMonNCABPSize ℚ 3 (pPoly ℚ) = 8 ∧ minMonNCABPSize ℚ 3 (pPoly ℚ) = 9) ∧
    (∀ m n : Nat, 1 ≤ m → 1 ≤ n → minNCABPSize ℚ (3 * m) (qPoly ℚ m n) = 7 * m * n - n + 2 ∧
      minWeakMonNCABPSize ℚ (3 * m) (qPoly ℚ m n) = 7 * m * n - n + 2 ∧
      minMonNCABPSize ℚ (3 * m) (qPoly ℚ m n) = 8 * m * n - n + 2) ∧
    (IsHomogNCPoly 4 (e4Poly ℚ) ∧ e4Poly ℚ ≠ 0 ∧ nisanMat (e4Poly ℚ) 4 2 ≠ 0 ∧
      ncToMvPoly (e4Poly ℚ) = 0 ∧ abelianizedNisanMat (e4Poly ℚ) 4 2 = 0) ∧
    (∀ (n k j : Nat) (hj : j ≤ k) (_hk : k ≤ n) (B : NCABP ℚ n k),
      IsWeaklyMonotoneCommABP B (elemSymmPoly ℚ n k) →
      ∃ A : Fin (B.width ⟨j, Nat.lt_succ_of_le hj⟩) → Finset (Fin n),
        ∀ S : SubsetIndex n k, ∃ t, (A t ∩ S.1).card = j) :=
  ⟨⟨(lemma3_monotone_vs_nonneg_rank_sep ℚ).2.1, (tr19100_e3_hPoly_weaklyMonotone_size_8 ℚ).1,
    (lemma3_monotone_vs_nonneg_rank_sep ℚ).2.2⟩,
   ⟨(thm6_four_var_monotone_vs_nonneg_rank_sep ℚ).2.1, tr19100_e3_pPoly_weaklyMonotone_size_8 ℚ,
    (thm6_four_var_monotone_vs_nonneg_rank_sep ℚ).2.2⟩,
   fun _ _ hm hn => ⟨(cor1_monotone_vs_rank_gap ℚ hm hn).2.2.1, tr19100_e3_qPoly_weaklyMonotone ℚ hm hn,
     (cor1_monotone_vs_rank_gap ℚ hm hn).2.2.2⟩,
   tr19100_e4_comm_cancel_counterexample ℚ,
   fun _ _ _ hj hk B hB => prop9_cor2_elemSymm_abp_galvin_bridge hj hk B hB⟩

end PNP.NonnegRankVsMonotoneABPSepCore
