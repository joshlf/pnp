/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HigmanLinearizationAndMatrixInvUB
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hrubeš–Wigderson Non-Commutative Division Formula Lower Bounds and Circuit Separation

This module develops the Nisan Hankel communication-rank method for linear matrix pencils and
non-commutative arithmetic formulas with division, establishing exponential lower bounds and the
unconditional exponential separation between non-commutative formulas and circuits with division
(Nisan *STOC* 1991; Hrubeš–Wigderson *ITCS* 2014 / *Theory of Computing* 11(14):357–393, 2015,
`doi:10.4086/toc.2015.v011a014`):

1. **Nisan Hankel Matrix & `HomogNCABP` Rank Bound (`Section 1`)**:
   - Defines `hankelMatrixSeries` for `TruncNCSeries` and `hankelMatrixPoly` for `NCPoly`,
     together with `rank_submatrix_le` and `rank_diag_units_eq` over any `[Field F]`.
   - Proves Nisan's rank bound `homogNCABP_hankelRank_le`: every `HomogNCABP F n d W` computes
     a polynomial whose `(k, l)`-split Hankel matrix has rank at most `W`.
2. **Homogeneous Slices of Linear Pencil Inverses (`Section 2`)**:
   - Proves that for any linear pencil `L : LinearPencil F n m` whose constant part `L.constPart`
     is two-sided invertible (`A0Inv`), the inverse `(L.evalTrunc D)⁻¹` in `TruncNCSeries F n D`
     has its degree-`d` homogeneous slice (`d ≤ D`) computed identically by the width-`m`
     homogeneous ABP `linearPencilDegreeSliceABP L A0Inv d s₀ t₀`, yielding
     `linearPencil_degreeSlice_hankelRank_le` (`rank ≤ m`).
3. **Affine-Shifted `NCDivFormula` Rank Bound (`Section 3`)**:
   - Combines Higman linearization (`m ≤ 2 * φ.size`) with pencil affine substitution
     `LinearPencil.substAffine` to prove that for *any* scalar point `b` (or any invertible
     matrix base point `C ∈ GL_n(F)` via `X = C (I - Y)`) at which `φ` is defined, `φ` expands
     in `TruncNCSeries` to a series whose every `(k, l)` Hankel matrix has rank at most `2 * φ.size`.
4. **Exact Hankel Rank `n` of `(I - Y)⁻¹_{0,0}` (`Section 4`)**:
   - Proves `matrixInv_hankelRank_eq`: `(I_n - Y)⁻¹_{0,0}` has Hankel rank `≤ n` for all `(k, l)`
     and exact rank `n` whenever `n ≥ 1, k ≥ 1, l ≥ 1, k + l ≤ D`, explaining why Nisan rank alone
     bounds `NCDivFormula` size for `X⁻¹` by `Ω(n)` whereas exponential formula lower bounds require
     high-Hankel-rank targets.
5. **Exponential `NCDivFormula` Lower Bounds & Unconditional `NCDivFormula ⊊ NCDivCircuit` Separation (`Section 5`)**:
   - Proves `2^{Ω(n)}` `NCDivFormula` size lower bounds (with unbounded `.inv` gates, even under
     arbitrary defined base-point shifts) for the `2`-variable palindrome `palPoly`, non-commutative
     permanent `ncPermPoly`, non-commutative determinant `ncDetPoly`, and recursive palindrome
     `recPalPoly` (`P_n`).
   - Constructs a division-free `O(n)`-gate circuit `recPalCircuit n` (`numGates = 7 * n + 1`)
     computing `P_n`, establishing the unconditional exponential separation
     `ncDivFormula_strict_subset_ncDivCircuit` (`O(n)` circuit vs. `≥ 2^{n - 1}` formula size) as
     well as `ncFormula_strict_subset_ncDivFormula` via `(1 - x)⁻¹`.
-/

namespace PNP.HrubesWigdersonMatrixInvFormulaLB

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP
open PNP.NonCommDivisionCircuitsCore
open PNP.HigmanLinearizationAndMatrixInvUB

/-! ## Section 1: Nisan Hankel Matrices, Submatrix Rank, and `HomogNCABP` Rank Bound -/

/-- Constructive factor rank over an arbitrary commutative ring `R`: `A = ∑ t < r, u_t v_t^T`. -/
def HasFactorRankU {m n : Type*} {R : Type*} [CommSemiring R]
    (A : Matrix m n R) (r : Nat) : Prop :=
  ∃ (u : Fin r → m → R) (v : Fin r → n → R),
    A = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t)

/-- Any matrix with constructive factor rank `≤ r` over `[Field F]` has `Matrix.rank ≤ r`. -/
theorem rank_le_of_hasFactorRankU {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix m n F} {r : Nat} (h : HasFactorRankU A r) :
    A.rank ≤ r := by
  classical
  obtain ⟨u, v, rfl⟩ := h
  let U : Matrix m (Fin r) F := Matrix.of fun i t => u t i
  let V : Matrix (Fin r) n F := Matrix.of fun t j => v t j
  have hmul : (∑ t : Fin r, Matrix.vecMulVec (u t) (v t)) = U * V := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec, U, V]
  rw [hmul]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (Fintype.card_fin r).le)

/-- Convert a length-`k` coordinate tuple `u : Fin k → Fin n` to the word `List.ofFn u`. -/
def tupleToWord {n k : Nat} (u : Fin k → Fin n) : List (Fin n) :=
  List.ofFn u

/-- Every word `tupleToWord u` has exact length `k`. -/
@[simp]
lemma tupleToWord_length {n k : Nat} (u : Fin k → Fin n) : (tupleToWord u).length = k :=
  List.length_ofFn

/-- Reconstruct a tuple `Fin k → Fin n` from a word `w` of length `k`. -/
def wordToTuple {n k : Nat} (w : List (Fin n)) (hw : w.length = k) : Fin k → Fin n :=
  fun i => w[i.val]'(by omega)

/-- Round-trip identity `tupleToWord (wordToTuple w hw) = w`. -/
@[simp]
lemma tupleToWord_wordToTuple {n k : Nat} (w : List (Fin n)) (hw : w.length = k) :
    tupleToWord (wordToTuple w hw) = w := by
  apply List.ext_getElem
  · simp [tupleToWord, hw]
  · intro i hi₁ hi₂
    simp [tupleToWord, wordToTuple]

/-- Round-trip identity `wordToTuple (tupleToWord u) _ = u`. -/
@[simp]
lemma wordToTuple_tupleToWord {n k : Nat} (u : Fin k → Fin n) :
    wordToTuple (tupleToWord u) (tupleToWord_length u) = u := by
  funext i
  simp [wordToTuple, tupleToWord]

/-- Nisan Hankel matrix of a truncated formal non-commutative power series `f : TruncNCSeries R n D`
at word split `(k, l)` (indexing rows by words of length `k` and columns by words of length `l`). -/
def hankelMatrixSeries {R : Type*} [Zero R] {n D : Nat}
    (f : TruncNCSeries R n D) (k l : Nat) :
    Matrix (Fin k → Fin n) (Fin l → Fin n) R :=
  Matrix.of fun u v => f.coeff (tupleToWord u ++ tupleToWord v)

/-- Nisan Hankel matrix of a non-commutative polynomial `p : NCPoly R n` at word split `(k, l)`. -/
noncomputable def hankelMatrixPoly {R : Type*} [Semiring R] {n : Nat}
    (p : NCPoly R n) (k l : Nat) :
    Matrix (Fin k → Fin n) (Fin l → Fin n) R :=
  Matrix.of fun u v => p.coeff (FreeMonoid.ofList (tupleToWord u ++ tupleToWord v))

/-- Compatibility between `hankelMatrixSeries` of `TruncNCSeries.ofNCPoly p` and `hankelMatrixPoly p`
whenever `k + l ≤ D`. -/
theorem hankelMatrixSeries_ofNCPoly {R : Type*} [CommRing R] {n D : Nat}
    (p : NCPoly R n) {k l : Nat} (hkl : k + l ≤ D) :
    hankelMatrixSeries (TruncNCSeries.ofNCPoly (D := D) p) k l = hankelMatrixPoly p k l := by
  ext u v
  have hlen : (tupleToWord u ++ tupleToWord v).length ≤ D := by
    simp [tupleToWord_length]; exact hkl
  simp only [hankelMatrixSeries, hankelMatrixPoly, TruncNCSeries.ofNCPoly, Matrix.of_apply,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hlen, ↓reduceIte]

/-- Submatrix extraction cannot increase matrix rank over any field (`(A.submatrix f g).rank ≤ A.rank`). -/
theorem rank_submatrix_le {α β γ δ F : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [Field F]
    (A : Matrix β γ F) (f : α → β) (g : δ → γ) :
    (A.submatrix f g).rank ≤ A.rank := by
  let P : Matrix α β F := Matrix.of fun a i => if i = f a then 1 else 0
  let Q : Matrix γ δ F := Matrix.of fun j b => if j = g b then 1 else 0
  have hmul : A.submatrix f g = P * A * Q := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (g b)]
    · rw [Finset.sum_eq_single (f a)]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro j _ hj
      simp [hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hmul]
  exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)

/-- Any diagonal matrix over `[Field F]` whose diagonal entries are all nonzero has rank equal
to the cardinality of the index type. -/
theorem rank_diagonal_of_ne_zero {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    (d : α → F) (hd : ∀ i : α, d i ≠ 0) :
    (Matrix.diagonal d).rank = Fintype.card α := by
  let dInv : Matrix α α F := Matrix.diagonal fun i => (d i)⁻¹
  have hprod : Matrix.diagonal d * dInv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, dInv]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [mul_inv_cancel₀ (hd i)]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  apply le_antisymm
  · exact (Matrix.rank_le_card_width (Matrix.diagonal d)).trans (le_refl _)
  · have h1 : (1 : Matrix α α F).rank = Fintype.card α := Matrix.rank_one
    rw [← h1, ← hprod]
    exact Matrix.rank_mul_le_left (Matrix.diagonal d) dInv

/-- Product of `HomogNCABP` transition matrices along word `w` starting at layer `t₀`. -/
def layerWordMat {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (t₀ : Nat) :
    (w : List (Fin n)) → t₀ + w.length ≤ d → Matrix (Fin W) (Fin W) R
  | [], _ => 1
  | i :: ws, h =>
    Matrix.of (A.layerWeight ⟨t₀, by simp at h; omega⟩ i) *
      layerWordMat A (t₀ + 1) ws (by simp at h; omega)

private lemma layerWordMat_congr_idx {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) {t₁ t₂ : Nat} (ht : t₁ = t₂) (w : List (Fin n))
    (h₁ : t₁ + w.length ≤ d) (h₂ : t₂ + w.length ≤ d) :
    layerWordMat A t₁ w h₁ = layerWordMat A t₂ w h₂ := by
  subst ht; rfl

/-- `layerWordMat` splits multiplicatively over list concatenation `u ++ v`. -/
lemma layerWordMat_append {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (t₀ : Nat) (u v : List (Fin n))
    (h : t₀ + (u ++ v).length ≤ d) :
    layerWordMat A t₀ (u ++ v) h =
      layerWordMat A t₀ u (by simp at h; omega) *
        layerWordMat A (t₀ + u.length) v (by simp at h; omega) := by
  induction u generalizing t₀ with
  | nil =>
    simp [layerWordMat]
  | cons i us ih =>
    simp only [List.cons_append, layerWordMat]
    have hlen_uv : (us ++ v).length = us.length + v.length := List.length_append
    have hlen_cons : (i :: us).length = us.length + 1 := List.length_cons
    have hlen_top : (i :: us ++ v).length = us.length + v.length + 1 := by simp [hlen_uv]
    have h1 : (t₀ + 1) + (us ++ v).length ≤ d := by omega
    have h3 : (t₀ + 1) + us.length ≤ d := by omega
    have h4 : (t₀ + 1 + us.length) + v.length ≤ d := by omega
    have h5 : (t₀ + (i :: us).length) + v.length ≤ d := by omega
    have hidx : (t₀ + 1) + us.length = t₀ + (i :: us).length := by omega
    rw [ih (t₀ + 1) h1, Matrix.mul_assoc]
    exact congrArg (fun M => Matrix.of (A.layerWeight ⟨t₀, by omega⟩ i) *
      (layerWordMat A (t₀ + 1) us h3 * M)) (layerWordMat_congr_idx A hidx v h4 h5)

private lemma layerWordMat_snoc {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : List (Fin n)) (i : Fin n)
    (h : 0 + (w ++ [i]).length ≤ d) :
    layerWordMat A 0 (w ++ [i]) h =
      layerWordMat A 0 w (by simp at h; omega) *
        Matrix.of (A.layerWeight ⟨w.length, by simp at h; omega⟩ i) := by
  rw [layerWordMat_append A 0 w [i] h]
  congr 1
  dsimp only [layerWordMat]
  rw [Matrix.mul_one]
  simp only [Nat.zero_add]

private lemma stateFormal_coeff_eq_vecMul_layerWordMat {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) :
    ∀ (t : Nat) (ht : t ≤ d) (w : List (Fin n)) (hw : w.length = t) (q : Fin W),
      (A.stateFormal t ht q).coeff (FreeMonoid.ofList w) =
        ∑ s : Fin W, A.startVec s * layerWordMat A 0 w (by omega) s q := by
  intro t
  induction t with
  | zero =>
    intro ht w hw q
    cases w with
    | nil =>
      have hone : (FreeMonoid.ofList ([] : List (Fin n))) = 1 := rfl
      rw [hone, A.coeff_stateFormal_zero_one ht q]
      simp [layerWordMat, Matrix.one_apply]
    | cons _ _ => simp at hw
  | succ t ih =>
    intro ht w hw q
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton u i _ =>
      have hu_len : u.length = t := by simpa using hw
      have hmul : FreeMonoid.ofList (u ++ [i]) = FreeMonoid.ofList u * FreeMonoid.of i := by
        apply FreeMonoid.toList.injective
        simp
      rw [hmul, A.coeff_stateFormal_mul_of t ht (FreeMonoid.ofList u) i q, HomogNCABP.stepRow]
      have hsnoc := layerWordMat_snoc A u i (by omega)
      rw [hsnoc]
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih (Nat.le_of_succ_le ht) u hu_len r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hidx : (⟨t, ht⟩ : Fin d) = ⟨u.length, by omega⟩ := Fin.ext hu_len.symm
      rw [hidx, mul_assoc]

/-- Constructive factor-rank bound `HasFactorRankU (hankelMatrixPoly A.evalFormal k l) W` for any
`HomogNCABP R n d W` over any commutative ring `R`. -/
theorem homogNCABP_hankelMatrixPoly_hasFactorRank {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (k l : Nat) :
    HasFactorRankU (hankelMatrixPoly A.evalFormal k l) W := by
  by_cases hkl : k + l = d
  · let uVec : Fin W → (Fin k → Fin n) → R := fun q u =>
      ∑ s : Fin W, A.startVec s * layerWordMat A 0 (tupleToWord u) (by simp; omega) s q
    let vVec : Fin W → (Fin l → Fin n) → R := fun q v =>
      ∑ t : Fin W, layerWordMat A k (tupleToWord v) (by simp; omega) q t * A.acceptVec t
    refine ⟨uVec, vVec, ?_⟩
    ext u v
    simp only [hankelMatrixPoly, Matrix.of_apply, A.coeff_evalFormal, HomogNCABP.dotVec,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hlen : (tupleToWord u ++ tupleToWord v).length = d := by
      simp [tupleToWord_length, hkl]
    have hcoeff : ∀ t : Fin W,
        (A.stateFormal d le_rfl t).coeff (FreeMonoid.ofList (tupleToWord u ++ tupleToWord v)) =
          ∑ s : Fin W, A.startVec s *
            layerWordMat A 0 (tupleToWord u ++ tupleToWord v) (by omega) s t :=
      fun t => stateFormal_coeff_eq_vecMul_layerWordMat A d le_rfl
        (tupleToWord u ++ tupleToWord v) hlen t
    simp_rw [hcoeff]
    have hsplit := layerWordMat_append A 0 (tupleToWord u) (tupleToWord v) (by omega)
    simp only [hsplit, Nat.zero_add, tupleToWord_length, Matrix.mul_apply]
    have hsum : ∀ t : Fin W,
        (∑ s : Fin W, A.startVec s *
          ∑ q : Fin W, layerWordMat A 0 (tupleToWord u) (by simp; omega) s q *
            layerWordMat A k (tupleToWord v) (by simp; omega) q t) * A.acceptVec t =
        ∑ q : Fin W, uVec q u *
          (layerWordMat A k (tupleToWord v) (by simp; omega) q t * A.acceptVec t) := by
      intro t
      dsimp only [uVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [mul_assoc]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [vVec]
    rw [Finset.mul_sum]
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
    ext u v
    dsimp only [hankelMatrixPoly, Matrix.of_apply]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_zero, Finset.sum_const_zero]
    apply A.coeff_evalFormal_eq_zero_of_length_ne
    change (tupleToWord u ++ tupleToWord v).length ≠ d
    simp [tupleToWord_length, hkl]

/-- **Nisan's `HomogNCABP` Hankel Rank Bound:**
Over any field `F`, the `(k, l)` Nisan Hankel matrix of the formal polynomial computed by any
width-`W` homogeneous ABP `A : HomogNCABP F n d W` has rank at most `W`. -/
theorem homogNCABP_hankelRank_le {F : Type*} [Field F] {n d W : Nat}
    (A : HomogNCABP F n d W) (k l : Nat) :
    (hankelMatrixPoly A.evalFormal k l).rank ≤ W :=
  rank_le_of_hasFactorRankU (homogNCABP_hankelMatrixPoly_hasFactorRank A k l)

/-! ## Section 2: Homogeneous Slices of Linear Pencil Inverses -/

/-- Step matrices `C_i := -(A0Inv * L.varPart i)` appearing in `(L(x))⁻¹ = (I - ∑ x_i C_i)⁻¹ A0Inv`. -/
def linearPencilStepMats {R : Type*} [Ring R] {n m : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) :
    Fin n → Matrix (Fin m) (Fin m) R :=
  fun i => -(A0Inv * L.varPart i)

/-- Product `C_{w_0} * C_{w_1} * ... * C_{w_{k-1}}` of a family of `m × m` matrices along a word `w`. -/
def matWordProd {R : Type*} [Ring R] {n m : Nat}
    (C : Fin n → Matrix (Fin m) (Fin m) R) : List (Fin n) → Matrix (Fin m) (Fin m) R
  | [] => 1
  | i :: ws => C i * matWordProd C ws

/-- `matWordProd` is multiplicative under word concatenation. -/
lemma matWordProd_append {R : Type*} [Ring R] {n m : Nat}
    (C : Fin n → Matrix (Fin m) (Fin m) R) (u v : List (Fin n)) :
    matWordProd C (u ++ v) = matWordProd C u * matWordProd C v := by
  induction u with
  | nil => simp [matWordProd]
  | cons i us ih => simp [matWordProd, ih, Matrix.mul_assoc]

/-- Shift matrix `M := ∑ i, algebraMap (-A0Inv * L.varPart i) * var i` in `TruncNCSeries R n D`. -/
def linearPencilShiftMat {R : Type*} [CommRing R] {n m : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) (D : Nat) :
    Matrix (Fin m) (Fin m) (TruncNCSeries R n D) :=
  Matrix.of fun r c =>
    ∑ i : Fin n,
      algebraMap R (TruncNCSeries R n D) (linearPencilStepMats L A0Inv i r c) *
        TruncNCSeries.var i

private lemma coeff_algebraMap_mul_var {R : Type*} [CommRing R] {n D : Nat}
    (a : R) (i : Fin n) (w : List (Fin n)) :
    (algebraMap R (TruncNCSeries R n D) a * TruncNCSeries.var i).coeff w =
      if w.length ≤ D ∧ w = [i] then a else 0 := by
  by_cases hw : w.length ≤ D
  · rw [TruncNCSeries.coeff_mul_of_le (w := w) _ _ hw]
    rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp only [Fin.val_zero, List.take_zero, TruncNCSeries.coeff_algebraMap, List.isEmpty_nil,
        ↓reduceIte, List.drop_zero, TruncNCSeries.coeff_var, hw, true_and]
      split_ifs <;> simp
    · intro k _ hk
      have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
      have hne : (w.take k.val).isEmpty = false := by
        have hlen : 0 < (w.take k.val).length := by
          rw [List.length_take_of_le (by omega)]; exact hk0
        cases ht : w.take k.val with
        | nil => simp [ht] at hlen
        | cons _ _ => rfl
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have h0 : (algebraMap R (TruncNCSeries R n D) a * TruncNCSeries.var i).coeff w = 0 :=
      TruncNCSeries.zero_of_gt _ w (by omega)
    simp [hw, h0]

private lemma truncNCSeries_coeff_finset_sum {R : Type*} [Ring R] {n D : Nat}
    {ι : Type*} (s : Finset ι) (f : ι → TruncNCSeries R n D) (w : List (Fin n)) :
    (∑ q ∈ s, f q).coeff w = ∑ q ∈ s, (f q).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma linearPencilShiftMat_coeff {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) (r c : Fin m) (w : List (Fin n)) :
    (linearPencilShiftMat L A0Inv D r c).coeff w =
      if w.length = 1 ∧ w.length ≤ D then
        match w with
        | [a] => linearPencilStepMats L A0Inv a r c
        | _ => 0
      else 0 := by
  dsimp only [linearPencilShiftMat, Matrix.of_apply]
  rw [truncNCSeries_coeff_finset_sum]
  simp_rw [coeff_algebraMap_mul_var]
  cases w with
  | nil => simp
  | cons a t =>
    cases t with
    | nil =>
      by_cases hD : 1 ≤ D
      · simp only [List.length_singleton, hD, and_self, ↓reduceIte, true_and]
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hi
          have hne : ([a] : List (Fin n)) ≠ [i] := fun h => hi (List.cons.inj h).1.symm
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hnot : ¬ 1 ≤ D := hD
        simp [hnot]
    | cons b t' =>
      have hne : ∀ i : Fin n, a :: b :: t' ≠ [i] := fun i h => by cases h
      simp [hne]

/-- Power formula for `linearPencilShiftMat`: the coefficient of word `w` in `(M^k) r c` is
`matWordProd (linearPencilStepMats L A0Inv) w r c` when `w.length = k ≤ D`, and `0` otherwise. -/
theorem pow_linearPencilShiftMat_coeff {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) :
    ∀ (k : Nat) (r c : Fin m) (w : List (Fin n)),
      (((linearPencilShiftMat L A0Inv D) ^ k) r c).coeff w =
        if w.length = k ∧ w.length ≤ D then matWordProd (linearPencilStepMats L A0Inv) w r c
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro r c w
    rw [pow_zero]
    cases w with
    | nil => by_cases hrc : r = c <;> simp [Matrix.one_apply, matWordProd, hrc]
    | cons a t => by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  | succ k ih =>
    intro r c w
    rw [pow_succ, Matrix.mul_apply, truncNCSeries_coeff_finset_sum]
    by_cases hwD : w.length ≤ D
    · induction w using List.reverseRecOn with
      | nil =>
        simp only [List.length_nil, Nat.zero_ne_add_one, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [TruncNCSeries.coeff_mul_of_le (w := []) _ _ hwD]
        simp [linearPencilShiftMat_coeff]
      | append_singleton u a _ =>
        have huD_succ : u.length + 1 ≤ D := by simpa using hwD
        have hu_len : (u ++ [a]).length = u.length + 1 := by simp
        rw [hu_len]
        have hterm : ∀ q : Fin m,
            (((linearPencilShiftMat L A0Inv D ^ k) r q) *
              (linearPencilShiftMat L A0Inv D q c)).coeff (u ++ [a]) =
            if u.length = k then
              matWordProd (linearPencilStepMats L A0Inv) u r q *
                linearPencilStepMats L A0Inv a q c
            else 0 := by
          intro q
          rw [TruncNCSeries.coeff_mul_of_le (w := u ++ [a]) _ _ hwD]
          refine (Finset.sum_eq_single
            (⟨u.length, by simp⟩ : Fin ((u ++ [a]).length + 1)) ?_ ?_).trans ?_
          · intro i _ hi
            have hne : i.val ≠ u.length := fun h => hi (Fin.ext h)
            have hlen_ua : (u ++ [a]).length = u.length + 1 := by simp
            have hdrop_len : ((u ++ [a]).drop i.val).length = (u ++ [a]).length - i.val :=
              List.length_drop
            have hnot1 : ¬ (((u ++ [a]).drop i.val).length = 1 ∧
                ((u ++ [a]).drop i.val).length ≤ D) := by
              rw [hdrop_len]
              have := i.isLt
              omega
            rw [linearPencilShiftMat_coeff]
            simp only [hnot1, ↓reduceIte, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
          · have htake : (u ++ [a]).take u.length = u := List.take_left
            have hdrop : (u ++ [a]).drop u.length = [a] := List.drop_left
            have huD : u.length ≤ D := by omega
            have h1D : (1 : Nat) ≤ D := by omega
            rw [htake, hdrop, ih r q u, linearPencilShiftMat_coeff]
            simp only [List.length_singleton, huD, h1D, and_self, and_true, ↓reduceIte]
            by_cases huk : u.length = k <;> simp [huk]
        simp_rw [hterm]
        by_cases huk : u.length = k
        · have hpos : k + 1 ≤ D := by omega
          simp only [huk, hpos, and_self, ↓reduceIte]
          rw [matWordProd_append, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp [matWordProd]
        · have hne : ¬ (u.length + 1 = k + 1 ∧ u.length + 1 ≤ D) := by omega
          simp only [huk, ↓reduceIte, hne, Finset.sum_const_zero]
    · have hfalse : ¬ (w.length = k + 1 ∧ w.length ≤ D) := fun h => hwD h.2
      simp only [hfalse, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => TruncNCSeries.zero_of_gt _ w (by omega)

/-- `(linearPencilShiftMat L A0Inv D) ^ (D + 1) = 0` in `Matrix (Fin m) (Fin m) (TruncNCSeries R n D)`. -/
theorem linearPencilShiftMat_pow_succ_eq_zero {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) :
    (linearPencilShiftMat L A0Inv D) ^ (D + 1) = 0 := by
  ext r c w
  rw [pow_linearPencilShiftMat_coeff]
  have hfalse : ¬ (w.length = D + 1 ∧ w.length ≤ D) := by omega
  simp [hfalse]

private lemma one_sub_mul_linearPencilShiftMat {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) :
    (1 - linearPencilShiftMat L A0Inv D) *
        (∑ k ∈ Finset.range (D + 1), (linearPencilShiftMat L A0Inv D) ^ k) = 1 ∧
      (∑ k ∈ Finset.range (D + 1), (linearPencilShiftMat L A0Inv D) ^ k) *
        (1 - linearPencilShiftMat L A0Inv D) = 1 := by
  let M := linearPencilShiftMat L A0Inv D
  have hshift_L : ∑ k ∈ Finset.range (D + 1), M * M ^ k = ∑ k ∈ Finset.range (D + 1), M ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ' M k).symm
  have hshift_R : ∑ k ∈ Finset.range (D + 1), M ^ k * M = ∑ k ∈ Finset.range (D + 1), M ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ M k).symm
  have htel : ∀ N : Nat,
      (∑ k ∈ Finset.range N, M ^ k) - ∑ k ∈ Finset.range N, M ^ (k + 1) = M ^ 0 - M ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ k ∈ Finset.range N, M ^ k + M ^ N) -
            (∑ k ∈ Finset.range N, M ^ (k + 1) + M ^ (N + 1)) =
          ((∑ k ∈ Finset.range N, M ^ k) - ∑ k ∈ Finset.range N, M ^ (k + 1)) +
            (M ^ N - M ^ (N + 1)) := by abel
        _ = (M ^ 0 - M ^ N) + (M ^ N - M ^ (N + 1)) := by rw [ih]
        _ = M ^ 0 - M ^ (N + 1) := by abel
  refine ⟨?_, ?_⟩
  · rw [sub_mul, one_mul, Matrix.mul_sum, hshift_L, htel (D + 1), pow_zero,
      linearPencilShiftMat_pow_succ_eq_zero, sub_zero]
  · rw [mul_sub, mul_one, Matrix.sum_mul, hshift_R, htel (D + 1), pow_zero,
      linearPencilShiftMat_pow_succ_eq_zero, sub_zero]

/-- Explicit Neumann-series inverse `(∑_{k ≤ D} M^k) * A0Inv` of `L.evalTrunc D` in
`Matrix (Fin m) (Fin m) (TruncNCSeries R n D)`. -/
def linearPencilInvTrunc {R : Type*} [CommRing R] {n m : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) (D : Nat) :
    Matrix (Fin m) (Fin m) (TruncNCSeries R n D) :=
  (∑ k ∈ Finset.range (D + 1), (linearPencilShiftMat L A0Inv D) ^ k) *
    A0Inv.map (algebraMap R (TruncNCSeries R n D))

/-- Factoring `L.evalTrunc D = L.constPart.map ι * (1 - linearPencilShiftMat L A0Inv D)` whenever
`L.constPart * A0Inv = 1`. -/
theorem evalTrunc_eq_const_mul_one_sub {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    (hAR : L.constPart * A0Inv = 1) :
    L.evalTrunc D =
      L.constPart.map (algebraMap R (TruncNCSeries R n D)) *
        (1 - linearPencilShiftMat L A0Inv D) := by
  let ι := algebraMap R (TruncNCSeries R n D)
  ext r c
  rw [Matrix.mul_apply]
  dsimp only [LinearPencil.evalTrunc, LinearPencil.evalAlg, Matrix.of_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, linearPencilShiftMat]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hconst : ∑ k : Fin m, ι (L.constPart r k) * (if k = c then (1 : TruncNCSeries R n D) else 0) =
      ι (L.constPart r c) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hvar : (∑ k : Fin m, ι (L.constPart r k) *
      ∑ i : Fin n, ι (linearPencilStepMats L A0Inv i k c) * TruncNCSeries.var i) =
      -(∑ i : Fin n, ι (L.varPart i r c) * TruncNCSeries.var i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hneg : -(ι (L.varPart i r c) * TruncNCSeries.var i) =
        ι (-(L.varPart i r c)) * TruncNCSeries.var i := by simp
    rw [hneg]
    have hprod : ∑ k : Fin m,
        ι (L.constPart r k) * (ι (linearPencilStepMats L A0Inv i k c) * TruncNCSeries.var i) =
        ι (∑ k : Fin m, L.constPart r k * linearPencilStepMats L A0Inv i k c) *
          TruncNCSeries.var i := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_assoc]
    rw [hprod]
    congr 2
    dsimp only [linearPencilStepMats]
    have hmul : ∑ k : Fin m, L.constPart r k * (-(A0Inv * L.varPart i)) k c =
        -(L.constPart * (A0Inv * L.varPart i)) r c := by
      simp [Matrix.mul_apply]
    rw [hmul, ← Matrix.mul_assoc, hAR, Matrix.one_mul]
  rw [hconst, hvar, sub_neg_eq_add]

/-- Two-sided inverse correctness of `linearPencilInvTrunc` whenever `A0Inv` is a two-sided
inverse of `L.constPart`. -/
theorem linearPencilInvTrunc_spec {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    (hAR : L.constPart * A0Inv = 1) (hAL : A0Inv * L.constPart = 1) :
    L.evalTrunc D * linearPencilInvTrunc L A0Inv D = 1 ∧
      linearPencilInvTrunc L A0Inv D * L.evalTrunc D = 1 := by
  let ι := algebraMap R (TruncNCSeries R n D)
  let M := linearPencilShiftMat L A0Inv D
  let invM := ∑ k ∈ Finset.range (D + 1), M ^ k
  have hinvM := one_sub_mul_linearPencilShiftMat L A0Inv (D := D)
  have hfact := evalTrunc_eq_const_mul_one_sub L A0Inv hAR (D := D)
  have hmapR : L.constPart.map ι * A0Inv.map ι = 1 := by
    rw [← Matrix.map_mul, hAR]
    ext r c
    simp [Matrix.one_apply, ι]
  have hmapL : A0Inv.map ι * L.constPart.map ι = 1 := by
    rw [← Matrix.map_mul, hAL]
    ext r c
    simp [Matrix.one_apply, ι]
  refine ⟨?_, ?_⟩
  · change L.evalTrunc D * (invM * A0Inv.map ι) = 1
    rw [hfact, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - M) invM (A0Inv.map ι),
      hinvM.1, Matrix.one_mul, hmapR]
  · change (invM * A0Inv.map ι) * L.evalTrunc D = 1
    rw [hfact, Matrix.mul_assoc invM (A0Inv.map ι) _,
      ← Matrix.mul_assoc (A0Inv.map ι) (L.constPart.map ι) (1 - M),
      hmapL, Matrix.one_mul, hinvM.2]

/-- Exact entrywise word coefficients of `linearPencilInvTrunc L A0Inv D` for words of length `≤ D`. -/
theorem linearPencilInvTrunc_coeff {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    {r c : Fin m} {w : List (Fin n)} (hw : w.length ≤ D) :
    (linearPencilInvTrunc L A0Inv D r c).coeff w =
      (matWordProd (linearPencilStepMats L A0Inv) w * A0Inv) r c := by
  dsimp only [linearPencilInvTrunc]
  rw [Matrix.mul_apply, truncNCSeries_coeff_finset_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hmul : (((∑ k ∈ Finset.range (D + 1), (linearPencilShiftMat L A0Inv D) ^ k) r q) *
      (A0Inv.map (algebraMap R (TruncNCSeries R n D))) q c).coeff w =
      ((∑ k ∈ Finset.range (D + 1), (linearPencilShiftMat L A0Inv D) ^ k) r q).coeff w *
        A0Inv q c := by
    rw [TruncNCSeries.coeff_mul_of_le (w := w) _ _ hw]
    rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
    · simp
    · intro i _ hi
      have hlt : i.val < w.length := by
        have := i.isLt; have hne : i.val ≠ w.length := fun h => hi (Fin.ext h); omega
      have hne : (w.drop i.val).isEmpty = false := by
        have hlen : 0 < (w.drop i.val).length := by simp; omega
        cases hd : w.drop i.val with
        | nil => simp [hd] at hlen
        | cons _ _ => rfl
      simp [Matrix.map_apply, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hmul, Matrix.sum_apply, truncNCSeries_coeff_finset_sum]
  rw [Finset.sum_eq_single w.length]
  · simp [pow_linearPencilShiftMat_coeff, hw]
  · intro k _ hk
    rw [pow_linearPencilShiftMat_coeff]
    have hne : ¬ (w.length = k ∧ w.length ≤ D) := fun h => hk h.1.symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)) hnot

/-- Homogeneous degree-`d` `HomogNCABP` of width `m` extracting the degree-`d` slice of entry
`(s₀, t₀)` of `(L(x))⁻¹`. -/
def linearPencilDegreeSliceABP {R : Type*} [Ring R] {n m : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    (d : Nat) (s₀ t₀ : Fin m) : HomogNCABP R n d m where
  startVec q := if q = s₀ then 1 else 0
  layerWeight _ i u v := linearPencilStepMats L A0Inv i u v
  acceptVec q := A0Inv q t₀

private lemma layerWordMat_linearPencilDegreeSliceABP {R : Type*} [Ring R] {n m d : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R) (s₀ t₀ : Fin m) :
    ∀ (t₀' : Nat) (w : List (Fin n)) (h : t₀' + w.length ≤ d),
      layerWordMat (linearPencilDegreeSliceABP L A0Inv d s₀ t₀) t₀' w h =
        matWordProd (linearPencilStepMats L A0Inv) w := by
  intro t₀' w
  induction w generalizing t₀' with
  | nil => intro _; rfl
  | cons i ws ih =>
    intro h
    dsimp only [layerWordMat, matWordProd]
    rw [ih (t₀' + 1) (by simp at h; omega)]
    rfl

/-- Exact coefficient identity linking `linearPencilDegreeSliceABP` and `linearPencilInvTrunc`:
for every word `w` of length `d ≤ D`, `(linearPencilDegreeSliceABP ...).evalFormal.coeff w` equals
`(linearPencilInvTrunc L A0Inv D s₀ t₀).coeff w`. -/
theorem linearPencilDegreeSliceABP_coeff {R : Type*} [CommRing R] {n m D d : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    (s₀ t₀ : Fin m) {w : List (Fin n)} (hw : w.length = d) (hd : d ≤ D) :
    (linearPencilDegreeSliceABP L A0Inv d s₀ t₀).evalFormal.coeff (FreeMonoid.ofList w) =
      (linearPencilInvTrunc L A0Inv D s₀ t₀).coeff w := by
  rw [linearPencilInvTrunc_coeff L A0Inv (hw ▸ hd), HomogNCABP.coeff_evalFormal,
    HomogNCABP.dotVec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [stateFormal_coeff_eq_vecMul_layerWordMat (linearPencilDegreeSliceABP L A0Inv d s₀ t₀)
    d le_rfl w hw q]
  rw [layerWordMat_linearPencilDegreeSliceABP]
  change (∑ s : Fin m, (if s = s₀ then (1 : R) else 0) *
      matWordProd (linearPencilStepMats L A0Inv) w s q) * A0Inv q t₀ = _
  rw [Finset.sum_eq_single s₀]
  · simp
  · intro s _ hs; simp [hs]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact Nisan Hankel matrix agreement between `linearPencilInvTrunc` and
`linearPencilDegreeSliceABP` at any split `(k, l)` with `k + l ≤ D`. -/
theorem hankelMatrixSeries_linearPencilInvTrunc_eq {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) (A0Inv : Matrix (Fin m) (Fin m) R)
    (s₀ t₀ : Fin m) {k l : Nat} (hkl : k + l ≤ D) :
    hankelMatrixSeries (linearPencilInvTrunc L A0Inv D s₀ t₀) k l =
      hankelMatrixPoly (linearPencilDegreeSliceABP L A0Inv (k + l) s₀ t₀).evalFormal k l := by
  ext u v
  simp only [hankelMatrixSeries, hankelMatrixPoly, Matrix.of_apply]
  have hlen : (tupleToWord u ++ tupleToWord v).length = k + l := by
    simp [tupleToWord_length]
  exact (linearPencilDegreeSliceABP_coeff L A0Inv s₀ t₀ hlen hkl).symm

/-- **Linear Pencil Degree-Slice Hankel Rank Bound:**
Over any field `F`, for any dimension-`m` linear pencil `L` with two-sided invertible `L.constPart`
(`A0Inv`) and any two-sided inverse `LInv` of `L.evalTrunc D`, every entry `(s₀, t₀)` of `LInv` has
Nisan Hankel matrix rank at most `m` at every word split `(k, l)` with `k + l ≤ D`. -/
theorem linearPencil_degreeSlice_hankelRank_le {F : Type*} [Field F] {n m D : Nat}
    (L : LinearPencil F n m) (A0Inv : Matrix (Fin m) (Fin m) F)
    (hAR : L.constPart * A0Inv = 1) (hAL : A0Inv * L.constPart = 1)
    (LInv : Matrix (Fin m) (Fin m) (TruncNCSeries F n D))
    (hInv : L.evalTrunc D * LInv = 1)
    (s₀ t₀ : Fin m) {k l : Nat} (hkl : k + l ≤ D) :
    (hankelMatrixSeries (LInv s₀ t₀) k l).rank ≤ m := by
  have huniq : LInv = linearPencilInvTrunc L A0Inv D := by
    have hL := (linearPencilInvTrunc_spec L A0Inv hAR hAL (D := D)).2
    calc
      LInv = 1 * LInv := (one_mul _).symm
      _ = (linearPencilInvTrunc L A0Inv D * L.evalTrunc D) * LInv := by rw [hL]
      _ = linearPencilInvTrunc L A0Inv D * (L.evalTrunc D * LInv) := Matrix.mul_assoc _ _ _
      _ = linearPencilInvTrunc L A0Inv D * 1 := by rw [hInv]
      _ = linearPencilInvTrunc L A0Inv D := Matrix.mul_one _
  rw [huniq, hankelMatrixSeries_linearPencilInvTrunc_eq L A0Inv s₀ t₀ hkl]
  exact homogNCABP_hankelRank_le (linearPencilDegreeSliceABP L A0Inv (k + l) s₀ t₀) k l

/-! ## Section 3: Affine-Shifted `NCDivFormula` Evaluation & Hankel Rank Lower Bounds -/

/-- Affine substitution `x_i ↦ b_i + ∑_j M_{i,j} y_j` into a linear matrix pencil `L`, preserving
matrix dimension `m` identically. -/
def substAffinePencil {R : Type*} [Ring R] {n p m : Nat}
    (L : LinearPencil R n m) (b : Fin n → R) (M : Fin n → Fin p → R) :
    LinearPencil R p m where
  constPart := L.constPart + ∑ i : Fin n, b i • L.varPart i
  varPart j := ∑ i : Fin n, M i j • L.varPart i

/-- Evaluating `substAffinePencil L b M` at `y : Fin p → S` equals `L.evalAlg` evaluated at the
affine shift `i ↦ b_i + ∑ j, M_{i,j} * y_j`. -/
theorem evalAlg_substAffinePencil {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {n p m : Nat} (L : LinearPencil R n m) (b : Fin n → R) (M : Fin n → Fin p → R)
    (y : Fin p → S) :
    (substAffinePencil L b M).evalAlg y =
      L.evalAlg (fun i => algebraMap R S (b i) + ∑ j : Fin p, algebraMap R S (M i j) * y j) := by
  ext r c
  simp only [substAffinePencil, LinearPencil.evalAlg, Matrix.of_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul]
  rw [add_assoc]
  congr 1
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_mul, mul_comm (b i) (L.varPart i r c), map_mul]
  · rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_comm (M i j) (L.varPart i r c), map_mul]

/-- The constant matrix of `substAffinePencil L b M` equals `L.evalAlg b`. -/
theorem substAffinePencil_constPart {R : Type*} [CommRing R] {n p m : Nat}
    (L : LinearPencil R n m) (b : Fin n → R) (M : Fin n → Fin p → R) :
    (substAffinePencil L b M).constPart = L.evalAlg b := by
  ext r c
  simp [substAffinePencil, LinearPencil.evalAlg, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- Mapping `L.evalTrunc D` through `TruncNCSeries.constantCoeffAlg` recovers `L.constPart`. -/
theorem evalTrunc_map_constantCoeffAlg {R : Type*} [CommRing R] {n m D : Nat}
    (L : LinearPencil R n m) :
    (L.evalTrunc D).map TruncNCSeries.constantCoeffAlg = L.constPart := by
  ext r c
  simp only [Matrix.map_apply, LinearPencil.evalTrunc, LinearPencil.evalAlg, Matrix.of_apply]
  have hcc : ∀ f : TruncNCSeries R n D, TruncNCSeries.constantCoeffAlg f = f.coeff [] :=
    fun _ => rfl
  rw [map_add, map_sum, hcc, TruncNCSeries.coeff_algebraMap, List.isEmpty_nil]
  simp only [ite_true]
  have h0 : (∑ x : Fin n, TruncNCSeries.constantCoeffAlg
      (algebraMap R (TruncNCSeries R n D) (L.varPart x r c) * TruncNCSeries.var x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hcc, coeff_algebraMap_mul_var]
    simp
  rw [h0, add_zero]

/-- **Base-Point Shifting Theorem (`evalInAlg_affineShift_of_definedAt`):**
Whenever `φ : NCDivFormula F n` is defined at a scalar point `b : Fin n → F` (`EvalInAlg φ b v₀`),
for every linear perturbation `M : Fin n → Fin p → F` and every truncation degree `D`, `φ` evaluates
in `TruncNCSeries F p D` at `y ↦ b + M y` to a unique power series `S` with constant term `v₀`. -/
theorem evalInAlg_affineShift_of_definedAt {F : Type*} [Field F] [DecidableEq F]
    {n p : Nat} (φ : NCDivFormula F n) (b : Fin n → F) (v₀ : F)
    (hφ : NCDivFormula.EvalInAlg φ b v₀) (M : Fin n → Fin p → F) (D : Nat) :
    ∃ S : TruncNCSeries F p D,
      NCDivFormula.EvalInAlg φ
        (fun i => algebraMap F (TruncNCSeries F p D) (b i) +
          ∑ j : Fin p, algebraMap F (TruncNCSeries F p D) (M i j) * TruncNCSeries.var j) S ∧
      S.coeff [] = v₀ := by
  let x : Fin n → TruncNCSeries F p D := fun i =>
    algebraMap F (TruncNCSeries F p D) (b i) +
      ∑ j : Fin p, algebraMap F (TruncNCSeries F p D) (M i j) * TruncNCSeries.var j
  have hx0 : ∀ i : Fin n, (x i).coeff [] = b i := fun i => by
    dsimp only [x]
    rw [TruncNCSeries.coeff_add, truncNCSeries_coeff_finset_sum]
    have h0 : (∑ j : Fin p, (algebraMap F (TruncNCSeries F p D) (M i j) *
        TruncNCSeries.var j).coeff []) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_algebraMap_mul_var]
      simp
    simp [h0]
  change ∃ S : TruncNCSeries F p D, NCDivFormula.EvalInAlg φ x S ∧ S.coeff [] = v₀
  induction hφ with
  | const c _ =>
    exact ⟨algebraMap F (TruncNCSeries F p D) c, NCDivFormula.EvalInAlg.const c x, by simp⟩
  | var i _ =>
    exact ⟨x i, NCDivFormula.EvalInAlg.var i x, hx0 i⟩
  | add _ _ ihf ihg =>
    obtain ⟨Sf, hSf, hcf⟩ := ihf hx0
    obtain ⟨Sg, hSg, hcg⟩ := ihg hx0
    exact ⟨Sf + Sg, NCDivFormula.EvalInAlg.add hSf hSg, by simp [hcf, hcg]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨Sf, hSf, hcf⟩ := ihf hx0
    obtain ⟨Sg, hSg, hcg⟩ := ihg hx0
    refine ⟨Sf * Sg, NCDivFormula.EvalInAlg.mul hSf hSg, ?_⟩
    rw [TruncNCSeries.coeff_mul_of_le (w := []) _ _ (Nat.zero_le D)]
    simp [hcf, hcg]
  | @inv f _ a v _ ha hv ih =>
    obtain ⟨Sf, hSf, hcf⟩ := ih hx0
    let Sv := TruncNCSeries.invTruncWith Sf v
    have hR : Sf * Sv = 1 := TruncNCSeries.mul_invTruncWith Sf v (hcf ▸ ha) (hcf ▸ hv)
    have hL : Sv * Sf = 1 := TruncNCSeries.invTruncWith_mul Sf v (hcf ▸ hv)
    have hcv : Sv.coeff [] = v := by
      have hc := congrArg (fun s : TruncNCSeries F p D => s.coeff []) hL
      rw [TruncNCSeries.coeff_mul_of_le (w := []) Sv Sf (Nat.zero_le D)] at hc
      simp only [List.take_nil, List.drop_nil, hcf, TruncNCSeries.coeff_one,
        List.isEmpty_nil, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        List.length_nil, Nat.zero_add, one_smul] at hc
      calc
        Sv.coeff [] = Sv.coeff [] * 1 := (mul_one _).symm
        _ = Sv.coeff [] * (a * v) := by rw [ha]
        _ = (Sv.coeff [] * a) * v := (mul_assoc _ _ _).symm
        _ = 1 * v := by rw [hc]
        _ = v := one_mul v
    exact ⟨Sv, NCDivFormula.EvalInAlg.inv hSf hR hL, hcv⟩

/-- **`NCDivFormula` Hankel Rank Lower Bound at `Y = 0` (`ncDivFormula_hankelRank_le_atZero`):**
Every `NCDivFormula F n` evaluating in `TruncNCSeries F n D` at `var` to `S` satisfies
`(hankelMatrixSeries S k l).rank ≤ 2 * φ.size` for all `k + l ≤ D`. -/
theorem ncDivFormula_hankelRank_le_atZero {F : Type*} [Field F] {n D : Nat}
    (φ : NCDivFormula F n) (S : TruncNCSeries F n D)
    (hφ : NCDivFormula.EvalInAlg φ TruncNCSeries.var S)
    {k l : Nat} (hkl : k + l ≤ D) :
    (hankelMatrixSeries S k l).rank ≤ 2 * φ.size := by
  let L := higmanPencil φ
  have hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
  obtain ⟨LInv, hR, hL, hcorner⟩ := higmanLinearize_spec φ TruncNCSeries.var S hφ
  let A0Inv : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) F :=
    LInv.map TruncNCSeries.constantCoeffAlg
  have hAR : L.constPart * A0Inv = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun M : Matrix _ _ (TruncNCSeries F n D) =>
      M.map TruncNCSeries.constantCoeffAlg) hR
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [L, LinearPencil.evalTrunc, A0Inv, apply_ite] using hij
  have hAL : A0Inv * L.constPart = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun M : Matrix _ _ (TruncNCSeries F n D) =>
      M.map TruncNCSeries.constantCoeffAlg) hL
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [L, LinearPencil.evalTrunc, A0Inv, apply_ite] using hij
  have hrank : (hankelMatrixSeries (LInv (firstFin hm) (lastFin hm)) k l).rank ≤ higmanDim φ :=
    linearPencil_degreeSlice_hankelRank_le L A0Inv hAR hAL LInv hR (firstFin hm) (lastFin hm) hkl
  rw [hcorner] at hrank
  exact hrank.trans (higmanDim_le_two_mul_size φ)

/-- **Arbitrary Base-Point Affine-Shift Hankel Rank Lower Bound (`ncDivFormula_hankelRank_le_affineShift`):**
For ANY scalar point `b : Fin n → F` at which `φ : NCDivFormula F n` is defined (`EvalInAlg φ b v₀`)
and ANY linear perturbation `M : Fin n → Fin p → F`, the formal power series expansion `S` of
`φ(b + M y)` in `TruncNCSeries F p D` satisfies `(hankelMatrixSeries S k l).rank ≤ 2 * φ.size`
for every word split `(k, l)` with `k + l ≤ D`. -/
theorem ncDivFormula_hankelRank_le_affineShift {F : Type*} [Field F] [DecidableEq F]
    {n p D : Nat} (φ : NCDivFormula F n) (b : Fin n → F) (v₀ : F)
    (hφ : NCDivFormula.EvalInAlg φ b v₀) (M : Fin n → Fin p → F) :
    ∃ S : TruncNCSeries F p D,
      NCDivFormula.EvalInAlg φ
        (fun i => algebraMap F (TruncNCSeries F p D) (b i) +
          ∑ j : Fin p, algebraMap F (TruncNCSeries F p D) (M i j) * TruncNCSeries.var j) S ∧
      S.coeff [] = v₀ ∧
      ∀ k l : Nat, k + l ≤ D → (hankelMatrixSeries S k l).rank ≤ 2 * φ.size := by
  obtain ⟨S, hS, hc0⟩ := evalInAlg_affineShift_of_definedAt φ b v₀ hφ M D
  refine ⟨S, hS, hc0, fun k l hkl => ?_⟩
  let L := substAffinePencil (higmanPencil φ) b M
  have hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
  obtain ⟨LInv, hR, hL, hcorner⟩ := higmanLinearize_spec φ _ S hS
  have heval_eq : L.evalTrunc D = (higmanPencil φ).evalAlg
      (fun i => algebraMap F (TruncNCSeries F p D) (b i) +
        ∑ j : Fin p, algebraMap F (TruncNCSeries F p D) (M i j) * TruncNCSeries.var j) :=
    evalAlg_substAffinePencil (higmanPencil φ) b M TruncNCSeries.var
  have hR' : L.evalTrunc D * LInv = 1 := heval_eq.symm ▸ hR
  have hL' : LInv * L.evalTrunc D = 1 := heval_eq.symm ▸ hL
  let A0Inv : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) F :=
    LInv.map TruncNCSeries.constantCoeffAlg
  have hAR : L.constPart * A0Inv = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun Q : Matrix _ _ (TruncNCSeries F p D) =>
      Q.map TruncNCSeries.constantCoeffAlg) hR'
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [A0Inv, apply_ite] using hij
  have hAL : A0Inv * L.constPart = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun Q : Matrix _ _ (TruncNCSeries F p D) =>
      Q.map TruncNCSeries.constantCoeffAlg) hL'
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [A0Inv, apply_ite] using hij
  have hrank : (hankelMatrixSeries (LInv (firstFin hm) (lastFin hm)) k l).rank ≤ higmanDim φ :=
    linearPencil_degreeSlice_hankelRank_le L A0Inv hAR hAL LInv hR' (firstFin hm) (lastFin hm) hkl
  rw [hcorner] at hrank
  exact hrank.trans (higmanDim_le_two_mul_size φ)

/-- **Arbitrary `GL_n(F)` Matrix Base-Point Specialization (`ncDivFormula_hankelRank_le_glShift`):**
For ANY `n × n` matrix `C` at which `φ : NCDivFormula F (n * n)` is defined (`EvalInAlg φ (C ∘ symm) v₀`),
evaluating `φ` at the shifted matrix `C * (I - Y)` in `TruncNCSeries F (n * n) D` produces a
power series whose every `(k, l)`-split Hankel matrix (`k + l ≤ D`) has rank at most `2 * φ.size`. -/
theorem ncDivFormula_hankelRank_le_glShift {F : Type*} [Field F] [DecidableEq F]
    {n D : Nat} (φ : NCDivFormula F (n * n)) (C : Fin n → Fin n → F) (v₀ : F)
    (hφ : NCDivFormula.EvalInAlg φ
      (fun idx => let ij := finProdFinEquiv.symm idx; C ij.1 ij.2) v₀) :
    let b : Fin (n * n) → F := fun idx => let ij := finProdFinEquiv.symm idx; C ij.1 ij.2
    let M : Fin (n * n) → Fin (n * n) → F := fun idx₁ idx₂ =>
      let ij₁ := finProdFinEquiv.symm idx₁
      let ij₂ := finProdFinEquiv.symm idx₂
      if ij₁.2 = ij₂.2 then -(C ij₁.1 ij₂.1) else 0
    ∃ S : TruncNCSeries F (n * n) D,
      NCDivFormula.EvalInAlg φ
        (fun i => algebraMap F (TruncNCSeries F (n * n) D) (b i) +
          ∑ j : Fin (n * n), algebraMap F (TruncNCSeries F (n * n) D) (M i j) *
            TruncNCSeries.var j) S ∧
      S.coeff [] = v₀ ∧
      ∀ k l : Nat, k + l ≤ D → (hankelMatrixSeries S k l).rank ≤ 2 * φ.size :=
  ncDivFormula_hankelRank_le_affineShift φ _ v₀ hφ _

/-! ## Section 4: Exact Hankel Rank `n` of `(I_n - Y)⁻¹_{0,0}` -/

/-- Linear pencil `L(Y) = I_n - ∑_{i, j} Y_{i, j} E_{i, j}` in `n * n` matrix indeterminates. -/
def oneSubMatPencil (R : Type*) [Ring R] (n : Nat) : LinearPencil R (n * n) n where
  constPart := 1
  varPart idx :=
    let ij := finProdFinEquiv.symm idx
    Matrix.of fun r c => if r = ij.1 ∧ c = ij.2 then -1 else 0

/-- `linearPencilInvTrunc (oneSubMatPencil F n) 1 D` is the exact two-sided inverse of `I_n - Y`
in `Matrix (Fin n) (Fin n) (TruncNCSeries F (n * n) D)`. -/
theorem oneSubMatPencil_invTrunc_spec (R : Type*) [CommRing R] (n D : Nat) :
    let Y : Matrix (Fin n) (Fin n) (TruncNCSeries R (n * n) D) :=
      Matrix.of fun r c => TruncNCSeries.var (finProdFinEquiv (r, c))
    let YInv := linearPencilInvTrunc (oneSubMatPencil R n) 1 D
    (1 - Y) * YInv = 1 ∧ YInv * (1 - Y) = 1 := by
  intro Y YInv
  have hL : (oneSubMatPencil R n).evalTrunc D = 1 - Y := by
    ext r c
    simp only [LinearPencil.evalTrunc, LinearPencil.evalAlg, oneSubMatPencil, Matrix.of_apply,
      Matrix.sub_apply, Matrix.one_apply, Y]
    have hsum : (∑ i : Fin (n * n),
        algebraMap R (TruncNCSeries R (n * n) D)
          (if r = (finProdFinEquiv.symm i).1 ∧ c = (finProdFinEquiv.symm i).2 then -1 else 0) *
          TruncNCSeries.var i) =
        -(TruncNCSeries.var (finProdFinEquiv (r, c))) := by
      rw [Finset.sum_eq_single (finProdFinEquiv (r, c))]
      · simp
      · intro i _ hi
        have hne : ¬ (r = i.divNat ∧ c = i.modNat) := by
          rintro ⟨h1, h2⟩
          apply hi
          apply finProdFinEquiv.symm.injective
          ext <;> simp [h1, h2]
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum, sub_eq_add_neg]
    congr 1
    split_ifs <;> simp
  rw [← hL]
  exact linearPencilInvTrunc_spec (oneSubMatPencil R n) 1 (mul_one 1) (one_mul 1)

/-- **Exact Hankel Rank of `(I_n - Y)⁻¹_{0,0}` (`matrixInv_hankelRank_eq`):**
For every `[Field F]`, the `(s₀, t₀)` entry of `(I_n - Y)⁻¹` in `TruncNCSeries F (n * n) D` has
Nisan Hankel matrix rank at most `n` at every split `(k, l)` with `k + l ≤ D`, and when
`1 ≤ n`, `1 ≤ k`, `1 ≤ l`, and `k + l ≤ D`, the `(0, 0)` entry attains exact rank `n`. -/
theorem matrixInv_hankelRank_eq {F : Type*} [Field F] {n D : Nat}
    (s₀ t₀ : Fin n) {k l : Nat} (hkl : k + l ≤ D) :
    let YInv := linearPencilInvTrunc (oneSubMatPencil F n) 1 D
    (hankelMatrixSeries (YInv s₀ t₀) k l).rank ≤ n ∧
      (∀ (hn : 1 ≤ n), 1 ≤ k → 1 ≤ l →
        (hankelMatrixSeries (YInv ⟨0, hn⟩ ⟨0, hn⟩) k l).rank = n) := by
  intro YInv
  have hub : (hankelMatrixSeries (YInv s₀ t₀) k l).rank ≤ n :=
    linearPencil_degreeSlice_hankelRank_le (oneSubMatPencil F n) 1 (mul_one 1) (one_mul 1)
      YInv (linearPencilInvTrunc_spec (oneSubMatPencil F n) 1 (mul_one 1) (one_mul 1)).1
      s₀ t₀ hkl
  refine ⟨hub, fun hn _ _ => ?_⟩
  have hle : (hankelMatrixSeries (YInv ⟨0, hn⟩ ⟨0, hn⟩) k l).rank ≤ n :=
    linearPencil_degreeSlice_hankelRank_le (oneSubMatPencil F n) 1 (mul_one 1) (one_mul 1)
      YInv (linearPencilInvTrunc_spec (oneSubMatPencil F n) 1 (mul_one 1) (one_mul 1)).1
      ⟨0, hn⟩ ⟨0, hn⟩ hkl
  apply le_antisymm hle
  -- Construct `n × n` identity submatrix via walk midpoint `(0, m)` and `(m, 0)`!
  let z0 : Fin n := ⟨0, hn⟩
  let uMap : Fin n → (Fin k → Fin (n * n)) := fun m pos =>
    if pos.val + 1 = k then finProdFinEquiv (z0, m) else finProdFinEquiv (z0, z0)
  let vMap : Fin n → (Fin l → Fin (n * n)) := fun m pos =>
    if pos.val = 0 then finProdFinEquiv (m, z0) else finProdFinEquiv (z0, z0)
  have hstep_eq : ∀ (idx : Fin (n * n)) (r c : Fin n),
      linearPencilStepMats (oneSubMatPencil F n) 1 idx r c =
        if r = (finProdFinEquiv.symm idx).1 ∧ c = (finProdFinEquiv.symm idx).2 then 1 else 0 := by
    intro idx r c
    simp [linearPencilStepMats, oneSubMatPencil]
    split_ifs <;> simp
  have hprod_id : ∀ (len : Nat) (r c : Fin n),
      matWordProd (linearPencilStepMats (oneSubMatPencil F n) 1)
        (List.replicate len (finProdFinEquiv (z0, z0))) r c =
        if r = z0 ∧ c = z0 then (1 : F) else if len = 0 ∧ r = c then 1 else 0 := by
    intro len
    induction len with
    | zero =>
      intro r c
      simp [matWordProd, Matrix.one_apply]
      by_cases hrc : r = c <;> by_cases hrz : r = z0 <;> by_cases hcz : c = z0 <;>
        simp_all
    | succ len ih =>
      intro r c
      rw [List.replicate_succ, matWordProd, Matrix.mul_apply]
      simp_rw [hstep_eq, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single z0]
      · by_cases hrz : r = z0
        · simp only [hrz, true_and, ↓reduceIte, one_mul, ih z0 c, Nat.add_eq_zero_iff,
            Nat.succ_ne_self, ↓reduceIte]
          by_cases hcz : c = z0
          · subst hcz; simp
          · simp [hcz, Ne.symm hcz]
        · simp [hrz]
      · intro q _ hq
        have hneq : ¬ (r = z0 ∧ q = z0) := fun h => hq h.2
        simp [hneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsub_id : (hankelMatrixSeries (YInv z0 z0) k l).submatrix uMap vMap = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, hankelMatrixSeries, Matrix.of_apply, Matrix.one_apply]
    have hlen : (tupleToWord (uMap i) ++ tupleToWord (vMap j)).length ≤ D := by
      simp [tupleToWord_length, hkl]
    rw [linearPencilInvTrunc_coeff (oneSubMatPencil F n) 1 hlen, Matrix.mul_one]
    have hu_eq : tupleToWord (uMap i) =
        List.replicate (k - 1) (finProdFinEquiv (z0, z0)) ++ [finProdFinEquiv (z0, i)] := by
      apply List.ext_getElem
      · simp [tupleToWord_length]; omega
      · intro p hp₁ hp₂
        have hp : p < k := by simpa [tupleToWord_length] using hp₁
        simp only [tupleToWord, List.getElem_ofFn, uMap]
        by_cases hpk : p + 1 = k
        · rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
          simp [hpk]
        · have hplt : p < k - 1 := by omega
          rw [List.getElem_append_left (by rw [List.length_replicate]; exact hplt), List.getElem_replicate]
          simp [hpk]
    have hv_eq : tupleToWord (vMap j) =
        [finProdFinEquiv (j, z0)] ++ List.replicate (l - 1) (finProdFinEquiv (z0, z0)) := by
      apply List.ext_getElem
      · simp [tupleToWord_length]; omega
      · intro p hp₁ hp₂
        have hp : p < l := by simpa [tupleToWord_length] using hp₁
        simp only [tupleToWord, List.getElem_ofFn, vMap]
        cases p with
        | zero => simp
        | succ p' => simp [List.getElem_replicate]
    rw [hu_eq, hv_eq, matWordProd_append, matWordProd_append, matWordProd_append]
    simp only [Matrix.mul_assoc]
    have hmid : (matWordProd (linearPencilStepMats (oneSubMatPencil F n) 1)
        [finProdFinEquiv (z0, i)] *
        (matWordProd (linearPencilStepMats (oneSubMatPencil F n) 1) [finProdFinEquiv (j, z0)] *
          matWordProd (linearPencilStepMats (oneSubMatPencil F n) 1)
            (List.replicate (l - 1) (finProdFinEquiv (z0, z0))))) =
        Matrix.of fun r c => if r = z0 ∧ i = j ∧ c = z0 then (1 : F) else 0 := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [matWordProd, Matrix.mul_one, hstep_eq, Equiv.symm_apply_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hrz : r = z0
        · simp only [hrz, true_and, ↓reduceIte, one_mul]
          rw [Matrix.mul_apply]
          simp only [hstep_eq, Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single z0]
          · by_cases hij : i = j
            · simp only [hij, true_and, ↓reduceIte, one_mul, hprod_id (l - 1) z0 c]
              by_cases hcz : c = z0
              · subst hcz; simp
              · simp [hcz, Ne.symm hcz]
            · simp [hij]
          · intro q _ hq
            have hneq : ¬ (i = j ∧ q = z0) := fun h => hq h.2
            simp [hneq]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · simp [hrz]
      · intro q _ hq
        have hneq : ¬ (r = z0 ∧ q = i) := fun h => hq h.2
        simp [hneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hmid, Matrix.mul_apply]
    simp_rw [hprod_id (k - 1) z0, Matrix.of_apply]
    rw [Finset.sum_eq_single z0]
    · simp only [true_and, ↓reduceIte, one_mul]
      by_cases hij : i = j <;> simp [hij]
    · intro q _ hq
      have hq' : z0 ≠ q := hq.symm
      simp [hq, hq']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  calc
    n = (1 : Matrix (Fin n) (Fin n) F).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = ((hankelMatrixSeries (YInv z0 z0) k l).submatrix uMap vMap).rank := by rw [hsub_id]
    _ ≤ (hankelMatrixSeries (YInv z0 z0) k l).rank := rank_submatrix_le _ uMap vMap

/-! ## Section 5: Exponential `NCDivFormula` Lower Bounds & `NCDivFormula ⊊ NCDivCircuit` Separation -/

private lemma evalWord_shift_coeff_zero_of_lt {R : Type*} [CommRing R] {m D : Nat}
    (b : Fin m → R) :
    ∀ (l u : List (Fin m)), l.length < u.length →
      (TruncNCSeries.evalWord
        (fun i => algebraMap R (TruncNCSeries R m D) (b i) + TruncNCSeries.var i) l).coeff u = 0
  | [], u, hlu => by
    have hu_ne : u.isEmpty = false := by
      cases u with
      | nil => simp at hlu
      | cons _ _ => rfl
    simp [TruncNCSeries.evalWord, hu_ne]
  | a :: t, u, hlu => by
    by_cases huD : u.length ≤ D
    · simp only [TruncNCSeries.evalWord]
      rw [TruncNCSeries.coeff_mul_of_le (w := u) _ _ huD]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hc1 : (algebraMap R (TruncNCSeries R m D) (b a) + TruncNCSeries.var a).coeff
          (u.take k.val) =
          (if (u.take k.val).isEmpty then b a else 0) +
            (if (u.take k.val).length ≤ D ∧ u.take k.val = [a] then (1 : R) else 0) := by
        simp
      by_cases hk0 : k.val = 0
      · have hdrop_len : t.length < (u.drop k.val).length := by
          simp only [hk0, List.drop_zero]; simp only [List.length_cons] at hlu; omega
        rw [evalWord_shift_coeff_zero_of_lt b t (u.drop k.val) hdrop_len, mul_zero]
      · by_cases hk1 : k.val = 1
        · have hdrop_len : t.length < (u.drop k.val).length := by
            rw [List.length_drop, hk1]; simp only [List.length_cons] at hlu; omega
          rw [evalWord_shift_coeff_zero_of_lt b t (u.drop k.val) hdrop_len, mul_zero]
        · have htake_len : (u.take k.val).length = k.val := List.length_take_of_le (by omega)
          have hne0 : (u.take k.val).isEmpty = false := by
            cases ht : u.take k.val with
            | nil => simp [ht] at htake_len; omega
            | cons _ _ => rfl
          have hne1 : u.take k.val ≠ [a] := fun h => by
            have := congrArg List.length h
            rw [htake_len] at this
            simp at this
            omega
          rw [hc1]
          simp [hne0, hne1]
    · exact TruncNCSeries.zero_of_gt _ u (by omega)

private lemma evalWord_shift_coeff_eq_len {R : Type*} [CommRing R] {m D : Nat}
    (b : Fin m → R) :
    ∀ (l u : List (Fin m)), l.length ≤ D → u.length = l.length →
      (TruncNCSeries.evalWord
        (fun i => algebraMap R (TruncNCSeries R m D) (b i) + TruncNCSeries.var i) l).coeff u =
        if u = l then 1 else 0
  | [], u, _, hu => by
    cases u with
    | nil => simp [TruncNCSeries.evalWord]
    | cons _ _ => simp at hu
  | a :: t, u, hlD, hu => by
    cases u with
    | nil => simp at hu
    | cons c us =>
      have hus : us.length = t.length := by simpa using hu
      have htD : t.length ≤ D := by simp at hlD; omega
      have huD : (c :: us).length ≤ D := by simpa [hu] using hlD
      simp only [TruncNCSeries.evalWord]
      rw [TruncNCSeries.coeff_mul_of_le (w := c :: us) _ _ huD]
      rw [Finset.sum_eq_single (⟨1, by simp⟩ : Fin ((c :: us).length + 1))]
      · have htake : (c :: us).take 1 = [c] := rfl
        have hdrop : (c :: us).drop 1 = us := rfl
        rw [htake, hdrop, evalWord_shift_coeff_eq_len b t us htD hus]
        have hc1 : ([c] : List (Fin m)).length ≤ D := by
          simp only [List.length_cons] at hlD; simp; omega
        simp only [TruncNCSeries.coeff_add, TruncNCSeries.coeff_algebraMap, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, TruncNCSeries.coeff_var, hc1, true_and, zero_add]
        by_cases hca : c = a
        · subst hca
          by_cases hus_t : us = t
          · subst hus_t; simp
          · simp [hus_t]
        · have hne_l : [c] ≠ [a] := fun h => hca (List.cons.inj h).1
          have hne_u : c :: us ≠ a :: t := fun h => hca (List.cons.inj h).1
          simp [hne_l, hne_u]
      · intro k _ hk
        have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
        by_cases hk0 : k.val = 0
        · have hdrop_lt : t.length < ((c :: us).drop k.val).length := by
            simp only [hk0, List.drop_zero, List.length_cons, hus]; omega
          rw [evalWord_shift_coeff_zero_of_lt b t _ hdrop_lt, mul_zero]
        · have htake_len : ((c :: us).take k.val).length = k.val :=
            List.length_take_of_le (by have := k.isLt; omega)
          have hne0 : ((c :: us).take k.val).isEmpty = false := by
            cases ht : (c :: us).take k.val with
            | nil => simp [ht] at htake_len; omega
            | cons _ _ => rfl
          have hne1 : (c :: us).take k.val ≠ [a] := fun h => by
            have := congrArg List.length h
            rw [htake_len] at this
            simp at this
            omega
          simp [hne0, hne1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma evalNCPolyAlg_eq_sum_support {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {m : Nat} (x : Fin m → S) (P : NCPoly R m) :
    evalNCPolyAlg x P =
      ∑ w ∈ P.coeff.support, algebraMap R S (P.coeff w) *
        (w.toList.map x).prod := by
  have hprod : ∀ l : List (Fin m), FreeMonoid.lift x (FreeMonoid.ofList l) = (l.map x).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [FreeMonoid.lift_eval_of, ih]
  have hsum : P = ∑ w ∈ P.coeff.support, MonoidAlgebra.single w (P.coeff w) :=
    (MonoidAlgebra.sum_coeff_single P).symm
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [evalNCPolyAlg, MonoidAlgebra.lift_single, Algebra.smul_def, ← hprod w.toList,
    FreeMonoid.ofList_toList]

private lemma list_map_prod_eq_evalWord {S : Type*} [Monoid S] {m : Nat} (x : Fin m → S) :
    ∀ l : List (Fin m), (l.map x).prod = TruncNCSeries.evalWord x l
  | [] => rfl
  | a :: t => by simp [TruncNCSeries.evalWord, list_map_prod_eq_evalWord x t]

/-- **Degree-Top Shift Invariance for Nisan Hankel Matrices (`hankelMatrixSeries_evalShift_eq_hankelMatrixPoly`):**
For any `P : NCPoly F m` of degree `≤ d` (`∀ w, d < w.toList.length → P.coeff w = 0`), any scalar
base point `b : Fin m → F`, and any split `(k, l)` with `k + l = d ≤ D`, evaluating `P` on the
shifted tuple `i ↦ b_i + y_i` in `TruncNCSeries F m D` has the exact same `(k, l)` Hankel matrix
as `P` itself. -/
theorem hankelMatrixSeries_evalShift_eq_hankelMatrixPoly {F : Type*} [Field F] {m d D : Nat}
    (P : NCPoly F m) (hP : ∀ w : NCMonomial m, d < w.toList.length → P.coeff w = 0)
    (b : Fin m → F) {k l : Nat} (hkl : k + l = d) (hd : d ≤ D) :
    let x : Fin m → TruncNCSeries F m D := fun i =>
      algebraMap F (TruncNCSeries F m D) (b i) + TruncNCSeries.var i
    hankelMatrixSeries (evalNCPolyAlg x P) k l = hankelMatrixPoly P k l := by
  intro x
  ext u v
  simp only [hankelMatrixSeries, hankelMatrixPoly, Matrix.of_apply]
  rw [evalNCPolyAlg_eq_sum_support x P, truncNCSeries_coeff_finset_sum]
  let target : List (Fin m) := tupleToWord u ++ tupleToWord v
  have htarget_len : target.length = d := by simp [target, tupleToWord_length, hkl]
  have hterm : ∀ w ∈ P.coeff.support,
      (algebraMap F (TruncNCSeries F m D) (P.coeff w) * (w.toList.map x).prod).coeff target =
        if w = FreeMonoid.ofList target then P.coeff (FreeMonoid.ofList target) else 0 := by
    intro w hw
    have hw_deg : w.toList.length ≤ d := by
      by_contra hgt
      exact Finsupp.mem_support_iff.mp hw (hP w (Nat.lt_of_not_ge hgt))
    have hmul : (algebraMap F (TruncNCSeries F m D) (P.coeff w) * (w.toList.map x).prod).coeff target =
        P.coeff w * ((w.toList.map x).prod).coeff target := by
      rw [TruncNCSeries.coeff_mul_of_le (w := target) _ _ (htarget_len ▸ hd)]
      rw [Finset.sum_eq_single (0 : Fin (target.length + 1))]
      · simp
      · intro j _ hj
        have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have hne : (target.take j.val).isEmpty = false := by
          have hlen : 0 < (target.take j.val).length := by
            rw [List.length_take_of_le (by have := j.isLt; omega)]; exact hj0
          cases ht : target.take j.val with
          | nil => simp [ht] at hlen
          | cons _ _ => rfl
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hmul, list_map_prod_eq_evalWord]
    by_cases hw_lt : w.toList.length < d
    · have hw_ne : w ≠ FreeMonoid.ofList target := by
        intro heq
        have := congrArg (fun z : NCMonomial m => z.toList.length) heq
        simp [htarget_len] at this
        omega
      rw [evalWord_shift_coeff_zero_of_lt b w.toList target (htarget_len ▸ hw_lt), mul_zero]
      simp [hw_ne]
    · have hw_eq : w.toList.length = d := by omega
      rw [evalWord_shift_coeff_eq_len b w.toList target (hw_eq ▸ hd) (htarget_len.trans hw_eq.symm)]
      by_cases htl : target = w.toList
      · have hweq : w = FreeMonoid.ofList target := by
          apply FreeMonoid.toList.injective; simpa using htl.symm
        subst hweq
        simp
      · have hwne : w ≠ FreeMonoid.ofList target := fun h => htl (by
          have := congrArg FreeMonoid.toList h; simpa using this.symm)
        simp [htl, hwne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : FreeMonoid.ofList target ∈ P.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList target)]
    · simp [target, FreeMonoid.ofList_append]
    · intro w _ hw; simp [hw]
    · intro hnot; exact absurd hmem hnot
  · have hz : P.coeff (FreeMonoid.ofList target) = 0 := Finsupp.notMem_support_iff.mp hmem
    have hzero_sum :
        (∑ w ∈ P.coeff.support, if w = FreeMonoid.ofList target then P.coeff (FreeMonoid.ofList target) else 0) =
          0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with h
      · exact hz
      · rfl
    rw [hzero_sum]
    exact hz.symm

/-- Universal Hankel rank lower bound for any `NCDivFormula F m` computing a bounded-degree
polynomial `P` around any defined scalar base point `b : Fin m → F`. -/
theorem ncDivFormula_poly_hankelRank_le_of_shift {F : Type*} [Field F] [DecidableEq F]
    {m d D : Nat} (φ : NCDivFormula F m) (P : NCPoly F m)
    (hP : ∀ w : NCMonomial m, d < w.toList.length → P.coeff w = 0)
    (b : Fin m → F) (v₀ : F) (hφ_def : NCDivFormula.EvalInAlg φ b v₀)
    (hagree : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F m D) (b i) + TruncNCSeries.var i)
      (evalNCPolyAlg
        (fun i => algebraMap F (TruncNCSeries F m D) (b i) + TruncNCSeries.var i) P))
    {k l : Nat} (hkl : k + l = d) (hd : d ≤ D) :
    (hankelMatrixPoly P k l).rank ≤ 2 * φ.size := by
  obtain ⟨S, hS_ev, _, hS_rank⟩ :=
    ncDivFormula_hankelRank_le_affineShift (D := D) φ b v₀ hφ_def (fun i j => if i = j then 1 else 0)
  have hx_eq : (fun i => algebraMap F (TruncNCSeries F m D) (b i) +
      ∑ j : Fin m, algebraMap F (TruncNCSeries F m D) (if i = j then (1 : F) else 0) *
        TruncNCSeries.var j) =
      fun i => algebraMap F (TruncNCSeries F m D) (b i) + TruncNCSeries.var i := by
    funext i
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hx_eq] at hS_ev
  have hSeq : S = evalNCPolyAlg
      (fun i => algebraMap F (TruncNCSeries F m D) (b i) + TruncNCSeries.var i) P :=
    NCDivFormula.EvalInAlg.unique hS_ev hagree
  have hr := hS_rank k l (hkl ▸ hd)
  rw [hSeq, hankelMatrixSeries_evalShift_eq_hankelMatrixPoly P hP b hkl hd] at hr
  exact hr

/-! ### Family 1: `2`-Variable Palindrome Polynomial `palPoly` (`2^n` Lower Bound) -/

/-- The `2`-variable degree-`2n` palindrome polynomial
`PAL_{2n} := ∑_{w ∈ {0,1}^n} w · w^R` in `NCPoly R 2`. -/
noncomputable def palPoly (R : Type*) [CommRing R] (n : Nat) : NCPoly R 2 :=
  ∑ u : Fin n → Fin 2,
    MonoidAlgebra.single (FreeMonoid.ofList (tupleToWord u ++ (tupleToWord u).reverse)) 1

private lemma pal_word_inj (n : Nat) :
    Function.Injective (fun u : Fin n → Fin 2 =>
      FreeMonoid.ofList (tupleToWord u ++ (tupleToWord u).reverse)) := by
  intro u₁ u₂ h
  have hlist := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_ofList] at hlist
  have htake := congrArg (List.take n) hlist
  rw [List.take_left' (tupleToWord_length u₁), List.take_left' (tupleToWord_length u₂)] at htake
  have := congrArg (fun w : List (Fin 2) => fun i : Fin n => w.getD i.val 0) htake
  funext i
  have hi := congrFun this i
  simpa [tupleToWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using hi

/-- Every monomial in `palPoly R n` has exact length `2 * n`. -/
theorem palPoly_deg_le {R : Type*} [CommRing R] (n : Nat) (w : NCMonomial 2)
    (hw : 2 * n < w.toList.length) : (palPoly R n).coeff w = 0 := by
  dsimp only [palPoly]
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [coeff_single_apply]
  split_ifs with h
  · exfalso
    have hlen := congrArg (fun m : NCMonomial 2 => m.toList.length) h
    simp only [FreeMonoid.toList_ofList, List.length_append, List.length_reverse,
      tupleToWord_length] at hlen
    omega
  · rfl

/-- Over every field `F`, the `(n, n)` Nisan Hankel matrix of `palPoly F n` has exact rank `2 ^ n`. -/
theorem palPoly_hankelRank_eq {F : Type*} [Field F] (n : Nat) :
    (hankelMatrixPoly (palPoly F n) n n).rank = 2 ^ n := by
  let revTuple : (Fin n → Fin 2) → (Fin n → Fin 2) := fun v i =>
    v ⟨n - 1 - i.val, by omega⟩
  have hrev : ∀ v : Fin n → Fin 2, tupleToWord (revTuple v) = (tupleToWord v).reverse := by
    intro v
    apply List.ext_getElem
    · simp [tupleToWord_length]
    · intro p hp₁ hp₂
      have hp : p < n := by simpa [tupleToWord_length] using hp₁
      simp [tupleToWord, revTuple, List.getElem_reverse]
  have hsub_id : (hankelMatrixPoly (palPoly F n) n n).submatrix id revTuple = 1 := by
    ext u v
    simp only [Matrix.submatrix_apply, id_eq, hankelMatrixPoly, Matrix.of_apply, Matrix.one_apply,
      palPoly, coeff_finset_sum, coeff_single_apply, hrev]
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u]
      · simp [-FreeMonoid.ofList_append]
      · intro w _ hw
        have hne : FreeMonoid.ofList (tupleToWord w ++ (tupleToWord w).reverse) ≠
            FreeMonoid.ofList (tupleToWord u ++ (tupleToWord u).reverse) :=
          fun h => hw (pal_word_inj n h)
        simp [hne, -FreeMonoid.ofList_append]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with h
      · exfalso
        have hlist := congrArg FreeMonoid.toList h
        simp only [FreeMonoid.toList_ofList] at hlist
        have ht := congrArg (List.take n) hlist
        have hd := congrArg (List.drop n) hlist
        rw [List.take_left' (tupleToWord_length w), List.take_left' (tupleToWord_length u)] at ht
        rw [List.drop_left' (tupleToWord_length w), List.drop_left' (tupleToWord_length u)] at hd
        have hwu : w = u := by
          have := congrArg (fun xs : List (Fin 2) => fun i : Fin n => xs.getD i.val 0) ht
          funext i; simpa [tupleToWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using congrFun this i
        have hwv : w = v := by
          have hrev_eq : tupleToWord w = tupleToWord v := by
            have := congrArg List.reverse hd
            simpa using this
          have := congrArg (fun xs : List (Fin 2) => fun i : Fin n => xs.getD i.val 0) hrev_eq
          funext i; simpa [tupleToWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using congrFun this i
        exact huv (hwu.symm.trans hwv)
      · rfl
  have hcard : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
  apply le_antisymm
  · exact (Matrix.rank_le_card_width _).trans (by simp [hcard])
  · calc
      2 ^ n = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) F).rank := by rw [Matrix.rank_one, hcard]
      _ = ((hankelMatrixPoly (palPoly F n) n n).submatrix id revTuple).rank := by rw [hsub_id]
      _ ≤ (hankelMatrixPoly (palPoly F n) n n).rank := rank_submatrix_le _ id revTuple

/-- **Exponential `NCDivFormula` Lower Bound for `palPoly` (`pal_ncDivFormula_exp_lb`):**
Over every field `F`, any `NCDivFormula F 2` (even with unbounded inversion gates) computing
`palPoly F n` around any defined base point `b : Fin 2 → F` has `2 ^ n ≤ 2 * φ.size`. -/
theorem pal_ncDivFormula_exp_lb {F : Type*} [Field F] [DecidableEq F]
    {n D : Nat} (hd : 2 * n ≤ D) (φ : NCDivFormula F 2)
    (b : Fin 2 → F) (v₀ : F) (hdef : NCDivFormula.EvalInAlg φ b v₀)
    (hagree : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
      (evalNCPolyAlg
        (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
        (palPoly F n))) :
    2 ^ n ≤ 2 * φ.size := by
  have hlb := ncDivFormula_poly_hankelRank_le_of_shift φ (palPoly F n) (palPoly_deg_le n)
    b v₀ hdef hagree (k := n) (l := n) (by omega) hd
  rwa [palPoly_hankelRank_eq] at hlb

/-! ### Families 2 & 3: Non-Commutative Permanent & Determinant (`ncPermPoly`, `ncDetPoly`) -/

/-- Row-ordered permutation monomial `x_{0, σ(0)} x_{1, σ(1)} ... x_{n-1, σ(n-1)}` in `NCPoly R (n * n)`. -/
def permMonomial (n : Nat) (σ : Equiv.Perm (Fin n)) : NCMonomial (n * n) :=
  FreeMonoid.ofList ((List.finRange n).map fun i => finProdFinEquiv (i, σ i))

/-- Non-commutative Permanent `∑_{σ ∈ S_n} ∏_{i=0}^{n-1} x_{i, σ(i)}` in `NCPoly R (n * n)`. -/
noncomputable def ncPermPoly (R : Type*) [CommRing R] (n : Nat) : NCPoly R (n * n) :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (permMonomial n σ) 1

/-- Non-commutative Cayley Determinant `∑_{σ ∈ S_n} sgn(σ) ∏_{i=0}^{n-1} x_{i, σ(i)}`
in `NCPoly R (n * n)`. -/
noncomputable def ncDetPoly (R : Type*) [CommRing R] (n : Nat) : NCPoly R (n * n) :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (permMonomial n σ) (Equiv.Perm.sign σ : R)

private lemma permMonomial_injective (n : Nat) : Function.Injective (permMonomial n) := by
  intro σ₁ σ₂ h
  have hlist := congrArg FreeMonoid.toList h
  simp only [permMonomial, FreeMonoid.toList_ofList] at hlist
  ext i
  have hi := congrArg (fun l : List (Fin (n * n)) => l[i.val]?) hlist
  have hlt : i.val < ((List.finRange n).map fun j => finProdFinEquiv (j, σ₁ j)).length := by
    simp
  have hlt2 : i.val < ((List.finRange n).map fun j => finProdFinEquiv (j, σ₂ j)).length := by
    simp
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2, List.getElem_map,
    List.getElem_map, Option.some.injEq] at hi
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hi
  exact congrArg (fun p : Fin n × Fin n => p.2.val) (finProdFinEquiv.injective hi)

/-- Every monomial in `ncPermPoly R n` has length `n`. -/
theorem ncPermPoly_deg_le {R : Type*} [CommRing R] (n : Nat) (w : NCMonomial (n * n))
    (hw : n < w.toList.length) : (ncPermPoly R n).coeff w = 0 := by
  dsimp only [ncPermPoly]
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [coeff_single_apply]
  split_ifs with h
  · exfalso
    have hlen := congrArg (fun m : NCMonomial (n * n) => m.toList.length) h
    simp only [permMonomial, FreeMonoid.toList_ofList, List.length_map,
      List.length_finRange] at hlen
    omega
  · rfl

/-- Every monomial in `ncDetPoly R n` has length `n`. -/
theorem ncDetPoly_deg_le {R : Type*} [CommRing R] (n : Nat) (w : NCMonomial (n * n))
    (hw : n < w.toList.length) : (ncDetPoly R n).coeff w = 0 := by
  dsimp only [ncDetPoly]
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [coeff_single_apply]
  split_ifs with h
  · exfalso
    have hlen := congrArg (fun m : NCMonomial (n * n) => m.toList.length) h
    simp only [permMonomial, FreeMonoid.toList_ofList, List.length_map,
      List.length_finRange] at hlen
    omega
  · rfl

/-- Binomial midpoint lower bound `2 ^ m ≤ Nat.choose (2 * m) m`. -/
theorem two_pow_le_choose_two_mul : ∀ m : Nat, 2 ^ m ≤ Nat.choose (2 * m) m
  | 0 => by simp
  | m + 1 => by
    have ih := two_pow_le_choose_two_mul m
    have hstep : Nat.choose (2 * (m + 1)) (m + 1) =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      exact Nat.choose_succ_succ (2 * m + 1) m
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
      congr 1; omega
    have hpas : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m := by
      cases m with
      | zero => simp
      | succ m' =>
        rw [Nat.choose_succ_succ (2 * (m' + 1)) m']
        exact Nat.le_add_left _ _
    rw [hstep, hsym, Nat.pow_succ]
    omega

private noncomputable def subsetRowWord {n k : Nat} (hkn : k ≤ n)
    (S : { S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }) :
    Fin k → Fin (n * n) :=
  let hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
  let e : Fin k ≃ S.1 := (S.1.equivFinOfCardEq hcard).symm
  fun i => finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, (e i).1)

private noncomputable def subsetCompWord {n k l : Nat} (hkl : k + l = n)
    (T : { T : Finset (Fin n) // T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }) :
    Fin l → Fin (n * n) :=
  let hcardT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  let hcardC : (Finset.univ \ T.1).card = l := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardT]
    omega
  let e : Fin l ≃ ↥(Finset.univ \ T.1) := ((Finset.univ \ T.1).equivFinOfCardEq hcardC).symm
  fun j => finProdFinEquiv (⟨k + j.val, by omega⟩, (e j).1)

private noncomputable def permOfSubset {n k l : Nat} (hkl : k + l = n)
    (S : { S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }) :
    Equiv.Perm (Fin n) :=
  let hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
  let hcardC : (Finset.univ \ S.1).card = l := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    omega
  let e₁ : Fin k ≃ S.1 := (S.1.equivFinOfCardEq hcard).symm
  let e₂ : Fin l ≃ ↥(Finset.univ \ S.1) := ((Finset.univ \ S.1).equivFinOfCardEq hcardC).symm
  let toFun : Fin n → Fin n := fun i =>
    if hi : i.val < k then (e₁ ⟨i.val, hi⟩).1
    else (e₂ ⟨i.val - k, by omega⟩).1
  have hinj : Function.Injective toFun := by
    intro a b hab
    dsimp only [toFun] at hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [ha, hb, ↓reduceDIte] at hab
      have heq := e₁.injective (Subtype.ext hab)
      exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
    · exfalso
      simp only [ha, hb, ↓reduceDIte] at hab
      have ha_mem : (e₁ ⟨a.val, ha⟩).1 ∈ S.1 := (e₁ ⟨a.val, ha⟩).2
      have hb_mem : (e₂ ⟨b.val - k, by omega⟩).1 ∈ Finset.univ \ S.1 := (e₂ ⟨b.val - k, by omega⟩).2
      rw [← hab] at hb_mem
      exact (Finset.mem_sdiff.mp hb_mem).2 ha_mem
    · exfalso
      simp only [ha, hb, ↓reduceDIte] at hab
      have ha_mem : (e₂ ⟨a.val - k, by omega⟩).1 ∈ Finset.univ \ S.1 := (e₂ ⟨a.val - k, by omega⟩).2
      have hb_mem : (e₁ ⟨b.val, hb⟩).1 ∈ S.1 := (e₁ ⟨b.val, hb⟩).2
      rw [hab] at ha_mem
      exact (Finset.mem_sdiff.mp ha_mem).2 hb_mem
    · simp only [ha, hb, ↓reduceDIte] at hab
      have heq := e₂.injective (Subtype.ext hab)
      have hv : a.val - k = b.val - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)

private lemma permOfSubset_monomial {n k l : Nat} (hkl : k + l = n)
    (S : { S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }) :
    FreeMonoid.ofList (tupleToWord (subsetRowWord (by omega : k ≤ n) S) ++
        tupleToWord (subsetCompWord hkl S)) =
      permMonomial n (permOfSubset hkl S) := by
  apply FreeMonoid.toList.injective
  simp only [FreeMonoid.toList_ofList, permMonomial]
  apply List.ext_getElem
  · simp [tupleToWord_length, hkl]
  · intro p hp₁ hp₂
    have hpn : p < n := by simpa [List.length_map, List.length_finRange] using hp₂
    simp only [List.getElem_map, List.getElem_finRange]
    by_cases hpk : p < k
    · rw [List.getElem_append_left (by simp [tupleToWord_length]; exact hpk)]
      simp only [tupleToWord, List.getElem_ofFn, subsetRowWord, permOfSubset, Equiv.ofBijective_apply]
      simp [hpk]
    · rw [List.getElem_append_right (by simp [tupleToWord_length]; omega)]
      simp only [tupleToWord, List.getElem_ofFn, List.length_ofFn, subsetCompWord, permOfSubset,
        Equiv.ofBijective_apply, Fin.val_cast, hpk, ↓reduceDIte]
      congr 1
      ext
      · change k + (p - k) = p
        omega
      · rfl

private lemma subsetWord_eq_permMonomial_imp {n k l : Nat} (hkl : k + l = n)
    {S T : { U : Finset (Fin n) // U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }}
    {σ : Equiv.Perm (Fin n)}
    (h : FreeMonoid.ofList (tupleToWord (subsetRowWord (by omega : k ≤ n) S) ++
        tupleToWord (subsetCompWord hkl T)) = permMonomial n σ) :
    S = T := by
  have hlist := congrArg FreeMonoid.toList h
  simp only [permMonomial, FreeMonoid.toList_ofList] at hlist
  have hS_sub : ∀ x : Fin n, (σ.symm x).val < k → x ∈ S.1 := by
    intro x hx
    let i := σ.symm x
    have hi_lt : i.val < k := hx
    have hi := congrArg (fun xs : List (Fin (n * n)) => xs[i.val]?) hlist
    rw [List.getElem?_append_left (by simp [tupleToWord_length]; exact hi_lt)] at hi
    have hlt_l : i.val < (tupleToWord (subsetRowWord (by omega : k ≤ n) S)).length := by
      simp [tupleToWord_length]; exact hi_lt
    have hlt_r : i.val < ((List.finRange n).map fun j => finProdFinEquiv (j, σ j)).length := by
      simp
    have heq_l : (tupleToWord (subsetRowWord (by omega : k ≤ n) S))[i.val]? =
        some (subsetRowWord (by omega : k ≤ n) S ⟨i.val, hi_lt⟩) := by
      rw [List.getElem?_eq_getElem hlt_l]
      simp [tupleToWord, List.getElem_ofFn]
    have heq_r : ((List.finRange n).map fun j => finProdFinEquiv (j, σ j))[i.val]? =
        some (finProdFinEquiv (i, σ i)) := by
      rw [List.getElem?_eq_getElem hlt_r, List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
    rw [heq_l, heq_r, Option.some.injEq] at hi
    have hsnd := congrArg Prod.snd (finProdFinEquiv.injective hi)
    have hsi : σ i = x := σ.apply_symm_apply x
    have hmem : ((S.1.equivFinOfCardEq (Finset.mem_powersetCard.mp S.2).2).symm ⟨i.val, hi_lt⟩).1 = x := by
      dsimp only [subsetRowWord] at hsnd
      exact hsnd.trans hsi
    rw [← hmem]
    exact ((S.1.equivFinOfCardEq (Finset.mem_powersetCard.mp S.2).2).symm ⟨i.val, hi_lt⟩).2
  have hT_nmem : ∀ x : Fin n, k ≤ (σ.symm x).val → x ∉ T.1 := by
    intro x hx
    let i := σ.symm x
    have hi_ge : k ≤ i.val := hx
    have hi := congrArg (fun xs : List (Fin (n * n)) => xs[i.val]?) hlist
    rw [List.getElem?_append_right (by simp [tupleToWord_length]; exact hi_ge)] at hi
    have hlen_sub : i.val - k < l := by
      have := i.isLt; omega
    have hlt_l : i.val - (tupleToWord (subsetRowWord (by omega : k ≤ n) S)).length <
        (tupleToWord (subsetCompWord hkl T)).length := by
      simp [tupleToWord_length]; exact hlen_sub
    have hlt_r : i.val < ((List.finRange n).map fun j => finProdFinEquiv (j, σ j)).length := by
      simp
    have heq_l : (tupleToWord (subsetCompWord hkl T))[i.val -
          (tupleToWord (subsetRowWord (by omega : k ≤ n) S)).length]? =
        some (subsetCompWord hkl T ⟨i.val - k, hlen_sub⟩) := by
      rw [List.getElem?_eq_getElem hlt_l]
      simp [tupleToWord, List.getElem_ofFn]
    have heq_r : ((List.finRange n).map fun j => finProdFinEquiv (j, σ j))[i.val]? =
        some (finProdFinEquiv (i, σ i)) := by
      rw [List.getElem?_eq_getElem hlt_r, List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
    rw [heq_l, heq_r, Option.some.injEq] at hi
    have hsnd := congrArg Prod.snd (finProdFinEquiv.injective hi)
    have hsi : σ i = x := σ.apply_symm_apply x
    let hcardC : (Finset.univ \ T.1).card = l := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp T.2).2]
      omega
    have hmem : (((Finset.univ \ T.1).equivFinOfCardEq hcardC).symm
        ⟨i.val - k, hlen_sub⟩).1 = x := by
      dsimp only [subsetCompWord] at hsnd
      exact hsnd.trans hsi
    rw [← hmem]
    exact (Finset.mem_sdiff.mp (((Finset.univ \ T.1).equivFinOfCardEq hcardC).symm
      ⟨i.val - k, hlen_sub⟩).2).2
  have hT_sub_S : T.1 ⊆ S.1 := by
    intro x hxT
    by_cases hlt : (σ.symm x).val < k
    · exact hS_sub x hlt
    · exact absurd hxT (hT_nmem x (by omega))
  have hcardS : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
  have hcardT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hT_sub_S (by omega)).symm

/-- Over every field `F`, the `(k, l)` Nisan Hankel matrix of `ncPermPoly F n` (`k + l = n`)
has rank at least `Nat.choose n k`. -/
theorem ncPermPoly_hankelRank_ge {F : Type*} [Field F] {n k l : Nat} (hkl : k + l = n) :
    Nat.choose n k ≤ (hankelMatrixPoly (ncPermPoly F n) k l).rank := by
  let α := { S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }
  have hsub_id : (hankelMatrixPoly (ncPermPoly F n) k l).submatrix
      (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl) = (1 : Matrix α α F) := by
    ext S T
    simp only [Matrix.submatrix_apply, hankelMatrixPoly, Matrix.of_apply, Matrix.one_apply,
      ncPermPoly, coeff_finset_sum, coeff_single_apply]
    by_cases hST : S = T
    · subst hST
      rw [Finset.sum_eq_single (permOfSubset hkl S)]
      · simp [permOfSubset_monomial, -FreeMonoid.ofList_append]
      · intro σ _ hσ
        have hne : permMonomial n σ ≠
            FreeMonoid.ofList (tupleToWord (subsetRowWord (by omega : k ≤ n) S) ++
              tupleToWord (subsetCompWord hkl S)) := by
          rw [permOfSubset_monomial]
          exact fun h => hσ (permMonomial_injective n h)
        simp [hne, -FreeMonoid.ofList_append]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hST, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h
      · exact absurd (subsetWord_eq_permMonomial_imp hkl h.symm) hST
      · rfl
  have hcard : Fintype.card α = Nat.choose n k := by
    simp [α]
  calc
    Nat.choose n k = (1 : Matrix α α F).rank := by rw [Matrix.rank_one, hcard]
    _ = ((hankelMatrixPoly (ncPermPoly F n) k l).submatrix
          (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl)).rank := by rw [hsub_id]
    _ ≤ (hankelMatrixPoly (ncPermPoly F n) k l).rank :=
        rank_submatrix_le _ (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl)

/-- Over every field `F`, the `(k, l)` Nisan Hankel matrix of `ncDetPoly F n` (`k + l = n`)
has rank at least `Nat.choose n k`. -/
theorem ncDetPoly_hankelRank_ge {F : Type*} [Field F] {n k l : Nat} (hkl : k + l = n) :
    Nat.choose n k ≤ (hankelMatrixPoly (ncDetPoly F n) k l).rank := by
  let α := { S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }
  let diagSign : α → F := fun S => (Equiv.Perm.sign (permOfSubset hkl S) : F)
  have hdiag_ne : ∀ S : α, diagSign S ≠ 0 := fun S => by
    dsimp only [diagSign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (permOfSubset hkl S)) with h | h <;> simp [h]
  have hsub_diag : (hankelMatrixPoly (ncDetPoly F n) k l).submatrix
      (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl) = Matrix.diagonal diagSign := by
    ext S T
    simp only [Matrix.submatrix_apply, hankelMatrixPoly, Matrix.of_apply, Matrix.diagonal_apply,
      ncDetPoly, coeff_finset_sum, coeff_single_apply, diagSign]
    by_cases hST : S = T
    · subst hST
      rw [Finset.sum_eq_single (permOfSubset hkl S)]
      · simp [permOfSubset_monomial, -FreeMonoid.ofList_append]
      · intro σ _ hσ
        have hne : permMonomial n σ ≠
            FreeMonoid.ofList (tupleToWord (subsetRowWord (by omega : k ≤ n) S) ++
              tupleToWord (subsetCompWord hkl S)) := by
          rw [permOfSubset_monomial]
          exact fun h => hσ (permMonomial_injective n h)
        simp [hne, -FreeMonoid.ofList_append]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hST, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h
      · exact absurd (subsetWord_eq_permMonomial_imp hkl h.symm) hST
      · rfl
  have hcard : Fintype.card α = Nat.choose n k := by
    simp [α]
  calc
    Nat.choose n k = (Matrix.diagonal diagSign).rank := by
        rw [rank_diagonal_of_ne_zero diagSign hdiag_ne, hcard]
    _ = ((hankelMatrixPoly (ncDetPoly F n) k l).submatrix
          (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl)).rank := by rw [hsub_diag]
    _ ≤ (hankelMatrixPoly (ncDetPoly F n) k l).rank :=
        rank_submatrix_le _ (subsetRowWord (by omega : k ≤ n)) (subsetCompWord hkl)

/-- **Exponential `NCDivFormula` Lower Bound for `ncPermPoly` (`ncPerm_ncDivFormula_exp_lb`):**
Over every field `F`, any `NCDivFormula F ((2 * m) * (2 * m))` (with unbounded inversion gates)
computing `ncPermPoly F (2 * m)` around any defined base point `b` has `2 ^ m ≤ 2 * φ.size`. -/
theorem ncPerm_ncDivFormula_exp_lb {F : Type*} [Field F] [DecidableEq F]
    {m D : Nat} (hd : 2 * m ≤ D) (φ : NCDivFormula F ((2 * m) * (2 * m)))
    (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F) (hdef : NCDivFormula.EvalInAlg φ b v₀)
    (hagree : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) + TruncNCSeries.var i)
      (evalNCPolyAlg
        (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) + TruncNCSeries.var i)
        (ncPermPoly F (2 * m)))) :
    2 ^ m ≤ 2 * φ.size := by
  have hlb := ncDivFormula_poly_hankelRank_le_of_shift φ (ncPermPoly F (2 * m))
    (ncPermPoly_deg_le (2 * m)) b v₀ hdef hagree (k := m) (l := m) (by omega) hd
  exact (two_pow_le_choose_two_mul m).trans ((ncPermPoly_hankelRank_ge (by omega)).trans hlb)

/-- **Exponential `NCDivFormula` Lower Bound for `ncDetPoly` (`ncDet_ncDivFormula_exp_lb`):**
Over every field `F`, any `NCDivFormula F ((2 * m) * (2 * m))` (with unbounded inversion gates)
computing `ncDetPoly F (2 * m)` around any defined base point `b` has `2 ^ m ≤ 2 * φ.size`. -/
theorem ncDet_ncDivFormula_exp_lb {F : Type*} [Field F] [DecidableEq F]
    {m D : Nat} (hd : 2 * m ≤ D) (φ : NCDivFormula F ((2 * m) * (2 * m)))
    (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F) (hdef : NCDivFormula.EvalInAlg φ b v₀)
    (hagree : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) + TruncNCSeries.var i)
      (evalNCPolyAlg
        (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) + TruncNCSeries.var i)
        (ncDetPoly F (2 * m)))) :
    2 ^ m ≤ 2 * φ.size := by
  have hlb := ncDivFormula_poly_hankelRank_le_of_shift φ (ncDetPoly F (2 * m))
    (ncDetPoly_deg_le (2 * m)) b v₀ hdef hagree (k := m) (l := m) (by omega) hd
  exact (two_pow_le_choose_two_mul m).trans ((ncDetPoly_hankelRank_ge (by omega)).trans hlb)

/-! ### Family 4: Recursive Palindrome `P_n` & Unconditional `NCDivFormula ⊊ NCDivCircuit` Separation -/

/-- Auxiliary recursive palindrome polynomial `P_k` inside `NCPoly R (2 * N)`:
`P_0 = 1`, `P_{k+1} = x_{2k} P_k x_{2k} + x_{2k+1} P_k x_{2k+1}`. -/
noncomputable def recPalPolyAt (R : Type*) [CommRing R] (N : Nat) : Nat → NCPoly R (2 * N)
  | 0 => 1
  | k + 1 =>
    if h : k < N then
      let x0 : NCPoly R (2 * N) := ncX ⟨2 * k, by omega⟩
      let x1 : NCPoly R (2 * N) := ncX ⟨2 * k + 1, by omega⟩
      x0 * recPalPolyAt R N k * x0 + x1 * recPalPolyAt R N k * x1
    else 0

/-- The `n`-layer recursive palindrome polynomial `P_n` in `2 * n` non-commuting variables. -/
noncomputable def recPalPoly (R : Type*) [CommRing R] (n : Nat) : NCPoly R (2 * n) :=
  recPalPolyAt R n n

private lemma ncPoly_mul_coeff_eq_zero_of_length_ne {R : Type*} [CommRing R] {m d₁ d₂ : Nat}
    (P Q : NCPoly R m)
    (hP : ∀ w : NCMonomial m, w.toList.length ≠ d₁ → P.coeff w = 0)
    (hQ : ∀ w : NCMonomial m, w.toList.length ≠ d₂ → Q.coeff w = 0)
    (w : NCMonomial m) (hw : w.toList.length ≠ d₁ + d₂) :
    (P * Q).coeff w = 0 := by
  rw [MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
  dsimp only
  split_ifs with hm
  · have hlen : m₁.toList.length + m₂.toList.length = w.toList.length := by
      rw [← hm, FreeMonoid.toList_mul, List.length_append]
    by_cases h1 : m₁.toList.length = d₁
    · have h2 : m₂.toList.length ≠ d₂ := by omega
      rw [hQ m₂ h2, mul_zero]
    · rw [hP m₁ h1, zero_mul]
  · rfl

private lemma ncX_coeff_eq_zero_of_length_ne {R : Type*} [CommRing R] {m : Nat} (a : Fin m)
    (w : NCMonomial m) (hw : w.toList.length ≠ 1) : (ncX (R := R) a).coeff w = 0 := by
  rw [ncX, coeff_single_apply]
  split_ifs with h
  · exfalso; subst h; simp at hw
  · rfl

/-- Every monomial in `recPalPolyAt R N k` (`k ≤ N`) has exact length `2 * k`. -/
theorem recPalPolyAt_deg_le {R : Type*} [CommRing R] (N : Nat) :
    ∀ (k : Nat) (w : NCMonomial (2 * N)), w.toList.length ≠ 2 * k →
      (recPalPolyAt R N k).coeff w = 0
  | 0, w, hw => by
    rw [recPalPolyAt, MonoidAlgebra.one_def, coeff_single_apply]
    split_ifs with h
    · exfalso; subst h; simp at hw
    · rfl
  | k + 1, w, hw => by
    dsimp only [recPalPolyAt]
    split_ifs with h
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hbranch : ∀ (a : Fin (2 * N)),
          (ncX a * recPalPolyAt R N k * ncX a).coeff w = 0 := fun a =>
        ncPoly_mul_coeff_eq_zero_of_length_ne (ncX a * recPalPolyAt R N k) (ncX a)
          (fun u hu => ncPoly_mul_coeff_eq_zero_of_length_ne (ncX a) (recPalPolyAt R N k)
            (ncX_coeff_eq_zero_of_length_ne a) (recPalPolyAt_deg_le N k) u hu)
          (ncX_coeff_eq_zero_of_length_ne a) w (by omega)
      rw [hbranch ⟨2 * k, by omega⟩, hbranch ⟨2 * k + 1, by omega⟩, add_zero]
    · simp

/-- Coordinate of bit `b` at recursive palindrome depth `k < N`. -/
def recPalBitIdx (N k : Nat) (hk : k < N) (b : Fin 2) : Fin (2 * N) :=
  ⟨2 * k + b.val, by omega⟩

private lemma recPalBitIdx_inj {N k₁ k₂ : Nat} (hk₁ : k₁ < N) (hk₂ : k₂ < N)
    {b₁ b₂ : Fin 2} (h : recPalBitIdx N k₁ hk₁ b₁ = recPalBitIdx N k₂ hk₂ b₂) :
    k₁ = k₂ ∧ b₁ = b₂ := by
  have hv : 2 * k₁ + b₁.val = 2 * k₂ + b₂.val := congrArg Fin.val h
  have hb₁ := b₁.isLt
  have hb₂ := b₂.isLt
  exact ⟨by omega, Fin.ext (by omega)⟩

/-- Left half-word of length `k ≤ N` generated by choosing bit `c i` at layer `i < k`,
listed outer-to-inner (`i = k-1, ..., 0`). -/
def recPalLeftWord (N : Nat) : (k : Nat) → k ≤ N → (Fin N → Fin 2) → List (Fin (2 * N))
  | 0, _, _ => []
  | k + 1, hk, c =>
    recPalBitIdx N k (by omega) (c ⟨k, hk⟩) :: recPalLeftWord N k (by omega) c

private lemma recPalLeftWord_length (N : Nat) :
    ∀ (k : Nat) (hk : k ≤ N) (c : Fin N → Fin 2), (recPalLeftWord N k hk c).length = k
  | 0, _, _ => rfl
  | k + 1, hk, c => by
    simp [recPalLeftWord, recPalLeftWord_length N k (by omega) c]

private lemma ncX_mul_poly_mul_ncX_coeff_cons_snoc {R : Type*} [CommRing R] {m : Nat}
    (a b a' b' : Fin m) (P : NCPoly R m) (l : List (Fin m)) :
    (ncX a * P * ncX b).coeff (FreeMonoid.ofList (a' :: (l ++ [b']))) =
      if a = a' ∧ b = b' then P.coeff (FreeMonoid.ofList l) else 0 := by
  have hPsum : P = ∑ u ∈ P.coeff.support, MonoidAlgebra.single u (P.coeff u) :=
    (MonoidAlgebra.sum_coeff_single P).symm
  have hprod : ncX a * P * ncX b =
      ∑ u ∈ P.coeff.support, MonoidAlgebra.single (FreeMonoid.of a * u * FreeMonoid.of b) (P.coeff u) := by
    conv_lhs => rw [hPsum]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ncX, ncX, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [hprod, coeff_finset_sum]
  simp_rw [coeff_single_apply]
  have heq_iff : ∀ u : NCMonomial m,
      FreeMonoid.of a * u * FreeMonoid.of b = FreeMonoid.ofList (a' :: (l ++ [b'])) ↔
        a = a' ∧ b = b' ∧ u = FreeMonoid.ofList l := by
    intro u
    constructor
    · intro h
      have hlist := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
        List.cons_append] at hlist
      obtain ⟨rfl, htail⟩ := List.cons.inj hlist
      have hrev := congrArg List.reverse htail
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
      obtain ⟨rfl, hu_rev⟩ := List.cons.inj hrev
      have hul : u = FreeMonoid.ofList l :=
        FreeMonoid.toList.injective (by simpa using congrArg List.reverse hu_rev)
      exact ⟨rfl, rfl, hul⟩
    · rintro ⟨rfl, rfl, rfl⟩
      apply FreeMonoid.toList.injective
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList]
      rfl
  by_cases hab : a = a' ∧ b = b'
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hmem : FreeMonoid.ofList l ∈ P.coeff.support
    · rw [Finset.sum_eq_single (FreeMonoid.ofList l)]
      · have hself : FreeMonoid.of a * FreeMonoid.ofList l * FreeMonoid.of b =
            FreeMonoid.ofList (a :: (l ++ [b])) := (heq_iff _).mpr ⟨rfl, rfl, rfl⟩
        simp only [hself, ↓reduceIte]
      · intro u _ hu
        have hne : FreeMonoid.of a * u * FreeMonoid.of b ≠ FreeMonoid.ofList (a :: (l ++ [b])) :=
          fun h => hu ((heq_iff u).mp h).2.2
        simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd hmem hnot
    · have hz : P.coeff (FreeMonoid.ofList l) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hz]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with h
      · obtain ⟨_, _, rfl⟩ := (heq_iff u).mp h
        exact hz
      · rfl
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h
    · exact absurd ⟨((heq_iff u).mp h).1, ((heq_iff u).mp h).2.1⟩ hab
    · rfl

private lemma recPalPolyAt_hankel_coeff {F : Type*} [Field F] (N : Nat) :
    ∀ (k : Nat) (hk : k ≤ N) (c c' : Fin N → Fin 2),
      (recPalPolyAt F N k).coeff
          (FreeMonoid.ofList (recPalLeftWord N k hk c ++ (recPalLeftWord N k hk c').reverse)) =
        if ∀ i : Fin k, c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        then 1 else 0
  | 0, hk, c, c' => by
    simp [recPalPolyAt, recPalLeftWord, MonoidAlgebra.one_def]
  | k + 1, hk, c, c' => by
    have hkN : k < N := by omega
    have hsplit : recPalLeftWord N (k + 1) hk c ++ (recPalLeftWord N (k + 1) hk c').reverse =
        recPalBitIdx N k hkN (c ⟨k, hk⟩) ::
          ((recPalLeftWord N k (Nat.le_of_lt hkN) c ++
              (recPalLeftWord N k (Nat.le_of_lt hkN) c').reverse) ++
            [recPalBitIdx N k hkN (c' ⟨k, hk⟩)]) := by
      simp [recPalLeftWord, List.append_assoc]
    dsimp only [recPalPolyAt]
    simp only [hkN, ↓reduceDIte, MonoidAlgebra.coeff_add, Finsupp.add_apply, hsplit]
    have hx0 : (⟨2 * k, by omega⟩ : Fin (2 * N)) = recPalBitIdx N k hkN 0 := rfl
    have hx1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * N)) = recPalBitIdx N k hkN 1 := rfl
    rw [hx0, hx1, ncX_mul_poly_mul_ncX_coeff_cons_snoc, ncX_mul_poly_mul_ncX_coeff_cons_snoc]
    have ih := recPalPolyAt_hankel_coeff (F := F) N k (Nat.le_of_lt hkN) c c'
    have hck : (c ⟨k, hk⟩ = 0 ∧ c' ⟨k, hk⟩ = 0) ∨ (c ⟨k, hk⟩ = 1 ∧ c' ⟨k, hk⟩ = 1) ↔
        c ⟨k, hk⟩ = c' ⟨k, hk⟩ := by
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
        intro x
        match x with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      rcases hfin2 (c ⟨k, hk⟩) with h1 | h1 <;>
        rcases hfin2 (c' ⟨k, hk⟩) with h2 | h2 <;>
        simp [h1, h2]
    have hbit0 : recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
        recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c' ⟨k, hk⟩) ↔
        c ⟨k, hk⟩ = 0 ∧ c' ⟨k, hk⟩ = 0 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(recPalBitIdx_inj hkN hkN h1).2.symm, (recPalBitIdx_inj hkN hkN h2).2.symm⟩
      · rintro ⟨h1, h2⟩
        simp [h1, h2]
    have hbit1 : recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
        recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c' ⟨k, hk⟩) ↔
        c ⟨k, hk⟩ = 1 ∧ c' ⟨k, hk⟩ = 1 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(recPalBitIdx_inj hkN hkN h1).2.symm, (recPalBitIdx_inj hkN hkN h2).2.symm⟩
      · rintro ⟨h1, h2⟩
        simp [h1, h2]
    by_cases htop : c ⟨k, hk⟩ = c' ⟨k, hk⟩
    · have hbranch := hck.mpr htop
      have hall_iff : (∀ i : Fin (k + 1),
            c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ↔
          (∀ i : Fin k,
            c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩ =
              c' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩) := by
        constructor
        · intro hall i; exact hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        · intro hall i
          by_cases hik : i.val < k
          · exact hall ⟨i.val, hik⟩
          · have heq : i.val = k := by have := i.isLt; omega
            simpa [heq] using htop
      rcases hbranch with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
      · have h0' : recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
            recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c' ⟨k, hk⟩) := hbit0.mpr ⟨h0a, h0b⟩
        have h1' : ¬ (recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
            recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c' ⟨k, hk⟩)) := by
          rw [hbit1]; simp [h0a]
        simp only [eq_true h0', eq_false h1', ↓reduceIte, add_zero, ih]
        by_cases hp : ∀ i : Fin k,
            c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩ =
              c' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩
        · have hp' := hall_iff.mpr hp; simp [hp, hp']
        · have hp' : ¬ ∀ i : Fin (k + 1),
              c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
            fun h => hp (hall_iff.mp h)
          simp [hp, hp']
      · have h1' : recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
            recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c' ⟨k, hk⟩) := hbit1.mpr ⟨h1a, h1b⟩
        have h0' : ¬ (recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
            recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c' ⟨k, hk⟩)) := by
          rw [hbit0]; simp [h1a]
        simp only [eq_true h1', eq_false h0', ↓reduceIte, zero_add, ih]
        by_cases hp : ∀ i : Fin k,
            c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩ =
              c' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkN)⟩
        · have hp' := hall_iff.mpr hp; simp [hp, hp']
        · have hp' : ¬ ∀ i : Fin (k + 1),
              c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
            fun h => hp (hall_iff.mp h)
          simp [hp, hp']
    · have hnot := mt hck.mp htop
      have h0' : ¬ (recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
          recPalBitIdx N k hkN 0 = recPalBitIdx N k hkN (c' ⟨k, hk⟩)) := by
        rw [hbit0]; intro h; exact hnot (Or.inl h)
      have h1' : ¬ (recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c ⟨k, hk⟩) ∧
          recPalBitIdx N k hkN 1 = recPalBitIdx N k hkN (c' ⟨k, hk⟩)) := by
        rw [hbit1]; intro h; exact hnot (Or.inr h)
      have hnot_all : ¬ ∀ i : Fin (k + 1),
          c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
        fun h => htop (h ⟨k, Nat.lt_succ_self k⟩)
      simp only [eq_false h0', eq_false h1', eq_false hnot_all, ↓reduceIte, add_zero]

/-- Over every field `F`, the `(n, n)` Nisan Hankel matrix of `recPalPoly F n` has rank at
least `2 ^ n`. -/
theorem recPalPoly_hankelRank_ge {F : Type*} [Field F] (n : Nat) :
    2 ^ n ≤ (hankelMatrixPoly (recPalPoly F n) n n).rank := by
  let uMap : (Fin n → Fin 2) → (Fin n → Fin (2 * n)) := fun c i =>
    (recPalLeftWord n n le_rfl c)[i.val]'(by rw [recPalLeftWord_length]; exact i.isLt)
  let vMap : (Fin n → Fin 2) → (Fin n → Fin (2 * n)) := fun c i =>
    (recPalLeftWord n n le_rfl c).reverse[i.val]'(by
      rw [List.length_reverse, recPalLeftWord_length]; exact i.isLt)
  have hu_eq : ∀ c : Fin n → Fin 2, tupleToWord (uMap c) = recPalLeftWord n n le_rfl c := by
    intro c
    apply List.ext_getElem
    · simp [tupleToWord_length, recPalLeftWord_length]
    · intro p hp₁ hp₂
      simp [tupleToWord, List.getElem_ofFn, uMap]
  have hv_eq : ∀ c : Fin n → Fin 2, tupleToWord (vMap c) = (recPalLeftWord n n le_rfl c).reverse := by
    intro c
    apply List.ext_getElem
    · simp [tupleToWord_length, recPalLeftWord_length]
    · intro p hp₁ hp₂
      simp [tupleToWord, List.getElem_ofFn, vMap]
  have hsub_id : (hankelMatrixPoly (recPalPoly F n) n n).submatrix uMap vMap =
      (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) F) := by
    ext c c'
    simp only [Matrix.submatrix_apply, hankelMatrixPoly, Matrix.of_apply, Matrix.one_apply,
      recPalPoly, hu_eq, hv_eq, recPalPolyAt_hankel_coeff]
    have hiff : (∀ i : Fin n, c ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩ =
        c' ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩) ↔ c = c' := by
      constructor
      · intro h; funext i; exact h i
      · intro h; subst h; intro _; rfl
    by_cases hcc : c = c'
    · simp [hcc]
    · simp [mt hiff.mp hcc, hcc]
  have hcard : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
  calc
    2 ^ n = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) F).rank := by
        rw [Matrix.rank_one, hcard]
    _ = ((hankelMatrixPoly (recPalPoly F n) n n).submatrix uMap vMap).rank := by rw [hsub_id]
    _ ≤ (hankelMatrixPoly (recPalPoly F n) n n).rank := rank_submatrix_le _ uMap vMap

/-- Inductive gate-list builder for the division-free linear-size circuit computing
`recPalPolyAt R N k` (`7 * k + 1` gates total). -/
def recPalCircuitAux (R : Type*) [One R] (N : Nat) : Nat → List (NCDivGate R (2 * N)) × Nat
  | 0 => ([.const 1], 0)
  | k + 1 =>
    if h : k < N then
      let (gs, w) := recPalCircuitAux R N k
      let u := gs.length
      let x0 : Fin (2 * N) := ⟨2 * k, by omega⟩
      let x1 : Fin (2 * N) := ⟨2 * k + 1, by omega⟩
      (gs ++ [.var x0, .mul u w, .mul (u + 1) u, .var x1,
        .mul (u + 3) w, .mul (u + 4) (u + 3), .add (u + 2) (u + 5)], u + 6)
    else
      ([.const 1], 0)

/-- Division-free `O(n)`-gate `NCDivCircuit` (`7 * n + 1` gates, `isDivFree = true`) computing
`recPalPoly R n` over any commutative ring `R`. -/
def recPalCircuit (R : Type*) [One R] (n : Nat) : NCDivCircuit R (2 * n) :=
  let (gs, out) := recPalCircuitAux R n n
  ⟨gs, out⟩

private lemma recPalCircuitAux_spec {R : Type*} [CommRing R] (N : Nat) :
    ∀ k : Nat, k ≤ N →
      (recPalCircuitAux R N k).1.length = 7 * k + 1 ∧
      (recPalCircuitAux R N k).2 = 7 * k ∧
      gatesValidFrom 0 (recPalCircuitAux R N k).1 = true ∧
      (recPalCircuitAux R N k).1.all NCDivGate.isDivFree = true ∧
      ∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin (2 * N) → S),
        ∃ vals : List S,
          EvalWiresFromInAlg x [] (recPalCircuitAux R N k).1 vals ∧
          vals.getD (recPalCircuitAux R N k).2 0 = evalNCPolyAlg x (recPalPolyAt R N k)
  | 0, _ => by
    refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · simp [recPalCircuitAux, gatesValidFrom, NCDivGate.valid]
    · intro S _ _ x
      refine ⟨[1], EvalWiresFromInAlg.cons (g := .const 1) (by simp [NCDivGate.EvalStep])
        (EvalWiresFromInAlg.nil _), ?_⟩
      simp [recPalCircuitAux, recPalPolyAt]
  | k + 1, hkN => by
    have hklt : k < N := by omega
    obtain ⟨hlen, hout, hval, hdiv, hev⟩ :=
      recPalCircuitAux_spec (R := R) N k (Nat.le_of_lt hklt)
    set gs := (recPalCircuitAux R N k).1
    set w := (recPalCircuitAux R N k).2
    set u := gs.length
    let x0 : Fin (2 * N) := ⟨2 * k, by omega⟩
    let x1 : Fin (2 * N) := ⟨2 * k + 1, by omega⟩
    let step7 : List (NCDivGate R (2 * N)) :=
      [.var x0, .mul u w, .mul (u + 1) u, .var x1, .mul (u + 3) w, .mul (u + 4) (u + 3),
        .add (u + 2) (u + 5)]
    have haux_eq : recPalCircuitAux R N (k + 1) = (gs ++ step7, u + 6) := by
      simp only [recPalCircuitAux, hklt, ↓reduceDIte]
      rfl
    rw [haux_eq]
    have hlen' : (gs ++ step7).length = 7 * (k + 1) + 1 := by
      simp [step7, hlen]; omega
    have hout' : u + 6 = 7 * (k + 1) := by omega
    have hwu : w < u := by omega
    have hval' : gatesValidFrom 0 (gs ++ step7) = true := by
      rw [gatesValidFrom_append]
      simp [hval, step7, gatesValidFrom, NCDivGate.valid, u]
      omega
    have hdiv' : (gs ++ step7).all NCDivGate.isDivFree = true := by
      simp [hdiv, step7, NCDivGate.isDivFree]
    refine ⟨hlen', hout', hval', hdiv', fun {S} _ _ x => ?_⟩
    obtain ⟨vals, hvals, hvw⟩ := hev x
    have hvlen : vals.length = u := by simpa [u] using hvals.length
    let a0 : S := x x0
    let a1 : S := a0 * vals.getD w 0
    let a2 : S := a1 * a0
    let a3 : S := x x1
    let a4 : S := a3 * vals.getD w 0
    let a5 : S := a4 * a3
    let a6 : S := a2 + a5
    have hget_prefix : ∀ {l : List S} {idx : Nat}, idx < vals.length →
        (vals ++ l).getD idx 0 = vals.getD idx 0 := by
      intro l idx hidx
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    have hget_suffix : ∀ (l₁ l₂ : List S), (vals ++ l₁ ++ l₂).getD (u + l₁.length) 0 =
        l₂.headD 0 := by
      intro l₁ l₂
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hvlen]; omega), hvlen, Nat.add_sub_cancel_left]
      cases l₂ with
      | nil =>
        rw [List.getElem?_eq_none (by simp)]
        rfl
      | cons z zs =>
        have hlen_l : l₁.length < (l₁ ++ z :: zs).length := by simp
        rw [List.getElem?_eq_getElem hlen_l]
        simp
    have hstep7 : EvalWiresFromInAlg x vals step7
        (vals ++ [a0, a1, a2, a3, a4, a5, a6]) := by
      refine EvalWiresFromInAlg.cons (g := .var x0) (v := a0) rfl ?_
      refine EvalWiresFromInAlg.cons (g := .mul u w) (v := a1) ?_ ?_
      · dsimp only [NCDivGate.EvalStep, a1]
        have hg1 : (vals ++ [a0]).getD u 0 = a0 := by
          simpa using hget_suffix [] [a0]
        have hg2 : (vals ++ [a0]).getD w 0 = vals.getD w 0 := hget_prefix (by omega)
        rw [hg1, hg2]
      refine EvalWiresFromInAlg.cons (g := .mul (u + 1) u) (v := a2) ?_ ?_
      · dsimp only [NCDivGate.EvalStep, a2]
        have hg1 : (vals ++ [a0, a1]).getD (u + 1) 0 = a1 := by
          simpa using hget_suffix [a0] [a1]
        have hg2 : (vals ++ [a0, a1]).getD u 0 = a0 := by
          simpa using hget_suffix [] [a0, a1]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hg1 hg2 ⊢
        rw [hg1, hg2]
      refine EvalWiresFromInAlg.cons (g := .var x1) (v := a3) rfl ?_
      refine EvalWiresFromInAlg.cons (g := .mul (u + 3) w) (v := a4) ?_ ?_
      · dsimp only [NCDivGate.EvalStep, a4]
        have hg1 : (vals ++ [a0, a1, a2, a3]).getD (u + 3) 0 = a3 := by
          simpa using hget_suffix [a0, a1, a2] [a3]
        have hg2 : (vals ++ [a0, a1, a2, a3]).getD w 0 = vals.getD w 0 :=
          hget_prefix (by omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hg1 hg2 ⊢
        rw [hg1, hg2]
      refine EvalWiresFromInAlg.cons (g := .mul (u + 4) (u + 3)) (v := a5) ?_ ?_
      · dsimp only [NCDivGate.EvalStep, a5]
        have hg1 : (vals ++ [a0, a1, a2, a3, a4]).getD (u + 4) 0 = a4 := by
          simpa using hget_suffix [a0, a1, a2, a3] [a4]
        have hg2 : (vals ++ [a0, a1, a2, a3, a4]).getD (u + 3) 0 = a3 := by
          simpa using hget_suffix [a0, a1, a2] [a3, a4]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hg1 hg2 ⊢
        rw [hg1, hg2]
      refine EvalWiresFromInAlg.cons (g := .add (u + 2) (u + 5)) (v := a6) ?_
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            EvalWiresFromInAlg.nil (x := x) (vals ++ [a0, a1, a2, a3, a4, a5, a6]))
      · dsimp only [NCDivGate.EvalStep, a6]
        have hg1 : (vals ++ [a0, a1, a2, a3, a4, a5]).getD (u + 2) 0 = a2 := by
          simpa using hget_suffix [a0, a1] [a2, a3, a4, a5]
        have hg2 : (vals ++ [a0, a1, a2, a3, a4, a5]).getD (u + 5) 0 = a5 := by
          simpa using hget_suffix [a0, a1, a2, a3, a4] [a5]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hg1 hg2 ⊢
        rw [hg1, hg2]
    refine ⟨vals ++ [a0, a1, a2, a3, a4, a5, a6], hvals.append hstep7, ?_⟩
    have hout_val : (vals ++ [a0, a1, a2, a3, a4, a5, a6]).getD (u + 6) 0 = a6 := by
      simpa using hget_suffix [a0, a1, a2, a3, a4, a5] [a6]
    rw [hout_val]
    dsimp only [a6, a2, a1, a0, a5, a4, a3]
    rw [hvw]
    simp only [recPalPolyAt, hklt, ↓reduceDIte, map_add, map_mul, evalNCPolyAlg_ncX, x0, x1]

/-- **Specification of `recPalCircuit` (`recPalCircuit_spec`):**
For every commutative ring `R` and `n : Nat`, `recPalCircuit R n` is well-formed, strictly
division-free (`isDivFree = true`), has `7 * n + 1` gates (`size = 7 * n + 2`), and evaluates
unconditionally in every `R`-algebra `S` on every input tuple `x : Fin (2 * n) → S` to
`evalNCPolyAlg x (recPalPoly R n)`. -/
theorem recPalCircuit_spec (R : Type*) [CommRing R] (n : Nat) :
    (recPalCircuit R n).WellFormed = true ∧
    (recPalCircuit R n).isDivFree = true ∧
    (recPalCircuit R n).numGates = 7 * n + 1 ∧
    (recPalCircuit R n).size = 7 * n + 2 ∧
    ∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin (2 * n) → S),
      (recPalCircuit R n).EvalInAlg x (evalNCPolyAlg x (recPalPoly R n)) := by
  obtain ⟨hlen, hout, hval, hdiv, hev⟩ := recPalCircuitAux_spec (R := R) n n le_rfl
  refine ⟨?_, ?_, hlen, ?_, fun {S} _ _ x => ?_⟩
  · simp [NCDivCircuit.WellFormed, recPalCircuit, hval, hlen, hout]
  · simp [NCDivCircuit.isDivFree, recPalCircuit, hdiv]
  · simp [NCDivCircuit.size, recPalCircuit, hlen]
  · obtain ⟨vals, hvals, hv⟩ := hev x
    exact ⟨vals, hvals, hv.symm⟩

/-- **Exponential `NCDivFormula` Lower Bound for `recPalPoly` (`recPal_ncDivFormula_exp_lb`):**
Over every field `F`, any `NCDivFormula F (2 * n)` (even with unbounded `.inv` gates) defined at
any scalar base point `b` whose formal series expansion around `b` computes `recPalPoly F n`
satisfies `2 ^ n ≤ 2 * φ.size`. -/
theorem recPal_ncDivFormula_exp_lb {F : Type*} [Field F] [DecidableEq F]
    {n D : Nat} (hd : 2 * n ≤ D) (φ : NCDivFormula F (2 * n))
    (b : Fin (2 * n) → F) (v₀ : F) (hdef : NCDivFormula.EvalInAlg φ b v₀)
    (hagree : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
      (evalNCPolyAlg
        (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
        (recPalPoly F n))) :
    2 ^ n ≤ 2 * φ.size := by
  have hlb := ncDivFormula_poly_hankelRank_le_of_shift φ (recPalPoly F n)
    (fun w hw => recPalPolyAt_deg_le (R := F) n n w (by omega))
    b v₀ hdef hagree (k := n) (l := n) (by omega) hd
  exact (recPalPoly_hankelRank_ge n).trans hlb

/-- **Unconditional Exponential `NCDivFormula ⊊ NCDivCircuit` Separation (`ncDivFormula_strict_subset_ncDivCircuit`):**
(1) Inclusion: every `NCDivFormula R m` compiles to an equivalent `NCDivCircuit R m` with
`numGates = φ.size` across all `R`-algebras `S`.
(2) Exponential Separation: for every field `F` and every `n : Nat`, the linear-size
division-free circuit `recPalCircuit F n` (`numGates = 7 * n + 1`, `isDivFree = true`)
evaluates `recPalPoly F n` unconditionally in every `F`-algebra `S`, whereas every
`NCDivFormula F (2 * n)` (even with unbounded `.inv` gates) computing `recPalPoly F n` around
any defined base point `b` requires `2 ^ n ≤ 2 * φ.size` (`2^{n - 1} ≤ φ.size`). -/
theorem ncDivFormula_strict_subset_ncDivCircuit (F : Type*) [Field F] [DecidableEq F] :
    (∀ {m : Nat} (φ : NCDivFormula F m),
      φ.toCircuit.WellFormed = true ∧
      φ.toCircuit.numGates = φ.size ∧
      ∀ {S : Type*} [Ring S] [Algebra F S] (x : Fin m → S) (v : S),
        NCDivFormula.EvalInAlg φ x v → φ.toCircuit.EvalInAlg x v) ∧
    (∀ n : Nat,
      (recPalCircuit F n).WellFormed = true ∧
      (recPalCircuit F n).isDivFree = true ∧
      (recPalCircuit F n).numGates = 7 * n + 1 ∧
      (∀ {S : Type*} [Ring S] [Algebra F S] (x : Fin (2 * n) → S),
        (recPalCircuit F n).EvalInAlg x (evalNCPolyAlg x (recPalPoly F n))) ∧
      (∀ (D : Nat), 2 * n ≤ D → ∀ (φ : NCDivFormula F (2 * n))
        (b : Fin (2 * n) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
            (recPalPoly F n)) →
        2 ^ n ≤ 2 * φ.size)) := by
  refine ⟨fun φ => ⟨(NCDivFormula.toCircuit_spec.{_, 0} φ).1,
    (NCDivFormula.toCircuit_spec.{_, 0} φ).2.1,
    fun x v hv => (NCDivFormula.toCircuit_spec φ).2.2 x v hv⟩, fun n => ?_⟩
  obtain ⟨hWF, hDF, hNG, _, hEv⟩ := recPalCircuit_spec F n
  exact ⟨hWF, hDF, hNG, hEv, fun D hd φ b v₀ hdef hagree =>
    recPal_ncDivFormula_exp_lb hd φ b v₀ hdef hagree⟩

/-- One-variable rational formula `(1 - x₀)⁻¹` in `NCDivFormula R 1` (`size = 6`, `invHeight = 1`). -/
def invOneSubFormula (R : Type*) [One R] [Neg R] : NCDivFormula R 1 :=
  .inv (.add (.const 1) (.mul (.const (-1)) (.var 0)))

/-- Geometric power series `∑_{k ≤ D} x₀^k` inside `TruncNCSeries R 1 D`. -/
def invOneSubSeries (R : Type*) [Zero R] [One R] (D : Nat) : TruncNCSeries R 1 D where
  coeff w := if w.length ≤ D then 1 else 0
  zero_of_gt w hw := by simp [show ¬ (w.length ≤ D) by omega]

private lemma coeff_oneSubVar {R : Type*} [CommRing R] (D : Nat) (xs : List (Fin 1)) :
    (1 - TruncNCSeries.var (R := R) (n := 1) (D := D) 0).coeff xs =
      if xs = [] then 1 else if xs.length ≤ D ∧ xs = [0] then -1 else 0 := by
  cases xs with
  | nil => simp
  | cons a ts =>
    simp only [TruncNCSeries.coeff_sub, TruncNCSeries.coeff_one, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, TruncNCSeries.coeff_var, List.cons_ne_nil, zero_sub]
    split_ifs <;> simp

private lemma oneSubVar_mul_invOneSubSeries {R : Type*} [CommRing R] (D : Nat) :
    (1 - TruncNCSeries.var (R := R) (n := 1) (D := D) 0) * invOneSubSeries R D = 1 := by
  ext w
  by_cases hw : w.length ≤ D
  · rw [TruncNCSeries.coeff_mul_of_le (w := w) _ _ hw, TruncNCSeries.coeff_one]
    cases w with
    | nil =>
      simp [invOneSubSeries]
    | cons a ws =>
      have ha : a = 0 := Fin.ext (by omega)
      subst ha
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hlen_ws : ws.length ≤ D := by simp at hw; omega
      have hws1 : ws.length + 1 ≤ D := by simp at hw; omega
      have h1D : 1 ≤ D := by simp at hw; omega
      simp_rw [coeff_oneSubVar]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.take_zero, List.drop_zero, ↓reduceIte, one_mul,
        invOneSubSeries, List.length_cons, hws1]
      rw [Fin.sum_univ_succ]
      have h1 : (0 :: ws).take 1 = [0] := rfl
      have h1d : (0 :: ws).drop 1 = ws := rfl
      have htail : ∑ i : Fin ws.length,
          ((if (0 :: ws).take (i.val + 1 + 1) = [] then (1 : R)
              else if ((0 :: ws).take (i.val + 1 + 1)).length ≤ D ∧
                (0 :: ws).take (i.val + 1 + 1) = [0] then -1 else 0) *
            (invOneSubSeries R D).coeff ((0 :: ws).drop (i.val + 1 + 1))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have htlen : ((0 :: ws).take (i.val + 1 + 1)).length = i.val + 2 := by
          rw [List.length_take_of_le (by have := i.isLt; simp)]
        have hne0 : (0 :: ws).take (i.val + 1 + 1) ≠ [] := fun h => by
          have := congrArg List.length h; rw [htlen] at this; simp at this
        have hne1 : (0 :: ws).take (i.val + 1 + 1) ≠ [0] := fun h => by
          have := congrArg List.length h; rw [htlen] at this; simp at this
        simp only [hne0, hne1, and_false, ↓reduceIte, zero_mul]
      simp only [Fin.val_succ, Fin.val_zero, h1, h1d, List.cons_ne_nil,
        ↓reduceIte, List.length_singleton, h1D, and_self, invOneSubSeries, hlen_ws, neg_mul,
        one_mul] at htail ⊢
      rw [htail, add_zero, add_neg_cancel]
  · have hlt : D < w.length := Nat.lt_of_not_ge hw
    rw [TruncNCSeries.zero_of_gt _ w hlt, TruncNCSeries.coeff_one]
    have hne : w.isEmpty = false := by
      cases w with | nil => simp at hlt | cons _ _ => rfl
    simp [hne]

private lemma invOneSubSeries_mul_oneSubVar {R : Type*} [CommRing R] (D : Nat) :
    invOneSubSeries R D * (1 - TruncNCSeries.var (R := R) (n := 1) (D := D) 0) = 1 := by
  ext w
  by_cases hw : w.length ≤ D
  · rw [TruncNCSeries.coeff_mul_of_le (w := w) _ _ hw, TruncNCSeries.coeff_one]
    cases w using List.reverseRecOn with
    | nil =>
      simp [invOneSubSeries]
    | append_singleton ws a _ =>
      have ha : a = 0 := Fin.ext (by omega)
      subst ha
      have hne_e : (ws ++ [0]).isEmpty = false := by simp
      simp only [hne_e, Bool.false_eq_true, ↓reduceIte]
      have hltD : ws.length < D := by simp at hw; omega
      have hlen_ws : ws.length ≤ D := Nat.le_of_lt hltD
      have h1D : 1 ≤ D := by omega
      simp_rw [coeff_oneSubVar]
      have hsum :
          (∑ i : Fin ((ws ++ [0]).length + 1),
            (invOneSubSeries R D).coeff ((ws ++ [0]).take i.val) *
              (if (ws ++ [0]).drop i.val = [] then (1 : R)
               else if ((ws ++ [0]).drop i.val).length ≤ D ∧ (ws ++ [0]).drop i.val = [0] then -1 else 0)) =
          ((invOneSubSeries R D).coeff ((ws ++ [0]).take (ws.length + 1)) * 1) +
          ((invOneSubSeries R D).coeff ((ws ++ [0]).take ws.length) *
            (if ((ws ++ [0]).drop ws.length) = [] then (1 : R)
             else if ((ws ++ [0]).drop ws.length).length ≤ D ∧ (ws ++ [0]).drop ws.length = [0]
                  then -1 else 0)) := by
        let iEnd : Fin ((ws ++ [0]).length + 1) := ⟨ws.length + 1, by simp⟩
        let iPrev : Fin ((ws ++ [0]).length + 1) := ⟨ws.length, by simp⟩
        have hne_idx : iPrev ≠ iEnd := fun h => by
          have := congrArg Fin.val h; simp [iPrev, iEnd] at this
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iEnd),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ iPrev⟩),
          ← add_assoc]
        have hrest : ∑ x ∈ (Finset.univ.erase iEnd).erase iPrev,
            ((invOneSubSeries R D).coeff ((ws ++ [0]).take x.val) *
              (if (ws ++ [0]).drop x.val = [] then (1 : R)
               else if ((ws ++ [0]).drop x.val).length ≤ D ∧ (ws ++ [0]).drop x.val = [0] then -1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x.val ≠ ws.length := fun h =>
            (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have hx2 : x.val ≠ ws.length + 1 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
          have hlt : x.val < ws.length := by
            have := x.isLt; simp at this; omega
          have hdlen : ((ws ++ [0]).drop x.val).length = ws.length + 1 - x.val := by
            rw [List.length_drop]; simp
          have hne0 : (ws ++ [0]).drop x.val ≠ [] := fun h => by
            have := congrArg List.length h; rw [hdlen] at this; simp at this; omega
          have hne1 : (ws ++ [0]).drop x.val ≠ [0] := fun h => by
            have := congrArg List.length h; rw [hdlen] at this; simp at this; omega
          simp [hne0, hne1]
        have hdEnd : (ws ++ [0]).drop iEnd.val = [] := by
          rw [List.drop_eq_nil_iff]; simp [iEnd]
        simp only [iEnd, iPrev] at hrest ⊢
        rw [hrest, add_zero, hdEnd]
        simp
      rw [hsum]
      have htEnd : (ws ++ [0]).take (ws.length + 1) = ws ++ [0] := by
        rw [List.take_of_length_le (by simp)]
      have htPrev : (ws ++ [0]).take ws.length = ws := List.take_left
      have hdPrev : (ws ++ [0]).drop ws.length = [0] := List.drop_left
      rw [htEnd, htPrev, hdPrev]
      simp [invOneSubSeries, hltD, hlen_ws, h1D]
  · have hlt : D < w.length := Nat.lt_of_not_ge hw
    rw [TruncNCSeries.zero_of_gt _ w hlt, TruncNCSeries.coeff_one]
    have hne : w.isEmpty = false := by
      cases w with | nil => simp at hlt | cons _ _ => rfl
    simp [hne]

private lemma coeff_list_map_var_of_len_lt {R : Type*} [CommRing R] {n D : Nat} :
    ∀ (u w : List (Fin n)), u.length < w.length →
      ((u.map (TruncNCSeries.var (R := R) (n := n) (D := D))).prod).coeff w = 0
  | [], w, hw => by
    have hne : w.isEmpty = false := by cases w with | nil => simp at hw | cons _ _ => rfl
    simp [hne]
  | a :: t, w, hw => by
    by_cases hwD : w.length ≤ D
    · simp only [List.map_cons, List.prod_cons]
      rw [TruncNCSeries.coeff_mul_of_le (w := w) _ _ hwD]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val = 1
      · have hdrop_len : t.length < (w.drop k.val).length := by
          rw [List.length_drop, hk]; simp at hw; omega
        rw [coeff_list_map_var_of_len_lt t (w.drop k.val) hdrop_len, mul_zero]
      · have hne : w.take k.val ≠ [a] := fun h => by
          have := congrArg List.length h
          rw [List.length_take_of_le (by have := k.isLt; omega)] at this
          simp at this
          exact hk this
        simp [hne]
    · exact TruncNCSeries.zero_of_gt _ w (by omega)

/-- **Strict Inclusion `NCFormula ⊊ NCDivFormula` (`ncFormula_strict_subset_ncDivFormula`):**
(1) Every division-free `NCFormula R m` embeds unconditionally via `ofNCFormula` (`invHeight = 0`)
into `NCDivFormula R m`, evaluating identically across every `R`-algebra `S`.
(2) Conversely, over every nontrivial commutative ring `R`, the size-`6` `invHeight = 1`
formula `invOneSubFormula R = (1 - x₀)⁻¹` evaluates at `TruncNCSeries.var` in `TruncNCSeries R 1 D`
to `invOneSubSeries R D` for every `D : Nat`, whereas every `NCFormula R 1` vanishes on words
above its finite formal degree and fails to match `invOneSubFormula R` at `D = max_deg + 1`. -/
theorem ncFormula_strict_subset_ncDivFormula (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ {m : Nat} (P : NCFormula R m),
      (NCDivFormula.ofNCFormula P).invHeight = 0 ∧
      ∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin m → S),
        NCDivFormula.EvalInAlg (NCDivFormula.ofNCFormula P) x (evalNCPolyAlg x P.evalFormal)) ∧
    ((invOneSubFormula R).invHeight = 1 ∧
      (invOneSubFormula R).size = 6 ∧
      (∀ D : Nat, NCDivFormula.EvalInAlg (invOneSubFormula R) TruncNCSeries.var
        (invOneSubSeries R D)) ∧
      (∀ P : NCFormula R 1, ∃ D : Nat, ∀ S : TruncNCSeries R 1 D,
        (invOneSubFormula R).EvalInAlg TruncNCSeries.var S →
        evalNCPolyAlg TruncNCSeries.var P.evalFormal ≠ S)) := by
  refine ⟨fun P => ⟨NCDivFormula.invHeight_ofNCFormula P, fun x => NCDivFormula.evalInAlg_ofNCFormula P x⟩,
    ⟨rfl, rfl, fun D => ?_, fun P => ?_⟩⟩
  · have h1m : NCDivFormula.EvalInAlg
        (.add (.const (1 : R)) (.mul (.const (-1)) (.var 0)))
        TruncNCSeries.var
        (1 - TruncNCSeries.var (R := R) (n := 1) (D := D) 0) := by
      have hc1 := NCDivFormula.EvalInAlg.const (1 : R) (TruncNCSeries.var (R := R) (n := 1) (D := D))
      have hcm := NCDivFormula.EvalInAlg.const (-1 : R) (TruncNCSeries.var (R := R) (n := 1) (D := D))
      have hv0 := NCDivFormula.EvalInAlg.var (R := R) (0 : Fin 1) (S := TruncNCSeries R 1 D)
        TruncNCSeries.var
      have hmul := NCDivFormula.EvalInAlg.mul hcm hv0
      have hadd := NCDivFormula.EvalInAlg.add hc1 hmul
      simpa [sub_eq_add_neg, neg_one_mul] using hadd
    exact NCDivFormula.EvalInAlg.inv h1m (oneSubVar_mul_invOneSubSeries D)
      (invOneSubSeries_mul_oneSubVar D)
  · let D := P.evalFormal.coeff.support.sup (fun w => w.toList.length) + 1
    refine ⟨D, fun S hS heq => ?_⟩
    have huniq : S = invOneSubSeries R D := by
      have h1m : NCDivFormula.EvalInAlg
          (.add (.const (1 : R)) (.mul (.const (-1)) (.var 0)))
          TruncNCSeries.var
          (1 - TruncNCSeries.var (R := R) (n := 1) (D := D) 0) := by
        have hc1 := NCDivFormula.EvalInAlg.const (1 : R) (TruncNCSeries.var (R := R) (n := 1) (D := D))
        have hcm := NCDivFormula.EvalInAlg.const (-1 : R) (TruncNCSeries.var (R := R) (n := 1) (D := D))
        have hv0 := NCDivFormula.EvalInAlg.var (R := R) (0 : Fin 1) (S := TruncNCSeries R 1 D)
          TruncNCSeries.var
        simpa [sub_eq_add_neg, neg_one_mul] using NCDivFormula.EvalInAlg.add hc1
          (NCDivFormula.EvalInAlg.mul hcm hv0)
      exact NCDivFormula.EvalInAlg.unique hS
        (NCDivFormula.EvalInAlg.inv h1m (oneSubVar_mul_invOneSubSeries D)
          (invOneSubSeries_mul_oneSubVar D))
    subst huniq
    have hw := congrArg (fun f : TruncNCSeries R 1 D => f.coeff (List.replicate D 0)) heq
    have hS_val : (invOneSubSeries R D).coeff (List.replicate D 0) = 1 := by
      simp [invOneSubSeries]
    have hL_val : (evalNCPolyAlg (TruncNCSeries.var (R := R) (n := 1) (D := D)) P.evalFormal).coeff
        (List.replicate D 0) = 0 := by
      rw [evalNCPolyAlg_eq_sum_support, truncNCSeries_coeff_finset_sum]
      refine Finset.sum_eq_zero fun w hw_mem => ?_
      have hw_lt : w.toList.length < (List.replicate D (0 : Fin 1)).length := by
        have hle := Finset.le_sup (f := fun z : NCMonomial 1 => z.toList.length) hw_mem
        simp [D]; omega
      rw [TruncNCSeries.coeff_mul_of_le (w := List.replicate D 0) _ _ (by simp)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk0 : k.val = 0
      · have hdrop_lt : w.toList.length < ((List.replicate D (0 : Fin 1)).drop k.val).length := by
          simpa [hk0] using hw_lt
        rw [coeff_list_map_var_of_len_lt w.toList _ hdrop_lt, mul_zero]
      · have hne : ((List.replicate D (0 : Fin 1)).take k.val).isEmpty = false := by
          have hlen : 0 < ((List.replicate D (0 : Fin 1)).take k.val).length := by
            rw [List.length_take_of_le (by have := k.isLt; simp at this; omega)]
            exact Nat.pos_of_ne_zero hk0
          cases ht : (List.replicate D (0 : Fin 1)).take k.val with
          | nil => simp [ht] at hlen
          | cons _ _ => rfl
        have hk_ne0 : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        simp [hk_ne0]
    rw [hL_val, hS_val] at hw
    exact zero_ne_one hw

end PNP.HrubesWigdersonMatrixInvFormulaLB

