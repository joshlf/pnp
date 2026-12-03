/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.LovettDiscrepancyAndRankCore

/-!
# Nisan–Wigderson (1995) Iterated `NAE₃` Gadget, Real Rank Upper Bound, & XOR Fourier Sparsity

This module constructs the explicit Boolean function family underlying the superlinear
log-rank separation of Noam Nisan and Avi Wigderson (*Combinatorica* 15(4):557–565, 1995,
`doi:10.1007/bf01192527`; preliminary version in *FOCS 1994*, `doi:10.1109/sfcs.1994.365711`),
together with exact Walsh–Hadamard diagonalization of XOR communication matrices:

## Main Results

1. **The `NAE₃` Base Gadget & Exact Degree-`2` Multilinear Polynomial (`Section 1`):**
   - Defines `nae3 : Bool → Bool → Bool → Bool` (`z₁ + z₂ + z₃ ∈ {1, 2}`), proves its Hamming
     weight characterization (`nae3Vec_iff_weight_one_or_two`), and proves the exact `6`-monomial
     real multilinear polynomial identity (`nae3_real_poly`):
     `nae3(z₀, z₁, z₂) = z₀ + z₁ + z₂ - z₀ z₁ - z₀ z₂ - z₁ z₂`.
2. **`k`-Fold Iterated Composition `nwBase k`, Full Zero-Sensitivity, & `AND`-Lifted Matrix
   (`Section 2`):**
   - Defines `nwBase k : (Fin (3 ^ k) → Bool) → Bool` by `k`-fold composition of `nae3` on
     disjoint blocks of size `3 ^ k`, and the `AND`-composed communication matrix
     `nwMatrix k x y = nwBase k (fun i => x i && y i)`.
   - Proves `nwBase_all_false` (`nwBase k 0 = false`) and full sensitivity at `0`
     (`nwBase_singleBit`: `nwBase k e_i = true` for every coordinate `i : Fin (3 ^ k)`).
   - Proves the identity-submatrix lower bound `3 ^ k ≤ matRank (nwMatrix k)`
     (`nwMatrix_rank_ge_three_pow`).
3. **Real Factor-Rank Calculus & `rank_ℝ(nwMatrix k) ≤ 6^{2^k - 1}` (`Section 3`):**
   - Develops real outer-product factorization `HasRealFactorRank M r` (closure under addition,
     negation, Hadamard product, and pullback, and `M.rank ≤ r`).
   - Proves `nwMatrix_hasRealFactorRank` with explicit recurrence `nwRankRec 0 = 1`,
     `nwRankRec (k + 1) = 3 * nwRankRec k + 3 * (nwRankRec k)^2`, deducing
     `matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1)` (`nwMatrix_rank_le_six_pow`) and
     `Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * 2 ^ k ≤ 3 * 2 ^ k`
     (`nwMatrix_real_logb_rank_le`, `nwMatrix_clog2_rank_le`).
4. **Exact XOR-Matrix Fourier Sparsity Theorem (`Section 4`):**
   - Defines Walsh characters `walshChar`, the Walsh–Hadamard matrix `walshMatrix n`, real
     Fourier coefficients `fourierCoeff g S`, and Fourier sparsity `fourierSparsity g`.
   - Proves Hadamard orthogonality `walshMatrix n * walshMatrix n = (2 ^ n : ℝ) • 1`,
     diagonalization `walshMatrix n * boolMatrix (xorMatrix g) * walshMatrix n = diagonal(...)`,
     diagonal matrix rank `matrix_rank_diagonal`, and the exact identity
     `rank_xor_eq_fourier_sparsity : matRank (xorMatrix g) = fourierSparsity g`.

## References

- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565, `doi:10.1007/bf01192527`; preliminary version in *FOCS 1994*,
  `doi:10.1109/sfcs.1994.365711`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NW95IteratedBaseFunctionCore

open scoped BigOperators
open Matrix
open PNP.LovettDiscrepancyAndRankCore (boolMatrix matRank matrix_rank_add_le)

/-! ## Section 1: The `NAE₃` Base Function & Exact Degree-2 Real Polynomial -/

/-- Real `{0, 1}` indicator of a Boolean value. -/
def bitToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Three-variable Not-All-Equal function `NAE₃(b₀, b₁, b₂) = true` iff `b₀ + b₁ + b₂ ∈ {1, 2}`. -/
def nae3 (b₀ b₁ b₂ : Bool) : Bool :=
  (b₀ || b₁ || b₂) && !(b₀ && b₁ && b₂)

/-- Vector form of `NAE₃` on `Fin 3 → Bool`. -/
def nae3Vec (z : Fin 3 → Bool) : Bool :=
  nae3 (z 0) (z 1) (z 2)

/-- Exact `6`-monomial, degree-`2` real multilinear polynomial representation of `nae3`:
`bitToReal (nae3 b₀ b₁ b₂) = z₀ + z₁ + z₂ - z₀ z₁ - z₀ z₂ - z₁ z₂`. -/
theorem nae3_real_poly (b₀ b₁ b₂ : Bool) :
    bitToReal (nae3 b₀ b₁ b₂) =
      bitToReal b₀ + bitToReal b₁ + bitToReal b₂ -
        bitToReal b₀ * bitToReal b₁ -
        bitToReal b₀ * bitToReal b₂ -
        bitToReal b₁ * bitToReal b₂ := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> norm_num [nae3, bitToReal]

/-- Vector form of `nae3_real_poly` on `Fin 3 → Bool`. -/
theorem nae3Vec_real_poly (z : Fin 3 → Bool) :
    bitToReal (nae3Vec z) =
      bitToReal (z 0) + bitToReal (z 1) + bitToReal (z 2) -
        bitToReal (z 0) * bitToReal (z 1) -
        bitToReal (z 0) * bitToReal (z 2) -
        bitToReal (z 1) * bitToReal (z 2) :=
  nae3_real_poly (z 0) (z 1) (z 2)

/-- Hamming-weight characterization of `nae3Vec`: `nae3Vec z = true` iff the number of `true`
coordinates among `z 0, z 1, z 2` is `1` or `2`. -/
theorem nae3Vec_iff_weight_one_or_two (z : Fin 3 → Bool) :
    nae3Vec z = true ↔
      (Finset.univ.filter fun i : Fin 3 => z i = true).card = 1 ∨
      (Finset.univ.filter fun i : Fin 3 => z i = true).card = 2 := by
  have hsum : (Finset.univ.filter fun i : Fin 3 => z i = true).card =
      (if z 0 = true then 1 else 0) +
      (if z 1 = true then 1 else 0) +
      (if z 2 = true then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
  rw [hsum]
  dsimp only [nae3Vec, nae3]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> decide

/-! ## Section 2: `k`-Fold Iterated `NAE₃`, Zero-Sensitivity, & `AND`-Lifted Matrix -/

/-- Extract the `j`-th contiguous block of length `3 ^ k` from a vector of length `3 ^ (k + 1)`. -/
def sliceBlock (k : Nat) (j : Fin 3) (z : Fin (3 ^ (k + 1)) → Bool) : Fin (3 ^ k) → Bool :=
  fun i => z ⟨j.val * 3 ^ k + i.val, by
    have hj : j.val ≤ 2 := Nat.le_of_lt_succ j.isLt
    have hi : i.val < 3 ^ k := i.isLt
    rw [Nat.pow_succ']
    have hmul : j.val * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right (3 ^ k) hj
    omega⟩

/-- `k`-fold iterated composition `nwBase k : (Fin (3 ^ k) → Bool) → Bool` of `NAE₃`. -/
def nwBase : (k : Nat) → (Fin (3 ^ k) → Bool) → Bool
  | 0, z => z ⟨0, by decide⟩
  | k + 1, z =>
      nae3 (nwBase k (sliceBlock k 0 z))
           (nwBase k (sliceBlock k 1 z))
           (nwBase k (sliceBlock k 2 z))

/-- The standard weight-`1` basis vector `e_{i₀} : Fin n → Bool`. -/
def singleBit {n : Nat} (i₀ : Fin n) : Fin n → Bool :=
  fun i => decide (i = i₀)

/-- `nwBase k` evaluates to `false` on the all-`false` vector. -/
theorem nwBase_all_false : ∀ k : Nat, nwBase k (fun _ => false) = false
  | 0 => rfl
  | k + 1 => by
      have hslice : ∀ j : Fin 3, sliceBlock k j (fun _ => false) = fun _ => false := fun _ => rfl
      simp only [nwBase, hslice, nwBase_all_false k, nae3]
      rfl

/-- Full sensitivity of `nwBase k` at `0^{3^k}`: flipping any single coordinate `i₀ : Fin (3 ^ k)`
from `false` to `true` yields `nwBase k (singleBit i₀) = true`. -/
theorem nwBase_singleBit : ∀ (k : Nat) (i₀ : Fin (3 ^ k)), nwBase k (singleBit i₀) = true
  | 0, i₀ => by
      have hi : i₀ = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      rfl
  | k + 1, i₀ => by
      have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      set q := i₀.val / 3 ^ k
      set r := i₀.val % 3 ^ k
      have hdiv : q * 3 ^ k + r = i₀.val := by
        simpa [Nat.mul_comm] using Nat.div_add_mod i₀.val (3 ^ k)
      have hr : r < 3 ^ k := Nat.mod_lt i₀.val hpos
      have hq_lt : q < 3 := by
        have hlt : i₀.val < 3 * 3 ^ k := by simpa [Nat.pow_succ'] using i₀.isLt
        exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
      have hslice_eq : ∀ j : Fin 3,
          sliceBlock k j (singleBit i₀) =
            if j.val = q then singleBit ⟨r, hr⟩ else fun _ => false := by
        intro j
        funext i
        dsimp only [sliceBlock, singleBit]
        by_cases hj : j.val = q
        · simp only [hj, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [singleBit, decide_eq_true_eq, Fin.ext_iff]
          constructor
          · intro h
            have heq : q * 3 ^ k + i.val = q * 3 ^ k + r := h.trans hdiv.symm
            exact Nat.add_left_cancel heq
          · intro h
            rw [h, hdiv]
        · simp only [hj, ↓reduceIte, decide_eq_false_iff_not]
          intro h
          have heq : j.val * 3 ^ k + i.val = q * 3 ^ k + r :=
            (congrArg Fin.val h).trans hdiv.symm
          have hdiv_eq : (j.val * 3 ^ k + i.val) / 3 ^ k = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
          have hdiv_rhs : (q * 3 ^ k + r) / 3 ^ k = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [heq] at hdiv_eq
          exact hj (hdiv_eq.symm.trans hdiv_rhs)
      dsimp only [nwBase]
      rw [hslice_eq 0, hslice_eq 1, hslice_eq 2]
      have h0 : (0 : Fin 3).val = 0 := rfl
      have h1 : (1 : Fin 3).val = 1 := rfl
      have h2 : (2 : Fin 3).val = 2 := rfl
      rw [h0, h1, h2]
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        cases hq0 : q with
        | zero => exact Or.inl rfl
        | succ q' =>
            cases hq1 : q' with
            | zero => exact Or.inr (Or.inl rfl)
            | succ q'' =>
                cases hq2 : q'' with
                | zero => exact Or.inr (Or.inr rfl)
                | succ _ => omega
      rcases hq_cases with hq0 | hq1 | hq2
      · rw [hq0]; simp [nwBase_singleBit k ⟨r, hr⟩, nwBase_all_false k, nae3]
      · rw [hq1]; simp [nwBase_singleBit k ⟨r, hr⟩, nwBase_all_false k, nae3]
      · rw [hq2]; simp [nwBase_singleBit k ⟨r, hr⟩, nwBase_all_false k, nae3]

/-- The `AND`-composed communication matrix `nwMatrix k x y = nwBase k (fun i => x i && y i)`
on `{0, 1}^{3^k} × {0, 1}^{3^k}`. -/
def nwMatrix (k : Nat) (x y : Fin (3 ^ k) → Bool) : Bool :=
  nwBase k (fun i => x i && y i)

/-- Restricting `boolMatrix (nwMatrix k)` to the `3 ^ k` weight-`1` basis vectors produces the
exact `3 ^ k × 3 ^ k` identity matrix, giving `3 ^ k ≤ matRank (nwMatrix k)`. -/
theorem nwMatrix_rank_ge_three_pow (k : Nat) :
    3 ^ k ≤ matRank (nwMatrix k) := by
  classical
  have hsub : (boolMatrix (nwMatrix k)).submatrix (singleBit (n := 3 ^ k))
      (singleBit (n := 3 ^ k)) = (1 : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, boolMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hval : nwMatrix k (singleBit i) (singleBit i) = true := by
        unfold nwMatrix
        have hand : (fun t : Fin (3 ^ k) => singleBit i t && singleBit i t) = singleBit i := by
          funext t; simp [singleBit]
        rw [hand]
        exact nwBase_singleBit k i
      simp [hval]
    · have hval : nwMatrix k (singleBit i) (singleBit j) = false := by
        unfold nwMatrix
        have hand : (fun t : Fin (3 ^ k) => singleBit i t && singleBit j t) = fun _ => false := by
          funext t
          dsimp only [singleBit]
          by_cases ht : t = i
          · subst ht
            have hne : t ≠ j := hij
            simp [hne]
          · simp [ht]
        rw [hand]
        exact nwBase_all_false k
      simp [hval, hij]
  have h1rank : (1 : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℝ).rank = 3 ^ k := by
    rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le (boolMatrix (nwMatrix k))
    (singleBit (n := 3 ^ k)) (singleBit (n := 3 ^ k))
  rw [hsub, h1rank] at hle
  exact hle

/-! ## Section 3: Real Factor-Rank Calculus & `rank_ℝ(nwMatrix k) ≤ 6^{2^k - 1}` -/

/-- Explicit real outer-product factorization of size `r`: `M x y = ∑ t : Fin r, u t x * v t y`. -/
def HasRealFactorRank {X Y : Type*} (M : Matrix X Y ℝ) (r : Nat) : Prop :=
  ∃ (u : Fin r → X → ℝ) (v : Fin r → Y → ℝ),
    ∀ x y, M x y = ∑ t : Fin r, u t x * v t y

/-- Every real matrix admitting an `r`-term outer-product factorization has `M.rank ≤ r`. -/
theorem rank_le_of_hasRealFactorRank {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {r : Nat} (h : HasRealFactorRank M r) :
    M.rank ≤ r := by
  classical
  obtain ⟨u, v, hM⟩ := h
  have hsum : M = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t) := by
    ext x y
    rw [hM x y, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.vecMulVec]
  rw [hsum]
  have hfin : ∀ s : Finset (Fin r),
      (∑ t ∈ s, Matrix.vecMulVec (u t) (v t)).rank ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.rank_zero]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 := matrix_rank_add_le (Matrix.vecMulVec (u a) (v a))
          (∑ t ∈ s, Matrix.vecMulVec (u t) (v t))
        have h2 := Matrix.rank_vecMulVec_le (u a) (v a)
        omega
  simpa using hfin Finset.univ

/-- Closure of `HasRealFactorRank` under matrix addition. -/
theorem hasRealFactorRank_add {X Y : Type*} {A B : Matrix X Y ℝ} {r₁ r₂ : Nat}
    (hA : HasRealFactorRank A r₁) (hB : HasRealFactorRank B r₂) :
    HasRealFactorRank (A + B) (r₁ + r₂) := by
  obtain ⟨uA, vA, hMA⟩ := hA
  obtain ⟨uB, vB, hMB⟩ := hB
  refine ⟨Fin.addCases uA uB, Fin.addCases vA vB, fun x y => ?_⟩
  rw [Matrix.add_apply, hMA x y, hMB x y, Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Closure of `HasRealFactorRank` under negation. -/
theorem hasRealFactorRank_neg {X Y : Type*} {A : Matrix X Y ℝ} {r : Nat}
    (hA : HasRealFactorRank A r) :
    HasRealFactorRank (-A) r := by
  obtain ⟨u, v, hM⟩ := hA
  refine ⟨fun t x => -(u t x), v, fun x y => ?_⟩
  rw [Matrix.neg_apply, hM x y, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Closure of `HasRealFactorRank` under entrywise (Hadamard) product. -/
theorem hasRealFactorRank_hadamard {X Y : Type*} {A B : Matrix X Y ℝ} {r₁ r₂ : Nat}
    (hA : HasRealFactorRank A r₁) (hB : HasRealFactorRank B r₂) :
    HasRealFactorRank (Matrix.of fun x y => A x y * B x y) (r₁ * r₂) := by
  obtain ⟨uA, vA, hMA⟩ := hA
  obtain ⟨uB, vB, hMB⟩ := hB
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨fun t x => uA (e.symm t).1 x * uB (e.symm t).2 x,
          fun t y => vA (e.symm t).1 y * vB (e.symm t).2 y, fun x y => ?_⟩
  simp only [Matrix.of_apply, hMA x y, hMB x y]
  rw [Finset.sum_mul]
  have h1 : (∑ i : Fin r₁, uA i x * vA i y * ∑ j : Fin r₂, uB j x * vB j y) =
      ∑ p : Fin r₁ × Fin r₂, (uA p.1 x * uB p.2 x) * (vA p.1 y * vB p.2 y) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  exact (Equiv.sum_comp e.symm (fun p : Fin r₁ × Fin r₂ =>
    (uA p.1 x * uB p.2 x) * (vA p.1 y * vB p.2 y))).symm

/-- Closure of `HasRealFactorRank` under row/column pullback. -/
theorem hasRealFactorRank_comap {X Y X' Y' : Type*} {A : Matrix X Y ℝ} {r : Nat}
    (fa : X' → X) (fb : Y' → Y) (hA : HasRealFactorRank A r) :
    HasRealFactorRank (Matrix.of fun x y => A (fa x) (fb y)) r := by
  obtain ⟨u, v, hM⟩ := hA
  exact ⟨fun t x => u t (fa x), fun t y => v t (fb y), fun x y => hM (fa x) (fb y)⟩

/-- Exact rank recurrence `nwRankRec 0 = 1`, `nwRankRec (k + 1) = 3 * r + 3 * r ^ 2` arising from
the `6`-monomial degree-`2` polynomial of `NAE₃`. -/
def nwRankRec : Nat → Nat
  | 0 => 1
  | k + 1 =>
      let r := nwRankRec k
      3 * r + 3 * (r * r)

/-- Positivity of `nwRankRec k`. -/
theorem nwRankRec_pos : ∀ k : Nat, 1 ≤ nwRankRec k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := nwRankRec_pos k
      dsimp only [nwRankRec]
      omega

/-- Closed-form exponential bound `nwRankRec k ≤ 6 ^ (2 ^ k - 1)` for every `k : Nat`. -/
theorem nwRankRec_le_six_pow : ∀ k : Nat, nwRankRec k ≤ 6 ^ (2 ^ k - 1)
  | 0 => by decide
  | k + 1 => by
      have ih := nwRankRec_le_six_pow k
      have hpos := nwRankRec_pos k
      dsimp only [nwRankRec]
      have hstep : 3 * nwRankRec k + 3 * (nwRankRec k * nwRankRec k) ≤
          6 * (nwRankRec k * nwRankRec k) := by
        have hsq : nwRankRec k ≤ nwRankRec k * nwRankRec k := Nat.le_mul_of_pos_right _ hpos
        omega
      have hpow : 6 * (6 ^ (2 ^ k - 1) * 6 ^ (2 ^ k - 1)) = 6 ^ (2 ^ (k + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [← pow_add, ← pow_succ']
        congr 1
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      calc 3 * nwRankRec k + 3 * (nwRankRec k * nwRankRec k)
          ≤ 6 * (nwRankRec k * nwRankRec k) := hstep
        _ ≤ 6 * (6 ^ (2 ^ k - 1) * 6 ^ (2 ^ k - 1)) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul ih ih)
        _ = 6 ^ (2 ^ (k + 1) - 1) := hpow

/-- Inductive outer-product factorization of `boolMatrix (nwMatrix k)` with rank at most
`nwRankRec k`. -/
theorem nwMatrix_hasRealFactorRank :
    ∀ k : Nat, HasRealFactorRank (boolMatrix (nwMatrix k)) (nwRankRec k)
  | 0 => by
      refine ⟨fun _ x => bitToReal (x ⟨0, by decide⟩),
              fun _ y => bitToReal (y ⟨0, by decide⟩), fun x y => ?_⟩
      change bitToReal (x ⟨0, by decide⟩ && y ⟨0, by decide⟩) =
        ∑ _t : Fin 1, bitToReal (x ⟨0, by decide⟩) * bitToReal (y ⟨0, by decide⟩)
      rw [Fin.sum_univ_one]
      cases x ⟨0, by decide⟩ <;> cases y ⟨0, by decide⟩ <;> norm_num [bitToReal]
  | k + 1 => by
      have ih := nwMatrix_hasRealFactorRank k
      let r := nwRankRec k
      let M0 : Matrix (Fin (3 ^ (k + 1)) → Bool) (Fin (3 ^ (k + 1)) → Bool) ℝ :=
        Matrix.of fun x y => boolMatrix (nwMatrix k) (sliceBlock k 0 x) (sliceBlock k 0 y)
      let M1 : Matrix (Fin (3 ^ (k + 1)) → Bool) (Fin (3 ^ (k + 1)) → Bool) ℝ :=
        Matrix.of fun x y => boolMatrix (nwMatrix k) (sliceBlock k 1 x) (sliceBlock k 1 y)
      let M2 : Matrix (Fin (3 ^ (k + 1)) → Bool) (Fin (3 ^ (k + 1)) → Bool) ℝ :=
        Matrix.of fun x y => boolMatrix (nwMatrix k) (sliceBlock k 2 x) (sliceBlock k 2 y)
      have hM0 : HasRealFactorRank M0 r := hasRealFactorRank_comap (sliceBlock k 0) (sliceBlock k 0) ih
      have hM1 : HasRealFactorRank M1 r := hasRealFactorRank_comap (sliceBlock k 1) (sliceBlock k 1) ih
      have hM2 : HasRealFactorRank M2 r := hasRealFactorRank_comap (sliceBlock k 2) (sliceBlock k 2) ih
      have hM01 : HasRealFactorRank (-(Matrix.of fun x y => M0 x y * M1 x y)) (r * r) :=
        hasRealFactorRank_neg (hasRealFactorRank_hadamard hM0 hM1)
      have hM02 : HasRealFactorRank (-(Matrix.of fun x y => M0 x y * M2 x y)) (r * r) :=
        hasRealFactorRank_neg (hasRealFactorRank_hadamard hM0 hM2)
      have hM12 : HasRealFactorRank (-(Matrix.of fun x y => M1 x y * M2 x y)) (r * r) :=
        hasRealFactorRank_neg (hasRealFactorRank_hadamard hM1 hM2)
      have hlin : HasRealFactorRank ((M0 + M1) + M2) ((r + r) + r) :=
        hasRealFactorRank_add (hasRealFactorRank_add hM0 hM1) hM2
      have hquad : HasRealFactorRank
          ((-(Matrix.of fun x y => M0 x y * M1 x y) +
            -(Matrix.of fun x y => M0 x y * M2 x y)) +
            -(Matrix.of fun x y => M1 x y * M2 x y))
          ((r * r + r * r) + r * r) :=
        hasRealFactorRank_add (hasRealFactorRank_add hM01 hM02) hM12
      have htot := hasRealFactorRank_add hlin hquad
      have hrank_eq : ((r + r) + r) + ((r * r + r * r) + r * r) = nwRankRec (k + 1) := by
        dsimp only [nwRankRec, r]
        ring
      have hmat_eq : boolMatrix (nwMatrix (k + 1)) =
          ((M0 + M1) + M2) +
            ((-(Matrix.of fun x y => M0 x y * M1 x y) +
              -(Matrix.of fun x y => M0 x y * M2 x y)) +
              -(Matrix.of fun x y => M1 x y * M2 x y)) := by
        ext x y
        have hpt := nae3_real_poly
          (nwMatrix k (sliceBlock k 0 x) (sliceBlock k 0 y))
          (nwMatrix k (sliceBlock k 1 x) (sliceBlock k 1 y))
          (nwMatrix k (sliceBlock k 2 x) (sliceBlock k 2 y))
        have hstep : nwMatrix (k + 1) x y =
            nae3 (nwMatrix k (sliceBlock k 0 x) (sliceBlock k 0 y))
                 (nwMatrix k (sliceBlock k 1 x) (sliceBlock k 1 y))
                 (nwMatrix k (sliceBlock k 2 x) (sliceBlock k 2 y)) := rfl
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, M0, M1, M2]
        change bitToReal (nwMatrix (k + 1) x y) =
          bitToReal (nwMatrix k (sliceBlock k 0 x) (sliceBlock k 0 y)) +
          bitToReal (nwMatrix k (sliceBlock k 1 x) (sliceBlock k 1 y)) +
          bitToReal (nwMatrix k (sliceBlock k 2 x) (sliceBlock k 2 y)) +
          ((-(bitToReal (nwMatrix k (sliceBlock k 0 x) (sliceBlock k 0 y)) *
              bitToReal (nwMatrix k (sliceBlock k 1 x) (sliceBlock k 1 y))) +
            -(bitToReal (nwMatrix k (sliceBlock k 0 x) (sliceBlock k 0 y)) *
              bitToReal (nwMatrix k (sliceBlock k 2 x) (sliceBlock k 2 y)))) +
            -(bitToReal (nwMatrix k (sliceBlock k 1 x) (sliceBlock k 1 y)) *
              bitToReal (nwMatrix k (sliceBlock k 2 x) (sliceBlock k 2 y))))
        rw [hstep, hpt]
        ring
      rw [hmat_eq, ← hrank_eq]
      exact htot

/-- **Real Rank Upper Bound (`nwMatrix_rank_le_six_pow`):**
`matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1)` for every `k : Nat`. -/
theorem nwMatrix_rank_le_six_pow (k : Nat) :
    matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1) :=
  (rank_le_of_hasRealFactorRank (nwMatrix_hasRealFactorRank k)).trans (nwRankRec_le_six_pow k)

/-- **Two-Sided Real Rank Sandwich for `nwMatrix k`:**
`3 ^ k ≤ matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1) ≤ 6 ^ (2 ^ k)`. -/
theorem nwMatrix_rank_sandwich (k : Nat) :
    3 ^ k ≤ matRank (nwMatrix k) ∧
    matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1) ∧
    matRank (nwMatrix k) ≤ 6 ^ (2 ^ k) := by
  have hle := nwMatrix_rank_le_six_pow k
  refine ⟨nwMatrix_rank_ge_three_pow k, hle, hle.trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- **Discrete Ceiling-Logarithm Rank Upper Bound:**
`Nat.clog 2 (matRank (nwMatrix k)) ≤ 3 * 2 ^ k` for every `k : Nat`. -/
theorem nwMatrix_clog2_rank_le (k : Nat) :
    Nat.clog 2 (matRank (nwMatrix k)) ≤ 3 * 2 ^ k := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  calc matRank (nwMatrix k)
      ≤ 6 ^ (2 ^ k) := (nwMatrix_rank_sandwich k).2.2
    _ ≤ (2 ^ 3) ^ (2 ^ k) := Nat.pow_le_pow_left (by decide) (2 ^ k)
    _ = 2 ^ (3 * 2 ^ k) := by rw [← Nat.pow_mul]

/-- **Real Base-`2` Logarithm Rank Upper Bound:**
`Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * (2 ^ k : ℝ)` and `≤ 3 * (2 ^ k : ℝ)`
for every `k : Nat`. -/
theorem nwMatrix_real_logb_rank_le (k : Nat) :
    Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * (2 ^ k : ℝ) ∧
    Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ 3 * (2 ^ k : ℝ) := by
  have hge : 1 ≤ matRank (nwMatrix k) :=
    (Nat.one_le_pow k 3 (by decide)).trans (nwMatrix_rank_ge_three_pow k)
  have hpos : (0 : ℝ) < (matRank (nwMatrix k) : ℝ) := Nat.cast_pos.mpr hge
  have hle6 : (matRank (nwMatrix k) : ℝ) ≤ (6 : ℝ) ^ (2 ^ k) := by
    exact_mod_cast (nwMatrix_rank_sandwich k).2.2
  have hlog6 : Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * (2 ^ k : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle6
    rw [Real.logb_pow] at h
    simpa [mul_comm] using h
  have h6le8 : Real.logb 2 (6 : ℝ) ≤ 3 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : Nat))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    simpa using h
  refine ⟨hlog6, hlog6.trans ?_⟩
  exact mul_le_mul_of_nonneg_right h6le8 (by positivity)

/-! ## Section 4: Exact XOR-Matrix Fourier Sparsity Theorem -/

/-- The XOR communication matrix `xorMatrix g x y = g (x ⊕ y)` on `{0, 1}^n × {0, 1}^n`. -/
def xorMatrix {n : Nat} (g : (Fin n → Bool) → Bool) (x y : Fin n → Bool) : Bool :=
  g (fun i => xor (x i) (y i))

/-- Walsh character `χ_S(x) = (-1)^{⟨S, x⟩} = ∏_i (-1)^{S_i ∧ x_i}` over `ℝ`. -/
def walshChar {n : Nat} (S x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if S i && x i then (-1 : ℝ) else 1

/-- The `2^n × 2^n` Walsh–Hadamard matrix `H_{S, x} = χ_S(x)`. -/
def walshMatrix (n : Nat) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of walshChar

/-- Real Fourier coefficient `ĝ(S) = 2^{-n} ∑_z g(z) χ_S(z)` of `g : (Fin n → Bool) → Bool`
(viewing `g` as `{0, 1}`-valued). -/
noncomputable def fourierCoeff {n : Nat} (g : (Fin n → Bool) → Bool) (S : Fin n → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool, bitToReal (g z) * walshChar S z

/-- Fourier sparsity `|supp(ĝ)| = |{ S | ĝ(S) ≠ 0 }|` of `g : (Fin n → Bool) → Bool`. -/
noncomputable def fourierSparsity {n : Nat} (g : (Fin n → Bool) → Bool) : Nat :=
  letI := Classical.decPred fun S : Fin n → Bool => fourierCoeff g S ≠ 0
  (Finset.univ.filter fun S : Fin n → Bool => fourierCoeff g S ≠ 0).card

/-- Multiplicativity of Walsh characters under bitwise XOR: `χ_S(x ⊕ y) = χ_S(x) · χ_S(y)`. -/
theorem walshChar_xor {n : Nat} (S x y : Fin n → Bool) :
    walshChar S (fun i => xor (x i) (y i)) = walshChar S x * walshChar S y := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hS : S i <;> cases hx : x i <;> cases hy : y i <;> simp [hS, hx, hy]

/-- Symmetry of Walsh characters: `χ_S(x) = χ_x(S)`. -/
theorem walshChar_comm {n : Nat} (S x : Fin n → Bool) :
    walshChar S x = walshChar x S := by
  unfold walshChar
  refine Finset.prod_congr rfl fun i _ => ?_
  cases S i <;> cases x i <;> rfl

/-- Orthogonality of Walsh characters: `∑_x χ_S(x) χ_T(x) = if S = T then 2^n else 0`. -/
theorem sum_walshChar_mul {n : Nat} (S T : Fin n → Bool) :
    (∑ x : Fin n → Bool, walshChar S x * walshChar T x) =
      if S = T then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hsq : ∀ x : Fin n → Bool, walshChar S x * walshChar S x = 1 := fun x => by
      unfold walshChar
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by cases S i <;> cases x i <;> norm_num
    rw [Finset.sum_congr rfl fun x _ => hsq x]
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · simp only [hST, ↓reduceIte]
    have hdiff : ∃ i₀ : Fin n, S i₀ ≠ T i₀ := by
      by_contra hsame
      push Not at hsame
      exact hST (funext hsame)
    obtain ⟨i₀, hi₀⟩ := hdiff
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x i => if i = i₀ then !x i else x i
    refine Finset.sum_ninvolution flip ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · intro x
      have hflip_xor : flip x = fun i => xor (x i) (singleBit i₀ i) := by
        funext i
        dsimp only [flip, singleBit]
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte, decide_true]; cases x i <;> rfl
        · simp [hi]
      rw [hflip_xor, walshChar_xor S x (singleBit i₀), walshChar_xor T x (singleBit i₀)]
      have hprod : walshChar S (singleBit i₀) * walshChar T (singleBit i₀) = -1 := by
        unfold walshChar
        rw [← Finset.prod_mul_distrib]
        rw [Finset.prod_eq_single i₀]
        · dsimp only [singleBit]
          simp only [↓reduceIte, Bool.and_true]
          cases hSi : S i₀ <;> cases hTi : T i₀
          · exact absurd (hSi.trans hTi.symm) hi₀
          · norm_num
          · norm_num
          · exact absurd (hSi.trans hTi.symm) hi₀
        · intro i _ hne
          dsimp only [singleBit]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      calc walshChar S x * walshChar T x +
              (walshChar S x * walshChar S (singleBit i₀)) *
              (walshChar T x * walshChar T (singleBit i₀))
          = walshChar S x * walshChar T x *
              (1 + walshChar S (singleBit i₀) * walshChar T (singleBit i₀)) := by ring
        _ = walshChar S x * walshChar T x * (1 + (-1)) := by rw [hprod]
        _ = 0 := by ring
    · intro x _ hfix
      have hbit := congrFun hfix i₀
      simp only [flip, ↓reduceIte] at hbit
      cases hx : x i₀ <;> simp [hx] at hbit
    · intro x
      funext i
      by_cases hi : i = i₀ <;> simp [flip, hi]

/-- **Walsh–Hadamard Orthogonality:** `walshMatrix n * walshMatrix n = (2 ^ n : ℝ) • 1`. -/
theorem walshMatrix_mul_self (n : Nat) :
    walshMatrix n * walshMatrix n =
      ((2 : ℝ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
  ext S T
  simp only [Matrix.mul_apply, walshMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => by rw [walshChar_comm x T]]
  rw [sum_walshChar_mul S T]
  by_cases hST : S = T <;> simp [hST]

/-- **Walsh–Hadamard Diagonalization of `boolMatrix (xorMatrix g)`:**
`H * boolMatrix (xorMatrix g) * H = Matrix.diagonal (fun S => ((2 : ℝ) ^ n) ^ 2 * fourierCoeff g S)`. -/
theorem walshMatrix_diag_xorMatrix {n : Nat} (g : (Fin n → Bool) → Bool) :
    walshMatrix n * boolMatrix (xorMatrix g) * walshMatrix n =
      Matrix.diagonal fun S => ((2 : ℝ) ^ n) ^ 2 * fourierCoeff g S := by
  classical
  ext S T
  simp only [Matrix.mul_apply, walshMatrix, boolMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  have hinner : ∀ x : Fin n → Bool,
      (∑ y : Fin n → Bool, bitToReal (xorMatrix g x y) * walshChar y T) =
      walshChar T x * (∑ z : Fin n → Bool, bitToReal (g z) * walshChar T z) := by
    intro x
    let bij : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun y i => xor (x i) (y i)
        invFun := fun z i => xor (x i) (z i)
        left_inv := fun y => by funext i; dsimp only; cases x i <;> cases y i <;> rfl
        right_inv := fun z => by funext i; dsimp only; cases x i <;> cases z i <;> rfl }
    rw [← Equiv.sum_comp bij.symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hbij_symm : bij.symm z = fun i => xor (x i) (z i) := rfl
    rw [hbij_symm]
    have hxor_id : (fun i => xor (x i) (xor (x i) (z i))) = z := by
      funext i; cases x i <;> cases z i <;> rfl
    have hg_eq : xorMatrix g x (fun i => xor (x i) (z i)) = g z := by
      unfold xorMatrix
      rw [hxor_id]
    rw [hg_eq, walshChar_comm (fun i => xor (x i) (z i)) T, walshChar_xor T x z]
    ring
  have hswap : (∑ y : Fin n → Bool,
        (∑ x : Fin n → Bool, walshChar S x * bitToReal (xorMatrix g x y)) * walshChar y T) =
      ∑ x : Fin n → Bool, walshChar S x *
        (∑ y : Fin n → Bool, bitToReal (xorMatrix g x y) * walshChar y T) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  change (∑ y : Fin n → Bool,
      (∑ x : Fin n → Bool, walshChar S x * bitToReal (xorMatrix g x y)) * walshChar y T) = _
  rw [hswap]
  rw [Finset.sum_congr rfl fun x _ => by rw [hinner x]]
  have hfact : (∑ x : Fin n → Bool,
        walshChar S x * (walshChar T x * ∑ z : Fin n → Bool, bitToReal (g z) * walshChar T z)) =
      (∑ x : Fin n → Bool, walshChar S x * walshChar T x) *
        ∑ z : Fin n → Bool, bitToReal (g z) * walshChar T z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hfact, sum_walshChar_mul S T]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, fourierCoeff]
    have hnz : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hnz]
  · simp [hST]

/-- Exact real rank of a diagonal matrix equals the number of nonzero diagonal entries. -/
theorem matrix_rank_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    (Matrix.diagonal d).rank =
      (letI := Classical.decPred fun a : α => d a ≠ 0
       (Finset.univ.filter fun a : α => d a ≠ 0).card) := by
  classical
  rw [Matrix.rank]
  let e : LinearMap.range (Matrix.diagonal d).mulVecLin ≃ₗ[ℝ] ({a : α // d a ≠ 0} → ℝ) :=
    { toFun := fun v a => v.1 a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun a => if h : d a ≠ 0 then f ⟨a, h⟩ else 0,
         ⟨fun a => if h : d a ≠ 0 then (d a)⁻¹ * f ⟨a, h⟩ else 0, by
            ext a
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
            by_cases h : d a ≠ 0
            · simp [h]
            · simp [h, not_ne_iff.mp h]⟩⟩
      left_inv := fun ⟨v, x, hx⟩ => by
        apply Subtype.ext
        ext a
        by_cases h : d a ≠ 0
        · simp [h]
        · have h0 : d a = 0 := not_ne_iff.mp h
          have hv : v a = 0 := by
            have := congrFun hx a
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, h0] using this.symm
          simp [h, hv]
      right_inv := fun f => by
        ext ⟨a, ha⟩
        simp [ha] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  convert rfl

/-- **Exact XOR-Matrix Fourier Sparsity Theorem (`rank_xor_eq_fourier_sparsity`):**
For every Boolean function `g : (Fin n → Bool) → Bool`, the real rank of its XOR communication
matrix `fun x y => g (x ⊕ y)` equals its exact Fourier sparsity `|supp(ĝ)|`. -/
theorem rank_xor_eq_fourier_sparsity {n : Nat} (g : (Fin n → Bool) → Bool) :
    matRank (xorMatrix g) = fourierSparsity g := by
  classical
  let H := walshMatrix n
  let M := boolMatrix (xorMatrix g)
  let Hinv := ((2 : ℝ) ^ n)⁻¹ • H
  have hnz : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hHinv_mul : Hinv * H = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
    dsimp only [Hinv, H]
    rw [Matrix.smul_mul, walshMatrix_mul_self n, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  have hH_mul_inv : H * Hinv = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
    dsimp only [Hinv, H]
    rw [Matrix.mul_smul, walshMatrix_mul_self n, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  have hrank_eq : M.rank = (H * M * H).rank := by
    apply le_antisymm
    · have hrec : M = Hinv * (H * M * H) * Hinv := by
        calc M = 1 * M * 1 := by simp
          _ = (Hinv * H) * M * (H * Hinv) := by rw [hHinv_mul, hH_mul_inv]
          _ = Hinv * (H * M * H) * Hinv := by simp [Matrix.mul_assoc]
      conv_lhs => rw [hrec]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  unfold matRank fourierSparsity
  change M.rank = _
  rw [hrank_eq]
  dsimp only [H, M]
  rw [walshMatrix_diag_xorMatrix g, matrix_rank_diagonal]
  have hnz2 : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 hnz
  congr 1
  ext S
  simp [mul_ne_zero_iff, hnz2]

end PNP.NW95IteratedBaseFunctionCore
