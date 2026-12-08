/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BorderSubstitutionAndSymmetryNormalForm
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore
import PNP.LandsbergExactMatMulRankCore
import PNP.LandsbergOttavianiMatMulBorderLB

/-!
# Landsberg (2014) `3n² - o(n²)` Exact Matrix-Multiplication Tensor-Rank Lower Bound

This module completes the formalization of **J. M. Landsberg's** `3n² - o(n²)` lower bound on the
exact bilinear tensor rank of matrix multiplication over infinite fields (including `ℂ` and every
algebraically closed field of characteristic `0`), strictly surpassing both the Bläser (1999)
`(5/2) n² - 3n` exact-rank bound for every `n ≥ 85` and the `< 2n²` Koszul border-rank ceiling:

- **J. M. Landsberg**, *"New Lower Bounds for the Rank of Matrix Multiplication"*,
  *SIAM Journal on Computing* 43(1):144–149 (2014), `doi:10.1137/120880276`.
- **Markus Bläser**, *"A `5/2 n²`-Lower Bound for the Rank of `n × n`-Matrix Multiplication over
  Arbitrary Fields"*, *40th Annual Symposium on Foundations of Computer Science (FOCS 1999)*,
  pp. 45–50, `doi:10.1109/SFFCS.1999.814576`.
- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015), `doi:10.4086/toc.2015.v011a011`.
- **J. M. Landsberg & Mateusz Michałek**, *"A `2n² - log₂(n) - 1` lower bound for the border rank
  of matrix multiplication"*, *International Mathematics Research Notices* 2018(15):4722–4733
  (2018), `doi:10.1093/imrn/rnx025`.

## Proof Architecture

1. **Characteristic-Free Full-Rank Commutator-Koszul Witnesses (`Section 1`):**
   - For every `p ≥ 1` and `n = p + 1`, conjugates the unimodular Hankel tuple `hankelMatTuple` by
     the reverse-identity involution `revIdMat` and index transposition `0 ↔ p` to place `1` in
     slot `0`, extracting a `2p`-tuple `hankelCommTuple K p` with exact full commutator-Koszul
     rank `(p + 1) * C(2p, p - 1)` over **every** field `K`.
   - Direct-sum assembly yields exact full rank `n * C(2p, p - 1)` for every `(p + 1) ∣ n`, and
     remainder padding yields `(n - n % (p + 1)) * C(2p, p - 1)` unconditionally for all `(p, n)`.
   - Explicit unimodular (`det = ±1` over `ℤ`) witnesses at `(p = 1, n = 3)` (`3 × 3`) and
     `(p = 2, n ∈ {4, 5})` (`16 × 16` and `20 × 20`) yield exact full commutator-Koszul rank
     `n * C(2p, p - 1)` over **every** field `K` for **all** `n ≥ 2` at `p = 1` and **all**
     `n ≥ 3` at `p = 2`.
2. **Landsberg (2014) Exact Rank Lower Bounds (`Section 2`):**
   - Combines `matMul_exists_dualBasis_of_decomp`, `exists_sparse_koszulTuple_of_commKoszul_rank`,
     and `matMul_subst_plus_koszul_lb` from `PNP.LandsbergExactMatMulRankCore` to prove the master
     rectangular and square exact-rank lower bounds over any infinite field `K`:
     - Exact Theorem 1.1 `(3 - 1 / (p + 1)) n² - (1 + 2p · C(2p, p - 1)) n ≤ R(M_n)` whenever a
       full-rank `commKoszulOp (p - 1)` tuple exists, hence unconditionally for all `(p + 1) ∣ n`,
       all `n ≥ 2` at `p = 1` (`(5/2) n² - 3n`, recovering Bläser's `5/2 n² - 3n` bound), and all
       `n ≥ 3` at `p = 2` (`(8/3) n² - 17n`).
     - Unconditional general-`(p, n)` bound
       `(3 - 1 / (p + 1)) n² - (1 + p + 2p · C(2p, p - 1)) n ≤ R(M_n)` for all `1 ≤ p` and `1 ≤ n`.
3. **Exact `n ≥ 85` Crossover, Hierarchy, & Theorem 1.2 `3n² - o(n²)` (`Section 3`):**
   - Proves the exact crossover `blaser99BoundRat n < landsberg14BoundRat 2 n ↔ 85 ≤ n` (exact tie
     `17388` at `n = 84`, strict jump to `17822 ≤ R(M₈₅)` vs. `17807.5` at `n = 85`).
   - Proves the strict four-tier chain `LO '15 < LM '18 < Bläser '99 < Landsberg '14 (p = 2) ≤ R(M_n)`
     for every `n ≥ 85`.
   - Proves Landsberg (2014) Theorem 1.2 in both quantitative form
     `3 n² - 5 n² / Nat.log 2 n ≤ R(M_n)` (for every `n ≥ 65536 = 2¹⁶`) and asymptotic `ε`-`N₀`
     form `∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, (3 - ε) n² ≤ R(M_n)`, strictly surpassing the `< 2n²` Koszul
     border-rank ceiling.
-/

namespace PNP.LandsbergThreeNSquaredMatMulLB

open scoped BigOperators
open Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.LandsbergOttavianiMatMulBorderLB
open PNP.BorderSubstitutionAndSymmetryNormalForm
open PNP.LandsbergExactMatMulRankCore

/-! ## Section 1: Characteristic-Free Full-Rank Commutator-Koszul Witnesses -/

/-- Reverse-identity anti-diagonal permutation matrix `J_n` with `(J_n)_{i, j} = 1` iff
`i + j + 1 = n`. -/
def revIdMat (R : Type*) [Zero R] [One R] (n : Nat) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i.1 + j.1 + 1 = n then 1 else 0

/-- The reverse-identity matrix is an involution: `revIdMat R n * revIdMat R n = 1`. -/
theorem revIdMat_mul_self (R : Type*) [CommSemiring R] (n : Nat) :
    revIdMat R n * revIdMat R n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin n := ⟨n - 1 - i.1, by have := i.2; omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hk₀ : i.1 + k₀.1 + 1 = n := by dsimp only [k₀]; have := i.2; omega
    have hEq : (k₀.1 + j.1 + 1 = n) ↔ i = j := by
      constructor
      · intro h; apply Fin.ext; dsimp only [k₀] at h; have := i.2; have := j.2; omega
      · rintro rfl; dsimp only [k₀]; have := i.2; omega
    simp only [revIdMat, hk₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · simp [hEq.mpr hij, hij]
    · simp [mt hEq.mp hij, hij]
  · intro k _ hne
    have hnot : i.1 + k.1 + 1 ≠ n := by
      intro h
      apply hne
      apply Fin.ext
      dsimp only [k₀]
      have := i.2
      omega
    simp [revIdMat, hnot]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Over any field `K`, `revIdMat K n` has unit determinant (`det² = 1`). -/
theorem revIdMat_det_isUnit (K : Type*) [Field K] (n : Nat) :
    IsUnit (revIdMat K n).det := by
  have h := congrArg Matrix.det (revIdMat_mul_self K n)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h

/-- Left-multiplying the middle Hankel matrix (`r = p`) of `hankelMatTuple R (p + 1)` by
`revIdMat R (p + 1)` equals the identity matrix `1`. -/
theorem revIdMat_mul_hankel_mid (R : Type*) [CommSemiring R] (p : Nat) :
    revIdMat R (p + 1) * hankelMatTuple R (p + 1) ⟨p, by omega⟩ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin (p + 1) := ⟨p - i.1, by have := i.2; omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hk₀ : i.1 + k₀.1 = p := by dsimp only [k₀]; have := i.2; omega
    have hEq : (k₀.1 + j.1 = p) ↔ i = j := by
      constructor
      · intro h; apply Fin.ext; dsimp only [k₀] at h; have := i.2; have := j.2; omega
      · rintro rfl; dsimp only [k₀]; have := i.2; omega
    simp only [revIdMat, hankelMatTuple, hk₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · simp [hEq.mpr hij, hij]
    · simp [mt hEq.mp hij, hij]
  · intro k _ hne
    have hnot : i.1 + k.1 ≠ p := by
      intro h
      apply hne
      apply Fin.ext
      dsimp only [k₀]
      have := i.2
      omega
    simp [revIdMat, hnot]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Transposition swapping index `0` and the middle index `p` inside `Fin (2 * p + 1)`. -/
def hankelSwapPerm (p : Nat) : Equiv.Perm (Fin (2 * p + 1)) :=
  Equiv.swap (0 : Fin (2 * p + 1)) ⟨p, by omega⟩

/-- The `2p`-tuple of `(p + 1) × (p + 1)` matrices obtained from `hankelMatTuple R (p + 1)` by
swapping slot `p` to slot `0`, left-multiplying by `revIdMat R (p + 1)` (normalizing slot `0` to
`1`), and dropping slot `0`. -/
def hankelCommTuple (R : Type*) [CommSemiring R] (p : Nat) :
    Fin (2 * p) → Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
  fun r =>
    revIdMat R (p + 1) *
      hankelMatTuple R (p + 1) (Fin.cast (by omega) (hankelSwapPerm p r.succ))

/-- **Full-Rank Commutator-Koszul Witness at `n = p + 1` (Every Field `K`!):** For every field `K`
and every `1 ≤ p`, `hankelCommTuple K p` achieves exact full commutator-Koszul rank
`(p + 1) * Nat.choose (2 * p) (p - 1)`. -/
theorem rank_commKoszulOp_hankelCommTuple (K : Type*) [Field K] {p : Nat} (hp : 1 ≤ p) :
    (commKoszulOp (p - 1) (hankelCommTuple K p)).rank =
      (p + 1) * Nat.choose (2 * p) (p - 1) := by
  have hk1 : p - 1 + 1 = p := by omega
  let H : Fin (2 * p + 1) → Matrix (Fin (p + 1)) (Fin (p + 1)) K :=
    fun q => hankelMatTuple K (p + 1) (Fin.cast (by omega) q)
  have hcons :
      consMatTuple (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hankelCommTuple K p) =
        fun q => revIdMat K (p + 1) * (H ∘ hankelSwapPerm p) q := by
    funext q
    refine Fin.cases ?_ ?_ q
    · simp only [consMatTuple, Fin.cons_zero, Function.comp_apply, H, hankelSwapPerm,
        Equiv.swap_apply_left]
      have hcast : Fin.cast (by omega : 2 * p + 1 = 2 * (p + 1) - 1) ⟨p, by omega⟩ =
          (⟨p, by omega⟩ : Fin (2 * (p + 1) - 1)) := rfl
      rw [hcast, revIdMat_mul_hankel_mid]
    · intro r
      simp [consMatTuple, hankelCommTuple, H]
  have hschur := rank_koszulBlock_cons_one (K := K) (p - 1) (hankelCommTuple K p)
  rw [hk1] at hschur
  have hleft :
      (matTupleKoszulBlock p
        (consMatTuple (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hankelCommTuple K p))).rank =
      (matTupleKoszulBlock p H).rank := by
    rw [hcons, rank_koszulBlock_leftMul_unit p (revIdMat K (p + 1)) (revIdMat_det_isUnit K (p + 1)),
      rank_koszulBlock_reindex p (hankelSwapPerm p) H]
  have hH_rank : (matTupleKoszulBlock p H).rank = (p + 1) * Nat.choose (2 * p + 1) p := by
    have hdim : 2 * p + 1 = 2 * (p + 1) - 1 := by omega
    have hcast_eq : (matTupleKoszulBlock p H).rank =
        (matTupleKoszulBlock ((p + 1) - 1) (hankelMatTuple K (p + 1))).rank := by
      have heq_fn : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (A : Fin m₂ → Matrix (Fin (p + 1)) (Fin (p + 1)) K),
          (matTupleKoszulBlock p (fun q : Fin m₁ => A (Fin.cast hm q))).rank =
            (matTupleKoszulBlock p A).rank := by
        intro m₁ m₂ hm A
        subst hm
        rfl
      exact heq_fn (2 * p + 1) (2 * (p + 1) - 1) hdim (hankelMatTuple K (p + 1))
    rw [hcast_eq, rank_hankel_koszulBlock_eq (K := K) (n := p + 1) (by omega)]
    have h2 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    rw [h2]
    rfl
  rw [hleft, hH_rank] at hschur
  have hpascal : Nat.choose (2 * p + 1) p =
      Nat.choose (2 * p) (p - 1) + Nat.choose (2 * p) p := by
    have h := Nat.choose_succ_succ (2 * p) (p - 1)
    simp only [Nat.succ_eq_add_one, hk1] at h
    exact h
  rw [hpascal, Nat.mul_add] at hschur
  omega

/-- Reindexing the square matrix dimension of a tuple by an equality `h : n₁ = n₂` preserves
`commKoszulOp` rank. -/
theorem rank_commKoszulOp_cast {K : Type*} [Field K] {m n₁ n₂ : Nat} (k : Nat)
    (h : n₁ = n₂) (A : Fin m → Matrix (Fin n₁) (Fin n₁) K) :
    (commKoszulOp k (fun r => (A r).submatrix (Fin.cast h.symm) (Fin.cast h.symm))).rank =
      (commKoszulOp k A).rank := by
  subst h
  rfl

/-- Direct-sum repetition of an `m`-tuple `A` of `d × d` matrices `q` times, producing a tuple of
`(d * q) × (d * q)` matrices. -/
def directSumRepeatMatTuple {R : Type*} [Zero R] {m d : Nat}
    (A : Fin m → Matrix (Fin d) (Fin d) R) :
    (q : Nat) → Fin m → Matrix (Fin (d * q)) (Fin (d * q)) R
  | 0 => fun _ => 0
  | q + 1 =>
      fun r =>
        (directSumMatTuple (directSumRepeatMatTuple A q) A r).submatrix
          (Fin.cast (by ring)) (Fin.cast (by ring))

/-- Repeating a tuple `q` times via direct sum multiplies its `commKoszulOp` rank by `q`. -/
theorem rank_commKoszulOp_directSumRepeat {K : Type*} [Field K] {m d : Nat} (k : Nat)
    (A : Fin m → Matrix (Fin d) (Fin d) K) :
    ∀ q : Nat, (commKoszulOp k (directSumRepeatMatTuple A q)).rank = q * (commKoszulOp k A).rank
  | 0 => by
      have h0 : commKoszulOp k (directSumRepeatMatTuple A 0) = 0 := by
        ext ⟨i, _⟩ _
        exact Fin.elim0 (Fin.cast (Nat.mul_zero d) i)
      rw [h0, Matrix.rank_zero, zero_mul]
  | q + 1 => by
      change (commKoszulOp k (fun r =>
        (directSumMatTuple (directSumRepeatMatTuple A q) A r).submatrix
          (Fin.cast (by ring)) (Fin.cast (by ring)))).rank = _
      rw [rank_commKoszulOp_cast k (by ring : d * q + d = d * (q + 1)),
        rank_commKoszulOp_directSum k (directSumRepeatMatTuple A q) A,
        rank_commKoszulOp_directSumRepeat k A q]
      ring

/-- **Full-Rank Commutator-Koszul Witness Whenever `(p + 1) ∣ n` (Every Field `K`):**
For every field `K`, every `1 ≤ p`, and every `n` divisible by `p + 1`, there exists a `2p`-tuple
`Z` of `n × n` matrices with exact full commutator-Koszul rank `n * Nat.choose (2 * p) (p - 1)`. -/
theorem exists_fullRank_commKoszul_of_dvd (K : Type*) [Field K] {p n : Nat} (hp : 1 ≤ p)
    (hdvd : (p + 1) ∣ n) :
    ∃ Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K,
      (commKoszulOp (p - 1) Z).rank = n * Nat.choose (2 * p) (p - 1) := by
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨directSumRepeatMatTuple (hankelCommTuple K p) q, ?_⟩
  rw [rank_commKoszulOp_directSumRepeat (p - 1) (hankelCommTuple K p) q,
    rank_commKoszulOp_hankelCommTuple K hp]
  ring

/-- **Unconditional General-`(p, n)` Commutator-Koszul Witness (Every Field `K`):**
For every field `K`, every `1 ≤ p`, and every `n : Nat`, direct-summing `n / (p + 1)` copies of
`hankelCommTuple K p` with a zero block of size `n % (p + 1)` produces a `2p`-tuple `Z` with exact
commutator-Koszul rank `(n - n % (p + 1)) * Nat.choose (2 * p) (p - 1)`. -/
theorem exists_commKoszul_general_rem (K : Type*) [Field K] {p n : Nat} (hp : 1 ≤ p) :
    ∃ Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K,
      (commKoszulOp (p - 1) Z).rank = (n - n % (p + 1)) * Nat.choose (2 * p) (p - 1) := by
  let q := n / (p + 1)
  let rem := n % (p + 1)
  have hdiv : (p + 1) * q + rem = n := Nat.div_add_mod n (p + 1)
  have hsub : n - rem = (p + 1) * q := by omega
  let A := directSumRepeatMatTuple (hankelCommTuple K p) q
  let B : Fin (2 * p) → Matrix (Fin rem) (Fin rem) K := fun _ => 0
  let Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K :=
    fun r => (directSumMatTuple A B r).submatrix (Fin.cast hdiv.symm) (Fin.cast hdiv.symm)
  refine ⟨Z, ?_⟩
  rw [rank_commKoszulOp_cast (p - 1) hdiv, rank_commKoszulOp_directSum (p - 1) A B]
  have hB0 : commKoszulOp (p - 1) B = 0 := by
    have hmb : matTupleKoszulBlock (p - 1) B = 0 := by
      ext row col; simp [matTupleKoszulBlock, B]
    simp [commKoszulOp, hmb]
  rw [hB0, Matrix.rank_zero, add_zero, rank_commKoszulOp_directSumRepeat,
    rank_commKoszulOp_hankelCommTuple K hp, hsub]
  ring

/-! ### Unimodular `p = 1, n = 3` Witness & Full Rank for All `n ≥ 2` at `p = 1` -/

/-- Unimodular `p = 1, n = 3` matrix pair `A₀ = E_{01} + E_{12}`, `A₁ = E_{01} + E_{20}` whose
commutator `[A₀, A₁] = E_{10} - E_{02} - E_{21}` is a signed permutation matrix (`det = -1`). -/
def p1Witness3 (R : Type*) [CommRing R] : Fin 2 → Matrix (Fin 3) (Fin 3) R
  | ⟨0, _⟩ => ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  | ⟨1, _⟩ => ![![0, 1, 0], ![0, 0, 0], ![1, 0, 0]]

/-- Explicit integer inverse `E_{01} - E_{20} - E_{12}` of `[p1Witness3 R 0, p1Witness3 R 1]`. -/
private def p1Witness3Inv (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  ![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]]

/-- Canonical full subset of `Fin 2` as an element of `ExtIdx 2 2`. -/
private def ext22Univ : ExtIdx 2 2 := ⟨Finset.univ, by decide⟩

/-- Canonical empty subset of `Fin 2` as an element of `ExtIdx 2 0`. -/
private def ext20Empty : ExtIdx 2 0 := ⟨∅, rfl⟩

/-- Equivalence `Fin 3 ≃ Fin 3 × ExtIdx 2 2`. -/
private def p1Row3Equiv : Fin 3 ≃ Fin 3 × ExtIdx 2 2 where
  toFun i := (i, ext22Univ)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i, ⟨T, hT⟩⟩
    exact Prod.ext rfl (Subtype.ext (Finset.eq_univ_of_card T (by simpa using hT)).symm)

/-- Equivalence `Fin 3 ≃ Fin 3 × ExtIdx 2 0`. -/
private def p1Col3Equiv : Fin 3 ≃ Fin 3 × ExtIdx 2 0 where
  toFun j := (j, ext20Empty)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨j, ⟨S, hS⟩⟩
    exact Prod.ext rfl (Subtype.ext (Finset.card_eq_zero.mp hS).symm)

/-- Equivalence `Fin 2 ≃ ExtIdx 2 1` enumerating `{0}, {1}`. -/
private def ext21Equiv : Fin 2 ≃ ExtIdx 2 1 where
  toFun
    | ⟨0, _⟩ => ⟨{0}, by decide⟩
    | ⟨1, _⟩ => ⟨{1}, by decide⟩
  invFun S := if (0 : Fin 2) ∈ S.1 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv S := by
    rcases S with ⟨s, hs⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    apply Subtype.ext
    fin_cases x <;> simp

/-- Under `p1Row3Equiv` and `p1Col3Equiv`, `commKoszulOp 0 A` equals the commutator
`A 0 * A 1 - A 1 * A 0` over every commutative ring `R`. -/
private theorem commKoszulOp_two_zero_submatrix {R : Type*} [CommRing R]
    (A : Fin 2 → Matrix (Fin 3) (Fin 3) R) :
    (commKoszulOp 0 A).submatrix p1Row3Equiv p1Col3Equiv = A 0 * A 1 - A 1 * A 0 := by
  ext i k
  simp only [Matrix.submatrix_apply, commKoszulOp, Matrix.mul_apply, p1Row3Equiv, p1Col3Equiv,
    Equiv.coe_fn_mk, Matrix.sub_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin 3,
      (∑ U : ExtIdx 2 1,
        matTupleKoszulBlock 1 A (i, ext22Univ) (j, U) *
          matTupleKoszulBlock 0 A (j, U) (k, ext20Empty)) =
      A 0 i j * A 1 j k - A 1 i j * A 0 j k := by
    intro j
    rw [← Equiv.sum_comp ext21Equiv, Fin.sum_univ_two]
    have hc : ∀ (r : Fin 2) (S : ExtIdx 2 0) (U : ExtIdx 2 1),
        wedgeCoeff R r S U = (wedgeCoeff ℤ r S U : R) := by
      intro r S U; simp only [wedgeCoeff, wedgeSign]; split_ifs <;> simp
    have hc' : ∀ (r : Fin 2) (U : ExtIdx 2 1) (T : ExtIdx 2 2),
        wedgeCoeff R r U T = (wedgeCoeff ℤ r U T : R) := by
      intro r U T; simp only [wedgeCoeff, wedgeSign]; split_ifs <;> simp
    have hw00 : wedgeCoeff ℤ 0 ext20Empty (ext21Equiv 0) = 1 := by decide
    have hw10 : wedgeCoeff ℤ 1 ext20Empty (ext21Equiv 0) = 0 := by decide
    have hw01 : wedgeCoeff ℤ 0 ext20Empty (ext21Equiv 1) = 0 := by decide
    have hw11 : wedgeCoeff ℤ 1 ext20Empty (ext21Equiv 1) = 1 := by decide
    have hu00 : wedgeCoeff ℤ 0 (ext21Equiv 0) ext22Univ = 0 := by decide
    have hu10 : wedgeCoeff ℤ 1 (ext21Equiv 0) ext22Univ = -1 := by decide
    have hu01 : wedgeCoeff ℤ 0 (ext21Equiv 1) ext22Univ = 1 := by decide
    have hu11 : wedgeCoeff ℤ 1 (ext21Equiv 1) ext22Univ = 0 := by decide
    simp only [matTupleKoszulBlock, Fin.sum_univ_two, hc, hc',
      hw00, hw10, hw01, hw11, hu00, hu10, hu01, hu11]
    push_cast
    ring
  simp_rw [hinner, Finset.sum_sub_distrib]

/-- Integer commutator-inverse identity for `p1Witness3 ℤ` (verified by `decide`). -/
private theorem p1Witness3_mul_inv_int :
    (p1Witness3 ℤ 0 * p1Witness3 ℤ 1 - p1Witness3 ℤ 1 * p1Witness3 ℤ 0) * p1Witness3Inv ℤ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Exact unimodular rank `3` for `commKoszulOp 0 (p1Witness3 K)` over **every** field `K`. -/
theorem rank_commKoszulOp_p1Witness3 (K : Type*) [Field K] :
    (commKoszulOp 0 (p1Witness3 K)).rank = 3 * Nat.choose 2 0 := by
  have hcast : ∀ r : Fin 2, (Int.castRingHom K).mapMatrix (p1Witness3 ℤ r) = p1Witness3 K r := by
    intro r; ext i j
    change ((p1Witness3 ℤ r i j : ℤ) : K) = p1Witness3 K r i j
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [p1Witness3]
  have hcast_inv : (Int.castRingHom K).mapMatrix (p1Witness3Inv ℤ) = p1Witness3Inv K := by
    ext i j
    change ((p1Witness3Inv ℤ i j : ℤ) : K) = p1Witness3Inv K i j
    fin_cases i <;> fin_cases j <;> simp [p1Witness3Inv]
  have hmul : (p1Witness3 K 0 * p1Witness3 K 1 - p1Witness3 K 1 * p1Witness3 K 0) *
      p1Witness3Inv K = 1 := by
    have hZ := congrArg (Int.castRingHom K).mapMatrix p1Witness3_mul_inv_int
    simp only [map_mul, map_sub, map_one, hcast, hcast_inv] at hZ
    exact hZ
  have hdet : (p1Witness3 K 0 * p1Witness3 K 1 - p1Witness3 K 1 * p1Witness3 K 0).det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  rw [← rank_submatrix_equiv _ p1Row3Equiv p1Col3Equiv, commKoszulOp_two_zero_submatrix,
    Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  rfl

/-- **Full-Rank `p = 1` Commutator-Koszul Witness for ALL `n ≥ 2` (Every Field `K`):**
Direct sums of `n = 2` (`hankelCommTuple K 1`) and `n = 3` (`p1Witness3 K`) give exact full rank
`n * C(2, 0) = n` for every `n ≥ 2` over every field `K`. -/
theorem exists_fullRank_commKoszul_p1 (K : Type*) [Field K] :
    ∀ {n : Nat}, 2 ≤ n →
      ∃ Z : Fin 2 → Matrix (Fin n) (Fin n) K, (commKoszulOp 0 Z).rank = n * Nat.choose 2 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h2 : n = 2
      · subst h2
        exact ⟨hankelCommTuple K 1, rank_commKoszulOp_hankelCommTuple K (by decide : 1 ≤ 1)⟩
      · by_cases h3 : n = 3
        · subst h3
          exact ⟨p1Witness3 K, rank_commKoszulOp_p1Witness3 K⟩
        · have hm2 : 2 ≤ n - 2 := by omega
          obtain ⟨Z₁, hZ₁⟩ := ih (n - 2) (by omega) hm2
          let Z₂ := hankelCommTuple K 1
          have hZ₂ := rank_commKoszulOp_hankelCommTuple K (by decide : 1 ≤ 1)
          have hsum : n - 2 + 2 = n := by omega
          refine ⟨fun r => (directSumMatTuple Z₁ Z₂ r).submatrix
            (Fin.cast hsum.symm) (Fin.cast hsum.symm), ?_⟩
          rw [rank_commKoszulOp_cast 0 hsum, rank_commKoszulOp_directSum 0 Z₁ Z₂, hZ₁, hZ₂]
          have hmul : (n - 2) * Nat.choose 2 0 + 2 * Nat.choose 2 0 = n * Nat.choose 2 0 := by
            rw [← Nat.add_mul, hsum]
          exact hmul

/-! ### Unimodular `p = 2, n ∈ {4, 5}` Witnesses & Full Rank for All `n ≥ 3` at `p = 2` -/

/-- Entry lookup in a `List (List Int)` matrix, defaulting to `0` out of bounds. -/
private def listMatAt (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0

/-- Construct a `Matrix (Fin m) (Fin n) Int` from a `List (List Int)`. -/
private def matFromList {m n : Nat} (rows : List (List Int)) : Matrix (Fin m) (Fin n) Int :=
  fun i j => listMatAt rows i.1 j.1

/-- Computable partial dot product `∑_{k < len} A_{i, k} * B_{k, j}` on `List (List Int)`. -/
private def dotAux (A B : List (List Int)) (i j : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => dotAux A B i j k + listMatAt A i k * listMatAt B k j

/-- Equivalence between `dotAux` and the Mathlib `Fin` sum. -/
private theorem dotAux_eq_sum (A B : List (List Int)) (i j : Nat) :
    ∀ k : Nat, dotAux A B i j k = ∑ x : Fin k, listMatAt A i x.1 * listMatAt B x.1 j
  | 0 => by simp [dotAux]
  | k + 1 => by
      rw [dotAux, Fin.sum_univ_castSucc, dotAux_eq_sum A B i j k]
      rfl

/-- Computable universal quantifier over `0, …, n - 1`. -/
private def allNat (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allNat P n && P n

/-- Soundness of `allNat`: `allNat P n = true` implies `P i = true` for all `i < n`. -/
private theorem allNat_true {P : Nat → Bool} :
    ∀ {n : Nat}, allNat P n = true → ∀ i : Nat, i < n → P i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
      simp only [allNat, Bool.and_eq_true] at h
      by_cases hEq : i = n
      · subst hEq; exact h.2
      · exact allNat_true h.1 i (by omega)

/-- Computable matrix-product identity check `P * Pinv = I_d` over `ℤ`. -/
private def checkMulEqOne (P Pinv : List (List Int)) (d : Nat) : Bool :=
  allNat (fun i => allNat (fun j =>
    dotAux P Pinv i j d == (if i == j then 1 else 0)) d) d

/-- Soundness of `checkMulEqOne`: if `checkMulEqOne P Pinv d = true`, then
`matFromList P * matFromList Pinv = 1` over `ℤ`. -/
private theorem matFromList_mul_eq_one_of_check {P Pinv : List (List Int)} {d : Nat}
    (h : checkMulEqOne P Pinv d = true) :
    (matFromList (m := d) (n := d) P) * (matFromList (m := d) (n := d) Pinv) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hij := allNat_true (allNat_true h i.1 i.2) j.1 j.2
  have heq : dotAux P Pinv i.1 j.1 d = if i.1 == j.1 then 1 else 0 := beq_iff_eq.mp hij
  rw [dotAux_eq_sum] at heq
  change (∑ x : Fin d, listMatAt P i.1 x.1 * listMatAt Pinv x.1 j.1) = if i = j then 1 else 0
  rw [heq]
  by_cases hEq : i = j
  · subst hEq; simp
  · have hne : i.1 ≠ j.1 := fun hval => hEq (Fin.ext hval)
    simp [hEq, hne]

/-- Computable commutator entry `([A, B])_{i, j}` on `n × n` integer list matrices. -/
private def commEntry (A B : List (List Int)) (n i j : Nat) : Int :=
  dotAux A B i j n - dotAux B A i j n

/-- Explicit `(t, s)` block entry of `commKoszulOp 1` for a `4`-tuple `(A0, A1, A2, A3)` of
`n × n` matrices under canonical lexicographic ordering of `ExtIdx 4 3` and `ExtIdx 4 1`. -/
private def commBlock4Entry (A0 A1 A2 A3 : List (List Int)) (n t s i k : Nat) : Int :=
  match t, s with
  | 0, 0 => commEntry A1 A2 n i k
  | 0, 1 => -commEntry A0 A2 n i k
  | 0, 2 => commEntry A0 A1 n i k
  | 1, 0 => commEntry A1 A3 n i k
  | 1, 1 => -commEntry A0 A3 n i k
  | 1, 3 => commEntry A0 A1 n i k
  | 2, 0 => commEntry A2 A3 n i k
  | 2, 2 => -commEntry A0 A3 n i k
  | 2, 3 => commEntry A0 A2 n i k
  | 3, 1 => commEntry A2 A3 n i k
  | 3, 2 => -commEntry A1 A3 n i k
  | 3, 3 => commEntry A1 A2 n i k
  | _, _ => 0

/-- Computable check that a `4n × 4n` integer list matrix `P` matches the `4 × 4` commutator
block matrix of `(A0, A1, A2, A3)`. -/
private def checkCommBlock4 (A0 A1 A2 A3 P : List (List Int)) (n : Nat) : Bool :=
  allNat (fun t => allNat (fun i => allNat (fun s => allNat (fun k =>
    commBlock4Entry A0 A1 A2 A3 n t s i k == listMatAt P (t * n + i) (s * n + k)) n) 4) n) 4

/-- Lexicographic enumeration `Fin 4 ≃ ExtIdx 4 1`: `{0}, {1}, {2}, {3}`. -/
private def ext41Equiv : Fin 4 ≃ ExtIdx 4 1 where
  toFun
    | ⟨0, _⟩ => ⟨{0}, by decide⟩
    | ⟨1, _⟩ => ⟨{1}, by decide⟩
    | ⟨2, _⟩ => ⟨{2}, by decide⟩
    | ⟨3, _⟩ => ⟨{3}, by decide⟩
  invFun S :=
    if (0 : Fin 4) ∈ S.1 then 0 else if (1 : Fin 4) ∈ S.1 then 1 else
      if (2 : Fin 4) ∈ S.1 then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv S := by
    rcases S with ⟨s, hs⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    apply Subtype.ext
    fin_cases x <;> simp

/-- Lexicographic enumeration `Fin 6 ≃ ExtIdx 4 2`: `{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}`. -/
private def ext42Equiv : Fin 6 ≃ ExtIdx 4 2 where
  toFun
    | ⟨0, _⟩ => ⟨{0, 1}, by decide⟩
    | ⟨1, _⟩ => ⟨{0, 2}, by decide⟩
    | ⟨2, _⟩ => ⟨{0, 3}, by decide⟩
    | ⟨3, _⟩ => ⟨{1, 2}, by decide⟩
    | ⟨4, _⟩ => ⟨{1, 3}, by decide⟩
    | ⟨5, _⟩ => ⟨{2, 3}, by decide⟩
  invFun U :=
    if (0 : Fin 4) ∈ U.1 then
      if (1 : Fin 4) ∈ U.1 then 0 else if (2 : Fin 4) ∈ U.1 then 1 else 2
    else if (1 : Fin 4) ∈ U.1 then
      if (2 : Fin 4) ∈ U.1 then 3 else 4
    else 5
  left_inv i := by fin_cases i <;> decide
  right_inv U := by
    rcases U with ⟨u, hu⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> simp_all <;> decide

/-- Lexicographic enumeration `Fin 4 ≃ ExtIdx 4 3`: `{0,1,2},{0,1,3},{0,2,3},{1,2,3}`. -/
private def ext43Equiv : Fin 4 ≃ ExtIdx 4 3 where
  toFun
    | ⟨0, _⟩ => ⟨{0, 1, 2}, by decide⟩
    | ⟨1, _⟩ => ⟨{0, 1, 3}, by decide⟩
    | ⟨2, _⟩ => ⟨{0, 2, 3}, by decide⟩
    | ⟨3, _⟩ => ⟨{1, 2, 3}, by decide⟩
  invFun T :=
    if (3 : Fin 4) ∉ T.1 then 0 else if (2 : Fin 4) ∉ T.1 then 1 else
      if (1 : Fin 4) ∉ T.1 then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv T := by
    rcases T with ⟨t, ht⟩
    have hc : tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, ht]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have ht_eq : t = ({x} : Finset (Fin 4))ᶜ := by rw [← hx, compl_compl]
    subst ht_eq
    apply Subtype.ext
    fin_cases x <;> simp [Finset.ext_iff] <;> decide

/-- Block-row reindexing `Fin (4 * n) ≃ Fin n × ExtIdx 4 3` ordering by `(T, i)`. -/
private def fin4RowEquiv (n : Nat) : Fin (4 * n) ≃ Fin n × ExtIdx 4 3 where
  toFun idx :=
    let p := finProdFinEquiv.symm idx
    (p.2, ext43Equiv p.1)
  invFun q := finProdFinEquiv (ext43Equiv.symm q.2, q.1)
  left_inv idx := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact finProdFinEquiv.apply_symm_apply idx
  right_inv q := by
    rcases q with ⟨i, T⟩
    simp

/-- Block-column reindexing `Fin (4 * n) ≃ Fin n × ExtIdx 4 1` ordering by `(S, k)`. -/
private def fin4ColEquiv (n : Nat) : Fin (4 * n) ≃ Fin n × ExtIdx 4 1 where
  toFun idx :=
    let p := finProdFinEquiv.symm idx
    (p.2, ext41Equiv p.1)
  invFun q := finProdFinEquiv (ext41Equiv.symm q.2, q.1)
  left_inv idx := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact finProdFinEquiv.apply_symm_apply idx
  right_inv q := by
    rcases q with ⟨k, S⟩
    simp

/-- Integer exterior structure constant for `commKoszulOp 1` at `(t, s, r₁, r₂) ∈ (Fin 4)^4`. -/
private def comm4CoeffInt (t s r₁ r₂ : Fin 4) : Int :=
  ∑ u : Fin 6,
    wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) *
      wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u)

/-- Closed-form lookup table for `wedgeCoeff ℤ r (ext41Equiv s) (ext42Equiv u)`. -/
private def wc12Spec (r s : Fin 4) (u : Fin 6) : Int :=
  match r.1, s.1, u.1 with
  | 0, 1, 0 => 1  | 1, 0, 0 => -1
  | 0, 2, 1 => 1  | 2, 0, 1 => -1
  | 0, 3, 2 => 1  | 3, 0, 2 => -1
  | 1, 2, 3 => 1  | 2, 1, 3 => -1
  | 1, 3, 4 => 1  | 3, 1, 4 => -1
  | 2, 3, 5 => 1  | 3, 2, 5 => -1
  | _, _, _ => 0

/-- Closed-form lookup table for `wedgeCoeff ℤ r (ext42Equiv u) (ext43Equiv t)`. -/
private def wc23Spec (r : Fin 4) (u : Fin 6) (t : Fin 4) : Int :=
  match r.1, u.1, t.1 with
  | 2, 0, 0 => 1  | 1, 1, 0 => -1 | 0, 3, 0 => 1
  | 3, 0, 1 => 1  | 1, 2, 1 => -1 | 0, 4, 1 => 1
  | 3, 1, 2 => 1  | 2, 2, 2 => -1 | 0, 5, 2 => 1
  | 3, 3, 3 => 1  | 2, 4, 3 => -1 | 1, 5, 3 => 1
  | _, _, _ => 0

/-- Verification of `wc12Spec` against `wedgeCoeff ℤ` on all `96` triples `(r, s, u)`. -/
private theorem wc12_eq_spec (r s : Fin 4) (u : Fin 6) :
    wedgeCoeff ℤ r (ext41Equiv s) (ext42Equiv u) = wc12Spec r s u := by
  revert r s u
  decide

/-- Verification of `wc23Spec` against `wedgeCoeff ℤ` on all `96` triples `(r, u, t)`. -/
private theorem wc23_eq_spec (r : Fin 4) (u : Fin 6) (t : Fin 4) :
    wedgeCoeff ℤ r (ext42Equiv u) (ext43Equiv t) = wc23Spec r u t := by
  revert r u t
  decide

/-- Closed-form sign table for `comm4CoeffInt` matching the `4 × 4` block-commutator pattern. -/
private def comm4CoeffSpec (t s r₁ r₂ : Fin 4) : Int :=
  match t.1, s.1, r₁.1, r₂.1 with
  | 0, 0, 1, 2 => 1  | 0, 0, 2, 1 => -1
  | 0, 1, 0, 2 => -1 | 0, 1, 2, 0 => 1
  | 0, 2, 0, 1 => 1  | 0, 2, 1, 0 => -1
  | 1, 0, 1, 3 => 1  | 1, 0, 3, 1 => -1
  | 1, 1, 0, 3 => -1 | 1, 1, 3, 0 => 1
  | 1, 3, 0, 1 => 1  | 1, 3, 1, 0 => -1
  | 2, 0, 2, 3 => 1  | 2, 0, 3, 2 => -1
  | 2, 2, 0, 3 => -1 | 2, 2, 3, 0 => 1
  | 2, 3, 0, 2 => 1  | 2, 3, 2, 0 => -1
  | 3, 1, 2, 3 => 1  | 3, 1, 3, 2 => -1
  | 3, 2, 1, 3 => -1 | 3, 2, 3, 1 => 1
  | 3, 3, 1, 2 => 1  | 3, 3, 2, 1 => -1
  | _, _, _, _ => 0

/-- Verified equality `comm4CoeffInt = comm4CoeffSpec` on all `256` quadruples `(t, s, r₁, r₂)`. -/
private theorem comm4CoeffInt_eq_spec (t s r₁ r₂ : Fin 4) :
    comm4CoeffInt t s r₁ r₂ = comm4CoeffSpec t s r₁ r₂ := by
  unfold comm4CoeffInt
  simp_rw [wc23_eq_spec, wc12_eq_spec]
  revert t s r₁ r₂
  decide

/-- Explicit `4 × 4` commutator-block matrix associated to any `4`-tuple of `n × n` matrices `A`. -/
private def commBlock4Mat {R : Type*} [CommRing R] {n : Nat}
    (A : Fin 4 → Matrix (Fin n) (Fin n) R) (t s : Fin 4) : Matrix (Fin n) (Fin n) R :=
  match t.1, s.1 with
  | 0, 0 => A 1 * A 2 - A 2 * A 1
  | 0, 1 => -(A 0 * A 2 - A 2 * A 0)
  | 0, 2 => A 0 * A 1 - A 1 * A 0
  | 1, 0 => A 1 * A 3 - A 3 * A 1
  | 1, 1 => -(A 0 * A 3 - A 3 * A 0)
  | 1, 3 => A 0 * A 1 - A 1 * A 0
  | 2, 0 => A 2 * A 3 - A 3 * A 2
  | 2, 2 => -(A 0 * A 3 - A 3 * A 0)
  | 2, 3 => A 0 * A 2 - A 2 * A 0
  | 3, 1 => A 2 * A 3 - A 3 * A 2
  | 3, 2 => -(A 1 * A 3 - A 3 * A 1)
  | 3, 3 => A 1 * A 2 - A 2 * A 1
  | _, _ => 0

/-- Helper summing a `4 × 4` table supported on a single antisymmetric pair `(a, b)` vs `(b, a)`. -/
private theorem sum_fin4_antisym {R : Type*} [CommRing R] (f : Fin 4 → Fin 4 → R)
    (a b : Fin 4) (hab : a ≠ b) (c : Fin 4 → Fin 4 → Int)
    (hc : ∀ r₁ r₂ : Fin 4,
      c r₁ r₂ = if r₁ = a ∧ r₂ = b then 1 else if r₁ = b ∧ r₂ = a then -1 else 0) :
    (∑ r₁ : Fin 4, ∑ r₂ : Fin 4, (c r₁ r₂ : R) * f r₁ r₂) = f a b - f b a := by
  simp_rw [hc]
  have h1 : ∀ r₁ : Fin 4,
      (∑ r₂ : Fin 4, ((if r₁ = a ∧ r₂ = b then (1 : Int)
          else if r₁ = b ∧ r₂ = a then -1 else 0 : Int) : R) * f r₁ r₂) =
      (if r₁ = a then f a b else 0) + (if r₁ = b then -f b a else 0) := by
    intro r₁
    by_cases ha : r₁ = a
    · subst ha
      rw [Finset.sum_eq_single b]
      · simp [hab]
      · intro r₂ _ hne; simp [hne, hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    · by_cases hb : r₁ = b
      · subst hb
        rw [Finset.sum_eq_single a]
        · simp [hab.symm]
        · intro r₂ _ hne; simp [hne, hab.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp [ha, hb]
  simp_rw [h1, Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

/-- Evaluates the `4 × 4` sum weighted by `comm4CoeffSpec` directly to `commBlock4Mat`. -/
private theorem sum_comm4CoeffSpec {R : Type*} [CommRing R] {n : Nat}
    (A : Fin 4 → Matrix (Fin n) (Fin n) R) (t s : Fin 4) (i k : Fin n) :
    (∑ r₁ : Fin 4, ∑ r₂ : Fin 4, (comm4CoeffSpec t s r₁ r₂ : R) * (A r₁ * A r₂) i k) =
      commBlock4Mat A t s i k := by
  let f : Fin 4 → Fin 4 → R := fun r₁ r₂ => (A r₁ * A r₂) i k
  change (∑ r₁ : Fin 4, ∑ r₂ : Fin 4, (comm4CoeffSpec t s r₁ r₂ : R) * f r₁ r₂) = _
  have hzero : ∀ (t₀ s₀ : Fin 4), (∀ r₁ r₂ : Fin 4, comm4CoeffSpec t₀ s₀ r₁ r₂ = 0) →
      (∑ r₁ : Fin 4, ∑ r₂ : Fin 4, (comm4CoeffSpec t₀ s₀ r₁ r₂ : R) * f r₁ r₂) = 0 := by
    intro t₀ s₀ hz; simp [hz]
  fin_cases t <;> fin_cases s
  · exact sum_fin4_antisym f 1 2 (by decide) _ (by decide)
  · rw [sum_fin4_antisym f 2 0 (by decide) _ (by decide)]
    change (A 2 * A 0) i k - (A 0 * A 2) i k = -((A 0 * A 2) i k - (A 2 * A 0) i k)
    exact (neg_sub _ _).symm
  · exact sum_fin4_antisym f 0 1 (by decide) _ (by decide)
  · exact hzero 0 3 (by decide)
  · exact sum_fin4_antisym f 1 3 (by decide) _ (by decide)
  · rw [sum_fin4_antisym f 3 0 (by decide) _ (by decide)]
    change (A 3 * A 0) i k - (A 0 * A 3) i k = -((A 0 * A 3) i k - (A 3 * A 0) i k)
    exact (neg_sub _ _).symm
  · exact hzero 1 2 (by decide)
  · exact sum_fin4_antisym f 0 1 (by decide) _ (by decide)
  · exact sum_fin4_antisym f 2 3 (by decide) _ (by decide)
  · exact hzero 2 1 (by decide)
  · rw [sum_fin4_antisym f 3 0 (by decide) _ (by decide)]
    change (A 3 * A 0) i k - (A 0 * A 3) i k = -((A 0 * A 3) i k - (A 3 * A 0) i k)
    exact (neg_sub _ _).symm
  · exact sum_fin4_antisym f 0 2 (by decide) _ (by decide)
  · exact hzero 3 0 (by decide)
  · exact sum_fin4_antisym f 2 3 (by decide) _ (by decide)
  · rw [sum_fin4_antisym f 3 1 (by decide) _ (by decide)]
    change (A 3 * A 1) i k - (A 1 * A 3) i k = -((A 1 * A 3) i k - (A 3 * A 1) i k)
    exact (neg_sub _ _).symm
  · exact sum_fin4_antisym f 1 2 (by decide) _ (by decide)

/-- Exact identification of `commKoszulOp 1 A` at `(i, ext43Equiv t), (k, ext41Equiv s)` with
`commBlock4Mat A t s i k` over every commutative ring `R`. -/
private theorem commKoszulOp_four_one_entry {R : Type*} [CommRing R] {n : Nat}
    (A : Fin 4 → Matrix (Fin n) (Fin n) R) (t s : Fin 4) (i k : Fin n) :
    commKoszulOp 1 A (i, ext43Equiv t) (k, ext41Equiv s) = commBlock4Mat A t s i k := by
  have hcast1 : ∀ (r : Fin 4) (S : ExtIdx 4 1) (U : ExtIdx 4 2),
      wedgeCoeff R r S U = (wedgeCoeff ℤ r S U : R) := by
    intro r S U; simp only [wedgeCoeff, wedgeSign]; split_ifs <;> simp
  have hcast2 : ∀ (r : Fin 4) (U : ExtIdx 4 2) (T : ExtIdx 4 3),
      wedgeCoeff R r U T = (wedgeCoeff ℤ r U T : R) := by
    intro r U T; simp only [wedgeCoeff, wedgeSign]; split_ifs <;> simp
  simp only [commKoszulOp, Matrix.mul_apply, Fintype.sum_prod_type]
  have hreord :
      (∑ j : Fin n, ∑ U : ExtIdx 4 2,
        matTupleKoszulBlock 2 A (i, ext43Equiv t) (j, U) *
          matTupleKoszulBlock 1 A (j, U) (k, ext41Equiv s)) =
      ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
        (comm4CoeffInt t s r₁ r₂ : R) * (A r₁ * A r₂) i k := by
    calc
      (∑ j : Fin n, ∑ U : ExtIdx 4 2,
          matTupleKoszulBlock 2 A (i, ext43Equiv t) (j, U) *
            matTupleKoszulBlock 1 A (j, U) (k, ext41Equiv s))
          = ∑ j : Fin n, ∑ u : Fin 6,
              (∑ r₁ : Fin 4, A r₁ i j * (wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) : R)) *
              (∑ r₂ : Fin 4, A r₂ j k * (wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u) : R)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Equiv.sum_comp ext42Equiv]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [matTupleKoszulBlock, hcast1, hcast2]
      _ = ∑ j : Fin n, ∑ u : Fin 6, ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
            ((wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) *
              wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u) : ℤ) : R) *
            (A r₁ i j * A r₂ j k) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => by push_cast; ring
      _ = ∑ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ j : Fin n, ∑ u : Fin 6,
            ((wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) *
              wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u) : ℤ) : R) *
            (A r₁ i j * A r₂ j k) := by
            rw [Finset.sum_comm]
            trans (∑ u : Fin 6, ∑ r₁ : Fin 4, ∑ j : Fin n, ∑ r₂ : Fin 4,
              ((wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) *
                wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u) : ℤ) : R) *
              (A r₁ i j * A r₂ j k))
            · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            trans (∑ u : Fin 6, ∑ r₂ : Fin 4, ∑ j : Fin n,
              ((wedgeCoeff ℤ r₁ (ext42Equiv u) (ext43Equiv t) *
                wedgeCoeff ℤ r₂ (ext41Equiv s) (ext42Equiv u) : ℤ) : R) *
              (A r₁ i j * A r₂ j k))
            · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_comm
      _ = ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
            (comm4CoeffInt t s r₁ r₂ : R) * (A r₁ * A r₂) i k := by
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
            simp only [comm4CoeffInt, Int.cast_sum, Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  rw [hreord]
  simp_rw [comm4CoeffInt_eq_spec]
  exact sum_comm4CoeffSpec A t s i k

/-- Full-rank certificate for any `4`-tuple of `n × n` integer list matrices passing
`checkCommBlock4` and `checkMulEqOne`, valid over **every** field `K` (characteristic-free). -/
private theorem rank_commKoszulOp_of_p2_cert (K : Type*) [Field K] {n : Nat}
    (A0 A1 A2 A3 P Pinv : List (List Int))
    (hcomm : checkCommBlock4 A0 A1 A2 A3 P n = true)
    (hinv : checkMulEqOne P Pinv (4 * n) = true) :
    let tuple : Fin 4 → Matrix (Fin n) (Fin n) K := fun r =>
      (match r.1 with
        | 0 => matFromList A0
        | 1 => matFromList A1
        | 2 => matFromList A2
        | _ => matFromList A3).map (Int.castRingHom K)
    (commKoszulOp 1 tuple).rank = n * Nat.choose 4 1 := by
  intro tuple
  have hP_eq :
      (commKoszulOp 1 tuple).submatrix (fin4RowEquiv n) (fin4ColEquiv n) =
        (matFromList (m := 4 * n) (n := 4 * n) P).map (Int.castRingHom K) := by
    ext row col
    simp only [Matrix.submatrix_apply, fin4RowEquiv, fin4ColEquiv, Equiv.coe_fn_mk,
      Matrix.map_apply]
    rw [commKoszulOp_four_one_entry]
    set pR := finProdFinEquiv.symm row
    set pC := finProdFinEquiv.symm col
    have hrow_val : row.1 = pR.1.1 * n + pR.2.1 := (Nat.div_add_mod' row.1 n).symm
    have hcol_val : col.1 = pC.1.1 * n + pC.2.1 := (Nat.div_add_mod' col.1 n).symm
    have hchk := allNat_true (allNat_true (allNat_true (allNat_true hcomm pR.1.1 pR.1.2)
      pR.2.1 pR.2.2) pC.1.1 pC.1.2) pC.2.1 pC.2.2
    have hZ : commBlock4Entry A0 A1 A2 A3 n pR.1.1 pC.1.1 pR.2.1 pC.2.1 =
        listMatAt P (pR.1.1 * n + pR.2.1) (pC.1.1 * n + pC.2.1) := beq_iff_eq.mp hchk
    change commBlock4Mat tuple pR.1 pC.1 pR.2 pC.2 = (listMatAt P row.1 col.1 : K)
    rw [hrow_val, hcol_val, ← hZ]
    have hmul_cast : ∀ (X Y : List (List Int)) (a b : Fin n),
        ((matFromList (m := n) (n := n) X).map (Int.cast : ℤ → K) *
          (matFromList (m := n) (n := n) Y).map (Int.cast : ℤ → K)) a b -
         ((matFromList (m := n) (n := n) Y).map (Int.cast : ℤ → K) *
          (matFromList (m := n) (n := n) X).map (Int.cast : ℤ → K)) a b =
        (commEntry X Y n a.1 b.1 : K) := by
      intro X Y a b
      simp only [commEntry, dotAux_eq_sum, Matrix.mul_apply, Matrix.map_apply,
        matFromList, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    have h0 : tuple 0 = (matFromList A0).map (Int.cast : ℤ → K) := rfl
    have h1 : tuple 1 = (matFromList A1).map (Int.cast : ℤ → K) := rfl
    have h2 : tuple 2 = (matFromList A2).map (Int.cast : ℤ → K) := rfl
    have h3 : tuple 3 = (matFromList A3).map (Int.cast : ℤ → K) := rfl
    rcases pR with ⟨t, i⟩
    rcases pC with ⟨s, k⟩
    fin_cases t <;> fin_cases s <;>
      simp [commBlock4Mat, commBlock4Entry, Matrix.sub_apply, Matrix.neg_apply,
        h0, h1, h2, h3, hmul_cast]
  have hmulZ : (matFromList (m := 4 * n) (n := 4 * n) P) *
      (matFromList (m := 4 * n) (n := 4 * n) Pinv) = 1 :=
    matFromList_mul_eq_one_of_check hinv
  have hmulK :
      (matFromList (m := 4 * n) (n := 4 * n) P).map (Int.castRingHom K) *
      (matFromList (m := 4 * n) (n := 4 * n) Pinv).map (Int.castRingHom K) = 1 := by
    rw [← Matrix.map_mul, hmulZ, Matrix.map_one (Int.castRingHom K) (map_zero _) (map_one _)]
  have hdet : ((matFromList (m := 4 * n) (n := 4 * n) P).map (Int.castRingHom K)).det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmulK
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  rw [← rank_submatrix_equiv _ (fin4RowEquiv n) (fin4ColEquiv n), hP_eq,
    Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hc41 : Nat.choose 4 1 = 4 := by decide
  rw [hc41, mul_comm]

/-- First `4 × 4` binary matrix of the unimodular `p = 2, n = 4` witness. -/
private def p2Wit4A0 : List (List Int) := [
  [0, 1, 0, 0],
  [1, 1, 0, 0],
  [0, 0, 0, 0],
  [0, 0, 1, 0]]

/-- Second `4 × 4` binary matrix of the unimodular `p = 2, n = 4` witness. -/
private def p2Wit4A1 : List (List Int) := [
  [0, 0, 0, 1],
  [0, 0, 0, 0],
  [0, 1, 0, 0],
  [1, 1, 0, 0]]

/-- Third `4 × 4` binary matrix of the unimodular `p = 2, n = 4` witness. -/
private def p2Wit4A2 : List (List Int) := [
  [0, 0, 1, 0],
  [0, 0, 0, 1],
  [0, 0, 0, 0],
  [1, 1, 0, 0]]

/-- Fourth `4 × 4` binary matrix of the unimodular `p = 2, n = 4` witness. -/
private def p2Wit4A3 : List (List Int) := [
  [0, 0, 0, 0],
  [0, 0, 0, 0],
  [0, 1, 1, 1],
  [0, 0, 0, 1]]

/-- Explicit `16 × 16` commutator-Koszul matrix `P` for `p = 2, n = 4` (`det P = 1`). -/
private def p2Wit4P : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 2, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [-1, -2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0],
  [-1, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [-1, -1, 0, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -2, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0],
  [0, 0, 0, 0, -1, -1, 0, -1, 1, 2, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0]]

/-- Explicit `16 × 16` integer inverse `P⁻¹` of `p2Wit4P`. -/
private def p2Wit4Pinv : List (List Int) := [
  [2, 0, 2, -1, -1, -1, 0, -1, 1, 0, 2, 0, 0, 1, 0, -1],
  [-1, 0, 0, -1, -1, -1, 1, -2, 1, -1, -1, 1, -1, -1, 1, -1],
  [1, 0, 0, 1, 1, 1, -1, 2, 0, 0, 1, -1, 1, 1, -1, 1],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, -1, -2, -1, 2, 0, 3, 1, -1, 1, 1, -1, -1],
  [-1, 0, 0, 0, 0, 0, 1, -2, 0, -1, -1, 1, -1, -1, 1, 0],
  [0, 0, 2, -2, -1, 0, 2, -3, 2, -3, 0, 1, -1, -1, 1, -1],
  [0, 0, -1, 1, 1, 1, -1, 2, -1, 1, 0, -1, 1, 1, -1, 1],
  [0, 0, 0, -1, 0, 0, 1, -2, 1, -1, 0, 1, -1, -1, 0, 0],
  [0, 0, -1, 1, 0, -1, -1, 2, -1, 2, 0, -1, 1, 1, 0, 0],
  [1, 0, 3, -2, -2, -2, 1, -3, 2, -1, 2, 1, -1, 0, 1, -2],
  [1, 1, 1, -1, -1, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, -1],
  [2, 1, 0, 0, -1, -2, -2, 2, 0, 3, 2, -1, 2, 2, -1, -1],
  [-2, -1, -1, 1, 2, 3, 1, 0, -1, -2, -2, 0, -1, -2, 0, 2],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Kernel-checked commutator match for the `p = 2, n = 4` witness. -/
private theorem p2Wit4_comm_ok :
    checkCommBlock4 p2Wit4A0 p2Wit4A1 p2Wit4A2 p2Wit4A3 p2Wit4P 4 = true := by
  decide

/-- Kernel-checked `16 × 16` unimodular inverse identity `p2Wit4P * p2Wit4Pinv = I₁₆`. -/
private theorem p2Wit4_inv_ok :
    checkMulEqOne p2Wit4P p2Wit4Pinv 16 = true := by
  decide

/-- First `5 × 5` binary matrix of the unimodular `p = 2, n = 5` witness. -/
private def p2Wit5A0 : List (List Int) := [
  [0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0],
  [1, 0, 0, 1, 0]]

/-- Second `5 × 5` binary matrix of the unimodular `p = 2, n = 5` witness. -/
private def p2Wit5A1 : List (List Int) := [
  [1, 0, 1, 0, 0],
  [0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1]]

/-- Third `5 × 5` binary matrix of the unimodular `p = 2, n = 5` witness. -/
private def p2Wit5A2 : List (List Int) := [
  [0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1],
  [1, 1, 0, 0, 0]]

/-- Fourth `5 × 5` binary matrix of the unimodular `p = 2, n = 5` witness. -/
private def p2Wit5A3 : List (List Int) := [
  [0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0],
  [1, 0, 1, 0, 0]]

/-- Explicit `20 × 20` commutator-Koszul matrix `P` for `p = 2, n = 5` (`det P = 1`). -/
private def p2Wit5P : List (List Int) := [
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, -1]]

/-- Explicit `20 × 20` integer inverse `P⁻¹` of `p2Wit5P`. -/
private def p2Wit5Pinv : List (List Int) := [
  [0, 2, 3, -2, -1, -2, -3, 3, -2, 1, -2, -5, 4, 2, 0, -2, 2, 1, -2, 0],
  [0, -1, -1, 0, 1, 0, 2, -1, 1, -1, 0, 2, -1, -1, 0, 1, 0, -1, 0, 0],
  [0, -1, -2, 2, 0, 2, 2, -2, 1, -1, 2, 4, -4, -1, 0, 2, -2, -1, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 0, 1, -1, 0, -1, -1, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [-1, -1, -3, 3, 0, 3, 1, -1, 0, -1, 3, 3, -5, 0, 0, 2, -3, -1, 3, 0],
  [0, 0, 0, 0, 0, -1, -1, 2, -2, 0, 0, -2, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, -1, 0, -1, -1, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, -1, 0, -1, 1, 0, -1, 0, 1, 1, -1, -1, 0],
  [0, 0, 1, -1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 0, 0, -2, 2, 0, 0, 1, -3, 1, 2, 0, -1, -2, 1, 1, 1],
  [0, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1, -1, 1, 0, 0, -1, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, -2, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, -3, 3, 0, 3, 1, -2, 2, -1, 3, 2, -4, 0, 1, 1, -3, -1, 3, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, -2, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -2, 1, 1, 0, -1, -1, 1, 0, 0]]

/-- Kernel-checked commutator match for the `p = 2, n = 5` witness. -/
private theorem p2Wit5_comm_ok :
    checkCommBlock4 p2Wit5A0 p2Wit5A1 p2Wit5A2 p2Wit5A3 p2Wit5P 5 = true := by
  decide

/-- Kernel-checked `20 × 20` unimodular inverse identity `p2Wit5P * p2Wit5Pinv = I₂₀`. -/
private theorem p2Wit5_inv_ok :
    checkMulEqOne p2Wit5P p2Wit5Pinv 20 = true := by
  decide

/-- **Full-Rank `p = 2` Commutator-Koszul Witness for ALL `n ≥ 3` (Every Field `K`):**
Direct sums of `n = 3` (`hankelCommTuple K 2`), `n = 4` (`p2Wit4`), and `n = 5` (`p2Wit5`)
yield exact full commutator-Koszul rank `n * Nat.choose 4 1 = 4 * n` over **every** field `K`
for every `n ≥ 3`. -/
theorem exists_fullRank_commKoszul_p2 (K : Type*) [Field K] :
    ∀ {n : Nat}, 3 ≤ n →
      ∃ Z : Fin 4 → Matrix (Fin n) (Fin n) K, (commKoszulOp 1 Z).rank = n * Nat.choose 4 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h3 : n = 3
      · subst h3
        exact ⟨hankelCommTuple K 2, rank_commKoszulOp_hankelCommTuple K (by decide : 1 ≤ 2)⟩
      · by_cases h4 : n = 4
        · subst h4
          exact ⟨_, rank_commKoszulOp_of_p2_cert K p2Wit4A0 p2Wit4A1 p2Wit4A2 p2Wit4A3
            p2Wit4P p2Wit4Pinv p2Wit4_comm_ok p2Wit4_inv_ok⟩
        · by_cases h5 : n = 5
          · subst h5
            exact ⟨_, rank_commKoszulOp_of_p2_cert K p2Wit5A0 p2Wit5A1 p2Wit5A2 p2Wit5A3
              p2Wit5P p2Wit5Pinv p2Wit5_comm_ok p2Wit5_inv_ok⟩
          · have hm3 : 3 ≤ n - 3 := by omega
            obtain ⟨Z₁, hZ₁⟩ := ih (n - 3) (by omega) hm3
            let Z₂ := hankelCommTuple K 2
            have hZ₂ := rank_commKoszulOp_hankelCommTuple K (by decide : 1 ≤ 2)
            have hsum : n - 3 + 3 = n := by omega
            refine ⟨fun r => (directSumMatTuple Z₁ Z₂ r).submatrix
              (Fin.cast hsum.symm) (Fin.cast hsum.symm), ?_⟩
            rw [rank_commKoszulOp_cast 1 hsum, rank_commKoszulOp_directSum 1 Z₁ Z₂, hZ₁, hZ₂]
            have hmul : (n - 3) * Nat.choose 4 1 + 3 * Nat.choose 4 1 = n * Nat.choose 4 1 := by
              rw [← Nat.add_mul, hsum]
            exact hmul

/-! ## Section 2: Landsberg (2014) Exact Matrix-Multiplication Rank Lower Bounds -/

/-- Binomial identity `(p + 1) * Nat.choose (2 * p) (p - 1) = p * Nat.choose (2 * p) p` for
every `1 ≤ p`. -/
theorem choose_two_mul_pred_mul {p : Nat} (hp : 1 ≤ p) :
    (p + 1) * Nat.choose (2 * p) (p - 1) = p * Nat.choose (2 * p) p := by
  have h := Nat.choose_succ_right_eq (2 * p) (p - 1)
  have h1 : p - 1 + 1 = p := by omega
  have h2 : 2 * p - (p - 1) = p + 1 := by omega
  rw [h1, h2] at h
  linarith

/-- **Master Rectangular Substitution + Commutator-Koszul Inequality
(`landsberg14_rect_exact_rank_of_commKoszul`):**
Over any infinite field `K`, for any `1 ≤ p`, `1 ≤ w`, and any `2p`-tuple
`Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K` with `t ≤ (commKoszulOp (p - 1) Z).rank`,
the exact bilinear tensor rank `r := bilinearRank (matMulTensor K n n w)` satisfies
`w * (n * C(2p, p) + t) + n * n * C(2p, p) ≤ (r + n + 2 * p * t) * C(2p, p)`. -/
theorem landsberg14_rect_exact_rank_of_commKoszul {K : Type*} [Field K] [Infinite K]
    {n w p t : Nat} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K)
    (ht : t ≤ (commKoszulOp (p - 1) Z).rank) :
    w * (n * Nat.choose (2 * p) p + t) + n * n * Nat.choose (2 * p) p ≤
      (bilinearRank (matMulTensor K n n w) + n + 2 * p * t) * Nat.choose (2 * p) p := by
  obtain ⟨D⟩ := hasBilinearDecomp_bilinearRank (matMulTensor K n n w)
  obtain ⟨ι, X, hX_span, hdual⟩ := matMul_exists_dualBasis_of_decomp hw D
  obtain ⟨S, A, hS_card, hA_span, hrank_A⟩ :=
    exists_sparse_koszulTuple_of_commKoszul_rank (k := p - 1) (t := t) X hX_span Z ht
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at hrank_A
  have hcomb := matMul_subst_plus_koszul_lb (by omega : 1 ≤ 2 * p + 1) p D ι X hdual S A hA_span
  have hsub1 : 2 * p + 1 - 1 = 2 * p := by omega
  rw [hsub1] at hcomb
  have hS_le_nn : S.card ≤ n * n := by
    simpa using Finset.card_le_univ S
  have hnn_split : (n * n - S.card) * Nat.choose (2 * p) p + S.card * Nat.choose (2 * p) p =
      n * n * Nat.choose (2 * p) p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS_le_nn]
  have hstep1 :
      w * (matTupleKoszulBlock p A).rank + n * n * Nat.choose (2 * p) p ≤
        (bilinearRank (matMulTensor K n n w) + S.card) * Nat.choose (2 * p) p := by
    rw [Nat.add_mul, ← hnn_split]
    linarith [hcomb.2]
  have hstep2 : w * (n * Nat.choose (2 * p) p + t) ≤ w * (matTupleKoszulBlock p A).rank :=
    Nat.mul_le_mul_left w hrank_A
  have hstep3 :
      (bilinearRank (matMulTensor K n n w) + S.card) * Nat.choose (2 * p) p ≤
        (bilinearRank (matMulTensor K n n w) + n + 2 * p * t) * Nat.choose (2 * p) p :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Landsberg (2014) Theorem 1.1 (Exact Form Given Any Full-Rank `commKoszulOp` Tuple):**
Over any infinite field `K`, for any `1 ≤ p`, `1 ≤ w`, and any `2p`-tuple `Z` of `n × n` matrices
with `n * Nat.choose (2 * p) (p - 1) ≤ (commKoszulOp (p - 1) Z).rank`:
1. Rectangular `Nat`-scaled bound:
   `w * n * (2 * p + 1) + n * n * (p + 1) ≤
      (p + 1) * (bilinearRank (matMulTensor K n n w) + n + 2 * p * n * C(2p, p - 1))`;
2. Square `Nat`-scaled bound (`w = n`):
   `(3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) + (1 + 2 * p * C(2p, p - 1)) * n)`;
3. Square rational form (`w = n`):
   `(3 - 1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 - (1 + 2 * (p : ℚ) * (C(2p, p - 1) : ℚ)) * (n : ℚ) ≤
      (bilinearRank (matMulTensor K n n n) : ℚ)`. -/
theorem landsberg14_exact_rank_lb_of_fullRank {K : Type*} [Field K] [Infinite K]
    {n w p : Nat} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K)
    (hfull : n * Nat.choose (2 * p) (p - 1) ≤ (commKoszulOp (p - 1) Z).rank) :
    w * n * (2 * p + 1) + n * n * (p + 1) ≤
      (p + 1) * (bilinearRank (matMulTensor K n n w) +
        n + 2 * p * n * Nat.choose (2 * p) (p - 1)) := by
  have hraw := landsberg14_rect_exact_rank_of_commKoszul hp hw Z hfull
  have hmul := Nat.mul_le_mul_left (p + 1) hraw
  have hbin := choose_two_mul_pred_mul hp
  have hc_pos : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  have hlhs :
      (p + 1) * (w * (n * Nat.choose (2 * p) p + n * Nat.choose (2 * p) (p - 1)) +
        n * n * Nat.choose (2 * p) p) =
      (w * n * (2 * p + 1) + n * n * (p + 1)) * Nat.choose (2 * p) p := by
    calc
      (p + 1) * (w * (n * Nat.choose (2 * p) p + n * Nat.choose (2 * p) (p - 1)) +
          n * n * Nat.choose (2 * p) p)
          = w * n * (p + 1) * Nat.choose (2 * p) p +
            w * n * ((p + 1) * Nat.choose (2 * p) (p - 1)) +
            n * n * (p + 1) * Nat.choose (2 * p) p := by ring
      _ = w * n * (p + 1) * Nat.choose (2 * p) p +
            w * n * (p * Nat.choose (2 * p) p) +
            n * n * (p + 1) * Nat.choose (2 * p) p := by rw [hbin]
      _ = (w * n * (2 * p + 1) + n * n * (p + 1)) * Nat.choose (2 * p) p := by ring
  have hrhs :
      (p + 1) * ((bilinearRank (matMulTensor K n n w) + n +
          2 * p * (n * Nat.choose (2 * p) (p - 1))) * Nat.choose (2 * p) p) =
      ((p + 1) * (bilinearRank (matMulTensor K n n w) + n +
          2 * p * n * Nat.choose (2 * p) (p - 1))) * Nat.choose (2 * p) p := by
    ring
  rw [hlhs, hrhs] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hc_pos

/-- Exact rational form of Landsberg (2014) Theorem 1.1,
`landsberg14BoundRat p n = (3 - 1 / (p + 1)) n² - (1 + 2p · C(2p, p - 1)) n`. -/
def landsberg14BoundRat (p n : Nat) : ℚ :=
  (3 - 1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 -
    (1 + 2 * (p : ℚ) * (Nat.choose (2 * p) (p - 1) : ℚ)) * (n : ℚ)

/-- Bläser (1999) exact matrix-multiplication rank lower-bound function `(5/2) n² - 3n`. -/
def blaser99BoundRat (n : Nat) : ℚ :=
  (5 / 2 : ℚ) * (n : ℚ) ^ 2 - 3 * (n : ℚ)

/-- At `p = 1`, `landsberg14BoundRat 1 n` coincides identically with Bläser's `blaser99BoundRat n`. -/
theorem landsberg14BoundRat_one (n : Nat) :
    landsberg14BoundRat 1 n = blaser99BoundRat n := by
  unfold landsberg14BoundRat blaser99BoundRat
  have hc : Nat.choose 2 0 = 1 := by decide
  rw [show 2 * 1 = 2 by rfl, show 1 - 1 = 0 by rfl, hc]
  push_cast
  ring

/-- At `p = 2`, `landsberg14BoundRat 2 n = (8 / 3) n² - 17 n`. -/
theorem landsberg14BoundRat_two (n : Nat) :
    landsberg14BoundRat 2 n = (8 / 3 : ℚ) * (n : ℚ) ^ 2 - 17 * (n : ℚ) := by
  unfold landsberg14BoundRat
  have hc : Nat.choose 4 1 = 4 := by decide
  rw [show 2 * 2 = 4 by rfl, show 2 - 1 = 1 by rfl, hc]
  push_cast
  ring

/-- Helper converting the `Nat`-scaled inequality
`(3 * p + 2) * n ^ 2 ≤ (p + 1) * (r + C * n)` into the rational inequality
`(3 - 1 / (p + 1)) * n ^ 2 - C * n ≤ r`. -/
private theorem rat_lb_of_nat_scaled {p n r C : Nat}
    (h : (3 * p + 2) * n ^ 2 ≤ (p + 1) * (r + C * n)) :
    (3 - 1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 - (C : ℚ) * (n : ℚ) ≤ (r : ℚ) := by
  have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hp1_ne : ((p : ℚ) + 1) ≠ 0 := ne_of_gt hp1_pos
  have hq : ((3 * (p : ℚ) + 2) * (n : ℚ) ^ 2) ≤ ((p : ℚ) + 1) * ((r : ℚ) + (C : ℚ) * (n : ℚ)) := by
    exact_mod_cast h
  have hdiv : ((3 * (p : ℚ) + 2) * (n : ℚ) ^ 2) / ((p : ℚ) + 1) ≤ (r : ℚ) + (C : ℚ) * (n : ℚ) := by
    rw [div_le_iff₀ hp1_pos]
    linarith
  have hrewrite :
      ((3 * (p : ℚ) + 2) * (n : ℚ) ^ 2) / ((p : ℚ) + 1) =
        (3 - 1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 := by
    field_simp [hp1_ne]
    ring
  linarith

/-- Square specialization of `landsberg14_exact_rank_lb_of_fullRank` in both `Nat`-scaled and
rational `landsberg14BoundRat` forms. -/
theorem landsberg14_square_exact_rank_lb_of_fullRank {K : Type*} [Field K] [Infinite K]
    {n p : Nat} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (Z : Fin (2 * p) → Matrix (Fin n) (Fin n) K)
    (hfull : n * Nat.choose (2 * p) (p - 1) ≤ (commKoszulOp (p - 1) Z).rank) :
    (3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) +
        (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n) ∧
    landsberg14BoundRat p n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  have hrect := landsberg14_exact_rank_lb_of_fullRank hp hn Z hfull
  have hnat : (3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) +
        (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n) := by
    have hlhs : n * n * (2 * p + 1) + n * n * (p + 1) = (3 * p + 2) * n ^ 2 := by ring
    have hrhs : bilinearRank (matMulTensor K n n n) + n +
        2 * p * n * Nat.choose (2 * p) (p - 1) =
        bilinearRank (matMulTensor K n n n) +
          (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n := by ring
    rwa [hlhs, hrhs] at hrect
  refine ⟨hnat, ?_⟩
  have hrat := rat_lb_of_nat_scaled hnat
  unfold landsberg14BoundRat
  simpa [Nat.cast_add, Nat.cast_mul] using hrat

/-- **Landsberg (2014) Theorem 1.1 Whenever `(p + 1) ∣ n` (Unconditional Over Every Infinite Field):**
For every infinite field `K`, every `1 ≤ p`, and every `1 ≤ n` with `(p + 1) ∣ n`, both the exact
`Nat`-scaled bound and `landsberg14BoundRat p n ≤ bilinearRank (matMulTensor K n n n)` hold
unconditionally. -/
theorem landsberg14_exact_rank_lb_of_dvd (K : Type*) [Field K] [Infinite K]
    {p n : Nat} (hp : 1 ≤ p) (hn : 1 ≤ n) (hdvd : (p + 1) ∣ n) :
    (3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) +
        (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n) ∧
    landsberg14BoundRat p n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  obtain ⟨Z, hZ⟩ := exists_fullRank_commKoszul_of_dvd K hp hdvd
  exact landsberg14_square_exact_rank_lb_of_fullRank hp hn Z (le_of_eq hZ.symm)

/-- **Bläser (1999) / Landsberg `p = 1` Corollary (`5/2 n² - 3n` for ALL `n ≥ 2`):**
Over every infinite field `K` and for every `n ≥ 2`,
`5 * n ^ 2 ≤ 2 * (bilinearRank (matMulTensor K n n n) + 3 * n)` and
`(5 / 2) n² - 3n ≤ bilinearRank (matMulTensor K n n n)`. -/
theorem landsberg14_p1_blaser_lb (K : Type*) [Field K] [Infinite K] {n : Nat} (hn : 2 ≤ n) :
    5 * n ^ 2 ≤ 2 * (bilinearRank (matMulTensor K n n n) + 3 * n) ∧
    blaser99BoundRat n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  obtain ⟨Z, hZ⟩ := exists_fullRank_commKoszul_p1 K hn
  have h := landsberg14_square_exact_rank_lb_of_fullRank (by decide : 1 ≤ 1) (by omega : 1 ≤ n)
    Z (le_of_eq hZ.symm)
  rw [landsberg14BoundRat_one] at h
  have hc : 1 + 2 * 1 * Nat.choose (2 * 1) (1 - 1) = 3 := by decide
  rw [hc] at h
  exact h

/-- **Landsberg (2014) `p = 2` Unconditional Theorem (`(8/3) n² - 17n` for ALL `n ≥ 3`):**
Over every infinite field `K` (including `ℂ` and every characteristic-`0` algebraically closed
field) and for **every** `n ≥ 3` (no divisibility hypothesis on `n`):
1. `8 * n ^ 2 ≤ 3 * (bilinearRank (matMulTensor K n n n) + 17 * n)`; and
2. `landsberg14BoundRat 2 n = (8 / 3) n² - 17n ≤ bilinearRank (matMulTensor K n n n)`. -/
theorem landsberg14_p2_eight_thirds_lb (K : Type*) [Field K] [Infinite K] {n : Nat} (hn : 3 ≤ n) :
    8 * n ^ 2 ≤ 3 * (bilinearRank (matMulTensor K n n n) + 17 * n) ∧
    landsberg14BoundRat 2 n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  obtain ⟨Z, hZ⟩ := exists_fullRank_commKoszul_p2 K hn
  have h := landsberg14_square_exact_rank_lb_of_fullRank (by decide : 1 ≤ 2) (by omega : 1 ≤ n)
    Z (le_of_eq hZ.symm)
  have hc : 1 + 2 * 2 * Nat.choose (2 * 2) (2 - 1) = 17 := by decide
  rw [hc] at h
  exact h

/-- **Unconditional General-`(p, n)` Landsberg (2014) Exact Rank Lower Bound (No Divisibility
Hypothesis):**
Over every infinite field `K` and for **every** `1 ≤ p`, `1 ≤ n`:
1. `(3 * p + 2) * n ^ 2 ≤ (p + 1) * (bilinearRank (matMulTensor K n n n) +
      (1 + p + 2 * p * C(2p, p - 1)) * n)`; and
2. `(3 - 1 / (p + 1)) n² - (1 + p + 2p · C(2p, p - 1)) n ≤ bilinearRank (matMulTensor K n n n)`. -/
theorem landsberg14_general_unconditional_lb (K : Type*) [Field K] [Infinite K]
    {p n : Nat} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) +
        (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) * n) ∧
    (3 - 1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 -
      (1 + (p : ℚ) + 2 * (p : ℚ) * (Nat.choose (2 * p) (p - 1) : ℚ)) * (n : ℚ) ≤
      (bilinearRank (matMulTensor K n n n) : ℚ) := by
  obtain ⟨Z, hZ⟩ := exists_commKoszul_general_rem K (n := n) hp
  set rem := n % (p + 1)
  have hrem_le_n : rem ≤ n := Nat.mod_le n (p + 1)
  have hrem_le_p : rem ≤ p := Nat.lt_succ_iff.mp (Nat.mod_lt n (Nat.succ_pos p))
  have hraw := landsberg14_rect_exact_rank_of_commKoszul (w := n) hp hn Z (le_of_eq hZ.symm)
  have hmul := Nat.mul_le_mul_left (p + 1) hraw
  have hbin := choose_two_mul_pred_mul hp
  have hc_pos : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  have hlhs :
      (p + 1) * (n * (n * Nat.choose (2 * p) p + (n - rem) * Nat.choose (2 * p) (p - 1)) +
        n * n * Nat.choose (2 * p) p) =
      (n * n * (p + 1) + n * (n - rem) * p + n * n * (p + 1)) * Nat.choose (2 * p) p := by
    calc
      (p + 1) * (n * (n * Nat.choose (2 * p) p + (n - rem) * Nat.choose (2 * p) (p - 1)) +
          n * n * Nat.choose (2 * p) p)
          = n * n * (p + 1) * Nat.choose (2 * p) p +
            n * (n - rem) * ((p + 1) * Nat.choose (2 * p) (p - 1)) +
            n * n * (p + 1) * Nat.choose (2 * p) p := by ring
      _ = n * n * (p + 1) * Nat.choose (2 * p) p +
            n * (n - rem) * (p * Nat.choose (2 * p) p) +
            n * n * (p + 1) * Nat.choose (2 * p) p := by rw [hbin]
      _ = (n * n * (p + 1) + n * (n - rem) * p + n * n * (p + 1)) * Nat.choose (2 * p) p := by ring
  have hrhs :
      (p + 1) * ((bilinearRank (matMulTensor K n n n) + n +
          2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1))) * Nat.choose (2 * p) p) =
      ((p + 1) * (bilinearRank (matMulTensor K n n n) + n +
          2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1)))) * Nat.choose (2 * p) p := by
    ring
  rw [hlhs, hrhs] at hmul
  have hcancel := Nat.le_of_mul_le_mul_right hmul hc_pos
  have hrem_split : n * (n - rem) * p + n * rem * p = n * n * p := by
    calc
      n * (n - rem) * p + n * rem * p = n * ((n - rem) + rem) * p := by ring
      _ = n * n * p := by rw [Nat.sub_add_cancel hrem_le_n]
  have hrem_pad : n * rem * p ≤ (p + 1) * (p * n) := by
    have h1 : rem * p ≤ (p + 1) * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  have hsub_mono : (n - rem) * Nat.choose (2 * p) (p - 1) ≤ n * Nat.choose (2 * p) (p - 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le n rem)
  have hnat : (3 * p + 2) * n ^ 2 ≤
      (p + 1) * (bilinearRank (matMulTensor K n n n) +
        (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) * n) := by
    have h1 : (3 * p + 2) * n ^ 2 =
        (n * n * (p + 1) + n * (n - rem) * p + n * n * (p + 1)) + n * rem * p := by
      have hsq : n ^ 2 = n * n := sq n
      rw [hsq]
      linarith [hrem_split]
    have h2 : (p + 1) * (bilinearRank (matMulTensor K n n n) + n +
          2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1))) + (p + 1) * (p * n) ≤
        (p + 1) * (bilinearRank (matMulTensor K n n n) +
          (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) * n) := by
      have h3 : bilinearRank (matMulTensor K n n n) + n +
            2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1)) + p * n ≤
          bilinearRank (matMulTensor K n n n) +
            (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) * n := by
        have h4 : 2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1)) ≤
            2 * p * (n * Nat.choose (2 * p) (p - 1)) := Nat.mul_le_mul_left _ hsub_mono
        linarith
      have h5 : (p + 1) * (bilinearRank (matMulTensor K n n n) + n +
            2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1))) + (p + 1) * (p * n) =
          (p + 1) * (bilinearRank (matMulTensor K n n n) + n +
            2 * p * ((n - rem) * Nat.choose (2 * p) (p - 1)) + p * n) := by ring
      rw [h5]
      exact Nat.mul_le_mul_left (p + 1) h3
    linarith
  refine ⟨hnat, ?_⟩
  have hrat := rat_lb_of_nat_scaled hnat
  simpa [Nat.cast_add, Nat.cast_mul] using hrat

/-! ## Section 3: Exact `n ≥ 85` Crossover, Hierarchy, & Theorem 1.2 (`3n² - o(n²)`) -/

/-- **Exact Crossover Theorem (`landsberg14_p2_beats_blaser99_iff`):**
For every `1 ≤ n`, Landsberg's `p = 2` bound `(8/3) n² - 17n` strictly exceeds Bläser's
`(5/2) n² - 3n` bound if and only if `85 ≤ n`. -/
theorem landsberg14_p2_beats_blaser99_iff {n : Nat} (hn : 1 ≤ n) :
    blaser99BoundRat n < landsberg14BoundRat 2 n ↔ 85 ≤ n := by
  rw [landsberg14BoundRat_two]
  unfold blaser99BoundRat
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdiff :
      ((8 / 3 : ℚ) * (n : ℚ) ^ 2 - 17 * (n : ℚ)) -
        ((5 / 2 : ℚ) * (n : ℚ) ^ 2 - 3 * (n : ℚ)) =
      (n : ℚ) * ((n : ℚ) - 84) / 6 := by
    ring
  constructor
  · intro hlt
    have hpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 84) / 6 := by linarith
    have hprod : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 84) := by linarith
    have hgt84 : (84 : ℚ) < (n : ℚ) := by
      by_contra hle
      push Not at hle
      have : (n : ℚ) * ((n : ℚ) - 84) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn_pos) (by linarith)
      linarith
    have hnat : 84 < n := by exact_mod_cast hgt84
    omega
  · intro h85
    have hgt84 : (84 : ℚ) < (n : ℚ) := by exact_mod_cast (show 84 < n by omega)
    have hpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 84) := mul_pos hn_pos (by linarith)
    linarith

/-- **Exact `n = 84` vs. `n = 85` Crossover Boundary (`landsberg14_crossover_boundary_84_85`):**
1. At `n = 84`, `blaser99BoundRat 84 = 17388 = landsberg14BoundRat 2 84` (exact tie).
2. At `n = 85`, `blaser99BoundRat 85 = 35615 / 2 < 53465 / 3 = landsberg14BoundRat 2 85`,
   and over every infinite field `K`, `17822 ≤ bilinearRank (matMulTensor K 85 85 85)`. -/
theorem landsberg14_crossover_boundary_84_85 (K : Type*) [Field K] [Infinite K] :
    (blaser99BoundRat 84 = 17388 ∧ landsberg14BoundRat 2 84 = 17388) ∧
    (blaser99BoundRat 85 = 35615 / 2 ∧
      landsberg14BoundRat 2 85 = 53465 / 3 ∧
      blaser99BoundRat 85 < landsberg14BoundRat 2 85 ∧
      17822 ≤ bilinearRank (matMulTensor K 85 85 85)) := by
  have h84_b : blaser99BoundRat 84 = 17388 := by unfold blaser99BoundRat; norm_num
  have h84_l : landsberg14BoundRat 2 84 = 17388 := by rw [landsberg14BoundRat_two]; norm_num
  have h85_b : blaser99BoundRat 85 = 35615 / 2 := by unfold blaser99BoundRat; norm_num
  have h85_l : landsberg14BoundRat 2 85 = 53465 / 3 := by rw [landsberg14BoundRat_two]; norm_num
  have h85_lt : blaser99BoundRat 85 < landsberg14BoundRat 2 85 := by
    rw [h85_b, h85_l]; norm_num
  have h85_nat : 17822 ≤ bilinearRank (matMulTensor K 85 85 85) := by
    have h := (landsberg14_p2_eight_thirds_lb K (n := 85) (by omega)).1
    omega
  exact ⟨⟨h84_b, h84_l⟩, ⟨h85_b, h85_l, h85_lt, h85_nat⟩⟩

/-- **Strict Four-Tier Lower-Bound Hierarchy for ALL `n ≥ 85` (`landsberg14_beats_blaser_lo15_lm18`):**
Over every infinite field `K` and for every `n ≥ 85`:
`LO '15 (2n² - n) < LM '18 (2n² - ⌈log₂ n⌉ - 1) < Bläser '99 (5/2 n² - 3n) <
  Landsberg '14 p = 2 (8/3 n² - 17n) ≤ bilinearRank (matMulTensor K n n n)`. -/
theorem landsberg14_beats_blaser_lo15_lm18 (K : Type*) [Field K] [Infinite K]
    {n : Nat} (hn : 85 ≤ n) :
    (lo15Bound n : ℚ) < (lm18Bound n : ℚ) ∧
    (lm18Bound n : ℚ) < blaser99BoundRat n ∧
    blaser99BoundRat n < landsberg14BoundRat 2 n ∧
    landsberg14BoundRat 2 n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  have hlo_lm : (lo15Bound n : ℚ) < (lm18Bound n : ℚ) := by
    exact_mod_cast lm18_vs_lo15_explicit_separations.2.2 n (by omega)
  have hlm_le : lm18Bound n ≤ 2 * n ^ 2 := by
    unfold lm18Bound
    omega
  have hlm_le_q : (lm18Bound n : ℚ) ≤ 2 * (n : ℚ) ^ 2 := by exact_mod_cast hlm_le
  have hlm_blaser : (lm18Bound n : ℚ) < blaser99BoundRat n := by
    unfold blaser99BoundRat
    have hnq : (85 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  have hblaser_l14 : blaser99BoundRat n < landsberg14BoundRat 2 n :=
    (landsberg14_p2_beats_blaser99_iff (by omega)).mpr hn
  have hl14_rank : landsberg14BoundRat 2 n ≤ (bilinearRank (matMulTensor K n n n) : ℚ) :=
    (landsberg14_p2_eight_thirds_lb K (by omega)).2
  exact ⟨hlo_lm, hlm_blaser, hblaser_l14, hl14_rank⟩

/-- Elementary bound `2 * Nat.choose (2 * p) (p - 1) ≤ 2 ^ (2 * p)` for `1 ≤ p` (from the two
distinct equal terms `C(2p, p - 1) = C(2p, p + 1)` in the binomial expansion `(1 + 1)^{2p}`). -/
private theorem two_mul_choose_two_mul_pred_le_pow {p : Nat} (hp : 1 ≤ p) :
    2 * Nat.choose (2 * p) (p - 1) ≤ 2 ^ (2 * p) := by
  have hsum : ∑ i ∈ Finset.range (2 * p + 1), Nat.choose (2 * p) i = 2 ^ (2 * p) :=
    Nat.sum_range_choose (2 * p)
  have hsym : Nat.choose (2 * p) (p + 1) = Nat.choose (2 * p) (p - 1) := by
    have h := Nat.choose_symm (show p + 1 ≤ 2 * p by omega)
    have hsub : 2 * p - (p + 1) = p - 1 := by omega
    rw [hsub] at h
    exact h.symm
  have hsub_set : ({p - 1, p + 1} : Finset Nat) ⊆ Finset.range (2 * p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := Nat.choose (2 * p)) hsub_set
    (fun _ _ _ => Nat.zero_le _)
  have hne : p - 1 ≠ p + 1 := by omega
  rw [Finset.sum_pair hne, hsym, hsum] at hle
  omega

/-- Elementary polynomial-vs-exponential bound `L ^ 2 ≤ 2 ^ ((L + 1) / 2)` for all `16 ≤ L`. -/
private theorem sq_le_two_pow_half_succ : ∀ L : Nat, 16 ≤ L → L ^ 2 ≤ 2 ^ ((L + 1) / 2) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro hL
      by_cases h16 : L = 16
      · subst h16; decide
      · by_cases h17 : L = 17
        · subst h17; decide
        · have hprev : 16 ≤ L - 2 := by omega
          have hih := ih (L - 2) (by omega) hprev
          have hstep : (L + 1) / 2 = (L - 2 + 1) / 2 + 1 := by omega
          rw [hstep, pow_succ]
          have hsq : L ^ 2 ≤ (L - 2) ^ 2 * 2 := by
            have heq : L = (L - 2) + 2 := by omega
            set m := L - 2
            have hm : 16 ≤ m := hprev
            rw [heq]
            nlinarith
          exact hsq.trans (Nat.mul_le_mul_right 2 hih)

/-- **Landsberg (2014) Theorem 1.2 (Quantitative Logarithmic Form):**
Over every infinite field `K`, for every `n ≥ 65536 = 2¹⁶`, choosing `p = (Nat.log 2 n) / 4` yields
the explicit unconditional lower bound
`3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) ^ 2 / (Nat.log 2 n : ℚ) ≤ (bilinearRank (matMulTensor K n n n) : ℚ)`. -/
theorem landsberg14_quantitative_3n2_minus_log_lb (K : Type*) [Field K] [Infinite K]
    {n : Nat} (hn : 65536 ≤ n) :
    3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) ^ 2 / (Nat.log 2 n : ℚ) ≤
      (bilinearRank (matMulTensor K n n n) : ℚ) := by
  set L := Nat.log 2 n
  set p := L / 4
  have hL16 : 16 ≤ L := by
    have hpow : 2 ^ 16 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have hp4 : 4 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hL_le_4p1 : L ≤ 4 * (p + 1) := by omega
  have h2p_pow : 2 ^ (2 * p) ≥ 4 := by
    have h2 : 2 ≤ 2 * p := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h2
    simpa using hpow
  have hlin_bound : 1 + p + 2 * p * Nat.choose (2 * p) (p - 1) ≤ L * 2 ^ (2 * p) := by
    have hch := two_mul_choose_two_mul_pred_le_pow hp1
    have h1 : 2 * p * Nat.choose (2 * p) (p - 1) ≤ p * 2 ^ (2 * p) := by
      have hmul := Nat.mul_le_mul_left p hch
      linarith
    have h2 : 1 + p ≤ p * 2 ^ (2 * p) := by nlinarith
    have h3 : 2 * p ≤ L := by omega
    have h4 : (2 * p) * 2 ^ (2 * p) ≤ L * 2 ^ (2 * p) := Nat.mul_le_mul_right _ h3
    linarith
  have hL_lin_le_n : L * (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) ≤ n := by
    have h1 : L * (1 + p + 2 * p * Nat.choose (2 * p) (p - 1)) ≤ L ^ 2 * 2 ^ (2 * p) := by
      have hm := Nat.mul_le_mul_left L hlin_bound
      linarith
    have h2 : L ^ 2 * 2 ^ (2 * p) ≤ 2 ^ ((L + 1) / 2) * 2 ^ (2 * p) :=
      Nat.mul_le_mul_right _ (sq_le_two_pow_half_succ L hL16)
    have hexp : (L + 1) / 2 + 2 * p ≤ L := by omega
    have h3 : 2 ^ ((L + 1) / 2) * 2 ^ (2 * p) ≤ 2 ^ L := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h4 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    exact h1.trans (h2.trans (h3.trans h4))
  have hgen := (landsberg14_general_unconditional_lb K hp1 (by omega : 1 ≤ n)).2
  have hL_pos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hterm1 : (1 : ℚ) / ((p : ℚ) + 1) ≤ 4 / (L : ℚ) := by
    rw [div_le_div_iff₀ hp1_pos hL_pos]
    have hq : (L : ℚ) ≤ 4 * ((p : ℚ) + 1) := by exact_mod_cast hL_le_4p1
    linarith
  have hterm1_mul :
      (1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 ≤ (4 / (L : ℚ)) * (n : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_right hterm1 (sq_nonneg _)
  have hterm2 :
      (1 + (p : ℚ) + 2 * (p : ℚ) * (Nat.choose (2 * p) (p - 1) : ℚ)) * (n : ℚ) ≤
        (n : ℚ) ^ 2 / (L : ℚ) := by
    rw [le_div_iff₀ hL_pos]
    have hq : (L : ℚ) * (1 + (p : ℚ) + 2 * (p : ℚ) * (Nat.choose (2 * p) (p - 1) : ℚ)) ≤ (n : ℚ) := by
      exact_mod_cast hL_lin_le_n
    have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith
  have hrew :
      3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) ^ 2 / (L : ℚ) =
        3 * (n : ℚ) ^ 2 - ((4 / (L : ℚ)) * (n : ℚ) ^ 2 + (n : ℚ) ^ 2 / (L : ℚ)) := by
    ring
  have hgen' :
      3 * (n : ℚ) ^ 2 -
        ((1 / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 +
          (1 + (p : ℚ) + 2 * (p : ℚ) * (Nat.choose (2 * p) (p - 1) : ℚ)) * (n : ℚ)) ≤
      (bilinearRank (matMulTensor K n n n) : ℚ) := by
    linarith
  linarith

/-- **Landsberg (2014) Theorem 1.2 (Asymptotic `3n² - o(n²)` Theorem):**
Over every infinite field `K` (in particular, over `ℂ` and every algebraically closed field of
characteristic `0`), for every rational `ε > 0`, there exists `N₀ : Nat` such that for all
`n ≥ N₀`, `(3 - ε) * (n : ℚ) ^ 2 ≤ (bilinearRank (matMulTensor K n n n) : ℚ)`. -/
theorem landsberg14_asymptotic_3n2_minus_little_o (K : Type*) [Field K] [Infinite K] :
    ∀ ε : ℚ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (3 - ε) * (n : ℚ) ^ 2 ≤ (bilinearRank (matMulTensor K n n n) : ℚ) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (5 / ε)
  let m : Nat := max 16 k
  refine ⟨2 ^ m, fun n hn => ?_⟩
  have h65536 : 65536 ≤ n := by
    have hm16 : 16 ≤ m := le_max_left 16 k
    have hpow : 2 ^ 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm16
    exact (show 65536 = 2 ^ 16 by decide ▸ hpow).trans hn
  have hlog_ge : m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hL_pos : (0 : ℚ) < (Nat.log 2 n : ℚ) := Nat.cast_pos.mpr (by omega)
  have h5_le : 5 / ε ≤ (Nat.log 2 n : ℚ) := by
    have hk_le : (k : ℚ) ≤ (Nat.log 2 n : ℚ) := by
      exact_mod_cast (le_max_right 16 k).trans hlog_ge
    exact hk.trans hk_le
  have hdiv_le : 5 / (Nat.log 2 n : ℚ) ≤ ε := by
    rw [div_le_iff₀ hL_pos]
    rw [div_le_iff₀ hε] at h5_le
    linarith
  have hquant := landsberg14_quantitative_3n2_minus_log_lb K h65536
  have hmul : (5 / (Nat.log 2 n : ℚ)) * (n : ℚ) ^ 2 ≤ ε * (n : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
  have hrew : 5 * (n : ℚ) ^ 2 / (Nat.log 2 n : ℚ) = (5 / (Nat.log 2 n : ℚ)) * (n : ℚ) ^ 2 := by
    ring
  linarith

/-- **Characteristic-Zero Algebraically Closed Specialization (`ℂ` / `[CharZero K] [IsAlgClosed K]`):**
Over any algebraically closed field of characteristic `0` (automatically infinite via
`CharZero.infinite`), packages Landsberg's exact `p = 2` bound (`(8/3) n² - 17n`), the `n ≥ 85`
crossover over Bläser's `5/2 n² - 3n`, the quantitative `3n² - 5n² / log₂ n` bound, and the
asymptotic `3n² - o(n²)` theorem. -/
theorem landsberg14_algClosed_charZero_package (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ n : Nat, 3 ≤ n → landsberg14BoundRat 2 n ≤ (bilinearRank (matMulTensor K n n n) : ℚ)) ∧
    (∀ n : Nat, 85 ≤ n →
      blaser99BoundRat n < landsberg14BoundRat 2 n ∧
      landsberg14BoundRat 2 n ≤ (bilinearRank (matMulTensor K n n n) : ℚ)) ∧
    (∀ n : Nat, 65536 ≤ n →
      3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) ^ 2 / (Nat.log 2 n : ℚ) ≤
        (bilinearRank (matMulTensor K n n n) : ℚ)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (3 - ε) * (n : ℚ) ^ 2 ≤ (bilinearRank (matMulTensor K n n n) : ℚ)) :=
  ⟨fun _ hn => (landsberg14_p2_eight_thirds_lb K hn).2,
   fun _ hn => ⟨(landsberg14_beats_blaser_lo15_lm18 K hn).2.2.1,
     (landsberg14_beats_blaser_lo15_lm18 K hn).2.2.2⟩,
   fun _ hn => landsberg14_quantitative_3n2_minus_log_lb K hn,
   landsberg14_asymptotic_3n2_minus_little_o K⟩

/-- **Strict Separation Beyond the `< 2n²` Koszul Border-Rank Ceiling
(`landsberg14_exceeds_border_koszul_2n2_ceiling`):**
Over every infinite field `K`:
1. For **every** `n ≥ 26`, the exact bilinear tensor rank satisfies
   `2 * n ^ 2 < bilinearRank (matMulTensor K n n n)`, strictly breaching the universal `< 2n²`
   ceiling (`koszulFlattening_strict_twoN_ceiling`) that bounds every compressed Koszul flattening
   of `matMulTensor K n n n` (`rank < 2 * n² * C(m - 1, p)`).
2. Asymptotically, for every `ε > 0`, exact rank exceeds `(3 - ε) n²` for all sufficiently large
   `n`, whereas every compressed Koszul flattening remains strictly below `2 n²`. -/
theorem landsberg14_exceeds_border_koszul_2n2_ceiling (K : Type*) [Field K] [Infinite K] :
    (∀ n : Nat, 26 ≤ n →
      2 * n ^ 2 < bilinearRank (matMulTensor K n n n) ∧
      ∀ {m p : Nat}, 1 ≤ m → p ≤ m - 1 → ∀ P : Matrix (Fin m) (Fin (n * n)) K,
        (koszulFlattening p (compressMode1 P (matMulTensor K n n n))).rank <
          2 * (n * n) * Nat.choose (m - 1) p) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (3 - ε) * (n : ℚ) ^ 2 ≤ (bilinearRank (matMulTensor K n n n) : ℚ) ∧
      ∀ {m p : Nat}, 1 ≤ m → p ≤ m - 1 → ∀ P : Matrix (Fin m) (Fin (n * n)) K,
        (koszulFlattening p (compressMode1 P (matMulTensor K n n n))).rank <
          2 * (n * n) * Nat.choose (m - 1) p) := by
  refine ⟨fun n hn => ?_, fun ε hε => ?_⟩
  · refine ⟨?_, fun hm hp P => koszulFlattening_strict_twoN_ceiling hm (by nlinarith) hp _⟩
    have h := (landsberg14_p2_eight_thirds_lb K (by omega : 3 ≤ n)).1
    nlinarith
  · obtain ⟨N₀, hN₀⟩ := landsberg14_asymptotic_3n2_minus_little_o K ε hε
    refine ⟨max 1 N₀, fun n hn => ⟨hN₀ n ((le_max_right 1 N₀).trans hn), ?_⟩⟩
    intro m p hm hp P
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
    exact koszulFlattening_strict_twoN_ceiling hm (Nat.mul_pos hn1 hn1) hp _

end PNP.LandsbergThreeNSquaredMatMulLB
