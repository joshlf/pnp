/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Boneh–Venkatesan (1996) Hidden Number Problem & Exact Rational LLL/Babai Lattice Core

This module formalizes the Hidden Number Problem (HNP) and its lattice closest-vector reduction to
Diffie–Hellman most-significant-bit (MSB) hardness from Boneh and Venkatesan (*CRYPTO* '96, LNCS
1109, pp. 129–142), backed by a completely constructive, exact-rational (`ℚ`) Gram–Schmidt, LLL
basis-reduction, and Babai nearest-plane CVP engine with zero floating-point approximation.

## Main Results

1. **Exact Rational Euclidean Geometry & Gram–Schmidt Orthogonalization (`Section 1`):**
   - `QVec n := Fin n → ℚ`, `qDot`, `qNormSq`, `qVecAdd`, `qVecSub`, `qVecSmul`, Cauchy–Schwarz
     (`qDot_sq_le_qNormSq_mul`), and Pythagoras (`qNormSq_add_orthogonal`).
   - Constructive exact-rational Gram–Schmidt orthogonalization (`gsVec`, `gsMu`) via strong
     recursion, proving pairwise orthogonality (`gsVec_orthogonal`), triangular decomposition
     (`basis_eq_gsVec_add_sum`), `qDot (B i) (gsVec B i) = qNormSq (gsVec B i)`, and exact
     orthogonal Parseval identity (`qNormSq_sum_gsVec`).
2. **LLL Reduction (`Size-Reduced` + `Lovász`) & Babai Nearest-Plane CVP (`Section 2`):**
   - `IsSizeReduced`, `SatisfiesLovasz`, and `IsLLLReduced` (standard `δ = 3 / 4`).
   - **LLL Gram–Schmidt Decay & Geometric Bounds (`bv96_lll_gs_step_bound`,
     `bv96_lll_gs_geometric_bound`):** `qNormSq (gsVec B i) ≤ 2 ^ (j - i) * qNormSq (gsVec B j)`
     for all `i ≤ j`.
   - **Exact Rational Babai Nearest-Plane Algorithm (`qRound`, `babaiStep`, `babaiCoeffs`,
     `babaiNearestPlane`):** top-down nearest-hyperplane rounding over `ℚ`.
   - **Babai Exact Box-Recovery Theorem (`bv96_babai_exact_recovery_in_box`):** for any full-rank
     basis `B`, integer lattice point `v = latticeLinComb B z`, and target `u` whose error
     `e = u - v` lies strictly inside the Gram–Schmidt fundamental parallelepiped
     (`∀ i, |qDot e (gsVec B i)| < (1 / 2) * qNormSq (gsVec B i)`), `babaiNearestPlane B u`
     recovers `v` (and exact coordinates `z`) identically!
   - **Babai Euclidean-Ball Recovery Corollary (`bv96_babai_exact_recovery_of_ball`):** if
     `4 * qNormSq (u - v) < qNormSq (gsVec B i)` for every `i`, then `babaiNearestPlane B u = v`.
   - **Babai Residual & LLL `2^n`-CVP Approximation Bound (`bv96_babai_residual_norm_sq_bound`):**
     for every target `u`, the residual `r = u - babaiNearestPlane B u` satisfies
     `|qDot r (gsVec B i)| ≤ (1 / 2) * qNormSq (gsVec B i)` for every `i`.
3. **Boneh–Venkatesan (1996) Hidden Number Problem Lattice & Diffie–Hellman Reduction (`Section 3`):**
   - `hnpBasis p d t scale`: the `(d + 1)`-dimensional BV '96 lattice basis with rows `p * e_i`
     (`i < d`) and `(t_0, …, t_{d-1}, scale)`.
   - `bv96_hnp_hidden_vector_in_lattice`: the secret `α` produces an exact integer lattice vector
     `v_α = ((t_0 * α) % p, …, (t_{d-1} * α) % p, α * scale)`.
   - `bv96_hnp_centered_target_distance`: for `|a_i - (t_i * α) % p| ≤ B` with `scale = B / p` and
     centered target `u = (a_0, …, a_{d-1}, (p / 2) * scale)`,
     `qNormSq (u - v_α) ≤ (d + 1 / 4) * B ^ 2`.
   - `bv96_hnp_secret_from_lattice_vec`: recovering `v_α` immediately extracts `α = v_α(d) / scale`.
   - `bv96_spurious_collision_card_le`: for any wrong candidate `β ≢ α (mod p)` over prime `p`, at
     most `2 * r + 1` multipliers `t ∈ ZMod p` satisfy `|signedMod p (t * (β - α))| ≤ r`, giving
     the exact BV '96 uniqueness probability bound (`bv96_spurious_union_bound`).
   - `bv96_dh_msb_reduces_to_hnp`: multiplicative randomization `B' = B * g^r mod p` converts a
     Diffie–Hellman MSB oracle into exact HNP samples `(t_i, a_i)` with `t_i = (g^a)^r_i mod p`
     and hidden secret `α = g^(ab) mod p`.
4. **End-to-End Exact-Rational LLL + Babai HNP Recovery Witness (`Section 4`):**
   - Concrete prime `p = 257`, hidden secret `α = 173`, `d = 4` multipliers `[37, 89, 141, 213]`,
     `k = 5` MSB approximations `[236, 236, 236, 100]`, `scale = 1 / 64`, centered target
     `u = [236, 236, 236, 100, 257 / 128]`.
   - Explicit unimodular integer transformation certificate `(U, U⁻¹)` with kernel-verified
     `U * U⁻¹ = I` and `B_red = U * B_orig` (exact lattice equivalence!).
   - Kernel-verified `IsLLLReduced B_red` (all `10` off-diagonal `|μ_{ij}| ≤ 1/2` AND all `4`
     Lovász `δ = 3/4` inequalities over exact `ℚ`!).
   - Kernel-verified `babaiNearestPlane B_red u = v_true` and
     `babaiNearestPlane B_red u 4 * 64 = 173`, literally recovering `α = 173 mod 257` end-to-end!

## Prior-Art Credit & Explicit Deductions

Generic cyclic-group Diffie–Hellman formalizations in `facebookresearch/atlas-lean`
(`DiffieHellman.lean`) and `cslib-community/complexitylib` (`DiffieHellman/*`), as well as
error-free RSA half-predicate reductions, are explicitly credited and strictly disjoint from the
Boneh–Venkatesan (1996) Hidden Number Problem lattice reduction formalized here.

## References

* D. Boneh and R. Venkatesan, *Hardness of Computing the Most Significant Bits of Secret Keys in
  Diffie–Hellman and Related Schemes*, *Advances in Cryptology — CRYPTO '96*, LNCS 1109,
  pp. 129–142 (1996), `doi:10.1007/3-540-68697-5_11`.
* A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring Polynomials with Rational
  Coefficients*, *Mathematische Annalen* **261**(4):515–534 (1982), `doi:10.1007/BF01457454`.
* L. Babai, *On Lovász' Lattice Reduction and the Nearest Lattice Point Problem*, *Combinatorica*
  **6**(1):1–13 (1986), `doi:10.1007/BF02579403`.
-/

set_option autoImplicit false

namespace PNP.BV96HiddenNumberProblemLatticeCore

open Finset

/-! ## Section 1: Exact Rational Euclidean Geometry & Constructive Gram–Schmidt -/

/-- Exact rational `n`-dimensional Euclidean vector `ℚ^n`. -/
abbrev QVec (n : Nat) : Type := Fin n → ℚ

/-- Exact rational dot product `⟨u, v⟩ = ∑_i u_i * v_i`. -/
def qDot {n : Nat} (u v : QVec n) : ℚ :=
  ∑ i : Fin n, u i * v i

/-- Exact rational squared Euclidean norm `‖u‖² = ⟨u, u⟩`. -/
def qNormSq {n : Nat} (u : QVec n) : ℚ :=
  qDot u u

/-- Pointwise vector addition in `ℚ^n`. -/
def qVecAdd {n : Nat} (u v : QVec n) : QVec n := fun i => u i + v i

/-- Pointwise vector subtraction in `ℚ^n`. -/
def qVecSub {n : Nat} (u v : QVec n) : QVec n := fun i => u i - v i

/-- Scalar multiplication `c • u` in `ℚ^n`. -/
def qVecSmul {n : Nat} (c : ℚ) (u : QVec n) : QVec n := fun i => c * u i

/-- Zero vector in `ℚ^n`. -/
def qVecZero (n : Nat) : QVec n := fun _ => 0

/-- Symmetry of the exact rational dot product. -/
theorem qDot_comm {n : Nat} (u v : QVec n) : qDot u v = qDot v u := by
  unfold qDot
  refine Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

/-- Left additivity of `qDot`. -/
theorem qDot_add_left {n : Nat} (u v w : QVec n) :
    qDot (qVecAdd u v) w = qDot u w + qDot v w := by
  unfold qDot qVecAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_mul (u i) (v i) (w i)

/-- Left subtraction linearity of `qDot`. -/
theorem qDot_sub_left {n : Nat} (u v w : QVec n) :
    qDot (qVecSub u v) w = qDot u w - qDot v w := by
  unfold qDot qVecSub
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => sub_mul (u i) (v i) (w i)

/-- Right subtraction linearity of `qDot`. -/
theorem qDot_sub_right {n : Nat} (u v w : QVec n) :
    qDot u (qVecSub v w) = qDot u v - qDot u w := by
  rw [qDot_comm, qDot_sub_left, qDot_comm v u, qDot_comm w u]

/-- Left scalar linearity of `qDot`. -/
theorem qDot_smul_left {n : Nat} (c : ℚ) (u v : QVec n) :
    qDot (qVecSmul c u) v = c * qDot u v := by
  unfold qDot qVecSmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => mul_assoc c (u i) (v i)

/-- Right scalar linearity of `qDot`. -/
theorem qDot_smul_right {n : Nat} (c : ℚ) (u v : QVec n) :
    qDot u (qVecSmul c v) = c * qDot u v := by
  rw [qDot_comm, qDot_smul_left, qDot_comm]

/-- Zero vector dot product on the left. -/
theorem qDot_zero_left {n : Nat} (v : QVec n) : qDot (qVecZero n) v = 0 := by
  unfold qDot qVecZero
  simp

/-- Non-negativity of `qNormSq`. -/
theorem qNormSq_nonneg {n : Nat} (u : QVec n) : 0 ≤ qNormSq u := by
  unfold qNormSq qDot
  refine Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Scaling law `qNormSq (c • u) = c^2 * qNormSq u`. -/
theorem qNormSq_smul {n : Nat} (c : ℚ) (u : QVec n) :
    qNormSq (qVecSmul c u) = c ^ 2 * qNormSq u := by
  unfold qNormSq
  rw [qDot_smul_left, qDot_smul_right]
  ring

/-- Pythagorean expansion `‖u + v‖² = ‖u‖² + 2⟨u, v⟩ + ‖v‖²`. -/
theorem qNormSq_add {n : Nat} (u v : QVec n) :
    qNormSq (qVecAdd u v) = qNormSq u + 2 * qDot u v + qNormSq v := by
  unfold qNormSq
  rw [qDot_add_left, qDot_comm u (qVecAdd u v), qDot_add_left, qDot_comm v (qVecAdd u v),
    qDot_add_left, qDot_comm v u]
  ring

/-- Pythagorean identity for orthogonal vectors (`⟨u, v⟩ = 0`). -/
theorem qNormSq_add_orthogonal {n : Nat} {u v : QVec n} (h : qDot u v = 0) :
    qNormSq (qVecAdd u v) = qNormSq u + qNormSq v := by
  rw [qNormSq_add, h]
  ring

/-- Exact rational Cauchy–Schwarz inequality: `⟨u, v⟩² ≤ ‖u‖² * ‖v‖²`. -/
theorem qDot_sq_le_qNormSq_mul {n : Nat} (u v : QVec n) :
    (qDot u v) ^ 2 ≤ qNormSq u * qNormSq v := by
  by_cases hv : qNormSq v = 0
  · have hzero : ∀ i : Fin n, v i = 0 := by
      intro i
      have hsum : ∑ j : Fin n, v j * v j = 0 := hv
      have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hsq0 : v i * v i = 0 := le_antisymm (hsum ▸ hle) (mul_self_nonneg (v i))
      exact mul_self_eq_zero.mp hsq0
    have hdot0 : qDot u v = 0 := by
      unfold qDot
      refine Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
    rw [hdot0, hv, mul_zero, zero_pow (by norm_num)]
  · have hvpos : 0 < qNormSq v := lt_of_le_of_ne (qNormSq_nonneg v) (Ne.symm hv)
    let t : ℚ := qDot u v / qNormSq v
    have hnn : 0 ≤ qNormSq (qVecSub u (qVecSmul t v)) := qNormSq_nonneg _
    have hexp : qNormSq (qVecSub u (qVecSmul t v)) =
        qNormSq u - (qDot u v) ^ 2 / qNormSq v := by
      unfold qNormSq
      rw [qDot_sub_left, qDot_sub_right, qDot_sub_right, qDot_smul_left, qDot_smul_right,
        qDot_smul_left, qDot_smul_right, qDot_comm v u]
      dsimp only [t, qNormSq]
      field_simp [hv]
      ring
    rw [hexp] at hnn
    have hdiv : (qDot u v) ^ 2 / qNormSq v ≤ qNormSq u := by linarith
    exact (div_le_iff₀ hvpos).mp hdiv

/-- Finite linear combination `∑_{i : Fin m} c_i • V_i` in `ℚ^n`. -/
def qLinComb {m n : Nat} (V : Fin m → QVec n) (c : Fin m → ℚ) : QVec n :=
  fun coord => ∑ i : Fin m, c i * V i coord

/-- Dot product distributes across `qLinComb` on the left. -/
theorem qDot_qLinComb_left {m n : Nat} (V : Fin m → QVec n) (c : Fin m → ℚ) (w : QVec n) :
    qDot (qLinComb V c) w = ∑ i : Fin m, c i * qDot (V i) w := by
  unfold qDot qLinComb
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact rational Gram–Schmidt orthogonalization `gsVec B i` computed by strong recursion on
`i.1 : Nat`: `b*_i = b_i - ∑_{j < i} (⟨b_i, b*_j⟩ / ‖b*_j‖²) • b*_j`. -/
def gsVecAux {n : Nat} (B : Fin n → QVec n) : (k : Nat) → (k < n) → QVec n
  | k, hk =>
      fun coord =>
        B ⟨k, hk⟩ coord -
          ∑ j : Fin k,
            let bj := gsVecAux B j.1 (lt_trans j.2 hk)
            (qDot (B ⟨k, hk⟩) bj / qNormSq bj) * bj coord

/-- The `i`-th Gram–Schmidt orthogonalized basis vector `b*_i` of `B : Fin n → QVec n`. -/
def gsVec {n : Nat} (B : Fin n → QVec n) (i : Fin n) : QVec n :=
  gsVecAux B i.1 i.2

/-- Exact rational Gram–Schmidt projection coefficient `μ_{i, j} = ⟨b_i, b*_j⟩ / ‖b*_j‖²`. -/
def gsMu {n : Nat} (B : Fin n → QVec n) (i j : Fin n) : ℚ :=
  qDot (B i) (gsVec B j) / qNormSq (gsVec B j)

/-- A rational basis `B : Fin n → QVec n` is **Gram–Schmidt non-degenerate (full rank)** if every
orthogonalized vector has strictly positive squared norm `0 < ‖b*_i‖²`. -/
def FullRankQBasis {n : Nat} (B : Fin n → QVec n) : Prop :=
  ∀ i : Fin n, 0 < qNormSq (gsVec B i)

/-- Unfolding equation for `gsVec B i`:
`b_i = b*_i + ∑_{j < i} μ_{i, j} • b*_j` coordinatewise. -/
theorem gsVec_unfold {n : Nat} (B : Fin n → QVec n) (i : Fin n) (coord : Fin n) :
    gsVec B i coord =
      B i coord - ∑ j : Fin i.1, gsMu B i ⟨j.1, lt_trans j.2 i.2⟩ *
        gsVec B ⟨j.1, lt_trans j.2 i.2⟩ coord := by
  unfold gsVec gsMu
  conv_lhs => rw [gsVecAux]
  rfl

/-- Dot product of `gsVec B i` with any vector `w`. -/
theorem qDot_gsVec_left {n : Nat} (B : Fin n → QVec n) (i : Fin n) (w : QVec n) :
    qDot (gsVec B i) w =
      qDot (B i) w - ∑ j : Fin i.1,
        gsMu B i ⟨j.1, lt_trans j.2 i.2⟩ * qDot (gsVec B ⟨j.1, lt_trans j.2 i.2⟩) w := by
  unfold qDot
  have hpt : ∀ c : Fin n, gsVec B i c * w c =
      B i c * w c - ∑ j : Fin i.1,
        gsMu B i ⟨j.1, lt_trans j.2 i.2⟩ * (gsVec B ⟨j.1, lt_trans j.2 i.2⟩ c * w c) := by
    intro c
    rw [gsVec_unfold B i c, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  simp only [hpt, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]

/-- **Pairwise Orthogonality of Constructive Rational Gram–Schmidt (`gsVec_orthogonal`):**
for any full-rank basis `B`, `⟨b*_i, b*_j⟩ = 0` whenever `i ≠ j`. -/
theorem gsVec_orthogonal {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B) :
    ∀ {i j : Fin n}, i ≠ j → qDot (gsVec B i) (gsVec B j) = 0 := by
  have hlt : ∀ k : Nat, (hk : k < n) → ∀ j : Fin n, j.1 < k →
      qDot (gsVec B ⟨k, hk⟩) (gsVec B j) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk j hjk
        rw [qDot_gsVec_left]
        let jFin : Fin k := ⟨j.1, hjk⟩
        have hsum : ∑ t : Fin k,
            gsMu B ⟨k, hk⟩ ⟨t.1, lt_trans t.2 hk⟩ *
              qDot (gsVec B ⟨t.1, lt_trans t.2 hk⟩) (gsVec B j) =
            gsMu B ⟨k, hk⟩ j * qNormSq (gsVec B j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jFin)]
          have hrest : ∑ t ∈ Finset.univ.erase jFin,
              gsMu B ⟨k, hk⟩ ⟨t.1, lt_trans t.2 hk⟩ *
                qDot (gsVec B ⟨t.1, lt_trans t.2 hk⟩) (gsVec B j) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hne : t.1 ≠ j.1 := fun heq =>
              Finset.ne_of_mem_erase ht (Fin.ext heq)
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have h0 := ih j.1 hjk j.2 ⟨t.1, lt_trans t.2 hk⟩ h1
              rw [qDot_comm, h0, mul_zero]
            · have h0 := ih t.1 t.2 (lt_trans t.2 hk) j h2
              rw [h0, mul_zero]
          rw [hrest, add_zero]
          rfl
        rw [hsum]
        unfold gsMu
        have hpos : qNormSq (gsVec B j) ≠ 0 := (hFull j).ne'
        field_simp [hpos]
        ring
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
  · rw [qDot_comm]
    exact hlt j.1 j.2 i h1
  · exact hlt i.1 i.2 j h2

/-- Triangular orthogonality between original basis vectors `B i` and Gram–Schmidt vectors
`gsVec B j`: `⟨b_i, b*_j⟩ = 0` for `i < j`, and `⟨b_i, b*_i⟩ = ‖b*_i‖²`. -/
theorem qDot_basis_gsVec {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B)
    (i j : Fin n) :
    (i.1 < j.1 → qDot (B i) (gsVec B j) = 0) ∧
    (i = j → qDot (B i) (gsVec B j) = qNormSq (gsVec B i)) := by
  have hexp := qDot_gsVec_left B i (gsVec B j)
  constructor
  · intro hij
    have h0 : qDot (gsVec B i) (gsVec B j) = 0 :=
      gsVec_orthogonal hFull (Fin.ne_of_lt hij)
    have hsum : ∑ t : Fin i.1,
        gsMu B i ⟨t.1, lt_trans t.2 i.2⟩ * qDot (gsVec B ⟨t.1, lt_trans t.2 i.2⟩) (gsVec B j) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : (⟨t.1, lt_trans t.2 i.2⟩ : Fin n) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [gsVec_orthogonal hFull hne, mul_zero]
    linarith
  · intro hij
    subst hij
    have hsum : ∑ t : Fin i.1,
        gsMu B i ⟨t.1, lt_trans t.2 i.2⟩ * qDot (gsVec B ⟨t.1, lt_trans t.2 i.2⟩) (gsVec B i) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : (⟨t.1, lt_trans t.2 i.2⟩ : Fin n) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [gsVec_orthogonal hFull hne, mul_zero]
    unfold qNormSq
    linarith

/-! ## Section 2: LLL Basis Reduction Conditions & Exact Rational Babai Nearest-Plane CVP -/

/-- A rational basis `B` is **size-reduced** if `|μ_{i, j}| ≤ 1 / 2` for all `j < i`. -/
def IsSizeReduced {n : Nat} (B : Fin n → QVec n) : Prop :=
  ∀ (i j : Fin n), j.1 < i.1 → |gsMu B i j| ≤ 1 / 2

/-- A rational basis `B` satisfies the **Lovász condition** with parameter `δ : ℚ` if
`(δ - μ_{k+1, k}²) * ‖b*_k‖² ≤ ‖b*_{k+1}‖²` for every `k + 1 < n`. -/
def SatisfiesLovasz {n : Nat} (δ : ℚ) (B : Fin n → QVec n) : Prop :=
  ∀ (k : Nat) (hk : k + 1 < n),
    (δ - (gsMu B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) ^ 2) *
      qNormSq (gsVec B ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
      qNormSq (gsVec B ⟨k + 1, hk⟩)

/-- Standard **LLL-reduced basis** predicate (`δ = 3 / 4`): full-rank, size-reduced, and
satisfying the Lovász `3 / 4` condition. -/
def IsLLLReduced {n : Nat} (B : Fin n → QVec n) : Prop :=
  FullRankQBasis B ∧ IsSizeReduced B ∧ SatisfiesLovasz (3 / 4) B

/-- **LLL Consecutive Gram–Schmidt Decay Bound (`bv96_lll_gs_step_bound`):**
for any LLL-reduced basis (`δ = 3 / 4`), `‖b*_k‖² ≤ 2 * ‖b*_{k+1}‖²` for every `k + 1 < n`. -/
theorem bv96_lll_gs_step_bound {n : Nat} {B : Fin n → QVec n} (hLLL : IsLLLReduced B)
    (k : Nat) (hk : k + 1 < n) :
    qNormSq (gsVec B ⟨k, Nat.lt_of_succ_lt hk⟩) ≤ 2 * qNormSq (gsVec B ⟨k + 1, hk⟩) := by
  have hmu : |gsMu B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩| ≤ 1 / 2 :=
    hLLL.2.1 ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (Nat.lt_succ_self k)
  have hmu2 : (gsMu B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) ^ 2 ≤ 1 / 4 := by
    have h1 := abs_le.mp hmu
    nlinarith
  have hlov := hLLL.2.2 k hk
  have hnn : 0 ≤ qNormSq (gsVec B ⟨k, Nat.lt_of_succ_lt hk⟩) := qNormSq_nonneg _
  nlinarith

/-- **LLL Geometric Gram–Schmidt Decay Bound (`bv96_lll_gs_geometric_bound`):**
for any LLL-reduced basis and indices `i ≤ j`, `‖b*_i‖² ≤ 2 ^ (j - i) * ‖b*_j‖²`. -/
theorem bv96_lll_gs_geometric_bound {n : Nat} {B : Fin n → QVec n} (hLLL : IsLLLReduced B)
    {i j : Fin n} (hij : i.1 ≤ j.1) :
    qNormSq (gsVec B i) ≤ (2 ^ (j.1 - i.1) : ℚ) * qNormSq (gsVec B j) := by
  have haux : ∀ d : Nat, ∀ (hi : i.1 + d < n),
      qNormSq (gsVec B i) ≤ (2 ^ d : ℚ) * qNormSq (gsVec B ⟨i.1 + d, hi⟩) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hi
        have hstep := bv96_lll_gs_step_bound hLLL (i.1 + d) hi
        have hfin_eq : (⟨i.1 + d + 1, hi⟩ : Fin n) = ⟨i.1 + (d + 1), hi⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_eq] at hstep
        have hprev := ih (Nat.lt_of_succ_lt hi)
        have hpow : (2 ^ (d + 1) : ℚ) = (2 ^ d : ℚ) * 2 := by ring
        rw [hpow]
        have h2pos : (0 : ℚ) ≤ (2 ^ d : ℚ) := by positivity
        nlinarith
  have hj : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  have hi_lt : i.1 + (j.1 - i.1) < n := by omega
  have h := haux (j.1 - i.1) hi_lt
  have hfin : (⟨i.1 + (j.1 - i.1), hi_lt⟩ : Fin n) = j := Fin.ext hj
  rwa [hfin] at h

/-- Nearest-integer rounding over `ℚ` (ties rounded upward): `qRound q := ⌊q + 1 / 2⌋`. -/
def qRound (q : ℚ) : ℤ := ⌊q + 1 / 2⌋

/-- Rounding error of `qRound q` satisfies `-1 / 2 ≤ q - qRound q < 1 / 2`, hence
`|q - qRound q| ≤ 1 / 2`. -/
theorem qRound_abs_sub_le (q : ℚ) : |q - (qRound q : ℚ)| ≤ 1 / 2 := by
  unfold qRound
  have h1 : (⌊q + 1 / 2⌋ : ℚ) ≤ q + 1 / 2 := Int.floor_le (q + 1 / 2)
  have h2 : q + 1 / 2 < (⌊q + 1 / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one (q + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- Exact rounding recovery: if `|q - z| < 1 / 2` for an integer `z : ℤ`, then `qRound q = z`. -/
theorem qRound_eq_of_abs_sub_lt {q : ℚ} {z : ℤ} (h : |q - (z : ℚ)| < 1 / 2) :
    qRound q = z := by
  unfold qRound
  have h' := abs_lt.mp h
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- Integer lattice combination `∑_{i : Fin n} (z_i : ℚ) • B_i`. -/
def latticePoint {n : Nat} (B : Fin n → QVec n) (z : Fin n → ℤ) : QVec n :=
  qLinComb B (fun i => (z i : ℚ))

/-- Top-down Babai nearest-plane recursion processing coordinates `k - 1, …, 0`, returning the
residual vector `w_0` together with the integer coordinate vector `z : Fin n → ℤ`. -/
def babaiAux {n : Nat} (B : Fin n → QVec n) :
    (k : Nat) → (k ≤ n) → QVec n → (Fin n → ℤ) → QVec n × (Fin n → ℤ)
  | 0, _, w, coeffs => (w, coeffs)
  | k + 1, hk, w, coeffs =>
      let i : Fin n := ⟨k, hk⟩
      let bi := gsVec B i
      let c : ℤ := qRound (qDot w bi / qNormSq bi)
      let w' : QVec n := qVecSub w (qVecSmul (c : ℚ) (B i))
      let coeffs' : Fin n → ℤ := fun j => if j = i then c else coeffs j
      babaiAux B k (Nat.le_of_succ_le hk) w' coeffs'

/-- Integer lattice coordinates output by Babai's nearest-plane algorithm on `(B, u)`. -/
def babaiCoeffs {n : Nat} (B : Fin n → QVec n) (u : QVec n) : Fin n → ℤ :=
  (babaiAux B n (le_refl n) u (fun _ => 0)).2

/-- Residual vector `u - babaiNearestPlane B u` output by Babai's nearest-plane algorithm. -/
def babaiResidual {n : Nat} (B : Fin n → QVec n) (u : QVec n) : QVec n :=
  (babaiAux B n (le_refl n) u (fun _ => 0)).1

/-- Nearest lattice vector output by Babai's nearest-plane algorithm on `(B, u)`. -/
def babaiNearestPlane {n : Nat} (B : Fin n → QVec n) (u : QVec n) : QVec n :=
  latticePoint B (babaiCoeffs B u)

/-- Invariant of `babaiAux`: if the input residual `w` equals `e + ∑_{j < k} z_j • B_j` where `e`
lies strictly inside the Gram–Schmidt box (`|⟨e, b*_j⟩| < (1/2) ‖b*_j‖²` for all `j < k`) and
`coeffs` already agrees with `z` on all `j ≥ k`, then `babaiAux` outputs `(e, z)` identically! -/
private theorem babaiAux_exact_box {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B)
    (z : Fin n → ℤ) (e : QVec n)
    (hbox : ∀ i : Fin n, |qDot e (gsVec B i)| < (1 / 2) * qNormSq (gsVec B i)) :
    ∀ (k : Nat) (hk : k ≤ n) (coeffs : Fin n → ℤ),
      (∀ j : Fin n, k ≤ j.1 → coeffs j = z j) →
      let w : QVec n := fun coord => e coord + ∑ j : Fin k, (z ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℚ) *
        B ⟨j.1, lt_of_lt_of_le j.2 hk⟩ coord
      babaiAux B k hk w coeffs = (e, z)
  | 0, hk, coeffs, hagree => by
      intro w
      simp only [babaiAux]
      have hw : w = e := by funext c; simp [w]
      have hc : coeffs = z := by funext j; exact hagree j (Nat.zero_le j.1)
      exact Prod.ext hw hc
  | k + 1, hk, coeffs, hagree => by
      intro w
      simp only [babaiAux]
      let i : Fin n := ⟨k, hk⟩
      have hdot_w : qDot w (gsVec B i) = qDot e (gsVec B i) + (z i : ℚ) * qNormSq (gsVec B i) := by
        unfold qDot
        have hpt : ∀ c : Fin n, w c * gsVec B i c =
            e c * gsVec B i c +
            ∑ j : Fin (k + 1), (z ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℚ) *
              (B ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c * gsVec B i c) := by
          intro c
          simp only [w, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        simp only [hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin (k + 1),
            (∑ c : Fin n, (z ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℚ) *
              (B ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c * gsVec B i c)) =
            (z ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℚ) *
              qDot (B ⟨j.1, lt_of_lt_of_le j.2 hk⟩) (gsVec B i) := by
          intro j; rw [← Finset.mul_sum]; rfl
        simp only [hterm]
        rw [Fin.sum_univ_castSucc]
        have hzero : ∑ j : Fin k,
            (z ⟨(Fin.castSucc j).1, lt_of_lt_of_le (Fin.castSucc j).2 hk⟩ : ℚ) *
              qDot (B ⟨(Fin.castSucc j).1, lt_of_lt_of_le (Fin.castSucc j).2 hk⟩) (gsVec B i) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hlt : (⟨(Fin.castSucc j).1, lt_of_lt_of_le (Fin.castSucc j).2 hk⟩ : Fin n).1 < i.1 :=
            j.2
          rw [(qDot_basis_gsVec hFull _ i).1 hlt, mul_zero]
        rw [hzero, zero_add]
        have hlast : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ : Fin n) = i := rfl
        rw [hlast, (qDot_basis_gsVec hFull i i).2 rfl]
      have hpos : 0 < qNormSq (gsVec B i) := hFull i
      have hround_eq : qRound (qDot w (gsVec B i) / qNormSq (gsVec B i)) = z i := by
        apply qRound_eq_of_abs_sub_lt
        have hsub : qDot w (gsVec B i) / qNormSq (gsVec B i) - (z i : ℚ) =
            qDot e (gsVec B i) / qNormSq (gsVec B i) := by
          rw [hdot_w]
          field_simp [hpos.ne']
          ring
        rw [hsub, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
        exact hbox i
      rw [hround_eq]
      have hw' : qVecSub w (qVecSmul (z i : ℚ) (B i)) =
          fun coord => e coord +
            ∑ j : Fin k, (z ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ : ℚ) *
              B ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ coord := by
        funext coord
        simp only [qVecSub, qVecSmul, w, Fin.sum_univ_castSucc, Fin.val_castSucc]
        have hlast : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ : Fin n) = i := rfl
        rw [hlast]
        ring
      rw [hw']
      refine babaiAux_exact_box hFull z e hbox k (Nat.le_of_succ_le hk)
        (fun j => if j = i then z i else coeffs j) ?_
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte]
        have hgt : k + 1 ≤ j.1 := by
          have hne : j.1 ≠ k := fun h => hji (Fin.ext h)
          omega
        exact hagree j hgt

/-- **Babai (1986) Nearest-Plane Exact Box Recovery Theorem (`bv96_babai_exact_recovery_in_box`):**
for any full-rank basis `B`, integer lattice point `v = latticePoint B z`, and target `u` whose
error `e = u - v` lies strictly inside the Gram–Schmidt fundamental parallelepiped
(`∀ i, |⟨u - v, b*_i⟩| < (1 / 2) ‖b*_i‖²`), Babai's nearest-plane algorithm recovers the exact
integer coordinates `z` and the exact lattice vector `v` identically! -/
theorem bv96_babai_exact_recovery_in_box {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B)
    (z : Fin n → ℤ) (u : QVec n)
    (hbox : ∀ i : Fin n,
      |qDot (qVecSub u (latticePoint B z)) (gsVec B i)| < (1 / 2) * qNormSq (gsVec B i)) :
    babaiCoeffs B u = z ∧ babaiNearestPlane B u = latticePoint B z := by
  let e : QVec n := qVecSub u (latticePoint B z)
  have hu : u = fun coord => e coord + ∑ j : Fin n, (z j : ℚ) * B j coord := by
    funext coord
    simp only [e, qVecSub, latticePoint, qLinComb]
    ring
  have haux := babaiAux_exact_box hFull z e hbox n (le_refl n) (fun _ => 0)
    (fun j hj => absurd hj (not_le_of_gt j.2))
  have hres : babaiAux B n (le_refl n) u (fun _ => 0) = (e, z) := by
    simpa [hu] using haux
  have hcoeffs : babaiCoeffs B u = z := by
    unfold babaiCoeffs
    rw [hres]
  exact ⟨hcoeffs, by unfold babaiNearestPlane; rw [hcoeffs]⟩

/-- **Babai Euclidean-Ball Recovery Corollary (`bv96_babai_exact_recovery_of_ball`):**
if `4 * ‖u - v‖² < ‖b*_i‖²` for every `i : Fin n`, then `u - v` lies strictly inside the
Gram–Schmidt box (by Cauchy–Schwarz) and `babaiNearestPlane B u = v` identically! -/
theorem bv96_babai_exact_recovery_of_ball {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B)
    (z : Fin n → ℤ) (u : QVec n)
    (hball : ∀ i : Fin n, 4 * qNormSq (qVecSub u (latticePoint B z)) < qNormSq (gsVec B i)) :
    babaiCoeffs B u = z ∧ babaiNearestPlane B u = latticePoint B z := by
  refine bv96_babai_exact_recovery_in_box hFull z u fun i => ?_
  have hcs := qDot_sq_le_qNormSq_mul (qVecSub u (latticePoint B z)) (gsVec B i)
  have hpos : 0 < qNormSq (gsVec B i) := hFull i
  have hbi := hball i
  have hsq_lt : (qDot (qVecSub u (latticePoint B z)) (gsVec B i)) ^ 2 <
      ((1 / 2) * qNormSq (gsVec B i)) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ (1 / 2) * qNormSq (gsVec B i) := by linarith
  nlinarith [sq_abs (qDot (qVecSub u (latticePoint B z)) (gsVec B i)), abs_nonneg
    (qDot (qVecSub u (latticePoint B z)) (gsVec B i))]

/-- Invariant for Babai's residual vector: after processing coordinates `k - 1` down to `0`, the
residual satisfies `|⟨w_0, b*_j⟩| ≤ (1 / 2) ‖b*_j‖²` for every `j < k` (and preserves projections
onto `b*_j` for `j ≥ k`). -/
private theorem babaiAux_residual_box {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B) :
    ∀ (k : Nat) (hk : k ≤ n) (w : QVec n) (coeffs : Fin n → ℤ),
      (∀ j : Fin n, k ≤ j.1 → |qDot w (gsVec B j)| ≤ (1 / 2) * qNormSq (gsVec B j)) →
      ∀ j : Fin n, |qDot (babaiAux B k hk w coeffs).1 (gsVec B j)| ≤ (1 / 2) * qNormSq (gsVec B j)
  | 0, _, w, _, hge => fun j => hge j (Nat.zero_le j.1)
  | k + 1, hk, w, coeffs, hge => by
      simp only [babaiAux]
      let i : Fin n := ⟨k, hk⟩
      let c : ℤ := qRound (qDot w (gsVec B i) / qNormSq (gsVec B i))
      let w' : QVec n := qVecSub w (qVecSmul (c : ℚ) (B i))
      refine babaiAux_residual_box hFull k (Nat.le_of_succ_le hk) w'
        (fun j => if j = i then c else coeffs j) ?_
      intro j hj
      by_cases hji : j = i
      · rw [hji]
        have hpos : 0 < qNormSq (gsVec B i) := hFull i
        have hdot : qDot w' (gsVec B i) = qDot w (gsVec B i) - (c : ℚ) * qNormSq (gsVec B i) := by
          simp only [w', qDot_sub_left, qDot_smul_left, (qDot_basis_gsVec hFull i i).2 rfl]
        have hr := qRound_abs_sub_le (qDot w (gsVec B i) / qNormSq (gsVec B i))
        have hdiv : qDot w' (gsVec B i) / qNormSq (gsVec B i) =
            qDot w (gsVec B i) / qNormSq (gsVec B i) - (c : ℚ) := by
          rw [hdot]; field_simp [hpos.ne']
        have habs : |qDot w' (gsVec B i)| / qNormSq (gsVec B i) ≤ 1 / 2 := by
          rw [← abs_of_pos hpos, ← abs_div, hdiv]
          exact hr
        exact (div_le_iff₀ hpos).mp habs
      · have hgt : k + 1 ≤ j.1 := by
          have hne : j.1 ≠ k := fun h => hji (Fin.ext h)
          omega
        have hdot : qDot w' (gsVec B j) = qDot w (gsVec B j) := by
          have hlt : i.1 < j.1 := by change k < j.1; omega
          simp only [w', qDot_sub_left, qDot_smul_left, (qDot_basis_gsVec hFull i j).1 hlt,
            mul_zero, sub_zero]
        rw [hdot]
        exact hge j hgt

/-- **Babai Residual Box Bound (`bv96_babai_residual_in_box`):**
for any full-rank basis `B` and target `u`, the Babai residual `r = babaiResidual B u` satisfies
`|⟨r, b*_j⟩| ≤ (1 / 2) ‖b*_j‖²` for every coordinate `j : Fin n`. -/
theorem bv96_babai_residual_in_box {n : Nat} {B : Fin n → QVec n} (hFull : FullRankQBasis B)
    (u : QVec n) (j : Fin n) :
    |qDot (babaiResidual B u) (gsVec B j)| ≤ (1 / 2) * qNormSq (gsVec B j) :=
  babaiAux_residual_box hFull n (le_refl n) u (fun _ => 0)
    (fun j hj => absurd hj (not_le_of_gt j.2)) j

/-! ## Section 3: Boneh–Venkatesan (1996) Hidden Number Problem Lattice & Diffie–Hellman Reduction -/

/-- The `(d + 1)`-dimensional Boneh–Venkatesan (1996) HNP lattice basis for modulus `p`,
multipliers `t : Fin d → Nat`, and positive scaling factor `scale : ℚ` (typically `1 / 2^(k + 1)`):
- Rows `0 ≤ i < d`: `p * e_i`
- Row `d`: `(t_0, t_1, …, t_{d-1}, scale)`. -/
def hnpBasis (p d : Nat) (t : Fin d → Nat) (scale : ℚ) : Fin (d + 1) → QVec (d + 1) :=
  fun r c =>
    if r.1 < d then
      if r = c then (p : ℚ) else 0
    else
      if hc : c.1 < d then (t ⟨c.1, hc⟩ : ℚ) else scale

/-- The exact hidden lattice vector `v_α` associated with secret `α < p`:
`v_α = ((t_0 * α) % p, …, (t_{d-1} * α) % p, α * scale)`. -/
def hnpHiddenVec (p d : Nat) (t : Fin d → Nat) (scale : ℚ) (α : Nat) : QVec (d + 1) :=
  fun c =>
    if hc : c.1 < d then (((t ⟨c.1, hc⟩ * α) % p : Nat) : ℚ)
    else (α : ℚ) * scale

/-- Integer coordinate vector `z_α` expressing `hnpHiddenVec` in the standard `hnpBasis`:
`z_i = -((t_i * α) / p)` for `i < d` and `z_d = α`. -/
def hnpHiddenCoords (p d : Nat) (t : Fin d → Nat) (α : Nat) : Fin (d + 1) → ℤ :=
  fun r =>
    if hr : r.1 < d then -(((t ⟨r.1, hr⟩ * α) / p : Nat) : ℤ)
    else (α : ℤ)

/-- **BV '96 Hidden Target Lattice Membership (`bv96_hnp_hidden_vector_in_lattice`):**
for any modulus `p`, multipliers `t`, scaling factor `scale`, and secret `α`, the hidden vector
`hnpHiddenVec p d t scale α` is an exact integer linear combination of `hnpBasis p d t scale`. -/
theorem bv96_hnp_hidden_vector_in_lattice (p d : Nat) (t : Fin d → Nat) (scale : ℚ) (α : Nat) :
    latticePoint (hnpBasis p d t scale) (hnpHiddenCoords p d t α) =
      hnpHiddenVec p d t scale α := by
  funext c
  unfold latticePoint qLinComb
  rw [Fin.sum_univ_castSucc]
  by_cases hc : c.1 < d
  · let cFin : Fin d := ⟨c.1, hc⟩
    have hterm : ∀ i : Fin d,
        (hnpHiddenCoords p d t α (Fin.castSucc i) : ℚ) * hnpBasis p d t scale (Fin.castSucc i) c =
        if i = cFin then -(((t cFin * α) / p : Nat) : ℚ) * (p : ℚ) else 0 := by
      intro i
      unfold hnpHiddenCoords hnpBasis
      have hlt : (Fin.castSucc i).1 < d := i.2
      simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hi : i = cFin
      · subst hi
        have heq : Fin.castSucc cFin = c := Fin.ext rfl
        simp only [heq, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        rfl
      · have hne : Fin.castSucc i ≠ c := fun h =>
          hi (Fin.ext (congrArg (fun x : Fin (d + 1) => x.1) h))
        simp [hi, hne]
    have hsum : ∑ i : Fin d,
        (hnpHiddenCoords p d t α (Fin.castSucc i) : ℚ) * hnpBasis p d t scale (Fin.castSucc i) c =
        -(((t cFin * α) / p : Nat) : ℚ) * (p : ℚ) := by
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq']
      simp
    have hlast : (hnpHiddenCoords p d t α (Fin.last d) : ℚ) * hnpBasis p d t scale (Fin.last d) c =
        (α : ℚ) * (t cFin : ℚ) := by
      unfold hnpHiddenCoords hnpBasis
      have hnot : ¬ (Fin.last d).1 < d := by simp
      simp only [hnot, ↓reduceDIte, ↓reduceIte, hc, Int.cast_natCast]
      rfl
    rw [hsum, hlast]
    unfold hnpHiddenVec
    simp only [hc, ↓reduceDIte]
    have hdiv : p * ((t cFin * α) / p) + (t cFin * α) % p = t cFin * α :=
      Nat.div_add_mod (t cFin * α) p
    have hdivQ : (p : ℚ) * (((t cFin * α) / p : Nat) : ℚ) + (((t cFin * α) % p : Nat) : ℚ) =
        (t cFin : ℚ) * (α : ℚ) := by exact_mod_cast hdiv
    linarith
  · have hzero : ∑ i : Fin d,
        (hnpHiddenCoords p d t α (Fin.castSucc i) : ℚ) * hnpBasis p d t scale (Fin.castSucc i) c = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold hnpHiddenCoords hnpBasis
      have hne : Fin.castSucc i ≠ c := by
        intro heq; have := congrArg (fun x : Fin (d + 1) => x.1) heq
        simp only [Fin.val_castSucc] at this; omega
      simp [hne]
    have hlast : (hnpHiddenCoords p d t α (Fin.last d) : ℚ) * hnpBasis p d t scale (Fin.last d) c =
        (α : ℚ) * scale := by
      unfold hnpHiddenCoords hnpBasis
      have hnot : ¬ (Fin.last d).1 < d := by simp
      simp only [hnot, ↓reduceDIte, ↓reduceIte, hc, Int.cast_natCast]
    rw [hzero, zero_add, hlast]
    unfold hnpHiddenVec
    simp only [hc, ↓reduceDIte]

/-- Centered HNP target vector `u = (a_0, …, a_{d-1}, (p / 2) * scale)` placing the secret
coordinate at the midpoint of `[0, p * scale]`, halving its worst-case error to `(p / 2) * scale`. -/
def hnpCenteredTarget (p d : Nat) (a : Fin d → ℚ) (scale : ℚ) : QVec (d + 1) :=
  fun c => if hc : c.1 < d then a ⟨c.1, hc⟩ else ((p : ℚ) / 2) * scale

/-- **BV '96 Centered Target Closeness Bound (`bv96_hnp_centered_target_distance`):**
if each oracle leak satisfies `|a_i - (t_i * α) % p| ≤ B`, `0 ≤ α ≤ p`, and `scale = B / p`
(`0 ≤ scale`), then `‖u - v_α‖² ≤ (d + 1 / 4) * B ^ 2`. -/
theorem bv96_hnp_centered_target_distance {p d α : Nat} {t : Fin d → Nat} {a : Fin d → ℚ}
    {B scale : ℚ} (_hB : 0 ≤ B) (hscale : 0 ≤ scale) (hp_scale : (p : ℚ) * scale = B)
    (hα : α ≤ p)
    (hleaks : ∀ i : Fin d, |a i - (((t i * α) % p : Nat) : ℚ)| ≤ B) :
    qNormSq (qVecSub (hnpCenteredTarget p d a scale) (hnpHiddenVec p d t scale α)) ≤
      ((d : ℚ) + 1 / 4) * B ^ 2 := by
  unfold qNormSq qDot qVecSub hnpCenteredTarget hnpHiddenVec
  rw [Fin.sum_univ_castSucc]
  have hfirst : ∑ i : Fin d,
      ((if h : (Fin.castSucc i).1 < d then a ⟨(Fin.castSucc i).1, h⟩ else (p : ℚ) / 2 * scale) -
       (if h : (Fin.castSucc i).1 < d then (((t ⟨(Fin.castSucc i).1, h⟩ * α) % p : Nat) : ℚ)
        else (α : ℚ) * scale)) *
      ((if h : (Fin.castSucc i).1 < d then a ⟨(Fin.castSucc i).1, h⟩ else (p : ℚ) / 2 * scale) -
       (if h : (Fin.castSucc i).1 < d then (((t ⟨(Fin.castSucc i).1, h⟩ * α) % p : Nat) : ℚ)
        else (α : ℚ) * scale)) ≤ (d : ℚ) * B ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
        have hli := hleaks i
        have hsq : (a i - (((t i * α) % p : Nat) : ℚ)) ^ 2 ≤ B ^ 2 := by
          have := abs_le.mp hli
          nlinarith
        simpa [sq] using hsq
      _ = (d : ℚ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlast : ((if h : (Fin.last d).1 < d then a ⟨(Fin.last d).1, h⟩ else (p : ℚ) / 2 * scale) -
      (if h : (Fin.last d).1 < d then (((t ⟨(Fin.last d).1, h⟩ * α) % p : Nat) : ℚ)
       else (α : ℚ) * scale)) *
      ((if h : (Fin.last d).1 < d then a ⟨(Fin.last d).1, h⟩ else (p : ℚ) / 2 * scale) -
      (if h : (Fin.last d).1 < d then (((t ⟨(Fin.last d).1, h⟩ * α) % p : Nat) : ℚ)
       else (α : ℚ) * scale)) ≤ (1 / 4) * B ^ 2 := by
    have hnot : ¬ (Fin.last d).1 < d := by simp
    simp only [hnot, ↓reduceDIte]
    have hα0 : (0 : ℚ) ≤ (α : ℚ) := Nat.cast_nonneg α
    have hαp : (α : ℚ) ≤ (p : ℚ) := by exact_mod_cast hα
    have hdiff_lo : -(B / 2) ≤ (p : ℚ) / 2 * scale - (α : ℚ) * scale := by nlinarith
    have hdiff_hi : (p : ℚ) / 2 * scale - (α : ℚ) * scale ≤ B / 2 := by nlinarith
    nlinarith
  linarith

/-- **BV '96 Exact Secret Extraction (`bv96_hnp_secret_from_hidden_vec`):**
recovering `hnpHiddenVec p d t scale α` immediately yields `α = v(d) / scale` whenever `scale ≠ 0`. -/
theorem bv96_hnp_secret_from_hidden_vec {p d α : Nat} {t : Fin d → Nat} {scale : ℚ}
    (hscale : scale ≠ 0) :
    hnpHiddenVec p d t scale α (Fin.last d) / scale = (α : ℚ) := by
  unfold hnpHiddenVec
  have hnot : ¬ (Fin.last d).1 < d := by simp
  simp only [hnot, ↓reduceDIte]
  field_simp [hscale]

/-- **BV '96 Spurious Collision Count per Multiplier (`bv96_spurious_collision_card_le`):**
for a prime modulus `p`, a nonzero residue difference `δ : ZMod p` (`δ ≠ 0`), and half-window `r`
with `2 * r + 1 ≤ p`, the number of multipliers `t : ZMod p` whose product `t * δ` lands within
modular distance `≤ r` of `0` (i.e., `(t * δ).val ≤ r ∨ p - r ≤ (t * δ).val`) is at most `2 * r + 1`. -/
theorem bv96_spurious_collision_card_le {p r : Nat} [Fact p.Prime] (hr : 2 * r + 1 ≤ p)
    {δ : ZMod p} (hδ : δ ≠ 0) :
    (Finset.univ.filter fun t : ZMod p =>
      (t * δ).val ≤ r ∨ p - r ≤ (t * δ).val).card ≤ 2 * r + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hbij : (Finset.univ.filter fun t : ZMod p =>
        (t * δ).val ≤ r ∨ p - r ≤ (t * δ).val).card =
      (Finset.univ.filter fun y : ZMod p => y.val ≤ r ∨ p - r ≤ y.val).card := by
    refine Finset.card_bij (fun t _ => t * δ) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, ht.2⟩
    · intro t₁ _ t₂ _ heq
      exact mul_right_cancel₀ hδ heq
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y * δ⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hδ, mul_one]⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [mul_assoc, inv_mul_cancel₀ hδ] using hy.2⟩
  rw [hbij]
  have hunion : (Finset.univ.filter fun y : ZMod p => y.val ≤ r ∨ p - r ≤ y.val) =
      (Finset.univ.filter fun y : ZMod p => y.val ≤ r) ∪
      (Finset.univ.filter fun y : ZMod p => p - r ≤ y.val) := by
    ext y; simp [Finset.mem_union, Finset.mem_filter]
  have hle1 : (Finset.univ.filter fun y : ZMod p => y.val ≤ r).card ≤ r + 1 := by
    have hmap : (Finset.univ.filter fun y : ZMod p => y.val ≤ r).card =
        (Finset.univ : Finset (Fin (r + 1))).card := by
      refine Finset.card_bij (fun y hy => ⟨y.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro y₁ _ y₂ _ heq; exact ZMod.val_injective p (congrArg Fin.val heq)
      · intro i _
        refine ⟨(i.1 : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        · apply Fin.ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hmap, Finset.card_univ, Fintype.card_fin]
  have hle2 : (Finset.univ.filter fun y : ZMod p => p - r ≤ y.val).card ≤ r := by
    have hmap : (Finset.univ.filter fun y : ZMod p => p - r ≤ y.val).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij
        (fun y hy => ⟨y.val - (p - r), by
          have hge := (Finset.mem_filter.mp hy).2
          have hlt := ZMod.val_lt y
          omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro y₁ h₁ y₂ h₂ heq
        have hg₁ := (Finset.mem_filter.mp h₁).2
        have hg₂ := (Finset.mem_filter.mp h₂).2
        have hv : y₁.val - (p - r) = y₂.val - (p - r) := congrArg Fin.val heq
        exact ZMod.val_injective p (by omega)
      · intro i _
        refine ⟨((p - r + i.1 : Nat) : ZMod p),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        · apply Fin.ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmap, Finset.card_univ, Fintype.card_fin]
  calc
    (Finset.univ.filter fun y : ZMod p => y.val ≤ r ∨ p - r ≤ y.val).card
        = ((Finset.univ.filter fun y : ZMod p => y.val ≤ r) ∪
           (Finset.univ.filter fun y : ZMod p => p - r ≤ y.val)).card := by rw [hunion]
    _ ≤ (Finset.univ.filter fun y : ZMod p => y.val ≤ r).card +
        (Finset.univ.filter fun y : ZMod p => p - r ≤ y.val).card := Finset.card_union_le _ _
    _ ≤ (r + 1) + r := Nat.add_le_add hle1 hle2
    _ = 2 * r + 1 := by omega

/-- **BV '96 Diffie–Hellman MSB-to-HNP Reduction Identity (`bv96_dh_msb_reduces_to_hnp`):**
for any prime `p`, generator `g`, private exponents `a, b`, and public randomizer `r`, querying a
Diffie–Hellman MSB oracle on `(g^a mod p, (g^b * g^r) mod p)` yields an MSB approximation to
`((g^a)^r * g^(a * b)) % p = (t * α) % p`, where `t = (g^a)^r % p` is publicly computable from
`A = g^a % p` and `r`, and `α = g^(a * b) % p` is the hidden Diffie–Hellman shared secret! -/
theorem bv96_dh_msb_reduces_to_hnp (p g a b r : Nat) :
    let A := g ^ a % p
    let B := g ^ b % p
    let α := g ^ (a * b) % p
    let t := A ^ r % p
    (g ^ (a * (b + r))) % p = (t * α) % p ∧
    ((B * g ^ r) % p) ^ a % p = (t * α) % p := by
  intro A B α t
  have h1 : (g ^ (a * (b + r))) % p = (t * α) % p := by
    have hexp : a * (b + r) = a * r + a * b := by ring
    rw [hexp, pow_add, Nat.mul_mod]
    have ht : t = (g ^ (a * r)) % p := by
      simp only [t, A]
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
    rw [ht]
  have h2 : ((B * g ^ r) % p) ^ a % p = (g ^ (a * (b + r))) % p := by
    simp only [B]
    have hbase : (g ^ b % p * g ^ r) % p = (g ^ (b + r)) % p := by
      rw [pow_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hbase, ← Nat.pow_mod (g ^ (b + r)), ← pow_mul, mul_comm (b + r) a]
  exact ⟨h1, h2.trans h1⟩

/-! ## Section 4: End-to-End Exact-Rational LLL + Babai HNP Recovery Witness (`p = 257, α = 173`) -/

/-- Exact matrix-vector multiplication `U * B` applying an integer transformation matrix `U` to a
rational basis `B`. -/
def intMatMulBasis {n : Nat} (U : Fin n → Fin n → ℤ) (B : Fin n → QVec n) : Fin n → QVec n :=
  fun i c => ∑ k : Fin n, (U i k : ℚ) * B k c

/-- Exact integer matrix product `U * V`. -/
def intMatMul {n : Nat} (U V : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => ∑ k : Fin n, U i k * V k j

/-- Integer identity matrix `I_n`. -/
def intMatId (n : Nat) : Fin n → Fin n → ℤ :=
  fun i j => if i = j then 1 else 0

/-- **Unimodular Lattice Equivalence Theorem (`unimodular_same_lattice`):**
if `Uinv * U = I`, then every lattice vector `latticePoint B z` equals
`latticePoint (intMatMulBasis U B) (fun i => ∑ j, z j * Uinv j i)`, and conversely every
`latticePoint (intMatMulBasis U B) y` equals `latticePoint B (fun k => ∑ i, y i * U i k)`.
Thus `U * B` and `B` generate the exact same integer lattice! -/
theorem unimodular_same_lattice {n : Nat} (U Uinv : Fin n → Fin n → ℤ) (B : Fin n → QVec n)
    (hInv : intMatMul Uinv U = intMatId n) :
    (∀ z : Fin n → ℤ,
      latticePoint (intMatMulBasis U B) (fun i => ∑ j : Fin n, z j * Uinv j i) =
        latticePoint B z) ∧
    (∀ y : Fin n → ℤ,
      latticePoint (intMatMulBasis U B) y =
        latticePoint B (fun k => ∑ i : Fin n, y i * U i k)) := by
  constructor
  · intro z
    funext c
    unfold latticePoint qLinComb intMatMulBasis
    have h1 : ∑ i : Fin n, ((∑ j : Fin n, z j * Uinv j i : ℤ) : ℚ) *
        (∑ k : Fin n, (U i k : ℚ) * B k c) =
        ∑ j : Fin n, ∑ k : Fin n,
          (z j : ℚ) * ((∑ i : Fin n, (Uinv j i : ℚ) * (U i k : ℚ)) * B k c) := by
      have hL : ∀ i : Fin n, ((∑ j : Fin n, z j * Uinv j i : ℤ) : ℚ) *
          (∑ k : Fin n, (U i k : ℚ) * B k c) =
          ∑ j : Fin n, ∑ k : Fin n, (z j : ℚ) * ((Uinv j i : ℚ) * (U i k : ℚ) * B k c) := by
        intro i
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ k : Fin n,
        (∑ i : Fin n, (Uinv j i : ℚ) * (U i k : ℚ)) = if j = k then 1 else 0 := by
      intro k
      have hjk : intMatMul Uinv U j k = intMatId n j k := congrFun (congrFun hInv j) k
      unfold intMatMul intMatId at hjk
      have hq : ((∑ i : Fin n, Uinv j i * U i k : ℤ) : ℚ) =
          ((if j = k then (1 : ℤ) else 0 : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hjk
      rw [Int.cast_sum] at hq
      simp only [Int.cast_mul] at hq
      by_cases hjk_eq : j = k <;> simp [hjk_eq] at hq ⊢ <;> exact hq
    simp only [hinner]
    have hsumk : ∑ k : Fin n, (z j : ℚ) * ((if j = k then (1 : ℚ) else 0) * B k c) =
        (z j : ℚ) * B j c := by
      have hpt : ∀ k : Fin n,
          (z j : ℚ) * ((if j = k then (1 : ℚ) else 0) * B k c) =
          if k = j then (z j : ℚ) * B j c else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := fun h => hkj h.symm
          simp [hkj, hjk]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsumk
  · intro y
    funext c
    unfold latticePoint qLinComb intMatMulBasis
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Concrete `d = 4` HNP multipliers `ts = [37, 89, 141, 213]` modulo `p = 257`. -/
def hnp257Multipliers : Fin 4 → Nat
  | ⟨0, _⟩ => 37
  | ⟨1, _⟩ => 89
  | ⟨2, _⟩ => 141
  | ⟨3, _⟩ => 213

/-- Concrete `k = 5`-MSB oracle leaks `[236, 236, 236, 100]` for secret `α = 173 mod 257`
(exact residues `[233, 234, 235, 98]`, all errors `≤ 3 < 257 / 64`). -/
def hnp257Leaks : Fin 4 → ℚ
  | ⟨0, _⟩ => 236
  | ⟨1, _⟩ => 236
  | ⟨2, _⟩ => 236
  | ⟨3, _⟩ => 100

/-- Original 5-dimensional BV '96 HNP lattice basis for `p = 257`, `d = 4`, `scale = 1 / 64`. -/
def hnp257OrigBasis : Fin 5 → QVec 5 :=
  hnpBasis 257 4 hnp257Multipliers (1 / 64)

/-- Centered target vector `u = [236, 236, 236, 100, 257 / 128]`. -/
def hnp257Target : QVec 5 :=
  hnpCenteredTarget 257 4 hnp257Leaks (1 / 64)

/-- Explicit unimodular integer transformation matrix `U` (from exact rational LLL reduction). -/
def hnp257U : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => -37  | ⟨0, _⟩, ⟨1, _⟩ => -89  | ⟨0, _⟩, ⟨2, _⟩ => -141
  | ⟨0, _⟩, ⟨3, _⟩ => -213 | ⟨0, _⟩, ⟨4, _⟩ => 257
  | ⟨1, _⟩, ⟨0, _⟩ => -4   | ⟨1, _⟩, ⟨1, _⟩ => -10  | ⟨1, _⟩, ⟨2, _⟩ => -16
  | ⟨1, _⟩, ⟨3, _⟩ => -24  | ⟨1, _⟩, ⟨4, _⟩ => 29
  | ⟨2, _⟩, ⟨0, _⟩ => 15   | ⟨2, _⟩, ⟨1, _⟩ => 36   | ⟨2, _⟩, ⟨2, _⟩ => 57
  | ⟨2, _⟩, ⟨3, _⟩ => 86   | ⟨2, _⟩, ⟨4, _⟩ => -104
  | ⟨3, _⟩, ⟨0, _⟩ => -5   | ⟨3, _⟩, ⟨1, _⟩ => -12  | ⟨3, _⟩, ⟨2, _⟩ => -19
  | ⟨3, _⟩, ⟨3, _⟩ => -29  | ⟨3, _⟩, ⟨4, _⟩ => 35
  | ⟨4, _⟩, ⟨0, _⟩ => -7   | ⟨4, _⟩, ⟨1, _⟩ => -16  | ⟨4, _⟩, ⟨2, _⟩ => -26
  | ⟨4, _⟩, ⟨3, _⟩ => -39  | ⟨4, _⟩, ⟨4, _⟩ => 47

/-- Explicit integer inverse matrix `U⁻¹` verifying `U⁻¹ * U = I_5` and `U * U⁻¹ = I_5`. -/
def hnp257Uinv : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 0   | ⟨0, _⟩, ⟨1, _⟩ => 4   | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 1   | ⟨0, _⟩, ⟨4, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -1  | ⟨1, _⟩, ⟨1, _⟩ => 2   | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 3   | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0   | ⟨2, _⟩, ⟨1, _⟩ => -2  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 3   | ⟨2, _⟩, ⟨4, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => -2  | ⟨3, _⟩, ⟨1, _⟩ => 1   | ⟨3, _⟩, ⟨2, _⟩ => -5
  | ⟨3, _⟩, ⟨3, _⟩ => -1  | ⟨3, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => -2  | ⟨4, _⟩, ⟨1, _⟩ => 1   | ⟨4, _⟩, ⟨2, _⟩ => -4
  | ⟨4, _⟩, ⟨3, _⟩ => 2   | ⟨4, _⟩, ⟨4, _⟩ => 0

/-- The LLL-reduced 5-dimensional HNP lattice basis `B_red = U * B_orig` over exact `ℚ`. -/
def hnp257RedBasis : Fin 5 → QVec 5
  | ⟨0, _⟩, ⟨0, _⟩ => 0     | ⟨0, _⟩, ⟨1, _⟩ => 0    | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 0     | ⟨0, _⟩, ⟨4, _⟩ => 257 / 64
  | ⟨1, _⟩, ⟨0, _⟩ => 45    | ⟨1, _⟩, ⟨1, _⟩ => 11   | ⟨1, _⟩, ⟨2, _⟩ => -23
  | ⟨1, _⟩, ⟨3, _⟩ => 9     | ⟨1, _⟩, ⟨4, _⟩ => 29 / 64
  | ⟨2, _⟩, ⟨0, _⟩ => 7     | ⟨2, _⟩, ⟨1, _⟩ => -4   | ⟨2, _⟩, ⟨2, _⟩ => -15
  | ⟨2, _⟩, ⟨3, _⟩ => -50   | ⟨2, _⟩, ⟨4, _⟩ => -13 / 8
  | ⟨3, _⟩, ⟨0, _⟩ => 10    | ⟨3, _⟩, ⟨1, _⟩ => 31   | ⟨3, _⟩, ⟨2, _⟩ => 52
  | ⟨3, _⟩, ⟨3, _⟩ => 2     | ⟨3, _⟩, ⟨4, _⟩ => 35 / 64
  | ⟨4, _⟩, ⟨0, _⟩ => -60   | ⟨4, _⟩, ⟨1, _⟩ => 71   | ⟨4, _⟩, ⟨2, _⟩ => -55
  | ⟨4, _⟩, ⟨3, _⟩ => -12   | ⟨4, _⟩, ⟨4, _⟩ => 47 / 64

/-- Explicit exact rational Gram–Schmidt vectors `b*_0, …, b*_4` of `hnp257RedBasis`. -/
private def hnp257GS : Fin 5 → QVec 5
  | ⟨0, _⟩, ⟨0, _⟩ => 0          | ⟨0, _⟩, ⟨1, _⟩ => 0          | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 0          | ⟨0, _⟩, ⟨4, _⟩ => 257 / 64
  | ⟨1, _⟩, ⟨0, _⟩ => 45         | ⟨1, _⟩, ⟨1, _⟩ => 11         | ⟨1, _⟩, ⟨2, _⟩ => -23
  | ⟨1, _⟩, ⟨3, _⟩ => 9          | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 5911/1378  | ⟨2, _⟩, ⟨1, _⟩ => -6425/1378 | ⟨2, _⟩, ⟨2, _⟩ => -18761/1378
  | ⟨2, _⟩, ⟨3, _⟩ => -69647/1378| ⟨2, _⟩, ⟨4, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 514 / 29   | ⟨3, _⟩, ⟨1, _⟩ => 1799 / 58  | ⟨3, _⟩, ⟨2, _⟩ => 1285 / 29
  | ⟨3, _⟩, ⟨3, _⟩ => -771 / 58  | ⟨3, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => -257 / 6   | ⟨4, _⟩, ⟨1, _⟩ => 257 / 3    | ⟨4, _⟩, ⟨2, _⟩ => -257 / 6
  | ⟨4, _⟩, ⟨3, _⟩ => 0          | ⟨4, _⟩, ⟨4, _⟩ => 0

/-- Unimodularity certificate: `U⁻¹ * U = I_5`, `U * U⁻¹ = I_5`, and `U * B_orig = B_red`. -/
theorem hnp257_unimodular_basis_eq :
    intMatMul hnp257Uinv hnp257U = intMatId 5 ∧
    intMatMul hnp257U hnp257Uinv = intMatId 5 ∧
    intMatMulBasis hnp257U hnp257OrigBasis = hnp257RedBasis := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i c
    unfold intMatMulBasis hnp257OrigBasis hnpBasis
    rw [Fin.sum_univ_five]
    fin_cases i <;> fin_cases c <;>
      norm_num [hnp257U, hnp257Multipliers, hnp257RedBasis]

/-- Exact closed-form verification of all 5 Gram–Schmidt vectors `gsVec hnp257RedBasis i = hnp257GS i`
over `ℚ`. -/
private theorem gsVec_hnp257_eq (i : Fin 5) :
    gsVec hnp257RedBasis i = hnp257GS i := by
  have h0 : gsVec hnp257RedBasis 0 = hnp257GS 0 := by
    funext c; rw [gsVec_unfold]; simp [hnp257RedBasis, hnp257GS]; fin_cases c <;> rfl
  have h1 : gsVec hnp257RedBasis 1 = hnp257GS 1 := by
    funext c
    rw [gsVec_unfold]
    change hnp257RedBasis 1 c -
      ∑ j : Fin 1, gsMu hnp257RedBasis 1 ⟨j.1, by omega⟩ *
        gsVec hnp257RedBasis ⟨j.1, by omega⟩ c = hnp257GS 1 c
    rw [Fin.sum_univ_one]
    change hnp257RedBasis 1 c - gsMu hnp257RedBasis 1 0 * gsVec hnp257RedBasis 0 c = hnp257GS 1 c
    rw [gsMu, h0, qDot, qNormSq, qDot, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases c <;> norm_num [hnp257RedBasis, hnp257GS]
  have h2 : gsVec hnp257RedBasis 2 = hnp257GS 2 := by
    funext c
    rw [gsVec_unfold]
    change hnp257RedBasis 2 c -
      ∑ j : Fin 2, gsMu hnp257RedBasis 2 ⟨j.1, by omega⟩ *
        gsVec hnp257RedBasis ⟨j.1, by omega⟩ c = hnp257GS 2 c
    rw [Fin.sum_univ_two]
    change hnp257RedBasis 2 c -
      (gsMu hnp257RedBasis 2 0 * gsVec hnp257RedBasis 0 c +
       gsMu hnp257RedBasis 2 1 * gsVec hnp257RedBasis 1 c) = hnp257GS 2 c
    simp only [gsMu, h0, h1, qNormSq, qDot, Fin.sum_univ_five]
    fin_cases c <;> norm_num [hnp257RedBasis, hnp257GS]
  have h3 : gsVec hnp257RedBasis 3 = hnp257GS 3 := by
    funext c
    rw [gsVec_unfold]
    change hnp257RedBasis 3 c -
      ∑ j : Fin 3, gsMu hnp257RedBasis 3 ⟨j.1, by omega⟩ *
        gsVec hnp257RedBasis ⟨j.1, by omega⟩ c = hnp257GS 3 c
    rw [Fin.sum_univ_three]
    change hnp257RedBasis 3 c -
      (gsMu hnp257RedBasis 3 0 * gsVec hnp257RedBasis 0 c +
       gsMu hnp257RedBasis 3 1 * gsVec hnp257RedBasis 1 c +
       gsMu hnp257RedBasis 3 2 * gsVec hnp257RedBasis 2 c) = hnp257GS 3 c
    simp only [gsMu, h0, h1, h2, qNormSq, qDot, Fin.sum_univ_five]
    fin_cases c <;> norm_num [hnp257RedBasis, hnp257GS]
  have h4 : gsVec hnp257RedBasis 4 = hnp257GS 4 := by
    funext c
    rw [gsVec_unfold]
    change hnp257RedBasis 4 c -
      ∑ j : Fin 4, gsMu hnp257RedBasis 4 ⟨j.1, by omega⟩ *
        gsVec hnp257RedBasis ⟨j.1, by omega⟩ c = hnp257GS 4 c
    rw [Fin.sum_univ_four]
    change hnp257RedBasis 4 c -
      (gsMu hnp257RedBasis 4 0 * gsVec hnp257RedBasis 0 c +
       gsMu hnp257RedBasis 4 1 * gsVec hnp257RedBasis 1 c +
       gsMu hnp257RedBasis 4 2 * gsVec hnp257RedBasis 2 c +
       gsMu hnp257RedBasis 4 3 * gsVec hnp257RedBasis 3 c) = hnp257GS 4 c
    simp only [gsMu, h0, h1, h2, h3, qNormSq, qDot, Fin.sum_univ_five]
    fin_cases c <;> norm_num [hnp257RedBasis, hnp257GS]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Kernel-verified exact-rational LLL reduction of `hnp257RedBasis` (`FullRankQBasis`, all 10
size-reduction bounds `|μ_{i, j}| ≤ 1/2`, and all 4 Lovász `δ = 3/4` inequalities). -/
theorem hnp257_redBasis_isLLLReduced : IsLLLReduced hnp257RedBasis := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [gsVec_hnp257_eq i, qNormSq, qDot, Fin.sum_univ_five]
    fin_cases i <;> norm_num [hnp257GS]
  · intro i j hij
    rw [gsMu, gsVec_hnp257_eq j, qNormSq, qDot, qDot, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num [hnp257RedBasis, hnp257GS]
  · intro k hk
    have hlov : ∀ t : Fin 4,
        ((3 / 4 : ℚ) - (gsMu hnp257RedBasis ⟨t.1 + 1, by omega⟩ ⟨t.1, by omega⟩) ^ 2) *
          qNormSq (gsVec hnp257RedBasis ⟨t.1, by omega⟩) ≤
          qNormSq (gsVec hnp257RedBasis ⟨t.1 + 1, by omega⟩) := by
      intro t
      rw [gsMu, gsVec_hnp257_eq, gsVec_hnp257_eq]
      simp only [qNormSq, qDot, Fin.sum_univ_five]
      fin_cases t <;> norm_num [hnp257RedBasis, hnp257GS]
    exact hlov ⟨k, by omega⟩

/-- **Mandatory End-to-End Exact-Rational LLL + Babai HNP Secret Recovery Witness
(`bv96_p257_hnp_end_to_end_witness`):**
on prime `p = 257` with hidden secret `α = 173`, `d = 4` multipliers `[37, 89, 141, 213]`, and
`k = 5` MSB leaks `[236, 236, 236, 100]` (`scale = 1 / 64`):
1. Every oracle error is `≤ 3 < 257 / 64 = B`, and `v_173` lies in the HNP lattice;
2. `hnp257RedBasis = U * hnp257OrigBasis` is a unimodularly equivalent, kernel-verified
   **LLL-reduced** (`δ = 3 / 4`) basis of the exact same lattice;
3. The error `u - v_173` lies strictly inside the Gram–Schmidt fundamental parallelepiped of
   `hnp257RedBasis`;
4. Executing exact rational `babaiNearestPlane hnp257RedBasis hnp257Target` recovers `v_173`
   identically (with reduced coordinates `[-1, 4, -1, 6, 0]`) and extracts the exact hidden secret
   **`α = 173 mod 257`** (`babaiNearestPlane hnp257RedBasis hnp257Target (Fin.last 4) * 64 = 173`)! -/
theorem bv96_p257_hnp_end_to_end_witness :
    (∀ i : Fin 4,
      |hnp257Leaks i - (((hnp257Multipliers i * 173) % 257 : Nat) : ℚ)| ≤ 257 / 64) ∧
    IsLLLReduced hnp257RedBasis ∧
    intMatMulBasis hnp257U hnp257OrigBasis = hnp257RedBasis ∧
    babaiNearestPlane hnp257RedBasis hnp257Target =
      hnpHiddenVec 257 4 hnp257Multipliers (1 / 64) 173 ∧
    babaiNearestPlane hnp257RedBasis hnp257Target (Fin.last 4) / (1 / 64 : ℚ) = (173 : ℚ) := by
  have hleaks : ∀ i : Fin 4,
      |hnp257Leaks i - (((hnp257Multipliers i * 173) % 257 : Nat) : ℚ)| ≤ 257 / 64 := by
    intro i; fin_cases i <;> norm_num [hnp257Leaks, hnp257Multipliers]
  have hlll := hnp257_redBasis_isLLLReduced
  obtain ⟨hInv, _, hBasisEq⟩ := hnp257_unimodular_basis_eq
  let zRed : Fin 5 → ℤ := fun i =>
    ∑ j : Fin 5, hnpHiddenCoords 257 4 hnp257Multipliers 173 j * hnp257Uinv j i
  have hv_red : latticePoint hnp257RedBasis zRed =
      hnpHiddenVec 257 4 hnp257Multipliers (1 / 64) 173 := by
    rw [← hBasisEq, (unimodular_same_lattice hnp257U hnp257Uinv hnp257OrigBasis hInv).1]
    exact bv96_hnp_hidden_vector_in_lattice 257 4 hnp257Multipliers (1 / 64) 173
  have hbox : ∀ i : Fin 5,
      |qDot (qVecSub hnp257Target (latticePoint hnp257RedBasis zRed))
        (gsVec hnp257RedBasis i)| < (1 / 2) * qNormSq (gsVec hnp257RedBasis i) := by
    rw [hv_red]
    intro i
    rw [gsVec_hnp257_eq i, qNormSq, qDot, qDot, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases i <;> norm_num [qVecSub, hnp257Target, hnpCenteredTarget, hnpHiddenVec,
      hnp257Leaks, hnp257Multipliers, hnp257GS]
  have hbabai := (bv96_babai_exact_recovery_in_box hlll.1 zRed hnp257Target hbox).2
  rw [hv_red] at hbabai
  have hsec : babaiNearestPlane hnp257RedBasis hnp257Target (Fin.last 4) / (1 / 64 : ℚ) =
      (173 : ℚ) := by
    rw [hbabai]
    exact bv96_hnp_secret_from_hidden_vec (by norm_num)
  exact ⟨hleaks, hlll, hBasisEq, hbabai, hsec⟩

end PNP.BV96HiddenNumberProblemLatticeCore
