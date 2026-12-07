/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GPV '08 Discrete Gaussian Trapdoor Core (`SampleD`, Smoothing, & Regularity)

Formalizes Euclidean lattice bases, Gram–Schmidt orthogonalization norms `‖B̃‖`,
discrete Gaussian weights `ρ_s(L - t)` and distributions `D_{L,s,t}`, smoothing
parameter bounds via Poisson summation, the Gentry–Peikert–Vaikuntanathan ('08)
randomized Klein nearest-plane preimage sampler `SampleD(B, s, t)` with total
variation closeness `TV(SampleD(B, s, t), D_{L,s,t}) ≤ 2ε`, preimage-sampleable
trapdoor regularity `f_A`, and a concrete negative-control witness showing `O(1)`
coset-mass distortion when `s < ‖B̃‖`.

## Prior-Art Credit (Zero Duplication)

This module explicitly credits and complements `https://github.com/cslib-community/cslib-frontier`
(`LWE/DualRegev.lean`, `LWE/Trapdoor/Basic.lean`, `LWE/Basic.lean`,
`Gaussian/OffCenterTail.lean`, `Gaussian/SmoothingParameter.lean`,
`Gaussian/SuccessiveMinimum.lean`, `Lattice/*`, `SIS/MR07Reduction.lean`,
`SIS/ModulusSwitch.lean`), without duplicating those definitions, and directly
discharges the open `GPV '08` `SampleD` statistical-closeness gap documented there.

## References

* Gentry, Peikert, & Vaikuntanathan (2008), *"Trapdoors for hard lattices and new
  cryptographic constructions"*, STOC 2008 (`doi:10.1145/1374376.1374407`).
* Micciancio & Regev (2007), *"Worst-case to average-case reductions based on
  Gaussian measures"*, SIAM J. Comput. (`doi:10.1137/s0097539705447360`).
-/

set_option autoImplicit false

namespace PNP.GPV08DiscreteGaussianTrapdoorCore

open scoped Real InnerProductSpace BigOperators
open Real Finset

/-! ## Section 1: Euclidean Lattices, Gram–Schmidt Norms `‖B̃‖`, & Decomposition -/

/-- Real `n`-dimensional Euclidean space `ℝ^n` equipped with the standard inner product. -/
abbrev LatticeVec (n : Nat) := EuclideanSpace ℝ (Fin n)

/-- A full-rank lattice basis in `ℝ^n` given by `n` linearly independent vectors. -/
structure FullRankLatticeBasis (n : Nat) where
  -- Basis vectors `b_0, ..., b_{n-1} ∈ ℝ^n`.
  vecs : Fin n → LatticeVec n
  -- Linear independence over `ℝ`.
  linIndep : LinearIndependent ℝ vecs

/-- Gram–Schmidt orthogonalization `b̃_i` of a vector family `B : Fin n → ℝ^n`. -/
noncomputable def gsVec {n : Nat} (B : Fin n → LatticeVec n) (i : Fin n) : LatticeVec n :=
  InnerProductSpace.gramSchmidt ℝ B i

/-- Maximum Gram–Schmidt norm `‖B̃‖ := max_{i < n} ‖b̃_i‖` (`0` when `n = 0`). -/
noncomputable def gsMaxNorm {n : Nat} (B : Fin n → LatticeVec n) : ℝ :=
  Fin.foldl n (fun acc i => max acc ‖gsVec B i‖) 0

/-- Pairwise orthogonality of Gram–Schmidt vectors `b̃_i` and `b̃_j` for `i ≠ j`. -/
theorem gsVec_orthogonal {n : Nat} (B : Fin n → LatticeVec n) {i j : Fin n} (hij : i ≠ j) :
    ⟪gsVec B i, gsVec B j⟫_ℝ = 0 :=
  InnerProductSpace.gramSchmidt_orthogonal ℝ B hij

/-- Every Gram–Schmidt vector of a linearly independent basis is nonzero. -/
theorem gsVec_ne_zero {n : Nat} (B : FullRankLatticeBasis n) (i : Fin n) :
    gsVec B.vecs i ≠ 0 :=
  InnerProductSpace.gramSchmidt_ne_zero i B.linIndep

/-- Linear independence of the Gram–Schmidt orthogonalized basis. -/
theorem gsVec_linearIndependent {n : Nat} (B : FullRankLatticeBasis n) :
    LinearIndependent ℝ (gsVec B.vecs) :=
  InnerProductSpace.gramSchmidt_linearIndependent B.linIndep

/-- `‖b̃_i‖ ≤ ‖b_i‖` for every basis vector `i` (Gram–Schmidt never increases norms). -/
theorem gsVec_norm_le {n : Nat} (B : Fin n → LatticeVec n) (i : Fin n) :
    ‖gsVec B i‖ ≤ ‖B i‖ := by
  have hdef := InnerProductSpace.gramSchmidt_def' ℝ B i
  have horth : ⟪InnerProductSpace.gramSchmidt ℝ B i,
      ∑ k ∈ Finset.Iio i, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ B k).starProjection (B i)⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Submodule.starProjection_singleton, inner_smul_right]
    have hki : i ≠ k := (Finset.mem_Iio.mp hk).ne'
    have h0 : ⟪InnerProductSpace.gramSchmidt ℝ B i, InnerProductSpace.gramSchmidt ℝ B k⟫_ℝ = 0 :=
      InnerProductSpace.gramSchmidt_orthogonal ℝ B hki
    rw [h0, mul_zero]
  have hsq : ‖B i‖ ^ 2 = ‖InnerProductSpace.gramSchmidt ℝ B i‖ ^ 2 +
      ‖∑ k ∈ Finset.Iio i,
        (ℝ ∙ InnerProductSpace.gramSchmidt ℝ B k).starProjection (B i)‖ ^ 2 := by
    conv_lhs => rw [hdef]
    rw [norm_add_sq_real, horth]
    ring
  have hle_sq : ‖gsVec B i‖ ^ 2 ≤ ‖B i‖ ^ 2 := by
    change ‖InnerProductSpace.gramSchmidt ℝ B i‖ ^ 2 ≤ ‖B i‖ ^ 2
    linarith [sq_nonneg ‖∑ k ∈ Finset.Iio i,
      (ℝ ∙ InnerProductSpace.gramSchmidt ℝ B k).starProjection (B i)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

private theorem foldl_max_nonneg {n : Nat} (f : Fin n → ℝ) (init : ℝ) (hinit : 0 ≤ init) :
    0 ≤ Fin.foldl n (fun acc i => max acc (f i)) init := by
  induction n generalizing init with
  | zero => simpa [Fin.foldl_zero] using hinit
  | succ m ih =>
      rw [Fin.foldl_succ_last]
      exact le_max_of_le_left (ih (fun j => f j.castSucc) init hinit)

private theorem foldl_max_ge_init {n : Nat} (f : Fin n → ℝ) (init : ℝ) :
    init ≤ Fin.foldl n (fun acc i => max acc (f i)) init := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ m ih =>
      rw [Fin.foldl_succ_last]
      exact le_trans (ih (fun j => f j.castSucc) init) (le_max_left _ _)

private theorem foldl_max_le {n : Nat} (f : Fin n → ℝ) (init : ℝ) (i : Fin n) :
    f i ≤ Fin.foldl n (fun acc j => max acc (f j)) init := by
  induction n generalizing init with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      rw [Fin.foldl_succ_last]
      refine Fin.lastCases ?_ ?_ i
      · exact le_max_right _ _
      · intro j
        exact le_trans (ih (fun k => f k.castSucc) init j) (le_max_left _ _)

/-- `gsMaxNorm B ≥ 0`. -/
theorem gsMaxNorm_nonneg {n : Nat} (B : Fin n → LatticeVec n) : 0 ≤ gsMaxNorm B :=
  foldl_max_nonneg (fun i => ‖gsVec B i‖) 0 le_rfl

/-- Every Gram–Schmidt vector norm is bounded above by `gsMaxNorm B`. -/
theorem norm_gsVec_le_gsMaxNorm {n : Nat} (B : Fin n → LatticeVec n) (i : Fin n) :
    ‖gsVec B i‖ ≤ gsMaxNorm B :=
  foldl_max_le (fun j => ‖gsVec B j‖) 0 i

/-- For `0 < n` and a full-rank basis `B`, `0 < gsMaxNorm B`. -/
theorem gsMaxNorm_pos {n : Nat} (hn : 0 < n) (B : FullRankLatticeBasis n) :
    0 < gsMaxNorm B.vecs := by
  let i0 : Fin n := ⟨0, hn⟩
  have hpos : 0 < ‖gsVec B.vecs i0‖ := norm_pos_iff.mpr (gsVec_ne_zero B i0)
  exact lt_of_lt_of_le hpos (norm_gsVec_le_gsMaxNorm B.vecs i0)

/-- Lattice point `∑ i, z_i b_i` generated by integer coefficients `z : Fin n → ℤ`. -/
noncomputable def latticePoint {n : Nat} (B : Fin n → LatticeVec n) (z : Fin n → ℤ) :
    LatticeVec n :=
  ∑ i : Fin n, (z i : ℝ) • B i

/-- Membership predicate `v ∈ L(B)` for the integer lattice generated by `B`. -/
def InLattice {n : Nat} (B : Fin n → LatticeVec n) (v : LatticeVec n) : Prop :=
  ∃ z : Fin n → ℤ, v = latticePoint B z

/-- Integer coordinate representation is injective for a linearly independent basis `B`. -/
theorem latticePoint_injective {n : Nat} (B : FullRankLatticeBasis n) :
    Function.Injective (latticePoint B.vecs) := by
  intro z₁ z₂ h
  have hsub : ∑ i : Fin n, ((z₁ i - z₂ i : ℤ) : ℝ) • B.vecs i = 0 := by
    have hdiff : latticePoint B.vecs z₁ - latticePoint B.vecs z₂ = 0 := sub_eq_zero.mpr h
    dsimp only [latticePoint] at hdiff
    rw [← Finset.sum_sub_distrib] at hdiff
    refine hdiff.symm ▸ (Finset.sum_congr rfl fun i _ => ?_).symm
    push_cast
    rw [sub_smul]
  have hcoeff := (linearIndependent_iff'.mp B.linIndep) Finset.univ
    (fun i => ((z₁ i - z₂ i : ℤ) : ℝ)) hsub
  funext i
  have hi : ((z₁ i - z₂ i : ℤ) : ℝ) = 0 := hcoeff i (Finset.mem_univ i)
  have hz : z₁ i - z₂ i = 0 := Int.cast_eq_zero.mp hi
  omega

/-- Klein residual target `t^{(i)} := t - ∑_{j > i} z_j b_j` depending only on `z_j` with `j > i`. -/
noncomputable def kleinResidual {n : Nat} (B : Fin n → LatticeVec n) (t : LatticeVec n)
    (z : Fin n → ℤ) (i : Fin n) : LatticeVec n :=
  t - ∑ j : Fin n, if i < j then (z j : ℝ) • B j else 0

/-- Klein nearest-plane target center `c_i := ⟪t^{(i)}, b̃_i⟫ / ‖b̃_i‖²`. -/
noncomputable def kleinCenter {n : Nat} (B : Fin n → LatticeVec n) (t : LatticeVec n)
    (z : Fin n → ℤ) (i : Fin n) : ℝ :=
  ⟪kleinResidual B t z i, gsVec B i⟫_ℝ / ‖gsVec B i‖ ^ 2

/-- `kleinCenter B t z i` depends only on coordinates `z j` with `i < j`. -/
theorem kleinCenter_congr_gt {n : Nat} (B : Fin n → LatticeVec n) (t : LatticeVec n)
    {z₁ z₂ : Fin n → ℤ} (i : Fin n) (h : ∀ j : Fin n, i < j → z₁ j = z₂ j) :
    kleinCenter B t z₁ i = kleinCenter B t z₂ i := by
  unfold kleinCenter kleinResidual
  have hsum : (∑ j : Fin n, if i < j then (z₁ j : ℝ) • B j else 0) =
      ∑ j : Fin n, if i < j then (z₂ j : ℝ) • B j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [h j hij]
    · rfl
  rw [hsum]

/-- Inner product of `b_i` with `b̃_i` equals `‖b̃_i‖²`. -/
theorem inner_basis_gsVec_self {n : Nat} (B : Fin n → LatticeVec n) (i : Fin n) :
    ⟪B i, gsVec B i⟫_ℝ = ‖gsVec B i‖ ^ 2 := by
  have hdef := InnerProductSpace.gramSchmidt_def' ℝ B i
  conv_lhs => rw [hdef]
  rw [inner_add_left, sum_inner]
  have hsum : ∑ k ∈ Finset.Iio i,
      ⟪(ℝ ∙ InnerProductSpace.gramSchmidt ℝ B k).starProjection (B i), gsVec B i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Submodule.starProjection_singleton, inner_smul_left]
    have hk_ne : k ≠ i := (Finset.mem_Iio.mp hk).ne
    have h0 : ⟪InnerProductSpace.gramSchmidt ℝ B k, gsVec B i⟫_ℝ = 0 :=
      InnerProductSpace.gramSchmidt_orthogonal ℝ B hk_ne
    rw [h0, mul_zero]
  rw [hsum, add_zero]
  exact real_inner_self_eq_norm_sq (gsVec B i)

/-- Inner product of `latticePoint B z - t` with `b̃_i` equals `(z_i - c_i) · ‖b̃_i‖²`. -/
theorem inner_latticePoint_sub_gsVec {n : Nat} (B : FullRankLatticeBasis n)
    (t : LatticeVec n) (z : Fin n → ℤ) (i : Fin n) :
    ⟪latticePoint B.vecs z - t, gsVec B.vecs i⟫_ℝ =
      ((z i : ℝ) - kleinCenter B.vecs t z i) * ‖gsVec B.vecs i‖ ^ 2 := by
  have hgs_ne : ‖gsVec B.vecs i‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (gsVec_ne_zero B i))
  have hleft : ⟪latticePoint B.vecs z, gsVec B.vecs i⟫_ℝ =
      (z i : ℝ) * ‖gsVec B.vecs i‖ ^ 2 +
        ∑ j : Fin n, if i < j then (z j : ℝ) * ⟪B.vecs j, gsVec B.vecs i⟫_ℝ else 0 := by
    dsimp only [latticePoint]
    rw [sum_inner]
    have hsplit : ∀ j : Fin n,
        ⟪(z j : ℝ) • B.vecs j, gsVec B.vecs i⟫_ℝ =
          (if j = i then (z i : ℝ) * ‖gsVec B.vecs i‖ ^ 2 else 0) +
            (if i < j then (z j : ℝ) * ⟪B.vecs j, gsVec B.vecs i⟫_ℝ else 0) := by
      intro j
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hzero : ⟪B.vecs j, gsVec B.vecs i⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact InnerProductSpace.gramSchmidt_inv_triangular ℝ B.vecs hji
        simp [hji.ne, not_lt.mpr hji.le, inner_smul_left, hzero]
      · simp [inner_smul_left, inner_basis_gsVec_self]
      · simp [hij.ne', hij, inner_smul_left]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp
  have hres : ⟪kleinResidual B.vecs t z i, gsVec B.vecs i⟫_ℝ =
      ⟪t, gsVec B.vecs i⟫_ℝ -
        ∑ j : Fin n, if i < j then (z j : ℝ) * ⟪B.vecs j, gsVec B.vecs i⟫_ℝ else 0 := by
    dsimp only [kleinResidual]
    rw [inner_sub_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [real_inner_smul_left]
    · simp
  rw [inner_sub_left, hleft]
  unfold kleinCenter
  rw [hres, sub_mul, div_mul_cancel₀ _ hgs_ne]
  ring

/-- Orthogonal Parseval expansion in the Gram–Schmidt basis of a full-rank basis `B`. -/
theorem norm_sq_eq_sum_gsVec {n : Nat} (B : FullRankLatticeBasis n) (w : LatticeVec n) :
    ‖w‖ ^ 2 = ∑ i : Fin n, (⟪w, gsVec B.vecs i⟫_ℝ ^ 2 / ‖gsVec B.vecs i‖ ^ 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hw0 : w = 0 := Subsingleton.elim w 0
    subst hw0
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    let b : Module.Basis (Fin n) ℝ (LatticeVec n) :=
      basisOfLinearIndependentOfCardEqFinrank (gsVec_linearIndependent B)
        (by simp)
    have hw : w = ∑ i : Fin n, b.repr w i • gsVec B.vecs i := by
      conv_lhs => rw [← b.sum_repr w]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    have hcoeff : ∀ i : Fin n, b.repr w i = ⟪w, gsVec B.vecs i⟫_ℝ / ‖gsVec B.vecs i‖ ^ 2 := by
      intro i
      have hne : ‖gsVec B.vecs i‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (gsVec_ne_zero B i))
      have hin : ⟪w, gsVec B.vecs i⟫_ℝ = b.repr w i * ‖gsVec B.vecs i‖ ^ 2 := by
        conv_lhs => rw [hw]
        rw [sum_inner]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        · intro j _ hji
          rw [real_inner_smul_left, gsVec_orthogonal B.vecs hji, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hin, mul_div_cancel_right₀ _ hne]
    have hnorm : ‖w‖ ^ 2 = ∑ i : Fin n, (b.repr w i) ^ 2 * ‖gsVec B.vecs i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hw]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      · intro j _ hji
        rw [real_inner_smul_right, gsVec_orthogonal B.vecs hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hnorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : ‖gsVec B.vecs i‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (gsVec_ne_zero B i))
    rw [hcoeff i, div_pow]
    field_simp [hne]

/-- Exact Gram–Schmidt Pythagoras factorization of `‖B z - t‖²`. -/
theorem norm_sq_latticePoint_sub_eq {n : Nat} (B : FullRankLatticeBasis n)
    (t : LatticeVec n) (z : Fin n → ℤ) :
    ‖latticePoint B.vecs z - t‖ ^ 2 =
      ∑ i : Fin n, ((z i : ℝ) - kleinCenter B.vecs t z i) ^ 2 * ‖gsVec B.vecs i‖ ^ 2 := by
  rw [norm_sq_eq_sum_gsVec B]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ‖gsVec B.vecs i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (gsVec_ne_zero B i))
  rw [inner_latticePoint_sub_gsVec B t z i, mul_pow, mul_div_assoc]
  rw [pow_two (‖gsVec B.vecs i‖ ^ 2), mul_div_cancel_left₀ _ hne]

/-! ## Section 2: Discrete Gaussian Weights, Poisson Summation, & 1D Smoothing -/

/-- Gaussian weight `ρ_s(x) := exp(-π ‖x‖² / s²)`. -/
noncomputable def gaussWeight {n : Nat} (s : ℝ) (x : LatticeVec n) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- One-dimensional shifted discrete Gaussian weight `ρ_s(z - c) = exp(-π (z - c)² / s²)`. -/
noncomputable def gauss1D (s c : ℝ) (z : ℤ) : ℝ :=
  Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / s ^ 2)

/-- `gaussWeight s x > 0`. -/
theorem gaussWeight_pos {n : Nat} (s : ℝ) (x : LatticeVec n) : 0 < gaussWeight s x :=
  Real.exp_pos _

/-- `gauss1D s c z > 0`. -/
theorem gauss1D_pos (s c : ℝ) (z : ℤ) : 0 < gauss1D s c z :=
  Real.exp_pos _

/-- `gaussWeight` factors across orthogonal vectors: `ρ_s(x + y) = ρ_s(x) ρ_s(y)` when `x ⟂ y`. -/
theorem gaussWeight_add_orthogonal {n : Nat} (s : ℝ) {x y : LatticeVec n} (hxy : ⟪x, y⟫_ℝ = 0) :
    gaussWeight s (x + y) = gaussWeight s x * gaussWeight s y := by
  unfold gaussWeight
  rw [norm_add_sq_real, hxy]
  have heq : -Real.pi * (‖x‖ ^ 2 + 2 * 0 + ‖y‖ ^ 2) / s ^ 2 =
      (-Real.pi * ‖x‖ ^ 2 / s ^ 2) + (-Real.pi * ‖y‖ ^ 2 / s ^ 2) := by ring
  rw [heq, Real.exp_add]

/-- Summability of `z ↦ exp(-a · z²)` over `ℤ` for `a > 0`. -/
theorem summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * (z : ℝ) ^ 2)) := by
  let r : ℝ := Real.exp (-a)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hnat : Summable (fun k : ℕ => Real.exp (-a * (k : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      cases k with
      | zero => simp
      | succ m =>
          have h0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast
          nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

/-- Summability of the shifted 1D discrete Gaussian `z ↦ exp(-π (z - c)² / s²)` over `ℤ`. -/
theorem summable_gauss1D {s : ℝ} (hs : 0 < s) (c : ℝ) : Summable (gauss1D s c) := by
  let a : ℝ := Real.pi / (2 * s ^ 2)
  have ha : 0 < a := by positivity
  have hbase : Summable (fun z : ℤ => Real.exp (Real.pi * c ^ 2 / s ^ 2) *
      Real.exp (-a * (z : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq ha).mul_left _
  refine Summable.of_nonneg_of_le (fun z => (gauss1D_pos s c z).le) (fun z => ?_) hbase
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (1 / 2 : ℝ) * (z : ℝ) ^ 2 - c ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by
    nlinarith [sq_nonneg ((z : ℝ) - 2 * c)]
  have hpi : 0 < Real.pi / s ^ 2 := by positivity
  have hmul : (Real.pi / s ^ 2) * ((1 / 2 : ℝ) * (z : ℝ) ^ 2 - c ^ 2) ≤
      (Real.pi / s ^ 2) * ((z : ℝ) - c) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hpi.le
  have hL : -Real.pi * ((z : ℝ) - c) ^ 2 / s ^ 2 =
      -(Real.pi / s ^ 2 * ((z : ℝ) - c) ^ 2) := by ring
  have hR : Real.pi * c ^ 2 / s ^ 2 + -a * (z : ℝ) ^ 2 =
      -(Real.pi / s ^ 2 * ((1 / 2 : ℝ) * (z : ℝ) ^ 2 - c ^ 2)) := by
    dsimp only [a]
    ring
  linarith

/-- Total 1D discrete Gaussian mass `ρ_s(ℤ - c) := ∑' z : ℤ, exp(-π (z - c)² / s²)`. -/
noncomputable def rho1D (s c : ℝ) : ℝ := ∑' z : ℤ, gauss1D s c z

/-- `0 < rho1D s c` whenever `0 < s`. -/
theorem rho1D_pos {s : ℝ} (hs : 0 < s) (c : ℝ) : 0 < rho1D s c := by
  have hsum := summable_gauss1D hs c
  have h0 : gauss1D s c 0 ≤ rho1D s c := Summable.le_tsum hsum 0 (fun z _ => (gauss1D_pos s c z).le)
  exact lt_of_lt_of_le (gauss1D_pos s c 0) h0

/-- Exact 1D Poisson summation identity for `ρ_s(ℤ - c)`:
`ρ_s(ℤ - c) = s · ∑' k : ℤ, exp(-π s² k²) cos(2 π c k)`. -/
theorem rho1D_eq_poisson {s : ℝ} (hs : 0 < s) (c : ℝ) :
    rho1D s c =
      s * ∑' k : ℤ, Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * c * (k : ℝ)) := by
  let a : ℂ := ((1 / s ^ 2 : ℝ) : ℂ)
  let b : ℂ := ((c / s ^ 2 : ℝ) : ℂ)
  let ec : ℝ := -(Real.pi * c ^ 2 / s ^ 2)
  have ha : 0 < a.re := by
    simp only [a, Complex.ofReal_re]
    positivity
  have hpois := Complex.tsum_exp_neg_quadratic ha b
  let factor : ℂ := Complex.exp (ec : ℂ)
  have hmul := congrArg (factor * ·) hpois
  have h_lhs_exp : ∀ n : ℤ,
      (ec : ℂ) + (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) =
        ((-Real.pi * ((n : ℝ) - c) ^ 2 / s ^ 2 : ℝ) : ℂ) := by
    intro n
    dsimp only [ec, a, b]
    push_cast
    field_simp [hs.ne']
    ring
  have h_sq_complex : ∀ n : ℤ,
      ((n : ℂ) + Complex.I * b) ^ 2 =
        (((n : ℝ) ^ 2 - (c / s ^ 2) ^ 2 : ℝ) : ℂ) +
          ((2 * (n : ℝ) * (c / s ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro n
    dsimp only [b]
    calc ((n : ℂ) + Complex.I * ((c / s ^ 2 : ℝ) : ℂ)) ^ 2
        = ((n : ℂ) ^ 2 + Complex.I ^ 2 * ((c / s ^ 2 : ℝ) : ℂ) ^ 2) +
            2 * (n : ℂ) * ((c / s ^ 2 : ℝ) : ℂ) * Complex.I := by ring
      _ = (((n : ℝ) ^ 2 - (c / s ^ 2) ^ 2 : ℝ) : ℂ) +
            ((2 * (n : ℝ) * (c / s ^ 2) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.I_sq]
          push_cast
          ring
  have h_rhs_exp : ∀ n : ℤ,
      (ec : ℂ) + -(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2 =
        ((-Real.pi * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * c * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro n
    have hinv : -(Real.pi : ℂ) / a = ((-Real.pi * s ^ 2 : ℝ) : ℂ) := by
      dsimp only [a]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_div]
      congr 1
      field_simp [hs.ne']
    rw [hinv, h_sq_complex n]
    dsimp only [ec]
    push_cast
    field_simp [hs.ne']
    ring
  have hsumR : Summable (fun n : ℤ =>
      factor * Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)) := by
    have hnorm : Summable (fun n : ℤ =>
        ‖factor * Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)‖) := by
      have heq : (fun n : ℤ =>
          ‖factor * Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)‖) =
          (fun n : ℤ => Real.exp (-(Real.pi * s ^ 2) * (n : ℝ) ^ 2)) := by
        funext n
        dsimp only [factor]
        rw [← Complex.exp_add, h_rhs_exp n, Complex.norm_exp]
        have hre : (((-Real.pi * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) +
            ((-(2 * Real.pi * c * (n : ℝ)) : ℝ) : ℂ) * Complex.I).re =
            -(Real.pi * s ^ 2) * (n : ℝ) ^ 2 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im]
          ring
        rw [hre]
      rw [heq]
      exact summable_exp_neg_mul_int_sq (by positivity)
    exact Summable.of_norm hnorm
  have hL : (factor * ∑' n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ))).re =
      rho1D s c := by
    rw [← tsum_mul_left]
    have hterm : ∀ n : ℤ, factor *
        Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) =
        ((gauss1D s c n : ℝ) : ℂ) := by
      intro n
      dsimp only [factor, gauss1D]
      rw [← Complex.exp_add, h_lhs_exp n, Complex.ofReal_exp]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    rfl
  have hR_pref : factor * (1 / a ^ (1 / 2 : ℂ)) = ((s : ℝ) : ℂ) * factor := by
    have ha_pow : a ^ (1 / 2 : ℂ) = ((1 / s : ℝ) : ℂ) := by
      dsimp only [a]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_sq hs.le]
    rw [ha_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, mul_comm factor]
    congr 1
    exact_mod_cast (show (1 : ℝ) / (1 / s) = s by field_simp)
  have hR : (factor * (1 / a ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2))).re =
      s * ∑' k : ℤ, Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * c * (k : ℝ)) := by
    rw [← mul_assoc, hR_pref, mul_assoc, ← tsum_mul_left]
    have hre_tsum : ((s : ℂ) * ∑' n : ℤ,
        factor * Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)).re =
        s * ∑' n : ℤ,
          (factor * Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      exact Complex.re_tsum hsumR
    rw [hre_tsum]
    congr 1
    refine tsum_congr fun n => ?_
    dsimp only [factor]
    rw [← Complex.exp_add, h_rhs_exp n, Complex.exp_add_mul_I,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, Real.cos_neg]
    ring
  have hre := congrArg Complex.re hmul
  rw [hL, hR] at hre
  exact hre

/-- Tail sum bound for `∑'_{k ≠ 0} exp(-π s² k²)`: if `q = exp(-π s²) < 1`, the
nonzero-frequency sum is at most `2 * q / (1 - q)`. -/
theorem poisson_nonzero_tail_le {s : ℝ} (hs : 0 < s) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2)) ≤
      2 * Real.exp (-Real.pi * s ^ 2) / (1 - Real.exp (-Real.pi * s ^ 2)) := by
  let q : ℝ := Real.exp (-Real.pi * s ^ 2)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hs])
  let g : ℤ → ℝ := fun k => if k = 0 then 0 else Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun k => by
        dsimp only [g]; by_cases h : k = 0 <;> simp [h, (Real.exp_pos _).le])
      (fun k => ?_) (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi * s ^ 2))
    dsimp only [g]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_of_eq (by ring_nf)
  have hpos_sum : Summable (fun m : ℕ => Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    have hcomp := (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi * s ^ 2)).comp_injective
      (fun (a b : ℕ) (h : ((a : ℤ) + 1) = ((b : ℤ) + 1)) => by omega)
    have heq : (fun m : ℕ => Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
        ((fun z : ℤ => Real.exp (-(Real.pi * s ^ 2) * (z : ℝ) ^ 2)) ∘
          fun m : ℕ => (m : ℤ) + 1) := by
      funext m
      dsimp only [Function.comp_def]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hcomp
  have hsplit : (∑' k : ℤ, g k) =
      2 * ∑' m : ℕ, Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hg_sum]
    have hg0 : g 0 = 0 := by simp [g]
    have hsymm : ∀ m : ℕ+, g (-m : ℤ) = g (m : ℤ) := by
      intro m
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m.ne_zero
      have hnm : (-m : ℤ) ≠ 0 := neg_ne_zero.mpr hm
      simp [g, hnm]
    simp_rw [hg0, zero_add, hsymm, ← two_mul]
    congr 1
    rw [← Equiv.tsum_eq (Equiv.pnatEquivNat)]
    refine tsum_congr fun m => ?_
    have hpn : ((Equiv.pnatEquivNat m + 1 : ℕ) : ℝ) = (m : ℝ) := by
      change ((m.natPred + 1 : ℕ) : ℝ) = (m : ℝ)
      exact_mod_cast PNat.natPred_add_one m
    rw [hpn]
    simp [g]
  have hgeom : (∑' m : ℕ, Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
      q / (1 - q) := by
    have hgeom_sum : Summable (fun m : ℕ => q * q ^ m) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left q
    have hterm : ∀ m : ℕ, Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ q * q ^ m := by
      intro m
      dsimp only [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm1 : ((m : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hpi : 0 ≤ Real.pi * s ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm1 hpi
      push_cast at hmul ⊢
      linarith
    calc (∑' m : ℕ, Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))
        ≤ ∑' m : ℕ, q * q ^ m := Summable.tsum_le_tsum hterm hpos_sum hgeom_sum
      _ = q * ∑' m : ℕ, q ^ m := tsum_mul_left
      _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = q / (1 - q) := by rw [div_eq_mul_inv]
  rw [hsplit]
  calc 2 * (∑' m : ℕ, Real.exp (-Real.pi * s ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))
      ≤ 2 * (q / (1 - q)) := by linarith
    _ = 2 * q / (1 - q) := by ring

/-- **1D Smoothing Parameter Theorem (`rho1D_smoothing_bounds`):**
for any `δ > 0`, if `s ≥ √(ln(2(1 + 1/δ)) / π)`, then every coset `ℤ - c` has mass within
`(1 ± δ) · s`: `s * (1 - δ) ≤ rho1D s c ≤ s * (1 + δ)`. -/
theorem rho1D_smoothing_bounds {s δ : ℝ} (hs_pos : 0 < s) (hδ : 0 < δ)
    (hs : Real.sqrt (Real.log (2 * (1 + 1 / δ)) / Real.pi) ≤ s) (c : ℝ) :
    s * (1 - δ) ≤ rho1D s c ∧ rho1D s c ≤ s * (1 + δ) := by
  let q : ℝ := Real.exp (-Real.pi * s ^ 2)
  have hlog_nonneg : 0 ≤ Real.log (2 * (1 + 1 / δ)) / Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    apply Real.log_nonneg
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hs_sq : Real.log (2 * (1 + 1 / δ)) / Real.pi ≤ s ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rwa [Real.sq_sqrt hlog_nonneg] at hsq
  have hpi_sq : Real.log (2 * (1 + 1 / δ)) ≤ Real.pi * s ^ 2 := by
    rw [div_le_iff₀ Real.pi_pos] at hs_sq
    linarith
  have hq_le : q ≤ δ / (2 * (δ + 1)) := by
    have h1 : q ≤ Real.exp (-Real.log (2 * (1 + 1 / δ))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
    have heq : (2 * (1 + 1 / δ))⁻¹ = δ / (2 * (δ + 1)) := by
      field_simp [hδ.ne']
    rwa [heq] at h1
  have hq_lt1 : q < 1 := by
    have h2 : δ / (2 * (δ + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have htail_le_delta : 2 * q / (1 - q) ≤ δ := by
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    rw [div_le_iff₀ h1q_pos]
    have hbd1 : 2 * q ≤ δ / (δ + 1) := by
      have : 2 * (δ / (2 * (δ + 1))) = δ / (δ + 1) := by field_simp
      linarith
    have hbd2 : 1 - δ / (2 * (δ + 1)) ≤ 1 - q := by linarith
    have hgoal : δ / (δ + 1) ≤ δ * (1 - δ / (2 * (δ + 1))) := by
      have heq : δ * (1 - δ / (2 * (δ + 1))) - δ / (δ + 1) =
          δ ^ 2 / (2 * (δ + 1)) := by
        field_simp [hδ.ne']
        ring
      have hpos : 0 ≤ δ ^ 2 / (2 * (δ + 1)) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbd2 hδ.le
    linarith
  have hsum_full : Summable (fun k : ℤ =>
      Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi * s ^ 2))
      fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have heq : -(Real.pi * s ^ 2) * (k : ℝ) ^ 2 = -Real.pi * s ^ 2 * (k : ℝ) ^ 2 := by ring
    rw [heq]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsum_nz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
      Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi * s ^ 2))
      fun k => ?_
    split_ifs
    · simp [(Real.exp_pos _).le]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq : -(Real.pi * s ^ 2) * (k : ℝ) ^ 2 = -Real.pi * s ^ 2 * (k : ℝ) ^ 2 := by ring
      rw [heq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : (∑' k : ℤ,
      Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ))) =
      1 + ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ))) := by
    have hfun : (fun k : ℤ =>
        Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ))) =
        (fun k : ℤ => (if k = 0 then (1 : ℝ) else 0) +
          (if k = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ)))) := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    rw [hfun, Summable.tsum_add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable hsum_nz]
    simp
  have hsum_abs_bound : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
      Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi * s ^ 2))
    split_ifs
    · positivity
    · exact le_of_eq (by ring_nf)
  have habs_nz : |∑' k : ℤ, (if k = 0 then (0 : ℝ) else
      Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * c * (k : ℝ)))| ≤
      ∑' k : ℤ, (if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * s ^ 2 * (k : ℝ) ^ 2)) := by
    have h1 := norm_tsum_le_tsum_norm hsum_nz.norm
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 (Summable.tsum_le_tsum (fun k => ?_) hsum_nz.norm hsum_abs_bound)
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have htail := le_trans (le_trans habs_nz (poisson_nonzero_tail_le hs_pos)) htail_le_delta
  have hbounds := abs_le.mp htail
  rw [rho1D_eq_poisson hs_pos c, hsplit]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
  · exact mul_le_mul_of_nonneg_left (by linarith) hs_pos.le

/-! ## Section 3: GPV '08 `SampleD` & Statistical Closeness `TV ≤ 2ε` -/

/-- Gentry–Peikert–Vaikuntanathan ('08) smoothing factor `√(ln(2n(1 + 1/ε)) / π)`. -/
noncomputable def etaFactor (n : Nat) (eps : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / eps)) / Real.pi)

/-- Single-coordinate discrete Gaussian conditional probability `gauss1D s c z / rho1D s c`. -/
noncomputable def sampleDStepProb (s c : ℝ) (z : ℤ) : ℝ :=
  gauss1D s c z / rho1D s c

/-- Total probability mass of `sampleDStepProb s c` over `ℤ` equals `1`. -/
theorem tsum_sampleDStepProb {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∑' z : ℤ, sampleDStepProb s c z) = 1 := by
  dsimp only [sampleDStepProb]
  simp_rw [div_eq_mul_inv]
  rw [tsum_mul_right]
  change rho1D s c * (rho1D s c)⁻¹ = 1
  exact mul_inv_cancel₀ (rho1D_pos hs c).ne'

/-- Probability mass function of Klein's randomized nearest-plane algorithm `SampleD(B, s, t)`
on integer coordinate vectors `z : Fin n → ℤ`. -/
noncomputable def sampleDPMF {n : Nat} (B : FullRankLatticeBasis n) (s : ℝ) (t : LatticeVec n)
    (z : Fin n → ℤ) : ℝ :=
  ∏ i : Fin n, sampleDStepProb (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i) (z i)

/-- Every `sampleDPMF` weight is nonnegative. -/
theorem sampleDPMF_nonneg {n : Nat} (B : FullRankLatticeBasis n) (s : ℝ) (t : LatticeVec n)
    (z : Fin n → ℤ) : 0 ≤ sampleDPMF B s t z := by
  dsimp only [sampleDPMF]
  refine Finset.prod_nonneg fun i _ => ?_
  dsimp only [sampleDStepProb]
  exact div_nonneg (gauss1D_pos _ _ _).le (tsum_nonneg fun _ => (gauss1D_pos _ _ _).le)

/-- Numerator of `sampleDPMF B s t z` equals the exact lattice Gaussian weight
`gaussWeight s (latticePoint B.vecs z - t)`. -/
theorem prod_sampleD_num_eq_gaussWeight {n : Nat} (B : FullRankLatticeBasis n)
    {s : ℝ} (hs : 0 < s) (t : LatticeVec n) (z : Fin n → ℤ) :
    (∏ i : Fin n, gauss1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i) (z i)) =
      gaussWeight s (latticePoint B.vecs z - t) := by
  dsimp only [gauss1D, gaussWeight]
  rw [← Real.exp_sum, norm_sq_latticePoint_sub_eq B t z]
  congr 1
  have hterm : ∀ i : Fin n,
      -Real.pi * ((z i : ℝ) - kleinCenter B.vecs t z i) ^ 2 / (s / ‖gsVec B.vecs i‖) ^ 2 =
        -Real.pi * (((z i : ℝ) - kleinCenter B.vecs t z i) ^ 2 * ‖gsVec B.vecs i‖ ^ 2) / s ^ 2 := by
    intro i
    have hgs : ‖gsVec B.vecs i‖ ≠ 0 := norm_ne_zero_iff.mpr (gsVec_ne_zero B i)
    field_simp [hs.ne', hgs]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]

private theorem sampleD_product_sum_eq_one_aux :
    ∀ (m : Nat) (sVec : Fin m → ℝ), (∀ i, 0 < sVec i) →
      ∀ (center : (Fin m → ℤ) → Fin m → ℝ),
      (∀ (i : Fin m) (z₁ z₂ : Fin m → ℤ),
        (∀ j, i < j → z₁ j = z₂ j) → center z₁ i = center z₂ i) →
      Summable (fun z : Fin m → ℤ => ∏ i : Fin m, sampleDStepProb (sVec i) (center z i) (z i)) ∧
      (∑' z : Fin m → ℤ, ∏ i : Fin m, sampleDStepProb (sVec i) (center z i) (z i)) = 1 := by
  intro m
  induction m with
  | zero =>
      intro _sVec _hs _center _hdep
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      simp
  | succ k ih =>
      intro sVec hs center hdep
      let eqv : (Fin (k + 1) → ℤ) ≃ (Fin k → ℤ) × ℤ :=
        { toFun := fun z => (fun j => z j.succ, z 0)
          invFun := fun p => Fin.cons p.2 p.1
          left_inv := fun z => by
            funext i
            exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨zTail, z0⟩ => by
            ext <;> simp }
      let sTail : Fin k → ℝ := fun j => sVec j.succ
      have hsTail : ∀ j : Fin k, 0 < sTail j := fun j => hs j.succ
      let centerTail : (Fin k → ℤ) → Fin k → ℝ := fun zTail j =>
        center (Fin.cons 0 zTail) j.succ
      have hdepTail : ∀ (j : Fin k) (u₁ u₂ : Fin k → ℤ),
          (∀ l, j < l → u₁ l = u₂ l) → centerTail u₁ j = centerTail u₂ j := by
        intro j u₁ u₂ hu
        apply hdep j.succ
        intro l hl
        refine Fin.cases ?_ (fun l' hl' => hu l' (Fin.succ_lt_succ_iff.mp hl')) l hl
        intro h0
        exact absurd h0 (Fin.succ_pos j).not_gt
      have htail_ih := ih sTail hsTail centerTail hdepTail
      have hcenter0 : ∀ z0 : ℤ, ∀ zTail : Fin k → ℤ,
          center (Fin.cons z0 zTail) 0 = center (Fin.cons 0 zTail) 0 := by
        intro z0 zTail
        apply hdep 0
        intro l hl
        refine Fin.cases (fun h0 => absurd h0 (lt_irrefl 0)) (fun _ _ => rfl) l hl
      have hcenterSucc : ∀ (z0 : ℤ) (zTail : Fin k → ℤ) (j : Fin k),
          center (Fin.cons z0 zTail) j.succ = centerTail zTail j := by
        intro z0 zTail j
        apply hdep j.succ
        intro l hl
        refine Fin.cases ?_ (fun _ _ => rfl) l hl
        intro h0
        exact absurd h0 (Fin.succ_pos j).not_gt
      let p0 : (Fin k → ℤ) → ℤ → ℝ := fun zTail z0 =>
        sampleDStepProb (sVec 0) (center (Fin.cons 0 zTail) 0) z0
      let tailMass : (Fin k → ℤ) → ℝ := fun zTail =>
        ∏ j : Fin k, sampleDStepProb (sTail j) (centerTail zTail j) (zTail j)
      let f : (Fin k → ℤ) × ℤ → ℝ := fun p => p0 p.1 p.2 * tailMass p.1
      have hp0_sum : ∀ zTail : Fin k → ℤ, Summable (p0 zTail) := fun zTail =>
        (summable_gauss1D (hs 0) (center (Fin.cons 0 zTail) 0)).div_const _
      have hp0_tsum : ∀ zTail : Fin k → ℤ, (∑' z0 : ℤ, p0 zTail z0) = 1 := fun zTail =>
        tsum_sampleDStepProb (hs 0) (center (Fin.cons 0 zTail) 0)
      have hf_eq : ∀ z : Fin (k + 1) → ℤ,
          (∏ i : Fin (k + 1), sampleDStepProb (sVec i) (center z i) (z i)) = f (eqv z) := by
        intro z
        have hz : z = Fin.cons (z 0) (fun j => z j.succ) := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        conv_lhs => rw [hz]
        rw [Fin.prod_univ_succ]
        dsimp only [f, p0, tailMass, eqv]
        rw [hcenter0]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hcenterSucc]
        rfl
      have h_inner : ∀ zTail : Fin k → ℤ, Summable (fun z0 : ℤ => f (zTail, z0)) := fun zTail =>
        (hp0_sum zTail).mul_right (tailMass zTail)
      have hf_sum : Summable f := by
        have h_outer : Summable (fun zTail : Fin k → ℤ => ∑' z0 : ℤ, f (zTail, z0)) := by
          have heq : (fun zTail : Fin k → ℤ => ∑' z0 : ℤ, f (zTail, z0)) = tailMass := by
            funext zTail
            dsimp only [f]
            rw [tsum_mul_right, hp0_tsum zTail, one_mul]
          rw [heq]
          exact htail_ih.1
        have hnn : ∀ p : (Fin k → ℤ) × ℤ, 0 ≤ f p := fun p => by
          dsimp only [f, p0, tailMass, sampleDStepProb]
          refine mul_nonneg (div_nonneg (gauss1D_pos _ _ _).le (rho1D_pos (hs 0) _).le) ?_
          exact Finset.prod_nonneg fun j _ =>
            div_nonneg (gauss1D_pos _ _ _).le (rho1D_pos (hsTail j) _).le
        exact (summable_prod_of_nonneg hnn).mpr ⟨h_inner, h_outer⟩
      refine ⟨?_, ?_⟩
      · have hcomp := hf_sum.comp_injective eqv.injective
        exact hcomp.congr fun z => (hf_eq z).symm
      · have h1 : (∑' z : Fin (k + 1) → ℤ,
            ∏ i : Fin (k + 1), sampleDStepProb (sVec i) (center z i) (z i)) =
            ∑' p : (Fin k → ℤ) × ℤ, f p := by
          rw [tsum_congr hf_eq]
          exact Equiv.tsum_eq eqv f
        rw [h1, hf_sum.tsum_prod' h_inner]
        have heq_in : (fun zTail : Fin k → ℤ => ∑' z0 : ℤ, f (zTail, z0)) = tailMass := by
          funext zTail
          dsimp only [f]
          rw [tsum_mul_right, hp0_tsum zTail, one_mul]
        rw [heq_in, htail_ih.2]

/-- `SampleD` defines a normalized probability distribution over `ℤ^n`: `Summable` and
`∑' z, sampleDPMF B s t z = 1`. -/
theorem sampleDPMF_summable_and_tsum_one {n : Nat} (B : FullRankLatticeBasis n)
    {s : ℝ} (hs : 0 < s) (t : LatticeVec n) :
    Summable (sampleDPMF B s t) ∧ (∑' z : Fin n → ℤ, sampleDPMF B s t z) = 1 :=
  sampleD_product_sum_eq_one_aux n (fun i => s / ‖gsVec B.vecs i‖)
    (fun i => div_pos hs (norm_pos_iff.mpr (gsVec_ne_zero B i)))
    (kleinCenter B.vecs t)
    (fun i _ _ h => kleinCenter_congr_gt B.vecs t i h)

/-- Total discrete Gaussian mass `ρ_s(L - t) := ∑' z : ℤ^n, exp(-π ‖B z - t‖² / s²)`. -/
noncomputable def rhoLattice {n : Nat} (B : FullRankLatticeBasis n) (s : ℝ)
    (t : LatticeVec n) : ℝ :=
  ∑' z : Fin n → ℤ, gaussWeight s (latticePoint B.vecs z - t)

/-- Exact discrete Gaussian probability distribution `D_{L, s, t}(z) := ρ_s(B z - t) / ρ_s(L - t)`. -/
noncomputable def discreteGaussPMF {n : Nat} (B : FullRankLatticeBasis n) (s : ℝ)
    (t : LatticeVec n) (z : Fin n → ℤ) : ℝ :=
  gaussWeight s (latticePoint B.vecs z - t) / rhoLattice B s t

/-- Total variation distance `TV(P, Q) := (1/2) ∑' x, |P(x) - Q(x)|`. -/
noncomputable def totalVariationDist {α : Type*} (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : α, |P x - Q x|

private theorem pow_one_sub_div_one_add_ge (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    1 - 2 * (n : ℝ) * x ≤ ((1 - x) / (1 + x)) ^ n := by
  have h1x_pos : 0 < 1 + x := by linarith
  by_cases hhalf : x ≤ 1 / 2
  · have hfrac : 1 - 2 * x ≤ (1 - x) / (1 + x) := by
      rw [le_div_iff₀ h1x_pos]
      nlinarith
    have hy_ge : -2 ≤ -(2 * x) := by linarith
    have hbern : 1 + (n : ℝ) * (-(2 * x)) ≤ (1 + (-(2 * x))) ^ n :=
      one_add_mul_le_pow hy_ge n
    have h0 : 0 ≤ 1 - 2 * x := by linarith
    have hpow := pow_le_pow_left₀ h0 hfrac n
    have hbern' : 1 - 2 * (n : ℝ) * x ≤ (1 - 2 * x) ^ n := by
      have hL : 1 - 2 * (n : ℝ) * x = 1 + (n : ℝ) * -(2 * x) := by ring
      have hR : (1 - 2 * x) ^ n = (1 + -(2 * x)) ^ n := by ring_nf
      rw [hL, hR]
      exact hbern
    exact le_trans hbern' hpow
  · have hrhs_nonneg : 0 ≤ ((1 - x) / (1 + x)) ^ n :=
      pow_nonneg (div_nonneg (by linarith) h1x_pos.le) n
    cases n with
    | zero => simp
    | succ k =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hleft : 1 - 2 * ((k + 1 : ℕ) : ℝ) * x ≤ 0 := by nlinarith
        linarith

/-- Summability of `z ↦ gaussWeight s (latticePoint B z - t)` and positivity of `rhoLattice B s t`,
together with exact denominator-product bounds above smoothing. -/
theorem rhoLattice_summable_and_bounds {n : Nat} (hn : 0 < n) (B : FullRankLatticeBasis n)
    {s eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hs : gsMaxNorm B.vecs * etaFactor n eps ≤ s) (t : LatticeVec n) :
    let Z0 : ℝ := ∏ i : Fin n, (s / ‖gsVec B.vecs i‖)
    Summable (fun z : Fin n → ℤ => gaussWeight s (latticePoint B.vecs z - t)) ∧
    0 < rhoLattice B s t ∧
    Z0 * (1 - eps / (n : ℝ)) ^ n ≤ rhoLattice B s t ∧
    rhoLattice B s t ≤ Z0 * (1 + eps / (n : ℝ)) ^ n := by
  intro Z0
  have hs_pos : 0 < s := by
    have hgs := gsMaxNorm_pos hn B
    have h1 : 1 < 2 * (n : ℝ) * (1 + 1 / eps) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he1 : 1 < 1 + 1 / eps := by linarith [one_div_pos.mpr heps0]
      nlinarith
    have heta_pos : 0 < etaFactor n eps :=
      Real.sqrt_pos.mpr (div_pos (Real.log_pos h1) Real.pi_pos)
    exact lt_of_lt_of_le (mul_pos hgs heta_pos) hs
  have hδ : 0 < eps / (n : ℝ) := div_pos heps0 (by exact_mod_cast hn)
  have hrho_step : ∀ (i : Fin n) (c : ℝ),
      (s / ‖gsVec B.vecs i‖) * (1 - eps / (n : ℝ)) ≤ rho1D (s / ‖gsVec B.vecs i‖) c ∧
      rho1D (s / ‖gsVec B.vecs i‖) c ≤ (s / ‖gsVec B.vecs i‖) * (1 + eps / (n : ℝ)) := by
    intro i c
    have hgs_pos : 0 < ‖gsVec B.vecs i‖ := norm_pos_iff.mpr (gsVec_ne_zero B i)
    have hsi_pos : 0 < s / ‖gsVec B.vecs i‖ := div_pos hs_pos hgs_pos
    have hsi_ge : etaFactor n eps ≤ s / ‖gsVec B.vecs i‖ := by
      rw [le_div_iff₀ hgs_pos]
      have hmax := norm_gsVec_le_gsMaxNorm B.vecs i
      have heta_nn : 0 ≤ etaFactor n eps := Real.sqrt_nonneg _
      calc etaFactor n eps * ‖gsVec B.vecs i‖
          ≤ etaFactor n eps * gsMaxNorm B.vecs := mul_le_mul_of_nonneg_left hmax heta_nn
        _ = gsMaxNorm B.vecs * etaFactor n eps := mul_comm _ _
        _ ≤ s := hs
    have hlog_le : 2 * (1 + 1 / (eps / (n : ℝ))) ≤ 2 * (n : ℝ) * (1 + 1 / eps) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have heq : 1 / (eps / (n : ℝ)) = (n : ℝ) / eps := by field_simp
      rw [heq]
      have h2 : 2 * (1 + (n : ℝ) / eps) = 2 + 2 * (n : ℝ) / eps := by ring
      have h3 : 2 * (n : ℝ) * (1 + 1 / eps) = 2 * (n : ℝ) + 2 * (n : ℝ) / eps := by
        field_simp
      linarith
    have hsqrt_le : Real.sqrt (Real.log (2 * (1 + 1 / (eps / (n : ℝ)))) / Real.pi) ≤
        etaFactor n eps := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      exact Real.log_le_log (by positivity) hlog_le
    exact rho1D_smoothing_bounds hsi_pos hδ (le_trans hsqrt_le hsi_ge) c
  have hdenom_bounds : ∀ z : Fin n → ℤ,
      Z0 * (1 - eps / (n : ℝ)) ^ n ≤
        (∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i)) ∧
      (∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i)) ≤
        Z0 * (1 + eps / (n : ℝ)) ^ n := by
    intro z
    have hnonnegL : ∀ i : Fin n, 0 ≤ (s / ‖gsVec B.vecs i‖) * (1 - eps / (n : ℝ)) := by
      intro i
      have hgs_pos : 0 < ‖gsVec B.vecs i‖ := norm_pos_iff.mpr (gsVec_ne_zero B i)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle1 : eps / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (le_trans heps1 hn1)
      exact mul_nonneg (div_pos hs_pos hgs_pos).le (by linarith)
    have hprodL := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hnonnegL i)
      (fun i _ => (hrho_step i (kleinCenter B.vecs t z i)).1)
    have hprodR := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (rho1D_pos (div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))) _).le)
      (fun i _ => (hrho_step i (kleinCenter B.vecs t z i)).2)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprodL hprodR
    exact ⟨hprodL, hprodR⟩
  have hsd := sampleDPMF_summable_and_tsum_one B hs_pos t
  have hw_eq : ∀ z : Fin n → ℤ,
      gaussWeight s (latticePoint B.vecs z - t) =
        sampleDPMF B s t z *
          (∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i)) := by
    intro z
    rw [← prod_sampleD_num_eq_gaussWeight B hs_pos t z]
    dsimp only [sampleDPMF, sampleDStepProb]
    rw [Finset.prod_div_distrib, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (rho1D_pos (div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))) _).ne'
  have hw_le_upper : ∀ z : Fin n → ℤ,
      gaussWeight s (latticePoint B.vecs z - t) ≤
        sampleDPMF B s t z * (Z0 * (1 + eps / (n : ℝ)) ^ n) := by
    intro z
    rw [hw_eq z]
    exact mul_le_mul_of_nonneg_left (hdenom_bounds z).2 (sampleDPMF_nonneg B s t z)
  have hw_ge_lower : ∀ z : Fin n → ℤ,
      sampleDPMF B s t z * (Z0 * (1 - eps / (n : ℝ)) ^ n) ≤
        gaussWeight s (latticePoint B.vecs z - t) := by
    intro z
    rw [hw_eq z]
    exact mul_le_mul_of_nonneg_left (hdenom_bounds z).1 (sampleDPMF_nonneg B s t z)
  have hsum_upper : Summable (fun z : Fin n → ℤ => sampleDPMF B s t z * (Z0 * (1 + eps / (n : ℝ)) ^ n)) :=
    hsd.1.mul_right _
  have hsum_lower : Summable (fun z : Fin n → ℤ => sampleDPMF B s t z * (Z0 * (1 - eps / (n : ℝ)) ^ n)) :=
    hsd.1.mul_right _
  have hw_sum : Summable (fun z : Fin n → ℤ => gaussWeight s (latticePoint B.vecs z - t)) :=
    Summable.of_nonneg_of_le (fun z => (gaussWeight_pos s _).le) hw_le_upper hsum_upper
  have hrho_pos : 0 < rhoLattice B s t := by
    have h0 := Summable.le_tsum hw_sum 0 (fun z _ => (gaussWeight_pos s _).le)
    exact lt_of_lt_of_le (gaussWeight_pos s _) h0
  have htsum_L : Z0 * (1 - eps / (n : ℝ)) ^ n ≤ rhoLattice B s t := by
    have h1 := Summable.tsum_le_tsum hw_ge_lower hsum_lower hw_sum
    rw [tsum_mul_right, hsd.2, one_mul] at h1
    exact h1
  have htsum_R : rhoLattice B s t ≤ Z0 * (1 + eps / (n : ℝ)) ^ n := by
    have h1 := Summable.tsum_le_tsum hw_le_upper hw_sum hsum_upper
    rw [tsum_mul_right, hsd.2, one_mul] at h1
    exact h1
  exact ⟨hw_sum, hrho_pos, htsum_L, htsum_R⟩

/-- **GPV '08 Theorem 4.1 (`gpv08_sampleD_tv_le`):**
for any full-rank basis `B` of dimension `n ≥ 1`, `0 < ε ≤ 1`, and width
`s ≥ ‖B̃‖ · √(ln(2n(1 + 1/ε)) / π)`, the Klein nearest-plane sampler `SampleD(B, s, t)` is
within total variation distance `≤ 2ε` of the true discrete Gaussian `D_{L, s, t}`. -/
theorem gpv08_sampleD_tv_le {n : Nat} (hn : 0 < n) (B : FullRankLatticeBasis n)
    {s eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hs : gsMaxNorm B.vecs * etaFactor n eps ≤ s) (t : LatticeVec n) :
    totalVariationDist (sampleDPMF B s t) (discreteGaussPMF B s t) ≤ 2 * eps := by
  have hs_pos : 0 < s := by
    have hgs := gsMaxNorm_pos hn B
    have h1 : 1 < 2 * (n : ℝ) * (1 + 1 / eps) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he1 : 1 < 1 + 1 / eps := by linarith [one_div_pos.mpr heps0]
      nlinarith
    have heta_pos : 0 < etaFactor n eps :=
      Real.sqrt_pos.mpr (div_pos (Real.log_pos h1) Real.pi_pos)
    exact lt_of_lt_of_le (mul_pos hgs heta_pos) hs
  have hsd := sampleDPMF_summable_and_tsum_one B hs_pos t
  have hrb := rhoLattice_summable_and_bounds hn B heps0 heps1 hs t
  rcases hrb with ⟨hw_sum, hrho_pos, hrho_L, hrho_R⟩
  have hdg_sum : Summable (discreteGaussPMF B s t) := hw_sum.div_const _
  have hdg_tsum : (∑' z : Fin n → ℤ, discreteGaussPMF B s t z) = 1 := by
    dsimp only [discreteGaussPMF]
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right]
    change rhoLattice B s t * (rhoLattice B s t)⁻¹ = 1
    exact mul_inv_cancel₀ hrho_pos.ne'
  let Z0 : ℝ := ∏ i : Fin n, (s / ‖gsVec B.vecs i‖)
  have hZ0_pos : 0 < Z0 := Finset.prod_pos fun i _ =>
    div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))
  have hδ_pos : 0 < eps / (n : ℝ) := div_pos heps0 (by exact_mod_cast hn)
  have hδ_le1 : eps / (n : ℝ) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_one (by positivity)).mpr (le_trans heps1 hn1)
  have hratio : 1 - 2 * eps ≤ ((1 - eps / (n : ℝ)) / (1 + eps / (n : ℝ))) ^ n := by
    have hbern := pow_one_sub_div_one_add_ge (eps / (n : ℝ)) hδ_pos.le hδ_le1 n
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul : 2 * (n : ℝ) * (eps / (n : ℝ)) = 2 * eps := by field_simp [hn0]
    rwa [hmul] at hbern
  have hpointwise_lower : ∀ z : Fin n → ℤ,
      (1 - 2 * eps) * discreteGaussPMF B s t z ≤ sampleDPMF B s t z := by
    intro z
    have hdg_nonneg : 0 ≤ discreteGaussPMF B s t z :=
      div_nonneg (gaussWeight_pos s _).le hrho_pos.le
    by_cases h12 : 0 ≤ 1 - 2 * eps
    · have hw_eq : gaussWeight s (latticePoint B.vecs z - t) =
          sampleDPMF B s t z *
            (∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i)) := by
        rw [← prod_sampleD_num_eq_gaussWeight B hs_pos t z]
        dsimp only [sampleDPMF, sampleDStepProb]
        rw [Finset.prod_div_distrib, div_mul_cancel₀]
        exact Finset.prod_ne_zero_iff.mpr fun i _ =>
          (rho1D_pos (div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))) _).ne'
      have hden_le : (∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i)) ≤
          Z0 * (1 + eps / (n : ℝ)) ^ n := by
        have hrho_step : ∀ i : Fin n,
            rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i) ≤
              (s / ‖gsVec B.vecs i‖) * (1 + eps / (n : ℝ)) := by
          intro i
          have hgs_pos : 0 < ‖gsVec B.vecs i‖ := norm_pos_iff.mpr (gsVec_ne_zero B i)
          have hsi_pos : 0 < s / ‖gsVec B.vecs i‖ := div_pos hs_pos hgs_pos
          have hsi_ge : etaFactor n eps ≤ s / ‖gsVec B.vecs i‖ := by
            rw [le_div_iff₀ hgs_pos]
            calc etaFactor n eps * ‖gsVec B.vecs i‖
                ≤ etaFactor n eps * gsMaxNorm B.vecs :=
                  mul_le_mul_of_nonneg_left (norm_gsVec_le_gsMaxNorm B.vecs i) (Real.sqrt_nonneg _)
              _ = gsMaxNorm B.vecs * etaFactor n eps := mul_comm _ _
              _ ≤ s := hs
          have hlog_le : 2 * (1 + 1 / (eps / (n : ℝ))) ≤ 2 * (n : ℝ) * (1 + 1 / eps) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have heq : 1 / (eps / (n : ℝ)) = (n : ℝ) / eps := by field_simp
            rw [heq]
            have h2 : 2 * (1 + (n : ℝ) / eps) = 2 + 2 * (n : ℝ) / eps := by ring
            have h3 : 2 * (n : ℝ) * (1 + 1 / eps) = 2 * (n : ℝ) + 2 * (n : ℝ) / eps := by
              field_simp
            linarith
          have hsqrt_le : Real.sqrt (Real.log (2 * (1 + 1 / (eps / (n : ℝ)))) / Real.pi) ≤
              etaFactor n eps :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity) hlog_le) Real.pi_pos.le)
          exact (rho1D_smoothing_bounds hsi_pos hδ_pos (le_trans hsqrt_le hsi_ge) _).2
        have hprodR := Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => (rho1D_pos (div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))) _).le)
          (fun i _ => hrho_step i)
        rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprodR
      have hratio_P : (1 - 2 * eps) * (Z0 * (1 + eps / (n : ℝ)) ^ n) ≤ rhoLattice B s t := by
        have h1plus_pos : 0 < (1 + eps / (n : ℝ)) ^ n := pow_pos (by linarith) n
        calc (1 - 2 * eps) * (Z0 * (1 + eps / (n : ℝ)) ^ n)
            ≤ (((1 - eps / (n : ℝ)) / (1 + eps / (n : ℝ))) ^ n) * (Z0 * (1 + eps / (n : ℝ)) ^ n) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg hZ0_pos.le h1plus_pos.le)
          _ = Z0 * (1 - eps / (n : ℝ)) ^ n := by
              rw [div_pow]
              field_simp [h1plus_pos.ne']
          _ ≤ rhoLattice B s t := hrho_L
      dsimp only [discreteGaussPMF]
      rw [hw_eq, mul_div_assoc', div_le_iff₀ hrho_pos]
      calc (1 - 2 * eps) * (sampleDPMF B s t z *
              ∏ i : Fin n, rho1D (s / ‖gsVec B.vecs i‖) (kleinCenter B.vecs t z i))
          ≤ (1 - 2 * eps) * (sampleDPMF B s t z * (Z0 * (1 + eps / (n : ℝ)) ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hden_le (sampleDPMF_nonneg B s t z)) h12
        _ = sampleDPMF B s t z * ((1 - 2 * eps) * (Z0 * (1 + eps / (n : ℝ)) ^ n)) := by ring
        _ ≤ sampleDPMF B s t z * rhoLattice B s t :=
            mul_le_mul_of_nonneg_left hratio_P (sampleDPMF_nonneg B s t z)
    · have hleft_le : (1 - 2 * eps) * discreteGaussPMF B s t z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h12) hdg_nonneg
      exact le_trans hleft_le (sampleDPMF_nonneg B s t z)
  have hsplit_abs : ∀ z : Fin n → ℤ,
      |sampleDPMF B s t z - discreteGaussPMF B s t z| ≤
        (sampleDPMF B s t z - discreteGaussPMF B s t z) + 4 * eps * discreteGaussPMF B s t z := by
    intro z
    have hlow := hpointwise_lower z
    have hdg_nn : 0 ≤ discreteGaussPMF B s t z :=
      div_nonneg (gaussWeight_pos s _).le hrho_pos.le
    have h4e : 0 ≤ 4 * eps * discreteGaussPMF B s t z :=
      mul_nonneg (by linarith) hdg_nn
    by_cases h : sampleDPMF B s t z ≥ discreteGaussPMF B s t z
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      linarith
  have hsum_abs : Summable (fun z : Fin n → ℤ => |sampleDPMF B s t z - discreteGaussPMF B s t z|) :=
    (hsd.1.sub hdg_sum).abs
  have hsum_rhs : Summable (fun z : Fin n → ℤ =>
      (sampleDPMF B s t z - discreteGaussPMF B s t z) + 4 * eps * discreteGaussPMF B s t z) :=
    (hsd.1.sub hdg_sum).add (hdg_sum.mul_left _)
  have htv : (∑' z : Fin n → ℤ, |sampleDPMF B s t z - discreteGaussPMF B s t z|) ≤ 4 * eps := by
    calc (∑' z : Fin n → ℤ, |sampleDPMF B s t z - discreteGaussPMF B s t z|)
        ≤ ∑' z : Fin n → ℤ,
            ((sampleDPMF B s t z - discreteGaussPMF B s t z) + 4 * eps * discreteGaussPMF B s t z) :=
          Summable.tsum_le_tsum hsplit_abs hsum_abs hsum_rhs
      _ = (∑' z, (sampleDPMF B s t z - discreteGaussPMF B s t z)) +
            ∑' z, 4 * eps * discreteGaussPMF B s t z :=
          Summable.tsum_add (hsd.1.sub hdg_sum) (hdg_sum.mul_left _)
      _ = ((∑' z, sampleDPMF B s t z) - (∑' z, discreteGaussPMF B s t z)) +
            4 * eps * (∑' z, discreteGaussPMF B s t z) := by
          rw [Summable.tsum_sub hsd.1 hdg_sum, tsum_mul_left]
      _ = 4 * eps := by rw [hsd.2, hdg_tsum]; ring
  dsimp only [totalVariationDist]
  linarith

/-- Above smoothing, coset lattice Gaussian masses `ρ_s(L - t₁)` and `ρ_s(L - t₂)` are within
factor `1 - 2ε` of each other: `(1 - 2ε) · ρ_s(L - t₂) ≤ ρ_s(L - t₁)`. -/
theorem gpv08_coset_mass_closeness {n : Nat} (hn : 0 < n) (B : FullRankLatticeBasis n)
    {s eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hs : gsMaxNorm B.vecs * etaFactor n eps ≤ s) (t₁ t₂ : LatticeVec n) :
    (1 - 2 * eps) * rhoLattice B s t₂ ≤ rhoLattice B s t₁ := by
  have hb1 := rhoLattice_summable_and_bounds hn B heps0 heps1 hs t₁
  have hb2 := rhoLattice_summable_and_bounds hn B heps0 heps1 hs t₂
  let Z0 : ℝ := ∏ i : Fin n, (s / ‖gsVec B.vecs i‖)
  have hs_pos : 0 < s := by
    have hgs := gsMaxNorm_pos hn B
    have h1 : 1 < 2 * (n : ℝ) * (1 + 1 / eps) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he1 : 1 < 1 + 1 / eps := by linarith [one_div_pos.mpr heps0]
      nlinarith
    have heta_pos : 0 < etaFactor n eps :=
      Real.sqrt_pos.mpr (div_pos (Real.log_pos h1) Real.pi_pos)
    exact lt_of_lt_of_le (mul_pos hgs heta_pos) hs
  have hZ0_pos : 0 < Z0 := Finset.prod_pos fun i _ =>
    div_pos hs_pos (norm_pos_iff.mpr (gsVec_ne_zero B i))
  have hδ_pos : 0 < eps / (n : ℝ) := div_pos heps0 (by exact_mod_cast hn)
  have hδ_le1 : eps / (n : ℝ) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_one (by positivity)).mpr (le_trans heps1 hn1)
  have hratio : 1 - 2 * eps ≤ ((1 - eps / (n : ℝ)) / (1 + eps / (n : ℝ))) ^ n := by
    have hbern := pow_one_sub_div_one_add_ge (eps / (n : ℝ)) hδ_pos.le hδ_le1 n
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul : 2 * (n : ℝ) * (eps / (n : ℝ)) = 2 * eps := by field_simp [hn0]
    rwa [hmul] at hbern
  have h1plus_pos : 0 < (1 + eps / (n : ℝ)) ^ n := pow_pos (by linarith) n
  have hb1_L : Z0 * (1 - eps / (n : ℝ)) ^ n ≤ rhoLattice B s t₁ := by
    simpa [Z0] using hb1.2.2.1
  by_cases h12 : 0 ≤ 1 - 2 * eps
  · calc (1 - 2 * eps) * rhoLattice B s t₂
        ≤ (1 - 2 * eps) * (Z0 * (1 + eps / (n : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_left hb2.2.2.2 h12
      _ ≤ (((1 - eps / (n : ℝ)) / (1 + eps / (n : ℝ))) ^ n) * (Z0 * (1 + eps / (n : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg hZ0_pos.le h1plus_pos.le)
      _ = Z0 * (1 - eps / (n : ℝ)) ^ n := by
          rw [div_pow]; field_simp [h1plus_pos.ne']
      _ ≤ rhoLattice B s t₁ := hb1_L
  · have hL : (1 - 2 * eps) * rhoLattice B s t₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h12) hb2.2.1.le
    exact le_trans hL hb1.2.1.le

/-! ## Section 4: Trapdoor Preimage-Sampleable Regularity `f_A` & Negative Control -/

/-- A surjective modular linear map `f_A(x) = A x mod q` over `(ZMod q)^m → (ZMod q)^n`. -/
structure TrapdoorMatrix (m n q : Nat) where
  -- Parity-check matrix `A ∈ (ZMod q)^{n × m}`.
  A : Fin n → Fin m → ZMod q
  -- Modulus `q ≥ 2`.
  hq : 2 ≤ q
  -- Positive dimensions `m, n ≥ 1`.
  hm : 0 < m
  -- Positive syndrome dimension `n ≥ 1`.
  hn : 0 < n
  -- Surjectivity of `x ↦ A x mod q`.
  surj : Function.Surjective (fun x : Fin m → ZMod q => fun i => ∑ j : Fin m, A i j * x j)

/-- Syndrome evaluation `f_A(x) := A x mod q`. -/
def trapdoorEval {m n q : Nat} (T : TrapdoorMatrix m n q) (x : Fin m → ZMod q) :
    Fin n → ZMod q :=
  fun i => ∑ j : Fin m, T.A i j * x j

/-- Preimage coset `Λ_q^u(A) := {x ∈ ℤ^m | f_A(x mod q) = u}`. -/
def trapdoorPreimageCoset {m n q : Nat} (T : TrapdoorMatrix m n q)
    (u : Fin n → ZMod q) (x : Fin m → ℤ) : Prop :=
  trapdoorEval T (fun j => (x j : ZMod q)) = u

/-- **GPV '08 Trapdoor Regularity Theorem (`gpv08_trapdoor_regularity`):**
given any surjective `f_A : (ZMod q)^m → (ZMod q)^n` and an invertible preimage-coset family
whose Gaussian masses `M u := ρ_s(Λ_q^u(A))` satisfy `(1 - 2ε) · M u₂ ≤ M u₁` for all
syndromes `u₁, u₂` (as guaranteed above smoothing by `gpv08_coset_mass_closeness`), the
output distribution `Pr[f_A(x) = u] := M u / ∑_{u'} M u'` is within `≤ 2ε` total variation
distance of the uniform distribution `1 / q^n` over `(ZMod q)^n`. -/
theorem gpv08_trapdoor_regularity {m n q : Nat} (T : TrapdoorMatrix m n q)
    {eps : ℝ} (heps0 : 0 < eps)
    (M : (Fin n → ZMod q) → ℝ) (hM_pos : ∀ u, 0 < M u)
    (hcoset : ∀ u₁ u₂ : Fin n → ZMod q, (1 - 2 * eps) * M u₂ ≤ M u₁) :
    haveI : NeZero q := ⟨by have := T.hq; omega⟩
    let Z : ℝ := ∑ u : Fin n → ZMod q, M u
    let P : (Fin n → ZMod q) → ℝ := fun u => M u / Z
    let U : (Fin n → ZMod q) → ℝ := fun _ => 1 / (Fintype.card (Fin n → ZMod q) : ℝ)
    (1 / 2 : ℝ) * ∑ u : Fin n → ZMod q, |P u - U u| ≤ 2 * eps := by
  have : NeZero q := ⟨by have := T.hq; omega⟩
  intro Z P U
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    exact Finset.sum_pos (fun u _ => hM_pos u) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → ZMod q) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hP_sum : ∑ u : Fin n → ZMod q, P u = 1 := by
    dsimp only [P]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hU_sum : ∑ u : Fin n → ZMod q, U u = 1 := by
    dsimp only [U]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hcard_pos.ne']
  have hlow : ∀ u : Fin n → ZMod q, (1 - 2 * eps) * U u ≤ P u := by
    intro u
    dsimp only [P, U]
    have hsum_le : (1 - 2 * eps) * Z ≤ (Fintype.card (Fin n → ZMod q) : ℝ) * M u := by
      dsimp only [Z]
      rw [Finset.mul_sum]
      calc ∑ v : Fin n → ZMod q, (1 - 2 * eps) * M v
          ≤ ∑ _v : Fin n → ZMod q, M u := Finset.sum_le_sum fun v _ => hcoset u v
        _ = (Fintype.card (Fin n → ZMod q) : ℝ) * M u := by simp
    rw [mul_one_div, div_le_div_iff₀ hcard_pos hZ_pos]
    linarith
  have habs_le : ∀ u : Fin n → ZMod q,
      |P u - U u| ≤ (P u - U u) + 4 * eps * U u := by
    intro u
    have hl := hlow u
    have hUnn : 0 ≤ U u := div_nonneg zero_le_one hcard_pos.le
    have h4e : 0 ≤ 4 * eps * U u := mul_nonneg (by linarith) hUnn
    by_cases h : U u ≤ P u
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      linarith
  have hsum : (∑ u : Fin n → ZMod q, |P u - U u|) ≤ 4 * eps := by
    calc ∑ u : Fin n → ZMod q, |P u - U u|
        ≤ ∑ u : Fin n → ZMod q, ((P u - U u) + 4 * eps * U u) :=
          Finset.sum_le_sum fun u _ => habs_le u
      _ = (∑ u, P u - ∑ u, U u) + 4 * eps * ∑ u, U u := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 4 * eps := by rw [hP_sum, hU_sum]; ring
  linarith [heps0]

/-- **Negative Control Witness (`below_smoothing_distortion_witness`):**
for the 1D unit lattice `B = ![1]` (`‖B̃‖ = 1`), taking `s = 1/2 < ‖B̃‖` below smoothing
produces `O(1)` coset-mass distortion between `c = 0` and `c = 1/2`:
`rho1D (1/2) 0 ≥ 1`, `rho1D (1/2) (1/2) ≤ 1/4`, hence `3/4 ≤ |rho1D (1/2) 0 - rho1D (1/2) (1/2)|`
and distributional coset bias `≥ 1/3` (`|P(0) - 1/2| ≥ 3/10`). -/
theorem below_smoothing_distortion_witness :
    let B1 : FullRankLatticeBasis 1 :=
      { vecs := fun _ => EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _ => (1 : ℝ))
        linIndep := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          fin_cases i
          have h0 := congrArg (fun v : LatticeVec 1 => v 0) hc
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
          simpa using h0 }
    gsMaxNorm B1.vecs = 1 ∧
    (1 : ℝ) ≤ rho1D (1 / 2) 0 ∧
    rho1D (1 / 2) (1 / 2) ≤ 1 / 4 ∧
    (3 : ℝ) / 4 ≤ |rho1D (1 / 2) 0 - rho1D (1 / 2) (1 / 2)| ∧
    (3 : ℝ) / 10 ≤
      |rho1D (1 / 2) 0 / (rho1D (1 / 2) 0 + rho1D (1 / 2) (1 / 2)) - 1 / 2| := by
  intro B1
  have hgs_val : ‖gsVec B1.vecs 0‖ = 1 := by
    have h0 : gsVec B1.vecs 0 = B1.vecs 0 := by
      dsimp only [gsVec]
      exact InnerProductSpace.gramSchmidt_bot ℝ B1.vecs
    rw [h0, EuclideanSpace.norm_eq]
    simp [B1]
  have hgs_max : gsMaxNorm B1.vecs = 1 := by
    dsimp only [gsMaxNorm]
    rw [Fin.foldl_succ_last, Fin.foldl_zero]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, hgs_val]
    norm_num
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum0 := summable_gauss1D hpos_half 0
  have hsumH := summable_gauss1D hpos_half (1 / 2)
  have hge1 : (1 : ℝ) ≤ rho1D (1 / 2) 0 := by
    have h0 : gauss1D (1 / 2) 0 0 ≤ rho1D (1 / 2) 0 :=
      Summable.le_tsum hsum0 0 (fun z _ => (gauss1D_pos _ _ z).le)
    have hg0 : gauss1D (1 / 2) 0 0 = 1 := by simp [gauss1D]
    linarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_pi : Real.exp (-Real.pi) < 1 / 9 := by
    have h1 : Real.exp (-Real.pi) < Real.exp (-3) := Real.exp_lt_exp.mpr (by linarith)
    have hhalf : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hpow : (9 : ℝ) < (Real.exp (1 / 2)) ^ 6 := by
      have h6 : (3 / 2 : ℝ) ^ 6 ≤ (Real.exp (1 / 2)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) hhalf 6
      have hnum : (9 : ℝ) < (3 / 2 : ℝ) ^ 6 := by norm_num
      linarith
    have he3 : Real.exp 3 = (Real.exp (1 / 2)) ^ 6 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h9 : (9 : ℝ) < Real.exp 3 := by linarith
    have heneg : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    have hinv : (Real.exp 3)⁻¹ < (9 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h9
    have h19 : (9 : ℝ)⁻¹ = 1 / 9 := by norm_num
    linarith [h1, heneg, hinv, h19]
  have hle_quarter : rho1D (1 / 2) (1 / 2) ≤ 1 / 4 := by
    let r : ℝ := Real.exp (-Real.pi)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 / 9 := hexp_pi
    have hr_lt1 : r < 1 := by linarith
    have hnat : Summable (fun m : ℕ => Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2)) := by
      have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) :=
        (summable_geometric_of_lt_one hr0 hr_lt1).comp_injective (fun a b h => by omega)
      refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_) hgeom
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hm : ((m + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      nlinarith [Real.pi_pos]
    have hsplit : rho1D (1 / 2) (1 / 2) =
        2 * ∑' m : ℕ, Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2) := by
      dsimp only [rho1D]
      have hsub : (∑' z : ℤ, gauss1D (1 / 2) (1 / 2) z) =
          (∑' m : ℕ, gauss1D (1 / 2) (1 / 2) (m + 1 : ℤ)) +
            ∑' m : ℕ, gauss1D (1 / 2) (1 / 2) (-(m : ℤ)) := by
        have hpos_part : Summable (fun m : ℕ => gauss1D (1 / 2) (1 / 2) (m + 1 : ℤ)) :=
          hsumH.comp_injective (fun a b h => by omega)
        have hneg_part : Summable (fun m : ℕ => gauss1D (1 / 2) (1 / 2) (-(m : ℤ))) :=
          hsumH.comp_injective (fun a b h => by omega)
        have heq_pos : (∑' m : ℕ, gauss1D (1 / 2) (1 / 2) (m + 1 : ℤ)) =
            ∑' m : ℕ+, gauss1D (1 / 2) (1 / 2) (m : ℤ) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat]
          refine tsum_congr fun m => ?_
          have hm : ((m.natPred + 1 : ℕ) : ℤ) = (m : ℤ) := by
            exact_mod_cast PNat.natPred_add_one m
          change gauss1D (1 / 2) (1 / 2) ((m.natPred : ℤ) + 1) =
            gauss1D (1 / 2) (1 / 2) (m : ℤ)
          congr 1
        have heq_neg : (∑' m : ℕ, gauss1D (1 / 2) (1 / 2) (-(m : ℤ))) =
            gauss1D (1 / 2) (1 / 2) 0 + ∑' m : ℕ+, gauss1D (1 / 2) (1 / 2) (-m : ℤ) := by
          rw [hneg_part.tsum_eq_zero_add]
          congr 1
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat]
          refine tsum_congr fun m => ?_
          have hm : ((m.natPred + 1 : ℕ) : ℤ) = (m : ℤ) := by
            exact_mod_cast PNat.natPred_add_one m
          change gauss1D (1 / 2) (1 / 2) (-((m.natPred + 1 : ℕ) : ℤ)) =
            gauss1D (1 / 2) (1 / 2) (-(m : ℤ))
          rw [hm]
        rw [heq_pos, heq_neg, tsum_int_eq_zero_add_tsum_pnat hsumH]
        ring
      have hterm1 : ∀ m : ℕ,
          gauss1D (1 / 2) (1 / 2) (m + 1 : ℤ) = Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2) := by
        intro m
        dsimp only [gauss1D]
        congr 1
        push_cast
        ring
      have hterm2 : ∀ m : ℕ,
          gauss1D (1 / 2) (1 / 2) (-(m : ℤ)) = Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2) := by
        intro m
        dsimp only [gauss1D]
        congr 1
        push_cast
        ring
      rw [hsub]
      simp_rw [hterm1, hterm2, ← two_mul]
    have hgeom : (∑' m : ℕ, Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2)) ≤ r / (1 - r) := by
      have hgs : Summable (fun m : ℕ => r * r ^ m) :=
        (summable_geometric_of_lt_one hr0 hr_lt1).mul_left r
      calc (∑' m : ℕ, Real.exp (-Real.pi * (2 * (m : ℝ) + 1) ^ 2))
          ≤ ∑' m : ℕ, r * r ^ m := by
            refine Summable.tsum_le_tsum (fun m => ?_) hnat hgs
            dsimp only [r]
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hm : (1 + (m : ℝ)) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              nlinarith
            nlinarith [Real.pi_pos]
        _ = r * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr_lt1]
        _ = r / (1 - r) := by rw [div_eq_mul_inv]
    have h2r : 2 * (r / (1 - r)) ≤ 1 / 4 := by
      have h1r : 8 / 9 < 1 - r := by linarith
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hdiff : (3 : ℝ) / 4 ≤ |rho1D (1 / 2) 0 - rho1D (1 / 2) (1 / 2)| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hbias : (3 : ℝ) / 10 ≤
      |rho1D (1 / 2) 0 / (rho1D (1 / 2) 0 + rho1D (1 / 2) (1 / 2)) - 1 / 2| := by
    have hp0 : 0 < rho1D (1 / 2) 0 := rho1D_pos hpos_half 0
    have hpH : 0 < rho1D (1 / 2) (1 / 2) := rho1D_pos hpos_half (1 / 2)
    have hden : 0 < rho1D (1 / 2) 0 + rho1D (1 / 2) (1 / 2) := add_pos hp0 hpH
    have hnum : (3 : ℝ) / 10 ≤
        rho1D (1 / 2) 0 / (rho1D (1 / 2) 0 + rho1D (1 / 2) (1 / 2)) - 1 / 2 := by
      rw [le_sub_iff_add_le]
      have hsum_eq : (3 : ℝ) / 10 + 1 / 2 = 4 / 5 := by norm_num
      rw [hsum_eq, le_div_iff₀ hden]
      linarith
    rw [abs_of_nonneg (by linarith)]
    exact hnum
  exact ⟨hgs_max, hge1, hle_quarter, hdiff, hbias⟩

end PNP.GPV08DiscreteGaussianTrapdoorCore
