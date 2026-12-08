/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BunThalerDualCompositionCore

/-!
# Spectral Sensitivity, Single-Bit Adversary Equivalences, and Exact Composition

This module formalizes Appendix A.1–A.3 (`Theorems 28` and `29`, and `Lemma 32`) of
Scott Aaronson, Shalev Ben-David, Robin Kothari, Shravas Rao, and Avishay Tal,
*"Degree vs. Approximate Degree and Quantum Implications of Huang's Sensitivity Theorem"*,
*STOC 2021*, pp. 1330–1342, `doi:10.1145/3406325.3451047` (preprint `arXiv:2010.12629`),
incorporating the single-bit adversary formulations of Špalek and Szegedy
(*Theory of Computing* 2(1):1–18, 2006, `doi:10.4086/toc.2006.v002a001`) and Koutsoupias
(*Theoretical Computer Science* 116(2):399–403, 1993, `doi:10.1016/0304-3975(93)90330-V`).

## Main Results

1. **Real Matrix Spectral Norm & Symmetric Nonnegative Perron–Frobenius (`Section 1`):**
   - Defines `vecNormSq`, `vecNorm`, and `matOpNorm` over finite real matrices `Matrix ι κ ℝ`,
     deriving attainment and operator-norm bounds directly from `Matrix.IsHermitian.spectral_theorem`
     applied to `Aᵀ * A`.
   - Proves `exists_nonneg_eigenvector_of_symm_nonneg`: every finite nonempty symmetric entrywise
     nonnegative matrix admits a nonnegative unit eigenvector with eigenvalue `matOpNorm A`.
2. **Eight-Way Equivalence (`Theorem 28`, `abkrt21_thm28_spectral_adv1_equiv`):**
   - Defines the sensitivity graph adjacency matrix `sensMatrix f`, spectral sensitivity
     `spectralSens f` (`λ(f)`), Koutsoupias complexity `koutsoupias f` (`K(f)`), positive and
     negative single-bit adversary bounds `adv1 f` (`SA₁(f) = Adv₁(f)`) and `adv1PM f`
     (`Adv₁^±(f)`), single-bit strong weighted adversary `swa1 f` (`SWA₁(f)`), single-bit minimax
     adversary `mm1 f` (`MM₁(f)`), and the primal/dual semidefinite programs `gsa1 f` (`GSA₁(f)`)
     and `gsa1Dual f`.
   - Proves `λ(f) = K(f) = Adv₁(f) = Adv₁^±(f) = SWA₁(f) = MM₁(f) = GSA₁(f) = GSA₁Dual(f)` for
     every total Boolean function `f : Assignment n → Bool`, constructing an explicit feasible
     `MM₁` weight scheme via connected-component Perron–Frobenius to close strong SDP duality
     without external optimization axioms, and verifying Slater strict feasibility for nonconstant
     `f`.
3. **Exact Block Composition (`Theorem 29`, `abkrt21_thm29_adv1_composition`) & One-Sided Bound:**
   - Proves `spectralSens (compBlock f g) = spectralSens f * spectralSens g` via the normalized
     tensor eigenvector lift (lower bound) and `MM₁` product weight scheme (upper bound).
   - Proves `Lemma 32` (`spectralSens_le_sqrt_sens0_mul_sens1`) directly from `MM₁`.
-/

set_option autoImplicit false

namespace PNP.SpectralSensitivityAdv1EquivCore

open scoped BigOperators Matrix
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore (compBlock blockEquiv blockEquiv_apply)

/-! ## Section 1: Real Matrix Spectral Norm & Symmetric Nonnegative Eigenvectors -/

section MatrixSpectralNorm

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, (v i)²` of a finite real vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, v i ^ 2

/-- Euclidean norm `‖v‖₂ = √(∑ i, (v i)²)` of a finite real vector. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- `vecNormSq v` equals `v ⬝ᵥ v`. -/
theorem vecNormSq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNormSq v = v ⬝ᵥ v := by
  simp [vecNormSq, dotProduct, sq]

/-- `vecNormSq v ≥ 0`. -/
theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `vecNorm v ≥ 0`. -/
theorem vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- `(vecNorm v)² = vecNormSq v`. -/
theorem vecNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

/-- `vecNormSq v = 0 ↔ v = 0`. -/
theorem vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp h i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [vecNormSq]

/-- `vecNormSq (c • v) = c² * vecNormSq v`. -/
theorem vecNormSq_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- `vecNorm (c • v) = |c| * vecNorm v`. -/
theorem vecNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm, vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, vecNorm]

/-- Entrywise absolute value preserves `vecNormSq`. -/
theorem vecNormSq_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNormSq (fun i => |v i|) = vecNormSq v := by
  simp [vecNormSq]

/-- Negation preserves `vecNormSq`. -/
theorem vecNormSq_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

/-- Cauchy–Schwarz inequality for finite real dot products: `(u ⬝ᵥ v)² ≤ ‖u‖₂² ‖v‖₂²`. -/
theorem dotProduct_sq_le_vecNormSq_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  simpa [dotProduct, vecNormSq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v

/-- Cauchy–Schwarz in norm form: `|u ⬝ᵥ v| ≤ ‖u‖₂ ‖v‖₂`. -/
theorem abs_dotProduct_le_vecNorm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact dotProduct_sq_le_vecNormSq_mul u v
  have hnn : 0 ≤ vecNorm u * vecNorm v := mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  nlinarith [sq_abs (u ⬝ᵥ v), abs_nonneg (u ⬝ᵥ v)]

/-- Polarized norm-square identity for a difference `u - v`. -/
theorem vecNormSq_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecNormSq (u - v) = vecNormSq u - 2 * (u ⬝ᵥ v) + vecNormSq v := by
  simp only [vecNormSq, Pi.sub_apply, dotProduct, sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Quadratic-form pullback `(A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v)`. -/
theorem vecNormSq_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    vecNormSq (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [vecNormSq_eq_dotProduct]
  calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = (Aᵀᵀ *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.transpose_transpose]
    _ = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v)).symm
    _ = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]

/-- Real spectral norm `‖A‖ = sup { u ⬝ᵥ (A *ᵥ v) | ‖u‖₂² = 1, ‖v‖₂² = 1 }`. -/
noncomputable def matOpNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
    vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) }

/-- Every bilinear form value `u ⬝ᵥ (A *ᵥ v)` on unit vectors is bounded by the Frobenius norm. -/
private theorem abs_bilinear_le_frob {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2) := by
  have h1 : (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ vecNormSq u * vecNormSq (A *ᵥ v) :=
    dotProduct_sq_le_vecNormSq_mul u (A *ᵥ v)
  have h2 : vecNormSq (A *ᵥ v) ≤ ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
    unfold vecNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := dotProduct_sq_le_vecNormSq_mul (fun j => A i j) v
    have hdot : (A *ᵥ v) i = (fun j => A i j) ⬝ᵥ v := rfl
    rw [hdot]
    rw [hv, mul_one] at hcs
    exact hcs
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : κ, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hsum_nn]
    rw [hu, one_mul] at h1
    exact h1.trans h2
  have hnn : 0 ≤ Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2) := Real.sqrt_nonneg _
  nlinarith [sq_abs (u ⬝ᵥ (A *ᵥ v)), abs_nonneg (u ⬝ᵥ (A *ᵥ v))]

/-- The unit-bilinear set defining `matOpNorm A` is bounded above. -/
theorem bddAbove_matOpNorm_set {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    BddAbove { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) } := by
  refine ⟨Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2), ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  exact (le_abs_self _).trans (abs_bilinear_le_frob A hu hv)

/-- `matOpNorm A ≥ 0`. -/
theorem matOpNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ matOpNorm A := by
  by_cases hne : ({ r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) }).Nonempty
  · obtain ⟨r, u, v, hu, hv, rfl⟩ := hne
    have hb := bddAbove_matOpNorm_set A
    have h1 : u ⬝ᵥ (A *ᵥ v) ≤ matOpNorm A := le_csSup hb ⟨u, v, hu, hv, rfl⟩
    have h2 : -(u ⬝ᵥ (A *ᵥ v)) ≤ matOpNorm A :=
      le_csSup hb ⟨-u, v, by rwa [vecNormSq_neg], hv, by simp⟩
    linarith
  · rw [matOpNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For unit vectors `u, v`, `u ⬝ᵥ (A *ᵥ v) ≤ matOpNorm A`. -/
theorem dotProduct_mulVec_le_matOpNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    u ⬝ᵥ (A *ᵥ v) ≤ matOpNorm A :=
  le_csSup (bddAbove_matOpNorm_set A) ⟨u, v, hu, hv, rfl⟩

/-- For unit vectors `u, v`, `|u ⬝ᵥ (A *ᵥ v)| ≤ matOpNorm A`. -/
theorem abs_dotProduct_mulVec_le_matOpNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ matOpNorm A := by
  rw [abs_le]
  refine ⟨?_, dotProduct_mulVec_le_matOpNorm A hu hv⟩
  have h := dotProduct_mulVec_le_matOpNorm A (u := -u) (v := v) (by rwa [vecNormSq_neg]) hv
  simp only [neg_dotProduct] at h
  linarith

/-- Bilinear bound for arbitrary vectors: `|u ⬝ᵥ (A *ᵥ v)| ≤ matOpNorm A * ‖u‖₂ * ‖v‖₂`. -/
theorem abs_dotProduct_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ matOpNorm A * vecNorm u * vecNorm v := by
  by_cases hu : u = 0
  · subst hu; simp [vecNorm, vecNormSq]
  by_cases hv : v = 0
  · subst hv; simp [vecNorm, vecNormSq]
  have hu_pos : 0 < vecNorm u := by
    have hsq : 0 < vecNormSq u :=
      lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hu))
    exact Real.sqrt_pos.mpr hsq
  have hv_pos : 0 < vecNorm v := by
    have hsq : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hv))
    exact Real.sqrt_pos.mpr hsq
  let u' : ι → ℝ := (vecNorm u)⁻¹ • u
  let v' : κ → ℝ := (vecNorm v)⁻¹ • v
  have hu' : vecNormSq u' = 1 := by
    rw [vecNormSq_smul, ← vecNorm_sq u, inv_pow]
    field_simp [hu_pos.ne']
  have hv' : vecNormSq v' = 1 := by
    rw [vecNormSq_smul, ← vecNorm_sq v, inv_pow]
    field_simp [hv_pos.ne']
  have hle := abs_dotProduct_mulVec_le_matOpNorm A hu' hv'
  have hscale : u' ⬝ᵥ (A *ᵥ v') = (vecNorm u)⁻¹ * (vecNorm v)⁻¹ * (u ⬝ᵥ (A *ᵥ v)) := by
    simp only [u', v', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
    abs_of_pos (inv_pos.mpr hv_pos)] at hle
  have hmul : (vecNorm u * vecNorm v) * ((vecNorm u)⁻¹ * (vecNorm v)⁻¹ * |u ⬝ᵥ (A *ᵥ v)|) ≤
      (vecNorm u * vecNorm v) * matOpNorm A :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg hu_pos.le hv_pos.le)
  have hsimp : (vecNorm u * vecNorm v) * ((vecNorm u)⁻¹ * (vecNorm v)⁻¹ * |u ⬝ᵥ (A *ᵥ v)|) =
      |u ⬝ᵥ (A *ᵥ v)| := by
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [hsimp] at hmul
  linarith

/-- Operator-norm bound on matrix-vector multiplication: `‖A *ᵥ v‖₂ ≤ matOpNorm A * ‖v‖₂`. -/
theorem vecNorm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    vecNorm (A *ᵥ v) ≤ matOpNorm A * vecNorm v := by
  by_cases hAv : A *ᵥ v = 0
  · rw [hAv]
    have h0 : vecNorm (0 : ι → ℝ) = 0 := by simp [vecNorm, vecNormSq]
    rw [h0]
    exact mul_nonneg (matOpNorm_nonneg A) (vecNorm_nonneg v)
  · have hpos : 0 < vecNorm (A *ᵥ v) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (vecNormSq_nonneg _)
        (Ne.symm (mt vecNormSq_eq_zero_iff.mp hAv)))
    have hbil := abs_dotProduct_mulVec_le A (A *ᵥ v) v
    have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = vecNorm (A *ᵥ v) ^ 2 := by
      rw [← vecNormSq_eq_dotProduct, vecNorm_sq]
    rw [hdot, abs_of_nonneg (sq_nonneg _), sq] at hbil
    nlinarith

/-- Upper-bound characterization of `matOpNorm A` via `‖A *ᵥ v‖₂ ≤ C * ‖v‖₂`. -/
theorem matOpNorm_le_of_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : κ → ℝ, vecNorm (A *ᵥ v) ≤ C * vecNorm v) :
    matOpNorm A ≤ C := by
  by_cases hne : ({ r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    calc u ⬝ᵥ (A *ᵥ v) ≤ |u ⬝ᵥ (A *ᵥ v)| := le_abs_self _
      _ ≤ vecNorm u * vecNorm (A *ᵥ v) := abs_dotProduct_le_vecNorm_mul u (A *ᵥ v)
      _ ≤ vecNorm u * (C * vecNorm v) := mul_le_mul_of_nonneg_left (h v) (vecNorm_nonneg u)
      _ = C := by rw [vecNorm, hu, vecNorm, hv, Real.sqrt_one]; ring
  · rw [matOpNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- Upper-bound characterization of `matOpNorm A` via bilinear forms on unit vectors. -/
theorem matOpNorm_le_of_bilinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : ι → ℝ) (v : κ → ℝ), vecNormSq u = 1 → vecNormSq v = 1 → u ⬝ᵥ (A *ᵥ v) ≤ C) :
    matOpNorm A ≤ C := by
  by_cases hne : ({ r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) }).Nonempty
  · exact csSup_le hne fun _ ⟨u, v, hu, hv, hr⟩ => hr ▸ h u v hu hv
  · rw [matOpNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- Transpose invariance: `matOpNorm Aᵀ = matOpNorm A`. -/
theorem matOpNorm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matOpNorm Aᵀ = matOpNorm A := by
  have heq : { r : ℝ | ∃ (u : κ → ℝ) (v : ι → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (Aᵀ *ᵥ v) } =
      { r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧ r = u ⬝ᵥ (A *ᵥ v) } := by
    ext r
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      refine ⟨v, u, hv, hu, ?_⟩
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    · rintro ⟨u, v, hu, hv, rfl⟩
      refine ⟨v, u, hv, hu, ?_⟩
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  simp only [matOpNorm, heq]

/-- Submultiplicativity: `matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B`. -/
theorem matOpNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  refine matOpNorm_le_of_mulVec (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B)) fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  calc vecNorm (A *ᵥ (B *ᵥ v))
      ≤ matOpNorm A * vecNorm (B *ᵥ v) := vecNorm_mulVec_le A (B *ᵥ v)
    _ ≤ matOpNorm A * (matOpNorm B * vecNorm v) :=
        mul_le_mul_of_nonneg_left (vecNorm_mulVec_le B v) (matOpNorm_nonneg A)
    _ = (matOpNorm A * matOpNorm B) * vecNorm v := by ring

/-- Triangle inequality for `matOpNorm`. -/
theorem matOpNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  refine matOpNorm_le_of_bilinear (add_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B))
    fun u v hu hv => ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (dotProduct_mulVec_le_matOpNorm A hu hv)
    (dotProduct_mulVec_le_matOpNorm B hu hv)

/-- Nonnegative scalar homogeneity of `matOpNorm`. -/
theorem matOpNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (A : Matrix ι κ ℝ) :
    matOpNorm (c • A) = |c| * matOpNorm A := by
  apply le_antisymm
  · refine matOpNorm_le_of_bilinear (mul_nonneg (abs_nonneg c) (matOpNorm_nonneg A))
      fun u v hu hv => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc c * (u ⬝ᵥ (A *ᵥ v)) ≤ |c * (u ⬝ᵥ (A *ᵥ v))| := le_abs_self _
      _ = |c| * |u ⬝ᵥ (A *ᵥ v)| := abs_mul _ _
      _ ≤ |c| * matOpNorm A := mul_le_mul_of_nonneg_left
          (abs_dotProduct_mulVec_le_matOpNorm A hu hv) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [matOpNorm_nonneg]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine matOpNorm_le_of_bilinear (div_nonneg (matOpNorm_nonneg _) hcpos.le)
        fun u v hu hv => ?_
      rw [le_div_iff₀' hcpos]
      have h := abs_dotProduct_mulVec_le_matOpNorm (c • A) hu hv
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul] at h
      calc |c| * (u ⬝ᵥ (A *ᵥ v)) ≤ |c| * |u ⬝ᵥ (A *ᵥ v)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hcpos.le
        _ ≤ matOpNorm (c • A) := h

/-- Zero matrix has spectral norm `0`. -/
@[simp] theorem matOpNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matOpNorm (0 : Matrix ι κ ℝ) = 0 := by
  have h := matOpNorm_smul (0 : ℝ) (0 : Matrix ι κ ℝ)
  simpa using h

/-- Spectral norm of a diagonal matrix is at most `C` when every diagonal entry has `|d i| ≤ C`. -/
theorem matOpNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    matOpNorm (Matrix.diagonal d) ≤ C := by
  refine matOpNorm_le_of_mulVec hC fun v => ?_
  have hsq : vecNormSq (Matrix.diagonal d *ᵥ v) ≤ C ^ 2 * vecNormSq v := by
    simp only [vecNormSq, Matrix.mulVec_diagonal, mul_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : d i ^ 2 ≤ C ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg (d i)) (hd i)
      simpa [sq] using this
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg (v i))
  calc vecNorm (Matrix.diagonal d *ᵥ v)
      = Real.sqrt (vecNormSq (Matrix.diagonal d *ᵥ v)) := rfl
    _ ≤ Real.sqrt (C ^ 2 * vecNormSq v) := Real.sqrt_le_sqrt hsq
    _ = C * vecNorm v := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, vecNorm]

/-- Summing a function supported on the image of an injection `e : α → β` collapses to `∑ a, F (e a)`. -/
private theorem sum_ext_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e) (F : β → ℝ)
    (h0 : ∀ b, (¬ ∃ a, e a = b) → F b = 0) :
    ∑ b : β, F b = ∑ a : α, F (e a) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · exact Finset.sum_image fun _ _ _ _ h => he h
  · intro b _ hb
    exact h0 b fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)

/-- Spectral norm of a submatrix is at most the spectral norm of the ambient matrix. -/
theorem matOpNorm_submatrix_le {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
    (A : Matrix ι' κ' ℝ) (f : ι → ι') (g : κ → κ')
    (hf : Function.Injective f) (hg : Function.Injective g) :
    matOpNorm (A.submatrix f g) ≤ matOpNorm A := by
  classical
  refine matOpNorm_le_of_bilinear (matOpNorm_nonneg A) fun u v hu hv => ?_
  let u' : ι' → ℝ := fun i' => if h : ∃ i, f i = i' then u h.choose else 0
  let v' : κ' → ℝ := fun j' => if h : ∃ j, g j = j' then v h.choose else 0
  have hu'_apply : ∀ i, u' (f i) = u i := fun i => by
    have hex : ∃ i₀, f i₀ = f i := ⟨i, rfl⟩
    simp only [u', hex, ↓reduceDIte]
    exact congrArg u (hf hex.choose_spec)
  have hv'_apply : ∀ j, v' (g j) = v j := fun j => by
    have hex : ∃ j₀, g j₀ = g j := ⟨j, rfl⟩
    simp only [v', hex, ↓reduceDIte]
    exact congrArg v (hg hex.choose_spec)
  have hu' : vecNormSq u' = 1 := by
    rw [← hu]
    unfold vecNormSq
    rw [sum_ext_zero f hf (fun i' => u' i' ^ 2) (fun i' hi' => by simp [u', hi'])]
    exact Finset.sum_congr rfl fun i _ => by rw [hu'_apply i]
  have hv' : vecNormSq v' = 1 := by
    rw [← hv]
    unfold vecNormSq
    rw [sum_ext_zero g hg (fun j' => v' j' ^ 2) (fun j' hj' => by simp [v', hj'])]
    exact Finset.sum_congr rfl fun j _ => by rw [hv'_apply j]
  have hdot : u ⬝ᵥ (A.submatrix f g *ᵥ v) = u' ⬝ᵥ (A *ᵥ v') := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Finset.mul_sum]
    symm
    rw [sum_ext_zero f hf (fun i' => ∑ j', u' i' * (A i' j' * v' j'))
      (fun i' hi' => by simp [u', hi'])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_ext_zero g hg (fun j' => u' (f i) * (A (f i) j' * v' j'))
      (fun j' hj' => by simp [v', hj'])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu'_apply i, hv'_apply j]
  rw [hdot]
  exact dotProduct_mulVec_le_matOpNorm A hu' hv'

/-- Orthogonal invariance of `vecNormSq` and `matOpNorm` under `Hᵀ * H = 1`. -/
theorem vecNormSq_mulVec_of_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : Hᵀ * H = 1) (v : ι → ℝ) :
    vecNormSq (H *ᵥ v) = vecNormSq v := by
  rw [vecNormSq_mulVec, hH, Matrix.one_mulVec, vecNormSq_eq_dotProduct]

/-- Orthogonal conjugation preserves `matOpNorm` when `H` is symmetric and `H * H = 1`. -/
theorem matOpNorm_conj_of_symm_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hHsymm : Hᵀ = H) (hHsq : H * H = 1) (A : Matrix ι ι ℝ) :
    matOpNorm (H * A * H) = matOpNorm A := by
  have hH1 : matOpNorm H ≤ 1 := by
    refine matOpNorm_le_of_mulVec zero_le_one fun v => ?_
    rw [vecNorm, vecNormSq_mulVec_of_ortho (by rwa [hHsymm]), one_mul, vecNorm]
  apply le_antisymm
  · have h1 := matOpNorm_mul_le (H * A) H
    have h2 := matOpNorm_mul_le H A
    nlinarith [matOpNorm_nonneg H, matOpNorm_nonneg A, matOpNorm_nonneg (H * A)]
  · have heq : H * (H * A * H) * H = A := by
      calc H * (H * A * H) * H = (H * H) * A * (H * H) := by simp [Matrix.mul_assoc]
        _ = A := by rw [hHsq, Matrix.one_mul, Matrix.mul_one]
    have h1 := matOpNorm_mul_le (H * (H * A * H)) H
    have h2 := matOpNorm_mul_le H (H * A * H)
    rw [heq] at h1
    nlinarith [matOpNorm_nonneg H, matOpNorm_nonneg (H * A * H), matOpNorm_nonneg (H * (H * A * H))]

/-- Column `k` of the eigenvector orthogonal matrix of a real symmetric matrix is a unit
eigenvector with eigenvalue `hH.eigenvalues k`. -/
theorem isHermitian_col_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (k : ι) :
    let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
    let v : ι → ℝ := fun i => U i k
    vecNormSq v = 1 ∧ A *ᵥ v = hH.eigenvalues k • v := by
  intro U v
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := hU2
  have hUstar : star U = Uᵀ := rfl
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, hUstar] using hs
  have hv_eq : v = U *ᵥ Pi.single k 1 := by
    funext i
    simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
  constructor
  · rw [hv_eq, vecNormSq_mulVec_of_ortho hUtU]
    simp [vecNormSq, Pi.single_apply]
  · rw [hv_eq]
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ (U *ᵥ Pi.single k 1)
        = (U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U)) *ᵥ Pi.single k 1 := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single k 1) := by
            rw [hUtU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (hH.eigenvalues k • Pi.single k 1) := by
            congr 1
            funext i
            by_cases hik : i = k <;> simp [Matrix.mulVec_diagonal, hik]
      _ = hH.eigenvalues k • (U *ᵥ Pi.single k 1) := Matrix.mulVec_smul _ _ _

/-- For a real symmetric matrix `A`, `matOpNorm A` is attained as `|hH.eigenvalues k|` for some
eigenvalue index `k` (assuming `Nonempty ι`). -/
theorem exists_eigenvalue_abs_eq_matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) :
    ∃ k : ι, |hH.eigenvalues k| = matOpNorm A := by
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU2 : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUstar : star U = Uᵀ := rfl
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, hUstar] using hs
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : ι => |hH.eigenvalues k|)
    Finset.univ_nonempty
  refine ⟨k₀, le_antisymm ?_ ?_⟩
  · obtain ⟨hv_norm, hv_eig⟩ := isHermitian_col_eigenvector hH k₀
    let v : ι → ℝ := fun i => U i k₀
    have hdot : v ⬝ᵥ (A *ᵥ v) = hH.eigenvalues k₀ := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv_norm, mul_one]
    rw [← hdot]
    exact abs_dotProduct_mulVec_le_matOpNorm A hv_norm hv_norm
  · refine matOpNorm_le_of_mulVec (abs_nonneg _) fun x => ?_
    let y : ι → ℝ := Uᵀ *ᵥ x
    have hy_norm : vecNormSq y = vecNormSq x := by
      have hU1 : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      have hUT : Uᵀᵀ * Uᵀ = 1 := by simpa using hU1
      exact vecNormSq_mulVec_of_ortho hUT x
    have hAx : A *ᵥ x = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hsq : vecNormSq (A *ᵥ x) ≤ |hH.eigenvalues k₀| ^ 2 * vecNormSq x := by
      rw [hAx, vecNormSq_mulVec_of_ortho hU2, ← hy_norm]
      simp only [vecNormSq, Matrix.mulVec_diagonal, mul_pow, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hle : hH.eigenvalues k ^ 2 ≤ |hH.eigenvalues k₀| ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) (hk₀ k (Finset.mem_univ k))
        simpa [sq] using this
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (y k))
    calc vecNorm (A *ᵥ x) = Real.sqrt (vecNormSq (A *ᵥ x)) := rfl
      _ ≤ Real.sqrt (|hH.eigenvalues k₀| ^ 2 * vecNormSq x) := Real.sqrt_le_sqrt hsq
      _ = |hH.eigenvalues k₀| * vecNorm x := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), vecNorm]

/-- **Perron–Frobenius for finite symmetric nonnegative matrices:** every symmetric entrywise
nonnegative matrix `A` on a nonempty finite type admits a nonnegative unit eigenvector `v`
with `A *ᵥ v = matOpNorm A • v`. -/
theorem exists_nonneg_eigenvector_of_symm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ vecNormSq v = 1 ∧ A *ᵥ v = matOpNorm A • v := by
  obtain ⟨k, hk⟩ := exists_eigenvalue_abs_eq_matOpNorm hH
  obtain ⟨hw_norm, hw_eig⟩ := isHermitian_col_eigenvector hH k
  let w : ι → ℝ := fun i => (hH.eigenvectorUnitary : Matrix ι ι ℝ) i k
  let v : ι → ℝ := fun i => |w i|
  have hv_nn : ∀ i, 0 ≤ v i := fun i => abs_nonneg _
  have hv_norm : vecNormSq v = 1 := by simpa [v] using (vecNormSq_abs w).trans hw_norm
  have hge : matOpNorm A ≤ v ⬝ᵥ (A *ᵥ v) := by
    have hdot : w ⬝ᵥ (A *ᵥ w) = hH.eigenvalues k := by
      rw [hw_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hw_norm, mul_one]
    rw [← hk, ← hdot]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc |∑ i, ∑ j, w i * (A i j * w j)|
        ≤ ∑ i, |∑ j, w i * (A i j * w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * (A i j * w j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, v i * (A i j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]
  have hle : v ⬝ᵥ (A *ᵥ v) ≤ matOpNorm A := dotProduct_mulVec_le_matOpNorm A hv_norm hv_norm
  have hdot_v : v ⬝ᵥ (A *ᵥ v) = matOpNorm A := le_antisymm hle hge
  have hAv_sq : vecNormSq (A *ᵥ v) ≤ matOpNorm A ^ 2 := by
    have h1 := vecNorm_mulVec_le A v
    have hv1 : vecNorm v = 1 := by simp [vecNorm, hv_norm]
    rw [hv1, mul_one] at h1
    have h2 := mul_self_le_mul_self (vecNorm_nonneg _) h1
    rw [← sq, ← sq, vecNorm_sq] at h2
    exact h2
  have hdiff : vecNormSq (A *ᵥ v - matOpNorm A • v) = 0 := by
    apply le_antisymm _ (vecNormSq_nonneg _)
    rw [vecNormSq_sub, vecNormSq_smul, hv_norm, mul_one, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (A *ᵥ v) v, hdot_v]
    nlinarith
  exact ⟨v, hv_nn, hv_norm, sub_eq_zero.mp (vecNormSq_eq_zero_iff.mp hdiff)⟩

end MatrixSpectralNorm

/-! ## Section 2: Sensitivity Graph, Bipartite Eigen-Splitting, & Single-Bit Adversary Variants -/

section SensitivityGraphAndVariants

/-- Flipping coordinate `i` of a Boolean assignment `x : Assignment n`. -/
def flipBit {n : ℕ} (x : Assignment n) (i : Fin n) : Assignment n :=
  fun j => if j = i then !x j else x j

/-- `flipBit` at coordinate `i` negates `x i`. -/
@[simp] theorem flipBit_self {n : ℕ} (x : Assignment n) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- `flipBit` at coordinate `i` leaves `j ≠ i` unchanged. -/
theorem flipBit_ne_coord {n : ℕ} (x : Assignment n) {i j : Fin n} (hji : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, hji]

/-- Flipping the same bit twice is the identity. -/
@[simp] theorem flipBit_flipBit {n : ℕ} (x : Assignment n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipBit]
  · simp [flipBit, hji]

/-- Flipping a bit always yields a distinct assignment. -/
theorem flipBit_ne {n : ℕ} (x : Assignment n) (i : Fin n) : flipBit x i ≠ x := by
  intro h
  have hi := congrFun h i
  cases hx : x i <;> simp [flipBit] at hi

/-- Flipping coordinate `i` is injective in `i`. -/
theorem flipBit_injective_coord {n : ℕ} (x : Assignment n) {i j : Fin n}
    (h : flipBit x i = flipBit x j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  cases hx : x i <;> simp [flipBit, hij] at hi

/-- Flipping coordinate `i` is a bijection on `Assignment n`. -/
theorem flipBit_bijective {n : ℕ} (i : Fin n) : Function.Bijective (fun x : Assignment n => flipBit x i) :=
  Function.Involutive.bijective fun x => flipBit_flipBit x i

/-- Hamming distance `|x ⊕ y|` between two Boolean assignments `x, y : Assignment n`. -/
def hammingDist {n : ℕ} (x y : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Symmetry of Hamming distance. -/
theorem hammingDist_comm {n : ℕ} (x y : Assignment n) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- Zero Hamming distance characterizes equality. -/
theorem hammingDist_eq_zero_iff {n : ℕ} {x y : Assignment n} :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · rintro rfl i _
    simp

/-- `hammingDist x x = 0`. -/
@[simp] theorem hammingDist_self {n : ℕ} (x : Assignment n) : hammingDist x x = 0 :=
  hammingDist_eq_zero_iff.mpr rfl

/-- Flipping a single bit changes Hamming distance to `1`. -/
theorem hammingDist_flipBit {n : ℕ} (x : Assignment n) (i : Fin n) :
    hammingDist x (flipBit x i) = 1 := by
  unfold hammingDist
  have hset : (Finset.univ.filter fun j : Fin n => x j ≠ flipBit x i j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji
      cases x j <;> simp [flipBit]
    · simp [flipBit, hji]
  rw [hset, Finset.card_singleton]

/-- Two assignments have Hamming distance `1` iff one is a single-bit flip of the other. -/
theorem hammingDist_eq_one_iff {n : ℕ} {x y : Assignment n} :
    hammingDist x y = 1 ↔ ∃ i : Fin n, y = flipBit x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k : Fin n => x k ≠ y k) := by
        rw [hi]; exact Finset.mem_singleton_self j
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      cases hx : x j <;> cases hy : y j <;> simp_all [flipBit]
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin n => x k ≠ y k) := by
        rw [hi]; simp [hji]
      have heq : x j = y j := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [flipBit, hji, heq]
  · rintro ⟨i, rfl⟩
    exact hammingDist_flipBit x i

/-- On a hypercube, any two inputs with `f x ≠ f y` yield a sensitive edge `(z, flipBit z i)`. -/
theorem exists_sensitive_edge_of_ne {n : ℕ} {f : Assignment n → Bool} {x y : Assignment n}
    (hxy : f x ≠ f y) : ∃ (z : Assignment n) (i : Fin n), f z ≠ f (flipBit z i) := by
  suffices h : ∀ d : ℕ, ∀ u v : Assignment n, hammingDist u v = d → f u ≠ f v →
      ∃ (z : Assignment n) (i : Fin n), f z ≠ f (flipBit z i) from
    h (hammingDist x y) x y rfl hxy
  intro d
  induction d with
  | zero =>
      intro u v hd huv
      rw [hammingDist_eq_zero_iff.mp hd] at huv
      exact (huv rfl).elim
  | succ d ih =>
      intro u v hd huv
      have hpos : 0 < (Finset.univ.filter fun i : Fin n => u i ≠ v i).card := by
        unfold hammingDist at hd; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hui : u i ≠ v i := (Finset.mem_filter.mp hi).2
      let u' := flipBit u i
      by_cases hfu : f u ≠ f u'
      · exact ⟨u, i, hfu⟩
      · push Not at hfu
        have hdist : hammingDist u' v = d := by
          have hsub : (Finset.univ.filter fun j : Fin n => u' j ≠ v j) =
              (Finset.univ.filter fun j : Fin n => u j ≠ v j).erase i := by
            ext j
            by_cases hji : j = i
            · subst hji
              cases hu0 : u j <;> cases hv0 : v j <;> simp_all [u', flipBit]
            · simp [u', flipBit, hji]
          unfold hammingDist at hd ⊢
          rw [hsub, Finset.card_erase_of_mem hi]
          omega
        exact ih u' v hdist (by rwa [← hfu])

/-- Adjacency matrix `A_f` of the sensitivity graph `G_f` of `f : Assignment n → Bool`. -/
def sensMatrix {n : ℕ} (f : Assignment n → Bool) : Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => if hammingDist x y = 1 ∧ f x ≠ f y then 1 else 0

/-- `sensMatrix f` is symmetric. -/
theorem sensMatrix_symm {n : ℕ} (f : Assignment n → Bool) : (sensMatrix f)ᵀ = sensMatrix f := by
  ext x y
  simp only [Matrix.transpose_apply, sensMatrix, hammingDist_comm y x, ne_comm]

/-- Entrywise symmetry of `sensMatrix f`. -/
theorem sensMatrix_symm_apply {n : ℕ} (f : Assignment n → Bool) (x y : Assignment n) :
    sensMatrix f x y = sensMatrix f y x := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (sensMatrix_symm f) y) x

/-- `sensMatrix f` is Hermitian over `ℝ`. -/
theorem sensMatrix_isHermitian {n : ℕ} (f : Assignment n → Bool) : (sensMatrix f).IsHermitian :=
  sensMatrix_symm f

/-- Every entry of `sensMatrix f` is nonnegative. -/
theorem sensMatrix_nonneg {n : ℕ} (f : Assignment n → Bool) (x y : Assignment n) :
    0 ≤ sensMatrix f x y := by
  unfold sensMatrix
  split_ifs <;> norm_num

/-- `sensMatrix f` multiplied on a vector sums over sensitive bit flips. -/
theorem sensMatrix_mulVec_apply {n : ℕ} (f : Assignment n → Bool) (v : Assignment n → ℝ)
    (x : Assignment n) :
    (sensMatrix f *ᵥ v) x =
      ∑ i : Fin n, if f x ≠ f (flipBit x i) then v (flipBit x i) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  have hzero : ∀ y : Assignment n,
      (¬ ∃ i : Fin n, flipBit x i = y) → sensMatrix f x y * v y = 0 := by
    intro y hno
    have hnd : hammingDist x y ≠ 1 := by
      intro h1
      obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp h1
      exact hno ⟨i, rfl⟩
    simp [sensMatrix, hnd]
  rw [sum_ext_zero (fun i : Fin n => flipBit x i) (fun _ _ h => flipBit_injective_coord x h)
    (fun y => sensMatrix f x y * v y) hzero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sensMatrix, hammingDist_flipBit]

/-- Spectral sensitivity `λ(f) = ‖A_f‖` (ABKRT Definition 7). -/
noncomputable def spectralSens {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  matOpNorm (sensMatrix f)

/-- `λ(f) ≥ 0`. -/
theorem spectralSens_nonneg {n : ℕ} (f : Assignment n → Bool) : 0 ≤ spectralSens f :=
  matOpNorm_nonneg _

/-- Constant functions have spectral sensitivity `0`. -/
theorem spectralSens_eq_zero_of_const {n : ℕ} {f : Assignment n → Bool}
    (hc : ∀ x y, f x = f y) : spectralSens f = 0 := by
  have h0 : sensMatrix f = 0 := by
    ext x y
    simp [sensMatrix, hc x y]
  rw [spectralSens, h0, matOpNorm_zero]

/-- Any sensitive edge forces `λ(f) ≥ 1`. -/
theorem one_le_spectralSens_of_edge {n : ℕ} {f : Assignment n → Bool}
    {x : Assignment n} {i : Fin n} (h : f x ≠ f (flipBit x i)) :
    1 ≤ spectralSens f := by
  let y := flipBit x i
  have hne : x ≠ y := (flipBit_ne x i).symm
  let u : Assignment n → ℝ := Pi.single x 1
  let v : Assignment n → ℝ := Pi.single y 1
  have hu : vecNormSq u = 1 := by simp [vecNormSq, u, Pi.single_apply]
  have hv : vecNormSq v = 1 := by simp [vecNormSq, v, Pi.single_apply]
  have hdot : u ⬝ᵥ (sensMatrix f *ᵥ v) = 1 := by
    simp only [u, v, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [sensMatrix, y, hammingDist_flipBit, h]
  rw [← hdot]
  exact dotProduct_mulVec_le_matOpNorm (sensMatrix f) hu hv

/-- `λ(f) > 0` iff `f` is nonconstant. -/
theorem spectralSens_pos_iff_nonconst {n : ℕ} (f : Assignment n → Bool) :
    0 < spectralSens f ↔ ∃ x y : Assignment n, f x ≠ f y := by
  constructor
  · intro hpos
    by_contra hconst
    push Not at hconst
    rw [spectralSens_eq_zero_of_const hconst] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨x, y, hxy⟩
    obtain ⟨z, i, hzi⟩ := exists_sensitive_edge_of_ne hxy
    exact lt_of_lt_of_le zero_lt_one (one_le_spectralSens_of_edge hzi)

/-- **Bipartite Nonnegative Principal Eigenvector Splitting:** whenever `λ(f) > 0`, `A_f` admits
a nonnegative unit eigenvector `v = v₀ + v₁` (`v₀` supported on `f⁻¹(false)`, `v₁` on `f⁻¹(true)`)
with `A_f v₀ = λ(f) v₁`, `A_f v₁ = λ(f) v₀`, `‖v₀‖₂² = ‖v₁‖₂² = 1/2`, and
`v₀ ⬝ᵥ (A_f *ᵥ v₁) = v₁ ⬝ᵥ (A_f *ᵥ v₀) = λ(f) / 2`. -/
theorem spectralSens_bipartite_eigenvector {n : ℕ} {f : Assignment n → Bool}
    (hpos : 0 < spectralSens f) :
    ∃ v : Assignment n → ℝ,
      (∀ x, 0 ≤ v x) ∧ vecNormSq v = 1 ∧ sensMatrix f *ᵥ v = spectralSens f • v ∧
      let v₀ : Assignment n → ℝ := fun x => if f x = false then v x else 0
      let v₁ : Assignment n → ℝ := fun x => if f x = true then v x else 0
      sensMatrix f *ᵥ v₀ = spectralSens f • v₁ ∧
      sensMatrix f *ᵥ v₁ = spectralSens f • v₀ ∧
      vecNormSq v₀ = 1 / 2 ∧ vecNormSq v₁ = 1 / 2 ∧
      v₀ ⬝ᵥ (sensMatrix f *ᵥ v₁) = spectralSens f / 2 ∧
      v₁ ⬝ᵥ (sensMatrix f *ᵥ v₀) = spectralSens f / 2 := by
  obtain ⟨v, hv_nn, hv_norm, hv_eig⟩ :=
    exists_nonneg_eigenvector_of_symm_nonneg (sensMatrix_isHermitian f) (sensMatrix_nonneg f)
  let v₀ : Assignment n → ℝ := fun x => if f x = false then v x else 0
  let v₁ : Assignment n → ℝ := fun x => if f x = true then v x else 0
  have hv_split : ∀ x, v x = v₀ x + v₁ x := fun x => by cases hx : f x <;> simp [v₀, v₁, hx]
  have hv_eig' : sensMatrix f *ᵥ v = spectralSens f • v := hv_eig
  have hAv₀ : sensMatrix f *ᵥ v₀ = spectralSens f • v₁ := by
    funext x
    have hx_eig := congrFun hv_eig' x
    rw [sensMatrix_mulVec_apply] at hx_eig ⊢
    cases hfx : f x
    · simp only [Pi.smul_apply, smul_eq_mul, v₁, hfx, Bool.false_eq_true, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases hfi : f (flipBit x i) <;> simp [v₀, hfi]
    · simp only [Pi.smul_apply, smul_eq_mul, v₁, hfx, ↓reduceIte] at hx_eig ⊢
      rw [← hx_eig]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hfi : f (flipBit x i) <;> simp [v₀, hfi]
  have hAv₁ : sensMatrix f *ᵥ v₁ = spectralSens f • v₀ := by
    funext x
    have hx_eig := congrFun hv_eig' x
    rw [sensMatrix_mulVec_apply] at hx_eig ⊢
    cases hfx : f x
    · simp only [Pi.smul_apply, smul_eq_mul, v₀, hfx, ↓reduceIte] at hx_eig ⊢
      rw [← hx_eig]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hfi : f (flipBit x i) <;> simp [v₁, hfi]
    · simp only [Pi.smul_apply, smul_eq_mul, v₀, hfx, Bool.true_eq_false, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases hfi : f (flipBit x i) <;> simp [v₁, hfi]
  have hsum_sq : vecNormSq v₀ + vecNormSq v₁ = 1 := by
    rw [← hv_norm]
    simp only [vecNormSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [v₀, v₁, hfx]
  have hsym_dot : v₀ ⬝ᵥ (sensMatrix f *ᵥ v₁) = v₁ ⬝ᵥ (sensMatrix f *ᵥ v₀) := by
    calc v₀ ⬝ᵥ (sensMatrix f *ᵥ v₁)
        = (v₀ ᵥ* sensMatrix f) ⬝ᵥ v₁ := Matrix.dotProduct_mulVec v₀ (sensMatrix f) v₁
      _ = ((sensMatrix f)ᵀ *ᵥ v₀) ⬝ᵥ v₁ := by rw [Matrix.mulVec_transpose]
      _ = (sensMatrix f *ᵥ v₀) ⬝ᵥ v₁ := by rw [sensMatrix_symm]
      _ = v₁ ⬝ᵥ (sensMatrix f *ᵥ v₀) := dotProduct_comm _ _
  have h01_eq : spectralSens f * vecNormSq v₀ = spectralSens f * vecNormSq v₁ := by
    have h1 : v₀ ⬝ᵥ (sensMatrix f *ᵥ v₁) = spectralSens f * vecNormSq v₀ := by
      rw [hAv₁, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct]
    have h2 : v₁ ⬝ᵥ (sensMatrix f *ᵥ v₀) = spectralSens f * vecNormSq v₁ := by
      rw [hAv₀, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct]
    linarith [hsym_dot, h1, h2]
  have hnorm_eq : vecNormSq v₀ = vecNormSq v₁ := mul_left_cancel₀ hpos.ne' h01_eq
  have hv0_half : vecNormSq v₀ = 1 / 2 := by linarith
  have hv1_half : vecNormSq v₁ = 1 / 2 := by linarith
  have hdot01 : v₀ ⬝ᵥ (sensMatrix f *ᵥ v₁) = spectralSens f / 2 := by
    rw [hAv₁, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv0_half]; ring
  have hdot10 : v₁ ⬝ᵥ (sensMatrix f *ᵥ v₀) = spectralSens f / 2 := by
    rw [← hsym_dot, hdot01]
  exact ⟨v, hv_nn, hv_norm, hv_eig, hAv₀, hAv₁, hv0_half, hv1_half, hdot01, hdot10⟩

/-- Entrywise (Hadamard/Schur) product `(A ⊙ B)_{i,j} = A_{i,j} * B_{i,j}` of real matrices. -/
def hadamardProd {ι κ : Type*} (A B : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun i j => A i j * B i j

/-- Frobenius inner product `⟨A, B⟩ = ∑_{i, j} A_{i, j} * B_{i, j}` of real matrices. -/
def frobInner {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, A i j * B i j

/-- Coordinate difference indicator matrix `D_i[x, y] = 1` iff `x i ≠ y i`. -/
def diffMatrix {n : ℕ} (i : Fin n) : Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => if x i ≠ y i then 1 else 0

/-- Koutsoupias bipartite adjacency submatrix `Q_{A, B}[x, y] = 1` iff `|x ⊕ y| = 1`. -/
def koutsoupiasSubmatrix {n : ℕ} (A B : Finset (Assignment n)) :
    Matrix { x : Assignment n // x ∈ A } { y : Assignment n // y ∈ B } ℝ :=
  fun x y => if hammingDist x.1 y.1 = 1 then 1 else 0

/-- **Koutsoupias Complexity `K(f)`** (Koutsoupias 1993; ABKRT Appendix A.1): maximum spectral
norm `‖Q_{A, B}‖` over `A ⊆ f⁻¹(0)` and `B ⊆ f⁻¹(1)`. -/
noncomputable def koutsoupias {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ (A B : Finset (Assignment n)),
    (∀ x ∈ A, f x = false) ∧ (∀ y ∈ B, f y = true) ∧ r = matOpNorm (koutsoupiasSubmatrix A B) }

/-- Maximum coordinate-difference spectral norm `max_{i ∈ [n]} ‖Γ ⊙ D_i‖`. -/
noncomputable def maxDiffNorm {n : ℕ} (Γ : Matrix (Assignment n) (Assignment n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ i : Fin n, r = matOpNorm (hadamardProd Γ (diffMatrix i)) }

/-- Predicate for feasible nonnegative single-bit adversary matrices `Γ` (ABKRT Appendix A.1). -/
def IsAdv1Matrix {n : ℕ} (f : Assignment n → Bool)
    (Γ : Matrix (Assignment n) (Assignment n) ℝ) : Prop :=
  (∀ x y, 0 ≤ Γ x y) ∧
  (∀ x y, f x = f y ∨ hammingDist x y ≠ 1 → Γ x y = 0) ∧
  Γ ≠ 0

/-- Predicate for feasible signed single-bit adversary matrices `Γ` (ABKRT Appendix A.1). -/
def IsSignedAdv1Matrix {n : ℕ} (f : Assignment n → Bool)
    (Γ : Matrix (Assignment n) (Assignment n) ℝ) : Prop :=
  (∀ x y, f x = f y ∨ hammingDist x y ≠ 1 → Γ x y = 0) ∧
  Γ ≠ 0

/-- **Single-Bit Positive Spectral Adversary `Adv₁(f) = SA₁(f)`** (ABKRT Eq. 50). -/
noncomputable def adv1 {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ Γ : Matrix (Assignment n) (Assignment n) ℝ,
    IsAdv1Matrix f Γ ∧ r = matOpNorm Γ / maxDiffNorm Γ }

/-- Alias `SA₁(f) := Adv₁(f)` matching ABKRT Theorem 28. -/
noncomputable abbrev sa1 {n : ℕ} (f : Assignment n → Bool) : ℝ := adv1 f

/-- **Single-Bit Negative Spectral Adversary `Adv₁^±(f)`** (ABKRT Appendix A.1). -/
noncomputable def adv1PM {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ Γ : Matrix (Assignment n) (Assignment n) ℝ,
    IsSignedAdv1Matrix f Γ ∧ r = matOpNorm Γ / maxDiffNorm Γ }

/-- Feasible symmetric nonnegative single-bit weight scheme for `SWA₁(f)` (ABKRT Appendix A.1). -/
def IsFeasibleSWA1 {n : ℕ} (f : Assignment n → Bool)
    (w : Assignment n → Assignment n → ℝ) : Prop :=
  (∀ x y, w x y = w y x) ∧
  (∀ x y, 0 ≤ w x y) ∧
  (∀ x y, f x = f y ∨ hammingDist x y ≠ 1 → w x y = 0) ∧
  (∃ x y, 0 < w x y)

/-- Weighted degree `wt_w(x) = ∑_y w(x, y)` of vertex `x` under weight scheme `w`. -/
def swa1Weight {n : ℕ} (w : Assignment n → Assignment n → ℝ) (x : Assignment n) : ℝ :=
  ∑ y : Assignment n, w x y

/-- Objective value `min_{w(x, x^i) > 0} √(wt(x) wt(x^i)) / w(x, x^i)` of a `SWA₁` scheme
(ABKRT Eq. 51). -/
noncomputable def swa1Obj {n : ℕ} (w : Assignment n → Assignment n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (x : Assignment n) (i : Fin n),
    0 < w x (flipBit x i) ∧
    r = Real.sqrt (swa1Weight w x * swa1Weight w (flipBit x i)) / w x (flipBit x i) }

/-- **Single-Bit Strong Weighted Adversary `SWA₁(f)`** (ABKRT Eq. 51; Špalek–Szegedy 2006). -/
noncomputable def swa1 {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ w : Assignment n → Assignment n → ℝ, IsFeasibleSWA1 f w ∧ r = swa1Obj w }

/-- Feasible single-bit minimax weight scheme `w : {0, 1}^n × [n] → [0, ∞)` (ABKRT Appendix A.1). -/
def IsFeasibleMM1 {n : ℕ} (f : Assignment n → Bool) (w : Assignment n → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ w x i) ∧
  (∀ x i, f x ≠ f (flipBit x i) → 1 ≤ w x i * w (flipBit x i) i)

/-- Objective value `max_x ∑_i w(x, i)` of a `MM₁` scheme (ABKRT Eq. 52). -/
noncomputable def mm1Obj {n : ℕ} (w : Assignment n → Fin n → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : Assignment n, r = ∑ i : Fin n, w x i }

/-- **Single-Bit Minimax Adversary `MM₁(f)`** (ABKRT Eq. 52; Špalek–Szegedy 2006). -/
noncomputable def mm1 {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sInf { r : ℝ | ∃ w : Assignment n → Fin n → ℝ, IsFeasibleMM1 f w ∧ r = mm1Obj w }

/-- Primal feasibility predicate for the single-bit SDP `GSA₁(f)` (ABKRT Eq. 53). -/
def IsFeasibleGSA1 (n : ℕ)
    (Z Δ : Matrix (Assignment n) (Assignment n) ℝ) : Prop :=
  (∀ x y, x ≠ y → Δ x y = 0) ∧
  Matrix.trace Δ = 1 ∧
  (∀ i : Fin n, (Δ - hadamardProd Z (diffMatrix i)).PosSemidef) ∧
  (∀ x y, 0 ≤ Z x y)

/-- **Semidefinite Program Single-Bit Adversary `GSA₁(f)`** (ABKRT Eq. 53). -/
noncomputable def gsa1 {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ Z Δ : Matrix (Assignment n) (Assignment n) ℝ,
    IsFeasibleGSA1 n Z Δ ∧ r = frobInner Z (sensMatrix f) }

/-- Dual SDP feasibility predicate for `GSA₁(f)` (ABKRT Eq. 57). -/
def IsFeasibleGSA1Dual {n : ℕ} (f : Assignment n → Bool) (α : ℝ)
    (R : Fin n → Matrix (Assignment n) (Assignment n) ℝ) : Prop :=
  (∀ i : Fin n, (R i).PosSemidef) ∧
  (∀ x : Assignment n, ∑ i : Fin n, R i x x ≤ α) ∧
  (∀ x y : Assignment n, sensMatrix f x y ≤ ∑ i : Fin n, R i x y * diffMatrix i x y)

/-- Dual SDP optimal value for `GSA₁(f)` (ABKRT Eq. 57). -/
noncomputable def gsa1Dual {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sInf { α : ℝ | ∃ R : Fin n → Matrix (Assignment n) (Assignment n) ℝ,
    IsFeasibleGSA1Dual f α R }

end SensitivityGraphAndVariants

/-! ## Section 3: Proof of Theorem 28 (Eight-Way Equivalence & Strong SDP Duality) -/

section Theorem28

/-- **Koutsoupias Equivalence (`K(f) = λ(f)`):** Koutsoupias's bipartite submatrix complexity
equals spectral sensitivity for every total Boolean function. -/
theorem koutsoupias_eq_spectralSens {n : ℕ} (f : Assignment n → Bool) :
    koutsoupias f = spectralSens f := by
  have hb : BddAbove { r : ℝ | ∃ (A B : Finset (Assignment n)),
      (∀ x ∈ A, f x = false) ∧ (∀ y ∈ B, f y = true) ∧ r = matOpNorm (koutsoupiasSubmatrix A B) } := by
    refine ⟨spectralSens f, ?_⟩
    rintro r ⟨A, B, hA, hB, rfl⟩
    have hsub : koutsoupiasSubmatrix A B = (sensMatrix f).submatrix Subtype.val Subtype.val := by
      ext x y
      simp only [koutsoupiasSubmatrix, Matrix.submatrix_apply, sensMatrix, hA x.1 x.2, hB y.1 y.2]
      simp
    rw [hsub]
    exact matOpNorm_submatrix_le (sensMatrix f) Subtype.val Subtype.val
      Subtype.val_injective Subtype.val_injective
  apply le_antisymm
  · by_cases hne : ({ r : ℝ | ∃ (A B : Finset (Assignment n)),
        (∀ x ∈ A, f x = false) ∧ (∀ y ∈ B, f y = true) ∧
        r = matOpNorm (koutsoupiasSubmatrix A B) }).Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨A, B, hA, hB, rfl⟩
      have hsub : koutsoupiasSubmatrix A B = (sensMatrix f).submatrix Subtype.val Subtype.val := by
        ext x y
        simp only [koutsoupiasSubmatrix, Matrix.submatrix_apply, sensMatrix, hA x.1 x.2, hB y.1 y.2]
        simp
      rw [hsub]
      exact matOpNorm_submatrix_le (sensMatrix f) Subtype.val Subtype.val
        Subtype.val_injective Subtype.val_injective
    · rw [koutsoupias, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact spectralSens_nonneg f
  · by_cases hpos : 0 < spectralSens f
    · obtain ⟨v, -, -, -, -, -, hv0_half, hv1_half, hdot01, -⟩ :=
        spectralSens_bipartite_eigenvector hpos
      let A : Finset (Assignment n) := Finset.univ.filter fun x => f x = false
      let B : Finset (Assignment n) := Finset.univ.filter fun y => f y = true
      have hA : ∀ x ∈ A, f x = false := fun x hx => (Finset.mem_filter.mp hx).2
      have hB : ∀ y ∈ B, f y = true := fun y hy => (Finset.mem_filter.mp hy).2
      let u₁ : { x : Assignment n // x ∈ A } → ℝ := fun x => Real.sqrt 2 * v x.1
      let u₂ : { y : Assignment n // y ∈ B } → ℝ := fun y => Real.sqrt 2 * v y.1
      have hsumA : ∑ x : { x : Assignment n // x ∈ A }, v x.1 ^ 2 = 1 / 2 := by
        rw [← hv0_half]
        unfold vecNormSq
        rw [Finset.sum_coe_sort A (fun x => v x ^ 2), Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : f x = false <;> simp [hx]
      have hsumB : ∑ y : { y : Assignment n // y ∈ B }, v y.1 ^ 2 = 1 / 2 := by
        rw [← hv1_half]
        unfold vecNormSq
        rw [Finset.sum_coe_sort B (fun y => v y ^ 2), Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : f y = true <;> simp [hy]
      have hu₁ : vecNormSq u₁ = 1 := by
        simp only [vecNormSq, u₁, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Finset.mul_sum, hsumA]
        norm_num
      have hu₂ : vecNormSq u₂ = 1 := by
        simp only [vecNormSq, u₂, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Finset.mul_sum, hsumB]
        norm_num
      have hdot : u₁ ⬝ᵥ (koutsoupiasSubmatrix A B *ᵥ u₂) = spectralSens f := by
        have h2 : u₁ ⬝ᵥ (koutsoupiasSubmatrix A B *ᵥ u₂) =
            2 * ((fun x => if f x = false then v x else 0) ⬝ᵥ
              (sensMatrix f *ᵥ (fun y => if f y = true then v y else 0))) := by
          simp only [dotProduct, Matrix.mulVec, u₁, u₂, koutsoupiasSubmatrix, Finset.mul_sum]
          rw [Finset.sum_coe_sort A (fun x => ∑ y : { y : Assignment n // y ∈ B },
            Real.sqrt 2 * v x * ((if hammingDist x y.1 = 1 then (1 : ℝ) else 0) *
              (Real.sqrt 2 * v y.1)))]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : f x = false
          · simp only [hx, ↓reduceIte]
            rw [Finset.sum_coe_sort B (fun y => Real.sqrt 2 * v x *
              ((if hammingDist x y = 1 then (1 : ℝ) else 0) * (Real.sqrt 2 * v y)))]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : f y = true
            · simp only [hy, ↓reduceIte, sensMatrix, hx, ne_eq, Bool.false_eq_true,
                not_false_eq_true, and_true]
              have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
                Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
              calc Real.sqrt 2 * v x * ((if hammingDist x y = 1 then (1 : ℝ) else 0) *
                    (Real.sqrt 2 * v y))
                  = (Real.sqrt 2 * Real.sqrt 2) *
                      (v x * ((if hammingDist x y = 1 then (1 : ℝ) else 0) * v y)) := by ring
                _ = 2 * (v x * ((if hammingDist x y = 1 then (1 : ℝ) else 0) * v y)) := by rw [hsq2]
            · simp [hy]
          · simp [hx]
        rw [h2, hdot01]
        ring
      have hle1 : spectralSens f ≤ matOpNorm (koutsoupiasSubmatrix A B) := by
        rw [← hdot]
        exact dotProduct_mulVec_le_matOpNorm _ hu₁ hu₂
      exact hle1.trans (le_csSup hb ⟨A, B, hA, hB, rfl⟩)
    · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
      rw [h0]
      have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ (A B : Finset (Assignment n)),
          (∀ x ∈ A, f x = false) ∧ (∀ y ∈ B, f y = true) ∧
          r = matOpNorm (koutsoupiasSubmatrix A B) } := by
        refine ⟨∅, ∅, by simp, by simp, ?_⟩
        symm
        apply le_antisymm _ (matOpNorm_nonneg _)
        refine matOpNorm_le_of_bilinear le_rfl fun u _ hu _ => ?_
        have hu0 : vecNormSq u = 0 := by simp [vecNormSq]
        linarith
      exact le_csSup hb hmem

/-- Action of `Γ ⊙ D_i` on a vector when `Γ` is supported on Hamming-distance-`1` pairs:
it acts as a diagonal matrix composed with the bit-flip involution `x ↦ flipBit x i`. -/
theorem hadamard_diffMatrix_mulVec {n : ℕ} {Γ : Matrix (Assignment n) (Assignment n) ℝ}
    (hsupp : ∀ x y, hammingDist x y ≠ 1 → Γ x y = 0) (i : Fin n) (v : Assignment n → ℝ)
    (x : Assignment n) :
    (hadamardProd Γ (diffMatrix i) *ᵥ v) x = Γ x (flipBit x i) * v (flipBit x i) := by
  simp only [Matrix.mulVec, dotProduct, hadamardProd, diffMatrix]
  rw [Finset.sum_eq_single (flipBit x i)]
  · cases hx : x i <;> simp [flipBit, hx]
  · intro y _ hy
    by_cases h1 : hammingDist x y = 1
    · obtain ⟨j, rfl⟩ := hammingDist_eq_one_iff.mp h1
      have hji : j ≠ i := fun h => hy (by rw [h])
      simp [flipBit_ne_coord x hji.symm]
    · simp [hsupp x y h1]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Exact diagonalization bound: for any `Γ` supported on Hamming-distance-`1` pairs and any
coordinate `i`, `|Γ x (flipBit x i)| ≤ ‖Γ ⊙ D_i‖`. -/
theorem abs_entry_le_hadamard_diffMatrix_norm {n : ℕ}
    {Γ : Matrix (Assignment n) (Assignment n) ℝ}
    (hsupp : ∀ x y, hammingDist x y ≠ 1 → Γ x y = 0) (i : Fin n) (x : Assignment n) :
    |Γ x (flipBit x i)| ≤ matOpNorm (hadamardProd Γ (diffMatrix i)) := by
  let u : Assignment n → ℝ := Pi.single x 1
  let v : Assignment n → ℝ := Pi.single (flipBit x i) 1
  have hu : vecNormSq u = 1 := by simp [vecNormSq, u, Pi.single_apply]
  have hv : vecNormSq v = 1 := by simp [vecNormSq, v, Pi.single_apply]
  have hdot : u ⬝ᵥ (hadamardProd Γ (diffMatrix i) *ᵥ v) = Γ x (flipBit x i) := by
    simp only [u, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hadamard_diffMatrix_mulVec hsupp i v x, v]
    simp
  rw [← hdot]
  exact abs_dotProduct_mulVec_le_matOpNorm _ hu hv

/-- Upper bound for the permutation-diagonalized matrix `Γ ⊙ D_i`: if every entry along direction
`i` is bounded by `M ≥ 0`, then `‖Γ ⊙ D_i‖ ≤ M`. -/
theorem hadamard_diffMatrix_norm_le {n : ℕ} {Γ : Matrix (Assignment n) (Assignment n) ℝ}
    (hsupp : ∀ x y, hammingDist x y ≠ 1 → Γ x y = 0) (i : Fin n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : Assignment n, |Γ x (flipBit x i)| ≤ M) :
    matOpNorm (hadamardProd Γ (diffMatrix i)) ≤ M := by
  refine matOpNorm_le_of_mulVec hM fun v => ?_
  have hsq : vecNormSq (hadamardProd Γ (diffMatrix i) *ᵥ v) ≤ M ^ 2 * vecNormSq v := by
    simp only [vecNormSq, hadamard_diffMatrix_mulVec hsupp i v, mul_pow]
    calc ∑ x : Assignment n, Γ x (flipBit x i) ^ 2 * v (flipBit x i) ^ 2
        ≤ ∑ x : Assignment n, M ^ 2 * v (flipBit x i) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hle : Γ x (flipBit x i) ^ 2 ≤ M ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg _) (hbound x)
              simpa [sq] using this
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = M ^ 2 * ∑ x : Assignment n, v (flipBit x i) ^ 2 := by rw [← Finset.mul_sum]
      _ = M ^ 2 * ∑ x : Assignment n, v x ^ 2 := by
            congr 1
            exact Fintype.sum_bijective (fun x => flipBit x i) (flipBit_bijective i) _ _
              fun _ => rfl
  calc vecNorm (hadamardProd Γ (diffMatrix i) *ᵥ v)
      = Real.sqrt (vecNormSq (hadamardProd Γ (diffMatrix i) *ᵥ v)) := rfl
    _ ≤ Real.sqrt (M ^ 2 * vecNormSq v) := Real.sqrt_le_sqrt hsq
    _ = M * vecNorm v := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, vecNorm]

/-- The finite set of coordinate-difference norms defining `maxDiffNorm Γ` is bounded above. -/
private theorem bddAbove_maxDiffNorm_set {n : ℕ}
    (Γ : Matrix (Assignment n) (Assignment n) ℝ) :
    BddAbove { r : ℝ | ∃ i : Fin n, r = matOpNorm (hadamardProd Γ (diffMatrix i)) } := by
  refine ⟨∑ i : Fin n, matOpNorm (hadamardProd Γ (diffMatrix i)), ?_⟩
  rintro r ⟨i, rfl⟩
  exact Finset.single_le_sum
    (fun j _ => matOpNorm_nonneg (hadamardProd Γ (diffMatrix j))) (Finset.mem_univ i)

/-- Every entry `|Γ x y|` of a feasible signed single-bit adversary matrix is bounded by
`maxDiffNorm Γ * sensMatrix f x y`, and `0 < maxDiffNorm Γ`. -/
theorem signedAdv1_entry_le_maxDiffNorm {n : ℕ} {f : Assignment n → Bool}
    {Γ : Matrix (Assignment n) (Assignment n) ℝ} (hΓ : IsSignedAdv1Matrix f Γ) :
    0 < maxDiffNorm Γ ∧ ∀ x y : Assignment n, |Γ x y| ≤ maxDiffNorm Γ * sensMatrix f x y := by
  have hsupp : ∀ x y, hammingDist x y ≠ 1 → Γ x y = 0 := fun x y h => hΓ.1 x y (Or.inr h)
  have hb := bddAbove_maxDiffNorm_set Γ
  have hpos : 0 < maxDiffNorm Γ := by
    have hne : ∃ x y, Γ x y ≠ 0 := by
      by_contra h
      push Not at h
      exact hΓ.2 (by ext x y; exact h x y)
    obtain ⟨x₀, y₀, hxy₀⟩ := hne
    have h1 : hammingDist x₀ y₀ = 1 := by
      by_contra hd
      exact hxy₀ (hsupp x₀ y₀ hd)
    obtain ⟨i₀, rfl⟩ := hammingDist_eq_one_iff.mp h1
    have hlt : 0 < |Γ x₀ (flipBit x₀ i₀)| := abs_pos.mpr hxy₀
    have hle1 := abs_entry_le_hadamard_diffMatrix_norm hsupp i₀ x₀
    have hle2 : matOpNorm (hadamardProd Γ (diffMatrix i₀)) ≤ maxDiffNorm Γ :=
      le_csSup hb ⟨i₀, rfl⟩
    linarith
  refine ⟨hpos, fun x y => ?_⟩
  by_cases hcond : hammingDist x y = 1 ∧ f x ≠ f y
  · obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp hcond.1
    have hsens : sensMatrix f x (flipBit x i) = 1 := by
      simp [sensMatrix, hcond.1, hcond.2]
    rw [hsens, mul_one]
    exact (abs_entry_le_hadamard_diffMatrix_norm hsupp i x).trans (le_csSup hb ⟨i, rfl⟩)
  · have hzero : Γ x y = 0 := by
      by_cases h1 : hammingDist x y = 1
      · have hfeq : f x = f y := by
          by_contra hne
          exact hcond ⟨h1, hne⟩
        exact hΓ.1 x y (Or.inl hfeq)
      · exact hΓ.1 x y (Or.inr h1)
    rw [hzero, abs_zero]
    exact mul_nonneg hpos.le (sensMatrix_nonneg f x y)

/-- Key entrywise domination bound: for every feasible signed single-bit adversary matrix `Γ`,
`matOpNorm Γ / maxDiffNorm Γ ≤ spectralSens f`. -/
theorem signedAdv1_ratio_le_spectralSens {n : ℕ} {f : Assignment n → Bool}
    {Γ : Matrix (Assignment n) (Assignment n) ℝ} (hΓ : IsSignedAdv1Matrix f Γ) :
    matOpNorm Γ / maxDiffNorm Γ ≤ spectralSens f := by
  obtain ⟨hpos, hentry⟩ := signedAdv1_entry_le_maxDiffNorm hΓ
  rw [div_le_iff₀ hpos]
  refine matOpNorm_le_of_bilinear (mul_nonneg (spectralSens_nonneg f) hpos.le) fun u v hu hv => ?_
  let u' : Assignment n → ℝ := fun x => |u x|
  let v' : Assignment n → ℝ := fun y => |v y|
  have hu' : vecNormSq u' = 1 := by simpa [u'] using (vecNormSq_abs u).trans hu
  have hv' : vecNormSq v' = 1 := by simpa [v'] using (vecNormSq_abs v).trans hv
  calc u ⬝ᵥ (Γ *ᵥ v)
      = ∑ x, ∑ y, u x * (Γ x y * v y) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ x, ∑ y, |u x * (Γ x y * v y)| :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => le_abs_self _
    _ = ∑ x, ∑ y, u' x * (|Γ x y| * v' y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp [u', v', abs_mul]
    _ ≤ ∑ x, ∑ y, u' x * ((maxDiffNorm Γ * sensMatrix f x y) * v' y) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hentry x y) (abs_nonneg _)) (abs_nonneg _)
    _ = maxDiffNorm Γ * (u' ⬝ᵥ (sensMatrix f *ᵥ v')) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ maxDiffNorm Γ * spectralSens f :=
        mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_matOpNorm _ hu' hv') hpos.le
    _ = spectralSens f * maxDiffNorm Γ := mul_comm _ _

/-- **Single-Bit Positive & Negative Spectral Adversary Equivalence:**
`Adv₁(f) = Adv₁^±(f) = λ(f)`. -/
theorem adv1_and_adv1PM_eq_spectralSens {n : ℕ} (f : Assignment n → Bool) :
    adv1 f = spectralSens f ∧ adv1PM f = spectralSens f := by
  have hle_pm : adv1PM f ≤ spectralSens f := by
    by_cases hne : ({ r : ℝ | ∃ Γ, IsSignedAdv1Matrix f Γ ∧
        r = matOpNorm Γ / maxDiffNorm Γ }).Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨Γ, hΓ, rfl⟩
      exact signedAdv1_ratio_le_spectralSens hΓ
    · rw [adv1PM, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact spectralSens_nonneg f
  have hle_pos : adv1 f ≤ adv1PM f := by
    by_cases hne : ({ r : ℝ | ∃ Γ, IsAdv1Matrix f Γ ∧
        r = matOpNorm Γ / maxDiffNorm Γ }).Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨Γ, hΓ, rfl⟩
      have hb_pm : BddAbove { r : ℝ | ∃ Γ, IsSignedAdv1Matrix f Γ ∧
          r = matOpNorm Γ / maxDiffNorm Γ } :=
        ⟨spectralSens f, fun _ ⟨Γ', hΓ', hr⟩ => hr ▸ signedAdv1_ratio_le_spectralSens hΓ'⟩
      exact le_csSup hb_pm ⟨Γ, ⟨hΓ.2.1, hΓ.2.2⟩, rfl⟩
    · rw [adv1, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      by_cases hne' : ({ r : ℝ | ∃ Γ, IsSignedAdv1Matrix f Γ ∧
          r = matOpNorm Γ / maxDiffNorm Γ }).Nonempty
      · obtain ⟨_, Γ, hΓ, rfl⟩ := hne'
        have hb_pm : BddAbove { r : ℝ | ∃ Γ, IsSignedAdv1Matrix f Γ ∧
            r = matOpNorm Γ / maxDiffNorm Γ } :=
          ⟨spectralSens f, fun _ ⟨Γ', hΓ', hr⟩ => hr ▸ signedAdv1_ratio_le_spectralSens hΓ'⟩
        have hnn : 0 ≤ matOpNorm Γ / maxDiffNorm Γ :=
          div_nonneg (matOpNorm_nonneg _) (signedAdv1_entry_le_maxDiffNorm hΓ).1.le
        exact hnn.trans (le_csSup hb_pm ⟨Γ, hΓ, rfl⟩)
      · rw [adv1PM, Set.not_nonempty_iff_eq_empty.mp hne', Real.sSup_empty]
  have hge_pos : spectralSens f ≤ adv1 f := by
    by_cases hpos : 0 < spectralSens f
    · have hne_mat : sensMatrix f ≠ 0 := by
        intro h0
        rw [spectralSens, h0, matOpNorm_zero] at hpos
        exact lt_irrefl 0 hpos
      have hfeas : IsAdv1Matrix f (sensMatrix f) := by
        refine ⟨sensMatrix_nonneg f, fun x y h => ?_, hne_mat⟩
        rcases h with hfeq | hd
        · simp [sensMatrix, hfeq]
        · simp [sensMatrix, hd]
      have hmax_le : maxDiffNorm (sensMatrix f) ≤ 1 := by
        by_cases hne : ({ r : ℝ | ∃ i : Fin n,
            r = matOpNorm (hadamardProd (sensMatrix f) (diffMatrix i)) }).Nonempty
        · refine csSup_le hne ?_
          rintro r ⟨i, rfl⟩
          refine hadamard_diffMatrix_norm_le (fun x y hd => by simp [sensMatrix, hd]) i
            zero_le_one fun x => ?_
          unfold sensMatrix
          split_ifs <;> norm_num
        · rw [maxDiffNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
          norm_num
      have hmax_pos : 0 < maxDiffNorm (sensMatrix f) :=
        (signedAdv1_entry_le_maxDiffNorm ⟨hfeas.2.1, hfeas.2.2⟩).1
      have hge1 : spectralSens f ≤ matOpNorm (sensMatrix f) / maxDiffNorm (sensMatrix f) := by
        rw [le_div_iff₀ hmax_pos]
        exact mul_le_of_le_one_right (spectralSens_nonneg f) hmax_le
      have hb_pos : BddAbove { r : ℝ | ∃ Γ, IsAdv1Matrix f Γ ∧
          r = matOpNorm Γ / maxDiffNorm Γ } :=
        ⟨spectralSens f, fun _ ⟨Γ', hΓ', hr⟩ =>
          hr ▸ signedAdv1_ratio_le_spectralSens ⟨hΓ'.2.1, hΓ'.2.2⟩⟩
      exact hge1.trans (le_csSup hb_pos ⟨sensMatrix f, hfeas, rfl⟩)
    · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
      have hconst : ∀ x y, f x = f y := by
        by_contra h
        push Not at h
        have := (spectralSens_pos_iff_nonconst f).mpr h
        linarith
      have hempty : { r : ℝ | ∃ Γ, IsAdv1Matrix f Γ ∧ r = matOpNorm Γ / maxDiffNorm Γ } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Γ, hΓ, -⟩
        apply hΓ.2.2
        ext x y
        exact hΓ.2.1 x y (Or.inl (hconst x y))
      rw [h0, adv1, hempty, Real.sSup_empty]
  exact ⟨le_antisymm (hle_pos.trans hle_pm) hge_pos, le_antisymm hle_pm (hge_pos.trans hle_pos)⟩

/-- **Single-Bit Strong Weighted Adversary Equivalence (`SWA₁(f) = λ(f)`):**
ABKRT Eq. 51 / Theorem 28 (following Špalek–Szegedy 2006). -/
theorem swa1_eq_spectralSens {n : ℕ} (f : Assignment n → Bool) :
    swa1 f = spectralSens f := by
  have hobj_le : ∀ w, IsFeasibleSWA1 f w → swa1Obj w ≤ spectralSens f := by
    intro w hw
    obtain ⟨hsym, hnn, hsupp, x₀, y₀, hpos0⟩ := hw
    have hwt_pos_of : ∀ x y, 0 < w x y → 0 < swa1Weight w x ∧ 0 < swa1Weight w y := by
      intro x y hxy
      constructor
      · exact lt_of_lt_of_le hxy (Finset.single_le_sum (fun z _ => hnn x z) (Finset.mem_univ y))
      · have hyx : 0 < w y x := by rwa [hsym y x]
        exact lt_of_lt_of_le hyx (Finset.single_le_sum (fun z _ => hnn y z) (Finset.mem_univ x))
    let W : ℝ := ∑ x : Assignment n, swa1Weight w x
    have hW_pos : 0 < W :=
      lt_of_lt_of_le (hwt_pos_of x₀ y₀ hpos0).1
        (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ x₀))
    let Γ : Matrix (Assignment n) (Assignment n) ℝ :=
      fun x y => if 0 < w x y then w x y / Real.sqrt (swa1Weight w x * swa1Weight w y) else 0
    let v : Assignment n → ℝ := fun x => Real.sqrt (swa1Weight w x / W)
    have hΓ_feas : IsSignedAdv1Matrix f Γ := by
      refine ⟨fun x y h => ?_, ?_⟩
      · have hw0 : w x y = 0 := hsupp x y h
        simp [Γ, hw0]
      · intro h0
        have hxy0 : Γ x₀ y₀ = 0 := congrFun (congrFun h0 x₀) y₀
        have ⟨hwx, hwy⟩ := hwt_pos_of x₀ y₀ hpos0
        have hsqpos : 0 < Real.sqrt (swa1Weight w x₀ * swa1Weight w y₀) :=
          Real.sqrt_pos.mpr (mul_pos hwx hwy)
        have hgt : 0 < Γ x₀ y₀ := by
          simp only [Γ, hpos0, ↓reduceIte]
          exact div_pos hpos0 hsqpos
        linarith
    have hv_norm : vecNormSq v = 1 := by
      simp only [vecNormSq, v]
      have hterm : ∀ x : Assignment n, Real.sqrt (swa1Weight w x / W) ^ 2 = swa1Weight w x / W :=
        fun x => Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun y _ => hnn x y) hW_pos.le)
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hW_pos.ne'
    have hdot : v ⬝ᵥ (Γ *ᵥ v) = 1 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hterm : ∀ x y : Assignment n, v x * (Γ x y * v y) = w x y / W := by
        intro x y
        by_cases hxy : 0 < w x y
        · obtain ⟨hwx, hwy⟩ := hwt_pos_of x y hxy
          have hsq : Real.sqrt (swa1Weight w x / W) * Real.sqrt (swa1Weight w y / W) =
              Real.sqrt (swa1Weight w x * swa1Weight w y) / W := by
            rw [← Real.sqrt_mul (div_nonneg hwx.le hW_pos.le)]
            have hmul : swa1Weight w x / W * (swa1Weight w y / W) =
                (swa1Weight w x * swa1Weight w y) / W ^ 2 := by ring
            rw [hmul, Real.sqrt_div (mul_nonneg hwx.le hwy.le), Real.sqrt_sq hW_pos.le]
          have hsqpos : Real.sqrt (swa1Weight w x * swa1Weight w y) ≠ 0 :=
            (Real.sqrt_pos.mpr (mul_pos hwx hwy)).ne'
          simp only [v, Γ, hxy, ↓reduceIte]
          calc Real.sqrt (swa1Weight w x / W) *
                (w x y / Real.sqrt (swa1Weight w x * swa1Weight w y) *
                  Real.sqrt (swa1Weight w y / W))
              = w x y / Real.sqrt (swa1Weight w x * swa1Weight w y) *
                  (Real.sqrt (swa1Weight w x / W) * Real.sqrt (swa1Weight w y / W)) := by ring
            _ = w x y / Real.sqrt (swa1Weight w x * swa1Weight w y) *
                  (Real.sqrt (swa1Weight w x * swa1Weight w y) / W) := by rw [hsq]
            _ = w x y / W := by field_simp [hsqpos]
        · have hw0 : w x y = 0 := le_antisymm (not_lt.mp hxy) (hnn x y)
          simp [Γ, hw0]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hW_pos.ne'
    have hnorm_ge1 : 1 ≤ matOpNorm Γ := by
      rw [← hdot]
      exact dotProduct_mulVec_le_matOpNorm Γ hv_norm hv_norm
    have hratio := signedAdv1_ratio_le_spectralSens hΓ_feas
    have hmax_pos : 0 < maxDiffNorm Γ := (signedAdv1_entry_le_maxDiffNorm hΓ_feas).1
    have hinv_le : 1 / maxDiffNorm Γ ≤ spectralSens f := by
      calc 1 / maxDiffNorm Γ ≤ matOpNorm Γ / maxDiffNorm Γ :=
            div_le_div_of_nonneg_right hnorm_ge1 hmax_pos.le
        _ ≤ spectralSens f := hratio
    -- Pick a coordinate `(x_m, i_m)` maximizing `|Γ x (flipBit x i)|`.
    have hex_edge : ∃ p : Assignment n × Fin n, 0 < w p.1 (flipBit p.1 p.2) := by
      have h1 : hammingDist x₀ y₀ = 1 := by
        by_contra hd
        have := hsupp x₀ y₀ (Or.inr hd)
        linarith
      obtain ⟨i₀, rfl⟩ := hammingDist_eq_one_iff.mp h1
      exact ⟨(x₀, i₀), hpos0⟩
    let S : Finset (Assignment n × Fin n) :=
      Finset.univ.filter fun p => 0 < w p.1 (flipBit p.1 p.2)
    have hSne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hex_edge
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    obtain ⟨pm, hpm_mem, hpm_max⟩ := Finset.exists_max_image S
      (fun p => Γ p.1 (flipBit p.1 p.2)) hSne
    have hpm_pos : 0 < w pm.1 (flipBit pm.1 pm.2) := (Finset.mem_filter.mp hpm_mem).2
    have hΓm_pos : 0 < Γ pm.1 (flipBit pm.1 pm.2) := by
      obtain ⟨hwx, hwy⟩ := hwt_pos_of pm.1 (flipBit pm.1 pm.2) hpm_pos
      simp only [Γ, hpm_pos, ↓reduceIte]
      exact div_pos hpm_pos (Real.sqrt_pos.mpr (mul_pos hwx hwy))
    have hmax_le_m : maxDiffNorm Γ ≤ Γ pm.1 (flipBit pm.1 pm.2) := by
      by_cases hne_i : ({ r : ℝ | ∃ i : Fin n,
          r = matOpNorm (hadamardProd Γ (diffMatrix i)) }).Nonempty
      · refine csSup_le hne_i ?_
        rintro r ⟨i, rfl⟩
        refine hadamard_diffMatrix_norm_le (fun x y hd => hΓ_feas.1 x y (Or.inr hd)) i
          hΓm_pos.le fun x => ?_
        by_cases hwx : 0 < w x (flipBit x i)
        · have hnn_g : 0 ≤ Γ x (flipBit x i) := by
            obtain ⟨ha, hb⟩ := hwt_pos_of x (flipBit x i) hwx
            simp only [Γ, hwx, ↓reduceIte]
            exact div_nonneg hwx.le (Real.sqrt_nonneg _)
          rw [abs_of_nonneg hnn_g]
          exact hpm_max (x, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩)
        · have hw0 : w x (flipBit x i) = 0 := le_antisymm (not_lt.mp hwx) (hnn _ _)
          simp [Γ, hw0, hΓm_pos.le]
      · rw [maxDiffNorm, Set.not_nonempty_iff_eq_empty.mp hne_i, Real.sSup_empty]
        exact hΓm_pos.le
    have hobj_bdd : BddBelow { r : ℝ | ∃ (x : Assignment n) (i : Fin n),
        0 < w x (flipBit x i) ∧
        r = Real.sqrt (swa1Weight w x * swa1Weight w (flipBit x i)) / w x (flipBit x i) } := by
      refine ⟨0, ?_⟩
      rintro r ⟨x, i, hpos_xi, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) hpos_xi.le
    have hinv_eq : Real.sqrt (swa1Weight w pm.1 * swa1Weight w (flipBit pm.1 pm.2)) /
        w pm.1 (flipBit pm.1 pm.2) = 1 / Γ pm.1 (flipBit pm.1 pm.2) := by
      simp only [Γ, hpm_pos, ↓reduceIte]
      rw [one_div_div]
    calc swa1Obj w
        ≤ Real.sqrt (swa1Weight w pm.1 * swa1Weight w (flipBit pm.1 pm.2)) /
            w pm.1 (flipBit pm.1 pm.2) := csInf_le hobj_bdd ⟨pm.1, pm.2, hpm_pos, rfl⟩
      _ = 1 / Γ pm.1 (flipBit pm.1 pm.2) := hinv_eq
      _ ≤ 1 / maxDiffNorm Γ := one_div_le_one_div_of_le hmax_pos hmax_le_m
      _ ≤ spectralSens f := hinv_le
  apply le_antisymm
  · by_cases hne : ({ r : ℝ | ∃ w, IsFeasibleSWA1 f w ∧ r = swa1Obj w }).Nonempty
    · exact csSup_le hne fun _ ⟨w, hw, hr⟩ => hr ▸ hobj_le w hw
    · rw [swa1, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact spectralSens_nonneg f
  · by_cases hpos : 0 < spectralSens f
    · obtain ⟨v, hv_nn, hv_norm, hv_eig⟩ :=
        exists_nonneg_eigenvector_of_symm_nonneg (sensMatrix_isHermitian f) (sensMatrix_nonneg f)
      let w : Assignment n → Assignment n → ℝ := fun x y => v x * v y * sensMatrix f x y
      have hfeas : IsFeasibleSWA1 f w := by
        refine ⟨fun x y => ?_, fun x y => ?_, fun x y h => ?_, ?_⟩
        · dsimp only [w]; rw [sensMatrix_symm_apply f x y]; ring
        · exact mul_nonneg (mul_nonneg (hv_nn x) (hv_nn y)) (sensMatrix_nonneg f x y)
        · dsimp only [w]
          rcases h with hfeq | hd
          · simp [sensMatrix, hfeq]
          · simp [sensMatrix, hd]
        · by_contra hno
          push Not at hno
          have hsum0 : ∑ x, ∑ y, w x y = 0 :=
            Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
              le_antisymm (hno x y)
                (mul_nonneg (mul_nonneg (hv_nn x) (hv_nn y)) (sensMatrix_nonneg f x y))
          have hdot : ∑ x, ∑ y, w x y = spectralSens f := by
            have h1 : v ⬝ᵥ (sensMatrix f *ᵥ v) = spectralSens f := by
              rw [hv_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv_norm, mul_one]
              rfl
            rw [← h1]
            simp only [dotProduct, Matrix.mulVec, w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          linarith
      have hwt : ∀ x, swa1Weight w x = spectralSens f * v x ^ 2 := fun x => by
        have hx := congrFun hv_eig x
        simp only [swa1Weight, w]
        calc ∑ y : Assignment n, v x * v y * sensMatrix f x y
            = v x * ∑ y : Assignment n, sensMatrix f x y * v y := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
          _ = v x * (sensMatrix f *ᵥ v) x := rfl
          _ = v x * (spectralSens f * v x) := by rw [hx]; rfl
          _ = spectralSens f * v x ^ 2 := by ring
      have hobj_ge : spectralSens f ≤ swa1Obj w := by
        obtain ⟨x₁, y₁, hpos1⟩ := hfeas.2.2.2
        have h1 : hammingDist x₁ y₁ = 1 := by
          by_contra hd
          have := hfeas.2.2.1 x₁ y₁ (Or.inr hd)
          linarith
        obtain ⟨i₁, rfl⟩ := hammingDist_eq_one_iff.mp h1
        have hne_s : ({ r : ℝ | ∃ (x : Assignment n) (i : Fin n),
            0 < w x (flipBit x i) ∧
            r = Real.sqrt (swa1Weight w x * swa1Weight w (flipBit x i)) /
              w x (flipBit x i) }).Nonempty :=
          ⟨_, x₁, i₁, hpos1, rfl⟩
        refine le_csInf hne_s ?_
        rintro r ⟨x, i, hpos_xi, rfl⟩
        have hsens1 : sensMatrix f x (flipBit x i) = 1 := by
          by_contra hne1
          have hfeq : f x = f (flipBit x i) := by
            by_contra hne
            exact hne1 (by simp [sensMatrix, hammingDist_flipBit, hne])
          have := hfeas.2.2.1 x (flipBit x i) (Or.inl hfeq)
          linarith
        have hprod_pos : 0 < v x * v (flipBit x i) := by
          simpa [w, hsens1] using hpos_xi
        have hw_eq : w x (flipBit x i) = v x * v (flipBit x i) := by simp [w, hsens1]
        rw [hwt x, hwt (flipBit x i), hw_eq]
        have hmul : spectralSens f * v x ^ 2 * (spectralSens f * v (flipBit x i) ^ 2) =
            (spectralSens f * (v x * v (flipBit x i))) ^ 2 := by ring
        rw [hmul, Real.sqrt_sq (mul_nonneg hpos.le hprod_pos.le),
          mul_div_cancel_right₀ _ hprod_pos.ne']
      have hb : BddAbove { r : ℝ | ∃ w, IsFeasibleSWA1 f w ∧ r = swa1Obj w } :=
        ⟨spectralSens f, fun _ ⟨w', hw', hr⟩ => hr ▸ hobj_le w' hw'⟩
      exact hobj_ge.trans (le_csSup hb ⟨w, hfeas, rfl⟩)
    · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
      have hconst : ∀ x y, f x = f y := by
        by_contra h
        push Not at h
        have := (spectralSens_pos_iff_nonconst f).mpr h
        linarith
      have hempty : { r : ℝ | ∃ w, IsFeasibleSWA1 f w ∧ r = swa1Obj w } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, hw, -⟩
        obtain ⟨x, y, hxy⟩ := hw.2.2.2
        have := hw.2.2.1 x y (Or.inl (hconst x y))
        linarith
      rw [h0, swa1, hempty, Real.sSup_empty]

/-- Frobenius inner product of two real PSD matrices is nonnegative. -/
theorem frobInner_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  let U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUstar : star U = Uᵀ := rfl
  have hspec : A = U * Matrix.diagonal hA.1.eigenvalues * Uᵀ := by
    simpa [U, hUstar] using hA.1.spectral_theorem
  have hexpand : frobInner A B =
      ∑ k : ι, hA.1.eigenvalues k * ((fun i => U i k) ⬝ᵥ (B *ᵥ (fun j => U j k))) := by
    have hA_ij : ∀ i j : ι, A i j = ∑ k : ι, hA.1.eigenvalues k * U i k * U j k := by
      intro i j
      conv_lhs => rw [hspec]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [frobInner, dotProduct, Matrix.mulVec, Finset.mul_sum]
    simp_rw [hA_ij, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : (∑ i : ι, ∑ k : ι, ∑ j : ι,
        hA.1.eigenvalues k * U i k * U j k * B i j) =
        ∑ k : ι, ∑ i : ι, ∑ j : ι,
        hA.1.eigenvalues k * (U i k * (B i j * U j k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    calc ∑ j : ι, ∑ i : ι, ∑ k : ι, hA.1.eigenvalues k * U i k * U j k * B i j
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, hA.1.eigenvalues k * U i k * U j k * B i j :=
            Finset.sum_comm
      _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, hA.1.eigenvalues k * U i k * U j k * B i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : ι,
            hA.1.eigenvalues k * (U i k * (B i j * U j k)) := hswap
  rw [hexpand]
  refine Finset.sum_nonneg fun k _ => ?_
  have hlam : 0 ≤ hA.1.eigenvalues k := hA.eigenvalues_nonneg k
  have hquad : 0 ≤ (fun i => U i k) ⬝ᵥ (B *ᵥ (fun j => U j k)) := by
    simpa using hB.dotProduct_mulVec_nonneg (fun i => U i k)
  exact mul_nonneg hlam hquad

/-- `2×2` principal minor inequality for real PSD matrices: `R x y ^ 2 ≤ R x x * R y y`. -/
theorem posSemidef_offDiag_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (x y : ι) :
    0 ≤ R x x ∧ R x y ^ 2 ≤ R x x * R y y := by
  have hdiag : ∀ z : ι, 0 ≤ R z z := fun z => by
    have h := hR.dotProduct_mulVec_nonneg (Pi.single z 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  refine ⟨hdiag x, ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [sq]
  · have hsym : R y x = R x y := by
      have := congrFun (congrFun hR.1 y) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hquad : ∀ t : ℝ, 0 ≤ R x x + 2 * t * R x y + t ^ 2 * R y y := fun t => by
      let u : ι → ℝ := Pi.single x 1 + t • Pi.single y 1
      have h := hR.dotProduct_mulVec_nonneg u
      have hexp : u ⬝ᵥ (R *ᵥ u) = R x x + 2 * t * R x y + t ^ 2 * R y y := by
        have h1 : ∀ z : ι, (R *ᵥ u) z = R z x + t * R z y := fun z => by
          simp only [u, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_add, Finset.sum_add_distrib]
          have ha : ∑ j : ι, R z j * (if j = x then (1 : ℝ) else 0) = R z x := by
            simp
          have hb : ∑ j : ι, R z j * (t * if j = y then (1 : ℝ) else 0) = t * R z y := by
            have hterm : ∀ j : ι, R z j * (t * if j = y then (1 : ℝ) else 0) =
                if j = y then t * R z y else 0 := fun j => by
              by_cases hj : j = y
              · subst hj; simp [mul_comm]
              · simp [hj]
            simp_rw [hterm]
            simp
          rw [ha, hb]
        simp only [dotProduct, h1]
        have hsum : ∑ i : ι, u i * (R i x + t * R i y) =
            (R x x + t * R x y) + t * (R y x + t * R y y) := by
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, add_mul,
            Finset.sum_add_distrib]
          have ha : ∑ i : ι, (if i = x then (1 : ℝ) else 0) * (R i x + t * R i y) =
              R x x + t * R x y := by
            simp
          have hb : ∑ i : ι, (t * if i = y then (1 : ℝ) else 0) * (R i x + t * R i y) =
              t * (R y x + t * R y y) := by
            have hterm : ∀ i : ι, (t * if i = y then (1 : ℝ) else 0) * (R i x + t * R i y) =
                if i = y then t * (R y x + t * R y y) else 0 := fun i => by
              by_cases hi : i = y
              · subst hi; simp
              · simp [hi]
            simp_rw [hterm]
            simp
          rw [ha, hb]
        rw [hsum, hsym]
        ring
      have h' : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by simpa using h
      linarith
    by_cases hy0 : R y y = 0
    · have hxy0 : R x y = 0 := by
        by_contra hne
        have hbad := hquad (-(R x x + 1) / (2 * R x y))
        rw [hy0, mul_zero, add_zero] at hbad
        have hsimp : 2 * (-(R x x + 1) / (2 * R x y)) * R x y = -(R x x + 1) := by
          field_simp [hne]
        linarith
      rw [hxy0, hy0]; norm_num
    · have hypos : 0 < R y y := lt_of_le_of_ne (hdiag y) (Ne.symm hy0)
      have hmin := hquad (-R x y / R y y)
      have hsimp : R x x + 2 * (-R x y / R y y) * R x y + (-R x y / R y y) ^ 2 * R y y =
          (R x x * R y y - R x y ^ 2) / R y y := by
        field_simp [hypos.ne']
        ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith

/-- **Weak SDP Duality & Primal-Dual Sandwich:** `λ(f) ≤ GSA₁(f) ≤ GSA₁Dual(f) = MM₁(f)`. -/
theorem spectralSens_le_gsa1_le_gsa1Dual_eq_mm1 {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ gsa1 f ∧ gsa1 f ≤ gsa1Dual f ∧ gsa1Dual f = mm1 f := by
  -- Step 1: Weak duality `frobInner Z A_f ≤ α` for all primal `(Z, Δ)` and dual `(α, R)`.
  have hweak : ∀ Z Δ α R, IsFeasibleGSA1 n Z Δ → IsFeasibleGSA1Dual f α R →
      frobInner Z (sensMatrix f) ≤ α := by
    intro Z Δ α R hP hD
    obtain ⟨hΔdiag, hΔtr, hΔpsd, hZnn⟩ := hP
    obtain ⟨hRpsd, hRdiag, hRcov⟩ := hD
    have hΔnn : ∀ x : Assignment n, 0 ≤ Δ x x := by
      intro x
      by_cases hn0 : 0 < n
      · let i0 : Fin n := ⟨0, hn0⟩
        have h0 := (posSemidef_offDiag_sq_le (hΔpsd i0) x x).1
        simp only [Matrix.sub_apply, hadamardProd, diffMatrix, ne_eq, not_true_eq_false, ↓reduceIte,
          mul_zero, sub_zero] at h0
        exact h0
      · have hn : n = 0 := by omega
        subst hn
        have htr : Δ x x = 1 := by
          have htr' : ∑ y : Assignment 0, Δ y y = 1 := hΔtr
          have hsing : ∑ y : Assignment 0, Δ y y = Δ x x := by
            rw [Finset.sum_eq_single x]
            · intro y _ hyx
              exact (hyx (funext fun i => i.elim0)).elim
            · intro hx; exact (hx (Finset.mem_univ x)).elim
          linarith
        linarith
    have hstep1 : frobInner Z (sensMatrix f) ≤
        ∑ i : Fin n, frobInner (hadamardProd Z (diffMatrix i)) (R i) := by
      calc frobInner Z (sensMatrix f)
          ≤ ∑ x, ∑ y, Z x y * (∑ i : Fin n, R i x y * diffMatrix i x y) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hRcov x y) (hZnn x y)
        _ = ∑ i : Fin n, frobInner (hadamardProd Z (diffMatrix i)) (R i) := by
              simp only [frobInner, hadamardProd, Finset.mul_sum]
              rw [Finset.sum_comm]
              have h1 : ∀ y : Assignment n,
                  ∑ x : Assignment n, ∑ i : Fin n, Z x y * (R i x y * diffMatrix i x y) =
                  ∑ i : Fin n, ∑ x : Assignment n, Z x y * diffMatrix i x y * R i x y := by
                intro y
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hstep2 : ∑ i : Fin n, frobInner (hadamardProd Z (diffMatrix i)) (R i) ≤
        ∑ i : Fin n, frobInner Δ (R i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hge0 := frobInner_nonneg_of_posSemidef (hΔpsd i) (hRpsd i)
      have hsub : frobInner (Δ - hadamardProd Z (diffMatrix i)) (R i) =
          frobInner Δ (R i) - frobInner (hadamardProd Z (diffMatrix i)) (R i) := by
        simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hstep3 : ∑ i : Fin n, frobInner Δ (R i) ≤ α := by
      have hdiag_frob : ∀ i : Fin n, frobInner Δ (R i) = ∑ x, Δ x x * R i x x := fun i => by
        unfold frobInner
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · intro y _ hyx; simp [hΔdiag x y hyx.symm]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      simp_rw [hdiag_frob]
      rw [Finset.sum_comm]
      calc ∑ x : Assignment n, ∑ i : Fin n, Δ x x * R i x x
          = ∑ x : Assignment n, Δ x x * ∑ i : Fin n, R i x x :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x : Assignment n, Δ x x * α :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hRdiag x) (hΔnn x)
        _ = (∑ x : Assignment n, Δ x x) * α := (Finset.sum_mul _ _ _).symm
        _ = α := by
              have htr' : ∑ x : Assignment n, Δ x x = 1 := hΔtr
              rw [htr', one_mul]
    exact hstep1.trans (hstep2.trans hstep3)
  -- Step 2: Explicit feasible primal witness `(Z, Δ)` achieving `λ(f)`.
  have hprimal_ex : ∃ Z Δ, IsFeasibleGSA1 n Z Δ ∧ frobInner Z (sensMatrix f) = spectralSens f := by
    obtain ⟨v, hv_nn, hv_norm, hv_eig⟩ :=
      exists_nonneg_eigenvector_of_symm_nonneg (sensMatrix_isHermitian f) (sensMatrix_nonneg f)
    let Z : Matrix (Assignment n) (Assignment n) ℝ := fun x y => sensMatrix f x y * v x * v y
    let Δ : Matrix (Assignment n) (Assignment n) ℝ := Matrix.diagonal fun x => v x ^ 2
    refine ⟨Z, Δ, ⟨fun x y hxy => by simp [Δ, hxy], ?_, fun i => ?_,
      fun x y => mul_nonneg (mul_nonneg (sensMatrix_nonneg f x y) (hv_nn x)) (hv_nn y)⟩, ?_⟩
    · simpa [Matrix.trace, Matrix.diag, Δ, vecNormSq] using hv_norm
    · have hH : (Δ - hadamardProd Z (diffMatrix i)).IsHermitian := by
        ext x y
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Δ,
          Matrix.diagonal_apply, hadamardProd, Z, diffMatrix]
        have hsy : sensMatrix f y x = sensMatrix f x y := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (sensMatrix_symm f) x) y
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          simp only [hxy, hyx, ↓reduceIte, hsy, ne_comm]
          ring
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun u => ?_
      have hZsupp : ∀ x y, hammingDist x y ≠ 1 → Z x y = 0 := fun x y hd => by
        simp [Z, sensMatrix, hd]
      have hquad : u ⬝ᵥ ((Δ - hadamardProd Z (diffMatrix i)) *ᵥ u) =
          (1 / 2 : ℝ) * ∑ x : Assignment n,
            (if f x ≠ f (flipBit x i) then
              (v x * u x - v (flipBit x i) * u (flipBit x i)) ^ 2
            else
              2 * (v x * u x) ^ 2) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        have hΔu : u ⬝ᵥ (Δ *ᵥ u) = ∑ x : Assignment n, (v x * u x) ^ 2 := by
          simp only [dotProduct, Δ, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hΔu_sym : ∑ x : Assignment n, (v x * u x) ^ 2 =
            (1 / 2 : ℝ) * ∑ x : Assignment n,
              ((v x * u x) ^ 2 + (v (flipBit x i) * u (flipBit x i)) ^ 2) := by
          rw [Finset.sum_add_distrib]
          have hbij : ∑ x : Assignment n, (v (flipBit x i) * u (flipBit x i)) ^ 2 =
              ∑ x : Assignment n, (v x * u x) ^ 2 :=
            Fintype.sum_bijective (fun x => flipBit x i) (flipBit_bijective i) _ _ fun _ => rfl
          rw [hbij]; ring
        have hZu : u ⬝ᵥ (hadamardProd Z (diffMatrix i) *ᵥ u) =
            ∑ x : Assignment n,
              if f x ≠ f (flipBit x i) then
                (v x * u x) * (v (flipBit x i) * u (flipBit x i))
              else 0 := by
          simp only [dotProduct, hadamard_diffMatrix_mulVec hZsupp i u]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hne : f x ≠ f (flipBit x i)
          · simp [Z, sensMatrix, hammingDist_flipBit, hne]; ring
          · simp [Z, sensMatrix, hne]
        rw [hΔu, hΔu_sym, hZu]
        have hsub : (1 / 2 : ℝ) * ∑ x : Assignment n,
              ((v x * u x) ^ 2 + (v (flipBit x i) * u (flipBit x i)) ^ 2) -
            ∑ x : Assignment n,
              (if f x ≠ f (flipBit x i) then
                (v x * u x) * (v (flipBit x i) * u (flipBit x i)) else 0) =
            (1 / 2 : ℝ) * ∑ x : Assignment n,
              ((v x * u x) ^ 2 + (v (flipBit x i) * u (flipBit x i)) ^ 2 -
                2 * (if f x ≠ f (flipBit x i) then
                  (v x * u x) * (v (flipBit x i) * u (flipBit x i)) else 0)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        rw [hsub]
        have hsplit : ∑ x : Assignment n,
              (if f x ≠ f (flipBit x i) then
                (v x * u x - v (flipBit x i) * u (flipBit x i)) ^ 2
              else 2 * (v x * u x) ^ 2) =
            ∑ x : Assignment n,
              ((v x * u x) ^ 2 + (v (flipBit x i) * u (flipBit x i)) ^ 2 -
                2 * (if f x ≠ f (flipBit x i) then
                  (v x * u x) * (v (flipBit x i) * u (flipBit x i)) else 0)) := by
          have hfeq_sum : ∑ x : Assignment n,
                (if f x = f (flipBit x i) then (v (flipBit x i) * u (flipBit x i)) ^ 2 else 0) =
              ∑ x : Assignment n,
                (if f x = f (flipBit x i) then (v x * u x) ^ 2 else 0) := by
            refine Fintype.sum_bijective (fun x => flipBit x i) (flipBit_bijective i) _ _ fun x => ?_
            simp only [flipBit_flipBit, eq_comm]
          have hL : ∑ x : Assignment n,
                (if f x ≠ f (flipBit x i) then
                  (v x * u x - v (flipBit x i) * u (flipBit x i)) ^ 2
                else 2 * (v x * u x) ^ 2) =
              ∑ x : Assignment n,
                (if f x ≠ f (flipBit x i) then
                  (v x * u x - v (flipBit x i) * u (flipBit x i)) ^ 2 else 0) +
              ∑ x : Assignment n,
                (if f x = f (flipBit x i) then (v x * u x) ^ 2 else 0) +
              ∑ x : Assignment n,
                (if f x = f (flipBit x i) then (v x * u x) ^ 2 else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h : f x = f (flipBit x i)
            · simp [h]; ring
            · simp [h]
          rw [hL]
          conv_lhs => arg 2; rw [← hfeq_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : f x = f (flipBit x i)
          · simp [h]
          · simp [h]; ring
        rw [hsplit]
      change 0 ≤ u ⬝ᵥ ((Δ - hadamardProd Z (diffMatrix i)) *ᵥ u)
      rw [hquad]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
      split_ifs
      · exact sq_nonneg _
      · positivity
    · have h1 : v ⬝ᵥ (sensMatrix f *ᵥ v) = spectralSens f := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv_norm, mul_one]
        rfl
      rw [← h1]
      simp only [frobInner, Z, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      unfold sensMatrix
      split_ifs <;> ring
  -- Step 3: Explicit feasible dual / `MM₁` witness `w ≡ 1` showing dual sets are nonempty.
  have hmm1_ex : IsFeasibleMM1 f (fun _ _ => (1 : ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ _ _ => by norm_num⟩
  have hdual_of_mm1 : ∀ w, IsFeasibleMM1 f w →
      ∃ R, IsFeasibleGSA1Dual f (mm1Obj w) R := by
    intro w hw
    let R : Fin n → Matrix (Assignment n) (Assignment n) ℝ :=
      fun i x y => Real.sqrt (w x i) * Real.sqrt (w y i)
    refine ⟨R, fun i => ?_, fun x => ?_, fun x y => ?_⟩
    · have hH : (R i).IsHermitian := by
        ext x y
        rw [Matrix.conjTranspose_apply]
        simp [R, mul_comm]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun u => ?_
      change 0 ≤ u ⬝ᵥ (R i *ᵥ u)
      have hsq : u ⬝ᵥ (R i *ᵥ u) = (∑ x : Assignment n, Real.sqrt (w x i) * u x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, R, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hsq]; exact sq_nonneg _
    · have hbdd : BddAbove { r : ℝ | ∃ z : Assignment n, r = ∑ i : Fin n, w z i } :=
        ⟨∑ z : Assignment n, ∑ i : Fin n, w z i, fun _ ⟨z, hz⟩ =>
          hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hw.1 u i)
            (Finset.mem_univ z)⟩
      have hdiag : ∑ i : Fin n, R i x x = ∑ i : Fin n, w x i :=
        Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (hw.1 x i)
      rw [hdiag]
      exact le_csSup hbdd ⟨x, rfl⟩
    · by_cases hcond : hammingDist x y = 1 ∧ f x ≠ f y
      · obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp hcond.1
        have hsens1 : sensMatrix f x (flipBit x i) = 1 := by
          simp [sensMatrix, hcond.1, hcond.2]
        rw [hsens1]
        have hterm : R i x (flipBit x i) * diffMatrix i x (flipBit x i) ≤
            ∑ j : Fin n, R j x (flipBit x i) * diffMatrix j x (flipBit x i) :=
          Finset.single_le_sum
            (f := fun j : Fin n => R j x (flipBit x i) * diffMatrix j x (flipBit x i))
            (fun j _ => mul_nonneg
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (by dsimp only [diffMatrix]; split_ifs <;> norm_num))
            (Finset.mem_univ i)
        have hdi : diffMatrix i x (flipBit x i) = 1 := by
          cases x i <;> simp [diffMatrix, flipBit]
        have hge1 : 1 ≤ R i x (flipBit x i) := by
          dsimp only [R]
          rw [← Real.sqrt_mul (hw.1 x i)]
          exact Real.one_le_sqrt.mpr (hw.2 x i hcond.2)
        rw [hdi, mul_one] at hterm
        linarith
      · have hsens0 : sensMatrix f x y = 0 := by simp [sensMatrix, hcond]
        rw [hsens0]
        exact Finset.sum_nonneg fun j _ => mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by dsimp only [diffMatrix]; split_ifs <;> norm_num)
  have hmm1_of_dual : ∀ α R, IsFeasibleGSA1Dual f α R →
      ∃ w, IsFeasibleMM1 f w ∧ mm1Obj w ≤ α := by
    intro α R hD
    obtain ⟨hRpsd, hRdiag, hRcov⟩ := hD
    let w : Assignment n → Fin n → ℝ := fun x i => R i x x
    refine ⟨w, ⟨fun x i => (posSemidef_offDiag_sq_le (hRpsd i) x x).1, fun x i hne => ?_⟩, ?_⟩
    · have hcov := hRcov x (flipBit x i)
      have hsens1 : sensMatrix f x (flipBit x i) = 1 := by
        simp [sensMatrix, hammingDist_flipBit, hne]
      have hsum : ∑ j : Fin n, R j x (flipBit x i) * diffMatrix j x (flipBit x i) =
          R i x (flipBit x i) := by
        rw [Finset.sum_eq_single i]
        · cases hx : x i <;> simp [diffMatrix, flipBit, hx]
        · intro j _ hji
          simp [diffMatrix, flipBit_ne_coord x hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsens1, hsum] at hcov
      have hsq := (posSemidef_offDiag_sq_le (hRpsd i) x (flipBit x i)).2
      have h1 : (1 : ℝ) ≤ R i x (flipBit x i) ^ 2 := by nlinarith
      exact h1.trans hsq
    · refine csSup_le ⟨∑ i : Fin n, w (fun _ => false) i, fun _ => false, rfl⟩ ?_
      rintro r ⟨x, rfl⟩
      exact hRdiag x
  -- Step 4: Assemble `λ ≤ GSA₁ ≤ GSA₁Dual = MM₁`.
  obtain ⟨R₀, hR₀⟩ := hdual_of_mm1 _ hmm1_ex
  have hprimal_bdd : BddAbove { r : ℝ | ∃ Z Δ, IsFeasibleGSA1 n Z Δ ∧
      r = frobInner Z (sensMatrix f) } :=
    ⟨mm1Obj (fun _ _ => (1 : ℝ)), fun _ ⟨Z, Δ, hP, hr⟩ => hr ▸ hweak Z Δ _ R₀ hP hR₀⟩
  obtain ⟨Zp, Δp, hPp, hfp⟩ := hprimal_ex
  have h1 : spectralSens f ≤ gsa1 f := by
    rw [← hfp]
    exact le_csSup hprimal_bdd ⟨Zp, Δp, hPp, rfl⟩
  have hdual_bdd : BddBelow { α : ℝ | ∃ R, IsFeasibleGSA1Dual f α R } :=
    ⟨frobInner Zp (sensMatrix f), fun α ⟨R, hD⟩ => hweak Zp Δp α R hPp hD⟩
  have h2 : gsa1 f ≤ gsa1Dual f := by
    refine csSup_le ⟨_, Zp, Δp, hPp, rfl⟩ ?_
    rintro r ⟨Z, Δ, hP, rfl⟩
    refine le_csInf ⟨_, R₀, hR₀⟩ ?_
    rintro α ⟨R, hD⟩
    exact hweak Z Δ α R hP hD
  have hmm1_bdd : BddBelow { r : ℝ | ∃ w, IsFeasibleMM1 f w ∧ r = mm1Obj w } :=
    ⟨0, fun _ ⟨w, hw, hr⟩ => hr ▸ by
      have hbdd : BddAbove { r : ℝ | ∃ z : Assignment n, r = ∑ i : Fin n, w z i } :=
        ⟨∑ z : Assignment n, ∑ i : Fin n, w z i, fun _ ⟨z, hz⟩ =>
          hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hw.1 u i)
            (Finset.mem_univ z)⟩
      exact (Finset.sum_nonneg fun i _ => hw.1 (fun _ => false) i).trans
        (le_csSup hbdd ⟨fun _ => false, rfl⟩)⟩
  have h3 : gsa1Dual f = mm1 f := by
    apply le_antisymm
    · refine le_csInf ⟨_, _, hmm1_ex, rfl⟩ ?_
      rintro r ⟨w, hw, rfl⟩
      obtain ⟨R, hR⟩ := hdual_of_mm1 w hw
      exact csInf_le hdual_bdd ⟨R, hR⟩
    · refine le_csInf ⟨_, R₀, hR₀⟩ ?_
      rintro α ⟨R, hD⟩
      obtain ⟨w, hw, hle⟩ := hmm1_of_dual α R hD
      exact (csInf_le hmm1_bdd ⟨w, hw, rfl⟩).trans hle
  exact ⟨h1, h2, h3⟩

/-- Connected-component equivalence relation on the sensitivity graph `G_f`. -/
def SensReach {n : ℕ} (f : Assignment n → Bool) (x y : Assignment n) : Prop :=
  Relation.ReflTransGen (fun u v => hammingDist u v = 1 ∧ f u ≠ f v) x y

/-- `SensReach f` is symmetric. -/
theorem sensReach_symm {n : ℕ} (f : Assignment n → Bool) {x y : Assignment n}
    (h : SensReach f x y) : SensReach f y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨by rw [hammingDist_comm]; exact hstep.1, hstep.2.symm⟩ ih

/-- Setoid induced by connected components of the sensitivity graph `G_f`. -/
def sensSetoid {n : ℕ} (f : Assignment n → Bool) : Setoid (Assignment n) where
  r := SensReach f
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, fun h => sensReach_symm f h,
    fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

/-- **Connected-Component Perron–Frobenius Upper Bound (`MM₁(f) ≤ λ(f)`):**
Decomposing `G_f` into connected components yields strictly positive principal eigenvectors
on every non-isolated component and an explicit feasible `MM₁` weight scheme with objective
at most `λ(f)`, closing strong SDP duality for `GSA₁(f)` directly. -/
theorem mm1_le_spectralSens {n : ℕ} (f : Assignment n → Bool) :
    mm1 f ≤ spectralSens f := by
  classical
  let s := sensSetoid f
  let Q := Quotient s
  have hcomp_eig : ∀ q : Q,
      ∃ (v : { y : Assignment n // Quotient.mk s y = q } → ℝ),
        (∀ y, 0 ≤ v y) ∧ vecNormSq v = 1 ∧
        let A_q := (sensMatrix f).submatrix
          (Subtype.val : { y : Assignment n // Quotient.mk s y = q } → Assignment n) Subtype.val
        A_q *ᵥ v = matOpNorm A_q • v := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    let valFn : { y : Assignment n // Quotient.mk s y = Quotient.mk s x₀ } → Assignment n :=
      Subtype.val
    let A_q := (sensMatrix f).submatrix valFn valFn
    have hH : A_q.IsHermitian := by
      ext a b
      simp only [A_q, valFn, Matrix.conjTranspose_apply, star_trivial, Matrix.submatrix_apply]
      simpa [Matrix.transpose_apply] using congrFun (congrFun (sensMatrix_symm f) a.1) b.1
    exact @exists_nonneg_eigenvector_of_symm_nonneg _ _ _ ⟨⟨x₀, rfl⟩⟩ _ hH
      fun a b => sensMatrix_nonneg f a.1 b.1
  choose compV hV_nn hV_norm hV_eig using hcomp_eig
  let Acomp : ∀ q : Q, Matrix { y : Assignment n // Quotient.mk s y = q }
      { y : Assignment n // Quotient.mk s y = q } ℝ :=
    fun q => (sensMatrix f).submatrix Subtype.val Subtype.val
  have hlam_le : ∀ q : Q, matOpNorm (Acomp q) ≤ spectralSens f := fun q =>
    matOpNorm_submatrix_le (sensMatrix f) Subtype.val Subtype.val
      Subtype.val_injective Subtype.val_injective
  have hcomp_pos_of_edge : ∀ (x : Assignment n) (i : Fin n),
      f x ≠ f (flipBit x i) →
      let q := Quotient.mk s x
      0 < matOpNorm (Acomp q) ∧ ∀ y : { y : Assignment n // Quotient.mk s y = q },
        0 < compV q y := by
    intro x i hne q
    have hreach : SensReach f x (flipBit x i) :=
      Relation.ReflTransGen.single ⟨hammingDist_flipBit x i, hne⟩
    have hq_flip : Quotient.mk s (flipBit x i) = q := (Quotient.sound hreach).symm
    let a : { y : Assignment n // Quotient.mk s y = q } := ⟨x, rfl⟩
    let b : { y : Assignment n // Quotient.mk s y = q } := ⟨flipBit x i, hq_flip⟩
    have hlam_ge1 : 1 ≤ matOpNorm (Acomp q) := by
      let u1 : { y : Assignment n // Quotient.mk s y = q } → ℝ := Pi.single a 1
      let u2 : { y : Assignment n // Quotient.mk s y = q } → ℝ := Pi.single b 1
      have hu1 : vecNormSq u1 = 1 := by simp [vecNormSq, u1, Pi.single_apply]
      have hu2 : vecNormSq u2 = 1 := by simp [vecNormSq, u2, Pi.single_apply]
      have hdot : u1 ⬝ᵥ (Acomp q *ᵥ u2) = 1 := by
        simp only [u1, u2, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp [Acomp, a, b, sensMatrix, hammingDist_flipBit, hne]
      rw [← hdot]
      exact dotProduct_mulVec_le_matOpNorm (Acomp q) hu1 hu2
    have hlam_pos : 0 < matOpNorm (Acomp q) := lt_of_lt_of_le zero_lt_one hlam_ge1
    refine ⟨hlam_pos, fun y => ?_⟩
    have hex_pos : ∃ z : { y : Assignment n // Quotient.mk s y = q }, 0 < compV q z := by
      by_contra hno
      push Not at hno
      have hv0 : compV q = 0 := funext fun z => le_antisymm (hno z) (hV_nn q z)
      have h0 : vecNormSq (compV q) = 0 := vecNormSq_eq_zero_iff.mpr hv0
      linarith [hV_norm q]
    obtain ⟨z₀, hz₀⟩ := hex_pos
    have hstep_pos : ∀ {u v : { y : Assignment n // Quotient.mk s y = q }},
        0 < compV q u → (hammingDist u.1 v.1 = 1 ∧ f u.1 ≠ f v.1) → 0 < compV q v := by
      intro u v hu hedge
      have hev := congrFun (hV_eig q) v
      have hge : Acomp q v u * compV q u ≤ (Acomp q *ᵥ compV q) v := by
        exact Finset.single_le_sum
          (fun t _ => mul_nonneg (sensMatrix_nonneg f v.1 t.1) (hV_nn q t))
          (Finset.mem_univ u)
      have hA1 : Acomp q v u = 1 := by
        simp [Acomp, sensMatrix, hammingDist_comm v.1 u.1, hedge.1, hedge.2.symm]
      rw [hA1, one_mul] at hge
      have hmul : matOpNorm (Acomp q) * compV q v = (Acomp q *ᵥ compV q) v := by
        simpa [Acomp] using hev.symm
      nlinarith
    have hreach_zy : SensReach f z₀.1 y.1 := Quotient.exact (z₀.2.trans y.2.symm)
    suffices hwalk : ∀ (w : Assignment n), SensReach f z₀.1 w →
        ∀ (hw : Quotient.mk s w = q), 0 < compV q ⟨w, hw⟩ from hwalk y.1 hreach_zy y.2
    intro w hzw
    induction hzw with
    | refl =>
        intro hw
        exact hz₀
    | tail hprev hedge ih =>
        intro hw
        rename_i u v
        have hsr : SensReach f u v := Relation.ReflTransGen.single hedge
        have hu_q : Quotient.mk s u = q := (Quotient.sound hsr).trans hw
        exact hstep_pos (ih hu_q) hedge
  let w : Assignment n → Fin n → ℝ := fun x i =>
    if h : f x ≠ f (flipBit x i) then
      let q := Quotient.mk s x
      have hqf : Quotient.mk s (flipBit x i) = q :=
        (Quotient.sound (Relation.ReflTransGen.single ⟨hammingDist_flipBit x i, h⟩)).symm
      compV q ⟨flipBit x i, hqf⟩ / compV q ⟨x, rfl⟩
    else 0
  have hw_feas : IsFeasibleMM1 f w := by
    refine ⟨fun x i => ?_, fun x i hne => ?_⟩
    · dsimp only [w]
      split_ifs
      · exact div_nonneg (hV_nn _ _) (hV_nn _ _)
      · exact le_rfl
    · have hne' : f (flipBit x i) ≠ f x := hne.symm
      let q := Quotient.mk s x
      have hqf : Quotient.mk s (flipBit x i) = q :=
        (Quotient.sound (Relation.ReflTransGen.single ⟨hammingDist_flipBit x i, hne⟩)).symm
      have hx_pos : 0 < compV q ⟨x, rfl⟩ := (hcomp_pos_of_edge x i hne).2 ⟨x, rfl⟩
      have hfx_pos : 0 < compV q ⟨flipBit x i, hqf⟩ := (hcomp_pos_of_edge x i hne).2 ⟨flipBit x i, hqf⟩
      have hw1 : w x i = compV q ⟨flipBit x i, hqf⟩ / compV q ⟨x, rfl⟩ := by
        dsimp only [w]
        rw [dite_eq_left hne]
      have hw2 : w (flipBit x i) i = compV q ⟨x, rfl⟩ / compV q ⟨flipBit x i, hqf⟩ := by
        have hcast : ∀ (q₁ q₂ : Q) (hq : q₁ = q₂)
            (a₁ : { y : Assignment n // Quotient.mk s y = q₁ })
            (a₂ : { y : Assignment n // Quotient.mk s y = q₂ }) (ha : a₁.1 = a₂.1),
            compV q₁ a₁ = compV q₂ a₂ := by
          intro q₁ q₂ hq a₁ a₂ ha
          subst hq
          exact congrArg (compV q₁) (Subtype.ext ha)
        dsimp only [w]
        have hne_flip : f (flipBit x i) ≠ f (flipBit (flipBit x i) i) := by
          rwa [flipBit_flipBit]
        rw [dite_eq_left hne_flip]
        congr 1
        · exact hcast _ q hqf ⟨flipBit (flipBit x i) i, _⟩ ⟨x, rfl⟩ (flipBit_flipBit x i)
        · exact hcast _ q hqf ⟨flipBit x i, rfl⟩ ⟨flipBit x i, hqf⟩ rfl
      rw [hw1, hw2]
      have hprod : compV q ⟨flipBit x i, hqf⟩ / compV q ⟨x, rfl⟩ *
          (compV q ⟨x, rfl⟩ / compV q ⟨flipBit x i, hqf⟩) = 1 := by
        field_simp [hx_pos.ne', hfx_pos.ne']
      linarith
  have hw_obj : mm1Obj w ≤ spectralSens f := by
    refine csSup_le ⟨∑ i : Fin n, w (fun _ => false) i, fun _ => false, rfl⟩ ?_
    rintro r ⟨x, rfl⟩
    by_cases hex : ∃ i : Fin n, f x ≠ f (flipBit x i)
    · obtain ⟨i₀, hi₀⟩ := hex
      let q := Quotient.mk s x
      have hx_pos : 0 < compV q ⟨x, rfl⟩ := (hcomp_pos_of_edge x i₀ hi₀).2 ⟨x, rfl⟩
      have hsum : ∑ i : Fin n, w x i = (Acomp q *ᵥ compV q) ⟨x, rfl⟩ / compV q ⟨x, rfl⟩ := by
        rw [eq_div_iff hx_pos.ne', Finset.sum_mul]
        have hmulVec : (Acomp q *ᵥ compV q) ⟨x, rfl⟩ =
            ∑ i : Fin n, if h : f x ≠ f (flipBit x i) then
              compV q ⟨flipBit x i,
                (Quotient.sound (Relation.ReflTransGen.single
                  ⟨hammingDist_flipBit x i, h⟩)).symm⟩
            else 0 := by
          simp only [Matrix.mulVec, dotProduct, Acomp, Matrix.submatrix_apply]
          have hsub_sum : ∑ y : { y : Assignment n // Quotient.mk s y = q },
                sensMatrix f x y.1 * compV q y =
              ∑ y : Assignment n,
                if h : Quotient.mk s y = q then sensMatrix f x y * compV q ⟨y, h⟩ else 0 := by
            symm
            rw [sum_ext_zero
              (Subtype.val : { y : Assignment n // Quotient.mk s y = q } → Assignment n)
              Subtype.val_injective
              (fun y => if h : Quotient.mk s y = q then sensMatrix f x y * compV q ⟨y, h⟩ else 0)
              (fun y hno => by
                have hneq : Quotient.mk s y ≠ q := fun hq => hno ⟨⟨y, hq⟩, rfl⟩
                simp [hneq])]
            refine Finset.sum_congr rfl fun y _ => by simp [y.2]
          rw [hsub_sum]
          have hzero : ∀ y : Assignment n, (¬ ∃ i : Fin n, flipBit x i = y) →
              (if h : Quotient.mk s y = q then sensMatrix f x y * compV q ⟨y, h⟩ else 0) = 0 := by
            intro y hno
            have hnd : hammingDist x y ≠ 1 := by
              intro h1
              obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp h1
              exact hno ⟨i, rfl⟩
            split_ifs <;> simp [sensMatrix, hnd]
          rw [sum_ext_zero (fun i : Fin n => flipBit x i) (fun _ _ h => flipBit_injective_coord x h)
            _ hzero]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hne : f x ≠ f (flipBit x i)
          · have hqf : Quotient.mk s (flipBit x i) = q :=
              (Quotient.sound (Relation.ReflTransGen.single
                ⟨hammingDist_flipBit x i, hne⟩)).symm
            simp [hne, hqf, sensMatrix, hammingDist_flipBit]
          · split_ifs <;> simp [sensMatrix, hne]
        rw [hmulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hne : f x ≠ f (flipBit x i)
        · dsimp only [w]
          rw [dite_eq_left hne, dite_eq_left hne]
          exact div_mul_cancel₀ _ hx_pos.ne'
        · dsimp only [w]
          rw [dite_eq_right hne, dite_eq_right hne, zero_mul]
      have heig : (Acomp q *ᵥ compV q) ⟨x, rfl⟩ = matOpNorm (Acomp q) * compV q ⟨x, rfl⟩ := by
        simpa [Acomp] using congrFun (hV_eig q) ⟨x, rfl⟩
      rw [hsum, heig, mul_div_cancel_right₀ _ hx_pos.ne']
      exact hlam_le q
    · push Not at hex
      have h0 : ∑ i : Fin n, w x i = 0 := Finset.sum_eq_zero fun i _ => by simp [w, hex i]
      rw [h0]
      exact spectralSens_nonneg f
  have hmm1_bdd : BddBelow { r : ℝ | ∃ w, IsFeasibleMM1 f w ∧ r = mm1Obj w } :=
    ⟨0, fun _ ⟨w', hw', hr⟩ => hr ▸ by
      have hbdd : BddAbove { r : ℝ | ∃ z : Assignment n, r = ∑ i : Fin n, w' z i } :=
        ⟨∑ z : Assignment n, ∑ i : Fin n, w' z i, fun _ ⟨z, hz⟩ =>
          hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hw'.1 u i)
            (Finset.mem_univ z)⟩
      exact (Finset.sum_nonneg fun i _ => hw'.1 (fun _ => false) i).trans
        (le_csSup hbdd ⟨fun _ => false, rfl⟩)⟩
  exact (csInf_le hmm1_bdd ⟨w, hw_feas, rfl⟩).trans hw_obj

/-- **Slater Strict Feasibility Witness for `GSA₁(f)`:** taking `Δ = (1 / 2^n) • 1` and
`Z = ε • A_f` for `0 < ε < 1 / 2^n` is strictly feasible for the primal SDP (`ABKRT` p. 28). -/
theorem gsa1_slater_strictly_feasible {n : ℕ} (f : Assignment n → Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / (2 ^ n : ℝ)) :
    let Δ : Matrix (Assignment n) (Assignment n) ℝ := (1 / (2 ^ n : ℝ)) • 1
    let Z : Matrix (Assignment n) (Assignment n) ℝ := ε • sensMatrix f
    IsFeasibleGSA1 n Z Δ ∧ ∀ i : Fin n, (Δ - hadamardProd Z (diffMatrix i)).PosDef := by
  intro Δ Z
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have htr : Matrix.trace Δ = 1 := by
    simp only [Matrix.trace, Matrix.diag, Δ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel h2n_pos.ne'
  have hpd : ∀ i : Fin n, (Δ - hadamardProd Z (diffMatrix i)).PosDef := by
    intro i
    have hH : (Δ - hadamardProd Z (diffMatrix i)).IsHermitian := by
      ext x y
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Δ, Matrix.smul_apply,
        Matrix.one_apply, hadamardProd, Z, diffMatrix, smul_eq_mul]
      have hsy : sensMatrix f y x = sensMatrix f x y := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (sensMatrix_symm f) x) y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hxy, hyx, ↓reduceIte, hsy, ne_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun u hu => ?_
    have hZsupp : ∀ x y, hammingDist x y ≠ 1 → Z x y = 0 := fun x y hd => by
      simp [Z, sensMatrix, hd]
    have hnorm_pos : 0 < vecNormSq u :=
      lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hu))
    have hΔu : u ⬝ᵥ (Δ *ᵥ u) = (1 / (2 ^ n : ℝ)) * vecNormSq u := by
      simp only [Δ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        vecNormSq_eq_dotProduct]
    have hZu_le : u ⬝ᵥ (hadamardProd Z (diffMatrix i) *ᵥ u) ≤ ε * vecNormSq u := by
      have hnorm_le : matOpNorm (hadamardProd Z (diffMatrix i)) ≤ ε := by
        refine hadamard_diffMatrix_norm_le hZsupp i hε0.le fun x => ?_
        simp only [Z, Matrix.smul_apply, smul_eq_mul]
        unfold sensMatrix
        split_ifs
        · rw [mul_one, abs_of_pos hε0]
        · simp [hε0.le]
      calc u ⬝ᵥ (hadamardProd Z (diffMatrix i) *ᵥ u)
          ≤ |u ⬝ᵥ (hadamardProd Z (diffMatrix i) *ᵥ u)| := le_abs_self _
        _ ≤ matOpNorm (hadamardProd Z (diffMatrix i)) * vecNorm u * vecNorm u :=
            abs_dotProduct_mulVec_le _ u u
        _ = matOpNorm (hadamardProd Z (diffMatrix i)) * vecNormSq u := by
            rw [mul_assoc, ← sq, vecNorm_sq]
        _ ≤ ε * vecNormSq u := mul_le_mul_of_nonneg_right hnorm_le (vecNormSq_nonneg u)
    rw [Matrix.sub_mulVec, dotProduct_sub]
    change 0 < u ⬝ᵥ (Δ *ᵥ u) - u ⬝ᵥ (hadamardProd Z (diffMatrix i) *ᵥ u)
    rw [hΔu]
    nlinarith
  refine ⟨⟨fun x y hxy => by simp [Δ, hxy], htr,
    fun i => (hpd i).posSemidef,
    fun x y => mul_nonneg hε0.le (sensMatrix_nonneg f x y)⟩, hpd⟩

/-- **ABKRT '21 Theorem 28 (`abkrt21_thm28_spectral_adv1_equiv`):**
For every total Boolean function `f : Assignment n → Bool`, spectral sensitivity equals
Koutsoupias complexity and all five single-bit adversary formulations (positive spectral,
negative spectral, strong weighted, minimax, and primal/dual SDP):
`λ(f) = K(f) = Adv₁(f) = Adv₁^±(f) = SA₁(f) = SWA₁(f) = MM₁(f) = GSA₁(f) = GSA₁Dual(f)`. -/
theorem abkrt21_thm28_spectral_adv1_equiv {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f = koutsoupias f ∧
    spectralSens f = adv1 f ∧
    spectralSens f = adv1PM f ∧
    spectralSens f = sa1 f ∧
    spectralSens f = swa1 f ∧
    spectralSens f = mm1 f ∧
    spectralSens f = gsa1 f ∧
    spectralSens f = gsa1Dual f := by
  have hK := koutsoupias_eq_spectralSens f
  obtain ⟨hA, hAPM⟩ := adv1_and_adv1PM_eq_spectralSens f
  have hSWA := swa1_eq_spectralSens f
  obtain ⟨h1, h2, h3⟩ := spectralSens_le_gsa1_le_gsa1Dual_eq_mm1 f
  have h4 := mm1_le_spectralSens f
  have hGSA : gsa1 f = spectralSens f := le_antisymm (h2.trans (h3 ▸ h4)) h1
  have hDual : gsa1Dual f = spectralSens f := le_antisymm (h3 ▸ h4) (h1.trans h2)
  have hMM : mm1 f = spectralSens f := h3.symm.trans hDual
  exact ⟨hK.symm, hA.symm, hAPM.symm, hA.symm, hSWA.symm, hMM.symm, hGSA.symm, hDual.symm⟩

end Theorem28

/-! ## Section 4: Exact Composition (`Theorem 29`) & One-Sided Sensitivity (`Lemma 32`) -/

section CompositionAndOneSided

/-- Flipping coordinate `finProdFinEquiv (i, j)` in a block-encoded input updates only block `i`
at coordinate `j`. -/
theorem blockEquiv_symm_flipBit {m n : ℕ} (x : Assignment (m * n)) (i : Fin m) (j : Fin n)
    (i' : Fin m) :
    (blockEquiv m n).symm (flipBit x (finProdFinEquiv (i, j))) i' =
      if i' = i then flipBit ((blockEquiv m n).symm x i) j else (blockEquiv m n).symm x i' := by
  funext j'
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte]
    change flipBit x (finProdFinEquiv (i', j)) (finProdFinEquiv (i', j')) =
      flipBit (fun t => x (finProdFinEquiv (i', t))) j j'
    by_cases hj : j' = j
    · subst hj; simp [flipBit]
    · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i', j) :=
        fun h => hj (by simpa using congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [flipBit, hne, hj]
  · simp only [hi, ↓reduceIte]
    change flipBit x (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) =
      x (finProdFinEquiv (i', j'))
    have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) :=
      fun h => hi (by simpa using congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [flipBit, hne]

/-- Evaluating `compBlock f g` after flipping coordinate `finProdFinEquiv (i, j)` changes the
value iff block `i` is sensitive for `f` at `g ∘ X` and bit `j` is sensitive for `g` at `X i`. -/
theorem compBlock_flipBit_ne_iff {m n : ℕ} (f : Assignment m → Bool) (g : Assignment n → Bool)
    (x : Assignment (m * n)) (i : Fin m) (j : Fin n) :
    compBlock f g x ≠ compBlock f g (flipBit x (finProdFinEquiv (i, j))) ↔
      f (fun i' => g ((blockEquiv m n).symm x i')) ≠
        f (flipBit (fun i' => g ((blockEquiv m n).symm x i')) i) ∧
      g ((blockEquiv m n).symm x i) ≠ g (flipBit ((blockEquiv m n).symm x i) j) := by
  let X := (blockEquiv m n).symm x
  let z : Assignment m := fun i' => g (X i')
  have hvec : (fun i' => g ((blockEquiv m n).symm (flipBit x (finProdFinEquiv (i, j))) i')) =
      if g (X i) ≠ g (flipBit (X i) j) then flipBit z i else z := by
    by_cases hg : g (X i) ≠ g (flipBit (X i) j)
    · rw [ite_eq_left hg]
      funext i'
      rw [blockEquiv_symm_flipBit]
      by_cases hi : i' = i
      · subst hi
        simp only [↓reduceIte, flipBit_self, z]
        change g (flipBit (X i') j) = !g (X i')
        cases ha : g (X i') <;> cases hb : g (flipBit (X i') j) <;> simp_all
      · simp [hi, flipBit_ne_coord _ hi, z, X]
    · rw [ite_eq_right hg]
      push Not at hg
      funext i'
      rw [blockEquiv_symm_flipBit]
      by_cases hi : i' = i
      · subst hi
        simp only [↓reduceIte, z]
        exact hg.symm
      · simp [hi, z, X]
  change f z ≠ f (fun i' => g ((blockEquiv m n).symm (flipBit x (finProdFinEquiv (i, j))) i')) ↔
    f z ≠ f (flipBit z i) ∧ g (X i) ≠ g (flipBit (X i) j)
  rw [hvec]
  by_cases hg : g (X i) ≠ g (flipBit (X i) j)
  · simp [hg]
  · simp [hg]

/-- **Upper Bound for `Theorem 29` (`λ(f ◦ g) ≤ λ(f) * λ(g)`):** proved directly via the
multiplicative `MM₁` product weight scheme `w(x, (i, j)) = w_f(g(x), i) · w_g(x^{(i)}, j)`. -/
theorem spectralSens_compBlock_le {m n : ℕ} (f : Assignment m → Bool) (g : Assignment n → Bool) :
    spectralSens (compBlock f g) ≤ spectralSens f * spectralSens g := by
  have hMM_fg : spectralSens (compBlock f g) = mm1 (compBlock f g) :=
    (abkrt21_thm28_spectral_adv1_equiv (compBlock f g)).2.2.2.2.2.1
  have hMM_f : spectralSens f = mm1 f := (abkrt21_thm28_spectral_adv1_equiv f).2.2.2.2.2.1
  have hMM_g : spectralSens g = mm1 g := (abkrt21_thm28_spectral_adv1_equiv g).2.2.2.2.2.1
  rw [hMM_fg, hMM_f, hMM_g]
  have hmm1_nonneg : ∀ {k : ℕ} (h : Assignment k → Bool) (w : Assignment k → Fin k → ℝ),
      IsFeasibleMM1 h w → 0 ≤ mm1Obj w := fun {k} _ w hw => by
    have hbdd : BddAbove { r : ℝ | ∃ z : Assignment k, r = ∑ i : Fin k, w z i } :=
      ⟨∑ z : Assignment k, ∑ i : Fin k, w z i, fun _ ⟨z, hz⟩ =>
        hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hw.1 u i)
          (Finset.mem_univ z)⟩
    exact (Finset.sum_nonneg fun i _ => hw.1 (fun _ => false) i).trans
      (le_csSup hbdd ⟨fun _ => false, rfl⟩)
  have hprod : ∀ wf wg, IsFeasibleMM1 f wf → IsFeasibleMM1 g wg →
      mm1 (compBlock f g) ≤ mm1Obj wf * mm1Obj wg := by
    intro wf wg hwf hwg
    let w : Assignment (m * n) → Fin (m * n) → ℝ := fun x k =>
      let p := finProdFinEquiv.symm k
      let X := (blockEquiv m n).symm x
      wf (fun i => g (X i)) p.1 * wg (X p.1) p.2
    have hw_feas : IsFeasibleMM1 (compBlock f g) w := by
      refine ⟨fun x k => mul_nonneg (hwf.1 _ _) (hwg.1 _ _), fun x k hne => ?_⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨hf_sens, hg_sens⟩ := (compBlock_flipBit_ne_iff f g x i j).mp hne
      let X := (blockEquiv m n).symm x
      let z : Assignment m := fun i' => g (X i')
      have hw1 : w x (finProdFinEquiv (i, j)) = wf z i * wg (X i) j := by
        simp only [w, Equiv.symm_apply_apply, X, z]
      have hX_flip : (blockEquiv m n).symm (flipBit x (finProdFinEquiv (i, j))) i =
          flipBit (X i) j := by
        rw [blockEquiv_symm_flipBit]; simp [X]
      have hz_flip : (fun i' => g ((blockEquiv m n).symm (flipBit x (finProdFinEquiv (i, j))) i')) =
          flipBit z i := by
        funext i'
        rw [blockEquiv_symm_flipBit]
        by_cases hi : i' = i
        · subst hi
          simp only [↓reduceIte, flipBit_self, z]
          change g (flipBit (X i') j) = !g (X i')
          have hg' : g (X i') ≠ g (flipBit (X i') j) := hg_sens
          cases ha : g (X i') <;> cases hb : g (flipBit (X i') j) <;> simp_all
        · simp [hi, flipBit_ne_coord _ hi, z, X]
      have hw2 : w (flipBit x (finProdFinEquiv (i, j))) (finProdFinEquiv (i, j)) =
          wf (flipBit z i) i * wg (flipBit (X i) j) j := by
        simp only [w, Equiv.symm_apply_apply, hz_flip, hX_flip]
      rw [hw1, hw2]
      have hf1 : 1 ≤ wf z i * wf (flipBit z i) i := hwf.2 z i hf_sens
      have hg1 : 1 ≤ wg (X i) j * wg (flipBit (X i) j) j := hwg.2 (X i) j hg_sens
      nlinarith [hwf.1 z i, hwf.1 (flipBit z i) i, hwg.1 (X i) j, hwg.1 (flipBit (X i) j) j]
    have hw_obj : mm1Obj w ≤ mm1Obj wf * mm1Obj wg := by
      have hbdd_f : BddAbove { r : ℝ | ∃ z : Assignment m, r = ∑ i : Fin m, wf z i } :=
        ⟨∑ z : Assignment m, ∑ i : Fin m, wf z i, fun _ ⟨z, hz⟩ =>
          hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hwf.1 u i)
            (Finset.mem_univ z)⟩
      have hbdd_g : BddAbove { r : ℝ | ∃ y : Assignment n, r = ∑ j : Fin n, wg y j } :=
        ⟨∑ y : Assignment n, ∑ j : Fin n, wg y j, fun _ ⟨y, hy⟩ =>
          hy ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun j _ => hwg.1 u j)
            (Finset.mem_univ y)⟩
      refine csSup_le ⟨∑ k, w (fun _ => false) k, fun _ => false, rfl⟩ ?_
      rintro r ⟨x, rfl⟩
      let X := (blockEquiv m n).symm x
      have hsum : ∑ k : Fin (m * n), w x k =
          ∑ i : Fin m, wf (fun i' => g (X i')) i * ∑ j : Fin n, wg (X i) j := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [w, Equiv.symm_apply_apply, X]
      rw [hsum]
      calc ∑ i : Fin m, wf (fun i' => g (X i')) i * ∑ j : Fin n, wg (X i) j
          ≤ ∑ i : Fin m, wf (fun i' => g (X i')) i * mm1Obj wg :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (le_csSup hbdd_g ⟨X i, rfl⟩) (hwf.1 _ i)
        _ = (∑ i : Fin m, wf (fun i' => g (X i')) i) * mm1Obj wg := (Finset.sum_mul _ _ _).symm
        _ ≤ mm1Obj wf * mm1Obj wg :=
              mul_le_mul_of_nonneg_right (le_csSup hbdd_f ⟨_, rfl⟩) (hmm1_nonneg g wg hwg)
    have hmm1_bdd : BddBelow { r : ℝ | ∃ w', IsFeasibleMM1 (compBlock f g) w' ∧ r = mm1Obj w' } :=
      ⟨0, fun _ ⟨w', hw', hr⟩ => hr ▸ hmm1_nonneg (compBlock f g) w' hw'⟩
    exact (csInf_le hmm1_bdd ⟨w, hw_feas, rfl⟩).trans hw_obj
  have hstep1 : ∀ wf, IsFeasibleMM1 f wf → mm1 (compBlock f g) ≤ mm1Obj wf * mm1 g := by
    intro wf hwf
    by_cases h0 : mm1Obj wf = 0
    · have hge := hprod wf (fun _ _ => 1) hwf ⟨fun _ _ => zero_le_one, fun _ _ _ => by norm_num⟩
      rw [h0, zero_mul] at hge ⊢
      exact hge
    · have hpos : 0 < mm1Obj wf := lt_of_le_of_ne (hmm1_nonneg f wf hwf) (Ne.symm h0)
      rw [← div_le_iff₀' hpos]
      refine le_csInf ⟨mm1Obj (fun _ _ => 1), fun _ _ => 1,
        ⟨fun _ _ => zero_le_one, fun _ _ _ => by norm_num⟩, rfl⟩ ?_
      rintro r ⟨wg, hwg, rfl⟩
      rw [div_le_iff₀' hpos]
      exact hprod wf wg hwf hwg
  by_cases hg0 : mm1 g = 0
  · have hge := hstep1 (fun _ _ => 1) ⟨fun _ _ => zero_le_one, fun _ _ _ => by norm_num⟩
    rw [hg0, mul_zero] at hge ⊢
    exact hge
  · have hgpos : 0 < mm1 g := lt_of_le_of_ne (hMM_g ▸ spectralSens_nonneg g) (Ne.symm hg0)
    rw [← div_le_iff₀ hgpos]
    refine le_csInf ⟨mm1Obj (fun _ _ => 1), fun _ _ => 1,
      ⟨fun _ _ => zero_le_one, fun _ _ _ => by norm_num⟩, rfl⟩ ?_
    rintro r ⟨wf, hwf, rfl⟩
    rw [div_le_iff₀ hgpos]
    exact hstep1 wf hwf

/-- **Lower Bound for `Theorem 29` (`λ(f) * λ(g) ≤ λ(f ◦ g)`):** proved via the normalized
tensor lift `α[x] = 2^{m/2} v[g(x)] ∏_i u[x^{(i)}]` of the bipartite principal eigenvectors
(ABKRT Eq. 58–61). -/
theorem spectralSens_mul_le_compBlock {m n : ℕ} (f : Assignment m → Bool)
    (g : Assignment n → Bool) :
    spectralSens f * spectralSens g ≤ spectralSens (compBlock f g) := by
  by_cases hpf : 0 < spectralSens f
  · by_cases hpg : 0 < spectralSens g
    · obtain ⟨v, -, hv_norm, hv_eig, -, -, -, -, -, -⟩ :=
        spectralSens_bipartite_eigenvector hpf
      obtain ⟨u, -, -, -, -, -, hu0_half, hu1_half, hgu01, hgu10⟩ :=
        spectralSens_bipartite_eigenvector hpg
      have hu_part : ∀ b : Bool, 2 * ∑ y : Assignment n, (if g y = b then u y ^ 2 else 0) = 1 := by
        intro b
        cases b
        · have h := hu0_half
          unfold vecNormSq at h
          have heq : ∑ y : Assignment n, (if g y = false then u y ^ 2 else 0) =
              ∑ y : Assignment n, (if g y = false then u y else 0) ^ 2 :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          rw [heq, h]; norm_num
        · have h := hu1_half
          unfold vecNormSq at h
          have heq : ∑ y : Assignment n, (if g y = true then u y ^ 2 else 0) =
              ∑ y : Assignment n, (if g y = true then u y else 0) ^ 2 :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          rw [heq, h]; norm_num
      have hu_edge : ∀ b : Bool,
          2 * ∑ y : Assignment n,
            (if g y = b then
              ∑ j : Fin n, if g y ≠ g (flipBit y j) then u y * u (flipBit y j) else 0
            else 0) = spectralSens g := by
        intro b
        cases b
        · have h := hgu01
          have heq : ∑ y : Assignment n,
              (if g y = false then
                ∑ j : Fin n, if g y ≠ g (flipBit y j) then u y * u (flipBit y j) else 0
              else 0) =
              (fun y => if g y = false then u y else 0) ⬝ᵥ
                (sensMatrix g *ᵥ fun y => if g y = true then u y else 0) := by
            simp only [dotProduct, sensMatrix_mulVec_apply]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hgy : g y = false
            · simp only [hgy, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              cases g (flipBit y j) <;> simp
            · simp [hgy]
          rw [heq, h]; ring
        · have h := hgu10
          have heq : ∑ y : Assignment n,
              (if g y = true then
                ∑ j : Fin n, if g y ≠ g (flipBit y j) then u y * u (flipBit y j) else 0
              else 0) =
              (fun y => if g y = true then u y else 0) ⬝ᵥ
                (sensMatrix g *ᵥ fun y => if g y = false then u y else 0) := by
            simp only [dotProduct, sensMatrix_mulVec_apply]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hgy : g y = true
            · simp only [hgy, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              cases g (flipBit y j) <;> simp
            · simp [hgy]
          rw [heq, h]; ring
      let α : Assignment (m * n) → ℝ := fun x =>
        let X := (blockEquiv m n).symm x
        Real.sqrt (2 ^ m) * v (fun i => g (X i)) * ∏ i : Fin m, u (X i)
      have hα_norm : vecNormSq α = 1 := by
        unfold vecNormSq
        rw [← Equiv.sum_comp (blockEquiv m n)]
        have hstep : ∑ X : Fin m → Assignment n, α (blockEquiv m n X) ^ 2 =
            ∑ z : Assignment m, v z ^ 2 *
              ∑ X : Fin m → Assignment n,
                ∏ i : Fin m, if g (X i) = z i then 2 * u (X i) ^ 2 else 0 := by
          have hsq2 : Real.sqrt (2 ^ m) ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt (by positivity)
          have hterm : ∀ X : Fin m → Assignment n,
              α (blockEquiv m n X) ^ 2 =
              ∑ z : Assignment m, v z ^ 2 *
                ∏ i : Fin m, if g (X i) = z i then 2 * u (X i) ^ 2 else 0 := by
            intro X
            rw [Finset.sum_eq_single (fun i => g (X i))]
            · simp only [α, Equiv.symm_apply_apply, ↓reduceIte, mul_pow, hsq2,
                Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_pow]
              ring
            · intro z _ hne
              have hex : ∃ i : Fin m, g (X i) ≠ z i := by
                by_contra hall
                push Not at hall
                exact hne (funext fun i => (hall i).symm)
              obtain ⟨i₀, hi₀⟩ := hex
              have hprod0 : (∏ i : Fin m, if g (X i) = z i then 2 * u (X i) ^ 2 else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
              rw [hprod0, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        rw [hstep]
        have hinner : ∀ z : Assignment m,
            ∑ X : Fin m → Assignment n,
              ∏ i : Fin m, (if g (X i) = z i then 2 * u (X i) ^ 2 else 0) = 1 := fun z => by
          rw [← Fintype.prod_sum (fun (i : Fin m) (y : Assignment n) =>
            if g y = z i then 2 * u y ^ 2 else 0)]
          refine Finset.prod_eq_one fun i _ => ?_
          have h2 : ∑ y : Assignment n, (if g y = z i then 2 * u y ^ 2 else 0) =
              2 * ∑ y : Assignment n, (if g y = z i then u y ^ 2 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          rw [h2, hu_part (z i)]
        simp_rw [hinner, mul_one]
        exact hv_norm
      have hα_dot : α ⬝ᵥ (sensMatrix (compBlock f g) *ᵥ α) = spectralSens f * spectralSens g := by
        simp only [dotProduct, sensMatrix_mulVec_apply]
        rw [← Equiv.sum_comp (blockEquiv m n)]
        have hsq2 : Real.sqrt (2 ^ m) * Real.sqrt (2 ^ m) = (2 : ℝ) ^ m :=
          Real.mul_self_sqrt (by positivity)
        have hterm : ∀ X : Fin m → Assignment n,
            α (blockEquiv m n X) *
              (∑ k : Fin (m * n),
                if compBlock f g (blockEquiv m n X) ≠
                    compBlock f g (flipBit (blockEquiv m n X) k) then
                  α (flipBit (blockEquiv m n X) k) else 0) =
            ∑ z : Assignment m, ∑ i : Fin m,
              (if f z ≠ f (flipBit z i) then v z * v (flipBit z i) else 0) *
              ((∏ k ∈ Finset.univ.erase i, if g (X k) = z k then 2 * u (X k) ^ 2 else 0) *
                (if g (X i) = z i then
                  2 * ∑ j : Fin n,
                    if g (X i) ≠ g (flipBit (X i) j) then u (X i) * u (flipBit (X i) j) else 0
                else 0)) := by
          intro X
          rw [Finset.sum_eq_single (fun i => g (X i))]
          · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            have h2m : (2 : ℝ) ^ m = 2 * ∏ _k ∈ Finset.univ.erase i, (2 : ℝ) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
              have hm1 : 1 ≤ m := Fin.pos i
              rw [← pow_succ']
              congr 1; omega
            have hprod_rest : ∏ k ∈ Finset.univ.erase i,
                  (if g (X k) = g (X k) then 2 * u (X k) ^ 2 else 0) =
                (∏ _k ∈ Finset.univ.erase i, (2 : ℝ)) *
                  (∏ k ∈ Finset.univ.erase i, u (X k)) ^ 2 := by
              simp only [↓reduceIte, Finset.prod_mul_distrib, Finset.prod_pow]
            by_cases hfi : f (fun i' => g (X i')) ≠ f (flipBit (fun i' => g (X i')) i)
            · rw [ite_eq_left hfi, ite_eq_left rfl, hprod_rest, Finset.mul_sum, Finset.mul_sum,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hiff := compBlock_flipBit_ne_iff f g (blockEquiv m n X) i j
              simp only [Equiv.symm_apply_apply] at hiff
              by_cases hgj : g (X i) ≠ g (flipBit (X i) j)
              · have hfg_ne : compBlock f g (blockEquiv m n X) ≠
                    compBlock f g (flipBit (blockEquiv m n X) (finProdFinEquiv (i, j))) :=
                  hiff.mpr ⟨hfi, hgj⟩
                rw [ite_eq_left hfg_ne, ite_eq_left hgj]
                have hz_flip : (fun i' => g ((blockEquiv m n).symm
                    (flipBit (blockEquiv m n X) (finProdFinEquiv (i, j))) i')) =
                    flipBit (fun i' => g (X i')) i := by
                  funext i'
                  rw [blockEquiv_symm_flipBit]
                  simp only [Equiv.symm_apply_apply]
                  by_cases hi : i' = i
                  · subst hi
                    simp only [↓reduceIte, flipBit_self]
                    cases ha : g (X i') <;> cases hb : g (flipBit (X i') j) <;> simp_all
                  · simp [hi, flipBit_ne_coord _ hi]
                have hprod_flip : ∏ k : Fin m,
                    u ((blockEquiv m n).symm
                      (flipBit (blockEquiv m n X) (finProdFinEquiv (i, j))) k) =
                    u (flipBit (X i) j) * ∏ k ∈ Finset.univ.erase i, u (X k) := by
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
                  congr 1
                  · rw [blockEquiv_symm_flipBit]; simp
                  · refine Finset.prod_congr rfl fun k hk => ?_
                    rw [blockEquiv_symm_flipBit]
                    simp [(Finset.mem_erase.mp hk).1]
                have hprod_self : ∏ k : Fin m, u (X k) =
                    u (X i) * ∏ k ∈ Finset.univ.erase i, u (X k) :=
                  (Finset.mul_prod_erase Finset.univ (fun k => u (X k)) (Finset.mem_univ i)).symm
                simp only [α, Equiv.symm_apply_apply, hz_flip, hprod_flip, hprod_self]
                calc Real.sqrt (2 ^ m) * v (fun i' => g (X i')) *
                      (u (X i) * ∏ k ∈ Finset.univ.erase i, u (X k)) *
                      (Real.sqrt (2 ^ m) * v (flipBit (fun i' => g (X i')) i) *
                        (u (flipBit (X i) j) * ∏ k ∈ Finset.univ.erase i, u (X k)))
                    = (Real.sqrt (2 ^ m) * Real.sqrt (2 ^ m)) *
                        (v (fun i' => g (X i')) * v (flipBit (fun i' => g (X i')) i)) *
                        (∏ k ∈ Finset.univ.erase i, u (X k)) ^ 2 *
                        (u (X i) * u (flipBit (X i) j)) := by ring
                  _ = v (fun i' => g (X i')) * v (flipBit (fun i' => g (X i')) i) *
                        ((∏ _k ∈ Finset.univ.erase i, (2 : ℝ)) *
                          (∏ k ∈ Finset.univ.erase i, u (X k)) ^ 2 *
                          (2 * (u (X i) * u (flipBit (X i) j)))) := by rw [hsq2, h2m]; ring
              · have hfg_eq : ¬ compBlock f g (blockEquiv m n X) ≠
                    compBlock f g (flipBit (blockEquiv m n X) (finProdFinEquiv (i, j))) :=
                  fun hc => hgj (hiff.mp hc).2
                simp [hfg_eq, hgj]
            · simp only [hfi, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hiff := compBlock_flipBit_ne_iff f g (blockEquiv m n X) i j
              simp only [Equiv.symm_apply_apply] at hiff
              have hfg_eq : ¬ compBlock f g (blockEquiv m n X) ≠
                  compBlock f g (flipBit (blockEquiv m n X) (finProdFinEquiv (i, j))) :=
                fun hc => hfi (hiff.mp hc).1
              simp [hfg_eq]
          · intro z _ hne
            have hex : ∃ k : Fin m, g (X k) ≠ z k := by
              by_contra hall; push Not at hall
              exact hne (funext fun k => (hall k).symm)
            obtain ⟨k₀, hk₀⟩ := hex
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hki : k₀ = i
            · subst hki; simp [hk₀]
            · have hprod0 : (∏ k ∈ Finset.univ.erase i,
                  if g (X k) = z k then 2 * u (X k) ^ 2 else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k₀⟩) (by simp [hk₀])
              simp [hprod0]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have houter : ∀ z : Assignment m,
            ∑ X : Fin m → Assignment n, ∑ i : Fin m,
              (if f z ≠ f (flipBit z i) then v z * v (flipBit z i) else 0) *
              ((∏ k ∈ Finset.univ.erase i, if g (X k) = z k then 2 * u (X k) ^ 2 else 0) *
                (if g (X i) = z i then
                  2 * ∑ j : Fin n,
                    if g (X i) ≠ g (flipBit (X i) j) then u (X i) * u (flipBit (X i) j) else 0
                else 0)) =
            spectralSens g * ∑ i : Fin m,
              if f z ≠ f (flipBit z i) then v z * v (flipBit z i) else 0 := by
          intro z
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          have hfact : ∑ X : Fin m → Assignment n,
              ((∏ k ∈ Finset.univ.erase i, if g (X k) = z k then 2 * u (X k) ^ 2 else 0) *
                (if g (X i) = z i then
                  2 * ∑ j : Fin n,
                    if g (X i) ≠ g (flipBit (X i) j) then u (X i) * u (flipBit (X i) j) else 0
                else 0)) = spectralSens g := by
            let F : Fin m → Assignment n → ℝ := fun k y =>
              if k = i then
                if g y = z i then
                  2 * ∑ j : Fin n, if g y ≠ g (flipBit y j) then u y * u (flipBit y j) else 0
                else 0
              else
                if g y = z k then 2 * u y ^ 2 else 0
            have hprod_eq : ∀ X : Fin m → Assignment n,
                (∏ k ∈ Finset.univ.erase i, if g (X k) = z k then 2 * u (X k) ^ 2 else 0) *
                  (if g (X i) = z i then
                    2 * ∑ j : Fin n,
                      if g (X i) ≠ g (flipBit (X i) j) then u (X i) * u (flipBit (X i) j) else 0
                  else 0) =
                ∏ k : Fin m, F k (X k) := fun X => by
              symm
              rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (X k)) (Finset.mem_univ i),
                mul_comm]
              congr 1
              · refine Finset.prod_congr rfl fun k hk => ?_
                simp [F, (Finset.mem_erase.mp hk).1]
              · simp [F]
            simp_rw [hprod_eq]
            rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hrest : ∏ k ∈ Finset.univ.erase i, ∑ y : Assignment n, F k y = 1 := by
              refine Finset.prod_eq_one fun k hk => ?_
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              have h2 : ∑ y : Assignment n, F k y =
                  2 * ∑ y : Assignment n, (if g y = z k then u y ^ 2 else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by simp only [F, hki, ↓reduceIte]; split_ifs <;> ring
              rw [h2, hu_part (z k)]
            have hmain : ∑ y : Assignment n, F i y = spectralSens g := by
              rw [← hu_edge (z i), Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by
                simp only [F, ↓reduceIte]; split_ifs <;> ring
            rw [hrest, hmain, mul_one]
          rw [hfact, mul_comm]
        simp_rw [houter, ← Finset.mul_sum]
        have hf_dot : ∑ z : Assignment m, ∑ i : Fin m,
              (if f z ≠ f (flipBit z i) then v z * v (flipBit z i) else 0) = spectralSens f := by
          have h1 : v ⬝ᵥ (sensMatrix f *ᵥ v) = spectralSens f := by
            rw [hv_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv_norm, mul_one]
          rw [← h1]
          simp only [dotProduct, sensMatrix_mulVec_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [hf_dot, mul_comm]
      rw [← hα_dot]
      exact dotProduct_mulVec_le_matOpNorm (sensMatrix (compBlock f g)) hα_norm hα_norm
    · have h0 : spectralSens g = 0 := le_antisymm (not_lt.mp hpg) (spectralSens_nonneg g)
      rw [h0, mul_zero]
      exact spectralSens_nonneg _
  · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpf) (spectralSens_nonneg f)
    rw [h0, zero_mul]
    exact spectralSens_nonneg _

/-- **ABKRT '21 Theorem 29 (`abkrt21_thm29_adv1_composition`):**
Spectral sensitivity (equivalently `Adv₁`) composes multiplicatively under block composition:
`λ(f ◦ g) = λ(f) * λ(g)` for all total Boolean functions `f : Assignment m → Bool` and
`g : Assignment n → Bool`. -/
theorem abkrt21_thm29_adv1_composition {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    spectralSens (compBlock f g) = spectralSens f * spectralSens g :=
  le_antisymm (spectralSens_compBlock_le f g) (spectralSens_mul_le_compBlock f g)

/-- Local sensitivity `s_x(f)`: number of coordinates `i` with `f (flipBit x i) ≠ f x`. -/
def sensAt {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f (flipBit x i) ≠ f x).card

/-- `0`-sensitivity `s₀(f) = max_{f(x) = 0} s_x(f)`. -/
def sens0 {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : Assignment n => if f x = false then sensAt f x else 0

/-- `1`-sensitivity `s₁(f) = max_{f(x) = 1} s_x(f)`. -/
def sens1 {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : Assignment n => if f x = true then sensAt f x else 0

/-- Maximum sensitivity `s(f) = max_x s_x(f)`. -/
def maxSens {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : Assignment n => sensAt f x

/-- Every `0`-input has `s_x(f) ≤ s₀(f)`. -/
theorem sensAt_le_sens0 {n : ℕ} {f : Assignment n → Bool} {x : Assignment n}
    (hx : f x = false) : sensAt f x ≤ sens0 f := by
  have h := Finset.le_sup'
    (f := fun z : Assignment n => if f z = false then sensAt f z else 0) (Finset.mem_univ x)
  simpa only [sens0, hx, ↓reduceIte] using h

/-- Every `1`-input has `s_x(f) ≤ s₁(f)`. -/
theorem sensAt_le_sens1 {n : ℕ} {f : Assignment n → Bool} {x : Assignment n}
    (hx : f x = true) : sensAt f x ≤ sens1 f := by
  have h := Finset.le_sup'
    (f := fun z : Assignment n => if f z = true then sensAt f z else 0) (Finset.mem_univ x)
  simpa only [sens1, hx, ↓reduceIte] using h

/-- `s(f) = max (s₀(f)) (s₁(f))`. -/
theorem maxSens_eq_max_sens0_sens1 {n : ℕ} (f : Assignment n → Bool) :
    maxSens f = max (sens0 f) (sens1 f) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x _ => ?_
    cases hfx : f x
    · exact (sensAt_le_sens0 hfx).trans (le_max_left _ _)
    · exact (sensAt_le_sens1 hfx).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun x _ => ?_
      split_ifs
      · exact Finset.le_sup' (f := fun z : Assignment n => sensAt f z) (Finset.mem_univ x)
      · exact Nat.zero_le _
    · refine Finset.sup'_le _ _ fun x _ => ?_
      split_ifs
      · exact Finset.le_sup' (f := fun z : Assignment n => sensAt f z) (Finset.mem_univ x)
      · exact Nat.zero_le _

/-- **ABKRT '21 Lemma 32 (`abkrt21_lem32_spectralSens_le_sqrt_s0_s1`):**
Proved directly via `MM₁(f)`: `λ(f) ≤ √(s₀(f) · s₁(f))` for every total Boolean function `f`. -/
theorem abkrt21_lem32_spectralSens_le_sqrt_s0_s1 {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ Real.sqrt ((sens0 f : ℝ) * (sens1 f : ℝ)) := by
  by_cases hpos : 0 < spectralSens f
  · obtain ⟨x₀, y₀, hxy₀⟩ := (spectralSens_pos_iff_nonconst f).mp hpos
    obtain ⟨z₀, i₀, hzi₀⟩ := exists_sensitive_edge_of_ne hxy₀
    have hs0_pos : 0 < sens0 f := by
      cases hfz : f z₀
      · have h1 : 1 ≤ sensAt f z₀ := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hzi₀.symm⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens0 hfz))
      · have hff : f (flipBit z₀ i₀) = false := by
          cases h2 : f (flipBit z₀ i₀) <;> simp_all
        have h1 : 1 ≤ sensAt f (flipBit z₀ i₀) := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simpa using hzi₀⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens0 hff))
    have hs1_pos : 0 < sens1 f := by
      cases hfz : f z₀
      · have hft : f (flipBit z₀ i₀) = true := by
          cases h2 : f (flipBit z₀ i₀) <;> simp_all
        have h1 : 1 ≤ sensAt f (flipBit z₀ i₀) := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simpa using hzi₀⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens1 hft))
      · have h1 : 1 ≤ sensAt f z₀ := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hzi₀.symm⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens1 hfz))
    have hs0r : (0 : ℝ) < (sens0 f : ℝ) := by exact_mod_cast hs0_pos
    have hs1r : (0 : ℝ) < (sens1 f : ℝ) := by exact_mod_cast hs1_pos
    let r0 : ℝ := Real.sqrt (sens1 f : ℝ) / Real.sqrt (sens0 f : ℝ)
    let r1 : ℝ := Real.sqrt (sens0 f : ℝ) / Real.sqrt (sens1 f : ℝ)
    let w : Assignment n → Fin n → ℝ := fun x i =>
      if f (flipBit x i) ≠ f x then (if f x = false then r0 else r1) else 0
    have hw_feas : IsFeasibleMM1 f w := by
      refine ⟨fun x i => ?_, fun x i hne => ?_⟩
      · dsimp only [w]
        split_ifs
        · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact le_rfl
      · have hne' : f (flipBit x i) ≠ f x := hne.symm
        have hprod : r0 * r1 = 1 := by
          dsimp only [r0, r1]
          have h0 : Real.sqrt (sens0 f : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs0r).ne'
          have h1 : Real.sqrt (sens1 f : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs1r).ne'
          field_simp [h0, h1]
        cases hfx : f x
        · have hft : f (flipBit x i) = true := by
            cases h2 : f (flipBit x i) <;> simp_all
          simp [w, flipBit_flipBit, hfx, hft, hprod]
        · have hff : f (flipBit x i) = false := by
            cases h2 : f (flipBit x i) <;> simp_all
          simp only [w, flipBit_flipBit, hfx, hff]
          simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.true_eq_false]
          linarith [mul_comm r1 r0, hprod]
    have hw_obj : mm1Obj w ≤ Real.sqrt ((sens0 f : ℝ) * (sens1 f : ℝ)) := by
      refine csSup_le ⟨∑ i : Fin n, w (fun _ => false) i, fun _ => false, rfl⟩ ?_
      rintro r ⟨x, rfl⟩
      have hcard_sum : ∀ c : ℝ,
          ∑ i : Fin n, (if f (flipBit x i) ≠ f x then c else 0) = (sensAt f x : ℝ) * c := fun c => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
      cases hfx : f x
      · have heq : ∑ i : Fin n, w x i = (sensAt f x : ℝ) * r0 := by
          rw [← hcard_sum r0]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, hfx, ↓reduceIte]
        rw [heq]
        have hle : (sensAt f x : ℝ) ≤ (sens0 f : ℝ) := by exact_mod_cast sensAt_le_sens0 hfx
        calc (sensAt f x : ℝ) * r0 ≤ (sens0 f : ℝ) * r0 :=
              mul_le_mul_of_nonneg_right hle (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = Real.sqrt ((sens0 f : ℝ) * (sens1 f : ℝ)) := by
              dsimp only [r0]
              rw [Real.sqrt_mul hs0r.le]
              have h0 : Real.sqrt (sens0 f : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs0r).ne'
              field_simp [h0]
              exact (Real.sq_sqrt hs0r.le).symm
      · have heq : ∑ i : Fin n, w x i = (sensAt f x : ℝ) * r1 := by
          rw [← hcard_sum r1]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, hfx, Bool.true_eq_false, ↓reduceIte]
        rw [heq]
        have hle : (sensAt f x : ℝ) ≤ (sens1 f : ℝ) := by exact_mod_cast sensAt_le_sens1 hfx
        calc (sensAt f x : ℝ) * r1 ≤ (sens1 f : ℝ) * r1 :=
              mul_le_mul_of_nonneg_right hle (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = Real.sqrt ((sens0 f : ℝ) * (sens1 f : ℝ)) := by
              dsimp only [r1]
              rw [Real.sqrt_mul hs0r.le]
              have h1 : Real.sqrt (sens1 f : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs1r).ne'
              field_simp [h1]
              rw [Real.sq_sqrt hs1r.le]
    have hmm1_bdd : BddBelow { r : ℝ | ∃ w', IsFeasibleMM1 f w' ∧ r = mm1Obj w' } :=
      ⟨0, fun _ ⟨w', hw', hr⟩ => hr ▸ by
        have hbdd : BddAbove { r : ℝ | ∃ z : Assignment n, r = ∑ i : Fin n, w' z i } :=
          ⟨∑ z : Assignment n, ∑ i : Fin n, w' z i, fun _ ⟨z, hz⟩ =>
            hz ▸ Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun i _ => hw'.1 u i)
              (Finset.mem_univ z)⟩
        exact (Finset.sum_nonneg fun i _ => hw'.1 (fun _ => false) i).trans
          (le_csSup hbdd ⟨fun _ => false, rfl⟩)⟩
    rw [(abkrt21_thm28_spectral_adv1_equiv f).2.2.2.2.2.1]
    exact (csInf_le hmm1_bdd ⟨w, hw_feas, rfl⟩).trans hw_obj
  · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
    rw [h0]
    exact Real.sqrt_nonneg _

/-- Spectral sensitivity never exceeds maximum sensitivity: `λ(f) ≤ s(f)`. -/
theorem spectralSens_le_maxSens {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ (maxSens f : ℝ) := by
  have h1 := abkrt21_lem32_spectralSens_le_sqrt_s0_s1 f
  have hm := maxSens_eq_max_sens0_sens1 f
  have hs0 : (sens0 f : ℝ) ≤ (maxSens f : ℝ) := by
    exact_mod_cast (le_max_left (sens0 f) (sens1 f)).trans hm.symm.le
  have hs1 : (sens1 f : ℝ) ≤ (maxSens f : ℝ) := by
    exact_mod_cast (le_max_right (sens0 f) (sens1 f)).trans hm.symm.le
  have hsq : (sens0 f : ℝ) * (sens1 f : ℝ) ≤ (maxSens f : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul hs0 hs1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc spectralSens f ≤ Real.sqrt ((sens0 f : ℝ) * (sens1 f : ℝ)) := h1
    _ ≤ Real.sqrt ((maxSens f : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (maxSens f : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

end CompositionAndOneSided

end PNP.SpectralSensitivityAdv1EquivCore
