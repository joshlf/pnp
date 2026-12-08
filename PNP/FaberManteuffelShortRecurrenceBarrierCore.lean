/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Faber–Manteuffel (1984) Short-Recurrence Krylov Barrier and Nachtigal–Reddy–Trefethen (1992) Separation

This module formalizes two foundational negative results and separations for Krylov subspace linear solvers:

1. **Faber–Manteuffel (1984) Short-Recurrence Barrier (`doi:10.1137/0721026`):**
   - Defines order-`k` Krylov subspaces `krylovSubspace A v k` on `EuclideanSpace ℂ I`, nested orthonormal Arnoldi bases
     `IsArnoldiBasis A v m q`, and the upper-bandwidth-`< s` Hessenberg truncation property `HasBandwidthArnoldi A s m`
     corresponding to `(s, d)`-orthogonal short-term Krylov recurrences.
   - Proves **adjoint-span sufficiency (`hasBandwidthArnoldi_of_adjoint_in_span`)**: whenever
     `Aᴴ ∈ span{I, A, …, A^{s-1}}` (`∃ c : Fin s → ℂ, Aᴴ = ∑ r : Fin s, c r • A ^ r.1`), every orthonormal Arnoldi
     basis has upper bandwidth `< s` (`⟪q i, A (q j)⟫ = 0` for `i + s ≤ j`), `HasShortKrylovAdjoint A s` holds,
     and `IsStarNormal A` holds.
   - Proves **Schur-normal eigenbasis extraction (`orthonormal_eigenbasis_of_shortKrylovAdjoint`)** and the
     **Faber–Manteuffel Characterization Theorem (`faberManteuffel_short_recurrence_iff`)**: for every `1 ≤ s` and
     every `A : Matrix (Fin n) (Fin n) ℂ`, `∀ v, Aᴴ v ∈ K_s(A, v)` holds iff `Aᴴ ∈ span{I, A, …, A^{s-1}}`, iff
     `IsStarNormal A` and there exists a complex polynomial `p` of degree `< s` satisfying `p(μ) = star μ` on
     `spectrum ℂ A`.
   - Proves the **`s = 2` three-term recurrence specialization (`faberManteuffel_three_term_iff_rotated_hermitian`)**:
     `Aᴴ ∈ span{I, A}` iff `A = u • H + z₀ • 1` with `‖u‖ = 1` and `H.IsHermitian` (collinear eigenvalues), together
     with explicit obstruction witnesses showing that both non-normal shear matrices (`![![1, 1], ![0, 1]]`) and
     normal matrices with non-collinear spectra (the `3 × 3` cyclic permutation matrix `P₃`) fail short-term orthogonal
     recurrences (`s = 2 < d = 3`).

2. **Nachtigal–Reddy–Trefethen (1992) Three-Way Solver Separation (`doi:10.1137/0613049`):**
   - Defines unbundled real `GMRES` minimal-residual iterates (`gmresIterate`), `CGNR` (`CGLS`/`CGNE`) normal-equation
     iterates (`cgnrIter`), and squared-polynomial `CGS` / `BiCG` residual evaluations (`cgsResidualPoly`,
     `bicgDenominator`), proving optimal residual monotonicity for `GMRES` (`gmresResidual_antitone`).
   - Proves the **three-way separation theorem (`nrt92_three_way_solver_separation`)**:
     1. *`CGNR` beats `GMRES` arbitrarily:* for every `n ≥ 2`, the `n × n` cyclic permutation shift `S_n` is solved by
        `CGNR` in `1` step (`‖r₁^{CGNR}‖ = 0`), while `GMRES` stagnates completely for `n - 1` steps
        (`‖r_k^{GMRES}‖ = 1` for all `k < n`).
     2. *`GMRES` beats `CGNR` arbitrarily:* for every `M : ℝ`, a `3 × 3` rank-one update `A = I + u vᵀ` (`vᵀ u = 1`) has
        minimal polynomial `(X - 1)(X - 2)` so `GMRES` reaches residual `0` in `≤ 2` steps for every `b`, while
        `κ₂(A) ≥ M` and `CGNR` has strictly positive step-`1` residual (`‖r₁^{CGNR}‖ > 0`).
     3. *`GMRES` beats `CGS`/`BiCG`:* `GMRES` residuals are monotonically nonincreasing (`‖r_k^{GMRES}‖ ≤ ‖r₀‖`),
        whereas `CGS` residual polynomials `p(A)^2 r₀` suffer unbounded overshoot (`≥ M * ‖r₀‖` for any `M`), and
        standard `BiCG`/`CGS` undergoes denominator breakdown `⟨r₀, A r₀⟩ = 0` on the orthogonal rotation
        `![![0, 1], ![-1, 0]]`.
-/

set_option autoImplicit false

namespace PNP.FaberManteuffelShortRecurrenceBarrierCore

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial
open Polynomial

/-! ## Section 1: Krylov Subspaces, Arnoldi Bases, and Short-Recurrence Adjoint Predicates -/

section KrylovDefs

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul {J : Type*} [Fintype J] [DecidableEq J] {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix J J 𝕜) :
    Matrix.toEuclideanLin (A * B) = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) :=
  Matrix.toLpLin_mul_same 2 A B

@[simp]
private lemma toEuclideanLin_one {J : Type*} [Fintype J] [DecidableEq J] {𝕜 : Type*} [RCLike 𝕜] :
    Matrix.toEuclideanLin (1 : Matrix J J 𝕜) = LinearMap.id :=
  Matrix.toLpLin_one 2

/-- Order-`k` Krylov subspace `K_k(A, v) = span_ℂ { A^j v | j < k }` inside
`EuclideanSpace ℂ I`. -/
noncomputable def krylovSubspace (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ I) :=
  Submodule.span ℂ (Set.range fun j : Fin k => (A ^ j.1).toEuclideanLin v)

/-- Order-`0` Krylov subspace is trivial (`⊥`). -/
theorem krylovSubspace_zero (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    krylovSubspace A v 0 = ⊥ := by
  simp [krylovSubspace, Set.range_eq_empty]

/-- Monotonicity of `krylovSubspace` in the step count `k`. -/
theorem krylovSubspace_mono (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) {k m : ℕ} (hkm : k ≤ m) :
    krylovSubspace A v k ≤ krylovSubspace A v m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hkm⟩, rfl⟩

/-- Every power `(A ^ j).toEuclideanLin v` with `j < k` belongs to `krylovSubspace A v k`. -/
theorem pow_apply_mem_krylovSubspace (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) {j k : ℕ}
    (hjk : j < k) : (A ^ j).toEuclideanLin v ∈ krylovSubspace A v k :=
  Submodule.subset_span ⟨⟨j, hjk⟩, rfl⟩

/-- Polynomial evaluation `(aeval A p).toEuclideanLin v` lies in `krylovSubspace A v k` whenever
`p` has degree `< k` (and `p = 0` if `k = 0`). -/
theorem aeval_apply_mem_krylovSubspace (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I)
    {k : ℕ} {p : ℂ[X]} (hp : k = 0 → p = 0) (hdeg : p.natDegree < k) :
    (Polynomial.aeval A p).toEuclideanLin v ∈ krylovSubspace A v k := by
  by_cases hk : k = 0
  · subst hk
    simp [hp rfl]
  rw [p.as_sum_range_C_mul_X_pow]
  have hsum : (Polynomial.aeval A (∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i)).toEuclideanLin v =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i • (A ^ i).toEuclideanLin v := by
    simp [map_sum, map_mul, Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi_lt : i < k := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hdeg
  exact Submodule.smul_mem _ _ (pow_apply_mem_krylovSubspace A v hi_lt)

/-- Membership in `krylovSubspace A v k` is equivalent to representation as `(∑ r : Fin k, c r • A^r) v`. -/
theorem mem_krylovSubspace_iff_exists_coeffs (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I)
    (k : ℕ) (w : EuclideanSpace ℂ I) :
    w ∈ krylovSubspace A v k ↔
      ∃ c : Fin k → ℂ, w = ∑ r : Fin k, c r • (A ^ r.1).toEuclideanLin v := by
  constructor
  · intro hw
    rw [krylovSubspace, Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (pow_apply_mem_krylovSubspace A v r.2)

/-- An `m`-step nested orthonormal Krylov (Arnoldi) basis `(q₀, …, q_{m-1})` for `(A, v)`:
the vectors are orthonormal and each prefix `q₀, …, q_k` spans `K_{k+1}(A, v)`. -/
def IsArnoldiBasis (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) (m : ℕ)
    (q : Fin m → EuclideanSpace ℂ I) : Prop :=
  Orthonormal ℂ q ∧
    ∀ k : Fin m,
      Submodule.span ℂ (Set.range fun j : Fin (k.1 + 1) => q ⟨j.1, by omega⟩) =
        krylovSubspace A v (k.1 + 1)

/-- Bounded upper-bandwidth-`< s` Arnoldi Hessenberg property: for every starting vector `v` and
every `m`-step Arnoldi basis `q`, the Hessenberg entry `⟪q i, A (q j)⟫` vanishes whenever
`i + s ≤ j`. For `s = 2`, this is the three-term recurrence property (`H` tridiagonal). -/
def HasBandwidthArnoldi (A : Matrix I I ℂ) (s m : ℕ) : Prop :=
  ∀ (v : EuclideanSpace ℂ I) (q : Fin m → EuclideanSpace ℂ I),
    IsArnoldiBasis A v m q →
      ∀ i j : Fin m, i.1 + s ≤ j.1 → ⟪q i, A.toEuclideanLin (q j)⟫_ℂ = 0

/-- Universal short-term Krylov adjoint inclusion: for every `v`, `Aᴴ v ∈ K_s(A, v)`. -/
def HasShortKrylovAdjoint (A : Matrix I I ℂ) (s : ℕ) : Prop :=
  ∀ v : EuclideanSpace ℂ I, Aᴴ.toEuclideanLin v ∈ krylovSubspace A v s

/-- Global adjoint polynomial span predicate: `Aᴴ ∈ span{I, A, …, A^{s-1}}`. -/
def IsAdjointInKrylovSpan (A : Matrix I I ℂ) (s : ℕ) : Prop :=
  ∃ c : Fin s → ℂ, Aᴴ = ∑ r : Fin s, c r • A ^ r.1

end KrylovDefs

/-! ## Section 2: Sufficiency, Schur-Normal Structure, and Faber–Manteuffel Characterization -/

section FaberManteuffel

private lemma toEuclideanLin_conjTranspose_adjoint {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (x y : EuclideanSpace ℂ I) :
    ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ = ⟪x, A.toEuclideanLin y⟫_ℂ := by
  have h1 : (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Aᴴ).adjoint =
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A := by
    change star (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Aᴴ) =
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A
    rw [← map_star (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) Aᴴ,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h2 := ContinuousLinearMap.adjoint_inner_right
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Aᴴ) x y
  rw [h1] at h2
  change ⟪(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Aᴴ) x, y⟫_ℂ =
    ⟪x, (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A) y⟫_ℂ
  exact h2.symm

private lemma isStarNormal_iff_mul_comm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : IsStarNormal A ↔ Aᴴ * A = A * Aᴴ :=
  ⟨fun h => h.star_comm_self, fun h => ⟨h⟩⟩

/-- Every matrix with `Aᴴ ∈ span{I, A, …, A^{s-1}}` is normal, satisfies `HasShortKrylovAdjoint`,
and forces every orthonormal Arnoldi basis of any length `m` to truncate to upper bandwidth `< s`. -/
theorem hasBandwidthArnoldi_of_adjoint_in_span {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} {s : ℕ} (hspan : IsAdjointInKrylovSpan A s) :
    IsStarNormal A ∧
      HasShortKrylovAdjoint A s ∧
      ∀ m : ℕ, HasBandwidthArnoldi A s m := by
  rcases hspan with ⟨c, hc⟩
  have hcomm : Aᴴ * A = A * Aᴴ := by
    rw [hc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']
  have hnorm : IsStarNormal A := (isStarNormal_iff_mul_comm A).mpr hcomm
  have hshort : HasShortKrylovAdjoint A s := by
    intro v
    rw [mem_krylovSubspace_iff_exists_coeffs]
    refine ⟨c, ?_⟩
    rw [hc]
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨hnorm, hshort, fun m v q hq i j hij => ?_⟩
  rw [← toEuclideanLin_conjTranspose_adjoint]
  have hqi_mem : q i ∈ krylovSubspace A v (i.1 + 1) := by
    rw [← hq.2 i]
    exact Submodule.subset_span ⟨⟨i.1, Nat.lt_succ_self i.1⟩, rfl⟩
  have hqi_coeffs := (mem_krylovSubspace_iff_exists_coeffs A v (i.1 + 1) (q i)).mp hqi_mem
  rcases hqi_coeffs with ⟨a, ha⟩
  have hAstar_qi : Aᴴ.toEuclideanLin (q i) ∈ krylovSubspace A v (i.1 + s) := by
    have hmul : Aᴴ.toEuclideanLin (q i) =
        ∑ r : Fin s, c r • ∑ t : Fin (i.1 + 1),
          a t • (A ^ (r.1 + t.1)).toEuclideanLin v := by
      rw [hc]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun r _ => congrArg (c r • ·) ?_
      rw [ha, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← pow_add]
    rw [hmul]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    exact pow_apply_mem_krylovSubspace A v (by have := r.2; have := t.2; omega)
  have hsub : krylovSubspace A v (i.1 + s) ≤ krylovSubspace A v j.1 :=
    krylovSubspace_mono A v hij
  have hmem_j : Aᴴ.toEuclideanLin (q i) ∈ krylovSubspace A v j.1 := hsub hAstar_qi
  by_cases hj0 : j.1 = 0
  · have hzero : krylovSubspace A v j.1 = ⊥ := by
      rw [krylovSubspace, hj0]
      simp
    rw [hzero, Submodule.mem_bot] at hmem_j
    rw [hmem_j, inner_zero_left]
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    let jpred : Fin m := ⟨j.1 - 1, by have := j.2; omega⟩
    have hk_eq : jpred.1 + 1 = j.1 := by dsimp [jpred]; omega
    have hmem_span_q : Aᴴ.toEuclideanLin (q i) ∈
        Submodule.span ℂ (Set.range fun t : Fin j.1 => q ⟨t.1, by omega⟩) := by
      have hspan_eq := hq.2 jpred
      have hmem_pred : Aᴴ.toEuclideanLin (q i) ∈ krylovSubspace A v (jpred.1 + 1) := by
        rw [hk_eq]
        exact hmem_j
      rw [← hspan_eq] at hmem_pred
      have heq_range : (Set.range fun t : Fin (jpred.1 + 1) => q ⟨t.1, by omega⟩) =
          Set.range fun t : Fin j.1 => q ⟨t.1, by omega⟩ := by
        ext x
        simp only [Set.mem_range]
        constructor <;> rintro ⟨t, rfl⟩
        · exact ⟨⟨t.1, by omega⟩, rfl⟩
        · exact ⟨⟨t.1, by omega⟩, rfl⟩
      rwa [heq_range] at hmem_pred
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span_q
    rcases hmem_span_q with ⟨d, hd⟩
    rw [← hd, sum_inner]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [inner_smul_left]
    have hne : (⟨t.1, by omega⟩ : Fin m) ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      exact Nat.ne_of_lt t.2 hv
    rw [hq.1.2 hne, mul_zero]

private lemma orthonormal_eigenbasis_induction
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T Tadj : V →ₗ[ℂ] V)
    (hadj : ∀ x y : V, ⟪Tadj x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (heigen : ∀ (v : V) (μ : ℂ), v ≠ 0 → T v = μ • v → Tadj v = star μ • v) :
    ∀ (m : ℕ), Module.finrank ℂ V = m →
      ∃ (u : Fin m → V) (lam : Fin m → ℂ),
        Orthonormal ℂ u ∧ (∀ i, T (u i) = lam i • u i) ∧ (∀ i, Tadj (u i) = star (lam i) • u i) := by
  intro m hm
  induction m generalizing V with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hm]; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv₀_mem
    have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
    let e₀ : V := ((‖v₀‖ : ℂ)⁻¹) • v₀
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp [e₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hv₀_norm]
    have he₀_ne : e₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have hTe₀ : T e₀ = μ • e₀ := by
      dsimp [e₀]
      rw [map_smul, hv₀_mem, smul_comm]
    have hTadje₀ : Tadj e₀ = star μ • e₀ := heigen e₀ μ he₀_ne hTe₀
    let S : Submodule ℂ V := Submodule.span ℂ {e₀}
    let W : Submodule ℂ V := Sᗮ
    have hTW : ∀ w ∈ W, T w ∈ W := by
      intro w hw x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [inner_smul_left, ← hadj, hTadje₀, inner_smul_left]
      have hw0 : ⟪e₀, w⟫_ℂ = 0 := by
        simpa [W] using hw e₀ (Submodule.mem_span_singleton_self e₀)
      simp [hw0]
    have hTadjW : ∀ w ∈ W, Tadj w ∈ W := by
      intro w hw x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [inner_smul_left, ← inner_conj_symm e₀ (Tadj w), hadj, hTe₀, inner_smul_right]
      have hw0 : ⟪w, e₀⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        have h0 : ⟪e₀, w⟫_ℂ = 0 := by simpa [W] using hw e₀ (Submodule.mem_span_singleton_self e₀)
        simp [h0]
      simp [hw0]
    let TW : W →ₗ[ℂ] W := T.restrict hTW
    let TadjW : W →ₗ[ℂ] W := Tadj.restrict hTadjW
    have hadjW : ∀ x y : W, ⟪TadjW x, y⟫_ℂ = ⟪x, TW y⟫_ℂ := fun x y => hadj x.1 y.1
    have heigenW : ∀ (v : W) (ν : ℂ), v ≠ 0 → TW v = ν • v → TadjW v = star ν • v := by
      intro v ν hv hTv
      apply Subtype.ext
      have hv_ne : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
      have hTv' : T v.1 = ν • v.1 := congrArg Subtype.val hTv
      exact heigen v.1 ν hv_ne hTv'
    have hS_dim : Module.finrank ℂ S = 1 := finrank_span_singleton he₀_ne
    have hW_dim : Module.finrank ℂ W = k := by
      have hadd := S.finrank_add_finrank_orthogonal
      rw [hS_dim, hm] at hadd
      change Module.finrank ℂ Sᗮ = k
      omega
    obtain ⟨u', lam', hu'_ortho, hu'T, hu'Tadj⟩ := ih TW TadjW hadjW heigenW hW_dim
    let u : Fin (k + 1) → V := Fin.cases e₀ (fun i => (u' i : V))
    let lam : Fin (k + 1) → ℂ := Fin.cases μ lam'
    refine ⟨u, lam, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => exact he₀_norm
        | succ j => exact hu'_ortho.1 j
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            change ⟪e₀, (u' j' : V)⟫_ℂ = 0
            exact (u' j').2 e₀ (Submodule.mem_span_singleton_self e₀)
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            change ⟪(u' i' : V), e₀⟫_ℂ = 0
            exact inner_eq_zero_symm.mpr ((u' i').2 e₀ (Submodule.mem_span_singleton_self e₀))
          | succ j' =>
            have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
            exact hu'_ortho.2 hne'
    · intro i
      induction i using Fin.cases with
      | zero => exact hTe₀
      | succ j => exact congrArg Subtype.val (hu'T j)
    · intro i
      induction i using Fin.cases with
      | zero => exact hTadje₀
      | succ j => exact congrArg Subtype.val (hu'Tadj j)

private lemma aeval_apply_eigen {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} {v : EuclideanSpace ℂ I} {μ : ℂ} (hv : A.toEuclideanLin v = μ • v)
    (p : ℂ[X]) : (Polynomial.aeval A p).toEuclideanLin v = p.eval μ • v := by
  have hpow : ∀ r : ℕ, (A ^ r).toEuclideanLin v = μ ^ r • v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', toEuclideanLin_mul, LinearMap.comp_apply, ih, map_smul, hv,
        smul_smul, mul_comm (μ ^ r) μ, ← pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, map_smul, LinearMap.smul_apply, hpow k, smul_smul,
      Polynomial.eval_monomial]

/-- **Schur-normal extraction under `HasShortKrylovAdjoint`:** if `1 ≤ s` and
`∀ v, Aᴴ v ∈ K_s(A, v)`, then `A` admits an orthonormal eigenbasis `(u, lam)` of `EuclideanSpace ℂ (Fin n)`
with `A u_i = lam_i • u_i` and `Aᴴ u_i = star (lam_i) • u_i`, and hence `IsStarNormal A`. -/
theorem orthonormal_eigenbasis_of_shortKrylovAdjoint {n s : ℕ} (_hs : 1 ≤ s)
    {A : Matrix (Fin n) (Fin n) ℂ} (hshort : HasShortKrylovAdjoint A s) :
    ∃ (u : Fin n → EuclideanSpace ℂ (Fin n)) (lam : Fin n → ℂ),
      Orthonormal ℂ u ∧
      (∀ i, A.toEuclideanLin (u i) = lam i • u i) ∧
      (∀ i, Aᴴ.toEuclideanLin (u i) = star (lam i) • u i) ∧
      IsStarNormal A := by
  have heigen : ∀ (v : EuclideanSpace ℂ (Fin n)) (μ : ℂ), v ≠ 0 →
      A.toEuclideanLin v = μ • v → Aᴴ.toEuclideanLin v = star μ • v := by
    intro v μ hv_ne hAv
    obtain ⟨c, hc⟩ := (mem_krylovSubspace_iff_exists_coeffs A v s _).mp (hshort v)
    let p : ℂ[X] := ∑ r : Fin s, Polynomial.C (c r) * Polynomial.X ^ r.1
    have hp_apply : Aᴴ.toEuclideanLin v = (Polynomial.aeval A p).toEuclideanLin v := by
      rw [hc]
      simp [p, map_sum, map_mul, Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply,
        LinearMap.smul_apply]
    have hpeval : Aᴴ.toEuclideanLin v = p.eval μ • v := by
      rw [hp_apply, aeval_apply_eigen hAv]
    have hinner : p.eval μ * ⟪v, v⟫_ℂ = star μ * ⟪v, v⟫_ℂ := by
      calc p.eval μ * ⟪v, v⟫_ℂ
          = ⟪v, p.eval μ • v⟫_ℂ := (inner_smul_right _ _ _).symm
        _ = ⟪v, Aᴴ.toEuclideanLin v⟫_ℂ := by rw [hpeval]
        _ = ⟪A.toEuclideanLin v, v⟫_ℂ := by
            rw [← toEuclideanLin_conjTranspose_adjoint Aᴴ v v, Matrix.conjTranspose_conjTranspose]
        _ = ⟪μ • v, v⟫_ℂ := by rw [hAv]
        _ = star μ * ⟪v, v⟫_ℂ := inner_smul_left _ _ _
    have hvv_ne : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv_ne
    have hceq : p.eval μ = star μ := mul_right_cancel₀ hvv_ne hinner
    rw [hpeval, hceq]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  obtain ⟨u, lam, hu_ortho, huA, huAstar⟩ := orthonormal_eigenbasis_induction
    A.toEuclideanLin Aᴴ.toEuclideanLin
    (fun x y => toEuclideanLin_conjTranspose_adjoint A x y) heigen n hfin
  have hspan : Submodule.span ℂ (Set.range u) = ⊤ := by
    have hli : LinearIndependent ℂ u := hu_ortho.linearIndependent
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (by simp [hfin]))
  have hnorm_lin : (Aᴴ * A).toEuclideanLin = (A * Aᴴ).toEuclideanLin := by
    refine LinearMap.ext_on_range hspan fun i => ?_
    simp only [toEuclideanLin_mul, LinearMap.comp_apply, huA i, huAstar i, map_smul,
      smul_smul, mul_comm]
  have hcomm : Aᴴ * A = A * Aᴴ := Matrix.toEuclideanLin.injective hnorm_lin
  exact ⟨u, lam, hu_ortho, huA, huAstar, (isStarNormal_iff_mul_comm A).mpr hcomm⟩

/-- Normal spectral diagonalization: every normal complex matrix admits an orthonormal eigenbasis
with conjugate eigenvalues for `Aᴴ`. -/
theorem orthonormal_eigenbasis_of_isStarNormal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hnorm : IsStarNormal A) :
    ∃ (u : Fin n → EuclideanSpace ℂ (Fin n)) (lam : Fin n → ℂ),
      Orthonormal ℂ u ∧
      (∀ i, A.toEuclideanLin (u i) = lam i • u i) ∧
      (∀ i, Aᴴ.toEuclideanLin (u i) = star (lam i) • u i) := by
  have heigen : ∀ (v : EuclideanSpace ℂ (Fin n)) (μ : ℂ), v ≠ 0 →
      A.toEuclideanLin v = μ • v → Aᴴ.toEuclideanLin v = star μ • v := by
    intro v μ _ hAv
    let w : EuclideanSpace ℂ (Fin n) := Aᴴ.toEuclideanLin v - star μ • v
    have hnorm_w : ⟪w, w⟫_ℂ = 0 := by
      have hT : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin v = 0 := by
        simp [map_sub, map_smul, hAv]
      have hcomm : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (Aᴴ - star μ • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          (Aᴴ - star μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        have hAA : A * Aᴴ = Aᴴ * A := hnorm.star_comm_self.symm
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hAA]
        module
      have hw_eq : w = (Aᴴ - star μ • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin v := by
        simp [w, map_sub, map_smul]
      have hw_adj : ∀ x, ⟪w, x⟫_ℂ =
          ⟪v, (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin x⟫_ℂ := by
        intro x
        rw [hw_eq]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          toEuclideanLin_one, LinearMap.id_apply, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, toEuclideanLin_conjTranspose_adjoint,
          starRingEnd_apply, star_star]
      rw [hw_adj w, hw_eq, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hcomm,
        toEuclideanLin_mul, LinearMap.comp_apply, hT, map_zero, inner_zero_right]
    have hw0 : w = 0 := inner_self_eq_zero.mp hnorm_w
    exact sub_eq_zero.mp hw0
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  obtain ⟨u, lam, hu_ortho, huA, huAstar⟩ := orthonormal_eigenbasis_induction
    A.toEuclideanLin Aᴴ.toEuclideanLin
    (fun x y => toEuclideanLin_conjTranspose_adjoint A x y) heigen n hfin
  exact ⟨u, lam, hu_ortho, huA, huAstar⟩

private lemma spectrum_eq_range_of_eigenbasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {u : Fin n → EuclideanSpace ℂ (Fin n)} {lam : Fin n → ℂ}
    (hu_ortho : Orthonormal ℂ u) (huA : ∀ i, A.toEuclideanLin (u i) = lam i • u i) :
    spectrum ℂ A = Set.range lam := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have hspan : Submodule.span ℂ (Set.range u) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hu_ortho.linearIndependent).trans (by simp [hfin]))
  ext μ
  constructor
  · intro hμ
    rw [← Matrix.spectrum_toLpLin 2] at hμ
    have h_ev : Module.End.HasEigenvalue A.toEuclideanLin μ :=
      (Module.End.hasEigenvalue_iff_mem_spectrum).mpr hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := h_ev.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    by_contra hnot
    have hnot_i : ∀ i, lam i ≠ μ := fun i hi => hnot ⟨i, hi⟩
    have hv_span : v ∈ Submodule.span ℂ (Set.range u) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
    obtain ⟨c, hc⟩ := hv_span
    have hdiff : ∑ i : Fin n, (c i * (lam i - μ)) • u i = 0 := by
      have hAv : A.toEuclideanLin v = ∑ i : Fin n, (c i * lam i) • u i := by
        rw [← hc, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, huA i, smul_smul]
      have hμv : μ • v = ∑ i : Fin n, (c i * μ) • u i := by
        rw [← hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm]
      have hsub : A.toEuclideanLin v - μ • v = 0 := sub_eq_zero.mpr hv_mem
      rw [hAv, hμv, ← Finset.sum_sub_distrib] at hsub
      simpa only [← sub_smul, ← mul_sub] using hsub
    have hlin := hu_ortho.linearIndependent
    have hzero_coeff : ∀ i : Fin n, c i * (lam i - μ) = 0 := fun i =>
      linearIndependent_iff'.mp hlin Finset.univ (fun i => c i * (lam i - μ)) hdiff i (Finset.mem_univ i)
    have hc0 : ∀ i : Fin n, c i = 0 := fun i =>
      (mul_eq_zero.mp (hzero_coeff i)).resolve_right (sub_ne_zero.mpr (hnot_i i))
    apply hv_ne
    rw [← hc]
    simp [hc0]
  · rintro ⟨i, rfl⟩
    rw [← Matrix.spectrum_toLpLin 2, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (huA i),
      hu_ortho.ne_zero i⟩

private lemma exists_poly_interpolating_star_of_eigenbasis {n s : ℕ} (hs : 1 ≤ s)
    {A : Matrix (Fin n) (Fin n) ℂ}
    {u : Fin n → EuclideanSpace ℂ (Fin n)} {lam : Fin n → ℂ}
    (hu_ortho : Orthonormal ℂ u) (huA : ∀ i, A.toEuclideanLin (u i) = lam i • u i)
    (huAstar : ∀ i, Aᴴ.toEuclideanLin (u i) = star (lam i) • u i)
    (hshort : HasShortKrylovAdjoint A s) :
    ∃ p : ℂ[X], p.natDegree < s ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ := by
  classical
  let vals : Finset ℂ := Finset.univ.image lam
  have hpick : ∀ μ ∈ vals, ∃ i : Fin n, lam i = μ := fun μ hμ => by
    rcases Finset.mem_image.mp hμ with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  let idx : ∀ μ ∈ vals, Fin n := fun μ hμ => (hpick μ hμ).choose
  have hidx_eq : ∀ (μ : ℂ) (hμ : μ ∈ vals), lam (idx μ hμ) = μ := fun μ hμ =>
    (hpick μ hμ).choose_spec
  let v : EuclideanSpace ℂ (Fin n) := ∑ μ ∈ vals.attach, u (idx μ.1 μ.2)
  obtain ⟨c, hc⟩ := (mem_krylovSubspace_iff_exists_coeffs A v s _).mp (hshort v)
  let p : ℂ[X] := ∑ r : Fin s, Polynomial.C (c r) * Polynomial.X ^ r.1
  have hp_deg : p.natDegree < s := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    change Finset.univ.sup (fun r : Fin s => (Polynomial.C (c r) * Polynomial.X ^ r.1).natDegree) < s
    rw [Finset.sup_lt_iff (show (⊥ : ℕ) < s from Nat.zero_lt_of_ne_zero (by omega))]
    intro r _
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    exact (Polynomial.natDegree_X_pow_le r.1).trans_lt r.2
  have hp_eval_sum : (Polynomial.aeval A p).toEuclideanLin v = Aᴴ.toEuclideanLin v := by
    rw [hc]
    simp [p, map_sum, map_mul, Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply,
      LinearMap.smul_apply]
  have hlhs : (Polynomial.aeval A p).toEuclideanLin v =
      ∑ μ ∈ vals.attach, p.eval μ.1 • u (idx μ.1 μ.2) := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [aeval_apply_eigen (huA (idx μ.1 μ.2)), hidx_eq μ.1 μ.2]
  have hrhs : Aᴴ.toEuclideanLin v =
      ∑ μ ∈ vals.attach, star μ.1 • u (idx μ.1 μ.2) := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [huAstar (idx μ.1 μ.2), hidx_eq μ.1 μ.2]
    rfl
  refine ⟨p, hp_deg, fun μ hμ => ?_⟩
  have hspec := spectrum_eq_range_of_eigenbasis hu_ortho huA
  rw [hspec] at hμ
  rcases hμ with ⟨i, rfl⟩
  have hmem : lam i ∈ vals := Finset.mem_image_of_mem lam (Finset.mem_univ i)
  let μ0 : { x // x ∈ vals } := ⟨lam i, hmem⟩
  have hinner := congrArg (fun z => ⟪u (idx μ0.1 μ0.2), z⟫_ℂ) (hlhs.symm.trans (hp_eval_sum.trans hrhs))
  have hL : ⟪u (idx μ0.1 μ0.2), ∑ x ∈ vals.attach, p.eval x.1 • u (idx x.1 x.2)⟫_ℂ = p.eval (lam i) := by
    rw [inner_sum, Finset.sum_eq_single μ0]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu_ortho.1]
      dsimp [μ0]
      simp
    · intro x _ hx
      rw [inner_smul_right]
      have hne_idx : idx μ0.1 μ0.2 ≠ idx x.1 x.2 := by
        intro heq
        apply hx
        apply Subtype.ext
        rw [← hidx_eq μ0.1 μ0.2, ← hidx_eq x.1 x.2, heq]
      rw [hu_ortho.2 hne_idx, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  have hR : ⟪u (idx μ0.1 μ0.2), ∑ x ∈ vals.attach, star x.1 • u (idx x.1 x.2)⟫_ℂ = star (lam i) := by
    rw [inner_sum, Finset.sum_eq_single μ0]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu_ortho.1]
      dsimp [μ0]
      simp
    · intro x _ hx
      rw [inner_smul_right]
      have hne_idx : idx μ0.1 μ0.2 ≠ idx x.1 x.2 := by
        intro heq
        apply hx
        apply Subtype.ext
        rw [← hidx_eq μ0.1 μ0.2, ← hidx_eq x.1 x.2, heq]
      rw [hu_ortho.2 hne_idx, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  rw [hL, hR] at hinner
  exact hinner

private lemma adjoint_in_span_of_starNormal_poly {n s : ℕ} (_hs : 1 ≤ s)
    {A : Matrix (Fin n) (Fin n) ℂ} (hnorm : IsStarNormal A)
    {p : ℂ[X]} (hp_deg : p.natDegree < s) (hp_spec : ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ) :
    IsAdjointInKrylovSpan A s := by
  obtain ⟨u, lam, hu_ortho, huA, huAstar⟩ := orthonormal_eigenbasis_of_isStarNormal hnorm
  have hspec := spectrum_eq_range_of_eigenbasis hu_ortho huA
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have hspan : Submodule.span ℂ (Set.range u) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hu_ortho.linearIndependent).trans (by simp [hfin]))
  let c : Fin s → ℂ := fun r => p.coeff r.1
  refine ⟨c, ?_⟩
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext_on_range hspan fun i => ?_
  have hμ : lam i ∈ spectrum ℂ A := by rw [hspec]; exact ⟨i, rfl⟩
  have hpeval : p.eval (lam i) = star (lam i) := hp_spec (lam i) hμ
  have hpow : ∀ m : ℕ, (A ^ m).toEuclideanLin (u i) = (lam i) ^ m • u i := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', toEuclideanLin_mul, LinearMap.comp_apply, ihm, map_smul,
        huA i, smul_smul, mul_comm ((lam i) ^ m) _, ← pow_succ']
  have hsum_A : (∑ r : Fin s, c r • A ^ r.1).toEuclideanLin (u i) = p.eval (lam i) • u i := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    have hterm : ∀ r : Fin s, c r • (A ^ r.1).toEuclideanLin (u i) = (c r * (lam i) ^ r.1) • u i := by
      intro r
      rw [hpow r.1, smul_smul]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.sum_smul]
    congr 1
    rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun r => p.coeff r * (lam i) ^ r) s]
    symm
    refine Finset.sum_subset (Finset.range_mono hp_deg) fun r hr_s hr_p => ?_
    have hr_gt : p.natDegree < r := by
      have := Finset.mem_range.not.mp hr_p
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr_gt, zero_mul]
  rw [huAstar i, ← hpeval, ← hsum_A]

/-- **Faber–Manteuffel (1984) Characterization Theorem (`faberManteuffel_short_recurrence_iff`):**
For every `A : Matrix (Fin n) (Fin n) ℂ` and every recurrence bound `1 ≤ s`, the following three
conditions are equivalent:
1. Universal short-term Krylov adjoint inclusion: `∀ v, Aᴴ v ∈ K_s(A, v)`.
2. Global operator adjoint span: `Aᴴ ∈ span{I, A, …, A^{s-1}}`.
3. Normal spectral polynomial interpolation: `IsStarNormal A` and there exists a complex polynomial
   `p` of degree `< s` satisfying `p(μ) = star μ` for every `μ ∈ spectrum ℂ A`.
Furthermore, any of these implies `HasBandwidthArnoldi A s m` (every Arnoldi Hessenberg matrix has
upper bandwidth `< s`) for all `m : ℕ`. -/
theorem faberManteuffel_short_recurrence_iff {n s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (HasShortKrylovAdjoint A s ↔ IsAdjointInKrylovSpan A s) ∧
      (IsAdjointInKrylovSpan A s ↔
        IsStarNormal A ∧
          ∃ p : ℂ[X], p.natDegree < s ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ) := by
  have h12 : HasShortKrylovAdjoint A s →
      IsStarNormal A ∧
        ∃ p : ℂ[X], p.natDegree < s ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ := by
    intro hshort
    obtain ⟨u, lam, hu_ortho, huA, huAstar, hnorm⟩ :=
      orthonormal_eigenbasis_of_shortKrylovAdjoint hs hshort
    obtain ⟨p, hp_deg, hp_spec⟩ :=
      exists_poly_interpolating_star_of_eigenbasis hs hu_ortho huA huAstar hshort
    exact ⟨hnorm, p, hp_deg, hp_spec⟩
  have h23 : (IsStarNormal A ∧
      ∃ p : ℂ[X], p.natDegree < s ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = star μ) →
      IsAdjointInKrylovSpan A s := by
    rintro ⟨hnorm, p, hp_deg, hp_spec⟩
    exact adjoint_in_span_of_starNormal_poly hs hnorm hp_deg hp_spec
  have h31 : IsAdjointInKrylovSpan A s → HasShortKrylovAdjoint A s :=
    fun h => (hasBandwidthArnoldi_of_adjoint_in_span h).2.1
  exact ⟨⟨fun h => h23 (h12 h), h31⟩,
    ⟨fun h => h12 (h31 h), h23⟩⟩

/-- **Faber–Manteuffel `(s = 2)` Three-Term Recurrence Theorem (`faberManteuffel_three_term_iff_rotated_hermitian`):**
A matrix `A : Matrix (Fin n) (Fin n) ℂ` admits a universal three-term orthogonal Krylov recurrence
(`HasShortKrylovAdjoint A 2`, equivalently `Aᴴ ∈ span{I, A}`) if and only if `A` is a rotated-and-shifted
Hermitian matrix (`∃ u z₀ : ℂ, ‖u‖ = 1 ∧ ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
A = u • H + z₀ • 1`). -/
theorem faberManteuffel_three_term_iff_rotated_hermitian {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HasShortKrylovAdjoint A 2 ↔
      ∃ (u z₀ : ℂ) (H : Matrix (Fin n) (Fin n) ℂ),
        ‖u‖ = 1 ∧ H.IsHermitian ∧ A = u • H + z₀ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro hshort
    obtain ⟨u, lam, hu_ortho, huA, huAstar, hnorm⟩ :=
      orthonormal_eigenbasis_of_shortKrylovAdjoint (by omega) hshort
    have hpoly := ((faberManteuffel_short_recurrence_iff (by omega) A).1.mp hshort)
    obtain ⟨p, hp_deg, hp_spec⟩ :=
      ((faberManteuffel_short_recurrence_iff (by omega) A).2.mp hpoly).2
    have hspec := spectrum_eq_range_of_eigenbasis hu_ortho huA
    have hp_lin : ∀ μ : ℂ, p.eval μ = p.coeff 0 + p.coeff 1 * μ := by
      intro μ
      rw [Polynomial.eval_eq_sum_range]
      have h2 : p.natDegree + 1 ≤ 2 := hp_deg
      rw [Finset.sum_subset (Finset.range_mono h2) (fun r hr hnot => by
        have hgt : p.natDegree < r := by
          have := Finset.mem_range.not.mp hnot
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul])]
      simp [Finset.sum_range_succ, mul_comm]
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
    have hspan : Submodule.span ℂ (Set.range u) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hu_ortho.linearIndependent).trans (by simp [hfin]))
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨1, 0, 0, by simp, Matrix.isHermitian_zero, ?_⟩
      ext i; exact Fin.elim0 i
    have hne : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    by_cases hconst : ∀ i j : Fin n, lam i = lam j
    · obtain ⟨i₀⟩ := hne
      refine ⟨1, lam i₀, 0, by simp, Matrix.isHermitian_zero, ?_⟩
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext_on_range hspan fun i => ?_
      simp [huA i, hconst i i₀]
    · push Not at hconst
      rcases hconst with ⟨i₀, j₀, hne_eig⟩
      let w : ℂ := lam i₀ - lam j₀
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne_eig
      have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u0 : ℂ := w / (‖w‖ : ℂ)
      have hu0_norm : ‖u0‖ = 1 := by
        dsimp [u0]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hwn_pos.ne']
      have hu0_star : star u0 = u0⁻¹ := by
        have hmul : u0 * star u0 = 1 := by
          change u0 * (starRingEnd ℂ) u0 = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu0_norm]
          norm_num
        exact eq_inv_of_mul_eq_one_right hmul
      have hi_star : star (lam i₀) = p.coeff 0 + p.coeff 1 * lam i₀ := by
        rw [← hp_lin, hp_spec (lam i₀) (by rw [hspec]; exact ⟨i₀, rfl⟩)]
      have hj_star : star (lam j₀) = p.coeff 0 + p.coeff 1 * lam j₀ := by
        rw [← hp_lin, hp_spec (lam j₀) (by rw [hspec]; exact ⟨j₀, rfl⟩)]
      have hw_star : star w = p.coeff 1 * w := by
        calc star w = star (lam i₀) - star (lam j₀) := star_sub _ _
          _ = p.coeff 1 * w := by rw [hi_star, hj_star]; dsimp [w]; ring
      have hbeta : p.coeff 1 = (u0⁻¹) ^ 2 := by
        have h1 : star u0 = p.coeff 1 * u0 := by
          calc star u0 = star w / star (↑‖w‖ : ℂ) := star_div₀ w (↑‖w‖ : ℂ)
            _ = (p.coeff 1 * w) / (↑‖w‖ : ℂ) := by
              rw [hw_star, RCLike.star_def, Complex.conj_ofReal]
            _ = p.coeff 1 * u0 := by dsimp [u0]; ring
        rw [hu0_star] at h1
        have hu0_ne : u0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu0_norm]; norm_num)
        calc p.coeff 1 = (p.coeff 1 * u0) * u0⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0_ne, mul_one]
          _ = u0⁻¹ * u0⁻¹ := by rw [← h1]
          _ = (u0⁻¹) ^ 2 := (sq u0⁻¹).symm
      have hu0_ne : u0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu0_norm]; norm_num)
      let H : Matrix (Fin n) (Fin n) ℂ := u0⁻¹ • (A - lam i₀ • (1 : Matrix (Fin n) (Fin n) ℂ))
      have hH_herm : H.IsHermitian := by
        have hHeig : ∀ k : Fin n, star (u0⁻¹ * (lam k - lam i₀)) = u0⁻¹ * (lam k - lam i₀) := by
          intro k
          have hk_star : star (lam k) = p.coeff 0 + p.coeff 1 * lam k := by
            rw [← hp_lin, hp_spec (lam k) (by rw [hspec]; exact ⟨k, rfl⟩)]
          have hsub_star : star (lam k - lam i₀) = p.coeff 1 * (lam k - lam i₀) := by
            rw [star_sub, hk_star, hi_star]
            ring
          calc star (u0⁻¹ * (lam k - lam i₀))
              = star (lam k - lam i₀) * star u0⁻¹ := by rw [star_mul, mul_comm]
            _ = (u0⁻¹) ^ 2 * (lam k - lam i₀) * u0 := by
                rw [hsub_star, hbeta, star_inv₀, hu0_star, inv_inv]
            _ = u0⁻¹ * (lam k - lam i₀) := by
                rw [sq]
                field_simp [hu0_ne]
        have hHeq : Hᴴ = H := by
          apply Matrix.toEuclideanLin.injective
          refine LinearMap.ext_on_range hspan fun k => ?_
          have hHk : H.toEuclideanLin (u k) = (u0⁻¹ * (lam k - lam i₀)) • u k := by
            simp [H, map_sub, map_smul, huA k]
            module
          have hHstark : Hᴴ.toEuclideanLin (u k) = star (u0⁻¹ * (lam k - lam i₀)) • u k := by
            have hHstar_def : Hᴴ = star u0⁻¹ • (Aᴴ - star (lam i₀) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
              simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
            rw [hHstar_def]
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              toEuclideanLin_one, LinearMap.id_apply, huAstar k]
            rw [← sub_smul, smul_smul, star_mul, ← star_sub, mul_comm]
          rw [hHstark, hHeig k, hHk]
        exact hHeq
      refine ⟨u0, lam i₀, H, hu0_norm, hH_herm, ?_⟩
      dsimp [H]
      rw [smul_smul, mul_inv_cancel₀ hu0_ne, one_smul, sub_add_cancel]
  · rintro ⟨u0, z0, H, hu0_norm, hH_herm, rfl⟩
    have hu0_ne : u0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu0_norm]; norm_num)
    have hu0_star : star u0 = u0⁻¹ := by
      have hmul : u0 * star u0 = 1 := by
        change u0 * (starRingEnd ℂ) u0 = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu0_norm]
        norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hHstar : Hᴴ = H := hH_herm
    have hAstar : (u0 • H + z0 • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
        (star z0 - (u0⁻¹) ^ 2 * z0) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          (u0⁻¹) ^ 2 • (u0 • H + z0 • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hHstar, hu0_star]
      rw [smul_add, smul_smul, smul_smul, show (u0⁻¹) ^ 2 * u0 = u0⁻¹ by
        rw [sq, mul_assoc, inv_mul_cancel₀ hu0_ne, mul_one]]
      module
    refine (faberManteuffel_short_recurrence_iff (by omega) _).1.mpr ?_
    refine ⟨![star z0 - (u0⁻¹) ^ 2 * z0, (u0⁻¹) ^ 2], ?_⟩
    rw [Fin.sum_univ_two]
    simp [hAstar, pow_zero, pow_one]

/-- **Faber–Manteuffel Obstruction Witnesses:**
1. The non-normal `2 × 2` Jordan shear matrix `J₂ = !![1, 1; 0, 1]` fails `HasShortKrylovAdjoint J₂ s`
   for EVERY `s : ℕ` (including `s = 2` and arbitrary `s ≥ 1`).
2. The normal unitary `3 × 3` cyclic permutation matrix `P₃` (`IsStarNormal P₃`, `P₃ᴴ * P₃ = 1`)
   satisfies `P₃ᴴ = P₃²`, yet fails `HasShortKrylovAdjoint P₃ 2` (it has `d = 3 > s = 2`
   non-collinear eigenvalues `1, ω, ω²` and requires a `4`-term / `s = 3` recurrence). -/
theorem faberManteuffel_obstruction_witnesses :
    (let J₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
     ¬ IsStarNormal J₂ ∧ ∀ s : ℕ, ¬ HasShortKrylovAdjoint J₂ s) ∧
    (let P₃ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
     IsStarNormal P₃ ∧ P₃ᴴ * P₃ = 1 ∧
       ¬ HasShortKrylovAdjoint P₃ 2 ∧ HasShortKrylovAdjoint P₃ 3) := by
  refine ⟨?_, ?_⟩
  · intro J₂
    have hnot_norm : ¬ IsStarNormal J₂ := by
      intro h
      have h00 := congrFun (congrFun h.star_comm_self 0) 0
      simp [J₂, Matrix.mul_apply] at h00
    refine ⟨hnot_norm, fun s hshort => ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hv := hshort (EuclideanSpace.single 0 1)
      rw [krylovSubspace_zero, Submodule.mem_bot] at hv
      have h1 := congrFun (congrArg WithLp.ofLp hv) 1
      simp [J₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h1
    · rcases orthonormal_eigenbasis_of_shortKrylovAdjoint hs hshort with ⟨_, _, _, _, _, hnorm⟩
      exact hnot_norm hnorm
  · intro P₃
    have hunit : P₃ᴴ * P₃ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P₃, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    have hcomm : P₃ᴴ * P₃ = P₃ * P₃ᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P₃, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    have hnorm : IsStarNormal P₃ := (isStarNormal_iff_mul_comm P₃).mpr hcomm
    have hP3_sq : P₃ᴴ = P₃ ^ 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P₃, sq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    have h3 : HasShortKrylovAdjoint P₃ 3 := by
      refine (faberManteuffel_short_recurrence_iff (by omega) P₃).1.mpr ?_
      refine ⟨![0, 0, 1], ?_⟩
      rw [Fin.sum_univ_three]
      simp [hP3_sq]
    have hnot2 : ¬ HasShortKrylovAdjoint P₃ 2 := by
      intro h2
      let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
      obtain ⟨c, hc⟩ := (mem_krylovSubspace_iff_exists_coeffs P₃ e0 2 _).mp (h2 e0)
      have h2_coord := congrFun (congrArg WithLp.ofLp hc) 2
      simp [P₃, e0, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.conjTranspose_apply, EuclideanSpace.single] at h2_coord
    exact ⟨hnorm, hunit, hnot2, h3⟩

end FaberManteuffel

/-! ## Section 3: Nachtigal–Reddy–Trefethen (1992) Separation (`GMRES` vs. `CGNR` vs. `CGS`) -/

section NRT92

/-- Real order-`k` Krylov subspace `K_k(A, v) = span_ℝ { A^j v | j < k }` inside
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def krylovSubspaceReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin k => (A ^ j.1).toEuclideanLin v)

/-- Order-`0` real Krylov subspace is `⊥`. -/
theorem krylovSubspaceReal_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : krylovSubspaceReal A v 0 = ⊥ := by
  simp [krylovSubspaceReal, Set.range_eq_empty]

/-- Monotonicity of `krylovSubspaceReal` in `k`. -/
theorem krylovSubspaceReal_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {k m : ℕ} (hkm : k ≤ m) :
    krylovSubspaceReal A v k ≤ krylovSubspaceReal A v m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hkm⟩, rfl⟩

/-- `k`-th `GMRES` minimal-residual iterate `x_k ∈ x₀ + K_k(A, b - A x₀)` for invertible real
matrices `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def gmresIterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let r₀ := b - A.toEuclideanLin x₀
  x₀ + A⁻¹.toEuclideanLin
    (((krylovSubspaceReal A r₀ k).map A.toEuclideanLin).starProjection r₀)

/-- `0`-th `GMRES` iterate equals `x₀`. -/
theorem gmresIterate_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : gmresIterate A b x₀ 0 = x₀ := by
  simp [gmresIterate, krylovSubspaceReal_zero]

private lemma inv_toEuclideanLin_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

/-- When `IsUnit A`, `gmresIterate A b x₀ k` minimizes `‖b - A x‖` over `x₀ + K_k(A, r₀)`. -/
theorem isLeast_norm_sub_gmresIterate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      x - x₀ ∈ krylovSubspaceReal A r₀ k ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (gmresIterate A b x₀ k)‖ := by
  intro r₀
  let W := (krylovSubspaceReal A r₀ k).map A.toEuclideanLin
  have hx_mem : gmresIterate A b x₀ k - x₀ ∈ krylovSubspaceReal A r₀ k := by
    rw [gmresIterate, add_sub_cancel_left]
    rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem W r₀) with ⟨u, hu, hu_eq⟩
    have heq : A⁻¹.toEuclideanLin (W.starProjection r₀) = u := by
      rw [← hu_eq, (inv_toEuclideanLin_real hA u).1]
    exact heq ▸ hu
  have hres_gmres : b - A.toEuclideanLin (gmresIterate A b x₀ k) = r₀ - W.starProjection r₀ := by
    rw [gmresIterate, map_add, (inv_toEuclideanLin_real hA (W.starProjection r₀)).2]
    simp only [r₀]
    abel
  refine ⟨⟨gmresIterate A b x₀ k, hx_mem, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have horth : ⟪r₀ - W.starProjection r₀, W.starProjection r₀ - A.toEuclideanLin (x - x₀)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero r₀ _
      (Submodule.sub_mem W (Submodule.starProjection_apply_mem W r₀) (Submodule.mem_map_of_mem hx))
  have hpyth : ‖r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 =
      ‖r₀ - W.starProjection r₀‖ ^ 2 + ‖W.starProjection r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 := by
    rw [show r₀ - A.toEuclideanLin (x - x₀) =
        (r₀ - W.starProjection r₀) + (W.starProjection r₀ - A.toEuclideanLin (x - x₀)) by abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [hres_gmres, show b - A.toEuclideanLin x = r₀ - A.toEuclideanLin (x - x₀) by
      rw [map_sub]; simp only [r₀]; abel,
    ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (r₀ - A.toEuclideanLin (x - x₀)))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Monotonicity of `GMRES` residual norms: `k ≤ m → ‖r_m‖ ≤ ‖r_k‖`. -/
theorem gmresResidual_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k m : ℕ} (hkm : k ≤ m) :
    ‖b - A.toEuclideanLin (gmresIterate A b x₀ m)‖ ≤
      ‖b - A.toEuclideanLin (gmresIterate A b x₀ k)‖ := by
  have hk_least := isLeast_norm_sub_gmresIterate hA b x₀ k
  have hm_least := isLeast_norm_sub_gmresIterate hA b x₀ m
  rcases hm_least.1 with ⟨xm, hxm_mem, hxm_eq⟩
  rcases hk_least.1 with ⟨xk, hxk_mem, hxk_eq⟩
  have hxk_in_m : xk - x₀ ∈ krylovSubspaceReal A (b - A.toEuclideanLin x₀) m :=
    krylovSubspaceReal_mono A _ hkm hxk_mem
  rw [hxk_eq]
  exact hm_least.2 ⟨xk, hxk_in_m, rfl⟩

/-- If an annihilating polynomial `p` of degree `≤ k` satisfies `p.eval 0 = 1` and
`(aeval A p).toEuclideanLin r₀ = 0`, then `GMRES` terminates cleanly by step `k`. -/
theorem gmresResidual_eq_zero_of_annihilating_poly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k) (hp0 : p.eval 0 = 1)
    (hann : (Polynomial.aeval A p).toEuclideanLin (b - A.toEuclideanLin x₀) = 0) :
    ‖b - A.toEuclideanLin (gmresIterate A b x₀ k)‖ = 0 := by
  let r₀ := b - A.toEuclideanLin x₀
  let q : ℝ[X] := ∑ j ∈ Finset.range k, Polynomial.C (-p.coeff (j + 1)) * Polynomial.X ^ j
  have hdecomp : p = 1 - Polynomial.X * q := by
    ext j
    cases j with
    | zero =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_mul_zero,
        sub_zero]
      rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    | succ m =>
      by_cases hm : m < k
      · simp [q, Polynomial.coeff_one, Polynomial.coeff_X_mul, hm]
      · have hgt : p.natDegree < m + 1 := by omega
        simp [q, Polynomial.coeff_one, Polynomial.coeff_X_mul, hm,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  let u : EuclideanSpace ℝ (Fin n) := (Polynomial.aeval A q).toEuclideanLin r₀
  have hu_mem : u ∈ krylovSubspaceReal A r₀ k := by
    dsimp [u, q]
    simp only [map_sum, map_mul, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      map_pow, Polynomial.aeval_X, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
  have hres_u : b - A.toEuclideanLin (x₀ + u) = 0 := by
    have hp_apply : (Polynomial.aeval A (1 - Polynomial.X * q)).toEuclideanLin r₀ =
        r₀ - A.toEuclideanLin u := by
      simp only [u, map_sub, map_one, map_mul, Polynomial.aeval_X, LinearMap.sub_apply,
        toEuclideanLin_one, toEuclideanLin_mul]
      simp
    rw [← hdecomp] at hp_apply
    have h0 : r₀ - A.toEuclideanLin u = 0 := hp_apply.symm.trans hann
    rw [map_add]
    simpa [r₀, sub_add_eq_sub_sub] using h0
  have hle := (isLeast_norm_sub_gmresIterate hA b x₀ k).2
    ⟨x₀ + u, by simpa using hu_mem, rfl⟩
  rw [hres_u, norm_zero] at hle
  exact le_antisymm hle (norm_nonneg _)

/-- State tuple `(x, r, q, d)` for `CGNR` (`CGLS`/`CGNE`) on `A x = b` over `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure CGNRState (n : ℕ) where
  -- Current iterate in domain.
  x : EuclideanSpace ℝ (Fin n)
  -- Current residual `b - A x`.
  r : EuclideanSpace ℝ (Fin n)
  -- Normal residual `Aᵀ r`.
  q : EuclideanSpace ℝ (Fin n)
  -- Conjugate search direction.
  d : EuclideanSpace ℝ (Fin n)

/-- Initial `CGNR` state at `x₀`: `r₀ = b - A x₀`, `d₀ = q₀ = Aᵀ r₀`. -/
noncomputable def cgnrInit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : CGNRState n :=
  let r₀ := b - A.toEuclideanLin x₀
  let q₀ := Aᵀ.toEuclideanLin r₀
  ⟨x₀, r₀, q₀, q₀⟩

/-- One step of `CGNR` (Hestenes–Stiefel CG on the normal equations `Aᵀ A x = Aᵀ b`). -/
noncomputable def cgnrStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (st : CGNRState n) : CGNRState n :=
  if st.q = 0 ∨ A.toEuclideanLin st.d = 0 then st
  else
    let ad := A.toEuclideanLin st.d
    let α := ‖st.q‖ ^ 2 / ‖ad‖ ^ 2
    let x' := st.x + α • st.d
    let r' := st.r - α • ad
    let q' := Aᵀ.toEuclideanLin r'
    let β := ‖q'‖ ^ 2 / ‖st.q‖ ^ 2
    let d' := q' + β • st.d
    ⟨x', r', q', d'⟩

/-- `k`-th `CGNR` state starting from `x₀`. -/
noncomputable def cgnrIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → CGNRState n
  | 0 => cgnrInit A b x₀
  | k + 1 => cgnrStep A (cgnrIter A b x₀ k)

/-- `CGNR` residual invariant: `(cgnrIter A b x₀ k).r = b - A.toEuclideanLin (cgnrIter A b x₀ k).x`
and `(cgnrIter A b x₀ k).q = Aᵀ.toEuclideanLin (cgnrIter A b x₀ k).r`. -/
theorem cgnrIter_invariants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (cgnrIter A b x₀ k).r = b - A.toEuclideanLin (cgnrIter A b x₀ k).x ∧
      (cgnrIter A b x₀ k).q = Aᵀ.toEuclideanLin (cgnrIter A b x₀ k).r := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    dsimp [cgnrIter, cgnrStep]
    split_ifs with h
    · exact ih
    · refine ⟨?_, rfl⟩
      rw [ih.1, map_add, map_smul]
      abel

/-- `CGNR` search-direction Krylov invariant: `(cgnrIter A b x₀ k).x - x₀` lies in
`krylovSubspaceReal (Aᵀ * A) (Aᵀ (b - A x₀)) k`. -/
theorem cgnrIter_sub_mem_normalKrylov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let q₀ := Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)
    (cgnrIter A b x₀ k).x - x₀ ∈ krylovSubspaceReal (Aᵀ * A) q₀ k ∧
      (cgnrIter A b x₀ k).d ∈ krylovSubspaceReal (Aᵀ * A) q₀ (k + 1) := by
  intro q₀
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [cgnrIter, cgnrInit, krylovSubspaceReal_zero]
    · exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, by simp [cgnrIter, cgnrInit, q₀]⟩
  | succ k ih =>
    dsimp [cgnrIter, cgnrStep]
    split_ifs with h
    · exact ⟨krylovSubspaceReal_mono (Aᵀ * A) q₀ (Nat.le_succ k) ih.1,
        krylovSubspaceReal_mono (Aᵀ * A) q₀ (Nat.le_succ (k + 1)) ih.2⟩
    · have hx' : (cgnrIter A b x₀ k).x +
          (‖(cgnrIter A b x₀ k).q‖ ^ 2 / ‖A.toEuclideanLin (cgnrIter A b x₀ k).d‖ ^ 2) •
            (cgnrIter A b x₀ k).d - x₀ ∈ krylovSubspaceReal (Aᵀ * A) q₀ (k + 1) := by
        rw [add_sub_right_comm]
        exact Submodule.add_mem _ (krylovSubspaceReal_mono (Aᵀ * A) q₀ (Nat.le_succ k) ih.1)
          (Submodule.smul_mem _ _ ih.2)
      have hq' : Aᵀ.toEuclideanLin ((cgnrIter A b x₀ k).r -
          (‖(cgnrIter A b x₀ k).q‖ ^ 2 / ‖A.toEuclideanLin (cgnrIter A b x₀ k).d‖ ^ 2) •
            A.toEuclideanLin (cgnrIter A b x₀ k).d) ∈
          krylovSubspaceReal (Aᵀ * A) q₀ (k + 2) := by
        have hstep_q : Aᵀ.toEuclideanLin ((cgnrIter A b x₀ k).r -
            (‖(cgnrIter A b x₀ k).q‖ ^ 2 / ‖A.toEuclideanLin (cgnrIter A b x₀ k).d‖ ^ 2) •
              A.toEuclideanLin (cgnrIter A b x₀ k).d) =
            (cgnrIter A b x₀ k).q -
              (‖(cgnrIter A b x₀ k).q‖ ^ 2 / ‖A.toEuclideanLin (cgnrIter A b x₀ k).d‖ ^ 2) •
                (Aᵀ * A).toEuclideanLin (cgnrIter A b x₀ k).d := by
          rw [map_sub, map_smul, (cgnrIter_invariants A b x₀ k).2, toEuclideanLin_mul,
            LinearMap.comp_apply]
        have hq_mem : (cgnrIter A b x₀ k).q ∈ krylovSubspaceReal (Aᵀ * A) q₀ (k + 1) := by
          rw [(cgnrIter_invariants A b x₀ k).2, (cgnrIter_invariants A b x₀ k).1, map_sub]
          have hsub : q₀ - (Aᵀ * A).toEuclideanLin ((cgnrIter A b x₀ k).x - x₀) =
              Aᵀ.toEuclideanLin (b - A.toEuclideanLin (cgnrIter A b x₀ k).x) := by
            simp only [q₀, map_sub, toEuclideanLin_mul, LinearMap.comp_apply]
            abel
          rw [← map_sub, ← hsub]
          refine Submodule.sub_mem _
            (Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ k⟩, by simp⟩) ?_
          have hmap_x : ∀ y ∈ krylovSubspaceReal (Aᵀ * A) q₀ k,
              (Aᵀ * A).toEuclideanLin y ∈ krylovSubspaceReal (Aᵀ * A) q₀ (k + 1) := by
            intro y hy
            rw [krylovSubspaceReal, Submodule.mem_span_range_iff_exists_fun] at hy
            rcases hy with ⟨c, hc⟩
            rw [← hc, map_sum]
            refine Submodule.sum_mem _ fun j _ => ?_
            rw [LinearMap.map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← pow_succ']
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rfl⟩)
          exact hmap_x _ ih.1
        have hAd_mem : (Aᵀ * A).toEuclideanLin (cgnrIter A b x₀ k).d ∈
            krylovSubspaceReal (Aᵀ * A) q₀ (k + 2) := by
          have hy := ih.2
          rw [krylovSubspaceReal, Submodule.mem_span_range_iff_exists_fun] at hy
          rcases hy with ⟨c, hc⟩
          rw [← hc, map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [LinearMap.map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← pow_succ']
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rfl⟩)
        rw [hstep_q]
        exact Submodule.sub_mem _
          (krylovSubspaceReal_mono (Aᵀ * A) q₀ (Nat.le_succ (k + 1)) hq_mem)
          (Submodule.smul_mem _ _ hAd_mem)
      refine ⟨hx', Submodule.add_mem _ hq'
        (Submodule.smul_mem _ _ (krylovSubspaceReal_mono (Aᵀ * A) q₀ (Nat.le_succ (k + 1)) ih.2))⟩

/-- Any orthogonal matrix `Aᵀ * A = 1` (with `A * Aᵀ = 1`) is solved by `CGNR` in at most `1` step. -/
theorem cgnrIter_one_step_of_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAt : A * Aᵀ = 1) (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (cgnrIter A b x₀ 1).r = 0 := by
  dsimp [cgnrIter, cgnrStep, cgnrInit]
  let r₀ := b - A.toEuclideanLin x₀
  let q₀ := Aᵀ.toEuclideanLin r₀
  change (if q₀ = 0 ∨ A.toEuclideanLin q₀ = 0 then
    ({ x := x₀, r := r₀, q := q₀, d := q₀ } : CGNRState n)
    else
      let ad := A.toEuclideanLin q₀
      let α := ‖q₀‖ ^ 2 / ‖ad‖ ^ 2
      let x' := x₀ + α • q₀
      let r' := r₀ - α • ad
      let q' := Aᵀ.toEuclideanLin r'
      let β := ‖q'‖ ^ 2 / ‖q₀‖ ^ 2
      let d' := q' + β • q₀
      ⟨x', r', q', d'⟩).r = 0
  have hAq : A.toEuclideanLin q₀ = r₀ := by
    rw [show q₀ = Aᵀ.toEuclideanLin r₀ from rfl, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
      hAAt, toEuclideanLin_one, LinearMap.id_apply]
  split_ifs with h0
  · rcases h0 with hq0 | hAq0
    · have := congrArg A.toEuclideanLin hq0
      simpa [hAq] using this
    · simpa [hAq] using hAq0
  · have hq_norm : ‖q₀‖ ^ 2 = ‖r₀‖ ^ 2 := by
      have hsq : ‖q₀‖ ^ 2 = ⟪q₀, q₀⟫_ℝ := (real_inner_self_eq_norm_sq q₀).symm
      have hsq2 : ‖r₀‖ ^ 2 = ⟪r₀, r₀⟫_ℝ := (real_inner_self_eq_norm_sq r₀).symm
      rw [hsq, hsq2]
      have hadj : ⟪Aᵀ.toEuclideanLin r₀, q₀⟫_ℝ = ⟪r₀, A.toEuclideanLin q₀⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      change ⟪Aᵀ.toEuclideanLin r₀, q₀⟫_ℝ = ⟪r₀, r₀⟫_ℝ
      rw [hadj, hAq]
    have hα : ‖q₀‖ ^ 2 / ‖A.toEuclideanLin q₀‖ ^ 2 = 1 := by
      rw [hAq, hq_norm, div_self]
      intro h
      have hr0 : r₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      apply h0
      right
      rw [hAq, hr0]
    dsimp only
    rw [hα, hAq, one_smul, sub_self]

/-- Squared-polynomial `CGS` residual vector `p(A)^2 r₀` for residual polynomial `p`. -/
noncomputable def cgsResidualPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X])
    (r₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Polynomial.aeval A (p ^ 2)).toEuclideanLin r₀

/-- Standard `BiCG` / `CGS` step-`0` pivot denominator `⟪r̃₀, A r₀⟫_ℝ`. -/
noncomputable def bicgPivot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r_tilde r₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪r_tilde, A.toEuclideanLin r₀⟫_ℝ

/-- `n × n` cyclic shift permutation matrix `S_n` mapping `e_j ↦ e_{(j + 1) % n}`. -/
def cyclicShiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.1 = (j.1 + 1) % n then 1 else 0

private lemma cyclicShiftMat_orthogonal (n : ℕ) :
    cyclicShiftMat n * (cyclicShiftMat n)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicShiftMat, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Fin.elim0 i
    let j0 : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
    rw [Finset.sum_eq_single j0]
    · have hj0 : ((j0.1 + 1) % n) = i.1 := by
        dsimp [j0]
        rw [Nat.mod_add_mod, show i.1 + n - 1 + 1 = i.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      simp [hj0]
    · intro k _ hk
      have hne : i.1 ≠ (k.1 + 1) % n := by
        intro heq
        apply hk
        apply Fin.ext
        dsimp [j0]
        have hk1 : (k.1 + 1) % n = i.1 := heq.symm
        have hk_mod : k.1 = (k.1 + n) % n := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        have hsub : (k.1 + 1 + n - 1) % n = (i.1 + n - 1) % n := by
          have : ((k.1 + 1) % n + n - 1) % n = (i.1 + n - 1) % n := by rw [hk1]
          rw [← this]
          by_cases hk0 : k.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hk0]
          · have hge : k.1 + 1 = n := by omega
            have hi0 : i.1 = 0 := by rw [← hk1, hge, Nat.mod_self]
            have hleft : (k.1 + 1 + n - 1) % n = n - 1 := by
              rw [show k.1 + 1 + n - 1 = (n - 1) + n by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)
            have hright : ((k.1 + 1) % n + n - 1) % n = n - 1 := by
              rw [hge, Nat.mod_self, zero_add]
              exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)
            rw [hleft, hright]
        calc k.1 = (k.1 + n) % n := hk_mod
          _ = (k.1 + 1 + n - 1) % n := by congr 1; omega
          _ = (i.1 + n - 1) % n := hsub
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i.1 = (k.1 + 1) % n
    · have h2 : j.1 ≠ (k.1 + 1) % n := fun h => hij (Fin.ext (h1.trans h.symm))
      simp [h1, h2]
    · simp [h1]

private lemma cyclicShiftMat_pow_single {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (cyclicShiftMat n ^ j).toEuclideanLin (EuclideanSpace.single ⟨0, hn⟩ 1) =
      EuclideanSpace.single ⟨j % n, Nat.mod_lt j hn⟩ 1 := by
  induction j with
  | zero =>
    simp [Nat.zero_mod]
  | succ j ih =>
    rw [pow_succ', toEuclideanLin_mul, LinearMap.comp_apply, ih]
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.ofLp_single]
    rw [Finset.sum_eq_single ⟨j % n, Nat.mod_lt j hn⟩]
    · simp only [cyclicShiftMat, Matrix.of_apply, Pi.single_apply]
      rw [Nat.mod_add_mod]
      by_cases hi : i.1 = (j + 1) % n
      · have hi_eq : (⟨(j + 1) % n, Nat.mod_lt (j + 1) hn⟩ : Fin n) = i := Fin.ext hi.symm
        simp [hi, hi_eq]
      · have hi_ne : (⟨(j + 1) % n, Nat.mod_lt (j + 1) hn⟩ : Fin n) ≠ i := fun h =>
          hi (congrArg Fin.val h).symm
        simp [hi, hi_ne.symm]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `3 × 3` parameterized rank-1 update `I + u vᵀ` with `u = (c, 1, 0)`, `v = (0, 1, d)` (`vᵀ u = 1`),
having minimal polynomial dividing `(X - 1)(X - 2)` and arbitrarily ill-conditioned singular values. -/
def nrtRankOneMat (c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) +
      (if i = 0 then c else if i = 1 then 1 else 0) *
      (if j = 0 then 0 else if j = 1 then 1 else d)

private lemma nrtRankOneMat_isUnit (c d : ℝ) : IsUnit (nrtRankOneMat c d) := by
  have hdet : (nrtRankOneMat c d).det = 2 := by
    rw [Matrix.det_fin_three]
    simp [nrtRankOneMat]
    ring
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))

private lemma nrtRankOneMat_annihilates (c d : ℝ) :
    Polynomial.aeval (nrtRankOneMat c d)
      ((1 / 2 : ℝ) • (((1 : ℝ[X]) - Polynomial.X) * ((2 : ℝ[X]) - Polynomial.X))) = 0 := by
  have h2 : (2 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ => 2) := by
    ext i j
    rw [← one_add_one_eq_two, Matrix.add_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
      norm_num
    · simp [hij]
  have hquad :
      (1 - nrtRankOneMat c d) * (Matrix.diagonal (fun _ => (2 : ℝ)) - nrtRankOneMat c d) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, nrtRankOneMat, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  simp only [map_smul, map_mul, map_sub, map_one, map_ofNat, Polynomial.aeval_X, smul_eq_zero]
  right
  rw [h2]
  exact hquad

/-- **Nachtigal–Reddy–Trefethen (1992) Three-Way Solver Separation (`nrt92_three_way_solver_separation`):**
Formalizes the three-way irreducibility between `GMRES`, `CGNR`, and `CGS`/`BiCG`:
1. **`CGNR ≪ GMRES`:** For every dimension `n ≥ 2`, the cyclic shift `S_n` is solved by `CGNR` in
   `1` step (`r₁^{CGNR} = 0`), whereas `GMRES` stagnates at `‖r_k^{GMRES}‖ = 1` for all `k < n`.
2. **`GMRES ≪ CGNR`:** For every threshold `M : ℝ`, there exists an invertible `3 × 3` matrix `A`
   (`κ₂(A) ≥ M`) and vector `b` (`‖b‖ = 1`) such that `GMRES` finishes in `≤ 2` steps (`‖r₂^{GMRES}‖ = 0`)
   for *every* right-hand side `b'`, while `CGNR` has strictly positive step-`1` and step-`2` residuals
   (`‖r₁^{CGNR}‖ > 0` and `‖r₂^{CGNR}‖ > 0`, with `‖r₁^{CGNR}‖² ≥ M² / (M² + 1)`).
3. **`GMRES ≪ CGS/BiCG`:** `GMRES` residuals are monotonically nonincreasing (`‖r_k^{GMRES}‖ ≤ ‖r₀‖`),
   whereas squared-polynomial `CGS` suffers arbitrary overshoot `≥ M * ‖r₀‖` before termination, and
   `BiCG`/`CGS` hits exact denominator breakdown `bicgPivot = 0` on the orthogonal matrix `![![0, 1], ![-1, 0]]`. -/
theorem nrt92_three_way_solver_separation :
    -- (1) CGNR (1 step) beats GMRES (stagnates n - 1 steps):
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let S := cyclicShiftMat n
      let b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      IsUnit S ∧ S * Sᵀ = 1 ∧ (cgnrIter S b 0 1).r = 0 ∧
        ∀ k : ℕ, k < n → ‖b - S.toEuclideanLin (gmresIterate S b 0 k)‖ = 1) ∧
    -- (2) GMRES (2 steps) beats CGNR (nonzero residual at steps 1 & 2, κ₂(A) ≥ M):
    (∀ M : ℝ, 1 ≤ M →
      let A := nrtRankOneMat M 1
      let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      IsUnit A ∧ M ≤ ‖A‖ * ‖A⁻¹‖ ∧
        (∀ b' : EuclideanSpace ℝ (Fin 3),
          ‖b' - A.toEuclideanLin (gmresIterate A b' 0 2)‖ = 0) ∧
        ‖(cgnrIter A b 0 1).r‖ ^ 2 = (M ^ 2 + 1) / (M ^ 2 + 2) ∧
        0 < ‖(cgnrIter A b 0 2).r‖) ∧
    -- (3) GMRES monotonicity vs. CGS arbitrary overshoot & BiCG pivot breakdown:
    (∀ M : ℝ, 1 ≤ M →
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, M], ![0, 2]]
      let r₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      let p : ℝ[X] := 1 - Polynomial.X
      IsUnit A ∧ ‖r₀‖ = 1 ∧ p.natDegree ≤ 1 ∧ p.eval 0 = 1 ∧
        (∀ k : ℕ, ‖r₀ - Matrix.toEuclideanLin A (gmresIterate A r₀ 0 k)‖ ≤ ‖r₀‖) ∧
        M * ‖r₀‖ ≤ ‖cgsResidualPoly A p r₀‖) ∧
    (let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
     let r₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     IsUnit R ∧ R * Rᵀ = 1 ∧ bicgPivot R r₀ r₀ = 0 ∧ (cgnrIter R r₀ 0 1).r = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn S b
    have horth := cyclicShiftMat_orthogonal n
    have hS_unit : IsUnit S :=
      ⟨⟨S, Sᵀ, horth, mul_eq_one_comm.mp horth⟩, rfl⟩
    refine ⟨hS_unit, horth, cgnrIter_one_step_of_orthogonal horth b 0, fun k hk => ?_⟩
    let W := (krylovSubspaceReal S b k).map S.toEuclideanLin
    have hbw : ∀ w ∈ W, ⟪b, w⟫_ℝ = 0 := by
      intro w hw
      rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
      rw [krylovSubspaceReal, Submodule.mem_span_range_iff_exists_fun] at hu
      rcases hu with ⟨c, rfl⟩
      rw [map_sum, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, inner_smul_right, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
        ← pow_succ', cyclicShiftMat_pow_single (by omega) (j.1 + 1)]
      have hj1 : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.succ_lt_succ j.2) hk)
      have hne : (⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro heq
        have hv : (j.1 + 1) % n = 0 := congrArg Fin.val heq
        omega
      simp [b, EuclideanSpace.inner_single_left, hne]
    have hproj0 : W.starProjection b = 0 := by
      have horth_p : ⟪b - W.starProjection b, W.starProjection b⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero b _ (Submodule.starProjection_apply_mem W b)
      have hbp : ⟪b, W.starProjection b⟫_ℝ = 0 := hbw _ (Submodule.starProjection_apply_mem W b)
      rw [inner_sub_left, hbp, zero_sub, neg_eq_zero, inner_self_eq_zero] at horth_p
      exact horth_p
    have hres : b - S.toEuclideanLin (gmresIterate S b 0 k) = b - W.starProjection b := by
      rw [gmresIterate]
      simp only [map_zero, sub_zero, zero_add]
      rw [(inv_toEuclideanLin_real hS_unit _).2]
    rw [hres, hproj0, sub_zero]
    simp [b]
  · intro M hM A b
    have hA_unit := nrtRankOneMat_isUnit M 1
    let pAnn : ℝ[X] := (1 / 2 : ℝ) • (((1 : ℝ[X]) - Polynomial.X) * ((2 : ℝ[X]) - Polynomial.X))
    have hp_deg : pAnn.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : ((1 : ℝ[X]) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h2 : ((2 : ℝ[X]) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega
    have hp0 : pAnn.eval 0 = 1 := by simp [pAnn]
    have hgmres2 : ∀ b' : EuclideanSpace ℝ (Fin 3),
        ‖b' - A.toEuclideanLin (gmresIterate A b' 0 2)‖ = 0 := by
      intro b'
      refine gmresResidual_eq_zero_of_annihilating_poly hA_unit b' 0 hp_deg hp0 ?_
      have hann := nrtRankOneMat_annihilates M 1
      change (Polynomial.aeval A pAnn).toEuclideanLin _ = 0
      rw [hann]
      simp
    have hAnorm : M ≤ ‖A‖ := by
      have h1 : ‖A.toEuclideanLin (EuclideanSpace.single 2 1)‖ ≤ ‖A‖ *
          ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ :=
        Matrix.l2_opNorm_toEuclideanCLM A ▸
          (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single 2 1)
      have he2_norm : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
      rw [he2_norm, mul_one] at h1
      have hAe2_norm : M ≤ ‖A.toEuclideanLin (EuclideanSpace.single 2 1)‖ := by
        have hcomp : ‖(A.toEuclideanLin (EuclideanSpace.single 2 1)).ofLp 0‖ ≤
            ‖A.toEuclideanLin (EuclideanSpace.single 2 1)‖ :=
          PiLp.norm_apply_le _ 0
        have hv0 : (A.toEuclideanLin (EuclideanSpace.single 2 1)).ofLp 0 = M := by
          simp only [A, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
            PiLp.ofLp_single]
          norm_num [Pi.single_apply]
        rw [hv0, Real.norm_of_nonneg (by linarith)] at hcomp
        exact hcomp
      exact hAe2_norm.trans h1
    have hAinv_norm : 1 ≤ ‖A⁻¹‖ := by
      have hAx : A.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp only [A, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
            PiLp.ofLp_single, Pi.single_apply] <;> norm_num
      have hAinv0 : A⁻¹.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
        calc A⁻¹.toEuclideanLin (EuclideanSpace.single 0 1)
            = A⁻¹.toEuclideanLin (A.toEuclideanLin (EuclideanSpace.single 0 1)) := by rw [hAx]
          _ = EuclideanSpace.single 0 1 := (inv_toEuclideanLin_real hA_unit _).1
      have hle2 : ‖A⁻¹.toEuclideanLin (EuclideanSpace.single 0 1)‖ ≤
          ‖A⁻¹‖ * ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ :=
        Matrix.l2_opNorm_toEuclideanCLM A⁻¹ ▸
          (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A⁻¹).le_opNorm (EuclideanSpace.single 0 1)
      simpa [hAinv0] using hle2
    have hκ : M ≤ ‖A‖ * ‖A⁻¹‖ := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul hAnorm hAinv_norm zero_le_one (by linarith)
    have hq0 : Aᵀ.toEuclideanLin b = b := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp only [A, b, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, PiLp.ofLp_single, Pi.single_apply] <;> norm_num
    have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![M, 1, 1] := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp only [A, b, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
          PiLp.ofLp_single, Pi.single_apply] <;> norm_num
    have hcgnr1 : ‖(cgnrIter A b 0 1).r‖ ^ 2 = (M ^ 2 + 1) / (M ^ 2 + 2) := by
      have hq0_ne : b ≠ 0 := by
        intro h
        have h2 := congrFun (congrArg WithLp.ofLp h) 2
        simp [b] at h2
      have hAb_ne : A.toEuclideanLin b ≠ 0 := by
        intro h
        have h2 := congrFun (congrArg WithLp.ofLp h) 2
        simp [hAb] at h2
      have hb_norm : ‖b‖ ^ 2 = 1 := by simp [b]
      have hAb_norm : ‖A.toEuclideanLin b‖ ^ 2 = M ^ 2 + 2 := by
        rw [hAb, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]
        ring
      have hr1_eq : (cgnrIter A b 0 1).r =
          b - (1 / (M ^ 2 + 2)) • WithLp.toLp 2 ![M, 1, 1] := by
        dsimp [cgnrIter, cgnrStep, cgnrInit]
        simp only [map_zero, sub_zero, hq0]
        split_ifs with h0
        · exfalso
          rcases h0 with hb0 | hAb0
          · exact hq0_ne hb0
          · exact hAb_ne hAb0
        · rw [hAb, hb_norm]
          have hden : ‖WithLp.toLp 2 (![M, 1, 1] : Fin 3 → ℝ)‖ ^ 2 = M ^ 2 + 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_three]
            ring
          rw [hden]
      rw [hr1_eq, EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_three]
      have hpos : (M ^ 2 + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hcgnr2 : 0 < ‖(cgnrIter A b 0 2).r‖ := by
      refine norm_pos_iff.mpr fun hr2 => ?_
      have hinv2 := (cgnrIter_invariants A b 0 2).1
      rw [hr2] at hinv2
      have hAx2 : A.toEuclideanLin (cgnrIter A b 0 2).x = b := (sub_eq_zero.mp hinv2.symm).symm
      have hx2_mem := (cgnrIter_sub_mem_normalKrylov A b 0 2).1
      simp only [map_zero, sub_zero, hq0] at hx2_mem
      rw [krylovSubspaceReal, Submodule.mem_span_range_iff_exists_fun] at hx2_mem
      rcases hx2_mem with ⟨c, hc⟩
      have hq_eq : b = c 0 • (Aᵀ * A).toEuclideanLin b +
          c 1 • ((Aᵀ * A) ^ 2).toEuclideanLin b := by
        have hstep := congrArg Aᵀ.toEuclideanLin hAx2
        have hAtAb : Aᵀ.toEuclideanLin (A.toEuclideanLin b) = (Aᵀ * A).toEuclideanLin b := by
          rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
        have hAtA2 : Aᵀ.toEuclideanLin (A.toEuclideanLin ((Aᵀ * A).toEuclideanLin b)) =
            ((Aᵀ * A) ^ 2).toEuclideanLin b := by
          rw [sq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
            ← toEuclideanLin_mul, Matrix.mul_assoc]
        rw [hq0, ← hc, Fin.sum_univ_two, map_add, map_smul, map_smul, Fin.val_zero, Fin.val_one,
          pow_zero, pow_one, toEuclideanLin_one, LinearMap.id_apply, map_add, map_smul, map_smul,
          hAtAb, hAtA2] at hstep
        exact hstep.symm
      have hw1 : (Aᵀ * A).toEuclideanLin b = WithLp.toLp 2 ![M, M ^ 2 + 2, M ^ 2 + 2] := by
        rw [toEuclideanLin_mul, LinearMap.comp_apply, hAb]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp only [A, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_three] <;>
          norm_num <;> ring
      have hw2 : ((Aᵀ * A) ^ 2).toEuclideanLin b =
          WithLp.toLp 2 ![M * (2 * M ^ 2 + 5), M ^ 2 * (2 * M ^ 2 + 5) + 6 * M ^ 2 + 12,
            M ^ 2 * (2 * M ^ 2 + 5) + 4 * M ^ 2 + 8] := by
        have hw1b : (A * (Aᵀ * A)).toEuclideanLin b =
            WithLp.toLp 2 ![M * (2 * M ^ 2 + 5), 3 * M ^ 2 + 6, M ^ 2 + 2] := by
          rw [toEuclideanLin_mul, LinearMap.comp_apply, hw1]
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;>
            simp only [A, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three] <;>
            norm_num <;> ring
        have hstep2 : ((Aᵀ * A) * (Aᵀ * A)).toEuclideanLin b =
            Aᵀ.toEuclideanLin ((A * (Aᵀ * A)).toEuclideanLin b) := by
          rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
          congr 1
          simp only [Matrix.mul_assoc]
        rw [sq, hstep2, hw1b]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp only [A, nrtRankOneMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_three] <;>
          norm_num <;> ring
      rw [hw1, hw2] at hq_eq
      have h0 := congrFun (congrArg WithLp.ofLp hq_eq) 0
      have h1 := congrFun (congrArg WithLp.ofLp hq_eq) 1
      have h2 := congrFun (congrArg WithLp.ofLp hq_eq) 2
      simp [b] at h0 h1 h2
      have hdet_eq : c 1 * (2 * M * (M ^ 2 + 1)) = 0 := by
        linear_combination (M ^ 2 + 2) * h0 - M * h1
      have hpos_det : 2 * M * (M ^ 2 + 1) ≠ 0 := by
        have hM0 : 0 < M := by linarith
        positivity
      have hc1 : c 1 = 0 := (mul_eq_zero.mp hdet_eq).resolve_right hpos_det
      rw [hc1, zero_mul, add_zero] at h0 h2
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_right (by linarith)
      rw [hc0, zero_mul] at h2
      norm_num at h2
    exact ⟨hA_unit, hκ, hgmres2, hcgnr1, hcgnr2⟩
  · intro M hM A r₀ p
    have hdet : A.det = 4 := by
      rw [Matrix.det_fin_two]
      simp [A]
      norm_num
    have hA_unit : IsUnit A :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
    have hr0_norm : ‖r₀‖ = 1 := by simp [r₀]
    have hp_deg : p.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hp0 : p.eval 0 = 1 := by simp [p]
    have hmono : ∀ k : ℕ, ‖r₀ - Matrix.toEuclideanLin A (gmresIterate A r₀ 0 k)‖ ≤ ‖r₀‖ := by
      intro k
      have hle := gmresResidual_antitone hA_unit r₀ 0 (Nat.zero_le k)
      simpa [gmresIterate_zero] using hle
    have hcgs : M * ‖r₀‖ ≤ ‖cgsResidualPoly A p r₀‖ := by
      have hpA : Polynomial.aeval A (p ^ 2) = (1 - A) ^ 2 := by
        simp [p, map_pow, map_sub, map_one, Polynomial.aeval_X]
      have h1A : Matrix.toEuclideanLin (1 - A) r₀ = WithLp.toLp 2 ![-M, -1] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp only [A, r₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
            Fin.sum_univ_two, PiLp.ofLp_single, Pi.single_apply] <;> norm_num
      have hp2 : cgsResidualPoly A p r₀ = WithLp.toLp 2 ![2 * M, 1] := by
        rw [cgsResidualPoly, hpA, sq, toEuclideanLin_mul, LinearMap.comp_apply, h1A]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          (simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
            Fin.sum_univ_two]
           norm_num
           try ring)
      have h2M : ‖(WithLp.toLp 2 (![2 * M, 1] : Fin 2 → ℝ)).ofLp 0‖ ≤
          ‖WithLp.toLp 2 (![2 * M, 1] : Fin 2 → ℝ)‖ := PiLp.norm_apply_le _ 0
      rw [WithLp.ofLp_toLp, Matrix.cons_val_zero, Real.norm_of_nonneg (by linarith)] at h2M
      rw [hr0_norm, mul_one, hp2]
      linarith
    exact ⟨hA_unit, hr0_norm, hp_deg, hp0, hmono, hcgs⟩
  · intro R r₀
    have horth : R * Rᵀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have hunit : IsUnit R :=
      ⟨⟨R, Rᵀ, horth, by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]⟩, rfl⟩
    have hpiv : bicgPivot R r₀ r₀ = 0 := by
      simp [bicgPivot, R, r₀, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    exact ⟨hunit, horth, hpiv, cgnrIter_one_step_of_orthogonal horth r₀ 0⟩

end NRT92

end PNP.FaberManteuffelShortRecurrenceBarrierCore
