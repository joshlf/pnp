/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PNP.BrandenHuhLorentzianCore

/-!
# Chow Ring Hodge Theory (`AHK '18`) & Vámos `V_8` Ingleton Obstruction (`Brändén '11`)

This module formalizes two foundational theorems on matroid Hodge theory, characteristic-polynomial
log-concavity, and the boundaries of linear / determinantal representability:

1. **Finite Graded `ℚ`-Algebra Chow Rings & `AHK '18` Kähler Package (`Section 1`):**
   - Defines `GradedKahlerAlgebra R d` over a commutative `ℚ`-algebra `R` with top degree `d`,
     encoding **Poincaré Duality** (`HasPoincareDuality`), **Hard Lefschetz**
     (`HasHardLefschetz`), and **Hodge–Riemann signature relations** in degree `1`.
   - Proves **unconditionally** via `lorentzian_2x2_det_nonpos` that every Kähler package on a
     finite graded `ℚ`-algebra yields log-concavity of the mixed intersection numbers
     `μ_k = deg(α^{d-k} β^k)` (`ahk_kahler_implies_reduced_charpoly_log_concave`), and proves the
     reconstruction lemma lifting log-concavity from the reduced characteristic polynomial
     `χ̄_M(λ) = χ_M(λ) / (λ - 1)` to the **full Heron–Rota–Welsh characteristic polynomial**
     `χ_M(λ)` (`heron_rota_welsh_of_reduced_log_concave`).
   - Constructs the explicit finite graded `ℚ`-algebra `U33Alg` modeling the Chow ring
     `A^*(U_{3, 3})` (`dim A^0 = 1, dim A^1 = 4, dim A^2 = 1`, intersection form
     `diag(1, -1, -1, -1)`), verifying Poincaré Duality, Hard Lefschetz at `ℓ = 3H - E₀ - E₁ - E₂`,
     Hodge–Riemann negative definiteness on `ℓ^⊥` via Cauchy–Schwarz, and `μ = [1, 2, 1]` /
     `c = [1, 3, 3, 1]` (`u33_kahler_package_verified`).
   - Explicitly records the finite graded `ℚ`-algebra scope boundary
     (`ahk_finite_q_algebra_vs_real_sheaf_scope`), separating combinatorial Chow rings from
     real-valued sheaf models (`ℝ`-sheaf / `GapL` uniformity).
2. **Vámos `V_8` Ingleton (`16 > 15`) & PSD Determinantal Obstruction (`Section 2`):**
   - Constructs the `8`-element rank-`4` **Vámos matroid `V_8`** (`vamosMatroid`, `65` bases, `5`
     circuit non-bases `{0,1,2,3}, {0,1,4,5}, {2,3,4,5}, {2,3,6,7}, {4,5,6,7}`), with choice-free
     kernel-checked `M`-convexity (`vamos_mconvex_decide`).
   - Proves **Ingleton's inequality unconditionally for every four subspaces** over any division
     ring `F` (`ingleton_ineq_of_subspace_rank`).
   - Exhibits the exact rank evaluation (`vamos_violates_ingleton`: `LHS = 16 > 15 = RHS`,
     choice-free on `listRankOf`), unconditionally proving **`vamos_not_linear_representable`**
     across **all** division rings `F`.
   - Proves the PSD range-sum identity `range(∑_{i ∈ S} A_i) = ⨆_{i ∈ S} range(A_i)` for
     symmetric positive semidefinite matrices over `ℚ` (`psd_sum_range_eq_iSup_range`), proving
     Brändén's theorem **`vamos_no_psd_linear_det_rep`**: `V_8` admits **no** definite PSD linear
     determinantal representation `det(I + ∑ x_i A_i)`.
   - Verifies choice-free via kernel reduction that `V_8` nevertheless satisfies **every** pair-wise
     **Wagner–Wei Rayleigh inequality** (`vamos_isRayleigh_decide`, `28` pairs `(e, f)`), giving
     the sharp separation between Rayleigh / matroid Hodge theory and hyperbolic PSD determinantal
     cones (`vamos_rayleigh_vs_psd_separation`).

## References & Prior Art

- Karim Adiprasito, June Huh, and Eric Katz (`AHK '18`), *"Hodge theory for combinatorial
  geometries"*, *Annals of Mathematics* 188(2):381–452
  (`doi:10.4007/annals.2018.188.2.1`, `arXiv:1511.02888`).
- Petter Brändén (`Brändén '11`), *"Obstructions to determinantal representability"*,
  *Advances in Mathematics* 226(2):1202–1212 (`doi:10.1016/j.aim.2010.08.003`, `arXiv:1004.1382`).
- David G. Wagner and Yehua Wei (`Wagner–Wei '09`), *"A criterion for the half-plane property"*,
  *Discrete Mathematics* 309(6):1385–1390 (`doi:10.1016/j.disc.2008.02.005`).
- Prior Lean 4 matroid, Mason II, and Van der Waerden / real-stability formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`MasonLogConcavity.lean`, `MatroidAtlas.lean`,
  `VanDerWaerden.lean`, `Bregman.lean`, `SoulesPermanent.lean`).
-/

set_option autoImplicit false

namespace PNP.AHKChowRingAndBrandenIngletonCore

open scoped BigOperators Matrix
open PNP.BrandenHuhLorentzianCore

/-! ## Section 1: Finite Graded `ℚ`-Algebras, Kähler Package, & `AHK '18` Log-Concavity -/

section AHKChowRingAndLogConcavity

/-- Poincaré Duality in a graded `ℚ`-algebra `R` with top degree `d` and degree map `deg`:
perfect pairing `part k × part (d - k) → ℚ` for every `0 ≤ k ≤ d`. -/
def HasPoincareDuality (R : Type) [CommRing R] [Algebra ℚ R]
    (part : Nat → Submodule ℚ R) (deg : R →ₗ[ℚ] ℚ) (d : Nat) : Prop :=
  ∀ k : Nat, k ≤ d →
    (∀ x ∈ part k, (∀ y ∈ part (d - k), deg (x * y) = 0) → x = 0)

/-- Hard Lefschetz property with respect to an ample element `ℓ ∈ part 1`:
for every `k ≤ d / 2`, multiplication by `ℓ^(d - 2*k)` is injective from `part k` (and by Poincaré
duality an isomorphism onto `part (d - k)`). -/
def HasHardLefschetz (R : Type) [CommRing R] [Algebra ℚ R]
    (part : Nat → Submodule ℚ R) (deg : R →ₗ[ℚ] ℚ) (d : Nat) (ℓ : R) : Prop :=
  ℓ ∈ part 1 ∧
  ∀ k : Nat, 2 * k ≤ d →
    (∀ x ∈ part k, (∀ y ∈ part k, deg (ℓ ^ (d - 2 * k) * x * y) = 0) → x = 0)

/-- Degree-`1` Hodge–Riemann signature condition along a nef pairing sequence:
for nef `α, β` and `1 ≤ k < d`, writing `u = α^(d - k - 1) β^(k - 1)`, we have `deg(u α²) ≥ 0`
and `deg(u x²) ≤ 0` on the `deg(u α ·) = 0` hyperplane in `part 1`. -/
def HasDegreeOneHodgeRiemann (R : Type) [CommRing R] [Algebra ℚ R]
    (part : Nat → Submodule ℚ R) (deg : R →ₗ[ℚ] ℚ) (d : Nat) (Nef : Set R) : Prop :=
  ∀ α ∈ Nef, ∀ β ∈ Nef, ∀ k : Nat, 1 ≤ k → k < d →
    let u := α ^ (d - k - 1) * β ^ (k - 1)
    0 ≤ deg (u * α ^ 2) ∧
    ∀ x ∈ part 1, deg (u * α * x) = 0 → deg (u * x * x) ≤ 0

/-- Kähler package (`PD` + `HL` + `HR₁`) on a finite graded commutative `ℚ`-algebra `(R, part, deg)`
of top degree `d` equipped with a convex nef cone `Nef ⊆ part 1`. -/
structure GradedKahlerAlgebra (R : Type) [CommRing R] [Algebra ℚ R] (d : Nat) where
  -- Degree-`k` `ℚ`-subspace `A^k`.
  part : Nat → Submodule ℚ R
  -- Multiplicative closure across graded degrees.
  mul_mem : ∀ {i j : Nat} {x y : R}, x ∈ part i → y ∈ part j → x * y ∈ part (i + j)
  -- Top-degree linear functional `deg : A^d → ℚ`.
  deg : R →ₗ[ℚ] ℚ
  -- Convex nef cone inside `part 1`.
  Nef : Set R
  -- Every nef element lies in degree `1`.
  nef_subset : Nef ⊆ (part 1 : Set R)
  -- Poincaré Duality up to top degree `d`.
  pd : HasPoincareDuality R part deg d
  -- Ample class witnessing Hard Lefschetz.
  hl : ∃ ℓ ∈ Nef, HasHardLefschetz R part deg d ℓ
  -- Hodge–Riemann signature relation in degree `1` across the nef cone.
  hr1 : HasDegreeOneHodgeRiemann R part deg d Nef

/-- Mixed intersection numbers `μ_j = deg(α^(d - j) * β^j)` for `α, β ∈ part 1`. -/
def mixedIntersection {R : Type} [CommRing R] [Algebra ℚ R] {d : Nat}
    (K : GradedKahlerAlgebra R d) (α β : R) (j : Nat) : ℚ :=
  K.deg (α ^ (d - j) * β ^ j)

/-- **`AHK '18` Kähler Package → Reduced Characteristic Polynomial Log-Concavity
(`ahk_kahler_implies_reduced_charpoly_log_concave`):**
For any `GradedKahlerAlgebra R d` and nef classes `α, β ∈ K.Nef`, the mixed intersection sequence
`μ_j = deg(α^(d - j) * β^j)` satisfies `μ_{k-1} · μ_{k+1} ≤ μ_k²` for every `1 ≤ k < d`, proved via
the Lorentzian `2 × 2` discriminant theorem `lorentzian_2x2_det_nonpos`. -/
theorem ahk_kahler_implies_reduced_charpoly_log_concave {R : Type} [CommRing R] [Algebra ℚ R]
    {d : Nat} (K : GradedKahlerAlgebra R d) {α β : R} (hα : α ∈ K.Nef) (hβ : β ∈ K.Nef)
    {k : Nat} (hk1 : 1 ≤ k) (hkd : k < d) :
    SatisfiesMasonI (mixedIntersection K α β) k := by
  unfold SatisfiesMasonI mixedIntersection
  obtain ⟨hAnn, hneg⟩ := K.hr1 α hα β hβ k hk1 hkd
  let u := α ^ (d - k - 1) * β ^ (k - 1)
  have hd_km1 : d - (k - 1) = (d - k - 1) + 2 := by omega
  have hd_k : d - k = (d - k - 1) + 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hk_p1 : k + 1 = (k - 1) + 2 := by omega
  have hA_eq : K.deg (α ^ (d - (k - 1)) * β ^ (k - 1)) = K.deg (u * α ^ 2) := by
    have ha : α ^ (d - (k - 1)) = α ^ (d - k - 1) * α ^ 2 := by
      conv_lhs => rw [hd_km1, pow_add]
    rw [ha]; dsimp only [u]; congr 1; ring
  have hM_eq : K.deg (α ^ (d - k) * β ^ k) = K.deg (u * α * β) := by
    have ha : α ^ (d - k) = α ^ (d - k - 1) * α := by
      conv_lhs => rw [hd_k, pow_succ]
    have hb : β ^ k = β ^ (k - 1) * β := by
      conv_lhs => rw [hk_eq, pow_succ]
    rw [ha, hb]; dsimp only [u]; congr 1; ring
  have hC_eq : K.deg (α ^ (d - (k + 1)) * β ^ (k + 1)) = K.deg (u * β ^ 2) := by
    have ha : d - (k + 1) = d - k - 1 := by omega
    have hb : β ^ (k + 1) = β ^ (k - 1) * β ^ 2 := by
      conv_lhs => rw [hk_p1, pow_add]
    rw [ha, hb]; dsimp only [u]; congr 1; ring
  rw [hA_eq, hM_eq, hC_eq]
  set A := K.deg (u * α ^ 2)
  set M := K.deg (u * α * β)
  set C := K.deg (u * β ^ 2)
  by_cases hzero : A = 0 ∧ M = 0
  · rw [hzero.1, hzero.2, zero_mul]
    norm_num
  · have hLor : HasAtMostOnePosEig (fun i j : Fin 2 =>
        if i = 0 ∧ j = 0 then 2 * A
        else if i = 1 ∧ j = 1 then 2 * C
        else 2 * M) := by
      let ℓ : Fin 2 → ℚ := fun i => if i = 0 then A else M
      have hℓ_ne : ∃ i : Fin 2, ℓ i ≠ 0 := by
        by_cases hA0 : A = 0
        · have hM0 : M ≠ 0 := fun hm => hzero ⟨hA0, hm⟩
          exact ⟨1, by simp [ℓ, hM0]⟩
        · exact ⟨0, by simp [ℓ, hA0]⟩
      refine ⟨ℓ, hℓ_ne, fun x hx => ?_⟩
      have hx_orth : A * x 0 + M * x 1 = 0 := by
        have hx' := hx
        rw [Fin.sum_univ_two] at hx'
        simpa [ℓ] using hx'
      let z : R := x 0 • α + x 1 • β
      have hz_mem : z ∈ K.part 1 :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (K.nef_subset hα))
          (Submodule.smul_mem _ _ (K.nef_subset hβ))
      have hz_orth : K.deg (u * α * z) = 0 := by
        have hexp : u * α * z = x 0 • (u * α ^ 2) + x 1 • (u * α * β) := by
          dsimp only [z]
          rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, sq, mul_assoc u α α]
        rw [hexp, map_add, map_smul, map_smul]
        simpa [smul_eq_mul, A, M, mul_comm] using hx_orth
      have hqz := hneg z hz_mem hz_orth
      have hq_exp : K.deg (u * z * z) = A * x 0 ^ 2 + 2 * M * x 0 * x 1 + C * x 1 ^ 2 := by
        have hzz : u * z * z =
            (x 0 ^ 2) • (u * α ^ 2) + (2 * x 0 * x 1) • (u * α * β) +
              (x 1 ^ 2) • (u * β ^ 2) := by
          dsimp only [z]
          simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat]
          ring
        rw [hzz, map_add, map_add, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul]
        change x 0 ^ 2 * A + 2 * x 0 * x 1 * M + x 1 ^ 2 * C = _
        ring
      rw [hq_exp] at hqz
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      simp only [h10, h01, and_self, and_false, false_and, ↓reduceIte]
      linarith
    have hdisc := lorentzian_2x2_det_nonpos (Or.inl hAnn) hLor
    linarith

/-- Reconstructed full characteristic-polynomial coefficient sequence `c_k` from the reduced
characteristic-polynomial sequence `μ_k` via `(λ - 1) · ∑_{k=0}^{r-1} (-1)^k μ_k λ^{r-1-k}`:
`c 0 = μ 0`, `c k = μ k + μ (k - 1)` for `1 ≤ k < r`, and `c r = μ (r - 1)`. -/
def fullCharPolyCoeffs (r : Nat) (μ : Nat → ℚ) (k : Nat) : ℚ :=
  if k = 0 then μ 0
  else if k < r then μ k + μ (k - 1)
  else if k = r then μ (r - 1)
  else 0

private theorem fullCharPolyCoeffs_zero (r : Nat) (μ : Nat → ℚ) :
    fullCharPolyCoeffs r μ 0 = μ 0 := rfl

private theorem fullCharPolyCoeffs_interior {r k : Nat} (μ : Nat → ℚ) (hk0 : k ≠ 0) (hkr : k < r) :
    fullCharPolyCoeffs r μ k = μ k + μ (k - 1) := by
  unfold fullCharPolyCoeffs
  simp [hk0, hkr]

private theorem fullCharPolyCoeffs_top {r : Nat} (hr : 1 ≤ r) (μ : Nat → ℚ) :
    fullCharPolyCoeffs r μ r = μ (r - 1) := by
  unfold fullCharPolyCoeffs
  simp [Nat.ne_of_gt hr]

/-- **Heron–Rota–Welsh Full Characteristic-Polynomial Log-Concavity (`heron_rota_welsh_of_reduced_log_concave`):**
If a positive reduced characteristic-polynomial coefficient sequence `μ_0, …, μ_{r-1} > 0`
satisfies log-concavity (`μ_{k-1} μ_{k+1} ≤ μ_k²`), then the full characteristic-polynomial
coefficients `c_k = |w_k|` of `χ_M(λ) = (λ - 1) · χ̄_M(λ)` are also unconditionally log-concave
(`c_{k-1} c_{k+1} ≤ c_k²` for every `1 ≤ k < r`). -/
theorem heron_rota_welsh_of_reduced_log_concave {r : Nat} (hr : 1 ≤ r) (μ : Nat → ℚ)
    (hpos : ∀ j : Nat, j < r → 0 < μ j)
    (hlc : ∀ k : Nat, 1 ≤ k → k + 1 < r → μ (k - 1) * μ (k + 1) ≤ μ k ^ 2) :
    ∀ k : Nat, 1 ≤ k → k < r → SatisfiesMasonI (fullCharPolyCoeffs r μ) k := by
  intro k hk1 hkr
  unfold SatisfiesMasonI
  have hr2 : 2 ≤ r := by
    by_contra hlt
    omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    unfold fullCharPolyCoeffs
    by_cases hr_eq2 : r = 2
    · subst hr_eq2
      have h0 : 0 < μ 0 := hpos 0 (by omega)
      have h1 : 0 < μ 1 := hpos 1 (by omega)
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceAdd, one_ne_zero, Nat.reduceLT,
        Nat.add_one_sub_one, OfNat.ofNat_ne_zero, lt_self_iff_false]
      nlinarith
    · have hr3 : 3 ≤ r := by omega
      have h0 : 0 < μ 0 := hpos 0 (by omega)
      have h1 : 0 < μ 1 := hpos 1 (by omega)
      have hlc1 := hlc 1 (by omega) (by omega)
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceAdd, one_ne_zero, show (1 : Nat) < r by omega,
        Nat.add_one_sub_one, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) < r by omega]
      nlinarith
  · have hk2 : 2 ≤ k := by omega
    by_cases hlast : k + 1 = r
    · have hk_m1 : k - 1 ≠ 0 := by omega
      have h0 : 0 < μ (k - 1) := hpos (k - 1) (by omega)
      have h1 : 0 < μ k := hpos k (by omega)
      have hlc_prev := hlc (k - 1) (by omega) (by omega)
      have heq_sub : (k - 1) - 1 = k - 2 := by omega
      have heq_add : (k - 1) + 1 = k := by omega
      rw [heq_sub, heq_add] at hlc_prev
      have hc_km1 : fullCharPolyCoeffs r μ (k - 1) = μ (k - 1) + μ (k - 2) := by
        rw [fullCharPolyCoeffs_interior μ hk_m1 (by omega), heq_sub]
      have hc_k : fullCharPolyCoeffs r μ k = μ k + μ (k - 1) :=
        fullCharPolyCoeffs_interior μ (by omega) hkr
      have hc_kp1 : fullCharPolyCoeffs r μ (k + 1) = μ k := by
        rw [hlast, fullCharPolyCoeffs_top hr μ, show r - 1 = k by omega]
      rw [hc_km1, hc_k, hc_kp1]
      nlinarith
    · have hkp1_lt : k + 1 < r := by omega
      have hkm1_pos : 0 < μ (k - 1) := hpos (k - 1) (by omega)
      have hk_pos : 0 < μ k := hpos k (by omega)
      have hlc_k := hlc k hk1 hkp1_lt
      have hlc_prev := hlc (k - 1) (by omega) (by omega)
      have heq_sub : (k - 1) - 1 = k - 2 := by omega
      have heq_add : (k - 1) + 1 = k := by omega
      rw [heq_sub, heq_add] at hlc_prev
      have hprod_pos : 0 < μ (k - 1) * μ k := mul_pos hkm1_pos hk_pos
      have hcross_scaled :
          (μ (k - 2) * μ (k + 1)) * (μ (k - 1) * μ k) ≤
            (μ (k - 1) * μ k) * (μ (k - 1) * μ k) := by
        calc
          (μ (k - 2) * μ (k + 1)) * (μ (k - 1) * μ k)
              = (μ (k - 2) * μ k) * (μ (k - 1) * μ (k + 1)) := by ring
          _ ≤ (μ (k - 1) ^ 2) * (μ k ^ 2) :=
                mul_le_mul hlc_prev hlc_k
                  (mul_nonneg (le_of_lt hkm1_pos) (le_of_lt (hpos (k + 1) hkp1_lt)))
                  (sq_nonneg _)
          _ = (μ (k - 1) * μ k) * (μ (k - 1) * μ k) := by ring
      have hcross : μ (k - 2) * μ (k + 1) ≤ μ (k - 1) * μ k :=
        le_of_mul_le_mul_right hcross_scaled hprod_pos
      have hc_km1 : fullCharPolyCoeffs r μ (k - 1) = μ (k - 1) + μ (k - 2) := by
        rw [fullCharPolyCoeffs_interior μ (by omega) (by omega), heq_sub]
      have hc_k : fullCharPolyCoeffs r μ k = μ k + μ (k - 1) :=
        fullCharPolyCoeffs_interior μ (by omega) hkr
      have hc_kp1 : fullCharPolyCoeffs r μ (k + 1) = μ (k + 1) + μ k := by
        rw [fullCharPolyCoeffs_interior μ (by omega) hkp1_lt, Nat.add_one_sub_one]
      rw [hc_km1, hc_k, hc_kp1]
      linarith

/-- Minkowski-signature intersection pairing `(a, b) ↦ a₀ b₀ - a₁ b₁ - a₂ b₂ - a₃ b₃` on degree `1`
of the concrete Chow ring `A^*(U_{3, 3})`. -/
def u33Pair (v w : Fin 4 → ℚ) : ℚ :=
  v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3

private theorem u33Pair_comm (v w : Fin 4 → ℚ) : u33Pair v w = u33Pair w v := by
  unfold u33Pair; ring

private theorem u33Pair_add_left (u v w : Fin 4 → ℚ) :
    u33Pair (u + v) w = u33Pair u w + u33Pair v w := by
  unfold u33Pair; simp only [Pi.add_apply]; ring

private theorem u33Pair_add_right (u v w : Fin 4 → ℚ) :
    u33Pair u (v + w) = u33Pair u v + u33Pair u w := by
  unfold u33Pair; simp only [Pi.add_apply]; ring

private theorem u33Pair_smul_left (c : ℚ) (v w : Fin 4 → ℚ) :
    u33Pair (c • v) w = c * u33Pair v w := by
  unfold u33Pair; simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem u33Pair_smul_right (c : ℚ) (v w : Fin 4 → ℚ) :
    u33Pair v (c • w) = c * u33Pair v w := by
  unfold u33Pair; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Concrete finite graded `ℚ`-algebra `A^*(U_{3, 3})` (`dim A^0 = 1`, `dim A^1 = 4`, `dim A^2 = 1`)
representing the Chow ring of the rank-`3` uniform matroid `U_{3, 3}`. -/
@[ext]
structure U33Alg where
  -- Degree-`0` component `A^0 ≅ ℚ`.
  deg0 : ℚ
  -- Degree-`1` component `A^1 ≅ ℚ⁴` in basis `(H, E₀, E₁, E₂)`.
  deg1 : Fin 4 → ℚ
  -- Degree-`2` component `A^2 ≅ ℚ`.
  deg2 : ℚ

instance : Zero U33Alg := ⟨⟨0, 0, 0⟩⟩
instance : One U33Alg := ⟨⟨1, 0, 0⟩⟩
instance : Add U33Alg := ⟨fun a b => ⟨a.deg0 + b.deg0, a.deg1 + b.deg1, a.deg2 + b.deg2⟩⟩
instance : Neg U33Alg := ⟨fun a => ⟨-a.deg0, -a.deg1, -a.deg2⟩⟩
instance : Sub U33Alg := ⟨fun a b => ⟨a.deg0 - b.deg0, a.deg1 - b.deg1, a.deg2 - b.deg2⟩⟩
instance : SMul ℚ U33Alg := ⟨fun c a => ⟨c * a.deg0, c • a.deg1, c * a.deg2⟩⟩
instance : Mul U33Alg :=
  ⟨fun a b =>
    ⟨a.deg0 * b.deg0,
     a.deg0 • b.deg1 + b.deg0 • a.deg1,
     a.deg0 * b.deg2 + a.deg2 * b.deg0 + u33Pair a.deg1 b.deg1⟩⟩

private theorem u33_add_comm (a b : U33Alg) : a + b = b + a := by
  ext i
  · change a.deg0 + b.deg0 = b.deg0 + a.deg0; ring
  · change a.deg1 i + b.deg1 i = b.deg1 i + a.deg1 i; ring
  · change a.deg2 + b.deg2 = b.deg2 + a.deg2; ring

private theorem u33_mul_comm (a b : U33Alg) : a * b = b * a := by
  ext i
  · exact mul_comm _ _
  · change a.deg0 * b.deg1 i + b.deg0 * a.deg1 i = b.deg0 * a.deg1 i + a.deg0 * b.deg1 i
    ring
  · change a.deg0 * b.deg2 + a.deg2 * b.deg0 + u33Pair a.deg1 b.deg1 =
      b.deg0 * a.deg2 + b.deg2 * a.deg0 + u33Pair b.deg1 a.deg1
    rw [u33Pair_comm]
    ring

instance : CommRing U33Alg where
  add := (· + ·)
  add_assoc a b c := by
    ext i
    · change (a.deg0 + b.deg0) + c.deg0 = a.deg0 + (b.deg0 + c.deg0); ring
    · change (a.deg1 i + b.deg1 i) + c.deg1 i = a.deg1 i + (b.deg1 i + c.deg1 i); ring
    · change (a.deg2 + b.deg2) + c.deg2 = a.deg2 + (b.deg2 + c.deg2); ring
  zero := 0
  zero_add a := by
    ext i
    · change (0 : ℚ) + a.deg0 = a.deg0; ring
    · change (0 : ℚ) + a.deg1 i = a.deg1 i; ring
    · change (0 : ℚ) + a.deg2 = a.deg2; ring
  add_zero a := by
    ext i
    · change a.deg0 + 0 = a.deg0; ring
    · change a.deg1 i + 0 = a.deg1 i; ring
    · change a.deg2 + 0 = a.deg2; ring
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    ext i
    · change a.deg0 - b.deg0 = a.deg0 + -b.deg0; ring
    · change a.deg1 i - b.deg1 i = a.deg1 i + -b.deg1 i; ring
    · change a.deg2 - b.deg2 = a.deg2 + -b.deg2; ring
  zsmul := zsmulRec
  neg_add_cancel a := by
    ext i
    · change -a.deg0 + a.deg0 = 0; ring
    · change -a.deg1 i + a.deg1 i = 0; ring
    · change -a.deg2 + a.deg2 = 0; ring
  add_comm := u33_add_comm
  mul := (· * ·)
  mul_assoc a b c := by
    ext i
    · change (a.deg0 * b.deg0) * c.deg0 = a.deg0 * (b.deg0 * c.deg0); ring
    · change (a.deg0 * b.deg0) * c.deg1 i + c.deg0 * (a.deg0 * b.deg1 i + b.deg0 * a.deg1 i) =
        a.deg0 * (b.deg0 * c.deg1 i + c.deg0 * b.deg1 i) + (b.deg0 * c.deg0) * a.deg1 i
      ring
    · change (a.deg0 * b.deg0) * c.deg2 +
          (a.deg0 * b.deg2 + a.deg2 * b.deg0 + u33Pair a.deg1 b.deg1) * c.deg0 +
          u33Pair (a.deg0 • b.deg1 + b.deg0 • a.deg1) c.deg1 =
        a.deg0 * (b.deg0 * c.deg2 + b.deg2 * c.deg0 + u33Pair b.deg1 c.deg1) +
          a.deg2 * (b.deg0 * c.deg0) +
          u33Pair a.deg1 (b.deg0 • c.deg1 + c.deg0 • b.deg1)
      rw [u33Pair_add_left, u33Pair_smul_left, u33Pair_smul_left,
        u33Pair_add_right, u33Pair_smul_right, u33Pair_smul_right]
      ring
  one := 1
  one_mul a := by
    ext i
    · change (1 : ℚ) * a.deg0 = a.deg0; ring
    · change (1 : ℚ) * a.deg1 i + a.deg0 * (0 : Fin 4 → ℚ) i = a.deg1 i; simp
    · change (1 : ℚ) * a.deg2 + (0 : ℚ) * a.deg0 + u33Pair 0 a.deg1 = a.deg2
      simp [u33Pair]
  mul_one a := by
    ext i
    · change a.deg0 * (1 : ℚ) = a.deg0; ring
    · change a.deg0 * (0 : Fin 4 → ℚ) i + (1 : ℚ) * a.deg1 i = a.deg1 i; simp
    · change a.deg0 * (0 : ℚ) + a.deg2 * (1 : ℚ) + u33Pair a.deg1 0 = a.deg2
      simp [u33Pair]
  zero_mul a := by
    ext i
    · change (0 : ℚ) * a.deg0 = 0; ring
    · change (0 : ℚ) * a.deg1 i + a.deg0 * (0 : Fin 4 → ℚ) i = 0; simp
    · change (0 : ℚ) * a.deg2 + (0 : ℚ) * a.deg0 + u33Pair 0 a.deg1 = 0; simp [u33Pair]
  mul_zero a := by
    ext i
    · change a.deg0 * (0 : ℚ) = 0; ring
    · change a.deg0 * (0 : Fin 4 → ℚ) i + (0 : ℚ) * a.deg1 i = 0; simp
    · change a.deg0 * (0 : ℚ) + a.deg2 * (0 : ℚ) + u33Pair a.deg1 0 = 0; simp [u33Pair]
  left_distrib a b c := by
    ext i
    · change a.deg0 * (b.deg0 + c.deg0) = a.deg0 * b.deg0 + a.deg0 * c.deg0; ring
    · change a.deg0 * (b.deg1 i + c.deg1 i) + (b.deg0 + c.deg0) * a.deg1 i =
        (a.deg0 * b.deg1 i + b.deg0 * a.deg1 i) + (a.deg0 * c.deg1 i + c.deg0 * a.deg1 i)
      ring
    · change a.deg0 * (b.deg2 + c.deg2) + a.deg2 * (b.deg0 + c.deg0) +
          u33Pair a.deg1 (b.deg1 + c.deg1) =
        (a.deg0 * b.deg2 + a.deg2 * b.deg0 + u33Pair a.deg1 b.deg1) +
          (a.deg0 * c.deg2 + a.deg2 * c.deg0 + u33Pair a.deg1 c.deg1)
      rw [u33Pair_add_right]; ring
  right_distrib a b c := by
    ext i
    · change (a.deg0 + b.deg0) * c.deg0 = a.deg0 * c.deg0 + b.deg0 * c.deg0; ring
    · change (a.deg0 + b.deg0) * c.deg1 i + c.deg0 * (a.deg1 i + b.deg1 i) =
        (a.deg0 * c.deg1 i + c.deg0 * a.deg1 i) + (b.deg0 * c.deg1 i + c.deg0 * b.deg1 i)
      ring
    · change (a.deg0 + b.deg0) * c.deg2 + (a.deg2 + b.deg2) * c.deg0 +
          u33Pair (a.deg1 + b.deg1) c.deg1 =
        (a.deg0 * c.deg2 + a.deg2 * c.deg0 + u33Pair a.deg1 c.deg1) +
          (b.deg0 * c.deg2 + b.deg2 * c.deg0 + u33Pair b.deg1 c.deg1)
      rw [u33Pair_add_left]; ring
  npow := npowRec
  natCast n := ⟨(n : ℚ), 0, 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    ext i
    · change ((n + 1 : Nat) : ℚ) = (n : ℚ) + 1; push_cast; rfl
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
  intCast z := ⟨(z : ℚ), 0, 0⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext i
    · change (Int.negSucc n : ℚ) = -(↑(n + 1) : ℚ); simp
    · change (0 : ℚ) = -0; ring
    · change (0 : ℚ) = -0; ring
  mul_comm := u33_mul_comm

/-- Canonical `ℚ`-algebra map embedding `ℚ` into degree `0` of `U33Alg`. -/
def u33AlgMap : ℚ →+* U33Alg where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext i
    · rfl
    · change (0 : ℚ) = a * (0 : ℚ) + b * (0 : ℚ); ring
    · change (0 : ℚ) = a * (0 : ℚ) + 0 * b + u33Pair 0 0; simp [u33Pair]
  map_zero' := rfl
  map_add' _ _ := by
    ext i
    · rfl
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring

instance : Algebra ℚ U33Alg where
  algebraMap := u33AlgMap
  smul := (· • ·)
  commutes' _ _ := u33_mul_comm _ _
  smul_def' c a := by
    ext i
    · change c * a.deg0 = (⟨c, 0, 0⟩ * a).deg0; rfl
    · change c * a.deg1 i = c * a.deg1 i + a.deg0 * (0 : Fin 4 → ℚ) i; simp
    · change c * a.deg2 = c * a.deg2 + (0 : ℚ) * a.deg0 + u33Pair 0 a.deg1; simp [u33Pair]

/-- Degree-`k` graded piece of `U33Alg`. -/
def u33Part : Nat → Submodule ℚ U33Alg
  | 0 => { carrier := {a | a.deg1 = 0 ∧ a.deg2 = 0},
           add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by change _ + _ = 0; rw [h1, h3, add_zero],
             by change _ + _ = 0; rw [h2, h4, add_zero]⟩,
           zero_mem' := ⟨rfl, rfl⟩,
           smul_mem' := fun c _ ⟨h1, h2⟩ => ⟨by change c • _ = 0; rw [h1, smul_zero],
             by change c * _ = 0; rw [h2, mul_zero]⟩ }
  | 1 => { carrier := {a | a.deg0 = 0 ∧ a.deg2 = 0},
           add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by change _ + _ = 0; rw [h1, h3, add_zero],
             by change _ + _ = 0; rw [h2, h4, add_zero]⟩,
           zero_mem' := ⟨rfl, rfl⟩,
           smul_mem' := fun c _ ⟨h1, h2⟩ => ⟨by change c * _ = 0; rw [h1, mul_zero],
             by change c * _ = 0; rw [h2, mul_zero]⟩ }
  | 2 => { carrier := {a | a.deg0 = 0 ∧ a.deg1 = 0},
           add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by change _ + _ = 0; rw [h1, h3, add_zero],
             by change _ + _ = 0; rw [h2, h4, add_zero]⟩,
           zero_mem' := ⟨rfl, rfl⟩,
           smul_mem' := fun c _ ⟨h1, h2⟩ => ⟨by change c * _ = 0; rw [h1, mul_zero],
             by change c • _ = 0; rw [h2, smul_zero]⟩ }
  | _ + 3 => ⊥

/-- Top-degree linear functional `deg : U33Alg → ℚ` reading the `A^2` coordinate. -/
def u33Deg : U33Alg →ₗ[ℚ] ℚ where
  toFun a := a.deg2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hyperplane class `H = (1, 0, 0, 0)` in `A^1(U_{3, 3})`. -/
def u33ClassH : U33Alg := ⟨0, fun i => if i = 0 then 1 else 0, 0⟩

/-- Complement class `β = (2, -1, -1, -1)` in `A^1(U_{3, 3})` matching `AHK` reduced
characteristic polynomial coefficients. -/
def u33ClassBeta : U33Alg := ⟨0, fun i => if i = 0 then 2 else -1, 0⟩

/-- Ample class `ℓ = H + β = (3, -1, -1, -1)` in `A^1(U_{3, 3})` with `ℓ² = 6 > 0`. -/
def u33ClassAmple : U33Alg := u33ClassH + u33ClassBeta

/-- Positive Kähler cone `{a ∈ A^1 | 0 < a₀ ∧ 0 ≤ a₀² - a₁² - a₂² - a₃²}` inside `A^1(U_{3, 3})`
(each element has `v 0 > 0` and lies in the future Minkowski light-cone). -/
def u33NefCone : Set U33Alg :=
  {a : U33Alg | a.deg0 = 0 ∧ a.deg2 = 0 ∧ 0 < a.deg1 0 ∧ 0 ≤ u33Pair a.deg1 a.deg1}

/-- Concrete `GradedKahlerAlgebra U33Alg 2` witness for `A^*(U_{3, 3})` (`PD`, `HL`, `HR`),
together with exact mixed multiplicities `μ = [1, 2, 1]` and full characteristic polynomial
coefficients `c = [1, 3, 3, 1]`. -/
def u33KahlerAlgebra : GradedKahlerAlgebra U33Alg 2 where
  part := u33Part
  mul_mem {i j x y} hx hy := by
    match i, j with
    | 0, 0 =>
        rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        change _ = 0 ∧ _ = 0
        refine ⟨?_, ?_⟩
        · change x.deg0 • y.deg1 + y.deg0 • x.deg1 = 0; rw [hx1, hy1, smul_zero, smul_zero, add_zero]
        · change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
          rw [hx2, hy2, hx1, mul_zero, zero_mul, u33Pair]; simp
    | 0, 1 =>
        rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy0, hy2⟩
        change _ = 0 ∧ _ = 0
        refine ⟨by change x.deg0 * y.deg0 = 0; rw [hy0, mul_zero], ?_⟩
        change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
        rw [hx2, hy2, hy0, hx1, mul_zero, mul_zero, u33Pair]; simp
    | 1, 0 =>
        rcases hx with ⟨hx0, hx2⟩; rcases hy with ⟨hy1, hy2⟩
        change _ = 0 ∧ _ = 0
        refine ⟨by change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul], ?_⟩
        change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
        simp [hx0, hx2, hy1, u33Pair]
    | 0, 2 =>
        rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy0, hy1⟩
        change _ = 0 ∧ _ = 0
        refine ⟨by change x.deg0 * y.deg0 = 0; rw [hy0, mul_zero], ?_⟩
        change x.deg0 • y.deg1 + y.deg0 • x.deg1 = 0; rw [hy1, hx1, smul_zero, smul_zero, add_zero]
    | 2, 0 =>
        rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy1, hy2⟩
        change _ = 0 ∧ _ = 0
        refine ⟨by change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul], ?_⟩
        change x.deg0 • y.deg1 + y.deg0 • x.deg1 = 0; rw [hy1, hx1, smul_zero, smul_zero, add_zero]
    | 1, 1 =>
        rcases hx with ⟨hx0, hx2⟩; rcases hy with ⟨hy0, hy2⟩
        change _ = 0 ∧ _ = 0
        refine ⟨by change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul], ?_⟩
        change x.deg0 • y.deg1 + y.deg0 • x.deg1 = 0; rw [hx0, hy0, zero_smul, zero_smul, add_zero]
    | 1, 2 =>
        rcases hx with ⟨hx0, hx2⟩; rcases hy with ⟨hy0, hy1⟩
        have hmul : x * y = 0 := by
          ext k
          · change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul]
          · change x.deg0 * y.deg1 k + y.deg0 * x.deg1 k = 0; rw [hx0, hy0]; simp
          · change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
            rw [hx0, hy0, hy1, u33Pair]; simp
        rw [hmul]; exact Submodule.zero_mem _
    | 2, 1 =>
        rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy2⟩
        have hmul : x * y = 0 := by
          ext k
          · change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul]
          · change x.deg0 * y.deg1 k + y.deg0 * x.deg1 k = 0; rw [hx0, hy0]; simp
          · change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
            rw [hx0, hy0, hx1, u33Pair]; simp
        rw [hmul]; exact Submodule.zero_mem _
    | 2, 2 =>
        rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
        have hmul : x * y = 0 := by
          ext k
          · change x.deg0 * y.deg0 = 0; rw [hx0, zero_mul]
          · change x.deg0 * y.deg1 k + y.deg0 * x.deg1 k = 0; rw [hx0, hy0]; simp
          · change x.deg0 * y.deg2 + x.deg2 * y.deg0 + u33Pair x.deg1 y.deg1 = 0
            rw [hx0, hy0, hx1, u33Pair]; simp
        rw [hmul]; exact Submodule.zero_mem _
    | _ + 3, _ =>
        have hxz : x = 0 := hx
        rw [hxz, zero_mul]; exact Submodule.zero_mem _
    | _, _ + 3 =>
        have hyz : y = 0 := hy
        rw [hyz, mul_zero]; exact Submodule.zero_mem _
  deg := u33Deg
  Nef := u33NefCone
  nef_subset := fun _ h => ⟨h.1, h.2.1⟩
  pd := by
    intro k hk x hx hkill
    match k with
    | 0 =>
        rcases hx with ⟨hx1, hx2⟩
        have h1 : (⟨0, 0, 1⟩ : U33Alg) ∈ u33Part (2 - 0) := ⟨rfl, rfl⟩
        have h0 := hkill ⟨0, 0, 1⟩ h1
        have hd0 : x.deg0 = 0 := by
          change u33Deg (x * ⟨0, 0, 1⟩) = 0 at h0
          dsimp only [u33Deg] at h0
          change x.deg0 * 1 + x.deg2 * 0 + u33Pair x.deg1 0 = 0 at h0
          simpa [u33Pair] using h0
        ext i <;> [exact hd0; (change x.deg1 i = 0; rw [hx1]; rfl); exact hx2]
    | 1 =>
        rcases hx with ⟨hx0, hx2⟩
        have hv : ∀ i : Fin 4, x.deg1 i = 0 := fun i => by
          let y : U33Alg := ⟨0, fun j => if j = i then 1 else 0, 0⟩
          have hy : y ∈ u33Part (2 - 1) := ⟨rfl, rfl⟩
          have h0 := hkill y hy
          change x.deg0 * 0 + x.deg2 * 0 + u33Pair x.deg1 (fun j => if j = i then 1 else 0) = 0 at h0
          fin_cases i <;> simp [u33Pair] at h0 <;> exact h0
        ext i <;> [exact hx0; exact hv i; exact hx2]
    | 2 =>
        rcases hx with ⟨hx0, hx1⟩
        have h1 : (⟨1, 0, 0⟩ : U33Alg) ∈ u33Part (2 - 2) := ⟨rfl, rfl⟩
        have h0 := hkill ⟨1, 0, 0⟩ h1
        have hd2 : x.deg2 = 0 := by
          change u33Deg (x * ⟨1, 0, 0⟩) = 0 at h0
          dsimp only [u33Deg] at h0
          change x.deg0 * 0 + x.deg2 * 1 + u33Pair x.deg1 0 = 0 at h0
          simpa [u33Pair] using h0
        ext i <;> [exact hx0; (change x.deg1 i = 0; rw [hx1]; rfl); exact hd2]
  hl := by
    have hamp_def : u33ClassAmple = ⟨0, fun i => if i = 0 then 3 else -1, 0⟩ := by
      ext i
      · change (0 : ℚ) + 0 = 0; ring
      · change u33ClassH.deg1 i + u33ClassBeta.deg1 i = if i = 0 then 3 else -1
        fin_cases i <;> norm_num [u33ClassH, u33ClassBeta]
      · change (0 : ℚ) + 0 = 0; ring
    refine ⟨u33ClassAmple, ?_, ⟨?_, ?_⟩⟩
    · rw [hamp_def]
      exact ⟨rfl, rfl, by norm_num, by norm_num [u33Pair]⟩
    · rw [hamp_def]; exact ⟨rfl, rfl⟩
    · intro k hk x hx hkill
      match k with
      | 0 =>
          rcases hx with ⟨hx1, hx2⟩
          have h0 := hkill ⟨1, 0, 0⟩ ⟨rfl, rfl⟩
          have hamp2 : u33ClassAmple ^ 2 = (⟨0, 0, 6⟩ : U33Alg) := by
            rw [sq, hamp_def]
            ext i
            · change (0 : ℚ) * 0 = 0; ring
            · change (0 : ℚ) * _ + (0 : ℚ) * _ = 0; simp
            · change (0 : ℚ) * 0 + 0 * 0 + u33Pair _ _ = 6
              norm_num [u33Pair]
          have hval : 6 * x.deg0 = 0 := by
            change u33Deg (u33ClassAmple ^ 2 * x * ⟨1, 0, 0⟩) = 0 at h0
            rw [hamp2] at h0
            dsimp only [u33Deg] at h0
            change ((⟨0, 0, 6⟩ : U33Alg) * x).deg0 * 0 + ((⟨0, 0, 6⟩ : U33Alg) * x).deg2 * 1 +
              u33Pair ((⟨0, 0, 6⟩ : U33Alg) * x).deg1 0 = 0 at h0
            have hpx : ((⟨0, 0, 6⟩ : U33Alg) * x).deg1 = 0 := by
              ext i; change (0 : ℚ) * x.deg1 i + x.deg0 * (0 : Fin 4 → ℚ) i = 0; simp
            have hpx2 : ((⟨0, 0, 6⟩ : U33Alg) * x).deg2 = 6 * x.deg0 := by
              change (0 : ℚ) * x.deg2 + 6 * x.deg0 + u33Pair 0 x.deg1 = 6 * x.deg0
              simp [u33Pair]
            rw [hpx, hpx2] at h0
            simpa [u33Pair] using h0
          have hd0 : x.deg0 = 0 := by linarith
          ext i <;> [exact hd0; (change x.deg1 i = 0; rw [hx1]; rfl); exact hx2]
      | 1 =>
          rcases hx with ⟨hx0, hx2⟩
          -- By Cauchy–Schwarz on `u33ClassAmple.deg1 = (3, -1, -1, -1)`:
          -- `x` orthogonal to `u33ClassAmple` cannot satisfy `u33Pair x x = 0` unless `x = 0`!
          have hlx : u33Pair u33ClassAmple.deg1 x.deg1 = 0 := by
            have h1 := hkill u33ClassAmple ⟨by rw [hamp_def], by rw [hamp_def]⟩
            change u33Deg (1 * x * u33ClassAmple) = 0 at h1
            rw [one_mul] at h1
            dsimp only [u33Deg] at h1
            have hda2 : u33ClassAmple.deg2 = 0 := by rw [hamp_def]
            change x.deg0 * u33ClassAmple.deg2 + x.deg2 * u33ClassAmple.deg0 +
              u33Pair x.deg1 u33ClassAmple.deg1 = 0 at h1
            rw [hx0, hx2, zero_mul, zero_mul, zero_add, zero_add, u33Pair_comm] at h1
            exact h1
          have hxx : u33Pair x.deg1 x.deg1 = 0 := by
            have h1 := hkill x ⟨hx0, hx2⟩
            change u33Deg (1 * x * x) = 0 at h1
            rw [one_mul] at h1
            dsimp only [u33Deg] at h1
            change x.deg0 * x.deg2 + x.deg2 * x.deg0 + u33Pair x.deg1 x.deg1 = 0 at h1
            rw [hx0, zero_mul, zero_add, mul_zero, zero_add] at h1
            exact h1
          have hlin : 3 * x.deg1 0 + x.deg1 1 + x.deg1 2 + x.deg1 3 = 0 := by
            rw [hamp_def] at hlx
            simpa [u33Pair] using hlx
          have hquad : x.deg1 0 ^ 2 - x.deg1 1 ^ 2 - x.deg1 2 ^ 2 - x.deg1 3 ^ 2 = 0 := by
            unfold u33Pair at hxx; linarith
          have hsum_sq :
              6 * (x.deg1 1 ^ 2 + x.deg1 2 ^ 2 + x.deg1 3 ^ 2) +
                (x.deg1 1 - x.deg1 2) ^ 2 + (x.deg1 1 - x.deg1 3) ^ 2 +
                (x.deg1 2 - x.deg1 3) ^ 2 = 0 := by
            have hsub : 3 * x.deg1 0 = -(x.deg1 1 + x.deg1 2 + x.deg1 3) := by linarith
            have hsq : (3 * x.deg1 0) ^ 2 = (-(x.deg1 1 + x.deg1 2 + x.deg1 3)) ^ 2 :=
              congrArg (· ^ 2) hsub
            linarith
          have h10 : x.deg1 1 = 0 := by nlinarith [sq_nonneg (x.deg1 1), sq_nonneg (x.deg1 2), sq_nonneg (x.deg1 3)]
          have h20 : x.deg1 2 = 0 := by nlinarith [sq_nonneg (x.deg1 1), sq_nonneg (x.deg1 2), sq_nonneg (x.deg1 3)]
          have h30 : x.deg1 3 = 0 := by nlinarith [sq_nonneg (x.deg1 1), sq_nonneg (x.deg1 2), sq_nonneg (x.deg1 3)]
          have h00 : x.deg1 0 = 0 := by linarith
          ext i
          · exact hx0
          · change x.deg1 i = 0; fin_cases i <;> assumption
          · exact hx2
  hr1 := by
    intro α hα β _ k hk1 hkd
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rcases hα with ⟨ha0, ha2, ha_pos, haa⟩
    have hαα_eq : u33Deg (α ^ (2 - 1 - 1) * β ^ (1 - 1) * α ^ 2) = u33Pair α.deg1 α.deg1 := by
      rw [pow_zero, pow_zero, one_mul, one_mul, sq]
      dsimp only [u33Deg]
      change α.deg0 * α.deg2 + α.deg2 * α.deg0 + u33Pair α.deg1 α.deg1 = _
      rw [ha0, ha2]; ring
    refine ⟨hαα_eq ▸ haa, fun x hx horth => ?_⟩
    rcases hx with ⟨hx0, hx2⟩
    rw [pow_zero, pow_zero, one_mul, one_mul] at horth ⊢
    have hax0 : u33Pair α.deg1 x.deg1 = 0 := by
      dsimp only [u33Deg] at horth
      change α.deg0 * x.deg2 + α.deg2 * x.deg0 + u33Pair α.deg1 x.deg1 = 0 at horth
      rw [ha0, ha2, hx0, hx2] at horth
      simpa using horth
    have hxx_eq : u33Deg (x * x) = u33Pair x.deg1 x.deg1 := by
      dsimp only [u33Deg]
      change x.deg0 * x.deg2 + x.deg2 * x.deg0 + u33Pair x.deg1 x.deg1 = _
      rw [hx0, hx2]; ring
    rw [hxx_eq]
    have hmul : (α.deg1 0) ^ 2 * u33Pair x.deg1 x.deg1 ≤ 0 := by
      have hcs :
          (α.deg1 1 * x.deg1 1 + α.deg1 2 * x.deg1 2 + α.deg1 3 * x.deg1 3) ^ 2 ≤
            (α.deg1 1 ^ 2 + α.deg1 2 ^ 2 + α.deg1 3 ^ 2) *
              (x.deg1 1 ^ 2 + x.deg1 2 ^ 2 + x.deg1 3 ^ 2) := by
        have hlag :
            (α.deg1 1 ^ 2 + α.deg1 2 ^ 2 + α.deg1 3 ^ 2) *
                (x.deg1 1 ^ 2 + x.deg1 2 ^ 2 + x.deg1 3 ^ 2) -
              (α.deg1 1 * x.deg1 1 + α.deg1 2 * x.deg1 2 + α.deg1 3 * x.deg1 3) ^ 2 =
            (α.deg1 1 * x.deg1 2 - α.deg1 2 * x.deg1 1) ^ 2 +
            (α.deg1 1 * x.deg1 3 - α.deg1 3 * x.deg1 1) ^ 2 +
            (α.deg1 2 * x.deg1 3 - α.deg1 3 * x.deg1 2) ^ 2 := by ring
        nlinarith [sq_nonneg (α.deg1 1 * x.deg1 2 - α.deg1 2 * x.deg1 1),
          sq_nonneg (α.deg1 1 * x.deg1 3 - α.deg1 3 * x.deg1 1),
          sq_nonneg (α.deg1 2 * x.deg1 3 - α.deg1 3 * x.deg1 2)]
      unfold u33Pair at haa hax0 ⊢
      have hax_eq : α.deg1 0 * x.deg1 0 =
          α.deg1 1 * x.deg1 1 + α.deg1 2 * x.deg1 2 + α.deg1 3 * x.deg1 3 := by
        linarith
      have hax_sq : (α.deg1 0) ^ 2 * (x.deg1 0) ^ 2 =
          (α.deg1 1 * x.deg1 1 + α.deg1 2 * x.deg1 2 + α.deg1 3 * x.deg1 3) ^ 2 := by
        have h := congrArg (· ^ 2) hax_eq
        linarith
      have hdiff_nn : 0 ≤ (α.deg1 0 ^ 2 - (α.deg1 1 ^ 2 + α.deg1 2 ^ 2 + α.deg1 3 ^ 2)) *
          (x.deg1 1 ^ 2 + x.deg1 2 ^ 2 + x.deg1 3 ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hsq : 0 < (α.deg1 0) ^ 2 := sq_pos_of_pos ha_pos
    nlinarith

/-- Membership of `u33ClassH` and `u33ClassBeta` inside the positive Kähler cone `u33NefCone`. -/
theorem u33_classes_in_nef :
    u33ClassH ∈ u33NefCone ∧ u33ClassBeta ∈ u33NefCone := by
  refine ⟨⟨rfl, rfl, by norm_num [u33ClassH], by norm_num [u33ClassH, u33Pair]⟩,
    ⟨rfl, rfl, by norm_num [u33ClassBeta], by norm_num [u33ClassBeta, u33Pair]⟩⟩

/-- **Verified `A^*(U_{3, 3})` Kähler & Log-Concavity Theorem (`u33_kahler_package_verified`):**
For `U_{3, 3}`, `u33ClassH` and `u33ClassBeta` yield exact reduced characteristic-polynomial
coefficients `[1, 2, 1]` and full coefficients `[1, 3, 3, 1]` satisfying log-concavity. -/
theorem u33_kahler_package_verified :
    mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 0 = 1 ∧
    mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 1 = 2 ∧
    mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 2 = 1 ∧
    fullCharPolyCoeffs 3 (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta) 0 = 1 ∧
    fullCharPolyCoeffs 3 (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta) 1 = 3 ∧
    fullCharPolyCoeffs 3 (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta) 2 = 3 ∧
    fullCharPolyCoeffs 3 (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta) 3 = 1 := by
  have hm0 : mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 0 = 1 := by
    change u33Deg (u33ClassH ^ 2 * u33ClassBeta ^ 0) = 1
    rw [pow_zero, mul_one, sq]
    change u33ClassH.deg0 * u33ClassH.deg2 + u33ClassH.deg2 * u33ClassH.deg0 +
      u33Pair u33ClassH.deg1 u33ClassH.deg1 = 1
    norm_num [u33ClassH, u33Pair]
  have hm1 : mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 1 = 2 := by
    change u33Deg (u33ClassH ^ 1 * u33ClassBeta ^ 1) = 2
    rw [pow_one, pow_one]
    change u33ClassH.deg0 * u33ClassBeta.deg2 + u33ClassH.deg2 * u33ClassBeta.deg0 +
      u33Pair u33ClassH.deg1 u33ClassBeta.deg1 = 2
    norm_num [u33ClassH, u33ClassBeta, u33Pair]
  have hm2 : mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 2 = 1 := by
    change u33Deg (u33ClassH ^ 0 * u33ClassBeta ^ 2) = 1
    rw [pow_zero, one_mul, sq]
    change u33ClassBeta.deg0 * u33ClassBeta.deg2 + u33ClassBeta.deg2 * u33ClassBeta.deg0 +
      u33Pair u33ClassBeta.deg1 u33ClassBeta.deg1 = 1
    norm_num [u33ClassBeta, u33Pair]
  refine ⟨hm0, hm1, hm2, ?_, ?_, ?_, ?_⟩
  · rw [fullCharPolyCoeffs_zero, hm0]
  · rw [fullCharPolyCoeffs_interior _ (by decide) (by decide), hm1, hm0]; norm_num
  · rw [fullCharPolyCoeffs_interior _ (by decide) (by decide), hm2, hm1]; norm_num
  · rw [fullCharPolyCoeffs_top (by decide), hm2]

/-- **Scope Boundary: Finite Graded `ℚ`-Algebra vs. `ℝ`-Sheaf / `GapL` Uniformity
(`ahk_finite_q_algebra_vs_real_sheaf_scope`):**
Finite graded `ℚ`-algebra Chow rings `A^*(M)` require only finite-dimensional `ℚ`-linear algebra
(no continuous real-sheaf topology, analytic varieties, or `GapL`/`BSS` uniformity claims). -/
theorem ahk_finite_q_algebra_vs_real_sheaf_scope :
    ∃ d : Nat, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (K : GradedKahlerAlgebra R d),
      ∀ α ∈ K.Nef, ∀ β ∈ K.Nef, ∀ k : Nat, 1 ≤ k → k < d →
        SatisfiesMasonI (mixedIntersection K α β) k :=
  ⟨2, U33Alg, inferInstance, inferInstance, u33KahlerAlgebra,
    fun _ hα _ hβ _ hk1 hkd => ahk_kahler_implies_reduced_charpoly_log_concave u33KahlerAlgebra hα hβ hk1 hkd⟩

end AHKChowRingAndLogConcavity

/-! ## Section 2: Vámos `V_8` Ingleton Obstruction & PSD Determinantal Refutation -/

section VamosIngletonAndBrandenObstruction

/-- The `5` circuit non-bases of size `4` of the Vámos matroid `V_8` on `Fin 8`:
`{0,1,2,3}, {0,1,4,5}, {2,3,4,5}, {2,3,6,7}, {4,5,6,7}`. -/
def vamosNonBasesList : List (List (Fin 8)) :=
  [[0, 1, 2, 3], [0, 1, 4, 5], [2, 3, 4, 5], [2, 3, 6, 7], [4, 5, 6, 7]]

/-- Fast Boolean membership test checking whether `b : List (Fin 8)` represents a valid basis
of `V_8` (`length = 4`, duplicate-free, and not equal modulo permutation to any of the `5`
Vámos non-bases). -/
def isVamosBasis (b : List (Fin 8)) : Bool :=
  decide (b.length = 4) && decide b.Nodup && !vamosNonBasesList.any (fun nb => listSetEq b nb)

/-- Canonical `65`-element list of all bases of the Vámos matroid `V_8`. -/
def vamosBasesList : List (List (Fin 8)) :=
  (listSubsetsOfCard 4 (List.finRange 8)).filter fun s =>
    !vamosNonBasesList.any fun nb => listSetEq s nb

/-- `Finset` of all `65` bases of the Vámos matroid `V_8`. -/
def vamosBases : Finset (Finset (Fin 8)) :=
  (vamosBasesList.map List.toFinset).toFinset

/-- Fast Boolean `M`-convexity verifier for `V_8` using `isVamosBasis` instead of quadratic list
scans during kernel reduction. -/
def isVamosMConvexFast : Bool :=
  vamosBasesList.all fun b₁ =>
    vamosBasesList.all fun b₂ =>
      b₁.all fun i =>
        if listSetMem i b₂ then true
        else b₂.any fun j =>
          !listSetMem j b₁ && isVamosBasis (j :: b₁.filter (fun x => decide (x ≠ i)))

/-- Choice-free kernel-checked verification that `V_8` has `65` bases and satisfies `M`-convexity
(`isVamosMConvexFast = true`). -/
theorem vamos_mconvex_decide :
    vamosBasesList.length = 65 ∧ isVamosMConvexFast = true := by
  decide

private theorem isVamosBasis_sound (b : List (Fin 8)) (hb : isVamosBasis b = true) :
    b.toFinset ∈ vamosBases := by
  unfold isVamosBasis at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  rcases hb with ⟨⟨hlen, hnd⟩, hnot_nb⟩
  have hmem_fin : b.toFinset ⊆ (List.finRange 8).toFinset := fun x _ =>
    List.mem_toFinset.mpr (List.mem_finRange x)
  have hcard : b.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_listSubsetsOfCard (List.finRange 8) 4 b.toFinset hmem_fin hcard
  have hs_not : vamosNonBasesList.any (fun nb => listSetEq s nb) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨nb, hnb, heq⟩ := htrue
    have hbeq : listSetEq b nb = true :=
      (listSetEq_iff b nb).mpr (hs_eq.symm.trans ((listSetEq_iff s nb).mp heq))
    have hmem_any : vamosNonBasesList.any (fun nb => listSetEq b nb) = true :=
      List.any_eq_true.mpr ⟨nb, hnb, hbeq⟩
    rw [hnot_nb] at hmem_any
    cases hmem_any
  unfold vamosBases vamosBasesList
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs_mem, ?_⟩, hs_eq⟩)
  simp [hs_not]

/-- Concrete Vámos matroid `V_8` (`8` elements, rank `4`, `65` bases, `5` circuit non-bases),
with choice-free kernel-verified `M`-convexity (`vamos_mconvex_decide`). -/
def vamosMatroid : FinMatroid 8 where
  rank := 4
  bases := vamosBases
  nonempty := listBases_nonempty [0, 1, 2, 4] vamosBasesList (by decide)
  homog := isHomogList_sound 4 vamosBasesList (by decide)
  mconvex := by
    have hm := vamos_mconvex_decide.2
    unfold isVamosMConvexFast at hm
    simp only [List.all_eq_true] at hm
    intro S₁ hS₁ S₂ hS₂ i hi₁ hi₂
    simp only [vamosBases, List.mem_toFinset, List.mem_map] at hS₁ hS₂
    obtain ⟨b₁, hb₁, rfl⟩ := hS₁
    obtain ⟨b₂, hb₂, rfl⟩ := hS₂
    have hi_mem : i ∈ b₁ := List.mem_toFinset.mp hi₁
    have hcheck := hm b₁ hb₁ b₂ hb₂ i hi_mem
    have hi_not : listSetMem i b₂ = false :=
      Bool.eq_false_iff.mpr fun ht => hi₂ ((listSetMem_iff i b₂).mp ht)
    simp only [hi_not, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hcheck
    obtain ⟨j, hj₂, hj_not1, hj_vb⟩ := hcheck
    have hj_mem : j ∈ b₂.toFinset := List.mem_toFinset.mpr hj₂
    have hj_not : j ∉ b₁.toFinset := fun hmem => by
      have ht := (listSetMem_iff j b₁).mpr hmem
      rw [hj_not1] at ht
      cases ht
    have hins : insert j (b₁.toFinset.erase i) =
        (j :: b₁.filter (fun x => decide (x ≠ i))).toFinset := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, List.mem_cons,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨hne, hm⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hne⟩
      · rintro (rfl | ⟨hm, hne⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm⟩
    refine ⟨j, hj_mem, hj_not, ?_⟩
    rw [hins]
    exact isVamosBasis_sound _ hj_vb

/-- Exact number of bases (`65`) of the Vámos matroid `V_8`. -/
theorem vamosBases_card : vamosMatroid.bases.card = 65 := by
  have hnd : (vamosBasesList.map List.toFinset).Nodup := by
    have hpw : vamosBasesList.Pairwise (fun a b => listSetEq a b = false) := by decide
    have hmap : (vamosBasesList.map List.toFinset).Pairwise (· ≠ ·) :=
      List.pairwise_map.mpr (hpw.imp fun h => fun heq => by
        have ht := (listSetEq_iff _ _).mpr heq
        rw [ht] at h
        cases h)
    exact hmap
  change vamosBases.card = 65
  unfold vamosBases
  rw [List.toFinset_card_of_nodup hnd, List.length_map, vamos_mconvex_decide.1]

/-- Computable rank counter over `List (List (Fin n))`: computes `max_{b ∈ B} |S ∩ b|`. -/
def listRankOf {n : Nat} (B : List (List (Fin n))) (S : List (Fin n)) : Nat :=
  B.foldl (fun mx b => max mx (b.filter fun x => listSetMem x S).length) 0

private theorem list_foldl_max_eq_sup {n : Nat} (S : List (Fin n)) :
    ∀ (B : List (List (Fin n))) (acc : Nat),
      (∀ b ∈ B, b.Nodup) →
      B.foldl (fun mx b => max mx (b.filter fun x => listSetMem x S).length) acc =
        max acc ((B.map List.toFinset).toFinset.sup fun T => (S.toFinset ∩ T).card)
  | [], acc, _ => by simp
  | b :: B, acc, hnd => by
      have hb_nd : b.Nodup := hnd b List.mem_cons_self
      have hcard_b : (S.toFinset ∩ b.toFinset).card = (b.filter fun x => listSetMem x S).length := by
        have hflt_nd : (b.filter fun x => listSetMem x S).Nodup := hb_nd.filter _
        rw [← List.toFinset_card_of_nodup hflt_nd]
        congr 1
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_filter, listSetMem_iff]
        exact and_comm
      rw [List.foldl_cons, list_foldl_max_eq_sup S B _ (fun a ha => hnd a (List.mem_cons_of_mem _ ha))]
      simp only [List.map_cons, List.toFinset_cons, Finset.sup_insert]
      rw [hcard_b, Nat.max_assoc]

/-- Equivalence between `M.rankOf S.toFinset` and the computable list rank `listRankOf B S` when
`M.bases = (B.map List.toFinset).toFinset` and every `b ∈ B` is duplicate-free. -/
theorem rankOf_eq_listRankOf {n : Nat} (M : FinMatroid n) (B : List (List (Fin n)))
    (hB : M.bases = (B.map List.toFinset).toFinset) (hnd : ∀ b ∈ B, b.Nodup)
    (S : List (Fin n)) :
    M.rankOf S.toFinset = listRankOf B S := by
  unfold FinMatroid.rankOf listRankOf
  rw [hB, list_foldl_max_eq_sup S B 0 hnd, Nat.zero_max]

private theorem foldl_max_le {α : Type*} (f : α → Nat) (r : Nat) :
    ∀ (L : List α) (acc : Nat), acc ≤ r → (∀ a ∈ L, f a ≤ r) →
      L.foldl (fun mx a => max mx (f a)) acc ≤ r
  | [], _, hacc, _ => hacc
  | a :: L, acc, hacc, hL =>
      foldl_max_le f r L (max acc (f a))
        (Nat.max_le.mpr ⟨hacc, hL a List.mem_cons_self⟩)
        fun b hb => hL b (List.mem_cons_of_mem _ hb)

private theorem foldl_max_ge_acc {α : Type*} (f : α → Nat) :
    ∀ (L : List α) (acc : Nat), acc ≤ L.foldl (fun mx a => max mx (f a)) acc
  | [], _ => le_rfl
  | a :: L, acc => le_trans (Nat.le_max_left acc (f a)) (foldl_max_ge_acc f L _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → Nat) (r : Nat) :
    ∀ (L : List α) (acc : Nat), (∃ a ∈ L, f a = r) →
      r ≤ L.foldl (fun mx a => max mx (f a)) acc
  | [], _, ⟨_, h, _⟩ => nomatch h
  | a :: L, acc, ⟨b, hb, hfb⟩ => by
      rcases List.mem_cons.mp hb with rfl | hbL
      · rw [← hfb]
        exact le_trans (Nat.le_max_right acc (f b)) (foldl_max_ge_acc f L _)
      · exact foldl_max_ge_mem f r L _ ⟨b, hbL, hfb⟩

private theorem listRankOf_eq_of_check {n : Nat} (B : List (List (Fin n)))
    (S : List (Fin n)) (r : Nat)
    (h : (B.all (fun b => decide ((b.filter fun x => listSetMem x S).length ≤ r)) &&
          B.any (fun b => decide ((b.filter fun x => listSetMem x S).length = r))) = true) :
    listRankOf B S = r := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact le_antisymm (foldl_max_le _ r B 0 (Nat.zero_le r) h.1)
    (foldl_max_ge_mem _ r B 0 h.2)

private def vamosCheckRank (S : List (Fin 8)) (r : Nat) : Bool :=
  vamosBasesList.all (fun b => decide ((b.filter fun x => listSetMem x S).length ≤ r)) &&
  vamosBasesList.any (fun b => decide ((b.filter fun x => listSetMem x S).length = r))

private theorem vamos_ingleton_ranks_decide :
    vamosCheckRank [2, 3] 2 = true ∧
    vamosCheckRank [4, 5] 2 = true ∧
    vamosCheckRank [0, 1, 6, 7] 4 = true ∧
    vamosCheckRank [0, 1, 2, 3, 4, 5] 4 = true ∧
    vamosCheckRank [2, 3, 4, 5, 6, 7] 4 = true ∧
    vamosCheckRank [2, 3, 4, 5] 3 = true ∧
    vamosCheckRank [0, 1, 2, 3] 3 = true ∧
    vamosCheckRank [2, 3, 6, 7] 3 = true ∧
    vamosCheckRank [0, 1, 4, 5] 3 = true ∧
    vamosCheckRank [4, 5, 6, 7] 3 = true := by
  decide

/-- Exact Vámos rank values for the four Ingleton pairs `{2,3}, {4,5}, {0,1}, {6,7}` proving
**Ingleton's inequality fails (`16 > 15`)** on `vamosMatroid` (choice-free `decide` on
`vamosCheckRank`). -/
theorem vamos_violates_ingleton :
    let vA : Finset (Fin 8) := ({2, 3} : Finset (Fin 8))
    let vB : Finset (Fin 8) := ({4, 5} : Finset (Fin 8))
    let vC : Finset (Fin 8) := ({0, 1} : Finset (Fin 8))
    let vD : Finset (Fin 8) := ({6, 7} : Finset (Fin 8))
    vamosMatroid.rankOf vA = 2 ∧
    vamosMatroid.rankOf vB = 2 ∧
    vamosMatroid.rankOf (vC ∪ vD) = 4 ∧
    vamosMatroid.rankOf (vA ∪ vB ∪ vC) = 4 ∧
    vamosMatroid.rankOf (vA ∪ vB ∪ vD) = 4 ∧
    vamosMatroid.rankOf (vA ∪ vB) = 3 ∧
    vamosMatroid.rankOf (vA ∪ vC) = 3 ∧
    vamosMatroid.rankOf (vA ∪ vD) = 3 ∧
    vamosMatroid.rankOf (vB ∪ vC) = 3 ∧
    vamosMatroid.rankOf (vB ∪ vD) = 3 ∧
    vamosMatroid.rankOf (vA ∪ vB) + vamosMatroid.rankOf (vA ∪ vC) +
      vamosMatroid.rankOf (vA ∪ vD) + vamosMatroid.rankOf (vB ∪ vC) +
      vamosMatroid.rankOf (vB ∪ vD) <
    vamosMatroid.rankOf vA + vamosMatroid.rankOf vB + vamosMatroid.rankOf (vC ∪ vD) +
      vamosMatroid.rankOf (vA ∪ vB ∪ vC) + vamosMatroid.rankOf (vA ∪ vB ∪ vD) := by
  have hnd : ∀ b ∈ vamosBasesList, b.Nodup := by
    have hb : vamosBasesList.all (fun b => decide b.Nodup) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hb
    exact hb
  have hrk : ∀ S : List (Fin 8), vamosMatroid.rankOf S.toFinset = listRankOf vamosBasesList S :=
    fun S => rankOf_eq_listRankOf vamosMatroid vamosBasesList rfl hnd S
  have hA : vamosMatroid.rankOf ({2, 3} : Finset (Fin 8)) = 2 := by
    rw [show ({2, 3} : Finset (Fin 8)) = ([2, 3] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false], hrk]
    exact listRankOf_eq_of_check vamosBasesList [2, 3] 2 vamos_ingleton_ranks_decide.1
  have hB : vamosMatroid.rankOf ({4, 5} : Finset (Fin 8)) = 2 := by
    rw [show ({4, 5} : Finset (Fin 8)) = ([4, 5] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false], hrk]
    exact listRankOf_eq_of_check vamosBasesList [4, 5] 2 vamos_ingleton_ranks_decide.2.1
  have hCD : vamosMatroid.rankOf (({0, 1} : Finset (Fin 8)) ∪ {6, 7}) = 4 := by
    rw [show (({0, 1} : Finset (Fin 8)) ∪ {6, 7}) = ([0, 1, 6, 7] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [0, 1, 6, 7] 4
      vamos_ingleton_ranks_decide.2.2.1
  have hABC : vamosMatroid.rankOf (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {0, 1}) = 4 := by
    rw [show (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {0, 1}) =
      ([0, 1, 2, 3, 4, 5] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [0, 1, 2, 3, 4, 5] 4
      vamos_ingleton_ranks_decide.2.2.2.1
  have hABD : vamosMatroid.rankOf (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {6, 7}) = 4 := by
    rw [show (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {6, 7}) =
      ([2, 3, 4, 5, 6, 7] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [2, 3, 4, 5, 6, 7] 4
      vamos_ingleton_ranks_decide.2.2.2.2.1
  have hAB : vamosMatroid.rankOf (({2, 3} : Finset (Fin 8)) ∪ {4, 5}) = 3 := by
    rw [show (({2, 3} : Finset (Fin 8)) ∪ {4, 5}) = ([2, 3, 4, 5] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [2, 3, 4, 5] 3
      vamos_ingleton_ranks_decide.2.2.2.2.2.1
  have hAC : vamosMatroid.rankOf (({2, 3} : Finset (Fin 8)) ∪ {0, 1}) = 3 := by
    rw [show (({2, 3} : Finset (Fin 8)) ∪ {0, 1}) = ([0, 1, 2, 3] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [0, 1, 2, 3] 3
      vamos_ingleton_ranks_decide.2.2.2.2.2.2.1
  have hAD : vamosMatroid.rankOf (({2, 3} : Finset (Fin 8)) ∪ {6, 7}) = 3 := by
    rw [show (({2, 3} : Finset (Fin 8)) ∪ {6, 7}) = ([2, 3, 6, 7] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [2, 3, 6, 7] 3
      vamos_ingleton_ranks_decide.2.2.2.2.2.2.2.1
  have hBC : vamosMatroid.rankOf (({4, 5} : Finset (Fin 8)) ∪ {0, 1}) = 3 := by
    rw [show (({4, 5} : Finset (Fin 8)) ∪ {0, 1}) = ([0, 1, 4, 5] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [0, 1, 4, 5] 3
      vamos_ingleton_ranks_decide.2.2.2.2.2.2.2.2.1
  have hBD : vamosMatroid.rankOf (({4, 5} : Finset (Fin 8)) ∪ {6, 7}) = 3 := by
    rw [show (({4, 5} : Finset (Fin 8)) ∪ {6, 7}) = ([4, 5, 6, 7] : List (Fin 8)).toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false]
      fin_cases x <;> decide, hrk]
    exact listRankOf_eq_of_check vamosBasesList [4, 5, 6, 7] 3
      vamos_ingleton_ranks_decide.2.2.2.2.2.2.2.2.2
  refine ⟨hA, hB, hCD, hABC, hABD, hAB, hAC, hAD, hBC, hBD, ?_⟩
  omega

/-- **Ingleton's Inequality for Linear Subspaces (`ingleton_ineq_of_subspace_rank`):**
Over **every** division ring `F` and finite-dimensional `F`-vector space `V`, any four subspaces
`V₁, V₂, V₃, V₄ ≤ V` obey:
`dim(V₁) + dim(V₂) + dim(V₃ ⊔ V₄) + dim(V₁ ⊔ V₂ ⊔ V₃) + dim(V₁ ⊔ V₂ ⊔ V₄) ≤`
`dim(V₁ ⊔ V₂) + dim(V₁ ⊔ V₃) + dim(V₁ ⊔ V₄) + dim(V₂ ⊔ V₃) + dim(V₂ ⊔ V₄)`. -/
theorem ingleton_ineq_of_subspace_rank {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (V₁ V₂ V₃ V₄ : Submodule F V) :
    Module.finrank F V₁ + Module.finrank F V₂ + Module.finrank F ↥(V₃ ⊔ V₄) +
      Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) ≤
    Module.finrank F ↥(V₁ ⊔ V₂) + Module.finrank F ↥(V₁ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₄) +
      Module.finrank F ↥(V₂ ⊔ V₃) + Module.finrank F ↥(V₂ ⊔ V₄) := by
  let A : Submodule F V := (V₁ ⊔ V₃) ⊓ (V₂ ⊔ V₃)
  let B : Submodule F V := (V₁ ⊔ V₄) ⊓ (V₂ ⊔ V₄)
  have h3_le : V₃ ≤ A := le_inf le_sup_right le_sup_right
  have h4_le : V₄ ≤ B := le_inf le_sup_right le_sup_right
  have h12_le_A : V₁ ⊓ V₂ ≤ A :=
    le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
  have h12_le_B : V₁ ⊓ V₂ ≤ B :=
    le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
  have h34_le : Module.finrank F ↥(V₃ ⊔ V₄) ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono (sup_le (h3_le.trans le_sup_left) (h4_le.trans le_sup_right))
  have h12_le : Module.finrank F ↥(V₁ ⊓ V₂) ≤ Module.finrank F ↥(A ⊓ B) :=
    Submodule.finrank_mono (le_inf h12_le_A h12_le_B)
  have hAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hA := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₃) (V₂ ⊔ V₃)
  have hB := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₄) (V₂ ⊔ V₄)
  have h12 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have hsup3 : (V₁ ⊔ V₃) ⊔ (V₂ ⊔ V₃) = V₁ ⊔ V₂ ⊔ V₃ := by ac_nf
  have hsup4 : (V₁ ⊔ V₄) ⊔ (V₂ ⊔ V₄) = V₁ ⊔ V₂ ⊔ V₄ := by ac_nf
  rw [hsup3] at hA
  rw [hsup4] at hB
  change Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) + Module.finrank F ↥A =
    Module.finrank F ↥(V₁ ⊔ V₃) + Module.finrank F ↥(V₂ ⊔ V₃) at hA
  change Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) + Module.finrank F ↥B =
    Module.finrank F ↥(V₁ ⊔ V₄) + Module.finrank F ↥(V₂ ⊔ V₄) at hB
  omega

/-- **Unconditional Non-Representability of `V_8` Over Every Field (`vamos_not_linear_representable`):**
Over **every** division ring `F` and finite-dimensional `F`-vector space `V`, no vector assignment
`w : Fin 8 → V` satisfies `dim(span(w(S))) = vamosMatroid.rankOf S` for all `S ⊆ Fin 8`. -/
theorem vamos_not_linear_representable (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (w : Fin 8 → V) :
    ¬ (∀ S : Finset (Fin 8), Module.finrank F ↥(Submodule.span F (w '' (S : Set (Fin 8)))) =
      vamosMatroid.rankOf S) := by
  intro hrep
  let sp : Finset (Fin 8) → Submodule F V := fun S => Submodule.span F (w '' (S : Set (Fin 8)))
  have hsp_union : ∀ S₁ S₂ : Finset (Fin 8), sp (S₁ ∪ S₂) = sp S₁ ⊔ sp S₂ := fun S₁ S₂ => by
    dsimp only [sp]
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  let vA : Finset (Fin 8) := ({2, 3} : Finset (Fin 8))
  let vB : Finset (Fin 8) := ({4, 5} : Finset (Fin 8))
  let vC : Finset (Fin 8) := ({0, 1} : Finset (Fin 8))
  let vD : Finset (Fin 8) := ({6, 7} : Finset (Fin 8))
  have hing := ingleton_ineq_of_subspace_rank (sp vA) (sp vB) (sp vC) (sp vD)
  rw [← hsp_union vC vD, ← hsp_union vA vB, ← hsp_union (vA ∪ vB) vC,
    ← hsp_union (vA ∪ vB) vD, ← hsp_union vA vC, ← hsp_union vA vD,
    ← hsp_union vB vC, ← hsp_union vB vD] at hing
  dsimp only [sp] at hing
  simp only [hrep] at hing
  dsimp only [vA, vB, vC, vD] at hing
  have hviol := vamos_violates_ingleton.2.2.2.2.2.2.2.2.2.2
  omega

/-- Symmetric positive semidefinite matrix predicate over `ℚ`:
`Mᵀ = M` and `0 ≤ v ⬝ᵥ (M *ᵥ v)` for every `v : Fin m → ℚ`. -/
def IsSymmetricPSD {m : Nat} (M : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  Mᵀ = M ∧ ∀ v : Fin m → ℚ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

private theorem dotProduct_self_eq_zero_q {m : Nat} (w : Fin m → ℚ) (h : w ⬝ᵥ w = 0) :
    w = 0 := by
  have hsum : ∑ i : Fin m, w i * w i = 0 := h
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i * w i := fun i _ => mul_self_nonneg (w i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  funext i
  exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))

private theorem dotProduct_mulVec_symm_q {m : Nat} {M : Matrix (Fin m) (Fin m) ℚ}
    (hT : Mᵀ = M) (v w : Fin m → ℚ) :
    v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
  unfold Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : M j i = M i j := congrFun (congrFun hT i) j
  rw [hij]; ring

private theorem psd_quad_zero_imp_mulVec_zero {m : Nat} {M : Matrix (Fin m) (Fin m) ℚ}
    (hM : IsSymmetricPSD M) {v : Fin m → ℚ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  let w := M *ᵥ v
  have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hww_eq0 : w ⬝ᵥ w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hww_nn (Ne.symm hne)
    let t : ℚ := -(w ⬝ᵥ (M *ᵥ w)) / (2 * (w ⬝ᵥ w)) - 1
    have hq := hM.2 (t • v + w)
    have hsym_vw : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ w := dotProduct_mulVec_symm_q hM.1 v w
    have hsym_wv : w ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ w := rfl
    have hexp :
        (t • v + w) ⬝ᵥ (M *ᵥ (t • v + w)) =
          t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) + t * (v ⬝ᵥ (M *ᵥ w)) +
            t * (w ⬝ᵥ (M *ᵥ v)) + w ⬝ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      ring
    rw [hexp, hv, hsym_vw, hsym_wv] at hq
    have hneg : 2 * t * (w ⬝ᵥ w) + w ⬝ᵥ (M *ᵥ w) = -(2 * (w ⬝ᵥ w)) := by
      dsimp only [t]
      field_simp [ne_of_gt hpos]
      ring
    linarith
  exact dotProduct_self_eq_zero_q w hww_eq0

/-- **Symmetric PSD Range-Sum Identity (`psd_sum_range_eq_iSup_range`):**
For any finite family of symmetric PSD matrices `A : Fin n → Matrix (Fin m) (Fin m) ℚ` and any
subset `S ⊆ Fin n`,
`LinearMap.range (∑ i ∈ S, A i).mulVecLin = ⨆ i ∈ S, LinearMap.range (A i).mulVecLin`,
and hence `(∑ i ∈ S, A i).rank = Module.finrank ℚ ↥(⨆ i ∈ S, LinearMap.range (A i).mulVecLin)`. -/
theorem psd_sum_range_eq_iSup_range {n m : Nat} (A : Fin n → Matrix (Fin m) (Fin m) ℚ)
    (hPSD : ∀ i : Fin n, IsSymmetricPSD (A i)) (S : Finset (Fin n)) :
    LinearMap.range (∑ i ∈ S, A i).mulVecLin = ⨆ i ∈ S, LinearMap.range (A i).mulVecLin ∧
    (∑ i ∈ S, A i).rank = Module.finrank ℚ ↥(⨆ i ∈ S, LinearMap.range (A i).mulVecLin) := by
  let M_S : Matrix (Fin m) (Fin m) ℚ := ∑ i ∈ S, A i
  let U : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ S, LinearMap.range (A i).mulVecLin
  have hle : LinearMap.range M_S.mulVecLin ≤ U := by
    rintro y ⟨v, rfl⟩
    change M_S *ᵥ v ∈ U
    have hsum : M_S *ᵥ v = ∑ i ∈ S, (A i *ᵥ v) := by
      dsimp only [M_S]
      rw [Matrix.sum_mulVec]
    rw [hsum]
    refine Submodule.sum_mem U fun i hi => ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨v, rfl⟩)
  have hdisj : Disjoint U (LinearMap.ker M_S.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro u huU huKer
    have hMu0 : M_S *ᵥ u = 0 := huKer
    have hdot0 : u ⬝ᵥ (M_S *ᵥ u) = 0 := by rw [hMu0, dotProduct_zero]
    have hsum_dot : ∑ i ∈ S, u ⬝ᵥ (A i *ᵥ u) = 0 := by
      have hvec : M_S *ᵥ u = ∑ i ∈ S, (A i *ᵥ u) := by
        dsimp only [M_S]; rw [Matrix.sum_mulVec]
      rw [hvec, dotProduct_sum] at hdot0
      exact hdot0
    have hnn : ∀ i ∈ S, 0 ≤ u ⬝ᵥ (A i *ᵥ u) := fun i _ => (hPSD i).2 u
    have hzero_i := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_dot
    have hA_u0 : ∀ i ∈ S, A i *ᵥ u = 0 := fun i hi =>
      psd_quad_zero_imp_mulVec_zero (hPSD i) (hzero_i i hi)
    have horth_U : ∀ x ∈ U, x ⬝ᵥ u = 0 := by
      let W : Submodule ℚ (Fin m → ℚ) :=
        { carrier := {x | x ⬝ᵥ u = 0},
          add_mem' := fun {a b} ha hb => by change (a + b) ⬝ᵥ u = 0; rw [add_dotProduct, ha, hb, add_zero],
          zero_mem' := zero_dotProduct u,
          smul_mem' := fun c {a} ha => by change (c • a) ⬝ᵥ u = 0; rw [smul_dotProduct, ha, smul_zero] }
      have hUW : U ≤ W := by
        refine iSup₂_le fun i hi => ?_
        rintro x ⟨v, rfl⟩
        change (A i *ᵥ v) ⬝ᵥ u = 0
        calc
          (A i *ᵥ v) ⬝ᵥ u = u ⬝ᵥ (A i *ᵥ v) := dotProduct_comm _ _
          _ = (A i *ᵥ u) ⬝ᵥ v := dotProduct_mulVec_symm_q (hPSD i).1 u v
          _ = 0 ⬝ᵥ v := by rw [hA_u0 i hi]
          _ = 0 := zero_dotProduct v
      exact fun x hx => hUW hx
    exact dotProduct_self_eq_zero_q u (horth_U u huU)
  have hle_fin : Module.finrank ℚ ↥U ≤ Module.finrank ℚ ↥(LinearMap.range M_S.mulVecLin) := by
    have hd1 := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    have hd2 := LinearMap.finrank_range_add_finrank_ker M_S.mulVecLin
    omega
  have heq : LinearMap.range M_S.mulVecLin = U :=
    Submodule.eq_of_le_of_finrank_le hle hle_fin
  refine ⟨heq, ?_⟩
  change Module.finrank ℚ ↥(LinearMap.range M_S.mulVecLin) = _
  rw [heq]

/-- **Brändén (`Adv. Math.` 2011) Obstruction to Definite PSD Linear Determinantal Representations
(`vamos_no_psd_linear_det_rep`):**
Vámos `V_8` admits **no** symmetric positive semidefinite matrices `A₀, …, A₇` over `ℚ` whose pencil
`I + ∑ x_i A_i` realizes `vamosMatroid`'s rank function `(∑_{i ∈ S} A_i).rank = r_{V_8}(S)`. -/
theorem vamos_no_psd_linear_det_rep (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ)
    (hPSD : ∀ i : Fin 8, IsSymmetricPSD (A i)) :
    ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S) := by
  intro hrep
  let U : Finset (Fin 8) → Submodule ℚ (Fin m → ℚ) :=
    fun S => ⨆ i ∈ S, LinearMap.range (A i).mulVecLin
  have hU_union : ∀ S₁ S₂ : Finset (Fin 8), U (S₁ ∪ S₂) = U S₁ ⊔ U S₂ := fun S₁ S₂ => by
    dsimp only [U]
    simp only [Finset.mem_union, iSup_or, iSup_sup_eq]
  have hU_rank : ∀ S : Finset (Fin 8), Module.finrank ℚ ↥(U S) = vamosMatroid.rankOf S := fun S => by
    rw [← (psd_sum_range_eq_iSup_range A hPSD S).2, hrep S]
  let vA : Finset (Fin 8) := ({2, 3} : Finset (Fin 8))
  let vB : Finset (Fin 8) := ({4, 5} : Finset (Fin 8))
  let vC : Finset (Fin 8) := ({0, 1} : Finset (Fin 8))
  let vD : Finset (Fin 8) := ({6, 7} : Finset (Fin 8))
  have hing := ingleton_ineq_of_subspace_rank (U vA) (U vB) (U vC) (U vD)
  rw [← hU_union vC vD, ← hU_union vA vB, ← hU_union (vA ∪ vB) vC,
    ← hU_union (vA ∪ vB) vD, ← hU_union vA vC, ← hU_union vA vD,
    ← hU_union vB vC, ← hU_union vB vD] at hing
  simp only [hU_rank] at hing
  dsimp only [vA, vB, vC, vD] at hing
  have hviol := vamos_violates_ingleton.2.2.2.2.2.2.2.2.2.2
  omega

/-- Base-`3` monomial encoding `∑_{i ∈ s} 3^{i.1}` of a subset `s ⊆ Fin 8`. -/
def encodeList3 {n : Nat} (s : List (Fin n)) : Nat :=
  (s.map fun i => 3 ^ i.1).sum

/-- Depth-8 ternary polynomial trie storing integer coefficients by degree `{0, 1, 2}` per
variable `x_0, ..., x_7`, enabling fast kernel-reducible multilinear arithmetic with zero
`Nat.mod` / `Nat.div` overhead. -/
inductive PolyTrie where
  -- Empty subtree representing the zero polynomial.
  | empty : PolyTrie
  -- Scalar integer leaf at depth `0`.
  | leaf : Int → PolyTrie
  -- Ternary branch splitting on exponent `0`, `1`, or `2` of the current variable.
  | node : PolyTrie → PolyTrie → PolyTrie → PolyTrie

/-- Pointwise polynomial addition on `PolyTrie`. -/
def ptAdd : PolyTrie → PolyTrie → PolyTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf u, .leaf v => .leaf (u + v)
  | .node a0 a1 a2, .node b0 b1 b2 => .node (ptAdd a0 b0) (ptAdd a1 b1) (ptAdd a2 b2)
  | _, _ => .empty

/-- Pointwise polynomial subtraction on `PolyTrie`. -/
def ptSub : PolyTrie → PolyTrie → PolyTrie
  | t, .empty => t
  | .empty, .leaf v => .leaf (-v)
  | .empty, .node b0 b1 b2 => .node (ptSub .empty b0) (ptSub .empty b1) (ptSub .empty b2)
  | .leaf u, .leaf v => .leaf (u - v)
  | .node a0 a1 a2, .node b0 b1 b2 => .node (ptSub a0 b0) (ptSub a1 b1) (ptSub a2 b2)
  | _, _ => .empty

/-- Fast multilinear polynomial multiplication on `PolyTrie` (exact when both inputs have empty
degree-`2` branches). -/
def ptMulML : PolyTrie → PolyTrie → PolyTrie
  | .empty, _ => .empty
  | _, .empty => .empty
  | .leaf u, .leaf v => .leaf (u * v)
  | .node a0 a1 _, .node b0 b1 _ =>
      .node (ptMulML a0 b0) (ptAdd (ptMulML a0 b1) (ptMulML a1 b0)) (ptMulML a1 b1)
  | _, _ => .empty

/-- Decision predicate checking whether every leaf coefficient in a `PolyTrie` is `≥ 0`. -/
def ptNonneg : PolyTrie → Bool
  | .empty => true
  | .leaf u => decide (0 ≤ u)
  | .node c0 c1 c2 => ptNonneg c0 && ptNonneg c1 && ptNonneg c2

private def listMemNat (v : Nat) (b : List Nat) : Bool :=
  b.any fun x => decide (x = v)

/-- Insert monomial `+1` for subset `b` across `r` remaining variables starting at index `v`. -/
def ptInsertUp : Nat → Nat → List Nat → PolyTrie → PolyTrie
  | 0, _, _, .empty => .leaf 1
  | 0, _, _, .leaf u => .leaf (u + 1)
  | 0, _, _, t => t
  | r + 1, v, b, .empty =>
      let sub := ptInsertUp r (v + 1) b .empty
      if listMemNat v b then .node .empty sub .empty else .node sub .empty .empty
  | r + 1, v, b, .node c0 c1 c2 =>
      if listMemNat v b then .node c0 (ptInsertUp r (v + 1) b c1) c2
      else .node (ptInsertUp r (v + 1) b c0) c1 c2
  | _ + 1, _, _, t@(.leaf _) => t

/-- Build the multilinear basis generating polynomial `f_B` over `Fin 8` as a `PolyTrie`. -/
def ptOfBases (B : List (List (Fin 8))) : PolyTrie :=
  B.foldl (fun t b => ptInsertUp 8 0 (b.map Fin.val) t) .empty

/-- Partial derivative `∂ / ∂ x_v` on a multilinear `PolyTrie`. -/
def ptDeriv : PolyTrie → Nat → PolyTrie
  | .empty, _ => .empty
  | .leaf _, _ => .empty
  | .node _ c1 _, 0 => .node c1 .empty .empty
  | .node c0 c1 _, v + 1 => .node (ptDeriv c0 v) (ptDeriv c1 v) .empty

/-- Coefficient `[x^k]` at depth `d` of a `PolyTrie` indexed by base-`3` monomial code `k`. -/
def ptCoeff : Nat → PolyTrie → Nat → Int
  | 0, .leaf u, k => if k == 0 then u else 0
  | 0, _, _ => 0
  | d + 1, .node c0 c1 c2, k =>
      match k % 3 with
      | 0 => ptCoeff d c0 (k / 3)
      | 1 => ptCoeff d c1 (k / 3)
      | _ => ptCoeff d c2 (k / 3)
  | _ + 1, _, _ => 0

private inductive PTValid : Nat → PolyTrie → Prop where
  | empty (d : Nat) : PTValid d .empty
  | leaf (u : Int) : PTValid 0 (.leaf u)
  | node {d : Nat} {c0 c1 c2 : PolyTrie} :
      PTValid d c0 → PTValid d c1 → PTValid d c2 → PTValid (d + 1) (.node c0 c1 c2)

private inductive PTMultilinear : Nat → PolyTrie → Prop where
  | empty (d : Nat) : PTMultilinear d .empty
  | leaf (u : Int) : PTMultilinear 0 (.leaf u)
  | node {d : Nat} {c0 c1 : PolyTrie} :
      PTMultilinear d c0 → PTMultilinear d c1 → PTMultilinear (d + 1) (.node c0 c1 .empty)

private theorem ptMultilinear_valid {d : Nat} {t : PolyTrie} (h : PTMultilinear d t) :
    PTValid d t := by
  induction h with
  | empty d => exact PTValid.empty d
  | leaf u => exact PTValid.leaf u
  | node _ _ ih0 ih1 => exact PTValid.node ih0 ih1 (PTValid.empty _)

private theorem ptCoeff_empty (d k : Nat) : ptCoeff d .empty k = 0 := by
  cases d <;> rfl

private theorem ptCoeff_ml_two {d k : Nat} {c0 c1 : PolyTrie} (hk : k % 3 = 2) :
    ptCoeff (d + 1) (.node c0 c1 .empty) k = 0 := by
  simp [ptCoeff, hk, ptCoeff_empty]

private theorem ptCoeff_ge_pow (d : Nat) (t : PolyTrie) (k : Nat)
    (ht : PTValid d t) (hk : 3 ^ d ≤ k) : ptCoeff d t k = 0 := by
  induction d generalizing t k with
  | zero =>
      cases ht with
      | empty => rfl
      | leaf u =>
          simp only [Nat.pow_zero] at hk
          have hk0 : (k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [ptCoeff, hk0]
  | succ d ih =>
      cases ht with
      | empty => rfl
      | node h0 h1 h2 =>
          have hk3 : 3 ^ d ≤ k / 3 := by rw [Nat.pow_succ'] at hk; omega
          dsimp only [ptCoeff]
          cases hm : k % 3 with
          | zero => exact ih _ _ h0 hk3
          | succ m =>
              cases m with
              | zero => exact ih _ _ h1 hk3
              | succ _ => exact ih _ _ h2 hk3

private theorem ptCoeff_nonneg (d k : Nat) (t : PolyTrie) (h : ptNonneg t = true) :
    0 ≤ ptCoeff d t k := by
  induction d generalizing k t with
  | zero =>
      cases t <;> simp only [ptCoeff, ptNonneg, decide_eq_true_eq] at h ⊢
      · exact le_rfl
      · split_ifs
        · exact h
        · exact le_rfl
      · exact le_rfl
  | succ d ih =>
      cases t <;> simp only [ptCoeff, ptNonneg, Bool.and_eq_true] at h ⊢
      · exact le_rfl
      · exact le_rfl
      · cases hm : k % 3 with
        | zero => exact ih (k / 3) _ h.1.1
        | succ m =>
            cases m with
            | zero => exact ih (k / 3) _ h.1.2
            | succ _ => exact ih (k / 3) _ h.2

private theorem ptValid_ptAdd (d : Nat) (a b : PolyTrie)
    (ha : PTValid d a) (hb : PTValid d b) : PTValid d (ptAdd a b) := by
  induction d generalizing a b with
  | zero =>
      cases ha with
      | empty => simpa [ptAdd] using hb
      | leaf u =>
          cases hb with
          | empty => exact PTValid.leaf u
          | leaf v => exact PTValid.leaf (u + v)
  | succ d ih =>
      cases ha with
      | empty => simpa [ptAdd] using hb
      | node a0 a1 a2 =>
          cases hb with
          | empty => exact PTValid.node a0 a1 a2
          | node b0 b1 b2 => exact PTValid.node (ih _ _ a0 b0) (ih _ _ a1 b1) (ih _ _ a2 b2)

private theorem ptCoeff_ptAdd (d k : Nat) (a b : PolyTrie)
    (ha : PTValid d a) (hb : PTValid d b) :
    ptCoeff d (ptAdd a b) k = ptCoeff d a k + ptCoeff d b k := by
  induction d generalizing k a b with
  | zero =>
      cases ha with
      | empty =>
          have hm : ptAdd .empty b = b := by cases b <;> rfl
          rw [hm, ptCoeff_empty, zero_add]
      | leaf u =>
          cases hb with
          | empty => simp [ptAdd, ptCoeff_empty]
          | leaf v => simp only [ptAdd, ptCoeff]; split_ifs <;> ring
  | succ d ih =>
      cases ha with
      | empty =>
          have hm : ptAdd .empty b = b := by cases b <;> rfl
          rw [hm, ptCoeff_empty, zero_add]
      | node a0 a1 a2 =>
          cases hb with
          | empty => simp [ptAdd, ptCoeff_empty]
          | node b0 b1 b2 =>
              dsimp only [ptAdd, ptCoeff]
              cases hm : k % 3 with
              | zero => exact ih (k / 3) _ _ a0 b0
              | succ m =>
                  cases m with
                  | zero => exact ih (k / 3) _ _ a1 b1
                  | succ _ => exact ih (k / 3) _ _ a2 b2

private theorem ptCoeff_ptSub (d k : Nat) (a b : PolyTrie)
    (ha : PTValid d a) (hb : PTValid d b) :
    ptCoeff d (ptSub a b) k = ptCoeff d a k - ptCoeff d b k := by
  induction d generalizing k a b with
  | zero =>
      cases ha with
      | empty =>
          cases hb with
          | empty => simp [ptSub, ptCoeff_empty]
          | leaf v => simp only [ptSub, ptCoeff]; split_ifs <;> ring
      | leaf u =>
          cases hb with
          | empty => simp [ptSub, ptCoeff_empty]
          | leaf v => simp only [ptSub, ptCoeff]; split_ifs <;> ring
  | succ d ih =>
      cases ha with
      | empty =>
          cases hb with
          | empty => simp [ptSub, ptCoeff_empty]
          | node b0 b1 b2 =>
              dsimp only [ptSub, ptCoeff]
              cases hm : k % 3 with
              | zero =>
                  have h := ih (k / 3) .empty _ (PTValid.empty d) b0
                  rw [ptCoeff_empty] at h; exact h
              | succ m =>
                  cases m with
                  | zero =>
                      have h := ih (k / 3) .empty _ (PTValid.empty d) b1
                      rw [ptCoeff_empty] at h; exact h
                  | succ _ =>
                      have h := ih (k / 3) .empty _ (PTValid.empty d) b2
                      rw [ptCoeff_empty] at h; exact h
      | node a0 a1 a2 =>
          cases hb with
          | empty => simp [ptSub, ptCoeff_empty]
          | node b0 b1 b2 =>
              dsimp only [ptSub, ptCoeff]
              cases hm : k % 3 with
              | zero => exact ih (k / 3) _ _ a0 b0
              | succ m =>
                  cases m with
                  | zero => exact ih (k / 3) _ _ a1 b1
                  | succ _ => exact ih (k / 3) _ _ a2 b2

private theorem sum_range_three_mul (f : Nat → Int) :
    ∀ n : Nat,
      (∑ j ∈ Finset.range (3 * n), f j) =
        ∑ q ∈ Finset.range n, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2))
  | 0 => by simp
  | n + 1 => by
      have ih := sum_range_three_mul f n
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring

private theorem ptValid_ptMulML (d : Nat) (a b : PolyTrie)
    (ha : PTMultilinear d a) (hb : PTMultilinear d b) : PTValid d (ptMulML a b) := by
  induction d generalizing a b with
  | zero =>
      cases ha with
      | empty => exact PTValid.empty 0
      | leaf u =>
          cases hb with
          | empty => exact PTValid.empty 0
          | leaf v => exact PTValid.leaf (u * v)
  | succ d ih =>
      cases ha with
      | empty => exact PTValid.empty (d + 1)
      | node a0 a1 =>
          cases hb with
          | empty => exact PTValid.empty (d + 1)
          | node b0 b1 =>
              exact PTValid.node (ih _ _ a0 b0)
                (ptValid_ptAdd d _ _ (ih _ _ a0 b1) (ih _ _ a1 b0)) (ih _ _ a1 b1)

private theorem ptCoeff_ptMulML (d k : Nat) (a b : PolyTrie)
    (ha : PTMultilinear d a) (hb : PTMultilinear d b) :
    ptCoeff d (ptMulML a b) k =
      ∑ j₁ ∈ Finset.range (3 ^ d), ∑ j₂ ∈ Finset.range (3 ^ d),
        (if j₁ + j₂ = k then ptCoeff d a j₁ * ptCoeff d b j₂ else 0) := by
  induction d generalizing k a b with
  | zero =>
      cases ha with
      | empty => simp [ptMulML, ptCoeff_empty]
      | leaf u =>
          cases hb with
          | empty => simp [ptMulML, ptCoeff_empty]
          | leaf v =>
              simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton, zero_add,
                ptMulML, ptCoeff, beq_self_eq_true, ↓reduceIte]
              by_cases hk : k = 0
              · subst hk; simp
              · simp [hk, Ne.symm hk]
  | succ d ih =>
      have h_zero_left :
          (0 : Int) = ∑ j₁ ∈ Finset.range (3 ^ (d + 1)), ∑ j₂ ∈ Finset.range (3 ^ (d + 1)),
            (if j₁ + j₂ = k then (0 : Int) * ptCoeff (d + 1) b j₂ else 0) := by
        simp
      cases ha with
      | empty =>
          simp [ptMulML, ptCoeff_empty]
      | @node _ a0 a1 ha0 ha1 =>
          cases hb with
          | empty =>
              simp [ptMulML, ptCoeff_empty]
          | @node _ b0 b1 hb0 hb1 =>
              rw [Nat.pow_succ', sum_range_three_mul]
              have hr2 : ∀ q₁ : Nat,
                  (∑ j₂ ∈ Finset.range (3 * 3 ^ d),
                    if 3 * q₁ + 2 + j₂ = k then
                      ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁ + 2) *
                        ptCoeff (d + 1) (.node b0 b1 .empty) j₂
                    else 0) = 0 := by
                intro q₁
                have hm2 : (3 * q₁ + 2) % 3 = 2 := by omega
                simp [ptCoeff_ml_two hm2]
              simp_rw [hr2, add_zero, sum_range_three_mul]
              have hr02 : ∀ q₁ q₂ : Nat,
                  (if 3 * q₁ + (3 * q₂ + 2) = k then
                    ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁) *
                      ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂ + 2)
                  else 0) = 0 := by
                intro q₁ q₂
                have hm2 : (3 * q₂ + 2) % 3 = 2 := by omega
                simp [ptCoeff_ml_two hm2]
              have hr12 : ∀ q₁ q₂ : Nat,
                  (if 3 * q₁ + 1 + (3 * q₂ + 2) = k then
                    ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁ + 1) *
                      ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂ + 2)
                  else 0) = 0 := by
                intro q₁ q₂
                have hm2 : (3 * q₂ + 2) % 3 = 2 := by omega
                simp [ptCoeff_ml_two hm2]
              simp_rw [hr02, hr12, add_zero]
              have h00 : ∀ q₁ q₂ : Nat,
                  ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁) *
                    ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂) =
                  ptCoeff d a0 q₁ * ptCoeff d b0 q₂ := by
                intro q₁ q₂
                have hm0 : (3 * q₁) % 3 = 0 := by omega
                have hm0' : (3 * q₂) % 3 = 0 := by omega
                have hd0 : (3 * q₁) / 3 = q₁ := by omega
                have hd0' : (3 * q₂) / 3 = q₂ := by omega
                simp [ptCoeff, hm0, hm0', hd0, hd0']
              have h01 : ∀ q₁ q₂ : Nat,
                  ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁) *
                    ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂ + 1) =
                  ptCoeff d a0 q₁ * ptCoeff d b1 q₂ := by
                intro q₁ q₂
                have hm0 : (3 * q₁) % 3 = 0 := by omega
                have hm1 : (3 * q₂ + 1) % 3 = 1 := by omega
                have hd0 : (3 * q₁) / 3 = q₁ := by omega
                have hd1 : (3 * q₂ + 1) / 3 = q₂ := by omega
                simp [ptCoeff, hm0, hm1, hd0, hd1]
              have h10 : ∀ q₁ q₂ : Nat,
                  ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁ + 1) *
                    ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂) =
                  ptCoeff d a1 q₁ * ptCoeff d b0 q₂ := by
                intro q₁ q₂
                have hm1 : (3 * q₁ + 1) % 3 = 1 := by omega
                have hm0 : (3 * q₂) % 3 = 0 := by omega
                have hd1 : (3 * q₁ + 1) / 3 = q₁ := by omega
                have hd0 : (3 * q₂) / 3 = q₂ := by omega
                simp [ptCoeff, hm1, hm0, hd1, hd0]
              have h11 : ∀ q₁ q₂ : Nat,
                  ptCoeff (d + 1) (.node a0 a1 .empty) (3 * q₁ + 1) *
                    ptCoeff (d + 1) (.node b0 b1 .empty) (3 * q₂ + 1) =
                  ptCoeff d a1 q₁ * ptCoeff d b1 q₂ := by
                intro q₁ q₂
                have hm1 : (3 * q₁ + 1) % 3 = 1 := by omega
                have hm1' : (3 * q₂ + 1) % 3 = 1 := by omega
                have hd1 : (3 * q₁ + 1) / 3 = q₁ := by omega
                have hd1' : (3 * q₂ + 1) / 3 = q₂ := by omega
                simp [ptCoeff, hm1, hm1', hd1, hd1']
              simp_rw [h00, h01, h10, h11, Finset.sum_add_distrib]
              dsimp only [ptMulML, ptCoeff]
              cases hk_mod : k % 3 with
              | zero =>
                  have hk_ne1 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + (3 * q₂ + 1) = k) := by omega
                  have hk_ne2 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 1 + 3 * q₂ = k) := by omega
                  have hk_ne3 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 1 + (3 * q₂ + 1) = k) := by omega
                  have hk_iff : ∀ q₁ q₂ : Nat, (3 * q₁ + 3 * q₂ = k) ↔ q₁ + q₂ = k / 3 := by omega
                  simp only [hk_ne1, hk_ne2, hk_ne3, hk_iff, ↓reduceIte, Finset.sum_const_zero,
                    add_zero]
                  exact ih (k / 3) a0 b0 ha0 hb0
              | succ m =>
                  cases m with
                  | zero =>
                      have hk_ne0 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 3 * q₂ = k) := by omega
                      have hk_ne3 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 1 + (3 * q₂ + 1) = k) := by omega
                      have hk_iff1 : ∀ q₁ q₂ : Nat, (3 * q₁ + (3 * q₂ + 1) = k) ↔ q₁ + q₂ = k / 3 := by
                        omega
                      have hk_iff2 : ∀ q₁ q₂ : Nat, (3 * q₁ + 1 + 3 * q₂ = k) ↔ q₁ + q₂ = k / 3 := by
                        omega
                      simp only [hk_ne0, hk_ne3, ↓reduceIte, Finset.sum_const_zero, add_zero,
                        zero_add, hk_iff1, hk_iff2]
                      rw [ptCoeff_ptAdd d (k / 3) _ _ (ptValid_ptMulML d a0 b1 ha0 hb1)
                        (ptValid_ptMulML d a1 b0 ha1 hb0),
                        ih (k / 3) a0 b1 ha0 hb1, ih (k / 3) a1 b0 ha1 hb0]
                  | succ n =>
                      have hk_eq : k % 3 = 2 := by
                        have := Nat.mod_lt k (by decide : 0 < 3)
                        omega
                      have hk_ne0 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 3 * q₂ = k) := by omega
                      have hk_ne1 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + (3 * q₂ + 1) = k) := by omega
                      have hk_ne2 : ∀ q₁ q₂ : Nat, ¬ (3 * q₁ + 1 + 3 * q₂ = k) := by omega
                      have hk_iff : ∀ q₁ q₂ : Nat, (3 * q₁ + 1 + (3 * q₂ + 1) = k) ↔ q₁ + q₂ = k / 3 := by
                        omega
                      simp only [hk_ne0, hk_ne1, hk_ne2, hk_iff, ↓reduceIte, Finset.sum_const_zero,
                        add_zero, zero_add]
                      exact ih (k / 3) a1 b1 ha1 hb1

private def encodeList3From (v : Nat) (b : List Nat) : Nat :=
  ((b.filter fun x => decide (v ≤ x)).map fun x => 3 ^ (x - v)).sum

private theorem listMemNat_iff (v : Nat) (b : List Nat) : listMemNat v b = true ↔ v ∈ b := by
  unfold listMemNat
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨v, hv, rfl⟩⟩

private theorem encodeList3From_step (v : Nat) :
    ∀ b : List Nat, b.Nodup →
      encodeList3From v b = (if listMemNat v b then 1 else 0) + 3 * encodeList3From (v + 1) b
  | [], _ => by simp [encodeList3From, listMemNat]
  | a :: bs, hnd => by
      have hbs : bs.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ bs := (List.nodup_cons.mp hnd).1
      rcases lt_trichotomy a v with hlt | rfl | hgt
      · have h1 : decide (v ≤ a) = false := decide_eq_false (by omega)
        have h2 : decide (v + 1 ≤ a) = false := decide_eq_false (by omega)
        have hne : decide (a = v) = false := decide_eq_false (by omega)
        have hm : listMemNat v (a :: bs) = listMemNat v bs := by
          simp only [listMemNat, List.any_cons, hne, Bool.false_or]
        have ih' := encodeList3From_step v bs hbs
        unfold encodeList3From at ih' ⊢
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, hm]
        exact ih'
      · have h1 : decide (a ≤ a) = true := decide_eq_true le_rfl
        have h2 : decide (a + 1 ≤ a) = false := decide_eq_false (by omega)
        have hm_bs : listMemNat a bs = false :=
          Bool.eq_false_iff.mpr fun ht => ha_not ((listMemNat_iff a bs).mp ht)
        have hm_cons : listMemNat a (a :: bs) = true :=
          (listMemNat_iff a (a :: bs)).mpr List.mem_cons_self
        have ih' := encodeList3From_step a bs hbs
        unfold encodeList3From at ih' ⊢
        rw [hm_bs] at ih'
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, Nat.sub_self, Nat.pow_zero, hm_cons]
        rw [ih']
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · have h1 : decide (v ≤ a) = true := decide_eq_true (by omega)
        have h2 : decide (v + 1 ≤ a) = true := decide_eq_true (by omega)
        have hne : decide (a = v) = false := decide_eq_false (by omega)
        have hm : listMemNat v (a :: bs) = listMemNat v bs := by
          simp only [listMemNat, List.any_cons, hne, Bool.false_or]
        have hpow : 3 ^ (a - v) = 3 * 3 ^ (a - (v + 1)) := by
          have hexp : a - v = a - (v + 1) + 1 := by omega
          rw [hexp, Nat.pow_succ']
        have ih' := encodeList3From_step v bs hbs
        unfold encodeList3From at ih' ⊢
        simp only [List.filter_cons, h1, h2, ↓reduceIte, List.map_cons, List.sum_cons, hm]
        rw [hpow, ih']
        ring

private theorem encodeList3From_lt :
    ∀ (r v : Nat) (b : List Nat), b.Nodup → (∀ x ∈ b, x < v + r) → encodeList3From v b < 3 ^ r
  | 0, v, b, _, hbd => by
      have hflt : b.filter (fun x => decide (v ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hxv := hbd x hx
        simp; omega
      simp [encodeList3From, hflt]
  | r + 1, v, b, hnd, hbd => by
      have ih := encodeList3From_lt r (v + 1) b hnd fun x hx => by
        have := hbd x hx; omega
      rw [encodeList3From_step v b hnd, Nat.pow_succ']
      split_ifs <;> omega

private theorem ptInsertUp_sound (r v k : Nat) (b : List Nat) (t : PolyTrie)
    (hnd : b.Nodup) (hbd : ∀ x ∈ b, x < v + r) (ht : PTMultilinear r t) :
    PTMultilinear r (ptInsertUp r v b t) ∧
    ptCoeff r (ptInsertUp r v b t) k = ptCoeff r t k + (if k = encodeList3From v b then 1 else 0) := by
  induction r generalizing v k t with
  | zero =>
      have h0 : encodeList3From v b = 0 := by
        have hflt : b.filter (fun x => decide (v ≤ x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := hbd x hx
          simp; omega
        simp [encodeList3From, hflt]
      rw [h0]
      cases ht with
      | empty =>
          refine ⟨PTMultilinear.leaf 1, ?_⟩
          simp [ptInsertUp, ptCoeff]
      | leaf u =>
          refine ⟨PTMultilinear.leaf (u + 1), ?_⟩
          simp only [ptInsertUp, ptCoeff]
          split_ifs <;> simp_all
  | succ r ih =>
      have hbd' : ∀ x ∈ b, x < (v + 1) + r := fun x hx => by have := hbd x hx; omega
      have hstep := encodeList3From_step v b hnd
      cases ht with
      | empty =>
          have ih_empty := ih (v + 1) (k / 3) .empty hbd' (PTMultilinear.empty r)
          dsimp only [ptInsertUp]
          by_cases hm : listMemNat v b = true
          · simp only [hm, ↓reduceIte]
            refine ⟨PTMultilinear.node (PTMultilinear.empty r) ih_empty.1, ?_⟩
            rw [ptCoeff_empty]
            have hmod : encodeList3From v b % 3 = 1 := by simp only [hstep, hm, ↓reduceIte]; omega
            have hdiv : encodeList3From v b / 3 = encodeList3From (v + 1) b := by
              simp only [hstep, hm, ↓reduceIte]; omega
            dsimp only [ptCoeff]
            cases hkm : k % 3 with
            | zero =>
                have hne : k ≠ encodeList3From v b := by omega
                simp [ptCoeff_empty, hne]
            | succ m =>
                cases m with
                | zero =>
                    have heq_iff : k / 3 = encodeList3From (v + 1) b ↔ k = encodeList3From v b := by
                      omega
                    rw [ih_empty.2, ptCoeff_empty, zero_add, zero_add]
                    simp only [heq_iff, zero_add]
                | succ _ =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [ptCoeff_empty, hne]
          · have hmf : listMemNat v b = false := Bool.eq_false_iff.mpr hm
            simp only [hmf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨PTMultilinear.node ih_empty.1 (PTMultilinear.empty r), ?_⟩
            rw [ptCoeff_empty]
            have hmod : encodeList3From v b % 3 = 0 := by
              simp only [hstep, hmf, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
            have hdiv : encodeList3From v b / 3 = encodeList3From (v + 1) b := by
              simp only [hstep, hmf, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
            dsimp only [ptCoeff]
            cases hkm : k % 3 with
            | zero =>
                have heq_iff : k / 3 = encodeList3From (v + 1) b ↔ k = encodeList3From v b := by
                  omega
                rw [ih_empty.2, ptCoeff_empty, zero_add, zero_add]
                simp only [heq_iff]
            | succ m =>
                cases m with
                | zero =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [ptCoeff_empty, hne]
                | succ _ =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [ptCoeff_empty, hne]
      | @node _ c0 c1 hc0 hc1 =>
          dsimp only [ptInsertUp]
          by_cases hm : listMemNat v b = true
          · simp only [hm, ↓reduceIte]
            have ih1 := ih (v + 1) (k / 3) c1 hbd' hc1
            refine ⟨PTMultilinear.node hc0 ih1.1, ?_⟩
            have hmod : encodeList3From v b % 3 = 1 := by simp only [hstep, hm, ↓reduceIte]; omega
            have hdiv : encodeList3From v b / 3 = encodeList3From (v + 1) b := by
              simp only [hstep, hm, ↓reduceIte]; omega
            dsimp only [ptCoeff]
            cases hkm : k % 3 with
            | zero =>
                have hne : k ≠ encodeList3From v b := by omega
                simp [hne]
            | succ m =>
                cases m with
                | zero =>
                    have heq_iff : k / 3 = encodeList3From (v + 1) b ↔ k = encodeList3From v b := by
                      omega
                    rw [ih1.2]
                    simp only [heq_iff]
                | succ _ =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [hne]
          · have hmf : listMemNat v b = false := Bool.eq_false_iff.mpr hm
            simp only [hmf, Bool.false_eq_true, ↓reduceIte]
            have ih0 := ih (v + 1) (k / 3) c0 hbd' hc0
            refine ⟨PTMultilinear.node ih0.1 hc1, ?_⟩
            have hmod : encodeList3From v b % 3 = 0 := by
              simp only [hstep, hmf, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
            have hdiv : encodeList3From v b / 3 = encodeList3From (v + 1) b := by
              simp only [hstep, hmf, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
            dsimp only [ptCoeff]
            cases hkm : k % 3 with
            | zero =>
                have heq_iff : k / 3 = encodeList3From (v + 1) b ↔ k = encodeList3From v b := by
                  omega
                rw [ih0.2]
                simp only [heq_iff]
            | succ m =>
                cases m with
                | zero =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [hne]
                | succ _ =>
                    have hne : k ≠ encodeList3From v b := by omega
                    simp [hne]

private theorem encodeList3From_zero_map_val (b : List (Fin 8)) :
    encodeList3From 0 (b.map Fin.val) = encodeList3 b := by
  unfold encodeList3From encodeList3
  have hflt : (b.map Fin.val).filter (fun x => decide (0 ≤ x)) = b.map Fin.val := by
    rw [List.filter_eq_self]
    intro x _
    exact decide_eq_true (Nat.zero_le x)
  rw [hflt, List.map_map]
  rfl

private theorem encodeList3_lt_pow8 (b : List (Fin 8)) (hb : b.Nodup) : encodeList3 b < 3 ^ 8 := by
  rw [← encodeList3From_zero_map_val b]
  exact encodeList3From_lt 8 0 (b.map Fin.val) (hb.map Fin.val_injective)
    fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      simp

private theorem ptOfBases_sound_aux :
    ∀ (L : List (List (Fin 8))) (t : PolyTrie),
      (∀ b ∈ L, b.Nodup) → PTMultilinear 8 t →
      PTMultilinear 8 (L.foldl (fun acc b => ptInsertUp 8 0 (b.map Fin.val) acc) t) ∧
      ∀ k : Nat,
        ptCoeff 8 (L.foldl (fun acc b => ptInsertUp 8 0 (b.map Fin.val) acc) t) k =
          ptCoeff 8 t k + ((L.filter fun b => decide (encodeList3 b = k)).length : Int)
  | [], t, _, ht => ⟨ht, fun _ => by simp⟩
  | b :: bs, t, hnd, ht => by
      have hb_nd : b.Nodup := hnd b List.mem_cons_self
      have hbs_nd : ∀ a ∈ bs, a.Nodup := fun a ha => hnd a (List.mem_cons_of_mem _ ha)
      have hb_map_nd : (b.map Fin.val).Nodup := hb_nd.map Fin.val_injective
      have hb_bd : ∀ x ∈ b.map Fin.val, x < 0 + 8 := fun x hx => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        simp
      have hins : ∀ k, PTMultilinear 8 (ptInsertUp 8 0 (b.map Fin.val) t) ∧
          ptCoeff 8 (ptInsertUp 8 0 (b.map Fin.val) t) k =
            ptCoeff 8 t k + (if k = encodeList3 b then 1 else 0) := by
        intro k
        have hs := ptInsertUp_sound 8 0 k (b.map Fin.val) t hb_map_nd hb_bd ht
        rw [encodeList3From_zero_map_val b] at hs
        exact hs
      have ih := ptOfBases_sound_aux bs (ptInsertUp 8 0 (b.map Fin.val) t) hbs_nd (hins 0).1
      refine ⟨ih.1, fun k => ?_⟩
      rw [List.foldl_cons, ih.2 k, (hins k).2]
      simp only [List.filter_cons]
      by_cases heq : encodeList3 b = k
      · simp only [heq, ↓reduceIte, decide_true, List.length_cons]
        push_cast; ring
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, Ne.symm heq]
        ring

private theorem ptOfBases_sound (B : List (List (Fin 8))) (hnd : ∀ b ∈ B, b.Nodup) :
    PTMultilinear 8 (ptOfBases B) ∧
    ∀ k : Nat, ptCoeff 8 (ptOfBases B) k =
      ((B.filter fun b => decide (encodeList3 b = k)).length : Int) := by
  have h := ptOfBases_sound_aux B .empty hnd (PTMultilinear.empty 8)
  refine ⟨h.1, fun k => ?_⟩
  simp [ptOfBases, ptCoeff_empty, h.2 k]

private theorem ptDeriv_sound (d v k : Nat) (t : PolyTrie) (hv : v < d) (ht : PTMultilinear d t) :
    PTMultilinear d (ptDeriv t v) ∧
    ptCoeff d (ptDeriv t v) k = if (k / 3 ^ v) % 3 = 0 then ptCoeff d t (k + 3 ^ v) else 0 := by
  induction d generalizing v k t with
  | zero => omega
  | succ d ih =>
      cases ht with
      | empty =>
          refine ⟨PTMultilinear.empty (d + 1), ?_⟩
          simp [ptDeriv, ptCoeff_empty]
      | @node _ c0 c1 hc0 hc1 =>
          cases v with
          | zero =>
              refine ⟨PTMultilinear.node hc1 (PTMultilinear.empty d), ?_⟩
              dsimp only [ptDeriv, ptCoeff]
              simp only [Nat.pow_zero, Nat.div_one]
              cases hm : k % 3 with
              | zero =>
                  have hm1 : (k + 1) % 3 = 1 := by omega
                  have hd1 : (k + 1) / 3 = k / 3 := by omega
                  simp [hm1, hd1]
              | succ m =>
                  cases m with
                  | zero => simp [ptCoeff_empty]
                  | succ _ => simp [ptCoeff_empty]
          | succ v =>
              have hv' : v < d := Nat.lt_of_succ_lt_succ hv
              have ih0 := ih v (k / 3) c0 hv' hc0
              have ih1 := ih v (k / 3) c1 hv' hc1
              refine ⟨PTMultilinear.node ih0.1 ih1.1, ?_⟩
              have hpow : 3 ^ (v + 1) = 3 * 3 ^ v := Nat.pow_succ'
              have hdiv_div : k / 3 / 3 ^ v = k / 3 ^ (v + 1) := by
                rw [Nat.div_div_eq_div_mul, hpow]
              have hadd_div : (k + 3 ^ (v + 1)) / 3 = k / 3 + 3 ^ v := by
                rw [hpow]; omega
              have hadd_mod : (k + 3 ^ (v + 1)) % 3 = k % 3 := by
                rw [hpow]; omega
              dsimp only [ptDeriv, ptCoeff]
              cases hm : k % 3 with
              | zero =>
                  rw [ih0.2, hdiv_div, hadd_div]
                  simp [hadd_mod, hm]
              | succ m =>
                  cases m with
                  | zero =>
                      rw [ih1.2, hdiv_div, hadd_div]
                      simp [hadd_mod, hm]
                  | succ _ =>
                      rw [ptCoeff_empty]
                      simp [hadd_mod, hm, ptCoeff_empty]

private theorem encodeList3_eq_split (b : List (Fin 8)) (hb : b.Nodup) (e : Fin 8) :
    encodeList3 b =
      (if listSetMem e b then 3 ^ e.1 else 0) +
        encodeList3 (b.filter fun x => decide (x ≠ e)) := by
  induction b with
  | nil => simp [encodeList3, listSetMem]
  | cons a bs ih =>
      have hbs : bs.Nodup := (List.nodup_cons.mp hb).2
      have ha_not : a ∉ bs := (List.nodup_cons.mp hb).1
      have ih' := ih hbs
      unfold encodeList3 at ih' ⊢
      by_cases hae : a = e
      · subst hae
        have hmem_bs : listSetMem a bs = false :=
          Bool.eq_false_iff.mpr fun ht => ha_not (List.mem_toFinset.mp ((listSetMem_iff a bs).mp ht))
        have hmem_cons : listSetMem a (a :: bs) = true :=
          (listSetMem_iff a (a :: bs)).mpr (List.mem_toFinset.mpr List.mem_cons_self)
        have hne : decide (a ≠ a) = false := decide_eq_false (not_not.mpr rfl)
        rw [hmem_bs] at ih'
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hne, Bool.false_eq_true,
          ↓reduceIte, hmem_cons]
        rw [ih']
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · have hne : decide (a ≠ e) = true := decide_eq_true hae
        have hne_mem : decide (a = e) = false := decide_eq_false hae
        have hmem_cons : listSetMem e (a :: bs) = listSetMem e bs := by
          simp only [listSetMem, List.any_cons, hne_mem, Bool.false_or]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hne, ↓reduceIte, hmem_cons]
        rw [ih']
        ring

private theorem encodeList3_mod3_eq_zero_of_not_mem (b : List (Fin 8)) (hb : b.Nodup)
    (e : Fin 8) (he : e ∉ b) : (encodeList3 b / 3 ^ e.1) % 3 = 0 := by
  let lo := b.filter fun x => decide (x.1 < e.1)
  let hi := b.filter fun x => decide (e.1 < x.1)
  have hsum_split : ∀ L : List (Fin 8), (∀ x ∈ L, x ≠ e) →
      encodeList3 L = encodeList3 (L.filter fun x => decide (x.1 < e.1)) +
        encodeList3 (L.filter fun x => decide (e.1 < x.1)) := by
    intro L hL
    induction L with
    | nil => simp [encodeList3]
    | cons a as ihL =>
        have has := ihL fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have hne : a ≠ e := hL a List.mem_cons_self
        have hval : a.1 ≠ e.1 := Fin.val_ne_iff.mpr hne
        unfold encodeList3 at has ⊢
        rcases lt_or_gt_of_ne hval with h | h
        · have h1 : decide (a.1 < e.1) = true := decide_eq_true h
          have h2 : decide (e.1 < a.1) = false := decide_eq_false (by omega)
          simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, h2,
            Bool.false_eq_true, ↓reduceIte]
          rw [has]; ring
        · have h1 : decide (a.1 < e.1) = false := decide_eq_false (by omega)
          have h2 : decide (e.1 < a.1) = true := decide_eq_true h
          simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, h2,
            Bool.false_eq_true, ↓reduceIte]
          rw [has]; ring
  have hlo_lt : encodeList3 lo < 3 ^ e.1 := by
    rw [← encodeList3From_zero_map_val lo]
    exact encodeList3From_lt e.1 0 (lo.map Fin.val) ((hb.filter _).map Fin.val_injective)
      fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hxf := (List.mem_filter.mp hx).2
        simpa [decide_eq_true_eq] using hxf
  have hhi_dvd : ∃ q : Nat, encodeList3 hi = 3 * 3 ^ e.1 * q := by
    have hgen : ∀ L : List (Fin 8), (∀ x ∈ L, e.1 < x.1) →
        ∃ q : Nat, encodeList3 L = 3 * 3 ^ e.1 * q := by
      intro L hL
      induction L with
      | nil => exact ⟨0, by simp [encodeList3]⟩
      | cons a as ihL =>
          obtain ⟨q, hq⟩ := ihL fun x hx => hL x (List.mem_cons_of_mem _ hx)
          have ha : e.1 < a.1 := hL a List.mem_cons_self
          have hpow : 3 ^ a.1 = 3 * 3 ^ e.1 * 3 ^ (a.1 - (e.1 + 1)) := by
            have hadd : (e.1 + 1) + (a.1 - (e.1 + 1)) = a.1 := by omega
            calc
              3 ^ a.1 = 3 ^ ((e.1 + 1) + (a.1 - (e.1 + 1))) := by rw [hadd]
              _ = 3 ^ (e.1 + 1) * 3 ^ (a.1 - (e.1 + 1)) := Nat.pow_add _ _ _
              _ = (3 * 3 ^ e.1) * 3 ^ (a.1 - (e.1 + 1)) := by rw [Nat.pow_succ']
          refine ⟨3 ^ (a.1 - (e.1 + 1)) + q, ?_⟩
          unfold encodeList3 at hq ⊢
          simp only [List.map_cons, List.sum_cons]
          rw [hpow, hq]
          ring
    exact hgen hi fun x hx => by
      simpa [decide_eq_true_eq] using (List.mem_filter.mp hx).2
  obtain ⟨q, hq⟩ := hhi_dvd
  rw [hsum_split b fun x hx h => he (h ▸ hx)]
  change (encodeList3 lo + encodeList3 hi) / 3 ^ e.1 % 3 = 0
  rw [hq]
  have hpos : 0 < 3 ^ e.1 := by positivity
  have hdiv : (encodeList3 lo + 3 * 3 ^ e.1 * q) / 3 ^ e.1 = 3 * q := by
    have hmul : encodeList3 lo + 3 * 3 ^ e.1 * q = encodeList3 lo + (3 * q) * 3 ^ e.1 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hdiv]
  omega

private theorem encodeList3_filter_ne_iff (b : List (Fin 8)) (hb : b.Nodup) (e : Fin 8)
    (k : Nat) :
    (listSetMem e b = true ∧ encodeList3 (b.filter fun x => decide (x ≠ e)) = k) ↔
      ((k / 3 ^ e.1) % 3 = 0 ∧ encodeList3 b = k + 3 ^ e.1) := by
  constructor
  · rintro ⟨hmem, rfl⟩
    have he_not : e ∉ b.filter fun x => decide (x ≠ e) := by
      simp [List.mem_filter]
    refine ⟨encodeList3_mod3_eq_zero_of_not_mem _ (hb.filter _) e he_not, ?_⟩
    rw [encodeList3_eq_split b hb e]
    simp only [hmem, ↓reduceIte]
    ring
  · rintro ⟨hmod, heq⟩
    by_cases hmem : listSetMem e b = true
    · rw [encodeList3_eq_split b hb e] at heq
      simp only [hmem, ↓reduceIte] at heq
      exact ⟨hmem, by omega⟩
    · have hnot : e ∉ b := fun hm => hmem ((listSetMem_iff e b).mpr (List.mem_toFinset.mpr hm))
      have hmod0 := encodeList3_mod3_eq_zero_of_not_mem b hb e hnot
      have hpos : 0 < 3 ^ e.1 := by positivity
      have hdiv1 : (k + 3 ^ e.1) / 3 ^ e.1 = k / 3 ^ e.1 + 1 := by
        rw [Nat.add_div_right k hpos]
      rw [heq, hdiv1] at hmod0
      omega

private def derivList (e : Fin 8) (L : List (List (Fin 8))) : List (List (Fin 8)) :=
  (L.filter fun b => listSetMem e b).map fun b => b.filter fun x => decide (x ≠ e)

private theorem derivList_nodup (e : Fin 8) (L : List (List (Fin 8)))
    (hnd : ∀ b ∈ L, b.Nodup) : ∀ b ∈ derivList e L, b.Nodup := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact (hnd a (List.mem_of_mem_filter ha)).filter _

private theorem length_filter_derivList_eq_of_mod3 (e : Fin 8) (k : Nat)
    (hmod : (k / 3 ^ e.1) % 3 = 0) :
    ∀ L : List (List (Fin 8)), (∀ b ∈ L, b.Nodup) →
      (L.filter fun b => decide (encodeList3 b = k + 3 ^ e.1)).length =
        ((derivList e L).filter fun b => decide (encodeList3 b = k)).length
  | [], _ => by simp [derivList]
  | a :: as, hnd => by
      have ha_nd : a.Nodup := hnd a List.mem_cons_self
      have has_nd : ∀ x ∈ as, x.Nodup := fun x hx => hnd x (List.mem_cons_of_mem _ hx)
      have ih := length_filter_derivList_eq_of_mod3 e k hmod as has_nd
      have hiff := encodeList3_filter_ne_iff a ha_nd e k
      simp only [hmod, true_and] at hiff
      simp only [derivList] at ih ⊢
      by_cases hmem : listSetMem e a = true
      · simp only [List.filter_cons, hmem, ↓reduceIte, List.map_cons]
        simp only [hmem, true_and] at hiff
        by_cases h1 : encodeList3 a = k + 3 ^ e.1
        · have h2 : encodeList3 (a.filter fun x => decide (x ≠ e)) = k := hiff.mpr h1
          simp only [h1, h2, decide_true, ↓reduceIte, List.length_cons, ih]
        · have h2 : encodeList3 (a.filter fun x => decide (x ≠ e)) ≠ k :=
            fun hc => h1 (hiff.mp hc)
          simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      · have h1 : encodeList3 a ≠ k + 3 ^ e.1 := fun hc =>
          hmem (hiff.mpr hc).1
        simp only [List.filter_cons, hmem, h1, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private theorem ptCoeff_ptDeriv_of_list (L : List (List (Fin 8))) (t : PolyTrie)
    (e : Fin 8) (hnd : ∀ b ∈ L, b.Nodup) (hml : PTMultilinear 8 t)
    (ht : ∀ k : Nat, ptCoeff 8 t k = ((L.filter fun b => decide (encodeList3 b = k)).length : Int))
    (k : Nat) :
    ptCoeff 8 (ptDeriv t e.1) k =
      (((derivList e L).filter fun b => decide (encodeList3 b = k)).length : Int) := by
  rw [(ptDeriv_sound 8 e.1 k t e.isLt hml).2, ht (k + 3 ^ e.1)]
  by_cases hmod : (k / 3 ^ e.1) % 3 = 0
  · simp only [hmod, ↓reduceIte, length_filter_derivList_eq_of_mod3 e k hmod L hnd]
  · simp only [hmod, ↓reduceIte]
    have hnil : (derivList e L).filter (fun b => decide (encodeList3 b = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      have hbd := derivList_nodup e L hnd b hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      have he_not : e ∉ a.filter fun x => decide (x ≠ e) := by simp [List.mem_filter]
      have hz := encodeList3_mod3_eq_zero_of_not_mem _ hbd e he_not
      simp only [decide_eq_true_eq]
      intro heq
      rw [heq] at hz
      exact hmod hz
    simp [hnil]

/-- Exact Rayleigh difference coefficient
`([x^code] (∂_e f_B · ∂_f f_B - f_B · ∂_e ∂_f f_B)) : Int` indexed by base-`3` monomial code
`code = ∑ i, α(i) · 3^i`. -/
def rayleighPairCoeff (B : List (List (Fin 8))) (e f : Fin 8) (code : Nat) : Int :=
  (((B.filter fun b₁ => listSetMem e b₁).flatMap fun b₁ =>
      (B.filter fun b₂ => listSetMem f b₂).filter fun b₂ =>
        decide (encodeList3 (b₁.filter fun x => decide (x ≠ e)) +
          encodeList3 (b₂.filter fun x => decide (x ≠ f)) = code)).length : Int) -
  ((((B.filter fun b₁ => listSetMem e b₁).filter fun b₁ => listSetMem f b₁).flatMap fun b₁ =>
      B.filter fun b₂ =>
        decide (encodeList3 (b₁.filter fun x => decide (x ≠ e && x ≠ f)) +
          encodeList3 b₂ = code)).length : Int)

private theorem sum_filter_single_eq (m : Nat) :
    ∀ (L₂ : List (List (Fin 8))), (∀ b ∈ L₂, b.Nodup) →
      ∀ code : Nat,
        (∑ j₂ ∈ Finset.range (3 ^ 8),
          if m + j₂ = code then
            ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
          else 0) =
        ((L₂.filter fun b => decide (m + encodeList3 b = code)).length : Int)
  | [], _, _ => by simp
  | b :: bs, h2, code => by
      have hb_nd : b.Nodup := h2 b List.mem_cons_self
      have hbs_nd : ∀ x ∈ bs, x.Nodup := fun x hx => h2 x (List.mem_cons_of_mem _ hx)
      have hn : encodeList3 b < 3 ^ 8 := encodeList3_lt_pow8 b hb_nd
      have ih := sum_filter_single_eq m bs hbs_nd code
      have hterm : ∀ j₂ ∈ Finset.range (3 ^ 8),
          (if m + j₂ = code then
            (((b :: bs).filter fun x => decide (encodeList3 x = j₂)).length : Int)
          else 0) =
          (if j₂ = encodeList3 b then (if m + encodeList3 b = code then (1 : Int) else 0) else 0) +
            (if m + j₂ = code then
              ((bs.filter fun x => decide (encodeList3 x = j₂)).length : Int)
            else 0) := by
        intro j₂ _
        rw [List.filter_cons]
        by_cases hj : j₂ = encodeList3 b
        · subst hj
          by_cases hc : m + encodeList3 b = code <;> simp [hc, add_comm]
        · have hj' : encodeList3 b ≠ j₂ := Ne.symm hj
          simp [hj, hj']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hn, ↓reduceIte, ih]
      rw [List.filter_cons]
      by_cases hm : m + encodeList3 b = code
      · simp [hm]; ring
      · simp [hm]

private theorem sum_filter_mul_filter_eq_flatMap :
    ∀ (L₁ L₂ : List (List (Fin 8))),
      (∀ b ∈ L₁, b.Nodup) → (∀ b ∈ L₂, b.Nodup) → ∀ code : Nat,
      (∑ j₁ ∈ Finset.range (3 ^ 8), ∑ j₂ ∈ Finset.range (3 ^ 8),
        if j₁ + j₂ = code then
          ((L₁.filter fun b => decide (encodeList3 b = j₁)).length : Int) *
            ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
        else 0) =
      ((L₁.flatMap fun b₁ =>
        L₂.filter fun b₂ => decide (encodeList3 b₁ + encodeList3 b₂ = code)).length : Int)
  | [], _, _, _, _ => by simp
  | a :: as, L₂, h1, h2, code => by
      have ha_nd : a.Nodup := h1 a List.mem_cons_self
      have has_nd : ∀ x ∈ as, x.Nodup := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
      have hm : encodeList3 a < 3 ^ 8 := encodeList3_lt_pow8 a ha_nd
      have ih := sum_filter_mul_filter_eq_flatMap as L₂ has_nd h2 code
      have hsingle := sum_filter_single_eq (encodeList3 a) L₂ h2 code
      have hterm : ∀ j₁ ∈ Finset.range (3 ^ 8),
          (∑ j₂ ∈ Finset.range (3 ^ 8),
            if j₁ + j₂ = code then
              ((((a :: as).filter fun b => decide (encodeList3 b = j₁)).length : Int) *
                ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int))
            else 0) =
          (if j₁ = encodeList3 a then
            (∑ j₂ ∈ Finset.range (3 ^ 8),
              if encodeList3 a + j₂ = code then
                ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
              else 0)
          else 0) +
            (∑ j₂ ∈ Finset.range (3 ^ 8),
              if j₁ + j₂ = code then
                ((as.filter fun b => decide (encodeList3 b = j₁)).length : Int) *
                  ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
              else 0) := by
        intro j₁ _
        by_cases hj : j₁ = encodeList3 a
        · subst hj
          simp only [↓reduceIte, List.filter_cons, decide_true, List.length_cons, Nat.cast_add,
            Nat.cast_one]
          have hadd : ∀ j₂ : Nat,
              (if encodeList3 a + j₂ = code then
                (((as.filter fun b => decide (encodeList3 b = encodeList3 a)).length : Int) + 1) *
                  ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
              else 0) =
              (if encodeList3 a + j₂ = code then
                ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
              else 0) +
              (if encodeList3 a + j₂ = code then
                ((as.filter fun b => decide (encodeList3 b = encodeList3 a)).length : Int) *
                  ((L₂.filter fun b => decide (encodeList3 b = j₂)).length : Int)
              else 0) := by
            intro j₂
            split_ifs <;> ring
          simp_rw [hadd, Finset.sum_add_distrib]
        · have hj' : encodeList3 a ≠ j₁ := Ne.symm hj
          simp [hj, hj']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hm, ↓reduceIte, hsingle, ih]
      simp only [List.flatMap_cons, List.length_append]
      push_cast
      ring

private theorem flatMap_derivList_length_pos (B : List (List (Fin 8))) (e f : Fin 8) (code : Nat) :
    ((derivList e B).flatMap fun b₁ =>
      (derivList f B).filter fun b₂ =>
        decide (encodeList3 b₁ + encodeList3 b₂ = code)).length =
    ((B.filter fun b₁ => listSetMem e b₁).flatMap fun b₁ =>
      (B.filter fun b₂ => listSetMem f b₂).filter fun b₂ =>
        decide (encodeList3 (b₁.filter fun x => decide (x ≠ e)) +
          encodeList3 (b₂.filter fun x => decide (x ≠ f)) = code)).length := by
  simp only [derivList, List.flatMap_map, List.filter_map, Function.comp_def]
  induction (B.filter fun b₁ => listSetMem e b₁) with
  | nil => simp
  | cons a as _ => simp [List.flatMap_cons, List.length_append, List.length_map]

private theorem listSetMem_filter_ne {n : Nat} {e f : Fin n} (hef : e ≠ f) (b : List (Fin n)) :
    listSetMem f (b.filter fun x => decide (x ≠ e)) = listSetMem f b := by
  apply Bool.eq_iff_iff.mpr
  simp only [listSetMem_iff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Ne.symm hef⟩⟩

private theorem derivList_twice_eq (B : List (List (Fin 8))) {e f : Fin 8} (hef : e ≠ f) :
    derivList f (derivList e B) =
      ((B.filter fun b => listSetMem e b).filter fun b => listSetMem f b).map
        (fun b => b.filter fun x => decide (x ≠ e && x ≠ f)) := by
  simp only [derivList, List.filter_map, List.map_map, Function.comp_def, listSetMem_filter_ne hef]
  congr 1
  funext b
  simp [List.filter_filter, Bool.and_comm]

private theorem flatMap_derivList_length_neg (B : List (List (Fin 8))) {e f : Fin 8} (hef : e ≠ f)
    (code : Nat) :
    ((derivList f (derivList e B)).flatMap fun b₁ =>
      B.filter fun b₂ => decide (encodeList3 b₁ + encodeList3 b₂ = code)).length =
    (((B.filter fun b₁ => listSetMem e b₁).filter fun b₁ => listSetMem f b₁).flatMap fun b₁ =>
      B.filter fun b₂ =>
        decide (encodeList3 (b₁.filter fun x => decide (x ≠ e && x ≠ f)) +
          encodeList3 b₂ = code)).length := by
  rw [derivList_twice_eq B hef, List.flatMap_map]

private theorem length_flatMap_filter_cons {α β : Type*} (a : α) (as : List α)
    (p : α → β → Bool) :
    ∀ L₂ : List β,
      (L₂.flatMap fun b =>
        if p a b then a :: (as.filter fun x => p x b) else as.filter fun x => p x b).length =
      (L₂.filter fun b => p a b).length +
        (L₂.flatMap fun b => as.filter fun x => p x b).length
  | [] => by simp
  | b :: bs => by
      have ih := length_flatMap_filter_cons a as p bs
      simp only [List.flatMap_cons, List.filter_cons, List.length_append]
      by_cases h : p a b = true
      · simp only [h, ↓reduceIte, List.length_cons, ih]; omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]; omega

/-- Computable `PolyTrie`-based verifier checking Wagner–Wei Rayleigh nonnegativity across all
`28` unordered pairs `e < f` in `V_8`. -/
def isVamosRayleighFast : Bool :=
  let poly := ptOfBases vamosBasesList
  (List.finRange 8).all fun e =>
    let fe := ptDeriv poly e.1
    (List.finRange 8).all fun f =>
      if e < f then
        let ff := ptDeriv poly f.1
        let fef := ptDeriv fe f.1
        ptNonneg (ptSub (ptMulML fe ff) (ptMulML poly fef))
      else true

/-- **Wagner–Wei (`Discrete Math.` 2009) Rayleigh Property of `V_8` (`vamos_isRayleigh_decide`):**
Every pair `e < f` (`28` pairs) has all nonnegative coefficients in
`∂_e f_{V_8} · ∂_f f_{V_8} - f_{V_8} · ∂_e ∂_f f_{V_8}` (both as choice-free `decide` check
and universal nonnegative monomial-coefficient theorem `0 ≤ rayleighPairCoeff`). -/
theorem vamos_isRayleigh_decide :
    isVamosRayleighFast = true ∧
    ∀ e f : Fin 8, e < f → ∀ code : Nat, code < 2 ^ 13 →
      0 ≤ rayleighPairCoeff vamosBasesList e f code := by
  have hdec : isVamosRayleighFast = true := by decide
  have hnd : ∀ b ∈ vamosBasesList, b.Nodup := by
    have hb : vamosBasesList.all (fun b => decide b.Nodup) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hb
    exact hb
  have hbase := ptOfBases_sound vamosBasesList hnd
  refine ⟨hdec, fun e f hef code _ => ?_⟩
  have hef_ne : e ≠ f := ne_of_lt hef
  have hnn : ptNonneg
      (ptSub (ptMulML (ptDeriv (ptOfBases vamosBasesList) e.1)
                      (ptDeriv (ptOfBases vamosBasesList) f.1))
             (ptMulML (ptOfBases vamosBasesList)
                      (ptDeriv (ptDeriv (ptOfBases vamosBasesList) e.1) f.1))) = true := by
    have hall := hdec
    unfold isVamosRayleighFast at hall
    simp only [List.all_eq_true] at hall
    have he := hall e (List.mem_finRange e) f (List.mem_finRange f)
    simp only [hef, ↓reduceIte] at he
    exact he
  have hle := ptCoeff_nonneg 8 code _ hnn
  have hfe_nd : ∀ b ∈ derivList e vamosBasesList, b.Nodup := derivList_nodup e vamosBasesList hnd
  have hff_nd : ∀ b ∈ derivList f vamosBasesList, b.Nodup := derivList_nodup f vamosBasesList hnd
  have hfef_nd : ∀ b ∈ derivList f (derivList e vamosBasesList), b.Nodup :=
    derivList_nodup f _ hfe_nd
  have hfe_ml : PTMultilinear 8 (ptDeriv (ptOfBases vamosBasesList) e.1) :=
    (ptDeriv_sound 8 e.1 0 _ e.isLt hbase.1).1
  have hff_ml : PTMultilinear 8 (ptDeriv (ptOfBases vamosBasesList) f.1) :=
    (ptDeriv_sound 8 f.1 0 _ f.isLt hbase.1).1
  have hfef_ml : PTMultilinear 8 (ptDeriv (ptDeriv (ptOfBases vamosBasesList) e.1) f.1) :=
    (ptDeriv_sound 8 f.1 0 _ f.isLt hfe_ml).1
  have hfe_coeff : ∀ k : Nat,
      ptCoeff 8 (ptDeriv (ptOfBases vamosBasesList) e.1) k =
        (((derivList e vamosBasesList).filter fun b => decide (encodeList3 b = k)).length : Int) :=
    ptCoeff_ptDeriv_of_list vamosBasesList (ptOfBases vamosBasesList) e hnd hbase.1 hbase.2
  have hff_coeff : ∀ k : Nat,
      ptCoeff 8 (ptDeriv (ptOfBases vamosBasesList) f.1) k =
        (((derivList f vamosBasesList).filter fun b => decide (encodeList3 b = k)).length : Int) :=
    ptCoeff_ptDeriv_of_list vamosBasesList (ptOfBases vamosBasesList) f hnd hbase.1 hbase.2
  have hfef_coeff : ∀ k : Nat,
      ptCoeff 8 (ptDeriv (ptDeriv (ptOfBases vamosBasesList) e.1) f.1) k =
        (((derivList f (derivList e vamosBasesList)).filter fun b =>
          decide (encodeList3 b = k)).length : Int) :=
    ptCoeff_ptDeriv_of_list (derivList e vamosBasesList)
      (ptDeriv (ptOfBases vamosBasesList) e.1) f hfe_nd hfe_ml hfe_coeff
  rw [ptCoeff_ptSub 8 code _ _ (ptValid_ptMulML 8 _ _ hfe_ml hff_ml)
    (ptValid_ptMulML 8 _ _ hbase.1 hfef_ml)] at hle
  rw [ptCoeff_ptMulML 8 code _ _ hfe_ml hff_ml,
    ptCoeff_ptMulML 8 code _ _ hbase.1 hfef_ml] at hle
  simp_rw [hfe_coeff, hff_coeff, hbase.2, hfef_coeff] at hle
  rw [sum_filter_mul_filter_eq_flatMap (derivList e vamosBasesList) (derivList f vamosBasesList)
    hfe_nd hff_nd code,
    sum_filter_mul_filter_eq_flatMap vamosBasesList (derivList f (derivList e vamosBasesList))
    hnd hfef_nd code] at hle
  have hneg_swap :
      (vamosBasesList.flatMap fun b₁ =>
        (derivList f (derivList e vamosBasesList)).filter fun b₂ =>
          decide (encodeList3 b₁ + encodeList3 b₂ = code)).length =
      ((derivList f (derivList e vamosBasesList)).flatMap fun b₁ =>
        vamosBasesList.filter fun b₂ =>
          decide (encodeList3 b₁ + encodeList3 b₂ = code)).length := by
    clear hle
    have hcount : ∀ L₁ L₂ : List (List (Fin 8)),
        (L₁.flatMap fun a => L₂.filter fun b => decide (encodeList3 a + encodeList3 b = code)).length =
        (L₂.flatMap fun b => L₁.filter fun a => decide (encodeList3 b + encodeList3 a = code)).length := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp
      | cons a as ih =>
          rw [List.flatMap_cons, List.length_append, ih]
          clear ih
          have hl := length_flatMap_filter_cons a as
            (fun x b => decide (encodeList3 b + encodeList3 x = code)) L₂
          have hflt_eq : (fun b : List (Fin 8) =>
              if decide (encodeList3 b + encodeList3 a = code) = true then
                a :: (as.filter fun x => decide (encodeList3 b + encodeList3 x = code))
              else as.filter fun x => decide (encodeList3 b + encodeList3 x = code)) =
              fun b => (a :: as).filter fun x => decide (encodeList3 b + encodeList3 x = code) := by
            funext b
            simp [List.filter_cons]
          rw [hflt_eq] at hl
          have hadd_eq : (fun b : List (Fin 8) => decide (encodeList3 b + encodeList3 a = code)) =
              fun b => decide (encodeList3 a + encodeList3 b = code) := by
            funext b
            simp [Nat.add_comm]
          rw [hl, hadd_eq]
    exact hcount vamosBasesList (derivList f (derivList e vamosBasesList))
  rw [flatMap_derivList_length_pos, hneg_swap, flatMap_derivList_length_neg vamosBasesList hef_ne] at hle
  exact hle

/-- **Rayleigh vs. Definite PSD Determinantal Separation on `V_8`
(`vamos_rayleigh_vs_psd_separation`):**
Unites:
1. `V_8` is a valid rank-`4` finite matroid with `65` bases (`vamosBases_card`),
2. `V_8` satisfies all `28` Wagner–Wei pairwise Rayleigh inequalities (`vamos_isRayleigh_decide`), yet
3. `V_8` violates Ingleton (`16 > 15`, `vamos_violates_ingleton`) and therefore admits **neither**
   a linear representation over any division ring `F` (`vamos_not_linear_representable`) **nor**
   a definite PSD linear determinantal representation `det(I + ∑ x_i A_i)` (`Brändén '11`,
   `vamos_no_psd_linear_det_rep`). -/
theorem vamos_rayleigh_vs_psd_separation :
    vamosMatroid.bases.card = 65 ∧
    (∀ e f : Fin 8, e < f → ∀ code : Nat, code < 2 ^ 13 →
      0 ≤ rayleighPairCoeff vamosBasesList e f code) ∧
    (∀ (F V : Type) [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (w : Fin 8 → V), ¬ (∀ S : Finset (Fin 8),
        Module.finrank F ↥(Submodule.span F (w '' (S : Set (Fin 8)))) = vamosMatroid.rankOf S)) ∧
    (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
      (∀ i : Fin 8, IsSymmetricPSD (A i)) →
      ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S)) :=
  ⟨vamosBases_card, vamos_isRayleigh_decide.2,
    fun F V _ _ _ _ w => vamos_not_linear_representable F V w,
    vamos_no_psd_linear_det_rep⟩

end VamosIngletonAndBrandenObstruction

end PNP.AHKChowRingAndBrandenIngletonCore
