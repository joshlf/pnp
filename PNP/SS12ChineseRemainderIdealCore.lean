/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Operations

/-!
# Depth-3 `ΣΠΣ(k, d)` Circuits and Local Chinese Remainder Ideal Core (Saxena–Seshadhri 2012)

This module builds the algebraic foundation for the arbitrary-field black-box polynomial identity
test of Nitin Saxena and C. Seshadhri, *"Blackbox Identity Testing for Bounded Top-Fanin Depth-3
Circuits: The Field Doesn't Matter"*, *SIAM Journal on Computing* **41**(5):1285–1298, 2012
(`doi:10.1137/10848232`).

Unlike rank-bound approaches over finite fields (where simple minimal zero `ΣΠΣ(k, d)` circuits can
exhibit rank `Ω(log d)` in positive characteristic), Saxena and Seshadhri eliminate the `log d`
factor by working modulo graded Artinian local ideals `I ⊆ 𝕂[z₁, …, zᵣ]` and tracking non-vanishing
inductively on the top fan-in `k` over an arbitrary field `𝔽`.

1. **Circuit models (`Section 1`):** homogeneous (`LinForm`, `ProdGate`, `SPSCircuit`) and affine
   (`AffLinForm`, `AffProdGate`, `AffSPSCircuit`) depth-3 `ΣΠΣ(k, d)` circuits over an arbitrary
   field `𝔽`, together with exact homogenization (`AffSPSCircuit.homogenize`), structural predicates
   (`IsZero`, `IsSimple`, `IsMinimal`), and linear rank (`circuitRank`).
2. **Local parameterized circuits & total homogeneity (`Section 2`):** polynomials in
   `LocalPoly 𝕂 r n := MvPolynomial (Fin n) (MvPolynomial (Fin r) 𝕂)` representing circuits in
   variables `u₁, …, uₙ` with auxiliary local-ring coordinates `z₁, …, zᵣ`, total homogeneity
   (`IsTotalHomog`), and the total-homogeneous component projection (`totalHomogComp`).
3. **Graded Artinian local ideals (`Section 3`):** `LocalHomogIdeal 𝕂 r` captures homogeneous
   proper ideals `I ⊆ 𝕂[z₁, …, zᵣ]` in which every coordinate `zⱼ` is nilpotent, together with
   closure under adjoining a positive-degree homogeneous polynomial (`adjoinHomog`), taking the
   colon ideal (`colonHomog`), and extending by a monic cluster in a fresh coordinate
   (`extendByCluster`).
4. **Faithful field extensions, monic-division colon transfer, and local cluster-CRT (`Section 4`):**
   - `field_ext_ideal_faithful` & `field_ext_local_ideal_faithful`: ideal membership over `𝕂` is
     reflected by any field extension `𝕂 →+* 𝕂'`.
   - `homog_eq_deg_mem_ideal_imp_scalar`: equal-degree total-homogeneous divisibility modulo a
     homogeneous ideal reduces to scalar proportionality.
   - `monic_cluster_mul_mem_imp_colon`: if `Z · C' ∈ I + ⟨Q_c⟩` for a linear-form cluster `Q_c`,
     then `C' ∈ (I : Z) + ⟨Q_c⟩`.
   - `cluster_crt_local` and `list_cluster_crt_local`: Chinese remaindering modulo a graded
     Artinian local ideal `I` for pairwise `z = 0`-coprime polynomial clusters `Q₁, …, Qₚ`.
   - `factor_localProdGate`: exact decomposition of any local product gate into a pure `z`-factor
     `Z(z)` and a list of monic linear-form clusters with pairwise coprime `z = 0` reductions.

All definitions and theorems hold over an arbitrary field `𝔽` of arbitrary characteristic.
-/

namespace PNP.SS12BlackboxPIT

open MvPolynomial

/-! ## Section 1: Concrete Arbitrary-Field `ΣΠΣ(k, d)` Circuit Models -/

/-- A homogeneous linear form `∑ i, coeffs i * x_i` in `n` variables over a field `𝔽`. -/
structure LinForm (𝔽 : Type*) (n : ℕ) where
  -- The coefficient vector of the homogeneous linear form.
  coeffs : Fin n → 𝔽

namespace LinForm

variable {𝔽 : Type*} [Field 𝔽] {n : ℕ}

/-- Convert a homogeneous linear form to an element of `MvPolynomial (Fin n) 𝔽`. -/
noncomputable def toPoly (ℓ : LinForm 𝔽 n) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin n, MvPolynomial.C (ℓ.coeffs i) * MvPolynomial.X i

/-- Evaluate a homogeneous linear form directly at a point `x : Fin n → 𝔽`. -/
def eval (ℓ : LinForm 𝔽 n) (x : Fin n → 𝔽) : 𝔽 :=
  ∑ i : Fin n, ℓ.coeffs i * x i

/-- Polynomial evaluation of `ℓ.toPoly` agrees with direct evaluation `ℓ.eval`. -/
theorem eval_toPoly (ℓ : LinForm 𝔽 n) (x : Fin n → 𝔽) :
    MvPolynomial.eval x ℓ.toPoly = ℓ.eval x := by
  simp [toPoly, eval, map_sum, map_mul]

/-- The polynomial `ℓ.toPoly` is homogeneous of degree `1`. -/
theorem isHomogeneous_toPoly (ℓ : LinForm 𝔽 n) : ℓ.toPoly.IsHomogeneous 1 := by
  unfold toPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (ℓ.coeffs i)).mul (MvPolynomial.isHomogeneous_X 𝔽 i)

/-- The coefficient of the single-variable monomial `X i` in `ℓ.toPoly` is `ℓ.coeffs i`. -/
theorem coeff_single_toPoly (ℓ : LinForm 𝔽 n) (i : Fin n) :
    ℓ.toPoly.coeff (Finsupp.single i 1) = ℓ.coeffs i := by
  unfold toPoly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp
  · intro j _ hji
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
      intro h
      have := congr_arg (fun f : Fin n →₀ ℕ => f j) h
      simp [hji] at this
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- A homogeneous linear form defines the zero polynomial iff its coefficient vector is zero. -/
theorem toPoly_eq_zero_iff (ℓ : LinForm 𝔽 n) : ℓ.toPoly = 0 ↔ ℓ.coeffs = 0 := by
  constructor
  · intro h
    funext i
    have := congr_arg (fun p : MvPolynomial (Fin n) 𝔽 => p.coeff (Finsupp.single i 1)) h
    simpa [coeff_single_toPoly] using this
  · intro h
    simp [toPoly, h]

/-- Scaling a homogeneous linear form scales its polynomial. -/
theorem toPoly_smul (c : 𝔽) (ℓ : LinForm 𝔽 n) :
    (⟨fun i => c * ℓ.coeffs i⟩ : LinForm 𝔽 n).toPoly = MvPolynomial.C c * ℓ.toPoly := by
  simp [toPoly, Finset.mul_sum, map_mul, mul_assoc]

/-- The total degree of `ℓ.toPoly` is at most `1`. -/
theorem totalDegree_toPoly_le (ℓ : LinForm 𝔽 n) : ℓ.toPoly.totalDegree ≤ 1 :=
  ℓ.isHomogeneous_toPoly.totalDegree_le

/-- Every nonzero homogeneous linear form is irreducible in `MvPolynomial (Fin n) 𝔽`. -/
theorem irreducible_toPoly {ℓ : LinForm 𝔽 n} (hℓ : ℓ.coeffs ≠ 0) : Irreducible ℓ.toPoly := by
  have hne : ℓ.toPoly ≠ 0 := by
    rwa [ne_eq, toPoly_eq_zero_iff]
  have hdeg : ℓ.toPoly.totalDegree = 1 := ℓ.isHomogeneous_toPoly.totalDegree hne
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : ℓ.toPoly.totalDegree = 0 := by
      rcases hu with ⟨u, hu'⟩
      have htot : (u : MvPolynomial (Fin n) 𝔽).totalDegree = 0 := by
        have h1 : (1 : MvPolynomial (Fin n) 𝔽).totalDegree = 0 := MvPolynomial.totalDegree_one
        have hmul : ((u : MvPolynomial (Fin n) 𝔽) * (↑u⁻¹ : MvPolynomial (Fin n) 𝔽)).totalDegree =
            (u : MvPolynomial (Fin n) 𝔽).totalDegree + (↑u⁻¹ : MvPolynomial (Fin n) 𝔽).totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
        rw [Units.mul_inv, h1] at hmul
        omega
      rw [← hu']
      exact htot
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact hne hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact hne hab
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
      rw [← hab, hdeg] at this
      exact this.symm
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · left
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha]
      have hc : a.coeff 0 ≠ 0 := by
        intro hc0
        apply ha0
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    · right
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb]
      have hc : b.coeff 0 ≠ 0 := by
        intro hc0
        apply hb0
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

/-- Two nonzero homogeneous linear forms have associated polynomials iff their coefficient vectors
are nonzero scalar multiples of each other. -/
theorem associated_toPoly_iff {ℓ₁ ℓ₂ : LinForm 𝔽 n} (h₁ : ℓ₁.coeffs ≠ 0) (h₂ : ℓ₂.coeffs ≠ 0) :
    Associated ℓ₁.toPoly ℓ₂.toPoly ↔ ∃ c : 𝔽, c ≠ 0 ∧ ∀ i, ℓ₂.coeffs i = c * ℓ₁.coeffs i := by
  constructor
  · rintro ⟨u, hu⟩
    have hdeg1 : ℓ₁.toPoly.totalDegree = 1 :=
      ℓ₁.isHomogeneous_toPoly.totalDegree (by rwa [ne_eq, toPoly_eq_zero_iff])
    have hdeg2 : ℓ₂.toPoly.totalDegree = 1 :=
      ℓ₂.isHomogeneous_toPoly.totalDegree (by rwa [ne_eq, toPoly_eq_zero_iff])
    have hu0 : (u : MvPolynomial (Fin n) 𝔽) ≠ 0 := u.ne_zero
    have h10 : ℓ₁.toPoly ≠ 0 := by rwa [ne_eq, toPoly_eq_zero_iff]
    have hdu : (u : MvPolynomial (Fin n) 𝔽).totalDegree = 0 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain h10 hu0
      rw [hu, hdeg1, hdeg2] at this
      omega
    have huC : (u : MvPolynomial (Fin n) 𝔽) = MvPolynomial.C ((u : MvPolynomial (Fin n) 𝔽).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdu
    refine ⟨(u : MvPolynomial (Fin n) 𝔽).coeff 0, ?_, ?_⟩
    · intro hc
      apply hu0
      rw [huC, hc, map_zero]
    · intro i
      have hcoeff := congr_arg (fun p : MvPolynomial (Fin n) 𝔽 => p.coeff (Finsupp.single i 1)) hu
      rw [huC, mul_comm, MvPolynomial.coeff_C_mul, coeff_single_toPoly, coeff_single_toPoly] at hcoeff
      exact hcoeff.symm
  · rintro ⟨c, hc, hci⟩
    have hu : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) 𝔽) :=
      (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    refine ⟨hu.unit, ?_⟩
    change ℓ₁.toPoly * MvPolynomial.C c = ℓ₂.toPoly
    rw [mul_comm]
    have hsub : ℓ₂ = ⟨fun i => c * ℓ₁.coeffs i⟩ := by
      cases ℓ₂; congr; funext i; exact hci i
    rw [hsub, toPoly_smul]

/-- Non-proportional nonzero homogeneous linear forms are relatively prime in
`MvPolynomial (Fin n) 𝔽`. -/
theorem isRelPrime_toPoly {ℓ₁ ℓ₂ : LinForm 𝔽 n} (h₁ : ℓ₁.coeffs ≠ 0) (h₂ : ℓ₂.coeffs ≠ 0)
    (hnp : ¬ ∃ c : 𝔽, c ≠ 0 ∧ ∀ i, ℓ₂.coeffs i = c * ℓ₁.coeffs i) :
    IsRelPrime ℓ₁.toPoly ℓ₂.toPoly := by
  have hirr₁ : Irreducible ℓ₁.toPoly := irreducible_toPoly h₁
  have hirr₂ : Irreducible ℓ₂.toPoly := irreducible_toPoly h₂
  have hna : ¬ Associated ℓ₁.toPoly ℓ₂.toPoly := by
    rwa [associated_toPoly_iff h₁ h₂]
  intro d hd₁ hd₂
  rcases hd₁ with ⟨e, he⟩
  rcases hirr₁.isUnit_or_isUnit he with hu | heu
  · exact hu
  · exfalso
    have hda : Associated d ℓ₁.toPoly := ⟨heu.unit, he.symm⟩
    have h12 : ℓ₁.toPoly ∣ ℓ₂.toPoly := hda.symm.dvd.trans hd₂
    rcases h12 with ⟨f, hf⟩
    rcases hirr₂.isUnit_or_isUnit hf with hu1 | hfu
    · exact hirr₁.not_isUnit hu1
    · exact hna ⟨hfu.unit, hf.symm⟩

end LinForm

/-- An affine linear form `const + ∑ i, coeffs i * x_i` in `n` variables over a field `𝔽`. -/
structure AffLinForm (𝔽 : Type*) (n : ℕ) where
  -- The linear coefficient vector.
  coeffs : Fin n → 𝔽
  -- The constant term.
  const : 𝔽

namespace AffLinForm

variable {𝔽 : Type*} [Field 𝔽] {n : ℕ}

/-- Convert an affine linear form to an element of `MvPolynomial (Fin n) 𝔽`. -/
noncomputable def toPoly (ℓ : AffLinForm 𝔽 n) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.C ℓ.const + ∑ i : Fin n, MvPolynomial.C (ℓ.coeffs i) * MvPolynomial.X i

/-- Evaluate an affine linear form at `x : Fin n → 𝔽`. -/
def eval (ℓ : AffLinForm 𝔽 n) (x : Fin n → 𝔽) : 𝔽 :=
  ℓ.const + ∑ i : Fin n, ℓ.coeffs i * x i

/-- Polynomial evaluation of `ℓ.toPoly` agrees with `ℓ.eval`. -/
theorem eval_toPoly (ℓ : AffLinForm 𝔽 n) (x : Fin n → 𝔽) :
    MvPolynomial.eval x ℓ.toPoly = ℓ.eval x := by
  simp [toPoly, eval, map_add, map_sum, map_mul]

/-- Homogenize an affine linear form into `n + 1` variables by placing the homogenizing coordinate
at index `0` (`x₀`) and shifting variable `i` to `i.succ`. -/
def homogenize (ℓ : AffLinForm 𝔽 n) : LinForm 𝔽 (n + 1) :=
  ⟨Fin.cons ℓ.const ℓ.coeffs⟩

/-- Evaluating `ℓ.homogenize` at `(c, x)` for `c ≠ 0` equals `c * ℓ.eval (fun i => x i / c)`. -/
theorem eval_homogenize_scale (ℓ : AffLinForm 𝔽 n) {c : 𝔽} (hc : c ≠ 0) (x : Fin n → 𝔽) :
    ℓ.homogenize.eval (Fin.cons c x) = c * ℓ.eval (fun i => x i / c) := by
  unfold homogenize LinForm.eval eval
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp [hc]

/-- Evaluating `ℓ.homogenize` at `(1, x)` recovers `ℓ.eval x`. -/
theorem eval_homogenize_one (ℓ : AffLinForm 𝔽 n) (x : Fin n → 𝔽) :
    ℓ.homogenize.eval (Fin.cons 1 x) = ℓ.eval x := by
  have h := ℓ.eval_homogenize_scale one_ne_zero x
  simpa using h

end AffLinForm

/-- A homogeneous multiplication gate `scalar * ∏ j, factors j` of exact degree `d` in `n`
variables over `𝔽`. -/
structure ProdGate (𝔽 : Type*) (n d : ℕ) where
  -- Scalar multiplier on the product gate.
  scalar : 𝔽
  -- The `d` homogeneous linear factors of the gate.
  factors : Fin d → LinForm 𝔽 n

namespace ProdGate

variable {𝔽 : Type*} [Field 𝔽] {n d : ℕ}

/-- Convert a homogeneous product gate to a polynomial in `MvPolynomial (Fin n) 𝔽`. -/
noncomputable def toPoly (g : ProdGate 𝔽 n d) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.C g.scalar * ∏ j : Fin d, (g.factors j).toPoly

/-- Evaluate a homogeneous product gate at `x : Fin n → 𝔽`. -/
def eval (g : ProdGate 𝔽 n d) (x : Fin n → 𝔽) : 𝔽 :=
  g.scalar * ∏ j : Fin d, (g.factors j).eval x

/-- Polynomial evaluation of `g.toPoly` agrees with `g.eval`. -/
theorem eval_toPoly (g : ProdGate 𝔽 n d) (x : Fin n → 𝔽) :
    MvPolynomial.eval x g.toPoly = g.eval x := by
  simp [toPoly, eval, map_mul, map_prod, LinForm.eval_toPoly]

/-- Every homogeneous degree-`d` product gate computes a homogeneous polynomial of degree `d`. -/
theorem isHomogeneous_toPoly (g : ProdGate 𝔽 n d) : g.toPoly.IsHomogeneous d := by
  unfold toPoly
  have hprod : (∏ j : Fin d, (g.factors j).toPoly).IsHomogeneous (∑ _j : Fin d, (1 : ℕ)) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun j => (g.factors j).toPoly) (fun _ => 1)
      (fun j _ => (g.factors j).isHomogeneous_toPoly)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) g.scalar).mul hprod

end ProdGate

/-- An affine multiplication gate of syntactic degree at most `d` in `n` variables over `𝔽`. -/
structure AffProdGate (𝔽 : Type*) (n d : ℕ) where
  -- Scalar multiplier on the product gate.
  scalar : 𝔽
  -- The list of affine linear factors of the gate.
  factors : List (AffLinForm 𝔽 n)
  -- Syntactic degree bound: the number of factors is at most `d`.
  length_le : factors.length ≤ d

namespace AffProdGate

variable {𝔽 : Type*} [Field 𝔽] {n d : ℕ}

/-- Convert an affine product gate to a polynomial in `MvPolynomial (Fin n) 𝔽`. -/
noncomputable def toPoly (g : AffProdGate 𝔽 n d) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.C g.scalar * (g.factors.map AffLinForm.toPoly).prod

/-- Evaluate an affine product gate directly at `x : Fin n → 𝔽`. -/
def eval (g : AffProdGate 𝔽 n d) (x : Fin n → 𝔽) : 𝔽 :=
  g.scalar * (g.factors.map (fun ℓ => ℓ.eval x)).prod

/-- Polynomial evaluation of `g.toPoly` agrees with `g.eval`. -/
theorem eval_toPoly (g : AffProdGate 𝔽 n d) (x : Fin n → 𝔽) :
    MvPolynomial.eval x g.toPoly = g.eval x := by
  unfold toPoly eval
  rw [map_mul, MvPolynomial.eval_C]
  congr 1
  induction g.factors with
  | nil => simp
  | cons ℓ ls ih =>
    simp [map_mul, AffLinForm.eval_toPoly, ih]

/-- The homogenizing coordinate linear form `x₀` in `n + 1` variables. -/
def homCoord (𝔽 : Type*) [Field 𝔽] (n : ℕ) : LinForm 𝔽 (n + 1) :=
  ⟨Fin.cons 1 (fun _ => 0)⟩

/-- Evaluating `homCoord` at `(c, x)` returns `c`. -/
theorem eval_homCoord (c : 𝔽) (x : Fin n → 𝔽) :
    (homCoord 𝔽 n).eval (Fin.cons c x) = c := by
  unfold homCoord LinForm.eval
  rw [Fin.sum_univ_succ]
  simp

/-- Helper: product over `Fin d` of a list-indexed function padded by `1` equals the list product. -/
private theorem prod_fin_padded {α : Type*} [CommMonoid α] {β : Type*}
    (L : List β) (f : β → α) {d : ℕ} (hlen : L.length ≤ d) :
    (∏ j : Fin d, if h : j.val < L.length then f (L[j.val]'h) else 1) = (L.map f).prod := by
  have h1 :
      (∏ j : Fin d, if h : j.val < L.length then f (L[j.val]'h) else 1) =
      ∏ m ∈ Finset.range d, if h : m < L.length then f (L[m]'h) else 1 :=
    Fin.prod_univ_eq_prod_range (fun m => if h : m < L.length then f (L[m]'h) else 1) d
  rw [h1]
  have hrange :
      (∏ m ∈ Finset.range d, if h : m < L.length then f (L[m]'h) else 1) =
      ∏ m ∈ Finset.range L.length, if h : m < L.length then f (L[m]'h) else 1 := by
    refine (Finset.prod_subset (Finset.range_mono hlen) ?_).symm
    intro m _ hnot
    rw [Finset.mem_range] at hnot
    simp [hnot]
  rw [hrange]
  clear h1 hrange hlen d
  induction L with
  | nil => simp
  | cons a tl ih =>
    change (∏ m ∈ Finset.range (tl.length + 1),
        if h : m < tl.length + 1 then f ((a :: tl)[m]'h) else 1) = (List.map f (a :: tl)).prod
    rw [Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, Nat.succ_lt_succ_iff,
      List.getElem_cons_succ]
    congr 1

/-- Homogenize an affine product gate of degree `≤ d` into an exact degree-`d` homogeneous
product gate in `n + 1` variables by padding with `x₀` factors. -/
def homogenize (g : AffProdGate 𝔽 n d) : ProdGate 𝔽 (n + 1) d where
  scalar := g.scalar
  factors := fun j =>
    if h : j.val < g.factors.length then
      (g.factors[j.val]'h).homogenize
    else
      homCoord 𝔽 n

/-- Evaluating `g.homogenize` at `(c, x)` for `c ≠ 0` equals `c^d * g.eval (fun i => x i / c)`. -/
theorem eval_homogenize_scale (g : AffProdGate 𝔽 n d) {c : 𝔽} (hc : c ≠ 0) (x : Fin n → 𝔽) :
    g.homogenize.eval (Fin.cons c x) = c ^ d * g.eval (fun i => x i / c) := by
  unfold homogenize ProdGate.eval eval
  have hsplit :
      (∏ j : Fin d,
          (if h : j.val < g.factors.length then
            (g.factors[j.val]'h).homogenize
          else homCoord 𝔽 n).eval (Fin.cons c x)) =
      ∏ j : Fin d,
        (c * if h : j.val < g.factors.length then
          (g.factors[j.val]'h).eval (fun i => x i / c)
        else 1) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs with h
    · exact (g.factors[j.val]'h).eval_homogenize_scale hc x
    · rw [eval_homCoord, mul_one]
  rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_fin_padded g.factors (fun ℓ => ℓ.eval (fun i => x i / c)) g.length_le]
  ring

/-- Evaluating `g.homogenize` at `(1, x)` recovers `g.eval x`. -/
theorem eval_homogenize_one (g : AffProdGate 𝔽 n d) (x : Fin n → 𝔽) :
    g.homogenize.eval (Fin.cons 1 x) = g.eval x := by
  have h := g.eval_homogenize_scale one_ne_zero x
  simpa using h

end AffProdGate

/-- A homogeneous depth-3 `ΣΠΣ(k, d)` circuit in `n` variables over a field `𝔽`, computing the
sum of `k` homogeneous degree-`d` product gates. -/
structure SPSCircuit (𝔽 : Type*) (n k d : ℕ) where
  -- The `k` product gates summed at the top addition gate.
  gates : Fin k → ProdGate 𝔽 n d

namespace SPSCircuit

variable {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}

/-- The multivariate polynomial computed by a homogeneous `ΣΠΣ(k, d)` circuit. -/
noncomputable def evalPoly (C : SPSCircuit 𝔽 n k d) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin k, (C.gates i).toPoly

/-- Direct evaluation of a homogeneous `ΣΠΣ(k, d)` circuit at `x : Fin n → 𝔽`. -/
def evalAt (C : SPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) : 𝔽 :=
  ∑ i : Fin k, (C.gates i).eval x

/-- Direct evaluation agrees with polynomial evaluation. -/
theorem eval_evalPoly (C : SPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) :
    MvPolynomial.eval x C.evalPoly = C.evalAt x := by
  simp [evalPoly, evalAt, map_sum, ProdGate.eval_toPoly]

/-- Every homogeneous `ΣΠΣ(k, d)` circuit computes a homogeneous polynomial of degree `d`. -/
theorem isHomogeneous_evalPoly (C : SPSCircuit 𝔽 n k d) : C.evalPoly.IsHomogeneous d := by
  unfold evalPoly
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (C.gates i).isHomogeneous_toPoly)

/-- A homogeneous `ΣΠΣ(k, d)` circuit is identically zero when its formal polynomial vanishes. -/
def IsZero (C : SPSCircuit 𝔽 n k d) : Prop :=
  C.evalPoly = 0

/-- A homogeneous `ΣΠΣ(k, d)` circuit is simple when no non-unit polynomial divides every gate. -/
def IsSimple (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ p : MvPolynomial (Fin n) 𝔽, (∀ i : Fin k, p ∣ (C.gates i).toPoly) → IsUnit p

/-- A homogeneous `ΣΠΣ(k, d)` circuit is minimal when no proper nonempty subset of gates sums to
the zero polynomial. -/
def IsMinimal (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
    ∑ i ∈ S, (C.gates i).toPoly ≠ 0

/-- The linear rank of a homogeneous `ΣΠΣ(k, d)` circuit: the dimension over `𝔽` of the span of
all coefficient vectors appearing in its linear forms. -/
noncomputable def circuitRank (C : SPSCircuit 𝔽 n k d) : ℕ :=
  Module.finrank 𝔽
    (Submodule.span 𝔽
      { v : Fin n → 𝔽 | ∃ (i : Fin k) (j : Fin d), ((C.gates i).factors j).coeffs = v })

/-- The linear rank of any `n`-variable `ΣΠΣ(k, d)` circuit is at most `n`. -/
theorem circuitRank_le_vars (C : SPSCircuit 𝔽 n k d) : C.circuitRank ≤ n := by
  unfold circuitRank
  have h := Submodule.finrank_le
    (Submodule.span 𝔽
      { v : Fin n → 𝔽 | ∃ (i : Fin k) (j : Fin d), ((C.gates i).factors j).coeffs = v })
  simpa [Module.finrank_pi] using h

end SPSCircuit

/-- An affine depth-3 `ΣΠΣ(k, d)` circuit in `n` variables over a field `𝔽`, computing the sum of
`k` affine multiplication gates of degree at most `d`. -/
structure AffSPSCircuit (𝔽 : Type*) (n k d : ℕ) where
  -- The `k` affine product gates summed at the top addition gate.
  gates : Fin k → AffProdGate 𝔽 n d

namespace AffSPSCircuit

variable {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}

/-- The multivariate polynomial computed by an affine `ΣΠΣ(k, d)` circuit. -/
noncomputable def evalPoly (C : AffSPSCircuit 𝔽 n k d) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin k, (C.gates i).toPoly

/-- Direct evaluation of an affine `ΣΠΣ(k, d)` circuit at `x : Fin n → 𝔽`. -/
def evalAt (C : AffSPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) : 𝔽 :=
  ∑ i : Fin k, (C.gates i).eval x

/-- Direct evaluation agrees with polynomial evaluation. -/
theorem eval_evalPoly (C : AffSPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) :
    MvPolynomial.eval x C.evalPoly = C.evalAt x := by
  simp [evalPoly, evalAt, map_sum, AffProdGate.eval_toPoly]

/-- An affine `ΣΠΣ(k, d)` circuit is identically zero when its formal polynomial vanishes. -/
def IsZero (C : AffSPSCircuit 𝔽 n k d) : Prop :=
  C.evalPoly = 0

/-- Homogenize an affine `ΣΠΣ(k, d)` circuit into a homogeneous degree-`d` `ΣΠΣ(k, d)` circuit in
`n + 1` variables. -/
def homogenize (C : AffSPSCircuit 𝔽 n k d) : SPSCircuit 𝔽 (n + 1) k d where
  gates := fun i => (C.gates i).homogenize

/-- Evaluating `C.homogenize` at `(c, x)` for `c ≠ 0` equals `c^d * C.evalAt (fun i => x i / c)`. -/
theorem eval_homogenize_scale (C : AffSPSCircuit 𝔽 n k d) {c : 𝔽} (hc : c ≠ 0) (x : Fin n → 𝔽) :
    C.homogenize.evalAt (Fin.cons c x) = c ^ d * C.evalAt (fun i => x i / c) := by
  unfold homogenize SPSCircuit.evalAt evalAt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (C.gates i).eval_homogenize_scale hc x)

/-- Evaluating `C.homogenize` at `(1, x)` recovers `C.evalAt x`. -/
theorem eval_homogenize_one (C : AffSPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) :
    C.homogenize.evalAt (Fin.cons 1 x) = C.evalAt x := by
  have h := C.eval_homogenize_scale one_ne_zero x
  simpa using h

/-- The polynomial substitution `x₀ ↦ 1, x_{i+1} ↦ x_i` recovers `C.evalPoly` from
`C.homogenize.evalPoly`. -/
theorem aeval_homogenize_eq (C : AffSPSCircuit 𝔽 n k d) :
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) 𝔽) MvPolynomial.X) C.homogenize.evalPoly =
      C.evalPoly := by
  have hlin : ∀ ℓ : AffLinForm 𝔽 n,
      MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) 𝔽) MvPolynomial.X) ℓ.homogenize.toPoly =
        ℓ.toPoly := by
    intro ℓ
    unfold AffLinForm.homogenize LinForm.toPoly AffLinForm.toPoly
    rw [map_sum, Fin.sum_univ_succ]
    simp [map_mul]
  have hhomCoord :
      MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) 𝔽) MvPolynomial.X)
        (AffProdGate.homCoord 𝔽 n).toPoly = 1 := by
    unfold AffProdGate.homCoord LinForm.toPoly
    rw [map_sum, Fin.sum_univ_succ]
    simp
  unfold homogenize SPSCircuit.evalPoly evalPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold AffProdGate.homogenize ProdGate.toPoly AffProdGate.toPoly
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  congr 1
  have hstep :
      (∏ j : Fin d,
          MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) 𝔽) MvPolynomial.X)
            (if h : j.val < (C.gates i).factors.length then
              ((C.gates i).factors[j.val]'h).homogenize
            else AffProdGate.homCoord 𝔽 n).toPoly) =
      ∏ j : Fin d,
        if h : j.val < (C.gates i).factors.length then
          ((C.gates i).factors[j.val]'h).toPoly
        else 1 := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs with h
    · exact hlin _
    · exact hhomCoord
  rw [hstep]
  exact AffProdGate.prod_fin_padded (C.gates i).factors AffLinForm.toPoly (C.gates i).length_le

/-- Homogenizing a nonzero affine `ΣΠΣ(k, d)` circuit yields a nonzero homogeneous circuit. -/
theorem homogenize_ne_zero (C : AffSPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero) :
    ¬ C.homogenize.IsZero := by
  intro hz
  apply hC
  unfold IsZero
  rw [← C.aeval_homogenize_eq, hz, map_zero]

end AffSPSCircuit

/-! ## Section 2: Local Parameterized Polynomials, Circuits, and Total Homogeneity -/

/-- Multivariate polynomials in `n` active variables `u₀, …, uₙ₋₁` with coefficients in the
auxiliary local-ring polynomial algebra `𝕂[z₀, …, zᵣ₋₁]`. -/
abbrev LocalPoly (𝕂 : Type*) [CommSemiring 𝕂] (r n : ℕ) :=
  MvPolynomial (Fin n) (MvPolynomial (Fin r) 𝕂)

/-- Specialization of a `LocalPoly 𝕂 r n` at `z = 0`, producing a polynomial in `u` over `𝕂`. -/
noncomputable def evalZZero {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ} :
    LocalPoly 𝕂 r n →+* MvPolynomial (Fin n) 𝕂 :=
  MvPolynomial.map (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)))

/-- The degree of a monomial exponent vector `μ : σ →₀ ℕ`, matching `Finsupp.degree` and
`Finsupp.weight 1`. -/
abbrev monomDeg {σ : Type*} (μ : σ →₀ ℕ) : ℕ :=
  Finsupp.degree μ

/-- `Finsupp.weight 1` coincides with `monomDeg`. -/
theorem weight_one_eq_monomDeg {σ : Type*} (μ : σ →₀ ℕ) :
    (Finsupp.weight (1 : σ → ℕ)) μ = monomDeg μ := by
  simp [monomDeg, Finsupp.degree_eq_weight_one]; rfl

/-- The monomial degree of `0` is `0`. -/
theorem monomDeg_zero {σ : Type*} : monomDeg (0 : σ →₀ ℕ) = 0 := by
  simp [monomDeg]

/-- Monomial degree is additive in the exponent vector. -/
theorem monomDeg_add {σ : Type*} (μ₁ μ₂ : σ →₀ ℕ) :
    monomDeg (μ₁ + μ₂) = monomDeg μ₁ + monomDeg μ₂ := by
  rw [← weight_one_eq_monomDeg, ← weight_one_eq_monomDeg, ← weight_one_eq_monomDeg, map_add]

/-- The monomial degree of `Finsupp.single i k` is `k`. -/
theorem monomDeg_single {σ : Type*} (i : σ) (k : ℕ) :
    monomDeg (Finsupp.single i k) = k := by
  simp [monomDeg]

/-- A monomial exponent vector has degree `0` iff it is `0`. -/
theorem monomDeg_eq_zero_iff {σ : Type*} (μ : σ →₀ ℕ) : monomDeg μ = 0 ↔ μ = 0 := by
  constructor
  · intro h
    ext i
    have hle : μ i ≤ monomDeg μ := by
      unfold monomDeg Finsupp.degree
      by_cases hi : i ∈ μ.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · intro h; subst h; exact monomDeg_zero

/-- Evaluating a polynomial at `0` extracts its constant coefficient `coeff 0`. -/
theorem eval_zero_eq_coeff_zero {𝕂 : Type*} [CommSemiring 𝕂] {r : ℕ}
    (f : MvPolynomial (Fin r) 𝕂) :
    MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) f = f.coeff 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
  | mul_X p i _ =>
    rw [map_mul, MvPolynomial.eval_X, mul_zero, MvPolynomial.coeff_mul_X']
    simp

/-- The degree-`0` homogeneous component of `f` equals `C (eval 0 f)`. -/
theorem homogeneousComponent_zero_eq_eval_zero {𝕂 : Type*} [CommSemiring 𝕂] {r : ℕ}
    (f : MvPolynomial (Fin r) 𝕂) :
    f.homogeneousComponent 0 = MvPolynomial.C (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) f) := by
  ext ν
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C, eval_zero_eq_coeff_zero]
  by_cases hν : ν = 0
  · subst hν; simp
  · have hpos : Finsupp.degree ν ≠ 0 := by
      change monomDeg ν ≠ 0; rwa [ne_eq, monomDeg_eq_zero_iff]
    have hne : (0 : Fin r →₀ ℕ) ≠ ν := Ne.symm hν
    simp [hpos, hne]

/-- If `f` is homogeneous of degree `b`, then `f.homogeneousComponent b = f`. -/
theorem homogeneousComponent_of_isHomogeneous {𝕂 : Type*} [CommSemiring 𝕂] {r b : ℕ}
    {f : MvPolynomial (Fin r) 𝕂} (hf : f.IsHomogeneous b) :
    f.homogeneousComponent b = f := by
  ext ν
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases h0 : f.coeff ν = 0
  · simp [h0]
  · have hdeg := hf h0
    rw [weight_one_eq_monomDeg] at hdeg
    simp [hdeg]

/-- Helper: a positive-degree homogeneous polynomial vanishes at `0`. -/
theorem eval_zero_of_isHomogeneous {𝕂 : Type*} [CommSemiring 𝕂] {r b : ℕ}
    {Z : MvPolynomial (Fin r) 𝕂} (hZ : Z.IsHomogeneous b) (hb : b ≠ 0) :
    MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) Z = 0 := by
  rw [eval_zero_eq_coeff_zero]
  by_contra h0
  have hdeg := hZ h0
  rw [weight_one_eq_monomDeg, monomDeg_zero] at hdeg
  exact hb hdeg.symm

/-- Helper: homogeneous component of a product when the left factor is homogeneous of degree `b`. -/
theorem homogeneousComponent_mul_of_isHomogeneous_left {𝕂 : Type*} [CommSemiring 𝕂] {r b : ℕ}
    {Z : MvPolynomial (Fin r) 𝕂} (hZ : Z.IsHomogeneous b) (g : MvPolynomial (Fin r) 𝕂) (d : ℕ) :
    (Z * g).homogeneousComponent d =
      if b ≤ d then Z * g.homogeneousComponent (d - b) else 0 := by
  ext ν
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hbd : b ≤ d
  · simp only [hbd, ↓reduceIte]
    by_cases hν : Finsupp.degree ν = d
    · simp only [hν, ↓reduceIte, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hZp : Z.coeff p.1 = 0
      · simp [hZp]
      · have hp1 : Finsupp.degree p.1 = b := by
          have := hZ hZp; rwa [weight_one_eq_monomDeg] at this
        have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = d := by
          have := monomDeg_add p.1 p.2; unfold monomDeg at this; rw [← this, hp, hν]
        have hp2 : Finsupp.degree p.2 = d - b := by omega
        simp [hp2]
    · simp only [hν, ↓reduceIte, MvPolynomial.coeff_mul]
      symm
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hZp : Z.coeff p.1 = 0
      · simp [hZp]
      · have hp1 : Finsupp.degree p.1 = b := by
          have := hZ hZp; rwa [weight_one_eq_monomDeg] at this
        have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree ν := by
          have := monomDeg_add p.1 p.2; unfold monomDeg at this; rw [← this, hp]
        have hne : Finsupp.degree p.2 ≠ d - b := by omega
        simp [hne]
  · simp only [hbd, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hν
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      by_cases hZp : Z.coeff p.1 = 0
      · simp [hZp]
      · have hp1 : Finsupp.degree p.1 = b := by
          have := hZ hZp; rwa [weight_one_eq_monomDeg] at this
        have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = d := by
          have := monomDeg_add p.1 p.2; unfold monomDeg at this; rw [← this, hp, hν]
        omega
    · rfl

/-- Helper: homogeneous component of an arbitrary product `a * x` expands by degree convolution. -/
theorem homogeneousComponent_mul_expand {𝕂 : Type*} [CommSemiring 𝕂] {r : ℕ}
    (a x : MvPolynomial (Fin r) 𝕂) (d : ℕ) :
    (a * x).homogeneousComponent d =
      ∑ k ∈ Finset.range (d + 1), a.homogeneousComponent (d - k) * x.homogeneousComponent k := by
  ext ν
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  by_cases hν : Finsupp.degree ν = d
  · simp only [hν, ↓reduceIte]
    rw [MvPolynomial.coeff_mul]
    have hswap :
        (∑ k ∈ Finset.range (d + 1),
          (a.homogeneousComponent (d - k) * x.homogeneousComponent k).coeff ν) =
        ∑ p ∈ Finset.antidiagonal ν,
          ∑ k ∈ Finset.range (d + 1),
            (a.homogeneousComponent (d - k)).coeff p.1 * (x.homogeneousComponent k).coeff p.2 := by
      simp_rw [MvPolynomial.coeff_mul]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_antidiagonal] at hp
    have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = d := by
      have := monomDeg_add p.1 p.2; unfold monomDeg at this; rw [← this, hp, hν]
    rw [Finset.sum_eq_single (Finsupp.degree p.2)]
    · rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      have h1 : Finsupp.degree p.1 = d - Finsupp.degree p.2 := by omega
      simp [h1]
    · intro k _ hk
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      simp [hk.symm]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · simp only [hν, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      have hadd : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree ν := by
        have := monomDeg_add p.1 p.2; unfold monomDeg at this; rw [← this, hp]
      omega
    · ring
    · ring
    · ring

/-- A `LocalPoly 𝕂 r n` is total-homogeneous of degree `d` when every nonzero monomial `z^ν u^μ`
satisfies `monomDeg μ + monomDeg ν = d`. -/
def IsTotalHomog {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ} (d : ℕ) (P : LocalPoly 𝕂 r n) : Prop :=
  ∀ (μ : Fin n →₀ ℕ) (ν : Fin r →₀ ℕ), (P.coeff μ).coeff ν ≠ 0 → monomDeg μ + monomDeg ν = d

/-- The zero polynomial is total-homogeneous of every degree `d`. -/
theorem isTotalHomog_zero {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ} (d : ℕ) :
    IsTotalHomog d (0 : LocalPoly 𝕂 r n) := by
  intro μ ν h
  simp at h

/-- Sums of total-homogeneous polynomials of degree `d` are total-homogeneous of degree `d`. -/
theorem isTotalHomog_add {𝕂 : Type*} [CommSemiring 𝕂] {r n d : ℕ} {P Q : LocalPoly 𝕂 r n}
    (hP : IsTotalHomog d P) (hQ : IsTotalHomog d Q) : IsTotalHomog d (P + Q) := by
  intro μ ν h
  have h' : (P.coeff μ).coeff ν + (Q.coeff μ).coeff ν ≠ 0 := by
    simpa [AddMonoidAlgebra.coeff_add] using h
  by_cases h1 : (P.coeff μ).coeff ν = 0
  · rw [h1, zero_add] at h'
    exact hQ μ ν h'
  · exact hP μ ν h1

/-- Finite sums of total-homogeneous polynomials of degree `d` are total-homogeneous of degree `d`. -/
theorem isTotalHomog_sum {𝕂 : Type*} [CommSemiring 𝕂] {r n d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LocalPoly 𝕂 r n) (hf : ∀ i ∈ s, IsTotalHomog d (f i)) :
    IsTotalHomog d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTotalHomog_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isTotalHomog_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Products of total-homogeneous polynomials of degrees `d₁` and `d₂` are total-homogeneous of
degree `d₁ + d₂`. -/
theorem isTotalHomog_mul {𝕂 : Type*} [CommSemiring 𝕂] {r n d₁ d₂ : ℕ} {P Q : LocalPoly 𝕂 r n}
    (hP : IsTotalHomog d₁ P) (hQ : IsTotalHomog d₂ Q) : IsTotalHomog (d₁ + d₂) (P * Q) := by
  intro μ ν h
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_sum] at h
  obtain ⟨⟨μ₁, μ₂⟩, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hμ
  rw [MvPolynomial.coeff_mul] at hterm
  obtain ⟨⟨ν₁, ν₂⟩, hν, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  rw [Finset.mem_antidiagonal] at hν
  have hp1 : (P.coeff μ₁).coeff ν₁ ≠ 0 := left_ne_zero_of_mul hprod
  have hq2 : (Q.coeff μ₂).coeff ν₂ ≠ 0 := right_ne_zero_of_mul hprod
  have hd1 := hP μ₁ ν₁ hp1
  have hd2 := hQ μ₂ ν₂ hq2
  have hmu : monomDeg μ₁ + monomDeg μ₂ = monomDeg μ := by
    rw [← monomDeg_add, hμ]
  have hnu : monomDeg ν₁ + monomDeg ν₂ = monomDeg ν := by
    rw [← monomDeg_add, hν]
  omega

/-- Embedding a `z`-homogeneous polynomial `Z` of degree `b` as a `u`-constant yields a
total-homogeneous polynomial of degree `b`. -/
theorem isTotalHomog_C_of_isHomogeneous {𝕂 : Type*} [CommSemiring 𝕂] {r n b : ℕ}
    {Z : MvPolynomial (Fin r) 𝕂} (hZ : Z.IsHomogeneous b) :
    IsTotalHomog b (MvPolynomial.C Z : LocalPoly 𝕂 r n) := by
  intro μ ν h
  rw [MvPolynomial.coeff_C] at h
  split_ifs at h with hμ
  · subst hμ
    simp only [monomDeg_zero, zero_add]
    have := hZ h
    rwa [weight_one_eq_monomDeg] at this
  · simp at h

/-- Embedding a `u`-variable `X i` with scalar `c` yields a total-homogeneous polynomial of
degree `1`. -/
theorem isTotalHomog_C_C_mul_X {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ} (c : 𝕂) (i : Fin n) :
    IsTotalHomog 1 (MvPolynomial.C (MvPolynomial.C c) * MvPolynomial.X i : LocalPoly 𝕂 r n) := by
  intro μ ν h
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at h
  split_ifs at h with hμ
  · subst hμ
    rw [mul_one, MvPolynomial.coeff_C] at h
    split_ifs at h with hν
    · subst hν; simp [monomDeg_zero]
    · exact False.elim (h rfl)
  · simp at h

/-- A homogeneous linear form in `(z, u)` over `𝕂`: `∑ j, zCoeffs j * z_j + ∑ i, uCoeffs i * u_i`. -/
structure LocalLinForm (𝕂 : Type*) (r n : ℕ) where
  -- Coefficients on the local-ring coordinates `z₀, …, zᵣ₋₁`.
  zCoeffs : Fin r → 𝕂
  -- Coefficients on the active coordinates `u₀, …, uₙ₋₁`.
  uCoeffs : Fin n → 𝕂

namespace LocalLinForm

variable {𝕂 : Type*} [Field 𝕂] {r n : ℕ}

/-- The pure `z`-part `∑ j, zCoeffs j * z_j` in `MvPolynomial (Fin r) 𝕂`. -/
noncomputable def zPart (L : LocalLinForm 𝕂 r n) : MvPolynomial (Fin r) 𝕂 :=
  ∑ j : Fin r, MvPolynomial.C (L.zCoeffs j) * MvPolynomial.X j

/-- The `u`-part as a homogeneous linear form in `n` variables over `𝕂`. -/
def uPart (L : LocalLinForm 𝕂 r n) : LinForm 𝕂 n :=
  ⟨L.uCoeffs⟩

/-- The `z`-part is homogeneous of degree `1` in `z`. -/
theorem isHomogeneous_zPart (L : LocalLinForm 𝕂 r n) : L.zPart.IsHomogeneous 1 := by
  unfold zPart
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_C (Fin r) (L.zCoeffs j)).mul
    (MvPolynomial.isHomogeneous_X 𝕂 j)

/-- Convert a local linear form to an element of `LocalPoly 𝕂 r n`. -/
noncomputable def toLocalPoly (L : LocalLinForm 𝕂 r n) : LocalPoly 𝕂 r n :=
  MvPolynomial.C L.zPart +
    ∑ i : Fin n, MvPolynomial.C (MvPolynomial.C (L.uCoeffs i)) * MvPolynomial.X i

/-- Alternative form expressing `toLocalPoly` via `MvPolynomial.map MvPolynomial.C L.uPart.toPoly`. -/
theorem toLocalPoly_eq_C_add_map (L : LocalLinForm 𝕂 r n) :
    L.toLocalPoly = MvPolynomial.C L.zPart + MvPolynomial.map MvPolynomial.C L.uPart.toPoly := by
  unfold toLocalPoly uPart LinForm.toPoly
  simp [map_sum, map_mul]

/-- Every `LocalLinForm` defines a total-homogeneous polynomial of degree `1`. -/
theorem isTotalHomog_toLocalPoly (L : LocalLinForm 𝕂 r n) :
    IsTotalHomog 1 L.toLocalPoly := by
  unfold toLocalPoly
  refine isTotalHomog_add (isTotalHomog_C_of_isHomogeneous L.isHomogeneous_zPart) ?_
  exact isTotalHomog_sum Finset.univ _ (fun i _ => isTotalHomog_C_C_mul_X (L.uCoeffs i) i)

/-- Setting `z = 0` in `L.toLocalPoly` recovers `L.uPart.toPoly`. -/
theorem evalZZero_toLocalPoly (L : LocalLinForm 𝕂 r n) :
    evalZZero L.toLocalPoly = L.uPart.toPoly := by
  unfold evalZZero toLocalPoly zPart uPart LinForm.toPoly
  simp [map_add, map_sum, map_mul]

/-- If `L.uCoeffs = 0`, then `L.toLocalPoly = C L.zPart`. -/
theorem toLocalPoly_of_uCoeffs_eq_zero (L : LocalLinForm 𝕂 r n) (h : L.uCoeffs = 0) :
    L.toLocalPoly = MvPolynomial.C L.zPart := by
  simp [toLocalPoly, h]

end LocalLinForm

/-- A local homogeneous multiplication gate of exact degree `d` in `(z, u)` over `𝕂`. -/
structure LocalProdGate (𝕂 : Type*) (r n d : ℕ) where
  -- Scalar multiplier in `𝕂`.
  scalar : 𝕂
  -- List of homogeneous linear forms in `(z, u)`.
  factors : List (LocalLinForm 𝕂 r n)
  -- Exact degree invariant.
  length_eq : factors.length = d

namespace LocalProdGate

variable {𝕂 : Type*} [Field 𝕂] {r n d : ℕ}

/-- Convert a local product gate to an element of `LocalPoly 𝕂 r n`. -/
noncomputable def toLocalPoly (g : LocalProdGate 𝕂 r n d) : LocalPoly 𝕂 r n :=
  MvPolynomial.C (MvPolynomial.C g.scalar) * (g.factors.map LocalLinForm.toLocalPoly).prod

/-- Every `LocalProdGate 𝕂 r n d` is total-homogeneous of degree `d`. -/
theorem isTotalHomog_toLocalPoly (g : LocalProdGate 𝕂 r n d) :
    IsTotalHomog d g.toLocalPoly := by
  unfold toLocalPoly
  have hsc : IsTotalHomog 0 (MvPolynomial.C (MvPolynomial.C g.scalar) : LocalPoly 𝕂 r n) :=
    isTotalHomog_C_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin r) g.scalar)
  have hlist : ∀ (L : List (LocalLinForm 𝕂 r n)),
      IsTotalHomog L.length (L.map LocalLinForm.toLocalPoly).prod := by
    intro L
    induction L with
    | nil =>
      simpa using (isTotalHomog_C_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin r) (1 : 𝕂)) :
        IsTotalHomog 0 (1 : LocalPoly 𝕂 r n))
    | cons f fs ih =>
      rw [List.length_cons, List.map_cons, List.prod_cons, add_comm]
      exact isTotalHomog_mul f.isTotalHomog_toLocalPoly ih
  have hprod := hlist g.factors
  rw [g.length_eq] at hprod
  simpa using isTotalHomog_mul hsc hprod

end LocalProdGate

/-- A local homogeneous `ΣΠΣ(k, d)` circuit in `(z, u)` over `𝕂`. -/
structure LocalSPSCircuit (𝕂 : Type*) (r n k d : ℕ) where
  -- The `k` local product gates summed at the top addition gate.
  gates : Fin k → LocalProdGate 𝕂 r n d

namespace LocalSPSCircuit

variable {𝕂 : Type*} [Field 𝕂] {r n k d : ℕ}

/-- The `LocalPoly 𝕂 r n` computed by a local `ΣΠΣ(k, d)` circuit. -/
noncomputable def evalLocalPoly (C : LocalSPSCircuit 𝕂 r n k d) : LocalPoly 𝕂 r n :=
  ∑ i : Fin k, (C.gates i).toLocalPoly

/-- Every `LocalSPSCircuit 𝕂 r n k d` is total-homogeneous of degree `d`. -/
theorem isTotalHomog_evalLocalPoly (C : LocalSPSCircuit 𝕂 r n k d) :
    IsTotalHomog d C.evalLocalPoly :=
  isTotalHomog_sum Finset.univ _ (fun i _ => (C.gates i).isTotalHomog_toLocalPoly)

end LocalSPSCircuit

/-- The total-homogeneous component of degree `d` of `P : LocalPoly 𝕂 r n`, retaining exactly
monomials `z^ν u^μ` with `monomDeg μ + monomDeg ν = d`. -/
noncomputable def totalHomogComp {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ}
    (d : ℕ) (P : LocalPoly 𝕂 r n) : LocalPoly 𝕂 r n :=
  ∑ μ ∈ P.support,
    if monomDeg μ ≤ d then
      MvPolynomial.monomial μ ((P.coeff μ).homogeneousComponent (d - monomDeg μ))
    else 0

/-- Explicit coefficient formula for `totalHomogComp d P`. -/
theorem coeff_totalHomogComp {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ}
    (d : ℕ) (P : LocalPoly 𝕂 r n) (μ : Fin n →₀ ℕ) :
    (totalHomogComp d P).coeff μ =
      if monomDeg μ ≤ d then (P.coeff μ).homogeneousComponent (d - monomDeg μ) else 0 := by
  classical
  unfold totalHomogComp
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]; simp
      · simp
    · intro μ' _ hne
      split_ifs
      · rw [MvPolynomial.coeff_monomial]; simp [hne]
      · simp
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : P.coeff μ = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    have hsum0 :
        (∑ μ' ∈ P.support,
          (if monomDeg μ' ≤ d then
            MvPolynomial.monomial μ' ((P.coeff μ').homogeneousComponent (d - monomDeg μ'))
          else 0).coeff μ) = 0 := by
      refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
      have hne : μ' ≠ μ := fun heq => hmem (heq ▸ hμ')
      split_ifs
      · rw [MvPolynomial.coeff_monomial]; simp [hne]
      · simp
    rw [hsum0, hzero, map_zero, ite_self]

/-- Double-coefficient formula for `totalHomogComp d P`. -/
theorem coeff_coeff_totalHomogComp {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ}
    (d : ℕ) (P : LocalPoly 𝕂 r n) (μ : Fin n →₀ ℕ) (ν : Fin r →₀ ℕ) :
    ((totalHomogComp d P).coeff μ).coeff ν =
      if monomDeg μ + monomDeg ν = d then (P.coeff μ).coeff ν else 0 := by
  rw [coeff_totalHomogComp]
  by_cases hle : monomDeg μ ≤ d
  · simp only [hle, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent]
    have hiff : Finsupp.degree ν = d - monomDeg μ ↔ monomDeg μ + Finsupp.degree ν = d := by
      omega
    simp only [monomDeg, hiff]
  · simp only [hle, ↓reduceIte]
    have hne : monomDeg μ + monomDeg ν ≠ d := by omega
    simp [hne]

/-- `totalHomogComp d` is the identity on total-homogeneous polynomials of degree `d`. -/
theorem totalHomogComp_of_isTotalHomog {𝕂 : Type*} [CommSemiring 𝕂] {r n d : ℕ}
    {P : LocalPoly 𝕂 r n} (hP : IsTotalHomog d P) : totalHomogComp d P = P := by
  ext μ ν
  rw [coeff_coeff_totalHomogComp]
  by_cases h0 : (P.coeff μ).coeff ν = 0
  · simp [h0]
  · simp [hP μ ν h0]

/-- `totalHomogComp d` is total-homogeneous of degree `d`. -/
theorem isTotalHomog_totalHomogComp {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ}
    (d : ℕ) (P : LocalPoly 𝕂 r n) : IsTotalHomog d (totalHomogComp d P) := by
  intro μ ν h
  rw [coeff_coeff_totalHomogComp] at h
  split_ifs at h with hd
  · exact hd
  · exact False.elim (h rfl)

/-- `totalHomogComp d` is additive. -/
theorem totalHomogComp_add {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ} (d : ℕ)
    (P Q : LocalPoly 𝕂 r n) :
    totalHomogComp d (P + Q) = totalHomogComp d P + totalHomogComp d Q := by
  ext μ ν
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_coeff_totalHomogComp]
  split_ifs <;> simp

/-- `totalHomogComp d` preserves negation. -/
theorem totalHomogComp_neg {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ} (d : ℕ) (P : LocalPoly 𝕂 r n) :
    totalHomogComp d (-P) = -totalHomogComp d P := by
  ext μ ν
  simp only [MvPolynomial.coeff_neg, coeff_coeff_totalHomogComp]
  split_ifs <;> simp

/-- `totalHomogComp d` preserves subtraction. -/
theorem totalHomogComp_sub {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ} (d : ℕ)
    (P Q : LocalPoly 𝕂 r n) :
    totalHomogComp d (P - Q) = totalHomogComp d P - totalHomogComp d Q := by
  rw [sub_eq_add_neg, totalHomogComp_add, totalHomogComp_neg, ← sub_eq_add_neg]

/-- The degree-`d` total-homogeneous component of `B * Q`, when `Q` is total-homogeneous of degree
`b ≤ d`, equals `totalHomogComp (d - b) B * Q`. -/
theorem totalHomogComp_mul_of_isTotalHomog {𝕂 : Type*} [CommSemiring 𝕂] {r n d b : ℕ}
    (hbd : b ≤ d) (B Q : LocalPoly 𝕂 r n) (hQ : IsTotalHomog b Q) :
    totalHomogComp d (B * Q) = totalHomogComp (d - b) B * Q := by
  ext μ ν
  rw [coeff_coeff_totalHomogComp, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  by_cases hd : monomDeg μ + monomDeg ν = d
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mem_antidiagonal] at hq
    rw [coeff_coeff_totalHomogComp]
    by_cases hq0 : (Q.coeff p.2).coeff q.2 = 0
    · simp [hq0]
    · have hqb := hQ p.2 q.2 hq0
      have hmu : monomDeg p.1 + monomDeg p.2 = monomDeg μ := by
        rw [← monomDeg_add, hp]
      have hnu : monomDeg q.1 + monomDeg q.2 = monomDeg ν := by
        rw [← monomDeg_add, hq]
      have hp1 : monomDeg p.1 + monomDeg q.1 = d - b := by omega
      simp [hp1]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun q hq => ?_)
    rw [Finset.mem_antidiagonal] at hq
    rw [coeff_coeff_totalHomogComp]
    by_cases hq0 : (Q.coeff p.2).coeff q.2 = 0
    · simp [hq0]
    · have hqb := hQ p.2 q.2 hq0
      have hmu : monomDeg p.1 + monomDeg p.2 = monomDeg μ := by
        rw [← monomDeg_add, hp]
      have hnu : monomDeg q.1 + monomDeg q.2 = monomDeg ν := by
        rw [← monomDeg_add, hq]
      have hne : monomDeg p.1 + monomDeg q.1 ≠ d - b := by omega
      simp [hne]

/-- The degree-`0` total-homogeneous component of any `B : LocalPoly 𝕂 r n` is a constant scalar
from `𝕂`. -/
theorem totalHomogComp_zero_eq_scalar {𝕂 : Type*} [CommSemiring 𝕂] {r n : ℕ}
    (B : LocalPoly 𝕂 r n) :
    totalHomogComp 0 B = MvPolynomial.C (MvPolynomial.C ((B.coeff 0).coeff 0)) := by
  ext μ ν
  rw [coeff_coeff_totalHomogComp, MvPolynomial.coeff_C]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte, MvPolynomial.coeff_C, monomDeg_zero, zero_add]
    by_cases hν : ν = 0
    · subst hν; simp [monomDeg_zero]
    · have hpos : monomDeg ν ≠ 0 := by rwa [ne_eq, monomDeg_eq_zero_iff]
      have hne0 : (0 : Fin r →₀ ℕ) ≠ ν := Ne.symm hν
      simp [hpos, hne0]
  · have hpos : monomDeg μ ≠ 0 := by rwa [ne_eq, monomDeg_eq_zero_iff]
    have hne : monomDeg μ + monomDeg ν ≠ 0 := by omega
    have hne0 : (0 : Fin n →₀ ℕ) ≠ μ := Ne.symm hμ
    simp only [hne, hne0, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-! ## Section 3: Graded Artinian Local Ideals and Ideal Extensions -/

/-- The extension of an ideal `I ⊆ 𝕂[z]` to `LocalPoly 𝕂 r n = 𝕂[z][u]`, characterized by
coefficientwise membership `∀ μ, P.coeff μ ∈ I`. -/
def idealExt {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ} (I : Ideal (MvPolynomial (Fin r) 𝕂)) :
    Ideal (LocalPoly 𝕂 r n) where
  carrier := { P | ∀ μ : Fin n →₀ ℕ, P.coeff μ ∈ I }
  add_mem' {a b} ha hb μ := by
    have h : (a + b).coeff μ = a.coeff μ + b.coeff μ := by simp [AddMonoidAlgebra.coeff_add]
    rw [h]
    exact I.add_mem (ha μ) (hb μ)
  zero_mem' μ := by
    simp [I.zero_mem]
  smul_mem' c {x} hx μ := by
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    exact I.sum_mem (fun p _ => I.mul_mem_left (c.coeff p.1) (hx p.2))

/-- Membership in `idealExt I` is equivalent to every `u`-coefficient lying in `I`. -/
@[simp] theorem mem_idealExt_iff {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : LocalPoly 𝕂 r n} :
    P ∈ idealExt I ↔ ∀ μ : Fin n →₀ ℕ, P.coeff μ ∈ I := Iff.rfl

/-- `idealExt I` is the kernel of the coefficientwise quotient homomorphism into `(R ⧸ I)[u]`. -/
theorem mem_idealExt_iff_map_mk_eq_zero {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : LocalPoly 𝕂 r n} :
    P ∈ idealExt I ↔ MvPolynomial.map (Ideal.Quotient.mk I) P = 0 := by
  constructor
  · intro h
    ext μ
    rw [MvPolynomial.coeff_map]
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h μ)]
  · intro h μ
    have hμ := congr_arg (fun q : MvPolynomial (Fin n) (MvPolynomial (Fin r) 𝕂 ⧸ I) => q.coeff μ) h
    rw [MvPolynomial.coeff_map] at hμ
    have h0 : (0 : MvPolynomial (Fin n) (MvPolynomial (Fin r) 𝕂 ⧸ I)).coeff μ = 0 := by simp
    rw [h0, Ideal.Quotient.eq_zero_iff_mem] at hμ
    exact hμ

/-- `idealExt` is monotone with respect to ideal inclusion. -/
theorem idealExt_mono {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I J : Ideal (MvPolynomial (Fin r) 𝕂)} (hIJ : I ≤ J) :
    idealExt (n := n) I ≤ idealExt (n := n) J :=
  fun _ hP μ => hIJ (hP μ)

/-- `idealExt (⊥)` is the zero ideal `⊥`. -/
theorem idealExt_bot {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ} :
    idealExt (n := n) (⊥ : Ideal (MvPolynomial (Fin r) 𝕂)) = ⊥ := by
  ext P
  simp only [mem_idealExt_iff, Ideal.mem_bot]
  constructor
  · intro h; ext μ ν; simp [h μ]
  · intro h μ; simp [h]

/-- A `C Z` constant lies in `idealExt I` iff `Z ∈ I`. -/
theorem C_mem_idealExt_iff {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {Z : MvPolynomial (Fin r) 𝕂} :
    (MvPolynomial.C Z : LocalPoly 𝕂 r n) ∈ idealExt I ↔ Z ∈ I := by
  constructor
  · intro h; simpa using h 0
  · intro h μ
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact h
    · exact I.zero_mem

/-- Extending an ideal by `C Z` inside `LocalPoly` is identical to `idealExt (I ⊔ Ideal.span {Z})`. -/
theorem idealExt_sup_span_singleton {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    (I : Ideal (MvPolynomial (Fin r) 𝕂)) (Z : MvPolynomial (Fin r) 𝕂) :
    idealExt (n := n) (I ⊔ Ideal.span {Z}) = idealExt I ⊔ Ideal.span {MvPolynomial.C Z} := by
  ext P
  constructor
  · intro hP
    have hdecomp : ∀ μ ∈ P.support, ∃ u ∈ I, ∃ v : MvPolynomial (Fin r) 𝕂,
        P.coeff μ = u + Z * v := by
      intro μ _
      have hmem := hP μ
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, hu, w, hw, hsum⟩
      rw [Ideal.mem_span_singleton] at hw
      rcases hw with ⟨v, rfl⟩
      exact ⟨u, hu, v, hsum.symm⟩
    classical
    choose u hu v hv using hdecomp
    let U : LocalPoly 𝕂 r n := ∑ μ ∈ P.support, MvPolynomial.monomial μ (if h : μ ∈ P.support then u μ h else 0)
    let V : LocalPoly 𝕂 r n := ∑ μ ∈ P.support, MvPolynomial.monomial μ (if h : μ ∈ P.support then v μ h else 0)
    have hPUV : P = U + MvPolynomial.C Z * V := by
      refine MvPolynomial.ext _ _ (fun μ => ?_)
      have hU : U.coeff μ = if h : μ ∈ P.support then u μ h else 0 := by
        unfold U
        rw [MvPolynomial.coeff_sum]
        by_cases hmem : μ ∈ P.support
        · rw [Finset.sum_eq_single μ]
          · rw [MvPolynomial.coeff_monomial]; simp [hmem]
          · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · simp only [hmem, ↓reduceDIte]
          refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
          have hne : μ' ≠ μ := fun heq => hmem (heq ▸ hμ')
          rw [MvPolynomial.coeff_monomial]; simp [hne]
      have hV : V.coeff μ = if h : μ ∈ P.support then v μ h else 0 := by
        unfold V
        rw [MvPolynomial.coeff_sum]
        by_cases hmem : μ ∈ P.support
        · rw [Finset.sum_eq_single μ]
          · rw [MvPolynomial.coeff_monomial]; simp [hmem]
          · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · simp only [hmem, ↓reduceDIte]
          refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
          have hne : μ' ≠ μ := fun heq => hmem (heq ▸ hμ')
          rw [MvPolynomial.coeff_monomial]; simp [hne]
      have hadd : (U + MvPolynomial.C Z * V).coeff μ = U.coeff μ + Z * V.coeff μ := by
        simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul]
      rw [hadd, hU, hV]
      by_cases hmem : μ ∈ P.support
      · simp only [hmem, ↓reduceDIte]
        exact hv μ hmem
      · simp only [hmem, ↓reduceDIte, mul_zero, add_zero]
        rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    have hUmem : U ∈ idealExt I := by
      intro μ
      unfold U
      rw [MvPolynomial.coeff_sum]
      refine I.sum_mem (fun μ' hμ' => ?_)
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · exact hu μ' hμ'
      · exact I.zero_mem
    rw [hPUV]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hUmem)
      (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨V, rfl⟩))
  · intro hP
    rw [Submodule.mem_sup] at hP
    rcases hP with ⟨U, hU, W, hW, rfl⟩
    rw [Ideal.mem_span_singleton] at hW
    rcases hW with ⟨V, rfl⟩
    intro μ
    have hadd : (U + MvPolynomial.C Z * V).coeff μ = U.coeff μ + Z * V.coeff μ := by
      simp [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul]
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hU μ))
      (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨V.coeff μ, rfl⟩))

/-- If `I` is closed under homogeneous components, then `idealExt I` is closed under
`totalHomogComp d`. -/
theorem totalHomogComp_mem_idealExt {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)}
    (hI : ∀ f ∈ I, ∀ k, f.homogeneousComponent k ∈ I)
    {P : LocalPoly 𝕂 r n} (hP : P ∈ idealExt I) (d : ℕ) :
    totalHomogComp d P ∈ idealExt I := by
  intro μ
  rw [coeff_totalHomogComp]
  split_ifs
  · exact hI (P.coeff μ) (hP μ) _
  · exact I.zero_mem

/-- A graded Artinian local ideal `I ⊆ 𝕂[z₀, …, zᵣ₋₁]`: homogeneous, contained in the maximal ideal
`⟨z₀, …, zᵣ₋₁⟩`, and containing a power of every coordinate `zⱼ`. -/
structure LocalHomogIdeal (𝕂 : Type*) [Field 𝕂] (r : ℕ) where
  -- The underlying ideal of `MvPolynomial (Fin r) 𝕂`.
  ideal : Ideal (MvPolynomial (Fin r) 𝕂)
  -- Closure under taking homogeneous components in `z`.
  isHomog : ∀ f ∈ ideal, ∀ d, f.homogeneousComponent d ∈ ideal
  -- Properness: every element vanishes at `z = 0` (i.e., `I ⊆ ⟨z₀, …, zᵣ₋₁⟩`).
  proper : ∀ f ∈ ideal, MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) f = 0
  -- Nilpotence of every coordinate `zⱼ` modulo `I`.
  nilpotent : ∀ j : Fin r, ∃ N : ℕ, (MvPolynomial.X j : MvPolynomial (Fin r) 𝕂) ^ N ∈ ideal

namespace LocalHomogIdeal

variable {𝕂 : Type*} [Field 𝕂] {r : ℕ}

/-- Every `LocalHomogIdeal` is proper (`1 ∉ I`). -/
theorem one_not_mem (I : LocalHomogIdeal 𝕂 r) : (1 : MvPolynomial (Fin r) 𝕂) ∉ I.ideal := by
  intro h1
  have := I.proper 1 h1
  simp at this

/-- Every monomial of `z`-degree above the sum of coordinate nilpotence indices lies in `I`. -/
theorem exists_degree_bound (I : LocalHomogIdeal 𝕂 r) :
    ∃ M : ℕ, ∀ ν : Fin r →₀ ℕ, M ≤ monomDeg ν → MvPolynomial.monomial ν (1 : 𝕂) ∈ I.ideal := by
  choose N hN using I.nilpotent
  refine ⟨∑ j : Fin r, N j + 1, fun ν hν => ?_⟩
  have hex : ∃ j : Fin r, N j ≤ ν j := by
    by_contra hall
    push Not at hall
    have hlt : monomDeg ν ≤ ∑ j : Fin r, N j := by
      calc monomDeg ν
          = ∑ j : Fin r, ν j := by
              unfold monomDeg Finsupp.degree
              exact Finsupp.sum_fintype ν (fun _ e => e) (fun _ => rfl)
        _ ≤ ∑ j : Fin r, N j := Finset.sum_le_sum (fun j _ => Nat.le_of_lt (hall j))
    omega
  obtain ⟨j, hj⟩ := hex
  have hmon : MvPolynomial.monomial ν (1 : 𝕂) =
      MvPolynomial.monomial (ν - Finsupp.single j (N j)) (1 : 𝕂) *
        (MvPolynomial.X j : MvPolynomial (Fin r) 𝕂) ^ (N j) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    have hexp : ν = (ν - Finsupp.single j (N j)) + Finsupp.single j (N j) := by
      ext k
      change ν k = (ν k - Finsupp.single j (N j) k) + Finsupp.single j (N j) k
      by_cases hjk : j = k
      · subst hjk; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hjk)]; omega
    rw [← hexp]
  rw [hmon]
  exact I.ideal.mul_mem_left _ (hN j)

/-- Every homogeneous component of degree `≥ M` lies in `I`. -/
theorem exists_homog_vanish_bound (I : LocalHomogIdeal 𝕂 r) :
    ∃ M : ℕ, ∀ (f : MvPolynomial (Fin r) 𝕂) (d : ℕ), M ≤ d → f.homogeneousComponent d ∈ I.ideal := by
  obtain ⟨M, hM⟩ := I.exists_degree_bound
  refine ⟨M, fun f d hd => ?_⟩
  rw [MvPolynomial.homogeneousComponent_apply]
  refine I.ideal.sum_mem (fun ν hν => ?_)
  rw [Finset.mem_filter] at hν
  have hdeg : monomDeg ν = d := hν.2
  have hmul : MvPolynomial.monomial ν (f.coeff ν) =
      MvPolynomial.C (f.coeff ν) * MvPolynomial.monomial ν (1 : 𝕂) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmul]
  exact I.ideal.mul_mem_left _ (hM ν (hdeg ▸ hd))

/-- The zero ideal in `0` auxiliary variables is a `LocalHomogIdeal`. -/
noncomputable def bot (𝕂 : Type*) [Field 𝕂] : LocalHomogIdeal 𝕂 0 where
  ideal := ⊥
  isHomog _ hf _ := by simp only [Ideal.mem_bot] at hf ⊢; subst hf; simp
  proper _ hf := by simp only [Ideal.mem_bot] at hf; subst hf; simp
  nilpotent j := Fin.elim0 j

/-- Adjoining a positive-degree homogeneous polynomial `Z` to a `LocalHomogIdeal` yields a
`LocalHomogIdeal`. -/
noncomputable def adjoinHomog (I : LocalHomogIdeal 𝕂 r) (Z : MvPolynomial (Fin r) 𝕂)
    (b : ℕ) (hb : 0 < b) (hZ : Z.IsHomogeneous b) : LocalHomogIdeal 𝕂 r where
  ideal := I.ideal ⊔ Ideal.span {Z}
  isHomog f hf d := by
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (I.isHomog u hu d)) ?_
    rw [Ideal.mem_span_singleton] at hv
    rcases hv with ⟨g, rfl⟩
    refine Submodule.mem_sup_right ?_
    rw [homogeneousComponent_mul_of_isHomogeneous_left hZ g d]
    split_ifs
    · exact Ideal.mem_span_singleton.mpr ⟨g.homogeneousComponent (d - b), rfl⟩
    · exact Ideal.zero_mem _
  proper f hf := by
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, I.proper u hu, zero_add]
    rw [Ideal.mem_span_singleton] at hv
    rcases hv with ⟨g, rfl⟩
    rw [map_mul, eval_zero_of_isHomogeneous hZ (by omega), zero_mul]
  nilpotent j := by
    obtain ⟨N, hN⟩ := I.nilpotent j
    exact ⟨N, Submodule.mem_sup_left hN⟩

/-- Membership in the colon ideal `I.colon (Ideal.span {Z})` is equivalent to `f * Z ∈ I`. -/
theorem mem_colon_span_singleton {R : Type*} [CommRing R] (I : Ideal R) (Z f : R) :
    f ∈ I.colon (Ideal.span {Z}) ↔ f * Z ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h
    have := h Z (Ideal.subset_span (Set.mem_singleton Z))
    rwa [smul_eq_mul] at this
  · intro h p hp
    change p ∈ Ideal.span {Z} at hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨g, rfl⟩
    rw [smul_eq_mul, ← mul_assoc]
    exact I.mul_mem_right g h

/-- The colon ideal `(I : Z) = { f | f * Z ∈ I }` of a `LocalHomogIdeal` by a homogeneous element
`Z ∉ I` is again a `LocalHomogIdeal`. -/
noncomputable def colonHomog (I : LocalHomogIdeal 𝕂 r) (Z : MvPolynomial (Fin r) 𝕂)
    (b : ℕ) (hZ : Z.IsHomogeneous b) (hZnot : Z ∉ I.ideal) : LocalHomogIdeal 𝕂 r where
  ideal := I.ideal.colon (Ideal.span {Z})
  isHomog f hf d := by
    rw [mem_colon_span_singleton] at hf ⊢
    have hmul : (Z * f).homogeneousComponent (b + d) = Z * f.homogeneousComponent d := by
      rw [homogeneousComponent_mul_of_isHomogeneous_left hZ f (b + d)]
      simp
    rw [mul_comm, ← hmul]
    exact I.isHomog (Z * f) (by rwa [mul_comm]) (b + d)
  proper f hf := by
    rw [mem_colon_span_singleton] at hf
    have h0 : (Z * f).homogeneousComponent b = Z * f.homogeneousComponent 0 := by
      rw [homogeneousComponent_mul_of_isHomogeneous_left hZ f b]
      simp
    have hmem : Z * f.homogeneousComponent 0 ∈ I.ideal := by
      rw [← h0]
      exact I.isHomog (Z * f) (by rwa [mul_comm]) b
    rw [homogeneousComponent_zero_eq_eval_zero, mul_comm] at hmem
    by_contra hne
    have hZmem : Z ∈ I.ideal := by
      have := I.ideal.mul_mem_left
        (MvPolynomial.C (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) f)⁻¹) hmem
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at this
      exact this
    exact hZnot hZmem
  nilpotent j := by
    obtain ⟨N, hN⟩ := I.nilpotent j
    refine ⟨N, ?_⟩
    rw [mem_colon_span_singleton]
    exact I.ideal.mul_mem_right Z hN

/-- Embed `MvPolynomial (Fin r) 𝕂` into `MvPolynomial (Fin (r + 1)) 𝕂'` along a field
homomorphism `φ : 𝕂 →+* 𝕂'` and `Fin.castSucc`. -/
noncomputable def embedZ {𝕂' : Type*} [Field 𝕂'] (φ : 𝕂 →+* 𝕂') :
    MvPolynomial (Fin r) 𝕂 →+* MvPolynomial (Fin (r + 1)) 𝕂' :=
  (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom.comp (MvPolynomial.map φ)

/-- Helper: coefficients of `rename Fin.castSucc g` vanish at any monomial involving `Fin.last r`. -/
theorem coeff_rename_castSucc_of_last_ne_zero {𝕂' : Type*} [CommSemiring 𝕂']
    (g : MvPolynomial (Fin r) 𝕂') {ν : Fin (r + 1) →₀ ℕ} (hlast : ν (Fin.last r) ≠ 0) :
    (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1)) g).coeff ν = 0 := by
  rw [MvPolynomial.as_sum g, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero (fun μ _ => ?_)
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
  have hne : Finsupp.mapDomain (Fin.castSucc : Fin r → Fin (r + 1)) μ ≠ ν := by
    intro heq
    have hl := congr_arg (fun f : Fin (r + 1) →₀ ℕ => f (Fin.last r)) heq
    rw [Finsupp.mapDomain_of_notMem_range] at hl
    · exact hlast hl.symm
    · rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
  simp [hne]

/-- Helper: every monomial `ν` with `ν (Fin.last r) = 0` is in the image of `mapDomain Fin.castSucc`. -/
theorem exists_preimage_castSucc {ν : Fin (r + 1) →₀ ℕ} (hlast : ν (Fin.last r) = 0) :
    ∃ ν' : Fin r →₀ ℕ, Finsupp.mapDomain (Fin.castSucc : Fin r → Fin (r + 1)) ν' = ν ∧
      Finsupp.degree ν' = Finsupp.degree ν := by
  let ν' : Fin r →₀ ℕ := ν.comapDomain Fin.castSucc (Fin.castSucc_injective r).injOn
  have hmap : Finsupp.mapDomain (Fin.castSucc : Fin r → Fin (r + 1)) ν' = ν := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · rw [Finsupp.mapDomain_of_notMem_range]
      · exact hlast.symm
      · rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
    · intro j
      change (Finsupp.mapDomain (Fin.castSucc : Fin r → Fin (r + 1)) ν') j.castSucc = ν j.castSucc
      rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
      by_cases hj : j ∈ ν'.support
      · rw [Finset.sum_eq_single j]
        · simp [ν']
        · intro a _ haj
          have hne : j.castSucc ≠ a.castSucc := fun h => haj (Fin.castSucc_injective r h.symm)
          simp [Finsupp.single_eq_of_ne hne]
        · intro hnot; exact False.elim (hnot hj)
      · have h0 : ν' j = 0 := Finsupp.notMem_support_iff.mp hj
        have hν0 : ν j.castSucc = 0 := by simpa [ν'] using h0
        rw [hν0]
        refine Finset.sum_eq_zero (fun a ha => ?_)
        have haj : a ≠ j := fun h => hj (h ▸ ha)
        have hne : j.castSucc ≠ a.castSucc := fun h => haj (Fin.castSucc_injective r h.symm)
        simp [Finsupp.single_eq_of_ne hne]
  refine ⟨ν', hmap, ?_⟩
  rw [← hmap, Finsupp.degree_mapDomain]

/-- `embedZ φ` commutes with `homogeneousComponent d`. -/
theorem embedZ_homogeneousComponent {𝕂' : Type*} [Field 𝕂'] (φ : 𝕂 →+* 𝕂')
    (f : MvPolynomial (Fin r) 𝕂) (d : ℕ) :
    (embedZ φ f).homogeneousComponent d = embedZ φ (f.homogeneousComponent d) := by
  have h1 : (MvPolynomial.map φ f).homogeneousComponent d =
      MvPolynomial.map φ (f.homogeneousComponent d) := by
    ext ν
    simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
    split_ifs <;> simp
  have h2 : ∀ g : MvPolynomial (Fin r) 𝕂',
      (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1)) g).homogeneousComponent d =
        MvPolynomial.rename Fin.castSucc (g.homogeneousComponent d) := by
    intro g
    ext ν
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hlast : ν (Fin.last r) = 0
    · obtain ⟨ν', hmap, hdeg⟩ := exists_preimage_castSucc hlast
      rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective r),
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective r),
        MvPolynomial.coeff_homogeneousComponent, hdeg, hmap]
    · rw [coeff_rename_castSucc_of_last_ne_zero g hlast,
        coeff_rename_castSucc_of_last_ne_zero _ hlast, ite_self]
  change (MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ f)).homogeneousComponent d =
    MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ (f.homogeneousComponent d))
  rw [h2, h1]

/-- `embedZ φ` preserves homogeneity of any degree `b`. -/
theorem isHomogeneous_embedZ {𝕂' : Type*} [Field 𝕂'] (φ : 𝕂 →+* 𝕂')
    {f : MvPolynomial (Fin r) 𝕂} {b : ℕ} (hf : f.IsHomogeneous b) :
    (embedZ φ f).IsHomogeneous b := by
  intro ν hν
  have hcomp := embedZ_homogeneousComponent φ f b
  rw [homogeneousComponent_of_isHomogeneous hf] at hcomp
  have hc := congr_arg (fun p : MvPolynomial (Fin (r + 1)) 𝕂' => p.coeff ν) hcomp
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  rw [weight_one_eq_monomDeg]
  by_contra hne
  have hne' : Finsupp.degree ν ≠ b := hne
  simp only [hne', ↓reduceIte] at hc
  exact hν hc.symm

/-- Evaluating `embedZ φ f` at `0` equals `φ (eval 0 f)`. -/
theorem eval_zero_embedZ {𝕂' : Type*} [Field 𝕂'] (φ : 𝕂 →+* 𝕂') (f : MvPolynomial (Fin r) 𝕂) :
    MvPolynomial.eval (fun _ : Fin (r + 1) => (0 : 𝕂')) (embedZ φ f) =
      φ (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    change MvPolynomial.eval (fun _ : Fin (r + 1) => (0 : 𝕂'))
        (MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ (MvPolynomial.C c))) = _
    simp
  | add p q ihp ihq => rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p j ihp =>
    have hX : embedZ φ (MvPolynomial.X j) =
        (MvPolynomial.X (Fin.castSucc j) : MvPolynomial (Fin (r + 1)) 𝕂') := by
      change MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ (MvPolynomial.X j)) = _
      simp
    rw [map_mul, hX, map_mul, MvPolynomial.eval_X, mul_zero, map_mul, MvPolynomial.eval_X,
      mul_zero, map_zero]

/-- Extending a `LocalHomogIdeal 𝕂 r` along a field homomorphism `φ : 𝕂 →+* 𝕂'` and adjoining a
nonempty monic cluster `Q̃ = ∏_{h ∈ hs} (z_r + embedZ φ h)` yields a `LocalHomogIdeal 𝕂' (r + 1)`. -/
noncomputable def extendByCluster {𝕂' : Type*} [Field 𝕂'] (I : LocalHomogIdeal 𝕂 r)
    (φ : 𝕂 →+* 𝕂') (hs : List (MvPolynomial (Fin r) 𝕂))
    (hne : hs ≠ []) (hhs : ∀ h ∈ hs, h.IsHomogeneous 1) :
    LocalHomogIdeal 𝕂' (r + 1) where
  ideal :=
    Ideal.map (embedZ φ) I.ideal ⊔
      Ideal.span {(hs.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod}
  isHomog f hf d := by
    let Qtilde : MvPolynomial (Fin (r + 1)) 𝕂' :=
      (hs.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod
    have hQhom : Qtilde.IsHomogeneous hs.length := by
      have hgen : ∀ L : List (MvPolynomial (Fin r) 𝕂), (∀ h ∈ L, h.IsHomogeneous 1) →
          ((L.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod).IsHomogeneous L.length := by
        intro L hL
        induction L with
        | nil => simpa using (MvPolynomial.isHomogeneous_C (Fin (r + 1)) (1 : 𝕂'))
        | cons h tl ih =>
          rw [List.length_cons, List.map_cons, List.prod_cons]
          have hfac : (MvPolynomial.X (Fin.last r) + embedZ φ h).IsHomogeneous 1 :=
            (MvPolynomial.isHomogeneous_X 𝕂' (Fin.last r)).add
              (isHomogeneous_embedZ φ (hL h (List.mem_cons_self ..)))
          have hmul := hfac.mul (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
          exact (Nat.add_comm 1 tl.length) ▸ hmul
      exact hgen hs hhs
    have hIhom : ∀ g ∈ Ideal.map (embedZ φ) I.ideal, ∀ m,
        g.homogeneousComponent m ∈ Ideal.map (embedZ φ) I.ideal := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        intro m
        rcases hx with ⟨y, hy, rfl⟩
        rw [embedZ_homogeneousComponent]
        exact Ideal.mem_map_of_mem (embedZ φ) (I.isHomog y hy m)
      | zero => intro m; simp
      | add x y _ _ hx hy =>
        intro m; rw [map_add]; exact Ideal.add_mem _ (hx m) (hy m)
      | smul a x _ hx =>
        intro m
        rw [smul_eq_mul, homogeneousComponent_mul_expand]
        exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hx k))
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hIhom u hu d)) ?_
    rw [Ideal.mem_span_singleton] at hv
    rcases hv with ⟨g, rfl⟩
    refine Submodule.mem_sup_right ?_
    rw [homogeneousComponent_mul_of_isHomogeneous_left hQhom g d]
    split_ifs
    · exact Ideal.mem_span_singleton.mpr ⟨g.homogeneousComponent (d - hs.length), rfl⟩
    · exact Ideal.zero_mem _
  proper f hf := by
    let Qtilde : MvPolynomial (Fin (r + 1)) 𝕂' :=
      (hs.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod
    have hQhom : Qtilde.IsHomogeneous hs.length := by
      have hgen : ∀ L : List (MvPolynomial (Fin r) 𝕂), (∀ h ∈ L, h.IsHomogeneous 1) →
          ((L.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod).IsHomogeneous L.length := by
        intro L hL
        induction L with
        | nil => simpa using (MvPolynomial.isHomogeneous_C (Fin (r + 1)) (1 : 𝕂'))
        | cons h tl ih =>
          rw [List.length_cons, List.map_cons, List.prod_cons]
          have hfac : (MvPolynomial.X (Fin.last r) + embedZ φ h).IsHomogeneous 1 :=
            (MvPolynomial.isHomogeneous_X 𝕂' (Fin.last r)).add
              (isHomogeneous_embedZ φ (hL h (List.mem_cons_self ..)))
          have hmul := hfac.mul (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
          exact (Nat.add_comm 1 tl.length) ▸ hmul
      exact hgen hs hhs
    have hIprop : ∀ g ∈ Ideal.map (embedZ φ) I.ideal,
        MvPolynomial.eval (fun _ : Fin (r + 1) => (0 : 𝕂')) g = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨y, hy, rfl⟩
        rw [eval_zero_embedZ, I.proper y hy, map_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, hIprop u hu, zero_add]
    rw [Ideal.mem_span_singleton] at hv
    rcases hv with ⟨g, rfl⟩
    have hlen_ne : hs.length ≠ 0 := by
      intro h0; exact hne (List.eq_nil_of_length_eq_zero h0)
    rw [map_mul, eval_zero_of_isHomogeneous hQhom hlen_ne, zero_mul]
  nilpotent j := by
    let Qtilde : MvPolynomial (Fin (r + 1)) 𝕂' :=
      (hs.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod
    refine Fin.lastCases ?_ ?_ j
    · obtain ⟨M, hM⟩ := I.exists_degree_bound
      refine ⟨M * hs.length, ?_⟩
      let J := Ideal.map (embedZ φ) I.ideal
      let q := Ideal.Quotient.mk J
      have hM_embed : ∀ (s : MvPolynomial (Fin (r + 1)) 𝕂'),
          (∀ ν : Fin (r + 1) →₀ ℕ, s.coeff ν ≠ 0 →
            ν (Fin.last r) = 0 ∧ 1 ≤ Finsupp.degree ν) →
          s ^ M ∈ J := by
        intro s hss
        have hpow_supp : ∀ m : ℕ, ∀ ν : Fin (r + 1) →₀ ℕ, (s ^ m).coeff ν ≠ 0 →
            ν (Fin.last r) = 0 ∧ m ≤ Finsupp.degree ν := by
          intro m
          induction m with
          | zero =>
            intro ν hν
            rw [pow_zero, MvPolynomial.coeff_one] at hν
            split_ifs at hν with h0
            · subst h0; simp
            · exact False.elim (hν rfl)
          | succ m ih =>
            intro ν hν
            rw [pow_succ, MvPolynomial.coeff_mul] at hν
            obtain ⟨⟨ν₁, ν₂⟩, hadd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
            rw [Finset.mem_antidiagonal] at hadd
            have h1 := ih ν₁ (left_ne_zero_of_mul hterm)
            have h2 := hss ν₂ (right_ne_zero_of_mul hterm)
            constructor
            · rw [← hadd, Finsupp.add_apply, h1.1, h2.1, add_zero]
            · have hd : Finsupp.degree ν₁ + Finsupp.degree ν₂ = Finsupp.degree ν := by
                have := monomDeg_add ν₁ ν₂; unfold monomDeg at this; rw [← this, hadd]
              omega
        rw [MvPolynomial.as_sum (s ^ M)]
        refine J.sum_mem (fun ν hν => ?_)
        have hinfo := hpow_supp M ν (MvPolynomial.mem_support_iff.mp hν)
        obtain ⟨ν', hmap, hdeg⟩ := exists_preimage_castSucc hinfo.1
        have hmemI : MvPolynomial.monomial ν' (1 : 𝕂) ∈ I.ideal := hM ν' (by unfold monomDeg; omega)
        have hembed : embedZ φ (MvPolynomial.monomial ν' (1 : 𝕂)) =
            MvPolynomial.monomial ν (1 : 𝕂') := by
          change MvPolynomial.rename Fin.castSucc
              (MvPolynomial.map φ (MvPolynomial.monomial ν' (1 : 𝕂))) = _
          rw [MvPolynomial.map_monomial, map_one, MvPolynomial.rename_monomial, hmap]
        have hmul : MvPolynomial.monomial ν ((s ^ M).coeff ν) =
            MvPolynomial.C ((s ^ M).coeff ν) * MvPolynomial.monomial ν (1 : 𝕂') := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hmul, ← hembed]
        exact J.mul_mem_left _ (Ideal.mem_map_of_mem (embedZ φ) hmemI)
      have hfac : ∀ h ∈ hs, ∃ u : MvPolynomial (Fin (r + 1)) 𝕂',
          q ((MvPolynomial.X (Fin.last r)) ^ M) =
            q (u * (MvPolynomial.X (Fin.last r) + embedZ φ h)) := by
        intro h hh
        have hgm : (embedZ φ h) ^ M ∈ J := by
          apply hM_embed (embedZ φ h)
          intro ν hν
          have h1 := isHomogeneous_embedZ φ (hhs h hh) hν
          rw [weight_one_eq_monomDeg] at h1
          constructor
          · by_contra hne0
            exact hν (coeff_rename_castSucc_of_last_ne_zero (MvPolynomial.map φ h) hne0)
          · unfold monomDeg at h1; omega
        have hident : ∀ (a b : MvPolynomial (Fin (r + 1)) 𝕂'),
            a ^ M - (-b) ^ M =
              (∑ i ∈ Finset.range M, a ^ i * (-b) ^ (M - 1 - i)) * (a + b) := by
          intro a b
          have := (Commute.all a (-b)).mul_geom_sum₂ M
          rw [sub_neg_eq_add, mul_comm] at this
          exact this.symm
        refine ⟨∑ i ∈ Finset.range M,
          (MvPolynomial.X (Fin.last r)) ^ i * (-(embedZ φ h)) ^ (M - 1 - i), ?_⟩
        have hdiff := hident (MvPolynomial.X (Fin.last r)) (embedZ φ h)
        have hnegm : (-(embedZ φ h)) ^ M ∈ J := by
          rw [neg_pow]
          exact J.mul_mem_left _ hgm
        have hq0 : q ((-(embedZ φ h)) ^ M) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hnegm
        have hqdiff := congr_arg q hdiff
        rw [map_sub, hq0, sub_zero] at hqdiff
        exact hqdiff
      have hprod_div : ∀ L : List (MvPolynomial (Fin r) 𝕂),
          (∀ h ∈ L, ∃ u : MvPolynomial (Fin (r + 1)) 𝕂',
            q ((MvPolynomial.X (Fin.last r)) ^ M) =
              q (u * (MvPolynomial.X (Fin.last r) + embedZ φ h))) →
          ∃ U : MvPolynomial (Fin (r + 1)) 𝕂',
            q ((MvPolynomial.X (Fin.last r)) ^ (M * L.length)) =
              q (U * (L.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod) := by
        intro L hL
        induction L with
        | nil => exact ⟨1, by simp⟩
        | cons h tl ih =>
          obtain ⟨u, hu⟩ := hL h (List.mem_cons_self ..)
          obtain ⟨U, hU⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          refine ⟨u * U, ?_⟩
          rw [List.length_cons, Nat.mul_succ, pow_add, map_mul, mul_comm (q _)]
          rw [hu, hU, List.map_cons, List.prod_cons]
          simp only [← map_mul]
          congr 1
          ring
      obtain ⟨U, hU⟩ := hprod_div hs hfac
      have hdiff_mem :
          (MvPolynomial.X (Fin.last r)) ^ (M * hs.length) - U * Qtilde ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact hU
      have hsum :
          (MvPolynomial.X (Fin.last r)) ^ (M * hs.length) =
            ((MvPolynomial.X (Fin.last r)) ^ (M * hs.length) - U * Qtilde) + U * Qtilde := by ring
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff_mem)
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨U, mul_comm U Qtilde⟩))
    · intro j'
      obtain ⟨N, hN⟩ := I.nilpotent j'
      refine ⟨N, Submodule.mem_sup_left ?_⟩
      have hpow : embedZ φ ((MvPolynomial.X j' : MvPolynomial (Fin r) 𝕂) ^ N) =
          (MvPolynomial.X (Fin.castSucc j') : MvPolynomial (Fin (r + 1)) 𝕂') ^ N := by
        change MvPolynomial.rename Fin.castSucc
            (MvPolynomial.map φ ((MvPolynomial.X j' : MvPolynomial (Fin r) 𝕂) ^ N)) = _
        simp [map_pow]
      rw [← hpow]
      exact Ideal.mem_map_of_mem (embedZ φ) hN

/-- The underlying ideal of `extendByCluster` is explicitly
`Ideal.map (embedZ φ) I.ideal ⊔ Ideal.span {∏ (X (Fin.last r) + embedZ φ h)}`. -/
theorem extendByCluster_ideal {𝕂' : Type*} [Field 𝕂'] (I : LocalHomogIdeal 𝕂 r)
    (φ : 𝕂 →+* 𝕂') (hs : List (MvPolynomial (Fin r) 𝕂))
    (hne : hs ≠ []) (hhs : ∀ h ∈ hs, h.IsHomogeneous 1) :
    (I.extendByCluster φ hs hne hhs).ideal =
      Ideal.map (embedZ φ) I.ideal ⊔
        Ideal.span {(hs.map (fun h => MvPolynomial.X (Fin.last r) + embedZ φ h)).prod} := rfl

end LocalHomogIdeal

/-! ## Section 4: Field-Extension Faithfulness, Monic Colon Transfer, and Local Cluster-CRT -/

/-- Any field homomorphism `φ : 𝕂 →+* 𝕂'` admits an additive retraction `ρ : 𝕂' →+ 𝕂` that is
left-`𝕂`-linear (`ρ (φ c * x) = c * ρ x`) and satisfies `ρ 1 = 1`. -/
theorem exists_field_ext_retraction {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (φ : 𝕂 →+* 𝕂') :
    ∃ ρ : 𝕂' →+ 𝕂, ρ 1 = 1 ∧ (∀ (c : 𝕂) (x : 𝕂'), ρ (φ c * x) = c * ρ x) := by
  let _ : Algebra 𝕂 𝕂' := φ.toAlgebra
  let S : Submodule 𝕂 𝕂' := Submodule.span 𝕂 {(1 : 𝕂')}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hproj : ∀ x : 𝕂', ∃ c : 𝕂, ∃ t ∈ T, x = φ c + t := by
    intro x
    have hmem : x ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨s, hs, t, ht, rfl⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨c, rfl⟩
    refine ⟨c, t, ht, ?_⟩
    change c • (1 : 𝕂') + t = φ c + t
    rw [Algebra.smul_def, mul_one]
    rfl
  have huniq : ∀ {c₁ c₂ : 𝕂} {t₁ t₂ : 𝕂'}, t₁ ∈ T → t₂ ∈ T → φ c₁ + t₁ = φ c₂ + t₂ → c₁ = c₂ := by
    intro c₁ c₂ t₁ t₂ ht₁ ht₂ heq
    have hsub : φ (c₁ - c₂) = t₂ - t₁ := by
      rw [map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [heq, add_comm])
    have hmemS : φ (c₁ - c₂) ∈ S := by
      show φ (c₁ - c₂) ∈ Submodule.span 𝕂 {(1 : 𝕂')}
      rw [Submodule.mem_span_singleton]
      refine ⟨c₁ - c₂, ?_⟩
      change (c₁ - c₂) • (1 : 𝕂') = φ (c₁ - c₂)
      rw [Algebra.smul_def, mul_one]; rfl
    have hmemT : φ (c₁ - c₂) ∈ T := by
      rw [hsub]; exact T.sub_mem ht₂ ht₁
    have hdiff : φ (c₁ - c₂) ∈ S ⊓ T := ⟨hmemS, hmemT⟩
    rw [hST.inf_eq_bot, Submodule.mem_bot] at hdiff
    have h0 : c₁ - c₂ = 0 := φ.injective (by rw [hdiff, map_zero])
    exact sub_eq_zero.mp h0
  choose ρ t_of ht_mem hdecomp using hproj
  have hρ0 : ρ 0 = 0 := huniq (ht_mem 0) T.zero_mem (by rw [← hdecomp 0, map_zero, add_zero])
  have hρ1 : ρ 1 = 1 := huniq (ht_mem 1) T.zero_mem (by rw [← hdecomp 1, map_one, add_zero])
  have hρadd : ∀ x y, ρ (x + y) = ρ x + ρ y := by
    intro x y
    refine huniq (ht_mem (x + y)) (T.add_mem (ht_mem x) (ht_mem y)) ?_
    rw [← hdecomp (x + y), map_add]
    calc x + y = (φ (ρ x) + t_of x) + (φ (ρ y) + t_of y) := by rw [← hdecomp x, ← hdecomp y]
      _ = (φ (ρ x) + φ (ρ y)) + (t_of x + t_of y) := by ring
  have hρmul : ∀ (c : 𝕂) (x : 𝕂'), ρ (φ c * x) = c * ρ x := by
    intro c x
    have hct : φ c * t_of x ∈ T := by
      change c • t_of x ∈ T
      exact T.smul_mem c (ht_mem x)
    refine huniq (ht_mem (φ c * x)) hct ?_
    rw [← hdecomp (φ c * x), map_mul]
    calc φ c * x = φ c * (φ (ρ x) + t_of x) := by rw [← hdecomp x]
      _ = φ c * φ (ρ x) + φ c * t_of x := by ring
  exact ⟨⟨⟨ρ, hρ0⟩, hρadd⟩, hρ1, hρmul⟩

/-- Coefficientwise additive retraction of `MvPolynomial σ 𝕂'` along an additive map `ρ : 𝕂' →+ 𝕂`. -/
noncomputable def polyRetract {𝕂 𝕂' σ : Type*} [CommSemiring 𝕂] [CommSemiring 𝕂']
    (ρ : 𝕂' →+ 𝕂) : MvPolynomial σ 𝕂' →+ MvPolynomial σ 𝕂 where
  toFun Q := ∑ μ ∈ Q.support, MvPolynomial.monomial μ (ρ (Q.coeff μ))
  map_zero' := by simp
  map_add' Q₁ Q₂ := by
    classical
    ext μ
    have hcoeff : ∀ Q : MvPolynomial σ 𝕂',
        (∑ m ∈ Q.support, MvPolynomial.monomial m (ρ (Q.coeff m))).coeff μ = ρ (Q.coeff μ) := by
      intro Q
      rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ Q.support
      · rw [Finset.sum_eq_single μ]
        · rw [MvPolynomial.coeff_monomial]; simp
        · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
        · intro hnot; exact False.elim (hnot hμ)
      · have h0 : Q.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
        rw [h0, map_zero]
        refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
        have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
        rw [MvPolynomial.coeff_monomial]; simp [hne]
    rw [hcoeff (Q₁ + Q₂), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, ← hcoeff Q₁,
      ← hcoeff Q₂, ← Finsupp.add_apply, ← AddMonoidAlgebra.coeff_add]

/-- Coefficient formula for `polyRetract ρ`. -/
theorem coeff_polyRetract {𝕂 𝕂' σ : Type*} [CommSemiring 𝕂] [CommSemiring 𝕂']
    (ρ : 𝕂' →+ 𝕂) (Q : MvPolynomial σ 𝕂') (μ : σ →₀ ℕ) :
    (polyRetract ρ Q).coeff μ = ρ (Q.coeff μ) := by
  classical
  change (∑ m ∈ Q.support, MvPolynomial.monomial m (ρ (Q.coeff m))).coeff μ = ρ (Q.coeff μ)
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ Q.support
  · rw [Finset.sum_eq_single μ]
    · rw [MvPolynomial.coeff_monomial]; simp
    · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
    · intro hnot; exact False.elim (hnot hμ)
  · have h0 : Q.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
    rw [h0, map_zero]
    refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
    have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
    rw [MvPolynomial.coeff_monomial]; simp [hne]

/-- Scalar extension of multivariate polynomials along any field homomorphism `φ : 𝕂 →+* 𝕂'`
faithfully reflects membership in any ideal `J ⊆ 𝕂[X]`. -/
theorem field_ext_ideal_faithful {𝕂 𝕂' σ : Type*} [Field 𝕂] [Field 𝕂'] (φ : 𝕂 →+* 𝕂')
    (J : Ideal (MvPolynomial σ 𝕂)) (P : MvPolynomial σ 𝕂)
    (hmem : MvPolynomial.map φ P ∈ Ideal.map (MvPolynomial.map φ) J) :
    P ∈ J := by
  classical
  obtain ⟨ρ, hρ1, hρmul⟩ := exists_field_ext_retraction φ
  let retr := polyRetract (σ := σ) ρ
  have hretr_map : ∀ R : MvPolynomial σ 𝕂, retr (MvPolynomial.map φ R) = R := by
    intro R; ext μ
    rw [coeff_polyRetract, MvPolynomial.coeff_map]
    have := hρmul (R.coeff μ) 1
    rw [mul_one, hρ1, mul_one] at this
    exact this
  have hretr_mul_map : ∀ (A : MvPolynomial σ 𝕂') (B : MvPolynomial σ 𝕂),
      retr (A * MvPolynomial.map φ B) = retr A * B := by
    intro A B; ext μ
    rw [coeff_polyRetract, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [MvPolynomial.coeff_map, mul_comm (A.coeff p.1), hρmul, mul_comm (B.coeff p.2),
      coeff_polyRetract]
  have hstep : ∀ Q ∈ Ideal.map (MvPolynomial.map φ) J, retr Q ∈ J := by
    intro Q hQ
    rw [Ideal.map, Submodule.mem_span_set] at hQ
    rcases hQ with ⟨c, hc, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine J.sum_mem (fun x hx => ?_)
    have hxmem : x ∈ (MvPolynomial.map φ) '' (J : Set (MvPolynomial σ 𝕂)) := hc hx
    rcases hxmem with ⟨y, hy, rfl⟩
    rw [smul_eq_mul, hretr_mul_map]
    exact J.mul_mem_left _ hy
  rw [← hretr_map P]
  exact hstep _ hmem

/-- Retracting a mapped polynomial along a left-inverse additive map recovers the original. -/
private theorem polyRetract_map {R R' σ : Type*} [CommSemiring R] [CommSemiring R']
    (f : R →+* R') (ρ : R' →+ R) (hleft : ∀ c : R, ρ (f c) = c) (P : MvPolynomial σ R) :
    polyRetract ρ (MvPolynomial.map f P) = P := by
  refine MvPolynomial.ext _ _ (fun μ => ?_)
  rw [coeff_polyRetract, MvPolynomial.coeff_map, hleft]

/-- Retracting a product `A * map f B` along an `R`-linear additive retraction pulls out `B`. -/
private theorem polyRetract_mul_map {R R' σ : Type*} [CommSemiring R] [CommSemiring R']
    (f : R →+* R') (ρ : R' →+ R) (hmul : ∀ (a : R') (b : R), ρ (a * f b) = ρ a * b)
    (A : MvPolynomial σ R') (B : MvPolynomial σ R) :
    polyRetract ρ (A * MvPolynomial.map f B) = polyRetract ρ A * B := by
  classical
  refine MvPolynomial.ext _ _ (fun μ => ?_)
  rw [coeff_polyRetract, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [MvPolynomial.coeff_map, hmul, coeff_polyRetract]

/-- Scalar extension of `LocalPoly 𝕂 r n` along `φ : 𝕂 →+* 𝕂'`. -/
noncomputable def mapLocalPoly {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') : LocalPoly 𝕂 r n →+* LocalPoly 𝕂' r n :=
  MvPolynomial.map (MvPolynomial.map φ)

/-- Abstract retraction-faithfulness for `MvPolynomial σ R` over opaque commutative rings `R, R'`. -/
private theorem mvPoly_sup_span_retract_faithful {R R' σ : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (retrZ : R' →+ R)
    (hleft : ∀ c : R, retrZ (f c) = c)
    (hrmul : ∀ (a : R') (b : R), retrZ (a * f b) = retrZ a * b)
    (I : Ideal R) (I' : Ideal R') (hI : ∀ x ∈ I', retrZ x ∈ I)
    (Q P : MvPolynomial σ R)
    (hmem : MvPolynomial.map f P ∈
      { F : MvPolynomial σ R' | ∀ μ, F.coeff μ ∈ I' } ∧ True ∨
      ∃ U : MvPolynomial σ R', (∀ μ, U.coeff μ ∈ I') ∧
        ∃ B : MvPolynomial σ R', U + MvPolynomial.map f Q * B = MvPolynomial.map f P) :
    ∃ U₀ : MvPolynomial σ R, (∀ μ, U₀.coeff μ ∈ I) ∧
      ∃ B₀ : MvPolynomial σ R, U₀ + Q * B₀ = P := by
  let retrL : MvPolynomial σ R' →+ MvPolynomial σ R := polyRetract retrZ
  have hL_left : ∀ F : MvPolynomial σ R, retrL (MvPolynomial.map f F) = F :=
    polyRetract_map f retrZ hleft
  have hL_rmul : ∀ (A : MvPolynomial σ R') (B : MvPolynomial σ R),
      retrL (A * MvPolynomial.map f B) = retrL A * B :=
    polyRetract_mul_map f retrZ hrmul
  rcases hmem with ⟨hP, _⟩ | ⟨U, hU, B, hsum⟩
  · refine ⟨P, fun μ => ?_, 0, by simp⟩
    have := hI ((MvPolynomial.map f P).coeff μ) (hP μ)
    rwa [MvPolynomial.coeff_map, hleft] at this
  · refine ⟨retrL U, fun μ => ?_, retrL B, ?_⟩
    · rw [coeff_polyRetract]
      exact hI (U.coeff μ) (hU μ)
    · have h1 := congr_arg retrL hsum
      rw [hL_left, map_add, mul_comm (MvPolynomial.map f Q), hL_rmul, mul_comm] at h1
      exact h1

/-- Scalar extension of `LocalPoly 𝕂 r n` along any field homomorphism `φ : 𝕂 →+* 𝕂'` faithfully
reflects membership in `idealExt I ⊔ Ideal.span {Q}`. -/
theorem field_ext_local_ideal_faithful {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (I : Ideal (MvPolynomial (Fin r) 𝕂)) (Q P : LocalPoly 𝕂 r n)
    (hmem : mapLocalPoly φ P ∈
      idealExt (Ideal.map (MvPolynomial.map φ) I) ⊔ Ideal.span {mapLocalPoly φ Q}) :
    P ∈ idealExt I ⊔ Ideal.span {Q} := by
  obtain ⟨ρ, hρ1, hρmul⟩ := exists_field_ext_retraction φ
  have hρ_left : ∀ c : 𝕂, ρ (φ c) = c := fun c => by
    have := hρmul c 1; simpa [hρ1] using this
  have hρ_rmul : ∀ (a : 𝕂') (b : 𝕂), ρ (a * φ b) = ρ a * b := fun a b => by
    rw [mul_comm, hρmul, mul_comm]
  let retrZ : MvPolynomial (Fin r) 𝕂' →+ MvPolynomial (Fin r) 𝕂 := polyRetract ρ
  have hZ_left : ∀ f : MvPolynomial (Fin r) 𝕂, retrZ (MvPolynomial.map φ f) = f :=
    polyRetract_map φ ρ hρ_left
  have hZ_rmul : ∀ (a : MvPolynomial (Fin r) 𝕂') (b : MvPolynomial (Fin r) 𝕂),
      retrZ (a * MvPolynomial.map φ b) = retrZ a * b :=
    polyRetract_mul_map φ ρ hρ_rmul
  have hZ_memI : ∀ f ∈ Ideal.map (MvPolynomial.map φ) I, retrZ f ∈ I := by
    intro f hf
    rw [Ideal.map, Submodule.mem_span_set] at hf
    rcases hf with ⟨c, hc, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine I.sum_mem (fun x hx => ?_)
    rcases hc hx with ⟨y, hy, rfl⟩
    rw [smul_eq_mul, hZ_rmul]
    exact I.mul_mem_left _ hy
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨U, hU, W, hW, hsum⟩
  rw [Ideal.mem_span_singleton] at hW
  rcases hW with ⟨B, rfl⟩
  obtain ⟨U₀, hU₀, B₀, hsum₀⟩ := mvPoly_sup_span_retract_faithful
    (MvPolynomial.map φ) retrZ hZ_left hZ_rmul I (Ideal.map (MvPolynomial.map φ) I) hZ_memI Q P
    (Or.inr ⟨U, hU, B, hsum⟩)
  rw [← hsum₀]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hU₀)
    (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨B₀, rfl⟩))

/-- Equal-degree total-homogeneous divisibility modulo a homogeneous ideal reduces to scalar
proportionality: if `P` and `Q` are total-homogeneous of the same degree `d`, `I` is homogeneous,
and `P ∈ idealExt I ⊔ Ideal.span {Q}`, then `∃ λ : 𝕂, P - C (C λ) * Q ∈ idealExt I`. -/
theorem homog_eq_deg_mem_ideal_imp_scalar {𝕂 : Type*} [Field 𝕂] {r n d : ℕ}
    (I : LocalHomogIdeal 𝕂 r) {P Q : LocalPoly 𝕂 r n}
    (hP : IsTotalHomog d P) (hQ : IsTotalHomog d Q)
    (hmem : P ∈ idealExt I.ideal ⊔ Ideal.span {Q}) :
    ∃ c : 𝕂, P - MvPolynomial.C (MvPolynomial.C c) * Q ∈ idealExt I.ideal := by
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨U, hU, W, hW, hsum⟩
  rw [Ideal.mem_span_singleton] at hW
  rcases hW with ⟨B, rfl⟩
  have hcomp := congr_arg (totalHomogComp d) hsum
  rw [totalHomogComp_add, totalHomogComp_of_isTotalHomog hP, mul_comm Q B,
    totalHomogComp_mul_of_isTotalHomog le_rfl B Q hQ, Nat.sub_self,
    totalHomogComp_zero_eq_scalar] at hcomp
  refine ⟨(B.coeff 0).coeff 0, ?_⟩
  have hdiff : P - MvPolynomial.C (MvPolynomial.C ((B.coeff 0).coeff 0)) * Q =
      totalHomogComp d U := by
    rw [← hcomp]; ring
  rw [hdiff]
  exact totalHomogComp_mem_idealExt I.isHomog hU d

/-- Extracting a total-homogeneous quotient of degree `d - b` when `P` (total-homogeneous of degree
`d`) lies in `idealExt (I ⊔ Ideal.span {Z})` for `Z` homogeneous of degree `b ≤ d`. -/
theorem exists_homog_quotient_of_mem_adjoin {𝕂 : Type*} [Field 𝕂] {r n d b : ℕ}
    (I : LocalHomogIdeal 𝕂 r) {Z : MvPolynomial (Fin r) 𝕂} (hZ : Z.IsHomogeneous b) (hbd : b ≤ d)
    {P : LocalPoly 𝕂 r n} (hP : IsTotalHomog d P)
    (hmem : P ∈ idealExt (n := n) (I.ideal ⊔ Ideal.span {Z})) :
    ∃ C' : LocalPoly 𝕂 r n, IsTotalHomog (d - b) C' ∧ P - MvPolynomial.C Z * C' ∈ idealExt I.ideal := by
  rw [idealExt_sup_span_singleton, Submodule.mem_sup] at hmem
  rcases hmem with ⟨U, hU, W, hW, hsum⟩
  rw [Ideal.mem_span_singleton] at hW
  rcases hW with ⟨F, rfl⟩
  have hcomp := congr_arg (totalHomogComp d) hsum
  have hZtot : IsTotalHomog b (MvPolynomial.C Z : LocalPoly 𝕂 r n) :=
    isTotalHomog_C_of_isHomogeneous hZ
  rw [totalHomogComp_add, totalHomogComp_of_isTotalHomog hP, mul_comm (MvPolynomial.C Z) F,
    totalHomogComp_mul_of_isTotalHomog hbd F (MvPolynomial.C Z) hZtot] at hcomp
  refine ⟨totalHomogComp (d - b) F, isTotalHomog_totalHomogComp (d - b) F, ?_⟩
  have hdiff : P - MvPolynomial.C Z * totalHomogComp (d - b) F = totalHomogComp d U := by
    rw [← hcomp]; ring
  rw [hdiff]
  exact totalHomogComp_mem_idealExt I.isHomog hU d

/-- A linear-form cluster polynomial `∏_{h ∈ hs} (C h + map C m.toPoly)` in `LocalPoly 𝕂 r n`. -/
noncomputable def clusterPoly {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (m : LinForm 𝕂 n) (hs : List (MvPolynomial (Fin r) 𝕂)) : LocalPoly 𝕂 r n :=
  (hs.map (fun h => MvPolynomial.C h + MvPolynomial.map MvPolynomial.C m.toPoly)).prod

/-- Setting `z = 0` in `clusterPoly m hs` yields `m.toPoly ^ hs.length` when every `h ∈ hs`
vanishes at `z = 0`. -/
theorem evalZZero_clusterPoly {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (m : LinForm 𝕂 n) (hs : List (MvPolynomial (Fin r) 𝕂))
    (hhs : ∀ h ∈ hs, MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) h = 0) :
    evalZZero (clusterPoly m hs) = m.toPoly ^ hs.length := by
  induction hs with
  | nil => simp [clusterPoly]
  | cons h tl ih =>
    unfold clusterPoly
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ']
    have hh0 : evalZZero (MvPolynomial.C h + MvPolynomial.map MvPolynomial.C m.toPoly) = m.toPoly := by
      unfold evalZZero
      rw [map_add, MvPolynomial.map_C, hhs h (List.mem_cons_self ..), map_zero, zero_add,
        MvPolynomial.map_map]
      have hid : (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂))).comp MvPolynomial.C = RingHom.id 𝕂 := by
        ext c; simp
      rw [hid, MvPolynomial.map_id]
    rw [hh0]
    congr 1
    exact ih (fun x hx => hhs x (List.mem_cons_of_mem _ hx))

/-- `clusterPoly m hs` is total-homogeneous of degree `hs.length` when every `h ∈ hs` is
homogeneous of degree `1`. -/
theorem isTotalHomog_clusterPoly {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (m : LinForm 𝕂 n) (hs : List (MvPolynomial (Fin r) 𝕂))
    (hhs : ∀ h ∈ hs, h.IsHomogeneous 1) :
    IsTotalHomog hs.length (clusterPoly m hs) := by
  have hm : IsTotalHomog 1 (MvPolynomial.map MvPolynomial.C m.toPoly : LocalPoly 𝕂 r n) := by
    unfold LinForm.toPoly
    rw [map_sum]
    refine isTotalHomog_sum Finset.univ _ (fun i _ => ?_)
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    exact isTotalHomog_C_C_mul_X (m.coeffs i) i
  induction hs with
  | nil =>
    simpa [clusterPoly] using
      (isTotalHomog_C_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin r) (1 : 𝕂)) :
        IsTotalHomog 0 (1 : LocalPoly 𝕂 r n))
  | cons h tl ih =>
    unfold clusterPoly
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    have hfac : IsTotalHomog 1 (MvPolynomial.C h + MvPolynomial.map MvPolynomial.C m.toPoly) :=
      isTotalHomog_add (isTotalHomog_C_of_isHomogeneous (hhs h (List.mem_cons_self ..))) hm
    exact isTotalHomog_mul hfac (ih (fun x hx => hhs x (List.mem_cons_of_mem _ hx)))

-- Helper: invertible linear change of variables on `MvPolynomial (Fin (n' + 1)) S` over a
-- commutative ring `S` with scalar map `s : 𝕂 →+* S`, sending a linear form with nonzero `0`-th
-- coefficient `c₀` to `X 0`.
private noncomputable def linElimEquiv {𝕂 S : Type*} [Field 𝕂] [CommRing S] {n' : ℕ}
    (s : 𝕂 →+* S) (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0) :
    MvPolynomial (Fin (n' + 1)) S ≃ₐ[S] MvPolynomial (Fin (n' + 1)) S := by
  let c₀ : 𝕂 := m'.coeffs 0
  let fwdVal : Fin (n' + 1) → MvPolynomial (Fin (n' + 1)) S := fun i =>
    if i = 0 then
      MvPolynomial.C (s c₀⁻¹) *
        (MvPolynomial.X 0 - ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ)
    else MvPolynomial.X i
  let invVal : Fin (n' + 1) → MvPolynomial (Fin (n' + 1)) S := fun i =>
    if i = 0 then
      MvPolynomial.C (s c₀) * MvPolynomial.X 0 +
        ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ
    else MvPolynomial.X i
  let fwd := MvPolynomial.aeval (R := S) fwdVal
  let inv := MvPolynomial.aeval (R := S) invVal
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · ext i
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, inv,
      MvPolynomial.aeval_X]
    by_cases hi : i = 0
    · subst hi
      simp only [invVal, ↓reduceIte, map_add, map_mul, map_sum, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
      have hsum_eq :
          (∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * fwdVal j.succ) =
          ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [fwdVal, Fin.succ_ne_zero]
      rw [hsum_eq]
      simp only [fwdVal, ↓reduceIte]
      rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc₀, map_one, map_one, one_mul,
        sub_add_cancel]
    · simp [invVal, fwdVal, hi]
  · ext i
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, inv,
      MvPolynomial.aeval_X]
    by_cases hi : i = 0
    · subst hi
      simp only [fwdVal, ↓reduceIte, map_mul, map_sub, map_sum, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
      have hsum_eq :
          (∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * invVal j.succ) =
          ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [invVal, Fin.succ_ne_zero]
      rw [hsum_eq]
      simp only [invVal, ↓reduceIte]
      have hcancel :
          MvPolynomial.C (s c₀) * MvPolynomial.X 0 +
            (∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ) -
            ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ =
          MvPolynomial.C (s c₀) * MvPolynomial.X 0 := add_sub_cancel_right _ _
      rw [hcancel, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc₀, map_one, map_one,
        one_mul]
    · simp [fwdVal, invVal, hi]

/-- Action of `linElimEquiv` on constants `C a`. -/
private theorem linElimEquiv_C {𝕂 S : Type*} [Field 𝕂] [CommRing S] {n' : ℕ}
    (s : 𝕂 →+* S) (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0) (a : S) :
    linElimEquiv s m' hc₀ (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [linElimEquiv]

/-- Action of `linElimEquiv` on `X 0`. -/
private theorem linElimEquiv_X_zero {𝕂 S : Type*} [Field 𝕂] [CommRing S] {n' : ℕ}
    (s : 𝕂 →+* S) (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0) :
    linElimEquiv s m' hc₀ (MvPolynomial.X 0) =
      MvPolynomial.C (s (m'.coeffs 0)⁻¹) *
        (MvPolynomial.X 0 -
          ∑ j : Fin n', MvPolynomial.C (s (m'.coeffs j.succ)) * MvPolynomial.X j.succ) := by
  simp [linElimEquiv]

/-- Action of `linElimEquiv` on `X j.succ`. -/
private theorem linElimEquiv_X_succ {𝕂 S : Type*} [Field 𝕂] [CommRing S] {n' : ℕ}
    (s : 𝕂 →+* S) (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0) (j : Fin n') :
    linElimEquiv s m' hc₀ (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
  simp [linElimEquiv, Fin.succ_ne_zero]

/-- `linElimEquiv` sends `map s m'.toPoly` to `X 0`. -/
private theorem linElimEquiv_map_toPoly {𝕂 S : Type*} [Field 𝕂] [CommRing S] {n' : ℕ}
    (s : 𝕂 →+* S) (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0) :
    linElimEquiv s m' hc₀ (MvPolynomial.map s m'.toPoly) = MvPolynomial.X 0 := by
  unfold LinForm.toPoly
  rw [map_sum, map_sum, Fin.sum_univ_succ]
  simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, linElimEquiv_C,
    linElimEquiv_X_zero, linElimEquiv_X_succ]
  rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc₀, map_one, map_one, one_mul,
    sub_add_cancel]

/-- Naturality of `linElimEquiv` with respect to ring homomorphisms `π : S →+* S'`. -/
private theorem map_linElimEquiv {𝕂 S S' : Type*} [Field 𝕂] [CommRing S] [CommRing S'] {n' : ℕ}
    (s : 𝕂 →+* S) (π : S →+* S') (m' : LinForm 𝕂 (n' + 1)) (hc₀ : m'.coeffs 0 ≠ 0)
    (p : MvPolynomial (Fin (n' + 1)) S) :
    MvPolynomial.map π (linElimEquiv s m' hc₀ p) =
      linElimEquiv (π.comp s) m' hc₀ (MvPolynomial.map π p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [linElimEquiv_C, MvPolynomial.map_C, linElimEquiv_C]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    congr 1
    rw [MvPolynomial.map_X]
    refine Fin.cases ?_ ?_ i
    · rw [linElimEquiv_X_zero, linElimEquiv_X_zero]
      simp [map_mul, map_sub, map_sum]
    · intro j
      rw [linElimEquiv_X_succ, linElimEquiv_X_succ, MvPolynomial.map_X]

/-- Naturality of `MvPolynomial.finSuccEquiv` with respect to `π : S →+* S'`. -/
private theorem map_finSuccEquiv {S S' : Type*} [CommRing S] [CommRing S'] {n' : ℕ}
    (π : S →+* S') (p : MvPolynomial (Fin (n' + 1)) S) :
    Polynomial.mapRingHom (MvPolynomial.map π) (MvPolynomial.finSuccEquiv S n' p) =
      MvPolynomial.finSuccEquiv S' n' (MvPolynomial.map π p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    congr 1
    rw [MvPolynomial.map_X]
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

/-- Elementary Euclidean division by a monic polynomial over any commutative ring `B` (avoiding
semiring-instance diamonds on nested polynomial rings). -/
private theorem exists_monic_div_rem {B : Type*} [CommRing B] (F P : Polynomial B)
    (hP : P.Monic) (hPdeg : 0 < P.natDegree) :
    ∃ q rem : Polynomial B, rem + P * q = F ∧ (rem = 0 ∨ rem.natDegree < P.natDegree) := by
  have hind : ∀ (N : ℕ) (G : Polynomial B), G.natDegree ≤ N →
      ∃ q rem : Polynomial B, rem + P * q = G ∧ (rem = 0 ∨ rem.natDegree < P.natDegree) := by
    intro N
    induction N with
    | zero =>
      intro G hG
      refine ⟨0, G, by simp, Or.inr (by omega)⟩
    | succ N ih =>
      intro G hG
      by_cases hlt : G.natDegree < P.natDegree
      · exact ⟨0, G, by simp, Or.inr hlt⟩
      · let k := G.natDegree - P.natDegree
        let step : Polynomial B := Polynomial.C G.leadingCoeff * Polynomial.X ^ k
        let G' := G - P * step
        have hG'_lt : G' = 0 ∨ G'.natDegree < G.natDegree := by
          by_cases hG'0 : G' = 0
          · exact Or.inl hG'0
          · right
            have htop : ∀ m ≥ G.natDegree, G'.coeff m = 0 := by
              intro m hm
              unfold G' step
              rw [Polynomial.coeff_sub, mul_comm P, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              by_cases hmg : m = G.natDegree
              · subst hmg
                have hkm : k ≤ G.natDegree := Nat.sub_le _ _
                have hsub : G.natDegree - k = P.natDegree := by omega
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hkm)), hsub]
                rw [show P.coeff P.natDegree = P.leadingCoeff from rfl, hP.leadingCoeff, mul_one]
                rw [show G.coeff G.natDegree = G.leadingCoeff from rfl, sub_self]
              · have hmgt : G.natDegree < m := by omega
                have hG0 : G.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hmgt
                rw [hG0, zero_sub, neg_eq_zero]
                split_ifs with hkm
                · have hPgt : P.natDegree < m - k := by omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hPgt, mul_zero]
                · rw [mul_zero]
            by_contra hge
            have hge' : G.natDegree ≤ G'.natDegree := by omega
            have hlc := htop G'.natDegree hge'
            exact Polynomial.leadingCoeff_ne_zero.mpr hG'0 hlc
        rcases hG'_lt with hG'0 | hG'lt
        · refine ⟨step, 0, ?_, Or.inl rfl⟩
          rw [zero_add]
          exact (sub_eq_zero.mp hG'0).symm
        · obtain ⟨q', rem', hdiv', hrem'⟩ := ih G' (by omega)
          refine ⟨step + q', rem', ?_, hrem'⟩
          calc rem' + P * (step + q') = (rem' + P * q') + P * step := by ring
            _ = G' + P * step := by rw [hdiv']
            _ = G := sub_add_cancel G (P * step)
  exact hind F.natDegree F le_rfl

/-- Abstract monic-division annihilator transfer over any commutative ring `B`: if `P` is monic of
positive degree, `C z * F = P * V`, and `πB : B →+* B'` kills all elements annihilated by `z`,
then `mapRingHom πB F` is divisible by `mapRingHom πB P`. -/
private theorem monic_annihilate_imp_map_dvd {B B' : Type*} [CommRing B] [CommRing B']
    (πB : B →+* B') (z : B) (hz : ∀ x : B, z * x = 0 → πB x = 0)
    (F P V : Polynomial B) (hP : P.Monic) (hPdeg : 0 < P.natDegree)
    (hZF : Polynomial.C z * F = P * V) :
    ∃ q : Polynomial B,
      Polynomial.mapRingHom πB F = Polynomial.mapRingHom πB P * Polynomial.mapRingHom πB q := by
  obtain ⟨q, rem, hdiv, hrem_lt⟩ := exists_monic_div_rem F P hP hPdeg
  let D := V - Polynomial.C z * q
  have hkey : P * D = Polynomial.C z * rem := by
    unfold D
    rw [mul_sub, ← hZF, ← hdiv]
    ring
  have hD0 : D = 0 := by
    by_contra hDne
    have hdeg_lhs : P.natDegree ≤ (P * D).natDegree := by
      rw [hP.natDegree_mul' hDne]
      omega
    have hdeg_rhs : (Polynomial.C z * rem).natDegree < P.natDegree := by
      rcases hrem_lt with rfl | hlt
      · simpa using hPdeg
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hlt
    rw [hkey] at hdeg_lhs
    omega
  have hZrem0 : Polynomial.C z * rem = 0 := by
    rw [← hkey, hD0, mul_zero]
  have hmap_rem0 : Polynomial.mapRingHom πB rem = 0 := by
    ext k
    change (rem.map πB).coeff k = 0
    rw [Polynomial.coeff_map]
    apply hz
    have hk := congr_arg (fun p : Polynomial B => p.coeff k) hZrem0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hk
    exact hk
  refine ⟨q, ?_⟩
  have h1 := congr_arg (Polynomial.mapRingHom πB) hdiv
  rw [map_add, map_mul, hmap_rem0, zero_add] at h1
  exact h1.symm

/-- Abstract quotient-ring core of `monic_cluster_mul_mem_imp_colon`, parameterized by opaque
commutative rings `A, A'` so typechecking never unfolds `Ideal.Quotient`. -/
private theorem monic_cluster_quotient_core {𝕂 A A' : Type*} [Field 𝕂] [CommRing A] [CommRing A']
    [Nontrivial A] {r n' : ℕ}
    (qI : MvPolynomial (Fin r) 𝕂 →+* A) (qJ : MvPolynomial (Fin r) 𝕂 →+* A')
    (π : A →+* A') (hπ_comp : π.comp qI = qJ)
    (Z : MvPolynomial (Fin r) 𝕂) (hZ_ann : ∀ x : A, qI Z * x = 0 → π x = 0)
    (m : LinForm 𝕂 (n' + 1)) (i₀ : Fin (n' + 1)) (hi₀ : m.coeffs i₀ ≠ 0)
    (hs : List (MvPolynomial (Fin r) 𝕂)) (hne : hs ≠ [])
    (C' V : LocalPoly 𝕂 r (n' + 1))
    (hmapI : MvPolynomial.map qI (MvPolynomial.C Z * C') =
      MvPolynomial.map qI (clusterPoly m hs * V)) :
    ∃ Q' : MvPolynomial (Fin (n' + 1)) A',
      MvPolynomial.map qJ C' = MvPolynomial.map qJ (clusterPoly m hs) * Q' := by
  let sw : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 i₀
  let m' : LinForm 𝕂 (n' + 1) := ⟨fun i => m.coeffs (sw i)⟩
  have hm'0 : m'.coeffs 0 ≠ 0 := by simpa [m', sw] using hi₀
  let sI : 𝕂 →+* A := qI.comp MvPolynomial.C
  let sJ : 𝕂 →+* A' := qJ.comp MvPolynomial.C
  have hs_comp : π.comp sI = sJ := by
    ext c; change π (qI (MvPolynomial.C c)) = qJ (MvPolynomial.C c)
    exact congr_fun (congr_arg DFunLike.coe hπ_comp) (MvPolynomial.C c)
  let ΨA : MvPolynomial (Fin (n' + 1)) A ≃ₐ[A] Polynomial (MvPolynomial (Fin n') A) :=
    ((MvPolynomial.renameEquiv A sw).trans (linElimEquiv sI m' hm'0)).trans
      (MvPolynomial.finSuccEquiv A n')
  let ΨA' : MvPolynomial (Fin (n' + 1)) A' ≃ₐ[A'] Polynomial (MvPolynomial (Fin n') A') :=
    ((MvPolynomial.renameEquiv A' sw).trans (linElimEquiv sJ m' hm'0)).trans
      (MvPolynomial.finSuccEquiv A' n')
  let liftπ : Polynomial (MvPolynomial (Fin n') A) →+* Polynomial (MvPolynomial (Fin n') A') :=
    Polynomial.mapRingHom (MvPolynomial.map π)
  have hcomm : ∀ p : MvPolynomial (Fin (n' + 1)) A,
      liftπ (ΨA p) = ΨA' (MvPolynomial.map π p) := by
    intro p
    unfold ΨA ΨA' liftπ
    simp only [AlgEquiv.trans_apply]
    rw [map_finSuccEquiv, map_linElimEquiv, hs_comp]
    congr 2
    change MvPolynomial.map π (MvPolynomial.rename sw p) =
      MvPolynomial.rename sw (MvPolynomial.map π p)
    exact MvPolynomial.map_rename π sw p
  have hren_m : (MvPolynomial.renameEquiv A sw) (MvPolynomial.map sI m.toPoly) =
      MvPolynomial.map sI m'.toPoly := by
    unfold LinForm.toPoly
    rw [map_sum, map_sum, map_sum]
    refine Fintype.sum_equiv sw _ _ (fun x => ?_)
    simp [m', sw, map_mul]
  have hΨA_m : ΨA (MvPolynomial.map sI m.toPoly) = Polynomial.X := by
    unfold ΨA
    simp only [AlgEquiv.trans_apply]
    rw [hren_m, linElimEquiv_map_toPoly, MvPolynomial.finSuccEquiv_X_zero]
  have hΨA_C : ∀ a : A, ΨA (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    intro a
    unfold ΨA
    simp only [AlgEquiv.trans_apply]
    change MvPolynomial.finSuccEquiv A n'
      (linElimEquiv sI m' hm'0 (MvPolynomial.rename sw (MvPolynomial.C a))) = _
    rw [MvPolynomial.rename_C, linElimEquiv_C]
    simp [MvPolynomial.finSuccEquiv_apply]
  let PA : Polynomial (MvPolynomial (Fin n') A) := ΨA (MvPolynomial.map qI (clusterPoly m hs))
  have hPA_eq : PA =
      (hs.map (fun h => Polynomial.C (MvPolynomial.C (qI h)) + Polynomial.X)).prod := by
    unfold PA clusterPoly
    rw [map_list_prod, map_list_prod]
    congr 1
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun h _ => ?_)
    simp only [Function.comp_apply, map_add, MvPolynomial.map_C, MvPolynomial.map_map]
    rw [hΨA_C, hΨA_m]
  have hmonic_prod : ∀ L : List (MvPolynomial (Fin r) 𝕂),
      (L.map (fun h => (Polynomial.C (MvPolynomial.C (σ := Fin n') (qI h)) +
        Polynomial.X : Polynomial (MvPolynomial (Fin n') A)))).prod.Monic := by
    intro L
    induction L with
    | nil => simp [Polynomial.monic_one]
    | cons h tl ih =>
      rw [List.map_cons, List.prod_cons]
      exact (by rw [add_comm]; exact Polynomial.monic_X_add_C _ : Polynomial.Monic _).mul ih
  have hPA_monic : PA.Monic := hPA_eq ▸ hmonic_prod hs
  have hPA_deg_len : PA.natDegree = hs.length := by
    rw [hPA_eq]
    have hlen : ∀ L : List (MvPolynomial (Fin r) 𝕂),
        (L.map (fun h => (Polynomial.C (MvPolynomial.C (σ := Fin n') (qI h)) +
          Polynomial.X : Polynomial (MvPolynomial (Fin n') A)))).prod.natDegree = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons h tl ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        have hmon1 : (Polynomial.C (MvPolynomial.C (σ := Fin n') (qI h)) +
            Polynomial.X : Polynomial (MvPolynomial (Fin n') A)).Monic := by
          rw [add_comm]; exact Polynomial.monic_X_add_C _
        have hmon2 := hmonic_prod tl
        rw [hmon1.natDegree_mul' hmon2.ne_zero, ih]
        have h1deg : (Polynomial.C (MvPolynomial.C (σ := Fin n') (qI h)) +
            Polynomial.X : Polynomial (MvPolynomial (Fin n') A)).natDegree = 1 := by
          rw [add_comm]; exact Polynomial.natDegree_X_add_C _
        omega
    exact hlen hs
  have hPA_deg_pos : 0 < PA.natDegree := by
    rw [hPA_deg_len]; exact List.length_pos_iff.mpr hne
  let F : Polynomial (MvPolynomial (Fin n') A) := ΨA (MvPolynomial.map qI C')
  have hZF : Polynomial.C (MvPolynomial.C (qI Z)) * F =
      PA * ΨA (MvPolynomial.map qI V) := by
    have h1 := congr_arg ΨA hmapI
    rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_C, hΨA_C] at h1
    exact h1
  have hZ_ann_poly : ∀ (x : MvPolynomial (Fin n') A),
      MvPolynomial.C (qI Z) * x = 0 → MvPolynomial.map π x = 0 := by
    intro x hx
    ext μ
    rw [MvPolynomial.coeff_map]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    apply hZ_ann
    have hμ := congr_arg (fun p : MvPolynomial (Fin n') A => p.coeff μ) hx
    rw [MvPolynomial.coeff_C_mul] at hμ
    simpa using hμ
  obtain ⟨q, hq_eq⟩ := monic_annihilate_imp_map_dvd (MvPolynomial.map π) (MvPolynomial.C (qI Z))
    hZ_ann_poly F PA (ΨA (MvPolynomial.map qI V)) hPA_monic hPA_deg_pos hZF
  have hF'_mem : ΨA' (MvPolynomial.map qJ C') =
      ΨA' (MvPolynomial.map qJ (clusterPoly m hs)) * liftπ q := by
    have hF' : liftπ F = ΨA' (MvPolynomial.map qJ C') := by
      unfold F
      rw [hcomm, MvPolynomial.map_map, hπ_comp]
    have hPA' : liftπ PA = ΨA' (MvPolynomial.map qJ (clusterPoly m hs)) := by
      unfold PA
      rw [hcomm, MvPolynomial.map_map, hπ_comp]
    change liftπ F = liftπ PA * liftπ q at hq_eq
    rw [hF', hPA'] at hq_eq
    exact hq_eq
  refine ⟨ΨA'.symm (liftπ q), ?_⟩
  apply ΨA'.injective
  rw [map_mul, hF'_mem, AlgEquiv.apply_symm_apply]

/-- Monic-division colon transfer: for a `LocalHomogIdeal I`, a homogeneous `Z ∉ I`, and a
nonempty cluster `Q_c = clusterPoly m hs` with `m.coeffs ≠ 0`, if `C Z * C' ∈ idealExt I ⊔ ⟨Q_c⟩`
then `C' ∈ idealExt (I.colonHomog Z) ⊔ ⟨Q_c⟩`. -/
theorem monic_cluster_mul_mem_imp_colon {𝕂 : Type*} [Field 𝕂] {r n b : ℕ}
    (I : LocalHomogIdeal 𝕂 r) {Z : MvPolynomial (Fin r) 𝕂}
    (hZ : Z.IsHomogeneous b) (hZnot : Z ∉ I.ideal)
    (m : LinForm 𝕂 n) (hm : m.coeffs ≠ 0)
    (hs : List (MvPolynomial (Fin r) 𝕂)) (hne : hs ≠ []) (C' : LocalPoly 𝕂 r n)
    (hmem : MvPolynomial.C Z * C' ∈ idealExt I.ideal ⊔ Ideal.span {clusterPoly m hs}) :
    C' ∈ idealExt (I.colonHomog Z b hZ hZnot).ideal ⊔ Ideal.span {clusterPoly m hs} := by
  have hex : ∃ i₀ : Fin n, m.coeffs i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ n' =>
    let J := I.colonHomog Z b hZ hZnot
    have hIJ : I.ideal ≤ J.ideal := by
      intro f hf
      show f ∈ I.ideal.colon (Ideal.span {Z})
      rw [LocalHomogIdeal.mem_colon_span_singleton]
      exact I.ideal.mul_mem_right Z hf
    have hne01 : (1 : MvPolynomial (Fin r) 𝕂 ⧸ I.ideal) ≠ 0 := by
      intro h1
      exact I.one_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have _ : Nontrivial (MvPolynomial (Fin r) 𝕂 ⧸ I.ideal) := ⟨⟨1, 0, hne01⟩⟩
    have hπ_comp : (Ideal.Quotient.factor hIJ).comp (Ideal.Quotient.mk I.ideal) =
        Ideal.Quotient.mk J.ideal := RingHom.ext (fun _ => rfl)
    have hZ_ann : ∀ x : MvPolynomial (Fin r) 𝕂 ⧸ I.ideal,
        Ideal.Quotient.mk I.ideal Z * x = 0 → Ideal.Quotient.factor hIJ x = 0 := by
      intro x hx
      rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
      change Ideal.Quotient.mk J.ideal f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      show f ∈ I.ideal.colon (Ideal.span {Z})
      rw [LocalHomogIdeal.mem_colon_span_singleton, mul_comm]
      exact hx
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨U, hU, W0, hW0, hsum⟩
    rw [Ideal.mem_span_singleton] at hW0
    rcases hW0 with ⟨V, rfl⟩
    have hmapI : MvPolynomial.map (Ideal.Quotient.mk I.ideal) (MvPolynomial.C Z * C') =
        MvPolynomial.map (Ideal.Quotient.mk I.ideal) (clusterPoly m hs * V) := by
      have h1 := congr_arg (MvPolynomial.map (Ideal.Quotient.mk I.ideal)) hsum
      have hU0 : MvPolynomial.map (Ideal.Quotient.mk I.ideal) U = 0 :=
        mem_idealExt_iff_map_mk_eq_zero.mp hU
      rw [map_add, hU0, zero_add] at h1
      exact h1.symm
    obtain ⟨Q', hmapJ_eq⟩ := monic_cluster_quotient_core (Ideal.Quotient.mk I.ideal)
      (Ideal.Quotient.mk J.ideal) (Ideal.Quotient.factor hIJ) hπ_comp Z hZ_ann m i₀ hi₀ hs hne
      C' V hmapI
    have hsurj : Function.Surjective
        (MvPolynomial.map (Ideal.Quotient.mk J.ideal) : LocalPoly 𝕂 r (n' + 1) → _) :=
      MvPolynomial.map_surjective (Ideal.Quotient.mk J.ideal) Ideal.Quotient.mk_surjective
    obtain ⟨B', hB'⟩ := hsurj Q'
    have hdiff_in_J : C' - clusterPoly m hs * B' ∈ idealExt J.ideal := by
      rw [mem_idealExt_iff_map_mk_eq_zero, map_sub, map_mul, hB', hmapJ_eq, sub_self]
    have hsplit : C' = (C' - clusterPoly m hs * B') + clusterPoly m hs * B' := by ring
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff_in_J)
      (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨B', rfl⟩))

/-- Graded Artinian local Cluster-CRT (two coprime clusters): if `Q₁, Q₂ : LocalPoly 𝕂 r n` have
relatively prime `z = 0` specializations `evalZZero Q₁` and `evalZZero Q₂` in `MvPolynomial (Fin n) 𝕂`,
then for any `LocalHomogIdeal 𝕂 r` `I` and any `D : LocalPoly 𝕂 r n`,
`D ∈ idealExt I ⊔ ⟨Q₁⟩` and `D ∈ idealExt I ⊔ ⟨Q₂⟩` implies `D ∈ idealExt I ⊔ ⟨Q₁ * Q₂⟩`. -/
theorem cluster_crt_local {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (I : LocalHomogIdeal 𝕂 r) {Q₁ Q₂ D : LocalPoly 𝕂 r n}
    (hcop : IsRelPrime (evalZZero Q₁) (evalZZero Q₂))
    (hQ₂_ne : evalZZero Q₂ ≠ 0)
    (h1 : D ∈ idealExt I.ideal ⊔ Ideal.span {Q₁})
    (h2 : D ∈ idealExt I.ideal ⊔ Ideal.span {Q₂}) :
    D ∈ idealExt I.ideal ⊔ Ideal.span {Q₁ * Q₂} := by
  classical
  -- Unpack `D = U₁ + Q₁ * A` and `D = U₂ + Q₂ * C`, so `A * Q₁ - C * Q₂ ∈ idealExt I`.
  rw [Submodule.mem_sup] at h1 h2
  rcases h1 with ⟨U₁, hU₁, W₁, hW₁, hsum₁⟩
  rcases h2 with ⟨U₂, hU₂, W₂, hW₂, hsum₂⟩
  rw [Ideal.mem_span_singleton] at hW₁ hW₂
  rcases hW₁ with ⟨A, rfl⟩
  rcases hW₂ with ⟨C, rfl⟩
  -- Define `zComp k F`: takes `homogeneousComponent k` of each `u`-coefficient of `F`.
  let zComp : ℕ → LocalPoly 𝕂 r n → LocalPoly 𝕂 r n := fun k F =>
    ∑ μ ∈ F.support, MvPolynomial.monomial μ ((F.coeff μ).homogeneousComponent k)
  have hzComp_coeff : ∀ (k : ℕ) (F : LocalPoly 𝕂 r n) (μ : Fin n →₀ ℕ),
      (zComp k F).coeff μ = (F.coeff μ).homogeneousComponent k := by
    intro k F μ
    unfold zComp
    rw [MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ F.support
    · rw [Finset.sum_eq_single μ]
      · rw [MvPolynomial.coeff_monomial]; simp
      · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
      · intro hnot; exact False.elim (hnot hμ)
    · have h0 : F.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
      rw [h0, map_zero]
      refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
      have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
      rw [MvPolynomial.coeff_monomial]; simp [hne]
  -- Helper: the `z`-degree `k` component of `F * G` when every `u`-coeff of `F` has `z`-degree `≥ k`
  -- mod `I` (in fact strictly vanishing for `< k`) equals `zComp k F * map C (evalZZero G)`!
  have hzComp_mul_of_vanish_lt :
      ∀ (k : ℕ) (F G : LocalPoly 𝕂 r n),
        (∀ j < k, zComp j F ∈ idealExt I.ideal) →
        zComp k (F * G) - zComp k F * MvPolynomial.map MvPolynomial.C (evalZZero G) ∈ idealExt I.ideal := by
    intro k F G hFlt μ
    have hsub : (zComp k (F * G) - zComp k F * MvPolynomial.map MvPolynomial.C (evalZZero G)).coeff μ =
        ((F * G).coeff μ).homogeneousComponent k -
          (zComp k F * MvPolynomial.map MvPolynomial.C (evalZZero G)).coeff μ := by
      rw [MvPolynomial.coeff_sub, hzComp_coeff]
    rw [hsub, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    rw [← Finset.sum_sub_distrib]
    refine I.ideal.sum_mem (fun p _ => ?_)
    rw [homogeneousComponent_mul_expand, hzComp_coeff, MvPolynomial.coeff_map]
    -- The `j = 0` term of the sum over `j ∈ range (k + 1)` matches `zComp k F * C (evalZZero G)`!
    have hG0 : (G.coeff p.2).homogeneousComponent 0 =
        MvPolynomial.C ((evalZZero G).coeff p.2) := by
      rw [homogeneousComponent_zero_eq_eval_zero]
      unfold evalZZero
      rw [MvPolynomial.coeff_map]
    rw [Finset.sum_range_succ', Nat.sub_zero, hG0, add_sub_cancel_right]
    refine I.ideal.sum_mem (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hlt : k - (j + 1) < k := by omega
    have hmemI : (F.coeff p.1).homogeneousComponent (k - (j + 1)) ∈ I.ideal := by
      have := hFlt (k - (j + 1)) hlt p.1
      rwa [hzComp_coeff] at this
    exact I.ideal.mul_mem_right _ hmemI
  -- Helper: for any `k`, `I_k := { f ∈ R_k | f ∈ I }` is a `𝕂`-subspace of `R_k = homogeneousSubmodule k`.
  -- If `X, Y : LocalPoly 𝕂 r n` have `zComp k X * map C Q1_0 - zComp k Y * map C Q2_0 ∈ idealExt I`,
  -- then there exists `Bk : LocalPoly 𝕂 r n` with `zComp k X - Bk * map C Q2_0 ∈ idealExt I`
  -- AND `∀ j < k, zComp j Bk = 0` (in fact every `u`-coeff of `Bk` is homogeneous of degree `k`!).
  have hlift_step :
      ∀ (k : ℕ) (X Y : LocalPoly 𝕂 r n),
        (∀ j < k, zComp j X ∈ idealExt I.ideal) →
        X * Q₁ - Y * Q₂ ∈ idealExt I.ideal →
        ∃ Bk : LocalPoly 𝕂 r n,
          (∀ μ, ((Bk.coeff μ).IsHomogeneous k)) ∧
          (∀ j < k, zComp j (X - Bk * Q₂) ∈ idealExt I.ideal) ∧
          zComp k (X - Bk * Q₂) ∈ idealExt I.ideal := by
    intro k X Y hXlt hrel
    -- First prove by strong induction on `j < k` that `zComp j Y ∈ idealExt I.ideal`!
    have hYlt : ∀ j < k, zComp j Y ∈ idealExt I.ideal := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hjk
        have hYmul : zComp j Y * MvPolynomial.map MvPolynomial.C (evalZZero Q₂) ∈ idealExt I.ideal := by
          have hrel_j : zComp j (X * Q₁ - Y * Q₂) ∈ idealExt I.ideal := by
            intro μ; rw [hzComp_coeff]; exact I.isHomog _ (hrel μ) j
          have hsub_z : zComp j (X * Q₁ - Y * Q₂) = zComp j (X * Q₁) - zComp j (Y * Q₂) := by
            refine MvPolynomial.ext _ _ (fun μ => ?_)
            simp [hzComp_coeff, map_sub]
          have hX1 := hzComp_mul_of_vanish_lt j X Q₁ (fun t ht => hXlt t (lt_trans ht hjk))
          have hY2 := hzComp_mul_of_vanish_lt j Y Q₂ (fun t ht => ih t ht (lt_trans ht hjk))
          have hX0 : zComp j X * MvPolynomial.map MvPolynomial.C (evalZZero Q₁) ∈ idealExt I.ideal :=
            (idealExt I.ideal).mul_mem_right _ (hXlt j hjk)
          have hX1' : zComp j (X * Q₁) ∈ idealExt I.ideal := by
            have := (idealExt I.ideal).add_mem hX1 hX0
            simpa using this
          have hY2' : zComp j (Y * Q₂) ∈ idealExt I.ideal := by
            have := (idealExt I.ideal).sub_mem hX1' (hsub_z ▸ hrel_j)
            simpa using this
          have := (idealExt I.ideal).sub_mem hY2' hY2
          simpa using this
        let V := MvPolynomial.homogeneousSubmodule (Fin r) 𝕂 j
        let W : Submodule 𝕂 V :=
          { carrier := { v : V | (v : MvPolynomial (Fin r) 𝕂) ∈ I.ideal }
            add_mem' := fun ha hb => I.ideal.add_mem ha hb
            zero_mem' := I.ideal.zero_mem
            smul_mem' := fun c _ hx => by
              show (c • (_ : MvPolynomial (Fin r) 𝕂)) ∈ I.ideal
              rw [MvPolynomial.smul_eq_C_mul]
              exact I.ideal.mul_mem_left _ hx }
        let Qj := V ⧸ W
        let B := Module.Basis.ofVectorSpace 𝕂 Qj
        let proj : MvPolynomial (Fin r) 𝕂 →ₗ[𝕂] Qj :=
          (Submodule.mkQ W).comp
            ((MvPolynomial.homogeneousComponent j).codRestrict V
              (fun f => MvPolynomial.homogeneousComponent_isHomogeneous j f))
        have hproj_zero_iff : ∀ f : MvPolynomial (Fin r) 𝕂,
            proj f = 0 ↔ f.homogeneousComponent j ∈ I.ideal := by
          intro f
          change Submodule.Quotient.mk
              (⟨f.homogeneousComponent j,
                MvPolynomial.homogeneousComponent_isHomogeneous j f⟩ : V) = (0 : Qj) ↔ _
          rw [Submodule.Quotient.mk_eq_zero]
          rfl
        have hproj_mul_C : ∀ (f : MvPolynomial (Fin r) 𝕂) (c : 𝕂),
            proj (f * MvPolynomial.C c) = c • proj f := by
          intro f c
          rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul]
        have hcoord0 : ∀ α : Module.Basis.ofVectorSpaceIndex 𝕂 Qj, ∀ μ : Fin n →₀ ℕ,
            (B.repr (proj (Y.coeff μ))) α = 0 := by
          intro α
          let yα : MvPolynomial (Fin n) 𝕂 :=
            ∑ μ ∈ Y.support, MvPolynomial.monomial μ ((B.repr (proj (Y.coeff μ))) α)
          have hyα_coeff : ∀ μ, yα.coeff μ = (B.repr (proj (Y.coeff μ))) α := by
            intro μ
            unfold yα
            rw [MvPolynomial.coeff_sum]
            by_cases hμ : μ ∈ Y.support
            · rw [Finset.sum_eq_single μ]
              · rw [MvPolynomial.coeff_monomial]; simp
              · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
              · intro hnot; exact False.elim (hnot hμ)
            · have h0 : Y.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
              rw [h0, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
              refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
              have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
              rw [MvPolynomial.coeff_monomial]; simp [hne]
          have hprod0 : yα * evalZZero Q₂ = 0 := by
            ext μ
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
            rw [MvPolynomial.coeff_mul]
            have hmem := hYmul μ
            rw [MvPolynomial.coeff_mul] at hmem
            have hproj0 : proj (∑ p ∈ Finset.antidiagonal μ,
                (zComp j Y).coeff p.1 * (MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff p.2) = 0 := by
              rw [hproj_zero_iff]
              exact I.isHomog _ hmem j
            rw [map_sum] at hproj0
            have hterm_eq : ∀ p ∈ Finset.antidiagonal μ,
                proj ((zComp j Y).coeff p.1 *
                  (MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff p.2) =
                ((evalZZero Q₂).coeff p.2) • proj (Y.coeff p.1) := by
              intro p _
              rw [hzComp_coeff, MvPolynomial.coeff_map, hproj_mul_C]
              congr 1
              change Submodule.Quotient.mk
                  (⟨((Y.coeff p.1).homogeneousComponent j).homogeneousComponent j,
                    MvPolynomial.homogeneousComponent_isHomogeneous j _⟩ : V) =
                Submodule.Quotient.mk
                  (⟨(Y.coeff p.1).homogeneousComponent j,
                    MvPolynomial.homogeneousComponent_isHomogeneous j _⟩ : V)
              congr 1; apply Subtype.ext
              exact homogeneousComponent_of_isHomogeneous
                (MvPolynomial.homogeneousComponent_isHomogeneous j (Y.coeff p.1))
            rw [Finset.sum_congr rfl hterm_eq] at hproj0
            have hrepr := congr_arg (fun q => (B.repr q) α) hproj0
            rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, Finsupp.finsetSum_apply] at hrepr
            rw [← hrepr]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, hyα_coeff]
          have hyα0 : yα = 0 := (mul_eq_zero.mp hprod0).resolve_right hQ₂_ne
          intro μ
          rw [← hyα_coeff μ, hyα0]
          simp
        intro μ
        rw [hzComp_coeff, ← hproj_zero_iff]
        apply B.repr.injective
        ext α
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        exact hcoord0 α μ
    have hrel_k :
        zComp k X * MvPolynomial.map MvPolynomial.C (evalZZero Q₁) -
          zComp k Y * MvPolynomial.map MvPolynomial.C (evalZZero Q₂) ∈ idealExt I.ideal := by
      have hrel_k0 : zComp k (X * Q₁ - Y * Q₂) ∈ idealExt I.ideal := by
        intro μ; rw [hzComp_coeff]; exact I.isHomog _ (hrel μ) k
      have hsub_z : zComp k (X * Q₁ - Y * Q₂) = zComp k (X * Q₁) - zComp k (Y * Q₂) := by
        refine MvPolynomial.ext _ _ (fun μ => ?_)
        simp [hzComp_coeff, map_sub]
      have hX1 := hzComp_mul_of_vanish_lt k X Q₁ hXlt
      have hY2 := hzComp_mul_of_vanish_lt k Y Q₂ hYlt
      have hcomb := (idealExt I.ideal).sub_mem (hsub_z ▸ hrel_k0) ((idealExt I.ideal).sub_mem hX1 hY2)
      convert hcomb using 1
      ring
    let V := MvPolynomial.homogeneousSubmodule (Fin r) 𝕂 k
    let W : Submodule 𝕂 V :=
      { carrier := { v : V | (v : MvPolynomial (Fin r) 𝕂) ∈ I.ideal }
        add_mem' := fun ha hb => I.ideal.add_mem ha hb
        zero_mem' := I.ideal.zero_mem
        smul_mem' := fun c _ hx => by
          show (c • (_ : MvPolynomial (Fin r) 𝕂)) ∈ I.ideal
          rw [MvPolynomial.smul_eq_C_mul]
          exact I.ideal.mul_mem_left _ hx }
    let Qk := V ⧸ W
    let B := Module.Basis.ofVectorSpace 𝕂 Qk
    let proj : MvPolynomial (Fin r) 𝕂 →ₗ[𝕂] Qk :=
      (Submodule.mkQ W).comp
        ((MvPolynomial.homogeneousComponent k).codRestrict V
          (fun f => MvPolynomial.homogeneousComponent_isHomogeneous k f))
    have hproj_zero_iff : ∀ f : MvPolynomial (Fin r) 𝕂,
        proj f = 0 ↔ f.homogeneousComponent k ∈ I.ideal := by
      intro f
      change Submodule.Quotient.mk
          (⟨f.homogeneousComponent k,
            MvPolynomial.homogeneousComponent_isHomogeneous k f⟩ : V) = (0 : Qk) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      rfl
    have hproj_mul_C : ∀ (f : MvPolynomial (Fin r) 𝕂) (c : 𝕂),
        proj (f * MvPolynomial.C c) = c • proj f := by
      intro f c
      rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul]
    have hproj_idem : ∀ f : MvPolynomial (Fin r) 𝕂, proj (f.homogeneousComponent k) = proj f := by
      intro f
      change Submodule.Quotient.mk
          (⟨(f.homogeneousComponent k).homogeneousComponent k,
            MvPolynomial.homogeneousComponent_isHomogeneous k _⟩ : V) =
        Submodule.Quotient.mk
          (⟨f.homogeneousComponent k,
            MvPolynomial.homogeneousComponent_isHomogeneous k _⟩ : V)
      congr 1; apply Subtype.ext
      exact homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k f)
    have hlift_ex : ∀ α : Module.Basis.ofVectorSpaceIndex 𝕂 Qk,
        ∃ e : MvPolynomial (Fin r) 𝕂, e.IsHomogeneous k ∧ proj e = B α := by
      intro α
      rcases Submodule.Quotient.mk_surjective W (B α) with ⟨v, hv⟩
      refine ⟨v.1, v.2, ?_⟩
      change Submodule.Quotient.mk
          (⟨v.1.homogeneousComponent k,
            MvPolynomial.homogeneousComponent_isHomogeneous k v.1⟩ : V) = B α
      have hv_eq : (⟨v.1.homogeneousComponent k,
          MvPolynomial.homogeneousComponent_isHomogeneous k v.1⟩ : V) = v := by
        apply Subtype.ext
        exact homogeneousComponent_of_isHomogeneous v.2
      rw [hv_eq]
      exact hv
    choose liftE hliftE_hom hliftE_proj using hlift_ex
    -- For each `α`, `x_α * evalZZero Q₁ = y_α * evalZZero Q₂`, so `evalZZero Q₂ ∣ x_α`!
    let xPoly : Module.Basis.ofVectorSpaceIndex 𝕂 Qk → MvPolynomial (Fin n) 𝕂 := fun α =>
      ∑ μ ∈ X.support, MvPolynomial.monomial μ ((B.repr (proj (X.coeff μ))) α)
    let yPoly : Module.Basis.ofVectorSpaceIndex 𝕂 Qk → MvPolynomial (Fin n) 𝕂 := fun α =>
      ∑ μ ∈ Y.support, MvPolynomial.monomial μ ((B.repr (proj (Y.coeff μ))) α)
    have hxPoly_coeff : ∀ α μ, (xPoly α).coeff μ = (B.repr (proj (X.coeff μ))) α := by
      intro α μ; unfold xPoly; rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ X.support
      · rw [Finset.sum_eq_single μ]
        · rw [MvPolynomial.coeff_monomial]; simp
        · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
        · intro hnot; exact False.elim (hnot hμ)
      · have h0 : X.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
        rw [h0, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
        have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
        rw [MvPolynomial.coeff_monomial]; simp [hne]
    have hyPoly_coeff : ∀ α μ, (yPoly α).coeff μ = (B.repr (proj (Y.coeff μ))) α := by
      intro α μ; unfold yPoly; rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ Y.support
      · rw [Finset.sum_eq_single μ]
        · rw [MvPolynomial.coeff_monomial]; simp
        · intro μ' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
        · intro hnot; exact False.elim (hnot hμ)
      · have h0 : Y.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
        rw [h0, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero (fun μ' hμ' => ?_)
        have hne : μ' ≠ μ := fun heq => hμ (heq ▸ hμ')
        rw [MvPolynomial.coeff_monomial]; simp [hne]
    have hdvd : ∀ α, evalZZero Q₂ ∣ xPoly α := by
      intro α
      have heq : xPoly α * evalZZero Q₁ = yPoly α * evalZZero Q₂ := by
        ext μ
        rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        have hmem := hrel_k μ
        have hproj0 : proj ((zComp k X * MvPolynomial.map MvPolynomial.C (evalZZero Q₁) -
            zComp k Y * MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff μ) = 0 := by
          rw [hproj_zero_iff]
          exact I.isHomog _ hmem k
        rw [MvPolynomial.coeff_sub, map_sub, sub_eq_zero, MvPolynomial.coeff_mul,
          MvPolynomial.coeff_mul, map_sum, map_sum] at hproj0
        have hl : ∀ p ∈ Finset.antidiagonal μ,
            proj ((zComp k X).coeff p.1 * (MvPolynomial.map MvPolynomial.C (evalZZero Q₁)).coeff p.2) =
            ((evalZZero Q₁).coeff p.2) • proj (X.coeff p.1) := by
          intro p _; rw [hzComp_coeff, MvPolynomial.coeff_map, hproj_mul_C, hproj_idem]
        have hr : ∀ p ∈ Finset.antidiagonal μ,
            proj ((zComp k Y).coeff p.1 * (MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff p.2) =
            ((evalZZero Q₂).coeff p.2) • proj (Y.coeff p.1) := by
          intro p _; rw [hzComp_coeff, MvPolynomial.coeff_map, hproj_mul_C, hproj_idem]
        rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr] at hproj0
        have hrepr := congr_arg (fun q => (B.repr q) α) hproj0
        simp only [map_sum, Finsupp.finsetSum_apply, LinearEquiv.map_smul, Finsupp.smul_apply,
          smul_eq_mul] at hrepr
        calc ∑ p ∈ Finset.antidiagonal μ, (xPoly α).coeff p.1 * (evalZZero Q₁).coeff p.2
            = ∑ p ∈ Finset.antidiagonal μ,
                (evalZZero Q₁).coeff p.2 * (B.repr (proj (X.coeff p.1))) α :=
              Finset.sum_congr rfl (fun p _ => by rw [hxPoly_coeff, mul_comm])
          _ = ∑ p ∈ Finset.antidiagonal μ,
                (evalZZero Q₂).coeff p.2 * (B.repr (proj (Y.coeff p.1))) α := hrepr
          _ = ∑ p ∈ Finset.antidiagonal μ, (yPoly α).coeff p.1 * (evalZZero Q₂).coeff p.2 :=
              Finset.sum_congr rfl (fun p _ => by rw [hyPoly_coeff, mul_comm])
      have hdvd_mul : evalZZero Q₂ ∣ evalZZero Q₁ * xPoly α := ⟨yPoly α, by rw [mul_comm, heq, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_left hdvd_mul
    choose bPoly hbPoly using hdvd
    -- Only finitely many `α` occur in `⋃ μ ∈ X.support, (B.repr (proj (X.coeff μ))).support`!
    let Sα : Finset (Module.Basis.ofVectorSpaceIndex 𝕂 Qk) :=
      X.support.biUnion (fun μ => (B.repr (proj (X.coeff μ))).support)
    let Bk : LocalPoly 𝕂 r n :=
      ∑ α ∈ Sα, MvPolynomial.C (liftE α) * MvPolynomial.map MvPolynomial.C (bPoly α)
    have hBk_hom : ∀ μ, (Bk.coeff μ).IsHomogeneous k := by
      intro μ
      unfold Bk
      rw [MvPolynomial.coeff_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun α _ => ?_)
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      simpa using (hliftE_hom α).mul (MvPolynomial.isHomogeneous_C (Fin r) ((bPoly α).coeff μ))
    have hBk_lt : ∀ j < k, zComp j (Bk * Q₂) = 0 := by
      intro j hjk
      refine MvPolynomial.ext _ _ (fun μ => ?_)
      rw [hzComp_coeff]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [MvPolynomial.coeff_mul, map_sum]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rw [homogeneousComponent_mul_of_isHomogeneous_left (hBk_hom p.1) (Q₂.coeff p.2) j]
      have hnot : ¬ k ≤ j := by omega
      simp [hnot]
    refine ⟨Bk, hBk_hom, ?_, ?_⟩
    · intro j hjk
      have hsub : zComp j (X - Bk * Q₂) = zComp j X - zComp j (Bk * Q₂) := by
        refine MvPolynomial.ext _ _ (fun μ => ?_)
        simp [hzComp_coeff, map_sub]
      rw [hsub, hBk_lt j hjk, sub_zero]
      exact hXlt j hjk
    · have hsub_z : zComp k (X - Bk * Q₂) = zComp k X - zComp k (Bk * Q₂) := by
        refine MvPolynomial.ext _ _ (fun μ => ?_)
        simp [hzComp_coeff, map_sub]
      rw [hsub_z]
      have hBk_zComp : zComp k Bk = Bk := by
        refine MvPolynomial.ext _ _ (fun μ => ?_)
        rw [hzComp_coeff]; exact homogeneousComponent_of_isHomogeneous (hBk_hom μ)
      have hBk_ltI : ∀ j < k, zComp j Bk ∈ idealExt I.ideal := by
        intro j hjk μ
        rw [hzComp_coeff]
        have h0 : (Bk.coeff μ).homogeneousComponent j = 0 := by
          ext ν
          rw [MvPolynomial.coeff_homogeneousComponent]
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          split_ifs with hν
          · by_contra hne0
            have hdeg := hBk_hom μ hne0
            rw [weight_one_eq_monomDeg] at hdeg
            unfold monomDeg at hdeg; omega
          · rfl
        rw [h0]; exact I.ideal.zero_mem
      have hBk_mul := hzComp_mul_of_vanish_lt k Bk Q₂ hBk_ltI
      rw [hBk_zComp] at hBk_mul
      have hmain : zComp k X - Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂) ∈ idealExt I.ideal := by
        intro μ
        have hcoef : (zComp k X - Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff μ =
            (X.coeff μ).homogeneousComponent k -
              (Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff μ := by
          rw [MvPolynomial.coeff_sub, hzComp_coeff]
        rw [hcoef]
        have hhom_rhs : ((Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff μ).IsHomogeneous k := by
          rw [MvPolynomial.coeff_mul]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun p _ => ?_)
          rw [MvPolynomial.coeff_map]
          simpa using (hBk_hom p.1).mul
            (MvPolynomial.isHomogeneous_C (Fin r) ((evalZZero Q₂).coeff p.2))
        have hhom_diff : ((X.coeff μ).homogeneousComponent k -
            (Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂)).coeff μ).IsHomogeneous k := by
          rw [sub_eq_add_neg]
          exact (MvPolynomial.homogeneousComponent_isHomogeneous k (X.coeff μ)).add hhom_rhs.neg
        rw [← homogeneousComponent_of_isHomogeneous hhom_diff, ← hproj_zero_iff, map_sub,
          sub_eq_zero, hproj_idem]
        -- Compute `proj ((Bk * map C (evalZZero Q₂)).coeff μ)` using `B.sum_repr`!
        have hBkQ2 : Bk * MvPolynomial.map MvPolynomial.C (evalZZero Q₂) =
            ∑ α ∈ Sα, MvPolynomial.C (liftE α) * MvPolynomial.map MvPolynomial.C (xPoly α) := by
          unfold Bk
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [mul_assoc, ← map_mul, mul_comm (bPoly α), ← hbPoly α]
        rw [hBkQ2, MvPolynomial.coeff_sum, map_sum]
        have hterm : ∀ α ∈ Sα,
            proj ((MvPolynomial.C (liftE α) * MvPolynomial.map MvPolynomial.C (xPoly α)).coeff μ) =
            ((B.repr (proj (X.coeff μ))) α) • B α := by
          intro α _
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hproj_mul_C, hliftE_proj,
            hxPoly_coeff]
        rw [Finset.sum_congr rfl hterm]
        have hrepr_sum :
            proj (X.coeff μ) =
            ∑ α ∈ (B.repr (proj (X.coeff μ))).support, (B.repr (proj (X.coeff μ))) α • B α := by
          have h := B.linearCombination_repr (proj (X.coeff μ))
          rw [Finsupp.linearCombination_apply (R := 𝕂) (M := Qk), Finsupp.sum] at h
          exact h.symm
        refine hrepr_sum.trans (Finset.sum_subset (fun α hα => ?_) (fun α _ hnot => ?_))
        · by_cases hμ : μ ∈ X.support
          · exact Finset.mem_biUnion.mpr ⟨μ, hμ, hα⟩
          · exfalso
            have h0 : X.coeff μ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hμ
            rw [h0, map_zero, map_zero] at hα
            simp at hα
        · rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      have hres := (idealExt I.ideal).sub_mem hmain hBk_mul
      convert hres using 1
      ring
  -- Now iterate `hlift_step` from `0` to `M` (where `∀ d ≥ M, zComp d ∈ idealExt I`)!
  obtain ⟨M, hM⟩ := I.exists_homog_vanish_bound
  have hiter : ∀ k : ℕ, ∃ B : LocalPoly 𝕂 r n,
      ∀ j < k, zComp j (A - B * Q₂) ∈ idealExt I.ideal := by
    intro k
    induction k with
    | zero => exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      have hrel' : (A - B * Q₂) * Q₁ - (C - B * Q₁) * Q₂ ∈ idealExt I.ideal := by
        have hAC : A * Q₁ - C * Q₂ ∈ idealExt I.ideal := by
          have h12 : Q₁ * A - Q₂ * C = U₂ - U₁ := by
            have : U₁ + Q₁ * A = U₂ + Q₂ * C := by rw [hsum₁, hsum₂]
            exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (Q₁ * A), this, add_comm U₂])
          have hmem : Q₁ * A - Q₂ * C ∈ idealExt I.ideal := by
            rw [h12]; exact (idealExt I.ideal).sub_mem hU₂ hU₁
          convert hmem using 1; ring
        convert hAC using 1; ring
      obtain ⟨Bk, _, hlt', hk'⟩ := hlift_step k (A - B * Q₂) (C - B * Q₁) hB hrel'
      refine ⟨B + Bk, fun j hj => ?_⟩
      have hrewrite : A - (B + Bk) * Q₂ = (A - B * Q₂) - Bk * Q₂ := by ring
      rw [hrewrite]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hlt' j hlt
      · exact hk'
  obtain ⟨B, hB⟩ := hiter M
  -- Every `z`-homogeneous component of `A - B * Q₂` lies in `I`, hence `A - B * Q₂ ∈ idealExt I`!
  have hAB : A - B * Q₂ ∈ idealExt I.ideal := by
    intro μ
    have hsum_all : (A - B * Q₂).coeff μ =
        ∑ d ∈ Finset.range (((A - B * Q₂).coeff μ).totalDegree + 1),
          ((A - B * Q₂).coeff μ).homogeneousComponent d :=
      (MvPolynomial.sum_homogeneousComponent ((A - B * Q₂).coeff μ)).symm
    rw [hsum_all]
    refine I.ideal.sum_mem (fun d _ => ?_)
    by_cases hlt : d < M
    · have := hB d hlt μ
      rwa [hzComp_coeff] at this
    · exact hM ((A - B * Q₂).coeff μ) d (by omega)
  -- Finally, `D = U₁ + Q₁ * A = (U₁ + Q₁ * (A - B * Q₂)) + (Q₁ * Q₂) * B`!
  have hD_eq : D = (U₁ + Q₁ * (A - B * Q₂)) + (Q₁ * Q₂) * B := by
    rw [← hsum₁]; ring
  rw [hD_eq]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left ((idealExt I.ideal).add_mem hU₁ ((idealExt I.ideal).mul_mem_left Q₁ hAB)))
    (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨B, rfl⟩))

/-- Iterated Graded Artinian local Cluster-CRT over a list of pairwise `z = 0`-coprime clusters:
if `D ∉ idealExt I ⊔ ⟨∏ Qᵢ⟩`, then `D ∉ idealExt I ⊔ ⟨Qᵢ⟩` for some `Qᵢ` in the list. -/
theorem list_cluster_crt_local {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (I : LocalHomogIdeal 𝕂 r) (Qs : List (LocalPoly 𝕂 r n)) (D : LocalPoly 𝕂 r n)
    (hpair : Qs.Pairwise (fun Q₁ Q₂ => IsRelPrime (evalZZero Q₁) (evalZZero Q₂)))
    (hne : ∀ Q ∈ Qs, evalZZero Q ≠ 0)
    (hnot : D ∉ idealExt I.ideal ⊔ Ideal.span {Qs.prod}) :
    ∃ Q ∈ Qs, D ∉ idealExt I.ideal ⊔ Ideal.span {Q} := by
  induction Qs with
  | nil =>
    exfalso
    apply hnot
    simp [Ideal.span_singleton_one]
  | cons Q tl ih =>
    rw [List.prod_cons] at hnot
    rw [List.pairwise_cons] at hpair
    have hcop_prod : IsRelPrime (evalZZero Q) (evalZZero tl.prod) := by
      have hgen : ∀ L : List (LocalPoly 𝕂 r n),
          (∀ Q' ∈ L, IsRelPrime (evalZZero Q) (evalZZero Q')) →
          IsRelPrime (evalZZero Q) (evalZZero L.prod) := by
        intro L hL
        induction L with
        | nil => simp [isRelPrime_one_right]
        | cons Q' rest ihr =>
          rw [List.prod_cons, map_mul]
          exact (hL Q' (List.mem_cons_self ..)).mul_right
            (ihr (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      exact hgen tl hpair.1
    have htl_ne : evalZZero tl.prod ≠ 0 := by
      have hgen : ∀ L : List (LocalPoly 𝕂 r n),
          (∀ Q' ∈ L, evalZZero Q' ≠ 0) → evalZZero L.prod ≠ 0 := by
        intro L hL
        induction L with
        | nil => simp
        | cons Q' rest ihr =>
          rw [List.prod_cons, map_mul]
          exact mul_ne_zero (hL Q' (List.mem_cons_self ..))
            (ihr (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      exact hgen tl (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    by_cases hQ : D ∈ idealExt I.ideal ⊔ Ideal.span {Q}
    · have htl_not : D ∉ idealExt I.ideal ⊔ Ideal.span {tl.prod} := by
        intro htl
        exact hnot (cluster_crt_local I hcop_prod htl_ne hQ htl)
      obtain ⟨Q', hQ'mem, hQ'not⟩ :=
        ih hpair.2 (fun x hx => hne x (List.mem_cons_of_mem _ hx)) htl_not
      exact ⟨Q', List.mem_cons_of_mem _ hQ'mem, hQ'not⟩
    · exact ⟨Q, List.mem_cons_self .., hQ⟩

/-- A grouped linear-form cluster `(uForm, zShifts)` representing `clusterPoly uForm zShifts`. -/
structure LinearCluster (𝕂 : Type*) [Field 𝕂] (r n : ℕ) where
  -- Representative nonzero homogeneous linear form in `u`.
  uForm : LinForm 𝕂 n
  -- Proof that the `u`-form is nonzero.
  uForm_ne : uForm.coeffs ≠ 0
  -- Nonempty list of degree-`1` homogeneous `z`-shifts.
  zShifts : List (MvPolynomial (Fin r) 𝕂)
  -- Nonemptiness of the cluster.
  zShifts_ne : zShifts ≠ []
  -- Every `z`-shift is homogeneous of degree `1` in `z`.
  zShifts_homog : ∀ h ∈ zShifts, h.IsHomogeneous 1

namespace LinearCluster

variable {𝕂 : Type*} [Field 𝕂] {r n : ℕ}

/-- The polynomial `clusterPoly c.uForm c.zShifts` associated with a `LinearCluster`. -/
noncomputable def toLocalPoly (c : LinearCluster 𝕂 r n) : LocalPoly 𝕂 r n :=
  clusterPoly c.uForm c.zShifts

/-- Setting `z = 0` in `c.toLocalPoly` gives `c.uForm.toPoly ^ c.zShifts.length`. -/
theorem evalZZero_toLocalPoly (c : LinearCluster 𝕂 r n) :
    evalZZero c.toLocalPoly = c.uForm.toPoly ^ c.zShifts.length :=
  evalZZero_clusterPoly c.uForm c.zShifts
    (fun h hh => eval_zero_of_isHomogeneous (c.zShifts_homog h hh) one_ne_zero)

/-- `evalZZero c.toLocalPoly` is always nonzero. -/
theorem evalZZero_toLocalPoly_ne_zero (c : LinearCluster 𝕂 r n) :
    evalZZero c.toLocalPoly ≠ 0 := by
  rw [evalZZero_toLocalPoly]
  refine pow_ne_zero _ ?_
  rw [ne_eq, LinForm.toPoly_eq_zero_iff]
  exact c.uForm_ne

/-- `c.toLocalPoly` is total-homogeneous of degree `c.zShifts.length`. -/
theorem isTotalHomog_toLocalPoly (c : LinearCluster 𝕂 r n) :
    IsTotalHomog c.zShifts.length c.toLocalPoly :=
  isTotalHomog_clusterPoly c.uForm c.zShifts c.zShifts_homog

end LinearCluster

/-- Exact cluster factorization of any `LocalProdGate 𝕂 r n d`: decomposes `g.toLocalPoly` as
`C Z * ∏_{c ∈ clusters} c.toLocalPoly`, where `Z ∈ 𝕂[z]` is homogeneous of degree `b ≤ d`, the
total cluster degree equals `d - b`, and the cluster `u`-forms are pairwise non-proportional (hence
their `z = 0` specializations are pairwise relatively prime in `MvPolynomial (Fin n) 𝕂`). -/
theorem factor_localProdGate {𝕂 : Type*} [Field 𝕂] {r n d : ℕ}
    (g : LocalProdGate 𝕂 r n d) :
    ∃ (b : ℕ) (Z : MvPolynomial (Fin r) 𝕂) (clusters : List (LinearCluster 𝕂 r n)),
      b ≤ d ∧
      Z.IsHomogeneous b ∧
      (clusters.map (fun c => c.zShifts.length)).sum = d - b ∧
      clusters.Pairwise (fun c₁ c₂ =>
        ¬ ∃ α : 𝕂, α ≠ 0 ∧ ∀ i, c₂.uForm.coeffs i = α * c₁.uForm.coeffs i) ∧
      g.toLocalPoly = MvPolynomial.C Z * (clusters.map LinearCluster.toLocalPoly).prod := by
  classical
  -- Induct on an arbitrary list `fs : List (LocalLinForm 𝕂 r n)` to build `(b, Z, clusters)`.
  have hlist : ∀ fs : List (LocalLinForm 𝕂 r n),
      ∃ (b : ℕ) (Z : MvPolynomial (Fin r) 𝕂) (clusters : List (LinearCluster 𝕂 r n)),
        b + (clusters.map (fun c => c.zShifts.length)).sum = fs.length ∧
        Z.IsHomogeneous b ∧
        clusters.Pairwise (fun c₁ c₂ =>
          ¬ ∃ α : 𝕂, α ≠ 0 ∧ ∀ i, c₂.uForm.coeffs i = α * c₁.uForm.coeffs i) ∧
        (fs.map LocalLinForm.toLocalPoly).prod =
          MvPolynomial.C Z * (clusters.map LinearCluster.toLocalPoly).prod := by
    intro fs
    induction fs with
    | nil =>
      refine ⟨0, 1, [], by simp, MvPolynomial.isHomogeneous_C (Fin r) 1, List.Pairwise.nil, by simp⟩
    | cons L tl ih =>
      obtain ⟨b, Z, clusters, hlen, hZ, hpair, hprod⟩ := ih
      by_cases hL0 : L.uCoeffs = 0
      · -- Pure `z`-factor: absorb `L.zPart` into `Z`!
        refine ⟨b + 1, L.zPart * Z, clusters, ?_, ?_, hpair, ?_⟩
        · rw [List.length_cons]; omega
        · have hmul := L.isHomogeneous_zPart.mul hZ
          rwa [Nat.add_comm] at hmul
        · rw [List.map_cons, List.prod_cons, L.toLocalPoly_of_uCoeffs_eq_zero hL0, hprod, map_mul,
            mul_assoc]
      · -- Nonzero `u`-part: either proportional to an existing cluster in `clusters`, or a new cluster!
        have hinsert : ∀ (cs : List (LinearCluster 𝕂 r n)),
            cs.Pairwise (fun c₁ c₂ =>
              ¬ ∃ α : 𝕂, α ≠ 0 ∧ ∀ i, c₂.uForm.coeffs i = α * c₁.uForm.coeffs i) →
            ∃ (α : 𝕂) (cs' : List (LinearCluster 𝕂 r n)),
              α ≠ 0 ∧
              (∀ c' ∈ cs', c'.uForm = L.uPart ∨ ∃ c₀ ∈ cs, c'.uForm = c₀.uForm) ∧
              (cs'.map (fun c => c.zShifts.length)).sum =
                (cs.map (fun c => c.zShifts.length)).sum + 1 ∧
              cs'.Pairwise (fun c₁ c₂ =>
                ¬ ∃ β : 𝕂, β ≠ 0 ∧ ∀ i, c₂.uForm.coeffs i = β * c₁.uForm.coeffs i) ∧
              L.toLocalPoly * (cs.map LinearCluster.toLocalPoly).prod =
                MvPolynomial.C (MvPolynomial.C α) * (cs'.map LinearCluster.toLocalPoly).prod := by
          intro cs hcs
          induction cs with
          | nil =>
            let cNew : LinearCluster 𝕂 r n :=
              { uForm := L.uPart
                uForm_ne := hL0
                zShifts := [L.zPart]
                zShifts_ne := List.cons_ne_nil _ _
                zShifts_homog := fun h hh => by
                  rw [List.mem_singleton] at hh; subst hh; exact L.isHomogeneous_zPart }
            refine ⟨1, [cNew], one_ne_zero, ?_, by simp [cNew], List.pairwise_singleton _ _, ?_⟩
            · intro c' hc'
              rw [List.mem_singleton] at hc'; subst hc'; exact Or.inl rfl
            · simp [cNew, LinearCluster.toLocalPoly, clusterPoly, L.toLocalPoly_eq_C_add_map]
          | cons c rest ihr =>
            rw [List.pairwise_cons] at hcs
            by_cases hprop : ∃ α : 𝕂, α ≠ 0 ∧ ∀ i, L.uCoeffs i = α * c.uForm.coeffs i
            · obtain ⟨α, hα, hαi⟩ := hprop
              let hScaled : MvPolynomial (Fin r) 𝕂 := MvPolynomial.C α⁻¹ * L.zPart
              have hScaled_hom : hScaled.IsHomogeneous 1 := by
                simpa using (MvPolynomial.isHomogeneous_C (Fin r) α⁻¹).mul L.isHomogeneous_zPart
              let cUpdated : LinearCluster 𝕂 r n :=
                { uForm := c.uForm
                  uForm_ne := c.uForm_ne
                  zShifts := hScaled :: c.zShifts
                  zShifts_ne := List.cons_ne_nil _ _
                  zShifts_homog := fun h hh => by
                    rcases List.mem_cons.mp hh with rfl | hmem
                    · exact hScaled_hom
                    · exact c.zShifts_homog h hmem }
              refine ⟨α, cUpdated :: rest, hα, ?_, ?_, ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hmem
                · exact Or.inr ⟨c, List.mem_cons_self .., rfl⟩
                · exact Or.inr ⟨c', List.mem_cons_of_mem _ hmem, rfl⟩
              · simp only [List.map_cons, List.sum_cons, List.length_cons, cUpdated]; omega
              · rw [List.pairwise_cons]
                exact ⟨hcs.1, hcs.2⟩
              · have hL_eq : L.toLocalPoly =
                    MvPolynomial.C (MvPolynomial.C α) *
                      (MvPolynomial.C hScaled + MvPolynomial.map MvPolynomial.C c.uForm.toPoly) := by
                  rw [L.toLocalPoly_eq_C_add_map]
                  have hu_eq : L.uPart.toPoly = MvPolynomial.C α * c.uForm.toPoly := by
                    have : L.uPart = ⟨fun i => α * c.uForm.coeffs i⟩ := by
                      unfold LocalLinForm.uPart; congr; funext i; exact hαi i
                    rw [this, LinForm.toPoly_smul]
                  rw [hu_eq, map_mul, MvPolynomial.map_C, mul_add, ← map_mul]
                  congr 1
                  unfold hScaled
                  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
                simp only [List.map_cons, List.prod_cons, LinearCluster.toLocalPoly, clusterPoly,
                  cUpdated]
                rw [hL_eq]
                ring
            · obtain ⟨α, rest', hα, hmem', hlen', hpair', hprod'⟩ := ihr hcs.2
              refine ⟨α, c :: rest', hα, ?_, ?_, ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hmem
                · exact Or.inr ⟨c', List.mem_cons_self .., rfl⟩
                · rcases hmem' c' hmem with hL' | ⟨c₀, hc₀, heq⟩
                  · exact Or.inl hL'
                  · exact Or.inr ⟨c₀, List.mem_cons_of_mem _ hc₀, heq⟩
              · simp only [List.map_cons, List.sum_cons]; omega
              · rw [List.pairwise_cons]
                refine ⟨?_, hpair'⟩
                intro c' hc'
                rcases hmem' c' hc' with hL' | ⟨c₀, hc₀, heq⟩
                · rw [hL']; exact hprop
                · rw [heq]; exact hcs.1 c₀ hc₀
              · simp only [List.map_cons, List.prod_cons]
                calc L.toLocalPoly * (c.toLocalPoly * (rest.map LinearCluster.toLocalPoly).prod)
                    = c.toLocalPoly * (L.toLocalPoly * (rest.map LinearCluster.toLocalPoly).prod) := by ring
                  _ = c.toLocalPoly * (MvPolynomial.C (MvPolynomial.C α) *
                        (rest'.map LinearCluster.toLocalPoly).prod) := by rw [hprod']
                  _ = MvPolynomial.C (MvPolynomial.C α) *
                        (c.toLocalPoly * (rest'.map LinearCluster.toLocalPoly).prod) := by ring
        obtain ⟨α, clusters', _, _, hlen', hpair', hprod'⟩ := hinsert clusters hpair
        refine ⟨b, MvPolynomial.C α * Z, clusters', ?_, ?_, hpair', ?_⟩
        · rw [List.length_cons]; omega
        · simpa using (MvPolynomial.isHomogeneous_C (Fin r) α).mul hZ
        · rw [List.map_cons, List.prod_cons, hprod, map_mul]
          calc L.toLocalPoly * (MvPolynomial.C Z * (clusters.map LinearCluster.toLocalPoly).prod)
              = MvPolynomial.C Z * (L.toLocalPoly * (clusters.map LinearCluster.toLocalPoly).prod) := by ring
            _ = MvPolynomial.C Z * (MvPolynomial.C (MvPolynomial.C α) *
                  (clusters'.map LinearCluster.toLocalPoly).prod) := by rw [hprod']
            _ = MvPolynomial.C (MvPolynomial.C α) * MvPolynomial.C Z *
                  (clusters'.map LinearCluster.toLocalPoly).prod := by ring
  obtain ⟨b, Z, clusters, hlen, hZ, hpair, hprod⟩ := hlist g.factors
  rw [g.length_eq] at hlen
  refine ⟨b, MvPolynomial.C g.scalar * Z, clusters, by omega, ?_, by omega, hpair, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin r) g.scalar).mul hZ
  · unfold LocalProdGate.toLocalPoly
    rw [hprod, map_mul, mul_assoc]

/-- Pairwise non-proportional clusters have pairwise relatively prime `z = 0` specializations. -/
theorem pairwise_isRelPrime_of_clusters {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (clusters : List (LinearCluster 𝕂 r n))
    (hpair : clusters.Pairwise (fun c₁ c₂ =>
      ¬ ∃ α : 𝕂, α ≠ 0 ∧ ∀ i, c₂.uForm.coeffs i = α * c₁.uForm.coeffs i)) :
    (clusters.map LinearCluster.toLocalPoly).Pairwise
      (fun Q₁ Q₂ => IsRelPrime (evalZZero Q₁) (evalZZero Q₂)) := by
  rw [List.pairwise_map]
  refine hpair.imp (fun {c₁ c₂} hnp => ?_)
  rw [c₁.evalZZero_toLocalPoly, c₂.evalZZero_toLocalPoly]
  exact ((LinForm.isRelPrime_toPoly c₁.uForm_ne c₂.uForm_ne hnp).pow_left).pow_right

end PNP.SS12BlackboxPIT
