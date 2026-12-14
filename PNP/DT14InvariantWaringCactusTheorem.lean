/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import PNP.DT14ApolarColonExactCore
import PNP.LandsbergExactMatMulRankCore

/-!
# Derksen–Teitler (2015) Main Invariant Waring and Cactus Rank Theorems

This module proves the main structural theorems of Section 1 and Section 3 of Harm Derksen and
Zach Teitler's *"Lower bound for ranks of invariant forms"*
(*Journal of Pure and Applied Algebra* **219**(12):5429–5441, 2015,
`doi:10.1016/j.jpaa.2015.05.025`, `arXiv:1409.0061`), together with pure-algebraic avoidance and
unipotent elementary-shear parameterizations of `SL_n` and `GL_n`:

1. **Pure-Algebra Artinian Coordinate Ring and CRT Avoidance Engine (`Section 1`):**
   - Given a homogeneous ideal `I` of `S = MvPolynomial σ K` with Hilbert function uniformly
     bounded by `r` and admitting a linear non-zerodivisor `η ∈ S_1`, proves Hilbert stabilization
     at some degree `t₀` (`dim (S / I)_t = r₀ ≤ r` for all `t ≥ t₀`), constructs the finite-
     dimensional commutative `K`-algebra `B = (S / I)[η⁻¹]_0` directly on `(S / I)_{t₀}`, and
     proves that any `L ∈ S_1` mapping to a unit in `B` is a non-zerodivisor on all of `S / I`.
   - Proves via the Chinese Remainder Theorem (`Ideal.pi_mkQ_surjective`) that every finite-
     dimensional commutative `K`-algebra `B` has at most `dim_K B` maximal ideals, yielding an
     explicit nonzero avoidance polynomial `P` for any Zariski-open polynomial family whose linear
     evaluations span `S_1` (zero scheme machinery, zero primary decomposition, zero algebraic
     closure).
2. **`GL(V)` Linear Actions, Contragredient Dual Action, and Equivariance (`Section 2`):**
   - Defines left linear substitutions `actForm g` (`X_i ↦ ∑ j, g_{j, i} X_j`) and contragredient
     dual substitutions `actDual gInv` (`X_i ↦ ∑ j, gInv_{i, j} X_j`), proving the exact
     equivariance identity `diffAction (actDual gInv Θ) (actForm g F) = actForm g (diffAction Θ F)`
     whenever `gInv * g = 1`, invariance of `W^⊥`, and equality of quotient lengths
     `dim (S / (W^⊥ + (actDual gInv ∂))) = dim (S / (W^⊥ + (∂)))`.
   - Proves the equivalence between orbit spanning (`span (orbit ∂) = S_1`) and `∂` lying in no
     proper invariant subspace.
3. **Section 3 Main Theorems and Section 1 Special Case (`Section 3`):**
   - **Theorem 3.1 (`theorem3_1_general_derivative`):** Existence of a nonempty Zariski-open
     subset `{t | eval t P ≠ 0} ⊆ V^*` on which `cr(W) ≥ dim Diff(W) - dim Diff(∂_t W)`.
   - **Theorem 3.3 (`theorem3_3_invariant_rank_bound`):** Main lower bound
     `r(W) ≥ sr(W) ≥ cr(W) ≥ dim Diff(W) - dim Diff(∂ W)` for every Zariski-open polynomially
     parameterized symmetry family preserving `W` whose dual orbit of `∂` spans `V^*` (plus an
     abstract finite-intersection group version).
   - **Remark 3.4 (`remark3_4_irreducible_rep`), Theorem 1.1 (`theorem1_1_irreducible_single_form`),
     Corollary 3.5 (`corollary3_5_semi_invariant`), and Corollary 3.6
     (`corollary3_6_leading_term_bound`):** Irreducible representation, semi-invariant single-form,
     and leading-coefficient lower bounds `r(F) ≥ sr(F) ≥ cr(F) ≥ dim Diff(F_k)`.
4. **Unipotent Elementary-Shear Parameterizations of `SL_n` and `GL_n` (`Section 4`):**
   - Constructs `elemShear`, `colShearMat`, `rowShearMat`, and `twoColShearMat`, proving explicit
     polynomial inverses, exact factorizations into products of elementary shears (`transvection`),
     and unit determinant `det = 1`.
-/

set_option autoImplicit false

namespace PNP.DT14InvariantWaringCactusTheorem

open scoped BigOperators
open MvPolynomial
open PNP.Shafiei12ApolarIdealCore
open PNP.LandsbergExactMatMulRankCore
open PNP.DT14ApolarColonExactCore

private theorem ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem infinite_of_charZero (K : Type*) [Field K] [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-! ## Section 1: Pure-Algebra Artinian Coordinate Ring and CRT Avoidance Engine -/

/-- Powers of a non-zerodivisor on `S / I` remain non-zerodivisors on `S / I`. -/
theorem isNonZeroDivisorOnQuot_pow {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} {η : MvPolynomial σ R}
    (hnzd : IsNonZeroDivisorOnQuot I η) (k : ℕ) :
    IsNonZeroDivisorOnQuot I (η ^ k) := by
  induction k with
  | zero =>
      intro f hf
      rwa [pow_zero, mul_one] at hf
  | succ k ih =>
      intro f hf
      rw [pow_succ, ← mul_assoc] at hf
      exact ih f (hnzd (f * η ^ k) hf)

/-- Homogeneous power `η ^ k` lies in `homogeneousSubmodule σ K k` when `η ∈ S_1`. -/
theorem pow_isHomogeneous_of_deg_one {σ R : Type*} [CommSemiring R]
    {η : MvPolynomial σ R} (hη : η.IsHomogeneous 1) (k : ℕ) :
    (η ^ k).IsHomogeneous k := by
  simpa using hη.pow k

/-- Graded multiplication map `homogQuot K I a → homogQuot K I b → homogQuot K I (a + b)`. -/
noncomputable def homogQuotMul {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {a b : ℕ}
    (x : homogQuot K I a) (y : homogQuot K I b) : homogQuot K I (a + b) :=
  Quotient.liftOn₂' x y
    (fun f g => Submodule.Quotient.mk (p := homogIdealPart K I (a + b))
      ⟨f.1 * g.1, ((MvPolynomial.mem_homogeneousSubmodule a f.1).mp f.2).mul
        ((MvPolynomial.mem_homogeneousSubmodule b g.1).mp g.2)⟩)
    (by
      intro f₁ g₁ f₂ g₂ hf hg
      have hf' : f₁.1 - f₂.1 ∈ I :=
        (Submodule.Quotient.eq (homogIdealPart K I a)).mp (Quotient.sound' hf)
      have hg' : g₁.1 - g₂.1 ∈ I :=
        (Submodule.Quotient.eq (homogIdealPart K I b)).mp (Quotient.sound' hg)
      rw [Submodule.Quotient.eq]
      change f₁.1 * g₁.1 - f₂.1 * g₂.1 ∈ I
      have heq : f₁.1 * g₁.1 - f₂.1 * g₂.1 = (f₁.1 - f₂.1) * g₁.1 + f₂.1 * (g₁.1 - g₂.1) := by
        ring
      rw [heq]
      exact I.add_mem (I.mul_mem_right g₁.1 hf') (I.mul_mem_left f₂.1 hg'))

/-- Evaluation of `homogQuotMul` on quotient classes. -/
@[simp] theorem homogQuotMul_mk {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {a b : ℕ}
    (f : MvPolynomial.homogeneousSubmodule σ K a)
    (g : MvPolynomial.homogeneousSubmodule σ K b) :
    homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (p := homogIdealPart K I (a + b))
        ⟨f.1 * g.1, ((MvPolynomial.mem_homogeneousSubmodule a f.1).mp f.2).mul
          ((MvPolynomial.mem_homogeneousSubmodule b g.1).mp g.2)⟩ := rfl

/-- Degree-shifting linear map `(S / I)_t →ₗ[K] (S / I)_{t + k}` given by multiplication by `η ^ k`. -/
noncomputable def mulPowMap {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (t k : ℕ) : homogQuot K I t →ₗ[K] homogQuot K I (t + k) :=
  Submodule.liftQ (homogIdealPart K I t)
    ((homogIdealPart K I (t + k)).mkQ.comp
      ({ toFun := fun f => ⟨f.1 * η ^ k,
            ((MvPolynomial.mem_homogeneousSubmodule t f.1).mp f.2).mul
              (pow_isHomogeneous_of_deg_one hη k)⟩
         map_add' := fun f g => Subtype.ext (add_mul f.1 g.1 (η ^ k))
         map_smul' := fun c f => Subtype.ext (by
           change (c • f.1) * η ^ k = c • (f.1 * η ^ k)
           exact smul_mul_assoc c f.1 (η ^ k)) } :
        MvPolynomial.homogeneousSubmodule σ K t →ₗ[K]
          MvPolynomial.homogeneousSubmodule σ K (t + k)))
    (by
      intro f hf
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := homogIdealPart K I (t + k)) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right (η ^ k) hf)

/-- Action of `mulPowMap` on a quotient class. -/
@[simp] theorem mulPowMap_mk {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (t k : ℕ) (f : MvPolynomial.homogeneousSubmodule σ K t) :
    mulPowMap K I hη t k (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (p := homogIdealPart K I (t + k))
        ⟨f.1 * η ^ k, ((MvPolynomial.mem_homogeneousSubmodule t f.1).mp f.2).mul
          (pow_isHomogeneous_of_deg_one hη k)⟩ := rfl

/-- When `η` is a non-zerodivisor on `S / I`, `mulPowMap K I hη t k` is injective. -/
theorem mulPowMap_injective {σ : Type*} (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ K)} {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (hnzd : IsNonZeroDivisorOnQuot I η) (t k : ℕ) :
    Function.Injective (mulPowMap K I hη t k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  change mulPowMap K I hη t k (Submodule.Quotient.mk f) = 0 at hx
  rw [mulPowMap_mk, Submodule.Quotient.mk_eq_zero] at hx
  change Submodule.Quotient.mk (p := homogIdealPart K I t) f = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact isNonZeroDivisorOnQuot_pow hnzd k f.1 hx

/-- Monotonicity of the Hilbert function `t ↦ dim (S / I)_t` in the presence of a linear
non-zerodivisor `η`. -/
theorem finrank_homogQuot_mono {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ K)} {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (hnzd : IsNonZeroDivisorOnQuot I η) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    Module.finrank K (homogQuot K I t₁) ≤ Module.finrank K (homogQuot K I t₂) := by
  have h := LinearMap.finrank_le_finrank_of_injective (mulPowMap_injective K hη hnzd t₁ (t₂ - t₁))
  rwa [Nat.add_sub_cancel' hle] at h

/-- **Hilbert Stabilization Lemma (`exists_hilbert_stabilization`):**
Any monotone bounded Hilbert function `t ↦ dim (S / I)_t ≤ r` stabilizes at some degree `t₀`:
for all `k : ℕ`, `mulPowMap K I hη t₀ k` is a `K`-linear bijection. -/
theorem exists_hilbert_stabilization {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ K)} {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (hnzd : IsNonZeroDivisorOnQuot I η) {r : ℕ}
    (hbound : ∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) :
    ∃ t₀ : ℕ, ∀ k : ℕ, Function.Bijective (mulPowMap K I hη t₀ k) := by
  classical
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun m =>
    ∃ t : ℕ, Module.finrank K (homogQuot K I t) = m
  have hne : S.Nonempty := ⟨Module.finrank K (homogQuot K I 0),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound 0)), ⟨0, rfl⟩⟩⟩
  let m₀ : ℕ := S.max' hne
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S hne
  obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp hm₀_mem).2
  refine ⟨t₀, fun k => ?_⟩
  have hinj := mulPowMap_injective K hη hnzd t₀ k
  have hdim : Module.finrank K (homogQuot K I t₀) = Module.finrank K (homogQuot K I (t₀ + k)) := by
    have hle1 : Module.finrank K (homogQuot K I t₀) ≤ Module.finrank K (homogQuot K I (t₀ + k)) :=
      finrank_homogQuot_mono K hη hnzd (Nat.le_add_right t₀ k)
    have hmem2 : Module.finrank K (homogQuot K I (t₀ + k)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound (t₀ + k))),
        ⟨t₀ + k, rfl⟩⟩
    have hle2 : Module.finrank K (homogQuot K I (t₀ + k)) ≤ m₀ := Finset.le_max' S _ hmem2
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Bijective degree-shift equivalence `(S / I)_{t₀} ≃ₗ[K] (S / I)_{t₀ + k}` at stabilization. -/
noncomputable def mulPowEquiv {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    {t₀ : ℕ} (hstab : ∀ k : ℕ, Function.Bijective (mulPowMap K I hη t₀ k)) (k : ℕ) :
    homogQuot K I t₀ ≃ₗ[K] homogQuot K I (t₀ + k) :=
  LinearEquiv.ofBijective (mulPowMap K I hη t₀ k) (hstab k)

/-- **Pure-Algebra Artinian Coordinate Ring `B = (S / I)[η⁻¹]_0`:**
Realized directly on the stabilized degree-`t₀` quotient `(S / I)_{t₀}` with identity `η^{t₀}`
and product `x ⋆ y = (mulPowEquiv t₀)⁻¹ (x * y)`. -/
structure ArtinianCoordRing {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1)
    (t₀ : ℕ) (hstab : ∀ k : ℕ, Function.Bijective (mulPowMap K I hη t₀ k)) where
  -- Underlying degree-`t₀` homogeneous quotient class.
  toQuot : homogQuot K I t₀

namespace ArtinianCoordRing

variable {σ : Type*} {K : Type*} [Field K]
  {I : Ideal (MvPolynomial σ K)} {η : MvPolynomial σ K} {hη : η.IsHomogeneous 1}
  {t₀ : ℕ} {hstab : ∀ k : ℕ, Function.Bijective (mulPowMap K I hη t₀ k)}

/-- Extensionality for `ArtinianCoordRing`. -/
@[ext] theorem ext {x y : ArtinianCoordRing K I hη t₀ hstab} (h : x.toQuot = y.toQuot) :
    x = y := by
  cases x; cases y; congr

/-- Extensionality via `mulPowMap K I hη t₀ k`. -/
theorem eq_of_mulPowMap_eq {x y : ArtinianCoordRing K I hη t₀ hstab} (k : ℕ)
    (h : mulPowMap K I hη t₀ k x.toQuot = mulPowMap K I hη t₀ k y.toQuot) : x = y :=
  ext ((hstab k).1 h)

noncomputable instance : Zero (ArtinianCoordRing K I hη t₀ hstab) := ⟨⟨0⟩⟩
noncomputable instance : Add (ArtinianCoordRing K I hη t₀ hstab) := ⟨fun x y => ⟨x.toQuot + y.toQuot⟩⟩
noncomputable instance : Neg (ArtinianCoordRing K I hη t₀ hstab) := ⟨fun x => ⟨-x.toQuot⟩⟩
noncomputable instance : Sub (ArtinianCoordRing K I hη t₀ hstab) := ⟨fun x y => ⟨x.toQuot - y.toQuot⟩⟩
noncomputable instance : SMul K (ArtinianCoordRing K I hη t₀ hstab) := ⟨fun c x => ⟨c • x.toQuot⟩⟩

/-- Projection `toQuot` maps `0` to `0`. -/
@[simp] theorem toQuot_zero : (0 : ArtinianCoordRing K I hη t₀ hstab).toQuot = 0 := rfl

/-- Projection `toQuot` respects addition. -/
@[simp] theorem toQuot_add (x y : ArtinianCoordRing K I hη t₀ hstab) :
    (x + y).toQuot = x.toQuot + y.toQuot := rfl

/-- Projection `toQuot` respects scalar multiplication. -/
@[simp] theorem toQuot_smul (c : K) (x : ArtinianCoordRing K I hη t₀ hstab) :
    (c • x).toQuot = c • x.toQuot := rfl

noncomputable instance : One (ArtinianCoordRing K I hη t₀ hstab) :=
  ⟨⟨Submodule.Quotient.mk (p := homogIdealPart K I t₀)
    ⟨η ^ t₀, pow_isHomogeneous_of_deg_one hη t₀⟩⟩⟩

noncomputable instance : Mul (ArtinianCoordRing K I hη t₀ hstab) :=
  ⟨fun x y => ⟨(mulPowEquiv K I hη hstab t₀).symm (homogQuotMul K I x.toQuot y.toQuot)⟩⟩

/-- Characteristic equation of multiplication in `ArtinianCoordRing`:
`mulPowMap t₀ t₀ (x * y).toQuot = homogQuotMul x.toQuot y.toQuot`. -/
theorem mulPowMap_mul (x y : ArtinianCoordRing K I hη t₀ hstab) :
    mulPowMap K I hη t₀ t₀ (x * y).toQuot = homogQuotMul K I x.toQuot y.toQuot :=
  (mulPowEquiv K I hη hstab t₀).apply_symm_apply (homogQuotMul K I x.toQuot y.toQuot)

/-- `homogQuotMul` distributes over addition on the left. -/
theorem homogQuotMul_add_left {a b : ℕ} (x₁ x₂ : homogQuot K I a) (y : homogQuot K I b) :
    homogQuotMul K I (x₁ + x₂) y = homogQuotMul K I x₁ y + homogQuotMul K I x₂ y := by
  obtain ⟨f₁, rfl⟩ := Submodule.mkQ_surjective _ x₁
  obtain ⟨f₂, rfl⟩ := Submodule.mkQ_surjective _ x₂
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
  change homogQuotMul K I (Submodule.Quotient.mk (f₁ + f₂)) (Submodule.Quotient.mk g) =
    homogQuotMul K I (Submodule.Quotient.mk f₁) (Submodule.Quotient.mk g) +
      homogQuotMul K I (Submodule.Quotient.mk f₂) (Submodule.Quotient.mk g)
  rw [homogQuotMul_mk, homogQuotMul_mk, homogQuotMul_mk]
  change Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _ =
    Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _
  congr 1; apply Subtype.ext; exact add_mul f₁.1 f₂.1 g.1

/-- `homogQuotMul` distributes over addition on the right. -/
theorem homogQuotMul_add_right {a b : ℕ} (x : homogQuot K I a) (y₁ y₂ : homogQuot K I b) :
    homogQuotMul K I x (y₁ + y₂) = homogQuotMul K I x y₁ + homogQuotMul K I x y₂ := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨g₁, rfl⟩ := Submodule.mkQ_surjective _ y₁
  obtain ⟨g₂, rfl⟩ := Submodule.mkQ_surjective _ y₂
  change homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk (g₁ + g₂)) =
    homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g₁) +
      homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g₂)
  rw [homogQuotMul_mk, homogQuotMul_mk, homogQuotMul_mk]
  change Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _ =
    Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _
  congr 1; apply Subtype.ext; exact mul_add f.1 g₁.1 g₂.1

/-- `homogQuotMul` is commutative at equal degrees. -/
theorem homogQuotMul_comm_same {a : ℕ} (x y : homogQuot K I a) :
    homogQuotMul K I x y = homogQuotMul K I y x := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
  change homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
    homogQuotMul K I (Submodule.Quotient.mk g) (Submodule.Quotient.mk f)
  rw [homogQuotMul_mk, homogQuotMul_mk]
  congr 1; apply Subtype.ext; exact mul_comm f.1 g.1

/-- `homogQuotMul` respects scalar multiplication on the left. -/
theorem homogQuotMul_smul_left {a b : ℕ} (c : K) (x : homogQuot K I a) (y : homogQuot K I b) :
    homogQuotMul K I (c • x) y = c • homogQuotMul K I x y := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
  change homogQuotMul K I (Submodule.Quotient.mk (c • f)) (Submodule.Quotient.mk g) =
    c • homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)
  rw [homogQuotMul_mk, homogQuotMul_mk]
  change Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _ =
    Submodule.Quotient.mk (p := homogIdealPart K I (a + b)) _
  congr 1; apply Subtype.ext
  change (c • f.1) * g.1 = c • (f.1 * g.1)
  exact smul_mul_assoc c f.1 g.1

/-- Composing `mulPowMap` across `t₀ → t₀ + t₀ → t₀ + t₀ + t₀`. -/
theorem mulPowMap_comp_same (x : homogQuot K I t₀) :
    mulPowMap K I hη (t₀ + t₀) t₀ (mulPowMap K I hη t₀ t₀ x) =
      homogQuotMul K I (homogQuotMul K I x (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot)
        (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  change mulPowMap K I hη (t₀ + t₀) t₀ (mulPowMap K I hη t₀ t₀ (Submodule.Quotient.mk f)) = _
  rw [mulPowMap_mk, mulPowMap_mk]
  rfl

/-- `mulPowMap` commutes with `homogQuotMul` on either factor. -/
theorem mulPowMap_homogQuotMul_left (x y : homogQuot K I t₀) :
    mulPowMap K I hη (t₀ + t₀) t₀ (homogQuotMul K I x y) =
      homogQuotMul K I (mulPowMap K I hη t₀ t₀ x) y := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
  change mulPowMap K I hη (t₀ + t₀) t₀
    (homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)) =
    homogQuotMul K I (mulPowMap K I hη t₀ t₀ (Submodule.Quotient.mk f)) (Submodule.Quotient.mk g)
  rw [homogQuotMul_mk, mulPowMap_mk, mulPowMap_mk, homogQuotMul_mk]
  congr 1; apply Subtype.ext; ring

/-- `mulPowMap` commutes with `homogQuotMul` on the right factor. -/
theorem mulPowMap_homogQuotMul_right (x y : homogQuot K I t₀) :
    mulPowMap K I hη (t₀ + t₀) t₀ (homogQuotMul K I x y) =
      homogQuotMul K I (mulPowMap K I hη t₀ t₀ y) x := by
  rw [homogQuotMul_comm_same x y]
  exact mulPowMap_homogQuotMul_left y x

-- `ArtinianCoordRing` forms an additive commutative group.
noncomputable instance : AddCommGroup (ArtinianCoordRing K I hη t₀ hstab) where
  add_assoc x y z := ext (add_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := ext (zero_add x.toQuot)
  add_zero x := ext (add_zero x.toQuot)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ext (neg_add_cancel x.toQuot)
  add_comm x y := ext (add_comm x.toQuot y.toQuot)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toQuot y.toQuot)

-- `ArtinianCoordRing` is a `K`-vector space linearly equivalent to `(S / I)_{t₀}`.
noncomputable instance : Module K (ArtinianCoordRing K I hη t₀ hstab) where
  one_smul x := ext (one_smul K x.toQuot)
  mul_smul a b x := ext (mul_smul a b x.toQuot)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.toQuot y.toQuot)
  add_smul a b x := ext (add_smul a b x.toQuot)
  zero_smul x := ext (zero_smul K x.toQuot)

/-- Linear equivalence `ArtinianCoordRing ≃ₗ[K] homogQuot K I t₀`. -/
noncomputable def toQuotEquiv :
    ArtinianCoordRing K I hη t₀ hstab ≃ₗ[K] homogQuot K I t₀ where
  toFun := toQuot
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ArtinianCoordRing` is finite-dimensional over `K`. -/
instance [Fintype σ] [DecidableEq σ] : Module.Finite K (ArtinianCoordRing K I hη t₀ hstab) :=
  Module.Finite.equiv (toQuotEquiv (K := K) (I := I) (hη := hη) (t₀ := t₀) (hstab := hstab)).symm

/-- `CommRing` structure on `ArtinianCoordRing` (requiring `hnzd` for double-shift cancellation). -/
@[instance_reducible]
noncomputable def commRingOfNzd (hnzd : IsNonZeroDivisorOnQuot I η) :
    CommRing (ArtinianCoordRing K I hη t₀ hstab) where
  mul_assoc x y z := by
    apply eq_of_mulPowMap_eq t₀
    apply mulPowMap_injective K hη hnzd (t₀ + t₀) t₀
    rw [mulPowMap_mul, mulPowMap_homogQuotMul_left, mulPowMap_mul]
    rw [mulPowMap_mul, mulPowMap_homogQuotMul_right, mulPowMap_mul]
    obtain ⟨fx, hfx⟩ := Submodule.mkQ_surjective _ x.toQuot
    obtain ⟨fy, hfy⟩ := Submodule.mkQ_surjective _ y.toQuot
    obtain ⟨fz, hfz⟩ := Submodule.mkQ_surjective _ z.toQuot
    rw [← hfx, ← hfy, ← hfz]
    change homogQuotMul K I
        (homogQuotMul K I (Submodule.Quotient.mk fx) (Submodule.Quotient.mk fy))
        (Submodule.Quotient.mk fz) =
      homogQuotMul K I
        (homogQuotMul K I (Submodule.Quotient.mk fy) (Submodule.Quotient.mk fz))
        (Submodule.Quotient.mk fx)
    rw [homogQuotMul_mk, homogQuotMul_mk, homogQuotMul_mk, homogQuotMul_mk]
    congr 1; apply Subtype.ext; ring
  one_mul x := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, homogQuotMul_comm_same]
    obtain ⟨fx, hfx⟩ := Submodule.mkQ_surjective _ x.toQuot
    rw [← hfx]
    rfl
  mul_one x := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul]
    obtain ⟨fx, hfx⟩ := Submodule.mkQ_surjective _ x.toQuot
    rw [← hfx]
    rfl
  mul_comm x y := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, mulPowMap_mul, homogQuotMul_comm_same]
  left_distrib x y z := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, toQuot_add, toQuot_add, map_add, mulPowMap_mul, mulPowMap_mul]
    exact homogQuotMul_add_right x.toQuot y.toQuot z.toQuot
  right_distrib x y z := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, toQuot_add, toQuot_add, map_add, mulPowMap_mul, mulPowMap_mul]
    exact homogQuotMul_add_left x.toQuot y.toQuot z.toQuot
  zero_mul x := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, toQuot_zero, map_zero]
    rw [← zero_smul K (0 : homogQuot K I t₀), homogQuotMul_smul_left, zero_smul]
  mul_zero x := by
    apply eq_of_mulPowMap_eq t₀
    rw [mulPowMap_mul, toQuot_zero, map_zero, homogQuotMul_comm_same]
    rw [← zero_smul K (0 : homogQuot K I t₀), homogQuotMul_smul_left, zero_smul]

/-- `K`-algebra structure on `ArtinianCoordRing` compatible with its `K`-module structure. -/
@[instance_reducible]
noncomputable def algebraOfNzd (hnzd : IsNonZeroDivisorOnQuot I η) :
    @Algebra K (ArtinianCoordRing K I hη t₀ hstab) _
      (commRingOfNzd hnzd).toSemiring := by
  letI : CommRing (ArtinianCoordRing K I hη t₀ hstab) := commRingOfNzd hnzd
  exact Algebra.ofModule
    (fun c x y => by
      apply eq_of_mulPowMap_eq t₀
      rw [mulPowMap_mul, toQuot_smul, toQuot_smul, map_smul, mulPowMap_mul]
      exact homogQuotMul_smul_left c x.toQuot y.toQuot)
    (fun c x y => by
      apply eq_of_mulPowMap_eq t₀
      rw [mulPowMap_mul, toQuot_smul, toQuot_smul, map_smul, mulPowMap_mul,
        homogQuotMul_comm_same x.toQuot, homogQuotMul_smul_left c y.toQuot x.toQuot,
        homogQuotMul_comm_same y.toQuot])

/-- Canonical `K`-linear map `S_1 →ₗ[K] B` sending a linear form `L` to `L / η` in `B`. -/
noncomputable def linToArtinian :
    MvPolynomial.homogeneousSubmodule σ K 1 →ₗ[K] ArtinianCoordRing K I hη t₀ hstab where
  toFun L :=
    ⟨(mulPowEquiv K I hη hstab 1).symm
      (homogQuotMul K I (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot
        (Submodule.Quotient.mk L))⟩
  map_add' L₁ L₂ := by
    apply eq_of_mulPowMap_eq 1
    rw [toQuot_add, map_add]
    change (mulPowEquiv K I hη hstab 1) ((mulPowEquiv K I hη hstab 1).symm _) =
      (mulPowEquiv K I hη hstab 1) ((mulPowEquiv K I hη hstab 1).symm _) +
        (mulPowEquiv K I hη hstab 1) ((mulPowEquiv K I hη hstab 1).symm _)
    rw [(mulPowEquiv K I hη hstab 1).apply_symm_apply,
      (mulPowEquiv K I hη hstab 1).apply_symm_apply,
      (mulPowEquiv K I hη hstab 1).apply_symm_apply]
    exact homogQuotMul_add_right _ (Submodule.Quotient.mk L₁) (Submodule.Quotient.mk L₂)
  map_smul' c L := by
    apply eq_of_mulPowMap_eq 1
    rw [RingHom.id_apply, toQuot_smul, map_smul]
    change (mulPowEquiv K I hη hstab 1) ((mulPowEquiv K I hη hstab 1).symm _) =
      c • (mulPowEquiv K I hη hstab 1) ((mulPowEquiv K I hη hstab 1).symm _)
    rw [(mulPowEquiv K I hη hstab 1).apply_symm_apply,
      (mulPowEquiv K I hη hstab 1).apply_symm_apply]
    obtain ⟨f, hf⟩ := Submodule.mkQ_surjective _ (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot
    rw [← hf]
    change homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk (c • L)) =
      c • homogQuotMul K I (Submodule.Quotient.mk f) (Submodule.Quotient.mk L)
    rw [homogQuotMul_mk, homogQuotMul_mk]
    change Submodule.Quotient.mk (p := homogIdealPart K I (t₀ + 1)) _ =
      Submodule.Quotient.mk (p := homogIdealPart K I (t₀ + 1)) _
    congr 1; apply Subtype.ext
    change f.1 * (c • L.1) = c • (f.1 * L.1)
    exact mul_smul_comm c f.1 L.1

/-- Defining equation of `linToArtinian L`: `mulPowMap t₀ 1 (linToArtinian L).toQuot = mk (η^t₀ * L)`. -/
theorem mulPowMap_linToArtinian (L : MvPolynomial.homogeneousSubmodule σ K 1) :
    mulPowMap K I hη t₀ 1 (linToArtinian (hstab := hstab) L).toQuot =
      homogQuotMul K I (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot (Submodule.Quotient.mk L) :=
  (mulPowEquiv K I hη hstab 1).apply_symm_apply _

/-- `linToArtinian` maps the regular linear form `η` to `1` in `B`. -/
theorem linToArtinian_eta :
    linToArtinian (hstab := hstab) ⟨η, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr hη⟩ = 1 := by
  apply eq_of_mulPowMap_eq 1
  rw [mulPowMap_linToArtinian]
  change homogQuotMul K I (Submodule.Quotient.mk _) (Submodule.Quotient.mk _) =
    mulPowMap K I hη t₀ 1 (Submodule.Quotient.mk _)
  rw [homogQuotMul_mk, mulPowMap_mk]
  congr 1; apply Subtype.ext; change η ^ t₀ * η = η ^ t₀ * η ^ 1; rw [pow_one]

/-- **Unit-Implies-Non-Zerodivisor Theorem (`isNonZeroDivisor_of_isUnit_linToArtinian`):**
If `linToArtinian L` is a unit in `B = (S / I)[η⁻¹]_0`, then `L` is a non-zerodivisor on the
entire quotient ring `S / I`. -/
theorem isNonZeroDivisor_of_isUnit_linToArtinian (hnzd : IsNonZeroDivisorOnQuot I η)
    (L : MvPolynomial.homogeneousSubmodule σ K 1)
    (hunit : @IsUnit _ (commRingOfNzd hnzd).toMonoid (linToArtinian (hstab := hstab) L)) :
    IsNonZeroDivisorOnQuot I L.1 := by
  let _ : CommRing (ArtinianCoordRing K I hη t₀ hstab) := commRingOfNzd hnzd
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ u.toQuot
  obtain ⟨q, hq⟩ := Submodule.mkQ_surjective _ (linToArtinian (hstab := hstab) L).toQuot
  have hq_rel : q.1 * η - η ^ t₀ * L.1 ∈ I := by
    have h1 := mulPowMap_linToArtinian (hstab := hstab) L
    rw [← hq] at h1
    change mulPowMap K I hη t₀ 1 (Submodule.Quotient.mk q) =
      homogQuotMul K I (Submodule.Quotient.mk _) (Submodule.Quotient.mk L) at h1
    rw [mulPowMap_mk, homogQuotMul_mk, Submodule.Quotient.eq] at h1
    have h1' : q.1 * η ^ 1 - η ^ t₀ * L.1 ∈ I := h1
    rwa [pow_one] at h1'
  have hpq_rel : p.1 * q.1 - η ^ t₀ * η ^ t₀ ∈ I := by
    have h2 : mulPowMap K I hη t₀ t₀ (u * linToArtinian (hstab := hstab) L).toQuot =
        mulPowMap K I hη t₀ t₀ (1 : ArtinianCoordRing K I hη t₀ hstab).toQuot :=
      congrArg (fun z : ArtinianCoordRing K I hη t₀ hstab => mulPowMap K I hη t₀ t₀ z.toQuot) hu
    rw [mulPowMap_mul, ← hp, ← hq] at h2
    change homogQuotMul K I (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
      mulPowMap K I hη t₀ t₀ (Submodule.Quotient.mk _) at h2
    rw [homogQuotMul_mk, mulPowMap_mk, Submodule.Quotient.eq] at h2
    exact h2
  have hpL : p.1 * L.1 - η ^ (t₀ + 1) ∈ I := by
    apply isNonZeroDivisorOnQuot_pow hnzd t₀
    have heq : (p.1 * L.1 - η ^ (t₀ + 1)) * η ^ t₀ =
        η * (p.1 * q.1 - η ^ t₀ * η ^ t₀) - p.1 * (q.1 * η - η ^ t₀ * L.1) := by
      rw [pow_succ]; ring
    rw [heq]
    exact I.sub_mem (I.mul_mem_left η hpq_rel) (I.mul_mem_left p.1 hq_rel)
  intro f hf
  apply isNonZeroDivisorOnQuot_pow hnzd (t₀ + 1)
  have heq : f * η ^ (t₀ + 1) = p.1 * (f * L.1) - f * (p.1 * L.1 - η ^ (t₀ + 1)) := by ring
  rw [heq]
  exact I.sub_mem (I.mul_mem_left p.1 hf) (I.mul_mem_left f hpL)

end ArtinianCoordRing

/-- **CRT Maximal-Ideal Finiteness Theorem (`finite_maximal_ideals_of_finite_algebra`):**
Every finite-dimensional commutative `K`-algebra `B` has at most `Module.finrank K B` maximal
ideals. -/
theorem finite_maximal_ideals_of_finite_algebra (K B : Type*) [Field K] [CommRing B]
    [Algebra K B] [Module.Finite K B] :
    ∃ M : Finset (Ideal B),
      M.card ≤ Module.finrank K B ∧ ∀ 𝔪 : Ideal B, 𝔪.IsMaximal ↔ 𝔪 ∈ M := by
  classical
  have hcard_le : ∀ M : Finset (Ideal B), (∀ 𝔪 ∈ M, 𝔪.IsMaximal) →
      M.card ≤ Module.finrank K B := by
    intro M hM
    let f : M → Ideal B := Subtype.val
    have hpair : Pairwise fun i j => IsCoprime (f i) (f j) := by
      intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hM i.1 i.2).coprime_of_ne (hM j.1 j.2) hne)
    let π : B →ₗ[K] (i : M) → (B ⧸ f i) :=
      LinearMap.pi fun i : M => (Ideal.Quotient.mkₐ K (f i)).toLinearMap
    have hsurj : Function.Surjective π := by
      intro y
      obtain ⟨b, hb⟩ := Ideal.pi_quotient_surjective hpair y
      exact ⟨b, funext hb⟩
    have hfin_i : ∀ i : M, Module.Finite K (B ⧸ f i) := fun i =>
      Module.Finite.of_surjective (f := (Ideal.Quotient.mkₐ K (f i)).toLinearMap)
        Ideal.Quotient.mk_surjective
    have hfree_i : ∀ i : M, Module.Free K (B ⧸ f i) := fun _ =>
      Module.Free.of_divisionRing K _
    have hpos_i : ∀ i : M, 1 ≤ Module.finrank K (B ⧸ f i) := by
      intro i
      have : Nontrivial (B ⧸ f i) :=
        ⟨⟨0, 1, fun h => (hM i.1 i.2).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h.symm) isUnit_one)⟩⟩
      exact Module.finrank_pos
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_pi_fintype] at hle
    calc
      M.card = ∑ _i : M, 1 := by simp
      _ ≤ ∑ i : M, Module.finrank K (B ⧸ f i) := Finset.sum_le_sum fun i _ => hpos_i i
      _ ≤ Module.finrank K B := hle
  have hfin : ({ 𝔪 : Ideal B | 𝔪.IsMaximal }).Finite := by
    by_contra hinf
    obtain ⟨M, hMsub, hMcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Module.finrank K B + 1)
    have hle := hcard_le M (fun 𝔪 h𝔪 => hMsub h𝔪)
    omega
  exact ⟨hfin.toFinset, hcard_le hfin.toFinset (fun 𝔪 h𝔪 => hfin.mem_toFinset.mp h𝔪),
    fun 𝔪 => hfin.mem_toFinset.symm⟩

/-- Every element of a commutative ring avoiding all maximal ideals is a unit. -/
theorem isUnit_of_forall_notMem_maximal {B : Type*} [CommRing B] {b : B}
    (h : ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → b ∉ 𝔪) : IsUnit b := by
  by_contra hnu
  have hne : Ideal.span ({b} : Set B) ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    rcases htop with ⟨u, hu⟩
    exact hnu (isUnit_iff_exists_inv.mpr ⟨u, hu.symm⟩)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (Ideal.span {b}) hne
  exact h 𝔪 h𝔪 (hle (Ideal.subset_span rfl))

/-- **Pure-Algebra Polynomial Avoidance Theorem (`exists_avoidance_poly_for_ideal`):**
Over any infinite field `K`, given a homogeneous ideal `I` with uniformly bounded Hilbert function
`dim (S / I)_t ≤ r` and linear non-zerodivisor `η ∈ S_1`, and any Zariski-open polynomial family
`(Q ≠ 0, c : σ → MvPolynomial τ K)` whose evaluated linear forms `{linForm (eval t ∘ c) | eval t Q ≠ 0}`
span `S_1`, there exists a nonzero polynomial `P : MvPolynomial τ K` such that every `t` with
`eval t P ≠ 0` satisfies `eval t Q ≠ 0` and yields a non-zerodivisor `linForm (eval t ∘ c)` on `S / I`. -/
theorem exists_avoidance_poly_for_ideal {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K]
    {I : Ideal (MvPolynomial σ K)} {r : ℕ}
    (hbound : ∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r)
    {η : MvPolynomial σ K} (hη : η.IsHomogeneous 1) (hnzd : IsNonZeroDivisorOnQuot I η)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0) (c : σ → MvPolynomial τ K)
    (hspan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤) :
    ∃ P : MvPolynomial τ K, P ≠ 0 ∧
      ∀ t : τ → K, MvPolynomial.eval t P ≠ 0 →
        MvPolynomial.eval t Q ≠ 0 ∧
          IsNonZeroDivisorOnQuot I (linForm (fun i => MvPolynomial.eval t (c i))) := by
  classical
  obtain ⟨t₀, hstab⟩ := exists_hilbert_stabilization K hη hnzd hbound
  let B := ArtinianCoordRing K I hη t₀ hstab
  let _ : CommRing B := ArtinianCoordRing.commRingOfNzd hnzd
  let _ : Algebra K B := ArtinianCoordRing.algebraOfNzd hnzd
  obtain ⟨M, _, hM⟩ := finite_maximal_ideals_of_finite_algebra K B
  -- For each maximal ideal `𝔪 ∈ M`, pick a nonzero `K`-linear functional vanishing on `𝔪`
  -- and non-vanishing on `linToArtinian (linForm (eval t_𝔪 ∘ c))` for some `t_𝔪`.
  have hpoly : ∀ 𝔪 ∈ M, ∃ Pₘ : MvPolynomial τ K, Pₘ ≠ 0 ∧
      ∀ t : τ → K, MvPolynomial.eval t Pₘ ≠ 0 →
        ArtinianCoordRing.linToArtinian (hstab := hstab)
          ⟨linForm (fun i => MvPolynomial.eval t (c i)),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ ∉ 𝔪 := by
    intro 𝔪 h𝔪M
    have h𝔪 : 𝔪.IsMaximal := (hM 𝔪).mpr h𝔪M
    let qMap : B →ₗ[K] (B ⧸ 𝔪) := (Ideal.Quotient.mkₐ K 𝔪).toLinearMap
    let ψ : MvPolynomial.homogeneousSubmodule σ K 1 →ₗ[K] (B ⧸ 𝔪) :=
      qMap.comp (ArtinianCoordRing.linToArtinian (hstab := hstab))
    have hψ_ne : ψ ⟨η, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr hη⟩ ≠ 0 := by
      dsimp only [ψ, qMap]
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        ArtinianCoordRing.linToArtinian_eta]
      intro h0
      have h1 : (1 : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
    have hex_t : ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
        ψ ⟨linForm (fun i => MvPolynomial.eval t (c i)),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hker : (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule σ K 1)) ≤ LinearMap.ker ψ := by
        rw [← hspan, Submodule.span_le]
        rintro L ⟨t, htQ, hLt⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hLeq : L = ⟨linForm (fun i => MvPolynomial.eval t (c i)),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ :=
          Subtype.ext hLt
        rw [hLeq]
        exact hall t htQ
      exact hψ_ne (LinearMap.mem_ker.mp (hker trivial))
    obtain ⟨tₘ, _, htₘ⟩ := hex_t
    let vₘ : B ⧸ 𝔪 := ψ ⟨linForm (fun i => MvPolynomial.eval tₘ (c i)),
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩
    have hvₘ_ne : vₘ ≠ 0 := htₘ
    have hbot_lt : (⊥ : Submodule K (B ⧸ 𝔪)) < Submodule.span K {vₘ} := by
      rw [lt_iff_le_and_ne]
      refine ⟨bot_le, fun h => hvₘ_ne ?_⟩
      have hmem : vₘ ∈ (⊥ : Submodule K (B ⧸ 𝔪)) := by
        rw [h]; exact Submodule.subset_span rfl
      exact (Submodule.mem_bot K).mp hmem
    obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl (Submodule.span K {vₘ})
    let α₀ : Submodule.span K ({vₘ} : Set (B ⧸ 𝔪)) →ₗ[K] K :=
      LinearMap.toSpanSingleton K (B ⧸ 𝔪) vₘ |> fun _ =>
      (LinearEquiv.ofBijective
        ({ toFun := fun k : K => ⟨k • vₘ, Submodule.smul_mem _ k (Submodule.subset_span rfl)⟩
           map_add' := fun a b => Subtype.ext (add_smul a b vₘ)
           map_smul' := fun a b => Subtype.ext (mul_smul a b vₘ) } :
          K →ₗ[K] Submodule.span K ({vₘ} : Set (B ⧸ 𝔪)))
        ⟨fun a b hab => by
            have h1 : a • vₘ = b • vₘ := congrArg Subtype.val hab
            have h2 : (a - b) • vₘ = 0 := by rw [sub_smul, h1, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hvₘ_ne),
          fun y => by
            rcases Submodule.mem_span_singleton.mp y.2 with ⟨k, hk⟩
            exact ⟨k, Subtype.ext hk⟩⟩).symm.toLinearMap
    let α : (B ⧸ 𝔪) →ₗ[K] K := α₀.comp (Submodule.projectionOnto (Submodule.span K {vₘ}) Q' hQ')
    have hα_vₘ : α vₘ = 1 := by
      dsimp only [α]
      rw [LinearMap.comp_apply]
      have hproj : Submodule.projectionOnto (Submodule.span K {vₘ}) Q' hQ' vₘ =
          ⟨vₘ, Submodule.subset_span rfl⟩ :=
        Submodule.projectionOnto_apply_left hQ' ⟨vₘ, Submodule.subset_span rfl⟩
      rw [hproj]
      have h1 : (⟨vₘ, Submodule.subset_span rfl⟩ : Submodule.span K ({vₘ} : Set (B ⧸ 𝔪))) =
          ⟨(1 : K) • vₘ, Submodule.smul_mem _ 1 (Submodule.subset_span rfl)⟩ := by
        apply Subtype.ext; exact (one_smul K vₘ).symm
      rw [h1]
      exact LinearEquiv.symm_apply_apply _ (1 : K)
    let xBasis : σ → MvPolynomial.homogeneousSubmodule σ K 1 :=
      fun i => ⟨X i, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K i)⟩
    let Pₘ : MvPolynomial τ K := ∑ i : σ, α (ψ (xBasis i)) • c i
    have heval_Pₘ : ∀ t : τ → K,
        MvPolynomial.eval t Pₘ =
          α (ψ ⟨linForm (fun i => MvPolynomial.eval t (c i)),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩) := by
      intro t
      have hdecomp : (⟨linForm (fun i => MvPolynomial.eval t (c i)),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ :
          MvPolynomial.homogeneousSubmodule σ K 1) =
          ∑ i : σ, (MvPolynomial.eval t (c i)) • xBasis i := by
        apply Subtype.ext
        change linForm (fun i => MvPolynomial.eval t (c i)) =
          (∑ i : σ, (MvPolynomial.eval t (c i)) • xBasis i).1
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hdecomp, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C, map_smul, map_smul, smul_eq_mul,
        mul_comm]
    refine ⟨Pₘ, ?_, ?_⟩
    · intro h0
      have := heval_Pₘ tₘ
      rw [h0, map_zero] at this
      change (0 : K) = α vₘ at this
      rw [hα_vₘ] at this
      exact zero_ne_one this
    · intro t ht hmem
      apply ht
      rw [heval_Pₘ t]
      have h0 : ψ ⟨linForm (fun i => MvPolynomial.eval t (c i)),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [h0, map_zero]
  choose Pf hPf using hpoly
  let P : MvPolynomial τ K := Q * ∏ 𝔪 ∈ M.attach, Pf 𝔪.1 𝔪.2
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr fun 𝔪 _ => (hPf 𝔪.1 𝔪.2).1)
  refine ⟨P, hP_ne, fun t ht => ?_⟩
  rw [map_mul, map_prod] at ht
  have htQ : MvPolynomial.eval t Q ≠ 0 := left_ne_zero_of_mul ht
  have htProd : ∏ 𝔪 ∈ M.attach, MvPolynomial.eval t (Pf 𝔪.1 𝔪.2) ≠ 0 := right_ne_zero_of_mul ht
  refine ⟨htQ, ?_⟩
  refine ArtinianCoordRing.isNonZeroDivisor_of_isUnit_linToArtinian (hη := hη) (t₀ := t₀)
    (hstab := hstab) hnzd
    ⟨linForm (fun i => MvPolynomial.eval t (c i)),
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ ?_
  refine isUnit_of_forall_notMem_maximal fun 𝔪 h𝔪 => ?_
  have h𝔪M : 𝔪 ∈ M := (hM 𝔪).mp h𝔪
  have hne := Finset.prod_ne_zero_iff.mp htProd ⟨𝔪, h𝔪M⟩ (Finset.mem_attach M ⟨𝔪, h𝔪M⟩)
  exact (hPf 𝔪 h𝔪M).2 t hne

/-! ## Section 2: `GL(V)` Linear Actions, Contragredient Dual Action, and Equivariance -/

/-- Left linear substitution action `actForm g : S(V) →ₐ[K] S(V)` sending
`X i ↦ ∑ j, g j i • X j`. -/
noncomputable def actForm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (g : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i => ∑ j : σ, g j i • X j

/-- Contragredient left dual action `actDual gInv : S(V^*) →ₐ[K] S(V^*)` sending
`X i ↦ ∑ j, gInv i j • X j` (`actForm gInv.transpose`). -/
noncomputable def actDual {σ R : Type*} [Fintype σ] [CommSemiring R]
    (gInv : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  actForm gInv.transpose

/-- `actForm g (X i) = ∑ j, g j i • X j`. -/
@[simp] theorem actForm_X {σ R : Type*} [Fintype σ] [CommSemiring R]
    (g : Matrix σ σ R) (i : σ) :
    actForm g (X i) = ∑ j : σ, g j i • X j := by
  simp [actForm]

/-- `actDual gInv (X i) = ∑ j, gInv i j • X j`. -/
@[simp] theorem actDual_X {σ R : Type*} [Fintype σ] [CommSemiring R]
    (gInv : Matrix σ σ R) (i : σ) :
    actDual gInv (X i) = ∑ j : σ, gInv i j • X j := by
  simp [actDual, actForm, Matrix.transpose_apply]

/-- `actForm 1 = id`. -/
@[simp] theorem actForm_one {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] :
    actForm (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [actForm_X, AlgHom.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Left-action composition law: `actForm g (actForm h F) = actForm (g * h) F`. -/
theorem actForm_comp {σ R : Type*} [Fintype σ] [CommSemiring R]
    (g h : Matrix σ σ R) :
    (actForm g).comp (actForm h) = actForm (g * h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, actForm_X, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- Pointwise left-action law `actForm g (actForm h F) = actForm (g * h) F`. -/
theorem actForm_actForm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (g h : Matrix σ σ R) (F : MvPolynomial σ R) :
    actForm g (actForm h F) = actForm (g * h) F :=
  AlgHom.congr_fun (actForm_comp g h) F

/-- `actForm g` preserves homogeneity of every degree `d`. -/
theorem actForm_isHomogeneous {σ R : Type*} [Fintype σ] [CommSemiring R]
    (g : Matrix σ σ R) {d : ℕ} {F : MvPolynomial σ R} (hF : F.IsHomogeneous d) :
    (actForm g F).IsHomogeneous d := by
  classical
  have hlin : ∀ i : σ, (actForm g (X i)).IsHomogeneous 1 := fun i => by
    rw [actForm_X]
    exact linForm_isHomogeneous (fun j => g j i)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hdeg : μ.degree = d := (weight_one_eq_degree μ).symm.trans (hF (MvPolynomial.mem_support_iff.mp hμ))
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq]
  have hprod : (actForm g (∏ i ∈ μ.support, X i ^ μ i)).IsHomogeneous d := by
    rw [map_prod, ← hdeg]
    simp_rw [map_pow]
    change (∏ i ∈ μ.support, (actForm g (X i)) ^ μ i).IsHomogeneous (∑ i ∈ μ.support, μ i)
    have hgen : ∀ s : Finset σ,
        (∏ i ∈ s, (actForm g (X i)) ^ μ i).IsHomogeneous (∑ i ∈ s, μ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact MvPolynomial.isHomogeneous_one σ R
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hp : ((actForm g (X a)) ^ μ a).IsHomogeneous (μ a) := by
            simpa using (hlin a).pow (μ a)
          exact hp.mul ih
    exact hgen μ.support
  have hC := (MvPolynomial.isHomogeneous_C σ (F.coeff μ)).mul hprod
  rwa [zero_add] at hC

/-- Leibniz product rule for linear differential operators `diffAction (linForm v)`. -/
theorem diffAction_linForm_mul {σ R : Type*} [Fintype σ] [CommSemiring R]
    (v : σ → R) (F₁ F₂ : MvPolynomial σ R) :
    diffAction (linForm v) (F₁ * F₂) =
      diffAction (linForm v) F₁ * F₂ + F₁ * diffAction (linForm v) F₂ := by
  unfold linForm
  rw [diffAction_sum_left, diffAction_sum_left, diffAction_sum_left,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diffAction_smul_left, diffAction_smul_left, diffAction_smul_left,
    diffAction_X_eq_pderiv, diffAction_X_eq_pderiv, diffAction_X_eq_pderiv,
    MvPolynomial.pderiv_mul, smul_add, smul_mul_assoc, mul_smul_comm]

/-- **Contragredient Equivariance Theorem (`diffAction_actDual_actForm`):**
Whenever `gInv * g = 1`, `diffAction (actDual gInv Θ) (actForm g F) = actForm g (diffAction Θ F)`
for every differential operator `Θ` and every polynomial `F`. -/
theorem diffAction_actDual_actForm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {g gInv : Matrix σ σ R} (hinv : gInv * g = 1) (Θ F : MvPolynomial σ R) :
    diffAction (actDual gInv Θ) (actForm g F) = actForm g (diffAction Θ F) := by
  -- First establish the identity for linear generators `Θ = X i` by induction on `F`
  have hX : ∀ (i : σ) (F : MvPolynomial σ R),
      diffAction (actDual gInv (X i)) (actForm g F) = actForm g (diffAction (X i) F) := by
    intro i F
    induction F using MvPolynomial.induction_on with
    | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
          diffAction_X_eq_pderiv, MvPolynomial.pderiv_C, map_zero]
        rw [actDual_X, diffAction_sum_left]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [diffAction_smul_left, diffAction_X_eq_pderiv, MvPolynomial.pderiv_C, smul_zero]
    | add p q ihp ihq =>
        rw [map_add, diffAction_add_right, diffAction_add_right, map_add, ihp, ihq]
    | mul_X p m ih =>
        have hlin_eq : actDual gInv (X i) = linForm (fun j => gInv i j) := actDual_X gInv i
        rw [map_mul, hlin_eq, diffAction_linForm_mul, ← hlin_eq, ih]
        have hXm : diffAction (actDual gInv (X i)) (actForm g (X m)) =
            if i = m then 1 else 0 := by
          rw [actDual_X, actForm_X, diffAction_sum_left]
          have hterm : ∀ j : σ, diffAction (gInv i j • X j) (∑ k : σ, g k m • X k) =
              C (gInv i j * g j m) := by
            intro j
            rw [diffAction_smul_left, diffAction_X_eq_pderiv, map_sum, Finset.sum_eq_single j]
            · rw [Derivation.map_smul, MvPolynomial.pderiv_X_self, Algebra.smul_def,
                MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul', mul_one, ← MvPolynomial.C_mul]
            · intro k _ hk
              rw [Derivation.map_smul, MvPolynomial.pderiv_X_of_ne hk, smul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [Finset.sum_congr rfl (fun j _ => hterm j), ← map_sum]
          have hmul : ∑ j : σ, gInv i j * g j m = (gInv * g) i m := rfl
          rw [hmul, hinv, Matrix.one_apply]
          split_ifs <;> simp
        rw [hXm]
        conv_rhs =>
          rw [diffAction_X_eq_pderiv, MvPolynomial.pderiv_mul, map_add, map_mul,
            ← diffAction_X_eq_pderiv, MvPolynomial.pderiv_X]
        by_cases him : i = m
        · subst him; simp
        · simp [him, Ne.symm him]
  -- Extend to arbitrary `Θ` by algebra induction on `Θ`
  induction Θ using MvPolynomial.induction_on generalizing F with
  | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        diffAction_C_left, diffAction_C_left, map_smul]
  | add p q ihp ihq =>
      rw [map_add, diffAction_add_left, diffAction_add_left, map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, diffAction_mul, diffAction_mul, hX i F, ih]

/-- Invertible `actForm g` and `actDual gInv` preserve `W^⊥` and induce an isomorphism
`S / (W^⊥ + (actDual gInv D)) ≃ₗ[K] S / (W^⊥ + (D))` whenever `g` preserves `W`. -/
theorem finrank_quotient_apolar_add_actDual_eq {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] {W : Submodule K (MvPolynomial σ K)}
    {g gInv : Matrix σ σ K} (hinv1 : gInv * g = 1) (hinv2 : g * gInv = 1)
    (hWinv : ∀ f ∈ W, actForm g f ∈ W ∧ actForm gInv f ∈ W)
    (D : MvPolynomial σ K) :
    Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {actDual gInv D})) =
      Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {D})) := by
  have hcomp1 : (actDual g).comp (actDual gInv) = AlgHom.id K (MvPolynomial σ K) := by
    unfold actDual
    rw [actForm_comp, ← Matrix.transpose_mul, hinv1, Matrix.transpose_one, actForm_one]
  have hcomp2 : (actDual gInv).comp (actDual g) = AlgHom.id K (MvPolynomial σ K) := by
    unfold actDual
    rw [actForm_comp, ← Matrix.transpose_mul, hinv2, Matrix.transpose_one, actForm_one]
  have hact1 : ∀ x : MvPolynomial σ K, actDual g (actDual gInv x) = x :=
    fun x => AlgHom.congr_fun hcomp1 x
  have hact2 : ∀ x : MvPolynomial σ K, actDual gInv (actDual g x) = x :=
    fun x => AlgHom.congr_fun hcomp2 x
  let eDual : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom (actDual g) (actDual gInv) hcomp1 hcomp2
  have hW_mem : ∀ Θ : MvPolynomial σ K,
      Θ ∈ diffApolarIdeal W ↔ actDual g Θ ∈ diffApolarIdeal W := by
    intro Θ
    constructor
    · intro hΘ f hf
      have hf' : actForm g f ∈ W := (hWinv f hf).1
      have h0 : diffAction Θ (actForm g f) = 0 := hΘ _ hf'
      have hinv_eq : diffAction (actDual g Θ) (actForm gInv (actForm g f)) =
          actForm gInv (diffAction Θ (actForm g f)) :=
        diffAction_actDual_actForm hinv2 Θ (actForm g f)
      rw [actForm_actForm, hinv1, actForm_one, AlgHom.id_apply, h0, map_zero] at hinv_eq
      exact hinv_eq
    · intro hΘ f hf
      have hf' : actForm gInv f ∈ W := (hWinv f hf).2
      have h0 : diffAction (actDual g Θ) (actForm gInv f) = 0 := hΘ _ hf'
      have hinv_eq : diffAction (actDual gInv (actDual g Θ)) (actForm g (actForm gInv f)) =
          actForm g (diffAction (actDual g Θ) (actForm gInv f)) :=
        diffAction_actDual_actForm hinv1 (actDual g Θ) (actForm gInv f)
      rw [actForm_actForm, hinv2, actForm_one, AlgHom.id_apply, h0, map_zero] at hinv_eq
      rwa [hact2 Θ] at hinv_eq
  let J₁ : Ideal (MvPolynomial σ K) := diffApolarIdeal W ⊔ Ideal.span {actDual gInv D}
  let J₂ : Ideal (MvPolynomial σ K) := diffApolarIdeal W ⊔ Ideal.span {D}
  have hle1 : ∀ y ∈ J₁, eDual y ∈ J₂ := by
    intro y hy
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    rw [Ideal.mem_span_singleton] at hb
    rcases hb with ⟨q, rfl⟩
    change actDual g (a + actDual gInv D * q) ∈ J₂
    rw [map_add, map_mul, hact1 D]
    exact Ideal.add_mem _ (Ideal.mem_sup_left ((hW_mem a).mp ha))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨actDual g q, rfl⟩))
  have hle2 : ∀ x ∈ J₂, eDual.symm x ∈ J₁ := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [Ideal.mem_span_singleton] at hb
    rcases hb with ⟨q, rfl⟩
    change actDual gInv (a + D * q) ∈ J₁
    rw [map_add, map_mul]
    have ha' : actDual gInv a ∈ diffApolarIdeal W := by
      rw [hW_mem, hact1 a]; exact ha
    exact Ideal.add_mem _ (Ideal.mem_sup_left ha')
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨actDual gInv q, rfl⟩))
  let φ : (MvPolynomial σ K ⧸ J₁) →ₐ[K] (MvPolynomial σ K ⧸ J₂) :=
    Ideal.Quotient.liftₐ J₁ ((Ideal.Quotient.mkₐ K J₂).comp eDual.toAlgHom)
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hle1 y hy))
  let ψ : (MvPolynomial σ K ⧸ J₂) →ₐ[K] (MvPolynomial σ K ⧸ J₁) :=
    Ideal.Quotient.liftₐ J₂ ((Ideal.Quotient.mkₐ K J₁).comp eDual.symm.toAlgHom)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hle2 x hx))
  let eqv : (MvPolynomial σ K ⧸ J₁) ≃ₐ[K] (MvPolynomial σ K ⧸ J₂) :=
    AlgEquiv.ofAlgHom φ ψ
      (by
        ext x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk J₂ (eDual (eDual.symm a)) = Ideal.Quotient.mk J₂ a
        rw [AlgEquiv.apply_symm_apply])
      (by
        ext x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk J₁ (eDual.symm (eDual a)) = Ideal.Quotient.mk J₁ a
        rw [AlgEquiv.symm_apply_apply])
  exact eqv.toLinearEquiv.finrank_eq

/-- **Orbit-Spanning / Subrepresentation Equivalence:**
For any family `G` of linear endomorphisms of `V^*` (acting on `S_1`) containing the identity and
closed under composition, the span of the orbit `G · ∂` equals `S_1` if and only if `∂` is not
contained in any proper `G`-invariant subspace of `S_1`. -/
theorem orbit_span_eq_top_iff_no_proper_subrep {V K : Type*} [Field K] [AddCommGroup V]
    [Module K V] (G : Set (V →ₗ[K] V)) (hId : LinearMap.id ∈ G)
    (hMul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁.comp g₂ ∈ G) (v : V) :
    Submodule.span K { w : V | ∃ g ∈ G, w = g v } = ⊤ ↔
      ∀ U : Submodule K V, (∀ g ∈ G, U.map g ≤ U) → v ∈ U → U = ⊤ := by
  constructor
  · intro htop U hUinv hv
    refine top_unique ?_
    rw [← htop, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hUinv g hg ⟨v, hv, rfl⟩
  · intro hno
    let U : Submodule K V := Submodule.span K { w : V | ∃ g ∈ G, w = g v }
    refine hno U ?_ (Submodule.subset_span ⟨LinearMap.id, hId, rfl⟩)
    intro g hg
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨g.comp h, hMul g hg h hh, rfl⟩

/-! ## Section 3: Main Theorems (`Theorems 3.1, 3.3, 1.1`, `Remark 3.4`, `Corollaries 3.5–3.6`) -/

/-- **Theorem 3.1 (General Derivative Lower Bound, `theorem3_1_general_derivative`):**
Over `[Field K] [CharZero K]`, for any homogeneous linear series `W ≤ S_d` (`1 ≤ d`), there exists
a nonzero polynomial `P : MvPolynomial σ K` (defining a nonempty Zariski-open dense subset
`U = {t | eval t P ≠ 0} ⊆ V^*`) such that for every `t ∈ U` with `∂_t = linForm t`,
`dim Diff(W) - dim Diff(∂_t W) ≤ cr(W) ≤ sr(W) ≤ r(W)`. -/
theorem theorem3_1_general_derivative {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧
      ∀ t : σ → K, MvPolynomial.eval t P ≠ 0 →
        Module.finrank K (diffSpaceTotal K W) -
            Module.finrank K (diffSpaceTotal K (diffImage K (linForm t) W)) ≤
          cactusRank hd hW ∧
        cactusRank hd hW ≤ smoothableRank hd hW ∧
        smoothableRank hd hW ≤ waringRank hW := by
  classical
  obtain ⟨I, hIhom, hIW, hbound, ⟨η, hη, hnzd⟩⟩ := hasCactusRankLe_cactusRank hd hW
  have hspan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : σ → K, MvPolynomial.eval t (1 : MvPolynomial σ K) ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (X i)) } = ⊤ := by
    rw [eq_top_iff]
    intro L _
    let t : σ → K := fun i => L.1.coeff (Finsupp.single i 1)
    have hLt : L.1 = linForm t := by
      ext μ
      by_cases hdeg : μ.degree = 1
      · have hne : μ.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : μ.degree = 0 := by change ∑ i ∈ μ.support, μ i = 0; simp [hemp]
          omega
        obtain ⟨i, hi⟩ := hne
        have hpos : 1 ≤ μ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hμeq : μ = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji
            have hle : μ j ≤ ∑ k ∈ μ.support, μ k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            change ∑ k ∈ μ.support, μ k = 1 at hdeg
            simp; omega
          · simp only [Finsupp.single_apply, ite_neg' (Ne.symm hji)]
            by_contra hjne
            have hjmem : j ∈ μ.support := Finsupp.mem_support_iff.mpr hjne
            have hposj : 1 ≤ μ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hjne)
            have hsum2 : μ i + μ j ≤ ∑ k ∈ μ.support, μ k := by
              have hsub : ({i, j} : Finset σ) ⊆ μ.support := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset (f := fun k => μ k) hsub
              rw [Finset.sum_pair (Ne.symm hji)] at this
              exact this
            change ∑ k ∈ μ.support, μ k = 1 at hdeg
            omega
        subst hμeq
        unfold linForm
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
        · simp [t, MvPolynomial.coeff_X]
        · intro k _ hk
          have hne' : Finsupp.single k 1 ≠ Finsupp.single i 1 := by
            intro heq; exact hk ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, ite_neg' hne', smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have h1 : L.1.coeff μ = 0 := by
          by_contra hne
          exact hdeg ((weight_one_eq_degree μ).symm.trans
            ((MvPolynomial.mem_homogeneousSubmodule 1 L.1).mp L.2 hne))
        have h2 : (linForm t).coeff μ = 0 := by
          by_contra hne
          exact hdeg ((weight_one_eq_degree μ).symm.trans (linForm_isHomogeneous t hne))
        rw [h1, h2]
    refine Submodule.subset_span ⟨t, by simp, ?_⟩
    simpa [MvPolynomial.eval_X] using hLt
  obtain ⟨P, hP_ne, hP⟩ := exists_avoidance_poly_for_ideal hbound
    ((MvPolynomial.mem_homogeneousSubmodule 1 η).mp hη) hnzd one_ne_zero (fun i => X i) hspan
  refine ⟨P, hP_ne, fun t ht => ?_⟩
  have hnzd_t : IsNonZeroDivisorOnQuot I (linForm t) := by
    have h := (hP t ht).2
    simpa [MvPolynomial.eval_X] using h
  have hlb := apolar_diff_sub_le_of_nzd K hd hW hIhom hIW (linForm_isHomogeneous t) hnzd_t (hbound d)
  have hchain := cactusRank_le_smoothableRank_le_waringRank hd hW
  exact ⟨hlb, hchain.1, hchain.2⟩

/-- **Theorem 3.3 (Relational Form, `theorem3_3_relational_bound`):**
Given a Zariski-open polynomial parameterization `(Q ≠ 0, φ, φInv)` of invertible linear
substitutions preserving `W ≤ S_d` (`1 ≤ d`), and a linear operator `D ∈ S_1` whose dual orbit
`actDual (φInv t) D = linForm (eval t ∘ c)` spans `S_1`, every zero-dimensional apolar scheme ideal
of length `r` satisfies `dim Diff(W) - dim Diff(D W) ≤ r`. -/
theorem theorem3_3_relational_bound {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0)
    (φ φInv : (τ → K) → Matrix σ σ K)
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    (hWinv : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      ∀ f ∈ W, actForm (φ t) f ∈ W ∧ actForm (φInv t) f ∈ W)
    {D : MvPolynomial σ K} (hD : D.IsHomogeneous 1)
    (c : σ → MvPolynomial τ K)
    (hOrbit : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i)))
    (hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤)
    {r : ℕ} (hcr : HasCactusRankLe W r) :
    Module.finrank K (diffSpaceTotal K W) -
      Module.finrank K (diffSpaceTotal K (diffImage K D W)) ≤ r := by
  have : Infinite K := infinite_of_charZero K
  rcases hcr with ⟨I, hIhom, hIW, hbound, ⟨η, hη, hnzd⟩⟩
  obtain ⟨P, hP_ne, hP⟩ := exists_avoidance_poly_for_ideal hbound
    ((MvPolynomial.mem_homogeneousSubmodule 1 η).mp hη) hnzd hQ c hSpan
  obtain ⟨t₀, ht₀⟩ := mvPoly_exists_eval_ne_zero_of_ne_zero hP_ne
  obtain ⟨ht₀Q, hnzd_L⟩ := hP t₀ ht₀
  let L : MvPolynomial σ K := linForm (fun i => MvPolynomial.eval t₀ (c i))
  have hLeq : actDual (φInv t₀) D = L := hOrbit t₀ ht₀Q
  have hLhom : L.IsHomogeneous 1 := linForm_isHomogeneous _
  have hlb_L : Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {L})) ≤ r := by
    have hsup : IsHomogIdeal (diffApolarIdeal W ⊔ Ideal.span {L}) :=
      sup_span_isHomogIdeal (diffApolarIdeal_isHomogIdeal hW) hLhom
    have hvan : ∀ k, d < k →
        MvPolynomial.homogeneousSubmodule σ K k ≤
          (diffApolarIdeal W ⊔ Ideal.span {L}).restrictScalars K := fun k hk f hf =>
      Ideal.mem_sup_left (mem_diffApolarIdeal_of_lt hW
        ((MvPolynomial.mem_homogeneousSubmodule k f).mp hf) hk)
    rw [(finrank_quotient_of_homogIdeal K hsup hvan).2]
    have hmono : I ⊔ Ideal.span {L} ≤ diffApolarIdeal W ⊔ Ideal.span {L} :=
      sup_le_sup_right hIW _
    calc
      ∑ t ∈ Finset.range (d + 1),
          Module.finrank K (homogQuot K (diffApolarIdeal W ⊔ Ideal.span {L}) t)
          ≤ ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {L}) t) :=
            Finset.sum_le_sum fun t _ => finrank_homogQuot_anti K hmono t
      _ = Module.finrank K (homogQuot K I d) :=
            telescoping_linear_quotient_length K hIhom hLhom hnzd_L d
      _ ≤ r := hbound d
  rw [← lemma2_5_apolar_length_eq_sub K hW hD hd,
    ← finrank_quotient_apolar_add_actDual_eq (hInv1 t₀ ht₀Q) (hInv2 t₀ ht₀Q) (hWinv t₀ ht₀Q) D,
    hLeq]
  exact hlb_L

/-- **Theorem 3.3 (Main Invariant Rank Bound, `theorem3_3_invariant_rank_bound`):**
Under the hypotheses of `theorem3_3_relational_bound`,
`dim Diff(W) - dim Diff(D W) ≤ cr(W) ≤ sr(W) ≤ r(W)`. -/
theorem theorem3_3_invariant_rank_bound {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0)
    (φ φInv : (τ → K) → Matrix σ σ K)
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    (hWinv : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      ∀ f ∈ W, actForm (φ t) f ∈ W ∧ actForm (φInv t) f ∈ W)
    {D : MvPolynomial σ K} (hD : D.IsHomogeneous 1)
    (c : σ → MvPolynomial τ K)
    (hOrbit : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i)))
    (hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤) :
    Module.finrank K (diffSpaceTotal K W) -
        Module.finrank K (diffSpaceTotal K (diffImage K D W)) ≤
      cactusRank hd hW ∧
    cactusRank hd hW ≤ smoothableRank hd hW ∧
    smoothableRank hd hW ≤ waringRank hW := by
  have hlb := le_cactusRank_of_forall_hasCactusRankLe hd hW fun r hr =>
    theorem3_3_relational_bound hd hW hQ φ φInv hInv1 hInv2 hWinv hD c hOrbit hSpan hr
  have hchain := cactusRank_le_smoothableRank_le_waringRank hd hW
  exact ⟨hlb, hchain.1, hchain.2⟩

/-- **Remark 3.4 (Irreducible Representation Criterion, `remark3_4_irreducible_rep`):**
If `S_1` is an irreducible representation of a semigroup of dual endomorphisms `G` (containing
`id`), then every nonzero `D ∈ S_1` has `span (G · D) = S_1`. -/
theorem remark3_4_irreducible_rep {V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : Set (V →ₗ[K] V)) (hId : LinearMap.id ∈ G)
    (hMul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁.comp g₂ ∈ G)
    (hirred : ∀ U : Submodule K V, (∀ g ∈ G, U.map g ≤ U) → U = ⊥ ∨ U = ⊤)
    {v : V} (hv : v ≠ 0) :
    Submodule.span K { w : V | ∃ g ∈ G, w = g v } = ⊤ := by
  rw [orbit_span_eq_top_iff_no_proper_subrep G hId hMul v]
  intro U hUinv hvU
  rcases hirred U hUinv with rfl | htop
  · exact absurd ((Submodule.mem_bot K).mp hvU) hv
  · exact htop

/-- Semi-invariant form predicate: every symmetry `g` in the family rescales `F` by a nonzero scalar. -/
def IsSemiInvariantUnder {σ τ K : Type*} [Fintype σ] [Field K]
    (Q : MvPolynomial τ K) (φ φInv : (τ → K) → Matrix σ σ K) (F : MvPolynomial σ K) : Prop :=
  ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
    (∃ χ₁ : K, χ₁ ≠ 0 ∧ actForm (φ t) F = χ₁ • F) ∧
    (∃ χ₂ : K, χ₂ ≠ 0 ∧ actForm (φInv t) F = χ₂ • F)

/-- A nonzero form `F` is semi-invariant if and only if its line `K ∙ F` is invariant. -/
theorem isSemiInvariantUnder_iff_span_invariant {σ τ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    {Q : MvPolynomial τ K} {φ φInv : (τ → K) → Matrix σ σ K}
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    {F : MvPolynomial σ K} (hF : F ≠ 0) :
    IsSemiInvariantUnder Q φ φInv F ↔
      ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
        ∀ f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)),
          actForm (φ t) f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)) ∧
          actForm (φInv t) f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)) := by
  constructor
  · intro hsemi t htQ f hf
    rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
    rcases hsemi t htQ with ⟨⟨χ₁, _, h₁⟩, ⟨χ₂, _, h₂⟩⟩
    constructor
    · rw [map_smul, h₁, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [map_smul, h₂, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hinv t htQ
    obtain ⟨h1, h2⟩ := hinv t htQ F (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp h1 with ⟨χ₁, hχ₁⟩
    rcases Submodule.mem_span_singleton.mp h2 with ⟨χ₂, hχ₂⟩
    have hne₁ : χ₁ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hχ₁
      have hact := congrArg (actForm (φInv t)) hχ₁.symm
      rw [actForm_actForm, hInv1 t htQ, actForm_one, AlgHom.id_apply, map_zero] at hact
      exact hF hact
    have hne₂ : χ₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hχ₂
      have hact := congrArg (actForm (φ t)) hχ₂.symm
      rw [actForm_actForm, hInv2 t htQ, actForm_one, AlgHom.id_apply, map_zero] at hact
      exact hF hact
    exact ⟨⟨χ₁, hne₁, hχ₁.symm⟩, ⟨χ₂, hne₂, hχ₂.symm⟩⟩

/-- **Corollary 3.5 (Semi-Invariant Form Rank Bound, `corollary3_5_semi_invariant`):**
If `F ∈ S_d` (`1 ≤ d`) is semi-invariant under a Zariski-open polynomial symmetry family whose dual
orbit of `D ∈ S_1` spans `V^*`, then
`dim Diff(F) - dim Diff(D F) ≤ cr(F) ≤ sr(F) ≤ r(F)`. -/
theorem corollary3_5_semi_invariant {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous d)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0)
    (φ φInv : (τ → K) → Matrix σ σ K)
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    (hSemi : IsSemiInvariantUnder Q φ φInv F)
    {D : MvPolynomial σ K} (hD : D.IsHomogeneous 1)
    (c : σ → MvPolynomial τ K)
    (hOrbit : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i)))
    (hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤) :
    Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
        Module.finrank K
          (diffSpaceTotal K (Submodule.span K ({diffAction D F} : Set (MvPolynomial σ K)))) ≤
      cactusRankForm hd hF ∧
    cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
    smoothableRankForm hd hF ≤ waringRankForm hF := by
  have hWinv : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      ∀ f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)),
        actForm (φ t) f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)) ∧
        actForm (φInv t) f ∈ Submodule.span K ({F} : Set (MvPolynomial σ K)) := by
    intro t htQ f hf
    rcases Submodule.mem_span_singleton.mp hf with ⟨a, rfl⟩
    rcases hSemi t htQ with ⟨⟨χ₁, _, h₁⟩, ⟨χ₂, _, h₂⟩⟩
    exact ⟨by rw [map_smul, h₁, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by rw [map_smul, h₂, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
  have hImg : diffImage K D (Submodule.span K ({F} : Set (MvPolynomial σ K))) =
      Submodule.span K ({diffAction D F} : Set (MvPolynomial σ K)) := by
    unfold diffImage
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hres := theorem3_3_invariant_rank_bound hd (span_singleton_le_homogeneousSubmodule hF)
    hQ φ φInv hInv1 hInv2 hWinv hD c hOrbit hSpan
  rwa [hImg] at hres

/-- **Theorem 1.1 (Introductory Single-Form Theorem, `theorem1_1_irreducible_single_form`):**
For an invariant form `F ∈ S_d` (`1 ≤ d`) under a Zariski-open polynomial symmetry family whose
dual orbit of `∂_{i₀}` spans `V^*` (in particular for any irreducible representation),
`dim Diff(F) - dim Diff(∂F / ∂x_{i₀}) ≤ cr(F) ≤ sr(F) ≤ r(F)`. -/
theorem theorem1_1_irreducible_single_form {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (i₀ : σ)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0)
    (φ φInv : (τ → K) → Matrix σ σ K)
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    (hInv : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actForm (φ t) F = F ∧ actForm (φInv t) F = F)
    (c : σ → MvPolynomial τ K)
    (hOrbit : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) (X i₀) = linForm (fun i => MvPolynomial.eval t (c i)))
    (hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤) :
    Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
        Module.finrank K
          (diffSpaceTotal K
            (Submodule.span K ({MvPolynomial.pderiv i₀ F} : Set (MvPolynomial σ K)))) ≤
      cactusRankForm hd hF ∧
    cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
    smoothableRankForm hd hF ≤ waringRankForm hF := by
  have hSemi : IsSemiInvariantUnder Q φ φInv F := fun t htQ =>
    ⟨⟨1, one_ne_zero, by rw [one_smul]; exact (hInv t htQ).1⟩,
     ⟨1, one_ne_zero, by rw [one_smul]; exact (hInv t htQ).2⟩⟩
  have hres := corollary3_5_semi_invariant hd hF hQ φ φInv hInv1 hInv2 hSemi
    (MvPolynomial.isHomogeneous_X K i₀) c hOrbit hSpan
  rwa [diffAction_X_eq_pderiv] at hres

/-- **Core Ideal Inclusion for Corollary 3.6 (`apolar_add_X_le_leading_coeff_apolar`):**
If `F ∈ S_d` satisfies `diffAction (X i₀ ^ (k + 1)) F = 0` (`k ≤ d`) and
`F_k = (k!)⁻¹ • diffAction (X i₀ ^ k) F`, then `F^⊥ + (∂_{i₀}) ≤ F_k^⊥` and hence
`dim Diff(F_k) ≤ dim Diff(F) - dim Diff(∂_{i₀} F)`. -/
theorem leading_term_diff_le_apolar_sub {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (i₀ : σ)
    (hdeg : diffAction (X i₀ ^ (k + 1)) F = 0) :
    let Fk : MvPolynomial σ K := ((k.factorial : K))⁻¹ • diffAction (X i₀ ^ k) F
    diffApolarIdealForm F ⊔ Ideal.span {X i₀} ≤ diffApolarIdealForm Fk ∧
    Module.finrank K (diffSpaceTotal K (Submodule.span K ({Fk} : Set (MvPolynomial σ K)))) ≤
      Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
        Module.finrank K
          (diffSpaceTotal K
            (Submodule.span K ({MvPolynomial.pderiv i₀ F} : Set (MvPolynomial σ K)))) := by
  intro Fk
  have hle : diffApolarIdealForm F ⊔ Ideal.span {X i₀} ≤ diffApolarIdealForm Fk := by
    refine sup_le ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro Θ hΘ
      rw [mem_diffApolarIdealForm] at hΘ ⊢
      dsimp only [Fk]
      rw [diffAction_smul_right, ← diffAction_mul, mul_comm, diffAction_mul, hΘ,
        diffAction_zero_right, smul_zero]
    · change X i₀ ∈ diffApolarIdealForm Fk
      rw [mem_diffApolarIdealForm]
      dsimp only [Fk]
      rw [diffAction_smul_right, ← diffAction_mul, mul_comm, ← pow_succ, hdeg, smul_zero]
  refine ⟨hle, ?_⟩
  have hFk_hom : Fk.IsHomogeneous (d - k) := by
    dsimp only [Fk]
    rw [← MvPolynomial.C_mul']
    have hpow : (X i₀ ^ k : MvPolynomial σ K).IsHomogeneous k :=
      pow_isHomogeneous_of_deg_one (MvPolynomial.isHomogeneous_X K i₀) k
    have hd_hom := diffAction_isHomogeneous hpow hF hkd
    have hmul := (MvPolynomial.isHomogeneous_C σ ((k.factorial : K))⁻¹).mul hd_hom
    rwa [zero_add] at hmul
  have hW := span_singleton_le_homogeneousSubmodule hF
  have hWFk := span_singleton_le_homogeneousSubmodule hFk_hom
  have hImg : diffImage K (X i₀) (Submodule.span K ({F} : Set (MvPolynomial σ K))) =
      Submodule.span K ({MvPolynomial.pderiv i₀ F} : Set (MvPolynomial σ K)) := by
    unfold diffImage
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span K {diffAction (X i₀) F} = _
    rw [diffAction_X_eq_pderiv]
  rw [← hImg, ← lemma2_5_apolar_length_eq_sub K hW (MvPolynomial.isHomogeneous_X K i₀) hd]
  rw [← (finrank_quotient_diffApolarIdeal K hWFk).2]
  have h2 := finrank_quotient_of_homogIdeal K
    (sup_span_isHomogIdeal (diffApolarIdeal_isHomogIdeal hW) (MvPolynomial.isHomogeneous_X K i₀))
    (fun j hj f hf => Ideal.mem_sup_left (mem_diffApolarIdeal_of_lt hW
      ((MvPolynomial.mem_homogeneousSubmodule j f).mp hf) hj))
  rw [h2.2]
  have hFk_sum : Module.finrank K (MvPolynomial σ K ⧸ diffApolarIdealForm Fk) =
      ∑ j ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (diffApolarIdealForm Fk) j) := by
    have h3 := finrank_quotient_of_homogIdeal (d := d) K (diffApolarIdeal_isHomogIdeal hWFk)
      (fun j hj f hf => mem_diffApolarIdeal_of_lt hWFk
        ((MvPolynomial.mem_homogeneousSubmodule j f).mp hf) (by omega))
    exact h3.2
  change Module.finrank K (MvPolynomial σ K ⧸ diffApolarIdealForm Fk) ≤ _
  rw [hFk_sum]
  exact Finset.sum_le_sum fun j _ => finrank_homogQuot_anti K hle j

/-- Explicit polynomial-expansion check for Corollary 3.6: if `F = ∑_{j ≤ k} F_j * X_{i₀}^j`
with each `F_j` free of `i₀`, then `diffAction (X i₀ ^ (k + 1)) F = 0` and
`(k!)⁻¹ • diffAction (X i₀ ^ k) F = F_k`. -/
theorem leading_term_expansion_eval {σ K : Type*} [Field K] [CharZero K]
    (i₀ : σ) (k : ℕ) (Fj : ℕ → MvPolynomial σ K)
    (hfree : ∀ j ≤ k, ∀ μ : σ →₀ ℕ, (Fj j).coeff μ ≠ 0 → μ i₀ = 0) :
    let F : MvPolynomial σ K := ∑ j ∈ Finset.range (k + 1), Fj j * X i₀ ^ j
    diffAction (X i₀ ^ (k + 1)) F = 0 ∧
    ((k.factorial : K))⁻¹ • diffAction (X i₀ ^ k) F = Fj k := by
  intro F
  have hpowX : ∀ m : ℕ, (X i₀ ^ m : MvPolynomial σ K) =
      MvPolynomial.monomial (Finsupp.single i₀ m) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          ← Finsupp.single_add]
  -- Direct coefficient calculation for `diffAction (X i₀ ^ m) (Fj j * X i₀ ^ j)` when `j ≤ k`
  have hdiff_term : ∀ (m j : ℕ), j ≤ k →
      diffAction (X i₀ ^ m) (Fj j * X i₀ ^ j) =
        if m ≤ j then (j.descFactorial m : K) • (Fj j * X i₀ ^ (j - m)) else 0 := by
    classical
    intro m j hjk
    ext γ
    rw [hpowX m, coeff_diffAction_monomial, one_mul, hpowX j, MvPolynomial.coeff_mul_monomial']
    split_ifs with hle1 hmj
    · rw [mul_one, MvPolynomial.coeff_smul, smul_eq_mul, hpowX (j - m),
        MvPolynomial.coeff_mul_monomial']
      by_cases hle2 : Finsupp.single i₀ (j - m) ≤ γ
      · rw [ite_pos' hle2, mul_one]
        have hsub : Finsupp.single i₀ m + γ - Finsupp.single i₀ j =
            γ - Finsupp.single i₀ (j - m) := by
          ext x
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hx : i₀ = x
          · subst hx; simp; omega
          · simp [hx]
        rw [hsub]
        by_cases hc : (Fj j).coeff (γ - Finsupp.single i₀ (j - m)) = 0
        · rw [hc, zero_mul, mul_zero]
        · have h0 := hfree j hjk _ hc
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
          have hγi : γ i₀ = j - m := by
            have := hle2 i₀; simp only [Finsupp.single_eq_same] at this; omega
          have hd : descFactProd (Finsupp.single i₀ m) γ = j.descFactorial m := by
            by_cases hm0 : m = 0
            · subst hm0; simp
            · unfold descFactProd
              rw [Finsupp.support_single]
              · rw [Finset.prod_singleton, Finsupp.single_eq_same, hγi, Nat.add_sub_cancel' hmj]
              · exact hm0
          rw [hd]; ring
      · rw [ite_neg' hle2, mul_zero]
        have hlt : γ i₀ < j - m := by
          by_contra hge
          apply hle2
          intro x
          by_cases hx : x = i₀
          · subst hx; simp; omega
          · simp [Ne.symm hx]
        have hlt2 : (Finsupp.single i₀ m + γ) i₀ < j := by simp; omega
        have := hle1 i₀
        simp only [Finsupp.single_eq_same] at this
        omega
    · rw [AddMonoidAlgebra.coeff_zero, mul_one]
      by_cases hc : (Fj j).coeff (Finsupp.single i₀ m + γ - Finsupp.single i₀ j) = 0
      · simp [hc]
      · exfalso
        have h0 := hfree j hjk _ hc
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same] at h0
        omega
    · rw [zero_mul, MvPolynomial.coeff_smul, smul_eq_mul, hpowX (j - m),
        MvPolynomial.coeff_mul_monomial']
      split_ifs with hle2
      · exfalso
        apply hle1
        intro x
        rcases eq_or_ne x i₀ with rfl | hx
        · have := hle2 x; simp only [Finsupp.single_eq_same] at this
          simp; omega
        · simp [Ne.symm hx]
      · simp
    · simp [AddMonoidAlgebra.coeff_zero]
  constructor
  · dsimp only [F]
    rw [diffAction_sum_right]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hdiff_term (k + 1) j hjk, ite_neg' (by omega)]
  · dsimp only [F]
    rw [diffAction_sum_right, Finset.sum_eq_single k]
    · rw [hdiff_term k k le_rfl, ite_pos' le_rfl, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self, smul_smul]
      have hne : (k.factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos k))
      rw [inv_mul_cancel₀ hne, one_smul]
    · intro j hj hne
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hdiff_term k j hjk, ite_neg' (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

/-- **Corollary 3.6 (Leading-Term Lower Bound, `corollary3_6_leading_term_bound`):**
Under the symmetry hypotheses of `corollary3_5_semi_invariant` with `∂ = X i₀`, writing
`F = F_k x_{i₀}^k + ... + F_0` (`diffAction (X i₀ ^ (k + 1)) F = 0`), we obtain
`dim Diff(F_k) ≤ cr(F) ≤ sr(F) ≤ r(F)`. -/
theorem corollary3_6_leading_term_bound {σ τ K : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field K] [CharZero K] {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d)
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (i₀ : σ)
    (hdeg : diffAction (X i₀ ^ (k + 1)) F = 0)
    {Q : MvPolynomial τ K} (hQ : Q ≠ 0)
    (φ φInv : (τ → K) → Matrix σ σ K)
    (hInv1 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1)
    (hInv2 : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1)
    (hSemi : IsSemiInvariantUnder Q φ φInv F)
    (c : σ → MvPolynomial τ K)
    (hOrbit : ∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) (X i₀) = linForm (fun i => MvPolynomial.eval t (c i)))
    (hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule σ K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤) :
    let Fk : MvPolynomial σ K := ((k.factorial : K))⁻¹ • diffAction (X i₀ ^ k) F
    Module.finrank K (diffSpaceTotal K (Submodule.span K ({Fk} : Set (MvPolynomial σ K)))) ≤
      cactusRankForm hd hF ∧
    cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
    smoothableRankForm hd hF ≤ waringRankForm hF := by
  have h1 := (leading_term_diff_le_apolar_sub hd hkd hF i₀ hdeg).2
  have h2 := corollary3_5_semi_invariant hd hF hQ φ φInv hInv1 hInv2 hSemi
    (MvPolynomial.isHomogeneous_X K i₀) c hOrbit hSpan
  rw [diffAction_X_eq_pderiv] at h2
  exact ⟨h1.trans h2.1, h2.2.1, h2.2.2⟩

/-! ## Section 4: Unipotent Elementary-Shear Parameterizations of `SL_n` and `GL_n` -/

/-- Elementary shear matrix `I + t E_{i, j}` (`Matrix.transvection i j t`). -/
def elemShear {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (t : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.transvection i j t

/-- Determinant of `elemShear i j t` is `1` whenever `i ≠ j`. -/
theorem elemShear_det {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (t : R) :
    (elemShear i j t).det = 1 :=
  Matrix.det_transvection_of_ne i j hij t

/-- Inverse law `elemShear i j t * elemShear i j (-t) = 1` for `i ≠ j`. -/
theorem elemShear_mul_neg {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (t : R) :
    elemShear i j t * elemShear i j (-t) = 1 := by
  unfold elemShear
  rw [Matrix.transvection_mul_transvection_same i j hij t (-t), add_neg_cancel,
    Matrix.transvection_zero]

/-- Unipotent single-column shear matrix `I + ∑_{p ≠ a} u_p E_{p, a}`. -/
def colShearMat {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q => (if p = q then 1 else 0) + (if q = a ∧ p ≠ a then u p else 0)

/-- Entry formula for `colShearMat`. -/
@[simp] theorem colShearMat_apply {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n) (u : Fin n → R) (p q : Fin n) :
    colShearMat a u p q = (if p = q then 1 else 0) + (if q = a ∧ p ≠ a then u p else 0) := rfl

/-- Exact composition law: `colShearMat a u * colShearMat a v = colShearMat a (u + v)`. -/
theorem colShearMat_mul {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u v : Fin n → R) :
    colShearMat a u * colShearMat a v = colShearMat a (u + v) := by
  ext p q
  rw [Matrix.mul_apply, colShearMat_apply]
  have hsum : ∑ k : Fin n, colShearMat a u p k * colShearMat a v k q =
      (if p = q then 1 else 0) + (if q = a ∧ p ≠ a then u p + v p else 0) := by
    by_cases hqa : q = a
    · subst hqa
      by_cases hpa : p = q
      · subst hpa
        rw [Finset.sum_eq_single p]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ p) h
      · have hpair : ∀ k : Fin n, colShearMat q u p k * colShearMat q v k q =
            (if k = p then v p else 0) + (if k = q then u p else 0) := by
          intro k
          by_cases hkp : k = p
          · subst hkp; simp [hpa]
          · by_cases hkq : k = q
            · subst hkq; simp [hpa, hkp]
            · simp [hkp, hkq, Ne.symm hkp]
        rw [Finset.sum_congr rfl (fun k _ => hpair k), Finset.sum_add_distrib]
        simp [hpa, add_comm]
    · rw [Finset.sum_eq_single q]
      · simp [hqa]
      · intro k _ hk; simp [hqa, hk]
      · intro h; exact absurd (Finset.mem_univ q) h
  simpa using hsum

/-- `colShearMat a 0 = 1`. -/
@[simp] theorem colShearMat_zero {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) :
    colShearMat a (0 : Fin n → R) = 1 := by
  ext p q; simp [Matrix.one_apply]

/-- Inverse law: `colShearMat a u * colShearMat a (-u) = 1`. -/
theorem colShearMat_mul_neg {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u : Fin n → R) :
    colShearMat a u * colShearMat a (-u) = 1 := by
  rw [colShearMat_mul, add_neg_cancel, colShearMat_zero]

/-- Determinant of `colShearMat a u` is `1` (by factorization into elementary shears). -/
theorem colShearMat_det {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u : Fin n → R) :
    (colShearMat a u).det = 1 := by
  classical
  have hsingle : ∀ (p : Fin n) (c : R), p ≠ a →
      colShearMat a (Pi.single p c) = elemShear p a c := by
    intro p c hpa
    ext r s
    simp only [colShearMat_apply, elemShear, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hrp : p = r
    · subst hrp
      by_cases hsa : a = s
      · subst hsa
        simp [hpa]
      · by_cases hrs : p = s
        · subst hrs; simp [hpa, hsa]
        · simp [hrs, hsa, Ne.symm hsa]
    · by_cases hsa : a = s
      · subst hsa
        by_cases hrs : r = a
        · subst hrs; simp [hrp]
        · simp [hrs, hrp, Ne.symm hrp]
      · by_cases hrs : r = s
        · subst hrs; simp [hrp, hsa, Ne.symm hsa]
        · simp [hrs, hrp, hsa, Ne.symm hsa]
  have hgen : ∀ s : Finset (Fin n),
      (colShearMat a (fun p => if p ∈ s then u p else 0)).det = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h0 : (fun p : Fin n => if p ∈ (∅ : Finset (Fin n)) then u p else 0) = 0 := by
          funext p; simp
        rw [h0, colShearMat_zero, Matrix.det_one]
    | insert b s hb ih =>
        by_cases hba : b = a
        · subst hba
          have heq : colShearMat b (fun p => if p ∈ insert b s then u p else 0) =
              colShearMat b (fun p => if p ∈ s then u p else 0) := by
            ext p q
            simp only [colShearMat_apply, Finset.mem_insert]
            by_cases hpb : p = b
            · simp [hpb]
            · simp [hpb]
          rw [heq]; exact ih
        · have hdecomp : (fun p => if p ∈ insert b s then u p else 0) =
              Pi.single b (u b) + (fun p => if p ∈ s then u p else 0) := by
            funext p
            simp only [Pi.add_apply, Pi.single_apply, Finset.mem_insert]
            by_cases hpb : p = b
            · subst hpb; simp [hb]
            · simp [hpb]
          rw [hdecomp, ← colShearMat_mul, Matrix.det_mul, hsingle b (u b) hba,
            elemShear_det hba, ih, one_mul]
  have huniv : (fun p : Fin n => if p ∈ (Finset.univ : Finset (Fin n)) then u p else 0) = u := by
    funext p; simp
  simpa [huniv] using hgen Finset.univ

/-- Unipotent single-row shear matrix `I + ∑_{q ≠ a} v_q E_{a, q}` (`(colShearMat a v).transpose`). -/
def rowShearMat {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  (colShearMat a v).transpose

/-- Entry formula for `rowShearMat`. -/
@[simp] theorem rowShearMat_apply {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n) (v : Fin n → R) (p q : Fin n) :
    rowShearMat a v p q = (if p = q then 1 else 0) + (if p = a ∧ q ≠ a then v q else 0) := by
  simp only [rowShearMat, Matrix.transpose_apply, colShearMat_apply, eq_comm]

/-- `rowShearMat a u * rowShearMat a v = rowShearMat a (u + v)`. -/
theorem rowShearMat_mul {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u v : Fin n → R) :
    rowShearMat a u * rowShearMat a v = rowShearMat a (u + v) := by
  unfold rowShearMat
  rw [← Matrix.transpose_mul, colShearMat_mul, add_comm]

/-- `rowShearMat a u * rowShearMat a (-u) = 1`. -/
theorem rowShearMat_mul_neg {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (u : Fin n → R) :
    rowShearMat a u * rowShearMat a (-u) = 1 := by
  unfold rowShearMat
  rw [← Matrix.transpose_mul, colShearMat_mul, neg_add_cancel, colShearMat_zero, Matrix.transpose_one]

/-- Determinant of `rowShearMat a v` is `1`. -/
theorem rowShearMat_det {n : ℕ} {R : Type*} [CommRing R] (a : Fin n) (v : Fin n → R) :
    (rowShearMat a v).det = 1 := by
  rw [rowShearMat, Matrix.det_transpose, colShearMat_det]

/-- Two-column unipotent shear matrix `I + ∑_{p < a} u_p E_{p, a} + ∑_{q < a} v_q E_{q, b}`
(for `a < b`), used for `SL_{2n}` invariance of the Pfaffian in `Example 4.2`. -/
def twoColShearMat {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n)
    (u v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  colShearMat a (fun p => if p < a then u p else 0) *
    colShearMat b (fun q => if q < a then v q else 0)

/-- Inverse of `twoColShearMat` when `a < b`: exact entrywise negation `(-u, -v)` because the
two column-shear factors commute. -/
theorem twoColShearMat_mul_neg {n : ℕ} {R : Type*} [CommRing R] {a b : Fin n} (hab : a < b)
    (u v : Fin n → R) :
    twoColShearMat a b u v * twoColShearMat a b (-u) (-v) = 1 := by
  have hcomm :
      colShearMat b (fun q => if q < a then v q else 0) *
        colShearMat a (fun p => if p < a then -u p else 0) =
      colShearMat a (fun p => if p < a then -u p else 0) *
        colShearMat b (fun q => if q < a then v q else 0) := by
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ k : Fin n,
          colShearMat b (fun r => if r < a then v r else 0) p k *
            colShearMat a (fun r => if r < a then -u r else 0) k q =
        (if p = q then 1 else 0) +
          (if q = a ∧ p < a then -u p else 0) +
          (if q = b ∧ p < a then v p else 0) := by
      have hne : a ≠ b := ne_of_lt hab
      by_cases hqa : q = a
      · subst hqa
        rw [Finset.sum_eq_single p]
        · by_cases hpa : p < q
          · simp [hpa, ne_of_lt hpa, hne]
          · simp [hpa, hne]
        · intro k _ hkp
          have h1 : colShearMat b (fun r => if r < q then v r else 0) p k =
              if k = b ∧ p ≠ b then (if p < q then v p else 0) else 0 := by
            simp [colShearMat_apply, Ne.symm hkp]
          rw [h1]
          by_cases hkb : k = b
          · subst hkb; simp [hne.symm, lt_asymm hab]
          · simp [hkb]
        · intro h; exact absurd (Finset.mem_univ p) h
      · by_cases hqb : q = b
        · subst hqb
          rw [Finset.sum_eq_single q]
          · by_cases hpq : p = q
            · subst hpq; simp [lt_asymm hab, hne.symm]
            · by_cases hpa : p < a
              · simp [hpq, hpa, hne.symm]
              · simp [hpq, hpa, hne.symm]
          · intro k _ hkq
            simp [colShearMat_apply, hkq, hne.symm]
          · intro h; exact absurd (Finset.mem_univ q) h
        · rw [Finset.sum_eq_single q]
          · simp [hqa, hqb]
          · intro k _ hkq; simp [hqa, hkq]
          · intro h; exact absurd (Finset.mem_univ q) h
    have hR : ∑ k : Fin n,
          colShearMat a (fun r => if r < a then -u r else 0) p k *
            colShearMat b (fun r => if r < a then v r else 0) k q =
        (if p = q then 1 else 0) +
          (if q = a ∧ p < a then -u p else 0) +
          (if q = b ∧ p < a then v p else 0) := by
      have hne : a ≠ b := ne_of_lt hab
      by_cases hqb : q = b
      · subst hqb
        rw [Finset.sum_eq_single p]
        · by_cases hpa : p < a
          · simp [hpa, ne_of_lt (lt_trans hpa hab), hne.symm]
          · simp [hpa, hne.symm]
        · intro k _ hkp
          have h1 : colShearMat a (fun r => if r < a then -u r else 0) p k =
              if k = a ∧ p ≠ a then (if p < a then -u p else 0) else 0 := by
            simp [colShearMat_apply, Ne.symm hkp]
          rw [h1]
          by_cases hka : k = a
          · subst hka; simp [hne]
          · simp [hka]
        · intro h; exact absurd (Finset.mem_univ p) h
      · by_cases hqa : q = a
        · subst hqa
          rw [Finset.sum_eq_single q]
          · by_cases hpq : p = q
            · subst hpq; simp [hne]
            · by_cases hpa : p < q
              · simp [hpq, hpa, hne]
              · simp [hpq, hpa, hne]
          · intro k _ hkq
            simp [colShearMat_apply, hkq, hne]
          · intro h; exact absurd (Finset.mem_univ q) h
        · rw [Finset.sum_eq_single q]
          · simp [hqa, hqb]
          · intro k _ hkq; simp [hqb, hkq]
          · intro h; exact absurd (Finset.mem_univ q) h
    rw [hL, hR]
  unfold twoColShearMat
  have hneg1 : (fun p => if p < a then (-u) p else 0) = -(fun p => if p < a then u p else 0) := by
    funext p; by_cases h : p < a <;> simp [h]
  have hneg2 : (fun q => if q < a then (-v) q else 0) = -(fun q => if q < a then v q else 0) := by
    funext q; by_cases h : q < a <;> simp [h]
  calc
    colShearMat a (fun p => if p < a then u p else 0) *
        colShearMat b (fun q => if q < a then v q else 0) *
        (colShearMat a (fun p => if p < a then (-u) p else 0) *
          colShearMat b (fun q => if q < a then (-v) q else 0))
        = colShearMat a (fun p => if p < a then u p else 0) *
            (colShearMat b (fun q => if q < a then v q else 0) *
              colShearMat a (fun p => if p < a then -u p else 0)) *
            colShearMat b (fun q => if q < a then (-v) q else 0) := by simp [Matrix.mul_assoc]
    _ = colShearMat a (fun p => if p < a then u p else 0) *
            (colShearMat a (fun p => if p < a then -u p else 0) *
              colShearMat b (fun q => if q < a then v q else 0)) *
            colShearMat b (fun q => if q < a then (-v) q else 0) := by rw [hcomm]
    _ = (colShearMat a (fun p => if p < a then u p else 0) *
            colShearMat a (-(fun p => if p < a then u p else 0))) *
            (colShearMat b (fun q => if q < a then v q else 0) *
              colShearMat b (-(fun q => if q < a then v q else 0))) := by
          rw [← hneg1, ← hneg2]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [colShearMat_mul_neg, colShearMat_mul_neg, one_mul]

/-- Determinant of `twoColShearMat a b u v` is `1`. -/
theorem twoColShearMat_det {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n) (u v : Fin n → R) :
    (twoColShearMat a b u v).det = 1 := by
  rw [twoColShearMat, Matrix.det_mul, colShearMat_det, colShearMat_det, one_mul]

end PNP.DT14InvariantWaringCactusTheorem
