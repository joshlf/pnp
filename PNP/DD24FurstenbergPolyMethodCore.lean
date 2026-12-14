/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DD24EvalMatrixRankCore
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Rat.Cast.Order

/-!
# Dhar-Dvir (2024) Generalized `(k, m, beta)`-Furstenberg Multiplicity Bounds

This module formalizes Section 6.3 (`Claim 6.13`, `Lemma 4.1`, and `Theorem 6.14`), the flat and
Furstenberg-set definitions of Section 3 (`Definitions 3.1, 3.2, 3.5, 3.6`), `GL_n(F)` rotation
amplification, and `F_2` extension rotation (`GaloisField 2 ell`) from Manik Dhar and Zeev Dvir,
*"Linear Hashing with ell_infinity guarantees and two-sided Kakeya bounds"* (TheoretiCS Vol. 3
Art. 8, DOI `10.46298/theoretics.24.8`; FOCS 2022, DOI `10.1109/focs54457.2022.00047`):

1. **Subspaces, Affine `k`-Flats, Richness, and Furstenberg Sets (`Section 1`):**
   - Defines `subspaceSet F k n` (`L_k^*(F^n)`), `affineFlat a A` (`a + A`), `IsRichFlat`,
     `IsRealRichFlat`, `richSubspaces`, `IsFurstenbergSet`, `IsGammaFurstenbergSet`,
     `IsKakeyaSet`, and `IsTauBalanced` / `IsTauShiftBalanced` (with inclusion monotonicity).
   - Proves exact fiber proportionality `|F'| * |L_k^*(F^n)| = |F| * |VFullSet|` between
     `k`-subspaces and their ordered-basis lifts in `VFullSet`.
2. **Repaired `Claim 6.13` and Top-Homogeneous Vanishing (`Section 2`):**
   - Proves homogeneous linear-system polynomial existence (`exists_nonzero_poly_vanishing_on_set`),
     top-homogeneous derivative extraction (`eval_mvHasseDeriv_topHomog_eq_zero_of_affine_zero`),
     and the repaired `Claim 6.13` (`claim_6_13_repaired_ineq`, `claim_6_13_topHomog_vanishes`)
     using integer step `ell = q^(k - 1) * L` and explicit `M >= q^(k - 1)` guard (`t >= 1`).
   - Includes exact regression theorems refuting the unguarded `0 < gamma * q < 1` case at
     `q = 2, k = 2, gamma = 1/4, ell = 4, wt(j) = 0` (`t = 1/2, m = 14, d = 7`) and the
     printed `-1 > 0` sign typo in Claim 6.13.
3. **Finite-`L` Bounds, Pure-`Nat` Limit, `Theorem 6.14`, and `Lemma 4.1` (`Section 3`):**
   - Proves the explicit finite-`L` binomial bound (`furstenberg_finite_L_choose_bound`), the
     purely algebraic natural-number limit (`nat_poly_limit_le`), the sharp unified bound
     `furstenberg_nat_bound_all_M` covering all `M : Nat` (explicitly splitting `0 < M < q^(k-1)`
     vs `q^(k-1) <= M <= q^k` vs `q^k < M`), `Theorem 6.14` over both `Real` and `Rat`,
     `Lemma 4.1` (`k = 2`), `k = 1` Furstenberg and DKSS Kakeya corollaries, and the contrapositive
     upper-tail shift-boundedness bound.
4. **`GL_n(F)` Rotation Amplification and `F_2` Extension Rotation (`Section 4`):**
   - Proves `GL_n(F)` random rotation amplification (`gl_rotation_amplification_furstenberg`),
     general finite field extension rotation (`field_extension_rotation_furstenberg`), and the
     concrete `F_2 -> GaloisField 2 ell` Furstenberg bound (`f2_extension_rotation_furstenberg`).
-/

namespace PNP.DD24FurstenbergPolyMethodCore

open MvPolynomial PNP.DD24EvalMatrixRankCore
open scoped BigOperators Matrix

/-! ## Section 1: `k`-Subspaces, Affine `k`-Flats, Furstenberg Sets, and Shift-Balancedness -/

/-- The finite set `L_k^*(F^n)` of all `k`-dimensional subspaces of `F^n`. -/
noncomputable def subspaceSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Submodule F (Fin n → F)) :=
  letI := Classical.decEq (Submodule F (Fin n → F))
  (VFullTuples F k n).image (fun u => Submodule.span F (Set.range u))

/-- Action of `M in GL_n(F)` on a subspace `A <= F^n` via `M . A = { M v | v in A }`. -/
def glActSubspace {F : Type*} [Field F] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (A : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  A.map M.1.mulVecLin

/-- `glActSubspace M` sends `span(u)` to `span(glActTuple M u)`. -/
theorem glActSubspace_span {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (u : Tuple F k n) :
    glActSubspace M (Submodule.span F (Set.range u)) =
      Submodule.span F (Set.range (glActTuple M u)) := by
  unfold glActSubspace
  rw [Submodule.map_span]
  congr 1
  ext x
  simp [glActTuple]

/-- Multiplicativity of `glActSubspace`. -/
theorem glActSubspace_mul {F : Type*} [Field F] {n : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) F) (A : Submodule F (Fin n → F)) :
    glActSubspace (M₁ * M₂) A = glActSubspace M₁ (glActSubspace M₂ A) := by
  unfold glActSubspace
  have hcomp : (M₁ * M₂).1.mulVecLin = M₁.1.mulVecLin.comp M₂.1.mulVecLin := by
    ext v i
    simp
  rw [hcomp, Submodule.map_comp]

/-- Identity law for `glActSubspace`. -/
@[simp]
theorem glActSubspace_one {F : Type*} [Field F] {n : ℕ} (A : Submodule F (Fin n → F)) :
    glActSubspace (1 : Matrix.GeneralLinearGroup (Fin n) F) A = A := by
  unfold glActSubspace
  have hid : (1 : Matrix.GeneralLinearGroup (Fin n) F).1.mulVecLin = LinearMap.id := by
    ext v i; simp
  rw [hid, Submodule.map_id]

/-- `glActSubspace M` is injective on subspaces. -/
theorem glActSubspace_injective {F : Type*} [Field F] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (glActSubspace (F := F) M) := by
  intro A B hEq
  have h := congrArg (glActSubspace M⁻¹) hEq
  simpa [← glActSubspace_mul] using h

/-- Membership in `subspaceSet F k n` is equivalent to `Module.finrank F A = k`. -/
theorem mem_subspaceSet_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} {A : Submodule F (Fin n → F)} :
    A ∈ subspaceSet F k n ↔ Module.finrank F A = k := by
  classical
  unfold subspaceSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using finrank_span_eq_card (mem_VFullTuples.mp hu)
  · intro hdim
    let b : Module.Basis (Fin k) F A := Module.finBasisOfFinrankEq F A hdim
    let u : Tuple F k n := fun s => (b s : Fin n → F)
    have hu_li : LinearIndependent F u :=
      b.linearIndependent.map' A.subtype (Submodule.ker_subtype A)
    refine ⟨u, mem_VFullTuples.mpr hu_li, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact (b s).2
    · intro x hx
      have hrepr : ∑ s : Fin k, b.repr ⟨x, hx⟩ s • (b s : Fin n → F) = x := by
        have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at h
        simpa [SetLike.val_smul] using h
      rw [← hrepr]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- `subspaceSet F k n` is nonempty whenever `k <= n`. -/
theorem subspaceSet_nonempty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) : (subspaceSet F k n).Nonempty := by
  classical
  rcases VFullTuples_nonempty (F := F) hkn with ⟨u, hu⟩
  exact ⟨Submodule.span F (Set.range u), Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

/-- Cardinality of `subspaceSet F k n` is strictly positive whenever `k <= n`. -/
theorem card_subspaceSet_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) : 0 < (subspaceSet F k n).card :=
  Finset.card_pos.mpr (subspaceSet_nonempty hkn)

/-- `glActSubspace M` preserves `subspaceSet F k n`. -/
theorem glActSubspace_mem_subspaceSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F)
    {A : Submodule F (Fin n → F)} (hA : A ∈ subspaceSet F k n) :
    glActSubspace M A ∈ subspaceSet F k n := by
  classical
  unfold subspaceSet at hA ⊢
  rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
  rw [glActSubspace_span]
  exact Finset.mem_image.mpr ⟨glActTuple M u, glActTuple_mem_VFullTuples M hu, rfl⟩

/-- `GL_n(F)` acts transitively on `subspaceSet F k n` (when `k <= n`). -/
theorem gl_acts_transitively_on_subspaceSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {A B : Submodule F (Fin n → F)}
    (hA : A ∈ subspaceSet F k n) (hB : B ∈ subspaceSet F k n) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) F, glActSubspace M A = B := by
  classical
  unfold subspaceSet at hA hB
  rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
  obtain ⟨M, hM⟩ := gl_acts_transitively_on_VFullTuples hkn hu hv
  exact ⟨M, by rw [glActSubspace_span, hM]⟩

/-- Helper: under the transitive `GL_n(F)` action on `subspaceSet F k n`, every fiber
`{ M in GL_n(F) | glActSubspace M A = B }` satisfies `|L_k^*| * |fiber| = |GL_n(F)|`. -/
theorem card_gl_fiber_subspaceSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {A B : Submodule F (Fin n → F)}
    (hA : A ∈ subspaceSet F k n) (hB : B ∈ subspaceSet F k n) :
    letI := Classical.decEq (Submodule F (Fin n → F))
    (subspaceSet F k n).card *
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
          glActSubspace M A = B)).card =
      Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  classical
  have hsame : ∀ C ∈ subspaceSet F k n,
      (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
          glActSubspace M A = C)).card =
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
          glActSubspace M A = B)).card := by
    intro C hC
    obtain ⟨g, hg⟩ := gl_acts_transitively_on_subspaceSet hkn hC hB
    refine Finset.card_bij (fun M _ => g * M) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      rw [glActSubspace_mul, hM, hg]
    · intro M₁ _ M₂ _ hEq
      exact mul_left_cancel hEq
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      refine ⟨g⁻¹ * M, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [glActSubspace_mul, hM]
      have hinv := congrArg (glActSubspace g⁻¹) hg
      simpa [← glActSubspace_mul] using hinv.symm
  have hpart :
      ∑ C ∈ subspaceSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
            glActSubspace M A = C)).card =
        Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_eq_sum_card_fiberwise fun M _ => ?_
    exact glActSubspace_mem_subspaceSet M hA
  rw [← hpart]
  calc
    (subspaceSet F k n).card *
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
          glActSubspace M A = B)).card
      = ∑ _C ∈ subspaceSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
            glActSubspace M A = B)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ C ∈ subspaceSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
            glActSubspace M A = C)).card :=
        Finset.sum_congr rfl fun C hC => (hsame C hC).symm

/-- Lift of a family of `k`-subspaces `F <= L_k^*(F^n)` to its set of ordered-basis linear-form
vectors `F' <= VFullSet F k n`. -/
noncomputable def furstenbergLift (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ)
    (ℱ : Finset (Submodule F (Fin n → F))) : Finset (Fin n → MvPolynomial (Fin k) F) :=
  letI := Classical.decPred (fun u : Tuple F k n => Submodule.span F (Set.range u) ∈ ℱ)
  ((VFullTuples F k n).filter (fun u => Submodule.span F (Set.range u) ∈ ℱ)).image linFormVec

/-- Membership in `furstenbergLift F k n F_sub`. -/
@[simp]
theorem mem_furstenbergLift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} {ℱ : Finset (Submodule F (Fin n → F))} {x : Fin n → MvPolynomial (Fin k) F} :
    x ∈ furstenbergLift F k n ℱ ↔
      ∃ u ∈ VFullTuples F k n, Submodule.span F (Set.range u) ∈ ℱ ∧ linFormVec u = x := by
  unfold furstenbergLift
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨u, ⟨hu, hspan⟩, hEq⟩ => ⟨u, hu, hspan, hEq⟩,
    fun ⟨u, hu, hspan, hEq⟩ => ⟨u, ⟨hu, hspan⟩, hEq⟩⟩

/-- `furstenbergLift F k n F_sub` is a subset of `VFullSet F k n`. -/
theorem furstenbergLift_subset_VFullSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k n : ℕ) (ℱ : Finset (Submodule F (Fin n → F))) :
    furstenbergLift F k n ℱ ⊆ VFullSet F k n := by
  intro x hx
  rcases mem_furstenbergLift.mp hx with ⟨u, hu, _, rfl⟩
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- Exact fiber proportionality: `|furstenbergLift F_sub| * |L_k^*(F^n)| = |F_sub| * |VFullSet|`
for any `F_sub <= subspaceSet F k n` (`k <= n`). -/
theorem card_furstenbergLift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {ℱ : Finset (Submodule F (Fin n → F))}
    (hℱ : ℱ ⊆ subspaceSet F k n) :
    (furstenbergLift F k n ℱ).card * (subspaceSet F k n).card =
      ℱ.card * (VFullSet F k n).card := by
  classical
  let fiber : Submodule F (Fin n → F) → Finset (Tuple F k n) :=
    fun A => (VFullTuples F k n).filter (fun u => Submodule.span F (Set.range u) = A)
  obtain ⟨A₀, hA₀⟩ := subspaceSet_nonempty (F := F) hkn
  have hfiber_eq : ∀ A ∈ subspaceSet F k n, (fiber A).card = (fiber A₀).card := by
    intro A hA
    obtain ⟨M, hM⟩ := gl_acts_transitively_on_subspaceSet hkn hA hA₀
    refine Finset.card_bij (fun u _ => glActTuple M u) ?_ ?_ ?_
    · intro u hu
      simp only [fiber, Finset.mem_filter] at hu ⊢
      refine ⟨glActTuple_mem_VFullTuples M hu.1, ?_⟩
      rw [← glActSubspace_span, hu.2, hM]
    · intro u₁ _ u₂ _ hEq
      have h := congrArg (glActTuple M⁻¹) hEq
      simpa [← glActTuple_mul] using h
    · intro v hv
      simp only [fiber, Finset.mem_filter] at hv
      refine ⟨glActTuple M⁻¹ v, ?_, by simp [← glActTuple_mul]⟩
      simp only [fiber, Finset.mem_filter]
      refine ⟨glActTuple_mem_VFullTuples M⁻¹ hv.1, ?_⟩
      rw [← glActSubspace_span, hv.2]
      have hinv := congrArg (glActSubspace M⁻¹) hM
      simpa [← glActSubspace_mul] using hinv.symm
  have hlift_card : (furstenbergLift F k n ℱ).card = ℱ.card * (fiber A₀).card := by
    have hfilt_eq :
        (furstenbergLift F k n ℱ).card =
          ((VFullTuples F k n).filter (fun u => Submodule.span F (Set.range u) ∈ ℱ)).card := by
      unfold furstenbergLift
      rw [Finset.card_image_of_injective _ linFormVec_injective]
      congr 1
      ext u
      simp only [Finset.mem_filter]
    rw [hfilt_eq]
    have hpart :
        ((VFullTuples F k n).filter (fun u => Submodule.span F (Set.range u) ∈ ℱ)).card =
          ∑ A ∈ ℱ, (fiber A).card := by
      have hsub : ∀ u ∈ (VFullTuples F k n).filter (fun u => Submodule.span F (Set.range u) ∈ ℱ),
          Submodule.span F (Set.range u) ∈ ℱ := fun u hu => (Finset.mem_filter.mp hu).2
      rw [Finset.card_eq_sum_card_fiberwise hsub]
      refine Finset.sum_congr rfl fun A hA => ?_
      congr 1
      ext u
      simp only [fiber, Finset.mem_filter]
      exact ⟨fun ⟨⟨hu, _⟩, hspan⟩ => ⟨hu, hspan⟩, fun ⟨hu, hspan⟩ => ⟨⟨hu, hspan ▸ hA⟩, hspan⟩⟩
    rw [hpart, Finset.sum_congr rfl fun A hA => hfiber_eq A (hℱ hA), Finset.sum_const, smul_eq_mul]
  have hfull_card : (VFullSet F k n).card = (subspaceSet F k n).card * (fiber A₀).card := by
    rw [card_VFullSet]
    have hsub : ∀ u ∈ VFullTuples F k n, Submodule.span F (Set.range u) ∈ subspaceSet F k n :=
      fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hsub]
    calc
      ∑ A ∈ subspaceSet F k n, (fiber A).card
        = ∑ _A ∈ subspaceSet F k n, (fiber A₀).card := Finset.sum_congr rfl hfiber_eq
      _ = (subspaceSet F k n).card * (fiber A₀).card := by rw [Finset.sum_const, smul_eq_mul]
  rw [hlift_card, hfull_card]
  ring

/-- The affine flat `a + A = { x in F^n | x - a in A }` as a `Finset`. -/
noncomputable def affineFlat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (a : Fin n → F) (A : Submodule F (Fin n → F)) : Finset (Fin n → F) :=
  letI := Classical.decPred (fun x : Fin n → F => x - a ∈ A)
  Finset.univ.filter (fun x => x - a ∈ A)

/-- Membership in `affineFlat a A` is equivalent to `x - a in A`. -/
@[simp]
theorem mem_affineFlat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {a x : Fin n → F} {A : Submodule F (Fin n → F)} :
    x ∈ affineFlat a A ↔ x - a ∈ A := by
  simp [affineFlat]

/-- Exact cardinality of `affineFlat a A`: `|a + A| = |F|^(finrank F A)`. -/
theorem card_affineFlat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (a : Fin n → F) (A : Submodule F (Fin n → F)) :
    (affineFlat a A).card = (Fintype.card F) ^ (Module.finrank F A) := by
  classical
  have hbij : (affineFlat a A).card = Fintype.card A := by
    refine Finset.card_bij (fun x hx => (⟨x - a, mem_affineFlat.mp hx⟩ : A)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ hEq
      have hsub : x₁ - a = x₂ - a := congrArg Subtype.val hEq
      exact sub_left_injective hsub
    · intro ⟨v, hv⟩ _
      refine ⟨a + v, mem_affineFlat.mpr (by simpa using hv), Subtype.ext (by simp)⟩
  rw [hbij]
  exact Module.card_eq_pow_finrank (K := F) (V := A)

/-- Every affine `k`-flat has cardinality `q^k`. -/
theorem card_affineFlat_of_mem_subspaceSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (a : Fin n → F) {A : Submodule F (Fin n → F)} (hA : A ∈ subspaceSet F k n) :
    (affineFlat a A).card = (Fintype.card F) ^ k := by
  rw [card_affineFlat, mem_subspaceSet_iff.mp hA]

/-- Affine parametrization `t |-> c + sum_s t_s u_s` of the `k`-flat `c + span(u)`. -/
def affineParam {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → F) (u : Tuple F k n) (a : Fin k → F) : Fin n → F :=
  fun i => c i + ∑ s : Fin k, a s * u s i

/-- `affineParam c u` is injective whenever `u` is linearly independent. -/
theorem affineParam_injective {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → F) {u : Tuple F k n} (hu : LinearIndependent F u) :
    Function.Injective (affineParam c u) := by
  intro a b hEq
  have hsum : ∑ s : Fin k, (a s - b s) • u s = 0 := by
    ext i
    have hi := congrFun hEq i
    simp only [affineParam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hdiff : ∑ s : Fin k, a s * u s i = ∑ s : Fin k, b s * u s i := add_left_cancel hi
    calc
      ∑ s : Fin k, (a s - b s) * u s i
        = ∑ s : Fin k, (a s * u s i - b s * u s i) := Finset.sum_congr rfl fun s _ => sub_mul _ _ _
      _ = ∑ s : Fin k, a s * u s i - ∑ s : Fin k, b s * u s i := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hdiff
  have h0 := Fintype.linearIndependent_iff.mp hu (fun s => a s - b s) hsum
  ext s
  exact sub_eq_zero.mp (h0 s)

/-- `affineParam c u` maps `F^k` bijectively onto `affineFlat c (span u)` when `u` is linearly
independent, so the preimage of `K` has cardinality `|(c + span u) cap K|`. -/
theorem card_preimage_affineParam_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (c : Fin n → F) {u : Tuple F k n} (hu : LinearIndependent F u)
    (K : Finset (Fin n → F)) :
    (Finset.univ.filter (fun a : Fin k → F => affineParam c u a ∈ K)).card =
      (affineFlat c (Submodule.span F (Set.range u)) ∩ K).card := by
  refine Finset.card_bij (fun a _ => affineParam c u a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_inter.mpr ⟨mem_affineFlat.mpr ?_, ha⟩
    have hdiff : affineParam c u a - c = ∑ s : Fin k, a s • u s := by
      ext i
      simp [affineParam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hdiff]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro a₁ _ a₂ _ hEq
    exact affineParam_injective c hu hEq
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hflat, hxK⟩
    have hmem : x - c ∈ Submodule.span F (Set.range u) := mem_affineFlat.mp hflat
    let b := Module.Basis.span hu
    let a : Fin k → F := fun s => b.repr ⟨x - c, hmem⟩ s
    have hparam : affineParam c u a = x := by
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨x - c, hmem⟩)
      rw [Submodule.coe_sum] at hrepr
      ext i
      have hi := congrFun hrepr i
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply] at hi
      have hbas_eq : ∀ s : Fin k, (b s : Fin n → F) i = u s i := fun s =>
        congrFun (congrArg Subtype.val (Module.Basis.span_apply hu s)) i
      have hsum : ∑ s : Fin k, a s * u s i = x i - c i := by
        simpa [a, hbas_eq] using hi
      simp [affineParam, hsum]
    refine ⟨a, ?_, hparam⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hparam]

/-- Definition 3.5 (integer richness): affine flat `a + A` is `M`-rich for `K` iff
`|(a + A) cap K| >= M`. -/
def IsRichFlat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (a : Fin n → F) (A : Submodule F (Fin n → F)) (M : ℕ) : Prop :=
  M ≤ (affineFlat a A ∩ K).card

/-- Definition 3.5 (real richness): affine flat `a + A` is `m`-rich for `K` iff
`|(a + A) cap K| >= m`. -/
def IsRealRichFlat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (a : Fin n → F) (A : Submodule F (Fin n → F)) (m : ℝ) : Prop :=
  m ≤ ((affineFlat a A ∩ K).card : ℝ)

/-- Real richness at `m >= 0` is equivalent to integer richness at `Nat.ceil m`. -/
theorem isRealRichFlat_iff_natCeil {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (a : Fin n → F) (A : Submodule F (Fin n → F)) {m : ℝ} :
    IsRealRichFlat K a A m ↔ IsRichFlat K a A ⌈m⌉₊ := by
  unfold IsRealRichFlat IsRichFlat
  exact Nat.ceil_le.symm

/-- Subspaces `A in L_k^*(F^n)` that admit at least one `M`-rich affine shift `a + A` for `K`. -/
noncomputable def richSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k M : ℕ) : Finset (Submodule F (Fin n → F)) :=
  letI := Classical.decPred (fun A : Submodule F (Fin n → F) => ∃ a : Fin n → F, IsRichFlat K a A M)
  (subspaceSet F k n).filter (fun A => ∃ a : Fin n → F, IsRichFlat K a A M)

/-- Membership in `richSubspaces K k M`. -/
@[simp]
theorem mem_richSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {K : Finset (Fin n → F)} {k M : ℕ} {A : Submodule F (Fin n → F)} :
    A ∈ richSubspaces K k M ↔ A ∈ subspaceSet F k n ∧ ∃ a : Fin n → F, IsRichFlat K a A M := by
  unfold richSubspaces
  simp only [Finset.mem_filter]

/-- `richSubspaces K k M` is a subset of `subspaceSet F k n`. -/
theorem richSubspaces_subset {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k M : ℕ) :
    richSubspaces K k M ⊆ subspaceSet F k n := by
  intro A hA
  exact (mem_richSubspaces.mp hA).1

/-- Definition 3.6 (`(k, M, beta)`-Furstenberg set, integer richness threshold `M`). -/
def IsFurstenbergSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k M : ℕ) (β : ℝ) : Prop :=
  β * ((subspaceSet F k n).card : ℝ) ≤ ((richSubspaces K k M).card : ℝ)

/-- Subspaces `A in L_k^*(F^n)` admitting at least one `m`-rich shift (real threshold `m`). -/
noncomputable def realRichSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k : ℕ) (m : ℝ) : Finset (Submodule F (Fin n → F)) :=
  letI := Classical.decPred (fun A : Submodule F (Fin n → F) => ∃ a : Fin n → F, IsRealRichFlat K a A m)
  (subspaceSet F k n).filter (fun A => ∃ a : Fin n → F, IsRealRichFlat K a A m)

/-- Membership in `realRichSubspaces K k m`. -/
@[simp]
theorem mem_realRichSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {K : Finset (Fin n → F)} {k : ℕ} {m : ℝ} {A : Submodule F (Fin n → F)} :
    A ∈ realRichSubspaces K k m ↔ A ∈ subspaceSet F k n ∧ ∃ a : Fin n → F, IsRealRichFlat K a A m := by
  unfold realRichSubspaces
  simp only [Finset.mem_filter]

/-- Definition 3.6 (`(k, gamma * q^k, beta)`-Furstenberg set, real density threshold `gamma`). -/
def IsGammaFurstenbergSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k : ℕ) (γ β : ℝ) : Prop :=
  β * ((subspaceSet F k n).card : ℝ) ≤
    ((realRichSubspaces K k (γ * (Fintype.card F : ℝ) ^ k)).card : ℝ)

/-- `IsGammaFurstenbergSet K k gamma beta` is equivalent to `IsFurstenbergSet K k ceil(gamma*q^k) beta`. -/
theorem isGammaFurstenbergSet_iff_ceil {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k : ℕ) (γ β : ℝ) :
    IsGammaFurstenbergSet K k γ β ↔
      IsFurstenbergSet K k ⌈γ * (Fintype.card F : ℝ) ^ k⌉₊ β := by
  unfold IsGammaFurstenbergSet IsFurstenbergSet
  have hfilt :
      realRichSubspaces K k (γ * (Fintype.card F : ℝ) ^ k) =
        richSubspaces K k ⌈γ * (Fintype.card F : ℝ) ^ k⌉₊ := by
    ext A
    simp only [mem_realRichSubspaces, mem_richSubspaces, isRealRichFlat_iff_natCeil]
  rw [hfilt]

/-- `(k, q^k, 1)`-Furstenberg sets are `k`-dimensional Kakeya sets in `F^n`. -/
def IsKakeyaSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k : ℕ) : Prop :=
  IsFurstenbergSet K k ((Fintype.card F) ^ k) 1

/-- Expected intersection `E_k(S) = |S| / q^(n - k)` of a uniform `k`-flat with `S` (Section 3). -/
noncomputable def expectedFlatInter {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (S : Finset (Fin n → F)) (k : ℕ) : ℝ :=
  (S.card : ℝ) / (Fintype.card F : ℝ) ^ (n - k)

/-- Definition 3.1: affine `k`-flat `a + A` is `tau`-balanced with respect to `S`. -/
def IsTauBalanced {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (S : Finset (Fin n → F)) (a : Fin n → F) (A : Submodule F (Fin n → F)) (τ : ℝ) : Prop :=
  |((affineFlat a A ∩ S).card : ℝ) - expectedFlatInter S (Module.finrank F A)| ≤
    τ * expectedFlatInter S (Module.finrank F A)

/-- Definition 3.2: subspace `A` is `tau`-shift-balanced with respect to `S` if every shift `a + A`
is `tau`-balanced with respect to `S`. -/
def IsTauShiftBalanced {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (S : Finset (Fin n → F)) (A : Submodule F (Fin n → F)) (τ : ℝ) : Prop :=
  ∀ a : Fin n → F, IsTauBalanced S a A τ

/-- Section 3 monotonicity remark: if `A <= A'` and `A` is `tau`-shift-balanced for `S`, then `A'`
is also `tau`-shift-balanced for `S` (by partitioning every shift `a + A'` into `q^(k' - k)`
disjoint cosets of `A`). -/
theorem isTauShiftBalanced_mono {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {S : Finset (Fin n → F)} {A A' : Submodule F (Fin n → F)} {τ : ℝ}
    (hle : A ≤ A') (hbal : IsTauShiftBalanced S A τ) :
    IsTauShiftBalanced S A' τ := by
  classical
  intro a
  set k := Module.finrank F A
  set k' := Module.finrank F A'
  have hk_le : k ≤ k' := Submodule.finrank_mono hle
  have hk'_le : k' ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le A'
  -- Partition `a + A'` via a complementary subspace `B` of `A` inside `A'`
  let A_in : Submodule F A' := A.comap A'.subtype
  obtain ⟨B_in, hcompl⟩ := Submodule.exists_isCompl A_in
  have hfin_A_in : Module.finrank F A_in = k := by
    let eA : A_in ≃ₗ[F] A :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eA.finrank_eq
  have hfin_B : Module.finrank F B_in = k' - k := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hfin_A_in] at h
    omega
  have hcard_B : Fintype.card B_in = (Fintype.card F) ^ (k' - k) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := B_in), hfin_B]
  -- Disjoint decomposition: `(a + A') cap S = biUnion_{b in B_in} ((a + b + A) cap S)`
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset B_in) : Set B_in)
      (fun b : B_in => affineFlat (a + (b.1 : Fin n → F)) A ∩ S) := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have h1 : x - (a + (b₁.1 : Fin n → F)) ∈ A := mem_affineFlat.mp (Finset.mem_inter.mp hx₁).1
    have h2 : x - (a + (b₂.1 : Fin n → F)) ∈ A := mem_affineFlat.mp (Finset.mem_inter.mp hx₂).1
    have hdiff : ((b₂.1 : Fin n → F) - (b₁.1 : Fin n → F)) ∈ A := by
      have heq : (b₂.1 : Fin n → F) - (b₁.1 : Fin n → F) =
          (x - (a + (b₁.1 : Fin n → F))) - (x - (a + (b₂.1 : Fin n → F))) := by
        ext i; simp
      rw [heq]
      exact A.sub_mem h1 h2
    have hmemA : b₂.1 - b₁.1 ∈ A_in := hdiff
    have hmemB : b₂.1 - b₁.1 ∈ B_in := B_in.sub_mem b₂.2 b₁.2
    have hzero : b₂.1 - b₁.1 = 0 := by
      have hbot : b₂.1 - b₁.1 ∈ A_in ⊓ B_in := ⟨hmemA, hmemB⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hne (Subtype.ext (sub_eq_zero.mp hzero).symm)
  have hunion :
      affineFlat a A' ∩ S =
        Finset.univ.biUnion (fun b : B_in => affineFlat (a + (b.1 : Fin n → F)) A ∩ S) := by
    ext x
    simp only [Finset.mem_inter, mem_affineFlat, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxA', hxS⟩
      have hsum : (⟨x - a, hxA'⟩ : A') ∈ A_in ⊔ B_in := by
        rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hsum with ⟨u, hu, v, hv, huv⟩
      refine ⟨⟨v, hv⟩, ?_, hxS⟩
      have heq : x - (a + (v : Fin n → F)) = (u : Fin n → F) := by
        have hval := congrArg Subtype.val huv
        ext i
        have hi := congrFun hval i
        simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply] at hi ⊢
        rw [sub_add_eq_sub_sub, ← hi]
        ring
      rw [heq]
      exact hu
    · rintro ⟨⟨v, hv⟩, hxA, hxS⟩
      refine ⟨?_, hxS⟩
      have heq : x - a = (x - (a + (v : Fin n → F))) + (v : Fin n → F) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]
      exact A'.add_mem (hle hxA) v.2
  have hcard_sum :
      ((affineFlat a A' ∩ S).card : ℝ) =
        ∑ b : B_in, ((affineFlat (a + (b.1 : Fin n → F)) A ∩ S).card : ℝ) := by
    rw [hunion, Finset.card_biUnion hpw, Nat.cast_sum]
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_eq : expectedFlatInter S k' = (Fintype.card B_in : ℝ) * expectedFlatInter S k := by
    rw [hcard_B, expectedFlatInter, expectedFlatInter]
    have hexp : (n - k) = (n - k') + (k' - k) := by omega
    rw [hexp, pow_add]
    push_cast
    field_simp [ne_of_gt hq_pos]
  unfold IsTauBalanced
  change |((affineFlat a A' ∩ S).card : ℝ) - expectedFlatInter S k'| ≤ τ * expectedFlatInter S k'
  rw [hcard_sum, hexp_eq]
  have hsum_exp : (Fintype.card B_in : ℝ) * expectedFlatInter S k =
      ∑ _b : B_in, expectedFlatInter S k := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_exp, ← Finset.sum_sub_distrib]
  calc
    |∑ b : B_in, (((affineFlat (a + (b.1 : Fin n → F)) A ∩ S).card : ℝ) - expectedFlatInter S k)|
      ≤ ∑ b : B_in, |((affineFlat (a + (b.1 : Fin n → F)) A ∩ S).card : ℝ) - expectedFlatInter S k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : B_in, (τ * expectedFlatInter S k) :=
        Finset.sum_le_sum fun b _ => hbal (a + (b.1 : Fin n → F))
    _ = τ * ∑ _b : B_in, expectedFlatInter S k := by rw [← Finset.mul_sum]

/-! ## Section 2: Linear Existence, Top Homogeneous Part, and Repaired Claim 6.13 -/

/-- Homogeneous linear-system polynomial existence: if `|K| * choose(m - 1 + n, n) < |P|` (`m >= 1`),
there exists a nonzero polynomial `Q` supported in `P` vanishing to order `m` on every point of `K`. -/
theorem exists_nonzero_poly_vanishing_on_set {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} (hm : 1 ≤ m) (K : Finset (Fin n → F)) (P : Finset (Fin n →₀ ℕ))
    (hcard : K.card * Nat.choose (m - 1 + n) n < P.card) :
    ∃ Q : MvPolynomial (Fin n) F,
      Q ≠ 0 ∧ Q.support ⊆ P ∧ ∀ a ∈ K, vanishesToOrder Q a m := by
  let L : (P → F) →ₗ[F] (K × derivSet n m → F) :=
    { toFun := fun c ⟨a, j⟩ => MvPolynomial.eval a.1 (mvHasseDeriv j.1 (polyOfCoeffs P c))
      map_add' := fun c₁ c₂ => by
        ext ⟨a, j⟩
        dsimp only
        have hadd : polyOfCoeffs P (c₁ + c₂) = polyOfCoeffs P c₁ + polyOfCoeffs P c₂ := by
          unfold polyOfCoeffs
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.add_apply, map_add]
        rw [hadd, mvHasseDeriv_add, map_add]; rfl
      map_smul' := fun r c => by
        ext ⟨a, j⟩
        dsimp only
        have hsmul : polyOfCoeffs P (r • c) = r • polyOfCoeffs P c := by
          unfold polyOfCoeffs
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.smul_apply, MvPolynomial.smul_monomial]
        rw [hsmul, mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
        rfl }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum
    have hle : Module.finrank F (LinearMap.range L) ≤ Fintype.card (K × derivSet n m) := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range L)
    rw [hsum, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_derivSet hm] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨polyOfCoeffs P c, ?_, support_polyOfCoeffs_subset P c, ?_⟩
  · intro h0
    exact hc_ne (polyOfCoeffs_injective P (by simpa [polyOfCoeffs] using h0))
  · intro a ha j hj
    have h0 := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨⟨a, ha⟩, ⟨j, mem_derivSet.mpr hj⟩⟩
    exact h0

/-- The highest-degree homogeneous component `Q^H` of `Q`. -/
noncomputable def topHomog {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.homogeneousComponent Q.totalDegree Q

/-- Helper: `expWt e = e.degree`. -/
private theorem expWt_eq_degree {n : ℕ} (e : Fin n →₀ ℕ) : expWt e = e.degree := by
  rw [expWt_eq_finsupp_sum]
  rfl

/-- Support of `topHomog Q` is a subset of `Q.support`. -/
theorem support_topHomog_subset {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin n) R) :
    (topHomog Q).support ⊆ Q.support := by
  intro e he
  have hne : (topHomog Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [topHomog, MvPolynomial.coeff_homogeneousComponent] at hne
  by_cases h : e.degree = Q.totalDegree
  · simp only [h, ↓reduceIte] at hne
    exact MvPolynomial.mem_support_iff.mpr hne
  · simp [h] at hne

/-- If `Q != 0`, then `topHomog Q != 0`. -/
theorem topHomog_ne_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {Q : MvPolynomial (Fin n) R} (hQ : Q ≠ 0) :
    topHomog Q ≠ 0 := by
  have hne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q.support hne (fun s => s.sum fun _ k => k)
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff e) h0
  rw [topHomog, MvPolynomial.coeff_homogeneousComponent] at hc
  have hdeg : e.degree = Q.totalDegree := hmax.symm
  simp only [hdeg, ↓reduceIte] at hc
  exact MvPolynomial.mem_support_iff.mp he hc

/-- Helper: `homogeneousComponent r` vanishes on polynomials of total degree strictly less than `r`. -/
private theorem homogeneousComponent_eq_zero_of_lt {R : Type*} [CommSemiring R] {k r : ℕ}
    {p : MvPolynomial (Fin k) R} (h : p.totalDegree < r) :
    MvPolynomial.homogeneousComponent r p = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero r p h

/-- Helper: every `linFormVec u i` is homogeneous of degree `1`. -/
private theorem isHomogeneous_linFormVec {F : Type*} [Field F] {k n : ℕ}
    (u : Tuple F k n) (i : Fin n) :
    (linFormVec u i).IsHomogeneous 1 := by
  unfold linFormVec
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun s _ => ?_
  have hC : (MvPolynomial.C (u s i) : MvPolynomial (Fin k) F).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin k) (u s i)
  have hX : (MvPolynomial.X s : MvPolynomial (Fin k) F).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X F s
  simpa using hC.mul hX

/-- Helper: for any monomial `e` and any `c`, `u`, the `expWt e`-th homogeneous component of
`prod_i (C (c i) + linFormVec u i)^(e i)` equals `prod_i (linFormVec u i)^(e i)`. -/
private theorem homogeneousComponent_prod_affine_eq_linear {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → F) (u : Tuple F k n) (e : Fin n →₀ ℕ) :
    MvPolynomial.homogeneousComponent (expWt e)
        (∏ i : Fin n, (MvPolynomial.C (c i) + linFormVec u i) ^ (e i)) =
      ∏ i : Fin n, (linFormVec u i) ^ (e i) := by
  have hlin_deg : ∀ i : Fin n, (linFormVec u i).totalDegree ≤ 1 := by
    intro i
    unfold linFormVec
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun s _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have haff_deg : ∀ i : Fin n, (MvPolynomial.C (c i) + linFormVec u i).totalDegree ≤ 1 := by
    intro i
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hlin_deg i))
  -- Expand `(C (c i) + L_i)^(e i) = L_i^(e i) + R_i` with `R_i.totalDegree < e i` (when `e i >= 1`)
  have hfactor : ∀ (i : Fin n) (r : ℕ),
      ∃ rem : MvPolynomial (Fin k) F,
        (MvPolynomial.C (c i) + linFormVec u i) ^ r = (linFormVec u i) ^ r + rem ∧
        (r = 0 → rem = 0) ∧
        (0 < r → rem.totalDegree < r) := by
    intro i r
    induction r with
    | zero => exact ⟨0, by simp, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ r ih =>
      rcases ih with ⟨rem, hEq, h0, hlt⟩
      refine ⟨MvPolynomial.C (c i) * (linFormVec u i) ^ r +
        (MvPolynomial.C (c i) + linFormVec u i) * rem, ?_, fun h => absurd h (Nat.succ_ne_zero r), ?_⟩
      · rw [pow_succ, pow_succ, hEq]
        ring
      · intro _
        have h1 : (MvPolynomial.C (c i) * (linFormVec u i) ^ r).totalDegree ≤ r := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left r (hlin_deg i))
        have h2 : ((MvPolynomial.C (c i) + linFormVec u i) * rem).totalDegree < r + 1 := by
          cases r with
          | zero =>
            rw [h0 rfl, mul_zero, MvPolynomial.totalDegree_zero]
            exact Nat.zero_lt_one
          | succ r' =>
            have hrem_lt : rem.totalDegree < r' + 1 := hlt (Nat.succ_pos r')
            have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (c i) + linFormVec u i) rem
            have hdeg := haff_deg i
            omega
        exact lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt (Nat.lt_succ_of_le h1) h2)
  -- Induct over subsets `s <= Finset.univ` to decompose the product into leading homogeneous + lower degree
  have hprod_decomp : ∀ s : Finset (Fin n),
      ∃ rem : MvPolynomial (Fin k) F,
        ∏ i ∈ s, (MvPolynomial.C (c i) + linFormVec u i) ^ (e i) =
          (∏ i ∈ s, (linFormVec u i) ^ (e i)) + rem ∧
        (∑ i ∈ s, e i = 0 → rem = 0) ∧
        (0 < ∑ i ∈ s, e i → rem.totalDegree < ∑ i ∈ s, e i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp, fun _ => rfl, fun h => by simp at h⟩
    | cons a s ha ih =>
      rcases hfactor a (e a) with ⟨remA, hA_eq, hA0, hAlt⟩
      rcases ih with ⟨remS, hS_eq, hS0, hSlt⟩
      let LA := (linFormVec u a) ^ (e a)
      let LS := ∏ i ∈ s, (linFormVec u i) ^ (e i)
      have hLA_deg : LA.totalDegree ≤ e a :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e a) (hlin_deg a))
      have hLS_deg : LS.totalDegree ≤ ∑ i ∈ s, e i := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hlin_deg i))
      refine ⟨LA * remS + remA * LS + remA * remS, ?_, ?_, ?_⟩
      · rw [Finset.prod_cons, Finset.prod_cons, hA_eq, hS_eq]
        dsimp only [LA, LS]
        ring
      · intro hsum0
        rw [Finset.sum_cons] at hsum0
        have ha0 : e a = 0 := by omega
        have hs0 : ∑ i ∈ s, e i = 0 := by omega
        rw [hA0 ha0, hS0 hs0]
        simp
      · intro hsum_pos
        rw [Finset.sum_cons] at hsum_pos ⊢
        have ht1 : (LA * remS).totalDegree < e a + ∑ i ∈ s, e i := by
          by_cases hs : ∑ i ∈ s, e i = 0
          · rw [hS0 hs, mul_zero, MvPolynomial.totalDegree_zero]; exact hsum_pos
          · have h1 := MvPolynomial.totalDegree_mul LA remS
            have h2 := hSlt (Nat.pos_of_ne_zero hs)
            omega
        have ht2 : (remA * LS).totalDegree < e a + ∑ i ∈ s, e i := by
          by_cases ha' : e a = 0
          · rw [hA0 ha', zero_mul, MvPolynomial.totalDegree_zero]; exact hsum_pos
          · have h1 := MvPolynomial.totalDegree_mul remA LS
            have h2 := hAlt (Nat.pos_of_ne_zero ha')
            omega
        have ht3 : (remA * remS).totalDegree < e a + ∑ i ∈ s, e i := by
          by_cases ha' : e a = 0
          · rw [hA0 ha', zero_mul, MvPolynomial.totalDegree_zero]; exact hsum_pos
          · by_cases hs : ∑ i ∈ s, e i = 0
            · rw [hS0 hs, mul_zero, MvPolynomial.totalDegree_zero]; exact hsum_pos
            · have h1 := MvPolynomial.totalDegree_mul remA remS
              have h2 := hAlt (Nat.pos_of_ne_zero ha')
              have h3 := hSlt (Nat.pos_of_ne_zero hs)
              omega
        exact lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
          (max_lt (lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt ht1 ht2)) ht3)
  rcases hprod_decomp Finset.univ with ⟨rem, hEq, h0, hlt⟩
  rw [hEq, map_add]
  have hhom : (∏ i : Fin n, (linFormVec u i) ^ (e i)).IsHomogeneous (expWt e) := by
    unfold expWt
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
    simpa using (isHomogeneous_linFormVec u i).pow (e i)
  have hlead : MvPolynomial.homogeneousComponent (expWt e) (∏ i : Fin n, (linFormVec u i) ^ (e i)) =
      ∏ i : Fin n, (linFormVec u i) ^ (e i) := by
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    simp
  have hrem0 : MvPolynomial.homogeneousComponent (expWt e) rem = 0 := by
    by_cases hw : expWt e = 0
    · rw [h0 hw, map_zero]
    · exact homogeneousComponent_eq_zero_of_lt (hlt (Nat.pos_of_ne_zero hw))
  rw [hlead, hrem0, add_zero]

/-- Key top-homogeneous extraction lemma: if `Q^{(j)}(c + sum_s u_s t_s) = 0` identically in
`F[t_1, ..., t_k]`, then `(Q^H)^{(j)}(sum_s u_s t_s) = 0` in `F[t_1, ..., t_k]`. -/
theorem eval_mvHasseDeriv_topHomog_eq_zero_of_affine_zero {F : Type*} [Field F] {k n : ℕ}
    (Q : MvPolynomial (Fin n) F) (c : Fin n → F) (u : Tuple F k n) (j : Fin n →₀ ℕ)
    (hzero : MvPolynomial.aeval (fun i => MvPolynomial.C (c i) + linFormVec u i)
      (mvHasseDeriv j Q) = 0) :
    MvPolynomial.eval (linFormVec u)
      (MvPolynomial.map MvPolynomial.C (mvHasseDeriv j (topHomog Q))) = 0 := by
  set D := Q.totalDegree
  by_cases hj : D < expWt j
  · have hdeg : (topHomog Q).totalDegree < expWt j := by
      have hle : (topHomog Q).totalDegree ≤ D := by
        rw [totalDegree_le_iff_expWt]
        intro e he
        exact expWt_le_totalDegree (support_topHomog_subset Q he)
      omega
    rw [mvHasseDeriv_eq_zero_of_totalDegree_lt hdeg, map_zero, map_zero]
  · push Not at hj
    let Haff : Fin n → MvPolynomial (Fin k) F := fun i => MvPolynomial.C (c i) + linFormVec u i
    have hcomp_zero : MvPolynomial.homogeneousComponent (D - expWt j)
        (MvPolynomial.aeval Haff (mvHasseDeriv j Q)) = 0 := by
      rw [hzero, map_zero]
    -- Show `homogeneousComponent (D - expWt j) (aeval Haff (mvHasseDeriv j Q))` equals
    -- `aeval (linFormVec u) (mvHasseDeriv j (topHomog Q))`
    have hlin_deg : ∀ i : Fin n, (Haff i).totalDegree ≤ 1 := by
      intro i
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      unfold linFormVec
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun s _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hEq : MvPolynomial.homogeneousComponent (D - expWt j)
          (MvPolynomial.aeval Haff (mvHasseDeriv j Q)) =
        MvPolynomial.eval (linFormVec u)
          (MvPolynomial.map MvPolynomial.C (mvHasseDeriv j (topHomog Q))) := by
      -- Expand `mvHasseDeriv j Q` over its support
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      -- Compare term by term over `(mvHasseDeriv j Q).support`
      have hsupp_sub : (mvHasseDeriv j (topHomog Q)).support ⊆ (mvHasseDeriv j Q).support := by
        intro e he
        have hne : (mvHasseDeriv j (topHomog Q)).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [coeff_mvHasseDeriv, topHomog, MvPolynomial.coeff_homogeneousComponent] at hne
        by_cases hw : (e + j).degree = Q.totalDegree
        · simp only [hw, ↓reduceIte] at hne
          rw [MvPolynomial.mem_support_iff, coeff_mvHasseDeriv]
          exact hne
        · simp only [hw, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at hne
      have hterm_eq : ∀ e ∈ (mvHasseDeriv j Q).support,
          MvPolynomial.homogeneousComponent (D - expWt j)
              ((algebraMap F (MvPolynomial (Fin k) F)) ((mvHasseDeriv j Q).coeff e) *
                ∏ i : Fin n, Haff i ^ e i) =
            MvPolynomial.C ((mvHasseDeriv j (topHomog Q)).coeff e) *
              ∏ i : Fin n, (linFormVec u i) ^ e i := by
        intro e he
        have hle_deg : expWt e ≤ D - expWt j :=
          (expWt_le_totalDegree he).trans (totalDegree_mvHasseDeriv_le j Q)
        by_cases hwt_eq : expWt e = D - expWt j
        · have hcoeff_eq : (mvHasseDeriv j Q).coeff e = (mvHasseDeriv j (topHomog Q)).coeff e := by
            rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, topHomog,
              MvPolynomial.coeff_homogeneousComponent]
            have hdeg_eq : (e + j).degree = Q.totalDegree := by
              rw [← expWt_eq_degree, expWt_add]; omega
            simp [hdeg_eq]
          rw [hcoeff_eq, MvPolynomial.algebraMap_eq, MvPolynomial.homogeneousComponent_C_mul]
          rw [← hwt_eq, homogeneousComponent_prod_affine_eq_linear c u e]
        · have hwt_lt : expWt e < D - expWt j := lt_of_le_of_ne hle_deg hwt_eq
          have htop0 : (mvHasseDeriv j (topHomog Q)).coeff e = 0 := by
            rw [coeff_mvHasseDeriv, topHomog, MvPolynomial.coeff_homogeneousComponent]
            have hne_D : (e + j).degree ≠ Q.totalDegree := by
              rw [← expWt_eq_degree, expWt_add]; omega
            simp only [hne_D, ↓reduceIte, mul_zero]
          rw [htop0, map_zero, zero_mul, MvPolynomial.algebraMap_eq]
          have hdeg_lt : (MvPolynomial.C ((mvHasseDeriv j Q).coeff e) *
              ∏ i : Fin n, Haff i ^ e i).totalDegree < D - expWt j := by
            refine lt_of_le_of_lt ((MvPolynomial.totalDegree_mul _ _).trans ?_) hwt_lt
            simp only [MvPolynomial.totalDegree_C, zero_add]
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            unfold expWt
            refine Finset.sum_le_sum fun i _ => ?_
            exact (MvPolynomial.totalDegree_pow _ _).trans
              (by simpa using Nat.mul_le_mul_left (e i) (hlin_deg i))
          exact homogeneousComponent_eq_zero_of_lt hdeg_lt
      calc
        ∑ e ∈ (mvHasseDeriv j Q).support,
            MvPolynomial.homogeneousComponent (D - expWt j)
              ((algebraMap F (MvPolynomial (Fin k) F)) ((mvHasseDeriv j Q).coeff e) *
                ∏ i : Fin n, Haff i ^ e i)
          = ∑ e ∈ (mvHasseDeriv j Q).support,
              MvPolynomial.C ((mvHasseDeriv j (topHomog Q)).coeff e) *
                ∏ i : Fin n, (linFormVec u i) ^ e i := Finset.sum_congr rfl hterm_eq
        _ = ∑ e ∈ (mvHasseDeriv j (topHomog Q)).support,
              MvPolynomial.C ((mvHasseDeriv j (topHomog Q)).coeff e) *
                ∏ i : Fin n, (linFormVec u i) ^ e i := by
            symm
            refine Finset.sum_subset hsupp_sub fun e _ hnot => ?_
            have h0 : (mvHasseDeriv j (topHomog Q)).coeff e = 0 :=
              MvPolynomial.notMem_support_iff.mp hnot
            rw [h0, map_zero, zero_mul]
    rw [← hEq, hcomp_zero]

/-- Repaired Claim 6.13 core arithmetic contradiction: for `q >= 1`, `1 <= k`, `q^(k-1) <= M`,
`1 <= L`, `d = q^k * M * L - 1`, `m = (q^(2*k-1) + M - q^(k-1)) * L`, and any `w < M * L`,
the Schwartz-Zippel inequality `(m - w) * M <= (d - w) * q^(k-1)` is impossible. -/
theorem claim_6_13_repaired_ineq {q k M L w : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hM : q ^ (k - 1) ≤ M) (hL : 1 ≤ L) (hw : w < M * L) :
    ¬ (((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L - w) * M ≤
        (q ^ k * M * L - 1 - w) * q ^ (k - 1)) := by
  intro hle
  have hqk1_pos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q hq
  have hM_pos : 1 ≤ M := le_trans hqk1_pos hM
  have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  have hq2k : q ^ (2 * k - 1) = q ^ k * q ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hq2k_ge : q ^ (k - 1) ≤ q ^ (2 * k - 1) := by
    rw [hq2k]
    exact Nat.le_mul_of_pos_left _ hqk_pos
  have hm_ge_w : w ≤ (q ^ (2 * k - 1) + M - q ^ (k - 1)) * L := by
    have h1 : M ≤ q ^ (2 * k - 1) + M - q ^ (k - 1) := by omega
    have h2 : M * L ≤ (q ^ (2 * k - 1) + M - q ^ (k - 1)) * L := Nat.mul_le_mul_right L h1
    omega
  have hd_ge_w : w ≤ q ^ k * M * L - 1 := by
    have h1 : M * L ≤ q ^ k * M * L := by
      have : 1 * (M * L) ≤ q ^ k * (M * L) := Nat.mul_le_mul_right (M * L) hqk_pos
      simpa [mul_assoc] using this
    omega
  have hqkML_pos : 1 ≤ q ^ k * M * L := by
    have : 1 ≤ M * L := Nat.mul_le_mul hM_pos hL
    have : 1 * 1 ≤ q ^ k * (M * L) := Nat.mul_le_mul hqk_pos this
    simpa [mul_assoc] using this
  -- Rewrite into additive form without `Nat` subtraction underflow
  set m := (q ^ (2 * k - 1) + M - q ^ (k - 1)) * L
  set d := q ^ k * M * L - 1
  have hstep1 : m * M ≤ d * q ^ (k - 1) + w * (M - q ^ (k - 1)) := by
    have h1 : (m - w) * M + w * M = m * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hm_ge_w]
    have h2 : (d - w) * q ^ (k - 1) + w * q ^ (k - 1) = d * q ^ (k - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd_ge_w]
    have h3 : w * M = w * q ^ (k - 1) + w * (M - q ^ (k - 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hM]
    omega
  have hstep2 : w * (M - q ^ (k - 1)) ≤ M * L * (M - q ^ (k - 1)) :=
    Nat.mul_le_mul_right (M - q ^ (k - 1)) (Nat.le_of_lt hw)
  have hstep3 : d * q ^ (k - 1) + M * L * (M - q ^ (k - 1)) + q ^ (k - 1) = m * M := by
    have hd_add : (d + 1) * q ^ (k - 1) = q ^ k * M * L * q ^ (k - 1) := by
      rw [Nat.sub_add_cancel hqkML_pos]
    have hsub_add : (q ^ (2 * k - 1) + M - q ^ (k - 1)) = q ^ (2 * k - 1) + (M - q ^ (k - 1)) := by
      omega
    calc
      d * q ^ (k - 1) + M * L * (M - q ^ (k - 1)) + q ^ (k - 1)
        = (d + 1) * q ^ (k - 1) + M * L * (M - q ^ (k - 1)) := by ring
      _ = q ^ k * M * L * q ^ (k - 1) + M * L * (M - q ^ (k - 1)) := by rw [hd_add]
      _ = (q ^ k * q ^ (k - 1) + (M - q ^ (k - 1))) * L * M := by ring
      _ = (q ^ (2 * k - 1) + (M - q ^ (k - 1))) * L * M := by rw [← hq2k]
      _ = m * M := by simp only [m, hsub_add]
  omega

/-- Repaired Claim 6.13: if `Q` of degree `<= d = q^k * M * L - 1` vanishes to order
`m = (q^(2*k-1) + M - q^(k-1)) * L` on `K` (`M >= q^(k-1)`, `L >= 1`), then `Q^H` vanishes to
order `M * L` at `linFormVec u` for every linearly independent `k`-tuple `u` whose span has an
`M`-rich shift for `K`. -/
theorem claim_6_13_topHomog_vanishes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M L : ℕ} (hk : 1 ≤ k) (hM : (Fintype.card F) ^ (k - 1) ≤ M) (hL : 1 ≤ L)
    {K : Finset (Fin n → F)} {Q : MvPolynomial (Fin n) F}
    (hQ_deg : Q.totalDegree ≤ (Fintype.card F) ^ k * M * L - 1)
    (hQ_van : ∀ a ∈ K, vanishesToOrder Q a
      (((Fintype.card F) ^ (2 * k - 1) + M - (Fintype.card F) ^ (k - 1)) * L))
    {u : Tuple F k n} (hu : LinearIndependent F u)
    {c : Fin n → F} (hrich : IsRichFlat K c (Submodule.span F (Set.range u)) M) :
    vanishesToOrder (MvPolynomial.map MvPolynomial.C (topHomog Q)) (linFormVec u) (M * L) := by
  intro j hj
  rw [mvHasseDeriv_map]
  refine eval_mvHasseDeriv_topHomog_eq_zero_of_affine_zero Q c u j ?_
  let Haff : Fin n → MvPolynomial (Fin k) F := fun i => MvPolynomial.C (c i) + linFormVec u i
  let g : MvPolynomial (Fin k) F := MvPolynomial.aeval Haff (mvHasseDeriv j Q)
  by_contra hg_ne
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  set m := (q ^ (2 * k - 1) + M - q ^ (k - 1)) * L
  set d := q ^ k * M * L - 1
  -- Total degree of `g` is at most `d - expWt j`
  have hg_deg : g.totalDegree ≤ d - expWt j := by
    have hlin : ∀ i : Fin n, (Haff i).totalDegree ≤ 1 := by
      intro i
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      unfold linFormVec
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun s _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    dsimp only [g]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun e he => ?_
    rw [MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∑ i : Fin n, (Haff i ^ e i).totalDegree ≤ expWt e := by
      unfold expWt
      refine Finset.sum_le_sum fun i _ => ?_
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left (e i) (hlin i))
    exact h1.trans ((expWt_le_totalDegree he).trans
      ((totalDegree_mvHasseDeriv_le j Q).trans (Nat.sub_le_sub_right hQ_deg (expWt j))))
  -- For every `a in F^k` with `affineParam c u a in K`, `polyMult g a >= m - expWt j`
  let preK : Finset (Fin k → F) := Finset.univ.filter (fun a => affineParam c u a ∈ K)
  have hpre_card : M ≤ preK.card := by
    rw [card_preimage_affineParam_eq c hu K]
    exact hrich
  have hmult_ge : ∀ a ∈ preK, m - expWt j ≤ polyMult g a := by
    intro a ha
    have haK : affineParam c u a ∈ K := (Finset.mem_filter.mp ha).2
    have hvan_j : vanishesToOrder (mvHasseDeriv j Q) (affineParam c u a) (m - expWt j) :=
      vanishesToOrder_hasseDeriv j (hQ_van _ haK)
    have hev_Haff : (fun i => MvPolynomial.eval a (Haff i)) = affineParam c u a := by
      ext i
      simp [Haff, linFormVec, affineParam, map_sum, map_mul, mul_comm]
    rw [le_polyMult_iff_vanishesToOrder hg_ne]
    refine lemma_6_4_vanishesToOrder_comp (mvHasseDeriv j Q) Haff a ?_
    rw [hev_Haff]
    exact hvan_j
  -- Apply Lemma 6.5 (Multiplicity Schwartz-Zippel) to `g` on `F^k`
  have hsz := lemma_6_5_mult_schwartz_zippel k (d - expWt j) g hg_ne hg_deg Finset.univ
  have hpi_eq : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset F)) = Finset.univ := by
    ext a; simp
  rw [hpi_eq, Finset.card_univ] at hsz
  have hlow : (m - expWt j) * M ≤ ∑ a : Fin k → F, polyMult g a := by
    calc
      (m - expWt j) * M
        ≤ (m - expWt j) * preK.card := Nat.mul_le_mul_left _ hpre_card
      _ = ∑ _a ∈ preK, (m - expWt j) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ preK, polyMult g a := Finset.sum_le_sum hmult_ge
      _ ≤ ∑ a ∈ Finset.univ, polyMult g a :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact claim_6_13_repaired_ineq hq hk hM hL hj (hlow.trans hsz)

/-- Erratum regression (small-`gamma * q` boundary of Claim 6.13): for `q = 2, k = 2, gamma = 1/4,
ell = 4` (`t = 1/2, m = 14, d = 7`), the unguarded Claim 6.13 inequality `d + wt(j) * (t - 1) >= m * t`
actually holds at `wt(j) = 0` (`7 >= 7`), demonstrating why the `0 < gamma * q < 1` vs `1 <= gamma * q`
case split is mathematically required. -/
theorem erratum_small_gamma_q_claim_6_13_counterexample :
    let q : ℚ := 2
    let γ : ℚ := 1 / 4
    let ℓ : ℚ := 4
    let t : ℚ := γ * q
    let m : ℚ := (q ^ 2 + t - 1) * ℓ
    let d : ℚ := q ^ 2 * t * ℓ - 1
    t = 1 / 2 ∧ m = 14 ∧ d = 7 ∧ d + (0 : ℚ) * (t - 1) ≥ m * t := by
  norm_num

/-- Erratum regression (Claim 6.13 published sign typo): the printed inequality
`q^2 * t * ell - 1 + (t - 1) * t * ell > q^2 * t * ell + (t - 1) * t * ell` is false for all
`q, t, ell : Rat`, whereas the repaired strict `<` inequality holds universally. -/
theorem erratum_claim_6_13_sign_typo_refuted (q t ℓ : ℚ) :
    ¬ (q ^ 2 * t * ℓ - 1 + (t - 1) * t * ℓ > q ^ 2 * t * ℓ + (t - 1) * t * ℓ) ∧
      q ^ 2 * t * ℓ - 1 + (t - 1) * t * ℓ < q ^ 2 * t * ℓ + (t - 1) * t * ℓ := by
  constructor <;> linarith

/-! ## Section 3: Finite-`L` Bounds, Pure-`Nat` Limit, `Theorem 6.14`, and `Lemma 4.1` -/

/-- Explicit finite-`L` binomial Furstenberg bound (`ell = q^(k - 1) * L`): for `1 <= k <= n`,
`q^(k - 1) <= M`, and `1 <= L`,
`|richSubspaces K k M| * choose(q^k * M * L - 1 + n, n) <= |L_k^*(F^n)| * |K| * choose(m + n - 1, n)`. -/
theorem furstenberg_finite_L_choose_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M L : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hM : (Fintype.card F) ^ (k - 1) ≤ M) (hL : 1 ≤ L)
    (K : Finset (Fin n → F)) :
    (richSubspaces K k M).card * Nat.choose ((Fintype.card F) ^ k * M * L - 1 + n) n ≤
      (subspaceSet F k n).card * K.card *
        Nat.choose (((Fintype.card F) ^ (2 * k - 1) + M - (Fintype.card F) ^ (k - 1)) * L + n - 1) n := by
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  have hqk1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q hq
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  have hM_pos : 1 ≤ M := le_trans hqk1 hM
  set r := M * L
  set d := q ^ k * M * L - 1
  set m := (q ^ (2 * k - 1) + M - q ^ (k - 1)) * L
  have hr_pos : 1 ≤ r := Nat.mul_le_mul hM_pos hL
  have hd_lt : d < r * q ^ k := by
    have hprod : 1 ≤ q ^ k * M * L := by
      have : 1 * 1 ≤ q ^ k * (M * L) := Nat.mul_le_mul hqk hr_pos
      simpa [mul_assoc] using this
    have heq : q ^ k * M * L = r * q ^ k := by ring
    omega
  have hm_pos : 1 ≤ m := by
    have hq2k : q ^ (2 * k - 1) = q ^ k * q ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    have hq2k_ge : q ^ (k - 1) ≤ q ^ (2 * k - 1) := by
      rw [hq2k]; exact Nat.le_mul_of_pos_left _ hqk
    have h1 : 1 ≤ q ^ (2 * k - 1) + M - q ^ (k - 1) := by omega
    exact Nat.mul_le_mul h1 hL
  let ℱ := richSubspaces K k M
  let S := furstenbergLift F k n ℱ
  obtain ⟨P, hP_sub, hP_card, hP_nonvan⟩ :=
    corollary_6_12_good_monom_subset (F := F) hkn hd_lt S (furstenbergLift_subset_VFullSet F k n ℱ)
  have hP_le : P.card ≤ K.card * Nat.choose (m - 1 + n) n := by
    by_contra hgt
    push Not at hgt
    obtain ⟨Q, hQ_ne, hQ_supp, hQ_van⟩ := exists_nonzero_poly_vanishing_on_set hm_pos K P hgt
    have hQ_deg : Q.totalDegree ≤ d := by
      rw [totalDegree_le_iff_expWt]
      intro e he
      exact mem_monomSet.mp (hP_sub (hQ_supp he))
    have hQH_van : ∀ x ∈ S, vanishesToOrder (MvPolynomial.map MvPolynomial.C (topHomog Q)) x r := by
      intro x hx
      rcases mem_furstenbergLift.mp hx with ⟨u, hu_full, hu_rich, rfl⟩
      rcases (mem_richSubspaces.mp hu_rich).2 with ⟨c, hrich⟩
      exact claim_6_13_topHomog_vanishes hk hM hL hQ_deg hQ_van (mem_VFullTuples.mp hu_full) hrich
    have hQH_zero := hP_nonvan (topHomog Q) ((support_topHomog_subset Q).trans hQ_supp) hQH_van
    exact topHomog_ne_zero hQ_ne hQH_zero
  have hlift := card_furstenbergLift (F := F) hkn (richSubspaces_subset K k M)
  have hV_pos : 0 < (VFullSet F k n).card := card_VFullSet_pos hkn
  have hmn : m - 1 + n = m + n - 1 := by omega
  have hmul :
      ℱ.card * Nat.choose (d + n) n * (VFullSet F k n).card ≤
        (subspaceSet F k n).card * K.card * Nat.choose (m + n - 1) n * (VFullSet F k n).card := by
    calc
      ℱ.card * Nat.choose (d + n) n * (VFullSet F k n).card
        = (ℱ.card * (VFullSet F k n).card) * Nat.choose (d + n) n := by ring
      _ = (S.card * (subspaceSet F k n).card) * Nat.choose (d + n) n := by rw [hlift]
      _ = (subspaceSet F k n).card * (S.card * Nat.choose (d + n) n) := by ring
      _ ≤ (subspaceSet F k n).card * ((VFullSet F k n).card * P.card) :=
          Nat.mul_le_mul_left _ hP_card
      _ ≤ (subspaceSet F k n).card * ((VFullSet F k n).card * (K.card * Nat.choose (m - 1 + n) n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_le)
      _ = (subspaceSet F k n).card * K.card * Nat.choose (m + n - 1) n * (VFullSet F k n).card := by
          rw [hmn]; ring
  exact Nat.le_of_mul_le_mul_right hmul hV_pos

/-- Helper: for `A >= 1`, `A^n <= choose(A - 1 + n, n) * n!`. -/
private theorem pow_le_choose_mul_factorial (A n : ℕ) (hA : 1 ≤ A) :
    A ^ n ≤ Nat.choose (A - 1 + n) n * n.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have haux : ∀ k : ℕ, A ^ k ≤ (A - 1 + k).descFactorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : A - 1 + (k + 1) = (A - 1 + k) + 1 := by omega
      rw [heq, Nat.succ_descFactorial_succ, pow_succ']
      have hge : A ≤ (A - 1 + k) + 1 := by omega
      exact Nat.mul_le_mul hge ih
  exact haux n

/-- Helper: `choose(B + n - 1, n) * n! <= (B + n)^n`. -/
private theorem choose_mul_factorial_le_pow (B n : ℕ) :
    Nat.choose (B + n - 1) n * n.factorial ≤ (B + n) ^ n := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    (B + n - 1).descFactorial n
      ≤ (B + n - 1) ^ n := Nat.descFactorial_le_pow (B + n - 1) n
    _ ≤ (B + n) ^ n := Nat.pow_le_pow_left (Nat.sub_le _ _) n

/-- Pure natural-number polynomial limit lemma: if `X * (A * L)^n <= Y * (B * L + n)^n` holds for
every `L >= 1` (with `n >= 1`), then `X * A^n <= Y * B^n`. -/
theorem nat_poly_limit_le {n X Y A B : ℕ} (hn : 1 ≤ n)
    (h : ∀ L : ℕ, 1 ≤ L → X * (A * L) ^ n ≤ Y * (B * L + n) ^ n) :
    X * A ^ n ≤ Y * B ^ n := by
  by_contra hgt
  push Not at hgt
  have hge : Y * B ^ n + 1 ≤ X * A ^ n := hgt
  -- For any `L >= 1`, `(B * L + n)^n <= B^n * L^n + (B + n)^n * L^(n - 1)`
  have hexp_bound : ∀ L : ℕ, 1 ≤ L → (B * L + n) ^ n ≤ B ^ n * L ^ n + (B + n) ^ n * L ^ (n - 1) := by
    intro L hL
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.cast_id]
    have hlead : (B * L) ^ n * n ^ (n - n) * Nat.choose n n = B ^ n * L ^ n := by
      simp [mul_pow]
    rw [hlead, add_comm]
    refine Nat.add_le_add_left ?_ _
    have htail :
        ∑ m ∈ Finset.range n, (B * L) ^ m * n ^ (n - m) * Nat.choose n m ≤
          ∑ m ∈ Finset.range n, (B ^ m * n ^ (n - m) * Nat.choose n m) * L ^ (n - 1) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_le : m ≤ n - 1 := by
        have := Finset.mem_range.mp hm
        omega
      have hpow_le : L ^ m ≤ L ^ (n - 1) := Nat.pow_le_pow_right hL hm_le
      calc
        (B * L) ^ m * n ^ (n - m) * Nat.choose n m
          = (B ^ m * n ^ (n - m) * Nat.choose n m) * L ^ m := by rw [mul_pow]; ring
        _ ≤ (B ^ m * n ^ (n - m) * Nat.choose n m) * L ^ (n - 1) :=
            Nat.mul_le_mul_left _ hpow_le
    refine htail.trans ?_
    rw [← Finset.sum_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hfull : (B + n) ^ n = ∑ m ∈ Finset.range (n + 1), B ^ m * n ^ (n - m) * Nat.choose n m := by
      simpa using add_pow B n n
    rw [hfull, Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  set L := Y * (B + n) ^ n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hmain := h L hL
  have hup := hexp_bound L hL
  have hL_pow : L ^ n = L * L ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => simp [pow_succ']
  have hL_pos : 0 < L ^ (n - 1) := pow_pos hL (n - 1)
  have hcontra : (Y * B ^ n + 1) * L ^ n ≤ Y * B ^ n * L ^ n + Y * (B + n) ^ n * L ^ (n - 1) := by
    calc
      (Y * B ^ n + 1) * L ^ n
        ≤ (X * A ^ n) * L ^ n := Nat.mul_le_mul_right _ hge
      _ = X * (A * L) ^ n := by rw [mul_pow]; ring
      _ ≤ Y * (B * L + n) ^ n := hmain
      _ ≤ Y * (B ^ n * L ^ n + (B + n) ^ n * L ^ (n - 1)) := Nat.mul_le_mul_left Y hup
      _ = Y * B ^ n * L ^ n + Y * (B + n) ^ n * L ^ (n - 1) := by ring
  have hcancel : L ^ n ≤ Y * (B + n) ^ n * L ^ (n - 1) := by
    have : Y * B ^ n * L ^ n + L ^ n ≤ Y * B ^ n * L ^ n + Y * (B + n) ^ n * L ^ (n - 1) := by
      simpa [add_mul, one_mul] using hcontra
    exact Nat.le_of_add_le_add_left this
  rw [hL_pow] at hcancel
  have hL_le : L ≤ Y * (B + n) ^ n := Nat.le_of_mul_le_mul_right hcancel hL_pos
  omega

/-- Sharp asymptotic natural-number Furstenberg bound (`M >= q^(k - 1)`):
`|richSubspaces K k M| * (q^k * M)^n <= |L_k^*(F^n)| * |K| * (q^(2*k-1) + M - q^(k-1))^n`. -/
theorem furstenberg_sharp_nat_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hM : (Fintype.card F) ^ (k - 1) ≤ M)
    (K : Finset (Fin n → F)) :
    (richSubspaces K k M).card * ((Fintype.card F) ^ k * M) ^ n ≤
      (subspaceSet F k n).card * K.card *
        ((Fintype.card F) ^ (2 * k - 1) + M - (Fintype.card F) ^ (k - 1)) ^ n := by
  have hn : 1 ≤ n := le_trans hk hkn
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  have hM_pos : 1 ≤ M := le_trans (Nat.one_le_pow (k - 1) q hq) hM
  refine nat_poly_limit_le hn fun L hL => ?_
  have hfin := furstenberg_finite_L_choose_bound hk hkn hM hL K
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hA_pos : 1 ≤ q ^ k * M * L := by
    have : 1 ≤ M * L := Nat.mul_le_mul hM_pos hL
    have : 1 * 1 ≤ q ^ k * (M * L) := Nat.mul_le_mul hqk this
    simpa [mul_assoc] using this
  have hlow := pow_le_choose_mul_factorial (q ^ k * M * L) n hA_pos
  have hup := choose_mul_factorial_le_pow ((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L) n
  calc
    (richSubspaces K k M).card * (q ^ k * M * L) ^ n
      ≤ (richSubspaces K k M).card * (Nat.choose (q ^ k * M * L - 1 + n) n * n.factorial) :=
        Nat.mul_le_mul_left _ hlow
    _ = ((richSubspaces K k M).card * Nat.choose (q ^ k * M * L - 1 + n) n) * n.factorial := by ring
    _ ≤ ((subspaceSet F k n).card * K.card *
          Nat.choose ((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L + n - 1) n) * n.factorial :=
        Nat.mul_le_mul_right _ hfin
    _ = (subspaceSet F k n).card * K.card *
          (Nat.choose ((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L + n - 1) n * n.factorial) := by ring
    _ ≤ (subspaceSet F k n).card * K.card * ((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L + n) ^ n :=
        Nat.mul_le_mul_left _ hup

/-- Unified natural-number Furstenberg bound holding for ALL `M : Nat` (explicitly handling
`M = 0`, `1 <= M < q^(k-1)` via trivial `|K| >= 1`, `q^(k-1) <= M <= q^k` via
`furstenberg_sharp_nat_bound`, and `q^k < M` via empty `richSubspaces`):
`|richSubspaces K k M| * M^n <= |L_k^*(F^n)| * |K| * (q^(k-1) + 1)^n`. -/
theorem furstenberg_nat_bound_all_M {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (M : ℕ) (K : Finset (Fin n → F)) :
    (richSubspaces K k M).card * M ^ n ≤
      (subspaceSet F k n).card * K.card * ((Fintype.card F) ^ (k - 1) + 1) ^ n := by
  set q := Fintype.card F
  have hn : 1 ≤ n := le_trans hk hkn
  by_cases hM0 : M = 0
  · subst hM0
    have h0 : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · by_cases hM_small : M < q ^ (k - 1)
    · -- Case `0 < M < q^(k - 1)`: if `richSubspaces` is nonempty then `|K| >= M >= 1`
      by_cases hemp : (richSubspaces K k M).card = 0
      · rw [hemp, zero_mul]; exact Nat.zero_le _
      · obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        rcases (mem_richSubspaces.mp hA).2 with ⟨a, hrich⟩
        have hK_ge1 : 1 ≤ K.card := by
          have hM_ge1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
          have hsub : (affineFlat a A ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
          exact hM_ge1.trans (hrich.trans hsub)
        have hrich_le : (richSubspaces K k M).card ≤ (subspaceSet F k n).card :=
          Finset.card_le_card (richSubspaces_subset K k M)
        have hM_le : M ≤ q ^ (k - 1) + 1 := by omega
        calc
          (richSubspaces K k M).card * M ^ n
            ≤ (subspaceSet F k n).card * (q ^ (k - 1) + 1) ^ n :=
              Nat.mul_le_mul hrich_le (Nat.pow_le_pow_left hM_le n)
          _ = (subspaceSet F k n).card * 1 * (q ^ (k - 1) + 1) ^ n := by ring
          _ ≤ (subspaceSet F k n).card * K.card * (q ^ (k - 1) + 1) ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_ge1)
    · push Not at hM_small
      by_cases hM_big : q ^ k < M
      · -- Case `M > q^k`: no `k`-flat can have `M` points, so `richSubspaces = empty`
        have hemp : richSubspaces K k M = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro A hA
          rcases mem_richSubspaces.mp hA with ⟨hA_sub, a, hrich⟩
          have hle : (affineFlat a A ∩ K).card ≤ q ^ k := by
            have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := affineFlat a A) (s₂ := K))
            rwa [card_affineFlat_of_mem_subspaceSet a hA_sub] at h1
          have := hrich.trans hle
          omega
        rw [hemp, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
      · -- Main case `q^(k - 1) <= M <= q^k`
        push Not at hM_big
        have hsharp := furstenberg_sharp_nat_bound hk hkn hM_small K
        have hq2k : q ^ (2 * k - 1) = q ^ k * q ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        have hB_le : q ^ (2 * k - 1) + M - q ^ (k - 1) ≤ q ^ k * (q ^ (k - 1) + 1) := by
          rw [hq2k, Nat.mul_add, mul_one]
          omega
        have hqk_pos : 0 < (q ^ k) ^ n := pow_pos (pow_pos Fintype.card_pos k) n
        have hprod :
            (richSubspaces K k M).card * M ^ n * (q ^ k) ^ n ≤
              (subspaceSet F k n).card * K.card * (q ^ (k - 1) + 1) ^ n * (q ^ k) ^ n := by
          calc
            (richSubspaces K k M).card * M ^ n * (q ^ k) ^ n
              = (richSubspaces K k M).card * (q ^ k * M) ^ n := by rw [mul_pow]; ring
            _ ≤ (subspaceSet F k n).card * K.card * (q ^ (2 * k - 1) + M - q ^ (k - 1)) ^ n := hsharp
            _ ≤ (subspaceSet F k n).card * K.card * (q ^ k * (q ^ (k - 1) + 1)) ^ n :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB_le n)
            _ = (subspaceSet F k n).card * K.card * (q ^ (k - 1) + 1) ^ n * (q ^ k) ^ n := by
                rw [mul_pow]; ring
        exact Nat.le_of_mul_le_mul_right hprod hqk_pos

/-- Theorem 6.14 (Size of `(k, gamma * q^k, beta)`-Furstenberg sets over any finite field `F`):
for all `1 <= k <= n`, `gamma, beta in [0, 1]`, every `(k, gamma * q^k, beta)`-Furstenberg set
`K <= F^n` satisfies `|K| >= beta * gamma^n * q^n * (1 + 1 / q^(k - 1))^(-n)`. -/
theorem theorem_6_14_furstenberg_size {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → F)} (hF : IsGammaFurstenbergSet K k γ β) :
    β * γ ^ n * (Fintype.card F : ℝ) ^ n *
        (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ) := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk1_pos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := pow_pos hq_pos (k - 1)
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  have hden_pos : (0 : ℝ) < ((q ^ (k - 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (q ^ (k - 1))
  have hfrac : (q : ℝ) * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ =
      (q : ℝ) ^ k / ((q ^ (k - 1) + 1 : ℕ) : ℝ) := by
    have hpow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    push_cast
    rw [hpow]
    field_simp [ne_of_gt hqk1_pos]
  -- Explicit case split on `gamma * q < 1` vs `1 <= gamma * q`
  by_cases hsmall : γ * (q : ℝ) < 1
  · by_cases hzero : β = 0 ∨ γ = 0
    · rcases hzero with rfl | rfl
      · simp
      · have hn : n ≠ 0 := by omega
        simp [zero_pow hn]
    · push Not at hzero
      rcases hzero with ⟨hβ_ne, hγ_ne⟩
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_ne)
      have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_ne)
      have hF' := (isGammaFurstenbergSet_iff_ceil K k γ β).mp hF
      set M := ⌈γ * (q : ℝ) ^ k⌉₊
      have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < γ * (q : ℝ) ^ k := mul_pos hγ_pos hqk_pos
        linarith)
      have hsub_pos : (0 : ℝ) < ((subspaceSet F k n).card : ℝ) :=
        Nat.cast_pos.mpr (card_subspaceSet_pos hkn)
      have hrich_pos : 0 < (richSubspaces K k M).card := by
        have hmul_pos : (0 : ℝ) < β * ((subspaceSet F k n).card : ℝ) := mul_pos hβ_pos hsub_pos
        have hlt : (0 : ℝ) < ((richSubspaces K k M).card : ℝ) := lt_of_lt_of_le hmul_pos hF'
        exact_mod_cast hlt
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hrich_pos
      rcases (mem_richSubspaces.mp hA).2 with ⟨a, hrich⟩
      have hK_ge1 : (1 : ℝ) ≤ (K.card : ℝ) := by
        have hsub : (affineFlat a A ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
        exact_mod_cast hM_pos.trans (hrich.trans hsub)
      have hinv_le1 : (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ 1 + 1 / (q : ℝ) ^ (k - 1) := by
          linarith [div_nonneg zero_le_one (le_of_lt hqk1_pos)]
        exact inv_le_one_of_one_le₀ hge1
      have hinv_nn : 0 ≤ (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ :=
        inv_nonneg.mpr (by linarith [div_nonneg zero_le_one (le_of_lt hqk1_pos)])
      have hprod_le1 : β * γ ^ n * (q : ℝ) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n ≤ 1 := by
        have h1 : (γ * (q : ℝ)) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg hγ0 (le_of_lt hq_pos)) (le_of_lt hsmall)
        have h2 : (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n ≤ 1 := pow_le_one₀ hinv_nn hinv_le1
        have h3 : (γ * (q : ℝ)) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n ≤ 1 := by
          calc
            (γ * (q : ℝ)) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n
              ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg hinv_nn n) zero_le_one
            _ = 1 := one_mul 1
        calc
          β * γ ^ n * (q : ℝ) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n
            = β * ((γ * (q : ℝ)) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n) := by rw [mul_pow]; ring
          _ ≤ 1 * 1 := mul_le_mul hβ1 h3
              (mul_nonneg (pow_nonneg (mul_nonneg hγ0 (le_of_lt hq_pos)) n) (pow_nonneg hinv_nn n))
              zero_le_one
          _ = 1 := one_mul 1
      exact hprod_le1.trans hK_ge1
  · -- Main case `1 <= gamma * q`: use `furstenberg_nat_bound_all_M` with `M = ceil(gamma * q^k)`
    have hF' := (isGammaFurstenbergSet_iff_ceil K k γ β).mp hF
    set M := ⌈γ * (q : ℝ) ^ k⌉₊
    have hγqk_le_M : γ * (q : ℝ) ^ k ≤ (M : ℝ) := Nat.le_ceil _
    have hnat := furstenberg_nat_bound_all_M (F := F) hk hkn M K
    have hcast : ((richSubspaces K k M).card : ℝ) * (M : ℝ) ^ n ≤
        ((subspaceSet F k n).card : ℝ) * (K.card : ℝ) * ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n := by
      exact_mod_cast hnat
    have hsub_pos : (0 : ℝ) < ((subspaceSet F k n).card : ℝ) :=
      Nat.cast_pos.mpr (card_subspaceSet_pos hkn)
    have hden_pow_pos : (0 : ℝ) < ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n := pow_pos hden_pos n
    have hmul :
        β * (γ * (q : ℝ) ^ k) ^ n * ((subspaceSet F k n).card : ℝ) ≤
          (K.card : ℝ) * ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n * ((subspaceSet F k n).card : ℝ) := by
      calc
        β * (γ * (q : ℝ) ^ k) ^ n * ((subspaceSet F k n).card : ℝ)
          = (β * ((subspaceSet F k n).card : ℝ)) * (γ * (q : ℝ) ^ k) ^ n := by ring
        _ ≤ ((richSubspaces K k M).card : ℝ) * (M : ℝ) ^ n :=
            mul_le_mul hF' (pow_le_pow_left₀ (mul_nonneg hγ0 (le_of_lt hqk_pos)) hγqk_le_M n)
              (pow_nonneg (mul_nonneg hγ0 (le_of_lt hqk_pos)) n) (Nat.cast_nonneg _)
        _ ≤ ((subspaceSet F k n).card : ℝ) * (K.card : ℝ) * ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n := hcast
        _ = (K.card : ℝ) * ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n * ((subspaceSet F k n).card : ℝ) := by ring
    have hclear : β * (γ * (q : ℝ) ^ k) ^ n ≤ (K.card : ℝ) * ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n :=
      le_of_mul_le_mul_right hmul hsub_pos
    have hdiv : β * (γ * (q : ℝ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n ≤ (K.card : ℝ) :=
      (div_le_iff₀ hden_pow_pos).mpr hclear
    have hlhs : β * γ ^ n * (q : ℝ) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n =
        β * (γ * (q : ℝ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n := by
      calc
        β * γ ^ n * (q : ℝ) ^ n * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n
          = β * γ ^ n * ((q : ℝ) * (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹) ^ n := by rw [mul_pow]; ring
        _ = β * γ ^ n * ((q : ℝ) ^ k / ((q ^ (k - 1) + 1 : ℕ) : ℝ)) ^ n := by rw [hfrac]
        _ = β * (γ * (q : ℝ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℝ) ^ n := by
            rw [div_pow, mul_pow]; ring
    rw [hlhs]
    exact hdiv

/-- Rational version of Theorem 6.14 (exact `Rat` arithmetic without reals):
if `(beta : Rat) * |L_k^*(F^n)| <= |richSubspaces K k M|` and `(gamma : Rat) * q^k <= M`,
then `beta * gamma^n * q^n * (1 + 1 / q^(k - 1))^(-n) <= |K|`. -/
theorem theorem_6_14_furstenberg_size_rat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℚ}
    (hγ0 : 0 ≤ γ) (hM : γ * (Fintype.card F : ℚ) ^ k ≤ (M : ℚ))
    {K : Finset (Fin n → F)}
    (hF : β * ((subspaceSet F k n).card : ℚ) ≤ ((richSubspaces K k M).card : ℚ)) :
    β * γ ^ n * (Fintype.card F : ℚ) ^ n *
        (1 + 1 / (Fintype.card F : ℚ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℚ) := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk1_pos : (0 : ℚ) < (q : ℚ) ^ (k - 1) := pow_pos hq_pos (k - 1)
  have hqk_pos : (0 : ℚ) < (q : ℚ) ^ k := pow_pos hq_pos k
  have hden_pos : (0 : ℚ) < ((q ^ (k - 1) + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_pos (q ^ (k - 1))
  have hsub_pos : (0 : ℚ) < ((subspaceSet F k n).card : ℚ) :=
    Nat.cast_pos.mpr (card_subspaceSet_pos hkn)
  have hnat := furstenberg_nat_bound_all_M (F := F) hk hkn M K
  have hcast : ((richSubspaces K k M).card : ℚ) * (M : ℚ) ^ n ≤
      ((subspaceSet F k n).card : ℚ) * (K.card : ℚ) * ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n := by
    exact_mod_cast hnat
  have hmul :
      β * (γ * (q : ℚ) ^ k) ^ n * ((subspaceSet F k n).card : ℚ) ≤
        (K.card : ℚ) * ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n * ((subspaceSet F k n).card : ℚ) := by
    calc
      β * (γ * (q : ℚ) ^ k) ^ n * ((subspaceSet F k n).card : ℚ)
        = (β * ((subspaceSet F k n).card : ℚ)) * (γ * (q : ℚ) ^ k) ^ n := by ring
      _ ≤ ((richSubspaces K k M).card : ℚ) * (M : ℚ) ^ n :=
          mul_le_mul hF (pow_le_pow_left₀ (mul_nonneg hγ0 (le_of_lt hqk_pos)) hM n)
            (pow_nonneg (mul_nonneg hγ0 (le_of_lt hqk_pos)) n) (Nat.cast_nonneg _)
      _ ≤ ((subspaceSet F k n).card : ℚ) * (K.card : ℚ) * ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n := hcast
      _ = (K.card : ℚ) * ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n * ((subspaceSet F k n).card : ℚ) := by ring
  have hclear : β * (γ * (q : ℚ) ^ k) ^ n ≤ (K.card : ℚ) * ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n :=
    le_of_mul_le_mul_right hmul hsub_pos
  have hdiv : β * (γ * (q : ℚ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n ≤ (K.card : ℚ) :=
    (div_le_iff₀ (pow_pos hden_pos n)).mpr hclear
  have hfrac : (q : ℚ) * (1 + 1 / (q : ℚ) ^ (k - 1))⁻¹ =
      (q : ℚ) ^ k / ((q ^ (k - 1) + 1 : ℕ) : ℚ) := by
    have hpow : (q : ℚ) ^ k = (q : ℚ) * (q : ℚ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    push_cast
    rw [hpow]
    field_simp [ne_of_gt hqk1_pos]
  have hlhs : β * γ ^ n * (q : ℚ) ^ n * (1 + 1 / (q : ℚ) ^ (k - 1))⁻¹ ^ n =
      β * (γ * (q : ℚ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n := by
    calc
      β * γ ^ n * (q : ℚ) ^ n * (1 + 1 / (q : ℚ) ^ (k - 1))⁻¹ ^ n
        = β * γ ^ n * ((q : ℚ) * (1 + 1 / (q : ℚ) ^ (k - 1))⁻¹) ^ n := by rw [mul_pow]; ring
      _ = β * γ ^ n * ((q : ℚ) ^ k / ((q ^ (k - 1) + 1 : ℕ) : ℚ)) ^ n := by rw [hfrac]
      _ = β * (γ * (q : ℚ) ^ k) ^ n / ((q ^ (k - 1) + 1 : ℕ) : ℚ) ^ n := by
          rw [div_pow, mul_pow]; ring
  rw [hlhs]
  exact hdiv

/-- Sharper intermediate `t`-bound from the proof of Lemma 4.1 / Theorem 6.14 (p. 29):
for `1 <= k <= n`, `M >= q^(k - 1)`, `t = M / q^(k - 1)`, and a `(k, M, beta)`-Furstenberg set `K`,
`|K| >= beta * t^n * (1 + (t - 1) / q^k)^(-n)`. -/
theorem theorem_6_14_sharp_t_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hM : (Fintype.card F) ^ (k - 1) ≤ M)
    {β : ℝ} {K : Finset (Fin n → F)} (hF : IsFurstenbergSet K k M β) :
    let q : ℝ := (Fintype.card F : ℝ)
    let t : ℝ := (M : ℝ) / q ^ (k - 1)
    β * t ^ n * (1 + (t - 1) / q ^ k)⁻¹ ^ n ≤ (K.card : ℝ) := by
  set qN := Fintype.card F
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_pos : (0 : ℝ) < (qN : ℝ) ^ k := pow_pos hq_pos k
  have hqk1_pos : (0 : ℝ) < (qN : ℝ) ^ (k - 1) := pow_pos hq_pos (k - 1)
  have hq2k : qN ^ (2 * k - 1) = qN ^ k * qN ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  set B := qN ^ (2 * k - 1) + M - qN ^ (k - 1)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    have hge : 1 ≤ B := by
      have h1 : 1 ≤ qN ^ (2 * k - 1) := Nat.one_le_pow _ _ Fintype.card_pos
      have h2 : qN ^ (k - 1) ≤ M := hM
      omega
    exact_mod_cast hge
  have hB_cast : (B : ℝ) = (qN : ℝ) ^ k * (qN : ℝ) ^ (k - 1) + (M : ℝ) - (qN : ℝ) ^ (k - 1) := by
    have hle : qN ^ (k - 1) ≤ qN ^ (2 * k - 1) + M := le_trans hM (Nat.le_add_left _ _)
    simp only [B]
    rw [Nat.cast_sub hle, Nat.cast_add, hq2k]
    push_cast
    rfl
  have hsharp := furstenberg_sharp_nat_bound hk hkn hM K
  have hcast : ((richSubspaces K k M).card : ℝ) * ((qN : ℝ) ^ k * (M : ℝ)) ^ n ≤
      ((subspaceSet F k n).card : ℝ) * (K.card : ℝ) * (B : ℝ) ^ n := by
    exact_mod_cast hsharp
  have hsub_pos : (0 : ℝ) < ((subspaceSet F k n).card : ℝ) :=
    Nat.cast_pos.mpr (card_subspaceSet_pos hkn)
  have hclear : β * ((qN : ℝ) ^ k * (M : ℝ)) ^ n ≤ (K.card : ℝ) * (B : ℝ) ^ n := by
    refine le_of_mul_le_mul_right ?_ hsub_pos
    calc
      β * ((qN : ℝ) ^ k * (M : ℝ)) ^ n * ((subspaceSet F k n).card : ℝ)
        = (β * ((subspaceSet F k n).card : ℝ)) * ((qN : ℝ) ^ k * (M : ℝ)) ^ n := by ring
      _ ≤ ((richSubspaces K k M).card : ℝ) * ((qN : ℝ) ^ k * (M : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right hF (pow_nonneg (mul_nonneg (le_of_lt hqk_pos) (Nat.cast_nonneg M)) n)
      _ ≤ ((subspaceSet F k n).card : ℝ) * (K.card : ℝ) * (B : ℝ) ^ n := hcast
      _ = (K.card : ℝ) * (B : ℝ) ^ n * ((subspaceSet F k n).card : ℝ) := by ring
  have hdiv : β * ((qN : ℝ) ^ k * (M : ℝ)) ^ n / (B : ℝ) ^ n ≤ (K.card : ℝ) :=
    (div_le_iff₀ (pow_pos hB_pos n)).mpr hclear
  dsimp only
  have hratio : ((M : ℝ) / (qN : ℝ) ^ (k - 1)) * (1 + ((M : ℝ) / (qN : ℝ) ^ (k - 1) - 1) / (qN : ℝ) ^ k)⁻¹ =
      ((qN : ℝ) ^ k * (M : ℝ)) / (B : ℝ) := by
    rw [hB_cast]
    have hden_ne : (qN : ℝ) ^ k * (qN : ℝ) ^ (k - 1) + (M : ℝ) - (qN : ℝ) ^ (k - 1) ≠ 0 := by
      rw [← hB_cast]; exact ne_of_gt hB_pos
    field_simp [ne_of_gt hqk_pos, ne_of_gt hqk1_pos, hden_ne]
    ring
  have hlhs : β * ((M : ℝ) / (qN : ℝ) ^ (k - 1)) ^ n *
        (1 + ((M : ℝ) / (qN : ℝ) ^ (k - 1) - 1) / (qN : ℝ) ^ k)⁻¹ ^ n =
      β * ((qN : ℝ) ^ k * (M : ℝ)) ^ n / (B : ℝ) ^ n := by
    calc
      β * ((M : ℝ) / (qN : ℝ) ^ (k - 1)) ^ n *
          (1 + ((M : ℝ) / (qN : ℝ) ^ (k - 1) - 1) / (qN : ℝ) ^ k)⁻¹ ^ n
        = β * (((M : ℝ) / (qN : ℝ) ^ (k - 1)) *
            (1 + ((M : ℝ) / (qN : ℝ) ^ (k - 1) - 1) / (qN : ℝ) ^ k)⁻¹) ^ n := by
          rw [mul_pow]; ring
      _ = β * (((qN : ℝ) ^ k * (M : ℝ)) / (B : ℝ)) ^ n := by rw [hratio]
      _ = β * ((qN : ℝ) ^ k * (M : ℝ)) ^ n / (B : ℝ) ^ n := by rw [div_pow]; ring
  rw [hlhs]
  exact hdiv

/-- Lemma 4.1 (`k = 2` Furstenberg lemma): every `(2, gamma * q^2, beta)`-Furstenberg set
`K <= F^n` (`n >= 2`) satisfies `|K| >= beta * gamma^n * q^n * (1 + 1 / q)^(-n)`. -/
theorem lemma_4_1_furstenberg_k2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → F)} (hF : IsGammaFurstenbergSet K 2 γ β) :
    β * γ ^ n * (Fintype.card F : ℝ) ^ n * (1 + 1 / (Fintype.card F : ℝ))⁻¹ ^ n ≤ (K.card : ℝ) := by
  simpa using theorem_6_14_furstenberg_size (k := 2) (by omega) hn hγ0 hγ1 hβ0 hβ1 hF

/-- Corollary (`k = 1` Furstenberg bound): every `(1, gamma * q, beta)`-Furstenberg set
`K <= F^n` (`n >= 1`) satisfies `|K| >= beta * gamma^n * q^n * 2^(-n)`. -/
theorem corollary_k1_furstenberg_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → F)} (hF : IsGammaFurstenbergSet K 1 γ β) :
    β * γ ^ n * (Fintype.card F : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n ≤ (K.card : ℝ) := by
  have h := theorem_6_14_furstenberg_size (k := 1) le_rfl hn hγ0 hγ1 hβ0 hβ1 hF
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- Corollary (DKSS Kakeya multiplicity bound from sharp `k = 1` Furstenberg bound): every
1-dimensional Kakeya set `K <= F^n` (`n >= 1`) satisfies `|K| >= (q^2 / (2 * q - 1))^n >= (q / 2)^n`. -/
theorem corollary_kakeya_dkss_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K 1) :
    ((Fintype.card F : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) - 1)) ^ n ≤ (K.card : ℝ) ∧
      ((Fintype.card F : ℝ) / 2) ^ n ≤ (K.card : ℝ) := by
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < 2 * (qN : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast hq2
    linarith
  have hM : qN ^ (1 - 1) ≤ qN := by
    simp only [Nat.sub_self, pow_zero]
    exact le_trans (by decide : 1 ≤ 2) hq2
  have hK' : IsFurstenbergSet K 1 qN 1 := by simpa [IsKakeyaSet, qN] using hK
  have hsharp : (1 : ℝ) * ((qN : ℝ) / (qN : ℝ) ^ (1 - 1)) ^ n *
        (1 + ((qN : ℝ) / (qN : ℝ) ^ (1 - 1) - 1) / (qN : ℝ) ^ 1)⁻¹ ^ n ≤ (K.card : ℝ) :=
    theorem_6_14_sharp_t_bound (F := F) (k := 1) (M := qN) le_rfl hn hM hK'
  have heq : ((qN : ℝ) / (qN : ℝ) ^ (1 - 1)) *
        (1 + ((qN : ℝ) / (qN : ℝ) ^ (1 - 1) - 1) / (qN : ℝ) ^ 1)⁻¹ =
      (qN : ℝ) ^ 2 / (2 * (qN : ℝ) - 1) := by
    simp only [Nat.sub_self, pow_zero, div_one, pow_one]
    field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos]
    ring
  have h1 : ((qN : ℝ) ^ 2 / (2 * (qN : ℝ) - 1)) ^ n ≤ (K.card : ℝ) := by
    have hre : (1 : ℝ) * ((qN : ℝ) / (qN : ℝ) ^ (1 - 1)) ^ n *
          (1 + ((qN : ℝ) / (qN : ℝ) ^ (1 - 1) - 1) / (qN : ℝ) ^ 1)⁻¹ ^ n =
        ((qN : ℝ) ^ 2 / (2 * (qN : ℝ) - 1)) ^ n := by
      rw [one_mul, ← mul_pow, heq]
    rwa [hre] at hsharp
  refine ⟨h1, le_trans ?_ h1⟩
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  nlinarith

/-- Corollary (`k`-plane Kakeya set lower bound): every `k`-dimensional Kakeya set `K <= F^n`
(`1 <= k <= n`) satisfies `|K| >= q^n * (1 + 1 / q^(k - 1))^(-n)`. -/
theorem corollary_k_plane_kakeya_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K k) :
    (Fintype.card F : ℝ) ^ n * (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ) := by
  have hγ : IsGammaFurstenbergSet K k 1 1 := by
    rw [isGammaFurstenbergSet_iff_ceil, one_mul]
    have hceil : ⌈((Fintype.card F : ℝ) ^ k)⌉₊ = (Fintype.card F) ^ k := by
      exact_mod_cast Nat.ceil_natCast ((Fintype.card F) ^ k)
    rw [hceil]
    exact hK
  simpa using theorem_6_14_furstenberg_size hk hkn zero_le_one le_rfl zero_le_one le_rfl hγ

/-- Subspaces `A in L_k^*(F^n)` for which every shift `a + A` intersects `K` in strictly fewer than
`m` points. -/
noncomputable def unrichSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (K : Finset (Fin n → F)) (k : ℕ) (m : ℝ) : Finset (Submodule F (Fin n → F)) :=
  letI := Classical.decPred (fun A : Submodule F (Fin n → F) =>
    ∀ a : Fin n → F, ((affineFlat a A ∩ K).card : ℝ) < m)
  (subspaceSet F k n).filter (fun A => ∀ a : Fin n → F, ((affineFlat a A ∩ K).card : ℝ) < m)

/-- Membership in `unrichSubspaces K k m`. -/
@[simp]
theorem mem_unrichSubspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {K : Finset (Fin n → F)} {k : ℕ} {m : ℝ} {A : Submodule F (Fin n → F)} :
    A ∈ unrichSubspaces K k m ↔
      A ∈ subspaceSet F k n ∧ ∀ a : Fin n → F, ((affineFlat a A ∩ K).card : ℝ) < m := by
  unfold unrichSubspaces
  simp only [Finset.mem_filter]

/-- Contrapositive (upper-tail / shift-boundedness form of Theorem 6.14, Section 3):
if `|K| < beta * gamma^n * q^n * (1 + 1 / q^(k - 1))^(-n)`, then strictly more than a
`(1 - beta)`-fraction of all `k`-subspaces `A in L_k^*(F^n)` have every shift `a + A` meeting `K`
in strictly fewer than `gamma * q^k` points. -/
theorem theorem_6_14_contrapositive_many_unrich {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → F)}
    (hsmall : (K.card : ℝ) < β * γ ^ n * (Fintype.card F : ℝ) ^ n *
      (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n) :
    (1 - β) * ((subspaceSet F k n).card : ℝ) <
      ((unrichSubspaces K k (γ * (Fintype.card F : ℝ) ^ k)).card : ℝ) := by
  classical
  have hnotF : ¬ IsGammaFurstenbergSet K k γ β := fun hF =>
    not_le_of_gt hsmall (theorem_6_14_furstenberg_size hk hkn hγ0 hγ1 hβ0 hβ1 hF)
  unfold IsGammaFurstenbergSet at hnotF
  push Not at hnotF
  set m := γ * (Fintype.card F : ℝ) ^ k
  have hdisj : Disjoint (realRichSubspaces K k m) (unrichSubspaces K k m) := by
    refine Finset.disjoint_left.mpr fun A h1 h2 => ?_
    rcases (mem_realRichSubspaces.mp h1).2 with ⟨a, ha⟩
    have hlt := (mem_unrichSubspaces.mp h2).2 a
    exact not_lt_of_ge ha hlt
  have hunion : realRichSubspaces K k m ∪ unrichSubspaces K k m = subspaceSet F k n := by
    ext A
    simp only [Finset.mem_union, mem_realRichSubspaces, mem_unrichSubspaces, IsRealRichFlat]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    · intro hA
      by_cases h : ∃ a : Fin n → F, m ≤ ((affineFlat a A ∩ K).card : ℝ)
      · exact Or.inl ⟨hA, h⟩
      · push Not at h
        exact Or.inr ⟨hA, h⟩
  have hpart : (realRichSubspaces K k m).card + (unrichSubspaces K k m).card =
      (subspaceSet F k n).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast : ((realRichSubspaces K k m).card : ℝ) + ((unrichSubspaces K k m).card : ℝ) =
      ((subspaceSet F k n).card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-! ## Section 4: `GL_n(F)` Rotation Amplification and `F_2` Extension Rotation -/

/-- Helper: `M . (a + A) = (M a) + (M . A)`, preserving intersection cardinality with `M . K`. -/
theorem card_affineFlat_inter_gl_image {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F)
    (a : Fin n → F) (A : Submodule F (Fin n → F)) (K : Finset (Fin n → F)) :
    (affineFlat a A ∩ K.image M.1.mulVec).card =
      (affineFlat (M⁻¹.1.mulVec a) (glActSubspace M⁻¹ A) ∩ K).card := by
  have hinj : Function.Injective M.1.mulVec := by
    intro x y hEq
    have h := congrArg M⁻¹.1.mulVec hEq
    simpa [Matrix.mulVec_mulVec] using h
  refine Finset.card_bij (fun x _ => M⁻¹.1.mulVec x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hflat, hxK⟩
    rcases Finset.mem_image.mp hxK with ⟨y, hyK, rfl⟩
    refine Finset.mem_inter.mpr ⟨mem_affineFlat.mpr ?_, ?_⟩
    · have hsub : M⁻¹.1.mulVec (M.1.mulVec y) - M⁻¹.1.mulVec a = M⁻¹.1.mulVec (M.1.mulVec y - a) := by
        rw [Matrix.mulVec_sub]
      rw [hsub]
      exact ⟨M.1.mulVec y - a, mem_affineFlat.mp hflat, rfl⟩
    · simpa [Matrix.mulVec_mulVec] using hyK
  · intro x₁ _ x₂ _ hEq
    have h := congrArg M.1.mulVec hEq
    simpa [Matrix.mulVec_mulVec] using h
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hflat, hyK⟩
    refine ⟨M.1.mulVec y, Finset.mem_inter.mpr ⟨mem_affineFlat.mpr ?_, Finset.mem_image.mpr ⟨y, hyK, rfl⟩⟩, ?_⟩
    · rcases mem_affineFlat.mp hflat with ⟨v, hvA, hv_eq⟩
      have hv_eq' : M.1.mulVec (M⁻¹.1.mulVec v) = M.1.mulVec (y - M⁻¹.1.mulVec a) :=
        congrArg M.1.mulVec hv_eq
      have hLHS : M.1.mulVec (M⁻¹.1.mulVec v) = v := by simp [Matrix.mulVec_mulVec]
      have hRHS : M.1.mulVec (y - M⁻¹.1.mulVec a) = M.1.mulVec y - a := by
        rw [Matrix.mulVec_sub]; simp [Matrix.mulVec_mulVec]
      rw [hLHS, hRHS] at hv_eq'
      exact hv_eq' ▸ hvA
    · simp [Matrix.mulVec_mulVec]

/-- `GL_n(F)` random rotation amplification: given a `(k, M, beta)`-Furstenberg set `K <= F^n`
(`k <= n`, `0 <= beta <= 1`) and `w >= 1`, there exist `w` invertible matrices `M_1, ..., M_w` in
`GL_n(F)` such that `K' = union_t (M_t . K)` satisfies `|K'| <= w * |K|` and is
`(k, M, 1 - (1 - beta)^w)`-Furstenberg. -/
theorem gl_rotation_amplification_furstenberg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M w : ℕ} (hkn : k ≤ n) {β : ℝ}
    {K : Finset (Fin n → F)} (hF : IsFurstenbergSet K k M β) :
    ∃ Ms : Fin w → Matrix.GeneralLinearGroup (Fin n) F,
      let K' : Finset (Fin n → F) := Finset.univ.biUnion (fun t : Fin w => K.image (Ms t).1.mulVec)
      K'.card ≤ w * K.card ∧ IsFurstenbergSet K' k M (1 - (1 - β) ^ w) := by
  classical
  let G := Matrix.GeneralLinearGroup (Fin n) F
  let L := subspaceSet F k n
  let ℱ := richSubspaces K k M
  let bad : Finset (Submodule F (Fin n → F)) := L \ ℱ
  have hbad_card : bad.card + ℱ.card = L.card :=
    Finset.card_sdiff_add_card_eq_card (richSubspaces_subset K k M)
  -- For a tuple `Ms : Fin w -> G`, `A in L` is NOT rich for `K'(Ms)` only if `Ms(t)^{-1} A in bad` for all `t`
  let K' : (Fin w → G) → Finset (Fin n → F) :=
    fun Ms => Finset.univ.biUnion (fun t : Fin w => K.image (Ms t).1.mulVec)
  let badFor : (Fin w → G) → Finset (Submodule F (Fin n → F)) :=
    fun Ms => L.filter (fun A => ∀ t : Fin w, glActSubspace (Ms t)⁻¹ A ∈ bad)
  have hrich_compl : ∀ Ms : Fin w → G, L.card ≤ (richSubspaces (K' Ms) k M).card + (badFor Ms).card := by
    intro Ms
    have hsub : L \ richSubspaces (K' Ms) k M ⊆ badFor Ms := by
      intro A hA
      rcases Finset.mem_sdiff.mp hA with ⟨hAL, hnotR⟩
      refine Finset.mem_filter.mpr ⟨hAL, fun t => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨glActSubspace_mem_subspaceSet (Ms t)⁻¹ hAL, fun hrich => ?_⟩
      rcases (mem_richSubspaces.mp hrich).2 with ⟨b, hb⟩
      apply hnotR
      refine mem_richSubspaces.mpr ⟨hAL, ⟨(Ms t).1.mulVec b, ?_⟩⟩
      unfold IsRichFlat at hb ⊢
      have hsubK : K.image (Ms t).1.mulVec ⊆ K' Ms :=
        Finset.subset_biUnion_of_mem (fun s : Fin w => K.image (Ms s).1.mulVec) (Finset.mem_univ t)
      have hle : (affineFlat ((Ms t).1.mulVec b) A ∩ K.image (Ms t).1.mulVec).card ≤
          (affineFlat ((Ms t).1.mulVec b) A ∩ K' Ms).card :=
        Finset.card_le_card (Finset.inter_subset_inter_left hsubK)
      rw [card_affineFlat_inter_gl_image (Ms t) ((Ms t).1.mulVec b) A K] at hle
      have hinv : (Ms t)⁻¹.1.mulVec ((Ms t).1.mulVec b) = b := by
        rw [Matrix.mulVec_mulVec]
        have h1 : (Ms t)⁻¹.1 * (Ms t).1 = 1 := Units.inv_mul (Ms t)
        rw [h1, Matrix.one_mulVec]
      rw [hinv] at hle
      exact hb.trans hle
    have h1 : (L \ richSubspaces (K' Ms) k M).card + (richSubspaces (K' Ms) k M).card = L.card :=
      Finset.card_sdiff_add_card_eq_card (richSubspaces_subset (K' Ms) k M)
    have h2 := Finset.card_le_card hsub
    omega
  -- Exact count of `Ms : Fin w -> G` making a fixed `A in L` bad for all `t`
  have hper_A : ∀ A ∈ L,
      L.card ^ w * (Finset.univ.filter (fun Ms : Fin w → G =>
          ∀ t : Fin w, glActSubspace (Ms t)⁻¹ A ∈ bad)).card =
        bad.card ^ w * (Fintype.card G) ^ w := by
    intro A hA
    let badG : Finset G := Finset.univ.filter (fun g : G => glActSubspace g⁻¹ A ∈ bad)
    have hbadG_card : L.card * badG.card = bad.card * Fintype.card G := by
      have hpart : badG.card = ∑ B ∈ bad, (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ A = B)).card := by
        have hsub : ∀ g ∈ badG, glActSubspace g⁻¹ A ∈ bad := fun g hg => (Finset.mem_filter.mp hg).2
        rw [Finset.card_eq_sum_card_fiberwise hsub]
        refine Finset.sum_congr rfl fun B hB => ?_
        congr 1
        ext g
        simp only [badG, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hEq⟩ => hEq, fun hEq => ⟨hEq ▸ hB, hEq⟩⟩
      have hinv_fiber : ∀ B ∈ bad,
          (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ A = B)).card =
            (Finset.univ.filter (fun g : G => glActSubspace g A = B)).card := by
        intro B _
        refine Finset.card_bij (fun g _ => g⁻¹) ?_ ?_ ?_
        · intro g hg; simpa using hg
        · intro g₁ _ g₂ _ hEq; exact inv_injective hEq
        · intro g hg; exact ⟨g⁻¹, by simpa using hg, inv_inv g⟩
      rw [hpart, Finset.mul_sum]
      calc
        ∑ B ∈ bad, L.card * (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ A = B)).card
          = ∑ B ∈ bad, L.card * (Finset.univ.filter (fun g : G => glActSubspace g A = B)).card :=
            Finset.sum_congr rfl fun B hB => by rw [hinv_fiber B hB]
        _ = ∑ _B ∈ bad, Fintype.card G :=
            Finset.sum_congr rfl fun B hB => card_gl_fiber_subspaceSet hkn hA (Finset.mem_sdiff.mp hB).1
        _ = bad.card * Fintype.card G := by rw [Finset.sum_const, smul_eq_mul]
    have hpi : (Finset.univ.filter (fun Ms : Fin w → G =>
          ∀ t : Fin w, glActSubspace (Ms t)⁻¹ A ∈ bad)).card = badG.card ^ w := by
      have heq : Finset.univ.filter (fun Ms : Fin w → G =>
            ∀ t : Fin w, glActSubspace (Ms t)⁻¹ A ∈ bad) =
          Fintype.piFinset (fun _ : Fin w => badG) := by
        ext Ms
        simp [badG]
      rw [heq, Fintype.card_piFinset]
      simp
    rw [hpi, ← mul_pow, hbadG_card, mul_pow]
  -- Sum `(badFor Ms).card` over all `Ms : Fin w -> G`
  have hsum_bad :
      L.card ^ w * ∑ Ms : Fin w → G, (badFor Ms).card =
        L.card * bad.card ^ w * (Fintype.card G) ^ w := by
    have hswap : ∑ Ms : Fin w → G, (badFor Ms).card =
        ∑ A ∈ L, (Finset.univ.filter (fun Ms : Fin w → G =>
          ∀ t : Fin w, glActSubspace (Ms t)⁻¹ A ∈ bad)).card := by
      simp only [badFor, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hper_A, Finset.sum_const, smul_eq_mul, mul_assoc]
  -- By pigeonhole, some `Ms` has `L.card^w * (badFor Ms).card <= L.card * bad.card^w`
  have hGw_pos : 0 < Fintype.card (Fin w → G) := Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩
  have hexists : ∃ Ms : Fin w → G, L.card ^ w * (badFor Ms).card ≤ L.card * bad.card ^ w := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _Ms : Fin w → G, L.card * bad.card ^ w <
        ∑ Ms : Fin w → G, L.card ^ w * (badFor Ms).card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun Ms _ => hall Ms
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      ← Finset.mul_sum, hsum_bad] at hlt
    have heq : (Fintype.card G) ^ w * (L.card * bad.card ^ w) =
        L.card * bad.card ^ w * (Fintype.card G) ^ w := by ring
    omega
  obtain ⟨Ms, hMs⟩ := hexists
  refine ⟨Ms, ?_, ?_⟩
  · -- Cardinality upper bound `|K' Ms| <= w * |K|`
    calc
      (K' Ms).card ≤ ∑ t : Fin w, (K.image (Ms t).1.mulVec).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin w, K.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = w * K.card := by simp
  · -- Furstenberg density lower bound `>= 1 - (1 - beta)^w`
    have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (card_subspaceSet_pos hkn)
    have hbad_le : (bad.card : ℝ) ≤ (1 - β) * (L.card : ℝ) := by
      have hcast : (bad.card : ℝ) + (ℱ.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hbad_card
      have hF' : β * (L.card : ℝ) ≤ (ℱ.card : ℝ) := hF
      linarith
    have hbadFor_le : ((badFor Ms).card : ℝ) ≤ (1 - β) ^ w * (L.card : ℝ) := by
      have hcast : (L.card : ℝ) ^ w * ((badFor Ms).card : ℝ) ≤ (L.card : ℝ) * (bad.card : ℝ) ^ w := by
        exact_mod_cast hMs
      have hLw_pos : (0 : ℝ) < (L.card : ℝ) ^ w := pow_pos hL_pos w
      refine le_of_mul_le_mul_left ?_ hLw_pos
      calc
        (L.card : ℝ) ^ w * ((badFor Ms).card : ℝ)
          ≤ (L.card : ℝ) * (bad.card : ℝ) ^ w := hcast
        _ ≤ (L.card : ℝ) * ((1 - β) * (L.card : ℝ)) ^ w :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbad_le w) (le_of_lt hL_pos)
        _ = (L.card : ℝ) ^ w * ((1 - β) ^ w * (L.card : ℝ)) := by rw [mul_pow]; ring
    have hcompl_real : (L.card : ℝ) ≤ ((richSubspaces (K' Ms) k M).card : ℝ) + ((badFor Ms).card : ℝ) := by
      exact_mod_cast hrich_compl Ms
    unfold IsFurstenbergSet
    linarith

/-- General finite field extension rotation (`E / F0` of degree `ell >= 1`):
given any `(k * ell, M, beta)`-Furstenberg set `K <= F0^(n' * ell)` (`1 <= k <= n'`), there exists
an `F0`-linear equivalence `psi : F0^(n' * ell) ~= E^n'` such that `psi(K) <= E^n'` has the same
cardinality as `K` and is a `(k, M, beta)`-Furstenberg set over `E`. -/
theorem field_extension_rotation_furstenberg
    {F₀ E : Type*} [Field F₀] [Fintype F₀] [DecidableEq F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    {ℓ k n' M : ℕ} (hℓ : Module.finrank F₀ E = ℓ) (hkn' : k ≤ n')
    {β : ℝ} {K : Finset (Fin (n' * ℓ) → F₀)} (hF : IsFurstenbergSet K (k * ℓ) M β) :
    ∃ ψ : (Fin (n' * ℓ) → F₀) ≃ₗ[F₀] (Fin n' → E),
      (K.image ψ).card = K.card ∧ IsFurstenbergSet (K.image ψ) k M β := by
  classical
  -- Construct a base `F0`-linear equivalence `phi : F0^(n' * ell) ~= E^n'`
  have hfin_dom : Module.finrank F₀ (Fin (n' * ℓ) → F₀) = n' * ℓ := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hfin_cod : Module.finrank F₀ (Fin n' → E) = n' * ℓ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hℓ]
  let bDom := Module.finBasisOfFinrankEq F₀ (Fin (n' * ℓ) → F₀) hfin_dom
  let bCod := Module.finBasisOfFinrankEq F₀ (Fin n' → E) hfin_cod
  let φ : (Fin (n' * ℓ) → F₀) ≃ₗ[F₀] (Fin n' → E) := bDom.equiv bCod (Equiv.refl (Fin (n' * ℓ)))
  -- Pull back any `E`-subspace `A <= E^n'` to an `F0`-subspace of `F0^(n' * ell)`
  let pull : Submodule E (Fin n' → E) → Submodule F₀ (Fin (n' * ℓ) → F₀) :=
    fun A => (A.restrictScalars F₀).comap φ.toLinearMap
  have hpull_mem : ∀ A ∈ subspaceSet E k n', pull A ∈ subspaceSet F₀ (k * ℓ) (n' * ℓ) := by
    intro A hA
    rw [mem_subspaceSet_iff] at hA ⊢
    have heq_dim : Module.finrank F₀ (pull A) = Module.finrank F₀ (A.restrictScalars F₀) := by
      let eSub : pull A ≃ₗ[F₀] A.restrictScalars F₀ :=
        { toFun := fun ⟨x, hx⟩ => ⟨φ x, hx⟩
          map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
          map_smul' := fun r _ => Subtype.ext (map_smul φ r _)
          invFun := fun ⟨y, hy⟩ => ⟨φ.symm y, by simpa [pull] using hy⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (φ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (φ.apply_symm_apply y) }
      exact eSub.finrank_eq
    rw [heq_dim]
    have hmul := Module.finrank_mul_finrank F₀ E A
    rw [hℓ, hA] at hmul
    change Module.finrank F₀ A = k * ℓ
    rw [← hmul, mul_comm]
  -- For any `g in GL_{n'*ell}(F0)`, set `psi_g = phi o g`
  let G := Matrix.GeneralLinearGroup (Fin (n' * ℓ)) F₀
  let ψg : G → ((Fin (n' * ℓ) → F₀) ≃ₗ[F₀] (Fin n' → E)) :=
    fun g =>
      { toFun := fun x => φ (g.1.mulVec x)
        map_add' := fun x y => by rw [Matrix.mulVec_add, map_add]
        map_smul' := fun r x => by rw [Matrix.mulVec_smul, map_smul]; rfl
        invFun := fun y => g⁻¹.1.mulVec (φ.symm y)
        left_inv := fun x => by
          simp only [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]
          have h1 : g⁻¹.1 * g.1 = 1 := Units.inv_mul g
          rw [h1, Matrix.one_mulVec]
        right_inv := fun y => by
          simp only [Matrix.mulVec_mulVec]
          have h1 : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
          rw [h1, Matrix.one_mulVec, LinearEquiv.apply_symm_apply] }
  let L_E := subspaceSet E k n'
  let L_0 := subspaceSet F₀ (k * ℓ) (n' * ℓ)
  let ℱ := richSubspaces K (k * ℓ) M
  have hkn_mul : k * ℓ ≤ n' * ℓ := Nat.mul_le_mul_right ℓ hkn'
  -- Key equivalence: `A in L_E` is `M`-rich for `(psi_g g)(K)` iff `g^{-1} (pull A) in F_sub`
  have hrich_iff : ∀ (g : G) (A : Submodule E (Fin n' → E)), A ∈ L_E →
      (A ∈ richSubspaces (K.image (ψg g)) k M ↔ glActSubspace g⁻¹ (pull A) ∈ ℱ) := by
    intro g A hA
    have hflat_card : ∀ a : Fin n' → E,
        (affineFlat a A ∩ K.image (ψg g)).card =
          (affineFlat ((ψg g).symm a) (glActSubspace g⁻¹ (pull A)) ∩ K).card := by
      intro a
      refine Finset.card_bij (fun y _ => (ψg g).symm y) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hflat, hyK⟩
        rcases Finset.mem_image.mp hyK with ⟨x, hxK, rfl⟩
        refine Finset.mem_inter.mpr ⟨mem_affineFlat.mpr ?_, by simpa using hxK⟩
        have hsub : (ψg g).symm (ψg g x) - (ψg g).symm a = g⁻¹.1.mulVec (φ.symm (ψg g x - a)) := by
          rw [← map_sub (ψg g).symm]; rfl
        rw [hsub]
        refine ⟨φ.symm (ψg g x - a), ?_, rfl⟩
        change φ (φ.symm (ψg g x - a)) ∈ A
        rw [φ.apply_symm_apply]
        exact mem_affineFlat.mp hflat
      · intro y₁ _ y₂ _ hEq
        exact (ψg g).symm.injective hEq
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hflat, hxK⟩
        refine ⟨ψg g x, Finset.mem_inter.mpr ⟨mem_affineFlat.mpr ?_,
          Finset.mem_image.mpr ⟨x, hxK, rfl⟩⟩, (ψg g).symm_apply_apply x⟩
        rcases mem_affineFlat.mp hflat with ⟨v, hv, hv_eq⟩
        have hv_eq' : g.1.mulVec (g⁻¹.1.mulVec v) = g.1.mulVec (x - (ψg g).symm a) :=
          congrArg g.1.mulVec hv_eq
        have hLHS : g.1.mulVec (g⁻¹.1.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec]
          have h1 : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
          rw [h1, Matrix.one_mulVec]
        have hRHS : φ (g.1.mulVec (x - (ψg g).symm a)) = ψg g x - a := by
          rw [Matrix.mulVec_sub, map_sub]
          have ha : φ (g.1.mulVec ((ψg g).symm a)) = a := (ψg g).apply_symm_apply a
          exact congrArg (fun z => ψg g x - z) ha
        have hv_mem : φ v ∈ A := hv
        rw [← hLHS, hv_eq', hRHS] at hv_mem
        exact hv_mem
    have hA_sub : A ∈ subspaceSet E k n' := hA
    have hpull_sub : glActSubspace g⁻¹ (pull A) ∈ subspaceSet F₀ (k * ℓ) (n' * ℓ) :=
      glActSubspace_mem_subspaceSet g⁻¹ (hpull_mem A hA)
    simp only [mem_richSubspaces, ℱ, hA_sub, hpull_sub, true_and]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(ψg g).symm a, ?_⟩
      unfold IsRichFlat at ha ⊢
      rwa [← hflat_card a]
    · rintro ⟨b, hb⟩
      refine ⟨ψg g b, ?_⟩
      unfold IsRichFlat at hb ⊢
      rw [hflat_card (ψg g b), (ψg g).symm_apply_apply b]
      exact hb
  -- Double count `sum_{g in G} |richSubspaces (K.image (psi_g g)) k M|`
  have hdouble :
      L_0.card * ∑ g : G, (richSubspaces (K.image (ψg g)) k M).card =
        L_E.card * ℱ.card * Fintype.card G := by
    have hswap : ∑ g : G, (richSubspaces (K.image (ψg g)) k M).card =
        ∑ A ∈ L_E, (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) ∈ ℱ)).card := by
      have hrew : ∀ g : G, (richSubspaces (K.image (ψg g)) k M).card =
          (L_E.filter (fun A => glActSubspace g⁻¹ (pull A) ∈ ℱ)).card := by
        intro g
        congr 1
        ext A
        simp only [Finset.mem_filter]
        constructor
        · intro h
          have hAL : A ∈ L_E := richSubspaces_subset _ _ _ h
          exact ⟨hAL, (hrich_iff g A hAL).mp h⟩
        · rintro ⟨hAL, hg⟩
          exact (hrich_iff g A hAL).mpr hg
      simp_rw [hrew, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hper_A : ∀ A ∈ L_E,
        L_0.card * (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) ∈ ℱ)).card =
          ℱ.card * Fintype.card G := by
      intro A hA
      let Fg : Finset G := Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) ∈ ℱ)
      have hpart : Fg.card =
          ∑ B ∈ ℱ, (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) = B)).card := by
        have hsub : ∀ g ∈ Fg, glActSubspace g⁻¹ (pull A) ∈ ℱ := fun g hg => (Finset.mem_filter.mp hg).2
        rw [Finset.card_eq_sum_card_fiberwise hsub]
        refine Finset.sum_congr rfl fun B hB => ?_
        congr 1
        ext g
        simp only [Fg, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hEq⟩ => hEq, fun hEq => ⟨hEq ▸ hB, hEq⟩⟩
      have hinv_fib : ∀ B ∈ ℱ,
          (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) = B)).card =
            (Finset.univ.filter (fun g : G => glActSubspace g (pull A) = B)).card := by
        intro B _
        refine Finset.card_bij (fun g _ => g⁻¹) ?_ ?_ ?_
        · intro g hg; simpa using hg
        · intro g₁ _ g₂ _ hEq; exact inv_injective hEq
        · intro g hg; exact ⟨g⁻¹, by simpa using hg, inv_inv g⟩
      rw [hpart, Finset.mul_sum]
      calc
        ∑ B ∈ ℱ, L_0.card * (Finset.univ.filter (fun g : G => glActSubspace g⁻¹ (pull A) = B)).card
          = ∑ B ∈ ℱ, L_0.card * (Finset.univ.filter (fun g : G => glActSubspace g (pull A) = B)).card :=
            Finset.sum_congr rfl fun B hB => by rw [hinv_fib B hB]
        _ = ∑ _B ∈ ℱ, Fintype.card G :=
            Finset.sum_congr rfl fun B hB =>
              card_gl_fiber_subspaceSet hkn_mul (hpull_mem A hA) (richSubspaces_subset K (k * ℓ) M hB)
        _ = ℱ.card * Fintype.card G := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hper_A, Finset.sum_const, smul_eq_mul, mul_assoc]
  -- By pigeonhole, some `g : G` attains `L_0.card * |richSubspaces (psi_g g K) k M| >= L_E.card * |F_sub|`
  have hexists : ∃ g : G, L_E.card * ℱ.card ≤ L_0.card * (richSubspaces (K.image (ψg g)) k M).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ g : G, L_0.card * (richSubspaces (K.image (ψg g)) k M).card <
        ∑ _g : G, L_E.card * ℱ.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hall g
    rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    have heq : Fintype.card G * (L_E.card * ℱ.card) = L_E.card * ℱ.card * Fintype.card G := by ring
    omega
  obtain ⟨g, hg⟩ := hexists
  refine ⟨ψg g, Finset.card_image_of_injective K (ψg g).injective, ?_⟩
  unfold IsFurstenbergSet
  have hL0_pos : (0 : ℝ) < (L_0.card : ℝ) := Nat.cast_pos.mpr (card_subspaceSet_pos hkn_mul)
  have hcast : (L_E.card : ℝ) * (ℱ.card : ℝ) ≤
      (L_0.card : ℝ) * ((richSubspaces (K.image (ψg g)) k M).card : ℝ) := by
    exact_mod_cast hg
  refine le_of_mul_le_mul_left ?_ hL0_pos
  calc
    (L_0.card : ℝ) * (β * (L_E.card : ℝ))
      = (L_E.card : ℝ) * (β * (L_0.card : ℝ)) := by ring
    _ ≤ (L_E.card : ℝ) * (ℱ.card : ℝ) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)
    _ ≤ (L_0.card : ℝ) * ((richSubspaces (K.image (ψg g)) k M).card : ℝ) := hcast

/-- Concrete `F_2` extension rotation (`GaloisField 2 ell` over `ZMod 2`):
for every `ell >= 1`, `1 <= k <= n'`, `gamma, beta in [0, 1]`, and every
`(k * ell, gamma * 2^(k * ell), beta)`-Furstenberg set `K <= F_2^(n' * ell)`,
rotating into `(GaloisField 2 ell)^n'` and applying Theorem 6.14 yields the improved lower bound
`|K| >= beta * gamma^n' * 2^(n' * ell) * (1 + 1 / 2^(ell * (k - 1)))^(-n')`. -/
theorem f2_extension_rotation_furstenberg
    {ℓ k n' : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (hkn' : k ≤ n')
    {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin (n' * ℓ) → ZMod 2)}
    (hF : IsGammaFurstenbergSet K (k * ℓ) γ β) :
    β * γ ^ n' * (2 : ℝ) ^ (n' * ℓ) * (1 + 1 / (2 : ℝ) ^ (ℓ * (k - 1)))⁻¹ ^ n' ≤ (K.card : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 ℓ
  let : Fintype E := Fintype.ofFinite E
  let : DecidableEq E := Classical.decEq E
  have hℓ_ne : ℓ ≠ 0 := by omega
  have hfin_E : Module.finrank (ZMod 2) E = ℓ := GaloisField.finrank 2 hℓ_ne
  have hcard_E : Fintype.card E = 2 ^ ℓ := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 ℓ hℓ_ne
  have hF_ceil := (isGammaFurstenbergSet_iff_ceil K (k * ℓ) γ β).mp hF
  set M := ⌈γ * (Fintype.card (ZMod 2) : ℝ) ^ (k * ℓ)⌉₊
  obtain ⟨ψ, hcard_eq, hFE⟩ :=
    field_extension_rotation_furstenberg (F₀ := ZMod 2) (E := E) hfin_E hkn' hF_ceil
  have hcard_2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hpow_eq : (Fintype.card (ZMod 2) : ℝ) ^ (k * ℓ) = (Fintype.card E : ℝ) ^ k := by
    rw [hcard_2, hcard_E]
    push_cast
    rw [← pow_mul, mul_comm]
  have hFE_gamma : IsGammaFurstenbergSet (K.image ψ) k γ β := by
    rw [isGammaFurstenbergSet_iff_ceil, ← hpow_eq]
    exact hFE
  have hthm := theorem_6_14_furstenberg_size (F := E) hk hkn' hγ0 hγ1 hβ0 hβ1 hFE_gamma
  rw [hcard_eq, hcard_E] at hthm
  have h1 : ((2 ^ ℓ : ℕ) : ℝ) ^ n' = (2 : ℝ) ^ (n' * ℓ) := by
    push_cast
    rw [← pow_mul, mul_comm]
  have h2 : ((2 ^ ℓ : ℕ) : ℝ) ^ (k - 1) = (2 : ℝ) ^ (ℓ * (k - 1)) := by
    push_cast
    rw [← pow_mul]
  rwa [h1, h2] at hthm

end PNP.DD24FurstenbergPolyMethodCore
