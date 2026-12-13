/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BG21AlgIndepShiftCore
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.ROABPAndEvalDimensionCore

/-!
# Quasipolynomial Hitting Set for the Affine Orbit of Any-Order ROABPs (`BG21` §§1, 4)

This module formalizes Section 4 and Theorem 1.1 of **Vishwas Bhargava and Sumanta Ghosh**,
*"Improved Hitting Set for Orbit of ROABPs"* (`ECCC TR21-062`; *APPROX/RANDOM 2021*, LIPIcs
Vol. 207, pp. 30:1–30:23, `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.30`; *Comput. Complex.* 2022,
`doi:10.1007/s00037-022-00230-9`), strictly for `Secs 2–4 / Thm 1.1` with zero black-box gaps
and complete repairs for all structural defects in the printed text:

1. **Affine Orbit Model & Matrix-Factorization Refutation (`Section 1`):**
   - Formalizes `AffineTransform F n`, `applyAffineTransform`, `InAffineOrbit`,
     `AnyOrderROABPClass`, `CommROABPClass`, `DiagROABPClass`, and the tightened parameter
     `bg21HittingSetParam n w d`.
   - Explicitly refutes (`bg21_matrix_factorization_refuted`) the printed matrix factorization
     `G(x) = M(y) N(z)` in `Lemma 4.1` / `Cor 4.3` / `Thm 1.1` via the `2 × 2` matrix polynomial
     `G_ce(x₀, x₁) = !![1 + X₀ X₁, X₀; X₁, 1]` over **every** field `F`: each entry has
     width-`2` any-order `ROABP` complexity, yet `G_ce` admits no rank-`≤ 2` reverse factorization
     `N(x₁) M(x₀)`.
2. **Scalar `HasAnyOrderROABPWidth` (`SplitRank ≤ w`) & `w`-Cone Concentration (`Lemma 4.1`, `Section 2`):**
   - Replaces the flawed matrix factorization by scalar `HasSplitRank`: ordering subset `S`
     before `Sᶜ` via `varOrderOfSubset S` and truncating individual degrees via `truncIndivDeg d`
     produces `∑ j < w, p_j(y_S) q_j(y_{Sᶜ})` with `HasIndivDegLe d` on both factors and no
     degree assumption on intermediate `ROABP` layers.
   - Proves **`w`-cone concentration** (`coneSize e ≤ w`, requiring only `⌊log₂ w⌋ + 1`
     variables in `Lemma 4.2`) instead of `w^2`-cone concentration (`⌊2 log₂ w⌋ + 1`), via
     minimal-cone-size induction in Hasse/Taylor coordinates (`shiftMap`).
3. **`Lemma 4.2`, `Corollary 4.3`, & `Theorem 1.1` (`Section 3`):**
   - Proves `lemma4_2_affine_sv_algIndep` (`k ≤ n` linearly independent affine forms evaluated
     on `SV_k` remain algebraically independent over `F`), `corollary4_3_affine_sv_w_cone_concentration`,
     and `theorem1_1_anyOrderROABP_orbit_hitting_set` over every field with
     `ringChar F = 0 ∨ d < ringChar F` and sufficient size (`n * d * n < S.card` /
     `HasFieldSizeGt`), hitting every nonzero affine-orbit polynomial using `SV_k` with
     `k = bg21HittingSetParam n w d ≤ min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1`, plus
     commutative and diagonal `ROABP` corollaries and a `ZMod 2` characteristic-guard sharpness
     witness.
-/

set_option autoImplicit false

namespace PNP.BG21AnyOrderROABPOrbitTheorem

open scoped BigOperators Matrix
open PNP.FGS18ConeSizeExtractionCore
open PNP.FGS18ConeClosedTransferMatrixTheorem
open PNP.SV15GeneratorAndJustificationCore
open PNP.SchwartzZippelPIT
open PNP.BG21AlgIndepShiftCore
open PNP.CommROABPFiniteDiffOperatorCore
open PNP.ROABPAndEvalDimension

/-! ## Section 1: Affine Orbit Model & Refutation of Printed Matrix Factorization -/

section OrbitAndMatrixRefutation

/-- An invertible affine linear change of variables `x ↦ A x + b` over `F`. -/
structure AffineTransform (F : Type) [CommRing F] (n : Nat) where
  A : Matrix (Fin n) (Fin n) F
  b : Fin n → F
  det_ne_zero : A.det ≠ 0

/-- Apply an affine linear transform `T` to `f : MvPolynomial (Fin n) F`, yielding
`f(T.A x + T.b)`. -/
noncomputable def applyAffineTransform {F : Type} [CommRing F] {n : Nat}
    (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i : Fin n =>
    ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j + MvPolynomial.C (T.b i)) f

/-- Membership in the affine (`GL_n(F) ⋉ F^n`) orbit of a polynomial class `𝒞`. -/
def InAffineOrbit (F : Type) [CommRing F] {n : Nat}
    (𝒞 : MvPolynomial (Fin n) F → Prop) (h : MvPolynomial (Fin n) F) : Prop :=
  ∃ (f : MvPolynomial (Fin n) F) (T : AffineTransform F n),
    𝒞 f ∧ h = applyAffineTransform T f

/-- The base class of `n`-variate polynomials of individual degree `≤ d` computed by a width-`w`
any-order `ROABP` over `F`. -/
def AnyOrderROABPClass (F : Type) [CommRing F] (n w d : Nat)
    (f : MvPolynomial (Fin n) F) : Prop :=
  HasIndivDegLe d f ∧ HasAnyOrderROABPWidth F f w

/-- The base class of `n`-variate polynomials of individual degree `≤ d` computed by a width-`w`
commutative `ROABP` over `F`. -/
def CommROABPClass (F : Type) [CommRing F] (n w d : Nat)
    (f : MvPolynomial (Fin n) F) : Prop :=
  HasIndivDegLe d f ∧ HasCommROABPWidth F f w

/-- The base class of `n`-variate polynomials of individual degree `≤ d` computed by a width-`w`
diagonal `ROABP` over `F`. -/
def DiagROABPClass (F : Type) [CommRing F] (n w d : Nat)
    (f : MvPolynomial (Fin n) F) : Prop :=
  HasIndivDegLe d f ∧ HasDiagROABPWidth F f w

/-- Any diagonal `ROABP` class member belongs to `CommROABPClass`. -/
theorem DiagROABPClass.asComm {F : Type} [CommRing F] {n w d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : DiagROABPClass F n w d f) :
    CommROABPClass F n w d f :=
  ⟨hf.1, hf.2.asCommROABPWidth⟩

/-- Any commutative `ROABP` class member belongs to `AnyOrderROABPClass`. -/
theorem CommROABPClass.toAnyOrder {F : Type} [CommRing F] {n w d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : CommROABPClass F n w d f) :
    AnyOrderROABPClass F n w d f :=
  ⟨hf.1, hf.2.toAnyOrder⟩

/-- Tightened Shpilka–Volkovich generator variable-block parameter `k = k₁ + k₂` for `BG21`
`Theorem 1.1` under `w`-cone concentration:
`k₁ = min n (Nat.log 2 w + 1)` and `k₂ = min n (min (w - 1) (d * Nat.log 2 w))`. -/
def bg21HittingSetParam (n w d : Nat) : Nat :=
  if w = 0 then 0 else min n (Nat.log 2 w + 1) + min n (min (w - 1) (d * Nat.log 2 w))

/-- The tightened parameter `bg21HittingSetParam n w d` is at most
`min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1`, and for `w ≥ 2` strictly implies
`BG21`'s printed `O(min (w^2) (2 d log w))` bound. -/
theorem bg21HittingSetParam_le_tight_and_paper (n w d : Nat) :
    bg21HittingSetParam n w d ≤ min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1 ∧
    bg21HittingSetParam n w d ≤ min (w ^ 2) (2 * d * Nat.log 2 w) + Nat.log 2 w + 1 := by
  by_cases hw : w = 0
  · subst hw
    simp [bg21HittingSetParam]
  · unfold bg21HittingSetParam
    simp only [hw, ↓reduceIte]
    have h1 : min n (Nat.log 2 w + 1) ≤ Nat.log 2 w + 1 := min_le_right _ _
    have h2 : min n (min (w - 1) (d * Nat.log 2 w)) ≤ min (w - 1) (d * Nat.log 2 w) :=
      min_le_right _ _
    have htight : min n (Nat.log 2 w + 1) + min n (min (w - 1) (d * Nat.log 2 w)) ≤
        min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1 := by omega
    have hw_sq : w - 1 ≤ w ^ 2 := by
      calc w - 1 ≤ w := Nat.sub_le w 1
        _ ≤ w * w := Nat.le_mul_self w
        _ = w ^ 2 := (pow_two w).symm
    have hd_dbl : d * Nat.log 2 w ≤ 2 * d * Nat.log 2 w := by
      have : d ≤ 2 * d := by omega
      exact Nat.mul_le_mul_right _ this
    have hmin_le : min (w - 1) (d * Nat.log 2 w) ≤ min (w ^ 2) (2 * d * Nat.log 2 w) :=
      le_min ((min_le_left _ _).trans hw_sq) ((min_le_right _ _).trans hd_dbl)
    exact ⟨htight, htight.trans (by omega)⟩

/-- Inverse affine transform `T⁻¹` over a field `F`, defined by `A⁻¹` and `-A⁻¹ b`. -/
noncomputable def invAffineTransform {F : Type} [Field F] {n : Nat}
    (T : AffineTransform F n) : AffineTransform F n where
  A := T.A⁻¹
  b := -(T.A⁻¹ *ᵥ T.b)
  det_ne_zero := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero T.det_ne_zero

/-- Applying `invAffineTransform T` cancels `applyAffineTransform T`. -/
theorem applyAffineTransform_inv_cancel {F : Type} [Field F] {n : Nat}
    (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) :
    applyAffineTransform (invAffineTransform T) (applyAffineTransform T f) = f := by
  have heq :
      (MvPolynomial.aeval (fun i : Fin n =>
        ∑ j : Fin n, MvPolynomial.C ((invAffineTransform T).A i j) * MvPolynomial.X j +
          MvPolynomial.C ((invAffineTransform T).b i))).toRingHom.comp
        (MvPolynomial.aeval (fun i : Fin n =>
          ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j +
            MvPolynomial.C (T.b i))).toRingHom =
      RingHom.id (MvPolynomial (Fin n) F) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, RingHom.id_apply]
      have hlin :
          (∑ j : Fin n, MvPolynomial.C (T.A i j) *
            (∑ k : Fin n, MvPolynomial.C (T.A⁻¹ j k) * MvPolynomial.X k +
              MvPolynomial.C (-(T.A⁻¹ *ᵥ T.b) j))) =
          MvPolynomial.X i - MvPolynomial.C (T.b i) := by
        have hsplit : ∀ j : Fin n,
            MvPolynomial.C (T.A i j) *
              (∑ k : Fin n, MvPolynomial.C (T.A⁻¹ j k) * MvPolynomial.X k +
                MvPolynomial.C (-(T.A⁻¹ *ᵥ T.b) j)) =
            (∑ k : Fin n, MvPolynomial.C (T.A i j * T.A⁻¹ j k) * MvPolynomial.X k) +
              MvPolynomial.C (-(T.A i j * (T.A⁻¹ *ᵥ T.b) j)) := by
          intro j
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_assoc, ← map_mul]
          · rw [← map_mul, mul_neg]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have hsum_x :
            (∑ k : Fin n, ∑ j : Fin n,
              MvPolynomial.C (T.A i j * T.A⁻¹ j k) * MvPolynomial.X k) =
            MvPolynomial.X i := by
          have h1 : ∀ k : Fin n,
              (∑ j : Fin n, MvPolynomial.C (T.A i j * T.A⁻¹ j k) * MvPolynomial.X k) =
                MvPolynomial.C ((T.A * T.A⁻¹) i k) * MvPolynomial.X k := by
            intro k
            rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
          simp_rw [h1]
          rw [Matrix.mul_nonsing_inv T.A (isUnit_iff_ne_zero.mpr T.det_ne_zero)]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hne; simp [Matrix.one_apply_ne hne.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hsum_c :
            (∑ j : Fin n, MvPolynomial.C (-(T.A i j * (T.A⁻¹ *ᵥ T.b) j)) :
              MvPolynomial (Fin n) F) =
            -MvPolynomial.C (T.b i) := by
          rw [← map_sum, Finset.sum_neg_distrib, map_neg]
          congr 1
          have hmv : (∑ j : Fin n, T.A i j * (T.A⁻¹ *ᵥ T.b) j) =
              (T.A *ᵥ (T.A⁻¹ *ᵥ T.b)) i := rfl
          rw [hmv, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv T.A (isUnit_iff_ne_zero.mpr T.det_ne_zero),
            Matrix.one_mulVec]
        rw [hsum_x, hsum_c, sub_eq_add_neg]
      change (∑ j : Fin n, MvPolynomial.C (T.A i j) *
          (∑ k : Fin n, MvPolynomial.C (T.A⁻¹ j k) * MvPolynomial.X k +
            MvPolynomial.C (-(T.A⁻¹ *ᵥ T.b) j))) + MvPolynomial.C (T.b i) =
        MvPolynomial.X i
      rw [hlin, sub_add_cancel]
  exact DFunLike.congr_fun heq f

/-- Over any field, `applyAffineTransform T f = 0 ↔ f = 0`. -/
theorem applyAffineTransform_eq_zero_iff {F : Type} [Field F] {n : Nat}
    (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) :
    applyAffineTransform T f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have h1 := congrArg (applyAffineTransform (invAffineTransform T)) h0
    rw [applyAffineTransform_inv_cancel] at h1
    simpa [applyAffineTransform] using h1
  · intro h0
    subst h0
    simp [applyAffineTransform]

/-- Evaluating `applyAffineTransform T f` at a point `x : Fin n → S` via `ι : F →+* S` equals
evaluating `f` at `(T.A *ᵥ x + T.b)`. -/
theorem eval₂Hom_applyAffineTransform {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (x : Fin n → S) (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval₂Hom ι x (applyAffineTransform T f) =
      MvPolynomial.eval₂Hom ι (fun i => ∑ j : Fin n, ι (T.A i j) * x j + ι (T.b i)) f := by
  have heq :
      (MvPolynomial.eval₂Hom ι x).comp
        (MvPolynomial.aeval (fun i : Fin n =>
          ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j +
            MvPolynomial.C (T.b i))).toRingHom =
      MvPolynomial.eval₂Hom ι (fun i => ∑ j : Fin n, ι (T.A i j) * x j + ι (T.b i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, map_add, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X']
  exact DFunLike.congr_fun heq f

/-- Pointwise evaluation specialization of `eval₂Hom_applyAffineTransform`. -/
theorem eval_applyAffineTransform {F : Type} [CommRing F] {n : Nat}
    (x : Fin n → F) (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (applyAffineTransform T f) =
      MvPolynomial.eval (fun i => ∑ j : Fin n, T.A i j * x j + T.b i) f :=
  eval₂Hom_applyAffineTransform (RingHom.id F) x T f

/-- `applyAffineTransform T` preserves `totalDegree ≤ f.totalDegree`, so `HasIndivDegLe d f`
yields `(applyAffineTransform T f).totalDegree ≤ n * d`. -/
theorem totalDegree_applyAffineTransform_le {F : Type} [CommRing F] {n d : Nat}
    (T : AffineTransform F n) {f : MvPolynomial (Fin n) F} (hf : HasIndivDegLe d f) :
    (applyAffineTransform T f).totalDegree ≤ n * d := by
  classical
  let L : Fin n → MvPolynomial (Fin n) F := fun i =>
    ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j + MvPolynomial.C (T.b i)
  have hL_deg : ∀ i : Fin n, (L i).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine Finset.sum_induction _ (fun (p : MvPolynomial (Fin n) F) => p.totalDegree ≤ 1)
      (fun _ _ ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb))
      (by simp) fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rcases subsingleton_or_nontrivial F with _ | _
    · simp [Subsingleton.elim (MvPolynomial.X j : MvPolynomial (Fin n) F) 0]
    · simp [MvPolynomial.totalDegree_X]
  have hbound : (applyAffineTransform T f).totalDegree ≤ f.totalDegree := by
    unfold applyAffineTransform
    change (MvPolynomial.aeval L f).totalDegree ≤ f.totalDegree
    conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
    refine Finset.sum_induction _ (fun (p : MvPolynomial (Fin n) F) => p.totalDegree ≤ f.totalDegree)
      (fun _ _ ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb))
      (by simp) fun e he => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod : (Finsupp.prod e fun i k => L i ^ k).totalDegree ≤
        ∑ i ∈ e.support, e i := by
      rw [Finsupp.prod]
      refine (MvPolynomial.totalDegree_finsetProd e.support fun i => L i ^ e i).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      exact (MvPolynomial.totalDegree_pow (L i) (e i)).trans (by simpa using Nat.mul_le_mul_left (e i) (hL_deg i))
    have hsum_eq : (∑ i ∈ e.support, e i) = monoDeg e := by
      unfold monoDeg
      exact Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi
    rw [hsum_eq] at hprod
    exact hprod.trans (monoDeg_le_totalDegree_of_mem_support he)
  exact hbound.trans (totalDegree_le_mul_of_hasIndivDegLe hf)

/-- Shifting `applyAffineTransform T f` by `g` equals composing the linear part `T.A` with
`shiftMap ι (T.A *ᵥ g + T.b) f`. -/
theorem shiftMap_applyAffineTransform {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (T : AffineTransform F n) (f : MvPolynomial (Fin n) F) :
    shiftMap ι g (applyAffineTransform T f) =
      MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (ι (T.A i j)) * MvPolynomial.X j)
        (shiftMap ι (fun i => ∑ j : Fin n, ι (T.A i j) * g j + ι (T.b i)) f) := by
  let L : Fin n → MvPolynomial (Fin n) S := fun i =>
    ∑ j : Fin n, MvPolynomial.C (ι (T.A i j)) * MvPolynomial.X j
  let z : Fin n → S := fun i => ∑ j : Fin n, ι (T.A i j) * g j + ι (T.b i)
  let Lhs : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) S :=
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι) (fun i => MvPolynomial.X i + MvPolynomial.C (g i))).comp
      (MvPolynomial.aeval (fun i : Fin n =>
        ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j + MvPolynomial.C (T.b i))).toRingHom
  let Rhs : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) S :=
    (MvPolynomial.aeval L).toRingHom.comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι) (fun i => MvPolynomial.X i + MvPolynomial.C (z i)))
  have heq : Lhs = Rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [Lhs, Rhs]
    · intro i
      simp only [Lhs, Rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', map_add, map_sum, map_mul,
        MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have h1 : ∀ j : Fin n,
          MvPolynomial.C (ι (T.A i j)) * (MvPolynomial.X j + MvPolynomial.C (g j)) =
            MvPolynomial.C (ι (T.A i j)) * MvPolynomial.X j +
              MvPolynomial.C (ι (T.A i j) * g j) := by
        intro j
        rw [mul_add, map_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [L, z, map_add, map_sum]
      ring
  exact DFunLike.congr_fun heq f

/-- Explicit `2 × 2` matrix polynomial counterexample refuting the printed `G(x) = M(y) N(z)`
factorization in `BG21` `Lemma 4.1` / `Corollary 4.3` / `Theorem 1.1`:
`ceMatrix F = !![1 + X₀ * X₁, X₀; X₁, 1]`. -/
noncomputable def ceMatrix (F : Type) [CommRing F] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
  !![1 + MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0; MvPolynomial.X 1, 1]

/-- **Refutation of `BG21`'s Printed Matrix Factorization `G(x) = M(y) N(z)`:**
Over **every** field `F` (of every characteristic, including characteristic `2`):
1. Every entry `(i, j)` of `ceMatrix F = !![1 + X₀ X₁, X₀; X₁, 1]` has `AnyOrderROABPClass F 2 2 1`
   (in fact `DiagROABPClass F 2 2 1`); yet
2. There exist NO rank `r ≤ 2`, `N : Matrix (Fin 2) (Fin r) (MvPolynomial (Fin 2) F)` depending only
   on `x₁`, and `M : Matrix (Fin r) (Fin 2) (MvPolynomial (Fin 2) F)` depending only on `x₀` such
   that `ceMatrix F = N * M`. -/
theorem bg21_matrix_factorization_refuted (F : Type) [Field F] :
    (∀ i j : Fin 2, AnyOrderROABPClass F 2 2 1 (ceMatrix F i j)) ∧
    ¬ ∃ (r : Nat) (N : Matrix (Fin 2) (Fin r) (MvPolynomial (Fin 2) F))
        (M : Matrix (Fin r) (Fin 2) (MvPolynomial (Fin 2) F)),
      r ≤ 2 ∧
      (∀ i k x₀ x₁, MvPolynomial.eval ![x₀, x₁] (N i k) = MvPolynomial.eval ![0, x₁] (N i k)) ∧
      (∀ k j x₀ x₁, MvPolynomial.eval ![x₀, x₁] (M k j) = MvPolynomial.eval ![x₀, 0] (M k j)) ∧
      ceMatrix F = N * M := by
  constructor
  · have h_diag_x01 :
        HasDiagROABPWidth F (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) 2 := by
      let B : ROABP F 2 2 :=
        { order := VarOrder.id 2
          init := ![1, 1]
          layers := ![
            [Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]],
            [Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]]]
          final := ![1, 1] }
      refine ⟨B, ?_, ?_⟩
      · intro k A hA i j hne
        fin_cases k
        · simp only [B] at hA
          change A ∈ [Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]] at hA
          rcases List.mem_cons.mp hA with h1 | h2
          · rw [h1]; exact Matrix.diagonal_apply_ne _ hne
          · rw [List.mem_singleton.mp h2]; exact Matrix.diagonal_apply_ne _ hne
        · simp only [B] at hA
          change A ∈ [Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]] at hA
          rcases List.mem_cons.mp hA with h1 | h2
          · rw [h1]; exact Matrix.diagonal_apply_ne _ hne
          · rw [List.mem_singleton.mp h2]; exact Matrix.diagonal_apply_ne _ hne
      · have hrange : List.finRange 2 = [0, 1] := rfl
        rw [ROABP.toMvPoly, ROABP.evalHom, ROABP.evalLayerList, hrange]
        simp only [List.map_cons, List.map_nil, B, VarOrder.id,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp : prodMatList [evalMatPoly MvPolynomial.C (MvPolynomial.X (0 : Fin 2))
              [Matrix.diagonal ![(1 : F), 0], Matrix.diagonal ![(0 : F), 1]],
            evalMatPoly MvPolynomial.C (MvPolynomial.X (1 : Fin 2))
              [Matrix.diagonal ![(1 : F), 0], Matrix.diagonal ![(0 : F), 1]]] =
            !![(1 : MvPolynomial (Fin 2) F), 0;
               0, MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)] := by
          rw [prodMatList, prodMatList, prodMatList, evalMatPoly_pair, evalMatPoly_pair,
            Matrix.mul_one]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, map_one, map_zero]
        rw [hp]
        simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two]
    have h_diag_pad1 : ∀ p : MvPolynomial (Fin 2) F,
        HasDiagROABPWidth F p 1 → HasDiagROABPWidth F p 2 := by
      intro p ⟨B, hdiag, hp⟩
      let embedMat : Matrix (Fin 1) (Fin 1) F → Matrix (Fin 2) (Fin 2) F := fun M =>
        Matrix.diagonal ![M 0 0, 0]
      let B2 : ROABP F 2 2 :=
        { order := B.order
          init := ![B.init 0, 0]
          layers := fun k => (B.layers k).map embedMat
          final := ![B.final 0, 0] }
      refine ⟨B2, ?_, ?_⟩
      · intro k A hA i j hne
        rcases List.mem_map.mp hA with ⟨A₀, _, rfl⟩
        exact Matrix.diagonal_apply_ne _ hne
      · rw [← hp]
        simp only [ROABP.toMvPoly, ROABP.evalHom]
        have hlay : ∀ (L : MatPoly F 1) (s : MvPolynomial (Fin 2) F),
            evalMatPoly MvPolynomial.C s (L.map embedMat) =
              Matrix.diagonal ![(evalMatPoly MvPolynomial.C s L) 0 0, 0] := by
          intro L s
          induction L with
          | nil =>
              ext i j
              fin_cases i <;> fin_cases j <;> simp [evalMatPoly]
          | cons A As ihl =>
              simp only [List.map_cons, evalMatPoly, ihl]
              ext i j
              fin_cases i <;> fin_cases j <;> simp [embedMat]
        have hrange : List.finRange 2 = [0, 1] := rfl
        have hM : B2.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange 2) =
            Matrix.diagonal ![(B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange 2)) 0 0, 0] := by
          rw [hrange]
          simp only [ROABP.evalLayerList, List.map_cons, List.map_nil, B2]
          rw [prodMatList, prodMatList, prodMatList, Matrix.mul_one]
          rw [prodMatList, prodMatList, prodMatList, Matrix.mul_one]
          rw [hlay, hlay]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hM]
        simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two, B2]
    have h_any_c : ∀ c : F, HasAnyOrderROABPWidth F (MvPolynomial.C c) 2 := fun c =>
      (h_diag_pad1 _ ⟨ROABP.const F (VarOrder.id 2) c,
        fun _ _ _ i j h => absurd (Subsingleton.elim i j) h,
        by simp [ROABP.toMvPoly]⟩).asCommROABPWidth.toAnyOrder
    have h_any_X : ∀ idx : Fin 2, HasAnyOrderROABPWidth F (MvPolynomial.X idx) 2 := fun idx =>
      (h_diag_pad1 _ ⟨ROABP.var F (VarOrder.id 2) idx,
        fun _ _ _ i j h => absurd (Subsingleton.elim i j) h,
        by simp [ROABP.toMvPoly, ROABP.evalHom_var]⟩).asCommROABPWidth.toAnyOrder
    have hdeg_ce : ∀ i j : Fin 2, HasIndivDegLe 1 (ceMatrix F i j) := by
      intro i j k
      fin_cases i <;> fin_cases j
      · change MvPolynomial.degreeOf k
            ((1 : MvPolynomial (Fin 2) F) + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ≤ 1
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        fin_cases k <;> simp [MvPolynomial.degreeOf_X]
      · change MvPolynomial.degreeOf k (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ≤ 1
        fin_cases k <;> simp [MvPolynomial.degreeOf_X]
      · change MvPolynomial.degreeOf k (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ≤ 1
        fin_cases k <;> simp [MvPolynomial.degreeOf_X]
      · change MvPolynomial.degreeOf k (1 : MvPolynomial (Fin 2) F) ≤ 1
        simp
    intro i j
    refine ⟨hdeg_ce i j, ?_⟩
    fin_cases i <;> fin_cases j
    · exact h_diag_x01.asCommROABPWidth.toAnyOrder
    · exact h_any_X 0
    · exact h_any_X 1
    · simpa [ceMatrix] using h_any_c 1
  · rintro ⟨r, N, M, hr, hN_indep, hM_indep, hEq⟩
    let evalMat {a b : Nat} (p : Fin 2 → F) (K : Matrix (Fin a) (Fin b) (MvPolynomial (Fin 2) F)) :
        Matrix (Fin a) (Fin b) F :=
      K.map (MvPolynomial.eval p)
    have hEval_mul : ∀ p : Fin 2 → F, evalMat p (N * M) = evalMat p N * evalMat p M := by
      intro p
      ext i j
      simp [evalMat, Matrix.mul_apply, map_sum, map_mul]
    have hN0M0 : evalMat ![0, 0] N * evalMat ![0, 0] M = (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [← hEval_mul, ← hEq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [evalMat, ceMatrix]
    have hM0N0 : evalMat ![0, 0] M * evalMat ![0, 0] N = (1 : Matrix (Fin r) (Fin r) F) := by
      rcases Nat.lt_trichotomy r 2 with hr_lt | rfl | hr_gt
      · interval_cases r
        · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 0) hN0M0
          simp [Matrix.mul_apply] at h00
        · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 0) hN0M0
          have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 1 1) hN0M0
          have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 1) hN0M0
          simp [Matrix.mul_apply] at h00 h11 h01
          have hprod : (evalMat ![0, 0] N 0 0 * evalMat ![0, 0] M 0 0) *
              (evalMat ![0, 0] N 1 0 * evalMat ![0, 0] M 0 1) = 1 := by
            rw [h00, h11, mul_one]
          have hzero : (evalMat ![0, 0] N 0 0 * evalMat ![0, 0] M 0 0) *
              (evalMat ![0, 0] N 1 0 * evalMat ![0, 0] M 0 1) = 0 := by
            rcases h01 with hN00 | hM01
            · simp [hN00]
            · simp [hM01]
          exact absurd (hprod.symm.trans hzero) one_ne_zero
      · have hdet : (evalMat ![0, 0] N).det * (evalMat ![0, 0] M).det = 1 := by
          rw [← Matrix.det_mul, hN0M0, Matrix.det_one]
        have hu : IsUnit (evalMat ![0, 0] N).det :=
          isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
        have hM_eq : evalMat ![0, 0] M = (evalMat ![0, 0] N)⁻¹ := by
          calc evalMat ![0, 0] M
              = (1 : Matrix (Fin 2) (Fin 2) F) * evalMat ![0, 0] M := by rw [Matrix.one_mul]
            _ = ((evalMat ![0, 0] N)⁻¹ * evalMat ![0, 0] N) * evalMat ![0, 0] M := by
                  rw [Matrix.nonsing_inv_mul _ hu]
            _ = (evalMat ![0, 0] N)⁻¹ * (evalMat ![0, 0] N * evalMat ![0, 0] M) := by
                  rw [Matrix.mul_assoc]
            _ = (evalMat ![0, 0] N)⁻¹ := by rw [hN0M0, Matrix.mul_one]
        rw [hM_eq, Matrix.nonsing_inv_mul _ hu]
      · omega
    have hN_eval : ∀ x₀ x₁, evalMat ![x₀, x₁] N = evalMat ![0, x₁] N := by
      intro x₀ x₁; ext i k; exact hN_indep i k x₀ x₁
    have hM_eval : ∀ x₀ x₁, evalMat ![x₀, x₁] M = evalMat ![x₀, 0] M := by
      intro x₀ x₁; ext k j; exact hM_indep k j x₀ x₁
    have h_ce11 : evalMat ![1, 1] (N * M) = evalMat ![0, 1] (N * M) * evalMat ![1, 0] (N * M) := by
      rw [hEval_mul ![1, 1], hEval_mul ![0, 1], hEval_mul ![1, 0]]
      rw [hN_eval 1 1, hM_eval 1 1]
      calc evalMat ![0, 1] N * evalMat ![1, 0] M
          = evalMat ![0, 1] N * ((1 : Matrix (Fin r) (Fin r) F) * evalMat ![1, 0] M) := by
              rw [Matrix.one_mul]
        _ = evalMat ![0, 1] N * ((evalMat ![0, 0] M * evalMat ![0, 0] N) * evalMat ![1, 0] M) := by
              rw [hM0N0]
        _ = (evalMat ![0, 1] N * evalMat ![0, 0] M) * (evalMat ![0, 0] N * evalMat ![1, 0] M) := by
              simp only [Matrix.mul_assoc]
        _ = (evalMat ![0, 1] N * evalMat ![0, 1] M) * (evalMat ![1, 0] N * evalMat ![1, 0] M) := by
              rw [hM_eval 0 1, hN_eval 1 0]
    rw [← hEq] at h_ce11
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 0) h_ce11
    simp [evalMat, ceMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00

end OrbitAndMatrixRefutation

/-! ## Section 2: Scalar `SplitRank ≤ w` & `w`-Cone Concentration (`Lemma 4.1`) -/

section SplitRankAndWCone

/-- Predicate asserting that `p : MvPolynomial (Fin n) R` only uses variables inside `S : Finset (Fin n)`. -/
def SupportedInVars {R : Type*} [CommSemiring R] {n : Nat}
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ e ∈ p.support, ∀ i : Fin n, i ∉ S → e i = 0

/-- `0` is supported in any variable subset `S`. -/
theorem supportedInVars_zero {R : Type*} [CommSemiring R] {n : Nat} (S : Finset (Fin n)) :
    SupportedInVars S (0 : MvPolynomial (Fin n) R) := by
  intro e he
  simp at he

/-- Constants `C c` are supported in any variable subset `S`. -/
theorem supportedInVars_C {R : Type*} [CommSemiring R] {n : Nat} (S : Finset (Fin n)) (c : R) :
    SupportedInVars S (MvPolynomial.C c) := by
  intro e he i _
  have hc : (MvPolynomial.C c : MvPolynomial (Fin n) R).coeff e ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  by_cases h0 : e = 0
  · subst h0; rfl
  · simp [MvPolynomial.coeff_C, Ne.symm h0] at hc

/-- `X v` is supported in `S` whenever `v ∈ S`. -/
theorem supportedInVars_X {R : Type*} [CommSemiring R] {n : Nat} {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) :
    SupportedInVars S (MvPolynomial.X v : MvPolynomial (Fin n) R) := by
  intro e he i hi
  have hc : (MvPolynomial.X v : MvPolynomial (Fin n) R).coeff e ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_X] at hc
  by_cases heq : Finsupp.single v 1 = e
  · subst heq
    have hne : v ≠ i := fun h => hi (h ▸ hv)
    exact Finsupp.single_eq_of_ne hne.symm
  · simp [heq] at hc

/-- `SupportedInVars S` is closed under addition. -/
theorem supportedInVars_add {R : Type*} [CommSemiring R] {n : Nat} {S : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) R} (hp : SupportedInVars S p) (hq : SupportedInVars S q) :
    SupportedInVars S (p + q) := by
  intro e he i hi
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hp e h i hi
  · exact hq e h i hi

/-- `SupportedInVars S` is closed under multiplication. -/
theorem supportedInVars_mul {R : Type*} [CommSemiring R] {n : Nat} {S : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) R} (hp : SupportedInVars S p) (hq : SupportedInVars S q) :
    SupportedInVars S (p * q) := by
  intro e he i hi
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q he) with ⟨a, ha, b, hb, rfl⟩
  simp [hp a ha i hi, hq b hb i hi]

/-- `SupportedInVars S` is closed under finite sums. -/
theorem supportedInVars_sum {R ι : Type*} [CommSemiring R] {n : Nat} {S : Finset (Fin n)}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (hf : ∀ x ∈ s, SupportedInVars S (f x)) :
    SupportedInVars S (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportedInVars_zero]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact supportedInVars_add (hf a (Finset.mem_insert_self a t))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- `shiftMap` preserves `SupportedInVars S`. -/
theorem supportedInVars_shiftMap {F K : Type*} [CommRing F] [CommRing K] {n : Nat}
    {S : Finset (Fin n)} (ι : F →+* K) (g : Fin n → K) {p : MvPolynomial (Fin n) F}
    (hp : SupportedInVars S p) :
    SupportedInVars S (shiftMap ι g p) := by
  classical
  intro a ha i hi
  by_contra hnz
  have hcoeff0 : (shiftMap ι g p).coeff a = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum p, shiftMap_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_split : MvPolynomial.monomial b (p.coeff b) =
        MvPolynomial.C (p.coeff b) * MvPolynomial.monomial b (1 : F) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hb_split, shiftMap_mul, shiftMap_C, MvPolynomial.coeff_C_mul, coeff_shiftMap_monomial_one]
    have hnot : ¬ a ≤ b := fun hab => by
      have hle := hab i
      have hb0 := hp b hb i hi
      omega
    rw [transferEntry_eq_zero_of_not_le hnot, Nat.cast_zero, zero_mul, mul_zero]
  exact MvPolynomial.mem_support_iff.mp ha hcoeff0

/-- Disjointness of variable supports (`S` vs `Finset.univ \ S`) makes `(p * q).coeff (b + c)` split
exactly as `p.coeff b * q.coeff c`. -/
theorem coeff_mul_disjoint_supportedInVars {R : Type*} [CommRing R] {n : Nat}
    (S : Finset (Fin n)) {p q : MvPolynomial (Fin n) R}
    (hp : SupportedInVars S p) (hq : SupportedInVars (Finset.univ \ S) q)
    {b c : Fin n →₀ Nat} (hb : ∀ i : Fin n, i ∉ S → b i = 0)
    (hc : ∀ i : Fin n, i ∈ S → c i = 0) :
    (p * q).coeff (b + c) = p.coeff b * q.coeff c := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (b, c)]
  · intro x hx hne
    rcases Finset.HasAntidiagonal.mem_antidiagonal.mp hx with hsum
    by_cases hpb : x.1 ∈ p.support
    · by_cases hqc : x.2 ∈ q.support
      · exfalso
        apply hne
        ext i
        · by_cases hi : i ∈ S
          · have h1 := DFunLike.congr_fun hsum i
            have hx2 : x.2 i = 0 := hq x.2 hqc i (by simp [hi])
            have hc0 : c i = 0 := hc i hi
            simp only [Finsupp.add_apply, hx2, hc0, add_zero] at h1
            exact h1
          · simp [hp x.1 hpb i hi, hb i hi]
        · by_cases hi : i ∈ S
          · simp [hq x.2 hqc i (by simp [hi]), hc i hi]
          · have h1 := DFunLike.congr_fun hsum i
            have hx1 : x.1 i = 0 := hp x.1 hpb i hi
            have hb0 : b i = 0 := hb i hi
            simp only [Finsupp.add_apply, hx1, hb0, zero_add] at h1
            exact h1
      · simp [MvPolynomial.notMem_support_iff.mp hqc]
    · simp [MvPolynomial.notMem_support_iff.mp hpb]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

/-- Individual-degree truncation of `p : MvPolynomial (Fin n) R` keeping monomials with
`∀ i, e i ≤ d`. -/
noncomputable def truncIndivDeg {R : Type*} [CommRing R] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e ∈ p.support ∩ monomialsOfIndivDegLe n d, MvPolynomial.monomial e (p.coeff e)

/-- Exact coefficient characterization of `truncIndivDeg d p`. -/
theorem coeff_truncIndivDeg {R : Type*} [CommRing R] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ Nat) :
    (truncIndivDeg d p).coeff e = if ∀ i : Fin n, e i ≤ d then p.coeff e else 0 := by
  classical
  unfold truncIndivDeg
  rw [MvPolynomial.coeff_sum]
  split_ifs with hdeg
  · by_cases hmem : e ∈ p.support ∩ monomialsOfIndivDegLe n d
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · have hnot : e ∉ p.support := fun hp =>
          hmem (Finset.mem_inter.mpr ⟨hp, mem_monomialsOfIndivDegLe_iff.mpr hdeg⟩)
        exact (MvPolynomial.notMem_support_iff.mp hnot).symm
      · intro b hb
        have hne : b ≠ e := fun heq => hmem (heq ▸ hb)
        simp [MvPolynomial.coeff_monomial, hne]
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb_deg : ∀ i : Fin n, b i ≤ d :=
      mem_monomialsOfIndivDegLe_iff.mp (Finset.mem_inter.mp hb).2
    have hne : b ≠ e := fun heq => hdeg (heq ▸ hb_deg)
    simp [MvPolynomial.coeff_monomial, hne]

/-- Every `truncIndivDeg d p` satisfies `HasIndivDegLe d`. -/
theorem hasIndivDegLe_truncIndivDeg {R : Type*} [CommRing R] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) R) :
    HasIndivDegLe d (truncIndivDeg d p) := by
  intro i
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  by_contra hlt
  push Not at hlt
  have h0 : (truncIndivDeg d p).coeff e = 0 := by
    rw [coeff_truncIndivDeg]
    have hnot : ¬ ∀ j : Fin n, e j ≤ d := fun h => by have := h i; omega
    simp [hnot]
  exact MvPolynomial.mem_support_iff.mp he h0

/-- `truncIndivDeg d` preserves `SupportedInVars S`. -/
theorem supportedInVars_truncIndivDeg {R : Type*} [CommRing R] {n : Nat}
    {S : Finset (Fin n)} (d : Nat) {p : MvPolynomial (Fin n) R} (hp : SupportedInVars S p) :
    SupportedInVars S (truncIndivDeg d p) := by
  intro e he i hi
  by_cases hmem : e ∈ p.support
  · exact hp e hmem i hi
  · exfalso
    apply MvPolynomial.mem_support_iff.mp he
    rw [coeff_truncIndivDeg]
    split_ifs
    · exact MvPolynomial.notMem_support_iff.mp hmem
    · rfl

/-- If `f = ∑ j, p j * q j` with `SupportedInVars S (p j)`, `SupportedInVars (Sᶜ) (q j)`, and
`HasIndivDegLe d f`, then truncating every factor `p j`, `q j` to individual degree `≤ d`
preserves the sum `f = ∑ j, truncIndivDeg d (p j) * truncIndivDeg d (q j)` identically. -/
theorem sum_mul_eq_truncIndivDeg {R : Type*} [CommRing R] {n w d : Nat}
    (S : Finset (Fin n)) {f : MvPolynomial (Fin n) R} (hf : HasIndivDegLe d f)
    (p q : Fin w → MvPolynomial (Fin n) R)
    (hp : ∀ j : Fin w, SupportedInVars S (p j))
    (hq : ∀ j : Fin w, SupportedInVars (Finset.univ \ S) (q j))
    (heq : f = ∑ j : Fin w, p j * q j) :
    f = ∑ j : Fin w, truncIndivDeg d (p j) * truncIndivDeg d (q j) := by
  classical
  ext e
  by_cases he_deg : ∀ i : Fin n, e i ≤ d
  · rw [heq, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1_deg : ∀ i : Fin n, x.1 i ≤ d := fun i => by
      have h := DFunLike.congr_fun hxsum i
      simp only [Finsupp.add_apply] at h
      have := he_deg i
      omega
    have hx2_deg : ∀ i : Fin n, x.2 i ≤ d := fun i => by
      have h := DFunLike.congr_fun hxsum i
      simp only [Finsupp.add_apply] at h
      have := he_deg i
      omega
    rw [coeff_truncIndivDeg, coeff_truncIndivDeg]
    simp [hx1_deg, hx2_deg]
  · have hf0 : f.coeff e = 0 := by
      rcases not_forall.mp he_deg with ⟨i, hi⟩
      push Not at hi
      by_contra hnz
      have hle := (MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hnz)).trans (hf i)
      omega
    rw [hf0, MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hp1 : x.1 ∈ (truncIndivDeg d (p j)).support
    · by_cases hq2 : x.2 ∈ (truncIndivDeg d (q j)).support
      · exfalso
        apply he_deg
        intro i
        have h := DFunLike.congr_fun hxsum i
        simp only [Finsupp.add_apply] at h
        by_cases hi : i ∈ S
        · have hx2 : x.2 i = 0 := supportedInVars_truncIndivDeg d (hq j) x.2 hq2 i (by simp [hi])
          have hx1 : x.1 i ≤ d :=
            (MvPolynomial.monomial_le_degreeOf i hp1).trans (hasIndivDegLe_truncIndivDeg d (p j) i)
          omega
        · have hx1 : x.1 i = 0 := supportedInVars_truncIndivDeg d (hp j) x.1 hp1 i hi
          have hx2 : x.2 i ≤ d :=
            (MvPolynomial.monomial_le_degreeOf i hq2).trans (hasIndivDegLe_truncIndivDeg d (q j) i)
          omega
      · simp [MvPolynomial.notMem_support_iff.mp hq2]
    · simp [MvPolynomial.notMem_support_iff.mp hp1]

private noncomputable def varOrderSumEquiv {n : Nat} (S : Finset (Fin n)) :
    Fin S.card ⊕ Fin (Finset.univ \ S).card ≃ Fin n :=
  have hsum : S.card + (Finset.univ \ S).card = n := by
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hun : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  finSumFinEquiv.trans (finCongr hsum)

/-- Construct a `VarOrder n` placing every variable in `S : Finset (Fin n)` strictly before
position `S.card` and every variable in `Finset.univ \ S` at position `≥ S.card`. -/
noncomputable def varOrderOfSubset {n : Nat} (S : Finset (Fin n)) : VarOrder n :=
  let Sc : Finset (Fin n) := Finset.univ \ S
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eSc : Fin Sc.card ≃ Sc := (Fintype.equivFinOfCardEq (Fintype.card_coe Sc)).symm
  let eSumFin : Fin S.card ⊕ Fin Sc.card ≃ Fin n := varOrderSumEquiv S
  let eSumVar : S ⊕ Sc ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v =>
        if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      left_inv := fun x => by
        cases x with
        | inl a => simp [a.2]
        | inr b =>
            have hb : b.1 ∉ S := (Finset.mem_sdiff.mp b.2).2
            simp [hb]
      right_inv := fun v => by
        by_cases hv : v ∈ S <;> simp [hv] }
  let eqv : Fin n ≃ Fin n := (eSumFin.symm.trans (Equiv.sumCongr eS eSc)).trans eSumVar
  { posToVar := eqv
    varToPos := eqv.symm
    left_inv := eqv.left_inv
    right_inv := eqv.right_inv }

/-- Position `k : Fin n` maps into `S` under `varOrderOfSubset S` iff `k.val < S.card`. -/
theorem varOrderOfSubset_mem_iff {n : Nat} (S : Finset (Fin n)) (k : Fin n) :
    (varOrderOfSubset S).posToVar k ∈ S ↔ k.val < S.card := by
  classical
  let Sc : Finset (Fin n) := Finset.univ \ S
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eSc : Fin Sc.card ≃ Sc := (Fintype.equivFinOfCardEq (Fintype.card_coe Sc)).symm
  let eSumFin : Fin S.card ⊕ Fin Sc.card ≃ Fin n := varOrderSumEquiv S
  have hcase : ∀ x : Fin S.card ⊕ Fin Sc.card,
      (eSumFin x).val < S.card ↔ ∃ a : Fin S.card, x = Sum.inl a := by
    intro x
    cases x with
    | inl a =>
        simp only [eSumFin, varOrderSumEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, a.isLt, true_iff]
        exact ⟨a, rfl⟩
    | inr b =>
        simp only [eSumFin, varOrderSumEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_natAdd, reduceCtorEq, exists_false, iff_false]
        omega
  cases h : eSumFin.symm k with
  | inl a =>
      have hk : k = eSumFin (Sum.inl a) := (Equiv.symm_apply_eq eSumFin).mp h
      have hlt : k.val < S.card := by rw [hk]; exact (hcase (Sum.inl a)).mpr ⟨a, rfl⟩
      have hpos : (varOrderOfSubset S).posToVar k = (eS a).1 := by
        change Sum.elim Subtype.val Subtype.val (Equiv.sumCongr eS eSc (eSumFin.symm k)) = (eS a).1
        rw [h]; rfl
      rw [hpos]
      simp [hlt, (eS a).2]
  | inr b =>
      have hk : k = eSumFin (Sum.inr b) := (Equiv.symm_apply_eq eSumFin).mp h
      have hnot : ¬ k.val < S.card := by
        rw [hk]
        intro hc
        rcases (hcase (Sum.inr b)).mp hc with ⟨a, ha⟩
        cases ha
      have hpos : (varOrderOfSubset S).posToVar k = (eSc b).1 := by
        change Sum.elim Subtype.val Subtype.val (Equiv.sumCongr eS eSc (eSumFin.symm k)) = (eSc b).1
        rw [h]; rfl
      have hmem_sc : (eSc b).1 ∉ S := (Finset.mem_sdiff.mp (eSc b).2).2
      rw [hpos]
      simp [hnot, hmem_sc]

/-- Scalar subset split-rank predicate replacing `BG21`'s erroneous matrix factorization:
for every subset `S : Finset (Fin n)`, `f` decomposes as `∑ j < w, p j * q j` with `p j`
supported in `S`, `q j` supported in `Finset.univ \ S`, and both having `HasIndivDegLe d`. -/
def HasSplitRank {F : Type} [CommRing F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (w d : Nat) : Prop :=
  ∀ S : Finset (Fin n), ∃ p q : Fin w → MvPolynomial (Fin n) F,
    (∀ j : Fin w, SupportedInVars S (p j) ∧ HasIndivDegLe d (p j)) ∧
    (∀ j : Fin w, SupportedInVars (Finset.univ \ S) (q j) ∧ HasIndivDegLe d (q j)) ∧
    f = ∑ j : Fin w, p j * q j

/-- Any polynomial in `AnyOrderROABPClass F n w d` satisfies `HasSplitRank f w d`. -/
theorem hasAnyOrderROABPWidth_implies_splitRank {F : Type} [CommRing F] {n w d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : AnyOrderROABPClass F n w d f) :
    HasSplitRank f w d := by
  intro S
  let σ : VarOrder n := varOrderOfSubset S
  obtain ⟨B, hBorder, hBpoly⟩ := hf.2 σ
  have heval_mat : ∀ (M : MatPoly F w) (v : Fin n) (T : Finset (Fin n)), v ∈ T →
      ∀ i j : Fin w, SupportedInVars T (evalMatPoly MvPolynomial.C (MvPolynomial.X v) M i j) := by
    intro M v T hv
    induction M with
    | nil => intro i j; simp [evalMatPoly, supportedInVars_zero]
    | cons A As ih =>
        intro i j
        simp only [evalMatPoly, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        exact supportedInVars_add (supportedInVars_C T _)
          (supportedInVars_mul (supportedInVars_X hv) (ih i j))
  have heval_list : ∀ (ks : List (Fin n)) (T : Finset (Fin n)),
      (∀ k ∈ ks, B.order.posToVar k ∈ T) →
      ∀ i j : Fin w, SupportedInVars T
        ((B.evalLayerList MvPolynomial.C MvPolynomial.X ks) i j) := by
    intro ks T hks
    induction ks with
    | nil =>
        intro i j
        simp only [ROABP.evalLayerList, List.map_nil, prodMatList]
        by_cases hij : i = j
        · subst hij; simpa using supportedInVars_C T (1 : F)
        · simpa [Matrix.one_apply_ne hij] using supportedInVars_zero T
    | cons k ks ih =>
        intro i j
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList] at ih ⊢
        simp only [Matrix.mul_apply]
        refine supportedInVars_sum Finset.univ _ fun t _ => ?_
        exact supportedInVars_mul
          (heval_mat (B.layers k) (B.order.posToVar k) T
            (hks k (List.mem_cons_self)) i t)
          (ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) t j)
  have htake_mem : ∀ k ∈ (List.finRange n).take S.card, B.order.posToVar k ∈ S := by
    intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
    rw [List.getElem_take, List.getElem_finRange, hBorder]
    exact (varOrderOfSubset_mem_iff S ⟨idx, hidx.2⟩).mpr hidx.1
  have hdrop_mem : ∀ k ∈ (List.finRange n).drop S.card,
      B.order.posToVar k ∈ (Finset.univ \ S) := by
    intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    simp only [List.length_drop, List.length_finRange] at hidx
    rw [List.getElem_drop, List.getElem_finRange, hBorder]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [varOrderOfSubset_mem_iff]
    simp only [Fin.val_cast]
    omega
  let p0 : Fin w → MvPolynomial (Fin n) F :=
    Matrix.vecMul (fun i => MvPolynomial.C (B.init i))
      (B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).take S.card))
  let q0 : Fin w → MvPolynomial (Fin n) F :=
    (B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).drop S.card)) *ᵥ
      (fun j => MvPolynomial.C (B.final j))
  have hp0_supp : ∀ j : Fin w, SupportedInVars S (p0 j) := fun j => by
    unfold p0 Matrix.vecMul
    exact supportedInVars_sum Finset.univ _ fun i _ =>
      supportedInVars_mul (supportedInVars_C S _)
        (heval_list ((List.finRange n).take S.card) S htake_mem i j)
  have hq0_supp : ∀ j : Fin w, SupportedInVars (Finset.univ \ S) (q0 j) := fun j => by
    unfold q0 Matrix.mulVec
    exact supportedInVars_sum Finset.univ _ fun i _ =>
      supportedInVars_mul
        (heval_list ((List.finRange n).drop S.card) (Finset.univ \ S) hdrop_mem j i)
        (supportedInVars_C (Finset.univ \ S) _)
  have hf_eq : f = ∑ j : Fin w, p0 j * q0 j := by
    rw [← hBpoly, ROABP.toMvPoly, B.evalHom_split MvPolynomial.C MvPolynomial.X S.card]
    change p0 ⬝ᵥ q0 = ∑ j : Fin w, p0 j * q0 j
    rfl
  refine ⟨fun j => truncIndivDeg d (p0 j), fun j => truncIndivDeg d (q0 j), ?_, ?_, ?_⟩
  · intro j
    exact ⟨supportedInVars_truncIndivDeg d (hp0_supp j), hasIndivDegLe_truncIndivDeg d (p0 j)⟩
  · intro j
    exact ⟨supportedInVars_truncIndivDeg d (hq0_supp j), hasIndivDegLe_truncIndivDeg d (q0 j)⟩
  · exact sum_mul_eq_truncIndivDeg S hf.1 p0 q0 hp0_supp hq0_supp hf_eq

/-- Restrict a polynomial supported inside `S` to variables `Fin S.card` via `eS : Fin S.card ≃ S`. -/
noncomputable def restrictVar {F : Type*} [CommRing F] {n : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin S.card) F :=
  MvPolynomial.aeval (fun i : Fin n =>
    if hi : i ∈ S then MvPolynomial.X (eS.symm ⟨i, hi⟩) else 0) p

/-- Embed a monomial in `Fin S.card` back to `Fin n` via `eS : Fin S.card ≃ S`. -/
noncomputable def liftMono {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    (b : Fin S.card →₀ Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n =>
    if hi : i ∈ S then b (eS.symm ⟨i, hi⟩) else 0

/-- `liftMono eS b` vanishes outside `S`. -/
theorem liftMono_not_mem {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    (b : Fin S.card →₀ Nat) {i : Fin n} (hi : i ∉ S) :
    liftMono eS b i = 0 := by
  simp [liftMono, hi]

/-- `liftMono eS b` preserves `coneSize`: `coneSize (liftMono eS b) = coneSize b`. -/
theorem coneSize_liftMono {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    (b : Fin S.card →₀ Nat) :
    coneSize (liftMono eS b) = coneSize b := by
  classical
  unfold coneSize
  let g : Fin n → Nat := fun i => liftMono eS b i + 1
  have hS : (∏ i : Fin n, g i) =
      (∏ i ∈ S, g i) * (∏ i ∈ Finset.univ \ S, g i) := by
    have hun : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    rw [← Finset.prod_union hdisj, hun]
  have hSc1 : (∏ i ∈ Finset.univ \ S, g i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [g, liftMono_not_mem eS b hni]
  have hS_prod : (∏ i ∈ S, g i) = ∏ t : Fin S.card, (b t + 1) := by
    rw [← Finset.prod_coe_sort S]
    have he := (Equiv.prod_comp eS (fun x : S => g x.1)).symm
    rw [he]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [g, liftMono, (eS t).2]
  change (∏ i : Fin n, g i) = ∏ t : Fin S.card, (b t + 1)
  rw [hS, hSc1, mul_one, hS_prod]

/-- `restrictVar eS` preserves `HasIndivDegLe d`. -/
theorem hasIndivDegLe_restrictVar {F : Type*} [CommRing F] {n d : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S) {p : MvPolynomial (Fin n) F}
    (hdeg : HasIndivDegLe d p) :
    HasIndivDegLe d (restrictVar eS p) := by
  classical
  intro t
  rw [MvPolynomial.degreeOf_le_iff]
  intro b hb
  by_contra hlt
  push Not at hlt
  have h0 : (restrictVar eS p).coeff b = 0 := by
    unfold restrictVar
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hsub : ∀ i : Fin n, i ∈ e.support → i ∈ S
    · have hprod : (Finsupp.prod e fun i k =>
          (if hi : i ∈ S then (MvPolynomial.X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F) else 0) ^ k) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u : Fin S.card => e (eS u).1)
            (1 : F) := by
        rw [Finsupp.prod]
        have h1 : ∀ i ∈ e.support,
            (if hi : i ∈ S then (MvPolynomial.X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F) else 0) ^ e i =
              MvPolynomial.monomial
                (if hi : i ∈ S then Finsupp.single (eS.symm ⟨i, hi⟩) (e i) else 0) (1 : F) := by
          intro i hi
          have hiS := hsub i hi
          simp only [hiS, ↓reduceDIte, MvPolynomial.X_pow_eq_monomial]
        have hm : ∀ (T : Finset (Fin n)) (m : Fin n → (Fin S.card →₀ Nat)),
            (∏ i ∈ T, MvPolynomial.monomial (m i) (1 : F)) =
              MvPolynomial.monomial (∑ i ∈ T, m i) (1 : F) := by
          intro T m
          induction T using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
                Finset.sum_insert ha, mul_one]
        have hsum_exp : (∑ i ∈ e.support,
            if hi : i ∈ S then Finsupp.single (eS.symm ⟨i, hi⟩) (e i) else 0) =
            Finsupp.equivFunOnFinite.symm fun u : Fin S.card => e (eS u).1 := by
          ext u
          rw [Finsupp.finsetSum_apply]
          change (∑ i ∈ e.support, _) = e (eS u).1
          by_cases hu : (eS u).1 ∈ e.support
          · rw [Finset.sum_eq_single (eS u).1]
            · simp [(eS u).2]
            · intro i hi hne
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceDIte]
                have hne_u : eS.symm ⟨i, hiS⟩ ≠ u := fun h =>
                  hne (by have := congrArg (fun z => (eS z).1) h; simpa using this)
                simp [Finsupp.single_eq_of_ne hne_u.symm]
              · simp [hiS]
            · intro h; exact absurd hu h
          · rw [Finsupp.notMem_support_iff.mp hu]
            refine Finset.sum_eq_zero fun i hi => ?_
            by_cases hiS : i ∈ S
            · simp only [hiS, ↓reduceDIte]
              have hne_u : eS.symm ⟨i, hiS⟩ ≠ u := fun h => by
                have h1 : i = (eS u).1 := by simpa using congrArg (fun z => (eS z).1) h
                exact hu (h1 ▸ hi)
              simp [Finsupp.single_eq_of_ne hne_u.symm]
            · simp [hiS]
        rw [Finset.prod_congr rfl h1, hm, hsum_exp]
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne_exp :
          (Finsupp.equivFunOnFinite.symm fun u : Fin S.card => e (eS u).1) ≠ b := by
        intro heq
        have hv := DFunLike.congr_fun heq t
        have hle := (MvPolynomial.monomial_le_degreeOf (eS t).1 he).trans (hdeg (eS t).1)
        change e (eS t).1 = b t at hv
        omega
      simp [hne_exp]
    · push Not at hsub
      rcases hsub with ⟨i₀, hi₀, hni₀⟩
      have hpos : 0 < e i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      have hprod0 : (Finsupp.prod e fun i k =>
          (if hi : i ∈ S then (MvPolynomial.X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F) else 0) ^ k) =
          0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hi₀ ?_
        simp [hni₀, zero_pow (Nat.ne_of_gt hpos)]
      rw [hprod0, mul_zero]
      rfl
  exact MvPolynomial.mem_support_iff.mp hb h0

/-- Lifting map `MvPolynomial (Fin S.card) K →+* MvPolynomial (Fin n) K` sending `X t ↦ X (eS t).1`. -/
noncomputable def liftVar {K : Type*} [CommRing K] {n : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S) :
    MvPolynomial (Fin S.card) K →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun t : Fin S.card => MvPolynomial.X (eS t).1)

/-- `liftVar eS (monomial μ c) = monomial (liftMono eS μ) c`. -/
theorem liftVar_monomial {K : Type*} [CommRing K] {n : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S) (μ : Fin S.card →₀ Nat) (c : K) :
    liftVar eS (MvPolynomial.monomial μ c) = MvPolynomial.monomial (liftMono eS μ) c := by
  classical
  unfold liftVar
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  have h1 : ∀ t ∈ μ.support,
      (MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)
        (fun t => MvPolynomial.X (eS t).1) (MvPolynomial.X t ^ μ t)) =
      MvPolynomial.monomial (Finsupp.single (eS t).1 (μ t)) (1 : K) := by
    intro t _
    rw [map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.X_pow_eq_monomial]
  have hm : ∀ (T : Finset (Fin S.card)) (f : Fin S.card → (Fin n →₀ Nat)),
      (∏ t ∈ T, MvPolynomial.monomial (f t) (1 : K)) =
        MvPolynomial.monomial (∑ t ∈ T, f t) (1 : K) := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
          Finset.sum_insert ha, mul_one]
  have hexp : (∑ t ∈ μ.support, Finsupp.single (eS t).1 (μ t)) = liftMono eS μ := by
    ext i
    rw [Finsupp.finsetSum_apply]
    change (∑ t ∈ μ.support, Finsupp.single (eS t).1 (μ t) i) =
      if hi : i ∈ S then μ (eS.symm ⟨i, hi⟩) else 0
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      by_cases hmem : eS.symm ⟨i, hi⟩ ∈ μ.support
      · rw [Finset.sum_eq_single (eS.symm ⟨i, hi⟩)]
        · simp
        · intro t _ hne
          have hne' : (eS t).1 ≠ i := fun h => hne (eS.symm_apply_eq.mpr (Subtype.ext h.symm) |>.symm)
          simp [hne'.symm]
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne' : (eS t).1 ≠ i := fun h => hmem (by
          have hteq : t = eS.symm ⟨i, hi⟩ := eS.symm_apply_eq.mpr (Subtype.ext h.symm) |>.symm
          exact hteq ▸ ht)
        simp [hne'.symm]
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne' : (eS t).1 ≠ i := fun h => hi (h ▸ (eS t).2)
      simp [hne'.symm]
  rw [Finset.prod_congr rfl h1, hm, hexp, MvPolynomial.C_mul_monomial, mul_one]

/-- `liftMono eS` is injective. -/
theorem liftMono_injective {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S) :
    Function.Injective (liftMono eS) := by
  intro a b h
  ext t
  have hv := DFunLike.congr_fun h (eS t).1
  simpa [liftMono, (eS t).2] using hv

/-- Coefficient of `liftVar eS P` at `liftMono eS b` equals `P.coeff b`. -/
theorem coeff_liftVar_liftMono {K : Type*} [CommRing K] {n : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    (P : MvPolynomial (Fin S.card) K) (b : Fin S.card →₀ Nat) :
    (liftVar eS P).coeff (liftMono eS b) = P.coeff b := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ μ ∈ P.support,
      (liftVar eS (MvPolynomial.monomial μ (P.coeff μ))).coeff (liftMono eS b) =
        if μ = b then P.coeff b else 0 := by
    intro μ _
    rw [liftVar_monomial, MvPolynomial.coeff_monomial]
    by_cases hμb : μ = b
    · subst hμb; simp
    · have hne : liftMono eS μ ≠ liftMono eS b := fun h => hμb (liftMono_injective eS h)
      simp [hne, hμb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hb).symm

/-- For `SupportedInVars S p`, shifting `restrictVar eS p` by `(z ∘ eS)` and taking coefficient `b`
equals the coefficient of `shiftMap ι z p` at `liftMono eS b`. -/
theorem coeff_shiftMap_restrictVar {F K : Type*} [CommRing F] [CommRing K] {n : Nat}
    {S : Finset (Fin n)} (eS : Fin S.card ≃ S) (ι : F →+* K) (z : Fin n → K)
    {p : MvPolynomial (Fin n) F} (hp : SupportedInVars S p) (b : Fin S.card →₀ Nat) :
    (shiftMap ι (fun t => z (eS t).1) (restrictVar eS p)).coeff b =
      (shiftMap ι z p).coeff (liftMono eS b) := by
  classical
  have hcomp : liftVar eS (shiftMap ι (fun t => z (eS t).1) (restrictVar eS p)) = shiftMap ι z p := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    conv_rhs => rw [MvPolynomial.as_sum p]
    have h_res_sum : ∀ (T : Finset (Fin n →₀ Nat)) (g : (Fin n →₀ Nat) → MvPolynomial (Fin n) F),
        restrictVar eS (∑ v ∈ T, g v) = ∑ v ∈ T, restrictVar eS (g v) :=
      fun T g => by unfold restrictVar; exact map_sum _ _ _
    rw [h_res_sum, shiftMap_sum,
      map_sum (liftVar eS : MvPolynomial (Fin S.card) K →+* MvPolynomial (Fin n) K),
      shiftMap_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    unfold restrictVar
    have hsplit : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e (1 : F) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hsplit, map_mul, shiftMap_mul, map_mul, shiftMap_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, shiftMap_C, liftVar, MvPolynomial.eval₂Hom_C, shiftMap_C]
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    unfold shiftMap
    rw [map_prod, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiS : i ∈ S := by
      by_contra hni
      exact (Finsupp.mem_support_iff.mp hi) (hp e he i hni)
    simp only [map_pow, MvPolynomial.aeval_X, hiS, ↓reduceDIte, MvPolynomial.eval₂Hom_X',
      map_add, MvPolynomial.eval₂Hom_C]
    simp
  rw [← coeff_liftVar_liftMono eS, hcomp]

/-- Given `a' : Fin n →₀ Nat` supported in `S`, build its inverse image under `liftMono eS`. -/
noncomputable def unliftMono {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    (a : Fin n →₀ Nat) : Fin S.card →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun t => a (eS t).1

/-- When `∀ i ∉ S, a i = 0`, `liftMono eS (unliftMono eS a) = a`. -/
theorem liftMono_unliftMono {n : Nat} {S : Finset (Fin n)} (eS : Fin S.card ≃ S)
    {a : Fin n →₀ Nat} (ha : ∀ i : Fin n, i ∉ S → a i = 0) :
    liftMono eS (unliftMono eS a) = a := by
  ext i
  by_cases hi : i ∈ S
  · simp [liftMono, unliftMono, hi]
  · simp [liftMono, ha i hi, hi]

/-- Restrict a monomial `a : Fin n →₀ Nat` to coordinates inside `S`. -/
noncomputable def restrictMono {n : Nat} (S : Finset (Fin n)) (a : Fin n →₀ Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then a i else 0

/-- Restrict a monomial `a : Fin n →₀ Nat` to coordinates outside `S`. -/
noncomputable def complMono {n : Nat} (S : Finset (Fin n)) (a : Fin n →₀ Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 0 else a i

/-- `a = restrictMono S a + complMono S a` and `coneSize a` factors multiplicatively. -/
theorem restrictMono_add_complMono {n : Nat} (S : Finset (Fin n)) (a : Fin n →₀ Nat) :
    restrictMono S a + complMono S a = a ∧
    coneSize (restrictMono S a) * coneSize (complMono S a) = coneSize a := by
  constructor
  · ext i
    by_cases hi : i ∈ S <;> simp [restrictMono, complMono, hi]
  · classical
    unfold coneSize
    have hun : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hs1 : (∏ i : Fin n, (restrictMono S a i + 1)) = ∏ i ∈ S, (a i + 1) := by
      conv_lhs => rw [← hun, Finset.prod_union hdisj]
      have h1 : (∏ i ∈ S, (restrictMono S a i + 1)) = ∏ i ∈ S, (a i + 1) :=
        Finset.prod_congr rfl fun i hi => by simp [restrictMono, hi]
      have h2 : (∏ i ∈ Finset.univ \ S, (restrictMono S a i + 1)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [restrictMono, hni]
      rw [h1, h2, mul_one]
    have hs2 : (∏ i : Fin n, (complMono S a i + 1)) = ∏ i ∈ Finset.univ \ S, (a i + 1) := by
      conv_lhs => rw [← hun, Finset.prod_union hdisj]
      have h1 : (∏ i ∈ S, (complMono S a i + 1)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [complMono, hi]
      have h2 : (∏ i ∈ Finset.univ \ S, (complMono S a i + 1)) =
          ∏ i ∈ Finset.univ \ S, (a i + 1) :=
        Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [complMono, hni]
      rw [h1, h2, one_mul]
    rw [hs1, hs2]
    conv_rhs => rw [← hun, Finset.prod_union hdisj]

/-- Any polynomial `f ≠ 0` remains nonzero under `shiftMap ι z` over field extension `ι : F →+* K`. -/
theorem shiftMap_ne_zero_of_ne_zero {F K : Type*} [Field F] [Field K] {n : Nat}
    (ι : F →+* K) (z : Fin n → K) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    shiftMap ι z f ≠ 0 := by
  intro h0
  have hcomp : shiftMap (RingHom.id K) (-z) (shiftMap ι z f) = MvPolynomial.map ι f := by
    have heq :
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id K))
          (fun i => MvPolynomial.X i + MvPolynomial.C (-z i))).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
            (fun i => MvPolynomial.X i + MvPolynomial.C (z i))) =
        MvPolynomial.map ι := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_add, MvPolynomial.eval₂Hom_C,
          RingHom.id_apply, MvPolynomial.map_X, map_neg]
        ring
    exact DFunLike.congr_fun heq f
  rw [h0] at hcomp
  have hzero : shiftMap (RingHom.id K) (-z) (0 : MvPolynomial (Fin n) K) = 0 := by
    unfold shiftMap; exact map_zero _
  rw [hzero] at hcomp
  apply hf
  ext e
  have hc := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff e) hcomp.symm
  rw [MvPolynomial.coeff_map] at hc
  have hz0 : (0 : MvPolynomial (Fin n) K).coeff e = 0 := rfl
  rw [hz0] at hc
  exact ι.injective (hc.trans (map_zero ι).symm)

/-- **Subset-Independent `w`-Cone Concentration Engine (repaired `BG21` `Lemma 4.1` / `Cor 4.3` core):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F` and any `f ≠ 0` satisfying `HasIndivDegLe d f`
and `HasSplitRank f w d` (`1 ≤ w`), if `z : Fin n → MvPolynomial τ F` makes every `S`-subset of size
`S.card ≤ min n (Nat.log 2 w + 1)` algebraically independent over `F`, then
`shiftMap ιF (fun i => ιR (z i)) f` over `FractionRing (MvPolynomial τ F)` has a nonzero coefficient
at some monomial `a` satisfying `coneSize a ≤ w`, `∀ i, a i ≤ d`, and
`monoDeg a ≤ min (w - 1) (d * Nat.log 2 w)`. -/
theorem w_cone_concentration_of_subset_algIndep {F τ : Type} [Field F] {n w d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hw : 1 ≤ w)
    {f : MvPolynomial (Fin n) F} (hdeg : HasIndivDegLe d f)
    (hsplit : HasSplitRank f w d) (hf : f ≠ 0)
    (z : Fin n → MvPolynomial τ F)
    (hz_sub : ∀ S : Finset (Fin n), S.card ≤ min n (Nat.log 2 w + 1) →
      IsAlgIndependent (fun s : S => z s.1)) :
    let K := FractionRing (MvPolynomial τ F)
    let ιR : MvPolynomial τ F →+* K := algebraMap (MvPolynomial τ F) K
    let ιF : F →+* K := ιR.comp MvPolynomial.C
    let Fz : MvPolynomial (Fin n) K := shiftMap ιF (fun i => ιR (z i)) f
    ∃ a : Fin n →₀ Nat,
      Fz.coeff a ≠ 0 ∧
      coneSize a ≤ w ∧
      (∀ i : Fin n, a i ≤ d) ∧
      monoDeg a ≤ min (w - 1) (d * Nat.log 2 w) := by
  classical
  intro K ιR ιF Fz
  let zK : Fin n → K := fun i => ιR (z i)
  have hFz_ne : Fz ≠ 0 := shiftMap_ne_zero_of_ne_zero ιF zK hf
  have hsupp_ne : Fz.support.Nonempty := MvPolynomial.support_nonempty.mpr hFz_ne
  obtain ⟨a, ha_supp, ha_min⟩ := Finset.exists_min_image Fz.support coneSize hsupp_ne
  have ha_coeff : Fz.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha_supp
  have hFz_deg : HasIndivDegLe d Fz := hasIndivDegLe_shiftMap ιF zK hdeg
  have ha_deg : ∀ i : Fin n, a i ≤ d := fun i =>
    (MvPolynomial.monomial_le_degreeOf i ha_supp).trans (hFz_deg i)
  have ha_cone : coneSize a ≤ w := by
    by_contra hgt
    push Not at hgt
    let k₁ := min n (Nat.log 2 w + 1)
    have hS_ex : ∃ S : Finset (Fin n),
        S ⊆ a.support ∧ S.card ≤ k₁ ∧ w < coneSize (restrictMono S a) := by
      by_cases hcard : Nat.log 2 w + 1 ≤ a.support.card
      · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
        have hn_ge : Nat.log 2 w + 1 ≤ n :=
          hcard.trans ((Finset.card_le_univ a.support).trans (by rw [Fintype.card_fin]))
        have hk1_eq : k₁ = Nat.log 2 w + 1 := min_eq_right hn_ge
        refine ⟨S, hS_sub, by rw [hk1_eq, hS_card], ?_⟩
        have hsupp_eq : (restrictMono S a).support = S := by
          ext i
          simp only [Finsupp.mem_support_iff, restrictMono, Finsupp.coe_equivFunOnFinite_symm]
          by_cases hi : i ∈ S
          · simp [hi, Finsupp.mem_support_iff.mp (hS_sub hi)]
          · simp [hi]
        have hpow_gt : w < 2 ^ S.card := by
          rw [hS_card]
          exact Nat.lt_pow_succ_log_self (by norm_num) w
        exact hpow_gt.trans_le (by
          have hle := two_pow_support_card_le_coneSize (restrictMono S a)
          rw [hsupp_eq] at hle
          exact hle)
      · push Not at hcard
        have hk1_ge : a.support.card ≤ k₁ :=
          le_min ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin])) hcard.le
        have hres_eq : restrictMono a.support a = a := by
          ext i
          simp only [restrictMono, Finsupp.coe_equivFunOnFinite_symm, Finsupp.mem_support_iff]
          split_ifs with h
          · rfl
          · exact (not_not.mp h).symm
        refine ⟨a.support, Finset.Subset.rfl, hk1_ge, by rw [hres_eq]; exact hgt⟩
    obtain ⟨S, _, hS_card, hS_cone_gt⟩ := hS_ex
    obtain ⟨p, q, hp, hq, hf_eq⟩ := hsplit S
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let P_S : Fin w → MvPolynomial (Fin S.card) F := fun j => restrictVar eS (p j)
    let z_S : Fin S.card → MvPolynomial τ F := fun t => z (eS t).1
    have hzS_indep : IsAlgIndependent z_S := (hz_sub S hS_card).comp_inj eS.injective
    have hPS_deg : HasVecIndivDegLe d P_S := fun j => hasIndivDegLe_restrictVar eS (hp j).2
    obtain ⟨A_S, hA_closed, _, hA_basis, _⟩ :=
      lemma3_2_algIndep_shift_coneClosed hchar P_S hPS_deg z_S hzS_indep
    let b0 : Fin n →₀ Nat := restrictMono S a
    let c0 : Fin n →₀ Nat := complMono S a
    have hb0_supp : ∀ i : Fin n, i ∉ S → b0 i = 0 := fun i hi => by simp [b0, restrictMono, hi]
    have hc0_supp : ∀ i : Fin n, i ∈ S → c0 i = 0 := fun i hi => by simp [c0, complMono, hi]
    have ha_sum : b0 + c0 = a := (restrictMono_add_complMono S a).1
    have hcone_prod : coneSize b0 * coneSize c0 = coneSize a := (restrictMono_add_complMono S a).2
    let u0 : Fin S.card →₀ Nat := unliftMono eS b0
    have hbu0 : liftMono eS u0 = b0 := liftMono_unliftMono eS hb0_supp
    let p_shifted : Fin w → MvPolynomial (Fin n) K := fun j => shiftMap ιF zK (p j)
    let q_shifted : Fin w → MvPolynomial (Fin n) K := fun j => shiftMap ιF zK (q j)
    have hFz_decomp : Fz = ∑ j : Fin w, p_shifted j * q_shifted j := by
      change shiftMap ιF zK f = _
      rw [hf_eq, shiftMap_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [shiftMap_mul]
    have hPS_shifted_vec : ∀ j : Fin w, ∀ u : Fin S.card →₀ Nat,
        (shiftVec ιF (fun t => ιR (z_S t)) P_S j).coeff u = (p_shifted j).coeff (liftMono eS u) :=
      fun j u => coeff_shiftMap_restrictVar eS ιF zK (hp j).1 u
    have hu0_span : vecCoeff (shiftVec ιF (fun t => ιR (z_S t)) P_S) u0 ∈
        Submodule.span K (vecCoeff (shiftVec ιF (fun t => ιR (z_S t)) P_S) ''
          (A_S : Set (Fin S.card →₀ Nat))) := by
      have hspan := hA_basis.2
      unfold shiftVecFrac at hspan
      rw [hspan]
      exact Submodule.subset_span ⟨u0, rfl⟩
    have ha_span_coeff : Fz.coeff a ∈
        Submodule.span K (Set.range fun u : A_S => Fz.coeff (liftMono eS u.1 + c0)) := by
      have hdot_mem : ∀ v : Fin w → K,
          v ∈ Submodule.span K (vecCoeff (shiftVec ιF (fun t => ιR (z_S t)) P_S) ''
            (A_S : Set (Fin S.card →₀ Nat))) →
          (∑ j : Fin w, v j * (q_shifted j).coeff c0) ∈
            Submodule.span K (Set.range fun u : A_S => Fz.coeff (liftMono eS u.1 + c0)) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨u, huA, rfl⟩
          have hu_supp : ∀ i : Fin n, i ∉ S → liftMono eS u i = 0 :=
            fun i hi => liftMono_not_mem eS u hi
          have hcoeff_sum :
              (∑ j : Fin w, vecCoeff (shiftVec ιF (fun t => ιR (z_S t)) P_S) u j *
                (q_shifted j).coeff c0) =
              Fz.coeff (liftMono eS u + c0) := by
            rw [hFz_decomp, MvPolynomial.coeff_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [vecCoeff, hPS_shifted_vec j u,
              coeff_mul_disjoint_supportedInVars S
                (supportedInVars_shiftMap ιF zK (hp j).1)
                (supportedInVars_shiftMap ιF zK (hq j).1)
                hu_supp hc0_supp]
          rw [hcoeff_sum]
          exact Submodule.subset_span ⟨⟨u, huA⟩, rfl⟩
        · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have hadd : (∑ j : Fin w, (x + y) j * (q_shifted j).coeff c0) =
              (∑ j : Fin w, x j * (q_shifted j).coeff c0) +
                (∑ j : Fin w, y j * (q_shifted j).coeff c0) := by
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [hadd]
          exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          have hsm : (∑ j : Fin w, (c • x) j * (q_shifted j).coeff c0) =
              c • (∑ j : Fin w, x j * (q_shifted j).coeff c0) := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [hsm]
          exact Submodule.smul_mem _ c hx
      have hdot_u0 := hdot_mem _ hu0_span
      have hu0_eq :
          (∑ j : Fin w, vecCoeff (shiftVec ιF (fun t => ιR (z_S t)) P_S) u0 j *
            (q_shifted j).coeff c0) = Fz.coeff a := by
        rw [← ha_sum, hFz_decomp, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [vecCoeff, hPS_shifted_vec j u0, hbu0,
          coeff_mul_disjoint_supportedInVars S
            (supportedInVars_shiftMap ιF zK (hp j).1)
            (supportedInVars_shiftMap ιF zK (hq j).1)
            hb0_supp hc0_supp]
      rw [← hu0_eq]
      exact hdot_u0
    have hex_nz : ∃ u ∈ A_S, Fz.coeff (liftMono eS u + c0) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hspan0 :
          Submodule.span K (Set.range fun u : A_S => Fz.coeff (liftMono eS u.1 + c0)) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨u, rfl⟩
        exact hall u.1 u.2
      rw [hspan0, Submodule.mem_bot] at ha_span_coeff
      exact ha_coeff ha_span_coeff
    obtain ⟨u, huA, hcu_ne⟩ := hex_nz
    have hu_cone : coneSize u ≤ w :=
      (coneSize_le_card_of_isConeClosed hA_closed huA).trans
        (isCoeffBasis_card_le_and_subset hA_basis).1
    have hlift_cone : coneSize (liftMono eS u) = coneSize u := coneSize_liftMono eS u
    have hadd_cone : coneSize (liftMono eS u + c0) = coneSize (liftMono eS u) * coneSize c0 := by
      classical
      unfold coneSize
      have hun : S ∪ (Finset.univ \ S) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
      have h1 : (∏ i : Fin n, ((liftMono eS u + c0) i + 1)) =
          (∏ i ∈ S, (liftMono eS u i + 1)) * (∏ i ∈ Finset.univ \ S, (c0 i + 1)) := by
        conv_lhs => rw [← hun, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          simp [Finsupp.add_apply, hc0_supp i hi]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [Finsupp.add_apply, liftMono_not_mem eS u hni]
      have h2 : (∏ i : Fin n, (liftMono eS u i + 1)) = ∏ i ∈ S, (liftMono eS u i + 1) := by
        conv_lhs => rw [← hun, Finset.prod_union hdisj]
        have hSc : (∏ i ∈ Finset.univ \ S, (liftMono eS u i + 1)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            simp [liftMono_not_mem eS u (Finset.mem_sdiff.mp hi).2]
        rw [hSc, mul_one]
      have h3 : (∏ i : Fin n, (c0 i + 1)) = ∏ i ∈ Finset.univ \ S, (c0 i + 1) := by
        conv_lhs => rw [← hun, Finset.prod_union hdisj]
        have hS1 : (∏ i ∈ S, (c0 i + 1)) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [hc0_supp i hi]
        rw [hS1, one_mul]
      rw [h1, h2, h3]
    have hc0_pos : 1 ≤ coneSize c0 := by
      unfold coneSize
      exact Finset.prod_pos fun i _ => Nat.succ_pos _
    have hlt_cone : coneSize (liftMono eS u + c0) < coneSize a := by
      rw [hadd_cone, ← hcone_prod, hlift_cone]
      have hlt_u : coneSize u < coneSize b0 := hu_cone.trans_lt hS_cone_gt
      exact Nat.mul_lt_mul_of_pos_right hlt_u hc0_pos
    have hmem_supp : liftMono eS u + c0 ∈ Fz.support := MvPolynomial.mem_support_iff.mpr hcu_ne
    exact absurd (ha_min _ hmem_supp) (Nat.not_le_of_gt hlt_cone)
  have hobs := observation2_1_cone_deg_support_bound hw ha_cone ha_deg
  exact ⟨a, ha_coeff, ha_cone, ha_deg, hobs.2.2⟩

/-- **Repaired `Lemma 4.1` (`BG21`, `w`-Cone Concentration of Scalar Any-Order ROABPs):**
Under `ringChar F = 0 ∨ d < ringChar F` and `1 ≤ w`, shifting any nonzero `f` in
`AnyOrderROABPClass F n w d` by algebraically independent polynomials `g : Fin n → MvPolynomial τ F`
produces a polynomial over `FractionRing (MvPolynomial τ F)` that is **`w`-cone concentrated**
(`HasConeConcentration ... (w + 1)` and explicit nonzero monomial `a` with `coneSize a ≤ w`). -/
theorem lemma4_1_anyOrderROABP_w_cone_concentration {F τ : Type} [Field F] {n w d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hw : 1 ≤ w)
    {f : MvPolynomial (Fin n) F} (hf_class : AnyOrderROABPClass F n w d f)
    (g : Fin n → MvPolynomial τ F) (hg : IsAlgIndependent g) :
    let K := FractionRing (MvPolynomial τ F)
    let ιR : MvPolynomial τ F →+* K := algebraMap (MvPolynomial τ F) K
    let ιF : F →+* K := ιR.comp MvPolynomial.C
    let Fg : MvPolynomial (Fin n) K := shiftMap ιF (fun i => ιR (g i)) f
    HasConeConcentration (fun _ : Fin 1 => Fg) (w + 1) ∧
    (f ≠ 0 → ∃ a : Fin n →₀ Nat,
      Fg.coeff a ≠ 0 ∧ coneSize a ≤ w ∧ (∀ i : Fin n, a i ≤ d) ∧
      monoDeg a ≤ min (w - 1) (d * Nat.log 2 w)) := by
  intro K ιR ιF Fg
  by_cases hf : f = 0
  · subst hf
    have hFg0 : Fg = 0 := by unfold Fg shiftMap; exact map_zero _
    refine ⟨⟨∅, fun _ he => absurd he (Finset.notMem_empty _), ?_⟩, fun h => absurd rfl h⟩
    refine ⟨by simp, ?_⟩
    have hspan_bot : coeffSpan (fun _ : Fin 1 => Fg) = ⊥ := by
      rw [coeffSpan, eq_bot_iff, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      ext j
      simp [vecCoeff, hFg0]
    rw [hspan_bot, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
  · have hsub : ∀ S : Finset (Fin n), S.card ≤ min n (Nat.log 2 w + 1) →
        IsAlgIndependent (fun s : S => g s.1) := fun S _ =>
      hg.comp_inj Subtype.val_injective
    obtain ⟨a, ha_coeff, ha_cone, ha_deg, ha_mono⟩ :=
      w_cone_concentration_of_subset_algIndep hchar hw hf_class.1
        (hasAnyOrderROABPWidth_implies_splitRank hf_class) hf g hsub
    refine ⟨?_, fun _ => ⟨a, ha_coeff, ha_cone, ha_deg, ha_mono⟩⟩
    refine ⟨{a}, fun e he => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp he]
      exact Nat.lt_succ_of_le ha_cone
    · constructor
      · rw [Fintype.linearIndependent_iff]
        intro v hv
        have h0 := congrFun hv 0
        simp only [Finset.univ_unique, Finset.sum_singleton,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecCoeff] at h0
        intro x
        have hxe : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp x.2)
        rw [hxe]
        exact (mul_eq_zero.mp h0).resolve_right ha_coeff
      · apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨e, _, rfl⟩
          exact Submodule.subset_span ⟨e, rfl⟩
        · rw [coeffSpan, Submodule.span_le]
          rintro _ ⟨e, rfl⟩
          have hratio : vecCoeff (fun _ : Fin 1 => Fg) e =
              (Fg.coeff e / Fg.coeff a) • vecCoeff (fun _ : Fin 1 => Fg) a := by
            ext j
            fin_cases j
            simp only [vecCoeff]
            exact (div_mul_cancel₀ (Fg.coeff e) ha_coeff).symm
          rw [hratio]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_singleton_self a, rfl⟩)

end SplitRankAndWCone

/-! ## Section 3: `Lemma 4.2`, `Corollary 4.3`, & `Theorem 1.1` (`BG21` Orbit Hitting Set) -/

section OrbitHittingSetTheorem

/-- **Lemma 4.2 (`BG21`):**
Any `m ≤ k ≤ n` linearly independent affine linear forms `x ↦ M x + b` evaluated on the
`k`-variate Shpilka–Volkovich generator `svGenPoly k α` (`α : Fin n ↪ F`) remain algebraically
independent over `F`. -/
theorem lemma4_2_affine_sv_algIndep {F : Type} [Field F] {n m k : Nat}
    (hm : m ≤ k) (_hk : k ≤ n) (α : Fin n ↪ F)
    (M : Matrix (Fin m) (Fin n) F) (hli : LinearIndependent F (fun i : Fin m => M i))
    (b : Fin m → F) :
    IsAlgIndependent (fun i : Fin m =>
      ∑ j : Fin n, MvPolynomial.C (M i j) * svGenPoly k α j + MvPolynomial.C (b i)) := by
  classical
  obtain ⟨col, hcol_det⟩ := exists_full_rank_col_submatrix M hli
  let Msub : Matrix (Fin m) (Fin m) F := M.submatrix id col
  have hcol_inj : Function.Injective col := by
    intro u₁ u₂ heq
    by_contra hne
    have h0 : Msub.det = 0 := Matrix.det_zero_of_column_eq hne fun i => by simp [Msub, heq]
    exact hcol_det h0
  let φ : MvPolynomial (Fin k ⊕ Fin k) F →+* MvPolynomial (Fin m) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun v =>
      match v with
      | Sum.inl u =>
          if hu : u.val < m then MvPolynomial.C (α (col ⟨u.val, hu⟩)) else 0
      | Sum.inr u =>
          if hu : u.val < m then MvPolynomial.X ⟨u.val, hu⟩ else 0
  have hφ_sv : ∀ j : Fin n,
      φ (svGenPoly k α j) =
        if h : ∃ t : Fin m, col t = j then MvPolynomial.X (Classical.choose h) else 0 := by
    intro j
    unfold svGenPoly
    rw [map_sum]
    have hterm : ∀ u : Fin k,
        φ (Polynomial.aeval (MvPolynomial.X (Sum.inl u) : MvPolynomial (Fin k ⊕ Fin k) F)
            (svLagrange α j) * MvPolynomial.X (Sum.inr u)) =
          if hu : u.val < m then
            MvPolynomial.C ((svLagrange α j).eval (α (col ⟨u.val, hu⟩))) *
              MvPolynomial.X ⟨u.val, hu⟩
          else 0 := by
      intro u
      rw [map_mul]
      by_cases hu : u.val < m
      · simp only [hu, ↓reduceDIte, φ, MvPolynomial.eval₂Hom_X']
        congr 1
        have hinl : φ (MvPolynomial.X (Sum.inl u) : MvPolynomial (Fin k ⊕ Fin k) F) =
            MvPolynomial.C (α (col ⟨u.val, hu⟩)) := by
          simp [φ, hu]
        induction svLagrange α j using Polynomial.induction_on' with
        | add p q hp hq =>
            rw [Polynomial.aeval_add, map_add, Polynomial.eval_add, map_add, hp, hq]
        | monomial deg c =>
            rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              map_mul, map_pow, MvPolynomial.eval₂Hom_C, hinl,
              Polynomial.eval_monomial, map_mul, map_pow]
      · simp only [hu, ↓reduceDIte, φ, MvPolynomial.eval₂Hom_X', mul_zero]
    rw [Finset.sum_congr rfl fun u _ => hterm u]
    by_cases h : ∃ t : Fin m, col t = j
    · simp only [h, ↓reduceDIte]
      set t₀ := Classical.choose h
      have ht₀ : col t₀ = j := Classical.choose_spec h
      let u₀ : Fin k := ⟨t₀.val, lt_of_lt_of_le t₀.isLt hm⟩
      rw [Finset.sum_eq_single u₀]
      · simp [u₀, t₀.isLt, ht₀]
      · intro u _ hne
        by_cases hu : u.val < m
        · simp only [hu, ↓reduceDIte]
          have hcol_ne : col ⟨u.val, hu⟩ ≠ j := by
            intro heq
            apply hne
            have hteq : (⟨u.val, hu⟩ : Fin m) = t₀ := hcol_inj (heq.trans ht₀.symm)
            exact Fin.ext (by simpa [u₀] using congrArg Fin.val hteq)
          rw [svLagrange_eval_ne α hcol_ne]
          simp
        · simp [hu]
      · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u.val < m
      · simp only [hu, ↓reduceDIte]
        have hcol_ne : col ⟨u.val, hu⟩ ≠ j := fun heq => h ⟨⟨u.val, hu⟩, heq⟩
        rw [svLagrange_eval_ne α hcol_ne]
        simp
      · simp [hu]
  have hMsub_li : LinearIndependent F (fun i : Fin m => Msub i) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det Msub).mpr (isUnit_iff_ne_zero.mpr hcol_det))
  have hMsub_alg := lemma2_13_affineForms_algIndep Msub hMsub_li b
  rw [isAlgIndependent_iff]
  intro Q hQ hz
  have hφ0 : φ (MvPolynomial.aeval (fun i : Fin m =>
      ∑ j : Fin n, MvPolynomial.C (M i j) * svGenPoly k α j + MvPolynomial.C (b i)) Q) = 0 := by
    rw [hz, map_zero]
  have hφC : ∀ c : F, φ (MvPolynomial.C c) = MvPolynomial.C c :=
    fun c => MvPolynomial.eval₂Hom_C _ _ _
  have hcomp :
      φ.comp (MvPolynomial.aeval (R := F) (fun i : Fin m =>
        ∑ j : Fin n, MvPolynomial.C (M i j) * svGenPoly k α j + MvPolynomial.C (b i))).toRingHom =
      (MvPolynomial.aeval (R := F) (fun i : Fin m =>
        ∑ t : Fin m, MvPolynomial.C (Msub i t) * MvPolynomial.X t + MvPolynomial.C (b i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, map_add, map_sum, map_mul, hφC]
      congr 1
      have hfilt :
          (∑ j : Fin n, MvPolynomial.C (M i j) * φ (svGenPoly k α j)) =
          ∑ t : Fin m, MvPolynomial.C (Msub i t) * MvPolynomial.X t := by
        have hsub :
            (∑ j : Fin n, MvPolynomial.C (M i j) * φ (svGenPoly k α j)) =
            ∑ j ∈ Finset.univ.image col, MvPolynomial.C (M i j) * φ (svGenPoly k α j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          have hno : ¬ ∃ t : Fin m, col t = j := fun ⟨t, ht⟩ =>
            hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
          simp [hφ_sv j, hno]
        rw [hsub, Finset.sum_image (fun t₁ _ t₂ _ h => hcol_inj h)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hex : ∃ t' : Fin m, col t' = col t := ⟨t, rfl⟩
        have hch : Classical.choose hex = t := hcol_inj (Classical.choose_spec hex)
        simp [hφ_sv (col t), hex, hch, Msub]
      rw [hfilt]
  have hres := DFunLike.congr_fun hcomp Q
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hres
  rw [hres] at hφ0
  exact hMsub_alg.eval_ne_zero hQ hφ0

/-- **Corollary 4.3 (`BG21`, Repaired with `w`-Cone Concentration & `k₁ = ⌊log₂ w⌋ + 1`):**
Let `F` have `ringChar F = 0 ∨ d < ringChar F`, `1 ≤ w`, `f ≠ 0` in `AnyOrderROABPClass F n w d`,
`T : AffineTransform F n`, and `α : Fin n ↪ F`. Let `k₁ := min n (Nat.log 2 w + 1)` and
`z i := ∑ j, C (T.A i j) * svGenPoly k₁ α j + C (T.b i)`. Then `shiftMap ιF (ιR ∘ z) f` over
`FractionRing (MvPolynomial (Fin k₁ ⊕ Fin k₁) F)` has a nonzero coefficient at some `a` with
`coneSize a ≤ w` and `monoDeg a ≤ min (w - 1) (d * Nat.log 2 w)`. -/
theorem corollary4_3_affine_sv_w_cone_concentration {F : Type} [Field F] {n w d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hw : 1 ≤ w)
    {f : MvPolynomial (Fin n) F} (hf_class : AnyOrderROABPClass F n w d f) (hf : f ≠ 0)
    (T : AffineTransform F n) (α : Fin n ↪ F) :
    let k₁ := min n (Nat.log 2 w + 1)
    let τ := Fin k₁ ⊕ Fin k₁
    let K := FractionRing (MvPolynomial τ F)
    let ιR : MvPolynomial τ F →+* K := algebraMap (MvPolynomial τ F) K
    let ιF : F →+* K := ιR.comp MvPolynomial.C
    let z : Fin n → MvPolynomial τ F := fun i =>
      ∑ j : Fin n, MvPolynomial.C (T.A i j) * svGenPoly k₁ α j + MvPolynomial.C (T.b i)
    let Fz : MvPolynomial (Fin n) K := shiftMap ιF (fun i => ιR (z i)) f
    ∃ a : Fin n →₀ Nat,
      Fz.coeff a ≠ 0 ∧
      coneSize a ≤ w ∧
      (∀ i : Fin n, a i ≤ d) ∧
      monoDeg a ≤ min (w - 1) (d * Nat.log 2 w) := by
  intro k₁ τ K ιR ιF z Fz
  refine w_cone_concentration_of_subset_algIndep hchar hw hf_class.1
    (hasAnyOrderROABPWidth_implies_splitRank hf_class) hf z ?_
  intro S hS_card
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let M_S : Matrix (Fin S.card) (Fin n) F := fun t j => T.A (eS t).1 j
  let b_S : Fin S.card → F := fun t => T.b (eS t).1
  have hli_rows : LinearIndependent F (fun i : Fin n => T.A i) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det T.A).mpr (isUnit_iff_ne_zero.mpr T.det_ne_zero))
  have hli_S : LinearIndependent F (fun t : Fin S.card => M_S t) :=
    hli_rows.comp (fun t => (eS t).1) (fun t₁ t₂ h => eS.injective (Subtype.ext h))
  have halg_fin := lemma4_2_affine_sv_algIndep hS_card (min_le_left _ _) α M_S hli_S b_S
  have halg_S : IsAlgIndependent (fun s : S => z s.1) := by
    convert halg_fin.comp_inj eS.symm.injective using 1
    funext s
    simp only [k₁, Function.comp_apply, z, M_S, b_S, Equiv.apply_symm_apply]
  exact halg_S

/-- **Nonzero Evaluation on `SV_{k₁ + k₂}` for Every Nonzero Affine-Orbit Polynomial:**
With `k := bg21HittingSetParam n w d`, `evalSV k α (applyAffineTransform T f) ≠ 0` whenever
`f ≠ 0`, `AnyOrderROABPClass F n w d f`, and `ringChar F = 0 ∨ d < ringChar F`. -/
theorem evalSV_ne_zero_anyOrderROABP_orbit {F : Type} [Field F] {n w d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    {f : MvPolynomial (Fin n) F} (hf_class : AnyOrderROABPClass F n w d f) (hf : f ≠ 0)
    (T : AffineTransform F n) (α : Fin n ↪ F) :
    evalSV (bg21HittingSetParam n w d) α (applyAffineTransform T f) ≠ 0 := by
  classical
  by_cases hw0 : w = 0
  · subst hw0
    exfalso
    obtain ⟨B, _, hB⟩ := hf_class.2 (VarOrder.id n)
    have h0 : B.toMvPoly = 0 := by
      simp [ROABP.toMvPoly, ROABP.evalHom, dotProduct]
    exact hf (hB.symm.trans h0)
  · have hw : 1 ≤ w := Nat.pos_of_ne_zero hw0
    let k₁ := min n (Nat.log 2 w + 1)
    let k₂ := min n (min (w - 1) (d * Nat.log 2 w))
    have hk_eq : bg21HittingSetParam n w d = k₁ + k₂ := by
      simp [bg21HittingSetParam, hw0, k₁, k₂]
    rw [hk_eq, evalSV_add_eq_shift_evalSV k₁ k₂ α (applyAffineTransform T f)]
    let R₁ := MvPolynomial (Fin k₁ ⊕ Fin k₁) F
    let L_poly : Fin n → MvPolynomial (Fin n) R₁ := fun i =>
      ∑ j : Fin n, MvPolynomial.C (MvPolynomial.C (T.A i j)) * MvPolynomial.X j
    let z : Fin n → R₁ := fun i =>
      ∑ j : Fin n, MvPolynomial.C (T.A i j) * svGenPoly k₁ α j + MvPolynomial.C (T.b i)
    let FzR1 : MvPolynomial (Fin n) R₁ := shiftMap MvPolynomial.C z f
    have hshift_eq :
        shiftMap MvPolynomial.C (svGenPoly k₁ α) (applyAffineTransform T f) =
          MvPolynomial.aeval L_poly FzR1 := by
      have heq :
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : F →+* R₁))
            (fun i => MvPolynomial.X i + MvPolynomial.C (svGenPoly k₁ α i))).comp
            (MvPolynomial.aeval (fun i : Fin n =>
              ∑ j : Fin n, MvPolynomial.C (T.A i j) * MvPolynomial.X j +
                MvPolynomial.C (T.b i))).toRingHom =
          (MvPolynomial.aeval (R := R₁) L_poly).toRingHom.comp
            (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : F →+* R₁))
              (fun i => MvPolynomial.X i + MvPolynomial.C (z i))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', map_add, map_sum, map_mul,
            MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have h1 : ∀ j : Fin n,
              MvPolynomial.C (MvPolynomial.C (T.A i j)) *
                  (MvPolynomial.X j + MvPolynomial.C (svGenPoly k₁ α j)) =
                MvPolynomial.C (MvPolynomial.C (T.A i j)) * MvPolynomial.X j +
                  MvPolynomial.C (MvPolynomial.C (T.A i j) * svGenPoly k₁ α j) := by
            intro j
            rw [mul_add, map_mul]
          simp_rw [h1, Finset.sum_add_distrib]
          simp only [L_poly, z, map_add, map_sum]
          ring
      exact DFunLike.congr_fun heq f
    rw [hshift_eq]
    let P_R1 : MvPolynomial (Fin n) R₁ := MvPolynomial.aeval L_poly FzR1
    let K := FractionRing R₁
    let ιR : R₁ →+* K := algebraMap R₁ K
    let ιF : F →+* K := ιR.comp MvPolynomial.C
    have hconc := corollary4_3_affine_sv_w_cone_concentration hchar hw hf_class hf T α
    obtain ⟨a₀, ha₀_coeff, _, _, ha₀_deg⟩ := hconc
    let FzK : MvPolynomial (Fin n) K := shiftMap ιF (fun i => ιR (z i)) f
    have hmap_Fz : MvPolynomial.map ιR FzR1 = FzK := by
      unfold FzR1 FzK
      rw [map_shiftMap]
    have ha₀_R1 : FzR1.coeff a₀ ≠ 0 := by
      intro h0
      have hc : FzK.coeff a₀ = 0 := by
        rw [← hmap_Fz, MvPolynomial.coeff_map, h0, map_zero]
      exact ha₀_coeff hc
    have hsupp_R1 : FzR1.support.Nonempty := by
      refine ⟨a₀, MvPolynomial.mem_support_iff.mpr ha₀_R1⟩
    obtain ⟨a_min, ha_min_mem, ha_min_le⟩ :=
      Finset.exists_min_image FzR1.support monoDeg hsupp_R1
    let r₀ : Nat := monoDeg a_min
    have hr₀_le : r₀ ≤ min (w - 1) (d * Nat.log 2 w) :=
      (ha_min_le a₀ (MvPolynomial.mem_support_iff.mpr ha₀_R1)).trans ha₀_deg
    let Q₀ : MvPolynomial (Fin n) R₁ := FzR1.homogeneousComponent r₀
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin n) R₁ => p.coeff a_min) h0
      rw [MvPolynomial.coeff_homogeneousComponent] at hc
      have hdeg_eq : Finsupp.degree a_min = r₀ := by
        rw [finsupp_degree_eq_monoDeg]
      rw [hdeg_eq] at hc
      simp only [↓reduceIte] at hc
      have hz0 : (0 : MvPolynomial (Fin n) R₁).coeff a_min = 0 := rfl
      rw [hz0] at hc
      exact MvPolynomial.mem_support_iff.mp ha_min_mem hc
    let L_K : Fin n → MvPolynomial (Fin n) K := fun i =>
      ∑ j : Fin n, MvPolynomial.C (ιF (T.A i j)) * MvPolynomial.X j
    have hL_alg : IsAlgIndependent L_K :=
      lemma2_13_linearForms_algIndep_map ιF T.A T.det_ne_zero
    let Q₀K : MvPolynomial (Fin n) K := MvPolynomial.map ιR Q₀
    have hQ₀K_ne : Q₀K ≠ 0 := by
      intro h0
      apply hQ₀_ne
      apply MvPolynomial.ext
      intro e
      have hc := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff e) h0
      rw [MvPolynomial.coeff_map] at hc
      have hz0 : (0 : MvPolynomial (Fin n) K).coeff e = 0 := rfl
      rw [hz0] at hc
      exact (IsFractionRing.injective R₁ K) (hc.trans (map_zero ιR).symm)
    have hLK_Q₀_ne : MvPolynomial.aeval L_K Q₀K ≠ 0 := hL_alg.eval_ne_zero hQ₀K_ne
    have hmap_L_Q :
        MvPolynomial.map ιR (MvPolynomial.aeval L_poly Q₀) = MvPolynomial.aeval L_K Q₀K := by
      have heq :
          (MvPolynomial.map ιR).comp (MvPolynomial.aeval L_poly).toRingHom =
          (MvPolynomial.aeval L_K).toRingHom.comp (MvPolynomial.map ιR) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, map_sum, map_mul,
            MvPolynomial.map_C, MvPolynomial.map_X, L_poly, L_K]
          rfl
      exact DFunLike.congr_fun heq Q₀
    have hL_Q₀_ne : MvPolynomial.aeval L_poly Q₀ ≠ 0 := by
      intro h0
      apply hLK_Q₀_ne
      rw [← hmap_L_Q, h0, map_zero]
    have hLQ₀_supp : (MvPolynomial.aeval L_poly Q₀).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hL_Q₀_ne
    obtain ⟨e_hit, he_hit_mem⟩ := hLQ₀_supp
    have he_hit_deg : monoDeg e_hit = r₀ := by
      have hQ₀_hom : Q₀.IsHomogeneous r₀ := MvPolynomial.homogeneousComponent_isHomogeneous r₀ FzR1
      have hL_hom : ∀ i : Fin n, (L_poly i).IsHomogeneous 1 := fun i =>
        MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ =>
          (MvPolynomial.isHomogeneous_X R₁ j).C_mul (MvPolynomial.C (T.A i j))
      have hLQ_hom : (MvPolynomial.aeval L_poly Q₀).IsHomogeneous r₀ := by
        rw [MvPolynomial.as_sum Q₀, map_sum]
        refine MvPolynomial.IsHomogeneous.sum Q₀.support _ r₀ fun e he => ?_
        have he_d : monoDeg e = r₀ := by
          have hm := hQ₀_hom (MvPolynomial.mem_support_iff.mp he)
          rw [finsupp_weight_one_eq_monoDeg] at hm
          exact hm
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        have hprod_hom : (∏ i ∈ e.support, (L_poly i) ^ (e i)).IsHomogeneous (∑ i ∈ e.support, e i) := by
          induction e.support using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) R₁
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha]
              have hp : ((L_poly a) ^ (e a)).IsHomogeneous (e a) := by
                simpa using (hL_hom a).pow (e a)
              exact hp.mul ih
        have hsum_eq : (∑ i ∈ e.support, e i) = r₀ := by
          rw [← he_d]; unfold monoDeg
          exact Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi
        rw [hsum_eq] at hprod_hom
        exact hprod_hom.C_mul (Q₀.coeff e)
      have hm := hLQ_hom (MvPolynomial.mem_support_iff.mp he_hit_mem)
      rw [finsupp_weight_one_eq_monoDeg] at hm
      exact hm
    have hcoeff_Pr1 : P_R1.coeff e_hit = (MvPolynomial.aeval L_poly Q₀).coeff e_hit := by
      have hFz_decomp : FzR1 = ∑ d' ∈ FzR1.support.image monoDeg, FzR1.homogeneousComponent d' := by
        have h1 := MvPolynomial.sum_homogeneousComponent FzR1
        symm
        calc (∑ d' ∈ FzR1.support.image monoDeg, FzR1.homogeneousComponent d')
            = ∑ d' ∈ Finset.range (FzR1.totalDegree + 1), FzR1.homogeneousComponent d' := by
                refine Finset.sum_subset ?_ ?_
                · intro d' hd'
                  rcases Finset.mem_image.mp hd' with ⟨e, he, rfl⟩
                  exact Finset.mem_range.mpr
                    (Nat.lt_succ_of_le (monoDeg_le_totalDegree_of_mem_support he))
                · intro d' _ hnot
                  apply MvPolynomial.ext
                  intro e
                  rw [MvPolynomial.coeff_homogeneousComponent]
                  split_ifs with hdeg
                  · by_contra hne
                    have hmem : e ∈ FzR1.support := MvPolynomial.mem_support_iff.mpr hne
                    have hde : monoDeg e = d' := by
                      rw [finsupp_degree_eq_monoDeg] at hdeg
                      exact hdeg
                    exact hnot (Finset.mem_image.mpr ⟨e, hmem, hde⟩)
                  · rfl
          _ = FzR1 := h1
      have hhom_same : ∀ d' ∈ FzR1.support.image monoDeg,
          (MvPolynomial.aeval L_poly (FzR1.homogeneousComponent d')).IsHomogeneous d' := by
        intro d' _
        have hH := MvPolynomial.homogeneousComponent_isHomogeneous d' FzR1
        have hL_hom : ∀ i : Fin n, (L_poly i).IsHomogeneous 1 := fun i =>
          MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ =>
            (MvPolynomial.isHomogeneous_X R₁ j).C_mul (MvPolynomial.C (T.A i j))
        rw [MvPolynomial.as_sum (FzR1.homogeneousComponent d'), map_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ d' fun e he => ?_
        have he_d : monoDeg e = d' := by
          have hm := hH (MvPolynomial.mem_support_iff.mp he)
          rw [finsupp_weight_one_eq_monoDeg] at hm
          exact hm
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        have hprod_hom : (∏ i ∈ e.support, (L_poly i) ^ (e i)).IsHomogeneous (∑ i ∈ e.support, e i) := by
          induction e.support using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) R₁
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha]
              have hp : ((L_poly a) ^ (e a)).IsHomogeneous (e a) := by
                simpa using (hL_hom a).pow (e a)
              exact hp.mul ih
        have hsum_eq : (∑ i ∈ e.support, e i) = d' := by
          rw [← he_d]; unfold monoDeg
          exact Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi
        rw [hsum_eq] at hprod_hom
        exact hprod_hom.C_mul _
      change (MvPolynomial.aeval L_poly FzR1).coeff e_hit = (MvPolynomial.aeval L_poly Q₀).coeff e_hit
      conv_lhs => rw [hFz_decomp, map_sum, MvPolynomial.coeff_sum]
      have hr₀_mem : r₀ ∈ FzR1.support.image monoDeg :=
        Finset.mem_image.mpr ⟨a_min, ha_min_mem, rfl⟩
      rw [Finset.sum_eq_single r₀]
      · intro d' hd' hne
        by_contra hnz
        have hm := (hhom_same d' hd') hnz
        rw [finsupp_weight_one_eq_monoDeg] at hm
        exact hne (hm.symm.trans he_hit_deg)
      · intro h; exact absurd hr₀_mem h
    have he_hit_nz : P_R1.coeff e_hit ≠ 0 := by
      rw [hcoeff_Pr1]
      exact MvPolynomial.mem_support_iff.mp he_hit_mem
    have he_sup_le : e_hit.support.card ≤ k₂ := by
      have h1 : e_hit.support.card ≤ monoDeg e_hit := by
        unfold monoDeg
        calc e_hit.support.card
            = ∑ _i ∈ e_hit.support, 1 := by simp
          _ ≤ ∑ i ∈ e_hit.support, e_hit i := Finset.sum_le_sum fun i hi =>
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          _ ≤ ∑ i : Fin n, e_hit i :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : e_hit.support.card ≤ n :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      exact le_min h2 (h1.trans (he_hit_deg ▸ hr₀_le))
    exact lemma2_12_sv_nonzero_over_ring k₁ k₂ α he_sup_le he_hit_nz

/-- **Theorem 1.1 (`BG21`, Repaired Hitting Set for Affine Orbit of Any-Order ROABPs):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, given `α : Fin n ↪ F` and `S : Finset F`
satisfying `n * d * n < S.card`, the explicit Shpilka–Volkovich hitting set
`H = svHittingSet (bg21HittingSetParam n w d) α S` has cardinality at most `|S| ^ (2 * k)`
(with `k = bg21HittingSetParam n w d ≤ min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1`) and hits
every nonzero polynomial in `InAffineOrbit F (AnyOrderROABPClass F n w d)`. -/
theorem theorem1_1_anyOrderROABP_orbit_hitting_set {F : Type} [Field F] [DecidableEq F]
    {n w d : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (α : Fin n ↪ F) (S : Finset F) (hS : n * d * n < S.card) :
    let k := bg21HittingSetParam n w d
    let H := svHittingSet k α S
    H.card ≤ S.card ^ (2 * k) ∧
    k ≤ min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1 ∧
    ∀ h : MvPolynomial (Fin n) F,
      InAffineOrbit F (AnyOrderROABPClass F n w d) h → h ≠ 0 →
      ∃ a ∈ H, MvPolynomial.eval a h ≠ 0 := by
  intro k H
  refine ⟨card_svHittingSet_le k α S, (bg21HittingSetParam_le_tight_and_paper n w d).1, ?_⟩
  rintro h ⟨f, T, hf_class, rfl⟩ hnz
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hnz
    exact (applyAffineTransform_eq_zero_iff T f).mpr hf0
  have hSV := evalSV_ne_zero_anyOrderROABP_orbit hchar hf_class hf_ne T α
  have hdeg := totalDegree_applyAffineTransform_le T hf_class.1
  exact sv15_hsg_nonzero_of_evalSV_ne_zero k α hSV hdeg hS

/-- **`AlgCircuit` (`IsHittingSetFor`) Formulation of `Theorem 1.1`:** -/
theorem theorem1_1_hittingSet_algCircuit {F : Type} [Field F] [DecidableEq F]
    {n w d : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (α : Fin n ↪ F) (S : Finset F) (hS : n * d * n < S.card) :
    let k := bg21HittingSetParam n w d
    let H := svHittingSet k α S
    H.card ≤ S.card ^ (2 * k) ∧
    IsHittingSetFor F H (fun C => InAffineOrbit F (AnyOrderROABPClass F n w d) C.toMvPoly) := by
  intro k H
  have hthm := theorem1_1_anyOrderROABP_orbit_hitting_set (w := w) hchar α S hS
  refine ⟨hthm.1, ?_⟩
  intro C hC horb
  have hmv_ne : C.toMvPoly ≠ 0 := fun h0 => horb (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  obtain ⟨a, haH, ha_ne⟩ := hthm.2.2 C.toMvPoly hC hmv_ne
  refine ⟨a, haH, ?_⟩
  rw [← eval_toMvPoly_eq_eval]
  exact ha_ne

/-- **Existence Formulation of `Theorem 1.1` under `HasFieldSizeGt F (max (n - 1) (n * d * n))`:** -/
theorem theorem1_1_of_hasFieldSizeGt {F : Type} [Field F] [DecidableEq F]
    {n w d : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (hF : HasFieldSizeGt F (max (n - 1) (n * d * n))) :
    let m := max (n - 1) (n * d * n) + 1
    let k := bg21HittingSetParam n w d
    ∃ H : Finset (Fin n → F),
      H.card ≤ m ^ (2 * k) ∧
      k ≤ min (w - 1) (d * Nat.log 2 w) + Nat.log 2 w + 1 ∧
      IsHittingSetFor F H (fun C => InAffineOrbit F (AnyOrderROABPClass F n w d) C.toMvPoly) := by
  classical
  intro m k
  obtain ⟨α₀, hα₀⟩ := exists_injective_points hF
  have hn_le : n ≤ m := by simp [m]; omega
  let α : Fin n ↪ F :=
    ⟨fun i => α₀ ⟨i.val, lt_of_lt_of_le i.isLt hn_le⟩,
      fun i j h => Fin.ext (congrArg (Fin.val : Fin m → Nat) (hα₀ h))⟩
  let S : Finset F := Finset.univ.image α₀
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hα₀, Finset.card_univ, Fintype.card_fin]
  have hSgt : n * d * n < S.card := by
    rw [hScard]; simp [m]
  have hres := theorem1_1_hittingSet_algCircuit (w := w) hchar α S hSgt
  refine ⟨svHittingSet k α S, ?_, (bg21HittingSetParam_le_tight_and_paper n w d).1, hres.2⟩
  simpa [hScard] using hres.1

/-- **Corollary: Hitting Set for Affine Orbit of Commutative `ROABP`s (`CommROABPClass`):** -/
theorem theorem1_1_commROABP_orbit_hitting_set {F : Type} [Field F] [DecidableEq F]
    {n w d : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (α : Fin n ↪ F) (S : Finset F) (hS : n * d * n < S.card) :
    let k := bg21HittingSetParam n w d
    let H := svHittingSet k α S
    H.card ≤ S.card ^ (2 * k) ∧
    IsHittingSetFor F H (fun C => InAffineOrbit F (CommROABPClass F n w d) C.toMvPoly) := by
  intro k H
  have hthm := theorem1_1_hittingSet_algCircuit (w := w) hchar α S hS
  refine ⟨hthm.1, ?_⟩
  intro C ⟨f, T, hf, hC⟩ hnz
  exact hthm.2 C ⟨f, T, hf.toAnyOrder, hC⟩ hnz

/-- **Corollary: Hitting Set for Affine Orbit of Diagonal `ROABP`s (`DiagROABPClass`):** -/
theorem theorem1_1_diagROABP_orbit_hitting_set {F : Type} [Field F] [DecidableEq F]
    {n w d : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (α : Fin n ↪ F) (S : Finset F) (hS : n * d * n < S.card) :
    let k := bg21HittingSetParam n w d
    let H := svHittingSet k α S
    H.card ≤ S.card ^ (2 * k) ∧
    IsHittingSetFor F H (fun C => InAffineOrbit F (DiagROABPClass F n w d) C.toMvPoly) := by
  intro k H
  have hthm := theorem1_1_commROABP_orbit_hitting_set (w := w) hchar α S hS
  refine ⟨hthm.1, ?_⟩
  intro C ⟨f, T, hf, hC⟩ hnz
  exact hthm.2 C ⟨f, T, hf.asComm, hC⟩ hnz

/-- **Sharpness Witness for Characteristic Guard `(ringChar F = 0 ∨ d < ringChar F)`:**
Over `ZMod 2`, `X₀^2` has individual degree `d = 2 = ringChar (ZMod 2)` and width-`1` diagonal
`ROABP` representation (`DiagROABPClass (ZMod 2) 1 1 2`), yet shifting `X₀^2` by `1` gives
`X₀^2 + 1` whose `X₀^1` coefficient collapses to `0` (`transferEntry = 2 ≡ 0 mod 2`) because
`d < ringChar (ZMod 2)` fails. -/
theorem bg21_char_guard_sharpness_zmod2 :
    let G : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2
    ringChar (ZMod 2) = 2 ∧
    DiagROABPClass (ZMod 2) 1 1 2 G ∧
    (shiftMap (RingHom.id (ZMod 2)) (fun _ => (1 : ZMod 2)) G).coeff (Finsupp.single 0 1) = 0 ∧
    (shiftMap (RingHom.id ℚ) (fun _ => (1 : ℚ)) (MvPolynomial.X (0 : Fin 1) ^ 2)).coeff
      (Finsupp.single 0 1) = 2 := by
  let G : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2
  have hchar2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hdeg : HasIndivDegLe 2 G := by
    intro i; fin_cases i
    dsimp only [G]
    rw [sq]
    exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by simp)
  have hdiag : HasDiagROABPWidth (ZMod 2) G 1 := by
    let B : ROABP (ZMod 2) 1 1 :=
      { order := VarOrder.id 1
        init := ![1]
        layers := ![
          [0, 0, 1]]
        final := ![1] }
    refine ⟨B, fun _ _ _ i j h => absurd (Subsingleton.elim i j) h, ?_⟩
    simp [ROABP.toMvPoly, ROABP.evalHom, ROABP.evalLayerList, prodMatList, evalMatPoly, B,
      VarOrder.id, dotProduct, Matrix.vecMul, G]
    ring
  have hcoeff2 :
      (shiftMap (RingHom.id (ZMod 2)) (fun _ => (1 : ZMod 2)) G).coeff (Finsupp.single 0 1) = 0 := by
    have hG : G = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ZMod 2) := by
      simp [G, MvPolynomial.X_pow_eq_monomial]
    rw [hG, coeff_shiftMap_monomial_one]
    have hte : transferEntry (Finsupp.single (0 : Fin 1) 1) (Finsupp.single 0 2) = 2 := by
      simp [transferEntry]
    rw [hte]
    simp
    decide
  have hcoeffQ :
      (shiftMap (RingHom.id ℚ) (fun _ => (1 : ℚ)) (MvPolynomial.X (0 : Fin 1) ^ 2)).coeff
        (Finsupp.single 0 1) = 2 := by
    have hG : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
      simp [MvPolynomial.X_pow_eq_monomial]
    rw [hG, coeff_shiftMap_monomial_one]
    have hte : transferEntry (Finsupp.single (0 : Fin 1) 1) (Finsupp.single 0 2) = 2 := by
      simp [transferEntry]
    rw [hte]
    simp
  exact ⟨hchar2, ⟨hdeg, hdiag⟩, hcoeff2, hcoeffQ⟩

end OrbitHittingSetTheorem

end PNP.BG21AnyOrderROABPOrbitTheorem
