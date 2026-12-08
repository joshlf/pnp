/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache-2.0 license.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import PNP.CaiChenLiCharNe2HessianCore
import PNP.CaiChenLiCharNe2DetLowerBoundTheorem
import PNP.LandsbergRessayreEquivDetCore

/-!
# Alper–Bogart–Velasco (2017): Singular-Locus Determinantal Complexity Bounds
This module formalizes the singular-locus and hyperbolic-quadric lower-bound framework of:
* J. Alper, T. Bogart, and M. Velasco, *"A Lower Bound for the Determinantal Complexity of a
  Hypersurface"*, Foundations of Computational Mathematics **17**(4):899–936, 2017
  (`doi:10.1007/s10208-015-9300-x`).
## Prior-Art Positioning
Prior formalizations of determinantal complexity (`complexitylib`
`DeterminantalComplexity`/`BorderDeterminantal`, `openai/math` `OAI/Algebra/Determinantal/Main`,
`LeanPool` `PermanentFormulaLowerBound`, and `lluiseriksson`/`Troto2`/`grwtsk/math`) establish
definitions and characteristic-0 Mignon–Ressayre bounds or `dc(perm_3)` via specialized
characteristic-0 pipelines. This module provides characteristic-free hyperbolic-quadric isotropic
bounds (valid even in characteristic `2`), the general pullback-containment lemma
`im(L) ∩ Sing(det_m) ⊆ Sing(f)`, regular and pullback-parameterized forms of Theorem 1.2 and
Corollary 1.6, and **100% unconditional**, self-contained proofs of:
1. **Corollary 1.4 (`abv_cor1_4_perm3_exact`):** `dc_F(perm_3) = 7` over every field `F` with
   `(2 : F) ≠ 0`, handling every possible constant-part rank without importing algebraic-geometry
   dimension theory.
2. **Remark 1.5 (`abv_remark1_5_sing_perm_codim_le_two_mul`):** the linear subspace of matrices
   with two zero columns lies in `Sing(perm_n)` and has codimension `2 * n`, proving that the
   singular-locus method is intrinsically capped at `2 * n + 1`.
3. **Theorem 1.8 (`abv_thm1_8_cubic_surface`):** `dc_F(x * y^2 + y * t^2 + z^3) = 5` over every
   field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (including `[CharZero F]`), covering all
   constant-part ranks `r ∈ {0, 1, 2, 3}`, proving Brundu–Logar's `dc > 3` bound directly, and
   closing the degenerate `α = γ = 0, β ≠ 0` subcase in rank `3` via an explicit `3 × 3`
   determinant degree-4 obstruction.
-/
set_option autoImplicit false

namespace PNP.ABV17HypersurfaceSingularLocusDetCore

open scoped BigOperators Matrix
open PNP.CaiChenLiCharNe2HessianCore
open PNP.CaiChenLiCharNe2DetLowerBoundTheorem
open PNP.LandsbergRessayreEquivDetCore
private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]
private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Characteristic-Free Hyperbolic Quadric Isotropic Bound -/

/-- The split hyperbolic quadratic form `Q_r(v) = ∑_{j : Fin r} v(j, 0) * v(j, 1)` on `F^{2r}`. -/
def hyperbolicQuad (F : Type*) [Field F] (r : ℕ) (v : Fin r × Fin 2 → F) : F := ∑ j : Fin r, v (j, 0) * v (j, 1)

/-- The polarized bilinear form
`B_r(v, w) = Q_r(v + w) - Q_r(v) - Q_r(w) = ∑_j (v(j, 0) w(j, 1) + v(j, 1) w(j, 0))`,
which is nondegenerate over every field `F`, including characteristic `2`. -/
def hyperbolicBilin (F : Type*) [Field F] (r : ℕ) (v w : Fin r × Fin 2 → F) : F :=
  ∑ j : Fin r, (v (j, 0) * w (j, 1) + v (j, 1) * w (j, 0))

/-- Polarization identity `Q_r(v + w) - Q_r(v) - Q_r(w) = B_r(v, w)` (characteristic-free). -/
theorem hyperbolicQuad_polarize {F : Type*} [Field F] (r : ℕ) (v w : Fin r × Fin 2 → F) :
    hyperbolicQuad F r (v + w) - hyperbolicQuad F r v - hyperbolicQuad F r w =
      hyperbolicBilin F r v w := by
  simp only [hyperbolicQuad, hyperbolicBilin, Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Coordinate-swapping involution `(v(j, 0), v(j, 1)) ↦ (v(j, 1), v(j, 0))` realizing `B_r` via
the standard dot product. -/
private def swapPairCoord {F : Type*} {r : ℕ} (v : Fin r × Fin 2 → F) : Fin r × Fin 2 → F :=
  fun p => if p.2 = 0 then v (p.1, 1) else v (p.1, 0)
private theorem swapPairCoord_invol {F : Type*} {r : ℕ} (v : Fin r × Fin 2 → F) :
    swapPairCoord (swapPairCoord v) = v := by
  ext ⟨j, c⟩
  fin_cases c <;> simp [swapPairCoord]
private theorem dotProduct_swapPairCoord {F : Type*} [Field F] {r : ℕ}
    (v w : Fin r × Fin 2 → F) :
    dotProduct (swapPairCoord v) w = hyperbolicBilin F r v w := by
  simp only [dotProduct, hyperbolicBilin, Fintype.sum_prod_type, Fin.sum_univ_two, swapPairCoord,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Characteristic-Free Hyperbolic Quadric Isotropic Bound (`hyperbolicQuad_isotropic_finrank_le`):**
Over every field `F` (including characteristic `2`), any linear subspace `W ⊆ F^{2r}` on which
`hyperbolicQuad F r` vanishes identically has `Module.finrank F W ≤ r`. -/
theorem hyperbolicQuad_isotropic_finrank_le {F : Type*} [Field F] {r : ℕ}
    (W : Submodule F (Fin r × Fin 2 → F))
    (hiso : ∀ v ∈ W, hyperbolicQuad F r v = 0) :
    Module.finrank F W ≤ r := by
  classical
  have hbilin : ∀ v ∈ W, ∀ w ∈ W, hyperbolicBilin F r v w = 0 := by
    intro v hv w hw; rw [← hyperbolicQuad_polarize, hiso (v + w) (W.add_mem hv hw), hiso v hv, hiso w hw]; ring
  let d := Module.finrank F W; let b : Module.Basis (Fin d) F W := Module.finBasis F W
  let M : (Fin r × Fin 2 → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun v i => hyperbolicBilin F r v (b i).val
      map_add' := fun v₁ v₂ => by
        ext i; simp only [hyperbolicBilin, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c v => by
        ext i; simp only [hyperbolicBilin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hW_le_ker : W ≤ LinearMap.ker M := by
    intro v hv; rw [LinearMap.mem_ker]; ext i; exact hbilin v hv (b i).val (b i).property
  have hM_surj : Function.Surjective M := by
    intro y; let f : W →ₗ[F] F := b.constr F y; obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let fext : (Fin r × Fin 2 → F) →ₗ[F] F := f.comp (W.projectionOnto W' hcompl)
    let u : Fin r × Fin 2 → F := fun p => fext (Pi.single p 1)
    refine ⟨swapPairCoord u, ?_⟩
    ext i; change hyperbolicBilin F r (swapPairCoord u) (b i).val = y i
    rw [← dotProduct_swapPairCoord, swapPairCoord_invol]
    have hdecomp : (b i).val = ∑ p : Fin r × Fin 2, (b i).val p • Pi.single p (1 : F) := by
      ext q; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Pi.single_eq_of_ne (Ne.symm hpq)]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hdot : dotProduct u (b i).val = fext (b i).val := by
      conv_rhs => rw [hdecomp]
      rw [map_sum]; simp only [dotProduct, map_smul, smul_eq_mul, u]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hdot]
    have hproj : (W.projectionOnto W' hcompl) (b i).val = b i := Submodule.projectionOnto_apply_left hcompl (b i)
    simp only [fext, LinearMap.comp_apply, hproj, f, Module.Basis.constr_basis]
  have hrange : LinearMap.range M = ⊤ := LinearMap.range_eq_top.mpr hM_surj
  have hdim_range : Module.finrank F (LinearMap.range M) = d := by rw [hrange, finrank_top, Module.finrank_fin_fun]
  have hdim_ker : d ≤ Module.finrank F (LinearMap.ker M) := Submodule.finrank_mono hW_le_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker M
  have hdim_dom : Module.finrank F (Fin r × Fin 2 → F) = 2 * r := by
    rw [Module.finrank_pi_fintype]; simp [Fintype.card_prod, mul_comm]
  rw [hdim_range, hdim_dom] at hrn; omega

/-! ## Section 2: Singular Locus, Pullback Containment (Prop. 2.1), & ABV Theorem 1.2 / Cor. 1.6 -/

/-- The affine singular locus `Sing(f) = { x | f(x) = 0 ∧ ∀ i, (∂f/∂x_i)(x) = 0 }` of a
multivariate polynomial `f ∈ F[σ]`. -/
def SingLocus (F : Type*) [Field F] {σ : Type*} (f : MvPolynomial σ F) : Set (σ → F) :=
  { x | MvPolynomial.eval x f = 0 ∧ ∀ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0 }

/-- Product rule for partial derivatives `MvPolynomial.pderiv`. -/
private theorem pderiv_prod {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]
    (i : σ) (s : Finset ι) (g : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv i (∏ k ∈ s, g k) =
      ∑ k ∈ s, (∏ l ∈ s.erase k, g l) * MvPolynomial.pderiv i (g k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    have he : (insert a s).erase k = insert a (s.erase k) := by
      ext x; by_cases hxa : x = a <;> simp [Finset.mem_erase, Finset.mem_insert, hxa, hka.symm]
    have hna : a ∉ s.erase k := fun h => ha (Finset.mem_of_mem_erase h); rw [he, Finset.prod_insert hna, mul_assoc]

/-- Every first partial derivative of `detPoly R m` at `(i, j)` evaluated at `A` equals
`det(A.updateRow i (Pi.single j 1))` (the `(i, j)`-cofactor of `A`). -/
theorem eval_pderiv_detPoly_eq_det_updateRow {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    MvPolynomial.eval (Function.uncurry A) (MvPolynomial.pderiv (i, j) (detPoly R m)) =
      (A.updateRow i (Pi.single j 1)).det := by
  classical
  simp only [detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, map_sum, Units.smul_def, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => congrArg ((Equiv.Perm.sign σ : ℤ) • ·) ?_
  rw [pderiv_prod, map_sum]
  by_cases hσ : σ j = i
  · rw [Finset.sum_eq_single j]
    · simp only [map_prod, MvPolynomial.pderiv_X, MvPolynomial.eval_X, hσ, Pi.single_eq_same, mul_one]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hσ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hσk : σ k ≠ i := fun h => hkj (σ.injective (h.trans hσ.symm)); rw [Matrix.updateRow_ne hσk]; rfl
    · intro k _ hkj; have hne : (σ k, k) ≠ (i, j) := fun h => hkj (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · have hL : (∑ k : Fin m, MvPolynomial.eval (Function.uncurry A)
        ((∏ l ∈ Finset.univ.erase k, MvPolynomial.X (σ l, l)) *
          MvPolynomial.pderiv (i, j) (MvPolynomial.X (σ k, k)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (σ k, k) ≠ (i, j) := by
        intro h; have h1 : σ k = i := congrArg Prod.fst h; have h2 : k = j := congrArg Prod.snd h; exact hσ (h2 ▸ h1)
      simp [MvPolynomial.pderiv_X, hne]
    have hR : ∏ k : Fin m, (A.updateRow i (Pi.single j 1)) (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm i ≠ j := fun h => hσ (h ▸ Equiv.apply_symm_apply σ i); simp [Pi.single_eq_of_ne hne]
    rw [hL, hR]

/-- A matrix `A : Matrix (Fin m) (Fin m) F` with `A.rank < m` has determinant `0`. -/
private theorem det_eq_zero_of_rank_lt {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (hr : A.rank < m) : A.det = 0 := by
  by_contra hne
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hne
  have hsurj : Function.Surjective A.mulVecLin := fun v =>
    ⟨A⁻¹ *ᵥ v, by
      change A *ᵥ (A⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]⟩
  have hrank : A.rank = m := by
    change Module.finrank F (LinearMap.range A.mulVecLin) = m
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  omega

/-- Updating a single row increases matrix rank by at most `1`. -/
private theorem rank_updateRow_le_add_one {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (i : Fin m) (v : Fin m → F) :
    (A.updateRow i v).rank ≤ A.rank + 1 := by
  have hadd : A.updateRow i v = A + Matrix.vecMulVec (Pi.single i (1 : F)) (fun c => v c - A i c) := by
    ext r c
    by_cases h : r = i
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, h]
  rw [hadd]; exact le_trans (rank_add_le A _) (Nat.add_le_add_left (rank_vecMulVec_le_one _ _) _)

/-- Evaluating a partial derivative of `f` at `x` via the affine determinantal chain rule. -/
private theorem eval_pderiv_of_affineDetRep {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m) (x : σ → F) (a : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv a f) =
      ∑ p : Fin m × Fin m, ((rep.evalAt x).updateRow p.1 (Pi.single p.2 1)).det * rep.linPart p a := by
  classical
  have hch := congrArg (MvPolynomial.eval x)
    (pderiv_aeval_affine (R := F) (c := Function.uncurry rep.constPart) (L := rep.linPart) (detPoly F m) a)
  have haev : MvPolynomial.aeval (fun p : Fin m × Fin m =>
      MvPolynomial.C (Function.uncurry rep.constPart p) +
        ∑ s : σ, MvPolynomial.C (rep.linPart p s) * MvPolynomial.X s) (detPoly F m) = f :=
    rep.aeval_detPoly_eq
  rw [haev] at hch; rw [hch, map_sum]
  have hev : ∀ q : MvPolynomial (Fin m × Fin m) F,
      MvPolynomial.eval x (MvPolynomial.aeval (fun p : Fin m × Fin m =>
        MvPolynomial.C (Function.uncurry rep.constPart p) +
          ∑ s : σ, MvPolynomial.C (rep.linPart p s) * MvPolynomial.X s) q) =
      MvPolynomial.eval (Function.uncurry (rep.evalAt x)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p k ih =>
      rcases k with ⟨r, c⟩
      simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_add, map_sum, MvPolynomial.eval_C]; rfl
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  rw [map_mul, MvPolynomial.eval_C, hev, eval_pderiv_detPoly_eq_det_updateRow, mul_comm]

/-- **ABV Proposition 2.1 (Pullback Containment, unconditional):**
If `rep : AffineDetRep F f m` evaluates to a matrix of rank at most `m - 2` at `x` (i.e.,
`rep.evalAt x ∈ Sing(det_m)`), then `x ∈ SingLocus F f`. -/
theorem abv_prop2_1_pullback_subset_singLocus {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m) {x : σ → F}
    (hr : (rep.evalAt x).rank + 2 ≤ m) :
    x ∈ SingLocus F f := by
  refine ⟨by rw [← rep.det_evalAt x]; exact det_eq_zero_of_rank_lt _ (by omega), fun a => ?_⟩
  rw [eval_pderiv_of_affineDetRep rep x a]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
  have hr' : ((rep.evalAt x).updateRow i (Pi.single j 1)).rank < m :=
    lt_of_le_of_lt (rank_updateRow_le_add_one _ _ _) (by omega)
  rw [det_eq_zero_of_rank_lt _ hr', zero_mul]

/-- A homogeneous polynomial of positive degree vanishes at `0`. -/
private theorem eval_zero_of_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    {f : MvPolynomial σ R} {d : ℕ} (hhom : f.IsHomogeneous d) (hd : 1 ≤ d) :
    MvPolynomial.eval 0 f = 0 := by
  have hcz : MvPolynomial.eval (0 : σ → R) f = f.coeff 0 := by rw [MvPolynomial.eval_zero]; rfl
  rw [hcz]
  by_contra hne
  have h0 := hhom hne; simp at h0; omega

/-- The homogeneous linear polynomial entry `∑ s, C(rep.linPart (i, j) s) * X s` of `rep`. -/
noncomputable def _root_.PNP.CaiChenLiCharNe2HessianCore.AffineDetRep.linPoly
    {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (i j : Fin m) :
    MvPolynomial σ R :=
  ∑ s : σ, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s

/-- The homogeneous linear form `x ↦ ∑ s, rep.linPart (i, j) s * x s` of entry `(i, j)`. -/
def _root_.PNP.CaiChenLiCharNe2HessianCore.AffineDetRep.linForm
    {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (i j : Fin m) :
    (σ → R) →ₗ[R] R where
  toFun x := ∑ s : σ, rep.linPart (i, j) s * x s
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- Evaluating `rep.linPoly i j` at `x` equals `rep.linForm i j x`. -/
theorem _root_.PNP.CaiChenLiCharNe2HessianCore.AffineDetRep.eval_linPoly
    {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (i j : Fin m) (x : σ → R) :
    MvPolynomial.eval x (rep.linPoly i j) = rep.linForm i j x := by
  simp [AffineDetRep.linPoly, AffineDetRep.linForm]

/-- Transpose of an `AffineDetRep`: preserves `f`, transposes `constPart` and `linPart`. -/
def _root_.PNP.CaiChenLiCharNe2HessianCore.AffineDetRep.transpose
    {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) : AffineDetRep R f m where
  constPart := rep.constPartᵀ
  linPart := fun p => rep.linPart (p.2, p.1)
  det_eq := by
    have hT : (Matrix.of fun i j =>
        MvPolynomial.C (rep.constPartᵀ i j) +
          ∑ s : σ, MvPolynomial.C (rep.linPart (j, i) s) * MvPolynomial.X s) =
      (Matrix.of fun i j =>
        MvPolynomial.C (rep.constPart i j) +
          ∑ s : σ, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s)ᵀ := by
      ext i j; simp
    rw [hT, Matrix.det_transpose, rep.det_eq]

/-- Normalization of `AffineDetRep`: whenever `eval 0 f = 0`, we can left/right multiply by
invertible constant matrices (with `det(C) * det(D) = 1`) so that `constPart = diagZeroPrefix F m r`
where `r = rep.constPart.rank < m`. -/
theorem normalize_affineDetRep_constPart {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m)
    (hf0 : MvPolynomial.eval 0 f = 0) :
    ∃ rep' : AffineDetRep F f m, rep'.constPart = diagZeroPrefix F m rep.constPart.rank ∧ rep.constPart.rank < m := by
  have hdet0 : rep.constPart.det = 0 := by
    have h0 := rep.det_evalAt 0; have hev0 : rep.evalAt 0 = rep.constPart := by ext i j; simp [AffineDetRep.evalAt]
    rw [hev0, hf0] at h0; exact h0
  have hr_lt : rep.constPart.rank < m := by
    by_contra hge
    have hle : rep.constPart.rank ≤ m := by
      calc rep.constPart.rank = Module.finrank F (LinearMap.range rep.constPart.mulVecLin) := rfl
        _ ≤ Module.finrank F (Fin m → F) := Submodule.finrank_le _
        _ = m := Module.finrank_fin_fun F
    have hEq : rep.constPart.rank = m := by omega
    have htop : LinearMap.range rep.constPart.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hEq)
    have hsurj : Function.Surjective rep.constPart.mulVecLin := LinearMap.range_eq_top.mp htop
    choose nCol hnCol using fun j : Fin m => hsurj (Pi.single j (1 : F))
    let N : Matrix (Fin m) (Fin m) F := (Matrix.of nCol)ᵀ
    have hMN : rep.constPart * N = 1 := by
      ext i j; have hc := congrFun (hnCol j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        using hc
    have h1 : rep.constPart.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hdet0, zero_mul] at h1; exact zero_ne_one h1
  have hm_pos : 0 < m := by omega
  obtain ⟨C, D, hC, hD, hCD⟩ := exists_invertible_mul_eq_diagZeroPrefix rep.constPart; let i0 : Fin m := ⟨0, hm_pos⟩
  let S : Matrix (Fin m) (Fin m) F := Matrix.diagonal fun i => if i = i0 then (C.det * D.det)⁻¹ else 1
  have hS_det : S.det = (C.det * D.det)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hCD_ne : C.det * D.det ≠ 0 := mul_ne_zero hC.ne_zero hD.ne_zero
  have hdet1 : (S * C).det * D.det = 1 := by rw [Matrix.det_mul, hS_det, mul_assoc, inv_mul_cancel₀ hCD_ne]
  have hS_fix : S * diagZeroPrefix F m rep.constPart.rank =
      diagZeroPrefix F m rep.constPart.rank := by
    ext i j; simp only [S, Matrix.diagonal_mul, diagZeroPrefix, Matrix.of_apply]
    by_cases hi : i = i0
    · have hnot : ¬ (i = j ∧ m - rep.constPart.rank ≤ i.val) := fun h => by
        rw [hi] at h; dsimp [i0] at h; omega
      rw [ite_neg hnot, mul_zero]
    · simp [hi]
  refine ⟨rep.mulLeftRight (S * C) D hdet1, ?_, hr_lt⟩
  change (S * C) * rep.constPart * D = diagZeroPrefix F m rep.constPart.rank
  rw [Matrix.mul_assoc S C rep.constPart, Matrix.mul_assoc S (C * rep.constPart) D, hCD, hS_fix]

-- Homogenizing scalar-variable lift `f(X) ↦ f(T · X) ∈ (MvPolynomial σ R)[T]`.
private noncomputable def homogLift {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) : Polynomial (MvPolynomial σ R) :=
  MvPolynomial.aeval (fun s : σ => Polynomial.C (MvPolynomial.X s) * Polynomial.X) f
private theorem homogLift_of_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    {f : MvPolynomial σ R} {d : ℕ} (hhom : f.IsHomogeneous d) :
    homogLift f = Polynomial.C f * Polynomial.X ^ d := by
  classical
  have halg : ∀ r : R,
      algebraMap R (Polynomial (MvPolynomial σ R)) r = Polynomial.C (MvPolynomial.C r) := fun r => by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Polynomial (MvPolynomial σ R)),
      MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  have hmon : ∀ (a : σ →₀ ℕ) (c : R),
      homogLift (MvPolynomial.monomial a c) =
        Polynomial.C (MvPolynomial.monomial a c) * Polynomial.X ^ (a.sum fun _ k => k) := by
    intro a c; rw [homogLift, MvPolynomial.aeval_monomial, halg]
    have hprod : (a.prod fun s k => (Polynomial.C (MvPolynomial.X s) * Polynomial.X) ^ k) =
        Polynomial.C (a.prod fun s k => (MvPolynomial.X s : MvPolynomial σ R) ^ k) *
          Polynomial.X ^ (a.sum fun _ k => k) := by
      simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow,
        Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
  have hsum : f = ∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) := MvPolynomial.as_sum f
  conv_lhs => rw [hsum]
  rw [homogLift, map_sum]
  have hterm : ∀ a ∈ f.support,
      MvPolynomial.aeval (fun s : σ => Polynomial.C (MvPolynomial.X s) * Polynomial.X)
        (MvPolynomial.monomial a (f.coeff a)) =
      Polynomial.C (MvPolynomial.monomial a (f.coeff a)) * Polynomial.X ^ d := by
    intro a ha
    have hdeg : (a.sum fun _ k => k) = d := by
      have hh := hhom (MvPolynomial.mem_support_iff.mp ha); simpa [Finsupp.weight_apply, Finsupp.sum] using hh
    have hm := hmon a (f.coeff a); rw [homogLift, hdeg] at hm; exact hm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← hsum]

/-- Ring homomorphisms commute with `Matrix.det` and `Matrix.map`. -/
private theorem ringHom_map_det {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* B) (M : Matrix n n A) :
    f M.det = (M.map f).det :=
  (RingHom.map_det f M).trans (congrArg Matrix.det (Matrix.ext fun _ _ => rfl))

/-- Polymorphic multiplication rearrangement helpers to avoid `ring` on `MvPolynomial`. -/
private theorem mul4_rearr {R : Type*} [CommRing R] (a b c d : R) :
    a * b * c * d = a * (b * d) * c := by ring
private theorem mul3_rearr {R : Type*} [CommRing R] (a b c : R) :
    a * b * c = a * c * b := by ring

/-- Algebra homomorphisms commute with `Matrix.det` and `Matrix.map`. -/
private theorem algHom_map_det {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {n : Type*} [DecidableEq n] [Fintype n]
    (f : A →ₐ[R] B) (M : Matrix n n A) : f M.det = (M.map f).det := by
  have h := RingHom.map_det f.toRingHom M; exact h.trans (congrArg Matrix.det (Matrix.ext fun i j => rfl))

/-- `homogLift f` equals the determinant of `C(constPart) + C(linPoly) * T` in
`Polynomial (MvPolynomial σ R)`. -/
private theorem homogLift_affineDetRep {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) :
    homogLift f =
      (Matrix.of fun i j : Fin m =>
        Polynomial.C (MvPolynomial.C (rep.constPart i j)) +
          Polynomial.C (rep.linPoly i j) * Polynomial.X).det := by
  have halg : ∀ r : R,
      algebraMap R (Polynomial (MvPolynomial σ R)) r = Polynomial.C (MvPolynomial.C r) := fun r => by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Polynomial (MvPolynomial σ R)),
      MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  let ψ : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
    MvPolynomial.aeval (fun s : σ => Polynomial.C (MvPolynomial.X s) * Polynomial.X)
  have h1 : homogLift f = ψ (Matrix.of fun i j : Fin m =>
      MvPolynomial.C (rep.constPart i j) + rep.linPoly i j).det :=
    congrArg homogLift rep.det_eq.symm
  rw [h1, algHom_map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply, Matrix.of_apply, ψ, AffineDetRep.linPoly,
    map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, halg, Finset.sum_mul]
  exact congrArg (Polynomial.C (MvPolynomial.C (rep.constPart i j)) + ·)
    (Finset.sum_congr rfl fun s _ =>
      (mul_assoc (Polynomial.C (MvPolynomial.C (rep.linPart (i, j) s)))
        (Polynomial.C (MvPolynomial.X s)) Polynomial.X).symm)

/-- Polynomial `T`-expansion helper: if `S` is a finset of indices where `a i = 0`, then
`T ^ S.card` divides `∏ i, (C (a i) + C (b i) * T)`, so its coefficient at any `k < S.card` is `0`. -/
private theorem coeff_prod_linear_eq_zero_of_lt_zeros {A : Type*} [CommRing A] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b : ι → A) (S : Finset ι) (hS : ∀ i ∈ S, a i = 0)
    {k : ℕ} (hk : k < S.card) :
    (∏ i : ι, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff k = 0 := by
  have hsplit : (∏ i : ι, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
      Polynomial.X ^ S.card *
        ((∏ i ∈ S, Polynomial.C (b i)) *
          ∏ i ∈ Finset.univ \ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have hSprod : (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
        (∏ i ∈ S, Polynomial.C (b i)) * Polynomial.X ^ S.card := by
      have hterm : ∀ i ∈ S, Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X =
          Polynomial.C (b i) * Polynomial.X := fun i hi => by simp [hS i hi]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hSprod]; ring
  rw [hsplit, Polynomial.coeff_X_pow_mul']; exact ite_neg (by omega)

/-- **Corank Bound for Homogeneous Forms (`affineDetRep_corank_le_deg`):**
If `f` is nonzero and homogeneous of degree `d`, then any `AffineDetRep F f m` with
`constPart = diagZeroPrefix F m r` satisfies `m - r ≤ d`. -/
theorem affineDetRep_corank_le_deg {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m r d : ℕ} (hhom : f.IsHomogeneous d) (hf : f ≠ 0)
    (rep : AffineDetRep F f m) (hconst : rep.constPart = diagZeroPrefix F m r) :
    m - r ≤ d := by
  classical
  by_contra hgt
  have hlt : d < m - r := by omega
  have hlift := (homogLift_of_isHomogeneous hhom).symm.trans (homogLift_affineDetRep rep)
  have hcoeff := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff d) hlift
  rw [Polynomial.coeff_C_mul_X_pow, ite_pos rfl] at hcoeff
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hzero : ∀ σp : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σp • ∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (σp j) j)) +
          Polynomial.C (rep.linPoly (σp j) j) * Polynomial.X)).coeff d = 0 := by
    intro σp
    suffices h0 : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (σp j) j)) +
          Polynomial.C (rep.linPoly (σp j) j) * Polynomial.X)).coeff d = 0 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val < m - r
    have hScard : S.card = m - r := by
      have heq : S = (Finset.range (m - r)).attach.image
          (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin m)) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨k, hk, hEq⟩ => hEq ▸ hk⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro j hj
    have hjlt : j.val < m - r := (Finset.mem_filter.mp hj).2
    have h0 : diagZeroPrefix F m r (σp j) j = 0 := by
      simp only [diagZeroPrefix, Matrix.of_apply]
      exact ite_neg fun h => by rw [h.1] at h; omega
    rw [hconst, h0, map_zero]
  simp only [Matrix.of_apply] at hcoeff; rw [Finset.sum_eq_zero fun σp _ => hzero σp] at hcoeff; exact hf hcoeff

/-- **Corank-Equals-Degree Reduction (`affineDetRep_corank_eq_deg_hasDetRep`):**
If `f` is homogeneous of degree `d` and `rep : AffineDetRep F f m` has
`constPart = diagZeroPrefix F m r` with `m - r = d`, then the top-left `d × d` homogeneous linear
block of `rep` has determinant `f`, yielding a purely linear (`constPart = 0`) size-`d`
representation `AffineDetRep F f d`. -/
theorem affineDetRep_corank_eq_deg_hasDetRep {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m r d : ℕ} (hhom : f.IsHomogeneous d)
    (rep : AffineDetRep F f m) (hconst : rep.constPart = diagZeroPrefix F m r)
    (hcor : m - r = d) (hr : r ≤ m) :
    ∃ repd : AffineDetRep F f d, repd.constPart = 0 := by
  classical
  have hdm : d ≤ m := by omega
  let emb : Fin d → Fin m := fun i => ⟨i.val, by omega⟩
  refine ⟨{
    constPart := 0
    linPart := fun ⟨i, j⟩ => rep.linPart (emb i, emb j)
    det_eq := ?_ }, rfl⟩
  have hlift := (homogLift_of_isHomogeneous hhom).symm.trans (homogLift_affineDetRep rep)
  have hcoeff := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff d) hlift
  rw [Polynomial.coeff_C_mul_X_pow, ite_pos rfl, Matrix.det_apply, Polynomial.finsetSum_coeff]
    at hcoeff
  simp only [Matrix.of_apply] at hcoeff
  let embedPerm : Equiv.Perm (Fin d) → Equiv.Perm (Fin m) := fun τ =>
    { toFun := fun j => if hj : j.val < d then emb (τ ⟨j.val, hj⟩) else j
      invFun := fun j => if hj : j.val < d then emb (τ.symm ⟨j.val, hj⟩) else j
      left_inv := fun j => by
        by_cases hj : j.val < d
        · simp [hj, emb]
        · simp [hj]
      right_inv := fun j => by
        by_cases hj : j.val < d
        · simp [hj, emb]
        · simp [hj] }
  have hembed_inj : Function.Injective embedPerm := by
    intro τ₁ τ₂ hEq; ext i; have hi := congrArg Fin.val (Equiv.congr_fun hEq (emb i))
    simpa [embedPerm, emb, i.isLt] using hi
  have hembed_sign : ∀ τ : Equiv.Perm (Fin d),
      Equiv.Perm.sign (embedPerm τ) = Equiv.Perm.sign τ := by
    intro τ
    let hom : Equiv.Perm (Fin d) →* Equiv.Perm (Fin m) :=
      { toFun := embedPerm
        map_one' := Equiv.ext fun j => by by_cases hj : j.val < d <;> simp [embedPerm, emb]
        map_mul' := fun τ₁ τ₂ => Equiv.ext fun j => by
          by_cases hj : j.val < d
          · simp [embedPerm, emb, hj]
          · simp [embedPerm, hj] }
    change Equiv.Perm.sign (hom τ) = Equiv.Perm.sign τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul τ a b hab ih =>
      rw [map_mul, map_mul, map_mul, ih]
      have hsw : hom (Equiv.swap a b) = Equiv.swap (emb a) (emb b) := by
        ext j
        by_cases hj : j.val < d
        · simp only [hom, MonoidHom.coe_mk, OneHom.coe_mk, embedPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte]
          by_cases ha : (⟨j.val, hj⟩ : Fin d) = a
          · have hj' : j = emb a := Fin.ext (congrArg (Fin.val : Fin d → ℕ) ha)
            rw [ha, hj', Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hb : (⟨j.val, hj⟩ : Fin d) = b
            · have hj' : j = emb b := Fin.ext (congrArg (Fin.val : Fin d → ℕ) hb)
              rw [hb, hj', Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hja : j ≠ emb a := fun h => ha (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              have hjb : j ≠ emb b := fun h => hb (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hja hjb]
        · have hja : j ≠ emb a := fun h => hj (h ▸ a.isLt); have hjb : j ≠ emb b := fun h => hj (h ▸ b.isLt)
          simp [hom, embedPerm, hj, Equiv.swap_apply_of_ne_of_ne hja hjb]
      have hemb_ne : emb a ≠ emb b := fun h => hab (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      rw [hsw, Equiv.Perm.sign_swap hemb_ne, Equiv.Perm.sign_swap hab]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedPerm))] at hcoeff
  · rw [Finset.sum_image (fun _ _ _ _ h => hembed_inj h)] at hcoeff
    refine Eq.trans ?_ hcoeff.symm
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod_coeff : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (embedPerm τ j) j)) +
          Polynomial.C (rep.linPoly (embedPerm τ j) j) * Polynomial.X)).coeff d =
        ∏ i : Fin d, (MvPolynomial.C (0 : F) +
          ∑ s : σ, MvPolynomial.C (rep.linPart (emb (τ i), emb i) s) * MvPolynomial.X s) := by
      let S : Finset (Fin m) := Finset.univ.image emb; rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      have hS_prod : (∏ j ∈ S, (Polynomial.C (MvPolynomial.C (rep.constPart (embedPerm τ j) j)) +
            Polynomial.C (rep.linPoly (embedPerm τ j) j) * Polynomial.X)) =
          Polynomial.C (∏ i : Fin d, rep.linPoly (emb (τ i)) (emb i)) * Polynomial.X ^ d := by
        dsimp only [S]
        have hemb_inj : ∀ a ∈ (Finset.univ : Finset (Fin d)), ∀ b ∈ (Finset.univ : Finset (Fin d)),
            emb a = emb b → a = b := fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
        rw [Finset.prod_image hemb_inj]
        have hterm : ∀ i : Fin d,
            Polynomial.C (MvPolynomial.C (rep.constPart (embedPerm τ (emb i)) (emb i))) +
              Polynomial.C (rep.linPoly (embedPerm τ (emb i)) (emb i)) * Polynomial.X =
            Polynomial.C (rep.linPoly (emb (τ i)) (emb i)) * Polynomial.X := by
          intro i; have happ : embedPerm τ (emb i) = emb (τ i) := by simp [embedPerm, emb, i.isLt]
          have h0 : rep.constPart (emb (τ i)) (emb i) = 0 := by
            rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply]
            exact ite_neg fun h => by rw [h.1] at h; dsimp [emb] at h; omega
          rw [happ, h0, map_zero, map_zero, zero_add]
        simp_rw [hterm, Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hrest_c0 : (∏ j ∈ Finset.univ \ S, (Polynomial.C (MvPolynomial.C (rep.constPart (embedPerm τ j) j)) +
            Polynomial.C (rep.linPoly (embedPerm τ j) j) * Polynomial.X)).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_prod]
        refine Finset.prod_eq_one fun j hj => ?_
        have hj_not : ¬ j.val < d := fun hlt =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        have hfix : embedPerm τ j = j := by simp [embedPerm, hj_not]
        have h1 : rep.constPart j j = 1 := by
          rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply, true_and]; exact ite_pos (by omega)
        simp [hfix, h1]
      rw [hS_prod, mul_comm _ (Polynomial.C _ * Polynomial.X ^ d),
        mul_comm (Polynomial.C _) (Polynomial.X ^ d), mul_assoc, Polynomial.coeff_X_pow_mul',
        ite_pos le_rfl, tsub_self, Polynomial.coeff_C_mul, hrest_c0, mul_one]
      refine Finset.prod_congr rfl fun i _ => by simp [AffineDetRep.linPoly]
    rw [hembed_sign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
    · simp [hs, hprod_coeff]
    · simp [hs, hprod_coeff]
  · intro σp _ hnot
    suffices h0 : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (σp j) j)) +
          Polynomial.C (rep.linPoly (σp j) j) * Polynomial.X)).coeff d = 0 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
    have hex_ge : ∃ j0 : Fin m, d ≤ j0.val ∧ σp j0 ≠ j0 := by
      by_contra hall; push Not at hall
      have hlt_closed : ∀ j : Fin m, j.val < d → (σp j).val < d := by
        intro j hj
        by_contra hge
        have hfix := hall (σp j) (by omega); have : j = σp j := σp.injective hfix.symm; omega
      have hlt_inv : ∀ j : Fin m, j.val < d → (σp.symm j).val < d := by
        intro j hj
        by_contra hge
        have hfix := hall (σp.symm j) (by omega); rw [Equiv.apply_symm_apply] at hfix; omega
      let τ : Equiv.Perm (Fin d) :=
        { toFun := fun i => ⟨(σp (emb i)).val, hlt_closed (emb i) i.isLt⟩
          invFun := fun i => ⟨(σp.symm (emb i)).val, hlt_inv (emb i) i.isLt⟩
          left_inv := fun i => Fin.ext (by
            change (σp.symm (σp (emb i))).val = i.val
            rw [Equiv.symm_apply_apply])
          right_inv := fun i => Fin.ext (by
            change (σp (σp.symm (emb i))).val = i.val
            rw [Equiv.apply_symm_apply]) }
      apply hnot
      refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, Equiv.ext fun j => ?_⟩
      by_cases hj : j.val < d
      · simp [embedPerm, τ, emb, hj]
      · simp only [embedPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte]; exact (hall j (by omega)).symm
    obtain ⟨j0, hj0_ge, hj0_ne⟩ := hex_ge; let S0 : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val < d
    let S : Finset (Fin m) := insert j0 S0; have hj0_not : j0 ∉ S0 := by simp [S0]; omega
    have hS0_card : S0.card = d := by
      have heq : S0 = Finset.univ.image emb := by
        ext j; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hEq⟩ => hEq ▸ i.isLt⟩
      have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      rw [heq, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_univ, Fintype.card_fin]
    have hScard : S.card = d + 1 := by rw [Finset.card_insert_of_notMem hj0_not, hS0_card]
    apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS0
    · rw [hconst]; simp [diagZeroPrefix, hj0_ne]
    · have hjlt : j.val < d := (Finset.mem_filter.mp hjS0).2; rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply]
      rw [ite_neg fun h => by rw [h.1] at h; omega, map_zero]

/-- **Degree-1 and Degree-2 Extraction for Regular Representations (`affineDetRep_regular_deg1_deg2`):**
If `f` is homogeneous of degree `d ≥ 3` and `rep : AffineDetRep F f (k + 1)` has
`rep.constPart = diagZeroPrefix F (k + 1) k` (rank `k`), then:
1. `rep.linPoly 0 0 = 0` (so `rep.linPart (0, 0) s = 0` for all `s`), and
2. `∑ j : Fin k, rep.linPoly j.succ 0 * rep.linPoly 0 j.succ = 0`. -/
theorem affineDetRep_regular_deg1_deg2 {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {k d : ℕ} (hhom : f.IsHomogeneous d) (hd : 3 ≤ d)
    (rep : AffineDetRep F f (k + 1)) (hconst : rep.constPart = diagZeroPrefix F (k + 1) k) :
    rep.linPoly 0 0 = 0 ∧ ∑ j : Fin k, rep.linPoly j.succ 0 * rep.linPoly 0 j.succ = 0 := by
  classical
  have hlift := (homogLift_of_isHomogeneous hhom).symm.trans (homogLift_affineDetRep rep)
  have h0_const : ∀ r : Fin (k + 1), rep.constPart r 0 = 0 := by
    intro r; rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply]
    exact ite_neg fun h => by rw [h.1] at h; simp at h
  have hdiag_const : ∀ j : Fin k, rep.constPart j.succ j.succ = 1 := by
    intro j; rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply, true_and]; exact ite_pos (by dsimp; omega)
  have hoff_const : ∀ r s : Fin (k + 1), r ≠ s → rep.constPart r s = 0 := by
    intro r s hrs; rw [hconst]; simp [diagZeroPrefix, hrs]
  have hL00 : rep.linPoly 0 0 = 0 := by
    have hc1 := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff 1) hlift
    rw [Polynomial.coeff_C_mul_X_pow, ite_neg (by omega), Matrix.det_apply, Polynomial.finsetSum_coeff] at hc1
    simp only [Matrix.of_apply] at hc1; rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))] at hc1
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq, Fin.prod_univ_succ, h0_const 0,
        map_zero, zero_add] at hc1
      rw [mul_comm (Polynomial.C (rep.linPoly 0 0)), mul_assoc, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_prod] at hc1
      have hprod1 : ∏ j : Fin k, (Polynomial.C (MvPolynomial.C (rep.constPart j.succ j.succ)) +
          Polynomial.C (rep.linPoly j.succ j.succ) * Polynomial.X).coeff 0 = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hdiag_const j]
      rw [hprod1, mul_one] at hc1; exact hc1.symm
    · intro σp _ hσ1
      suffices h0 : (∏ j : Fin (k + 1), (Polynomial.C (MvPolynomial.C (rep.constPart (σp j) j)) +
            Polynomial.C (rep.linPoly (σp j) j) * Polynomial.X)).coeff 1 = 0 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
      have hex1 : ∃ r1, σp r1 ≠ r1 := by by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
      obtain ⟨r1, hr1⟩ := hex1; have hne : σp r1 ≠ r1 := hr1
      have hne2 : σp (σp r1) ≠ σp r1 := fun h => hr1 (σp.injective h)
      let S : Finset (Fin (k + 1)) := {r1, σp r1}
      have hScard : S.card = 2 := Finset.card_pair hr1.symm
      apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [hoff_const _ _ hne, map_zero]
      · rw [Finset.mem_singleton.mp hj', hoff_const _ _ hne2, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad : ∑ j : Fin k, rep.linPoly j.succ 0 * rep.linPoly 0 j.succ = 0 := by
    have hc2 := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff 2) hlift
    rw [Polynomial.coeff_C_mul_X_pow, ite_neg (by omega), Matrix.det_apply, Polynomial.finsetSum_coeff] at hc2
    simp only [Matrix.of_apply] at hc2; let sw : Fin k → Equiv.Perm (Fin (k + 1)) := fun j => Equiv.swap 0 j.succ
    have hsw_inj : Function.Injective sw := fun j₁ j₂ h => by
      have h0 := Equiv.congr_fun h 0; simp only [sw, Equiv.swap_apply_left] at h0; exact Fin.succ_injective _ h0
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sw))] at hc2
    · rw [Finset.sum_image (fun _ _ _ _ h => hsw_inj h)] at hc2
      have hterm : ∀ j : Fin k,
          (Equiv.Perm.sign (sw j) • ∏ r : Fin (k + 1), (Polynomial.C (MvPolynomial.C (rep.constPart (sw j r) r)) +
              Polynomial.C (rep.linPoly (sw j r) r) * Polynomial.X)).coeff 2 =
          -(rep.linPoly j.succ 0 * rep.linPoly 0 j.succ) := by
        intro j; rw [Equiv.Perm.sign_swap (Fin.succ_ne_zero j).symm]
        have hprod : (∏ r : Fin (k + 1), (Polynomial.C (MvPolynomial.C (rep.constPart (sw j r) r)) +
              Polynomial.C (rep.linPoly (sw j r) r) * Polynomial.X)).coeff 2 =
            rep.linPoly j.succ 0 * rep.linPoly 0 j.succ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
          have hj_mem : j.succ ∈ Finset.univ.erase (0 : Fin (k + 1)) :=
            Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          have h0_eq : Polynomial.C (MvPolynomial.C (rep.constPart (sw j 0) 0)) +
              Polynomial.C (rep.linPoly (sw j 0) 0) * Polynomial.X =
              Polynomial.C (rep.linPoly j.succ 0) * Polynomial.X := by
            simp [sw, h0_const]
          have hj_eq : Polynomial.C (MvPolynomial.C (rep.constPart (sw j j.succ) j.succ)) +
              Polynomial.C (rep.linPoly (sw j j.succ) j.succ) * Polynomial.X =
              Polynomial.C (rep.linPoly 0 j.succ) * Polynomial.X := by
            simp [sw, hoff_const 0 j.succ (Fin.succ_ne_zero j).symm]
          rw [h0_eq, hj_eq]
          have hrearr : (Polynomial.C (rep.linPoly j.succ 0) * Polynomial.X) *
              ((Polynomial.C (rep.linPoly 0 j.succ) * Polynomial.X) *
                ∏ r ∈ (Finset.univ.erase 0).erase j.succ,
                  (Polynomial.C (MvPolynomial.C (rep.constPart (sw j r) r)) +
                    Polynomial.C (rep.linPoly (sw j r) r) * Polynomial.X)) =
              Polynomial.X ^ 2 * (Polynomial.C (rep.linPoly j.succ 0 * rep.linPoly 0 j.succ) *
                ∏ r ∈ (Finset.univ.erase 0).erase j.succ,
                  (Polynomial.C (MvPolynomial.C (rep.constPart (sw j r) r)) +
                    Polynomial.C (rep.linPoly (sw j r) r) * Polynomial.X)) := by
            rw [Polynomial.C_mul]; ring
          rw [hrearr, Polynomial.coeff_X_pow_mul', ite_pos le_rfl, tsub_self,
            Polynomial.coeff_C_mul, Polynomial.coeff_zero_prod]
          have h1 : ∏ r ∈ (Finset.univ.erase 0).erase j.succ,
              (Polynomial.C (MvPolynomial.C (rep.constPart (sw j r) r)) +
                Polynomial.C (rep.linPoly (sw j r) r) * Polynomial.X).coeff 0 = 1 := by
            refine Finset.prod_eq_one fun r hr => ?_
            have hrj : r ≠ j.succ := (Finset.mem_erase.mp hr).1
            have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr0; rw [Equiv.swap_apply_of_ne_of_ne hr0 hrj]
            simp [hdiag_const r']
          rw [h1, mul_one]
        simp [hprod]
      simp_rw [hterm, Finset.sum_neg_distrib] at hc2; exact neg_eq_zero.mp hc2.symm
    · intro σp _ hnot
      suffices h0 : (∏ r : Fin (k + 1), (Polynomial.C (MvPolynomial.C (rep.constPart (σp r) r)) +
            Polynomial.C (rep.linPoly (σp r) r) * Polynomial.X)).coeff 2 = 0 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
      by_cases hσ0 : σp 0 = 0
      · have hfac0 : Polynomial.C (MvPolynomial.C (rep.constPart (σp 0) 0)) +
            Polynomial.C (rep.linPoly (σp 0) 0) * Polynomial.X = 0 := by
          rw [hσ0, h0_const 0, hL00]; simp
        rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) hfac0, Polynomial.coeff_zero]
      · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hσ0
        have hmoved_ge3 : ∃ a b c : Fin (k + 1), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            σp a ≠ a ∧ σp b ≠ b ∧ σp c ≠ c := by
          by_cases hσj : σp j.succ = 0
          · -- `σp` swaps `0` and `j.succ`; since `σp ≠ sw j`, it moves some third `r ∉ {0, j.succ}`.
            have hex : ∃ r : Fin (k + 1), r ≠ 0 ∧ r ≠ j.succ ∧ σp r ≠ r := by
              by_contra hall; push Not at hall
              apply hnot
              refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Equiv.ext fun r => ?_⟩
              by_cases hr0 : r = 0
              · subst hr0; simp [sw, hj]
              · by_cases hrj : r = j.succ
                · subst hrj; simp [sw, hσj]
                · rw [Equiv.swap_apply_of_ne_of_ne hr0 hrj]; exact (hall r hr0 hrj).symm
            obtain ⟨r, hr0, hrj, hσr⟩ := hex
            exact ⟨0, j.succ, r, (Fin.succ_ne_zero j).symm, hr0.symm, hrj.symm, hσ0,
              by rw [hσj]; exact (Fin.succ_ne_zero j).symm, hσr⟩
          · -- `0, j.succ, σp j.succ` are 3 distinct moved points.
            have h0j : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            have hσj_ne_j : σp j.succ ≠ j.succ := fun h => h0j (σp.injective (hj.symm.trans h.symm))
            have hσ2 : σp (σp j.succ) ≠ σp j.succ := fun h => hσj_ne_j (σp.injective h)
            exact ⟨0, j.succ, σp j.succ, h0j, Ne.symm hσj, hσj_ne_j.symm, hσ0, hσj_ne_j, hσ2⟩
        obtain ⟨a, b, c, hab, hac, hbc, hσa, hσb, hσc⟩ := hmoved_ge3
        let S : Finset (Fin (k + 1)) := {a, b, c}
        have hScard : S.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
        apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · rw [hoff_const _ _ hσa, map_zero]
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · rw [hoff_const _ _ hσb, map_zero]
          · rw [Finset.mem_singleton.mp hr'', hoff_const _ _ hσc, map_zero]
  exact ⟨hL00, hquad⟩

/-- **ABV Theorem 1.2 (Unconditional Regular Case, Characteristic-Free):**
Over EVERY field `F` (including characteristic `2`), if `f ∈ F[σ]` is homogeneous of degree `d ≥ 3`
and `rep : AffineDetRep F f m` is regular (`rep.constPart.rank + 1 = m`), then there exists a
linear subspace `K ⊆ SingLocus F f` of codimension at most `m - 1`, i.e.
`Fintype.card σ ≤ (m - 1) + Module.finrank F K`. -/
theorem abv_thm1_2_regular {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m d : ℕ} (hhom : f.IsHomogeneous d) (hd : 3 ≤ d)
    (rep : AffineDetRep F f m) (hreg : rep.constPart.rank + 1 = m) :
    ∃ K : Submodule F (σ → F), (∀ x ∈ K, x ∈ SingLocus F f) ∧ Fintype.card σ ≤ (m - 1) + Module.finrank F K := by
  classical
  have hf0 : MvPolynomial.eval 0 f = 0 := by have h0 := eval_zero_of_isHomogeneous hhom (by omega); exact h0
  obtain ⟨rep', hconst, _⟩ := normalize_affineDetRep_constPart rep hf0
  cases m with
  | zero => omega
  | succ k =>
    have hrank_eq : rep.constPart.rank = k := by omega
    rw [hrank_eq] at hconst; obtain ⟨hL00, hquad⟩ := affineDetRep_regular_deg1_deg2 hhom hd rep' hconst
    have hlin00 : ∀ s : σ, rep'.linPart (0, 0) s = 0 := by
      intro s; have h := congrArg (MvPolynomial.eval (Pi.single s (1 : F))) hL00
      simp only [AffineDetRep.eval_linPoly, AffineDetRep.linForm, LinearMap.coe_mk, AddHom.coe_mk, map_zero] at h
      rw [Finset.sum_eq_single s] at h
      · simpa using h
      · intro t _ hts; simp [Pi.single_eq_of_ne hts]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    let G : (σ → F) →ₗ[F] (Fin k × Fin 2 → F) :=
      { toFun := fun x p =>
          if p.2 = 0 then rep'.linForm p.1.succ 0 x else rep'.linForm 0 p.1.succ x
        map_add' := fun x y => by ext ⟨j, c⟩; fin_cases c <;> simp
        map_smul' := fun a x => by ext ⟨j, c⟩; fin_cases c <;> simp }
    have hiso : ∀ v ∈ LinearMap.range G, hyperbolicQuad F k v = 0 := by
      rintro _ ⟨x, rfl⟩; have hx := congrArg (MvPolynomial.eval x) hquad
      simp only [map_sum, map_mul, AffineDetRep.eval_linPoly, map_zero] at hx; simpa [hyperbolicQuad, G] using hx
    have hrange_le : Module.finrank F (LinearMap.range G) ≤ k :=
      hyperbolicQuad_isotropic_finrank_le (LinearMap.range G) hiso
    have hker_sing : ∀ x ∈ LinearMap.ker G, x ∈ SingLocus F f := by
      intro x hx; rw [LinearMap.mem_ker] at hx
      have hcol0 : ∀ r : Fin (k + 1), rep'.evalAt x r 0 = 0 := by
        intro r
        refine Fin.cases ?_ (fun j => ?_) r
        · simp [AffineDetRep.evalAt, hconst, diagZeroPrefix, hlin00]
        · have hj := congrFun hx (j, 0)
          simp only [G, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply, AffineDetRep.linForm] at hj
          simp [AffineDetRep.evalAt, hconst, diagZeroPrefix, hj]
      have hrow0 : ∀ s : Fin (k + 1), rep'.evalAt x 0 s = 0 := by
        intro s
        refine Fin.cases (hcol0 0) (fun j => ?_) s
        have hj := congrFun hx (j, 1)
        simp only [G, LinearMap.coe_mk, AddHom.coe_mk, Fin.one_eq_zero_iff, Nat.succ_ne_self,
          ↓reduceIte, Pi.zero_apply, AffineDetRep.linForm] at hj
        simp [AffineDetRep.evalAt, hconst, diagZeroPrefix, hj]
      refine ⟨?_, ?_⟩
      · rw [← rep'.det_evalAt x]; exact Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
      · intro a; rw [eval_pderiv_of_affineDetRep rep' x a]
        refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
        by_cases h00 : i = 0 ∧ j = 0
        · rcases h00 with ⟨rfl, rfl⟩; rw [hlin00 a, mul_zero]
        · by_cases hi : i = 0
          · have hj : j ≠ 0 := fun hj0 => h00 ⟨hi, hj0⟩
            have hc0 : ∀ r : Fin (k + 1),
                ((rep'.evalAt x).updateRow i (Pi.single j 1)) r 0 = 0 := fun r => by
              by_cases hri : r = i
              · subst hri; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj.symm]
              · rw [Matrix.updateRow_ne hri, hcol0 r]
            rw [Matrix.det_eq_zero_of_column_eq_zero 0 hc0, zero_mul]
          · have hr0 : ∀ s : Fin (k + 1),
                ((rep'.evalAt x).updateRow i (Pi.single j 1)) 0 s = 0 := fun s => by
              rw [Matrix.updateRow_ne (Ne.symm hi), hrow0 s]
            rw [Matrix.det_eq_zero_of_row_eq_zero 0 hr0, zero_mul]
    refine ⟨LinearMap.ker G, hker_sing, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker G; rw [Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrn; omega

/-- **Isolated Pullback-Codimension Hypothesis (`PullbackCodimBound`):**
Encapsulates the algebraic-geometry pullback-codimension theorem (`codim(L⁻¹(Sing(det_m))) ≤ 4`
whenever `im(L) ∩ Sing(det_m) ≠ ∅`, i.e., some evaluation matrix has rank `≤ m - 2`) as an
explicit `Prop` hypothesis. Note that Corollary 1.4 (`dc_F(perm_3) = 7`) and Theorem 1.8
(`dc_F(x * y^2 + y * t^2 + z^3) = 5`) below are proved **100% unconditionally** without this
hypothesis. -/
def PullbackCodimBound {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m) (codimSing : ℕ) : Prop :=
  (∃ x : σ → F, (rep.evalAt x).rank + 2 ≤ m) → codimSing ≤ 4

/-- **ABV Theorem 1.2 (General Pullback-Parameterized Form):**
If `f ∈ F[σ]` is homogeneous of degree `d ≥ 3`, every linear subspace `K ⊆ SingLocus F f` has
codimension at least `codimSing > 4`, and `rep : AffineDetRep F f m` satisfies
`PullbackCodimBound rep codimSing`, then `codimSing + 1 ≤ m`. -/
theorem abv_thm1_2_general {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m d codimSing : ℕ} (hhom : f.IsHomogeneous d) (hd : 3 ≤ d)
    (hcodim_gt : 4 < codimSing)
    (hcodim_lin : ∀ K : Submodule F (σ → F),
      (∀ x ∈ K, x ∈ SingLocus F f) → codimSing ≤ Fintype.card σ - Module.finrank F K)
    (rep : AffineDetRep F f m) (hpb : PullbackCodimBound rep codimSing) :
    codimSing + 1 ≤ m := by
  have hnot_le2 : ¬ (rep.constPart.rank + 2 ≤ m) := fun h2 => by
    have hev0 : rep.evalAt 0 = rep.constPart := by ext i j; simp [AffineDetRep.evalAt]
    have hle4 := hpb ⟨0, hev0 ▸ h2⟩; omega
  have hf0 : MvPolynomial.eval 0 f = 0 := eval_zero_of_isHomogeneous hhom (by omega)
  obtain ⟨_, _, hr_lt⟩ := normalize_affineDetRep_constPart rep hf0; have hreg : rep.constPart.rank + 1 = m := by omega
  obtain ⟨K, hK_sing, hcard_le⟩ := abv_thm1_2_regular hhom hd rep hreg; have hK_codim := hcodim_lin K hK_sing; omega

/-- **ABV Corollary 1.6 (Nonsingular Hypersurfaces):**
If `f ∈ F[σ]` is homogeneous of degree `d ≥ 3` and nonsingular (`SingLocus F f ⊆ {0}`), then:
1. Unconditionally for every regular representation (`rep.constPart.rank + 1 = m`),
   `Fintype.card σ + 1 ≤ m`; and
2. For `Fintype.card σ > 4` and any representation satisfying `PullbackCodimBound rep (Fintype.card σ)`,
   `Fintype.card σ + 1 ≤ m`. -/
theorem abv_cor1_6_nonsingular {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m d : ℕ} (hhom : f.IsHomogeneous d) (hd : 3 ≤ d)
    (hnonsing : SingLocus F f ⊆ {0}) (rep : AffineDetRep F f m) :
    (rep.constPart.rank + 1 = m → Fintype.card σ + 1 ≤ m) ∧
    (4 < Fintype.card σ → PullbackCodimBound rep (Fintype.card σ) → Fintype.card σ + 1 ≤ m) := by
  have hsub0 : ∀ K : Submodule F (σ → F), (∀ x ∈ K, x ∈ SingLocus F f) → Module.finrank F K = 0 := by
    intro K hK; have hbot : K = ⊥ := eq_bot_iff.mpr fun x hx => Set.mem_singleton_iff.mp (hnonsing (hK x hx))
    rw [hbot, finrank_bot]
  constructor
  · intro hreg; obtain ⟨K, hK, hle⟩ := abv_thm1_2_regular hhom hd rep hreg; rw [hsub0 K hK, add_zero] at hle
    have : 1 ≤ m := by omega
    omega
  · intro hgt hpb
    exact abv_thm1_2_general hhom hd hgt (fun K hK => by rw [hsub0 K hK, Nat.sub_zero]) rep hpb

/-! ## Section 3: Unconditional Exact `dc_F(perm_3) = 7` (Corollary 1.4) & Remark 1.5 -/

-- Linear polynomial helper `∑ s, C (v s) * X s` for `v : σ → F`.
private noncomputable def linPolyOf {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    (v : σ → F) : MvPolynomial σ F :=
  ∑ s : σ, MvPolynomial.C (v s) * MvPolynomial.X s
private theorem linPolyOf_eq_zero_iff {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    (v : σ → F) : linPolyOf v = 0 ↔ ∀ s : σ, v s = 0 := by
  classical
  constructor
  · intro h0 s; have hv := congrArg (MvPolynomial.eval (Pi.single s (1 : F))) h0
    simp only [linPolyOf, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] at hv
    rw [Finset.sum_eq_single s] at hv
    · simpa using hv
    · intro t _ hts; simp [Pi.single_eq_of_ne hts]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro hv; simp [linPolyOf, hv]
private theorem pderiv_linPolyOf {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ → F) (i : σ) : MvPolynomial.pderiv i (linPolyOf v) = MvPolynomial.C (v i) := by
  simp only [linPolyOf, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro s _ hsi; simp [hsi]
  · intro hm; exact absurd (Finset.mem_univ i) hm
private theorem coeff_single_two_linPolyOf_mul {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (u v : σ → F) (i : σ) :
    (linPolyOf u * linPolyOf v).coeff (Finsupp.single i 2) = u i * v i := by
  rw [linPolyOf, linPolyOf, Finset.sum_mul]; simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · have h11 : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
        simp [← Finsupp.single_add]
      have hmul : (MvPolynomial.C (u i) * MvPolynomial.X i) *
          (MvPolynomial.C (v i) * MvPolynomial.X i) =
          MvPolynomial.monomial (Finsupp.single i 2) (u i * v i) := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, h11]
      rw [hmul, MvPolynomial.coeff_monomial, ite_pos rfl]
    · intro t _ hti
      have hmul : (MvPolynomial.C (u i) * MvPolynomial.X i) *
          (MvPolynomial.C (v t) * MvPolynomial.X t) =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single t 1) (u i * v t) := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial]
      rw [hmul, MvPolynomial.coeff_monomial, ite_neg]; intro hEq; have ht := congrFun (congrArg DFunLike.coe hEq) t
      simp [Finsupp.single_eq_of_ne hti] at ht
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · intro s _ hsi
    refine Finset.sum_eq_zero fun t _ => ?_
    have hmul : (MvPolynomial.C (u s) * MvPolynomial.X s) *
        (MvPolynomial.C (v t) * MvPolynomial.X t) =
        MvPolynomial.monomial (Finsupp.single s 1 + Finsupp.single t 1) (u s * v t) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial]
    rw [hmul, MvPolynomial.coeff_monomial, ite_neg]; intro hEq; have hs := congrFun (congrArg DFunLike.coe hEq) s
    simp [Finsupp.single_eq_of_ne hsi] at hs
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Universe-polymorphic `2 × 2` Schur-complement ring identity. -/
private theorem ring_id_2x2 {R : Type*} [CommRing R] (A B C D U V : R) (h : A * D = B * C) :
    A * (D - U * C - V * B + U * V * A) = (B - U * A) * (C - V * A) := by
  linear_combination h

/-- Universe-polymorphic `T^3` factoring helper in `Polynomial A`. -/
private theorem poly_mul3_X {A : Type*} [CommRing A] (a b c : A) (Q : Polynomial A) :
    (Polynomial.C a * Polynomial.X) * ((Polynomial.C b * Polynomial.X) * ((Polynomial.C c * Polynomial.X) * Q)) =
    Polynomial.X ^ 3 * (Polynomial.C (a * b * c) * Q) := by
  rw [Polynomial.C_mul, Polynomial.C_mul]; ring

/-- **Characteristic-Free Rank-`≤ 1` Lemma for `2 × 2` Linear Matrices:**
If `a, b, c, d : σ → F` satisfy `linPolyOf a * linPolyOf d = linPolyOf b * linPolyOf c` in
`MvPolynomial σ F`, then either the rows `(a, b), (c, d)` or the columns `(a, c), (b, d)` are
`F`-linearly dependent. Holds over every field `F` (including characteristic `2`). -/
private theorem two_by_two_linear_det_zero_rank_le_one {F : Type*} [Field F] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (a b c d : σ → F)
    (hdet : linPolyOf a * linPolyOf d = linPolyOf b * linPolyOf c) :
    (∃ lam mu : F, (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ s, lam * a s + mu * c s = 0) ∧ (∀ s, lam * b s + mu * d s = 0)) ∨
    (∃ lam mu : F, (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ s, lam * a s + mu * b s = 0) ∧ (∀ s, lam * c s + mu * d s = 0)) := by
  by_cases ha0 : ∀ s : σ, a s = 0
  · have hLa : linPolyOf a = 0 := (linPolyOf_eq_zero_iff a).mpr ha0; rw [hLa, zero_mul] at hdet
    rcases mul_eq_zero.mp hdet.symm with hb0 | hc0
    · left; refine ⟨1, 0, Or.inl one_ne_zero, fun s => by simp [ha0 s], fun s => ?_⟩
      simp [(linPolyOf_eq_zero_iff b).mp hb0 s]
    · right; refine ⟨1, 0, Or.inl one_ne_zero, fun s => by simp [ha0 s], fun s => ?_⟩
      simp [(linPolyOf_eq_zero_iff c).mp hc0 s]
  · push Not at ha0; obtain ⟨i, hai⟩ := ha0; let α : F := b i / a i; let β : F := c i / a i
    let b' : σ → F := fun s => b s - α * a s; let c' : σ → F := fun s => c s - β * a s
    let d' : σ → F := fun s => d s - α * c s - β * b s + α * β * a s
    have hbi : b' i = 0 := by simp [b', α, div_mul_cancel₀ _ hai]
    have hci : c' i = 0 := by simp [c', β, div_mul_cancel₀ _ hai]
    have hLb' : linPolyOf b' = linPolyOf b - MvPolynomial.C α * linPolyOf a := by
      simp only [linPolyOf, b', map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg ((∑ s, MvPolynomial.C (b s) * MvPolynomial.X s) - ·)
        (Finset.sum_congr rfl fun s _ => mul_assoc (MvPolynomial.C α) (MvPolynomial.C (a s)) (MvPolynomial.X s))
    have hLc' : linPolyOf c' = linPolyOf c - MvPolynomial.C β * linPolyOf a := by
      simp only [linPolyOf, c', map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg ((∑ s, MvPolynomial.C (c s) * MvPolynomial.X s) - ·)
        (Finset.sum_congr rfl fun s _ => mul_assoc (MvPolynomial.C β) (MvPolynomial.C (a s)) (MvPolynomial.X s))
    have hLd' : linPolyOf d' = linPolyOf d - MvPolynomial.C α * linPolyOf c -
        MvPolynomial.C β * linPolyOf b + MvPolynomial.C (α * β) * linPolyOf a := by
      simp only [linPolyOf, d', map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum]
      have h1 : (∑ s : σ, MvPolynomial.C α * MvPolynomial.C (c s) * MvPolynomial.X s) =
          ∑ s : σ, MvPolynomial.C α * (MvPolynomial.C (c s) * MvPolynomial.X s) :=
        Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
      have h2 : (∑ s : σ, MvPolynomial.C β * MvPolynomial.C (b s) * MvPolynomial.X s) =
          ∑ s : σ, MvPolynomial.C β * (MvPolynomial.C (b s) * MvPolynomial.X s) :=
        Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
      have h3 : (∑ s : σ, MvPolynomial.C α * MvPolynomial.C β * MvPolynomial.C (a s) * MvPolynomial.X s) =
          ∑ s : σ, MvPolynomial.C α * MvPolynomial.C β * (MvPolynomial.C (a s) * MvPolynomial.X s) :=
        Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
      rw [h1, h2, h3]
    have hdet' : linPolyOf a * linPolyOf d' = linPolyOf b' * linPolyOf c' := by
      rw [hLb', hLc', hLd', map_mul]
      exact ring_id_2x2 (linPolyOf a) (linPolyOf b) (linPolyOf c) (linPolyOf d)
        (MvPolynomial.C α) (MvPolynomial.C β) hdet
    have hdi : d' i = 0 := by
      have hc2 := congrArg (fun p : MvPolynomial σ F => p.coeff (Finsupp.single i 2)) hdet'
      rw [coeff_single_two_linPolyOf_mul, coeff_single_two_linPolyOf_mul, hbi, hci, zero_mul] at hc2
      exact (mul_eq_zero.mp hc2).resolve_left hai
    have hpd := congrArg (MvPolynomial.pderiv i) hdet'
    simp only [Derivation.leibniz, pderiv_linPolyOf, hbi, hci, hdi, map_zero, smul_eq_mul, add_zero, mul_zero] at hpd
    have hLd'_zero : linPolyOf d' = 0 := by
      have hCa : MvPolynomial.C (a i) ≠ (0 : MvPolynomial σ F) := fun h =>
        hai (MvPolynomial.C_injective σ F (h.trans (map_zero _).symm))
      exact (mul_eq_zero.mp (by simpa [mul_comm] using hpd)).resolve_left hCa
    have hd'_all : ∀ s, d' s = 0 := (linPolyOf_eq_zero_iff d').mp hLd'_zero; rw [hLd'_zero, mul_zero] at hdet'
    rcases mul_eq_zero.mp hdet'.symm with hb'0 | hc'0
    · right; have hb'_all := (linPolyOf_eq_zero_iff b').mp hb'0
      refine ⟨-α, 1, Or.inr one_ne_zero, fun s => ?_, fun s => ?_⟩
      · have hs := hb'_all s; simp only [b'] at hs; linear_combination hs
      · have hs := hd'_all s; have hbs := hb'_all s; simp only [d', b'] at hs hbs; linear_combination hs + β * hbs
    · left; have hc'_all := (linPolyOf_eq_zero_iff c').mp hc'0
      refine ⟨-β, 1, Or.inr one_ne_zero, fun s => ?_, fun s => ?_⟩
      · have hs := hc'_all s; simp only [c'] at hs; linear_combination hs
      · have hs := hd'_all s; have hcs := hc'_all s; simp only [d', c'] at hs hcs; linear_combination hs + α * hcs

private lemma corank2_ge_two {m : ℕ} (hm : 2 ≤ m) {j : Fin m}
    (h0 : j ≠ ⟨0, by omega⟩) (h1 : j ≠ ⟨1, by omega⟩) : m - (m - 2) ≤ j.val := by
  have : j.val ≠ 0 := fun h => h0 (Fin.ext h); have : j.val ≠ 1 := fun h => h1 (Fin.ext h); omega

/-- **Corank-2 Cubic Representation Decomposition (`affineDetRep_corank2_cubic_decomp`):**
If `f` is homogeneous of degree `3` and `rep : AffineDetRep F f m` has
`constPart = diagZeroPrefix F m (m - 2)` (`2 ≤ m`), then (up to transposing and an invertible
`2 × 2` column operation preserving `constPart`) there is `rep' : AffineDetRep F f m` with
`rep'.constPart = diagZeroPrefix F m (m - 2)`, `rep'.linPoly ⟨0, _⟩ ⟨0, _⟩ = 0`,
`rep'.linPoly ⟨1, _⟩ ⟨0, _⟩ = 0`, and
`f = ∑ p : Fin (m - 2), L_{p+2, 0} * (L_{0, 1} * L_{1, p+2} - L_{1, 1} * L_{0, p+2})`. -/
theorem affineDetRep_corank2_cubic_decomp {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (hm : 2 ≤ m) (hhom : f.IsHomogeneous 3)
    (rep : AffineDetRep F f m) (hconst : rep.constPart = diagZeroPrefix F m (m - 2)) :
    ∃ rep' : AffineDetRep F f m,
      rep'.constPart = diagZeroPrefix F m (m - 2) ∧
      (∀ s, rep'.linPart (⟨0, by omega⟩, ⟨0, by omega⟩) s = 0) ∧
      (∀ s, rep'.linPart (⟨1, by omega⟩, ⟨0, by omega⟩) s = 0) ∧
      f = ∑ p : Fin (m - 2),
        rep'.linPoly ⟨p.val + 2, by omega⟩ ⟨0, by omega⟩ *
          (rep'.linPoly ⟨0, by omega⟩ ⟨1, by omega⟩ *
              rep'.linPoly ⟨1, by omega⟩ ⟨p.val + 2, by omega⟩ -
            rep'.linPoly ⟨1, by omega⟩ ⟨1, by omega⟩ *
              rep'.linPoly ⟨0, by omega⟩ ⟨p.val + 2, by omega⟩) := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hdet2 : linPolyOf (rep.linPart (i0, i0)) * linPolyOf (rep.linPart (i1, i1)) =
      linPolyOf (rep.linPart (i0, i1)) * linPolyOf (rep.linPart (i1, i0)) := by
    have hlift := (homogLift_of_isHomogeneous hhom).symm.trans (homogLift_affineDetRep rep)
    have hc2 := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff 2) hlift
    rw [Polynomial.coeff_C_mul_X_pow, ite_neg (by omega), Matrix.det_apply, Polynomial.finsetSum_coeff] at hc2
    let pairSet : Finset (Equiv.Perm (Fin m)) := {1, Equiv.swap i0 i1}
    rw [← Finset.sum_subset (Finset.subset_univ pairSet)] at hc2
    · have hne_sw : (1 : Equiv.Perm (Fin m)) ≠ Equiv.swap i0 i1 := fun h =>
        h01 (by have := Equiv.congr_fun h i0; simpa using this)
      rw [Finset.sum_pair hne_sw] at hc2
      have hterm_id : (Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) • ∏ j : Fin m,
          (Polynomial.C (MvPolynomial.C (rep.constPart j j)) +
            Polynomial.C (rep.linPoly j j) * Polynomial.X)).coeff 2 =
          rep.linPoly i0 i0 * rep.linPoly i1 i1 := by
        rw [map_one, one_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
        have hc0 : rep.constPart i0 i0 = 0 := by rw [hconst]; simp [diagZeroPrefix, i0]; omega
        have hc1 : rep.constPart i1 i1 = 0 := by rw [hconst]; simp [diagZeroPrefix, i1]; omega
        rw [hc0, hc1, map_zero, map_zero, zero_add, zero_add]
        have hre : (Polynomial.C (rep.linPoly i0 i0) * Polynomial.X) *
            ((Polynomial.C (rep.linPoly i1 i1) * Polynomial.X) *
              ∏ j ∈ (Finset.univ.erase i0).erase i1,
                (Polynomial.C (MvPolynomial.C (rep.constPart j j)) +
                  Polynomial.C (rep.linPoly j j) * Polynomial.X)) =
            Polynomial.X ^ 2 * (Polynomial.C (rep.linPoly i0 i0 * rep.linPoly i1 i1) *
              ∏ j ∈ (Finset.univ.erase i0).erase i1,
                (Polynomial.C (MvPolynomial.C (rep.constPart j j)) +
                  Polynomial.C (rep.linPoly j j) * Polynomial.X)) := by
          rw [Polynomial.C_mul]; ring
        rw [hre, Polynomial.coeff_X_pow_mul', ite_pos le_rfl, tsub_self, Polynomial.coeff_C_mul,
          Polynomial.coeff_zero_prod]
        have h1 : ∏ j ∈ (Finset.univ.erase i0).erase i1,
            (Polynomial.C (MvPolynomial.C (rep.constPart j j)) +
              Polynomial.C (rep.linPoly j j) * Polynomial.X).coeff 0 = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have h1c : rep.constPart j j = 1 := by
            rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply, true_and]
            exact ite_pos (corank2_ge_two hm hj0 hj1)
          simp [h1c]
        rw [h1, mul_one]
      have hterm_sw : (Equiv.Perm.sign (Equiv.swap i0 i1) • ∏ j : Fin m,
          (Polynomial.C (MvPolynomial.C (rep.constPart (Equiv.swap i0 i1 j) j)) +
            Polynomial.C (rep.linPoly (Equiv.swap i0 i1 j) j) * Polynomial.X)).coeff 2 =
          -(rep.linPoly i1 i0 * rep.linPoly i0 i1) := by
        rw [Equiv.Perm.sign_swap h01]
        have hp : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (Equiv.swap i0 i1 j) j)) +
              Polynomial.C (rep.linPoly (Equiv.swap i0 i1 j) j) * Polynomial.X)).coeff 2 =
            rep.linPoly i1 i0 * rep.linPoly i0 i1 := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          have hc0 : rep.constPart i1 i0 = 0 := by rw [hconst]; simp [diagZeroPrefix, h01.symm]
          have hc1 : rep.constPart i0 i1 = 0 := by rw [hconst]; simp [diagZeroPrefix, h01]
          rw [hc0, hc1, map_zero, map_zero, zero_add, zero_add]
          have hre : (Polynomial.C (rep.linPoly i1 i0) * Polynomial.X) *
              ((Polynomial.C (rep.linPoly i0 i1) * Polynomial.X) *
                ∏ j ∈ (Finset.univ.erase i0).erase i1,
                  (Polynomial.C (MvPolynomial.C (rep.constPart (Equiv.swap i0 i1 j) j)) +
                    Polynomial.C (rep.linPoly (Equiv.swap i0 i1 j) j) * Polynomial.X)) =
              Polynomial.X ^ 2 * (Polynomial.C (rep.linPoly i1 i0 * rep.linPoly i0 i1) *
                ∏ j ∈ (Finset.univ.erase i0).erase i1,
                  (Polynomial.C (MvPolynomial.C (rep.constPart (Equiv.swap i0 i1 j) j)) +
                    Polynomial.C (rep.linPoly (Equiv.swap i0 i1 j) j) * Polynomial.X)) := by
            rw [Polynomial.C_mul]; ring
          rw [hre, Polynomial.coeff_X_pow_mul', ite_pos le_rfl, tsub_self, Polynomial.coeff_C_mul,
            Polynomial.coeff_zero_prod]
          have h1 : ∏ j ∈ (Finset.univ.erase i0).erase i1,
              (Polynomial.C (MvPolynomial.C (rep.constPart (Equiv.swap i0 i1 j) j)) +
                Polynomial.C (rep.linPoly (Equiv.swap i0 i1 j) j) * Polynomial.X).coeff 0 = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            have h1c : rep.constPart j j = 1 := by
              rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply, true_and]
              exact ite_pos (corank2_ge_two hm hj0 hj1)
            simp [h1c]
          rw [h1, mul_one]
        simp [hp]
      simp only [Matrix.of_apply, Equiv.Perm.coe_one, id_eq] at hc2; rw [hterm_id, hterm_sw] at hc2
      change rep.linPoly i0 i0 * rep.linPoly i1 i1 = rep.linPoly i0 i1 * rep.linPoly i1 i0; linear_combination -hc2
    · intro σp _ hnot
      suffices h0 : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep.constPart (σp j) j)) +
            Polynomial.C (rep.linPoly (σp j) j) * Polynomial.X)).coeff 2 = 0 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
      have hex : ∃ j : Fin m, j ≠ i0 ∧ j ≠ i1 ∧ σp j ≠ j := by
        by_contra hall; push Not at hall
        have h0_in : σp i0 = i0 ∨ σp i0 = i1 := by
          by_contra h; push Not at h
          have hfix := hall (σp i0) h.1 h.2; exact h.1 (σp.injective hfix)
        apply hnot
        rcases h0_in with h0 | h0
        · have h1 : σp i1 = i1 := by
            by_contra h1ne
            have h1ne0 : σp i1 ≠ i0 := fun h => h01 (σp.injective (h0.trans h.symm))
            exact h1ne (σp.injective (hall (σp i1) h1ne0 h1ne))
          have heq1 : σp = 1 := Equiv.ext fun j => by
            by_cases hj0 : j = i0
            · subst hj0; exact h0
            · by_cases hj1 : j = i1
              · subst hj1; exact h1
              · exact hall j hj0 hj1
          rw [heq1]; exact Finset.mem_insert_self _ _
        · have h1 : σp i1 = i0 := by
            by_contra h1ne0
            have h1ne1 : σp i1 ≠ i1 := fun h => h01 (σp.injective (h0.trans h.symm))
            exact h1ne1 (σp.injective (hall (σp i1) h1ne0 h1ne1))
          have heqsw : σp = Equiv.swap i0 i1 := Equiv.ext fun j => by
            by_cases hj0 : j = i0
            · subst hj0; simp [h0]
            · by_cases hj1 : j = i1
              · subst hj1; simp [h1]
              · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, hall j hj0 hj1]
          rw [heqsw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨j, hj0, hj1, hσj⟩ := hex
      let S : Finset (Fin m) := {i0, i1, j}
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, hj0.symm]), Finset.card_pair hj1.symm]
      apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply]
        rw [ite_neg (fun h => by rw [h.1] at h; dsimp [i0] at h; omega), map_zero]
      · rcases Finset.mem_insert.mp hr' with rfl | hr''
        · rw [hconst]; simp only [diagZeroPrefix, Matrix.of_apply]
          rw [ite_neg (fun h => by rw [h.1] at h; dsimp [i1] at h; omega), map_zero]
        · rw [Finset.mem_singleton.mp hr'', hconst]; simp [diagZeroPrefix, hσj]
  have hcol_dep : ∃ (rep0 : AffineDetRep F f m) (lam mu : F),
      rep0.constPart = diagZeroPrefix F m (m - 2) ∧ (lam ≠ 0 ∨ mu ≠ 0) ∧
      (∀ s, lam * rep0.linPart (i0, i0) s + mu * rep0.linPart (i0, i1) s = 0) ∧
      (∀ s, lam * rep0.linPart (i1, i0) s + mu * rep0.linPart (i1, i1) s = 0) := by
    rcases two_by_two_linear_det_zero_rank_le_one _ _ _ _ hdet2 with
      ⟨lam, mu, hne, h1, h2⟩ | ⟨lam, mu, hne, h1, h2⟩
    · refine ⟨rep.transpose, lam, mu, ?_, hne, h1, h2⟩
      ext r c; simp only [AffineDetRep.transpose, Matrix.transpose_apply, hconst, diagZeroPrefix, Matrix.of_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, Ne.symm hrc]
    · exact ⟨rep, lam, mu, hconst, hne, h1, h2⟩
  obtain ⟨rep0, lam, mu, hconst0, hne, hdep0, hdep1⟩ := hcol_dep; let a2 : F := if lam ≠ 0 then 0 else -mu⁻¹
  let b2 : F := if lam ≠ 0 then lam⁻¹ else 0
  have hdet2Q : lam * b2 - a2 * mu = 1 := by
    by_cases hl : lam ≠ 0
    · simp [a2, b2, hl]
    · push Not at hl; have hmu : mu ≠ 0 := hne.resolve_left (not_not.mpr hl); simp [a2, b2, hl, inv_mul_cancel₀ hmu]
  let Q : Matrix (Fin m) (Fin m) F := Matrix.of fun r c =>
    if r = i0 ∧ c = i0 then lam
    else if r = i1 ∧ c = i0 then mu
    else if r = i0 ∧ c = i1 then a2
    else if r = i1 ∧ c = i1 then b2
    else if r = c then 1 else 0
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_apply]
    let pairSet : Finset (Equiv.Perm (Fin m)) := {1, Equiv.swap i0 i1}
    have hne_sw : (1 : Equiv.Perm (Fin m)) ≠ Equiv.swap i0 i1 := fun h =>
      h01 (by have := Equiv.congr_fun h i0; simpa using this)
    rw [← Finset.sum_subset (Finset.subset_univ pairSet)]
    · rw [Finset.sum_pair hne_sw, map_one, one_smul, Equiv.Perm.sign_swap h01]
      have hp1 : ∏ j : Fin m, Q j j = lam * b2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∏ j ∈ (Finset.univ.erase i0).erase i1, Q j j = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hj1 := (Finset.mem_erase.mp hj).1; have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [Q, hj0, hj1]
        rw [hrest, mul_one]; simp [Q, h01.symm]
      have hp2 : ∏ j : Fin m, Q (Equiv.swap i0 i1 j) j = mu * a2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∏ j ∈ (Finset.univ.erase i0).erase i1, Q (Equiv.swap i0 i1 j) j = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hj1 := (Finset.mem_erase.mp hj).1; have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]; simp [Q, hj0, hj1]
        rw [hrest, mul_one]; simp [Q, h01, h01.symm]
      simp only [Equiv.Perm.coe_one, id_eq, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      rw [hp1, hp2]; linear_combination hdet2Q
    · intro σp _ hnot
      suffices h0 : ∏ j : Fin m, Q (σp j) j = 0 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
      have hex : ∃ j : Fin m, j ≠ i0 ∧ j ≠ i1 ∧ σp j ≠ j := by
        by_contra hall; push Not at hall
        have h0_in : σp i0 = i0 ∨ σp i0 = i1 := by
          by_contra h; push Not at h
          exact h.1 (σp.injective (hall (σp i0) h.1 h.2))
        apply hnot
        rcases h0_in with h0 | h0
        · have h1 : σp i1 = i1 := by
            by_contra h1ne
            have h1ne0 : σp i1 ≠ i0 := fun h => h01 (σp.injective (h0.trans h.symm))
            exact h1ne (σp.injective (hall (σp i1) h1ne0 h1ne))
          have : σp = 1 := Equiv.ext fun j => by
            by_cases hj0 : j = i0
            · subst hj0; exact h0
            · by_cases hj1 : j = i1
              · subst hj1; exact h1
              · exact hall j hj0 hj1
          rw [this]; exact Finset.mem_insert_self _ _
        · have h1 : σp i1 = i0 := by
            by_contra h1ne0
            have h1ne1 : σp i1 ≠ i1 := fun h => h01 (σp.injective (h0.trans h.symm))
            exact h1ne1 (σp.injective (hall (σp i1) h1ne0 h1ne1))
          have : σp = Equiv.swap i0 i1 := Equiv.ext fun j => by
            by_cases hj0 : j = i0
            · subst hj0; simp [h0]
            · by_cases hj1 : j = i1
              · subst hj1; simp [h1]
              · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, hall j hj0 hj1]
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨j, hj0, hj1, hσj⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Q, hj0, hj1, hσj])
  let rep' := rep0.mulLeftRight 1 Q (by rw [Matrix.det_one, hQ_det, one_mul])
  have hconst' : rep'.constPart = diagZeroPrefix F m (m - 2) := by
    change 1 * rep0.constPart * Q = diagZeroPrefix F m (m - 2); rw [Matrix.one_mul, hconst0]; ext r c
    simp only [Matrix.mul_apply, diagZeroPrefix, Q, Matrix.of_apply]
    by_cases hr : m - (m - 2) ≤ r.val
    · rw [Finset.sum_eq_single r]
      · have hr0 : r ≠ i0 := fun h => by subst h; dsimp [i0] at hr; omega
        have hr1 : r ≠ i1 := fun h => by subst h; dsimp [i1] at hr; omega
        simp [hr, hr0, hr1]
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [Finset.sum_eq_zero]
      · exact (ite_neg fun h => hr h.2).symm
      · intro k _; simp [hr]
  have hzero00 : ∀ s, rep'.linPart (i0, i0) s = 0 := by
    intro s; change ∑ a : Fin m, ∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) F) i0 a * rep0.linPart (a, b) s * Q b i0 = 0
    rw [Finset.sum_eq_single i0]
    · simp only [Matrix.one_apply_eq, one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ b ∈ (Finset.univ.erase i0).erase i1, rep0.linPart (i0, b) s * Q b i0 = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hb1 := (Finset.mem_erase.mp hb).1; have hb0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Q, hb0, hb1]
      rw [hrest, add_zero]; simp only [Q, Matrix.of_apply, h01.symm, and_self, false_and, ↓reduceIte]
      linear_combination hdep0 s
    · intro a _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hzero10 : ∀ s, rep'.linPart (i1, i0) s = 0 := by
    intro s; change ∑ a : Fin m, ∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) F) i1 a * rep0.linPart (a, b) s * Q b i0 = 0
    rw [Finset.sum_eq_single i1]
    · simp only [Matrix.one_apply_eq, one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ b ∈ (Finset.univ.erase i0).erase i1, rep0.linPart (i1, b) s * Q b i0 = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hb1 := (Finset.mem_erase.mp hb).1; have hb0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Q, hb0, hb1]
      rw [hrest, add_zero]; simp only [Q, Matrix.of_apply, h01.symm, and_self, false_and, ↓reduceIte]
      linear_combination hdep1 s
    · intro a _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
    · intro h; exact absurd (Finset.mem_univ i1) h
  refine ⟨rep', hconst', hzero00, hzero10, ?_⟩
  have hlift := (homogLift_of_isHomogeneous hhom).symm.trans (homogLift_affineDetRep rep')
  have hc3 := congrArg (fun p : Polynomial (MvPolynomial σ F) => p.coeff 3) hlift
  rw [Polynomial.coeff_C_mul_X_pow, ite_pos rfl, Matrix.det_apply, Polynomial.finsetSum_coeff]
    at hc3
  let cyc3 : Fin (m - 2) → Equiv.Perm (Fin m) := fun p =>
    Equiv.swap i0 ⟨p.val + 2, by omega⟩ * Equiv.swap i1 ⟨p.val + 2, by omega⟩
  let sw2 : Fin (m - 2) → Equiv.Perm (Fin m) := fun p => Equiv.swap i0 ⟨p.val + 2, by omega⟩
  let S3 : Finset (Equiv.Perm (Fin m)) := Finset.univ.image cyc3 ∪ Finset.univ.image sw2
  have hp_ne0 : ∀ p : Fin (m - 2), (⟨p.val + 2, by omega⟩ : Fin m) ≠ i0 := fun p h => by
    have := congrArg Fin.val h; simp [i0] at this
  have hp_ne1 : ∀ p : Fin (m - 2), (⟨p.val + 2, by omega⟩ : Fin m) ≠ i1 := fun p h => by
    have := congrArg Fin.val h; simp [i1] at this
  have hcyc3_0 : ∀ p, cyc3 p i0 = ⟨p.val + 2, by omega⟩ := fun p => by
    simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 (hp_ne0 p).symm]
  have hcyc3_1 : ∀ p, cyc3 p i1 = i0 := fun p => by
    simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hcyc3_p : ∀ p, cyc3 p ⟨p.val + 2, by omega⟩ = i1 := fun p => by
    simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm (hp_ne1 p).symm]
  have hcyc3_sign : ∀ p, Equiv.Perm.sign (cyc3 p) = 1 := fun p => by
    simp [cyc3, map_mul, Equiv.Perm.sign_swap (hp_ne0 p).symm, Equiv.Perm.sign_swap (hp_ne1 p).symm]
  have hsw2_sign : ∀ p, Equiv.Perm.sign (sw2 p) = -1 := fun p => Equiv.Perm.sign_swap (hp_ne0 p).symm
  have hcyc3_inj : Function.Injective cyc3 := fun p₁ p₂ h => by
    have hv := congrArg Fin.val ((hcyc3_0 p₁).symm.trans ((Equiv.congr_fun h i0).trans (hcyc3_0 p₂)))
    exact Fin.ext (by dsimp at hv; omega)
  have hsw2_inj : Function.Injective sw2 := fun p₁ p₂ h => by
    have hv := congrArg Fin.val (Equiv.congr_fun h i0); simp only [sw2, Equiv.swap_apply_left] at hv
    exact Fin.ext (by omega)
  have hdisj : Disjoint (Finset.univ.image cyc3) (Finset.univ.image sw2) := by
    rw [Finset.disjoint_left]; intro σp h1 h2; obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h2; have h1v := Equiv.congr_fun heq i1
    rw [hcyc3_1, Equiv.swap_apply_of_ne_of_ne h01.symm (hp_ne1 p₂).symm] at h1v; exact h01 h1v.symm
  rw [← Finset.sum_subset (Finset.subset_univ S3)] at hc3
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hcyc3_inj h),
      Finset.sum_image (fun _ _ _ _ h => hsw2_inj h), ← Finset.sum_add_distrib] at hc3
    simp only [Matrix.of_apply] at hc3
    refine hc3.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    let ip : Fin m := ⟨p.val + 2, by omega⟩
    have hip0 : ip ≠ i0 := hp_ne0 p; have hip1 : ip ≠ i1 := hp_ne1 p
    have hterm_c : (Equiv.Perm.sign (cyc3 p) • ∏ j : Fin m,
        (Polynomial.C (MvPolynomial.C (rep'.constPart (cyc3 p j) j)) +
          Polynomial.C (rep'.linPoly (cyc3 p j) j) * Polynomial.X)).coeff 3 =
        rep'.linPoly ip i0 * rep'.linPoly i0 i1 * rep'.linPoly i1 ip := by
      rw [hcyc3_sign, one_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
        ← Finset.mul_prod_erase _ _
          (Finset.mem_erase.mpr ⟨hip1, Finset.mem_erase.mpr ⟨hip0, Finset.mem_univ ip⟩⟩)]
      rw [hcyc3_0 p, hcyc3_1 p, hcyc3_p p]
      have h0c : rep'.constPart ip i0 = 0 := by rw [hconst']; simp [diagZeroPrefix, hip0]
      have h1c : rep'.constPart i0 i1 = 0 := by rw [hconst']; simp [diagZeroPrefix, h01]
      have hpc : rep'.constPart i1 ip = 0 := by rw [hconst']; simp [diagZeroPrefix, hip1.symm]
      have h0c' : rep'.constPart ⟨p.val + 2, by omega⟩ i0 = 0 := h0c
      simp only [h0c', h1c, hpc, map_zero, zero_add]
      let R := ∏ j ∈ ((Finset.univ.erase i0).erase i1).erase ip,
        (Polynomial.C (MvPolynomial.C (rep'.constPart (cyc3 p j) j)) +
          Polynomial.C (rep'.linPoly (cyc3 p j) j) * Polynomial.X)
      change ((Polynomial.C (rep'.linPoly ip i0) * Polynomial.X) *
        ((Polynomial.C (rep'.linPoly i0 i1) * Polynomial.X) *
          ((Polynomial.C (rep'.linPoly i1 ip) * Polynomial.X) * R))).coeff 3 = _
      rw [poly_mul3_X, Polynomial.coeff_X_pow_mul', ite_pos le_rfl, tsub_self, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero_prod]
      have hR1 : ∏ j ∈ ((Finset.univ.erase i0).erase i1).erase ip,
          (Polynomial.C (MvPolynomial.C (rep'.constPart (cyc3 p j) j)) +
            Polynomial.C (rep'.linPoly (cyc3 p j) j) * Polynomial.X).coeff 0 = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hjp : j ≠ ip := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have hjp' : j ≠ (⟨p.val + 2, by omega⟩ : Fin m) := hjp
        have hfix : cyc3 p j = j := by
          simp only [cyc3, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hj1 hjp', Equiv.swap_apply_of_ne_of_ne hj0 hjp']
        have h1c' : rep'.constPart j j = 1 := by
          rw [hconst']; simp only [diagZeroPrefix, Matrix.of_apply, true_and]
          exact ite_pos (corank2_ge_two hm hj0 hj1)
        rw [hfix]; simp [h1c']
      rw [hR1, mul_one]
    have hterm_s : (Equiv.Perm.sign (sw2 p) • ∏ j : Fin m,
        (Polynomial.C (MvPolynomial.C (rep'.constPart (sw2 p j) j)) +
          Polynomial.C (rep'.linPoly (sw2 p j) j) * Polynomial.X)).coeff 3 =
        -(rep'.linPoly ip i0 * rep'.linPoly i1 i1 * rep'.linPoly i0 ip) := by
      rw [hsw2_sign]
      have hp : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep'.constPart (sw2 p j) j)) +
            Polynomial.C (rep'.linPoly (sw2 p j) j) * Polynomial.X)).coeff 3 =
          rep'.linPoly ip i0 * rep'.linPoly i1 i1 * rep'.linPoly i0 ip := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
          ← Finset.mul_prod_erase _ _
            (Finset.mem_erase.mpr ⟨hip1, Finset.mem_erase.mpr ⟨hip0, Finset.mem_univ ip⟩⟩)]
        have hsw0 : sw2 p i0 = ip := Equiv.swap_apply_left i0 ip
        have hsw1 : sw2 p i1 = i1 := Equiv.swap_apply_of_ne_of_ne h01.symm hip1.symm
        have hswp : sw2 p ip = i0 := Equiv.swap_apply_right i0 ip; rw [hsw0, hsw1, hswp]
        have h0c : rep'.constPart ip i0 = 0 := by rw [hconst']; simp [diagZeroPrefix, hip0]
        have h1c : rep'.constPart i1 i1 = 0 := by rw [hconst']; simp [diagZeroPrefix, i1]; omega
        have hpc : rep'.constPart i0 ip = 0 := by rw [hconst']; simp [diagZeroPrefix, hip0.symm]
        simp only [h0c, h1c, hpc, map_zero, zero_add]
        let R := ∏ j ∈ ((Finset.univ.erase i0).erase i1).erase ip,
          (Polynomial.C (MvPolynomial.C (rep'.constPart (sw2 p j) j)) +
            Polynomial.C (rep'.linPoly (sw2 p j) j) * Polynomial.X)
        change ((Polynomial.C (rep'.linPoly ip i0) * Polynomial.X) *
          ((Polynomial.C (rep'.linPoly i1 i1) * Polynomial.X) *
            ((Polynomial.C (rep'.linPoly i0 ip) * Polynomial.X) * R))).coeff 3 = _
        rw [poly_mul3_X, Polynomial.coeff_X_pow_mul', ite_pos le_rfl, tsub_self, Polynomial.coeff_C_mul,
          Polynomial.coeff_zero_prod]
        have hR1 : ∏ j ∈ ((Finset.univ.erase i0).erase i1).erase ip,
            (Polynomial.C (MvPolynomial.C (rep'.constPart (sw2 p j) j)) +
              Polynomial.C (rep'.linPoly (sw2 p j) j) * Polynomial.X).coeff 0 = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hjp : j ≠ ip := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          have h1c' : rep'.constPart j j = 1 := by
            rw [hconst']; simp only [diagZeroPrefix, Matrix.of_apply, true_and]
            exact ite_pos (corank2_ge_two hm hj0 hj1)
          rw [show sw2 p j = j from Equiv.swap_apply_of_ne_of_ne hj0 hjp]; simp [h1c']
        rw [hR1, mul_one]
      simp [hp]
    rw [hterm_c, hterm_s]; ring
  · intro σp _ hnot
    suffices h0 : (∏ j : Fin m, (Polynomial.C (MvPolynomial.C (rep'.constPart (σp j) j)) +
          Polynomial.C (rep'.linPoly (σp j) j) * Polynomial.X)).coeff 3 = 0 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with hs | hs <;> simp [hs, h0]
    by_cases hσ0_0 : σp i0 = i0
    · have hf0 : Polynomial.C (MvPolynomial.C (rep'.constPart (σp i0) i0)) +
          Polynomial.C (rep'.linPoly (σp i0) i0) * Polynomial.X = 0 := by
        rw [hσ0_0, hconst']; simp [diagZeroPrefix, i0, AffineDetRep.linPoly, hzero00]; omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hf0, Polynomial.coeff_zero]
    · by_cases hσ0_1 : σp i0 = i1
      · have hf0 : Polynomial.C (MvPolynomial.C (rep'.constPart (σp i0) i0)) +
            Polynomial.C (rep'.linPoly (σp i0) i0) * Polynomial.X = 0 := by
          rw [hσ0_1, hconst']; simp [diagZeroPrefix, h01.symm, AffineDetRep.linPoly, hzero10]
        rw [Finset.prod_eq_zero (Finset.mem_univ i0) hf0, Polynomial.coeff_zero]
      · -- `σp i0 = ip` with `ip.val ≥ 2`; since `σp ∉ S3`, some fourth column `q ∉ {i0, i1, ip}` moves.
        have hp_ge2 : 2 ≤ (σp i0).val := by
          have : (σp i0).val ≠ 0 := fun h => hσ0_0 (Fin.ext h); have : (σp i0).val ≠ 1 := fun h => hσ0_1 (Fin.ext h)
          omega
        let p : Fin (m - 2) := ⟨(σp i0).val - 2, by have := (σp i0).isLt; omega⟩
        let ip : Fin m := ⟨p.val + 2, by omega⟩
        have hσ0_ip : σp i0 = ip := Fin.ext (by dsimp [ip, p]; omega); have hip0 : ip ≠ i0 := hp_ne0 p
        have hip1 : ip ≠ i1 := hp_ne1 p
        have hσip_ne : σp ip ≠ ip := fun h => hip0.symm (σp.injective (hσ0_ip.trans h.symm))
        have hex_q : ∃ q : Fin m, q ≠ i0 ∧ q ≠ i1 ∧ q ≠ ip ∧ σp q ≠ q := by
          by_contra hall; push Not at hall
          have hin_pair : ∀ x : Fin m, x ∈ ({i1, ip} : Finset (Fin m)) →
              σp x = i0 ∨ σp x = i1 := by
            intro x hx
            by_contra h; push Not at h
            have hne_ip : σp x ≠ ip := fun h' => by
              have hx0 := σp.injective (h'.trans hσ0_ip.symm)
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h01.symm hx0
              · exact hip0 (Finset.mem_singleton.mp hx' ▸ hx0)
            have hfix := hall (σp x) h.1 h.2 hne_ip; have hxx := σp.injective hfix.symm
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h.2 hxx.symm
            · exact hne_ip (Finset.mem_singleton.mp hx' ▸ hxx.symm)
          apply hnot
          rcases hin_pair i1 (Finset.mem_insert_self _ _) with h10 | h11
          · have hpip : σp ip = i1 :=
              (hin_pair ip (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).resolve_left
                fun h => hip1 (σp.injective (h.trans h10.symm))
            have heq : σp = cyc3 p := Equiv.ext fun j => by
              by_cases hj0 : j = i0
              · subst hj0; rw [hσ0_ip, hcyc3_0]
              · by_cases hj1 : j = i1
                · subst hj1; rw [h10, hcyc3_1]
                · by_cases hjp : j = ip
                  · subst hjp; rw [hpip, hcyc3_p]
                  · rw [hall j hj0 hj1 hjp]
                    simp [cyc3, ip, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj1 hjp,
                      Equiv.swap_apply_of_ne_of_ne hj0 hjp]
            rw [heq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
          · have hpip : σp ip = i0 :=
              (hin_pair ip (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).resolve_right
                fun h => hip1 (σp.injective (h.trans h11.symm))
            have heq : σp = sw2 p := Equiv.ext fun j => by
              by_cases hj0 : j = i0
              · subst hj0; simp [sw2, hσ0_ip, ip]
              · by_cases hj1 : j = i1
                · subst hj1; rw [h11]; simp [sw2, ip, Equiv.swap_apply_of_ne_of_ne h01.symm hip1.symm]
                · by_cases hjp : j = ip
                  · subst hjp; simp [sw2, hpip, ip]
                  · rw [hall j hj0 hj1 hjp]; simp [sw2, ip, Equiv.swap_apply_of_ne_of_ne hj0 hjp]
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
        obtain ⟨q, hq0, hq1, hqp, hσq⟩ := hex_q
        let S : Finset (Fin m) := {i0, i1, ip, q}
        have hScard : S.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, hip0.symm, hq0.symm]),
            Finset.card_insert_of_notMem (by simp [hip1.symm, hq1.symm]),
            Finset.card_pair hqp.symm]
        apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by omega); intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr1
        · rw [hconst']; simp only [diagZeroPrefix, Matrix.of_apply]
          rw [ite_neg (fun h => by rw [h.1] at h; dsimp [i0] at h; omega), map_zero]
        · rcases Finset.mem_insert.mp hr1 with rfl | hr2
          · rw [hconst']; simp only [diagZeroPrefix, Matrix.of_apply]
            rw [ite_neg (fun h => by rw [h.1] at h; dsimp [i1] at h; omega), map_zero]
          · rcases Finset.mem_insert.mp hr2 with rfl | hr3
            · rw [hconst']; simp [diagZeroPrefix, hσip_ne]
            · rw [Finset.mem_singleton.mp hr3, hconst']; simp [diagZeroPrefix, hσq]

/-- General Gaussian-elimination pivot-basis extraction: any subspace `V ⊆ (ι → F)` of dimension
at least `k` admits `k` distinct pivot coordinates `P : Fin k → ι` and `k` dual basis vectors
`E : Fin k → (ι → F)` in `V` with `E a (P b) = if a = b then 1 else 0`. -/
private theorem exists_pivot_basis {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule F (ι → F)) :
    ∀ k : ℕ, k ≤ Module.finrank F V →
      ∃ (P : Fin k → ι) (E : Fin k → (ι → F)),
        Function.Injective P ∧ (∀ a, E a ∈ V) ∧
        ∀ a b : Fin k, E a (P b) = if a = b then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    intro hle; obtain ⟨P', E', hP'_inj, hE'_mem, hE'_diag⟩ := ih (by omega)
    have hex_w : ∃ w ∈ V, w ∉ Submodule.span F (Set.range E') := by
      by_contra hall; push Not at hall
      have hle_sp : V ≤ Submodule.span F (Set.range E') := hall
      have hfin_sp : Module.finrank F (Submodule.span F (Set.range E')) ≤ k := by
        rw [← Fintype.range_linearCombination]
        calc Module.finrank F (LinearMap.range (Fintype.linearCombination F E'))
            ≤ Module.finrank F (Fin k → F) := LinearMap.finrank_range_le _
          _ = k := Module.finrank_fin_fun F
      have := le_trans (Submodule.finrank_mono hle_sp) hfin_sp; omega
    obtain ⟨w, hwV, hw_not⟩ := hex_w; let v : ι → F := w - ∑ j : Fin k, w (P' j) • E' j
    have hvV : v ∈ V := V.sub_mem hwV (V.sum_mem fun j _ => V.smul_mem _ (hE'_mem j))
    have hv_ne : v ≠ 0 := by
      intro h0; have hw_eq : w = ∑ j : Fin k, w (P' j) • E' j := sub_eq_zero.mp h0; apply hw_not; rw [hw_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv_zero : ∀ j : Fin k, v (P' j) = 0 := by
      intro j; simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single j]
      · rw [hE'_diag j j, ite_pos rfl, mul_one, sub_self]
      · intro a _ haj; rw [hE'_diag a j, ite_neg haj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hex_p : ∃ p : ι, v p ≠ 0 := by by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨pNew, hpNew⟩ := hex_p; have hpNew_not : ∀ j : Fin k, pNew ≠ P' j := fun j h => hpNew (h ▸ hv_zero j)
    let eNew : ι → F := (v pNew)⁻¹ • v; have heNew_V : eNew ∈ V := V.smul_mem _ hvV
    let P : Fin (k + 1) → ι := Fin.snoc P' pNew
    let E : Fin (k + 1) → (ι → F) := Fin.snoc (fun j : Fin k => E' j - (E' j pNew) • eNew) eNew
    refine ⟨P, E, ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hEq
      · rfl
      · simp only [P, Fin.snoc_last, Fin.snoc_castSucc] at hEq; exact absurd hEq (hpNew_not b')
      · simp only [P, Fin.snoc_last, Fin.snoc_castSucc] at hEq; exact absurd hEq.symm (hpNew_not a')
      · simp only [P, Fin.snoc_castSucc] at hEq; exact congrArg Fin.castSucc (hP'_inj hEq)
    · intro a
      refine Fin.lastCases (by simp only [E, Fin.snoc_last]; exact heNew_V) (fun a' => ?_) a
      simp only [E, Fin.snoc_castSucc]; exact V.sub_mem (hE'_mem a') (V.smul_mem _ heNew_V)
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · simp [P, E, eNew, inv_mul_cancel₀ hpNew]
      · simp [P, E, eNew, hv_zero b', (Fin.castSucc_ne_last b').symm]
      · simp [P, E, eNew, inv_mul_cancel₀ hpNew, Fin.castSucc_ne_last a']
      · simp only [P, E, Fin.snoc_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eNew,
          hv_zero b', mul_zero, sub_zero, hE'_diag a' b', Fin.castSucc_inj]

/-- Helper: the `2 × 2` permanent of the minor of `A : Matrix (Fin 3) (Fin 3) F` obtained by
deleting row `i` and column `j`. -/
private def subPerm2 {F : Type*} [CommRing F] (A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) : F :=
  A (i + 1) (j + 1) * A (i + 2) (j + 2) + A (i + 1) (j + 2) * A (i + 2) (j + 1)

/-- Helper: the two permutations of `Fin 3` sending `j ↦ i`. -/
private def perm3Fix1 (i j : Fin 3) : Equiv.Perm (Fin 3) :=
  { toFun := fun x => if x = j then i else if x = j + 1 then i + 1 else i + 2
    invFun := fun y => if y = i then j else if y = i + 1 then j + 1 else j + 2
    left_inv := by revert i j; decide
    right_inv := by revert i j; decide }
private def perm3Fix2 (i j : Fin 3) : Equiv.Perm (Fin 3) :=
  { toFun := fun x => if x = j then i else if x = j + 1 then i + 2 else i + 1
    invFun := fun y => if y = i then j else if y = i + 1 then j + 2 else j + 1
    left_inv := by revert i j; decide
    right_inv := by revert i j; decide }
private theorem perm3Fix_spec (i j : Fin 3) :
    perm3Fix1 i j ≠ perm3Fix2 i j ∧
    perm3Fix1 i j j = i ∧ perm3Fix1 i j (j + 1) = i + 1 ∧ perm3Fix1 i j (j + 2) = i + 2 ∧
    perm3Fix2 i j j = i ∧ perm3Fix2 i j (j + 1) = i + 2 ∧ perm3Fix2 i j (j + 2) = i + 1 ∧
    ∀ σ : Equiv.Perm (Fin 3), σ j = i → σ = perm3Fix1 i j ∨ σ = perm3Fix2 i j := by
  revert i j; decide
private theorem fin3_eq_of_ne_ne (a b c x : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  apply Fin.ext; have := a.isLt; have := b.isLt; have := c.isLt; have := x.isLt
  simp only [ne_eq, Fin.ext_iff] at hab hac hbc hxa hxb; omega
private theorem fin3_cases_three (a b c x : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : x = a ∨ x = b ∨ x = c := by
  by_cases h1 : x = a
  · exact Or.inl h1
  · by_cases h2 : x = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (fin3_eq_of_ne_ne a b c x hab hac hbc h1 h2))
private theorem fin3_erase_eq (j : Fin 3) : Finset.univ.erase j = ({j + 1, j + 2} : Finset (Fin 3)) := by
  revert j; decide
private theorem fin3_add_one_ne_two (j : Fin 3) : j + 1 ≠ j + 2 := by
  revert j; decide
private theorem eval_pderiv_permPoly3 {F : Type*} [Field F] (A : Matrix (Fin 3) (Fin 3) F)
    (i j : Fin 3) :
    MvPolynomial.eval (Function.uncurry A) (MvPolynomial.pderiv (i, j) (permPoly F 3)) =
      subPerm2 A i j := by
  classical
  simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      MvPolynomial.eval (Function.uncurry A)
        (MvPolynomial.pderiv (i, j) (∏ k : Fin 3, MvPolynomial.X (σ k, k))) =
      if σ j = i then A (σ (j + 1)) (j + 1) * A (σ (j + 2)) (j + 2) else 0 := by
    intro σ; rw [pderiv_prod, map_sum, Finset.sum_eq_single j]
    · by_cases hσj : σ j = i
      · simp only [MvPolynomial.pderiv_X, hσj, Pi.single_eq_same, mul_one, map_prod, MvPolynomial.eval_X, ↓reduceIte]
        rw [fin3_erase_eq j, Finset.prod_pair (fin3_add_one_ne_two j)]; rfl
      · have hne : (σ j, j) ≠ (i, j) := fun h => hσj (congrArg Prod.fst h); simp [MvPolynomial.pderiv_X, hσj, hne]
    · intro k _ hkj; have hne : (σ k, k) ≠ (i, j) := fun h => hkj (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X, hne]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]; obtain ⟨h12, h10, h11, h12v, h20, h21, h22, hall⟩ := perm3Fix_spec i j
  rw [← Finset.sum_subset (Finset.subset_univ ({perm3Fix1 i j, perm3Fix2 i j} : Finset (Equiv.Perm (Fin 3))))]
  · rw [Finset.sum_pair h12]; simp only [h10, h11, h12v, h20, h21, h22, ↓reduceIte, subPerm2]; ring
  · intro σ _ hnot
    by_cases hσj : σ j = i
    · exfalso; apply hnot
      rcases hall σ hσj with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · simp [hσj]

/-- Any `2 × 2` permanent of a matrix in `SingLocus F (permPoly F 3)` vanishes. -/
private theorem perm2_eq_zero_of_mem_singLocus_perm3 {F : Type*} [Field F]
    {v : Fin 3 × Fin 3 → F} (hv : v ∈ SingLocus F (permPoly F 3))
    {r₀ r₁ c₀ c₁ : Fin 3} (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁) :
    v (r₀, c₀) * v (r₁, c₁) + v (r₀, c₁) * v (r₁, c₀) = 0 := by
  have hex_r : ∃ r₂ : Fin 3, (r₂ + 1 = r₀ ∧ r₂ + 2 = r₁) ∨ (r₂ + 1 = r₁ ∧ r₂ + 2 = r₀) := by
    fin_cases r₀ <;> fin_cases r₁ <;> first | exact absurd rfl hr | decide
  have hex_c : ∃ c₂ : Fin 3, (c₂ + 1 = c₀ ∧ c₂ + 2 = c₁) ∨ (c₂ + 1 = c₁ ∧ c₂ + 2 = c₀) := by
    fin_cases c₀ <;> fin_cases c₁ <;> first | exact absurd rfl hc | decide
  obtain ⟨r₂, hr₂⟩ := hex_r; obtain ⟨c₂, hc₂⟩ := hex_c; have hp := hv.2 (r₂, c₂)
  have hcur : v = Function.uncurry (Matrix.of fun i j => v (i, j)) := by ext ⟨i, j⟩; rfl
  rw [hcur, eval_pderiv_permPoly3] at hp; simp only [subPerm2, Matrix.of_apply] at hp
  rcases hr₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc₂ with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    rw [h1, h2, k1, k2] at hp <;> linear_combination hp

/-- **Unconditional Linear Codimension of `Sing(perm_3)` (`singLocus_perm3_subspace_finrank_le_three`):**
Over every field `F` with `(2 : F) ≠ 0`, every linear subspace `V ⊆ SingLocus F (permPoly F 3)`
has `Module.finrank F V ≤ 3` (hence codimension at least `9 - 3 = 6`). -/
theorem singLocus_perm3_subspace_finrank_le_three {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (V : Submodule F (Fin 3 × Fin 3 → F))
    (hV : ∀ v ∈ V, v ∈ SingLocus F (permPoly F 3)) :
    Module.finrank F V ≤ 3 := by
  classical
  by_contra hgt
  have hge4 : 4 ≤ Module.finrank F V := by omega
  obtain ⟨P, E, hP_inj, hE_mem, hE_diag⟩ := exists_pivot_basis V 4 hge4
  have hpol : ∀ {u w : Fin 3 × Fin 3 → F}, u ∈ V → w ∈ V →
      ∀ {r₀ r₁ c₀ c₁ : Fin 3}, r₀ ≠ r₁ → c₀ ≠ c₁ →
        u (r₀, c₀) * w (r₁, c₁) + w (r₀, c₀) * u (r₁, c₁) +
          u (r₀, c₁) * w (r₁, c₀) + w (r₀, c₁) * u (r₁, c₀) = 0 := by
    intro u w hu hw r₀ r₁ c₀ c₁ hr hc; have h1 := perm2_eq_zero_of_mem_singLocus_perm3 (hV u hu) hr hc
    have h2' := perm2_eq_zero_of_mem_singLocus_perm3 (hV w hw) hr hc
    have h3 := perm2_eq_zero_of_mem_singLocus_perm3 (hV (u + w) (V.add_mem hu hw)) hr hc
    simp only [Pi.add_apply] at h3; linear_combination h3 - h1 - h2'
  have hex_row : ∃ k₀ k₁ : Fin 4, k₀ ≠ k₁ ∧ (P k₀).1 = (P k₁).1 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun k : Fin 4 => (P k).1) := fun a b h => by by_contra hne; exact hall a b hne h
    have hc := Fintype.card_le_of_injective _ hinj; simp at hc
  obtain ⟨k₀, k₁, hk01, hrow01⟩ := hex_row; let r₀ := (P k₀).1; let c₁ := (P k₀).2; let c₂ := (P k₁).2
  have hc12 : c₁ ≠ c₂ := fun h => hk01 (hP_inj (Prod.ext hrow01 h))
  have hex_other : ∃ k₂ : Fin 4, (P k₂).1 ≠ r₀ := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun k : Fin 4 => (P k).2) := fun a b h =>
      hP_inj (Prod.ext ((hall a).trans (hall b).symm) h)
    have hc := Fintype.card_le_of_injective _ hinj; simp at hc
  obtain ⟨k₂, hr1_ne⟩ := hex_other; let r₁ := (P k₂).1; let c := (P k₂).2
  have hk20 : k₂ ≠ k₀ := fun h => hr1_ne (by rw [h])
  have hk21 : k₂ ≠ k₁ := fun h => hr1_ne (by rw [h]; exact hrow01.symm)
  by_cases hc_eq1 : c = c₁
  · have hEq := hpol (hE_mem k₁) (hE_mem k₂) hr1_ne.symm hc12; have hp1 : (r₀, c₁) = P k₀ := Prod.ext rfl rfl
    have hp2 : (r₀, c₂) = P k₁ := Prod.ext hrow01 rfl; have hp3 : (r₁, c₁) = P k₂ := Prod.ext rfl hc_eq1.symm
    rw [hp1, hp2, hp3, hE_diag k₁ k₀, hE_diag k₂ k₀, hE_diag k₁ k₁, hE_diag k₂ k₁,
      hE_diag k₁ k₂, hE_diag k₂ k₂] at hEq
    simp [hk01.symm, hk20, hk21, hk21.symm] at hEq
  · by_cases hc_eq2 : c = c₂
    · have hEq := hpol (hE_mem k₀) (hE_mem k₂) hr1_ne.symm hc12; have hp1 : (r₀, c₁) = P k₀ := Prod.ext rfl rfl
      have hp2 : (r₀, c₂) = P k₁ := Prod.ext hrow01 rfl; have hp3 : (r₁, c₂) = P k₂ := Prod.ext rfl hc_eq2.symm
      rw [hp1, hp2, hp3, hE_diag k₀ k₀, hE_diag k₂ k₀, hE_diag k₀ k₁, hE_diag k₂ k₁,
        hE_diag k₀ k₂, hE_diag k₂ k₂] at hEq
      simp [hk01, hk20, hk20.symm, hk21] at hEq
    · -- Case 2: knight-row-pair `c ≠ c₁ ∧ c ≠ c₂`.
      have hp0 : (r₀, c₁) = P k₀ := Prod.ext rfl rfl; have hp1 : (r₀, c₂) = P k₁ := Prod.ext hrow01 rfl
      have hp2 : (r₁, c) = P k₂ := Prod.ext rfl rfl; have hE0_0 : E k₀ (r₀, c₁) = 1 := by rw [hp0, hE_diag]; simp
      have hE0_1 : E k₀ (r₀, c₂) = 0 := by rw [hp1, hE_diag]; simp [hk01]
      have hE0_2 : E k₀ (r₁, c) = 0 := by rw [hp2, hE_diag]; simp [hk20.symm]
      have hE1_0 : E k₁ (r₀, c₁) = 0 := by rw [hp0, hE_diag]; simp [hk01.symm]
      have hE1_1 : E k₁ (r₀, c₂) = 1 := by rw [hp1, hE_diag]; simp
      have hE1_2 : E k₁ (r₁, c) = 0 := by rw [hp2, hE_diag]; simp [hk21.symm]
      have hE2_0 : E k₂ (r₀, c₁) = 0 := by rw [hp0, hE_diag]; simp [hk20]
      have hE2_1 : E k₂ (r₀, c₂) = 0 := by rw [hp1, hE_diag]; simp [hk21]
      have hE2_2 : E k₂ (r₁, c) = 1 := by rw [hp2, hE_diag]; simp
      have eq1 : E k₀ (r₁, c₂) = 0 := by
        have h := perm2_eq_zero_of_mem_singLocus_perm3 (hV _ (hE_mem k₀)) hr1_ne.symm hc12
        rw [hE0_0, hE0_1] at h; linear_combination h
      have eq2 : E k₁ (r₁, c₁) = 0 := by
        have h := perm2_eq_zero_of_mem_singLocus_perm3 (hV _ (hE_mem k₁)) hr1_ne.symm hc12
        rw [hE1_0, hE1_1] at h; linear_combination h
      have eq3 : E k₂ (r₀, c) * E k₂ (r₁, c₁) = 0 := by
        have h := perm2_eq_zero_of_mem_singLocus_perm3 (hV _ (hE_mem k₂)) hr1_ne.symm (Ne.symm hc_eq1)
        rw [hE2_0, hE2_2] at h; linear_combination h
      have eq4 : E k₂ (r₀, c) * E k₂ (r₁, c₂) = 0 := by
        have h := perm2_eq_zero_of_mem_singLocus_perm3 (hV _ (hE_mem k₂)) hr1_ne.symm (Ne.symm hc_eq2)
        rw [hE2_1, hE2_2] at h; linear_combination h
      have eq5 : E k₀ (r₁, c₁) + E k₁ (r₁, c₂) = 0 := by
        have h := hpol (hE_mem k₀) (hE_mem k₁) hr1_ne.symm hc12
        rw [hE0_0, hE0_1, hE1_0, hE1_1, eq1, eq2] at h; linear_combination h
      have eq6 : 1 + E k₀ (r₀, c) * E k₂ (r₁, c₁) + E k₂ (r₀, c) * E k₀ (r₁, c₁) = 0 := by
        have h := hpol (hE_mem k₀) (hE_mem k₂) hr1_ne.symm (Ne.symm hc_eq1)
        rw [hE0_0, hE0_2, hE2_0, hE2_2] at h; linear_combination h
      have eq7 : 1 + E k₁ (r₀, c) * E k₂ (r₁, c₂) + E k₂ (r₀, c) * E k₁ (r₁, c₂) = 0 := by
        have h := hpol (hE_mem k₁) (hE_mem k₂) hr1_ne.symm (Ne.symm hc_eq2)
        rw [hE1_1, hE1_2, hE2_1, hE2_2] at h; linear_combination h
      have eq8 : E k₁ (r₀, c) * E k₂ (r₁, c₁) = 0 := by
        have h := hpol (hE_mem k₁) (hE_mem k₂) hr1_ne.symm (Ne.symm hc_eq1)
        rw [hE1_0, hE1_2, hE2_0, hE2_2, eq2] at h; linear_combination h
      by_cases hc2_zero : E k₂ (r₀, c) = 0
      · rw [hc2_zero, zero_mul, add_zero] at eq6 eq7
        have ha2_ne : E k₂ (r₁, c₁) ≠ 0 := fun h => by rw [h, mul_zero, add_zero] at eq6; exact one_ne_zero eq6
        have hc1'_zero : E k₁ (r₀, c) = 0 := (mul_eq_zero.mp eq8).resolve_right ha2_ne
        rw [hc1'_zero, zero_mul, add_zero] at eq7; exact one_ne_zero eq7
      · have ha2 : E k₂ (r₁, c₁) = 0 := (mul_eq_zero.mp eq3).resolve_left hc2_zero
        have hb2 : E k₂ (r₁, c₂) = 0 := (mul_eq_zero.mp eq4).resolve_left hc2_zero
        rw [ha2, mul_zero, add_zero] at eq6; rw [hb2, mul_zero, add_zero] at eq7
        exact h2 (by linear_combination eq6 + eq7 - E k₂ (r₀, c) * eq5)

/-- Combinatorial isolation lemma on `Fin 3 × Fin 3`: for any two distinct cells `p₁ ≠ p₂`, there
is a permutation `σ ∈ S_3` avoiding `{p₁, p₂}` such that NO other permutation `τ ≠ σ` has its graph
contained in `graph(σ) ∪ {p₁, p₂}`. -/
private theorem exists_isolated_perm_avoiding_two (p₁ p₂ : Fin 3 × Fin 3) (hne : p₁ ≠ p₂) :
    ∃ σ : Equiv.Perm (Fin 3),
      σ p₁.1 ≠ p₁.2 ∧ σ p₂.1 ≠ p₂.2 ∧
      ∀ τ : Equiv.Perm (Fin 3), τ ≠ σ → ∃ i : Fin 3, τ i ≠ σ i ∧ (i, τ i) ≠ p₁ ∧ (i, τ i) ≠ p₂ := by
  have hex3 : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := fun a b => by fin_cases a <;> fin_cases b <;> decide
  have hex_perm : ∀ (r₁ r₂ c₁ c₂ : Fin 3), r₁ ≠ r₂ → c₁ ≠ c₂ →
      ∃ σ : Equiv.Perm (Fin 3), σ r₁ = c₁ ∧ σ r₂ = c₂ := fun r₁ r₂ c₁ c₂ hr hc => by
    obtain ⟨r₃, hr31, hr32⟩ := hex3 r₁ r₂; obtain ⟨c₃, hc31, hc32⟩ := hex3 c₁ c₂
    refine ⟨{
      toFun := fun x => if x = r₁ then c₁ else if x = r₂ then c₂ else c₃
      invFun := fun y => if y = c₁ then r₁ else if y = c₂ then r₂ else r₃
      left_inv := fun x => by
        by_cases h1 : x = r₁
        · subst h1; simp
        · by_cases h2 : x = r₂
          · subst h2; simp [hr.symm, hc.symm]
          · have h3 : x = r₃ := by
              fin_cases x <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> simp_all
            subst h3; simp [h1, h2, hc31, hc32]
      right_inv := fun y => by
        by_cases h1 : y = c₁
        · subst h1; simp
        · by_cases h2 : y = c₂
          · subst h2; simp [hc.symm, hr.symm]
          · have h3 : y = c₃ := by
              fin_cases y <;> fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp_all
            subst h3; simp [h1, h2, hr31, hr32]
    }, by simp, by simp [hr.symm]⟩
  rcases p₁ with ⟨r₁, c₁⟩
  rcases p₂ with ⟨r₂, c₂⟩
  by_cases hrow : r₁ = r₂
  · obtain ⟨c₃, hc31, hc32⟩ := hex3 c₁ c₂; obtain ⟨r₂', hr2, _⟩ := hex3 r₁ r₁; obtain ⟨c₄, hc43, _⟩ := hex3 c₃ c₃
    obtain ⟨σ, hσ1, _⟩ := hex_perm r₁ r₂' c₃ c₄ hr2.symm hc43.symm
    refine ⟨σ, hσ1 ▸ hc31, hrow ▸ (hσ1 ▸ hc32), fun τ hτ => ?_⟩
    by_contra hall; push Not at hall
    have hsub : ∀ i : Fin 3, τ i ≠ σ i → i = r₁ := fun i hi => by
      by_cases h1 : (i, τ i) = (r₁, c₁)
      · exact congrArg Prod.fst h1
      · exact (congrArg Prod.fst (hall i hi h1)).trans hrow.symm
    have hex1 : ∃ i, τ i ≠ σ i := by by_contra h; push Not at h; exact hτ (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex1; have hi_eq := hsub i hi
    have hother : ∀ j : Fin 3, j ≠ i → τ j = σ j := fun j hj => by
      by_contra hne'; exact hj ((hsub j hne').trans hi_eq.symm)
    have hsurj : τ i = σ i := by
      have hne_all : ∀ j : Fin 3, j ≠ i → τ i ≠ σ j := fun j hj h =>
        hj (τ.injective (h.trans (hother j hj).symm)).symm
      have hs : σ.symm (τ i) = i := by
        by_contra hne_s
        exact hne_all (σ.symm (τ i)) hne_s (Equiv.apply_symm_apply σ (τ i)).symm
      calc τ i = σ (σ.symm (τ i)) := (Equiv.apply_symm_apply σ (τ i)).symm
        _ = σ i := congrArg σ hs
    exact hi hsurj
  · by_cases hcol : c₁ = c₂
    · obtain ⟨r₃, hr31, hr32⟩ := hex3 r₁ r₂; obtain ⟨c₂', hc2, _⟩ := hex3 c₁ c₁
      obtain ⟨σ, hσ3, _⟩ := hex_perm r₃ r₁ c₁ c₂' hr31 hc2.symm
      refine ⟨σ, fun h => hr31 (σ.injective (hσ3.trans h.symm)),
        fun h => hr32 (σ.injective (hσ3.trans (hcol.symm ▸ h).symm)), fun τ hτ => ?_⟩
      by_contra hall; push Not at hall
      have hsub : ∀ i : Fin 3, τ i ≠ σ i → τ i = c₁ := fun i hi => by
        by_cases h1 : (i, τ i) = (r₁, c₁)
        · exact congrArg Prod.snd h1
        · exact (congrArg Prod.snd (hall i hi h1)).trans hcol.symm
      have hex1 : ∃ i, τ i ≠ σ i := by by_contra h; push Not at h; exact hτ (Equiv.ext h)
      obtain ⟨i, hi⟩ := hex1; have hti : τ i = c₁ := hsub i hi
      have hother : ∀ j : Fin 3, j ≠ i → τ j = σ j := fun j hj => by
        by_contra hne'; exact hj (τ.injective ((hsub j hne').trans hti.symm))
      have hsurj : τ i = σ i := by
        have hne_all : ∀ j : Fin 3, j ≠ i → τ i ≠ σ j := fun j hj h =>
          hj (τ.injective (h.trans (hother j hj).symm)).symm
        have hs : σ.symm (τ i) = i := by
          by_contra hne_s
          exact hne_all (σ.symm (τ i)) hne_s (Equiv.apply_symm_apply σ (τ i)).symm
        calc τ i = σ (σ.symm (τ i)) := (Equiv.apply_symm_apply σ (τ i)).symm
          _ = σ i := congrArg σ hs
      exact hi hsurj
    · obtain ⟨c₃, hc31, hc32⟩ := hex3 c₁ c₂; obtain ⟨σ, hσ1, hσ2⟩ := hex_perm r₁ r₂ c₃ c₁ hrow hc31
      refine ⟨σ, hσ1 ▸ hc31, hσ2 ▸ hcol, fun τ hτ => ?_⟩
      by_contra hall; push Not at hall
      obtain ⟨r₃, hr31, hr32⟩ := hex3 r₁ r₂
      have hσ3 : σ r₃ = c₂ :=
        fin3_eq_of_ne_ne c₃ c₁ c₂ (σ r₃) hc31 hc32 hcol
          (fun h => hr31 (σ.injective (h.trans hσ1.symm)))
          (fun h => hr32 (σ.injective (h.trans hσ2.symm)))
      have hτ3 : τ r₃ = σ r₃ := by
        by_contra hne3
        have h1 : (r₃, τ r₃) ≠ (r₁, c₁) := fun h => hr31 (congrArg Prod.fst h)
        have h2 : (r₃, τ r₃) ≠ (r₂, c₂) := fun h => hr32 (congrArg Prod.fst h); exact h2 (hall r₃ hne3 h1)
      have hτ2 : τ r₂ = σ r₂ := by
        by_contra hne2
        have h1 : (r₂, τ r₂) ≠ (r₁, c₁) := fun h => hrow (congrArg Prod.fst h).symm; have h2 := hall r₂ hne2 h1
        have hτ2_eq : τ r₂ = c₂ := congrArg Prod.snd h2; exact hr32 (τ.injective ((hτ3.trans hσ3).trans hτ2_eq.symm))
      have hτ1 : τ r₁ = σ r₁ := by
        by_contra hne1
        have h2 : (r₁, τ r₁) ≠ (r₂, c₂) := fun h => hrow (congrArg Prod.fst h)
        have h1 : (r₁, τ r₁) = (r₁, c₁) := by by_contra h1ne; exact h2 (hall r₁ hne1 h1ne)
        have hτ1_eq : τ r₁ = c₁ := congrArg Prod.snd h1; exact hrow (τ.injective (hτ1_eq.trans (hτ2.trans hσ2).symm))
      apply hτ; refine Equiv.ext fun x => ?_
      rcases fin3_cases_three r₁ r₂ r₃ x hrow hr31.symm hr32.symm with rfl | rfl | rfl
      · exact hτ1
      · exact hτ2
      · exact hτ3

/-- **Unconditional Codimension-2 Non-Vanishing of `perm_3` (`exists_matrix_perm3_eq_one_in_ker2`):**
Over EVERY field `F` (characteristic-free), for any two linear forms `ℓ₁, ℓ₂ : (Fin 3 × Fin 3 → F) →ₗ[F] F`,
there exists a `3 × 3` matrix `A` in `ker ℓ₁ ∩ ker ℓ₂` with `Matrix.permanent A = 1`. -/
theorem exists_matrix_perm3_eq_one_in_ker2 {F : Type*} [Field F]
    (ℓ₁ ℓ₂ : (Fin 3 × Fin 3 → F) →ₗ[F] F) :
    ∃ A : Matrix (Fin 3) (Fin 3) F,
      ℓ₁ (Function.uncurry A) = 0 ∧ ℓ₂ (Function.uncurry A) = 0 ∧ Matrix.permanent A = 1 := by
  classical
  let L : (Fin 3 × Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun v i => if i = 0 then ℓ₁ v else ℓ₂ v
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let kerL := LinearMap.ker L
  have hmem_ker : ∀ A : Matrix (Fin 3) (Fin 3) F,
      Function.uncurry A ∈ kerL → ℓ₁ (Function.uncurry A) = 0 ∧ ℓ₂ (Function.uncurry A) = 0 := by
    intro A hA; rw [LinearMap.mem_ker] at hA
    exact ⟨by simpa [L] using congrFun hA 0, by simpa [L] using congrFun hA 1⟩
  let colVec : (Fin 3 × Fin 3) → (Fin 2 → F) := fun p => L (Pi.single p 1)
  have hL_eq : ∀ v : Fin 3 × Fin 3 → F, L v = ∑ p : Fin 3 × Fin 3, v p • colVec p := by
    intro v
    have hv : v = ∑ p : Fin 3 × Fin 3, v p • Pi.single p (1 : F) := by
      ext q; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Pi.single_eq_of_ne (Ne.symm hpq)]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    conv_lhs => rw [hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ => by simp [colVec]
  by_cases hall0 : ∀ p : Fin 3 × Fin 3, colVec p = 0
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact (hmem_ker 1 (by rw [LinearMap.mem_ker, hL_eq]; simp [hall0])).1
    · exact (hmem_ker 1 (by rw [LinearMap.mem_ker, hL_eq]; simp [hall0])).2
    · rw [Matrix.permanent, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
      · exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq i
      · intro σ _ hσ; have hex : ∃ i, σ i ≠ i := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
        obtain ⟨i, hi⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hall0; obtain ⟨p₁, hp1⟩ := hall0
    by_cases hspan1 : ∀ q : Fin 3 × Fin 3, ∃ c : F, colVec q = c • colVec p₁
    · -- Rank 1: pick `p₂ ≠ p₁` and isolate `σ` on column-to-row pairs `(σ j, j)` avoiding `{p₁, p₂}`.
      have hex_p2 : ∃ p₂ : Fin 3 × Fin 3, p₂ ≠ p₁ := ⟨((p₁.1 + 1), p₁.2), fun h => by
        have h1 : p₁.1 + 1 = p₁.1 := congrArg Prod.fst h
        generalize p₁.1 = a at h1; fin_cases a <;> simp at h1⟩
      obtain ⟨p₂, hp2_ne⟩ := hex_p2
      obtain ⟨σ, hσ1, _, hiso⟩ := exists_isolated_perm_avoiding_two p₁.swap p₂.swap
        (fun h => hp2_ne (Prod.swap_injective h).symm)
      simp only [Prod.fst_swap, Prod.snd_swap] at hσ1
      choose cOf hcOf using hspan1
      let α : F := -(∑ j : Fin 3, cOf (σ j, j))
      let A : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => if i = σ j then 1 else if (i, j) = p₁ then α else 0
      have hA_ker : Function.uncurry A ∈ kerL := by
        rw [LinearMap.mem_ker, hL_eq]
        have hsum : (∑ p : Fin 3 × Fin 3, Function.uncurry A p • colVec p) =
            (∑ j : Fin 3, colVec (σ j, j)) + α • colVec p₁ := by
          let S : Finset (Fin 3 × Fin 3) := insert p₁ (Finset.univ.image fun j : Fin 3 => (σ j, j))
          have hp1_not : p₁ ∉ Finset.univ.image (fun j : Fin 3 => (σ j, j)) := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro j hEq; exact hσ1 ((congrArg Prod.snd hEq) ▸ (congrArg Prod.fst hEq))
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [Finset.sum_insert hp1_not, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h), add_comm]; congr 1
            · refine Finset.sum_congr rfl fun j _ => by simp [Function.uncurry, A]
            · simp [Function.uncurry, A, hσ1.symm]
          · intro ⟨i, j⟩ _ hnot
            have hi1 : i ≠ σ j := fun h => hnot (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Prod.ext h.symm rfl⟩))
            have hjp : (i, j) ≠ p₁ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
            simp [Function.uncurry, A, hi1, hjp]
        rw [hsum]
        have hc_sum : (∑ j : Fin 3, colVec (σ j, j)) = (∑ j : Fin 3, cOf (σ j, j)) • colVec p₁ := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => hcOf (σ j, j)
        rw [hc_sum, ← add_smul]; simp [α]
      refine ⟨A, (hmem_ker A hA_ker).1, (hmem_ker A hA_ker).2, ?_⟩
      rw [Matrix.permanent, Finset.sum_eq_single σ]
      · exact Finset.prod_eq_one fun j _ => by simp [A]
      · intro τ _ hτ; obtain ⟨j, hj_ne, hj1, _⟩ := hiso τ hτ
        have hj1' : (τ j, j) ≠ p₁ := fun h => hj1 (by simpa [Prod.swap] using congrArg Prod.swap h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj_ne, hj1'])
      · intro hm; exact absurd (Finset.mem_univ σ) hm
    · -- Rank 2: `colVec p₁` and `colVec p₂` form a basis of `Fin 2 → F`!
      push Not at hspan1; obtain ⟨p₂, hp2⟩ := hspan1; have hp12 : p₁ ≠ p₂ := fun h => hp2 1 (by rw [h, one_smul])
      let B : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r c => if c = 0 then colVec p₁ r else colVec p₂ r
      have hB_det : B.det ≠ 0 := by
        rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
        intro h0
        by_cases h10 : colVec p₁ 0 = 0
        · have h11 : colVec p₁ 1 ≠ 0 := fun h => hp1 (by ext r; fin_cases r <;> assumption)
          rw [h10, zero_mul, zero_sub, neg_eq_zero] at h0
          have h20 : colVec p₂ 0 = 0 := (mul_eq_zero.mp h0).resolve_right h11
          refine hp2 (colVec p₂ 1 / colVec p₁ 1) ?_
          ext r; fin_cases r <;> simp [h10, h20, div_mul_cancel₀ _ h11]
        · refine hp2 (colVec p₂ 0 / colVec p₁ 0) ?_
          ext r; fin_cases r
          · simp [div_mul_cancel₀ _ h10]
          · change colVec p₂ 1 = (colVec p₂ 0 / colVec p₁ 0) * colVec p₁ 1
            exact mul_left_cancel₀ h10 (by
              have : colVec p₁ 0 * (colVec p₂ 0 / colVec p₁ 0 * colVec p₁ 1) =
                  colVec p₂ 0 * colVec p₁ 1 := by
                rw [← mul_assoc, mul_div_cancel₀ _ h10]
              rw [this]; linear_combination h0)
      obtain ⟨σ, hσ1, hσ2, hiso⟩ := exists_isolated_perm_avoiding_two p₁.swap p₂.swap
        (fun h => hp12 (Prod.swap_injective h))
      simp only [Prod.fst_swap, Prod.snd_swap] at hσ1 hσ2; let rhs : Fin 2 → F := -(∑ j : Fin 3, colVec (σ j, j))
      let sol : Fin 2 → F := B⁻¹ *ᵥ rhs
      have hBsol : B *ᵥ sol = rhs := by
        simp only [sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det),
          Matrix.one_mulVec]
      let A : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j =>
        if i = σ j then 1 else if (i, j) = p₁ then sol 0 else if (i, j) = p₂ then sol 1 else 0
      have hA_ker : Function.uncurry A ∈ kerL := by
        rw [LinearMap.mem_ker, hL_eq]; let S0 : Finset (Fin 3 × Fin 3) := Finset.univ.image fun j : Fin 3 => (σ j, j)
        have hp1_not : p₁ ∉ S0 := by
          simp only [S0, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j hEq; exact hσ1 ((congrArg Prod.snd hEq) ▸ (congrArg Prod.fst hEq))
        have hp2_not : p₂ ∉ S0 := by
          simp only [S0, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j hEq; exact hσ2 ((congrArg Prod.snd hEq) ▸ (congrArg Prod.fst hEq))
        let S : Finset (Fin 3 × Fin 3) := insert p₁ (insert p₂ S0); rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [Finset.sum_insert (by simp [hp12, hp1_not]), Finset.sum_insert hp2_not,
            Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
          have h1v : Function.uncurry A p₁ = sol 0 := by simp [Function.uncurry, A, hσ1.symm]
          have h2v : Function.uncurry A p₂ = sol 1 := by simp [Function.uncurry, A, hσ2.symm, hp12.symm]
          have hS0v : (∑ j : Fin 3, Function.uncurry A (σ j, j) • colVec (σ j, j)) =
              ∑ j : Fin 3, colVec (σ j, j) :=
            Finset.sum_congr rfl fun j _ => by simp [Function.uncurry, A]
          rw [h1v, h2v, hS0v]; ext r; have hr := congrFun hBsol r
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, Matrix.of_apply, ↓reduceIte,
            Fin.one_eq_zero_iff, Nat.succ_ne_self, rhs, Pi.neg_apply, Finset.sum_apply] at hr
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]; linear_combination hr
        · intro ⟨i, j⟩ _ hnot
          have hi : i ≠ σ j := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Prod.ext h.symm rfl⟩)))
          have h1 : (i, j) ≠ p₁ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
          have h2 : (i, j) ≠ p₂ := fun h => hnot (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
          simp [Function.uncurry, A, hi, h1, h2]
      refine ⟨A, (hmem_ker A hA_ker).1, (hmem_ker A hA_ker).2, ?_⟩
      rw [Matrix.permanent, Finset.sum_eq_single σ]
      · exact Finset.prod_eq_one fun j _ => by simp [A]
      · intro τ _ hτ; obtain ⟨j, hj_ne, hj1, hj2⟩ := hiso τ hτ
        have hj1' : (τ j, j) ≠ p₁ := fun h => hj1 (by simpa [Prod.swap] using congrArg Prod.swap h)
        have hj2' : (τ j, j) ≠ p₂ := fun h => hj2 (by simpa [Prod.swap] using congrArg Prod.swap h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj_ne, hj1', hj2'])
      · intro hm; exact absurd (Finset.mem_univ σ) hm

/-- Helper: the unique permutation of `Fin 3` sending `i ↦ j` and `k ↦ l` (for `i ≠ k, j ≠ l`). -/
private def perm3Two (i k j l : Fin 3) : Equiv.Perm (Fin 3) :=
  if h : i ≠ k ∧ j ≠ l then
    { toFun := fun x => if x = i then j else if x = k then l else 3 - j - l
      invFun := fun y => if y = j then i else if y = l then k else 3 - i - k
      left_inv := by revert i k j l h; decide
      right_inv := by revert i k j l h; decide }
  else 1
private theorem perm3Two_spec (i k j l : Fin 3) (hik : i ≠ k) (hjl : j ≠ l) :
    perm3Two i k j l i = j ∧ perm3Two i k j l k = l ∧
    perm3Two i k j l (3 - i - k) = 3 - j - l ∧
    (Finset.univ.erase i).erase k = ({3 - i - k} : Finset (Fin 3)) ∧
    ∀ σ : Equiv.Perm (Fin 3), σ i = j → σ k = l → σ = perm3Two i k j l := by
  revert i k j l hik hjl; decide
private def H8_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, -2, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 1, 0, 0], ![-2, 1, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 1],
    ![1, 0, 0, 0, 0, 0, 1, 0],
    ![1, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0]]
private def inv16_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, -4, 0, 4, 4, 0, -4], ![0, 0, 4, 0, -4, 12, 0, -12], ![-4, 4, 0, 0, 0, 0, 4, -4],
    ![0, 0, 0, 0, 0, 0, 0, 16],
    ![4, -4, 0, 0, 0, 0, 12, 4],
    ![4, 12, 0, 0, 0, 0, -4, -12],
    ![0, 0, 4, 0, 12, -4, 0, 4],
    ![-4, -12, -4, 16, 4, -12, 4, 24]]
private theorem H8_Z_mul_inv16_Z : H8_Z * inv16_Z = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide
private def A3_Z : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 1], ![0, 1, 1], ![1, 1, -2]]
private def idx8_perm3 : Fin 8 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
private theorem H8_Z_entry_eq (a b : Fin 8) :
    (if (idx8_perm3 a).1 = (idx8_perm3 b).1 ∨ (idx8_perm3 a).2 = (idx8_perm3 b).2 then 0
      else A3_Z (3 - (idx8_perm3 a).1 - (idx8_perm3 b).1)
                (3 - (idx8_perm3 a).2 - (idx8_perm3 b).2)) = H8_Z a b := by
  fin_cases a <;> fin_cases b <;> rfl
private theorem A3_Z_perm_zero : Matrix.permanent A3_Z = 0 := by decide

/-- **No Size-3 Determinantal Representation of `perm_3` (`perm3_not_hasDetRep_three`):**
Over every field `F` with `(2 : F) ≠ 0`, `¬ HasDetRep F (permPoly F 3) 3`. Proved directly via
the explicit `perm_3`-root `A3 = ![![1, 0, 1], ![0, 1, 1], ![1, 1, -2]]`, whose `8 × 8` Hessian
submatrix has exact inverse `(16 : F)⁻¹ • inv16` (rank `≥ 8 > 2 * 3 = 6`). -/
theorem perm3_not_hasDetRep_three {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ HasDetRep F (permPoly F 3) 3 := by
  rintro ⟨rep⟩; let A3 : Matrix (Fin 3) (Fin 3) F := A3_Z.map (Int.castRingHom F)
  have hperm0 : MvPolynomial.eval (Function.uncurry A3) (permPoly F 3) = 0 := by
    rw [eval_permPoly, show Matrix.permanent A3 = (Int.castRingHom F) (Matrix.permanent A3_Z) by
      simp [A3, Matrix.permanent, map_sum, map_prod]]
    rw [A3_Z_perm_zero, map_zero]
  have hbound := two_mul_ge_hessian_rank_of_affineDetRep rep (Function.uncurry A3) hperm0
  let H := formalHessian (permPoly F 3) (Function.uncurry A3)
  let H8 : Matrix (Fin 8) (Fin 8) F := Matrix.of fun a b => H (idx8_perm3 a) (idx8_perm3 b)
  let H8_lit : Matrix (Fin 8) (Fin 8) F := H8_Z.map (Int.castRingHom F)
  let inv16 : Matrix (Fin 8) (Fin 8) F := inv16_Z.map (Int.castRingHom F)
  have hH_entry : ∀ (p q : Fin 3 × Fin 3),
      H p q = if p.1 = q.1 ∨ p.2 = q.2 then 0
        else A3 (3 - p.1 - q.1) (3 - p.2 - q.2) := by
    rintro ⟨i, j⟩ ⟨k, l⟩; simp only [H, formalHessian_permPoly_apply]
    by_cases hrc : i = k ∨ j = l
    · rw [ite_pos hrc]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [ite_neg]; rintro ⟨h1, h2, h3⟩
      rcases hrc with rfl | rfl
      · exact h3 rfl
      · exact h3 (σ.injective (h1.trans h2.symm))
    · push Not at hrc; rw [ite_neg (by tauto)]
      obtain ⟨h01, h02, h03, herase, huniq⟩ := perm3Two_spec i k j l hrc.1 hrc.2
      rw [Finset.sum_eq_single (perm3Two i k j l)]
      · rw [ite_pos ⟨h01, h02, hrc.1⟩, herase, Finset.prod_singleton, h03]
      · intro σ _ hσ
        refine ite_neg ?_
        rintro ⟨h1, h2, _⟩; exact hσ (huniq σ h1 h2)
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hH8_eq : H8 = H8_lit := by
    ext a b; simp only [H8, H8_lit, Matrix.of_apply, Matrix.map_apply, hH_entry, A3]; rw [← H8_Z_entry_eq a b]
    split_ifs <;> simp
  have hmul16 : H8_lit * inv16 = (16 : F) • (1 : Matrix (Fin 8) (Fin 8) F) := by
    ext a b; have hab := congrArg (Int.castRingHom F) (congrFun (congrFun H8_Z_mul_inv16_Z a) b)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sum,
      map_mul, apply_ite (Int.castRingHom F), map_one, map_zero, map_ofNat] at hab
    simpa [H8_lit, inv16, Matrix.mul_apply, Matrix.one_apply] using hab
  have h16_ne : (16 : F) ≠ 0 := by
    have hpow : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [hpow]; exact pow_ne_zero 4 h2
  have hH8_inv : H8 * ((16 : F)⁻¹ • inv16) = 1 := by
    rw [hH8_eq, Matrix.mul_smul, hmul16, smul_smul, inv_mul_cancel₀ h16_ne, one_smul]
  have hH8_rank : H8.rank = 8 := by
    have hsurj : Function.Surjective H8.mulVecLin := fun v =>
      ⟨((16 : F)⁻¹ • inv16) *ᵥ v, by
        change H8 *ᵥ (((16 : F)⁻¹ • inv16) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hH8_inv, Matrix.one_mulVec]⟩
    change Module.finrank F (LinearMap.range H8.mulVecLin) = 8
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  let P : Matrix (Fin 8) (Fin 3 × Fin 3) F := Matrix.of fun a p => if idx8_perm3 a = p then 1 else 0
  have hH8_fac : H8 = P * H * Pᵀ := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, H8]
    rw [Finset.sum_eq_single (idx8_perm3 b)]
    · rw [ite_pos rfl, mul_one, Finset.sum_eq_single (idx8_perm3 a)]
      · rw [ite_pos rfl, one_mul]
      · intro p _ hp; rw [ite_neg (Ne.symm hp), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q _ hq; rw [ite_neg (Ne.symm hq), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrank_le : H8.rank ≤ H.rank := by
    rw [hH8_fac]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  change H.rank ≤ 2 * 3 at hbound; omega

/-- **Alper–Bogart–Velasco Corollary 1.4 (Unconditional Exact `dc_F(perm_3) = 7`):**
Over EVERY field `F` with `(2 : F) ≠ 0`, `permPoly F 3` has exact determinantal complexity `7`:
1. Upper bound: `HasDetRep F (permPoly F 3) 7` (from Grenet's `2^3 - 1 = 7` matrix), and
2. Lower bound (100% unconditional, zero axioms, zero `PullbackCodimBound` needed):
   `∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m`. -/
theorem abv_cor1_4_perm3_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    HasDetRep F (permPoly F 3) 7 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m := by
  refine ⟨by simpa using grenet_hasDetRep F (m := 3) (by omega), ?_⟩
  rintro m ⟨rep⟩; have hhom : (permPoly F 3).IsHomogeneous 3 := permPoly_isHomogeneous F 3
  have hf_ne : permPoly F 3 ≠ 0 := fun h0 => by
    have h1 := congrArg (MvPolynomial.eval (Function.uncurry (1 : Matrix (Fin 3) (Fin 3) F))) h0
    rw [eval_permPoly, map_zero] at h1
    have hp1 : Matrix.permanent (1 : Matrix (Fin 3) (Fin 3) F) = 1 := by
      rw [Matrix.permanent, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
      · exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq i
      · intro σ _ hσ; have hex : ∃ i, σ i ≠ i := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
        obtain ⟨i, hi⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hp1] at h1; exact one_ne_zero h1
  have hf0 : MvPolynomial.eval 0 (permPoly F 3) = 0 := eval_zero_of_isHomogeneous hhom (by omega)
  obtain ⟨rep', hconst', hr_lt⟩ := normalize_affineDetRep_constPart rep hf0; set r := rep.constPart.rank
  have hcor_le : m - r ≤ 3 := affineDetRep_corank_le_deg hhom hf_ne rep' hconst'
  have hcor_pos : 1 ≤ m - r := by omega
  by_cases hs1 : m - r = 1
  · have hreg : rep.constPart.rank + 1 = m := by omega
    obtain ⟨K, hK_sing, hcard_le⟩ := abv_thm1_2_regular hhom (by omega) rep hreg
    have hK_dim : Module.finrank F K ≤ 3 := singLocus_perm3_subspace_finrank_le_three h2 K hK_sing
    have h9 : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
    rw [h9] at hcard_le; omega
  · by_cases hs2 : m - r = 2
    · exfalso; have hm2 : 2 ≤ m := by omega
      have hr_eq : r = m - 2 := by omega
      rw [hr_eq] at hconst'; obtain ⟨rep2, _, _, _, hf_eq⟩ := affineDetRep_corank2_cubic_decomp hm2 hhom rep' hconst'
      obtain ⟨A, h1, h2', hperm1⟩ := exists_matrix_perm3_eq_one_in_ker2
        (rep2.linForm ⟨0, by omega⟩ ⟨1, by omega⟩) (rep2.linForm ⟨1, by omega⟩ ⟨1, by omega⟩)
      have hev := congrArg (MvPolynomial.eval (Function.uncurry A)) hf_eq; rw [eval_permPoly, hperm1] at hev
      simp only [map_sum, map_mul, map_sub, AffineDetRep.eval_linPoly, h1, h2', zero_mul, sub_self,
        mul_zero, Finset.sum_const_zero] at hev
      exact one_ne_zero hev
    · exfalso; have hs3 : m - r = 3 := by omega
      obtain ⟨rep3, _⟩ := affineDetRep_corank_eq_deg_hasDetRep hhom rep' hconst' hs3 (by omega)
      exact perm3_not_hasDetRep_three h2 ⟨rep3⟩

/-- **Alper–Bogart–Velasco Remark 1.5 (`abv_remark1_5_sing_perm_codim_le_two_mul`):**
For every `n ≥ 2` and every field `F`, the linear subspace `K ⊆ M_n(F)` of matrices whose first two
columns vanish lies inside `SingLocus F (permPoly F n)` and has `Module.finrank F K = n ^ 2 - 2 * n`
(codimension `2 * n`), showing that the singular-locus bound cannot exceed `2 * n + 1`. -/
theorem abv_remark1_5_sing_perm_codim_le_two_mul {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : Submodule F (Fin n × Fin n → F),
      (∀ x ∈ K, x ∈ SingLocus F (permPoly F n)) ∧
      Fintype.card (Fin n × Fin n) - Module.finrank F K = 2 * n := by
  classical
  let c0 : Fin n := ⟨0, by omega⟩
  let c1 : Fin n := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
  let proj : (Fin n × Fin n → F) →ₗ[F] (Fin n × Fin 2 → F) :=
    { toFun := fun v p => if p.2 = 0 then v (p.1, c0) else v (p.1, c1)
      map_add' := fun x y => by ext ⟨i, b⟩; fin_cases b <;> simp
      map_smul' := fun a x => by ext ⟨i, b⟩; fin_cases b <;> simp }
  let K := LinearMap.ker proj
  have hK_zero : ∀ x ∈ K, ∀ i : Fin n, x (i, c0) = 0 ∧ x (i, c1) = 0 := by
    intro x hx i; rw [LinearMap.mem_ker] at hx
    exact ⟨by simpa [proj] using congrFun hx (i, 0), by simpa [proj] using congrFun hx (i, 1)⟩
  have hK_sing : ∀ x ∈ K, x ∈ SingLocus F (permPoly F n) := by
    intro x hx; have hz := hK_zero x hx
    refine ⟨?_, ?_⟩
    · simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ c0) (hz (σ c0)).1
    · rintro ⟨i, j⟩; simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [pderiv_prod, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, MvPolynomial.pderiv_X]
      by_cases hk : (σ k, k) = (i, j)
      · rw [hk, Pi.single_eq_same, map_one, mul_one, map_prod]
        have hcol : c0 ≠ k ∨ c1 ≠ k := by by_contra h; push Not at h; exact hc01 (h.1.trans h.2.symm)
        rcases hcol with hne0 | hne1
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩)
            (by simp only [MvPolynomial.eval_X]; exact (hz (σ c0)).1)
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩)
            (by simp only [MvPolynomial.eval_X]; exact (hz (σ c1)).2)
      · rw [Pi.single_eq_of_ne hk, map_zero, mul_zero]
  have hsurj : Function.Surjective proj := by
    intro y
    refine ⟨fun p => if p.2 = c0 then y (p.1, 0) else if p.2 = c1 then y (p.1, 1) else 0, ?_⟩
    ext ⟨i, b⟩
    fin_cases b
    · simp [proj]
    · simp [proj, hc01.symm]
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fin] at hrn
  refine ⟨K, hK_sing, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin]; have hnn : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  change n * n - Module.finrank F (LinearMap.ker proj) = 2 * n; omega

/-! ## Section 4: Unconditional Exact `dc_F(x * y^2 + y * t^2 + z^3) = 5` (Theorem 1.8) -/

/-- The unique singular cubic surface in `ℙ³` containing a single line (`0 = x, 1 = y, 2 = z, 3 = t`):
`f(x, y, z, t) = x * y^2 + y * t^2 + z^3`. -/
noncomputable def abvCubic (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 2 ^ 3

/-- Evaluation formula for `abvCubic R` at `v : Fin 4 → R`. -/
theorem eval_abvCubic {R : Type*} [CommRing R] (v : Fin 4 → R) :
    MvPolynomial.eval v (abvCubic R) = v 0 * v 1 ^ 2 + v 1 * v 3 ^ 2 + v 2 ^ 3 := by
  simp [abvCubic]

/-- `abvCubic R` is homogeneous of degree `3`. -/
theorem abvCubic_isHomogeneous (R : Type*) [CommRing R] : (abvCubic R).IsHomogeneous 3 := by
  have hX : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) R).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X R
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) R).IsHomogeneous 3 := by
    simpa using (hX 0).mul ((hX 1).pow 2)
  have h2 : (MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) R).IsHomogeneous 3 := by
    simpa using (hX 1).mul ((hX 3).pow 2)
  have h3 : (MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 4) R).IsHomogeneous 3 := by simpa using (hX 2).pow 3
  exact (h1.add h2).add h3

/-- Polymorphic `5 × 5` determinant identity for the ABV cubic surface matrix. -/
private theorem det_five_abvCubic {A : Type*} [CommRing A] (x y z t : A) :
    (Matrix.of ![![-y, z, 0, 0, 0], ![0, 0, z, t, x], ![z, 0, 1, 0, 0], ![0, t, 0, 1, 0],
       ![0, y, 0, 0, 1]] : Matrix (Fin 5) (Fin 5) A).det = x * y ^ 2 + y * t ^ 2 + z ^ 3 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  ring

/-- **ABV Theorem 1.8 Upper Bound (`abvCubic_hasDetRep_five`):**
Over every commutative ring `R`, the explicit `5 × 5` matrix
`[[-y, z, 0, 0, 0], [0, 0, z, t, x], [z, 0, 1, 0, 0], [0, t, 0, 1, 0], [0, y, 0, 0, 1]]`
has exact determinant `x * y^2 + y * t^2 + z^3`, witnessing `HasDetRep R (abvCubic R) 5`. -/
theorem abvCubic_hasDetRep_five (R : Type*) [CommRing R] : HasDetRep R (abvCubic R) 5 := by
  refine ⟨{
    constPart := ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
    linPart := fun ⟨r, c⟩ s =>
      match r, c, s with
      | 0, 0, 1 => -1
      | 0, 1, 2 => 1
      | 1, 2, 2 => 1
      | 1, 3, 3 => 1
      | 1, 4, 0 => 1
      | 2, 0, 2 => 1
      | 3, 1, 3 => 1
      | 4, 1, 1 => 1
      | _, _, _ => 0
    det_eq := by
      let x : MvPolynomial (Fin 4) R := MvPolynomial.X 0; let y : MvPolynomial (Fin 4) R := MvPolynomial.X 1
      let z : MvPolynomial (Fin 4) R := MvPolynomial.X 2; let t : MvPolynomial (Fin 4) R := MvPolynomial.X 3
      let M : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 4) R) :=
        Matrix.of ![![-y, z, 0, 0, 0], ![0, 0, z, t, x], ![z, 0, 1, 0, 0], ![0, t, 0, 1, 0], ![0, y, 0, 0, 1]]
      have hM : (Matrix.of fun i j : Fin 5 =>
          MvPolynomial.C
            ((![![(0 : R), 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0],
                ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] : Matrix (Fin 5) (Fin 5) R) i j) +
            ∑ s : Fin 4, MvPolynomial.C
              (match i, j, s with
                | 0, 0, 1 => (-1 : R) | 0, 1, 2 => 1 | 1, 2, 2 => 1 | 1, 3, 3 => 1
                | 1, 4, 0 => 1 | 2, 0, 2 => 1 | 3, 1, 3 => 1 | 4, 1, 1 => 1 | _, _, _ => 0) *
              MvPolynomial.X s) = M := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [M, x, y, z, t, Fin.sum_univ_four]
      rw [hM]; exact det_five_abvCubic x y z t
  }⟩

/-- Over any field `F` with `(3 : F) ≠ 0`, `SingLocus F (abvCubic F) = { v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 }`. -/
theorem abvCubic_singLocus_iff {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (v : Fin 4 → F) :
    v ∈ SingLocus F (abvCubic F) ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  have hp0 : MvPolynomial.pderiv (0 : Fin 4) (abvCubic F) = MvPolynomial.X 1 ^ 2 := by simp [abvCubic, sq]
  have hp1 : MvPolynomial.pderiv (1 : Fin 4) (abvCubic F) =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 3 ^ 2 := by
    simp [abvCubic, sq]; ring
  have hp2 : MvPolynomial.pderiv (2 : Fin 4) (abvCubic F) = 3 * MvPolynomial.X 2 ^ 2 := by
    simp [abvCubic, pow_succ]; ring
  have hp3 : MvPolynomial.pderiv (3 : Fin 4) (abvCubic F) =
      2 * MvPolynomial.X 1 * MvPolynomial.X 3 := by
    simp [abvCubic, sq]; ring
  constructor
  · intro hv; have h0 := hv.2 0; rw [hp0] at h0; simp only [map_pow, MvPolynomial.eval_X] at h0
    have hy : v 1 = 0 := eq_zero_of_pow_eq_zero h0; have h2 := hv.2 2; rw [hp2] at h2
    simp only [map_mul, map_ofNat, map_pow, MvPolynomial.eval_X] at h2
    have hz : v 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left h3)
    have h1 := hv.2 1; rw [hp1] at h1
    simp only [map_add, map_mul, map_ofNat, map_pow, MvPolynomial.eval_X, hy, mul_zero, zero_add] at h1
    have ht : v 3 = 0 := eq_zero_of_pow_eq_zero h1; exact ⟨hy, hz, ht⟩
  · rintro ⟨hy, hz, ht⟩
    refine ⟨by simp [eval_abvCubic, hy, hz, ht], fun i => ?_⟩
    fin_cases i <;> simp [hp0, hp1, hp2, hp3, hy, hz, ht]

/-- Projection `(x, y, z, t) ↦ (y, z)` whose kernel is the unique coordinate 2-plane in `abvCubic F = 0`. -/
private def abvCubicYZProj (F : Type*) [Field F] : (Fin 4 → F) →ₗ[F] (Fin 2 → F) where
  toFun v i := if i = 0 then v 1 else v 2
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
private def abvCubicYZPlane (F : Type*) [Field F] : Submodule F (Fin 4 → F) := LinearMap.ker (abvCubicYZProj F)
private theorem finrank_abvCubicYZPlane (F : Type*) [Field F] : Module.finrank F (abvCubicYZPlane F) = 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (abvCubicYZProj F)
  rw [LinearMap.range_eq_top.mpr (fun y => ⟨![0, y 0, y 1, 0], by ext i; fin_cases i <;> simp [abvCubicYZProj]⟩),
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  change Module.finrank F (LinearMap.ker (abvCubicYZProj F)) = 2; omega

/-- **Unique Line on the Cubic Surface (`abvCubic_unique_plane`):**
Over every field `F` with `(2 : F) ≠ 0`, any linear subspace `V ⊆ F^4` of dimension at least `2`
contained in `{ abvCubic = 0 }` equals the unique plane `{ y = 0, z = 0 }` (hence has dimension `2`). -/
theorem abvCubic_unique_plane {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (V : Submodule F (Fin 4 → F)) (hdim : 2 ≤ Module.finrank F V)
    (hvan : ∀ v ∈ V, MvPolynomial.eval v (abvCubic F) = 0) :
    (∀ v ∈ V, v 1 = 0 ∧ v 2 = 0) ∧ Module.finrank F V = 2 := by
  have hy0 : ∀ v ∈ V, v 1 = 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨u0, hu0V, hu01⟩ := hnot; let u : Fin 4 → F := (u0 1)⁻¹ • u0; have huV : u ∈ V := V.smul_mem _ hu0V
    have hu1 : u 1 = 1 := by simp [u, inv_mul_cancel₀ hu01]
    let yProj : V →ₗ[F] F :=
      { toFun := fun x => x.val 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker yProj) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker yProj
      have hr_le : Module.finrank F (LinearMap.range yProj) ≤ 1 := by
        calc Module.finrank F (LinearMap.range yProj) ≤ Module.finrank F F := Submodule.finrank_le _
          _ = 1 := Module.finrank_self F
      omega
    have hker_ne_bot : LinearMap.ker yProj ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨⟨w, hwV⟩, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hw_ne0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0); have hw1 : w 1 = 0 := LinearMap.mem_ker.mp hw_ker
    have hw2 : w 2 = 0 := by
      have h := hvan w hwV; rw [eval_abvCubic, hw1] at h; have h3 : w 2 ^ 3 = 0 := by linear_combination h
      exact eq_zero_of_pow_eq_zero h3
    have hline : ∀ s : F,
        w 3 ^ 2 * s ^ 2 + (w 0 + 2 * w 3 * u 3) * s + (u 0 + u 3 ^ 2 + u 2 ^ 3) = 0 := by
      intro s; have h := hvan (s • w + u) (V.add_mem (V.smul_mem s hwV) huV); rw [eval_abvCubic] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw1, hw2, hu1, mul_zero, zero_add] at h
      linear_combination h
    have hp0 := hline 0; have hp1 := hline 1; have hpm := hline (-1)
    have hw3 : w 3 = 0 := by
      have h2sq : 2 * w 3 ^ 2 = 0 := by linear_combination hp1 + hpm - 2 * hp0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2sq).resolve_left h2)
    have hw0 : w 0 = 0 := by rw [hw3] at hp1 hp0; linear_combination hp1 - hp0
    apply hw_ne0; ext i; fin_cases i <;> assumption
  have hboth : ∀ v ∈ V, v 1 = 0 ∧ v 2 = 0 := fun v hv => by
    refine ⟨hy0 v hv, ?_⟩
    have h := hvan v hv; rw [eval_abvCubic, hy0 v hv] at h; have h3 : v 2 ^ 3 = 0 := by linear_combination h
    exact eq_zero_of_pow_eq_zero h3
  have hleP : V ≤ abvCubicYZPlane F := fun v hv => by
    rw [abvCubicYZPlane, LinearMap.mem_ker]; ext i; fin_cases i
    · exact (hboth v hv).1
    · exact (hboth v hv).2
  have hle2 := le_trans (Submodule.finrank_mono hleP) (le_of_eq (finrank_abvCubicYZPlane F))
  exact ⟨hboth, le_antisymm hle2 hdim⟩
private theorem abvCubic_subspace_eq_yzPlane {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (V : Submodule F (Fin 4 → F)) (hdim : 2 ≤ Module.finrank F V)
    (hvan : ∀ v ∈ V, MvPolynomial.eval v (abvCubic F) = 0) :
    V = abvCubicYZPlane F := by
  obtain ⟨hV_yz, hV_eq2⟩ := abvCubic_unique_plane h2 V hdim hvan
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) (hV_eq2.trans (finrank_abvCubicYZPlane F).symm)
  rw [abvCubicYZPlane, LinearMap.mem_ker]; ext i; fin_cases i
  · exact (hV_yz v hv).1
  · exact (hV_yz v hv).2

/-- If `abvCubic F` vanishes on `ker ℓ₁ ∩ ker ℓ₂`, then both `ℓ₁` and `ℓ₂` vanish on `{y = 0, z = 0}`. -/
private theorem abvCubic_ker2_vanishes_on_yz {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (ℓ₁ ℓ₂ : (Fin 4 → F) →ₗ[F] F)
    (hvan : ∀ v : Fin 4 → F, ℓ₁ v = 0 → ℓ₂ v = 0 → MvPolynomial.eval v (abvCubic F) = 0) :
    ∀ v : Fin 4 → F, v 1 = 0 → v 2 = 0 → ℓ₁ v = 0 ∧ ℓ₂ v = 0 := by
  let L : (Fin 4 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun v i => if i = 0 then ℓ₁ v else ℓ₂ v
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hV_dim : 2 ≤ Module.finrank F (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hr_le : Module.finrank F (LinearMap.range L) ≤ 2 :=
      le_trans (Submodule.finrank_le _) (le_of_eq (Module.finrank_fin_fun F))
    rw [Module.finrank_fin_fun] at hrn; omega
  have hVP : LinearMap.ker L = abvCubicYZPlane F :=
    abvCubic_subspace_eq_yzPlane h2 _ hV_dim fun v hv => by
      rw [LinearMap.mem_ker] at hv; exact hvan v (by simpa [L] using congrFun hv 0) (by simpa [L] using congrFun hv 1)
  intro v hv1 hv2
  have hvV : v ∈ LinearMap.ker L := hVP.symm ▸ (by
    rw [abvCubicYZPlane, LinearMap.mem_ker]; ext i; fin_cases i <;> assumption)
  rw [LinearMap.mem_ker] at hvV
  exact ⟨by simpa [L] using congrFun hvV 0, by simpa [L] using congrFun hvV 1⟩

/-- Helper: if a 3-tuple of linear forms independent of `x` has singular `(z, y, t)` matrix
and its kernel lies in `{abvCubic F = 0}`, then all three forms vanish on `e_3 = ![0, 0, 0, 1]`. -/
private theorem abvCubic_sing_border_vanishes_e3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (forms : Fin 3 → (Fin 4 → F) →ₗ[F] F) (C : Matrix (Fin 3) (Fin 3) F) (hCdet : C.det = 0)
    (hfact : ∀ v : Fin 4 → F, ∀ j : Fin 3, forms j v = (C.mulVec ![v 2, v 1, v 3]) j)
    (hvan : ∀ v : Fin 4 → F, (∀ j : Fin 3, forms j v = 0) → MvPolynomial.eval v (abvCubic F) = 0) :
    ∀ j : Fin 3, forms j ![0, 0, 0, 1] = 0 := by
  let fMap : (Fin 4 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun v j => forms j v, map_add' := fun _ _ => by ext j; simp, map_smul' := fun _ _ => by ext j; simp }
  have hle_im : LinearMap.range fMap ≤ LinearMap.range C.mulVecLin := by
    rintro _ ⟨v, rfl⟩; exact ⟨![v 2, v 1, v 3], by ext j; exact (hfact v j).symm⟩
  have hC_lt : C.rank < 3 := by
    by_contra hge; have hle3 : C.rank ≤ 3 := le_trans (Submodule.finrank_le _) (le_of_eq (Module.finrank_fin_fun F))
    have htop : LinearMap.range C.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; change C.rank = 3; omega)
    have hsurj := LinearMap.range_eq_top.mp htop; choose nC hnC using fun j : Fin 3 => hsurj (Pi.single j (1 : F))
    let N : Matrix (Fin 3) (Fin 3) F := (Matrix.of nC)ᵀ
    have hMN : C * N = 1 := by
      ext i j; have hc := congrFun (hnC j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hc
    have h1 : C.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hCdet, zero_mul] at h1; exact zero_ne_one h1
  have hker_dim : 2 ≤ Module.finrank F (LinearMap.ker fMap) := by
    have h1 := Submodule.finrank_mono hle_im; change Module.finrank F (LinearMap.range fMap) ≤ C.rank at h1
    have hrn := LinearMap.finrank_range_add_finrank_ker fMap; rw [Module.finrank_fin_fun] at hrn; omega
  have hEqP : LinearMap.ker fMap = abvCubicYZPlane F :=
    abvCubic_subspace_eq_yzPlane h2 _ hker_dim fun v hv => hvan v fun j => congrFun (LinearMap.mem_ker.mp hv) j
  have he3_in : ![(0 : F), 0, 0, 1] ∈ LinearMap.ker fMap :=
    hEqP.symm ▸ (by rw [abvCubicYZPlane, LinearMap.mem_ker]; ext i; fin_cases i <;> rfl)
  exact fun j => congrFun (LinearMap.mem_ker.mp he3_in) j

/-- Polymorphic `3 × 3` determinant difference for adding `diag(0, 0, 1)`. -/
private theorem det3_add_diag001 {A : Type*} [CommRing A] (Z : Fin 3 → Fin 3 → A) :
    (Matrix.of fun i j : Fin 3 => (if i = 2 ∧ j = 2 then (1 : A) else 0) + Z i j).det -
      (Matrix.of fun i j : Fin 3 => Z i j).det = Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp; ring

/-- Helper: conjugate a rank-2 `x`-slice `3 × 3` linear pencil by `P2 = diag(1, B)`. -/
private theorem abvCubic_conj_rank2 {F : Type*} [Field F]
    (L' M' : (Fin 3 × Fin 3) → Fin 4 → F) {c' : F}
    (hL'_x : ∀ i j : Fin 3, L' (i, j) 0 = diagZeroPrefix F 3 2 i j)
    (h00_1 : L' (0, 0) 1 = 0) (h00_2 : L' (0, 0) 2 = 0) (h00_3 : L' (0, 0) 3 = 0)
    (heval' : ∀ v : Fin 4 → F, (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * v s).det =
        c' * (v 0 * v 1 ^ 2 + v 1 * v 3 ^ 2 + v 2 ^ 3))
    (P2 : Matrix (Fin 3) (Fin 3) F) (hP2_det : P2.det ≠ 0)
    (hP2_0 : ∀ j : Fin 3, P2 0 j = if j = 0 then 1 else 0)
    (hP2_c0 : ∀ i : Fin 3, P2 i 0 = if i = 0 then 1 else 0)
    (hM'_def : ∀ i j s, M' (i, j) s = ∑ a : Fin 3, ∑ b : Fin 3, P2⁻¹ i a * L' (a, b) s * P2 b j) :
    (∀ j : Fin 3, P2⁻¹ 0 j = if j = 0 then 1 else 0) ∧
    (∀ i j : Fin 3, M' (i, j) 0 = diagZeroPrefix F 3 2 i j) ∧
    (∀ s : Fin 4, M' (0, 0) s = 0) ∧
    (∀ x y z t : F,
      (Matrix.of fun i j : Fin 3 => M' (i, j) 0 * x + M' (i, j) 1 * y + M' (i, j) 2 * z + M' (i, j) 3 * t).det =
      c' * (x * y ^ 2 + y * t ^ 2 + z ^ 3)) := by
  have hP2_mul : P2⁻¹ * P2 = 1 := Matrix.nonsing_inv_mul P2 (isUnit_iff_ne_zero.mpr hP2_det)
  have hP2_mul' : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 (isUnit_iff_ne_zero.mpr hP2_det)
  have hP2inv_0 : ∀ j : Fin 3, P2⁻¹ 0 j = if j = 0 then 1 else 0 := by
    intro j; have h := congrFun (congrFun hP2_mul' 0) j; rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simpa [hP2_0, Matrix.one_apply, eq_comm] using h
  have hMx : ∀ i j : Fin 3, M' (i, j) 0 = diagZeroPrefix F 3 2 i j := by
    have hcomm : diagZeroPrefix F 3 2 * P2 = P2 * diagZeroPrefix F 3 2 := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [diagZeroPrefix, Fin.sum_univ_three, hP2_0, hP2_c0]
    intro i j
    have hstep : M' (i, j) 0 = (P2⁻¹ * diagZeroPrefix F 3 2 * P2) i j := by
      rw [hM'_def]; simp only [Matrix.mul_apply, hL'_x, Finset.sum_mul]; exact Finset.sum_comm
    rw [hstep, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP2_mul, Matrix.one_mul]
  have hM00 : ∀ s : Fin 4, M' (0, 0) s = 0 := by
    intro s; rw [hM'_def]; simp only [Fin.sum_univ_three, hP2inv_0, hP2_c0]; simp
    fin_cases s
    · dsimp; rw [hL'_x]; simp [diagZeroPrefix]
    · exact h00_1
    · exact h00_2
    · exact h00_3
  refine ⟨hP2inv_0, hMx, hM00, fun x y z t => ?_⟩
  let B := Matrix.of fun i j : Fin 3 => L' (i, j) 0 * x + L' (i, j) 1 * y + L' (i, j) 2 * z + L' (i, j) 3 * t
  have hBm : (Matrix.of fun i j : Fin 3 => M' (i, j) 0 * x + M' (i, j) 1 * y + M' (i, j) 2 * z + M' (i, j) 3 * t) =
      P2⁻¹ * B * P2 := by
    ext i j; simp only [hM'_def, B, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring
  rw [hBm, Matrix.det_mul, Matrix.det_mul,
    show P2⁻¹.det * B.det * P2.det = (P2⁻¹ * P2).det * B.det by rw [Matrix.det_mul]; ring,
    hP2_mul, Matrix.det_one, one_mul]
  simpa [B, Fin.sum_univ_four] using heval' ![x, y, z, t]

/-- Helper: rank-2 `x`-slice case of `abvCubic_not_linear_det3`. -/
private theorem abvCubic_not_linear_det3_rank2 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (L' : (Fin 3 × Fin 3) → Fin 4 → F) {c' : F} (hc' : c' ≠ 0)
    (hL'_x : ∀ i j : Fin 3, L' (i, j) 0 = diagZeroPrefix F 3 2 i j)
    (heval' : ∀ v : Fin 4 → F, (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * v s).det =
        c' * (v 0 * v 1 ^ 2 + v 1 * v 3 ^ 2 + v 2 ^ 3)) : False := by
  classical
  have h00_zero : ∀ y z t : F, L' (0, 0) 1 * y + L' (0, 0) 2 * z + L' (0, 0) 3 * t = 0 := by
    intro y z t; have h0 := heval' ![0, y, z, t]; have h1 := heval' ![1, y, z, t]; have hm := heval' ![-1, y, z, t]
    rw [Matrix.det_fin_three] at h0 h1 hm; simp [Fin.sum_univ_four, hL'_x, diagZeroPrefix] at h0 h1 hm
    exact (mul_eq_zero.mp (show 2 * (L' (0, 0) 1 * y + L' (0, 0) 2 * z + L' (0, 0) 3 * t) = 0 by
      linear_combination h1 + hm - 2 * h0)).resolve_left h2
  have h00_1 : L' (0, 0) 1 = 0 := by simpa using h00_zero 1 0 0
  have h00_2 : L' (0, 0) 2 = 0 := by simpa using h00_zero 0 1 0
  have h00_3 : L' (0, 0) 3 = 0 := by simpa using h00_zero 0 0 1
  let C2 : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![L' (0, 1) 2, L' (0, 1) 3], ![L' (0, 2) 2, L' (0, 2) 3]]
  by_cases hC2_det : C2.det = 0
  · have hdep : ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
        α * L' (0, 1) 2 + β * L' (0, 2) 2 = 0 ∧ α * L' (0, 1) 3 + β * L' (0, 2) 3 = 0 := by
      rw [Matrix.det_fin_two] at hC2_det; simp [C2] at hC2_det
      by_cases h1 : L' (0, 2) 2 = 0 ∧ L' (0, 2) 3 = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h1.1], by simp [h1.2]⟩
      · push Not at h1
        by_cases h22 : L' (0, 2) 2 ≠ 0
        · refine ⟨L' (0, 2) 2, -L' (0, 1) 2, Or.inl h22, by ring, by linear_combination -hC2_det⟩
        · push Not at h22; have h23 : L' (0, 2) 3 ≠ 0 := h1 h22
          refine ⟨L' (0, 2) 3, -L' (0, 1) 3, Or.inl h23, by linear_combination hC2_det, by ring⟩
    obtain ⟨α, β, hαβ, hd2, hd3⟩ := hdep; let u1 : F := if β ≠ 0 then 1 else 0; let v1 : F := if β ≠ 0 then 0 else -1
    let P2 : Matrix (Fin 3) (Fin 3) F := Matrix.of ![![1, 0, 0], ![0, u1, α], ![0, v1, β]]
    have hP2_det : P2.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      by_cases hb : β ≠ 0
      · simp [P2, u1, v1, hb]
      · push Not at hb; have ha := hαβ.resolve_right (not_not.mpr hb); simp [P2, u1, v1, hb, ha]
    let M' : (Fin 3 × Fin 3) → Fin 4 → F := fun ⟨i, j⟩ s => ∑ a : Fin 3, ∑ b : Fin 3, P2⁻¹ i a * L' (a, b) s * P2 b j
    obtain ⟨hP2inv_0, hMx, hM00, hevM⟩ := abvCubic_conj_rank2 L' M' hL'_x h00_1 h00_2 h00_3 heval' P2
      hP2_det (fun j => by fin_cases j <;> simp [P2]) (fun i => by fin_cases i <;> simp [P2]) (fun _ _ _ => rfl)
    have hM02z : M' (0, 2) 2 = 0 := by
      simp only [M', Fin.sum_univ_three, hP2inv_0, P2, h00_2]; simp; linear_combination hd2
    have hM02t : M' (0, 2) 3 = 0 := by
      simp only [M', Fin.sum_univ_three, hP2inv_0, P2, h00_3]; simp; linear_combination hd3
    have hprod0 : ∀ z t : F,
        (M' (0, 1) 2 * z + M' (0, 1) 3 * t) * (M' (1, 0) 2 * z + M' (1, 0) 3 * t) = 0 := by
      intro z t; have h0 := hevM 0 0 z t; have h1 := hevM 1 0 z t
      rw [Matrix.det_fin_three] at h0 h1; simp [hMx, diagZeroPrefix, hM00, hM02z, hM02t] at h0 h1
      linear_combination -(h1 - h0)
    have h01_ne : M' (0, 1) 2 ≠ 0 ∨ M' (0, 1) 3 ≠ 0 := by
      by_contra h0; push Not at h0; have hz := hevM 0 0 1 0; rw [Matrix.det_fin_three] at hz
      simp [hM00, hM02z, h0.1] at hz; exact hc' hz.symm
    have h10_zero : M' (1, 0) 2 = 0 ∧ M' (1, 0) 3 = 0 := by
      have h10 := hprod0 1 0; have h01 := hprod0 0 1; have h11 := hprod0 1 1; have h1m := hprod0 1 (-1)
      simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01
      rcases h01_ne with hz | ht
      · have ha : M' (1, 0) 2 = 0 := (mul_eq_zero.mp h10).resolve_left hz; rw [ha] at h11 h1m
        exact ⟨ha, (mul_eq_zero.mp (show 2 * M' (0, 1) 2 * M' (1, 0) 3 = 0 by
          linear_combination h11 - h1m)).resolve_left (mul_ne_zero h2 hz)⟩
      · have hb : M' (1, 0) 3 = 0 := (mul_eq_zero.mp h01).resolve_left ht; rw [hb] at h11 h1m
        exact ⟨(mul_eq_zero.mp (show 2 * M' (0, 1) 3 * M' (1, 0) 2 = 0 by
          linear_combination h11 - h1m)).resolve_left (mul_ne_zero h2 ht), hb⟩
    have hcubic_zt : ∀ z t : F,
        (M' (0, 1) 2 * z + M' (0, 1) 3 * t) * (M' (1, 2) 2 * z + M' (1, 2) 3 * t) *
          (M' (2, 0) 2 * z + M' (2, 0) 3 * t) = c' * z ^ 3 := by
      intro z t; have h := hevM 0 0 z t; rw [Matrix.det_fin_three] at h
      simp [hM00, hM02z, hM02t, h10_zero.1, h10_zero.2] at h; linear_combination h
    have h01t : M' (0, 1) 3 = 0 := by
      by_contra hne; have h := hcubic_zt (-M' (0, 1) 3) (M' (0, 1) 2)
      rw [show M' (0, 1) 2 * (-M' (0, 1) 3) + M' (0, 1) 3 * M' (0, 1) 2 = 0 by ring, zero_mul, zero_mul] at h
      exact mul_ne_zero hc' (pow_ne_zero 3 (neg_ne_zero.mpr hne)) h.symm
    have h20t : M' (2, 0) 3 = 0 := by
      by_contra hne; have h := hcubic_zt (-M' (2, 0) 3) (M' (2, 0) 2)
      rw [show M' (2, 0) 2 * (-M' (2, 0) 3) + M' (2, 0) 3 * M' (2, 0) 2 = 0 by ring, mul_zero] at h
      exact mul_ne_zero hc' (pow_ne_zero 3 (neg_ne_zero.mpr hne)) h.symm
    have hyt0 : ∀ t : F, c' * t ^ 2 = (M' (0, 1) 1 * M' (1, 2) 3 * M' (2, 0) 1 +
        M' (0, 2) 1 * M' (2, 1) 3 * M' (1, 0) 1 - M' (0, 1) 1 * M' (1, 0) 1 * M' (2, 2) 3 -
        M' (0, 2) 1 * M' (2, 0) 1 * M' (1, 1) 3) * t +
        (M' (0, 1) 1 * M' (1, 2) 1 * M' (2, 0) 1 + M' (0, 2) 1 * M' (2, 1) 1 * M' (1, 0) 1 -
        M' (0, 1) 1 * M' (1, 0) 1 * M' (2, 2) 1 - M' (0, 2) 1 * M' (2, 0) 1 * M' (1, 1) 1) := by
      intro t; have h := hevM 0 1 0 t; rw [Matrix.det_fin_three] at h
      simp [hM00, hM02t, h10_zero.2, h01t, h20t] at h; linear_combination -h
    have h0 := hyt0 0; have hp := hyt0 1; have hm := hyt0 (-1)
    exact mul_ne_zero h2 hc' (by linear_combination hp + hm - 2 * h0)
  · let C2T := C2ᵀ; have hC2T_det : C2T.det ≠ 0 := by rwa [Matrix.det_transpose]
    let C2Tinv := C2T⁻¹
    have hC2T_mul : C2T * C2Tinv = 1 := Matrix.mul_nonsing_inv C2T (isUnit_iff_ne_zero.mpr hC2T_det)
    let P2 : Matrix (Fin 3) (Fin 3) F :=
      Matrix.of ![![1, 0, 0], ![0, C2Tinv 0 0, C2Tinv 0 1], ![0, C2Tinv 1 0, C2Tinv 1 1]]
    have hP2_det : P2.det ≠ 0 := by
      have hdet_inv : C2Tinv.det ≠ 0 := fun h0 => by
        have := congrArg Matrix.det hC2T_mul
        rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
      have heq : P2.det = C2Tinv.det := by rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [P2]
      rwa [heq]
    let M' : (Fin 3 × Fin 3) → Fin 4 → F := fun ⟨i, j⟩ s => ∑ a : Fin 3, ∑ b : Fin 3, P2⁻¹ i a * L' (a, b) s * P2 b j
    obtain ⟨hP2inv_0, hMx, hM00, hevM⟩ := abvCubic_conj_rank2 L' M' hL'_x h00_1 h00_2 h00_3 heval' P2
      hP2_det (fun j => by fin_cases j <;> simp [P2]) (fun i => by fin_cases i <;> simp [P2]) (fun _ _ _ => rfl)
    have hM_row0 : M' (0, 1) 2 = 1 ∧ M' (0, 1) 3 = 0 ∧ M' (0, 2) 2 = 0 ∧ M' (0, 2) 3 = 1 := by
      have hm00 : (C2T * C2Tinv) 0 0 = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 := congrFun (congrFun hC2T_mul 0) 0
      have hm01 : (C2T * C2Tinv) 0 1 = (1 : Matrix (Fin 2) (Fin 2) F) 0 1 := congrFun (congrFun hC2T_mul 0) 1
      have hm10 : (C2T * C2Tinv) 1 0 = (1 : Matrix (Fin 2) (Fin 2) F) 1 0 := congrFun (congrFun hC2T_mul 1) 0
      have hm11 : (C2T * C2Tinv) 1 1 = (1 : Matrix (Fin 2) (Fin 2) F) 1 1 := congrFun (congrFun hC2T_mul 1) 1
      rw [Matrix.mul_apply] at hm00 hm01 hm10 hm11
      simp [C2T, Matrix.transpose_apply, C2, Fin.sum_univ_two] at hm00 hm01 hm10 hm11
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [M', Fin.sum_univ_three, hP2inv_0, P2]; simp)
      · linear_combination hm00
      · linear_combination hm10
      · linear_combination hm01
      · linear_combination hm11
    have hxM : ∀ y z t : F,
        -((M' (0, 1) 1 * y + z) * (M' (1, 0) 1 * y + M' (1, 0) 2 * z + M' (1, 0) 3 * t) +
          (M' (0, 2) 1 * y + t) * (M' (2, 0) 1 * y + M' (2, 0) 2 * z + M' (2, 0) 3 * t)) = c' * y ^ 2 := by
      intro y z t; have h0 := hevM 0 y z t; have h1 := hevM 1 y z t; rw [Matrix.det_fin_three] at h0 h1
      simp [hMx, diagZeroPrefix, hM00, hM_row0.1, hM_row0.2.1, hM_row0.2.2.1, hM_row0.2.2.2] at h0 h1
      linear_combination h1 - h0
    have hc10 : M' (1, 0) 2 = 0 := by have h := hxM 0 1 0; linear_combination -h
    have hd20 : M' (2, 0) 3 = 0 := by have h := hxM 0 0 1; linear_combination -h
    have hskew : M' (1, 0) 3 + M' (2, 0) 2 = 0 := by have h := hxM 0 1 1; rw [hc10, hd20] at h; linear_combination -h
    have hyz : M' (1, 0) 1 + M' (0, 2) 1 * M' (2, 0) 2 = 0 := by
      have h0 := hxM 1 0 0; have h1 := hxM 1 1 0; rw [hc10, hd20] at h0 h1; linear_combination -(h1 - h0)
    have hyt : M' (2, 0) 1 + M' (0, 1) 1 * M' (1, 0) 3 = 0 := by
      have h0 := hxM 1 0 0; have h1 := hxM 1 0 1; rw [hc10, hd20] at h0 h1; linear_combination -(h1 - h0)
    have hy2 : -(M' (0, 1) 1 * M' (1, 0) 1 + M' (0, 2) 1 * M' (2, 0) 1) = c' := by
      have h0 := hxM 1 0 0; linear_combination h0
    exact hc' (by linear_combination -hy2 - M' (0, 1) 1 * hyz - M' (0, 2) 1 * hyt + M' (0, 1) 1 * M' (0, 2) 1 * hskew)

/-- **Unconditional Brundu–Logar Proposition 4.3 (`abvCubic_not_linear_det3`):**
Over every field `F` with `(2 : F) ≠ 0`, `abvCubic F` has NO purely linear `3 × 3` determinantal
representation `det(L(x, y, z, t)) = c * (x * y^2 + y * t^2 + z^3)` (`c ≠ 0`). -/
private theorem abvCubic_not_linear_det3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (L : (Fin 3 × Fin 3) → Fin 4 → F) {c : F} (hc : c ≠ 0)
    (hdet : (Matrix.of fun i j : Fin 3 =>
        ∑ s : Fin 4, MvPolynomial.C (L (i, j) s) * MvPolynomial.X s).det =
      MvPolynomial.C c * abvCubic F) : False := by
  classical
  let A : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => L (i, j) 0
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_invertible_mul_eq_diagZeroPrefix A; let c' : F := P.det * Q.det * c
  have hc' : c' ≠ 0 := mul_ne_zero (mul_ne_zero hP.ne_zero hQ.ne_zero) hc
  let L' : (Fin 3 × Fin 3) → Fin 4 → F := fun ⟨i, j⟩ s => ∑ a : Fin 3, ∑ b : Fin 3, P i a * L (a, b) s * Q b j
  have hL'_x : ∀ i j : Fin 3, L' (i, j) 0 = diagZeroPrefix F 3 A.rank i j := fun i j => by
    rw [← hPQ]; simp only [L', A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hdet' : (Matrix.of fun i j : Fin 3 =>
      ∑ s : Fin 4, MvPolynomial.C (L' (i, j) s) * MvPolynomial.X s).det =
    MvPolynomial.C c' * abvCubic F := by
    let M0 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) F) :=
      Matrix.of fun i j => ∑ s : Fin 4, MvPolynomial.C (L (i, j) s) * MvPolynomial.X s
    have hmul : (Matrix.of fun i j : Fin 3 =>
        ∑ s : Fin 4, MvPolynomial.C (L' (i, j) s) * MvPolynomial.X s) =
        P.map MvPolynomial.C * M0 * Q.map MvPolynomial.C := by
      refine Matrix.ext fun i j => ?_
      simp only [L', M0, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : (∑ a : Fin 3, ∑ s : Fin 4, ∑ b : Fin 3,
            MvPolynomial.C (P i a) * MvPolynomial.C (L (a, b) s) * MvPolynomial.C (Q b j) *
              MvPolynomial.X s) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ s : Fin 4,
            MvPolynomial.C (P i a) * MvPolynomial.C (L (a, b) s) * MvPolynomial.C (Q b j) * MvPolynomial.X s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun s _ => mul4_rearr _ _ _ _
    rw [hmul, Matrix.det_mul, Matrix.det_mul, ← ringHom_map_det, ← ringHom_map_det, hdet]; simp only [c', map_mul]
    rw [mul_comm (MvPolynomial.C P.det * (MvPolynomial.C c * abvCubic F)) (MvPolynomial.C Q.det),
      ← mul_assoc, ← mul_assoc, mul_comm (MvPolynomial.C Q.det) (MvPolynomial.C P.det),
      mul_assoc (MvPolynomial.C P.det * MvPolynomial.C Q.det) (MvPolynomial.C c) (abvCubic F)]
  have heval' : ∀ v : Fin 4 → F,
      (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * v s).det =
        c' * (v 0 * v 1 ^ 2 + v 1 * v 3 ^ 2 + v 2 ^ 3) := by
    intro v; have hv := congrArg (MvPolynomial.eval v) hdet'
    rw [map_mul, MvPolynomial.eval_C, eval_abvCubic, ringHom_map_det] at hv
    convert hv using 2
    ext i j; simp
  have hr_le : A.rank ≤ 3 := by
    calc A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
      _ ≤ Module.finrank F (Fin 3 → F) := Submodule.finrank_le _
      _ = 3 := Module.finrank_fin_fun F
  have hr_ne0 : A.rank ≠ 0 := by
    intro hr0; have h0 := heval' ![0, 1, 0, 0]; have h1 := heval' ![1, 1, 0, 0]
    have hmat_eq : (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * (![1, 1, 0, 0] : Fin 4 → F) s) =
        (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * (![0, 1, 0, 0] : Fin 4 → F) s) := by
      ext i j; simp only [Matrix.of_apply, Fin.sum_univ_four, hL'_x, hr0, diagZeroPrefix]; simp
    rw [hmat_eq, h0] at h1; simp at h1; exact hc' h1.symm
  have hr_ne3 : A.rank ≠ 3 := by
    intro hr3; have h1 := heval' ![1, 0, 0, 0]
    have hmat : (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, L' (i, j) s * (![1, 0, 0, 0] : Fin 4 → F) s) = 1 := by
      ext i j; simp only [Matrix.of_apply, Fin.sum_univ_four, hL'_x, hr3, diagZeroPrefix, Matrix.one_apply]; simp
    rw [hmat, Matrix.det_one] at h1; simp at h1
  have hr12 : A.rank = 1 ∨ A.rank = 2 := by omega
  rcases hr12 with hr1 | hr2
  · -- Case `A.rank = 1`: `A' = diag(0, 0, 1)`. Let `Z i j` be the `(y, z, t)` linear form.
    let Zp : Fin 3 → Fin 3 → MvPolynomial (Fin 3) F := fun i j =>
      MvPolynomial.C (L' (i, j) 1) * MvPolynomial.X 0 +
      MvPolynomial.C (L' (i, j) 2) * MvPolynomial.X 1 +
      MvPolynomial.C (L' (i, j) 3) * MvPolynomial.X 2
    have hdet_poly : ∀ (xval : F),
        (Matrix.of fun i j : Fin 3 => MvPolynomial.C (diagZeroPrefix F 3 1 i j * xval) + Zp i j).det =
        MvPolynomial.C (c' * xval) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C c' * (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 3) := by
      intro xval
      let φ : Fin 4 → MvPolynomial (Fin 3) F :=
        ![MvPolynomial.C xval, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
      have h := congrArg (MvPolynomial.aeval φ) hdet'; rw [algHom_map_det] at h
      have hL : (Matrix.of fun i j : Fin 3 => ∑ s : Fin 4, MvPolynomial.C (L' (i, j) s) * MvPolynomial.X s).map
          (MvPolynomial.aeval φ) =
          Matrix.of fun i j : Fin 3 => MvPolynomial.C (diagZeroPrefix F 3 1 i j * xval) + Zp i j := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_mul, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_X, Fin.sum_univ_four, φ, Zp, hL'_x, hr1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.aeval_C]
        rw [add_assoc, add_assoc, add_assoc]
      rw [hL] at h; rw [h]
      simp only [abvCubic, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_add, mul_add, ← mul_assoc, add_assoc, ← mul_add]
    have hcoeff_x : Zp 0 0 * Zp 1 1 - Zp 0 1 * Zp 1 0 = MvPolynomial.C c' * MvPolynomial.X 0 ^ 2 := by
      have h0 := hdet_poly 0; have h1 := hdet_poly 1
      simp only [mul_zero, map_zero, zero_mul, zero_add, mul_one] at h0 h1
      have hdiag : (Matrix.of fun i j : Fin 3 =>
            MvPolynomial.C (diagZeroPrefix F 3 1 i j) + Zp i j) =
          Matrix.of fun i j : Fin 3 => (if i = 2 ∧ j = 2 then (1 : MvPolynomial (Fin 3) F) else 0) + Zp i j := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [diagZeroPrefix]
      have hdiff := det3_add_diag001 Zp; rw [← hdiag, h1, h0, add_sub_cancel_right] at hdiff; exact hdiff.symm
    let ztVec : Fin 3 → Fin 3 → (Fin 2 → F) := fun i j k => if k = 0 then L' (i, j) 2 else L' (i, j) 3
    have hdet_zt2 : linPolyOf (ztVec 0 0) * linPolyOf (ztVec 1 1) =
        linPolyOf (ztVec 0 1) * linPolyOf (ztVec 1 0) := by
      let ψ : Fin 3 → MvPolynomial (Fin 2) F := ![0, MvPolynomial.X 0, MvPolynomial.X 1]
      have h := congrArg (MvPolynomial.aeval ψ) hcoeff_x
      have hZp : ∀ i j, MvPolynomial.aeval ψ (Zp i j) = linPolyOf (ztVec i j) := fun i j => by
        simp [Zp, ψ, linPolyOf, ztVec, Fin.sum_univ_two]
      simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, hZp, ψ] at h
      simp only [Matrix.cons_val_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h; exact sub_eq_zero.mp h
    have hex_zero : ∃ (M' : (Fin 3 × Fin 3) → Fin 4 → F) (c2 : F), c2 ≠ 0 ∧
        (∀ i j, M' (i, j) 0 = diagZeroPrefix F 3 1 i j) ∧
        M' (0, 0) 2 = 0 ∧ M' (0, 0) 3 = 0 ∧ M' (1, 0) 2 = 0 ∧ M' (1, 0) 3 = 0 ∧
        (Matrix.of fun i j : Fin 3 =>
            ∑ s : Fin 4, MvPolynomial.C (M' (i, j) s) * MvPolynomial.X s).det =
          MvPolynomial.C c2 * abvCubic F := by
      have hcol : ∃ (L1 : (Fin 3 × Fin 3) → Fin 4 → F) (lam mu : F),
          (∀ i j, L1 (i, j) 0 = diagZeroPrefix F 3 1 i j) ∧
          (Matrix.of fun i j : Fin 3 =>
              ∑ s : Fin 4, MvPolynomial.C (L1 (i, j) s) * MvPolynomial.X s).det =
            MvPolynomial.C c' * abvCubic F ∧
          (lam ≠ 0 ∨ mu ≠ 0) ∧
          (∀ k : Fin 2, lam * (if k = 0 then L1 (0, 0) 2 else L1 (0, 0) 3) +
              mu * (if k = 0 then L1 (0, 1) 2 else L1 (0, 1) 3) = 0) ∧
          (∀ k : Fin 2, lam * (if k = 0 then L1 (1, 0) 2 else L1 (1, 0) 3) +
              mu * (if k = 0 then L1 (1, 1) 2 else L1 (1, 1) 3) = 0) := by
        rcases two_by_two_linear_det_zero_rank_le_one _ _ _ _ hdet_zt2 with
          ⟨lam, mu, hne, h1, h2'⟩ | ⟨lam, mu, hne, h1, h2'⟩
        · refine ⟨fun p => L' (p.2, p.1), lam, mu, ?_, ?_, hne, h1, h2'⟩
          · intro i j; dsimp only; rw [hL'_x, hr1]; fin_cases i <;> fin_cases j <;> simp [diagZeroPrefix]
          · have hT : (Matrix.of fun i j : Fin 3 =>
                ∑ s : Fin 4, MvPolynomial.C (L' (j, i) s) * MvPolynomial.X s) =
              (Matrix.of fun i j : Fin 3 =>
                ∑ s : Fin 4, MvPolynomial.C (L' (i, j) s) * MvPolynomial.X s)ᵀ := by ext i j; simp
            rw [hT, Matrix.det_transpose, hdet']
        · exact ⟨L', lam, mu, fun i j => hr1 ▸ hL'_x i j, hdet', hne, h1, h2'⟩
      obtain ⟨L1, lam, mu, hL1x, hdet1, hne, hdep0, hdep1⟩ := hcol; let a2 : F := if lam ≠ 0 then 0 else -mu⁻¹
      let b2 : F := if lam ≠ 0 then lam⁻¹ else 0
      let R2 : Matrix (Fin 3) (Fin 3) F := ![![lam, a2, 0], ![mu, b2, 0], ![0, 0, 1]]
      have hR2_det : R2.det = 1 := by
        rw [Matrix.det_fin_three]; simp only [R2]
        by_cases hl : lam ≠ 0
        · simp [a2, b2, hl]
        · push Not at hl; have hmu := hne.resolve_left (not_not.mpr hl); simp [a2, b2, hl, inv_mul_cancel₀ hmu]
      let M' : (Fin 3 × Fin 3) → Fin 4 → F := fun ⟨i, j⟩ s => ∑ k : Fin 3, L1 (i, k) s * R2 k j
      refine ⟨M', c', hc', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j; simp only [M', Fin.sum_univ_three, hL1x, R2]
        fin_cases i <;> fin_cases j <;> simp [diagZeroPrefix]
      · have h0 := hdep0 0; simp [M', Fin.sum_univ_three, R2] at h0 ⊢; linear_combination h0
      · have h0 := hdep0 1; simp [M', Fin.sum_univ_three, R2] at h0 ⊢; linear_combination h0
      · have h0 := hdep1 0; simp [M', Fin.sum_univ_three, R2] at h0 ⊢; linear_combination h0
      · have h0 := hdep1 1; simp [M', Fin.sum_univ_three, R2] at h0 ⊢; linear_combination h0
      · let B1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) F) :=
          Matrix.of fun i j => ∑ s : Fin 4, MvPolynomial.C (L1 (i, j) s) * MvPolynomial.X s
        have hmul : (Matrix.of fun i j : Fin 3 =>
            ∑ s : Fin 4, MvPolynomial.C (M' (i, j) s) * MvPolynomial.X s) = B1 * R2.map MvPolynomial.C := by
          refine Matrix.ext fun i j => ?_
          simp only [M', B1, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => mul3_rearr _ _ _
        rw [hmul, Matrix.det_mul, ← ringHom_map_det, hR2_det, map_one, mul_one, hdet1]
    obtain ⟨M', c2, hc2, hMx, h00z, h00t, h10z, h10t, hdet2⟩ := hex_zero
    have hev2 : ∀ x y z t : F,
        (Matrix.of fun i j : Fin 3 => M' (i, j) 0 * x + M' (i, j) 1 * y + M' (i, j) 2 * z + M' (i, j) 3 * t).det =
        c2 * (x * y ^ 2 + y * t ^ 2 + z ^ 3) := by
      intro x y z t; have h := congrArg (MvPolynomial.eval ![x, y, z, t]) hdet2
      rw [map_mul, MvPolynomial.eval_C, eval_abvCubic, ringHom_map_det] at h
      have hM : (Matrix.of fun i j : Fin 3 =>
            M' (i, j) 0 * x + M' (i, j) 1 * y + M' (i, j) 2 * z + M' (i, j) 3 * t) =
          (Matrix.of fun i j : Fin 3 =>
            ∑ s : Fin 4, MvPolynomial.C (M' (i, j) s) * MvPolynomial.X s).map
            (MvPolynomial.eval ![x, y, z, t]) := by
        refine Matrix.ext fun i j => ?_
        simp [Fin.sum_univ_four]
      rw [hM]; exact h
    let u := M' (0, 0) 1; let v := M' (1, 0) 1
    have hlin_x : ∀ z t : F,
        u * (M' (1, 1) 1 + M' (1, 1) 2 * z + M' (1, 1) 3 * t) -
        v * (M' (0, 1) 1 + M' (0, 1) 2 * z + M' (0, 1) 3 * t) = c2 := by
      intro z t; have h1 := hev2 1 1 z t; have h0 := hev2 0 1 z t; rw [Matrix.det_fin_three] at h1 h0
      simp [hMx, diagZeroPrefix, h00z, h00t, h10z, h10t] at h1 h0; dsimp only [u, v]; linear_combination h1 - h0
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h0; push Not at h0
      have h := hlin_x 0 0; rw [h0.1, h0.2] at h; simp at h; exact hc2 h.symm
    have hlin_z : u * M' (1, 1) 2 = v * M' (0, 1) 2 := by
      have h0 := hlin_x 0 0; have h1 := hlin_x 1 0; linear_combination h1 - h0
    have hlin_t : u * M' (1, 1) 3 = v * M' (0, 1) 3 := by
      have h0 := hlin_x 0 0; have h1 := hlin_x 0 1; linear_combination h1 - h0
    have hzt_eq : ∀ z t : F,
        (M' (2, 0) 2 * z + M' (2, 0) 3 * t) *
        ((M' (0, 1) 2 * z + M' (0, 1) 3 * t) * (M' (1, 2) 2 * z + M' (1, 2) 3 * t) -
         (M' (0, 2) 2 * z + M' (0, 2) 3 * t) * (M' (1, 1) 2 * z + M' (1, 1) 3 * t)) = c2 * z ^ 3 := by
      intro z t; have h := hev2 0 0 z t; rw [Matrix.det_fin_three] at h
      simp [hMx, diagZeroPrefix, h00z, h00t, h10z, h10t] at h; linear_combination h
    have h20t : M' (2, 0) 3 = 0 := by
      by_contra hne
      have h := hzt_eq (-M' (2, 0) 3) (M' (2, 0) 2)
      have hz0 : M' (2, 0) 2 * (-M' (2, 0) 3) + M' (2, 0) 3 * M' (2, 0) 2 = 0 := by ring
      rw [hz0, zero_mul] at h; exact mul_ne_zero hc2 (pow_ne_zero 3 (neg_ne_zero.mpr hne)) h.symm
    have h20z_ne : M' (2, 0) 2 ≠ 0 := by
      intro h0; have h := hzt_eq 1 0; rw [h0, h20t] at h; simp at h; exact hc2 h.symm
    have hquad_zt : ∀ z t : F,
        (M' (0, 1) 2 * z + M' (0, 1) 3 * t) * (M' (1, 2) 2 * z + M' (1, 2) 3 * t) -
        (M' (0, 2) 2 * z + M' (0, 2) 3 * t) * (M' (1, 1) 2 * z + M' (1, 1) 3 * t) =
        (c2 / M' (2, 0) 2) * z ^ 2 := by
      intro z t
      by_cases hz : z = 0
      · subst hz
        have hp1 := hzt_eq 1 t; have hpm := hzt_eq (-1) t; rw [h20t] at hp1 hpm
        have h1 : (M' (0, 1) 2 * 1 + M' (0, 1) 3 * t) * (M' (1, 2) 2 * 1 + M' (1, 2) 3 * t) -
            (M' (0, 2) 2 * 1 + M' (0, 2) 3 * t) * (M' (1, 1) 2 * 1 + M' (1, 1) 3 * t) =
            c2 / M' (2, 0) 2 := by
          apply mul_left_cancel₀ h20z_ne; rw [mul_div_cancel₀ _ h20z_ne]; linear_combination hp1
        have hm : (M' (0, 1) 2 * (-1) + M' (0, 1) 3 * t) * (M' (1, 2) 2 * (-1) + M' (1, 2) 3 * t) -
            (M' (0, 2) 2 * (-1) + M' (0, 2) 3 * t) * (M' (1, 1) 2 * (-1) + M' (1, 1) 3 * t) =
            c2 / M' (2, 0) 2 := by
          apply mul_left_cancel₀ (neg_ne_zero.mpr h20z_ne)
          have : -(M' (2, 0) 2) * (c2 / M' (2, 0) 2) = -c2 := by rw [neg_mul, mul_div_cancel₀ _ h20z_ne]
          rw [this]; linear_combination hpm
        have h00 := hzt_eq 1 0; rw [h20t] at h00
        have hconst_eq : M' (0, 1) 2 * M' (1, 2) 2 - M' (0, 2) 2 * M' (1, 1) 2 = c2 / M' (2, 0) 2 := by
          apply mul_left_cancel₀ h20z_ne; rw [mul_div_cancel₀ _ h20z_ne]; linear_combination h00
        have h2t : 2 * (M' (0, 1) 3 * M' (1, 2) 3 - M' (0, 2) 3 * M' (1, 1) 3) * t ^ 2 = 0 := by
          linear_combination h1 + hm - 2 * hconst_eq
        have hcoeff0 : (M' (0, 1) 3 * M' (1, 2) 3 - M' (0, 2) 3 * M' (1, 1) 3) * t ^ 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h2t)).resolve_left h2
        simp; linear_combination hcoeff0
      · apply mul_left_cancel₀ (mul_ne_zero h20z_ne hz); have h := hzt_eq z t; rw [h20t] at h
        have hrhs : M' (2, 0) 2 * z * (c2 / M' (2, 0) 2 * z ^ 2) = c2 * z ^ 3 := by
          calc M' (2, 0) 2 * z * (c2 / M' (2, 0) 2 * z ^ 2)
              = (M' (2, 0) 2 * (c2 / M' (2, 0) 2)) * z ^ 3 := by ring
            _ = c2 * z ^ 3 := by rw [mul_div_cancel₀ _ h20z_ne]
        rw [hrhs]; linear_combination h
    have hc_div_ne : c2 / M' (2, 0) 2 ≠ 0 := div_ne_zero hc2 h20z_ne
    have h3zero : M' (0, 1) 3 = 0 ∧ M' (1, 1) 3 = 0 ∧ u * M' (1, 2) 3 = v * M' (0, 2) 3 := by
      have hstep : ∀ a b w : F, w ≠ 0 →
          (∀ z t : F, (a * z + b * t) * ((u * M' (1, 2) 2 - v * M' (0, 2) 2) * z +
            (u * M' (1, 2) 3 - v * M' (0, 2) 3) * t) = w * z ^ 2) →
          b = 0 ∧ u * M' (1, 2) 3 = v * M' (0, 2) 3 := by
        intro a b w hw hfac
        have hb0 : b = 0 := by
          by_contra hne; have h := hfac (-b) a
          rw [show a * (-b) + b * a = 0 by ring, zero_mul] at h
          exact mul_ne_zero hw (pow_ne_zero 2 (neg_ne_zero.mpr hne)) h.symm
        have ha_ne : a ≠ 0 := fun h0 => by
          have h := hfac 1 0; rw [h0, hb0] at h; simp at h; exact hw h.symm
        have h1 := hfac 1 1; have h0 := hfac 1 0; rw [hb0] at h1 h0
        have hd : a * (u * M' (1, 2) 3 - v * M' (0, 2) 3) = 0 := by linear_combination h1 - h0
        exact ⟨hb0, sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ha_ne)⟩
      rcases huv_ne with hu | hv
      · obtain ⟨h01t, h12t⟩ := hstep (M' (0, 1) 2) (M' (0, 1) 3) (u * (c2 / M' (2, 0) 2)) (mul_ne_zero hu hc_div_ne)
          fun z t => by
            linear_combination u * hquad_zt z t + (M' (0, 2) 2 * z + M' (0, 2) 3 * t) * (z * hlin_z + t * hlin_t)
        exact ⟨h01t, by rw [h01t, mul_zero] at hlin_t; exact (mul_eq_zero.mp hlin_t).resolve_left hu, h12t⟩
      · obtain ⟨h11t, h12t⟩ := hstep (M' (1, 1) 2) (M' (1, 1) 3) (v * (c2 / M' (2, 0) 2)) (mul_ne_zero hv hc_div_ne)
          fun z t => by
            linear_combination v * hquad_zt z t + (M' (1, 2) 2 * z + M' (1, 2) 3 * t) * (z * hlin_z + t * hlin_t)
        exact ⟨by rw [h11t, mul_zero] at hlin_t; exact (mul_eq_zero.mp hlin_t.symm).resolve_left hv, h11t, h12t⟩
    have hyt : ∀ t : F,
        (M' (0, 0) 1 * M' (1, 1) 1 - M' (0, 1) 1 * M' (1, 0) 1) * (M' (2, 2) 1 + M' (2, 2) 3 * t) -
        (M' (0, 0) 1 * (M' (1, 2) 1 + M' (1, 2) 3 * t) - (M' (0, 2) 1 + M' (0, 2) 3 * t) * M' (1, 0) 1) *
          (M' (2, 1) 1 + M' (2, 1) 3 * t) +
        (M' (0, 1) 1 * (M' (1, 2) 1 + M' (1, 2) 3 * t) - (M' (0, 2) 1 + M' (0, 2) 3 * t) * M' (1, 1) 1) *
          M' (2, 0) 1 = c2 * t ^ 2 := by
      intro t; have h := hev2 0 1 0 t; rw [Matrix.det_fin_three] at h
      simp [hMx, diagZeroPrefix, h00t, h10t, h20t, h3zero.1, h3zero.2.1] at h; linear_combination h
    have h0 := hyt 0; have hp := hyt 1; have hm := hyt (-1)
    have h2c : 2 * c2 = 0 := by
      have hkill : u * M' (1, 2) 3 - v * M' (0, 2) 3 = 0 := sub_eq_zero.mpr h3zero.2.2; dsimp only [u, v] at hkill
      linear_combination -hp - hm + 2 * h0 - 2 * M' (2, 1) 3 * hkill
    exact mul_ne_zero h2 hc2 h2c
  · exact abvCubic_not_linear_det3_rank2 h2 L' hc' (fun i j => by rw [hL'_x, hr2]) heval'

/-- **Unconditional No Size-3 Representation (`abvCubic_not_hasDetRep_three`):**
Over every field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `¬ HasDetRep F (abvCubic F) 3`. -/
theorem abvCubic_not_hasDetRep_three {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ HasDetRep F (abvCubic F) 3 := by
  rintro ⟨rep⟩; have hhom := abvCubic_isHomogeneous F
  have hf_ne : abvCubic F ≠ 0 := fun h0 => by
    have h := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) h0; rw [eval_abvCubic, map_zero] at h; simp at h
  have hf0 : MvPolynomial.eval 0 (abvCubic F) = 0 := eval_zero_of_isHomogeneous hhom (by omega)
  obtain ⟨rep', hconst', hr_lt⟩ := normalize_affineDetRep_constPart rep hf0; set r := rep.constPart.rank
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · obtain ⟨rep3, h0⟩ := affineDetRep_corank_eq_deg_hasDetRep hhom rep' hconst' (by omega) (by omega)
    have hdet3 : (Matrix.of fun i j : Fin 3 =>
        ∑ s : Fin 4, MvPolynomial.C (rep3.linPart (i, j) s) * MvPolynomial.X s).det =
        MvPolynomial.C (1 : F) * abvCubic F := by
      have hd := rep3.det_eq; rw [h0] at hd; simpa using hd
    exact abvCubic_not_linear_det3 h2 rep3.linPart one_ne_zero hdet3
  · rw [hr1] at hconst'
    obtain ⟨rep2, _, _, _, hf_eq⟩ := affineDetRep_corank2_cubic_decomp (by omega : 2 ≤ 3) hhom rep' hconst'
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (3 - 2)) (fun b _ hb => absurd (Fin.ext (by omega)) hb)
      (fun h => absurd (Finset.mem_univ _) h)] at hf_eq
    have hker2 : ∀ v : Fin 4 → F,
        rep2.linForm ⟨2, by omega⟩ ⟨0, by omega⟩ v = 0 → MvPolynomial.eval v (abvCubic F) = 0 := by
      intro v hv; have h := congrArg (MvPolynomial.eval v) hf_eq; rw [map_mul, AffineDetRep.eval_linPoly] at h
      have hv' : rep2.linForm ⟨(⟨0, by omega⟩ : Fin (3 - 2)).val + 2, by omega⟩ ⟨0, by omega⟩ v = 0 := hv
      rw [hv', zero_mul] at h; exact h
    have hdim3 : 3 ≤ Module.finrank F (LinearMap.ker (rep2.linForm ⟨2, by omega⟩ ⟨0, by omega⟩)) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (rep2.linForm ⟨2, by omega⟩ ⟨0, by omega⟩)
      have hr_le : Module.finrank F (LinearMap.range (rep2.linForm ⟨2, by omega⟩ ⟨0, by omega⟩)) ≤ 1 := by
        calc Module.finrank F _ ≤ Module.finrank F F := Submodule.finrank_le _
          _ = 1 := Module.finrank_self F
      rw [Module.finrank_fin_fun] at hrn; omega
    have hdim2 := (abvCubic_unique_plane h2 _ (by omega) (fun v hv => hker2 v (LinearMap.mem_ker.mp hv))).2; omega
  · have hreg : rep.constPart.rank + 1 = 3 := by omega
    obtain ⟨K, hK_sing, hcard_le⟩ := abv_thm1_2_regular hhom (by omega) rep hreg
    let P1 : Submodule F (Fin 4 → F) := Submodule.span F {Pi.single (0 : Fin 4) (1 : F)}
    have hK_le : K ≤ P1 := fun v hv => by
      obtain ⟨hy, hz, ht⟩ := (abvCubic_singLocus_iff h3 v).mp (hK_sing v hv)
      have hv_eq : v = v 0 • Pi.single (0 : Fin 4) (1 : F) := by ext i; fin_cases i <;> simp [hy, hz, ht]
      rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hK_dim : Module.finrank F K ≤ 1 :=
      le_trans (Submodule.finrank_mono hK_le) (le_trans (finrank_span_le_card _) (by simp))
    have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4; rw [h4] at hcard_le; omega

/-- Helper: polynomial expansion of `det(diag(0, 1, 1, 1) + T * Z)` over any commutative ring. -/
private theorem det4_reg_ring_id {A : Type*} [CommRing A]
    (T z01 z02 z03 z10 z20 z30 z11 z12 z13 z21 z22 z23 z31 z32 z33 : A) :
    (Matrix.of ![![(0 : A), z01 * T, z02 * T, z03 * T], ![z10 * T, 1 + z11 * T, z12 * T, z13 * T],
        ![z20 * T, z21 * T, 1 + z22 * T, z23 * T],
        ![z30 * T, z31 * T, z32 * T, 1 + z33 * T]] : Matrix (Fin 4) (Fin 4) A).det =
      (-(z01 * z10 + z02 * z20 + z03 * z30)) * T ^ 2 +
      (-z01 * (z10 * (z22 + z33) - z20 * z12 - z30 * z13) +
       z02 * (z10 * z21 - z20 * (z11 + z33) + z30 * z23) -
       z03 * (-z10 * z31 - z20 * z32 + z30 * (z11 + z22))) * T ^ 3 +
      (-z01 * (z10 * (z22 * z33 - z23 * z32) - z20 * (z12 * z33 - z13 * z32) +
          z30 * (z12 * z23 - z13 * z22)) +
       z02 * (z10 * (z21 * z33 - z23 * z31) - z20 * (z11 * z33 - z13 * z31) + z30 * (z11 * z23 - z13 * z21)) -
       z03 * (z10 * (z21 * z32 - z22 * z31) - z20 * (z11 * z32 - z12 * z31) +
          z30 * (z11 * z22 - z12 * z21))) * T ^ 4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [Matrix.det_fin_three, Fin.succAbove]; ring

/-- Helper: `T^3` coefficient of `det(diag(0, 1, 1, 1) + T * Z)` when `Z 0 0 = 0`. -/
private theorem coeff_three_det_fin_four_reg {F : Type*} [Field F]
    (z01 z02 z03 z10 z20 z30 z11 z12 z13 z21 z22 z23 z31 z32 z33 : F) :
    ((Matrix.of ![![(0 : Polynomial F), Polynomial.C z01 * Polynomial.X, Polynomial.C z02 * Polynomial.X,
          Polynomial.C z03 * Polynomial.X],
        ![Polynomial.C z10 * Polynomial.X, 1 + Polynomial.C z11 * Polynomial.X,
          Polynomial.C z12 * Polynomial.X, Polynomial.C z13 * Polynomial.X],
        ![Polynomial.C z20 * Polynomial.X, Polynomial.C z21 * Polynomial.X,
          1 + Polynomial.C z22 * Polynomial.X, Polynomial.C z23 * Polynomial.X],
        ![Polynomial.C z30 * Polynomial.X, Polynomial.C z31 * Polynomial.X,
          Polynomial.C z32 * Polynomial.X, 1 + Polynomial.C z33 * Polynomial.X]] :
      Matrix (Fin 4) (Fin 4) (Polynomial F)).det).coeff 3 =
    -z01 * (z10 * (z22 + z33) - z20 * z12 - z30 * z13) +
     z02 * (z10 * z21 - z20 * (z11 + z33) + z30 * z23) -
     z03 * (-z10 * z31 - z20 * z32 + z30 * (z11 + z22)) := by
  rw [det4_reg_ring_id]
  simp only [← map_add, ← map_sub, ← map_mul, ← map_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; simp

/-- Helper: evaluate an `AffineDetRep` along an `R`-algebra map `MvPolynomial.aeval φ`
without creating a `CommRing`/`Field` diamond across `Matrix.det`. -/
private theorem affineDetRep_aeval_det {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {σ : Type*} [Fintype σ] {f : MvPolynomial σ R} {m : ℕ}
    (rep : AffineDetRep R f m) (φ : σ → S) (M : Matrix (Fin m) (Fin m) S)
    (hM : ∀ i j, MvPolynomial.aeval φ (MvPolynomial.C (rep.constPart i j) +
      ∑ s : σ, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s) = M i j) :
    M.det = MvPolynomial.aeval φ f := by
  have h := congrArg (MvPolynomial.aeval φ) rep.det_eq; rw [algHom_map_det] at h
  have heq : (Matrix.of fun i j => MvPolynomial.C (rep.constPart i j) +
      ∑ s : σ, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s).map
      (MvPolynomial.aeval φ) = M := Matrix.ext fun i j => by
    rw [Matrix.map_apply, Matrix.of_apply]; exact hM i j
  rw [heq] at h; exact h

/-- Helper: degree-3 homogeneous identity for a standardized rank-3 size-4 representation. -/
private theorem abvCubic_not_hasDetRep_four_std_deg3 {F : Type*} [Field F]
    (rep2 : AffineDetRep F (abvCubic F) 4)
    (hconst2 : rep2.constPart = diagZeroPrefix F 4 3)
    (h00_2 : ∀ s, rep2.linPart (0, 0) s = 0)
    (hrow0_x : ∀ j : Fin 3, rep2.linPart (0, j.succ) 0 = 0)
    (hcol0_std : ∀ j : Fin 3, ∀ s : Fin 4,
      rep2.linPart (j.succ, 0) s = if s = (![2, 1, 3] : Fin 3 → Fin 4) j then 1 else 0)
    (hz12_z : rep2.linPart (0, 1) 2 = 0) (hz13_y : rep2.linPart (0, 2) 1 = 0)
    (hz14_t : rep2.linPart (0, 3) 3 = 0)
    (hz13_z : rep2.linPart (0, 2) 2 = -rep2.linPart (0, 1) 1)
    (hz14_z : rep2.linPart (0, 3) 2 = -rep2.linPart (0, 1) 3)
    (hz14_y : rep2.linPart (0, 3) 1 = -rep2.linPart (0, 2) 3) :
    ∀ x y z t : F,
      let α := rep2.linPart (0, 1) 3;
      let β := rep2.linPart (0, 1) 1;
      let γ := rep2.linPart (0, 2) 3;
      let Z (i j : Fin 4) : F := rep2.linForm i j ![x, y, z, t];
      -(β * y + α * t) * (z * (Z 2 2 + Z 3 3) - y * Z 1 2 - t * Z 1 3) +
       (-β * z + γ * t) * (z * Z 2 1 - y * (Z 1 1 + Z 3 3) + t * Z 2 3) -
       (-γ * y - α * z) * (-z * Z 3 1 - y * Z 3 2 + t * (Z 1 1 + Z 2 2)) =
      x * y ^ 2 + y * t ^ 2 + z ^ 3 := by
  intro x y z t; let α := rep2.linPart (0, 1) 3; let β := rep2.linPart (0, 1) 1; let γ := rep2.linPart (0, 2) 3
  let φ : Fin 4 → Polynomial F :=
    ![Polynomial.C x * Polynomial.X, Polynomial.C y * Polynomial.X,
      Polynomial.C z * Polynomial.X, Polynomial.C t * Polynomial.X]
  have hrhs : (MvPolynomial.aeval φ (abvCubic F)).coeff 3 = x * y ^ 2 + y * t ^ 2 + z ^ 3 := by
    have hpoly : MvPolynomial.aeval φ (abvCubic F) =
        Polynomial.C (x * y ^ 2 + y * t ^ 2 + z ^ 3) * Polynomial.X ^ 3 := by
      simp only [abvCubic, map_add, map_mul, map_pow, MvPolynomial.aeval_X, φ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hpoly, Polynomial.coeff_C_mul_X_pow, ite_pos rfl]
  have hlin_map : ∀ i j : Fin 4,
      MvPolynomial.aeval φ (MvPolynomial.C (rep2.constPart i j) +
        ∑ s : Fin 4, MvPolynomial.C (rep2.linPart (i, j) s) * MvPolynomial.X s) =
      Polynomial.C (rep2.constPart i j) + Polynomial.C (rep2.linForm i j ![x, y, z, t]) * Polynomial.X := by
    intro i j
    simp only [map_add, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      MvPolynomial.aeval_X, AffineDetRep.linForm, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_four, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcol_ev : rep2.linForm 1 0 ![x, y, z, t] = z ∧
      rep2.linForm 2 0 ![x, y, z, t] = y ∧ rep2.linForm 3 0 ![x, y, z, t] = t := by
    have h10 : ∀ s : Fin 4, rep2.linPart (1, 0) s = if s = 2 then 1 else 0 := hcol0_std 0
    have h20 : ∀ s : Fin 4, rep2.linPart (2, 0) s = if s = 1 then 1 else 0 := hcol0_std 1
    have h30 : ∀ s : Fin 4, rep2.linPart (3, 0) s = if s = 3 then 1 else 0 := hcol0_std 2
    refine ⟨by simp [AffineDetRep.linForm, h10], by simp [AffineDetRep.linForm, h20],
            by simp [AffineDetRep.linForm, h30]⟩
  have hrow_ev : rep2.linForm 0 0 ![x, y, z, t] = 0 ∧
      rep2.linForm 0 1 ![x, y, z, t] = β * y + α * t ∧
      rep2.linForm 0 2 ![x, y, z, t] = -β * z + γ * t ∧
      rep2.linForm 0 3 ![x, y, z, t] = -γ * y - α * z := by
    have hx1 : rep2.linPart (0, 1) 0 = 0 := hrow0_x 0; have hx2 : rep2.linPart (0, 2) 0 = 0 := hrow0_x 1
    have hx3 : rep2.linPart (0, 3) 0 = 0 := hrow0_x 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [AffineDetRep.linForm, h00_2]
    · simp [AffineDetRep.linForm, Fin.sum_univ_four, hx1, hz12_z, α, β]
    · simp [AffineDetRep.linForm, Fin.sum_univ_four, hx2, hz13_y, hz13_z, β, γ]
    · simp [AffineDetRep.linForm, Fin.sum_univ_four, hx3, hz14_t, hz14_z, hz14_y, α, γ]; ring
  let M4 : Matrix (Fin 4) (Fin 4) (Polynomial F) :=
    Matrix.of ![![(0 : Polynomial F), Polynomial.C (β * y + α * t) * Polynomial.X,
        Polynomial.C (-β * z + γ * t) * Polynomial.X,
        Polynomial.C (-γ * y - α * z) * Polynomial.X],
      ![Polynomial.C z * Polynomial.X, 1 + Polynomial.C (rep2.linForm 1 1 ![x, y, z, t]) * Polynomial.X,
        Polynomial.C (rep2.linForm 1 2 ![x, y, z, t]) * Polynomial.X,
        Polynomial.C (rep2.linForm 1 3 ![x, y, z, t]) * Polynomial.X],
      ![Polynomial.C y * Polynomial.X, Polynomial.C (rep2.linForm 2 1 ![x, y, z, t]) * Polynomial.X,
        1 + Polynomial.C (rep2.linForm 2 2 ![x, y, z, t]) * Polynomial.X,
        Polynomial.C (rep2.linForm 2 3 ![x, y, z, t]) * Polynomial.X],
      ![Polynomial.C t * Polynomial.X, Polynomial.C (rep2.linForm 3 1 ![x, y, z, t]) * Polynomial.X,
        Polynomial.C (rep2.linForm 3 2 ![x, y, z, t]) * Polynomial.X,
        1 + Polynomial.C (rep2.linForm 3 3 ![x, y, z, t]) * Polynomial.X]]
  have hM4_det : M4.det = MvPolynomial.aeval φ (abvCubic F) :=
    affineDetRep_aeval_det rep2 φ M4 fun i j => by
      rw [hlin_map]; have h10 := hcol_ev.1; have h20 := hcol_ev.2.1; have h30 := hcol_ev.2.2
      have h00 := hrow_ev.1; have h01 := hrow_ev.2.1; have h02 := hrow_ev.2.2.1; have h03 := hrow_ev.2.2.2
      fin_cases i <;> fin_cases j <;>
        simp [M4, hconst2, diagZeroPrefix, h00, h01, h02, h03, h10, h20, h30]
  have hsub : M4.det.coeff 3 = x * y ^ 2 + y * t ^ 2 + z ^ 3 :=
    (congrArg (fun p : Polynomial F => p.coeff 3) hM4_det).trans hrhs
  have hc3 := coeff_three_det_fin_four_reg (β * y + α * t) (-β * z + γ * t) (-γ * y - α * z)
    z y t (rep2.linForm 1 1 ![x, y, z, t]) (rep2.linForm 1 2 ![x, y, z, t])
    (rep2.linForm 1 3 ![x, y, z, t]) (rep2.linForm 2 1 ![x, y, z, t])
    (rep2.linForm 2 2 ![x, y, z, t]) (rep2.linForm 2 3 ![x, y, z, t])
    (rep2.linForm 3 1 ![x, y, z, t]) (rep2.linForm 3 2 ![x, y, z, t])
    (rep2.linForm 3 3 ![x, y, z, t])
  exact hc3.symm.trans hsub

/-- Helper: contradiction for a standardized rank-3 size-4 representation of `abvCubic F`. -/
private theorem abvCubic_not_hasDetRep_four_std {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0) (rep2 : AffineDetRep F (abvCubic F) 4)
    (hconst2 : rep2.constPart = diagZeroPrefix F 4 3)
    (h00_2 : ∀ s, rep2.linPart (0, 0) s = 0)
    (hrow0_x : ∀ j : Fin 3, rep2.linPart (0, j.succ) 0 = 0)
    (hcol0_std : ∀ j : Fin 3, ∀ s : Fin 4,
      rep2.linPart (j.succ, 0) s = if s = (![2, 1, 3] : Fin 3 → Fin 4) j then 1 else 0) :
    False := by
  have hhom := abvCubic_isHomogeneous F; let ord : Fin 3 → Fin 4 := ![2, 1, 3]
  obtain ⟨_, hquad2⟩ := affineDetRep_regular_deg1_deg2 hhom (by omega) rep2 hconst2
  have hq_ev : ∀ y z t : F,
      (rep2.linPart (0, 1) 1 * y + rep2.linPart (0, 1) 2 * z + rep2.linPart (0, 1) 3 * t) * z +
      (rep2.linPart (0, 2) 1 * y + rep2.linPart (0, 2) 2 * z + rep2.linPart (0, 2) 3 * t) * y +
      (rep2.linPart (0, 3) 1 * y + rep2.linPart (0, 3) 2 * z + rep2.linPart (0, 3) 3 * t) * t = 0 := by
    intro y z t; have h := congrArg (MvPolynomial.eval ![0, y, z, t]) hquad2
    have h10 : ∀ s : Fin 4, rep2.linPart (1, 0) s = if s = 2 then 1 else 0 := hcol0_std 0
    have h20 : ∀ s : Fin 4, rep2.linPart (2, 0) s = if s = 1 then 1 else 0 := hcol0_std 1
    have h30 : ∀ s : Fin 4, rep2.linPart (3, 0) s = if s = 3 then 1 else 0 := hcol0_std 2
    have hx1 : rep2.linPart (0, 1) 0 = 0 := hrow0_x 0; have hx2 : rep2.linPart (0, 2) 0 = 0 := hrow0_x 1
    have hx3 : rep2.linPart (0, 3) 0 = 0 := hrow0_x 2
    simp [AffineDetRep.eval_linPoly, AffineDetRep.linForm, Fin.sum_univ_three, Fin.sum_univ_four,
      h10, h20, h30, hx1, hx2, hx3] at h
    linear_combination h
  let α := rep2.linPart (0, 1) 3; let β := rep2.linPart (0, 1) 1; let γ := rep2.linPart (0, 2) 3
  have hz12_z : rep2.linPart (0, 1) 2 = 0 := by simpa using hq_ev 0 1 0
  have hz13_y : rep2.linPart (0, 2) 1 = 0 := by simpa using hq_ev 1 0 0
  have hz14_t : rep2.linPart (0, 3) 3 = 0 := by simpa using hq_ev 0 0 1
  have hz13_z : rep2.linPart (0, 2) 2 = -β := by have h := hq_ev 1 1 0; rw [hz12_z, hz13_y] at h; linear_combination h
  have hz14_z : rep2.linPart (0, 3) 2 = -α := by have h := hq_ev 0 1 1; rw [hz12_z, hz14_t] at h; linear_combination h
  have hz14_y : rep2.linPart (0, 3) 1 = -γ := by have h := hq_ev 1 0 1; rw [hz13_y, hz14_t] at h; linear_combination h
  have hdeg3 := abvCubic_not_hasDetRep_four_std_deg3 rep2 hconst2 h00_2 hrow0_x hcol0_std
    hz12_z hz13_y hz14_t hz13_z hz14_z hz14_y
  have hx_deg1 : ∀ y z t : F,
      (β * rep2.linPart (1, 2) 0 - γ * rep2.linPart (3, 2) 0) * y ^ 2 +
      (-β * rep2.linPart (2, 1) 0 - α * rep2.linPart (3, 1) 0) * z ^ 2 +
      (α * rep2.linPart (1, 3) 0 + γ * rep2.linPart (2, 3) 0) * t ^ 2 +
      (β * (rep2.linPart (1, 1) 0 - rep2.linPart (2, 2) 0) -
        γ * rep2.linPart (3, 1) 0 - α * rep2.linPart (3, 2) 0) * (y * z) +
      (γ * (rep2.linPart (2, 2) 0 - rep2.linPart (3, 3) 0) +
        α * rep2.linPart (1, 2) 0 + β * rep2.linPart (1, 3) 0) * (y * t) +
      (α * (rep2.linPart (1, 1) 0 - rep2.linPart (3, 3) 0) +
        γ * rep2.linPart (2, 1) 0 - β * rep2.linPart (2, 3) 0) * (z * t) = y ^ 2 := by
    intro y z t; have h1 := hdeg3 1 y z t; have h0 := hdeg3 0 y z t
    simp only [AffineDetRep.linForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h0
    linear_combination h1 - h0
  have he1 : β * rep2.linPart (1, 2) 0 - γ * rep2.linPart (3, 2) 0 = 1 := by simpa using hx_deg1 1 0 0
  have he2 : -β * rep2.linPart (2, 1) 0 - α * rep2.linPart (3, 1) 0 = 0 := by simpa using hx_deg1 0 1 0
  have he3 : α * rep2.linPart (1, 3) 0 + γ * rep2.linPart (2, 3) 0 = 0 := by simpa using hx_deg1 0 0 1
  have he4 : β * (rep2.linPart (1, 1) 0 - rep2.linPart (2, 2) 0) -
      γ * rep2.linPart (3, 1) 0 - α * rep2.linPart (3, 2) 0 = 0 := by
    have h := hx_deg1 1 1 0; linear_combination h - he1 - he2
  have he5 : γ * (rep2.linPart (2, 2) 0 - rep2.linPart (3, 3) 0) +
      α * rep2.linPart (1, 2) 0 + β * rep2.linPart (1, 3) 0 = 0 := by
    have h := hx_deg1 1 0 1; linear_combination h - he1 - he3
  have he6 : α * (rep2.linPart (1, 1) 0 - rep2.linPart (3, 3) 0) +
      γ * rep2.linPart (2, 1) 0 - β * rep2.linPart (2, 3) 0 = 0 := by
    have h := hx_deg1 0 1 1; linear_combination h - he2 - he3
  have hα0 : α = 0 := by
    have hsq : α ^ 2 = 0 := by
      linear_combination -α ^ 2 * he1 + (α * γ * he4 + α * β * he5 - β * γ * he6 - β ^ 2 * he3 - γ ^ 2 * he2)
    exact eq_zero_of_pow_eq_zero hsq
  by_cases hγ : γ ≠ 0
  · have h0 := rep2.det_evalAt ![0, 0, γ, β]; rw [eval_abvCubic] at h0
    have hrow0_zero : ∀ j : Fin 4, rep2.evalAt ![0, 0, γ, β] 0 j = 0 := by
      intro j
      fin_cases j
      · simp [AffineDetRep.evalAt, hconst2, diagZeroPrefix, h00_2]
      · simp [AffineDetRep.evalAt, hconst2, diagZeroPrefix, Fin.sum_univ_four, hz12_z, α, hα0]
      · simp [AffineDetRep.evalAt, hconst2, diagZeroPrefix, Fin.sum_univ_four, hz13_z, β, γ]; ring
      · simp [AffineDetRep.evalAt, hconst2, diagZeroPrefix, Fin.sum_univ_four, hz14_t, hz14_z, α, hα0]
    rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0_zero] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, add_zero] at h0
    exact pow_ne_zero 3 hγ h0.symm
  · -- Subcase 2: `α = 0 ∧ γ = 0` — `he1` gives `β ≠ 0`; close via the exact `3 × 3` determinant
    push Not at hγ
    have hβ : β ≠ 0 := fun h0 => by rw [h0, hγ] at he1; simp at he1
    have h21_23 : ∀ z t : F,
        -β * z * (z * (rep2.linPart (2, 1) 2 * z + rep2.linPart (2, 1) 3 * t) +
                  t * (rep2.linPart (2, 3) 2 * z + rep2.linPart (2, 3) 3 * t)) = z ^ 3 := by
      intro z t; have h := hdeg3 0 0 z t; have hα0' : rep2.linPart (0, 1) 3 = 0 := hα0
      have hγ' : rep2.linPart (0, 2) 3 = 0 := hγ
      simp only [hα0', hγ', AffineDetRep.linForm, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      dsimp only [β]; linear_combination h
    have hp32 : -β * rep2.linPart (2, 1) 2 = 1 := by simpa using h21_23 1 0
    have hq34 : rep2.linPart (2, 3) 3 = 0 := by
      have h1 := h21_23 1 1; have hm := h21_23 1 (-1); have h0 := h21_23 1 0
      have h2q : (-2 * β) * rep2.linPart (2, 3) 3 = 0 := by linear_combination h1 + hm - 2 * h0
      exact (mul_eq_zero.mp h2q).resolve_left (mul_ne_zero (neg_ne_zero.mpr h2) hβ)
    have hq32_p34 : rep2.linPart (2, 1) 3 + rep2.linPart (2, 3) 2 = 0 := by
      have h1 := h21_23 1 1; have hm := h21_23 1 (-1)
      have h2s : (-2 * β) * (rep2.linPart (2, 1) 3 + rep2.linPart (2, 3) 2) = 0 := by linear_combination h1 - hm
      exact (mul_eq_zero.mp h2s).resolve_left (mul_ne_zero (neg_ne_zero.mpr h2) hβ)
    have h12_13 : ∀ y t : F,
        β * y * (y * (rep2.linPart (1, 2) 1 * y + rep2.linPart (1, 2) 3 * t) +
                 t * (rep2.linPart (1, 3) 1 * y + rep2.linPart (1, 3) 3 * t)) = y * t ^ 2 := by
      intro y t; have h := hdeg3 0 y 0 t; have hα0' : rep2.linPart (0, 1) 3 = 0 := hα0
      have hγ' : rep2.linPart (0, 2) 3 = 0 := hγ
      simp only [hα0', hγ', AffineDetRep.linForm, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      dsimp only [β]; linear_combination h
    have hq24 : β * rep2.linPart (1, 3) 3 = 1 := by
      have h0 := h12_13 1 0; have h1 := h12_13 1 1; have hm := h12_13 1 (-1)
      have h2q : 2 * (β * rep2.linPart (1, 3) 3 - 1) = 0 := by linear_combination h1 + hm - 2 * h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2q).resolve_left h2)
    let ψ : Fin 4 → Polynomial F := ![0, 0, Polynomial.X, 1]
    let Mψ : Matrix (Fin 4) (Fin 4) (Polynomial F) := Matrix.of fun i k =>
      Polynomial.C (rep2.constPart i k) +
        Polynomial.C (rep2.linPart (i, k) 2) * Polynomial.X +
        Polynomial.C (rep2.linPart (i, k) 3)
    have hMψ_det : Mψ.det = Polynomial.X ^ 3 := by
      have hdet := affineDetRep_aeval_det rep2 ψ Mψ fun i k => by simp [Mψ, Fin.sum_univ_four, ψ]; ring
      have hrhs_ψ : MvPolynomial.aeval ψ (abvCubic F) = Polynomial.X ^ 3 := by simp [abvCubic, ψ]
      exact hdet.trans hrhs_ψ
    let D : Matrix (Fin 3) (Fin 3) (Polynomial F) :=
      Matrix.of ![![Polynomial.X,
          1 + Polynomial.C (rep2.linPart (1, 1) 2) * Polynomial.X + Polynomial.C (rep2.linPart (1, 1) 3),
          Polynomial.C (rep2.linPart (1, 3) 2) * Polynomial.X + Polynomial.C (rep2.linPart (1, 3) 3)],
        ![0, Polynomial.C (rep2.linPart (2, 1) 2) * Polynomial.X + Polynomial.C (rep2.linPart (2, 1) 3),
          Polynomial.C (rep2.linPart (2, 3) 2) * Polynomial.X],
        ![1, Polynomial.C (rep2.linPart (3, 1) 2) * Polynomial.X + Polynomial.C (rep2.linPart (3, 1) 3),
          1 + Polynomial.C (rep2.linPart (3, 3) 2) * Polynomial.X + Polynomial.C (rep2.linPart (3, 3) 3)]]
    have hfac_ψ : (-Polynomial.C β * Polynomial.X) * D.det = Polynomial.X ^ 3 := by
      symm; rw [← hMψ_det, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hent0 : ∀ j : Fin 4, Mψ 0 j = if j = 2 then -Polynomial.C β * Polynomial.X else 0 := by
        intro j; fin_cases j <;>
          simp [Mψ, hconst2, diagZeroPrefix, h00_2, hz12_z, hz14_t, hz13_z, hz14_z, α, β, γ, hα0, hγ]
      have hsubD : Mψ.submatrix Fin.succ (Fin.succAbove (2 : Fin 4)) = D := by
        have h10 : ∀ s : Fin 4, rep2.linPart (1, 0) s = if s = 2 then 1 else 0 := hcol0_std 0
        have h20 : ∀ s : Fin 4, rep2.linPart (2, 0) s = if s = 1 then 1 else 0 := hcol0_std 1
        have h30 : ∀ s : Fin 4, rep2.linPart (3, 0) s = if s = 3 then 1 else 0 := hcol0_std 2
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [Mψ, D, hconst2, diagZeroPrefix, h10, h20, h30, hq34, Fin.succAbove]
      simp [hent0, hsubD]
    have hD_eq : (-Polynomial.C β) * D.det = Polynomial.X ^ 2 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := F))
      have h1 : Polynomial.X * ((-Polynomial.C β) * D.det) = (-Polynomial.C β * Polynomial.X) * D.det := by ring
      rw [h1, hfac_ψ]; ring
    have hq32 : rep2.linPart (2, 1) 3 = 0 := by
      have he0 := congrArg (Polynomial.eval 0) hD_eq; rw [Matrix.det_fin_three] at he0; simp [D] at he0
      exact (he0.resolve_left hβ).resolve_left (fun h0 => by rw [h0, mul_zero] at hq24; exact zero_ne_one hq24)
    have hp34 : rep2.linPart (2, 3) 2 = 0 := by linear_combination hq32_p34 - hq32
    have hD_det_eq : (-Polynomial.C β) * D.det =
        Polynomial.C (β * rep2.linPart (2, 1) 2 * rep2.linPart (1, 3) 3) * Polynomial.X +
        Polynomial.X ^ 2 *
          ((-Polynomial.C β) * Polynomial.C (rep2.linPart (2, 1) 2) *
            (1 + Polynomial.C (rep2.linPart (3, 3) 2) * Polynomial.X +
              Polynomial.C (rep2.linPart (3, 3) 3) - Polynomial.C (rep2.linPart (1, 3) 2))) := by
      rw [Matrix.det_fin_three]; simp [D, hq32, hp34]; ring
    have hfinal : β * rep2.linPart (2, 1) 2 * rep2.linPart (1, 3) 3 = 0 := by
      have hc1 := congrArg (fun p : Polynomial F => p.coeff 1) (hD_det_eq.symm.trans hD_eq)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_X_pow_mul', ite_neg (by omega), add_zero, Polynomial.coeff_X_pow,
        ite_neg (by decide)] at hc1
      exact hc1
    have hcontra : β * (β * rep2.linPart (2, 1) 2 * rep2.linPart (1, 3) 3) = -1 := by
      linear_combination -hq24 + rep2.linPart (1, 3) 3 * (-β * hp32)
    rw [hfinal, mul_zero] at hcontra; exact one_ne_zero (neg_eq_zero.mp hcontra.symm)

/-- **Unconditional No Size-4 Representation (`abvCubic_not_hasDetRep_four`):**
Over every field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `¬ HasDetRep F (abvCubic F) 4`.
Handles all four constant-part ranks `r ∈ {0, 1, 2, 3}`, including the degenerate `α = γ = 0, β ≠ 0`
subcase in rank `3` via an explicit `3 × 3` determinant degree-4 obstruction. -/
theorem abvCubic_not_hasDetRep_four {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ HasDetRep F (abvCubic F) 4 := by
  classical
  rintro ⟨rep⟩; have hhom := abvCubic_isHomogeneous F
  have hf_ne : abvCubic F ≠ 0 := fun h0 => by
    have h := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) h0; rw [eval_abvCubic, map_zero] at h; simp at h
  have hf0 : MvPolynomial.eval 0 (abvCubic F) = 0 := eval_zero_of_isHomogeneous hhom (by omega)
  obtain ⟨rep', hconst', hr_lt⟩ := normalize_affineDetRep_constPart rep hf0; set r := rep.constPart.rank
  have hcor_le : 4 - r ≤ 3 := affineDetRep_corank_le_deg hhom hf_ne rep' hconst'
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr1 | hr2 | hr3
  · -- Case `r = 1` (`s = 3`): corank equals degree `3`, reducing to a linear `3 × 3` rep.
    obtain ⟨rep3, h0⟩ := affineDetRep_corank_eq_deg_hasDetRep hhom rep' hconst' (by omega) (by omega)
    have hdet3 : (Matrix.of fun i j : Fin 3 =>
        ∑ s : Fin 4, MvPolynomial.C (rep3.linPart (i, j) s) * MvPolynomial.X s).det =
        MvPolynomial.C (1 : F) * abvCubic F := by
      have hd := rep3.det_eq; rw [h0] at hd; simpa using hd
    exact abvCubic_not_linear_det3 h2 rep3.linPart one_ne_zero hdet3
  · -- Case `r = 2` (`s = 2`): `f = L20*(L01*L12 - L11*L02) + L30*(L01*L13 - L11*L03)`.
    rw [hr2] at hconst'
    obtain ⟨rep2, _, _, _, hf_eq⟩ := affineDetRep_corank2_cubic_decomp (by omega : 2 ≤ 4) hhom rep' hconst'
    have hf_eq' : abvCubic F =
        rep2.linPoly 2 0 * (rep2.linPoly 0 1 * rep2.linPoly 1 2 - rep2.linPoly 1 1 * rep2.linPoly 0 2) +
        rep2.linPoly 3 0 * (rep2.linPoly 0 1 * rep2.linPoly 1 3 - rep2.linPoly 1 1 * rep2.linPoly 0 3) := by
      change abvCubic F = ∑ p : Fin 2, rep2.linPoly ⟨p.val + 2, by omega⟩ 0 *
        (rep2.linPoly 0 1 * rep2.linPoly 1 ⟨p.val + 2, by omega⟩ -
         rep2.linPoly 1 1 * rep2.linPoly 0 ⟨p.val + 2, by omega⟩) at hf_eq
      rw [Fin.sum_univ_two] at hf_eq; exact hf_eq
    have h01_11 := abvCubic_ker2_vanishes_on_yz h2 (rep2.linForm 0 1) (rep2.linForm 1 1)
      fun v hv1 hv2 => by
        have h := congrArg (MvPolynomial.eval v) hf_eq'
        simp only [map_add, map_mul, map_sub, AffineDetRep.eval_linPoly, hv1, hv2, zero_mul,
          sub_self, mul_zero, add_zero] at h
        exact h
    have h20_30 := abvCubic_ker2_vanishes_on_yz h2 (rep2.linForm 2 0) (rep2.linForm 3 0)
      fun v hv1 hv2 => by
        have h := congrArg (MvPolynomial.eval v) hf_eq'
        simp only [map_add, map_mul, map_sub, AffineDetRep.eval_linPoly, hv1, hv2, zero_mul, add_zero] at h; exact h
    have he3_01 : rep2.linForm 0 1 ![0, 0, 0, 1] = 0 := (h01_11 ![0, 0, 0, 1] rfl rfl).1
    have he3_11 : rep2.linForm 1 1 ![0, 0, 0, 1] = 0 := (h01_11 ![0, 0, 0, 1] rfl rfl).2
    have he3_20 : rep2.linForm 2 0 ![0, 0, 0, 1] = 0 := (h20_30 ![0, 0, 0, 1] rfl rfl).1
    have he3_30 : rep2.linForm 3 0 ![0, 0, 0, 1] = 0 := (h20_30 ![0, 0, 0, 1] rfl rfl).2
    have hlin_t : ∀ t : F, t ^ 2 =
        rep2.linForm 2 0 ![0, 1, 0, 0] *
          (rep2.linForm 0 1 ![0, 1, 0, 0] * (rep2.linForm 1 2 ![0, 1, 0, 0] + t * rep2.linForm 1 2 ![0, 0, 0, 1]) -
           rep2.linForm 1 1 ![0, 1, 0, 0] * (rep2.linForm 0 2 ![0, 1, 0, 0] + t * rep2.linForm 0 2 ![0, 0, 0, 1])) +
        rep2.linForm 3 0 ![0, 1, 0, 0] *
          (rep2.linForm 0 1 ![0, 1, 0, 0] * (rep2.linForm 1 3 ![0, 1, 0, 0] + t * rep2.linForm 1 3 ![0, 0, 0, 1]) -
           rep2.linForm 1 1 ![0, 1, 0, 0] * (rep2.linForm 0 3 ![0, 1, 0, 0] + t * rep2.linForm 0 3 ![0, 0, 0, 1])) := by
      intro t
      have hvec : (![0, 1, 0, t] : Fin 4 → F) = ![0, 1, 0, 0] + t • ![0, 0, 0, 1] := by ext i; fin_cases i <;> simp
      have h := congrArg (MvPolynomial.eval ![0, 1, 0, t]) hf_eq'; rw [eval_abvCubic] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
        mul_one, one_mul, zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] at h
      simp only [map_add, map_mul, map_sub, AffineDetRep.eval_linPoly, hvec, map_smul, smul_eq_mul,
        he3_01, he3_11, he3_20, he3_30] at h
      linear_combination h
    have h0 := hlin_t 0; have hp := hlin_t 1; have hm := hlin_t (-1)
    exact h2 (by linear_combination hp + hm - 2 * h0)
  · -- Case `r = 3` (`s = 1`, regular `4 × 4` representation).
    rw [hr3] at hconst'; obtain ⟨hL00, hquad⟩ := affineDetRep_regular_deg1_deg2 hhom (by omega) rep' hconst'
    have hlin00 : ∀ s : Fin 4, rep'.linPart (0, 0) s = 0 := (linPolyOf_eq_zero_iff (rep'.linPart (0, 0))).mp hL00
    let G : (Fin 4 → F) →ₗ[F] (Fin 3 × Fin 2 → F) :=
      { toFun := fun v p => if p.2 = 0 then rep'.linForm p.1.succ 0 v else rep'.linForm 0 p.1.succ v
        map_add' := fun x y => by ext ⟨j, c⟩; fin_cases c <;> simp
        map_smul' := fun a x => by ext ⟨j, c⟩; fin_cases c <;> simp }
    have hrange_le : Module.finrank F (LinearMap.range G) ≤ 3 :=
      hyperbolicQuad_isotropic_finrank_le (LinearMap.range G) fun _ ⟨v, hv⟩ => by
        rw [← hv]; have hx := congrArg (MvPolynomial.eval v) hquad
        simp only [map_sum, map_mul, AffineDetRep.eval_linPoly, map_zero] at hx; simpa [hyperbolicQuad, G] using hx
    have hker_ge1 : 1 ≤ Module.finrank F (LinearMap.ker G) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker G; rw [Module.finrank_fin_fun] at hrn; omega
    have hker_sing : ∀ v ∈ LinearMap.ker G, v ∈ SingLocus F (abvCubic F) := by
      intro v hv; rw [LinearMap.mem_ker] at hv
      have hcol0 : ∀ i : Fin 4, rep'.evalAt v i 0 = 0 := fun i =>
        Fin.cases (by simp [AffineDetRep.evalAt, hconst', diagZeroPrefix, hlin00])
          (fun j => by
            have hj := congrFun hv (j, 0)
            simp only [G, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply, AffineDetRep.linForm] at hj
            simp [AffineDetRep.evalAt, hconst', diagZeroPrefix, hj]) i
      have hrow0 : ∀ j : Fin 4, rep'.evalAt v 0 j = 0 := fun j =>
        Fin.cases (hcol0 0)
          (fun i => by
            have hi := congrFun hv (i, 1)
            simp only [G, LinearMap.coe_mk, AddHom.coe_mk, Fin.one_eq_zero_iff, Nat.succ_ne_self,
              ↓reduceIte, Pi.zero_apply, AffineDetRep.linForm] at hi
            simp [AffineDetRep.evalAt, hconst', diagZeroPrefix, hi]) j
      refine ⟨by rw [← rep'.det_evalAt v]; exact Matrix.det_eq_zero_of_column_eq_zero 0 hcol0, fun a => ?_⟩
      rw [eval_pderiv_of_affineDetRep rep' v a]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
      by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩; rw [hlin00 a, mul_zero]
      · by_cases hi : i = 0
        · have hj : j ≠ 0 := fun hj0 => h00 ⟨hi, hj0⟩
          rw [Matrix.det_eq_zero_of_column_eq_zero 0 (fun r => by
            by_cases hri : r = i
            · subst hri; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj.symm]
            · rw [Matrix.updateRow_ne hri, hcol0 r]), zero_mul]
        · rw [Matrix.det_eq_zero_of_row_eq_zero 0 (fun s => by
            rw [Matrix.updateRow_ne (Ne.symm hi), hrow0 s]), zero_mul]
    let E0span : Submodule F (Fin 4 → F) := Submodule.span F {![(1 : F), 0, 0, 0]}
    have hker_le : LinearMap.ker G ≤ E0span := fun v hv => by
      obtain ⟨hy, hz, ht⟩ := (abvCubic_singLocus_iff h3 v).mp (hker_sing v hv)
      have hv_eq : v = v 0 • ![(1 : F), 0, 0, 0] := by ext i; fin_cases i <;> simp [hy, hz, ht]
      rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hE0_dim : Module.finrank F E0span = 1 := finrank_span_singleton (fun h => one_ne_zero (congrFun h 0))
    have hker_eq : LinearMap.ker G = E0span :=
      Submodule.eq_of_le_of_finrank_eq hker_le
        (le_antisymm (Submodule.finrank_mono hker_le) (by rw [hE0_dim]; omega))
    have he0_ker : ![(1 : F), 0, 0, 0] ∈ LinearMap.ker G := hker_eq.symm ▸ Submodule.subset_span (Set.mem_singleton _)
    let ord : Fin 3 → Fin 4 := ![2, 1, 3]
    let Ccol : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => rep'.linPart (i.succ, 0) (ord j)
    let Crow : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => rep'.linPart (0, i.succ) (ord j)
    have hdet_or : Ccol.det ≠ 0 ∨ Crow.det ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hcol_e3 : ∀ j : Fin 3, rep'.linForm j.succ 0 ![0, 0, 0, 1] = 0 :=
        abvCubic_sing_border_vanishes_e3 h2 (fun j => rep'.linForm j.succ 0) Ccol hboth.1
          (fun v j => by
            have hx0 : rep'.linPart (j.succ, 0) 0 = 0 := by
              have h := congrFun (LinearMap.mem_ker.mp he0_ker) (j, 0)
              simpa [G, AffineDetRep.linForm, Fin.sum_univ_four] using h
            simp [Ccol, ord, AffineDetRep.linForm, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four, Fin.sum_univ_three, hx0]; ring)
          (fun v hv => by
            rw [← rep'.det_evalAt v]
            refine Matrix.det_eq_zero_of_column_eq_zero 0 (Fin.cases
              (by simp [AffineDetRep.evalAt, hconst', diagZeroPrefix, hlin00])
              fun j => by simpa [AffineDetRep.evalAt, hconst', diagZeroPrefix, AffineDetRep.linForm] using hv j))
      have hrow_e3 : ∀ j : Fin 3, rep'.linForm 0 j.succ ![0, 0, 0, 1] = 0 :=
        abvCubic_sing_border_vanishes_e3 h2 (fun j => rep'.linForm 0 j.succ) Crow hboth.2
          (fun v j => by
            have hx0 : rep'.linPart (0, j.succ) 0 = 0 := by
              have h := congrFun (LinearMap.mem_ker.mp he0_ker) (j, 1)
              simpa [G, AffineDetRep.linForm, Fin.sum_univ_four] using h
            simp [Crow, ord, AffineDetRep.linForm, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four, Fin.sum_univ_three, hx0]; ring)
          (fun v hv => by
            rw [← rep'.det_evalAt v]
            refine Matrix.det_eq_zero_of_row_eq_zero 0 (Fin.cases
              (by simp [AffineDetRep.evalAt, hconst', diagZeroPrefix, hlin00])
              fun j => by simpa [AffineDetRep.evalAt, hconst', diagZeroPrefix, AffineDetRep.linForm] using hv j))
      have he3_ker : ![(0 : F), 0, 0, 1] ∈ LinearMap.ker G := by
        rw [LinearMap.mem_ker]; ext ⟨j, c⟩
        fin_cases c
        · exact hcol_e3 j
        · exact hrow_e3 j
      have hsing3 := (abvCubic_singLocus_iff h3 ![0, 0, 0, 1]).mp (hker_sing _ he3_ker); exact one_ne_zero hsing3.2.2
    have hex_std : ∃ rep2 : AffineDetRep F (abvCubic F) 4,
        rep2.constPart = diagZeroPrefix F 4 3 ∧
        (∀ s, rep2.linPart (0, 0) s = 0) ∧
        (∀ j : Fin 3, rep2.linPart (0, j.succ) 0 = 0) ∧
        (∀ j : Fin 3, ∀ s : Fin 4, rep2.linPart (j.succ, 0) s = if s = ord j then 1 else 0) := by
      have hex_col : ∃ rep1 : AffineDetRep F (abvCubic F) 4,
          rep1.constPart = diagZeroPrefix F 4 3 ∧
          (∀ s, rep1.linPart (0, 0) s = 0) ∧
          (∀ j : Fin 3, rep1.linPart (j.succ, 0) 0 = 0 ∧ rep1.linPart (0, j.succ) 0 = 0) ∧
          (Matrix.of fun i j : Fin 3 => rep1.linPart (i.succ, 0) (ord j)).det ≠ 0 := by
        have hx0 : ∀ j : Fin 3, rep'.linPart (j.succ, 0) 0 = 0 ∧ rep'.linPart (0, j.succ) 0 = 0 := by
          intro j; have h0 := congrFun (LinearMap.mem_ker.mp he0_ker) (j, 0)
          have h1 := congrFun (LinearMap.mem_ker.mp he0_ker) (j, 1)
          exact ⟨by simpa [G, AffineDetRep.linForm, Fin.sum_univ_four] using h0,
                 by simpa [G, AffineDetRep.linForm, Fin.sum_univ_four] using h1⟩
        rcases hdet_or with hc | hr
        · exact ⟨rep', hconst', hlin00, hx0, hc⟩
        · refine ⟨rep'.transpose, ?_, hlin00, fun j => ⟨(hx0 j).2, (hx0 j).1⟩, hr⟩
          ext i j; simp only [AffineDetRep.transpose, Matrix.transpose_apply, hconst', diagZeroPrefix,
            Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
      obtain ⟨rep1, hc1, h00_1, hx0_1, hC_det⟩ := hex_col
      let C := Matrix.of fun i j : Fin 3 => rep1.linPart (i.succ, 0) (ord j); let Cinv := C⁻¹
      have hC_mul : Cinv * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_det)
      let P : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Cinv i' j') j) i
      let Q : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => C i' j') j) i
      have hPQ : P * Q = 1 := by
        ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j')]
        · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_succ]
        · have h := congrFun (congrFun hC_mul i') j'
          simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
      have hdet1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      let rep2 := rep1.mulLeftRight P Q hdet1
      refine ⟨rep2, ?_, ?_, ?_, ?_⟩
      · change P * rep1.constPart * Q = diagZeroPrefix F 4 3; rw [hc1]
        have hcomm : diagZeroPrefix F 4 3 * Q = Q * diagZeroPrefix F 4 3 := by
          ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
            simp [Q, diagZeroPrefix, Matrix.mul_apply, Fin.sum_univ_succ]
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      · intro s; change ∑ a : Fin 4, ∑ b : Fin 4, P 0 a * rep1.linPart (a, b) s * Q b 0 = 0
        simp [P, Q, Fin.sum_univ_succ, h00_1 s]
      · intro j; change ∑ a : Fin 4, ∑ b : Fin 4, P 0 a * rep1.linPart (a, b) 0 * Q b j.succ = 0
        have h01 : rep1.linPart (0, 1) 0 = 0 := (hx0_1 0).2; have h02 : rep1.linPart (0, 2) 0 = 0 := (hx0_1 1).2
        have h03 : rep1.linPart (0, 3) 0 = 0 := (hx0_1 2).2; simp [P, Q, Fin.sum_univ_succ, h01, h02, h03]
      · intro j s; change ∑ a : Fin 4, ∑ b : Fin 4, P j.succ a * rep1.linPart (a, b) s * Q b 0 = _
        simp only [P, Q, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero,
          zero_mul, mul_zero, zero_add, mul_one, Finset.sum_const_zero, add_zero]
        fin_cases s
        · have h10 : rep1.linPart (1, 0) 0 = 0 := (hx0_1 0).1; have h20 : rep1.linPart (2, 0) 0 = 0 := (hx0_1 1).1
          have h30 : rep1.linPart (3, 0) 0 = 0 := (hx0_1 2).1
          fin_cases j <;> simp [ord, h10, h20, h30]
        · have h := congrFun (congrFun hC_mul j) 1
          fin_cases j <;> simpa [C, ord, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using h
        · have h := congrFun (congrFun hC_mul j) 0
          fin_cases j <;> simpa [C, ord, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using h
        · have h := congrFun (congrFun hC_mul j) 2
          fin_cases j <;> simpa [C, ord, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using h
    obtain ⟨rep2, hconst2, h00_2, hrow0_x, hcol0_std⟩ := hex_std
    exact abvCubic_not_hasDetRep_four_std h2 h3 rep2 hconst2 h00_2 hrow0_x hcol0_std

/-- **Alper–Bogart–Velasco Theorem 1.8 (Unconditional Exact `dc_F(x * y^2 + y * t^2 + z^3) = 5`):**
Over EVERY field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `abvCubic F` has exact determinantal
complexity `5`:
1. Upper bound: `HasDetRep F (abvCubic F) 5` (explicit `5 × 5` matrix, valid over any `CommRing`),
2. Lower bound (100% unconditional, zero axioms): `∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m`. -/
theorem abv_thm1_8_cubic_surface {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    HasDetRep F (abvCubic F) 5 ∧ ∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m := by
  refine ⟨abvCubic_hasDetRep_five F, ?_⟩
  intro m hm
  by_contra hlt
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl
  · rcases hm with ⟨rep⟩
    have h0 := rep.det_evalAt ![0, 0, 0, 0]; rw [eval_abvCubic, Matrix.det_isEmpty] at h0; simp at h0
  · rcases hm with ⟨rep⟩
    have h := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) rep.det_eq; have hhom := abvCubic_isHomogeneous F
    obtain ⟨rep', hconst', hr_lt⟩ := normalize_affineDetRep_constPart rep
      (eval_zero_of_isHomogeneous hhom (by omega))
    have h0 : rep.constPart.rank = 0 := by omega
    rw [h0] at hconst'
    have h1 : rep'.linPoly 0 0 = abvCubic F := by
      have hd := rep'.det_eq; rw [hconst'] at hd
      simpa [Matrix.det_unique, diagZeroPrefix, AffineDetRep.linPoly] using hd
    have hev : ∀ t : F, rep'.linPart (0, 0) 1 + rep'.linPart (0, 0) 3 * t = t ^ 2 := fun t => by
      have h := congrArg (MvPolynomial.eval ![0, 1, 0, t]) h1
      rw [eval_abvCubic] at h; simpa [AffineDetRep.eval_linPoly, AffineDetRep.linForm, Fin.sum_univ_four] using h
    exact h2 (by linear_combination -(hev 1) - hev (-1) + 2 * hev 0)
  · rcases hm with ⟨rep⟩
    have hhom := abvCubic_isHomogeneous F
    obtain ⟨rep', hconst', hr_lt⟩ := normalize_affineDetRep_constPart rep
      (eval_zero_of_isHomogeneous hhom (by omega))
    have h01 : rep.constPart.rank = 0 ∨ rep.constPart.rank = 1 := by omega
    rcases h01 with hr0 | hr1
    · rw [hr0] at hconst'
      obtain ⟨rep2, _, _, _, hf_eq⟩ := affineDetRep_corank2_cubic_decomp (by omega : 2 ≤ 2) hhom rep' hconst'
      have h0sum : abvCubic F = 0 := hf_eq.trans (Finset.sum_eq_zero fun p _ => Fin.elim0 p)
      have h := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) h0sum; rw [eval_abvCubic, map_zero] at h; simp at h
    · have hreg : rep.constPart.rank + 1 = 2 := by omega
      obtain ⟨K, hK_sing, hcard_le⟩ := abv_thm1_2_regular hhom (by omega) rep hreg
      let P1 : Submodule F (Fin 4 → F) := Submodule.span F {Pi.single (0 : Fin 4) (1 : F)}
      have hK_le : K ≤ P1 := fun v hv => by
        obtain ⟨hy, hz, ht⟩ := (abvCubic_singLocus_iff h3 v).mp (hK_sing v hv)
        have hv_eq : v = v 0 • Pi.single (0 : Fin 4) (1 : F) := by ext i; fin_cases i <;> simp [hy, hz, ht]
        rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hK_dim : Module.finrank F K ≤ 1 :=
        le_trans (Submodule.finrank_mono hK_le) (le_trans (finrank_span_le_card _) (by simp))
      have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4; rw [h4] at hcard_le; omega
  · exact abvCubic_not_hasDetRep_three h2 h3 hm
  · exact abvCubic_not_hasDetRep_four h2 h3 hm

/-- **ABV Theorem 1.8 (Characteristic-0 Corollary):**
Over every field `F` of characteristic `0`, `dc_F(x * y^2 + y * t^2 + z^3) = 5`. -/
theorem abv_thm1_8_cubic_surface_charZero {F : Type*} [Field F] [CharZero F] :
    HasDetRep F (abvCubic F) 5 ∧ ∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m :=
  abv_thm1_8_cubic_surface (by norm_num) (by norm_num)

end PNP.ABV17HypersurfaceSingularLocusDetCore
