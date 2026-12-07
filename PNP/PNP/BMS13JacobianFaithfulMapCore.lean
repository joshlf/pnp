/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.QuadraticSGDepth4PITAtlas
import PNP.SV15ReadOncePITTheorem
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Jacobian Rank Criterion, Faithful Linear Maps, and Black-Box PIT

This module mechanizes the Jacobian criterion for algebraic independence, faithful linear maps
into `O(trdeg)` variables, black-box polynomial identity testing (PIT) hitting sets, and the sharp
positive-characteristic obstruction threshold `char F = 0 ∨ char F > δ ^ r` following:

* Malte Beecken, Johannes Mittmann, and Nitin Saxena (2013),
  "Algebraic independence and blackbox identity testing",
  *Information and Computation* 222:2-19, `doi:10.1016/j.ic.2012.10.004`, `arXiv:1111.0582v1`.
* Manindra Agrawal, Chandan Saha, Ramprasad Saptharishi, and Nitin Saxena (2016),
  "Jacobian Hits Circuits: Hitting Sets, Lower Bounds for Depth-D Occur-k Formulas and Depth-3
  Transcendence Degree-k Circuits", *SIAM J. Comput.* 45(4):1533-1562,
  `doi:10.1137/130910725`, `ECCC:TR11-046`.
* Zeev Dvir, Guillaume Malod, Sylvain Perifel, and Amir Yehudayoff (2012),
  "Separating multilinear branching programs and formulas", *STOC 2012*,
  `doi:10.1145/2213977.2214034`.

## Attribution and Modular Boundaries

* Related characteristic-0 hitting-set and pure-power Jacobian developments exist independently in
  `https://github.com/cslib-community/cslib-frontier` (`HittingSet/*`, `PurePower/Jacobian.lean`)
  and `https://github.com/wangqy031216-cloud/turing-agent-formalizations`
  (`OAI/Algebra/FormulaHitting/*`).
* Locally, this module complements `PNP.QuadraticSGDepth4PITAtlas` (Sylvester-Gallai rank bounds)
  and `PNP.SV15ReadOncePITTheorem` (read-once multilinear formulas) without duplicating either
  development.
* **Sharp Characteristic Guard (`char = 0 ∨ char > δ ^ r`):** Every Jacobian rank sufficiency
  theorem, faithful-map construction, and black-box hitting-set reduction in this file explicitly
  enforces `ringChar F = 0 ∨ ringChar F > δ ^ r` (where `δ` bounds component degrees and `r`
  is the transcendence degree). We complement this with `bms_gf3_cubic_jacobian_rank_zero_trap`,
  proving that `(X₀³, X₁³)` over `GF(3)` is algebraically independent (`trdeg = 2`) yet has
  zero Jacobian matrix (`rank = 0`), witnessing sharpness when `char = 3 ≤ 9 = δ ^ r`.
-/

namespace PNP.BMS13JacobianFaithfulMapCore

open scoped BigOperators
open MvPolynomial Matrix

/-! ## Section 1: Jacobian Matrix, Fraction-Field Rank, and Chain Rule -/

/-- Multivariate Jacobian matrix `J(f)_{i, j} = ∂_{x_j} f_i` over `MvPolynomial (Fin n) F`. -/
noncomputable def jacobianMatrix {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) F) :=
  Matrix.of fun i j => MvPolynomial.pderiv j (f i)

/-- Rational function field `F(x_0, ..., x_{n-1})` as the fraction field of `MvPolynomial`. -/
abbrev RatFuncPoly (F : Type) [Field F] (n : Nat) : Type :=
  FractionRing (MvPolynomial (Fin n) F)

/-- Jacobian matrix viewed over the rational function field `F(x_0, ..., x_{n-1})`. -/
noncomputable def jacobianMatrixK {F : Type} [Field F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    Matrix (Fin m) (Fin n) (RatFuncPoly F n) :=
  (jacobianMatrix f).map (algebraMap (MvPolynomial (Fin n) F) (RatFuncPoly F n))

/-- Algebraic rank of the Jacobian matrix over `F(x_0, ..., x_{n-1})`. -/
noncomputable def jacobianRank {F : Type} [Field F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) : Nat :=
  (jacobianMatrixK f).rank

/-- Pointwise Jacobian matrix `J(f)(y)` obtained by evaluating all entries at `y : Fin n → F`. -/
noncomputable def jacobianEval {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (y : Fin n → F) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j => MvPolynomial.eval y (MvPolynomial.pderiv j (f i))

/-- Evaluating the Jacobian entrywise equals mapping `MvPolynomial.eval y` over `jacobianMatrix`. -/
theorem jacobianEval_eq_mapMatrix {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (y : Fin n → F) :
    jacobianEval f y = (jacobianMatrix f).map (MvPolynomial.eval y) := by
  ext i j
  simp [jacobianEval, jacobianMatrix]

/-- Multivariate chain rule for `MvPolynomial.bind₁`:
`∂_{x_j} P(f_0, ..., f_{m-1}) = ∑ i, (∂_{y_i} P)(f) * ∂_{x_j} f_i`. -/
theorem pderiv_bind₁ {F : Type} [CommSemiring F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (P : MvPolynomial (Fin m) F) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.bind₁ f P) =
      ∑ i : Fin m, MvPolynomial.bind₁ f (MvPolynomial.pderiv i P) *
        MvPolynomial.pderiv j (f i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, hp, Finset.sum_mul]
      have hterm : ∑ i : Fin m, MvPolynomial.bind₁ f (MvPolynomial.pderiv i (p * MvPolynomial.X k)) *
            MvPolynomial.pderiv j (f i) =
          (∑ i : Fin m, MvPolynomial.bind₁ f (MvPolynomial.pderiv i p) *
            MvPolynomial.pderiv j (f i) * f k) +
          MvPolynomial.bind₁ f p * MvPolynomial.pderiv j (f k) := by
        have h2 : MvPolynomial.bind₁ f p * MvPolynomial.pderiv j (f k) =
            ∑ i : Fin m, (if k = i then MvPolynomial.bind₁ f p * MvPolynomial.pderiv j (f i) else 0) := by
          rw [Finset.sum_ite_eq]
          simp
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
          map_add, map_mul, MvPolynomial.bind₁_X_right]
        by_cases hki : k = i
        · subst hki; simp [add_mul]; ring
        · simp [hki]; ring
      rw [hterm]

/-- Chain-rule factorization of Jacobian matrices under polynomial composition `k ↦ P_k(f)`. -/
theorem jacobianMatrix_comp {F : Type} [CommRing F] {r m n : Nat}
    (P : Fin r → MvPolynomial (Fin m) F) (f : Fin m → MvPolynomial (Fin n) F) :
    jacobianMatrix (fun k => MvPolynomial.bind₁ f (P k)) =
      (jacobianMatrix P).map (MvPolynomial.bind₁ f).toRingHom * jacobianMatrix f := by
  ext k j
  simp only [jacobianMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_bind₁]

/-- The Jacobian rank never exceeds `min m n`. -/
theorem jacobianRank_le_min {F : Type} [Field F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    jacobianRank f ≤ min m n :=
  le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)

/-- Any `r × r` Jacobian submatrix with nonzero polynomial determinant witnesses `r ≤ rank`. -/
theorem jacobianRank_ge_of_det_ne_zero {F : Type} [Field F] {r m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (I : Fin r → Fin m) (C : Fin r → Fin n)
    (hdet : ((jacobianMatrix f).submatrix I C).det ≠ 0) :
    r ≤ jacobianRank f := by
  have hdetK : ((jacobianMatrixK f).submatrix I C).det ≠ 0 := by
    have hmap : ((jacobianMatrixK f).submatrix I C) =
        (algebraMap (MvPolynomial (Fin n) F) (RatFuncPoly F n)).mapMatrix
          ((jacobianMatrix f).submatrix I C) := by
      ext a b
      simp [jacobianMatrixK]
    rw [hmap, ← RingHom.map_det]
    intro h0
    apply hdet
    exact (IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFuncPoly F n))
      (by rwa [map_zero])
  have hrk := Matrix.rank_of_det_ne_zero hdetK
  rw [Fintype.card_fin] at hrk
  rw [← hrk]
  exact Matrix.rank_submatrix_le (jacobianMatrixK f) I C

private noncomputable def basisFinEquiv {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (b : Module.Basis ι K V) : Fin (Module.finrank K V) ≃ ι :=
  letI : Fintype ι := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 K V)
  (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm

/-- Helper: over any field `K`, every `m × n` matrix of rank `r` contains an invertible `r × r`
submatrix indexed by row/column embeddings `I : Fin r ↪ Fin m` and `C : Fin r ↪ Fin n`. -/
theorem matrix_exists_full_rank_submatrix {K : Type} [Field K] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) K) :
    ∃ (I : Fin A.rank ↪ Fin m) (C : Fin A.rank ↪ Fin n),
      (A.submatrix I C).det ≠ 0 := by
  classical
  let rowSpan := Submodule.span K (Set.range A.row)
  have hfin_row : A.rank = Module.finrank K rowSpan :=
    Matrix.rank_eq_finrank_span_row A
  let rVec : Fin m → rowSpan := fun i => ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
  have htop_row : (⊤ : Submodule K rowSpan) ≤ Submodule.span K (Set.range rVec) := by
    rintro ⟨v, hv⟩ _
    refine Submodule.span_induction ?_ (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy)
      (fun a x _ hx => Submodule.smul_mem _ a hx) hv
    rintro w ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  let bRow := Module.Basis.ofSpan htop_row
  have hfin_dom : Module.Finite K rowSpan := by
    change Module.Finite K (Submodule.span K (Set.range A.row))
    exact Module.Finite.span_of_finite K (Set.finite_range A.row)
  let eRow := (finCongr hfin_row).trans (basisFinEquiv bRow)
  have hchooseRow : ∀ a : Fin A.rank, ∃ i : Fin m, rVec i = bRow (eRow a) := by
    intro a
    exact (Module.Basis.ofSpan_subset htop_row) ⟨eRow a, rfl⟩
  choose Ifn hIfn using hchooseRow
  have hIinj : Function.Injective Ifn := by
    intro a b hab
    have h1 : bRow (eRow a) = bRow (eRow b) := by rw [← hIfn a, ← hIfn b, hab]
    exact eRow.injective (bRow.injective h1)
  let I : Fin A.rank ↪ Fin m := ⟨Ifn, hIinj⟩
  have hIlin : LinearIndependent K (fun a => A.row (I a)) := by
    have hb : LinearIndependent K (fun a => bRow (eRow a)) :=
      bRow.linearIndependent.comp _ eRow.injective
    have hcoe : (fun a => A.row (I a)) =
        Submodule.subtype rowSpan ∘ (fun a => bRow (eRow a)) := by
      ext a j
      have := congrArg Subtype.val (hIfn a)
      exact congrFun this j
    rw [hcoe]
    exact (LinearMap.linearIndependent_iff (Submodule.subtype rowSpan)
      (Submodule.ker_subtype rowSpan)).mpr hb
  let B : Matrix (Fin A.rank) (Fin n) K := A.submatrix I id
  have hBrank : B.rank = A.rank := by
    have := LinearIndependent.rank_matrix (M := B) hIlin
    simpa [B] using this
  let colSpan := Submodule.span K (Set.range B.col)
  have hfin_col : B.rank = Module.finrank K colSpan :=
    Matrix.rank_eq_finrank_span_cols B
  let cVec : Fin n → colSpan := fun j => ⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have htop_col : (⊤ : Submodule K colSpan) ≤ Submodule.span K (Set.range cVec) := by
    rintro ⟨v, hv⟩ _
    refine Submodule.span_induction ?_ (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy)
      (fun a x _ hx => Submodule.smul_mem _ a hx) hv
    rintro w ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  let bCol := Module.Basis.ofSpan htop_col
  have hfin_col_dom : Module.Finite K colSpan := by
    change Module.Finite K (Submodule.span K (Set.range B.col))
    exact Module.Finite.span_of_finite K (Set.finite_range B.col)
  let eCol := (finCongr (hBrank.symm.trans hfin_col)).trans (basisFinEquiv bCol)
  have hchooseCol : ∀ a : Fin A.rank, ∃ j : Fin n, cVec j = bCol (eCol a) := by
    intro a
    exact (Module.Basis.ofSpan_subset htop_col) ⟨eCol a, rfl⟩
  choose Cfn hCfn using hchooseCol
  have hCinj : Function.Injective Cfn := by
    intro a b hab
    have h1 : bCol (eCol a) = bCol (eCol b) := by rw [← hCfn a, ← hCfn b, hab]
    exact eCol.injective (bCol.injective h1)
  let C : Fin A.rank ↪ Fin n := ⟨Cfn, hCinj⟩
  have hClin : LinearIndependent K (fun a => B.col (C a)) := by
    have hb : LinearIndependent K (fun a => bCol (eCol a)) :=
      bCol.linearIndependent.comp _ eCol.injective
    have hcoe : (fun a => B.col (C a)) =
        Submodule.subtype colSpan ∘ (fun a => bCol (eCol a)) := by
      ext a i
      have := congrArg Subtype.val (hCfn a)
      exact congrFun this i
    rw [hcoe]
    exact (LinearMap.linearIndependent_iff (Submodule.subtype colSpan)
      (Submodule.ker_subtype colSpan)).mpr hb
  let M : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix I C
  have hMcol : LinearIndependent K M.col := by
    have : M.col = fun a => B.col (C a) := rfl
    rw [this]
    exact hClin
  have hMdet : M.det ≠ 0 := by
    by_contra h0
    have hker := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rcases hker with ⟨v, hv0, hv⟩
    have hv_eq : ∑ a : Fin A.rank, v a • M.col a = 0 := by
      ext i
      have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using this
    exact hv0 (funext fun i => (linearIndependent_iff'.mp hMcol Finset.univ v
      (by simpa using hv_eq)) i (Finset.mem_univ i))
  exact ⟨I, C, hMdet⟩

/-- Exact rank-minor characterization of `jacobianRank f`: `jacobianRank f` is the largest `r`
for which `jacobianMatrix f` has an `r × r` minor with nonzero polynomial determinant. -/
theorem jacobianRank_eq_iff_exists_minor {F : Type} [Field F] {m n r : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    jacobianRank f = r ↔
      (∃ (I : Fin r ↪ Fin m) (C : Fin r ↪ Fin n),
        ((jacobianMatrix f).submatrix I C).det ≠ 0) ∧
      (∀ (k : Nat) (I : Fin k ↪ Fin m) (C : Fin k ↪ Fin n),
        ((jacobianMatrix f).submatrix I C).det ≠ 0 → k ≤ r) := by
  constructor
  · intro hr
    refine ⟨?_, fun k I C hdet => hr ▸ jacobianRank_ge_of_det_ne_zero f I C hdet⟩
    obtain ⟨I, C, hdetK⟩ := matrix_exists_full_rank_submatrix (jacobianMatrixK f)
    have hr' : (jacobianMatrixK f).rank = r := hr
    let e : Fin r ≃ Fin (jacobianMatrixK f).rank := finCongr hr'.symm
    refine ⟨⟨I ∘ e, I.injective.comp e.injective⟩, ⟨C ∘ e, C.injective.comp e.injective⟩,
      fun h0 => hdetK ?_⟩
    have hdet_eq : ((jacobianMatrix f).submatrix I C).det = 0 := by
      have hre : ((jacobianMatrix f).submatrix I C).submatrix e e =
          (jacobianMatrix f).submatrix
            (⟨I ∘ e, I.injective.comp e.injective⟩ : Fin r ↪ Fin m)
            (⟨C ∘ e, C.injective.comp e.injective⟩ : Fin r ↪ Fin n) := rfl
      have hdet_e := congrArg Matrix.det hre
      rw [Matrix.det_submatrix_equiv_self e] at hdet_e
      exact hdet_e.trans h0
    have hmap : ((jacobianMatrixK f).submatrix I C) =
        (algebraMap (MvPolynomial (Fin n) F) (RatFuncPoly F n)).mapMatrix
          ((jacobianMatrix f).submatrix I C) := by
      rw [RingHom.mapMatrix_apply]
      ext a b
      rfl
    rw [hmap, ← RingHom.map_det, hdet_eq, map_zero]
  · rintro ⟨⟨I, C, hdet⟩, hmax⟩
    have hge : r ≤ jacobianRank f := jacobianRank_ge_of_det_ne_zero f I C hdet
    obtain ⟨I', C', hdetK'⟩ := matrix_exists_full_rank_submatrix (jacobianMatrixK f)
    have hdetP' : ((jacobianMatrix f).submatrix I' C').det ≠ 0 := by
      intro h0
      apply hdetK'
      have hmap : ((jacobianMatrixK f).submatrix I' C') =
          (algebraMap (MvPolynomial (Fin n) F) (RatFuncPoly F n)).mapMatrix
            ((jacobianMatrix f).submatrix I' C') := by
        rw [RingHom.mapMatrix_apply]
        ext a b
        rfl
      rw [hmap, ← RingHom.map_det, h0, map_zero]
    exact le_antisymm (hmax (jacobianRank f) I' C' hdetP') hge

/-! ## Section 2: Easy Direction (`jacobianRank = m → AlgebraicIndependent`) -/

/-- If `P` satisfies `bind₁ f P = 0` and at least one partial derivative `(pderiv i P)(f) ≠ 0`,
then the Jacobian rows of `f` are linearly dependent over `F(x_0, ..., x_{n-1})`, so
`jacobianRank f < m`. -/
theorem jacobianRank_lt_of_nonzero_deriv_annihilator {F : Type} [Field F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (P : MvPolynomial (Fin m) F)
    (hzero : MvPolynomial.bind₁ f P = 0)
    (hderiv : ∃ i : Fin m, MvPolynomial.bind₁ f (MvPolynomial.pderiv i P) ≠ 0) :
    jacobianRank f < m := by
  let v : Fin m → RatFuncPoly F n :=
    fun i => algebraMap (MvPolynomial (Fin n) F) (RatFuncPoly F n)
      (MvPolynomial.bind₁ f (MvPolynomial.pderiv i P))
  have hv_ne : v ≠ 0 := by
    rcases hderiv with ⟨i, hi⟩
    intro hv0
    apply hi
    exact (IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFuncPoly F n))
      (by simpa [v] using congrFun hv0 i)
  have hker : v ∈ LinearMap.ker ((jacobianMatrixK f)ᵀ.mulVecLin) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, v, jacobianMatrixK,
      Matrix.map_apply, jacobianMatrix, Matrix.of_apply, ← map_mul, ← map_sum]
    have h0 := congrArg (MvPolynomial.pderiv j) hzero
    rw [map_zero, pderiv_bind₁] at h0
    simp [h0]
  have hker_pos : 0 < Module.finrank (RatFuncPoly F n)
      (LinearMap.ker ((jacobianMatrixK f)ᵀ.mulVecLin)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hker⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((jacobianMatrixK f)ᵀ.mulVecLin)
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrk : jacobianRank f = Module.finrank (RatFuncPoly F n)
      (LinearMap.range ((jacobianMatrixK f)ᵀ.mulVecLin)) := by
    rw [jacobianRank, ← Matrix.rank_transpose, Matrix.rank]
  omega

/-- Over a field of characteristic zero, if every partial derivative `pderiv i P` vanishes, then
`P` is a constant polynomial. -/
theorem pderiv_all_zero_charZero {F : Type} [Field F] [CharZero F] {m : Nat}
    (P : MvPolynomial (Fin m) F) (h : ∀ i : Fin m, MvPolynomial.pderiv i P = 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  classical
  rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C, MvPolynomial.totalDegree_eq_zero_iff]
  intro μ hμ i
  by_contra hnz
  have hk : μ i ≥ 1 := Nat.pos_of_ne_zero hnz
  let ν : Fin m →₀ Nat := μ - Finsupp.single i 1
  have hν_add : ν + Finsupp.single i 1 = μ := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [ν]; omega
    · simp [ν, hij]
  have hc := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff ν) (h i)
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hν_add] at hc
  have hν_succ_nat : ν i + 1 = μ i := by simp [ν]; omega
  have hν_succ : (ν i + 1 : F) = (μ i : F) := by exact_mod_cast hν_succ_nat
  rw [hν_succ] at hc
  rcases mul_eq_zero.mp hc with hP | hmu
  · exact (MvPolynomial.mem_support_iff.mp hμ) hP
  · exact hnz (Nat.cast_eq_zero.mp hmu)

/-- Over a perfect field `F` of prime characteristic `p`, any polynomial `P` with all partial
derivatives zero and `P.totalDegree > 0` admits a `p`-th root `Q` of strictly smaller degree. -/
theorem exists_pth_root_lt_totalDegree_of_pderiv_zero {F : Type} [Field F] [PerfectField F]
    {m p : Nat} (hp : p.Prime) [CharP F p] (P : MvPolynomial (Fin m) F) (hP0 : P ≠ 0)
    (hdeg : 0 < P.totalDegree) (h : ∀ i : Fin m, MvPolynomial.pderiv i P = 0) :
    ∃ Q : MvPolynomial (Fin m) F, Q ≠ 0 ∧ Q ^ p = P ∧ Q.totalDegree < P.totalDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar F p := ExpChar.prime hp
  have hdvd : ∀ μ ∈ P.support, ∀ i : Fin m, p ∣ μ i := by
    intro μ hμ i
    by_contra hnd
    have hk : μ i ≥ 1 := Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero p)
    let ν : Fin m →₀ Nat := μ - Finsupp.single i 1
    have hν_add : ν + Finsupp.single i 1 = μ := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [ν]; omega
      · simp [ν, hij]
    have hc := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff ν) (h i)
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hν_add] at hc
    have hν_succ_nat : ν i + 1 = μ i := by simp [ν]; omega
    have hν_succ : (ν i : F) + 1 = (μ i : F) := by
      rw [← hν_succ_nat, Nat.cast_add, Nat.cast_one]
    rw [hν_succ] at hc
    rcases mul_eq_zero.mp hc with hPμ | hmu
    · exact (MvPolynomial.mem_support_iff.mp hμ) hPμ
    · exact hnd ((CharP.cast_eq_zero_iff F p (μ i)).mp hmu)
  let divFinsupp : (Fin m →₀ Nat) → (Fin m →₀ Nat) :=
    Finsupp.mapRange (· / p) (Nat.zero_div p)
  let Q : MvPolynomial (Fin m) F :=
    ∑ μ ∈ P.support, MvPolynomial.monomial (divFinsupp μ)
      ((frobeniusEquiv F p).symm (P.coeff μ))
  have hQ_pow : Q ^ p = P := by
    have : ExpChar (MvPolynomial (Fin m) F) p := ExpChar.prime hp
    rw [← frobenius_def]
    simp only [Q, map_sum, frobenius_def]
    have hterm : ∀ μ ∈ P.support,
        (MvPolynomial.monomial (divFinsupp μ)
          ((frobeniusEquiv F p).symm (P.coeff μ))) ^ p =
          MvPolynomial.monomial μ (P.coeff μ) := by
      intro μ hμ
      rw [MvPolynomial.monomial_pow, frobeniusEquiv_symm_pow_p]
      refine congrArg (fun s => MvPolynomial.monomial s (P.coeff μ)) ?_
      ext j
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, divFinsupp, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdvd μ hμ j)
    rw [Finset.sum_congr rfl hterm]
    exact P.as_sum.symm
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hQ_pow
    exact hP0 hQ_pow.symm
  have hQ_deg : Q.totalDegree < P.totalDegree := by
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hdeg]
    intro ν hν
    have hsub := MvPolynomial.support_sum.trans (Finset.biUnion_mono fun μ _ =>
      MvPolynomial.support_monomial_subset) hν
    rcases Finset.mem_biUnion.mp hsub with ⟨μ, hμ, hν_eq⟩
    rw [Finset.mem_singleton] at hν_eq
    subst hν_eq
    have hsum_eq : (divFinsupp μ).sum (fun _ e => e) * p = μ.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [divFinsupp, Finsupp.mapRange_apply]
      exact Nat.div_mul_cancel (hdvd μ hμ i)
    have hle : μ.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hsum0 : (divFinsupp μ).sum (fun _ e => e) = 0
    · omega
    · have hsum_pos : 1 ≤ (divFinsupp μ).sum (fun _ e => e) := Nat.pos_of_ne_zero hsum0
      have hlt : (divFinsupp μ).sum (fun _ e => e) < (divFinsupp μ).sum (fun _ e => e) * p :=
        by nlinarith
      omega
  exact ⟨Q, hQ0, hQ_pow, hQ_deg⟩

/-- Helper: in any domain `R`, `x ^ p = 0` with `p ≠ 0` implies `x = 0`. -/
private theorem eq_zero_of_pow_eq_zero_domain {R : Type} [CommRing R] [IsDomain R]
    {x : R} {p : Nat} (hp : p ≠ 0) (h : x ^ p = 0) : x = 0 := by
  induction p with
  | zero => exact absurd rfl hp
  | succ k ih =>
      rcases k with _ | k
      · simpa using h
      · rw [pow_succ'] at h
        rcases mul_eq_zero.mp h with hx | hpow
        · exact hx
        · exact ih (Nat.succ_ne_zero _) hpow

/-- **BMS '13 Easy Direction (CharZero & PerfectField):**
If `F` has characteristic `0` or is a perfect field (including all finite fields `ZMod p` /
`GF(p^k)`), then full Jacobian rank `jacobianRank f = m` implies algebraic independence of
`f` over `F`. -/
theorem jacobianRank_eq_implies_algIndep {F : Type} [Field F] [PerfectField F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (hrank : jacobianRank f = m) :
    AlgebraicIndependent F f := by
  rw [algebraicIndependent_iff]
  have hrec : ∀ (d : Nat) (P : MvPolynomial (Fin m) F),
      P.totalDegree ≤ d → MvPolynomial.bind₁ f P = 0 → P = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro P hd hzero
        by_contra hP0
        rcases em (∃ i : Fin m, MvPolynomial.bind₁ f (MvPolynomial.pderiv i P) ≠ 0) with
          hderiv | hno_deriv
        · exact (Nat.ne_of_lt (jacobianRank_lt_of_nonzero_deriv_annihilator f P hzero hderiv))
            hrank
        · push Not at hno_deriv
          by_cases hdeg0 : P.totalDegree = 0
          · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
            rw [hC, MvPolynomial.bind₁_C_right, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
              at hzero
            exact hP0 (by rw [hC, hzero, map_zero])
          · have hdeg_pos : 0 < P.totalDegree := Nat.pos_of_ne_zero hdeg0
            have hderiv_deg : ∀ i : Fin m, (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
              intro i
              classical
              rw [MvPolynomial.totalDegree]
              refine Finset.sup_le fun ν hν => ?_
              have hne : (MvPolynomial.pderiv i P).coeff ν ≠ 0 :=
                MvPolynomial.mem_support_iff.mp hν
              rw [MvPolynomial.coeff_pderiv] at hne
              have hmem : ν + Finsupp.single i 1 ∈ P.support := by
                rw [MvPolynomial.mem_support_iff]
                intro h0
                rw [h0, zero_mul] at hne
                exact hne rfl
              have hle' := MvPolynomial.le_totalDegree hmem
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index] at hle'
              · omega
              · rfl
            have hall_deriv : ∀ i : Fin m, MvPolynomial.pderiv i P = 0 := fun i =>
              ih (MvPolynomial.pderiv i P).totalDegree
                (Nat.lt_of_le_of_lt (hderiv_deg i) (by omega))
                _ le_rfl (hno_deriv i)
            rcases CharP.char_is_prime_or_zero F (ringChar F) with hprime | hzero_char
            · have : CharP F (ringChar F) := ringChar.charP F
              obtain ⟨Q, hQ0, hQpow, hQlt⟩ :=
                exists_pth_root_lt_totalDegree_of_pderiv_zero hprime P hP0 hdeg_pos hall_deriv
              have hbindQ : MvPolynomial.bind₁ f Q = 0 := by
                have hpow : (MvPolynomial.bind₁ f Q) ^ (ringChar F) = 0 := by
                  rw [← map_pow, hQpow, hzero]
                exact eq_zero_of_pow_eq_zero_domain hprime.ne_zero hpow
              exact hQ0 (ih Q.totalDegree (lt_of_lt_of_le hQlt hd) Q le_rfl hbindQ)
            · have hcp0 : CharP F 0 := hzero_char ▸ ringChar.charP F
              have : CharZero F := CharP.charP_to_charZero F
              have hC := pderiv_all_zero_charZero P hall_deriv
              rw [hC, MvPolynomial.totalDegree_C] at hdeg_pos
              exact Nat.lt_irrefl 0 hdeg_pos
  intro P hP
  exact hrec P.totalDegree P le_rfl hP

/-- General rank upper bound: over a perfect field (or char-0 field), if every algebraically
independent subfamily of `f` has size at most `r`, then `jacobianRank f ≤ r`. -/
theorem jacobianRank_le_of_forall_algIndep_le {F : Type} [Field F] [PerfectField F]
    {m n r : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (hle : ∀ (k : Nat) (I : Fin k ↪ Fin m), AlgebraicIndependent F (f ∘ I) → k ≤ r) :
    jacobianRank f ≤ r := by
  obtain ⟨I, C, hdet⟩ := matrix_exists_full_rank_submatrix (jacobianMatrixK f)
  have hrk_sub : jacobianRank (f ∘ I) = jacobianRank f := by
    apply le_antisymm (Matrix.rank_le_height _)
    have hmap : (jacobianMatrixK (f ∘ I)).submatrix id C =
        (jacobianMatrixK f).submatrix I C := by
      ext a b; rfl
    have hrk := Matrix.rank_of_det_ne_zero (hmap ▸ hdet)
    rw [Fintype.card_fin] at hrk
    calc jacobianRank f = ((jacobianMatrixK (f ∘ I)).submatrix id C).rank := hrk.symm
      _ ≤ (jacobianMatrixK (f ∘ I)).rank := Matrix.rank_submatrix_le _ id C
  exact hle (jacobianRank f) I (jacobianRank_eq_implies_algIndep (f ∘ I) hrk_sub)

/-! ## Section 3: Hard Direction Under `char F = 0 ∨ char F > δ ^ r` -/

/-- Exact `Finset` of `r`-tuples `(a_0, ..., a_{r-1})` in `ℕ^r` satisfying `∑ i, a i ≤ D`. -/
def boundedTuples : (r : Nat) → Nat → Finset (Fin r → Nat)
  | 0, _ => {Fin.elim0}
  | r + 1, D =>
      (Finset.range (D + 1)).biUnion fun k =>
        (boundedTuples r (D - k)).image (Fin.cons k)

/-- Exact membership predicate for `boundedTuples r D`: `v ∈ boundedTuples r D ↔ ∑ i, v i ≤ D`. -/
theorem mem_boundedTuples :
    ∀ (r D : Nat) (v : Fin r → Nat),
      v ∈ boundedTuples r D ↔ (∑ i : Fin r, v i) ≤ D := by
  intro r
  induction r with
  | zero =>
      intro D v
      simp only [boundedTuples, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, iff_true]
      exact funext fun i => Fin.elim0 i
  | succ r ih =>
      intro D v
      simp only [boundedTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, w, hw, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hws := (ih (D - k) w).mp hw
        omega
      · intro hv
        rw [Fin.sum_univ_succ] at hv
        have htail : (∑ i : Fin r, Fin.tail v i) = ∑ i : Fin r, v i.succ := rfl
        refine ⟨v 0, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) hv),
          Fin.tail v, (ih (D - v 0) (Fin.tail v)).mpr (by rw [htail]; omega), ?_⟩
        ext i
        refine Fin.cases rfl (fun j => rfl) i

/-- Hockey-stick identity: `∑ m ∈ range (D + 1), choose (m + r) r = choose (D + r + 1) (r + 1)`. -/
private theorem sum_range_choose_add (r D : Nat) :
    (∑ m ∈ Finset.range (D + 1), Nat.choose (m + r) r) = Nat.choose (D + r + 1) (r + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
      have h2 : D + 1 + r = D + r + 1 := by omega
      rw [Finset.sum_range_succ, ih, h2, add_comm, ← Nat.choose_succ_succ]

/-- Cardinality of `boundedTuples r D` equals `Nat.choose (D + r) r`. -/
theorem card_boundedTuples :
    ∀ (r D : Nat), (boundedTuples r D).card = Nat.choose (D + r) r := by
  intro r
  induction r with
  | zero =>
      intro D
      simp [boundedTuples]
  | succ r ih =>
      intro D
      rw [boundedTuples, Finset.card_biUnion]
      · have hcard : ∀ k ∈ Finset.range (D + 1),
            ((boundedTuples r (D - k)).image (@Fin.cons r (fun _ => Nat) k)).card =
              Nat.choose ((D - k) + r) r := by
          intro k _
          rw [Finset.card_image_of_injective _ (fun x y h => by
            ext i; exact congrFun h i.succ), ih (D - k)]
        rw [Finset.sum_congr rfl hcard]
        have hcongr : (∑ k ∈ Finset.range (D + 1), Nat.choose (D - k + r) r) =
            ∑ m ∈ Finset.range (D + 1), Nat.choose (m + r) r := by
          rw [← Finset.sum_range_reflect (fun m => Nat.choose (m + r) r) (D + 1)]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 2
        rw [hcongr, sum_range_choose_add r D, add_assoc]
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨w₂, _, h2⟩
        exact hne (congrFun h2 0).symm

/-- Elementary `ℕ` binomial bound: for `r ≥ 1` and `c ≤ a`,
`(a + c) ^ r ≤ a ^ r + (2 ^ r - 1) * a ^ (r - 1) * c`. -/
private theorem nat_pow_add_le :
    ∀ r, 1 ≤ r → ∀ a c, c ≤ a →
      (a + c) ^ r ≤ a ^ r + (2 ^ r - 1) * a ^ (r - 1) * c := by
  intro r hr
  induction r with
  | zero => exact absurd hr (by omega)
  | succ r ih =>
      intro a c hca
      rcases r with _ | r
      · simp
      · have ih' := ih (by omega) a c hca
        have hstep1 : (a + c) ^ (r + 2) = (a + c) ^ (r + 1) * (a + c) := by
          rw [pow_succ]
        rw [hstep1]
        have h1 : (a + c) ^ (r + 1) * (a + c) ≤
            (a ^ (r + 1) + (2 ^ (r + 1) - 1) * a ^ r * c) * (a + c) :=
          Nat.mul_le_mul_right (a + c) ih'
        have hc_le : (2 ^ (r + 1) - 1) * a ^ r * c * c ≤
            (2 ^ (r + 1) - 1) * a ^ (r + 1) * c := by
          calc (2 ^ (r + 1) - 1) * a ^ r * c * c
              = (2 ^ (r + 1) - 1) * a ^ r * (c * c) := by ring
            _ ≤ (2 ^ (r + 1) - 1) * a ^ r * (a * c) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right c hca)
            _ = (2 ^ (r + 1) - 1) * a ^ (r + 1) * c := by
                rw [pow_succ]; ring
        have h2pow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
        have h2succ : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
        have hcoeff : 1 + (2 ^ (r + 1) - 1) + (2 ^ (r + 1) - 1) = 2 ^ (r + 2) - 1 := by
          omega
        calc (a + c) ^ (r + 1) * (a + c)
            ≤ (a ^ (r + 1) + (2 ^ (r + 1) - 1) * a ^ r * c) * (a + c) := h1
          _ = a ^ (r + 2) + a ^ (r + 1) * c + (2 ^ (r + 1) - 1) * a ^ (r + 1) * c +
                (2 ^ (r + 1) - 1) * a ^ r * c * c := by
              rw [pow_succ]; ring
          _ ≤ a ^ (r + 2) + a ^ (r + 1) * c + (2 ^ (r + 1) - 1) * a ^ (r + 1) * c +
                (2 ^ (r + 1) - 1) * a ^ (r + 1) * c :=
              Nat.add_le_add_left hc_le _
          _ = a ^ (r + 2) + (1 + (2 ^ (r + 1) - 1) + (2 ^ (r + 1) - 1)) * a ^ (r + 1) * c := by
              ring
          _ = a ^ (r + 2) + (2 ^ (r + 2) - 1) * a ^ (r + 1) * c := by
              rw [hcoeff]

/-- Exact Perron/cardinality separation: for `r ≥ 1`, `δ ≥ 1`, choosing
`M := 2 ^ r * δ ^ (r - 1) * (δ ^ r + r) + (δ ^ r + r) + 1`, we strictly have
`Nat.choose (δ * M + δ ^ r + r) r < Nat.choose (M + r) r * (δ ^ r + 1)`. -/
theorem choose_perron_degree_gap (r δ : Nat) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    let C := δ ^ r + r
    let M := 2 ^ r * δ ^ (r - 1) * C + C + 1
    Nat.choose (δ * M + δ ^ r + r) r < Nat.choose (M + r) r * (δ ^ r + 1) := by
  intro C M
  have hfac_pos : 0 < Nat.factorial r := Nat.factorial_pos r
  rw [← Nat.mul_lt_mul_left hfac_pos]
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hM_ge_pow : M ^ r ≤ Nat.descFactorial (M + r) r := by
    have hMp : M ^ r = ∏ _i ∈ Finset.range r, M := by simp
    rw [Nat.descFactorial_eq_prod_range, hMp]
    exact Finset.prod_le_prod (fun i hi => by rw [Finset.mem_range] at hi; omega)
  have hR_le_pow : Nat.descFactorial (δ * M + δ ^ r + r) r ≤ (δ * M + C) ^ r := by
    have hadd : δ * M + δ ^ r + r = δ * M + C := by omega
    have hRp : (δ * M + C) ^ r = ∏ _i ∈ Finset.range r, (δ * M + C) := by simp
    rw [hadd, Nat.descFactorial_eq_prod_range, hRp]
    exact Finset.prod_le_prod (fun i _ => Nat.sub_le (δ * M + C) i)
  have hC_le_dM : C ≤ δ * M := by
    have hCM : C ≤ M := by
      dsimp [M]
      exact le_trans (Nat.le_add_left C (2 ^ r * δ ^ (r - 1) * C)) (Nat.le_succ _)
    exact le_trans hCM (by simpa using Nat.mul_le_mul_right M hδ)
  have hpow_gap := nat_pow_add_le r hr (δ * M) C hC_le_dM
  have hM_pos : 0 < M ^ (r - 1) := Nat.pow_pos (by dsimp [M]; exact Nat.succ_pos _)
  have hcoeff_lt : (2 ^ r - 1) * δ ^ (r - 1) * C < M :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right C (Nat.mul_le_mul_right (δ ^ (r - 1)) (Nat.sub_le (2 ^ r) 1)))
      (Nat.lt_succ_of_le (Nat.le_add_right (2 ^ r * δ ^ (r - 1) * C) C))
  have htail_lt : (2 ^ r - 1) * (δ * M) ^ (r - 1) * C < M ^ r := by
    have hrpow : M ^ r = M * M ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hsub : (2 ^ r - 1) * (δ ^ (r - 1) * M ^ (r - 1)) * C =
        ((2 ^ r - 1) * δ ^ (r - 1) * C) * M ^ (r - 1) := by ring
    rw [mul_pow, hrpow, hsub]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt hM_pos
  have h1 : Nat.descFactorial (δ * M + δ ^ r + r) r ≤
      (δ * M) ^ r + (2 ^ r - 1) * (δ * M) ^ (r - 1) * C :=
    le_trans hR_le_pow hpow_gap
  have h2 : (δ * M) ^ r + (2 ^ r - 1) * (δ * M) ^ (r - 1) * C < (δ * M) ^ r + M ^ r :=
    Nat.add_lt_add_left htail_lt ((δ * M) ^ r)
  have h3 : (δ * M) ^ r + M ^ r = M ^ r * (δ ^ r + 1) := by rw [mul_pow]; ring
  have h4 : M ^ r * (δ ^ r + 1) ≤ Nat.descFactorial (M + r) r * (δ ^ r + 1) :=
    Nat.mul_le_mul_right _ hM_ge_pow
  exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (h3 ▸ h4)

/-- Helper: `(MvPolynomial.sumAlgEquiv R σ τ q).totalDegree ≤ q.totalDegree`. -/
private theorem totalDegree_sumAlgEquiv_le {R σ τ : Type} [CommRing R]
    (q : MvPolynomial (σ ⊕ τ) R) :
    (MvPolynomial.sumAlgEquiv R σ τ q).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.sumAlgEquiv_C_inl,
    Finsupp.prod, map_prod]
  simp_rw [map_pow]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hμ)
  cases i with
  | inl s =>
      rw [MvPolynomial.sumAlgEquiv_X_inl]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hx1 : (MvPolynomial.X s : MvPolynomial σ (MvPolynomial τ R)).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ hx1).trans_eq (Nat.mul_one _)
  | inr t =>
      rw [MvPolynomial.sumAlgEquiv_X_inr, ← map_pow, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _

/-- Helper: `finrank K (span K (Set.range f)) ≤ Fintype.card ι` for any finite family `f : ι → M`. -/
private theorem finrank_span_range_le {K M ι : Type} [Field K] [AddCommGroup M] [Module K M]
    [Fintype ι] (f : ι → M) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card ι := by
  classical
  let L : (ι → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : ι, c i • f i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  have hle : Submodule.span K (Set.range f) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [L]
  calc Module.finrank K (Submodule.span K (Set.range f))
      ≤ Module.finrank K (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (ι → K) := L.finrank_range_le
    _ = Fintype.card ι := Module.finrank_pi K

/- Helper: coordinate-by-coordinate partial derivative in `Y_i` lifted to univariate polynomials
over `MvPolynomial (Fin r) B`. -/
private noncomputable def polyPDerivY {B : Type} [CommRing B] {r : Nat} (i : Fin r)
    (Q : Polynomial (MvPolynomial (Fin r) B)) : Polynomial (MvPolynomial (Fin r) B) :=
  Q.sum fun k c => Polynomial.monomial k (MvPolynomial.pderiv i c)

private theorem polyPDerivY_add {B : Type} [CommRing B] {r : Nat} (i : Fin r)
    (P Q : Polynomial (MvPolynomial (Fin r) B)) :
    polyPDerivY i (P + Q) = polyPDerivY i P + polyPDerivY i Q := by
  unfold polyPDerivY
  rw [Polynomial.sum_add_index] <;> simp

private theorem polyPDerivY_monomial {B : Type} [CommRing B] {r : Nat} (i : Fin r)
    (k : Nat) (c : MvPolynomial (Fin r) B) :
    polyPDerivY i (Polynomial.monomial k c) = Polynomial.monomial k (MvPolynomial.pderiv i c) := by
  unfold polyPDerivY
  rw [Polynomial.sum_monomial_index]
  simp

/-- Helper: finite-sum generalized chain rule for `(Q.map ev_g).eval (X t)` where
`ev_g := eval₂Hom (rename Subtype.val) g` (`s ∉ S_vars`). -/
private theorem polyEval_pderiv_of_notMem {F : Type} [Field F] {r n : Nat}
    {S_vars : Finset (Fin n)} (g : Fin r → MvPolynomial (Fin n) F)
    (Q : Polynomial (MvPolynomial (Fin r) (MvPolynomial S_vars F)))
    (t s : Fin n) (hs : s ∉ S_vars) :
    let ιB : MvPolynomial S_vars F →+* MvPolynomial (Fin n) F :=
      (MvPolynomial.rename Subtype.val).toRingHom
    let ev_g : MvPolynomial (Fin r) (MvPolynomial S_vars F) →+* MvPolynomial (Fin n) F :=
      MvPolynomial.eval₂Hom ιB g
    MvPolynomial.pderiv s ((Q.map ev_g).eval (MvPolynomial.X t)) =
      (∑ i : Fin r, (((polyPDerivY i Q).map ev_g).eval (MvPolynomial.X t)) *
        MvPolynomial.pderiv s (g i)) +
      ((Q.derivative.map ev_g).eval (MvPolynomial.X t)) *
        MvPolynomial.pderiv s (MvPolynomial.X t) := by
  classical
  intro ιB ev_g
  have hιB_deriv : ∀ b : MvPolynomial S_vars F, MvPolynomial.pderiv s (ιB b) = 0 := by
    intro b
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hmem
    have := MvPolynomial.vars_rename Subtype.val b hmem
    rcases Finset.mem_image.mp this with ⟨v, _, rfl⟩
    exact hs v.2
  have hev_deriv : ∀ c : MvPolynomial (Fin r) (MvPolynomial S_vars F),
      MvPolynomial.pderiv s (ev_g c) =
        ∑ i : Fin r, ev_g (MvPolynomial.pderiv i c) * MvPolynomial.pderiv s (g i) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C b =>
        simp only [ev_g, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
          Finset.sum_const_zero]
        exact hιB_deriv b
    | add p q hp hq =>
        simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p k hp =>
        rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.pderiv_mul, hp,
          Finset.sum_mul]
        have hterm : ∑ i : Fin r, ev_g (MvPolynomial.pderiv i (p * MvPolynomial.X k)) *
              MvPolynomial.pderiv s (g i) =
            (∑ i : Fin r, ev_g (MvPolynomial.pderiv i p) *
              MvPolynomial.pderiv s (g i) * g k) +
            ev_g p * MvPolynomial.pderiv s (g k) := by
          have h2 : ev_g p * MvPolynomial.pderiv s (g k) =
              ∑ i : Fin r, (if k = i then ev_g p * MvPolynomial.pderiv s (g i) else 0) := by
            rw [Finset.sum_ite_eq]; simp
          rw [h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
            map_add, map_mul]
          simp only [ev_g, MvPolynomial.eval₂Hom_X']
          by_cases hki : k = i
          · subst hki; simp [add_mul]; ring
          · simp [hki]; ring
        rw [hterm]
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
      simp only [Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂,
        polyPDerivY_add, add_mul, Finset.sum_add_distrib]
      ring
  | monomial k c =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial,
        polyPDerivY_monomial, Polynomial.derivative_monomial]
      rw [MvPolynomial.pderiv_mul, hev_deriv c, MvPolynomial.pderiv_pow, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · rw [map_mul, map_natCast]; ring

/-- Clean disjoint-partition equivalence `T_vars ⊕ S_vars ≃ Fin n` for `T_vars = univ \ S_vars`. -/
private def splitVarEquiv {n : Nat} (S_vars : Finset (Fin n)) :
    {j : Fin n // j ∈ Finset.univ \ S_vars} ⊕ {j : Fin n // j ∈ S_vars} ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun j :=
    if h : j ∈ S_vars then Sum.inr ⟨j, h⟩
    else Sum.inl ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩
  left_inv x := by
    cases x with
    | inl t =>
        have hnt : t.1 ∉ S_vars := (Finset.mem_sdiff.mp t.2).2
        simp [hnt]
    | inr s =>
        simp [s.2]
  right_inv j := by
    by_cases h : j ∈ S_vars <;> simp [h]

private theorem splitVarEquiv_symm_inl {n : Nat} (S_vars : Finset (Fin n))
    (t : {j : Fin n // j ∈ Finset.univ \ S_vars}) :
    (splitVarEquiv S_vars).symm t.1 = Sum.inl t := by
  have hnt : t.1 ∉ S_vars := (Finset.mem_sdiff.mp t.2).2
  simp [splitVarEquiv, hnt]

private theorem splitVarEquiv_symm_inr {n : Nat} (S_vars : Finset (Fin n))
    (s : {j : Fin n // j ∈ S_vars}) :
    (splitVarEquiv S_vars).symm s.1 = Sum.inr s := by
  simp [splitVarEquiv, s.2]

/- Partition algebra isomorphism `MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial T_vars (MvPolynomial S_vars F)`. -/
private noncomputable def phiSplit (F : Type) [Field F] {n : Nat} (S_vars : Finset (Fin n)) :
    MvPolynomial (Fin n) F ≃ₐ[F]
      MvPolynomial {j : Fin n // j ∈ Finset.univ \ S_vars} (MvPolynomial S_vars F) :=
  (MvPolynomial.renameEquiv F (splitVarEquiv S_vars).symm).trans
    (MvPolynomial.sumAlgEquiv F _ S_vars)

private theorem phiSplit_totalDegree_le (F : Type) [Field F] {n : Nat} (S_vars : Finset (Fin n))
    (p : MvPolynomial (Fin n) F) :
    (phiSplit F S_vars p).totalDegree ≤ p.totalDegree := by
  dsimp only [phiSplit, AlgEquiv.trans_apply]
  exact (totalDegree_sumAlgEquiv_le _).trans (by rw [MvPolynomial.totalDegree_renameEquiv])

private theorem phiSplit_rename (F : Type) [Field F] {n : Nat} (S_vars : Finset (Fin n))
    (b : MvPolynomial S_vars F) :
    phiSplit F S_vars (MvPolynomial.rename Subtype.val b) = MvPolynomial.C b := by
  let hcomp : (phiSplit F S_vars).toAlgHom.comp
      (MvPolynomial.rename Subtype.val : MvPolynomial S_vars F →ₐ[F] MvPolynomial (Fin n) F) =
      IsScalarTower.toAlgHom F (MvPolynomial S_vars F) _ := by
    ext x
    simp [phiSplit, splitVarEquiv_symm_inr, MvPolynomial.sumAlgEquiv_X_inr]
  exact AlgHom.congr_fun hcomp b

private theorem phiSplit_X (F : Type) [Field F] {n : Nat} (S_vars : Finset (Fin n))
    (u : {j : Fin n // j ∈ Finset.univ \ S_vars}) :
    phiSplit F S_vars (MvPolynomial.X u.1) = MvPolynomial.X u := by
  simp [phiSplit, splitVarEquiv_symm_inl, MvPolynomial.sumAlgEquiv_X_inl]

/-- Abstract Perron/counting linear dependence over any fraction field `K₀` of `B`. -/
private theorem bms_exists_poly_dep_over_frac {τ B K₀ : Type} [CommRing B] [IsDomain B]
    [Field K₀] [Algebra B K₀] [IsFractionRing B K₀]
    [Fintype τ] [DecidableEq τ] {r δ : Nat} (hr_pos : 0 < r) (hδ_pos : 1 ≤ δ)
    (hcard : Fintype.card τ = r)
    (h : Fin r → MvPolynomial τ B) (hdeg : ∀ i : Fin r, (h i).totalDegree ≤ δ)
    (t : τ) :
    let M : Nat := 2 ^ r * δ ^ (r - 1) * (δ ^ r + r) + (δ ^ r + r) + 1
    let idx := {a : Fin r → Nat // a ∈ boundedTuples r M} × Fin (δ ^ r + 1)
    ∃ c_num : idx → B, (∃ p₀ : idx, c_num p₀ ≠ 0) ∧
      (∑ p : idx, MvPolynomial.C (c_num p) *
        (∏ i : Fin r, (h i) ^ p.1.1 i) * (MvPolynomial.X t : MvPolynomial τ B) ^ p.2.1) = 0 := by
  classical
  intro M idx
  let eT : Fin r ≃ τ := (Fintype.equivFinOfCardEq hcard).symm
  let ψ : MvPolynomial τ B →+* MvPolynomial τ K₀ :=
    (MvPolynomial.mapAlgHom (Algebra.ofId B K₀)).toRingHom
  have hψ_inj : Function.Injective ψ :=
    MvPolynomial.map_injective _ (IsFractionRing.injective B K₀)
  let D_deg : Nat := δ * M + δ ^ r
  let monomFin (v : Fin r → Nat) : MvPolynomial τ K₀ :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u => v (eT.symm u)) (1 : K₀)
  let V_deg : Submodule K₀ (MvPolynomial τ K₀) :=
    Submodule.span K₀ (Set.range fun v : {v : Fin r → Nat // v ∈ boundedTuples r D_deg} => monomFin v.1)
  have hfinV_deg : Module.Finite K₀ V_deg := Module.Finite.span_of_finite K₀ (Set.finite_range _)
  have : Module.Finite K₀ V_deg := hfinV_deg
  have hmem_V : ∀ q : MvPolynomial τ K₀, q.totalDegree ≤ D_deg → q ∈ V_deg := by
    intro q hq
    rw [q.as_sum]
    refine Submodule.sum_mem V_deg fun μ hμ => ?_
    let v : Fin r → Nat := fun i => μ (eT i)
    have hv_sum : (∑ i : Fin r, v i) ≤ D_deg := by
      have htot := le_trans (MvPolynomial.le_totalDegree hμ) hq
      have heq_sum : (∑ i : Fin r, v i) = μ.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Equiv.sum_comp eT (fun u => μ u)
      rw [heq_sum]
      exact htot
    have hv_mem : v ∈ boundedTuples r D_deg := (mem_boundedTuples r D_deg v).mpr hv_sum
    have hmon_eq : MvPolynomial.monomial μ (q.coeff μ) = q.coeff μ • monomFin v := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      congr 1; ext u; simp [v]
    rw [hmon_eq]
    exact Submodule.smul_mem V_deg _ (Submodule.subset_span ⟨⟨v, hv_mem⟩, rfl⟩)
  have hfin_V : Module.finrank K₀ V_deg ≤ Nat.choose (D_deg + r) r := by
    refine (finrank_span_range_le _).trans_eq ?_
    rw [Fintype.card_coe, card_boundedTuples r D_deg]
  have hcard_gap := choose_perron_degree_gap r δ hr_pos hδ_pos
  let vec : idx → MvPolynomial τ K₀ := fun p =>
    (∏ i : Fin r, (ψ (h i)) ^ p.1.1 i) *
      (MvPolynomial.X t : MvPolynomial τ K₀) ^ p.2.1
  have hvec_mem : ∀ p : idx, vec p ∈ V_deg := by
    intro p
    apply hmem_V
    have hp1 : (∏ i : Fin r, (ψ (h i)) ^ p.1.1 i).totalDegree ≤ δ * M := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have hsum_a : ∑ i : Fin r, ((ψ (h i)) ^ p.1.1 i).totalDegree ≤
          ∑ i : Fin r, p.1.1 i * δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
        have h1 : (ψ (h i)).totalDegree ≤ (h i).totalDegree := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_mono ?_
          simpa [ψ] using MvPolynomial.support_map_subset (f := algebraMap B K₀) (p := h i)
        exact h1.trans (hdeg i)
      refine hsum_a.trans ?_
      rw [← Finset.sum_mul]
      have ha_le : (∑ i : Fin r, p.1.1 i) ≤ M := (mem_boundedTuples r M p.1.1).mp p.1.2
      rw [mul_comm δ M]
      exact Nat.mul_le_mul_right δ ha_le
    have hp2 : ((MvPolynomial.X t : MvPolynomial τ K₀) ^ p.2.1).totalDegree ≤ δ ^ r := by
      rw [MvPolynomial.totalDegree_X_pow]
      omega
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp1 hp2)
  let vecV : idx → V_deg := fun p => ⟨vec p, hvec_mem p⟩
  have hcard_idx : Module.finrank K₀ V_deg < Fintype.card idx := by
    have h1 : Fintype.card idx = Nat.choose (M + r) r * (δ ^ r + 1) := by
      simp [idx, Fintype.card_prod, Fintype.card_coe, card_boundedTuples r M]
    rw [h1]
    exact lt_of_le_of_lt hfin_V hcard_gap
  have hdep : ¬ LinearIndependent K₀ vecV :=
    mt LinearIndependent.fintype_card_le_finrank hcard_idx.not_ge
  obtain ⟨c, hsum_c, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  choose nd hmul using fun p : idx => IsLocalization.surj (nonZeroDivisors B) (c p)
  let num : idx → B := fun p => (nd p).1
  let den : idx → nonZeroDivisors B := fun p => (nd p).2
  let c_num : idx → B := fun p =>
    num p * ∏ q ∈ Finset.univ.erase p, (den q).1
  let D_prod : nonZeroDivisors B := ∏ q : idx, den q
  have hD_prod_eq : ∀ p : idx, (algebraMap B K₀ D_prod.1) * c p = algebraMap B K₀ (c_num p) := by
    intro p
    have h1 : D_prod.1 = (den p).1 * ∏ q ∈ Finset.univ.erase p, (den q).1 := by
      simp only [D_prod, Submonoid.coe_finsetProd]
      exact (Finset.mul_prod_erase Finset.univ (fun q => (den q).1) (Finset.mem_univ p)).symm
    have hp_mul : c p * algebraMap B K₀ (den p).1 = algebraMap B K₀ (num p) := hmul p
    calc algebraMap B K₀ D_prod.1 * c p
        = algebraMap B K₀ ((den p).1 * ∏ q ∈ Finset.univ.erase p, (den q).1) * c p := by
            rw [h1]
      _ = (c p * algebraMap B K₀ (den p).1) *
            algebraMap B K₀ (∏ q ∈ Finset.univ.erase p, (den q).1) := by
            rw [map_mul]; ring
      _ = algebraMap B K₀ (c_num p) := by
            rw [hp_mul, ← map_mul]
  have hc_num_ne : c_num p₀ ≠ 0 := by
    intro h0
    have h1 := hD_prod_eq p₀
    rw [h0, map_zero] at h1
    have hD0 : algebraMap B K₀ D_prod.1 ≠ 0 := by
      intro hdz
      have hnz : D_prod.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D_prod.2
      exact hnz (IsFractionRing.injective B K₀ (by rwa [map_zero]))
    exact (mul_eq_zero.mp h1).elim hD0 hp₀
  have hψ_alg : ∀ b : B, ψ (MvPolynomial.C b) = MvPolynomial.C (algebraMap B K₀ b) := by
    intro b; simp [ψ, Algebra.ofId]
  have hψ_X : ψ (MvPolynomial.X t) = MvPolynomial.X t := by
    simp [ψ]
  have hsum_K₀ : ψ (∑ p : idx, MvPolynomial.C (c_num p) *
      (∏ i : Fin r, (h i) ^ p.1.1 i) *
      (MvPolynomial.X t : MvPolynomial τ B) ^ p.2.1) = 0 := by
    rw [map_sum]
    have hterm_map : ∀ p : idx,
        ψ (MvPolynomial.C (c_num p) * (∏ i : Fin r, (h i) ^ p.1.1 i) *
          (MvPolynomial.X t : MvPolynomial τ B) ^ p.2.1) =
        (algebraMap B K₀ D_prod.1 * c p) • vec p := by
      intro p
      rw [map_mul, map_mul, map_prod, hψ_alg, map_pow, hψ_X, hD_prod_eq p]
      simp_rw [map_pow]
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      dsimp only [vec]
      ring
    simp_rw [hterm_map, ← smul_smul, ← Finset.smul_sum]
    have hsum_vec : ∑ p : idx, c p • vec p = 0 := by
      have := congrArg Subtype.val hsum_c
      simpa [vecV] using this
    rw [hsum_vec, smul_zero]
  exact ⟨c_num, ⟨p₀, hc_num_ne⟩, hψ_inj (by rwa [map_zero])⟩

/-- Helper constructing a nonzero polynomial relation `Q₀(g, X_t) = 0` of `Z`-degree `≤ δ ^ r`. -/
private theorem bms_exists_Z_relation {F : Type} [Field F] {r n δ : Nat}
    (hr_pos : 0 < r) (hδ_pos : 1 ≤ δ)
    (g : Fin r → MvPolynomial (Fin n) F) (hdeg : ∀ i : Fin r, (g i).totalDegree ≤ δ)
    (S_vars : Finset (Fin n)) (hT_card : (Finset.univ \ S_vars).card = r)
    (t : {j : Fin n // j ∈ Finset.univ \ S_vars}) :
    let B := MvPolynomial S_vars F
    let ιB : B →+* MvPolynomial (Fin n) F := (MvPolynomial.rename Subtype.val).toRingHom
    let ev_g : MvPolynomial (Fin r) B →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom ιB g
    ∃ Q₀ : Polynomial (MvPolynomial (Fin r) B),
      Q₀ ≠ 0 ∧ Q₀.natDegree ≤ δ ^ r ∧
      (Q₀.map ev_g).eval (MvPolynomial.X t.1) = 0 := by
  classical
  let T_vars := Finset.univ \ S_vars
  let B := MvPolynomial S_vars F
  let ιB : B →+* MvPolynomial (Fin n) F := (MvPolynomial.rename Subtype.val).toRingHom
  let ev_g : MvPolynomial (Fin r) B →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom ιB g
  let Φsplit := phiSplit F S_vars
  have hT_fintype : Fintype.card T_vars = r := by simpa using hT_card
  have hΦ_deg : ∀ i : Fin r, (Φsplit (g i)).totalDegree ≤ δ := fun i =>
    (phiSplit_totalDegree_le F S_vars (g i)).trans (hdeg i)
  obtain ⟨c_num, ⟨p₀, hc_num_ne⟩, hsum_B⟩ :=
    bms_exists_poly_dep_over_frac (τ := T_vars) (B := B) (K₀ := FractionRing B) hr_pos hδ_pos
      hT_fintype (fun i => Φsplit (g i)) hΦ_deg t
  let M : Nat := 2 ^ r * δ ^ (r - 1) * (δ ^ r + r) + (δ ^ r + r) + 1
  let Q₀ : Polynomial (MvPolynomial (Fin r) B) :=
    ∑ b : Fin (δ ^ r + 1), Polynomial.monomial b.1
      (∑ a : {a : Fin r → Nat // a ∈ boundedTuples r M},
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (c_num (a, b)))
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    have hcoeff_b : (Q₀.coeff p₀.2.1).coeff (Finsupp.equivFunOnFinite.symm p₀.1.1) = 0 := by
      rw [h0]
      simp
    have hb_calc : Q₀.coeff p₀.2.1 =
        ∑ a : {a : Fin r → Nat // a ∈ boundedTuples r M},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (c_num (a, p₀.2)) := by
      simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single p₀.2]
      · simp
      · intro b _ hne
        rw [ite_eq_right (fun h => hne (Fin.ext h))]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hb_calc, MvPolynomial.coeff_sum] at hcoeff_b
    rw [Finset.sum_eq_single p₀.1] at hcoeff_b
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff_b
      exact hc_num_ne hcoeff_b
    · intro a _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      exact hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hQ₀_deg : Q₀.natDegree ≤ δ ^ r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hQ₀_eval : (Q₀.map ev_g).eval (MvPolynomial.X t.1) = 0 := by
    have hback := congrArg Φsplit.symm hsum_B
    rw [map_zero, map_sum] at hback
    have hsum_eq : (Q₀.map ev_g).eval (MvPolynomial.X t.1) =
        ∑ p, Φsplit.symm (MvPolynomial.C (c_num p) *
          (∏ i : Fin r, (Φsplit (g i)) ^ p.1.1 i) *
          (MvPolynomial.X t : MvPolynomial T_vars B) ^ p.2.1) := by
      simp only [Q₀, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_monomial,
        Polynomial.eval_monomial, map_sum, ev_g]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmon : MvPolynomial.eval₂Hom ιB g
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (c_num (a, b))) =
          ιB (c_num (a, b)) * ∏ i : Fin r, (g i) ^ a.1 i := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod,
          map_prod]
        simp_rw [map_pow, MvPolynomial.eval₂Hom_X']
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ _)]
        · refine Finset.prod_congr rfl fun i _ => rfl
        · intro i _ hi
          rw [Finsupp.notMem_support_iff] at hi
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hi
          simp [hi]
      rw [hmon, map_mul, map_mul, map_prod]
      have h1 : Φsplit.symm (MvPolynomial.C (c_num (a, b))) = ιB (c_num (a, b)) := by
        apply Φsplit.injective
        rw [AlgEquiv.apply_symm_apply]
        dsimp only [Φsplit, ιB]
        exact (phiSplit_rename F S_vars (c_num (a, b))).symm
      have h2 : Φsplit.symm (MvPolynomial.X t : MvPolynomial T_vars B) = MvPolynomial.X t.1 := by
        apply Φsplit.injective
        rw [AlgEquiv.apply_symm_apply]
        dsimp only [Φsplit]
        exact (phiSplit_X F S_vars t).symm
      simp_rw [map_pow, AlgEquiv.symm_apply_apply]
      rw [h1, h2, mul_assoc]
    rwa [hsum_eq]
  exact ⟨Q₀, hQ₀_ne, hQ₀_deg, hQ₀_eval⟩

/-- Helper extracting minimal `Z`-degree relation `Q_t(g, X_t) = 0` for `t ∈ T_vars`. -/
private theorem bms_exists_min_deg_Z_relation {F : Type} [Field F] {r n δ : Nat}
    (hr_pos : 0 < r) (hδ_pos : 1 ≤ δ)
    (g : Fin r → MvPolynomial (Fin n) F) (hdeg : ∀ i : Fin r, (g i).totalDegree ≤ δ)
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (S_vars : Finset (Fin n)) (hT_card : (Finset.univ \ S_vars).card = r)
    (hev_g_inj : Function.Injective (MvPolynomial.eval₂Hom
      ((MvPolynomial.rename Subtype.val : MvPolynomial S_vars F →ₐ[F] MvPolynomial (Fin n) F).toRingHom)
      g))
    (t : {j : Fin n // j ∈ Finset.univ \ S_vars}) :
    let B := MvPolynomial S_vars F
    let ιB : B →+* MvPolynomial (Fin n) F := (MvPolynomial.rename Subtype.val).toRingHom
    let ev_g : MvPolynomial (Fin r) B →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom ιB g
    ∃ Q : Polynomial (MvPolynomial (Fin r) B),
      Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Q.natDegree ≤ δ ^ r ∧
      (Q.map ev_g).eval (MvPolynomial.X t.1) = 0 ∧
      ((Q.derivative.map ev_g).eval (MvPolynomial.X t.1)) ≠ 0 := by
  classical
  let B := MvPolynomial S_vars F
  let ιB : B →+* MvPolynomial (Fin n) F := (MvPolynomial.rename Subtype.val).toRingHom
  let ev_g : MvPolynomial (Fin r) B →+* MvPolynomial (Fin n) F := MvPolynomial.eval₂Hom ιB g
  obtain ⟨Q₀, hQ₀_ne, hQ₀_deg, hQ₀_eval⟩ :=
    bms_exists_Z_relation hr_pos hδ_pos g hdeg S_vars hT_card t
  let pred : Nat → Prop := fun d =>
    ∃ Q : Polynomial (MvPolynomial (Fin r) B),
      Q ≠ 0 ∧ Q.natDegree = d ∧ (Q.map ev_g).eval (MvPolynomial.X t.1) = 0
  have hex_pred : ∃ d, pred d := ⟨Q₀.natDegree, Q₀, hQ₀_ne, rfl, hQ₀_eval⟩
  let d_min := Nat.find hex_pred
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_eval⟩ := Nat.find_spec hex_pred
  have hQ_deg' : Q.natDegree = d_min := hQ_deg
  have hd_le : d_min ≤ δ ^ r := (Nat.find_min' hex_pred ⟨Q₀, hQ₀_ne, rfl, hQ₀_eval⟩).trans hQ₀_deg
  have hd_pos : 1 ≤ d_min := by
    by_contra h0
    have hd0 : d_min = 0 := by omega
    have hQd0 : Q.natDegree = 0 := hQ_deg'.trans hd0
    have hQc := Polynomial.eq_C_of_natDegree_eq_zero hQd0
    have hce0 : Q.coeff 0 ≠ 0 := fun h => hQ_ne (by rw [hQc, h, Polynomial.C_0])
    rw [hQc, Polynomial.map_C, Polynomial.eval_C] at hQ_eval
    exact hce0 (hev_g_inj (hQ_eval.trans (map_zero ev_g).symm))
  have hd_ne_char : (d_min : F) ≠ 0 := by
    intro h0
    rcases hchar with hz | hgt
    · have hcp0 : CharP F 0 := hz ▸ ringChar.charP F
      have : CharZero F := CharP.charP_to_charZero F
      exact (Nat.ne_of_gt hd_pos) (Nat.cast_eq_zero.mp h0)
    · have hdvd : ringChar F ∣ d_min := (ringChar.spec F d_min).mp h0
      have hle := Nat.le_of_dvd hd_pos hdvd
      omega
  have hderiv_ne : Q.derivative ≠ 0 := by
    intro h0
    have hlead : (Q.derivative.coeff (d_min - 1)) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hlc_def : Q.coeff d_min = Q.leadingCoeff := by
      rw [← hQ_deg', Polynomial.leadingCoeff]
    have hnat : ((d_min - 1 : Nat) : MvPolynomial (Fin r) B) + 1 = d_min := by
      simpa using congrArg (Nat.cast (R := MvPolynomial (Fin r) B))
        (show d_min - 1 + 1 = d_min by omega)
    rw [Polynomial.coeff_derivative, show d_min - 1 + 1 = d_min by omega, hlc_def, hnat] at hlead
    have hchar_poly : ((d_min : MvPolynomial (Fin r) B)) =
        MvPolynomial.C (MvPolynomial.C (d_min : F)) := by
      norm_cast
    rw [hchar_poly] at hlead
    have hlc : Q.leadingCoeff = 0 := by
      rcases mul_eq_zero.mp hlead with hq | hc
      · exact hq
      · exfalso
        apply hd_ne_char
        rw [MvPolynomial.C_eq_zero, MvPolynomial.C_eq_zero] at hc
        exact hc
    exact hQ_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  have hderiv_deg : Q.derivative.natDegree < d_min :=
    hQ_deg' ▸ Polynomial.natDegree_derivative_lt (by omega : Q.natDegree ≠ 0)
  have hderiv_eval : ((Q.derivative.map ev_g).eval (MvPolynomial.X t.1)) ≠ 0 := by
    intro hev0
    exact Nat.find_min hex_pred hderiv_deg ⟨Q.derivative, hderiv_ne, rfl, hev0⟩
  exact ⟨Q, hQ_ne, hd_pos.trans_eq hQ_deg'.symm, (hQ_deg' ▸ hd_le), hQ_eval, hderiv_eval⟩

private theorem eval₂_rename_injective_of_sumElim_algIndep {F : Type} [Field F] {r n : Nat}
    (g : Fin r → MvPolynomial (Fin n) F) (S_vars : Finset (Fin n))
    (hbig_ind : AlgebraicIndependent F
      (Sum.elim g (fun x : S_vars => (MvPolynomial.X x.1 : MvPolynomial (Fin n) F)))) :
    Function.Injective (MvPolynomial.eval₂Hom
      ((MvPolynomial.rename Subtype.val :
        MvPolynomial S_vars F →ₐ[F] MvPolynomial (Fin n) F).toRingHom)
      g) := by
  let R := MvPolynomial (Fin n) F
  let B := MvPolynomial S_vars F
  let ιB : B →+* R := (MvPolynomial.rename Subtype.val).toRingHom
  let ev_g : MvPolynomial (Fin r) B →+* R := MvPolynomial.eval₂Hom ιB g
  let sumEq := MvPolynomial.sumAlgEquiv F (Fin r) S_vars
  have hev_comp : ev_g.comp sumEq.toRingHom =
      (MvPolynomial.aeval (Sum.elim g (fun x : S_vars => (MvPolynomial.X x.1 : R))) :
        MvPolynomial (Fin r ⊕ S_vars) F →ₐ[F] R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : sumEq (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simpa [MvPolynomial.algebraMap_eq] using sumEq.commutes c
      change ev_g (sumEq (MvPolynomial.C c)) =
        (MvPolynomial.aeval (Sum.elim g (fun x : S_vars => (MvPolynomial.X x.1 : R))))
          (MvPolynomial.C c)
      rw [hc, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      exact (MvPolynomial.rename Subtype.val : B →ₐ[F] R).commutes c
    · intro x
      cases x with
      | inl i =>
          change ev_g (sumEq (MvPolynomial.X (Sum.inl i))) =
            (MvPolynomial.aeval (Sum.elim g (fun x : S_vars => (MvPolynomial.X x.1 : R))))
              (MvPolynomial.X (Sum.inl i))
          dsimp only [ev_g, sumEq]
          rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
          rfl
      | inr s =>
          change ev_g (sumEq (MvPolynomial.X (Sum.inr s))) =
            (MvPolynomial.aeval (Sum.elim g (fun x : S_vars => (MvPolynomial.X x.1 : R))))
              (MvPolynomial.X (Sum.inr s))
          dsimp only [ev_g, ιB, sumEq]
          rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.eval₂Hom_C]
          change MvPolynomial.rename Subtype.val (MvPolynomial.X s) = _
          rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
          rfl
  intro p q hpq
  obtain ⟨p', rfl⟩ := sumEq.surjective p
  obtain ⟨q', rfl⟩ := sumEq.surjective q
  change (ev_g.comp sumEq.toRingHom) p' = (ev_g.comp sumEq.toRingHom) q' at hpq
  rw [hev_comp] at hpq
  exact congrArg sumEq (hbig_ind hpq)

/-- **BMS '13 Hard Direction (Bounded-Degree Jacobian Sufficiency Under `char = 0 ∨ char > δ^r`):**
Given `g : Fin r → MvPolynomial (Fin n) F` algebraically independent over `F` with
`∀ i, (g i).totalDegree ≤ δ`, and enforcing `ringChar F = 0 ∨ ringChar F > δ ^ r`,
there exists an `r`-column subset `C : Fin r ↪ Fin n` whose Jacobian minor has nonzero
determinant, hence **`jacobianRank g = r`**. -/
theorem bms_jacobian_rank_eq_of_algIndep {F : Type} [Field F] {r n δ : Nat}
    (g : Fin r → MvPolynomial (Fin n) F) (hg : AlgebraicIndependent F g)
    (hdeg : ∀ i : Fin r, (g i).totalDegree ≤ δ)
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r) :
    ∃ C : Fin r ↪ Fin n,
      ((jacobianMatrix g).submatrix id C).det ≠ 0 ∧ jacobianRank g = r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_, ?_⟩
    · simp [Matrix.det_isEmpty]
    · exact Nat.eq_zero_of_le_zero (Matrix.rank_le_height _)
  have hδ_pos : 1 ≤ δ := by
    by_contra h0
    have hδ0 : δ = 0 := by omega
    have hg0 : (g ⟨0, hr_pos⟩).totalDegree = 0 := by
      have := hdeg ⟨0, hr_pos⟩; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hg0
    let c0 := (g ⟨0, hr_pos⟩).coeff 0
    have hzero : MvPolynomial.aeval g
        (MvPolynomial.X ⟨0, hr_pos⟩ - MvPolynomial.C c0) = 0 := by
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hg0, sub_self]
    have hne : (MvPolynomial.X ⟨0, hr_pos⟩ - MvPolynomial.C c0 : MvPolynomial (Fin r) F) ≠ 0 := by
      intro h
      have h0coeff := congrArg (fun p => p.coeff 0) h
      have hs0 : Finsupp.single (⟨0, hr_pos⟩ : Fin r) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        AddMonoidAlgebra.coeff_zero, hs0, ↓reduceIte, zero_sub] at h0coeff
      have hc0_0 : c0 = 0 := neg_eq_zero.mp (by simpa using h0coeff)
      have h1 := congrArg (fun p => p.coeff (Finsupp.single ⟨0, hr_pos⟩ 1)) h
      simp [MvPolynomial.coeff_X, hc0_0] at h1
    exact hne (hg.eq_zero_of_aeval_eq_zero _ hzero)
  let R := MvPolynomial (Fin n) F
  let s : Set R := Set.range g
  let t : Set R := Set.range g ∪ Set.range (MvPolynomial.X (R := F) (σ := Fin n))
  have hst : s ⊆ t := Set.subset_union_left
  have hs_ind : AlgebraicIndepOn F id s :=
    (algebraicIndependent_subtype_range hg.injective).mpr hg
  have ht_alg : Algebra.IsAlgebraic (Algebra.adjoin F t) R := by
    refine ⟨fun x => ?_⟩
    have hx_top : x ∈ (⊤ : Subalgebra F R) := Algebra.mem_top
    rw [← MvPolynomial.adjoin_range_X] at hx_top
    have hle : Algebra.adjoin F (Set.range (MvPolynomial.X (R := F) (σ := Fin n))) ≤
        Algebra.adjoin F t := Algebra.adjoin_mono Set.subset_union_right
    exact isAlgebraic_algebraMap (⟨x, hle hx_top⟩ : Algebra.adjoin F t)
  obtain ⟨u, hsu, hut, hu⟩ := exists_isTranscendenceBasis_between s t hst hs_ind
  let S_vars : Finset (Fin n) :=
    Finset.univ.filter fun j => (MvPolynomial.X j : R) ∈ u \ s
  let T_vars : Finset (Fin n) := Finset.univ \ S_vars
  have hu_eq : u = s ∪ (MvPolynomial.X '' (S_vars : Set (Fin n))) := by
    ext x
    constructor
    · intro hxu
      by_cases hxs : x ∈ s
      · exact Or.inl hxs
      · have hxt : x ∈ t := hut hxu
        rcases hxt with hx_s | ⟨j, rfl⟩
        · exact absurd hx_s hxs
        · exact Or.inr ⟨j, by simpa [S_vars] using ⟨hxu, hxs⟩, rfl⟩
    · rintro (hxs | ⟨j, hj, rfl⟩)
      · exact hsu hxs
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
          S_vars] at hj
        exact hj.1
  have hu_card : Cardinal.mk u = (n : Cardinal) := by
    have h1 := hu.cardinalMk_eq_trdeg
    have h2 : Algebra.trdeg F R = (n : Cardinal) := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h2] at h1
  have hdisj : Disjoint s (MvPolynomial.X '' (S_vars : Set (Fin n))) := by
    rw [Set.disjoint_left]
    rintro x hxs ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
      S_vars] at hj
    exact hj.2 hxs
  have hS_fin_card : r + S_vars.card = n := by
    have hs_card : Cardinal.mk s = (r : Cardinal) := by
      simpa [s] using Cardinal.mk_range_eq_of_injective hg.injective
    have hX_inj : Function.Injective (fun x : S_vars => (MvPolynomial.X x.1 : R)) :=
      fun a b h => Subtype.ext (MvPolynomial.X_injective h)
    have h_range : (MvPolynomial.X (R := F) '' (S_vars : Set (Fin n))) =
        Set.range (fun x : S_vars => (MvPolynomial.X x.1 : R)) := by
      ext z; simp
    have hX_card : Cardinal.mk (MvPolynomial.X (R := F) '' (S_vars : Set (Fin n))) =
        (S_vars.card : Cardinal) := by
      rw [h_range]
      simpa using Cardinal.mk_range_eq_of_injective hX_inj
    have hu_sum := Cardinal.mk_union_of_disjoint hdisj
    rw [← hu_eq, hu_card, hs_card, hX_card] at hu_sum
    exact_mod_cast hu_sum.symm
  have hT_card : T_vars.card = r := by
    have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) S_vars
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hpart
    dsimp only [T_vars]
    omega
  let eT : Fin r ≃ T_vars := (Finset.equivFinOfCardEq hT_card).symm
  let B := MvPolynomial S_vars F
  let ιB : B →+* R := (MvPolynomial.rename Subtype.val).toRingHom
  let ev_g : MvPolynomial (Fin r) B →+* R := MvPolynomial.eval₂Hom ιB g
  have hev_g_inj : Function.Injective ev_g := by
    let bigFamily : Fin r ⊕ S_vars → R := Sum.elim g (fun x => MvPolynomial.X x.1)
    have hbig_inj : Function.Injective bigFamily := by
      intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (hg.injective hxy)
          | inr v =>
              exfalso
              dsimp only [bigFamily, Sum.elim_inl, Sum.elim_inr] at hxy
              exact (Set.disjoint_left.mp hdisj) ⟨i, hxy⟩ ⟨v.1, v.2, rfl⟩
      | inr v =>
          cases y with
          | inl i =>
              exfalso
              dsimp only [bigFamily, Sum.elim_inl, Sum.elim_inr] at hxy
              exact (Set.disjoint_left.mp hdisj) ⟨i, hxy.symm⟩ ⟨v.1, v.2, rfl⟩
          | inr w =>
              exact congrArg Sum.inr (Subtype.ext (MvPolynomial.X_injective hxy))
    have hbig_range : Set.range bigFamily = u := by
      rw [hu_eq]
      ext z
      simp only [Set.mem_range, Sum.exists, bigFamily, Sum.elim_inl, Sum.elim_inr,
        Set.mem_union, s, Set.mem_image, Finset.mem_coe, Subtype.exists]
      constructor
      · rintro (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
    have hbig_ind : AlgebraicIndependent F bigFamily := by
      rw [← algebraicIndependent_subtype_range hbig_inj, hbig_range]
      exact hu.1
    exact eval₂_rename_injective_of_sumElim_algIndep g S_vars hbig_ind
  have hmin_Q : ∀ t : T_vars,
      ∃ Q : Polynomial (MvPolynomial (Fin r) B),
        Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Q.natDegree ≤ δ ^ r ∧
        (Q.map ev_g).eval (MvPolynomial.X t.1) = 0 ∧
        ((Q.derivative.map ev_g).eval (MvPolynomial.X t.1)) ≠ 0 :=
    fun t => bms_exists_min_deg_Z_relation hr_pos hδ_pos g hdeg hchar S_vars hT_card hev_g_inj t
  choose Q_fn hQ_ne hQ_pos hQ_le hQ_eval hQ_deriv using hmin_Q
  let A : Matrix (Fin r) (Fin r) R := Matrix.of fun a i =>
    ((polyPDerivY i (Q_fn (eT a))).map ev_g).eval (MvPolynomial.X (eT a).1)
  let C : Fin r ↪ Fin n := ⟨fun b => (eT b).1, Subtype.val_injective.comp eT.injective⟩
  let J_T : Matrix (Fin r) (Fin r) R := (jacobianMatrix g).submatrix id C
  let D : Matrix (Fin r) (Fin r) R := Matrix.diagonal fun a =>
    -(((Q_fn (eT a)).derivative.map ev_g).eval (MvPolynomial.X (eT a).1))
  have hAJ : A * J_T = D := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.mul_apply, A, J_T, jacobianMatrix, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, D, Matrix.diagonal_apply]
    dsimp only [C]
    have hTs : (eT b).1 ∉ S_vars := (Finset.mem_sdiff.mp (eT b).2).2
    have h0 := polyEval_pderiv_of_notMem g (Q_fn (eT a)) (eT a).1 (eT b).1 hTs
    dsimp only at h0
    rw [hQ_eval (eT a), map_zero] at h0
    have hX : MvPolynomial.pderiv (eT b).1 (MvPolynomial.X (eT a).1 : R) =
        if a = b then 1 else 0 := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (eT b).1 ≠ (eT a).1 := fun h => hab (eT.injective (Subtype.ext h)).symm
        rw [ite_eq_right (fun h => hne.symm h), ite_eq_right (fun h => hab h)]
    rw [hX] at h0
    have hsum_eq : ∑ i : Fin r,
        ((polyPDerivY i (Q_fn (eT a))).map ev_g).eval (MvPolynomial.X (eT a).1) *
          MvPolynomial.pderiv (eT b).1 (g i) =
        if a = b then
          -(((Q_fn (eT a)).derivative.map ev_g).eval (MvPolynomial.X (eT a).1))
        else 0 := by
      have heq := eq_neg_of_add_eq_zero_left h0.symm
      by_cases hab : a = b
      · subst hab; simpa [ev_g, ιB] using heq
      · simpa [ev_g, ιB, hab] using heq
    exact hsum_eq
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro a _
    exact neg_ne_zero.mpr (hQ_deriv (eT a))
  have hJT_det : J_T.det ≠ 0 := by
    have hmul : A.det * J_T.det = D.det := by rw [← Matrix.det_mul, hAJ]
    intro h0
    rw [h0, mul_zero] at hmul
    exact hD_det hmul.symm
  have hrk_ge : r ≤ jacobianRank g := jacobianRank_ge_of_det_ne_zero g id C hJT_det
  have hrk_le : jacobianRank g ≤ r := Matrix.rank_le_height _
  exact ⟨C, hJT_det, le_antisymm hrk_le hrk_ge⟩

/-- **BMS '13 Unified Jacobian Rank Criterion (Enforcing `char = 0 ∨ char > δ ^ r`):**
Over any perfect or char-0 field `F` satisfying `ringChar F = 0 ∨ ringChar F > δ ^ r`,
a tuple `g : Fin r → MvPolynomial (Fin n) F` of total degree `≤ δ` is algebraically independent
if and only if `jacobianRank g = r`. -/
theorem bms_jacobian_criterion_of_bounded_degree {F : Type} [Field F] [PerfectField F]
    {r n δ : Nat} (g : Fin r → MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin r, (g i).totalDegree ≤ δ)
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r) :
    AlgebraicIndependent F g ↔ jacobianRank g = r :=
  ⟨fun hg => by
      obtain ⟨_, _, hrk⟩ := bms_jacobian_rank_eq_of_algIndep g hg hdeg hchar
      exact hrk,
   fun hrk => jacobianRank_eq_implies_algIndep g hrk⟩

/-- Every finite family `f : Fin m → MvPolynomial (Fin n) F` over a field admits a maximal
algebraically independent subfamily `I : Fin r ↪ Fin m` (transcendence basis of `F[f]`). -/
theorem exists_max_algIndep_subfamily {F : Type} [Field F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    ∃ (r : Nat) (I : Fin r ↪ Fin m),
      AlgebraicIndependent F (f ∘ I) ∧
      ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j) := by
  classical
  let s0 : Set (MvPolynomial (Fin n) F) := ∅
  have hs0 : AlgebraicIndepOn F id s0 :=
    (algebraicIndependent_empty_iff F (MvPolynomial (Fin n) F)).mpr
      (FaithfulSMul.algebraMap_injective F _)
  obtain ⟨B, -, hmaxB⟩ := exists_maximal_algebraicIndependent s0 (Set.range f)
    (Set.empty_subset _) hs0
  have hB_sub : B ⊆ Set.range f := hmaxB.1.2
  have hB_fin : B.Finite := (Set.finite_range f).subset hB_sub
  have : Fintype B := hB_fin.fintype
  have hchoose : ∀ b : B, ∃ i : Fin m, f i = b.1 := fun b => hB_sub b.2
  choose Ifn hIfn using hchoose
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  have hI_inj : Function.Injective (Ifn ∘ eB) := by
    intro a b hab
    have h1 : (eB a).1 = (eB b).1 := by
      have := congrArg f hab
      dsimp only [Function.comp_apply] at this
      rwa [hIfn (eB a), hIfn (eB b)] at this
    exact eB.injective (Subtype.ext h1)
  let I : Fin (Fintype.card B) ↪ Fin m := ⟨Ifn ∘ eB, hI_inj⟩
  have hrangeI : Set.range (f ∘ I) = B := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      change f (Ifn (eB a)) ∈ B
      rw [hIfn]
      exact (eB a).2
    · intro hx
      refine ⟨eB.symm ⟨x, hx⟩, ?_⟩
      simp [I, hIfn]
  have hFI_inj : Function.Injective (f ∘ I) := by
    intro a b hab
    change f (Ifn (eB a)) = f (Ifn (eB b)) at hab
    rw [hIfn (eB a), hIfn (eB b)] at hab
    exact eB.injective (Subtype.ext hab)
  have hI_ind : AlgebraicIndependent F (f ∘ I) := by
    rw [← algebraicIndependent_subtype_range hFI_inj, hrangeI]
    exact hmaxB.1.1
  have hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j) := by
    intro j
    rw [hrangeI]
    by_cases hfj : f j ∈ B
    · exact isAlgebraic_algebraMap (⟨f j, Algebra.subset_adjoin hfj⟩ : Algebra.adjoin F B)
    · by_contra htr
      have htrans : Transcendental (Algebra.adjoin F B) (f j) := htr
      have hins : AlgebraicIndepOn F id (insert (f j) B) := by
        rw [AlgebraicIndepOn.insert_iff (s := B) (i := f j) (x := id) hfj, Set.image_id]
        exact ⟨hmaxB.1.1, htrans⟩
      have hsub_ins : insert (f j) B ⊆ Set.range f :=
        Set.insert_subset ⟨j, rfl⟩ hB_sub
      have heq_ins : insert (f j) B = B :=
        (hmaxB.2 ⟨hins, hsub_ins⟩ (Set.subset_insert (f j) B)).antisymm
          (Set.subset_insert (f j) B)
      exact hfj (heq_ins ▸ Set.mem_insert (f j) B)
  exact ⟨Fintype.card B, I, hI_ind, hI_alg⟩

/-! ## Section 4: Faithful Linear Maps, Vandermonde+Shift, & Black-Box PIT -/

/-- A map `Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F` is **faithful** to a
polynomial family `f : Fin m → MvPolynomial (Fin n) F` (BMS '13 Definition 2.1) if it
preserves algebraic independence of every algebraically independent subfamily of `f`. -/
def IsFaithfulMap {F : Type} [Field F] {m n k : Nat}
    (f : Fin m → MvPolynomial (Fin n) F)
    (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F) : Prop :=
  ∀ (r : Nat) (I : Fin r ↪ Fin m),
    AlgebraicIndependent F (f ∘ I) → AlgebraicIndependent F (fun i => Φ (f (I i)))

/-- **BMS '13 Faithful Basis Injectivity on `F[f]`:**
If `I : Fin r ↪ Fin m` is a maximal algebraically independent subfamily of `f` and an
`F`-algebra homomorphism `Φ` preserves the algebraic independence of `f ∘ I`, then `Φ` has
trivial kernel on the entire subalgebra `Algebra.adjoin F (Set.range f)`. -/
theorem adjoin_eq_zero_of_map_basis_algIndep {F : Type} [Field F] {m n k r : Nat}
    (f : Fin m → MvPolynomial (Fin n) F)
    (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (hΦ_ind : AlgebraicIndependent F (fun i => Φ (f (I i))))
    {P : MvPolynomial (Fin n) F} (hP_mem : P ∈ Algebra.adjoin F (Set.range f))
    (hΦP : Φ P = 0) : P = 0 := by
  classical
  by_contra hnz
  have hP_alg : IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) P := by
    refine Algebra.adjoin_induction ?_ (fun c => isAlgebraic_algebraMap
        (algebraMap F (Algebra.adjoin F (Set.range (f ∘ I))) c))
      (fun x y _ _ hx hy => hx.add hy) (fun x y _ _ hx hy => hx.mul hy) hP_mem
    rintro _ ⟨j, rfl⟩
    exact hI_alg j
  rcases hP_alg with ⟨Q, hQ0, hQeval⟩
  let evI : MvPolynomial (Fin r) F →ₐ[F] Algebra.adjoin F (Set.range (f ∘ I)) :=
    hI_ind.aevalEquiv.toAlgHom
  let Qpoly : Polynomial (MvPolynomial (Fin r) F) :=
    Q.map hI_ind.repr.toRingHom
  have hid : evI.toRingHom.comp hI_ind.repr.toRingHom = RingHom.id _ := by
    ext1 x; exact AlgEquiv.apply_symm_apply hI_ind.aevalEquiv x
  have hQpoly0 : Qpoly ≠ 0 := by
    intro h0
    apply hQ0
    have := congrArg (Polynomial.map evI.toRingHom) h0
    simp only [Qpoly, Polynomial.map_map, Polynomial.map_zero] at this
    rwa [hid, Polynomial.map_id] at this
  let aevalFI : MvPolynomial (Fin r) F →+* MvPolynomial (Fin n) F :=
    (MvPolynomial.aeval (f ∘ I) : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin n) F).toRingHom
  have hQpoly_eval : (Qpoly.map aevalFI).eval P = 0 := by
    have hmap : aevalFI =
        (Algebra.adjoin F (Set.range (f ∘ I))).val.toRingHom.comp evI.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aevalFI, evI]
      · intro i; simp [aevalFI, evI]
    rw [hmap, ← Polynomial.map_map]
    have hback : Qpoly.map evI.toRingHom = Q := by
      simp only [Qpoly, Polynomial.map_map, hid, Polynomial.map_id]
    rw [hback]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hQeval
    exact hQeval
  let pred : Nat → Prop := fun d =>
    ∃ R : Polynomial (MvPolynomial (Fin r) F),
      R ≠ 0 ∧ R.natDegree = d ∧ (R.map aevalFI).eval P = 0
  have hex_pred : ∃ d, pred d := ⟨Qpoly.natDegree, Qpoly, hQpoly0, rfl, hQpoly_eval⟩
  obtain ⟨R, hR0, hRdeg, hReval⟩ := Nat.find_spec hex_pred
  have hR_const_ne : R.coeff 0 ≠ 0 := by
    intro hc0
    rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨R₁, hRR₁⟩
    have hR₁_ne : R₁ ≠ 0 := fun h0 => hR0 (by rw [hRR₁, h0, mul_zero])
    have hR₁_deg : R₁.natDegree < Nat.find hex_pred := by
      rw [← hRdeg, hRR₁, Polynomial.natDegree_X_mul hR₁_ne]
      omega
    have hR₁_eval : (R₁.map aevalFI).eval P = 0 := by
      have hmul : P * (R₁.map aevalFI).eval P = 0 := by
        have := hReval
        rw [hRR₁, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
          Polynomial.eval_X] at this
        exact this
      exact (mul_eq_zero.mp hmul).resolve_left hnz
    exact Nat.find_min hex_pred hR₁_deg ⟨R₁, hR₁_ne, rfl, hR₁_eval⟩
  have hΦ_eq : Φ.toRingHom.comp aevalFI =
      (MvPolynomial.aeval (fun i => Φ (f (I i))) :
        MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin k) F).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [aevalFI]
    · intro i; simp [aevalFI]
  have happly := congrArg Φ hReval
  rw [map_zero] at happly
  have hcomm : Φ ((R.map aevalFI).eval P) =
      (R.map ((MvPolynomial.aeval (fun i => Φ (f (I i))) :
        MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin k) F).toRingHom)).eval (Φ P) := by
    change Φ.toRingHom ((R.map aevalFI).eval P) = _
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.hom_eval₂, hΦ_eq,
      Polynomial.eval₂_eq_eval_map]
    rfl
  rw [hcomm, hΦP, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at happly
  exact hR_const_ne (hΦ_ind.eq_zero_of_aeval_eq_zero _ happly)

/-- Preserving algebraic independence of a maximal basis `f ∘ I` suffices for `IsFaithfulMap f Φ`
across ALL algebraically independent subfamilies `f ∘ J`. -/
theorem isFaithfulMap_of_basis_algIndep {F : Type} [Field F] {m n k r : Nat}
    (f : Fin m → MvPolynomial (Fin n) F)
    (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (hΦ_ind : AlgebraicIndependent F (fun i => Φ (f (I i)))) :
    IsFaithfulMap f Φ := by
  intro s J hJ_ind
  rw [algebraicIndependent_iff]
  intro Q hQ
  have hmem : MvPolynomial.aeval (f ∘ J) Q ∈ Algebra.adjoin F (Set.range f) := by
    have hsub : Algebra.adjoin F (Set.range (f ∘ J)) ≤ Algebra.adjoin F (Set.range f) :=
      Algebra.adjoin_mono (Set.range_comp_subset_range J f)
    have hrange : MvPolynomial.aeval (f ∘ J) Q ∈ Algebra.adjoin F (Set.range (f ∘ J)) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Q, rfl⟩
    exact hsub hrange
  have hΦ0 : Φ (MvPolynomial.aeval (f ∘ J) Q) = 0 := by
    have hcomp : Φ.comp (MvPolynomial.aeval (f ∘ J) : _ →ₐ[F] MvPolynomial (Fin n) F) =
        MvPolynomial.aeval (fun i => Φ (f (J i))) := by
      ext1 i; simp
    rwa [← AlgHom.comp_apply, hcomp]
  exact hJ_ind.eq_zero_of_aeval_eq_zero Q
    (adjoin_eq_zero_of_map_basis_algIndep f Φ I hI_ind hI_alg hΦ_ind hmem hΦ0)

/-- **BMS '13 Lemma 2.3 (Faithful Maps Preserve Circuit Non-Zero Identities):**
If `f` admits a maximal algebraically independent subfamily `I : Fin r ↪ Fin m` and `Φ` is
faithful to `f`, then for ANY combiner polynomial `C : MvPolynomial (Fin m) F`,
`Φ (bind₁ f C) = 0 ↔ bind₁ f C = 0`. -/
theorem faithful_map_preserves_zero_iff {F : Type} [Field F] {m n k r : Nat}
    (f : Fin m → MvPolynomial (Fin n) F)
    (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F)
    (hfaith : IsFaithfulMap f Φ) (I : Fin r ↪ Fin m)
    (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (C : MvPolynomial (Fin m) F) :
    Φ (MvPolynomial.bind₁ f C) = 0 ↔ MvPolynomial.bind₁ f C = 0 := by
  constructor
  · intro hΦ
    have hmem : MvPolynomial.bind₁ f C ∈ Algebra.adjoin F (Set.range f) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨C, rfl⟩
    exact adjoin_eq_zero_of_map_basis_algIndep f Φ I hI_ind hI_alg (hfaith r I hI_ind) hmem hΦ
  · intro h0
    rw [h0, map_zero]

/-- BMS '13 shifted Vandermonde linear map `MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F`
mapping `X_j ↦ (∑ a : Fin r, α_a ^ j * Z_a) + y_j`. -/
noncomputable def bmsVandermondeShift {F : Type} [CommRing F] {n r : Nat}
    (y : Fin n → F) (α : Fin r → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F :=
  MvPolynomial.aeval fun j =>
    (∑ a : Fin r, MvPolynomial.C (α a ^ j.val) * MvPolynomial.X a) + MvPolynomial.C (y j)

/-- Total degree cannot increase under `bmsVandermondeShift y α` because each variable `X_j` is
mapped to an affine-linear form of degree at most `1`. -/
theorem totalDegree_bmsVandermondeShift_le {F : Type} [CommRing F] {n r : Nat}
    (y : Fin n → F) (α : Fin r → F) (P : MvPolynomial (Fin n) F) :
    (bmsVandermondeShift y α P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (MvPolynomial.le_totalDegree hμ)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hlin : (bmsVandermondeShift y α (MvPolynomial.X j)).totalDegree ≤ 1 := by
    rw [bmsVandermondeShift, MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _)

/-- Evaluating the `Z`-Jacobian of `bmsVandermondeShift y α (g i)` at `Z = 0` yields the matrix
product `jacobianEval g y * Vandermonde_n×r(α)`. -/
theorem bmsVandermondeShift_jacobian_eval_zero {F : Type} [CommRing F] {m n r : Nat}
    (g : Fin m → MvPolynomial (Fin n) F) (y : Fin n → F) (α : Fin r → F) :
    jacobianEval (fun i => bmsVandermondeShift y α (g i)) 0 =
      jacobianEval g y * Matrix.of (fun j : Fin n => fun a : Fin r => α a ^ j.val) := by
  ext i a
  have hcomp : ∀ P : MvPolynomial (Fin n) F,
      MvPolynomial.pderiv a (bmsVandermondeShift y α P) =
        ∑ j : Fin n, bmsVandermondeShift y α (MvPolynomial.pderiv j P) *
          MvPolynomial.C (α a ^ j.val) := by
    intro P
    have heq : bmsVandermondeShift y α =
        MvPolynomial.bind₁ fun j =>
          (∑ b : Fin r, MvPolynomial.C (α b ^ j.val) * MvPolynomial.X b) + MvPolynomial.C (y j) :=
      rfl
    rw [heq, pderiv_bind₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [map_add, MvPolynomial.pderiv_C, add_zero, map_sum, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      rw [ite_eq_right (fun h => hne h), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have heval0 : ∀ P : MvPolynomial (Fin n) F,
      MvPolynomial.eval (0 : Fin r → F) (bmsVandermondeShift y α P) = MvPolynomial.eval y P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [bmsVandermondeShift]
    | add p q hp hq =>
        rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
    | mul_X p j hp =>
        rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
        congr 1
        simp [bmsVandermondeShift]
  simp only [jacobianEval, Matrix.of_apply, Matrix.mul_apply, hcomp, map_sum, map_mul,
    MvPolynomial.eval_C, heval0]

/-- Symbolic Vandermonde determinant polynomial in `α : Fin r → F`: whenever
`M : Matrix (Fin r) (Fin n) F` has a nonzero `r × r` column minor `C`, this polynomial is nonzero
of total degree at most `r * (n - 1)`. -/
noncomputable def vandermondeMinorPoly {F : Type} [CommRing F] {n r : Nat}
    (M : Matrix (Fin r) (Fin n) F) : MvPolynomial (Fin r) F :=
  (Matrix.of (fun i : Fin r => fun a : Fin r =>
    ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X a ^ j.val)).det

/-- Evaluating `vandermondeMinorPoly M` at `α : Fin r → F` yields
`det (M * (j, a ↦ α_a ^ j))`. -/
theorem eval_vandermondeMinorPoly {F : Type} [CommRing F] {n r : Nat}
    (M : Matrix (Fin r) (Fin n) F) (α : Fin r → F) :
    MvPolynomial.eval α (vandermondeMinorPoly M) =
      (M * Matrix.of (fun j : Fin n => fun a : Fin r => α a ^ j.val)).det := by
  rw [vandermondeMinorPoly, RingHom.map_det]
  congr 1
  ext i a
  simp [Matrix.mul_apply]

/-- Nonvanishing and degree bound for `vandermondeMinorPoly`: if `C : Fin r ↪ Fin n` indexes an
invertible `r × r` submatrix `(M.submatrix id C).det ≠ 0`, then `vandermondeMinorPoly M ≠ 0` and
`(vandermondeMinorPoly M).totalDegree ≤ r * (n - 1)`. -/
theorem vandermondeMinorPoly_ne_zero_and_deg {F : Type} [CommRing F] [IsDomain F] {n r : Nat}
    (M : Matrix (Fin r) (Fin n) F) (C : Fin r ↪ Fin n)
    (hdet : (M.submatrix id C).det ≠ 0) :
    vandermondeMinorPoly M ≠ 0 ∧ (vandermondeMinorPoly M).totalDegree ≤ r * (n - 1) := by
  classical
  let A := Matrix.of (fun i : Fin r => fun a : Fin r =>
    ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X a ^ j.val)
  let μ₀ : Fin r →₀ Nat := ∑ a : Fin r, Finsupp.single a (C a).1
  have hμ₀_coord : ∀ a : Fin r, μ₀ a = (C a).1 := by
    intro a
    simp only [μ₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      rw [ite_eq_right (fun h => hne h)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hdeg_le : (vandermondeMinorPoly M).totalDegree ≤ r * (n - 1) := by
    rw [vandermondeMinorPoly, Matrix.det_apply']
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    have hsign_le : ∀ P : MvPolynomial (Fin r) F,
        (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r) F) * P).totalDegree ≤ P.totalDegree := by
      intro P
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine (hsign_le _).trans ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hcol : ∀ a : Fin r, (A (σ a) a).totalDegree ≤ n - 1 := by
      intro a
      dsimp only [A]
      rw [Matrix.of_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hx1 : (MvPolynomial.X a : MvPolynomial (Fin r) F).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ hx1).trans (by omega)
    exact (Finset.sum_le_sum fun a _ => hcol a).trans_eq (by simp)
  have hcoeff_eq : (vandermondeMinorPoly M).coeff μ₀ = (M.submatrix id C).det := by
    rw [vandermondeMinorPoly, Matrix.det_apply', Matrix.det_apply']
    rw [MvPolynomial.coeff_sum]
    have hprod_expand : ∀ σ : Equiv.Perm (Fin r),
        (∏ a : Fin r, A (σ a) a).coeff μ₀ = ∏ a : Fin r, M (σ a) (C a) := by
      intro σ
      have hA_eq : (∏ a : Fin r, A (σ a) a) =
          ∑ φ : Fin r → Fin n,
            MvPolynomial.monomial (∑ a : Fin r, Finsupp.single a (φ a).1)
              (∏ a : Fin r, M (σ a) (φ a)) := by
        calc ∏ a : Fin r, A (σ a) a
            = ∏ a : Fin r, ∑ j : Fin n, MvPolynomial.C (M (σ a) j) * MvPolynomial.X a ^ j.1 := rfl
          _ = ∑ φ : Fin r → Fin n, ∏ a : Fin r,
                (MvPolynomial.C (M (σ a) (φ a)) * MvPolynomial.X a ^ (φ a).1) := Fintype.prod_sum _
          _ = ∑ φ : Fin r → Fin n,
                MvPolynomial.monomial (∑ a : Fin r, Finsupp.single a (φ a).1)
                  (∏ a : Fin r, M (σ a) (φ a)) := by
              refine Finset.sum_congr rfl fun φ _ => ?_
              rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C]
              have hXprod : ∀ S : Finset (Fin r),
                  (∏ a ∈ S, (MvPolynomial.X a : MvPolynomial (Fin r) F) ^ (φ a).1) =
                  MvPolynomial.monomial (∑ a ∈ S, Finsupp.single a (φ a).1) (1 : F) := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp
                | insert a S ha ih =>
                    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
                      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
              rw [hXprod Finset.univ, MvPolynomial.C_mul_monomial, mul_one]
      rw [hA_eq, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (⇑C)]
      · simp only [MvPolynomial.coeff_monomial]
        rw [ite_eq_left rfl]
      · intro φ _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro hμ
        apply hne
        funext a
        apply Fin.ext
        have ha_pt := congrArg (fun f : Fin r →₀ Nat => f a) hμ
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hμ₀_coord a] at ha_pt
        simpa using ha_pt
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hσ := hprod_expand σ
    simp only [A, Matrix.of_apply] at hσ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp only [Units.val_one, Int.cast_one, one_mul, Matrix.submatrix_apply, id_eq]
      exact hσ
    · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, MvPolynomial.coeff_neg, Matrix.submatrix_apply, id_eq]
      exact congrArg Neg.neg hσ
  refine ⟨fun h0 => hdet ?_, hdeg_le⟩
  rw [← hcoeff_eq, h0, AddMonoidAlgebra.coeff_zero]
  rfl

/-- **Schwartz-Zippel Hitting-Point Extraction (via Mathlib):**
For any nonzero polynomial `P : MvPolynomial (Fin k) F` over an integral domain `F` with
`[DecidableEq F]`, any grid `S : Finset F` with `P.totalDegree < S.card` contains a point
`x : Fin k → F` (`∀ i, x i ∈ S`) with `MvPolynomial.eval x P ≠ 0`. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {F : Type} [CommRing F] [IsDomain F]
    [DecidableEq F] {k : Nat} (P : MvPolynomial (Fin k) F) (hP : P ≠ 0) (S : Finset F)
    (hdeg : P.totalDegree < S.card) :
    ∃ x : Fin k → F, (∀ i : Fin k, x i ∈ S) ∧ MvPolynomial.eval x P ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hS_pos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP S
  have hall : Finset.filter (fun f => MvPolynomial.eval f P = 0)
      (Fintype.piFinset fun _ : Fin k => S) =
      Fintype.piFinset fun _ : Fin k => S := by
    rw [Finset.filter_eq_self]
    intro x hx
    exact hnone x (fun i => (Fintype.mem_piFinset.mp hx) i)
  rw [hall, Fintype.card_piFinset] at hsz
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsz
  have hpow_pos : (0 : NNRat) < (S.card : NNRat) ^ k := by positivity
  push_cast at hsz
  rw [div_self hpow_pos.ne'] at hsz
  have hlt : (P.totalDegree : NNRat) / (S.card : NNRat) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hdeg
  exact not_lt.mpr hsz hlt

/-- Any `(y, α)` whose pointwise Vandermonde-shifted Jacobian `jacobianEval g y * V(α)` has
nonzero determinant produces a **faithful linear map** `bmsVandermondeShift y α` for `f`. -/
theorem faithful_of_vandermondeShift_det_ne_zero {F : Type} [Field F] [PerfectField F]
    {m n r : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (y : Fin n → F) (α : Fin r → F)
    (hdet : (jacobianEval (f ∘ I) y *
      Matrix.of (fun j : Fin n => fun a : Fin r => α a ^ j.val)).det ≠ 0) :
    IsFaithfulMap f (bmsVandermondeShift y α) := by
  have hΦg_eval_det :
      (jacobianEval (fun i => bmsVandermondeShift y α ((f ∘ I) i)) 0).det ≠ 0 := by
    rwa [bmsVandermondeShift_jacobian_eval_zero]
  have hΦg_det : (jacobianMatrix (fun i => bmsVandermondeShift y α ((f ∘ I) i))).det ≠ 0 := by
    intro h0
    apply hΦg_eval_det
    rw [jacobianEval_eq_mapMatrix]
    rw [show ((jacobianMatrix fun i => bmsVandermondeShift y α ((f ∘ I) i)).map
        (MvPolynomial.eval 0)) =
        (MvPolynomial.eval 0).mapMatrix
          (jacobianMatrix fun i => bmsVandermondeShift y α ((f ∘ I) i)) from rfl]
    rw [← RingHom.map_det, h0, map_zero]
  have hΦg_rk : jacobianRank (fun i => bmsVandermondeShift y α ((f ∘ I) i)) = r := by
    apply le_antisymm (Matrix.rank_le_height _)
    exact jacobianRank_ge_of_det_ne_zero _ id id hΦg_det
  have hΦg_ind : AlgebraicIndependent F (fun i => bmsVandermondeShift y α (f (I i))) :=
    jacobianRank_eq_implies_algIndep _ hΦg_rk
  exact isFaithfulMap_of_basis_algIndep f (bmsVandermondeShift y α) I hI_ind hI_alg hΦg_ind

/-- **BMS '13 Faithful Linear Map Construction (Enforcing `char = 0 ∨ char > δ ^ r`):**
Suppose `F` is a perfect or char-0 field satisfying **`ringChar F = 0 ∨ ringChar F > δ ^ r`**, and
every `f_i` (`i : Fin m`) has total degree `≤ δ`. For any maximal algebraically independent
subfamily `I : Fin r ↪ Fin m` of `f` and any grid `S` with `max (r * δ) (r * (n - 1)) < S.card`,
there exist `(y, α) ∈ S^n × S^r` making `bmsVandermondeShift y α` **faithful to `f`**. -/
theorem bms_exists_faithful_map_of_char {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r δ : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin m, (f i).totalDegree ≤ δ)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (S : Finset F) (hS_deg : max (r * δ) (r * (n - 1)) < S.card) :
    ∃ (y : Fin n → F) (α : Fin r → F),
      (∀ j, y j ∈ S) ∧ (∀ a, α a ∈ S) ∧
      IsFaithfulMap f (bmsVandermondeShift y α) := by
  let g : Fin r → MvPolynomial (Fin n) F := f ∘ I
  obtain ⟨C, hJT_det, _⟩ :=
    bms_jacobian_rank_eq_of_algIndep g hI_ind (fun i => hdeg (I i)) hchar
  let minorPoly : MvPolynomial (Fin n) F := ((jacobianMatrix g).submatrix id C).det
  have hminor_deg : minorPoly.totalDegree ≤ r * δ := by
    dsimp only [minorPoly]
    rw [Matrix.det_apply']
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    have hsign_le : ∀ P : MvPolynomial (Fin n) F,
        (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F) * P).totalDegree ≤ P.totalDegree := by
      intro P
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine (hsign_le _).trans ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hfac : ∀ a : Fin r, (MvPolynomial.pderiv (C a) (g (σ a))).totalDegree ≤ δ := by
      intro a
      have hp : (MvPolynomial.pderiv (C a) (g (σ a))).totalDegree ≤ (g (σ a)).totalDegree := by
        classical
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun ν hν => ?_
        have hne := MvPolynomial.mem_support_iff.mp hν
        rw [MvPolynomial.coeff_pderiv] at hne
        have hmem : ν + Finsupp.single (C a) 1 ∈ (g (σ a)).support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; rw [h0, zero_mul] at hne; exact hne rfl
        have hle' := MvPolynomial.le_totalDegree hmem
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index] at hle'
        · omega
        · rfl
      exact hp.trans (hdeg (I (σ a)))
    exact (Finset.sum_le_sum fun a _ => hfac a).trans_eq (by simp)
  have hminor_lt : minorPoly.totalDegree < S.card :=
    lt_of_le_of_lt hminor_deg (lt_of_le_of_lt (le_max_left _ _) hS_deg)
  obtain ⟨y, hyS, hy_ne⟩ :=
    exists_eval_ne_zero_of_totalDegree_lt_card minorPoly hJT_det S hminor_lt
  let My : Matrix (Fin r) (Fin n) F := jacobianEval g y
  have hMy_det : (My.submatrix id C).det ≠ 0 := by
    have hmap : My.submatrix id C =
        (MvPolynomial.eval y).mapMatrix ((jacobianMatrix g).submatrix id C) := by
      ext a b; simp [My, jacobianEval, jacobianMatrix]
    rw [hmap, ← RingHom.map_det]
    exact hy_ne
  obtain ⟨hv_ne, hv_deg⟩ := vandermondeMinorPoly_ne_zero_and_deg My C hMy_det
  have hv_lt : (vandermondeMinorPoly My).totalDegree < S.card :=
    lt_of_le_of_lt hv_deg (lt_of_le_of_lt (le_max_right _ _) hS_deg)
  obtain ⟨α, hαS, hα_ne⟩ :=
    exists_eval_ne_zero_of_totalDegree_lt_card (vandermondeMinorPoly My) hv_ne S hv_lt
  refine ⟨y, α, hyS, hαS, ?_⟩
  refine faithful_of_vandermondeShift_det_ne_zero f I hI_ind hI_alg y α ?_
  rw [← eval_vandermondeMinorPoly]
  exact hα_ne

/-- Explicit BMS '13 Vandermonde+shift evaluation map on `Fin n`:
`x_j(y, α, z) = (∑ a : Fin r, α_a ^ j * z_a) + y_j`. -/
def bmsShiftPoint {F : Type} [CommRing F] {n r : Nat}
    (y : Fin n → F) (α z : Fin r → F) : Fin n → F :=
  fun j => (∑ a : Fin r, α a ^ j.val * z a) + y j

/-- Evaluating `bmsVandermondeShift y α P` at `z` equals evaluating `P` at `bmsShiftPoint y α z`. -/
theorem eval_bmsVandermondeShift {F : Type} [CommRing F] {n r : Nat}
    (y : Fin n → F) (α z : Fin r → F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval z (bmsVandermondeShift y α P) =
      MvPolynomial.eval (bmsShiftPoint y α z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [bmsVandermondeShift]
  | add p q hp hq =>
      rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
      congr 1
      simp [bmsVandermondeShift, bmsShiftPoint]

/-- **BMS '13 Black-Box PIT Hitting Set Reduction (Enforcing `char = 0 ∨ char > δ ^ r`):**
Suppose `F` is a perfect or char-0 field with **`ringChar F = 0 ∨ ringChar F > δ ^ r`**,
`f : Fin m → MvPolynomial (Fin n) F` has total degree `≤ δ` and maximal algebraically
independent subset `I : Fin r ↪ Fin m`, and `H_y` is any hitting set for the Jacobian minor
`det (J(f ∘ I)_{id, C})` (for example `H_y = {0}` when `δ = 1` as in ASSS '16, or a low-arity
/ sparse hitting set of size `poly(n)`).
Then for ANY combiner `C : MvPolynomial (Fin m) F` with `totalDegree (bind₁ f C) ≤ D`, the
shifted Vandermonde evaluation grid over `(y ∈ H_y, α ∈ S_α^r, z ∈ S_z^r)` (with
`|S_α| > r * (n - 1)` and `|S_z| > D`) hits `bind₁ f C` whenever `bind₁ f C ≠ 0`, with
total hitting-set cardinality at most `H_y.card * S_α.card ^ r * S_z.card ^ r`. -/
theorem bms13_blackbox_pit_hitting_set {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r δ D : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (_hdeg : ∀ i : Fin m, (f i).totalDegree ≤ δ)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (_hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (H_y : Finset (Fin n → F))
    (hH_y : ∃ y ∈ H_y, ∃ C : Fin r ↪ Fin n,
      ((jacobianEval (f ∘ I) y).submatrix id C).det ≠ 0)
    (S_α S_z : Finset F) (hSα : r * (n - 1) < S_α.card) (hSz : D < S_z.card) :
    let H : Finset (Fin n → F) :=
      H_y.biUnion fun y =>
        (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
          (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
    H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
    ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
      (MvPolynomial.bind₁ f C = 0 ↔ ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0) := by
  intro H
  have hcard : H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r := by
    calc H.card
        ≤ ∑ y ∈ H_y, ((Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
            (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ H_y, (S_α.card ^ r * S_z.card ^ r) := by
            refine Finset.sum_le_sum fun y _ => ?_
            refine Finset.card_biUnion_le.trans ?_
            refine (Finset.sum_le_sum fun α _ => Finset.card_image_le).trans_eq ?_
            simp [Fintype.card_piFinset]
      _ = H_y.card * (S_α.card ^ r * S_z.card ^ r) := by simp
      _ = H_y.card * S_α.card ^ r * S_z.card ^ r := by ring
  refine ⟨hcard, fun C hC_deg => ?_⟩
  constructor
  · intro h0 x _
    rw [h0, map_zero]
  · intro hall
    rcases hH_y with ⟨y, hy_mem, Col, hy_det⟩
    let My : Matrix (Fin r) (Fin n) F := jacobianEval (f ∘ I) y
    obtain ⟨hv_ne, hv_deg⟩ := vandermondeMinorPoly_ne_zero_and_deg My Col hy_det
    obtain ⟨α, hαS, hα_ne⟩ :=
      exists_eval_ne_zero_of_totalDegree_lt_card (vandermondeMinorPoly My) hv_ne S_α
        (lt_of_le_of_lt hv_deg hSα)
    have hfaith : IsFaithfulMap f (bmsVandermondeShift y α) := by
      refine faithful_of_vandermondeShift_det_ne_zero f I hI_ind hI_alg y α ?_
      rw [← eval_vandermondeMinorPoly]
      exact hα_ne
    have hΦ_deg : (bmsVandermondeShift y α (MvPolynomial.bind₁ f C)).totalDegree ≤ D :=
      (totalDegree_bmsVandermondeShift_le y α _).trans hC_deg
    have hΦ0 : bmsVandermondeShift y α (MvPolynomial.bind₁ f C) = 0 := by
      by_contra hnz
      obtain ⟨z, hzS, hz_ne⟩ := exists_eval_ne_zero_of_totalDegree_lt_card
        (bmsVandermondeShift y α (MvPolynomial.bind₁ f C)) hnz S_z
        (lt_of_le_of_lt hΦ_deg hSz)
      have hxH : bmsShiftPoint y α z ∈ H := by
        refine Finset.mem_biUnion.mpr ⟨y, hy_mem, Finset.mem_biUnion.mpr ⟨α, ?_,
          Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩⟩
        · exact Fintype.mem_piFinset.mpr hαS
        · exact Fintype.mem_piFinset.mpr hzS
      have hzero := hall (bmsShiftPoint y α z) hxH
      rw [← eval_bmsVandermondeShift y α z] at hzero
      exact hz_ne hzero
    exact (faithful_map_preserves_zero_iff f (bmsVandermondeShift y α) hfaith I hI_ind hI_alg
      C).mp hΦ0

/-- **ASSS '16 Special Case (`δ = 1` Linear Forms, `y = 0` Shift in Arbitrary Perfect Fields):**
When every generator `f_i` is affine-linear (`(f_i).totalDegree ≤ 1`), the Jacobian entries are
constants, so `y = 0` ALWAYS hits any nonzero Jacobian minor (`H_y = {0}` has size `1`), AND
the BMS characteristic threshold `ringChar F = 0 ∨ ringChar F > 1 ^ r = 1` holds for **EVERY**
field `F` (`ringChar F ≠ 1`). Thus ASSS '16 yields a deterministic `(|S_α| * |S_z|) ^ r`
hitting set with zero characteristic lower bound! -/
theorem asss16_linear_form_y0_faithful_pit {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r D : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (hlin : ∀ i : Fin m, (f i).totalDegree ≤ 1)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (S_α S_z : Finset F) (hSα : r * (n - 1) < S_α.card) (hSz : D < S_z.card) :
    let H : Finset (Fin n → F) :=
      (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
        (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint 0 α z
    H.card ≤ S_α.card ^ r * S_z.card ^ r ∧
    ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
      (MvPolynomial.bind₁ f C = 0 ↔ ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0) := by
  have hchar : ringChar F = 0 ∨ ringChar F > 1 ^ r := by
    rw [one_pow]
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hprime | hzero
    · exact Or.inr hprime.one_lt
    · exact Or.inl hzero
  obtain ⟨Col, hdetP, _⟩ :=
    bms_jacobian_rank_eq_of_algIndep (f ∘ I) hI_ind (fun i => hlin (I i)) hchar
  have hconst_det : ((jacobianEval (f ∘ I) 0).submatrix id Col).det ≠ 0 := by
    have hconst_entry : ∀ i : Fin r, ∀ j : Fin n,
        MvPolynomial.pderiv j ((f ∘ I) i) =
          MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv j ((f ∘ I) i))) := by
      intro i j
      classical
      have hp_deg : (MvPolynomial.pderiv j ((f ∘ I) i)).totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun ν hν => ?_)
        have hne := MvPolynomial.mem_support_iff.mp hν
        rw [MvPolynomial.coeff_pderiv] at hne
        have hmem : ν + Finsupp.single j 1 ∈ ((f ∘ I) i).support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; rw [h0, zero_mul] at hne; exact hne rfl
        have hle' := le_trans (MvPolynomial.le_totalDegree hmem) (hlin (I i))
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index] at hle'
        · omega
        · rfl
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp_deg
      conv_lhs => rw [hp_deg]
      conv_rhs => rw [hp_deg]; simp
      rfl
    have hmat : ((jacobianMatrix (f ∘ I)).submatrix id Col) =
        MvPolynomial.C.mapMatrix ((jacobianEval (f ∘ I) 0).submatrix id Col) := by
      apply Matrix.ext
      intro a b
      exact hconst_entry a (Col b)
    rw [hmat, ← RingHom.map_det] at hdetP
    exact fun h0 => hdetP (by rw [h0, map_zero])
  have hmain := bms13_blackbox_pit_hitting_set f hlin I hI_ind hI_alg hchar {0}
    ⟨0, Finset.mem_singleton_self 0, Col, hconst_det⟩ S_α S_z hSα hSz
  simpa using hmain

/-- **DMPY '12 Bounded-Occur / Constant-Trdeg Black-Box PIT Contrast:**
Whenever an algebraic circuit factors through a bounded-degree family `f : Fin m → MvPolynomial`
(`(f_i).totalDegree ≤ δ`) of transcendence degree `r` under `ringChar F = 0 ∨ ringChar F > δ ^ r`,
knowing an explicit `H_y` for a Jacobian minor collapses black-box PIT to `|H_y| * |S_α|^r * |S_z|^r`
queries, contrasting sharply with general `InVP` / `InVNP` families where no subexponential-size
universal hitting set is known unconditionally (via `PNP.KabanetsImpagliazzoPITLowerBound`). -/
theorem dmpy12_bounded_occur_pit_regime {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r δ D B : Nat} (f : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin m, (f i).totalDegree ≤ δ)
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (H_y : Finset (Fin n → F))
    (hH_y : ∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
      ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0)
    (S_α S_z : Finset F) (hSα : r * (n - 1) < S_α.card) (hSz : D < S_z.card)
    (hBound : H_y.card * S_α.card ^ r * S_z.card ^ r ≤ B) :
    ∃ H : Finset (Fin n → F), H.card ≤ B ∧
      ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
        (MvPolynomial.bind₁ f C = 0 ↔ ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0) := by
  have h := bms13_blackbox_pit_hitting_set f hdeg I hI_ind hI_alg hchar H_y hH_y S_α S_z hSα hSz
  exact ⟨_, le_trans h.1 hBound, h.2⟩

/-! ## Section 5: Sharp Characteristic Failure Counterexample (`GF(3)` Trap) & `decide` Witnesses -/

section CharTraps

/- Prime instance for `3` so `ZMod 3` carries a canonical `Field` structure. -/
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/- Prime instance for `7` so `ZMod 7` carries a canonical `Field` structure. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **`GF(3)` Cubic Counterexample (`bms_gf3_cubic_jacobian_rank_zero_trap`):**
Consider `f = (X₀³, X₁³)` over `GF(3) = ZMod 3` (`δ = 3`, `r = 2`, `ringChar (ZMod 3) = 3 ≤ 3 ^ 2`):
1. `f` IS algebraically independent over `ZMod 3` (trdeg `= 2`),
2. EVERY entry of `jacobianMatrix f` is identically `0` because `3 = 0` in `ZMod 3`,
3. Consequently `jacobianRank f = 0 < 2`, and `bmsVandermondeShift y α` has vanishing
   `Z`-Jacobian at `0` for EVERY `(y, α)`.
This strictly proves the necessity of a finite-characteristic condition such as
`char = 0 ∨ char > δ ^ r` in BMS '13 / ASSS '16. -/
theorem bms_gf3_cubic_jacobian_rank_zero_trap :
    let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := fun i => MvPolynomial.X i ^ 3
    AlgebraicIndependent (ZMod 3) f ∧
    jacobianMatrix f = 0 ∧
    jacobianRank f = 0 ∧
    ringChar (ZMod 3) ≤ 3 ^ 2 ∧
    ∀ (y : Fin 2 → ZMod 3) (α : Fin 2 → ZMod 3),
      jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0 := by
  intro f
  have hind : AlgebraicIndependent (ZMod 3) f := by
    have heq : (MvPolynomial.aeval f :
        MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] MvPolynomial (Fin 2) (ZMod 3)) =
        MvPolynomial.expand 3 := by
      ext1 i
      simp [f, MvPolynomial.expand_X]
    rw [AlgebraicIndependent, heq]
    exact MvPolynomial.expand_injective (by decide : 0 < 3)
  have hJ0 : jacobianMatrix f = 0 := by
    ext i j
    simp only [jacobianMatrix, Matrix.of_apply, Matrix.zero_apply, f, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_apply]
    have h3 : ((3 : Nat) : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ZMod 3)) 3]
      have hz3 : ((3 : Nat) : ZMod 3) = 0 := by decide
      rw [hz3, map_zero]
    rw [h3]
    simp
  have hrk0 : jacobianRank f = 0 := by
    have hK0 : jacobianMatrixK f = 0 := by
      ext i j
      simp [jacobianMatrixK, hJ0]
    rw [jacobianRank, hK0, Matrix.rank_zero]
  have hchar_le : ringChar (ZMod 3) ≤ 3 ^ 2 := by
    rw [ZMod.ringChar_zmod_n 3]
    decide
  have hV0 : ∀ (y α : Fin 2 → ZMod 3),
      jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0 := by
    intro y α
    rw [bmsVandermondeShift_jacobian_eval_zero, jacobianEval_eq_mapMatrix]
    ext i j
    simp [hJ0]
  exact ⟨hind, hJ0, hrk0, hchar_le, hV0⟩

/-- Contrast over `GF(7)`: the SAME pair `(X₀³, X₁³)` over `ZMod 7` (`7 ∤ 3`) has nonzero
Jacobian determinant `9 * X₀² * X₁² ≠ 0` and full `jacobianRank = 2`. -/
theorem bms_gf7_cubic_jacobian_rank_two :
    let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := fun i => MvPolynomial.X i ^ 3
    ((jacobianMatrix f).det ≠ 0) ∧ jacobianRank f = 2 := by
  intro f
  have hJ : jacobianMatrix f =
      Matrix.of ![![3 * MvPolynomial.X 0 ^ 2, 0], ![0, 3 * MvPolynomial.X 1 ^ 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobianMatrix, f, MvPolynomial.pderiv_X, Pi.single_apply]
  have hdet : (jacobianMatrix f).det ≠ 0 := by
    have hdet_eq : (jacobianMatrix f).det =
        9 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 ^ 2 := by
      rw [hJ, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    intro h0
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 7))) h0
    rw [hdet_eq, map_zero, map_mul, map_mul, map_pow, map_pow, map_ofNat,
      MvPolynomial.eval_X, MvPolynomial.eval_X] at hc
    exact absurd hc (by decide)
  have hrk : jacobianRank f = 2 :=
    le_antisymm (Matrix.rank_le_height _) (jacobianRank_ge_of_det_ne_zero f id id hdet)
  exact ⟨hdet, hrk⟩

end CharTraps

/-- Choice-free computable checker: evaluates the diagonal Jacobian coefficients `3 * X_i^2`
of `(X₀³, X₁³)` modulo `p` (`Fin p`) for `2 × 2` monomial powers `(d₀, d₁) = (3, 3)`. -/
def cubicPairJacobianCoeff (p : Nat) [NeZero p] : Fin p × Fin p :=
  ((3 : Fin p), (3 : Fin p))

/-- Computable `2 × 2` Vandermonde Jacobian product check at `(y = 0, α = ![1, 2])` for linear
forms `(X₀ + X₁, X₀ + 2 * X₂)` over `ZMod 5`. -/
def linearVandermondeDetGF5 : ZMod 5 :=
  let m0 : Fin 3 → ZMod 5 := ![1, 1, 0]
  let m1 : Fin 3 → ZMod 5 := ![1, 0, 2]
  let p00 := m0 0 * 1 + m0 1 * 1 + m0 2 * 1
  let p01 := m0 0 * 1 + m0 1 * 2 + m0 2 * (2 ^ 2)
  let p10 := m1 0 * 1 + m1 1 * 1 + m1 2 * 1
  let p11 := m1 0 * 1 + m1 1 * 2 + m1 2 * (2 ^ 2)
  p00 * p11 - p01 * p10

/-- **Choice-Free `decide` Witness #1 (`GF(3)` Cubic Zero-Jacobian Trap):**
Decidably verifies that both derivative leading coefficients of `(X₀³, X₁³)` vanish mod `3`
(`cubicPairJacobianCoeff 3 = (0, 0)`) while `3 ≤ 3 ^ 2`. -/
theorem bms_gf3_cubic_zero_jacobian_decide :
    cubicPairJacobianCoeff 3 = (0, 0) ∧ 3 ≤ 3 ^ 2 := by
  decide

/-- **Choice-Free `decide` Witness #2 (`GF(7)` Cubic Non-Vanishing Contrast):**
Decidably verifies that `(X₀³, X₁³)` over `ZMod 7` has nonzero derivative leading coefficients
`(3, 3)` and nonzero determinant coefficient `3 * 3 = 2 ≠ 0` in `ZMod 7`. -/
theorem bms_gf7_cubic_nonzero_jacobian_decide :
    cubicPairJacobianCoeff 7 = (3, 3) ∧ ((3 : ZMod 7) * 3 ≠ 0) := by
  decide

/-- **Choice-Free `decide` Witness #3 (ASSS '16 `y = 0` Linear Faithful Vandermonde Map):**
Decidably verifies that for `(X₀ + X₁, X₀ + 2 * X₂)` over `ZMod 5`, evaluating `M * V(![1, 2])`
at `y = 0` produces nonzero determinant `≠ 0`. -/
theorem bms_asss16_linear_vandermonde_y0_witness_decide :
    linearVandermondeDetGF5 ≠ 0 := by
  decide

end PNP.BMS13JacobianFaithfulMapCore
