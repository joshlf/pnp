/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BorderSubstitutionAndSymmetryNormalForm
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore
import PNP.LandsbergOttavianiMatMulBorderLB

/-!
# Landsberg (2014) Substitution-Method & Commutator-Koszul Sparsification Core

This module builds the algebraic core behind **J. M. Landsberg's** exact bilinear tensor-rank
lower bound `R(M_{⟨n,n,n⟩}) ≥ (3 - 1/(p+1)) n² - (1 + 2p · C(2p, p-1)) n = 3n² - o(n²)` for
matrix multiplication over infinite fields (in particular `ℂ`):

- **J. M. Landsberg**, *"New lower bounds for the rank of matrix multiplication"*,
  *SIAM Journal on Computing* **43**(1):144–149 (2014), `doi:10.1137/120880276`.

## Relation to Existing Modules & Prior Formalizations

- Strictly builds on (without duplicating) `PNP.HK71BilinearTensorRankCore` (`Tensor3`,
  `bilinearRank`, `matMulTensor`), `PNP.KoszulFlatteningTensorCore` (`ExtIdx`, `wedgeCoeff`,
  `koszulFlattening`, `koszulFlattening_bilinearRank_lb`), `PNP.LandsbergOttavianiMatMulBorderLB`
  (`projOfMatTuple`, `matTupleKoszulBlock`, `rank_koszulFlattening_compress_matMul_eq`,
  `hankelMatTuple`, `rank_hankel_koszulBlock_eq`), and
  `PNP.BorderSubstitutionAndSymmetryNormalForm` (`matMulTensor_isConciseMode1`).
- Credits prior external Lean formalizations of Bläser's `5/2 n² - 3n` lower bound and the
  `2n² - n` row-elimination / `rank ⟨2, 2, 2⟩ ≥ 6` bounds (`thomasahle/matrix-multiplication`,
  `cslib-frontier`, `formal-papers`). This development pushes strictly beyond `5/2 n² - 3n` and
  the `< 2n²` border-rank Koszul ceiling by combining exact mode-1 substitution with sequential
  `2p`-step sparsification of the commutator-Koszul operator `Ψ_p`.

## Main Results

1. **Sparse Invertible Affine-Linear Matrix Combinations (`Section 1`):**
   - `mvPoly_exists_eval_ne_zero_of_ne_zero`: over any `[Field K] [Infinite K]`, every nonzero
     multivariate polynomial `F : MvPolynomial σ K` on a finite variable type `σ` evaluates to a
     nonzero scalar at some point `x : σ → K`.
   - `detAffinePoly_totalDegree_le`: the determinant polynomial of `C + ∑ k, X k • M k` on
     `Fin N × Fin N` has total degree at most `N`.
   - `exists_sparse_invertible_affine` and `exists_sparse_rank_ge_affine`: if an affine-linear
     matrix family `C + ∑ k, c k • M k` attains rank at least `t` for some coefficient vector `c`,
     then there exists a support `S` of cardinality `|S| ≤ t` and coefficients supported on `S`
     still attaining rank at least `t`.
   - `exists_sparse_invertible_in_basis`: any spanning tuple of `n × n` matrices contains a
     subset of size at most `n` spanning an invertible `n × n` matrix.
2. **Exact Mode-1 Basis-Support Substitution Drop (`Section 2`):**
   - `hasBilinearDecomp_compressMode1_drop`: annihilating `d` left factors of a rank-`r`
     decomposition under `compressMode1 P` yields a decomposition of rank `r - d`.
   - `matMul_exists_dualBasis_of_decomp`: extracts from any rank-`r` decomposition of
     `matMulTensor K n n w` (`1 ≤ w`) an `n²`-element basis of left factors and its dual basis
     `X : Fin (n * n) → Matrix (Fin n) (Fin n) K`.
   - `matMul_subst_plus_koszul_lb`: any `m`-tuple `Y` lying in the span of `{X i | i ∈ S}` drops
     at least `n² - |S|` rank-1 terms under mode-1 compression, giving
     `w * (matTupleKoszulBlock p Y).rank + (n * n - S.card) * Nat.choose (m - 1) p ≤
       r * Nat.choose (m - 1) p`.
3. **Schur Complement Identity & Commutator-Koszul Operator `Ψ_p` (`Section 3`):**
   - `commKoszulOp k Y := matTupleKoszulBlock (k + 1) Y * matTupleKoszulBlock k Y`: represents
     the commutator operator `∑_{a < b} [Y_a, Y_b] ⊗ (L_{e_a} L_{e_b})`.
   - `rank_koszulBlock_cons_one`: exact block-elimination Schur complement identity
     `(matTupleKoszulBlock (k + 1) (Fin.cons 1 Y)).rank =
       n * Nat.choose m (k + 1) + (commKoszulOp k Y).rank`.
   - `commKoszulOp_update_affine`: because `L_{e_r} ∘ L_{e_r} = 0`, `commKoszulOp k Y` is
     **affine linear** in each individual matrix slot `Y r₀` when the other slots are fixed.
   - `rank_koszulBlock_leftMul_unit`, `rank_koszulBlock_reindex`, `rank_commKoszulOp_directSum`:
     invariance under left `GL_n`-multiplication, tuple permutation, and block-diagonal direct sum.
4. **Sequential `m`-Step Commutator-Koszul Sparsification (`Section 4`):**
   - `exists_sparse_koszulTuple_of_commKoszul_rank`: given any spanning family `X` of `n × n`
     matrices over `[Field K] [Infinite K]` and any `m`-tuple `Z` with
     `t ≤ (commKoszulOp k Z).rank`, constructs a support `S` with `S.card ≤ n + m * t` and an
     `(m + 1)`-tuple `A` in `span {X i | i ∈ S}` whose order-`(k + 1)` Koszul block has rank at
     least `n * Nat.choose m (k + 1) + t`.
-/

set_option autoImplicit false

namespace PNP.LandsbergExactMatMulRankCore

open scoped BigOperators
open Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.LandsbergOttavianiMatMulBorderLB
open PNP.BorderSubstitutionAndSymmetryNormalForm

/-! ## Section 1: Sparse Invertible Affine-Linear Matrix Combinations -/

/-- Over any infinite field `K`, a nonzero multivariate polynomial in finitely many variables
does not vanish identically on `σ → K`. -/
theorem mvPoly_exists_eval_ne_zero_of_ne_zero {K : Type*} {σ : Type*}
    [Field K] [Infinite K] [Fintype σ]
    {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x F ≠ 0 := by
  classical
  have hgen : ∀ (d : Nat) (τ : Type _) [Fintype τ], Fintype.card τ = d →
      ∀ (P : MvPolynomial τ K), P ≠ 0 → ∃ x : τ → K, MvPolynomial.eval x P ≠ 0 := by
    intro d
    induction d with
    | zero =>
        intro τ _ hcard P hP
        have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hcard
        refine ⟨isEmptyElim, ?_⟩
        intro hzero
        apply hP
        have hEq : P = MvPolynomial.C (MvPolynomial.eval isEmptyElim P) := by
          rw [MvPolynomial.eq_C_of_isEmpty P]
          simp
        rw [hEq, hzero, map_zero]
    | succ d ih =>
        intro τ _ hcard P hP
        have hne : Nonempty τ := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨t₀⟩ := hne
        let τ' := {t : τ // t ≠ t₀}
        have hcard' : Fintype.card τ' = d := by
          have hcomp : Fintype.card {t : τ // t ≠ t₀} =
              Fintype.card τ - Fintype.card {t : τ // t = t₀} :=
            Fintype.card_subtype_compl (fun t : τ => t = t₀)
          have h1 : Fintype.card {t : τ // t = t₀} = 1 := Fintype.card_subtype_eq t₀
          dsimp only [τ']
          omega
        let e : τ ≃ Option τ' :=
          { toFun := fun t => if h : t = t₀ then none else some ⟨t, h⟩
            invFun := fun o => o.elim t₀ Subtype.val
            left_inv := fun t => by by_cases h : t = t₀ <;> simp [h]
            right_inv := fun o => by
              cases o with
              | none => simp
              | some s => simp [s.2] }
        let Q : Polynomial (MvPolynomial τ' K) :=
          (MvPolynomial.optionEquivLeft K τ') (MvPolynomial.rename e P)
        have hQne : Q ≠ 0 := by
          intro hQ0
          apply hP
          have hren : MvPolynomial.rename e P = 0 :=
            (MvPolynomial.optionEquivLeft K τ').injective (by simpa [Q] using hQ0)
          exact (MvPolynomial.rename_injective e e.injective) (by simpa using hren)
        have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
        obtain ⟨x', hx'⟩ := ih τ' hcard' Q.leadingCoeff hlead
        let q : Polynomial K := Q.map (MvPolynomial.eval x')
        have hqne : q ≠ 0 := by
          intro hq0
          have hcoeff := congrArg (fun p : Polynomial K => p.coeff Q.natDegree) hq0
          simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero,
            Polynomial.coeff_natDegree] at hcoeff
          exact hx' hcoeff
        obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset q.roots.toFinset
        have heval_ne : q.eval c₀ ≠ 0 := by
          intro hev
          apply hc₀
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne]
          exact hev
        let x : τ → K := fun t => (e t).elim c₀ x'
        refine ⟨x, ?_⟩
        have hbridge : MvPolynomial.eval x P = q.eval c₀ := by
          have hx_comp : x = (fun o : Option τ' => o.elim c₀ x') ∘ e := rfl
          rw [hx_comp, ← MvPolynomial.eval_rename]
          let lhsHom : MvPolynomial (Option τ') K →+* K :=
            MvPolynomial.eval (fun o : Option τ' => o.elim c₀ x')
          let rhsHom : MvPolynomial (Option τ') K →+* K :=
            (Polynomial.evalRingHom c₀).comp
              ((Polynomial.mapRingHom (MvPolynomial.eval x')).comp
                (MvPolynomial.optionEquivLeft K τ').toRingHom)
          have hhom : lhsHom = rhsHom := by
            apply MvPolynomial.ringHom_ext
            · intro a
              simp [lhsHom, rhsHom]
            · intro o
              cases o with
              | none => simp [lhsHom, rhsHom]
              | some s => simp [lhsHom, rhsHom]
          exact RingHom.congr_fun hhom (MvPolynomial.rename e P)
        rw [hbridge]
        exact heval_ne
  exact hgen (Fintype.card σ) σ rfl F hF

/-- The affine-linear matrix `C + ∑ k, X k • M k` over `MvPolynomial (Fin m) K`. -/
noncomputable def affinePolyMatrix {K : Type*} [CommRing K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Fin m) K) :=
  Matrix.of fun i j =>
    MvPolynomial.C (C i j) + ∑ k : Fin m, MvPolynomial.C (M k i j) * MvPolynomial.X k

/-- The determinant polynomial `det(C + ∑ k, X k • M k) ∈ MvPolynomial (Fin m) K`. -/
noncomputable def detAffinePoly {K : Type*} [CommRing K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K) :
    MvPolynomial (Fin m) K :=
  (affinePolyMatrix C M).det

/-- Evaluating `detAffinePoly C M` at `c : Fin m → K` yields `det(C + ∑ k, c k • M k)`. -/
theorem eval_detAffinePoly {K : Type*} [CommRing K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K) (c : Fin m → K) :
    MvPolynomial.eval c (detAffinePoly C M) = (C + ∑ k : Fin m, c k • M k).det := by
  unfold detAffinePoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, affinePolyMatrix, Matrix.of_apply,
    map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Every entry of `affinePolyMatrix C M` has total degree at most `1`. -/
theorem affinePolyMatrix_entry_totalDegree_le {K : Type*} [CommRing K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K) (i j : Fin N) :
    (affinePolyMatrix C M i j).totalDegree ≤ 1 := by
  unfold affinePolyMatrix
  simp only [Matrix.of_apply]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp [MvPolynomial.totalDegree_C]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simpa [MvPolynomial.X] using
      (MvPolynomial.totalDegree_monomial_le (Finsupp.single k 1) (1 : K))

/-- The determinant polynomial `detAffinePoly C M` of an `N × N` affine-linear matrix family has
total degree at most `N`. -/
theorem detAffinePoly_totalDegree_le {K : Type*} [CommRing K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K) :
    (detAffinePoly C M).totalDegree ≤ N := by
  unfold detAffinePoly
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin N, affinePolyMatrix C M (σ i) i).totalDegree ≤
      (∏ i : Fin N, affinePolyMatrix C M (σ i) i).totalDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hdeg_sign : (((Equiv.Perm.sign σ : Int) : MvPolynomial (Fin m) K)).totalDegree = 0 := by
      have hcast : ((Equiv.Perm.sign σ : Int) : MvPolynomial (Fin m) K) =
          MvPolynomial.C ((Equiv.Perm.sign σ : Int) : K) := by simp
      rw [hcast, MvPolynomial.totalDegree_C]
    rw [hdeg_sign, zero_add]
  refine hsmul.trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin N, (affinePolyMatrix C M (σ i) i).totalDegree
        ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum fun i _ =>
          affinePolyMatrix_entry_totalDegree_le C M (σ i) i
    _ = N := by simp

/-- **Sparse Invertible Affine-Linear Combination Lemma (`exists_sparse_invertible_affine`):**
Over any infinite field `K`, if `C + ∑ k, c k • M k` is an invertible `N × N` matrix for some
coefficient vector `c : Fin m → K`, then there exists a support `S : Finset (Fin m)` of size
`S.card ≤ N` and a coefficient vector `c' : Fin m → K` vanishing outside `S` such that
`C + ∑ k, c' k • M k` is still invertible. -/
theorem exists_sparse_invertible_affine {K : Type*} [Field K] [Infinite K] {N m : Nat}
    (C : Matrix (Fin N) (Fin N) K) (M : Fin m → Matrix (Fin N) (Fin N) K)
    (hc : ∃ c : Fin m → K, (C + ∑ k : Fin m, c k • M k).det ≠ 0) :
    ∃ (S : Finset (Fin m)) (c' : Fin m → K),
      S.card ≤ N ∧ (∀ k, k ∉ S → c' k = 0) ∧
      (C + ∑ k : Fin m, c' k • M k).det ≠ 0 := by
  classical
  obtain ⟨c, hdet⟩ := hc
  let F : MvPolynomial (Fin m) K := detAffinePoly C M
  have hFne : F ≠ 0 := by
    intro h0
    apply hdet
    rw [← eval_detAffinePoly C M c]
    simp [F, h0]
  have hsupp : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hFne (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨d, hd_mem⟩ := hsupp
  have hd_deg : d.sum (fun _ e => e) ≤ N := by
    have hle1 : d.sum (fun _ e => e) ≤ F.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hd_mem
    exact hle1.trans (detAffinePoly_totalDegree_le C M)
  let S : Finset (Fin m) := d.support
  have hScard : S.card ≤ N := by
    have h1 : S.card ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc
        S.card = ∑ _k ∈ S, 1 := by simp
        _ ≤ ∑ k ∈ S, d k := Finset.sum_le_sum fun k hk =>
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    exact h1.trans hd_deg
  -- Restrict `F` to variables in `S` via `MvPolynomial.eval₂`.
  let varMap : Fin m → MvPolynomial S K :=
    fun k => if hk : k ∈ S then MvPolynomial.X ⟨k, hk⟩ else 0
  let restrictHom : MvPolynomial (Fin m) K →+* MvPolynomial S K :=
    MvPolynomial.eval₂Hom MvPolynomial.C varMap
  let G : MvPolynomial S K := restrictHom F
  -- Check that `G` has the exact same nonzero coefficient on `d|_S`.
  let dS : S →₀ Nat := Finsupp.comapDomain Subtype.val d Subtype.val_injective.injOn
  have hGne : G ≠ 0 := by
    -- Compute `G.coeff dS = F.coeff d` directly from the `MvPolynomial.as_sum` expansion of `F`.
    have hcoeff_G : G.coeff dS = F.coeff d := by
      have hG_sum : G = ∑ s ∈ F.support,
          MvPolynomial.C (F.coeff s) * s.prod (fun k e => (varMap k) ^ e) := by
        conv_lhs => rw [show G = restrictHom F from rfl, MvPolynomial.as_sum F]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [map_pow, MvPolynomial.eval₂Hom_X']
      rw [hG_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · have hprod : d.prod (fun k e => (varMap k) ^ e) = MvPolynomial.monomial dS (1 : K) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          have hsupp_eq : dS.support.map ⟨Subtype.val, Subtype.val_injective⟩ = d.support := by
            ext k
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff, dS,
              Finsupp.comapDomain_apply]
            constructor
            · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ha
            · intro hk; exact ⟨⟨k, Finsupp.mem_support_iff.mpr hk⟩, hk, rfl⟩
          rw [← hsupp_eq, Finset.prod_map]
          refine Finset.prod_congr rfl fun x _ => ?_
          simp [varMap, x.2, dS, Finsupp.comapDomain_apply]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp
      · intro s hs hne
        by_cases hs_sub : s.support ⊆ S
        · let sS : S →₀ Nat := Finsupp.comapDomain Subtype.val s Subtype.val_injective.injOn
          have hsS_ne : sS ≠ dS := by
            intro hEq
            apply hne
            ext k
            by_cases hk : k ∈ S
            · have := congrArg (fun f : S →₀ Nat => f ⟨k, hk⟩) hEq
              simpa [sS, dS, Finsupp.comapDomain_apply] using this
            · have hs0 : s k = 0 := Finsupp.notMem_support_iff.mp (fun h => hk (hs_sub h))
              have hd0 : d k = 0 := Finsupp.notMem_support_iff.mp hk
              rw [hs0, hd0]
          have hprod : s.prod (fun k e => (varMap k) ^ e) = MvPolynomial.monomial sS (1 : K) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
            have hsupp_eq : sS.support.map ⟨Subtype.val, Subtype.val_injective⟩ = s.support := by
              ext k
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff, sS,
                Finsupp.comapDomain_apply]
              constructor
              · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ha
              · intro hk; exact ⟨⟨k, hs_sub (Finsupp.mem_support_iff.mpr hk)⟩, hk, rfl⟩
            rw [← hsupp_eq, Finset.prod_map]
            refine Finset.prod_congr rfl fun x _ => ?_
            simp [varMap, x.2, sS, Finsupp.comapDomain_apply]
          rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp [hsS_ne]
        · rw [Finset.not_subset] at hs_sub
          obtain ⟨k, hk_supp, hk_notS⟩ := hs_sub
          have hk_pos : s k ≠ 0 := Finsupp.mem_support_iff.mp hk_supp
          have hprod0 : s.prod (fun j e => (varMap j) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hk_supp ?_
            simp [varMap, hk_notS, zero_pow hk_pos]
          rw [hprod0, mul_zero]
          simp
      · intro hd_not; exact absurd hd_mem hd_not
    intro hG0
    have hcoeff0 : F.coeff d = 0 := by
      rw [← hcoeff_G, hG0]
      simp
    exact (MvPolynomial.mem_support_iff.mp hd_mem) hcoeff0
  obtain ⟨y, hy⟩ := mvPoly_exists_eval_ne_zero_of_ne_zero hGne
  let c' : Fin m → K := fun k => if hk : k ∈ S then y ⟨k, hk⟩ else 0
  refine ⟨S, c', hScard, fun k hk => by simp [c', hk], ?_⟩
  rw [← eval_detAffinePoly C M c']
  have heval_eq : MvPolynomial.eval c' F = MvPolynomial.eval y G := by
    have hcomp : (MvPolynomial.eval y).comp restrictHom = MvPolynomial.eval c' := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [restrictHom]
      · intro k
        by_cases hk : k ∈ S <;> simp [restrictHom, varMap, c', hk]
    exact (RingHom.congr_fun hcomp F).symm
  rw [heval_eq]
  exact hy

/-- A square matrix over a field whose rows are linearly independent has nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent_rows {K : Type*} [Field K] {r : Nat}
    {M : Matrix (Fin r) (Fin r) K} (hli : LinearIndependent K M) : M.det ≠ 0 := by
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : ∑ i : Fin r, v i • M i = 0 := by
    ext j
    have hj := congrFun hv_zero j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hj
  have hv0 := (Fintype.linearIndependent_iff.mp hli) v hlin
  exact hv_ne (funext hv0)

/-- Extract an `r × r` invertible submatrix from any matrix of rank at least `r`. -/
theorem exists_invertible_submatrix_of_rank_ge {K I J : Type*} [Field K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J K} {r : Nat} (hr : r ≤ M.rank) :
    ∃ (rowIdx : Fin r → I) (colIdx : Fin r → J), (M.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  have hrank_cols : r ≤ Module.finrank K (Submodule.span K (Set.range M.col)) := by
    have hEq : M.rank = Module.finrank K (Submodule.span K (Set.range M.col)) := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
    rwa [← hEq]
  -- Extract `r` linearly independent columns of `M`.
  have hcol_li : ∃ colIdx : Fin r → J, LinearIndependent K (fun t : Fin r => M.col (colIdx t)) := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.col)
    have hfin_s : s.Finite := (Set.finite_range M.col).subset hs_sub
    let _ : Fintype s := hfin_s.fintype
    have hcard_fs : r ≤ hfin_s.toFinset.card := by
      have hfr : Module.finrank K (Submodule.span K (Set.range (Subtype.val : s → I → K))) =
          Fintype.card s := finrank_span_eq_card hs_li
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span] at hfr
      have hto : hfin_s.toFinset.card = Fintype.card s := Set.Finite.card_toFinset hfin_s
      rw [hto, ← hfr]
      exact hrank_cols
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_fs
    let e : Fin r ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
    have hmem_range : ∀ k : Fin r, (e k).1 ∈ Set.range M.col := fun k =>
      hs_sub (hfin_s.mem_toFinset.mp (ht_sub (e k).2))
    choose colIdx hcolIdx using hmem_range
    refine ⟨colIdx, ?_⟩
    let g : Fin r → s := fun k => ⟨(e k).1, hfin_s.mem_toFinset.mp (ht_sub (e k).2)⟩
    have hcomp : (fun k : Fin r => M.col (colIdx k)) = (fun x : s => (x : I → K)) ∘ g := by
      funext k; exact hcolIdx k
    rw [hcomp]
    refine hs_li.comp g ?_
    intro a b hab
    apply e.injective
    exact Subtype.ext (congrArg (Subtype.val : s → _) hab)
  obtain ⟨colIdx, hcol_li⟩ := hcol_li
  let N : Matrix I (Fin r) K := M.submatrix id colIdx
  have hN_rank : N.rank = r := by
    have hker : LinearMap.ker N.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hv
      have h0 : N.mulVec (v₁ - v₂) = 0 := by
        simp only [Matrix.mulVecLin_apply] at hv
        rw [Matrix.mulVec_sub, hv, sub_self]
      have hlin : ∑ t : Fin r, (v₁ - v₂) t • M.col (colIdx t) = 0 := by
        ext i
        have hi := congrFun h0 i
        simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id_eq,
          Pi.zero_apply] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply]
        simpa [mul_comm] using hi
      have hzero := (Fintype.linearIndependent_iff.mp hcol_li) (v₁ - v₂) hlin
      ext t
      exact sub_eq_zero.mp (hzero t)
    have hnr := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi_fintype] at hnr
    simpa [Matrix.rank] using hnr
  have hNt_rank : Nᵀ.rank = r := by rw [Matrix.rank_transpose, hN_rank]
  -- Extract `r` linearly independent rows of `N` (columns of `Nᵀ`).
  have hrow_li : ∃ rowIdx : Fin r → I, LinearIndependent K (fun t : Fin r => N (rowIdx t)) := by
    have hrank_rows : r ≤ Module.finrank K (Submodule.span K (Set.range N)) := by
      have hEq : Nᵀ.rank = Module.finrank K (Submodule.span K (Set.range Nᵀ.col)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
      have hcolN : Nᵀ.col = N := by funext i j; rfl
      rw [hcolN] at hEq
      rw [← hEq, hNt_rank]
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range N)
    have hfin_s : s.Finite := (Set.finite_range N).subset hs_sub
    let _ : Fintype s := hfin_s.fintype
    have hcard_fs : r ≤ hfin_s.toFinset.card := by
      have hfr : Module.finrank K (Submodule.span K (Set.range (Subtype.val : s → Fin r → K))) =
          Fintype.card s := finrank_span_eq_card hs_li
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span] at hfr
      have hto : hfin_s.toFinset.card = Fintype.card s := Set.Finite.card_toFinset hfin_s
      rw [hto, ← hfr]
      exact hrank_rows
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_fs
    let e : Fin r ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
    have hmem_range : ∀ k : Fin r, (e k).1 ∈ Set.range N := fun k =>
      hs_sub (hfin_s.mem_toFinset.mp (ht_sub (e k).2))
    choose rowIdx hrowIdx using hmem_range
    refine ⟨rowIdx, ?_⟩
    let g : Fin r → s := fun k => ⟨(e k).1, hfin_s.mem_toFinset.mp (ht_sub (e k).2)⟩
    have hcomp : (fun k : Fin r => N (rowIdx k)) = (fun x : s => (x : Fin r → K)) ∘ g := by
      funext k; exact hrowIdx k
    rw [hcomp]
    refine hs_li.comp g ?_
    intro a b hab
    apply e.injective
    exact Subtype.ext (congrArg (Subtype.val : s → _) hab)
  obtain ⟨rowIdx, hrow_li⟩ := hrow_li
  refine ⟨rowIdx, colIdx, ?_⟩
  have hsub_eq : M.submatrix rowIdx colIdx = Matrix.of (fun k : Fin r => N (rowIdx k)) := rfl
  rw [hsub_eq]
  exact det_ne_zero_of_linearIndependent_rows hrow_li

/-- A matrix containing an `r × r` invertible submatrix has rank at least `r`. -/
theorem rank_ge_of_invertible_submatrix {K I J : Type*} [Field K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J K} {r : Nat} (rowIdx : Fin r → I) (colIdx : Fin r → J)
    (hdet : (M.submatrix rowIdx colIdx).det ≠ 0) :
    r ≤ M.rank := by
  have hle : (M.submatrix rowIdx colIdx).rank ≤ M.rank := Matrix.rank_submatrix_le M rowIdx colIdx
  have hfull : (M.submatrix rowIdx colIdx).rank = r := by
    have hunit : IsUnit (M.submatrix rowIdx colIdx).det := isUnit_iff_ne_zero.mpr hdet
    have hker : LinearMap.ker (M.submatrix rowIdx colIdx).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hv
      have hv' := congrArg (fun w => (M.submatrix rowIdx colIdx)⁻¹.mulVec w) hv
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hv'
      exact hv'
    have hnr := LinearMap.finrank_range_add_finrank_ker (M.submatrix rowIdx colIdx).mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi_fintype] at hnr
    simpa [Matrix.rank] using hnr
  omega

/-- **Sparse Rank-Preserving Affine-Linear Combination Lemma (`exists_sparse_rank_ge_affine`):**
Over any infinite field `K`, if a rectangular affine-linear matrix family `C + ∑ k, c k • M k`
attains rank at least `t` for some `c : Fin m → K`, then there exists a support `S : Finset (Fin m)`
of cardinality `S.card ≤ t` and a coefficient vector `c'` vanishing outside `S` such that
`t ≤ (C + ∑ k, c' k • M k).rank`. -/
theorem exists_sparse_rank_ge_affine {K I J : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {m t : Nat}
    (C : Matrix I J K) (M : Fin m → Matrix I J K)
    (hc : ∃ c : Fin m → K, t ≤ (C + ∑ k : Fin m, c k • M k).rank) :
    ∃ (S : Finset (Fin m)) (c' : Fin m → K),
      S.card ≤ t ∧ (∀ k, k ∉ S → c' k = 0) ∧
      t ≤ (C + ∑ k : Fin m, c' k • M k).rank := by
  obtain ⟨c, hrank⟩ := hc
  obtain ⟨rowIdx, colIdx, hdet⟩ := exists_invertible_submatrix_of_rank_ge hrank
  have hsub : (C + ∑ k : Fin m, c k • M k).submatrix rowIdx colIdx =
      C.submatrix rowIdx colIdx + ∑ k : Fin m, c k • (M k).submatrix rowIdx colIdx := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsub] at hdet
  obtain ⟨S, c', hScard, hsupp, hdet'⟩ :=
    exists_sparse_invertible_affine (C.submatrix rowIdx colIdx)
      (fun k => (M k).submatrix rowIdx colIdx) ⟨c, hdet⟩
  refine ⟨S, c', hScard, hsupp, ?_⟩
  apply rank_ge_of_invertible_submatrix rowIdx colIdx
  have hsub' : (C + ∑ k : Fin m, c' k • M k).submatrix rowIdx colIdx =
      C.submatrix rowIdx colIdx + ∑ k : Fin m, c' k • (M k).submatrix rowIdx colIdx := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsub']
  exact hdet'

/-- **Sparse Invertible Matrix in Any Spanning Tuple (`exists_sparse_invertible_in_basis`):**
Over any infinite field `K`, given any family `X : Fin m → Matrix (Fin n) (Fin n) K` containing `1`
in its span, there exists a subset `S₀ : Finset (Fin m)` of cardinality `S₀.card ≤ n` and
coefficients `c₀` supported on `S₀` such that `∑ k, c₀ k • X k` has nonzero determinant. -/
theorem exists_sparse_invertible_in_basis {K : Type*} [Field K] [Infinite K] {n m : Nat}
    (X : Fin m → Matrix (Fin n) (Fin n) K)
    (h1 : ∃ c : Fin m → K, ∑ k : Fin m, c k • X k = (1 : Matrix (Fin n) (Fin n) K)) :
    ∃ (S₀ : Finset (Fin m)) (c₀ : Fin m → K),
      S₀.card ≤ n ∧ (∀ k, k ∉ S₀ → c₀ k = 0) ∧
      (∑ k : Fin m, c₀ k • X k).det ≠ 0 := by
  obtain ⟨c, hc⟩ := h1
  have hdet1 : ((0 : Matrix (Fin n) (Fin n) K) + ∑ k : Fin m, c k • X k).det ≠ 0 := by
    rw [zero_add, hc, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨S₀, c₀, hcard, hsupp, hdet⟩ :=
    exists_sparse_invertible_affine (0 : Matrix (Fin n) (Fin n) K) X ⟨c, hdet1⟩
  rw [zero_add] at hdet
  exact ⟨S₀, c₀, hcard, hsupp, hdet⟩

/-! ## Section 2: Exact Mode-1 Substitution Drop via Basis Support -/

/-- **Exact Mode-1 Annihilation Substitution Drop (`hasBilinearDecomp_compressMode1_drop`):**
If `D` is a rank-`r` bilinear decomposition of `T : Tensor3 K a b c`, `P : Matrix (Fin m) (Fin a) K`
is any mode-1 projection, and `I : Finset (Fin r)` is a set of decomposition indices whose left
factors are annihilated by `P` (`∀ t ∈ I, P.mulVec (D.left t) = 0`), then `compressMode1 P T`
admits a bilinear decomposition of rank `r - I.card`. -/
theorem hasBilinearDecomp_compressMode1_drop {K : Type*} [CommRing K] {m a b c r : Nat}
    {T : Tensor3 K a b c} (D : BilinearDecomp K T r) (P : Matrix (Fin m) (Fin a) K)
    (I : Finset (Fin r)) (hkill : ∀ t ∈ I, P.mulVec (D.left t) = 0) :
    HasBilinearDecomp (compressMode1 P T) (r - I.card) := by
  classical
  let Ic : Finset (Fin r) := Iᶜ
  have hcard : Fintype.card {t : Fin r // t ∈ Ic} = r - I.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let e : Fin (r - I.card) ≃ {t : Fin r // t ∈ Ic} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun s => P.mulVec (D.left (e s).1),
           fun s => D.mid (e s).1,
           fun s => D.right (e s).1, ?_⟩⟩
  intro i j k
  simp only [compressMode1]
  have hdecomp : ∑ u : Fin a, P i u * T u j k =
      ∑ t : Fin r, (P.mulVec (D.left t) i) * D.mid t j * D.right t k := by
    calc
      ∑ u : Fin a, P i u * T u j k
          = ∑ u : Fin a, P i u * (∑ t : Fin r, D.left t u * D.mid t j * D.right t k) := by
            refine Finset.sum_congr rfl fun u _ => by rw [D.decomp u j k]
      _ = ∑ u : Fin a, ∑ t : Fin r, P i u * (D.left t u * D.mid t j * D.right t k) := by
            refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      _ = ∑ t : Fin r, ∑ u : Fin a, P i u * (D.left t u * D.mid t j * D.right t k) :=
            Finset.sum_comm
      _ = ∑ t : Fin r, (∑ u : Fin a, P i u * D.left t u) * D.mid t j * D.right t k := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ t : Fin r, (P.mulVec (D.left t) i) * D.mid t j * D.right t k := by
            refine Finset.sum_congr rfl fun t _ => by simp [Matrix.mulVec, dotProduct]
  rw [hdecomp]
  have hsplit : (∑ t : Fin r, (P.mulVec (D.left t) i) * D.mid t j * D.right t k) =
      ∑ t ∈ Ic, (P.mulVec (D.left t) i) * D.mid t j * D.right t k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Ic) fun t _ ht => ?_
    have htI : t ∈ I := by
      simpa [Ic, Finset.mem_compl] using ht
    rw [hkill t htI]
    simp
  rw [hsplit]
  rw [← Finset.sum_coe_sort Ic]
  exact (Equiv.sum_comp e (fun t : {t : Fin r // t ∈ Ic} =>
    P.mulVec (D.left t.1) i * D.mid t.1 j * D.right t.1 k)).symm

/-- Any rank-`r` decomposition of a mode-1 concise tensor `T : Tensor3 K a b c` has left factors
spanning `Fin a → K`. -/
theorem span_left_eq_top_of_concise {K : Type*} [Field K] {a b c r : Nat}
    {T : Tensor3 K a b c} (hconc : IsConciseMode1 T) (D : BilinearDecomp K T r) :
    Submodule.span K (Set.range D.left) = ⊤ := by
  by_contra hne
  let L : Matrix (Fin r) (Fin a) K := Matrix.of D.left
  have hker_ne : LinearMap.ker L.mulVecLin ≠ ⊥ := by
    intro hker
    have hrankL : L.rank = a := by
      have hnr := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
      rw [hker, finrank_bot, add_zero, Module.finrank_pi_fintype] at hnr
      simpa [Matrix.rank] using hnr
    have hrankLt : Lᵀ.rank = a := by rw [Matrix.rank_transpose, hrankL]
    have hspan : Module.finrank K (Submodule.span K (Set.range D.left)) = a := by
      have hEq : Lᵀ.rank = Module.finrank K (Submodule.span K (Set.range Lᵀ.col)) := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
      have hcol : Lᵀ.col = D.left := by funext i j; rfl
      rw [hcol] at hEq
      rw [← hEq, hrankLt]
    have htop : Submodule.span K (Set.range D.left) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hspan]; simp)
    exact hne htop
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hf_orth : ∀ t : Fin r, ∑ i : Fin a, D.left t i * f i = 0 := by
    intro t
    have h0 := congrFun hf_mem t
    simpa [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
  have hslice_zero : ∑ i : Fin a, f i • leftSlice T i = 0 := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, leftSlice]
    calc
      ∑ i : Fin a, f i * T i j k
          = ∑ i : Fin a, f i * (∑ t : Fin r, D.left t i * D.mid t j * D.right t k) := by
            refine Finset.sum_congr rfl fun i _ => by rw [D.decomp i j k]
      _ = ∑ i : Fin a, ∑ t : Fin r, f i * (D.left t i * D.mid t j * D.right t k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ t : Fin r, ∑ i : Fin a, f i * (D.left t i * D.mid t j * D.right t k) :=
            Finset.sum_comm
      _ = ∑ t : Fin r, (∑ i : Fin a, D.left t i * f i) * D.mid t j * D.right t k := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
            refine Finset.sum_eq_zero fun t _ => by rw [hf_orth t]; simp
  have hf_all_zero := (Fintype.linearIndependent_iff.mp hconc) f hslice_zero
  exact hf_ne (funext hf_all_zero)

/-- **Basis Extraction & Dual Basis for Any Matrix-Multiplication Decomposition
(`matMul_exists_dualBasis_of_decomp`):** Given any rank-`r` bilinear decomposition `D` of
`matMulTensor K n n w` (`1 ≤ w`), extracts an injection `ι : Fin (n * n) ↪ Fin r` of linearly
independent left factors and a dual basis `X : Fin (n * n) → Matrix (Fin n) (Fin n) K` spanning
`Matrix (Fin n) (Fin n) K` and satisfying the exact biorthogonality relation
`∑ idx, flattenMat (X i) idx * D.left (ι j) idx = if i = j then 1 else 0`. -/
theorem matMul_exists_dualBasis_of_decomp {K : Type*} [Field K] {n w r : Nat} (hw : 1 ≤ w)
    (D : BilinearDecomp K (matMulTensor K n n w) r) :
    ∃ (ι : Fin (n * n) ↪ Fin r) (X : Fin (n * n) → Matrix (Fin n) (Fin n) K),
      (∀ M : Matrix (Fin n) (Fin n) K, ∃ c : Fin (n * n) → K, ∑ i : Fin (n * n), c i • X i = M) ∧
      (∀ i j : Fin (n * n),
        (∑ idx : Fin (n * n), flattenMat (X i) idx * D.left (ι j) idx) =
          if i = j then 1 else 0) := by
  classical
  have hconc : IsConciseMode1 (matMulTensor K n n w) := matMulTensor_isConciseMode1 K hw
  have hspan : Submodule.span K (Set.range D.left) = ⊤ := span_left_eq_top_of_concise hconc D
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range D.left)
  have hfin_s : s.Finite := (Set.finite_range D.left).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  have hspan_s : Submodule.span K s = ⊤ := hs_span.trans hspan
  have hcard_s : Fintype.card s = n * n := by
    have hfr : Module.finrank K (Submodule.span K (Set.range (Subtype.val : s → Fin (n * n) → K))) =
        Fintype.card s := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s, finrank_top] at hfr
    simpa using hfr.symm
  let e : Fin (n * n) ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hmem_range : ∀ j : Fin (n * n), (e j).1 ∈ Set.range D.left := fun j => hs_sub (e j).2
  choose ι_fun hι_fun using hmem_range
  have hι_inj : Function.Injective ι_fun := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    rw [← hι_fun a, ← hι_fun b, hab]
  let ι : Fin (n * n) ↪ Fin r := ⟨ι_fun, hι_inj⟩
  let B : Matrix (Fin (n * n)) (Fin (n * n)) K := fun idx j => D.left (ι j) idx
  have hB_li_cols : LinearIndependent K (fun j : Fin (n * n) => D.left (ι j)) := by
    have hcomp : (fun j : Fin (n * n) => D.left (ι j)) =
        (fun x : s => (x : Fin (n * n) → K)) ∘ e := by
      funext j; exact hι_fun j
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hB_det : B.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows hB_li_cols
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  let Binv : Matrix (Fin (n * n)) (Fin (n * n)) K := B⁻¹
  let X : Fin (n * n) → Matrix (Fin n) (Fin n) K := fun i => unflattenMat (fun idx => Binv i idx)
  refine ⟨ι, X, ?_, ?_⟩
  · intro M
    refine ⟨fun i => ∑ idx : Fin (n * n), flattenMat M idx * B idx i, ?_⟩
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, X, unflattenMat]
    let p : Fin (n * n) := finProdFinEquiv (a, b)
    calc
      ∑ i : Fin (n * n), (∑ idx : Fin (n * n), flattenMat M idx * B idx i) * Binv i p
          = ∑ i : Fin (n * n), ∑ idx : Fin (n * n), flattenMat M idx * (B idx i * Binv i p) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun idx _ => by ring
      _ = ∑ idx : Fin (n * n), ∑ i : Fin (n * n), flattenMat M idx * (B idx i * Binv i p) :=
            Finset.sum_comm
      _ = ∑ idx : Fin (n * n), flattenMat M idx * (B * Binv) idx p := by
            refine Finset.sum_congr rfl fun idx _ => by
              rw [← Finset.mul_sum, Matrix.mul_apply]
      _ = ∑ idx : Fin (n * n), flattenMat M idx *
            (1 : Matrix (Fin (n * n)) (Fin (n * n)) K) idx p := by
            rw [Matrix.mul_nonsing_inv B hB_unit]
      _ = flattenMat M p := by
            simp [Matrix.one_apply]
      _ = M a b := by simp [flattenMat, p]
  · intro i j
    have hflat : ∀ idx, flattenMat (X i) idx = Binv i idx := fun idx => by
      simp only [flattenMat, unflattenMat, X]
      congr 1
      exact finProdFinEquiv.apply_symm_apply idx
    simp_rw [hflat]
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul B hB_unit) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simpa [B, Binv] using hmul

/-- **Combined Substitution + Koszul Flattening Master Inequality (`matMul_subst_plus_koszul_lb`):**
Given a rank-`r` decomposition `D` of `matMulTensor K n n w` (`1 ≤ w`), its extracted basis
injection `ι` and dual basis `X`, a support `S : Finset (Fin (n * n))`, and an `m`-tuple
`Y : Fin m → Matrix (Fin n) (Fin n) K` (`1 ≤ m`) whose entries all lie in the span of
`{X i | i ∈ S}`:
1. `n * n - S.card ≤ r`; and
2. `w * (matTupleKoszulBlock p Y).rank + (n * n - S.card) * Nat.choose (m - 1) p ≤
    r * Nat.choose (m - 1) p`. -/
theorem matMul_subst_plus_koszul_lb {K : Type*} [Field K] {n w r m : Nat} (hm : 1 ≤ m) (p : Nat)
    (D : BilinearDecomp K (matMulTensor K n n w) r)
    (ι : Fin (n * n) ↪ Fin r) (X : Fin (n * n) → Matrix (Fin n) (Fin n) K)
    (hdual : ∀ i j : Fin (n * n),
      (∑ idx : Fin (n * n), flattenMat (X i) idx * D.left (ι j) idx) =
        if i = j then 1 else 0)
    (S : Finset (Fin (n * n)))
    (Y : Fin m → Matrix (Fin n) (Fin n) K)
    (hY_span : ∀ q : Fin m, ∃ c : Fin (n * n) → K,
      (∀ i, i ∉ S → c i = 0) ∧ Y q = ∑ i : Fin (n * n), c i • X i) :
    n * n - S.card ≤ r ∧
    w * (matTupleKoszulBlock p Y).rank + (n * n - S.card) * Nat.choose (m - 1) p ≤
      r * Nat.choose (m - 1) p := by
  classical
  let I : Finset (Fin r) := Sᶜ.map ι
  have hI_card : I.card = n * n - S.card := by
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin]
  have hI_le_r : n * n - S.card ≤ r := by
    rw [← hI_card]
    calc
      I.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ I)
      _ = r := by simp
  have hkill : ∀ t ∈ I, (projOfMatTuple Y).mulVec (D.left t) = 0 := by
    intro t ht
    obtain ⟨j, hj_compl, rfl⟩ := Finset.mem_map.mp ht
    have hj_notS : j ∉ S := Finset.mem_compl.mp hj_compl
    ext q
    obtain ⟨c, hc_supp, hYq⟩ := hY_span q
    simp only [Matrix.mulVec, dotProduct, projOfMatTuple, Pi.zero_apply]
    have hrow : ∀ idx : Fin (n * n),
        Y q (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 =
          ∑ i : Fin (n * n), c i * flattenMat (X i) idx := by
      intro idx
      rw [hYq]
      simp [flattenMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hrow]
    calc
      ∑ idx : Fin (n * n), (∑ i : Fin (n * n), c i * flattenMat (X i) idx) * D.left (ι j) idx
          = ∑ idx : Fin (n * n), ∑ i : Fin (n * n),
              c i * (flattenMat (X i) idx * D.left (ι j) idx) := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin (n * n), ∑ idx : Fin (n * n),
            c i * (flattenMat (X i) idx * D.left (ι j) idx) :=
            Finset.sum_comm
      _ = ∑ i : Fin (n * n), c i * (∑ idx : Fin (n * n), flattenMat (X i) idx * D.left (ι j) idx) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin (n * n), c i * (if i = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hdual i j]
      _ = c j := by simp
      _ = 0 := hc_supp j hj_notS
  have hdrop : HasBilinearDecomp (compressMode1 (projOfMatTuple Y) (matMulTensor K n n w))
      (r - (n * n - S.card)) := by
    rw [← hI_card]
    exact hasBilinearDecomp_compressMode1_drop D (projOfMatTuple Y) I hkill
  have hkoszul := koszulFlattening_rank_le_of_hasBilinearDecomp hm p hdrop
  rw [rank_koszulFlattening_compress_matMul_eq p Y] at hkoszul
  refine ⟨hI_le_r, ?_⟩
  have hsub_mul : (r - (n * n - S.card)) * Nat.choose (m - 1) p +
      (n * n - S.card) * Nat.choose (m - 1) p = r * Nat.choose (m - 1) p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hI_le_r]
  omega

/-! ## Section 3: Schur Complement Identity & Commutator-Koszul Operator `Ψ_p` -/

/-- The **Commutator-Koszul Operator**
`Ψ_k(Y) := Φ_{Y, k+1} ∘ Φ_{Y, k} : K^n ⊗ Λ^k(K^m) → K^n ⊗ Λ^{k+2}(K^m)`
associated to an `m`-tuple of `n × n` matrices `Y : Fin m → Matrix (Fin n) (Fin n) R`.
Because `L_{e_r} ∘ L_{e_r} = 0`, `Ψ_k(Y)` acts as the commutator operator
`∑_{a < b} [Y_a, Y_b] ⊗ (L_{e_a} L_{e_b})` and is **affine linear** in each slot `Y r`. -/
def commKoszulOp {R : Type*} [CommRing R] {m n : Nat} (k : Nat)
    (Y : Fin m → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × ExtIdx m (k + 2)) (Fin n × ExtIdx m k) R :=
  matTupleKoszulBlock (k + 1) Y * matTupleKoszulBlock k Y

/-- Lift an exterior basis subset `S : ExtIdx m p` to `ExtIdx (m + 1) p` avoiding index `0`. -/
def liftExtNoZero {m p : Nat} (S : ExtIdx m p) : ExtIdx (m + 1) p :=
  ⟨S.1.map (Fin.succEmb m), by rw [Finset.card_map, S.2]⟩

/-- Lift an exterior basis subset `S : ExtIdx m p` to `ExtIdx (m + 1) (p + 1)` containing `0`. -/
def liftExtWithZero {m p : Nat} (S : ExtIdx m p) : ExtIdx (m + 1) (p + 1) :=
  ⟨insert 0 (S.1.map (Fin.succEmb m)), by
    have h0 : (0 : Fin (m + 1)) ∉ S.1.map (Fin.succEmb m) := by
      simp [Finset.mem_map]
    rw [Finset.card_insert_of_notMem h0, Finset.card_map, S.2]⟩

/-- `0` never belongs to `liftExtNoZero S`. -/
theorem zero_notMem_liftExtNoZero {m p : Nat} (S : ExtIdx m p) :
    (0 : Fin (m + 1)) ∉ (liftExtNoZero S).1 := by
  simp [liftExtNoZero]

/-- `0` always belongs to `liftExtWithZero S`. -/
theorem zero_mem_liftExtWithZero {m p : Nat} (S : ExtIdx m p) :
    (0 : Fin (m + 1)) ∈ (liftExtWithZero S).1 := by
  simp [liftExtWithZero]

/-- Splitting `ExtIdx (m + 1) (p + 1)` into subsets avoiding `0` and subsets containing `0`. -/
noncomputable def extSplitZeroEquiv (m p : Nat) :
    ExtIdx m (p + 1) ⊕ ExtIdx m p ≃ ExtIdx (m + 1) (p + 1) where
  toFun
    | Sum.inl S => liftExtNoZero S
    | Sum.inr S => liftExtWithZero S
  invFun U :=
    if h0 : (0 : Fin (m + 1)) ∈ U.1 then
      Sum.inr ⟨(U.1.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn, by
        have himg : ((U.1.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ =
            U.1.erase 0 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
          constructor
          · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          · rintro ⟨hne, hx⟩
            exact ⟨x.pred hne, ⟨by rwa [Fin.succ_pred], by rwa [Fin.succ_pred]⟩, Fin.succ_pred x hne⟩
        have hcard : (((U.1.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ).card =
            ((U.1.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn).card :=
          Finset.card_image_of_injective _ (Fin.succ_injective m)
        rw [himg, Finset.card_erase_of_mem h0, U.2] at hcard
        omega⟩
    else
      Sum.inl ⟨U.1.preimage Fin.succ (Fin.succ_injective m).injOn, by
        have himg : (U.1.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ = U.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx
            have hne : x ≠ 0 := fun h => h0 (h ▸ hx)
            exact ⟨x.pred hne, by rwa [Fin.succ_pred], Fin.succ_pred x hne⟩
        have hcard : ((U.1.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ).card =
            (U.1.preimage Fin.succ (Fin.succ_injective m).injOn).card :=
          Finset.card_image_of_injective _ (Fin.succ_injective m)
        rw [himg, U.2] at hcard
        exact hcard.symm⟩
  left_inv x := by
    cases x with
    | inl S =>
        simp only [zero_notMem_liftExtNoZero, ↓reduceDIte, Sum.inl.injEq]
        apply Subtype.ext
        ext a
        simp [liftExtNoZero, Fin.succEmb]
    | inr S =>
        simp only [zero_mem_liftExtWithZero, ↓reduceDIte, Sum.inr.injEq]
        apply Subtype.ext
        ext a
        simp [liftExtWithZero, Fin.succEmb]
  right_inv U := by
    by_cases h0 : (0 : Fin (m + 1)) ∈ U.1
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext x
      simp only [liftExtWithZero, Finset.mem_insert, Finset.mem_map, Fin.succEmb,
        Function.Embedding.coeFn_mk, Finset.mem_preimage, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩)
        · exact h0
        · exact ha
      · intro hx
        by_cases hx0 : x = 0
        · left; exact hx0
        · right
          refine ⟨x.pred hx0, ⟨?_, ?_⟩, Fin.succ_pred x hx0⟩
          · rw [Fin.succ_pred]; exact hx0
          · rw [Fin.succ_pred]; exact hx
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext x
      simp only [liftExtNoZero, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
        Finset.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        exact ⟨x.pred hx0, by rwa [Fin.succ_pred], Fin.succ_pred x hx0⟩

/-- `wedgeSign` of `0` on `liftExtNoZero S` is `1`. -/
private theorem wedgeSign_zero_liftExtNoZero (R : Type*) [CommRing R] {m p : Nat} (S : ExtIdx m p) :
    wedgeSign R (0 : Fin (m + 1)) (liftExtNoZero S) = 1 := by
  unfold wedgeSign wedgeSignInt
  have hfilt : ((liftExtNoZero S).1.filter (fun s => s < (0 : Fin (m + 1)))) = ∅ := by
    ext x
    simp
  rw [hfilt]
  simp

/-- `wedgeSign` of `Fin.succ r` on `liftExtNoZero S` equals `wedgeSign R r S`. -/
private theorem wedgeSign_succ_liftExtNoZero (R : Type*) [CommRing R] {m p : Nat}
    (r : Fin m) (S : ExtIdx m p) :
    wedgeSign R r.succ (liftExtNoZero S) = wedgeSign R r S := by
  unfold wedgeSign wedgeSignInt
  have hfilt :
      ((liftExtNoZero S).1.filter (fun s => s < r.succ)) =
        (S.1.filter (fun s => s < r)).map (Fin.succEmb m) := by
    ext x
    simp only [liftExtNoZero, Finset.mem_filter, Finset.mem_map, Fin.succEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
      exact ⟨a, ⟨ha, Fin.succ_lt_succ_iff.mp hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, Fin.succ_lt_succ_iff.mpr hlt⟩
  rw [hfilt, Finset.card_map]

/-- `wedgeSign` of `Fin.succ r` on `liftExtWithZero S` equals `-wedgeSign R r S`. -/
private theorem wedgeSign_succ_liftExtWithZero (R : Type*) [CommRing R] {m p : Nat}
    (r : Fin m) (S : ExtIdx m p) :
    wedgeSign R r.succ (liftExtWithZero S) = -wedgeSign R r S := by
  unfold wedgeSign wedgeSignInt
  have hfilt :
      ((liftExtWithZero S).1.filter (fun s => s < r.succ)) =
        insert (0 : Fin (m + 1)) ((S.1.filter (fun s => s < r)).map (Fin.succEmb m)) := by
    ext x
    simp only [liftExtWithZero, Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
      Fin.succEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨rfl | ⟨a, ha, rfl⟩, hlt⟩
      · left; rfl
      · right; exact ⟨a, ⟨ha, Fin.succ_lt_succ_iff.mp hlt⟩, rfl⟩
    · rintro (rfl | ⟨a, ⟨ha, hlt⟩, rfl⟩)
      · exact ⟨Or.inl rfl, Fin.succ_pos r⟩
      · exact ⟨Or.inr ⟨a, ha, rfl⟩, Fin.succ_lt_succ_iff.mpr hlt⟩
  have h0_not : (0 : Fin (m + 1)) ∉ (S.1.filter (fun s => s < r)).map (Fin.succEmb m) := by
    simp [Fin.succEmb]
  rw [hfilt, Finset.card_insert_of_notMem h0_not, Finset.card_map]
  by_cases hpar : (S.1.filter (fun s => s < r)).card % 2 = 0
  · have hpar1 : ((S.1.filter (fun s => s < r)).card + 1) % 2 ≠ 0 := by omega
    simp [hpar, hpar1]
  · have hpar1 : ((S.1.filter (fun s => s < r)).card + 1) % 2 = 0 := by omega
    simp [hpar, hpar1]

/-- Column reindexing equivalence splitting `Fin n × ExtIdx (m + 1) (k + 1)` by `0 ∉ S` vs `0 ∈ S`. -/
noncomputable def consOneColEquiv (m n k : Nat) :
    (Fin n × ExtIdx m (k + 1)) ⊕ (Fin n × ExtIdx m k) ≃ Fin n × ExtIdx (m + 1) (k + 1) where
  toFun := Sum.elim (fun p => (p.1, liftExtNoZero p.2)) (fun p => (p.1, liftExtWithZero p.2))
  invFun p :=
    match (extSplitZeroEquiv m k).symm p.2 with
    | Sum.inl S => Sum.inl (p.1, S)
    | Sum.inr S => Sum.inr (p.1, S)
  left_inv x := by
    cases x with
    | inl p =>
        change (match (extSplitZeroEquiv m k).symm (extSplitZeroEquiv m k (Sum.inl p.2)) with
          | Sum.inl S => Sum.inl (p.1, S) | Sum.inr S => Sum.inr (p.1, S)) = Sum.inl p
        rw [Equiv.symm_apply_apply]
    | inr p =>
        change (match (extSplitZeroEquiv m k).symm (extSplitZeroEquiv m k (Sum.inr p.2)) with
          | Sum.inl S => Sum.inl (p.1, S) | Sum.inr S => Sum.inr (p.1, S)) = Sum.inr p
        rw [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨j, U⟩
    dsimp only
    cases h : (extSplitZeroEquiv m k).symm U with
    | inl S =>
        have hU : extSplitZeroEquiv m k (Sum.inl S) = U := by
          rw [← h, Equiv.apply_symm_apply]
        exact Prod.ext rfl hU
    | inr S =>
        have hU : extSplitZeroEquiv m k (Sum.inr S) = U := by
          rw [← h, Equiv.apply_symm_apply]
        exact Prod.ext rfl hU

/-- Row reindexing equivalence splitting `Fin n × ExtIdx (m + 1) (k + 2)` by `0 ∈ T` vs `0 ∉ T`. -/
noncomputable def consOneRowEquiv (m n k : Nat) :
    (Fin n × ExtIdx m (k + 1)) ⊕ (Fin n × ExtIdx m (k + 2)) ≃ Fin n × ExtIdx (m + 1) (k + 2) where
  toFun := Sum.elim (fun p => (p.1, liftExtWithZero p.2)) (fun p => (p.1, liftExtNoZero p.2))
  invFun p :=
    match (extSplitZeroEquiv m (k + 1)).symm p.2 with
    | Sum.inl T => Sum.inr (p.1, T)
    | Sum.inr T => Sum.inl (p.1, T)
  left_inv x := by
    cases x with
    | inl p =>
        change (match (extSplitZeroEquiv m (k + 1)).symm
            (extSplitZeroEquiv m (k + 1) (Sum.inr p.2)) with
          | Sum.inl T => Sum.inr (p.1, T) | Sum.inr T => Sum.inl (p.1, T)) = Sum.inl p
        rw [Equiv.symm_apply_apply]
    | inr p =>
        change (match (extSplitZeroEquiv m (k + 1)).symm
            (extSplitZeroEquiv m (k + 1) (Sum.inl p.2)) with
          | Sum.inl T => Sum.inr (p.1, T) | Sum.inr T => Sum.inl (p.1, T)) = Sum.inr p
        rw [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i, U⟩
    dsimp only
    cases h : (extSplitZeroEquiv m (k + 1)).symm U with
    | inl T =>
        have hU : extSplitZeroEquiv m (k + 1) (Sum.inl T) = U := by
          rw [← h, Equiv.apply_symm_apply]
        exact Prod.ext rfl hU
    | inr T =>
        have hU : extSplitZeroEquiv m (k + 1) (Sum.inr T) = U := by
          rw [← h, Equiv.apply_symm_apply]
        exact Prod.ext rfl hU

/-- Non-dependent `Fin.cons` helper prepending a matrix `A₀` onto an `m`-tuple `Y`. -/
def consMatTuple {R : Type*} {m n : Nat}
    (A₀ : Matrix (Fin n) (Fin n) R) (Y : Fin m → Matrix (Fin n) (Fin n) R) :
    Fin (m + 1) → Matrix (Fin n) (Fin n) R :=
  Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) R) A₀ Y

/-- Exact `2 × 2` block decomposition of `matTupleKoszulBlock (k + 1) (consMatTuple 1 Y)`:
reindexing rows and columns by `consOneRowEquiv` and `consOneColEquiv` produces
`fromBlocks 1 (-matTupleKoszulBlock k Y) (matTupleKoszulBlock (k + 1) Y) 0`. -/
theorem matTupleKoszulBlock_cons_one_submatrix {R : Type*} [CommRing R] {m n : Nat} (k : Nat)
    (Y : Fin m → Matrix (Fin n) (Fin n) R) :
    (matTupleKoszulBlock (k + 1) (consMatTuple (1 : Matrix (Fin n) (Fin n) R) Y)).submatrix
        (consOneRowEquiv m n k) (consOneColEquiv m n k) =
      Matrix.fromBlocks (1 : Matrix (Fin n × ExtIdx m (k + 1)) (Fin n × ExtIdx m (k + 1)) R)
        (-matTupleKoszulBlock k Y) (matTupleKoszulBlock (k + 1) Y) 0 := by
  ext row col
  cases row with
  | inl r =>
    cases col with
    | inl c =>
      simp only [Matrix.submatrix_apply, matTupleKoszulBlock, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, consOneRowEquiv, consOneColEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
      rw [Fin.sum_univ_succ]
      have htail : ∑ s : Fin m,
          consMatTuple (1 : Matrix (Fin n) (Fin n) R) Y s.succ r.1 c.1 *
          wedgeCoeff R s.succ (liftExtNoZero c.2) (liftExtWithZero r.2) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        have hwc : wedgeCoeff R s.succ (liftExtNoZero c.2) (liftExtWithZero r.2) = 0 := by
          unfold wedgeCoeff
          simp only [ite_eq_right_iff]
          rintro ⟨_, hEq⟩
          exfalso
          have h0 : (0 : Fin (m + 1)) ∈ insert s.succ (liftExtNoZero c.2).1 := by
            rw [hEq]; exact zero_mem_liftExtWithZero r.2
          rcases Finset.mem_insert.mp h0 with h0s | h0c
          · exact Fin.succ_ne_zero s h0s.symm
          · exact zero_notMem_liftExtNoZero c.2 h0c
        rw [hwc, mul_zero]
      rw [htail, add_zero]
      change (1 : Matrix (Fin n) (Fin n) R) r.1 c.1 *
          wedgeCoeff R (0 : Fin (m + 1)) (liftExtNoZero c.2) (liftExtWithZero r.2) =
        if r = c then 1 else 0
      unfold wedgeCoeff
      have h0not : (0 : Fin (m + 1)) ∉ (liftExtNoZero c.2).1 := zero_notMem_liftExtNoZero c.2
      have hins_iff : insert (0 : Fin (m + 1)) (liftExtNoZero c.2).1 = (liftExtWithZero r.2).1 ↔
          c.2 = r.2 := by
        constructor
        · intro hEq
          apply Subtype.ext
          ext a
          have ha : a.succ ∈ insert (0 : Fin (m + 1)) (liftExtNoZero c.2).1 ↔
              a.succ ∈ (liftExtWithZero r.2).1 := by rw [hEq]
          simpa [liftExtNoZero, liftExtWithZero, Fin.succEmb] using ha
        · intro hEq; rw [hEq]; rfl
      by_cases hrc : r = c
      · subst hrc
        have hcond : (0 : Fin (m + 1)) ∉ (liftExtNoZero r.2).1 ∧
            insert (0 : Fin (m + 1)) (liftExtNoZero r.2).1 = (liftExtWithZero r.2).1 :=
          ⟨h0not, hins_iff.mpr rfl⟩
        simp [hcond, wedgeSign_zero_liftExtNoZero]
      · by_cases h2 : c.2 = r.2
        · have h1 : r.1 ≠ c.1 := fun h => hrc (Prod.ext h h2.symm)
          simp [Matrix.one_apply_ne h1, hrc]
        · have hcond : ¬((0 : Fin (m + 1)) ∉ (liftExtNoZero c.2).1 ∧
              insert (0 : Fin (m + 1)) (liftExtNoZero c.2).1 = (liftExtWithZero r.2).1) :=
            fun h => h2 (hins_iff.mp h.2)
          simp [hcond, hrc]
    | inr c =>
      simp only [Matrix.submatrix_apply, matTupleKoszulBlock, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, consOneRowEquiv, consOneColEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr]
      rw [Fin.sum_univ_succ]
      have h0wc : wedgeCoeff R (0 : Fin (m + 1)) (liftExtWithZero c.2) (liftExtWithZero r.2) = 0 := by
        unfold wedgeCoeff
        simp only [ite_eq_right_iff]
        rintro ⟨hnot, _⟩
        exact absurd (zero_mem_liftExtWithZero c.2) hnot
      rw [h0wc, mul_zero, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      change Y s r.1 c.1 * wedgeCoeff R s.succ (liftExtWithZero c.2) (liftExtWithZero r.2) =
        -(Y s r.1 c.1 * wedgeCoeff R s c.2 r.2)
      unfold wedgeCoeff
      have hnot_iff : s.succ ∉ (liftExtWithZero c.2).1 ↔ s ∉ c.2.1 := by
        simp [liftExtWithZero, Fin.succEmb]
      have hins_iff : insert s.succ (liftExtWithZero c.2).1 = (liftExtWithZero r.2).1 ↔
          insert s c.2.1 = r.2.1 := by
        constructor
        · intro hEq
          ext a
          have ha : a.succ ∈ insert s.succ (liftExtWithZero c.2).1 ↔
              a.succ ∈ (liftExtWithZero r.2).1 := by rw [hEq]
          simpa [liftExtWithZero, Fin.succEmb] using ha
        · intro hEq
          ext x
          by_cases hx0 : x = 0
          · subst hx0; simp [liftExtWithZero]
          · obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
            have ha : a ∈ insert s c.2.1 ↔ a ∈ r.2.1 := by rw [hEq]
            simpa [liftExtWithZero, Fin.succEmb] using ha
      by_cases hcond : s ∉ c.2.1 ∧ insert s c.2.1 = r.2.1
      · have hcond' : s.succ ∉ (liftExtWithZero c.2).1 ∧
            insert s.succ (liftExtWithZero c.2).1 = (liftExtWithZero r.2).1 :=
          ⟨hnot_iff.mpr hcond.1, hins_iff.mpr hcond.2⟩
        simp [hcond', hcond, wedgeSign_succ_liftExtWithZero]
      · have hcond' : ¬(s.succ ∉ (liftExtWithZero c.2).1 ∧
            insert s.succ (liftExtWithZero c.2).1 = (liftExtWithZero r.2).1) :=
          fun h => hcond ⟨hnot_iff.mp h.1, hins_iff.mp h.2⟩
        simp [hcond', hcond]
  | inr r =>
    cases col with
    | inl c =>
      simp only [Matrix.submatrix_apply, matTupleKoszulBlock, Matrix.fromBlocks_apply₂₁,
        consOneRowEquiv, consOneColEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      rw [Fin.sum_univ_succ]
      have h0wc : wedgeCoeff R (0 : Fin (m + 1)) (liftExtNoZero c.2) (liftExtNoZero r.2) = 0 := by
        unfold wedgeCoeff
        simp only [ite_eq_right_iff]
        rintro ⟨_, hEq⟩
        exfalso
        have h0 : (0 : Fin (m + 1)) ∈ (liftExtNoZero r.2).1 := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        exact zero_notMem_liftExtNoZero r.2 h0
      rw [h0wc, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      change Y s r.1 c.1 * wedgeCoeff R s.succ (liftExtNoZero c.2) (liftExtNoZero r.2) =
        Y s r.1 c.1 * wedgeCoeff R s c.2 r.2
      unfold wedgeCoeff
      have hnot_iff : s.succ ∉ (liftExtNoZero c.2).1 ↔ s ∉ c.2.1 := by
        simp [liftExtNoZero, Fin.succEmb]
      have hins_iff : insert s.succ (liftExtNoZero c.2).1 = (liftExtNoZero r.2).1 ↔
          insert s c.2.1 = r.2.1 := by
        constructor
        · intro hEq
          ext a
          have ha : a.succ ∈ insert s.succ (liftExtNoZero c.2).1 ↔
              a.succ ∈ (liftExtNoZero r.2).1 := by rw [hEq]
          simpa [liftExtNoZero, Fin.succEmb] using ha
        · intro hEq
          ext x
          by_cases hx0 : x = 0
          · subst hx0; simp [liftExtNoZero, Fin.succEmb, (Fin.succ_ne_zero s).symm]
          · obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
            have ha : a ∈ insert s c.2.1 ↔ a ∈ r.2.1 := by rw [hEq]
            simpa [liftExtNoZero, Fin.succEmb] using ha
      by_cases hcond : s ∉ c.2.1 ∧ insert s c.2.1 = r.2.1
      · have hcond' : s.succ ∉ (liftExtNoZero c.2).1 ∧
            insert s.succ (liftExtNoZero c.2).1 = (liftExtNoZero r.2).1 :=
          ⟨hnot_iff.mpr hcond.1, hins_iff.mpr hcond.2⟩
        simp [hcond', hcond, wedgeSign_succ_liftExtNoZero]
      · have hcond' : ¬(s.succ ∉ (liftExtNoZero c.2).1 ∧
            insert s.succ (liftExtNoZero c.2).1 = (liftExtNoZero r.2).1) :=
          fun h => hcond ⟨hnot_iff.mp h.1, hins_iff.mp h.2⟩
        simp [hcond', hcond]
    | inr c =>
      simp only [Matrix.submatrix_apply, matTupleKoszulBlock, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, consOneRowEquiv, consOneColEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hwc : wedgeCoeff R s (liftExtWithZero c.2) (liftExtNoZero r.2) = 0 := by
        unfold wedgeCoeff
        simp only [ite_eq_right_iff]
        rintro ⟨_, hEq⟩
        exfalso
        have h0 : (0 : Fin (m + 1)) ∈ (liftExtNoZero r.2).1 := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (zero_mem_liftExtWithZero c.2)
        exact zero_notMem_liftExtNoZero r.2 h0
      rw [hwc, mul_zero]

/-- Reindexing a matrix by equivalences on rows and columns preserves exact `Matrix.rank`. -/
theorem rank_submatrix_equiv {K I J I' J' : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (M : Matrix I J K) (eRow : I' ≃ I) (eCol : J' ≃ J) :
    (M.submatrix eRow eCol).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_submatrix_le M eRow eCol
  · have hback := Matrix.rank_submatrix_le (M.submatrix eRow eCol) eRow.symm eCol.symm
    have hid : (M.submatrix eRow eCol).submatrix eRow.symm eCol.symm = M := by
      ext i j; simp
    rwa [hid] at hback

/-- Exact rank of a block-diagonal matrix `Matrix.fromBlocks A 0 0 D` equals `A.rank + D.rank`. -/
theorem rank_fromBlocks_diag {K I₁ I₂ J₁ J₂ : Type*} [Field K]
    [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂]
    (A : Matrix I₁ J₁ K) (D : Matrix I₂ J₂ K) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  classical
  let eOut : (I₁ ⊕ I₂ → K) ≃ₗ[K] (I₁ → K) × (I₂ → K) :=
    { toFun := fun f => (f ∘ Sum.inl, f ∘ Sum.inr)
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun f => by ext x; cases x <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : Submodule.map eOut.toLinearMap
      (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin) =
      Submodule.prod (LinearMap.range A.mulVecLin) (LinearMap.range D.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, hw⟩
      have h1 : A.mulVec (x ∘ Sum.inl) = u := by
        have h := congrArg Prod.fst hw
        ext i
        have hi := congrFun h i
        simpa [eOut, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
      have h2 : D.mulVec (x ∘ Sum.inr) = v := by
        have h := congrArg Prod.snd hw
        ext i
        have hi := congrFun h i
        simpa [eOut, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
      exact ⟨⟨x ∘ Sum.inl, h1⟩, ⟨x ∘ Sum.inr, h2⟩⟩
    · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
      refine ⟨(Matrix.fromBlocks A 0 0 D).mulVec (Sum.elim x₁ x₂), ⟨Sum.elim x₁ x₂, rfl⟩, ?_⟩
      ext i
      · simp [eOut, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [eOut, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (Matrix.fromBlocks A 0 0 D).rank =
      Module.finrank K (Submodule.map eOut.toLinearMap
        (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin)) := by
    rw [Matrix.rank, LinearEquiv.finrank_map_eq]
  let eProd : (Submodule.prod (LinearMap.range A.mulVecLin) (LinearMap.range D.mulVecLin)) ≃ₗ[K]
      (LinearMap.range A.mulVecLin) × (LinearMap.range D.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [h1, hrange, LinearEquiv.finrank_eq eProd, Module.finrank_prod]
  rfl

/-- Multiplying on the left and right by matrices with explicit left/right inverses preserves
exact `Matrix.rank`. -/
theorem rank_mul_eq_of_inv {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {L Linv : Matrix I I K} {R Rinv : Matrix J J K}
    (hL : Linv * L = 1) (hR : R * Rinv = 1) (M : Matrix I J K) :
    (L * M * R).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)
  · have hback : M = Linv * (L * M * R) * Rinv := by
      calc
        M = (1 : Matrix I I K) * M * (1 : Matrix J J K) := by simp
        _ = (Linv * L) * M * (R * Rinv) := by rw [hL, hR]
        _ = Linv * (L * M * R) * Rinv := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    exact (Matrix.rank_mul_le_left (Linv * (L * M * R)) Rinv).trans
      (Matrix.rank_mul_le_right Linv (L * M * R))

/-- **Exact Schur Complement Rank Identity (`rank_koszulBlock_cons_one`):**
For any field `K`, any `m, n, k : Nat`, and any `m`-tuple `Y : Fin m → Matrix (Fin n) (Fin n) K`,
`(matTupleKoszulBlock (k + 1) (consMatTuple 1 Y)).rank =
  n * Nat.choose m (k + 1) + (commKoszulOp k Y).rank`. -/
theorem rank_koszulBlock_cons_one {K : Type*} [Field K] {m n : Nat} (k : Nat)
    (Y : Fin m → Matrix (Fin n) (Fin n) K) :
    (matTupleKoszulBlock (k + 1) (consMatTuple (1 : Matrix (Fin n) (Fin n) K) Y)).rank =
      n * Nat.choose m (k + 1) + (commKoszulOp k Y).rank := by
  classical
  have hsub := matTupleKoszulBlock_cons_one_submatrix (R := K) k Y
  set B := matTupleKoszulBlock k Y
  set C := matTupleKoszulBlock (k + 1) Y
  let I₁ := Fin n × ExtIdx m (k + 1)
  let I₂ := Fin n × ExtIdx m (k + 2)
  let J₂ := Fin n × ExtIdx m k
  have hrank_eq :
      (matTupleKoszulBlock (k + 1) (consMatTuple (1 : Matrix (Fin n) (Fin n) K) Y)).rank =
      (Matrix.fromBlocks (1 : Matrix I₁ I₁ K) (-B) C 0).rank := by
    rw [← hsub]
    exact (rank_submatrix_equiv _ _ _).symm
  rw [hrank_eq]
  let L : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) K := Matrix.fromBlocks (1 : Matrix I₁ I₁ K) 0 (-C) (1 : Matrix I₂ I₂ K)
  let Linv : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) K := Matrix.fromBlocks (1 : Matrix I₁ I₁ K) 0 C (1 : Matrix I₂ I₂ K)
  let R : Matrix (I₁ ⊕ J₂) (I₁ ⊕ J₂) K := Matrix.fromBlocks (1 : Matrix I₁ I₁ K) B 0 (1 : Matrix J₂ J₂ K)
  let Rinv : Matrix (I₁ ⊕ J₂) (I₁ ⊕ J₂) K := Matrix.fromBlocks (1 : Matrix I₁ I₁ K) (-B) 0 (1 : Matrix J₂ J₂ K)
  have hL : Linv * L = 1 := by
    simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hR : R * Rinv = 1 := by
    simp [R, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hdiag : L * Matrix.fromBlocks (1 : Matrix I₁ I₁ K) (-B) C 0 * R =
      Matrix.fromBlocks (1 : Matrix I₁ I₁ K) 0 0 (C * B) := by
    simp [L, R, Matrix.fromBlocks_multiply]
  rw [← rank_mul_eq_of_inv hL hR, hdiag, rank_fromBlocks_diag]
  have h1rank : (1 : Matrix I₁ I₁ K).rank = n * Nat.choose m (k + 1) := by
    rw [Matrix.rank_one]
    change Fintype.card (Fin n × ExtIdx m (k + 1)) = n * Nat.choose m (k + 1)
    rw [Fintype.card_prod, Fintype.card_fin, card_extIdx]
  rw [h1rank]
  rfl

/-- Linearity of `matTupleKoszulBlock` in the tuple `A` under addition. -/
theorem matTupleKoszulBlock_add {R : Type*} [CommRing R] {m n : Nat} (p : Nat)
    (A B : Fin m → Matrix (Fin n) (Fin n) R) :
    matTupleKoszulBlock p (A + B) = matTupleKoszulBlock p A + matTupleKoszulBlock p B := by
  ext row col
  simp only [matTupleKoszulBlock, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `matTupleKoszulBlock` in the tuple `A` under scalar multiplication. -/
theorem matTupleKoszulBlock_smul {R : Type*} [CommRing R] {m n : Nat} (p : Nat)
    (c : R) (A : Fin m → Matrix (Fin n) (Fin n) R) :
    matTupleKoszulBlock p (c • A) = c • matTupleKoszulBlock p A := by
  ext row col
  simp only [matTupleKoszulBlock, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- A single-slot tuple `Function.update 0 r₀ Z` satisfies `Φ_{k+1} ∘ Φ_k = 0` because
`L_{e_{r₀}} ∘ L_{e_{r₀}} = 0` (`r₀` cannot both belong to and avoid the intermediate subset). -/
theorem commKoszulOp_single_eq_zero {R : Type*} [CommRing R] {m n : Nat} (k : Nat)
    (r₀ : Fin m) (Z : Matrix (Fin n) (Fin n) R) :
    commKoszulOp k (Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z) = 0 := by
  ext ⟨i, U⟩ ⟨j, S⟩
  simp only [commKoszulOp, Matrix.mul_apply, matTupleKoszulBlock, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ⟨t, M⟩ _ => ?_
  have h1 : ∑ r : Fin m, Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z r i t *
      wedgeCoeff R r M U = Z i t * wedgeCoeff R r₀ M U := by
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne; simp [Function.update_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  have h2 : ∑ r : Fin m, Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z r t j *
      wedgeCoeff R r S M = Z t j * wedgeCoeff R r₀ S M := by
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne; simp [Function.update_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [h1, h2]
  by_cases hrM : r₀ ∈ M.1
  · have hw1 : wedgeCoeff R r₀ M U = 0 := by
      unfold wedgeCoeff; simp only [ite_eq_right_iff]; rintro ⟨hnot, _⟩; exact absurd hrM hnot
    rw [hw1, mul_zero, zero_mul]
  · have hw2 : wedgeCoeff R r₀ S M = 0 := by
      unfold wedgeCoeff; simp only [ite_eq_right_iff]; rintro ⟨_, hEq⟩
      exfalso; apply hrM; rw [← hEq]; exact Finset.mem_insert_self r₀ S.1
    rw [hw2, mul_zero, mul_zero]

/-- **Affine Linearity of `commKoszulOp` in Any Single Slot (`commKoszulOp_update_affine`):**
Fixing all slots of `Y` except `r₀`, the commutator-Koszul operator
`commKoszulOp k (Function.update Y r₀ Z)` decomposes as `C₀ + L(Z)` where `C₀` is independent of
`Z` and `L(Z)` is strictly linear in `Z` (in particular, substituting `Z = ∑ i, c i • W i` yields
`C₀ + ∑ i, c i • M i`). -/
theorem commKoszulOp_update_affine {R : Type*} [CommRing R] {m n q : Nat} (k : Nat)
    (Y : Fin m → Matrix (Fin n) (Fin n) R) (r₀ : Fin m)
    (W : Fin q → Matrix (Fin n) (Fin n) R) (c : Fin q → R) :
    let Y₀ := Function.update Y r₀ 0
    let C₀ := commKoszulOp k Y₀
    let M : Fin q → Matrix (Fin n × ExtIdx m (k + 2)) (Fin n × ExtIdx m k) R :=
      fun idx =>
        matTupleKoszulBlock (k + 1) Y₀ *
          matTupleKoszulBlock k (Function.update 0 r₀ (W idx)) +
        matTupleKoszulBlock (k + 1) (Function.update 0 r₀ (W idx)) *
          matTupleKoszulBlock k Y₀
    commKoszulOp k (Function.update Y r₀ (∑ idx : Fin q, c idx • W idx)) =
      C₀ + ∑ idx : Fin q, c idx • M idx := by
  intro Y₀ C₀ M
  set Z : Matrix (Fin n) (Fin n) R := ∑ idx : Fin q, c idx • W idx
  have hupd : Function.update Y r₀ Z =
      Y₀ + Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z := by
    funext r
    by_cases hr : r = r₀
    · subst hr; simp [Y₀]
    · simp [Y₀, Function.update_of_ne hr]
  have hlin_single : ∀ (p : Nat),
      matTupleKoszulBlock p (Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z) =
      ∑ idx : Fin q, c idx • matTupleKoszulBlock p (Function.update 0 r₀ (W idx)) := by
    intro p
    have hZ : Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ Z =
        ∑ idx : Fin q, c idx • Function.update (0 : Fin m → Matrix (Fin n) (Fin n) R) r₀ (W idx) := by
      funext r
      by_cases hr : r = r₀
      · subst hr; simp [Z]
      · simp [Function.update_of_ne hr]
    rw [hZ]
    have hsum_lin : ∀ (s : Finset (Fin q)) (f : Fin q → Fin m → Matrix (Fin n) (Fin n) R),
        matTupleKoszulBlock p (∑ idx ∈ s, f idx) = ∑ idx ∈ s, matTupleKoszulBlock p (f idx) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
          ext row col; simp [matTupleKoszulBlock]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, matTupleKoszulBlock_add, ih]
    rw [hsum_lin]
    refine Finset.sum_congr rfl fun idx _ => matTupleKoszulBlock_smul p (c idx) _
  unfold commKoszulOp
  rw [hupd, matTupleKoszulBlock_add, matTupleKoszulBlock_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add]
  have hquad : matTupleKoszulBlock (k + 1) (Function.update 0 r₀ Z) *
      matTupleKoszulBlock k (Function.update 0 r₀ Z) = 0 :=
    commKoszulOp_single_eq_zero k r₀ Z
  rw [hquad, add_zero, hlin_single k, hlin_single (k + 1), Matrix.mul_sum, Matrix.sum_mul,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp [M, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Left-multiplying every matrix in a tuple `A` by an invertible matrix `U` preserves the exact
rank of `matTupleKoszulBlock p A`. -/
theorem rank_koszulBlock_leftMul_unit {K : Type*} [Field K] {m n : Nat} (p : Nat)
    (U : Matrix (Fin n) (Fin n) K) (hU : IsUnit U.det)
    (A : Fin m → Matrix (Fin n) (Fin n) K) :
    (matTupleKoszulBlock p (fun r => U * A r)).rank = (matTupleKoszulBlock p A).rank := by
  classical
  let LU : Matrix (Fin n × ExtIdx m (p + 1)) (Fin n × ExtIdx m (p + 1)) K :=
    fun row col => if row.2 = col.2 then U row.1 col.1 else 0
  let LUinv : Matrix (Fin n × ExtIdx m (p + 1)) (Fin n × ExtIdx m (p + 1)) K :=
    fun row col => if row.2 = col.2 then U⁻¹ row.1 col.1 else 0
  have hLU : LUinv * LU = 1 := by
    ext ⟨i, T⟩ ⟨j, T'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [LU, LUinv]
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ a : Fin n, ∑ S : ExtIdx m (p + 1),
        (if T = S then U⁻¹ i a else 0) * (if S = T' then U a j else 0)) =
        if T = T' then (U⁻¹ * U) i j else 0 := by
      by_cases hT : T = T'
      · subst hT
        simp only [↓reduceIte, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single T]
        · simp
        · intro S _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ T) h
      · simp only [hT, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun S _ => ?_
        by_cases h1 : T = S
        · subst h1; simp [hT]
        · simp [h1]
    rw [hsplit, Matrix.nonsing_inv_mul U hU]
    by_cases hT : T = T'
    · subst hT; simp [Matrix.one_apply]
    · have hne : (i, T) ≠ (j, T') := fun h => hT (congrArg Prod.snd h)
      simp [hT, hne]
  have hfac : matTupleKoszulBlock p (fun r => U * A r) = LU * matTupleKoszulBlock p A := by
    ext ⟨i, T⟩ ⟨j, S⟩
    rw [Matrix.mul_apply]
    simp only [matTupleKoszulBlock, LU]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin n,
        (∑ T' : ExtIdx m (p + 1), (if T = T' then U i a else 0) *
          ∑ r : Fin m, A r a j * wedgeCoeff K r S T') =
        U i a * ∑ r : Fin m, A r a j * wedgeCoeff K r S T := by
      intro a
      rw [Finset.sum_eq_single T]
      · simp
      · intro T' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ T) h
    simp_rw [hinner]
    calc
      ∑ r : Fin m, (U * A r) i j * wedgeCoeff K r S T
          = ∑ r : Fin m, (∑ a : Fin n, U i a * A r a j) * wedgeCoeff K r S T := by
            refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_apply]
      _ = ∑ r : Fin m, ∑ a : Fin n, U i a * (A r a j * wedgeCoeff K r S T) := by
            refine Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin n, ∑ r : Fin m, U i a * (A r a j * wedgeCoeff K r S T) := Finset.sum_comm
      _ = ∑ a : Fin n, U i a * ∑ r : Fin m, A r a j * wedgeCoeff K r S T := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hfac]
  have h := rank_mul_eq_of_inv (R := (1 : Matrix _ _ K)) (Rinv := 1) hLU (mul_one 1)
    (matTupleKoszulBlock p A)
  simpa using h

/-- Permuting the `m` matrices of a tuple `A ∘ σ` (for `σ : Equiv.Perm (Fin m)`) preserves the
exact rank of `matTupleKoszulBlock p A`. -/
theorem rank_koszulBlock_reindex {K : Type*} [Field K] {m n : Nat} (p : Nat)
    (σ : Equiv.Perm (Fin m)) (A : Fin m → Matrix (Fin n) (Fin n) K) :
    (matTupleKoszulBlock p (A ∘ σ)).rank = (matTupleKoszulBlock p A).rank := by
  classical
  let mapExt : ∀ q : Nat, ExtIdx m q ≃ ExtIdx m q := fun q =>
    { toFun := fun S => ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
      invFun := fun S => ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
      left_inv := fun S => by
        apply Subtype.ext; ext x; simp
      right_inv := fun S => by
        apply Subtype.ext; ext x; simp }
  let invCount : Finset (Fin m) → Nat := fun S =>
    ((S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ σ ab.2 < σ ab.1)).card
  let permSign : Finset (Fin m) → K := fun S => if invCount S % 2 = 0 then 1 else -1
  have hpermSign_sq : ∀ S, permSign S * permSign S = 1 := fun S => by
    unfold permSign; split_ifs <;> ring
  have hinv_insert : ∀ (r : Fin m) (S : Finset (Fin m)), r ∉ S →
      invCount (insert r S) = invCount S +
        (S.filter (fun s => r < s ∧ σ s < σ r)).card +
        (S.filter (fun s => s < r ∧ σ r < σ s)).card := by
    intro r S hr
    unfold invCount
    let P : Fin m × Fin m → Prop := fun ab => ab.1 < ab.2 ∧ σ ab.2 < σ ab.1
    let A0 := (S ×ˢ S).filter P
    let A1 := (S.filter (fun s => r < s ∧ σ s < σ r)).image (fun s => (r, s))
    let A2 := (S.filter (fun s => s < r ∧ σ r < σ s)).image (fun s => (s, r))
    have hEq : ((insert r S) ×ˢ (insert r S)).filter P = A0 ∪ (A1 ∪ A2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, A0, A1, A2, P]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, hab, hσ⟩
        · exact absurd hab (lt_irrefl _)
        · right; left; exact ⟨b, ⟨hb, hab, hσ⟩, rfl⟩
        · right; right; exact ⟨a, ⟨ha, hab, hσ⟩, rfl⟩
        · left; exact ⟨⟨ha, hb⟩, hab, hσ⟩
      · rintro (⟨⟨ha, hb⟩, hab, hσ⟩ | ⟨s, ⟨hs, h1, h2⟩, hEq⟩ | ⟨s, ⟨hs, h1, h2⟩, hEq⟩)
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, hσ⟩
        · cases hEq; exact ⟨⟨Or.inl rfl, Or.inr hs⟩, h1, h2⟩
        · cases hEq; exact ⟨⟨Or.inr hs, Or.inl rfl⟩, h1, h2⟩
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨s2, hs2, hEq⟩
      have hr1 : r = s2 := (Prod.mk.inj hEq).1.symm
      exact hr (hr1 ▸ (Finset.mem_filter.mp hs2).1)
    have hd0 : Disjoint A0 (A1 ∪ A2) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx12
      have hxS := (Finset.mem_filter.mp hx0).1
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨s, _, rfl⟩
        exact hr (Finset.mem_product.mp hxS).1
      · rcases Finset.mem_image.mp hx2 with ⟨s, _, rfl⟩
        exact hr (Finset.mem_product.mp hxS).2
    rw [hEq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12]
    have hA1 : A1.card = (S.filter (fun s => r < s ∧ σ s < σ r)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hA2 : A2.card = (S.filter (fun s => s < r ∧ σ r < σ s)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    rw [hA1, hA2, add_assoc]
  have hpar_diff : ∀ (r : Fin m) (S : ExtIdx m p), r ∉ S.1 →
      permSign (insert r S.1) * wedgeSign K (σ r) (mapExt p S) =
        wedgeSign K r S * permSign S.1 := by
    intro r S hr
    have hfilter_map : ((mapExt p S).1.filter (fun x => x < σ r)).card =
        (S.1.filter (fun s => σ s < σ r)).card := by
      have hEq : (mapExt p S).1.filter (fun x => x < σ r) =
          (S.1.filter (fun s => σ s < σ r)).map σ.toEmbedding := by
        ext x
        simp only [mapExt, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨a, ⟨ha, hlt⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hlt⟩
      rw [hEq, Finset.card_map]
    let B00 := S.1.filter (fun s => s < r ∧ σ s < σ r)
    let B01 := S.1.filter (fun s => s < r ∧ σ r < σ s)
    let B10 := S.1.filter (fun s => r < s ∧ σ s < σ r)
    have hleft : (S.1.filter (fun s => s < r)).card = B00.card + B01.card := by
      have hU : S.1.filter (fun s => s < r) = B00 ∪ B01 := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, B00, B01]
        constructor
        · rintro ⟨hs, hsr⟩
          have hne : σ s ≠ σ r := fun h => hr (σ.injective h ▸ hs)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨hs, hsr, hlt⟩
          · right; exact ⟨hs, hsr, hgt⟩
        · rintro (⟨hs, hsr, _⟩ | ⟨hs, hsr, _⟩) <;> exact ⟨hs, hsr⟩
      have hd : Disjoint B00 B01 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      rw [hU, Finset.card_union_of_disjoint hd]
    have hright : (S.1.filter (fun s => σ s < σ r)).card = B00.card + B10.card := by
      have hU : S.1.filter (fun s => σ s < σ r) = B00 ∪ B10 := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, B00, B10]
        constructor
        · rintro ⟨hs, hσ⟩
          have hne : s ≠ r := fun h => hr (h ▸ hs)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨hs, hlt, hσ⟩
          · right; exact ⟨hs, hgt, hσ⟩
        · rintro (⟨hs, _, hσ⟩ | ⟨hs, _, hσ⟩) <;> exact ⟨hs, hσ⟩
      have hd : Disjoint B00 B10 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [hU, Finset.card_union_of_disjoint hd]
    have hinv := hinv_insert r S.1 hr
    unfold permSign wedgeSign wedgeSignInt
    rw [hfilter_map, hinv, hleft, hright]
    change (if (invCount S.1 + B10.card + B01.card) % 2 = 0 then (1 : K) else -1) *
        ((if (B00.card + B10.card) % 2 = 0 then (1 : Int) else -1 : Int) : K) =
      ((if (B00.card + B01.card) % 2 = 0 then (1 : Int) else -1 : Int) : K) *
        (if invCount S.1 % 2 = 0 then (1 : K) else -1)
    have h1' := Nat.mod_two_eq_zero_or_one (invCount S.1)
    have h2' := Nat.mod_two_eq_zero_or_one B00.card
    have h3' := Nat.mod_two_eq_zero_or_one B01.card
    have h4' := Nat.mod_two_eq_zero_or_one B10.card
    rcases h1' with h1v | h1v <;> rcases h2' with h2v | h2v <;>
      rcases h3' with h3v | h3v <;> rcases h4' with h4v | h4v <;>
      simp [Nat.add_mod, h1v, h2v, h3v, h4v]
  let eRow : Fin n × ExtIdx m (p + 1) ≃ Fin n × ExtIdx m (p + 1) :=
    Equiv.prodCongr (Equiv.refl (Fin n)) (mapExt (p + 1))
  let eCol : Fin n × ExtIdx m p ≃ Fin n × ExtIdx m p :=
    Equiv.prodCongr (Equiv.refl (Fin n)) (mapExt p)
  let DL : Matrix (Fin n × ExtIdx m (p + 1)) (Fin n × ExtIdx m (p + 1)) K :=
    Matrix.diagonal fun row => permSign row.2.1
  let DR : Matrix (Fin n × ExtIdx m p) (Fin n × ExtIdx m p) K :=
    Matrix.diagonal fun col => permSign col.2.1
  have hDL : DL * DL = 1 := by
    ext x y
    simp only [DL, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hpermSign_sq]
  have hDR : DR * DR = 1 := by
    ext x y
    simp only [DR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hpermSign_sq]
  have hconj :
      DL * (matTupleKoszulBlock p A).submatrix eRow eCol * DR = matTupleKoszulBlock p (A ∘ σ) := by
    ext ⟨i, T⟩ ⟨j, S⟩
    simp only [DL, DR, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
      matTupleKoszulBlock, Function.comp_apply, eRow, eCol, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold wedgeCoeff
    have hnot_iff : σ r ∉ (mapExt p S).1 ↔ r ∉ S.1 := by simp [mapExt]
    have hins_iff : insert (σ r) (mapExt p S).1 = (mapExt (p + 1) T).1 ↔ insert r S.1 = T.1 := by
      constructor
      · intro hEq
        ext a
        have ha : σ a ∈ insert (σ r) (mapExt p S).1 ↔ σ a ∈ (mapExt (p + 1) T).1 := by rw [hEq]
        simpa [mapExt] using ha
      · intro hEq
        ext x
        have hx : σ.symm x ∈ insert r S.1 ↔ σ.symm x ∈ T.1 := by rw [hEq]
        simpa [mapExt, Equiv.symm_apply_eq] using hx
    by_cases hcond : r ∉ S.1 ∧ insert r S.1 = T.1
    · have hcond' : σ r ∉ (mapExt p S).1 ∧ insert (σ r) (mapExt p S).1 = (mapExt (p + 1) T).1 :=
        ⟨hnot_iff.mpr hcond.1, hins_iff.mpr hcond.2⟩
      simp only [hcond', hcond]
      have hpar := hpar_diff r S hcond.1
      rw [hcond.2] at hpar
      calc
        permSign T.1 * (A (σ r) i j * wedgeSign K (σ r) (mapExt p S)) * permSign S.1
            = A (σ r) i j * (permSign T.1 * wedgeSign K (σ r) (mapExt p S)) * permSign S.1 := by ring
        _ = A (σ r) i j * (wedgeSign K r S * permSign S.1) * permSign S.1 := by rw [hpar]
        _ = A (σ r) i j * wedgeSign K r S * (permSign S.1 * permSign S.1) := by ring
        _ = A (σ r) i j * wedgeSign K r S := by rw [hpermSign_sq, mul_one]
    · have hcond' : ¬(σ r ∉ (mapExt p S).1 ∧ insert (σ r) (mapExt p S).1 = (mapExt (p + 1) T).1) :=
        fun h => hcond ⟨hnot_iff.mp h.1, hins_iff.mp h.2⟩
      simp only [hcond', hcond, ↓reduceIte]
      ring
  rw [← hconj, rank_mul_eq_of_inv hDL hDR, rank_submatrix_equiv]

/-- Block-diagonal direct sum of two `m`-tuples of square matrices of sizes `n₁` and `n₂`. -/
def directSumMatTuple {R : Type*} [Zero R] {m n₁ n₂ : Nat}
    (A : Fin m → Matrix (Fin n₁) (Fin n₁) R)
    (B : Fin m → Matrix (Fin n₂) (Fin n₂) R) :
    Fin m → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  fun r => (Matrix.fromBlocks (A r) 0 0 (B r)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Direct sum preserves `commKoszulOp` additivity of ranks:
`(commKoszulOp k (directSumMatTuple A B)).rank =
  (commKoszulOp k A).rank + (commKoszulOp k B).rank`. -/
theorem rank_commKoszulOp_directSum {K : Type*} [Field K] {m n₁ n₂ : Nat} (k : Nat)
    (A : Fin m → Matrix (Fin n₁) (Fin n₁) K)
    (B : Fin m → Matrix (Fin n₂) (Fin n₂) K) :
    (commKoszulOp k (directSumMatTuple A B)).rank =
      (commKoszulOp k A).rank + (commKoszulOp k B).rank := by
  classical
  let eIdx : ∀ q : Nat, (Fin n₁ × ExtIdx m q) ⊕ (Fin n₂ × ExtIdx m q) ≃
      Fin (n₁ + n₂) × ExtIdx m q := fun q =>
    { toFun := Sum.elim (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
                        (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
      invFun := fun p =>
        match finSumFinEquiv.symm p.1 with
        | Sum.inl i₁ => Sum.inl (i₁, p.2)
        | Sum.inr i₂ => Sum.inr (i₂, p.2)
      left_inv := fun x => by cases x with | inl p => simp | inr p => simp
      right_inv := fun p => by
        rcases p with ⟨i, S⟩
        dsimp only
        cases h : finSumFinEquiv.symm i with
        | inl i₁ =>
            have hi : finSumFinEquiv (Sum.inl i₁) = i := by rw [← h, Equiv.apply_symm_apply]
            exact Prod.ext hi rfl
        | inr i₂ =>
            have hi : finSumFinEquiv (Sum.inr i₂) = i := by rw [← h, Equiv.apply_symm_apply]
            exact Prod.ext hi rfl }
  have hblock : ∀ q : Nat,
      (matTupleKoszulBlock q (directSumMatTuple A B)).submatrix (eIdx (q + 1)) (eIdx q) =
      Matrix.fromBlocks (matTupleKoszulBlock q A) 0 0 (matTupleKoszulBlock q B) := by
    intro q
    ext row col
    cases row <;> cases col <;>
      simp [eIdx, matTupleKoszulBlock, directSumMatTuple, Matrix.submatrix_apply]
  have hprod :
      (commKoszulOp k (directSumMatTuple A B)).submatrix (eIdx (k + 2)) (eIdx k) =
      Matrix.fromBlocks (commKoszulOp k A) 0 0 (commKoszulOp k B) := by
    have hmul :
        (matTupleKoszulBlock (k + 1) (directSumMatTuple A B) *
          matTupleKoszulBlock k (directSumMatTuple A B)).submatrix (eIdx (k + 2)) (eIdx k) =
        (matTupleKoszulBlock (k + 1) (directSumMatTuple A B)).submatrix (eIdx (k + 2)) (eIdx (k + 1)) *
          (matTupleKoszulBlock k (directSumMatTuple A B)).submatrix (eIdx (k + 1)) (eIdx k) := by
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (eIdx (k + 1)) _).symm
    change (matTupleKoszulBlock (k + 1) (directSumMatTuple A B) *
      matTupleKoszulBlock k (directSumMatTuple A B)).submatrix (eIdx (k + 2)) (eIdx k) = _
    rw [hmul, hblock (k + 1), hblock k, Matrix.fromBlocks_multiply]
    simp [commKoszulOp]
  rw [← rank_submatrix_equiv _ (eIdx (k + 2)) (eIdx k), hprod, rank_fromBlocks_diag]

/-! ## Section 4: Sequential `m`-Step Commutator-Koszul Sparsification -/

/-- **Sequential `m`-Step Sparsification of the Commutator-Koszul Operator
(`exists_sparse_koszulTuple_of_commKoszul_rank`):**
Over any infinite field `K`, given any family `X : Fin d → Matrix (Fin n) (Fin n) K` spanning
`Matrix (Fin n) (Fin n) K` and any `m`-tuple `Z : Fin m → Matrix (Fin n) (Fin n) K` with
`t ≤ (commKoszulOp k Z).rank`, there exists a support `S : Finset (Fin d)` of cardinality
`S.card ≤ n + m * t` and an `(m + 1)`-tuple `A : Fin (m + 1) → Matrix (Fin n) (Fin n) K` such that:
1. Every matrix `A q` lies in `span {X i | i ∈ S}`; and
2. `n * Nat.choose m (k + 1) + t ≤ (matTupleKoszulBlock (k + 1) A).rank`. -/
theorem exists_sparse_koszulTuple_of_commKoszul_rank {K : Type*} [Field K] [Infinite K]
    {n d m k t : Nat}
    (X : Fin d → Matrix (Fin n) (Fin n) K)
    (hX_span : ∀ M : Matrix (Fin n) (Fin n) K, ∃ c : Fin d → K, ∑ i : Fin d, c i • X i = M)
    (Z : Fin m → Matrix (Fin n) (Fin n) K)
    (ht : t ≤ (commKoszulOp k Z).rank) :
    ∃ (S : Finset (Fin d)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) K),
      S.card ≤ n + m * t ∧
      (∀ q : Fin (m + 1), ∃ c : Fin d → K,
        (∀ i, i ∉ S → c i = 0) ∧ A q = ∑ i : Fin d, c i • X i) ∧
      n * Nat.choose m (k + 1) + t ≤ (matTupleKoszulBlock (k + 1) A).rank := by
  classical
  obtain ⟨S₀, c₀, hS₀_card, hS₀_supp, hA₀_det⟩ :=
    exists_sparse_invertible_in_basis X (hX_span 1)
  let A₀ : Matrix (Fin n) (Fin n) K := ∑ i : Fin d, c₀ i • X i
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hA₀_det
  let W : Fin d → Matrix (Fin n) (Fin n) K := fun i => A₀⁻¹ * X i
  have hW_span : ∀ M : Matrix (Fin n) (Fin n) K, ∃ c : Fin d → K, ∑ i : Fin d, c i • W i = M := by
    intro M
    obtain ⟨c, hc⟩ := hX_span (A₀ * M)
    refine ⟨c, ?_⟩
    calc
      ∑ i : Fin d, c i • W i
          = ∑ i : Fin d, A₀⁻¹ * (c i • X i) := by
            refine Finset.sum_congr rfl fun i _ => by simp [W]
      _ = A₀⁻¹ * (∑ i : Fin d, c i • X i) := (Matrix.mul_sum _ _ _).symm
      _ = A₀⁻¹ * (A₀ * M) := by rw [hc]
      _ = M := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A₀ hA₀_unit, one_mul]
  have hind : ∀ j : Nat, j ≤ m →
      ∃ (S : Finset (Fin d)) (Z' : Fin m → Matrix (Fin n) (Fin n) K),
        S.card ≤ j * t ∧
        (∀ r : Fin m, r.1 < j →
          ∃ c : Fin d → K, (∀ i, i ∉ S → c i = 0) ∧ Z' r = ∑ i : Fin d, c i • W i) ∧
        t ≤ (commKoszulOp k Z').rank := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨∅, Z, by simp, fun r hr => absurd hr (Nat.not_lt_zero _), ht⟩
    | succ j ih =>
        intro hjm
        obtain ⟨S_prev, Z_prev, hcard_prev, hspan_prev, hrank_prev⟩ := ih (Nat.le_of_succ_le hjm)
        let r₀ : Fin m := ⟨j, hjm⟩
        obtain ⟨c_orig, hc_orig⟩ := hW_span (Z_prev r₀)
        let Y₀ := Function.update Z_prev r₀ 0
        let C₀ := commKoszulOp k Y₀
        let M : Fin d → Matrix (Fin n × ExtIdx m (k + 2)) (Fin n × ExtIdx m k) K :=
          fun idx =>
            matTupleKoszulBlock (k + 1) Y₀ *
              matTupleKoszulBlock k (Function.update 0 r₀ (W idx)) +
            matTupleKoszulBlock (k + 1) (Function.update 0 r₀ (W idx)) *
              matTupleKoszulBlock k Y₀
        have haffine_orig :
            commKoszulOp k Z_prev = C₀ + ∑ idx : Fin d, c_orig idx • M idx := by
          have hupd : Function.update Z_prev r₀ (∑ idx : Fin d, c_orig idx • W idx) = Z_prev := by
            rw [hc_orig, Function.update_eq_self]
          have h := commKoszulOp_update_affine k Z_prev r₀ W c_orig
          dsimp only at h
          rw [hupd] at h
          exact h
        have hrank_aff : t ≤ (C₀ + ∑ idx : Fin d, c_orig idx • M idx).rank := by
          rwa [← haffine_orig]
        obtain ⟨S_new, c_new, hcard_new, hsupp_new, hrank_new⟩ :=
          exists_sparse_rank_ge_affine C₀ M ⟨c_orig, hrank_aff⟩
        let Z_next := Function.update Z_prev r₀ (∑ idx : Fin d, c_new idx • W idx)
        have haffine_new :
            commKoszulOp k Z_next = C₀ + ∑ idx : Fin d, c_new idx • M idx :=
          commKoszulOp_update_affine k Z_prev r₀ W c_new
        refine ⟨S_prev ∪ S_new, Z_next, ?_, ?_, ?_⟩
        · calc
            (S_prev ∪ S_new).card ≤ S_prev.card + S_new.card := Finset.card_union_le _ _
            _ ≤ j * t + t := Nat.add_le_add hcard_prev hcard_new
            _ = (j + 1) * t := by ring
        · intro r hr
          by_cases hEq : r = r₀
          · subst hEq
            refine ⟨c_new, fun i hi => hsupp_new i (fun h => hi (Finset.mem_union_right _ h)), ?_⟩
            simp [Z_next]
          · have hlt : r.1 < j := by
              have hne : r.1 ≠ j := fun h => hEq (Fin.ext h)
              omega
            obtain ⟨cr, hcr_supp, hcr_eq⟩ := hspan_prev r hlt
            refine ⟨cr, fun i hi => hcr_supp i (fun h => hi (Finset.mem_union_left _ h)), ?_⟩
            simp [Z_next, Function.update_of_ne hEq, hcr_eq]
        · rwa [haffine_new]
  obtain ⟨S_rest, Z', hcard_rest, hspan_rest, hrank_Z'⟩ := hind m (le_refl m)
  let S := S₀ ∪ S_rest
  let A : Fin (m + 1) → Matrix (Fin n) (Fin n) K :=
    fun q => A₀ * (consMatTuple (1 : Matrix (Fin n) (Fin n) K) Z' q)
  refine ⟨S, A, ?_, ?_, ?_⟩
  · calc
      S.card ≤ S₀.card + S_rest.card := Finset.card_union_le _ _
      _ ≤ n + m * t := Nat.add_le_add hS₀_card hcard_rest
  · intro q
    refine Fin.cases ?_ ?_ q
    · refine ⟨c₀, fun i hi => hS₀_supp i (fun h => hi (Finset.mem_union_left _ h)), ?_⟩
      simp [A, A₀, consMatTuple]
    · intro r
      obtain ⟨cr, hcr_supp, hcr_eq⟩ := hspan_rest r r.2
      refine ⟨cr, fun i hi => hcr_supp i (fun h => hi (Finset.mem_union_right _ h)), ?_⟩
      simp only [A, consMatTuple, Fin.cons_succ, hcr_eq, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [W, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₀ hA₀_unit]
  · have hrank_eq : (matTupleKoszulBlock (k + 1) A).rank =
        (matTupleKoszulBlock (k + 1) (consMatTuple (1 : Matrix (Fin n) (Fin n) K) Z')).rank :=
      rank_koszulBlock_leftMul_unit (k + 1) A₀ hA₀_unit _
    rw [hrank_eq, rank_koszulBlock_cons_one k Z']
    exact Nat.add_le_add_left hrank_Z' _

end PNP.LandsbergExactMatMulRankCore
