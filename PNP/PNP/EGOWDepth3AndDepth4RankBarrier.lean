/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGOWSimplePolyRankCeilingCore
import PNP.ShpilkaWigdersonDepth3CircuitCore
import PNP.GKKSFischerDepth3Chasm
import PNP.AgrawalVinayTavenasDepth4Chasm

/-!
# EGOW Rank Barriers for Depth-3 (`ΣΠΣ`), Depth-4 (`ΣΠΣΠ`), SPD/PSPD, and Non-Rank Separation

This module formalizes the circuit-complexity barriers of Efremenko, Garg, Oliveira, and
Wigderson (*ITCS 2018*, `doi:10.4230/LIPIcs.ITCS.2018.1`), Sections 5–6, together with an explicit
contrast separating non-subadditive algebraic distinguishers from all linear matrix-rank measures:

1. **Depth-3 `ΣΠΣ` Circuit Rank Barrier (`Section 1`):**
   - Formalizes the universal `O_d(r · n^{⌊d/2⌋})` rank ceiling for homogeneous `HomogSigmaPiSigma`
     circuits (`homogSigmaPiSigma_linear_rank_ceiling`, `homogSigmaPiSigma_linear_rank_ceiling_symbolic`)
     and unrestricted affine `SigmaPiSigma` circuits inside `degLe F n d`
     (`sigmaPiSigma_linear_rank_ceiling`, `sigmaPiSigma_linear_rank_ceiling_symbolic`).
   - Contrasts this ceiling against the unconditional `Ω_d(n^{d-1} / d)` generic size lower bound
     (`generic_homogSigmaPiSigma_lower_bound`) and proves tightness via Nisan–Wigderson's partial
     derivative measure (`pdDimEq`), bridging `ShpilkaWigdersonDepth3CircuitCore` (`esym` / Ben-Or).
2. **Shifted Partial Derivatives (`SPD` / `PSPD`) as Linear Matrix-Rank Measures (`Section 2`):**
   - Constructs the explicit matrix realization `spdLinearMeasure F N D k ℓ : LinearRankMeasure`
     and proves `(spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1` identically over every
     field `F`, alongside the projected SPD matrix measure `pspdLinearMeasure` (`pspdRank ≤ spdDim`).
   - Establishes the global shifted-PD upper bound `spdDim F k ℓ f ≤ C(N + k - 1, k) * C(N + ℓ, N)`
     via `listPDeriv_perm`, explicit witness gate lower bounds `C(N + ℓ, N) ≤ spdDim F k ℓ G_wit`,
     and the EGOW **Depth-4 `ΣΠΣΠ` Barrier** against GKKS/Tavenas `ΣΠ^{[a]}ΣΠ^{[t]}` circuits
     (`egow_spd_depth4_chasm_barrier`), contrasting with `AgrawalVinayDepth4Chasm` and
     `GKKSFischerDepth3Chasm`.
3. **Separation from Non-Rank Methods & Honest Open Frontier (`Section 3`):**
   - Proves that no `LinearRankMeasure` can approximate `3`-tensor rank within any constant factor
     (`linear_rank_cannot_approx_3tensor_rank`).
   - Constructs an explicit annihilating polynomial `D` for tensors of rank `≤ r` and defines the
     binary algebraic distinguisher `ν_D(T) := if D.eval (vec T) = 0 then 0 else n^2`, proving that
     `ν_D` vanishes on all low-rank tensors (`≤ r`), achieves `n^2` on a generic tensor `T₀`, and
     violates subadditivity (`¬ ∃ M : LinearRankMeasure, ∀ T, ν_D T = M.rank T`).
   - Packages the honest scope caveats (`rankBarriers_honest_open_scope`) separating proved rank
     ceilings from open unconditional lower bounds (`VP ≠ VNP`, super-linear `3`-tensor rank).
-/

namespace PNP.EGOWDepth3AndDepth4RankBarrier

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShiftedPartialDerivativesCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.AgrawalVinayDepth4Chasm
open PNP.GKKSFischerDepth3Chasm
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.EGOWSimplePolyRankCeilingCore

/-! ## Section 1: Depth-3 `ΣΠΣ` Linear-Rank Ceiling, Generic Bounds, and NW Tightness -/

/-- Exact evaluation map from `degLe F n M` to coefficient vectors indexed by `monosLE univ M`. -/
noncomputable def degLeCoeffEquiv (F : Type) [Field F] (n M : Nat) :
    degLe F n M ≃ₗ[F] (↥(monosLE (Finset.univ : Finset (Fin n)) M) → F) where
  toFun f μ := f.1.coeff μ.1
  map_add' f g := by ext μ; simp
  map_smul' c f := by ext μ; simp
  invFun v :=
    ⟨∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) M), MvPolynomial.monomial μ.1 (v μ),
      Submodule.sum_mem _ fun μ _ => monomial_mem_degLe (mem_monosLE.mp μ.2).2 (v μ)⟩
  left_inv f := by
    classical
    apply Subtype.ext
    dsimp only
    conv_rhs => rw [MvPolynomial.as_sum f.1]
    have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
        ∑ μ ∈ monosLE (Finset.univ : Finset (Fin n)) M,
          MvPolynomial.monomial μ (f.1.coeff μ) := by
      rw [← Finset.sum_subset (show f.1.support ⊆ monosLE (Finset.univ : Finset (Fin n)) M from
        fun μ hμ => mem_monosLE.mpr ⟨Finset.subset_univ _, (mem_degLe_iff.mp f.2) μ hμ⟩)]
      intro μ _ hnsupp
      simp [MvPolynomial.notMem_support_iff.mp hnsupp]
    rw [hsum_sub]
    exact Finset.sum_coe_sort (monosLE (Finset.univ : Finset (Fin n)) M)
      (fun μ => MvPolynomial.monomial μ (f.1.coeff μ))
  right_inv v := by
    classical
    ext μ
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne
      have hval : ν.1 ≠ μ.1 := fun h => hne (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hval]
    · intro hnot; exact absurd (Finset.mem_univ μ) hnot

/-- Helper building the polynomial `C a + ∑ i, C (v i) * X i` from `(a, v) : F × (Fin n → F)`. -/
noncomputable def affineLinVec {F : Type} [CommSemiring F] {n : Nat} (p : F × (Fin n → F)) :
    MvPolynomial (Fin n) F :=
  (LinearForm.mk p.1 p.2).toMvPoly

/-- Every `affineLinVec p` has total degree at most `1`. -/
theorem affineLinVec_totalDegree_le_one {F : Type} [CommSemiring F] {n : Nat}
    (p : F × (Fin n → F)) :
    (affineLinVec p).totalDegree ≤ 1 := by
  unfold affineLinVec LinearForm.toMvPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  calc (MvPolynomial.C (p.2 i) : MvPolynomial (Fin n) F).totalDegree +
        (MvPolynomial.X (R := F) i).totalDegree
      ≤ 0 + 1 := Nat.add_le_add (by simp) (by
        by_cases hnt : Nontrivial F
        · exact (MvPolynomial.totalDegree_X (R := F) i).le
        · have : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
          simp [Subsingleton.elim (MvPolynomial.X (R := F) i) 0])
    _ = 1 := by omega

/-- Standard `(n + 1)` affine linear-form generators `[1, X_0, ..., X_{n-1}]` in `F × (Fin n → F)`. -/
def affineBasisVec {F : Type} [Zero F] [One F] {n : Nat} :
    Fin (n + 1) → F × (Fin n → F)
  | ⟨0, _⟩ => (1, fun _ => 0)
  | ⟨i + 1, hi⟩ => (0, basisVec ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- `affineLinVec (affineBasisVec 0) = 1`. -/
theorem affineLinVec_basis_zero {F : Type} [CommSemiring F] {n : Nat} :
    affineLinVec (affineBasisVec (F := F) (n := n) 0) = 1 := by
  have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
  rw [h0]
  simp [affineLinVec, affineBasisVec, LinearForm.toMvPoly]

/-- `affineLinVec (affineBasisVec i.succ) = X i`. -/
theorem affineLinVec_basis_succ {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (i : Fin n) :
    affineLinVec (affineBasisVec (F := F) i.succ) = MvPolynomial.X i := by
  have hval : (Fin.succ i : Fin (n + 1)) = ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ := rfl
  rw [hval]
  simp only [affineLinVec, affineBasisVec, LinearForm.toMvPoly, map_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [basisVec]
  · intro j _ hji; simp [basisVec, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Multilinear product of `d` affine linear forms landing in `degLe F n d`. -/
noncomputable def affineProdMultilinear (F : Type) [Field F] (n d : Nat) :
    MultilinearMap F (fun _ : Fin d => (F × (Fin n → F))) (degLe F n d) where
  toFun u :=
    ⟨∏ j : Fin d, affineLinVec (u j), by
      rw [MvPolynomial.mem_restrictTotalDegree]
      calc (∏ j : Fin d, affineLinVec (u j)).totalDegree
          ≤ ∑ j : Fin d, (affineLinVec (u j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ => affineLinVec_totalDegree_le_one (u j)
        _ = d := by simp⟩
  map_update_add' u m₀ x y := by
    classical
    apply Subtype.ext
    have hlin : ∀ a b : F × (Fin n → F),
        affineLinVec (a + b) = affineLinVec a + affineLinVec b := by
      intro a b
      simp only [affineLinVec, LinearForm.toMvPoly, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        map_add, add_mul, Finset.sum_add_distrib]
      ring
    change (∏ j : Fin d, affineLinVec (Function.update u m₀ (x + y) j)) =
      (∏ j : Fin d, affineLinVec (Function.update u m₀ x j)) +
      (∏ j : Fin d, affineLinVec (Function.update u m₀ y j))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have h1 : (∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ (x + y) j)) =
        ∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ x j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have h2 : (∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ (x + y) j)) =
        ∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ y j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [Function.update_self, hlin]
    rw [← h1, ← h2]
    ring
  map_update_smul' u m₀ c x := by
    classical
    apply Subtype.ext
    have hlin : ∀ (s : F) (a : F × (Fin n → F)),
        affineLinVec (s • a) = s • affineLinVec a := by
      intro s a
      simp only [affineLinVec, LinearForm.toMvPoly, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, mul_add, Finset.mul_sum, mul_assoc]
    change (∏ j : Fin d, affineLinVec (Function.update u m₀ (c • x) j)) =
      c • (∏ j : Fin d, affineLinVec (Function.update u m₀ x j))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have h1 : (∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ (c • x) j)) =
        ∏ j ∈ Finset.univ.erase m₀, affineLinVec (Function.update u m₀ x j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [Function.update_self, hlin]
    rw [h1, smul_mul_assoc]

/-- **EGOW Homogeneous Depth-3 (`HomogSigmaPiSigma`) Rank Ceiling (`homogSigmaPiSigma_linear_rank_ceiling`):**
Over any field `F` with `Infinite F` or `r + 2 ≤ Fintype.card F`, every linear matrix-rank measure
`M` on `HomogPolySpace F n d` bounded by `r` on every product of `d` homogeneous linear forms
obeys `M.rank ⟨C.eval, C.eval_isHomogeneous⟩ ≤ 2 * r * (1 + ∑ s ∈ Icc 1 (d/2), C(d,s) * n^s)`
(`O_d(r · n^{⌊d/2⌋})`) for every `HomogSigmaPiSigma F n d` circuit `C`. -/
theorem homogSigmaPiSigma_linear_rank_ceiling {F : Type} {I J : Type*} [Field F] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (M : LinearRankMeasure F (HomogPolySpace F n d) I J)
    (hrank : ∀ L : Fin d → HomogLinearForm F n,
      M.rank ⟨∏ j : Fin d, (L j).toMvPoly, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have h := MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun j : Fin d => (L j).toMvPoly) (fun _ => 1) fun j _ => (L j).isHomogeneous_one
        simpa using h⟩ ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (C : HomogSigmaPiSigma F n d) :
    M.rank ⟨C.eval, by rw [MvPolynomial.mem_homogeneousSubmodule]; exact C.eval_isHomogeneous⟩ ≤
      2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  have hrank' : ∀ v : Fin d → (Fin n → F), M.rank (homogProdMultilinear F n d v) ≤ r := fun v =>
    hrank (fun j => HomogLinearForm.mk (v j))
  exact egow_homog_multilinear_rank_ceiling M hrank' hF _

/-- **Symbolic EGOW Homogeneous Depth-3 Rank Ceiling (`homogSigmaPiSigma_linear_rank_ceiling_symbolic`):**
Unconditional over **every** field `F` (including `F₂` and small finite fields) via
`AlgebraicClosure F` symbolic rank on products of `d` homogeneous linear forms. -/
theorem homogSigmaPiSigma_linear_rank_ceiling_symbolic {F : Type} {I J : Type*} [Field F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (M : LinearRankMeasure F (HomogPolySpace F n d) I J)
    (hrank_alg : ∀ v : Fin d → (Fin n → AlgebraicClosure F),
      (∑ μ : ↥(homogMonoSet n d),
        ((homogProdMultilinear (AlgebraicClosure F) n d v).1.coeff μ.1) •
          (M.mat ⟨MvPolynomial.monomial μ.1 (1 : F), by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩).map
              (algebraMap F (AlgebraicClosure F))).rank ≤ r)
    (f : HomogPolySpace F n d) :
    M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  let K := AlgebraicClosure F
  let monoElem : ↥(homogMonoSet n d) → HomogPolySpace F n d := fun μ =>
    ⟨MvPolynomial.monomial μ.1 (1 : F), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩
  let M_K : LinearRankMeasure K (HomogPolySpace K n d) I J :=
    { mat :=
        { toFun := fun g => ∑ μ : ↥(homogMonoSet n d),
            (g.1.coeff μ.1) • (M.mat (monoElem μ)).map (algebraMap F K)
          map_add' := fun X Y => by
            simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
              Finset.sum_add_distrib]
          map_smul' := fun c X => by
            simp only [Submodule.coe_smul_of_tower, MvPolynomial.coeff_smul, smul_eq_mul,
              RingHom.id_apply, mul_smul, Finset.smul_sum] } }
  have hbound := egow_homog_multilinear_rank_ceiling M_K hrank_alg (Or.inl inferInstance)
    ⟨MvPolynomial.map (algebraMap F K) f.1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩
  have hf_sum : f = ∑ μ : ↥(homogMonoSet n d), (f.1.coeff μ.1) • monoElem μ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [MvPolynomial.as_sum f.1]
    have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
        ∑ μ ∈ homogMonoSet n d, MvPolynomial.monomial μ (f.1.coeff μ) := by
      rw [← Finset.sum_subset (show f.1.support ⊆ homogMonoSet n d from
        fun μ hμ => mem_homogPolySpace_iff.mp f.2 μ hμ)]
      intro μ _ hnsupp
      simp [MvPolynomial.notMem_support_iff.mp hnsupp]
    rw [hsum_sub, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [monoElem, MvPolynomial.smul_monomial]
  have hmap_sum : ∀ (s : Finset ↥(homogMonoSet n d))
      (u : ↥(homogMonoSet n d) → Matrix I J F),
      (∑ μ ∈ s, u μ).map (algebraMap F K) = ∑ μ ∈ s, (u μ).map (algebraMap F K) := by
    intro s u; ext i j; simp [Matrix.sum_apply]
  have hmap_eq : M_K.mat ⟨MvPolynomial.map (algebraMap F K) f.1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩ =
      (M.mat f).map (algebraMap F K) := by
    change (∑ μ : ↥(homogMonoSet n d),
      ((MvPolynomial.map (algebraMap F K) f.1).coeff μ.1) •
        (M.mat (monoElem μ)).map (algebraMap F K)) = (M.mat f).map (algebraMap F K)
    conv_rhs => rw [hf_sum, map_sum]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ext i j
    simp [map_smul, MvPolynomial.coeff_map]
  have hrank_eq : M.rank f =
      M_K.rank ⟨MvPolynomial.map (algebraMap F K) f.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩ := by
    unfold LinearRankMeasure.rank
    rw [hmap_eq, rank_map_fieldHom]
  rw [hrank_eq]
  exact hbound

/-- **EGOW Non-Homogeneous Depth-3 (`SigmaPiSigma`) Rank Ceiling (`sigmaPiSigma_linear_rank_ceiling`):**
Over any field `F` with `Infinite F` or `r + 2 ≤ Fintype.card F`, every linear matrix-rank measure
`M` on `degLe F n d` bounded by `r` on products of `d` affine linear forms obeys
`M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * (n + 1) ^ s)` for every
`f ∈ degLe F n d` (hence for every `SigmaPiSigma F n` circuit of formal product degree `≤ d`). -/
theorem sigmaPiSigma_linear_rank_ceiling {F : Type} {I J : Type*} [Field F] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (M : LinearRankMeasure F (degLe F n d) I J)
    (hrank : ∀ v : Fin d → (F × (Fin n → F)), M.rank (affineProdMultilinear F n d v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (f : degLe F n d) :
    M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * (n + 1) ^ s) := by
  let hdec : DecidableEq F := Classical.decEq F
  have hmem : f ∈ Submodule.span F
      (Set.range fun e : Fin d → Fin (n + 1) =>
        (affineProdMultilinear F n d) (fun j => affineBasisVec (e j))) := by
    have hcoeff : f = ∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) d),
        (f.1.coeff μ.1) • (⟨MvPolynomial.monomial μ.1 (1 : F),
          monomial_mem_degLe (mem_monosLE.mp μ.2).2 1⟩ : degLe F n d) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [MvPolynomial.as_sum f.1]
      have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
          ∑ μ ∈ monosLE (Finset.univ : Finset (Fin n)) d,
            MvPolynomial.monomial μ (f.1.coeff μ) := by
        rw [← Finset.sum_subset (show f.1.support ⊆ monosLE (Finset.univ : Finset (Fin n)) d from
          fun μ hμ => mem_monosLE.mpr ⟨Finset.subset_univ _, (mem_degLe_iff.mp f.2) μ hμ⟩)]
        intro μ _ hnsupp
        simp [MvPolynomial.notMem_support_iff.mp hnsupp]
      rw [hsum_sub, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [MvPolynomial.smul_monomial]
    rw [hcoeff]
    refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
    have hdeg_le : μ.1.degree ≤ d := (mem_monosLE.mp μ.2).2
    obtain ⟨e', he'⟩ := exists_fin_prod_X_eq_monomial (F := F) (d := μ.1.degree) rfl
    let e : Fin d → Fin (n + 1) := fun j =>
      if hj : j.1 < μ.1.degree then (e' ⟨j.1, hj⟩).succ else 0
    refine Submodule.subset_span ⟨e, Subtype.ext ?_⟩
    dsimp [affineProdMultilinear]
    have hprod_split : (∏ j : Fin d, affineLinVec (affineBasisVec (e j))) =
        ∏ j : Fin d, (if hj : j.1 < μ.1.degree then MvPolynomial.X (e' ⟨j.1, hj⟩) else
          (1 : MvPolynomial (Fin n) F)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [e]
      split_ifs with hj
      · exact @affineLinVec_basis_succ F _ hdec n (e' ⟨j.1, hj⟩)
      · exact affineLinVec_basis_zero
    rw [hprod_split]
    let equivD : Fin μ.1.degree ⊕ Fin (d - μ.1.degree) ≃ Fin d :=
      Equiv.trans finSumFinEquiv (finCongr (by omega : μ.1.degree + (d - μ.1.degree) = d))
    have hrew : (∏ j : Fin d, if hj : j.1 < μ.1.degree then MvPolynomial.X (e' ⟨j.1, hj⟩) else
        (1 : MvPolynomial (Fin n) F)) =
        ∏ s : Fin μ.1.degree ⊕ Fin (d - μ.1.degree),
          match s with
          | Sum.inl a => MvPolynomial.X (e' a)
          | Sum.inr _ => (1 : MvPolynomial (Fin n) F) := by
      refine (Fintype.prod_equiv equivD
        (fun s => match s with
          | Sum.inl a => MvPolynomial.X (e' a)
          | Sum.inr _ => (1 : MvPolynomial (Fin n) F))
        (fun j => if hj : j.1 < μ.1.degree then MvPolynomial.X (e' ⟨j.1, hj⟩) else
          (1 : MvPolynomial (Fin n) F))
        fun s => ?_).symm
      cases s with
      | inl a =>
          have ha : (equivD (Sum.inl a)).1 < μ.1.degree := by simp [equivD]
          split_ifs
          rfl
      | inr b =>
          have hb : ¬ (equivD (Sum.inr b)).1 < μ.1.degree := by simp [equivD]
          split_ifs
          rfl
    rw [hrew, Fintype.prod_sum_type, Finset.prod_const_one, mul_one]
    exact he'
  exact @egow_multilinear_rank_ceiling F (F × (Fin n → F)) (degLe F n d) I J
    _ _ _ _ _ _ _ _ _ d (n + 1) r (affineProdMultilinear F n d) M affineBasisVec hrank hF f hmem

/-- Helper lemma extracting the `μ`-th monomial coefficient of a product of `d` homogeneous linear
forms `∏ j : Fin d, linFormVec (vs j)` as an explicit polynomial in `Fin d × Fin n` of degree
`≤ d`. -/
theorem coeff_prod_linearForms_eq_poly {F : Type} [Field F] (n d : Nat) (μ : Fin n →₀ Nat) :
    ∃ Q : MvPolynomial (Fin d × Fin n) F,
      Q.totalDegree ≤ d ∧
      ∀ vs : Fin d → (Fin n → F),
        (∏ j : Fin d, linFormVec (vs j)).coeff μ = Q.eval (fun p => vs p.1 p.2) := by
  classical
  refine ⟨∑ e : Fin d → Fin n,
      if (∑ j : Fin d, Finsupp.single (e j) 1) = μ then
        ∏ j : Fin d, MvPolynomial.X (j, e j)
      else 0, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun e _ => ?_
    split_ifs
    · calc (∏ j : Fin d, (MvPolynomial.X (j, e j) : MvPolynomial (Fin d × Fin n) F)).totalDegree
          ≤ ∑ _j : Fin d, (MvPolynomial.X (R := F) _).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ =>
            (MvPolynomial.totalDegree_X (R := F) _).le
        _ = d := by simp
    · simp
  · intro vs
    have hpow : (∏ j : Fin d, linFormVec (vs j)) =
        ∑ e : Fin d → Fin n,
          (∏ j : Fin d, vs j (e j)) •
            MvPolynomial.monomial (∑ j : Fin d, Finsupp.single (e j) 1) (1 : F) := by
      calc (∏ j : Fin d, linFormVec (vs j))
          = ∏ j : Fin d, ∑ i : Fin n, MvPolynomial.C (vs j i) * MvPolynomial.X i := rfl
        _ = ∑ e : Fin d → Fin n, ∏ j : Fin d, MvPolynomial.C (vs j (e j)) * MvPolynomial.X (e j) :=
              Fintype.prod_sum (fun j i => MvPolynomial.C (vs j i) * MvPolynomial.X i)
        _ = ∑ e : Fin d → Fin n,
              (∏ j : Fin d, vs j (e j)) •
                MvPolynomial.monomial (∑ j : Fin d, Finsupp.single (e j) 1) (1 : F) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.prod_mul_distrib, ← map_prod, ← MvPolynomial.smul_eq_C_mul]
              congr 1
              have hprodX : ∀ s : Finset (Fin d),
                  (∏ j ∈ s, (MvPolynomial.X (e j) : MvPolynomial (Fin n) F)) =
                    MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (e j) 1) (1 : F) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | insert j s hj ih =>
                    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
                      MvPolynomial.monomial_mul_monomial, one_mul]
              exact hprodX Finset.univ
    rw [hpow, MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with he
    · simp [map_prod, MvPolynomial.eval_X]
    · simp

private theorem list_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M]
    (gs : List α) (g : α → M) :
    (gs.map g).sum = ∑ k : Fin gs.length, g gs[k.1] := by
  induction gs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        List.getElem_cons_zero, Fin.val_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private theorem list_gates_sum_eq_padded {F : Type} [Field F] {n d r : Nat}
    (gs : List (HomogProdGate F n d)) (hCr : gs.length ≤ r)
    (c : Fin r → F) (ls : Fin r → Fin d → Fin n → F)
    (hc : ∀ t : Fin r, (ht : t.1 < gs.length) → c t = (gs[t.1]'ht).coeff)
    (hc0 : ∀ t : Fin r, ¬ t.1 < gs.length → c t = 0)
    (hls : ∀ (t : Fin r) (ht : t.1 < gs.length) (j : Fin d),
      ls t j = ((gs[t.1]'ht).factors j).coeffs) :
    (gs.map HomogProdGate.toMvPoly).sum =
      ∑ t : Fin r, MvPolynomial.C (c t) * ∏ j : Fin d, linFormVec (ls t j) := by
  rw [list_sum_eq_fin_sum]
  let ι : Fin gs.length ↪ Fin r :=
    ⟨fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hCr⟩, fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
  have hmatch : (∑ k : Fin gs.length, (gs[k.1]'k.2).toMvPoly) =
      ∑ k : Fin gs.length, MvPolynomial.C (c (ι k)) * ∏ j : Fin d, linFormVec (ls (ι k) j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (ι k).1 < gs.length := k.2
    rw [hc (ι k) hk]
    unfold HomogProdGate.toMvPoly
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hls (ι k) hk j]
    rfl
  rw [hmatch, ← Finset.sum_map Finset.univ ι
    (fun t : Fin r => MvPolynomial.C (c t) * ∏ j : Fin d, linFormVec (ls t j))]
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
  have hnt : ¬ t.1 < gs.length := fun hlt =>
    hnot (Finset.mem_map.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hc0 t hnt, map_zero, zero_mul]

/-- **Unconditional Generic `HomogSigmaPiSigma` Lower Bound (`generic_homogSigmaPiSigma_lower_bound`):**
Over **every** field `F` (finite or infinite), whenever `r * (d * n + 1) < Nat.choose (n + d - 1) d`,
there exists a homogeneous degree-`d` polynomial `f ∈ HomogPolySpace F n d` not computable by ANY
homogeneous depth-3 `ΣΠΣ` circuit `HomogSigmaPiSigma F n d` of top fan-in `≤ r`. -/
theorem generic_homogSigmaPiSigma_lower_bound (F : Type) [Field F] {n d r : Nat}
    (hgap : r * (d * n + 1) < Nat.choose (n + d - 1) d) :
    ∃ f ∈ HomogPolySpace F n d,
      ∀ C : HomogSigmaPiSigma F n d, C.size ≤ r → C.eval ≠ f := by
  classical
  let mN : Nat := Nat.choose (n + d - 1) d
  let eCod : ↥(homogMonoSet n d) ≃ Fin mN :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_homogMonoSet])
  by_cases hFin : Finite F
  · let : Fintype F := Fintype.ofFinite F
    let idxMap : ((Fin r → F) × (Fin r → Fin d → Fin n → F)) → HomogPolySpace F n d := fun p =>
      ⟨∑ t : Fin r, MvPolynomial.C (p.1 t) * ∏ j : Fin d, linFormVec (p.2 t j), by
        refine Submodule.sum_mem _ fun t _ => ?_
        have hhom : (∏ j : Fin d, linFormVec (p.2 t j)).IsHomogeneous d := by
          have h := MvPolynomial.IsHomogeneous.prod Finset.univ
            (fun j : Fin d => linFormVec (p.2 t j)) (fun _ => 1)
            fun j _ => (HomogLinearForm.mk (p.2 t j)).isHomogeneous_one
          simpa using h
        have hC : (MvPolynomial.C (p.1 t) : MvPolynomial (Fin n) F).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C _ _
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using hC.mul hhom⟩
    have hcard_dom : Fintype.card ((Fin r → F) × (Fin r → Fin d → Fin n → F)) =
        (Fintype.card F) ^ (r * (d * n + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    let hFinCod : Fintype ↥(HomogPolySpace F n d) :=
      Fintype.ofEquiv (↥(homogMonoSet n d) → F) (homogCoeffEquiv F n d).toEquiv.symm
    have hcard_cod : @Fintype.card ↥(HomogPolySpace F n d) hFinCod = (Fintype.card F) ^ mN := by
      rw [Fintype.card_congr (homogCoeffEquiv F n d).toEquiv, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, card_homogMonoSet]
    have hlt_q : 1 < Fintype.card F := Fintype.one_lt_card
    have hcard_lt : Fintype.card ((Fin r → F) × (Fin r → Fin d → Fin n → F)) <
        @Fintype.card ↥(HomogPolySpace F n d) hFinCod := by
      rw [hcard_dom, hcard_cod]
      exact pow_lt_pow_right₀ hlt_q hgap
    have hnot_surj : ¬ Function.Surjective idxMap := by
      intro hsurj
      have hle := @Fintype.card_le_of_surjective _ _ _ hFinCod idxMap hsurj
      omega
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨f, hf⟩ := hnot_surj
    refine ⟨f.1, f.2, fun C hCr hEq => ?_⟩
    let c : Fin r → F := fun t =>
      if ht : t.1 < C.gates.length then (C.gates[t.1]'ht).coeff else 0
    let ls : Fin r → Fin d → Fin n → F := fun t j =>
      if ht : t.1 < C.gates.length then ((C.gates[t.1]'ht).factors j).coeffs else fun _ => 0
    apply hf (c, ls)
    apply Subtype.ext
    dsimp [idxMap]
    rw [← hEq]
    unfold HomogSigmaPiSigma.size at hCr
    unfold HomogSigmaPiSigma.eval
    exact (list_gates_sum_eq_padded C.gates hCr c ls
      (fun t ht => by dsimp [c]; simp [ht])
      (fun t hnt => by dsimp [c]; simp [hnt])
      (fun t ht j => by dsimp [ls]; simp [ht])).symm
  · have hInf : Infinite F := not_finite_iff_infinite.mp hFin
    let eInner : (Fin 1 ⊕ (Fin d × Fin n)) ≃ Fin (d * n + 1) :=
      ((Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans finSumFinEquiv).trans
        (finCongr (by omega))
    let eDom : (Fin r × (Fin 1 ⊕ (Fin d × Fin n))) ≃ Fin (r * (d * n + 1)) :=
      (Equiv.prodCongr (Equiv.refl (Fin r)) eInner).trans finProdFinEquiv
    let Qμ : ↥(homogMonoSet n d) → MvPolynomial (Fin d × Fin n) F :=
      fun μ => (coeff_prod_linearForms_eq_poly n d μ.1).choose
    have hQ_spec : ∀ μ : ↥(homogMonoSet n d),
        (Qμ μ).totalDegree ≤ d ∧
        ∀ vs : Fin d → (Fin n → F),
          (∏ j : Fin d, linFormVec (vs j)).coeff μ.1 = (Qμ μ).eval (fun p => vs p.1 p.2) :=
      fun μ => (coeff_prod_linearForms_eq_poly n d μ.1).choose_spec
    let Φ : Fin mN → MvPolynomial (Fin (r * (d * n + 1))) F := fun j =>
      ∑ t : Fin r, MvPolynomial.X (eDom (t, Sum.inl 0)) *
        MvPolynomial.rename (fun p => eDom (t, Sum.inr p)) (Qμ (eCod.symm j))
    have hdegΦ : ∀ j : Fin mN, (Φ j).totalDegree ≤ d + 1 := by
      intro j
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X (eDom (t, Sum.inl 0)) :
          MvPolynomial (Fin (r * (d * n + 1))) F).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X (R := F) _).le
      have hren : (MvPolynomial.rename (fun p => eDom (t, Sum.inr p))
          (Qμ (eCod.symm j))).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (hQ_spec (eCod.symm j)).1
      omega
    obtain ⟨z, hz⟩ := @poly_map_misses_point F _ hInf (r * (d * n + 1)) mN (d + 1) hgap Φ hdegΦ
    let f : HomogPolySpace F n d := (homogCoeffEquiv F n d).symm (fun μ => z (eCod μ))
    refine ⟨f.1, f.2, fun C hCr hEq => ?_⟩
    let c : Fin r → F := fun t =>
      if ht : t.1 < C.gates.length then (C.gates[t.1]'ht).coeff else 0
    let ls : Fin r → Fin d → Fin n → F := fun t j =>
      if ht : t.1 < C.gates.length then ((C.gates[t.1]'ht).factors j).coeffs else fun _ => 0
    let w : Fin (r * (d * n + 1)) → F := fun idx =>
      match (eDom.symm idx).2 with
      | Sum.inl _ => c (eDom.symm idx).1
      | Sum.inr p => ls (eDom.symm idx).1 p.1 p.2
    apply hz w
    ext j
    have hj_eval : (Φ j).eval w = f.1.coeff (eCod.symm j).1 := by
      have hf_eq : f.1 = C.eval := hEq.symm
      rw [hf_eq]
      have hC_sum : C.eval =
          ∑ t : Fin r, MvPolynomial.C (c t) * ∏ k : Fin d, linFormVec (ls t k) := by
        unfold HomogSigmaPiSigma.size at hCr
        unfold HomogSigmaPiSigma.eval
        exact list_gates_sum_eq_padded C.gates hCr c ls
          (fun t ht => by dsimp [c]; simp [ht])
          (fun t hnt => by dsimp [c]; simp [hnt])
          (fun t ht k => by dsimp [ls]; simp [ht])
      rw [hC_sum, MvPolynomial.coeff_sum]
      dsimp only [Φ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, MvPolynomial.coeff_C_mul]
      congr 1
      · simp [w]
      · rw [(hQ_spec (eCod.symm j)).2 (ls t)]
        have harg : (fun p : Fin d × Fin n => ls t p.1 p.2) =
            (fun p : Fin d × Fin n => w (eDom (t, Sum.inr p))) := by
          ext p
          simp [w]
        rw [harg]
        rfl
    rw [hj_eval]
    have hcoeff : f.1.coeff (eCod.symm j).1 = (homogCoeffEquiv F n d f) (eCod.symm j) := rfl
    rw [hcoeff]
    dsimp only [f]
    rw [(homogCoeffEquiv F n d).apply_symm_apply]
    simp

/-- **Symbolic Affine Depth-3 `ΣΠΣ` Linear-Rank Ceiling (`sigmaPiSigma_linear_rank_ceiling_symbolic`):**
Extension of `sigmaPiSigma_linear_rank_ceiling` to **every** field `F` (including `F₂` and
small finite fields) via `AlgebraicClosure F` symbolic rank on products of `d` affine linear
forms: any `f ∈ degLe F n d` satisfies
`M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * (n + 1) ^ s)`. -/
theorem sigmaPiSigma_linear_rank_ceiling_symbolic {F : Type} {I J : Type*} [Field F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (M : LinearRankMeasure F (degLe F n d) I J)
    (hrank_alg : ∀ v : Fin d → (AlgebraicClosure F × (Fin n → AlgebraicClosure F)),
      (∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) d),
        ((affineProdMultilinear (AlgebraicClosure F) n d v).1.coeff μ.1) •
          (M.mat ⟨MvPolynomial.monomial μ.1 (1 : F),
            monomial_mem_degLe (mem_monosLE.mp μ.2).2 1⟩).map
              (algebraMap F (AlgebraicClosure F))).rank ≤ r)
    (f : degLe F n d) :
    M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * (n + 1) ^ s) := by
  let K := AlgebraicClosure F
  let monoElem : ↥(monosLE (Finset.univ : Finset (Fin n)) d) → degLe F n d := fun μ =>
    ⟨MvPolynomial.monomial μ.1 (1 : F), monomial_mem_degLe (mem_monosLE.mp μ.2).2 1⟩
  let M_K : LinearRankMeasure K (degLe K n d) I J :=
    { mat :=
        { toFun := fun g => ∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) d),
            (g.1.coeff μ.1) • (M.mat (monoElem μ)).map (algebraMap F K)
          map_add' := fun X Y => by
            simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
              Finset.sum_add_distrib]
          map_smul' := fun c X => by
            simp only [Submodule.coe_smul_of_tower, MvPolynomial.coeff_smul, smul_eq_mul,
              RingHom.id_apply, mul_smul, Finset.smul_sum] } }
  have hf_map_mem : MvPolynomial.map (algebraMap F K) f.1 ∈ degLe K n d := by
    rw [mem_degLe_iff]
    intro μ hμ
    exact (mem_degLe_iff.mp f.2) μ (MvPolynomial.support_map_subset (f := algebraMap F K) f.1 hμ)
  have hbound := sigmaPiSigma_linear_rank_ceiling M_K hrank_alg (Or.inl inferInstance)
    ⟨MvPolynomial.map (algebraMap F K) f.1, hf_map_mem⟩
  have hf_sum : f = ∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) d),
      (f.1.coeff μ.1) • monoElem μ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [MvPolynomial.as_sum f.1]
    have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
        ∑ μ ∈ monosLE (Finset.univ : Finset (Fin n)) d,
          MvPolynomial.monomial μ (f.1.coeff μ) := by
      rw [← Finset.sum_subset (show f.1.support ⊆ monosLE (Finset.univ : Finset (Fin n)) d from
        fun μ hμ => mem_monosLE.mpr ⟨Finset.subset_univ _, (mem_degLe_iff.mp f.2) μ hμ⟩)]
      intro μ _ hnsupp
      simp [MvPolynomial.notMem_support_iff.mp hnsupp]
    rw [hsum_sub, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [monoElem, MvPolynomial.smul_monomial]
  have hmap_mat : M_K.mat ⟨MvPolynomial.map (algebraMap F K) f.1, hf_map_mem⟩ =
      (M.mat f).map (algebraMap F K) := by
    have hleft : M_K.mat ⟨MvPolynomial.map (algebraMap F K) f.1, hf_map_mem⟩ =
        ∑ μ : ↥(monosLE (Finset.univ : Finset (Fin n)) d),
          (algebraMap F K (f.1.coeff μ.1)) • (M.mat (monoElem μ)).map (algebraMap F K) := by
      dsimp only [M_K]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.coeff_map]
    rw [hleft]
    conv_rhs => rw [hf_sum, map_sum]
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      LinearMap.map_smul, map_sum, map_mul]
  dsimp only [LinearRankMeasure.rank] at hbound ⊢
  rw [hmap_mat, rank_map_fieldHom] at hbound
  exact hbound

/-- **Nisan–Wigderson Sharpness for Homogeneous `ΣΠΣ` Circuits (`homogSigmaPiSigma_nw_tightness`):**
Over **every** field `F` (all characteristics), the bipartite symmetric polynomial
`bipartiteDiagSymPoly F m k` (degree `d = 2 * k`, `2 * m` variables) witnesses BOTH:
1. Partial-derivative rank `pdDimEq F k ≥ Nat.choose m k` (`pdDimEq_sharp_witness_ge`), and
2. Homogeneous depth-3 circuit size lower bound `Nat.choose m k ≤ C.size * Nat.choose (2 * k) k`
   for any `HomogSigmaPiSigma F (2 * m) (2 * k)` computing it, matching the EGOW
   `O_d(r · n^{⌊d/2⌋})` rank ceiling. -/
theorem homogSigmaPiSigma_nw_tightness (F : Type) [Field F] (m k : Nat) :
    let e := Fintype.equivFin (Fin m ⊕ Fin m)
    let N := Fintype.card (Fin m ⊕ Fin m)
    let P : MvPolynomial (Fin N) F := MvPolynomial.rename e (bipartiteDiagSymPoly F m k)
    Nat.choose m k ≤ pdDimEq F k P ∧
      ∀ C : HomogSigmaPiSigma F N (2 * k), C.eval = P →
        Nat.choose m k ≤ C.size * Nat.choose (2 * k) k := by
  intro e N P
  refine ⟨pdDimEq_sharp_witness_ge F m k, fun C hC => ?_⟩
  have h1 := pdDimEq_sharp_witness_ge F m k
  have h2 := homogSigmaPiSigma_pdDimEq_le F C k
  rw [hC] at h2
  exact h1.trans h2

/-- **Ben-Or `esym` Non-Homogeneous Contrast (`benOr_esym_vs_rank_ceiling`):**
Over every `CharZero` field `F`, `esym F n d` possesses an explicit non-homogeneous `SigmaPiSigma F n`
circuit `C` of quadratic Shpilka–Wigderson size `(n + 1)^2` and top fan-in `n + 1`, whose output
polynomial (of degree `≤ n`) obeys every EGOW `degLe F n n` linear-rank ceiling at top fan-in
`r = n + 1` (while `HomogSigmaPiSigma` circuits for symmetric/bipartite polynomials face exponential
`C(m, k) / C(2k, k)` lower bounds via `pdDimEq`). -/
theorem benOr_esym_vs_rank_ceiling (F : Type) [Field F] [CharZero F] [DecidableEq F]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (n d r : Nat) (M : LinearRankMeasure F (degLe F n n) I J)
    (hrank : ∀ v : Fin n → (F × (Fin n → F)), M.rank (affineProdMultilinear F n n v) ≤ r) :
    ∃ C : SigmaPiSigma F n,
      C.toMvPoly = esym F n d ∧
      C.size = n + 1 ∧
      sigmaPiSigmaTotalSize C = (n + 1) ^ 2 ∧
      C.HasProdDegreeBound n ∧
      ∃ hmem : C.toMvPoly ∈ degLe F n n,
        M.rank ⟨C.toMvPoly, hmem⟩ ≤
          2 * r * (1 + ∑ s ∈ Finset.Icc 1 (n / 2), Nat.choose n s * (n + 1) ^ s) := by
  obtain ⟨C, hpol, hsz, _, htot, _, hdeg, _⟩ := benOr_esym_complete_ub_charZero F n d
  have hbound : C.HasProdDegreeBound n := by
    have h1 := hasProdDegreeBound_formalDegree C
    rw [hdeg] at h1
    exact h1
  have htotDeg : C.toMvPoly.totalDegree ≤ n := by
    unfold Depth3SPS.toMvPoly
    have hlist_sum : ∀ gs : List (MvPolynomial (Fin n) F),
        (∀ p ∈ gs, p.totalDegree ≤ n) → gs.sum.totalDegree ≤ n := by
      intro gs hgs
      induction gs with
      | nil => simp
      | cons g tl ih =>
          simp only [List.sum_cons]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hgs g (by simp)) (ih fun p hp => hgs p (by simp [hp])))
    refine hlist_sum _ fun p hp => ?_
    rcases List.mem_map.mp hp with ⟨G, hG, rfl⟩
    unfold Depth3ProdGate.toMvPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_list_prod _).trans ?_
    rw [List.map_map]
    calc (G.factors.map fun L => L.toMvPoly.totalDegree).sum
        ≤ (G.factors.map fun _ => 1).sum := by
          clear hpol hsz htot hdeg
          induction G.factors with
          | nil => simp
          | cons L ls ih =>
              simp only [List.map_cons, List.sum_cons]
              have hL : L.toMvPoly.totalDegree ≤ 1 :=
                affineLinVec_totalDegree_le_one (L.const, L.coeffs)
              exact Nat.add_le_add hL ih
      _ = G.factors.length := by simp
      _ ≤ n := hbound G hG
  have hmem : C.toMvPoly ∈ degLe F n n := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr htotDeg
  have hInf : Infinite F := Infinite.of_injective (Nat.cast : Nat → F) Nat.cast_injective
  exact ⟨C, hpol, hsz, htot, hbound, hmem,
    sigmaPiSigma_linear_rank_ceiling M hrank (Or.inl hInf) ⟨C.toMvPoly, hmem⟩⟩

/-! ## Section 2: Shifted Partial Derivatives (`SPD` / `PSPD`) as Matrix-Rank Measures -/

/-- Every `k`-th formal partial derivative `tuplePDeriv w f` of `f ∈ degLe F N D` belongs to
`degLe F N (D - k)`. -/
theorem tuplePDeriv_mem_degLe_sub {F : Type} [Field F] {N : Nat} :
    ∀ {k D : Nat} {f : MvPolynomial (Fin N) F},
      f ∈ degLe F N D → ∀ w : Fin k → Fin N, tuplePDeriv w f ∈ degLe F N (D - k)
  | 0, D, f, hf, _ => by simpa using hf
  | k + 1, D, f, hf, w => by
      rw [tuplePDeriv_succ, show D - (k + 1) = (D - k) - 1 by omega]
      exact pderiv_mem_degLe_sub (w 0) (tuplePDeriv_mem_degLe_sub hf (fun j => w j.succ))

/-- For any `f ∈ degLe F N D`, the shifted partial-derivative space `spdSpace F k ℓ f` sits
inside `degLe F N (D - k + ℓ)`. -/
theorem spdSpace_le_degLe {F : Type} [Field F] {N D k ℓ : Nat} {f : MvPolynomial (Fin N) F}
    (hf : f ∈ degLe F N D) :
    spdSpace F k ℓ f ≤ degLe F N (D - k + ℓ) := by
  rw [spdSpace_eq_span, Submodule.span_le]
  rintro _ ⟨m, w, hm, rfl⟩
  have hm' : m ∈ degLe F N ℓ := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm
  have hw' : tuplePDeriv w f ∈ degLe F N (D - k) := tuplePDeriv_mem_degLe_sub hf w
  have hmul : m * tuplePDeriv w f ∈ degLe F N (ℓ + (D - k)) := mul_mem_degLe hm' hw'
  rwa [Nat.add_comm] at hmul

/-- Helper relating `A.mulVecLin` range to the span of matrix columns. -/
theorem range_mulVecLin_eq_span_col {F : Type} {I J : Type*} [Field F] [Fintype J]
    [DecidableEq J] (A : Matrix I J F) :
    LinearMap.range A.mulVecLin = Submodule.span F (Set.range A.col) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hmul : A.mulVecLin x = ∑ j : J, x j • A.col j := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j (1 : F), ?_⟩
    ext i
    simp [Matrix.mulVec_single, Matrix.col]

/-- **General Diagonal Witness Lower Bound (`rank_ge_of_diag_one`):**
If a matrix `A : Matrix I J F` contains a `|ι| × |ι|` identity submatrix indexed by maps
`r : ι → I` and `c : ι → J`, then `Fintype.card ι ≤ A.rank`. -/
theorem rank_ge_of_diag_one {F : Type} {I J ι : Type*} [Field F] [Fintype I] [Fintype J]
    [Fintype ι] [DecidableEq ι] [DecidableEq J] (A : Matrix I J F) (r : ι → I) (c : ι → J)
    (hdiag : ∀ a b : ι, A (r a) (c b) = if a = b then 1 else 0) :
    Fintype.card ι ≤ A.rank := by
  let v : ι → LinearMap.range A.mulVecLin := fun b =>
    ⟨A.col (c b), by
      rw [range_mulVecLin_eq_span_col]
      exact Submodule.subset_span ⟨c b, rfl⟩⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum a
    have hval := congrArg (fun x : LinearMap.range A.mulVecLin => x.1 (r a)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v, Matrix.col_apply] at hval
    have hrewrite : (∑ b : ι, α b * A (r a) (c b)) = α a := by
      have hsingle : ∀ b : ι, α b * A (r a) (c b) = if a = b then α a else 0 := by
        intro b
        rw [hdiag a b]
        split_ifs with hab
        · subst hab; ring
        · simp
      simp_rw [hsingle]
      simp
    rwa [hrewrite] at hval
  exact hli.fintype_card_le_finrank

/-- **Shifted Partial Derivatives (`SPD`) as a `LinearRankMeasure`:**
For any fixed degree bound `D`, variable count `N`, derivative order `k`, and shift degree `ℓ`,
`spdLinearMeasure F N D k ℓ` assigns to every `f ∈ degLe F N D` the coefficient matrix of all
monomial-shifted derivatives `{ x^ν · ∂_w f | deg ν ≤ ℓ, w : Fin k → Fin N }` in the monomial
basis `monosLE univ (D - k + ℓ)`. -/
noncomputable def spdLinearMeasure (F : Type) [Field F] (N D k ℓ : Nat) :
    LinearRankMeasure F (degLe F N D)
      ↥(monosLE (Finset.univ : Finset (Fin N)) (D - k + ℓ))
      (↥(monosLE (Finset.univ : Finset (Fin N)) ℓ) × (Fin k → Fin N)) where
  mat :=
    { toFun := fun f => Matrix.of fun μ p =>
        (MvPolynomial.monomial p.1.1 (1 : F) * tuplePDeriv p.2 f.1).coeff μ.1
      map_add' := fun f g => by
        ext μ p
        simp [tuplePDeriv_add, mul_add]
      map_smul' := fun c f => by
        ext μ p
        simp [tuplePDeriv_smul] }

/-- **Exact Matrix-Rank Identity (`spdLinearMeasure_rank_eq`):**
Over **every** field `F`, the matrix rank of `spdLinearMeasure F N D k ℓ` equals `spdDim F k ℓ f.1`
identically for all `f ∈ degLe F N D`. -/
theorem spdLinearMeasure_rank_eq (F : Type) [Field F] (N D k ℓ : Nat) (f : degLe F N D) :
    (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 := by
  classical
  let V := degLe F N (D - k + ℓ)
  let I := ↥(monosLE (Finset.univ : Finset (Fin N)) (D - k + ℓ))
  let J := ↥(monosLE (Finset.univ : Finset (Fin N)) ℓ) × (Fin k → Fin N)
  let Teq : V ≃ₗ[F] (I → F) := degLeCoeffEquiv F N (D - k + ℓ)
  let A : Matrix I J F := (spdLinearMeasure F N D k ℓ).mat f
  let colGen : J → V := fun p =>
    ⟨MvPolynomial.monomial p.1.1 (1 : F) * tuplePDeriv p.2 f.1, by
      have hm : MvPolynomial.monomial p.1.1 (1 : F) ∈ degLe F N ℓ :=
        monomial_mem_degLe (mem_monosLE.mp p.1.2).2 1
      have hw : tuplePDeriv p.2 f.1 ∈ degLe F N (D - k) :=
        tuplePDeriv_mem_degLe_sub f.2 p.2
      have hmul := mul_mem_degLe hm hw
      rwa [Nat.add_comm] at hmul⟩
  let Ssub : Submodule F V := (spdSpace F k ℓ f.1).comap V.subtype
  have hSsub_span : Ssub = Submodule.span F (Set.range colGen) := by
    apply le_antisymm
    · intro g hg
      have hg_spd : g.1 ∈ spdSpace F k ℓ f.1 := hg
      have hsub_gen : spdSpace F k ℓ f.1 ≤
          (Submodule.span F (Set.range colGen)).map V.subtype := by
        rw [spdSpace_eq_span, Submodule.span_le]
        rintro _ ⟨m, w, hm, rfl⟩
        have hm_sum : m = ∑ ν : ↥(monosLE (Finset.univ : Finset (Fin N)) ℓ),
            (m.coeff ν.1) • MvPolynomial.monomial ν.1 (1 : F) := by
          conv_lhs => rw [MvPolynomial.as_sum m]
          have hsub : m.support ⊆ monosLE (Finset.univ : Finset (Fin N)) ℓ := fun ν hν =>
            mem_monosLE.mpr ⟨Finset.subset_univ _,
              ((mem_degLe_iff.mp ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm)) ν hν)⟩
          rw [Finset.sum_subset hsub (fun ν _ hns => by
            simp [MvPolynomial.notMem_support_iff.mp hns])]
          rw [← Finset.sum_coe_sort (monosLE (Finset.univ : Finset (Fin N)) ℓ)
            (fun ν => MvPolynomial.monomial ν (m.coeff ν))]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp [MvPolynomial.smul_monomial]
        rw [hm_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun ν _ => ?_
        rw [smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        exact ⟨colGen (ν, w), Submodule.subset_span ⟨(ν, w), rfl⟩, rfl⟩
      obtain ⟨g', hg', hval⟩ := hsub_gen hg_spd
      have heq : g' = g := Subtype.ext hval
      exact heq ▸ hg'
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      change (colGen p).1 ∈ spdSpace F k ℓ f.1
      refine mul_tuplePDeriv_mem_spdSpace ?_ p.2 f.1
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (monomial_mem_degLe (mem_monosLE.mp p.1.2).2 (1 : F))
  have hmap_sub : Ssub.map V.subtype = spdSpace F k ℓ f.1 := by
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.mpr (spdSpace_le_degLe f.2)
  have hfin1 : Module.finrank F Ssub = spdDim F k ℓ f.1 := by
    rw [← Submodule.finrank_map_subtype_eq V Ssub, hmap_sub]
    rfl
  have hfin2 : Module.finrank F (Ssub.map Teq.toLinearMap) = Module.finrank F Ssub :=
    LinearEquiv.finrank_map_eq Teq Ssub
  have hmap_Teq : Ssub.map Teq.toLinearMap = LinearMap.range A.mulVecLin := by
    rw [hSsub_span, Submodule.map_span, range_mulVecLin_eq_span_col]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      ext μ
      rfl
    · rintro ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      ext μ
      rfl
  dsimp only [LinearRankMeasure.rank, A]
  rw [Matrix.rank, ← hmap_Teq, hfin2, hfin1]

/-- Degree of a finite sum of `Finsupp`s equals the sum of their degrees. -/
theorem finsupp_sum_degree {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → (α →₀ Nat)) :
    (∑ i ∈ s, g i).degree = ∑ i ∈ s, (g i).degree :=
  map_sum Finsupp.degree g s

/-- Finite index set of squarefree (multilinear) subsets `S ⊆ Fin N` of size at most `M`, used
for Projected Shifted Partial Derivatives (`PSPD`, KSS 2014 / EGOW Section 6). -/
noncomputable abbrev pspdRowIdx (N M : Nat) : Type :=
  ↥((Finset.univ : Finset (Fin N)).powerset.filter fun S : Finset (Fin N) => S.card ≤ M)

/-- Embedding from multilinear indices `pspdRowIdx N (D - k + ℓ)` to all monomials
`monosLE univ (D - k + ℓ)` via `S ↦ subsetMono S`. -/
noncomputable def pspdToSpdRow {N M : Nat} (S : pspdRowIdx N M) :
    ↥(monosLE (Finset.univ : Finset (Fin N)) M) :=
  ⟨subsetMono S.1, mem_monosLE.mpr ⟨Finset.subset_univ _, by
    unfold subsetMono
    rw [finsupp_sum_degree]
    simp_rw [Finsupp.degree_single]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.mem_filter.mp S.2).2⟩⟩

/-- **Projected Shifted Partial Derivatives (`PSPD`) as a `LinearRankMeasure`:**
Restricts rows of `spdLinearMeasure F N D k ℓ` to multilinear monomials `subsetMono S` with
`|S| ≤ D - k + ℓ`. -/
noncomputable def pspdLinearMeasure (F : Type) [Field F] (N D k ℓ : Nat) :
    LinearRankMeasure F (degLe F N D)
      (pspdRowIdx N (D - k + ℓ))
      (↥(monosLE (Finset.univ : Finset (Fin N)) ℓ) × (Fin k → Fin N)) where
  mat :=
    { toFun := fun f => ((spdLinearMeasure F N D k ℓ).mat f).submatrix pspdToSpdRow id
      map_add' := fun f g => by
        ext S p
        simp
      map_smul' := fun c f => by
        ext S p
        simp }

/-- **PSPD Rank Is Always Bounded by SPD Dimension (`pspdLinearMeasure_rank_le_spdDim`):**
Projecting rows onto multilinear monomials can only decrease matrix rank, so
`(pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1` for every `f ∈ degLe F N D`. -/
theorem pspdLinearMeasure_rank_le_spdDim (F : Type) [Field F] (N D k ℓ : Nat)
    (f : degLe F N D) :
    (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1 := by
  classical
  let I := ↥(monosLE (Finset.univ : Finset (Fin N)) (D - k + ℓ))
  let R := pspdRowIdx N (D - k + ℓ)
  let A := (spdLinearMeasure F N D k ℓ).mat f
  let B := (pspdLinearMeasure F N D k ℓ).mat f
  let proj : (I → F) →ₗ[F] (R → F) :=
    { toFun := fun v r => v (pspdToSpdRow r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : B.mulVecLin = proj.comp A.mulVecLin := by
    ext x r
    simp [Matrix.mulVec, dotProduct, proj, B, A, pspdLinearMeasure]
  have hrange : LinearMap.range B.mulVecLin = (LinearMap.range A.mulVecLin).map proj := by
    rw [hcomp, LinearMap.range_comp]
  have hle : Module.finrank F (LinearMap.range B.mulVecLin) ≤
      Module.finrank F (LinearMap.range A.mulVecLin) := by
    rw [hrange]
    exact Submodule.finrank_map_le proj (LinearMap.range A.mulVecLin)
  rw [← spdLinearMeasure_rank_eq F N D k ℓ f]
  exact hle

/-- Helper converting a variable tuple `w : Fin k → Fin N` to its unordered exponent vector
`∑ j, single (w j) 1`. -/
noncomputable def monoOfTuple {N k : Nat} (w : Fin k → Fin N) : Fin N →₀ Nat :=
  ∑ j : Fin k, Finsupp.single (w j) 1

/-- `monoOfTuple w` lies in `homogMonoSet N k`. -/
theorem monoOfTuple_mem_homogMonoSet {N k : Nat} (w : Fin k → Fin N) :
    monoOfTuple w ∈ homogMonoSet N k := by
  rw [mem_homogMonoSet]
  unfold monoOfTuple
  rw [finsupp_sum_degree]
  simp [Finsupp.degree_single]

/-- Each entry `(monoOfTuple w) i` counts occurrences of `i` in `List.ofFn w`. -/
theorem monoOfTuple_apply_eq_count {N : Nat} :
    ∀ {k : Nat} (w : Fin k → Fin N) (i : Fin N),
      (monoOfTuple w) i = (List.ofFn w).count i
  | 0, w, i => by simp [monoOfTuple]
  | k + 1, w, i => by
      rw [monoOfTuple, Fin.sum_univ_succ, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, List.ofFn_succ, List.count_cons,
        ← monoOfTuple_apply_eq_count (fun j => w j.succ) i, monoOfTuple]
      simp only [beq_iff_eq]
      by_cases h : w 0 = i
      · subst h; simp; omega
      · simp [h]

/-- `listPDeriv (List.ofFn w) f = tuplePDeriv w f`. -/
theorem listPDeriv_ofFn_eq_tuplePDeriv {F : Type} [CommSemiring F] {N : Nat} :
    ∀ {k : Nat} (w : Fin k → Fin N) (f : MvPolynomial (Fin N) F),
      listPDeriv (List.ofFn w) f = tuplePDeriv w f
  | 0, w, f => by simp [listPDeriv, tuplePDeriv]
  | k + 1, w, f => by
      rw [List.ofFn_succ, listPDeriv, List.foldr_cons]
      change MvPolynomial.pderiv (w 0) (listPDeriv (List.ofFn (fun j => w j.succ)) f) = _
      rw [listPDeriv_ofFn_eq_tuplePDeriv (fun j => w j.succ) f, tuplePDeriv_succ]

/-- Tuples with equal `monoOfTuple` yield identical `tuplePDeriv`. -/
theorem tuplePDeriv_eq_of_monoOfTuple_eq {F : Type} [CommSemiring F] {N k : Nat}
    {w₁ w₂ : Fin k → Fin N} (h : monoOfTuple w₁ = monoOfTuple w₂)
    (f : MvPolynomial (Fin N) F) :
    tuplePDeriv w₁ f = tuplePDeriv w₂ f := by
  have hperm : (List.ofFn w₁).Perm (List.ofFn w₂) := by
    rw [List.perm_iff_count]
    intro i
    rw [← monoOfTuple_apply_eq_count w₁ i, ← monoOfTuple_apply_eq_count w₂ i, h]
  rw [← listPDeriv_ofFn_eq_tuplePDeriv w₁ f, ← listPDeriv_ofFn_eq_tuplePDeriv w₂ f]
  exact listPDeriv_perm hperm f

/-- **Global `SPD` Dimension Ceiling (`spdDim_le_degLe` & `spdDim_le_choose_choose`):**
1. For any `f ∈ degLe F N D`, `spdDim F k ℓ f ≤ Nat.choose (N + (D - k + ℓ)) N`;
2. For **every** `f` (arbitrary degree), unordered derivative commutativity gives
   `spdDim F k ℓ f ≤ Nat.choose (N + ℓ) N * Nat.choose (N + k - 1) k`. -/
theorem spdDim_le_degLe {F : Type} [Field F] {N D k ℓ : Nat} {f : MvPolynomial (Fin N) F}
    (hf : f ∈ degLe F N D) :
    spdDim F k ℓ f ≤ Nat.choose (N + (D - k + ℓ)) N :=
  (Submodule.finrank_mono (spdSpace_le_degLe hf)).trans (finrank_degLe_le F N (D - k + ℓ))

/-- **Global Unordered Generator Bound for `SPD` (`spdDim_le_choose_choose`):**
Regardless of `deg f`, commutativity of partial derivatives yields
`spdDim F k ℓ f ≤ Nat.choose (N + ℓ) N * Nat.choose (N + k - 1) k`. -/
theorem spdDim_le_choose_choose (F : Type) [Field F] (N k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) :
    spdDim F k ℓ f ≤ Nat.choose (N + ℓ) N * Nat.choose (N + k - 1) k := by
  classical
  let derivOfMono : ↥(homogMonoSet N k) → MvPolynomial (Fin N) F := fun μ =>
    if h : ∃ w : Fin k → Fin N, monoOfTuple w = μ.1 then tuplePDeriv h.choose f else 0
  let gens : Finset (MvPolynomial (Fin N) F) :=
    (monosLE (Finset.univ : Finset (Fin N)) ℓ ×ˢ homogMonoSet N k).attach.image
      fun p => MvPolynomial.monomial p.1.1 (1 : F) *
        derivOfMono ⟨p.1.2, (Finset.mem_product.mp p.2).2⟩
  have hle : spdSpace F k ℓ f ≤ Submodule.span F (gens : Set (MvPolynomial (Fin N) F)) := by
    rw [spdSpace_eq_span, Submodule.span_le]
    rintro _ ⟨m, w, hm, rfl⟩
    have hm_sum : m = ∑ ν : ↥(monosLE (Finset.univ : Finset (Fin N)) ℓ),
        (m.coeff ν.1) • MvPolynomial.monomial ν.1 (1 : F) := by
      conv_lhs => rw [MvPolynomial.as_sum m]
      have hsub : m.support ⊆ monosLE (Finset.univ : Finset (Fin N)) ℓ := fun ν hν =>
        mem_monosLE.mpr ⟨Finset.subset_univ _,
          ((mem_degLe_iff.mp ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm)) ν hν)⟩
      rw [Finset.sum_subset hsub (fun ν _ hns => by
        simp [MvPolynomial.notMem_support_iff.mp hns])]
      rw [← Finset.sum_coe_sort (monosLE (Finset.univ : Finset (Fin N)) ℓ)
        (fun ν => MvPolynomial.monomial ν (m.coeff ν))]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp [MvPolynomial.smul_monomial]
    rw [hm_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun ν _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hpair : (ν.1, monoOfTuple w) ∈
        monosLE (Finset.univ : Finset (Fin N)) ℓ ×ˢ homogMonoSet N k :=
      Finset.mem_product.mpr ⟨ν.2, monoOfTuple_mem_homogMonoSet w⟩
    refine Finset.mem_image.mpr ⟨⟨(ν.1, monoOfTuple w), hpair⟩, Finset.mem_attach _ _, ?_⟩
    have hex : ∃ w' : Fin k → Fin N, monoOfTuple w' = monoOfTuple w := ⟨w, rfl⟩
    have hderiv : derivOfMono ⟨monoOfTuple w, monoOfTuple_mem_homogMonoSet w⟩ = tuplePDeriv w f := by
      dsimp only [derivOfMono]
      by_cases hc : ∃ w' : Fin k → Fin N, monoOfTuple w' = monoOfTuple w
      · simp only [hc, ↓reduceDIte]
        exact tuplePDeriv_eq_of_monoOfTuple_eq hc.choose_spec f
      · exact absurd hex hc
    rw [hderiv]
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card gens).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach, Finset.card_product, card_monosLE, Finset.card_univ, Fintype.card_fin,
    Nat.choose_symm_add, card_homogMonoSet]

/-- Power rule `pderiv i ((X i)^m) = (m : F) • (X i)^(m - 1)` over any `[CommSemiring F]`. -/
theorem pderiv_X_pow_self {F : Type} [CommSemiring F] {N : Nat} (i : Fin N) :
    ∀ m : Nat,
      MvPolynomial.pderiv i ((MvPolynomial.X i : MvPolynomial (Fin N) F) ^ m) =
        (m : F) • ((MvPolynomial.X i : MvPolynomial (Fin N) F) ^ (m - 1))
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, Derivation.leibniz, pderiv_X_pow_self i m, MvPolynomial.pderiv_X_self]
      cases m with
      | zero => simp
      | succ m' =>
          simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one]
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, pow_succ]
          simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
          ring

/-- Closed formula `tuplePDeriv (fun _ => 0) ((X 0)^D) = (D.descFactorial k : F) • (X 0)^(D - k)`
for every `k ≤ D`. -/
theorem tuplePDeriv_zero_X_pow {F : Type} [CommSemiring F] {N : Nat} :
    ∀ {k D : Nat}, k ≤ D →
      tuplePDeriv (fun _ : Fin k => (0 : Fin (N + 1)))
          ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) F) ^ D) =
        (Nat.descFactorial D k : F) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) F) ^ (D - k))
  | 0, D, _ => by simp [tuplePDeriv]
  | k + 1, D, hk => by
      rw [tuplePDeriv_succ, tuplePDeriv_zero_X_pow (by omega : k ≤ D), pderiv_smul,
        pderiv_X_pow_self, smul_smul, show D - k - 1 = D - (k + 1) by omega]
      congr 1
      have hsub : D - k ≠ 0 := by omega
      cases hdk : D - k with
      | zero => exact absurd hdk hsub
      | succ m =>
          have hdesc : Nat.descFactorial D (k + 1) = Nat.descFactorial D k * (D - k) := by
            rw [Nat.descFactorial_succ, mul_comm]
          rw [hdesc, Nat.cast_mul, hdk]

/-- **Witness Gate `SPD` Lower Bound (`spdDim_monomial_pow_ge`):**
Over any field `F` where `(Nat.descFactorial D k : F) ≠ 0` (in particular over every `[CharZero F]`
whenever `k ≤ D`), the single power `X₀^D` achieves full shift dimension
`Nat.choose (N + 1 + ℓ) (N + 1) ≤ spdDim F k ℓ ((X 0) ^ D)`. -/
theorem spdDim_monomial_pow_ge {F : Type} [Field F] (N D k ℓ : Nat)
    (hk : k ≤ D) (hchar : (Nat.descFactorial D k : F) ≠ 0) :
    Nat.choose (N + 1 + ℓ) (N + 1) ≤
      spdDim F k ℓ ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) F) ^ D) := by
  classical
  let f : MvPolynomial (Fin (N + 1)) F := (MvPolynomial.X 0) ^ D
  let idx := ↥(monosLE (Finset.univ : Finset (Fin (N + 1))) ℓ)
  have hcard : Fintype.card idx = Nat.choose (N + 1 + ℓ) (N + 1) := by
    rw [Fintype.card_coe, card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]
  rw [← hcard]
  let w0 : Fin k → Fin (N + 1) := fun _ => 0
  let v : idx → spdSpace F k ℓ f := fun ν =>
    ⟨MvPolynomial.monomial ν.1 (1 : F) * tuplePDeriv w0 f,
      mul_tuplePDeriv_mem_spdSpace
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp
          (monomial_mem_degLe (mem_monosLE.mp ν.2).2 (1 : F))) w0 f⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum ν₀
    have hcoef := congrArg
      (fun g : spdSpace F k ℓ f => g.1.coeff (ν₀.1 + Finsupp.single 0 (D - k))) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, Submodule.coe_zero, AddMonoidAlgebra.coeff_zero,
      v] at hcoef
    have hterm : ∀ ν : idx,
        (MvPolynomial.monomial ν.1 (1 : F) * tuplePDeriv w0 f).coeff
            (ν₀.1 + Finsupp.single 0 (D - k)) =
          if ν = ν₀ then (Nat.descFactorial D k : F) else 0 := by
      intro ν
      dsimp only [f, w0]
      rw [tuplePDeriv_zero_X_pow hk, mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
      by_cases hν : ν = ν₀
      · subst hν; simp
      · have hne : ν.1 + Finsupp.single 0 (D - k) ≠ ν₀.1 + Finsupp.single 0 (D - k) :=
          fun h => hν (Subtype.ext (add_right_cancel h))
        simp only [hν, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm] at hcoef
    have hfin : (∑ ν : idx, α ν * if ν = ν₀ then (Nat.descFactorial D k : F) else 0) =
        α ν₀ * (Nat.descFactorial D k : F) := by
      rw [Finset.sum_eq_single ν₀]
      · simp
      · intro ν _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ ν₀) hnot
    rw [hfin] at hcoef
    exact (mul_eq_zero.mp hcoef).resolve_right hchar
  exact hli.fintype_card_le_finrank

/-- Convert a `Depth4SPSP` circuit (`AgrawalVinayDepth4Chasm`) to a `SigmaPiSigmaPi` circuit
(`ShiftedPartialDerivativesCore`) preserving the computed polynomial and top fan-in. -/
noncomputable def depth4SPSPToSigmaPiSigmaPi {F : Type} [CommSemiring F] {N : Nat}
    (C : Depth4SPSP F N) : SigmaPiSigmaPi F N :=
  ⟨C.gates.map fun g => ⟨g.coeff, g.factors.map Depth4BotSum.toMvPoly⟩⟩

/-- `depth4SPSPToSigmaPiSigmaPi` preserves the computed polynomial identically. -/
@[simp] theorem depth4SPSPToSigmaPiSigmaPi_eval {F : Type} [CommSemiring F] {N : Nat}
    (C : Depth4SPSP F N) : (depth4SPSPToSigmaPiSigmaPi C).eval = C.toMvPoly := by
  simp only [depth4SPSPToSigmaPiSigmaPi, SigmaPiSigmaPi.eval, Depth4SPSP.toMvPoly,
    List.map_map]
  rfl

/-- `depth4SPSPToSigmaPiSigmaPi` top fan-in equals `C.gates.length ≤ C.size`. -/
theorem depth4SPSPToSigmaPiSigmaPi_size_le {F : Type} [CommSemiring F] {N : Nat}
    (C : Depth4SPSP F N) : (depth4SPSPToSigmaPiSigmaPi C).size ≤ C.size := by
  simp only [depth4SPSPToSigmaPiSigmaPi, SigmaPiSigmaPi.size, List.length_map, Depth4SPSP.size]
  omega

/-- Every `Depth4BotSum` has `totalDegree ≤ S.botProdFanin`. -/
theorem depth4BotSum_totalDegree_le {F : Type} [CommSemiring F] {N : Nat}
    (S : Depth4BotSum F N) : S.toMvPoly.totalDegree ≤ S.botProdFanin := by
  unfold Depth4BotSum.toMvPoly Depth4BotSum.botProdFanin
  rcases S with ⟨d, ts⟩
  induction ts with
  | nil => simp
  | cons m tl ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine le_trans ?_ (le_max_left _ _)
        unfold Depth4Monom.toMvPoly
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_list_prod _).trans ?_
        induction m.vars with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hX : (MvPolynomial.X v : MvPolynomial (Fin N) F).totalDegree ≤ 1 := by
              by_cases hnt : Nontrivial F
              · exact (MvPolynomial.totalDegree_X (R := F) v).le
              · have : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
                simp [Subsingleton.elim (MvPolynomial.X (R := F) v) 0]
            omega
      · exact ih.trans (le_max_right _ _)

/-- Converting a `Depth4SPSP` satisfying `HasFaninBounds a t` yields `SigmaPiSigmaPi.HasBounds a t`. -/
theorem depth4SPSPToSigmaPiSigmaPi_hasBounds {F : Type} [CommSemiring F] {N a t : Nat}
    (C : Depth4SPSP F N) (hC : C.HasFaninBounds a t) :
    (depth4SPSPToSigmaPiSigmaPi C).HasBounds a t := by
  intro G hG
  simp only [depth4SPSPToSigmaPiSigmaPi, List.mem_map] at hG
  obtain ⟨g, hg, rfl⟩ := hG
  have ha_g : g.factors.length ≤ a := by
    have h1 := hC.1
    unfold Depth4SPSP.topProdFanin at h1
    have hfold : ∀ (gs : List (Depth4TopGate F N)),
        g ∈ gs → g.factors.length ≤ (gs.map fun x => x.factors.length).foldr max 0 := by
      intro gs hmem
      induction gs with
      | nil => cases hmem
      | cons g' tl ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact le_max_left _ _
          · exact (ih hmem').trans (le_max_right _ _)
    exact (hfold C.gates hg).trans h1
  have ht_g : ∀ Q ∈ g.factors.map Depth4BotSum.toMvPoly, Q.totalDegree ≤ t := by
    intro Q hQ
    rcases List.mem_map.mp hQ with ⟨S, hS, rfl⟩
    have hfold_S : ∀ (fs : List (Depth4BotSum F N)),
        S ∈ fs → S.botProdFanin ≤ (fs.map Depth4BotSum.botProdFanin).foldr max 0 := by
      intro fs hmem
      induction fs with
      | nil => cases hmem
      | cons s' tl ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact le_max_left _ _
          · exact (ih hmem').trans (le_max_right _ _)
    have hfold_g : ∀ (gs : List (Depth4TopGate F N)),
        g ∈ gs → g.botProdFanin ≤ (gs.map Depth4TopGate.botProdFanin).foldr max 0 := by
      intro gs hmem
      induction gs with
      | nil => cases hmem
      | cons g' tl ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact le_max_left _ _
          · exact (ih hmem').trans (le_max_right _ _)
    have h1 : S.botProdFanin ≤ g.botProdFanin := hfold_S g.factors hS
    have h2 : g.botProdFanin ≤ C.botProdFanin := hfold_g C.gates hg
    exact (depth4BotSum_totalDegree_le S).trans (h1.trans (h2.trans hC.2))
  exact ⟨by simpa using ha_g, ht_g⟩

/-- **EGOW Depth-4 `ΣΠΣΠ` Barrier (`egow_spd_depth4_chasm_barrier`):**
Packages the complete EGOW (Section 6) structural barrier for Shifted Partial Derivatives:
1. `spdLinearMeasure` is a genuine `LinearRankMeasure` with exact rank `spdDim F k ℓ f.1`,
   and `pspdLinearMeasure` is bounded above by `spdDim F k ℓ f.1`.
2. Every degree-sum-bounded `ΣΠΣΠ^{[t]}` circuit `C` satisfies the GKKS bound
   `spdDim F k ℓ C.eval ≤ C.size * (max 1 (C(2d/(t+1) + 1, k)) * C(N + ℓ + k(t-1), N))`.
3. Every `Depth4SPSP` satisfying `HasFaninBounds (2 * √d + 6) (√d + 1)` (the target of
   `AgrawalVinayDepth4Chasm.agrawal_vinay_tavenas_sqrt_chasm`) obeys
   `spdDim F k ℓ D4.toMvPoly ≤ D4.size * (max 1 (C(2 * √d + 6, k)) * C(N + ℓ + k * √d, N))`.
4. Over `ℚ`, arbitrary polynomial circuits of size `s` and degree `d` collapse to depth-3
   (`GKKSFischerDepth3Chasm.gkks_nonhomog_depth3_chasm_over_rat`) and generally to depth-4
   (`AgrawalVinayDepth4Chasm.agrawal_vinay_tavenas_sqrt_chasm`), where `SPD`/`PSPD` can at best
   match `N^{O(√d)}` against the `2^{O(√d · log(s + d))}` chasm without super-polynomial
   polynomial-vs-rank separation. -/
theorem egow_spd_depth4_chasm_barrier {F : Type} [Field F] (N D d k ℓ : Nat) :
    (∀ f : degLe F N D, (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 ∧
      (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1) ∧
    (∀ C : SigmaPiSigmaPi F N, ∀ t : Nat, C.HasDegSumBounds d t →
      spdDim F k ℓ C.eval ≤
        C.size * (max 1 (Nat.choose (2 * d / (t + 1) + 1) k) *
          Nat.choose (N + ℓ + k * (t - 1)) N)) ∧
    (∀ D4 : Depth4SPSP F N, D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) →
      spdDim F k ℓ D4.toMvPoly ≤
        D4.size * (max 1 (Nat.choose (2 * Nat.sqrt d + 6) k) *
          Nat.choose (N + ℓ + k * Nat.sqrt d) N)) ∧
    (∀ (A : ArithDAG F N), A.WellFormed →
      A.toMvPoly.IsHomogeneous d →
      ∃ D4 : Depth4SPSP F N, D4.IsHomogeneous d ∧
        D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
        D4.size ≤ (A.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
        D4.toMvPoly = A.toMvPoly) := by
  refine ⟨fun f => ⟨spdLinearMeasure_rank_eq F N D k ℓ f,
      pspdLinearMeasure_rank_le_spdDim F N D k ℓ f⟩,
    fun C t hC => spdDim_degSum_depth4_le C hC k ℓ,
    fun D4 hD4 => ?_, fun A hwf hhom => ?_⟩
  · have hbound := spdDim_sigmaPiSigmaPi_le (depth4SPSPToSigmaPiSigmaPi D4)
      (depth4SPSPToSigmaPiSigmaPi_hasBounds D4 hD4) k ℓ
    rw [depth4SPSPToSigmaPiSigmaPi_eval] at hbound
    simp only [Nat.add_sub_cancel] at hbound
    exact hbound.trans (Nat.mul_le_mul_right _ (depth4SPSPToSigmaPiSigmaPi_size_le D4))
  · have hres := agrawal_vinay_tavenas_sqrt_chasm A hwf d hhom
    exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

/-! ## Section 3: Explicit Separation from Non-Rank Methods & Open Frontiers -/

/-- **No Linear Rank Measure Approximates `3`-Tensor Rank Within Constant Factor
(`linear_rank_cannot_approx_3tensor_rank`):**
Over every field `F` satisfying `Infinite F ∨ c + 2 ≤ Fintype.card F`, for any integers `n, c, K ≥ 1`
with `3 * (K * ((6 * n + 2) * c)) * n < n ^ 3`, and **any** `LinearRankMeasure M` on
`TensorSpace F 3 n` bounded by `c` on rank-1 tensors, there exists a tensor `T : TensorSpace F 3 n`
whose matrix rank `M.rank T ≤ (6 * n + 2) * c`, yet `¬ HasTensorRankAtMost T (K * ((6 * n + 2) * c))`.
Thus `M` cannot certify even a factor-`K` lower bound on `3`-tensor rank above `O(n)`. -/
theorem linear_rank_cannot_approx_3tensor_rank {F : Type} {I J : Type*} [Field F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n c K : Nat}
    (hn : 1 ≤ n)
    (hgap : 3 * (K * ((6 * n + 2) * c)) * n < n ^ 3)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), c + 2 ≤ @Fintype.card F hFin)
    (M : LinearRankMeasure F (TensorSpace F 3 n) I J)
    (hM : ∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) :
    ∃ T : TensorSpace F 3 n,
      M.rank T ≤ (6 * n + 2) * c ∧ ¬ HasTensorRankAtMost T (K * ((6 * n + 2) * c)) := by
  obtain ⟨T, hT_lb⟩ := generic_dtensor_rank_lower_bound F (d := 3) (n := n)
    (r := K * ((6 * n + 2) * c)) hn hgap
  exact ⟨T, egow_3tensor_ceiling_over_field M hM hF T, hT_lb⟩

/-- Helper producing an explicit non-zero annihilating polynomial `D : MvPolynomial (Fin N) F`
that vanishes on the image of `Φ : Fin N → MvPolynomial (Fin M) F` (`M < N`, `deg ≤ δ`) yet
attains a non-zero value at some point `z : Fin N → F`. -/
theorem exists_annihilator_of_poly_map {F : Type} [Field F] [Infinite F] {M N δ : Nat}
    (hMN : M < N) (Φ : Fin N → MvPolynomial (Fin M) F)
    (hdeg : ∀ j : Fin N, (Φ j).totalDegree ≤ δ) :
    ∃ D : MvPolynomial (Fin N) F,
      D ≠ 0 ∧ (∀ w : Fin M → F, D.eval (fun j => (Φ j).eval w) = 0) ∧
      ∃ z : Fin N → F, D.eval z ≠ 0 := by
  classical
  obtain ⟨D_deg, hD_lt⟩ := exists_choose_lt_of_lt (δ := δ) hMN
  let monosN : Finset (Fin N →₀ Nat) := monosLE (Finset.univ : Finset (Fin N)) D_deg
  have hcard_monos : Fintype.card ↥monosN = Nat.choose (N + D_deg) N := by
    rw [Fintype.card_coe, card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]
  have hlt_card : Module.finrank F (degLe F M (δ * D_deg)) < Fintype.card ↥monosN := by
    have hfin := finrank_degLe_le F M (δ * D_deg)
    omega
  let prodTerm : ↥monosN → MvPolynomial (Fin M) F := fun μ => ∏ j : Fin N, Φ j ^ (μ.1 j)
  have hmem_degLe : ∀ μ : ↥monosN, prodTerm μ ∈ degLe F M (δ * D_deg) := by
    intro μ
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg_le : (μ.1).degree ≤ D_deg := (mem_monosLE.mp μ.2).2
    calc (∏ j : Fin N, Φ j ^ (μ.1 j)).totalDegree
        ≤ ∑ j : Fin N, (Φ j ^ (μ.1 j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j : Fin N, μ.1 j * (Φ j).totalDegree :=
          Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow (Φ j) (μ.1 j)
      _ ≤ ∑ j : Fin N, μ.1 j * δ :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hdeg j)
      _ = (∑ j : Fin N, μ.1 j) * δ := by rw [← Finset.sum_mul]
      _ = (μ.1).degree * δ := by
          congr 1
          rw [Finsupp.degree_apply]
          exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hi =>
            Finsupp.notMem_support_iff.mp hi).symm
      _ ≤ D_deg * δ := Nat.mul_le_mul_right δ hdeg_le
      _ = δ * D_deg := Nat.mul_comm D_deg δ
  let vecFam : ↥monosN → degLe F M (δ * D_deg) := fun μ => ⟨prodTerm μ, hmem_degLe μ⟩
  have hnot_li : ¬ LinearIndependent F vecFam := fun hli => by
    have hle := hli.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, μ₀, hc_ne⟩ := hnot_li
  let P : MvPolynomial (Fin N) F := ∑ μ : ↥monosN, MvPolynomial.monomial μ.1 (c μ)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin N) F => q.coeff μ₀.1) h0
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hsingle : (∑ μ : ↥monosN, (MvPolynomial.monomial μ.1 (c μ)).coeff μ₀.1) = c μ₀ := by
      rw [Finset.sum_eq_single μ₀]
      · simp
      · intro μ _ hne
        have hval : μ.1 ≠ μ₀.1 := fun h => hne (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hval]
      · intro hnot; exact absurd (Finset.mem_univ μ₀) hnot
    rw [hsingle] at hcoeff
    exact hc_ne hcoeff
  have hP_deg : P.totalDegree ≤ D_deg := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le μ.1 (c μ)).trans (mem_monosLE.mp μ.2).2
  have hP_aeval : MvPolynomial.aeval Φ P = 0 := by
    have hae : MvPolynomial.aeval Φ P = ∑ μ : ↥monosN, c μ • prodTerm μ := by
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul]
      congr 1
      dsimp only [prodTerm, Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    rw [hae]
    have hc_val := congrArg Subtype.val hc_sum
    simpa [Submodule.coe_sum, Submodule.coe_smul, vecFam] using hc_val
  obtain ⟨S_grid, hS_card⟩ := Infinite.exists_subset_card_eq F (D_deg + 1)
  have hS_ne : S_grid.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_grid : ¬ ∀ z : Fin N → F, (∀ j : Fin N, z j ∈ S_grid) → P.eval z = 0 := by
    intro hall
    exact hP_ne (mvPoly_eq_zero_of_eval_zero_grid P S_grid hS_ne (fun j => by
      have := MvPolynomial.degreeOf_le_totalDegree P j
      omega) hall)
  push Not at hnot_grid
  obtain ⟨z, _, hz_ne⟩ := hnot_grid
  refine ⟨P, hP_ne, fun w => ?_, z, hz_ne⟩
  have hev : P.eval (fun j => (Φ j).eval w) = (MvPolynomial.aeval Φ P).eval w := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [hev, hP_aeval]
  simp

/-- Binary algebraic distinguisher `ν_D` induced by an annihilator `D : MvPolynomial (Fin N) F`
and a coordinate equivalence `e : (Fin d → Fin n) ≃ Fin N`: takes value `0` when `D` vanishes on
`T`, and `val` otherwise. -/
noncomputable def algebraicRankDistinguisher {F : Type} [Field F] [DecidableEq F] {d n N : Nat}
    (e : (Fin d → Fin n) ≃ Fin N) (D : MvPolynomial (Fin N) F) (val : Nat)
    (T : TensorSpace F d n) : Nat :=
  if D.eval (fun j => T (e.symm j)) = 0 then 0 else val

/-- **Explicit Separation Between Non-Subadditive Algebraic Distinguishers and All Subadditive /
Linear Matrix-Rank Measures (`exists_non_subadditive_algebraic_distinguisher`):**
Over every `[Field F] [Infinite F] [DecidableEq F]` with `1 ≤ n`, `1 ≤ r`, and
`3 * r * n < n ^ 3`, there exists a non-zero polynomial `D` whose binary algebraic distinguisher
`ν := algebraicRankDistinguisher eCod D (n ^ 2)` satisfies:
1. `ν T = 0` on **every** `3`-tensor `T` of tensor rank `≤ r`;
2. `∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2` (so `T₀` is separated from all rank-`≤ r` tensors by
   gap `n ^ 2`, which exceeds `O(n)` rank ceilings when `r ≥ 1`);
3. `ν` is **strictly non-subadditive**: `¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T`,
   and consequently `¬ ∃ I J [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
   (M : LinearRankMeasure F (TensorSpace F 3 n) I J), ∀ T, M.rank T = ν T`. -/
theorem exists_non_subadditive_algebraic_distinguisher {F : Type} [Field F] [Infinite F]
    [DecidableEq F] {n r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hgap : 3 * r * n < n ^ 3) :
    ∃ D : MvPolynomial (Fin (n ^ 3)) F, D ≠ 0 ∧
      let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
      let ν := algebraicRankDistinguisher eCod D (n ^ 2)
      (∀ T : TensorSpace F 3 n, HasTensorRankAtMost T r → ν T = 0) ∧
      (∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2) ∧
      (¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T) ∧
      (¬ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
        (M : LinearRankMeasure F (TensorSpace F 3 n) I J), ∀ T, M.rank T = ν T) := by
  classical
  let eDom : (Fin r × Fin 3 × Fin n) ≃ Fin (3 * r * n) :=
    (Equiv.prodAssoc (Fin r) (Fin 3) (Fin n)).symm.trans
      (((Equiv.prodCongr (finProdFinEquiv) (Equiv.refl (Fin n))).trans
        finProdFinEquiv).trans (finCongr (by ring)))
  let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  let Φ : Fin (n ^ 3) → MvPolynomial (Fin (3 * r * n)) F := fun j =>
    ∑ t : Fin r, ∏ a : Fin 3, MvPolynomial.X (eDom (t, a, eCod.symm j a))
  have hdegΦ : ∀ j : Fin (n ^ 3), (Φ j).totalDegree ≤ 3 := by
    intro j
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ _a : Fin 3, _ ≤ ∑ _a : Fin 3, 1 :=
          Finset.sum_le_sum fun a _ => (MvPolynomial.totalDegree_X (R := F) _).le
      _ = 3 := by simp
  obtain ⟨D, hD_ne, hD_van, z, hz_ne⟩ := exists_annihilator_of_poly_map hgap Φ hdegΦ
  refine ⟨D, hD_ne, ?_⟩
  dsimp only
  let ν := algebraicRankDistinguisher eCod D (n ^ 2)
  have hvan : ∀ T : TensorSpace F 3 n, HasTensorRankAtMost T r → ν T = 0 := by
    intro T ⟨vs, hsum⟩
    let w : Fin (3 * r * n) → F := fun idx =>
      let p := eDom.symm idx
      vs p.1 p.2.1 p.2.2
    have hT_eq : (fun j => T (eCod.symm j)) = fun j => (Φ j).eval w := by
      ext j
      rw [hsum]
      simp only [Finset.sum_apply, rankOneTensor, Φ, map_sum, map_prod, MvPolynomial.eval_X, w,
        Equiv.symm_apply_apply]
    dsimp only [ν, algebraicRankDistinguisher]
    rw [hT_eq, hD_van w]
    simp
  have hwit : ∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2 := by
    let T₀ : TensorSpace F 3 n := fun idx => z (eCod idx)
    refine ⟨T₀, ?_⟩
    dsimp only [ν, algebraicRankDistinguisher, T₀]
    simp only [Equiv.apply_symm_apply, hz_ne, ↓reduceIte]
  have hnon_sub : ¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T := by
    rintro ⟨μ, hμ⟩
    obtain ⟨T₀, hT₀⟩ := hwit
    let basisT : (Fin 3 → Fin n) → TensorSpace F 3 n := fun idx0 idx =>
      if idx = idx0 then 1 else 0
    have hbasis_r1 : ∀ idx0 : Fin 3 → Fin n, HasTensorRankAtMost (basisT idx0) r := by
      intro idx0
      let t0 : Fin r := ⟨0, hr⟩
      refine ⟨fun t a i => if t = t0 then (if i = idx0 a then 1 else 0) else 0, ?_⟩
      ext idx
      simp only [Finset.sum_apply, rankOneTensor, basisT]
      rw [Finset.sum_eq_single t0]
      · simp only [↓reduceIte]
        by_cases hidx : idx = idx0
        · subst hidx; simp
        · have hex : ∃ a : Fin 3, idx a ≠ idx0 a := by
            by_contra hall
            push Not at hall
            exact hidx (funext hall)
          obtain ⟨a, ha⟩ := hex
          simp only [hidx, ↓reduceIte]
          exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])).symm
      · intro t _ ht
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp [ht])
      · intro hnot; exact absurd (Finset.mem_univ t0) hnot
    have hT₀_decomp : T₀ = ∑ idx0 : Fin 3 → Fin n, T₀ idx0 • basisT idx0 := by
      ext idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisT]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro b _ hne
        have : idx ≠ b := hne.symm
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ idx) hnot
    have hle_sum : μ.val T₀ ≤ ∑ idx0 : Fin 3 → Fin n, μ.val (T₀ idx0 • basisT idx0) := by
      conv_lhs => rw [hT₀_decomp]
      exact μ.finset_sum_le Finset.univ (fun idx0 => T₀ idx0 • basisT idx0)
    have hzero_sum : (∑ idx0 : Fin 3 → Fin n, μ.val (T₀ idx0 • basisT idx0)) = 0 := by
      refine Finset.sum_eq_zero fun idx0 _ => ?_
      have hsc : μ.val (T₀ idx0 • basisT idx0) ≤ μ.val (basisT idx0) := μ.smul_le _ _
      rw [hμ (basisT idx0), hvan (basisT idx0) (hbasis_r1 idx0)] at hsc
      omega
    have hn_pos : 0 < n := by omega
    have hlt_pos : 0 < n ^ 2 := Nat.pow_pos hn_pos
    rw [hμ T₀, hT₀, hzero_sum] at hle_sum
    exact absurd hle_sum (not_le_of_gt hlt_pos)
  have hnon_lin : ¬ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I)
      (_ : DecidableEq J) (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
      ∀ T, M.rank T = ν T := by
    rintro ⟨I, J, _, _, _, _, M, hM⟩
    exact hnon_sub ⟨M.toSubadditiveMeasure, hM⟩
  exact ⟨hvan, hwit, hnon_sub, hnon_lin⟩

/-- **Honest Scope & Open Frontiers Theorem (`rankBarriers_honest_open_scope`):**
Explicitly separates the proved EGOW rank barriers from the open conjectures that rank ceilings
do *not* resolve (`VP ≠ VNP` over arbitrary fields, super-linear `ω(n)` explicit `3`-tensor rank,
and unrestricted depth-3 lower bounds over positive-characteristic / small finite fields):
1. All subadditive matrix-rank measures face universal `O_d(r · n^{⌊d/2⌋})` ceilings on
   `3`-tensors, `d`-tensors, Waring powers, `HomogSigmaPiSigma`, and `SigmaPiSigma`.
2. Any `LinearRankMeasure` bounded on rank-1 tensors fails to prove super-linear `3`-tensor rank
   or `ω_d(n^{⌊d/2⌋})` polynomial lower bounds, **not** because hard polynomials don't exist
   (generic non-existence holds unconditionally via `generic_homogSigmaPiSigma_lower_bound` and
   `generic_dtensor_rank_lower_bound`), and **not** because non-rank algebraic methods fail
   (`exists_non_subadditive_algebraic_distinguisher` gives an explicit distinguisher `ν_D` bypassing
   subadditivity).
3. Unconditional explicit super-polynomial depth-3/depth-4/formula lower bounds and `VP ≠ VNP`
   remain open conjectures (`¬ InVP` only follows *conditionally* from super-`N^{O(√d)}` bounds
   via `AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp` and
   `GKKSFischerDepth3Chasm.gkks_wireSize_chasm_implies_vp_ne_vnp`). -/
theorem rankBarriers_honest_open_scope (F : Type) [Field F] [Infinite F] [DecidableEq F]
    (n d r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) (hgap3 : 3 * r * n < n ^ 3) :
    (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (M : LinearRankMeasure F (TensorSpace F 3 n) I J) (c : Nat),
      (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) →
      ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * c) ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (M : LinearRankMeasure F (HomogPolySpace F n d) I J) (c : Nat),
      (∀ v : Fin d → (Fin n → F), M.rank (homogProdMultilinear F n d v) ≤ c) →
      ∀ f : HomogPolySpace F n d,
        M.rank f ≤ 2 * c * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
    (∀ D : Nat, ∀ f : degLe F n D, ∀ k ℓ : Nat,
      (spdLinearMeasure F n D k ℓ).rank f = spdDim F k ℓ f.1 ∧
      (pspdLinearMeasure F n D k ℓ).rank f ≤ spdDim F k ℓ f.1) ∧
    (∃ D : MvPolynomial (Fin (n ^ 3)) F, D ≠ 0 ∧
      let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
      let ν := algebraicRankDistinguisher eCod D (n ^ 2)
      (∀ T : TensorSpace F 3 n, HasTensorRankAtMost T r → ν T = 0) ∧
      (∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2) ∧
      (¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T)) := by
  refine ⟨fun I J _ _ _ _ M c hM T => egow_3tensor_ceiling_over_field M hM (Or.inl inferInstance) T,
    fun I J _ _ _ _ M c hM f =>
      egow_homog_multilinear_rank_ceiling M hM (Or.inl inferInstance) f,
    fun D f k ℓ =>
      ⟨spdLinearMeasure_rank_eq F n D k ℓ f, pspdLinearMeasure_rank_le_spdDim F n D k ℓ f⟩,
    ?_⟩
  obtain ⟨D, hDne, h1, h2, h3, _⟩ :=
    exists_non_subadditive_algebraic_distinguisher (F := F) hn hr hgap3
  exact ⟨D, hDne, h1, h2, h3⟩

end PNP.EGOWDepth3AndDepth4RankBarrier

