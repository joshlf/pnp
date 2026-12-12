/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGS18ConeSizeExtractionCore
import PNP.NW97PartialDerivativeDimCore
import PNP.SaxenaDiagonalDualityPITCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Log-Variate Partial-Derivative Blackbox PIT and Log-Rank `Σ∧Σ` Variable Reduction (`FGS18`)

This module mechanizes the partial-derivative blackbox PIT theorems and diagonal-circuit variable
reduction of **Michael A. Forbes, Sumanta Ghosh, and Nitin Saxena**, *"Towards Blackbox Identity
Testing of Log-Variate Circuits"*, *ICALP 2018* (LIPIcs Vol. 107, pp. 54:1–54:16,
`doi:10.4230/LIPIcs.ICALP.2018.54`) and ECCC `TR18-036`, with zero external black-box citations and
direct integration with `PNP.NW97PartialDerivativeDimCore` and `PNP.SaxenaDiagonalDualityPITCore`:

1. **Leading Monomials, Exact Dimension = Cardinality, & Cone-Size Lower Bound (`Theorem 1`):**
   - Proves inline (without citing external theses) that for any finite-dimensional polynomial
     subspace `V`, distinct `DegLex` leading monomials are linearly independent and the set of
     leading monomials of nonzero polynomials in `V` has exact cardinality `Module.finrank F V`.
   - Proves the exact monomial partial-derivative formula
     `(monomialPDeriv a f).coeff μ = (∏ i, Nat.descFactorial (μ i + a i) (a i)) * f.coeff (μ + a)`
     and deduces `coneSize (leadingMonomial f hf) ≤ pdDimAll F f` whenever
     `ringChar F = 0 ∨ d < ringChar F` (`f.totalDegree ≤ d`), plus a characteristic-2 sharpness
     witness on `X_0^2` over `ZMod 2`.
2. **Explicit Low-Cone Blackbox Hitting Set & Log-Variate Poly-Size PIT (`Theorem 1`, `Cor. 6`):**
   - Builds the explicit hitting set `lowConeHittingSet` of cardinality at most
     `(d + 1) * supportCountBound n k * k^3`, proving exact soundness against every nonzero
     degree-`≤ d` polynomial with `pdDimAll F f ≤ k`, and derives the polynomial hitting-set size
     `(d + 1) * k^(Nat.clog 2 (3 * c) + 3)` when `n ≤ c * Nat.log 2 k`.
3. **Characteristic-Free `(n r^2 + 1)` Vandermonde Family (`Lemma 8`, `[FGS18-E4b]`):**
   - Proves inline via right-echelon row reduction (`exists_rightEchelon_reduction`) and the
     **strict rearrangement inequality** (`strict_rearrangement_fin`) that for every field `F`
     (including characteristic `2`) and every rank-`≤ r` linear-form basis `B`, the polynomial
     `det (B * M(t))` (`M(t)_{j, u} = t^{(j+1)(u+1)}`) has unique leading term of exact degree
     `∑ (p_a + 1)(a + 1) ≤ n r^2` with coefficient `1 ≠ 0` — avoiding minor-degree collisions.
   - Deduced hitting family `{Ψ_t}` of size `n r^2 + 1` preserving nonzeroness of `PureDiagCircuit`,
     paired with the `x_0 - x_1` single-map counterexample showing a family is necessary.
4. **Partial-Derivative Bound for `Σ∧Σ` & Log-Rank `Σ∧Σ` Blackbox PIT (`Theorem 9`):**
   - Proves inline `pdDimAll F (L.toMvPoly ^ d) ≤ d + 1` and
     `pdDimAll F C.toMvPoly ≤ C.terms.length * (C.maxExp + 1)` for every `PureDiagCircuit F n`.
   - Composes `Lemma 8` with `Corollary 6` to construct `diagRankHittingSet`, yielding a
     `poly(n, s, d)`-size blackbox hitting set whenever `rk(C) ≤ c * Nat.log 2 (s * (d + 1))`.
-/

set_option autoImplicit false

namespace PNP.FGS18LogVariatePartialDerivPITCore

open scoped BigOperators Matrix
open PNP.FGS18ConeSizeExtractionCore
open PNP.AlgebraicNaturalProofsCore (LinearForm)
open PNP.Depth3HomogeneousCircuitAndPDCore (tuplePDeriv tuplePDeriv_zero tuplePDeriv_succ
  pdSpaceEq pdSpaceLe)
open PNP.NW97PartialDerivativeDimCore (pdSpaceAll pdDimAll self_mem_pdSpaceAll pderiv_mem_pdSpaceAll
  pdSpaceAll_finite pdDimAll_list_sum_le pdDimAll_C_mul_le)
open PNP.SaxenaDiagonalDualityPITCore (PureDiagTerm PureDiagCircuit)

/-! ## Section 1: Leading Monomials, Exact Dimension Identity, and Cone-Size Lower Bound -/

section LeadingMonomialsAndPD

/-- The `DegLex`-leading monomial of any nonzero multivariate polynomial `f`. -/
noncomputable def leadingMonomial {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) : Fin n →₀ Nat :=
  Classical.choose (exists_degLex_max f.support (MvPolynomial.support_nonempty.mpr hf))

/-- The leading monomial of `f ≠ 0` lies in `f.support`. -/
theorem leadingMonomial_mem_support {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) :
    leadingMonomial f hf ∈ f.support :=
  (Classical.choose_spec (exists_degLex_max f.support (MvPolynomial.support_nonempty.mpr hf))).1

/-- The leading coefficient `f.coeff (leadingMonomial f hf)` is nonzero. -/
theorem coeff_leadingMonomial_ne_zero {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) :
    f.coeff (leadingMonomial f hf) ≠ 0 :=
  MvPolynomial.mem_support_iff.mp (leadingMonomial_mem_support f hf)

/-- Every monomial `μ ∈ f.support` other than `leadingMonomial f hf` is strictly smaller in
`DegLex`. -/
theorem degLexLT_leadingMonomial_of_mem_support {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) {μ : Fin n →₀ Nat}
    (hμ : μ ∈ f.support) (hne : μ ≠ leadingMonomial f hf) :
    degLexLT μ (leadingMonomial f hf) :=
  (Classical.choose_spec (exists_degLex_max f.support (MvPolynomial.support_nonempty.mpr hf))).2
    μ hμ hne

/-- Any monomial strictly exceeding `leadingMonomial f hf` in `DegLex` has coefficient `0` in `f`. -/
theorem coeff_eq_zero_of_leadingMonomial_degLexLT {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) {μ : Fin n →₀ Nat}
    (hgt : degLexLT (leadingMonomial f hf) μ) :
    f.coeff μ = 0 := by
  by_contra hne
  have hmem : μ ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hneq : μ ≠ leadingMonomial f hf := fun h => degLexLT_irrefl μ (h ▸ hgt)
  exact degLexLT_asymm hgt (degLexLT_leadingMonomial_of_mem_support f hf hmem hneq)

/-- Characterization of `leadingMonomial f hf`: if `f.coeff m ≠ 0` and `f.coeff μ = 0` for all
`m ≺ μ`, then `leadingMonomial f hf = m`. -/
theorem leadingMonomial_eq_of_max {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) {m : Fin n →₀ Nat}
    (hm : f.coeff m ≠ 0) (hmax : ∀ μ : Fin n →₀ Nat, degLexLT m μ → f.coeff μ = 0) :
    leadingMonomial f hf = m := by
  by_contra hne
  rcases degLexLT_trichotomy (leadingMonomial f hf) m with hlt | heq | hgt
  · exact hm (coeff_eq_zero_of_leadingMonomial_degLexLT f hf hlt)
  · exact hne heq
  · exact coeff_leadingMonomial_ne_zero f hf (hmax _ hgt)

/-- Total degree of `leadingMonomial f hf` is at most `f.totalDegree`. -/
theorem monoDeg_leadingMonomial_le_totalDegree {F : Type*} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) :
    monoDeg (leadingMonomial f hf) ≤ f.totalDegree :=
  monoDeg_le_totalDegree_of_mem_support (leadingMonomial_mem_support f hf)

/-- **Distinct Leading Monomials Imply Linear Independence (inline `[For14]` Gaussian elimination):**
Any finite family of nonzero polynomials with pairwise distinct `DegLex` leading monomials is
linearly independent over `F`. -/
theorem linearIndependent_of_distinct_leadingMonomials {F : Type*} [Field F] {n : Nat}
    {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin n) F) (hg : ∀ i, g i ≠ 0)
    (hinj : Function.Injective (fun i => leadingMonomial (g i) (hg i))) :
    LinearIndependent F g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnotall
  push Not at hnotall
  let S : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnotall
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let M : Finset (Fin n →₀ Nat) := S.image (fun i => leadingMonomial (g i) (hg i))
  have hM : M.Nonempty := hS.image _
  obtain ⟨mStar, hmStar, hmax⟩ := exists_degLex_max M hM
  rcases Finset.mem_image.mp hmStar with ⟨iStar, hiStarS, hiStarEq⟩
  have hciStar : c iStar ≠ 0 := (Finset.mem_filter.mp hiStarS).2
  have hcoeff0 : (∑ i : ι, c i • g i).coeff mStar = 0 := by rw [hc]; simp
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hsingle : (∑ i : ι, (c i • g i).coeff mStar) = c iStar * (g iStar).coeff mStar := by
    rw [Finset.sum_eq_single iStar]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul]
    · intro i _ hne
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hci : c i = 0
      · simp [hci]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        have hiM : leadingMonomial (g i) (hg i) ∈ M := Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        have hlm_ne : leadingMonomial (g i) (hg i) ≠ mStar := by
          intro heq
          exact hne (hinj (heq.trans hiStarEq.symm))
        have hlt : degLexLT (leadingMonomial (g i) (hg i)) mStar := hmax _ hiM hlm_ne
        rw [coeff_eq_zero_of_leadingMonomial_degLexLT (g i) (hg i) hlt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ iStar) hi
  rw [hsingle] at hcoeff0
  have hlc : (g iStar).coeff mStar ≠ 0 := hiStarEq ▸ coeff_leadingMonomial_ne_zero (g iStar) (hg iStar)
  exact mul_ne_zero hciStar hlc hcoeff0

/-- Any finite set of leading monomials achieved by nonzero elements of a finite-dimensional
subspace `V` has cardinality at most `Module.finrank F V`. -/
theorem card_leadingMonomials_le_finrank {F : Type*} [Field F] {n : Nat}
    (V : Submodule F (MvPolynomial (Fin n) F)) [Module.Finite F V]
    (S : Finset (Fin n →₀ Nat))
    (hS : ∀ m ∈ S, ∃ g ∈ V, ∃ hg : g ≠ 0, leadingMonomial g hg = m) :
    S.card ≤ Module.finrank F V := by
  classical
  let witness : S → V := fun m => ⟨Classical.choose (hS m.1 m.2),
    (Classical.choose_spec (hS m.1 m.2)).1⟩
  have hnz : ∀ m : S, (witness m : MvPolynomial (Fin n) F) ≠ 0 := fun m =>
    Classical.choose (Classical.choose_spec (hS m.1 m.2)).2
  have hlm : ∀ m : S, leadingMonomial (witness m : MvPolynomial (Fin n) F) (hnz m) = m.1 :=
    fun m => Classical.choose_spec (Classical.choose_spec (hS m.1 m.2)).2
  have hli_amb : LinearIndependent F (fun m : S => (witness m : MvPolynomial (Fin n) F)) := by
    refine linearIndependent_of_distinct_leadingMonomials _ hnz fun m₁ m₂ heq => ?_
    dsimp only at heq
    rw [hlm m₁, hlm m₂] at heq
    exact Subtype.ext heq
  have hli : LinearIndependent F witness := by
    have hcomp : (fun m : S => (witness m : MvPolynomial (Fin n) F)) = V.subtype ∘ witness := rfl
    rw [hcomp] at hli_amb
    exact LinearIndependent.of_comp V.subtype hli_amb
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  simpa using hcard

/-- The set of all `DegLex`-leading monomials of nonzero polynomials in subspace `V`. -/
def leadingMonomialSet {F : Type*} [Field F] {n : Nat}
    (V : Submodule F (MvPolynomial (Fin n) F)) : Set (Fin n →₀ Nat) :=
  { m : Fin n →₀ Nat | ∃ g ∈ V, ∃ hg : g ≠ 0, leadingMonomial g hg = m }

/-- **Inline `[For14, Lem. 8.4.12]` (Exact Leading-Monomial Dimension Identity):**
For every finite-dimensional polynomial subspace `V`, `leadingMonomialSet V` is finite and
satisfies `(leadingMonomialSet V).ncard = Module.finrank F V`. -/
theorem leadingMonomialSet_finite_and_ncard_eq_finrank {F : Type*} [Field F] {n : Nat}
    (V : Submodule F (MvPolynomial (Fin n) F)) [Module.Finite F V] :
    (leadingMonomialSet V).Finite ∧ (leadingMonomialSet V).ncard = Module.finrank F V := by
  classical
  have hfin : (leadingMonomialSet V).Finite := by
    by_contra hinf
    have hinf' : (leadingMonomialSet V).Infinite := hinf
    obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq (Module.finrank F V + 1)
    have hle := card_leadingMonomials_le_finrank V S fun m hm => hSsub hm
    omega
  refine ⟨hfin, ?_⟩
  have hle : (leadingMonomialSet V).ncard ≤ Module.finrank F V := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_leadingMonomials_le_finrank V hfin.toFinset fun m hm =>
      (Set.Finite.mem_toFinset hfin).mp hm
  have hge : ∀ k : Nat, ∀ W : Submodule F (MvPolynomial (Fin n) F),
      [Module.Finite F W] → Module.finrank F W = k →
      k ≤ (leadingMonomialSet W).ncard := by
    intro k
    induction k with
    | zero =>
        intro W _ _
        exact Nat.zero_le _
    | succ k ih =>
        intro W _ hrank
        have hWfin : (leadingMonomialSet W).Finite := by
          by_contra hinf
          have hinf' : (leadingMonomialSet W).Infinite := hinf
          obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq (Module.finrank F W + 1)
          have hleW := card_leadingMonomials_le_finrank W S fun m hm => hSsub hm
          omega
        have hWne : W ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hrank
          omega
        obtain ⟨g0, hg0W, hg0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        have hnonemp : hWfin.toFinset.Nonempty :=
          ⟨leadingMonomial g0 hg0ne, (Set.Finite.mem_toFinset hWfin).mpr ⟨g0, hg0W, hg0ne, rfl⟩⟩
        obtain ⟨mStar, hmStarMem, _⟩ := exists_degLex_max hWfin.toFinset hnonemp
        obtain ⟨gStar, hgStarW, hgStarNe, hlmStar⟩ := (Set.Finite.mem_toFinset hWfin).mp hmStarMem
        let φ : W →ₗ[F] F :=
          (MvPolynomial.lcoeff F mStar).comp W.subtype
        let U : Submodule F (MvPolynomial (Fin n) F) :=
          Submodule.map W.subtype (LinearMap.ker φ)
        have hUleW : U ≤ W := by
          rintro _ ⟨x, _, rfl⟩
          exact x.2
        have hUfin : Module.Finite F U :=
          Module.Finite.of_injective (Submodule.inclusion hUleW) (Submodule.inclusion_injective hUleW)
        have hgStarVal : φ ⟨gStar, hgStarW⟩ ≠ 0 := by
          change gStar.coeff mStar ≠ 0
          exact hlmStar ▸ coeff_leadingMonomial_ne_zero gStar hgStarNe
        have hsurj : Function.Surjective φ := by
          intro c
          refine ⟨(c * (φ ⟨gStar, hgStarW⟩)⁻¹) • ⟨gStar, hgStarW⟩, ?_⟩
          rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hgStarVal, mul_one]
        have hker_rank : Module.finrank F (LinearMap.ker φ) + 1 = Module.finrank F W := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
          rw [hrange, finrank_top, Module.finrank_self, add_comm] at hrn
          exact hrn
        have hUrank : Module.finrank F U = k := by
          have hUeq : U = LinearMap.range (W.subtype.comp (LinearMap.ker φ).subtype) := by
            ext x
            simp [U]
          have hinj_comp : Function.Injective (W.subtype.comp (LinearMap.ker φ).subtype) :=
            (Submodule.injective_subtype W).comp (Submodule.injective_subtype (LinearMap.ker φ))
          rw [hUeq, LinearMap.finrank_range_of_inj hinj_comp]
          omega
        have hih := ih U hUrank
        have hsub : leadingMonomialSet U ⊆ leadingMonomialSet W \ {mStar} := by
          rintro m ⟨h, hhU, hhne, rfl⟩
          refine ⟨⟨h, hUleW hhU, hhne, rfl⟩, ?_⟩
          intro hmEq
          rw [Set.mem_singleton_iff] at hmEq
          rcases hhU with ⟨⟨h', hh'W⟩, hker, rfl⟩
          have h0 : h'.coeff mStar = 0 := hker
          exact coeff_leadingMonomial_ne_zero h' hhne (hmEq ▸ h0)
        have hdiff_fin : (leadingMonomialSet W \ {mStar}).Finite := hWfin.sdiff
        have hcard_sub : (leadingMonomialSet U).ncard ≤ (leadingMonomialSet W \ {mStar}).ncard :=
          Set.ncard_le_ncard hsub hdiff_fin
        have hmem_mStar : mStar ∈ leadingMonomialSet W :=
          (Set.Finite.mem_toFinset hWfin).mp hmStarMem
        have hdiff_card : (leadingMonomialSet W \ {mStar}).ncard + 1 = (leadingMonomialSet W).ncard := by
          rw [Set.ncard_sdiff_singleton_of_mem hmem_mStar]
          have hpos : 1 ≤ (leadingMonomialSet W).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hWfin]
            exact Finset.Nonempty.card_pos hnonemp
          omega
        omega
  exact le_antisymm hle (hge (Module.finrank F V) V rfl)

/-- Iterated partial derivative `(∂/∂x_i)^k f` along a single variable `i : Fin n`. -/
noncomputable def iterPDeriv {F : Type*} [CommSemiring F] {n : Nat}
    (i : Fin n) : Nat → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F
  | 0, f => f
  | k + 1, f => MvPolynomial.pderiv i (iterPDeriv i k f)

/-- `iterPDeriv` preserves membership in `pdSpaceAll F f`. -/
theorem iterPDeriv_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (i : Fin n) (k : Nat) {f g : MvPolynomial (Fin n) F} (hg : g ∈ pdSpaceAll F f) :
    iterPDeriv i k g ∈ pdSpaceAll F f := by
  induction k with
  | zero => exact hg
  | succ k ih => exact pderiv_mem_pdSpaceAll i ih

/-- Exact coefficient formula for `iterPDeriv`: multiplies `f.coeff (μ + single i k)` by the
falling factorial `Nat.descFactorial (μ i + k) k`. -/
theorem coeff_iterPDeriv {F : Type*} [CommSemiring F] {n : Nat}
    (i : Fin n) (k : Nat) (f : MvPolynomial (Fin n) F) :
    ∀ μ : Fin n →₀ Nat,
      (iterPDeriv i k f).coeff μ =
        (Nat.descFactorial (μ i + k) k : F) * f.coeff (μ + Finsupp.single i k) := by
  induction k with
  | zero =>
      intro μ
      simp [iterPDeriv]
  | succ k ih =>
      intro μ
      rw [iterPDeriv, MvPolynomial.coeff_pderiv, ih (μ + Finsupp.single i 1)]
      have hcoord : ((μ + Finsupp.single i 1 : Fin n →₀ Nat) i) + k = μ i + (k + 1) := by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have hadd : μ + Finsupp.single i 1 + Finsupp.single i k = μ + Finsupp.single i (k + 1) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hdesc : Nat.descFactorial (μ i + (k + 1)) (k + 1) =
          (μ i + 1) * Nat.descFactorial (μ i + (k + 1)) k := by
        rw [Nat.descFactorial_succ]
        have hsub : μ i + (k + 1) - k = μ i + 1 := by omega
        rw [hsub]
      rw [hcoord, hadd, hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Auxiliary partial-derivative operator applying `(∂/∂x_j)^{a j}` across coordinates `0, …, k-1`. -/
noncomputable def monomialPDerivAux {F : Type*} [CommSemiring F] {n : Nat}
    (a : Fin n →₀ Nat) : (k : Nat) → k ≤ n → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F
  | 0, _, f => f
  | k + 1, hk, f =>
      iterPDeriv ⟨k, hk⟩ (a ⟨k, hk⟩) (monomialPDerivAux a k (Nat.le_of_succ_le hk) f)

/-- Full multi-index partial derivative `∂^a f = (∏_i (∂/∂x_i)^{a i}) f`. -/
noncomputable def monomialPDeriv {F : Type*} [CommSemiring F] {n : Nat}
    (a : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  monomialPDerivAux a n le_rfl f

/-- `monomialPDerivAux` preserves membership in `pdSpaceAll F f`. -/
theorem monomialPDerivAux_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (a : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) :
    ∀ (k : Nat) (hk : k ≤ n), monomialPDerivAux a k hk f ∈ pdSpaceAll F f
  | 0, _ => self_mem_pdSpaceAll f
  | k + 1, hk =>
      iterPDeriv_mem_pdSpaceAll ⟨k, hk⟩ (a ⟨k, hk⟩)
        (monomialPDerivAux_mem_pdSpaceAll a f k (Nat.le_of_succ_le hk))

/-- Every multi-index partial derivative `monomialPDeriv a f` belongs to `pdSpaceAll F f`. -/
theorem monomialPDeriv_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (a : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) :
    monomialPDeriv a f ∈ pdSpaceAll F f :=
  monomialPDerivAux_mem_pdSpaceAll a f n le_rfl

/-- Prefix truncation of `a : Fin n →₀ Nat` keeping only coordinates `< k`. -/
noncomputable def prefixMono {n : Nat} (a : Fin n →₀ Nat) (k : Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun j : Fin n => if j.val < k then a j else 0

/-- Coordinate evaluation of `prefixMono a k`. -/
theorem prefixMono_apply {n : Nat} (a : Fin n →₀ Nat) (k : Nat) (j : Fin n) :
    prefixMono a k j = if j.val < k then a j else 0 := rfl

/-- Exact coefficient formula for `monomialPDerivAux a k hk f`. -/
theorem coeff_monomialPDerivAux {F : Type*} [CommSemiring F] {n : Nat}
    (a : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) :
    ∀ (k : Nat) (hk : k ≤ n) (μ : Fin n →₀ Nat),
      (monomialPDerivAux a k hk f).coeff μ =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
            (Nat.descFactorial (μ j + a j) (a j) : F)) *
          f.coeff (μ + prefixMono a k)
  | 0, _, μ => by
      have hpref : prefixMono a 0 = 0 := by
        ext j; simp [prefixMono_apply]
      have hfilt : (Finset.univ.filter (fun j : Fin n => j.val < 0)) = ∅ := by
        ext j; simp
      rw [monomialPDerivAux, hpref, hfilt, add_zero, Finset.prod_empty, one_mul]
  | k + 1, hk, μ => by
      let idx : Fin n := ⟨k, hk⟩
      have hih := coeff_monomialPDerivAux a f k (Nat.le_of_succ_le hk)
        (μ + Finsupp.single idx (a idx))
      rw [monomialPDerivAux, coeff_iterPDeriv, hih]
      have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
          insert idx (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          idx]
        omega
      have hni : idx ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by simp [idx]
      rw [hfilt, Finset.prod_insert hni, mul_assoc]
      congr 1
      have hprod_eq :
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
            (Nat.descFactorial ((μ + Finsupp.single idx (a idx)) j + a j) (a j) : F)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
            (Nat.descFactorial (μ j + a j) (a j) : F) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        have hne : j ≠ idx := fun h => by
          have : j.val = k := congrArg Fin.val h
          omega
        simp [Finsupp.single_eq_of_ne hne]
      have hadd_eq :
          μ + Finsupp.single idx (a idx) + prefixMono a k = μ + prefixMono a (k + 1) := by
        ext j
        simp only [Finsupp.add_apply, prefixMono_apply]
        by_cases hj : j = idx
        · subst hj
          simp [idx]
        · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          rw [Finsupp.single_eq_of_ne hj, add_zero]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl
      rw [hprod_eq, hadd_eq]

/-- Exact coefficient formula for `monomialPDeriv a f`:
`(monomialPDeriv a f).coeff μ = (∏ i, descFactorial (μ i + a i) (a i)) * f.coeff (μ + a)`. -/
theorem coeff_monomialPDeriv {F : Type*} [CommSemiring F] {n : Nat}
    (a : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) (μ : Fin n →₀ Nat) :
    (monomialPDeriv a f).coeff μ =
      (∏ i : Fin n, (Nat.descFactorial (μ i + a i) (a i) : F)) * f.coeff (μ + a) := by
  have h := coeff_monomialPDerivAux a f n le_rfl μ
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  have hpref : prefixMono a n = a := by
    ext j; simp [prefixMono]
  rw [monomialPDeriv, h, hfilt, hpref]

/-- Under `ringChar F = 0 ∨ d < ringChar F`, every positive natural number `1 ≤ r ≤ d` casts to
a nonzero element of `F`. -/
theorem natCast_ne_zero_of_char_zero_or_lt {F : Type*} [Field F] {d r : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (r : F) ≠ 0 := by
  intro hz
  have hdvd : ringChar F ∣ r := (ringChar.spec F r).mp hz
  rcases hchar with hc0 | hclt
  · rw [hc0, zero_dvd_iff] at hdvd
    omega
  · have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Under `ringChar F = 0 ∨ d < ringChar F`, every falling factorial `Nat.descFactorial m k`
with `k ≤ m ≤ d` casts to a nonzero element of `F`. -/
theorem descFactorial_ne_zero_of_char_zero_or_lt {F : Type*} [Field F] {d m k : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hkm : k ≤ m) (hmd : m ≤ d) :
    (Nat.descFactorial m k : F) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (Nat.le_of_succ_le hkm))
      exact natCast_ne_zero_of_char_zero_or_lt hchar (by omega) (by omega)

/-- **Theorem 1, Part 1 (`FGS18` / inline `[For14, Cor. 4.14]`):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, for every nonzero polynomial
`f : MvPolynomial (Fin n) F` with `f.totalDegree ≤ d`, the cone-size of its `DegLex`-leading
monomial is bounded above by the dimension of its all-orders partial-derivative space:
`coneSize (leadingMonomial f hf) ≤ pdDimAll F f`. -/
theorem coneSize_leadingMonomial_le_pdDimAll {F : Type} [Field F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ d) :
    coneSize (leadingMonomial f hf) ≤ pdDimAll F f := by
  have := pdSpaceAll_finite F f
  let m := leadingMonomial f hf
  have hmdeg : monoDeg m ≤ d := (monoDeg_leadingMonomial_le_totalDegree f hf).trans hdeg
  rw [← card_monomialCone_eq_coneSize m]
  refine card_leadingMonomials_le_finrank (pdSpaceAll F f) (monomialCone m) fun m' hm' => ?_
  have hle : m' ≤ m := mem_monomialCone_iff.mp hm'
  let a : Fin n →₀ Nat := m - m'
  have hm'_add_a : m' + a = m := by
    ext i
    simp only [a, Finsupp.add_apply, Finsupp.tsub_apply]
    exact Nat.add_sub_of_le (hle i)
  let g := monomialPDeriv a f
  have hgV : g ∈ pdSpaceAll F f := monomialPDeriv_mem_pdSpaceAll a f
  have hg_coeff : g.coeff m' ≠ 0 := by
    rw [coeff_monomialPDeriv, hm'_add_a]
    refine mul_ne_zero ?_ (coeff_leadingMonomial_ne_zero f hf)
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hi_eq : m' i + a i = m i := by
      have := DFunLike.congr_fun hm'_add_a i
      simpa using this
    rw [hi_eq]
    refine descFactorial_ne_zero_of_char_zero_or_lt hchar ?_ ((coord_le_monoDeg m i).trans hmdeg)
    have : a i = m i - m' i := rfl
    omega
  have hg_ne : g ≠ 0 := fun hz => hg_coeff (by rw [hz]; simp)
  have hlm_g : leadingMonomial g hg_ne = m' := by
    refine leadingMonomial_eq_of_max g hg_ne hg_coeff fun μ hgt => ?_
    rw [coeff_monomialPDeriv]
    have hgt_add : degLexLT m (μ + a) := by
      rw [← hm'_add_a]
      exact degLexLT_add_right a hgt
    rw [coeff_eq_zero_of_leadingMonomial_degLexLT f hf hgt_add, mul_zero]
  exact ⟨g, hgV, hg_ne, hlm_g⟩

/-- **Characteristic Guard Sharpness Witness for `Theorem 1`:**
Over `ZMod 2` (`ringChar = 2 ≤ d = 2`), `f = X_0^2` satisfies `pderiv 0 f = 0`, hence
`pdDimAll (ZMod 2) (X_0^2) = 1 < 3 = coneSize (Finsupp.single 0 2)`. -/
theorem pdDim_coneSize_char2_sharpness :
    let f : MvPolynomial (Fin 1) (ZMod 2) := (MvPolynomial.X 0) ^ 2
    f ≠ 0 ∧
    MvPolynomial.pderiv 0 f = 0 ∧
    pdDimAll (ZMod 2) f ≤ 1 ∧
    coneSize (Finsupp.single (0 : Fin 1) 2) = 3 := by
  let f : MvPolynomial (Fin 1) (ZMod 2) := (MvPolynomial.X 0) ^ 2
  have hne : f ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : MvPolynomial (Fin 1) (ZMod 2) => p.coeff (Finsupp.single 0 2)) hz
    dsimp only [f] at hc
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
    simp at hc
  have hp0 : MvPolynomial.pderiv 0 f = 0 := by
    have h2 : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
      change ((2 : Nat) : MvPolynomial (Fin 1) (ZMod 2)) = 0
      rw [← map_natCast MvPolynomial.C]
      have : ((2 : Nat) : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    simp [f, h2]
  have hpd_le : pdSpaceAll (ZMod 2) f ≤ Submodule.span (ZMod 2) {f} := by
    refine iSup_le fun k => ?_
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    cases k with
    | zero =>
        dsimp only
        rw [tuplePDeriv_zero]
        exact Submodule.subset_span (Set.mem_singleton f)
    | succ k =>
        have hzero : tuplePDeriv w f = 0 := by
          clear hne
          induction k with
          | zero =>
              rw [tuplePDeriv_succ, tuplePDeriv_zero]
              have h0 : w 0 = 0 := Subsingleton.elim _ _
              rw [h0, hp0]
          | succ k ih =>
              rw [tuplePDeriv_succ, ih (fun j => w j.succ), map_zero]
        dsimp only
        rw [hzero]
        exact Submodule.zero_mem _
  have hdim : pdDimAll (ZMod 2) f ≤ 1 := by
    have hfin : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) ({f} : Set (MvPolynomial (Fin 1) (ZMod 2)))) :=
      Module.Finite.span_of_finite (ZMod 2) (Set.finite_singleton f)
    calc pdDimAll (ZMod 2) f
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({f} : Set (MvPolynomial (Fin 1) (ZMod 2)))) :=
          Submodule.finrank_mono hpd_le
      _ ≤ ({f} : Finset (MvPolynomial (Fin 1) (ZMod 2))).card := by
          simpa using finrank_span_le_card ({f} : Set (MvPolynomial (Fin 1) (ZMod 2)))
      _ = 1 := Finset.card_singleton f
  have hcone : coneSize (Finsupp.single (0 : Fin 1) 2) = 3 := by
    simp [coneSize]
  exact ⟨hne, hp0, hdim, hcone⟩

end LeadingMonomialsAndPD

/-! ## Section 2: Explicit Low-Cone Blackbox Hitting Set (`Theorem 1` & `Corollary 6`) -/

section LowConeHittingSet

/-- Explicit blackbox hitting set for all `n`-variate degree-`≤ d` polynomials whose
partial-derivative dimension is at most `k`, constructed by taking the union of `Lemma 4`
extraction query sets over all monomials of cone-size at most `k`. -/
noncomputable def lowConeHittingSet {F : Type*} [Mul F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (k : Nat) : Finset (Fin n → F) :=
  (allLowConeMonomials n k).biUnion fun e =>
    if he : monoDeg e ≤ d then coneExtractionQuerySet α e he else ∅

/-- Cardinality ceiling for `lowConeHittingSet`:
`|(lowConeHittingSet α k)| ≤ (d + 1) * k * |(allLowConeMonomials n k)|`. -/
theorem card_lowConeHittingSet_le_mul {F : Type*} [Mul F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (k : Nat) :
    (lowConeHittingSet (n := n) α k).card ≤ (d + 1) * k * (allLowConeMonomials n k).card := by
  classical
  calc (lowConeHittingSet (n := n) α k).card
      ≤ ∑ e ∈ allLowConeMonomials n k,
          (if he : monoDeg e ≤ d then coneExtractionQuerySet α e he else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ allLowConeMonomials n k, (d + 1) * k := by
        refine Finset.sum_le_sum fun e he => ?_
        have hck : coneSize e ≤ k := mem_allLowConeMonomials_iff.mp he
        split_ifs with hdeg
        · exact (card_coneExtractionQuerySet_le α e hdeg).trans (Nat.mul_le_mul_left _ hck)
        · simp
    _ = (allLowConeMonomials n k).card * ((d + 1) * k) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (d + 1) * k * (allLowConeMonomials n k).card := by ring

/-- Exact rational cardinality bound of `Theorem 1`:
`|(lowConeHittingSet α k)| ≤ (d + 1) * supportCountBound n k * k^3`. -/
theorem card_lowConeHittingSet_le_rat {F : Type*} [Mul F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (k : Nat) :
    ((lowConeHittingSet (n := n) α k).card : ℚ) ≤
      (d + 1 : ℚ) * supportCountBound n k * (k : ℚ) ^ 3 := by
  have h1 : ((lowConeHittingSet (n := n) α k).card : ℚ) ≤
      ((d + 1 : ℚ) * (k : ℚ)) * ((allLowConeMonomials n k).card : ℚ) := by
    have h := card_lowConeHittingSet_le_mul (n := n) α k
    have hq : ((lowConeHittingSet (n := n) α k).card : ℚ) ≤
        (((d + 1) * k * (allLowConeMonomials n k).card : Nat) : ℚ) := by exact_mod_cast h
    exact hq.trans (le_of_eq (by push_cast; ring))
  have h2 := lemma5_card_allLowConeMonomials_le n k
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (d + 1 : ℚ) * (k : ℚ))
  exact (h1.trans h3).trans (le_of_eq (by ring))

/-- **Theorem 1 (Forbes–Ghosh–Saxena 2018, Low-Cone Blackbox PIT for Bounded `∂*`-Dimension):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F` and any `d + 1` distinct points
`α : Fin (d + 1) → F`, `lowConeHittingSet α k` has size at most
`(d + 1) * supportCountBound n k * k^3` and hits every nonzero `n`-variate degree-`≤ d`
polynomial `f` with `pdDimAll F f ≤ k`. -/
theorem theorem1_lowCone_blackbox_pit {F : Type} [Field F] [DecidableEq F] {n d k : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    {α : Fin (d + 1) → F} (hα : Function.Injective α) :
    ((lowConeHittingSet (n := n) α k).card : ℚ) ≤
      (d + 1 : ℚ) * supportCountBound n k * (k : ℚ) ^ 3 ∧
    ∀ f : MvPolynomial (Fin n) F,
      f.totalDegree ≤ d → pdDimAll F f ≤ k → f ≠ 0 →
      ∃ x ∈ lowConeHittingSet (n := n) α k, MvPolynomial.eval x f ≠ 0 := by
  refine ⟨card_lowConeHittingSet_le_rat (n := n) α k, fun f hdeg hpd hne => ?_⟩
  let m := leadingMonomial f hne
  have hcone : coneSize m ≤ k := (coneSize_leadingMonomial_le_pdDimAll hchar f hne hdeg).trans hpd
  have hm_mem : m ∈ allLowConeMonomials n k := mem_allLowConeMonomials_iff.mpr hcone
  have hm_deg : monoDeg m ≤ d := (monoDeg_leadingMonomial_le_totalDegree f hne).trans hdeg
  obtain ⟨x, hxQ, hxeval⟩ := exists_query_eval_ne_zero_of_coeff_ne_zero hα hm_deg hdeg
    (coeff_leadingMonomial_ne_zero f hne)
  refine ⟨x, ?_, hxeval⟩
  unfold lowConeHittingSet
  refine Finset.mem_biUnion.mpr ⟨m, hm_mem, ?_⟩
  simp [hm_deg, hxQ]

/-- **Corollary 6 (Forbes–Ghosh–Saxena 2018, Poly-Size Blackbox PIT for Log-Variate Circuits):**
Whenever `n ≤ c * Nat.log 2 k` (`1 ≤ c`, `2 ≤ k`), `lowConeHittingSet α k` has strictly
polynomial size `(d + 1) * k ^ (Nat.clog 2 (3 * c) + 3)` and hits every nonzero `n`-variate
degree-`≤ d` polynomial with `pdDimAll F f ≤ k`. -/
theorem corollary6_logVariate_poly_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    {n d k c : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    (hc : 1 ≤ c) (hk : 2 ≤ k) (hn : n ≤ c * Nat.log 2 k)
    {α : Fin (d + 1) → F} (hα : Function.Injective α) :
    (lowConeHittingSet (n := n) α k).card ≤ (d + 1) * k ^ (Nat.clog 2 (3 * c) + 3) ∧
    ∀ f : MvPolynomial (Fin n) F,
      f.totalDegree ≤ d → pdDimAll F f ≤ k → f ≠ 0 →
      ∃ x ∈ lowConeHittingSet (n := n) α k, MvPolynomial.eval x f ≠ 0 := by
  have hcard : (lowConeHittingSet (n := n) α k).card ≤ (d + 1) * k ^ (Nat.clog 2 (3 * c) + 3) := by
    have h1 := card_lowConeHittingSet_le_mul (n := n) α k
    have h2 := (card_allLowConeMonomials_logVariate_le hc hk hn).2
    calc (lowConeHittingSet (n := n) α k).card
        ≤ (d + 1) * k * (allLowConeMonomials n k).card := h1
      _ ≤ (d + 1) * k * k ^ (Nat.clog 2 (3 * c) + 2) := Nat.mul_le_mul_left _ h2
      _ = (d + 1) * k ^ (Nat.clog 2 (3 * c) + 3) := by
          rw [mul_assoc, ← pow_succ']
  exact ⟨hcard, (theorem1_lowCone_blackbox_pit hchar hα).2⟩

end LowConeHittingSet

/-! ## Section 3: Reverse-RREF + Strict Rearrangement Variable Reduction (`Lemma 8`) -/

section VariableReductionFamily

/-- Every non-identity permutation on `Fin r` has an inversion `a < b` with `σ b < σ a`. -/
theorem exists_inversion_of_perm_ne_one {r : Nat} {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    ∃ a b : Fin r, a < b ∧ σ b < σ a := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono σ := fun a b hab =>
    lt_of_le_of_ne (hno a b hab) (fun heq => ne_of_lt hab (σ.injective heq))
  have hid : ∀ i : Fin r, σ i = i := by
    have hle : ∀ i : Fin r, i.val ≤ (σ i).val := by
      intro i
      rcases i with ⟨v, hv⟩
      induction v with
      | zero => exact Nat.zero_le _
      | succ v ih =>
          have hprev : v ≤ (σ ⟨v, Nat.lt_of_succ_lt hv⟩).val := ih (Nat.lt_of_succ_lt hv)
          have hstep : (σ ⟨v, Nat.lt_of_succ_lt hv⟩).val < (σ ⟨v + 1, hv⟩).val :=
            hstrict (show (⟨v, Nat.lt_of_succ_lt hv⟩ : Fin r) < ⟨v + 1, hv⟩ from Nat.lt_succ_self v)
          change v + 1 ≤ (σ ⟨v + 1, hv⟩).val
          omega
    have hsum_eq : ∑ i : Fin r, (σ i).val = ∑ i : Fin r, i.val :=
      Equiv.sum_comp σ (fun i : Fin r => i.val)
    intro i
    apply Fin.ext
    by_contra hne
    have hlt : i.val < (σ i).val := lt_of_le_of_ne (hle i) (Ne.symm hne)
    have hsum_lt : ∑ j : Fin r, j.val < ∑ j : Fin r, (σ j).val :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  exact hσ (Equiv.ext hid)

/-- **Strict Rearrangement Inequality on `Fin r`:**
For any strictly increasing sequence `p : Fin r → Nat` and any non-identity permutation
`σ : Equiv.Perm (Fin r)`,
`∑ a, (p a + 1) * ((σ a).val + 1) < ∑ a, (p a + 1) * (a.val + 1)`. -/
theorem strict_rearrangement_fin {r : Nat} {p : Fin r → Nat} (hp : StrictMono p)
    {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    (∑ a : Fin r, (p a + 1) * ((σ a).val + 1)) <
      ∑ a : Fin r, (p a + 1) * (a.val + 1) := by
  classical
  let score (τ : Equiv.Perm (Fin r)) : Nat := ∑ a : Fin r, (p a + 1) * ((τ a).val + 1)
  have hstep_up : ∀ τ : Equiv.Perm (Fin r), τ ≠ 1 → ∃ τ' : Equiv.Perm (Fin r), score τ < score τ' := by
    intro τ hτ
    obtain ⟨a, b, hab, hinv⟩ := exists_inversion_of_perm_ne_one hτ
    let τ' : Equiv.Perm (Fin r) := τ * Equiv.swap a b
    refine ⟨τ', ?_⟩
    have hne : a ≠ b := ne_of_lt hab
    have hsplit : ∀ f : Fin r → Nat,
        ∑ x : Fin r, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
      intro f
      have ha : a ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ a
      have hb : b ∈ (Finset.univ : Finset (Fin r)).erase a :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase Finset.univ f ha,
        ← Finset.add_sum_erase (Finset.univ.erase a) f hb, add_assoc]
    have hrest :
        ∑ x ∈ (Finset.univ.erase a).erase b, (p x + 1) * ((τ x).val + 1) =
        ∑ x ∈ (Finset.univ.erase a).erase b, (p x + 1) * ((τ' x).val + 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [τ', Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hτ'a : τ' a = τ b := by simp [τ']
    have hτ'b : τ' b = τ a := by simp [τ']
    change score τ < score τ'
    unfold score
    rw [hsplit (fun x => (p x + 1) * ((τ x).val + 1)),
      hsplit (fun x => (p x + 1) * ((τ' x).val + 1)), hrest, hτ'a, hτ'b]
    have hpa : p a < p b := hp hab
    have hval : (τ b).val < (τ a).val := hinv
    nlinarith
  obtain ⟨τMax, _, hτMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin r))) score
      ⟨1, Finset.mem_univ 1⟩
  have hmax_one : τMax = 1 := by
    by_contra hne
    obtain ⟨τ', hlt⟩ := hstep_up τMax hne
    have hle := hτMax τ' (Finset.mem_univ τ')
    omega
  obtain ⟨σ', hσlt⟩ := hstep_up σ hσ
  have hle := hτMax σ' (Finset.mem_univ σ')
  rw [hmax_one] at hle
  exact lt_of_lt_of_le hσlt hle

/-- **Right-Echelon Row Reduction (`exists_rightEchelon_reduction`):**
Over **any** field `F`, every `r × n` matrix `B` with linearly independent rows can be left-
multiplied by an invertible `r × r` matrix `E` (`E.det ≠ 0`) so that `B' = E * B` has strictly
increasing rightmost-nonzero pivots `p : Fin r → Fin n` with `B' a (p a) = 1` and
`B' a j = 0` for all `j > p a`. -/
theorem exists_rightEchelon_reduction {F : Type*} [Field F] :
    ∀ {r n : Nat} (B : Matrix (Fin r) (Fin n) F),
      LinearIndependent F (fun a : Fin r => B a) →
      ∃ (E : Matrix (Fin r) (Fin r) F) (p : Fin r → Fin n),
        E.det ≠ 0 ∧ StrictMono p ∧
        (∀ a : Fin r, (E * B) a (p a) = 1) ∧
        (∀ a : Fin r, ∀ j : Fin n, p a < j → (E * B) a j = 0)
  | 0, _, _, _ =>
      ⟨1, Fin.elim0, by simp, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | m + 1, n, B, hli => by
      classical
      -- Step 1: pick the rightmost column `jStar` having any nonzero entry in `B`.
      let nzCols : Finset (Fin n) := Finset.univ.filter fun j => ∃ a : Fin (m + 1), B a j ≠ 0
      have hnzNonempty : nzCols.Nonempty := by
        have hrow0 : B 0 ≠ 0 := hli.ne_zero 0
        have hex : ∃ j : Fin n, B 0 j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hrow0 (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, 0, hj⟩⟩
      let jStar : Fin n := nzCols.max' hnzNonempty
      have hjStarMem : jStar ∈ nzCols := Finset.max'_mem nzCols hnzNonempty
      obtain ⟨aStar, haStar⟩ := (Finset.mem_filter.mp hjStarMem).2
      have hrightZero : ∀ a : Fin (m + 1), ∀ j : Fin n, jStar < j → B a j = 0 := by
        intro a j hgt
        by_contra hne
        have hjMem : j ∈ nzCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, hne⟩
        exact not_le_of_gt hgt (Finset.le_max' nzCols j hjMem)
      -- Step 2: swap row `aStar` to `Fin.last m`, scale to 1 at `jStar`, clear `jStar` above it.
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        fun a b => if b = Equiv.swap aStar (Fin.last m) a then 1 else 0
      have hPdet : P.det ≠ 0 := by
        have hPeq : P = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix
            id (Equiv.swap aStar (Fin.last m)) := by
          ext a b
          simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          have hiff : b = Equiv.swap aStar (Fin.last m) a ↔ a = Equiv.swap aStar (Fin.last m) b := by
            constructor <;> intro h <;> rw [h, Equiv.swap_apply_self]
          exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
        rw [hPeq, Matrix.det_permute', Matrix.det_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap aStar (Fin.last m))) with hs | hs <;>
          simp [hs]
      let B1 : Matrix (Fin (m + 1)) (Fin n) F := P * B
      have hB1_apply : ∀ a j, B1 a j = B (Equiv.swap aStar (Fin.last m) a) j := by
        intro a j
        change (P * B) a j = _
        rw [Matrix.mul_apply]
        simp [P]
      have hB1_last : B1 (Fin.last m) jStar = B aStar jStar := by
        rw [hB1_apply, Equiv.swap_apply_right]
      let cInv : F := (B aStar jStar)⁻¹
      have hcInv : cInv ≠ 0 := inv_ne_zero haStar
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        Matrix.diagonal fun a => if a = Fin.last m then cInv else 1
      have hDdet : D.det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
        split_ifs
        · exact hcInv
        · exact one_ne_zero
      let B2 : Matrix (Fin (m + 1)) (Fin n) F := D * B1
      have hB2_last : B2 (Fin.last m) jStar = 1 := by
        simp [B2, D, Matrix.diagonal_mul, hB1_last, cInv, inv_mul_cancel₀ haStar]
      have hB2_right : ∀ a j, jStar < j → B2 a j = 0 := by
        intro a j hgt
        simp [B2, D, Matrix.diagonal_mul, hB1_apply, hrightZero _ _ hgt]
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        fun a b =>
          if a = b then 1
          else if b = Fin.last m then -B2 a jStar
          else 0
      have hU_upper : U.BlockTriangular id := by
        intro a b hab
        have hne : a ≠ b := ne_of_gt hab
        have hbl : b ≠ Fin.last m := fun h => by
          subst h
          exact not_lt_of_ge (Fin.le_last a) hab
        simp [U, hne, hbl]
      have hUdet : U.det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular hU_upper]
        have hdiag : ∀ a : Fin (m + 1), U a a = 1 := fun a => by simp [U]
        simp [hdiag]
      let E1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F := U * (D * P)
      have hE1det : E1.det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero hUdet (mul_ne_zero hDdet hPdet)
      let C : Matrix (Fin (m + 1)) (Fin n) F := E1 * B
      have hC_eq : C = U * B2 := by
        simp [C, E1, B2, B1, Matrix.mul_assoc]
      have hC_last : C (Fin.last m) jStar = 1 := by
        rw [hC_eq, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
        · simp [U, hB2_last]
        · intro b _ hne
          simp [U, hne, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hC_last_right : ∀ j, jStar < j → C (Fin.last m) j = 0 := by
        intro j hgt
        rw [hC_eq, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hB2_right b j hgt, mul_zero]
      have hC_top_ge : ∀ a : Fin m, ∀ j : Fin n, jStar ≤ j → C a.castSucc j = 0 := by
        intro a j hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hC_eq, Matrix.mul_apply]
          have hne_last : a.castSucc ≠ Fin.last m := Fin.castSucc_ne_last a
          have hsum :
              (∑ b : Fin (m + 1), U a.castSucc b * B2 b jStar) =
                U a.castSucc a.castSucc * B2 a.castSucc jStar +
                  U a.castSucc (Fin.last m) * B2 (Fin.last m) jStar := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a.castSucc),
              ← Finset.add_sum_erase (Finset.univ.erase a.castSucc) _
                (Finset.mem_erase.mpr ⟨hne_last.symm, Finset.mem_univ (Fin.last m)⟩),
              ← add_assoc]
            have hrest :
                ∑ b ∈ (Finset.univ.erase a.castSucc).erase (Fin.last m),
                  U a.castSucc b * B2 b jStar = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              have hb1 : b ≠ Fin.last m := (Finset.mem_erase.mp hb).1
              have hb2 : b ≠ a.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              simp [U, hb2.symm, hb1]
            rw [hrest, add_zero]
          rw [hsum]
          simp [U, hne_last, hB2_last]
        · rw [hC_eq, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hB2_right b j hgt, mul_zero]
      -- Step 3: apply IH to the top `m` rows of `C`.
      have hC_li : LinearIndependent F (fun a : Fin (m + 1) => C a) := by
        rw [Fintype.linearIndependent_iff]
        intro v hv
        have hvec : (v ᵥ* E1) ᵥ* B = 0 := by
          rw [Matrix.vecMul_vecMul]
          ext j
          have := congrFun hv j
          simpa [C, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hvE1 : v ᵥ* E1 = 0 := by
          have h := (Fintype.linearIndependent_iff.mp hli) (v ᵥ* E1)
          have hsum : ∑ a : Fin (m + 1), (v ᵥ* E1) a • B a = 0 := by
            ext j
            have := congrFun hvec j
            simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
          exact funext (h hsum)
        have hunit : IsUnit E1.det := isUnit_iff_ne_zero.mpr hE1det
        have hmul := congrArg (fun w => w ᵥ* E1⁻¹) hvE1
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv E1 hunit, Matrix.vecMul_one,
          Matrix.zero_vecMul] at hmul
        intro a
        exact congrFun hmul a
      let Ctop : Matrix (Fin m) (Fin n) F := fun a j => C a.castSucc j
      have hCtop_li : LinearIndependent F (fun a : Fin m => Ctop a) :=
        hC_li.comp Fin.castSucc (Fin.castSucc_injective m)
      obtain ⟨Etop, ptop, hEtop_det, hptop_mono, hptop_one, hptop_zero⟩ :=
        exists_rightEchelon_reduction Ctop hCtop_li
      have hptop_lt : ∀ a : Fin m, ptop a < jStar := by
        intro a
        by_contra hge
        push Not at hge
        have h0 : (Etop * Ctop) a (ptop a) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          dsimp only [Ctop]
          rw [hC_top_ge b (ptop a) hge, mul_zero]
        have h1 := hptop_one a
        rw [h0] at h1
        exact zero_ne_one h1
      -- Step 4: assemble block-diagonal `E2 = diag(Etop, 1)` and `E = E2 * E1`.
      let E2 : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        fun a b =>
          Fin.lastCases
            (Fin.lastCases 1 (fun _ => 0) b)
            (fun a' => Fin.lastCases 0 (fun b' => Etop a' b') b)
            a
      have hE2_det : E2.det ≠ 0 := by
        -- Compute `E2.det = Etop.det` via Laplace expansion along the last row `Fin.last m`.
        rw [Matrix.det_succ_row E2 (Fin.last m)]
        have hsum :
            (∑ j : Fin (m + 1), (-1 : F) ^ ((Fin.last m : Nat) + (j : Nat)) *
              E2 (Fin.last m) j * (E2.submatrix (Fin.last m).succAbove j.succAbove).det) =
            (-1 : F) ^ (m + m) * 1 * Etop.det := by
          rw [Finset.sum_eq_single (Fin.last m)]
          · have hlast : E2 (Fin.last m) (Fin.last m) = 1 := by simp [E2]
            have hsub : E2.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = Etop := by
              ext a b
              rw [Matrix.submatrix_apply, Fin.succAbove_last]
              simp [E2]
            rw [hlast, hsub]
            rfl
          · intro j _ hne
            have hjlt : j.val < m := by
              have hne_val : j.val ≠ m := fun h => hne (Fin.ext (by simpa using h))
              omega
            have hj : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
            rcases hj with ⟨j', rfl⟩
            have h0 : E2 (Fin.last m) j'.castSucc = 0 := by simp [E2]
            rw [h0, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        have hsign : (-1 : F) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [hsign, one_mul, one_mul]
        exact hEtop_det
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) F := E2 * E1
      let p : Fin (m + 1) → Fin n := Fin.snoc ptop jStar
      refine ⟨E, p, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul]
        exact mul_ne_zero hE2_det hE1det
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab
          exact absurd hab (not_lt_of_ge (Fin.le_last b))
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · intro _
            simp only [p, Fin.snoc_castSucc, Fin.snoc_last]
            exact hptop_lt a'
          · intro hab'
            simp only [p, Fin.snoc_castSucc]
            exact hptop_mono (Fin.castSucc_lt_castSucc_iff.mp hab')
      · intro a
        have hEB : E * B = E2 * C := by simp [E, C, Matrix.mul_assoc]
        rw [hEB]
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simp only [p, Fin.snoc_last, Matrix.mul_apply]
          rw [Finset.sum_eq_single (Fin.last m)]
          · simp [E2, hC_last]
          · intro b _ hne
            have hblt : b.val < m := by
              have hne_val : b.val ≠ m := fun h => hne (Fin.ext (by simpa using h))
              omega
            have hb : ∃ b' : Fin m, b = b'.castSucc := ⟨⟨b.val, hblt⟩, Fin.ext rfl⟩
            rcases hb with ⟨b', rfl⟩
            simp [E2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [p, Fin.snoc_castSucc, Matrix.mul_apply]
          rw [Fin.sum_univ_castSucc]
          have hlast0 : E2 a'.castSucc (Fin.last m) * C (Fin.last m) (ptop a') = 0 := by
            simp [E2]
          rw [hlast0, add_zero]
          have htop : (∑ b' : Fin m, E2 a'.castSucc b'.castSucc * C b'.castSucc (ptop a')) =
              (Etop * Ctop) a' (ptop a') := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun b' _ => ?_
            simp [E2, Ctop]
          rw [htop]
          exact hptop_one a'
      · intro a j
        have hEB : E * B = E2 * C := by simp [E, C, Matrix.mul_assoc]
        rw [hEB]
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hgt
          simp only [p, Fin.snoc_last] at hgt
          rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
          · simp [E2, hC_last_right j hgt]
          · intro b _ hne
            have hblt : b.val < m := by
              have hne_val : b.val ≠ m := fun h => hne (Fin.ext (by simpa using h))
              omega
            have hb : ∃ b' : Fin m, b = b'.castSucc := ⟨⟨b.val, hblt⟩, Fin.ext rfl⟩
            rcases hb with ⟨b', rfl⟩
            simp [E2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro hgt
          simp only [p, Fin.snoc_castSucc] at hgt
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          have hlast0 : E2 a'.castSucc (Fin.last m) * C (Fin.last m) j = 0 := by
            simp [E2]
          rw [hlast0, add_zero]
          have htop : (∑ b' : Fin m, E2 a'.castSucc b'.castSucc * C b'.castSucc j) =
              (Etop * Ctop) a' j := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun b' _ => ?_
            simp [E2, Ctop]
          rw [htop]
          exact hptop_zero a' j hgt

/-- Parameterized Vandermonde curve matrix `M(t)_{j, u} = t^{(j+1)(u+1)}` over `Polynomial F`. -/
noncomputable def vandermondeCurveMat (F : Type*) [CommSemiring F] (n r : Nat) :
    Matrix (Fin n) (Fin r) (Polynomial F) :=
  Matrix.of fun j u => Polynomial.X ^ ((j.val + 1) * (u.val + 1))

/-- Evaluated Vandermonde curve matrix `M(t)_{j, u} = t^{(j+1)(u+1)}` at a scalar `t : F`. -/
def vandermondeCurveMatEval {F : Type*} [CommSemiring F] (n r : Nat) (t : F) :
    Matrix (Fin n) (Fin r) F :=
  Matrix.of fun j u => t ^ ((j.val + 1) * (u.val + 1))

/-- Evaluating `vandermondeCurveMat F n r` entrywise at `t : F` yields `vandermondeCurveMatEval`. -/
theorem map_eval_vandermondeCurveMat {F : Type*} [CommSemiring F] (n r : Nat) (t : F) :
    (vandermondeCurveMat F n r).map (Polynomial.evalRingHom t) =
      vandermondeCurveMatEval n r t := by
  ext j u
  simp [vandermondeCurveMat, vandermondeCurveMatEval]

/-- **Core Nonvanishing Lemma (`Lemma 8` Repair, Characteristic-Free):**
For **any** field `F` (arbitrary characteristic, including `char F = 2`) and any `r × n` matrix `B`
with linearly independent rows, the polynomial `det ((B.map Polynomial.C) * vandermondeCurveMat F n r)`
is nonzero and has `natDegree ≤ n * r ^ 2`. -/
theorem det_mul_vandermondeCurveMat_ne_zero_and_deg_le {F : Type*} [Field F] {r n : Nat}
    (B : Matrix (Fin r) (Fin n) F) (hli : LinearIndependent F (fun a : Fin r => B a)) :
    let P : Polynomial F := ((B.map Polynomial.C) * vandermondeCurveMat F n r).det
    P ≠ 0 ∧ P.natDegree ≤ n * r ^ 2 := by
  classical
  obtain ⟨E, p, hEdet, hp_mono, hp_one, hp_zero⟩ := exists_rightEchelon_reduction B hli
  let B' : Matrix (Fin r) (Fin n) F := E * B
  let A : Matrix (Fin r) (Fin r) (Polynomial F) :=
    (B'.map Polynomial.C) * vandermondeCurveMat F n r
  -- Entry `(a, u)` of `A` has exact degree `(p a + 1) * (u + 1)` and leading coeff `1`.
  have hA_deg_lc : ∀ (a u : Fin r),
      (A a u).natDegree = ((p a).val + 1) * (u.val + 1) ∧
      (A a u).coeff (((p a).val + 1) * (u.val + 1)) = 1 := by
    intro a u
    have hcoeff : ∀ k : Nat, (A a u).coeff k =
        ∑ j : Fin n, if (j.val + 1) * (u.val + 1) = k then B' a j else 0 := by
      intro k
      simp only [A, Matrix.mul_apply, Matrix.map_apply, vandermondeCurveMat, Matrix.of_apply,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : (j.val + 1) * (u.val + 1) = k
      · simp [h1]
      · simp [h1, Ne.symm h1]
    have htop : (A a u).coeff (((p a).val + 1) * (u.val + 1)) = 1 := by
      rw [hcoeff, Finset.sum_eq_single (p a)]
      · simp [B', hp_one a]
      · intro j _ hne
        have hneq : (j.val + 1) * (u.val + 1) ≠ ((p a).val + 1) * (u.val + 1) := by
          intro heq
          have hval : j.val + 1 = (p a).val + 1 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) heq
          exact hne (Fin.ext (by omega))
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgt0 : ∀ k : Nat, ((p a).val + 1) * (u.val + 1) < k → (A a u).coeff k = 0 := by
      intro k hk
      rw [hcoeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · have hjgt : p a < j := by
          by_contra hle
          push Not at hle
          have hle_val : j.val + 1 ≤ (p a).val + 1 := Nat.succ_le_succ hle
          have hmul := Nat.mul_le_mul_right (u.val + 1) hle_val
          omega
        exact hp_zero a j hjgt
      · rfl
    have hdeg_le : (A a u).natDegree ≤ ((p a).val + 1) * (u.val + 1) :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt0
    have hdeg_ge : ((p a).val + 1) * (u.val + 1) ≤ (A a u).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (htop.symm ▸ one_ne_zero)
    exact ⟨le_antisymm hdeg_le hdeg_ge, htop⟩
  let DStar : Nat := ∑ a : Fin r, ((p a).val + 1) * (a.val + 1)
  -- Expand `A.det` via Leibniz formula: `σ = 1` gives coeff `1` at `DStar`, `σ ≠ 1` has degree `< DStar`.
  have hprod_id : (∏ a : Fin r, A a a).natDegree = DStar ∧
      (∏ a : Fin r, A a a).coeff DStar = 1 := by
    have hmonic : ∀ a : Fin r, (A a a).Monic := fun a => by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, (hA_deg_lc a a).1, (hA_deg_lc a a).2]
    have hprod_monic : (∏ a : Fin r, A a a).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ (fun a _ => hmonic a)
    have hprod_deg : (∏ a : Fin r, A a a).natDegree = DStar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => hmonic a)]
      exact Finset.sum_congr rfl fun a _ => (hA_deg_lc a a).1
    refine ⟨hprod_deg, ?_⟩
    rw [← hprod_deg, ← Polynomial.leadingCoeff]
    exact hprod_monic.leadingCoeff
  have hterm_deg_lt : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, A (σ a) a).natDegree < DStar := by
    intro σ hσ
    have hsmul_le : ((Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, A (σ a) a).natDegree ≤
        (∏ a : Fin r, A (σ a) a).natDegree := by
      rw [zsmul_eq_mul]
      have h1 : ((Equiv.Perm.sign σ : ℤ) : Polynomial F) =
          Polynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
      rw [h1]
      exact Polynomial.natDegree_C_mul_le _ _
    have hprod_le : (∏ a : Fin r, A (σ a) a).natDegree ≤
        ∑ a : Fin r, ((p (σ a)).val + 1) * (a.val + 1) := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      exact le_of_eq (Finset.sum_congr rfl fun a _ => (hA_deg_lc (σ a) a).1)
    have hreidx : ∑ a : Fin r, ((p (σ a)).val + 1) * (a.val + 1) =
        ∑ a : Fin r, ((p a).val + 1) * ((σ⁻¹ a).val + 1) := by
      refine Equiv.sum_comp σ.symm (fun a => ((p (σ a)).val + 1) * (a.val + 1)) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun a _ => by simp
    have hinv_ne : σ⁻¹ ≠ 1 := fun h => hσ (inv_eq_one.mp h)
    have hstrict := strict_rearrangement_fin (p := fun a => (p a).val)
      (fun a b hab => hp_mono hab) hinv_ne
    exact lt_of_le_of_lt (hsmul_le.trans (hprod_le.trans (le_of_eq hreidx))) hstrict
  have hAdet_coeff : A.det.coeff DStar = 1 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
    · simpa using hprod_id.2
    · intro σ _ hne
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hterm_deg_lt σ hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAdet_deg_le : A.det.natDegree ≤ DStar := by
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun σ _ => ?_
    by_cases hσ : σ = 1
    · subst hσ
      simpa using le_of_eq hprod_id.1
    · exact le_of_lt (hterm_deg_lt σ hσ)
  have hDStar_le : DStar ≤ n * r ^ 2 := by
    have hle1 : DStar ≤ ∑ _a : Fin r, n * r := by
      refine Finset.sum_le_sum fun a _ => ?_
      exact Nat.mul_le_mul (Nat.succ_le_of_lt (p a).isLt) (Nat.succ_le_of_lt a.isLt)
    calc DStar
        ≤ ∑ _a : Fin r, n * r := hle1
      _ = r * (n * r) := by simp
      _ = n * r ^ 2 := by ring
  -- Relate `A.det` back to `((B.map C) * M(t)).det` via `A = (E.map C) * ((B.map C) * M(t))`.
  have hA_factor : A = (E.map Polynomial.C) * ((B.map Polynomial.C) * vandermondeCurveMat F n r) := by
    have hmap : B'.map Polynomial.C = (E.map Polynomial.C) * (B.map Polynomial.C) := by
      simp [B', Matrix.map_mul]
    rw [← Matrix.mul_assoc, ← hmap]
  have hdet_eq : A.det =
      Polynomial.C E.det * ((B.map Polynomial.C) * vandermondeCurveMat F n r).det := by
    rw [hA_factor, Matrix.det_mul]
    have hmapE : (E.map Polynomial.C).det = Polynomial.C E.det := by
      change (Polynomial.C.mapMatrix E).det = Polynomial.C E.det
      exact (RingHom.map_det Polynomial.C E).symm
    rw [hmapE]
  have hP_ne : ((B.map Polynomial.C) * vandermondeCurveMat F n r).det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet_eq
    have h0 : A.det.coeff DStar = 0 := by rw [hdet_eq]; simp
    rw [hAdet_coeff] at h0
    exact one_ne_zero h0
  have hP_deg : ((B.map Polynomial.C) * vandermondeCurveMat F n r).det.natDegree ≤ n * r ^ 2 := by
    have hdeg_eq : A.det.natDegree =
        ((B.map Polynomial.C) * vandermondeCurveMat F n r).det.natDegree := by
      rw [hdet_eq, Polynomial.natDegree_C_mul hEdet]
    rw [← hdeg_eq]
    exact hAdet_deg_le.trans hDStar_le
  exact ⟨hP_ne, hP_deg⟩

/-- Existence of a rank-preserving scalar `t = β idx` among any `n * r^2 + 1` distinct field
elements (`Lemma 8`, matrix form). -/
theorem exists_vandermonde_rank_preserving_point {F : Type*} [Field F] {r' r n : Nat}
    (hr : r' ≤ r) (B : Matrix (Fin r') (Fin n) F)
    (hli : LinearIndependent F (fun a : Fin r' => B a))
    {β : Fin (n * r ^ 2 + 1) → F} (hβ : Function.Injective β) :
    ∃ idx : Fin (n * r ^ 2 + 1),
      (B * vandermondeCurveMatEval n r' (β idx)).det ≠ 0 := by
  classical
  let P : Polynomial F := ((B.map Polynomial.C) * vandermondeCurveMat F n r').det
  obtain ⟨hPne, hPdeg⟩ := det_mul_vandermondeCurveMat_ne_zero_and_deg_le B hli
  have hPdeg_r : P.natDegree ≤ n * r ^ 2 :=
    hPdeg.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hr 2))
  have hcard_lt : P.roots.card < (Finset.univ : Finset (Fin (n * r ^ 2 + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.card_roots' P) (Nat.lt_succ_of_le hPdeg_r)
  have hex : ∃ idx : Fin (n * r ^ 2 + 1), Polynomial.eval (β idx) P ≠ 0 := by
    by_contra hall
    push Not at hall
    let img : Finset F := Finset.univ.image β
    have hsub : img ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hall idx
    have himg_card : img.card = n * r ^ 2 + 1 := by
      rw [Finset.card_image_of_injective _ hβ, Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    rw [himg_card] at hle
    have hle2 := hle.trans (Polynomial.card_roots' P)
    omega
  obtain ⟨idx, hidx⟩ := hex
  refine ⟨idx, ?_⟩
  have heval_det : Polynomial.eval (β idx) P = (B * vandermondeCurveMatEval n r' (β idx)).det := by
    change Polynomial.evalRingHom (β idx) P = _
    unfold P
    rw [RingHom.map_det]
    change (((B.map Polynomial.C) * vandermondeCurveMat F n r').map
      (Polynomial.evalRingHom (β idx))).det = _
    rw [Matrix.map_mul, map_eval_vandermondeCurveMat]
    have hBmap : (B.map Polynomial.C).map (Polynomial.evalRingHom (β idx)) = B := by
      ext a j
      simp
    rw [hBmap]
  rwa [← heval_det]

/-- Homogeneous linear form `∑ u, C (v u) * X u` in `r` variables. -/
noncomputable def homogLinPoly {F : Type*} [CommSemiring F] {r : Nat} (v : Fin r → F) :
    MvPolynomial (Fin r) F :=
  ∑ u : Fin r, MvPolynomial.C (v u) * MvPolynomial.X u

/-- **Inline Linear-Form Algebraic Independence (Characteristic-Free):**
If the rows of `A : Matrix (Fin r') (Fin r) F` are linearly independent, then the algebra
homomorphism `MvPolynomial.aeval (fun a => homogLinPoly (A a))` is **injective**. -/
theorem aeval_homogLinPoly_injective_of_linearIndependent {F : Type*} [Field F] {r' r : Nat}
    (A : Matrix (Fin r') (Fin r) F)
    (hli : LinearIndependent F (fun a : Fin r' => A a)) :
    Function.Injective (MvPolynomial.aeval (R := F) (fun a : Fin r' => homogLinPoly (A a))) := by
  classical
  -- Construct a right inverse `R : Matrix (Fin r) (Fin r') F` with `A * R = 1` via right-echelon.
  obtain ⟨E, p, hEdet, hp_mono, hp_one, hp_zero⟩ := exists_rightEchelon_reduction A hli
  -- Even simpler: `A.submatrix id p` is invertible because `(E * A).submatrix id p` is lower-triangular
  -- with `1`s on the diagonal!
  let Ap : Matrix (Fin r') (Fin r') F := A.submatrix id p
  let EAp : Matrix (Fin r') (Fin r') F := (E * A).submatrix id p
  have hEAp_lower : EAp.BlockTriangular OrderDual.toDual := by
    intro a b hab
    exact hp_zero a (p b) (hp_mono hab)
  have hEAp_det : EAp.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular EAp hEAp_lower]
    refine Finset.prod_eq_one fun a _ => hp_one a
  have hAp_det : Ap.det ≠ 0 := by
    have hfac : EAp = E * Ap := by
      ext a b
      simp [EAp, Ap, Matrix.mul_apply]
    intro hz
    rw [hfac, Matrix.det_mul, hz, mul_zero] at hEAp_det
    exact zero_ne_one hEAp_det
  let ApInv : Matrix (Fin r') (Fin r') F := Ap⁻¹
  have hAp_mul : Ap * ApInv = 1 := Matrix.mul_nonsing_inv Ap (isUnit_iff_ne_zero.mpr hAp_det)
  -- Embed `ApInv` into `R : Matrix (Fin r) (Fin r') F` supported on rows `p b`.
  let R : Matrix (Fin r) (Fin r') F := fun u c =>
    if h : ∃ b : Fin r', p b = u then ApInv (Classical.choose h) c else 0
  have hAR : A * R = 1 := by
    ext a c
    rw [Matrix.mul_apply]
    have hsum : (∑ u : Fin r, A a u * R u c) = ∑ b : Fin r', Ap a b * ApInv b c := by
      have hsub : (Finset.univ.image p : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun b₁ _ b₂ _ heq => hp_mono.injective heq)]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hex : ∃ b' : Fin r', p b' = p b := ⟨b, rfl⟩
        have hch : Classical.choose hex = b := hp_mono.injective (Classical.choose_spec hex)
        simp [R, hex, hch, Ap]
      · intro u _ hu
        have hno : ¬ ∃ b : Fin r', p b = u := fun ⟨b, hb⟩ =>
          hu (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
        simp [R, hno]
    rw [hsum, ← Matrix.mul_apply, hAp_mul]
  -- Left-inverse algebra hom `φ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r') F`.
  let φ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r') F :=
    MvPolynomial.aeval fun u : Fin r => ∑ c : Fin r', MvPolynomial.C (R u c) * MvPolynomial.X c
  have hleft : ∀ q : MvPolynomial (Fin r') F,
      φ (MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (A a)) q) = q := by
    intro q
    have hcomp : φ.comp (MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (A a))) =
        AlgHom.id F (MvPolynomial (Fin r') F) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, homogLinPoly,
        map_sum, map_mul]
      simp_rw [φ, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ c : Fin r',
          (∑ u : Fin r, MvPolynomial.C (A a u) * (MvPolynomial.C (R u c) * MvPolynomial.X c)) =
          MvPolynomial.C ((A * R) a c) * MvPolynomial.X c := by
        intro c
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by rw [map_mul, mul_assoc]
      simp_rw [hinner, hAR, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    exact AlgHom.congr_fun hcomp q
  intro q₁ q₂ hq
  have := congrArg φ hq
  rwa [hleft q₁, hleft q₂] at this

/-- Variable-reduction algebra homomorphism `Ψ_t : F[x_0, …, x_{n-1}] → F[y_0, …, y_{r-1}]`
sending `x_j ↦ ∑ u, t^{(j+1)(u+1)} y_u`. -/
noncomputable def varReduceHom {F : Type*} [CommSemiring F] (n r : Nat) (t : F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F :=
  MvPolynomial.aeval fun j : Fin n =>
    ∑ u : Fin r, MvPolynomial.C (t ^ ((j.val + 1) * (u.val + 1))) * MvPolynomial.X u

/-- Pointwise dual map `Ψ_t^* : F^r → F^n` satisfying `(Ψ_t f)(y) = f(Ψ_t^*(y))`. -/
def varReducePoint {F : Type*} [CommSemiring F] (n r : Nat) (t : F) (y : Fin r → F) : Fin n → F :=
  fun j => ∑ u : Fin r, t ^ ((j.val + 1) * (u.val + 1)) * y u

/-- Evaluation of `varReduceHom n r t f` at `y` equals evaluation of `f` at `varReducePoint n r t y`. -/
theorem eval_varReduceHom {F : Type*} [CommSemiring F] {n r : Nat} (t : F)
    (f : MvPolynomial (Fin n) F) (y : Fin r → F) :
    MvPolynomial.eval y (varReduceHom n r t f) = MvPolynomial.eval (varReducePoint n r t y) f := by
  have hcomp :
      (MvPolynomial.eval₂Hom (RingHom.id F) y).comp (varReduceHom n r t).toRingHom =
        MvPolynomial.eval₂Hom (RingHom.id F) (varReducePoint n r t y) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [varReduceHom]
    · intro j
      simp [varReduceHom, varReducePoint]
  exact RingHom.congr_fun hcomp f

/-- Apply variable reduction `Ψ_t` directly to a `LinearForm F n`, producing a `LinearForm F r`. -/
def linearFormVarReduce {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (L : LinearForm F n) : LinearForm F r where
  const := L.const
  coeffs := fun u => ∑ j : Fin n, L.coeffs j * t ^ ((j.val + 1) * (u.val + 1))

/-- Semantic agreement: `(linearFormVarReduce r t L).toMvPoly = varReduceHom n r t L.toMvPoly`. -/
theorem linearFormVarReduce_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (L : LinearForm F n) :
    (linearFormVarReduce r t L).toMvPoly = varReduceHom n r t L.toMvPoly := by
  unfold linearFormVarReduce LinearForm.toMvPoly varReduceHom
  simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

/-- Apply variable reduction `Ψ_t` syntactically to a `PureDiagCircuit F n`, producing an
`r`-variate `PureDiagCircuit F r` with identical top fan-in and maximum exponent. -/
def pureDiagVarReduce {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (C : PureDiagCircuit F n) : PureDiagCircuit F r where
  terms := C.terms.map fun T => ⟨T.coeff, linearFormVarReduce r t T.form, T.powExp⟩

/-- `pureDiagVarReduce` preserves the number of terms identically. -/
theorem pureDiagVarReduce_terms_length {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (C : PureDiagCircuit F n) :
    (pureDiagVarReduce r t C).terms.length = C.terms.length := by
  simp [pureDiagVarReduce]

/-- `pureDiagVarReduce` preserves `maxExp` identically. -/
theorem pureDiagVarReduce_maxExp {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (C : PureDiagCircuit F n) :
    (pureDiagVarReduce r t C).maxExp = C.maxExp := by
  simp [pureDiagVarReduce, PureDiagCircuit.maxExp, List.map_map]
  rfl

/-- Semantic agreement: `(pureDiagVarReduce r t C).toMvPoly = varReduceHom n r t C.toMvPoly`. -/
theorem pureDiagVarReduce_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (r : Nat) (t : F)
    (C : PureDiagCircuit F n) :
    (pureDiagVarReduce r t C).toMvPoly = varReduceHom n r t C.toMvPoly := by
  unfold pureDiagVarReduce PureDiagCircuit.toMvPoly
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  dsimp only [Function.comp_apply, PureDiagTerm.toMvPoly]
  rw [map_mul, map_pow, linearFormVarReduce_toMvPoly]
  congr 1
  simp [varReduceHom]

/-- Homogeneous linear subspace spanned by the linear parts `{T.form.coeffs | T ∈ C.terms}` of a
`PureDiagCircuit F n` (`Definition 7`). -/
noncomputable def pureDiagHomogSpan {F : Type} [Field F] {n : Nat} (C : PureDiagCircuit F n) :
    Submodule F (Fin n → F) :=
  Submodule.span F { v : Fin n → F | ∃ T ∈ C.terms, T.form.coeffs = v }

/-- Homogeneous linear rank `rk(C)` of a `PureDiagCircuit F n` (`Definition 7`). -/
noncomputable def pureDiagHomogRank {F : Type} [Field F] {n : Nat} (C : PureDiagCircuit F n) : Nat :=
  Module.finrank F (pureDiagHomogSpan C)

/-- **Lemma 8 (Forbes–Ghosh–Saxena 2018, Repaired Characteristic-Free `(n r^2 + 1)` Variable
Reduction Family `[FGS18-E4b]`):**
Over **any** field `F` (arbitrary characteristic) and any injective `β : Fin (n * r^2 + 1) → F`,
for every nonzero `PureDiagCircuit F n` `C` with `pureDiagHomogRank C ≤ r`, there exists
`idx : Fin (n * r^2 + 1)` such that `pureDiagVarReduce r (β idx) C` is a nonzero `r`-variate
`PureDiagCircuit F r` with identical term count and `maxExp`. -/
theorem lemma8_diag_variable_reduction_family {F : Type} [Field F] {n r : Nat}
    (C : PureDiagCircuit F n) (hrk : pureDiagHomogRank C ≤ r) (hne : C.toMvPoly ≠ 0)
    {β : Fin (n * r ^ 2 + 1) → F} (hβ : Function.Injective β) :
    ∃ idx : Fin (n * r ^ 2 + 1),
      (pureDiagVarReduce r (β idx) C).toMvPoly ≠ 0 ∧
      (pureDiagVarReduce r (β idx) C).terms.length = C.terms.length ∧
      (pureDiagVarReduce r (β idx) C).maxExp = C.maxExp := by
  classical
  let W := pureDiagHomogSpan C
  let r' := Module.finrank F W
  have hr' : r' ≤ r := hrk
  let bas := Module.finBasis F W
  let B : Matrix (Fin r') (Fin n) F := fun a j => (bas a : Fin n → F) j
  have hBli : LinearIndependent F (fun a : Fin r' => B a) := by
    have hcomp : (fun a : Fin r' => B a) = W.subtype ∘ bas := rfl
    rw [hcomp]
    exact bas.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨idx, hdet⟩ := exists_vandermonde_rank_preserving_point hr' B hBli hβ
  let t := β idx
  refine ⟨idx, ?_, pureDiagVarReduce_terms_length r t C, pureDiagVarReduce_maxExp r t C⟩
  -- Factor `C.toMvPoly = MvPolynomial.aeval (fun a => homogLinPoly (B a)) A_poly`.
  let termPoly (T : PureDiagTerm F n) (hT : T ∈ C.terms) : MvPolynomial (Fin r') F :=
    let coord := bas.repr ⟨T.form.coeffs, Submodule.subset_span ⟨T, hT, rfl⟩⟩
    MvPolynomial.C T.coeff *
      (MvPolynomial.C T.form.const + ∑ a : Fin r', MvPolynomial.C (coord a) * MvPolynomial.X a) ^
        T.powExp
  have hterm_eq : ∀ (T : PureDiagTerm F n) (hT : T ∈ C.terms),
      MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (B a)) (termPoly T hT) = T.toMvPoly := by
    intro T hT
    unfold termPoly PureDiagTerm.toMvPoly LinearForm.toMvPoly
    simp only [map_mul, map_pow, map_add, map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    congr 2
    congr 1
    let coord := bas.repr ⟨T.form.coeffs, Submodule.subset_span ⟨T, hT, rfl⟩⟩
    have hrepr : ∑ a : Fin r', coord a • (bas a : Fin n → F) = T.form.coeffs := by
      have h := congrArg W.subtype (bas.sum_repr ⟨T.form.coeffs, Submodule.subset_span ⟨T, hT, rfl⟩⟩)
      rw [map_sum] at h
      simpa only [map_smul, Submodule.coe_subtype] using h
    simp only [homogLinPoly, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun hrepr j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by
      simp only [B, map_mul, mul_assoc]
      rfl
  let Apoly : MvPolynomial (Fin r') F := (C.terms.attach.map fun p => termPoly p.1 p.2).sum
  have hC_factor : MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (B a)) Apoly = C.toMvPoly := by
    unfold Apoly PureDiagCircuit.toMvPoly
    rw [map_list_sum, List.map_map]
    have hmap :
        (C.terms.attach.map ((MvPolynomial.aeval fun a : Fin r' => homogLinPoly (B a)) ∘
          fun p => termPoly p.1 p.2)) = C.terms.map PureDiagTerm.toMvPoly := by
      conv_rhs => rw [← List.attach_map_val]
      refine List.map_congr_left fun p _ => ?_
      exact hterm_eq p.1 p.2
    rw [hmap]
  have hApoly_ne : Apoly ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hC_factor
    exact hne hC_factor.symm
  -- Compute image of `C.toMvPoly` under `varReduceHom n r t`.
  let G : Matrix (Fin r') (Fin r) F := B * vandermondeCurveMatEval n r t
  have hvar_homog : ∀ a : Fin r',
      varReduceHom n r t (homogLinPoly (B a)) = homogLinPoly (G a) := by
    intro a
    unfold homogLinPoly varReduceHom G
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by
      simp [vandermondeCurveMatEval, map_mul, mul_assoc]
  have hGli : LinearIndependent F (fun a : Fin r' => G a) := by
    let Gsub : Matrix (Fin r') (Fin r') F := B * vandermondeCurveMatEval n r' t
    have hGsub_eq : ∀ a (u : Fin r'), G a ⟨u.val, lt_of_lt_of_le u.isLt hr'⟩ = Gsub a u := by
      intro a u
      simp [G, Gsub, Matrix.mul_apply, vandermondeCurveMatEval]
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvsub : v ᵥ* Gsub = 0 := by
      ext u
      have := congrFun hv ⟨u.val, lt_of_lt_of_le u.isLt hr'⟩
      simpa [Matrix.vecMul, dotProduct, hGsub_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hunit : IsUnit Gsub.det := isUnit_iff_ne_zero.mpr hdet
    have hmul := congrArg (fun w => w ᵥ* Gsub⁻¹) hvsub
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Gsub hunit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hmul
    intro a
    exact congrFun hmul a
  have hinj := aeval_homogLinPoly_injective_of_linearIndependent G hGli
  rw [pureDiagVarReduce_toMvPoly, ← hC_factor]
  have hcomp_eq :
      varReduceHom n r t (MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (B a)) Apoly) =
        MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (G a)) Apoly := by
    have hcomp :
        (varReduceHom n r t).comp (MvPolynomial.aeval fun a : Fin r' => homogLinPoly (B a)) =
          MvPolynomial.aeval (fun a : Fin r' => homogLinPoly (G a)) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [hvar_homog a]
    exact AlgHom.congr_fun hcomp Apoly
  rw [hcomp_eq]
  intro hz
  exact hApoly_ne (hinj (hz.trans (map_zero _).symm))

/-- **`[FGS18-E4b]` Single-Map Counterexample (`x_0 - x_1`):**
Over every field `F`, the nonzero `2`-variate rank-`1` diagonal circuit `C = x_0 - x_1` is killed
by the single map `Ψ_1` (`(pureDiagVarReduce 1 1 C).toMvPoly = 0`), while `t = 2` (whenever
`(2 : F) ≠ 0` and `(2 : F) ≠ 1`, e.g., over `ℚ` or `ZMod 3`) preserves nonzeroness. -/
theorem lemma8_single_map_counterexample {F : Type} [Field F] :
    let C : PureDiagCircuit F 2 :=
      ⟨[⟨1, ⟨0, fun i => if i = 0 then 1 else 0⟩, 1⟩,
        ⟨-1, ⟨0, fun i => if i = 1 then 1 else 0⟩, 1⟩]⟩
    C.toMvPoly = MvPolynomial.X 0 - MvPolynomial.X 1 ∧
    C.toMvPoly ≠ 0 ∧
    (pureDiagVarReduce 1 (1 : F) C).toMvPoly = 0 := by
  let C : PureDiagCircuit F 2 :=
    ⟨[⟨1, ⟨0, fun i => if i = 0 then 1 else 0⟩, 1⟩,
      ⟨-1, ⟨0, fun i => if i = 1 then 1 else 0⟩, 1⟩]⟩
  have hpoly : C.toMvPoly = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    simp [C, PureDiagCircuit.toMvPoly, PureDiagTerm.toMvPoly, LinearForm.toMvPoly,
      sub_eq_add_neg]
  have hne : C.toMvPoly ≠ 0 := by
    intro hz
    rw [hpoly] at hz
    have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) hz
    have h01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
    simp [h01] at hc
  have hkill : (pureDiagVarReduce 1 (1 : F) C).toMvPoly = 0 := by
    rw [pureDiagVarReduce_toMvPoly, hpoly, map_sub]
    simp [varReduceHom]
  exact ⟨hpoly, hne, hkill⟩

end VariableReductionFamily

/-! ## Section 4: `Σ∧Σ` Partial-Derivative Bound & Log-Rank Blackbox PIT (`Theorem 9`) -/

section LogRankDiagonalPIT

/-- **Inline `[For14, Lem. 8.4.8]` (`pdDimAll_linearForm_pow_le`):**
For every affine linear form `L : LinearForm F n` and exponent `d : Nat` over any field `F`,
`pdSpaceAll F (L.toMvPoly ^ d)` is contained in `span {1, L, …, L^d}`, hence
`pdDimAll F (L.toMvPoly ^ d) ≤ d + 1`. -/
theorem pdDimAll_linearForm_pow_le (F : Type) [Field F] {n : Nat}
    (L : LinearForm F n) (d : Nat) :
    pdDimAll F (L.toMvPoly ^ d) ≤ d + 1 := by
  classical
  let gens : Fin (d + 1) → MvPolynomial (Fin n) F := fun j => L.toMvPoly ^ j.val
  let W : Submodule F (MvPolynomial (Fin n) F) := Submodule.span F (Set.range gens)
  have hpderiv_L : ∀ i : Fin n, MvPolynomial.pderiv i L.toMvPoly = MvPolynomial.C (L.coeffs i) := by
    intro i
    unfold LinearForm.toMvPoly
    rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Finset.sum_eq_single i]
    · rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_X_self,
        smul_eq_mul, mul_one]
    · intro j _ hne
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne hne, smul_eq_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hW_closed : ∀ (i : Fin n) (g : MvPolynomial (Fin n) F), g ∈ W →
      MvPolynomial.pderiv i g ∈ W := by
    intro i g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero =>
          simp [gens]
      | succ m =>
          change MvPolynomial.pderiv i (L.toMvPoly ^ (m + 1)) ∈ W
          rw [Derivation.leibniz_pow, Nat.add_sub_cancel, hpderiv_L i, smul_eq_mul]
          have hmem : L.toMvPoly ^ m ∈ W := Submodule.subset_span ⟨⟨m, Nat.lt_of_succ_lt hjv⟩, rfl⟩
          have hsmul : ((m + 1 : Nat) : F) • (L.coeffs i • (L.toMvPoly ^ m)) ∈ W :=
            Submodule.smul_mem W _ (Submodule.smul_mem W _ hmem)
          have heq : (m + 1) • (L.toMvPoly ^ m * MvPolynomial.C (L.coeffs i)) =
              ((m + 1 : Nat) : F) • (L.coeffs i • (L.toMvPoly ^ m)) := by
            rw [nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
              map_natCast]
            ring
          rw [heq]
          exact hsmul
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem W hx hy
    · intro c x _ hx
      have hsm : MvPolynomial.pderiv i (c • x) = c • MvPolynomial.pderiv i x :=
        (MvPolynomial.pderiv i).toLinearMap.map_smul c x
      rw [hsm]
      exact Submodule.smul_mem W c hx
  have htuple : ∀ {k : Nat} (w : Fin k → Fin n), tuplePDeriv w (L.toMvPoly ^ d) ∈ W := by
    intro k
    induction k with
    | zero =>
        intro w
        rw [tuplePDeriv_zero]
        exact Submodule.subset_span ⟨⟨d, Nat.lt_succ_self d⟩, rfl⟩
    | succ k ih =>
        intro w
        rw [tuplePDeriv_succ]
        exact hW_closed (w 0) _ (ih (fun j => w j.succ))
  have hle : pdSpaceAll F (L.toMvPoly ^ d) ≤ W := by
    refine iSup_le fun k => ?_
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact htuple w
  have hfinW : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range gens)
  calc pdDimAll F (L.toMvPoly ^ d)
      ≤ Module.finrank F W := Submodule.finrank_mono hle
    _ ≤ (Set.range gens).toFinset.card := finrank_span_le_card (Set.range gens)
    _ ≤ Fintype.card (Fin (d + 1)) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = d + 1 := Fintype.card_fin (d + 1)

/-- **Partial-Derivative Dimension Ceiling for `Σ∧Σ` (`PureDiagCircuit`):**
Every `PureDiagCircuit F n` `C` satisfies
`pdDimAll F C.toMvPoly ≤ C.terms.length * (C.maxExp + 1)` over every field `F`. -/
theorem pdDimAll_pureDiagCircuit_le (F : Type) [Field F] {n : Nat} (C : PureDiagCircuit F n) :
    pdDimAll F C.toMvPoly ≤ C.terms.length * (C.maxExp + 1) := by
  have hsum := pdDimAll_list_sum_le F (C.terms.map PureDiagTerm.toMvPoly)
  have hle_terms : ((C.terms.map PureDiagTerm.toMvPoly).map (pdDimAll F)).sum ≤
      C.terms.length * (C.maxExp + 1) := by
    have hbound : ∀ T ∈ C.terms, pdDimAll F T.toMvPoly ≤ C.maxExp + 1 := by
      intro T hT
      have hexp : T.powExp ≤ C.maxExp := C.exp_le_maxExp hT
      calc pdDimAll F T.toMvPoly
          = pdDimAll F (MvPolynomial.C T.coeff * T.form.toMvPoly ^ T.powExp) := rfl
        _ ≤ pdDimAll F (T.form.toMvPoly ^ T.powExp) := pdDimAll_C_mul_le F T.coeff _
        _ ≤ T.powExp + 1 := pdDimAll_linearForm_pow_le F T.form T.powExp
        _ ≤ C.maxExp + 1 := Nat.succ_le_succ hexp
    have haux : ∀ (l : List (PureDiagTerm F n)),
        (∀ T ∈ l, pdDimAll F T.toMvPoly ≤ C.maxExp + 1) →
        ((l.map PureDiagTerm.toMvPoly).map (pdDimAll F)).sum ≤ l.length * (C.maxExp + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
          intro h
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := h hd List.mem_cons_self
          have h2 := ih fun T hT => h T (List.mem_cons_of_mem hd hT)
          nlinarith
    exact haux C.terms hbound
  exact hsum.trans hle_terms

/-- Total-degree upper bound `C.toMvPoly.totalDegree ≤ C.maxExp` for every `PureDiagCircuit F n`. -/
theorem totalDegree_pureDiagCircuit_le {F : Type} [CommSemiring F] {n : Nat}
    (C : PureDiagCircuit F n) : C.toMvPoly.totalDegree ≤ C.maxExp := by
  have hlin : ∀ L : LinearForm F n, L.toMvPoly.totalDegree ≤ 1 := by
    intro L
    unfold LinearForm.toMvPoly
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_C]
    · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hterm : ∀ T ∈ C.terms, T.toMvPoly.totalDegree ≤ C.maxExp := by
    intro T hT
    unfold PureDiagTerm.toMvPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    calc (T.form.toMvPoly ^ T.powExp).totalDegree
        ≤ T.powExp * T.form.toMvPoly.totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ T.powExp * 1 := Nat.mul_le_mul_left _ (hlin T.form)
      _ = T.powExp := Nat.mul_one _
      _ ≤ C.maxExp := C.exp_le_maxExp hT
  have hlist : ∀ l : List (PureDiagTerm F n),
      (∀ T ∈ l, T.toMvPoly.totalDegree ≤ C.maxExp) →
      (l.map PureDiagTerm.toMvPoly).sum.totalDegree ≤ C.maxExp := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (h hd List.mem_cons_self) (ih fun T hT => h T (List.mem_cons_of_mem hd hT)))
  exact hlist C.terms hterm

/-- Explicit blackbox hitting set for `n`-variate degree-`≤ d`, `s`-term `Σ∧Σ` diagonal circuits
of linear rank at most `r`, composing the `(n * r^2 + 1)` Vandermonde variable-reduction maps
`{Ψ_t}` with the `r`-variate low-cone hitting set for `k = s * (d + 1)`. -/
noncomputable def diagRankHittingSet {F : Type*} [CommSemiring F] [DecidableEq F]
    {n r d : Nat} (β : Fin (n * r ^ 2 + 1) → F) (α : Fin (d + 1) → F) (s : Nat) :
    Finset (Fin n → F) :=
  (Finset.univ : Finset (Fin (n * r ^ 2 + 1))).biUnion fun idx =>
    (lowConeHittingSet (n := r) α (s * (d + 1))).image (varReducePoint n r (β idx))

/-- Cardinality ceiling for `diagRankHittingSet`. -/
theorem card_diagRankHittingSet_le {F : Type*} [CommSemiring F] [DecidableEq F]
    {n r d : Nat} (β : Fin (n * r ^ 2 + 1) → F) (α : Fin (d + 1) → F) (s : Nat) :
    (diagRankHittingSet β α s).card ≤
      (n * r ^ 2 + 1) * (lowConeHittingSet (n := r) α (s * (d + 1))).card := by
  calc (diagRankHittingSet β α s).card
      ≤ ∑ idx : Fin (n * r ^ 2 + 1),
          ((lowConeHittingSet (n := r) α (s * (d + 1))).image (varReducePoint n r (β idx))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _idx : Fin (n * r ^ 2 + 1), (lowConeHittingSet (n := r) α (s * (d + 1))).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (n * r ^ 2 + 1) * (lowConeHittingSet (n := r) α (s * (d + 1))).card := by
        simp

/-- **Theorem 9 (Forbes–Ghosh–Saxena 2018, Blackbox PIT for Log-Rank `Σ∧Σ` Diagonal Circuits):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F` and distinct point families
`β : Fin (n * r^2 + 1) → F` and `α : Fin (d + 1) → F`:
1. `diagRankHittingSet β α s` hits every nonzero `PureDiagCircuit F n` `C` with
   `C.terms.length ≤ s`, `C.maxExp ≤ d`, and `pureDiagHomogRank C ≤ r`;
2. In the log-rank regime `r ≤ c * Nat.log 2 (s * (d + 1))` (`1 ≤ c`, `2 ≤ s * (d + 1)`), its
   cardinality is strictly polynomial in `(n, s, d)`:
   `|(diagRankHittingSet β α s)| ≤ (n * r^2 + 1) * (d + 1) * (s * (d + 1)) ^ (Nat.clog 2 (3 * c) + 3)`. -/
theorem theorem9_logRank_diag_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    {n r d s : Nat} (hchar : ringChar F = 0 ∨ d < ringChar F)
    {β : Fin (n * r ^ 2 + 1) → F} (hβ : Function.Injective β)
    {α : Fin (d + 1) → F} (hα : Function.Injective α) :
    (∀ C : PureDiagCircuit F n,
      C.terms.length ≤ s → C.maxExp ≤ d → pureDiagHomogRank C ≤ r → C.toMvPoly ≠ 0 →
      ∃ x ∈ diagRankHittingSet β α s, C.eval x ≠ 0) ∧
    (∀ c : Nat, 1 ≤ c → 2 ≤ s * (d + 1) → r ≤ c * Nat.log 2 (s * (d + 1)) →
      (diagRankHittingSet β α s).card ≤
        (n * r ^ 2 + 1) * ((d + 1) * (s * (d + 1)) ^ (Nat.clog 2 (3 * c) + 3))) := by
  constructor
  · intro C hs hd hrk hne
    obtain ⟨idx, hred_ne, hred_len, hred_exp⟩ :=
      lemma8_diag_variable_reduction_family C hrk hne hβ
    let C' := pureDiagVarReduce r (β idx) C
    have hdeg' : C'.toMvPoly.totalDegree ≤ d :=
      (totalDegree_pureDiagCircuit_le C').trans (hred_exp ▸ hd)
    have hpd' : pdDimAll F C'.toMvPoly ≤ s * (d + 1) := by
      calc pdDimAll F C'.toMvPoly
          ≤ C'.terms.length * (C'.maxExp + 1) := pdDimAll_pureDiagCircuit_le F C'
        _ = C.terms.length * (C.maxExp + 1) := by rw [hred_len, hred_exp]
        _ ≤ s * (d + 1) := Nat.mul_le_mul hs (Nat.succ_le_succ hd)
    obtain ⟨y, hyH, hyeval⟩ :=
      (theorem1_lowCone_blackbox_pit hchar hα).2 C'.toMvPoly hdeg' hpd' hred_ne
    refine ⟨varReducePoint n r (β idx) y, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_image.mpr ⟨y, hyH, rfl⟩⟩
    · rw [C.eval_eq_toMvPoly, ← eval_varReduceHom (β idx) C.toMvPoly y, ← pureDiagVarReduce_toMvPoly]
      exact hyeval
  · intro c hc hk hr
    have h1 := card_diagRankHittingSet_le β α s
    have h2 := (corollary6_logVariate_poly_blackbox_pit (n := r) (d := d) hchar hc hk hr hα).1
    exact h1.trans (Nat.mul_le_mul_left _ h2)

end LogRankDiagonalPIT

end PNP.FGS18LogVariatePartialDerivPITCore
