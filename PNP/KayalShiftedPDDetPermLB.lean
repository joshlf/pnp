/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShiftedPartialDerivativesCore
import PNP.NisanWigdersonDetPermDepth3LB
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# GKKS & Kayal Exponential Depth-4 Lower Bounds for `Det_n`, `Perm_n`, and `x₁⋯xₙ`

This module formalizes the lower-bound half of the shifted-partial-derivative method of
Neeraj Kayal (*ECCC* TR12-081, 2012) and Ankit Gupta, Pritish Kamath, Neeraj Kayal, and
Ramprasad Saptharishi (*Approaching the Chasm at Depth Four*, *J. ACM* **61(6)**, Article 33,
2014, `doi:10.1145/2629541`; conf. *CCC* 2013), over **every** field `[Field F]` of arbitrary
characteristic (including characteristic `2`):

1. **Order-Leading-Monomial Engine (`Section 1`):**
   - For any strict partial order `lt` (irreflexive and transitive) on exponent vectors
     `Fin N →₀ ℕ`—instantiated both by row-major lexicographic order `lexLt` and by additive
     weight orders `fun μ ν => W μ < W ν`—proves that any family of polynomials with pairwise
     distinct `lt`-leading monomials is `F`-linearly independent (`linearIndependent_of_orderLeading`),
     yielding `spdDim_ge_card_leadingMonomials` and `spdDim_ge_card_lexLeadingMonomials`.
   - Proves shift compatibility (`isOrderLeading_monomial_mul`) for any translation-invariant
     monomial order.
2. **Kayal's (2012) Diagonal-Leading Sum-of-Powers Lower Bounds (`Section 2`):**
   - Proves `C(n, k) · C(N - k + ℓ, ℓ) ≤ spdDim F k ℓ f` for any diagonal-leading polynomial
     (`spdDim_ge_of_diagLeading`), specializing to `prodXPoly F n`, `detPoly F n`, and
     `permPoly F n` (`kayal_prodX_spdDim_lb`, `gkks_det_perm_diag_spdDim_lb`).
   - Proves unconditional `2^{Ω(n / t)}` (`kayal_prodX_sumPow_exp_lb`,
     `kayal_det_perm_sumPow_exp_lb`) and `2^{Ω(√n)}` (`kayal_det_perm_sumPow_sqrt_lb`) lower bounds
     against sums of powers of degree-`≤ t` polynomials (`ΣΛΣΠ^{[t]}`).
3. **Block-Subdiagonal Minors & Exact Lex-Leading Monomials (`Section 3`):**
   - Partitions `n` rows and columns into `k` disjoint blocks of size `B = 2 M Δ` and selects one
     grid pair `(u_b, v_b)` (`0 ≤ u_b < v_b < M`, `C(M, 2)` choices per block) in each block.
   - Constructs the explicit cycle permutation `blockPerm σ` whose graph minus the `k` dropped
     block-matching entries `blockMatchSet σ` is strictly order-preserving on surviving rows, hence
     forms the **exact row-major lexicographic leading monomial** of `∂_{blockMatchSet σ} Det_n`
     and `∂_{blockMatchSet σ} Perm_n` over every `[Field F]`
     (`subsetPDeriv_weightedPermPoly_isLexLeading`).
   - Proves the exact block-distance bound: distinct block choices differ in at least `Δ`
     leading-monomial variables per differing block, so
     `hammingDist σ τ * Δ ≤ (blockLeadSet τ \ blockLeadSet σ).card` (`blockLeadSet_sdiff_ge`).
4. **Discrete Cauchy–Schwarz Shifted-PD Lower Bound (`Section 4`):**
   - Bounds pairwise intersection sizes of shifted leading-monomial cones by
     `C(N + ℓ, N) · (ℓ / (N + ℓ))^{h · Δ}` and sums over all `(C(M, 2))^k` block choices via
     `Fintype.prod_sum`, proving the characteristic-free GKKS shifted-PD lower bound
     `gkks_block_spdDim_lb` and its specializations to `Det_n` and `Perm_n`
     (`gkks_det_perm_spdDim_lb`).
5. **Unconditional `2^{Ω(n / t)}` and `2^{Ω(√n)}` Depth-4 `ΣΠΣΠ^{[t]}` Lower Bounds (`Section 5`):**
   - Combines `gkks_det_perm_spdDim_lb` with `spdDim_sigmaPiSigmaPi_le` and
     `spdDim_degSum_depth4_le` using elementary `ℚ` binomial inequalities (`(m+1)^m ≤ 3 m^m`,
     `k^k ≤ 3^k k!`, `(t / (t+1))^{t+1} ≤ 1/2`), proving:
     - `gkks_det_perm_depth4_exp_lb`: `2 ^ (n / (1453306 * (t + 1))) ≤ C.size` for every
       `ΣΠ^{[a]}ΣΠ^{[t]}` circuit with `a * (t + 1) ≤ 3 * n` computing `Det_n` or `Perm_n`;
     - `gkks_det_perm_homog_depth4_exp_lb`: the same `2^{Ω(n / t)}` lower bound for every
       degree-sum-bounded (including homogeneous) `ΣΠΣΠ^{[t]}` circuit with **no** explicit top
       product fan-in hypothesis;
     - `gkks_det_perm_depth4_sqrt_lb`: `2 ^ (Nat.sqrt n / 4500000) ≤ C.size` at `t ≤ √n + 1`
       (including Tavenas's exact chasm fan-in regime `a ≤ 2 √n + 6, t ≤ √n + 1`).
-/

namespace PNP.KayalShiftedPDDetPermLB

open scoped BigOperators
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.AlgebraicNaturalProofsCore
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShiftedPartialDerivativesCore

/-! ## Section 1: Order-Leading-Monomial Linear-Independence Engine -/

/-- Any nonempty finite set has a maximal element with respect to an irreflexive, transitive
relation `lt`. -/
theorem exists_maximal_of_strictOrder {α : Type*} (lt : α → α → Prop)
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ lt a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x t hx ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · refine ⟨x, Finset.mem_singleton_self x, fun b hb => ?_⟩
        rw [Finset.mem_singleton.mp hb]
        exact hirr x
      · obtain ⟨m, hm, hmax⟩ := ih ht
        by_cases hmx : lt m x
        · refine ⟨x, Finset.mem_insert_self x t, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbt
          · exact hirr b
          · intro hxb
            exact hmax b hbt (htrans m x b hmx hxb)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbt
          · exact hmx
          · exact hmax b hbt

/-- `μ` is the `lt`-**leading monomial** of `g`: `g.coeff μ ≠ 0` and every other monomial `ν` in
`g.support` satisfies `lt ν μ`. -/
def IsOrderLeading {F : Type} [CommSemiring F] {N : Nat}
    (lt : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) → Prop) (g : MvPolynomial (Fin N) F) (μ : Fin N →₀ ℕ) :
    Prop :=
  g.coeff μ ≠ 0 ∧ ∀ ν ∈ g.support, ν ≠ μ → lt ν μ

/-- **Distinct `lt`-leading monomials imply linear independence** over every `[Field F]`. -/
theorem linearIndependent_of_orderLeading {F : Type} [Field F] {N : Nat} {ι : Type*} [Fintype ι]
    (lt : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) → Prop)
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (g : ι → MvPolynomial (Fin N) F) (lm : ι → (Fin N →₀ ℕ))
    (hlead : ∀ i, IsOrderLeading lt (g i) (lm i)) (hinj : Function.Injective lm) :
    LinearIndependent F g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  have hex : ∃ a : ι, c a ≠ 0 := by
    push Not at hne
    exact hne
  let supp : Finset ι := Finset.univ.filter fun a => c a ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := exists_maximal_of_strictOrder
    (fun a b : ι => lt (lm a) (lm b)) (fun a => hirr (lm a))
    (fun a b d => htrans (lm a) (lm b) (lm d)) supp hsupp_ne
  have hca₀ : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have hcoeff := congrArg (fun p : MvPolynomial (Fin N) F => p.coeff (lm a₀)) hsum
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  have hsingle : (∑ b : ι, (c b • g b).coeff (lm a₀)) = c a₀ * (g a₀).coeff (lm a₀) := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hba
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hgb : (g b).coeff (lm a₀) = 0 := by
          by_contra hgne
          have hlt := (hlead b).2 (lm a₀) (MvPolynomial.mem_support_iff.mpr hgne)
            fun h => hba (hinj h.symm)
          exact ha₀_max b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩) hlt
        simp [hgb]
    · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  rw [hsingle] at hcoeff
  exact mul_ne_zero hca₀ (hlead a₀).1 hcoeff

/-- **Distinct leading-monomial dimension bound (general strict partial order):** for any finite
set of elements in a finite-dimensional subspace `V`, the number of distinct `lt`-leading
monomials is at most `finrank V`. -/
theorem card_image_le_finrank_of_orderLeading {F : Type} [Field F] {N : Nat}
    (V : Submodule F (MvPolynomial (Fin N) F)) [Module.Finite F V]
    (lt : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) → Prop)
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → MvPolynomial (Fin N) F)
    (hmem : ∀ i ∈ s, g i ∈ V) (lm : ι → (Fin N →₀ ℕ))
    (hlead : ∀ i ∈ s, IsOrderLeading lt (g i) (lm i)) :
    (s.image lm).card ≤ Module.finrank F V := by
  classical
  have hrep : ∀ μ : ↥(s.image lm), ∃ i ∈ s, lm i = μ.1 := fun μ => Finset.mem_image.mp μ.2
  choose rep hrep_mem hrep_eq using hrep
  let gSub : ↥(s.image lm) → V := fun μ => ⟨g (rep μ), hmem _ (hrep_mem μ)⟩
  have hli : LinearIndependent F (fun μ : ↥(s.image lm) => g (rep μ)) :=
    linearIndependent_of_orderLeading lt hirr htrans _ (fun μ => μ.1)
      (fun μ => by rw [← hrep_eq μ]; exact hlead _ (hrep_mem μ)) Subtype.val_injective
  have hliSub : LinearIndependent F gSub := LinearIndependent.of_comp V.subtype hli
  have h := hliSub.fintype_card_le_finrank
  rwa [Fintype.card_coe] at h

/-- Translation-invariant monomial orders commute with monomial multiplication. -/
theorem isOrderLeading_monomial_mul {F : Type} [Field F] {N : Nat}
    (lt : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) → Prop)
    (hadd : ∀ δ ν μ, lt ν μ → lt (δ + ν) (δ + μ))
    {h : MvPolynomial (Fin N) F} {L : Fin N →₀ ℕ} (hL : IsOrderLeading lt h L)
    (δ : Fin N →₀ ℕ) :
    IsOrderLeading lt (MvPolynomial.monomial δ (1 : F) * h) (δ + L) := by
  refine ⟨?_, fun ν hν hne => ?_⟩
  · simp only [MvPolynomial.coeff_monomial_mul', le_self_add, ↓reduceIte, one_mul, add_tsub_cancel_left]
    exact hL.1
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hν
    split_ifs at hν with hle
    · rw [one_mul] at hν
      have hsplit : ν = δ + (ν - δ) := (add_tsub_cancel_of_le hle).symm
      have hne' : ν - δ ≠ L := fun heq => hne (by rw [hsplit, heq])
      have hlt := hL.2 (ν - δ) (MvPolynomial.mem_support_iff.mpr hν) hne'
      rw [hsplit]
      exact hadd δ (ν - δ) L hlt
    · exact absurd rfl hν

/-- Row-major lexicographic strict order on exponent vectors `Fin N →₀ ℕ`: `lexLt μ ν` holds if
at the smallest index `i : Fin N` where `μ` and `ν` differ, `μ i < ν i`. -/
def lexLt {N : Nat} (μ ν : Fin N →₀ ℕ) : Prop :=
  ∃ i : Fin N, (∀ j : Fin N, j < i → μ j = ν j) ∧ μ i < ν i

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl {N : Nat} (μ : Fin N →₀ ℕ) : ¬ lexLt μ μ := by
  rintro ⟨i, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `lexLt` is transitive. -/
theorem lexLt_trans {N : Nat} (μ ν ρ : Fin N →₀ ℕ) (h1 : lexLt μ ν) (h2 : lexLt ν ρ) :
    lexLt μ ρ := by
  obtain ⟨i, hi_eq, hi_lt⟩ := h1
  obtain ⟨j, hj_eq, hj_lt⟩ := h2
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
    rw [← hj_eq i hij]
    exact hi_lt
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]
    exact hj_lt

/-- `lexLt` is translation-invariant under monomial addition. -/
theorem lexLt_add_left {N : Nat} (δ μ ν : Fin N →₀ ℕ) (h : lexLt μ ν) :
    lexLt (δ + μ) (δ + ν) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [Finsupp.add_apply, hi_eq j hj]
  · simp only [Finsupp.add_apply]
    omega

/-- Lexicographic leading monomial predicate (`IsOrderLeading lexLt`). -/
abbrev IsLexLeading {F : Type} [CommSemiring F] {N : Nat} (g : MvPolynomial (Fin N) F)
    (μ : Fin N →₀ ℕ) : Prop :=
  IsOrderLeading lexLt g μ

/-- **`spdDim_ge_card_lexLeadingMonomials`:** `spdDim F k ℓ f` is at least the number of distinct
lexicographic leading monomials among any finite family of elements in `spdSpace F k ℓ f`. -/
theorem spdDim_ge_card_lexLeadingMonomials {F : Type} [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → MvPolynomial (Fin N) F) (hmem : ∀ i ∈ s, g i ∈ spdSpace F k ℓ f)
    (lm : ι → (Fin N →₀ ℕ)) (hlead : ∀ i ∈ s, IsLexLeading (g i) (lm i)) :
    (s.image lm).card ≤ spdDim F k ℓ f :=
  card_image_le_finrank_of_orderLeading (spdSpace F k ℓ f) lexLt lexLt_irrefl lexLt_trans
    s g hmem lm hlead

/-- Weight-based leading monomial predicate (`IsOrderLeading (fun μ ν => W μ < W ν)`). -/
abbrev IsWeightLeading {F : Type} [CommSemiring F] {N : Nat} (W : (Fin N →₀ ℕ) → ℕ)
    (g : MvPolynomial (Fin N) F) (μ : Fin N →₀ ℕ) : Prop :=
  IsOrderLeading (fun ν ρ => W ν < W ρ) g μ

/-- **`spdDim_ge_card_leadingMonomials`:** `spdDim F k ℓ f` is at least the number of distinct
`W`-leading monomials among any finite family of elements in `spdSpace F k ℓ f`. -/
theorem spdDim_ge_card_leadingMonomials {F : Type} [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → MvPolynomial (Fin N) F) (hmem : ∀ i ∈ s, g i ∈ spdSpace F k ℓ f)
    (W : (Fin N →₀ ℕ) → ℕ) (lm : ι → (Fin N →₀ ℕ))
    (hlead : ∀ i ∈ s, IsWeightLeading W (g i) (lm i)) :
    (s.image lm).card ≤ spdDim F k ℓ f :=
  card_image_le_finrank_of_orderLeading (spdSpace F k ℓ f) (fun ν ρ => W ν < W ρ)
    (fun _ => Nat.lt_irrefl _) (fun _ _ _ => Nat.lt_trans) s g hmem lm hlead

/-! ## Section 2: Kayal's (2012) Diagonal-Leading Sum-of-Powers Lower Bounds -/

/-- The diagonal weight `diagWeight d μ = ∑ i, μ (d i)`: total exponent on `d 0, …, d (n - 1)`. -/
noncomputable def diagWeight {n N : Nat} (d : Fin n → Fin N) : (Fin N →₀ ℕ) →+ ℕ where
  toFun μ := ∑ i, μ (d i)
  map_zero' := by simp
  map_add' μ ν := by simp [Finset.sum_add_distrib]

/-- Diagonal weight of a squarefree monomial equals the count of diagonal variables it contains. -/
theorem diagWeight_subsetMono {n N : Nat} (d : Fin n → Fin N) (A : Finset (Fin N)) :
    diagWeight d (subsetMono A) = (Finset.univ.filter fun i => d i ∈ A).card := by
  change ∑ i, subsetMono A (d i) = _
  simp only [subsetMono_apply]
  rw [Finset.card_filter]

/-- The complementary diagonal monomial `x_{d(Tᶜ)}`. -/
noncomputable def complDiagMono {n N : Nat} (d : Fin n → Fin N) (T : Finset (Fin n)) :
    Fin N →₀ ℕ :=
  subsetMono ((Finset.univ \ T).image d)

/-- `f` is **diagonal-leading of order `k`** along `d`: for every `k`-subset `T`, the multilinear
derivative `∂_{d(T)} f` has `x_{d(Tᶜ)}` as its `diagWeight`-leading monomial. -/
def DiagLeading (F : Type) [CommSemiring F] {n N : Nat} (d : Fin n → Fin N) (k : Nat)
    (f : MvPolynomial (Fin N) F) : Prop :=
  ∀ T : Finset (Fin n), T.card = k →
    IsWeightLeading (diagWeight d) (subsetPDeriv (T.image d) f) (complDiagMono d T)

/-- For an exponent vector `μ` vanishing on `d(T)`, `μ + x_{d(Tᶜ)}` vanishes at `d i` iff `i ∈ T`. -/
theorem shifted_apply_diag_eq_zero_iff {n N : Nat} {d : Fin n → Fin N}
    (hd : Function.Injective d) {T : Finset (Fin n)} {μ : Fin N →₀ ℕ}
    (hμ : μ.support ⊆ Finset.univ \ T.image d) (i : Fin n) :
    (μ + complDiagMono d T) (d i) = 0 ↔ i ∈ T := by
  have hmem : d i ∈ (Finset.univ \ T).image d ↔ i ∉ T := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hji⟩
      rw [← hd hji]
      exact (Finset.mem_sdiff.mp hj).2
    · intro hi
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Finsupp.add_apply, complDiagMono, subsetMono_apply]
  by_cases hi : i ∈ T
  · have hzero : μ (d i) = 0 := by
      by_contra hne
      have hsupp := hμ (Finsupp.mem_support_iff.mpr hne)
      exact (Finset.mem_sdiff.mp hsupp).2 (Finset.mem_image_of_mem d hi)
    simp [hi, hmem, hzero]
  · simp [hi, hmem]

/-- Principal-minor index set: pairs `(T, μ)` with `|T| = k` and `deg μ ≤ ℓ` supported off `d(T)`. -/
noncomputable def diagFamilyIdx {n N : Nat} (d : Fin n → Fin N) (k ℓ : Nat) :
    Finset (Σ _ : Finset (Fin n), Fin N →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).sigma
    fun T => monosLE (Finset.univ \ T.image d) ℓ

/-- Exact cardinality of `diagFamilyIdx`: `C(n, k) · C(N - k + ℓ, ℓ)`. -/
theorem card_diagFamilyIdx {n N : Nat} {d : Fin n → Fin N} (hd : Function.Injective d)
    (k ℓ : Nat) :
    (diagFamilyIdx d k ℓ).card = Nat.choose n k * Nat.choose (N - k + ℓ) ℓ := by
  unfold diagFamilyIdx
  rw [Finset.card_sigma]
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (monosLE (Finset.univ \ T.image d) ℓ).card = Nat.choose (N - k + ℓ) ℓ := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [card_monosLE, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ hd, hT.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Principal-minor shifted-PD lower bound:** if `f` is diagonal-leading of order `k` along an
injective `d : Fin n → Fin N`, then `C(n, k) · C(N - k + ℓ, ℓ) ≤ spdDim F k ℓ f`. -/
theorem spdDim_ge_of_diagLeading {F : Type} [Field F] {n N : Nat} {d : Fin n → Fin N}
    (hd : Function.Injective d) {k : Nat} {f : MvPolynomial (Fin N) F}
    (hf : DiagLeading F d k f) (ℓ : Nat) :
    Nat.choose n k * Nat.choose (N - k + ℓ) ℓ ≤ spdDim F k ℓ f := by
  classical
  let gen : (Σ _ : Finset (Fin n), Fin N →₀ ℕ) → MvPolynomial (Fin N) F :=
    fun p => MvPolynomial.monomial p.2 (1 : F) * subsetPDeriv (p.1.image d) f
  let lm : (Σ _ : Finset (Fin n), Fin N →₀ ℕ) → (Fin N →₀ ℕ) :=
    fun p => p.2 + complDiagMono d p.1
  have hmemIdx : ∀ p ∈ diagFamilyIdx d k ℓ,
      p.1.card = k ∧ p.2.support ⊆ Finset.univ \ p.1.image d ∧ p.2.degree ≤ ℓ := by
    intro p hp
    rw [diagFamilyIdx, Finset.mem_sigma, Finset.mem_powersetCard, mem_monosLE] at hp
    exact ⟨hp.1.2, hp.2.1, hp.2.2⟩
  have hinj : Set.InjOn lm (diagFamilyIdx d k ℓ : Set _) := by
    rintro ⟨T, μ⟩ hp ⟨T', μ'⟩ hq heq
    obtain ⟨-, hμ, -⟩ := hmemIdx _ hp
    obtain ⟨-, hμ', -⟩ := hmemIdx _ hq
    have heq' : μ + complDiagMono d T = μ' + complDiagMono d T' := heq
    have hT : T = T' := by
      ext i
      rw [← shifted_apply_diag_eq_zero_iff hd hμ i, ← shifted_apply_diag_eq_zero_iff hd hμ' i,
        heq']
    subst hT
    have hμeq : μ = μ' := add_right_cancel heq'
    subst hμeq
    rfl
  have hcard : (diagFamilyIdx d k ℓ).card ≤ ((diagFamilyIdx d k ℓ).image lm).card := by
    rw [Finset.card_image_of_injOn hinj]
  rw [← card_diagFamilyIdx hd k ℓ]
  refine hcard.trans (spdDim_ge_card_leadingMonomials k ℓ f (diagFamilyIdx d k ℓ) gen ?_
    (diagWeight d) lm ?_)
  · intro p hp
    obtain ⟨hT, -, hdeg⟩ := hmemIdx p hp
    exact monomial_mul_subsetPDeriv_mem_spdSpace hdeg
      (by rw [Finset.card_image_of_injective _ hd, hT]) f
  · intro p hp
    exact isOrderLeading_monomial_mul (fun ν ρ => diagWeight d ν < diagWeight d ρ)
      (fun δ ν ρ h => by simp only [map_add]; omega) (hf p.1 (hmemIdx p hp).1) p.2

/-- `C c · ∏ x ∈ A, X x = c · x^{subsetMono A}`. -/
theorem C_mul_prod_X_eq_monomial {N : Nat} {F : Type} [CommSemiring F] (A : Finset (Fin N))
    (c : F) :
    MvPolynomial.C c * (∏ x ∈ A, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      MvPolynomial.monomial (subsetMono A) c := by
  classical
  have hprod : (∏ x ∈ A, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      MvPolynomial.monomial (subsetMono A) (1 : F) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        apply congrArg (fun e => MvPolynomial.monomial e (1 : F))
        ext x
        rw [Finsupp.add_apply, Finsupp.single_apply, subsetMono_apply, subsetMono_apply]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hax : a ≠ x := Ne.symm hxa; simp [hxa, hax]
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

/-- The squarefree monomial `x₀ x₁ ⋯ x_{n-1}`. -/
noncomputable def prodXPoly (F : Type) [CommSemiring F] (n : Nat) : MvPolynomial (Fin n) F :=
  ∏ x : Fin n, MvPolynomial.X x

/-- `x₁⋯xₙ` is diagonal-leading along the identity at every order `k`. -/
theorem prodXPoly_diagLeading (F : Type) [Field F] (n k : Nat) :
    DiagLeading F (id : Fin n → Fin n) k (prodXPoly F n) := by
  intro T _
  have hder : subsetPDeriv (T.image id) (prodXPoly F n) =
      MvPolynomial.monomial (complDiagMono id T) (1 : F) := by
    rw [prodXPoly, subsetPDeriv_prod_X]
    simp only [Finset.subset_univ, ↓reduceIte, Finset.image_id, complDiagMono,
      ← C_mul_prod_X_eq_monomial, MvPolynomial.C_1, one_mul]
  rw [hder]
  refine ⟨by simp [MvPolynomial.coeff_monomial], fun ν hν hne => ?_⟩
  exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)) hne

/-- The diagonal embedding `i ↦ (i, i)` of `Fin n` into `Fin (n * n)`. -/
def diagIdx (n : Nat) : Fin n → Fin (n * n) :=
  fun i => flatMatIdx i i

/-- `diagIdx` is injective. -/
theorem diagIdx_injective (n : Nat) : Function.Injective (diagIdx n) :=
  fun _ _ h => (flatMatIdx_injective h).1

/-- The graph of the identity permutation is the diagonal. -/
theorem permGraph_one_eq (n : Nat) :
    permGraph (1 : Equiv.Perm (Fin n)) = Finset.univ.image (diagIdx n) := by
  ext x
  simp [permGraph, diagIdx]

/-- `d(i) ∈ permGraph σ ↔ σ i = i`. -/
theorem diagIdx_mem_permGraph_iff {n : Nat} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    diagIdx n i ∈ permGraph σ ↔ σ i = i :=
  mem_permGraph_iff σ i i

/-- Every weighted permutation polynomial with `w 1 ≠ 0` is diagonal-leading at every order `k`. -/
theorem weightedPermPoly_diagLeading {F : Type} [Field F] {n : Nat}
    (w : Equiv.Perm (Fin n) → F) (hw : w 1 ≠ 0) (k : Nat) :
    DiagLeading F (diagIdx n) k (weightedPermPoly n w) := by
  classical
  intro T _
  set d := diagIdx n
  have hd : Function.Injective d := diagIdx_injective n
  set S := T.image d with hS
  have hmemS : ∀ i, d i ∈ S ↔ i ∈ T := fun i => by
    rw [hS, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hji⟩ => hd hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hfix : ∀ σ : Equiv.Perm (Fin n), S ⊆ permGraph σ → ∀ i ∈ T, σ i = i :=
    fun σ h i hi => (diagIdx_mem_permGraph_iff σ i).mp (h ((hmemS i).mpr hi))
  have hgraph1 : permGraph (1 : Equiv.Perm (Fin n)) \ S = (Finset.univ \ T).image d := by
    rw [permGraph_one_eq, hS, Finset.image_sdiff _ _ hd]
  have hcoeff : ∀ ν, (subsetPDeriv S (weightedPermPoly n w)).coeff ν =
      ∑ σ : Equiv.Perm (Fin n),
        if S ⊆ permGraph σ ∧ subsetMono (permGraph σ \ S) = ν then w σ else 0 := by
    intro ν
    rw [subsetPDeriv_weightedPermPoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : S ⊆ permGraph σ
    · simp only [h1, ↓reduceIte, true_and, C_mul_prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    · simp only [h1, ↓reduceIte, false_and, AddMonoidAlgebra.coeff_zero]; rfl
  refine ⟨?_, fun ν hν hne => ?_⟩
  · rw [hcoeff, Finset.sum_eq_single 1]
    · have hsub1 : S ⊆ permGraph (1 : Equiv.Perm (Fin n)) := by
        rw [permGraph_one_eq, hS]; exact Finset.image_subset_image (Finset.subset_univ _)
      have hmono1 : subsetMono (permGraph (1 : Equiv.Perm (Fin n)) \ S) = complDiagMono d T := by
        rw [hgraph1]; rfl
      simp only [hsub1, hmono1, and_self, ↓reduceIte]
      exact hw
    · intro σ _ hσ
      have hnot : ¬ (S ⊆ permGraph σ ∧ subsetMono (permGraph σ \ S) = complDiagMono d T) := by
        rintro ⟨h1, h2⟩
        apply hσ
        have h3 : permGraph σ \ S = (Finset.univ \ T).image d := subsetMono_injective _ h2
        apply permGraph_injective
        rw [← Finset.sdiff_union_of_subset h1, h3, permGraph_one_eq, hS,
          ← Finset.image_union, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h

  · rw [MvPolynomial.mem_support_iff, hcoeff] at hν
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    by_cases h : S ⊆ permGraph σ ∧ subsetMono (permGraph σ \ S) = ν
    · obtain ⟨h1, rfl⟩ := h
      have hσ1 : σ ≠ 1 := by rintro rfl; exact hne (by rw [hgraph1]; rfl)
      obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
        by_contra hcon; push Not at hcon; exact hσ1 (Equiv.ext hcon)
      have hjT : j ∉ T := fun hjT => hj (hfix σ h1 j hjT)
      rw [complDiagMono, diagWeight_subsetMono, diagWeight_subsetMono]
      have hsub : (Finset.univ.filter fun i => d i ∈ permGraph σ \ S) ⊆
          (Finset.univ \ T).erase j := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_sdiff, diagIdx_mem_permGraph_iff, hmemS] at hi
        rw [Finset.mem_erase, Finset.mem_sdiff]
        exact ⟨fun hij => hj (hij ▸ hi.2.1), Finset.mem_univ _, hi.2.2⟩
      have hfilt : (Finset.univ.filter fun i => d i ∈ (Finset.univ \ T).image d) =
          Finset.univ \ T := by
        ext i
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨_, j', hj', hji⟩ => hd hji ▸ hj', fun hi => ⟨Finset.mem_univ _, i, hi, rfl⟩⟩
      rw [hfilt]
      calc (Finset.univ.filter fun i => d i ∈ permGraph σ \ S).card
          ≤ ((Finset.univ \ T).erase j).card := Finset.card_le_card hsub
        _ < (Finset.univ \ T).card :=
            Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjT⟩)
    · simp only [h, ↓reduceIte] at hσ; exact absurd rfl hσ

/-- `detPoly F n` is diagonal-leading at every order over every field. -/
theorem detPoly_diagLeading (F : Type) [Field F] (n k : Nat) :
    DiagLeading F (diagIdx n) k (detPoly F n) := by
  rw [← weightedPermPoly_sign]
  exact weightedPermPoly_diagLeading _ (by simp) k

/-- `permPoly F n` is diagonal-leading at every order over every field. -/
theorem permPoly_diagLeading (F : Type) [Field F] (n k : Nat) :
    DiagLeading F (diagIdx n) k (permPoly F n) := by
  rw [← weightedPermPoly_one]
  exact weightedPermPoly_diagLeading _ one_ne_zero k

/-- **Kayal's shifted-PD lower bound for `x₁⋯xₙ`:**
`C(n, k) · C(n - k + ℓ, ℓ) ≤ spdDim F k ℓ (x₁⋯xₙ)`. -/
theorem kayal_prodX_spdDim_lb (F : Type) [Field F] (n k ℓ : Nat) :
    Nat.choose n k * Nat.choose (n - k + ℓ) ℓ ≤ spdDim F k ℓ (prodXPoly F n) :=
  spdDim_ge_of_diagLeading (d := id) Function.injective_id (prodXPoly_diagLeading F n k) ℓ

/-- **Principal-minor shifted-PD lower bound for `Det_n` and `Perm_n`:**
`C(n, k) · C(n² - k + ℓ, ℓ) ≤ spdDim F k ℓ (detPoly F n)` and identically for `permPoly F n`. -/
theorem gkks_det_perm_diag_spdDim_lb (F : Type) [Field F] (n k ℓ : Nat) :
    Nat.choose n k * Nat.choose (n * n - k + ℓ) ℓ ≤ spdDim F k ℓ (detPoly F n) ∧
    Nat.choose n k * Nat.choose (n * n - k + ℓ) ℓ ≤ spdDim F k ℓ (permPoly F n) :=
  ⟨spdDim_ge_of_diagLeading (diagIdx_injective n) (detPoly_diagLeading F n k) ℓ,
    spdDim_ge_of_diagLeading (diagIdx_injective n) (permPoly_diagLeading F n k) ℓ⟩

/-- Raising the top of `C(·, N)` by `K` when `c * N ≤ ℓ` costs at most `((c + 1) / c) ^ K`:
`C(N + ℓ + K, N) · c ^ K ≤ C(N + ℓ, N) · (c + 1) ^ K`. -/
theorem choose_add_mul_pow_le_of_mul (N ℓ c : Nat) (hℓ : c * N ≤ ℓ) :
    ∀ K : Nat, Nat.choose (N + ℓ + K) N * c ^ K ≤ Nat.choose (N + ℓ) N * (c + 1) ^ K
  | 0 => by simp
  | K + 1 => by
      have ih := choose_add_mul_pow_le_of_mul N ℓ c hℓ K
      have hstep := Nat.choose_mul_succ_eq (N + ℓ + K) N
      have hsub : N + ℓ + K + 1 - N = ℓ + K + 1 := by omega
      rw [hsub] at hstep
      have key : (N + ℓ + K + 1) * c ≤ (c + 1) * (ℓ + K + 1) := by nlinarith
      have hpos : 0 < ℓ + K + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc Nat.choose (N + ℓ + (K + 1)) N * c ^ (K + 1) * (ℓ + K + 1)
          = (Nat.choose (N + ℓ + K) N * c ^ K) * ((N + ℓ + K + 1) * c) := by
            rw [show N + ℓ + (K + 1) = N + ℓ + K + 1 by omega, pow_succ]
            calc Nat.choose (N + ℓ + K + 1) N * (c ^ K * c) * (ℓ + K + 1)
                = (Nat.choose (N + ℓ + K + 1) N * (ℓ + K + 1)) * (c ^ K * c) := by ring
              _ = (Nat.choose (N + ℓ + K) N * (N + ℓ + K + 1)) * (c ^ K * c) := by rw [← hstep]
              _ = _ := by ring
        _ ≤ (Nat.choose (N + ℓ) N * (c + 1) ^ K) * ((c + 1) * (ℓ + K + 1)) :=
            Nat.mul_le_mul ih key
        _ = Nat.choose (N + ℓ) N * (c + 1) ^ (K + 1) * (ℓ + K + 1) := by ring

/-- Lowering both entries of `C(N + ℓ, N)` by `k` when `2k ≤ N` and `ℓ ≤ 2tN` costs at most
`(2(2t + 1))^k`. -/
theorem choose_le_choose_sub_mul_pow (N ℓ t k : Nat) (hk : 2 * k ≤ N) (hℓ : ℓ ≤ 2 * t * N) :
    Nat.choose (N + ℓ) N ≤ Nat.choose (N - k + ℓ) (N - k) * (2 * (2 * t + 1)) ^ k := by
  have haux : ∀ j, j ≤ k → Nat.choose (N - k + j + ℓ) (N - k + j) ≤
      Nat.choose (N - k + ℓ) (N - k) * (2 * (2 * t + 1)) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        set M := N - k + j
        have hstep := Nat.add_one_mul_choose_eq (M + ℓ) M
        have hbound : M + ℓ + 1 ≤ 2 * (2 * t + 1) * (M + 1) := by
          have hNM : N ≤ 2 * M := by omega
          nlinarith
        have hpos : 0 < M + 1 := by omega
        rw [show N - k + (j + 1) + ℓ = M + ℓ + 1 by omega, show N - k + (j + 1) = M + 1 by omega]
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        calc Nat.choose (M + ℓ + 1) (M + 1) * (M + 1)
            = (M + ℓ + 1) * Nat.choose (M + ℓ) M := hstep.symm
          _ ≤ (2 * (2 * t + 1) * (M + 1)) * (Nat.choose (N - k + ℓ) (N - k) *
                (2 * (2 * t + 1)) ^ j) := by
              rw [show M + ℓ = N - k + j + ℓ by omega]
              exact Nat.mul_le_mul hbound ih'
          _ = Nat.choose (N - k + ℓ) (N - k) * (2 * (2 * t + 1)) ^ (j + 1) * (M + 1) := by ring
  have h := haux k le_rfl
  rwa [show N - k + k = N by omega] at h

/-- Bernoulli step: `(2t + 1)^j ≤ 2 · (2t)^j` for all `j ≤ t`. -/
theorem two_mul_add_one_pow_le (t j : Nat) (hj : j ≤ t) :
    (2 * t + 1) ^ j ≤ 2 * (2 * t) ^ j := by
  have hpos : (0 : ℚ) < 2 * t + 1 := by positivity
  have hjq : (j : ℚ) ≤ t := by exact_mod_cast hj
  have hge : (-2 : ℚ) ≤ -1 / (2 * t + 1) := by
    rw [le_div_iff₀ hpos]
    have : (0 : ℚ) ≤ t := by positivity
    linarith
  have hb := one_add_mul_le_pow hge j
  have h1 : (1 : ℚ) + -1 / (2 * t + 1) = (2 * t) / (2 * t + 1) := by field_simp; ring
  rw [h1, div_pow] at hb
  have h2 : (1 : ℚ) / 2 ≤ 1 + j * (-1 / (2 * t + 1)) := by
    have h4 : (j : ℚ) / (2 * t + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hpos]; linarith
    have h3 : (j : ℚ) * (-1 / (2 * t + 1)) = -(j / (2 * t + 1)) := by ring
    linarith
  have h5 : (1 : ℚ) / 2 ≤ (2 * t) ^ j / (2 * t + 1) ^ j := h2.trans hb
  rw [le_div_iff₀ (by positivity)] at h5
  have h6 : ((2 * t + 1 : ℚ)) ^ j ≤ 2 * (2 * t) ^ j := by linarith
  exact_mod_cast h6

/-- Shift-ratio estimate at `ℓ = 2tN`: `C(N + 2tN + k(t-1), N) ≤ C(N - k + 2tN, 2tN) · (4(2t+1))^k`. -/
theorem choose_shift_ratio_le (N t k : Nat) (hk : 2 * k ≤ N) :
    Nat.choose (N + 2 * t * N + k * (t - 1)) N ≤
      Nat.choose (N - k + 2 * t * N) (2 * t * N) * (4 * (2 * t + 1)) ^ k := by
  set ℓ := 2 * t * N
  have h1 := choose_add_mul_pow_le_of_mul N ℓ (2 * t) le_rfl (k * (t - 1))
  have h2 : (2 * t + 1) ^ (k * (t - 1)) ≤ 2 ^ k * (2 * t) ^ (k * (t - 1)) := by
    rw [Nat.mul_comm k, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_add_one_pow_le t (t - 1) (Nat.sub_le t 1)) k
  have hpos : 0 < (2 * t) ^ (k * (t - 1)) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact Nat.pow_pos (by omega)
  have h3 : Nat.choose (N + ℓ + k * (t - 1)) N ≤ Nat.choose (N + ℓ) N * 2 ^ k := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc Nat.choose (N + ℓ + k * (t - 1)) N * (2 * t) ^ (k * (t - 1))
        ≤ Nat.choose (N + ℓ) N * (2 * t + 1) ^ (k * (t - 1)) := h1
      _ ≤ Nat.choose (N + ℓ) N * (2 ^ k * (2 * t) ^ (k * (t - 1))) := Nat.mul_le_mul_left _ h2
      _ = Nat.choose (N + ℓ) N * 2 ^ k * (2 * t) ^ (k * (t - 1)) := by ring
  have h4 := choose_le_choose_sub_mul_pow N ℓ t k hk le_rfl
  have hsymm : Nat.choose (N - k + ℓ) (N - k) = Nat.choose (N - k + ℓ) ℓ := Nat.choose_symm_add
  calc Nat.choose (N + ℓ + k * (t - 1)) N ≤ Nat.choose (N + ℓ) N * 2 ^ k := h3
    _ ≤ Nat.choose (N - k + ℓ) (N - k) * (2 * (2 * t + 1)) ^ k * 2 ^ k :=
        Nat.mul_le_mul_right _ h4
    _ = Nat.choose (N - k + ℓ) ℓ * (4 * (2 * t + 1)) ^ k := by
        rw [hsymm, mul_assoc, ← mul_pow]; ring_nf

/-- `n^k ≤ C(n, k) · k^k` for `k ≤ n`. -/
theorem pow_le_choose_mul_pow_self : ∀ (n k : Nat), k ≤ n → n ^ k ≤ Nat.choose n k * k ^ k
  | _, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | m + 1, k + 1, h => by
      have ih := pow_le_choose_mul_pow_self m k (by omega)
      have hstep := Nat.add_one_mul_choose_eq m k
      have hcross : (m + 1) ^ k * k ^ k ≤ m ^ k * (k + 1) ^ k := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith) k
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hkk : 0 < k ^ k := Nat.pow_pos hkpos
        have hmain : (m + 1) ^ k ≤ Nat.choose m k * (k + 1) ^ k := by
          refine Nat.le_of_mul_le_mul_right ?_ hkk
          calc (m + 1) ^ k * k ^ k ≤ m ^ k * (k + 1) ^ k := hcross
            _ ≤ (Nat.choose m k * k ^ k) * (k + 1) ^ k := Nat.mul_le_mul_right _ ih
            _ = Nat.choose m k * (k + 1) ^ k * k ^ k := by ring
        calc (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := by ring
          _ ≤ (m + 1) * (Nat.choose m k * (k + 1) ^ k) := Nat.mul_le_mul_left _ hmain
          _ = ((m + 1) * Nat.choose m k) * (k + 1) ^ k := by ring
          _ = Nat.choose (m + 1) (k + 1) * (k + 1) * (k + 1) ^ k := by rw [hstep]
          _ = Nat.choose (m + 1) (k + 1) * (k + 1) ^ (k + 1) := by ring

/-- Generic sum-of-powers binomial lower bound. -/
theorem choose_le_sumPow_size {F : Type} [Field F] {N n t k : Nat} (hk : 2 * k ≤ N)
    {f : MvPolynomial (Fin N) F}
    (hlb : Nat.choose n k * Nat.choose (N - k + 2 * t * N) (2 * t * N) ≤
      spdDim F k (2 * t * N) f)
    (C : SigmaPowSigmaPi F N) (hC : C.HasBottomDegree t) (heval : C.eval = f) :
    Nat.choose n k ≤ C.size * (4 * (2 * t + 1)) ^ k := by
  have hup := spdDim_sumPow_le C hC k (2 * t * N)
  rw [heval] at hup
  have hratio := choose_shift_ratio_le N t k hk
  have hpos : 0 < Nat.choose (N - k + 2 * t * N) (2 * t * N) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc Nat.choose n k * Nat.choose (N - k + 2 * t * N) (2 * t * N)
      ≤ C.size * Nat.choose (N + 2 * t * N + k * (t - 1)) N := hlb.trans hup
    _ ≤ C.size * (Nat.choose (N - k + 2 * t * N) (2 * t * N) * (4 * (2 * t + 1)) ^ k) :=
        Nat.mul_le_mul_left _ hratio
    _ = C.size * (4 * (2 * t + 1)) ^ k * Nat.choose (N - k + 2 * t * N) (2 * t * N) := by ring

/-- From `C(n, k) ≤ s · (4(2t + 1))^k` and `8(2t + 1)k ≤ n`, deduce `2^k ≤ s`. -/
theorem two_pow_le_of_choose_le {n t k s : Nat} (hn : 8 * (2 * t + 1) * k ≤ n)
    (h : Nat.choose n k ≤ s * (4 * (2 * t + 1)) ^ k) :
    2 ^ k ≤ s := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using h
  · have hkn : k ≤ n := by nlinarith
    have h1 := pow_le_choose_mul_pow_self n k hkn
    set c := 4 * (2 * t + 1) * k with hc
    have hcpos : 0 < c ^ k := Nat.pow_pos (by positivity)
    have h2 : (2 * c) ^ k ≤ n ^ k := Nat.pow_le_pow_left (by rw [hc]; nlinarith) k
    refine Nat.le_of_mul_le_mul_right ?_ hcpos
    calc 2 ^ k * c ^ k = (2 * c) ^ k := (mul_pow 2 c k).symm
      _ ≤ n ^ k := h2
      _ ≤ Nat.choose n k * k ^ k := h1
      _ ≤ s * (4 * (2 * t + 1)) ^ k * k ^ k := Nat.mul_le_mul_right _ h
      _ = s * c ^ k := by rw [hc]; simp only [mul_pow]; ring

/-- **Kayal's (2012) `2^{Ω(n / t)}` sum-of-powers lower bound for `x₁⋯xₙ`.** -/
theorem kayal_prodX_sumPow_exp_lb (F : Type) [Field F] (n t : Nat) (C : SigmaPowSigmaPi F n)
    (hC : C.HasBottomDegree t) (heval : C.eval = prodXPoly F n) :
    2 ^ (n / (8 * (2 * t + 1))) ≤ C.size := by
  set k := n / (8 * (2 * t + 1)) with hk
  have hkn : 8 * (2 * t + 1) * k ≤ n := by rw [hk, Nat.mul_comm]; exact Nat.div_mul_le_self n _
  have h2k : 2 * k ≤ n := by nlinarith
  exact two_pow_le_of_choose_le hkn
    (choose_le_sumPow_size h2k (kayal_prodX_spdDim_lb F n k (2 * t * n)) C hC heval)

/-- **Kayal's `2^{Ω(n / t)}` sum-of-powers lower bound for `Det_n` and `Perm_n`.** -/
theorem kayal_det_perm_sumPow_exp_lb (F : Type) [Field F] (n t : Nat)
    (C : SigmaPowSigmaPi F (n * n)) (hC : C.HasBottomDegree t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (n / (8 * (2 * t + 1))) ≤ C.size := by
  set k := n / (8 * (2 * t + 1)) with hk
  have hkn : 8 * (2 * t + 1) * k ≤ n := by rw [hk, Nat.mul_comm]; exact Nat.div_mul_le_self n _
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have h2k : 2 * k ≤ n * n := by nlinarith
  obtain ⟨hdet, hperm⟩ := gkks_det_perm_diag_spdDim_lb F n k (2 * t * (n * n))
  rcases heval with h | h
  · exact two_pow_le_of_choose_le hkn (choose_le_sumPow_size h2k hdet C hC h)
  · exact two_pow_le_of_choose_le hkn (choose_le_sumPow_size h2k hperm C hC h)

/-- `⌊√n⌋ / 40 ≤ n / (8(2t + 1))` whenever `t ≤ ⌊√n⌋ + 1`. -/
theorem sqrt_div_forty_le (n t : Nat) (ht : t ≤ Nat.sqrt n + 1) :
    Nat.sqrt n / 40 ≤ n / (8 * (2 * t + 1)) := by
  set s := Nat.sqrt n
  have hsq : s * s ≤ n := Nat.sqrt_le n
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hq : 40 * (s / 40) ≤ s := Nat.mul_div_le s 40
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · rw [hs0]; simp
  · have h1 : s / 40 * (8 * (2 * t + 1)) ≤ s / 40 * (16 * s + 24) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 40 * (s / 40 * (16 * s + 24)) ≤ s * (16 * s + 24) := by
      calc 40 * (s / 40 * (16 * s + 24)) = (40 * (s / 40)) * (16 * s + 24) := by ring
        _ ≤ s * (16 * s + 24) := Nat.mul_le_mul_right _ hq
    have h3 : s * (16 * s + 24) ≤ 40 * n := by nlinarith
    omega

/-- **`2^{Ω(√n)}` sum-of-powers lower bound for `Det_n` and `Perm_n` at `t ≤ √n + 1`.** -/
theorem kayal_det_perm_sumPow_sqrt_lb (F : Type) [Field F] (n t : Nat)
    (ht : t ≤ Nat.sqrt n + 1) (C : SigmaPowSigmaPi F (n * n)) (hC : C.HasBottomDegree t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (Nat.sqrt n / 40) ≤ C.size :=
  (Nat.pow_le_pow_right (by norm_num) (sqrt_div_forty_le n t ht)).trans
    (kayal_det_perm_sumPow_exp_lb F n t C hC heval)

/-! ## Section 3: Block-Subdiagonal Minors & Exact Lex-Leading Monomials of `Det` / `Perm` -/

/-- Ordered pairs `(u, v)` of indices in `Fin M` with `u < v`. -/
abbrev PairIdx (M : Nat) : Type :=
  { p : Fin M × Fin M // p.1 < p.2 }

/-- Exact cardinality of `PairIdx M`: `Nat.choose M 2`. -/
theorem card_pairIdx (M : Nat) : Fintype.card (PairIdx M) = Nat.choose M 2 := by
  classical
  let e : PairIdx M ≃ ↥((Finset.univ : Finset (Fin M)).powersetCard 2) :=
    { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩
      invFun := fun s =>
        let h2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
        let f := s.1.orderEmbOfFin h2
        ⟨(f 0, f 1), f.strictMono (by decide)⟩
      left_inv := fun ⟨⟨u, v⟩, huv⟩ => by
        apply Subtype.ext
        have h2 : ({u, v} : Finset (Fin M)).card = 2 := Finset.card_pair (ne_of_lt huv)
        let f := ({u, v} : Finset (Fin M)).orderEmbOfFin h2
        have hf0 : f 0 ∈ ({u, v} : Finset (Fin M)) := Finset.orderEmbOfFin_mem _ h2 0
        have hf1 : f 1 ∈ ({u, v} : Finset (Fin M)) := Finset.orderEmbOfFin_mem _ h2 1
        have hlt : f 0 < f 1 := f.strictMono (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf0 hf1
        rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
        · exact absurd (h0.trans h1.symm) (ne_of_lt hlt)
        · exact Prod.ext h0 h1
        · exact absurd (lt_trans huv (h1 ▸ h0 ▸ hlt)) (lt_irrefl _)
        · exact absurd (h0.trans h1.symm) (ne_of_lt hlt)
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        have h2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        let f := s.orderEmbOfFin h2
        have hsub : {f 0, f 1} ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.orderEmbOfFin_mem s h2 0
          · exact Finset.orderEmbOfFin_mem s h2 1
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [h2, Finset.card_pair (ne_of_lt (f.strictMono (by decide)))]) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Explicit block cycle on `[0, B)`: sends `i ↦ j`, shifts `(i, j]` down by `1` (producing the
subdiagonal `(r + 1, r)` on `r ∈ [i, j)`), and fixes every other index. -/
def blockCycleFn (i j y : Nat) : Nat :=
  if y = i then j else if i < y ∧ y ≤ j then y - 1 else y

/-- Inverse of `blockCycleFn i j` on `[0, B)`. -/
def blockCycleInvFn (i j y : Nat) : Nat :=
  if y = j then i else if i ≤ y ∧ y < j then y + 1 else y

/-- `blockCycleFn i j` preserves `[0, B)` whenever `i < j < B`. -/
theorem blockCycleFn_lt {i j B y : Nat} (hj : j < B) (hy : y < B) :
    blockCycleFn i j y < B := by
  unfold blockCycleFn; split_ifs <;> omega

/-- `blockCycleInvFn i j` preserves `[0, B)` whenever `i < B` and `j < B`. -/
theorem blockCycleInvFn_lt {i j B y : Nat} (hi : i < B) (_hj : j < B) (hy : y < B) :
    blockCycleInvFn i j y < B := by
  unfold blockCycleInvFn; split_ifs <;> omega

/-- `blockCycleInvFn i j` is a left inverse to `blockCycleFn i j`. -/
theorem blockCycleInvFn_left {i j y : Nat} (hij : i < j) :
    blockCycleInvFn i j (blockCycleFn i j y) = y := by
  unfold blockCycleInvFn blockCycleFn; split_ifs <;> omega

/-- `blockCycleInvFn i j` is a right inverse to `blockCycleFn i j`. -/
theorem blockCycleInvFn_right {i j y : Nat} (hij : i < j) :
    blockCycleFn i j (blockCycleInvFn i j y) = y := by
  unfold blockCycleInvFn blockCycleFn; split_ifs <;> omega

/-- `blockCycleFn i j` is strictly monotone away from `i`. -/
theorem blockCycleFn_strictMono_ne {i j y₁ y₂ : Nat} (_hij : i < j) (h1 : y₁ ≠ i) (h2 : y₂ ≠ i)
    (hlt : y₁ < y₂) : blockCycleFn i j y₁ < blockCycleFn i j y₂ := by
  unfold blockCycleFn; split_ifs <;> omega

/-- Subdiagonal characterization: `blockCycleFn i j (r + 1) = r` iff `i ≤ r < j`. -/
theorem blockCycleFn_subdiag_iff {i j r : Nat} (hij : i < j) :
    blockCycleFn i j (r + 1) = r ↔ i ≤ r ∧ r < j := by
  unfold blockCycleFn; split_ifs <;> omega

/-- Local row coordinate `u * (2 * Δ)` of a block pair `p : PairIdx M`. -/
def pairRowLoc {M : Nat} (Δ : Nat) (p : PairIdx M) : Nat :=
  p.1.1.val * (2 * Δ)

/-- Local column coordinate `v * (2 * Δ)` of a block pair `p : PairIdx M`. -/
def pairColLoc {M : Nat} (Δ : Nat) (p : PairIdx M) : Nat :=
  p.1.2.val * (2 * Δ)

/-- Whenever `1 ≤ Δ`, `pairRowLoc Δ p < pairColLoc Δ p`. -/
theorem pairRowLoc_lt_pairColLoc {M Δ : Nat} (hΔ : 1 ≤ Δ) (p : PairIdx M) :
    pairRowLoc Δ p < pairColLoc Δ p := by
  unfold pairRowLoc pairColLoc
  have hlt : p.1.1.val < p.1.2.val := p.2
  nlinarith

/-- Whenever `2 * M * Δ ≤ B`, `pairColLoc Δ p < B`. -/
theorem pairColLoc_lt {M Δ B : Nat} (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ) (p : PairIdx M) :
    pairColLoc Δ p < B := by
  unfold pairColLoc
  have hlt : p.1.2.val < M := p.1.2.isLt
  nlinarith

/-- Dropped row index in block `b` under block assignment `σ : Fin k → PairIdx M`. -/
def blockDropRow {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (σ : Fin k → PairIdx M) (b : Fin k) : Fin n :=
  ⟨b.val * B + pairRowLoc Δ (σ b), by
    have h1 := pairRowLoc_lt_pairColLoc hΔ (σ b)
    have h2 := pairColLoc_lt hB hΔ (σ b)
    have h3 : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt
    nlinarith⟩

/-- Dropped column index in block `b` under block assignment `σ : Fin k → PairIdx M`. -/
def blockDropCol {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (σ : Fin k → PairIdx M) (b : Fin k) : Fin n :=
  ⟨b.val * B + pairColLoc Δ (σ b), by
    have h2 := pairColLoc_lt hB hΔ (σ b)
    have h3 : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt
    nlinarith⟩

/-- The `k`-matching `blockMatchSet` of dropped block entries `(blockDropRow b, blockDropCol b)`. -/
def blockMatchSet {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (σ : Fin k → PairIdx M) : Finset (Fin (n * n)) :=
  Finset.univ.image fun b : Fin k =>
    flatMatIdx (blockDropRow hkB hB hΔ σ b) (blockDropCol hkB hB hΔ σ b)

/-- `blockDropRow` is injective in the block index `b` (blocks are disjoint). -/
theorem blockDropRow_injective {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (σ : Fin k → PairIdx M) :
    Function.Injective (blockDropRow hkB hB hΔ σ) := by
  intro b₁ b₂ heq
  have hv := congrArg Fin.val heq
  simp only [blockDropRow] at hv
  have h1 : pairRowLoc Δ (σ b₁) < B :=
    (pairRowLoc_lt_pairColLoc hΔ (σ b₁)).trans (pairColLoc_lt hB hΔ (σ b₁))
  have h2 : pairRowLoc Δ (σ b₂) < B :=
    (pairRowLoc_lt_pairColLoc hΔ (σ b₂)).trans (pairColLoc_lt hB hΔ (σ b₂))
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (b₁.val + 1) * B ≤ b₂.val * B := Nat.mul_le_mul_right B hlt
    nlinarith
  · have : (b₂.val + 1) * B ≤ b₁.val * B := Nat.mul_le_mul_right B hgt
    nlinarith

/-- `blockMatchSet` has exact cardinality `k`. -/
theorem blockMatchSet_card {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (σ : Fin k → PairIdx M) :
    (blockMatchSet hkB hB hΔ σ).card = k := by
  unfold blockMatchSet
  rw [Finset.card_image_of_injective _ (fun b₁ b₂ h =>
    blockDropRow_injective hkB hB hΔ σ (flatMatIdx_injective h).1),
    Finset.card_univ, Fintype.card_fin]

/-- Underlying index map of `blockPerm`: applies `blockCycleFn` inside each block `b < k`. -/
def blockPermFn {k M Δ B : Nat} (σ : Fin k → PairIdx M) (x : Nat) : Nat :=
  if h : x < k * B then
    let b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    b.val * B + blockCycleFn (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) (x % B)
  else x

/-- Inverse index map of `blockPerm`: applies `blockCycleInvFn` inside each block `b < k`. -/
def blockPermInvFn {k M Δ B : Nat} (σ : Fin k → PairIdx M) (x : Nat) : Nat :=
  if h : x < k * B then
    let b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    b.val * B + blockCycleInvFn (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) (x % B)
  else x

/-- `blockPermFn` preserves `[0, n)`. -/
theorem blockPermFn_lt {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (hBpos : 0 < B) (σ : Fin k → PairIdx M) {x : Nat} (hx : x < n) :
    blockPermFn (B := B) (Δ := Δ) σ x < n := by
  unfold blockPermFn
  split_ifs with h
  · set b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    have hlt := blockCycleFn_lt (i := pairRowLoc Δ (σ b)) (pairColLoc_lt hB hΔ (σ b)) (Nat.mod_lt x hBpos)
    have h3 : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt
    nlinarith
  · exact hx

/-- `blockPermInvFn` preserves `[0, n)`. -/
theorem blockPermInvFn_lt {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (hBpos : 0 < B) (σ : Fin k → PairIdx M) {x : Nat} (hx : x < n) :
    blockPermInvFn (B := B) (Δ := Δ) σ x < n := by
  unfold blockPermInvFn
  split_ifs with h
  · set b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    have h1 := (pairRowLoc_lt_pairColLoc hΔ (σ b)).trans (pairColLoc_lt hB hΔ (σ b))
    have hlt := blockCycleInvFn_lt h1 (pairColLoc_lt hB hΔ (σ b)) (Nat.mod_lt x hBpos)
    have h3 : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt
    nlinarith
  · exact hx

/-- `blockPermInvFn` is a left inverse to `blockPermFn`. -/
theorem blockPermInvFn_left {k M Δ B : Nat} (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ) (hBpos : 0 < B)
    (σ : Fin k → PairIdx M) (x : Nat) :
    blockPermInvFn (B := B) (Δ := Δ) σ (blockPermFn (B := B) (Δ := Δ) σ x) = x := by
  unfold blockPermFn
  split_ifs with h
  · set b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    set y' := blockCycleFn (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) (x % B)
    have hy' : y' < B := blockCycleFn_lt (pairColLoc_lt hB hΔ (σ b)) (Nat.mod_lt x hBpos)
    have hlt2 : b.val * B + y' < k * B := by
      have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
    change blockPermInvFn (B := B) (Δ := Δ) σ (b.val * B + y') = x
    unfold blockPermInvFn
    simp only [hlt2, ↓reduceDIte]
    have hdiv : (b.val * B + y') / B = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hy', Nat.add_zero]
    have hmod : (b.val * B + y') % B = y' := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy']
    have hb_eq : (⟨(b.val * B + y') / B,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B k]; exact hlt2)⟩ : Fin k) = b := Fin.ext hdiv
    rw [hb_eq, hmod, hdiv, blockCycleInvFn_left (pairRowLoc_lt_pairColLoc hΔ (σ b))]
    exact Nat.div_add_mod' x B
  · unfold blockPermInvFn
    simp only [h, ↓reduceDIte]

/-- `blockPermInvFn` is a right inverse to `blockPermFn`. -/
theorem blockPermInvFn_right {k M Δ B : Nat} (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ) (hBpos : 0 < B)
    (σ : Fin k → PairIdx M) (x : Nat) :
    blockPermFn (B := B) (Δ := Δ) σ (blockPermInvFn (B := B) (Δ := Δ) σ x) = x := by
  unfold blockPermInvFn
  split_ifs with h
  · set b : Fin k := ⟨x / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    set y' := blockCycleInvFn (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) (x % B)
    have h1 := (pairRowLoc_lt_pairColLoc hΔ (σ b)).trans (pairColLoc_lt hB hΔ (σ b))
    have hy' : y' < B := blockCycleInvFn_lt h1 (pairColLoc_lt hB hΔ (σ b)) (Nat.mod_lt x hBpos)
    have hlt2 : b.val * B + y' < k * B := by
      have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
    change blockPermFn (B := B) (Δ := Δ) σ (b.val * B + y') = x
    unfold blockPermFn
    simp only [hlt2, ↓reduceDIte]
    have hdiv : (b.val * B + y') / B = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hy', Nat.add_zero]
    have hmod : (b.val * B + y') % B = y' := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy']
    have hb_eq : (⟨(b.val * B + y') / B,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B k]; exact hlt2)⟩ : Fin k) = b := Fin.ext hdiv
    rw [hb_eq, hmod, hdiv, blockCycleInvFn_right (pairRowLoc_lt_pairColLoc hΔ (σ b))]
    exact Nat.div_add_mod' x B
  · unfold blockPermFn
    simp only [h, ↓reduceDIte]

/-- Explicit block-cycle permutation `blockPerm σ : Equiv.Perm (Fin n)`: applies `blockCycleFn`
inside each block `b < k` and fixes all indices `≥ k * B`. -/
def blockPerm {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (hBpos : 0 < B) (σ : Fin k → PairIdx M) : Equiv.Perm (Fin n) where
  toFun x := ⟨blockPermFn (B := B) (Δ := Δ) σ x.val, blockPermFn_lt hkB hB hΔ hBpos σ x.isLt⟩
  invFun x := ⟨blockPermInvFn (B := B) (Δ := Δ) σ x.val, blockPermInvFn_lt hkB hB hΔ hBpos σ x.isLt⟩
  left_inv x := Fin.ext (blockPermInvFn_left hB hΔ hBpos σ x.val)
  right_inv x := Fin.ext (blockPermInvFn_right hB hΔ hBpos σ x.val)

/-- Formula for `blockPerm` on an in-block index `b * B + y` (`y < B`). -/
theorem blockPerm_apply_inBlock {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (hBpos : 0 < B) (σ : Fin k → PairIdx M) (b : Fin k) {y : Nat} (hy : y < B)
    (hxy : b.val * B + y < n) :
    (blockPerm hkB hB hΔ hBpos σ ⟨b.val * B + y, hxy⟩).val =
      b.val * B + blockCycleFn (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) y := by
  have hlt : b.val * B + y < k * B := by
    have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
  change blockPermFn (B := B) (Δ := Δ) σ (b.val * B + y) = _
  unfold blockPermFn
  simp only [hlt, ↓reduceDIte]
  have hdiv : (b.val * B + y) / B = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (b.val * B + y) % B = y := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy]
  have hb_eq : (⟨(b.val * B + y) / B,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B k]; exact hlt)⟩ : Fin k) = b := Fin.ext hdiv
  rw [hb_eq, hmod, hdiv]

/-- `blockPerm σ` maps each dropped row `blockDropRow b` to `blockDropCol b`. -/
theorem blockPerm_dropRow {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (hBpos : 0 < B) (σ : Fin k → PairIdx M) (b : Fin k) :
    blockPerm hkB hB hΔ hBpos σ (blockDropRow hkB hB hΔ σ b) = blockDropCol hkB hB hΔ σ b := by
  apply Fin.ext
  have h1 : pairRowLoc Δ (σ b) < B :=
    (pairRowLoc_lt_pairColLoc hΔ (σ b)).trans (pairColLoc_lt hB hΔ (σ b))
  change (blockPerm hkB hB hΔ hBpos σ ⟨b.val * B + pairRowLoc Δ (σ b), _⟩).val = _
  rw [blockPerm_apply_inBlock hkB hB hΔ hBpos σ b h1]
  simp [blockDropCol, blockCycleFn]

/-- `blockMatchSet σ` is a subset of `permGraph (blockPerm σ)`. -/
theorem blockMatchSet_subset_permGraph {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (hBpos : 0 < B) (σ : Fin k → PairIdx M) :
    blockMatchSet hkB hB hΔ σ ⊆ permGraph (blockPerm hkB hB hΔ hBpos σ) := by
  intro idx hidx
  rw [blockMatchSet, Finset.mem_image] at hidx
  obtain ⟨b, -, rfl⟩ := hidx
  rw [mem_permGraph_iff]
  exact blockPerm_dropRow hkB hB hΔ hBpos σ b

/-- `blockPerm σ` is strictly increasing on all rows outside the dropped rows. -/
theorem blockPerm_strictMono_outside {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (hBpos : 0 < B) (σ : Fin k → PairIdx M) {x₁ x₂ : Fin n}
    (hx₁ : ∀ b : Fin k, x₁ ≠ blockDropRow hkB hB hΔ σ b)
    (hx₂ : ∀ b : Fin k, x₂ ≠ blockDropRow hkB hB hΔ σ b) (hlt : x₁ < x₂) :
    blockPerm hkB hB hΔ hBpos σ x₁ < blockPerm hkB hB hΔ hBpos σ x₂ := by
  change (blockPerm hkB hB hΔ hBpos σ x₁).val < (blockPerm hkB hB hΔ hBpos σ x₂).val
  by_cases h1 : x₁.val < k * B
  · set b₁ : Fin k := ⟨x₁.val / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; assumption)⟩
    have hy₁ : x₁.val % B < B := Nat.mod_lt _ hBpos
    have hx₁_eq : x₁ = ⟨b₁.val * B + x₁.val % B, by
        have hd := Nat.div_add_mod' x₁.val B; have hlt' := x₁.isLt; change x₁.val / B * B + x₁.val % B < n; omega⟩ := by
      apply Fin.ext; exact (Nat.div_add_mod' x₁.val B).symm
    have hval1 : (blockPerm hkB hB hΔ hBpos σ x₁).val =
        b₁.val * B + blockCycleFn (pairRowLoc Δ (σ b₁)) (pairColLoc Δ (σ b₁)) (x₁.val % B) := by
      conv_lhs => rw [hx₁_eq]
      exact blockPerm_apply_inBlock hkB hB hΔ hBpos σ b₁ hy₁ _
    have hbound1 : (blockPerm hkB hB hΔ hBpos σ x₁).val < (b₁.val + 1) * B := by
      rw [hval1]
      have := blockCycleFn_lt (i := pairRowLoc Δ (σ b₁)) (pairColLoc_lt hB hΔ (σ b₁)) hy₁
      nlinarith
    by_cases h2 : x₂.val < k * B
    · set b₂ : Fin k := ⟨x₂.val / B, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      have hy₂ : x₂.val % B < B := Nat.mod_lt _ hBpos
      have hx₂_eq : x₂ = ⟨b₂.val * B + x₂.val % B, by
          have hd := Nat.div_add_mod' x₂.val B
          have hlt' := x₂.isLt
          change x₂.val / B * B + x₂.val % B < n
          omega⟩ := by
        apply Fin.ext; exact (Nat.div_add_mod' x₂.val B).symm
      have hval2 : (blockPerm hkB hB hΔ hBpos σ x₂).val =
          b₂.val * B + blockCycleFn (pairRowLoc Δ (σ b₂)) (pairColLoc Δ (σ b₂)) (x₂.val % B) := by
        conv_lhs => rw [hx₂_eq]
        exact blockPerm_apply_inBlock hkB hB hΔ hBpos σ b₂ hy₂ _
      have hb_le : b₁.val ≤ b₂.val := Nat.div_le_div_right (Nat.le_of_lt hlt)
      rcases Nat.eq_or_lt_of_le hb_le with hbeq | hblt
      · have hbe : b₁ = b₂ := Fin.ext hbeq
        rw [hval1, hval2, ← hbe]
        have hmodlt : x₁.val % B < x₂.val % B := by
          have d1 := Nat.div_add_mod' x₁.val B
          have d2 := Nat.div_add_mod' x₂.val B
          have hlt' : x₁.val < x₂.val := hlt
          have hdiv : x₁.val / B = x₂.val / B := hbeq
          nlinarith
        have hne1 : x₁.val % B ≠ pairRowLoc Δ (σ b₁) := by
          intro heq
          apply hx₁ b₁
          apply Fin.ext
          change x₁.val = b₁.val * B + pairRowLoc Δ (σ b₁)
          rw [← heq]
          exact (Nat.div_add_mod' x₁.val B).symm
        have hne2 : x₂.val % B ≠ pairRowLoc Δ (σ b₁) := by
          intro heq
          apply hx₂ b₁
          apply Fin.ext
          change x₂.val = b₁.val * B + pairRowLoc Δ (σ b₁)
          rw [← heq, hbeq]
          exact (Nat.div_add_mod' x₂.val B).symm
        have hsm := blockCycleFn_strictMono_ne (pairRowLoc_lt_pairColLoc hΔ (σ b₁)) hne1 hne2 hmodlt
        omega
      · have : (b₁.val + 1) * B ≤ b₂.val * B := Nat.mul_le_mul_right B hblt
        omega
    · have hval2 : (blockPerm hkB hB hΔ hBpos σ x₂).val = x₂.val := by
        change blockPermFn (B := B) (Δ := Δ) σ x₂.val = x₂.val
        unfold blockPermFn; simp only [h2, ↓reduceDIte]
      have : (b₁.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b₁.isLt
      omega
  · have h2 : ¬ x₂.val < k * B := by
      have hlt' : x₁.val < x₂.val := hlt; omega
    have hval1 : (blockPerm hkB hB hΔ hBpos σ x₁).val = x₁.val := by
      change blockPermFn (B := B) (Δ := Δ) σ x₁.val = x₁.val
      unfold blockPermFn; simp only [h1, ↓reduceDIte]
    have hval2 : (blockPerm hkB hB hΔ hBpos σ x₂).val = x₂.val := by
      change blockPermFn (B := B) (Δ := Δ) σ x₂.val = x₂.val
      unfold blockPermFn; simp only [h2, ↓reduceDIte]
    rw [hval1, hval2]
    exact hlt

/-- Complementary leading monomial support `blockLeadSet σ := permGraph (blockPerm σ) \ blockMatchSet σ`. -/
def blockLeadSet {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ)
    (hBpos : 0 < B) (σ : Fin k → PairIdx M) : Finset (Fin (n * n)) :=
  permGraph (blockPerm hkB hB hΔ hBpos σ) \ blockMatchSet hkB hB hΔ σ

/-- **Exact row-major lexicographic leading monomial theorem (`subsetPDeriv_weightedPermPoly_isLexLeading`):**
for any non-vanishing permutation weight `w` (covering `Det_n` and `Perm_n` over every `[Field F]`),
the `k`-th partial derivative of `weightedPermPoly n w` along `blockMatchSet σ` has
`subsetMono (blockLeadSet σ)` as its **unique row-major lexicographic leading monomial**. -/
theorem subsetPDeriv_weightedPermPoly_isLexLeading {F : Type} [Field F] {n k M Δ B : Nat}
    (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ) (hBpos : 0 < B)
    (w : Equiv.Perm (Fin n) → F) (hw : ∀ τ, w τ ≠ 0) (σ : Fin k → PairIdx M) :
    IsLexLeading (subsetPDeriv (blockMatchSet hkB hB hΔ σ) (weightedPermPoly n w))
      (subsetMono (blockLeadSet hkB hB hΔ hBpos σ)) := by
  classical
  set S := blockMatchSet hkB hB hΔ σ
  set π₀ := blockPerm hkB hB hΔ hBpos σ
  have hSsub : S ⊆ permGraph π₀ := blockMatchSet_subset_permGraph hkB hB hΔ hBpos σ
  have hcoeff : ∀ ν, (subsetPDeriv S (weightedPermPoly n w)).coeff ν =
      ∑ τ : Equiv.Perm (Fin n),
        if S ⊆ permGraph τ ∧ subsetMono (permGraph τ \ S) = ν then w τ else 0 := by
    intro ν
    rw [subsetPDeriv_weightedPermPoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h1 : S ⊆ permGraph τ
    · simp only [h1, ↓reduceIte, true_and, C_mul_prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    · simp only [h1, ↓reduceIte, false_and, AddMonoidAlgebra.coeff_zero]; rfl
  refine ⟨?_, fun ν hν hne => ?_⟩
  · rw [hcoeff, Finset.sum_eq_single π₀]
    · have hmono : subsetMono (permGraph π₀ \ S) = subsetMono (blockLeadSet hkB hB hΔ hBpos σ) := rfl
      simp only [hSsub, hmono, and_self, ↓reduceIte]; exact hw π₀
    · intro τ _ hτ
      have hnot : ¬ (S ⊆ permGraph τ ∧ subsetMono (permGraph τ \ S) =
          subsetMono (blockLeadSet hkB hB hΔ hBpos σ)) := by
        rintro ⟨h1, h2⟩
        apply hτ
        have h3 : permGraph τ \ S = permGraph π₀ \ S := subsetMono_injective _ h2
        apply permGraph_injective
        rw [← Finset.sdiff_union_of_subset h1, h3, Finset.sdiff_union_of_subset hSsub]
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [MvPolynomial.mem_support_iff, hcoeff] at hν
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    by_cases h : S ⊆ permGraph τ ∧ subsetMono (permGraph τ \ S) = ν
    · obtain ⟨h1, rfl⟩ := h
      have hτne : τ ≠ π₀ := by rintro rfl; exact hne rfl
      have hagree : ∀ b : Fin k, τ (blockDropRow hkB hB hΔ σ b) = π₀ (blockDropRow hkB hB hΔ σ b) := by
        intro b
        have hm : flatMatIdx (blockDropRow hkB hB hΔ σ b) (blockDropCol hkB hB hΔ σ b) ∈ S :=
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        rw [blockPerm_dropRow]
        exact (mem_permGraph_iff τ _ _).mp (h1 hm)
      -- Let `r₀` be the smallest row where `τ r₀ ≠ π₀ r₀`.
      let diff : Finset (Fin n) := Finset.univ.filter fun r => τ r ≠ π₀ r
      have hdiff_ne : diff.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hτne; apply Equiv.ext; intro r
        by_contra hneq
        have hr : r ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
        rw [hemp] at hr; exact Finset.notMem_empty _ hr
      let r₀ := diff.min' hdiff_ne
      have hr₀_mem : r₀ ∈ diff := Finset.min'_mem diff hdiff_ne
      have hr₀_ne : τ r₀ ≠ π₀ r₀ := (Finset.mem_filter.mp hr₀_mem).2
      have hr₀_min : ∀ r : Fin n, r < r₀ → τ r = π₀ r := by
        intro r hlt
        by_contra hneq
        have hle := Finset.min'_le diff r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
        exact not_lt_of_ge hle hlt
      have hr₀_notDrop : ∀ b : Fin k, r₀ ≠ blockDropRow hkB hB hΔ σ b := by
        intro b heq; exact hr₀_ne (heq ▸ hagree b)
      -- Since `τ` and `π₀` agree on `{r < r₀}` and on all dropped rows, `π₀⁻¹ (τ r₀) > r₀` and is not dropped.
      let r₁ := π₀.symm (τ r₀)
      have hr₁_eq : π₀ r₁ = τ r₀ := π₀.apply_symm_apply (τ r₀)
      have hr₁_notDrop : ∀ b : Fin k, r₁ ≠ blockDropRow hkB hB hΔ σ b := by
        intro b heq
        have : τ r₀ = τ (blockDropRow hkB hB hΔ σ b) := by
          rw [hagree b, ← heq, hr₁_eq]
        exact hr₀_notDrop b (τ.injective this)
      have hr₁_gt : r₀ < r₁ := by
        rcases lt_trichotomy r₀ r₁ with hlt | heq | hgt
        · exact hlt
        · rw [← heq] at hr₁_eq; exact absurd hr₁_eq.symm hr₀_ne
        · have : τ r₁ = τ r₀ := by rw [hr₀_min r₁ hgt, hr₁_eq]
          exact absurd (τ.injective this) (ne_of_lt hgt)
      have hcol_lt : π₀ r₀ < τ r₀ := by
        rw [← hr₁_eq]
        exact blockPerm_strictMono_outside hkB hB hΔ hBpos σ hr₀_notDrop hr₁_notDrop hr₁_gt
      -- Witness lexicographic strict inequality at `idx₀ = flatMatIdx r₀ (π₀ r₀)`.
      refine ⟨flatMatIdx r₀ (π₀ r₀), fun idx hidx => ?_, ?_⟩
      · simp only [subsetMono_apply]
        have hrow_le : flatMatRow idx ≤ r₀ := by
          have hv : idx.val < r₀.val * n + (π₀ r₀).val := hidx
          have hlt_n : idx.val < n * (r₀.val + 1) := by have := (π₀ r₀).isLt; nlinarith
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_n)
        have hiff : idx ∈ permGraph τ \ S ↔ idx ∈ permGraph π₀ \ S := by
          rw [Finset.mem_sdiff, Finset.mem_sdiff]
          have hmem : idx ∈ permGraph τ ↔ idx ∈ permGraph π₀ := by
            rw [← flatMatIdx_row_col idx, mem_permGraph_iff, mem_permGraph_iff]
            rcases lt_or_eq_of_le hrow_le with hrow_lt | hrow_eq
            · rw [hr₀_min (flatMatRow idx) hrow_lt]
            · have hcol_lt' : flatMatCol idx < π₀ r₀ := by
                have hv : idx.val < r₀.val * n + (π₀ r₀).val := hidx
                have hd : idx.val = (flatMatRow idx).val * n + (flatMatCol idx).val := by
                  change idx.val = (idx.val / n) * n + idx.val % n
                  exact (Nat.div_add_mod' idx.val n).symm
                have hr : (flatMatRow idx).val = r₀.val := congrArg Fin.val hrow_eq
                rw [hr] at hd
                change (flatMatCol idx).val < (π₀ r₀).val
                omega
              rw [hrow_eq]
              have hne1 : τ r₀ ≠ flatMatCol idx := ne_of_gt (lt_trans hcol_lt' hcol_lt)
              have hne2 : π₀ r₀ ≠ flatMatCol idx := ne_of_gt hcol_lt'
              simp [hne1, hne2]
          rw [hmem]
        have hiff' : idx ∈ permGraph τ \ S ↔ idx ∈ blockLeadSet hkB hB hΔ hBpos σ := hiff
        simp [hiff']
      · simp only [subsetMono_apply]
        have hin0 : flatMatIdx r₀ (π₀ r₀) ∈ permGraph π₀ \ S := by
          rw [Finset.mem_sdiff, mem_permGraph_iff]
          refine ⟨rfl, fun hm => ?_⟩
          dsimp only [S, blockMatchSet] at hm
          rw [Finset.mem_image] at hm
          obtain ⟨b, -, heq⟩ := hm
          exact hr₀_notDrop b (flatMatIdx_injective heq).1.symm
        have hnot1 : flatMatIdx r₀ (π₀ r₀) ∉ permGraph τ \ S := by
          intro hm
          rw [Finset.mem_sdiff, mem_permGraph_iff] at hm
          exact hr₀_ne hm.1
        have hin0' : flatMatIdx r₀ (π₀ r₀) ∈ blockLeadSet hkB hB hΔ hBpos σ := hin0
        simp [hin0', hnot1]
    · simp only [h, ↓reduceIte] at hτ; exact absurd rfl hτ

/-- Hamming distance between two block assignments `σ, τ : Fin k → PairIdx M`. -/
def hammingDist {k M : Nat} (σ τ : Fin k → PairIdx M) : Nat :=
  (Finset.univ.filter fun b : Fin k => σ b ≠ τ b).card

/-- For two distinct grid pairs `p, q : PairIdx M` with spacing `2 * Δ`, the symmetric difference
of their subdiagonal intervals `[i₁, j₁)` and `[i₂, j₂)` has cardinality at least `2 * Δ`. -/
theorem pair_interval_symmDiff_ge {M Δ : Nat} (hΔ : 1 ≤ Δ) {p q : PairIdx M} (hne : p ≠ q) :
    2 * Δ ≤ (Finset.Ico (pairRowLoc Δ p) (pairColLoc Δ p) \
              Finset.Ico (pairRowLoc Δ q) (pairColLoc Δ q)).card +
            (Finset.Ico (pairRowLoc Δ q) (pairColLoc Δ q) \
              Finset.Ico (pairRowLoc Δ p) (pairColLoc Δ p)).card := by
  set i₁ := pairRowLoc Δ p
  set j₁ := pairColLoc Δ p
  set i₂ := pairRowLoc Δ q
  set j₂ := pairColLoc Δ q
  have h1 : i₁ + 2 * Δ ≤ j₁ := by
    change p.1.1.val * (2 * Δ) + 2 * Δ ≤ p.1.2.val * (2 * Δ)
    have : p.1.1.val + 1 ≤ p.1.2.val := p.2; nlinarith
  have h2 : i₂ + 2 * Δ ≤ j₂ := by
    change q.1.1.val * (2 * Δ) + 2 * Δ ≤ q.1.2.val * (2 * Δ)
    have : q.1.1.val + 1 ≤ q.1.2.val := q.2; nlinarith
  have hdiff_sub : ∀ a b c d : Nat, a < b → (Finset.Ico a b \ Finset.Ico c d).card ≥
      if b ≤ c then b - a else if a < c then c - a else 0 := by
    intro a b c d hab
    split_ifs with hbc hac
    · have hsub : Finset.Ico a b ⊆ Finset.Ico a b \ Finset.Ico c d := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢; omega
      have := Finset.card_le_card hsub; simpa using this
    · have hsub : Finset.Ico a c ⊆ Finset.Ico a b \ Finset.Ico c d := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢; omega
      have := Finset.card_le_card hsub; simpa using this
    · exact Nat.zero_le _
  by_cases hi : i₁ = i₂
  · have hjne : j₁ ≠ j₂ := by
      intro hj
      apply hne; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · change p.1.1.val = q.1.1.val
        have : p.1.1.val * (2 * Δ) = q.1.1.val * (2 * Δ) := hi
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · change p.1.2.val = q.1.2.val
        have : p.1.2.val * (2 * Δ) = q.1.2.val * (2 * Δ) := hj
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
    rcases Nat.lt_or_gt_of_ne hjne with hjlt | hjgt
    · have hgap : j₁ + 2 * Δ ≤ j₂ := by
        have hlt : p.1.2.val < q.1.2.val := by
          have : p.1.2.val * (2 * Δ) < q.1.2.val * (2 * Δ) := hjlt
          by_contra hge; push Not at hge; nlinarith
        change p.1.2.val * (2 * Δ) + 2 * Δ ≤ q.1.2.val * (2 * Δ); nlinarith
      have hsub : Finset.Ico j₁ j₂ ⊆ Finset.Ico i₂ j₂ \ Finset.Ico i₁ j₁ := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢; omega
      have := Finset.card_le_card hsub; simp only [Nat.card_Ico] at this; omega
    · have hgap : j₂ + 2 * Δ ≤ j₁ := by
        have hlt : q.1.2.val < p.1.2.val := by
          have : q.1.2.val * (2 * Δ) < p.1.2.val * (2 * Δ) := hjgt
          by_contra hge; push Not at hge; nlinarith
        change q.1.2.val * (2 * Δ) + 2 * Δ ≤ p.1.2.val * (2 * Δ); nlinarith
      have hsub : Finset.Ico j₂ j₁ ⊆ Finset.Ico i₁ j₁ \ Finset.Ico i₂ j₂ := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢; omega
      have := Finset.card_le_card hsub; simp only [Nat.card_Ico] at this; omega
  · rcases Nat.lt_or_gt_of_ne hi with hilt | higt
    · have hgap : i₁ + 2 * Δ ≤ i₂ := by
        have hlt : p.1.1.val < q.1.1.val := by
          have : p.1.1.val * (2 * Δ) < q.1.1.val * (2 * Δ) := hilt
          by_contra hge; push Not at hge; nlinarith
        change p.1.1.val * (2 * Δ) + 2 * Δ ≤ q.1.1.val * (2 * Δ); nlinarith
      have hc := hdiff_sub i₁ j₁ i₂ j₂ (by omega)
      split_ifs at hc <;> omega
    · have hgap : i₂ + 2 * Δ ≤ i₁ := by
        have hlt : q.1.1.val < p.1.1.val := by
          have : q.1.1.val * (2 * Δ) < p.1.1.val * (2 * Δ) := higt
          by_contra hge; push Not at hge; nlinarith
        change q.1.1.val * (2 * Δ) + 2 * Δ ≤ p.1.1.val * (2 * Δ); nlinarith
      have hc := hdiff_sub i₂ j₂ i₁ j₁ (by omega)
      split_ifs at hc <;> omega

/-- **Block-distance theorem (`blockLeadSet_sdiff_ge`):** for any two block assignments `σ, τ`,
`hammingDist σ τ * Δ ≤ (blockLeadSet τ \ blockLeadSet σ).card`. -/
theorem blockLeadSet_sdiff_ge {n k M Δ B : Nat} (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B)
    (hΔ : 1 ≤ Δ) (hBpos : 0 < B) (σ τ : Fin k → PairIdx M) :
    hammingDist σ τ * Δ ≤
      (blockLeadSet hkB hB hΔ hBpos τ \ blockLeadSet hkB hB hΔ hBpos σ).card := by
  classical
  set Lτ := blockLeadSet hkB hB hΔ hBpos τ
  set Lσ := blockLeadSet hkB hB hΔ hBpos σ
  -- Partition each leading set by block `b : Fin k` using `flatMatRow idx / B = b.val`.
  let inBlk (b : Fin k) (A : Finset (Fin (n * n))) : Finset (Fin (n * n)) :=
    A.filter fun idx => (flatMatRow idx).val / B = b.val
  have hblk_card : ∀ (ρ : Fin k → PairIdx M) (b : Fin k),
      (inBlk b (blockLeadSet hkB hB hΔ hBpos ρ)).card = B - 1 := by
    intro ρ b
    let f : Fin B → Fin (n * n) := fun y =>
      let r : Fin n := ⟨b.val * B + y.val, by
        have := y.isLt
        have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith⟩
      flatMatIdx r (blockPerm hkB hB hΔ hBpos ρ r)
    have hfinj : Function.Injective f := fun y₁ y₂ heq => by
      have hr := congrArg Fin.val (flatMatIdx_injective heq).1
      apply Fin.ext; dsimp only at hr; omega
    let i_b : Fin B := ⟨pairRowLoc Δ (ρ b),
      (pairRowLoc_lt_pairColLoc hΔ (ρ b)).trans (pairColLoc_lt hB hΔ (ρ b))⟩
    have heq : inBlk b (blockLeadSet hkB hB hΔ hBpos ρ) = (Finset.univ.erase i_b).image f := by
      ext idx
      simp only [inBlk, blockLeadSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hpg, hnotm⟩, hdiv⟩
        set r := flatMatRow idx
        have hcol : flatMatCol idx = blockPerm hkB hB hΔ hBpos ρ r := by
          have := (mem_permGraph_iff (blockPerm hkB hB hΔ hBpos ρ) r (flatMatCol idx)).mp
            (by rwa [flatMatIdx_row_col])
          exact this.symm
        let y : Fin B := ⟨r.val % B, Nat.mod_lt _ hBpos⟩
        refine ⟨y, ?_, ?_⟩
        · intro hyi
          apply hnotm
          rw [blockMatchSet, Finset.mem_image]
          refine ⟨b, Finset.mem_univ _, ?_⟩
          have hr_eq : r = blockDropRow hkB hB hΔ ρ b := by
            apply Fin.ext
            have h1 := Nat.div_add_mod' r.val B
            have hy' : r.val % B = pairRowLoc Δ (ρ b) := congrArg Fin.val hyi
            change r.val = b.val * B + pairRowLoc Δ (ρ b)
            rw [← hdiv, ← hy']
            exact h1.symm
          rw [← flatMatIdx_row_col idx, hcol]
          change flatMatIdx (blockDropRow hkB hB hΔ ρ b) (blockDropCol hkB hB hΔ ρ b) =
            flatMatIdx r (blockPerm hkB hB hΔ hBpos ρ r)
          rw [hr_eq, blockPerm_dropRow]
        · rw [← flatMatIdx_row_col idx, hcol]
          have hr_eq : (⟨b.val * B + y.val, by
              have := y.isLt
              have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith⟩ :
              Fin n) = r := by
            apply Fin.ext
            change b.val * B + r.val % B = r.val
            rw [← hdiv]
            exact Nat.div_add_mod' r.val B
          simp only [f, hr_eq]
          rfl
      · rintro ⟨y, hyne, rfl⟩
        set r : Fin n := ⟨b.val * B + y.val, by
          have := y.isLt
          have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith⟩
        refine ⟨⟨(mem_permGraph_iff _ _ _).mpr rfl, fun hm => ?_⟩, ?_⟩
        · rw [blockMatchSet, Finset.mem_image] at hm
          obtain ⟨b', -, heq⟩ := hm
          have hr := congrArg Fin.val (flatMatIdx_injective heq).1
          dsimp only [blockDropRow, r] at hr
          have h1 : pairRowLoc Δ (ρ b') < B :=
            (pairRowLoc_lt_pairColLoc hΔ (ρ b')).trans (pairColLoc_lt hB hΔ (ρ b'))
          have hb_eq : b' = b := by
            apply Fin.ext
            have d1 : (b'.val * B + pairRowLoc Δ (ρ b')) / B = b'.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.add_zero]
            have d2 : (b.val * B + y.val) / B = b.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
            rw [← d1, hr, d2]
          subst hb_eq
          exact hyne (Fin.ext (by dsimp only [i_b]; omega))
        · rw [flatMatRow_flatMatIdx]
          change (b.val * B + y.val) / B = b.val
          rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hblk_diff : ∀ b : Fin k, σ b ≠ τ b → Δ ≤ (inBlk b (Lτ \ Lσ)).card := by
    intro b hne
    have hfilt : inBlk b (Lτ \ Lσ) = inBlk b Lτ \ inBlk b Lσ := by
      ext x; simp only [inBlk, Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hfilt' : inBlk b (Lσ \ Lτ) = inBlk b Lσ \ inBlk b Lτ := by
      ext x; simp only [inBlk, Finset.mem_filter, Finset.mem_sdiff]; tauto
    -- Since `inBlk b Lτ` and `inBlk b Lσ` both have size `B - 1`, their set differences have equal size.
    have heq_card : (inBlk b Lτ \ inBlk b Lσ).card = (inBlk b Lσ \ inBlk b Lτ).card := by
      have h1 := Finset.card_sdiff_add_card_inter (inBlk b Lτ) (inBlk b Lσ)
      have h2 := Finset.card_sdiff_add_card_inter (inBlk b Lσ) (inBlk b Lτ)
      rw [Finset.inter_comm] at h2
      rw [hblk_card τ b] at h1
      rw [hblk_card σ b] at h2
      omega
    -- Embed subdiagonal interval differences into `inBlk b Lτ \ inBlk b Lσ` and `inBlk b Lσ \ inBlk b Lτ`.
    have hsub_embed : ∀ (ρ₁ ρ₂ : Fin k → PairIdx M),
        (Finset.Ico (pairRowLoc Δ (ρ₁ b)) (pairColLoc Δ (ρ₁ b)) \
          Finset.Ico (pairRowLoc Δ (ρ₂ b)) (pairColLoc Δ (ρ₂ b))).card ≤
        (inBlk b (blockLeadSet hkB hB hΔ hBpos ρ₁) \
          inBlk b (blockLeadSet hkB hB hΔ hBpos ρ₂)).card := by
      intro ρ₁ ρ₂
      let g : Nat → Fin (n * n) := fun r =>
        if hr : b.val * B + (r + 1) < n then
          flatMatIdx ⟨b.val * B + (r + 1), hr⟩ ⟨b.val * B + r, by omega⟩
        else ⟨0, by
          have : 0 < k * B := by
            have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 b)
            nlinarith
          have hn : 0 < n := by omega
          nlinarith⟩
      set D := Finset.Ico (pairRowLoc Δ (ρ₁ b)) (pairColLoc Δ (ρ₁ b)) \
        Finset.Ico (pairRowLoc Δ (ρ₂ b)) (pairColLoc Δ (ρ₂ b))
      have hinj : Set.InjOn g (D : Set Nat) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ < pairColLoc Δ (ρ₁ b) :=
          (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hr₁)).1).2
        have h2 : r₂ < pairColLoc Δ (ρ₁ b) :=
          (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hr₂)).1).2
        have hlt1 : b.val * B + (r₁ + 1) < n := by
          have := pairColLoc_lt hB hΔ (ρ₁ b)
          have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
        have hlt2 : b.val * B + (r₂ + 1) < n := by
          have := pairColLoc_lt hB hΔ (ρ₁ b)
          have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
        simp only [g, hlt1, hlt2, ↓reduceDIte] at heq
        have hcol := congrArg Fin.val (flatMatIdx_injective heq).2
        dsimp only at hcol; omega
      have hsub : D.image g ⊆
          inBlk b (blockLeadSet hkB hB hΔ hBpos ρ₁) \
            inBlk b (blockLeadSet hkB hB hΔ hBpos ρ₂) := by
        intro idx hidx
        rw [Finset.mem_image] at hidx
        obtain ⟨r, hr, rfl⟩ := hidx
        rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hr
        have hcol1 := pairColLoc_lt hB hΔ (ρ₁ b)
        have hr1B : r + 1 < B := by omega
        have hlt : b.val * B + (r + 1) < n := by
          have : (b.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B b.isLt; nlinarith
        simp only [g, hlt, ↓reduceDIte, Finset.mem_sdiff, inBlk, blockLeadSet, Finset.mem_filter]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [mem_permGraph_iff]
          apply Fin.ext
          rw [blockPerm_apply_inBlock hkB hB hΔ hBpos ρ₁ b hr1B hlt]
          have hcyc := (blockCycleFn_subdiag_iff (pairRowLoc_lt_pairColLoc hΔ (ρ₁ b))).mpr hr.1
          dsimp only; rw [hcyc]
        · intro hm
          rw [blockMatchSet, Finset.mem_image] at hm
          obtain ⟨b', -, heq⟩ := hm
          have hrow := congrArg Fin.val (flatMatIdx_injective heq).1
          simp only [blockDropRow] at hrow
          have h1 : pairRowLoc Δ (ρ₁ b') < B :=
            (pairRowLoc_lt_pairColLoc hΔ (ρ₁ b')).trans (pairColLoc_lt hB hΔ (ρ₁ b'))
          have hb' : b' = b := by
            apply Fin.ext
            have d1 : (b'.val * B + pairRowLoc Δ (ρ₁ b')) / B = b'.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.add_zero]
            have d2 : (b.val * B + (r + 1)) / B = b.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr1B, Nat.add_zero]
            rw [← d1, hrow, d2]
          subst hb'; omega
        · rw [flatMatRow_flatMatIdx]
          change (b.val * B + (r + 1)) / B = b.val
          rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr1B, Nat.add_zero]
        · rintro ⟨⟨hpg, _⟩, _⟩
          rw [mem_permGraph_iff] at hpg
          have hval := congrArg Fin.val hpg
          rw [blockPerm_apply_inBlock hkB hB hΔ hBpos ρ₂ b hr1B hlt] at hval
          have hcyc : blockCycleFn (pairRowLoc Δ (ρ₂ b)) (pairColLoc Δ (ρ₂ b)) (r + 1) = r := by
            dsimp only at hval; omega
          exact hr.2 ((blockCycleFn_subdiag_iff (pairRowLoc_lt_pairColLoc hΔ (ρ₂ b))).mp hcyc)
      calc D.card = (D.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsum := pair_interval_symmDiff_ge hΔ (Ne.symm hne)
    have hle1 : (Finset.Ico (pairRowLoc Δ (τ b)) (pairColLoc Δ (τ b)) \
        Finset.Ico (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b))).card ≤
        (inBlk b Lτ \ inBlk b Lσ).card := hsub_embed τ σ
    have hle2 : (Finset.Ico (pairRowLoc Δ (σ b)) (pairColLoc Δ (σ b)) \
        Finset.Ico (pairRowLoc Δ (τ b)) (pairColLoc Δ (τ b))).card ≤
        (inBlk b Lσ \ inBlk b Lτ).card := hsub_embed σ τ
    rw [hfilt]; omega
  -- Sum disjoint per-block contributions over all differing blocks `b`.
  set diffBlks := Finset.univ.filter fun b : Fin k => σ b ≠ τ b
  have hbi : diffBlks.biUnion (fun b => inBlk b (Lτ \ Lσ)) ⊆ Lτ \ Lσ := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨b, -, hx'⟩ := hx
    exact (Finset.mem_filter.mp hx').1
  have hdisj : (diffBlks : Set (Fin k)).PairwiseDisjoint fun b => inBlk b (Lτ \ Lσ) := by
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  calc hammingDist σ τ * Δ = ∑ _b ∈ diffBlks, Δ := by
        rw [Finset.sum_const, smul_eq_mul]; rfl
    _ ≤ ∑ b ∈ diffBlks, (inBlk b (Lτ \ Lσ)).card :=
        Finset.sum_le_sum fun b hb => hblk_diff b (Finset.mem_filter.mp hb).2
    _ = (diffBlks.biUnion fun b => inBlk b (Lτ \ Lσ)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Lτ \ Lσ).card := Finset.card_le_card hbi

/-! ## Section 4: Discrete Cauchy–Schwarz Shifted-PD Lower Bound -/

/-- Monotonicity ratio of `C(N + ℓ - d, N)` vs `C(N + ℓ, N)`:
`C(N + ℓ - d, N) * (N + ℓ) ^ d ≤ C(N + ℓ, N) * ℓ ^ d` for all `d ≤ ℓ`. -/
theorem choose_sub_mul_pow_le (N ℓ : Nat) :
    ∀ d : Nat, d ≤ ℓ → Nat.choose (N + ℓ - d) N * (N + ℓ) ^ d ≤ Nat.choose (N + ℓ) N * ℓ ^ d
  | 0, _ => by simp
  | d + 1, hd => by
      have ih := choose_sub_mul_pow_le N ℓ d (by omega)
      set m := ℓ - (d + 1)
      have hstep := Nat.choose_mul_succ_eq (N + m) N
      have hsub : N + m + 1 - N = m + 1 := by omega
      rw [hsub] at hstep
      have h1 : N + ℓ - (d + 1) = N + m := by omega
      have h2 : N + ℓ - d = N + m + 1 := by omega
      have hm_le : m + 1 ≤ ℓ := by omega
      have hkey : (m + 1) * (N + ℓ) ≤ ℓ * (N + m + 1) := by nlinarith
      have hpos : 0 < N + m + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc Nat.choose (N + ℓ - (d + 1)) N * (N + ℓ) ^ (d + 1) * (N + m + 1)
          = (Nat.choose (N + m) N * (N + m + 1)) * (N + ℓ) ^ (d + 1) := by rw [h1]; ring
        _ = (Nat.choose (N + m + 1) N * (m + 1)) * ((N + ℓ) ^ d * (N + ℓ)) := by
            rw [hstep, pow_succ]
        _ = (Nat.choose (N + ℓ - d) N * (N + ℓ) ^ d) * ((m + 1) * (N + ℓ)) := by rw [h2]; ring
        _ ≤ (Nat.choose (N + ℓ) N * ℓ ^ d) * (ℓ * (N + m + 1)) := Nat.mul_le_mul ih hkey
        _ = Nat.choose (N + ℓ) N * ℓ ^ (d + 1) * (N + m + 1) := by rw [pow_succ]; ring

/-- Exact cardinality of a shifted cone `A L := (monosLE univ ℓ).image (· + subsetMono L)`:
always equals `C(N + ℓ, N)`. -/
theorem card_shiftedCone {N : Nat} (L : Finset (Fin N)) (ℓ : Nat) :
    ((monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono L)).card =
      Nat.choose (N + ℓ) N := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_monosLE,
    Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]

/-- Pairwise intersection bound for two shifted cones:
`|(A L₁) ∩ (A L₂)| ≤ C(N + ℓ, N) · (ℓ / (N + ℓ)) ^ |L₂ \ L₁|` in `ℚ` (for `1 ≤ N`). -/
theorem card_shiftedCone_inter_le_rat {N : Nat} (hN : 1 ≤ N) (L₁ L₂ : Finset (Fin N)) (ℓ : Nat) :
    ((((monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono L₁)) ∩
      ((monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono L₂))).card : ℚ) ≤
      (Nat.choose (N + ℓ) N : ℚ) * ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ (L₂ \ L₁).card := by
  classical
  set d := (L₂ \ L₁).card
  set A₁ := (monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono L₁)
  set A₂ := (monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono L₂)
  by_cases hd : d ≤ ℓ
  · -- Every `ν ∈ A₁ ∩ A₂` has `ν = μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁` with `deg μ₀ ≤ ℓ - d`.
    have hsub : A₁ ∩ A₂ ⊆
        (monosLE (Finset.univ : Finset (Fin N)) (ℓ - d)).image
          (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁) := by
      intro ν hν
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
      obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, hμ₂, heq⟩⟩ := hν
      have hle : subsetMono (L₂ \ L₁) ≤ μ₁ := by
        intro x
        rw [subsetMono_apply]
        split_ifs with hx
        · rw [Finset.mem_sdiff] at hx
          have hfx := DFunLike.congr_fun heq x
          simp only [Finsupp.add_apply, subsetMono_apply, hx.1, hx.2, ↓reduceIte] at hfx
          omega
        · exact Nat.zero_le _
      have hdeg_sdiff : (subsetMono (L₂ \ L₁)).degree = d := by
        rw [Finsupp.degree_eq_sum]
        simp only [subsetMono_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_one, d]
      have hsplit : μ₁ = (μ₁ - subsetMono (L₂ \ L₁)) + subsetMono (L₂ \ L₁) :=
        (tsub_add_cancel_of_le hle).symm
      have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
      have hdeg0 : (μ₁ - subsetMono (L₂ \ L₁)).degree ≤ ℓ - d := by
        have hadd : μ₁.degree = (μ₁ - subsetMono (L₂ \ L₁)).degree + (subsetMono (L₂ \ L₁)).degree := by
          conv_lhs => rw [hsplit, map_add]
        omega
      rw [Finset.mem_image]
      exact ⟨μ₁ - subsetMono (L₂ \ L₁), mem_monosLE.mpr ⟨Finset.subset_univ _, hdeg0⟩, by
        rw [← hsplit]⟩
    have hcard : (A₁ ∩ A₂).card ≤ Nat.choose (N + ℓ - d) N := by
      calc (A₁ ∩ A₂).card
          ≤ ((monosLE (Finset.univ : Finset (Fin N)) (ℓ - d)).image
              (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁)).card := Finset.card_le_card hsub
        _ ≤ (monosLE (Finset.univ : Finset (Fin N)) (ℓ - d)).card := Finset.card_image_le
        _ = Nat.choose (N + (ℓ - d)) N := by
            rw [card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]
        _ = Nat.choose (N + ℓ - d) N := by rw [show N + (ℓ - d) = N + ℓ - d by omega]
    have hnat : (A₁ ∩ A₂).card * (N + ℓ) ^ d ≤ Nat.choose (N + ℓ) N * ℓ ^ d :=
      (Nat.mul_le_mul_right _ hcard).trans (choose_sub_mul_pow_le N ℓ d hd)
    have hpos : (0 : ℚ) < ((N + ℓ : ℚ)) ^ d := by positivity
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpos]
    exact_mod_cast hnat
  · -- When `ℓ < d`, the intersection is empty.
    have hemp : A₁ ∩ A₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ν hν
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
      obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, _, heq⟩⟩ := hν
      have hle : subsetMono (L₂ \ L₁) ≤ μ₁ := by
        intro x
        rw [subsetMono_apply]
        split_ifs with hx
        · rw [Finset.mem_sdiff] at hx
          have hfx := DFunLike.congr_fun heq x
          simp only [Finsupp.add_apply, subsetMono_apply, hx.1, hx.2, ↓reduceIte] at hfx
          omega
        · exact Nat.zero_le _
      have hdeg_le : (subsetMono (L₂ \ L₁)).degree ≤ μ₁.degree := Finsupp.degree_mono hle
      have hdeg_sdiff : (subsetMono (L₂ \ L₁)).degree = d := by
        rw [Finsupp.degree_eq_sum]
        simp only [subsetMono_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_one, d]
      have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Hamming-weight generating identity:
`∑ τ : Fin k → PairIdx M, q ^ hammingDist σ τ = (1 + (C(M, 2) - 1) * q) ^ k`. -/
theorem sum_pow_hammingDist {k M : Nat} (q : ℚ) (σ : Fin k → PairIdx M) :
    (∑ τ : Fin k → PairIdx M, q ^ hammingDist σ τ) =
      (1 + ((Nat.choose M 2 - 1 : Nat) : ℚ) * q) ^ k := by
  classical
  have hterm : ∀ τ : Fin k → PairIdx M,
      q ^ hammingDist σ τ = ∏ b : Fin k, (if σ b ≠ τ b then q else 1) := by
    intro τ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (b : Fin k) (x : PairIdx M) => if σ b ≠ x then q else 1)]
  have hinner : ∀ b : Fin k,
      (∑ x : PairIdx M, if σ b ≠ x then q else 1) = 1 + ((Nat.choose M 2 - 1 : Nat) : ℚ) * q := by
    intro b
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (Finset.univ.filter fun x : PairIdx M => ¬ σ b ≠ x) = {σ b} := by
      ext x; simp [eq_comm]
    have h2 : (Finset.univ.filter fun x : PairIdx M => σ b ≠ x) = Finset.univ.erase (σ b) := by
      ext x; simp [ne_comm]
    rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_pairIdx, Nat.cast_one, add_comm]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Discrete Cauchy–Schwarz lower bound on the cardinality of a finite union:**
`(∑ σ, |A σ|)² ≤ |⋃ σ, A σ| · ∑ σ, ∑ τ, |A σ ∩ A τ|` in `ℚ`. -/
theorem finset_biUnion_card_cauchy_schwarz {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) :
    ((∑ σ : ι, ((A σ).card : ℚ)) ^ 2) ≤
      (((Finset.univ.biUnion A).card : ℚ)) *
        ∑ σ : ι, ∑ τ : ι, (((A σ ∩ A τ).card : ℚ)) := by
  classical
  set U := Finset.univ.biUnion A
  let deg : α → ℚ := fun x => ((Finset.univ.filter fun σ : ι => x ∈ A σ).card : ℚ)
  have h1 : (∑ σ : ι, ((A σ).card : ℚ)) = ∑ x ∈ U, deg x := by
    have hsum : ∀ σ : ι, ((A σ).card : ℚ) = ∑ x ∈ U, if x ∈ A σ then (1 : ℚ) else 0 := by
      intro σ
      rw [Finset.sum_boole]
      congr 1
      have hsub : A σ ⊆ U := Finset.subset_biUnion_of_mem A (Finset.mem_univ σ)
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_boole]
  have h2 : (∑ σ : ι, ∑ τ : ι, (((A σ ∩ A τ).card : ℚ))) = ∑ x ∈ U, (deg x) ^ 2 := by
    have hpair : ∀ σ τ : ι,
        (((A σ ∩ A τ).card : ℚ)) = ∑ x ∈ U, (if x ∈ A σ then (1 : ℚ) else 0) *
          (if x ∈ A τ then (1 : ℚ) else 0) := by
      intro σ τ
      have hite : ∀ x : α, (if x ∈ A σ then (1 : ℚ) else 0) * (if x ∈ A τ then (1 : ℚ) else 0) =
          if x ∈ A σ ∩ A τ then (1 : ℚ) else 0 := by
        intro x; by_cases h₁ : x ∈ A σ <;> by_cases h₂ : x ∈ A τ <;> simp [h₁, h₂]
      simp_rw [hite, Finset.sum_boole]
      congr 1
      have hsub : A σ ∩ A τ ⊆ U :=
        Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem A (Finset.mem_univ σ))
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp_rw [hpair]
    calc ∑ σ : ι, ∑ τ : ι, ∑ x ∈ U,
            (if x ∈ A σ then (1 : ℚ) else 0) * (if x ∈ A τ then (1 : ℚ) else 0)
        = ∑ σ : ι, ∑ x ∈ U, ∑ τ : ι,
            (if x ∈ A σ then (1 : ℚ) else 0) * (if x ∈ A τ then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ x ∈ U, ∑ σ : ι, ∑ τ : ι,
            (if x ∈ A σ then (1 : ℚ) else 0) * (if x ∈ A τ then (1 : ℚ) else 0) := Finset.sum_comm
      _ = ∑ x ∈ U, (deg x) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq]
          have hd : deg x = ∑ σ : ι, if x ∈ A σ then (1 : ℚ) else 0 := by
            rw [Finset.sum_boole]
          rw [hd, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- **GKKS Block-Subdiagonal Shifted-PD Lower Bound (`gkks_block_spdDim_lb`):**
over every `[Field F]` and for every non-vanishing permutation weight `w`, whenever `1 ≤ n`,
`1 ≤ Δ`, `2 ≤ M`, `k * (2 * M * Δ) ≤ n`,
`(C(M, 2))^k · C(n² + ℓ, n²) ≤ spdDim F k ℓ (weightedPermPoly n w) · (1 + C(M, 2) · (ℓ / (n² + ℓ))^Δ)^k`. -/
theorem gkks_block_spdDim_lb {F : Type} [Field F] {n k M Δ : Nat}
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hkB : k * (2 * M * Δ) ≤ n)
    (w : Equiv.Perm (Fin n) → F) (hw : ∀ τ, w τ ≠ 0) (ℓ : Nat) :
    ((Nat.choose M 2 : ℚ) ^ k) * (Nat.choose (n * n + ℓ) (n * n) : ℚ) ≤
      (spdDim F k ℓ (weightedPermPoly n w) : ℚ) *
        (1 + (Nat.choose M 2 : ℚ) * ((ℓ : ℚ) / (n * n + ℓ : ℚ)) ^ Δ) ^ k := by
  classical
  set B := 2 * M * Δ
  have hBpos : 0 < B := by positivity
  have hN : 1 ≤ n * n := by nlinarith
  set P := Nat.choose M 2
  have hPpos : 0 < P := Nat.choose_pos hM
  have hN_cast : ((n * n : Nat) : ℚ) = (n : ℚ) * (n : ℚ) := Nat.cast_mul n n
  set q : ℚ := (ℓ : ℚ) / (((n * n : Nat) : ℚ) + (ℓ : ℚ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℚ) ≤ (n * n : ℚ) := by positivity
    linarith
  -- Shifted cones `A σ = { μ + subsetMono (blockLeadSet σ) | deg μ ≤ ℓ }`.
  let A : (Fin k → PairIdx M) → Finset (Fin (n * n) →₀ ℕ) := fun σ =>
    (monosLE (Finset.univ : Finset (Fin (n * n))) ℓ).image
      (fun μ => μ + subsetMono (blockLeadSet hkB le_rfl hΔ hBpos σ))
  set U := Finset.univ.biUnion A
  -- Every element of `U` is the lex-leading monomial of an element of `spdSpace F k ℓ (weightedPermPoly n w)`.
  have hU_le_dim : U.card ≤ spdDim F k ℓ (weightedPermPoly n w) := by
    let idx := (Finset.univ : Finset (Fin k → PairIdx M)) ×ˢ
      monosLE (Finset.univ : Finset (Fin (n * n))) ℓ
    let gen : (Fin k → PairIdx M) × (Fin (n * n) →₀ ℕ) → MvPolynomial (Fin (n * n)) F :=
      fun p => MvPolynomial.monomial p.2 (1 : F) *
        subsetPDeriv (blockMatchSet hkB le_rfl hΔ p.1) (weightedPermPoly n w)
    let lm : (Fin k → PairIdx M) × (Fin (n * n) →₀ ℕ) → (Fin (n * n) →₀ ℕ) :=
      fun p => p.2 + subsetMono (blockLeadSet hkB le_rfl hΔ hBpos p.1)
    have hU_eq : U = idx.image lm := by
      ext ν
      simp only [U, A, idx, lm, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product]
      constructor
      · rintro ⟨σ, μ, hμ, rfl⟩; exact ⟨(σ, μ), hμ, rfl⟩
      · rintro ⟨⟨σ, μ⟩, hμ, rfl⟩; exact ⟨σ, μ, hμ, rfl⟩
    rw [hU_eq]
    refine spdDim_ge_card_lexLeadingMonomials k ℓ (weightedPermPoly n w) idx gen ?_ lm ?_
    · rintro ⟨σ, μ⟩ hp
      rw [Finset.mem_product, mem_monosLE] at hp
      exact monomial_mul_subsetPDeriv_mem_spdSpace hp.2.2 (blockMatchSet_card hkB le_rfl hΔ σ) _
    · rintro ⟨σ, μ⟩ _
      exact isOrderLeading_monomial_mul lexLt lexLt_add_left
        (subsetPDeriv_weightedPermPoly_isLexLeading hkB le_rfl hΔ hBpos w hw σ) μ
  -- Apply discrete Cauchy–Schwarz to `A`.
  have hcs := finset_biUnion_card_cauchy_schwarz A
  have hcard_pi : Fintype.card (Fin k → PairIdx M) = P ^ k := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; exact card_pairIdx M
  have hsumA : (∑ σ : Fin k → PairIdx M, ((A σ).card : ℚ)) =
      (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) := by
    rw [Finset.sum_congr rfl fun σ _ => by rw [card_shiftedCone _ ℓ]]
    rw [Finset.sum_const, Finset.card_univ, hcard_pi, nsmul_eq_mul, Nat.cast_pow]
  have hsumInter : (∑ σ : Fin k → PairIdx M, ∑ τ : Fin k → PairIdx M, (((A σ ∩ A τ).card : ℚ))) ≤
      (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k := by
    have hrow : ∀ σ : Fin k → PairIdx M,
        (∑ τ : Fin k → PairIdx M, (((A σ ∩ A τ).card : ℚ))) ≤
          (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k := by
      intro σ
      calc ∑ τ : Fin k → PairIdx M, (((A σ ∩ A τ).card : ℚ))
          ≤ ∑ τ : Fin k → PairIdx M, (Nat.choose (n * n + ℓ) (n * n) : ℚ) *
              q ^ (blockLeadSet hkB le_rfl hΔ hBpos τ \ blockLeadSet hkB le_rfl hΔ hBpos σ).card :=
            Finset.sum_le_sum fun τ _ =>
              card_shiftedCone_inter_le_rat hN (blockLeadSet hkB le_rfl hΔ hBpos σ)
                (blockLeadSet hkB le_rfl hΔ hBpos τ) ℓ
        _ ≤ ∑ τ : Fin k → PairIdx M, (Nat.choose (n * n + ℓ) (n * n) : ℚ) *
              (q ^ Δ) ^ hammingDist σ τ := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [← pow_mul, mul_comm Δ]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0 hq1 (blockLeadSet_sdiff_ge hkB le_rfl hΔ hBpos σ τ))
              (Nat.cast_nonneg _)
        _ = (Nat.choose (n * n + ℓ) (n * n) : ℚ) *
              ∑ τ : Fin k → PairIdx M, (q ^ Δ) ^ hammingDist σ τ := by rw [← Finset.mul_sum]
        _ = (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + ((P - 1 : Nat) : ℚ) * q ^ Δ) ^ k := by
            rw [sum_pow_hammingDist]
        _ ≤ (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
            have hle : ((P - 1 : Nat) : ℚ) ≤ (P : ℚ) := by exact_mod_cast Nat.sub_le P 1
            have : ((P - 1 : Nat) : ℚ) * q ^ Δ ≤ (P : ℚ) * q ^ Δ :=
              mul_le_mul_of_nonneg_right hle (by positivity)
            linarith
    calc ∑ σ : Fin k → PairIdx M, ∑ τ : Fin k → PairIdx M, (((A σ ∩ A τ).card : ℚ))
        ≤ ∑ _σ : Fin k → PairIdx M,
            (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k :=
          Finset.sum_le_sum fun σ _ => hrow σ
      _ = (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, hcard_pi, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
  rw [hsumA] at hcs
  have hsumInter_nn : (0 : ℚ) ≤
      ∑ σ : Fin k → PairIdx M, ∑ τ : Fin k → PairIdx M, (((A σ ∩ A τ).card : ℚ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcomb : ((P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ)) ^ 2 ≤
      (spdDim F k ℓ (weightedPermPoly n w) : ℚ) *
        ((P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k) :=
    hcs.trans (mul_le_mul (by exact_mod_cast hU_le_dim) hsumInter hsumInter_nn (Nat.cast_nonneg _))
  have hfac_pos : (0 : ℚ) < (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) := by
    have hch : 0 < Nat.choose (n * n + ℓ) (n * n) := Nat.choose_pos (by omega)
    positivity
  have hres : (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) ≤
      (spdDim F k ℓ (weightedPermPoly n w) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k := by
    refine le_of_mul_le_mul_left ?_ hfac_pos
    calc (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) *
            ((P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ))
        = ((P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ)) ^ 2 := by ring
      _ ≤ (spdDim F k ℓ (weightedPermPoly n w) : ℚ) *
            ((P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k) :=
          hcomb
      _ = (P : ℚ) ^ k * (Nat.choose (n * n + ℓ) (n * n) : ℚ) *
            ((spdDim F k ℓ (weightedPermPoly n w) : ℚ) * (1 + (P : ℚ) * q ^ Δ) ^ k) := by ring
  simpa only [q, hN_cast] using hres

/-- **GKKS Block Shifted-PD Lower Bound for `Det_n` and `Perm_n` (`gkks_det_perm_spdDim_lb`):**
identical characteristic-free lower bound for both `detPoly F n` and `permPoly F n`. -/
theorem gkks_det_perm_spdDim_lb (F : Type) [Field F] {n k M Δ : Nat}
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hkB : k * (2 * M * Δ) ≤ n) (ℓ : Nat) :
    ((Nat.choose M 2 : ℚ) ^ k) * (Nat.choose (n * n + ℓ) (n * n) : ℚ) ≤
      (spdDim F k ℓ (detPoly F n) : ℚ) *
        (1 + (Nat.choose M 2 : ℚ) * ((ℓ : ℚ) / (n * n + ℓ : ℚ)) ^ Δ) ^ k ∧
    ((Nat.choose M 2 : ℚ) ^ k) * (Nat.choose (n * n + ℓ) (n * n) : ℚ) ≤
      (spdDim F k ℓ (permPoly F n) : ℚ) *
        (1 + (Nat.choose M 2 : ℚ) * ((ℓ : ℚ) / (n * n + ℓ : ℚ)) ^ Δ) ^ k := by
  constructor
  · rw [← weightedPermPoly_sign]
    exact gkks_block_spdDim_lb hn hΔ hM hkB _ (fun σ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) ℓ
  · rw [← weightedPermPoly_one]
    exact gkks_block_spdDim_lb hn hΔ hM hkB _ (fun _ => one_ne_zero) ℓ

/-! ## Section 5: Pure `ℚ` Binomial Bounds & Unconditional `2^{Ω(n/t)}` / `2^{Ω(√n)}` Depth-4 LBs -/

/-- `2 ^ (j - 1) ≤ j!` for all `1 ≤ j`. -/
theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := two_pow_pred_le_factorial (j + 1) (by omega)
      rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ, Nat.factorial_succ]
      nlinarith

/-- Elementary `e < 3` bound in `ℕ`: `(m + 1) ^ m ≤ 3 * m ^ m` for every `m : Nat`. -/
theorem add_one_pow_le_three_mul_pow (m : Nat) : (m + 1) ^ m ≤ 3 * m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · -- Divide by `m ^ m` in `ℚ`: `((m+1)/m)^m = ∑_{j=0}^m C(m,j) / m^j ≤ 1 + ∑_{j=1}^m (1/2)^{j-1} ≤ 3`.
    suffices hq : ((m + 1 : ℚ)) ^ m ≤ 3 * (m : ℚ) ^ m by exact_mod_cast hq
    have hmpos : (0 : ℚ) < (m : ℚ) ^ m := by positivity
    rw [← div_le_iff₀ hmpos, ← div_pow, show (m + 1 : ℚ) / m = 1 / m + 1 by field_simp; ring, add_pow]
    simp only [one_pow, mul_one, one_div, inv_pow]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((m : ℚ) ^ j)⁻¹ * (Nat.choose m j : ℚ) ≤
          if j = 0 then (1 : ℚ) else ((2 : ℚ) ^ (j - 1))⁻¹ := by
      intro j _
      split_ifs with hj
      · subst hj; simp
      · have h1 : Nat.choose m j * 2 ^ (j - 1) ≤ m ^ j := by
          calc Nat.choose m j * 2 ^ (j - 1)
              ≤ Nat.choose m j * j.factorial :=
                Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j (by omega))
            _ = m.descFactorial j := by
                rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose m j).symm
            _ ≤ m ^ j := Nat.descFactorial_le_pow m j
        have h1q : (Nat.choose m j : ℚ) * (2 : ℚ) ^ (j - 1) ≤ (m : ℚ) ^ j := by exact_mod_cast h1
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
    have hgeom : ∀ r : Nat, 1 ≤ r → (∑ j ∈ Finset.range (r + 1),
        if j = 0 then (1 : ℚ) else ((2 : ℚ) ^ (j - 1))⁻¹) ≤ 3 - ((2 : ℚ) ^ (r - 1))⁻¹ := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simp [Finset.sum_range_succ]; norm_num
          · have ih' := ih hrpos
            rw [Finset.sum_range_succ]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hpow : ((2 : ℚ) ^ (r - 1))⁻¹ = 2 * ((2 : ℚ) ^ r)⁻¹ := by
              conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_inv]
              ring
            linarith
    calc ∑ j ∈ Finset.range (m + 1), ((m : ℚ) ^ j)⁻¹ * (Nat.choose m j : ℚ)
        ≤ ∑ j ∈ Finset.range (m + 1), if j = 0 then (1 : ℚ) else ((2 : ℚ) ^ (j - 1))⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ 3 - ((2 : ℚ) ^ (m - 1))⁻¹ := hgeom m hm
      _ ≤ 3 := by
          have h0 : (0 : ℚ) ≤ ((2 : ℚ) ^ (m - 1))⁻¹ := by positivity
          linarith

/-- Stirling-style lower bound in `ℕ`: `k ^ k ≤ 3 ^ k * k!` for all `k : Nat`. -/
theorem pow_self_le_three_pow_mul_factorial : ∀ k : Nat, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp
  | k + 1 => by
      have ih := pow_self_le_three_pow_mul_factorial k
      have he := add_one_pow_le_three_mul_pow k
      calc (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := by ring
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ he
        _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (k + 1) * (k + 1).factorial := by rw [pow_succ, Nat.factorial_succ]; ring

/-- `C(a, k) * k ^ k ≤ (3 * a) ^ k` for all `a, k : Nat`. -/
theorem choose_mul_pow_le_three_mul_pow (a k : Nat) :
    Nat.choose a k * k ^ k ≤ (3 * a) ^ k := by
  have hfpos : 0 < k.factorial := Nat.factorial_pos k
  refine Nat.le_of_mul_le_mul_right ?_ hfpos
  calc Nat.choose a k * k ^ k * k.factorial
      = (k.factorial * Nat.choose a k) * k ^ k := by ring
    _ = a.descFactorial k * k ^ k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ a ^ k * (3 ^ k * k.factorial) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow a k) (pow_self_le_three_pow_mul_factorial k)
    _ = (3 * a) ^ k * k.factorial := by rw [mul_pow]; ring

/-- Shift-ratio bound at `ℓ = t * N` (`1 ≤ t`):
`C(N + t * N + k * (t - 1), N) ≤ 3 ^ k * C(N + t * N, N)`. -/
theorem choose_add_shift_le_three_pow (N t k : Nat) (ht : 1 ≤ t) :
    Nat.choose (N + t * N + k * (t - 1)) N ≤ 3 ^ k * Nat.choose (N + t * N) N := by
  have h1 := choose_add_mul_pow_le_of_mul N (t * N) t le_rfl (k * (t - 1))
  have h2 : (t + 1) ^ (t - 1) ≤ 3 * t ^ (t - 1) := by
    have he := add_one_pow_le_three_mul_pow t
    refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < t)
    calc (t + 1) ^ (t - 1) * t ≤ (t + 1) ^ (t - 1) * (t + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ t)
      _ = (t + 1) ^ t := by rw [← pow_succ, Nat.sub_add_cancel ht]
      _ ≤ 3 * t ^ t := he
      _ = 3 * t ^ (t - 1) * t := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
  have h3 : (t + 1) ^ (k * (t - 1)) ≤ 3 ^ k * t ^ (k * (t - 1)) := by
    rw [Nat.mul_comm k, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left h2 k
  have hpos : 0 < t ^ (k * (t - 1)) := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc Nat.choose (N + t * N + k * (t - 1)) N * t ^ (k * (t - 1))
      ≤ Nat.choose (N + t * N) N * (t + 1) ^ (k * (t - 1)) := h1
    _ ≤ Nat.choose (N + t * N) N * (3 ^ k * t ^ (k * (t - 1))) := Nat.mul_le_mul_left _ h3
    _ = 3 ^ k * Nat.choose (N + t * N) N * t ^ (k * (t - 1)) := by ring

/-- Decay bound at `ℓ = t * N`: `((t : ℚ) / (t + 1)) ^ (t + 1) ≤ 1 / 2` for every `1 ≤ t`. -/
theorem div_pow_le_inv_two {t : Nat} (ht : 1 ≤ t) :
    ((t : ℚ) / (t + 1 : ℚ)) ^ (t + 1) ≤ 1 / 2 := by
  have htpos : (0 : ℚ) < t := by positivity
  have hge : (-2 : ℚ) ≤ 1 / t := by
    have : (0 : ℚ) ≤ 1 / t := by positivity
    linarith
  have hb := one_add_mul_le_pow hge (t + 1)
  have h1 : (1 : ℚ) + 1 / t = (t + 1 : ℚ) / t := by field_simp
  rw [h1, div_pow] at hb
  have h2 : (2 : ℚ) ≤ 1 + ((t + 1 : Nat) : ℚ) * (1 / t) := by
    have : (1 : ℚ) ≤ ((t + 1 : Nat) : ℚ) / t := by
      rw [one_le_div htpos]; push_cast; linarith
    have heq : ((t + 1 : Nat) : ℚ) * (1 / t) = ((t + 1 : Nat) : ℚ) / t := by ring
    linarith
  have h3 : (2 : ℚ) ≤ (t + 1 : ℚ) ^ (t + 1) / (t : ℚ) ^ (t + 1) := h2.trans hb
  rw [le_div_iff₀ (by positivity)] at h3
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Both `detPoly F n` and `permPoly F n` are nonzero over every `[Field F]`. -/
theorem detPoly_ne_zero (F : Type) [Field F] (n : Nat) : detPoly F n ≠ 0 := by
  intro hz
  have hlead := detPoly_diagLeading F n 0 ∅ Finset.card_empty
  rw [Finset.image_empty, subsetPDeriv_empty, hz] at hlead
  exact hlead.1 (by simp)

/-- `permPoly F n` is nonzero over every `[Field F]`. -/
theorem permPoly_ne_zero (F : Type) [Field F] (n : Nat) : permPoly F n ≠ 0 := by
  intro hz
  have hlead := permPoly_diagLeading F n 0 ∅ Finset.card_empty
  rw [Finset.image_empty, subsetPDeriv_empty, hz] at hlead
  exact hlead.1 (by simp)

/-- Any `SigmaPiSigmaPi` circuit computing `detPoly F n` or `permPoly F n` has `1 ≤ C.size`. -/
theorem one_le_size_of_eval_det_or_perm {F : Type} [Field F] {n : Nat}
    (C : SigmaPiSigmaPi F (n * n)) (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    1 ≤ C.size := by
  rcases Nat.eq_zero_or_pos C.size with hz | hpos
  · have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero hz
    have h0 : C.eval = 0 := by simp [SigmaPiSigmaPi.eval, hnil]
    rcases heval with h | h
    · exact absurd (h0.symm.trans h) (detPoly_ne_zero F n).symm
    · exact absurd (h0.symm.trans h) (permPoly_ne_zero F n).symm
  · exact hpos

/-- **Parameterized GKKS Depth-4 Lower Bound Engine (`gkks_depth4_lb_of_params`):**
for any valid block parameters `(M, L₀, k)` with `1 ≤ t`, `1 ≤ k`, `2 ≤ M`,
`k * (2 * M * (L₀ * (t + 1))) ≤ n`, `C(M, 2) ≤ 2 ^ L₀`, `12 ≤ C(M, 2)`, and
`36 * a ≤ C(M, 2) * k`, every `ΣΠ^{[a]}ΣΠ^{[t]}` circuit computing `Det_n` or `Perm_n` has
`2 ^ k ≤ C.size`. -/
theorem gkks_depth4_lb_of_params (F : Type) [Field F] {n a t k M L₀ : Nat}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hM : 2 ≤ M)
    (hkB : k * (2 * M * (L₀ * (t + 1))) ≤ n)
    (hP_le : Nat.choose M 2 ≤ 2 ^ L₀) (hP_ge12 : 12 ≤ Nat.choose M 2)
    (hP_ge : 36 * a ≤ Nat.choose M 2 * k)
    (C : SigmaPiSigmaPi F (n * n)) (hC : C.HasBounds a t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ k ≤ C.size := by
  set P := Nat.choose M 2
  set Δ := L₀ * (t + 1)
  have hL₀ : 1 ≤ L₀ := by
    by_contra h0; push Not at h0
    have hL : L₀ = 0 := by omega
    rw [hL, pow_zero] at hP_le; omega
  have hΔ : 1 ≤ Δ := Nat.mul_pos hL₀ (Nat.succ_pos t)
  have hn : 1 ≤ n := by
    have hpos : 0 < k * (2 * M * Δ) := Nat.mul_pos hk (Nat.mul_pos (by omega) hΔ)
    omega
  let N := n * n
  let ℓ := t * N
  have hlb_both := gkks_det_perm_spdDim_lb F hn hΔ hM hkB ℓ
  have hlb : (P : ℚ) ^ k * (Nat.choose (N + ℓ) N : ℚ) ≤
      (spdDim F k ℓ C.eval : ℚ) * (1 + (P : ℚ) * ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ Δ) ^ k := by
    rcases heval with h | h <;> rw [h]
    · simpa only [N, Nat.cast_mul] using hlb_both.1
    · simpa only [N, Nat.cast_mul] using hlb_both.2
  -- Show `((ℓ : ℚ) / (N + ℓ)) ^ Δ ≤ 1 / (2 ^ L₀)` and hence `1 + P * q ^ Δ ≤ 2`.
  have hq_eq : (ℓ : ℚ) / (N + ℓ : ℚ) = (t : ℚ) / (t + 1 : ℚ) := by
    have hNpos : (N : ℚ) ≠ 0 := by positivity
    have h1 : (ℓ : ℚ) = (t : ℚ) * (N : ℚ) := by simp [ℓ]
    have h2 : (N : ℚ) + (ℓ : ℚ) = ((t : ℚ) + 1) * (N : ℚ) := by rw [h1]; ring
    rw [h2, h1, mul_div_mul_right _ _ hNpos]
  have hqΔ : ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ Δ ≤ (1 / 2 : ℚ) ^ L₀ := by
    rw [hq_eq, show Δ = (t + 1) * L₀ by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (div_pow_le_inv_two ht) L₀
  have hden : 1 + (P : ℚ) * ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ Δ ≤ 2 := by
    have hPq : (P : ℚ) * ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ Δ ≤ (P : ℚ) * (1 / 2 : ℚ) ^ L₀ :=
      mul_le_mul_of_nonneg_left hqΔ (by positivity)
    have hP2 : (P : ℚ) * (1 / 2 : ℚ) ^ L₀ ≤ 1 := by
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hP_le
    linarith
  -- Upper bound on `spdDim F k ℓ C.eval`.
  have hup_nat : spdDim F k ℓ C.eval ≤
      C.size * (max 1 (Nat.choose a k) * (3 ^ k * Nat.choose (N + ℓ) N)) :=
    (spdDim_sigmaPiSigmaPi_le C hC k ℓ).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_add_shift_le_three_pow N t k ht)))
  have hup : (spdDim F k ℓ C.eval : ℚ) ≤
      (C.size : ℚ) * (max 1 (Nat.choose a k) : ℚ) * 3 ^ k * (Nat.choose (N + ℓ) N : ℚ) := by
    have : (spdDim F k ℓ C.eval : ℚ) ≤
        ((C.size * (max 1 (Nat.choose a k) * (3 ^ k * Nat.choose (N + ℓ) N)) : Nat) : ℚ) := by
      exact_mod_cast hup_nat
    push_cast at this
    linarith
  -- Combine in `ℚ` and cancel `C(N + ℓ, N) > 0`.
  have hch_pos : (0 : ℚ) < (Nat.choose (N + ℓ) N : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right N ℓ)
  have hPk_q : (P : ℚ) ^ k ≤
      (C.size : ℚ) * (max 1 (Nat.choose a k) : ℚ) * 6 ^ k := by
    refine le_of_mul_le_mul_right ?_ hch_pos
    calc (P : ℚ) ^ k * (Nat.choose (N + ℓ) N : ℚ)
        ≤ (spdDim F k ℓ C.eval : ℚ) * (1 + (P : ℚ) * ((ℓ : ℚ) / (N + ℓ : ℚ)) ^ Δ) ^ k := hlb
      _ ≤ ((C.size : ℚ) * (max 1 (Nat.choose a k) : ℚ) * 3 ^ k * (Nat.choose (N + ℓ) N : ℚ)) *
            2 ^ k :=
          mul_le_mul hup (pow_le_pow_left₀ (by positivity) hden k) (by positivity) (by positivity)
      _ = (C.size : ℚ) * (max 1 (Nat.choose a k) : ℚ) * 6 ^ k * (Nat.choose (N + ℓ) N : ℚ) := by
          have : (3 : ℚ) ^ k * 2 ^ k = 6 ^ k := by rw [← mul_pow]; norm_num
          calc _ = (C.size : ℚ) * (max 1 (Nat.choose a k) : ℚ) * (3 ^ k * 2 ^ k) *
                (Nat.choose (N + ℓ) N : ℚ) := by ring
            _ = _ := by rw [this]
  have hPk : P ^ k ≤ C.size * max 1 (Nat.choose a k) * 6 ^ k := by exact_mod_cast hPk_q
  -- Prove `2 ^ k * (max 1 (C(a, k)) * 6 ^ k) ≤ P ^ k`.
  have hdom : 2 ^ k * (max 1 (Nat.choose a k) * 6 ^ k) ≤ P ^ k := by
    have h12 : 2 ^ k * 6 ^ k = 12 ^ k := by rw [← mul_pow]; norm_num
    rw [show 2 ^ k * (max 1 (Nat.choose a k) * 6 ^ k) = max 1 (Nat.choose a k) * (2 ^ k * 6 ^ k)
      by ring, h12]
    rcases le_total (Nat.choose a k) 1 with hle | hge
    · rw [max_eq_left hle, one_mul]
      exact Nat.pow_le_pow_left hP_ge12 k
    · rw [max_eq_right hge]
      have hkk : 0 < k ^ k := Nat.pow_pos hk
      refine Nat.le_of_mul_le_mul_right ?_ hkk
      calc Nat.choose a k * 12 ^ k * k ^ k = (Nat.choose a k * k ^ k) * 12 ^ k := by ring
        _ ≤ (3 * a) ^ k * 12 ^ k := Nat.mul_le_mul_right _ (choose_mul_pow_le_three_mul_pow a k)
        _ = (36 * a) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ (P * k) ^ k := Nat.pow_le_pow_left hP_ge k
        _ = P ^ k * k ^ k := mul_pow P k k
  have hpos : 0 < max 1 (Nat.choose a k) * 6 ^ k := by
    have : 1 ≤ max 1 (Nat.choose a k) := le_max_left _ _
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ k * (max 1 (Nat.choose a k) * 6 ^ k) ≤ P ^ k := hdom
    _ ≤ C.size * max 1 (Nat.choose a k) * 6 ^ k := hPk
    _ = C.size * (max 1 (Nat.choose a k) * 6 ^ k) := by ring

/-- Concrete GKKS constant denominator `2 * 25057 * 29 = 1453306`. -/
def gkksBlockConst : Nat := 1453306

/-- **GKKS Unconditional `2^{Ω(n / t)}` Depth-4 Lower Bound for `Det_n` and `Perm_n`
(`gkks_det_perm_depth4_exp_lb`):**
over **every** field `[Field F]`, every `ΣΠ^{[a]}ΣΠ^{[t]}` circuit (`1 ≤ t`,
`a * (t + 1) ≤ 3 * n`) computing `detPoly F n` or `permPoly F n` has size at least
`2 ^ (n / (1453306 * (t + 1)))`. -/
theorem gkks_det_perm_depth4_exp_lb (F : Type) [Field F] {n a t : Nat} (ht : 1 ≤ t)
    (hat : a * (t + 1) ≤ 3 * n) (C : SigmaPiSigmaPi F (n * n)) (hC : C.HasBounds a t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (n / (gkksBlockConst * (t + 1))) ≤ C.size := by
  set k := n / (gkksBlockConst * (t + 1)) with hk_def
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, pow_zero]
    exact one_le_size_of_eval_det_or_perm C heval
  · have hM_val : Nat.choose 25057 2 = 313914096 := by simp [Nat.choose_two_right]
    have hP_le : Nat.choose 25057 2 ≤ 2 ^ 29 := by rw [hM_val]; norm_num
    have hP_ge12 : 12 ≤ Nat.choose 25057 2 := by rw [hM_val]; norm_num
    have hkB : k * (2 * 25057 * (29 * (t + 1))) ≤ n := by
      have : 2 * 25057 * (29 * (t + 1)) = gkksBlockConst * (t + 1) := by
        unfold gkksBlockConst; ring
      rw [this, hk_def]
      exact Nat.div_mul_le_self n _
    have hn_lt : n < (k + 1) * (gkksBlockConst * (t + 1)) := by
      rw [hk_def]
      have hdiv := Nat.lt_div_mul_add (a := n) (b := gkksBlockConst * (t + 1)) (by
        unfold gkksBlockConst; positivity)
      linarith
    have h2k : n ≤ 2 * k * (gkksBlockConst * (t + 1)) := by
      have : k + 1 ≤ 2 * k := by omega
      nlinarith
    have hP_ge : 36 * a ≤ Nat.choose 25057 2 * k := by
      rw [hM_val]
      have hmul : 36 * a * (t + 1) ≤ 313914096 * k * (t + 1) := by
        unfold gkksBlockConst at h2k
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos t)
    exact gkks_depth4_lb_of_params F ht hkpos (by omega) hkB hP_le hP_ge12 hP_ge C hC heval

/-- **GKKS Unconditional `2^{Ω(n / t)}` Lower Bound for Homogeneous / Degree-Sum-Bounded
`ΣΠΣΠ^{[t]}` Circuits (`gkks_det_perm_homog_depth4_exp_lb`):**
with **no** explicit top product fan-in assumption, every `C : SigmaPiSigmaPi F (n * n)` with
`C.HasDegSumBounds n t` (`1 ≤ t`) computing `detPoly F n` or `permPoly F n` has size at least
`2 ^ (n / (1453306 * (t + 1)))`. -/
theorem gkks_det_perm_homog_depth4_exp_lb (F : Type) [Field F] {n t : Nat} (ht : 1 ≤ t)
    (C : SigmaPiSigmaPi F (n * n)) (hC : C.HasDegSumBounds n t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (n / (gkksBlockConst * (t + 1))) ≤ C.size := by
  set k := n / (gkksBlockConst * (t + 1)) with hk_def
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, pow_zero]
    exact one_le_size_of_eval_det_or_perm C heval
  · have hnt : t + 1 ≤ n := by
      have h1 : gkksBlockConst * (t + 1) ≤ n := by
        have hdm : k * (gkksBlockConst * (t + 1)) ≤ n := by
          rw [hk_def]; exact Nat.div_mul_le_self n _
        have h1k : 1 * (gkksBlockConst * (t + 1)) ≤ k * (gkksBlockConst * (t + 1)) :=
          Nat.mul_le_mul_right _ hkpos
        omega
      unfold gkksBlockConst at h1; omega
    -- Merge small factors greedily into at most `a = 2 * n / (t + 1) + 1` factors per gate.
    have hex : ∀ gs : List (SPSPGate F (n * n)),
        (∀ G ∈ gs, (∀ Q ∈ G.factors, Q.totalDegree ≤ t) ∧
          (G.factors.map MvPolynomial.totalDegree).sum ≤ n) →
        ∃ gs' : List (SPSPGate F (n * n)),
          gs'.length = gs.length ∧
          (gs'.map SPSPGate.eval).sum = (gs.map SPSPGate.eval).sum ∧
          (∀ G' ∈ gs', G'.factors.length ≤ 2 * n / (t + 1) + 1 ∧
            ∀ Q ∈ G'.factors, Q.totalDegree ≤ t) := by
      intro gs
      induction gs with
      | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
      | cons G tl ih =>
          intro h
          obtain ⟨G', hGe, hGl, hGd⟩ := exists_merged_gate G (h G (by simp)).1 (h G (by simp)).2
          obtain ⟨tl', htl, hte, htb⟩ := ih fun x hx => h x (by simp [hx])
          refine ⟨G' :: tl', by simp [htl], by simp [hGe, hte], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hGl, hGd⟩
          · exact htb x hx
    obtain ⟨gs', hlen, heval', hbnd⟩ := hex C.gates hC
    let C' : SigmaPiSigmaPi F (n * n) := ⟨gs'⟩
    have hat : (2 * n / (t + 1) + 1) * (t + 1) ≤ 3 * n := by
      have h1 : (2 * n / (t + 1)) * (t + 1) ≤ 2 * n := Nat.div_mul_le_self (2 * n) (t + 1)
      nlinarith
    have hlb := gkks_det_perm_depth4_exp_lb F ht hat C' hbnd (by
      change (gs'.map SPSPGate.eval).sum = detPoly F n ∨
        (gs'.map SPSPGate.eval).sum = permPoly F n
      rw [heval']; exact heval)
    simpa [C', SigmaPiSigmaPi.size, hlen] using hlb

/-- `Nat.sqrt n / 4500000 ≤ n / (1453306 * (t + 1))` whenever `t ≤ Nat.sqrt n + 1`. -/
theorem sqrt_div_gkks_le (n t : Nat) (ht : t ≤ Nat.sqrt n + 1) :
    Nat.sqrt n / 4500000 ≤ n / (gkksBlockConst * (t + 1)) := by
  set s := Nat.sqrt n
  have hsq : s * s ≤ n := Nat.sqrt_le n
  unfold gkksBlockConst
  rw [Nat.le_div_iff_mul_le (by omega)]
  rcases Nat.lt_or_ge s 4500000 with hlt | hge
  · rw [Nat.div_eq_of_lt hlt, zero_mul]; exact Nat.zero_le _
  · have hq : 4500000 * (s / 4500000) ≤ s := Nat.mul_div_le s 4500000
    have h1 : t + 1 ≤ s + 2 := by omega
    have h2 : (s / 4500000) * (1453306 * (t + 1)) * 4500000 ≤ s * (1453306 * (s + 2)) := by
      calc (s / 4500000) * (1453306 * (t + 1)) * 4500000
          = (4500000 * (s / 4500000)) * (1453306 * (t + 1)) := by ring
        _ ≤ s * (1453306 * (s + 2)) := Nat.mul_le_mul hq (Nat.mul_le_mul_left _ h1)
    have h3 : s * (1453306 * (s + 2)) ≤ 4500000 * n := by nlinarith
    exact Nat.le_of_mul_le_mul_right (h2.trans (h3.trans (by ring_nf; exact le_rfl))) (by norm_num)

/-- **GKKS Unconditional `2^{Ω(√n)}` Depth-4 Lower Bound (`gkks_det_perm_depth4_sqrt_lb`):**
over **every** field `[Field F]`, every `ΣΠ^{[2√n + 6]}ΣΠ^{[√n + 1]}` circuit (matching Tavenas's
exact depth-4 chasm fan-in regime!) computing `detPoly F n` or `permPoly F n` has size at least
`2 ^ (Nat.sqrt n / 4500000)`. -/
theorem gkks_det_perm_depth4_sqrt_lb (F : Type) [Field F] {n a t : Nat}
    (ha : a ≤ 2 * Nat.sqrt n + 6) (ht1 : 1 ≤ t) (ht : t ≤ Nat.sqrt n + 1)
    (C : SigmaPiSigmaPi F (n * n)) (hC : C.HasBounds a t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (Nat.sqrt n / 4500000) ≤ C.size := by
  set k := Nat.sqrt n / 4500000
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, pow_zero]
    exact one_le_size_of_eval_det_or_perm C heval
  · have hs : 4500000 ≤ Nat.sqrt n := by
      by_contra hlt; push Not at hlt
      have : k = 0 := Nat.div_eq_of_lt hlt
      omega
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hat : a * (t + 1) ≤ 3 * n := by nlinarith
    exact (Nat.pow_le_pow_right (by norm_num) (sqrt_div_gkks_le n t ht)).trans
      (gkks_det_perm_depth4_exp_lb F ht1 hat C hC heval)

/-- **GKKS Unconditional `2^{Ω(√n)}` Lower Bound for Homogeneous / Degree-Sum-Bounded
`ΣΠΣΠ^{[√n + 1]}` Circuits (`gkks_det_perm_homog_depth4_sqrt_lb`):**
over **every** field `[Field F]`, with **no** explicit top product fan-in assumption, every
degree-sum-bounded `ΣΠΣΠ^{[t]}` circuit (`1 ≤ t ≤ √n + 1`) computing `detPoly F n` or
`permPoly F n` has size at least `2 ^ (Nat.sqrt n / 4500000)`. -/
theorem gkks_det_perm_homog_depth4_sqrt_lb (F : Type) [Field F] {n t : Nat}
    (ht1 : 1 ≤ t) (ht : t ≤ Nat.sqrt n + 1)
    (C : SigmaPiSigmaPi F (n * n)) (hC : C.HasDegSumBounds n t)
    (heval : C.eval = detPoly F n ∨ C.eval = permPoly F n) :
    2 ^ (Nat.sqrt n / 4500000) ≤ C.size :=
  (Nat.pow_le_pow_right (by norm_num) (sqrt_div_gkks_le n t ht)).trans
    (gkks_det_perm_homog_depth4_exp_lb F ht1 C hC heval)

end PNP.KayalShiftedPDDetPermLB
