/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GroebnerMonomialOrderCore
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.AlgebraicGraphColoringEncodingCore
import Mathlib.Data.Nat.Choose.Sum

/-!
# Dubé Cone Decompositions, Exact Hilbert Functions, and Doubly-Exponential Gröbner Bounds

Formalizes Thomas W. Dubé's combinatorial cone-decomposition framework (*SIAM J. Comput.* '90,
`doi:10.1137/0219053`) over arbitrary fields `[Field F]`, prior-art credited cleanly to
`cslib-frontier` (`Nullstellensatz/*`, `PolynomialCalculus/*`):

1. **Polynomial & Monomial Cones (`Section 1`):**
   - Defines `VarsIn`, `SupportedInVars`, `MonoCone`, `PolyCone`, and `ExactConeDecomp`, modeling
     direct-sum decompositions `S = ⊕_i F[U_i] · h_i` in `MvPolynomial (Fin n) F`.
   - Proves `coneDecomp_direct_sum_of_monomialDisjoint` and `coneDecomp_mem_deg_bound`: whenever
     the leading monomial cones `LM(h_i) + ℕ^{U_i}` are pairwise disjoint under `grLex`, the cones
     form an `F`-linear direct sum and every nonzero member representation satisfies
     `polyDeg (q_i · h_i) ≤ polyDeg f` (no degree-cancelling syzygies across cones).
2. **Exact Cone Hilbert Functions & Stars-and-Bars (`Section 2`):**
   - Defines `coneDimAtExactDeg` and proves `card_varsIn_exactDeg_eq_choose` and
     `card_monoCone_exactDeg_eq`: the number of monomials of exact degree `d` inside a cone of base
     degree `d₀` and `k` free variables equals `C(d - d₀ + k - 1, k - 1)` for `d ≥ d₀`, `k ≥ 1`.
   - Establishes `card_union_monoCones_exactDeg_eq_coneHilbertFn` for finite disjoint cone lists.
3. **Constructive Monomial Cone Partitions & Homogenization (`Section 3`):**
   - Constructs `monoIdealComplementDecomp`, an explicit structurally-recursive Stanley/Dubé cone
     decomposition of the monomial complement of any finite monomial ideal in `n` variables, proving
     exact partition completeness, pairwise disjointness, and explicit base-degree bounds.
   - Formalizes homogenization `homogAtDeg` and ring-homomorphism dehomogenization `dehomogPoly`
     in `n + 1` variables (`dehomogPoly_homogAtDeg`, `dehomog_ideal_mem`).
4. **Pure `IMP`, `PurePC`, Reduced `grLex` Gröbner Equivalence & Dubé Bound (`Section 4`):**
   - Defines `PureIMPCertificate` (supporting `1 ∉ I` ideal membership) and `PurePCDerives`, proves
     `purePCDerives_of_pureIMPCertificate` and `purePC_of_groebnerBasis_dube` (degree `≤ max D_G (deg f)`).
   - Proves Dubé's exact Macaulay-shift recurrence closed form `dube_recurrence_closed_form`:
     `b_n ≤ 2 * (d^2 / 2 + d) ^ (2 ^ (n - 1))` (`dubeBoundRat`), together with unconditional Dubé
     bounds for univariate ideals (`n = 1`), monomial ideals, and linear ideals (`d ≤ 1`), plus a
     Clean parameterized Macaulay-shift wrapper (`DubeShiftAdmissible`) for general `(n, d)`.

## References

- Thomas W. Dubé (1990), *The Structure of Polynomial Ideals and Gröbner Bases*,
  *SIAM J. Comput.* 19(4):750–773 (`doi:10.1137/0219053`).
- Grete Hermann (1926), *Die Frage der endlich vielen Schritte in der Theorie der
  Polynomideale*, *Math. Ann.* 95:736–788.
- David Cox, John Little, and Donal O'Shea (1997), *Ideals, Varieties, and Algorithms*.
-/

set_option autoImplicit false

namespace PNP.DubeConeDecompositionGroebnerBoundCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.AlgebraicGraphColoringEncodingCore
open scoped Pointwise

/-! ## Section 1: Polynomial & Monomial Cones, Direct Sums, and Degree Non-Cancellation -/

section PolynomialAndMonomialCones

/-- Monomial `μ` uses only variables inside `U : Finset (Fin n)`. -/
def VarsIn {n : Nat} (U : Finset (Fin n)) (μ : Fin n →₀ Nat) : Prop :=
  ∀ j : Fin n, j ∉ U → μ j = 0

/-- Every monomial in the support of `q` uses only variables in `U`, modeling `q ∈ F[U]`. -/
def SupportedInVars (F : Type) [CommSemiring F] {n : Nat}
    (U : Finset (Fin n)) (q : MvPolynomial (Fin n) F) : Prop :=
  ∀ μ ∈ q.support, VarsIn U μ

/-- The zero monomial is supported in any variable subset `U`. -/
theorem varsIn_zero {n : Nat} (U : Finset (Fin n)) :
    VarsIn U (0 : Fin n →₀ Nat) := by
  intro j _
  rfl

/-- Variable support of monomials is closed under monomial multiplication (`μ + ν`). -/
theorem varsIn_add {n : Nat} {U : Finset (Fin n)} {μ ν : Fin n →₀ Nat}
    (hμ : VarsIn U μ) (hν : VarsIn U ν) : VarsIn U (μ + ν) := by
  intro j hj
  simp [hμ j hj, hν j hj]

/-- Variable support of a single-variable power `single i k` holds iff `k = 0` or `i ∈ U`. -/
theorem varsIn_single_iff {n : Nat} {U : Finset (Fin n)} (i : Fin n) (k : Nat) :
    VarsIn U (Finsupp.single i k) ↔ k = 0 ∨ i ∈ U := by
  constructor
  · intro h
    by_cases hi : i ∈ U
    · exact Or.inr hi
    · left
      have hv := h i hi
      simpa using hv
  · rintro (rfl | hi) j hj
    · simp
    · rw [Finsupp.single_apply]
      split_ifs with hij
      · exact absurd (hij ▸ hi) hj
      · rfl

/-- Variable support is monotone under `Finset` inclusion. -/
theorem varsIn_mono {n : Nat} {U V : Finset (Fin n)} (hUV : U ⊆ V)
    {μ : Fin n →₀ Nat} (h : VarsIn U μ) : VarsIn V μ :=
  fun j hj => h j (fun hmem => hj (hUV hmem))

/-- The zero polynomial belongs to `F[U]` for every `U`. -/
theorem supportedInVars_zero (F : Type) [CommSemiring F] {n : Nat} (U : Finset (Fin n)) :
    SupportedInVars F U (0 : MvPolynomial (Fin n) F) := by
  intro μ hμ
  simp at hμ

/-- Every constant polynomial belongs to `F[U]`. -/
theorem supportedInVars_C (F : Type) [CommSemiring F] {n : Nat}
    (U : Finset (Fin n)) (c : F) :
    SupportedInVars F U (MvPolynomial.C c : MvPolynomial (Fin n) F) := by
  intro μ hμ
  have hm := MvPolynomial.mem_support_iff.mp hμ
  by_cases h0 : μ = 0
  · subst h0; exact varsIn_zero U
  · exfalso
    rw [MvPolynomial.coeff_C] at hm
    simp [Ne.symm h0] at hm

/-- `F[U]` is closed under addition. -/
theorem supportedInVars_add {F : Type} [CommSemiring F] {n : Nat} {U : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F}
    (hp : SupportedInVars F U p) (hq : SupportedInVars F U q) :
    SupportedInVars F U (p + q) := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hp' | hq'
  · exact hp μ hp'
  · exact hq μ hq'

/-- `F[U]` is closed under negation. -/
theorem supportedInVars_neg {F : Type} [CommRing F] {n : Nat} {U : Finset (Fin n)}
    {p : MvPolynomial (Fin n) F} (hp : SupportedInVars F U p) :
    SupportedInVars F U (-p) := by
  intro μ hμ
  rw [MvPolynomial.support_neg] at hμ
  exact hp μ hμ

/-- `F[U]` is closed under subtraction. -/
theorem supportedInVars_sub {F : Type} [CommRing F] {n : Nat} {U : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F}
    (hp : SupportedInVars F U p) (hq : SupportedInVars F U q) :
    SupportedInVars F U (p - q) := by
  rw [sub_eq_add_neg]
  exact supportedInVars_add hp (supportedInVars_neg hq)

/-- `F[U]` is closed under multiplication. -/
theorem supportedInVars_mul {F : Type} [CommSemiring F] {n : Nat} {U : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F}
    (hp : SupportedInVars F U p) (hq : SupportedInVars F U q) :
    SupportedInVars F U (p * q) := by
  intro μ hμ
  have hmul : μ ∈ (p.support + q.support : Finset (Fin n →₀ Nat)) :=
    MvPolynomial.support_mul p q hμ
  rcases Finset.mem_add.mp hmul with ⟨μ₁, h1, μ₂, h2, rfl⟩
  exact varsIn_add (hp μ₁ h1) (hq μ₂ h2)

/-- A monomial `monomial μ c` belongs to `F[U]` whenever `VarsIn U μ`. -/
theorem supportedInVars_monomial {F : Type} [CommSemiring F] {n : Nat}
    {U : Finset (Fin n)} {μ : Fin n →₀ Nat} (hμ : VarsIn U μ) (c : F) :
    SupportedInVars F U (MvPolynomial.monomial μ c : MvPolynomial (Fin n) F) := by
  intro ν hν
  have hmem := MvPolynomial.support_monomial_subset hν
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact hμ

/-- `F[U]` is closed under finite sums. -/
theorem supportedInVars_sum {F ι : Type} [CommSemiring F] {n : Nat}
    (U : Finset (Fin n)) (s : Finset ι) (f : ι → MvPolynomial (Fin n) F)
    (hf : ∀ i ∈ s, SupportedInVars F U (f i)) :
    SupportedInVars F U (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [supportedInVars_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact supportedInVars_add
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A combinatorial monomial cone `mono + ℕ^{vars}` in `Fin n →₀ Nat`. -/
structure MonoCone (n : Nat) where
  -- Base exponent vector (cone vertex).
  mono : Fin n →₀ Nat
  -- Permitted free coordinate variables for cone extensions.
  vars : Finset (Fin n)

/-- Membership predicate for `MonoCone n`: `μ = c.mono + δ` with `VarsIn c.vars δ`. -/
def MonoCone.Mem {n : Nat} (c : MonoCone n) (μ : Fin n →₀ Nat) : Prop :=
  ∃ δ : Fin n →₀ Nat, VarsIn c.vars δ ∧ μ = c.mono + δ

/-- Coordinatewise characterization of `MonoCone.Mem`: `c.mono ≤ μ` and all coordinates
outside `c.vars` match `c.mono`. -/
theorem monoCone_mem_iff {n : Nat} (c : MonoCone n) (μ : Fin n →₀ Nat) :
    c.Mem μ ↔ c.mono ≤ μ ∧ ∀ j : Fin n, j ∉ c.vars → μ j = c.mono j := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨le_self_add, fun j hj => ?_⟩
    simp [hδ j hj]
  · rintro ⟨hle, hfix⟩
    refine ⟨μ - c.mono, fun j hj => ?_, ?_⟩
    · simp [hfix j hj]
    · exact (add_tsub_cancel_of_le hle).symm

/-- Pairwise disjointness of a finite list of monomial cones. -/
def MonoConeListDisjoint {n : Nat} (cs : List (MonoCone n)) : Prop :=
  ∀ i j : Fin cs.length, i ≠ j → ∀ μ : Fin n →₀ Nat, ¬ ((cs[i]).Mem μ ∧ (cs[j]).Mem μ)

/-- A polynomial cone `F[vars] · pivot` with a nonzero pivot polynomial `pivot`. -/
structure PolyCone (F : Type) [CommSemiring F] (n : Nat) where
  -- Pivot generator of the cone.
  pivot : MvPolynomial (Fin n) F
  -- Free variables allowed in polynomial multipliers.
  vars : Finset (Fin n)
  -- Nonzero invariant ensuring `LM pivot` is faithfully attained.
  pivot_ne : pivot ≠ 0

/-- Leading monomial cone `LM(c.pivot) + ℕ^{c.vars}` under `grLex`. -/
noncomputable def PolyCone.leadMonoCone {F : Type} [Field F] {n : Nat}
    (c : PolyCone F n) : MonoCone n :=
  ⟨LM c.pivot, c.vars⟩

/-- Direct-sum independence condition for a list of polynomial cones `⊕_i F[U_i] · h_i`. -/
def ConeDirectSum {F : Type} [Field F] {n : Nat} (cones : List (PolyCone F n)) : Prop :=
  ∀ coeffs : Fin cones.length → MvPolynomial (Fin n) F,
    (∀ i : Fin cones.length, SupportedInVars F (cones[i]).vars (coeffs i)) →
    (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) = 0 →
    ∀ i : Fin cones.length, coeffs i = 0

-- Internal helper: when leading monomial cones are pairwise disjoint, any nonzero linear
-- combination `∑ i, coeffs i * pivot_i` achieves its strict `grLex` maximum uniquely at a
-- single active cone index `i_max`.
private theorem sum_polyCone_unique_max {F : Type} [Field F] {n : Nat}
    (cones : List (PolyCone F n))
    (hdisj : MonoConeListDisjoint (cones.map PolyCone.leadMonoCone))
    (coeffs : Fin cones.length → MvPolynomial (Fin n) F)
    (hsupp : ∀ i : Fin cones.length, SupportedInVars F (cones[i]).vars (coeffs i))
    {i₀ : Fin cones.length} (hi₀ : coeffs i₀ ≠ 0) :
    ∃ i_max : Fin cones.length, coeffs i_max ≠ 0 ∧
      LM (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) =
        LM (coeffs i_max * (cones[i_max]).pivot) ∧
      (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) ≠ 0 ∧
      ∀ j : Fin cones.length, coeffs j ≠ 0 →
        grLexLe (LM (coeffs j * (cones[j]).pivot)) (LM (coeffs i_max * (cones[i_max]).pivot)) := by
  let S : Finset (Fin cones.length) := Finset.univ.filter fun i => coeffs i ≠ 0
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hS_ne : S.Nonempty := ⟨i₀, hi₀_mem⟩
  let key : Fin cones.length → (grLex n).syn := fun i =>
    (grLex n).toSyn (LM (coeffs i * (cones[i]).pivot))
  obtain ⟨i_max, hi_max_mem, hi_max_top⟩ := S.exists_max_image key hS_ne
  have hi_max_nz : coeffs i_max ≠ 0 := (Finset.mem_filter.mp hi_max_mem).2
  have hlead_mem : ∀ i : Fin cones.length, coeffs i ≠ 0 →
      (cones[i]).leadMonoCone.Mem (LM (coeffs i * (cones[i]).pivot)) := by
    intro i hi
    have hprod_lm : LM (coeffs i * (cones[i]).pivot) =
        LM (coeffs i) + LM (cones[i]).pivot :=
      LM_mul hi (cones[i]).pivot_ne
    refine ⟨LM (coeffs i), hsupp i (LM (coeffs i)) (LM_mem_support hi), ?_⟩
    rw [hprod_lm, PolyCone.leadMonoCone, add_comm]
  have hlt_other : ∀ j : Fin cones.length, j ≠ i_max → coeffs j ≠ 0 →
      grLexLt (LM (coeffs j * (cones[j]).pivot)) (LM (coeffs i_max * (cones[i_max]).pivot)) := by
    intro j hj_ne hj_nz
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_nz⟩
    have hle : key j ≤ key i_max := hi_max_top j hj_mem
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmlm : LM (coeffs j * (cones[j]).pivot) =
        LM (coeffs i_max * (cones[i_max]).pivot) :=
      (grLex n).toSyn.injective heq
    let j' : Fin (cones.map PolyCone.leadMonoCone).length :=
      ⟨j.val, by simp⟩
    let i' : Fin (cones.map PolyCone.leadMonoCone).length :=
      ⟨i_max.val, by simp⟩
    have hne' : j' ≠ i' := fun h => hj_ne (Fin.ext (by simpa [j', i'] using congrArg Fin.val h))
    have h1 := hlead_mem j hj_nz
    have h2 := hlead_mem i_max hi_max_nz
    rw [hmlm] at h1
    apply hdisj j' i' hne' (LM (coeffs i_max * (cones[i_max]).pivot))
    constructor
    · simpa [j'] using h1
    · simpa [i'] using h2
  let M : Fin n →₀ Nat := LM (coeffs i_max * (cones[i_max]).pivot)
  have hcoeff_other : ∀ j : Fin cones.length, j ≠ i_max →
      (coeffs j * (cones[j]).pivot).coeff M = 0 := by
    intro j hj_ne
    by_cases hj_nz : coeffs j = 0
    · simp [hj_nz]
    · have hlt := hlt_other j hj_ne hj_nz
      by_contra hnz
      have hm_supp : M ∈ (coeffs j * (cones[j]).pivot).support :=
        MvPolynomial.mem_support_iff.mpr hnz
      exact not_lt_of_ge (grLexLe_LM_of_mem_support hm_supp) hlt
  have hsum_coeff_eq :
      (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot).coeff M =
        LC (coeffs i_max * (cones[i_max]).pivot) := by
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single i_max]
    · rfl
    · intro j _ hj_ne
      exact hcoeff_other j hj_ne
    · intro habs
      exact absurd (Finset.mem_univ i_max) habs
  have hlc_nz : LC (coeffs i_max * (cones[i_max]).pivot) ≠ 0 :=
    (LC_ne_zero_iff _).mpr (mul_ne_zero hi_max_nz (cones[i_max]).pivot_ne)
  have hsum_nz : (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hsum_coeff_eq
    exact hlc_nz hsum_coeff_eq.symm
  have hsum_le : ∀ j : Fin cones.length, coeffs j ≠ 0 →
      grLexLe (LM (coeffs j * (cones[j]).pivot)) M :=
    fun j hj => hi_max_top j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hsum_lm : LM (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) = M := by
    apply grLexLe_antisymm
    · have hmem_M : LM (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) ∈
          (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot).support :=
        LM_mem_support hsum_nz
      have hc_nz :
          (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot).coeff
            (LM (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot)) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hmem_M
      rw [MvPolynomial.coeff_sum] at hc_nz
      obtain ⟨j, _, hj_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_nz
      have hj_nz : coeffs j ≠ 0 := by
        intro h0
        simp [h0] at hj_coeff
      have hj_supp : LM (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot) ∈
          (coeffs j * (cones[j]).pivot).support :=
        MvPolynomial.mem_support_iff.mpr hj_coeff
      exact grLexLe_trans (grLexLe_LM_of_mem_support hj_supp) (hsum_le j hj_nz)
    · have hM_supp : M ∈ (∑ i : Fin cones.length, coeffs i * (cones[i]).pivot).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hsum_coeff_eq]; exact hlc_nz)
      exact grLexLe_LM_of_mem_support hM_supp
  exact ⟨i_max, hi_max_nz, hsum_lm, hsum_nz, hsum_le⟩

/-- Pairwise disjointness of the leading monomial cones `LM(h_i) + ℕ^{U_i}` implies direct-sum
`F`-linear independence `⊕_i F[U_i] · h_i`. -/
theorem coneDecomp_direct_sum_of_monomialDisjoint {F : Type} [Field F] {n : Nat}
    (cones : List (PolyCone F n))
    (hdisj : MonoConeListDisjoint (cones.map PolyCone.leadMonoCone)) :
    ConeDirectSum cones := by
  intro coeffs hsupp hsum i
  by_contra hi
  obtain ⟨_, _, _, hnz, _⟩ := sum_polyCone_unique_max cones hdisj coeffs hsupp hi
  exact hnz hsum

/-- Direct-sum degree non-cancellation theorem: in a disjoint leading-monomial cone
decomposition, every nonzero term `q_i · h_i` in `f = ∑_i q_i · h_i` satisfies
`polyDeg (q_i · h_i) ≤ polyDeg f` and `polyDeg q_i + polyDeg h_i ≤ polyDeg f`. -/
theorem coneDecomp_mem_deg_bound {F : Type} [Field F] {n : Nat}
    (cones : List (PolyCone F n))
    (hdisj : MonoConeListDisjoint (cones.map PolyCone.leadMonoCone))
    (coeffs : Fin cones.length → MvPolynomial (Fin n) F)
    (hsupp : ∀ i : Fin cones.length, SupportedInVars F (cones[i]).vars (coeffs i))
    {i : Fin cones.length} (hi : coeffs i ≠ 0) :
    let f := ∑ j : Fin cones.length, coeffs j * (cones[j]).pivot
    polyDeg (coeffs i * (cones[i]).pivot) ≤ polyDeg f ∧
      polyDeg (coeffs i) + polyDeg (cones[i]).pivot ≤ polyDeg f := by
  obtain ⟨i_max, _, hsum_lm, _, hle⟩ := sum_polyCone_unique_max cones hdisj coeffs hsupp hi
  have hle_sum : grLexLe (LM (coeffs i * (cones[i]).pivot))
      (LM (∑ j : Fin cones.length, coeffs j * (cones[j]).pivot)) := by
    rw [hsum_lm]
    exact hle i hi
  have hdeg : polyDeg (coeffs i * (cones[i]).pivot) ≤
      polyDeg (∑ j : Fin cones.length, coeffs j * (cones[j]).pivot) :=
    polyDeg_le_of_grLexLe hle_sum
  refine ⟨hdeg, ?_⟩
  rwa [polyDeg_mul_of_ne_zero hi (cones[i]).pivot_ne] at hdeg

/-- Exact direct-sum cone decomposition `S = ⊕_i F[U_i] · h_i` with pairwise disjoint
leading-monomial cones. -/
structure ExactConeDecomp (F : Type) [Field F] {n : Nat}
    (S : Set (MvPolynomial (Fin n) F)) where
  -- Finite list of polynomial cones forming the direct sum.
  cones : List (PolyCone F n)
  -- Pairwise disjointness of leading monomial cones `LM(h_i) + ℕ^{U_i}`.
  disjoint : MonoConeListDisjoint (cones.map PolyCone.leadMonoCone)
  -- Exact membership characterization in `S`.
  mem_iff : ∀ f : MvPolynomial (Fin n) F,
    f ∈ S ↔ ∃ coeffs : Fin cones.length → MvPolynomial (Fin n) F,
      (∀ i : Fin cones.length, SupportedInVars F (cones[i]).vars (coeffs i)) ∧
      f = ∑ i : Fin cones.length, coeffs i * (cones[i]).pivot

/-- Uniqueness of coordinates and sharp degree bound for any member of an `ExactConeDecomp`. -/
theorem exactConeDecomp_unique_and_bounded {F : Type} [Field F] {n : Nat}
    {S : Set (MvPolynomial (Fin n) F)} (dec : ExactConeDecomp F S)
    {f : MvPolynomial (Fin n) F}
    (c₁ c₂ : Fin dec.cones.length → MvPolynomial (Fin n) F)
    (hs₁ : ∀ i, SupportedInVars F (dec.cones[i]).vars (c₁ i))
    (hs₂ : ∀ i, SupportedInVars F (dec.cones[i]).vars (c₂ i))
    (heq₁ : f = ∑ i, c₁ i * (dec.cones[i]).pivot)
    (heq₂ : f = ∑ i, c₂ i * (dec.cones[i]).pivot) :
    (∀ i, c₁ i = c₂ i) ∧
    (∀ i, c₁ i ≠ 0 → polyDeg (c₁ i) + polyDeg (dec.cones[i]).pivot ≤ polyDeg f) := by
  have hdiff_supp : ∀ i, SupportedInVars F (dec.cones[i]).vars (c₁ i - c₂ i) :=
    fun i => supportedInVars_sub (hs₁ i) (hs₂ i)
  have hdiff_sum : (∑ i : Fin dec.cones.length, (c₁ i - c₂ i) * (dec.cones[i]).pivot) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← heq₁, ← heq₂, sub_self]
  have hzero := coneDecomp_direct_sum_of_monomialDisjoint dec.cones dec.disjoint
    (fun i => c₁ i - c₂ i) hdiff_supp hdiff_sum
  refine ⟨fun i => sub_eq_zero.mp (hzero i), fun i hi => ?_⟩
  have hdeg := (coneDecomp_mem_deg_bound dec.cones dec.disjoint c₁ hs₁ hi).2
  simpa only [← heq₁] using hdeg

end PolynomialAndMonomialCones

/-! ## Section 2: Exact Cone Hilbert Function & Combinatorial Counting (`C(d - d₀ + k - 1, k - 1)`) -/

section ConeHilbertFunctions

/-- Exact number of monomials of degree `d` in a cone with base degree `d₀` and `k` free
variables (`C(d - d₀ + k - 1, k - 1)` when `d ≥ d₀` and `k ≥ 1`). -/
def coneDimAtExactDeg (d₀ k d : Nat) : Nat :=
  if d < d₀ then 0
  else if k = 0 then (if d = d₀ then 1 else 0)
  else Nat.choose (d - d₀ + k - 1) (k - 1)

/-- Hockey-stick binomial summation identity `∑_{j=0}^e C(j + m, m) = C(e + m + 1, m + 1)`. -/
theorem hockeyStick_choose (m e : Nat) :
    (∑ j ∈ Finset.range (e + 1), Nat.choose (j + m) m) = Nat.choose (e + m + 1) (m + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih, show e + 1 + m + 1 = (e + m + 1) + 1 by omega,
        Nat.choose_succ_succ (e + m + 1) m, show (e + 1) + m = e + m + 1 by omega]
      ring

/-- Reversed-index hockey-stick sum `∑_{k=0}^e C((e - k) + m, m) = C(e + m + 1, m + 1)`. -/
theorem sum_sub_choose_eq (m e : Nat) :
    (∑ k ∈ Finset.range (e + 1), Nat.choose ((e - k) + m) m) = Nat.choose (e + m + 1) (m + 1) := by
  have hreflect :
      (∑ k ∈ Finset.range (e + 1), Nat.choose ((e - k) + m) m) =
        ∑ j ∈ Finset.range (e + 1), Nat.choose (j + m) m := by
    rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + m) m) (e + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : e + 1 - 1 - k = e - k := by omega
    rw [hsub]
  rw [hreflect, hockeyStick_choose]

/-- Monotonicity of `Finsupp.single` addition under `VarsIn`: adding `single a k` (`a ∉ U`)
uniquely identifies `k` and the residual monomial in `U`. -/
private theorem single_add_varsIn_injective {n : Nat} {U : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ U) {k₁ k₂ : Nat} {μ₁ μ₂ : Fin n →₀ Nat}
    (h1 : VarsIn U μ₁) (h2 : VarsIn U μ₂)
    (heq : μ₁ + Finsupp.single a k₁ = μ₂ + Finsupp.single a k₂) :
    k₁ = k₂ ∧ μ₁ = μ₂ := by
  have ha1 : μ₁ a = 0 := h1 a ha
  have ha2 : μ₂ a = 0 := h2 a ha
  have hka : k₁ = k₂ := by
    have hv := congrArg (fun f : Fin n →₀ Nat => f a) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, ha1, ha2, zero_add] at hv
    exact hv
  subst hka
  exact ⟨rfl, add_right_cancel heq⟩

/-- Exact stars-and-bars counting theorem for `F[U]` at homogeneous degree `e`: the number of
monomials `μ` supported in `U` of degree `e` equals `coneDimAtExactDeg 0 U.card e`. -/
theorem card_varsIn_exactDeg_eq_choose {n : Nat} (U : Finset (Fin n)) (e : Nat) :
    ((monosLe n e).filter (fun μ => VarsIn U μ ∧ monoDeg μ = e)).card =
      coneDimAtExactDeg 0 U.card e := by
  induction U using Finset.induction_on generalizing e with
  | empty =>
      have hset : (monosLe n e).filter (fun μ => VarsIn ∅ μ ∧ monoDeg μ = e) =
          if e = 0 then {(0 : Fin n →₀ Nat)} else ∅ := by
        split_ifs with he0
        · subst he0
          ext μ
          simp only [Finset.mem_filter, mem_monosLe_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hvars, _⟩
            ext j
            exact hvars j (Finset.notMem_empty j)
          · rintro rfl
            exact ⟨by simp, varsIn_zero ∅, monoDeg_zero⟩
        · ext μ
          simp only [Finset.mem_filter, mem_monosLe_iff, Finset.notMem_empty, iff_false, not_and]
          intro _ hvars hdeg
          have h0 : μ = 0 := by ext j; exact hvars j (Finset.notMem_empty j)
          subst h0
          rw [monoDeg_zero] at hdeg
          exact he0 hdeg.symm
      rw [hset]
      split_ifs with he0
      · subst he0; simp [coneDimAtExactDeg]
      · simp [coneDimAtExactDeg, he0]
  | @insert a U ha ih =>
      let part : Nat → Finset (Fin n →₀ Nat) := fun k =>
        ((monosLe n (e - k)).filter (fun μ' => VarsIn U μ' ∧ monoDeg μ' = e - k)).image
          (fun μ' => μ' + Finsupp.single a k)
      have hpart_eq :
          (monosLe n e).filter (fun μ => VarsIn (insert a U) μ ∧ monoDeg μ = e) =
            (Finset.range (e + 1)).biUnion part := by
        ext μ
        simp only [Finset.mem_filter, mem_monosLe_iff, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image, part]
        constructor
        · rintro ⟨_, hvars, hdeg⟩
          have hk_le : μ a ≤ e := by
            rw [← hdeg, monoDeg_eq_sum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          refine ⟨μ a, Nat.lt_succ_of_le hk_le, μ - Finsupp.single a (μ a), ?_, ?_⟩
          · have hvars' : VarsIn U (μ - Finsupp.single a (μ a)) := by
              intro j hj
              by_cases hja : j = a
              · subst hja; simp
              · have hzero_s : (Finsupp.single a (μ a)) j = 0 := by simp [Ne.symm hja]
                rw [Finsupp.tsub_apply, hzero_s, Nat.sub_zero]
                exact hvars j (by simp [Finset.mem_insert, hja, hj])
            have hdecomp : μ = (μ - Finsupp.single a (μ a)) + Finsupp.single a (μ a) := by
              ext j
              by_cases hja : j = a
              · subst hja; simp
              · simp [Ne.symm hja]
            have hdeg' : monoDeg (μ - Finsupp.single a (μ a)) = e - μ a := by
              have hsum := congrArg monoDeg hdecomp
              rw [monoDeg_add, monoDeg_single, hdeg] at hsum
              omega
            exact ⟨le_of_eq hdeg', hvars', hdeg'⟩
          · ext j
            by_cases hja : j = a
            · subst hja; simp
            · simp [Ne.symm hja]
        · rintro ⟨k, hk_lt, μ', ⟨_, hvars', hdeg'⟩, rfl⟩
          have hk_le : k ≤ e := Nat.lt_succ_iff.mp hk_lt
          have hdeg_sum : monoDeg (μ' + Finsupp.single a k) = e := by
            rw [monoDeg_add, hdeg', monoDeg_single]
            omega
          refine ⟨le_of_eq hdeg_sum, fun j hj => ?_, hdeg_sum⟩
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a U)
          have hjU : j ∉ U := fun h => hj (Finset.mem_insert_of_mem h)
          simp [Ne.symm hja, hvars' j hjU]
      rw [hpart_eq, Finset.card_biUnion]
      · have hterm : ∀ k ∈ Finset.range (e + 1),
            (part k).card = coneDimAtExactDeg 0 U.card (e - k) := by
          intro k _
          rw [Finset.card_image_of_injective _ (fun x y hxy => add_right_cancel hxy), ih (e - k)]
        rw [Finset.sum_congr rfl hterm, Finset.card_insert_of_notMem ha]
        by_cases hU0 : U.card = 0
        · rw [hU0]
          have hsum_0 : (∑ k ∈ Finset.range (e + 1), coneDimAtExactDeg 0 0 (e - k)) = 1 := by
            rw [Finset.sum_eq_single e]
            · simp [coneDimAtExactDeg]
            · intro k hk hke
              have hk_le : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hne0 : e - k ≠ 0 := by omega
              simp [coneDimAtExactDeg, hne0]
            · intro h
              exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) h
          rw [hsum_0]
          simp [coneDimAtExactDeg]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hU0
          rw [hm]
          have hterm' : ∀ k ∈ Finset.range (e + 1),
              coneDimAtExactDeg 0 (m + 1) (e - k) = Nat.choose ((e - k) + m) m := by
            intro k _
            simp [coneDimAtExactDeg]
          rw [Finset.sum_congr rfl hterm', sum_sub_choose_eq]
          simp [coneDimAtExactDeg, Nat.add_assoc]
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun μ hm1 hm2 => by
          rcases Finset.mem_image.mp hm1 with ⟨μ₁, h1, rfl⟩
          rcases Finset.mem_image.mp hm2 with ⟨μ₂, h2, heq⟩
          have h1v := (Finset.mem_filter.mp h1).2.1
          have h2v := (Finset.mem_filter.mp h2).2.1
          exact hne (single_add_varsIn_injective ha h2v h1v heq).1.symm

/-- Exact count of monomials of degree `d` inside any monomial cone `c : MonoCone n`:
equals `coneDimAtExactDeg (monoDeg c.mono) c.vars.card d`. -/
theorem card_monoCone_exactDeg_eq {n : Nat} (c : MonoCone n) (d : Nat) :
    ((monosLe n d).filter (fun μ => c.Mem μ ∧ monoDeg μ = d)).card =
      coneDimAtExactDeg (monoDeg c.mono) c.vars.card d := by
  by_cases hd : d < monoDeg c.mono
  · have h0 : coneDimAtExactDeg (monoDeg c.mono) c.vars.card d = 0 := by
      simp [coneDimAtExactDeg, hd]
    rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro μ _ ⟨⟨δ, _, rfl⟩, rfl⟩
    rw [monoDeg_add] at hd
    omega
  · have hge : monoDeg c.mono ≤ d := Nat.le_of_not_lt hd
    let e := d - monoDeg c.mono
    have himg : (monosLe n d).filter (fun μ => c.Mem μ ∧ monoDeg μ = d) =
        ((monosLe n e).filter (fun δ => VarsIn c.vars δ ∧ monoDeg δ = e)).image
          (fun δ => c.mono + δ) := by
      ext μ
      simp only [Finset.mem_filter, mem_monosLe_iff, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨δ, hδ, rfl⟩, hdeg⟩
        rw [monoDeg_add] at hdeg
        have hde : monoDeg δ = e := by omega
        exact ⟨δ, ⟨le_of_eq hde, hδ, hde⟩, rfl⟩
      · rintro ⟨δ, ⟨_, hδ, hde⟩, rfl⟩
        have hdeg : monoDeg (c.mono + δ) = d := by
          rw [monoDeg_add, hde]; omega
        exact ⟨le_of_eq hdeg, ⟨δ, hδ, rfl⟩, hdeg⟩
    rw [himg, Finset.card_image_of_injective _ (fun x y hxy => add_left_cancel hxy),
      card_varsIn_exactDeg_eq_choose]
    by_cases hv : c.vars.card = 0
    · by_cases heq : d = monoDeg c.mono
      · subst heq; simp [coneDimAtExactDeg, hv, e]
      · have he0 : e ≠ 0 := by dsimp [e]; omega
        simp [coneDimAtExactDeg, hv, heq, he0, hd]
    · simp [coneDimAtExactDeg, hd, hv, e]

/-- Combined Hilbert function at degree `d` of a list of monomial cones: sum of
`coneDimAtExactDeg (monoDeg c.mono) c.vars.card d`. -/
noncomputable def coneHilbertFn {n : Nat} (cs : List (MonoCone n)) (d : Nat) : Nat :=
  (cs.map fun c => coneDimAtExactDeg (monoDeg c.mono) c.vars.card d).sum

/-- For any pairwise disjoint list of monomial cones `cs`, the cardinality of degree-`d`
monomials covered by the union of `cs` equals `coneHilbertFn cs d`. -/
theorem card_union_monoCones_exactDeg_eq_coneHilbertFn {n : Nat}
    (cs : List (MonoCone n)) (hdisj : MonoConeListDisjoint cs) (d : Nat) :
    ((monosLe n d).filter (fun μ => (∃ c ∈ cs, c.Mem μ) ∧ monoDeg μ = d)).card =
      coneHilbertFn cs d := by
  let cell : Fin cs.length → Finset (Fin n →₀ Nat) := fun i =>
    (monosLe n d).filter (fun μ => (cs[i]).Mem μ ∧ monoDeg μ = d)
  have hset : (monosLe n d).filter (fun μ => (∃ c ∈ cs, c.Mem μ) ∧ monoDeg μ = d) =
      (Finset.univ : Finset (Fin cs.length)).biUnion cell := by
    ext μ
    simp only [Finset.mem_filter, mem_monosLe_iff, Finset.mem_biUnion, Finset.mem_univ,
      true_and, cell]
    constructor
    · rintro ⟨hle, ⟨c, hc_mem, hcm⟩, hdeg⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
      exact ⟨⟨i, hi⟩, hle, hcm, hdeg⟩
    · rintro ⟨i, hle, hcm, hdeg⟩
      exact ⟨hle, ⟨cs[i], List.getElem_mem i.isLt, hcm⟩, hdeg⟩
  rw [hset, Finset.card_biUnion]
  · have hterm : ∀ i : Fin cs.length,
        (cell i).card = coneDimAtExactDeg (monoDeg (cs[i]).mono) (cs[i]).vars.card d :=
      fun i => card_monoCone_exactDeg_eq (cs[i]) d
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    dsimp only [coneHilbertFn]
    clear hset hterm cell
    induction cs with
    | nil => simp
    | cons a as ih =>
        let cs' := a :: as
        change (∑ i : Fin (as.length + 1),
            coneDimAtExactDeg (monoDeg (cs'[i]).mono) (cs'[i]).vars.card d) =
          (List.map (fun c => coneDimAtExactDeg (monoDeg c.mono) c.vars.card d) cs').sum
        rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
        exact congrArg (_ + ·) (ih fun i j hne μ => hdisj i.succ j.succ (Fin.succ_injective _ |>.ne hne) μ)
  · intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun μ h1 h2 => by
      simp only [Finset.mem_filter, cell] at h1 h2
      exact hdisj i j hne μ ⟨h1.2.1, h2.2.1⟩

/-- Maximum base degree among a list of monomial cones (`0` if empty). -/
noncomputable def maxConeBaseDeg {n : Nat} (cs : List (MonoCone n)) : Nat :=
  (cs.map fun c => monoDeg c.mono).foldl max 0

private theorem foldl_max_ge_elem (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | has
      · have : ∀ (xs : List Nat) (z : Nat), z ≤ xs.foldl max z := by
          intro xs
          induction xs with
          | nil => intro z; exact le_rfl
          | cons b bs ihb => intro z; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihb _)
        exact le_trans (le_max_right init x) (this as (max init x))
      · exact ih (max init a) has

/-- Once `d ≥ maxConeBaseDeg cs`, every non-zero-dimensional cone evaluates to its exact
binomial polynomial formula `C(d - d_i + k_i - 1, k_i - 1)` (Hilbert regularity). -/
theorem coneHilbertFn_eventually_polynomial {n : Nat} (cs : List (MonoCone n)) (d : Nat)
    (hd : maxConeBaseDeg cs ≤ d) :
    coneHilbertFn cs d = (cs.map fun c =>
      if c.vars.card = 0 then (if d = monoDeg c.mono then 1 else 0)
      else Nat.choose (d - monoDeg c.mono + c.vars.card - 1) (c.vars.card - 1)).sum := by
  dsimp only [coneHilbertFn]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have hc_le : monoDeg c.mono ≤ maxConeBaseDeg cs :=
    foldl_max_ge_elem _ 0 (monoDeg c.mono) (List.mem_map_of_mem hc)
  have hnot_lt : ¬ d < monoDeg c.mono := by omega
  simp [coneDimAtExactDeg, hnot_lt]

end ConeHilbertFunctions

/-! ## Section 3: Constructive Monomial Cone Partitions & Homogenization Bridge -/

section MonomialConePartitionAndHomogenization

/-- Recursive Stanley/Dubé monomial cone partition of monomials agreeing with `base` outside
`active` and avoiding all multiples of `gens`. Structural recursion on `active`. -/
noncomputable def monoConePartitionAux {n : Nat} :
    List (Fin n) → (Fin n →₀ Nat) → List (Fin n →₀ Nat) → List (MonoCone n)
  | [], base, gens => if gens.isEmpty then [⟨base, ∅⟩] else []
  | v :: vs, base, gens =>
      let M := (gens.map fun g => g v).foldl max 0
      let finiteSlices := (List.range M).flatMap fun t =>
        let gens_t := (gens.filter fun g => decide (g v ≤ t)).map (Finsupp.erase v)
        monoConePartitionAux vs (base + Finsupp.single v t) gens_t
      let tailCones :=
        (monoConePartitionAux vs (base + Finsupp.single v M) (gens.map (Finsupp.erase v))).map
          fun c => ⟨c.mono, insert v c.vars⟩
      finiteSlices ++ tailCones

/-- Top-level constructive monomial cone partition of the monomial complement of `gens`. -/
noncomputable def monoIdealComplementDecomp (n : Nat) (gens : List (Fin n →₀ Nat)) : List (MonoCone n) :=
  monoConePartitionAux (List.finRange n) 0 gens

private theorem foldl_max_nat_le (l : List Nat) (init B : Nat)
    (hi : init ≤ B) (hl : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih (max init a) (max_le hi (hl a List.mem_cons_self))
        fun x hx => hl x (List.mem_cons_of_mem a hx)

/-- Coordinatewise disjointness predicate for two monomial cones. -/
def MonoConeDisjoint {n : Nat} (c₁ c₂ : MonoCone n) : Prop :=
  ∀ μ : Fin n →₀ Nat, ¬ (c₁.Mem μ ∧ c₂.Mem μ)

/-- `List.Pairwise MonoConeDisjoint cs` implies indexed `MonoConeListDisjoint cs`. -/
theorem monoConeListDisjoint_of_pairwise {n : Nat} {cs : List (MonoCone n)}
    (hp : cs.Pairwise MonoConeDisjoint) : MonoConeListDisjoint cs := by
  intro i j hne μ ⟨hi, hj⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hp i.val j.val i.isLt j.isLt hlt μ ⟨hi, hj⟩
  · exact List.pairwise_iff_getElem.mp hp j.val i.val j.isLt i.isLt hgt μ ⟨hj, hi⟩

-- Internal helper: `MonoConePartitionAux` correctness using `List.Pairwise MonoConeDisjoint`.
private theorem monoConePartitionAux_spec {n : Nat} (active : List (Fin n)) (hnodup : active.Nodup)
    (base : Fin n →₀ Nat) (hbase : ∀ w ∈ active, base w = 0)
    (gens : List (Fin n →₀ Nat)) (hgens : ∀ g ∈ gens, VarsIn active.toFinset g) :
    let cs := monoConePartitionAux active base gens
    cs.Pairwise MonoConeDisjoint ∧
    (∀ c ∈ cs, c.vars ⊆ active.toFinset ∧
      (∀ w ∉ active.toFinset, c.mono w = base w) ∧
      (∀ w ∈ active, c.mono w ≤ (gens.map fun g => g w).foldl max 0)) ∧
    (∀ μ : Fin n →₀ Nat, (∀ w ∉ active.toFinset, μ w = base w) →
      ((∃ c ∈ cs, c.Mem μ) ↔ ∀ g ∈ gens, ¬ (g ≤ μ))) := by
  induction active generalizing base gens with
  | nil =>
      dsimp only [monoConePartitionAux]
      by_cases hemp : gens.isEmpty
      · simp only [hemp, ↓reduceIte]
        have hgens_nil : gens = [] := List.isEmpty_iff.mp hemp
        subst hgens_nil
        refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
        · intro c hc
          rw [List.mem_singleton] at hc
          subst hc
          exact ⟨Finset.Subset.refl _, fun _ _ => rfl, fun _ h => nomatch h⟩
        · intro μ hμ
          simp only [List.mem_singleton, exists_eq_left]
          constructor
          · intro _ g hg; cases hg
          · intro _
            rw [monoCone_mem_iff]
            refine ⟨fun w => ?_, fun j _ => ?_⟩
            · exact le_of_eq (hμ w (by simp)).symm
            · exact hμ j (by simp)
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hne_nil : gens ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
        obtain ⟨g₀, hg₀_rest, rfl⟩ := List.exists_cons_of_ne_nil hne_nil
        have hg₀_zero : g₀ = 0 := by
          ext w
          exact hgens g₀ List.mem_cons_self w (by simp)
        constructor
        · exact List.Pairwise.nil
        · constructor
          · exact fun _ h => nomatch h
          · intro μ _
            simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_forall, not_not]
            exact ⟨g₀, List.mem_cons_self, by rw [hg₀_zero]; exact bot_le⟩
  | @cons v vs ih =>
      dsimp only [monoConePartitionAux]
      have hnodup_vs : vs.Nodup := (List.nodup_cons.mp hnodup).2
      have hv_not_vs : v ∉ vs := (List.nodup_cons.mp hnodup).1
      let M := (gens.map fun g => g v).foldl max 0
      let gens_hi := gens.map (Finsupp.erase v)
      let base_hi := base + Finsupp.single v M
      have hbase_hi : ∀ w ∈ vs, base_hi w = 0 := by
        intro w hw
        have hne : w ≠ v := fun h => hv_not_vs (h ▸ hw)
        simp [base_hi, hbase w (List.mem_cons_of_mem v hw), Ne.symm hne]
      have hgens_erase : ∀ (l : List (Fin n →₀ Nat)), (∀ g ∈ l, g ∈ gens) →
          ∀ g' ∈ l.map (Finsupp.erase v), VarsIn vs.toFinset g' := by
        intro l hl g' hg' w hw
        rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
        by_cases hwv : w = v
        · subst hwv; simp [Finsupp.erase_same]
        · rw [Finsupp.erase_ne hwv]
          rw [List.mem_toFinset] at hw
          exact hgens g (hl g hg) w (by simp [hwv, hw])
      have hgens_hi : ∀ g' ∈ gens_hi, VarsIn vs.toFinset g' :=
        hgens_erase gens fun _ h => h
      have ih_hi := ih hnodup_vs base_hi hbase_hi gens_hi hgens_hi
      have hslice_spec : ∀ t ∈ List.range M,
          let gens_t := (gens.filter fun g => decide (g v ≤ t)).map (Finsupp.erase v)
          let base_t := base + Finsupp.single v t
          let cs_t := monoConePartitionAux vs base_t gens_t
          cs_t.Pairwise MonoConeDisjoint ∧
          (∀ c ∈ cs_t, c.vars ⊆ vs.toFinset ∧
            (∀ w ∉ vs.toFinset, c.mono w = base_t w) ∧
            (∀ w ∈ vs, c.mono w ≤ (gens.map fun g => g w).foldl max 0)) ∧
          (∀ μ : Fin n →₀ Nat, (∀ w ∉ vs.toFinset, μ w = base_t w) →
            ((∃ c ∈ cs_t, c.Mem μ) ↔ ∀ g ∈ gens_t, ¬ (g ≤ μ))) := by
        intro t _
        let gens_t := (gens.filter fun g => decide (g v ≤ t)).map (Finsupp.erase v)
        let base_t := base + Finsupp.single v t
        have hbase_t : ∀ w ∈ vs, base_t w = 0 := by
          intro w hw
          have hne : w ≠ v := fun h => hv_not_vs (h ▸ hw)
          simp [base_t, hbase w (List.mem_cons_of_mem v hw), Ne.symm hne]
        have hgens_t : ∀ g' ∈ gens_t, VarsIn vs.toFinset g' :=
          hgens_erase _ fun g hg => (List.mem_filter.mp hg).1
        obtain ⟨hp_t, hcone_t, hmem_t⟩ := ih hnodup_vs base_t hbase_t gens_t hgens_t
        refine ⟨hp_t, fun c hc => ?_, hmem_t⟩
        obtain ⟨hc1, hc2, hc3⟩ := hcone_t c hc
        refine ⟨hc1, hc2, fun w hw => ?_⟩
        refine le_trans (hc3 w hw) ?_
        apply foldl_max_nat_le _ 0 _ (Nat.zero_le _)
        intro x hx
        rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
        rcases List.mem_map.mp hg' with ⟨g, hg_f, rfl⟩
        have hg := (List.mem_filter.mp hg_f).1
        have hwv : w ≠ v := fun h => hv_not_vs (h ▸ hw)
        rw [Finsupp.erase_ne hwv]
        exact foldl_max_ge_elem _ 0 (g w) (List.mem_map_of_mem hg)
      let finiteSlices := (List.range M).flatMap fun t =>
        let gens_t := (gens.filter fun g => decide (g v ≤ t)).map (Finsupp.erase v)
        monoConePartitionAux vs (base + Finsupp.single v t) gens_t
      let tailCones : List (MonoCone n) :=
        (monoConePartitionAux vs base_hi gens_hi).map fun c => ⟨c.mono, insert v c.vars⟩
      have hdisj_slices : finiteSlices.Pairwise MonoConeDisjoint := by
        rw [List.pairwise_flatMap]
        refine ⟨fun t ht => (hslice_spec t ht).1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt c₁ hc₁ c₂ hc₂ μ ⟨hm₁, hm₂⟩
        let rng := List.range M
        have hne_val : rng[i] ≠ rng[j] := by
          dsimp only [rng]
          simp at hi hj ⊢
          omega
        obtain ⟨_, hcone₁, _⟩ := hslice_spec rng[i] (List.getElem_mem hi)
        obtain ⟨_, hcone₂, _⟩ := hslice_spec rng[j] (List.getElem_mem hj)
        have h1 := (hcone₁ c₁ hc₁)
        have h2 := (hcone₂ c₂ hc₂)
        have hv1 : v ∉ c₁.vars := fun hv => hv_not_vs (List.mem_toFinset.mp (h1.1 hv))
        have hv2 : v ∉ c₂.vars := fun hv => hv_not_vs (List.mem_toFinset.mp (h2.1 hv))
        have hμ1 := ((monoCone_mem_iff c₁ μ).mp hm₁).2 v hv1
        have hμ2 := ((monoCone_mem_iff c₂ μ).mp hm₂).2 v hv2
        have hbv1 := h1.2.1 v (by simpa using hv_not_vs)
        have hbv2 := h2.2.1 v (by simpa using hv_not_vs)
        have hbv : base v = 0 := hbase v List.mem_cons_self
        rw [hbv1, Finsupp.add_apply, hbv, zero_add, Finsupp.single_eq_same] at hμ1
        rw [hbv2, Finsupp.add_apply, hbv, zero_add, Finsupp.single_eq_same] at hμ2
        exact hne_val (hμ1.symm.trans hμ2)
      have hdisj_tail : tailCones.Pairwise MonoConeDisjoint := by
        let cs_hi := monoConePartitionAux vs base_hi gens_hi
        change (cs_hi.map fun c => (⟨c.mono, insert v c.vars⟩ : MonoCone n)).Pairwise MonoConeDisjoint
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt μ ⟨hm₁, hm₂⟩
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at hm₁ hm₂
        let c₁ := cs_hi[i]
        let c₂ := cs_hi[j]
        have hc₁_mem : c₁ ∈ cs_hi := List.getElem_mem hi
        have hc₂_mem : c₂ ∈ cs_hi := List.getElem_mem hj
        have hdisj := List.pairwise_iff_getElem.mp ih_hi.1 i j hi hj hlt
        have hc1_spec := ih_hi.2.1 c₁ hc₁_mem
        have hbv : base v = 0 := hbase v List.mem_cons_self
        have hc1_v : c₁.mono v = M := by
          have hv := hc1_spec.2.1 v (by simpa using hv_not_vs)
          simpa [base_hi, hbv] using hv
        have hm1_iff := (monoCone_mem_iff ⟨c₁.mono, insert v c₁.vars⟩ μ).mp hm₁
        have hM_le : M ≤ μ v := by rw [← hc1_v]; exact hm1_iff.1 v
        let μ' := μ - Finsupp.single v (μ v - M)
        have hμ'_v : μ' v = M := by
          simp only [μ', Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        have hμ'_ne : ∀ w, w ≠ v → μ' w = μ w := by
          intro w hw
          simp [μ', Ne.symm hw]
        have hm_lift : ∀ c ∈ cs_hi, (⟨c.mono, insert v c.vars⟩ : MonoCone n).Mem μ → c.Mem μ' := by
          intro c hc hm
          have hcs := ih_hi.2.1 c hc
          have hcv : c.mono v = M := by
            have hv := hcs.2.1 v (by simpa using hv_not_vs)
            simpa [base_hi, hbv] using hv
          have hmm := (monoCone_mem_iff ⟨c.mono, insert v c.vars⟩ μ).mp hm
          rw [monoCone_mem_iff]
          refine ⟨fun w => ?_, fun k hk => ?_⟩
          · by_cases hw : w = v
            · rw [hw, hcv, hμ'_v]
            · rw [hμ'_ne w hw]; exact hmm.1 w
          · by_cases hkv : k = v
            · rw [hkv, hcv, hμ'_v]
            · rw [hμ'_ne k hkv]
              exact hmm.2 k (by simp [Finset.mem_insert, hkv, hk])
        exact hdisj μ' ⟨hm_lift c₁ hc₁_mem hm₁, hm_lift c₂ hc₂_mem hm₂⟩
      have hdisj_all : (finiteSlices ++ tailCones).Pairwise MonoConeDisjoint := by
        rw [List.pairwise_append]
        refine ⟨hdisj_slices, hdisj_tail, ?_⟩
        intro c₁ hc₁ c₂ hc₂ μ ⟨hm₁, hm₂⟩
        rcases List.mem_flatMap.mp hc₁ with ⟨t, ht_mem, hc₁_t⟩
        rcases List.mem_map.mp hc₂ with ⟨c₂₀, hc₂₀_mem, rfl⟩
        have ht_lt : t < M := List.mem_range.mp ht_mem
        obtain ⟨_, hcone_t, _⟩ := hslice_spec t ht_mem
        have h1 := hcone_t c₁ hc₁_t
        have h2 := ih_hi.2.1 c₂₀ hc₂₀_mem
        have hbv : base v = 0 := hbase v List.mem_cons_self
        have hv_notin : v ∉ c₁.vars := fun hv => hv_not_vs (List.mem_toFinset.mp (h1.1 hv))
        have hμ1 : μ v = t := by
          have hfix := ((monoCone_mem_iff c₁ μ).mp hm₁).2 v hv_notin
          have hbv1 := h1.2.1 v (by simpa using hv_not_vs)
          simpa [hbv1, hbv] using hfix
        have hM_le : M ≤ μ v := by
          have hbv2 := h2.2.1 v (by simpa using hv_not_vs)
          have hle := ((monoCone_mem_iff ⟨c₂₀.mono, insert v c₂₀.vars⟩ μ).mp hm₂).1 v
          simpa [base_hi, hbv2, hbv] using hle
        omega
      refine ⟨hdisj_all, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc_sl | hc_tl
        · rcases List.mem_flatMap.mp hc_sl with ⟨t, ht_mem, hc_t⟩
          obtain ⟨_, hcone_t, _⟩ := hslice_spec t ht_mem
          obtain ⟨hvars, hout, hbound⟩ := hcone_t c hc_t
          have hbv : base v = 0 := hbase v List.mem_cons_self
          have hc_v : c.mono v = t := by
            have := hout v (by simpa using hv_not_vs)
            simpa [hbv] using this
          refine ⟨Finset.Subset.trans hvars fun w hw => ?_, ?_, ?_⟩
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hw))
          · intro w hw
            have hwv : w ≠ v := fun h => hw (h ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hwvs : w ∉ vs.toFinset := fun h =>
              hw (List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp h)))
            simpa [Finsupp.single_apply, Ne.symm hwv] using hout w hwvs
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw_vs
            · rw [hc_v]; exact le_of_lt (List.mem_range.mp ht_mem)
            · exact hbound w hw_vs
        · rcases List.mem_map.mp hc_tl with ⟨c₀, hc₀, rfl⟩
          obtain ⟨hvars, hout, hbound⟩ := ih_hi.2.1 c₀ hc₀
          have hbv : base v = 0 := hbase v List.mem_cons_self
          have hc_v : c₀.mono v = M := by
            have := hout v (by simpa using hv_not_vs)
            simpa [base_hi, hbv] using this
          refine ⟨?_, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact List.mem_toFinset.mpr List.mem_cons_self
            · exact List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp (hvars hw')))
          · intro w hw
            have hwv : w ≠ v := fun h => hw (h ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hwvs : w ∉ vs.toFinset := fun h =>
              hw (List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp h)))
            simpa [base_hi, Finsupp.single_apply, Ne.symm hwv] using hout w hwvs
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw_vs
            · rw [hc_v]
            · refine le_trans (hbound w hw_vs) ?_
              apply foldl_max_nat_le _ 0 _ (Nat.zero_le _)
              intro x hx
              rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
              rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
              have hwv : w ≠ v := fun h => hv_not_vs (h ▸ hw_vs)
              rw [Finsupp.erase_ne hwv]
              exact foldl_max_ge_elem _ 0 (g w) (List.mem_map_of_mem hg)
      · intro μ hμ
        have hbv : base v = 0 := hbase v List.mem_cons_self
        by_cases hlt : μ v < M
        · let t := μ v
          have ht_mem : t ∈ List.range M := List.mem_range.mpr hlt
          let gens_t := (gens.filter fun g => decide (g v ≤ t)).map (Finsupp.erase v)
          let base_t := base + Finsupp.single v t
          have hμ_t : ∀ w ∉ vs.toFinset, μ w = base_t w := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv; simp [base_t, hbv, t]
            · have hw_all : w ∉ (v :: vs).toFinset := by
                simp only [List.mem_toFinset, List.mem_cons, not_or]
                exact ⟨hwv, by simpa using hw⟩
              simp [base_t, Ne.symm hwv, hμ w hw_all]
          have hmem_t := (hslice_spec t ht_mem).2.2 μ hμ_t
          have hno_other : (∃ c ∈ finiteSlices ++ tailCones, c.Mem μ) ↔
              ∃ c ∈ monoConePartitionAux vs base_t gens_t, c.Mem μ := by
            constructor
            · rintro ⟨c, hc, hcm⟩
              rcases List.mem_append.mp hc with hc_sl | hc_tl
              · rcases List.mem_flatMap.mp hc_sl with ⟨t', ht'_mem, hc_t'⟩
                obtain ⟨_, hcone_t', _⟩ := hslice_spec t' ht'_mem
                have h1 := hcone_t' c hc_t'
                have hv_notin : v ∉ c.vars := fun hv => hv_not_vs (List.mem_toFinset.mp (h1.1 hv))
                have hfix := ((monoCone_mem_iff c μ).mp hcm).2 v hv_notin
                have hbv' := h1.2.1 v (by simpa using hv_not_vs)
                have ht_eq : t = t' := by
                  dsimp only [t]
                  simpa [hbv', hbv] using hfix
                subst ht_eq
                exact ⟨c, hc_t', hcm⟩
              · exfalso
                rcases List.mem_map.mp hc_tl with ⟨c₀, hc₀, rfl⟩
                have h2 := ih_hi.2.1 c₀ hc₀
                have hbv2 := h2.2.1 v (by simpa using hv_not_vs)
                have hM_le : M ≤ μ v := by
                  have hle := ((monoCone_mem_iff ⟨c₀.mono, insert v c₀.vars⟩ μ).mp hcm).1 v
                  simpa [base_hi, hbv2, hbv] using hle
                omega
            · rintro ⟨c, hc_t, hcm⟩
              exact ⟨c, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht_mem, hc_t⟩), hcm⟩
          rw [hno_other, hmem_t]
          constructor
          · intro hall g hg hgle
            have hgv : g v ≤ t := hgle v
            have hg'_mem : Finsupp.erase v g ∈ gens_t :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true hgv⟩)
            apply hall _ hg'_mem
            intro w
            by_cases hwv : w = v
            · subst hwv; simp
            · rw [Finsupp.erase_ne hwv]; exact hgle w
          · intro hall g' hg' hg'le
            rcases List.mem_map.mp hg' with ⟨g, hg_f, rfl⟩
            have hgf := List.mem_filter.mp hg_f
            apply hall g hgf.1
            intro w
            by_cases hwv : w = v
            · subst hwv; exact of_decide_eq_true hgf.2
            · have hw := hg'le w
              rwa [Finsupp.erase_ne hwv] at hw
        · have hM_le : M ≤ μ v := Nat.le_of_not_lt hlt
          let μ' := μ - Finsupp.single v (μ v - M)
          have hμ'_v : μ' v = M := by
            simp only [μ', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          have hμ'_ne : ∀ w, w ≠ v → μ' w = μ w := fun w hw => by
            simp [μ', Ne.symm hw]
          have hμ_hi : ∀ w ∉ vs.toFinset, μ' w = base_hi w := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv; simp [base_hi, hbv, hμ'_v]
            · have hw_all : w ∉ (v :: vs).toFinset := by
                simp only [List.mem_toFinset, List.mem_cons, not_or]
                exact ⟨hwv, by simpa using hw⟩
              rw [hμ'_ne w hwv]
              simp [base_hi, Ne.symm hwv, hμ w hw_all]
          have hmem_hi := ih_hi.2.2 μ' hμ_hi
          have hno_slice : (∃ c ∈ finiteSlices ++ tailCones, c.Mem μ) ↔
              ∃ c ∈ monoConePartitionAux vs base_hi gens_hi, c.Mem μ' := by
            constructor
            · rintro ⟨c, hc, hcm⟩
              rcases List.mem_append.mp hc with hc_sl | hc_tl
              · exfalso
                rcases List.mem_flatMap.mp hc_sl with ⟨t, ht_mem, hc_t⟩
                have ht_lt : t < M := List.mem_range.mp ht_mem
                obtain ⟨_, hcone_t, _⟩ := hslice_spec t ht_mem
                have h1 := hcone_t c hc_t
                have hv_notin : v ∉ c.vars := fun hv => hv_not_vs (List.mem_toFinset.mp (h1.1 hv))
                have hfix := ((monoCone_mem_iff c μ).mp hcm).2 v hv_notin
                have hbv1 := h1.2.1 v (by simpa using hv_not_vs)
                have hμv : μ v = t := by simpa [hbv1, hbv] using hfix
                omega
              · rcases List.mem_map.mp hc_tl with ⟨c₀, hc₀, rfl⟩
                have hcs := ih_hi.2.1 c₀ hc₀
                have hcv : c₀.mono v = M := by
                  have hv := hcs.2.1 v (by simpa using hv_not_vs)
                  simpa [base_hi, hbv] using hv
                have hmm := (monoCone_mem_iff ⟨c₀.mono, insert v c₀.vars⟩ μ).mp hcm
                refine ⟨c₀, hc₀, (monoCone_mem_iff c₀ μ').mpr ⟨fun w => ?_, fun j hj => ?_⟩⟩
                · by_cases hw : w = v
                  · subst hw; rw [hcv, hμ'_v]
                  · rw [hμ'_ne w hw]; exact hmm.1 w
                · by_cases hjv : j = v
                  · subst hjv; rw [hcv, hμ'_v]
                  · rw [hμ'_ne j hjv]; exact hmm.2 j (by simp [Finset.mem_insert, hjv, hj])
            · rintro ⟨c₀, hc₀, hcm₀⟩
              have hcs := ih_hi.2.1 c₀ hc₀
              have hcv : c₀.mono v = M := by
                have hv := hcs.2.1 v (by simpa using hv_not_vs)
                simpa [base_hi, hbv] using hv
              have hmm := (monoCone_mem_iff c₀ μ').mp hcm₀
              refine ⟨⟨c₀.mono, insert v c₀.vars⟩,
                List.mem_append_right _ (List.mem_map_of_mem hc₀),
                (monoCone_mem_iff ⟨c₀.mono, insert v c₀.vars⟩ μ).mpr ⟨fun w => ?_, fun j hj => ?_⟩⟩
              · by_cases hw : w = v
                · subst hw; rw [hcv]; exact hM_le
                · rw [← hμ'_ne w hw]; exact hmm.1 w
              · have hjv : j ≠ v := fun h => hj (h ▸ Finset.mem_insert_self v c₀.vars)
                have hjc : j ∉ c₀.vars := fun h => hj (Finset.mem_insert_of_mem h)
                rw [← hμ'_ne j hjv]
                exact hmm.2 j hjc
          rw [hno_slice, hmem_hi]
          constructor
          · intro hall g hg hgle
            apply hall (Finsupp.erase v g) (List.mem_map_of_mem hg)
            intro w
            by_cases hwv : w = v
            · subst hwv; simp
            · rw [Finsupp.erase_ne hwv, hμ'_ne w hwv]; exact hgle w
          · intro hall g' hg' hg'le
            rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
            apply hall g hg
            intro w
            by_cases hwv : w = v
            · rw [hwv]
              exact le_trans (foldl_max_ge_elem _ 0 (g v) (List.mem_map.mpr ⟨g, hg, rfl⟩)) hM_le
            · have hw := hg'le w
              rwa [Finsupp.erase_ne hwv, hμ'_ne w hwv] at hw

/-- **Stanley/Dubé Monomial Ideal Complement Cone Partition Theorem:**
For any finite list of monomial generators `gens : List (Fin n →₀ Nat)`, `monoIdealComplementDecomp n gens`
produces a finite list of pairwise disjoint monomial cones `cs` partitioning `{ μ | ∀ g ∈ gens, ¬ (g ≤ μ) }`
with every cone base bounded coordinatewise by the maximum exponent of each variable in `gens`. -/
theorem monoIdealComplementDecomp_spec (n : Nat) (gens : List (Fin n →₀ Nat)) :
    let cs := monoIdealComplementDecomp n gens
    MonoConeListDisjoint cs ∧
    (∀ μ : Fin n →₀ Nat, (∃ c ∈ cs, c.Mem μ) ↔ ∀ g ∈ gens, ¬ (g ≤ μ)) ∧
    (∀ c ∈ cs, ∀ w : Fin n, c.mono w ≤ (gens.map fun g => g w).foldl max 0) := by
  have hspec := monoConePartitionAux_spec (List.finRange n) (List.nodup_finRange n) 0
    (fun _ _ => rfl) gens (fun g _ w hw => absurd (List.mem_toFinset.mpr (List.mem_finRange w)) hw)
  refine ⟨monoConeListDisjoint_of_pairwise hspec.1,
    fun μ => hspec.2.2 μ (fun w hw => absurd (List.mem_toFinset.mpr (List.mem_finRange w)) hw),
    fun c hc w => (hspec.2.1 c hc).2.2 w (List.mem_finRange w)⟩

/-- Total-degree homogenization of `p : MvPolynomial (Fin n) F` at degree `d` into
`MvPolynomial (Fin (n + 1)) F` using homogenizing variable `Fin.last n`. -/
noncomputable def homogAtDeg {F : Type} [CommRing F] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin (n + 1)) F :=
  ∑ μ ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.mapDomain Fin.castSucc μ + Finsupp.single (Fin.last n) (d - monoDeg μ))
      (p.coeff μ)

private noncomputable def dehomogVar (F : Type) [CommRing F] (n : Nat) :
    Fin (n + 1) → MvPolynomial (Fin n) F :=
  Fin.lastCases 1 MvPolynomial.X

/-- Dehomogenization ring homomorphism `MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) F`,
specializing the homogenizing variable `Fin.last n ↦ 1` and preserving `Fin.castSucc i ↦ X i`. -/
noncomputable def dehomogPolyHom (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVar F n)

private theorem totalDegree_list_prod_lastCases_le {F : Type} [CommRing F] {n : Nat}
    (μ : Fin (n + 1) →₀ Nat) (l : List (Fin (n + 1))) :
    (l.map fun i => dehomogVar F n i ^ μ i).prod.totalDegree ≤ (l.map fun i => μ i).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add ?_ ih)
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have hdeg_le1 : (dehomogVar F n a).totalDegree ≤ 1 := by
        dsimp only [dehomogVar]
        by_cases hi : a = Fin.last n
        · subst hi; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simpa [Fin.lastCases_castSucc, polyDeg] using polyDeg_X_le (R := F) j
      simpa [Nat.mul_one] using Nat.mul_le_mul_left (μ a) hdeg_le1

/-- Total degree of a dehomogenized polynomial never exceeds the original homogeneous degree. -/
theorem polyDeg_dehomogPoly_le {F : Type} [CommRing F] {n : Nat}
    (q : MvPolynomial (Fin (n + 1)) F) :
    polyDeg (dehomogPolyHom F n q) ≤ polyDeg q := by
  dsimp only [polyDeg, dehomogPolyHom]
  have h1 : ∀ (μ : Fin (n + 1) →₀ Nat),
      (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVar F n)
        (MvPolynomial.monomial μ (q.coeff μ) : MvPolynomial (Fin (n + 1)) F)).totalDegree ≤
        μ.degree := by
    intro μ
    rw [MvPolynomial.eval₂Hom_monomial]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
    have hl := totalDegree_list_prod_lastCases_le (F := F) μ μ.support.toList
    have hprod_eq : (∏ i ∈ μ.support, dehomogVar F n i ^ μ i) =
        (μ.support.toList.map fun i => dehomogVar F n i ^ μ i).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hsum_eq : (∑ i ∈ μ.support, μ i) = (μ.support.toList.map fun i => μ i).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hprod_eq]
    exact le_trans hl (le_of_eq hsum_eq.symm)
  conv_lhs => rw [q.as_sum, map_sum]
  exact le_trans (polyDeg_sum_le q.support _) (Finset.sup_le fun μ hμ =>
    le_trans (h1 μ) (Finset.le_sup hμ))

/-- Exact degree bound on `homogAtDeg d p`: when `polyDeg p ≤ d`, every monomial has degree `d`. -/
theorem polyDeg_homogAtDeg_le {F : Type} [CommRing F] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) F) (hp : polyDeg p ≤ d) :
    polyDeg (homogAtDeg d p) ≤ d := by
  dsimp only [polyDeg, homogAtDeg]
  refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun μ hμ => ?_)
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
  have hμ_le : monoDeg μ ≤ d := by
    have h1 : μ.degree ≤ p.totalDegree := Finset.le_sup hμ
    exact le_trans h1 hp
  change (Finsupp.mapDomain Fin.castSucc μ + Finsupp.single (Fin.last n) (d - monoDeg μ)).sum
    (fun _ x => x) ≤ d
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]
  have hsum_eq : (μ.sum fun _ x => x) = monoDeg μ := by
    rw [monoDeg_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  omega

/-- Dehomogenization is a left inverse to homogenization when `polyDeg p ≤ d`. -/
theorem dehomogPoly_homogAtDeg {F : Type} [CommRing F] {n : Nat}
    (d : Nat) (p : MvPolynomial (Fin n) F) (_hp : polyDeg p ≤ d) :
    dehomogPolyHom F n (homogAtDeg d p) = p := by
  dsimp only [homogAtDeg, dehomogPolyHom]
  rw [map_sum]
  have hterm : ∀ μ ∈ p.support,
      MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVar F n)
        (MvPolynomial.monomial
          (Finsupp.mapDomain Fin.castSucc μ + Finsupp.single (Fin.last n) (d - monoDeg μ))
          (p.coeff μ)) =
        MvPolynomial.monomial μ (p.coeff μ) := by
    intro μ _
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
    rw [Finsupp.prod_single_index (by simp)]
    dsimp only [dehomogVar]
    rw [Fin.lastCases_last, one_pow, mul_one]
    rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
    simp only [Fin.lastCases_castSucc]
    rw [MvPolynomial.monomial_eq, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  exact p.as_sum.symm

/-- Any homogeneous ideal membership representation in `MvPolynomial (Fin (n + 1)) F`
for `homogAtDeg (polyDeg target) target` in terms of homogenized generators dehomogenizes to a
degree-preserving membership representation in `MvPolynomial (Fin n) F`. -/
theorem dehomog_ideal_mem {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (target : MvPolynomial (Fin n) F)
    (hpolys : List (MvPolynomial (Fin (n + 1)) F)) (hlen : hpolys.length = axioms.length)
    (hsum : (∑ j : Fin axioms.length,
      (hpolys[j.val]'(by rw [hlen]; exact j.isLt)) *
        homogAtDeg (polyDeg axioms[j.val]) axioms[j.val]) =
      homogAtDeg (polyDeg target) target) :
    (∑ j : Fin axioms.length,
      dehomogPolyHom F n (hpolys[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val]) =
      target := by
  have hmap := congrArg (dehomogPolyHom F n) hsum
  rw [dehomogPoly_homogAtDeg (polyDeg target) target (le_refl _), map_sum] at hmap
  rw [← hmap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, dehomogPoly_homogAtDeg (polyDeg axioms[j.val]) axioms[j.val] (le_refl _)]

end MonomialConePartitionAndHomogenization

/-! ## Section 4: Pure `IMP`, `PurePC`, Reduced `grLex` Gröbner Equivalence, & Dubé Bound -/

section PureIMPDubeBounds

/-- Explicit pure Ideal Membership Problem (`IMP`) polynomial certificate `target = ∑_j q_j · a_j`
over `R`, allowing `target ≠ 1` and satisfiable ideals (`1 ∉ I`). -/
structure PureIMPCertificate (R : Type) [CommSemiring R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (target : MvPolynomial (Fin n) R) where
  -- Cofactor multiplier polynomials corresponding positionally to `axioms`.
  axPolys : List (MvPolynomial (Fin n) R)
  -- Exact length invariant linking cofactors to `axioms`.
  axLen : axPolys.length = axioms.length
  -- Exact algebraic identity certifying `target ∈ Ideal.span axioms`.
  sum_eq_target :
    (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) = target

/-- Pure `IMP` degree of a certificate, ignoring identically zero product terms. -/
noncomputable def PureIMPCertificate.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PureIMPCertificate R axioms target) : Nat :=
  (Finset.univ : Finset (Fin axioms.length)).sup fun j =>
    let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]

/-- Monomial size of a `PureIMPCertificate`. -/
noncomputable def PureIMPCertificate.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PureIMPCertificate R axioms target) : Nat :=
  (∑ j : Fin axioms.length,
    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) + 1

/-- Any `PureNSRefutation` is a special case of `PureIMPCertificate` with `target = 1`. -/
def PureNSRefutation.toPureIMPCertificate {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) :
    PureIMPCertificate R axioms 1 where
  axPolys := π.axPolys
  axLen := π.axLen
  sum_eq_target := π.sum_eq_one

/-- Any `PureIMPCertificate R axioms 1` converts directly to `PureNSRefutation R axioms`. -/
def PureIMPCertificate.toPureNSRefutation {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureIMPCertificate R axioms 1) :
    PureNSRefutation R axioms where
  axPolys := π.axPolys
  axLen := π.axLen
  sum_eq_one := π.sum_eq_target

/-- Soundness of `PureIMPCertificate`: `target` belongs to `Ideal.span axioms` and vanishes on
every common root of `axioms` (without requiring unsatisfiability `1 ∈ I`). -/
theorem pureIMPCertificate_sound {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PureIMPCertificate R axioms target) :
    target ∈ Ideal.span {f | f ∈ axioms} ∧
    ∀ x : Fin n → R, (∀ f ∈ axioms, MvPolynomial.eval x f = 0) →
      MvPolynomial.eval x target = 0 := by
  refine ⟨?_, fun x hax => ?_⟩
  · rw [← π.sum_eq_target]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span (List.getElem_mem j.isLt)
  · have h := congrArg (MvPolynomial.eval x) π.sum_eq_target
    rw [map_sum] at h
    rw [← h]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_mul, hax _ (List.getElem_mem j.isLt), mul_zero]

/-- Pure `PC` derivation of an arbitrary target polynomial `target` (allowing `1 ∉ I`). -/
structure PurePCDerives (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (target : MvPolynomial (Fin n) R) where
  -- Sequence of pure `PC` derivation steps.
  steps : List (PurePCStep R n)
  -- Final derived line equals `target`.
  last_target : (purePcLines axioms steps).getLast? = some target

/-- Degree of a `PurePCDerives` proof: maximum `polyDeg` over all derived lines. -/
noncomputable def PurePCDerives.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PurePCDerives R axioms target) : Nat :=
  ((purePcLines axioms π.steps).map polyDeg).foldl max 0

/-- Monomial size of a `PurePCDerives` proof. -/
noncomputable def PurePCDerives.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PurePCDerives R axioms target) : Nat :=
  ((purePcLines axioms π.steps).map polySize).sum + 1

/-- Any `PurePCDerives R axioms 1` is a `PurePCProof R axioms`. -/
def PurePCDerives.toPurePCProof {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCDerives R axioms 1) :
    PurePCProof R axioms where
  steps := π.steps
  last_one := π.last_target

/-- Soundness of `PurePCDerives`: every derived polynomial vanishes at all common roots of
`axioms`. -/
theorem purePCDerives_sound {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : PurePCDerives R axioms target) (x : Fin n → R)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0) :
    MvPolynomial.eval x target = 0 := by
  have hmem : target ∈ purePcLines axioms π.steps := List.mem_of_getLast? π.last_target
  exact purePcLinesAux_sound axioms x hax π.steps [] (fun _ h => nomatch h) target hmem

-- Internal list-multiplication helpers converting `PureIMPCertificate` to `PurePCDerives`.
private noncomputable def pureStepDegBound {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) (D : Nat) : Prop :=
  ∀ p ∈ purePcLines axioms steps, polyDeg p ≤ D

private theorem purePcLines_append_singleton {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) (s : PurePCStep R n) :
    purePcLines axioms (steps ++ [s]) =
      purePcLines axioms steps ++ [purePcEvalStep axioms (purePcLines axioms steps) s] := by
  dsimp only [purePcLines]
  rw [purePcLinesAux_append]
  rfl

private theorem purePcLines_length_eq {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) :
    (purePcLines axioms steps).length = steps.length := by
  dsimp only [purePcLines]
  rw [purePcLinesAux_length, List.length_nil, zero_add]

private theorem pureStepDegBound_append {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {steps : List (PurePCStep R n)} {D : Nat}
    (hs : pureStepDegBound axioms steps D) (s : PurePCStep R n)
    (hd : polyDeg (purePcEvalStep axioms (purePcLines axioms steps) s) ≤ D) :
    pureStepDegBound axioms (steps ++ [s]) D := by
  intro p hp
  rw [purePcLines_append_singleton] at hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact hs p hp1
  · rw [List.mem_singleton] at hp2; subst hp2; exact hd

private def pureEmitMulVars {R : Type} {n : Nat} (steps : List (PurePCStep R n)) (curIdx : Nat) :
    List (Fin n) → List (PurePCStep R n) × Nat
  | [] => (steps, curIdx)
  | v :: vs =>
      let nextIdx := steps.length
      pureEmitMulVars (steps ++ [.mulVar curIdx v]) nextIdx vs

private theorem pureEmitMulVars_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (D : Nat)
    (steps : List (PurePCStep F n)) (curIdx : Nat) (vs : List (Fin n))
    (p : MvPolynomial (Fin n) F)
    (hs : pureStepDegBound axioms steps D)
    (hidx : curIdx < steps.length)
    (hp : (purePcLines axioms steps).getD curIdx 0 = p)
    (hprodDeg : polyDeg ((vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p) ≤ D) :
    let res := pureEmitMulVars steps curIdx vs
    (∃ extra : List (PurePCStep F n), res.1 = steps ++ extra) ∧
    pureStepDegBound axioms res.1 D ∧
    res.2 < res.1.length ∧
    (purePcLines axioms res.1).getD res.2 0 = (vs.map MvPolynomial.X).prod * p := by
  induction vs generalizing steps curIdx p with
  | nil =>
      refine ⟨⟨[], by simp [pureEmitMulVars]⟩, hs, hidx, ?_⟩
      simpa [pureEmitMulVars] using hp
  | cons v vs ih =>
      dsimp only [pureEmitMulVars]
      let steps1 := steps ++ [.mulVar curIdx v]
      let p1 := MvPolynomial.X v * p
      have hp1_eval : purePcEvalStep axioms (purePcLines axioms steps) (.mulVar curIdx v) = p1 := by
        dsimp only [purePcEvalStep, p1]; rw [hp]
      have hprod_eq : (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p1 =
          ((v :: vs).map MvPolynomial.X).prod * p := by
        simp only [p1, List.map_cons, List.prod_cons]; ring
      have hp1_deg : polyDeg p1 ≤ D := by
        by_cases hp0 : p = 0
        · subst hp0; simp [p1, polyDeg]
        · have hX_ne : ∀ u : Fin n, (MvPolynomial.X u : MvPolynomial (Fin n) F) ≠ 0 := fun u => by
            rw [← LC_ne_zero_iff, LC_X]; exact one_ne_zero
          have hvs_ne : ∀ l : List (Fin n),
              (l.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod ≠ 0 := by
            intro l
            induction l with
            | nil => simp
            | cons u us ihu =>
                simp only [List.map_cons, List.prod_cons]
                exact mul_ne_zero (hX_ne u) ihu
          have hp1_ne : p1 ≠ 0 := mul_ne_zero (hX_ne v) hp0
          have hdeg_sum : polyDeg ((vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p1) =
              polyDeg (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod + polyDeg p1 :=
            polyDeg_mul_of_ne_zero (hvs_ne vs) hp1_ne
          rw [hprod_eq] at hdeg_sum
          omega
      have hs1 : pureStepDegBound axioms steps1 D :=
        pureStepDegBound_append hs (.mulVar curIdx v) (by rw [hp1_eval]; exact hp1_deg)
      have hidx1 : steps.length < steps1.length := by simp [steps1]
      have hp1_get : (purePcLines axioms steps1).getD steps.length 0 = p1 := by
        rw [purePcLines_append_singleton]
        have hlen := purePcLines_length_eq axioms steps
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
          Nat.sub_self, hp1_eval]
        rfl
      obtain ⟨⟨ex, hex⟩, h2, h3, h4⟩ := ih steps1 steps.length p1 hs1 hidx1 hp1_get (by rwa [hprod_eq])
      exact ⟨⟨[.mulVar curIdx v] ++ ex, by rw [hex]; simp [steps1]⟩, h2, h3,
        by simpa only [hprod_eq] using h4⟩

private noncomputable def monoToVarList {n : Nat} (μ : Fin n →₀ Nat) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (μ i) i

private theorem prod_X_monoToVarList {R : Type} [CommRing R] {n : Nat} (μ : Fin n →₀ Nat) :
    ((monoToVarList μ).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).prod =
      MvPolynomial.monomial μ 1 := by
  dsimp only [monoToVarList]
  have h1 : (((List.finRange n).flatMap fun i => List.replicate (μ i) i).map
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).prod =
      ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (μ i) := by
    have hflat : ∀ (l : List (Fin n)), l.Nodup →
        ((l.flatMap fun i => List.replicate (μ i) i).map
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).prod =
          (l.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (μ i)).prod := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a as iha =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons, List.map_replicate, List.prod_replicate]
          rw [iha (List.nodup_cons.mp hnd).2]
    rw [hflat (List.finRange n) (List.nodup_finRange n), Fin.prod_univ_def]
  rw [h1, MvPolynomial.monomial_eq, map_one, one_mul, eq_comm,
    Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
  intro i _ hi
  have hi0 : μ i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [hi0, pow_zero]

-- Emit `c * X^μ * p` as `PurePCStep`s starting from `p` at `pIdx` in degree `≤ D` (`c ≠ 0`).
private noncomputable def pureEmitTerm {F : Type} [Field F] {n : Nat}
    (steps : List (PurePCStep F n)) (pIdx : Nat) (c : F) (μ : Fin n →₀ Nat) :
    List (PurePCStep F n) × Nat :=
  let (steps1, mulIdx) := pureEmitMulVars steps pIdx (monoToVarList μ)
  let steps2 := steps1 ++ [.lincomb c mulIdx 0 0]
  (steps2, steps1.length)

private theorem pureEmitTerm_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (D : Nat)
    (steps : List (PurePCStep F n)) (pIdx : Nat) (c : F) (hc : c ≠ 0) (μ : Fin n →₀ Nat)
    (p : MvPolynomial (Fin n) F)
    (hs : pureStepDegBound axioms steps D)
    (hpIdx : pIdx < steps.length)
    (hp : (purePcLines axioms steps).getD pIdx 0 = p)
    (hdeg : polyDeg (MvPolynomial.monomial μ c * p) ≤ D) :
    let res := pureEmitTerm steps pIdx c μ
    (∃ extra : List (PurePCStep F n), res.1 = steps ++ extra) ∧
    pureStepDegBound axioms res.1 D ∧
    res.2 < res.1.length ∧
    (purePcLines axioms res.1).getD res.2 0 = MvPolynomial.monomial μ c * p := by
  dsimp only [pureEmitTerm]
  have hprod_eq :
      ((monoToVarList μ).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p =
        MvPolynomial.monomial μ 1 * p := by
    rw [prod_X_monoToVarList]
  have hscale_eq : MvPolynomial.monomial μ 1 * p = c⁻¹ • (MvPolynomial.monomial μ c * p) := by
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, inv_mul_cancel₀ hc]
  have hsmul_deg : ∀ (a : F) (q : MvPolynomial (Fin n) F), polyDeg (a • q) ≤ polyDeg q := by
    intro a q
    rw [MvPolynomial.smul_eq_C_mul]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [polyDeg])
  have hprod_deg : polyDeg
      (((monoToVarList μ).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p) ≤ D := by
    rw [hprod_eq, hscale_eq]
    exact le_trans (hsmul_deg _ _) hdeg
  obtain ⟨⟨ex1, hex1⟩, hs1, hidx1, hp1⟩ :=
    pureEmitMulVars_spec axioms D steps pIdx (monoToVarList μ) p hs hpIdx hp hprod_deg
  let steps1 := (pureEmitMulVars steps pIdx (monoToVarList μ)).1
  let mulIdx := (pureEmitMulVars steps pIdx (monoToVarList μ)).2
  have heval_final :
      purePcEvalStep axioms (purePcLines axioms steps1) (.lincomb c mulIdx 0 0) =
        MvPolynomial.monomial μ c * p := by
    dsimp only [purePcEvalStep, steps1, mulIdx]
    rw [hp1, hprod_eq, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
      MvPolynomial.C_mul_monomial, mul_one]
  refine ⟨⟨ex1 ++ [.lincomb c mulIdx 0 0], by rw [hex1, List.append_assoc]⟩,
    pureStepDegBound_append hs1 (.lincomb c mulIdx 0 0) (by rw [heval_final]; exact hdeg),
    by simp, ?_⟩
  rw [purePcLines_append_singleton]
  have hlen := purePcLines_length_eq axioms steps1
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
    heval_final]
  rfl

-- Representation term for compiling a `PureIMPCertificate` to `PurePCDerives`.
private structure PureRepTerm (F : Type) (n : Nat) where
  coeff : F
  mono : Fin n →₀ Nat
  axIdx : Nat

private noncomputable def pureRepTermSum {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (ts : List (PureRepTerm F n)) :
    MvPolynomial (Fin n) F :=
  (ts.map fun t => MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0).sum

private theorem polyDeg_pureRepTermSum_le {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (ts : List (PureRepTerm F n)) (D : Nat)
    (hts : ∀ t ∈ ts, polyDeg (MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0) ≤ D) :
    polyDeg (pureRepTermSum axioms ts) ≤ D := by
  induction ts with
  | nil => simp [pureRepTermSum, polyDeg]
  | cons t rest ih =>
      simp only [pureRepTermSum, List.map_cons, List.sum_cons]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hts t List.mem_cons_self) (ih fun u hu => hts u (List.mem_cons_of_mem t hu)))

private theorem pureEmitRepTerms_exists {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (D : Nat)
    (ts : List (PureRepTerm F n))
    (hts : ∀ t ∈ ts, t.coeff ≠ 0 ∧ t.axIdx < axioms.length ∧
      polyDeg (MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0) ≤ D) :
    ∃ (steps : List (PurePCStep F n)) (outIdx : Nat),
      pureStepDegBound axioms steps D ∧
      outIdx < steps.length ∧
      (purePcLines axioms steps).getD outIdx 0 = pureRepTermSum axioms ts := by
  induction ts with
  | nil =>
      refine ⟨[.lincomb 0 0 0 0], 0, ?_, by simp, ?_⟩
      · intro p hp
        simp only [purePcLines, purePcLinesAux, List.nil_append, List.mem_singleton] at hp
        subst hp
        simp [purePcEvalStep, polyDeg]
      · simp [purePcLines, purePcLinesAux, purePcEvalStep, pureRepTermSum]
  | cons t rest ih =>
      have ht := hts t List.mem_cons_self
      obtain ⟨hc_nz, _, hdeg_t⟩ := ht
      obtain ⟨steps0, restIdx, hs0, hidx0, hsum0⟩ :=
        ih fun u hu => hts u (List.mem_cons_of_mem t hu)
      have hdeg_ax : polyDeg (axioms.getD t.axIdx 0) ≤ D := by
        by_cases hax0 : axioms.getD t.axIdx 0 = 0
        · rw [hax0]; simp [polyDeg]
        · have hm_ne : (MvPolynomial.monomial t.mono t.coeff : MvPolynomial (Fin n) F) ≠ 0 := by
            intro h0
            have := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff t.mono) h0
            simp [MvPolynomial.coeff_monomial] at this
            exact hc_nz this
          have hmul_deg := polyDeg_mul_of_ne_zero hm_ne hax0
          omega
      let steps1 := steps0 ++ [.axiomStep t.axIdx]
      let axIdxLine := steps0.length
      have hs1 : pureStepDegBound axioms steps1 D :=
        pureStepDegBound_append hs0 (.axiomStep t.axIdx) (by simpa [purePcEvalStep] using hdeg_ax)
      have hax_line : (purePcLines axioms steps1).getD axIdxLine 0 = axioms.getD t.axIdx 0 := by
        rw [purePcLines_append_singleton]
        have hlen := purePcLines_length_eq axioms steps0
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
          Nat.sub_self]
        rfl
      have hrest_line : (purePcLines axioms steps1).getD restIdx 0 = pureRepTermSum axioms rest := by
        dsimp only [purePcLines, steps1]
        rw [purePcLinesAux_append]
        have hlt_len : restIdx < (purePcLinesAux axioms [] steps0).length := by
          rw [purePcLinesAux_length, List.length_nil, zero_add]; exact hidx0
        rw [purePcLinesAux_getD_lt _ _ _ _ hlt_len]
        exact hsum0
      obtain ⟨⟨ex2, hex2⟩, hs2, hidx2, hterm⟩ :=
        pureEmitTerm_spec axioms D steps1 axIdxLine t.coeff hc_nz t.mono
          (axioms.getD t.axIdx 0) hs1 (by simp [steps1, axIdxLine]) hax_line hdeg_t
      let steps2 := (pureEmitTerm steps1 axIdxLine t.coeff t.mono).1
      let termIdx := (pureEmitTerm steps1 axIdxLine t.coeff t.mono).2
      have hrest_still : (purePcLines axioms steps2).getD restIdx 0 = pureRepTermSum axioms rest := by
        dsimp only [purePcLines, steps2]
        rw [hex2, purePcLinesAux_append]
        have hlt_len : restIdx < (purePcLinesAux axioms [] steps1).length := by
          rw [purePcLinesAux_length, List.length_nil, zero_add]
          exact lt_trans hidx0 (by simp [steps1])
        rw [purePcLinesAux_getD_lt _ _ _ _ hlt_len]
        exact hrest_line
      let steps3 := steps2 ++ [.lincomb 1 termIdx 1 restIdx]
      have hsum_cons : pureRepTermSum axioms (t :: rest) =
          MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0 + pureRepTermSum axioms rest := by
        simp [pureRepTermSum]
      have heval_sum :
          purePcEvalStep axioms (purePcLines axioms steps2) (.lincomb 1 termIdx 1 restIdx) =
            pureRepTermSum axioms (t :: rest) := by
        dsimp only [purePcEvalStep]
        rw [hterm, hrest_still, one_smul, one_smul, hsum_cons]
      have hsum_deg : polyDeg (pureRepTermSum axioms (t :: rest)) ≤ D :=
        polyDeg_pureRepTermSum_le axioms (t :: rest) D fun u hu => (hts u hu).2.2
      refine ⟨steps3, steps2.length,
        pureStepDegBound_append hs2 (.lincomb 1 termIdx 1 restIdx) (by rw [heval_sum]; exact hsum_deg),
        by simp [steps3], ?_⟩
      rw [purePcLines_append_singleton]
      have hlen := purePcLines_length_eq axioms steps2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
        heval_sum]
      rfl

/-- Constructive compilation of any `PureIMPCertificate F axioms target` into a
`PurePCDerives F axioms target` proof of degree at most `π.deg`. -/
theorem purePCDerives_of_pureIMPCertificate {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {target : MvPolynomial (Fin n) F}
    (π : PureIMPCertificate F axioms target) :
    ∃ δ : PurePCDerives F axioms target, δ.deg ≤ π.deg := by
  let perAx : Fin axioms.length → List (PureRepTerm F n) := fun j =>
    let q := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    if q = 0 ∨ axioms[j.val] = 0 then []
    else q.support.toList.map fun μ => ⟨q.coeff μ, μ, j.val⟩
  let terms : List (PureRepTerm F n) := (List.finRange axioms.length).flatMap perAx
  have hsum_perAx : ∀ j : Fin axioms.length,
      pureRepTermSum axioms (perAx j) =
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val] := by
    intro j
    dsimp only [perAx, pureRepTermSum]
    split_ifs with h0
    · rcases h0 with hq0 | ha0
      · simp [hq0]
      · simp [ha0]
    · have hget : axioms.getD j.val 0 = axioms[j.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
      let q := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      have hmap : ((q.support.toList.map fun μ => (⟨q.coeff μ, μ, j.val⟩ : PureRepTerm F n)).map
          fun t => MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0).sum =
          (∑ μ ∈ q.support, MvPolynomial.monomial μ (q.coeff μ)) * axioms[j.val] := by
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hmul_r : (q.support.toList.map fun μ =>
            MvPolynomial.monomial μ (q.coeff μ) * axioms.getD j.val 0).sum =
            (q.support.toList.map fun μ => MvPolynomial.monomial μ (q.coeff μ)).sum *
              axioms.getD j.val 0 := List.sum_map_mul_right _ _ _
        rw [hmul_r, hget]
        congr 1
        change (Multiset.map (fun μ => MvPolynomial.monomial μ (q.coeff μ))
            (q.support.toList : Multiset (Fin n →₀ Nat))).sum =
          ∑ μ ∈ q.support, MvPolynomial.monomial μ (q.coeff μ)
        rw [Finset.coe_toList]
        rfl
      rw [hmap, ← q.as_sum]
  have hsum_eq : pureRepTermSum axioms terms = target := by
    have hflat : ∀ (l : List (Fin axioms.length)),
        pureRepTermSum axioms (l.flatMap perAx) =
          (l.map fun j => pureRepTermSum axioms (perAx j)).sum := by
      intro l
      induction l with
      | nil => simp [pureRepTermSum]
      | cons a as iha =>
          simp only [List.flatMap_cons, pureRepTermSum, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at iha ⊢
          rw [iha]
    dsimp only [terms]
    rw [hflat, ← π.sum_eq_target, List.map_congr_left fun j _ => hsum_perAx j, ← Fin.sum_univ_def]
  have hts : ∀ t ∈ terms, t.coeff ≠ 0 ∧ t.axIdx < axioms.length ∧
      polyDeg (MvPolynomial.monomial t.mono t.coeff * axioms.getD t.axIdx 0) ≤ π.deg := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨j, _, ht_j⟩
    dsimp only [perAx] at ht_j
    split_ifs at ht_j with h0
    · cases ht_j
    · rcases List.mem_map.mp ht_j with ⟨μ, hμ_mem, rfl⟩
      have hj_lt : j.val < axioms.length := j.isLt
      have hμ_supp : μ ∈ (π.axPolys[j.val]'(by rw [π.axLen]; exact hj_lt)).support :=
        Finset.mem_toList.mp hμ_mem
      have hnot0 := not_or.mp h0
      refine ⟨MvPolynomial.mem_support_iff.mp hμ_supp, hj_lt, ?_⟩
      have hget : axioms.getD j.val 0 = axioms[j.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      rw [hget]
      have hm_ne : (MvPolynomial.monomial μ
          ((π.axPolys[j.val]'(by rw [π.axLen]; exact hj_lt)).coeff μ) :
            MvPolynomial (Fin n) F) ≠ 0 := by
        intro hz
        have hc0 := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff μ) hz
        simp [MvPolynomial.coeff_monomial] at hc0
        exact (MvPolynomial.mem_support_iff.mp hμ_supp) hc0
      rw [polyDeg_mul_of_ne_zero hm_ne hnot0.2]
      have hμ_deg : monoDeg μ ≤ polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact hj_lt)) :=
        monoDeg_le_polyDeg_of_mem_support hμ_supp
      have hmon_deg : polyDeg (MvPolynomial.monomial μ
          ((π.axPolys[j.val]'(by rw [π.axLen]; exact hj_lt)).coeff μ) :
            MvPolynomial (Fin n) F) = monoDeg μ := by
        rw [← monoDeg_LM_eq_polyDeg, LM_monomial _ (MvPolynomial.mem_support_iff.mp hμ_supp)]
      rw [hmon_deg]
      have hsup_le : polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact hj_lt)) +
          polyDeg axioms[j.val] ≤ π.deg := by
        dsimp only [PureIMPCertificate.deg]
        have hle := Finset.le_sup (f := fun k : Fin axioms.length =>
          let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
          if p = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p + polyDeg axioms[k.val])
          (Finset.mem_univ j)
        simpa [h0] using hle
      omega
  obtain ⟨steps, outIdx, hs, _, hsum⟩ := pureEmitRepTerms_exists axioms π.deg terms hts
  let finalSteps := steps ++ [.lincomb 1 outIdx 0 0]
  have hev : purePcEvalStep axioms (purePcLines axioms steps) (.lincomb 1 outIdx 0 0) = target := by
    dsimp only [purePcEvalStep]
    rw [hsum, hsum_eq, one_smul, zero_smul, add_zero]
  have hlast : (purePcLines axioms finalSteps).getLast? = some target := by
    rw [purePcLines_append_singleton, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hev]
  have hdeg_target : polyDeg target ≤ π.deg := by
    have hsub := polyDeg_pureRepTermSum_le axioms terms π.deg fun u hu => (hts u hu).2.2
    rwa [hsum_eq] at hsub
  have hs_final : pureStepDegBound axioms finalSteps π.deg :=
    pureStepDegBound_append hs (.lincomb 1 outIdx 0 0) (by rw [hev]; exact hdeg_target)
  refine ⟨⟨finalSteps, hlast⟩, ?_⟩
  dsimp only [PurePCDerives.deg]
  exact foldl_max_nat_le _ 0 _ (Nat.zero_le _) fun _ hd =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hd
    hpe ▸ hs_final p hp

/-- Convert any `PolyRep G M f` (`f = ∑ t, c_t · x^{μ_t} · g_t` with `μ_t + LM g_t ≼ M`) into a
`PureIMPCertificate F G f` of degree at most `monoDeg M`. -/
theorem pureIMPCertificate_of_polyRep {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (hrep : PolyRep G M f) :
    ∃ c : PureIMPCertificate F G f, c.deg ≤ monoDeg M := by
  classical
  rcases hrep with ⟨ts, hf_eq, hts⟩
  let qAt : Fin G.length → MvPolynomial (Fin n) F := fun j =>
    (ts.filterMap fun t =>
      if G.findIdx? (fun g => decide (g = t.gen)) = some j.val then
        some (MvPolynomial.monomial t.mono t.coeff)
      else none).sum
  let axPolys : List (MvPolynomial (Fin n) F) := (List.finRange G.length).map qAt
  have hlen : axPolys.length = G.length := by simp [axPolys]
  have hsum : (∑ j : Fin G.length, (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) * G[j.val]) = f := by
    rw [hf_eq]
    have hget : ∀ j : Fin G.length, (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) = qAt j := by
      intro j; simp [axPolys]
    simp_rw [hget]
    clear hf_eq hget
    induction ts with
    | nil => simp [qAt, repTermSum]
    | cons t rest ih =>
        have hih := ih fun u hu => hts u (List.mem_cons_of_mem t hu)
        obtain ⟨hg_mem, _, _⟩ := hts t List.mem_cons_self
        have hex_idx : ∃ j₀ : Fin G.length,
            G.findIdx? (fun g => decide (g = t.gen)) = some j₀.val ∧ G[j₀.val] = t.gen := by
          let idx := G.findIdx (fun g => decide (g = t.gen))
          have hlt : idx < G.length :=
            List.findIdx_lt_length_of_exists ⟨t.gen, hg_mem, decide_eq_true rfl⟩
          have heq_g : G[idx] = t.gen := of_decide_eq_true (List.findIdx_getElem (w := hlt))
          refine ⟨⟨idx, hlt⟩, ?_, heq_g⟩
          exact List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨hlt, rfl⟩
        obtain ⟨j₀, hj₀_find, hj₀_eq⟩ := hex_idx
        have hih' := hih (by simp)
        dsimp only [repTermSum] at hih'
        rw [repTermSum, List.map_cons, List.sum_cons, ← hih']
        have hdecomp : ∀ j : Fin G.length,
            ((t :: rest).filterMap fun u =>
              if G.findIdx? (fun g => decide (g = u.gen)) = some j.val then
                some (MvPolynomial.monomial u.mono u.coeff) else none).sum =
            (if j = j₀ then MvPolynomial.monomial t.mono t.coeff else 0) +
            (rest.filterMap fun u =>
              if G.findIdx? (fun g => decide (g = u.gen)) = some j.val then
                some (MvPolynomial.monomial u.mono u.coeff) else none).sum := by
          intro j
          dsimp only [List.filterMap_cons]
          rw [hj₀_find]
          by_cases hj : j = j₀
          · subst hj; simp
          · have hne : j₀.val ≠ j.val := fun h => hj (Fin.ext h.symm)
            simp [hne, hj]
        dsimp only [qAt]
        simp_rw [hdecomp, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀_eq]
        · intro j _ hj; simp [hj]
        · intro habs; exact absurd (Finset.mem_univ j₀) habs
  let cert : PureIMPCertificate F G f := ⟨axPolys, hlen, hsum⟩
  refine ⟨cert, ?_⟩
  dsimp only [PureIMPCertificate.deg]
  apply Finset.sup_le
  intro j _
  split_ifs with h0
  · exact Nat.zero_le _
  · have hnot0 := not_or.mp h0
    have hax_eq : cert.axPolys[j.val]'(by rw [cert.axLen]; exact j.isLt) = qAt j := by
      simp [cert, axPolys]
    rw [hax_eq]
    have hterm_deg : ∀ u ∈ ts,
        G.findIdx? (fun g => decide (g = u.gen)) = some j.val →
        monoDeg u.mono + polyDeg G[j.val] ≤ monoDeg M := by
      intro u hu hfind
      obtain ⟨_, _, hule⟩ := hts u hu
      have heq_g : G[j.val] = u.gen := by
        obtain ⟨hj_lt, hk_eq⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hfind
        have h2 := List.findIdx_getElem (w := hk_eq.symm ▸ hj_lt)
        have h3 : G[j.val] = G[G.findIdx (fun g => decide (g = u.gen))] := by
          congr 1; exact hk_eq.symm
        rw [h3]
        exact of_decide_eq_true h2
      rw [heq_g, ← monoDeg_LM_eq_polyDeg, ← monoDeg_add]
      exact monoDeg_le_of_grLexLe hule
    have hlist_deg : ∀ (l : List (RepTerm F n)),
        (∀ u ∈ l, G.findIdx? (fun g => decide (g = u.gen)) = some j.val →
          monoDeg u.mono + polyDeg G[j.val] ≤ monoDeg M) →
        polyDeg ((l.filterMap fun u =>
          if G.findIdx? (fun g => decide (g = u.gen)) = some j.val then
            some (MvPolynomial.monomial u.mono u.coeff) else none).sum) +
          polyDeg G[j.val] ≤ monoDeg M ∨
          (l.filterMap fun u =>
            if G.findIdx? (fun g => decide (g = u.gen)) = some j.val then
              some (MvPolynomial.monomial u.mono u.coeff) else none).sum = 0 := by
      intro l hl
      induction l with
      | nil => right; simp
      | cons u us ihu =>
          dsimp only [List.filterMap_cons]
          split_ifs with hmatch
          · rw [List.sum_cons]
            have hm_le := hl u List.mem_cons_self hmatch
            have hmon_deg : polyDeg (MvPolynomial.monomial u.mono u.coeff :
                MvPolynomial (Fin n) F) ≤ monoDeg u.mono := by
              have h1 := MvPolynomial.totalDegree_monomial_le u.mono u.coeff
              dsimp only [polyDeg]
              refine le_trans h1 ?_
              rw [monoDeg_eq_sum]
              change (u.mono.sum fun _ e => e) ≤ ∑ i : Fin n, u.mono i
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            rcases ihu fun w hw => hl w (List.mem_cons_of_mem u hw) with hdeg_us | h0_us
            · let restSum := (us.filterMap fun u =>
                  if G.findIdx? (fun g => decide (g = u.gen)) = some j.val then
                    some (MvPolynomial.monomial u.mono u.coeff) else none).sum
              by_cases hsum0 : MvPolynomial.monomial u.mono u.coeff + restSum = 0
              · right; exact hsum0
              · left
                have hadd := MvPolynomial.totalDegree_add
                  (MvPolynomial.monomial u.mono u.coeff) restSum
                dsimp only [polyDeg] at hm_le hmon_deg ⊢
                change restSum.totalDegree + G[j.val].totalDegree ≤ monoDeg M at hdeg_us
                change (MvPolynomial.monomial u.mono u.coeff + restSum).totalDegree +
                  G[j.val].totalDegree ≤ monoDeg M
                omega
            · rw [h0_us, add_zero]
              by_cases hm0 : MvPolynomial.monomial u.mono u.coeff = 0
              · right; exact hm0
              · left; omega
          · exact ihu fun w hw => hl w (List.mem_cons_of_mem u hw)
    rcases hlist_deg ts hterm_deg with hbound | hzero
    · exact hbound
    · exact absurd hzero (by simpa [qAt, hax_eq] using hnot0.1)

/-- If `f` head-reduces to `0` modulo `G` under `grLex`, then `f` admits a `PureIMPCertificate F G f`
of degree at most `polyDeg f`. -/
theorem groebner_membership_of_headNormalForm_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f : MvPolynomial (Fin n) F}
    (hhead : headNormalForm G f = 0) :
    ∃ c : PureIMPCertificate F G f, c.deg ≤ polyDeg f := by
  have hrep : PolyRep G (LM f) f := polyRep_of_headNormalForm_eq_zero hhead
  obtain ⟨c, hc⟩ := pureIMPCertificate_of_polyRep hrep
  exact ⟨c, by rwa [monoDeg_LM_eq_polyDeg] at hc⟩

-- Internal helper: replay `PurePCDerives F axioms target` starting from an accumulator `acc`
-- whose line `0` equals `0` and whose degree bound `D` is respected by all steps in `δ`.
private def replayDirectStep {F : Type} [Field F] {n : Nat}
    (lineMap : List Nat) : PurePCStep F n → PurePCStep F n
  | .axiomStep j => .axiomStep j
  | .lincomb a i₁ b i₂ => .lincomb a (lineMap.getD i₁ 0) b (lineMap.getD i₂ 0)
  | .mulVar i v => .mulVar (lineMap.getD i 0) v

private def replayDirectSteps {F : Type} [Field F] {n : Nat}
    (acc : List (PurePCStep F n)) (lineMap : List Nat) :
    List (PurePCStep F n) → List (PurePCStep F n) × List Nat
  | [] => (acc, lineMap)
  | s :: ss =>
      let newStep := replayDirectStep lineMap s
      let newIdx := acc.length
      replayDirectSteps (acc ++ [newStep]) (lineMap ++ [newIdx]) ss

private theorem replayDirectSteps_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (D : Nat)
    (acc : List (PurePCStep F n)) (lineMap : List Nat)
    (origPrefix restSteps : List (PurePCStep F n))
    (hs : pureStepDegBound axioms acc D)
    (hzIdx : 0 < acc.length)
    (hzVal : (purePcLines axioms acc).getD 0 0 = 0)
    (hmapLen : lineMap.length = (purePcLines axioms origPrefix).length)
    (hmapSpec : ∀ i : Nat, i < (purePcLines axioms origPrefix).length →
      lineMap.getD i 0 < acc.length ∧
      (purePcLines axioms acc).getD (lineMap.getD i 0) 0 =
        (purePcLines axioms origPrefix).getD i 0)
    (hrestDeg : ∀ p ∈ purePcLines axioms (origPrefix ++ restSteps), polyDeg p ≤ D) :
    let res := replayDirectSteps acc lineMap restSteps
    (∃ extra : List (PurePCStep F n), res.1 = acc ++ extra) ∧
    pureStepDegBound axioms res.1 D ∧
    res.2.length = (purePcLines axioms (origPrefix ++ restSteps)).length ∧
    ∀ i : Nat, i < (purePcLines axioms (origPrefix ++ restSteps)).length →
      res.2.getD i 0 < res.1.length ∧
      (purePcLines axioms res.1).getD (res.2.getD i 0) 0 =
        (purePcLines axioms (origPrefix ++ restSteps)).getD i 0 := by
  induction restSteps generalizing acc lineMap origPrefix with
  | nil =>
      dsimp only [replayDirectSteps]
      simpa only [List.append_nil] using
        (⟨⟨[], (List.append_nil acc).symm⟩, hs, hmapLen, hmapSpec⟩ :
          (∃ extra : List (PurePCStep F n), acc = acc ++ extra) ∧
          pureStepDegBound axioms acc D ∧
          lineMap.length = (purePcLines axioms origPrefix).length ∧
          ∀ i < (purePcLines axioms origPrefix).length,
            lineMap.getD i 0 < acc.length ∧
            (purePcLines axioms acc).getD (lineMap.getD i 0) 0 =
              (purePcLines axioms origPrefix).getD i 0)
  | cons s ss ih =>
      dsimp only [replayDirectSteps]
      let origNext := origPrefix ++ [s]
      have horigNext_eq : origPrefix ++ (s :: ss) = origNext ++ ss := by simp [origNext]
      rw [horigNext_eq] at hrestDeg ⊢
      let q : MvPolynomial (Fin n) F :=
        purePcEvalStep axioms (purePcLines axioms origPrefix) s
      have hq_mem : q ∈ purePcLines axioms origNext := by
        dsimp only [origNext]
        rw [purePcLines_append_singleton]
        exact List.mem_append_right _ (@List.mem_singleton_self _ q)
      have hq_in_all : q ∈ purePcLines axioms (origNext ++ ss) := by
        dsimp only [purePcLines] at hq_mem ⊢
        rw [purePcLinesAux_append]
        exact purePcLinesAux_prefix_mem _ _ _ q hq_mem
      have hq_deg : polyDeg q ≤ D := hrestDeg q hq_in_all
      have hgetOrig : ∀ i : Nat,
          (purePcLines axioms acc).getD (lineMap.getD i 0) 0 =
            (purePcLines axioms origPrefix).getD i 0 ∧
          lineMap.getD i 0 < acc.length := by
        intro i
        by_cases hi : i < (purePcLines axioms origPrefix).length
        · exact ⟨(hmapSpec i hi).2, (hmapSpec i hi).1⟩
        · have hi' : lineMap.length ≤ i := by rw [hmapLen]; exact Nat.le_of_not_lt hi
          have hm0 : lineMap.getD i 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
          have ho0 : (purePcLines axioms origPrefix).getD i 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rw [hm0, ho0]
          exact ⟨hzVal, hzIdx⟩
      let newStep := replayDirectStep lineMap s
      have heval_match : purePcEvalStep axioms (purePcLines axioms acc) newStep = q := by
        dsimp only [newStep, replayDirectStep, q]
        cases s with
        | axiomStep j => rfl
        | lincomb a i₁ b i₂ =>
            dsimp only [purePcEvalStep]
            rw [(hgetOrig i₁).1, (hgetOrig i₂).1]
        | mulVar i v =>
            dsimp only [purePcEvalStep]
            rw [(hgetOrig i).1]
      let acc' := acc ++ [newStep]
      let map' := lineMap ++ [acc.length]
      have hs' : pureStepDegBound axioms acc' D :=
        pureStepDegBound_append hs newStep (by rw [heval_match]; exact hq_deg)
      have hlen_acc : acc.length < acc'.length := by simp [acc']
      have hzIdx' : 0 < acc'.length := lt_trans hzIdx hlen_acc
      have hkeep_acc : ∀ k < acc.length,
          (purePcLines axioms acc').getD k 0 = (purePcLines axioms acc).getD k 0 := by
        intro k hk
        dsimp only [purePcLines, acc']
        rw [purePcLinesAux_append]
        have hk' : k < (purePcLinesAux axioms [] acc).length := by
          rw [purePcLinesAux_length, List.length_nil, zero_add]; exact hk
        exact purePcLinesAux_getD_lt _ _ _ k hk'
      have hzVal' : (purePcLines axioms acc').getD 0 0 = 0 := by
        rw [hkeep_acc 0 hzIdx, hzVal]
      have horig_len : (purePcLines axioms origNext).length =
          (purePcLines axioms origPrefix).length + 1 := by
        dsimp only [origNext]
        rw [purePcLines_append_singleton, List.length_append, List.length_singleton]
      have hmapLen' : map'.length = (purePcLines axioms origNext).length := by
        rw [List.length_append, List.length_singleton, hmapLen, horig_len]
      have hmapSpec' : ∀ i : Nat, i < (purePcLines axioms origNext).length →
          map'.getD i 0 < acc'.length ∧
          (purePcLines axioms acc').getD (map'.getD i 0) 0 =
            (purePcLines axioms origNext).getD i 0 := by
        intro i hi
        rw [horig_len] at hi
        by_cases hi_old : i < (purePcLines axioms origPrefix).length
        · have hi_map : i < lineMap.length := by rw [hmapLen]; exact hi_old
          have hget_map : map'.getD i 0 = lineMap.getD i 0 := by
            dsimp only [map']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_map,
              ← List.getD_eq_getElem?_getD]
          have hget_orig : (purePcLines axioms origNext).getD i 0 =
              (purePcLines axioms origPrefix).getD i 0 := by
            dsimp only [origNext]
            rw [purePcLines_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hi_old, ← List.getD_eq_getElem?_getD]
          obtain ⟨h1, h2⟩ := hmapSpec i hi_old
          rw [hget_map, hget_orig]
          exact ⟨lt_trans h1 hlen_acc, by rw [hkeep_acc _ h1, h2]⟩
        · have hi_eq : i = (purePcLines axioms origPrefix).length := by omega
          subst hi_eq
          have hget_map : map'.getD (purePcLines axioms origPrefix).length 0 = acc.length := by
            dsimp only [map']
            rw [List.getD_eq_getElem?_getD, ← hmapLen,
              List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          have hget_acc' : (purePcLines axioms acc').getD acc.length 0 = q := by
            dsimp only [acc']
            rw [purePcLines_append_singleton]
            have hlen := purePcLines_length_eq axioms acc
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
              Nat.sub_self, heval_match]
            rfl
          have hget_orig' :
              (purePcLines axioms origNext).getD (purePcLines axioms origPrefix).length 0 = q := by
            dsimp only [origNext]
            rw [purePcLines_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          rw [hget_map, hget_acc', hget_orig']
          exact ⟨hlen_acc, rfl⟩
      obtain ⟨⟨ex, hex⟩, h2, h3, h4⟩ :=
        ih acc' map' origNext hs' hzIdx' hzVal' hmapLen' hmapSpec' hrestDeg
      dsimp only [acc', map'] at hex h2 h3 h4
      exact ⟨⟨newStep :: ex, by rw [hex, List.append_assoc, List.singleton_append]⟩,
        h2, h3, h4⟩

private def replayPureStep {F : Type} [Field F] {n : Nat}
    (axLineIndices : List Nat) (zeroIdx : Nat) (lineMap : List Nat) :
    PurePCStep F n → PurePCStep F n
  | .axiomStep j => .lincomb 1 (axLineIndices.getD j zeroIdx) 0 zeroIdx
  | .lincomb a i₁ b i₂ => .lincomb a (lineMap.getD i₁ zeroIdx) b (lineMap.getD i₂ zeroIdx)
  | .mulVar i v => .mulVar (lineMap.getD i zeroIdx) v

private def replayPureSteps {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (axLineIndices : List Nat) (zeroIdx : Nat)
    (acc : List (PurePCStep F n)) (lineMap : List Nat) :
    List (PurePCStep F n) → List (PurePCStep F n) × List Nat
  | [] => (acc, lineMap)
  | s :: ss =>
      let newStep := replayPureStep axLineIndices zeroIdx lineMap s
      let newIdx := acc.length
      replayPureSteps axioms axLineIndices zeroIdx (acc ++ [newStep]) (lineMap ++ [newIdx]) ss

private theorem replayPureSteps_spec {F : Type} [Field F] {n : Nat}
    (axioms origAxioms : List (MvPolynomial (Fin n) F))
    (D : Nat) (axLineIndices : List Nat) (zeroIdx : Nat)
    (haxLen : axLineIndices.length = origAxioms.length)
    (acc : List (PurePCStep F n)) (lineMap : List Nat)
    (origPrefix : List (PurePCStep F n)) (restSteps : List (PurePCStep F n))
    (hs : pureStepDegBound axioms acc D)
    (hzIdx : zeroIdx < acc.length)
    (hzVal : (purePcLines axioms acc).getD zeroIdx 0 = 0)
    (haxBound : ∀ j : Fin origAxioms.length,
      (axLineIndices[j.val]'(by rw [haxLen]; exact j.isLt)) < acc.length ∧
      (purePcLines axioms acc).getD (axLineIndices[j.val]'(by rw [haxLen]; exact j.isLt)) 0 =
        origAxioms[j.val])
    (hmapLen : lineMap.length = (purePcLines origAxioms origPrefix).length)
    (hmapSpec : ∀ i : Nat, i < (purePcLines origAxioms origPrefix).length →
      lineMap.getD i zeroIdx < acc.length ∧
      (purePcLines axioms acc).getD (lineMap.getD i zeroIdx) 0 =
        (purePcLines origAxioms origPrefix).getD i 0)
    (hrestDeg : ∀ p ∈ purePcLines origAxioms (origPrefix ++ restSteps), polyDeg p ≤ D) :
    let res := replayPureSteps axioms axLineIndices zeroIdx acc lineMap restSteps
    (∃ extra : List (PurePCStep F n), res.1 = acc ++ extra) ∧
    pureStepDegBound axioms res.1 D ∧
    res.2.length = (purePcLines origAxioms (origPrefix ++ restSteps)).length ∧
    ∀ i : Nat, i < (purePcLines origAxioms (origPrefix ++ restSteps)).length →
      res.2.getD i zeroIdx < res.1.length ∧
      (purePcLines axioms res.1).getD (res.2.getD i zeroIdx) 0 =
        (purePcLines origAxioms (origPrefix ++ restSteps)).getD i 0 := by
  induction restSteps generalizing acc lineMap origPrefix with
  | nil =>
      dsimp only [replayPureSteps]
      simpa only [List.append_nil] using
        (⟨⟨[], (List.append_nil acc).symm⟩, hs, hmapLen, hmapSpec⟩ :
          (∃ extra : List (PurePCStep F n), acc = acc ++ extra) ∧
          pureStepDegBound axioms acc D ∧
          lineMap.length = (purePcLines origAxioms origPrefix).length ∧
          ∀ i < (purePcLines origAxioms origPrefix).length,
            lineMap.getD i zeroIdx < acc.length ∧
            (purePcLines axioms acc).getD (lineMap.getD i zeroIdx) 0 =
              (purePcLines origAxioms origPrefix).getD i 0)
  | cons s ss ih =>
      dsimp only [replayPureSteps]
      let origNext := origPrefix ++ [s]
      have horigNext_eq : origPrefix ++ (s :: ss) = origNext ++ ss := by simp [origNext]
      rw [horigNext_eq] at hrestDeg ⊢
      let q : MvPolynomial (Fin n) F :=
        purePcEvalStep origAxioms (purePcLines origAxioms origPrefix) s
      have hq_mem : q ∈ purePcLines origAxioms origNext := by
        dsimp only [origNext]
        rw [purePcLines_append_singleton]
        exact List.mem_append_right _ (@List.mem_singleton_self _ q)
      have hq_in_all : q ∈ purePcLines origAxioms (origNext ++ ss) := by
        dsimp only [purePcLines] at hq_mem ⊢
        rw [purePcLinesAux_append]
        exact purePcLinesAux_prefix_mem _ _ _ q hq_mem
      have hq_deg : polyDeg q ≤ D := hrestDeg q hq_in_all
      have hgetOrig : ∀ i : Nat,
          (purePcLines axioms acc).getD (lineMap.getD i zeroIdx) 0 =
            (purePcLines origAxioms origPrefix).getD i 0 ∧
          lineMap.getD i zeroIdx < acc.length := by
        intro i
        by_cases hi : i < (purePcLines origAxioms origPrefix).length
        · exact ⟨(hmapSpec i hi).2, (hmapSpec i hi).1⟩
        · have hi' : lineMap.length ≤ i := by rw [hmapLen]; exact Nat.le_of_not_lt hi
          have hm0 : lineMap.getD i zeroIdx = zeroIdx := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
          have ho0 : (purePcLines origAxioms origPrefix).getD i 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rw [hm0, ho0]
          exact ⟨hzVal, hzIdx⟩
      have hgetAx : ∀ j : Nat,
          (purePcLines axioms acc).getD (axLineIndices.getD j zeroIdx) 0 =
            origAxioms.getD j 0 := by
        intro j
        by_cases hj : j < origAxioms.length
        · have hj' : j < axLineIndices.length := by rw [haxLen]; exact hj
          have ha1 : axLineIndices.getD j zeroIdx = axLineIndices[j] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          have ha2 : origAxioms.getD j 0 = origAxioms[j] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [ha1, ha2]
          exact (haxBound ⟨j, hj⟩).2
        · have hj' : axLineIndices.length ≤ j := by rw [haxLen]; exact Nat.le_of_not_lt hj
          have ha1 : axLineIndices.getD j zeroIdx = zeroIdx := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']
          have ha2 : origAxioms.getD j 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
          rw [ha1, ha2]
          exact hzVal
      let newStep := replayPureStep axLineIndices zeroIdx lineMap s
      have heval_match : purePcEvalStep axioms (purePcLines axioms acc) newStep = q := by
        dsimp only [newStep, replayPureStep, q]
        cases s with
        | axiomStep j =>
            dsimp only [purePcEvalStep]
            rw [hgetAx j, hzVal, one_smul, zero_smul, add_zero]
        | lincomb a i₁ b i₂ =>
            dsimp only [purePcEvalStep]
            rw [(hgetOrig i₁).1, (hgetOrig i₂).1]
        | mulVar i v =>
            dsimp only [purePcEvalStep]
            rw [(hgetOrig i).1]
      let acc' := acc ++ [newStep]
      let map' := lineMap ++ [acc.length]
      have hs' : pureStepDegBound axioms acc' D :=
        pureStepDegBound_append hs newStep (by rw [heval_match]; exact hq_deg)
      have hlen_acc : acc.length < acc'.length := by simp [acc']
      have hzIdx' : zeroIdx < acc'.length := lt_trans hzIdx hlen_acc
      have hkeep_acc : ∀ k < acc.length,
          (purePcLines axioms acc').getD k 0 = (purePcLines axioms acc).getD k 0 := by
        intro k hk
        dsimp only [purePcLines, acc']
        rw [purePcLinesAux_append]
        have hk' : k < (purePcLinesAux axioms [] acc).length := by
          rw [purePcLinesAux_length, List.length_nil, zero_add]; exact hk
        exact purePcLinesAux_getD_lt _ _ _ k hk'
      have hzVal' : (purePcLines axioms acc').getD zeroIdx 0 = 0 := by
        rw [hkeep_acc zeroIdx hzIdx, hzVal]
      have haxBound' : ∀ j : Fin origAxioms.length,
          (axLineIndices[j.val]'(by rw [haxLen]; exact j.isLt)) < acc'.length ∧
          (purePcLines axioms acc').getD
            (axLineIndices[j.val]'(by rw [haxLen]; exact j.isLt)) 0 = origAxioms[j.val] := by
        intro j
        obtain ⟨h1, h2⟩ := haxBound j
        exact ⟨lt_trans h1 hlen_acc, by rw [hkeep_acc _ h1, h2]⟩
      have horig_len : (purePcLines origAxioms origNext).length =
          (purePcLines origAxioms origPrefix).length + 1 := by
        dsimp only [origNext]
        rw [purePcLines_append_singleton, List.length_append, List.length_singleton]
      have hmapLen' : map'.length = (purePcLines origAxioms origNext).length := by
        rw [List.length_append, List.length_singleton, hmapLen, horig_len]
      have hmapSpec' : ∀ i : Nat, i < (purePcLines origAxioms origNext).length →
          map'.getD i zeroIdx < acc'.length ∧
          (purePcLines axioms acc').getD (map'.getD i zeroIdx) 0 =
            (purePcLines origAxioms origNext).getD i 0 := by
        intro i hi
        rw [horig_len] at hi
        by_cases hi_old : i < (purePcLines origAxioms origPrefix).length
        · have hi_map : i < lineMap.length := by rw [hmapLen]; exact hi_old
          have hget_map : map'.getD i zeroIdx = lineMap.getD i zeroIdx := by
            dsimp only [map']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_map,
              ← List.getD_eq_getElem?_getD]
          have hget_orig : (purePcLines origAxioms origNext).getD i 0 =
              (purePcLines origAxioms origPrefix).getD i 0 := by
            dsimp only [origNext]
            rw [purePcLines_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hi_old, ← List.getD_eq_getElem?_getD]
          obtain ⟨h1, h2⟩ := hmapSpec i hi_old
          rw [hget_map, hget_orig]
          exact ⟨lt_trans h1 hlen_acc, by rw [hkeep_acc _ h1, h2]⟩
        · have hi_eq : i = (purePcLines origAxioms origPrefix).length := by omega
          subst hi_eq
          have hget_map : map'.getD (purePcLines origAxioms origPrefix).length zeroIdx = acc.length := by
            dsimp only [map']
            rw [List.getD_eq_getElem?_getD, ← hmapLen,
              List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          have hget_acc' : (purePcLines axioms acc').getD acc.length 0 = q := by
            dsimp only [acc']
            rw [purePcLines_append_singleton]
            have hlen := purePcLines_length_eq axioms acc
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
              Nat.sub_self, heval_match]
            rfl
          have hget_orig' :
              (purePcLines origAxioms origNext).getD (purePcLines origAxioms origPrefix).length 0 =
                q := by
            dsimp only [origNext]
            rw [purePcLines_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          rw [hget_map, hget_acc', hget_orig']
          exact ⟨hlen_acc, rfl⟩
      obtain ⟨⟨ex, hex⟩, h2, h3, h4⟩ :=
        ih acc' map' origNext hs' hzIdx' hzVal' haxBound' hmapLen' hmapSpec' hrestDeg
      dsimp only [acc', map'] at hex h2 h3 h4
      exact ⟨⟨newStep :: ex, by rw [hex, List.append_assoc, List.singleton_append]⟩,
        h2, h3, h4⟩

/-- Re-indexing `PurePCDerives` steps: composing `hG : ∀ j, PurePCDerives F axioms G[j]` with
`π : PurePCDerives F G target` yields `PurePCDerives F axioms target` of degree at most
`max D₁ D₂`. -/
theorem purePCDerives_compose {F : Type} [Field F] {n : Nat}
    {axioms G : List (MvPolynomial (Fin n) F)} {target : MvPolynomial (Fin n) F}
    {D₁ D₂ : Nat}
    (hG : ∀ j : Fin G.length, ∃ δ : PurePCDerives F axioms G[j.val], δ.deg ≤ D₁)
    (π : PurePCDerives F G target) (hπ : π.deg ≤ D₂) :
    ∃ δ : PurePCDerives F axioms target, δ.deg ≤ max D₁ D₂ := by
  let D := max D₁ D₂
  have hfold_deg : ∀ {A : List (MvPolynomial (Fin n) F)} {t : MvPolynomial (Fin n) F}
      (δ : PurePCDerives F A t) {B : Nat}, δ.deg ≤ B →
      ∀ p ∈ purePcLines A δ.steps, polyDeg p ≤ B := by
    intro A t δ B hB p hp
    have hmem : polyDeg p ∈ (purePcLines A δ.steps).map polyDeg := List.mem_map_of_mem hp
    exact le_trans (foldl_max_ge_elem _ 0 (polyDeg p) hmem) hB
  have hbuild : ∀ (k : Nat) (hk : k ≤ G.length),
      ∃ (acc : List (PurePCStep F n)) (slots : List Nat),
        pureStepDegBound axioms acc D ∧
        0 < acc.length ∧
        (purePcLines axioms acc).getD 0 0 = 0 ∧
        slots.length = k ∧
        ∀ m : Nat, (hm : m < k) →
          slots.getD m 0 < acc.length ∧
          (purePcLines axioms acc).getD (slots.getD m 0) 0 = G[m]'(lt_of_lt_of_le hm hk) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨[.lincomb 0 0 0 0], [], ?_, by simp, ?_, rfl, fun m hm => nomatch hm⟩
        · intro p hp
          simp only [purePcLines, purePcLinesAux, List.nil_append, List.mem_singleton] at hp
          subst hp
          simp [purePcEvalStep, polyDeg]
        · simp [purePcLines, purePcLinesAux, purePcEvalStep]
    | succ k ih =>
        obtain ⟨acc0, slots0, hs0, hz0, hzVal0, hlen0, hspec0⟩ := ih (Nat.le_of_lt hk)
        obtain ⟨δ, hδ_deg⟩ := hG ⟨k, hk⟩
        have hrest_deg : ∀ p ∈ purePcLines axioms ([] ++ δ.steps), polyDeg p ≤ D :=
          fun p hp => le_trans (hfold_deg δ hδ_deg p (by simpa using hp)) (le_max_left _ _)
        obtain ⟨⟨ex, hex⟩, hs1, hmapLen1, hmapSpec1⟩ :=
          replayDirectSteps_spec axioms D acc0 [] [] δ.steps hs0 hz0 hzVal0
            (by simp [purePcLines, purePcLinesAux]) (fun _ hi => by simp [purePcLines, purePcLinesAux] at hi)
            hrest_deg
        let res := replayDirectSteps acc0 [] δ.steps
        have hlen_gt : 0 < (purePcLines axioms δ.steps).length := by
          cases hlast : purePcLines axioms δ.steps with
          | nil => have h1 := δ.last_target; rw [hlast] at h1; cases h1
          | cons _ _ => simp
        have hlastIdx_lt : (purePcLines axioms δ.steps).length - 1 <
            (purePcLines axioms ([] ++ δ.steps)).length := by
          simpa using Nat.sub_lt hlen_gt Nat.zero_lt_one
        let newSlot := res.2.getD ((purePcLines axioms δ.steps).length - 1) 0
        have hslot_spec := hmapSpec1 ((purePcLines axioms δ.steps).length - 1) hlastIdx_lt
        have hlast_val : (purePcLines axioms δ.steps).getD
            ((purePcLines axioms δ.steps).length - 1) 0 = G[k]'hk := by
          have h := List.getLast?_eq_getElem? (l := purePcLines axioms δ.steps)
          rw [δ.last_target] at h
          rw [List.getD_eq_getElem?_getD, ← h]
          rfl
        have hkeep0 : ∀ m < acc0.length,
            (purePcLines axioms res.1).getD m 0 = (purePcLines axioms acc0).getD m 0 := by
          intro m hm
          dsimp only [purePcLines]
          rw [show res.1 = acc0 ++ ex from hex, purePcLinesAux_append]
          have hm' : m < (purePcLinesAux axioms [] acc0).length := by
            rw [purePcLinesAux_length, List.length_nil, zero_add]; exact hm
          exact purePcLinesAux_getD_lt _ _ _ m hm'
        refine ⟨res.1, slots0 ++ [newSlot], hs1, lt_of_lt_of_le hz0 (by rw [hex]; simp),
          by rw [hkeep0 0 hz0, hzVal0], by simp [hlen0], fun m hm => ?_⟩
        by_cases hmk : m < k
        · obtain ⟨h1, h2⟩ := hspec0 m hmk
          have hget : (slots0 ++ [newSlot]).getD m 0 = slots0.getD m 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          rw [hget]
          exact ⟨lt_of_lt_of_le h1 (by rw [hex]; simp), by rw [hkeep0 _ h1, h2]⟩
        · have hmeq : m = k := by omega
          subst hmeq
          have hget : (slots0 ++ [newSlot]).getD m 0 = newSlot := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen0,
              Nat.sub_self]
            rfl
          rw [hget]
          refine ⟨hslot_spec.1, ?_⟩
          dsimp only [newSlot, res]
          exact hslot_spec.2.trans hlast_val
  obtain ⟨accBase, slots, hsBase, hzBase, hzValBase, hlenSlots, hspecSlots⟩ :=
    hbuild G.length (le_refl _)
  have haxBound : ∀ j : Fin G.length,
      (slots[j.val]'(by rw [hlenSlots]; exact j.isLt)) < accBase.length ∧
      (purePcLines axioms accBase).getD
        (slots[j.val]'(by rw [hlenSlots]; exact j.isLt)) 0 = G[j.val] := by
    intro j
    have hj_lt : j.val < slots.length := by rw [hlenSlots]; exact j.isLt
    have hget : slots[j.val] = slots.getD j.val 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    rw [hget]
    exact hspecSlots j.val j.isLt
  have hpiDeg : ∀ p ∈ purePcLines G ([] ++ π.steps), polyDeg p ≤ D :=
    fun p hp => le_trans (hfold_deg π hπ p (by simpa using hp)) (le_max_right _ _)
  obtain ⟨_, hsFinal, _, hmapSpecFinal⟩ :=
    replayPureSteps_spec axioms G D slots 0 hlenSlots accBase [] [] π.steps
      hsBase hzBase hzValBase haxBound
      (by simp [purePcLines, purePcLinesAux]) (fun _ hi => by simp [purePcLines, purePcLinesAux] at hi)
      hpiDeg
  let resFinal := replayPureSteps axioms slots 0 accBase [] π.steps
  have hlen_pi : 0 < (purePcLines G π.steps).length := by
    cases hlast : purePcLines G π.steps with
    | nil => have h1 := π.last_target; rw [hlast] at h1; cases h1
    | cons _ _ => simp
  have hlastIdx_pi : (purePcLines G π.steps).length - 1 <
      (purePcLines G ([] ++ π.steps)).length := by
    simpa using Nat.sub_lt hlen_pi Nat.zero_lt_one
  let outSlot := resFinal.2.getD ((purePcLines G π.steps).length - 1) 0
  have hout_spec := hmapSpecFinal ((purePcLines G π.steps).length - 1) hlastIdx_pi
  have hlast_pi_val : (purePcLines G π.steps).getD ((purePcLines G π.steps).length - 1) 0 = target := by
    have h := List.getLast?_eq_getElem? (l := purePcLines G π.steps)
    rw [π.last_target] at h
    rw [List.getD_eq_getElem?_getD, ← h]
    rfl
  let finalSteps := resFinal.1 ++ [.lincomb 1 outSlot 0 0]
  have heval_final : purePcEvalStep axioms (purePcLines axioms resFinal.1) (.lincomb 1 outSlot 0 0) = target := by
    dsimp only [purePcEvalStep]
    rw [show (purePcLines axioms resFinal.1).getD outSlot 0 = target by
      dsimp only [outSlot, resFinal]
      exact hout_spec.2.trans hlast_pi_val]
    simp
  have hsOut : pureStepDegBound axioms finalSteps D :=
    pureStepDegBound_append hsFinal (.lincomb 1 outSlot 0 0)
      (by rw [heval_final]; exact hpiDeg target (List.mem_of_getLast? (by simpa using π.last_target)))
  have hlastOut : (purePcLines axioms finalSteps).getLast? = some target := by
    rw [purePcLines_append_singleton, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [heval_final]
  refine ⟨⟨finalSteps, hlastOut⟩, ?_⟩
  dsimp only [PurePCDerives.deg]
  exact foldl_max_nat_le _ 0 _ (Nat.zero_le _) fun _ hd =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hd
    hpe ▸ hsOut p hp

/-- Every member of `Ideal.span {g | g ∈ G}` admits a bounded monomial representation
`PolyRep G M f` for some exponent bound `M`. -/
theorem exists_polyRep_of_mem_idealSpan {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f : MvPolynomial (Fin n) F}
    (hf : f ∈ Ideal.span {g | g ∈ G}) :
    ∃ M : Fin n →₀ Nat, PolyRep G M f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      by_cases hx0 : x = 0
      · subst hx0; exact ⟨0, polyRep_zero G 0⟩
      · exact ⟨LM x, polyRep_of_mem hx hx0⟩
  | zero => exact ⟨0, polyRep_zero G 0⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨M₁, h1⟩ := ihx
      obtain ⟨M₂, h2⟩ := ihy
      by_cases hcmp : grLexLe M₁ M₂
      · exact ⟨M₂, polyRep_add (polyRep_mono_bound h1 hcmp) h2⟩
      · exact ⟨M₁, polyRep_add h1 (polyRep_mono_bound h2 (le_of_not_ge hcmp))⟩
  | smul r x _ ihx =>
      obtain ⟨M, hr⟩ := ihx
      change ∃ M', PolyRep G M' (r * x)
      have hex : ∃ M', PolyRep G M' ((∑ μ ∈ r.support, MvPolynomial.monomial μ (r.coeff μ)) * x) := by
        rw [Finset.sum_mul]
        induction r.support using Finset.induction_on with
        | empty => exact ⟨0, by simp [polyRep_zero]⟩
        | @insert μ S hμ ihs =>
            rw [Finset.sum_insert hμ]
            obtain ⟨M₁, hS⟩ := ihs
            let t1 := polyRep_mul_monomial μ (r.coeff μ) hr
            by_cases hcmp : grLexLe (μ + M) M₁
            · exact ⟨M₁, polyRep_add (polyRep_mono_bound t1 hcmp) hS⟩
            · exact ⟨μ + M, polyRep_add t1 (polyRep_mono_bound hS (le_of_not_ge hcmp))⟩
      simpa only [← r.as_sum] using hex

/-- Exact Dubé doubly-exponential rational bound formula `2 * (d^2 / 2 + d) ^ (2 ^ (n - 1))`. -/
def dubeBoundRat (n d : Nat) : Rat :=
  2 * (((d : Rat) ^ 2 / 2 + (d : Rat)) ^ (2 ^ (n - 1)))

/-- Natural-number upper bound enveloping Dubé's formula: `2 * (d^2 + 2 * d) ^ (2 ^ (n - 1))`. -/
def dubeBoundNat (n d : Nat) : Nat :=
  2 * ((d ^ 2 + 2 * d) ^ (2 ^ (n - 1)))

/-- Exact embedding comparison: `dubeBoundRat n d ≤ (dubeBoundNat n d : Rat)` for all `n, d`. -/
theorem dubeBoundRat_le_dubeBoundNat (n d : Nat) :
    dubeBoundRat n d ≤ (dubeBoundNat n d : Rat) := by
  dsimp only [dubeBoundRat, dubeBoundNat]
  push_cast
  have hle : (d : Rat) ^ 2 / 2 + (d : Rat) ≤ (d : Rat) ^ 2 + 2 * (d : Rat) := by
    have hd0 : (0 : Rat) ≤ (d : Rat) := Nat.cast_nonneg d
    have hsq : (0 : Rat) ≤ (d : Rat) ^ 2 := sq_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hle _) (by norm_num)

/-- Nonnegativity of `dubeBoundRat n d` for all `n, d`. -/
theorem dubeBoundRat_nonneg (n d : Nat) : 0 ≤ dubeBoundRat n d := by
  dsimp only [dubeBoundRat]
  have hd0 : (0 : Rat) ≤ (d : Rat) := Nat.cast_nonneg d
  have hsq : (0 : Rat) ≤ (d : Rat) ^ 2 := sq_nonneg _
  exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)

/-- Exact Dubé quadratic doubling identity `(dubeBoundRat k d) ^ 2 / 2 = dubeBoundRat (k + 1) d` for `k ≥ 1`. -/
theorem dubeBoundRat_step (k d : Nat) (hk : 1 ≤ k) :
    (dubeBoundRat k d) ^ 2 / 2 = dubeBoundRat (k + 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  dsimp only [dubeBoundRat]
  have heq1 : m + 1 - 1 = m := by omega
  have heq2 : m + 1 + 1 - 1 = m + 1 := by omega
  rw [heq1, heq2, mul_pow,
    show (2 : Rat) ^ 2 * (((d : Rat) ^ 2 / 2 + d) ^ 2 ^ m) ^ 2 / 2 =
      2 * (((d : Rat) ^ 2 / 2 + d) ^ 2 ^ m) ^ 2 by ring,
    ← pow_mul, ← pow_succ]

/-- Lower comparison: `d ≤ dubeBoundRat n d` whenever `n ≥ 1` and `d ≥ 0`. -/
theorem nat_le_dubeBoundRat {n d : Nat} (_hn : 1 ≤ n) :
    (d : Rat) ≤ dubeBoundRat n d := by
  dsimp only [dubeBoundRat]
  have hd0 : (0 : Rat) ≤ (d : Rat) := Nat.cast_nonneg d
  have hsq : (0 : Rat) ≤ (d : Rat) ^ 2 := sq_nonneg _
  by_cases hd0_eq : d = 0
  · subst hd0_eq; simp
  · have hd1 : (1 : Rat) ≤ (d : Rat) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0_eq)
    have hm1 : (1 : Rat) ≤ (d : Rat) ^ 2 / 2 + d := by nlinarith
    have hpow_ge : (d : Rat) ^ 2 / 2 + d ≤ ((d : Rat) ^ 2 / 2 + d) ^ (2 ^ (n - 1)) :=
      le_self_pow₀ hm1 (Nat.pos_iff_ne_zero.mp Nat.one_le_two_pow)
    linarith

/-- **Closed-Form Dubé Recurrence Theorem:** Any sequence `b : Nat → Rat` satisfying
`b 1 ≤ 2 * (d^2 / 2 + d)` and the quadratic Macaulay-cone recurrence `b (k + 1) ≤ (b k)^2 / 2`
for `k ≥ 1` obeys `b n ≤ 2 * (d^2 / 2 + d) ^ (2 ^ (n - 1))` (`dubeBoundRat n d`) for all `n ≥ 1`. -/
theorem dube_recurrence_closed_form (d : Nat) (b : Nat → Rat)
    (hb0 : ∀ k, 1 ≤ k → 0 ≤ b k)
    (hbase : b 1 ≤ 2 * (((d : Rat) ^ 2 / 2 + (d : Rat))))
    (hstep : ∀ k : Nat, 1 ≤ k → b (k + 1) ≤ (b k) ^ 2 / 2) :
    ∀ n : Nat, 1 ≤ n → b n ≤ dubeBoundRat n d := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa [dubeBoundRat] using hbase
  | succ m ih =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hrec := hstep (m + 1) hk1
      have hprev := ih hk1
      have h0 : 0 ≤ b (m + 1) := hb0 (m + 1) hk1
      have hsq : (b (m + 1)) ^ 2 ≤ (dubeBoundRat (m + 1) d) ^ 2 :=
        pow_le_pow_left₀ h0 hprev 2
      have hdiv : (b (m + 1)) ^ 2 / 2 ≤ (dubeBoundRat (m + 1) d) ^ 2 / 2 := by linarith
      have hid : (dubeBoundRat (m + 1) d) ^ 2 / 2 = dubeBoundRat (m + 2) d := by
        dsimp only [dubeBoundRat]
        have heq1 : m + 1 - 1 = m := by omega
        have heq2 : m + 2 - 1 = m + 1 := by omega
        rw [heq1, heq2, mul_pow, show (2 : Rat) ^ 2 * (((d : Rat) ^ 2 / 2 + d) ^ 2 ^ m) ^ 2 / 2 =
            2 * (((d : Rat) ^ 2 / 2 + d) ^ 2 ^ m) ^ 2 by ring]
        rw [← pow_mul, ← pow_succ]
      exact le_trans hrec (by rw [← hid]; exact hdiv)

/-- Predicate asserting that `G` is a `grLex` Gröbner basis of `Ideal.span axioms` with every
basis polynomial of degree at most `D`. -/
def HasGrLexGroebnerBasis (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (axioms G : List (MvPolynomial (Fin n) F)) (D : Nat) : Prop :=
  (∀ g ∈ G, g ∈ Ideal.span {a | a ∈ axioms} ∧ polyDeg g ≤ D) ∧
  Ideal.span {g | g ∈ G} = Ideal.span {a | a ∈ axioms} ∧
  (∀ f : MvPolynomial (Fin n) F, f ∈ Ideal.span {a | a ∈ axioms} →
    headNormalForm G f = 0 ∧ normalForm G f = 0)

/-- Any `grLex` Gröbner basis `G` whose elements derive in `PurePCDerives F axioms` at degree
`≤ D_G` yields `PurePCDerives F axioms target` proofs of degree `≤ max D_G (polyDeg target)` for
every member `target ∈ Ideal.span axioms`. -/
theorem purePC_of_groebnerBasis_dube {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {axioms G : List (MvPolynomial (Fin n) F)} {D D_G : Nat}
    (hgb : HasGrLexGroebnerBasis F axioms G D)
    (hder : ∀ j : Fin G.length, ∃ δ : PurePCDerives F axioms G[j.val], δ.deg ≤ D_G)
    {target : MvPolynomial (Fin n) F} (ht : target ∈ Ideal.span {a | a ∈ axioms}) :
    ∃ δ : PurePCDerives F axioms target, δ.deg ≤ max D_G (polyDeg target) := by
  obtain ⟨c, hc⟩ := groebner_membership_of_headNormalForm_zero (hgb.2.2 target ht).1
  obtain ⟨π, hπ⟩ := purePCDerives_of_pureIMPCertificate c
  exact purePCDerives_compose hder π (le_trans hπ hc)

/-- **Unconditional Univariate (`n = 1`) Dubé Gröbner & Ideal Membership Bound:**
Over EVERY `[Field F]`, every univariate ideal generated in degree `≤ d` admits a singleton (or
empty) `grLex` Gröbner basis `G` of degree `≤ d` (`(polyDeg g : Rat) ≤ dubeBoundRat 1 d`), and
every `target ∈ Ideal.span axioms` has `PureIMPCertificate F G target` of degree `≤ polyDeg target`. -/
theorem dube_bound_unconditional_n1 {F : Type} [Field F] [DecidableEq F]
    (axioms : List (MvPolynomial (Fin 1) F)) (d : Nat)
    (hax : ∀ a ∈ axioms, polyDeg a ≤ d) :
    ∃ G : List (MvPolynomial (Fin 1) F),
      HasGrLexGroebnerBasis F axioms G d ∧
      (∀ g ∈ G, (polyDeg g : Rat) ≤ dubeBoundRat 1 d) ∧
      (∀ target : MvPolynomial (Fin 1) F, target ∈ Ideal.span {a | a ∈ axioms} →
        ∃ c : PureIMPCertificate F G target, c.deg ≤ polyDeg target) := by
  let I := Ideal.span {a : MvPolynomial (Fin 1) F | a ∈ axioms}
  by_cases hzero : ∀ a ∈ axioms, a = 0
  · have hI0 : I = ⊥ := Ideal.span_eq_bot.mpr hzero
    refine ⟨[], ?_⟩
    constructor
    · exact And.intro (fun _ h => nomatch h) (And.intro (by simpa [I] using hI0.symm) fun f hf => by
        change f ∈ I at hf
        rw [hI0, Ideal.mem_bot] at hf; subst hf
        exact ⟨headNormalForm_zero [], normalForm_eq_zero_of_headNormalForm_eq_zero (headNormalForm_zero [])⟩)
    · constructor
      · exact fun _ h => nomatch h
      · intro target ht
        change target ∈ I at ht
        rw [hI0, Ideal.mem_bot] at ht; subst ht
        exact ⟨⟨[], rfl, by simp⟩, by simp [PureIMPCertificate.deg]⟩
  · push Not at hzero
    obtain ⟨a₀, ha₀_mem, ha₀_nz⟩ := hzero
    let S : Set (MvPolynomial (Fin 1) F) := {g | g ∈ I ∧ g ≠ 0}
    have hS_ne : S.Nonempty := ⟨a₀, Ideal.subset_span ha₀_mem, ha₀_nz⟩
    let g_min := WellFounded.min (InvImage.wf polyDeg wellFounded_lt) S hS_ne
    have hmin_mem : g_min ∈ S := WellFounded.min_mem (InvImage.wf polyDeg wellFounded_lt) S hS_ne
    have hg_mem : g_min ∈ I := hmin_mem.1
    have hg_nz : g_min ≠ 0 := hmin_mem.2
    have hg_min : ∀ y ∈ S, ¬ polyDeg y < polyDeg g_min := fun _ hy =>
      WellFounded.not_lt_min (InvImage.wf polyDeg wellFounded_lt) S hy
    have hg_deg : polyDeg g_min ≤ d := by
      have hle : ¬ polyDeg a₀ < polyDeg g_min :=
        fun hlt => hg_min a₀ ⟨Ideal.subset_span ha₀_mem, ha₀_nz⟩ hlt
      exact le_trans (Nat.le_of_not_lt hle) (hax a₀ ha₀_mem)
    have hn1_le : ∀ p q : MvPolynomial (Fin 1) F,
        polyDeg q ≤ polyDeg p → LM q ≤ LM p := by
      intro p q hdeg i
      fin_cases i
      have hp : (LM p) 0 = polyDeg p := by
        rw [← monoDeg_LM_eq_polyDeg p, monoDeg_eq_sum]; simp
      have hq : (LM q) 0 = polyDeg q := by
        rw [← monoDeg_LM_eq_polyDeg q, monoDeg_eq_sum]; simp
      change (LM q) (0 : Fin 1) ≤ (LM p) (0 : Fin 1)
      omega
    have hreduce_all : ∀ f : MvPolynomial (Fin 1) F, f ∈ I →
        headNormalForm [g_min] f = 0 ∧ normalForm [g_min] f = 0 := by
      intro f hf
      have hhead : headNormalForm [g_min] f = 0 := by
        by_contra hnz
        have hr_mem : headNormalForm [g_min] f ∈ I := by
          have hsub := headNormalForm_sub_mem_ideal [g_min] f
          have hspan_le : Ideal.span {g | g ∈ ([g_min] : List (MvPolynomial (Fin 1) F))} ≤ I := by
            rw [Ideal.span_le]
            intro g hg
            dsimp at hg
            rw [List.mem_singleton] at hg
            subst hg; exact hg_mem
          have h1 := Ideal.sub_mem I hf (hspan_le hsub)
          simpa using h1
        have hirred := headNormalForm_irreducible (G := [g_min]) (f := f) hnz g_min
          List.mem_cons_self hg_nz
        have hlt_deg : polyDeg (headNormalForm [g_min] f) < polyDeg g_min := by
          by_contra hge
          exact hirred (hn1_le _ _ (Nat.le_of_not_lt hge))
        exact hg_min (headNormalForm [g_min] f) ⟨hr_mem, hnz⟩ hlt_deg
      exact ⟨hhead, normalForm_eq_zero_of_headNormalForm_eq_zero hhead⟩
    have hspan_eq : Ideal.span {g | g ∈ ([g_min] : List (MvPolynomial (Fin 1) F))} = I := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro g hg
        dsimp at hg
        rw [List.mem_singleton] at hg
        subst hg; exact hg_mem
      · rw [Ideal.span_le]
        intro a ha
        have h0 := (hreduce_all a (Ideal.subset_span ha)).2
        have hsub := normalForm_sub_mem_ideal [g_min] a
        rwa [h0, sub_zero] at hsub
    refine ⟨[g_min], ⟨fun g hg => ?_, hspan_eq, hreduce_all⟩, fun g hg => ?_, fun target ht => ?_⟩
    · rw [List.mem_singleton] at hg; subst hg; exact ⟨hg_mem, hg_deg⟩
    · rw [List.mem_singleton] at hg; subst hg
      exact le_trans (by exact_mod_cast hg_deg) (nat_le_dubeBoundRat (n := 1) (d := d) (le_refl _))
    · exact groebner_membership_of_headNormalForm_zero (hreduce_all target ht).1

/-- **Unconditional Monomial-Ideal Dubé Bound:** Every ideal generated by monomials of degree
at most `d` over `[Field F]` (`n ≥ 1`) is already a `grLex` Gröbner basis of degree
`≤ d ≤ dubeBoundRat n d`, and every member admits both `PureIMPCertificate` and `PurePCDerives`
of degree `≤ polyDeg target`. -/
theorem dube_bound_unconditional_monomial {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (hn : 1 ≤ n) (axioms : List (MvPolynomial (Fin n) F)) (d : Nat)
    (hax_deg : ∀ a ∈ axioms, polyDeg a ≤ d)
    (hax_mono : ∀ a ∈ axioms, ∃ (μ : Fin n →₀ Nat) (c : F), a = MvPolynomial.monomial μ c) :
    HasGrLexGroebnerBasis F axioms axioms d ∧
    (∀ a ∈ axioms, (polyDeg a : Rat) ≤ dubeBoundRat n d) ∧
    (∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
      (∃ c : PureIMPCertificate F axioms target, c.deg ≤ polyDeg target) ∧
      (∃ δ : PurePCDerives F axioms target, δ.deg ≤ polyDeg target)) := by
  have hclosed : ∀ D : Nat, IsDegSPolyClosed D axioms := by
    intro D g₁ hg₁ g₂ hg₂ h1_nz h2_nz _
    obtain ⟨μ₁, c₁, rfl⟩ := hax_mono g₁ hg₁
    obtain ⟨μ₂, c₂, rfl⟩ := hax_mono g₂ hg₂
    have hc1 : c₁ ≠ 0 := by intro h0; subst h0; exact h1_nz (by simp)
    have hc2 : c₂ ≠ 0 := by intro h0; subst h0; exact h2_nz (by simp)
    have hsp0 : sPoly (MvPolynomial.monomial μ₁ c₁) (MvPolynomial.monomial μ₂ c₂) = 0 := by
      dsimp only [sPoly]
      simp only [h1_nz, h2_nz, or_self, ↓reduceIte, LM_monomial _ hc1, LM_monomial _ hc2,
        LC_monomial, MvPolynomial.monomial_mul_monomial, inv_mul_cancel₀ hc1, inv_mul_cancel₀ hc2]
      have hadd1 : (monoLCM μ₁ μ₂ - μ₁) + μ₁ = monoLCM μ₁ μ₂ :=
        monoDivides_tsub_add (monoDivides_lcm_left μ₁ μ₂)
      have hadd2 : (monoLCM μ₁ μ₂ - μ₂) + μ₂ = monoLCM μ₁ μ₂ :=
        monoDivides_tsub_add (monoDivides_lcm_right μ₁ μ₂)
      rw [hadd1, hadd2, sub_self]
    rw [hsp0, headNormalForm_zero]
  have hred : ∀ f : MvPolynomial (Fin n) F, f ∈ Ideal.span {a | a ∈ axioms} →
      headNormalForm axioms f = 0 ∧ normalForm axioms f = 0 := by
    intro f hf
    obtain ⟨M, hrep⟩ := exists_polyRep_of_mem_idealSpan hf
    exact degreeBounded_buchberger_criterion (hclosed (monoDeg M)) M (le_refl _) f hrep
  refine ⟨⟨fun a ha => ⟨Ideal.subset_span ha, hax_deg a ha⟩, rfl, hred⟩,
    fun a ha => le_trans (by exact_mod_cast hax_deg a ha) (nat_le_dubeBoundRat hn),
    fun target ht => ?_⟩
  obtain ⟨c, hc⟩ := groebner_membership_of_headNormalForm_zero (hred target ht).1
  obtain ⟨δ, hδ⟩ := purePCDerives_of_pureIMPCertificate c
  exact ⟨⟨c, hc⟩, ⟨δ, le_trans hδ hc⟩⟩

-- Private descending linear-basis reducer and its specification helpers.
private noncomputable def linearRedAux {F : Type} [Field F] {n : Nat}
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  match gs with
  | [] => q
  | g :: rest => linearRedAux rest (q - (q.coeff (LM g) / LC g) • g)

private theorem linearRedAux_mem {F : Type} [Field F] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) F))
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F)
    (hgs : ∀ g ∈ gs, g ∈ I) (hq : q ∈ I) : linearRedAux gs q ∈ I := by
  induction gs generalizing q with
  | nil => exact hq
  | cons g rest ih =>
      rw [linearRedAux]
      apply ih _ (fun h hh => hgs h (List.mem_cons_of_mem g hh))
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.sub_mem I hq (Ideal.mul_mem_left I _ (hgs g List.mem_cons_self))

private theorem linearRedAux_deg {F : Type} [Field F] {n : Nat}
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F)
    (hgs : ∀ g ∈ gs, polyDeg g ≤ 1) (hq : polyDeg q ≤ 1) :
    polyDeg (linearRedAux gs q) ≤ 1 := by
  induction gs generalizing q with
  | nil => exact hq
  | cons g rest ih =>
      apply ih _ (fun h hh => hgs h (List.mem_cons_of_mem g hh))
      have hsmul : polyDeg ((q.coeff (LM g) / LC g) • g) ≤ 1 := by
        rw [MvPolynomial.smul_eq_C_mul]
        exact le_trans (MvPolynomial.totalDegree_mul _ _)
          (by simpa [polyDeg] using hgs g List.mem_cons_self)
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      change max (polyDeg q) (polyDeg (-((q.coeff (LM g) / LC g) • g))) ≤ 1
      rw [polyDeg_neg]
      exact max_le hq hsmul

private theorem linearRedAux_coeff_top {F : Type} [Field F] {n : Nat}
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F) (μ : Fin n →₀ Nat)
    (hlt : ∀ g ∈ gs, grLexLt (LM g) μ) :
    (linearRedAux gs q).coeff μ = q.coeff μ := by
  induction gs generalizing q with
  | nil => rfl
  | cons g rest ih =>
      rw [linearRedAux, ih _ (fun h hh => hlt h (List.mem_cons_of_mem g hh))]
      have hzero : g.coeff μ = 0 := by
        by_contra hnz
        exact not_lt_of_ge (grLexLe_LM_of_mem_support (MvPolynomial.mem_support_iff.mpr hnz))
          (hlt g List.mem_cons_self)
      simp [hzero]

private theorem linearRedAux_coeff_kill {F : Type} [Field F] {n : Nat}
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F)
    (hpair : gs.Pairwise (fun g₁ g₂ => grLexLt (LM g₂) (LM g₁)))
    (hnz : ∀ g ∈ gs, g ≠ 0) :
    ∀ g ∈ gs, (linearRedAux gs q).coeff (LM g) = 0 := by
  induction gs generalizing q with
  | nil => intro g hg; cases hg
  | cons g₀ rest ih =>
      intro g hg
      rcases List.pairwise_cons.mp hpair with ⟨hgt, hpair_rest⟩
      let q₁ := q - (q.coeff (LM g₀) / LC g₀) • g₀
      have hq₁_kill : q₁.coeff (LM g₀) = 0 := by
        dsimp only [q₁]
        have hlc : LC g₀ ≠ 0 := (LC_ne_zero_iff g₀).mpr (hnz g₀ List.mem_cons_self)
        have hcf : g₀.coeff (LM g₀) = LC g₀ := rfl
        simp [hcf, div_mul_cancel₀ _ hlc]
      rcases List.mem_cons.mp hg with rfl | hg_rest
      · rw [linearRedAux, linearRedAux_coeff_top rest q₁ (LM g) (fun h hh => hgt h hh), hq₁_kill]
      · exact ih q₁ hpair_rest (fun h hh => hnz h (List.mem_cons_of_mem g₀ hh)) g hg_rest

private theorem linearRedAux_supp {F : Type} [Field F] {n : Nat}
    (gs : List (MvPolynomial (Fin n) F)) (q : MvPolynomial (Fin n) F) (M : Fin n →₀ Nat)
    (hltg : ∀ g ∈ gs, grLexLt (LM g) M)
    (hq : ∀ μ ∈ q.support, grLexLe μ M) :
    ∀ μ ∈ (linearRedAux gs q).support, grLexLe μ M := by
  induction gs generalizing q with
  | nil => exact hq
  | cons g rest ih =>
      apply ih _ (fun h hh => hltg h (List.mem_cons_of_mem g hh))
      intro ν hν
      have hν_ne : (q - (q.coeff (LM g) / LC g) • g).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
      by_cases hνq : q.coeff ν = 0
      · have hνg : g.coeff ν ≠ 0 := by
          intro h0; apply hν_ne; simp [hνq, h0]
        exact le_of_lt (lt_of_le_of_lt (grLexLe_LM_of_mem_support (MvPolynomial.mem_support_iff.mpr hνg))
          (hltg g List.mem_cons_self))
      · exact hq ν (MvPolynomial.mem_support_iff.mpr hνq)

/-- **Unconditional Linear-Ideal (`d ≤ 1`) Dubé Bound:** Over EVERY `[Field F]` and ANY `n ≥ 1`,
every ideal generated by linear polynomials of degree `≤ 1` admits a reduced `grLex` Gröbner basis
`G` of degree `≤ 1 ≤ dubeBoundRat n 1` (built by greedy pivot selection in ascending `grLex`
order, followed by Buchberger verification on non-pivot linear tails). -/
theorem dube_bound_unconditional_d1 {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (hn : 1 ≤ n) (axioms : List (MvPolynomial (Fin n) F))
    (hax : ∀ a ∈ axioms, polyDeg a ≤ 1) :
    ∃ G : List (MvPolynomial (Fin n) F),
      HasGrLexGroebnerBasis F axioms G 1 ∧
      (∀ g ∈ G, (polyDeg g : Rat) ≤ dubeBoundRat n 1) ∧
      (∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
        ∃ c : PureIMPCertificate F G target, c.deg ≤ polyDeg target) := by
  let I := Ideal.span {a : MvPolynomial (Fin n) F | a ∈ axioms}
  by_cases h1 : (1 : MvPolynomial (Fin n) F) ∈ I
  · have hclosed : ∀ D : Nat, IsDegSPolyClosed D [(1 : MvPolynomial (Fin n) F)] := by
      intro D g₁ hg₁ g₂ hg₂ _ _ _
      rw [List.mem_singleton] at hg₁ hg₂
      subst hg₁; subst hg₂
      have hs : sPoly (1 : MvPolynomial (Fin n) F) 1 = 0 := by simp [sPoly]
      rw [hs, headNormalForm_zero]
    have hspan_top : Ideal.span {g | g ∈ ([(1 : MvPolynomial (Fin n) F)] : List _)} = I := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro g hg
        dsimp at hg
        rw [List.mem_singleton] at hg; subst hg; exact h1
      · have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
        rw [htop]
        intro x _
        have hmul := Ideal.mul_mem_left _ x
          (Ideal.subset_span (by simp : (1 : MvPolynomial (Fin n) F) ∈ {g | g ∈ [(1 : MvPolynomial (Fin n) F)]}))
        rwa [mul_one] at hmul
    have hred : ∀ f : MvPolynomial (Fin n) F, f ∈ I →
        headNormalForm [1] f = 0 ∧ normalForm [1] f = 0 := by
      intro f hf
      rw [← hspan_top] at hf
      obtain ⟨M, hrep⟩ := exists_polyRep_of_mem_idealSpan hf
      exact degreeBounded_buchberger_criterion (hclosed (monoDeg M)) M (le_refl _) f hrep
    refine ⟨[1], ⟨fun g hg => ?_, hspan_top, hred⟩, fun g hg => ?_, fun target ht => ?_⟩
    · rw [List.mem_singleton] at hg; subst hg; exact ⟨h1, by simp [polyDeg]⟩
    · rw [List.mem_singleton] at hg; subst hg
      exact le_trans (by simp [polyDeg]) (nat_le_dubeBoundRat (n := n) (d := 1) hn)
    · exact groebner_membership_of_headNormalForm_zero (hred target ht).1
  · have hnoConst : ∀ c : F, (MvPolynomial.C c : MvPolynomial (Fin n) F) ∈ I → c = 0 := by
      intro c hc
      by_contra hcnz
      have hinv : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin n) F) * MvPolynomial.C c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hcnz, map_one]
      apply h1
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ hc
    have hdeg1_lm : ∀ p : MvPolynomial (Fin n) F, p ≠ 0 → polyDeg p ≤ 1 → p ∈ I →
        ∃ i : Fin n, LM p = Finsupp.single i 1 := by
      intro p hp_nz hp_deg hp_I
      by_cases hlm0 : LM p = 0
      · exfalso
        have hc_eq := eq_C_of_LM_eq_zero hlm0
        exact (LC_ne_zero_iff p).mpr hp_nz (hnoConst (LC p) (hc_eq ▸ hp_I))
      · have hmdeg : monoDeg (LM p) = 1 := by
          rw [monoDeg_LM_eq_polyDeg]
          have hpos : 0 < polyDeg p := by
            by_contra h0
            have hp0 : polyDeg p = 0 := by omega
            have hmd : monoDeg (LM p) = 0 := by rwa [monoDeg_LM_eq_polyDeg]
            have hlm_eq : LM p = 0 := by
              ext i
              have hs : ∑ j : Fin n, (LM p) j = 0 := by rwa [← monoDeg_eq_sum]
              exact Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
            exact hlm0 hlm_eq
          omega
        have hex : ∃ i : Fin n, (LM p) i ≠ 0 := by
          by_contra hnone
          push Not at hnone
          apply hlm0; ext i; exact hnone i
        obtain ⟨i, hi⟩ := hex
        have hsum1 : (∑ j : Fin n, (LM p) j) = 1 := by rwa [← monoDeg_eq_sum]
        have hi1 : (LM p) i = 1 := by
          have hle := Finset.single_le_sum (fun j _ => Nat.zero_le ((LM p) j)) (Finset.mem_univ i)
          omega
        refine ⟨i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simpa using hi1
        · have hj0 : (LM p) j = 0 := by
            by_contra hjnz
            have hsum_ge : (LM p) i + (LM p) j ≤ ∑ k : Fin n, (LM p) k :=
              Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                (Finset.mem_univ j) (Ne.symm hj)
            omega
          simp [Ne.symm hj, hj0]
    have hbuild : ∀ (k : Nat) (S : Finset (Fin n)), S.card = k →
        ∀ (G₀ : List (MvPolynomial (Fin n) F)),
        (∀ g ∈ G₀, g ∈ I ∧ g ≠ 0 ∧ LC g = 1 ∧ polyDeg g ≤ 1 ∧
          ∃ i : Fin n, i ∉ S ∧ LM g = Finsupp.single i 1) →
        G₀.Pairwise (fun g₁ g₂ => grLexLt (LM g₂) (LM g₁)) →
        (∀ g ∈ G₀, ∀ g' ∈ G₀, g' ≠ g → (g - GroebnerMonomialOrderCore.LT g).coeff (LM g') = 0) →
        (∀ i : Fin n, i ∉ S → (∃ p ∈ I, p ≠ 0 ∧ LM p = Finsupp.single i 1) →
          ∃ g ∈ G₀, LM g = Finsupp.single i 1) →
        (∀ g ∈ G₀, ∀ x ∈ S, grLexLt (LM g) (Finsupp.single x 1)) →
        ∃ G : List (MvPolynomial (Fin n) F),
          (∀ g ∈ G, g ∈ I ∧ g ≠ 0 ∧ LC g = 1 ∧ polyDeg g ≤ 1 ∧
            ∃ i : Fin n, LM g = Finsupp.single i 1) ∧
          (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → LM g₁ ≠ LM g₂) ∧
          (∀ g ∈ G, ∀ g' ∈ G, g' ≠ g → (g - GroebnerMonomialOrderCore.LT g).coeff (LM g') = 0) ∧
          (∀ i : Fin n, (∃ p ∈ I, p ≠ 0 ∧ LM p = Finsupp.single i 1) →
            ∃ g ∈ G, LM g = Finsupp.single i 1) := by
      intro k
      induction k with
      | zero =>
          intro S hcard G₀ hG₀ hpair htail hcov _
          have hS : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS
          refine ⟨G₀, fun g hg => ?_, ?_, htail, fun i hi => hcov i (Finset.notMem_empty i) hi⟩
          · obtain ⟨h1g, h2g, h3g, h4g, i, _, h6g⟩ := hG₀ g hg
            exact ⟨h1g, h2g, h3g, h4g, i, h6g⟩
          · intro g₁ hg₁ g₂ hg₂ hne
            rcases List.pairwise_iff_getElem.mp hpair with hpw
            obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hg₁
            obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hg₂
            rcases lt_or_gt_of_ne (fun h : i₁ = i₂ => hne (by subst h; rfl)) with hlt | hgt
            · intro heq_lm; exact grLexLt_irrefl (LM G₀[i₁]) (by simpa [heq_lm] using hpw i₁ i₂ hi₁ hi₂ hlt)
            · intro heq_lm; exact grLexLt_irrefl (LM G₀[i₁]) (by simpa [heq_lm] using hpw i₂ i₁ hi₂ hi₁ hgt)
      | succ k ih =>
          intro S hcard G₀ hG₀ hpair htail hcov hord
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hx_mem, hx_min⟩ :=
            S.exists_min_image (fun i => (grLex n).toSyn (Finsupp.single i 1)) hS_ne
          let S' := S.erase x
          have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hx_mem, hcard]; simp
          have hx_lt_rest : ∀ y ∈ S', grLexLt (Finsupp.single x 1) (Finsupp.single y 1) := by
            intro y hy
            have hy_mem := (Finset.mem_erase.mp hy).2
            have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
            refine lt_of_le_of_ne (hx_min y hy_mem) ?_
            intro heq
            have hsing : Finsupp.single x 1 = Finsupp.single y 1 := (grLex n).toSyn.injective heq
            have hv := congrArg (fun f : Fin n →₀ Nat => f x) hsing
            simp [hy_ne] at hv
          by_cases hex_x : ∃ p ∈ I, p ≠ 0 ∧ LM p = Finsupp.single x 1
          · obtain ⟨p, hp_I, hp_nz, hp_lm⟩ := hex_x
            let r₀ := linearRedAux G₀ p
            have hr₀_I : r₀ ∈ I := linearRedAux_mem I G₀ p (fun g hg => (hG₀ g hg).1) hp_I
            have hp_deg : polyDeg p ≤ 1 := by
              rw [← monoDeg_LM_eq_polyDeg, hp_lm, monoDeg_single]
            have hr₀_deg : polyDeg r₀ ≤ 1 :=
              linearRedAux_deg G₀ p (fun g hg => (hG₀ g hg).2.2.2.1) hp_deg
            have hr₀_top : r₀.coeff (Finsupp.single x 1) = p.coeff (Finsupp.single x 1) :=
              linearRedAux_coeff_top G₀ p (Finsupp.single x 1) (fun g hg => hord g hg x hx_mem)
            have hr₀_nz : r₀ ≠ 0 := by
              intro h0
              have hc0 : r₀.coeff (Finsupp.single x 1) = 0 := by simp [h0]
              rw [hr₀_top, ← hp_lm] at hc0
              exact (LC_ne_zero_iff p).mpr hp_nz hc0
            have hr₀_lm : LM r₀ = Finsupp.single x 1 := by
              obtain ⟨i, hi⟩ := hdeg1_lm r₀ hr₀_nz hr₀_deg hr₀_I
              by_cases hix : i = x
              · subst hix; exact hi
              · exfalso
                have hgt_top : grLexLe (Finsupp.single x 1) (LM r₀) := by
                  apply grLexLe_LM_of_mem_support
                  rw [MvPolynomial.mem_support_iff, hr₀_top, ← hp_lm]
                  exact (LC_ne_zero_iff p).mpr hp_nz
                rw [hi] at hgt_top
                have hlt_x : grLexLt (Finsupp.single x 1) (Finsupp.single i 1) :=
                  lt_of_le_of_ne hgt_top fun heq => hix (by
                    have hs := (grLex n).toSyn.injective heq
                    have hv := congrArg (fun f : Fin n →₀ Nat => f i) hs
                    simp [Ne.symm hix] at hv)
                have hsupp_p : ∀ μ ∈ p.support, grLexLe μ (Finsupp.single x 1) := by
                  intro μ hμ; rw [← hp_lm]; exact grLexLe_LM_of_mem_support hμ
                have hr₀_le := linearRedAux_supp G₀ p (Finsupp.single x 1)
                  (fun g hg => hord g hg x hx_mem) hsupp_p (LM r₀) (LM_mem_support hr₀_nz)
                rw [hi] at hr₀_le
                exact absurd hr₀_le (not_le_of_gt hlt_x)
            let r := (LC r₀)⁻¹ • r₀
            have hlc0 : LC r₀ ≠ 0 := (LC_ne_zero_iff r₀).mpr hr₀_nz
            have hr_I : r ∈ I := by
              rw [show r = MvPolynomial.C (LC r₀)⁻¹ * r₀ by simp [r, MvPolynomial.smul_eq_C_mul]]
              exact Ideal.mul_mem_left I _ hr₀_I
            have hr_nz : r ≠ 0 := by simp [r, hlc0, hr₀_nz]
            have hr_lc : LC r = 1 := by
              rw [show r = MvPolynomial.C (LC r₀)⁻¹ * r₀ by
                simp [r, MvPolynomial.smul_eq_C_mul], LC_mul, LC_C, inv_mul_cancel₀ hlc0]
            have hr_lm : LM r = Finsupp.single x 1 := by
              rw [show r = MvPolynomial.C (LC r₀)⁻¹ * r₀ by
                simp [r, MvPolynomial.smul_eq_C_mul], LM_mul (by simp [inv_ne_zero hlc0]) hr₀_nz,
                LM_C, zero_add, hr₀_lm]
            have hr_deg : polyDeg r ≤ 1 := by
              dsimp only [r]
              rw [MvPolynomial.smul_eq_C_mul]
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa [polyDeg] using hr₀_deg)
            have hr_kill : ∀ g' ∈ G₀, (r - GroebnerMonomialOrderCore.LT r).coeff (LM g') = 0 := by
              intro g' hg'
              have hg'_lt : grLexLt (LM g') (Finsupp.single x 1) := hord g' hg' x hx_mem
              have hlt_cf : (GroebnerMonomialOrderCore.LT r).coeff (LM g') = 0 := by
                dsimp only [GroebnerMonomialOrderCore.LT]
                rw [hr_lm, MvPolynomial.coeff_monomial]
                split_ifs with heq
                · rw [← heq] at hg'_lt; exact absurd hg'_lt (grLexLt_irrefl _)
                · rfl
              rw [MvPolynomial.coeff_sub, hlt_cf, sub_zero,
                show r = (LC r₀)⁻¹ • r₀ from rfl, MvPolynomial.coeff_smul,
                linearRedAux_coeff_kill G₀ p hpair (fun g hg => (hG₀ g hg).2.1) g' hg', smul_zero]
            refine ih S' hcard' (r :: G₀) ?_ ?_ ?_ ?_ ?_
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg₀
              · exact ⟨hr_I, hr_nz, hr_lc, hr_deg, x, Finset.notMem_erase x S, hr_lm⟩
              · obtain ⟨h1g, h2g, h3g, h4g, i, hiS, h6g⟩ := hG₀ g hg₀
                exact ⟨h1g, h2g, h3g, h4g, i, fun h => hiS (Finset.erase_subset x S h), h6g⟩
            · exact List.pairwise_cons.mpr ⟨fun g hg => by rw [hr_lm]; exact hord g hg x hx_mem, hpair⟩
            · intro g hg g' hg' hne
              rcases List.mem_cons.mp hg with rfl | hg₀ <;> rcases List.mem_cons.mp hg' with rfl | hg'₀
              · exact absurd rfl hne
              · exact hr_kill g' hg'₀
              · -- `LM r = single x 1 ≻ LM g`, so `r`'s leading monomial cannot occur in `g - LT g`!
                have hgt_g : grLexLt (LM g) (LM r) := by rw [hr_lm]; exact hord g hg₀ x hx_mem
                have hg_cf : g.coeff (LM r) = 0 := by
                  by_contra hnz
                  exact not_lt_of_ge (grLexLe_LM_of_mem_support (MvPolynomial.mem_support_iff.mpr hnz))
                    hgt_g
                have hlt_cf : (GroebnerMonomialOrderCore.LT g).coeff (LM r) = 0 := by
                  dsimp only [GroebnerMonomialOrderCore.LT]
                  rw [MvPolynomial.coeff_monomial]
                  split_ifs with heq
                  · rw [heq] at hgt_g; exact absurd hgt_g (grLexLt_irrefl _)
                  · rfl
                rw [MvPolynomial.coeff_sub, hg_cf, hlt_cf, sub_zero]
              · exact htail g hg₀ g' hg'₀ hne
            · intro i hiS' hip
              by_cases hix : i = x
              · subst hix; exact ⟨r, List.mem_cons_self, hr_lm⟩
              · have hiS : i ∉ S := fun h => hiS' (Finset.mem_erase.mpr ⟨hix, h⟩)
                obtain ⟨g, hg, hglm⟩ := hcov i hiS hip
                exact ⟨g, List.mem_cons_of_mem r hg, hglm⟩
            · intro g hg y hy
              rcases List.mem_cons.mp hg with rfl | hg₀
              · rw [hr_lm]; exact hx_lt_rest y hy
              · exact hord g hg₀ y (Finset.erase_subset x S hy)
          · refine ih S' hcard' G₀ ?_ hpair htail ?_ ?_
            · intro g hg
              obtain ⟨h1g, h2g, h3g, h4g, i, hiS, h6g⟩ := hG₀ g hg
              exact ⟨h1g, h2g, h3g, h4g, i, fun h => hiS (Finset.erase_subset x S h), h6g⟩
            · intro i hiS' hip
              by_cases hix : i = x
              · subst hix; exact absurd hip hex_x
              · have hiS : i ∉ S := fun h => hiS' (Finset.mem_erase.mpr ⟨hix, h⟩)
                exact hcov i hiS hip
            · intro g hg y hy
              exact hord g hg y (Finset.erase_subset x S hy)
    obtain ⟨G, hG_spec, hG_uniq, hG_tail, hG_cov⟩ :=
      hbuild n Finset.univ (Finset.card_fin n) [] (fun _ h => nomatch h) List.Pairwise.nil
        (fun _ h => nomatch h) (fun i hi _ => absurd (Finset.mem_univ i) hi)
        (fun _ h => nomatch h)
    let nonPivots : Finset (Fin n) :=
      Finset.univ.filter fun k => ¬ ∃ g ∈ G, LM g = Finsupp.single k 1
    have hnonPiv_sub : ∀ {r : MvPolynomial (Fin n) F},
        polyDeg r ≤ 1 → (∀ g ∈ G, r.coeff (LM g) = 0) → SupportedInVars F nonPivots r := by
      intro r hr_deg hr_cf μ hμ k hk
      have hdeg_μ : monoDeg μ ≤ 1 := le_trans (monoDeg_le_polyDeg_of_mem_support hμ) hr_deg
      by_contra hk_nz
      have hk_piv : ∃ g ∈ G, LM g = Finsupp.single k 1 := by
        simpa [nonPivots] using hk
      obtain ⟨g, hg, hglm⟩ := hk_piv
      have hμ_eq : μ = Finsupp.single k 1 := by
        have hpos : 1 ≤ μ k := Nat.pos_of_ne_zero hk_nz
        have hsum : ∑ w : Fin n, μ w ≤ 1 := by rwa [← monoDeg_eq_sum]
        have hk_le : μ k ≤ ∑ w : Fin n, μ w :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        have hk1 : μ k = 1 := by omega
        ext w
        by_cases hwk : w = k
        · subst hwk; simpa using hk1
        · have hw0 : μ w = 0 := by
            by_contra hwnz
            have hadd_le : μ k + μ w ≤ ∑ u : Fin n, μ u :=
              Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
                (Finset.mem_univ w) (Ne.symm hwk)
            omega
          simp [Ne.symm hwk, hw0]
      subst hμ_eq
      exact (MvPolynomial.mem_support_iff.mp hμ) (by rw [← hglm]; exact hr_cf g hg)
    have hG_tail_supp : ∀ g ∈ G, SupportedInVars F nonPivots (g - GroebnerMonomialOrderCore.LT g) := by
      intro g hg
      have h1 : polyDeg (g - GroebnerMonomialOrderCore.LT g) ≤ 1 := by
        have hpd := (hG_spec g hg).2.2.2.1
        have hlt_deg : polyDeg (GroebnerMonomialOrderCore.LT g) ≤ 1 := by
          dsimp only [GroebnerMonomialOrderCore.LT]
          refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
          change monoDeg (LM g) ≤ 1
          rw [monoDeg_LM_eq_polyDeg]; exact hpd
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        change max (polyDeg g) (polyDeg (-GroebnerMonomialOrderCore.LT g)) ≤ 1
        rw [polyDeg_neg]
        exact max_le hpd hlt_deg
      apply hnonPiv_sub h1
      intro g' hg'
      by_cases heq : g' = g
      · rw [heq]
        dsimp only [GroebnerMonomialOrderCore.LT]
        have hcf : g.coeff (LM g) = LC g := rfl
        simp [hcf]
      · exact hG_tail g hg g' hg' heq
    -- Prove `IsDegSPolyClosed D G` for every `D` via non-pivot invariant on `a₂ * g₂ - a₁ * g₁`.
    have hclosed : ∀ D : Nat, IsDegSPolyClosed D G := by
      intro D g₁ hg₁ g₂ hg₂ h1_nz h2_nz _
      by_cases heq : g₁ = g₂
      · subst heq
        have hs0 : sPoly g₁ g₁ = 0 := by simp [sPoly]
        rw [hs0, headNormalForm_zero]
      · obtain ⟨_, _, hlc1, _, i, hi⟩ := hG_spec g₁ hg₁
        obtain ⟨_, _, hlc2, _, j, hj⟩ := hG_spec g₂ hg₂
        have hij : i ≠ j := by
          intro heq_ij
          apply heq
          by_contra hne
          apply hG_uniq g₁ hg₁ g₂ hg₂ hne
          rw [hi, hj, heq_ij]
        let r₁ := g₁ - GroebnerMonomialOrderCore.LT g₁
        let r₂ := g₂ - GroebnerMonomialOrderCore.LT g₂
        have hg₁_eq : g₁ = MvPolynomial.X i + r₁ := by
          dsimp only [r₁, GroebnerMonomialOrderCore.LT]
          rw [hi, hlc1, ← pow_one (MvPolynomial.X i : MvPolynomial (Fin n) F),
            MvPolynomial.X_pow_eq_monomial]
          ring
        have hg₂_eq : g₂ = MvPolynomial.X j + r₂ := by
          dsimp only [r₂, GroebnerMonomialOrderCore.LT]
          rw [hj, hlc2, ← pow_one (MvPolynomial.X j : MvPolynomial (Fin n) F),
            MvPolynomial.X_pow_eq_monomial]
          ring
        have hsp_eq : sPoly g₁ g₂ = r₁ * g₂ - r₂ * g₁ := by
          dsimp only [sPoly]
          simp only [h1_nz, h2_nz, or_self, ↓reduceIte, hi, hj, hlc1, hlc2, inv_one]
          have hlcm : monoLCM (Finsupp.single i 1) (Finsupp.single j 1) =
              Finsupp.single i 1 + Finsupp.single j 1 := by
            ext k
            dsimp only [monoLCM]
            by_cases hki : k = i <;> by_cases hkj : k = j
            · subst hki; exact absurd hkj hij
            · subst hki; simp [Ne.symm hij]
            · subst hkj; simp [hij]
            · simp [Ne.symm hki, Ne.symm hkj]
          have hs1 : monoLCM (Finsupp.single i 1) (Finsupp.single j 1) - Finsupp.single i 1 =
              Finsupp.single j 1 := by
            rw [hlcm]; ext k; simp
          have hs2 : monoLCM (Finsupp.single i 1) (Finsupp.single j 1) - Finsupp.single j 1 =
              Finsupp.single i 1 := by
            rw [hlcm]; ext k; simp
          have hxj : (MvPolynomial.monomial (Finsupp.single j 1) (1 : F)) = MvPolynomial.X j := by
            rw [← pow_one (MvPolynomial.X j : MvPolynomial (Fin n) F), MvPolynomial.X_pow_eq_monomial]
          have hxi : (MvPolynomial.monomial (Finsupp.single i 1) (1 : F)) = MvPolynomial.X i := by
            rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin n) F), MvPolynomial.X_pow_eq_monomial]
          rw [hs1, hs2, hxj, hxi, hg₁_eq, hg₂_eq]
          ring
        rw [hsp_eq]
        -- Helper: every `p = a₂ * g₂ - a₁ * g₁` with `a₁, a₂` supported in `nonPivots`
        -- head-reduces to `0` modulo `G` by induction on `leadOrd p`.
        have hred_pair : ∀ (o : WithBot (grLex n).syn) (a₂ a₁ : MvPolynomial (Fin n) F),
            leadOrd (a₂ * g₂ - a₁ * g₁) = o →
            SupportedInVars F nonPivots a₂ → SupportedInVars F nonPivots a₁ →
            headNormalForm G (a₂ * g₂ - a₁ * g₁) = 0 := by
          intro o
          induction o using (leadOrd_wellFounded n).induction with
          | h o iho =>
              intro a₂ a₁ ho ha₂ ha₁
              let p := a₂ * g₂ - a₁ * g₁
              by_cases hp0 : p = 0
              · rw [show a₂ * g₂ - a₁ * g₁ = 0 from hp0, headNormalForm_zero]
              · have hsupp_var_zero : ∀ {q : MvPolynomial (Fin n) F},
                    SupportedInVars F nonPivots q → ∀ g ∈ G, ∀ k, LM g = Finsupp.single k 1 →
                    ∀ μ ∈ q.support, μ k = 0 := by
                  intro q hq g hg k hglm μ hμ
                  apply hq μ hμ k
                  simpa [nonPivots] using ⟨g, hg, hglm⟩
                have hno_piv_prod : ∀ {q g₀ : MvPolynomial (Fin n) F},
                    SupportedInVars F nonPivots q →
                    (g₀ = g₁ ∨ g₀ = g₂) →
                    ∀ (k : Fin n), (∃ g ∈ G, LM g = Finsupp.single k 1) →
                    k ≠ (if g₀ = g₁ then i else j) →
                    ∀ ν ∈ (q * g₀).support, ν k = 0 := by
                  intro q g₀ hq hg₀ k hk_piv hk_ne ν hν
                  rcases Finset.mem_add.mp (MvPolynomial.support_mul q g₀ hν) with
                    ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
                  rcases hk_piv with ⟨gk, hgk, hgklm⟩
                  have hμ₁_0 : μ₁ k = 0 := hsupp_var_zero hq gk hgk k hgklm μ₁ hμ₁
                  have hμ₂_0 : μ₂ k = 0 := by
                    have hμ₂_ne : g₀.coeff μ₂ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ₂
                    rcases hg₀ with h_eq | h_eq
                    · rw [h_eq] at hk_ne hμ₂_ne
                      simp only [↓reduceIte] at hk_ne
                      by_cases hr_zero : r₁.coeff μ₂ = 0
                      · have hx_ne : (MvPolynomial.X i : MvPolynomial (Fin n) F).coeff μ₂ ≠ 0 := by
                          intro h0; apply hμ₂_ne
                          rw [hg₁_eq]
                          simp [h0, hr_zero]
                        have hx_eq : μ₂ = Finsupp.single i 1 := by
                          by_contra hne
                          apply hx_ne
                          rw [MvPolynomial.coeff_X]
                          simp [Ne.symm hne]
                        rw [hx_eq]
                        simp [Ne.symm hk_ne]
                      · exact hsupp_var_zero (hG_tail_supp g₁ hg₁) gk hgk k hgklm μ₂
                          (MvPolynomial.mem_support_iff.mpr hr_zero)
                    · rw [h_eq] at hk_ne hμ₂_ne
                      have hg₂_ne1 : g₂ ≠ g₁ := fun h => heq h.symm
                      simp only [hg₂_ne1, ↓reduceIte] at hk_ne
                      by_cases hr_zero : r₂.coeff μ₂ = 0
                      · have hx_ne : (MvPolynomial.X j : MvPolynomial (Fin n) F).coeff μ₂ ≠ 0 := by
                          intro h0; apply hμ₂_ne
                          rw [hg₂_eq]
                          simp [h0, hr_zero]
                        have hx_eq : μ₂ = Finsupp.single j 1 := by
                          by_contra hne
                          apply hx_ne
                          rw [MvPolynomial.coeff_X]
                          simp [Ne.symm hne]
                        rw [hx_eq]
                        simp [Ne.symm hk_ne]
                      · exact hsupp_var_zero (hG_tail_supp g₂ hg₂) gk hgk k hgklm μ₂
                          (MvPolynomial.mem_support_iff.mpr hr_zero)
                  simp [hμ₁_0, hμ₂_0]
                have hdisj_lo : a₂ ≠ 0 → a₁ ≠ 0 →
                    LM (a₂ * g₂) ≠ LM (a₁ * g₁) := by
                  intro ha₂_nz ha₁_nz heq_lm
                  have hmem2 : LM (a₂ * g₂) ∈ (a₂ * g₂).support :=
                    LM_mem_support (mul_ne_zero ha₂_nz h2_nz)
                  have hmem1 : LM (a₁ * g₁) ∈ (a₁ * g₁).support :=
                    LM_mem_support (mul_ne_zero ha₁_nz h1_nz)
                  have hj1 : (LM (a₁ * g₁)) j = 0 :=
                    hno_piv_prod ha₁ (Or.inl rfl) j ⟨g₂, hg₂, hj⟩ (by simp [hij.symm]) _ hmem1
                  have hj2 : (LM (a₂ * g₂)) j = 1 := by
                    rw [LM_mul ha₂_nz h2_nz, Finsupp.add_apply, hj, Finsupp.single_eq_same,
                      hsupp_var_zero ha₂ g₂ hg₂ j hj _ (LM_mem_support ha₂_nz), zero_add]
                  rw [heq_lm, hj1] at hj2
                  omega
                -- Split on which side achieves `LM p` (`a₂ * g₂` vs `a₁ * g₁`).
                have hcases : (a₂ ≠ 0 ∧ LM p = LM (a₂ * g₂) ∧ (a₁ * g₁).coeff (LM p) = 0) ∨
                    (a₁ ≠ 0 ∧ LM p = LM (a₁ * g₁) ∧ (a₂ * g₂).coeff (LM p) = 0) := by
                  by_cases ha₂_nz : a₂ = 0
                  · have ha₁_nz : a₁ ≠ 0 := by intro h0; apply hp0; simp [p, ha₂_nz, h0]
                    have hp_eq : p = -(a₁ * g₁) := by simp [p, ha₂_nz]
                    have hlm_p : LM p = LM (a₁ * g₁) := by
                      rw [hp_eq]
                      have hneg_eq : -(a₁ * g₁) = MvPolynomial.C (-1 : F) * (a₁ * g₁) := by
                        rw [map_neg, map_one, neg_one_mul]
                      rw [hneg_eq, LM_mul (by simp) (mul_ne_zero ha₁_nz h1_nz), LM_C, zero_add]
                    exact Or.inr ⟨ha₁_nz, hlm_p, by simp [ha₂_nz]⟩
                  · by_cases ha₁_nz : a₁ = 0
                    · have hp_eq : p = a₂ * g₂ := by simp [p, ha₁_nz]
                      exact Or.inl ⟨ha₂_nz, by rw [hp_eq], by simp [ha₁_nz]⟩
                    · have hne_lm := hdisj_lo ha₂_nz ha₁_nz
                      rcases lt_or_gt_of_ne (fun h : (grLex n).toSyn (LM (a₂ * g₂)) =
                          (grLex n).toSyn (LM (a₁ * g₁)) =>
                          hne_lm ((grLex n).toSyn.injective h)) with hlt | hgt
                      · have hcf2 : (a₂ * g₂).coeff (LM (a₁ * g₁)) = 0 := by
                          by_contra hnz
                          exact not_lt_of_ge (grLexLe_LM_of_mem_support
                            (MvPolynomial.mem_support_iff.mpr hnz)) hlt
                        have hlm_p : LM p = LM (a₁ * g₁) := by
                          apply grLexLe_antisymm
                          · have h1 := LM_sub_le (a₂ * g₂) (a₁ * g₁)
                            exact le_trans (by exact h1) (max_le (le_of_lt hlt) (le_refl _))
                          · apply grLexLe_LM_of_mem_support
                            rw [MvPolynomial.mem_support_iff, show p = a₂ * g₂ - a₁ * g₁ from rfl,
                              MvPolynomial.coeff_sub, hcf2, zero_sub, neg_ne_zero]
                            exact (LC_ne_zero_iff _).mpr (mul_ne_zero ha₁_nz h1_nz)
                        exact Or.inr ⟨ha₁_nz, hlm_p, by rw [hlm_p]; exact hcf2⟩
                      · have hcf1 : (a₁ * g₁).coeff (LM (a₂ * g₂)) = 0 := by
                          by_contra hnz
                          exact not_lt_of_ge (grLexLe_LM_of_mem_support
                            (MvPolynomial.mem_support_iff.mpr hnz)) hgt
                        have hlm_p : LM p = LM (a₂ * g₂) := by
                          apply grLexLe_antisymm
                          · have h1 := LM_sub_le (a₂ * g₂) (a₁ * g₁)
                            exact le_trans (by exact h1) (max_le (le_refl _) (le_of_lt hgt))
                          · apply grLexLe_LM_of_mem_support
                            rw [MvPolynomial.mem_support_iff, show p = a₂ * g₂ - a₁ * g₁ from rfl,
                              MvPolynomial.coeff_sub, hcf1, sub_zero]
                            exact (LC_ne_zero_iff _).mpr (mul_ne_zero ha₂_nz h2_nz)
                        exact Or.inl ⟨ha₂_nz, hlm_p, by rw [hlm_p]; exact hcf1⟩
                -- Apply one `reduceHeadStep G p` matching `findReducer G (LM p)` cleanly.
                have hstep_match : ∀ (g_piv : MvPolynomial (Fin n) F), g_piv ∈ G →
                    (∀ gk ∈ G, monoDivides (LM gk) (LM p) → gk = g_piv) →
                    monoDivides (LM g_piv) (LM p) →
                    reduceHeadStep G p =
                      some (p - MvPolynomial.monomial (LM p - LM g_piv) (LC p / LC g_piv) * g_piv) := by
                  intro g_piv hg_piv huniq_div hdiv_piv
                  dsimp only [reduceHeadStep]
                  simp only [hp0, ↓reduceIte]
                  cases hfr : findReducer G (LM p) with
                  | none => exact absurd hdiv_piv (findReducer_none_spec hfr g_piv hg_piv
                      (hG_spec g_piv hg_piv).2.1)
                  | some gk =>
                      obtain ⟨hgk_mem, _, hgk_div⟩ := findReducer_some_spec hfr
                      have hgk_eq : gk = g_piv := huniq_div gk hgk_mem hgk_div
                      subst hgk_eq; rfl
                rcases hcases with ⟨ha₂_nz, hlm_eq, hcf1⟩ | ⟨ha₁_nz, hlm_eq, hcf2⟩
                · have hdiv_g2 : monoDivides (LM g₂) (LM p) := by
                    rw [hlm_eq, LM_mul ha₂_nz h2_nz]
                    exact le_add_left (le_refl _)
                  have huniq_g2 : ∀ gk ∈ G, monoDivides (LM gk) (LM p) → gk = g₂ := by
                    intro gk hgk hdiv
                    obtain ⟨_, _, _, _, k, hklm⟩ := hG_spec gk hgk
                    have hk_le : 1 ≤ (LM p) k := by
                      have h1 := hdiv k
                      rw [hklm, Finsupp.single_eq_same] at h1
                      exact h1
                    rw [hlm_eq, LM_mul ha₂_nz h2_nz, Finsupp.add_apply,
                      hsupp_var_zero ha₂ gk hgk k hklm (LM a₂) (LM_mem_support ha₂_nz),
                      zero_add, hj, Finsupp.single_apply] at hk_le
                    have hkj : j = k := by
                      by_contra hne
                      simp [hne] at hk_le
                    by_contra hne_g
                    apply hG_uniq gk hgk g₂ hg₂ hne_g
                    rw [hklm, hj, ← hkj]
                  have hstep := hstep_match g₂ hg₂ huniq_g2 hdiv_g2
                  let p' := p - MvPolynomial.monomial (LM p - LM g₂) (LC p / LC g₂) * g₂
                  have hlt_p' : leadOrd p' < o := by
                    rw [← ho]
                    exact reduceHeadStep_leadOrd_lt hstep
                  have hp'_eq : p' = (a₂ - GroebnerMonomialOrderCore.LT a₂) * g₂ - a₁ * g₁ := by
                    dsimp only [p', p, GroebnerMonomialOrderCore.LT]
                    have hsub_lm : LM p - LM g₂ = LM a₂ := by
                      rw [hlm_eq, LM_mul ha₂_nz h2_nz]; ext w; simp
                    have hlc_p : LC p = LC a₂ := by
                      have : LC p = p.coeff (LM p) := rfl
                      rw [this, show p = a₂ * g₂ - a₁ * g₁ from rfl, MvPolynomial.coeff_sub,
                        hcf1, sub_zero, hlm_eq,
                        show (a₂ * g₂).coeff (LM (a₂ * g₂)) = LC (a₂ * g₂) from rfl,
                        LC_mul, hlc2, mul_one]
                    rw [hsub_lm, hlc_p, hlc2, div_one]
                    ring
                  have ha₂'_supp : SupportedInVars F nonPivots (a₂ - GroebnerMonomialOrderCore.LT a₂) := by
                    apply supportedInVars_sub ha₂
                    apply supportedInVars_monomial
                    exact ha₂ (LM a₂) (LM_mem_support ha₂_nz)
                  rw [headNormalForm]
                  split
                  · rename_i hnone; rw [hstep] at hnone; cases hnone
                  · rename_i q hq
                    rw [hstep] at hq
                    injection hq with hq_eq
                    rw [← hq_eq]
                    change headNormalForm G p' = 0
                    rw [hp'_eq]
                    exact iho (leadOrd ((a₂ - GroebnerMonomialOrderCore.LT a₂) * g₂ - a₁ * g₁))
                      (by rw [← hp'_eq]; exact hlt_p') (a₂ - GroebnerMonomialOrderCore.LT a₂)
                      a₁ rfl ha₂'_supp ha₁
                · have hdiv_g1 : monoDivides (LM g₁) (LM p) := by
                    rw [hlm_eq, LM_mul ha₁_nz h1_nz]
                    exact le_add_left (le_refl _)
                  have huniq_g1 : ∀ gk ∈ G, monoDivides (LM gk) (LM p) → gk = g₁ := by
                    intro gk hgk hdiv
                    obtain ⟨_, _, _, _, k, hklm⟩ := hG_spec gk hgk
                    have hk_le : 1 ≤ (LM p) k := by
                      have h1 := hdiv k
                      rw [hklm, Finsupp.single_eq_same] at h1
                      exact h1
                    rw [hlm_eq, LM_mul ha₁_nz h1_nz, Finsupp.add_apply,
                      hsupp_var_zero ha₁ gk hgk k hklm (LM a₁) (LM_mem_support ha₁_nz),
                      zero_add, hi, Finsupp.single_apply] at hk_le
                    have hki : i = k := by
                      by_contra hne
                      simp [hne] at hk_le
                    by_contra hne_g
                    apply hG_uniq gk hgk g₁ hg₁ hne_g
                    rw [hklm, hi, ← hki]
                  have hstep := hstep_match g₁ hg₁ huniq_g1 hdiv_g1
                  let p' := p - MvPolynomial.monomial (LM p - LM g₁) (LC p / LC g₁) * g₁
                  have hlt_p' : leadOrd p' < o := by
                    rw [← ho]
                    exact reduceHeadStep_leadOrd_lt hstep
                  have hp'_eq : p' = a₂ * g₂ - (a₁ - GroebnerMonomialOrderCore.LT a₁) * g₁ := by
                    dsimp only [p', p, GroebnerMonomialOrderCore.LT]
                    have hsub_lm : LM p - LM g₁ = LM a₁ := by
                      rw [hlm_eq, LM_mul ha₁_nz h1_nz]; ext w; simp
                    have hlc_p : LC p = -LC a₁ := by
                      have : LC p = p.coeff (LM p) := rfl
                      rw [this, show p = a₂ * g₂ - a₁ * g₁ from rfl, MvPolynomial.coeff_sub,
                        hcf2, zero_sub, hlm_eq,
                        show (a₁ * g₁).coeff (LM (a₁ * g₁)) = LC (a₁ * g₁) from rfl,
                        LC_mul, hlc1, mul_one]
                    rw [hsub_lm, hlc_p, hlc1, div_one, map_neg]
                    ring
                  have ha₁'_supp : SupportedInVars F nonPivots (a₁ - GroebnerMonomialOrderCore.LT a₁) := by
                    apply supportedInVars_sub ha₁
                    apply supportedInVars_monomial
                    exact ha₁ (LM a₁) (LM_mem_support ha₁_nz)
                  rw [headNormalForm]
                  split
                  · rename_i hnone; rw [hstep] at hnone; cases hnone
                  · rename_i q hq
                    rw [hstep] at hq
                    injection hq with hq_eq
                    rw [← hq_eq]
                    change headNormalForm G p' = 0
                    rw [hp'_eq]
                    exact iho (leadOrd (a₂ * g₂ - (a₁ - GroebnerMonomialOrderCore.LT a₁) * g₁))
                      (by rw [← hp'_eq]; exact hlt_p') a₂
                      (a₁ - GroebnerMonomialOrderCore.LT a₁) rfl ha₂ ha₁'_supp
        exact hred_pair _ r₁ r₂ rfl (hG_tail_supp g₁ hg₁) (hG_tail_supp g₂ hg₂)
    have hG_le_I : Ideal.span {g | g ∈ G} ≤ I := by
      rw [Ideal.span_le]; intro g hg; exact (hG_spec g hg).1
    have hax_head0 : ∀ a ∈ axioms, headNormalForm G a = 0 := by
      intro a ha
      by_contra hnz
      have hr_I : headNormalForm G a ∈ I := by
        have hsub := headNormalForm_sub_mem_ideal G a
        have h1' := Ideal.sub_mem (I := I) (Ideal.subset_span ha) (hG_le_I hsub)
        simpa using h1'
      have hr_deg : polyDeg (headNormalForm G a) ≤ 1 :=
        le_trans (headNormalForm_polyDeg_le G a) (hax a ha)
      obtain ⟨i, hi⟩ := hdeg1_lm _ hnz hr_deg hr_I
      obtain ⟨g, hg, hglm⟩ := hG_cov i ⟨_, hr_I, hnz, hi⟩
      have hirr := headNormalForm_irreducible (G := G) (f := a) hnz g hg (hG_spec g hg).2.1
      apply hirr
      rw [hglm, hi]
      exact le_refl _
    have hspan_eq : Ideal.span {g | g ∈ G} = I := by
      apply le_antisymm hG_le_I
      rw [Ideal.span_le]
      intro a ha
      have h0 := normalForm_eq_zero_of_headNormalForm_eq_zero (hax_head0 a ha)
      have hsub := normalForm_sub_mem_ideal G a
      rwa [h0, sub_zero] at hsub
    have hred_all : ∀ f : MvPolynomial (Fin n) F, f ∈ I →
        headNormalForm G f = 0 ∧ normalForm G f = 0 := by
      intro f hf
      rw [← hspan_eq] at hf
      obtain ⟨M, hrep⟩ := exists_polyRep_of_mem_idealSpan hf
      exact degreeBounded_buchberger_criterion (hclosed (monoDeg M)) M (le_refl _) f hrep
    refine ⟨G, ⟨fun g hg => ⟨(hG_spec g hg).1, (hG_spec g hg).2.2.2.1⟩, hspan_eq, hred_all⟩,
      fun g hg => le_trans (by exact_mod_cast (hG_spec g hg).2.2.2.1) (nat_le_dubeBoundRat hn),
      fun target ht => groebner_membership_of_headNormalForm_zero (hred_all target ht).1⟩

/-- Predicate recording Dubé's inductive cone-splitting bound for an ideal generated by `axioms`
of degree at most `d` over `[Field F]` (`n ≥ 1`): there exists a `grLex` Gröbner basis whose
degree is bounded by the `n`-th term of a Macaulay-shift sequence satisfying `dube_recurrence_closed_form`.
Unconditionally satisfied for `n = 1`, `d ≤ 1`, and monomial ideals; stated explicitly as a
hypothesis interface for general `(n ≥ 2, d ≥ 2)` polynomial ideals. -/
structure DubeShiftAdmissible (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) where
  -- Sequence of Macaulay-cone shift bounds across elimination dimensions `1 .. n`.
  shiftSeq : Nat → Rat
  -- Nonnegativity of shift bounds.
  shift_nonneg : ∀ k, 1 ≤ k → 0 ≤ shiftSeq k
  -- Base-dimension Macaulay shift bound `b₁ ≤ 2 * (d² / 2 + d)`.
  shift_base : shiftSeq 1 ≤ 2 * (((d : Rat) ^ 2 / 2 + (d : Rat)))
  -- Inductive quadratic Macaulay-shift bound `b_{k+1} ≤ b_k² / 2`.
  shift_step : ∀ k, 1 ≤ k → shiftSeq (k + 1) ≤ (shiftSeq k) ^ 2 / 2
  -- Gröbner basis degree bound `D` satisfying `(D : Rat) ≤ shiftSeq n`.
  gbBound : Nat
  gbBound_le_shift : (gbBound : Rat) ≤ shiftSeq n
  -- Witness `grLex` Gröbner basis `G` of `Ideal.span axioms` in degree `≤ gbBound`.
  gb : List (MvPolynomial (Fin n) F)
  hasGB : HasGrLexGroebnerBasis F axioms gb gbBound

/-- **Master Dubé Cone-Decomposition & Ideal Membership Upper Bound Theorem:**
From any Dubé-admissible Macaulay-shift cone bound (`DubeShiftAdmissible F axioms d`, `1 ≤ n`):
1. The Gröbner basis `G` satisfies `(polyDeg g : Rat) ≤ 2 * (d²/2 + d)^{2^{n-1}}` (`dubeBoundRat n d`)
   and `polyDeg g ≤ dubeBoundNat n d` for every `g ∈ G`.
2. Every `target ∈ Ideal.span axioms` reduces under `grLex` (`headNormalForm G target = 0`) and
   admits `PureIMPCertificate F G target` of degree `≤ polyDeg target`.
3. Whenever the basis `G` derives from `axioms` in `PurePCDerives` degree `≤ D_G`, every
   `target ∈ Ideal.span axioms` admits `PurePCDerives F axioms target` of degree `≤ max D_G (polyDeg target)`. -/
theorem dube_cone_decomposition_groebner_bound {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (hn : 1 ≤ n) {axioms : List (MvPolynomial (Fin n) F)} {d : Nat}
    (adm : DubeShiftAdmissible F axioms d) :
    (∀ g ∈ adm.gb, (polyDeg g : Rat) ≤ dubeBoundRat n d ∧ polyDeg g ≤ dubeBoundNat n d) ∧
    (∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
      headNormalForm adm.gb target = 0 ∧
      ∃ c : PureIMPCertificate F adm.gb target, c.deg ≤ polyDeg target) ∧
    (∀ D_G : Nat, (∀ j : Fin adm.gb.length, ∃ δ : PurePCDerives F axioms adm.gb[j.val], δ.deg ≤ D_G) →
      ∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
        ∃ δ : PurePCDerives F axioms target, δ.deg ≤ max D_G (polyDeg target)) := by
  have hshift := dube_recurrence_closed_form d adm.shiftSeq adm.shift_nonneg adm.shift_base adm.shift_step n hn
  refine ⟨fun g hg => ?_, fun target ht => ?_, fun D_G hder target ht => ?_⟩
  · have hdeg : (polyDeg g : Rat) ≤ (adm.gbBound : Rat) := by
      exact_mod_cast (adm.hasGB.1 g hg).2
    have hrat : (polyDeg g : Rat) ≤ dubeBoundRat n d :=
      le_trans hdeg (le_trans adm.gbBound_le_shift hshift)
    have hnat_rat : (polyDeg g : Rat) ≤ (dubeBoundNat n d : Rat) :=
      le_trans hrat (dubeBoundRat_le_dubeBoundNat n d)
    exact ⟨hrat, by exact_mod_cast hnat_rat⟩
  · have hred := (adm.hasGB.2.2 target ht).1
    exact ⟨hred, groebner_membership_of_headNormalForm_zero hred⟩
  · exact purePC_of_groebnerBasis_dube adm.hasGB hder ht

/-- Unconditional `DubeShiftAdmissible` witness for univariate ideals (`n = 1`). -/
noncomputable def dubeShiftAdmissible_n1 {F : Type} [Field F] [DecidableEq F]
    (axioms : List (MvPolynomial (Fin 1) F)) (d : Nat) (hax : ∀ a ∈ axioms, polyDeg a ≤ d) :
    DubeShiftAdmissible F axioms d :=
  let G := Classical.choose (dube_bound_unconditional_n1 axioms d hax)
  have hG := Classical.choose_spec (dube_bound_unconditional_n1 axioms d hax)
  { shiftSeq := fun k => dubeBoundRat k d
    shift_nonneg := fun k _ => dubeBoundRat_nonneg k d
    shift_base := by simp [dubeBoundRat]
    shift_step := fun k hk => le_of_eq (dubeBoundRat_step k d hk).symm
    gbBound := d
    gbBound_le_shift := nat_le_dubeBoundRat (n := 1) (le_refl 1)
    gb := G
    hasGB := hG.1 }

/-- Unconditional `DubeShiftAdmissible` witness for monomial ideals (`n ≥ 1`). -/
noncomputable def dubeShiftAdmissible_monomial {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (hn : 1 ≤ n) (axioms : List (MvPolynomial (Fin n) F)) (d : Nat)
    (hax_deg : ∀ a ∈ axioms, polyDeg a ≤ d)
    (hax_mono : ∀ a ∈ axioms, ∃ (μ : Fin n →₀ Nat) (c : F), a = MvPolynomial.monomial μ c) :
    DubeShiftAdmissible F axioms d where
  shiftSeq := fun k => dubeBoundRat k d
  shift_nonneg := fun k _ => dubeBoundRat_nonneg k d
  shift_base := by simp [dubeBoundRat]
  shift_step := fun k hk => le_of_eq (dubeBoundRat_step k d hk).symm
  gbBound := d
  gbBound_le_shift := nat_le_dubeBoundRat hn
  gb := axioms
  hasGB := (dube_bound_unconditional_monomial hn axioms d hax_deg hax_mono).1

/-- Unconditional `DubeShiftAdmissible` witness for linear ideals (`d ≤ 1`, `n ≥ 1`). -/
noncomputable def dubeShiftAdmissible_d1 {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (hn : 1 ≤ n) (axioms : List (MvPolynomial (Fin n) F))
    (hax : ∀ a ∈ axioms, polyDeg a ≤ 1) :
    DubeShiftAdmissible F axioms 1 :=
  let G := Classical.choose (dube_bound_unconditional_d1 hn axioms hax)
  have hG := Classical.choose_spec (dube_bound_unconditional_d1 hn axioms hax)
  { shiftSeq := fun k => dubeBoundRat k 1
    shift_nonneg := fun k _ => dubeBoundRat_nonneg k 1
    shift_base := by simp [dubeBoundRat]
    shift_step := fun k hk => le_of_eq (dubeBoundRat_step k 1 hk).symm
    gbBound := 1
    gbBound_le_shift := nat_le_dubeBoundRat (n := n) (d := 1) hn
    gb := G
    hasGB := hG.1 }

end PureIMPDubeBounds

end PNP.DubeConeDecompositionGroebnerBoundCore
