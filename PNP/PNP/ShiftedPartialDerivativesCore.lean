/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Shifted Partial Derivatives and Depth-4 `ΣΠΣΠ^{[t]}` Upper Bounds

This module develops the characteristic-free upper-bound half of the shifted-partial-derivative
method of Neeraj Kayal (*ECCC* TR12-081, 2012) and Ankit Gupta, Pritish Kamath, Neeraj Kayal and
Ramprasad Saptharishi (*Approaching the Chasm at Depth Four*, *J. ACM* 61(6), 2014), over an
arbitrary field `[Field F]` and polynomials in `N` variables `Fin N`.

1. **Counting monomials (Section 1).** `monosLE s D` is the finite set of exponent vectors
   supported in `s` of total degree at most `D`; `card_monosLE` proves the exact count
   `C(#s + D, D)` from the stars-and-bars count of `Finset.finsuppAntidiag`.
2. **Bounded-degree spaces (Section 2).** `degLe F N D` is the space of polynomials of total
   degree `≤ D` (Mathlib's `restrictTotalDegree`); it is closed under the expected degree
   arithmetic for products and partial derivatives, and `finrank_degLe_le` bounds its
   dimension by `C(N + D, N)`.
3. **Shifted partial derivatives (Section 3).** `spdSpace F k ℓ f = degLe F N ℓ * pdSpaceEq F k f`
   is the span of all products `m · ∂_w f` with `deg m ≤ ℓ` and `w` a `k`-tuple of variables
   (`spdSpace_eq_span`), and `spdDim F k ℓ f` is its dimension. The `ℓ = 0` case recovers the
   plain space `pdSpaceEq F k f` (`spdSpace_zero_shift`). Subadditivity and scalar monotonicity
   are proved (`spdDim_add_le`, `spdDim_list_sum_le`, `spdDim_C_mul_le`).
4. **Products of low-degree polynomials (Section 4).** For `a` polynomials `Q j` of total degree
   `≤ t`, every `k`-th partial derivative of `∏ j, Q j` lies in the span of the products
   `(∏ j ∈ A, Q j) · x^μ` with `|A| = a - k` and `deg μ ≤ k(t - 1)` (`tuplePDeriv_prod_mem`).
   Hence `spdDim F k ℓ (∏ j, Q j) ≤ C(a, a - k) · C(N + ℓ + k(t - 1), N)` (`spdDim_prod_le`),
   which is `C(a, k) · C(N + ℓ + k(t - 1), N)` when `k ≤ a` (`spdDim_prod_degT_le`). For a power
   `q ^ e` all the products coincide, giving `spdDim ≤ C(N + ℓ + k(t - 1), N)` for every `k`
   (`spdDim_C_mul_pow_le`).
5. **Depth-4 circuits (Section 5).** `SigmaPiSigmaPi F N` is a sum of product gates whose factors
   are arbitrary polynomials; `HasBounds a t` asserts product fan-in `≤ a` and factor degree
   `≤ t`. `spdDim_depth4_le` proves `spdDim F k ℓ C.eval ≤ C.size · C(a, k) · C(N + ℓ + k(t-1), N)`
   for `k ≤ a`. The sum-of-powers model `SigmaPowSigmaPi F N` (Kayal's setting, gates
   `c · q ^ e` with `deg q ≤ t`) satisfies the stronger `spdDim_sumPow_le`
   (`≤ C.size · C(N + ℓ + k(t - 1), N)`, with no product fan-in factor) and embeds into
   `SigmaPiSigmaPi` with the same size and polynomial.
-/

namespace PNP.ShiftedPartialDerivativesCore

open scoped BigOperators
open PNP.Depth3HomogeneousCircuitAndPDCore

/-! ## Section 1: Counting monomials of bounded total degree -/

/-- Hockey-stick identity in the form used for counting monomials:
`∑ j ≤ D, C(M + j - 1, j) = C(M + D, D)`. -/
theorem sum_range_choose_pred_add (M D : Nat) :
    ∑ j ∈ Finset.range (D + 1), Nat.choose (M + j - 1) j = Nat.choose (M + D) D := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, ih, show M + (D + 1) - 1 = M + D by omega,
        show M + (D + 1) = (M + D) + 1 by omega, Nat.choose_succ_succ']

/-- The finite set of exponent vectors supported in `s` whose total degree is at most `D`. -/
noncomputable def monosLE {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : Nat) :
    Finset (ι →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun j => s.finsuppAntidiag j

/-- For an exponent vector supported in `s`, its total degree is the sum of its values over `s`. -/
theorem degree_eq_sum_of_support_subset {ι : Type*} {s : Finset ι} {μ : ι →₀ ℕ}
    (h : μ.support ⊆ s) : μ.degree = s.sum μ := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset h fun i _ hi => Finsupp.notMem_support_iff.mp hi

/-- Membership in `monosLE s D`: support inside `s` and total degree at most `D`. -/
theorem mem_monosLE {ι : Type*} [DecidableEq ι] {s : Finset ι} {D : Nat} {μ : ι →₀ ℕ} :
    μ ∈ monosLE s D ↔ μ.support ⊆ s ∧ μ.degree ≤ D := by
  unfold monosLE
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hμ⟩
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [Finset.mem_range] at hj
    refine ⟨hμ.2, ?_⟩
    rw [degree_eq_sum_of_support_subset hμ.2, hμ.1]
    omega
  · rintro ⟨hsupp, hdeg⟩
    refine ⟨μ.degree, Finset.mem_range.mpr (by omega), Finset.mem_finsuppAntidiag.mpr ⟨?_, hsupp⟩⟩
    exact (degree_eq_sum_of_support_subset hsupp).symm

/-- `monosLE s D` is monotone in the degree bound `D`. -/
theorem monosLE_mono {ι : Type*} [DecidableEq ι] {s : Finset ι} {D D' : Nat} (h : D ≤ D') :
    monosLE s D ⊆ monosLE s D' := by
  intro μ hμ
  rw [mem_monosLE] at hμ ⊢
  exact ⟨hμ.1, hμ.2.trans h⟩

/-- **Exact monomial count:** there are exactly `C(#s + D, D)` exponent vectors supported in `s`
of total degree at most `D`. -/
theorem card_monosLE {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : Nat) :
    (monosLE s D).card = Nat.choose (s.card + D) D := by
  unfold monosLE
  rw [Finset.card_biUnion]
  · simp_rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    exact sum_range_choose_pred_add s.card D
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro μ hi hj
    rw [Finset.mem_finsuppAntidiag] at hi hj
    exact hij (hi.1.symm.trans hj.1)

/-! ## Section 2: Polynomials of bounded total degree -/

/-- The space `F[x_0, …, x_{N-1}]_{≤ D}` of polynomials of total degree at most `D`. -/
noncomputable abbrev degLe (F : Type) [Field F] (N D : Nat) :
    Submodule F (MvPolynomial (Fin N) F) :=
  MvPolynomial.restrictTotalDegree (Fin N) F D

/-- Membership in `degLe F N D` is the statement that every monomial in the support has total
degree at most `D`. -/
theorem mem_degLe_iff {F : Type} [Field F] {N D : Nat} {p : MvPolynomial (Fin N) F} :
    p ∈ degLe F N D ↔ ∀ μ ∈ p.support, μ.degree ≤ D := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_le_iff]
  rfl

/-- A monomial `c · x^μ` with `deg μ ≤ D` lies in `degLe F N D`. -/
theorem monomial_mem_degLe {F : Type} [Field F] {N D : Nat} {μ : Fin N →₀ ℕ}
    (h : μ.degree ≤ D) (c : F) :
    MvPolynomial.monomial μ c ∈ degLe F N D := by
  rw [mem_degLe_iff]
  intro ν hν
  have hν' := MvPolynomial.support_monomial_subset hν
  rw [Finset.mem_singleton] at hν'
  rw [hν']
  exact h

/-- Constants lie in every `degLe F N D`. -/
theorem C_mem_degLe {F : Type} [Field F] {N D : Nat} (c : F) :
    (MvPolynomial.C c : MvPolynomial (Fin N) F) ∈ degLe F N D := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
  exact Nat.zero_le _

/-- The constant `1` lies in every `degLe F N D`. -/
theorem one_mem_degLe {F : Type} [Field F] {N D : Nat} :
    (1 : MvPolynomial (Fin N) F) ∈ degLe F N D := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
  exact Nat.zero_le _

/-- `degLe F N D` is monotone in `D`. -/
theorem degLe_mono {F : Type} [Field F] {N D D' : Nat} (h : D ≤ D') :
    degLe F N D ≤ degLe F N D' := by
  intro p hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  exact hp.trans h

/-- Degrees add under multiplication: `degLe F N a * degLe F N b ⊆ degLe F N (a + b)`. -/
theorem mul_mem_degLe {F : Type} [Field F] {N a b : Nat} {p q : MvPolynomial (Fin N) F}
    (hp : p ∈ degLe F N a) (hq : q ∈ degLe F N b) :
    p * q ∈ degLe F N (a + b) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hp hq ⊢
  exact (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

/-- A partial derivative lowers the total-degree bound by one:
`p ∈ degLe F N (D + 1) → ∂_i p ∈ degLe F N D`. -/
theorem pderiv_mem_degLe {F : Type} [Field F] {N D : Nat} (i : Fin N)
    {p : MvPolynomial (Fin N) F} (hp : p ∈ degLe F N (D + 1)) :
    MvPolynomial.pderiv i p ∈ degLe F N D := by
  rw [mem_degLe_iff] at hp ⊢
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
  have hne : p.coeff (μ + Finsupp.single i 1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hμ
    exact hμ rfl
  have h := hp _ (MvPolynomial.mem_support_iff.mpr hne)
  rw [map_add, Finsupp.degree_single] at h
  omega

/-- Partial derivatives of constants (polynomials in `degLe F N 0`) vanish. -/
theorem pderiv_eq_zero_of_mem_degLe_zero {F : Type} [Field F] {N : Nat} (i : Fin N)
    {p : MvPolynomial (Fin N) F} (hp : p ∈ degLe F N 0) :
    MvPolynomial.pderiv i p = 0 := by
  ext μ
  rw [MvPolynomial.coeff_pderiv]
  have hz : p.coeff (μ + Finsupp.single i 1) = 0 := by
    by_contra hne'
    have h := (mem_degLe_iff.mp hp) _ (MvPolynomial.mem_support_iff.mpr hne')
    rw [map_add, Finsupp.degree_single] at h
    omega
  rw [hz, zero_mul]
  simp

/-- Truncated-subtraction form of `pderiv_mem_degLe`: `∂_i (degLe F N D) ⊆ degLe F N (D - 1)`. -/
theorem pderiv_mem_degLe_sub {F : Type} [Field F] {N D : Nat} (i : Fin N)
    {p : MvPolynomial (Fin N) F} (hp : p ∈ degLe F N D) :
    MvPolynomial.pderiv i p ∈ degLe F N (D - 1) := by
  cases D with
  | zero =>
      rw [pderiv_eq_zero_of_mem_degLe_zero i hp]
      exact Submodule.zero_mem _
  | succ D => simpa using pderiv_mem_degLe i hp

/-- Every polynomial of total degree `≤ D` is a linear combination of the monomials `x^μ` with
`μ ∈ monosLE univ D`. -/
theorem mem_span_monomials_of_mem_degLe {F : Type} [Field F] {N D : Nat}
    {p : MvPolynomial (Fin N) F} (hp : p ∈ degLe F N D) :
    p ∈ Submodule.span F ((fun μ => MvPolynomial.monomial μ (1 : F)) ''
      (↑(monosLE (Finset.univ : Finset (Fin N)) D) : Set (Fin N →₀ ℕ))) := by
  rw [MvPolynomial.as_sum p]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hdeg := (mem_degLe_iff.mp hp) μ hμ
  rw [show MvPolynomial.monomial μ (p.coeff μ) = p.coeff μ • MvPolynomial.monomial μ (1 : F) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨μ, mem_monosLE.mpr ⟨Finset.subset_univ _, hdeg⟩, rfl⟩

/-- **Dimension of bounded-degree polynomials:** `dim F[x]_{≤ D} ≤ C(N + D, N)`. -/
theorem finrank_degLe_le (F : Type) [Field F] (N D : Nat) :
    Module.finrank F (degLe F N D) ≤ Nat.choose (N + D) N := by
  classical
  have hset : (fun μ => MvPolynomial.monomial μ (1 : F)) ''
      (↑(monosLE (Finset.univ : Finset (Fin N)) D) : Set (Fin N →₀ ℕ)) =
      (((monosLE (Finset.univ : Finset (Fin N)) D).image
        fun μ => MvPolynomial.monomial μ (1 : F)) : Set (MvPolynomial (Fin N) F)) := by
    rw [Finset.coe_image]
  have hfin : Module.Finite F (Submodule.span F (((monosLE (Finset.univ : Finset (Fin N)) D).image
      fun μ => MvPolynomial.monomial μ (1 : F)) : Set (MvPolynomial (Fin N) F))) :=
    Module.Finite.span_of_finite F (Finset.finite_toSet _)
  calc Module.finrank F (degLe F N D)
      ≤ Module.finrank F (Submodule.span F (((monosLE (Finset.univ : Finset (Fin N)) D).image
          fun μ => MvPolynomial.monomial μ (1 : F)) : Set (MvPolynomial (Fin N) F))) :=
        Submodule.finrank_mono fun p hp => hset ▸ mem_span_monomials_of_mem_degLe hp
    _ ≤ ((monosLE (Finset.univ : Finset (Fin N)) D).image fun μ => MvPolynomial.monomial μ (1 : F)).card :=
        finrank_span_finset_le_card _
    _ ≤ (monosLE (Finset.univ : Finset (Fin N)) D).card := Finset.card_image_le
    _ = Nat.choose (N + D) N := by
        rw [card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]

/-- `degLe F N 0` is the space of constants, i.e. the unit submodule `1`. -/
theorem degLe_zero_eq_one (F : Type) [Field F] (N : Nat) :
    degLe F N 0 = (1 : Submodule F (MvPolynomial (Fin N) F)) := by
  ext p
  rw [MvPolynomial.mem_restrictTotalDegree, Submodule.mem_one, Nat.le_zero,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C, MvPolynomial.algebraMap_eq]
  constructor
  · intro h
    exact ⟨p.coeff 0, h.symm⟩
  · rintro ⟨y, rfl⟩
    simp

/-! ## Section 3: Shifted partial-derivative spaces -/

/-- The **shifted partial-derivative space** `⟨∂^{=k} f⟩_{≤ ℓ}` (Kayal 2012; GKKS 2014): the
`F`-span of all products `m · ∂_w f` with `deg m ≤ ℓ` and `w` a `k`-tuple of variables, realized
as the submodule product `degLe F N ℓ * pdSpaceEq F k f`. -/
noncomputable def spdSpace (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) : Submodule F (MvPolynomial (Fin N) F) :=
  degLe F N ℓ * pdSpaceEq F k f

/-- The **shifted partial-derivative dimension** `dim ⟨∂^{=k} f⟩_{≤ ℓ}`. -/
noncomputable def spdDim (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) : Nat :=
  Module.finrank F (spdSpace F k ℓ f)

/-- `spdSpace F k ℓ f` is finite-dimensional. -/
instance spdSpace_finite (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) : Module.Finite F (spdSpace F k ℓ f) := by
  rw [Module.Finite.iff_fg]
  refine Submodule.FG.mul ?_ ?_
  · exact Module.Finite.iff_fg.mp inferInstance
  · exact Submodule.fg_span (Set.finite_range _)

/-- A product `m * p` with `m ∈ degLe F N ℓ` and `p ∈ pdSpaceEq F k f` lies in `spdSpace F k ℓ f`. -/
theorem mul_mem_spdSpace {F : Type} [Field F] {N k ℓ : Nat} {f m p : MvPolynomial (Fin N) F}
    (hm : m ∈ degLe F N ℓ) (hp : p ∈ pdSpaceEq F k f) :
    m * p ∈ spdSpace F k ℓ f :=
  Submodule.mul_mem_mul hm hp

/-- Every shifted derivative `m · ∂_w f` with `deg m ≤ ℓ` lies in `spdSpace F k ℓ f`. -/
theorem mul_tuplePDeriv_mem_spdSpace {F : Type} [Field F] {N k ℓ : Nat}
    {m : MvPolynomial (Fin N) F} (hm : m.totalDegree ≤ ℓ) (w : Fin k → Fin N)
    (f : MvPolynomial (Fin N) F) :
    m * tuplePDeriv w f ∈ spdSpace F k ℓ f :=
  mul_mem_spdSpace ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hm)
    (tuplePDeriv_mem_pdSpaceEq w f)

/-- Every monomial shift `x^μ · ∂_S f` of a multilinear derivative with `deg μ ≤ ℓ` and
`|S| = k` lies in `spdSpace F k ℓ f`. -/
theorem monomial_mul_subsetPDeriv_mem_spdSpace {F : Type} [Field F] {N k ℓ : Nat}
    {μ : Fin N →₀ ℕ} (hμ : μ.degree ≤ ℓ) {S : Finset (Fin N)} (hS : S.card = k)
    (f : MvPolynomial (Fin N) F) :
    MvPolynomial.monomial μ (1 : F) * subsetPDeriv S f ∈ spdSpace F k ℓ f :=
  mul_mem_spdSpace (monomial_mem_degLe hμ 1) (subsetPDeriv_mem_pdSpaceEq hS f)

/-- **Generator description:** `spdSpace F k ℓ f` is exactly the `F`-span of the shifted
derivatives `{ m · ∂_w f | deg m ≤ ℓ, w : Fin k → Fin N }`. -/
theorem spdSpace_eq_span (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) :
    spdSpace F k ℓ f = Submodule.span F {g | ∃ m : MvPolynomial (Fin N) F,
      ∃ w : Fin k → Fin N, m.totalDegree ≤ ℓ ∧ g = m * tuplePDeriv w f} := by
  apply le_antisymm
  · rw [spdSpace, Submodule.mul_le]
    intro m hm p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span ⟨m, w, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hm, rfl⟩
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  · rw [Submodule.span_le]
    rintro _ ⟨m, w, hm, rfl⟩
    exact mul_tuplePDeriv_mem_spdSpace hm w f

/-- **Zero shift recovers plain partial derivatives:** `spdSpace F k 0 f = pdSpaceEq F k f`. -/
theorem spdSpace_zero_shift (F : Type) [Field F] {N : Nat} (k : Nat)
    (f : MvPolynomial (Fin N) F) :
    spdSpace F k 0 f = pdSpaceEq F k f := by
  rw [spdSpace, degLe_zero_eq_one, one_mul]

/-- `spdDim F k 0 f = pdDimEq F k f`. -/
theorem spdDim_zero_shift (F : Type) [Field F] {N : Nat} (k : Nat)
    (f : MvPolynomial (Fin N) F) :
    spdDim F k 0 f = pdDimEq F k f := by
  rw [spdDim, spdSpace_zero_shift]
  rfl

/-- `spdSpace F k ℓ f` is monotone in the shift degree `ℓ`. -/
theorem spdSpace_mono_shift (F : Type) [Field F] {N : Nat} (k : Nat) {ℓ ℓ' : Nat}
    (h : ℓ ≤ ℓ') (f : MvPolynomial (Fin N) F) :
    spdSpace F k ℓ f ≤ spdSpace F k ℓ' f := by
  rw [spdSpace, Submodule.mul_le]
  intro m hm p hp
  exact Submodule.mul_mem_mul (degLe_mono h hm) hp

/-- `spdDim F k ℓ f` is monotone in the shift degree `ℓ`. -/
theorem spdDim_mono_shift (F : Type) [Field F] {N : Nat} (k : Nat) {ℓ ℓ' : Nat}
    (h : ℓ ≤ ℓ') (f : MvPolynomial (Fin N) F) :
    spdDim F k ℓ f ≤ spdDim F k ℓ' f :=
  Submodule.finrank_mono (spdSpace_mono_shift F k h f)

/-- The plain derivative space embeds into every shifted space:
`pdSpaceEq F k f ≤ spdSpace F k ℓ f`, so `pdDimEq F k f ≤ spdDim F k ℓ f`. -/
theorem pdDimEq_le_spdDim (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f : MvPolynomial (Fin N) F) :
    pdDimEq F k f ≤ spdDim F k ℓ f := by
  rw [← spdDim_zero_shift]
  exact spdDim_mono_shift F k (Nat.zero_le ℓ) f

/-- `spdSpace F k ℓ 0 = ⊥`. -/
@[simp] theorem spdSpace_zero (F : Type) [Field F] {N : Nat} (k ℓ : Nat) :
    spdSpace F k ℓ (0 : MvPolynomial (Fin N) F) = ⊥ := by
  rw [spdSpace, pdSpaceEq_zero, Submodule.mul_bot]

/-- `spdDim F k ℓ 0 = 0`. -/
@[simp] theorem spdDim_zero (F : Type) [Field F] {N : Nat} (k ℓ : Nat) :
    spdDim F k ℓ (0 : MvPolynomial (Fin N) F) = 0 := by
  rw [spdDim, spdSpace_zero, finrank_bot]

/-- Subspace subadditivity: `spdSpace F k ℓ (f + g) ≤ spdSpace F k ℓ f ⊔ spdSpace F k ℓ g`. -/
theorem spdSpace_add_le (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f g : MvPolynomial (Fin N) F) :
    spdSpace F k ℓ (f + g) ≤ spdSpace F k ℓ f ⊔ spdSpace F k ℓ g := by
  rw [spdSpace, spdSpace, spdSpace, ← Submodule.mul_sup, Submodule.mul_le]
  intro m hm p hp
  exact Submodule.mul_mem_mul hm (pdSpaceEq_add_le F k f g hp)

/-- `finrank (A ⊔ B) ≤ finrank A + finrank B` for finite-dimensional submodules. -/
theorem finrank_sup_le_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) [Module.Finite F A] [Module.Finite F B] :
    Module.finrank F (↥(A ⊔ B)) ≤ Module.finrank F A + Module.finrank F B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- **Subadditivity of the shifted partial-derivative dimension:**
`spdDim F k ℓ (f + g) ≤ spdDim F k ℓ f + spdDim F k ℓ g`. -/
theorem spdDim_add_le (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (f g : MvPolynomial (Fin N) F) :
    spdDim F k ℓ (f + g) ≤ spdDim F k ℓ f + spdDim F k ℓ g :=
  (Submodule.finrank_mono (spdSpace_add_le F k ℓ f g)).trans
    (finrank_sup_le_add (spdSpace F k ℓ f) (spdSpace F k ℓ g))

/-- Scalar multiplication cannot enlarge the shifted space. -/
theorem spdSpace_smul_le (F : Type) [Field F] {N : Nat} (k ℓ : Nat) (c : F)
    (f : MvPolynomial (Fin N) F) :
    spdSpace F k ℓ (c • f) ≤ spdSpace F k ℓ f := by
  rw [spdSpace, Submodule.mul_le]
  intro m hm p hp
  exact Submodule.mul_mem_mul hm (pdSpaceEq_smul_le F k c f hp)

/-- Multiplication by a constant polynomial cannot increase `spdDim`. -/
theorem spdDim_C_mul_le (F : Type) [Field F] {N : Nat} (k ℓ : Nat) (c : F)
    (f : MvPolynomial (Fin N) F) :
    spdDim F k ℓ (MvPolynomial.C c * f) ≤ spdDim F k ℓ f := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.finrank_mono (spdSpace_smul_le F k ℓ c f)

/-- List-sum subadditivity of `spdDim`. -/
theorem spdDim_list_sum_le (F : Type) [Field F] {N : Nat} (k ℓ : Nat)
    (ps : List (MvPolynomial (Fin N) F)) :
    spdDim F k ℓ ps.sum ≤ (ps.map (spdDim F k ℓ)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (spdDim_add_le F k ℓ p tl.sum).trans (Nat.add_le_add_left ih _)

/-- A list of polynomials, each of shifted dimension at most `B`, sums to a polynomial of shifted
dimension at most `length * B`. -/
theorem spdDim_list_sum_le_mul (F : Type) [Field F] {N : Nat} (k ℓ B : Nat)
    (ps : List (MvPolynomial (Fin N) F)) (h : ∀ p ∈ ps, spdDim F k ℓ p ≤ B) :
    spdDim F k ℓ ps.sum ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.length_cons]
      have h1 := h p (by simp)
      have h2 := ih fun q hq => h q (by simp [hq])
      calc spdDim F k ℓ (p + tl.sum) ≤ spdDim F k ℓ p + spdDim F k ℓ tl.sum :=
            spdDim_add_le F k ℓ p tl.sum
        _ ≤ B + tl.length * B := Nat.add_le_add h1 h2
        _ = (tl.length + 1) * B := by ring

/-! ## Section 4: Shifted derivatives of products of low-degree polynomials -/

open Classical in
/-- The generators `(∏ j ∈ A, Q j) · x^μ` with `|A| = m` and `deg μ ≤ D`. -/
noncomputable def prodShiftGens {F : Type} [Field F] {N a : Nat}
    (Q : Fin a → MvPolynomial (Fin N) F) (m D : Nat) : Finset (MvPolynomial (Fin N) F) :=
  (((Finset.univ : Finset (Fin a)).powersetCard m) ×ˢ (monosLE Finset.univ D)).image
    fun p => (∏ j ∈ p.1, Q j) * MvPolynomial.monomial p.2 (1 : F)

/-- The span of `prodShiftGens Q m D`: all `F`-combinations of `(∏ j ∈ A, Q j) · g` with
`|A| = m` and `deg g ≤ D`. -/
noncomputable def prodShiftSpan (F : Type) [Field F] {N a : Nat}
    (Q : Fin a → MvPolynomial (Fin N) F) (m D : Nat) : Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F (prodShiftGens Q m D : Set (MvPolynomial (Fin N) F))

/-- Membership in `prodShiftGens Q m D`. -/
theorem mem_prodShiftGens {F : Type} [Field F] {N a : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} {m D : Nat} {x : MvPolynomial (Fin N) F} :
    x ∈ prodShiftGens Q m D ↔ ∃ A : Finset (Fin a), ∃ μ : Fin N →₀ ℕ,
      A.card = m ∧ μ.degree ≤ D ∧ x = (∏ j ∈ A, Q j) * MvPolynomial.monomial μ (1 : F) := by
  simp only [prodShiftGens, Finset.mem_image]
  constructor
  · rintro ⟨⟨A, μ⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, mem_monosLE] at hp
    exact ⟨A, μ, hp.1.2, hp.2.2, rfl⟩
  · rintro ⟨A, μ, hA, hμ, rfl⟩
    refine ⟨(A, μ), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, mem_monosLE]
    exact ⟨⟨Finset.subset_univ _, hA⟩, Finset.subset_univ _, hμ⟩

/-- `prodShiftSpan F Q m D` is finite-dimensional. -/
theorem prodShiftSpan_finite (F : Type) [Field F] {N a : Nat}
    (Q : Fin a → MvPolynomial (Fin N) F) (m D : Nat) :
    Module.Finite F (prodShiftSpan F Q m D) :=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)

/-- **Dimension count:** `dim prodShiftSpan F Q m D ≤ C(a, m) · C(N + D, N)`. -/
theorem finrank_prodShiftSpan_le (F : Type) [Field F] {N a : Nat}
    (Q : Fin a → MvPolynomial (Fin N) F) (m D : Nat) :
    Module.finrank F (prodShiftSpan F Q m D) ≤ Nat.choose a m * Nat.choose (N + D) N := by
  classical
  calc Module.finrank F (prodShiftSpan F Q m D) ≤ (prodShiftGens Q m D).card :=
        finrank_span_finset_le_card _
    _ ≤ (((Finset.univ : Finset (Fin a)).powersetCard m) ×ˢ
          (monosLE (Finset.univ : Finset (Fin N)) D)).card := Finset.card_image_le
    _ = Nat.choose a m * Nat.choose (N + D) N := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]

/-- `(∏ j ∈ A, Q j) · g ∈ prodShiftSpan F Q m D` whenever `|A| = m` and `deg g ≤ D`. -/
theorem prod_mul_mem_prodShiftSpan {F : Type} [Field F] {N a : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} {m D : Nat} {A : Finset (Fin a)} (hA : A.card = m)
    {g : MvPolynomial (Fin N) F} (hg : g ∈ degLe F N D) :
    (∏ j ∈ A, Q j) * g ∈ prodShiftSpan F Q m D := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (mem_span_monomials_of_mem_degLe hg)
  · intro x hx
    obtain ⟨μ, hμ, rfl⟩ := hx
    exact Submodule.subset_span (Finset.mem_coe.mpr (mem_prodShiftGens.mpr
      ⟨A, μ, hA, (mem_monosLE.mp (Finset.mem_coe.mp hμ)).2, rfl⟩))
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- Multiplying by a polynomial of degree `≤ ℓ` maps `prodShiftSpan F Q m D` into
`prodShiftSpan F Q m (ℓ + D)`. -/
theorem degLe_mul_mem_prodShiftSpan {F : Type} [Field F] {N a : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} {m D ℓ : Nat} {g x : MvPolynomial (Fin N) F}
    (hg : g ∈ degLe F N ℓ) (hx : x ∈ prodShiftSpan F Q m D) :
    g * x ∈ prodShiftSpan F Q m (ℓ + D) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨A, μ, hA, hμ, rfl⟩ := mem_prodShiftGens.mp (Finset.mem_coe.mp hy)
    rw [mul_left_comm]
    exact prod_mul_mem_prodShiftSpan hA (mul_mem_degLe hg (monomial_mem_degLe hμ 1))
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hy

/-- **Leibniz step (`m + 1 → m`):** if every `Q j` has total degree `≤ t`, a partial derivative
maps `prodShiftSpan F Q (m + 1) D` into `prodShiftSpan F Q m (D + (t - 1))`. -/
theorem pderiv_mem_prodShiftSpan_succ {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) (i : Fin N)
    {m D : Nat} {x : MvPolynomial (Fin N) F} (hx : x ∈ prodShiftSpan F Q (m + 1) D) :
    MvPolynomial.pderiv i x ∈ prodShiftSpan F Q m (D + (t - 1)) := by
  classical
  have hQmem : ∀ j, Q j ∈ degLe F N t := fun j =>
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hQ j)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨A, μ, hA, hμ, rfl⟩ := mem_prodShiftGens.mp (Finset.mem_coe.mp hy)
    have hM : MvPolynomial.monomial μ (1 : F) ∈ degLe F N D := monomial_mem_degLe hμ 1
    rw [Derivation.leibniz, pderiv_finset_prod, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj => ?_)
    · -- The term `(∏ A Q) · ∂M`: peel off one factor `Q j₀` and absorb it into the shift.
      obtain ⟨j₀, hj₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      rw [← Finset.mul_prod_erase A Q hj₀, mul_comm (Q j₀), mul_assoc]
      have hcard : (A.erase j₀).card = m := by rw [Finset.card_erase_of_mem hj₀, hA]; omega
      refine prod_mul_mem_prodShiftSpan hcard ?_
      cases D with
      | zero =>
          rw [pderiv_eq_zero_of_mem_degLe_zero i hM, mul_zero]
          exact Submodule.zero_mem _
      | succ D' =>
          exact degLe_mono (by omega) (mul_mem_degLe (hQmem j₀) (pderiv_mem_degLe i hM))
    · -- The terms `M · ∂Q_j · ∏ (A \ j) Q`.
      have hcard : (A.erase j).card = m := by rw [Finset.card_erase_of_mem hj, hA]; omega
      rw [show MvPolynomial.monomial μ (1 : F) *
          (MvPolynomial.pderiv i (Q j) * ∏ l ∈ A.erase j, Q l) =
          (∏ l ∈ A.erase j, Q l) * (MvPolynomial.pderiv i (Q j) * MvPolynomial.monomial μ 1) by
        ring]
      refine prod_mul_mem_prodShiftSpan hcard ?_
      rw [Nat.add_comm D]
      exact mul_mem_degLe (pderiv_mem_degLe_sub i (hQmem j)) hM
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [pderiv_smul]
    exact Submodule.smul_mem _ c hy

/-- **Leibniz step at `m = 0`:** a partial derivative maps `prodShiftSpan F Q 0 D` (plain
polynomials of degree `≤ D`) into `prodShiftSpan F Q 0 (D + (t - 1))`. -/
theorem pderiv_mem_prodShiftSpan_zero {F : Type} [Field F] {N a : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (t : Nat) (i : Fin N) {D : Nat}
    {x : MvPolynomial (Fin N) F} (hx : x ∈ prodShiftSpan F Q 0 D) :
    MvPolynomial.pderiv i x ∈ prodShiftSpan F Q 0 (D + (t - 1)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨A, μ, hA, hμ, rfl⟩ := mem_prodShiftGens.mp (Finset.mem_coe.mp hy)
    rw [Finset.card_eq_zero.mp hA, Finset.prod_empty, one_mul]
    have h := prod_mul_mem_prodShiftSpan (Q := Q) (A := ∅) (m := 0) (D := D + (t - 1)) rfl
      (degLe_mono (by omega) (pderiv_mem_degLe_sub i (monomial_mem_degLe hμ (1 : F))))
    rwa [Finset.prod_empty, one_mul] at h
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [pderiv_smul]
    exact Submodule.smul_mem _ c hy

/-- Uniform Leibniz step: `∂_i` maps `prodShiftSpan F Q (a - r) D` into
`prodShiftSpan F Q (a - (r + 1)) (D + (t - 1))`. -/
theorem pderiv_mem_prodShiftSpan_sub {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) (i : Fin N)
    {r D : Nat} {x : MvPolynomial (Fin N) F} (hx : x ∈ prodShiftSpan F Q (a - r) D) :
    MvPolynomial.pderiv i x ∈ prodShiftSpan F Q (a - (r + 1)) (D + (t - 1)) := by
  rcases Nat.lt_or_ge r a with h | h
  · rw [show a - r = (a - (r + 1)) + 1 by omega] at hx
    exact pderiv_mem_prodShiftSpan_succ hQ i hx
  · rw [show a - r = 0 by omega] at hx
    rw [show a - (r + 1) = 0 by omega]
    exact pderiv_mem_prodShiftSpan_zero t i hx

/-- **GKKS derivative structure of a product:** for `a` polynomials of total degree `≤ t`, every
`r`-th order partial derivative of `∏ j, Q j` lies in `prodShiftSpan F Q (a - r) (r * (t - 1))`,
i.e. in the span of `(∏ j ∈ A, Q j) · g` with `|A| = a - r` and `deg g ≤ r(t - 1)`. -/
theorem tuplePDeriv_prod_mem {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) :
    ∀ {r : Nat} (w : Fin r → Fin N),
      tuplePDeriv w (∏ j, Q j) ∈ prodShiftSpan F Q (a - r) (r * (t - 1))
  | 0, w => by
      simp only [tuplePDeriv_zero, Nat.sub_zero, Nat.zero_mul]
      have h := prod_mul_mem_prodShiftSpan (Q := Q) (A := Finset.univ) (m := a) (D := 0)
        (by simp) (one_mem_degLe (F := F) (N := N) (D := 0))
      rwa [mul_one] at h
  | r + 1, w => by
      rw [tuplePDeriv_succ, show (r + 1) * (t - 1) = r * (t - 1) + (t - 1) by ring]
      exact pderiv_mem_prodShiftSpan_sub hQ (w 0) (tuplePDeriv_prod_mem hQ fun j => w j.succ)

/-- The whole shifted space of a product lies in `prodShiftSpan F Q (a - k) (ℓ + k(t - 1))`. -/
theorem spdSpace_prod_le {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) (k ℓ : Nat) :
    spdSpace F k ℓ (∏ j, Q j) ≤ prodShiftSpan F Q (a - k) (ℓ + k * (t - 1)) := by
  rw [spdSpace, Submodule.mul_le]
  intro g hg p hp
  have hp' : p ∈ prodShiftSpan F Q (a - k) (k * (t - 1)) := by
    refine (Submodule.span_le.mpr ?_) hp
    rintro _ ⟨w, rfl⟩
    exact tuplePDeriv_prod_mem hQ w
  exact degLe_mul_mem_prodShiftSpan hg hp'

/-- **Shifted-PD upper bound for a product of `a` polynomials of degree `≤ t`:**
`spdDim F k ℓ (∏ j, Q j) ≤ C(a, a - k) · C(N + ℓ + k(t - 1), N)` for every `k` and `ℓ`. -/
theorem spdDim_prod_le {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) (k ℓ : Nat) :
    spdDim F k ℓ (∏ j, Q j) ≤
      Nat.choose a (a - k) * Nat.choose (N + ℓ + k * (t - 1)) N := by
  have := prodShiftSpan_finite F Q (a - k) (ℓ + k * (t - 1))
  calc spdDim F k ℓ (∏ j, Q j)
      ≤ Module.finrank F (prodShiftSpan F Q (a - k) (ℓ + k * (t - 1))) :=
        Submodule.finrank_mono (spdSpace_prod_le hQ k ℓ)
    _ ≤ Nat.choose a (a - k) * Nat.choose (N + (ℓ + k * (t - 1))) N :=
        finrank_prodShiftSpan_le F Q (a - k) (ℓ + k * (t - 1))
    _ = Nat.choose a (a - k) * Nat.choose (N + ℓ + k * (t - 1)) N := by rw [Nat.add_assoc]

/-- **GKKS product-of-degree-`t` bound (`k ≤ a`):**
`spdDim F k ℓ (∏ j, Q j) ≤ C(a, k) · C(N + ℓ + k(t - 1), N)`. -/
theorem spdDim_prod_degT_le {F : Type} [Field F] {N a t : Nat}
    {Q : Fin a → MvPolynomial (Fin N) F} (hQ : ∀ j, (Q j).totalDegree ≤ t) {k : Nat} (hk : k ≤ a)
    (ℓ : Nat) :
    spdDim F k ℓ (∏ j, Q j) ≤ Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N := by
  have h := spdDim_prod_le hQ k ℓ
  rwa [Nat.choose_symm hk] at h

/-- For a constant family `Q j = q` all products of `m` factors coincide, so
`dim prodShiftSpan F (fun _ => q) m D ≤ C(N + D, N)`. -/
theorem finrank_prodShiftSpan_const_le (F : Type) [Field F] {N a : Nat}
    (q : MvPolynomial (Fin N) F) (m D : Nat) :
    Module.finrank F (prodShiftSpan F (fun _ : Fin a => q) m D) ≤ Nat.choose (N + D) N := by
  have hle : prodShiftSpan F (fun _ : Fin a => q) m D ≤
      (degLe F N D).map (LinearMap.mulLeft F (q ^ m)) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨A, μ, hA, hμ, rfl⟩ := mem_prodShiftGens.mp (Finset.mem_coe.mp hx)
    refine Submodule.mem_map.mpr ⟨MvPolynomial.monomial μ (1 : F), monomial_mem_degLe hμ 1, ?_⟩
    rw [LinearMap.mulLeft_apply, Finset.prod_const, hA]
  calc Module.finrank F (prodShiftSpan F (fun _ : Fin a => q) m D)
      ≤ Module.finrank F ((degLe F N D).map (LinearMap.mulLeft F (q ^ m))) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank F (degLe F N D) := Submodule.finrank_map_le _ _
    _ ≤ Nat.choose (N + D) N := finrank_degLe_le F N D

/-- **Kayal's power bound:** for `deg q ≤ t`, every scaled power `c · q ^ e` satisfies
`spdDim F k ℓ (C c * q ^ e) ≤ C(N + ℓ + k(t - 1), N)`, for every `k`, `ℓ` and `e`. -/
theorem spdDim_C_mul_pow_le {F : Type} [Field F] {N t : Nat} {q : MvPolynomial (Fin N) F}
    (hq : q.totalDegree ≤ t) (c : F) (e k ℓ : Nat) :
    spdDim F k ℓ (MvPolynomial.C c * q ^ e) ≤ Nat.choose (N + ℓ + k * (t - 1)) N := by
  refine (spdDim_C_mul_le F k ℓ c _).trans ?_
  have hprod : q ^ e = ∏ _j : Fin e, q := by rw [Fin.prod_const]
  have := prodShiftSpan_finite F (fun _ : Fin e => q) (e - k) (ℓ + k * (t - 1))
  rw [hprod]
  calc spdDim F k ℓ (∏ _j : Fin e, q)
      ≤ Module.finrank F (prodShiftSpan F (fun _ : Fin e => q) (e - k) (ℓ + k * (t - 1))) :=
        Submodule.finrank_mono (spdSpace_prod_le (Q := fun _ : Fin e => q) (fun _ => hq) k ℓ)
    _ ≤ Nat.choose (N + (ℓ + k * (t - 1))) N := finrank_prodShiftSpan_const_le F q _ _
    _ = Nat.choose (N + ℓ + k * (t - 1)) N := by rw [Nat.add_assoc]

/-! ## Section 5: Depth-4 `ΣΠΣΠ^{[t]}` and sum-of-powers `ΣΛΣΠ^{[t]}` circuits -/

/-- `C(b, b - k) ≤ C(a, k)` whenever `b ≤ a` and `k ≤ a`: the per-gate product-fan-in factor of a
gate with `b ≤ a` factors is dominated by `C(a, k)`. -/
theorem choose_sub_le_choose {a b k : Nat} (hb : b ≤ a) (hk : k ≤ a) :
    Nat.choose b (b - k) ≤ Nat.choose a k := by
  rcases Nat.lt_or_ge b k with hkb | hkb
  · rw [show b - k = 0 by omega, Nat.choose_zero_right]
    exact Nat.choose_pos hk
  · rw [Nat.choose_symm hkb]
    exact Nat.choose_le_choose k hb

/-- A product gate `coeff · ∏ factors` of a depth-4 circuit; the factors are arbitrary
polynomials (the bottom `ΣΠ` layer is represented by the polynomials it computes). -/
structure SPSPGate (F : Type) [CommSemiring F] (N : Nat) where
  -- Scalar weight of the product gate.
  coeff : F
  -- The bottom-layer polynomials multiplied by the gate.
  factors : List (MvPolynomial (Fin N) F)

/-- Polynomial computed by an `SPSPGate`. -/
noncomputable def SPSPGate.eval {F : Type} [CommSemiring F] {N : Nat} (G : SPSPGate F N) :
    MvPolynomial (Fin N) F :=
  MvPolynomial.C G.coeff * G.factors.prod

/-- A **depth-4 `ΣΠΣΠ` circuit**: a top sum of product gates. -/
structure SigmaPiSigmaPi (F : Type) [CommSemiring F] (N : Nat) where
  -- The product gates summed at the output.
  gates : List (SPSPGate F N)

/-- Top fan-in (number of product gates) of a `SigmaPiSigmaPi` circuit. -/
def SigmaPiSigmaPi.size {F : Type} [CommSemiring F] {N : Nat} (C : SigmaPiSigmaPi F N) : Nat :=
  C.gates.length

/-- Polynomial computed by a `SigmaPiSigmaPi` circuit. -/
noncomputable def SigmaPiSigmaPi.eval {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPiSigmaPi F N) : MvPolynomial (Fin N) F :=
  (C.gates.map SPSPGate.eval).sum

/-- `ΣΠ^{[a]}ΣΠ^{[t]}` bounds: every product gate has at most `a` factors and every factor has
total degree at most `t`. -/
def SigmaPiSigmaPi.HasBounds {F : Type} [CommSemiring F] {N : Nat} (C : SigmaPiSigmaPi F N)
    (a t : Nat) : Prop :=
  ∀ G ∈ C.gates, G.factors.length ≤ a ∧ ∀ Q ∈ G.factors, Q.totalDegree ≤ t

/-- Semantic homogeneity at degree `d`: every product gate computes a homogeneous polynomial of
degree `d`. -/
def SigmaPiSigmaPi.IsHomogeneous {F : Type} [CommSemiring F] {N : Nat} (C : SigmaPiSigmaPi F N)
    (d : Nat) : Prop :=
  ∀ G ∈ C.gates, G.eval.IsHomogeneous d

/-- A homogeneous `SigmaPiSigmaPi` circuit computes a homogeneous polynomial. -/
theorem SigmaPiSigmaPi.eval_isHomogeneous {F : Type} [CommSemiring F] {N d : Nat}
    (C : SigmaPiSigmaPi F N) (hC : C.IsHomogeneous d) : C.eval.IsHomogeneous d := by
  unfold SigmaPiSigmaPi.eval
  have haux : ∀ gs : List (SPSPGate F N), (∀ G ∈ gs, G.eval.IsHomogeneous d) →
      (gs.map SPSPGate.eval).sum.IsHomogeneous d := by
    intro gs
    induction gs with
    | nil => intro _; exact MvPolynomial.isHomogeneous_zero _ _ d
    | cons G gs ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        exact (h G (by simp)).add (ih fun G' hG' => h G' (by simp [hG']))
  exact haux C.gates hC

/-- A list product is the `Fin`-indexed product of its entries. -/
theorem list_prod_eq_prod_get {R : Type*} [CommMonoid R] (l : List R) :
    l.prod = ∏ j : Fin l.length, l.get j := by
  conv_lhs => rw [← List.ofFn_get l]
  exact List.prod_ofFn

/-- **Per-gate shifted-PD bound:** a gate with at most `a` factors of degree `≤ t` satisfies
`spdDim F k ℓ G.eval ≤ C(a, k) · C(N + ℓ + k(t - 1), N)` whenever `k ≤ a`. -/
theorem spdDim_gate_le {F : Type} [Field F] {N a t k : Nat} (G : SPSPGate F N)
    (hlen : G.factors.length ≤ a) (hdeg : ∀ Q ∈ G.factors, Q.totalDegree ≤ t) (hk : k ≤ a)
    (ℓ : Nat) :
    spdDim F k ℓ G.eval ≤ Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N := by
  unfold SPSPGate.eval
  refine (spdDim_C_mul_le F k ℓ G.coeff _).trans ?_
  rw [list_prod_eq_prod_get]
  refine (spdDim_prod_le (Q := fun j => G.factors.get j) (fun j => hdeg _ (List.get_mem _ _))
    k ℓ).trans ?_
  exact Nat.mul_le_mul_right _ (choose_sub_le_choose hlen hk)

/-- **GKKS depth-4 upper bound (`spdDim_depth4_le`):** every `ΣΠ^{[a]}ΣΠ^{[t]}` circuit `C`
satisfies `spdDim F k ℓ C.eval ≤ C.size · C(a, k) · C(N + ℓ + k(t - 1), N)` for `k ≤ a`. -/
theorem spdDim_depth4_le {F : Type} [Field F] {N a t k : Nat} (C : SigmaPiSigmaPi F N)
    (hC : C.HasBounds a t) (hk : k ≤ a) (ℓ : Nat) :
    spdDim F k ℓ C.eval ≤ C.size * (Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N) := by
  unfold SigmaPiSigmaPi.eval SigmaPiSigmaPi.size
  refine (spdDim_list_sum_le_mul F k ℓ _ _ ?_).trans (by rw [List.length_map])
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨G, hG, rfl⟩ := hp
  exact spdDim_gate_le G (hC G hG).1 (hC G hG).2 hk ℓ

/-- A powering gate `coeff · base ^ exp` of a sum-of-powers (`ΣΛΣΠ`) circuit. -/
structure PowGate (F : Type) [CommSemiring F] (N : Nat) where
  -- Scalar weight of the gate.
  coeff : F
  -- The bottom polynomial being powered.
  base : MvPolynomial (Fin N) F
  -- The exponent.
  exp : Nat

/-- Polynomial computed by a `PowGate`. -/
noncomputable def PowGate.eval {F : Type} [CommSemiring F] {N : Nat} (G : PowGate F N) :
    MvPolynomial (Fin N) F :=
  MvPolynomial.C G.coeff * G.base ^ G.exp

/-- A **sum-of-powers circuit** `∑_i c_i · Q_i ^ {e_i}` (Kayal's `ΣΛΣΠ` model). -/
structure SigmaPowSigmaPi (F : Type) [CommSemiring F] (N : Nat) where
  -- The powering gates summed at the output.
  gates : List (PowGate F N)

/-- Top fan-in (number of powering gates) of a `SigmaPowSigmaPi` circuit. -/
def SigmaPowSigmaPi.size {F : Type} [CommSemiring F] {N : Nat} (C : SigmaPowSigmaPi F N) : Nat :=
  C.gates.length

/-- Polynomial computed by a `SigmaPowSigmaPi` circuit. -/
noncomputable def SigmaPowSigmaPi.eval {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPowSigmaPi F N) : MvPolynomial (Fin N) F :=
  (C.gates.map PowGate.eval).sum

/-- Bottom-degree bound: every powered polynomial has total degree at most `t`. -/
def SigmaPowSigmaPi.HasBottomDegree {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPowSigmaPi F N) (t : Nat) : Prop :=
  ∀ G ∈ C.gates, G.base.totalDegree ≤ t

/-- **Kayal's sum-of-powers upper bound:** every `ΣΛΣΠ^{[t]}` circuit `C` satisfies
`spdDim F k ℓ C.eval ≤ C.size · C(N + ℓ + k(t - 1), N)` for **every** `k` and `ℓ`. -/
theorem spdDim_sumPow_le {F : Type} [Field F] {N t : Nat} (C : SigmaPowSigmaPi F N)
    (hC : C.HasBottomDegree t) (k ℓ : Nat) :
    spdDim F k ℓ C.eval ≤ C.size * Nat.choose (N + ℓ + k * (t - 1)) N := by
  unfold SigmaPowSigmaPi.eval SigmaPowSigmaPi.size
  refine (spdDim_list_sum_le_mul F k ℓ _ _ ?_).trans (by rw [List.length_map])
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨G, hG, rfl⟩ := hp
  exact spdDim_C_mul_pow_le (hC G hG) G.coeff G.exp k ℓ

/-- Embed a sum-of-powers circuit into `SigmaPiSigmaPi` by expanding `q ^ e` into `e` equal
factors. -/
def SigmaPowSigmaPi.toSigmaPiSigmaPi {F : Type} [CommSemiring F] {N : Nat} (C : SigmaPowSigmaPi F N) :
    SigmaPiSigmaPi F N :=
  ⟨C.gates.map fun G => ⟨G.coeff, List.replicate G.exp G.base⟩⟩

/-- The embedding `toSigmaPiSigmaPi` preserves the size. -/
@[simp] theorem SigmaPowSigmaPi.toSigmaPiSigmaPi_size {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPowSigmaPi F N) : C.toSigmaPiSigmaPi.size = C.size := by
  simp [SigmaPowSigmaPi.toSigmaPiSigmaPi, SigmaPiSigmaPi.size, SigmaPowSigmaPi.size]

/-- The embedding `toSigmaPiSigmaPi` preserves the computed polynomial. -/
@[simp] theorem SigmaPowSigmaPi.toSigmaPiSigmaPi_eval {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPowSigmaPi F N) : C.toSigmaPiSigmaPi.eval = C.eval := by
  simp only [SigmaPowSigmaPi.toSigmaPiSigmaPi, SigmaPiSigmaPi.eval, SigmaPowSigmaPi.eval,
    List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  simp [SPSPGate.eval, PowGate.eval, List.prod_replicate]

/-- The embedding sends bottom degree `t` and exponents `≤ a` to `ΣΠ^{[a]}ΣΠ^{[t]}` bounds. -/
theorem SigmaPowSigmaPi.toSigmaPiSigmaPi_hasBounds {F : Type} [CommSemiring F] {N a t : Nat}
    (C : SigmaPowSigmaPi F N) (hC : C.HasBottomDegree t) (ha : ∀ G ∈ C.gates, G.exp ≤ a) :
    C.toSigmaPiSigmaPi.HasBounds a t := by
  intro G hG
  simp only [SigmaPowSigmaPi.toSigmaPiSigmaPi, List.mem_map] at hG
  obtain ⟨P, hP, rfl⟩ := hG
  refine ⟨by simpa using ha P hP, fun Q hQ => ?_⟩
  rw [List.eq_of_mem_replicate hQ]
  exact hC P hP

/-- For any `b ≤ a` and any `k : Nat` (even `k > a`), `C(b, b - k) ≤ max 1 (C(a, k))`. -/
theorem choose_sub_le_max_one_choose {a b k : Nat} (hb : b ≤ a) :
    Nat.choose b (b - k) ≤ max 1 (Nat.choose a k) := by
  rcases Nat.lt_or_ge b k with hkb | hkb
  · rw [show b - k = 0 by omega, Nat.choose_zero_right]
    exact le_max_left _ _
  · rw [Nat.choose_symm hkb]
    exact (Nat.choose_le_choose k hb).trans (le_max_right _ _)

/-- **Unrestricted-`k` GKKS depth-4 upper bound (`spdDim_sigmaPiSigmaPi_le`):** every
`ΣΠ^{[a]}ΣΠ^{[t]}` circuit `C` satisfies
`spdDim F k ℓ C.eval ≤ C.size * (max 1 (Nat.choose a k) * Nat.choose (N + ℓ + k * (t - 1)) N)`
for every `k` and `ℓ` (without requiring `k ≤ a`). -/
theorem spdDim_sigmaPiSigmaPi_le {F : Type} [Field F] {N a t : Nat} (C : SigmaPiSigmaPi F N)
    (hC : C.HasBounds a t) (k ℓ : Nat) :
    spdDim F k ℓ C.eval ≤
      C.size * (max 1 (Nat.choose a k) * Nat.choose (N + ℓ + k * (t - 1)) N) := by
  unfold SigmaPiSigmaPi.eval SigmaPiSigmaPi.size
  refine (spdDim_list_sum_le_mul F k ℓ _ _ ?_).trans (by rw [List.length_map])
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨G, hG, rfl⟩ := hp
  unfold SPSPGate.eval
  refine (spdDim_C_mul_le F k ℓ G.coeff _).trans ?_
  rw [list_prod_eq_prod_get]
  refine (spdDim_prod_le (Q := fun j => G.factors.get j)
    (fun j => (hC G hG).2 _ (List.get_mem _ _)) k ℓ).trans ?_
  exact Nat.mul_le_mul_right _ (choose_sub_le_max_one_choose (hC G hG).1)

/-! ## Section 6: Greedy factor merging for degree-sum-bounded `ΣΠΣΠ^{[t]}` circuits -/

/-- Auxiliary accumulator loop for greedy factor merging: maintains a running product `acc` of
degree budget `accDeg ≤ t`, flushing it whenever adding the next factor would exceed `t`. -/
noncomputable def greedyMergeLoop {F : Type} [CommSemiring F] {N : Nat} (t : Nat) :
    MvPolynomial (Fin N) F → Nat → List (MvPolynomial (Fin N) F × Nat) →
      List (MvPolynomial (Fin N) F × Nat)
  | acc, accDeg, [] => [(acc, accDeg)]
  | acc, accDeg, (p, d) :: rest =>
      if accDeg + d ≤ t then
        greedyMergeLoop t (acc * p) (accDeg + d) rest
      else
        (acc, accDeg) :: greedyMergeLoop t p d rest

/-- Predicate asserting that every adjacent pair of entries in a list of `(poly, deg)` pairs has
degree sum strictly greater than `t`. -/
def AdjSumGt {F : Type} [CommSemiring F] {N : Nat} (t : Nat) :
    List (MvPolynomial (Fin N) F × Nat) → Prop
  | [] => True
  | [_] => True
  | (_, d₁) :: (p₂, d₂) :: rest => t < d₁ + d₂ ∧ AdjSumGt t ((p₂, d₂) :: rest)

/-- `greedyMergeLoop` preserves the product of polynomials, sum of degrees, per-entry degree
bounds, and establishes `AdjSumGt t` on the output. -/
theorem greedyMergeLoop_spec {F : Type} [CommSemiring F] {N : Nat} (t : Nat) :
    ∀ (xs : List (MvPolynomial (Fin N) F × Nat)) (acc : MvPolynomial (Fin N) F) (accDeg : Nat),
      acc.totalDegree ≤ accDeg → accDeg ≤ t →
      (∀ pair ∈ xs, pair.1.totalDegree ≤ pair.2 ∧ pair.2 ≤ t) →
      let out := greedyMergeLoop t acc accDeg xs
      (out.map Prod.fst).prod = acc * (xs.map Prod.fst).prod ∧
      (out.map Prod.snd).sum = accDeg + (xs.map Prod.snd).sum ∧
      (∀ pair ∈ out, pair.1.totalDegree ≤ pair.2 ∧ pair.2 ≤ t) ∧
      AdjSumGt t out ∧
      (∀ p₀ d₀ rest, out = (p₀, d₀) :: rest → accDeg ≤ d₀)
  | [], acc, accDeg, hacc, hle, _ => by
      refine ⟨by simp [greedyMergeLoop], by simp [greedyMergeLoop], ?_, by simp [greedyMergeLoop, AdjSumGt], ?_⟩
      · intro pair hpair
        simp only [greedyMergeLoop, List.mem_singleton] at hpair
        rcases hpair with rfl
        exact ⟨hacc, hle⟩
      · intro p₀ d₀ rest heq
        simp only [greedyMergeLoop, List.cons.injEq, Prod.mk.injEq] at heq
        exact heq.1.2 ▸ le_rfl
  | (p, d) :: rest, acc, accDeg, hacc, hle, hxs => by
      have hp : p.totalDegree ≤ d ∧ d ≤ t := hxs (p, d) (by simp)
      have hrest : ∀ pair ∈ rest, pair.1.totalDegree ≤ pair.2 ∧ pair.2 ≤ t :=
        fun pair h => hxs pair (by simp [h])
      simp only [greedyMergeLoop]
      split_ifs with hsum
      · have hmul : (acc * p).totalDegree ≤ accDeg + d :=
          (MvPolynomial.totalDegree_mul acc p).trans (Nat.add_le_add hacc hp.1)
        obtain ⟨hprod, hdegsum, hmem, hadj, hhead⟩ :=
          greedyMergeLoop_spec t rest (acc * p) (accDeg + d) hmul hsum hrest
        refine ⟨?_, ?_, hmem, hadj, fun p₀ d₀ r heq => Nat.le_trans (Nat.le_add_right _ _)
          (hhead p₀ d₀ r heq)⟩
        · simp only [List.map_cons, List.prod_cons, hprod, mul_assoc]
        · simp only [List.map_cons, List.sum_cons, hdegsum]; omega
      · obtain ⟨hprod, hdegsum, hmem, hadj, hhead⟩ :=
          greedyMergeLoop_spec t rest p d hp.1 hp.2 hrest
        refine ⟨?_, ?_, ?_, ?_, fun p₀ d₀ r heq => ?_⟩
        · simp only [List.map_cons, List.prod_cons, hprod]
        · simp only [List.map_cons, List.sum_cons, hdegsum]
        · intro pair hpair
          rcases List.mem_cons.mp hpair with rfl | hpair
          · exact ⟨hacc, hle⟩
          · exact hmem pair hpair
        · cases hres : greedyMergeLoop t p d rest with
          | nil => simp [AdjSumGt]
          | cons hd tl =>
              rcases hd with ⟨p₂, d₂⟩
              rw [hres] at hadj
              have hd2 : d ≤ d₂ := hhead p₂ d₂ tl hres
              exact ⟨by omega, hadj⟩
        · cases heq; exact le_rfl

/-- Any list satisfying `AdjSumGt t` satisfies `(l.length / 2) * (t + 1) ≤ (l.map Prod.snd).sum`. -/
theorem adjSumGt_length_bound {F : Type} [CommSemiring F] {N : Nat} (t : Nat) :
    ∀ l : List (MvPolynomial (Fin N) F × Nat), AdjSumGt t l →
      (l.length / 2) * (t + 1) ≤ (l.map Prod.snd).sum
  | [], _ => by simp
  | [_], _ => by simp
  | (_, d₁) :: (p₂, d₂) :: rest, ⟨hgt, hrest⟩ => by
      have ih : (rest.length / 2) * (t + 1) ≤ (rest.map Prod.snd).sum := by
        cases rest with
        | nil => simp
        | cons x xs =>
            have h1 := adjSumGt_length_bound t ((p₂, d₂) :: x :: xs) hrest
            have h2 := adjSumGt_length_bound t (x :: xs) hrest.2
            exact h2
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hdiv : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, Nat.one_mul]
      omega

/-- **Greedy factor merging (`greedyMergeGate`):** any product gate whose factors have individual
degrees `≤ t` summing to `≤ d` can be rewritten with the exact same polynomial into a product gate
with at most `2 * d / (t + 1) + 1` factors, each still of total degree `≤ t`. -/
theorem exists_merged_gate {F : Type} [CommSemiring F] {N d t : Nat} (G : SPSPGate F N)
    (hdeg : ∀ Q ∈ G.factors, Q.totalDegree ≤ t)
    (hsum : (G.factors.map MvPolynomial.totalDegree).sum ≤ d) :
    ∃ G' : SPSPGate F N,
      G'.eval = G.eval ∧
      G'.factors.length ≤ 2 * d / (t + 1) + 1 ∧
      (∀ Q ∈ G'.factors, Q.totalDegree ≤ t) := by
  let xs : List (MvPolynomial (Fin N) F × Nat) := G.factors.map fun Q => (Q, Q.totalDegree)
  have hxs : ∀ pair ∈ xs, pair.1.totalDegree ≤ pair.2 ∧ pair.2 ≤ t := by
    intro pair hpair
    simp only [xs, List.mem_map] at hpair
    obtain ⟨Q, hQ, rfl⟩ := hpair
    exact ⟨le_rfl, hdeg Q hQ⟩
  have h1 : (1 : MvPolynomial (Fin N) F).totalDegree ≤ 0 := by simp
  obtain ⟨hprod, hdegsum, hmem, hadj, _⟩ := greedyMergeLoop_spec t xs 1 0 h1 (Nat.zero_le t) hxs
  set out := greedyMergeLoop t 1 0 xs
  refine ⟨⟨G.coeff, out.map Prod.fst⟩, ?_, ?_, ?_⟩
  · unfold SPSPGate.eval
    rw [hprod, one_mul]
    congr 2
    have hmap : xs.map Prod.fst = G.factors := by
      simp [xs, List.map_map, Function.comp_def]
    rw [hmap]
  · simp only [List.length_map]
    have hlen := adjSumGt_length_bound t out hadj
    have hsum_out : (out.map Prod.snd).sum ≤ d := by
      rw [hdegsum, zero_add]
      have hmap : xs.map Prod.snd = G.factors.map MvPolynomial.totalDegree := by
        simp [xs, List.map_map, Function.comp_def]
      rw [hmap]
      exact hsum
    have hmul : (out.length / 2) * (t + 1) ≤ d := hlen.trans hsum_out
    have hdiv : out.length / 2 ≤ d / (t + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr hmul
    have h2 : 2 * (d / (t + 1)) ≤ 2 * d / (t + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos t)]
      calc 2 * (d / (t + 1)) * (t + 1) = 2 * ((d / (t + 1)) * (t + 1)) := by ring
        _ ≤ 2 * d := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self d (t + 1))
    omega
  · intro Q hQ
    rw [List.mem_map] at hQ
    obtain ⟨⟨P, e⟩, hpe, rfl⟩ := hQ
    exact (hmem (P, e) hpe).1.trans (hmem (P, e) hpe).2

/-- Syntactic degree-sum-bounded `ΣΠΣΠ^{[t]}` predicate: every factor has total degree `≤ t`,
and the sum of factor degrees in each product gate is at most `d` (automatically satisfied by
every homogeneous degree-`d` `ΣΠΣΠ^{[t]}` circuit!). -/
def SigmaPiSigmaPi.HasDegSumBounds {F : Type} [CommSemiring F] {N : Nat}
    (C : SigmaPiSigmaPi F N) (d t : Nat) : Prop :=
  ∀ G ∈ C.gates, (∀ Q ∈ G.factors, Q.totalDegree ≤ t) ∧
    (G.factors.map MvPolynomial.totalDegree).sum ≤ d

/-- **GKKS upper bound for degree-sum-bounded (including homogeneous) `ΣΠΣΠ^{[t]}` circuits:**
without any explicit top product fan-in assumption, every `C : SigmaPiSigmaPi F N` satisfying
`C.HasDegSumBounds d t` obeys
`spdDim F k ℓ C.eval ≤ C.size * (max 1 (C(2d/(t+1) + 1, k)) * C(N + ℓ + k(t - 1), N))`. -/
theorem spdDim_degSum_depth4_le {F : Type} [Field F] {N d t : Nat} (C : SigmaPiSigmaPi F N)
    (hC : C.HasDegSumBounds d t) (k ℓ : Nat) :
    spdDim F k ℓ C.eval ≤
      C.size * (max 1 (Nat.choose (2 * d / (t + 1) + 1) k) *
        Nat.choose (N + ℓ + k * (t - 1)) N) := by
  have hex : ∀ gs : List (SPSPGate F N),
      (∀ G ∈ gs, (∀ Q ∈ G.factors, Q.totalDegree ≤ t) ∧
        (G.factors.map MvPolynomial.totalDegree).sum ≤ d) →
      ∃ gs' : List (SPSPGate F N),
        gs'.length = gs.length ∧
        (gs'.map SPSPGate.eval).sum = (gs.map SPSPGate.eval).sum ∧
        (∀ G' ∈ gs', G'.factors.length ≤ 2 * d / (t + 1) + 1 ∧
          ∀ Q ∈ G'.factors, Q.totalDegree ≤ t) := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
    | cons G tl ih =>
        intro h
        obtain ⟨G', hGeval, hGlen, hGdeg⟩ := exists_merged_gate G (h G (by simp)).1 (h G (by simp)).2
        obtain ⟨tl', htlen, hteval, htbnd⟩ := ih fun x hx => h x (by simp [hx])
        refine ⟨G' :: tl', by simp [htlen], by simp [hGeval, hteval], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hGlen, hGdeg⟩
        · exact htbnd x hx
  obtain ⟨gs', hlen, heval, hbnd⟩ := hex C.gates hC
  let C' : SigmaPiSigmaPi F N := ⟨gs'⟩
  have h1 : C'.eval = C.eval := heval
  have h2 : C'.size = C.size := hlen
  rw [← h1, ← h2]
  exact spdDim_sigmaPiSigmaPi_le C' hbnd k ℓ

end PNP.ShiftedPartialDerivativesCore
