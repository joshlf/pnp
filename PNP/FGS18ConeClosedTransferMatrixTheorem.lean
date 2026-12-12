/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGS18ConeSizeExtractionCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cone-Closed Bases, Binomial Transfer Matrices, and Basis-Isolating Shifts (`FGS18`)

This module mechanizes Section 3 of **Michael A. Forbes, Sumanta Ghosh, and Nitin Saxena**,
*"Towards Blackbox Identity Testing of Log-Variate Circuits"*, *ICALP 2018* (LIPIcs Vol. 107,
pp. 54:1–54:16, `doi:10.4230/LIPIcs.ICALP.2018.54`) and ECCC `TR18-036`, with zero external
black-box citations and full formalization of repairs `[FGS18-E2]` and `[FGS18-E3]`:

1. **Vector Polynomials, Rank Concentration, & `Lemma 11` (`[FGS18-E3c]`, Section 1):**
   - Defines coefficient vectors `vecCoeff`, support `vecSupport`, span `coeffSpan`, basis
     predicate `IsCoeffBasis`, and the three concentration notions (`HasConeClosedBasis`,
     `HasSupportConcentration`, `HasConeConcentration`, `Definition 10`).
   - Proves `lemma11_coneClosed_implies_concentrations`: a cone-closed basis implies
     `(k + 1)`-cone concentration unconditionally and `(Nat.log 2 (2 * k))`-support concentration
     for all `1 ≤ k`.
2. **Basis-Isolating Weight Assignments & Unique Least Basis (`Def. 12`, `Lem. 13`, Section 2):**
   - Formalizes `monomialWeight`, `setWeight`, and `IsBasisIsolating w f B`, and proves
     `lemma13_unique_least_basis`: for every other basis `B' ≠ B`, sorted weights satisfy
     `w(m_i) ≤ w(m'_i)` with strict inequality at the first differing index, hence
     `setWeight w B < setWeight w B'`.
3. **`Algorithm 1` (`findConeClosed`), `Lemmas 14–15`, & `[FGS18-E2a, E2b]` (Section 3):**
   - Implements recursive `findConeClosed` returning `A_ℓ` with `∅ ↦ ∅` (`[FGS18-E2a]`), proves
     monotonicity (`lemma14_findConeClosed_mono`), exact cardinality (`lemma14_findConeClosed_card`),
     cone-closure (`lemma15_findConeClosed_isConeClosed`), and the omitted degree-preservation
     theorem `findConeClosed_totalDegree_le` (`B ⊆ M_{n, d} → findConeClosed B ⊆ M_{n, d}`,
     `[FGS18-E2b]`).
4. **Binomial Transfer Matrix Nonsingularity (`Lemmas 16–17`, `[FGS18-E2c]`, Section 4):**
   - Proves inline (via Newton falling-factorial polynomials, zero black-boxes) `Lemma 16`
     (`det (choose (a j) i) ≠ 0` under `ringChar F = 0 ∨ ∀ j, a j < ringChar F`), records the
     sharp `ZMod 2` counterexample (`det = 0 mod 2` vs `2 ≠ 0 mod 3`), and proves `Lemma 17`
     (`transferMat F (findConeClosed B) B` has full rank via double induction).
5. **Inline Cauchy–Binet, Shift Equation `D · F' = T · D · F`, & `Theorem 2` (`[FGS18-E3a]`, Section 5):**
   - Proves Cauchy–Binet inline over any commutative ring, derives the exact polynomial shift
     equation `D · F' = T · D · F` over `Polynomial F`, and proves `Theorem 2` uniformly for all
     `0 ≤ k' = finrank F (coeffSpan f) ≤ k`: shifting `f` by any basis-isolating weight `w`
     makes `A = findConeClosed B` a cone-closed basis of `f(x + t^w)` over `RatFunc F` (`𝔽(t)`).
6. **Diagonal Power Circuits `D(x) = (1 + ∑ a_i x_i)^d` & `Lemma 18` (`[FGS18-E3b]`, Section 6):**
   - Proves the multinomial expansion and greedy `DegLex` cone-closed basis theorem (`Lemma 18`)
     under the explicit guard `ringChar F = 0 ∨ d < ringChar F`, and constructs the computable
     4-element characteristic-2 field `GF4` certifying sharpness (`((1, 1) + (1, α) x_1)^2` has
     no cone-closed basis over `GF4`).
-/

set_option autoImplicit false

namespace PNP.FGS18ConeClosedTransferMatrixTheorem

open scoped BigOperators Matrix
open PNP.FGS18ConeSizeExtractionCore

/-! ## Section 1: Vector Polynomials, Rank Concentration (`Def. 10`), and `Lemma 11` -/

section RankConcentration

/-- Coefficient vector `coef_{x^e}(f) ∈ F^k` of a vector polynomial `f : Fin k → MvPolynomial (Fin n) F`. -/
def vecCoeff {F : Type*} [CommSemiring F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (e : Fin n →₀ Nat) : Fin k → F :=
  fun j => (f j).coeff e

/-- Monomial support `supp(f)` of a vector polynomial `f : Fin k → MvPolynomial (Fin n) F`. -/
noncomputable def vecSupport {F : Type*} [CommSemiring F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) : Finset (Fin n →₀ Nat) :=
  (Finset.univ : Finset (Fin k)).biUnion fun j => (f j).support

/-- Membership in `vecSupport f` holds iff `vecCoeff f e ≠ 0`. -/
theorem mem_vecSupport_iff {F : Type*} [CommSemiring F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (e : Fin n →₀ Nat) :
    e ∈ vecSupport f ↔ vecCoeff f e ≠ 0 := by
  classical
  unfold vecSupport vecCoeff
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨j, hj⟩ hz
    exact hj (congrFun hz j)
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (funext hall)

/-- If every coordinate `f j` has `totalDegree ≤ d`, then `vecSupport f ⊆ monomialsOfDegLe n d`. -/
theorem vecSupport_subset_monomialsOfDegLe {F : Type*} [CommSemiring F] {n k d : Nat}
    {f : Fin k → MvPolynomial (Fin n) F} (hf : ∀ j : Fin k, (f j).totalDegree ≤ d) :
    vecSupport f ⊆ monomialsOfDegLe n d := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨j, _, hj⟩
  exact support_subset_monomialsOfDegLe (hf j) hj

/-- Coefficient subspace `sp(f) ≤ F^k` spanned by all coefficient vectors of `f`. -/
def coeffSpan {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range (vecCoeff f))

/-- `coeffSpan f` is spanned by the finite support `vecSupport f`. -/
theorem coeffSpan_eq_span_vecSupport {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) :
    coeffSpan f = Submodule.span F (vecCoeff f '' (vecSupport f : Set (Fin n →₀ Nat))) := by
  apply le_antisymm
  · rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ vecSupport f
    · exact Submodule.subset_span ⟨e, he, rfl⟩
    · have h0 : vecCoeff f e = 0 := by
        by_contra hne
        exact he ((mem_vecSupport_iff f e).mpr hne)
      rw [h0]
      exact Submodule.zero_mem _
  · refine Submodule.span_mono ?_
    rintro _ ⟨e, _, rfl⟩
    exact ⟨e, rfl⟩

/-- Monomial set `B` forms a coefficient basis of `sp(f)` (`IsCoeffBasis f B`). -/
def IsCoeffBasis {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (B : Finset (Fin n →₀ Nat)) : Prop :=
  LinearIndependent F (fun b : B => vecCoeff f b.1) ∧
    Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) = coeffSpan f

/-- Every basis `B` of `coeffSpan f` has cardinality equal to `Module.finrank F (coeffSpan f)`. -/
theorem isCoeffBasis_card_eq_finrank {F : Type*} [Field F] {n k : Nat}
    {f : Fin k → MvPolynomial (Fin n) F} {B : Finset (Fin n →₀ Nat)}
    (hB : IsCoeffBasis f B) :
    B.card = Module.finrank F (coeffSpan f) := by
  classical
  let v : B → coeffSpan f := fun b =>
    ⟨vecCoeff f b.1, Submodule.subset_span ⟨b.1, rfl⟩⟩
  have hli : LinearIndependent F v := by
    have hcomp : (fun b : B => vecCoeff f b.1) = (coeffSpan f).subtype ∘ v := rfl
    have hli_amb : LinearIndependent F ((coeffSpan f).subtype ∘ v) := hcomp ▸ hB.1
    exact LinearIndependent.of_comp (coeffSpan f).subtype hli_amb
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    have hx : (x : Fin k → F) ∈ Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) := by
      rw [hB.2]
      exact x.2
    have hrange : Set.range ((coeffSpan f).subtype ∘ v) = vecCoeff f '' (B : Set (Fin n →₀ Nat)) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype, v, Set.mem_image,
        Finset.mem_coe, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    rw [← hrange, Set.range_comp, ← Submodule.map_span] at hx
    rcases hx with ⟨z, hz, hzx⟩
    have heq : z = x := Subtype.ext hzx
    exact heq ▸ hz
  let bas : Module.Basis B F (coeffSpan f) := Module.Basis.mk hli hsp
  have hfr := Module.finrank_eq_card_basis bas
  simpa using hfr.symm

/-- Every basis `B` of `coeffSpan f` has cardinality at most `k` and lies inside `vecSupport f`. -/
theorem isCoeffBasis_card_le_and_subset {F : Type*} [Field F] {n k : Nat}
    {f : Fin k → MvPolynomial (Fin n) F} {B : Finset (Fin n →₀ Nat)}
    (hB : IsCoeffBasis f B) :
    B.card ≤ k ∧ B ⊆ vecSupport f := by
  constructor
  · rw [isCoeffBasis_card_eq_finrank hB]
    exact (Submodule.finrank_le (coeffSpan f)).trans (by simp)
  · intro b hb
    rw [mem_vecSupport_iff]
    exact hB.1.ne_zero ⟨b, hb⟩

/-- **Definition 10(1):** `f` has a cone-closed basis. -/
def HasConeClosedBasis {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) : Prop :=
  ∃ B : Finset (Fin n →₀ Nat), IsConeClosed B ∧ IsCoeffBasis f B

/-- **Definition 10(2):** `f` is `ℓ`-support concentrated (has a basis with support size `< ℓ`). -/
def HasSupportConcentration {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (ℓ : Nat) : Prop :=
  ∃ B : Finset (Fin n →₀ Nat), (∀ e ∈ B, e.support.card < ℓ) ∧ IsCoeffBasis f B

/-- **Definition 10(3):** `f` is `ℓ`-cone concentrated (has a basis with cone size `< ℓ`). -/
def HasConeConcentration {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (ℓ : Nat) : Prop :=
  ∃ B : Finset (Fin n →₀ Nat), (∀ e ∈ B, coneSize e < ℓ) ∧ IsCoeffBasis f B

/-- **Lemma 11 (Forbes–Ghosh–Saxena 2018, with `[FGS18-E3c]` `1 ≤ k` guard):**
If `f ∈ F[x]^k` has a cone-closed basis, then:
1. `f` has `(k + 1)`-cone concentration unconditionally;
2. Assuming `1 ≤ k`, `f` has `(Nat.log 2 (2 * k))`-support concentration. -/
theorem lemma11_coneClosed_implies_concentrations {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) (hcc : HasConeClosedBasis f) :
    HasConeConcentration f (k + 1) ∧
    (1 ≤ k → HasSupportConcentration f (Nat.log 2 (2 * k))) := by
  rcases hcc with ⟨B, hclosed, hB⟩
  have hcard : B.card ≤ k := (isCoeffBasis_card_le_and_subset hB).1
  refine ⟨⟨B, fun e he => ?_, hB⟩, fun hk => ⟨B, fun e he => ?_, hB⟩⟩
  · exact Nat.lt_succ_of_le ((coneSize_le_card_of_isConeClosed hclosed he).trans hcard)
  · have hsup := (support_card_le_log2_card_of_isConeClosed hclosed he).trans
      (Nat.log_mono_right hcard)
    have hlog2k : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
      rw [Nat.log_eq_iff (by omega)]
      have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
      constructor
      · rw [pow_succ']; omega
      · rw [pow_succ', pow_succ']; omega
    omega

end RankConcentration

/-! ## Section 2: Basis-Isolating Weight Assignments (`Def. 12`) & Unique Least Basis (`Lem. 13`) -/

section BasisIsolation

/-- Weight `w(x^e) = ∑ i, e i * w i` of monomial `e` under weight assignment `w : Fin n → Nat`. -/
def monomialWeight {n : Nat} (w : Fin n → Nat) (e : Fin n →₀ Nat) : Nat :=
  ∑ i : Fin n, e i * w i

/-- `monomialWeight` of the constant monomial `0` is `0`. -/
@[simp] theorem monomialWeight_zero {n : Nat} (w : Fin n → Nat) :
    monomialWeight w 0 = 0 := by
  simp [monomialWeight]

/-- `monomialWeight` is additive on exponent vectors. -/
theorem monomialWeight_add {n : Nat} (w : Fin n → Nat) (a b : Fin n →₀ Nat) :
    monomialWeight w (a + b) = monomialWeight w a + monomialWeight w b := by
  unfold monomialWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply]
  ring

/-- `monomialWeight` is monotone under coordinatewise divisibility `a ≤ b`. -/
theorem monomialWeight_mono {n : Nat} (w : Fin n → Nat) {a b : Fin n →₀ Nat} (h : a ≤ b) :
    monomialWeight w a ≤ monomialWeight w b :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (w i) (h i)

/-- Total weight `w(B) = ∑ e ∈ B, w(e)` of a finite set of monomials `B`. -/
def setWeight {n : Nat} (w : Fin n → Nat) (B : Finset (Fin n →₀ Nat)) : Nat :=
  ∑ e ∈ B, monomialWeight w e

/-- **Definition 12 (Basis-Isolating Weight Assignment):**
`w` isolates basis `B` of `f` if `B` is a basis of `sp(f)`, weights on `B` are pairwise distinct,
and every `m ∈ supp(f) \ B` has `vecCoeff f m` in the span of strictly lighter elements of `B`. -/
def IsBasisIsolating {F : Type*} [Field F] {n k : Nat}
    (w : Fin n → Nat) (f : Fin k → MvPolynomial (Fin n) F)
    (B : Finset (Fin n →₀ Nat)) : Prop :=
  IsCoeffBasis f B ∧
    Set.InjOn (monomialWeight w) (B : Set (Fin n →₀ Nat)) ∧
    ∀ m ∈ vecSupport f, m ∉ B →
      vecCoeff f m ∈ Submodule.span F
        (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ B ∧ monomialWeight w b < monomialWeight w m })

/-- Under `IsBasisIsolating w f B`, EVERY monomial `m : Fin n →₀ Nat` has `vecCoeff f m` in the
span of elements of `B` with weight `≤ w(m)`. -/
theorem vecCoeff_mem_span_le_of_isBasisIsolating {F : Type*} [Field F] {n k : Nat}
    {w : Fin n → Nat} {f : Fin k → MvPolynomial (Fin n) F} {B : Finset (Fin n →₀ Nat)}
    (hiso : IsBasisIsolating w f B) (m : Fin n →₀ Nat) :
    vecCoeff f m ∈ Submodule.span F
      (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ B ∧ monomialWeight w b ≤ monomialWeight w m }) := by
  by_cases hmB : m ∈ B
  · exact Submodule.subset_span ⟨m, ⟨hmB, le_rfl⟩, rfl⟩
  · by_cases hms : m ∈ vecSupport f
    · refine Submodule.span_mono ?_ (hiso.2.2 m hms hmB)
      rintro _ ⟨b, ⟨hbB, hlt⟩, rfl⟩
      exact ⟨b, ⟨hbB, le_of_lt hlt⟩, rfl⟩
    · have h0 : vecCoeff f m = 0 := by
        by_contra hne
        exact hms ((mem_vecSupport_iff f m).mpr hne)
      rw [h0]
      exact Submodule.zero_mem _

/-- Every finite set `S` of cardinality `ℓ` admits a bijection `e : Fin ℓ ≃ S` sorted in
nondecreasing order of `key : α → Nat`. -/
theorem exists_sorted_equiv {α : Type*} (key : α → Nat) :
    ∀ (ℓ : Nat) (S : Finset α), S.card = ℓ →
      ∃ e : Fin ℓ ≃ S, Monotone (fun i : Fin ℓ => key (e i).1)
  | 0, S, hS => by
      have hemp : S = ∅ := Finset.card_eq_zero.mp hS
      subst hemp
      refine ⟨Equiv.equivOfIsEmpty (Fin 0) (∅ : Finset α), fun i => i.elim0⟩
  | ℓ + 1, S, hS => by
      classical
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨xMin, hxMin, hmin⟩ := Finset.exists_min_image S key hne
      let S' : Finset α := S.erase xMin
      have hS'card : S'.card = ℓ := by
        rw [Finset.card_erase_of_mem hxMin, hS]
        omega
      obtain ⟨e', he'_mono⟩ := exists_sorted_equiv key ℓ S' hS'card
      let toF : Fin (ℓ + 1) → S :=
        Fin.cases ⟨xMin, hxMin⟩ (fun i => ⟨(e' i).1, Finset.mem_of_mem_erase (e' i).2⟩)
      have htoF_inj : Function.Injective toF := by
        intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · have heq := congrArg Subtype.val hab
          change xMin = (e' b').1 at heq
          exact absurd heq.symm (Finset.mem_erase.mp (e' b').2).1
        · have heq := congrArg Subtype.val hab
          change (e' a').1 = xMin at heq
          exact absurd heq (Finset.mem_erase.mp (e' a').2).1
        · have heq := congrArg Subtype.val hab
          change (e' a').1 = (e' b').1 at heq
          exact congrArg Fin.succ (e'.injective (Subtype.ext heq))
      have hcard_eq : Fintype.card (Fin (ℓ + 1)) = Fintype.card S := by
        simp [hS]
      let e : Fin (ℓ + 1) ≃ S :=
        Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩)
      refine ⟨e, fun a b => ?_⟩
      refine Fin.cases ?_ (fun a' => ?_) a
      · intro _
        refine Fin.cases le_rfl (fun b' => ?_) b
        exact hmin (e' b').1 (Finset.mem_of_mem_erase (e' b').2)
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro h
          exact absurd h (not_le_of_gt (Fin.succ_pos a'))
        · intro hab
          exact he'_mono (Fin.succ_le_succ_iff.mp hab)

/-- **Lemma 13 (Forbes–Ghosh–Saxena 2018, Unique Least Basis):**
If `w` is a basis-isolating weight assignment for `f` isolating `B`, then for every other
coefficient basis `B'` (`IsCoeffBasis f B'`, `B' ≠ B`), the weight-sorted enumerations satisfy
`w(m_i) ≤ w(m'_i)` for all `i` with strict inequality at the first differing index, and hence
`setWeight w B < setWeight w B'`. -/
theorem lemma13_unique_least_basis {F : Type*} [Field F] {n k : Nat}
    {w : Fin n → Nat} {f : Fin k → MvPolynomial (Fin n) F}
    {B B' : Finset (Fin n →₀ Nat)}
    (hiso : IsBasisIsolating w f B) (hB' : IsCoeffBasis f B') (hne : B' ≠ B) :
    setWeight w B < setWeight w B' := by
  classical
  let ℓ := B.card
  have hB'card : B'.card = ℓ := by
    rw [isCoeffBasis_card_eq_finrank hB', ← isCoeffBasis_card_eq_finrank hiso.1]
  obtain ⟨eB, heB_mono⟩ := exists_sorted_equiv (monomialWeight w) ℓ B rfl
  obtain ⟨eB', heB'_mono⟩ := exists_sorted_equiv (monomialWeight w) ℓ B' hB'card
  have heB_strict : StrictMono (fun i : Fin ℓ => monomialWeight w (eB i).1) := by
    intro i j hij
    refine lt_of_le_of_ne (heB_mono (le_of_lt hij)) fun heq => ?_
    have hval : (eB i).1 = (eB j).1 := hiso.2.1 (eB i).2 (eB j).2 heq
    exact ne_of_lt hij (eB.injective (Subtype.ext hval))
  -- Step 1: `∀ a : Fin ℓ, w(m_a) ≤ w(m'_a)` by rank comparison.
  have hle_all : ∀ a : Fin ℓ, monomialWeight w (eB a).1 ≤ monomialWeight w (eB' a).1 := by
    intro a
    by_contra hlt
    push Not at hlt
    let prefIdx : Finset (Fin ℓ) := Finset.univ.filter fun i => i ≤ a
    let V : Submodule F (Fin k → F) :=
      Submodule.span F (Set.range fun i : prefIdx => vecCoeff f (eB' i.1).1)
    have hli_V : LinearIndependent F (fun i : prefIdx => vecCoeff f (eB' i.1).1) := by
      have hinj : Function.Injective (fun i : prefIdx => eB' i.1) :=
        fun i j h => Subtype.ext (eB'.injective h)
      exact hB'.1.comp (fun i : prefIdx => eB' i.1) hinj
    have hV_rank : prefIdx.card ≤ Module.finrank F V := by
      let v : prefIdx → V := fun i => ⟨vecCoeff f (eB' i.1).1, Submodule.subset_span ⟨i, rfl⟩⟩
      have hvli : LinearIndependent F v := LinearIndependent.of_comp V.subtype hli_V
      have hcard := LinearIndependent.fintype_card_le_finrank hvli
      simpa using hcard
    let ltIdx : Finset (Fin ℓ) := Finset.univ.filter fun r => r < a
    let W : Submodule F (Fin k → F) :=
      Submodule.span F (Set.range fun r : ltIdx => vecCoeff f (eB r.1).1)
    have hV_le_W : V ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hia : i ≤ a := (Finset.mem_filter.mp hi).2
      have hwi : monomialWeight w (eB' i).1 ≤ monomialWeight w (eB' a).1 := heB'_mono hia
      have hmem := vecCoeff_mem_span_le_of_isBasisIsolating hiso (eB' i).1
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨b, ⟨hbB, hwb⟩, rfl⟩
      let r : Fin ℓ := eB.symm ⟨b, hbB⟩
      have hrb : (eB r).1 = b := by simp [r]
      have hr_lt : r < a := by
        by_contra hge
        push Not at hge
        have hwra : monomialWeight w (eB a).1 ≤ monomialWeight w (eB r).1 := heB_mono hge
        rw [hrb] at hwra
        omega
      exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt⟩⟩, by simp [hrb]⟩
    have hW_rank : Module.finrank F W ≤ ltIdx.card := by
      calc Module.finrank F W
          ≤ (Set.range fun r : ltIdx => vecCoeff f (eB r.1).1).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card ltIdx := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = ltIdx.card := Fintype.card_coe ltIdx
    have hcard_lt : ltIdx.card < prefIdx.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt (Finset.mem_filter.mp hi).2⟩,
        fun heq => ?_⟩
      have ha_mem : a ∈ prefIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩
      rw [← heq] at ha_mem
      exact lt_irrefl a (Finset.mem_filter.mp ha_mem).2
    have hmono := Submodule.finrank_mono hV_le_W
    omega
  -- Step 2: there exists a least differing index `j`, where `w(m_j) < w(m'_j)`.
  have hdiff_ne : (Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eB' i).1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin ℓ, (eB i).1 = (eB' i).1 := by
      intro i
      by_contra hne_i
      have hmem : i ∈ Finset.univ.filter (fun i : Fin ℓ => (eB i).1 ≠ (eB' i).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    apply hne
    ext m
    constructor
    · intro hm
      let i := eB'.symm ⟨m, hm⟩
      have hm_eq : (eB' i).1 = m := by simp [i]
      rw [← hm_eq, ← hall i]
      exact (eB i).2
    · intro hm
      let i := eB.symm ⟨m, hm⟩
      have hm_eq : (eB i).1 = m := by simp [i]
      rw [← hm_eq, hall i]
      exact (eB' i).2
  let j : Fin ℓ := (Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eB' i).1).min' hdiff_ne
  have hj_mem : j ∈ Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eB' i).1 :=
    Finset.min'_mem _ hdiff_ne
  have hj_ne : (eB j).1 ≠ (eB' j).1 := (Finset.mem_filter.mp hj_mem).2
  have hj_prev : ∀ i : Fin ℓ, i < j → (eB i).1 = (eB' i).1 := by
    intro i hi
    by_contra hne_i
    have hmem : i ∈ Finset.univ.filter (fun i : Fin ℓ => (eB i).1 ≠ (eB' i).1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    exact not_le_of_gt hi (Finset.min'_le _ i hmem)
  have hj_strict : monomialWeight w (eB j).1 < monomialWeight w (eB' j).1 := by
    by_cases hmemB : (eB' j).1 ∈ B
    · let r := eB.symm ⟨(eB' j).1, hmemB⟩
      have hrb : (eB r).1 = (eB' j).1 := by simp [r]
      have hr_ne_j : r ≠ j := fun h => hj_ne (h ▸ hrb)
      have hr_gt_j : j < r := by
        rcases lt_trichotomy r j with hrlt | hreq | hjlt
        · have heq_prev : (eB' r).1 = (eB' j).1 := (hj_prev r hrlt).symm.trans hrb
          exact absurd (eB'.injective (Subtype.ext heq_prev)) (ne_of_lt hrlt)
        · exact absurd hreq hr_ne_j
        · exact hjlt
      rw [← hrb]
      exact heB_strict hr_gt_j
    · refine lt_of_le_of_ne (hle_all j) fun heq_w => ?_
      have hsupp : (eB' j).1 ∈ vecSupport f := (isCoeffBasis_card_le_and_subset hB').2 (eB' j).2
      have hspan := hiso.2.2 (eB' j).1 hsupp hmemB
      have hsub : Submodule.span F
          (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ B ∧ monomialWeight w b < monomialWeight w (eB' j).1 }) ≤
          Submodule.span F (vecCoeff f '' (B'.erase (eB' j).1 : Set (Fin n →₀ Nat))) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨b, ⟨hbB, hwb⟩, rfl⟩
        let r := eB.symm ⟨b, hbB⟩
        have hrb : (eB r).1 = b := by simp [r]
        have hr_lt_j : r < j := by
          by_contra hge
          push Not at hge
          have hw : monomialWeight w (eB j).1 ≤ monomialWeight w (eB r).1 := heB_mono hge
          rw [hrb, heq_w] at hw
          omega
        have hmem_erase : b ∈ B'.erase (eB' j).1 := by
          rw [Finset.mem_erase]
          refine ⟨fun hb_eq => hmemB (hb_eq ▸ hbB), ?_⟩
          rw [← hrb, hj_prev r hr_lt_j]
          exact (eB' r).2
        exact ⟨b, hmem_erase, rfl⟩
      have hin := hsub hspan
      -- Contradicts linear independence of `B'`.
      have hdep := LinearIndependent.notMem_span_image hB'.1 (x := eB' j)
        (s := Set.univ \ {eB' j}) (by simp)
      apply hdep
      refine Submodule.span_mono ?_ hin
      rintro _ ⟨b, hb, rfl⟩
      rcases Finset.mem_erase.mp hb with ⟨hbne, hbB'⟩
      refine ⟨⟨b, hbB'⟩, ⟨Set.mem_univ _, fun h => hbne (congrArg Subtype.val h)⟩, rfl⟩
  -- Step 3: sum the sorted weights.
  have hsumB : setWeight w B = ∑ i : Fin ℓ, monomialWeight w (eB i).1 := by
    unfold setWeight
    rw [← Finset.sum_attach B]
    exact (Equiv.sum_comp eB (fun x : B => monomialWeight w x.1)).symm
  have hsumB' : setWeight w B' = ∑ i : Fin ℓ, monomialWeight w (eB' i).1 := by
    unfold setWeight
    rw [← Finset.sum_attach B']
    exact (Equiv.sum_comp eB' (fun x : B' => monomialWeight w x.1)).symm
  rw [hsumB, hsumB']
  exact Finset.sum_lt_sum (fun i _ => hle_all i) ⟨j, Finset.mem_univ j, hj_strict⟩

end BasisIsolation

/-! ## Section 3: `Algorithm 1` (`findConeClosed`), `Lemmas 14–15`, & `[FGS18-E2a, E2b]` -/

section FindConeClosedAlgorithm

/-- Drop the last coordinate `Fin.last n` of an `(n + 1)`-variate exponent vector (`π_{n+1}`). -/
noncomputable def dropLast {n : Nat} (e : Fin (n + 1) →₀ Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n => e i.castSucc

/-- Last coordinate `e (Fin.last n)` of an `(n + 1)`-variate exponent vector. -/
def lastCoord {n : Nat} (e : Fin (n + 1) →₀ Nat) : Nat :=
  e (Fin.last n)

/-- Append coordinate `k` at `Fin.last n` onto an `n`-variate exponent vector `e'`. -/
noncomputable def snocMono {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) : Fin (n + 1) →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin n => e' i) k)

/-- Coordinate evaluation of `dropLast`. -/
@[simp] theorem dropLast_apply {n : Nat} (e : Fin (n + 1) →₀ Nat) (i : Fin n) :
    dropLast e i = e i.castSucc := rfl

/-- Coordinate evaluation of `snocMono` on `castSucc`. -/
@[simp] theorem snocMono_castSucc {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) (i : Fin n) :
    snocMono e' k i.castSucc = e' i := by
  change Fin.snoc (α := fun _ => Nat) (fun j : Fin n => e' j) k i.castSucc = e' i
  simp

/-- Coordinate evaluation of `snocMono` at `Fin.last n`. -/
@[simp] theorem snocMono_last {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) :
    snocMono e' k (Fin.last n) = k := by
  change Fin.snoc (α := fun _ => Nat) (fun j : Fin n => e' j) k (Fin.last n) = k
  simp

/-- `dropLast (snocMono e' k) = e'`. -/
@[simp] theorem dropLast_snocMono {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) :
    dropLast (snocMono e' k) = e' := by
  ext i; simp

/-- `lastCoord (snocMono e' k) = k`. -/
@[simp] theorem lastCoord_snocMono {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) :
    lastCoord (snocMono e' k) = k := by
  simp [lastCoord]

/-- Reconstruction identity `snocMono (dropLast e) (lastCoord e) = e`. -/
@[simp] theorem snocMono_dropLast_lastCoord {n : Nat} (e : Fin (n + 1) →₀ Nat) :
    snocMono (dropLast e) (lastCoord e) = e := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [lastCoord]
  · simp

/-- `snocMono` is injective in both arguments. -/
theorem snocMono_injective {n : Nat} {e₁ e₂ : Fin n →₀ Nat} {k₁ k₂ : Nat}
    (h : snocMono e₁ k₁ = snocMono e₂ k₂) : e₁ = e₂ ∧ k₁ = k₂ :=
  ⟨by simpa using congrArg dropLast h, by simpa using congrArg lastCoord h⟩

/-- Coordinatewise order characterization of `snocMono`. -/
theorem snocMono_le_iff {n : Nat} {e₁ e₂ : Fin n →₀ Nat} {k₁ k₂ : Nat} :
    snocMono e₁ k₁ ≤ snocMono e₂ k₂ ↔ e₁ ≤ e₂ ∧ k₁ ≤ k₂ := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa using h i.castSucc
    · simpa using h (Fin.last n)
  · rintro ⟨he, hk⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hk
    · simpa using he i

/-- Degree decomposition `monoDeg (snocMono e' k) = monoDeg e' + k`. -/
theorem monoDeg_snocMono {n : Nat} (e' : Fin n →₀ Nat) (k : Nat) :
    monoDeg (snocMono e' k) = monoDeg e' + k := by
  unfold monoDeg
  rw [Fin.sum_univ_castSucc]
  simp

/-- Projection `Img(π_{n+1})` of `B : Finset (Fin (n + 1) →₀ Nat)`. -/
noncomputable def projB {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) : Finset (Fin n →₀ Nat) :=
  B.image dropLast

/-- Fiber `π_{n+1}^{-1}(e') ∩ B` of all elements of `B` projecting to `e'`. -/
noncomputable def fiber {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) (e' : Fin n →₀ Nat) :
    Finset (Fin (n + 1) →₀ Nat) :=
  B.filter fun e => dropLast e = e'

/-- Maximum preimage multiplicity `ℓ` of `π_{n+1}` on `B` (`0` when `B = ∅`). -/
noncomputable def maxFiber {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) : Nat :=
  (projB B).sup fun e' => (fiber B e').card

/-- Layer slice `F_{j+1}` (0-indexed `j`): elements of `projB B` with fiber cardinality `≥ j + 1`. -/
noncomputable def sliceFiber {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) (j : Nat) :
    Finset (Fin n →₀ Nat) :=
  (projB B).filter fun e' => j + 1 ≤ (fiber B e').card

/-- Monotonicity of `sliceFiber` in `B`. -/
theorem sliceFiber_mono_set {n : Nat} {B B' : Finset (Fin (n + 1) →₀ Nat)} (hsub : B ⊆ B') (j : Nat) :
    sliceFiber B j ⊆ sliceFiber B' j := by
  intro e' he'
  rcases Finset.mem_filter.mp he' with ⟨hproj, hcard⟩
  refine Finset.mem_filter.mpr ⟨Finset.image_subset_image hsub hproj, ?_⟩
  exact hcard.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Antitonicity of `sliceFiber` in the layer index `j`. -/
theorem sliceFiber_anti_idx {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) {j₁ j₂ : Nat} (hj : j₁ ≤ j₂) :
    sliceFiber B j₂ ⊆ sliceFiber B j₁ := by
  intro e' he'
  rcases Finset.mem_filter.mp he' with ⟨hproj, hcard⟩
  exact Finset.mem_filter.mpr ⟨hproj, by omega⟩

/-- Monotonicity of `maxFiber` in `B`. -/
theorem maxFiber_mono {n : Nat} {B B' : Finset (Fin (n + 1) →₀ Nat)} (hsub : B ⊆ B') :
    maxFiber B ≤ maxFiber B' := by
  unfold maxFiber
  refine Finset.sup_le fun e' he' => ?_
  have hmem : e' ∈ projB B' := Finset.image_subset_image hsub he'
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
    (Finset.le_sup (f := fun x => (fiber B' x).card) hmem)

/-- Double-counting identity `∑_{j=0}^{maxFiber B - 1} |sliceFiber B j| = |B|`. -/
theorem sum_card_sliceFiber_eq_card {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) :
    (∑ j ∈ Finset.range (maxFiber B), (sliceFiber B j).card) = B.card := by
  classical
  have hswap :
      (∑ j ∈ Finset.range (maxFiber B), (sliceFiber B j).card) =
        ∑ e' ∈ projB B, (fiber B e').card := by
    have h1 : ∀ j ∈ Finset.range (maxFiber B),
        (sliceFiber B j).card = ∑ e' ∈ projB B, if j + 1 ≤ (fiber B e').card then 1 else 0 := by
      intro j _
      rw [sliceFiber, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' he' => ?_
    have hle : (fiber B e').card ≤ maxFiber B :=
      Finset.le_sup (f := fun x => (fiber B x).card) he'
    have hfilt : (Finset.range (maxFiber B)).filter (fun j => j + 1 ≤ (fiber B e').card) =
        Finset.range (fiber B e').card := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.card_filter, hfilt, Finset.card_range]
  rw [hswap]
  have hpart : B = (projB B).biUnion (fiber B) := by
    ext e
    simp only [Finset.mem_biUnion, projB, fiber, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro he
      exact ⟨dropLast e, ⟨e, he, rfl⟩, he, rfl⟩
    · rintro ⟨_, _, he, _⟩
      exact he
  have hdisj : Set.PairwiseDisjoint (projB B : Set (Fin n →₀ Nat)) (fiber B) := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]

/-- **Algorithm 1 (`Find-Cone-closed(B, n)`, `[FGS18-E2a]` Repaired):**
Returns `A_ℓ` with `∅ ↦ ∅`, defined structurally on `n` so `n = 1` produces `{0, …, |B| - 1}`
and `n + 1` constructs `A_m = ⋃_{j < m} findConeClosed(F_{j+1}) × {j}` up to `m = maxFiber B`. -/
noncomputable def findConeClosed : {n : Nat} → Finset (Fin n →₀ Nat) → Finset (Fin n →₀ Nat)
  | 0, B => B
  | _ + 1, B =>
      (Finset.range (maxFiber B)).biUnion fun j =>
        (findConeClosed (sliceFiber B j)).image fun s => snocMono s j

/-- Prefix partial output `A_m` after `m` iterations of `Algorithm 1`'s loop (for `n + 1`). -/
noncomputable def findConeClosedStep {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) (m : Nat) :
    Finset (Fin (n + 1) →₀ Nat) :=
  (Finset.range m).biUnion fun j =>
    (findConeClosed (sliceFiber B j)).image fun s => snocMono s j

/-- `findConeClosed B` at `n + 1` equals `findConeClosedStep B (maxFiber B)` (`A_ℓ`, `[FGS18-E2a]`). -/
theorem findConeClosed_succ_eq_step {n : Nat} (B : Finset (Fin (n + 1) →₀ Nat)) :
    findConeClosed B = findConeClosedStep B (maxFiber B) := rfl

/-- `[FGS18-E2a]` Empty-set base case: `findConeClosed ∅ = ∅` for every `n`. -/
@[simp] theorem findConeClosed_empty : ∀ {n : Nat},
    findConeClosed (∅ : Finset (Fin n →₀ Nat)) = ∅
  | 0 => rfl
  | n + 1 => by
      have hmax : maxFiber (∅ : Finset (Fin (n + 1) →₀ Nat)) = 0 := by
        simp [maxFiber, projB]
      simp [findConeClosed, hmax]

/-- Exact agreement with `Algorithm 1`'s `n = 1` branch: `findConeClosed B = {0, …, |B| - 1}`. -/
theorem findConeClosed_one (B : Finset (Fin 1 →₀ Nat)) :
    findConeClosed B = (Finset.range B.card).image (Finsupp.single 0) := by
  classical
  by_cases hB : B = ∅
  · subst hB; simp
  · have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hproj : projB B = {0} := by
      ext e'
      simp only [projB, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩
        ext i; exact i.elim0
      · rintro rfl
        obtain ⟨b, hb⟩ := hne
        exact ⟨b, hb, by ext i; exact i.elim0⟩
    have hfib : fiber B 0 = B := by
      ext b
      simp only [fiber, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; ext i; exact i.elim0
    have hmax : maxFiber B = B.card := by
      simp [maxFiber, hproj, hfib]
    ext x
    simp only [findConeClosed, hmax, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, s, hs, rfl⟩
      refine ⟨j, hj, ?_⟩
      apply Finsupp.ext
      intro i
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      subst hi
      change (Finsupp.single (Fin.last 0) j) (Fin.last 0) = snocMono s j (Fin.last 0)
      rw [Finsupp.single_eq_same, snocMono_last]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, 0, ?_, ?_⟩
      · simp only [sliceFiber, hproj, Finset.mem_filter, Finset.mem_singleton, true_and, hfib]
        omega
      · apply Finsupp.ext
        intro i
        have hi : i = Fin.last 0 := Fin.ext (by omega)
        subst hi
        change snocMono 0 j (Fin.last 0) = (Finsupp.single (Fin.last 0) j) (Fin.last 0)
        rw [snocMono_last, Finsupp.single_eq_same]

/-- **Lemma 14, Part 1 (Monotonicity of `Algorithm 1`):**
`B ⊆ B' → findConeClosed B ⊆ findConeClosed B'`. -/
theorem lemma14_findConeClosed_mono : ∀ {n : Nat} {B B' : Finset (Fin n →₀ Nat)},
    B ⊆ B' → findConeClosed B ⊆ findConeClosed B'
  | 0, _, _, hsub => hsub
  | _ + 1, B, B', hsub => by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hx_img⟩
      rcases Finset.mem_image.mp hx_img with ⟨s, hs, rfl⟩
      have hj' : j ∈ Finset.range (maxFiber B') :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (maxFiber_mono hsub))
      have hs' : s ∈ findConeClosed (sliceFiber B' j) :=
        lemma14_findConeClosed_mono (sliceFiber_mono_set hsub j) hs
      exact Finset.mem_biUnion.mpr ⟨j, hj', Finset.mem_image.mpr ⟨s, hs', rfl⟩⟩

/-- **Lemma 14, Part 2 (Exact Cardinality of `Algorithm 1`):**
`(findConeClosed B).card = B.card` for every `B : Finset (Fin n →₀ Nat)`. -/
theorem lemma14_findConeClosed_card : ∀ {n : Nat} (B : Finset (Fin n →₀ Nat)),
    (findConeClosed B).card = B.card
  | 0, _ => rfl
  | _ + 1, B => by
      classical
      have hdisj : Set.PairwiseDisjoint (Finset.range (maxFiber B) : Set Nat)
          (fun j => (findConeClosed (sliceFiber B j)).image fun s => snocMono s j) := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨s₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨s₂, _, heq⟩
        exact hne (snocMono_injective heq).2.symm
      rw [findConeClosed, Finset.card_biUnion hdisj]
      have hlayer : ∀ j ∈ Finset.range (maxFiber B),
          ((findConeClosed (sliceFiber B j)).image fun s => snocMono s j).card =
            (sliceFiber B j).card := by
        intro j _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (snocMono_injective h).1)]
        exact lemma14_findConeClosed_card (sliceFiber B j)
      rw [Finset.sum_congr rfl hlayer, sum_card_sliceFiber_eq_card]

/-- **Lemma 15 (Cone-Closure of `Algorithm 1`):**
For every `B : Finset (Fin n →₀ Nat)`, `findConeClosed B` is cone-closed. -/
theorem lemma15_findConeClosed_isConeClosed : ∀ {n : Nat} (B : Finset (Fin n →₀ Nat)),
    IsConeClosed (findConeClosed B)
  | 0, B => by
      intro e he a _
      have heq : a = e := by ext i; exact i.elim0
      exact heq ▸ he
  | _ + 1, B => by
      intro x hx y hyx
      rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hx_img⟩
      rcases Finset.mem_image.mp hx_img with ⟨f', hf', rfl⟩
      have hdecomp : y = snocMono (dropLast y) (lastCoord y) := (snocMono_dropLast_lastCoord y).symm
      rw [hdecomp] at hyx ⊢
      obtain ⟨hef, htk⟩ := snocMono_le_iff.mp hyx
      have ht_range : lastCoord y ∈ Finset.range (maxFiber B) :=
        Finset.mem_range.mpr (lt_of_le_of_lt htk (Finset.mem_range.mp hk))
      have hf'_in_t : f' ∈ findConeClosed (sliceFiber B (lastCoord y)) :=
        lemma14_findConeClosed_mono (sliceFiber_anti_idx B htk) hf'
      have he'_in_t : dropLast y ∈ findConeClosed (sliceFiber B (lastCoord y)) :=
        lemma15_findConeClosed_isConeClosed (sliceFiber B (lastCoord y)) f' hf'_in_t (dropLast y) hef
      exact Finset.mem_biUnion.mpr ⟨lastCoord y, ht_range, Finset.mem_image.mpr ⟨dropLast y, he'_in_t, rfl⟩⟩

/-- **`[FGS18-E2b]` Degree Preservation of `Algorithm 1` (`findConeClosed_totalDegree_le`):**
If every `e ∈ B` satisfies `monoDeg e ≤ d`, then every `a ∈ findConeClosed B` satisfies
`monoDeg a ≤ d` (so `B ⊆ M_{n, d} → findConeClosed B ⊆ M_{n, d}`). -/
theorem findConeClosed_totalDegree_le : ∀ {n : Nat} {B : Finset (Fin n →₀ Nat)} {d : Nat},
    (∀ e ∈ B, monoDeg e ≤ d) → ∀ a ∈ findConeClosed B, monoDeg a ≤ d
  | 0, _, _, _, a, _ => by
      have ha : a = 0 := by ext i; exact i.elim0
      simp [ha]
  | _ + 1, B, d, hBdeg, a, ha => by
      classical
      rcases Finset.mem_biUnion.mp ha with ⟨j, _, ha_img⟩
      rcases Finset.mem_image.mp ha_img with ⟨s, hs, rfl⟩
      -- Every `e' ∈ sliceFiber B j` has `≥ j + 1` distinct last coordinates in `B`, so some `k ≥ j`.
      have hslice_deg : ∀ e' ∈ sliceFiber B j, monoDeg e' ≤ d - j ∧ j ≤ d := by
        intro e' he'
        have hcard : j + 1 ≤ (fiber B e').card := (Finset.mem_filter.mp he').2
        let coords : Finset Nat := (fiber B e').image lastCoord
        have hcoords_card' : coords.card = (fiber B e').card := by
          refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hlast => ?_
          have h1 : dropLast x₁ = e' := (Finset.mem_filter.mp hx₁).2
          have h2 : dropLast x₂ = e' := (Finset.mem_filter.mp hx₂).2
          rw [← snocMono_dropLast_lastCoord x₁, ← snocMono_dropLast_lastCoord x₂, h1, h2, hlast]
        have hex_ge : ∃ k ∈ coords, j ≤ k := by
          by_contra hall
          push Not at hall
          have hsub : coords ⊆ Finset.range j := fun k hk => Finset.mem_range.mpr (hall k hk)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_range, hcoords_card'] at hle
          omega
        obtain ⟨k, hk_mem, hjk⟩ := hex_ge
        rcases Finset.mem_image.mp hk_mem with ⟨x, hx_fib, rfl⟩
        have hxB : x ∈ B := (Finset.mem_filter.mp hx_fib).1
        have hdrop : dropLast x = e' := (Finset.mem_filter.mp hx_fib).2
        have hxdeg : monoDeg x ≤ d := hBdeg x hxB
        have hdecomp : monoDeg e' + lastCoord x = monoDeg x := by
          rw [← monoDeg_snocMono, ← hdrop, snocMono_dropLast_lastCoord]
        omega
      have hslice_ne : (sliceFiber B j).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, findConeClosed_empty] at hs
        exact Finset.notMem_empty s hs
      obtain ⟨e0, he0⟩ := hslice_ne
      have hj_le_d : j ≤ d := (hslice_deg e0 he0).2
      have hs_deg : monoDeg s ≤ d - j :=
        findConeClosed_totalDegree_le (fun e' he' => (hslice_deg e' he').1) s hs
      rw [monoDeg_snocMono]
      omega

end FindConeClosedAlgorithm

/-! ## Section 4: Binomial Transfer Matrix, Inline `Lemma 16`, & `Lemma 17` -/

section BinomialTransferMatrix

/-- Natural-number transfer matrix entry `T_{a, b} = ∏ i, Nat.choose (b i) (a i)`. -/
def transferEntry {n : Nat} (a b : Fin n →₀ Nat) : Nat :=
  ∏ i : Fin n, Nat.choose (b i) (a i)

/-- `transferEntry a b = 0` unless `a ≤ b` coordinatewise. -/
theorem transferEntry_eq_zero_of_not_le {n : Nat} {a b : Fin n →₀ Nat} (h : ¬ a ≤ b) :
    transferEntry a b = 0 := by
  have hex : ∃ i : Fin n, b i < a i := by
    by_contra hall
    push Not at hall
    exact h hall
  obtain ⟨i, hi⟩ := hex
  unfold transferEntry
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Recursive factorization of `transferEntry` under `snocMono`. -/
theorem transferEntry_snocMono {n : Nat} (a' b' : Fin n →₀ Nat) (j k : Nat) :
    transferEntry (snocMono a' j) (snocMono b' k) = transferEntry a' b' * Nat.choose k j := by
  unfold transferEntry
  rw [Fin.prod_univ_castSucc]
  simp

/-- Submatrix `T_{A, B}` of the binomial transfer matrix over `F`. -/
def transferMat (F : Type*) [CommSemiring F] {n : Nat}
    (A B : Finset (Fin n →₀ Nat)) : Matrix A B F :=
  fun a b => (transferEntry a.1 b.1 : F)

/-- **Inline Falling-Factorial Polynomial Evaluation Identity:**
For every `a, i : Nat`, evaluating `∏ r ∈ Finset.range i, (X - C r)` at `(a : F)` equals
`(i! : F) * (Nat.choose a i : F)`. -/
theorem eval_fallingPoly_eq_factorial_mul_choose {F : Type*} [CommRing F] (a i : Nat) :
    (∏ r ∈ Finset.range i, (Polynomial.X - Polynomial.C (r : F))).eval (a : F) =
      (Nat.factorial i : F) * (Nat.choose a i : F) := by
  have hdesc : (∏ r ∈ Finset.range i, ((a : F) - (r : F))) = (Nat.descFactorial a i : F) := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        by_cases hia : i ≤ a
        · rw [Nat.cast_mul, Nat.cast_sub hia, mul_comm]
        · have hlt : a < i := by omega
          have h0 : Nat.descFactorial a i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
          have h0' : Nat.descFactorial a (i + 1) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0, Nat.cast_zero, zero_mul]
          simp [Nat.sub_eq_zero_of_le (le_of_lt hlt)]
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hdesc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- **Inline `Lemma 16` (`[GKS17, Claim 3.3]`, zero black-boxes via Newton falling-factorial basis):**
For pairwise distinct `a : Fin m → Nat` over any field `F` with
`ringChar F = 0 ∨ (∀ j, a j < ringChar F)`, the `m × m` binomial matrix `M i j = choose (a j) i`
has `M.det ≠ 0` and trivial right kernel `M.mulVec b = 0 → b = 0`. -/
theorem lemma16_binom_matrix_full_rank {F : Type*} [Field F] {m : Nat}
    (a : Fin m → Nat) (ha : Function.Injective a)
    (hchar : ringChar F = 0 ∨ ∀ j : Fin m, a j < ringChar F) :
    let M : Matrix (Fin m) (Fin m) F := fun i j => (Nat.choose (a j) i.val : F)
    M.det ≠ 0 ∧ ∀ b : Fin m → F, M.mulVec b = 0 → b = 0 := by
  classical
  let M : Matrix (Fin m) (Fin m) F := fun i j => (Nat.choose (a j) i.val : F)
  -- Step 1: distinctness of `(a j : F)` and nonvanishing of `(i.val ! : F)` for all `i : Fin m`.
  have haF : Function.Injective (fun j : Fin m => (a j : F)) := by
    intro j₁ j₂ heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (ha h)) with h12 | h21
    · have hsub : ((a j₂ - a j₁ : Nat) : F) = 0 := by
        rw [Nat.cast_sub (le_of_lt h12), heq, sub_self]
      have hdvd := (ringChar.spec F (a j₂ - a j₁)).mp hsub
      rcases hchar with hc0 | hclt
      · rw [hc0, zero_dvd_iff] at hdvd; omega
      · have hlt2 := hclt j₂
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    · have hsub : ((a j₁ - a j₂ : Nat) : F) = 0 := by
        rw [Nat.cast_sub (le_of_lt h21), heq, sub_self]
      have hdvd := (ringChar.spec F (a j₁ - a j₂)).mp hsub
      rcases hchar with hc0 | hclt
      · rw [hc0, zero_dvd_iff] at hdvd; omega
      · have hlt1 := hclt j₁
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
  have hfact_ne : ∀ i : Fin m, (Nat.factorial i.val : F) ≠ 0 := by
    intro i
    rcases hchar with hc0 | hclt
    · intro hz
      have hdvd := (ringChar.spec F (Nat.factorial i.val)).mp hz
      rw [hc0, zero_dvd_iff] at hdvd
      exact Nat.factorial_ne_zero i.val hdvd
    · have hm_le : m ≤ ringChar F := by
        let img : Finset Nat := Finset.univ.image a
        have hsub : img ⊆ Finset.range (ringChar F) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact Finset.mem_range.mpr (hclt j)
        have hcard : img.card = m := by
          rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
        have hle := Finset.card_le_card hsub
        rw [hcard, Finset.card_range] at hle
        exact hle
      have hgen : ∀ r : Nat, r < ringChar F → (Nat.factorial r : F) ≠ 0 := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
            intro hr
            rw [Nat.factorial_succ, Nat.cast_mul]
            refine mul_ne_zero ?_ (ih (by omega))
            intro hz
            have hdvd := (ringChar.spec F (r + 1)).mp hz
            have hle := Nat.le_of_dvd (Nat.succ_pos r) hdvd
            omega
      exact hgen i.val (lt_of_lt_of_le i.isLt hm_le)
  -- Step 2: show `v ᵥ* M = 0 → v = 0` via Newton polynomial `P(X) = ∑ i, (v i / i!) * X^(i↓)`.
  have hrow_li : ∀ v : Fin m → F, v ᵥ* M = 0 → v = 0 := by
    intro v hv
    let fall (r : Nat) : Polynomial F := ∏ t ∈ Finset.range r, (Polynomial.X - Polynomial.C (t : F))
    have hfall_monic : ∀ r : Nat, (fall r).Monic := fun r =>
      Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : F)
    have hfall_deg : ∀ r : Nat, (fall r).natDegree = r := fun r => by
      dsimp only [fall]
      have hmon : ∀ t ∈ Finset.range r, (Polynomial.X - Polynomial.C (t : F)).Monic :=
        fun t _ => Polynomial.monic_X_sub_C (t : F)
      rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    let P : Polynomial F := ∑ i : Fin m, Polynomial.C (v i * (Nat.factorial i.val : F)⁻¹) * fall i.val
    have hP_eval : ∀ j : Fin m, P.eval (a j : F) = 0 := by
      intro j
      rw [Polynomial.eval_finsetSum]
      have hterm : ∀ i : Fin m,
          (Polynomial.C (v i * (Nat.factorial i.val : F)⁻¹) * fall i.val).eval (a j : F) =
            v i * M i j := by
        intro i
        rw [Polynomial.eval_mul, Polynomial.eval_C, eval_fallingPoly_eq_factorial_mul_choose]
        simp only [M]
        rw [mul_assoc, ← mul_assoc ((Nat.factorial i.val : F)⁻¹), inv_mul_cancel₀ (hfact_ne i),
          one_mul]
      simp_rw [hterm]
      exact congrFun hv j
    have hP_deg_lt : P.degree < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe m
      · rw [Polynomial.degree_eq_natDegree hP0]
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          subst hm_eq
          exact hP0 (by simp [P])
        have hnat_le : P.natDegree ≤ m - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [hfall_deg]
          omega
        have hlt_nat : P.natDegree < m := by omega
        exact_mod_cast hlt_nat
    have hP_zero : P = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ haF.injOn hP_deg_lt
        (fun j _ => hP_eval j)
    -- Extract `v i = 0` downward from `m - 1` to `0`.
    have hv_zero : ∀ k : Nat, ∀ i : Fin m, m - k ≤ i.val → v i = 0 := by
      intro k
      induction k with
      | zero =>
          intro i hi
          omega
      | succ k ih =>
          intro i hi
          by_cases hgt : m - k ≤ i.val
          · exact ih i hgt
          · have hcoeff : P.coeff i.val = 0 := by rw [hP_zero]; simp
            rw [Polynomial.finsetSum_coeff] at hcoeff
            have hsingle : (∑ r : Fin m,
                (Polynomial.C (v r * (Nat.factorial r.val : F)⁻¹) * fall r.val).coeff i.val) =
                v i * (Nat.factorial i.val : F)⁻¹ := by
              rw [Finset.sum_eq_single i]
              · have hlc : (fall i.val).coeff i.val = 1 := by
                  have h1 : (fall i.val).coeff (fall i.val).natDegree = 1 :=
                    (hfall_monic i.val).leadingCoeff
                  rwa [hfall_deg i.val] at h1
                rw [Polynomial.coeff_C_mul, hlc, mul_one]
              · intro r _ hne
                rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt_r
                · have hlt' : (fall r.val).natDegree < i.val := by rw [hfall_deg]; exact hlt
                  rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt', mul_zero]
                · have hvr : v r = 0 := ih r (by omega)
                  simp [hvr]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hsingle] at hcoeff
            exact (mul_eq_zero.mp hcoeff).resolve_right (inv_ne_zero (hfact_ne i))
    funext i
    exact hv_zero m i (by omega)
  have hdet_ne : M.det ≠ 0 := by
    by_contra hdet0
    have hnotli : ¬ LinearIndependent F (fun i : Fin m => M i) := by
      intro hli
      have hu : IsUnit M.det :=
        (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
      exact hu.ne_zero hdet0
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    obtain ⟨v, hv_sum, i, hvi⟩ := hnotli
    have hvM : v ᵥ* M = 0 := by
      ext j
      have := congrFun hv_sum j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact hvi (congrFun (hrow_li v hvM) i)
  refine ⟨hdet_ne, fun b hb => ?_⟩
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  change M.mulVec b = 0 at hb
  have hmul := congrArg (fun w => M⁻¹.mulVec w) hb
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hmul

/-- **`[FGS18-E2c]` `ZMod 2` Sharpness Witness for `Lemma 16`:**
For `B = {0, 2}` (`a = ![0, 2]`), the `2 × 2` binomial matrix `[[1, 1], [0, 2]]` has determinant
`0` over `ZMod 2` (`ringChar = 2 ≤ max a_i = 2`), whereas over `ZMod 3` (`3 > 2`) its
determinant is `2 ≠ 0`. -/
theorem lemma16_zmod2_sharpness :
    (let M2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j => (Nat.choose (![0, 2] j) i.val : ZMod 2)
     M2.det = 0) ∧
    (let M3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j => (Nat.choose (![0, 2] j) i.val : ZMod 3)
     M3.det = 2 ∧ M3.det ≠ 0) := by
  constructor
  · dsimp only
    rw [Matrix.det_fin_two]
    decide
  · dsimp only
    rw [Matrix.det_fin_two]
    decide

/-- **Lemma 17 (Forbes–Ghosh–Saxena 2018, Full Rank of Binomial Transfer Submatrix `T_{A, B}`):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, for every `B : Finset (Fin n →₀ Nat)`
with `∀ e ∈ B, monoDeg e ≤ d`, letting `A := findConeClosed B`, the square transfer submatrix
`transferMat F A B` has trivial right kernel (`mulVec b = 0 → b = 0`) and nonzero determinant. -/
theorem lemma17_transferMat_mulVec_eq_zero {F : Type*} [Field F] :
    ∀ {n d : Nat}, (ringChar F = 0 ∨ d < ringChar F) →
      ∀ (B : Finset (Fin n →₀ Nat)), (∀ e ∈ B, monoDeg e ≤ d) →
      ∀ (b : B → F),
        (transferMat F (findConeClosed B) B).mulVec b = 0 → b = 0
  | 0, _, _, B, _, b, hmul => by
      funext ⟨e, he⟩
      have h0 : (transferMat F (findConeClosed B) B).mulVec b ⟨e, he⟩ = 0 :=
        congrFun hmul ⟨e, he⟩
      have he_eq : ∀ x : B, x = ⟨e, he⟩ := fun x => Subtype.ext (by ext i; exact i.elim0)
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨e, he⟩] at h0
      · simp [transferMat, transferEntry] at h0
        exact h0
      · intro x _ hne
        exact absurd (he_eq x) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, d, hchar, B, hBdeg, b, hmul => by
      classical
      -- Inner induction on loop iteration `i`: if `T_{A_i, B} * b = 0`, then `b f = 0` for all
      -- `f ∈ B` with `(fiber B (dropLast f)).card ≤ i`.
      have hinv : ∀ i : Nat,
          (∀ a ∈ findConeClosedStep B i,
            ∑ f : B, (transferEntry a f.1 : F) * b f = 0) →
          ∀ f : B, (fiber B (dropLast f.1)).card ≤ i → b f = 0 := by
        intro i
        induction i with
        | zero =>
            intro _ f hcard
            have hmem : f.1 ∈ fiber B (dropLast f.1) :=
              Finset.mem_filter.mpr ⟨f.2, rfl⟩
            have hpos := Finset.card_pos.mpr ⟨f.1, hmem⟩
            omega
        | succ i ih =>
            intro hzero_succ
            have hprev : ∀ f : B, (fiber B (dropLast f.1)).card ≤ i → b f = 0 := by
              refine ih fun a ha => hzero_succ a ?_
              rcases Finset.mem_biUnion.mp ha with ⟨j, hj, hmem⟩
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hmem⟩
            -- Step A: for each `j ≤ i`, form compressed vector `c_j` on `sliceFiber B j` and prove `c_j = 0`.
            have hcj_zero : ∀ j : Nat, j < i + 1 →
                ∀ e' ∈ sliceFiber B j,
                  ∑ x ∈ (fiber B e').attach,
                    (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ = 0 := by
              intro j hj
              let Fj := sliceFiber B j
              let Sj := findConeClosed Fj
              let cj : Fj → F := fun e' =>
                ∑ x ∈ (fiber B e'.1).attach,
                  (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
              have hFj_deg : ∀ e' ∈ Fj, monoDeg e' ≤ d := by
                intro e' he'
                rcases Finset.mem_image.mp (Finset.mem_filter.mp he').1 with ⟨x, hxB, rfl⟩
                have hdec := monoDeg_snocMono (dropLast x) (lastCoord x)
                rw [snocMono_dropLast_lastCoord] at hdec
                have hxd := hBdeg x hxB
                omega
              have hmul_cj : (transferMat F Sj Fj).mulVec cj = 0 := by
                funext ⟨s, hs⟩
                have hs_in : snocMono s j ∈ findConeClosedStep B (i + 1) :=
                  Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
                    Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
                have hrow0 := hzero_succ (snocMono s j) hs_in
                -- Partition `B` into fibers over `projB B`.
                have hpart :
                    (∑ f : B, (transferEntry (snocMono s j) f.1 : F) * b f) =
                    ∑ e' ∈ projB B,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ := by
                  have hB_part : B = (projB B).biUnion (fiber B) := by
                    ext x
                    simp only [Finset.mem_biUnion, projB, fiber, Finset.mem_image, Finset.mem_filter]
                    exact ⟨fun hx => ⟨dropLast x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
                  have hdisj : Set.PairwiseDisjoint (projB B : Set (Fin n →₀ Nat)) (fiber B) := by
                    intro e₁ _ e₂ _ hne
                    dsimp only [Function.onFun]
                    rw [Finset.disjoint_left]
                    intro x h1 h2
                    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  let g (x : Fin (n + 1) →₀ Nat) : F :=
                    if hx : x ∈ B then (transferEntry (snocMono s j) x : F) * b ⟨x, hx⟩ else 0
                  have hLHS : (∑ f : B, (transferEntry (snocMono s j) f.1 : F) * b f) =
                      ∑ x ∈ B, g x := by
                    rw [← Finset.sum_attach B]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    simp [g, x.2]
                  rw [hLHS]
                  conv_lhs => rw [hB_part, Finset.sum_biUnion hdisj]
                  refine Finset.sum_congr rfl fun e' _ => ?_
                  rw [← Finset.sum_attach (fiber B e'), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  have hxB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
                  have hxDrop : dropLast x.1 = e' := (Finset.mem_filter.mp x.2).2
                  have hte : transferEntry (snocMono s j) x.1 =
                      transferEntry s e' * Nat.choose (lastCoord x.1) j := by
                    conv_lhs => rw [← snocMono_dropLast_lastCoord x.1, hxDrop]
                    exact transferEntry_snocMono s e' j (lastCoord x.1)
                  simp only [g, hxB, ↓reduceDIte, hte, Nat.cast_mul, mul_assoc]
                rw [hpart] at hrow0
                -- Restrict `projB B` to `Fj`: fibers outside `Fj` have size `≤ j ≤ i`, so `b = 0`!
                have hrestrict :
                    (∑ e' ∈ projB B,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) =
                    ∑ e' ∈ Fj,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ := by
                  refine (Finset.sum_subset (Finset.filter_subset _ _) fun e' he' hnot => ?_).symm
                  have hsmall : (fiber B e').card ≤ i := by
                    have hnot' : ¬ j + 1 ≤ (fiber B e').card := fun h =>
                      hnot (Finset.mem_filter.mpr ⟨he', h⟩)
                    omega
                  have hinner0 :
                      (∑ x ∈ (fiber B e').attach,
                        (Nat.choose (lastCoord x.1) j : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) = 0 := by
                    refine Finset.sum_eq_zero fun x _ => ?_
                    have hxDrop : dropLast x.1 = e' := (Finset.mem_filter.mp x.2).2
                    have hcard_x : (fiber B (dropLast x.1)).card ≤ i := by rw [hxDrop]; exact hsmall
                    have hbx0 : b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ = 0 :=
                      hprev ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ hcard_x
                    rw [hbx0, mul_zero]
                  rw [hinner0, mul_zero]
                rw [hrestrict] at hrow0
                change ∑ e' : Fj, (transferEntry s e'.1 : F) * cj e' = 0
                rw [← Finset.sum_attach Fj] at hrow0
                exact hrow0
              have hcj0 := lemma17_transferMat_mulVec_eq_zero hchar Fj hFj_deg cj hmul_cj
              intro e' he'
              exact congrFun hcj0 ⟨e', he'⟩
            -- Step B: for any `f ∈ B` with `(fiber B (dropLast f)).card = i + 1`, apply Lemma 16!
            intro f hcard_le
            rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq
            · exact hprev f (Nat.lt_succ_iff.mp hlt)
            · let e' := dropLast f.1
              have he'_card : (fiber B e').card = i + 1 := heq
              have he'_proj : e' ∈ projB B := Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩
              let enum : Fin (i + 1) ≃ fiber B e' :=
                (Fintype.equivFinOfCardEq (by simp [he'_card])).symm
              let aCoord : Fin (i + 1) → Nat := fun r => lastCoord (enum r).1
              have haInj : Function.Injective aCoord := by
                intro r₁ r₂ hlast
                have h1 : dropLast (enum r₁).1 = e' := (Finset.mem_filter.mp (enum r₁).2).2
                have h2 : dropLast (enum r₂).1 = e' := (Finset.mem_filter.mp (enum r₂).2).2
                have heq_mono : (enum r₁).1 = (enum r₂).1 := by
                  rw [← snocMono_dropLast_lastCoord (enum r₁).1,
                    ← snocMono_dropLast_lastCoord (enum r₂).1, h1, h2]
                  exact congrArg (snocMono e') hlast
                exact enum.injective (Subtype.ext heq_mono)
              have haChar : ringChar F = 0 ∨ ∀ r : Fin (i + 1), aCoord r < ringChar F := by
                rcases hchar with hc0 | hclt
                · exact Or.inl hc0
                · refine Or.inr fun r => lt_of_le_of_lt ?_ hclt
                  have hxB : (enum r).1 ∈ B := (Finset.mem_filter.mp (enum r).2).1
                  exact (coord_le_monoDeg (enum r).1 (Fin.last n)).trans (hBdeg _ hxB)
              let bVec : Fin (i + 1) → F := fun r =>
                b ⟨(enum r).1, (Finset.mem_filter.mp (enum r).2).1⟩
              let M : Matrix (Fin (i + 1)) (Fin (i + 1)) F :=
                fun j r => (Nat.choose (aCoord r) j.val : F)
              have hMb : M.mulVec bVec = 0 := by
                funext j
                have he'_slice : e' ∈ sliceFiber B j.val :=
                  Finset.mem_filter.mpr ⟨he'_proj, by omega⟩
                have hcj := hcj_zero j.val j.isLt e' he'_slice
                change ∑ r : Fin (i + 1), M j r * bVec r = 0
                have hreidx :
                    (∑ r : Fin (i + 1), M j r * bVec r) =
                    ∑ x ∈ (fiber B e').attach,
                      (Nat.choose (lastCoord x.1) j.val : F) * b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ := by
                  exact Equiv.sum_comp enum
                    (fun x : fiber B e' =>
                      (Nat.choose (lastCoord x.1) j.val : F) *
                        b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
                rw [hreidx, hcj]
              have hbVec0 : bVec = 0 := (lemma16_binom_matrix_full_rank aCoord haInj haChar).2 bVec hMb
              have hf_fib : f.1 ∈ fiber B e' := Finset.mem_filter.mpr ⟨f.2, rfl⟩
              let r0 : Fin (i + 1) := enum.symm ⟨f.1, hf_fib⟩
              have hr0_val : (enum r0).1 = f.1 := by simp [r0]
              have h0 := congrFun hbVec0 r0
              simpa only [bVec, hr0_val, Pi.zero_apply] using h0
      funext f
      have hf_proj : dropLast f.1 ∈ projB B := Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩
      have hf_le : (fiber B (dropLast f.1)).card ≤ maxFiber B :=
        Finset.le_sup (f := fun x => (fiber B x).card) hf_proj
      refine hinv (maxFiber B) (fun a ha => ?_) f hf_le
      have h0 := congrFun hmul ⟨a, ha⟩
      simpa only [Matrix.mulVec, dotProduct, transferMat, Pi.zero_apply] using h0

/-- Determinant form of `Lemma 17`: for any indexing equivalences `eA : Fin m ≃ findConeClosed B`
and `eB : Fin m ≃ B`, `((transferMat F (findConeClosed B) B).submatrix eA eB).det ≠ 0`. -/
theorem lemma17_transferMat_det_ne_zero {F : Type*} [Field F] {n d m : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (B : Finset (Fin n →₀ Nat)) (hBdeg : ∀ e ∈ B, monoDeg e ≤ d)
    (eA : Fin m ≃ findConeClosed B) (eB : Fin m ≃ B) :
    ((transferMat F (findConeClosed B) B).submatrix eA eB).det ≠ 0 := by
  let M : Matrix (Fin m) (Fin m) F := (transferMat F (findConeClosed B) B).submatrix eA eB
  have hker : ∀ v : Fin m → F, M.mulVec v = 0 → v = 0 := by
    intro v hv
    let b : B → F := fun x => v (eB.symm x)
    have hmul : (transferMat F (findConeClosed B) B).mulVec b = 0 := by
      funext a
      have h0 := congrFun hv (eA.symm a)
      rw [Matrix.mulVec, dotProduct] at h0 ⊢
      have hreidx :
          (∑ j : Fin m, M (eA.symm a) j * v j) =
          ∑ x : B, transferMat F (findConeClosed B) B a x * b x := by
        have h1 : (∑ j : Fin m, M (eA.symm a) j * v j) =
            ∑ j : Fin m, transferMat F (findConeClosed B) B a (eB j) * b (eB j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [M, b]
        rw [h1]
        exact Equiv.sum_comp eB (fun x : B => transferMat F (findConeClosed B) B a x * b x)
      rwa [← hreidx]
    have hb0 := lemma17_transferMat_mulVec_eq_zero hchar B hBdeg b hmul
    funext j
    have h0 := congrFun hb0 (eB j)
    simpa [b] using h0
  by_contra hdet0
  have hnotli : ¬ LinearIndependent F (fun j : Fin m => M.transpose j) := by
    intro hli
    have hu : IsUnit M.transpose.det :=
      (Matrix.isUnit_iff_isUnit_det M.transpose).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
    rw [Matrix.det_transpose] at hu
    exact hu.ne_zero hdet0
  rw [Fintype.linearIndependent_iff] at hnotli
  push Not at hnotli
  obtain ⟨v, hv_sum, j, hvj⟩ := hnotli
  have hMv : M.mulVec v = 0 := by
    ext i
    have := congrFun hv_sum i
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using this
  exact hvj (congrFun (hker v hMv) j)

end BinomialTransferMatrix

/-! ## Section 5: Inline Cauchy–Binet, Shift Equation `D · F' = T · D · F`, & `Theorem 2` -/

section CauchyBinetAndTheorem2

/-- **Inline Cauchy–Binet Formula (Zero Black-Box, Arbitrary Commutative Ring `R`):**
For any `A : Matrix (Fin k) (Fin m) R` and `B : Matrix (Fin m) (Fin k) R`,
`(A * B).det = ∑ S ∈ univ.powersetCard k, det (A.submatrix id emb_S) * det (B.submatrix emb_S id)`. -/
theorem cauchy_binet {R : Type*} [CommRing R] {k m : Nat}
    (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        if hS : S.card = k then
          let emb : Fin k → Fin m := fun i => S.orderEmbOfFin hS i
          (A.submatrix id emb).det * (B.submatrix emb id).det
        else 0 := by
  classical
  -- Step 1: expand `det (A * B)` over all functions `f : Fin k → Fin m`.
  have hexpand : (A * B).det =
      ∑ f : Fin k → Fin m, (∏ i : Fin k, A i (f i)) * (Matrix.of fun i j => B (f i) j).det := by
    rw [← Matrix.det_transpose (A * B), Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, (A * B)ᵀ (σ i) i) =
          ∑ f : Fin k → Fin m, (∏ i : Fin k, A i (f i)) * ∏ i : Fin k, B (f i) (σ i) := by
      intro σ
      simp_rw [Matrix.transpose_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
    simp_rw [hperm, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun i j => B (f i) j), Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact (mul_smul_comm (Equiv.Perm.sign σ) _ _).symm
  rw [hexpand]
  -- Step 2: non-injective `f` has repeated rows in `fun i j => B (f i) j`, hence determinant `0`.
  let injSet : Finset (Fin k → Fin m) := Finset.univ.filter Function.Injective
  have hinj_only :
      (∑ f : Fin k → Fin m, (∏ i : Fin k, A i (f i)) * (Matrix.of fun i j => B (f i) j).det) =
      ∑ f ∈ injSet, (∏ i : Fin k, A i (f i)) * (Matrix.of fun i j => B (f i) j).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_).symm
    have hnotinj : ¬ Function.Injective f := fun hi =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i₁, i₂, hfeq, hine⟩ := hnotinj
    have hdet0 : (Matrix.of fun i j => B (f i) j).det = 0 :=
      Matrix.det_zero_of_row_eq hine (by ext j; simp [hfeq])
    rw [hdet0, mul_zero]
  rw [hinj_only]
  -- Step 3: group injective functions `f : Fin k → Fin m` by their image `S = Finset.univ.image f`.
  let imgOf (f : Fin k → Fin m) : Finset (Fin m) := Finset.univ.image f
  have hmaps : ∀ f ∈ injSet, imgOf f ∈ (Finset.univ : Finset (Fin m)).powersetCard k := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp only [imgOf]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hSmem => ?_
  have hS : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
  simp only [hS, ↓reduceDIte]
  let emb : Fin k → Fin m := fun i => S.orderEmbOfFin hS i
  -- Bijection between `Equiv.Perm (Fin k)` and `{f ∈ injSet | imgOf f = S}` via `τ ↦ emb ∘ τ`.
  let ofPerm (τ : Equiv.Perm (Fin k)) : Fin k → Fin m := fun i => emb (τ i)
  have hfib_eq : injSet.filter (fun f => imgOf f = S) = Finset.univ.image ofPerm := by
    ext f
    simp only [Finset.mem_filter, injSet, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hinj, himg⟩
      have hmem : ∀ i : Fin k, f i ∈ S := fun i => himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      let eEmb : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
      let fSub : Fin k → S := fun i => ⟨f i, hmem i⟩
      have hfSub_inj : Function.Injective fSub := fun i j h => hinj (congrArg Subtype.val h)
      have hfSub_bij : Function.Bijective fSub :=
        (Fintype.bijective_iff_injective_and_card fSub).mpr ⟨hfSub_inj, by simp [hS]⟩
      let τ : Equiv.Perm (Fin k) := (Equiv.ofBijective fSub hfSub_bij).trans eEmb.symm
      refine ⟨τ, ?_⟩
      funext i
      change (eEmb (eEmb.symm (fSub i))).1 = f i
      simp [fSub]
    · rintro ⟨τ, rfl⟩
      have hemb_inj : Function.Injective emb := (S.orderEmbOfFin hS).injective
      refine ⟨hemb_inj.comp τ.injective, ?_⟩
      ext x
      simp only [imgOf, Finset.mem_image, Finset.mem_univ, true_and, ofPerm]
      constructor
      · rintro ⟨i, rfl⟩
        exact S.orderEmbOfFin_mem hS (τ i)
      · intro hx
        obtain ⟨j, hj⟩ := (S.orderIsoOfFin hS).surjective ⟨x, hx⟩
        exact ⟨τ.symm j, by simpa [emb] using congrArg Subtype.val hj⟩
  have hofPerm_inj : Function.Injective ofPerm := by
    intro τ₁ τ₂ heq
    apply Equiv.ext
    intro i
    exact (S.orderEmbOfFin hS).injective (congrFun heq i)
  rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h => hofPerm_inj h)]
  have hterm_perm : ∀ τ : Equiv.Perm (Fin k),
      (∏ i : Fin k, A i (ofPerm τ i)) * (Matrix.of fun i j => B (ofPerm τ i) j).det =
      (Equiv.Perm.sign τ • ∏ i : Fin k, (A.submatrix id emb)ᵀ (τ i) i) *
        (B.submatrix emb id).det := by
    intro τ
    have hBsub : (Matrix.of fun i j => B (ofPerm τ i) j) = (B.submatrix emb id).submatrix τ id := by
      apply Matrix.ext; intro i j; rfl
    rw [hBsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
    simp only [ofPerm, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    ring
  simp_rw [hterm_perm, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.det_transpose (A.submatrix id emb), Matrix.det_apply]

/-- Variable-shift of vector polynomial `f` by `t^w` over `Polynomial F` (`𝔽[t]`):
`f(x_0 + t^{w_0}, …, x_{n-1} + t^{w_{n-1}})`. -/
noncomputable def shiftPolyVec {F : Type*} [CommSemiring F] {n k : Nat}
    (w : Fin n → Nat) (f : Fin k → MvPolynomial (Fin n) F) :
    Fin k → MvPolynomial (Fin n) (Polynomial F) :=
  fun j =>
    MvPolynomial.aeval (R := F)
      (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i)) (f j)

/-- Variable-shift of vector polynomial `f` by `t^w` over `RatFunc F` (`𝔽(t)`). -/
noncomputable def shiftRatFuncVec {F : Type*} [Field F] {n k : Nat}
    (w : Fin n → Nat) (f : Fin k → MvPolynomial (Fin n) F) :
    Fin k → MvPolynomial (Fin n) (RatFunc F) :=
  fun j => MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) (shiftPolyVec w f j)

/-- Exact binomial shift expansion of a single monomial `x^b` under `x_i ↦ x_i + t^{w_i}`:
`t^{w(a)} * coeff_a (∏_i (X_i + t^{w_i})^{b_i}) = T_{a, b} * t^{w(b)}` in `Polynomial F`. -/
theorem coeff_shift_monomial_mul_pow {F : Type*} [CommRing F] {n : Nat}
    (w : Fin n → Nat) (a b : Fin n →₀ Nat) :
    Polynomial.X ^ monomialWeight w a *
      (MvPolynomial.aeval (R := F) (S₁ := MvPolynomial (Fin n) (Polynomial F))
        (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i))
        (MvPolynomial.monomial b (1 : F))).coeff a =
    (transferEntry a b : Polynomial F) * Polynomial.X ^ monomialWeight w b := by
  classical
  -- Expand `aeval ... (monomial b 1) = ∏ i, (X i + C (t^{w i}))^{b i}` via binomial theorem.
  have hprod_bin :
      MvPolynomial.aeval (R := F) (S₁ := MvPolynomial (Fin n) (Polynomial F))
        (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i))
        (MvPolynomial.monomial b (1 : F)) =
      ∑ μ ∈ monomialCone b,
        MvPolynomial.monomial μ
          ((transferEntry μ b : Polynomial F) *
            Polynomial.X ^ (∑ i : Fin n, (b i - μ i) * w i)) := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hfactor : ∀ i : Fin n,
        (MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i) :
          MvPolynomial (Fin n) (Polynomial F)) ^ (b i) =
        ∑ r : Finset.range (b i + 1),
          MvPolynomial.monomial (Finsupp.single i r.1)
            ((Nat.choose (b i) r.1 : Polynomial F) * Polynomial.X ^ ((b i - r.1) * w i)) := by
      intro i
      rw [add_pow, ← Finset.sum_attach (Finset.range (b i + 1))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, ← map_pow, ← pow_mul, mul_comm (w i),
        MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
      simp only [map_mul, map_natCast, map_one, one_mul]
      ring
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    -- Reindex `σ : (i : Fin n) → Finset.range (b i + 1)` via `Fintype.piFinset` to `monomialCone b`.
    have hreindex :
        (∑ σ : (i : Fin n) → Finset.range (b i + 1),
          ∏ i : Fin n,
            MvPolynomial.monomial (Finsupp.single i (σ i).1)
              ((Nat.choose (b i) (σ i).1 : Polynomial F) *
                Polynomial.X ^ ((b i - (σ i).1) * w i))) =
        ∑ g ∈ Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)),
          ∏ i : Fin n,
            MvPolynomial.monomial (Finsupp.single i (g i))
              ((Nat.choose (b i) (g i) : Polynomial F) *
                Polynomial.X ^ ((b i - g i) * w i)) := by
      let ePi : ((i : Fin n) → Finset.range (b i + 1)) ≃
          Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)) :=
        { toFun := fun σ => ⟨fun i => (σ i).1, Fintype.mem_piFinset.mpr fun i => (σ i).2⟩
          invFun := fun g => fun i => ⟨g.1 i, Fintype.mem_piFinset.mp g.2 i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_attach (Fintype.piFinset fun i : Fin n => Finset.range (b i + 1))]
      exact Equiv.sum_comp ePi (fun g : Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)) =>
        ∏ i : Fin n,
          MvPolynomial.monomial (Finsupp.single i (g.1 i))
            ((Nat.choose (b i) (g.1 i) : Polynomial F) *
              Polynomial.X ^ ((b i - g.1 i) * w i)))
    rw [hreindex, monomialCone, Finset.sum_map]
    refine Finset.sum_congr rfl fun g _ => ?_
    let μ : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm g
    have hmono_prod : ∀ (s : Finset (Fin n)) (e : Fin n → Fin n →₀ Nat) (c : Fin n → Polynomial F),
        (∏ i ∈ s, MvPolynomial.monomial (e i) (c i)) =
          MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
      intro s e c
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
            Finset.sum_insert ha, Finset.prod_insert ha]
    rw [hmono_prod]
    have hexp : (∑ i : Fin n, Finsupp.single i (g i)) = Finsupp.equivFunOnFinite.symm.toEmbedding g := by
      apply Finsupp.ext
      intro i
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    rw [hexp]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [transferEntry]
  rw [hprod_bin, MvPolynomial.coeff_sum]
  by_cases hab : a ≤ b
  · have ha_cone : a ∈ monomialCone b := mem_monomialCone_iff.mpr hab
    rw [Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      have hweight : monomialWeight w a + ∑ i : Fin n, (b i - a i) * w i = monomialWeight w b := by
        unfold monomialWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Nat.add_mul, Nat.add_sub_of_le (hab i)]
      calc Polynomial.X ^ monomialWeight w a *
            ((transferEntry a b : Polynomial F) * Polynomial.X ^ ∑ i : Fin n, (b i - a i) * w i)
          = (transferEntry a b : Polynomial F) *
              (Polynomial.X ^ monomialWeight w a * Polynomial.X ^ ∑ i : Fin n, (b i - a i) * w i) := by ring
        _ = (transferEntry a b : Polynomial F) * Polynomial.X ^ monomialWeight w b := by
              rw [← pow_add, hweight]
    · intro μ _ hne
      rw [MvPolynomial.coeff_monomial]
      simp [hne]
    · intro h; exact absurd ha_cone h
  · have hzero_sum :
        (∑ μ ∈ monomialCone b,
          (MvPolynomial.monomial μ
            ((transferEntry μ b : Polynomial F) *
              Polynomial.X ^ ∑ i : Fin n, (b i - μ i) * w i)).coeff a) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : μ ≠ a := fun h => hab (h ▸ mem_monomialCone_iff.mp hμ)
      rw [MvPolynomial.coeff_monomial]
      simp [hne]
    rw [hzero_sum, mul_zero, transferEntry_eq_zero_of_not_le hab, Nat.cast_zero, zero_mul]

/-- **Polynomial Shift Matrix Equation `D · F' = T · D · F` (`Eq. (2)` / `Eq. (3)` over `𝔽[t]`):**
For every `f : Fin k → MvPolynomial (Fin n) F` with `∀ j, (f j).totalDegree ≤ d`, every
`a : Fin n →₀ Nat`, and every `j : Fin k`:
`X^{w(a)} * (shiftPolyVec w f j).coeff a = ∑ b ∈ M_{n, d}, T_{a, b} * X^{w(b)} * C ((f j).coeff b)`. -/
theorem shiftPolyVec_transfer_eq {F : Type*} [CommRing F] {n k d : Nat}
    (w : Fin n → Nat) {f : Fin k → MvPolynomial (Fin n) F}
    (hdeg : ∀ j : Fin k, (f j).totalDegree ≤ d) (a : Fin n →₀ Nat) (j : Fin k) :
    Polynomial.X ^ monomialWeight w a * (shiftPolyVec w f j).coeff a =
      ∑ b ∈ monomialsOfDegLe n d,
        (transferEntry a b : Polynomial F) * Polynomial.X ^ monomialWeight w b *
          Polynomial.C ((f j).coeff b) := by
  classical
  have hf_exp : f j = ∑ b ∈ monomialsOfDegLe n d,
      MvPolynomial.C ((f j).coeff b) * MvPolynomial.monomial b (1 : F) := by
    conv_lhs => rw [MvPolynomial.as_sum (f j)]
    rw [Finset.sum_subset (support_subset_monomialsOfDegLe (hdeg j))]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    · intro b _ hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  unfold shiftPolyVec
  conv_lhs => rw [hf_exp]
  rw [map_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, MvPolynomial.aeval_C,
    IsScalarTower.algebraMap_apply F (Polynomial F) (MvPolynomial (Fin n) (Polynomial F)),
    MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  calc Polynomial.X ^ monomialWeight w a *
        (Polynomial.C ((f j).coeff b) *
          (MvPolynomial.aeval (R := F) (S₁ := MvPolynomial (Fin n) (Polynomial F))
            (fun i => MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i))
            (MvPolynomial.monomial b (1 : F))).coeff a)
      = (Polynomial.X ^ monomialWeight w a *
          (MvPolynomial.aeval (R := F) (S₁ := MvPolynomial (Fin n) (Polynomial F))
            (fun i => MvPolynomial.X i + MvPolynomial.C (Polynomial.X ^ w i))
            (MvPolynomial.monomial b (1 : F))).coeff a) * Polynomial.C ((f j).coeff b) := by ring
    _ = (transferEntry a b : Polynomial F) * Polynomial.X ^ monomialWeight w b *
          Polynomial.C ((f j).coeff b) := by rw [coeff_shift_monomial_mul_pow]

/-- Every coefficient vector of `shiftRatFuncVec w f` lies in the `RatFunc F`-span of the lifted
coefficient vectors of `B` whenever `IsCoeffBasis f B`. -/
theorem coeffSpan_shiftRatFuncVec_le_lifted_span {F : Type*} [Field F] {n k d : Nat}
    (w : Fin n → Nat) {f : Fin k → MvPolynomial (Fin n) F}
    (hdeg : ∀ j : Fin k, (f j).totalDegree ≤ d) {B : Finset (Fin n →₀ Nat)}
    (hB : IsCoeffBasis f B) :
    let ι : F →+* RatFunc F := (algebraMap (Polynomial F) (RatFunc F)).comp Polynomial.C
    coeffSpan (shiftRatFuncVec w f) ≤
      Submodule.span (RatFunc F) (Set.range fun b : B => fun j : Fin k => ι (vecCoeff f b.1 j)) := by
  classical
  intro ι
  let W : Submodule (RatFunc F) (Fin k → RatFunc F) :=
    Submodule.span (RatFunc F) (Set.range fun b : B => fun j : Fin k => ι (vecCoeff f b.1 j))
  -- First show every lifted `vecCoeff f μ` belongs to `W`.
  have hlifted : ∀ μ : Fin n →₀ Nat, (fun j : Fin k => ι (vecCoeff f μ j)) ∈ W := by
    intro μ
    have hmem : vecCoeff f μ ∈ Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) := by
      rw [hB.2]
      exact Submodule.subset_span ⟨μ, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨b, hbB, rfl⟩
      exact Submodule.subset_span ⟨⟨b, hbB⟩, rfl⟩
    · have hz : (fun j : Fin k => ι ((0 : Fin k → F) j)) = 0 := by ext _; simp
      rw [hz]
      exact Submodule.zero_mem W
    · intro x y _ _ hx hy
      have hadd : (fun j : Fin k => ι ((x + y) j)) =
          (fun j : Fin k => ι (x j)) + (fun j : Fin k => ι (y j)) := by
        ext j; simp
      rw [hadd]
      exact Submodule.add_mem W hx hy
    · intro c x _ hx
      have hsm : (fun j : Fin k => ι ((c • x) j)) = (ι c) • (fun j : Fin k => ι (x j)) := by
        ext j; simp
      rw [hsm]
      exact Submodule.smul_mem W (ι c) hx
  rw [coeffSpan, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  let tPow : RatFunc F := algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ monomialWeight w a)
  have htPow_ne : tPow ≠ 0 := by
    have hXne : (Polynomial.X ^ monomialWeight w a : Polynomial F) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    exact fun h => hXne ((IsFractionRing.injective (Polynomial F) (RatFunc F))
      (h.trans (map_zero _).symm))
  have hscaled : tPow • vecCoeff (shiftRatFuncVec w f) a ∈ W := by
    have heq : tPow • vecCoeff (shiftRatFuncVec w f) a =
        ∑ b ∈ monomialsOfDegLe n d,
          (algebraMap (Polynomial F) (RatFunc F)
            ((transferEntry a b : Polynomial F) * Polynomial.X ^ monomialWeight w b)) •
            (fun j : Fin k => ι (vecCoeff f b j)) := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, vecCoeff, shiftRatFuncVec,
        MvPolynomial.coeff_map, tPow, ι, RingHom.comp_apply]
      rw [← map_mul, shiftPolyVec_transfer_eq w hdeg a j, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
    rw [heq]
    exact Submodule.sum_mem W fun b _ => Submodule.smul_mem W _ (hlifted b)
  have hinv := Submodule.smul_mem W tPow⁻¹ hscaled
  rwa [smul_smul, inv_mul_cancel₀ htPow_ne, one_smul] at hinv

/-- Existence of a full-rank `r × r` column submatrix for any `r` linearly independent vectors in
`F^k`. -/
theorem exists_full_rank_col_submatrix {F : Type*} [Field F] {r k : Nat}
    (M : Matrix (Fin r) (Fin k) F) (hli : LinearIndependent F (fun i : Fin r => M i)) :
    ∃ col : Fin r → Fin k, (M.submatrix id col).det ≠ 0 := by
  classical
  -- The `r` rows of `M` are linearly independent, so the linear map `v ↦ v ᵥ* M` has rank `r`.
  -- Equivalently, the column space `span {Mᵀ j | j : Fin k}` has `finrank = r`, so `r` columns
  -- form a basis of `Fin r → F`.
  let colVec : Fin k → (Fin r → F) := fun j i => M i j
  have hspan_top : Submodule.span F (Set.range colVec) = ⊤ := by
    by_contra hne
    -- If span ≠ ⊤, find a nonzero linear functional `v : Fin r → F` vanishing on all columns.
    have hlt : Module.finrank F (Submodule.span F (Set.range colVec)) < Module.finrank F (Fin r → F) := by
      have hle := Submodule.finrank_le (Submodule.span F (Set.range colVec))
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exact absurd (Submodule.eq_top_of_finrank_eq heq) hne
    -- Build the linear map `L : (Fin r → F) →ₗ[F] (Fin k → F)` sending `v ↦ v ᵥ* M`.
    let L : (Fin r → F) →ₗ[F] (Fin k → F) := Matrix.vecMulLinear M
    have hker_bot : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hsum : ∑ i : Fin r, v i • M i = 0 := by
        ext j
        have h0 := congrFun hv j
        simpa [L, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
      exact funext ((Fintype.linearIndependent_iff.mp hli) v hsum)
    have hrange := LinearMap.finrank_range_add_finrank_ker L
    rw [hker_bot, finrank_bot, add_zero, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_self, mul_one] at hrange
    -- `M.rank = finrank (range M.mulVecLin) = Mᵀ.rank = finrank (range L)`.
    have hcol_span : LinearMap.range M.mulVecLin = Submodule.span F (Set.range colVec) := by
      ext u
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        ext i
        simp [colVec, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm]
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        ext i
        simp [colVec, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm]
    have htrans_lin : M.transpose.mulVecLin = L := by
      ext v j
      simp [L, Matrix.vecMul, dotProduct, mul_comm]
    have hrank_eq : M.rank = Module.finrank F (LinearMap.range L) := by
      rw [← Matrix.rank_transpose M, Matrix.rank, htrans_lin]
    rw [← hcol_span] at hlt
    have hfr_r : Module.finrank F (Fin r → F) = r := by
      rw [Module.finrank_pi_fintype]; simp
    rw [hfr_r] at hlt
    change M.rank < r at hlt
    omega
  -- Extract a basis of `Fin r → F` from `Set.range colVec`.
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent F (Set.range colVec)
  rw [hspan_top] at hI_span
  have hI_card : Nat.card I = r := by
    let bas := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have hfr := Module.finrank_eq_nat_card_basis bas
    rw [Module.finrank_pi_fintype] at hfr
    simpa using hfr.symm
  have hI_fin : I.Finite := (Set.finite_range colVec).subset hI_sub
  have : Fintype I := hI_fin.fintype
  have hcard_f : Fintype.card I = r := by
    rw [← Nat.card_eq_fintype_card, hI_card]
  let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard_f).symm
  let col : Fin r → Fin k := fun a => Classical.choose (hI_sub (eI a).2)
  have hcol_eq : ∀ a : Fin r, colVec (col a) = (eI a).1 :=
    fun a => Classical.choose_spec (hI_sub (eI a).2)
  have hli_cols : LinearIndependent F (fun a : Fin r => colVec (col a)) := by
    have hcomp : (fun a : Fin r => colVec (col a)) = (fun x : I => (x : Fin r → F)) ∘ eI := by
      funext a; exact hcol_eq a
    rw [hcomp]
    exact hI_li.comp eI eI.injective
  refine ⟨col, ?_⟩
  have hli_trans : LinearIndependent F (M.submatrix id col).transpose.row := hli_cols
  have hu : IsUnit (M.submatrix id col).transpose.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli_trans)
  rw [Matrix.det_transpose] at hu
  exact hu.ne_zero

/-- **Theorem 2 (Forbes–Ghosh–Saxena 2018, with `[FGS18-E3a]` Unified `k' = finrank F (coeffSpan f)`):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, let `f : Fin k → MvPolynomial (Fin n) F`
have `∀ j, (f j).totalDegree ≤ d`, and let `w : Fin n → Nat` be a basis-isolating weight
assignment isolating `B`. Then `A := findConeClosed B` is a **cone-closed basis** of the shifted
vector polynomial `f(x + t^w)` over `RatFunc F` (`𝔽(t)`), handling all ranks `0 ≤ |B| ≤ k`
uniformly (including `|B| = 0` and `|B| < k`). -/
theorem theorem2_shift_has_coneClosed_basis {F : Type*} [Field F] {n k d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (w : Fin n → Nat) (f : Fin k → MvPolynomial (Fin n) F)
    (hdeg : ∀ j : Fin k, (f j).totalDegree ≤ d)
    (B : Finset (Fin n →₀ Nat)) (hiso : IsBasisIsolating w f B) :
    let A := findConeClosed B
    IsConeClosed A ∧
    (∀ a ∈ A, monoDeg a ≤ d) ∧
    IsCoeffBasis (shiftRatFuncVec w f) A ∧
    HasConeClosedBasis (shiftRatFuncVec w f) := by
  classical
  let A := findConeClosed B
  have hAclosed : IsConeClosed A := lemma15_findConeClosed_isConeClosed B
  have hBsub : B ⊆ monomialsOfDegLe n d :=
    (isCoeffBasis_card_le_and_subset hiso.1).2.trans (vecSupport_subset_monomialsOfDegLe hdeg)
  have hBdeg : ∀ e ∈ B, monoDeg e ≤ d := fun e he => mem_monomialsOfDegLe_iff.mp (hBsub he)
  have hAdeg : ∀ a ∈ A, monoDeg a ≤ d := findConeClosed_totalDegree_le hBdeg
  -- Let `r = B.card = A.card`, pick a full-rank `r × r` column subset `col : Fin r → Fin k` on `B`.
  let r := B.card
  have hAcard : A.card = r := lemma14_findConeClosed_card B
  let eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let FB_full : Matrix (Fin r) (Fin k) F := fun i j => vecCoeff f (eB i).1 j
  have hFB_li : LinearIndependent F (fun i : Fin r => FB_full i) :=
    hiso.1.1.comp eB eB.injective
  obtain ⟨col, hFB_det⟩ := exists_full_rank_col_submatrix FB_full hFB_li
  -- Index `M = monomialsOfDegLe n d` by `Fin m`.
  let M := monomialsOfDegLe n d
  let m := M.card
  let eM : Fin m ≃ M := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- Form matrices over `Polynomial F`:
  -- `DA (i, i) = X^{w(eA i)}`, `F'AS (i, u) = (shiftPolyVec w f (col u)).coeff (eA i)`,
  -- `TA (i, c) = T_{eA i, eM c}`, `DF (c, u) = X^{w(eM c)} * C (vecCoeff f (eM c) (col u))`.
  let DA : Matrix (Fin r) (Fin r) (Polynomial F) :=
    Matrix.diagonal fun i => Polynomial.X ^ monomialWeight w (eA i).1
  let F'AS : Matrix (Fin r) (Fin r) (Polynomial F) :=
    fun i u => (shiftPolyVec w f (col u)).coeff (eA i).1
  let TA : Matrix (Fin r) (Fin m) (Polynomial F) :=
    fun i c => (transferEntry (eA i).1 (eM c).1 : Polynomial F)
  let DF : Matrix (Fin m) (Fin r) (Polynomial F) :=
    fun c u => Polynomial.X ^ monomialWeight w (eM c).1 *
      Polynomial.C (vecCoeff f (eM c).1 (col u))
  -- Exact polynomial matrix equation `DA * F'AS = TA * DF`.
  have hmat_eq : DA * F'AS = TA * DF := by
    apply Matrix.ext
    intro i u
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hshift := shiftPolyVec_transfer_eq w hdeg (eA i).1 (col u)
    have hsum_reidx :
        (∑ c : Fin m, TA i c * DF c u) =
        ∑ b ∈ M, (transferEntry (eA i).1 b : Polynomial F) * Polynomial.X ^ monomialWeight w b *
          Polynomial.C ((f (col u)).coeff b) := by
      rw [← Finset.sum_attach M]
      have h1 : (∑ c : Fin m, TA i c * DF c u) =
          ∑ c : Fin m, (transferEntry (eA i).1 (eM c).1 : Polynomial F) *
            Polynomial.X ^ monomialWeight w (eM c).1 *
            Polynomial.C ((f (col u)).coeff (eM c).1) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [TA, DF, vecCoeff]
        ring
      rw [h1]
      exact Equiv.sum_comp eM (fun b : M =>
        (transferEntry (eA i).1 b.1 : Polynomial F) * Polynomial.X ^ monomialWeight w b.1 *
          Polynomial.C ((f (col u)).coeff b.1))
    rw [hsum_reidx]
    exact hshift
  -- Apply Cauchy–Binet to `det (DA * F'AS) = det (TA * DF)`.
  have hcb : (DA * F'AS).det =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        if hS : S.card = r then
          let emb : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
          (TA.submatrix id emb).det * (DF.submatrix emb id).det
        else 0 := by
    rw [hmat_eq]
    exact cauchy_binet TA DF
  -- Identify the unique `S_B ∈ univ.powersetCard r` corresponding to `B ⊆ M`.
  let SB : Finset (Fin m) := (B.attach.image fun b => eM.symm ⟨b.1, hBsub b.2⟩)
  have hSB_card : SB.card = r := by
    rw [Finset.card_image_of_injective]
    · simp [r]
    · intro x₁ x₂ h
      have hsub_eq := eM.symm.injective h
      exact Subtype.ext (Subtype.mk.inj hsub_eq)
  have hSB_mem : SB ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSB_card⟩
  -- For any `S` with `S.card = r`, compute `(TA.submatrix id emb).det * (DF.submatrix emb id).det`.
  have hterm_form : ∀ (S : Finset (Fin m)) (hS : S.card = r),
      let emb : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
      let Cset : Finset (Fin n →₀ Nat) := S.image fun c => (eM c).1
      let TA_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (emb j)).1 : F)
      let FC_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff f (eM (emb i)).1 (col u)
      (TA.submatrix id emb).det * (DF.submatrix emb id).det =
        Polynomial.C (TA_F.det * FC_F.det) * Polynomial.X ^ (setWeight w Cset) := by
    intro S hS emb Cset TA_F FC_F
    have hTA_eq : TA.submatrix id emb = TA_F.map Polynomial.C := by
      apply Matrix.ext; intro i j
      change (transferEntry (eA i).1 (eM (emb j)).1 : Polynomial F) =
        Polynomial.C (transferEntry (eA i).1 (eM (emb j)).1 : F)
      simp
    have hTA_det : (TA.submatrix id emb).det = Polynomial.C TA_F.det := by
      rw [hTA_eq]
      change (Polynomial.C.mapMatrix TA_F).det = Polynomial.C TA_F.det
      exact (RingHom.map_det Polynomial.C TA_F).symm
    have hDF_eq : DF.submatrix emb id =
        Matrix.diagonal (fun i : Fin r => Polynomial.X ^ monomialWeight w (eM (emb i)).1) *
          (FC_F.map Polynomial.C) := by
      apply Matrix.ext; intro i u
      rw [Matrix.diagonal_mul]
      rfl
    have hFC_det : (FC_F.map Polynomial.C).det = Polynomial.C FC_F.det := by
      change (Polynomial.C.mapMatrix FC_F).det = Polynomial.C FC_F.det
      exact (RingHom.map_det Polynomial.C FC_F).symm
    have hweight_eq : (∑ i : Fin r, monomialWeight w (eM (emb i)).1) = setWeight w Cset := by
      unfold setWeight Cset
      have hemb_inj : Function.Injective (fun c : Fin m => (eM c).1) :=
        fun c₁ c₂ h => eM.injective (Subtype.ext h)
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), ← Finset.sum_attach S]
      let eS : Fin r ≃ S := (S.orderIsoOfFin hS).toEquiv
      exact Equiv.sum_comp eS (fun c : S => monomialWeight w (eM c.1).1)
    rw [hTA_det, hDF_eq, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      hweight_eq, hFC_det, map_mul]
    ring
  -- Check coefficient of `X ^ (setWeight w B)` in `(DA * F'AS).det` is nonzero!
  have hcoeff_B_ne : ((DA * F'AS).det).coeff (setWeight w B) ≠ 0 := by
    rw [hcb, Polynomial.finsetSum_coeff, Finset.sum_eq_single SB]
    · simp only [hSB_card, ↓reduceDIte]
      rw [hterm_form SB hSB_card]
      let embB : Fin r → Fin m := fun i => SB.orderEmbOfFin hSB_card i
      let CsetB : Finset (Fin n →₀ Nat) := SB.image fun c => (eM c).1
      let TA_FB : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (embB j)).1 : F)
      let FC_FB : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff f (eM (embB i)).1 (col u)
      change (Polynomial.C (TA_FB.det * FC_FB.det) * Polynomial.X ^ setWeight w CsetB).coeff
        (setWeight w B) ≠ 0
      have hCsetB : CsetB = B := by
        ext x
        simp only [CsetB, SB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          simpa using hb
        · intro hx
          exact ⟨eM.symm ⟨x, hBsub hx⟩, ⟨x, hx, rfl⟩, by simp⟩
      rw [hCsetB, Polynomial.coeff_C_mul_X_pow]
      simp only [↓reduceIte]
      -- Build equivalence `eB_ord : Fin r ≃ B` matching `embB`.
      have hembB_mem : ∀ i : Fin r, (eM (embB i)).1 ∈ B := by
        intro i
        rw [← hCsetB]
        exact Finset.mem_image.mpr ⟨embB i, SB.orderEmbOfFin_mem hSB_card i, rfl⟩
      let eB_ord : Fin r ≃ B :=
        Equiv.ofBijective (fun i => ⟨(eM (embB i)).1, hembB_mem i⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j h => (SB.orderEmbOfFin hSB_card).injective
                (eM.injective (Subtype.ext (Subtype.mk.inj h))),
              by simp [r]⟩)
      have hTA_ne : TA_FB.det ≠ 0 :=
        lemma17_transferMat_det_ne_zero hchar B hBdeg eA eB_ord
      -- Compare `FC_FB` with `FB_full.submatrix id col` via row permutation `σ = eB_ord.trans eB.symm`.
      let σ : Equiv.Perm (Fin r) := eB_ord.trans eB.symm
      have hFC_perm : FC_FB = (FB_full.submatrix id col).submatrix σ id := by
        apply Matrix.ext; intro i u
        change vecCoeff f (eM (embB i)).1 (col u) = vecCoeff f (eB (eB.symm (eB_ord i))).1 (col u)
        rw [Equiv.apply_symm_apply]
        rfl
      have hFC_ne : FC_FB.det ≠ 0 := by
        rw [hFC_perm, Matrix.det_permute]
        have hsign : ((Equiv.Perm.sign σ : ℤ) : F) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        exact mul_ne_zero hsign hFB_det
      exact mul_ne_zero hTA_ne hFC_ne
    · intro S hSmem hSne
      have hS : S.card = r := (Finset.mem_powersetCard.mp hSmem).2
      simp only [hS, ↓reduceDIte]
      rw [hterm_form S hS]
      let embS : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
      let Cset : Finset (Fin n →₀ Nat) := S.image fun c => (eM c).1
      let TA_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (embS j)).1 : F)
      let FC_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff f (eM (embS i)).1 (col u)
      change (Polynomial.C (TA_F.det * FC_F.det) * Polynomial.X ^ setWeight w Cset).coeff
        (setWeight w B) = 0
      by_cases hFC0 : FC_F.det = 0
      · rw [hFC0, mul_zero, map_zero, zero_mul, Polynomial.coeff_zero]
      · -- Since `FC_F.det ≠ 0`, `Cset` has linearly independent coefficients and card `r`, so `Cset` is a basis!
        have hCcard : Cset.card = r := by
          rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => eM.injective (Subtype.ext h)), hS]
        have hCneB : Cset ≠ B := by
          intro hEq
          apply hSne
          ext c
          have hmem : c ∈ S ↔ (eM c).1 ∈ Cset := by
            constructor
            · intro hc; exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
            · intro hc
              rcases Finset.mem_image.mp hc with ⟨c', hc', heq⟩
              have : c' = c := eM.injective (Subtype.ext heq)
              exact this ▸ hc'
          have hmemB : c ∈ SB ↔ (eM c).1 ∈ B := by
            simp only [SB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨b, hb, hcb⟩
              have : (eM c).1 = b := by rw [← hcb]; simp
              exact this ▸ hb
            · intro hcB
              exact ⟨(eM c).1, hcB, by simp⟩
          rw [hmem, hmemB, hEq]
        have hembS_mem : ∀ i : Fin r, (eM (embS i)).1 ∈ Cset := fun i =>
          Finset.mem_image.mpr ⟨embS i, S.orderEmbOfFin_mem hS i, rfl⟩
        let eC : Fin r ≃ Cset :=
          Equiv.ofBijective (fun i => ⟨(eM (embS i)).1, hembS_mem i⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun i j h => (S.orderEmbOfFin hS).injective
                  (eM.injective (Subtype.ext (Subtype.mk.inj h))),
                by simp [hCcard]⟩)
        have hC_li : LinearIndependent F (fun x : Cset => vecCoeff f x.1) := by
          have hrows_li : LinearIndependent F (fun i : Fin r => FC_F i) :=
            Matrix.linearIndependent_rows_iff_isUnit.mpr
              ((Matrix.isUnit_iff_isUnit_det FC_F).mpr (isUnit_iff_ne_zero.mpr hFC0))
          rw [Fintype.linearIndependent_iff]
          intro v hv
          have hvFC : ∑ i : Fin r, v (eC i) • FC_F i = 0 := by
            ext u
            have h0 := congrFun hv (col u)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
            rw [← h0]
            exact Equiv.sum_comp eC (fun x : Cset => v x * vecCoeff f x.1 (col u))
          have hall := (Fintype.linearIndependent_iff.mp hrows_li) (fun i => v (eC i)) hvFC
          intro x
          have h0 := hall (eC.symm x)
          simpa using h0
        have hC_span : Submodule.span F (vecCoeff f '' (Cset : Set (Fin n →₀ Nat))) = coeffSpan f := by
          let U : Submodule F (Fin k → F) := Submodule.span F (vecCoeff f '' (Cset : Set (Fin n →₀ Nat)))
          have hUle : U ≤ coeffSpan f := by
            rw [Submodule.span_le]
            rintro _ ⟨x, _, rfl⟩
            exact Submodule.subset_span ⟨x, rfl⟩
          have hUrank : Module.finrank F U = r := by
            let v : Cset → U := fun x => ⟨vecCoeff f x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
            have hvli : LinearIndependent F v := LinearIndependent.of_comp U.subtype hC_li
            have hvsp : ⊤ ≤ Submodule.span F (Set.range v) := by
              intro y _
              have hy : (y : Fin k → F) ∈ Submodule.span F (vecCoeff f '' (Cset : Set (Fin n →₀ Nat))) := y.2
              have hrng : Set.range (U.subtype ∘ v) = vecCoeff f '' (Cset : Set (Fin n →₀ Nat)) := by
                ext z; simp [v]
              rw [← hrng, Set.range_comp, ← Submodule.map_span] at hy
              rcases hy with ⟨z, hz, hzy⟩
              exact (Subtype.ext hzy) ▸ hz
            let bas := Module.Basis.mk hvli hvsp
            simpa [hCcard] using Module.finrank_eq_card_basis bas
          have hfull : Module.finrank F (coeffSpan f) = r :=
            (isCoeffBasis_card_eq_finrank hiso.1).symm
          exact Submodule.eq_of_le_of_finrank_eq hUle (hUrank.trans hfull.symm)
        have hCbasis : IsCoeffBasis f Cset := ⟨hC_li, hC_span⟩
        have hlt_w : setWeight w B < setWeight w Cset :=
          lemma13_unique_least_basis hiso hCbasis hCneB
        rw [Polynomial.coeff_C_mul_X_pow]
        simp only [ne_of_lt hlt_w, ↓reduceIte]
    · intro h; exact absurd hSB_mem h
  -- Hence `F'AS.det ≠ 0` in `Polynomial F`, so `F'AS.det ≠ 0` in `RatFunc F`.
  have hF'AS_det_ne : F'AS.det ≠ 0 := by
    intro hz
    have h0 : (DA * F'AS).det = 0 := by rw [Matrix.det_mul, hz, mul_zero]
    exact hcoeff_B_ne (by rw [h0]; simp)
  let F'AS_K : Matrix (Fin r) (Fin r) (RatFunc F) :=
    F'AS.map (algebraMap (Polynomial F) (RatFunc F))
  have hF'AS_K_det : F'AS_K.det ≠ 0 := by
    have hmap : F'AS_K.det = algebraMap (Polynomial F) (RatFunc F) F'AS.det := by
      change ((algebraMap (Polynomial F) (RatFunc F)).mapMatrix F'AS).det = _
      exact (RingHom.map_det (algebraMap (Polynomial F) (RatFunc F)) F'AS).symm
    rw [hmap]
    intro hz
    exact hF'AS_det_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (hz.trans (map_zero _).symm))
  -- Deduce `LinearIndependent (RatFunc F)` on `A` and exact spanning of `coeffSpan (shiftRatFuncVec w f)`.
  have hA_li : LinearIndependent (RatFunc F) (fun a : A => vecCoeff (shiftRatFuncVec w f) a.1) := by
    have hrows_li : LinearIndependent (RatFunc F) (fun i : Fin r => F'AS_K i) :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det F'AS_K).mpr (isUnit_iff_ne_zero.mpr hF'AS_K_det))
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvK : ∑ i : Fin r, v (eA i) • F'AS_K i = 0 := by
      ext u
      have h0 := congrFun hv (col u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      have hagree : ∀ i : Fin r, F'AS_K i u = vecCoeff (shiftRatFuncVec w f) (eA i).1 (col u) := by
        intro i
        change (algebraMap (Polynomial F) (RatFunc F)) ((shiftPolyVec w f (col u)).coeff (eA i).1) = _
        simp [vecCoeff, shiftRatFuncVec, MvPolynomial.coeff_map]
      simp_rw [hagree]
      exact Equiv.sum_comp eA (fun a : A => v a * vecCoeff (shiftRatFuncVec w f) a.1 (col u))
    have hall := (Fintype.linearIndependent_iff.mp hrows_li) (fun i => v (eA i)) hvK
    intro a
    have h0 := hall (eA.symm a)
    simpa using h0
  have hA_span :
      Submodule.span (RatFunc F) (vecCoeff (shiftRatFuncVec w f) '' (A : Set (Fin n →₀ Nat))) =
        coeffSpan (shiftRatFuncVec w f) := by
    let U := Submodule.span (RatFunc F) (vecCoeff (shiftRatFuncVec w f) '' (A : Set (Fin n →₀ Nat)))
    have hUle : U ≤ coeffSpan (shiftRatFuncVec w f) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, _, rfl⟩
      exact Submodule.subset_span ⟨a, rfl⟩
    have hUrank : Module.finrank (RatFunc F) U = r := by
      let v : A → U := fun a => ⟨vecCoeff (shiftRatFuncVec w f) a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩
      have hvli : LinearIndependent (RatFunc F) v := LinearIndependent.of_comp U.subtype hA_li
      have hvsp : ⊤ ≤ Submodule.span (RatFunc F) (Set.range v) := by
        intro y _
        have hy : (y : Fin k → RatFunc F) ∈
            Submodule.span (RatFunc F) (vecCoeff (shiftRatFuncVec w f) '' (A : Set (Fin n →₀ Nat))) := y.2
        have hrng : Set.range (U.subtype ∘ v) = vecCoeff (shiftRatFuncVec w f) '' (A : Set (Fin n →₀ Nat)) := by
          ext z; simp [v]
        rw [← hrng, Set.range_comp, ← Submodule.map_span] at hy
        rcases hy with ⟨z, hz, hzy⟩
        exact (Subtype.ext hzy) ▸ hz
      let bas := Module.Basis.mk hvli hvsp
      simpa [hAcard] using Module.finrank_eq_card_basis bas
    have hspan_le := coeffSpan_shiftRatFuncVec_le_lifted_span w hdeg hiso.1
    have hWrank : Module.finrank (RatFunc F) (coeffSpan (shiftRatFuncVec w f)) ≤ r := by
      calc Module.finrank (RatFunc F) (coeffSpan (shiftRatFuncVec w f))
          ≤ Module.finrank (RatFunc F) (Submodule.span (RatFunc F)
              (Set.range fun b : B => fun j : Fin k =>
                (algebraMap (Polynomial F) (RatFunc F)) (Polynomial.C (vecCoeff f b.1 j)))) :=
            Submodule.finrank_mono hspan_le
        _ ≤ (Set.range fun b : B => fun j : Fin k =>
              (algebraMap (Polynomial F) (RatFunc F)) (Polynomial.C (vecCoeff f b.1 j))).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card B := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = r := by simp [r]
    have hge : r ≤ Module.finrank (RatFunc F) (coeffSpan (shiftRatFuncVec w f)) :=
      hUrank ▸ Submodule.finrank_mono hUle
    exact Submodule.eq_of_le_of_finrank_eq hUle (hUrank.trans (le_antisymm hWrank hge).symm)
  exact ⟨hAclosed, hAdeg, ⟨hA_li, hA_span⟩, ⟨A, hAclosed, ⟨hA_li, hA_span⟩⟩⟩

end CauchyBinetAndTheorem2

/-! ## Section 6: Diagonal Power Circuits `D(x) = (1 + ∑ a_i x_i)^d`, `Lemma 18`, & `GF4` Sharpness -/

section DiagonalPowerConeClosed

/-- Diagonal power vector polynomial `D(x) = (1 + ∑_i a_i x_i)^d ∈ F[x]^k`. -/
noncomputable def diagPowerVecPoly {F : Type*} [CommSemiring F] {n k : Nat}
    (a : Fin n → (Fin k → F)) (d : Nat) : Fin k → MvPolynomial (Fin n) F :=
  fun j => (1 + ∑ i : Fin n, MvPolynomial.C (a i j) * MvPolynomial.X i) ^ d

/-- Multinomial coefficient `d! / ((d - monoDeg e)! * ∏_i (e i)!)`, defined recursively via
binomial coefficients so `multinomialCoeff_mul_factorials` holds directly. -/
def multinomialCoeffAux : (n : Nat) → (d : Nat) → (Fin n → Nat) → Nat
  | 0, _, _ => 1
  | n + 1, d, e =>
      Nat.choose d (e (Fin.last n)) *
        multinomialCoeffAux n (d - e (Fin.last n)) (fun i => e i.castSucc)

/-- Multinomial coefficient for an exponent vector `e : Fin n →₀ Nat` at degree `d`. -/
def multinomialCoeff {n : Nat} (d : Nat) (e : Fin n →₀ Nat) : Nat :=
  multinomialCoeffAux n d (fun i => e i)

/-- Under `ringChar F = 0 ∨ d < ringChar F` and `monoDeg e ≤ d`, `(multinomialCoeff d e : F) ≠ 0`. -/
theorem multinomialCoeff_ne_zero {F : Type*} [Field F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    {e : Fin n →₀ Nat} (he : monoDeg e ≤ d) :
    (multinomialCoeff d e : F) ≠ 0 := by
  have haux : ∀ (m : Nat) (d' : Nat) (g : Fin m → Nat),
      d' ≤ d → (∑ i : Fin m, g i) ≤ d' → (multinomialCoeffAux m d' g : F) ≠ 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp [multinomialCoeffAux]
    | succ m ih =>
        intro d' g hd' hsum
        rw [multinomialCoeffAux, Nat.cast_mul]
        have hlast_le : g (Fin.last m) ≤ d' := by
          rw [Fin.sum_univ_castSucc] at hsum; omega
        have hrem_sum : (∑ i : Fin m, g i.castSucc) ≤ d' - g (Fin.last m) := by
          rw [Fin.sum_univ_castSucc] at hsum; omega
        refine mul_ne_zero ?_ (ih (d' - g (Fin.last m)) (fun i => g i.castSucc) (by omega) hrem_sum)
        -- `r! * choose d' r = descFactorial d' r ≠ 0`, so `choose d' r ≠ 0` in `F`.
        intro hch0
        have hprod : ((Nat.factorial (g (Fin.last m)) * Nat.choose d' (g (Fin.last m)) : Nat) : F) = 0 := by
          rw [Nat.cast_mul, hch0, mul_zero]
        rw [← Nat.descFactorial_eq_factorial_mul_choose] at hprod
        have hne : (Nat.descFactorial d' (g (Fin.last m)) : F) ≠ 0 := by
          have hdesc_ne : ∀ r : Nat, r ≤ d' → (Nat.descFactorial d' r : F) ≠ 0 := by
            intro r
            induction r with
            | zero => intro _; simp
            | succ r ihr =>
                intro hr
                rw [Nat.descFactorial_succ, Nat.cast_mul]
                refine mul_ne_zero ?_ (ihr (by omega))
                intro hz
                have hdvd := (ringChar.spec F (d' - r)).mp hz
                rcases hchar with hc0 | hclt
                · rw [hc0, zero_dvd_iff] at hdvd; omega
                · have hle := Nat.le_of_dvd (by omega) hdvd; omega
          exact hdesc_ne (g (Fin.last m)) hlast_le
        exact hne hprod
  exact haux n d (fun i => e i) le_rfl he

/-- Exact coefficient formula for `(1 + ∑_i c_i X_i)^d`:
for `monoDeg e ≤ d`, `coeff e = multinomialCoeff d e * ∏ i, c_i^(e i)`. -/
theorem coeff_one_add_linear_pow {F : Type*} [CommRing F] :
    ∀ {n d : Nat} (c : Fin n → F) (e : Fin n →₀ Nat),
      ((1 + ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i) ^ d).coeff e =
        if monoDeg e ≤ d then
          (multinomialCoeff d e : F) * ∏ i : Fin n, (c i) ^ (e i)
        else 0
  | 0, d, _, e => by
      have he0 : e = 0 := by ext i; exact i.elim0
      subst he0
      simp [multinomialCoeff, multinomialCoeffAux]
  | n + 1, d, c, e => by
      classical
      -- Split off the last variable `Fin.last n` via `add_pow`.
      let pPrev : MvPolynomial (Fin (n + 1)) F :=
        1 + ∑ i : Fin n, MvPolynomial.C (c i.castSucc) * MvPolynomial.X i.castSucc
      have hsplit :
          (1 + ∑ i : Fin (n + 1), MvPolynomial.C (c i) * MvPolynomial.X i) =
            pPrev + MvPolynomial.C (c (Fin.last n)) * MvPolynomial.X (Fin.last n) := by
        rw [Fin.sum_univ_castSucc, add_assoc]
      rw [hsplit, add_pow, MvPolynomial.coeff_sum]
      -- Identify `pPrev` as the lifted `n`-variate polynomial via `MvPolynomial.rename Fin.castSucc`.
      let pBase : MvPolynomial (Fin n) F :=
        1 + ∑ i : Fin n, MvPolynomial.C (c i.castSucc) * MvPolynomial.X i
      have hpPrev : pPrev = MvPolynomial.rename Fin.castSucc pBase := by
        simp [pPrev, pBase, map_add, map_sum, map_mul, MvPolynomial.rename_X]
      -- In `add_pow`, only term `m = d - lastCoord e` can contribute to `coeff e`!
      have hterm : ∀ m ∈ Finset.range (d + 1),
          (pPrev ^ m * (MvPolynomial.C (c (Fin.last n)) * MvPolynomial.X (Fin.last n)) ^ (d - m) *
            (Nat.choose d m : MvPolynomial (Fin (n + 1)) F)).coeff e =
          if d - m = lastCoord e then
            (Nat.choose d (lastCoord e) : F) * (c (Fin.last n)) ^ (lastCoord e) *
              (pBase ^ m).coeff (dropLast e)
          else 0 := by
        intro m hm
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
          ← map_natCast MvPolynomial.C]
        have hrearr :
            pPrev ^ m * (MvPolynomial.C (c (Fin.last n) ^ (d - m)) *
              MvPolynomial.monomial (Finsupp.single (Fin.last n) (d - m)) (1 : F)) *
              MvPolynomial.C (Nat.choose d m : F) =
            MvPolynomial.C ((Nat.choose d m : F) * c (Fin.last n) ^ (d - m)) *
              (MvPolynomial.monomial (Finsupp.single (Fin.last n) (d - m)) (1 : F) *
                MvPolynomial.rename Fin.castSucc (pBase ^ m)) := by
          rw [hpPrev, map_pow (MvPolynomial.rename Fin.castSucc), map_mul]
          ring
        rw [hrearr, MvPolynomial.coeff_C_mul]
        have hmono_coeff :
            (MvPolynomial.monomial (Finsupp.single (Fin.last n) (d - m)) (1 : F) *
              MvPolynomial.rename Fin.castSucc (pBase ^ m)).coeff e =
            if d - m = lastCoord e then (pBase ^ m).coeff (dropLast e) else 0 := by
          rw [MvPolynomial.coeff_monomial_mul']
          split_ifs with hle hEq hEq2
          · have hsub_eq : e - Finsupp.single (Fin.last n) (d - m) =
                Finsupp.mapDomain Fin.castSucc (dropLast e) := by
              ext j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
                have hzero_map : Finsupp.mapDomain Fin.castSucc (dropLast e) (Fin.last n) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  rintro ⟨i, hi⟩
                  exact Fin.castSucc_ne_last i hi
                rw [hzero_map]
                change lastCoord e - (d - m) = 0
                omega
              · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i),
                  Nat.sub_zero]
                exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) (dropLast e) i).symm
            rw [one_mul, hsub_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective n)]
          · -- `Finsupp.single (Fin.last n) (d - m) ≤ e` yet `d - m ≠ lastCoord e`, so last coord > 0,
            -- hence NOT in image of `Finsupp.mapDomain Fin.castSucc`!
            rw [one_mul]
            have hlast_pos : 0 < (e - Finsupp.single (Fin.last n) (d - m)) (Fin.last n) := by
              have hle_last : d - m ≤ lastCoord e := by simpa [lastCoord] using hle (Fin.last n)
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
              change 0 < lastCoord e - (d - m)
              omega
            rw [MvPolynomial.coeff_rename_eq_zero]
            intro μ hμ
            have hval := DFunLike.congr_fun hμ (Fin.last n)
            have hzero_map : Finsupp.mapDomain Fin.castSucc μ (Fin.last n) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]
              rintro ⟨i, hi⟩
              exact Fin.castSucc_ne_last i hi
            rw [hzero_map] at hval
            omega
          · exfalso
            apply hle
            intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · rw [Finsupp.single_eq_same]
              change d - m ≤ lastCoord e
              omega
            · simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
          · rfl
        rw [hmono_coeff]
        split_ifs with hEq
        · have hch : Nat.choose d m = Nat.choose d (lastCoord e) := by
            rw [← hEq, Nat.choose_symm hmd]
          rw [hch, hEq]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hlast : lastCoord e ≤ d
      · let m0 := d - lastCoord e
        have hm0_mem : m0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single m0]
        · have hm0_eq : d - m0 = lastCoord e := by omega
          simp only [hm0_eq, ↓reduceIte]
          rw [coeff_one_add_linear_pow (fun i => c i.castSucc) (dropLast e)]
          have hdeg_split : monoDeg e = monoDeg (dropLast e) + lastCoord e := by
            rw [← monoDeg_snocMono, snocMono_dropLast_lastCoord]
          split_ifs with h1 h2
          · rw [Fin.prod_univ_castSucc]
            change (Nat.choose d (e (Fin.last n)) : F) * c (Fin.last n) ^ e (Fin.last n) *
                ((multinomialCoeffAux n (d - e (Fin.last n)) (fun i => e i.castSucc) : F) *
                  ∏ i : Fin n, c i.castSucc ^ e i.castSucc) =
              ((Nat.choose d (e (Fin.last n)) *
                  multinomialCoeffAux n (d - e (Fin.last n)) (fun i => e i.castSucc) : Nat) : F) *
                ((∏ i : Fin n, c i.castSucc ^ e i.castSucc) * c (Fin.last n) ^ e (Fin.last n))
            rw [Nat.cast_mul]
            ring
          · omega
          · omega
          · rw [mul_zero]
        · intro m hm hne
          have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hne_sub : d - m ≠ lastCoord e := by omega
          simp [hne_sub]
        · intro h; exact absurd hm0_mem h
      · have hnotdeg : ¬ monoDeg e ≤ d := by
          have h := coord_le_monoDeg e (Fin.last n)
          change lastCoord e ≤ monoDeg e at h
          omega
        simp only [hnotdeg, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne_sub : d - m ≠ lastCoord e := by omega
        simp [hne_sub]

/-- **Lemma 18 (Forbes–Ghosh–Saxena 2018, with `[FGS18-E3b]` Explicit Characteristic Guard):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, for every tuple of vectors
`a : Fin n → (Fin k → F)`, the diagonal power polynomial `D(x) = (1 + ∑_i a_i x_i)^d ∈ F[x]^k`
has a **cone-closed basis** (namely its greedy `DegLex` least basis). -/
theorem lemma18_diagPower_has_coneClosed_basis {F : Type*} [Field F] {n k d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (a : Fin n → (Fin k → F)) :
    HasConeClosedBasis (diagPowerVecPoly a d) := by
  classical
  let D := diagPowerVecPoly a d
  let M := monomialsOfDegLe n d
  let powVec (e : Fin n →₀ Nat) : Fin k → F := fun j => ∏ i : Fin n, (a i j) ^ (e i)
  have hD_coeff : ∀ e ∈ M, vecCoeff D e = (multinomialCoeff d e : F) • powVec e := by
    intro e he
    ext j
    simp only [D, diagPowerVecPoly, vecCoeff, Pi.smul_apply, smul_eq_mul, powVec]
    rw [coeff_one_add_linear_pow (fun i => a i j) e]
    simp only [mem_monomialsOfDegLe_iff.mp he, ↓reduceIte]
  have hD_zero : ∀ e : Fin n →₀ Nat, e ∉ M → vecCoeff D e = 0 := by
    intro e he
    ext j
    simp only [D, diagPowerVecPoly, vecCoeff, Pi.zero_apply]
    rw [coeff_one_add_linear_pow (fun i => a i j) e]
    have hnot : ¬ monoDeg e ≤ d := fun h => he (mem_monomialsOfDegLe_iff.mpr h)
    simp [hnot]
  -- Greedy `DegLex` least basis `B`.
  let predSpan (e : Fin n →₀ Nat) : Submodule F (Fin k → F) :=
    Submodule.span F (vecCoeff D '' { b : Fin n →₀ Nat | b ∈ M ∧ degLexLT b e })
  let B : Finset (Fin n →₀ Nat) := M.filter fun e => vecCoeff D e ∉ predSpan e
  -- Step 1: `B` spans `coeffSpan D` (by strong induction on the rank of `e` in `M` under `DegLex`).
  have hB_span_M : ∀ e ∈ M, vecCoeff D e ∈ Submodule.span F (vecCoeff D '' (B : Set (Fin n →₀ Nat))) := by
    have hstr : ∀ r : Nat, ∀ e ∈ M,
        (M.filter fun b => degLexLT b e).card = r →
        vecCoeff D e ∈ Submodule.span F (vecCoeff D '' (B : Set (Fin n →₀ Nat))) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
          intro e heM hcard
          by_cases heB : e ∈ B
          · exact Submodule.subset_span ⟨e, heB, rfl⟩
          · have hin : vecCoeff D e ∈ predSpan e := by
              by_contra hnot
              exact heB (Finset.mem_filter.mpr ⟨heM, hnot⟩)
            refine (Submodule.span_le.mpr ?_) hin
            rintro _ ⟨b, ⟨hbM, hbe⟩, rfl⟩
            have hsub : (M.filter fun c => degLexLT c b) ⊂ (M.filter fun c => degLexLT c e) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun c hc => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hc with ⟨hcM, hcb⟩
                exact Finset.mem_filter.mpr ⟨hcM, degLexLT_trans hcb hbe⟩
              · have hb_in : b ∈ M.filter (fun c => degLexLT c e) := Finset.mem_filter.mpr ⟨hbM, hbe⟩
                rw [← heq] at hb_in
                exact degLexLT_irrefl b (Finset.mem_filter.mp hb_in).2
            have hlt : (M.filter fun c => degLexLT c b).card < r := hcard ▸ Finset.card_lt_card hsub
            exact ih _ hlt b hbM rfl
    intro e heM
    exact hstr _ e heM rfl
  have hB_span : Submodule.span F (vecCoeff D '' (B : Set (Fin n →₀ Nat))) = coeffSpan D := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, _, rfl⟩
      exact Submodule.subset_span ⟨b, rfl⟩
    · rw [coeffSpan, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      by_cases heM : e ∈ M
      · exact hB_span_M e heM
      · rw [hD_zero e heM]
        exact Submodule.zero_mem _
  -- Step 2: `B` is linearly independent over `F`.
  have hB_li : LinearIndependent F (fun b : B => vecCoeff D b.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotall
    push Not at hnotall
    let S : Finset (Fin n →₀ Nat) := B.filter fun b => ∃ hb : b ∈ B, c ⟨b, hb⟩ ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨b, hb⟩ := hnotall
      exact ⟨b.1, Finset.mem_filter.mpr ⟨b.2, b.2, hb⟩⟩
    obtain ⟨bMax, hbMaxS, hmax⟩ := exists_degLex_max S hS
    have hbMaxB : bMax ∈ B := (Finset.mem_filter.mp hbMaxS).1
    have hcbMax : c ⟨bMax, hbMaxB⟩ ≠ 0 := by
      rcases (Finset.mem_filter.mp hbMaxS).2 with ⟨_, h⟩
      exact h
    -- Express `vecCoeff D bMax` as a linear combination of strictly `DegLex`-smaller elements of `B`.
    have hcomb : vecCoeff D bMax =
        ∑ b ∈ B.attach.erase ⟨bMax, hbMaxB⟩,
          (-(c b * (c ⟨bMax, hbMaxB⟩)⁻¹)) • vecCoeff D b.1 := by
      have hsplit := Finset.add_sum_erase B.attach (fun b : B => c b • vecCoeff D b.1)
        (Finset.mem_attach B ⟨bMax, hbMaxB⟩)
      have hsum0 : ∑ b : B, c b • vecCoeff D b.1 = 0 := hc
      change ∑ b ∈ B.attach, c b • vecCoeff D b.1 = 0 at hsum0
      rw [hsum0] at hsplit
      have heq1 : c ⟨bMax, hbMaxB⟩ • vecCoeff D bMax =
          - ∑ b ∈ B.attach.erase ⟨bMax, hbMaxB⟩, c b • vecCoeff D b.1 :=
        eq_neg_of_add_eq_zero_left hsplit
      have heq2 := congrArg (fun v => (c ⟨bMax, hbMaxB⟩)⁻¹ • v) heq1
      rw [smul_smul, inv_mul_cancel₀ hcbMax, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at heq2
      rw [heq2]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_smul, neg_smul, mul_comm]
    have hin_pred : vecCoeff D bMax ∈ predSpan bMax := by
      rw [hcomb]
      refine Submodule.sum_mem _ fun b hb => ?_
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hbS : b.1 ∈ S := Finset.mem_filter.mpr ⟨b.2, b.2, hcb⟩
        have hbne : b.1 ≠ bMax := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
        have hlt : degLexLT b.1 bMax := hmax b.1 hbS hbne
        have hbM : b.1 ∈ M := (Finset.mem_filter.mp b.2).1
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.1, ⟨hbM, hlt⟩, rfl⟩)
    exact (Finset.mem_filter.mp hbMaxB).2 hin_pred
  -- Step 3: `B` is cone-closed (by contradiction, multiplying by `L^{f - e}` under `DegLex`).
  have hB_closed : IsConeClosed B := by
    intro g hgB e heg
    have hgM : g ∈ M := (Finset.mem_filter.mp hgB).1
    have heM : e ∈ M := monomialsOfDegLe_isConeClosed n d g hgM e heg
    by_contra he_notB
    have he_in : vecCoeff D e ∈ predSpan e := by
      by_contra hnot
      exact he_notB (Finset.mem_filter.mpr ⟨heM, hnot⟩)
    -- `powVec e ∈ span {powVec b | b ∈ M, b ≺ e}` since every `multinomialCoeff d b` is nonzero.
    let powPred (m : Fin n →₀ Nat) : Submodule F (Fin k → F) :=
      Submodule.span F (powVec '' { b : Fin n →₀ Nat | b ∈ M ∧ degLexLT b m })
    have hpred_sub : ∀ m : Fin n →₀ Nat, predSpan m ≤ powPred m := by
      intro m
      rw [Submodule.span_le]
      rintro _ ⟨b, ⟨hbM, hbm⟩, rfl⟩
      rw [hD_coeff b hbM]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ⟨hbM, hbm⟩, rfl⟩)
    have hpow_sub : ∀ m : Fin n →₀ Nat, powPred m ≤ predSpan m := by
      intro m
      rw [Submodule.span_le]
      rintro _ ⟨b, ⟨hbM, hbm⟩, rfl⟩
      have hne_c : (multinomialCoeff d b : F) ≠ 0 :=
        multinomialCoeff_ne_zero hchar (mem_monomialsOfDegLe_iff.mp hbM)
      have hsc : powVec b = (multinomialCoeff d b : F)⁻¹ • vecCoeff D b := by
        rw [hD_coeff b hbM, smul_smul, inv_mul_cancel₀ hne_c, one_smul]
      rw [hsc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ⟨hbM, hbm⟩, rfl⟩)
    have hpow_e : powVec e ∈ powPred e := by
      have hne_e : (multinomialCoeff d e : F) ≠ 0 :=
        multinomialCoeff_ne_zero hchar (mem_monomialsOfDegLe_iff.mp heM)
      have hsc : powVec e = (multinomialCoeff d e : F)⁻¹ • vecCoeff D e := by
        rw [hD_coeff e heM, smul_smul, inv_mul_cancel₀ hne_e, one_smul]
      rw [hsc]
      exact Submodule.smul_mem _ _ (hpred_sub e he_in)
    -- Coordinatewise multiplication by `powVec (g - e)` maps `powPred e` into `powPred g`!
    let diff : Fin n →₀ Nat := g - e
    have he_add_diff : e + diff = g := by
      ext i
      simp only [diff, Finsupp.add_apply, Finsupp.tsub_apply]
      exact Nat.add_sub_of_le (heg i)
    let mulDiff : (Fin k → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun v j => v j * powVec diff j
        map_add' := fun u v => by ext j; simp [add_mul]
        map_smul' := fun r v => by ext j; simp [mul_assoc] }
    have hpow_mul : ∀ b : Fin n →₀ Nat, mulDiff (powVec b) = powVec (b + diff) := by
      intro b
      ext j
      simp only [mulDiff, LinearMap.coe_mk, AddHom.coe_mk, powVec, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finsupp.add_apply, pow_add]
    have hpow_g : powVec g ∈ powPred g := by
      have hmg : mulDiff (powVec e) = powVec g := by rw [hpow_mul, he_add_diff]
      rw [← hmg]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hpow_e
      · rintro _ ⟨b, ⟨hbM, hbe⟩, rfl⟩
        rw [hpow_mul]
        have hdeg_b : monoDeg b ≤ monoDeg e := monoDeg_le_of_degLexLT hbe
        have hdeg_bd : monoDeg (b + diff) ≤ d := by
          have hdg : monoDeg g ≤ d := mem_monomialsOfDegLe_iff.mp hgM
          have hde : monoDeg e + monoDeg diff = monoDeg g := by
            rw [← monoDeg_add, he_add_diff]
          rw [monoDeg_add]
          omega
        have hbd_M : b + diff ∈ M := mem_monomialsOfDegLe_iff.mpr hdeg_bd
        have hbd_lt : degLexLT (b + diff) g := by
          rw [← he_add_diff]
          exact degLexLT_add_right diff hbe
        exact Submodule.subset_span ⟨b + diff, ⟨hbd_M, hbd_lt⟩, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
    have hDg_in : vecCoeff D g ∈ predSpan g := by
      rw [hD_coeff g hgM]
      exact Submodule.smul_mem _ _ (hpow_sub g hpow_g)
    exact (Finset.mem_filter.mp hgB).2 hDg_in
  exact ⟨B, hB_closed, ⟨hB_li, hB_span⟩⟩

/-! ### Computable 4-Element Characteristic-2 Field `GF4` & `[FGS18-E3b]` Sharpness Witness -/

/-- Explicit computable 4-element field `GF4 ≅ 𝔽_2[α] / (α^2 + α + 1)` of characteristic `2`. -/
@[ext]
structure GF4 where
  -- Constant coefficient `c₀ ∈ 𝔽_2`.
  c0 : ZMod 2
  -- Linear coefficient `c₁ ∈ 𝔽_2`.
  c1 : ZMod 2
deriving DecidableEq

/-- Equivalence between `GF4` and `ZMod 2 × ZMod 2`. -/
def GF4.equivProd : GF4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.c0, x.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `GF4` with exact cardinality `4`. -/
instance : Fintype GF4 := Fintype.ofEquiv _ GF4.equivProd.symm

/-- `Fintype.card GF4 = 4`. -/
theorem card_gf4 : Fintype.card GF4 = 4 := by decide

/-- Zero element of `GF4`. -/
def GF4.zero : GF4 := ⟨0, 0⟩

/-- Multiplicative identity `1` of `GF4`. -/
def GF4.one : GF4 := ⟨1, 0⟩

/-- Primitive generator `α` of `GF4` satisfying `α^2 = α + 1`. -/
def GF4.alpha : GF4 := ⟨0, 1⟩

/-- Addition in `GF4`. -/
def GF4.add (x y : GF4) : GF4 := ⟨x.c0 + y.c0, x.c1 + y.c1⟩

/-- Multiplication in `GF4` modulo `α^2 + α + 1 = 0`. -/
def GF4.mul (x y : GF4) : GF4 :=
  ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩

/-- Exact multiplicative inverse in `GF4` (`x⁻¹ = x^2`, `0⁻¹ = 0`). -/
def GF4.inv (x : GF4) : GF4 := GF4.mul x x

/-- Natural-number cast into `GF4`. -/
def GF4.natCast (n : Nat) : GF4 := ⟨(n : ZMod 2), 0⟩

/-- Integer cast into `GF4`. -/
def GF4.intCast (z : Int) : GF4 := ⟨(z : ZMod 2), 0⟩

instance : Zero GF4 := ⟨GF4.zero⟩
instance : One GF4 := ⟨GF4.one⟩
instance : Add GF4 := ⟨GF4.add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨GF4.add⟩
instance : Mul GF4 := ⟨GF4.mul⟩
instance : Inv GF4 := ⟨GF4.inv⟩

private theorem gf4_add_assoc (a b c : GF4) :
    GF4.add (GF4.add a b) c = GF4.add a (GF4.add b c) := by
  ext <;> dsimp only [GF4.add] <;> ring

private theorem gf4_zero_add (a : GF4) : GF4.add GF4.zero a = a := by
  ext <;> dsimp only [GF4.add, GF4.zero] <;> ring

private theorem gf4_add_zero (a : GF4) : GF4.add a GF4.zero = a := by
  ext <;> dsimp only [GF4.add, GF4.zero] <;> ring

private theorem gf4_neg_add_cancel (a : GF4) : GF4.add a a = GF4.zero := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  ext <;> dsimp only [GF4.add, GF4.zero] <;> exact h2 _

private theorem gf4_add_comm (a b : GF4) : GF4.add a b = GF4.add b a := by
  ext <;> dsimp only [GF4.add] <;> ring

private theorem gf4_left_distrib (a b c : GF4) :
    GF4.mul a (GF4.add b c) = GF4.add (GF4.mul a b) (GF4.mul a c) := by
  ext <;> dsimp only [GF4.add, GF4.mul] <;> ring

private theorem gf4_right_distrib (a b c : GF4) :
    GF4.mul (GF4.add a b) c = GF4.add (GF4.mul a c) (GF4.mul b c) := by
  ext <;> dsimp only [GF4.add, GF4.mul] <;> ring

private theorem gf4_zero_mul (a : GF4) : GF4.mul GF4.zero a = GF4.zero := by
  ext <;> dsimp only [GF4.mul, GF4.zero] <;> ring

private theorem gf4_mul_zero (a : GF4) : GF4.mul a GF4.zero = GF4.zero := by
  ext <;> dsimp only [GF4.mul, GF4.zero] <;> ring

private theorem gf4_mul_assoc (a b c : GF4) :
    GF4.mul (GF4.mul a b) c = GF4.mul a (GF4.mul b c) := by
  ext <;> dsimp only [GF4.mul] <;> ring

private theorem gf4_one_mul (a : GF4) : GF4.mul GF4.one a = a := by
  ext <;> dsimp only [GF4.mul, GF4.one] <;> ring

private theorem gf4_mul_one (a : GF4) : GF4.mul a GF4.one = a := by
  ext <;> dsimp only [GF4.mul, GF4.one] <;> ring

private theorem gf4_mul_comm (a b : GF4) : GF4.mul a b = GF4.mul b a := by
  ext <;> dsimp only [GF4.mul] <;> ring

private theorem gf4_natCast_succ (n : Nat) :
    GF4.natCast (n + 1) = GF4.add (GF4.natCast n) GF4.one := by
  ext <;> dsimp only [GF4.natCast, GF4.add, GF4.one] <;> simp

private theorem gf4_intCast_negSucc (n : Nat) :
    GF4.intCast (Int.negSucc n) = GF4.natCast (n + 1) := by
  have h2 : ∀ z : ZMod 2, -z = z := by decide
  ext
  · dsimp only [GF4.intCast, GF4.natCast]
    rw [Int.cast_negSucc, h2]
  · rfl

private theorem gf4_mul_inv_cancel (a : GF4) (ha : a ≠ GF4.zero) :
    GF4.mul a (GF4.inv a) = GF4.one := by
  revert a ha; decide

/-- Explicit computable `CommRing` instance on `GF4`. -/
instance : CommRing GF4 where
  add := GF4.add
  add_assoc := gf4_add_assoc
  zero := GF4.zero
  zero_add := gf4_zero_add
  add_zero := gf4_add_zero
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := id
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := gf4_neg_add_cancel
  add_comm := gf4_add_comm
  mul := GF4.mul
  left_distrib := gf4_left_distrib
  right_distrib := gf4_right_distrib
  zero_mul := gf4_zero_mul
  mul_zero := gf4_mul_zero
  mul_assoc := gf4_mul_assoc
  one := GF4.one
  one_mul := gf4_one_mul
  mul_one := gf4_mul_one
  mul_comm := gf4_mul_comm
  sub := GF4.add
  sub_eq_add_neg _ _ := rfl
  natCast := GF4.natCast
  natCast_zero := rfl
  natCast_succ := gf4_natCast_succ
  intCast := GF4.intCast
  intCast_ofNat _ := rfl
  intCast_negSucc := gf4_intCast_negSucc

/-- Explicit computable `Field` instance on `GF4` (characteristic `2`, cardinality `4`). -/
instance : Field GF4 :=
  { (inferInstance : CommRing GF4) with
    exists_pair_ne := ⟨GF4.zero, GF4.one, by decide⟩
    inv := GF4.inv
    mul_inv_cancel := gf4_mul_inv_cancel
    inv_zero := rfl
    nnqsmul := _
    qsmul := _ }

/-- `GF4` has characteristic `2`. -/
theorem ringChar_gf4 : ringChar GF4 = 2 := by
  have hchar : CharP GF4 2 := by
    refine ⟨fun n => ?_⟩
    have hnat : (n : GF4) = ⟨(n : ZMod 2), 0⟩ := rfl
    rw [hnat]
    constructor
    · intro h
      exact (ZMod.natCast_eq_zero_iff n 2).mp (congrArg GF4.c0 h)
    · intro hdvd
      ext
      · exact (ZMod.natCast_eq_zero_iff n 2).mpr hdvd
      · rfl
  exact ringChar.eq GF4 2

/-- **`[FGS18-E3b]` `𝔽_4` Sharpness Witness for `Lemma 18`:**
Over `GF4` (`ringChar = 2 = d`), the degree-`2` diagonal power vector polynomial
`D(x_0) = ((1, 1) + (1, α) x_0)^2` satisfies `vecCoeff D (single 0 1) = (0, 0)`,
`vecCoeff D 0 = (1, 1)`, and `vecCoeff D (single 0 2) = (1, α^2)` (linearly independent over
`GF4`), so **no** basis of `coeffSpan D` is cone-closed (`¬ HasConeClosedBasis D`). -/
theorem lemma18_gf4_char2_sharpness :
    ringChar GF4 = 2 ∧
    let a : Fin 1 → (Fin 2 → GF4) := fun _ => ![1, GF4.alpha]
    let D := diagPowerVecPoly a 2
    vecCoeff D (Finsupp.single 0 1) = 0 ∧
    ¬ HasConeClosedBasis D := by
  refine ⟨ringChar_gf4, ?_⟩
  let a : Fin 1 → (Fin 2 → GF4) := fun _ => ![1, GF4.alpha]
  let D := diagPowerVecPoly a 2
  have h1_zero : vecCoeff D (Finsupp.single 0 1) = 0 := by
    funext j
    simp only [D, diagPowerVecPoly, vecCoeff, Pi.zero_apply]
    rw [coeff_one_add_linear_pow (fun i => a i j) (Finsupp.single 0 1)]
    have hdeg : monoDeg (Finsupp.single (0 : Fin 1) 1) ≤ 2 := by simp
    simp only [hdeg, ↓reduceIte, multinomialCoeff, multinomialCoeffAux, Fin.last_zero,
      Finsupp.single_eq_same]
    have h2 : (2 : GF4) = 0 := by decide
    simp [h2]
  have h0_val : vecCoeff D 0 = ![1, 1] := by
    funext j
    simp only [D, diagPowerVecPoly, vecCoeff]
    rw [coeff_one_add_linear_pow (fun i => a i j) 0]
    have hdeg : monoDeg (0 : Fin 1 →₀ Nat) ≤ 2 := by simp
    simp only [hdeg, ↓reduceIte, multinomialCoeff, multinomialCoeffAux, Finsupp.coe_zero,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    fin_cases j <;> decide
  have h2_val : vecCoeff D (Finsupp.single 0 2) = ![1, GF4.mul GF4.alpha GF4.alpha] := by
    funext j
    simp only [D, diagPowerVecPoly, vecCoeff]
    rw [coeff_one_add_linear_pow (fun i => a i j) (Finsupp.single 0 2)]
    have hdeg : monoDeg (Finsupp.single (0 : Fin 1) 2) ≤ 2 := by simp
    simp only [hdeg, ↓reduceIte, multinomialCoeff, multinomialCoeffAux, Fin.last_zero,
      Fin.prod_univ_one, Finsupp.single_eq_same, a]
    fin_cases j <;> decide
  refine ⟨h1_zero, ?_⟩
  rintro ⟨B, hclosed, hB⟩
  -- Every `e ∈ B` has `vecCoeff D e ≠ 0`, so `e ≠ single 0 1` and `monoDeg e ≤ 2`, leaving only `{0, single 0 2}`.
  have hB_sub : B ⊆ {0, Finsupp.single 0 2} := by
    intro e heB
    have hne0 : vecCoeff D e ≠ 0 := hB.1.ne_zero ⟨e, heB⟩
    have hdeg : monoDeg e ≤ 2 := by
      by_contra hgt
      apply hne0
      funext j
      simp only [D, diagPowerVecPoly, vecCoeff, Pi.zero_apply]
      rw [coeff_one_add_linear_pow (fun i => a i j) e]
      simp [hgt]
    have he0_le : e 0 ≤ 2 := (coord_le_monoDeg e 0).trans hdeg
    have he_eq : e = Finsupp.single 0 (e 0) := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi; simp
    have hne1 : e 0 ≠ 1 := fun h1 => hne0 (by rw [he_eq, h1]; exact h1_zero)
    have hcases : e 0 = 0 ∨ e 0 = 2 := by omega
    rcases hcases with h0 | h2
    · rw [Finset.mem_insert, he_eq, h0]; left; simp
    · rw [Finset.mem_insert, Finset.mem_singleton, he_eq, h2]; right; rfl
  -- Show `coeffSpan D` has dimension 2 (since `vecCoeff D 0` and `vecCoeff D (single 0 2)` are independent).
  have hli02 : LinearIndependent GF4 ![vecCoeff D 0, vecCoeff D (Finsupp.single 0 2)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0_val, h2_val] at hc0 hc1
    have hsolve : ∀ x y : GF4, x * 1 + y * 1 = 0 → x * 1 + y * GF4.mul GF4.alpha GF4.alpha = 0 →
        x = 0 ∧ y = 0 := by decide
    obtain ⟨hx, hy⟩ := hsolve (c 0) (c 1) hc0 hc1
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hrank2 : 2 ≤ Module.finrank GF4 (coeffSpan D) := by
    let v : Fin 2 → coeffSpan D := fun i =>
      ⟨![vecCoeff D 0, vecCoeff D (Finsupp.single 0 2)] i, by
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨Finsupp.single 0 2, rfl⟩⟩
    have hvli : LinearIndependent GF4 v := LinearIndependent.of_comp (coeffSpan D).subtype hli02
    have h := LinearIndependent.fintype_card_le_finrank hvli
    simpa using h
  have hBcard : B.card = 2 := by
    have hge : 2 ≤ B.card := (isCoeffBasis_card_eq_finrank hB).symm ▸ hrank2
    have hle : B.card ≤ ({0, Finsupp.single (0 : Fin 1) 2} : Finset (Fin 1 →₀ Nat)).card :=
      Finset.card_le_card hB_sub
    have hpair : ({0, Finsupp.single (0 : Fin 1) 2} : Finset (Fin 1 →₀ Nat)).card ≤ 2 :=
      Finset.card_le_two
    omega
  have h2_mem : Finsupp.single (0 : Fin 1) 2 ∈ B := by
    by_contra hnot
    have hsub0 : B ⊆ {0} := fun e he => by
      rcases Finset.mem_insert.mp (hB_sub he) with rfl | h2
      · exact Finset.mem_singleton_self 0
      · exact absurd (Finset.mem_singleton.mp h2 ▸ he) hnot
    have hle := Finset.card_le_card hsub0
    simp at hle
    omega
  -- By cone-closure, `single 0 1 ≤ single 0 2` must lie in `B`, contradicting `vecCoeff D (single 0 1) = 0`!
  have h1_le_2 : Finsupp.single (0 : Fin 1) 1 ≤ Finsupp.single (0 : Fin 1) 2 := by
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp
  have h1_mem : Finsupp.single (0 : Fin 1) 1 ∈ B := hclosed _ h2_mem _ h1_le_2
  exact hB.1.ne_zero ⟨Finsupp.single 0 1, h1_mem⟩ h1_zero

end DiagonalPowerConeClosed

end PNP.FGS18ConeClosedTransferMatrixTheorem
