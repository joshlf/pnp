/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Lagrange

/-!
# Monomial Cones, Characteristic-Free Blackbox Extraction, and Low-Cone Counting (`FGS18`)

This module develops the foundational combinatorics and characteristic-free blackbox interpolation
primitives for **Michael A. Forbes, Sumanta Ghosh, and Nitin Saxena**, *"Towards Blackbox Identity
Testing of Log-Variate Circuits"*, *ICALP 2018* (LIPIcs Vol. 107, pp. 54:1–54:16,
`doi:10.4230/LIPIcs.ICALP.2018.54`) and ECCC `TR18-036`:

1. **Monomial Cones, Cone-Size, `DegLex` Order, and Cone-Closed Sets (`Definition 3`, Section 1):**
   - Defines coordinatewise monomial cones `monomialCone`, exact cone size
     `coneSize e = ∏ i, (e i + 1)`, total degree `monoDeg`, degree-bounded monomial grids
     `monomialsOfDegLe`, `IsConeClosed`, and the degree-first lexicographic monomial order
     `degLexLT` (shared across partial-derivative leading monomials and diagonal-power bases).
   - Proves `card_monomialCone_eq_coneSize`, `two_pow_support_card_le_coneSize`,
     `support_card_le_min_n_log2`, and `coneSize_le_card_of_isConeClosed`.
2. **Characteristic-Free Two-Step Vandermonde Blackbox Extraction (`Lemma 4`, Section 2):**
   - Implements explicit Lagrange/Vandermonde annihilation weights `vandermondeTopWeight` and
     univariate interpolation weights `lagrangeCoeffWeight`, proves the inductive coordinate-wise
     annihilation invariant (`step1CircuitPoly`), and constructs the exact `(d + 1) * coneSize e`
     blackbox coefficient extractor `extractCoeffBlackbox` over **any field `F`** with `|F| > d`
     (no characteristic restriction).
3. **Low-Cone Monomial Counting with `[FGS18-E1]` Repairs (`Lemma 5`, Section 3):**
   - Proves the exact support-stratified recurrence
     `T(k, insert x S) = ∑_{i=2}^k T(k / i, S)` with the repaired weak inductive invariant
     `T(k, S) ≤ k^2` (fixing the strict `T(1, 0) < 1` failure at `k = 1, ℓ = 0`) and strict bound
     `T(k, S) < k^2` for nonempty supports.
   - Proves the repaired support-set bound `supportCountBound n k` capping support size at
     `m := min n (Nat.log 2 k)` with an explicit `m = 0 ↦ 1` branch (fixing both division by `0`
     at `k = 1` and the `ℓ > n` falsification), yielding `poly(k)` monomial count whenever
     `n ≤ c * Nat.log 2 k`.
4. **Sharpness Witnesses and Concrete Finite-Field Computations (`[FGS18-E1, E4]`, Section 4):**
   - Constructs the explicit computable 8-element characteristic-2 field `GF8` (`𝔽_2[α]/(α^3+α+1)`)
     and certifies `extractCoeffBlackbox` on a degree-3 bivariate polynomial over `GF8`.
   - Proves sharpness of `|F| > d` at `ZMod 3` (`X_0^3 - X_0` vanishes everywhere on `𝔽_3`) and
     formally verifies the `[FGS18-E1]` counterexamples (`T(1, 0) = 1`, `n = 1, k = 16`, and
     `n = 2, k = 128`).
-/

set_option autoImplicit false

namespace PNP.FGS18ConeSizeExtractionCore

open scoped BigOperators

/-! ## Section 1: Monomial Cones, Cone-Size, `DegLex` Order, and Cone-Closed Sets -/

section MonomialCones

/-- Total degree `|e|₁ = ∑ i, e i` of an `n`-variate exponent vector `e : Fin n →₀ Nat`. -/
def monoDeg {n : Nat} (e : Fin n →₀ Nat) : Nat :=
  ∑ i : Fin n, e i

/-- `monoDeg` agrees with `Finsupp.sum (fun _ v => v)`. -/
theorem monoDeg_eq_finsupp_sum {n : Nat} (e : Fin n →₀ Nat) :
    monoDeg e = e.sum (fun _ v => v) := by
  classical
  unfold monoDeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]

/-- `monoDeg` of the zero exponent is `0`. -/
@[simp] theorem monoDeg_zero {n : Nat} : monoDeg (0 : Fin n →₀ Nat) = 0 := by
  simp [monoDeg]

/-- `monoDeg` is additive on exponent vectors. -/
theorem monoDeg_add {n : Nat} (a b : Fin n →₀ Nat) :
    monoDeg (a + b) = monoDeg a + monoDeg b := by
  simp [monoDeg, Finset.sum_add_distrib]

/-- `monoDeg` of a single variable exponent `Finsupp.single i k` is `k`. -/
@[simp] theorem monoDeg_single {n : Nat} (i : Fin n) (k : Nat) :
    monoDeg (Finsupp.single i k) = k := by
  simp [monoDeg, Finsupp.single_apply]

/-- `monoDeg` is monotone with respect to the coordinatewise order `a ≤ b`. -/
theorem monoDeg_mono {n : Nat} {a b : Fin n →₀ Nat} (h : a ≤ b) :
    monoDeg a ≤ monoDeg b :=
  Finset.sum_le_sum fun i _ => h i

/-- Strict coordinatewise inequality `a < b` implies strict total-degree inequality
`monoDeg a < monoDeg b`. -/
theorem monoDeg_lt_of_lt {n : Nat} {a b : Fin n →₀ Nat} (h : a < b) :
    monoDeg a < monoDeg b := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i : Fin n, a i < b i := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact le_antisymm (hle i) (hall i)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- Every single coordinate `e i` is at most `monoDeg e`. -/
theorem coord_le_monoDeg {n : Nat} (e : Fin n →₀ Nat) (i : Fin n) :
    e i ≤ monoDeg e :=
  Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every monomial in `f.support` has `monoDeg e ≤ f.totalDegree`. -/
theorem monoDeg_le_totalDegree_of_mem_support {F : Type*} [CommSemiring F] {n : Nat}
    {f : MvPolynomial (Fin n) F} {e : Fin n →₀ Nat} (he : e ∈ f.support) :
    monoDeg e ≤ f.totalDegree := by
  rw [monoDeg_eq_finsupp_sum]
  exact MvPolynomial.le_totalDegree he

/-- **Cone-size (`Definition 3`):** `coneSize e := ∏ i : Fin n, (e i + 1)`, the exact number of
sub-monomials dividing `x^e`. -/
def coneSize {n : Nat} (e : Fin n →₀ Nat) : Nat :=
  ∏ i : Fin n, (e i + 1)

/-- Every monomial has strictly positive cone-size (`1 ≤ coneSize e`). -/
theorem coneSize_pos {n : Nat} (e : Fin n →₀ Nat) : 0 < coneSize e :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

/-- The constant monomial `0` has cone-size `1`. -/
@[simp] theorem coneSize_zero {n : Nat} : coneSize (0 : Fin n →₀ Nat) = 1 := by
  simp [coneSize]

/-- `coneSize` is monotone under coordinatewise divisibility `a ≤ b`. -/
theorem coneSize_mono {n : Nat} {a b : Fin n →₀ Nat} (h : a ≤ b) :
    coneSize a ≤ coneSize b :=
  Finset.prod_le_prod fun i _ => Nat.succ_le_succ (h i)

/-- Strict divisibility `a < b` implies strictly smaller cone-size `coneSize a < coneSize b`. -/
theorem coneSize_lt_of_lt {n : Nat} {a b : Fin n →₀ Nat} (h : a < b) :
    coneSize a < coneSize b := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i : Fin n, a i < b i := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact le_antisymm (hle i) (hall i)
  obtain ⟨i, hi⟩ := hex
  have hfac : a i + 1 < b i + 1 := Nat.succ_lt_succ hi
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (a j + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hrest_le : ∏ j ∈ Finset.univ.erase i, (a j + 1) ≤
      ∏ j ∈ Finset.univ.erase i, (b j + 1) :=
    Finset.prod_le_prod fun j _ => Nat.succ_le_succ (hle j)
  calc coneSize a
      = (a i + 1) * ∏ j ∈ Finset.univ.erase i, (a j + 1) := by
          unfold coneSize
          rw [← Finset.mul_prod_erase Finset.univ (fun j => a j + 1) (Finset.mem_univ i)]
    _ < (b i + 1) * ∏ j ∈ Finset.univ.erase i, (a j + 1) :=
          Nat.mul_lt_mul_of_pos_right hfac hrest_pos
    _ ≤ (b i + 1) * ∏ j ∈ Finset.univ.erase i, (b j + 1) :=
          Nat.mul_le_mul_left _ hrest_le
    _ = coneSize b := by
          unfold coneSize
          rw [← Finset.mul_prod_erase Finset.univ (fun j => b j + 1) (Finset.mem_univ i)]

/-- Each factor `e i + 1` divides and is bounded above by `coneSize e`. -/
theorem coord_add_one_le_coneSize {n : Nat} (e : Fin n →₀ Nat) (i : Fin n) :
    e i + 1 ≤ coneSize e := by
  have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, (e j + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  calc e i + 1
      = (e i + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (e i + 1) * ∏ j ∈ Finset.univ.erase i, (e j + 1) := Nat.mul_le_mul_left _ hrest
    _ = coneSize e := by
          unfold coneSize
          rw [← Finset.mul_prod_erase Finset.univ (fun j => e j + 1) (Finset.mem_univ i)]

/-- Total degree plus one never exceeds cone-size: `monoDeg e + 1 ≤ coneSize e`. -/
theorem monoDeg_add_one_le_coneSize {n : Nat} (e : Fin n →₀ Nat) :
    monoDeg e + 1 ≤ coneSize e := by
  have hgen : ∀ s : Finset (Fin n), (∑ i ∈ s, e i) + 1 ≤ ∏ i ∈ s, (e i + 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hmul : (e a + 1) * ((∑ i ∈ s, e i) + 1) ≤ (e a + 1) * ∏ i ∈ s, (e i + 1) :=
          Nat.mul_le_mul_left _ ih
        have hexp : e a + ∑ i ∈ s, e i + 1 ≤ (e a + 1) * ((∑ i ∈ s, e i) + 1) := by
          have : (e a + 1) * ((∑ i ∈ s, e i) + 1) =
              e a * (∑ i ∈ s, e i) + (e a + ∑ i ∈ s, e i + 1) := by ring
          omega
        exact le_trans hexp hmul
  exact hgen Finset.univ

/-- **Exponential support lower bound on cone-size:** `2 ^ e.support.card ≤ coneSize e`. -/
theorem two_pow_support_card_le_coneSize {n : Nat} (e : Fin n →₀ Nat) :
    2 ^ e.support.card ≤ coneSize e := by
  classical
  have hsplit : coneSize e =
      (∏ i ∈ e.support, (e i + 1)) * ∏ i ∈ Finset.univ \ e.support, (e i + 1) := by
    unfold coneSize
    rw [← Finset.prod_union (Finset.disjoint_sdiff)]
    congr 1
    ext i
    simp
  have htail : ∏ i ∈ Finset.univ \ e.support, (e i + 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ e.support := (Finset.mem_sdiff.mp hi).2
    have h0 : e i = 0 := Finsupp.notMem_support_iff.mp hni
    simp [h0]
  rw [hsplit, htail, mul_one]
  calc 2 ^ e.support.card
      = ∏ _i ∈ e.support, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ i ∈ e.support, (e i + 1) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          omega

/-- Support cardinality is at most `Nat.log 2 (coneSize e)`. -/
theorem support_card_le_log2_coneSize {n : Nat} (e : Fin n →₀ Nat) :
    e.support.card ≤ Nat.log 2 (coneSize e) :=
  Nat.le_log_of_pow_le (by decide) (two_pow_support_card_le_coneSize e)

/-- Support cardinality is bounded by both `n` and `Nat.log 2 k` whenever `coneSize e ≤ k`. -/
theorem support_card_le_min_n_log2 {n k : Nat} {e : Fin n →₀ Nat} (hk : coneSize e ≤ k) :
    e.support.card ≤ min n (Nat.log 2 k) := by
  refine le_min ?_ ?_
  · exact (Finset.card_le_univ e.support).trans (by simp)
  · exact (support_card_le_log2_coneSize e).trans (Nat.log_mono_right hk)

/-- The **monomial cone** of `e : Fin n →₀ Nat`: the finite set of all sub-monomials `a ≤ e`. -/
noncomputable def monomialCone {n : Nat} (e : Fin n →₀ Nat) : Finset (Fin n →₀ Nat) :=
  (Fintype.piFinset fun i : Fin n => Finset.range (e i + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Membership in `monomialCone e` holds if and only if `a ≤ e` coordinatewise. -/
theorem mem_monomialCone_iff {n : Nat} {a e : Fin n →₀ Nat} :
    a ∈ monomialCone e ↔ a ≤ e := by
  unfold monomialCone
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact Nat.lt_succ_iff.mp (hf i)
  · intro hle
    refine ⟨fun i => a i, fun i => Nat.lt_succ_iff.mpr (hle i), ?_⟩
    ext i
    simp [Finsupp.equivFunOnFinite]

/-- Exact cardinality identity `(monomialCone e).card = coneSize e` (`Definition 3`). -/
theorem card_monomialCone_eq_coneSize {n : Nat} (e : Fin n →₀ Nat) :
    (monomialCone e).card = coneSize e := by
  unfold monomialCone coneSize
  rw [Finset.card_map, Fintype.card_piFinset]
  simp

/-- **Cone-closed set of monomials (`Definition 3`):** every sub-monomial of any element in `S`
also belongs to `S`. -/
def IsConeClosed {n : Nat} (S : Finset (Fin n →₀ Nat)) : Prop :=
  ∀ e ∈ S, ∀ a : Fin n →₀ Nat, a ≤ e → a ∈ S

/-- `IsConeClosed S` holds iff every element's full `monomialCone` is contained in `S`. -/
theorem isConeClosed_iff_cone_subset {n : Nat} (S : Finset (Fin n →₀ Nat)) :
    IsConeClosed S ↔ ∀ e ∈ S, monomialCone e ⊆ S := by
  constructor
  · intro h e he a ha
    exact h e he a (mem_monomialCone_iff.mp ha)
  · intro h e he a hale
    exact h e he (mem_monomialCone_iff.mpr hale)

/-- Every individual `monomialCone e` is cone-closed. -/
theorem monomialCone_isConeClosed {n : Nat} (e : Fin n →₀ Nat) :
    IsConeClosed (monomialCone e) := by
  intro f hf a haf
  exact mem_monomialCone_iff.mpr (le_trans haf (mem_monomialCone_iff.mp hf))

/-- Every element `e` of a cone-closed set `S` satisfies `coneSize e ≤ S.card`. -/
theorem coneSize_le_card_of_isConeClosed {n : Nat} {S : Finset (Fin n →₀ Nat)}
    (hS : IsConeClosed S) {e : Fin n →₀ Nat} (he : e ∈ S) :
    coneSize e ≤ S.card := by
  rw [← card_monomialCone_eq_coneSize]
  exact Finset.card_le_card ((isConeClosed_iff_cone_subset S).mp hS e he)

/-- Every element `e` of a cone-closed set `S` has support size at most `Nat.log 2 S.card`. -/
theorem support_card_le_log2_card_of_isConeClosed {n : Nat} {S : Finset (Fin n →₀ Nat)}
    (hS : IsConeClosed S) {e : Fin n →₀ Nat} (he : e ∈ S) :
    e.support.card ≤ Nat.log 2 S.card :=
  (support_card_le_log2_coneSize e).trans
    (Nat.log_mono_right (coneSize_le_card_of_isConeClosed hS he))

/-- The finite set `M_{n, d}` of all `n`-variate monomials of total degree at most `d`. -/
noncomputable def monomialsOfDegLe (n d : Nat) : Finset (Fin n →₀ Nat) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun e => monoDeg e ≤ d)

/-- Membership in `monomialsOfDegLe n d` holds iff `monoDeg e ≤ d`. -/
theorem mem_monomialsOfDegLe_iff {n d : Nat} {e : Fin n →₀ Nat} :
    e ∈ monomialsOfDegLe n d ↔ monoDeg e ≤ d := by
  unfold monomialsOfDegLe
  simp only [Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.toEmbedding_apply, and_iff_right_iff_imp]
  intro hdeg
  refine ⟨fun i => e i, fun i => Nat.lt_succ_iff.mpr ((coord_le_monoDeg e i).trans hdeg), ?_⟩
  ext i
  simp [Finsupp.equivFunOnFinite]

/-- `M_{n, d}` is cone-closed. -/
theorem monomialsOfDegLe_isConeClosed (n d : Nat) :
    IsConeClosed (monomialsOfDegLe n d) := by
  intro e he a ha
  exact mem_monomialsOfDegLe_iff.mpr ((monoDeg_mono ha).trans (mem_monomialsOfDegLe_iff.mp he))

/-- Every polynomial of total degree at most `d` has support contained in `monomialsOfDegLe n d`. -/
theorem support_subset_monomialsOfDegLe {F : Type*} [CommSemiring F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) :
    f.support ⊆ monomialsOfDegLe n d := fun _ he =>
  mem_monomialsOfDegLe_iff.mpr ((monoDeg_le_totalDegree_of_mem_support he).trans hf)

/-! ### Degree-First Lexicographic Monomial Order (`DegLex`) -/

/-- Strict lexicographic comparison on `Fin n →₀ Nat` at the first differing coordinate. -/
def lexMonoLT {n : Nat} (a b : Fin n →₀ Nat) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ a i < b i

/-- Decidability of `lexMonoLT`. -/
instance instDecidableLexMonoLT {n : Nat} : DecidableRel (@lexMonoLT n) := fun a b => by
  unfold lexMonoLT
  infer_instance

/-- **Degree-first lexicographic strict monomial order (`DegLex`):** compares `monoDeg` first,
breaking ties lexicographically by `lexMonoLT`. -/
def degLexLT {n : Nat} (a b : Fin n →₀ Nat) : Prop :=
  monoDeg a < monoDeg b ∨ (monoDeg a = monoDeg b ∧ lexMonoLT a b)

/-- Decidability of `degLexLT`. -/
instance instDecidableDegLexLT {n : Nat} : DecidableRel (@degLexLT n) := fun a b => by
  unfold degLexLT
  infer_instance

/-- Irreflexivity of `lexMonoLT`. -/
theorem lexMonoLT_irrefl {n : Nat} (a : Fin n →₀ Nat) : ¬ lexMonoLT a a := by
  rintro ⟨i, _, hi⟩
  exact Nat.lt_irrefl _ hi

/-- Transitivity of `lexMonoLT`. -/
theorem lexMonoLT_trans {n : Nat} {a b c : Fin n →₀ Nat}
    (hab : lexMonoLT a b) (hbc : lexMonoLT b c) : lexMonoLT a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j (lt_trans hj hik)), ?_⟩
    rw [← hk_eq i hik]
    exact hi_lt
  · exact ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j hj), lt_trans hi_lt hk_lt⟩
  · refine ⟨k, fun j hj => (hi_eq j (lt_trans hj hki)).trans (hk_eq j hj), ?_⟩
    rw [hi_eq k hki]
    exact hk_lt

/-- Trichotomy of `lexMonoLT` on `Fin n →₀ Nat`. -/
theorem lexMonoLT_trichotomy {n : Nat} (a b : Fin n →₀ Nat) :
    lexMonoLT a b ∨ a = b ∨ lexMonoLT b a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ i : Fin n, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact heq (Finsupp.ext hall)
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ b i
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.min' hS
    have hi_mem : i ∈ S := Finset.min'_mem S hS
    have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hi_mem).2
    have hprev : ∀ j : Fin n, j < i → a j = b j := by
      intro j hj
      by_contra hjne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact absurd (Finset.min'_le S j hjS) (not_le.mpr hj)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl ⟨i, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hprev j hj).symm, hgt⟩)

/-- Translation invariance of `lexMonoLT`. -/
theorem lexMonoLT_add_right {n : Nat} {a b : Fin n →₀ Nat} (c : Fin n →₀ Nat)
    (h : lexMonoLT a b) : lexMonoLT (a + c) (b + c) := by
  rcases h with ⟨i, heq, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [heq j hj]
  · simp [Nat.add_lt_add_right hlt]

/-- Irreflexivity of `degLexLT`. -/
theorem degLexLT_irrefl {n : Nat} (a : Fin n →₀ Nat) : ¬ degLexLT a a := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact lexMonoLT_irrefl a h

/-- Transitivity of `degLexLT`. -/
theorem degLexLT_trans {n : Nat} {a b c : Fin n →₀ Nat}
    (hab : degLexLT a b) (hbc : degLexLT b c) : degLexLT a c := by
  rcases hab with hab | ⟨hab_d, hab_l⟩ <;> rcases hbc with hbc | ⟨hbc_d, hbc_l⟩
  · exact Or.inl (lt_trans hab hbc)
  · exact Or.inl (hbc_d ▸ hab)
  · exact Or.inl (hab_d.symm ▸ hbc)
  · exact Or.inr ⟨hab_d.trans hbc_d, lexMonoLT_trans hab_l hbc_l⟩

/-- Asymmetry of `degLexLT`. -/
theorem degLexLT_asymm {n : Nat} {a b : Fin n →₀ Nat}
    (hab : degLexLT a b) : ¬ degLexLT b a := fun hba =>
  degLexLT_irrefl a (degLexLT_trans hab hba)

/-- Trichotomy of `degLexLT`. -/
theorem degLexLT_trichotomy {n : Nat} (a b : Fin n →₀ Nat) :
    degLexLT a b ∨ a = b ∨ degLexLT b a := by
  rcases lt_trichotomy (monoDeg a) (monoDeg b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lexMonoLT_trichotomy a b with hl | rfl | hr
    · exact Or.inl (Or.inr ⟨heq, hl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hr⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- `degLexLT a b` implies `monoDeg a ≤ monoDeg b`. -/
theorem monoDeg_le_of_degLexLT {n : Nat} {a b : Fin n →₀ Nat} (h : degLexLT a b) :
    monoDeg a ≤ monoDeg b := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- Translation invariance of `degLexLT`: `a ≺ b → a + c ≺ b + c`. -/
theorem degLexLT_add_right {n : Nat} {a b : Fin n →₀ Nat} (c : Fin n →₀ Nat)
    (h : degLexLT a b) : degLexLT (a + c) (b + c) := by
  rcases h with hdeg | ⟨hdeg, hlex⟩
  · left
    rw [monoDeg_add, monoDeg_add]
    exact Nat.add_lt_add_right hdeg _
  · right
    refine ⟨?_, lexMonoLT_add_right c hlex⟩
    rw [monoDeg_add, monoDeg_add, hdeg]

/-- Strict coordinatewise divisibility implies `degLexLT`: `a < b → a ≺ b`. -/
theorem degLexLT_of_lt {n : Nat} {a b : Fin n →₀ Nat} (h : a < b) : degLexLT a b :=
  Or.inl (monoDeg_lt_of_lt h)

/-- Every nonempty finite set `S` of monomials has a unique `degLexLT`-maximum element. -/
theorem exists_degLex_max {n : Nat} (S : Finset (Fin n →₀ Nat)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ a ∈ S, a ≠ m → degLexLT a m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert x s hx ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨m, hm, hmax⟩ := ih hs
        rcases degLexLT_trichotomy x m with hxm | rfl | hmx
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun a ha hne => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact hxm
          · exact hmax a has hne
        · exact absurd hm hx
        · refine ⟨x, Finset.mem_insert_self x s, fun a ha hne => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact absurd rfl hne
          · by_cases ham : a = m
            · exact ham ▸ hmx
            · exact degLexLT_trans (hmax a has ham) hmx
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨x, Finset.mem_singleton_self x, fun a ha hne => ?_⟩
        exact absurd (Finset.mem_singleton.mp ha) hne

end MonomialCones

/-! ## Section 2: Characteristic-Free Two-Step Vandermonde Blackbox Extraction (`Lemma 4`) -/

section BlackboxExtraction

/-- Field-size sufficiency predicate for `d`-degree blackbox extraction: either `F` is infinite or
contains a finite subset of size strictly greater than `d`. -/
def HasFieldSizeGt (F : Type*) (d : Nat) : Prop :=
  Infinite F ∨ ∃ S : Finset F, d < S.card

/-- Any field satisfying `HasFieldSizeGt F d` admits an injective map `α : Fin (d + 1) → F`. -/
theorem exists_injective_points {F : Type*} {d : Nat} (hF : HasFieldSizeGt F d) :
    ∃ α : Fin (d + 1) → F, Function.Injective α := by
  classical
  rcases hF with hinf | ⟨S, hS⟩
  · have emb : Nat ↪ F := Infinite.natEmbedding F
    exact ⟨fun i => emb i.val, fun i j hij => Fin.ext (emb.injective hij)⟩
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hS)
    let e : Fin (d + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    exact ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩

/-- Leading-coefficient Lagrange weight `w_j = (∏_{l ≠ j} (α_j - α_l))⁻¹` for degree-`m`
coordinate annihilation on the first `m + 1` points of `α : Fin (d + 1) → F`. -/
def vandermondeTopWeight {F : Type*} [Field F] {d : Nat}
    (α : Fin (d + 1) → F) (m : Nat) (hm : m ≤ d) (j : Fin (m + 1)) : F :=
  (∏ l ∈ Finset.univ.erase j,
    (α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hm)⟩ -
      α ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.succ_le_succ hm)⟩))⁻¹

/-- Sub-prefix of `α : Fin (d + 1) → F` restricted to `Fin (m + 1)` when `m ≤ d`. -/
def prefixPoints {F : Type*} {d : Nat} (α : Fin (d + 1) → F) (m : Nat) (hm : m ≤ d) :
    Fin (m + 1) → F :=
  fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hm)⟩

/-- Injectivity of `α` restricts to `prefixPoints α m hm`. -/
theorem prefixPoints_injective {F : Type*} {d : Nat} {α : Fin (d + 1) → F}
    (hα : Function.Injective α) (m : Nat) (hm : m ≤ d) :
    Function.Injective (prefixPoints α m hm) := by
  intro i j hij
  have hfin := hα hij
  exact Fin.ext (Fin.mk.inj hfin)

/-- **Characteristic-Free Vandermonde Row-Annihilation Identity:**
For distinct `α_0, …, α_m ∈ F` over any field `F`, the explicit weights `vandermondeTopWeight`
satisfy `∑_{j=0}^m w_j · α_j^r = δ_{r, m}` for every `0 ≤ r ≤ m`. -/
theorem sum_vandermondeTopWeight_mul_pow {F : Type*} [Field F] {d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (m : Nat) (hm : m ≤ d) {r : Nat} (hr : r ≤ m) :
    (∑ j : Fin (m + 1), vandermondeTopWeight α m hm j * (prefixPoints α m hm j) ^ r) =
      if r = m then 1 else 0 := by
  classical
  let v : Fin (m + 1) → F := prefixPoints α m hm
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) :=
    (prefixPoints_injective hα m hm).injOn
  let P : Polynomial F := Polynomial.X ^ r
  have hPdeg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hXr : (Polynomial.X ^ r : Polynomial F).degree = (r : WithBot Nat) :=
      Polynomial.degree_X_pow r
    rw [hXr]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr)
  have hInterp : Lagrange.interpolate Finset.univ v (fun j => P.eval (v j)) = P := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hv
    · exact Lagrange.degree_interpolate_lt _ hv
    · exact hPdeg
    · intro j hj
      exact Lagrange.eval_interpolate_at_node _ hv hj
  have hcoeff := congrArg (fun Q : Polynomial F => Q.coeff m) hInterp
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ j : Fin (m + 1),
      (Polynomial.C (P.eval (v j)) * Lagrange.basis Finset.univ v j).coeff m =
        vandermondeTopWeight α m hm j * (v j) ^ r := by
    intro j
    rw [Polynomial.coeff_C_mul]
    have hdeg_b : (Lagrange.basis Finset.univ v j).natDegree = m := by
      have h := Lagrange.natDegree_basis hv (Finset.mem_univ j)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hlc : (Lagrange.basis Finset.univ v j).coeff m = vandermondeTopWeight α m hm j := by
      have hlead := Lagrange.leadingCoeff_basis hv (Finset.mem_univ j)
      rw [Polynomial.leadingCoeff, hdeg_b] at hlead
      simpa [vandermondeTopWeight, v, prefixPoints] using hlead
    rw [hlc]
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  simp_rw [hterm] at hcoeff
  rw [hcoeff]
  simp only [P, Polynomial.coeff_X_pow]
  by_cases hrm : r = m
  · subst hrm; simp
  · simp [hrm, Ne.symm hrm]

/-- Explicit Lagrange interpolation weight extracting the `k`-th univariate coefficient at node
`q : Fin (d + 1)`. -/
noncomputable def lagrangeCoeffWeight {F : Type*} [Field F] {d : Nat}
    (α : Fin (d + 1) → F) (q : Fin (d + 1)) (k : Nat) : F :=
  (Lagrange.basis Finset.univ α q).coeff k

/-- **Characteristic-Free Univariate Lagrange Coefficient Extraction Identity:**
For distinct `α_0, …, α_d ∈ F`, `∑ q, lagrangeCoeffWeight α q k * (α q)^r = δ_{r, k}` for every
`r ≤ d`. -/
theorem sum_lagrangeCoeffWeight_mul_pow {F : Type*} [Field F] {d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (k : Nat) {r : Nat} (hr : r ≤ d) :
    (∑ q : Fin (d + 1), lagrangeCoeffWeight α q k * (α q) ^ r) =
      if r = k then 1 else 0 := by
  classical
  have hv : Set.InjOn α (Finset.univ : Finset (Fin (d + 1))) := hα.injOn
  let P : Polynomial F := Polynomial.X ^ r
  have hPdeg : P.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr)
  have hInterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hv
    · exact Lagrange.degree_interpolate_lt _ hv
    · exact hPdeg
    · intro q hq
      exact Lagrange.eval_interpolate_at_node _ hv hq
  have hcoeff := congrArg (fun Q : Polynomial F => Q.coeff k) hInterp
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ q : Fin (d + 1),
      (Polynomial.C (P.eval (α q)) * Lagrange.basis Finset.univ α q).coeff k =
        lagrangeCoeffWeight α q k * (α q) ^ r := by
    intro q
    rw [Polynomial.coeff_C_mul]
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X, lagrangeCoeffWeight]
    ring
  simp_rw [hterm] at hcoeff
  rw [hcoeff]
  simp only [P, Polynomial.coeff_X_pow]
  by_cases hrk : r = k
  · subst hrk; simp
  · simp [hrk, Ne.symm hrk]

/-- Scale variable `i` of `f` by scalar `c : F`: computes `f(x_0, …, c·x_i, …, x_{n-1})`. -/
noncomputable def scaleVar {F : Type*} [CommSemiring F] {n : Nat}
    (i : Fin n) (c : F) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun j : Fin n =>
    if j = i then MvPolynomial.C c * MvPolynomial.X j else MvPolynomial.X j) f

/-- Coefficient formula for `scaleVar`: scales coefficient `μ` by `c ^ (μ i)`. -/
theorem coeff_scaleVar {F : Type*} [CommSemiring F] {n : Nat}
    (i : Fin n) (c : F) (f : MvPolynomial (Fin n) F) (μ : Fin n →₀ Nat) :
    (scaleVar i c f).coeff μ = c ^ (μ i) * f.coeff μ := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial ν a =>
      have hsub : scaleVar i c (MvPolynomial.monomial ν a) =
          MvPolynomial.monomial ν (c ^ (ν i) * a) := by
        unfold scaleVar
        rw [MvPolynomial.aeval_monomial]
        have hprod : (∏ j ∈ ν.support,
            (if j = i then MvPolynomial.C c * MvPolynomial.X j else MvPolynomial.X j) ^ ν j) =
            MvPolynomial.C (c ^ (ν i)) * ∏ j ∈ ν.support, (MvPolynomial.X j) ^ ν j := by
          by_cases hi : i ∈ ν.support
          · rw [← Finset.mul_prod_erase ν.support _ hi,
              ← Finset.mul_prod_erase ν.support (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ ν j) hi]
            simp only [ite_true, mul_pow, ← map_pow]
            have hrest :
                (∏ j ∈ ν.support.erase i,
                  (if j = i then MvPolynomial.C c * MvPolynomial.X j else MvPolynomial.X j) ^ ν j) =
                ∏ j ∈ ν.support.erase i, (MvPolynomial.X j) ^ ν j := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              simp [hne]
            rw [hrest]
            ring
          · have h0 : ν i = 0 := Finsupp.notMem_support_iff.mp hi
            rw [h0, pow_zero, map_one, one_mul]
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            simp [hne]
        rw [Finsupp.prod, hprod]
        have hmono : MvPolynomial.monomial ν (1 : F) =
            ∏ j ∈ ν.support, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ ν j := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        rw [← hmono, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_comm a (c ^ ν i)]
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hsub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · simp
  | add p q hp hq =>
      simp only [scaleVar, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hq ⊢
      rw [hp, hq]
      ring

/-- Single-coordinate Vandermonde annihilation step (`Lemma 4`, Step 1): eliminates all monomials
with `μ i < e i` while preserving every monomial with `μ i = e i`. -/
noncomputable def annihilateCoord {F : Type*} [Field F] {n d : Nat}
    (α : Fin (d + 1) → F) (i : Fin n) (m : Nat) (hm : m ≤ d)
    (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ j : Fin (m + 1),
    MvPolynomial.C (vandermondeTopWeight α m hm j) *
      scaleVar i (prefixPoints α m hm j) f

/-- Exact coefficient behavior of `annihilateCoord`. -/
theorem coeff_annihilateCoord {F : Type*} [Field F] {n d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (i : Fin n) (m : Nat) (hm : m ≤ d) (f : MvPolynomial (Fin n) F) (μ : Fin n →₀ Nat) :
    (μ i < m → (annihilateCoord α i m hm f).coeff μ = 0) ∧
    (μ i = m → (annihilateCoord α i m hm f).coeff μ = f.coeff μ) := by
  have hcoeff : (annihilateCoord α i m hm f).coeff μ =
      (∑ j : Fin (m + 1), vandermondeTopWeight α m hm j * (prefixPoints α m hm j) ^ (μ i)) *
        f.coeff μ := by
    unfold annihilateCoord
    rw [MvPolynomial.coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, coeff_scaleVar]
    ring
  constructor
  · intro hlt
    rw [hcoeff, sum_vandermondeTopWeight_mul_pow hα m hm (le_of_lt hlt)]
    simp [ne_of_lt hlt]
  · intro heq
    rw [hcoeff, heq, sum_vandermondeTopWeight_mul_pow hα m hm le_rfl]
    simp

/-- `annihilateCoord` preserves any total-degree upper bound `f.totalDegree ≤ d`. -/
theorem totalDegree_annihilateCoord_le {F : Type*} [Field F] {n d : Nat}
    (α : Fin (d + 1) → F) (i : Fin n) (m : Nat) (hm : m ≤ d)
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) :
    (annihilateCoord α i m hm f).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro μ hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  by_contra hgt
  have hf0 : f.coeff μ = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    exact hgt (hle.trans hf)
  apply hμ
  unfold annihilateCoord
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MvPolynomial.coeff_C_mul, coeff_scaleVar, hf0, mul_zero, mul_zero]

/-- Inductive coordinate-by-coordinate Step-1 circuit polynomial `C^{(k)}` of `Lemma 4` Eq. (1),
annihilating coordinates `0, …, k - 1` below `e`. -/
noncomputable def step1CircuitPoly {F : Type*} [Field F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d) :
    (k : Nat) → k ≤ n → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F
  | 0, _, f => f
  | k + 1, hk, f =>
      annihilateCoord α ⟨k, hk⟩ (e ⟨k, hk⟩)
        ((coord_le_monoDeg e ⟨k, hk⟩).trans he)
        (step1CircuitPoly α e he k (Nat.le_of_succ_le hk) f)

/-- **Equation (1) Inductive Invariant (`Lemma 4`, Step 1):**
After `k` steps, every monomial `μ` surviving in `step1CircuitPoly α e he k hk f` satisfies
`e j ≤ μ j` for all `j < k`, and every monomial agreeing with `e` on `j < k` preserves its exact
coefficient from `f`. -/
theorem step1CircuitPoly_invariant {F : Type*} [Field F] {n d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (e : Fin n →₀ Nat) (he : monoDeg e ≤ d) (f : MvPolynomial (Fin n) F) :
    ∀ (k : Nat) (hk : k ≤ n) (μ : Fin n →₀ Nat),
      ((∃ j : Fin n, j.val < k ∧ μ j < e j) →
        (step1CircuitPoly α e he k hk f).coeff μ = 0) ∧
      ((∀ j : Fin n, j.val < k → μ j = e j) →
        (step1CircuitPoly α e he k hk f).coeff μ = f.coeff μ)
  | 0, _, _ => ⟨fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk, μ => by
      have ih := step1CircuitPoly_invariant hα e he f k (Nat.le_of_succ_le hk) μ
      have hstep := coeff_annihilateCoord hα ⟨k, hk⟩ (e ⟨k, hk⟩)
        ((coord_le_monoDeg e ⟨k, hk⟩).trans he)
        (step1CircuitPoly α e he k (Nat.le_of_succ_le hk) f) μ
      constructor
      · rintro ⟨j, hjk, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjlt | hjeq
        · have hprev : (step1CircuitPoly α e he k (Nat.le_of_succ_le hk) f).coeff μ = 0 :=
            ih.1 ⟨j, hjlt, hlt⟩
          unfold step1CircuitPoly annihilateCoord
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [MvPolynomial.coeff_C_mul, coeff_scaleVar, hprev, mul_zero, mul_zero]
        · have hjfin : j = ⟨k, hk⟩ := Fin.ext hjeq
          subst hjfin
          exact hstep.1 hlt
      · intro hall
        have hk_eq : μ ⟨k, hk⟩ = e ⟨k, hk⟩ := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        calc (step1CircuitPoly α e he (k + 1) hk f).coeff μ
            = (step1CircuitPoly α e he k (Nat.le_of_succ_le hk) f).coeff μ := hstep.2 hk_eq
          _ = f.coeff μ := ih.2 fun j hj => hall j (Nat.lt_succ_of_lt hj)

/-- At `k = n`, `step1CircuitPoly α e he n le_rfl f` equals `f.coeff e · x^e + C_junk`, where every
monomial in `C_junk` is a proper super-monomial of `e`. -/
theorem step1CircuitPoly_final_decomp {F : Type*} [Field F] {n d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (e : Fin n →₀ Nat) (he : monoDeg e ≤ d) (f : MvPolynomial (Fin n) F) :
    let Cn := step1CircuitPoly α e he n le_rfl f
    let junk := Cn - MvPolynomial.monomial e (f.coeff e)
    Cn = MvPolynomial.monomial e (f.coeff e) + junk ∧
      ∀ μ ∈ junk.support, e < μ ∧ monoDeg e < monoDeg μ := by
  intro Cn junk
  refine ⟨by simp [junk], fun μ hμ => ?_⟩
  rw [MvPolynomial.mem_support_iff] at hμ
  have hne : μ ≠ e := by
    intro h
    subst h
    have heq := (step1CircuitPoly_invariant hα μ he f n le_rfl μ).2 (fun _ _ => rfl)
    apply hμ
    simp [junk, Cn, heq]
  have hle : e ≤ μ := by
    intro j
    by_contra hlt
    push Not at hlt
    have hz := (step1CircuitPoly_invariant hα e he f n le_rfl μ).1 ⟨j, j.isLt, hlt⟩
    apply hμ
    simp [junk, Cn, hz, MvPolynomial.coeff_monomial, hne.symm]
  have hstrict : e < μ := lt_of_le_of_ne hle hne.symm
  exact ⟨hstrict, monoDeg_lt_of_lt hstrict⟩

/-- Product index type `∏ i : Fin n, Fin (e i + 1)` indexing the `coneSize e` Step-1 blackbox
scaling queries for monomial `e`. -/
abbrev ConeGridIndex {n : Nat} (e : Fin n →₀ Nat) : Type :=
  (i : Fin n) → Fin (e i + 1)

/-- Cardinality of `ConeGridIndex e` equals `coneSize e`. -/
theorem card_coneGridIndex {n : Nat} (e : Fin n →₀ Nat) :
    Fintype.card (ConeGridIndex e) = coneSize e := by
  simp [ConeGridIndex, coneSize]

/-- Explicit query point `(α_q · α_{σ 0}, …, α_q · α_{σ (n-1)})` issued by the two-step blackbox
coefficient extractor of `Lemma 4`. -/
def coneQueryPoint {F : Type*} [Mul F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d)
    (q : Fin (d + 1)) (σ : ConeGridIndex e) : Fin n → F :=
  fun i => α q * prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)

/-- Explicit finite set of blackbox evaluation points queried by `Lemma 4` to extract `coeff_e(f)`. -/
noncomputable def coneExtractionQuerySet {F : Type*} [Mul F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d) : Finset (Fin n → F) :=
  (Finset.univ : Finset (Fin (d + 1) × ConeGridIndex e)).image
    fun p => coneQueryPoint α e he p.1 p.2

/-- Exact query complexity bound of `Lemma 4`: at most `(d + 1) * coneSize e` blackbox queries. -/
theorem card_coneExtractionQuerySet_le {F : Type*} [Mul F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d) :
    (coneExtractionQuerySet α e he).card ≤ (d + 1) * coneSize e := by
  calc (coneExtractionQuerySet α e he).card
      ≤ (Finset.univ : Finset (Fin (d + 1) × ConeGridIndex e)).card := Finset.card_image_le
    _ = Fintype.card (Fin (d + 1) × ConeGridIndex e) := Finset.card_univ
    _ = (d + 1) * coneSize e := by rw [Fintype.card_prod, Fintype.card_fin, card_coneGridIndex]

/-- **Two-Step Blackbox Coefficient Extractor (`Lemma 4`):**
Given blackbox evaluation access `oracle : (Fin n → F) → F` and `d + 1` distinct points
`α : Fin (d + 1) → F`, computes `coeff_e(f)` using `(d + 1) * coneSize e` evaluations over any
field `F` (characteristic-free). -/
noncomputable def extractCoeffBlackbox {F : Type*} [Field F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d)
    (oracle : (Fin n → F) → F) : F :=
  ∑ q : Fin (d + 1), lagrangeCoeffWeight α q (monoDeg e) *
    ∑ σ : ConeGridIndex e,
      (∏ i : Fin n,
        vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
      oracle (coneQueryPoint α e he q σ)

/-- If `oracle` vanishes on every point of `coneExtractionQuerySet α e he`, then
`extractCoeffBlackbox` outputs `0`. -/
theorem extractCoeffBlackbox_eq_zero_of_vanishes {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (α : Fin (d + 1) → F) (e : Fin n →₀ Nat) (he : monoDeg e ≤ d)
    (oracle : (Fin n → F) → F)
    (h0 : ∀ x ∈ coneExtractionQuerySet α e he, oracle x = 0) :
    extractCoeffBlackbox α e he oracle = 0 := by
  unfold extractCoeffBlackbox
  refine Finset.sum_eq_zero fun q _ => ?_
  have hinner :
      (∑ σ : ConeGridIndex e,
        (∏ i : Fin n, vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
          oracle (coneQueryPoint α e he q σ)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hmem : coneQueryPoint α e he q σ ∈ coneExtractionQuerySet α e he :=
      Finset.mem_image.mpr ⟨(q, σ), Finset.mem_univ _, rfl⟩
    rw [h0 _ hmem, mul_zero]
  rw [hinner, mul_zero]

/-- **Lemma 4 (Forbes–Ghosh–Saxena 2018, Characteristic-Free Blackbox Coefficient Extraction):**
Over **any** field `F` (arbitrary characteristic) with `d + 1` distinct points
`α : Fin (d + 1) → F`, for every `n`-variate polynomial `f` of total degree at most `d` and every
monomial `e` with `monoDeg e ≤ d`, `extractCoeffBlackbox` recovers `f.coeff e` exactly using at
most `(d + 1) * coneSize e` blackbox evaluations. -/
theorem lemma4_extractCoeffBlackbox_eq_coeff {F : Type*} [Field F] {n d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (e : Fin n →₀ Nat) (he : monoDeg e ≤ d)
    (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ d) :
    extractCoeffBlackbox α e he (fun x => MvPolynomial.eval x f) = f.coeff e := by
  classical
  -- Step 1: evaluate inner weighted sum on a single monomial `μ`.
  have hmono_eval : ∀ (q : Fin (d + 1)) (σ : ConeGridIndex e) (μ : Fin n →₀ Nat),
      (∏ i : Fin n, (coneQueryPoint α e he q σ i) ^ (μ i)) =
        (α q) ^ (monoDeg μ) *
          ∏ i : Fin n, (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) ^ (μ i) := by
    intro q σ μ
    unfold coneQueryPoint monoDeg
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hinner_mono : ∀ (μ : Fin n →₀ Nat),
      (∑ σ : ConeGridIndex e,
        (∏ i : Fin n, vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
          ∏ i : Fin n, (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) ^ (μ i)) =
      ∏ i : Fin n, ∑ j : Fin (e i + 1),
        vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) j *
          (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) j) ^ (μ i) := by
    intro μ
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i j =>
      vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) j *
        (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) j) ^ (μ i)).symm
  -- Step 2: expand `MvPolynomial.eval` over `f.support` and swap summations.
  have hstep : extractCoeffBlackbox α e he (fun x => MvPolynomial.eval x f) =
      ∑ μ ∈ f.support, f.coeff μ *
        ((∑ q : Fin (d + 1), lagrangeCoeffWeight α q (monoDeg e) * (α q) ^ (monoDeg μ)) *
          ∏ i : Fin n, ∑ j : Fin (e i + 1),
            vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) j *
              (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) j) ^ (μ i)) := by
    unfold extractCoeffBlackbox
    have hq_exp : ∀ q : Fin (d + 1),
        (∑ σ : ConeGridIndex e,
          (∏ i : Fin n, vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
            MvPolynomial.eval (coneQueryPoint α e he q σ) f) =
        ∑ μ ∈ f.support, f.coeff μ * (α q) ^ (monoDeg μ) *
          ∏ i : Fin n, ∑ j : Fin (e i + 1),
            vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) j *
              (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) j) ^ (μ i) := by
      intro q
      have hev : ∀ σ : ConeGridIndex e,
          MvPolynomial.eval (coneQueryPoint α e he q σ) f =
            ∑ μ ∈ f.support, f.coeff μ * (α q) ^ (monoDeg μ) *
              ∏ i : Fin n,
                (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) ^ (μ i) := by
        intro σ
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hmono_eval q σ μ]
        ring
      simp_rw [hev, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hrearr :
          (∑ σ : ConeGridIndex e,
            (∏ i : Fin n, vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
              (f.coeff μ * (α q) ^ monoDeg μ *
                ∏ i : Fin n,
                  (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) ^ (μ i))) =
          f.coeff μ * (α q) ^ monoDeg μ *
            (∑ σ : ConeGridIndex e,
              (∏ i : Fin n,
                vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) *
                ∏ i : Fin n,
                  (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) (σ i)) ^ (μ i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hrearr, hinner_mono μ]
    simp_rw [hq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hstep]
  -- Step 3: every term `μ ≠ e` in `f.support` vanishes; `μ = e` gives `f.coeff e`.
  have hterm_val : ∀ μ ∈ f.support,
      f.coeff μ *
        ((∑ q : Fin (d + 1), lagrangeCoeffWeight α q (monoDeg e) * (α q) ^ (monoDeg μ)) *
          ∏ i : Fin n, ∑ j : Fin (e i + 1),
            vandermondeTopWeight α (e i) ((coord_le_monoDeg e i).trans he) j *
              (prefixPoints α (e i) ((coord_le_monoDeg e i).trans he) j) ^ (μ i)) =
      if μ = e then f.coeff e else 0 := by
    intro μ hμ
    have hμdeg : monoDeg μ ≤ d := (monoDeg_le_totalDegree_of_mem_support hμ).trans hf
    rw [sum_lagrangeCoeffWeight_mul_pow hα (monoDeg e) hμdeg]
    by_cases hEq : μ = e
    · subst hEq
      have hprod1 : (∏ i : Fin n, ∑ j : Fin (μ i + 1),
          vandermondeTopWeight α (μ i) ((coord_le_monoDeg μ i).trans he) j *
            (prefixPoints α (μ i) ((coord_le_monoDeg μ i).trans he) j) ^ (μ i)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [sum_vandermondeTopWeight_mul_pow hα (μ i) ((coord_le_monoDeg μ i).trans he) le_rfl]
        simp
      simp [hprod1]
    · simp only [hEq, ite_false]
      by_cases hle : e ≤ μ
      · have hlt : monoDeg e < monoDeg μ := monoDeg_lt_of_lt (lt_of_le_of_ne hle (Ne.symm hEq))
        have hne_deg : monoDeg μ ≠ monoDeg e := ne_of_gt hlt
        simp [hne_deg]
      · have hex : ∃ i : Fin n, μ i < e i := by
          by_contra hall
          push Not at hall
          exact hle hall
        obtain ⟨i, hi⟩ := hex
        have hprod0 : (∏ k : Fin n, ∑ j : Fin (e k + 1),
            vandermondeTopWeight α (e k) ((coord_le_monoDeg e k).trans he) j *
              (prefixPoints α (e k) ((coord_le_monoDeg e k).trans he) j) ^ (μ k)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [sum_vandermondeTopWeight_mul_pow hα (e i) ((coord_le_monoDeg e i).trans he)
            (le_of_lt hi)]
          simp [ne_of_lt hi]
        simp [hprod0]
  rw [Finset.sum_congr rfl hterm_val]
  by_cases hem : e ∈ f.support
  · rw [Finset.sum_ite_eq' f.support e (fun _ => f.coeff e)]
    simp [hem]
  · rw [Finset.sum_ite_eq' f.support e (fun _ => f.coeff e)]
    simp [hem, MvPolynomial.notMem_support_iff.mp hem]

/-- Corollary of `Lemma 4`: if `f.coeff e ≠ 0` (`f.totalDegree ≤ d`, `monoDeg e ≤ d`), then
`f` evaluates to a nonzero value at some point in `coneExtractionQuerySet α e he`. -/
theorem exists_query_eval_ne_zero_of_coeff_ne_zero {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    {e : Fin n →₀ Nat} (he : monoDeg e ≤ d)
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) (hce : f.coeff e ≠ 0) :
    ∃ x ∈ coneExtractionQuerySet α e he, MvPolynomial.eval x f ≠ 0 := by
  by_contra hall
  push Not at hall
  have hz := extractCoeffBlackbox_eq_zero_of_vanishes α e he (fun x => MvPolynomial.eval x f) hall
  rw [lemma4_extractCoeffBlackbox_eq_coeff hα e he f hf] at hz
  exact hce hz

end BlackboxExtraction

/-! ## Section 3: Low-Cone Monomial Counting & `[FGS18-E1]` Repairs (`Lemma 5`) -/

section LowConeCounting

/-- The finite set of all `n`-variate monomials `e` with `coneSize e ≤ k`. -/
noncomputable def allLowConeMonomials (n k : Nat) : Finset (Fin n →₀ Nat) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range k).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun e => coneSize e ≤ k)

/-- Membership in `allLowConeMonomials n k` holds iff `coneSize e ≤ k`. -/
theorem mem_allLowConeMonomials_iff {n k : Nat} {e : Fin n →₀ Nat} :
    e ∈ allLowConeMonomials n k ↔ coneSize e ≤ k := by
  unfold allLowConeMonomials
  simp only [Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.toEmbedding_apply, and_iff_right_iff_imp]
  intro hk
  refine ⟨fun i => e i, fun i => ?_, ?_⟩
  · dsimp only
    have h := coord_add_one_le_coneSize e i
    omega
  · ext i
    simp [Finsupp.equivFunOnFinite]

/-- At `k = 0`, `allLowConeMonomials n 0` is empty. -/
@[simp] theorem allLowConeMonomials_zero (n : Nat) : allLowConeMonomials n 0 = ∅ := by
  ext e
  simp only [mem_allLowConeMonomials_iff, Finset.notMem_empty, iff_false]
  have := coneSize_pos e
  omega

/-- The finite set of all `n`-variate monomials `e` with exact support `S` and `coneSize e ≤ k`. -/
noncomputable def fixedSupportLowCone (n k : Nat) (S : Finset (Fin n)) : Finset (Fin n →₀ Nat) :=
  (allLowConeMonomials n k).filter (fun e => e.support = S)

/-- Membership characterization of `fixedSupportLowCone n k S`. -/
theorem mem_fixedSupportLowCone_iff {n k : Nat} {S : Finset (Fin n)} {e : Fin n →₀ Nat} :
    e ∈ fixedSupportLowCone n k S ↔ coneSize e ≤ k ∧ e.support = S := by
  simp [fixedSupportLowCone, mem_allLowConeMonomials_iff]

/-- Base case `S = ∅`: for `k ≥ 1`, `fixedSupportLowCone n k ∅ = {0}` has cardinality `1`
(and `0` at `k = 0`). -/
theorem card_fixedSupportLowCone_empty (n k : Nat) :
    (fixedSupportLowCone n k ∅).card = if 1 ≤ k then 1 else 0 := by
  split_ifs with hk
  · have heq : fixedSupportLowCone n k ∅ = {0} := by
      ext e
      simp only [mem_fixedSupportLowCone_iff, Finset.mem_singleton, Finsupp.support_eq_empty]
      constructor
      · exact And.right
      · rintro rfl
        exact ⟨by simpa using hk, rfl⟩
    rw [heq, Finset.card_singleton]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [fixedSupportLowCone]

/-- Exact disjoint-sum recurrence for `fixedSupportLowCone`: adding coordinate `x ∉ S` partitions
by `i = e x + 1 ∈ {2, …, k}` with residual cone-size at most `k / i`. -/
theorem card_fixedSupportLowCone_insert {n k : Nat} {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) :
    (fixedSupportLowCone n k (insert x S)).card =
      ∑ i ∈ Finset.Icc 2 k, (fixedSupportLowCone n (k / i) S).card := by
  classical
  let fiber (i : Nat) : Finset (Fin n →₀ Nat) :=
    (fixedSupportLowCone n (k / i) S).image (fun e => e + Finsupp.single x (i - 1))
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 k : Set Nat) fiber := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    rcases Finset.mem_image.mp hmi with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hmj with ⟨e₂, he₂, heq⟩
    have hsupp1 : x ∉ e₁.support := by
      rw [(mem_fixedSupportLowCone_iff.mp he₁).2]; exact hx
    have hsupp2 : x ∉ e₂.support := by
      rw [(mem_fixedSupportLowCone_iff.mp he₂).2]; exact hx
    have he1x : e₁ x = 0 := Finsupp.notMem_support_iff.mp hsupp1
    have he2x : e₂ x = 0 := Finsupp.notMem_support_iff.mp hsupp2
    have hval := congrArg (fun f : Fin n →₀ Nat => f x) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, he1x, he2x, zero_add] at hval
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    exact hij (by omega)
  have hcard_fiber : ∀ i ∈ Finset.Icc 2 k, (fiber i).card = (fixedSupportLowCone n (k / i) S).card := by
    intro i _
    refine Finset.card_image_of_injective _ fun e₁ e₂ heq => ?_
    exact add_right_cancel heq
  have hunion : fixedSupportLowCone n k (insert x S) = (Finset.Icc 2 k).biUnion fiber := by
    ext e
    simp only [mem_fixedSupportLowCone_iff, Finset.mem_biUnion, Finset.mem_Icc, fiber,
      Finset.mem_image]
    constructor
    · rintro ⟨hcone, hsupp⟩
      have hx_mem : x ∈ e.support := by rw [hsupp]; exact Finset.mem_insert_self x S
      have hex_pos : 1 ≤ e x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx_mem)
      let i := e x + 1
      have hi2 : 2 ≤ i := by omega
      have hik : i ≤ k := (coord_add_one_le_coneSize e x).trans hcone
      let e' : Fin n →₀ Nat := e.erase x
      have he'_add : e' + Finsupp.single x (i - 1) = e := by
        ext j
        by_cases hj : j = x
        · subst hj
          simp [e', i, Finsupp.erase_same]
        · simp [e', Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj]
      have he'_supp : e'.support = S := by
        rw [Finsupp.support_erase, hsupp, Finset.erase_insert hx]
      have hcone_mul : i * coneSize e' = coneSize e := by
        unfold coneSize
        rw [← Finset.mul_prod_erase Finset.univ (fun j => e j + 1) (Finset.mem_univ x),
          ← Finset.mul_prod_erase Finset.univ (fun j => e' j + 1) (Finset.mem_univ x)]
        have he'x : e' x = 0 := Finsupp.erase_same
        rw [he'x, zero_add, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ x := (Finset.mem_erase.mp hj).1
        simp [e', Finsupp.erase_ne hne]
      have he'_cone : coneSize e' ≤ k / i := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm, hcone_mul]
        exact hcone
      exact ⟨i, ⟨hi2, hik⟩, e', ⟨he'_cone, he'_supp⟩, he'_add⟩
    · rintro ⟨i, ⟨hi2, hik⟩, e', ⟨he'_cone, he'_supp⟩, rfl⟩
      have hni : x ∉ e'.support := by rw [he'_supp]; exact hx
      have he'x : e' x = 0 := Finsupp.notMem_support_iff.mp hni
      have hsupp : (e' + Finsupp.single x (i - 1)).support = insert x S := by
        ext j
        by_cases hj : j = x
        · subst hj
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, he'x, zero_add,
            Finsupp.single_eq_same, Finset.mem_insert, true_or, iff_true]
          omega
        · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hj,
            add_zero, Finset.mem_insert, hj, false_or]
          rw [← Finsupp.mem_support_iff, he'_supp]
      have hcone : coneSize (e' + Finsupp.single x (i - 1)) = i * coneSize e' := by
        unfold coneSize
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (e' + Finsupp.single x (i - 1)) j + 1)
            (Finset.mem_univ x),
          ← Finset.mul_prod_erase Finset.univ (fun j => e' j + 1) (Finset.mem_univ x)]
        simp only [Finsupp.add_apply, he'x, zero_add, Finsupp.single_eq_same, one_mul]
        have him1 : i - 1 + 1 = i := by omega
        rw [him1]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ x := (Finset.mem_erase.mp hj).1
        simp [Finsupp.single_eq_of_ne hne]
      refine ⟨?_, hsupp⟩
      rw [hcone]
      exact (Nat.mul_le_mul_left i he'_cone).trans (Nat.mul_div_le k i)
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl hcard_fiber

/-- Elementary telescoping inequality `∑_{i=2}^k (k / i)^2 < k^2` for `k ≥ 2`, proved in exact
rational arithmetic. -/
theorem sum_div_sq_lt_sq {k : Nat} (hk : 2 ≤ k) :
    (∑ i ∈ Finset.Icc 2 k, (k / i) ^ 2) < k ^ 2 := by
  have hrat : ((∑ i ∈ Finset.Icc 2 k, (k / i) ^ 2 : Nat) : ℚ) < ((k ^ 2 : Nat) : ℚ) := by
    rw [Nat.cast_sum]
    have hstep : ∀ i ∈ Finset.Icc 2 k,
        (((k / i) ^ 2 : Nat) : ℚ) ≤
          (k : ℚ) ^ 2 * ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ)) := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
      have him1pos : (0 : ℚ) < ((i - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < i - 1)
      have hdiv : ((k / i : Nat) : ℚ) ≤ (k : ℚ) / (i : ℚ) := by
        rw [le_div_iff₀ hipos]
        exact_mod_cast (Nat.div_mul_le_self k i)
      have hsq : (((k / i) ^ 2 : Nat) : ℚ) ≤ ((k : ℚ) / (i : ℚ)) ^ 2 := by
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
      have hdiff : (1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ) =
          1 / (((i - 1 : Nat) : ℚ) * (i : ℚ)) := by
        have hcast : ((i - 1 : Nat) : ℚ) + 1 = (i : ℚ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
        field_simp
        linarith
      have hden : (1 : ℚ) / ((i : ℚ) ^ 2) ≤ 1 / (((i - 1 : Nat) : ℚ) * (i : ℚ)) := by
        have hle : ((i - 1 : Nat) : ℚ) * (i : ℚ) ≤ (i : ℚ) ^ 2 := by
          have h1 : ((i - 1 : Nat) : ℚ) ≤ (i : ℚ) := by exact_mod_cast Nat.sub_le i 1
          nlinarith
        exact one_div_le_one_div_of_le (mul_pos him1pos hipos) hle
      calc (((k / i) ^ 2 : Nat) : ℚ)
          ≤ ((k : ℚ) / (i : ℚ)) ^ 2 := hsq
        _ = (k : ℚ) ^ 2 * (1 / ((i : ℚ) ^ 2)) := by ring
        _ ≤ (k : ℚ) ^ 2 * (1 / (((i - 1 : Nat) : ℚ) * (i : ℚ))) :=
            mul_le_mul_of_nonneg_left hden (sq_nonneg _)
        _ = (k : ℚ) ^ 2 * ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ)) := by rw [hdiff]
    have htele :
        (∑ i ∈ Finset.Icc 2 k, ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ))) =
          1 - (1 : ℚ) / (k : ℚ) := by
      have hgen : ∀ m : Nat, 1 ≤ m →
          (∑ i ∈ Finset.Icc 2 m, ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ))) =
            1 - (1 : ℚ) / (m : ℚ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            by_cases hm1 : m = 0
            · subst hm1; simp
            · have hm_ge : 1 ≤ m := by omega
              have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hni : m + 1 ∉ Finset.Icc 2 m := by simp
              rw [hIcc, Finset.sum_insert hni, ih hm_ge]
              simp only [Nat.add_sub_cancel]
              ring
      exact hgen k (by omega)
    have hsum_le :
        (∑ i ∈ Finset.Icc 2 k, (((k / i) ^ 2 : Nat) : ℚ)) ≤
          (k : ℚ) ^ 2 * (1 - (1 : ℚ) / (k : ℚ)) := by
      calc (∑ i ∈ Finset.Icc 2 k, (((k / i) ^ 2 : Nat) : ℚ))
          ≤ ∑ i ∈ Finset.Icc 2 k,
              (k : ℚ) ^ 2 * ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ)) :=
            Finset.sum_le_sum hstep
        _ = (k : ℚ) ^ 2 *
              ∑ i ∈ Finset.Icc 2 k, ((1 : ℚ) / ((i - 1 : Nat) : ℚ) - (1 : ℚ) / (i : ℚ)) := by
            rw [← Finset.mul_sum]
        _ = (k : ℚ) ^ 2 * (1 - (1 : ℚ) / (k : ℚ)) := by rw [htele]
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    have hstrict : (k : ℚ) ^ 2 * (1 - (1 : ℚ) / (k : ℚ)) < ((k ^ 2 : Nat) : ℚ) := by
      push_cast
      have h1 : (k : ℚ) ^ 2 * (1 - 1 / (k : ℚ)) = (k : ℚ) ^ 2 - (k : ℚ) := by
        field_simp
      linarith
    exact lt_of_le_of_lt hsum_le hstrict
  exact_mod_cast hrat

/-- **`[FGS18-E1a]` Repaired Weak Inductive Bound (`Lemma 5`):**
For EVERY support set `S : Finset (Fin n)` and every `k : Nat`,
`(fixedSupportLowCone n k S).card ≤ k ^ 2`. (Inducting with `≤` fixes the `T(1, 0) = 1 < 1`
base-case failure of the printed strict invariant.) -/
theorem card_fixedSupportLowCone_le_sq (n : Nat) (S : Finset (Fin n)) :
    ∀ k : Nat, (fixedSupportLowCone n k S).card ≤ k ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro k
      rw [card_fixedSupportLowCone_empty]
      split_ifs with hk
      · nlinarith
      · exact Nat.zero_le _
  | insert x s hx ih =>
      intro k
      rw [card_fixedSupportLowCone_insert hx]
      by_cases hk : 2 ≤ k
      · calc (∑ i ∈ Finset.Icc 2 k, (fixedSupportLowCone n (k / i) s).card)
            ≤ ∑ i ∈ Finset.Icc 2 k, (k / i) ^ 2 := Finset.sum_le_sum fun i _ => ih (k / i)
          _ ≤ k ^ 2 := le_of_lt (sum_div_sq_lt_sq hk)
      · have hemp : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        exact Nat.zero_le _

/-- Strict inequality `(fixedSupportLowCone n k S).card < k ^ 2` holds whenever `S` is nonempty
and `1 ≤ k`. -/
theorem card_fixedSupportLowCone_lt_sq {n k : Nat} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hk : 1 ≤ k) :
    (fixedSupportLowCone n k S).card < k ^ 2 := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hS_eq : S = insert x (S.erase x) := (Finset.insert_erase hx).symm
  rw [hS_eq, card_fixedSupportLowCone_insert (Finset.notMem_erase x S)]
  by_cases hk2 : 2 ≤ k
  · calc (∑ i ∈ Finset.Icc 2 k, (fixedSupportLowCone n (k / i) (S.erase x)).card)
        ≤ ∑ i ∈ Finset.Icc 2 k, (k / i) ^ 2 :=
          Finset.sum_le_sum fun i _ => card_fixedSupportLowCone_le_sq n (S.erase x) (k / i)
      _ < k ^ 2 := sum_div_sq_lt_sq hk2
  · have hemp : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    nlinarith

/-- Elementary binomial tail bound (`Jukna, Ch. 1`): for all `1 ≤ m ≤ n`,
`∑_{j=0}^m C(n, j) ≤ (3 n / m)^m`. -/
theorem sum_choose_le_three_mul_div_pow {n m : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((∑ j ∈ Finset.range (m + 1), Nat.choose n j : Nat) : ℚ) ≤
      ((3 * n : ℚ) / (m : ℚ)) ^ m := by
  have hreal :
      ((∑ j ∈ Finset.range (m + 1), Nat.choose n j : Nat) : ℝ) ≤
        ((3 * n : ℝ) / (m : ℝ)) ^ m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let x : ℝ := (m : ℝ) / (n : ℝ)
    have hx_pos : 0 < x := div_pos hm_pos hn_pos
    have hx_le1 : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hmn)
    have hmul : ((∑ j ∈ Finset.range (m + 1), Nat.choose n j : Nat) : ℝ) * x ^ m ≤
        (x + 1) ^ n := by
      rw [Nat.cast_sum, Finset.sum_mul, add_pow]
      have hle_partial :
          (∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) * x ^ m) ≤
            ∑ j ∈ Finset.range (m + 1), x ^ j * 1 ^ (n - j) * (Nat.choose n j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : x ^ m ≤ x ^ j := pow_le_pow_of_le_one (le_of_lt hx_pos) hx_le1 hjm
        rw [one_pow, mul_one, mul_comm (x ^ j)]
        exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ hmn)
      exact hle_partial.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun j _ _ => by positivity)
    have hexp_bound : (x + 1) ^ n ≤ (3 : ℝ) ^ m := by
      have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
      have h2 : (x + 1) ^ n ≤ (Real.exp x) ^ n :=
        pow_le_pow_left₀ (by linarith) h1 n
      have h3 : (Real.exp x) ^ n = Real.exp (m : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp only [x]
        field_simp
      have h4 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
        rw [← Real.exp_nat_mul, mul_one]
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h5 : (Real.exp 1) ^ m ≤ (3 : ℝ) ^ m :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 m
      exact h2.trans (h3 ▸ h4 ▸ h5)
    have hxm_pos : 0 < x ^ m := pow_pos hx_pos m
    have hfinal : ((∑ j ∈ Finset.range (m + 1), Nat.choose n j : Nat) : ℝ) ≤
        (3 : ℝ) ^ m / x ^ m :=
      (le_div_iff₀ hxm_pos).mpr (hmul.trans hexp_bound)
    have hrewrite : (3 : ℝ) ^ m / x ^ m = ((3 * (n : ℝ)) / (m : ℝ)) ^ m := by
      rw [← div_pow]
      congr 1
      simp only [x]
      field_simp
    exact hfinal.trans (le_of_eq hrewrite)
  rw [← Rat.cast_le (K := ℝ), Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast]
  exact hreal

/-- **`[FGS18-E1b]` Repaired Support-Set Count Bound:**
Caps the support size at `m := min n (Nat.log 2 k)` with an explicit `m = 0 ↦ 1` branch, fixing
both division by `0` at `k = 1` and the `ℓ > n` falsification. -/
def supportCountBound (n k : Nat) : ℚ :=
  let m := min n (Nat.log 2 k)
  if m = 0 then 1 else ((3 * n : ℚ) / (m : ℚ)) ^ m

/-- Exact number of subsets of `Fin n` of cardinality at most `m` is `∑_{j=0}^m C(n, j)`. -/
theorem card_subsets_le (n m : Nat) :
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ m)).card =
      ∑ j ∈ Finset.range (m + 1), Nat.choose n j := by
  classical
  have hpart :
      (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ m) =
        (Finset.range (m + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, hcard⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Repaired support-set upper bound: the number of subsets of `Fin n` of size at most
`min n (Nat.log 2 k)` is at most `supportCountBound n k`. -/
theorem card_lowConeSupports_le_supportCountBound (n k : Nat) :
    (((Finset.univ : Finset (Fin n)).powerset.filter
        (fun S => S.card ≤ min n (Nat.log 2 k))).card : ℚ) ≤
      supportCountBound n k := by
  rw [card_subsets_le]
  unfold supportCountBound
  dsimp only
  split_ifs with hm
  · rw [hm]
    simp
  · exact sum_choose_le_three_mul_div_pow (Nat.pos_of_ne_zero hm) (min_le_left n _)

/-- **Lemma 5 (Forbes–Ghosh–Saxena 2018, Repaired Low-Cone Monomial Counting `[FGS18-E1]`):**
For ALL `n, k : Nat`, the number of `n`-variate monomials with cone-size at most `k` satisfies
`|{e : Fin n →₀ Nat | coneSize e ≤ k}| ≤ supportCountBound n k * k^2`. -/
theorem lemma5_card_allLowConeMonomials_le (n k : Nat) :
    ((allLowConeMonomials n k).card : ℚ) ≤ supportCountBound n k * (k : ℚ) ^ 2 := by
  classical
  let supports : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ min n (Nat.log 2 k))
  have hpart : allLowConeMonomials n k = supports.biUnion (fun S => fixedSupportLowCone n k S) := by
    ext e
    simp only [mem_allLowConeMonomials_iff, Finset.mem_biUnion, mem_fixedSupportLowCone_iff,
      supports, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro hk
      exact ⟨e.support, support_card_le_min_n_log2 hk, hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩
      exact hk
  have hdisj : Set.PairwiseDisjoint (supports : Set (Finset (Fin n)))
      (fun S => fixedSupportLowCone n k S) := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((mem_fixedSupportLowCone_iff.mp he1).2.symm.trans
      (mem_fixedSupportLowCone_iff.mp he2).2)
  have hnat : (allLowConeMonomials n k).card ≤ supports.card * k ^ 2 := by
    rw [hpart, Finset.card_biUnion hdisj]
    calc (∑ S ∈ supports, (fixedSupportLowCone n k S).card)
        ≤ ∑ _S ∈ supports, k ^ 2 := Finset.sum_le_sum fun S _ => card_fixedSupportLowCone_le_sq n S k
      _ = supports.card * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hq : ((allLowConeMonomials n k).card : ℚ) ≤ (supports.card : ℚ) * (k : ℚ) ^ 2 := by
    exact_mod_cast hnat
  exact hq.trans (mul_le_mul_of_nonneg_right (card_lowConeSupports_le_supportCountBound n k)
    (sq_nonneg _))

/-- **Log-Variate Polynomial Ceiling (`Lemma 5` specialization):**
Whenever `1 ≤ c`, `2 ≤ k`, and `n ≤ c * Nat.log 2 k`, the number of `n`-variate monomials of
cone-size at most `k` is bounded polynomially in `k`:
`|(allLowConeMonomials n k)| ≤ (3 * c) ^ (Nat.log 2 k) * k^2 ≤ k ^ (Nat.clog 2 (3 * c) + 2)`. -/
theorem card_allLowConeMonomials_logVariate_le {n k c : Nat}
    (hc : 1 ≤ c) (hk : 2 ≤ k) (hn : n ≤ c * Nat.log 2 k) :
    (allLowConeMonomials n k).card ≤ (3 * c) ^ (Nat.log 2 k) * k ^ 2 ∧
    (allLowConeMonomials n k).card ≤ k ^ (Nat.clog 2 (3 * c) + 2) := by
  have hlog_pos : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by simpa using hk)
  have hsup : supportCountBound n k ≤ ((3 * c) ^ (Nat.log 2 k) : ℚ) := by
    unfold supportCountBound
    dsimp only
    split_ifs with hm
    · have h1 : (1 : Nat) ≤ (3 * c) ^ (Nat.log 2 k) := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast h1
    · set m := min n (Nat.log 2 k)
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hm_le_log : m ≤ Nat.log 2 k := min_le_right n _
      have hbase : ((3 * n : ℚ) / (m : ℚ)) ≤ (3 * c : ℚ) := by
        rw [div_le_iff₀ hm_pos]
        by_cases hnl : n ≤ Nat.log 2 k
        · have hmn : m = n := min_eq_left hnl
          rw [hmn]
          have h1 : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
          nlinarith
        · have hml : m = Nat.log 2 k := min_eq_right (le_of_not_ge hnl)
          rw [hml]
          have hnq : (n : ℚ) ≤ (c : ℚ) * (Nat.log 2 k : ℚ) := by exact_mod_cast hn
          linarith
      have h3c_ge1 : (1 : ℚ) ≤ (3 * c : ℚ) := by exact_mod_cast (by omega : 1 ≤ 3 * c)
      calc ((3 * n : ℚ) / (m : ℚ)) ^ m
          ≤ (3 * c : ℚ) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ ≤ (3 * c : ℚ) ^ (Nat.log 2 k) := pow_le_pow_right₀ h3c_ge1 hm_le_log
  have h1q : ((allLowConeMonomials n k).card : ℚ) ≤
      (((3 * c) ^ (Nat.log 2 k) * k ^ 2 : Nat) : ℚ) := by
    have hmain := lemma5_card_allLowConeMonomials_le n k
    have hmul := mul_le_mul_of_nonneg_right hsup (sq_nonneg (k : ℚ))
    have hcast : ((3 * c : ℚ) ^ (Nat.log 2 k)) * (k : ℚ) ^ 2 =
        (((3 * c) ^ (Nat.log 2 k) * k ^ 2 : Nat) : ℚ) := by push_cast; ring
    exact (hmain.trans hmul).trans (le_of_eq hcast)
  have h1 : (allLowConeMonomials n k).card ≤ (3 * c) ^ (Nat.log 2 k) * k ^ 2 := by
    exact_mod_cast h1q
  have h2pow : 3 * c ≤ 2 ^ Nat.clog 2 (3 * c) := Nat.le_pow_clog (by decide) (3 * c)
  have hlogk : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hpoly : (3 * c) ^ (Nat.log 2 k) ≤ k ^ Nat.clog 2 (3 * c) := by
    calc (3 * c) ^ (Nat.log 2 k)
        ≤ (2 ^ Nat.clog 2 (3 * c)) ^ (Nat.log 2 k) := Nat.pow_le_pow_left h2pow _
      _ = (2 ^ Nat.log 2 k) ^ Nat.clog 2 (3 * c) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ k ^ Nat.clog 2 (3 * c) := Nat.pow_le_pow_left hlogk _
  have h2 : (allLowConeMonomials n k).card ≤ k ^ (Nat.clog 2 (3 * c) + 2) := by
    calc (allLowConeMonomials n k).card
        ≤ (3 * c) ^ (Nat.log 2 k) * k ^ 2 := h1
      _ ≤ k ^ Nat.clog 2 (3 * c) * k ^ 2 := Nat.mul_le_mul_right _ hpoly
      _ = k ^ (Nat.clog 2 (3 * c) + 2) := (pow_add k _ 2).symm
  exact ⟨h1, h2⟩

end LowConeCounting

/-! ## Section 4: Computable `GF8` Field, `Lemma 4` Char-2 Witness, & `[FGS18-E1, E4]` Sharpness -/

section ConcreteWitnesses

/-- Concrete computable 8-element field `GF8 ≅ 𝔽_2[α] / (α^3 + α + 1)` of characteristic `2`,
represented as triples `(c₀, c₁, c₂) : Fin 2 × Fin 2 × Fin 2` for `c₀ + c₁ α + c₂ α²`. -/
@[ext]
structure GF8 where
  -- Constant coefficient `c₀ ∈ 𝔽_2`.
  c0 : ZMod 2
  -- Linear coefficient `c₁ ∈ 𝔽_2`.
  c1 : ZMod 2
  -- Quadratic coefficient `c₂ ∈ 𝔽_2`.
  c2 : ZMod 2
deriving DecidableEq

/-- Equivalence between `GF8` and `ZMod 2 × ZMod 2 × ZMod 2`. -/
def GF8.equivProd : GF8 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x.c0, x.c1, x.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `GF8` with exact cardinality `8`. -/
instance : Fintype GF8 := Fintype.ofEquiv _ GF8.equivProd.symm

/-- `Fintype.card GF8 = 8`. -/
theorem card_gf8 : Fintype.card GF8 = 8 := by decide

/-- Zero element of `GF8`. -/
def GF8.zero : GF8 := ⟨0, 0, 0⟩

/-- Multiplicative identity `1` of `GF8`. -/
def GF8.one : GF8 := ⟨1, 0, 0⟩

/-- Primitive generator `α` of `GF8` satisfying `α^3 = α + 1`. -/
def GF8.alpha : GF8 := ⟨0, 1, 0⟩

/-- Addition in `GF8` (coordinatewise mod 2). -/
def GF8.add (x y : GF8) : GF8 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

/-- Multiplication in `GF8` modulo `α^3 + α + 1 = 0` (`α^3 = α + 1`, `α^4 = α^2 + α`). -/
def GF8.mul (x y : GF8) : GF8 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c1 * y.c2 + x.c2 * y.c1
  let p4 := x.c2 * y.c2
  ⟨p0 + p3, p1 + p3 + p4, p2 + p4⟩

/-- Exact multiplicative inverse in `GF8` (`x⁻¹ = x^6` since `|GF8×| = 7`, with `0⁻¹ = 0`). -/
def GF8.inv (x : GF8) : GF8 :=
  let x2 := GF8.mul x x
  let x4 := GF8.mul x2 x2
  GF8.mul x2 x4

/-- Natural-number scalar embedding into `GF8` (`n ↦ (n mod 2) · 1`). -/
def GF8.natCast (n : Nat) : GF8 := ⟨(n : ZMod 2), 0, 0⟩

/-- Integer scalar embedding into `GF8`. -/
def GF8.intCast (z : Int) : GF8 := ⟨(z : ZMod 2), 0, 0⟩

instance : Zero GF8 := ⟨GF8.zero⟩
instance : One GF8 := ⟨GF8.one⟩
instance : Add GF8 := ⟨GF8.add⟩
instance : Neg GF8 := ⟨id⟩
instance : Sub GF8 := ⟨GF8.add⟩
instance : Mul GF8 := ⟨GF8.mul⟩
instance : Inv GF8 := ⟨GF8.inv⟩

private theorem gf8_add_assoc (a b c : GF8) :
    GF8.add (GF8.add a b) c = GF8.add a (GF8.add b c) := by
  ext <;> dsimp only [GF8.add] <;> ring

private theorem gf8_zero_add (a : GF8) : GF8.add GF8.zero a = a := by
  ext <;> dsimp only [GF8.add, GF8.zero] <;> ring

private theorem gf8_add_zero (a : GF8) : GF8.add a GF8.zero = a := by
  ext <;> dsimp only [GF8.add, GF8.zero] <;> ring

private theorem gf8_neg_add_cancel (a : GF8) : GF8.add a a = GF8.zero := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  ext <;> dsimp only [GF8.add, GF8.zero] <;> exact h2 _

private theorem gf8_add_comm (a b : GF8) : GF8.add a b = GF8.add b a := by
  ext <;> dsimp only [GF8.add] <;> ring

private theorem gf8_left_distrib (a b c : GF8) :
    GF8.mul a (GF8.add b c) = GF8.add (GF8.mul a b) (GF8.mul a c) := by
  ext <;> dsimp only [GF8.add, GF8.mul] <;> ring

private theorem gf8_right_distrib (a b c : GF8) :
    GF8.mul (GF8.add a b) c = GF8.add (GF8.mul a c) (GF8.mul b c) := by
  ext <;> dsimp only [GF8.add, GF8.mul] <;> ring

private theorem gf8_zero_mul (a : GF8) : GF8.mul GF8.zero a = GF8.zero := by
  ext <;> dsimp only [GF8.mul, GF8.zero] <;> ring

private theorem gf8_mul_zero (a : GF8) : GF8.mul a GF8.zero = GF8.zero := by
  ext <;> dsimp only [GF8.mul, GF8.zero] <;> ring

private theorem gf8_mul_assoc (a b c : GF8) :
    GF8.mul (GF8.mul a b) c = GF8.mul a (GF8.mul b c) := by
  ext <;> dsimp only [GF8.mul] <;> ring

private theorem gf8_one_mul (a : GF8) : GF8.mul GF8.one a = a := by
  ext <;> dsimp only [GF8.mul, GF8.one] <;> ring

private theorem gf8_mul_one (a : GF8) : GF8.mul a GF8.one = a := by
  ext <;> dsimp only [GF8.mul, GF8.one] <;> ring

private theorem gf8_mul_comm (a b : GF8) : GF8.mul a b = GF8.mul b a := by
  ext <;> dsimp only [GF8.mul] <;> ring

private theorem gf8_natCast_succ (n : Nat) :
    GF8.natCast (n + 1) = GF8.add (GF8.natCast n) GF8.one := by
  ext <;> dsimp only [GF8.natCast, GF8.add, GF8.one] <;> simp

private theorem gf8_intCast_negSucc (n : Nat) :
    GF8.intCast (Int.negSucc n) = GF8.natCast (n + 1) := by
  have h2 : ∀ z : ZMod 2, -z = z := by decide
  ext
  · dsimp only [GF8.intCast, GF8.natCast]
    rw [Int.cast_negSucc, h2]
  · rfl
  · rfl

private theorem gf8_mul_inv_cancel (a : GF8) (ha : a ≠ GF8.zero) :
    GF8.mul a (GF8.inv a) = GF8.one := by
  revert a ha
  decide

/-- Explicit computable `CommRing` instance on `GF8`. -/
instance : CommRing GF8 where
  add := GF8.add
  add_assoc := gf8_add_assoc
  zero := GF8.zero
  zero_add := gf8_zero_add
  add_zero := gf8_add_zero
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := id
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := gf8_neg_add_cancel
  add_comm := gf8_add_comm
  mul := GF8.mul
  left_distrib := gf8_left_distrib
  right_distrib := gf8_right_distrib
  zero_mul := gf8_zero_mul
  mul_zero := gf8_mul_zero
  mul_assoc := gf8_mul_assoc
  one := GF8.one
  one_mul := gf8_one_mul
  mul_one := gf8_mul_one
  mul_comm := gf8_mul_comm
  sub := GF8.add
  sub_eq_add_neg _ _ := rfl
  natCast := GF8.natCast
  natCast_zero := rfl
  natCast_succ := gf8_natCast_succ
  intCast := GF8.intCast
  intCast_ofNat _ := rfl
  intCast_negSucc := gf8_intCast_negSucc

/-- Explicit computable `Field` instance on `GF8` (characteristic `2`, cardinality `8`). -/
instance : Field GF8 :=
  { (inferInstance : CommRing GF8) with
    exists_pair_ne := ⟨GF8.zero, GF8.one, by decide⟩
    inv := GF8.inv
    mul_inv_cancel := gf8_mul_inv_cancel
    inv_zero := rfl
    nnqsmul := _
    qsmul := _ }

/-- `GF8` has characteristic `2`. -/
theorem ringChar_gf8 : ringChar GF8 = 2 := by
  have hchar : CharP GF8 2 := by
    refine ⟨fun n => ?_⟩
    have hnat : (n : GF8) = ⟨(n : ZMod 2), 0, 0⟩ := rfl
    rw [hnat]
    constructor
    · intro h
      have hc0 : (n : ZMod 2) = 0 := congrArg GF8.c0 h
      exact (ZMod.natCast_eq_zero_iff n 2).mp hc0
    · intro hdvd
      have hc0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hdvd
      ext
      · exact hc0
      · rfl
      · rfl
  exact ringChar.eq GF8 2

/-- Enumeration of `4` distinct points `{0, 1, α, α²}` in `GF8` for degree-`3` extraction. -/
def gf8FourPoints : Fin 4 → GF8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => GF8.alpha
  | ⟨3, _⟩ => GF8.mul GF8.alpha GF8.alpha

/-- `gf8FourPoints` is injective. -/
theorem gf8FourPoints_injective : Function.Injective gf8FourPoints := by decide

/-- Computable bivariate degree-`3` test polynomial over `GF8`:
`f(x₀, x₁) = 1 + α·x₀² + (α + 1)·x₀·x₁² + x₀³`. -/
def gf8TestOracle (x : Fin 2 → GF8) : GF8 :=
  1 + GF8.alpha * (x 0) ^ 2 + (GF8.alpha + 1) * (x 0) * (x 1) ^ 2 + (x 0) ^ 3

/-- Formal `MvPolynomial (Fin 2) GF8` corresponding to `gf8TestOracle`. -/
noncomputable def gf8TestPoly : MvPolynomial (Fin 2) GF8 :=
  1 + MvPolynomial.C GF8.alpha * (MvPolynomial.X 0) ^ 2 +
    MvPolynomial.C (GF8.alpha + 1) * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 +
    (MvPolynomial.X 0) ^ 3

/-- `gf8TestOracle` agrees pointwise with `MvPolynomial.eval · gf8TestPoly`. -/
theorem gf8TestOracle_eq_eval (x : Fin 2 → GF8) :
    gf8TestOracle x = MvPolynomial.eval x gf8TestPoly := by
  simp [gf8TestOracle, gf8TestPoly, map_add, map_mul, map_pow]

/-- `gf8TestPoly` has total degree at most `3`. -/
theorem gf8TestPoly_totalDegree_le : gf8TestPoly.totalDegree ≤ 3 := by
  unfold gf8TestPoly
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) GF8).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have h1 : (1 : MvPolynomial (Fin 2) GF8).totalDegree ≤ 3 := by simp
  have h2 : (MvPolynomial.C (σ := Fin 2) GF8.alpha *
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8) ^ 2).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have h3 : (MvPolynomial.C (σ := Fin 2) (GF8.alpha + 1) *
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) GF8) ^ 2).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h3a : (MvPolynomial.C (σ := Fin 2) (GF8.alpha + 1) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact hX0
    have h3b : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) GF8) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    omega
  have h4 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)

/-- **Characteristic-2 `Lemma 4` Verification Witness (`GF8`, `char = 2 ≤ d = 3 < 8`):**
Verifies exact blackbox extraction of `coeff_{x₀ x₁²}(gf8TestPoly) = α + 1 ≠ 0` over `GF8`
even though `ringChar GF8 = 2 ≤ 3 = deg`. -/
theorem lemma4_gf8_char2_witness :
    ringChar GF8 = 2 ∧
    Fintype.card GF8 = 8 ∧
    (let e : Fin 2 →₀ Nat := Finsupp.single 0 1 + Finsupp.single 1 2
     have he : monoDeg e ≤ 3 := by simp [e, monoDeg_add]
     coneSize e = 6 ∧
     (coneExtractionQuerySet gf8FourPoints e he).card ≤ 24 ∧
     extractCoeffBlackbox gf8FourPoints e he gf8TestOracle = GF8.alpha + 1 ∧
     GF8.alpha + 1 ≠ 0) := by
  refine ⟨ringChar_gf8, card_gf8, ?_⟩
  let e : Fin 2 →₀ Nat := Finsupp.single 0 1 + Finsupp.single 1 2
  have he : monoDeg e ≤ 3 := by simp [e, monoDeg_add]
  have hcone : coneSize e = 6 := by
    simp [coneSize, e, Fin.prod_univ_two]
  have hcard : (coneExtractionQuerySet gf8FourPoints e he).card ≤ 24 := by
    have h := card_coneExtractionQuerySet_le gf8FourPoints e he
    rw [hcone] at h
    exact h
  have hextract : extractCoeffBlackbox gf8FourPoints e he gf8TestOracle = GF8.alpha + 1 := by
    have hor : gf8TestOracle = fun x => MvPolynomial.eval x gf8TestPoly :=
      funext gf8TestOracle_eq_eval
    rw [hor, lemma4_extractCoeffBlackbox_eq_coeff gf8FourPoints_injective e he
      gf8TestPoly gf8TestPoly_totalDegree_le]
    have hcoeff : gf8TestPoly.coeff e = GF8.alpha + 1 := by
      have hm0 : (1 : MvPolynomial (Fin 2) GF8).coeff e = 0 := by
        have hne : (0 : Fin 2 →₀ Nat) ≠ e := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
          simp [e] at this
        simp [MvPolynomial.coeff_one, hne]
      have hm1 : (MvPolynomial.C GF8.alpha * (MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8) ^ 2).coeff e = 0 := by
        have hne : Finsupp.single (0 : Fin 2) 2 ≠ e := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
          simp [e] at this
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp [hne]
      have hm2 : (MvPolynomial.C (GF8.alpha + 1) * MvPolynomial.X 0 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) GF8) ^ 2).coeff e = GF8.alpha + 1 := by
        rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        simp [e]
      have hm3 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) GF8) ^ 3).coeff e = 0 := by
        have hne : Finsupp.single (0 : Fin 2) 3 ≠ e := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
          simp [e] at this
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp [hne]
      have hadd : ∀ p q : MvPolynomial (Fin 2) GF8, (p + q).coeff e = p.coeff e + q.coeff e :=
        fun p q => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) e
      change gf8TestPoly.coeff e = GF8.alpha + 1
      unfold gf8TestPoly
      rw [hadd, hadd, hadd]
      rw [hm0, hm1, hm2, hm3]
      ring
    exact hcoeff
  exact ⟨hcone, hcard, hextract, by decide⟩

/-- **`[FGS18-E4a]` `𝔽_3` Sharpness Witness (`|𝔽| > d` Cannot Be Relaxed to `|𝔽| ≥ d`):**
Over `ZMod 3` (`Fintype.card (ZMod 3) = 3 = d`), the degree-3 polynomial `X_0^3 - X_0` is nonzero
(`coeff_{X_0^3} = 1 ≠ 0`), yet evaluates to `0` at every point `x : Fin 1 → ZMod 3`. -/
theorem lemma4_gf3_sharpness :
    Fintype.card (ZMod 3) = 3 ∧
    let f : MvPolynomial (Fin 1) (ZMod 3) := (MvPolynomial.X 0) ^ 3 - MvPolynomial.X 0
    f.totalDegree ≤ 3 ∧
    f.coeff (Finsupp.single 0 3) = 1 ∧
    f ≠ 0 ∧
    ∀ x : Fin 1 → ZMod 3, MvPolynomial.eval x f = 0 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 3)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have hX3 : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 3)) ^ 3).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hX3 (by omega))
  · have hne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 3 := by
      intro h
      have := congrArg (fun g : Fin 1 →₀ Nat => g 0) h
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_X]
    simp [hne]
  · intro hz
    have hne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 3 := by
      intro h
      have := congrArg (fun g : Fin 1 →₀ Nat => g 0) h
      simp at this
    have hc := congrArg (fun p : MvPolynomial (Fin 1) (ZMod 3) => p.coeff (Finsupp.single 0 3)) hz
    rw [MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_X] at hc
    simp [hne] at hc
  · intro x
    simp only [map_sub, map_pow, MvPolynomial.eval_X]
    have h : ∀ a : ZMod 3, a ^ 3 - a = 0 := by decide
    exact h (x 0)

/-- **`[FGS18-E1]` Counterexample Witness:**
Formally certifies both defects in the printed statement of `Lemma 5`:
1. `T(1, ∅) = 1`, falsifying the strict base-case inequality `T(1, 0) < 1^2`;
2. At `(n = 1, k = 16, ℓ = ⌊log₂ 16⌋ = 4 > n)`, `∑_{i=0}^4 C(1, i) = 2 > 81/256 = (3·1/4)^4`,
   and at `(n = 2, k = 128, ℓ = ⌊log₂ 128⌋ = 7 > n)`,
   `∑_{i=0}^7 C(2, i) = 4 > 279936/823543 = (3·2/7)^7`, while the repaired `supportCountBound`
   holds at both points. -/
theorem lemma5_e1_counterexamples :
    ((fixedSupportLowCone 1 1 ∅).card = 1 ∧ ¬ ((fixedSupportLowCone 1 1 ∅).card < 1 ^ 2)) ∧
    (Nat.log 2 16 = 4 ∧
      ((∑ i ∈ Finset.range (4 + 1), Nat.choose 1 i : Nat) : ℚ) = 2 ∧
      (((3 * 1 : ℚ) / 4) ^ 4) = 81 / 256 ∧
      (((3 * 1 : ℚ) / 4) ^ 4) < ((∑ i ∈ Finset.range (4 + 1), Nat.choose 1 i : Nat) : ℚ) ∧
      ((∑ i ∈ Finset.range (min 1 4 + 1), Nat.choose 1 i : Nat) : ℚ) ≤ supportCountBound 1 16) ∧
    (Nat.log 2 128 = 7 ∧
      ((∑ i ∈ Finset.range (7 + 1), Nat.choose 2 i : Nat) : ℚ) = 4 ∧
      (((3 * 2 : ℚ) / 7) ^ 7) = 279936 / 823543 ∧
      (((3 * 2 : ℚ) / 7) ^ 7) < ((∑ i ∈ Finset.range (7 + 1), Nat.choose 2 i : Nat) : ℚ) ∧
      ((∑ i ∈ Finset.range (min 2 7 + 1), Nat.choose 2 i : Nat) : ℚ) ≤
        supportCountBound 2 128) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := card_fixedSupportLowCone_empty 1 1
    simp at h
    exact ⟨h, by omega⟩
  · refine ⟨by decide, by decide, by norm_num, ?_, ?_⟩
    · have hsum : ((∑ i ∈ Finset.range (4 + 1), Nat.choose 1 i : Nat) : ℚ) = 2 := by decide
      rw [hsum]; norm_num
    · unfold supportCountBound
      norm_num [Finset.sum_range_succ, show Nat.log 2 16 = 4 by decide]
  · refine ⟨by decide, by decide, by norm_num, ?_, ?_⟩
    · have hsum : ((∑ i ∈ Finset.range (7 + 1), Nat.choose 2 i : Nat) : ℚ) = 4 := by decide
      rw [hsum]; norm_num
    · unfold supportCountBound
      norm_num [Finset.sum_range_succ, show Nat.log 2 128 = 7 by decide]

end ConcreteWitnesses

end PNP.FGS18ConeSizeExtractionCore
