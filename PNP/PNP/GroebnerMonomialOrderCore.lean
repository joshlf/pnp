/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Ideal.Span

/-!
# Graded Monomial Orders, Constructive Reduction, S-Polynomials, & Degree-Bounded Buchberger Core

This module establishes the foundational Gröbner-basis algebra over arbitrary fields `[Field F]`
needed for the Clegg–Edmonds–Impagliazzo (*STOC '96*) degree-bounded proof-search algorithm:

1. **Graded Lexicographic Order (`grLex`) & Leading Data (`LM`, `LC`, `LT`, `leadOrd`):**
   - Instantiates `grLex n := MonomialOrder.degLex` on `Fin n →₀ Nat` together with leading
     monomial `LM`, leading coefficient `LC`, leading term `LT`, and well-founded `WithBot` order
     measure `leadOrd`.
   - Proves exact total-degree compatibility (`monoDeg (LM f) = polyDeg f`,
     `leadOrd f ≤ leadOrd g → polyDeg f ≤ polyDeg g`), multiplicative leading-term formulas over
     fields (`LM (f * g) = LM f + LM g`, `LC (f * g) = LC f * LC g`), and explicit leading terms
     for Boolean axioms `X i ^ 2 - X i` (`LM = Finsupp.single i 2`, `LC = 1`, `polyDeg = 2`).
2. **Multilinear & Degree-Bounded Monomial Counting (`mlMonosLe`, `monosLe`):**
   - Characterizes multilinear monomials (`IsMultilinearMono`), proves that irreducibility modulo
     `{X i ^ 2 - X i}` forces multilinearity, and establishes the exact combinatorial counts
     `(mlMonosLe n d).card = ∑_{i ≤ d} C(n, i) ≤ (monosLe n d).card ≤ (n + 1) ^ d`.
3. **Constructive Polynomial Reduction (`reduceHeadStep`, `headNormalForm`, `normalForm`):**
   - Formalizes single-step head reduction, well-founded head normal form `headNormalForm G f`,
     and full Cox–Little–O'Shea multivariate division `normalForm G f` with zero fuel hacks.
   - Proves termination, ideal soundness (`f - normalForm G f ∈ Ideal.span {g | g ∈ G}`), exact
     degree preservation (`polyDeg (normalForm G f) ≤ polyDeg f`), remainder irreducibility,
     explicit degree-bounded quotient representations (`PolyRep`), and the reduction step bound
     `headNormalFormSteps G f ≤ (n + 1) ^ (polyDeg f)`.
4. **Buchberger's S-Polynomial (`sPoly`) & Degree-`d` Buchberger Criterion:**
   - Formalizes `sPoly f g`, proves leading-term cancellation (`leadOrd (sPoly f g) < lcm`),
     exact degree bound `polyDeg (sPoly f g) ≤ monoDeg (LM f ⊔ LM g)`, and ideal membership.
   - Proves `degreeBounded_buchberger_criterion`: if every degree-`≤ d` S-polynomial of pairs in
     `G` head-reduces to `0` modulo `G`, then every polynomial admitting a degree-`≤ d`
     representation `PolyRep G M f` reduces to `0` under both `headNormalForm G` and `normalForm G`.

## References

- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *Using the Groebner Basis
  Algorithm to Find Proofs of Unsatisfiability*, *STOC '96*, pp. 174–183.
- David Cox, John Little, and Donal O'Shea (1997), *Ideals, Varieties, and Algorithms*.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GroebnerMonomialOrderCore

open PNP.AlgebraicProofCore
open scoped MonomialOrder

section GradedLexOrder

/-- Graded lexicographic monomial order on `n` variables (`Fin n →₀ Nat`), comparing total degree
first and breaking ties lexicographically. -/
noncomputable abbrev grLex (n : Nat) : MonomialOrder (Fin n) :=
  MonomialOrder.degLex

/-- Total degree of a monomial exponent vector `μ : Fin n →₀ Nat`. -/
noncomputable def monoDeg {n : Nat} (μ : Fin n →₀ Nat) : Nat :=
  μ.degree

/-- Non-strict graded lexicographic comparison `μ ≼ ν` on `Fin n →₀ Nat`. -/
def grLexLe {n : Nat} (μ ν : Fin n →₀ Nat) : Prop :=
  (grLex n).toSyn μ ≤ (grLex n).toSyn ν

/-- Strict graded lexicographic comparison `μ ≺ ν` on `Fin n →₀ Nat`. -/
def grLexLt {n : Nat} (μ ν : Fin n →₀ Nat) : Prop :=
  (grLex n).toSyn μ < (grLex n).toSyn ν

/-- Total degree of a monomial equals the sum of its exponents over `Fin n`. -/
theorem monoDeg_eq_sum {n : Nat} (μ : Fin n →₀ Nat) :
    monoDeg μ = ∑ i : Fin n, μ i := by
  dsimp only [monoDeg, Finsupp.degree]
  exact Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)

/-- Total degree of the zero monomial is `0`. -/
@[simp] theorem monoDeg_zero {n : Nat} : monoDeg (0 : Fin n →₀ Nat) = 0 := by
  simp [monoDeg]

/-- Total degree is additive on monomial products (`μ + ν`). -/
@[simp] theorem monoDeg_add {n : Nat} (μ ν : Fin n →₀ Nat) :
    monoDeg (μ + ν) = monoDeg μ + monoDeg ν := by
  simp [monoDeg]

/-- Total degree of a single variable power `Finsupp.single i k` is `k`. -/
@[simp] theorem monoDeg_single {n : Nat} (i : Fin n) (k : Nat) :
    monoDeg (Finsupp.single i k) = k := by
  simp [monoDeg]

/-- Coordinatewise monomial divisibility `μ ≤ ν` implies `monoDeg μ ≤ monoDeg ν`. -/
theorem monoDeg_le_of_le {n : Nat} {μ ν : Fin n →₀ Nat} (h : μ ≤ ν) :
    monoDeg μ ≤ monoDeg ν := by
  rw [monoDeg_eq_sum, monoDeg_eq_sum]
  exact Finset.sum_le_sum fun i _ => h i

/-- Graded lexicographic order is compatible with total degree (`μ ≼ ν → deg μ ≤ deg ν`). -/
theorem monoDeg_le_of_grLexLe {n : Nat} {μ ν : Fin n →₀ Nat} (h : grLexLe μ ν) :
    monoDeg μ ≤ monoDeg ν :=
  Finsupp.DegLex.monotone_degree h

/-- Reflexivity of `grLexLe`. -/
theorem grLexLe_refl {n : Nat} (μ : Fin n →₀ Nat) : grLexLe μ μ :=
  le_refl _

/-- Transitivity of `grLexLe`. -/
theorem grLexLe_trans {n : Nat} {μ ν ρ : Fin n →₀ Nat}
    (h1 : grLexLe μ ν) (h2 : grLexLe ν ρ) : grLexLe μ ρ :=
  le_trans h1 h2

/-- Antisymmetry of `grLexLe`. -/
theorem grLexLe_antisymm {n : Nat} {μ ν : Fin n →₀ Nat}
    (h1 : grLexLe μ ν) (h2 : grLexLe ν μ) : μ = ν :=
  (grLex n).toSyn.injective (le_antisymm h1 h2)

/-- Strict `grLexLt` is irreflexive. -/
theorem grLexLt_irrefl {n : Nat} (μ : Fin n →₀ Nat) : ¬ grLexLt μ μ :=
  lt_irrefl _

/-- Strict `grLexLt` implies non-strict `grLexLe`. -/
theorem grLexLe_of_lt {n : Nat} {μ ν : Fin n →₀ Nat} (h : grLexLt μ ν) : grLexLe μ ν :=
  le_of_lt h

/-- Non-strict `grLexLe` is compatible with monomial multiplication on the left. -/
theorem grLexLe_add_left {n : Nat} (δ : Fin n →₀ Nat) {μ ν : Fin n →₀ Nat}
    (h : grLexLe μ ν) : grLexLe (δ + μ) (δ + ν) := by
  dsimp only [grLexLe] at h ⊢
  rw [map_add, map_add]
  exact add_le_add le_rfl h

/-- Strict `grLexLt` is compatible with monomial multiplication on the left. -/
theorem grLexLt_add_left {n : Nat} (δ : Fin n →₀ Nat) {μ ν : Fin n →₀ Nat}
    (h : grLexLt μ ν) : grLexLt (δ + μ) (δ + ν) := by
  dsimp only [grLexLt] at h ⊢
  rw [map_add, map_add]
  exact add_lt_add_of_le_of_lt le_rfl h

/-- Non-strict `grLexLe` is compatible with monomial multiplication on the right. -/
theorem grLexLe_add_right {n : Nat} (δ : Fin n →₀ Nat) {μ ν : Fin n →₀ Nat}
    (h : grLexLe μ ν) : grLexLe (μ + δ) (ν + δ) := by
  rw [add_comm μ δ, add_comm ν δ]
  exact grLexLe_add_left δ h

/-- Strict `grLexLt` is compatible with monomial multiplication on the right. -/
theorem grLexLt_add_right {n : Nat} (δ : Fin n →₀ Nat) {μ ν : Fin n →₀ Nat}
    (h : grLexLt μ ν) : grLexLt (μ + δ) (ν + δ) := by
  rw [add_comm μ δ, add_comm ν δ]
  exact grLexLt_add_left δ h

/-- Coordinatewise monomial divisibility `μ ≤ ν` implies `grLexLe μ ν`. -/
theorem grLexLe_of_le {n : Nat} {μ ν : Fin n →₀ Nat} (h : μ ≤ ν) : grLexLe μ ν := by
  have htsub : μ + (ν - μ) = ν := add_tsub_cancel_of_le h
  rw [← htsub]
  have h0 : grLexLe (0 : Fin n →₀ Nat) (ν - μ) := by
    dsimp only [grLexLe]
    rw [map_zero]
    exact bot_le
  simpa only [add_zero] using grLexLe_add_left μ h0

/-- The strict graded lexicographic order `grLexLt` is well-founded on `Fin n →₀ Nat`. -/
theorem grLexLt_wellFounded (n : Nat) : WellFounded (@grLexLt n) :=
  InvImage.wf (grLex n).toSyn (wellFounded_lt (α := (grLex n).syn))

/-- Leading monomial of `f : MvPolynomial (Fin n) F` under `grLex n` (and `0` for `f = 0`). -/
noncomputable def LM {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : Fin n →₀ Nat :=
  (grLex n).degree f

/-- Leading coefficient of `f : MvPolynomial (Fin n) F` under `grLex n` (and `0` for `f = 0`). -/
noncomputable def LC {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : F :=
  (grLex n).leadingCoeff f

/-- Leading term `LC f * X^(LM f)` of `f : MvPolynomial (Fin n) F` under `grLex n`. -/
noncomputable def LT {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.monomial (LM f) (LC f)

/-- Well-founded leading-order measure in `WithBot (grLex n).syn`: maps `0` to `⊥` and every
nonzero polynomial `f` to `↑((grLex n).toSyn (LM f))`, strictly separating `0` from nonzero
constants. -/
noncomputable def leadOrd {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : WithBot (grLex n).syn :=
  open Classical in if f = 0 then ⊥ else ↑((grLex n).toSyn (LM f))

/-- The strict order on `WithBot (grLex n).syn` is well-founded. -/
theorem leadOrd_wellFounded (n : Nat) :
    WellFounded (· < · : WithBot (grLex n).syn → WithBot (grLex n).syn → Prop) :=
  wellFounded_lt

/-- `leadOrd f = ⊥` if and only if `f = 0`. -/
theorem leadOrd_eq_bot_iff {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : leadOrd f = ⊥ ↔ f = 0 := by
  classical
  dsimp only [leadOrd]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `leadOrd 0 = ⊥`. -/
@[simp] theorem leadOrd_zero {F : Type} [Field F] {n : Nat} :
    leadOrd (0 : MvPolynomial (Fin n) F) = ⊥ :=
  (leadOrd_eq_bot_iff 0).mpr rfl

/-- For nonzero `f`, `leadOrd f = ↑((grLex n).toSyn (LM f))`. -/
theorem leadOrd_of_ne_zero {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    leadOrd f = ↑((grLex n).toSyn (LM f)) := by
  classical
  simp [leadOrd, hf]

/-- Under `grLex`, the total degree of `LM f` equals `polyDeg f`. -/
theorem monoDeg_LM_eq_polyDeg {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    monoDeg (LM f) = polyDeg f :=
  MvPolynomial.degree_degLexDegree

/-- Monotonicity of total degree with respect to `grLexLe` on leading monomials. -/
theorem polyDeg_le_of_grLexLe {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (h : grLexLe (LM f) (LM g)) :
    polyDeg f ≤ polyDeg g :=
  MvPolynomial.degLex_totalDegree_monotone h

/-- Monotonicity of total degree with respect to `leadOrd`. -/
theorem polyDeg_le_of_leadOrd_le {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (h : leadOrd f ≤ leadOrd g) :
    polyDeg f ≤ polyDeg g := by
  by_cases hf : f = 0
  · subst hf; simp [polyDeg]
  · by_cases hg : g = 0
    · subst hg
      rw [leadOrd_of_ne_zero hf, leadOrd_zero] at h
      exact absurd h (by simp)
    · rw [leadOrd_of_ne_zero hf, leadOrd_of_ne_zero hg, WithBot.coe_le_coe] at h
      exact polyDeg_le_of_grLexLe h

/-- `LM 0 = 0`. -/
@[simp] theorem LM_zero {F : Type} [Field F] {n : Nat} :
    LM (0 : MvPolynomial (Fin n) F) = 0 :=
  MonomialOrder.degree_zero

/-- `LC 0 = 0`. -/
@[simp] theorem LC_zero {F : Type} [Field F] {n : Nat} :
    LC (0 : MvPolynomial (Fin n) F) = 0 :=
  MonomialOrder.leadingCoeff_zero

/-- `LT 0 = 0`. -/
@[simp] theorem LT_zero {F : Type} [Field F] {n : Nat} :
    LT (0 : MvPolynomial (Fin n) F) = 0 := by
  simp [LT]

/-- `LC f = 0` if and only if `f = 0`. -/
theorem LC_eq_zero_iff {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : LC f = 0 ↔ f = 0 :=
  MonomialOrder.leadingCoeff_eq_zero_iff

/-- `LC f ≠ 0` if and only if `f ≠ 0`. -/
theorem LC_ne_zero_iff {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : LC f ≠ 0 ↔ f ≠ 0 :=
  not_congr (LC_eq_zero_iff f)

/-- For nonzero `f`, `LM f` belongs to `f.support`. -/
theorem LM_mem_support {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) : LM f ∈ f.support :=
  (grLex n).degree_mem_support hf

/-- Every monomial in `f.support` is at most `LM f` in `grLex`. -/
theorem grLexLe_LM_of_mem_support {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} {μ : Fin n →₀ Nat} (hμ : μ ∈ f.support) :
    grLexLe μ (LM f) :=
  (grLex n).le_degree hμ

/-- Every monomial in `f.support` has total degree at most `polyDeg f`. -/
theorem monoDeg_le_polyDeg_of_mem_support {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} {μ : Fin n →₀ Nat} (hμ : μ ∈ f.support) :
    monoDeg μ ≤ polyDeg f := by
  rw [← monoDeg_LM_eq_polyDeg f]
  exact monoDeg_le_of_grLexLe (grLexLe_LM_of_mem_support hμ)

/-- `LM (MvPolynomial.C c) = 0`. -/
@[simp] theorem LM_C {F : Type} [Field F] {n : Nat} (c : F) :
    LM (MvPolynomial.C c : MvPolynomial (Fin n) F) = 0 :=
  (grLex n).degree_C c

/-- `LC (MvPolynomial.C c) = c`. -/
@[simp] theorem LC_C {F : Type} [Field F] {n : Nat} (c : F) :
    LC (MvPolynomial.C c : MvPolynomial (Fin n) F) = c :=
  (grLex n).leadingCoeff_C c

/-- `LM 1 = 0`. -/
@[simp] theorem LM_one {F : Type} [Field F] {n : Nat} :
    LM (1 : MvPolynomial (Fin n) F) = 0 := by
  simpa only [map_one] using LM_C (F := F) (n := n) (1 : F)

/-- `LC 1 = 1`. -/
@[simp] theorem LC_one {F : Type} [Field F] {n : Nat} :
    LC (1 : MvPolynomial (Fin n) F) = 1 := by
  simpa only [map_one] using LC_C (F := F) (n := n) (1 : F)

/-- Leading monomial of a nonzero monomial `MvPolynomial.monomial μ c` is `μ`. -/
theorem LM_monomial {F : Type} [Field F] {n : Nat}
    (μ : Fin n →₀ Nat) {c : F} (hc : c ≠ 0) :
    LM (MvPolynomial.monomial μ c) = μ := by
  classical
  dsimp only [LM]
  rw [MonomialOrder.degree_monomial]
  simp [hc]

/-- Leading coefficient of `MvPolynomial.monomial μ c` is `c`. -/
@[simp] theorem LC_monomial {F : Type} [Field F] {n : Nat}
    (μ : Fin n →₀ Nat) (c : F) :
    LC (MvPolynomial.monomial μ c) = c :=
  MonomialOrder.leadingCoeff_monomial c

/-- Leading monomial of a single variable `MvPolynomial.X i` is `Finsupp.single i 1`. -/
@[simp] theorem LM_X {F : Type} [Field F] {n : Nat} (i : Fin n) :
    LM (MvPolynomial.X i : MvPolynomial (Fin n) F) = Finsupp.single i 1 := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  rw [hX]
  exact LM_monomial _ one_ne_zero

/-- Leading coefficient of `MvPolynomial.X i` is `1`. -/
@[simp] theorem LC_X {F : Type} [Field F] {n : Nat} (i : Fin n) :
    LC (MvPolynomial.X i : MvPolynomial (Fin n) F) = 1 := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  rw [hX, LC_monomial]

/-- Leading monomial of a product of nonzero polynomials over a field is the sum of their leading
monomials. -/
theorem LM_mul {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hg : g ≠ 0) :
    LM (f * g) = LM f + LM g :=
  MonomialOrder.degree_mul hf hg

/-- Leading coefficient of a product of polynomials over a field is the product of their leading
coefficients. -/
theorem LC_mul {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    LC (f * g) = LC f * LC g :=
  MonomialOrder.leadingCoeff_mul

/-- Total degree of a product of nonzero polynomials over a field is additive. -/
theorem polyDeg_mul_of_ne_zero {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyDeg (f * g) = polyDeg f + polyDeg g := by
  rw [← monoDeg_LM_eq_polyDeg, LM_mul hf hg, monoDeg_add,
    monoDeg_LM_eq_polyDeg, monoDeg_LM_eq_polyDeg]

/-- Leading monomial of a sum is at most the `grLex` maximum of the summands' leading monomials. -/
theorem LM_add_le {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    (grLex n).toSyn (LM (f + g)) ≤ (grLex n).toSyn (LM f) ⊔ (grLex n).toSyn (LM g) :=
  (grLex n).degree_add_le

/-- Leading monomial of a difference is at most the `grLex` maximum of the operands' leading
monomials. -/
theorem LM_sub_le {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    (grLex n).toSyn (LM (f - g)) ≤ (grLex n).toSyn (LM f) ⊔ (grLex n).toSyn (LM g) :=
  (grLex n).degree_sub_le

/-- `leadOrd` of a sum is at most the supremum of the summands' `leadOrd`s. -/
theorem leadOrd_add_le {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    leadOrd (f + g) ≤ leadOrd f ⊔ leadOrd g := by
  by_cases hfg : f + g = 0
  · rw [hfg, leadOrd_zero]; exact bot_le
  · rw [leadOrd_of_ne_zero hfg]
    by_cases hf : f = 0
    · subst hf; simp only [zero_add] at hfg ⊢
      rw [leadOrd_of_ne_zero hfg]; exact le_sup_right
    · by_cases hg : g = 0
      · subst hg; simp only [add_zero] at hfg ⊢
        rw [leadOrd_of_ne_zero hfg]; exact le_sup_left
      · rw [leadOrd_of_ne_zero hf, leadOrd_of_ne_zero hg, ← WithBot.coe_sup, WithBot.coe_le_coe]
        exact LM_add_le f g

/-- Negation preserves `LM`. -/
@[simp] theorem LM_neg {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : LM (-f) = LM f :=
  (grLex n).degree_neg

/-- Negation preserves `leadOrd`. -/
@[simp] theorem leadOrd_neg {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : leadOrd (-f) = leadOrd f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [leadOrd_of_ne_zero hf, leadOrd_of_ne_zero (neg_ne_zero.mpr hf), LM_neg]

/-- `leadOrd` of a difference is at most the supremum of the operands' `leadOrd`s. -/
theorem leadOrd_sub_le {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    leadOrd (f - g) ≤ leadOrd f ⊔ leadOrd g := by
  rw [sub_eq_add_neg]
  simpa only [leadOrd_neg] using leadOrd_add_le f (-g)

/-- `leadOrd` of a nonzero scalar multiple equals `leadOrd` of the polynomial. -/
theorem leadOrd_smul_of_ne_zero {F : Type} [Field F] {n : Nat}
    {c : F} (hc : c ≠ 0) (f : MvPolynomial (Fin n) F) :
    leadOrd (c • f) = leadOrd f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hcf : c • f ≠ 0 := smul_ne_zero hc hf
    rw [leadOrd_of_ne_zero hcf, leadOrd_of_ne_zero hf]
    have hsm : c • f = MvPolynomial.C c * f := by rw [Algebra.smul_def]; rfl
    rw [hsm, LM_mul (by rwa [ne_eq, map_eq_zero]) hf, LM_C, zero_add]

/-- Every polynomial with `LM f = 0` is the scalar constant `MvPolynomial.C (LC f)`. -/
theorem eq_C_of_LM_eq_zero {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (h : LM f = 0) :
    f = MvPolynomial.C (LC f) := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [MvPolynomial.coeff_C, ↓reduceIte, LC, MonomialOrder.leadingCoeff, LM] at h ⊢
    rw [h]
  · simp only [MvPolynomial.coeff_C, Ne.symm hμ, ↓reduceIte]
    by_contra hnz
    have hmem : μ ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
    have hle : grLexLe μ (LM f) := grLexLe_LM_of_mem_support hmem
    rw [h] at hle
    have h0 : grLexLe (0 : Fin n →₀ Nat) μ := by
      dsimp only [grLexLe]; rw [map_zero]; exact bot_le
    exact hμ (grLexLe_antisymm hle h0)

/-- Deleting the leading term strictly decreases `leadOrd` for every nonzero polynomial. -/
theorem leadOrd_sub_LT_lt {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    leadOrd (f - LT f) < leadOrd f := by
  by_cases hsub : f - LT f = 0
  · rw [hsub, leadOrd_zero, leadOrd_of_ne_zero hf]
    exact WithBot.bot_lt_coe _
  · rw [leadOrd_of_ne_zero hsub, leadOrd_of_ne_zero hf, WithBot.coe_lt_coe]
    have hle : (grLex n).toSyn (LM (f - LT f)) ≤ (grLex n).toSyn (LM f) := by
      have h1 := LM_sub_le f (LT f)
      have hLT : LM (LT f) = LM f := LM_monomial (LM f) ((LC_ne_zero_iff f).mpr hf)
      rw [hLT, sup_idem] at h1
      exact h1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hLM : LM (f - LT f) = LM f := (grLex n).toSyn.injective heq
    have hcoeff : (f - LT f).coeff (LM (f - LT f)) = 0 := by
      rw [hLM, MvPolynomial.coeff_sub, LT, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      exact sub_self _
    exact (LC_ne_zero_iff (f - LT f)).mpr hsub hcoeff

/-- If every monomial in `f.support` is strictly below `μ` in `grLex`, then
`leadOrd f < ↑((grLex n).toSyn μ)`. -/
theorem leadOrd_lt_of_support_lt {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} {μ : Fin n →₀ Nat}
    (h : ∀ ν ∈ f.support, grLexLt ν μ) :
    leadOrd f < ↑((grLex n).toSyn μ) := by
  by_cases hf : f = 0
  · rw [hf, leadOrd_zero]; exact WithBot.bot_lt_coe _
  · rw [leadOrd_of_ne_zero hf, WithBot.coe_lt_coe]
    exact h (LM f) (LM_mem_support hf)

/-- Leading monomial of the Boolean axiom `X i ^ 2 - X i` is `Finsupp.single i 2`. -/
theorem LM_boolAx {F : Type} [Field F] {n : Nat} (i : Fin n) :
    LM ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i) =
      Finsupp.single i 2 := by
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := MvPolynomial.X_pow_eq_monomial
  have h2 : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  have hlt : grLexLt (Finsupp.single i 1) (Finsupp.single i 2) := by
    refine lt_of_not_ge fun hge => ?_
    have hdeg : monoDeg (Finsupp.single i 2) ≤ monoDeg (Finsupp.single i 1) :=
      monoDeg_le_of_grLexLe hge
    simp only [monoDeg_single] at hdeg
    omega
  have hne : (Finsupp.single i 2 : Fin n →₀ Nat) ≠ Finsupp.single i 1 := by
    intro heq
    have hv := congrFun (congrArg DFunLike.coe heq) i
    simp at hv
  have hcoeff : ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i).coeff
      (Finsupp.single i 2) = 1 := by
    rw [h1, h2, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne.symm]
  have hmem : Finsupp.single i 2 ∈
      ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  apply grLexLe_antisymm
  · have hle := LM_sub_le ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2) (MvPolynomial.X i)
    have hX2 : LM ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2) = Finsupp.single i 2 := by
      rw [h1, LM_monomial _ one_ne_zero]
    rw [hX2, LM_X] at hle
    exact le_trans hle (sup_le (le_refl _) (le_of_lt hlt))
  · exact grLexLe_LM_of_mem_support hmem

/-- Leading coefficient of `X i ^ 2 - X i` is `1`. -/
theorem LC_boolAx {F : Type} [Field F] {n : Nat} (i : Fin n) :
    LC ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i) = 1 := by
  dsimp only [LC, MonomialOrder.leadingCoeff]
  change ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i).coeff
    (LM ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i)) = 1
  rw [LM_boolAx i]
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := MvPolynomial.X_pow_eq_monomial
  have h2 : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  have hne : (Finsupp.single i 1 : Fin n →₀ Nat) ≠ Finsupp.single i 2 := by
    intro heq
    have hv := congrFun (congrArg DFunLike.coe heq) i
    simp at hv
  rw [h1, h2, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  simp [hne]

/-- The Boolean axiom `X i ^ 2 - X i` is nonzero over any field `F`. -/
theorem boolAx_ne_zero {F : Type} [Field F] {n : Nat} (i : Fin n) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i) ≠ 0 := by
  rw [← LC_ne_zero_iff, LC_boolAx i]
  exact one_ne_zero

/-- Total degree of the Boolean axiom `X i ^ 2 - X i` over any field `F` is `2`. -/
theorem polyDeg_boolAx {F : Type} [Field F] {n : Nat} (i : Fin n) :
    polyDeg ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i) = 2 := by
  rw [← monoDeg_LM_eq_polyDeg, LM_boolAx i, monoDeg_single]

end GradedLexOrder

section DivisibilityAndCounting

/-- Monomial divisibility `μ ∣ ν` defined coordinatewise as `μ ≤ ν`. -/
def monoDivides {n : Nat} (μ ν : Fin n →₀ Nat) : Prop :=
  μ ≤ ν

/-- Coordinatewise monomial divisibility is decidable on `Fin n →₀ Nat`. -/
instance decidableMonoDivides {n : Nat} (μ ν : Fin n →₀ Nat) :
    Decidable (monoDivides μ ν) :=
  decidable_of_iff (∀ i : Fin n, μ i ≤ ν i) Iff.rfl

/-- Least common multiple of two monomials (coordinatewise maximum `μ ⊔ ν`). -/
noncomputable def monoLCM {n : Nat} (μ ν : Fin n →₀ Nat) : Fin n →₀ Nat :=
  μ ⊔ ν

/-- Coordinate evaluation of `monoLCM`. -/
@[simp] theorem monoLCM_apply {n : Nat} (μ ν : Fin n →₀ Nat) (i : Fin n) :
    monoLCM μ ν i = max (μ i) (ν i) := rfl

/-- `μ` divides `monoLCM μ ν`. -/
theorem monoDivides_lcm_left {n : Nat} (μ ν : Fin n →₀ Nat) :
    monoDivides μ (monoLCM μ ν) :=
  le_sup_left

/-- `ν` divides `monoLCM μ ν`. -/
theorem monoDivides_lcm_right {n : Nat} (μ ν : Fin n →₀ Nat) :
    monoDivides ν (monoLCM μ ν) :=
  le_sup_right

/-- Universal property of `monoLCM`: `monoLCM μ ν ≤ ρ` iff `μ ≤ ρ` and `ν ≤ ρ`. -/
theorem monoLCM_le_iff {n : Nat} {μ ν ρ : Fin n →₀ Nat} :
    monoLCM μ ν ≤ ρ ↔ μ ≤ ρ ∧ ν ≤ ρ :=
  sup_le_iff

/-- Commutativity of `monoLCM`. -/
theorem monoLCM_comm {n : Nat} (μ ν : Fin n →₀ Nat) :
    monoLCM μ ν = monoLCM ν μ :=
  sup_comm μ ν

/-- If `μ` divides `ν`, then `(ν - μ) + μ = ν`. -/
theorem monoDivides_tsub_add {n : Nat} {μ ν : Fin n →₀ Nat} (h : monoDivides μ ν) :
    (ν - μ) + μ = ν :=
  tsub_add_cancel_of_le h

/-- A monomial is multilinear when every variable exponent is at most `1`. -/
def IsMultilinearMono {n : Nat} (μ : Fin n →₀ Nat) : Prop :=
  ∀ i : Fin n, μ i ≤ 1

/-- A polynomial is multilinear when every monomial in its support is multilinear. -/
def IsMultilinearPoly {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∀ μ ∈ f.support, IsMultilinearMono μ

/-- If no Boolean-axiom leading monomial `Finsupp.single i 2` divides `μ`, then `μ` is
multilinear. -/
theorem isMultilinearMono_of_not_boolAx_div {n : Nat} {μ : Fin n →₀ Nat}
    (h : ∀ i : Fin n, ¬ monoDivides (Finsupp.single i 2) μ) :
    IsMultilinearMono μ := by
  intro i
  by_contra hgt
  apply h i
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_apply, Ne.symm hji]

/-- Every monomial of total degree at most `1` is automatically multilinear. -/
theorem isMultilinearMono_of_deg_le_one {n : Nat} {μ : Fin n →₀ Nat}
    (h : monoDeg μ ≤ 1) : IsMultilinearMono μ := by
  intro i
  have hi : μ i ≤ ∑ j : Fin n, μ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← monoDeg_eq_sum] at hi
  omega

/-- Exact count `∑_{i ≤ d} C(n, i)` of multilinear monomials of degree at most `d` in `n`
variables. -/
def mlMonoCount (n d : Nat) : Nat :=
  ∑ i ∈ Finset.range (d + 1), Nat.choose n i

/-- `mlMonoCount n d` is always at least `1` (the constant monomial `0`). -/
theorem mlMonoCount_pos (n d : Nat) : 1 ≤ mlMonoCount n d := by
  dsimp only [mlMonoCount]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
  have hle : Nat.choose n 0 ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose n i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  simpa only [Nat.choose_zero_right] using hle

/-- Convert a variable subset `S : Finset (Fin n)` into its multilinear indicator monomial. -/
noncomputable def subsetToMono {n : Nat} (S : Finset (Fin n)) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

/-- Coordinate evaluation of `subsetToMono`. -/
@[simp] theorem subsetToMono_apply {n : Nat} (S : Finset (Fin n)) (i : Fin n) :
    subsetToMono S i = if i ∈ S then 1 else 0 := rfl

/-- `subsetToMono` is injective on `Finset (Fin n)`. -/
theorem subsetToMono_injective (n : Nat) :
    Function.Injective (@subsetToMono n) := by
  intro S T hST
  ext i
  have hi := congrFun (congrArg DFunLike.coe hST) i
  simp only [subsetToMono_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Degree of `subsetToMono S` equals `S.card`. -/
theorem monoDeg_subsetToMono {n : Nat} (S : Finset (Fin n)) :
    monoDeg (subsetToMono S) = S.card := by
  rw [monoDeg_eq_sum]
  simp only [subsetToMono_apply, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp

/-- Finite set of all multilinear monomials of degree at most `d` in `n` variables. -/
noncomputable def mlMonosLe (n d : Nat) : Finset (Fin n →₀ Nat) :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d)).image subsetToMono

/-- Membership characterization of `mlMonosLe n d`. -/
theorem mem_mlMonosLe_iff {n d : Nat} {μ : Fin n →₀ Nat} :
    μ ∈ mlMonosLe n d ↔ IsMultilinearMono μ ∧ monoDeg μ ≤ d := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨S, hS, rfl⟩
    have hcard : S.card ≤ d := (Finset.mem_filter.mp hS).2
    refine ⟨fun i => ?_, by rw [monoDeg_subsetToMono]; exact hcard⟩
    simp only [subsetToMono_apply]
    split_ifs <;> omega
  · rintro ⟨hml, hdeg⟩
    refine Finset.mem_image.mpr ⟨μ.support, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard : μ.support.card = monoDeg μ := by
        rw [monoDeg_eq_sum, ← Finset.sum_subset (Finset.subset_univ μ.support)]
        · rw [Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl
          intro i hi
          have hpos : μ i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hle : μ i ≤ 1 := hml i
          omega
        · intro i _ hnot
          exact Finsupp.notMem_support_iff.mp hnot
      omega
    · ext i
      simp only [subsetToMono_apply, Finsupp.mem_support_iff]
      have hle := hml i
      by_cases h0 : μ i = 0
      · simp [h0]
      · simp [h0]; omega

/-- Exact cardinality formula: `(mlMonosLe n d).card = ∑_{i ≤ d} C(n, i)`. -/
theorem card_mlMonosLe_eq (n d : Nat) :
    (mlMonosLe n d).card = mlMonoCount n d := by
  dsimp only [mlMonosLe, mlMonoCount]
  rw [Finset.card_image_of_injective _ (subsetToMono_injective n)]
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)) =
      (Finset.range (d + 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, heq⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj => ?_
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Decode a length-`d` word over `Option (Fin n)` into a monomial of total degree at most `d`. -/
noncomputable def wordToMono {n d : Nat} (w : Fin d → Option (Fin n)) : Fin n →₀ Nat :=
  ∑ k : Fin d, match w k with
    | none => 0
    | some v => Finsupp.single v 1

/-- Every monomial decoded by `wordToMono` has total degree at most `d`. -/
theorem monoDeg_wordToMono_le {n d : Nat} (w : Fin d → Option (Fin n)) :
    monoDeg (wordToMono w) ≤ d := by
  dsimp only [wordToMono]
  have hdeg : ∀ (s : Finset (Fin d)),
      monoDeg (∑ k ∈ s, match w k with | none => (0 : Fin n →₀ Nat) | some v => Finsupp.single v 1) ≤
        s.card := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, monoDeg_add]
        cases w a with
        | none => simp only [monoDeg_zero]; omega
        | some v => simp only [monoDeg_single]; omega
  simpa only [Finset.card_univ, Fintype.card_fin] using hdeg Finset.univ

/-- Every monomial of total degree at most `d` lies in the image of `wordToMono`. -/
theorem exists_wordToMono_of_deg_le {n d : Nat} {μ : Fin n →₀ Nat}
    (hdeg : monoDeg μ ≤ d) : ∃ w : Fin d → Option (Fin n), wordToMono w = μ := by
  let vs : List (Fin n) := algCore_monoVars μ
  have hlen : vs.length ≤ d := by
    have hv : vs.length = monoDeg μ := algCore_monoVars_length μ
    omega
  refine ⟨fun k : Fin d => vs[k.val]?, ?_⟩
  have hsum_list : ∀ (l : List (Fin n)) (hl : l.length ≤ d),
      wordToMono (fun k : Fin d => l[k.val]?) =
        l.foldr (fun i acc => acc + Finsupp.single i 1) 0 := by
    intro l hl
    ext j
    dsimp only [wordToMono]
    rw [Finsupp.finsetSum_apply]
    have hcount : ∀ (xs : List (Fin n)),
        (xs.foldr (fun i acc => acc + Finsupp.single i 1) (0 : Fin n →₀ Nat)) j =
          xs.count j := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.foldr_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
          by_cases haj : a = j <;> simp [haj, beq_iff_eq]
    rw [hcount l]
    have hsplit : (∑ k : Fin d, (match l[k.val]? with
        | none => (0 : Fin n →₀ Nat)
        | some v => Finsupp.single v 1) j) =
      ∑ k ∈ Finset.range d, (match l[k]? with
        | none => (0 : Fin n →₀ Nat)
        | some v => Finsupp.single v 1) j := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hsplit]
    have hrange : ∑ k ∈ Finset.range d, (match l[k]? with
        | none => (0 : Fin n →₀ Nat)
        | some v => Finsupp.single v 1) j =
      ∑ k ∈ Finset.range l.length, if l[k]? = some j then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono hl)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hkl : k < l.length := Finset.mem_range.mp hk
        rw [List.getElem?_eq_getElem hkl]
        simp only [Finsupp.single_apply, Option.some.injEq]
      · intro k _ hnot
        have hge : l.length ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
        rw [List.getElem?_eq_none hge]
        rfl
    rw [hrange]
    clear hl hsplit hrange hcount
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.count_cons]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ih, Option.some.injEq]
        by_cases haj : a = j <;> simp [haj, beq_iff_eq]
  rw [hsum_list vs hlen]
  have hmono_eq : MvPolynomial.monomial (vs.foldr (fun i acc => acc + Finsupp.single i 1) 0) (1 : ℚ) =
      MvPolynomial.monomial μ (1 : ℚ) := by
    have h1 := algCore_mono_eq_vars_prod (R := ℚ) μ
    have h2 : ∀ (s : List (Fin n)),
        (s.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℚ)).prod =
          MvPolynomial.monomial (s.foldr (fun i acc => acc + Finsupp.single i 1) 0) (1 : ℚ) := by
      intro s
      induction s with
      | nil => simp
      | cons a as ih =>
          have hX : (MvPolynomial.X a : MvPolynomial (Fin n) ℚ) =
              MvPolynomial.monomial (Finsupp.single a 1) 1 := by
            rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
          rw [List.map_cons, List.prod_cons, ih, hX, MvPolynomial.monomial_mul_monomial,
            one_mul, List.foldr_cons, add_comm]
    rw [← h2 vs, ← h1]
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff μ) hmono_eq
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hc
  simp only [↓reduceIte] at hc
  split_ifs at hc with heq
  · exact heq
  · exact absurd hc zero_ne_one

/-- Finite set of all monomials (multilinear or not) of total degree at most `d` in `n` variables. -/
noncomputable def monosLe (n d : Nat) : Finset (Fin n →₀ Nat) :=
  (Finset.univ : Finset (Fin d → Option (Fin n))).image wordToMono

/-- Membership characterization of `monosLe n d`. -/
theorem mem_monosLe_iff {n d : Nat} {μ : Fin n →₀ Nat} :
    μ ∈ monosLe n d ↔ monoDeg μ ≤ d := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨w, _, rfl⟩
    exact monoDeg_wordToMono_le w
  · intro hdeg
    rcases exists_wordToMono_of_deg_le hdeg with ⟨w, hw⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩

/-- Cardinality of all degree-`≤ d` monomials in `n` variables is at most `(n + 1) ^ d`. -/
theorem card_monosLe_le (n d : Nat) :
    (monosLe n d).card ≤ (n + 1) ^ d := by
  dsimp only [monosLe]
  calc
    ((Finset.univ : Finset (Fin d → Option (Fin n))).image wordToMono).card
        ≤ (Finset.univ : Finset (Fin d → Option (Fin n))).card := Finset.card_image_le
    _ = Fintype.card (Fin d → Option (Fin n)) := Finset.card_univ
    _ = (n + 1) ^ d := by simp [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- Every multilinear monomial of degree `≤ d` lies in `monosLe n d`. -/
theorem mlMonosLe_subset_monosLe (n d : Nat) :
    mlMonosLe n d ⊆ monosLe n d := by
  intro μ hμ
  exact mem_monosLe_iff.mpr (mem_mlMonosLe_iff.mp hμ).2

/-- Exact multilinear count `∑_{i ≤ d} C(n, i)` is bounded above by `(n + 1) ^ d`. -/
theorem mlMonoCount_le_pow (n d : Nat) :
    mlMonoCount n d ≤ (n + 1) ^ d := by
  rw [← card_mlMonosLe_eq n d]
  exact le_trans (Finset.card_le_card (mlMonosLe_subset_monosLe n d)) (card_monosLe_le n d)

end DivisibilityAndCounting

section PolynomialReduction

/-- Find the first nonzero polynomial `g ∈ G` whose leading monomial divides `μ`. -/
noncomputable def findReducer {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (μ : Fin n →₀ Nat) : Option (MvPolynomial (Fin n) F) :=
  open Classical in G.find? fun g => decide (g ≠ 0 ∧ monoDivides (LM g) μ)

/-- Specification of `findReducer`: if `some g`, then `g ∈ G`, `g ≠ 0`, and `LM g ≤ μ`. -/
theorem findReducer_some_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {μ : Fin n →₀ Nat} {g : MvPolynomial (Fin n) F}
    (h : findReducer G μ = some g) :
    g ∈ G ∧ g ≠ 0 ∧ monoDivides (LM g) μ := by
  classical
  dsimp only [findReducer] at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

/-- Specification of `findReducer`: if `none`, then no nonzero `g ∈ G` divides `μ`. -/
theorem findReducer_none_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {μ : Fin n →₀ Nat}
    (h : findReducer G μ = none) :
    ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) μ := by
  classical
  intro g hg hgnz hdiv
  dsimp only [findReducer] at h
  have hf := List.find?_eq_none.mp h g hg
  simp only [decide_eq_true_eq, not_and] at hf
  exact hf hgnz hdiv

/-- One-step leading-term reduction `f - (LC f / LC g) * X^(LM f - LM g) * g` modulo the first
applicable reducer `g ∈ G`. Returns `none` if `f = 0` or no reducer divides `LM f`. -/
noncomputable def reduceHeadStep {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    Option (MvPolynomial (Fin n) F) :=
  open Classical in
  if f = 0 then none
  else
    match findReducer G (LM f) with
    | none => none
    | some g => some (f - MvPolynomial.monomial (LM f - LM g) (LC f / LC g) * g)

/-- Subtracting the matching leading-term multiple of `g` strictly decreases `leadOrd f`. -/
theorem leadOrd_reduce_single_lt {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hg : g ≠ 0) (hdiv : monoDivides (LM g) (LM f)) :
    leadOrd (f - MvPolynomial.monomial (LM f - LM g) (LC f / LC g) * g) < leadOrd f := by
  let q := MvPolynomial.monomial (LM f - LM g) (LC f / LC g)
  have hq_ne : q ≠ 0 := by
    have hdiv_ne : LC f / LC g ≠ 0 :=
      div_ne_zero ((LC_ne_zero_iff f).mpr hf) ((LC_ne_zero_iff g).mpr hg)
    intro hq0
    have hc := congrArg (fun p => p.coeff (LM f - LM g)) hq0
    simp only [q, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    exact hdiv_ne (by simpa using hc)
  have hLM_qg : LM (q * g) = LM f := by
    rw [LM_mul hq_ne hg, LM_monomial _ (div_ne_zero ((LC_ne_zero_iff f).mpr hf)
      ((LC_ne_zero_iff g).mpr hg)), monoDivides_tsub_add hdiv]
  have hLC_qg : LC (q * g) = LC f := by
    rw [LC_mul, LC_monomial, div_mul_cancel₀ _ ((LC_ne_zero_iff g).mpr hg)]
  change leadOrd (f - q * g) < leadOrd f
  by_cases hsub : f - q * g = 0
  · rw [hsub, leadOrd_zero, leadOrd_of_ne_zero hf]
    exact WithBot.bot_lt_coe _
  · rw [leadOrd_of_ne_zero hsub, leadOrd_of_ne_zero hf, WithBot.coe_lt_coe]
    have hle : (grLex n).toSyn (LM (f - q * g)) ≤ (grLex n).toSyn (LM f) := by
      have h1 := LM_sub_le f (q * g)
      rw [hLM_qg, sup_idem] at h1
      exact h1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hLM_eq : LM (f - q * g) = LM f := (grLex n).toSyn.injective heq
    have hcoeff : (f - q * g).coeff (LM (f - q * g)) = 0 := by
      rw [hLM_eq, MvPolynomial.coeff_sub]
      have hc1 : f.coeff (LM f) = LC f := rfl
      have hc2 : (q * g).coeff (LM f) = LC f := by
        rw [← hLM_qg]; exact hLC_qg
      rw [hc1, hc2, sub_self]
    exact (LC_ne_zero_iff (f - q * g)).mpr hsub hcoeff

/-- `reduceHeadStep` strictly decreases `leadOrd`. -/
theorem reduceHeadStep_leadOrd_lt {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f f' : MvPolynomial (Fin n) F}
    (h : reduceHeadStep G f = some f') :
    leadOrd f' < leadOrd f := by
  classical
  dsimp only [reduceHeadStep] at h
  by_cases hf : f = 0
  · simp [hf] at h
  · simp only [hf, ↓reduceIte] at h
    cases hfr : findReducer G (LM f) with
    | none => rw [hfr] at h; cases h
    | some g =>
        rw [hfr] at h
        injection h with hf'
        subst hf'
        obtain ⟨_, hg, hdiv⟩ := findReducer_some_spec hfr
        exact leadOrd_reduce_single_lt hf hg hdiv

/-- `reduceHeadStep` preserves or decreases total degree (`polyDeg f' ≤ polyDeg f`). -/
theorem reduceHeadStep_polyDeg_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f f' : MvPolynomial (Fin n) F}
    (h : reduceHeadStep G f = some f') :
    polyDeg f' ≤ polyDeg f :=
  polyDeg_le_of_leadOrd_le (le_of_lt (reduceHeadStep_leadOrd_lt h))

/-- `reduceHeadStep` stays within the ideal generated by `G`. -/
theorem reduceHeadStep_sub_mem_ideal {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f f' : MvPolynomial (Fin n) F}
    (h : reduceHeadStep G f = some f') :
    f - f' ∈ Ideal.span {g | g ∈ G} := by
  classical
  dsimp only [reduceHeadStep] at h
  by_cases hf : f = 0
  · simp [hf] at h
  · simp only [hf, ↓reduceIte] at h
    cases hfr : findReducer G (LM f) with
    | none => rw [hfr] at h; cases h
    | some g =>
        rw [hfr] at h
        injection h with hf'
        subst hf'
        obtain ⟨hg_mem, _, _⟩ := findReducer_some_spec hfr
        have heq : f - (f - MvPolynomial.monomial (LM f - LM g) (LC f / LC g) * g) =
            MvPolynomial.monomial (LM f - LM g) (LC f / LC g) * g := by ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg_mem)

/-- Explicit degree-bounded quotient term `c * X^m * g` used in `PolyRep`. -/
structure RepTerm (F : Type) [Field F] (n : Nat) where
  coeff : F
  mono : Fin n →₀ Nat
  gen : MvPolynomial (Fin n) F

/-- Sum of a list of `RepTerm`s as a polynomial in `MvPolynomial (Fin n) F`. -/
noncomputable def repTermSum {F : Type} [Field F] {n : Nat}
    (ts : List (RepTerm F n)) : MvPolynomial (Fin n) F :=
  (ts.map fun t => MvPolynomial.monomial t.mono t.coeff * t.gen).sum

/-- `PolyRep G M f` witnesses that `f` is a finite `G`-linear combination of terms `c * X^m * g`
with `g ∈ G`, `g ≠ 0`, and every term's leading monomial `m + LM g ≼ M` in `grLex`. -/
def PolyRep {F : Type} [Field F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (M : Fin n →₀ Nat)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ ts : List (RepTerm F n),
    f = repTermSum ts ∧
    ∀ t ∈ ts, t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLe (t.mono + LM t.gen) M

/-- Zero admits a `PolyRep G M` for every `M`. -/
theorem polyRep_zero {F : Type} [Field F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (M : Fin n →₀ Nat) :
    PolyRep G M 0 :=
  ⟨[], by simp [repTermSum], fun _ h => nomatch h⟩

/-- Any nonzero `g ∈ G` admits `PolyRep G (LM g) g`. -/
theorem polyRep_of_mem {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {g : MvPolynomial (Fin n) F}
    (hg : g ∈ G) (hgnz : g ≠ 0) :
    PolyRep G (LM g) g := by
  refine ⟨[⟨1, 0, g⟩], ?_, ?_⟩
  · simp [repTermSum]
  · intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact ⟨hg, hgnz, by simpa only [zero_add] using grLexLe_refl (LM g)⟩

/-- `PolyRep` is monotone in the leading-monomial bound `M`. -/
theorem polyRep_mono_bound {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M M' : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) (hle : grLexLe M M') : PolyRep G M' f := by
  rcases h with ⟨ts, hsum, hts⟩
  exact ⟨ts, hsum, fun t ht =>
    let ⟨h1, h2, h3⟩ := hts t ht
    ⟨h1, h2, grLexLe_trans h3 hle⟩⟩

/-- `PolyRep` is monotone in the generator list `G`. -/
theorem polyRep_mono_gens {F : Type} [Field F] {n : Nat}
    {G G' : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) (hsub : ∀ g ∈ G, g ∈ G') : PolyRep G' M f := by
  rcases h with ⟨ts, hsum, hts⟩
  exact ⟨ts, hsum, fun t ht =>
    let ⟨h1, h2, h3⟩ := hts t ht
    ⟨hsub _ h1, h2, h3⟩⟩

/-- `PolyRep` is closed under addition. -/
theorem polyRep_add {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f₁ f₂ : MvPolynomial (Fin n) F}
    (h₁ : PolyRep G M f₁) (h₂ : PolyRep G M f₂) : PolyRep G M (f₁ + f₂) := by
  rcases h₁ with ⟨ts₁, hs₁, ht₁⟩
  rcases h₂ with ⟨ts₂, hs₂, ht₂⟩
  refine ⟨ts₁ ++ ts₂, ?_, ?_⟩
  · rw [hs₁, hs₂]; simp only [repTermSum, List.map_append, List.sum_append]
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact ht₁ t h
    · exact ht₂ t h

/-- `PolyRep` is closed under scalar multiplication. -/
theorem polyRep_smul {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} (a : F) {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) : PolyRep G M (a • f) := by
  rcases h with ⟨ts, hsum, hts⟩
  refine ⟨ts.map fun t => ⟨a * t.coeff, t.mono, t.gen⟩, ?_, ?_⟩
  · rw [hsum]
    clear hsum hts
    dsimp only [repTermSum]
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih]
        congr 1
        rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial]
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    exact hts t₀ ht₀

/-- `PolyRep` is closed under subtraction. -/
theorem polyRep_sub {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f₁ f₂ : MvPolynomial (Fin n) F}
    (h₁ : PolyRep G M f₁) (h₂ : PolyRep G M f₂) : PolyRep G M (f₁ - f₂) := by
  rw [sub_eq_add_neg, show -f₂ = (-1 : F) • f₂ by simp]
  exact polyRep_add h₁ (polyRep_smul (-1) h₂)

/-- `PolyRep` shifts cleanly under monomial multiplication `monomial δ c * f`. -/
theorem polyRep_mul_monomial {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} (δ : Fin n →₀ Nat) (c : F)
    {f : MvPolynomial (Fin n) F} (h : PolyRep G M f) :
    PolyRep G (δ + M) (MvPolynomial.monomial δ c * f) := by
  rcases h with ⟨ts, hsum, hts⟩
  refine ⟨ts.map fun t => ⟨c * t.coeff, δ + t.mono, t.gen⟩, ?_, ?_⟩
  · rw [hsum]
    clear hsum hts
    dsimp only [repTermSum]
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]
        congr 1
        rw [← mul_assoc, MvPolynomial.monomial_mul_monomial]
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hts t₀ ht₀
    refine ⟨h1, h2, ?_⟩
    rw [add_assoc]
    exact grLexLe_add_left δ h3

/-- Every polynomial with `PolyRep G M f` lies in `Ideal.span {g | g ∈ G}`. -/
theorem polyRep_mem_ideal {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) : f ∈ Ideal.span {g | g ∈ G} := by
  rcases h with ⟨ts, rfl, hts⟩
  dsimp only [repTermSum]
  induction ts with
  | nil => simp
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Ideal.add_mem _ ?_ (ih fun u hu => hts u (List.mem_cons_of_mem t hu))
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hts t List.mem_cons_self).1)

/-- Every polynomial with `PolyRep G M f` satisfies `leadOrd f ≤ ↑((grLex n).toSyn M)` and hence
`polyDeg f ≤ monoDeg M`. -/
theorem polyRep_leadOrd_le {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) : leadOrd f ≤ ↑((grLex n).toSyn M) := by
  rcases h with ⟨ts, rfl, hts⟩
  dsimp only [repTermSum]
  induction ts with
  | nil => simp
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      refine le_trans (leadOrd_add_le _ _) (sup_le ?_ (ih fun u hu => hts u (List.mem_cons_of_mem t hu)))
      obtain ⟨_, hgnz, hle⟩ := hts t List.mem_cons_self
      by_cases hc : t.coeff = 0
      · simp [hc]
      · have hm_ne : MvPolynomial.monomial t.mono t.coeff ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.coeff t.mono) h0
          simp [MvPolynomial.coeff_monomial] at this
          exact hc this
        have hmul_ne : MvPolynomial.monomial t.mono t.coeff * t.gen ≠ 0 := mul_ne_zero hm_ne hgnz
        rw [leadOrd_of_ne_zero hmul_ne, WithBot.coe_le_coe, LM_mul hm_ne hgnz,
          LM_monomial _ hc]
        exact hle

/-- Every polynomial with `PolyRep G M f` satisfies `polyDeg f ≤ monoDeg M`. -/
theorem polyRep_polyDeg_le {F : Type} [Field F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {M : Fin n →₀ Nat} {f : MvPolynomial (Fin n) F}
    (h : PolyRep G M f) : polyDeg f ≤ monoDeg M := by
  by_cases hf : f = 0
  · subst hf; simp [polyDeg]
  · have hlo := polyRep_leadOrd_le h
    rw [leadOrd_of_ne_zero hf, WithBot.coe_le_coe] at hlo
    rw [← monoDeg_LM_eq_polyDeg]
    exact monoDeg_le_of_grLexLe hlo

local instance instWFLeadOrd (n : Nat) : WellFoundedRelation (WithBot (grLex n).syn) where
  rel := (· < ·)
  wf := leadOrd_wellFounded n

/-- Constructive head normal form modulo `G`, defined by well-founded recursion on `leadOrd f`. -/
noncomputable def headNormalForm {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  match _h : reduceHeadStep G f with
  | none => f
  | some f' => headNormalForm G f'
termination_by leadOrd f
decreasing_by exact reduceHeadStep_leadOrd_lt _h

/-- Number of head-reduction steps executed by `headNormalForm G f`. -/
noncomputable def headNormalFormSteps {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) : Nat :=
  match _h : reduceHeadStep G f with
  | none => 0
  | some f' => 1 + headNormalFormSteps G f'
termination_by leadOrd f
decreasing_by exact reduceHeadStep_leadOrd_lt _h

/-- Trace of strictly descending leading monomials visited by `headNormalForm G f`. -/
noncomputable def headNormalFormTrace {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    List (Fin n →₀ Nat) :=
  match _h : reduceHeadStep G f with
  | none => []
  | some f' => LM f :: headNormalFormTrace G f'
termination_by leadOrd f
decreasing_by exact reduceHeadStep_leadOrd_lt _h

/-- `headNormalForm G 0 = 0`. -/
@[simp] theorem headNormalForm_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) :
    headNormalForm G (0 : MvPolynomial (Fin n) F) = 0 := by
  rw [headNormalForm]
  split
  · rfl
  · rename_i f' hf'
    simp [reduceHeadStep] at hf'

/-- `headNormalForm` never increases `leadOrd`. -/
theorem headNormalForm_leadOrd_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    leadOrd (headNormalForm G f) ≤ leadOrd f := by
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalForm]
      split
      · exact le_refl _
      · rename_i f' hstep
        have hlt := reduceHeadStep_leadOrd_lt hstep
        exact le_trans (ih f' hlt) (le_of_lt hlt)

/-- Exact degree preservation under `grLex`: `polyDeg (headNormalForm G f) ≤ polyDeg f`. -/
theorem headNormalForm_polyDeg_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    polyDeg (headNormalForm G f) ≤ polyDeg f :=
  polyDeg_le_of_leadOrd_le (headNormalForm_leadOrd_le G f)

/-- Irreducibility of a nonzero `headNormalForm G f`: no nonzero `g ∈ G` divides its leading
monomial. -/
theorem headNormalForm_irreducible {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F)
    (hnz : headNormalForm G f ≠ 0) :
    ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) (LM (headNormalForm G f)) := by
  classical
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalForm] at hnz ⊢
      split at *
      · rename_i hnone
        dsimp only [reduceHeadStep] at hnone
        simp only [hnz, ↓reduceIte] at hnone
        cases hfr : findReducer G (LM f) with
        | none => exact findReducer_none_spec hfr
        | some g => rw [hfr] at hnone; cases hnone
      · rename_i f' hstep
        exact ih f' (reduceHeadStep_leadOrd_lt hstep) hnz

/-- `headNormalForm` produces an explicit degree-bounded quotient representation
`PolyRep G (LM f) (f - headNormalForm G f)`. -/
theorem headNormalForm_polyRep {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    PolyRep G (LM f) (f - headNormalForm G f) := by
  classical
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalForm]
      split
      · rw [sub_self]; exact polyRep_zero G (LM f)
      · rename_i f' hstep
        have hlt := reduceHeadStep_leadOrd_lt hstep
        have hrec := ih f' hlt
        dsimp only [reduceHeadStep] at hstep
        by_cases hf : f = 0
        · simp [hf] at hstep
        · simp only [hf, ↓reduceIte] at hstep
          cases hfr : findReducer G (LM f) with
          | none => rw [hfr] at hstep; cases hstep
          | some g =>
              rw [hfr] at hstep
              injection hstep with hf'
              obtain ⟨hg_mem, hg_nz, hdiv⟩ := findReducer_some_spec hfr
              have hstep_rep : PolyRep G (LM f) (f - f') := by
                refine ⟨[⟨LC f / LC g, LM f - LM g, g⟩], ?_, ?_⟩
                · subst hf'
                  simp only [repTermSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero]
                  ring
                · intro t ht
                  rw [List.mem_singleton] at ht
                  subst ht
                  refine ⟨hg_mem, hg_nz, ?_⟩
                  rw [monoDivides_tsub_add hdiv]
                  exact grLexLe_refl _
              have hle_lm : grLexLe (LM f') (LM f) := by
                by_cases hf'0 : f' = 0
                · rw [hf'0, LM_zero]; dsimp only [grLexLe]; rw [map_zero]; exact bot_le
                · rw [leadOrd_of_ne_zero hf'0, leadOrd_of_ne_zero hf, WithBot.coe_lt_coe] at hlt
                  exact le_of_lt hlt
              have heq : f - headNormalForm G f' = (f - f') + (f' - headNormalForm G f') := by ring
              rw [heq]
              exact polyRep_add hstep_rep (polyRep_mono_bound hrec hle_lm)

/-- Soundness of head reduction: `f - headNormalForm G f ∈ Ideal.span {g | g ∈ G}`. -/
theorem headNormalForm_sub_mem_ideal {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    f - headNormalForm G f ∈ Ideal.span {g | g ∈ G} :=
  polyRep_mem_ideal (headNormalForm_polyRep G f)

/-- If `headNormalForm G f = 0`, then `f` itself has `PolyRep G (LM f) f`. -/
theorem polyRep_of_headNormalForm_eq_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f : MvPolynomial (Fin n) F}
    (h : headNormalForm G f = 0) :
    PolyRep G (LM f) f := by
  have hr := headNormalForm_polyRep G f
  rwa [h, sub_zero] at hr

/-- If `f` is nonzero and `headNormalForm G f = 0`, some nonzero `g ∈ G` divides `LM f`. -/
theorem exists_reducer_of_headNormalForm_eq_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (h0 : headNormalForm G f = 0) :
    ∃ g ∈ G, g ≠ 0 ∧ monoDivides (LM g) (LM f) := by
  classical
  rw [headNormalForm] at h0
  split at h0
  · exact absurd h0 hf
  · rename_i f' hstep
    dsimp only [reduceHeadStep] at hstep
    simp only [hf, ↓reduceIte] at hstep
    cases hfr : findReducer G (LM f) with
    | none => rw [hfr] at hstep; cases hstep
    | some g => exact ⟨g, findReducer_some_spec hfr⟩

/-- Step count equals the length of `headNormalFormTrace`. -/
theorem headNormalFormSteps_eq_trace_length {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    headNormalFormSteps G f = (headNormalFormTrace G f).length := by
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalFormSteps, headNormalFormTrace]
      split
      · rfl
      · rename_i f' hstep
        simp only [List.length_cons, ih f' (reduceHeadStep_leadOrd_lt hstep)]
        omega

/-- Every monomial in `headNormalFormTrace G f` is at most `LM f` in `grLex`, and the trace is
strictly decreasing in `grLex` (hence duplicate-free). -/
theorem headNormalFormTrace_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    (headNormalFormTrace G f).Nodup ∧
    ∀ μ ∈ headNormalFormTrace G f, grLexLe μ (LM f) := by
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalFormTrace]
      split
      · exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      · rename_i f' hstep
        have hlt := reduceHeadStep_leadOrd_lt hstep
        obtain ⟨hnd', hle'⟩ := ih f' hlt
        have hf_ne : f ≠ 0 := by
          intro hf0; subst hf0; simp [reduceHeadStep] at hstep
        have hlt_all : ∀ μ ∈ headNormalFormTrace G f', grLexLt μ (LM f) := by
          intro μ hμ
          have hμ_le := hle' μ hμ
          by_cases hf'0 : f' = 0
          · subst hf'0
            rw [headNormalFormTrace] at hμ
            split at hμ
            · cases hμ
            · rename_i f'' hf''
              simp [reduceHeadStep] at hf''
          · rw [leadOrd_of_ne_zero hf'0, leadOrd_of_ne_zero hf_ne, WithBot.coe_lt_coe] at hlt
            exact lt_of_le_of_lt hμ_le hlt
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => grLexLt_irrefl _ (hlt_all _ hmem), hnd'⟩,
          fun μ hμ => ?_⟩
        rcases List.mem_cons.mp hμ with rfl | htail
        · exact grLexLe_refl _
        · exact grLexLe_of_lt (hlt_all μ htail)

/-- Constructive finite step bound for `headNormalForm`: at most `(monosLe n (polyDeg f)).card`
steps, and hence at most `(n + 1) ^ (polyDeg f)` steps. -/
theorem headNormalFormSteps_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    headNormalFormSteps G f ≤ (monosLe n (polyDeg f)).card ∧
    headNormalFormSteps G f ≤ (n + 1) ^ (polyDeg f) := by
  obtain ⟨hnd, hle⟩ := headNormalFormTrace_spec G f
  rw [headNormalFormSteps_eq_trace_length]
  have hsub : (headNormalFormTrace G f).toFinset ⊆ monosLe n (polyDeg f) := by
    intro μ hμ
    rw [mem_monosLe_iff, ← monoDeg_LM_eq_polyDeg]
    exact monoDeg_le_of_grLexLe (hle μ (List.mem_toFinset.mp hμ))
  have hcard : (headNormalFormTrace G f).length ≤ (monosLe n (polyDeg f)).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  exact ⟨hcard, le_trans hcard (card_monosLe_le n (polyDeg f))⟩

/-- Full Cox–Little–O'Shea multivariate division loop: reduces the leading term by `G` whenever
possible, otherwise transfers the irreducible leading term into the remainder `r`. -/
noncomputable def normalFormAux {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (p r : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  open Classical in
  if _hp : p = 0 then r
  else
    match _h : reduceHeadStep G p with
    | some p' => normalFormAux G p' r
    | none => normalFormAux G (p - LT p) (r + LT p)
termination_by leadOrd p
decreasing_by
  · exact reduceHeadStep_leadOrd_lt _h
  · exact leadOrd_sub_LT_lt _hp

/-- Full normal form `normalForm G f` obtained by running `normalFormAux G f 0`. -/
noncomputable def normalForm {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  normalFormAux G f 0

/-- `normalForm G 0 = 0`. -/
@[simp] theorem normalForm_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) :
    normalForm G (0 : MvPolynomial (Fin n) F) = 0 := by
  dsimp only [normalForm]
  rw [normalFormAux]
  simp

private theorem normalFormAux_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (p r : MvPolynomial (Fin n) F)
    (hr_irr : ∀ μ ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) μ) :
    (p + r) - normalFormAux G p r ∈ Ideal.span {g | g ∈ G} ∧
    leadOrd (normalFormAux G p r) ≤ leadOrd p ⊔ leadOrd r ∧
    (∀ μ ∈ (normalFormAux G p r).support, ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) μ) := by
  classical
  induction p using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction
    generalizing r with
  | h p ih =>
      rw [normalFormAux]
      split_ifs with hp
      · subst hp
        refine ⟨by simp, le_sup_right, hr_irr⟩
      · split
        · rename_i p' hstep
          have hlt := reduceHeadStep_leadOrd_lt hstep
          obtain ⟨hideal, hord, hirr⟩ := ih p' hlt r hr_irr
          refine ⟨?_, le_trans hord (sup_le_sup_right (le_of_lt hlt) _), hirr⟩
          have heq : (p + r) - normalFormAux G p' r =
              (p - p') + ((p' + r) - normalFormAux G p' r) := by ring
          rw [heq]
          exact Ideal.add_mem _ (reduceHeadStep_sub_mem_ideal hstep) hideal
        · rename_i hnone
          have hlt := leadOrd_sub_LT_lt hp
          have hLT_irr : ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) (LM p) := by
            dsimp only [reduceHeadStep] at hnone
            simp only [hp, ↓reduceIte] at hnone
            cases hfr : findReducer G (LM p) with
            | none => exact findReducer_none_spec hfr
            | some g => rw [hfr] at hnone; cases hnone
          have hr'_irr : ∀ μ ∈ (r + LT p).support, ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) μ := by
            intro μ hμ
            rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμr | hμLT
            · exact hr_irr μ hμr
            · have hμ_eq : μ = LM p :=
                Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμLT)
              subst hμ_eq
              exact hLT_irr
          obtain ⟨hideal, hord, hirr⟩ := ih (p - LT p) hlt (r + LT p) hr'_irr
          have hsum_eq : (p - LT p) + (r + LT p) = p + r := by ring
          rw [hsum_eq] at hideal
          have hLT_ord : leadOrd (LT p) ≤ leadOrd p := by
            have hLT_ne : LT p ≠ 0 := by
              intro h0
              have := congrArg (fun q => q.coeff (LM p)) h0
              simp [LT, MvPolynomial.coeff_monomial] at this
              exact (LC_ne_zero_iff p).mpr hp this
            rw [leadOrd_of_ne_zero hLT_ne, leadOrd_of_ne_zero hp, WithBot.coe_le_coe,
              LT, LM_monomial _ ((LC_ne_zero_iff p).mpr hp)]
          have hord' : leadOrd (normalFormAux G (p - LT p) (r + LT p)) ≤ leadOrd p ⊔ leadOrd r :=
            le_trans hord (sup_le (le_trans (le_of_lt hlt) le_sup_left)
              (le_trans (leadOrd_add_le r (LT p)) (sup_le le_sup_right (le_trans hLT_ord le_sup_left))))
          exact ⟨hideal, hord', hirr⟩

/-- Ideal soundness of full normal form: `f - normalForm G f ∈ Ideal.span {g | g ∈ G}`. -/
theorem normalForm_sub_mem_ideal {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    f - normalForm G f ∈ Ideal.span {g | g ∈ G} := by
  have h := (normalFormAux_spec G f 0 (fun _ hμ => by simp at hμ)).1
  simpa only [normalForm, add_zero] using h

/-- `normalForm` never increases `leadOrd`. -/
theorem normalForm_leadOrd_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    leadOrd (normalForm G f) ≤ leadOrd f := by
  have h := (normalFormAux_spec G f 0 (fun _ hμ => by simp at hμ)).2.1
  simpa only [normalForm, leadOrd_zero, sup_bot_eq] using h

/-- Exact degree preservation of full normal form under graded order `grLex`:
`polyDeg (normalForm G f) ≤ polyDeg f`. -/
theorem normalForm_polyDeg_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    polyDeg (normalForm G f) ≤ polyDeg f :=
  polyDeg_le_of_leadOrd_le (normalForm_leadOrd_le G f)

/-- Full remainder irreducibility: no monomial in `(normalForm G f).support` is divisible by any
nonzero `g ∈ G`. -/
theorem normalForm_support_irreducible {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (G : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F) :
    ∀ μ ∈ (normalForm G f).support, ∀ g ∈ G, g ≠ 0 → ¬ monoDivides (LM g) μ :=
  (normalFormAux_spec G f 0 (fun _ hμ => by simp at hμ)).2.2

/-- Whenever `headNormalForm G f = 0`, the full normal form `normalForm G f` also vanishes. -/
theorem normalForm_eq_zero_of_headNormalForm_eq_zero {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {G : List (MvPolynomial (Fin n) F)} {f : MvPolynomial (Fin n) F}
    (h : headNormalForm G f = 0) :
    normalForm G f = 0 := by
  dsimp only [normalForm]
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction with
  | h f ih =>
      rw [headNormalForm] at h
      rw [normalFormAux]
      by_cases hf : f = 0
      · simp [hf]
      · simp only [hf, ↓reduceDIte]
        split at h
        · exact absurd h hf
        · rename_i f' hstep
          split
          · rename_i f'' hstep''
            rw [hstep] at hstep''
            injection hstep'' with heq
            subst heq
            exact ih f' (reduceHeadStep_leadOrd_lt hstep) h
          · rename_i hnone
            rw [hstep] at hnone
            cases hnone

end PolynomialReduction

section SPolynomialAndBuchberger

/-- Buchberger's S-polynomial of `f` and `g` over `[Field F]` under `grLex`:
`monomial (lcm - LM f) (LC f)⁻¹ * f - monomial (lcm - LM g) (LC g)⁻¹ * g` (and `0` if either is
zero). -/
noncomputable def sPoly {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  open Classical in
  if f = 0 ∨ g = 0 then 0
  else
    let γ := monoLCM (LM f) (LM g)
    MvPolynomial.monomial (γ - LM f) (LC f)⁻¹ * f -
      MvPolynomial.monomial (γ - LM g) (LC g)⁻¹ * g

/-- `sPoly 0 g = 0`. -/
@[simp] theorem sPoly_zero_left {F : Type} [Field F] {n : Nat}
    (g : MvPolynomial (Fin n) F) : sPoly (0 : MvPolynomial (Fin n) F) g = 0 := by
  classical simp [sPoly]

/-- `sPoly f 0 = 0`. -/
@[simp] theorem sPoly_zero_right {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : sPoly f (0 : MvPolynomial (Fin n) F) = 0 := by
  classical simp [sPoly]

/-- `sPoly f f = 0`. -/
@[simp] theorem sPoly_self {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : sPoly f f = 0 := by
  classical
  dsimp only [sPoly]
  split_ifs <;> simp

/-- Antisymmetry: `sPoly g f = - sPoly f g`. -/
theorem sPoly_swap {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) : sPoly g f = -sPoly f g := by
  classical
  dsimp only [sPoly]
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · simp only [hf, hg, or_self, ↓reduceIte, monoLCM_comm (LM g) (LM f)]
      ring

/-- Leading-term cancellation: for nonzero `f, g`, `sPoly f g` has strictly smaller `leadOrd` than
`monoLCM (LM f) (LM g)`. -/
theorem sPoly_leadOrd_lt {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadOrd (sPoly f g) < ↑((grLex n).toSyn (monoLCM (LM f) (LM g))) := by
  classical
  dsimp only [sPoly]
  simp only [hf, hg, or_self, ↓reduceIte]
  let γ := monoLCM (LM f) (LM g)
  let p₁ := MvPolynomial.monomial (γ - LM f) (LC f)⁻¹ * f
  let p₂ := MvPolynomial.monomial (γ - LM g) (LC g)⁻¹ * g
  have hq1_ne : MvPolynomial.monomial (γ - LM f) (LC f)⁻¹ ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff (γ - LM f)) h0
    simp [MvPolynomial.coeff_monomial] at this
    exact (LC_ne_zero_iff f).mpr hf this
  have hq2_ne : MvPolynomial.monomial (γ - LM g) (LC g)⁻¹ ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff (γ - LM g)) h0
    simp [MvPolynomial.coeff_monomial] at this
    exact (LC_ne_zero_iff g).mpr hg this
  have hLM1 : LM p₁ = γ := by
    dsimp only [p₁]
    rw [LM_mul hq1_ne hf, LM_monomial _ (inv_ne_zero ((LC_ne_zero_iff f).mpr hf)),
      monoDivides_tsub_add (monoDivides_lcm_left (LM f) (LM g))]
  have hLM2 : LM p₂ = γ := by
    dsimp only [p₂]
    rw [LM_mul hq2_ne hg, LM_monomial _ (inv_ne_zero ((LC_ne_zero_iff g).mpr hg)),
      monoDivides_tsub_add (monoDivides_lcm_right (LM f) (LM g))]
  have hLC1 : LC p₁ = 1 := by
    dsimp only [p₁]
    rw [LC_mul, LC_monomial, inv_mul_cancel₀ ((LC_ne_zero_iff f).mpr hf)]
  have hLC2 : LC p₂ = 1 := by
    dsimp only [p₂]
    rw [LC_mul, LC_monomial, inv_mul_cancel₀ ((LC_ne_zero_iff g).mpr hg)]
  change leadOrd (p₁ - p₂) < ↑((grLex n).toSyn γ)
  by_cases hsub : p₁ - p₂ = 0
  · rw [hsub, leadOrd_zero]; exact WithBot.bot_lt_coe _
  · rw [leadOrd_of_ne_zero hsub, WithBot.coe_lt_coe]
    have hle : (grLex n).toSyn (LM (p₁ - p₂)) ≤ (grLex n).toSyn γ := by
      have h1 := LM_sub_le p₁ p₂
      rw [hLM1, hLM2, sup_idem] at h1
      exact h1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hLM_eq : LM (p₁ - p₂) = γ := (grLex n).toSyn.injective heq
    have hc : (p₁ - p₂).coeff (LM (p₁ - p₂)) = 0 := by
      rw [hLM_eq, MvPolynomial.coeff_sub]
      have c1 : p₁.coeff γ = 1 := by rw [← hLM1]; exact hLC1
      have c2 : p₂.coeff γ = 1 := by rw [← hLM2]; exact hLC2
      rw [c1, c2, sub_self]
    exact (LC_ne_zero_iff (p₁ - p₂)).mpr hsub hc

/-- Exact degree bound: `polyDeg (sPoly f g) ≤ monoDeg (monoLCM (LM f) (LM g))`. -/
theorem sPoly_polyDeg_le {F : Type} [Field F] {n : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyDeg (sPoly f g) ≤ monoDeg (monoLCM (LM f) (LM g)) := by
  by_cases hs : sPoly f g = 0
  · rw [hs]; simp [polyDeg]
  · have hlt := sPoly_leadOrd_lt hf hg
    rw [leadOrd_of_ne_zero hs, WithBot.coe_lt_coe] at hlt
    rw [← monoDeg_LM_eq_polyDeg]
    exact monoDeg_le_of_grLexLe (le_of_lt hlt)

/-- Ideal membership: `sPoly f g ∈ Ideal.span {f, g}`. -/
theorem sPoly_mem_ideal {F : Type} [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    sPoly f g ∈ Ideal.span ({f, g} : Set (MvPolynomial (Fin n) F)) := by
  classical
  dsimp only [sPoly]
  split_ifs
  · exact Ideal.zero_mem _
  · refine Ideal.sub_mem _ ?_ ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert f {g}))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem f rfl))

/-- Syzygy cancellation lemma: if `m₁ + LM g₁ = M = m₂ + LM g₂` with `g₁, g₂ ≠ 0`, then
`monomial m₁ (LC g₁)⁻¹ * g₁ - monomial m₂ (LC g₂)⁻¹ * g₂` is a monomial multiple of `sPoly g₁ g₂`
by `M - monoLCM (LM g₁) (LM g₂)`. -/
theorem syzygy_pair_eq_mul_sPoly {F : Type} [Field F] {n : Nat}
    {g₁ g₂ : MvPolynomial (Fin n) F} {m₁ m₂ M : Fin n →₀ Nat}
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hm₁ : m₁ + LM g₁ = M) (hm₂ : m₂ + LM g₂ = M) :
    MvPolynomial.monomial m₁ (LC g₁)⁻¹ * g₁ - MvPolynomial.monomial m₂ (LC g₂)⁻¹ * g₂ =
      MvPolynomial.monomial (M - monoLCM (LM g₁) (LM g₂)) 1 * sPoly g₁ g₂ := by
  classical
  let γ := monoLCM (LM g₁) (LM g₂)
  have h1 : LM g₁ ≤ M := by rw [← hm₁]; exact le_add_left (le_refl _)
  have h2 : LM g₂ ≤ M := by rw [← hm₂]; exact le_add_left (le_refl _)
  have hγM : γ ≤ M := monoLCM_le_iff.mpr ⟨h1, h2⟩
  have hsub1 : (M - γ) + (γ - LM g₁) = m₁ := by
    have ha : (M - γ) + (γ - LM g₁) + LM g₁ = m₁ + LM g₁ := by
      rw [add_assoc, monoDivides_tsub_add (monoDivides_lcm_left (LM g₁) (LM g₂)),
        monoDivides_tsub_add hγM, hm₁]
    exact add_right_cancel ha
  have hsub2 : (M - γ) + (γ - LM g₂) = m₂ := by
    have ha : (M - γ) + (γ - LM g₂) + LM g₂ = m₂ + LM g₂ := by
      rw [add_assoc, monoDivides_tsub_add (monoDivides_lcm_right (LM g₁) (LM g₂)),
        monoDivides_tsub_add hγM, hm₂]
    exact add_right_cancel ha
  dsimp only [sPoly]
  simp only [hg₁, hg₂, or_self, ↓reduceIte, mul_sub, ← mul_assoc, MvPolynomial.monomial_mul_monomial,
    one_mul]
  change _ = MvPolynomial.monomial ((M - γ) + (γ - LM g₁)) (LC g₁)⁻¹ * g₁ -
    MvPolynomial.monomial ((M - γ) + (γ - LM g₂)) (LC g₂)⁻¹ * g₂
  rw [hsub1, hsub2]

/-- A finite list of polynomials `G` is **degree-`d` S-polynomial closed** if every pair of nonzero
elements in `G` whose LCM has degree at most `d` has S-polynomial head-reducing to `0` modulo `G`. -/
def IsDegSPolyClosed {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (d : Nat) (G : List (MvPolynomial (Fin n) F)) : Prop :=
  ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ 0 → g₂ ≠ 0 →
    monoDeg (monoLCM (LM g₁) (LM g₂)) ≤ d → headNormalForm G (sPoly g₁ g₂) = 0

-- Internal helper: given a `PolyRep G M f` where `leadOrd f < ↑((grLex n).toSyn M)` (so the
-- leading terms at `M` cancel) and `IsDegSPolyClosed d G` with `monoDeg M ≤ d`, produce a
-- representation whose every term has leading monomial strictly below `M` in `grLex`.
private theorem polyRep_strict_of_cancel {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {d : Nat} {G : List (MvPolynomial (Fin n) F)} (hclosed : IsDegSPolyClosed d G)
    {M : Fin n →₀ Nat} (hMdeg : monoDeg M ≤ d) {f : MvPolynomial (Fin n) F}
    (hrep : PolyRep G M f) (hlt : leadOrd f < ↑((grLex n).toSyn M)) :
    ∃ ts' : List (RepTerm F n),
      f = repTermSum ts' ∧
      ∀ t ∈ ts', t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLt (t.mono + LM t.gen) M := by
  classical
  rcases hrep with ⟨ts, hf_eq, hts⟩
  let top := ts.filter fun t => decide (t.mono + LM t.gen = M)
  let low := ts.filter fun t => !decide (t.mono + LM t.gen = M)
  have hsplit : repTermSum ts = repTermSum top + repTermSum low := by
    dsimp only [top, low, repTermSum]
    clear hf_eq hts top low
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.filter_cons]
        by_cases h : t.mono + LM t.gen = M
        · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, List.sum_cons, ih, add_assoc]
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, List.sum_cons, ih]
          ring
  have htop_spec : ∀ t ∈ top, t.gen ∈ G ∧ t.gen ≠ 0 ∧ t.mono + LM t.gen = M := by
    intro t ht
    have hm := List.mem_filter.mp ht
    obtain ⟨h1, h2, _⟩ := hts t hm.1
    exact ⟨h1, h2, of_decide_eq_true hm.2⟩
  have hlow_strict : ∀ t ∈ low, t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLt (t.mono + LM t.gen) M := by
    intro t ht
    have hm := List.mem_filter.mp ht
    obtain ⟨h1, h2, h3⟩ := hts t hm.1
    have hne : t.mono + LM t.gen ≠ M := by
      have hb := hm.2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact hb
    exact ⟨h1, h2, lt_of_le_of_ne h3 (fun heq => hne ((grLex n).toSyn.injective heq))⟩
  have hcoeff_low : (repTermSum low).coeff M = 0 := by
    have hlt_low_gen : ∀ l : List (RepTerm F n),
        (∀ t ∈ l, t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLt (t.mono + LM t.gen) M) →
        leadOrd (repTermSum l) < ↑((grLex n).toSyn M) := by
      intro l
      induction l with
      | nil => intro _; simp [repTermSum, WithBot.bot_lt_coe]
      | cons t rest ih =>
          intro hl
          simp only [repTermSum, List.map_cons, List.sum_cons]
          refine lt_of_le_of_lt (leadOrd_add_le _ _)
            (sup_lt_iff.mpr ⟨?_, ih fun u hu => hl u (List.mem_cons_of_mem t hu)⟩)
          obtain ⟨_, hgnz, hlt_t⟩ := hl t List.mem_cons_self
          by_cases hc : t.coeff = 0
          · simp [hc, WithBot.bot_lt_coe]
          · have hm_ne : MvPolynomial.monomial t.mono t.coeff ≠ 0 := by
              intro h0
              have := congrArg (fun p => p.coeff t.mono) h0
              simp [MvPolynomial.coeff_monomial] at this
              exact hc this
            rw [leadOrd_of_ne_zero (mul_ne_zero hm_ne hgnz), WithBot.coe_lt_coe,
              LM_mul hm_ne hgnz, LM_monomial _ hc]
            exact hlt_t
    have hlt_low := hlt_low_gen low hlow_strict
    by_contra hnz
    have hmem : M ∈ (repTermSum low).support := MvPolynomial.mem_support_iff.mpr hnz
    have hlow_ne : repTermSum low ≠ 0 := by intro h0; rw [h0] at hmem; simp at hmem
    have hle := grLexLe_LM_of_mem_support hmem
    rw [leadOrd_of_ne_zero hlow_ne, WithBot.coe_lt_coe] at hlt_low
    exact not_lt_of_ge hle hlt_low
  have hcoeff_f : f.coeff M = 0 := by
    by_contra hnz
    have hmem : M ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
    have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hmem; simp at hmem
    have hle := grLexLe_LM_of_mem_support hmem
    rw [leadOrd_of_ne_zero hf_ne, WithBot.coe_lt_coe] at hlt
    exact not_lt_of_ge hle hlt
  have hcoeff_top : (repTermSum top).coeff M = 0 := by
    rw [hf_eq, hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_low, add_zero] at hcoeff_f
    exact hcoeff_f
  -- Compute the coefficient at `M` of any list of top terms.
  have htop_coeff_sum : ∀ (l : List (RepTerm F n)),
      (∀ t ∈ l, t.gen ≠ 0 ∧ t.mono + LM t.gen = M) →
      (repTermSum l).coeff M = (l.map fun t => t.coeff * LC t.gen).sum := by
    intro l
    induction l with
    | nil => intro _; simp [repTermSum]
    | cons t rest ih =>
        intro hl
        obtain ⟨hgnz, htm⟩ := hl t List.mem_cons_self
        rw [repTermSum, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, List.map_cons, List.sum_cons]
        have hrest := ih fun u hu => hl u (List.mem_cons_of_mem t hu)
        dsimp only [repTermSum] at hrest
        rw [hrest]
        congr 1
        by_cases hc : t.coeff = 0
        · simp [hc]
        · have hm_ne : MvPolynomial.monomial t.mono t.coeff ≠ 0 := by
            intro h0
            have := congrArg (fun p => p.coeff t.mono) h0
            simp [MvPolynomial.coeff_monomial] at this
            exact hc this
          have hLM : LM (MvPolynomial.monomial t.mono t.coeff * t.gen) = M := by
            rw [LM_mul hm_ne hgnz, LM_monomial _ hc, htm]
          have hLC : LC (MvPolynomial.monomial t.mono t.coeff * t.gen) = t.coeff * LC t.gen := by
            rw [LC_mul, LC_monomial]
          rw [← hLM]
          exact hLC
  -- Express `repTermSum top` using syzygy S-polynomials relative to its head term `t₀`.
  have htop_strict : ∃ ts_top : List (RepTerm F n),
      repTermSum top = repTermSum ts_top ∧
      ∀ t ∈ ts_top, t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLt (t.mono + LM t.gen) M := by
    cases htop_eq : top with
    | nil => exact ⟨[], by simp [repTermSum], fun _ h => nomatch h⟩
    | cons t₀ rest =>
        rw [htop_eq] at htop_spec hcoeff_top
        obtain ⟨hg₀_mem, hg₀_nz, hm₀⟩ := htop_spec t₀ List.mem_cons_self
        have hlc₀ : LC t₀.gen ≠ 0 := (LC_ne_zero_iff t₀.gen).mpr hg₀_nz
        have hsum0 : (t₀.coeff * LC t₀.gen) + (rest.map fun t => t.coeff * LC t.gen).sum = 0 := by
          have h := htop_coeff_sum (t₀ :: rest) fun t ht =>
            let ⟨_, h2, h3⟩ := htop_spec t ht; ⟨h2, h3⟩
          rw [List.map_cons, List.sum_cons] at h
          rw [← h, hcoeff_top]
        -- Helper: for any term `t` in `rest`, the pair difference with `t₀` has a strict `< M` rep.
        have hpair_strict : ∀ t ∈ rest,
            ∃ ts_p : List (RepTerm F n),
              (MvPolynomial.monomial t.mono t.coeff * t.gen -
                MvPolynomial.monomial t₀.mono ((t.coeff * LC t.gen) * (LC t₀.gen)⁻¹) * t₀.gen) =
                repTermSum ts_p ∧
              ∀ u ∈ ts_p, u.gen ∈ G ∧ u.gen ≠ 0 ∧ grLexLt (u.mono + LM u.gen) M := by
          intro t ht
          obtain ⟨hgt_mem, hgt_nz, hmt⟩ := htop_spec t (List.mem_cons_of_mem t₀ ht)
          have hlct : LC t.gen ≠ 0 := (LC_ne_zero_iff t.gen).mpr hgt_nz
          let c : F := t.coeff * LC t.gen
          have hscale : MvPolynomial.monomial t.mono t.coeff * t.gen -
              MvPolynomial.monomial t₀.mono (c * (LC t₀.gen)⁻¹) * t₀.gen =
              c • (MvPolynomial.monomial t.mono (LC t.gen)⁻¹ * t.gen -
                MvPolynomial.monomial t₀.mono (LC t₀.gen)⁻¹ * t₀.gen) := by
            rw [smul_sub, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
              ← mul_assoc, ← mul_assoc, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial]
            congr 2
            dsimp only [c]
            rw [mul_assoc, mul_inv_cancel₀ hlct, mul_one]
          rw [hscale, syzygy_pair_eq_mul_sPoly hgt_nz hg₀_nz hmt hm₀]
          let γ := monoLCM (LM t.gen) (LM t₀.gen)
          have hγ_le_M : γ ≤ M := monoLCM_le_iff.mpr
            ⟨by rw [← hmt]; exact le_add_left (le_refl _),
             by rw [← hm₀]; exact le_add_left (le_refl _)⟩
          have hγ_deg : monoDeg γ ≤ d := le_trans (monoDeg_le_of_le hγ_le_M) hMdeg
          have hsp0 : headNormalForm G (sPoly t.gen t₀.gen) = 0 :=
            hclosed t.gen hgt_mem t₀.gen hg₀_mem hgt_nz hg₀_nz hγ_deg
          by_cases hsp_zero : sPoly t.gen t₀.gen = 0
          · refine ⟨[], ?_, fun _ h => nomatch h⟩
            simp [hsp_zero, repTermSum]
          · have hrep_sp : PolyRep G (LM (sPoly t.gen t₀.gen)) (sPoly t.gen t₀.gen) :=
              polyRep_of_headNormalForm_eq_zero hsp0
            have hrep_mul := polyRep_smul c (polyRep_mul_monomial (M - γ) 1 hrep_sp)
            rcases hrep_mul with ⟨ts_p, hsum_p, hts_p⟩
            refine ⟨ts_p, hsum_p, fun u hu => ?_⟩
            obtain ⟨hu1, hu2, hu3⟩ := hts_p u hu
            refine ⟨hu1, hu2, ?_⟩
            have hlt_sp : grLexLt (LM (sPoly t.gen t₀.gen)) γ := by
              have hlo := sPoly_leadOrd_lt hgt_nz hg₀_nz
              rw [leadOrd_of_ne_zero hsp_zero, WithBot.coe_lt_coe] at hlo
              exact hlo
            have hlt_shift : grLexLt ((M - γ) + LM (sPoly t.gen t₀.gen)) ((M - γ) + γ) :=
              grLexLt_add_left (M - γ) hlt_sp
            rw [monoDivides_tsub_add hγ_le_M] at hlt_shift
            exact lt_of_le_of_lt hu3 hlt_shift
        -- Sum the pair decompositions over `rest` and cancel the residual `t₀` term using `hsum0`.
        have hrest_decomp : ∀ (l : List (RepTerm F n)),
            (∀ t ∈ l, ∃ ts_p : List (RepTerm F n),
              (MvPolynomial.monomial t.mono t.coeff * t.gen -
                MvPolynomial.monomial t₀.mono ((t.coeff * LC t.gen) * (LC t₀.gen)⁻¹) * t₀.gen) =
                repTermSum ts_p ∧
              ∀ u ∈ ts_p, u.gen ∈ G ∧ u.gen ≠ 0 ∧ grLexLt (u.mono + LM u.gen) M) →
            ∃ ts_l : List (RepTerm F n),
              (repTermSum l -
                MvPolynomial.monomial t₀.mono
                  ((l.map fun t => t.coeff * LC t.gen).sum * (LC t₀.gen)⁻¹) * t₀.gen) =
                repTermSum ts_l ∧
              ∀ u ∈ ts_l, u.gen ∈ G ∧ u.gen ≠ 0 ∧ grLexLt (u.mono + LM u.gen) M := by
          intro l
          induction l with
          | nil =>
              intro _
              refine ⟨[], ?_, fun _ h => nomatch h⟩
              simp [repTermSum]
          | cons t rs ih =>
              intro hl
              obtain ⟨ts_p, hsp, hts_p⟩ := hl t List.mem_cons_self
              obtain ⟨ts_r, hsr, hts_r⟩ := ih fun x hx => hl x (List.mem_cons_of_mem t hx)
              refine ⟨ts_p ++ ts_r, ?_, fun u hu => ?_⟩
              · rw [repTermSum, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                  add_mul, map_add, add_mul]
                have heq :
                    (MvPolynomial.monomial t.mono t.coeff * t.gen + repTermSum rs) -
                      (MvPolynomial.monomial t₀.mono (t.coeff * LC t.gen * (LC t₀.gen)⁻¹) * t₀.gen +
                       MvPolynomial.monomial t₀.mono
                         ((rs.map fun x => x.coeff * LC x.gen).sum * (LC t₀.gen)⁻¹) * t₀.gen) =
                    (MvPolynomial.monomial t.mono t.coeff * t.gen -
                      MvPolynomial.monomial t₀.mono (t.coeff * LC t.gen * (LC t₀.gen)⁻¹) * t₀.gen) +
                    (repTermSum rs -
                      MvPolynomial.monomial t₀.mono
                        ((rs.map fun x => x.coeff * LC x.gen).sum * (LC t₀.gen)⁻¹) * t₀.gen) := by
                  ring
                change (MvPolynomial.monomial t.mono t.coeff * t.gen + repTermSum rs) - _ = _
                rw [heq, hsp, hsr]
                simp [repTermSum]
              · rcases List.mem_append.mp hu with h | h
                · exact hts_p u h
                · exact hts_r u h
        obtain ⟨ts_top, htop_eq_sum, htop_strict_all⟩ := hrest_decomp rest hpair_strict
        refine ⟨ts_top, ?_, htop_strict_all⟩
        rw [← htop_eq_sum]
        have hcoef_eq : (rest.map fun t => t.coeff * LC t.gen).sum * (LC t₀.gen)⁻¹ = -t₀.coeff := by
          have hneg : (rest.map fun t => t.coeff * LC t.gen).sum = -(t₀.coeff * LC t₀.gen) :=
            eq_neg_of_add_eq_zero_right hsum0
          rw [hneg, neg_mul, mul_assoc, mul_inv_cancel₀ hlc₀, mul_one]
        rw [hcoef_eq, repTermSum, List.map_cons, List.sum_cons]
        change MvPolynomial.monomial t₀.mono t₀.coeff * t₀.gen + repTermSum rest =
          repTermSum rest - MvPolynomial.monomial t₀.mono (-t₀.coeff) * t₀.gen
        rw [map_neg]
        ring
  obtain ⟨ts_top, htop_sum, htop_all⟩ := htop_strict
  refine ⟨ts_top ++ low, ?_, fun u hu => ?_⟩
  · rw [hf_eq, hsplit, htop_sum]
    simp [repTermSum]
  · rcases List.mem_append.mp hu with h | h
    · exact htop_all u h
    · exact hlow_strict u h

/-- **Degree-`d` Buchberger Criterion (`degreeBounded_buchberger_criterion`):**
If `G` is degree-`d` S-polynomial closed (`IsDegSPolyClosed d G`), then every polynomial `f`
admitting a representation `PolyRep G M f` with `monoDeg M ≤ d` head-reduces (and full-reduces) to
`0` modulo `G`. -/
theorem degreeBounded_buchberger_criterion {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {d : Nat} {G : List (MvPolynomial (Fin n) F)} (hclosed : IsDegSPolyClosed d G) :
    ∀ (M : Fin n →₀ Nat), monoDeg M ≤ d →
      ∀ (f : MvPolynomial (Fin n) F), PolyRep G M f →
        headNormalForm G f = 0 ∧ normalForm G f = 0 := by
  intro M
  induction M using (grLexLt_wellFounded n).induction with
  | h M ih =>
      intro hMdeg f hrep
      have hhead : headNormalForm G f = 0 := by
        by_cases hf : f = 0
        · rw [hf, headNormalForm_zero]
        · have hlo_le : leadOrd f ≤ ↑((grLex n).toSyn M) := polyRep_leadOrd_le hrep
          -- Helper: from a strict `< M` representation of `p`, deduce `headNormalForm G p = 0`.
          have hfrom_strict : ∀ (p : MvPolynomial (Fin n) F) (ts' : List (RepTerm F n)),
              p = repTermSum ts' →
              (∀ t ∈ ts', t.gen ∈ G ∧ t.gen ≠ 0 ∧ grLexLt (t.mono + LM t.gen) M) →
              headNormalForm G p = 0 := by
            intro p ts' hp_eq hts'
            cases ts' with
            | nil =>
                rw [hp_eq]
                simp [repTermSum]
            | cons t₀ rest =>
                -- Find the maximum `t.mono + LM t.gen` in `t₀ :: rest`, strictly `< M`.
                have hmax : ∀ (a : RepTerm F n) (l : List (RepTerm F n)),
                    (∀ t ∈ a :: l, grLexLt (t.mono + LM t.gen) M) →
                    ∃ M' : Fin n →₀ Nat, grLexLt M' M ∧
                      ∀ t ∈ a :: l, grLexLe (t.mono + LM t.gen) M' := by
                  intro a l
                  induction l generalizing a with
                  | nil =>
                      intro h
                      refine ⟨a.mono + LM a.gen, h a List.mem_cons_self, fun t ht => ?_⟩
                      rw [List.mem_singleton] at ht; subst ht; exact grLexLe_refl _
                  | cons b bs ihb =>
                      intro h
                      obtain ⟨M₁, hM₁_lt, hM₁_le⟩ := ihb b fun t ht =>
                        h t (List.mem_cons_of_mem a ht)
                      have ha_lt := h a List.mem_cons_self
                      by_cases hcmp : grLexLe (a.mono + LM a.gen) M₁
                      · refine ⟨M₁, hM₁_lt, fun t ht => ?_⟩
                        rcases List.mem_cons.mp ht with rfl | htl
                        · exact hcmp
                        · exact hM₁_le t htl
                      · have hM₁_le_a : grLexLe M₁ (a.mono + LM a.gen) := le_of_not_ge hcmp
                        refine ⟨a.mono + LM a.gen, ha_lt, fun t ht => ?_⟩
                        rcases List.mem_cons.mp ht with rfl | htl
                        · exact grLexLe_refl _
                        · exact grLexLe_trans (hM₁_le t htl) hM₁_le_a
                obtain ⟨M', hM'_lt, hM'_le⟩ := hmax t₀ rest fun t ht => (hts' t ht).2.2
                have hM'_deg : monoDeg M' ≤ d :=
                  le_trans (monoDeg_le_of_grLexLe (grLexLe_of_lt hM'_lt)) hMdeg
                exact (ih M' hM'_lt hM'_deg p ⟨t₀ :: rest, hp_eq, fun t ht =>
                  ⟨(hts' t ht).1, (hts' t ht).2.1, hM'_le t ht⟩⟩).1
          by_cases hlt : leadOrd f < ↑((grLex n).toSyn M)
          · obtain ⟨ts', hsum', hts'⟩ := polyRep_strict_of_cancel hclosed hMdeg hrep hlt
            exact hfrom_strict f ts' hsum' hts'
          · have heq_lo : leadOrd f = ↑((grLex n).toSyn M) := le_antisymm hlo_le (le_of_not_gt hlt)
            rw [leadOrd_of_ne_zero hf, WithBot.coe_inj] at heq_lo
            have hLM_eq : LM f = M := (grLex n).toSyn.injective heq_lo
            -- Since `f.coeff M ≠ 0`, at least one term in `hrep` has `t.mono + LM t.gen = M`,
            -- so `LM t.gen ≤ M = LM f`, hence `reduceHeadStep G f` succeeds.
            have hex_div : ∃ g ∈ G, g ≠ 0 ∧ monoDivides (LM g) (LM f) := by
              rcases hrep with ⟨ts, hf_eq, hts⟩
              by_contra hno
              push Not at hno
              have hzero : f.coeff M = 0 := by
                rw [hf_eq]
                clear hf_eq hf heq_lo hlo_le hlt
                induction ts with
                | nil => simp [repTermSum]
                | cons t rest ih =>
                    rw [repTermSum, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
                      Finsupp.add_apply]
                    have hrest := ih fun u hu => hts u (List.mem_cons_of_mem t hu)
                    dsimp only [repTermSum] at hrest
                    rw [hrest, add_zero]
                    obtain ⟨hg_mem, hg_nz, htle⟩ := hts t List.mem_cons_self
                    have hstrict : grLexLt (t.mono + LM t.gen) M := by
                      refine lt_of_le_of_ne htle fun heq => ?_
                      have hteq : t.mono + LM t.gen = M := (grLex n).toSyn.injective heq
                      have hdiv : monoDivides (LM t.gen) (LM f) := by
                        rw [hLM_eq, ← hteq]; exact le_add_left (le_refl _)
                      exact hno t.gen hg_mem hg_nz hdiv
                    by_cases hc : t.coeff = 0
                    · simp [hc]
                    · by_contra hnz
                      have hmem : M ∈ (MvPolynomial.monomial t.mono t.coeff * t.gen).support :=
                        MvPolynomial.mem_support_iff.mpr hnz
                      have hm_ne : MvPolynomial.monomial t.mono t.coeff ≠ 0 := by
                        intro h0
                        have := congrArg (fun p => p.coeff t.mono) h0
                        simp [MvPolynomial.coeff_monomial] at this
                        exact hc this
                      have hle := grLexLe_LM_of_mem_support hmem
                      rw [LM_mul hm_ne hg_nz, LM_monomial _ hc] at hle
                      exact not_lt_of_ge hle hstrict
              have hnz : f.coeff M ≠ 0 := by
                rw [← hLM_eq]; exact (LC_ne_zero_iff f).mpr hf
              exact hnz hzero
            -- Take one `reduceHeadStep G f = some f'`, yielding `leadOrd f' < M` and `PolyRep G M f'`.
            have hstep_some : ∃ f', reduceHeadStep G f = some f' := by
              classical
              dsimp only [reduceHeadStep]
              simp only [hf, ↓reduceIte]
              cases hfr : findReducer G (LM f) with
              | some g => exact ⟨_, rfl⟩
              | none =>
                  obtain ⟨g, hg_mem, hg_nz, hdiv⟩ := hex_div
                  exact absurd hdiv (findReducer_none_spec hfr g hg_mem hg_nz)
            obtain ⟨f', hstep⟩ := hstep_some
            rw [headNormalForm]
            split
            · rename_i hnone
              rw [hstep] at hnone
              cases hnone
            rename_i f'' hstep''
            rw [hstep] at hstep''
            injection hstep'' with heq
            subst heq
            have hlt_f' : leadOrd f' < ↑((grLex n).toSyn M) := by
              have h1 := reduceHeadStep_leadOrd_lt hstep
              rwa [leadOrd_of_ne_zero hf, hLM_eq] at h1
            have hrep_f' : PolyRep G M f' := by
              classical
              dsimp only [reduceHeadStep] at hstep
              simp only [hf, ↓reduceIte] at hstep
              cases hfr : findReducer G (LM f) with
              | none => rw [hfr] at hstep; cases hstep
              | some g =>
                  rw [hfr] at hstep
                  injection hstep with hf'_eq
                  obtain ⟨hg_mem, hg_nz, hdiv⟩ := findReducer_some_spec hfr
                  rw [← hf'_eq]
                  have hsub_rep : PolyRep G M (MvPolynomial.monomial (LM f - LM g) (LC f / LC g) * g) := by
                    refine ⟨[⟨LC f / LC g, LM f - LM g, g⟩], by simp [repTermSum], fun t ht => ?_⟩
                    rw [List.mem_singleton] at ht; subst ht
                    refine ⟨hg_mem, hg_nz, ?_⟩
                    rw [monoDivides_tsub_add hdiv, hLM_eq]
                    exact grLexLe_refl M
                  exact polyRep_sub hrep hsub_rep
            obtain ⟨ts', hsum', hts'⟩ := polyRep_strict_of_cancel hclosed hMdeg hrep_f' hlt_f'
            exact hfrom_strict f' ts' hsum' hts'
      exact ⟨hhead, normalForm_eq_zero_of_headNormalForm_eq_zero hhead⟩

end SPolynomialAndBuchberger

end PNP.GroebnerMonomialOrderCore
