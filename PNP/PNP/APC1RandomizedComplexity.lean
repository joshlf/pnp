/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.APC1ApproxCountingCore
import PNP.PV1BoundedArithmetic
import PNP.BussS12WitnessingCore
import PNP.HardnessVsRandomnessNW
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Randomized Complexity in Jeřábek's `APC₁` Counting Calculus: Amplification, `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`, NW Bridge

This module develops the randomized-complexity applications of the dual weak pigeonhole principle
and of the surjection-witnessed counting relations from `PNP.APC1ApproxCountingCore`, following
Jeřábek (*Dual weak pigeonhole principle, Boolean complexity, and derandomization*, APAL 129, 2004;
*Approximate counting in bounded arithmetic*, JSL 72, 2007), and connects them to the
Nisan–Wigderson generator of `PNP.HardnessVsRandomnessNW`.

## Architecture

1. **Section 1 — Probabilities as counting certificates and randomized classes.**
   `ProbGe` / `ProbLe` express `Pr_r[D(r) = 1] ≥ num/den` and `≤ num/den` by `CountLe`
   certificates. `InAPC1_prBPP`, `InAPC1_BPP`, `InAPC1_RP`, `InAPC1_coRP`, and `InAPC1_ZPP` define
   the randomized acceptance conditions in this form; `inAPC1_prBPP_iff_err` characterizes
   promise-`BPP` by the size of the error set.
2. **Section 2 — Majority amplification.**
   `manyBad_card_mul_le` is an elementary Chernoff-type bound proved by weighted counting
   (product formula plus Markov's inequality, no binomial coefficients, no reals).
   `apc1_bpp_error_amplification` shows that `12 · t` repetitions with a majority vote reduce
   error `1/3` to `2^(-t)`; `rp_error_amplification` is the one-sided analogue, and
   `bpp_advice_string_exists` is Adleman's theorem (one tuple of random strings is correct on
   all inputs of a given length).
3. **Section 3 — Lautemann shift covering and `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`.**
   `lautemann_cover_of_avoid` shows that any tuple of shifts outside the image of the explicit
   Lautemann map covers the whole space, so a dual weak pigeonhole witness instantiates the
   `∃ s ∀ y` block; `apc1_sipser_gacs_lautemann_shift_cover` gives both halves of Lautemann's
   lemma, and `bpp_subset_sigma2_pi2_via_apc1` combines them with amplification into explicit
   `Σ₂` and `Π₂` normal forms.
4. **Section 4 — Hardness, Nisan–Wigderson sampling, and derandomization.**
   `dwphp_witness_yields_hard_truth_table` shows that every dual weak pigeonhole witness of the
   number-coded truth-table generator `ttGenNat` is a truth table of high `B₂`-circuit
   complexity. `prg_sampling_approx_counts` turns any pseudorandom generator into an approximate
   counter in the sense of `ApproxCardAdd`, and `apc1_hard_function_derandomizes_prBPP` combines
   this with the Nisan–Wigderson construction under an explicit average-case hardness hypothesis.
5. **Section 5 — Grand synthesis** (`apc1_approx_counting_and_randomized_synthesis`).

## Scope Notes

- **Standard-model statements.** The predicates `InAPC1_*` phrase acceptance probabilities through
  the surjection certificates in which `APC₁` expresses approximate counting, but every theorem of
  Sections 1–4 is a statement about finite sets and functions in the standard model. None of them
  is a derivation in `APC1Proof`; the only syntactic statements in the synthesis are those imported
  from `PNP.APC1ApproxCountingCore`.
- **Resource bounds.** A randomized procedure is an arbitrary Boolean function of an input and a
  random string; uniform polynomial-time bounds are not modeled. The `Σ₂` / `Π₂` normal forms are
  given by explicit verifiers that make polynomially many evaluations of the given procedure.
  Circuit-size bounds enter only through `B2Circuit` in Section 4.
- **Hardness hypotheses.** Derandomization is conditional on the average-case hardness hypothesis
  `IsAvgCaseHardB2`. `dWPHP` yields worst-case hard truth tables unconditionally
  (`dwphp_yields_hard_truth_table`); the worst-case to average-case amplification step is not
  composed here, and no unconditional statement `prBPP = prP` is claimed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.APC1RandomizedComplexity

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.APC1ApproxCounting
open PNP.NearMaxCircuitAndLinearBounds
open PNP.HardnessVsRandomnessNW

/-! ## Section 1: Acceptance Probabilities as Counting Certificates and Randomized Classes -/

section Probability

variable {R : Type} [Fintype R] [DecidableEq R] {ι : Type}

/-- The set of random strings accepted by a Boolean test `D`. -/
def acceptSet (D : R → Bool) : Finset R :=
  Finset.univ.filter (fun r => D r = true)

/-- Membership in the accepting set. -/
theorem mem_acceptSet {D : R → Bool} {r : R} : r ∈ acceptSet D ↔ D r = true := by
  simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in the complement of the accepting set. -/
theorem mem_compl_acceptSet {D : R → Bool} {r : R} : r ∈ (acceptSet D)ᶜ ↔ D r = false := by
  rw [Finset.mem_compl, mem_acceptSet, Bool.not_eq_true]

/-- **`Pr_r[D(r) = 1] ≥ num / den` as a counting certificate.** There is a surjection from `den`
copies of the accepting set onto the interval `[0, num · |R|)`. -/
def ProbGe (D : R → Bool) (num den : Nat) : Prop :=
  CountLe (Finset.range (num * Fintype.card R)) (acceptSet D ×ˢ Finset.range den) 1 0

/-- **`Pr_r[D(r) = 1] ≤ num / den` as a counting certificate.** There is a surjection from the
interval `[0, num · |R|)` onto `den` copies of the accepting set. -/
def ProbLe (D : R → Bool) (num den : Nat) : Prop :=
  CountLe (acceptSet D ×ˢ Finset.range den) (Finset.range (num * Fintype.card R)) 1 0

/-- Standard-model reading of `ProbGe`: `num · |R| ≤ den · |accept|`. -/
theorem probGe_iff (D : R → Bool) (num den : Nat) :
    ProbGe D num den ↔ num * Fintype.card R ≤ den * (acceptSet D).card := by
  unfold ProbGe
  rw [countLe_iff, Finset.card_range, Finset.card_product, Finset.card_range, Nat.mul_one,
    Nat.mul_one, Nat.add_zero, Nat.mul_comm (acceptSet D).card den]

/-- Standard-model reading of `ProbLe`: `den · |accept| ≤ num · |R|`. -/
theorem probLe_iff [Inhabited R] (D : R → Bool) (num den : Nat) :
    ProbLe D num den ↔ den * (acceptSet D).card ≤ num * Fintype.card R := by
  unfold ProbLe
  rw [countLe_iff, Finset.card_range, Finset.card_product, Finset.card_range, Nat.mul_one,
    Nat.mul_one, Nat.add_zero, Nat.mul_comm (acceptSet D).card den]

/-- The set of random strings on which the randomized procedure `M` errs on input `x`. -/
def errSet (M : ι → R → Bool) (L : ι → Bool) (x : ι) : Finset R :=
  Finset.univ.filter (fun r => M x r ≠ L x)

/-- On a yes-instance the error set is the complement of the accepting set. -/
theorem errSet_eq_of_true {M : ι → R → Bool} {L : ι → Bool} {x : ι} (hL : L x = true) :
    errSet M L x = (acceptSet (M x))ᶜ := by
  ext r
  simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hL, mem_compl_acceptSet]
  cases M x r <;> simp

/-- On a no-instance the error set is the accepting set. -/
theorem errSet_eq_of_false {M : ι → R → Bool} {L : ι → Bool} {x : ι} (hL : L x = false) :
    errSet M L x = acceptSet (M x) := by
  ext r
  simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hL, mem_acceptSet]
  cases M x r <;> simp

/-- **Promise-`BPP` in the `APC₁` counting formulation.** The randomized procedure `M` (a Boolean
function of an input `x` and a random string `r ∈ R`) decides `L` on the promise `prom` with
two-sided error `1/3`, where both probability bounds are expressed by surjection certificates:
yes-instances satisfy `Pr ≥ 2/3`, no-instances satisfy `Pr ≤ 1/3`. Resource bounds on `M` are not
part of this predicate. -/
def InAPC1_prBPP (M : ι → R → Bool) (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x → (L x = true → ProbGe (M x) 2 3) ∧ (L x = false → ProbLe (M x) 1 3)

/-- **`BPP` in the `APC₁` counting formulation:** promise-`BPP` with the trivial promise. -/
def InAPC1_BPP (M : ι → R → Bool) (L : ι → Bool) : Prop :=
  InAPC1_prBPP M (fun _ => True) L

/-- **`RP` in the `APC₁` counting formulation:** yes-instances are accepted with probability at
least `1/2`, no-instances are never accepted. -/
def InAPC1_RP (M : ι → R → Bool) (L : ι → Bool) : Prop :=
  ∀ x, (L x = true → ProbGe (M x) 1 2) ∧ (L x = false → ProbLe (M x) 0 1)

/-- **`coRP` in the `APC₁` counting formulation:** yes-instances are always accepted,
no-instances are accepted with probability at most `1/2`. -/
def InAPC1_coRP (M : ι → R → Bool) (L : ι → Bool) : Prop :=
  ∀ x, (L x = true → ProbGe (M x) 1 1) ∧ (L x = false → ProbLe (M x) 1 2)

/-- **`ZPP` in the `APC₁` counting formulation:** a one-sided-error procedure for `L` together with
a one-sided-error procedure for its complement (`ZPP = RP ∩ coRP`). -/
def InAPC1_ZPP (M₁ M₂ : ι → R → Bool) (L : ι → Bool) : Prop :=
  InAPC1_RP M₁ L ∧ InAPC1_coRP M₂ L

/-- Accepting and rejecting random strings partition `R`. -/
theorem acceptSet_card_add_compl (D : R → Bool) :
    (acceptSet D).card + (acceptSet D)ᶜ.card = Fintype.card R :=
  Finset.card_add_card_compl (acceptSet D)

/-- **Error-set characterization of promise-`BPP`.** `InAPC1_prBPP M prom L` holds exactly when on
every promised input at most a third of the random strings lead to a wrong answer. -/
theorem inAPC1_prBPP_iff_err [Inhabited R] (M : ι → R → Bool) (prom : ι → Prop) (L : ι → Bool) :
    InAPC1_prBPP M prom L ↔ ∀ x, prom x → 3 * (errSet M L x).card ≤ Fintype.card R := by
  constructor
  · intro h x hx
    have hsum := acceptSet_card_add_compl (M x)
    cases hL : L x with
    | true =>
        have h1 := (probGe_iff (M x) 2 3).mp ((h x hx).1 hL)
        rw [errSet_eq_of_true hL]
        omega
    | false =>
        have h1 := (probLe_iff (M x) 1 3).mp ((h x hx).2 hL)
        rw [errSet_eq_of_false hL]
        omega
  · intro h x hx
    have hsum := acceptSet_card_add_compl (M x)
    have he := h x hx
    refine ⟨fun hL => (probGe_iff (M x) 2 3).mpr ?_, fun hL => (probLe_iff (M x) 1 3).mpr ?_⟩
    · rw [errSet_eq_of_true hL] at he
      omega
    · rw [errSet_eq_of_false hL] at he
      omega

/-- Every `RP` procedure never accepts a no-instance: its accepting set is empty there. -/
theorem inAPC1_RP_no_false_positive [Inhabited R] {M : ι → R → Bool} {L : ι → Bool}
    (h : InAPC1_RP M L) {x : ι} (hL : L x = false) (r : R) : M x r = false := by
  have h1 := (probLe_iff (M x) 0 1).mp ((h x).2 hL)
  rw [Nat.zero_mul, Nat.one_mul] at h1
  have h0 : (acceptSet (M x)).card = 0 := Nat.le_zero.mp h1
  have hempty : acceptSet (M x) = ∅ := Finset.card_eq_zero.mp h0
  cases hM : M x r with
  | false => rfl
  | true =>
      have hmem : r ∈ acceptSet (M x) := mem_acceptSet.mpr hM
      rw [hempty] at hmem
      exact absurd hmem (Finset.notMem_empty r)

/-- A `ZPP` pair of procedures is consistent: whenever the `RP` procedure accepts, the answer is
"yes", and whenever the `coRP` procedure rejects, the answer is "no". -/
theorem inAPC1_ZPP_certified [Inhabited R] {M₁ M₂ : ι → R → Bool} {L : ι → Bool}
    (h : InAPC1_ZPP M₁ M₂ L) (x : ι) (r : R) :
    (M₁ x r = true → L x = true) ∧ (M₂ x r = false → L x = false) := by
  constructor
  · intro hacc
    cases hL : L x with
    | true => rfl
    | false => rw [inAPC1_RP_no_false_positive h.1 hL r] at hacc; cases hacc
  · intro hrej
    cases hL : L x with
    | false => rfl
    | true =>
        have h1 := (probGe_iff (M₂ x) 1 1).mp ((h.2 x).1 hL)
        have hsum := acceptSet_card_add_compl (M₂ x)
        have h0 : (acceptSet (M₂ x))ᶜ.card = 0 := by omega
        have hempty : (acceptSet (M₂ x))ᶜ = ∅ := Finset.card_eq_zero.mp h0
        have hmem : r ∈ (acceptSet (M₂ x))ᶜ := mem_compl_acceptSet.mpr hrej
        rw [hempty] at hmem
        exact absurd hmem (Finset.notMem_empty r)

end Probability

/-! ## Section 2: Majority Amplification by Elementary Weighted Counting -/

section Amplification

variable {R : Type} [Fintype R] [DecidableEq R] {ι : Type}

/-- Strict majority vote of `k` Boolean answers. -/
def majorityVote {k : Nat} (bits : Fin k → Bool) : Bool :=
  decide (k < 2 * (Finset.univ.filter (fun i => bits i = true)).card)

/-- `k`-fold independent repetition of the randomized procedure `M` followed by a majority vote;
the amplified procedure uses a `k`-tuple of random strings. -/
def amplify (k : Nat) (M : ι → R → Bool) (x : ι) (rs : Fin k → R) : Bool :=
  majorityVote (fun i => M x (rs i))

/-- **Product formula for weighted tuple counting.** Summing the product weight `∏ᵢ w(rsᵢ)` over all
`k`-tuples of random strings gives `(∑ᵣ w(r)) ^ k`. -/
theorem sum_prod_weight_eq_pow (k : Nat) (w : R → Nat) :
    ∑ rs : Fin k → R, ∏ i, w (rs i) = (∑ r, w r) ^ k := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset R)) (fun _ r => w r)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The set of `k`-tuples of random strings having at least `q` coordinates in the "bad" set `B`. -/
def manyBad (B : Finset R) (k q : Nat) : Finset (Fin k → R) :=
  Finset.univ.filter (fun rs => q ≤ (Finset.univ.filter (fun i => rs i ∈ B)).card)

/-- **Elementary Chernoff-type counting bound.** Weighting every bad coordinate by `2`, the number
of `k`-tuples with at least `q` bad coordinates satisfies `#manyBad · 2^q ≤ (|R| + |B|)^k`. The
proof is Markov's inequality for the product weight, using only the product formula
`sum_prod_weight_eq_pow` (no binomial coefficients and no real numbers). -/
theorem manyBad_card_mul_le (B : Finset R) (k q : Nat) :
    (manyBad B k q).card * 2 ^ q ≤ (Fintype.card R + B.card) ^ k := by
  let w : R → Nat := fun r => if r ∈ B then 2 else 1
  have hw : ∑ r, w r = Fintype.card R + B.card := by
    have h1 : ∀ r ∈ (Finset.univ : Finset R), w r = 1 + (if r ∈ B then 1 else 0) := fun r _ => by
      by_cases h : r ∈ B <;> simp [w, h]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, Nat.mul_one]
  have hprod : ∀ rs : Fin k → R,
      ∏ i, w (rs i) = 2 ^ (Finset.univ.filter (fun i => rs i ∈ B)).card := by
    intro rs
    simp only [w, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, Nat.one_pow,
      Nat.mul_one, mul_one]
  calc (manyBad B k q).card * 2 ^ q = ∑ _rs ∈ manyBad B k q, 2 ^ q := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ rs ∈ manyBad B k q, ∏ i, w (rs i) := Finset.sum_le_sum (fun rs hrs => by
        rw [hprod]
        exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hrs).2)
    _ ≤ ∑ rs : Fin k → R, ∏ i, w (rs i) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (Fintype.card R + B.card) ^ k := by rw [sum_prod_weight_eq_pow, hw]

/-- If the bad set has density at most `1/3`, then at most an `(8/9)^q` fraction of all `2q`-tuples
have at least `q` bad coordinates: `#manyBad · 9^q ≤ 8^q · |R|^(2q)`. -/
theorem manyBad_third_bound (B : Finset R) (hB : 3 * B.card ≤ Fintype.card R) {k q : Nat}
    (hk : k = 2 * q) : (manyBad B k q).card * 9 ^ q ≤ 8 ^ q * Fintype.card R ^ k := by
  subst hk
  have h1 := manyBad_card_mul_le B (2 * q) q
  have h2 : (Fintype.card R + B.card) ^ (2 * q) * 9 ^ q ≤ 16 ^ q * Fintype.card R ^ (2 * q) := by
    have h3 : 3 * (Fintype.card R + B.card) ≤ 4 * Fintype.card R := by omega
    have h4 := Nat.pow_le_pow_left h3 (2 * q)
    have e3 : (3 : Nat) ^ (2 * q) = 9 ^ q := by rw [Nat.pow_mul]
    have e4 : (4 : Nat) ^ (2 * q) = 16 ^ q := by rw [Nat.pow_mul]
    rw [Nat.mul_pow, Nat.mul_pow, e3, e4] at h4
    rw [Nat.mul_comm]
    exact h4
  have e16 : (16 : Nat) ^ q = 2 ^ q * 8 ^ q := by rw [← Nat.mul_pow]
  have h5 : 2 ^ q * ((manyBad B (2 * q) q).card * 9 ^ q) ≤
      2 ^ q * (8 ^ q * Fintype.card R ^ (2 * q)) := by
    calc 2 ^ q * ((manyBad B (2 * q) q).card * 9 ^ q)
        = (manyBad B (2 * q) q).card * 2 ^ q * 9 ^ q := by ring
      _ ≤ (Fintype.card R + B.card) ^ (2 * q) * 9 ^ q := Nat.mul_le_mul_right _ h1
      _ ≤ 16 ^ q * Fintype.card R ^ (2 * q) := h2
      _ = 2 ^ q * (8 ^ q * Fintype.card R ^ (2 * q)) := by rw [e16, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h5 (Nat.pow_pos (by norm_num))

/-- Numerical core of `O(t)` repetitions: `2^t · 8^(6t) ≤ 9^(6t)`, since `2 · 8⁶ ≤ 9⁶`. -/
theorem two_pow_mul_eight_pow_le (t : Nat) : 2 ^ t * 8 ^ (6 * t) ≤ 9 ^ (6 * t) := by
  have h : (2 * 8 ^ 6) ^ t ≤ (9 ^ 6) ^ t := Nat.pow_le_pow_left (by norm_num) t
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  exact h

/-- **Exponential error decay.** If the bad set has density at most `1/3`, then at most a `2^(-t)`
fraction of all `12t`-tuples have at least `6t` bad coordinates. -/
theorem manyBad_exponential_bound (B : Finset R) (hB : 3 * B.card ≤ Fintype.card R) (t : Nat) :
    2 ^ t * (manyBad B (12 * t) (6 * t)).card ≤ Fintype.card R ^ (12 * t) := by
  have h := manyBad_third_bound B hB (k := 12 * t) (q := 6 * t) (by ring)
  have h9 := two_pow_mul_eight_pow_le t
  have h1 : 8 ^ (6 * t) * (2 ^ t * (manyBad B (12 * t) (6 * t)).card) ≤
      8 ^ (6 * t) * Fintype.card R ^ (12 * t) := by
    calc 8 ^ (6 * t) * (2 ^ t * (manyBad B (12 * t) (6 * t)).card)
        = (manyBad B (12 * t) (6 * t)).card * (2 ^ t * 8 ^ (6 * t)) := by ring
      _ ≤ (manyBad B (12 * t) (6 * t)).card * 9 ^ (6 * t) := Nat.mul_le_mul_left _ h9
      _ ≤ 8 ^ (6 * t) * Fintype.card R ^ (12 * t) := h
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by norm_num))

/-- If the majority vote of `k` repetitions errs, then at least half of the repetitions erred:
the amplified error set is contained in `manyBad (errSet M L x) k q` whenever `2q ≤ k`. -/
theorem errSet_amplify_subset (M : ι → R → Bool) (L : ι → Bool) (x : ι) {k q : Nat}
    (hkq : 2 * q ≤ k) : errSet (amplify k M) L x ⊆ manyBad (errSet M L x) k q := by
  intro rs hrs
  have hne : amplify k M x rs ≠ L x := (Finset.mem_filter.mp hrs).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hsplit : (Finset.univ.filter (fun i : Fin k => M x (rs i) = true)).card +
      (Finset.univ.filter (fun i : Fin k => ¬ M x (rs i) = true)).card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  cases hL : L x with
  | true =>
      have hmaj : amplify k M x rs = false := by
        cases h : amplify k M x rs with
        | false => rfl
        | true => exact absurd (h.trans hL.symm) hne
      have hle : ¬ (k < 2 * (Finset.univ.filter (fun i : Fin k => M x (rs i) = true)).card) := by
        intro hlt
        have : amplify k M x rs = true := decide_eq_true hlt
        rw [hmaj] at this
        cases this
      have hset : (Finset.univ.filter (fun i : Fin k => rs i ∈ errSet M L x)) =
          Finset.univ.filter (fun i : Fin k => ¬ M x (rs i) = true) := by
        ext i
        simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hL]
      rw [hset]
      omega
  | false =>
      have hmaj : amplify k M x rs = true := by
        cases h : amplify k M x rs with
        | true => rfl
        | false => exact absurd (h.trans hL.symm) hne
      have hlt : k < 2 * (Finset.univ.filter (fun i : Fin k => M x (rs i) = true)).card :=
        of_decide_eq_true hmaj
      have hset : (Finset.univ.filter (fun i : Fin k => rs i ∈ errSet M L x)) =
          Finset.univ.filter (fun i : Fin k => M x (rs i) = true) := by
        ext i
        simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hL]
        cases M x (rs i) <;> simp
      rw [hset]
      omega

/-- Number of `k`-tuples of random strings. -/
theorem card_tuples (k : Nat) : Fintype.card (Fin k → R) = Fintype.card R ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- **Theorem 3 (`apc1_bpp_error_amplification`): majority amplification of promise-`BPP`.**
If `M` decides `L` on `prom` with two-sided error `1/3` in the `APC₁` counting formulation, then
for every `t` the majority vote of `12 · t` independent repetitions errs on at most a `2^(-t)`
fraction of its random tuples. The bound is given both numerically and as a surjection certificate
(`[0, |R|^(12t))` maps onto `2^t` copies of the amplified error set). This is a standard-model
theorem about counting certificates, proved by the elementary weighted counting bound
`manyBad_card_mul_le`; it is not a derivation in `APC1Proof`. -/
theorem apc1_bpp_error_amplification [Inhabited R] (M : ι → R → Bool) (prom : ι → Prop)
    (L : ι → Bool) (h : InAPC1_prBPP M prom L) (t : Nat) :
    ∀ x, prom x →
      2 ^ t * (errSet (amplify (12 * t) M) L x).card ≤ Fintype.card (Fin (12 * t) → R) ∧
      CountLe (errSet (amplify (12 * t) M) L x ×ˢ Finset.range (2 ^ t))
        (Finset.range (Fintype.card (Fin (12 * t) → R))) 1 0 := by
  intro x hx
  have herr := (inAPC1_prBPP_iff_err M prom L).mp h x hx
  have hsub := errSet_amplify_subset M L x (k := 12 * t) (q := 6 * t) (by omega)
  have hbound : 2 ^ t * (errSet (amplify (12 * t) M) L x).card ≤
      Fintype.card (Fin (12 * t) → R) := by
    rw [card_tuples]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
      (manyBad_exponential_bound (errSet M L x) herr t)
  refine ⟨hbound, ?_⟩
  rw [countLe_iff, Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_one,
    Nat.mul_one, Nat.add_zero, Nat.mul_comm]
  exact hbound

/-- `t`-fold independent repetition of a one-sided-error procedure followed by a disjunction. -/
def amplifyOr (t : Nat) (M : ι → R → Bool) (x : ι) (rs : Fin t → R) : Bool :=
  decide (∃ i, M x (rs i) = true)

/-- **One-sided error amplification (`RP`).** If `M` is an `RP` procedure for `L`, then the
disjunction of `t` independent repetitions never accepts a no-instance and rejects a yes-instance
on at most a `2^(-t)` fraction of its random tuples: the rejecting tuples are exactly the `t`-tuples
of rejecting strings, so `2ᵗ · |reject|ᵗ ≤ |R|ᵗ`. -/
theorem rp_error_amplification [Inhabited R] (M : ι → R → Bool) (L : ι → Bool)
    (h : InAPC1_RP M L) (t : Nat) (x : ι) :
    (L x = false → ∀ rs, amplifyOr t M x rs = false) ∧
    (L x = true →
      2 ^ t * (errSet (amplifyOr t M) L x).card ≤ Fintype.card (Fin t → R)) := by
  constructor
  · intro hL rs
    apply decide_eq_false
    rintro ⟨i, hi⟩
    rw [inAPC1_RP_no_false_positive h hL (rs i)] at hi
    cases hi
  · intro hL
    have h1 := (probGe_iff (M x) 1 2).mp ((h x).1 hL)
    have hsum := acceptSet_card_add_compl (M x)
    have hrej : 2 * (acceptSet (M x))ᶜ.card ≤ Fintype.card R := by omega
    have hset : errSet (amplifyOr t M) L x =
        Fintype.piFinset (fun _ : Fin t => (acceptSet (M x))ᶜ) := by
      ext rs
      simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, hL, Fintype.mem_piFinset,
        mem_compl_acceptSet, amplifyOr]
      constructor
      · intro hne i
        cases hM : M x (rs i) with
        | false => rfl
        | true => exact absurd (decide_eq_true ⟨i, hM⟩) hne
      · intro hall hacc
        obtain ⟨i, hi⟩ := of_decide_eq_true hacc
        rw [hall i] at hi
        cases hi
    rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_tuples, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hrej t

/-- **Adleman's theorem in the counting formulation (`BPP ⊆ P/poly` advice).** If `M` decides `L`
on inputs of length `n` with error `1/3`, then a single tuple of `12 · (n + 1)` random strings
makes the majority vote correct on *every* promised input of length `n`: amplification pushes the
error below `2^(-(n + 1))`, and the union of the at most `2ⁿ` error sets cannot exhaust the space
of random tuples. -/
theorem bpp_advice_string_exists [Inhabited R] {n : Nat} (M : (Fin n → Bool) → R → Bool)
    (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool) (h : InAPC1_prBPP M prom L) :
    ∃ rs : Fin (12 * (n + 1)) → R, ∀ x, prom x → amplify (12 * (n + 1)) M x rs = L x := by
  classical
  let P : Finset (Fin n → Bool) := Finset.univ.filter (fun x => prom x)
  let U : Finset (Fin (12 * (n + 1)) → R) :=
    P.biUnion (fun x => errSet (amplify (12 * (n + 1)) M) L x)
  have hterm : ∀ x ∈ P, 2 ^ (n + 1) * (errSet (amplify (12 * (n + 1)) M) L x).card ≤
      Fintype.card (Fin (12 * (n + 1)) → R) := fun x hx =>
    (apc1_bpp_error_amplification M prom L h (n + 1) x (Finset.mem_filter.mp hx).2).1
  have hsum : U.card ≤ ∑ x ∈ P, (errSet (amplify (12 * (n + 1)) M) L x).card :=
    Finset.card_biUnion_le
  have h1 : 2 ^ (n + 1) * ∑ x ∈ P, (errSet (amplify (12 * (n + 1)) M) L x).card ≤
      P.card * Fintype.card (Fin (12 * (n + 1)) → R) := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ P, 2 ^ (n + 1) * (errSet (amplify (12 * (n + 1)) M) L x).card
        ≤ ∑ _x ∈ P, Fintype.card (Fin (12 * (n + 1)) → R) := Finset.sum_le_sum hterm
      _ = P.card * Fintype.card (Fin (12 * (n + 1)) → R) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hP : P.card ≤ 2 ^ n := by
    have hle := Finset.card_le_univ P
    rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have h2 : 2 ^ n * (2 * U.card) ≤ 2 ^ n * Fintype.card (Fin (12 * (n + 1)) → R) := by
    calc 2 ^ n * (2 * U.card) = 2 ^ (n + 1) * U.card := by ring
      _ ≤ 2 ^ (n + 1) * ∑ x ∈ P, (errSet (amplify (12 * (n + 1)) M) L x).card :=
          Nat.mul_le_mul_left _ hsum
      _ ≤ P.card * Fintype.card (Fin (12 * (n + 1)) → R) := h1
      _ ≤ 2 ^ n * Fintype.card (Fin (12 * (n + 1)) → R) := Nat.mul_le_mul_right _ hP
  have hU : 2 * U.card ≤ Fintype.card (Fin (12 * (n + 1)) → R) :=
    Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by norm_num))
  have hpos : 0 < Fintype.card (Fin (12 * (n + 1)) → R) := Fintype.card_pos
  have hlt : U.card < (Finset.univ : Finset (Fin (12 * (n + 1)) → R)).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨rs, _, hrs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨rs, fun x hx => ?_⟩
  by_contra hne
  exact hrs (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ rs, hne⟩⟩)

end Amplification

/-! ## Section 3: Lautemann Shift Covering from `dWPHP` and `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ` -/

section Lautemann

variable {R : Type} [Fintype R] [DecidableEq R] {ι : Type}

/-- A *shift action* on the space `R` of random strings, abstracting bitwise XOR: for every `y` the
map `s ↦ sh y s` is an involution, and for every `s` the map `y ↦ sh y s` is an involution. -/
structure ShiftAction (R : Type) where
  -- The shift operation `y ⊕ s`.
  sh : R → R → R
  -- Shifting twice by the same base point recovers the shift: `y ⊕ (y ⊕ s) = s`.
  left_inv : ∀ y s, sh y (sh y s) = s
  -- Shifting twice by the same shift recovers the base point: `(y ⊕ s) ⊕ s = y`.
  right_inv : ∀ y s, sh (sh y s) s = y

/-- Bitwise XOR on `m`-bit strings is a shift action. -/
def xorShift (m : Nat) : ShiftAction (Fin m → Bool) where
  sh y s := fun i => (y i ^^ s i)
  left_inv y s := by
    funext i
    show (y i ^^ (y i ^^ s i)) = s i
    generalize y i = a
    generalize s i = b
    cases a <;> cases b <;> rfl
  right_inv y s := by
    funext i
    show ((y i ^^ s i) ^^ s i) = y i
    generalize y i = a
    generalize s i = b
    cases a <;> cases b <;> rfl

/-- Coordinatewise lift of a shift action to `k`-tuples of random strings. -/
def ShiftAction.pi {R : Type} (A : ShiftAction R) (k : Nat) : ShiftAction (Fin k → R) where
  sh y s := fun i => A.sh (y i) (s i)
  left_inv y s := funext fun i => A.left_inv (y i) (s i)
  right_inv y s := funext fun i => A.right_inv (y i) (s i)

/-- **The Lautemann map.** It sends a base point `y` and a `k`-tuple `as` to the `k`-tuple of shifts
`(y ⊕ as₁, …, y ⊕ asₖ)`. Restricted to tuples `as` of rejected strings, its domain has size
`|R| · |Accᶜ|ᵏ`, which is smaller than its codomain `|R|ᵏ` whenever `Acc` is dense. -/
def lautemannMap (A : ShiftAction R) (k : Nat) (p : R × (Fin k → R)) : Fin k → R :=
  fun i => A.sh p.1 (p.2 i)

/-- **`dWPHP` witnesses of the Lautemann map are covering shift families.** If a `k`-tuple of
shifts `s` lies outside the image of the Lautemann map on base points paired with tuples of
rejected strings, then the shifts of `Acc` by `s` cover all of `R`: `∀ y, ∃ i, y ⊕ sᵢ ∈ Acc`.
This is the purely logical step by which a dual weak pigeonhole witness instantiates the
`∃ s ∀ y` quantifier block of Lautemann's theorem. -/
theorem lautemann_cover_of_avoid (A : ShiftAction R) (Acc : Finset R) {k : Nat} (s : Fin k → R)
    (havoid : ∀ (y : R) (as : Fin k → R), (∀ i, as i ∉ Acc) → lautemannMap A k (y, as) ≠ s) :
    ∀ y, ∃ i, A.sh y (s i) ∈ Acc := by
  intro y
  by_contra hne
  exact havoid y (fun i => A.sh y (s i)) (fun i hi => hne ⟨i, hi⟩)
    (funext fun i => A.left_inv y (s i))

/-- **Existence of a covering shift family by counting (the `dWPHP` step).** If
`|R| · |Accᶜ|ᵏ < |R|ᵏ`, the Lautemann map cannot be onto, so some `k`-tuple of shifts avoids its
image and therefore covers `R`. -/
theorem lautemann_shift_cover_of_card (A : ShiftAction R) (Acc : Finset R) (k : Nat)
    (hcard : Fintype.card R * Accᶜ.card ^ k < Fintype.card R ^ k) :
    ∃ s : Fin k → R, ∀ y, ∃ i, A.sh y (s i) ∈ Acc := by
  classical
  let S : Finset (R × (Fin k → R)) :=
    Finset.univ ×ˢ Fintype.piFinset (fun _ : Fin k => Accᶜ)
  have hS : S.card = Fintype.card R * Accᶜ.card ^ k := by
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin]
  have himg : (S.image (lautemannMap A k)).card < (Finset.univ : Finset (Fin k → R)).card := by
    calc (S.image (lautemannMap A k)).card ≤ S.card := Finset.card_image_le
      _ = Fintype.card R * Accᶜ.card ^ k := hS
      _ < Fintype.card R ^ k := hcard
      _ = (Finset.univ : Finset (Fin k → R)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  refine ⟨s, lautemann_cover_of_avoid A Acc s fun y as has heq => hs ?_⟩
  rw [← heq]
  exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr
    ⟨Finset.mem_univ y, Fintype.mem_piFinset.mpr fun i => Finset.mem_compl.mpr (has i)⟩)

/-- **No small family of shifts covers a sparse set.** If `k · |Acc| < |R|`, then for every
`k`-tuple of shifts some base point `y` has all its shifts outside `Acc`: the map
`(i, a) ↦ a ⊕ sᵢ` from `[k] × Acc` to `R` cannot be onto. -/
theorem lautemann_no_cover_of_card (A : ShiftAction R) (Acc : Finset R) (k : Nat)
    (hcard : k * Acc.card < Fintype.card R) (s : Fin k → R) :
    ∃ y, ∀ i, A.sh y (s i) ∉ Acc := by
  classical
  let C : Finset R :=
    ((Finset.univ : Finset (Fin k)) ×ˢ Acc).image (fun p => A.sh p.2 (s p.1))
  have hC : C.card < (Finset.univ : Finset R).card := by
    calc C.card ≤ ((Finset.univ : Finset (Fin k)) ×ˢ Acc).card := Finset.card_image_le
      _ = k * Acc.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ < Fintype.card R := hcard
      _ = (Finset.univ : Finset R).card := Finset.card_univ.symm
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hC
  refine ⟨y, fun i hi => hy ?_⟩
  have hback : A.sh (A.sh y (s i)) (s i) = y := A.right_inv y (s i)
  have hmem : (i, A.sh y (s i)) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Acc :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, hi⟩
  rw [← hback]
  exact Finset.mem_image_of_mem (fun p : Fin k × R => A.sh p.2 (s p.1)) hmem

/-- Counting arithmetic behind the choice of `k`: if `|R| ≤ kᵏ` and the error set has
`k · E < |R|`, then `|R| · Eᵏ < |R|ᵏ`. -/
theorem card_mul_pow_lt_pow {N E k : Nat} (hk : 1 ≤ k) (hN : N ≤ k ^ k) (hE : k * E < N) :
    N * E ^ k < N ^ k := by
  calc N * E ^ k ≤ k ^ k * E ^ k := Nat.mul_le_mul_right _ hN
    _ = (k * E) ^ k := (Nat.mul_pow k E k).symm
    _ < N ^ k := Nat.pow_lt_pow_left hE (by omega)

/-- **Theorem 4a (`apc1_sipser_gacs_lautemann_shift_cover`): Lautemann's shift-covering lemma.**
Let `k ≥ 1` with `|R| ≤ kᵏ`. If `Acc` is dense (`k · |Accᶜ| < |R|`), then some `k` shifts of `Acc`
cover `R`; if `Acc` is sparse (`k · |Acc| < |R|`), then no `k` shifts of `Acc` cover `R`. Both
halves are instances of the dual weak pigeonhole principle for explicit maps
(`lautemannMap`, respectively `(i, a) ↦ a ⊕ sᵢ`). This is a standard-model theorem about finite
sets; it is not a derivation in `APC1Proof`. -/
theorem apc1_sipser_gacs_lautemann_shift_cover (A : ShiftAction R) (Acc : Finset R) (k : Nat)
    (hk : 1 ≤ k) (hR : Fintype.card R ≤ k ^ k) :
    (k * Accᶜ.card < Fintype.card R → ∃ s : Fin k → R, ∀ y, ∃ i, A.sh y (s i) ∈ Acc) ∧
    (k * Acc.card < Fintype.card R → ∀ s : Fin k → R, ∃ y, ∀ i, A.sh y (s i) ∉ Acc) :=
  ⟨fun hd => lautemann_shift_cover_of_card A Acc k (card_mul_pow_lt_pow hk hR hd),
   fun hs s => lautemann_no_cover_of_card A Acc k hs s⟩

/-- Number of `m`-bit strings. -/
theorem card_bitVec (m : Nat) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `2ᵐ ≤ (m + 1)^(m + 1)`, so `k = m + 1` shifts suffice for `m`-bit strings. -/
theorem two_pow_le_succ_pow_succ (m : Nat) : 2 ^ m ≤ (m + 1) ^ (m + 1) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; exact Nat.le_refl _
  · calc 2 ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      _ ≤ (m + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)

/-- **Lautemann's lemma for `m`-bit strings with XOR shifts.** If the complement of `Acc` has
fewer than `2ᵐ / (m + 1)` elements, then `m + 1` XOR-shifts of `Acc` cover `{0,1}ᵐ`; if `Acc`
itself has fewer than `2ᵐ / (m + 1)` elements, no `m + 1` XOR-shifts of `Acc` cover `{0,1}ᵐ`. -/
theorem lautemann_xor_shift_cover (m : Nat) (Acc : Finset (Fin m → Bool)) :
    ((m + 1) * Accᶜ.card < 2 ^ m →
      ∃ s : Fin (m + 1) → (Fin m → Bool), ∀ y, ∃ i, (xorShift m).sh y (s i) ∈ Acc) ∧
    ((m + 1) * Acc.card < 2 ^ m →
      ∀ s : Fin (m + 1) → (Fin m → Bool), ∃ y, ∀ i, (xorShift m).sh y (s i) ∉ Acc) := by
  have h := apc1_sipser_gacs_lautemann_shift_cover (xorShift m) Acc (m + 1) (Nat.succ_pos m)
    (by rw [card_bitVec]; exact two_pow_le_succ_pow_succ m)
  rw [card_bitVec] at h
  exact h

/-- `L` has a `Σ₂` normal form over the verifier `V` on the promise `prom`:
`x ∈ L ↔ ∃ s, ∀ y, V(x, s, y)`. -/
def HasSigma2Form {S Y : Type} (V : ι → S → Y → Bool) (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x → (L x = true ↔ ∃ s, ∀ y, V x s y = true)

/-- `L` has a `Π₂` normal form over the verifier `V` on the promise `prom`:
`x ∈ L ↔ ∀ s, ∃ y, V(x, s, y)`. -/
def HasPi2Form {S Y : Type} (V : ι → S → Y → Bool) (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x → (L x = true ↔ ∀ s, ∃ y, V x s y = true)

/-- Lautemann's `Σ₂` verifier: accept `(x, s, y)` when some shift `y ⊕ sᵢ` is accepted by `M`.
It makes `k` evaluations of `M`. -/
def lautemannOr (A : ShiftAction R) (k : Nat) (M : ι → R → Bool) (x : ι) (s : Fin k → R)
    (y : R) : Bool :=
  decide (∃ i, M x (A.sh y (s i)) = true)

/-- Lautemann's `Π₂` verifier: accept `(x, s, y)` when every shift `y ⊕ sᵢ` is accepted by `M`.
It makes `k` evaluations of `M`. -/
def lautemannAnd (A : ShiftAction R) (k : Nat) (M : ι → R → Bool) (x : ι) (s : Fin k → R)
    (y : R) : Bool :=
  decide (∀ i, M x (A.sh y (s i)) = true)

/-- **Sipser–Gács–Lautemann for procedures with small error.** If `M` errs on fewer than `|R| / k`
random strings for every promised input (with `|R| ≤ kᵏ`), then `L` has both a `Σ₂` normal form
(verifier `lautemannOr`) and a `Π₂` normal form (verifier `lautemannAnd`) over `M`. -/
theorem sigma2_pi2_of_small_error (A : ShiftAction R) (M : ι → R → Bool) (prom : ι → Prop)
    (L : ι → Bool) (k : Nat) (hk : 1 ≤ k) (hR : Fintype.card R ≤ k ^ k)
    (herr : ∀ x, prom x → k * (errSet M L x).card < Fintype.card R) :
    HasSigma2Form (lautemannOr A k M) prom L ∧ HasPi2Form (lautemannAnd A k M) prom L := by
  constructor
  · intro x hx
    have he := herr x hx
    constructor
    · intro hL
      rw [errSet_eq_of_true hL] at he
      obtain ⟨s, hs⟩ :=
        (apc1_sipser_gacs_lautemann_shift_cover A (acceptSet (M x)) k hk hR).1 he
      refine ⟨s, fun y => ?_⟩
      obtain ⟨i, hi⟩ := hs y
      exact decide_eq_true ⟨i, mem_acceptSet.mp hi⟩
    · rintro ⟨s, hs⟩
      cases hL : L x with
      | true => rfl
      | false =>
          rw [errSet_eq_of_false hL] at he
          obtain ⟨y, hy⟩ :=
            (apc1_sipser_gacs_lautemann_shift_cover A (acceptSet (M x)) k hk hR).2 he s
          obtain ⟨i, hi⟩ := of_decide_eq_true (hs y)
          exact absurd (mem_acceptSet.mpr hi) (hy i)
  · intro x hx
    have he := herr x hx
    constructor
    · intro hL s
      rw [errSet_eq_of_true hL] at he
      obtain ⟨y, hy⟩ :=
        (apc1_sipser_gacs_lautemann_shift_cover A (acceptSet (M x))ᶜ k hk hR).2 he s
      refine ⟨y, decide_eq_true fun i => ?_⟩
      have hi := hy i
      rw [mem_compl_acceptSet] at hi
      cases hM : M x (A.sh y (s i)) with
      | true => rfl
      | false => exact absurd hM hi
    · intro hall
      cases hL : L x with
      | true => rfl
      | false =>
          rw [errSet_eq_of_false hL] at he
          have he' : k * ((acceptSet (M x))ᶜ)ᶜ.card < Fintype.card R := by
            rw [compl_compl]; exact he
          obtain ⟨s, hs⟩ :=
            (apc1_sipser_gacs_lautemann_shift_cover A (acceptSet (M x))ᶜ k hk hR).1 he'
          obtain ⟨y, hy⟩ := hall s
          obtain ⟨i, hi⟩ := hs y
          rw [mem_compl_acceptSet] at hi
          have hacc := of_decide_eq_true hy i
          rw [hi] at hacc
          cases hacc

/-- `t² < 2ᵗ` for `t ≥ 5`. -/
theorem sq_lt_two_pow : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h1 : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
      have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
      have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega

/-- **Theorem 4b (`bpp_subset_sigma2_pi2_via_apc1`): `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ` by amplification and
shift covering.** Let `M` be a randomized procedure with `m₀` random bits deciding `L` on `prom`
with error `1/3` in the `APC₁` counting formulation. Put `t = 12 · m₀ + 16` and
`k = 12 · t · m₀ + 1`. Then the majority-amplified procedure `amplify (12 · t) M` has error below
`1/k`, and consequently `L` has the `Σ₂` normal form `∃ s ∀ y ⋁ᵢ M'(x, y ⊕ sᵢ)` and the `Π₂`
normal form `∀ s ∃ y ⋀ᵢ M'(x, y ⊕ sᵢ)` over the amplified procedure `M'`, with `k` XOR-shifts.
Both verifiers make `k · 12 · t` evaluations of `M`, polynomially many in `m₀`. The existential
block `∃ s` is witnessed by the dual weak pigeonhole principle for the Lautemann map
(`lautemann_cover_of_avoid`). This is a standard-model theorem about counting certificates; uniform
polynomial-time bounds for `M` and a derivation inside `APC1Proof` are not part of the statement. -/
theorem bpp_subset_sigma2_pi2_via_apc1 {m₀ : Nat} (M : ι → (Fin m₀ → Bool) → Bool)
    (prom : ι → Prop) (L : ι → Bool) (h : InAPC1_prBPP M prom L) :
    HasSigma2Form
        (lautemannOr ((xorShift m₀).pi (12 * (12 * m₀ + 16)))
          (12 * (12 * m₀ + 16) * m₀ + 1) (amplify (12 * (12 * m₀ + 16)) M)) prom L ∧
      HasPi2Form
        (lautemannAnd ((xorShift m₀).pi (12 * (12 * m₀ + 16)))
          (12 * (12 * m₀ + 16) * m₀ + 1) (amplify (12 * (12 * m₀ + 16)) M)) prom L := by
  have hcard : Fintype.card (Fin (12 * (12 * m₀ + 16)) → (Fin m₀ → Bool)) =
      2 ^ (12 * (12 * m₀ + 16) * m₀) := by
    rw [card_tuples, card_bitVec, ← Nat.pow_mul, Nat.mul_comm m₀]
  have hk2 : 12 * (12 * m₀ + 16) * m₀ + 1 < 2 ^ (12 * m₀ + 16) := by
    have h1 := sq_lt_two_pow (12 * m₀ + 16) (by omega)
    have e : (12 * m₀ + 16) * (12 * m₀ + 16) =
        12 * (12 * m₀ + 16) * m₀ + 16 * (12 * m₀ + 16) := by ring
    omega
  refine sigma2_pi2_of_small_error _ _ prom L _ (Nat.succ_pos _) ?_ ?_
  · rw [hcard]
    exact two_pow_le_succ_pow_succ _
  · intro x hx
    obtain ⟨hb, _⟩ := apc1_bpp_error_amplification M prom L h (12 * m₀ + 16) x hx
    have hpos : 0 < Fintype.card (Fin (12 * (12 * m₀ + 16)) → (Fin m₀ → Bool)) := by
      rw [hcard]; exact Nat.pow_pos (by norm_num)
    rcases Nat.eq_zero_or_pos (errSet (amplify (12 * (12 * m₀ + 16)) M) L x).card with h0 | hp
    · rw [h0, Nat.mul_zero]; exact hpos
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk2 hp) hb

end Lautemann

/-! ## Section 4: Hard Functions from `dWPHP`, Nisan–Wigderson Sampling, and Derandomization -/

section NWBridge

/-- The accept count of `PNP.HardnessVsRandomnessNW` is the cardinality of `acceptSet`. -/
theorem acceptSet_card_eq_acceptCount (m : Nat) (D : (Fin m → Bool) → Bool) :
    (acceptSet D).card = acceptCount m D := by
  have h : acceptSet D = ((allFinVecs m).filter D).toFinset := by
    ext v
    simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, mem_allFinVecs]
  rw [h, List.toFinset_card_of_nodup ((allFinVecs_nodup m).filter _)]
  rfl

/-- Every word codes a number below `2 ^ length`. -/
theorem wordToNat_lt : ∀ w : List Bool, wordToNat w < 2 ^ w.length
  | [] => Nat.one_pos
  | b :: bs => by
      have ih := wordToNat_lt bs
      have e : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rw [e]
      show (if b then 1 else 0) + 2 * wordToNat bs < 2 * 2 ^ bs.length
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- Round trip: decoding the number of a word at its own length recovers the word. -/
theorem natToWord_wordToNat : ∀ w : List Bool, natToWord w.length (wordToNat w) = w
  | [] => rfl
  | b :: bs => by
      have ih := natToWord_wordToNat bs
      show decide (((if b then 1 else 0) + 2 * wordToNat bs) % 2 = 1) ::
        natToWord bs.length (((if b then 1 else 0) + 2 * wordToNat bs) / 2) = b :: bs
      cases b
      · have h1 : ¬ ((0 + 2 * wordToNat bs) % 2 = 1) := by omega
        have h2 : (0 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1, decide_false, h2, ih]
      · have h1 : (1 + 2 * wordToNat bs) % 2 = 1 := by omega
        have h2 : (1 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
        simp only [↓reduceIte, h1, decide_true, h2, ih]

/-- **Number-coded truth-table generator.** It reads a number `x < 2 ^ (2ⁿ - 1)` as a seed of
`2ⁿ - 1` bits, runs Korten's `B₂`-circuit truth-table generator `b2TruthTableGen n G`, and returns
the resulting `2ⁿ`-bit truth table as a number. Its stretch is exactly `a ↦ 2a` with
`a = 2 ^ (2ⁿ - 1)`. -/
def ttGenNat (n G : Nat) (x : Nat) : Nat :=
  wordToNat (b2TruthTableGen n G (natToWord (2 ^ n - 1) x))

/-- The truth-table generator has stretch exactly two: `2 · 2 ^ (2ⁿ - 1) = 2 ^ (2ⁿ)`. -/
theorem ttGenNat_stretch (n : Nat) : 2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  conv_rhs => rw [e, Nat.pow_succ]
  exact Nat.mul_comm _ _

/-- **`dWPHP` witnesses of the truth-table generator are hard truth tables (Jeřábek 2004).**
Every dual weak pigeonhole witness `y` for the number-coded truth-table generator
`ttGenNat n G : [0, a) → [0, 2a)` (`a = 2 ^ (2ⁿ - 1)`) is the truth table of a Boolean function on
`n` bits that has no `B₂`-circuit with `G` gates. -/
theorem dwphp_witness_yields_hard_truth_table {n G : Nat} (hn : 2 ≤ n)
    (hG : G ≤ 2 ^ n / (8 * n)) {y : Nat}
    (hy : DWPHPWitness (ttGenNat n G) (2 ^ (2 ^ n - 1)) (2 * 2 ^ (2 ^ n - 1)) y) :
    ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (natToWord (2 ^ n) y)) n G := by
  have hylt : y < 2 ^ (2 ^ n) := by rw [← ttGenNat_stretch]; exact hy.1
  refine (PNP.AvoidAndIntuitionisticBounds.b2TruthTableGen_avoid_iff_not_hasB2Size hn hG
    (natToWord_length _ _)).mp ?_
  intro s hs heq
  have hx : wordToNat s < 2 ^ (2 ^ n - 1) := by rw [← hs]; exact wordToNat_lt s
  refine hy.2 (wordToNat s) hx ?_
  have hrt : natToWord (2 ^ n - 1) (wordToNat s) = s := by
    rw [← hs]; exact natToWord_wordToNat s
  unfold ttGenNat
  rw [hrt, heq, wordToNat_natToWord hylt]

/-- **`dWPHP` yields hard Boolean functions.** Applying the dual weak pigeonhole principle to the
truth-table generator produces, for every `n ≥ 2` and `G ≤ 2ⁿ / (8n)`, a truth table of length
`2ⁿ` with no `B₂`-circuit of `G` gates. -/
theorem dwphp_yields_hard_truth_table {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    ∃ y, y < 2 ^ (2 ^ n) ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (natToWord (2 ^ n) y)) n G := by
  have hpos : 0 < 2 ^ (2 ^ n - 1) := Nat.pow_pos (by norm_num)
  obtain ⟨y, hy⟩ := dwphp_witness_exists (2 ^ (2 ^ n - 1)) (ttGenNat n G)
    (2 * 2 ^ (2 ^ n - 1)) (by omega)
  exact ⟨y, by rw [← ttGenNat_stretch]; exact hy.1,
    dwphp_witness_yields_hard_truth_table hn hG hy⟩

/-- **Pseudorandom sampling is an approximate counter.** If `G` fools all `B₂`-circuits of size
`≤ s` within `1 / invEps`, then for every such circuit `D` the seed-enumeration count
`genAcceptCount d m G D` (computable from `2ᵈ` evaluations of `D`) approximates the true accept
count in Jeřábek's universe-relative sense: `2ᵈ` copies of the accepting set of `D` have
approximate cardinality `genAcceptCount · 2ᵐ` with additive error `2ᵈ · 2ᵐ / invEps`. -/
theorem prg_sampling_approx_counts {d m s invEps : Nat} (hinv : 0 < invEps)
    {G : (Fin d → Bool) → (Fin m → Bool)} (hPRG : FoolsB2Circuits d m G s invEps)
    (D : B2Circuit) (hwf : D.WellFormed) (hvc : D.varCount = m) (hsz : D.size ≤ s) :
    ApproxCardAdd (2 ^ d * 2 ^ m)
      (acceptSet (evalB2Fin D : (Fin m → Bool) → Bool) ×ˢ Finset.range (2 ^ d))
      (genAcceptCount d m G (evalB2Fin D) * 2 ^ m) invEps := by
  rw [approxCardAdd_iff hinv, Finset.card_product, Finset.card_range,
    acceptSet_card_eq_acceptCount]
  have hnd := hPRG D hwf hvc hsz
  have hlt : invEps * distinguishGap d m G (evalB2Fin D) < 2 ^ d * 2 ^ m := by
    unfold DistinguishesWithInvAdv at hnd; omega
  unfold distinguishGap at hlt
  have e1 := Nat.mul_comm invEps (genAcceptCount d m G (evalB2Fin D) * 2 ^ m)
  have e2 := Nat.mul_comm invEps (acceptCount m (evalB2Fin D) * 2 ^ d)
  by_cases hug : acceptCount m (evalB2Fin D) * 2 ^ d ≤ genAcceptCount d m G (evalB2Fin D) * 2 ^ m
  · simp only [hug, ↓reduceIte] at hlt
    rw [Nat.mul_sub] at hlt
    have hmono := Nat.mul_le_mul_right invEps hug
    omega
  · simp only [hug, ↓reduceIte] at hlt
    rw [Nat.mul_sub] at hlt
    have hmono := Nat.mul_le_mul_right invEps (Nat.le_of_not_le hug)
    omega

/-- Every promise-`BPP` circuit of `PNP.HardnessVsRandomnessNW` is a promise-`BPP` procedure in
the `APC₁` counting formulation. -/
theorem inAPC1_prBPP_of_circuit {n m : Nat} {C : B2Circuit} {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (h : IsPromiseBPPCircuit n m C prom L) :
    InAPC1_prBPP (fun (x : Fin n → Bool) (r : Fin m → Bool) => evalB2Fin C (appendFinVec x r))
      prom L := by
  obtain ⟨_, _, hgap⟩ := h
  intro x hx
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · show ProbGe (fun r : Fin m → Bool => evalB2Fin C (appendFinVec x r)) 2 3
    rw [probGe_iff, card_bitVec, acceptSet_card_eq_acceptCount]
    exact (hgap x hx).1 hL
  · show ProbLe (fun r : Fin m → Bool => evalB2Fin C (appendFinVec x r)) 1 3
    rw [probLe_iff, card_bitVec, acceptSet_card_eq_acceptCount]
    have h1 := (hgap x hx).2 hL
    omega

/-- **Theorem 5a (`apc1_hard_function_derandomizes_prBPP`): hardness yields approximate counting and
derandomization of promise-`BPP`.** Let `S` be an `(ℓ, a)`-design and `f` an average-case hard
function for `B₂`-circuits of size `s + 3 · m · 2ᵃ` (advantage below `1/(6m)`). Then:
1. for every `B₂`-circuit `D` of size `≤ s` on `m` inputs, enumerating the `2ᵈ` seeds of the
   Nisan–Wigderson generator `nwGen S f` approximately counts the accepting set of `D` within
   additive error `1/6` (as an `ApproxCardAdd` statement);
2. every promise-`BPP` circuit of size `≤ s` is a promise-`BPP` procedure in the `APC₁` counting
   formulation and is decided deterministically by the seed-enumerating majority vote `derandBPP`.

This is a standard-model theorem conditional on the explicit hardness hypothesis `hHard`; it is not
a derivation in `APC1Proof`, and it does not assert `prBPP = prP` unconditionally. -/
theorem apc1_hard_function_derandomizes_prBPP {n m d ℓ a s : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S) {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f) :
    (∀ D : B2Circuit, D.WellFormed → D.varCount = m → D.size ≤ s →
      ApproxCardAdd (2 ^ d * 2 ^ m)
        (acceptSet (evalB2Fin D : (Fin m → Bool) → Bool) ×ˢ Finset.range (2 ^ d))
        (genAcceptCount d m (nwGen S f) (evalB2Fin D) * 2 ^ m) 6) ∧
    (∀ (C : B2Circuit) (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool),
      C.size ≤ s → IsPromiseBPPCircuit n m C prom L →
        InAPC1_prBPP
          (fun (x : Fin n → Bool) (r : Fin m → Bool) => evalB2Fin C (appendFinVec x r)) prom L ∧
        ∀ x, prom x → derandBPP n d m (nwGen S f) C x = L x) := by
  have hPRG := nw_average_case_hardness_implies_prg hm hDes hHard
  exact ⟨fun D hwf hvc hsz => prg_sampling_approx_counts (by norm_num) hPRG D hwf hvc hsz,
    fun C prom L hsz hBPP =>
      ⟨inAPC1_prBPP_of_circuit hBPP, prg_derandomizes_circuit_bpp hPRG hsz hBPP⟩⟩

end NWBridge

/-! ## Section 5: Grand Synthesis -/

/-- **Theorem 5b (`apc1_approx_counting_and_randomized_synthesis`).** Bundles the main results of
`PNP.APC1ApproxCountingCore` and of this module.

*Syntactic theory `APC₁` (derivations in `APC1Proof`):*
1. `PV₁ ⊆ APC₁` and standard-model soundness of `APC₁`;
2. `APC₁` derives `dWPHP` with stretch `2ʲ⁺¹` and the `Σ₁ᵇ` retraction form, and proves
   consistency of surjection-certified counting: for every bounded-definable set, a `PV₁`-term
   cover certificate of length `a` and a `PV₁`-term onto certificate of length `b ≥ 2a` are
   jointly refutable.

*Standard-model counting calculus (surjection certificates):*
3. `dWPHP` amplification by iteration and by `k`-fold products;
4. existence and exact-counting soundness of approximate cardinalities;
5. majority amplification of promise-`BPP` to error `2^(-t)` with `12 · t` repetitions;
6. `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ` by Lautemann shift covering with `dWPHP`-witnessed shifts;
7. `dWPHP` applied to the truth-table generator yields hard Boolean functions;
8. under an explicit average-case hardness hypothesis, Nisan–Wigderson seed enumeration
   approximately counts every small-circuit set and derandomizes promise-`BPP` circuits. -/
theorem apc1_approx_counting_and_randomized_synthesis :
    (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → APC1Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, APC1Proof Γ Δ →
      ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ) ∧
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) (j : Nat),
      APC1Proof [.neg (.eq a zeroTerm)] [dwphpBody a (iterS0Term (j + 1) a) f]) ∧
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm)] [rwphpForm a f u]) ∧
    (∀ {ctx : Nat} (a b B : PV1Term false ctx) (φ : BussForm (ctx + 1))
      (g₁ g₂ : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm), .le (s0Term a) b, coverForm a B φ g₁,
        ontoForm b B φ g₂] []) ∧
    (∀ (g : Nat → Nat) (a m : Nat), MapsOnto g a (2 * a) →
      MapsOnto (iterStretch g a m) a (2 ^ m * a)) ∧
    (∀ (f : Nat → Nat) (a b k : Nat), 1 ≤ k → (k + 1) * a ≤ k * b → MapsOnto f a b →
      MapsOnto (prodStretch f a b k) (a ^ k) (2 * a ^ k)) ∧
    (∀ (X : Finset Nat) (m : Nat), 0 < m → ∃ s, ApproxCard X s m) ∧
    (∀ (X : Finset Nat) (s m : Nat), 0 < m → ApproxCard X s m →
      s * (m - 1) ≤ X.card * m ∧ X.card * m ≤ s * (m + 1)) ∧
    (∀ {ι : Type} {m₀ : Nat} (M : ι → (Fin m₀ → Bool) → Bool) (prom : ι → Prop)
      (L : ι → Bool), InAPC1_prBPP M prom L → ∀ (t : Nat) (x : ι), prom x →
        2 ^ t * (errSet (amplify (12 * t) M) L x).card ≤
          Fintype.card (Fin (12 * t) → (Fin m₀ → Bool))) ∧
    (∀ {ι : Type} {m₀ : Nat} (M : ι → (Fin m₀ → Bool) → Bool) (prom : ι → Prop)
      (L : ι → Bool), InAPC1_prBPP M prom L →
        HasSigma2Form
          (lautemannOr ((xorShift m₀).pi (12 * (12 * m₀ + 16)))
            (12 * (12 * m₀ + 16) * m₀ + 1) (amplify (12 * (12 * m₀ + 16)) M)) prom L ∧
        HasPi2Form
          (lautemannAnd ((xorShift m₀).pi (12 * (12 * m₀ + 16)))
            (12 * (12 * m₀ + 16) * m₀ + 1) (amplify (12 * (12 * m₀ + 16)) M)) prom L) ∧
    (∀ n G : Nat, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      ∃ y, y < 2 ^ (2 ^ n) ∧
        ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (natToWord (2 ^ n) y)) n G) ∧
    (∀ {n m d ℓ a s : Nat} {S : Fin m → Finset (Fin d)} {f : (Fin ℓ → Bool) → Bool},
      1 ≤ m → IsNWDesign m d ℓ a S → IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
        (∀ D : B2Circuit, D.WellFormed → D.varCount = m → D.size ≤ s →
          ApproxCardAdd (2 ^ d * 2 ^ m)
            (acceptSet (evalB2Fin D : (Fin m → Bool) → Bool) ×ˢ Finset.range (2 ^ d))
            (genAcceptCount d m (nwGen S f) (evalB2Fin D) * 2 ^ m) 6) ∧
        (∀ (C : B2Circuit) (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool),
          C.size ≤ s → IsPromiseBPPCircuit n m C prom L →
            ∀ x, prom x → derandBPP n d m (nwGen S f) C x = L x)) := by
  obtain ⟨hstretch, hret, _, hiter, _, hprod, _, _, _⟩ := apc1_dwphp_amplification
  refine ⟨pv1_to_apc1, apc1_sound, hstretch, hret,
    fun a b B φ g₁ g₂ => apc1_counting_sandwich a b B φ g₁ g₂ List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))),
    hiter, hprod,
    fun X _ hm => approx_counting_existence X hm,
    fun _ _ _ hm h => approxCard_implies_finset_card_bounds hm h,
    fun M prom L h t x hx => (apc1_bpp_error_amplification M prom L h t x hx).1,
    fun M prom L h => bpp_subset_sigma2_pi2_via_apc1 M prom L h,
    fun _ _ hn hG => dwphp_yields_hard_truth_table hn hG,
    fun hm hDes hHard => ?_⟩
  obtain ⟨h1, h2⟩ := apc1_hard_function_derandomizes_prBPP (n := _) hm hDes hHard
  exact ⟨h1, fun C prom L hsz hBPP => (h2 C prom L hsz hBPP).2⟩

end PNP.APC1RandomizedComplexity
