/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Polynomial Threshold Functions, Decision Lists, and Chebyshev Term Amplifiers

This module is the first of four modules formalizing Adam R. Klivans and Rocco A. Servedio,
*"Learning DNF in time `2^{Õ(n^{1/3})}`"*, *Journal of Computer and System Sciences*
**68**(2):303–318, 2004 (`doi:10.1016/j.jcss.2003.07.007`; preliminary version STOC 2001).
It sets up the concrete objects of the paper and proves the two "local" tools that the main
`O(n^{1/3} log s)` degree theorem is assembled from.

1. **Polynomial threshold functions (`Section 1`).** A Boolean function `f` on `Fin n → Bool`
   has a degree-`d` PTF (`IsPTF f d`) when some real function `p` of degree at most `d` on the
   cube (an element of the published `polySubmodule n d`) is strictly positive exactly where `f`
   is true and strictly negative elsewhere. We prove that this is equivalent to the published
   threshold-degree predicate `HasThresholdDegLe (sgnFn f) d` (`isPTF_iff_hasThresholdDegLe`)
   and to sign representation by an `MvPolynomial` of total degree at most `d` evaluated on
   `{0, 1}` points (`isPTF_iff_mvPolynomial`).
2. **DNF formulas (`Section 2`).** Terms are partial assignments `Fin n → Option Bool`, so the
   width of a term is the number of variables it mentions, and a DNF is a list of terms.
   We build the degree-`width` indicator polynomial of a term, the affine "unsatisfied
   literal count" of a term, and the trivial degree-`w` PTF of a width-`w` DNF.
3. **Decision lists (`Section 3`).** `decisionList_to_ptf`: a decision list whose conditions
   have degree at most `d` is computed by a single degree-`d` PTF, with explicit
   exponentially decaying weights `2^{m - i}`. `extendedDecisionList_to_ptf`: a decision list
   whose conditions have degree at most `r` and whose outputs are degree-`d` PTFs is a
   degree-`(r + d)` PTF (Klivans–Servedio's composition lemma). Both rest on the dominance
   lemma `ptf_ite`.
4. **Chebyshev amplification (`Section 4`).** Using Mathlib's Chebyshev polynomials `T_r`
   (with `|T_r(y)| ≤ 1` on `[-1, 1]`) and the growth bound `T_r(1 + δ) ≥ 1 + r² δ` for `δ ≥ 0`
   (`chebyshev_T_growth`, proved here from the three-term recurrence), we prove
   `chebyshev_bounded_width_dnf_ptf`: every DNF with at most `s` terms, each of width at most
   `w ≥ 1`, has a PTF of degree at most `2 (⌊log₂ s⌋ + 1) (⌊√(2w)⌋ + 1) = O(√w · log s)`.
   Since every term has width at most `n`, every `s`-term DNF on `n` variables has a PTF of
   degree `O(√n · log s)` (`chebyshev_dnf_ptf_sqrt_n`).
-/

set_option autoImplicit false

namespace PNP.KS04ChebyshevAndDecisionListPTFCore

open scoped BigOperators
open Polynomial
open PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Polynomial Threshold Functions -/

/-- The `{0, 1}` real encoding of a Boolean: `true ↦ 1`, `false ↦ 0`. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- `bit true = 1`. -/
@[simp] theorem bit_true : bit true = 1 := rfl

/-- `bit false = 0`. -/
@[simp] theorem bit_false : bit false = 0 := rfl

/-- `bit` is nonnegative. -/
theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

/-- `bit` is at most one. -/
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]

/-- The `{±1}` real encoding used for decision-list outputs: `true ↦ 1`, `false ↦ -1`. -/
def sgnR (b : Bool) : ℝ := if b then 1 else -1

/-- `p` sign-represents `f`: `p` is strictly positive where `f` is true and strictly negative
where `f` is false (so `p` never vanishes on the cube). -/
def SignRep {n : ℕ} (p : (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, (f x = true → 0 < p x) ∧ (f x = false → p x < 0)

/-- `f` has a polynomial threshold function of degree at most `d`: some function of degree at
most `d` on the cube (an element of `polySubmodule n d`) sign-represents `f`. -/
def IsPTF {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ p ∈ polySubmodule n d, SignRep p f

/-- A sign-representing function never vanishes. -/
theorem SignRep.ne_zero {n : ℕ} {p : (Fin n → Bool) → ℝ} {f : (Fin n → Bool) → Bool}
    (h : SignRep p f) (x : Fin n → Bool) : p x ≠ 0 := by
  cases hf : f x
  · exact ne_of_lt ((h x).2 hf)
  · exact ne_of_gt ((h x).1 hf)

/-- PTF degree is monotone in the degree bound. -/
theorem IsPTF.mono {n d₁ d₂ : ℕ} {f : (Fin n → Bool) → Bool} (h : IsPTF f d₁) (hd : d₁ ≤ d₂) :
    IsPTF f d₂ := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, polySubmodule_mono hd hp, hs⟩

/-- PTFs are invariant under extensional equality of the represented function. -/
theorem IsPTF.congr {n d : ℕ} {f g : (Fin n → Bool) → Bool} (h : IsPTF f d)
    (hfg : ∀ x, f x = g x) : IsPTF g d := by
  have : f = g := funext hfg
  exact this ▸ h

/-- Negating a function preserves PTF degree. -/
theorem IsPTF.not {n d : ℕ} {f : (Fin n → Bool) → Bool} (h : IsPTF f d) :
    IsPTF (fun x => !f x) d := by
  obtain ⟨p, hp, hs⟩ := h
  refine ⟨fun x => -p x, Submodule.neg_mem _ hp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have : f x = false := by simpa using hx
    linarith [(hs x).2 this]
  · have : f x = true := by simpa using hx
    linarith [(hs x).1 this]

/-- **Bridge to the published threshold-degree predicate.** `IsPTF f d` is exactly
`HasThresholdDegLe (sgnFn f) d` (which uses the opposite sign convention `sgn true = -1`). -/
theorem isPTF_iff_hasThresholdDegLe {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPTF f d ↔ HasThresholdDegLe (sgnFn f) d := by
  constructor
  · rintro ⟨p, hp, hs⟩
    refine ⟨-p, Submodule.neg_mem _ hp, fun x => ?_⟩
    cases hf : f x
    · simp only [sgnFn, hf, sgn, Pi.neg_apply]
      norm_num
      exact (hs x).2 hf
    · simp only [sgnFn, hf, sgn, Pi.neg_apply]
      norm_num
      exact (hs x).1 hf
  · rintro ⟨q, hq, hpos⟩
    refine ⟨-q, Submodule.neg_mem _ hq, fun x => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · have := hpos x
      simp only [sgnFn, hf, sgn] at this
      simp only [Pi.neg_apply]
      norm_num at this
      linarith
    · have := hpos x
      simp only [sgnFn, hf, sgn] at this
      simp only [Pi.neg_apply]
      norm_num at this
      linarith

/-! ### Closure properties of `polySubmodule` -/

/-- Constant functions have degree `0` (hence any degree). -/
theorem const_mem (n d : ℕ) (c : ℝ) : (fun _ : Fin n → Bool => c) ∈ polySubmodule n d := by
  have h := mlMonomial_mem_polySubmodule (n := n) (d := d) (T := ∅) (by simp)
  have heq : (fun _ : Fin n → Bool => c) = c • mlMonomial (∅ : Finset (Fin n)) := by
    funext x
    simp [mlMonomial]
  rw [heq]
  exact Submodule.smul_mem _ _ h

/-- A coordinate `x ↦ bit (x i)` has degree `1`. -/
theorem var_mem {n : ℕ} (i : Fin n) : (fun x : Fin n → Bool => bit (x i)) ∈ polySubmodule n 1 := by
  have h := mlMonomial_mem_polySubmodule (n := n) (d := 1) (T := {i}) (by simp)
  have heq : (fun x : Fin n → Bool => bit (x i)) = mlMonomial {i} := by
    funext x
    cases hx : x i <;> simp [mlMonomial, bit, hx]
  rw [heq]
  exact h

/-- Sums of degree-`d` functions have degree `d`. -/
theorem add_mem' {n d : ℕ} {p q : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d)
    (hq : q ∈ polySubmodule n d) : (fun x => p x + q x) ∈ polySubmodule n d :=
  Submodule.add_mem _ hp hq

/-- Differences of degree-`d` functions have degree `d`. -/
theorem sub_mem' {n d : ℕ} {p q : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d)
    (hq : q ∈ polySubmodule n d) : (fun x => p x - q x) ∈ polySubmodule n d :=
  Submodule.sub_mem _ hp hq

/-- Scalar multiples of degree-`d` functions have degree `d`. -/
theorem smul_mem' {n d : ℕ} (c : ℝ) {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) :
    (fun x => c * p x) ∈ polySubmodule n d :=
  Submodule.smul_mem _ c hp

/-- Products add degrees. -/
theorem mul_mem' {n d₁ d₂ : ℕ} {p q : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d₁)
    (hq : q ∈ polySubmodule n d₂) : (fun x => p x * q x) ∈ polySubmodule n (d₁ + d₂) :=
  mul_mem_polySubmodule hp hq

/-- Powers multiply degrees. -/
theorem pow_mem' {n d : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) (j : ℕ) :
    (fun x => p x ^ j) ∈ polySubmodule n (j * d) := by
  have h := poly_comp_mem_polySubmodule ((X : ℝ[X]) ^ j) hp
  rw [natDegree_X_pow] at h
  simpa using h

/-- Finite sums over a `Finset` of degree-`d` functions have degree `d`. -/
theorem finset_sum_mem {n d : ℕ} {α : Type} (s : Finset α) (g : α → (Fin n → Bool) → ℝ)
    (h : ∀ a ∈ s, g a ∈ polySubmodule n d) :
    (fun x => ∑ a ∈ s, g a x) ∈ polySubmodule n d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem n d 0
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have heq : (fun x => ∑ b ∈ insert a s, g b x) = fun x => g a x + ∑ b ∈ s, g b x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [heq]
    exact add_mem' h1 h2

/-- Finite products over a `Finset` add the degrees of the factors. -/
theorem finset_prod_mem {n : ℕ} {α : Type} (s : Finset α) (g : α → (Fin n → Bool) → ℝ)
    (e : α → ℕ) (h : ∀ a ∈ s, g a ∈ polySubmodule n (e a)) :
    (fun x => ∏ a ∈ s, g a x) ∈ polySubmodule n (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem n 0 1
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have heq : (fun x => ∏ b ∈ insert a s, g b x) = fun x => g a x * ∏ b ∈ s, g b x := by
      funext x
      rw [Finset.prod_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact mul_mem' h1 h2

/-- Finite sums over a `List` of degree-`d` functions have degree `d`. -/
theorem list_sum_mem {n d : ℕ} {α : Type} (l : List α) (g : α → (Fin n → Bool) → ℝ)
    (h : ∀ a ∈ l, g a ∈ polySubmodule n d) :
    (fun x => (l.map fun a => g a x).sum) ∈ polySubmodule n d := by
  induction l with
  | nil => simpa using const_mem n d 0
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simpa using add_mem' h1 h2

/-! ### Bridge to `MvPolynomial` -/

/-- Products `∏_{i ∈ T} bit (x i)` are the published `{0,1}` monomials `mlMonomial T`. -/
theorem prod_bit_eq_mlMonomial {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    ∏ i ∈ T, bit (x i) = mlMonomial T x := by
  classical
  unfold mlMonomial
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [bit, h i hi]
  · push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    exact Finset.prod_eq_zero hi (by simp [bit, hxi])

/-- **`MvPolynomial` evaluations are low-degree cube functions.** Evaluating a real
`MvPolynomial` of total degree at most `d` on `{0, 1}` points gives an element of
`polySubmodule n d`. -/
theorem mvPolynomial_eval_mem {n d : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d) :
    (fun x : Fin n → Bool => MvPolynomial.eval (fun i => bit (x i)) P) ∈ polySubmodule n d := by
  have heq : (fun x : Fin n → Bool => MvPolynomial.eval (fun i => bit (x i)) P) =
      fun x => ∑ α ∈ P.support, P.coeff α * ∏ i ∈ α.support, bit (x i) ^ α i := by
    funext x
    rw [MvPolynomial.eval_eq]
  rw [heq]
  refine finset_sum_mem _ _ fun α hα => ?_
  have hprod := finset_prod_mem (n := n) α.support (fun i x => bit (x i) ^ α i) (fun i => α i)
    (fun i _ => by simpa using pow_mem' (var_mem i) (α i))
  have hdeg : ∑ i ∈ α.support, α i ≤ d := (MvPolynomial.le_totalDegree hα).trans hP
  exact smul_mem' _ (polySubmodule_mono hdeg hprod)

/-- **Converse bridge.** Every element of `polySubmodule n d` is the `{0, 1}` evaluation of
an `MvPolynomial` of total degree at most `d`. -/
theorem exists_mvPolynomial_of_mem {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ polySubmodule n d) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧
      ∀ x, p x = MvPolynomial.eval (fun i => bit (x i)) P := by
  classical
  obtain ⟨c, hc⟩ := (mem_polySubmodule_iff_mlSum p).1 hp
  let S := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d)
  refine ⟨∑ T ∈ S, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i, ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun T hT => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hT' : T.card ≤ d := (Finset.mem_filter.1 hT).2
    calc ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
        = ∑ _i ∈ T, 1 := Finset.sum_congr rfl fun i _ => MvPolynomial.totalDegree_X i
      _ = T.card := by simp
      _ ≤ d := hT'
  · rw [hc x]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun T _ => by rw [prod_bit_eq_mlMonomial]

/-- **PTFs as `MvPolynomial` sign representations.** `IsPTF f d` holds iff some real
`MvPolynomial` of total degree at most `d`, evaluated at `{0, 1}` points, sign-represents `f`. -/
theorem isPTF_iff_mvPolynomial {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPTF f d ↔ ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧
      SignRep (fun x => MvPolynomial.eval (fun i => bit (x i)) P) f := by
  constructor
  · rintro ⟨p, hp, hs⟩
    obtain ⟨P, hPd, hPe⟩ := exists_mvPolynomial_of_mem hp
    have hfun : (fun x => MvPolynomial.eval (fun i => bit (x i)) P) = p :=
      funext fun x => (hPe x).symm
    exact ⟨P, hPd, hfun ▸ hs⟩
  · rintro ⟨P, hPd, hs⟩
    exact ⟨_, mvPolynomial_eval_mem P hPd, hs⟩

/-! ### Elementary list-sum bounds -/

/-- A sum of terms each at most `1` is at most the length of the list. -/
theorem list_sum_le_length {α : Type} (l : List α) (g : α → ℝ) (h : ∀ a ∈ l, g a ≤ 1) :
    (l.map g).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A single nonnegative summand is at most the whole list sum. -/
theorem le_list_sum {α : Type} (l : List α) (g : α → ℝ) (h0 : ∀ a ∈ l, 0 ≤ g a) {a : α}
    (ha : a ∈ l) : g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hb := h0 b List.mem_cons_self
    have hl : ∀ c ∈ l, 0 ≤ g c := fun c hc => h0 c (List.mem_cons_of_mem b hc)
    have hsum : 0 ≤ (l.map g).sum := List.sum_nonneg (by simpa using hl)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · linarith
    · linarith [ih hl ha']

/-! ## Section 2: DNF Formulas -/

/-- A term (conjunction) over `n` variables, as a partial assignment: `T i = some b` means the
term contains the literal "`x i = b`", and `T i = none` means `x i` does not occur. -/
abbrev Term (n : ℕ) := Fin n → Option Bool

/-- A term is satisfied when every mentioned variable takes its required value. -/
def Term.eval {n : ℕ} (T : Term n) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, ∀ b : Bool, T i = some b → x i = b)

/-- The set of variables mentioned by a term. -/
def Term.support {n : ℕ} (T : Term n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (T i).isSome

/-- The width of a term: the number of variables it mentions. -/
def Term.width {n : ℕ} (T : Term n) : ℕ := T.support.card

/-- A term mentions at most `n` variables. -/
theorem Term.width_le {n : ℕ} (T : Term n) : T.width ≤ n := by
  unfold Term.width Term.support
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A DNF formula: a list of terms; its size is the number of terms (`List.length`). -/
abbrev DNF (n : ℕ) := List (Term n)

/-- A DNF is satisfied when some term is satisfied. -/
def DNF.eval {n : ℕ} (f : DNF n) (x : Fin n → Bool) : Bool :=
  f.any fun T => T.eval x

/-- Every term of `f` has width at most `w`. -/
def DNF.WidthLe {n : ℕ} (f : DNF n) (w : ℕ) : Prop := ∀ T ∈ f, T.width ≤ w

/-- A DNF is true iff one of its terms is true. -/
theorem DNF.eval_eq_true_iff {n : ℕ} (f : DNF n) (x : Fin n → Bool) :
    f.eval x = true ↔ ∃ T ∈ f, T.eval x = true := by
  simp [DNF.eval, List.any_eq_true]

/-- A DNF is false iff all of its terms are false. -/
theorem DNF.eval_eq_false_iff {n : ℕ} (f : DNF n) (x : Fin n → Bool) :
    f.eval x = false ↔ ∀ T ∈ f, T.eval x = false := by
  simp [DNF.eval, List.any_eq_false]

/-- Unsatisfied-literal indicator for one coordinate: `0` if the coordinate is unconstrained
or satisfied, `1` if it violates the required value. -/
def litUnsat : Option Bool → Bool → ℝ
  | none, _ => 0
  | some b, c => if c = b then 0 else 1

/-- Satisfied-literal indicator for one coordinate: `1` if unconstrained or satisfied, else `0`.
-/
def litSat : Option Bool → Bool → ℝ
  | none, _ => 1
  | some b, c => if c = b then 1 else 0

/-- `litUnsat` is nonnegative. -/
theorem litUnsat_nonneg (o : Option Bool) (c : Bool) : 0 ≤ litUnsat o c := by
  rcases o with _ | b
  · simp [litUnsat]
  · cases b <;> cases c <;> simp [litUnsat]

/-- `litUnsat` is `0` or `1`. -/
theorem litUnsat_cases (o : Option Bool) (c : Bool) : litUnsat o c = 0 ∨ litUnsat o c = 1 := by
  rcases o with _ | b
  · simp [litUnsat]
  · cases b <;> cases c <;> simp [litUnsat]

/-- `litUnsat` vanishes exactly when the coordinate satisfies the constraint. -/
theorem litUnsat_eq_zero_iff (o : Option Bool) (c : Bool) :
    litUnsat o c = 0 ↔ ∀ b, o = some b → c = b := by
  rcases o with _ | b
  · simp [litUnsat]
  · cases b <;> cases c <;> simp [litUnsat]

/-- `litUnsat` is at most the indicator that the coordinate is constrained. -/
theorem litUnsat_le (o : Option Bool) (c : Bool) :
    litUnsat o c ≤ if o.isSome then 1 else 0 := by
  rcases o with _ | b
  · simp [litUnsat]
  · cases b <;> cases c <;> simp [litUnsat]

/-- `litUnsat o (x i)` has degree at most one in `x`. -/
theorem litUnsat_mem {n : ℕ} (o : Option Bool) (i : Fin n) :
    (fun x : Fin n → Bool => litUnsat o (x i)) ∈ polySubmodule n 1 := by
  cases o with
  | none => simpa [litUnsat] using const_mem n 1 0
  | some b =>
    cases b
    · have heq : (fun x : Fin n → Bool => litUnsat (some false) (x i)) =
          fun x => bit (x i) := by
        funext x; cases x i <;> simp [litUnsat, bit]
      rw [heq]; exact var_mem i
    · have heq : (fun x : Fin n → Bool => litUnsat (some true) (x i)) =
          fun x => 1 - bit (x i) := by
        funext x; cases x i <;> simp [litUnsat, bit]
      rw [heq]; exact sub_mem' (const_mem n 1 1) (var_mem i)

/-- `litSat o (x i)` has degree at most `[o.isSome]` in `x`. -/
theorem litSat_mem {n : ℕ} (o : Option Bool) (i : Fin n) :
    (fun x : Fin n → Bool => litSat o (x i)) ∈
      polySubmodule n (if o.isSome then 1 else 0) := by
  cases o with
  | none => simpa [litSat] using const_mem n 0 1
  | some b =>
    cases b
    · have heq : (fun x : Fin n → Bool => litSat (some false) (x i)) =
          fun x => 1 - bit (x i) := by
        funext x; cases x i <;> simp [litSat, bit]
      rw [heq]; simpa using sub_mem' (const_mem n 1 1) (var_mem i)
    · have heq : (fun x : Fin n → Bool => litSat (some true) (x i)) =
          fun x => bit (x i) := by
        funext x; cases x i <;> simp [litSat, bit]
      rw [heq]; simpa using var_mem i

/-- `litSat` is the `{0,1}` indicator of satisfaction. -/
theorem litSat_eq (o : Option Bool) (c : Bool) :
    litSat o c = if (∀ b, o = some b → c = b) then 1 else 0 := by
  rcases o with _ | b
  · simp [litSat]
  · cases b <;> cases c <;> simp [litSat]

/-- The number of literals of `T` violated by `x`, as a real number. -/
def Term.unsat {n : ℕ} (T : Term n) (x : Fin n → Bool) : ℝ :=
  ∑ i, litUnsat (T i) (x i)

/-- The violated-literal count is nonnegative. -/
theorem Term.unsat_nonneg {n : ℕ} (T : Term n) (x : Fin n → Bool) : 0 ≤ T.unsat x :=
  Finset.sum_nonneg fun _ _ => litUnsat_nonneg _ _

/-- The violated-literal count is at most the width. -/
theorem Term.unsat_le_width {n : ℕ} (T : Term n) (x : Fin n → Bool) :
    T.unsat x ≤ T.width := by
  unfold Term.unsat Term.width Term.support
  calc ∑ i, litUnsat (T i) (x i) ≤ ∑ i, (if (T i).isSome then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => litUnsat_le _ _
    _ = _ := by rw [Finset.sum_boole]

/-- A term is true exactly when no literal is violated. -/
theorem Term.eval_eq_true_iff_unsat {n : ℕ} (T : Term n) (x : Fin n → Bool) :
    T.eval x = true ↔ T.unsat x = 0 := by
  unfold Term.eval Term.unsat
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => litUnsat_nonneg _ _]
  simp only [Finset.mem_univ, true_implies, decide_eq_true_eq, litUnsat_eq_zero_iff]

/-- A false term violates at least one literal. -/
theorem Term.one_le_unsat_of_false {n : ℕ} (T : Term n) (x : Fin n → Bool)
    (h : T.eval x = false) : 1 ≤ T.unsat x := by
  have hne : T.unsat x ≠ 0 := by
    intro h0
    rw [← Term.eval_eq_true_iff_unsat] at h0
    simp [h0] at h
  unfold Term.unsat at hne ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 : litUnsat (T i) (x i) = 1 := (litUnsat_cases _ _).resolve_left hi
  calc (1 : ℝ) = litUnsat (T i) (x i) := h1.symm
    _ ≤ ∑ j, litUnsat (T j) (x j) :=
      Finset.single_le_sum (fun j _ => litUnsat_nonneg _ _) (Finset.mem_univ i)

/-- The violated-literal count is an affine (degree-`1`) function of `x`. -/
theorem Term.unsat_mem {n : ℕ} (T : Term n) :
    (fun x => T.unsat x) ∈ polySubmodule n 1 :=
  finset_sum_mem _ _ fun i _ => litUnsat_mem (T i) i

/-- The `{0,1}` indicator polynomial of a term: `∏ᵢ litSat (T i) (x i)`. -/
def Term.ind {n : ℕ} (T : Term n) (x : Fin n → Bool) : ℝ :=
  ∏ i, litSat (T i) (x i)

/-- The indicator polynomial of a term equals `bit (T.eval x)`. -/
theorem Term.ind_eq {n : ℕ} (T : Term n) (x : Fin n → Bool) : T.ind x = bit (T.eval x) := by
  classical
  unfold Term.ind
  cases h : T.eval x
  · have : ¬ ∀ i : Fin n, ∀ b : Bool, T i = some b → x i = b := by
      simpa [Term.eval] using h
    push Not at this
    obtain ⟨i, b, hib, hxi⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hn : ¬ ∀ b', T i = some b' → x i = b' := fun hall => hxi (hall b hib)
    rw [litSat_eq]
    simp only [hn, ↓reduceIte]
  · have hall : ∀ i : Fin n, ∀ b : Bool, T i = some b → x i = b := by
      simpa [Term.eval] using h
    refine Finset.prod_eq_one fun i _ => ?_
    rw [litSat_eq]
    split_ifs with hp
    · rfl
    · exact absurd (hall i) hp

/-- The indicator polynomial of a term has degree at most its width. -/
theorem Term.ind_mem {n : ℕ} (T : Term n) : (fun x => T.ind x) ∈ polySubmodule n T.width := by
  have h := finset_prod_mem (n := n) Finset.univ (fun i x => litSat (T i) (x i))
    (fun i => if (T i).isSome then 1 else 0) (fun i _ => litSat_mem (T i) i)
  have hw : ∑ i, (if (T i).isSome then 1 else 0) = T.width := by
    rw [Finset.sum_boole]
    simp [Term.width, Term.support]
  rw [hw] at h
  exact h

/-- The condition "`T` is satisfied" has degree at most `T.width`. -/
theorem Term.bit_eval_mem {n : ℕ} (T : Term n) :
    (fun x => bit (T.eval x)) ∈ polySubmodule n T.width := by
  have heq : (fun x => bit (T.eval x)) = fun x => T.ind x := funext fun x => (T.ind_eq x).symm
  rw [heq]
  exact T.ind_mem

/-- **Trivial width bound.** Every DNF of width at most `w` has a PTF of degree at most `w`
(`∑_T [T(x)] - 1/2`). -/
theorem dnf_ptf_width {n w : ℕ} (f : DNF n) (hw : f.WidthLe w) : IsPTF f.eval w := by
  refine ⟨fun x => (f.map fun T => T.ind x).sum - 1 / 2, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact sub_mem' (list_sum_mem f (fun T x => T.ind x)
      fun T hT => polySubmodule_mono (hw T hT) T.ind_mem) (const_mem n w _)
  · obtain ⟨T, hT, hTx⟩ := (DNF.eval_eq_true_iff f x).1 hx
    have h1 : T.ind x ≤ (f.map fun T => T.ind x).sum :=
      le_list_sum f (fun T => T.ind x) (fun T _ => by rw [Term.ind_eq]; exact bit_nonneg _) hT
    rw [Term.ind_eq, hTx, bit_true] at h1
    show 0 < (f.map fun T => T.ind x).sum - 1 / 2
    linarith
  · have hall := (DNF.eval_eq_false_iff f x).1 hx
    have h0 : (f.map fun T => T.ind x).sum = 0 := by
      have : ∀ T ∈ f, T.ind x = 0 := fun T hT => by rw [Term.ind_eq, hall T hT, bit_false]
      rw [List.map_congr_left this]
      simp
    show (f.map fun T => T.ind x).sum - 1 / 2 < 0
    rw [h0]
    norm_num

/-! ## Section 3: Decision Lists and the Dominance Lemma -/

/-- **Dominance lemma.** If `c` has degree `e` (as a `{0,1}` function), `g₁` has a degree-`d₁`
PTF and `g₀` has a degree-`d₀` PTF, then `if c x then g₁ x else g₀ x` has a PTF of degree
`max (e + d₁) d₀`: take `p₀ + M · [c] · p₁` with `M` so large that `M |p₁|` dominates `|p₀|`
everywhere on the (finite) cube. -/
theorem ptf_ite {n e d₁ d₀ : ℕ} {c g₁ g₀ : (Fin n → Bool) → Bool}
    (hc : (fun x => bit (c x)) ∈ polySubmodule n e) (h₁ : IsPTF g₁ d₁) (h₀ : IsPTF g₀ d₀) :
    IsPTF (fun x => if c x then g₁ x else g₀ x) (max (e + d₁) d₀) := by
  obtain ⟨p₁, hp₁, hs₁⟩ := h₁
  obtain ⟨p₀, hp₀, hs₀⟩ := h₀
  set B : ℝ := ∑ x, |p₀ x| with hB
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
    (fun x => |p₁ x|) Finset.univ_nonempty
  set m : ℝ := |p₁ x₀| with hm
  have hmpos : 0 < m := abs_pos.2 (hs₁.ne_zero x₀)
  set M : ℝ := (B + 1) / m with hM
  have hBle : ∀ x, |p₀ x| ≤ B := fun x =>
    Finset.single_le_sum (f := fun x => |p₀ x|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have hMp : ∀ x, B + 1 ≤ M * |p₁ x| := by
    intro x
    have hx := hx₀ x (Finset.mem_univ x)
    have hB0 : 0 ≤ B + 1 := by linarith [abs_nonneg (p₀ x), hBle x]
    calc B + 1 = M * m := by rw [hM]; field_simp
      _ ≤ M * |p₁ x| := mul_le_mul_of_nonneg_left hx (div_nonneg hB0 hmpos.le)
  refine ⟨fun x => p₀ x + M * (bit (c x) * p₁ x), ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact add_mem' (polySubmodule_mono (le_max_right _ _) hp₀)
      (smul_mem' M (polySubmodule_mono (le_max_left _ _) (mul_mem' hc hp₁)))
  · have hb0 := hBle x
    have hab := neg_abs_le (p₀ x)
    cases hcx : c x
    · simp only [hcx, Bool.false_eq_true, ↓reduceIte] at hx
      simp [hcx, (hs₀ x).1 hx]
    · simp only [hcx, ↓reduceIte] at hx
      have hp := (hs₁ x).1 hx
      have h := hMp x
      rw [abs_of_pos hp] at h
      simp only [hcx, bit_true, one_mul]
      linarith
  · have hb0 := hBle x
    have hab := le_abs_self (p₀ x)
    cases hcx : c x
    · simp only [hcx, Bool.false_eq_true, ↓reduceIte] at hx
      simp [hcx, (hs₀ x).2 hx]
    · simp only [hcx, ↓reduceIte] at hx
      have hp := (hs₁ x).2 hx
      have h := hMp x
      rw [abs_of_neg hp] at h
      simp only [hcx, bit_true, one_mul]
      linarith

/-- A decision-list rule: if `cond x` holds, output `out`. -/
structure DLRule (n : ℕ) where
  -- The rule's condition.
  cond : (Fin n → Bool) → Bool
  -- The rule's output bit.
  out : Bool

/-- Evaluate a decision list with default output `b`: the first rule whose condition holds
determines the output. -/
def DecisionList.eval {n : ℕ} : List (DLRule n) → Bool → (Fin n → Bool) → Bool
  | [], b, _ => b
  | r :: rs, b, x => if r.cond x then r.out else DecisionList.eval rs b x

/-- The explicit PTF of a decision list: rule `i` (of `m`) gets weight `± 2^{m - i}` on its
condition and the default gets weight `± 1`. -/
def dlPoly {n : ℕ} : List (DLRule n) → Bool → (Fin n → Bool) → ℝ
  | [], b, _ => sgnR b
  | r :: rs, b, x => sgnR r.out * 2 ^ (rs.length + 1) * bit (r.cond x) + dlPoly rs b x

/-- The decision-list polynomial is bounded by `2^{m + 1}` and has the sign of the output. -/
theorem dlPoly_spec {n : ℕ} (L : List (DLRule n)) (b : Bool) (x : Fin n → Bool) :
    |dlPoly L b x| < 2 ^ (L.length + 1) ∧
      (DecisionList.eval L b x = true → 0 < dlPoly L b x) ∧
      (DecisionList.eval L b x = false → dlPoly L b x < 0) := by
  induction L with
  | nil => cases b <;> norm_num [dlPoly, DecisionList.eval, sgnR]
  | cons r rs ih =>
    obtain ⟨hb, ht, hf⟩ := ih
    have hpow : (0 : ℝ) < 2 ^ (rs.length + 1) := by positivity
    have hle := abs_le.1 hb.le
    have hlt := abs_lt.1 hb
    simp only [List.length_cons]
    rw [pow_succ 2 (rs.length + 1)]
    cases hc : r.cond x
    · simp only [dlPoly, DecisionList.eval, hc, bit_false, mul_zero, zero_add,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, ht, hf⟩
    · cases ho : r.out
      · simp only [dlPoly, DecisionList.eval, hc, ho, bit_true, sgnR, ↓reduceIte,
          Bool.false_eq_true, ↓reduceIte, mul_one]
        refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by simp at h, fun _ => by linarith⟩
      · simp only [dlPoly, DecisionList.eval, hc, ho, bit_true, sgnR, ↓reduceIte, mul_one, one_mul]
        refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun _ => by linarith, fun h => by simp at h⟩

/-- The decision-list polynomial has degree at most `d` when every condition does. -/
theorem dlPoly_mem {n d : ℕ} (L : List (DLRule n)) (b : Bool)
    (hL : ∀ r ∈ L, (fun x => bit (r.cond x)) ∈ polySubmodule n d) :
    (fun x => dlPoly L b x) ∈ polySubmodule n d := by
  induction L with
  | nil => exact const_mem n d _
  | cons r rs ih =>
    have h1 := hL r List.mem_cons_self
    have h2 := ih fun r' hr' => hL r' (List.mem_cons_of_mem r hr')
    exact add_mem' (smul_mem' _ h1) h2

/-- **Decision-list-to-PTF collapse (`decisionList_to_ptf`).** Any decision list whose
conditions have degree at most `d` is computed exactly by a single PTF of degree at most `d`,
namely `dlPoly`, whose weights `2^{m - i}` decay exponentially along the list. -/
theorem decisionList_to_ptf {n d : ℕ} (L : List (DLRule n)) (b : Bool)
    (hL : ∀ r ∈ L, (fun x => bit (r.cond x)) ∈ polySubmodule n d) :
    IsPTF (DecisionList.eval L b) d :=
  ⟨fun x => dlPoly L b x, dlPoly_mem L b hL,
    fun x => ⟨(dlPoly_spec L b x).2.1, (dlPoly_spec L b x).2.2⟩⟩

/-- **Decision lists of conjunctions.** A decision list whose conditions are terms of width at
most `d` has a PTF of degree at most `d`. -/
theorem termDecisionList_to_ptf {n d : ℕ} (L : List (Term n × Bool)) (b : Bool)
    (hL : ∀ r ∈ L, r.1.width ≤ d) :
    IsPTF (DecisionList.eval (L.map fun r => ⟨r.1.eval, r.2⟩) b) d := by
  refine decisionList_to_ptf _ b fun r hr => ?_
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  exact polySubmodule_mono (hL r' hr') r'.1.bit_eval_mem

/-- A rule of an extended decision list: if `cond x` holds, output `out x`. -/
structure XDLRule (n : ℕ) where
  -- The rule's condition.
  cond : (Fin n → Bool) → Bool
  -- The rule's output function.
  out : (Fin n → Bool) → Bool

/-- Evaluate an extended decision list with default output function `g`. -/
def XDecisionList.eval {n : ℕ} :
    List (XDLRule n) → ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool
  | [], g, x => g x
  | r :: rs, g, x => if r.cond x then r.out x else XDecisionList.eval rs g x

/-- **Klivans–Servedio composition lemma (`extendedDecisionList_to_ptf`).** If every condition
of an extended decision list has degree at most `r` and every output (including the default)
has a PTF of degree at most `d`, then the list has a PTF of degree at most `r + d`. -/
theorem extendedDecisionList_to_ptf {n r d : ℕ} (L : List (XDLRule n))
    (g : (Fin n → Bool) → Bool)
    (hc : ∀ R ∈ L, (fun x => bit (R.cond x)) ∈ polySubmodule n r)
    (ho : ∀ R ∈ L, IsPTF R.out d) (hg : IsPTF g d) :
    IsPTF (XDecisionList.eval L g) (r + d) := by
  induction L with
  | nil => exact (hg.mono (Nat.le_add_left d r)).congr fun x => rfl
  | cons R rs ih =>
    have h1 := ptf_ite (hc R List.mem_cons_self) (ho R List.mem_cons_self)
      (ih (fun R' h => hc R' (List.mem_cons_of_mem R h)) (fun R' h => ho R' (List.mem_cons_of_mem R h)))
    rw [max_self] at h1
    exact h1.congr fun x => rfl

/-! ## Section 4: Chebyshev Amplification for Bounded-Width DNFs -/

/-- Shorthand for Mathlib's real Chebyshev polynomial of the first kind `T_r`. -/
noncomputable abbrev cheb (r : ℕ) : ℝ[X] := Polynomial.Chebyshev.T ℝ (r : ℤ)

/-- `T_r` has degree exactly `r`. -/
theorem cheb_natDegree (r : ℕ) : (cheb r).natDegree = r := by
  simp [cheb, Polynomial.Chebyshev.natDegree_T]

/-- `|T_r(y)| ≤ 1` on `[-1, 1]`. -/
theorem abs_cheb_le_one (r : ℕ) {y : ℝ} (hy : |y| ≤ 1) : |(cheb r).eval y| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one (r : ℤ) hy

/-- The Chebyshev three-term recurrence evaluated at a point. -/
theorem cheb_eval_add_two (k : ℕ) (y : ℝ) :
    (cheb (k + 2)).eval y = 2 * y * (cheb (k + 1)).eval y - (cheb k).eval y := by
  have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
  simp only [cheb]
  push_cast
  rw [h]
  simp [eval_sub, eval_mul]

/-- **Chebyshev growth (`chebyshev_T_growth`).** For `δ ≥ 0`, `T_r(1 + δ) ≥ 1 + r² δ`. The proof
tracks `a_k = T_k(1 + δ)` and the increments `a_{k+1} - a_k ≥ (2k + 1) δ`, which follow from the
recurrence `a_{k+2} - a_{k+1} = (a_{k+1} - a_k) + 2 δ a_{k+1}`. -/
theorem chebyshev_T_growth {δ : ℝ} (hδ : 0 ≤ δ) (r : ℕ) :
    1 + (r : ℝ) ^ 2 * δ ≤ (cheb r).eval (1 + δ) := by
  have key : ∀ k : ℕ, 1 + (k : ℝ) ^ 2 * δ ≤ (cheb k).eval (1 + δ) ∧
      (2 * (k : ℝ) + 1) * δ ≤ (cheb (k + 1)).eval (1 + δ) - (cheb k).eval (1 + δ) := by
    intro k
    induction k with
    | zero =>
      simp only [cheb, Nat.cast_zero, Polynomial.Chebyshev.T_zero, zero_add, Nat.cast_one,
        Polynomial.Chebyshev.T_one, eval_one, eval_X]
      constructor <;> nlinarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hrec := cheb_eval_add_two k (1 + δ)
      have hk1 : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 * δ ≤ (cheb (k + 1)).eval (1 + δ) := by
        push_cast
        nlinarith
      refine ⟨hk1, ?_⟩
      have hge1 : 1 ≤ (cheb (k + 1)).eval (1 + δ) := by
        have : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * δ := by positivity
        linarith
      rw [show k + 1 + 1 = k + 2 by ring, hrec]
      push_cast
      nlinarith
  exact (key r).1

/-- The normalized Chebyshev argument of a term: `(w - unsat_T(x)) / (w - 1/2)`. It lies in
`[0, 1)` when `T` is false (and has width at most `w`) and equals `1 + 1/(2w - 1)` when `T` is
true. -/
noncomputable def chebArg {n : ℕ} (w : ℕ) (T : Term n) (x : Fin n → Bool) : ℝ :=
  ((w : ℝ) - T.unsat x) / ((w : ℝ) - 1 / 2)

/-- The amplified term polynomial `T_r(chebArg)^{2k}`. -/
noncomputable def chebTermPoly {n : ℕ} (w r k : ℕ) (T : Term n) (x : Fin n → Bool) : ℝ :=
  ((cheb r).eval (chebArg w T x)) ^ (2 * k)

/-- The Chebyshev DNF polynomial `∑_T T_r(chebArg_T)^{2k} - (s + 1/2)`. -/
noncomputable def chebDNFPoly {n : ℕ} (w r k s : ℕ) (f : DNF n) (x : Fin n → Bool) : ℝ :=
  (f.map fun T => chebTermPoly w r k T x).sum - ((s : ℝ) + 1 / 2)

/-- `chebArg` is affine in `x`. -/
theorem chebArg_mem {n : ℕ} (w : ℕ) (T : Term n) :
    (fun x => chebArg w T x) ∈ polySubmodule n 1 := by
  have h := smul_mem' (1 / ((w : ℝ) - 1 / 2)) (sub_mem' (const_mem n 1 (w : ℝ)) T.unsat_mem)
  have heq : (fun x => chebArg w T x) =
      fun x => 1 / ((w : ℝ) - 1 / 2) * ((w : ℝ) - T.unsat x) := by
    funext x
    unfold chebArg
    ring
  rw [heq]
  exact h

/-- The amplified term polynomial has degree at most `2 k r`. -/
theorem chebTermPoly_mem {n : ℕ} (w r k : ℕ) (T : Term n) :
    (fun x => chebTermPoly w r k T x) ∈ polySubmodule n (2 * k * r) := by
  have h1 := poly_comp_mem_polySubmodule (cheb r) (chebArg_mem w T)
  rw [cheb_natDegree, mul_one] at h1
  have h2 := pow_mem' h1 (2 * k)
  exact h2

/-- On a satisfied term (with `w ≥ 1` and `r² ≥ 2w - 1`), the Chebyshev value is at least `2`. -/
theorem cheb_true_ge_two {n : ℕ} {w r : ℕ} (hw : 1 ≤ w) (hr : 2 * w ≤ r ^ 2) (T : Term n)
    (x : Fin n → Bool) (hT : T.eval x = true) : 2 ≤ (cheb r).eval (chebArg w T x) := by
  have hu : T.unsat x = 0 := (Term.eval_eq_true_iff_unsat T x).1 hT
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hpos : (0 : ℝ) < 2 * w - 1 := by linarith
  have hne : (2 * (w : ℝ) - 1) ≠ 0 := ne_of_gt hpos
  have harg : chebArg w T x = 1 + 1 / (2 * (w : ℝ) - 1) := by
    have e1 : (1 : ℝ) + 1 / (2 * w - 1) = 2 * w / (2 * w - 1) := by
      field_simp
      ring
    unfold chebArg
    rw [hu, e1, sub_zero, div_eq_div_iff (by linarith) hne]
    ring
  rw [harg]
  have hg := chebyshev_T_growth (δ := 1 / (2 * (w : ℝ) - 1)) (by positivity) r
  have hr' : (2 * (w : ℝ) - 1) ≤ (r : ℝ) ^ 2 := by
    have : (2 * w : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hr
    linarith
  have : 1 ≤ (r : ℝ) ^ 2 * (1 / (2 * (w : ℝ) - 1)) := by
    rw [mul_one_div, le_div_iff₀ hpos]
    linarith
  linarith

/-- On a falsified term of width at most `w`, the Chebyshev argument lies in `[-1, 1]`. -/
theorem abs_chebArg_le_one_of_false {n : ℕ} {w : ℕ} (hw : 1 ≤ w) (T : Term n)
    (hT : T.width ≤ w) (x : Fin n → Bool) (hf : T.eval x = false) :
    |chebArg w T x| ≤ 1 := by
  have h1 := T.one_le_unsat_of_false x hf
  have h2 := T.unsat_le_width x
  have hTw : (T.width : ℝ) ≤ w := by exact_mod_cast hT
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hpos : (0 : ℝ) < (w : ℝ) - 1 / 2 := by linarith
  unfold chebArg
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- **Chebyshev bounded-width DNF PTF bound (`chebyshev_bounded_width_dnf_ptf`).** Every DNF
with at most `s` terms, each of width at most `w ≥ 1`, has a PTF of degree at most
`2 (⌊log₂ s⌋ + 1) (⌊√(2w)⌋ + 1)`, i.e. `O(√w · log s)`. -/
theorem chebyshev_bounded_width_dnf_ptf {n w s : ℕ} (f : DNF n) (hw : 1 ≤ w)
    (hwidth : f.WidthLe w) (hs : f.length ≤ s) :
    IsPTF f.eval (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1)) := by
  set r := Nat.sqrt (2 * w) + 1 with hr
  set k := Nat.log 2 s + 1 with hk
  have hr2 : 2 * w ≤ r ^ 2 := by
    have := Nat.lt_succ_sqrt' (2 * w)
    rw [Nat.succ_eq_add_one] at this
    rw [hr]
    omega
  have hsk : (s : ℝ) + 1 ≤ 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
    have : s + 1 ≤ 2 ^ k := h
    exact_mod_cast this
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnonneg : ∀ T : Term n, ∀ x, 0 ≤ chebTermPoly w r k T x := fun T x =>
    (even_two_mul k).pow_nonneg _
  refine ⟨fun x => chebDNFPoly w r k s f x, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact sub_mem' (list_sum_mem f (fun T x => chebTermPoly w r k T x)
      fun T _ => chebTermPoly_mem w r k T) (const_mem _ _ _)
  · obtain ⟨T, hT, hTx⟩ := (DNF.eval_eq_true_iff f x).1 hx
    have hge := cheb_true_ge_two hw hr2 T x hTx
    have hq : (2 : ℝ) ^ (2 * k) ≤ chebTermPoly w r k T x :=
      pow_le_pow_left₀ (by norm_num) hge _
    have hsum := le_list_sum f (fun T => chebTermPoly w r k T x) (fun T _ => hnonneg T x) hT
    unfold chebDNFPoly
    linarith
  · have hall := (DNF.eval_eq_false_iff f x).1 hx
    have hle : ∀ T ∈ f, chebTermPoly w r k T x ≤ 1 := by
      intro T hT
      have ha := abs_cheb_le_one r (abs_chebArg_le_one_of_false hw T (hwidth T hT) x (hall T hT))
      unfold chebTermPoly
      rw [← (even_two_mul k).pow_abs]
      exact pow_le_one₀ (abs_nonneg _) ha
    have hsum := list_sum_le_length f (fun T => chebTermPoly w r k T x) hle
    have hlen : (f.length : ℝ) ≤ s := by exact_mod_cast hs
    unfold chebDNFPoly
    linarith

/-- **`O(√n · log s)` for arbitrary DNFs (`chebyshev_dnf_ptf_sqrt_n`).** Every DNF on `n ≥ 1`
variables with at most `s` terms has a PTF of degree at most
`2 (⌊log₂ s⌋ + 1) (⌊√(2n)⌋ + 1)`. -/
theorem chebyshev_dnf_ptf_sqrt_n {n s : ℕ} (hn : 1 ≤ n) (f : DNF n) (hs : f.length ≤ s) :
    IsPTF f.eval (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * n) + 1)) :=
  chebyshev_bounded_width_dnf_ptf f hn (fun T _ => T.width_le) hs

/-- **`O(min(w, √w · log s))` (`dnf_ptf_min_width_chebyshev`).** A DNF with at most `s` terms of
width at most `w ≥ 1` has a PTF of degree at most the minimum of the trivial bound `w` and the
Chebyshev bound. -/
theorem dnf_ptf_min_width_chebyshev {n w s : ℕ} (f : DNF n) (hw : 1 ≤ w)
    (hwidth : f.WidthLe w) (hs : f.length ≤ s) :
    IsPTF f.eval (min w (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1))) := by
  rcases le_total w (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1)) with h | h
  · rw [min_eq_left h]
    exact dnf_ptf_width f hwidth
  · rw [min_eq_right h]
    exact chebyshev_bounded_width_dnf_ptf f hw hwidth hs

end PNP.KS04ChebyshevAndDecisionListPTFCore
