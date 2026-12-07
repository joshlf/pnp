/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Order-`d` Perceptrons, Sign-Degree, Minsky–Papert `AND_m ∘ OR_{4m²}`, & Beigel's `OMB` Lower Bound

This module establishes the Boolean-function and perceptron lower-bound foundations for Richard
Beigel, *"Perceptrons, `PP`, and the Polynomial Hierarchy"* (*Computational Complexity*
4(4):339–349, 1994, `doi:10.1007/BF01263422`; preliminary version *Structures 1992*, pp. 14–19),
and Marvin Minsky & Seymour Papert, *Perceptrons* (MIT Press, 1969):

1. **Concrete Order-`d` Perceptrons & Sign-Degree Equivalence (`Section 1`):**
   - Defines real-weighted (`Perceptron n`), rational-weighted (`RatPerceptron n`), and
     integer-weighted (`IntPerceptron n`) order-`d` Perceptrons (`THR ∘ AND_d` over arbitrary
     positive and negated literals, with non-strict threshold `θ ≤ ∑ w_j · [C_j(x)]`).
   - Proves exact equivalence between computation by an order-`≤ d` real Perceptron, computation by
     an order-`≤ d` rational or integer Perceptron, and sign-representing multilinear polynomial
     degree (`HasThresholdDegLe (sgnFn f) d`): `perceptron_iff_hasThresholdDegLe`,
     `perceptron_iff_ratPerceptron`, and `perceptron_iff_intPerceptron`.
2. **Minsky–Papert `S_m × (S_k)^m` Symmetrization & `AND_m ∘ OR_{4m²}` Order Lower Bound
   (`Section 2`):**
   - Defines `mpAndOr m k := AND_m ∘ OR_k` on `Fin (m * k) → Bool` and proves the Minsky–Papert
     group-invariance theorem under the product symmetry group `S_m × (S_k)^m`
     (`minskyPapert_group_symmetrize`).
   - Proves the unconditional order lower bound `mpAndOr_perceptron_order_lb` (`m ≤ P.order`, i.e.,
     `Ω(N^{1/3})` in input size `N = 4 m³`, for arbitrary real weights) via direct quadratic curve
     symmetrization `w_i(t) = (t - 2(i + 1))²`, establishes exact De Morgan duality with
     `minskyPapertBool`, and exhibits the matching order-`m` upper bound
     (`mpAndOr_perceptron_order_ub`).
3. **Exact `PARITY_n` Perceptron Order (`Section 3`):**
   - Proves `parity_perceptron_order_lb` (for both `parityBool` and `!parityBool`), the matching
     order-`n` upper bound `parity_perceptron_order_ub`, and the exact order characterization
     `parity_exact_perceptron_order`.
4. **`OMB_n` (Odd-Max-Bit): Exponential-Weight `THR_1` vs. `MAJ` & Beigel's Weight-Order Lower
   Bound (`Section 4`):**
   - Defines `ombBool n` (true iff the largest `true` index `i < n` is odd) and exhibits its
     order-`1` exponential-weight integer Perceptron (`omb_thr1_exp_weight_ub`, weights `± 2^i`).
   - Proves the sharp order-`1` Fibonacci weight lower bound (`omb_thr1_int_weight_lb`:
     `Nat.fib k ≤ |w_k|` for `1 ≤ k < n`), separating exponential-weight `THR_1` from
     polynomial-weight `MAJ` (`omb_not_small_maj`).
   - Proves **Beigel's Degree-`d` Weight Lower Bound (`beigel_omb_weight_degree_lb`)**: every
     degree-`≤ d` (`d ≥ 1`) multilinear polynomial separating `ombBool n` with unit margin and
     pointwise bound `W` satisfies `(3 : ℝ) ^ (n / (32 * d ^ 2)) ≤ W` (and hence every order-`≤ d`
     integer Perceptron computing `ombBool n` satisfies
     `3 ^ (n / (32 * d ^ 2)) ≤ 4 * P.totalWeight + 3`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BeigelPerceptronOrderDegreeCore

open scoped BigOperators Classical
open Polynomial
open PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Concrete Order-`d` Perceptrons & Sign-Degree Equivalence -/

/-- A Boolean literal over `n` variables: `var` with polarity `pol` (`true` = positive `x_i`,
`false` = negated `¬x_i`). -/
structure PerceptronLit (n : ℕ) where
  -- Variable index.
  var : Fin n
  -- Required Boolean value (`true` for `x_var`, `false` for `¬x_var`).
  pol : Bool
  deriving DecidableEq

/-- Evaluate a literal `l` on Boolean input `x`. -/
def PerceptronLit.eval {n : ℕ} (l : PerceptronLit n) (x : Fin n → Bool) : Bool :=
  x l.var == l.pol

/-- A literal evaluates to `true` iff `x l.var = l.pol`. -/
theorem PerceptronLit.eval_eq_true_iff {n : ℕ} (l : PerceptronLit n) (x : Fin n → Bool) :
    l.eval x = true ↔ x l.var = l.pol := by
  simp [PerceptronLit.eval]

/-- A conjunction (`AND`) gate of literals over `n` variables. -/
abbrev PerceptronTerm (n : ℕ) := List (PerceptronLit n)

/-- Evaluate a conjunction term: `true` iff every literal in `T` holds under `x`. -/
def PerceptronTerm.eval {n : ℕ} (T : PerceptronTerm n) (x : Fin n → Bool) : Bool :=
  T.all fun l => l.eval x

/-- A conjunction term is `true` iff every literal in it evaluates to `true`. -/
theorem PerceptronTerm.eval_eq_true_iff {n : ℕ} (T : PerceptronTerm n) (x : Fin n → Bool) :
    T.eval x = true ↔ ∀ l ∈ T, x l.var = l.pol := by
  simp [PerceptronTerm.eval, List.all_eq_true, PerceptronLit.eval_eq_true_iff]

/-- Real `{0, 1}` indicator of a Boolean value. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Integer `{0, 1}` indicator of a Boolean value. -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Rational `{0, 1}` indicator of a Boolean value. -/
def boolToRat (b : Bool) : ℚ := if b then 1 else 0

/-- Cast of `boolToInt` to `ℝ` equals `boolToReal`. -/
@[simp] theorem boolToInt_cast_real (b : Bool) : ((boolToInt b : ℤ) : ℝ) = boolToReal b := by
  cases b <;> simp [boolToInt, boolToReal]

/-- Cast of `boolToRat` to `ℝ` equals `boolToReal`. -/
@[simp] theorem boolToRat_cast_real (b : Bool) : ((boolToRat b : ℚ) : ℝ) = boolToReal b := by
  cases b <;> simp [boolToRat, boolToReal]

/-- `boolToReal` maps Boolean conjunction to real multiplication. -/
@[simp] theorem boolToReal_and (a b : Bool) :
    boolToReal (a && b) = boolToReal a * boolToReal b := by
  cases a <;> cases b <;> simp [boolToReal]

/-- `boolToReal` of a single literal lies in `polySubmodule n 1`. -/
theorem lit_indicator_mem_polySubmodule {n : ℕ} (l : PerceptronLit n) :
    (fun x : Fin n → Bool => boolToReal (l.eval x)) ∈ polySubmodule n 1 := by
  cases hpol : l.pol with
  | true =>
      have heq : (fun x : Fin n → Bool => boolToReal (l.eval x)) = mlMonomial ({l.var} : Finset (Fin n)) := by
        funext x
        simp [PerceptronLit.eval, hpol, boolToReal, mlMonomial]
      rw [heq]
      exact mlMonomial_mem_polySubmodule (by simp)
  | false =>
      have heq : (fun x : Fin n → Bool => boolToReal (l.eval x)) =
          mlMonomial (∅ : Finset (Fin n)) - mlMonomial ({l.var} : Finset (Fin n)) := by
        funext x
        cases hx : x l.var <;> simp [PerceptronLit.eval, hpol, hx, boolToReal, mlMonomial]
      rw [heq]
      exact Submodule.sub_mem _ (mlMonomial_mem_polySubmodule (by simp))
        (mlMonomial_mem_polySubmodule (by simp))

/-- Every conjunction of `T.length` literals has its `{0, 1}` indicator in `polySubmodule n T.length`. -/
theorem term_indicator_mem_polySubmodule {n : ℕ} (T : PerceptronTerm n) :
    (fun x : Fin n → Bool => boolToReal (PerceptronTerm.eval T x)) ∈ polySubmodule n T.length := by
  induction T with
  | nil =>
      have heq : (fun x : Fin n → Bool => boolToReal (PerceptronTerm.eval [] x)) =
          mlMonomial (∅ : Finset (Fin n)) := by
        funext x; simp [PerceptronTerm.eval, boolToReal, mlMonomial]
      rw [heq]
      exact mlMonomial_mem_polySubmodule (by simp)
  | cons l T ih =>
      have heq : (fun x : Fin n → Bool => boolToReal (PerceptronTerm.eval (l :: T) x)) =
          fun x => boolToReal (l.eval x) * boolToReal (PerceptronTerm.eval T x) := by
        funext x
        simp [PerceptronTerm.eval, List.all_cons, boolToReal_and]
      rw [heq, List.length_cons, Nat.add_comm]
      exact mul_mem_polySubmodule (lit_indicator_mem_polySubmodule l) ih

/-- Concrete real-weighted Perceptron (`THR ∘ AND`): `s` bottom conjunction terms with arbitrary
real weights `w` and real threshold `θ`. -/
structure Perceptron (n : ℕ) where
  -- Number of bottom `AND` terms.
  s : ℕ
  -- The bottom conjunction terms.
  terms : Fin s → PerceptronTerm n
  -- Real weights on the bottom terms.
  w : Fin s → ℝ
  -- Real threshold of the top gate.
  θ : ℝ

/-- Maximum bottom `AND` fan-in (the order) of a Perceptron. -/
def Perceptron.order {n : ℕ} (P : Perceptron n) : ℕ :=
  Finset.univ.sup fun j : Fin P.s => (P.terms j).length

/-- Predicate stating that every bottom `AND` gate of `P` has fan-in at most `d`. -/
def Perceptron.OrderLe {n : ℕ} (P : Perceptron n) (d : ℕ) : Prop :=
  ∀ j : Fin P.s, (P.terms j).length ≤ d

/-- `P.OrderLe d` is equivalent to `P.order ≤ d`. -/
theorem Perceptron.orderLe_iff_order_le {n : ℕ} (P : Perceptron n) (d : ℕ) :
    P.OrderLe d ↔ P.order ≤ d := by
  simp [Perceptron.OrderLe, Perceptron.order, Finset.sup_le_iff]

/-- Real linear form evaluated below the top threshold gate of `P`. -/
def Perceptron.linForm {n : ℕ} (P : Perceptron n) (x : Fin n → Bool) : ℝ :=
  ∑ j : Fin P.s, P.w j * boolToReal ((P.terms j).eval x)

/-- Boolean evaluation of a real-weighted Perceptron: `true` iff `P.θ ≤ P.linForm x`. -/
noncomputable def Perceptron.eval {n : ℕ} (P : Perceptron n) (x : Fin n → Bool) : Bool :=
  decide (P.θ ≤ P.linForm x)

/-- Predicate stating that Perceptron `P` computes Boolean function `f` on all inputs. -/
def Perceptron.Computes {n : ℕ} (P : Perceptron n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, P.eval x = f x

/-- Concrete rational-weighted Perceptron (`THR ∘ AND` with weights and threshold in `ℚ`). -/
structure RatPerceptron (n : ℕ) where
  -- Number of bottom `AND` terms.
  s : ℕ
  -- The bottom conjunction terms.
  terms : Fin s → PerceptronTerm n
  -- Rational weights on the bottom terms.
  w : Fin s → ℚ
  -- Rational threshold of the top gate.
  θ : ℚ

/-- Coerce a rational-weighted Perceptron into a real-weighted Perceptron. -/
def RatPerceptron.toReal {n : ℕ} (P : RatPerceptron n) : Perceptron n where
  s := P.s
  terms := P.terms
  w := fun j => (P.w j : ℝ)
  θ := (P.θ : ℝ)

/-- Concrete integer-weighted Perceptron (`THR ∘ AND` with weights and threshold in `ℤ`). -/
structure IntPerceptron (n : ℕ) where
  -- Number of bottom `AND` terms.
  s : ℕ
  -- The bottom conjunction terms.
  terms : Fin s → PerceptronTerm n
  -- Integer weights on the bottom terms.
  w : Fin s → ℤ
  -- Integer threshold of the top gate.
  θ : ℤ

/-- Order predicate for an integer-weighted Perceptron. -/
def IntPerceptron.OrderLe {n : ℕ} (P : IntPerceptron n) (d : ℕ) : Prop :=
  ∀ j : Fin P.s, (P.terms j).length ≤ d

/-- Integer linear form below the threshold gate of `P`. -/
def IntPerceptron.linForm {n : ℕ} (P : IntPerceptron n) (x : Fin n → Bool) : ℤ :=
  ∑ j : Fin P.s, P.w j * boolToInt ((P.terms j).eval x)

/-- Exact decidable Boolean evaluation of an integer-weighted Perceptron. -/
def IntPerceptron.eval {n : ℕ} (P : IntPerceptron n) (x : Fin n → Bool) : Bool :=
  decide (P.θ ≤ P.linForm x)

/-- Predicate stating that an integer-weighted Perceptron computes `f`. -/
def IntPerceptron.Computes {n : ℕ} (P : IntPerceptron n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, P.eval x = f x

/-- Total weight (`ℓ₁` norm of integer term weights) of an integer-weighted Perceptron. -/
def IntPerceptron.totalWeight {n : ℕ} (P : IntPerceptron n) : ℕ :=
  ∑ j : Fin P.s, (P.w j).natAbs

/-- Coerce an integer-weighted Perceptron to a rational-weighted Perceptron. -/
def IntPerceptron.toRat {n : ℕ} (P : IntPerceptron n) : RatPerceptron n where
  s := P.s
  terms := P.terms
  w := fun j => (P.w j : ℚ)
  θ := (P.θ : ℚ)

/-- Coerce an integer-weighted Perceptron to a real-weighted Perceptron. -/
def IntPerceptron.toReal {n : ℕ} (P : IntPerceptron n) : Perceptron n :=
  P.toRat.toReal

/-- Coercing an `IntPerceptron` to `Perceptron` preserves evaluation identically. -/
theorem IntPerceptron.toReal_eval {n : ℕ} (P : IntPerceptron n) (x : Fin n → Bool) :
    P.toReal.eval x = P.eval x := by
  have hcast : P.toReal.linForm x = ((P.linForm x : ℤ) : ℝ) := by
    dsimp only [IntPerceptron.toReal, RatPerceptron.toReal, IntPerceptron.toRat,
      Perceptron.linForm, IntPerceptron.linForm]
    simp only [Rat.cast_intCast]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [boolToInt_cast_real]
  have hθ : P.toReal.θ = (P.θ : ℝ) := by
    simp [IntPerceptron.toReal, RatPerceptron.toReal, IntPerceptron.toRat]
  dsimp only [Perceptron.eval, IntPerceptron.eval]
  rw [hcast, hθ]
  by_cases h : P.θ ≤ P.linForm x
  · have hR : (P.θ : ℝ) ≤ (P.linForm x : ℝ) := Int.cast_le.mpr h
    rw [decide_eq_true hR, decide_eq_true h]
  · have hR : ¬ ((P.θ : ℝ) ≤ (P.linForm x : ℝ)) := fun hle => h (Int.cast_le.mp hle)
    rw [decide_eq_false hR, decide_eq_false h]

/-- The linear form of an order-`≤ d` Perceptron lies in `polySubmodule n d`. -/
theorem Perceptron.linForm_mem_polySubmodule {n d : ℕ} (P : Perceptron n) (hord : P.OrderLe d) :
    P.linForm ∈ polySubmodule n d := by
  have hfn : P.linForm = ∑ j : Fin P.s, P.w j • fun x : Fin n → Bool =>
      boolToReal ((P.terms j).eval x) := by
    funext x
    simp [Perceptron.linForm]
  rw [hfn]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact polySubmodule_mono (hord j) (term_indicator_mem_polySubmodule (P.terms j))

/-- A constant real function lies in `polySubmodule n d` for every `d`. -/
theorem const_mem_polySubmodule {n d : ℕ} (c : ℝ) :
    (fun _ : Fin n → Bool => c) ∈ polySubmodule n d := by
  have hfn : (fun _ : Fin n → Bool => c) = c • mlMonomial (∅ : Finset (Fin n)) := by
    funext x; simp [mlMonomial]
  rw [hfn]
  exact Submodule.smul_mem _ _ (mlMonomial_mem_polySubmodule (by simp))

/-- Forward translation: any real-weighted order-`≤ d` Perceptron computing `f` yields a strict
degree-`≤ d` sign-representing polynomial (`HasThresholdDegLe (sgnFn f) d`). -/
theorem perceptron_imp_hasThresholdDegLe {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (P : Perceptron n) (hord : P.OrderLe d) (hcomp : P.Computes f) :
    HasThresholdDegLe (sgnFn f) d := by
  let Fset : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = false
  by_cases hne : Fset.Nonempty
  · let M : ℝ := (Fset.image P.linForm).max' (Fset.image_nonempty.mpr hne)
    have hM_lt : M < P.θ := by
      rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hfx : f x = false := (Finset.mem_filter.mp hx).2
      have hev : P.eval x = false := (hcomp x).trans hfx
      simpa [Perceptron.eval] using hev
    let θ' : ℝ := (M + P.θ) / 2
    refine ⟨fun x => θ' - P.linForm x, ?_, fun x => ?_⟩
    · exact Submodule.sub_mem _ (const_mem_polySubmodule θ') (P.linForm_mem_polySubmodule hord)
    · cases hfx : f x with
      | true =>
          have hev : P.eval x = true := (hcomp x).trans hfx
          have hge : P.θ ≤ P.linForm x := by simpa [Perceptron.eval] using hev
          have hs : sgnFn f x = -1 := by simp [sgnFn, hfx, sgn]
          dsimp only [θ']
          rw [hs]
          linarith
      | false =>
          have hxF : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
          have hle : P.linForm x ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hxF)
          have hs : sgnFn f x = 1 := by simp [sgnFn, hfx, sgn]
          dsimp only [θ']
          rw [hs]
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => -1, const_mem_polySubmodule (-1), fun x => ?_⟩
    have hfx : f x = true := by
      cases h : f x
      · exfalso
        have hxF : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hne] at hxF
        exact Finset.notMem_empty _ hxF
      · rfl
    simp [sgnFn, hfx, sgn]

/-- Positive conjunction term encoding a variable subset `T : Finset (Fin n)`. -/
noncomputable def subsetTerm {n : ℕ} (T : Finset (Fin n)) : PerceptronTerm n :=
  T.toList.map fun v => ⟨v, true⟩

/-- Length of `subsetTerm T` equals `T.card`. -/
@[simp] theorem subsetTerm_length {n : ℕ} (T : Finset (Fin n)) :
    (subsetTerm T).length = T.card := by
  simp [subsetTerm]

/-- Evaluating `subsetTerm T` yields the exact multilinear monomial `mlMonomial T`. -/
theorem subsetTerm_eval_real {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    boolToReal ((subsetTerm T).eval x) = mlMonomial T x := by
  have hiff : (subsetTerm T).eval x = true ↔ ∀ v ∈ T, x v = true := by
    rw [PerceptronTerm.eval_eq_true_iff]
    simp [subsetTerm]
  by_cases h : ∀ v ∈ T, x v = true
  · have ht : (subsetTerm T).eval x = true := hiff.mpr h
    rw [ht]; dsimp only [boolToReal, mlMonomial]
    split_ifs <;> first | rfl | contradiction
  · have hf : (subsetTerm T).eval x = false := by
      cases hv : (subsetTerm T).eval x
      · rfl
      · exact absurd (hiff.mp hv) h
    rw [hf]; dsimp only [boolToReal, mlMonomial]
    split_ifs <;> first | rfl | contradiction

/-- Backward translation: any strict degree-`≤ d` sign-representing polynomial compiles to a
concrete order-`≤ d` real Perceptron computing `f` (using positive literals and threshold `0`). -/
theorem hasThresholdDegLe_imp_perceptron {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasThresholdDegLe (sgnFn f) d) :
    ∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f := by
  obtain ⟨p, hp, hpos⟩ := h
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun T => T.card ≤ d
  let eS : {T : Finset (Fin n) // T ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let P : Perceptron n :=
    { s := S.card
      terms := fun j => subsetTerm (eS.symm j).1
      w := fun j => -c (eS.symm j).1
      θ := 0 }
  refine ⟨P, fun j => ?_, fun x => ?_⟩
  · simpa [P] using (Finset.mem_filter.mp (eS.symm j).2).2
  · have hlin : P.linForm x = -p x := by
      dsimp only [P, Perceptron.linForm]
      simp_rw [subsetTerm_eval_real]
      have hsum : (∑ j : Fin S.card, -c (eS.symm j).1 * mlMonomial (eS.symm j).1 x) =
          -(∑ T ∈ S, c T * mlMonomial T x) := by
        have h1 : (∑ j : Fin S.card, -c (eS.symm j).1 * mlMonomial (eS.symm j).1 x) =
            -(∑ j : Fin S.card, c (eS.symm j).1 * mlMonomial (eS.symm j).1 x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        congr 1
        rw [Fintype.sum_equiv eS.symm (fun j => c (eS.symm j).1 * mlMonomial (eS.symm j).1 x)
          (fun T => c T.1 * mlMonomial T.1 x) (fun _ => rfl)]
        exact Finset.sum_coe_sort S (fun T => c T * mlMonomial T x)
      rw [hsum, ← hc x]
    have hpx := hpos x
    dsimp only [Perceptron.eval, P] at *
    rw [hlin]
    cases hfx : f x with
    | true =>
        have hs : sgnFn f x = -1 := by simp [sgnFn, hfx, sgn]
        rw [hs] at hpx
        simp [show (0 : ℝ) ≤ -p x by linarith]
    | false =>
        have hs : sgnFn f x = 1 := by simp [sgnFn, hfx, sgn]
        rw [hs] at hpx
        simp [show ¬ ((0 : ℝ) ≤ -p x) by linarith]

/-- **Exact Equivalence of Order-`d` Perceptrons and Sign-Degree (`perceptron_iff_hasThresholdDegLe`):**
A Boolean function `f` is computed by a real-weighted order-`≤ d` Perceptron iff its threshold
degree satisfies `deg_±(f) ≤ d`. -/
theorem perceptron_iff_hasThresholdDegLe {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f) ↔ HasThresholdDegLe (sgnFn f) d :=
  ⟨fun ⟨P, hord, hcomp⟩ => perceptron_imp_hasThresholdDegLe P hord hcomp,
   hasThresholdDegLe_imp_perceptron⟩

/-- **Integer-Weight Equivalence (`hasThresholdDegLe_imp_intPerceptron`):**
Because `{0, 1}^n` is finite, any real degree-`≤ d` sign-representing polynomial can be perturbed
to rational coefficients and cleared of denominators to obtain an integer-weighted order-`≤ d`
Perceptron computing `f`. -/
theorem hasThresholdDegLe_imp_intPerceptron {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasThresholdDegLe (sgnFn f) d) :
    ∃ P : IntPerceptron n, P.OrderLe d ∧ P.Computes f := by
  obtain ⟨p, hp, hpos⟩ := h
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun T => T.card ≤ d
  have huniv_ne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  let mar : ℝ := (Finset.univ.image fun x : Fin n → Bool => sgnFn f x * p x).min'
    (Finset.image_nonempty.mpr huniv_ne)
  have hmar_pos : 0 < mar := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hpos x
  have hmar_le : ∀ x : Fin n → Bool, mar ≤ sgnFn f x * p x := fun x =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  let δ : ℝ := mar / (2 * (S.card + 1 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hrat_ex : ∀ T : Finset (Fin n), ∃ q : ℚ, |((q : ℝ) - c T)| < δ := fun T => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c T - δ < c T + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat_ex
  let D : ℕ := ∏ T ∈ S, (q T).den
  have hD_pos : 0 < D := Finset.prod_pos fun T _ => (q T).pos
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  let coeffInt : Finset (Fin n) → ℤ := fun T =>
    if hT : T ∈ S then (q T).num * ((D / (q T).den : ℕ) : ℤ) else 0
  have hcoeff_cast : ∀ T ∈ S, ((coeffInt T : ℤ) : ℝ) = (D : ℝ) * (q T : ℝ) := by
    intro T hT
    simp only [coeffInt, hT, ↓reduceDIte]
    have hdvd : (q T).den ∣ D := Finset.dvd_prod_of_mem (fun T => (q T).den) hT
    have hmul : (q T).den * (D / (q T).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((q T).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q T).pos)
    have hmulR : ((q T).den : ℝ) * ((D / (q T).den : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hmul
    calc
      (((q T).num * ((D / (q T).den : ℕ) : ℤ) : ℤ) : ℝ)
        = ((q T).num : ℝ) * ((D / (q T).den : ℕ) : ℝ) := by push_cast; rfl
      _ = (((q T).den : ℝ) * ((D / (q T).den : ℕ) : ℝ)) * (((q T).num : ℝ) / ((q T).den : ℝ)) := by
            field_simp [hden_ne]
      _ = (D : ℝ) * (q T : ℝ) := by rw [hmulR, Rat.cast_def]
  let eS : {T : Finset (Fin n) // T ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let P : IntPerceptron n :=
    { s := S.card
      terms := fun j => subsetTerm (eS.symm j).1
      w := fun j => -coeffInt (eS.symm j).1
      θ := 0 }
  refine ⟨P, fun j => ?_, fun x => ?_⟩
  · simpa [P] using (Finset.mem_filter.mp (eS.symm j).2).2
  · have hsum_q : (∑ T ∈ S, (q T : ℝ) * mlMonomial T x) * sgnFn f x > 0 := by
      have hdiff : |∑ T ∈ S, (q T : ℝ) * mlMonomial T x - p x| ≤ S.card * δ := by
        rw [hc x, ← Finset.sum_sub_distrib]
        calc
          |∑ T ∈ S, ((q T : ℝ) * mlMonomial T x - c T * mlMonomial T x)|
            ≤ ∑ T ∈ S, |(q T : ℝ) * mlMonomial T x - c T * mlMonomial T x| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _T ∈ S, δ := by
                refine Finset.sum_le_sum fun T _ => ?_
                have hml_abs : |mlMonomial T x| ≤ 1 := by
                  dsimp only [mlMonomial]
                  split_ifs <;> norm_num
                calc
                  |(q T : ℝ) * mlMonomial T x - c T * mlMonomial T x|
                    = |((q T : ℝ) - c T) * mlMonomial T x| := by ring_nf
                  _ = |(q T : ℝ) - c T| * |mlMonomial T x| := abs_mul _ _
                  _ ≤ |(q T : ℝ) - c T| * 1 := mul_le_mul_of_nonneg_left hml_abs (abs_nonneg _)
                  _ ≤ δ := by linarith [hq T]
          _ = S.card * δ := by simp
      have hcard_lt : (S.card : ℝ) * δ < mar / 2 := by
        dsimp only [δ]
        have hposK : (0 : ℝ) < 2 * (S.card + 1 : ℝ) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hposK]
        nlinarith
      have hprod_diff : |sgnFn f x * (∑ T ∈ S, (q T : ℝ) * mlMonomial T x) - sgnFn f x * p x| <
          mar / 2 := by
        have hfac : sgnFn f x * (∑ T ∈ S, (q T : ℝ) * mlMonomial T x) - sgnFn f x * p x =
            sgnFn f x * (∑ T ∈ S, (q T : ℝ) * mlMonomial T x - p x) := by ring
        rw [hfac, abs_mul, abs_sgnFn, one_mul]
        linarith
      rw [abs_lt] at hprod_diff
      have := hmar_le x
      linarith
    have hlin_cast : ((P.linForm x : ℤ) : ℝ) =
        -(D : ℝ) * ∑ T ∈ S, (q T : ℝ) * mlMonomial T x := by
      dsimp only [P, IntPerceptron.linForm]
      push_cast
      have h1 : (∑ j : Fin S.card, -((coeffInt (eS.symm j).1 : ℤ) : ℝ) *
          ((boolToInt ((subsetTerm (eS.symm j).1).eval x) : ℤ) : ℝ)) =
          -(∑ j : Fin S.card, ((coeffInt (eS.symm j).1 : ℤ) : ℝ) * mlMonomial (eS.symm j).1 x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [boolToInt_cast_real, subsetTerm_eval_real]
        ring
      rw [h1]
      have h2 : (∑ j : Fin S.card, ((coeffInt (eS.symm j).1 : ℤ) : ℝ) * mlMonomial (eS.symm j).1 x) =
          ∑ T ∈ S, ((coeffInt T : ℤ) : ℝ) * mlMonomial T x := by
        rw [Fintype.sum_equiv eS.symm
          (fun j => ((coeffInt (eS.symm j).1 : ℤ) : ℝ) * mlMonomial (eS.symm j).1 x)
          (fun T => ((coeffInt T.1 : ℤ) : ℝ) * mlMonomial T.1 x) (fun _ => rfl)]
        exact Finset.sum_coe_sort S (fun T => ((coeffInt T : ℤ) : ℝ) * mlMonomial T x)
      rw [h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hcoeff_cast T hT]
      ring
    cases hfx : f x with
    | true =>
        have hs : sgnFn f x = -1 := by simp [sgnFn, hfx, sgn]
        rw [hs] at hsum_q
        have hpos_lin : (0 : ℝ) < ((P.linForm x : ℤ) : ℝ) := by
          rw [hlin_cast]; nlinarith
        have hge : (0 : ℤ) ≤ P.linForm x := by exact_mod_cast le_of_lt hpos_lin
        exact decide_eq_true (by simpa [P] using hge)
    | false =>
        have hs : sgnFn f x = 1 := by simp [sgnFn, hfx, sgn]
        rw [hs] at hsum_q
        have hneg_lin : ((P.linForm x : ℤ) : ℝ) < 0 := by
          rw [hlin_cast]; nlinarith
        have hlt : P.linForm x < (0 : ℤ) := by exact_mod_cast hneg_lin
        exact decide_eq_false (not_le.mpr (by simpa [P] using hlt))

/-- Real-weighted, rational-weighted, and integer-weighted order-`≤ d` Perceptrons compute the
exact same class of Boolean functions on `{0, 1}^n`. -/
theorem perceptron_iff_intPerceptron {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f) ↔
      (∃ P : IntPerceptron n, P.OrderLe d ∧ P.Computes f) := by
  constructor
  · intro h
    exact hasThresholdDegLe_imp_intPerceptron ((perceptron_iff_hasThresholdDegLe f).mp h)
  · rintro ⟨P, hord, hcomp⟩
    exact ⟨P.toReal, hord, fun x => (P.toReal_eval x).trans (hcomp x)⟩

/-- Real-weighted and rational-weighted order-`≤ d` Perceptrons compute the exact same class of
Boolean functions on `{0, 1}^n`. -/
theorem perceptron_iff_ratPerceptron {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f) ↔
      (∃ P : RatPerceptron n, P.toReal.OrderLe d ∧ P.toReal.Computes f) := by
  constructor
  · intro h
    obtain ⟨P, hord, hcomp⟩ := (perceptron_iff_intPerceptron f).mp h
    exact ⟨P.toRat, hord, fun x => (P.toReal_eval x).trans (hcomp x)⟩
  · rintro ⟨P, hord, hcomp⟩
    exact ⟨P.toReal, hord, hcomp⟩

/-! ## Section 2: Minsky–Papert `S_m × (S_k)^m` Symmetrization & `AND_m ∘ OR_{4m²}` Lower Bound -/

/-- The Minsky–Papert `AC⁰` depth-2 CNF function `MP_{m, k} := AND_m ∘ OR_k`:
`true` iff every one of the `m` rows of length `k` contains at least one `true` entry. -/
def mpAndOr (m k : ℕ) (x : Fin (m * k) → Bool) : Bool :=
  decide (∀ i : Fin m, ∃ j : Fin k, blockUnflatten x i j = true)

/-- Exact De Morgan duality between `mpAndOr m (4 * m^2)` (`AND_m ∘ OR_{4m²}`) and
`minskyPapertBool m` (`OR_m ∘ AND_{4m²}`). -/
theorem mpAndOr_eq_not_minskyPapert_not (m : ℕ) (x : Fin (m * (4 * m ^ 2)) → Bool) :
    mpAndOr m (4 * m ^ 2) x = !(minskyPapertBool m (fun r => !x r)) := by
  dsimp only [mpAndOr, minskyPapertBool]
  have hbu : ∀ (i : Fin m) (j : Fin (4 * m ^ 2)),
      blockUnflatten (fun r => !x r) i j = !(blockUnflatten x i j) := fun _ _ => rfl
  simp_rw [hbu]
  by_cases h : ∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten x i j = true
  · have hnot : ¬ ∃ i : Fin m, ∀ j : Fin (4 * m ^ 2), (!(blockUnflatten x i j)) = true := by
      push Not
      intro i
      obtain ⟨j, hj⟩ := h i
      exact ⟨j, by simp [hj]⟩
    rw [decide_eq_true h, decide_eq_false hnot]
    rfl
  · push Not at h
    have hnot : ¬ ∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten x i j = true := by
      push Not; exact h
    obtain ⟨i, hi⟩ := h
    have hex : ∃ i : Fin m, ∀ j : Fin (4 * m ^ 2), (!(blockUnflatten x i j)) = true :=
      ⟨i, fun j => by cases hv : blockUnflatten x i j <;> simp_all⟩
    rw [decide_eq_false hnot, decide_eq_true hex]
    rfl

/-- Product symmetry group `S_m × (S_k)^m` acting on `m × k` Boolean grids by permuting rows via
`π : Equiv.Perm (Fin m)` and columns within each row `i` via `σ i : Equiv.Perm (Fin k)`. -/
abbrev RowColGroup (m k : ℕ) := Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k))

private theorem div_lt_of_fin_mul {m k : ℕ} (r : Fin (m * k)) : r.val / k < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ r.isLt)

private theorem pos_right_of_fin_mul {m k : ℕ} (r : Fin (m * k)) : 0 < k := by
  by_contra h0
  have hk0 : k = 0 := by omega
  have hr : r.val < m * k := r.isLt
  have hmk : m * k = 0 := by rw [hk0, Nat.mul_zero]
  omega

/-- Underlying coordinate bijection on `Fin (m * k)` induced by `(π, σ) ∈ S_m × (S_k)^m`. -/
def rowColCoordEquiv {m k : ℕ} (g : RowColGroup m k) : Equiv.Perm (Fin (m * k)) :=
  { toFun := fun r =>
      let i : Fin m := ⟨r.val / k, div_lt_of_fin_mul r⟩
      let j : Fin k := ⟨r.val % k, Nat.mod_lt _ (pos_right_of_fin_mul r)⟩
      ⟨(g.1 i).val * k + (g.2 i j).val, by
        calc
          (g.1 i).val * k + (g.2 i j).val < (g.1 i).val * k + k := Nat.add_lt_add_left (g.2 i j).isLt _
          _ = ((g.1 i).val + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k (g.1 i).isLt⟩
    invFun := fun r =>
      let i' : Fin m := ⟨r.val / k, div_lt_of_fin_mul r⟩
      let j' : Fin k := ⟨r.val % k, Nat.mod_lt _ (pos_right_of_fin_mul r)⟩
      let i : Fin m := g.1.symm i'
      let j : Fin k := (g.2 i).symm j'
      ⟨i.val * k + j.val, by
        calc
          i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩
    left_inv := fun r => by
      have hk : 0 < k := pos_right_of_fin_mul r
      ext
      dsimp only
      set i : Fin m := ⟨r.val / k, div_lt_of_fin_mul r⟩
      set j : Fin k := ⟨r.val % k, Nat.mod_lt _ hk⟩
      have hdiv : ((g.1 i).val * k + (g.2 i j).val) / k = (g.1 i).val := by
        rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt (g.2 i j).isLt, Nat.add_zero]
      have hmod : ((g.1 i).val * k + (g.2 i j).val) % k = (g.2 i j).val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (g.2 i j).isLt]
      have hi' : ∀ hlt, (⟨((g.1 i).val * k + (g.2 i j).val) / k, hlt⟩ : Fin m) = g.1 i :=
        fun _ => Fin.ext hdiv
      have hj' : ∀ hlt, (⟨((g.1 i).val * k + (g.2 i j).val) % k, hlt⟩ : Fin k) = g.2 i j :=
        fun _ => Fin.ext hmod
      rw [hi', hj', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      dsimp only [i, j]
      rw [Nat.mul_comm (r.val / k) k, Nat.div_add_mod]
    right_inv := fun r => by
      have hk : 0 < k := pos_right_of_fin_mul r
      ext
      dsimp only
      set i' : Fin m := ⟨r.val / k, div_lt_of_fin_mul r⟩
      set j' : Fin k := ⟨r.val % k, Nat.mod_lt _ hk⟩
      set i : Fin m := g.1.symm i'
      set j : Fin k := (g.2 i).symm j'
      have hdiv : (i.val * k + j.val) / k = i.val := by
        rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * k + j.val) % k = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hi : ∀ hlt, (⟨(i.val * k + j.val) / k, hlt⟩ : Fin m) = i := fun _ => Fin.ext hdiv
      have hj : ∀ hlt, (⟨(i.val * k + j.val) % k, hlt⟩ : Fin k) = j := fun _ => Fin.ext hmod
      rw [hi, hj]
      dsimp only [i, j]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp only [i', j']
      rw [Nat.mul_comm (r.val / k) k, Nat.div_add_mod] }

/-- Action of `g ∈ S_m × (S_k)^m` on Boolean inputs `x : Fin (m * k) → Bool`. -/
def rowColAct {m k : ℕ} (g : RowColGroup m k) (x : Fin (m * k) → Bool) : Fin (m * k) → Bool :=
  fun r => x (rowColCoordEquiv g r)

/-- `mpAndOr m k` is invariant under every permutation in `S_m × (S_k)^m`. -/
theorem mpAndOr_rowColAct_invariant {m k : ℕ} (g : RowColGroup m k) (x : Fin (m * k) → Bool) :
    mpAndOr m k (rowColAct g x) = mpAndOr m k x := by
  dsimp only [mpAndOr]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [rowColAct, blockUnflatten]
  have hcoord : ∀ (i : Fin m) (j : Fin k) (h1 : i.val * k + j.val < m * k),
      rowColCoordEquiv g ⟨i.val * k + j.val, h1⟩ =
        ⟨(g.1 i).val * k + (g.2 i j).val, by
          calc
            (g.1 i).val * k + (g.2 i j).val < (g.1 i).val * k + k := Nat.add_lt_add_left (g.2 i j).isLt _
            _ = ((g.1 i).val + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k (g.1 i).isLt⟩ := by
    intro i j h1
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    ext
    simp only [rowColCoordEquiv, Equiv.coe_fn_mk]
    have hdiv : (i.val * k + j.val) / k = i.val := by
      rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * k + j.val) % k = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hi : ∀ hlt, (⟨(i.val * k + j.val) / k, hlt⟩ : Fin m) = i := fun _ => Fin.ext hdiv
    have hj : ∀ hlt, (⟨(i.val * k + j.val) % k, hlt⟩ : Fin k) = j := fun _ => Fin.ext hmod
    rw [hi, hj]
  constructor
  · intro h i'
    obtain ⟨j, hj⟩ := h (g.1.symm i')
    rw [hcoord] at hj
    refine ⟨g.2 (g.1.symm i') j, ?_⟩
    simpa [Equiv.apply_symm_apply] using hj
  · intro h i
    obtain ⟨j', hj'⟩ := h (g.1 i)
    refine ⟨(g.2 i).symm j', ?_⟩
    rw [hcoord]
    simpa [Equiv.apply_symm_apply] using hj'

/-- Precomposing any polynomial in `polySubmodule n d` with a coordinate permutation `π` stays in
`polySubmodule n d`. -/
theorem perm_comp_mem_polySubmodule {n d : ℕ} (π : Equiv.Perm (Fin n))
    {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) :
    (fun x => p (fun r => x (π r))) ∈ polySubmodule n d := by
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  have hfn : (fun x : Fin n → Bool => p (fun r => x (π r))) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
        c T • mlMonomial (T.map π.toEmbedding) := by
    funext x
    rw [hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    dsimp only [mlMonomial]
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  rw [hfn]
  refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
  have hcard : (T.map π.toEmbedding).card ≤ d := by
    rw [Finset.card_map]
    exact (Finset.mem_filter.mp hT).2
  exact mlMonomial_mem_polySubmodule hcard

/-- **Minsky–Papert Group Symmetrization (`minskyPapert_group_symmetrize`):**
Averaging any degree-`≤ d` sign-representing polynomial for `mpAndOr m k` over the product
symmetry group `S_m × (S_k)^m` produces an `S_m × (S_k)^m`-invariant polynomial of degree `≤ d`
that still sign-represents `mpAndOr m k`. -/
theorem minskyPapert_group_symmetrize {m k d : ℕ} {p : (Fin (m * k) → Bool) → ℝ}
    (hp : p ∈ polySubmodule (m * k) d)
    (hsgn : ∀ x, 0 < sgnFn (mpAndOr m k) x * p x) :
    ∃ q : (Fin (m * k) → Bool) → ℝ,
      q ∈ polySubmodule (m * k) d ∧
      (∀ g : RowColGroup m k, ∀ x, q (rowColAct g x) = q x) ∧
      (∀ x, 0 < sgnFn (mpAndOr m k) x * q x) := by
  let G := RowColGroup m k
  let q : (Fin (m * k) → Bool) → ℝ := fun x => ∑ g : G, p (rowColAct g x)
  have hq_mem : q ∈ polySubmodule (m * k) d := by
    have hfn : q = ∑ g : G, fun x => p (rowColAct g x) := by
      funext x; simp [q]
    rw [hfn]
    refine Submodule.sum_mem _ fun g _ => perm_comp_mem_polySubmodule (rowColCoordEquiv g) hp
  have hq_inv : ∀ h : G, ∀ x, q (rowColAct h x) = q x := by
    intro h x
    dsimp only [q]
    let actEquiv : G ≃ G :=
      { toFun := fun g => (g.1.trans h.1, fun i => (g.2 i).trans (h.2 (g.1 i)))
        invFun := fun g => (g.1.trans h.1.symm, fun i => (g.2 i).trans (h.2 (g.1.trans h.1.symm i)).symm)
        left_inv := fun g => by
          ext i j
          · simp
          · simp
        right_inv := fun g => by
          ext i j
          · simp
          · simp }
    refine Fintype.sum_equiv actEquiv _ _ fun g => ?_
    congr 1
    funext r
    dsimp only [rowColAct, actEquiv]
    have hk : 0 < k := pos_right_of_fin_mul r
    congr 1
    ext
    simp only [rowColCoordEquiv, Equiv.coe_fn_mk]
    set i : Fin m := ⟨r.val / k, div_lt_of_fin_mul r⟩
    set j : Fin k := ⟨r.val % k, Nat.mod_lt _ hk⟩
    have hdiv : ((g.1 i).val * k + (g.2 i j).val) / k = (g.1 i).val := by
      rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt (g.2 i j).isLt, Nat.add_zero]
    have hmod : ((g.1 i).val * k + (g.2 i j).val) % k = (g.2 i j).val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (g.2 i j).isLt]
    have hi : ∀ hlt, (⟨((g.1 i).val * k + (g.2 i j).val) / k, hlt⟩ : Fin m) = g.1 i :=
      fun _ => Fin.ext hdiv
    have hj : ∀ hlt, (⟨((g.1 i).val * k + (g.2 i j).val) % k, hlt⟩ : Fin k) = g.2 i j :=
      fun _ => Fin.ext hmod
    rw [hi, hj]
    rfl
  have hq_sgn : ∀ x, 0 < sgnFn (mpAndOr m k) x * q x := by
    intro x
    dsimp only [q]
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset G).Nonempty := ⟨(Equiv.refl _, fun _ => Equiv.refl _), Finset.mem_univ _⟩
    refine Finset.sum_pos (fun g _ => ?_) hne
    have hinv : sgnFn (mpAndOr m k) (rowColAct g x) = sgnFn (mpAndOr m k) x := by
      simp [sgnFn, mpAndOr_rowColAct_invariant]
    rw [← hinv]
    exact hsgn (rowColAct g x)
  exact ⟨q, hq_mem, hq_inv, hq_sgn⟩

/-- **Minsky–Papert / Beigel Sign-Degree Lower Bound for `AND_m ∘ OR_{4m²}`
(`mpAndOr_thresholdDeg_lb`):**
For every `m ≥ 1` and `d < m`, `AND_m ∘ OR_{4m²}` cannot be sign-represented by any polynomial of
degree `≤ d` (`deg_±(AND_m ∘ OR_{4m²}) ≥ m = Ω(N^{1/3})`), proved directly via quadratic curve
symmetrization `w_i(t) = (t - 2(i + 1))²`. -/
theorem mpAndOr_thresholdDeg_lb {m d : ℕ} (hm : 1 ≤ m) (hdm : d < m) :
    ¬ HasThresholdDegLe (sgnFn (mpAndOr m (4 * m ^ 2))) d := by
  rintro ⟨p, hp, hpos⟩
  let k : ℕ := 4 * m ^ 2
  let wPoly : Fin m → ℝ[X] := fun i =>
    (X - C (2 * ((i.val + 1 : ℕ) : ℝ))) ^ 2
  have hwdeg : ∀ i : Fin m, (wPoly i).natDegree ≤ 2 := by
    intro i
    dsimp only [wPoly]
    have hlin : (X - C (2 * ((i.val + 1 : ℕ) : ℝ))).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_X_le (R := ℝ)) (by rw [natDegree_C]; omega))
    exact (natDegree_pow_le).trans (by omega)
  obtain ⟨R, hRdeg, hRavg⟩ := block_symmetrize_univariate_exists hp wPoly hwdeg
  have hwt_spec : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m + 1 →
      ∃ w : Fin m → ℕ, (∀ i, w i ≤ k) ∧
        (∀ i, (wPoly i).eval (t : ℝ) = (w i : ℝ)) ∧
        (Even t → ∃ i : Fin m, w i = 0) ∧
        (Odd t → ∀ i : Fin m, 1 ≤ w i) := by
    intro t ht1 ht2
    let w : Fin m → ℕ := fun i =>
      Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2
    have hdiff_bd : ∀ i : Fin m, w i < k := by
      intro i
      dsimp only [w]
      have hi2 : (i.val + 1 : ℤ) ≤ m := by exact_mod_cast i.isLt
      have ht1z : (1 : ℤ) ≤ t := by exact_mod_cast ht1
      have ht2z : (t : ℤ) ≤ 2 * m + 1 := by exact_mod_cast ht2
      have hsq : Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ≤ 2 * m - 1 := by
        rcases le_or_gt 0 ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) with hnn | hneg
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) ≤
              ((2 * m - 1 : ℕ) : ℤ) := by
            rw [Int.natAbs_of_nonneg hnn]
            omega
          exact Int.ofNat_le.mp hz
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) ≤
              ((2 * m - 1 : ℕ) : ℤ) := by
            rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)]
            omega
          exact Int.ofNat_le.mp hz
      have hsq2 : Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2 ≤ (2 * m - 1) ^ 2 :=
        Nat.pow_le_pow_left hsq 2
      have hk_gt : (2 * m - 1) ^ 2 < k := by
        dsimp only [k]
        zify [show 1 ≤ 2 * m by omega]
        nlinarith
      exact lt_of_le_of_lt hsq2 hk_gt
    refine ⟨w, fun i => le_of_lt (hdiff_bd i), fun i => ?_, ?_, ?_⟩
    · dsimp only [wPoly, w]
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      rw [Nat.cast_pow]
      have habs : ((t : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) ^ 2 =
          ((Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ^ 2 := by
        rw [Int.natCast_natAbs, Int.cast_abs, sq_abs]
        push_cast; rfl
      simp [habs]
    · intro heven
      obtain ⟨r, hr⟩ := heven
      refine ⟨⟨r - 1, by omega⟩, ?_⟩
      dsimp only [w]
      have hzero : (t : ℤ) - 2 * (((⟨r - 1, by omega⟩ : Fin m).val + 1 : ℕ) : ℤ) = 0 := by
        dsimp only; omega
      rw [hzero]; simp
    · intro hodd i
      dsimp only [w]
      have hne : (t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ) ≠ 0 := by
        obtain ⟨r, hr⟩ := hodd; omega
      exact Nat.pow_pos (Int.natAbs_pos.mpr hne)
  have hR_sign : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m + 1 →
      (Even t → 0 < R.eval (t : ℝ)) ∧ (Odd t → R.eval (t : ℝ) < 0) := by
    intro t ht1 ht2
    obtain ⟨w, hwk, hwx, hev, hod⟩ := hwt_spec t ht1 ht2
    have havg := hRavg (t : ℝ) w hwk hwx
    let ZSet := Finset.univ.filter (fun z : Fin m → Fin k → Bool =>
      ∀ i : Fin m, hammingWeight (z i) = w i)
    have hZ_ne : ZSet.Nonempty := by
      have hfib : ∀ i : Fin m, ∃ u : Fin k → Bool, hammingWeight u = w i := fun i => by
        refine ⟨fun j => decide (j.val < w i), ?_⟩
        dsimp only [hammingWeight]
        have hfilt : (Finset.univ.filter fun j : Fin k => decide (j.val < w i) = true) =
            Finset.univ.filter fun j : Fin k => j.val < w i := by ext j; simp
        rw [hfilt]
        have hbij : (Finset.univ.filter fun j : Fin k => j.val < w i).card = (Finset.range (w i)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro a _ b _ h; exact Fin.ext h
          · intro a ha
            have haw : a < w i := Finset.mem_range.mp ha
            exact ⟨⟨a, lt_of_lt_of_le haw (hwk i)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩, rfl⟩
        rw [hbij, Finset.card_range]
      choose u hu using hfib
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    have hprod_pos : 0 < ∏ i : Fin m, (Nat.choose k (w i) : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hwk i))
    constructor
    · intro ht_even
      obtain ⟨i₀, hi₀⟩ := hev ht_even
      have hterm_pos : ∀ z ∈ ZSet, 0 < p (blockFlatten z) := by
        intro z hz
        have hzw := (Finset.mem_filter.mp hz).2
        have hfalse : mpAndOr m k (blockFlatten z) = false := by
          simp only [mpAndOr, decide_eq_false_iff_not, not_forall, not_exists]
          refine ⟨i₀, fun j => ?_⟩
          rw [blockUnflatten_flatten]
          have hw0 : hammingWeight (z i₀) = 0 := (hzw i₀).trans hi₀
          have hor0 : orBool (z i₀) = false := (orBool_eq_false_iff (z i₀)).mpr hw0
          simp only [orBool, decide_eq_false_iff_not, not_exists] at hor0
          exact hor0 j
        have hpz := hpos (blockFlatten z)
        have hs : sgnFn (mpAndOr m k) (blockFlatten z) = 1 := by simp [sgnFn, hfalse, sgn]
        rw [hs, one_mul] at hpz
        exact hpz
      have hsum_pos : 0 < ∑ z ∈ ZSet, p (blockFlatten z) := Finset.sum_pos hterm_pos hZ_ne
      rw [← havg] at hsum_pos
      exact pos_of_mul_pos_right hsum_pos (le_of_lt hprod_pos)
    · intro ht_odd
      have hterm_neg : ∀ z ∈ ZSet, p (blockFlatten z) < 0 := by
        intro z hz
        have hzw := (Finset.mem_filter.mp hz).2
        have htrue : mpAndOr m k (blockFlatten z) = true := by
          simp only [mpAndOr, decide_eq_true_eq]
          intro i
          have hwpos : 0 < hammingWeight (z i) := by
            have := hod ht_odd i; rw [← hzw i] at this; omega
          have hne_i : (Finset.univ.filter fun j : Fin k => z i j = true).Nonempty :=
            Finset.card_pos.mp hwpos
          obtain ⟨j, hj⟩ := hne_i
          exact ⟨j, by rw [blockUnflatten_flatten]; exact (Finset.mem_filter.mp hj).2⟩
        have hpz := hpos (blockFlatten z)
        have hs : sgnFn (mpAndOr m k) (blockFlatten z) = -1 := by simp [sgnFn, htrue, sgn]
        rw [hs, neg_mul, one_mul] at hpz
        linarith
      have hsum_neg : (∑ z ∈ ZSet, p (blockFlatten z)) < 0 := by
        have : 0 < ∑ z ∈ ZSet, (-p (blockFlatten z)) :=
          Finset.sum_pos (fun z hz => neg_pos.mpr (hterm_neg z hz)) hZ_ne
        rw [Finset.sum_neg_distrib] at this
        linarith
      rw [← havg] at hsum_neg
      by_contra hge
      push Not at hge
      have : 0 ≤ (∏ i : Fin m, (Nat.choose k (w i) : ℝ)) * R.eval (t : ℝ) :=
        mul_nonneg (le_of_lt hprod_pos) hge
      linarith
  have hR_ne : R ≠ 0 := by
    intro hz
    have h1 := (hR_sign 1 (by omega) (by omega)).2 (by decide)
    simp [hz] at h1
  have hroots : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m →
      ∃ r ∈ Set.Ioo (t : ℝ) ((t + 1 : ℕ) : ℝ), r ∈ R.roots := by
    intro t ht1 ht2
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    rcases Nat.even_or_odd t with hev | hod
    · have hgt_ev := (hR_sign t ht1 (by omega)).1 hev
      have hod1 : Odd (t + 1) := hev.add_one
      have hlt_od := (hR_sign (t + 1) (by omega) (by omega)).2 hod1
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (R.eval ((t + 1 : ℕ) : ℝ)) (R.eval (t : ℝ)) :=
        ⟨le_of_lt hlt_od, le_of_lt hgt_ev⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc' hle (Polynomial.continuous R).continuousOn hzero_mem
      have hr_ne1 : r ≠ (t : ℝ) := fun he => by rw [he] at hr_eq; linarith
      have hr_ne2 : r ≠ ((t + 1 : ℕ) : ℝ) := fun he => by rw [he] at hr_eq; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩,
        (mem_roots hR_ne).mpr hr_eq⟩
    · have hlt_od := (hR_sign t ht1 (by omega)).2 hod
      have hev1 : Even (t + 1) := hod.add_one
      have hgt_ev := (hR_sign (t + 1) (by omega) (by omega)).1 hev1
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (R.eval (t : ℝ)) (R.eval ((t + 1 : ℕ) : ℝ)) :=
        ⟨le_of_lt hlt_od, le_of_lt hgt_ev⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc hle (Polynomial.continuous R).continuousOn hzero_mem
      have hr_ne1 : r ≠ (t : ℝ) := fun he => by rw [he] at hr_eq; linarith
      have hr_ne2 : r ≠ ((t + 1 : ℕ) : ℝ) := fun he => by rw [he] at hr_eq; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩,
        (mem_roots hR_ne).mpr hr_eq⟩
  choose r_fn hr_mem hr_root using fun t : Fin (2 * m) =>
    hroots (t.val + 1) (by omega) (by omega)
  let rootSet : Finset ℝ := Finset.univ.image r_fn
  have hinj : Function.Injective r_fn := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have ha := hr_mem a; have hb := hr_mem b
      have hstep : ((a.val + 1 + 1 : ℕ) : ℝ) ≤ ((b.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a.val + 1 + 1 ≤ b.val + 1 by omega)
      linarith [ha.2, hb.1]
    · exact hne (Fin.ext heq)
    · have ha := hr_mem a; have hb := hr_mem b
      have hstep : ((b.val + 1 + 1 : ℕ) : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show b.val + 1 + 1 ≤ a.val + 1 by omega)
      linarith [hb.2, ha.1]
  have hcard_eq : rootSet.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsub : rootSet.val ⊆ R.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact hr_root t
  have hle_roots := Multiset.card_le_card ((Multiset.le_iff_subset rootSet.nodup).mpr hsub)
  have hrcard : rootSet.val.card = 2 * m := hcard_eq
  have hrc := card_roots' R
  omega

/-- **Unconditional Minsky–Papert / Beigel Perceptron Order Lower Bound
(`mpAndOr_perceptron_order_lb`):**
Every real-weighted Perceptron computing `AND_m ∘ OR_{4m²}` (`m ≥ 1`) has order at least `m`
(and hence `4 * P.order ^ 3 ≥ m * (4 * m ^ 2)`, i.e., `Ω(N^{1/3})` in input size `N = 4 m³`). -/
theorem mpAndOr_perceptron_order_lb {m : ℕ} (hm : 1 ≤ m)
    (P : Perceptron (m * (4 * m ^ 2))) (hcomp : P.Computes (mpAndOr m (4 * m ^ 2))) :
    m ≤ P.order ∧ m * (4 * m ^ 2) ≤ 4 * P.order ^ 3 := by
  have hge : m ≤ P.order := by
    by_contra hlt
    push Not at hlt
    have htd : HasThresholdDegLe (sgnFn (mpAndOr m (4 * m ^ 2))) P.order :=
      perceptron_imp_hasThresholdDegLe P ((P.orderLe_iff_order_le P.order).mpr le_rfl) hcomp
    exact mpAndOr_thresholdDeg_lb hm hlt htd
  refine ⟨hge, ?_⟩
  have hpow : m ^ 3 ≤ P.order ^ 3 := Nat.pow_le_pow_left hge 3
  calc
    m * (4 * m ^ 2) = 4 * m ^ 3 := by ring
    _ ≤ 4 * P.order ^ 3 := Nat.mul_le_mul_left 4 hpow

/-- Sharpness upper bound: `mpAndOr m k` is computed by an explicit order-`≤ m` Perceptron
(via the degree-`m` product polynomial `∏_i (∑_j x_{i,j}) - 1/2`), so `order(MP_{m, 4m²}) = m`
exactly. -/
theorem mpAndOr_perceptron_order_ub (m k : ℕ) :
    ∃ P : Perceptron (m * k), P.OrderLe m ∧ P.Computes (mpAndOr m k) := by
  rw [perceptron_iff_hasThresholdDegLe]
  let rowSum : Fin m → (Fin (m * k) → Bool) → ℝ := fun i x =>
    ∑ j : Fin k, boolToReal (blockUnflatten x i j)
  have hrow_mem : ∀ i : Fin m, rowSum i ∈ polySubmodule (m * k) 1 := by
    intro i
    have hfn : rowSum i = ∑ j : Fin k, fun x : Fin (m * k) → Bool =>
        mlMonomial ({⟨i.val * k + j.val, by
          calc
            i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩} : Finset (Fin (m * k))) x := by
      funext x
      simp only [rowSum, Finset.sum_apply, blockUnflatten, boolToReal, mlMonomial]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mem_singleton, forall_eq]
      rfl
    rw [hfn]
    refine Submodule.sum_mem _ fun j _ => mlMonomial_mem_polySubmodule (by simp)
  have hprod_mem : ∀ S : Finset (Fin m),
      (fun x : Fin (m * k) → Bool => ∏ i ∈ S, rowSum i x) ∈ polySubmodule (m * k) S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simpa using (const_mem_polySubmodule (n := m * k) (d := 0) (1 : ℝ))
    | insert a s ha ih =>
        have heq : (fun x : Fin (m * k) → Bool => ∏ i ∈ insert a s, rowSum i x) =
            fun x => rowSum a x * ∏ i ∈ s, rowSum i x := by
          funext x; rw [Finset.prod_insert ha]
        rw [heq, Finset.card_insert_of_notMem ha, Nat.add_comm]
        exact mul_mem_polySubmodule (hrow_mem a) ih
  let p : (Fin (m * k) → Bool) → ℝ := fun x => (1 / 2 : ℝ) - ∏ i : Fin m, rowSum i x
  have hp_mem : p ∈ polySubmodule (m * k) m := by
    refine Submodule.sub_mem _ (const_mem_polySubmodule (1 / 2)) ?_
    simpa using hprod_mem Finset.univ
  refine ⟨p, hp_mem, fun x => ?_⟩
  cases hmp : mpAndOr m k x with
  | true =>
      have hall : ∀ i : Fin m, ∃ j : Fin k, blockUnflatten x i j = true := by
        simpa [mpAndOr] using hmp
      have hge1 : ∀ i : Fin m, (1 : ℝ) ≤ rowSum i x := fun i => by
        obtain ⟨j₀, hj₀⟩ := hall i
        have hle := Finset.single_le_sum (f := fun j : Fin k => boolToReal (blockUnflatten x i j))
          (fun j _ => by dsimp only [boolToReal]; split_ifs <;> norm_num) (Finset.mem_univ j₀)
        have hv : boolToReal (blockUnflatten x i j₀) = 1 := by simp [boolToReal, hj₀]
        dsimp only [rowSum]
        linarith
      have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin m, rowSum i x := by
        have haux : ∀ S : Finset (Fin m), (1 : ℝ) ≤ ∏ i ∈ S, rowSum i x := fun S => by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have ha1 := hge1 a
              nlinarith
        exact haux Finset.univ
      have hs : sgnFn (mpAndOr m k) x = -1 := by simp [sgnFn, hmp, sgn]
      rw [hs]
      dsimp only [p]
      linarith
  | false =>
      have hex : ∃ i : Fin m, ∀ j : Fin k, blockUnflatten x i j = false := by
        simp only [mpAndOr, decide_eq_false_iff_not, not_forall, not_exists] at hmp
        obtain ⟨i, hi⟩ := hmp
        exact ⟨i, fun j => by cases hv : blockUnflatten x i j <;> simp_all⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hrow0 : rowSum i₀ x = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [boolToReal, hi₀ j]
      have hprod0 : (∏ i : Fin m, rowSum i x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hrow0
      have hs : sgnFn (mpAndOr m k) x = 1 := by simp [sgnFn, hmp, sgn]
      rw [hs]
      dsimp only [p]
      rw [hprod0]
      norm_num

/-! ## Section 3: Exact `PARITY_n` Perceptron Order -/

/-- Negating a Boolean function preserves threshold degree `HasThresholdDegLe`. -/
theorem hasThresholdDegLe_not {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasThresholdDegLe (sgnFn f) d) :
    HasThresholdDegLe (sgnFn (fun x => !f x)) d := by
  obtain ⟨p, hp, hpos⟩ := h
  refine ⟨-p, Submodule.neg_mem _ hp, fun x => ?_⟩
  have hneg : sgnFn (fun x => !f x) x = -sgnFn f x := by
    cases hfx : f x <;> simp [sgnFn, hfx, sgn]
  rw [hneg, Pi.neg_apply, neg_mul_neg]
  exact hpos x

/-- **Exact `PARITY_n` Perceptron Order Lower Bound (`parity_perceptron_order_lb`):**
Every real-weighted Perceptron computing `PARITY_n` (or its negation `¬PARITY_n`) has order at
least `n`. -/
theorem parity_perceptron_order_lb {n : ℕ} (P : Perceptron n) (b : Bool)
    (hcomp : P.Computes (fun x => xor b (parityBool x))) : n ≤ P.order := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
      by_contra hlt
      push Not at hlt
      have hle : P.order ≤ m := Nat.le_of_lt_succ hlt
      have htd : HasThresholdDegLe (sgnFn (fun x => xor b (parityBool x))) m :=
        hasThresholdDegLe_mono hle
          (perceptron_imp_hasThresholdDegLe P ((P.orderLe_iff_order_le P.order).mpr le_rfl) hcomp)
      have htd_par : HasThresholdDegLe (sgnFn (parityBool (n := m + 1))) m := by
        cases b with
        | false => simpa using htd
        | true =>
            have hnot := hasThresholdDegLe_not htd
            have heq : (fun x : Fin (m + 1) → Bool => !(xor true (parityBool x))) = parityBool := by
              funext x; cases parityBool x <;> rfl
            rwa [heq] at hnot
      exact (parity_deg_exact_lb (n := m + 1) (by omega)).2 htd_par

/-- `PARITY_n` is computed by an explicit order-`≤ n` Perceptron (via the top Walsh character). -/
theorem parity_perceptron_order_ub (n : ℕ) :
    ∃ P : Perceptron n, P.OrderLe n ∧ P.Computes (parityBool (n := n)) := by
  rw [perceptron_iff_hasThresholdDegLe]
  refine ⟨walshChi (Finset.univ : Finset (Fin n)), walshChi_mem_polySubmodule (by simp), fun x => ?_⟩
  have heq : walshChi (Finset.univ : Finset (Fin n)) x = sgnFn parityBool x := by
    simpa [sgnFn] using (sgn_parityBool x).symm
  rw [heq, sgnFn_mul_self]
  norm_num

/-- Exact order characterization of `PARITY_n`: an order-`≤ d` Perceptron computes `PARITY_n` iff
`n ≤ d`. -/
theorem parity_exact_perceptron_order (n d : ℕ) :
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes (parityBool (n := n))) ↔ n ≤ d := by
  constructor
  · rintro ⟨P, hord, hcomp⟩
    have hlb := parity_perceptron_order_lb P false (by simpa using hcomp)
    exact hlb.trans ((P.orderLe_iff_order_le d).mp hord)
  · intro hnd
    obtain ⟨P, hord, hcomp⟩ := parity_perceptron_order_ub n
    exact ⟨P, fun j => (hord j).trans hnd, hcomp⟩

/-! ## Section 4: `OMB_n` (Odd-Max-Bit), `THR_1` vs. `MAJ`, & Beigel's Weight-Degree Lower Bound -/

/-- The Odd-Max-Bit function `OMB_n : {0, 1}^n → Bool`: returns `true` iff there exists an index
`i < n` with `x i = true` and the largest such index `i` is odd (`i.val % 2 = 1`). -/
def ombBool : ∀ n : ℕ, (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, x => if x (Fin.last n) then decide (n % 2 = 1) else ombBool n (fun i => x i.castSucc)

/-- `ombBool n` evaluates to `false` on the all-zeros input. -/
theorem ombBool_all_false : ∀ n : ℕ, ombBool n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp [ombBool, ombBool_all_false n]

/-- If `x k = true` and every strictly larger index `j > k` satisfies `x j = false`, then
`ombBool n x = decide (k.val % 2 = 1)`. -/
theorem ombBool_eq_of_max {n : ℕ} (x : Fin n → Bool) (k : Fin n) (hk : x k = true)
    (hmax : ∀ j : Fin n, k.val < j.val → x j = false) :
    ombBool n x = decide (k.val % 2 = 1) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      by_cases hkm : k.val = m
      · have hkeq : k = Fin.last m := Fin.ext hkm
        subst hkeq
        simp [ombBool, hk]
      · have hklt : k.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkm
        have hlast : x (Fin.last m) = false := hmax (Fin.last m) hklt
        simp only [ombBool, hlast, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun i => x i.castSucc) ⟨k.val, hklt⟩ hk fun j hj => hmax j.castSucc hj

/-- If every index `j ≥ m` is `false`, then `ombBool n x` depends only on the prefix `< m`. -/
theorem ombBool_eq_of_prefix_zero {n : ℕ} {x y : Fin n → Bool} {m : ℕ}
    (hpre : ∀ i : Fin n, i.val < m → x i = y i)
    (hx : ∀ i : Fin n, m ≤ i.val → x i = false)
    (hy : ∀ i : Fin n, m ≤ i.val → y i = false) :
    ombBool n x = ombBool n y := by
  have heq : x = y := funext fun i => by
    by_cases him : i.val < m
    · exact hpre i him
    · rw [hx i (Nat.le_of_not_lt him), hy i (Nat.le_of_not_lt him)]
  rw [heq]

/-- Exponential-weight order-`1` integer Perceptron computing `OMB_n`: weights `(-1)^(i+1) · 2^i`
and threshold `1`. -/
def ombExpThr1 (n : ℕ) : IntPerceptron n where
  s := n
  terms := fun i => [⟨i, true⟩]
  w := fun i => if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)
  θ := 1

private theorem sum_pow_two_lt (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 : ℤ) ^ j) = (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- **`OMB_n` Exponential-Weight `THR_1` Upper Bound (`omb_thr1_exp_weight_ub`):**
`ombExpThr1 n` has order at most `1`, `n` terms, and computes `ombBool n` exactly. -/
theorem omb_thr1_exp_weight_ub (n : ℕ) :
    (ombExpThr1 n).OrderLe 1 ∧ (ombExpThr1 n).Computes (ombBool n) := by
  refine ⟨fun _ => le_rfl, fun x => ?_⟩
  have hlin : (ombExpThr1 n).linForm x =
      ∑ i : Fin n, (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) *
        boolToInt (x i) := by
    dsimp only [ombExpThr1, IntPerceptron.linForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PerceptronTerm.eval, PerceptronLit.eval]
  dsimp only [IntPerceptron.eval]
  rw [hlin]
  by_cases hall : ∀ i : Fin n, x i = false
  · have hzero : (∑ i : Fin n, (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) *
        boolToInt (x i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hall i, boolToInt]
    have hx0 : x = fun _ => false := funext hall
    subst hx0
    rw [hzero, ombBool_all_false]
    dsimp only [ombExpThr1]
    rfl
  · push Not at hall
    let T : Finset (Fin n) := Finset.univ.filter fun i => x i = true
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hv : x i <;> simp_all⟩⟩
    let k : Fin n := T.max' hTne
    have hk_true : x k = true := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hk_max : ∀ j : Fin n, k.val < j.val → x j = false := by
      intro j hj
      by_contra hne
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hv : x j <;> simp_all⟩
      have hle : j ≤ k := Finset.le_max' T j hjT
      exact absurd hj (not_lt.mpr hle)
    rw [ombBool_eq_of_max x k hk_true hk_max]
    have hsplit : (∑ i : Fin n, (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) *
        boolToInt (x i)) =
        (if k.val % 2 = 1 then (2 : ℤ) ^ k.val else -((2 : ℤ) ^ k.val)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) * boolToInt (x i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [hk_true, boolToInt, ↓reduceIte, mul_one]
      congr 1
      refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Finset.mem_filter.mp hi).2,
        Finset.mem_univ _⟩) ?_).symm
      intro i hi hnot
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬ i.val < k.val := by simpa using hnot
      have hgt : k.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (fun h => hne (Fin.ext h.symm))
      simp [hk_max i hgt, boolToInt]
    have htail_abs : |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
        (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) * boolToInt (x i)| ≤
        (2 : ℤ) ^ k.val - 1 := by
      calc
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
            (if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) * boolToInt (x i)|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
              |(if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)) * boolToInt (x i)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), (2 : ℤ) ^ i.val := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
              cases x i <;> split_ifs <;> simp [boolToInt, abs_of_nonneg h2pos]
        _ = ∑ j ∈ Finset.range k.val, (2 : ℤ) ^ j := by
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              · intro a _ b _ h; exact Fin.ext h
              · intro j hj
                have hjk : j < k.val := Finset.mem_range.mp hj
                exact ⟨⟨j, lt_trans hjk k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
        _ = (2 : ℤ) ^ k.val - 1 := sum_pow_two_lt k.val
    rw [hsplit]
    rw [abs_le] at htail_abs
    dsimp only [ombExpThr1]
    by_cases hodd : k.val % 2 = 1
    · simp only [hodd, ↓reduceIte, decide_true]
      exact decide_eq_true (by linarith)
    · simp only [hodd, ↓reduceIte, decide_false]
      exact decide_eq_false (by linarith)

/-- Exact alternating Fibonacci sum identities:
`1 + ∑_{i < r} fib(2i + 2) = fib(2r + 1)` and `1 + ∑_{i < r} fib(2i + 3) = fib(2r + 2)`. -/
private theorem fib_sum_even_indices : ∀ r : ℕ,
    1 + ∑ i ∈ Finset.range r, Nat.fib (2 * i + 2) = Nat.fib (2 * r + 1)
  | 0 => by simp [Nat.fib_one]
  | r + 1 => by
      rw [Finset.sum_range_succ, ← Nat.add_assoc, fib_sum_even_indices r]
      have hfib : Nat.fib (2 * r + 3) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := by
        rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, Nat.fib_add_two]
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega, hfib]

private theorem fib_sum_odd_indices : ∀ r : ℕ,
    1 + ∑ i ∈ Finset.range r, Nat.fib (2 * i + 3) = Nat.fib (2 * r + 2)
  | 0 => by simp [Nat.fib_two]
  | r + 1 => by
      rw [Finset.sum_range_succ, ← Nat.add_assoc, fib_sum_odd_indices r]
      have hfib : Nat.fib (2 * r + 4) = Nat.fib (2 * r + 2) + Nat.fib (2 * r + 3) := by
        rw [show 2 * r + 4 = (2 * r + 2) + 2 by omega, Nat.fib_add_two]
      rw [show 2 * (r + 1) + 2 = 2 * r + 4 by omega, hfib]

/-- **Exact Order-`1` Fibonacci Weight Lower Bound for `OMB_n` (`omb_linear_int_weight_lb`):**
Every integer linear threshold gate `θ ≤ ∑ w_i x_i` computing `ombBool n` satisfies
`Nat.fib k ≤ (w k).natAbs` for every `1 ≤ k < n` (sharp up to sign!). -/
theorem omb_linear_int_weight_lb {n : ℕ} (w : Fin n → ℤ) (θ : ℤ)
    (hcomp : ∀ x : Fin n → Bool,
      decide (θ ≤ ∑ i : Fin n, w i * boolToInt (x i)) = ombBool n x) :
    ∀ k : Fin n, 1 ≤ k.val →
      (k.val % 2 = 1 → (Nat.fib k.val : ℤ) ≤ w k) ∧
      (k.val % 2 = 0 → (Nat.fib k.val : ℤ) ≤ -w k) := by
  have hθ_pos : 1 ≤ θ := by
    have h0 := hcomp (fun _ => false)
    rw [ombBool_all_false] at h0
    simp only [boolToInt, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      decide_eq_false_iff_not, not_le] at h0
    omega
  have hstrong : ∀ m : ℕ, ∀ k : Fin n, k.val = m → 1 ≤ k.val →
      (k.val % 2 = 1 → (Nat.fib k.val : ℤ) ≤ w k ∧ θ ≤ w k) ∧
      (k.val % 2 = 0 → (Nat.fib k.val : ℤ) ≤ -w k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k hkm hk1
      subst hkm
      constructor
      · intro hodd
        let r : ℕ := k.val / 2
        have hkr : k.val = 2 * r + 1 := by omega
        let x : Fin n → Bool := fun j =>
          decide (j = k ∨ (2 ≤ j.val ∧ j.val < k.val ∧ j.val % 2 = 0))
        have hxk : x k = true := by simp [x]
        have hxmax : ∀ j : Fin n, k.val < j.val → x j = false := fun j hj => by
          simp only [x, decide_eq_false_iff_not, not_or, not_and]
          exact ⟨Fin.ne_of_gt hj, fun _ hlt => absurd hlt (not_lt.mpr (le_of_lt hj))⟩
        have htrue : θ ≤ ∑ i : Fin n, w i * boolToInt (x i) := by
          have hc := hcomp x
          rw [ombBool_eq_of_max x k hxk hxmax] at hc
          simp only [hodd, decide_true, decide_eq_true_eq] at hc
          exact hc
        let evIdx : Fin r → Fin n := fun j => ⟨2 * j.val + 2, by have := j.isLt; have := k.isLt; omega⟩
        have hsum_eq : (∑ i : Fin n, w i * boolToInt (x i)) =
            w k + ∑ j : Fin r, w (evIdx j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hwk_term : w k * boolToInt (x k) = w k := by simp [hxk, boolToInt]
          rw [hwk_term]
          congr 1
          let E : Finset (Fin n) := (Finset.univ.erase k).filter fun i =>
            2 ≤ i.val ∧ i.val < k.val ∧ i.val % 2 = 0
          have hsub : (∑ i ∈ Finset.univ.erase k, w i * boolToInt (x i)) = ∑ i ∈ E, w i := by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun i : Fin n => 2 ≤ i.val ∧ i.val < k.val ∧ i.val % 2 = 0) (Finset.univ.erase k))]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hcond := (Finset.mem_filter.mp hi).2
              have hxi : x i = true := decide_eq_true (Or.inr hcond)
              simp [hxi, boolToInt]
            · intro i hi hnotE
              have hne : i ≠ k := (Finset.mem_erase.mp hi).1
              have hxi : x i = false := by
                simp only [x, decide_eq_false_iff_not, not_or]
                exact ⟨hne, fun h => hnotE (Finset.mem_filter.mpr ⟨hi, h⟩)⟩
              simp [hxi, boolToInt]
          rw [hsub]
          refine Finset.sum_bij (fun i hi => ⟨(i.val - 2) / 2, by
              have hcond := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb heq
            have hca := (Finset.mem_filter.mp ha).2
            have hcb := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val heq
            dsimp only at hv
            exact Fin.ext (by omega)
          · intro j _
            have hjr := j.isLt
            refine ⟨evIdx j, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_lt (by change 2 * j.val + 2 < k.val; omega),
                Finset.mem_univ _⟩,
                by change 2 ≤ 2 * j.val + 2 ∧ 2 * j.val + 2 < k.val ∧ (2 * j.val + 2) % 2 = 0; omega⟩,
              Fin.ext (by change (2 * j.val + 2 - 2) / 2 = j.val; omega)⟩
          · intro i hi
            have hcond := (Finset.mem_filter.mp hi).2
            congr 1
            exact Fin.ext (by change i.val = 2 * ((i.val - 2) / 2) + 2; omega)
        have hneg_sum : (∑ j : Fin r, (Nat.fib (2 * j.val + 2) : ℤ)) ≤
            -(∑ j : Fin r, w (evIdx j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have hjr := j.isLt
          exact (ih (2 * j.val + 2) (by omega) (evIdx j) rfl
            (by change 1 ≤ 2 * j.val + 2; omega)).2 (by change (2 * j.val + 2) % 2 = 0; omega)
        have hfib_eq : (Nat.fib k.val : ℤ) =
            1 + ∑ j : Fin r, (Nat.fib (2 * j.val + 2) : ℤ) := by
          have hnat := fib_sum_even_indices r
          rw [← hkr, ← Fin.sum_univ_eq_sum_range (fun j => Nat.fib (2 * j + 2)) r] at hnat
          exact_mod_cast hnat.symm
        have hwk_ge_θ : θ ≤ w k := by
          have hnonpos : (∑ j : Fin r, w (evIdx j)) ≤ 0 := by
            have hfib_nn : (0 : ℤ) ≤ ∑ j : Fin r, (Nat.fib (2 * j.val + 2) : ℤ) :=
              Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
            linarith
          linarith
        exact ⟨by linarith, hwk_ge_θ⟩
      · intro heven
        let r : ℕ := k.val / 2 - 1
        have hkr : k.val = 2 * r + 2 := by omega
        let x : Fin n → Bool := fun j =>
          decide (j = k ∨ (j.val < k.val ∧ j.val % 2 = 1))
        have hxk : x k = true := by simp [x]
        have hxmax : ∀ j : Fin n, k.val < j.val → x j = false := fun j hj => by
          simp only [x, decide_eq_false_iff_not, not_or, not_and]
          exact ⟨Fin.ne_of_gt hj, fun hlt => absurd hlt (not_lt.mpr (le_of_lt hj))⟩
        have hfalse : ∑ i : Fin n, w i * boolToInt (x i) ≤ θ - 1 := by
          have hc := hcomp x
          rw [ombBool_eq_of_max x k hxk hxmax] at hc
          have hnotodd : ¬ k.val % 2 = 1 := by omega
          simp only [hnotodd, decide_false, decide_eq_false_iff_not, not_le] at hc
          omega
        let idx1 : Fin n := ⟨1, by have := k.isLt; omega⟩
        let odIdx : Fin r → Fin n := fun j => ⟨2 * j.val + 3, by have := j.isLt; have := k.isLt; omega⟩
        have hsum_eq : (∑ i : Fin n, w i * boolToInt (x i)) =
            w k + w idx1 + ∑ j : Fin r, w (odIdx j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hwk_term : w k * boolToInt (x k) = w k := by simp [hxk, boolToInt]
          rw [hwk_term]
          have h1_mem : idx1 ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_lt (by change (1 : ℕ) < k.val; omega), Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ h1_mem]
          have hx1 : x idx1 = true := decide_eq_true (Or.inr ⟨by change (1 : ℕ) < k.val; omega, rfl⟩)
          have hw1_term : w idx1 * boolToInt (x idx1) = w idx1 := by simp [hx1, boolToInt]
          rw [hw1_term, ← add_assoc]
          congr 1
          let O : Finset (Fin n) := ((Finset.univ.erase k).erase idx1).filter fun i =>
            i.val < k.val ∧ i.val % 2 = 1
          have hsub : (∑ i ∈ (Finset.univ.erase k).erase idx1, w i * boolToInt (x i)) =
              ∑ i ∈ O, w i := by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun i : Fin n => i.val < k.val ∧ i.val % 2 = 1) ((Finset.univ.erase k).erase idx1))]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hxi : x i = true := decide_eq_true (Or.inr (Finset.mem_filter.mp hi).2)
              simp [hxi, boolToInt]
            · intro i hi hnotO
              have hne1 : i ≠ idx1 := (Finset.mem_erase.mp hi).1
              have hnek : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hxi : x i = false := by
                simp only [x, decide_eq_false_iff_not, not_or]
                exact ⟨hnek, fun h => hnotO (Finset.mem_filter.mpr ⟨hi, h⟩)⟩
              simp [hxi, boolToInt]
          rw [hsub]
          refine Finset.sum_bij (fun i hi => ⟨(i.val - 3) / 2, by
              have hcond := (Finset.mem_filter.mp hi).2
              have hne1 : i ≠ idx1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
              have hival_ne1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
              omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb heq
            have hca := (Finset.mem_filter.mp ha).2
            have hcb := (Finset.mem_filter.mp hb).2
            have hnea : a.val ≠ 1 := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1 (Fin.ext h)
            have hneb : b.val ≠ 1 := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1 (Fin.ext h)
            have hv := congrArg Fin.val heq
            dsimp only at hv
            exact Fin.ext (by omega)
          · intro j _
            have hjr := j.isLt
            refine ⟨odIdx j, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_gt (by change 1 < 2 * j.val + 3; omega),
                Finset.mem_erase.mpr ⟨Fin.ne_of_lt (by change 2 * j.val + 3 < k.val; omega),
                  Finset.mem_univ _⟩⟩,
                by change 2 * j.val + 3 < k.val ∧ (2 * j.val + 3) % 2 = 1; omega⟩,
              Fin.ext (by change (2 * j.val + 3 - 3) / 2 = j.val; omega)⟩
          · intro i hi
            have hcond := (Finset.mem_filter.mp hi).2
            have hne1 : i.val ≠ 1 := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h)
            congr 1
            exact Fin.ext (by change i.val = 2 * ((i.val - 3) / 2) + 3; omega)
        have hw1 : θ ≤ w idx1 :=
          ((ih 1 (by omega) idx1 rfl (by change 1 ≤ 1; omega)).1 (by change 1 % 2 = 1; omega)).2
        have hpos_sum : (∑ j : Fin r, (Nat.fib (2 * j.val + 3) : ℤ)) ≤
            ∑ j : Fin r, w (odIdx j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hjr := j.isLt
          exact ((ih (2 * j.val + 3) (by omega) (odIdx j) rfl
            (by change 1 ≤ 2 * j.val + 3; omega)).1 (by change (2 * j.val + 3) % 2 = 1; omega)).1
        have hfib_eq : (Nat.fib k.val : ℤ) =
            1 + ∑ j : Fin r, (Nat.fib (2 * j.val + 3) : ℤ) := by
          have hnat := fib_sum_odd_indices r
          rw [← hkr, ← Fin.sum_univ_eq_sum_range (fun j => Nat.fib (2 * j + 3)) r] at hnat
          exact_mod_cast hnat.symm
        linarith
  intro k hk1
  have hs := hstrong k.val k rfl hk1
  exact ⟨fun h => (hs.1 h).1, hs.2⟩

/-- Folding any order-`≤ 1` `IntPerceptron n` (allowing negated literals and empty terms) into a
normal-form integer linear threshold gate without increasing total `ℓ₁` weight. -/
theorem intPerceptron_order1_normal_form {n : ℕ} (P : IntPerceptron n) (hord : P.OrderLe 1) :
    ∃ (w : Fin n → ℤ) (θ : ℤ),
      (∑ i : Fin n, (w i).natAbs) ≤ P.totalWeight ∧
      ∀ x : Fin n → Bool,
        decide (θ ≤ ∑ i : Fin n, w i * boolToInt (x i)) = P.eval x := by
  let termCoeff : Fin P.s → Fin n → ℤ := fun j i =>
    match P.terms j with
    | [l] => if l.var = i then (if l.pol then P.w j else -P.w j) else 0
    | _ => 0
  let termConst : Fin P.s → ℤ := fun j =>
    match P.terms j with
    | [] => P.w j
    | [l] => if l.pol then 0 else P.w j
    | _ => 0
  let w : Fin n → ℤ := fun i => ∑ j : Fin P.s, termCoeff j i
  let θ : ℤ := P.θ - ∑ j : Fin P.s, termConst j
  refine ⟨w, θ, ?_, fun x => ?_⟩
  · calc
      ∑ i : Fin n, (w i).natAbs
        ≤ ∑ i : Fin n, ∑ j : Fin P.s, (termCoeff j i).natAbs := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : |∑ j : Fin P.s, termCoeff j i| ≤ ∑ j : Fin P.s, |termCoeff j i| :=
              Finset.abs_sum_le_sum_abs _ _
            have hcast : ((∑ j : Fin P.s, (termCoeff j i).natAbs : ℕ) : ℤ) =
                ∑ j : Fin P.s, |termCoeff j i| := by
              push_cast; rfl
            have hle' : ((w i).natAbs : ℤ) ≤ ((∑ j : Fin P.s, (termCoeff j i).natAbs : ℕ) : ℤ) := by
              rw [hcast, Int.natCast_natAbs]; exact hle
            exact Int.ofNat_le.mp hle'
      _ = ∑ j : Fin P.s, ∑ i : Fin n, (termCoeff j i).natAbs := Finset.sum_comm
      _ ≤ ∑ j : Fin P.s, (P.w j).natAbs := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj := hord j
            cases ht : P.terms j with
            | nil => simp [termCoeff, ht]
            | cons l tl =>
                cases tl with
                | nil =>
                    dsimp only [termCoeff]
                    rw [ht]
                    have hite : ∀ i : Fin n,
                        (if l.var = i then if l.pol = true then P.w j else -P.w j else 0).natAbs =
                        if l.var = i then (P.w j).natAbs else 0 := fun i => by
                      split_ifs <;> simp
                    simp_rw [hite]
                    simp
                | cons _ _ =>
                    rw [ht] at hj
                    simp at hj
  · have hlin : (∑ i : Fin n, w i * boolToInt (x i)) + ∑ j : Fin P.s, termConst j = P.linForm x := by
      dsimp only [w, IntPerceptron.linForm]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hord j
      cases ht : P.terms j with
      | nil =>
          simp [termCoeff, termConst, ht, PerceptronTerm.eval, boolToInt]
      | cons l tl =>
          cases tl with
          | nil =>
              dsimp only [termCoeff, termConst]
              rw [ht]
              have hsum : (∑ i : Fin n, (if l.var = i then if l.pol then P.w j else -P.w j else 0) *
                  boolToInt (x i)) = (if l.pol then P.w j else -P.w j) * boolToInt (x l.var) := by
                have hite : ∀ i : Fin n,
                    (if l.var = i then if l.pol then P.w j else -P.w j else 0) * boolToInt (x i) =
                    if l.var = i then (if l.pol then P.w j else -P.w j) * boolToInt (x i) else 0 :=
                  fun i => by split_ifs <;> ring
                simp_rw [hite]
                simp
              rw [hsum]
              cases hpol : l.pol <;> cases hxv : x l.var <;>
                simp [PerceptronTerm.eval, PerceptronLit.eval, hpol, hxv, boolToInt]
          | cons _ _ =>
              rw [ht] at hj
              simp at hj
    dsimp only [IntPerceptron.eval, θ]
    exact Bool.eq_iff_iff.mpr (by simp; omega)

/-- **`THR_1` vs. Polynomial-Weight `MAJ` Separation for `OMB_n` (`omb_order1_weight_lb`):**
For every `n ≥ 2`, any order-`≤ 1` integer Perceptron (in particular any unweighted `MAJ` of
`s` literals, which has total weight `s`) computing `OMB_n` has total weight at least
`Nat.fib (n - 1)` (exponential in `n`). -/
theorem omb_order1_weight_lb {n : ℕ} (hn : 2 ≤ n) (P : IntPerceptron n)
    (hord : P.OrderLe 1) (hcomp : P.Computes (ombBool n)) :
    Nat.fib (n - 1) ≤ P.totalWeight := by
  obtain ⟨w, θ, hwt, hev⟩ := intPerceptron_order1_normal_form P hord
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlb := omb_linear_int_weight_lb w θ (fun x => (hev x).trans (hcomp x)) lastIdx
    (by change 1 ≤ n - 1; omega)
  have hfib : Nat.fib (n - 1) ≤ (w lastIdx).natAbs := by
    by_cases hodd : (n - 1) % 2 = 1
    · have h1 : (Nat.fib (n - 1) : ℤ) ≤ w lastIdx := hlb.1 hodd
      omega
    · have h2 : (Nat.fib (n - 1) : ℤ) ≤ -w lastIdx := hlb.2 (by change (n - 1) % 2 = 0; omega)
      omega
  have hsingle : (w lastIdx).natAbs ≤ ∑ i : Fin n, (w i).natAbs :=
    Finset.single_le_sum (f := fun i : Fin n => (w i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  exact hfib.trans (hsingle.trans hwt)

/-- Fibonacci exponential growth lower bound: `2 ^ r ≤ Nat.fib (2 * r + 1)`. -/
theorem two_pow_le_fib_odd : ∀ r : ℕ, 2 ^ r ≤ Nat.fib (2 * r + 1)
  | 0 => by simp [Nat.fib_one]
  | r + 1 => by
      have ih := two_pow_le_fib_odd r
      have hmono : Nat.fib (2 * r + 1) ≤ Nat.fib (2 * r + 2) := Nat.fib_mono (by omega)
      have hstep : Nat.fib (2 * r + 3) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := by
        rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, Nat.fib_add_two]
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega, hstep, pow_succ]
      omega

/-- **Univariate Ehlich–Zeller + Markov Step Amplification (`beigel_univariate_step_amp`):**
If a degree-`≤ d` (`d ≥ 1`) real polynomial `Q` satisfies `Q(0) = -A` (`A > 0`) and
`0 < Q(t) ≤ B` for every integer `t ∈ {1, ..., 16 d²}`, then `3 * A ≤ B`. -/
theorem beigel_univariate_step_amp {d : ℕ} (hd : 1 ≤ d) {Q : ℝ[X]} (hdeg : Q.natDegree ≤ d)
    {A B : ℝ} (hA : 0 < A) (_hB : 0 ≤ B)
    (hQ0 : Q.eval 0 = -A)
    (hQpos : ∀ t : ℕ, 1 ≤ t → t ≤ 16 * d ^ 2 → 0 < Q.eval (t : ℝ) ∧ Q.eval (t : ℝ) ≤ B) :
    3 * A ≤ B := by
  let b : ℕ := 16 * d ^ 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let N : ℝ := max A B
  have hN_int : ∀ t : ℕ, t ≤ b → |Q.eval (t : ℝ)| ≤ N := by
    intro t ht
    cases t with
    | zero =>
        simp only [Nat.cast_zero, hQ0, abs_neg, abs_of_pos hA]
        exact le_max_left A B
    | succ t' =>
        have h := hQpos (t' + 1) (by omega) ht
        rw [abs_of_pos h.1]
        exact h.2.trans (le_max_right A B)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) b) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (b : ℝ)).Nonempty := ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hcomp.exists_isMaxOn hne ((Polynomial.continuous Q).abs.continuousOn)
  let M : ℝ := |Q.eval t₀|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_bd : ∀ t ∈ Set.Icc (0 : ℝ) b, |Q.eval t| ≤ M := fun t ht => isMaxOn_iff.mp ht₀_max t ht
  have hmarkov := markov_deriv_bound_Icc_zero hdeg (by exact_mod_cast hb_pos) hM_nonneg hM_bd
  have hslope_const : 4 * (d : ℝ) ^ 2 / (b : ℝ) = 1 / 4 := by
    have hdR : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have hbR : (b : ℝ) = 16 * (d : ℝ) ^ 2 := by dsimp only [b]; push_cast; ring
    rw [hbR]
    field_simp [hdR]
    ring
  have hmvt : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) b → v ∈ Set.Icc (0 : ℝ) b → u ≤ v →
      |Q.eval v - Q.eval u| ≤ (v - u) * ((1 / 4 : ℝ) * M) := by
    intro u v hu hv huv
    by_cases heq : u = v
    · subst heq; simp
    · have hlt : u < v := lt_of_le_of_ne huv heq
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => Q.eval t)
        (fun t => (derivative Q).eval t) hlt (Polynomial.continuous Q).continuousOn
        (fun x _ => Q.hasDerivAt x)
      have hc_in : c ∈ Set.Icc (0 : ℝ) b :=
        ⟨hu.1.trans (le_of_lt hc_mem.1), (le_of_lt hc_mem.2).trans hv.2⟩
      have hsub : 0 < v - u := sub_pos.mpr hlt
      have hslope : |Q.eval v - Q.eval u| / (v - u) = |(derivative Q).eval c| := by
        rw [← abs_of_pos hsub, ← abs_div, hc_eq]
      have hmc := hmarkov c hc_in
      rw [hslope_const] at hmc
      rw [mul_comm (v - u)]
      exact (div_le_iff₀ hsub).mp (hslope ▸ hmc)
  let k₀ : ℕ := min b (Nat.floor (t₀ + 1 / 2))
  have hk₀_le : k₀ ≤ b := min_le_left _ _
  have hk₀_mem : (k₀ : ℝ) ∈ Set.Icc (0 : ℝ) b := ⟨by positivity, by exact_mod_cast hk₀_le⟩
  have hk₀_dist : |t₀ - (k₀ : ℝ)| ≤ 1 / 2 := by
    by_cases hfl : b ≤ Nat.floor (t₀ + 1 / 2)
    · have hk_eq : k₀ = b := min_eq_left hfl
      rw [hk_eq]
      have hb_le : (b : ℝ) ≤ t₀ + 1 / 2 := (Nat.le_floor_iff (by linarith [ht₀_mem.1])).mp hfl
      rw [abs_le]
      exact ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.2]⟩
    · have hfl_lt : Nat.floor (t₀ + 1 / 2) < b := Nat.lt_of_not_ge hfl
      have hk_eq : k₀ = Nat.floor (t₀ + 1 / 2) := min_eq_right (le_of_lt hfl_lt)
      rw [hk_eq]
      have hlo : (Nat.floor (t₀ + 1 / 2) : ℝ) ≤ t₀ + 1 / 2 := Nat.floor_le (by linarith [ht₀_mem.1])
      have hhi : t₀ + 1 / 2 < (Nat.floor (t₀ + 1 / 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hM_near : M ≤ N + (1 / 8 : ℝ) * M := by
    have hdiff : |Q.eval t₀ - Q.eval (k₀ : ℝ)| ≤ (1 / 8 : ℝ) * M := by
      by_cases htk : t₀ ≤ (k₀ : ℝ)
      · have h1 := hmvt ht₀_mem hk₀_mem htk
        rw [abs_sub_comm] at h1
        have hdist : (k₀ : ℝ) - t₀ ≤ 1 / 2 := by rw [abs_le] at hk₀_dist; linarith
        have h2 : ((k₀ : ℝ) - t₀) * ((1 / 4 : ℝ) * M) ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * M) :=
          mul_le_mul_of_nonneg_right hdist (by positivity)
        linarith
      · have hkt : (k₀ : ℝ) ≤ t₀ := le_of_not_ge htk
        have h1 := hmvt hk₀_mem ht₀_mem hkt
        have hdist : t₀ - (k₀ : ℝ) ≤ 1 / 2 := by rw [abs_le] at hk₀_dist; linarith
        have h2 : (t₀ - (k₀ : ℝ)) * ((1 / 4 : ℝ) * M) ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * M) :=
          mul_le_mul_of_nonneg_right hdist (by positivity)
        linarith
    have htri : M ≤ |Q.eval (k₀ : ℝ)| + |Q.eval t₀ - Q.eval (k₀ : ℝ)| := by
      have hadd : Q.eval (k₀ : ℝ) + (Q.eval t₀ - Q.eval (k₀ : ℝ)) = Q.eval t₀ := by ring
      calc
        M = |Q.eval (k₀ : ℝ) + (Q.eval t₀ - Q.eval (k₀ : ℝ))| := by dsimp only [M]; rw [hadd]
        _ ≤ |Q.eval (k₀ : ℝ)| + |Q.eval t₀ - Q.eval (k₀ : ℝ)| := abs_add_le _ _
    linarith [hN_int k₀ hk₀_le]
  have h01 : A < (1 / 4 : ℝ) * M := by
    have h1 : 0 < Q.eval 1 := by simpa using (hQpos 1 (by omega) (by omega)).1
    have hgap : A < |Q.eval 1 - Q.eval 0| := by
      have hdiff : Q.eval 1 - Q.eval 0 > A := by linarith [hQ0, h1]
      exact lt_of_lt_of_le hdiff (le_abs_self _)
    have hmvt01 := hmvt (u := (0 : ℝ)) (v := (1 : ℝ)) ⟨le_rfl, by positivity⟩
      ⟨by norm_num, by exact_mod_cast hb_pos⟩ (by norm_num)
    norm_num at hmvt01
    linarith
  have hAN : 7 * A < 2 * N := by linarith
  by_cases hBA : B ≤ A
  · have hN_eq : N = A := max_eq_left hBA
    rw [hN_eq] at hAN
    linarith
  · have hN_eq : N = B := max_eq_right (le_of_not_ge hBA)
    rw [hN_eq] at hAN
    linarith

/-- Substituting fixed Boolean values `z` outside an injective block embedding `idx : Fin b ↪ Fin n`
preserves membership in `polySubmodule`. -/
theorem patch_block_mem_polySubmodule {n b d : ℕ} (z : Fin n → Bool) (idx : Fin b ↪ Fin n)
    {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) :
    (fun y : Fin b → Bool =>
      p (fun i => if h : ∃ j : Fin b, idx j = i then y (Classical.choose h) else z i)) ∈
      polySubmodule b d := by
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  let patch : (Fin b → Bool) → Fin n → Bool := fun y i =>
    if h : ∃ j : Fin b, idx j = i then y (Classical.choose h) else z i
  have hfn : (fun y : Fin b → Bool => p (patch y)) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
        c T • fun y => mlMonomial T (patch y) := by
    funext y
    rw [hc (patch y)]
    simp
  rw [hfn]
  refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
  have hTd : T.card ≤ d := (Finset.mem_filter.mp hT).2
  let preT : Finset (Fin b) := Finset.univ.filter fun j => idx j ∈ T
  by_cases hfix : ∀ i ∈ T, (¬ ∃ j : Fin b, idx j = i) → z i = true
  · have hmono : (fun y : Fin b → Bool => mlMonomial T (patch y)) = mlMonomial preT := by
      funext y
      dsimp only [mlMonomial]
      have hiff : (∀ i ∈ T, patch y i = true) ↔ (∀ j ∈ preT, y j = true) := by
        constructor
        · intro h j hj
          have hij : idx j ∈ T := (Finset.mem_filter.mp hj).2
          have hpj := h (idx j) hij
          dsimp only [patch] at hpj
          have hex : ∃ j' : Fin b, idx j' = idx j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte] at hpj
          have hch : Classical.choose hex = j := idx.injective (Classical.choose_spec hex)
          rwa [hch] at hpj
        · intro h i hi
          dsimp only [patch]
          by_cases hex : ∃ j : Fin b, idx j = i
          · simp only [hex, ↓reduceDIte]
            have hj : Classical.choose hex ∈ preT :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hex).symm ▸ hi⟩
            exact h _ hj
          · simp only [hex, ↓reduceDIte]
            exact hfix i hi hex
      by_cases h : ∀ j ∈ preT, y j = true
      · have h1 := hiff.mpr h
        rw [ite_eq_left_iff.mpr (fun hna => absurd h1 hna),
          ite_eq_left_iff.mpr (fun hna => absurd h hna)]
      · have h' : ¬ ∀ i ∈ T, patch y i = true := fun h1 => h (hiff.mp h1)
        rw [ite_eq_right_iff.mpr (fun ha => absurd ha h'),
          ite_eq_right_iff.mpr (fun ha => absurd ha h)]
    rw [hmono]
    have hcard : preT.card ≤ T.card := by
      have hsub : preT.map idx ⊆ T := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
      rw [← Finset.card_map idx]
      exact Finset.card_le_card hsub
    exact mlMonomial_mem_polySubmodule (hcard.trans hTd)
  · push Not at hfix
    obtain ⟨i₀, hi₀T, hno, hz0⟩ := hfix
    have hno' : ¬ ∃ j : Fin b, idx j = i₀ := not_exists.mpr hno
    have hzero : (fun y : Fin b → Bool => mlMonomial T (patch y)) = fun _ => 0 := by
      funext y
      dsimp only [mlMonomial]
      have hnot : ¬ ∀ i ∈ T, patch y i = true := by
        intro hall
        have hp0 := hall i₀ hi₀T
        dsimp only [patch] at hp0
        simp only [hno', ↓reduceDIte] at hp0
        exact hz0 hp0
      simp only [hnot, ↓reduceIte]
    rw [hzero]
    exact Submodule.zero_mem _

/-- Single block-amplification step on `b = 16 * d ^ 2` variables: if `q ∈ polySubmodule b d`
satisfies `q(0) = -A` (`A > 0`) and `1 ≤ q(y)` on every nonzero `y : Fin b → Bool`, then there
exists a nonzero `y*` with `3 * A ≤ q(y*)`. -/
private theorem beigel_block_amp_step {d : ℕ} (hd : 1 ≤ d) {q : (Fin (16 * d ^ 2) → Bool) → ℝ}
    (hq : q ∈ polySubmodule (16 * d ^ 2) d) {A : ℝ} (hA : 0 < A)
    (hq0 : q (fun _ => false) = -A)
    (hqpos : ∀ y : Fin (16 * d ^ 2) → Bool, 1 ≤ hammingWeight y → 1 ≤ q y) :
    ∃ y_star : Fin (16 * d ^ 2) → Bool, 1 ≤ hammingWeight y_star ∧ 3 * A ≤ q y_star := by
  let b : ℕ := 16 * d ^ 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let Ypos : Finset (Fin b → Bool) := Finset.univ.filter fun y => 1 ≤ hammingWeight y
  have hYne : Ypos.Nonempty := by
    refine ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [hammingWeight]
    have hcard : (Finset.univ.filter fun _ : Fin b => (true : Bool) = true).card = b := by simp
    rw [hcard]; exact Nat.succ_le_of_lt hb_pos
  have himg_ne : (Ypos.image q).Nonempty := Finset.image_nonempty.mpr hYne
  let B : ℝ := (Ypos.image q).max' himg_ne
  obtain ⟨y_star, hy_star_mem, hy_star_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (Ypos.image q) himg_ne)
  have hB_pos : 0 ≤ B := by
    have hy1 := hqpos y_star (Finset.mem_filter.mp hy_star_mem).2
    linarith [hy_star_eq]
  obtain ⟨Q, hQdeg, hQavg⟩ := single_symmetrize_exists hq
  have hQ0 : Q.eval 0 = -A := by
    have h0 := hQavg 0 (Nat.zero_le b)
    have hfilt : (Finset.univ.filter fun y : Fin b → Bool => hammingWeight y = 0) =
        {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        funext j
        by_contra hne
        have hjT : j ∈ Finset.univ.filter fun i : Fin b => y i = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hv : y j <;> simp_all⟩
        have hpos_card : 0 < hammingWeight y := Finset.card_pos.mpr ⟨j, hjT⟩
        omega
      · rintro rfl
        dsimp only [hammingWeight]; simp
    rw [hfilt, Finset.sum_singleton] at h0
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero] at h0
    exact h0.trans hq0
  have hQpos : ∀ t : ℕ, 1 ≤ t → t ≤ b → 0 < Q.eval (t : ℝ) ∧ Q.eval (t : ℝ) ≤ B := by
    intro t ht1 htb
    have havg := hQavg t htb
    let Ft := Finset.univ.filter fun y : Fin b → Bool => hammingWeight y = t
    have hch_pos : (0 : ℝ) < (Nat.choose b t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htb)
    have hFt_card : Ft.card = Nat.choose b t := by
      let e : (Fin b → Bool) ≃ Finset (Fin b) :=
        { toFun := fun y => Finset.univ.filter fun j => y j = true
          invFun := fun S j => decide (j ∈ S)
          left_inv := fun y => funext fun j => by cases hv : y j <;> simp [hv]
          right_inv := fun S => by ext j; simp }
      have hbij : Ft.card = (Finset.powersetCard t (Finset.univ : Finset (Fin b))).card := by
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
        · intro a _ b _ h; exact e.injective h
        · intro S hS
          refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
          have : (Finset.univ.filter fun j : Fin b => e.symm S j = true) = S := by
            ext j; simp [e]
          dsimp only [hammingWeight]; rw [this]
          exact (Finset.mem_powersetCard.mp hS).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hFt_ne : Ft.Nonempty := Finset.card_pos.mp (hFt_card.symm ▸ Nat.choose_pos htb)
    have hlo : ∀ y ∈ Ft, 1 ≤ q y := fun y hy => by
      have hwt : 1 ≤ hammingWeight y := by rw [(Finset.mem_filter.mp hy).2]; exact ht1
      exact hqpos y hwt
    have hhi : ∀ y ∈ Ft, q y ≤ B := fun y hy => by
      have hyY : y ∈ Ypos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [(Finset.mem_filter.mp hy).2]; exact ht1⟩
      exact Finset.le_max' (Ypos.image q) _ (Finset.mem_image_of_mem q hyY)
    constructor
    · have hsum_pos : 0 < ∑ y ∈ Ft, q y :=
        Finset.sum_pos (fun y hy => lt_of_lt_of_le zero_lt_one (hlo y hy)) hFt_ne
      rw [← havg] at hsum_pos
      exact pos_of_mul_pos_right hsum_pos (le_of_lt hch_pos)
    · have hsum_le : (∑ y ∈ Ft, q y) ≤ (Nat.choose b t : ℝ) * B := by
        calc
          (∑ y ∈ Ft, q y) ≤ ∑ _y ∈ Ft, B := Finset.sum_le_sum hhi
          _ = (Ft.card : ℝ) * B := by simp
          _ = (Nat.choose b t : ℝ) * B := by rw [hFt_card]
      rw [← havg] at hsum_le
      exact le_of_mul_le_mul_left hsum_le hch_pos
  have hamp := beigel_univariate_step_amp hd hQdeg hA hB_pos hQ0 hQpos
  exact ⟨y_star, (Finset.mem_filter.mp hy_star_mem).2, hy_star_eq.symm ▸ hamp⟩

/-- **Beigel's Degree-`d` Weight Lower Bound for `OMB_n` (`beigel_omb_weight_degree_lb`):**
For every `n ≥ 1`, `d ≥ 1`, and degree-`≤ d` polynomial `p ∈ polySubmodule n d` separating
`ombBool n` with unit margin (`p x ≥ 1` on `true`, `p x ≤ -1` on `false`) and pointwise bound
`|p x| ≤ W`, we have `(3 : ℝ) ^ (n / (32 * d ^ 2)) ≤ W`. -/
theorem beigel_omb_weight_degree_lb {n d : ℕ} (hd : 1 ≤ d) {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ polySubmodule n d) {W : ℝ}
    (hsep : ∀ x : Fin n → Bool,
      (ombBool n x = true → 1 ≤ p x) ∧ (ombBool n x = false → p x ≤ -1) ∧ |p x| ≤ W) :
    (3 : ℝ) ^ (n / (32 * d ^ 2)) ≤ W := by
  let b : ℕ := 16 * d ^ 2
  let r : ℕ := n / (2 * b)
  have hr_eq : r = n / (32 * d ^ 2) := by dsimp only [r, b]; congr 1; ring
  have h2rb : 2 * r * b ≤ n := by
    dsimp only [r]
    calc
      2 * (n / (2 * b)) * b = (2 * b) * (n / (2 * b)) := by ring
      _ ≤ n := Nat.mul_div_le n (2 * b)
  have hind : ∀ k : ℕ, k ≤ r →
      ∃ z : Fin n → Bool,
        (∀ i : Fin n, 2 * k * b ≤ i.val → z i = false) ∧
        ombBool n z = decide (k % 2 = 1) ∧
        (if k % 2 = 1 then (3 : ℝ) ^ k ≤ p z else (3 : ℝ) ^ k ≤ -p z) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨fun _ => false, fun _ _ => rfl, by simp [ombBool_all_false], ?_⟩
        simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, pow_zero]
        have h0 := (hsep (fun _ => false)).2.1 (ombBool_all_false n)
        linarith
    | succ k ih =>
        intro hk1
        obtain ⟨z, hz_supp, _, hz_mag⟩ := ih (Nat.le_of_succ_le hk1)
        have h2kb : 2 * (k + 1) * b ≤ n :=
          le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hk1)) h2rb
        let par : ℕ := (k + 1) % 2
        have hpar_le : par ≤ 1 := by dsimp only [par]; omega
        let idx : Fin b ↪ Fin n :=
          ⟨fun j => ⟨2 * k * b + 2 * j.val + par, by
            have hj := j.isLt
            have heq : 2 * k * b + 2 * b = 2 * (k + 1) * b := by ring
            omega⟩,
           fun a c hac => Fin.ext (by
            have hv := congrArg Fin.val hac; dsimp only at hv; omega)⟩
        have hidx_val : ∀ j : Fin b, (idx j).val = 2 * k * b + 2 * j.val + par := fun _ => rfl
        let patch : (Fin b → Bool) → Fin n → Bool := fun y i =>
          if h : ∃ j : Fin b, idx j = i then y (Classical.choose h) else z i
        have hpatch_zero : patch (fun _ => false) = z := by
          funext i
          dsimp only [patch]
          split_ifs with h
          · obtain ⟨j, rfl⟩ := h
            exact (hz_supp (idx j) (by rw [hidx_val]; omega)).symm
          · rfl
        have hpatch_supp : ∀ y : Fin b → Bool, ∀ i : Fin n,
            2 * (k + 1) * b ≤ i.val → patch y i = false := by
          intro y i hi
          dsimp only [patch]
          have hno : ¬ ∃ j : Fin b, idx j = i := by
            rintro ⟨j, rfl⟩
            have hj := j.isLt
            have hv := hidx_val j
            have heq : 2 * k * b + 2 * b = 2 * (k + 1) * b := by ring
            omega
          simp only [hno, ↓reduceDIte]
          have h2le : 2 * k * b ≤ 2 * (k + 1) * b :=
            Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (Nat.le_succ k))
          exact hz_supp i (le_trans h2le hi)
        have hpatch_omb : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y →
            ombBool n (patch y) = decide (par = 1) := by
          intro y hy
          have hne : (Finset.univ.filter fun j : Fin b => y j = true).Nonempty :=
            Finset.card_pos.mp hy
          let jmax : Fin b := (Finset.univ.filter fun j : Fin b => y j = true).max' hne
          have hjmax_true : y jmax = true :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          have hpat_j : patch y (idx jmax) = true := by
            dsimp only [patch]
            have hex : ∃ j : Fin b, idx j = idx jmax := ⟨jmax, rfl⟩
            simp only [hex, ↓reduceDIte]
            rw [idx.injective (Classical.choose_spec hex)]
            exact hjmax_true
          have hpat_max : ∀ i : Fin n, (idx jmax).val < i.val → patch y i = false := by
            intro i hi
            dsimp only [patch]
            split_ifs with hex
            · set j' : Fin b := Classical.choose hex
              have hj'_eq : idx j' = i := Classical.choose_spec hex
              have hjgt : jmax.val < j'.val := by
                rw [← hj'_eq, hidx_val, hidx_val] at hi; omega
              by_contra hnt
              have hyj' : y j' = true := by cases hv : y j' <;> simp_all
              have hj'T : j' ∈ Finset.univ.filter fun j : Fin b => y j = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj'⟩
              have hle : j' ≤ jmax := Finset.le_max' _ j' hj'T
              exact absurd hjgt (not_lt.mpr hle)
            · exact hz_supp i (by have := hidx_val jmax; omega)
          rw [ombBool_eq_of_max (patch y) (idx jmax) hpat_j hpat_max, hidx_val]
          have hmod : (2 * k * b + 2 * jmax.val + par) % 2 = par := by
            rw [Nat.mul_assoc 2 k b]; omega
          rw [hmod]
        by_cases hk_odd : k % 2 = 1
        · have hpar0 : par = 0 := by dsimp only [par]; omega
          have hk1_even : ¬ (k + 1) % 2 = 1 := by omega
          have hpz_ge : (3 : ℝ) ^ k ≤ p z := by simpa [hk_odd] using hz_mag
          have hpz_pos : 0 < p z := lt_of_lt_of_le (by positivity) hpz_ge
          let q : (Fin b → Bool) → ℝ := fun y => -p (patch y)
          have hq_mem : q ∈ polySubmodule b d :=
            Submodule.neg_mem _ (patch_block_mem_polySubmodule z idx hp)
          have hq0 : q (fun _ => false) = -p z := by simp [q, hpatch_zero]
          have hqpos : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y → 1 ≤ q y := fun y hy => by
            have hf : ombBool n (patch y) = false := by
              rw [hpatch_omb y hy, hpar0]; decide
            have := (hsep (patch y)).2.1 hf
            dsimp only [q]; linarith
          obtain ⟨y_star, hy_wt, hy_amp⟩ := beigel_block_amp_step hd hq_mem hpz_pos hq0 hqpos
          refine ⟨patch y_star, hpatch_supp y_star, ?_, ?_⟩
          · rw [hpatch_omb y_star hy_wt, hpar0]; simp [hk1_even]
          · simp only [hk1_even, ↓reduceIte]
            dsimp only [q] at hy_amp
            rw [pow_succ']
            linarith
        · have hpar1 : par = 1 := by dsimp only [par]; omega
          have hk1_odd : (k + 1) % 2 = 1 := by omega
          have hpz_ge : (3 : ℝ) ^ k ≤ -p z := by simpa [hk_odd] using hz_mag
          have hpz_pos : 0 < -p z := lt_of_lt_of_le (by positivity) hpz_ge
          let q : (Fin b → Bool) → ℝ := fun y => p (patch y)
          have hq_mem : q ∈ polySubmodule b d := patch_block_mem_polySubmodule z idx hp
          have hq0 : q (fun _ => false) = -(-p z) := by simp [q, hpatch_zero]
          have hqpos : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y → 1 ≤ q y := fun y hy => by
            have ht : ombBool n (patch y) = true := by
              rw [hpatch_omb y hy, hpar1]; decide
            exact (hsep (patch y)).1 ht
          obtain ⟨y_star, hy_wt, hy_amp⟩ := beigel_block_amp_step hd hq_mem hpz_pos hq0 hqpos
          refine ⟨patch y_star, hpatch_supp y_star, ?_, ?_⟩
          · rw [hpatch_omb y_star hy_wt, hpar1]; simp [hk1_odd]
          · simp only [hk1_odd, ↓reduceIte]
            dsimp only [q] at hy_amp
            rw [pow_succ']
            linarith
  obtain ⟨z, _, _, hz_mag⟩ := hind r le_rfl
  rw [← hr_eq]
  have hzW := (hsep z).2.2
  split_ifs at hz_mag with hr_odd
  · exact hz_mag.trans ((le_abs_self (p z)).trans hzW)
  · exact hz_mag.trans ((neg_le_abs (p z)).trans hzW)

/-- **Beigel's Integer-Perceptron Weight-Order Lower Bound for `OMB_n`
(`beigel_omb_intPerceptron_weight_lb`):**
For every `n ≥ 2` and `d ≥ 1`, any order-`≤ d` integer Perceptron computing `ombBool n` satisfies
`3 ^ (n / (32 * d ^ 2)) ≤ 4 * P.totalWeight + 3`. -/
theorem beigel_omb_intPerceptron_weight_lb {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (P : IntPerceptron n) (hord : P.OrderLe d) (hcomp : P.Computes (ombBool n)) :
    3 ^ (n / (32 * d ^ 2)) ≤ 4 * P.totalWeight + 3 := by
  have hlin_bd : ∀ x : Fin n → Bool, |P.linForm x| ≤ (P.totalWeight : ℤ) := fun x => by
    dsimp only [IntPerceptron.linForm, IntPerceptron.totalWeight]
    calc
      |∑ j : Fin P.s, P.w j * boolToInt ((P.terms j).eval x)|
        ≤ ∑ j : Fin P.s, |P.w j * boolToInt ((P.terms j).eval x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin P.s, ((P.w j).natAbs : ℤ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            cases (P.terms j).eval x <;> simp [boolToInt, Int.natCast_natAbs]
      _ = ((∑ j : Fin P.s, (P.w j).natAbs : ℕ) : ℤ) := by push_cast; rfl
  have hθ_lo : -((P.totalWeight : ℤ)) ≤ P.θ := by
    have h0 : P.eval (fun _ => false) = false := (hcomp _).trans (ombBool_all_false n)
    have hlt : P.linForm (fun _ => false) < P.θ := by simpa [IntPerceptron.eval] using h0
    have hbd := (abs_le.mp (hlin_bd (fun _ => false))).1
    omega
  have hθ_hi : P.θ ≤ (P.totalWeight : ℤ) := by
    let e1 : Fin n → Bool := fun i => decide (i.val = 1)
    let idx1 : Fin n := ⟨1, by omega⟩
    have he1_true : ombBool n e1 = true := by
      rw [ombBool_eq_of_max e1 idx1 (by simp [e1, idx1])
        (fun j hj => by change 1 < j.val at hj; simp [e1]; omega)]
      rfl
    have h1 : P.eval e1 = true := (hcomp e1).trans he1_true
    have hge : P.θ ≤ P.linForm e1 := by simpa [IntPerceptron.eval] using h1
    have hbd := (abs_le.mp (hlin_bd e1)).2
    omega
  let p : (Fin n → Bool) → ℝ := fun x => 2 * (P.toReal.linForm x - (P.θ : ℝ)) + 1
  have hp_mem : p ∈ polySubmodule n d := by
    have h1 : P.toReal.linForm ∈ polySubmodule n d := P.toReal.linForm_mem_polySubmodule hord
    have h2 : (fun x : Fin n → Bool => P.toReal.linForm x - (P.θ : ℝ)) ∈ polySubmodule n d :=
      Submodule.sub_mem _ h1 (const_mem_polySubmodule (P.θ : ℝ))
    have h3 : (fun x : Fin n → Bool => 2 * (P.toReal.linForm x - (P.θ : ℝ))) ∈ polySubmodule n d :=
      Submodule.smul_mem _ (2 : ℝ) h2
    exact Submodule.add_mem _ h3 (const_mem_polySubmodule (1 : ℝ))
  have hlin_eq : ∀ x : Fin n → Bool, P.toReal.linForm x = (P.linForm x : ℝ) := fun x => by
    dsimp only [IntPerceptron.toReal, RatPerceptron.toReal, IntPerceptron.toRat,
      Perceptron.linForm, IntPerceptron.linForm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => by simp
  have hsep : ∀ x : Fin n → Bool,
      (ombBool n x = true → 1 ≤ p x) ∧ (ombBool n x = false → p x ≤ -1) ∧
        |p x| ≤ (4 * P.totalWeight + 3 : ℕ) := by
    intro x
    have hpx : p x = ((2 * (P.linForm x - P.θ) + 1 : ℤ) : ℝ) := by
      dsimp only [p]; rw [hlin_eq x]; push_cast; ring
    refine ⟨fun ht => ?_, fun hf => ?_, ?_⟩
    · have hge : P.θ ≤ P.linForm x := by
        have := (hcomp x).trans ht
        simpa [IntPerceptron.eval] using this
      rw [hpx]
      exact_mod_cast (show (1 : ℤ) ≤ 2 * (P.linForm x - P.θ) + 1 by omega)
    · have hlt : P.linForm x < P.θ := by
        have := (hcomp x).trans hf
        simpa [IntPerceptron.eval] using this
      rw [hpx]
      exact_mod_cast (show 2 * (P.linForm x - P.θ) + 1 ≤ -1 by omega)
    · have hbd := abs_le.mp (hlin_bd x)
      rw [hpx]
      have hz : |2 * (P.linForm x - P.θ) + 1| ≤ ((4 * P.totalWeight + 3 : ℕ) : ℤ) := by
        rw [abs_le]
        omega
      exact_mod_cast hz
  have hreal := beigel_omb_weight_degree_lb hd hp_mem hsep
  exact_mod_cast hreal

end PNP.BeigelPerceptronOrderDegreeCore
