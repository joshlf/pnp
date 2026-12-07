/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Embedded rectangles in branching programs (Beame–Saks–Sun–Vee 2003)

This module contains the combinatorial half of the time-space lower bound of Paul Beame,
Michael Saks, Xiaodong Sun and Erik Vee, *Time-space trade-off lower bounds for randomized
computation of decision problems*, J. ACM 50(2), 2003 (preliminary version FOCS 2000), in the
form developed by Ajtai (1999) and Beame–Saks–Sun–Vee.

## Model

* `QBP n D St` is a leveled `D`-ary branching program on `n` input variables: at time `t` in
  state `s` it queries the variable `query t s` and moves to `next t s (x i)`. A program has
  length `T` when it is run for `T` steps and space `S` when `Fintype.card St ≤ 2 ^ S`
  (`QBP.HasSpace`). Every program of length `T` and width `W` in the usual sense is of this form.
* `RandQBP` is a randomized branching program: a finite probability distribution over
  deterministic programs with a common state set. `RandQBP.exists_det_err_le` is the easy
  direction of Yao's principle: a randomized program with error at most `ε` on every input
  contains a deterministic program with error at most `ε` under the uniform distribution.

## Embedded rectangles

`IsEmbeddedRect U V z R` says that `R` is an embedded rectangle with sides `U`, `V` and
background `z`: the sides are disjoint, every element of `R` agrees with `z` off `U ∪ V`, and `R`
is closed under exchanging the `V`-coordinates (`mixOn`). Such a set is `A × {z} × C` with
`A ⊆ D^U` and `C ⊆ D^V`. `IsMPEmbeddedRect m δ` adds `|U|, |V| ≥ m` and density at least `δ`
inside the slice `D^(U ∪ V)`.

## The decomposition

Fix a block length `ℓ` and a number of blocks `r`, so the program runs for `T = r * ℓ` steps.
For a set `A` of "colours" (`A ⊆ Fin r ⊕ Fin n`: a set of time blocks together with a set of
variables), every input `x` determines

* its trace (the states at the `r + 1` block boundaries, `QBP.trace`),
* the variables read inside the blocks in `A` (`QBP.readsIn`) and outside them (`QBP.readsOut`),
* the two sides `sideU` (variables never read outside `A`, coloured by `A`) and `sideV`
  (variables never read inside `A`, not coloured by `A`), and the background values.

Inputs with the same data form a class `QBP.cls`. The **rectangle property**
(`QBP.cls_isEmbeddedRect`) says that every class is an embedded rectangle on which the program's
output is constant (`QBP.eval_eq_of_mem_cls`). This is the cut-and-paste argument: mixing two
inputs of one class gives an input whose computation agrees with the first input on the blocks
in `A` and with the second one on the other blocks.

The **coverage lemma** (`QBP.exists_good_colouring`) says that when `2 r ℓ ≤ (d + 1) n` and
`m 2^(d+3) ≤ n`, some colouring `A` makes both sides of size at least `m` for all but a
`4^(d+3) (d ℓ + 1) / n` fraction of the inputs. The proof is a second-moment (Chebyshev)
computation (`card_bad_mul_le`): a variable read at most `d` times is assigned to the side
`sideU` with probability at least `2^-(d+1)`, and two variables that are never read in a common
block are assigned independently. The number of class labels is bounded in
`QBP.card_small_classes_le`, which shows that classes of density below `τ` inside their slice
cover at most `|St|^(r+1) 4^n τ |D|^n` inputs.

`bssv03_bp_embedded_rect_decomp` packages these statements.
-/

namespace PNP.BSSV03

open Finset

section Model

/-- A leveled `D`-ary branching program on `n` input variables with state set `St`: at time `t`
in state `s` the program queries variable `query t s` and moves to `next t s a`, where `a` is the
value of that variable. -/
structure QBP (n : ℕ) (D : Type*) (St : Type*) where
  -- The start state.
  start : St
  -- The variable queried at time `t` in state `s`.
  query : ℕ → St → Fin n
  -- The transition taken at time `t` from state `s` on the value read.
  next : ℕ → St → D → St
  -- The output attached to each state.
  accept : St → Bool

variable {n : ℕ} {D : Type*} {St : Type*}

namespace QBP

/-- The state of `P` after `t` steps on input `x`. -/
def run (P : QBP n D St) (x : Fin n → D) : ℕ → St
  | 0 => P.start
  | t + 1 => P.next t (run P x t) (x (P.query t (run P x t)))

variable (P : QBP n D St)

/-- The run starts in the start state. -/
@[simp] theorem run_zero (x : Fin n → D) : P.run x 0 = P.start := rfl

/-- One step of the run: read the queried variable and follow the transition. -/
theorem run_succ (x : Fin n → D) (t : ℕ) :
    P.run x (t + 1) = P.next t (P.run x t) (x (P.query t (P.run x t))) := rfl

/-- The variable read by `P` at time `t` on input `x`. -/
def readVar (x : Fin n → D) (t : ℕ) : Fin n := P.query t (P.run x t)

/-- The output of `P` on `x` when it is run for `T` steps. -/
def eval (T : ℕ) (x : Fin n → D) : Bool := P.accept (P.run x T)

/-- `P` uses space `S`: it has at most `2 ^ S` states. -/
def HasSpace [Fintype St] (S : ℕ) : Prop := Fintype.card St ≤ 2 ^ S

/-- The program that behaves like `P` for `T` steps and then stays in its state. -/
def pad (T : ℕ) : QBP n D St where
  start := P.start
  query := P.query
  next t s a := if t < T then P.next t s a else s
  accept := P.accept

/-- Up to time `T` the padded program runs exactly like the original one. -/
theorem run_pad_of_le (T : ℕ) (x : Fin n → D) : ∀ t, t ≤ T → (P.pad T).run x t = P.run x t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := run_pad_of_le T x t (by omega)
    rw [run_succ, run_succ, ih]
    simp [pad, show t < T by omega]

/-- After time `T` the padded program stays in the state reached at time `T`. -/
theorem run_pad_of_ge (T : ℕ) (x : Fin n → D) (t : ℕ) (h : T ≤ t) :
    (P.pad T).run x t = P.run x T := by
  induction t, h using Nat.le_induction with
  | base => exact P.run_pad_of_le T x T le_rfl
  | succ t ht ih =>
    rw [run_succ, ih]
    simp [pad, show ¬ t < T by omega]

/-- Padding does not change the output. -/
theorem eval_pad (T T' : ℕ) (h : T ≤ T') (x : Fin n → D) : (P.pad T).eval T' x = P.eval T x := by
  simp only [eval, P.run_pad_of_ge T x T' h]
  rfl

end QBP

/-- A randomized branching program: a finite probability distribution `weight` on an index type
`Ω` together with a deterministic program `prog ω` for each index. -/
structure RandQBP (n : ℕ) (D : Type*) (St : Type*) (Ω : Type*) [Fintype Ω] where
  -- The probability of each index.
  weight : Ω → ℝ
  -- Probabilities are nonnegative.
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  -- Probabilities sum to one.
  weight_sum : ∑ ω, weight ω = 1
  -- The deterministic program used for each index.
  prog : Ω → QBP n D St

namespace RandQBP

variable {Ω : Type*} [Fintype Ω] (R : RandQBP n D St Ω)

/-- The probability that `R`, run for `T` steps, gives an answer different from `f x`. -/
def errProb (T : ℕ) (f : (Fin n → D) → Bool) (x : Fin n → D) : ℝ :=
  ∑ ω, R.weight ω * (if (R.prog ω).eval T x = f x then 0 else 1)

/-- **Yao's principle (easy direction).** If a randomized program errs with probability at most
`ε` on every input, then one of its deterministic programs errs on at most an `ε` fraction of all
inputs. -/
theorem exists_det_err_le [Fintype D] [DecidableEq D] (T : ℕ) (f : (Fin n → D) → Bool) (ε : ℝ)
    (h : ∀ x, R.errProb T f x ≤ ε) :
    ∃ ω, ((univ.filter (fun x => (R.prog ω).eval T x ≠ f x)).card : ℝ) ≤
      ε * (Fintype.card D : ℝ) ^ n := by
  classical
  set cnt : Ω → ℝ := fun ω => ((univ.filter (fun x => (R.prog ω).eval T x ≠ f x)).card : ℝ)
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have := R.weight_sum
    rw [hc, sum_empty] at this
    norm_num at this
  obtain ⟨ω0, -, hmin⟩ := exists_min_image univ cnt hne
  have key : ∑ x, R.errProb T f x = ∑ ω, R.weight ω * cnt ω := by
    unfold errProb
    rw [sum_comm]
    refine sum_congr rfl (fun ω _ => ?_)
    rw [← mul_sum]
    congr 1
    simp only [cnt, card_filter]
    push_cast
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hx : (R.prog ω).eval T x = f x <;> simp [hx]
  have hlow : cnt ω0 ≤ ∑ ω, R.weight ω * cnt ω := by
    calc cnt ω0 = ∑ ω, R.weight ω * cnt ω0 := by rw [← sum_mul, R.weight_sum, one_mul]
      _ ≤ ∑ ω, R.weight ω * cnt ω :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hmin ω (mem_univ _)) (R.weight_nonneg ω))
  have hup : ∑ x, R.errProb T f x ≤ ε * (Fintype.card D : ℝ) ^ n := by
    calc ∑ x, R.errProb T f x ≤ ∑ _x : Fin n → D, ε := sum_le_sum (fun x _ => h x)
      _ = ε * (Fintype.card D : ℝ) ^ n := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring
  exact ⟨ω0, by linarith⟩

end RandQBP

end Model

section Rectangles

variable {n : ℕ} {D : Type*}

/-- The input that agrees with `y` on `V` and with `x` elsewhere. -/
def mixOn (V : Finset (Fin n)) (x y : Fin n → D) : Fin n → D := fun i => if i ∈ V then y i else x i

/-- `R` is an embedded rectangle with sides `U`, `V` and background `z`: the sides are disjoint,
all elements of `R` agree with `z` off `U ∪ V`, and `R` is closed under exchanging the values on
`V`. Equivalently `R = A × {z} × C` for some `A ⊆ D^U` and `C ⊆ D^V`. -/
structure IsEmbeddedRect (U V : Finset (Fin n)) (z : Fin n → D) (R : Finset (Fin n → D)) : Prop where
  -- The two sides are disjoint.
  disjoint : Disjoint U V
  -- Off the two sides every element agrees with the background.
  background : ∀ x ∈ R, ∀ i, i ∉ U → i ∉ V → x i = z i
  -- Exchanging the `V`-coordinates of two elements stays inside `R`.
  mix_mem : ∀ x ∈ R, ∀ y ∈ R, mixOn V x y ∈ R

/-- An `(m, δ)`-embedded rectangle: an embedded rectangle whose sides have at least `m` elements
each and whose density inside the slice `D^(U ∪ V)` (with the background fixed) is at least
`δ`. -/
def IsMPEmbeddedRect [Fintype D] (m : ℕ) (δ : ℝ) (U V : Finset (Fin n)) (z : Fin n → D)
    (R : Finset (Fin n → D)) : Prop :=
  IsEmbeddedRect U V z R ∧ m ≤ U.card ∧ m ≤ V.card ∧
    δ * (Fintype.card D : ℝ) ^ (U.card + V.card) ≤ R.card

/-- The roles of the two sides of an embedded rectangle can be exchanged. -/
theorem IsEmbeddedRect.symm {U V : Finset (Fin n)} {z : Fin n → D} {R : Finset (Fin n → D)}
    (h : IsEmbeddedRect U V z R) : IsEmbeddedRect V U z R := by
  refine ⟨h.disjoint.symm, fun x hx i hV hU => h.background x hx i hU hV, fun x hx y hy => ?_⟩
  have hm := h.mix_mem y hy x hx
  convert hm using 1
  funext i
  simp only [mixOn]
  by_cases hiU : i ∈ U
  · have hiV : i ∉ V := Finset.disjoint_left.mp h.disjoint hiU
    simp [hiU, hiV]
  · by_cases hiV : i ∈ V
    · simp [hiU, hiV]
    · simp only [hiU, hiV]
      rw [h.background x hx i hiU hiV, h.background y hy i hiU hiV]

end Rectangles

section Blocks

variable {n : ℕ} {D : Type*} {St : Type*}

namespace QBP

variable (P : QBP n D St) (ℓ r : ℕ)

/-- The time blocks coloured by `A`, as a set of block indices. -/
def blkSet (A : Finset (Fin r ⊕ Fin n)) : Finset ℕ :=
  (univ.filter (fun j : Fin r => Sum.inl j ∈ A)).image Fin.val

/-- The trace of `x`: the states at the block boundaries `0, ℓ, 2ℓ, …, rℓ`. -/
def trace (x : Fin n → D) : Fin (r + 1) → St := fun j => P.run x (j * ℓ)

/-- The variables read on `x` during the first `r ℓ` steps at times in blocks coloured by `A`. -/
def readsIn (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Finset (Fin n) :=
  ((range (r * ℓ)).filter (fun t => t / ℓ ∈ blkSet r A)).image (P.readVar x)

/-- The variables read on `x` during the first `r ℓ` steps at times in blocks not coloured
by `A`. -/
def readsOut (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Finset (Fin n) :=
  ((range (r * ℓ)).filter (fun t => t / ℓ ∉ blkSet r A)).image (P.readVar x)

/-- The first side: variables coloured by `A` that are never read outside the blocks of `A`. -/
def sideU (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Finset (Fin n) :=
  univ.filter (fun i => i ∉ P.readsOut ℓ r A x ∧ Sum.inr i ∈ A)

/-- The second side: variables not coloured by `A` that are never read inside the blocks
of `A`. -/
def sideV (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Finset (Fin n) :=
  univ.filter (fun i => i ∉ P.readsIn ℓ r A x ∧ Sum.inr i ∉ A)

/-- The background: variables on neither side. -/
def bgSet (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Finset (Fin n) :=
  univ.filter (fun i => i ∉ P.sideU ℓ r A x ∧ i ∉ P.sideV ℓ r A x)

/-- The label of the class of `x`: trace, read sets, and the values on the background. -/
def classKey (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) :
    (Fin (r + 1) → St) × Finset (Fin n) × Finset (Fin n) × (Fin n → Option D) :=
  (P.trace ℓ r x, P.readsIn ℓ r A x, P.readsOut ℓ r A x,
    fun i => if i ∈ P.bgSet ℓ r A x then some (x i) else none)

/-- The class of `x`: all inputs with the same label. -/
def cls [Fintype D] [DecidableEq D] [DecidableEq St] (A : Finset (Fin r ⊕ Fin n))
    (x : Fin n → D) : Finset (Fin n → D) :=
  univ.filter (fun y => P.classKey ℓ r A y = P.classKey ℓ r A x)

variable {P ℓ r}

/-- The two sides are disjoint: one is coloured by `A`, the other is not. -/
theorem disjoint_sideU_sideV (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) :
    Disjoint (P.sideU ℓ r A x) (P.sideV ℓ r A x) := by
  rw [Finset.disjoint_left]
  intro i hU hV
  simp only [sideU, sideV, mem_filter, mem_univ, true_and] at hU hV
  exact hV.2 hU.2

/-- If `ℓ ∤ t + 1` then `t + 1` lies in the same block as `t`. -/
theorem succ_div_of_not_dvd {t : ℕ} (h : ¬ ℓ ∣ t + 1) : (t + 1) / ℓ = t / ℓ := by
  rw [Nat.succ_div]
  simp [h]

/-- **Cut and paste.** Let `x, x'` have the same trace, and let `y` agree with `x` on the
variables `x` reads inside the blocks of `A`, and with `x'` on the variables `x'` reads outside
them. Then the computation on `y` follows `x` inside the blocks of `A` and `x'` outside. -/
theorem run_mix (hℓ : 0 < ℓ) {A : Finset (Fin r ⊕ Fin n)} {x x' y : Fin n → D}
    (hσ : P.trace ℓ r x = P.trace ℓ r x')
    (hin : ∀ i ∈ P.readsIn ℓ r A x, y i = x i) (hout : ∀ i ∈ P.readsOut ℓ r A x', y i = x' i) :
    ∀ t, t ≤ r * ℓ → (t / ℓ ∈ blkSet r A → P.run y t = P.run x t) ∧
      (t / ℓ ∉ blkSet r A → P.run y t = P.run x' t) := by
  have hbd : ∀ t, t ≤ r * ℓ → ℓ ∣ t → P.run x t = P.run x' t := by
    intro t ht hdvd
    obtain ⟨j, rfl⟩ := hdvd
    have hj : j ≤ r := by
      by_contra hc
      have : (r + 1) * ℓ ≤ ℓ * j := by nlinarith
      nlinarith
    have := congrFun hσ ⟨j, by omega⟩
    simpa [trace, mul_comm] using this
  intro t
  induction t with
  | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have htr : t ∈ range (r * ℓ) := mem_range.mpr (by omega)
    by_cases hA : t / ℓ ∈ blkSet r A
    · have hrun : P.run y t = P.run x t := ih1 hA
      have hread : y (P.readVar x t) = x (P.readVar x t) :=
        hin _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨htr, hA⟩, rfl⟩)
      have hstep : P.run y (t + 1) = P.run x (t + 1) := by
        rw [run_succ, run_succ, hrun]
        exact congrArg _ hread
      by_cases hd : ℓ ∣ t + 1
      · have hb := hbd (t + 1) ht hd
        exact ⟨fun _ => hstep, fun _ => hstep.trans hb⟩
      · rw [succ_div_of_not_dvd hd]
        exact ⟨fun _ => hstep, fun h => absurd hA h⟩
    · have hrun : P.run y t = P.run x' t := ih2 hA
      have hread : y (P.readVar x' t) = x' (P.readVar x' t) :=
        hout _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨htr, hA⟩, rfl⟩)
      have hstep : P.run y (t + 1) = P.run x' (t + 1) := by
        rw [run_succ, run_succ, hrun]
        exact congrArg _ hread
      by_cases hd : ℓ ∣ t + 1
      · have hb := hbd (t + 1) ht hd
        exact ⟨fun _ => hstep.trans hb.symm, fun _ => hstep⟩
      · rw [succ_div_of_not_dvd hd]
        exact ⟨fun h => absurd h hA, fun _ => hstep⟩

/-- Under the hypotheses of `run_mix`, the mixed input has the same trace. -/
theorem trace_mix (hℓ : 0 < ℓ) {A : Finset (Fin r ⊕ Fin n)} {x x' y : Fin n → D}
    (hσ : P.trace ℓ r x = P.trace ℓ r x')
    (hin : ∀ i ∈ P.readsIn ℓ r A x, y i = x i) (hout : ∀ i ∈ P.readsOut ℓ r A x', y i = x' i) :
    P.trace ℓ r y = P.trace ℓ r x := by
  funext j
  have hj : (j : ℕ) * ℓ ≤ r * ℓ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h1, h2⟩ := run_mix hℓ hσ hin hout _ hj
  have hx : P.run x (j * ℓ) = P.run x' (j * ℓ) := congrFun hσ j
  show P.run y (j * ℓ) = P.run x (j * ℓ)
  by_cases hA : (j : ℕ) * ℓ / ℓ ∈ blkSet r A
  · exact h1 hA
  · exact (h2 hA).trans hx.symm

/-- Under the hypotheses of `run_mix`, the mixed input reads inside `A` what `x` reads. -/
theorem readsIn_mix (hℓ : 0 < ℓ) {A : Finset (Fin r ⊕ Fin n)} {x x' y : Fin n → D}
    (hσ : P.trace ℓ r x = P.trace ℓ r x')
    (hin : ∀ i ∈ P.readsIn ℓ r A x, y i = x i) (hout : ∀ i ∈ P.readsOut ℓ r A x', y i = x' i) :
    P.readsIn ℓ r A y = P.readsIn ℓ r A x := by
  unfold readsIn
  refine image_congr (fun t ht => ?_)
  rw [mem_coe, mem_filter, mem_range] at ht
  have := (run_mix hℓ hσ hin hout t ht.1.le).1 ht.2
  simp only [readVar, this]

/-- Under the hypotheses of `run_mix`, the mixed input reads outside `A` what `x'` reads. -/
theorem readsOut_mix (hℓ : 0 < ℓ) {A : Finset (Fin r ⊕ Fin n)} {x x' y : Fin n → D}
    (hσ : P.trace ℓ r x = P.trace ℓ r x')
    (hin : ∀ i ∈ P.readsIn ℓ r A x, y i = x i) (hout : ∀ i ∈ P.readsOut ℓ r A x', y i = x' i) :
    P.readsOut ℓ r A y = P.readsOut ℓ r A x' := by
  unfold readsOut
  refine image_congr (fun t ht => ?_)
  rw [mem_coe, mem_filter, mem_range] at ht
  have := (run_mix hℓ hσ hin hout t ht.1.le).2 ht.2
  simp only [readVar, this]

/-- Membership in a class means having the same label. -/
theorem mem_cls_iff [Fintype D] [DecidableEq D] [DecidableEq St] {A : Finset (Fin r ⊕ Fin n)}
    {x y : Fin n → D} : y ∈ P.cls ℓ r A x ↔ P.classKey ℓ r A y = P.classKey ℓ r A x := by
  simp [cls]

/-- Every input lies in its own class. -/
theorem mem_cls_self [Fintype D] [DecidableEq D] [DecidableEq St] (A : Finset (Fin r ⊕ Fin n))
    (x : Fin n → D) : x ∈ P.cls ℓ r A x := mem_cls_iff.mpr rfl

/-- Classes are equivalence classes: members of a class have the same class. -/
theorem cls_eq_of_mem [Fintype D] [DecidableEq D] [DecidableEq St] {A : Finset (Fin r ⊕ Fin n)}
    {x y : Fin n → D} (h : y ∈ P.cls ℓ r A x) : P.cls ℓ r A y = P.cls ℓ r A x := by
  ext w
  rw [mem_cls_iff, mem_cls_iff, mem_cls_iff.mp h]

/-- The first side depends only on the variables read outside the blocks of `A`. -/
theorem sideU_eq_of_reads {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D}
    (h : P.readsOut ℓ r A y = P.readsOut ℓ r A x) : P.sideU ℓ r A y = P.sideU ℓ r A x := by
  simp [sideU, h]

/-- The second side depends only on the variables read inside the blocks of `A`. -/
theorem sideV_eq_of_reads {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D}
    (h : P.readsIn ℓ r A y = P.readsIn ℓ r A x) : P.sideV ℓ r A y = P.sideV ℓ r A x := by
  simp [sideV, h]

/-- The background depends only on the two read sets. -/
theorem bgSet_eq_of_reads {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D}
    (h1 : P.readsIn ℓ r A y = P.readsIn ℓ r A x) (h2 : P.readsOut ℓ r A y = P.readsOut ℓ r A x) :
    P.bgSet ℓ r A y = P.bgSet ℓ r A x := by
  simp [bgSet, sideU_eq_of_reads h2, sideV_eq_of_reads h1]

/-- Members of a class share the sides of the class. -/
theorem sides_eq_of_mem_cls [Fintype D] [DecidableEq D] [DecidableEq St]
    {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D} (h : y ∈ P.cls ℓ r A x) :
    P.sideU ℓ r A y = P.sideU ℓ r A x ∧ P.sideV ℓ r A y = P.sideV ℓ r A x ∧
      P.bgSet ℓ r A y = P.bgSet ℓ r A x := by
  have hk := mem_cls_iff.mp h
  simp only [classKey, Prod.mk.injEq] at hk
  exact ⟨sideU_eq_of_reads hk.2.2.1, sideV_eq_of_reads hk.2.1,
    bgSet_eq_of_reads hk.2.1 hk.2.2.1⟩

/-- Unfolding membership in the first side. -/
theorem mem_sideU {A : Finset (Fin r ⊕ Fin n)} {x : Fin n → D} {i : Fin n} :
    i ∈ P.sideU ℓ r A x ↔ i ∉ P.readsOut ℓ r A x ∧ Sum.inr i ∈ A := by
  simp [sideU]

/-- Unfolding membership in the second side. -/
theorem mem_sideV {A : Finset (Fin r ⊕ Fin n)} {x : Fin n → D} {i : Fin n} :
    i ∈ P.sideV ℓ r A x ↔ i ∉ P.readsIn ℓ r A x ∧ Sum.inr i ∉ A := by
  simp [sideV]

/-- Unfolding membership in the background. -/
theorem mem_bgSet {A : Finset (Fin r ⊕ Fin n)} {x : Fin n → D} {i : Fin n} :
    i ∈ P.bgSet ℓ r A x ↔ i ∉ P.sideU ℓ r A x ∧ i ∉ P.sideV ℓ r A x := by
  simp [bgSet]

/-- Members of a class agree with its representative on the background. -/
theorem eq_on_bg_of_mem_cls [Fintype D] [DecidableEq D] [DecidableEq St]
    {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D} (h : y ∈ P.cls ℓ r A x) {i : Fin n}
    (hi : i ∈ P.bgSet ℓ r A x) : y i = x i := by
  have hk := mem_cls_iff.mp h
  simp only [classKey, Prod.mk.injEq] at hk
  have h4 := congrFun hk.2.2.2 i
  rw [(sides_eq_of_mem_cls h).2.2] at h4
  simpa [hi] using h4

/-- **Rectangle property.** Every class is an embedded rectangle with sides `sideU`, `sideV` and
background `x`. -/
theorem cls_isEmbeddedRect [Fintype D] [DecidableEq D] [DecidableEq St] (hℓ : 0 < ℓ)
    (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) :
    IsEmbeddedRect (P.sideU ℓ r A x) (P.sideV ℓ r A x) x (P.cls ℓ r A x) := by
  refine ⟨disjoint_sideU_sideV A x, fun y hy i hU hV => ?_, fun y hy y' hy' => ?_⟩
  · exact eq_on_bg_of_mem_cls hy (mem_bgSet.mpr ⟨hU, hV⟩)
  · set w := mixOn (P.sideV ℓ r A x) y y' with hw
    have ky := mem_cls_iff.mp hy
    have ky' := mem_cls_iff.mp hy'
    simp only [classKey, Prod.mk.injEq] at ky ky'
    have hσ : P.trace ℓ r y = P.trace ℓ r y' := ky.1.trans ky'.1.symm
    have hin : ∀ i ∈ P.readsIn ℓ r A y, w i = y i := by
      intro i hi
      have hiV : i ∉ P.sideV ℓ r A x := by
        rw [mem_sideV, ← ky.2.1]
        exact fun h => h.1 hi
      simp [hw, mixOn, hiV]
    have hout : ∀ i ∈ P.readsOut ℓ r A y', w i = y' i := by
      intro i hi
      by_cases hiV : i ∈ P.sideV ℓ r A x
      · simp [hw, mixOn, hiV]
      · have hiU : i ∉ P.sideU ℓ r A x := by
          rw [mem_sideU, ← ky'.2.2.1]
          exact fun h => h.1 hi
        have hbg : i ∈ P.bgSet ℓ r A x := mem_bgSet.mpr ⟨hiU, hiV⟩
        simp only [hw, mixOn, hiV, ite_false]
        rw [eq_on_bg_of_mem_cls hy hbg, eq_on_bg_of_mem_cls hy' hbg]
    have h1 := trace_mix hℓ hσ hin hout
    have h2 := readsIn_mix hℓ hσ hin hout
    have h3 := readsOut_mix hℓ hσ hin hout
    rw [mem_cls_iff]
    have hbgw : P.bgSet ℓ r A w = P.bgSet ℓ r A x :=
      bgSet_eq_of_reads (h2.trans ky.2.1) (h3.trans ky'.2.2.1)
    simp only [classKey, Prod.mk.injEq]
    refine ⟨h1.trans ky.1, h2.trans ky.2.1, h3.trans ky'.2.2.1, ?_⟩
    funext i
    rw [hbgw]
    by_cases hbg : i ∈ P.bgSet ℓ r A x
    · have hiV : i ∉ P.sideV ℓ r A x := (mem_bgSet.mp hbg).2
      simp only [hbg, hw, mixOn, hiV, ite_true, ite_false]
      rw [eq_on_bg_of_mem_cls hy hbg]
    · simp [hbg]

/-- The output of the program after `r ℓ` steps is constant on every class. -/
theorem eval_eq_of_mem_cls [Fintype D] [DecidableEq D] [DecidableEq St]
    {A : Finset (Fin r ⊕ Fin n)} {x y : Fin n → D} (h : y ∈ P.cls ℓ r A x) :
    P.eval (r * ℓ) y = P.eval (r * ℓ) x := by
  have hk := mem_cls_iff.mp h
  simp only [classKey, Prod.mk.injEq] at hk
  have := congrFun hk.1 (Fin.last r)
  simp only [trace, Fin.val_last] at this
  simp [eval, this]

end QBP

end Blocks

section Chebyshev

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Exactly `2 ^ (|κ| - |S|)` subsets of `κ` contain a given set `S`. -/
theorem card_filter_superset (S : Finset κ) :
    (univ.filter (fun A : Finset κ => S ⊆ A)).card = 2 ^ (Fintype.card κ - S.card) := by
  have h : (univ.filter (fun A : Finset κ => S ⊆ A)).card = (univ \ S).powerset.card := by
    refine card_nbij' (fun A => A \ S) (fun B => B ∪ S) ?_ ?_ ?_ ?_
    · intro A _
      simp only [mem_coe, mem_powerset]
      exact sdiff_subset_sdiff (subset_univ _) le_rfl
    · intro B _
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      exact subset_union_right
    · intro A hA
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hA
      exact sdiff_union_of_subset hA
    · intro B hB
      simp only [mem_coe, mem_powerset] at hB
      have hd : Disjoint B S := by
        rw [Finset.disjoint_left]
        intro a ha haS
        have := hB ha
        simp [haS] at this
      show (B ∪ S) \ S = B
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]
  rw [h, card_powerset, card_univ_sdiff]

/-- Real form of `card_filter_superset`: the fraction of sets containing `S` is `2 ^ -|S|`. -/
theorem card_filter_superset_real (S : Finset κ) :
    ((univ.filter (fun A : Finset κ => S ⊆ A)).card : ℝ) =
      2 ^ Fintype.card κ * (1 / 2) ^ S.card := by
  rw [card_filter_superset, Nat.cast_pow, Nat.cast_ofNat,
    pow_sub₀ (2 : ℝ) two_ne_zero (card_le_univ S), one_div_pow]
  ring

/-- **Second-moment bound.** Let each `v ∈ L` require a set `γ v` of at most `d + 1` colours, and
let each requirement meet at most `Δ` requirements of `L` (counting itself). For a uniformly
random colour set `A`, let `X(A)` count the `v` with `γ v ⊆ A`. Then
`X(A) < |L| / 2^(d+2)` holds for at most a `4^(d+2) Δ / |L|` fraction of all `A`. -/
theorem card_bad_mul_le [DecidableEq ι] (L : Finset ι) (γ : ι → Finset κ) (d Δ : ℕ)
    (hγ : ∀ v ∈ L, (γ v).card ≤ d + 1)
    (hΔ : ∀ v ∈ L, (L.filter (fun w => ¬ Disjoint (γ v) (γ w))).card ≤ Δ) :
    ((univ.filter (fun A : Finset κ =>
        ((L.filter (fun v => γ v ⊆ A)).card : ℝ) < L.card / 2 ^ (d + 2))).card : ℝ) * L.card ≤
      2 ^ Fintype.card κ * 4 ^ (d + 2) * Δ := by
  classical
  set N : ℝ := 2 ^ Fintype.card κ with hN
  set π : ι → ℝ := fun v => (1 / 2 : ℝ) ^ (γ v).card with hπ
  set μ : ℝ := ∑ v ∈ L, π v with hμ
  set X : Finset κ → ℝ := fun A => ((L.filter (fun v => γ v ⊆ A)).card : ℝ) with hXdef
  have hX : ∀ A, X A = ∑ v ∈ L, if γ v ⊆ A then (1 : ℝ) else 0 := by
    intro A
    simp only [hXdef]
    rw [sum_boole]
  have hcardF : ((univ : Finset (Finset κ)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_finset]
    push_cast
    rfl
  have hsum1 : ∑ A : Finset κ, X A = N * μ := by
    simp_rw [hX]
    rw [sum_comm, hμ, mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    rw [sum_boole, card_filter_superset_real]
  have hsum2 : ∑ A : Finset κ, X A ^ 2 =
      N * ∑ v ∈ L, ∑ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card := by
    simp_rw [hX, sq, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun w _ => ?_)
    have : ∀ A : Finset κ, ((if γ v ⊆ A then (1 : ℝ) else 0) * if γ w ⊆ A then (1 : ℝ) else 0) =
        if γ v ∪ γ w ⊆ A then 1 else 0 := by
      intro A
      by_cases h1 : γ v ⊆ A <;> by_cases h2 : γ w ⊆ A <;> simp [h1, h2, union_subset_iff]
    simp_rw [this]
    rw [sum_boole, card_filter_superset_real]
  have hpair : ∀ v ∈ L, ∀ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card - π v * π w ≤
      if ¬ Disjoint (γ v) (γ w) then 1 else 0 := by
    intro v _ w _
    by_cases h : Disjoint (γ v) (γ w)
    · simp only [h, not_true_eq_false, ite_false, hπ]
      rw [card_union_of_disjoint h, pow_add]
      simp
    · simp only [h, not_false_eq_true, ite_true]
      have h1 : (1 / 2 : ℝ) ^ (γ v ∪ γ w).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 0 ≤ π v * π w := by positivity
      linarith
  have hμ2 : μ ^ 2 = ∑ v ∈ L, ∑ w ∈ L, π v * π w := by rw [sq, hμ, sum_mul_sum]
  have hdiff : ∑ v ∈ L, ∑ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card - μ ^ 2 ≤ L.card * Δ := by
    rw [hμ2, ← sum_sub_distrib]
    calc ∑ v ∈ L, (∑ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card - ∑ w ∈ L, π v * π w)
        = ∑ v ∈ L, ∑ w ∈ L, ((1 / 2 : ℝ) ^ (γ v ∪ γ w).card - π v * π w) := by
          simp_rw [sum_sub_distrib]
      _ ≤ ∑ v ∈ L, ∑ w ∈ L, (if ¬ Disjoint (γ v) (γ w) then (1 : ℝ) else 0) :=
          sum_le_sum (fun v hv => sum_le_sum (fun w hw => hpair v hv w hw))
      _ = ∑ v ∈ L, ((L.filter (fun w => ¬ Disjoint (γ v) (γ w))).card : ℝ) := by
          simp_rw [sum_boole]
      _ ≤ ∑ _v ∈ L, (Δ : ℝ) := sum_le_sum (fun v hv => by exact_mod_cast hΔ v hv)
      _ = L.card * Δ := by rw [sum_const, nsmul_eq_mul]
  have hNpos : 0 < N := by positivity
  have hvar : ∑ A : Finset κ, (X A - μ) ^ 2 ≤ N * (L.card * Δ) := by
    have expand : ∑ A : Finset κ, (X A - μ) ^ 2 =
        ∑ A : Finset κ, X A ^ 2 - 2 * μ * ∑ A : Finset κ, X A + N * μ ^ 2 := by
      simp_rw [sub_sq]
      rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hcardF]
      have h2 : ∑ A : Finset κ, 2 * X A * μ = 2 * μ * ∑ A : Finset κ, X A := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [h2]
    rw [expand, hsum2, hsum1]
    have : N * ∑ v ∈ L, ∑ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card - 2 * μ * (N * μ) + N * μ ^ 2 =
        N * (∑ v ∈ L, ∑ w ∈ L, (1 / 2 : ℝ) ^ (γ v ∪ γ w).card - μ ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hdiff hNpos.le
  have hμlow : L.card * (1 / 2 : ℝ) ^ (d + 1) ≤ μ := by
    calc (L.card : ℝ) * (1 / 2 : ℝ) ^ (d + 1) = ∑ _v ∈ L, (1 / 2 : ℝ) ^ (d + 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ μ := sum_le_sum (fun v hv => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hγ v hv))
  set Bad := univ.filter (fun A : Finset κ => X A < L.card / 2 ^ (d + 2)) with hBad
  have hthr : (L.card : ℝ) / 2 ^ (d + 2) ≤ μ / 2 := by
    have : (L.card : ℝ) / 2 ^ (d + 2) = L.card * (1 / 2 : ℝ) ^ (d + 1) / 2 := by
      rw [one_div_pow, pow_succ]
      field_simp
    rw [this]
    linarith
  have hbad : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ A : Finset κ, (X A - μ) ^ 2 := by
    calc (Bad.card : ℝ) * (μ / 2) ^ 2 = ∑ _A ∈ Bad, (μ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ Bad, (X A - μ) ^ 2 := by
          refine sum_le_sum (fun A hA => ?_)
          rw [hBad, mem_filter] at hA
          have hX0 : 0 ≤ X A := by simp only [hXdef]; positivity
          have h1 : μ / 2 ≤ μ - X A := by linarith [hA.2]
          have h2 : 0 ≤ μ / 2 := by linarith
          nlinarith
      _ ≤ ∑ A : Finset κ, (X A - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hmain : (Bad.card : ℝ) * (L.card / 2 ^ (d + 2)) ^ 2 ≤ N * (L.card * Δ) := by
    have h0 : 0 ≤ (L.card : ℝ) / 2 ^ (d + 2) := by positivity
    have : (L.card / 2 ^ (d + 2) : ℝ) ^ 2 ≤ (μ / 2) ^ 2 := pow_le_pow_left₀ h0 hthr 2
    calc (Bad.card : ℝ) * (L.card / 2 ^ (d + 2)) ^ 2 ≤ Bad.card * (μ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := hbad.trans hvar
  rcases Nat.eq_zero_or_pos L.card with hL | hL
  · rw [hL]
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL
    have h4 : (4 : ℝ) ^ (d + 2) = (2 ^ (d + 2)) ^ 2 := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [div_pow, ← h4] at hmain
    have h4pos : (0 : ℝ) < 4 ^ (d + 2) := by positivity
    have : (Bad.card : ℝ) * L.card * L.card ≤ N * 4 ^ (d + 2) * Δ * L.card := by
      have := mul_le_mul_of_nonneg_left hmain h4pos.le
      field_simp at this
      nlinarith
    have := le_of_mul_le_mul_right this hLpos
    simpa [hBad] using this

end Chebyshev

section Coverage

variable {n : ℕ} {D : Type*} {St : Type*}

namespace QBP

variable (P : QBP n D St) (ℓ r : ℕ)

/-- The number of times `v` is read on `x` during the first `r ℓ` steps. -/
def readCount (x : Fin n → D) (v : Fin n) : ℕ :=
  ((range (r * ℓ)).filter (fun t => P.readVar x t = v)).card

/-- The variables read at most `d` times on `x`. -/
def lowSet (d : ℕ) (x : Fin n → D) : Finset (Fin n) :=
  univ.filter (fun v => P.readCount ℓ r x v ≤ d)

/-- The blocks in which `v` is read on `x`. -/
def blocksOf (x : Fin n → D) (v : Fin n) : Finset (Fin r) :=
  univ.filter (fun j => ∃ t ∈ range (r * ℓ), t / ℓ = (j : ℕ) ∧ P.readVar x t = v)

/-- The colours `v` needs in order to land on the side `sideU`: all blocks reading `v`, together
with the colour of `v` itself. -/
def gam (x : Fin n → D) (v : Fin n) : Finset (Fin r ⊕ Fin n) :=
  (P.blocksOf ℓ r x v).map Function.Embedding.inl ∪ {Sum.inr v}

/-- `x` is `m`-good for the colouring `A` when both sides have at least `m` variables. -/
def IsGood (m : ℕ) (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Prop :=
  m ≤ (P.sideU ℓ r A x).card ∧ m ≤ (P.sideV ℓ r A x).card

instance (m : ℕ) (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) : Decidable (P.IsGood ℓ r m A x) := by
  unfold IsGood
  infer_instance

variable {P ℓ r}

/-- A time step before `r ℓ` lies in one of the `r` blocks. -/
theorem div_lt_of_mem_range (hℓ : 0 < ℓ) {t : ℕ} (ht : t ∈ range (r * ℓ)) : t / ℓ < r := by
  rw [mem_range] at ht
  exact (Nat.div_lt_iff_lt_mul hℓ).mpr ht

/-- A variable is read in at most as many blocks as it is read times. -/
theorem card_blocksOf_le (x : Fin n → D) (v : Fin n) :
    (P.blocksOf ℓ r x v).card ≤ P.readCount ℓ r x v := by
  have hsub : (P.blocksOf ℓ r x v).map Fin.valEmbedding ⊆
      ((range (r * ℓ)).filter (fun t => P.readVar x t = v)).image (· / ℓ) := by
    intro j hj
    simp only [mem_map, blocksOf, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hj
    obtain ⟨j', ⟨t, ht, hdiv, hrd⟩, rfl⟩ := hj
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, hrd⟩, hdiv⟩
  calc (P.blocksOf ℓ r x v).card = ((P.blocksOf ℓ r x v).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le

/-- A variable read `k` times needs at most `k + 1` colours. -/
theorem card_gam_le (x : Fin n → D) (v : Fin n) :
    (P.gam ℓ r x v).card ≤ P.readCount ℓ r x v + 1 := by
  calc (P.gam ℓ r x v).card ≤ ((P.blocksOf ℓ r x v).map Function.Embedding.inl).card +
        ({Sum.inr v} : Finset (Fin r ⊕ Fin n)).card := card_union_le _ _
    _ ≤ P.readCount ℓ r x v + 1 := by
        rw [card_map, card_singleton]
        exact Nat.add_le_add_right (card_blocksOf_le x v) 1

/-- A block of length `ℓ` reads at most `ℓ` distinct variables. -/
theorem card_readers_le (hℓ : 0 < ℓ) (x : Fin n → D) (j : Fin r) :
    (univ.filter (fun w => j ∈ P.blocksOf ℓ r x w)).card ≤ ℓ := by
  have hsub : univ.filter (fun w => j ∈ P.blocksOf ℓ r x w) ⊆
      ((Ico ((j : ℕ) * ℓ) ((j : ℕ) * ℓ + ℓ))).image (P.readVar x) := by
    intro w hw
    simp only [blocksOf, mem_filter, mem_univ, true_and] at hw
    obtain ⟨t, _, hdiv, hrd⟩ := hw
    refine mem_image.mpr ⟨t, mem_Ico.mpr ⟨?_, ?_⟩, hrd⟩
    · rw [← hdiv]
      exact Nat.div_mul_le_self t ℓ
    · rw [← hdiv]
      exact Nat.lt_div_mul_add hℓ
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = ℓ := by rw [Nat.card_Ico]; omega

/-- Unfolding membership in the colour requirement of a variable. -/
theorem mem_gam {x : Fin n → D} {v : Fin n} {e : Fin r ⊕ Fin n} :
    e ∈ P.gam ℓ r x v ↔ (∃ j, j ∈ P.blocksOf ℓ r x v ∧ Sum.inl j = e) ∨ e = Sum.inr v := by
  simp only [gam, mem_union, mem_map, Function.Embedding.inl_apply, mem_singleton]

/-- A low-read variable shares a block with at most `d ℓ` other variables. -/
theorem card_overlap_le (hℓ : 0 < ℓ) (d : ℕ) (x : Fin n → D) {v : Fin n}
    (hv : v ∈ P.lowSet ℓ r d x) :
    ((P.lowSet ℓ r d x).filter (fun w => ¬ Disjoint (P.gam ℓ r x v) (P.gam ℓ r x w))).card ≤
      d * ℓ + 1 := by
  have hsub : (P.lowSet ℓ r d x).filter (fun w => ¬ Disjoint (P.gam ℓ r x v) (P.gam ℓ r x w)) ⊆
      {v} ∪ (P.blocksOf ℓ r x v).biUnion (fun j => univ.filter (fun w => j ∈ P.blocksOf ℓ r x w)) := by
    intro w hw
    simp only [mem_filter, Finset.not_disjoint_iff] at hw
    obtain ⟨_, e, he1, he2⟩ := hw
    rw [mem_gam] at he1 he2
    rcases he1 with ⟨j, hj, rfl⟩ | rfl
    · rcases he2 with ⟨j', hj', hjj⟩ | h
      · have : j' = j := Sum.inl_injective hjj
        subst this
        exact mem_union_right _ (mem_biUnion.mpr ⟨j', hj, by simpa using hj'⟩)
      · exact absurd h (by simp)
    · rcases he2 with ⟨j', _, hjj⟩ | h
      · exact absurd hjj (by simp)
      · have : w = v := (Sum.inr_injective h).symm
        exact mem_union_left _ (by simp [this])
  have hblk : (P.blocksOf ℓ r x v).card ≤ d := by
    have := card_blocksOf_le (P := P) (ℓ := ℓ) (r := r) x v
    simp only [lowSet, mem_filter, mem_univ, true_and] at hv
    omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ({v} : Finset (Fin n)).card + ((P.blocksOf ℓ r x v).biUnion
          (fun j => univ.filter (fun w => j ∈ P.blocksOf ℓ r x w))).card := card_union_le _ _
    _ ≤ 1 + ∑ j ∈ P.blocksOf ℓ r x v, (univ.filter (fun w => j ∈ P.blocksOf ℓ r x w)).card := by
        rw [card_singleton]
        exact Nat.add_le_add_left card_biUnion_le 1
    _ ≤ 1 + ∑ _j ∈ P.blocksOf ℓ r x v, ℓ :=
        Nat.add_le_add_left (sum_le_sum (fun j _ => card_readers_le hℓ x j)) 1
    _ = 1 + (P.blocksOf ℓ r x v).card * ℓ := by rw [sum_const, smul_eq_mul]
    _ ≤ d * ℓ + 1 := by nlinarith

/-- The read counts add up to the length `r ℓ`. -/
theorem sum_readCount (x : Fin n → D) : ∑ v, P.readCount ℓ r x v = r * ℓ := by
  have := card_eq_sum_card_fiberwise (f := P.readVar x) (s := range (r * ℓ)) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_range] at this
  exact this.symm

/-- If `2 r ℓ ≤ (d + 1) n`, at least half of the variables are read at most `d` times. -/
theorem le_two_mul_card_lowSet {d : ℕ} (h2 : 2 * (r * ℓ) ≤ (d + 1) * n) (x : Fin n → D) :
    n ≤ 2 * (P.lowSet ℓ r d x).card := by
  set high := univ.filter (fun v => ¬ P.readCount ℓ r x v ≤ d)
  have hsplit : (P.lowSet ℓ r d x).card + high.card = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => P.readCount ℓ r x v ≤ d)
    simpa [lowSet, high] using this
  have hhigh : (d + 1) * high.card ≤ r * ℓ := by
    calc (d + 1) * high.card = ∑ _v ∈ high, (d + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ high, P.readCount ℓ r x v := sum_le_sum (fun v hv => by
          simp only [high, mem_filter, mem_univ, true_and] at hv
          omega)
      _ ≤ ∑ v, P.readCount ℓ r x v := sum_le_sum_of_subset (subset_univ _)
      _ = r * ℓ := sum_readCount x
  have : 2 * high.card ≤ n := by
    have h3 : (d + 1) * (2 * high.card) ≤ (d + 1) * n := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos d)
  omega

/-- A block index is coloured when the corresponding colour lies in `A`. -/
theorem mem_blkSet {A : Finset (Fin r ⊕ Fin n)} {t : ℕ} :
    t ∈ blkSet r A ↔ ∃ j : Fin r, Sum.inl j ∈ A ∧ (j : ℕ) = t := by
  simp [blkSet]

/-- A low-read variable all of whose colours lie in `A` is on the side `sideU`. -/
theorem mem_sideU_of_gam_subset (hℓ : 0 < ℓ) {A : Finset (Fin r ⊕ Fin n)} {x : Fin n → D}
    {v : Fin n} (h : P.gam ℓ r x v ⊆ A) : v ∈ P.sideU ℓ r A x := by
  rw [mem_sideU]
  refine ⟨fun hv => ?_, h (mem_gam.mpr (Or.inr rfl))⟩
  simp only [readsOut, mem_image, mem_filter] at hv
  obtain ⟨t, ⟨ht, hnot⟩, hrd⟩ := hv
  have hj : (⟨t / ℓ, div_lt_of_mem_range hℓ ht⟩ : Fin r) ∈ P.blocksOf ℓ r x v := by
    simp only [blocksOf, mem_filter, mem_univ, true_and]
    exact ⟨t, ht, rfl, hrd⟩
  have hA := h (mem_gam.mpr (Or.inl ⟨_, hj, rfl⟩))
  exact hnot (mem_blkSet.mpr ⟨_, hA, rfl⟩)

/-- A low-read variable none of whose colours lie in `A` is on the side `sideV`. -/
theorem mem_sideV_of_gam_subset {A : Finset (Fin r ⊕ Fin n)} {x : Fin n → D}
    {v : Fin n} (h : P.gam ℓ r x v ⊆ Aᶜ) : v ∈ P.sideV ℓ r A x := by
  rw [mem_sideV]
  refine ⟨fun hv => ?_, fun hA => (mem_compl.mp (h (mem_gam.mpr (Or.inr rfl)))) hA⟩
  simp only [readsIn, mem_image, mem_filter] at hv
  obtain ⟨t, ⟨ht, hin⟩, hrd⟩ := hv
  obtain ⟨j, hjA, hj⟩ := mem_blkSet.mp hin
  have hjb : j ∈ P.blocksOf ℓ r x v := by
    simp only [blocksOf, mem_filter, mem_univ, true_and]
    exact ⟨t, ht, hj.symm, hrd⟩
  exact mem_compl.mp (h (mem_gam.mpr (Or.inl ⟨j, hjb, rfl⟩))) hjA

/-- For a fixed input, all but a `4^(d+3) (d ℓ + 1) / n` fraction of the colourings are good. -/
theorem card_not_good_mul_le (hℓ : 0 < ℓ) {d m : ℕ} (h2 : 2 * (r * ℓ) ≤ (d + 1) * n)
    (hm : m * 2 ^ (d + 3) ≤ n) (x : Fin n → D) :
    ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) * n ≤
      2 ^ (r + n) * 4 ^ (d + 3) * (d * ℓ + 1) := by
  classical
  set L := P.lowSet ℓ r d x with hL
  set Bad := univ.filter (fun A : Finset (Fin r ⊕ Fin n) =>
    ((L.filter (fun v => P.gam ℓ r x v ⊆ A)).card : ℝ) < L.card / 2 ^ (d + 2)) with hBad
  have hcheb := card_bad_mul_le L (P.gam ℓ r x) d (d * ℓ + 1)
    (fun v hv => (card_gam_le x v).trans (by
      simp only [hL, lowSet, mem_filter, mem_univ, true_and] at hv
      omega))
    (fun v hv => card_overlap_le hℓ d x hv)
  have hκ : Fintype.card (Fin r ⊕ Fin n) = r + n := by simp
  rw [hκ] at hcheb
  have hLn : (n : ℝ) ≤ 2 * L.card := by exact_mod_cast le_two_mul_card_lowSet h2 x
  have hmL : (m : ℝ) ≤ L.card / 2 ^ (d + 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (m : ℝ) * 2 ^ (d + 3) ≤ n := by exact_mod_cast hm
    rw [pow_succ] at this
    linarith
  have hsub : univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x) ⊆
      Bad ∪ Bad.image compl := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and, IsGood, not_and_or, not_le] at hA
    rcases hA with hU | hV
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have hle : (L.filter (fun v => P.gam ℓ r x v ⊆ A)).card ≤ (P.sideU ℓ r A x).card :=
        card_le_card (fun v hv => mem_sideU_of_gam_subset hℓ (mem_filter.mp hv).2)
      have : ((L.filter (fun v => P.gam ℓ r x v ⊆ A)).card : ℝ) < m := by
        exact_mod_cast lt_of_le_of_lt hle hU
      linarith
    · refine mem_union_right _ (mem_image.mpr ⟨Aᶜ, mem_filter.mpr ⟨mem_univ _, ?_⟩, compl_compl A⟩)
      have hle : (L.filter (fun v => P.gam ℓ r x v ⊆ Aᶜ)).card ≤ (P.sideV ℓ r A x).card :=
        card_le_card (fun v hv => mem_sideV_of_gam_subset (mem_filter.mp hv).2)
      have : ((L.filter (fun v => P.gam ℓ r x v ⊆ Aᶜ)).card : ℝ) < m := by
        exact_mod_cast lt_of_le_of_lt hle hV
      linarith
  have hcard : ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) ≤
      2 * Bad.card := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le (s := Bad) (f := compl)) _))
    have : ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) ≤
        Bad.card + Bad.card := by exact_mod_cast this
    linarith
  have hBpos : (0 : ℝ) ≤ Bad.card := by positivity
  have h4 : (4 : ℝ) ^ (d + 3) = 4 * 4 ^ (d + 2) := by rw [pow_succ]; ring
  calc ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) * n
      ≤ (2 * Bad.card) * (2 * L.card) := by
        apply mul_le_mul hcard hLn (by positivity) (by positivity)
    _ = 4 * (Bad.card * L.card) := by ring
    _ ≤ 4 * (2 ^ (r + n) * 4 ^ (d + 2) * ((d * ℓ + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [hBad] using hcheb
    _ = 2 ^ (r + n) * 4 ^ (d + 3) * (d * ℓ + 1) := by rw [h4]; push_cast; ring

/-- **Coverage lemma.** Some colouring is good for all but a `4^(d+3) (d ℓ + 1) / n` fraction of
the inputs. -/
theorem exists_good_colouring [Fintype D] (hℓ : 0 < ℓ) (hn : 0 < n) {d m : ℕ}
    (h2 : 2 * (r * ℓ) ≤ (d + 1) * n) (hm : m * 2 ^ (d + 3) ≤ n) :
    ∃ A : Finset (Fin r ⊕ Fin n),
      (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n) * (Fintype.card D : ℝ) ^ n ≤
        ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) := by
  classical
  set η : ℝ := 4 ^ (d + 3) * (d * ℓ + 1) / n
  set N : ℝ := 2 ^ (r + n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcardA : ((univ : Finset (Finset (Fin r ⊕ Fin n))).card : ℝ) = N := by
    rw [card_univ, Fintype.card_finset]
    simp [N]
  have hper : ∀ x : Fin n → D, N * (1 - η) ≤
      ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => P.IsGood ℓ r m A x)).card : ℝ) := by
    intro x
    have hb := card_not_good_mul_le hℓ h2 hm (P := P) x
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin r ⊕ Fin n))))
      (fun A => P.IsGood ℓ r m A x)
    have hsplitR : ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => P.IsGood ℓ r m A x)).card : ℝ) +
        ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) = N := by
      rw [← hcardA]
      exact_mod_cast hsplit
    have hbad : ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => ¬ P.IsGood ℓ r m A x)).card : ℝ) ≤
        N * η := by
      rw [show N * η = 2 ^ (r + n) * 4 ^ (d + 3) * (d * ℓ + 1) / n by simp only [N, η]; ring]
      rw [le_div_iff₀ hnR]
      exact hb
    nlinarith
  have hswap : ∑ A : Finset (Fin r ⊕ Fin n), ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) =
      ∑ x : Fin n → D, ((univ.filter (fun A : Finset (Fin r ⊕ Fin n) => P.IsGood ℓ r m A x)).card : ℝ) := by
    simp_rw [card_filter]
    push_cast
    exact sum_comm
  have htot : ∑ _A : Finset (Fin r ⊕ Fin n), (1 - η) * (Fintype.card D : ℝ) ^ n ≤
      ∑ A : Finset (Fin r ⊕ Fin n), ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) := by
    rw [hswap, sum_const, nsmul_eq_mul, hcardA]
    calc N * ((1 - η) * (Fintype.card D : ℝ) ^ n) = ∑ _x : Fin n → D, N * (1 - η) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := sum_le_sum (fun x _ => hper x)
  obtain ⟨A, -, hA⟩ := exists_le_of_sum_le univ_nonempty htot
  exact ⟨A, hA⟩

end QBP

end Coverage

section Classes

variable {n : ℕ} {D : Type*} {St : Type*}

namespace QBP

variable {P : QBP n D St} {ℓ r : ℕ}

/-- The two sides and the background partition the variables. -/
theorem card_sides_add (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D) :
    (P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card + (P.bgSet ℓ r A x).card = n := by
  have hbg : P.bgSet ℓ r A x = univ \ (P.sideU ℓ r A x ∪ P.sideV ℓ r A x) := by
    ext i
    simp [mem_bgSet, not_or]
  have hle : (P.sideU ℓ r A x ∪ P.sideV ℓ r A x).card ≤ n := by
    simpa using card_le_univ (P.sideU ℓ r A x ∪ P.sideV ℓ r A x)
  rw [card_union_of_disjoint (disjoint_sideU_sideV A x)] at hle
  rw [hbg, card_univ_sdiff, card_union_of_disjoint (disjoint_sideU_sideV A x), Fintype.card_fin]
  omega

/-- **Few inputs lie in sparse classes.** The inputs whose class has density below `τ` inside its
slice number at most `|St|^(r+1) 4^n τ |D|^n`: a class is determined by its trace, its two read
sets and its background values, and the slices with fixed trace and read sets are disjoint. -/
theorem card_small_classes_le [Fintype D] [DecidableEq D] [Fintype St] [DecidableEq St]
    (A : Finset (Fin r ⊕ Fin n)) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
        τ * (Fintype.card D : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card))).card : ℝ) ≤
      (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * (τ * (Fintype.card D : ℝ) ^ n) := by
  classical
  set q : ℝ := (Fintype.card D : ℝ) with hq
  set Sm := univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
    τ * q ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card)) with hSm
  set key3 : (Fin n → D) → (Fin (r + 1) → St) × Finset (Fin n) × Finset (Fin n) :=
    fun x => (P.trace ℓ r x, P.readsIn ℓ r A x, P.readsOut ℓ r A x) with hkey3
  have hfib : Sm.card = ∑ k : (Fin (r + 1) → St) × Finset (Fin n) × Finset (Fin n),
      (Sm.filter (fun x => key3 x = k)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_coe.mpr (mem_univ _))
  have hk : ∀ k, ((Sm.filter (fun x => key3 x = k)).card : ℝ) ≤ τ * q ^ n := by
    intro k
    rcases (Sm.filter (fun x => key3 x = k)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he, card_empty, Nat.cast_zero]
      positivity
    set F := Sm.filter (fun x => key3 x = k) with hF
    have hsame : ∀ x ∈ F, P.readsIn ℓ r A x = P.readsIn ℓ r A x0 ∧
        P.readsOut ℓ r A x = P.readsOut ℓ r A x0 ∧ P.trace ℓ r x = P.trace ℓ r x0 := by
      intro x hx
      have := (mem_filter.mp hx).2.trans (mem_filter.mp hx0).2.symm
      simp only [hkey3, Prod.mk.injEq] at this
      exact ⟨this.2.1, this.2.2, this.1⟩
    set bg0 := P.bgSet ℓ r A x0 with hbg0
    set mask : (Fin n → D) → (Fin n → Option D) :=
      fun x i => if i ∈ bg0 then some (x i) else none with hmask
    set Z : Finset (Fin n → Option D) :=
      Fintype.piFinset (fun i => if i ∈ bg0 then univ.image some else {none}) with hZdef
    have hZ : (Z.card : ℝ) = q ^ bg0.card := by
      have hc : ∀ i, (if i ∈ bg0 then univ.image some else {none} : Finset (Option D)).card =
          if i ∈ bg0 then Fintype.card D else 1 := by
        intro i
        split_ifs
        · rw [card_image_of_injective _ (Option.some_injective D), card_univ]
        · rfl
      rw [hZdef, Fintype.card_piFinset]
      simp_rw [hc]
      rw [prod_ite_mem, univ_inter, prod_const]
      push_cast
      rfl
    have hFZ : F.card = ∑ z ∈ Z, (F.filter (fun x => mask x = z)).card := by
      refine card_eq_sum_card_fiberwise (fun x _ => ?_)
      rw [mem_coe, hZdef, Fintype.mem_piFinset]
      intro i
      simp only [hmask]
      split_ifs <;> simp
    have hpiece : ∀ z ∈ Z, ((F.filter (fun x => mask x = z)).card : ℝ) ≤
        τ * q ^ ((P.sideU ℓ r A x0).card + (P.sideV ℓ r A x0).card) := by
      intro z _
      rcases (F.filter (fun x => mask x = z)).eq_empty_or_nonempty with he | ⟨x1, hx1⟩
      · rw [he, card_empty, Nat.cast_zero]
        positivity
      have hx1F := (mem_filter.mp hx1).1
      have hx1Sm := (mem_filter.mp hx1F).1
      obtain ⟨a1, a2, a3⟩ := hsame x1 hx1F
      have hsub : F.filter (fun x => mask x = z) ⊆ P.cls ℓ r A x1 := by
        intro x hx
        obtain ⟨b1, b2, b3⟩ := hsame x (mem_filter.mp hx).1
        rw [mem_cls_iff]
        simp only [classKey, Prod.mk.injEq]
        refine ⟨b3.trans a3.symm, b1.trans a1.symm, b2.trans a2.symm, ?_⟩
        rw [bgSet_eq_of_reads b1 b2, bgSet_eq_of_reads a1 a2]
        exact ((mem_filter.mp hx).2).trans ((mem_filter.mp hx1).2).symm
      have hsm := (mem_filter.mp hx1Sm).2
      rw [sideU_eq_of_reads a2, sideV_eq_of_reads a1] at hsm
      calc ((F.filter (fun x => mask x = z)).card : ℝ) ≤ ((P.cls ℓ r A x1).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ _ := hsm.le
    have hsides := card_sides_add (P := P) (ℓ := ℓ) (r := r) A x0
    calc ((Sm.filter (fun x => key3 x = k)).card : ℝ) = (F.card : ℝ) := rfl
      _ = ∑ z ∈ Z, ((F.filter (fun x => mask x = z)).card : ℝ) := by rw [hFZ]; push_cast; rfl
      _ ≤ ∑ _z ∈ Z, τ * q ^ ((P.sideU ℓ r A x0).card + (P.sideV ℓ r A x0).card) :=
          sum_le_sum hpiece
      _ = τ * q ^ ((P.sideU ℓ r A x0).card + (P.sideV ℓ r A x0).card + bg0.card) := by
          rw [sum_const, nsmul_eq_mul, hZ, pow_add]
          ring
      _ = τ * q ^ n := by rw [hsides]
  have hnk : ((univ : Finset ((Fin (r + 1) → St) × Finset (Fin n) × Finset (Fin n))).card : ℝ) =
      (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  calc (Sm.card : ℝ) = ∑ k, ((Sm.filter (fun x => key3 x = k)).card : ℝ) := by
        rw [hfib]
        push_cast
        rfl
    _ ≤ ∑ _k : (Fin (r + 1) → St) × Finset (Fin n) × Finset (Fin n), τ * q ^ n :=
        sum_le_sum (fun k _ => hk k)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hnk]

/-- **Averaging over classes.** If `S` is a union of classes, then summing over `S` the fraction
of each class satisfying `p` gives the number of elements of `S` satisfying `p`. -/
theorem sum_cls_frac [Fintype D] [DecidableEq D] [DecidableEq St] (A : Finset (Fin r ⊕ Fin n))
    (S : Finset (Fin n → D)) (hS : ∀ x ∈ S, ∀ y ∈ P.cls ℓ r A x, y ∈ S)
    (p : (Fin n → D) → Prop) [DecidablePred p] :
    ∑ x ∈ S, (((P.cls ℓ r A x).filter p).card : ℝ) / (P.cls ℓ r A x).card = (S.filter p).card := by
  classical
  set k := P.classKey ℓ r A with hk
  rw [← sum_fiberwise_of_maps_to (g := k) (t := S.image k) (fun x hx => mem_image_of_mem k hx)]
  have hcard : (S.filter p).card = ∑ b ∈ S.image k, ((S.filter p).filter (fun x => k x = b)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem k (mem_filter.mp hx).1)
  rw [hcard]
  push_cast
  refine sum_congr rfl (fun b hb => ?_)
  obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hb
  have hfib : S.filter (fun x => k x = k x0) = P.cls ℓ r A x0 := by
    ext y
    constructor
    · intro hy
      exact mem_cls_iff.mpr (mem_filter.mp hy).2
    · intro hy
      exact mem_filter.mpr ⟨hS x0 hx0 y hy, mem_cls_iff.mp hy⟩
  have hfibp : (S.filter p).filter (fun x => k x = k x0) = (P.cls ℓ r A x0).filter p := by
    rw [← hfib]
    ext y
    simp only [mem_filter]
    tauto
  rw [hfibp]
  have hterm : ∀ x ∈ S.filter (fun x => k x = k x0),
      (((P.cls ℓ r A x).filter p).card : ℝ) / (P.cls ℓ r A x).card =
        (((P.cls ℓ r A x0).filter p).card : ℝ) / (P.cls ℓ r A x0).card := by
    intro x hx
    rw [cls_eq_of_mem (mem_cls_iff.mpr (mem_filter.mp hx).2)]
  rw [sum_congr rfl hterm, sum_const, hfib, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (P.cls ℓ r A x0).card := by
    exact_mod_cast card_pos.mpr ⟨x0, mem_cls_self A x0⟩
  field_simp

end QBP

/-- **BSSV03 / Ajtai embedded-rectangle decomposition.** Let `P` be a `D`-ary branching program
run for `r ℓ` steps with `2 r ℓ ≤ (d + 1) n` (so `T / n ≤ (d + 1) / 2`) and let
`m 2^(d+3) ≤ n`. Then there is a colouring `A` such that

1. all but a `4^(d+3) (d ℓ + 1) / n` fraction of the inputs have both sides of size `≥ m`;
2. every class is an embedded rectangle (with background its representative);
3. the output of `P` is constant on every class;
4. for every `τ ≥ 0`, classes of density below `τ` cover at most `|St|^(r+1) 4^n τ |D|^n`
   inputs. -/
theorem bssv03_bp_embedded_rect_decomp [Fintype D] [DecidableEq D] [Fintype St] [DecidableEq St]
    (P : QBP n D St) {ℓ r d m : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n) (h2 : 2 * (r * ℓ) ≤ (d + 1) * n)
    (hm : m * 2 ^ (d + 3) ≤ n) :
    ∃ A : Finset (Fin r ⊕ Fin n),
      (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n) * (Fintype.card D : ℝ) ^ n ≤
        ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) ∧
      (∀ x, IsEmbeddedRect (P.sideU ℓ r A x) (P.sideV ℓ r A x) x (P.cls ℓ r A x)) ∧
      (∀ x, ∀ y ∈ P.cls ℓ r A x, P.eval (r * ℓ) y = P.eval (r * ℓ) x) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        ((univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
          τ * (Fintype.card D : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card))).card : ℝ)
          ≤ (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * (τ * (Fintype.card D : ℝ) ^ n)) := by
  obtain ⟨A, hA⟩ := P.exists_good_colouring hℓ hn h2 hm
  exact ⟨A, hA, fun x => QBP.cls_isEmbeddedRect hℓ A x, fun x y hy => QBP.eval_eq_of_mem_cls hy,
    fun τ hτ => QBP.card_small_classes_le A hτ⟩

/-- **Large nearly monochromatic embedded rectangle.** If, in the situation of
`bssv03_bp_embedded_rect_decomp`, the program errs on at most `ε |D|^n` inputs with respect to
`f`, and `c = 1 - 4^(d+3) (d ℓ + 1) / n - |St|^(r+1) 4^n τ > 0`, then some class is an
`(m, τ)`-embedded rectangle on which the program is constant and on which the fraction of errors
is at most `ε / c`. -/
theorem bssv03_large_nearly_mono_rect [Fintype D] [Nonempty D] [DecidableEq D] [Fintype St]
    [DecidableEq St]
    (P : QBP n D St) {ℓ r d m : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n) (h2 : 2 * (r * ℓ) ≤ (d + 1) * n)
    (hm : m * 2 ^ (d + 3) ≤ n) (f : (Fin n → D) → Bool) {ε τ : ℝ} (hτ : 0 ≤ τ)
    (herr : ((univ.filter (fun x => P.eval (r * ℓ) x ≠ f x)).card : ℝ) ≤
      ε * (Fintype.card D : ℝ) ^ n)
    (hc : 0 < 1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) :
    ∃ (A : Finset (Fin r ⊕ Fin n)) (x : Fin n → D),
      IsMPEmbeddedRect m τ (P.sideU ℓ r A x) (P.sideV ℓ r A x) x (P.cls ℓ r A x) ∧
      (∀ y ∈ P.cls ℓ r A x, P.eval (r * ℓ) y = P.eval (r * ℓ) x) ∧
      ((((P.cls ℓ r A x).filter (fun y => P.eval (r * ℓ) y ≠ f y)).card : ℝ) ≤
        ε / (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) *
          (P.cls ℓ r A x).card) := by
  classical
  obtain ⟨A, hgood, hrect, hconst, hsmall⟩ := bssv03_bp_embedded_rect_decomp P hℓ hn h2 hm
  set q : ℝ := (Fintype.card D : ℝ)
  set c : ℝ := 1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ
  set Big := fun x : Fin n → D => τ * q ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card) ≤
    ((P.cls ℓ r A x).card : ℝ)
  set S := univ.filter (fun x => P.IsGood ℓ r m A x ∧ Big x) with hS
  have hSclosed : ∀ x ∈ S, ∀ y ∈ P.cls ℓ r A x, y ∈ S := by
    intro x hx y hy
    obtain ⟨hU, hV, -⟩ := QBP.sides_eq_of_mem_cls hy
    have hcl := QBP.cls_eq_of_mem hy
    rw [hS, mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    simp only [QBP.IsGood, Big] at hx ⊢
    rw [hU, hV, hcl]
    exact hx.2
  have hScard : c * q ^ n ≤ (S.card : ℝ) := by
    have h1 := hsmall τ hτ
    have hsub : univ.filter (fun x => P.IsGood ℓ r m A x) ⊆ S ∪ univ.filter (fun x =>
        ((P.cls ℓ r A x).card : ℝ) <
          τ * q ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card)) := by
      intro x hx
      by_cases hb : Big x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, hb⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hb⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    have h3R : ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) ≤ S.card +
        ((univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
          τ * q ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card))).card : ℝ) := by
      exact_mod_cast h3
    have : c * q ^ n = (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n) * q ^ n -
        (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * (τ * q ^ n) := by simp only [c]; ring
    linarith
  have hqpos : (0 : ℝ) < q ^ n := by
    have : (0 : ℝ) < q := by
      simp only [q]
      exact_mod_cast Fintype.card_pos
    positivity
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hc hqpos) hScard
  by_contra hcon
  push Not at hcon
  have hall : ∀ x ∈ S, ε / c < (((P.cls ℓ r A x).filter (fun y => P.eval (r * ℓ) y ≠ f y)).card : ℝ) /
      (P.cls ℓ r A x).card := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hpos : (0 : ℝ) < (P.cls ℓ r A x).card := by
      exact_mod_cast card_pos.mpr ⟨x, QBP.mem_cls_self A x⟩
    have hmp : IsMPEmbeddedRect m τ (P.sideU ℓ r A x) (P.sideV ℓ r A x) x (P.cls ℓ r A x) :=
      ⟨hrect x, hx'.2.1.1, hx'.2.1.2, hx'.2.2⟩
    have := hcon A x hmp (hconst x)
    rw [lt_div_iff₀ hpos]
    exact this
  have hsum := QBP.sum_cls_frac A S hSclosed (fun y => P.eval (r * ℓ) y ≠ f y)
  have hlow : (S.card : ℝ) * (ε / c) < ∑ x ∈ S,
      (((P.cls ℓ r A x).filter (fun y => P.eval (r * ℓ) y ≠ f y)).card : ℝ) / (P.cls ℓ r A x).card := by
    have hne : S.Nonempty := card_pos.mp (by exact_mod_cast hSpos)
    calc (S.card : ℝ) * (ε / c) = ∑ _x ∈ S, ε / c := by rw [sum_const, nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty hne hall
  rw [hsum] at hlow
  have hfilt : ((S.filter (fun y => P.eval (r * ℓ) y ≠ f y)).card : ℝ) ≤ ε * q ^ n := by
    refine le_trans ?_ herr
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ S))
  have hε : 0 ≤ ε := by
    have : (0 : ℝ) ≤ ((univ.filter (fun x => P.eval (r * ℓ) x ≠ f x)).card : ℝ) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have : (S.card : ℝ) * (ε / c) ≥ ε * q ^ n := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ hc]
    nlinarith
  linarith

end Classes




end PNP.BSSV03
