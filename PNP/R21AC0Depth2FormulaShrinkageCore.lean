/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.R21DecisionListShrinkageTheorem

/-!
# `AC⁰` Depth-2 Formula Shrinkage & Gate-to-Leaf Bridge Core (Rossman 2021)

This module formalizes Section 4 (`Definition 15`, `Corollary 16`, and `Lemma 17`) of Benjamin
Rossman, *Shrinkage of Decision Lists and DNF Formulas*, ITCS 2021, LIPIcs Vol. 185, pp.
70:1–70:14 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.70`). Composition (`Corollary 18` and
`Corollary 19`) lives in `PNP.R21AC0FormulaShrinkageTheorem`.

## Main Results & Audited Repairs (`[R21-E5]`, `[R21-E8]`)

1. **Unbounded-Fan-In Alternating `AC⁰` Formulas (`Section 1`, Definition 15):**
   - `R21AC0Formula n` models unbounded fan-in `AND`/`OR` trees with literal leaves (fan-in zero
     gates compute constants `0`/`1` with `depth = 0`, `leafSize = 0`, and `gate1Count = 0`).
   - Defines semantic minimal leaf-size `ac0LeafSizeDepth` (`L_d`) / `ac0LeafSize` (`L`),
     alternating depth-1 gate-count `ac0Gate1SizeDepth` (`F_d`) / `ac0Gate1Size` (`F`), and
     general depth-1 gate-count `ac0Gate1SizeGeneral` (`F_gen`), proving `L = minLeafSize`,
     `F_d ≤ L_d`, `F_gen ≤ F ≤ L`, and exact depth-2 equality
     `F_2(f) = min (dnfSize f) (cnfSize f)`.
   - Provides `r21_nonalternating_f2_counterexample` (`[R21-E8]`) on
     `f = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ x₄ ∨ x₅` (`min(DNF, CNF) = 4 > 3`), explaining why
     `F_2 = min{DNF, CNF}` requires alternating/merged `AC⁰` formulas.
2. **Depth-2 Gate-Count Shrinkage (`Section 2`, Corollary 16):**
   - `rossman21_corollary16_f2`: `𝔼[F_2(f ↾ R_p) + 1] ≤ (F_2(f) + 1)^{γ(p)}` unconditionally for
     all Boolean functions `f` and `p ∈ [0, 1]`.
3. **Exact Clause Expectation `[R21-E5]` and Lemma 17 (`Section 3`):**
   - `clauseAliveLits_expect`: `𝔼_{ρ ~ R_p}[L(AND_k ↾ ρ)] = k p ((1 + p) / 2)^{k - 1}` for
     `k ≥ 1`, paired with the `[R21-E5]` refutation `1/4 ≠ 3/4` at `k = 2, p = 1/2` and the sharp
     bound `(k / 2) (3 / 4)^{k - 1} ≤ 27 / 32 < 1`.
   - `rossman21_lemma17`: `𝔼[L_d(f ↾ R_{1/2})] ≤ F_d(f)` (`d ≥ 2`) and
     `𝔼[L(f ↾ R_{1/2})] ≤ F(f)`, together with `rossman21_lemma17_general` (`≤ F_gen(f)`).
-/

set_option autoImplicit false

namespace PNP.R21AC0Depth2FormulaShrinkageCore

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.R21DecisionListUsefulIndicesCore
open PNP.R21DecisionListShrinkageTheorem

/-! ## Section 1: Unbounded-Fan-In Alternating `AC⁰` Formulas, `L = L*`, and `F_2 = min(DNF, CNF)` -/

/-- An unbounded fan-in `AC⁰` Boolean formula over `n` variables.
- `lit i pos` denotes literal `x_i` (`pos = true`) or `¬x_i` (`pos = false`).
- `gate isOr cs` denotes an unbounded fan-in disjunction (`isOr = true`) or conjunction
  (`isOr = false`); `gate true []` evaluates to `false` (`0`) and `gate false []` to `true` (`1`). -/
inductive R21AC0Formula (n : Nat) : Type where
  -- A single literal leaf `x_i` or `¬x_i`.
  | lit (i : Fin n) (pos : Bool) : R21AC0Formula n
  -- An unbounded fan-in `OR` (`isOr = true`) or `AND` (`isOr = false`) gate.
  | gate (isOr : Bool) (children : List (R21AC0Formula n)) : R21AC0Formula n
  deriving Repr

/-- Custom structural induction principle over `R21AC0Formula n`. -/
theorem R21AC0Formula.recOnList {n : Nat} {P : R21AC0Formula n → Prop}
    (hlit : ∀ i pos, P (.lit i pos))
    (hgate : ∀ isOr cs, (∀ c ∈ cs, P c) → P (.gate isOr cs)) :
    ∀ φ : R21AC0Formula n, P φ
  | .lit i pos => hlit i pos
  | .gate isOr cs => hgate isOr cs fun c hc => by
      have : sizeOf c < sizeOf (R21AC0Formula.gate isOr cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [R21AC0Formula.gate.sizeOf_spec]
        omega
      exact R21AC0Formula.recOnList hlit hgate c
termination_by φ => sizeOf φ

mutual
  /-- Evaluate an `R21AC0Formula n` on assignment `x : Fin n → Bool`. -/
  def R21AC0Formula.eval {n : Nat} : R21AC0Formula n → (Fin n → Bool) → Bool
    | .lit i pos, x => if pos then x i else !x i
    | .gate true cs, x => R21AC0Formula.evalAny cs x
    | .gate false cs, x => R21AC0Formula.evalAll cs x

  /-- Evaluate a disjunction over a list of `R21AC0Formula n` children. -/
  def R21AC0Formula.evalAny {n : Nat} : List (R21AC0Formula n) → (Fin n → Bool) → Bool
    | [], _ => false
    | c :: cs, x => c.eval x || R21AC0Formula.evalAny cs x

  /-- Evaluate a conjunction over a list of `R21AC0Formula n` children. -/
  def R21AC0Formula.evalAll {n : Nat} : List (R21AC0Formula n) → (Fin n → Bool) → Bool
    | [], _ => true
    | c :: cs, x => c.eval x && R21AC0Formula.evalAll cs x
end

/-- Evaluation of a literal leaf `.lit i pos`. -/
@[simp] theorem R21AC0Formula.eval_lit {n : Nat} (i : Fin n) (pos : Bool) (x : Fin n → Bool) :
    (R21AC0Formula.lit i pos).eval x = if pos then x i else !x i := by
  rw [R21AC0Formula.eval]

/-- Evaluation of a disjunction gate `.gate true cs`. -/
@[simp] theorem R21AC0Formula.eval_gate_true {n : Nat} (cs : List (R21AC0Formula n))
    (x : Fin n → Bool) :
    (R21AC0Formula.gate true cs).eval x = R21AC0Formula.evalAny cs x := by
  rw [R21AC0Formula.eval]

/-- Evaluation of a conjunction gate `.gate false cs`. -/
@[simp] theorem R21AC0Formula.eval_gate_false {n : Nat} (cs : List (R21AC0Formula n))
    (x : Fin n → Bool) :
    (R21AC0Formula.gate false cs).eval x = R21AC0Formula.evalAll cs x := by
  rw [R21AC0Formula.eval]

/-- Empty disjunction evaluates to `false`. -/
@[simp] theorem R21AC0Formula.evalAny_nil {n : Nat} (x : Fin n → Bool) :
    R21AC0Formula.evalAny (n := n) [] x = false := by
  rw [R21AC0Formula.evalAny]

/-- Cons step for disjunction evaluation `evalAny`. -/
@[simp] theorem R21AC0Formula.evalAny_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAny (c :: cs) x = (c.eval x || R21AC0Formula.evalAny cs x) := by
  rw [R21AC0Formula.evalAny]

/-- Empty conjunction evaluates to `true`. -/
@[simp] theorem R21AC0Formula.evalAll_nil {n : Nat} (x : Fin n → Bool) :
    R21AC0Formula.evalAll (n := n) [] x = true := by
  rw [R21AC0Formula.evalAll]

/-- Cons step for conjunction evaluation `evalAll`. -/
@[simp] theorem R21AC0Formula.evalAll_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAll (c :: cs) x = (c.eval x && R21AC0Formula.evalAll cs x) := by
  rw [R21AC0Formula.evalAll]

/-- `evalAny` equals `List.any`. -/
theorem R21AC0Formula.evalAny_eq_any {n : Nat} (cs : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAny cs x = cs.any (fun c => c.eval x) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- `evalAll` equals `List.all`. -/
theorem R21AC0Formula.evalAll_eq_all {n : Nat} (cs : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAll cs x = cs.all (fun c => c.eval x) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- `evalAny` distributes over list append. -/
theorem R21AC0Formula.evalAny_append {n : Nat} (a b : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAny (a ++ b) x =
      (R21AC0Formula.evalAny a x || R21AC0Formula.evalAny b x) := by
  induction a with
  | nil => simp [R21AC0Formula.evalAny]
  | cons c t ih => simp [R21AC0Formula.evalAny, ih, Bool.or_assoc]

/-- `evalAll` distributes over list append. -/
theorem R21AC0Formula.evalAll_append {n : Nat} (a b : List (R21AC0Formula n)) (x : Fin n → Bool) :
    R21AC0Formula.evalAll (a ++ b) x =
      (R21AC0Formula.evalAll a x && R21AC0Formula.evalAll b x) := by
  induction a with
  | nil => simp [R21AC0Formula.evalAll]
  | cons c t ih => simp [R21AC0Formula.evalAll, ih, Bool.and_assoc]

mutual
  /-- Leaf size `L(φ)` (number of literal leaves; fan-in zero gates have size `0`). -/
  def R21AC0Formula.leafSize {n : Nat} : R21AC0Formula n → Nat
    | .lit _ _ => 1
    | .gate _ cs => R21AC0Formula.leafSizeList cs

  /-- Sum of `leafSize` across a list of child formulas. -/
  def R21AC0Formula.leafSizeList {n : Nat} : List (R21AC0Formula n) → Nat
    | [] => 0
    | c :: cs => c.leafSize + R21AC0Formula.leafSizeList cs
end

/-- A literal leaf has `leafSize = 1`. -/
@[simp] theorem R21AC0Formula.leafSize_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).leafSize = 1 := by
  rw [R21AC0Formula.leafSize]

/-- Leaf size of a gate equals `leafSizeList` of its children. -/
@[simp] theorem R21AC0Formula.leafSize_gate {n : Nat} (isOr : Bool)
    (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate isOr cs).leafSize = R21AC0Formula.leafSizeList cs := by
  rw [R21AC0Formula.leafSize]

/-- Empty child list has `leafSizeList = 0`. -/
@[simp] theorem R21AC0Formula.leafSizeList_nil {n : Nat} :
    R21AC0Formula.leafSizeList (n := n) [] = 0 := by
  rw [R21AC0Formula.leafSizeList]

/-- Cons step for `leafSizeList`. -/
@[simp] theorem R21AC0Formula.leafSizeList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.leafSizeList (c :: cs) = c.leafSize + R21AC0Formula.leafSizeList cs := by
  rw [R21AC0Formula.leafSizeList]

/-- `leafSizeList` is additive over list append. -/
theorem R21AC0Formula.leafSizeList_append {n : Nat} (a b : List (R21AC0Formula n)) :
    R21AC0Formula.leafSizeList (a ++ b) =
      R21AC0Formula.leafSizeList a + R21AC0Formula.leafSizeList b := by
  induction a with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_assoc]

/-- `leafSizeList` is the sum of mapped `leafSize` values. -/
theorem R21AC0Formula.leafSizeList_eq_sum {n : Nat} (cs : List (R21AC0Formula n)) :
    R21AC0Formula.leafSizeList cs = (cs.map R21AC0Formula.leafSize).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

mutual
  /-- Gate depth of an `AC⁰` formula (`lit` and fan-in-0 constant gates have depth `0`). -/
  def R21AC0Formula.depth {n : Nat} : R21AC0Formula n → Nat
    | .lit _ _ => 0
    | .gate _ [] => 0
    | .gate _ (c :: cs) => 1 + max c.depth (R21AC0Formula.depthList cs)

  /-- Maximum depth over a list of child formulas. -/
  def R21AC0Formula.depthList {n : Nat} : List (R21AC0Formula n) → Nat
    | [] => 0
    | c :: cs => max c.depth (R21AC0Formula.depthList cs)
end

/-- A literal leaf has depth `0`. -/
@[simp] theorem R21AC0Formula.depth_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).depth = 0 := by
  rw [R21AC0Formula.depth]

/-- An empty constant gate `.gate isOr []` has depth `0`. -/
@[simp] theorem R21AC0Formula.depth_gate_nil {n : Nat} (isOr : Bool) :
    (R21AC0Formula.gate (n := n) isOr []).depth = 0 := by
  rw [R21AC0Formula.depth]

/-- Depth of a nonempty gate `.gate isOr (c :: cs)`. -/
@[simp] theorem R21AC0Formula.depth_gate_cons {n : Nat} (isOr : Bool)
    (c : R21AC0Formula n) (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate isOr (c :: cs)).depth = 1 + max c.depth (R21AC0Formula.depthList cs) := by
  rw [R21AC0Formula.depth]

/-- Empty child list has `depthList = 0`. -/
@[simp] theorem R21AC0Formula.depthList_nil {n : Nat} :
    R21AC0Formula.depthList (n := n) [] = 0 := by
  rw [R21AC0Formula.depthList]

/-- Cons step for `depthList`. -/
@[simp] theorem R21AC0Formula.depthList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.depthList (c :: cs) = max c.depth (R21AC0Formula.depthList cs) := by
  rw [R21AC0Formula.depthList]

/-- `c ∈ cs` implies `c.depth ≤ depthList cs`. -/
theorem R21AC0Formula.depth_le_depthList {n : Nat} {c : R21AC0Formula n}
    {cs : List (R21AC0Formula n)} (hc : c ∈ cs) : c.depth ≤ R21AC0Formula.depthList cs := by
  induction cs with
  | nil => cases hc
  | cons a t ih =>
      simp only [R21AC0Formula.depthList]
      rcases List.mem_cons.mp hc with rfl | ht
      · exact Nat.le_max_left _ _
      · exact (ih ht).trans (Nat.le_max_right _ _)

/-- For a nonempty child list, `depthList cs + 1 ≤ depth (.gate isOr cs)`. -/
theorem R21AC0Formula.depthList_add_one_le {n : Nat} (isOr : Bool) {cs : List (R21AC0Formula n)}
    (hne : cs ≠ []) : R21AC0Formula.depthList cs + 1 ≤ (R21AC0Formula.gate isOr cs).depth := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c t => simp [Nat.add_comm]

/-- Upper bound `depthList cs ≤ d` when all children satisfy `c.depth ≤ d`. -/
theorem R21AC0Formula.depthList_le {n : Nat} {cs : List (R21AC0Formula n)} {d : Nat}
    (h : ∀ c ∈ cs, c.depth ≤ d) : R21AC0Formula.depthList cs ≤ d := by
  induction cs with
  | nil => exact Nat.zero_le d
  | cons a t ih =>
      simp only [R21AC0Formula.depthList]
      exact max_le (h a List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Depth bound for `.gate isOr cs` from uniform child depth bounds. -/
theorem R21AC0Formula.depth_gate_le {n : Nat} (isOr : Bool) {cs : List (R21AC0Formula n)} {d : Nat}
    (h : ∀ c ∈ cs, c.depth ≤ d) : (R21AC0Formula.gate isOr cs).depth ≤ d + 1 := by
  cases cs with
  | nil => simp [R21AC0Formula.depth]
  | cons a t =>
      simp only [R21AC0Formula.depth]
      have ha := h a List.mem_cons_self
      have ht := R21AC0Formula.depthList_le fun c hc => h c (List.mem_cons_of_mem _ hc)
      omega

/-- Check whether a formula node is a `.lit`. -/
def R21AC0Formula.isLit {n : Nat} : R21AC0Formula n → Bool
  | .lit _ _ => true
  | .gate _ _ => false

/-- Check whether all children of a gate are literals. -/
def R21AC0Formula.allLits {n : Nat} (cs : List (R21AC0Formula n)) : Bool :=
  cs.all R21AC0Formula.isLit

/-- If `allLits cs = true`, then every `c ∈ cs` is a `.lit`. -/
theorem R21AC0Formula.eq_lit_of_mem_allLits {n : Nat} {cs : List (R21AC0Formula n)}
    (hall : R21AC0Formula.allLits cs = true) {c : R21AC0Formula n} (hc : c ∈ cs) :
    ∃ i pos, c = .lit i pos := by
  have hc' := List.all_eq_true.mp hall c hc
  cases c with
  | lit i pos => exact ⟨i, pos, rfl⟩
  | gate _ _ => simp [R21AC0Formula.isLit] at hc'

mutual
  /-- Number of depth-1 gates in an `AC⁰` formula (`0` on empty constant gates, `1` on nonempty
  all-literal gates and bare literal inputs to higher gates). -/
  def R21AC0Formula.gate1Count {n : Nat} : R21AC0Formula n → Nat
    | .lit _ _ => 1
    | .gate _ [] => 0
    | .gate _ (c :: cs) =>
        if R21AC0Formula.allLits (c :: cs) then 1
        else c.gate1Count + R21AC0Formula.gate1CountList cs

  /-- Sum of `gate1Count` across a list of child formulas. -/
  def R21AC0Formula.gate1CountList {n : Nat} : List (R21AC0Formula n) → Nat
    | [] => 0
    | c :: cs => c.gate1Count + R21AC0Formula.gate1CountList cs
end

/-- A literal leaf contributes `gate1Count = 1`. -/
@[simp] theorem R21AC0Formula.gate1Count_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).gate1Count = 1 := by
  rw [R21AC0Formula.gate1Count]

/-- An empty constant gate has `gate1Count = 0`. -/
@[simp] theorem R21AC0Formula.gate1Count_gate_nil {n : Nat} (isOr : Bool) :
    (R21AC0Formula.gate (n := n) isOr []).gate1Count = 0 := by
  rw [R21AC0Formula.gate1Count]

/-- `gate1Count` on a nonempty gate `.gate isOr (c :: cs)`. -/
@[simp] theorem R21AC0Formula.gate1Count_gate_cons {n : Nat} (isOr : Bool)
    (c : R21AC0Formula n) (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate isOr (c :: cs)).gate1Count =
      if R21AC0Formula.allLits (c :: cs) then 1
      else c.gate1Count + R21AC0Formula.gate1CountList cs := by
  rw [R21AC0Formula.gate1Count]

/-- Empty child list has `gate1CountList = 0`. -/
@[simp] theorem R21AC0Formula.gate1CountList_nil {n : Nat} :
    R21AC0Formula.gate1CountList (n := n) [] = 0 := by
  rw [R21AC0Formula.gate1CountList]

/-- Cons step for `gate1CountList`. -/
@[simp] theorem R21AC0Formula.gate1CountList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.gate1CountList (c :: cs) = c.gate1Count + R21AC0Formula.gate1CountList cs := by
  rw [R21AC0Formula.gate1CountList]

/-- `gate1CountList` is additive over list append. -/
theorem R21AC0Formula.gate1CountList_append {n : Nat} (a b : List (R21AC0Formula n)) :
    R21AC0Formula.gate1CountList (a ++ b) =
      R21AC0Formula.gate1CountList a + R21AC0Formula.gate1CountList b := by
  induction a with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_assoc]

private theorem gate1CountList_le_leafSizeList {n : Nat} (l : List (R21AC0Formula n))
    (hl : ∀ a ∈ l, a.gate1Count ≤ a.leafSize) :
    R21AC0Formula.gate1CountList l ≤ R21AC0Formula.leafSizeList l := by
  induction l with
  | nil => simp
  | cons a as iha =>
      simp only [R21AC0Formula.gate1CountList_cons, R21AC0Formula.leafSizeList_cons]
      exact Nat.add_le_add (hl a List.mem_cons_self)
        (iha fun b hb => hl b (List.mem_cons_of_mem _ hb))

/-- Every `AC⁰` formula satisfies `gate1Count φ ≤ leafSize φ`. -/
theorem R21AC0Formula.gate1Count_le_leafSize {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.gate1Count ≤ φ.leafSize := by
  refine R21AC0Formula.recOnList (fun _ _ => le_rfl) fun isOr cs ih => ?_
  cases cs with
  | nil => simp
  | cons c t =>
      simp only [R21AC0Formula.gate1Count_gate_cons, R21AC0Formula.leafSize_gate,
        R21AC0Formula.leafSizeList_cons]
      by_cases hall : R21AC0Formula.allLits (c :: t) = true
      · simp only [hall, ↓reduceIte]
        have ⟨i, pos, hc⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall List.mem_cons_self
        subst hc
        simp
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_le_add (ih c List.mem_cons_self)
          (gate1CountList_le_leafSizeList t fun b hb => ih b (List.mem_cons_of_mem _ hb))

/-- Any `R21AC0Formula n` with `gate1Count = 0` computes a constant Boolean function. -/
theorem R21AC0Formula.eval_const_of_gate1Count_zero {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.gate1Count = 0 → ∃ b : Bool, ∀ x, φ.eval x = b := by
  refine R21AC0Formula.recOnList (fun i pos h => by simp at h) fun isOr cs ih h => ?_
  cases cs with
  | nil => exact ⟨!isOr, fun _ => by cases isOr <;> simp⟩
  | cons c t =>
      by_cases hall : R21AC0Formula.allLits (c :: t) = true
      · simp [hall] at h
      · simp only [R21AC0Formula.gate1Count_gate_cons, hall, Bool.false_eq_true, ↓reduceIte] at h
        have h12 := Nat.add_eq_zero_iff.mp h
        have hzeroList : ∀ l : List (R21AC0Formula n),
            R21AC0Formula.gate1CountList l = 0 → ∀ a ∈ l, a.gate1Count = 0 := by
          intro l hl a ha
          induction l with
          | nil => cases ha
          | cons u us ihu =>
              simp only [R21AC0Formula.gate1CountList_cons, Nat.add_eq_zero_iff] at hl
              rcases List.mem_cons.mp ha with rfl | hus
              · exact hl.1
              · exact ihu hl.2 hus
        have hlist : ∀ l : List (R21AC0Formula n),
            (∀ a ∈ l, ∃ b : Bool, ∀ x, a.eval x = b) →
            ∃ b : Bool, ∀ x, (R21AC0Formula.gate isOr l).eval x = b := by
          intro l hl
          induction l with
          | nil => exact ⟨!isOr, fun _ => by cases isOr <;> simp⟩
          | cons a as iha =>
              obtain ⟨ba, hba⟩ := hl a List.mem_cons_self
              obtain ⟨bas, hbas⟩ := iha fun z hz => hl z (List.mem_cons_of_mem _ hz)
              cases isOr
              · refine ⟨ba && bas, fun x => ?_⟩
                simp only [R21AC0Formula.eval_gate_false, R21AC0Formula.evalAll_cons, hba x]
                simpa [R21AC0Formula.eval_gate_false] using congrArg (ba && ·) (hbas x)
              · refine ⟨ba || bas, fun x => ?_⟩
                simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.evalAny_cons, hba x]
                simpa [R21AC0Formula.eval_gate_true] using congrArg (ba || ·) (hbas x)
        apply hlist (c :: t)
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ht
        · exact ih a List.mem_cons_self h12.1
        · exact ih a (List.mem_cons_of_mem _ ht) (hzeroList t h12.2 a ht)

mutual
  /-- Alternation predicate on `R21AC0Formula n`: no `.gate isOr cs` directly takes another
  `.gate isOr _` with the same polarity `isOr` as a child. -/
  def R21AC0Formula.isAlternating {n : Nat} : R21AC0Formula n → Bool
    | .lit _ _ => true
    | .gate isOr cs => R21AC0Formula.isAlternatingList isOr cs

  /-- Helper checking child alternation against parent polarity `parentIsOr`. -/
  def R21AC0Formula.isAlternatingList {n : Nat} (parentIsOr : Bool) :
      List (R21AC0Formula n) → Bool
    | [] => true
    | .lit _ _ :: cs => R21AC0Formula.isAlternatingList parentIsOr cs
    | .gate childIsOr gcs :: cs =>
        decide (childIsOr ≠ parentIsOr) &&
          R21AC0Formula.isAlternatingList childIsOr gcs &&
          R21AC0Formula.isAlternatingList parentIsOr cs
end

/-- Every literal leaf is alternating. -/
@[simp] theorem R21AC0Formula.isAlternating_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).isAlternating = true := by
  rw [R21AC0Formula.isAlternating]

/-- Gate alternation reduces to `isAlternatingList`. -/
@[simp] theorem R21AC0Formula.isAlternating_gate {n : Nat} (isOr : Bool)
    (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate isOr cs).isAlternating = R21AC0Formula.isAlternatingList isOr cs := by
  rw [R21AC0Formula.isAlternating]

/-- Empty child list satisfies `isAlternatingList`. -/
@[simp] theorem R21AC0Formula.isAlternatingList_nil {n : Nat} (parentIsOr : Bool) :
    R21AC0Formula.isAlternatingList (n := n) parentIsOr [] = true := by
  rw [R21AC0Formula.isAlternatingList]

/-- A literal child preserves `isAlternatingList`. -/
@[simp] theorem R21AC0Formula.isAlternatingList_lit {n : Nat} (parentIsOr : Bool) (i : Fin n)
    (pos : Bool) (cs : List (R21AC0Formula n)) :
    R21AC0Formula.isAlternatingList parentIsOr (.lit i pos :: cs) =
      R21AC0Formula.isAlternatingList parentIsOr cs := by
  rw [R21AC0Formula.isAlternatingList]

/-- Child-gate alternation recursion in `isAlternatingList`. -/
@[simp] theorem R21AC0Formula.isAlternatingList_gate {n : Nat} (parentIsOr childIsOr : Bool)
    (gcs cs : List (R21AC0Formula n)) :
    R21AC0Formula.isAlternatingList parentIsOr (.gate childIsOr gcs :: cs) =
      (decide (childIsOr ≠ parentIsOr) &&
        R21AC0Formula.isAlternatingList childIsOr gcs &&
        R21AC0Formula.isAlternatingList parentIsOr cs) := by
  rw [R21AC0Formula.isAlternatingList]

private theorem isAlternatingList_mem {n : Nat} :
    ∀ (isOr : Bool) (cs : List (R21AC0Formula n)),
      R21AC0Formula.isAlternatingList isOr cs = true →
      ∀ {c : R21AC0Formula n}, c ∈ cs → c.isAlternating = true ∧ (∀ b gs, c = .gate b gs → b ≠ isOr)
  | _, [], _, _, hc => by cases hc
  | isOr, .lit _ _ :: t, halt, c, hc => by
      simp only [R21AC0Formula.isAlternatingList_lit] at halt
      rcases List.mem_cons.mp hc with rfl | ht
      · exact ⟨by simp, fun _ _ h => by cases h⟩
      · exact isAlternatingList_mem isOr t halt ht
  | isOr, .gate b gs :: t, halt, c, hc => by
      simp only [R21AC0Formula.isAlternatingList_gate, Bool.and_eq_true,
        decide_eq_true_eq] at halt
      rcases List.mem_cons.mp hc with rfl | ht
      · exact ⟨halt.1.2, fun b' gs' h => by cases h; exact halt.1.1⟩
      · exact isAlternatingList_mem isOr t halt.2 ht

/-- `isAlternating` is `true` on every child when true on a `.gate isOr cs`. -/
theorem R21AC0Formula.isAlternating_mem {n : Nat} {isOr : Bool} {cs : List (R21AC0Formula n)}
    (halt : (R21AC0Formula.gate isOr cs).isAlternating = true) {c : R21AC0Formula n}
    (hc : c ∈ cs) : c.isAlternating = true ∧ (∀ b gs, c = .gate b gs → b ≠ isOr) := by
  simp only [R21AC0Formula.isAlternating_gate] at halt
  exact isAlternatingList_mem isOr cs halt hc

/-- Equivalence between `isAlternatingList` and universal child conditions. -/
theorem R21AC0Formula.isAlternatingList_iff {n : Nat} (isOr : Bool) (cs : List (R21AC0Formula n)) :
    R21AC0Formula.isAlternatingList isOr cs = true ↔
      ∀ c ∈ cs, c.isAlternating = true ∧ (∀ b gs, c = .gate b gs → b ≠ isOr) := by
  constructor
  · intro h c hc; exact R21AC0Formula.isAlternating_mem (by simp [h]) hc
  · intro h
    induction cs with
    | nil => simp
    | cons a t ih =>
        have ha := h a List.mem_cons_self
        have ht := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
        cases a with
        | lit i pos => simp [ht]
        | gate b gs =>
            simp only [R21AC0Formula.isAlternatingList_gate, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨ha.2 b gs rfl, ha.1⟩, ht⟩

mutual
  /-- Push Boolean negation to the leaves via De Morgan's laws. -/
  def R21AC0Formula.negForm {n : Nat} : R21AC0Formula n → R21AC0Formula n
    | .lit i pos => .lit i (!pos)
    | .gate isOr cs => .gate (!isOr) (R21AC0Formula.negFormList cs)

  /-- Map `negForm` over a child list. -/
  def R21AC0Formula.negFormList {n : Nat} : List (R21AC0Formula n) → List (R21AC0Formula n)
    | [] => []
    | c :: cs => c.negForm :: R21AC0Formula.negFormList cs
end

/-- Negation flips polarity of a literal leaf. -/
@[simp] theorem R21AC0Formula.negForm_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).negForm = .lit i (!pos) := by
  rw [R21AC0Formula.negForm]

/-- Negation flips gate polarity and recurses on children (`De Morgan`). -/
@[simp] theorem R21AC0Formula.negForm_gate {n : Nat} (isOr : Bool)
    (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate isOr cs).negForm = .gate (!isOr) (R21AC0Formula.negFormList cs) := by
  rw [R21AC0Formula.negForm]

/-- Empty child list under `negFormList`. -/
@[simp] theorem R21AC0Formula.negFormList_nil {n : Nat} :
    R21AC0Formula.negFormList (n := n) [] = [] := by
  rw [R21AC0Formula.negFormList]

/-- Cons step for `negFormList`. -/
@[simp] theorem R21AC0Formula.negFormList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.negFormList (c :: cs) = c.negForm :: R21AC0Formula.negFormList cs := by
  rw [R21AC0Formula.negFormList]

/-- `negFormList cs = cs.map negForm`. -/
theorem R21AC0Formula.negFormList_eq_map {n : Nat} (cs : List (R21AC0Formula n)) :
    R21AC0Formula.negFormList cs = cs.map R21AC0Formula.negForm := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

private theorem negForm_eval_aux {n : Nat} (x : Fin n → Bool) (cs : List (R21AC0Formula n))
    (ih : ∀ c ∈ cs, c.negForm.eval x = !c.eval x) :
    R21AC0Formula.evalAny (R21AC0Formula.negFormList cs) x = !R21AC0Formula.evalAll cs x ∧
      R21AC0Formula.evalAll (R21AC0Formula.negFormList cs) x = !R21AC0Formula.evalAny cs x := by
  induction cs with
  | nil => simp
  | cons c t iht =>
      have hc := ih c List.mem_cons_self
      have ht := iht fun a ha => ih a (List.mem_cons_of_mem _ ha)
      simp only [R21AC0Formula.negFormList_cons, R21AC0Formula.evalAny_cons,
        R21AC0Formula.evalAll_cons, hc, ht.1, ht.2, Bool.not_and, Bool.not_or, and_self]

/-- `negForm` computes the exact Boolean negation of `eval`. -/
@[simp] theorem R21AC0Formula.eval_negForm {n : Nat} :
    ∀ (φ : R21AC0Formula n) (x : Fin n → Bool), φ.negForm.eval x = !φ.eval x := by
  refine R21AC0Formula.recOnList (fun i pos x => by cases pos <;> simp) fun isOr cs ih x => ?_
  have haux := negForm_eval_aux x cs fun c hc => ih c hc x
  cases isOr <;> simp [haux.1, haux.2]

/-- `negForm` preserves `leafSize`. -/
@[simp] theorem R21AC0Formula.leafSize_negForm {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.negForm.leafSize = φ.leafSize := by
  refine R21AC0Formula.recOnList (fun _ _ => by simp) fun isOr cs ih => ?_
  simp only [R21AC0Formula.negForm_gate, R21AC0Formula.leafSize_gate]
  induction cs with
  | nil => simp
  | cons c t iht =>
      simp only [R21AC0Formula.negFormList_cons, R21AC0Formula.leafSizeList_cons]
      rw [ih c List.mem_cons_self, iht fun a ha => ih a (List.mem_cons_of_mem _ ha)]

private theorem depthList_negFormList {n : Nat} (l : List (R21AC0Formula n))
    (hl : ∀ a ∈ l, a.negForm.depth = a.depth) :
    R21AC0Formula.depthList (R21AC0Formula.negFormList l) = R21AC0Formula.depthList l := by
  induction l with
  | nil => simp
  | cons a as iha =>
      simp only [R21AC0Formula.negFormList_cons, R21AC0Formula.depthList_cons]
      rw [hl a List.mem_cons_self, iha fun b hb => hl b (List.mem_cons_of_mem _ hb)]

/-- `negForm` preserves `depth`. -/
@[simp] theorem R21AC0Formula.depth_negForm {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.negForm.depth = φ.depth := by
  refine R21AC0Formula.recOnList (fun _ _ => by simp) fun isOr cs ih => ?_
  cases cs with
  | nil => simp
  | cons c t =>
      simp only [R21AC0Formula.negForm_gate, R21AC0Formula.negFormList_cons,
        R21AC0Formula.depth_gate_cons]
      rw [ih c List.mem_cons_self,
        depthList_negFormList t fun b hb => ih b (List.mem_cons_of_mem _ hb)]

private theorem gate1CountList_negFormList {n : Nat} (l : List (R21AC0Formula n))
    (hl : ∀ a ∈ l, a.negForm.gate1Count = a.gate1Count) :
    R21AC0Formula.gate1CountList (R21AC0Formula.negFormList l) = R21AC0Formula.gate1CountList l := by
  induction l with
  | nil => simp
  | cons a as iha =>
      simp only [R21AC0Formula.negFormList_cons, R21AC0Formula.gate1CountList_cons]
      rw [hl a List.mem_cons_self, iha fun b hb => hl b (List.mem_cons_of_mem _ hb)]

/-- `negForm` preserves `gate1Count`. -/
@[simp] theorem R21AC0Formula.gate1Count_negForm {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.negForm.gate1Count = φ.gate1Count := by
  refine R21AC0Formula.recOnList (fun _ _ => by simp) fun isOr cs ih => ?_
  have hall : ∀ l : List (R21AC0Formula n),
      R21AC0Formula.allLits (R21AC0Formula.negFormList l) = R21AC0Formula.allLits l := by
    intro l
    induction l with
    | nil => simp
    | cons a as iha =>
        rw [R21AC0Formula.negFormList_cons]
        simp only [R21AC0Formula.allLits, List.all_cons] at iha ⊢
        cases a <;> simp [R21AC0Formula.isLit, iha]
  cases cs with
  | nil => simp
  | cons c t =>
      simp only [R21AC0Formula.negForm_gate, R21AC0Formula.negFormList_cons,
        R21AC0Formula.gate1Count_gate_cons]
      have hall1 := hall (c :: t)
      simp only [R21AC0Formula.negFormList_cons] at hall1
      rw [hall1]
      by_cases ha : R21AC0Formula.allLits (c :: t) = true
      · simp [ha]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rw [ih c List.mem_cons_self,
          gate1CountList_negFormList t fun b hb => ih b (List.mem_cons_of_mem _ hb)]

/-- `negForm` preserves `isAlternating`. -/
@[simp] theorem R21AC0Formula.isAlternating_negForm {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.negForm.isAlternating = φ.isAlternating := by
  refine R21AC0Formula.recOnList (fun _ _ => by simp) fun isOr cs ih => ?_
  simp only [R21AC0Formula.negForm_gate, R21AC0Formula.isAlternating_gate]
  apply Bool.eq_iff_iff.mpr
  rw [R21AC0Formula.isAlternatingList_iff, R21AC0Formula.isAlternatingList_iff]
  constructor
  · intro h c hc
    have hc' : c.negForm ∈ R21AC0Formula.negFormList cs := by
      rw [R21AC0Formula.negFormList_eq_map]; exact List.mem_map_of_mem hc
    obtain ⟨h1, h2⟩ := h c.negForm hc'
    rw [ih c hc] at h1
    refine ⟨h1, fun b gs hb => ?_⟩
    subst hb
    have hb' := h2 (!b) (R21AC0Formula.negFormList gs) (by simp)
    cases b <;> cases isOr <;> simp_all
  · intro h d hd
    rw [R21AC0Formula.negFormList_eq_map, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨h1, h2⟩ := h c hc
    rw [← ih c hc] at h1
    refine ⟨h1, fun b gs hb => ?_⟩
    cases c with
    | lit i pos => simp at hb
    | gate cb cgs =>
        simp only [R21AC0Formula.negForm_gate, R21AC0Formula.gate.injEq] at hb
        have hne := h2 cb cgs rfl
        cases cb <;> cases isOr <;> simp_all

/-- Alternating smart gate constructor: splices same-polarity child gates and propagates
empty-gate constants (`0` / `1`) so `isAlternating = true` is always preserved. -/
def R21AC0Formula.mkAltChildren {n : Nat} (isOr : Bool) :
    List (R21AC0Formula n) → Option (List (R21AC0Formula n))
  | [] => some []
  | c :: cs =>
      match c with
      | .lit i pos => (R21AC0Formula.mkAltChildren isOr cs).map (fun rest => .lit i pos :: rest)
      | .gate b gs =>
          if b = isOr then
            (R21AC0Formula.mkAltChildren isOr cs).map (fun rest => gs ++ rest)
          else if gs.isEmpty then
            none
          else
            (R21AC0Formula.mkAltChildren isOr cs).map (fun rest => .gate b gs :: rest)

/-- Combine alternating children under an `isOr`-gate while preserving alternation,
evaluation, leaf-size bound, and child depth bound. -/
def R21AC0Formula.mkAltGate {n : Nat} (isOr : Bool) (cs : List (R21AC0Formula n)) :
    R21AC0Formula n :=
  match R21AC0Formula.mkAltChildren isOr cs with
  | none => .gate (!isOr) []
  | some ds => .gate isOr ds

private theorem mkAltChildren_spec {n : Nat} (isOr : Bool) :
    ∀ cs : List (R21AC0Formula n), (∀ c ∈ cs, c.isAlternating = true) →
      (R21AC0Formula.mkAltChildren isOr cs = none →
        ∀ x, (R21AC0Formula.gate isOr cs).eval x = isOr) ∧
      (∀ ds, R21AC0Formula.mkAltChildren isOr cs = some ds →
        (∀ x, (R21AC0Formula.gate isOr ds).eval x = (R21AC0Formula.gate isOr cs).eval x) ∧
        R21AC0Formula.leafSizeList ds ≤ R21AC0Formula.leafSizeList cs ∧
        (R21AC0Formula.gate isOr ds).isAlternating = true ∧
        (∀ {d : Nat}, 1 ≤ d → (∀ c ∈ cs, c.depth ≤ d - 1) →
          (R21AC0Formula.gate isOr ds).depth ≤ d)) := by
  intro cs
  induction cs with
  | nil =>
      intro _
      refine ⟨fun h => by simp [R21AC0Formula.mkAltChildren] at h, fun ds hds => ?_⟩
      simp only [R21AC0Formula.mkAltChildren, Option.some.injEq] at hds
      subst hds
      exact ⟨fun _ => rfl, le_rfl, by simp, fun _ _ => by simp⟩
  | cons c cs htail =>
      intro hcs
      have hc := hcs c List.mem_cons_self
      have htail' := htail fun a ha => hcs a (List.mem_cons_of_mem _ ha)
      constructor
      · intro hnone x
        simp only [R21AC0Formula.mkAltChildren] at hnone
        cases c with
        | lit i pos =>
            cases hm : R21AC0Formula.mkAltChildren isOr cs with
            | none =>
                have hx := htail'.1 hm x
                cases isOr <;> simp_all
            | some ds => rw [hm] at hnone; cases hnone
        | gate b gs =>
            by_cases hbi : b = isOr
            · rw [hbi] at hnone ⊢
              simp only [↓reduceIte] at hnone
              cases hm : R21AC0Formula.mkAltChildren isOr cs with
              | none =>
                  have hx := htail'.1 hm x
                  cases isOr <;> simp_all
              | some ds => rw [hm] at hnone; cases hnone
            · simp only [hbi, ↓reduceIte] at hnone
              cases gs with
              | nil =>
                  have hb : b = !isOr := by cases b <;> cases isOr <;> simp_all
                  subst hb
                  cases isOr <;> simp
              | cons g gt =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hnone
                  cases hm : R21AC0Formula.mkAltChildren isOr cs with
                  | none =>
                      have hx := htail'.1 hm x
                      cases isOr <;> simp_all
                  | some ds => rw [hm] at hnone; cases hnone
      · intro ds hsome
        simp only [R21AC0Formula.mkAltChildren] at hsome
        cases c with
        | lit i pos =>
            cases hm : R21AC0Formula.mkAltChildren isOr cs with
            | none => rw [hm] at hsome; cases hsome
            | some rest =>
                rw [hm] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                subst hsome
                obtain ⟨heval, hleaf, halt, hdep⟩ := htail'.2 rest hm
                refine ⟨fun x => ?_, ?_, ?_, fun {d} hd hcdep => ?_⟩
                · have he := heval x
                  cases isOr <;> simp_all
                · simp only [R21AC0Formula.leafSizeList_cons]
                  exact Nat.add_le_add_left hleaf _
                · simpa using halt
                · have hrest := hdep hd fun a ha => hcdep a (List.mem_cons_of_mem _ ha)
                  have hrl : R21AC0Formula.depthList rest ≤ d - 1 := by
                    cases rest with
                    | nil => simp
                    | cons r rs =>
                        have hle := R21AC0Formula.depthList_add_one_le isOr (cs := r :: rs)
                          (by simp)
                        omega
                  simp only [R21AC0Formula.depth_gate_cons, R21AC0Formula.depth_lit]
                  exact Nat.le_trans (Nat.add_le_add_left (max_le (Nat.zero_le _) hrl) 1) (by omega)
        | gate b gs =>
            by_cases hbi : b = isOr
            · rw [hbi] at hsome ⊢
              simp only [↓reduceIte] at hsome
              cases hm : R21AC0Formula.mkAltChildren isOr cs with
              | none => rw [hm] at hsome; cases hsome
              | some rest =>
                  rw [hm] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                  subst hsome
                  obtain ⟨heval, hleaf, halt, hdep⟩ := htail'.2 rest hm
                  have hc' : (R21AC0Formula.gate isOr gs).isAlternating = true := by
                    rw [← hbi]; exact hc
                  refine ⟨fun x => ?_, ?_, ?_, fun {d} hd hcdep => ?_⟩
                  · have he := heval x
                    cases isOr
                    · simp only [R21AC0Formula.eval_gate_false, R21AC0Formula.evalAll_cons,
                        R21AC0Formula.evalAll_append] at he ⊢
                      rw [he]
                    · simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.evalAny_cons,
                        R21AC0Formula.evalAny_append] at he ⊢
                      rw [he]
                  · rw [R21AC0Formula.leafSizeList_append]
                    simp only [R21AC0Formula.leafSizeList_cons, R21AC0Formula.leafSize_gate]
                    exact Nat.add_le_add_left hleaf _
                  · simp only [R21AC0Formula.isAlternating_gate]
                    rw [R21AC0Formula.isAlternatingList_iff]
                    intro a ha
                    rcases List.mem_append.mp ha with hgs | hrest
                    · exact R21AC0Formula.isAlternating_mem hc' hgs
                    · exact R21AC0Formula.isAlternating_mem halt hrest
                  · have hrest : R21AC0Formula.depthList rest ≤ d - 1 := by
                      cases rest with
                      | nil => simp
                      | cons r rs =>
                          have h1 := hdep hd fun a ha => hcdep a (List.mem_cons_of_mem _ ha)
                          have h2 := R21AC0Formula.depthList_add_one_le isOr (cs := r :: rs)
                            (by simp)
                          omega
                    have hgsd : R21AC0Formula.depthList gs ≤ d - 1 := by
                      have hcdep0 := hcdep (.gate isOr gs) List.mem_cons_self
                      cases gs with
                      | nil => simp
                      | cons g gt =>
                          have h2 := R21AC0Formula.depthList_add_one_le isOr (cs := g :: gt)
                            (by simp)
                          omega
                    refine (R21AC0Formula.depth_gate_le isOr (d := d - 1) ?_).trans (by omega)
                    intro a ha
                    rcases List.mem_append.mp ha with hgs | hrestm
                    · exact (R21AC0Formula.depth_le_depthList hgs).trans hgsd
                    · exact (R21AC0Formula.depth_le_depthList hrestm).trans hrest
            · simp only [hbi, ↓reduceIte] at hsome
              by_cases hgs : gs.isEmpty = true
              · simp [hgs] at hsome
              · simp only [hgs, Bool.false_eq_true, ↓reduceIte] at hsome
                cases hm : R21AC0Formula.mkAltChildren isOr cs with
                | none => rw [hm] at hsome; cases hsome
                | some rest =>
                    rw [hm] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                    subst hsome
                    obtain ⟨heval, hleaf, halt, hdep⟩ := htail'.2 rest hm
                    refine ⟨fun x => ?_, ?_, ?_, fun {d} hd hcdep => ?_⟩
                    · have he := heval x
                      cases isOr <;> simp_all
                    · simp only [R21AC0Formula.leafSizeList_cons]
                      exact Nat.add_le_add_left hleaf _
                    · simp only [R21AC0Formula.isAlternating_gate]
                      rw [R21AC0Formula.isAlternatingList_iff]
                      intro a ha
                      rcases List.mem_cons.mp ha with rfl | hrest
                      · exact ⟨hc, fun b' gs' h => by cases h; exact hbi⟩
                      · exact R21AC0Formula.isAlternating_mem halt hrest
                    · refine (R21AC0Formula.depth_gate_le isOr (d := d - 1) ?_).trans (by omega)
                      intro a ha
                      rcases List.mem_cons.mp ha with rfl | hrest
                      · exact hcdep (.gate b gs) List.mem_cons_self
                      · have hrestl : R21AC0Formula.depthList rest ≤ d - 1 := by
                          cases rest with
                          | nil => simp
                          | cons r rs =>
                              have h1 := hdep hd fun y hy => hcdep y (List.mem_cons_of_mem _ hy)
                              have h2 := R21AC0Formula.depthList_add_one_le isOr (cs := r :: rs)
                                (by simp)
                              omega
                        exact (R21AC0Formula.depth_le_depthList hrest).trans hrestl

/-- Specification of `mkAltGate isOr cs` when every child `c ∈ cs` is alternating. -/
theorem R21AC0Formula.mkAltGate_spec {n : Nat} (isOr : Bool) {cs : List (R21AC0Formula n)}
    (hcs : ∀ c ∈ cs, c.isAlternating = true) :
    (∀ x, (R21AC0Formula.mkAltGate isOr cs).eval x = (R21AC0Formula.gate isOr cs).eval x) ∧
      (R21AC0Formula.mkAltGate isOr cs).leafSize ≤ R21AC0Formula.leafSizeList cs ∧
      (R21AC0Formula.mkAltGate isOr cs).isAlternating = true ∧
      (∀ {d : Nat}, 1 ≤ d → (∀ c ∈ cs, c.depth ≤ d - 1) →
        (R21AC0Formula.mkAltGate isOr cs).depth ≤ d) := by
  have hs := mkAltChildren_spec isOr cs hcs
  unfold R21AC0Formula.mkAltGate
  cases hm : R21AC0Formula.mkAltChildren isOr cs with
  | none =>
      refine ⟨fun x => ?_, ?_, by simp, fun _ _ => ?_⟩
      · have hx := hs.1 hm x
        cases isOr <;> simp [hx]
      · simp
      · simp
  | some ds => exact hs.2 ds hm

mutual
  /-- Binarize an `R21AC0Formula n` into a De Morgan formula `DMFormula n` preserving exact
  evaluation and exact leaf size. -/
  def R21AC0Formula.toDM {n : Nat} : R21AC0Formula n → DMFormula n
    | .lit i pos => .lit i pos
    | .gate true cs => R21AC0Formula.toDMOrList cs
    | .gate false cs => R21AC0Formula.toDMAndList cs

  /-- Helper folding an `OR` child list into binary `.or` gates. -/
  def R21AC0Formula.toDMOrList {n : Nat} : List (R21AC0Formula n) → DMFormula n
    | [] => .const false
    | c :: cs => .or c.toDM (R21AC0Formula.toDMOrList cs)

  /-- Helper folding an `AND` child list into binary `.and` gates. -/
  def R21AC0Formula.toDMAndList {n : Nat} : List (R21AC0Formula n) → DMFormula n
    | [] => .const true
    | c :: cs => .and c.toDM (R21AC0Formula.toDMAndList cs)
end

/-- `toDM` on a literal leaf. -/
@[simp] theorem R21AC0Formula.toDM_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (R21AC0Formula.lit i pos).toDM = .lit i pos := by
  rw [R21AC0Formula.toDM]

/-- `toDM` on a disjunction gate. -/
@[simp] theorem R21AC0Formula.toDM_gate_true {n : Nat} (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate true cs).toDM = R21AC0Formula.toDMOrList cs := by
  rw [R21AC0Formula.toDM]

/-- `toDM` on a conjunction gate. -/
@[simp] theorem R21AC0Formula.toDM_gate_false {n : Nat} (cs : List (R21AC0Formula n)) :
    (R21AC0Formula.gate false cs).toDM = R21AC0Formula.toDMAndList cs := by
  rw [R21AC0Formula.toDM]

/-- Empty disjunction folds to `.const false`. -/
@[simp] theorem R21AC0Formula.toDMOrList_nil {n : Nat} :
    R21AC0Formula.toDMOrList (n := n) [] = .const false := by
  rw [R21AC0Formula.toDMOrList]

/-- Cons step for `toDMOrList`. -/
@[simp] theorem R21AC0Formula.toDMOrList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.toDMOrList (c :: cs) = .or c.toDM (R21AC0Formula.toDMOrList cs) := by
  rw [R21AC0Formula.toDMOrList]

/-- Empty conjunction folds to `.const true`. -/
@[simp] theorem R21AC0Formula.toDMAndList_nil {n : Nat} :
    R21AC0Formula.toDMAndList (n := n) [] = .const true := by
  rw [R21AC0Formula.toDMAndList]

/-- Cons step for `toDMAndList`. -/
@[simp] theorem R21AC0Formula.toDMAndList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) :
    R21AC0Formula.toDMAndList (c :: cs) = .and c.toDM (R21AC0Formula.toDMAndList cs) := by
  rw [R21AC0Formula.toDMAndList]

/-- `toDM` preserves Boolean evaluation identically. -/
theorem R21AC0Formula.eval_toDM {n : Nat} :
    ∀ (φ : R21AC0Formula n) (x : Fin n → Bool), φ.toDM.eval x = φ.eval x := by
  refine R21AC0Formula.recOnList (fun _ _ _ => by simp [DMFormula.eval]) fun isOr cs ih x => ?_
  cases isOr
  · simp only [R21AC0Formula.toDM_gate_false, R21AC0Formula.eval_gate_false]
    induction cs with
    | nil => simp [DMFormula.eval]
    | cons c t iht =>
        simp only [R21AC0Formula.toDMAndList_cons, DMFormula.eval, R21AC0Formula.evalAll_cons]
        rw [ih c List.mem_cons_self x, iht fun a ha => ih a (List.mem_cons_of_mem _ ha)]
  · simp only [R21AC0Formula.toDM_gate_true, R21AC0Formula.eval_gate_true]
    induction cs with
    | nil => simp [DMFormula.eval]
    | cons c t iht =>
        simp only [R21AC0Formula.toDMOrList_cons, DMFormula.eval, R21AC0Formula.evalAny_cons]
        rw [ih c List.mem_cons_self x, iht fun a ha => ih a (List.mem_cons_of_mem _ ha)]

/-- `toDM` preserves leaf size identically. -/
theorem R21AC0Formula.leafSize_toDM {n : Nat} :
    ∀ φ : R21AC0Formula n, φ.toDM.leafSize = φ.leafSize := by
  refine R21AC0Formula.recOnList (fun _ _ => by simp [DMFormula.leafSize]) fun isOr cs ih => ?_
  cases isOr
  · simp only [R21AC0Formula.toDM_gate_false, R21AC0Formula.leafSize_gate]
    induction cs with
    | nil => simp [DMFormula.leafSize]
    | cons c t iht =>
        simp only [R21AC0Formula.toDMAndList_cons, DMFormula.leafSize,
          R21AC0Formula.leafSizeList_cons]
        rw [ih c List.mem_cons_self, iht fun a ha => ih a (List.mem_cons_of_mem _ ha)]
  · simp only [R21AC0Formula.toDM_gate_true, R21AC0Formula.leafSize_gate]
    induction cs with
    | nil => simp [DMFormula.leafSize]
    | cons c t iht =>
        simp only [R21AC0Formula.toDMOrList_cons, DMFormula.leafSize,
          R21AC0Formula.leafSizeList_cons]
        rw [ih c List.mem_cons_self, iht fun a ha => ih a (List.mem_cons_of_mem _ ha)]

/-- Embed a binary `DMFormula n` into an alternating `R21AC0Formula n`. -/
def R21AC0Formula.fromDM {n : Nat} : DMFormula n → R21AC0Formula n
  | .const false => .gate true []
  | .const true => .gate false []
  | .lit i pos => .lit i pos
  | .and a b => R21AC0Formula.mkAltGate false [R21AC0Formula.fromDM a, R21AC0Formula.fromDM b]
  | .or a b => R21AC0Formula.mkAltGate true [R21AC0Formula.fromDM a, R21AC0Formula.fromDM b]

/-- `fromDM` produces alternating formulas preserving `eval` and bounding `leafSize`. -/
theorem R21AC0Formula.fromDM_spec {n : Nat} (φ : DMFormula n) :
    (R21AC0Formula.fromDM φ).isAlternating = true ∧
      (∀ x, (R21AC0Formula.fromDM φ).eval x = φ.eval x) ∧
      (R21AC0Formula.fromDM φ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const b =>
      cases b <;>
        exact ⟨by simp [R21AC0Formula.fromDM],
          fun _ => by simp [R21AC0Formula.fromDM, DMFormula.eval],
          by simp [R21AC0Formula.fromDM, DMFormula.leafSize]⟩
  | lit i pos =>
      exact ⟨by simp [R21AC0Formula.fromDM],
        fun _ => by simp [R21AC0Formula.fromDM, DMFormula.eval],
        by simp [R21AC0Formula.fromDM, DMFormula.leafSize]⟩
  | and a b iha ihb =>
      have hs := R21AC0Formula.mkAltGate_spec false
        (cs := [R21AC0Formula.fromDM a, R21AC0Formula.fromDM b]) fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hb
          · exact iha.1
          · rcases List.mem_cons.mp hb with rfl | hnil
            · exact ihb.1
            · cases hnil
      refine ⟨hs.2.2.1, fun x => ?_, ?_⟩
      · simp only [R21AC0Formula.fromDM]; rw [hs.1 x]; simp [iha.2.1 x, ihb.2.1 x, DMFormula.eval]
      · refine hs.2.1.trans ?_
        simp only [R21AC0Formula.leafSizeList_cons, R21AC0Formula.leafSizeList_nil, Nat.add_zero,
          DMFormula.leafSize]
        exact Nat.add_le_add iha.2.2 ihb.2.2
  | or a b iha ihb =>
      have hs := R21AC0Formula.mkAltGate_spec true
        (cs := [R21AC0Formula.fromDM a, R21AC0Formula.fromDM b]) fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hb
          · exact iha.1
          · rcases List.mem_cons.mp hb with rfl | hnil
            · exact ihb.1
            · cases hnil
      refine ⟨hs.2.2.1, fun x => ?_, ?_⟩
      · simp only [R21AC0Formula.fromDM]; rw [hs.1 x]; simp [iha.2.1 x, ihb.2.1 x, DMFormula.eval]
      · refine hs.2.1.trans ?_
        simp only [R21AC0Formula.leafSizeList_cons, R21AC0Formula.leafSizeList_nil, Nat.add_zero,
          DMFormula.leafSize]
        exact Nat.add_le_add iha.2.2 ihb.2.2

/-- Convert a `Clause n` into its list of literal leaves. -/
def clauseToAC0Lits {n : Nat} (C : Clause n) : List (R21AC0Formula n) :=
  (List.finRange n).filterMap (fun i => (C i).map (fun b => R21AC0Formula.lit i b))

/-- Every member of `clauseToAC0Lits C` is a `.lit`. -/
theorem allLits_clauseToAC0Lits {n : Nat} (C : Clause n) :
    R21AC0Formula.allLits (clauseToAC0Lits C) = true := by
  rw [R21AC0Formula.allLits, List.all_eq_true]
  intro c hc
  rw [clauseToAC0Lits, List.mem_filterMap] at hc
  obtain ⟨i, _, hi⟩ := hc
  cases hCi : C i with
  | none => rw [hCi] at hi; cases hi
  | some b => rw [hCi] at hi; cases hi; rfl

/-- Evaluation of `gate false (clauseToAC0Lits C)` agrees with `Clause.eval C`. -/
theorem eval_clauseToAC0Lits {n : Nat} (C : Clause n) (x : Fin n → Bool) :
    R21AC0Formula.evalAll (clauseToAC0Lits C) x = C.eval x := by
  rw [R21AC0Formula.evalAll_eq_all]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, Clause.eval_eq_true_iff]
  constructor
  · intro h i b hCi
    have hmem : R21AC0Formula.lit i b ∈ clauseToAC0Lits C := by
      rw [clauseToAC0Lits, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by simp [hCi]⟩
    have hi := h _ hmem
    cases b <;> simp [R21AC0Formula.eval] at hi <;> exact hi
  · intro h c hc
    rw [clauseToAC0Lits, List.mem_filterMap] at hc
    obtain ⟨i, _, hi⟩ := hc
    cases hCi : C i with
    | none => rw [hCi] at hi; cases hi
    | some b =>
        rw [hCi] at hi; cases hi
        have hx := h i b hCi
        cases b <;> simp [R21AC0Formula.eval, hx]

/-- Convert a `R21DNF n` into an alternating depth-`≤ 2` `AC⁰` formula. -/
def dnfToAC0 {n : Nat} (F : R21DNF n) : R21AC0Formula n :=
  R21AC0Formula.mkAltGate true (F.map fun C => .gate false (clauseToAC0Lits C))

/-- Specification of `dnfToAC0 F`: alternating, depth `≤ 2`, exact `eval`, and `gate1Count ≤ F.length`. -/
theorem dnfToAC0_spec {n : Nat} (F : R21DNF n) (hf_not_true : ∃ x, F.eval x = false) :
    (dnfToAC0 F).isAlternating = true ∧ (dnfToAC0 F).depth ≤ 2 ∧
      (∀ x, (dnfToAC0 F).eval x = F.eval x) ∧ (dnfToAC0 F).gate1Count ≤ F.length := by
  let cs := F.map (fun C : Clause n => R21AC0Formula.gate false (clauseToAC0Lits C))
  have hcs_alt : ∀ c ∈ cs, c.isAlternating = true := by
    intro c hc
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
    change R21AC0Formula.isAlternatingList false (clauseToAC0Lits C) = true
    rw [R21AC0Formula.isAlternatingList_iff]
    intro a ha
    obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits (allLits_clauseToAC0Lits C) ha
    exact ⟨rfl, fun _ _ h => by cases h⟩
  have hcs_dep : ∀ c ∈ cs, c.depth ≤ 1 := by
    intro c hc
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
    apply R21AC0Formula.depth_gate_le false
    intro a ha
    obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits (allLits_clauseToAC0Lits C) ha
    exact le_rfl
  have hmk := R21AC0Formula.mkAltGate_spec true hcs_alt
  have heval_gate : ∀ x, (R21AC0Formula.gate true cs).eval x = F.eval x := by
    intro x
    simp only [R21AC0Formula.eval, R21AC0Formula.evalAny_eq_any, R21DNF.eval, cs, List.any_map]
    congr 1; funext C
    change R21AC0Formula.evalAll (clauseToAC0Lits C) x = C.eval x
    exact eval_clauseToAC0Lits C x
  have hc_nonempty : ∀ C ∈ F, clauseToAC0Lits C ≠ [] := by
    intro C hC hemp
    obtain ⟨x₀, hx₀⟩ := hf_not_true
    have hev : (R21AC0Formula.gate false (clauseToAC0Lits C)).eval x₀ = true := by
      rw [hemp]; rfl
    have hevc : C.eval x₀ = true := by
      rw [← eval_clauseToAC0Lits C x₀]; exact hev
    have hF1 : F.eval x₀ = true := List.any_eq_true.mpr ⟨C, hC, hevc⟩
    rw [hF1] at hx₀; cases hx₀
  have hmk_gc : (R21AC0Formula.mkAltGate true cs).gate1Count ≤ F.length := by
    have hmc_aux : ∀ l : R21DNF n, (∀ C ∈ l, clauseToAC0Lits C ≠ []) →
        R21AC0Formula.mkAltChildren true
            (l.map fun C => R21AC0Formula.gate false (clauseToAC0Lits C)) =
          some (l.map fun C => R21AC0Formula.gate false (clauseToAC0Lits C)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons C Fs ihF =>
          have hC := hl C List.mem_cons_self
          have iht := ihF fun C' hC' => hl C' (List.mem_cons_of_mem _ hC')
          have hne' : (clauseToAC0Lits C).isEmpty = false := by
            cases hcl : clauseToAC0Lits C with
            | nil => exact absurd hcl hC
            | cons _ _ => rfl
          simp only [List.map_cons, R21AC0Formula.mkAltChildren, hne', Bool.false_eq_true,
            ↓reduceIte, iht, Option.map_some]
    have hmc : R21AC0Formula.mkAltChildren true cs = some cs := hmc_aux F hc_nonempty
    change (R21AC0Formula.mkAltGate true cs).gate1Count ≤ F.length
    unfold R21AC0Formula.mkAltGate
    rw [hmc]
    cases F with
    | nil => simp [cs]
    | cons C Fs =>
        simp only [cs, List.map_cons, R21AC0Formula.gate1Count_gate_cons, R21AC0Formula.allLits,
          List.all_cons, R21AC0Formula.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        have hgc_C : (R21AC0Formula.gate false (clauseToAC0Lits C)).gate1Count = 1 := by
          cases hcl : clauseToAC0Lits C with
          | nil => exact absurd hcl (hc_nonempty C List.mem_cons_self)
          | cons l ls =>
              have hall := allLits_clauseToAC0Lits C
              rw [hcl] at hall
              simp [hall]
        have hgc_Fs : ∀ l : R21DNF n, (∀ C' ∈ l, clauseToAC0Lits C' ≠ []) →
            R21AC0Formula.gate1CountList
              (l.map fun C' => R21AC0Formula.gate false (clauseToAC0Lits C')) ≤ l.length := by
          intro l hl
          induction l with
          | nil => simp
          | cons C' t ih =>
              simp only [List.map_cons, R21AC0Formula.gate1CountList_cons, List.length_cons]
              have hC' : (R21AC0Formula.gate false (clauseToAC0Lits C')).gate1Count = 1 := by
                cases hcl : clauseToAC0Lits C' with
                | nil => exact absurd hcl (hl C' List.mem_cons_self)
                | cons l ls =>
                    have hall := allLits_clauseToAC0Lits C'
                    rw [hcl] at hall
                    simp [hall]
              have iht' := ih fun C'' hC'' => hl C'' (List.mem_cons_of_mem _ hC'')
              rw [hC']; omega
        rw [hgc_C]
        have hfs := hgc_Fs Fs fun C' hC' => hc_nonempty C' (List.mem_cons_of_mem _ hC')
        omega
  exact ⟨hmk.2.2.1, hmk.2.2.2 (by omega) hcs_dep, fun x => (hmk.1 x).trans (heval_gate x), hmk_gc⟩

/-- Every Boolean function is computed by an alternating depth-`≤ 2` `AC⁰` formula. -/
theorem exists_alternating_depth2_ac0 {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ 2 ∧ ∀ x, φ.eval x = f x := by
  by_cases hct : ∀ x : Fin n → Bool, f x = true
  · exact ⟨.gate false [], by simp, by simp, fun x => (hct x).symm⟩
  · obtain ⟨F, hF, _⟩ := exists_minimal_dnf f
    have hx : ∃ x, F.eval x = false := by
      push Not at hct; obtain ⟨x, hx⟩ := hct
      exact ⟨x, (hF x).trans (Bool.eq_false_iff.mpr hx)⟩
    have hs := dnfToAC0_spec F hx
    exact ⟨dnfToAC0 F, hs.1, hs.2.1, fun x => (hs.2.2.1 x).trans (hF x)⟩

/-- Bounded-depth alternating `AC⁰` leaf-size `L_d(f)` (`Definition 15`, meaningful for `d ≥ 2`). -/
noncomputable def ac0LeafSizeDepth {n : Nat} (d : Nat) (f : (Fin n → Bool) → Bool) : Nat := by
  classical
  exact if h : ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧ ∀ x, φ.eval x = f x then
    @Nat.find (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s) (Classical.decPred _)
      (let ⟨φ, ha, hd, he⟩ := h; ⟨φ.leafSize, φ, ha, hd, he, le_rfl⟩)
  else 0

/-- Bounded-depth alternating `AC⁰` depth-1 gate-count `F_d(f)` (`Definition 15`, meaningful for
`d ≥ 2`). -/
noncomputable def ac0Gate1SizeDepth {n : Nat} (d : Nat) (f : (Fin n → Bool) → Bool) : Nat := by
  classical
  exact if h : ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧ ∀ x, φ.eval x = f x then
    @Nat.find (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s) (Classical.decPred _)
      (let ⟨φ, ha, hd, he⟩ := h; ⟨φ.gate1Count, φ, ha, hd, he, le_rfl⟩)
  else 0

/-- Unbounded-depth alternating `AC⁰` leaf-size `L(f)`. -/
noncomputable def ac0LeafSize {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
    (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s) (Classical.decPred _)
    (let ⟨φ, ha, _, he⟩ := exists_alternating_depth2_ac0 f; ⟨φ.leafSize, φ, ha, he, le_rfl⟩)

/-- Unbounded-depth alternating `AC⁰` depth-1 gate-count `F(f)` (`Definition 15`). -/
noncomputable def ac0Gate1Size {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
    (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s) (Classical.decPred _)
    (let ⟨φ, ha, _, he⟩ := exists_alternating_depth2_ac0 f; ⟨φ.gate1Count, φ, ha, he, le_rfl⟩)

/-- Upper bound `ac0LeafSizeDepth d f ≤ φ.leafSize` from any alternating depth-`≤ d` formula `φ`. -/
theorem ac0LeafSizeDepth_le {n d : Nat} {f : (Fin n → Bool) → Bool} {φ : R21AC0Formula n}
    (ha : φ.isAlternating = true) (hd : φ.depth ≤ d) (he : ∀ x, φ.eval x = f x) :
    ac0LeafSizeDepth d f ≤ φ.leafSize := by
  classical
  have hex : ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧ ∀ x, ψ.eval x = f x :=
    ⟨φ, ha, hd, he⟩
  unfold ac0LeafSizeDepth
  simp only [hex, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) _ _ ⟨φ, ha, hd, he, le_rfl⟩

/-- Existence of a minimal alternating depth-`≤ d` formula for `L_d(f)` (`2 ≤ d`). -/
theorem exists_minimal_ac0LeafSizeDepth {n d : Nat} (hd2 : 2 ≤ d) (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize = ac0LeafSizeDepth d f := by
  classical
  obtain ⟨φ₀, ha0, hd0, he0⟩ := exists_alternating_depth2_ac0 f
  have hex : ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧ ∀ x, ψ.eval x = f x :=
    ⟨φ₀, ha0, hd0.trans hd2, he0⟩
  have hW : ∃ s, ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s := ⟨φ₀.leafSize, φ₀, ha0, hd0.trans hd2, he0, le_rfl⟩
  unfold ac0LeafSizeDepth
  simp only [hex, ↓reduceDIte]
  obtain ⟨φ, ha, hd, he, hle⟩ := @Nat.find_spec
    (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s) (Classical.decPred _) hW
  have hge := @Nat.find_min' (fun s => ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧
    (∀ x, ψ.eval x = f x) ∧ ψ.leafSize ≤ s) (Classical.decPred _) hW _ ⟨φ, ha, hd, he, le_rfl⟩
  exact ⟨φ, ha, hd, he, le_antisymm hle hge⟩

/-- Upper bound `ac0Gate1SizeDepth d f ≤ φ.gate1Count`. -/
theorem ac0Gate1SizeDepth_le {n d : Nat} {f : (Fin n → Bool) → Bool} {φ : R21AC0Formula n}
    (ha : φ.isAlternating = true) (hd : φ.depth ≤ d) (he : ∀ x, φ.eval x = f x) :
    ac0Gate1SizeDepth d f ≤ φ.gate1Count := by
  classical
  have hex : ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧ ∀ x, ψ.eval x = f x :=
    ⟨φ, ha, hd, he⟩
  unfold ac0Gate1SizeDepth
  simp only [hex, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) _ _ ⟨φ, ha, hd, he, le_rfl⟩

/-- Existence of a minimal alternating depth-`≤ d` formula for `F_d(f)` (`2 ≤ d`). -/
theorem exists_minimal_ac0Gate1SizeDepth {n d : Nat} (hd2 : 2 ≤ d) (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count = ac0Gate1SizeDepth d f := by
  classical
  obtain ⟨φ₀, ha0, hd0, he0⟩ := exists_alternating_depth2_ac0 f
  have hex : ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧ ∀ x, ψ.eval x = f x :=
    ⟨φ₀, ha0, hd0.trans hd2, he0⟩
  have hW : ∃ s, ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s :=
    ⟨φ₀.gate1Count, φ₀, ha0, hd0.trans hd2, he0, le_rfl⟩
  unfold ac0Gate1SizeDepth
  simp only [hex, ↓reduceDIte]
  obtain ⟨φ, ha, hd, he, hle⟩ := @Nat.find_spec
    (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧ φ.depth ≤ d ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s) (Classical.decPred _) hW
  have hge := @Nat.find_min' (fun s => ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ d ∧
    (∀ x, ψ.eval x = f x) ∧ ψ.gate1Count ≤ s) (Classical.decPred _) hW _ ⟨φ, ha, hd, he, le_rfl⟩
  exact ⟨φ, ha, hd, he, le_antisymm hle hge⟩

/-- Upper bound `ac0LeafSize f ≤ φ.leafSize`. -/
theorem ac0LeafSize_le {n : Nat} {f : (Fin n → Bool) → Bool} {φ : R21AC0Formula n}
    (ha : φ.isAlternating = true) (he : ∀ x, φ.eval x = f x) :
    ac0LeafSize f ≤ φ.leafSize :=
  @Nat.find_min' _ (Classical.decPred _) _ _ ⟨φ, ha, he, le_rfl⟩

/-- Existence of a minimal alternating formula for `L(f)`. -/
theorem exists_minimal_ac0LeafSize {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize = ac0LeafSize f := by
  obtain ⟨φ, ha, he, hle⟩ := @Nat.find_spec
    (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
      (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s) (Classical.decPred _) _
  have hge := ac0LeafSize_le ha he
  exact ⟨φ, ha, he, le_antisymm hle hge⟩

/-- Upper bound `ac0Gate1Size f ≤ φ.gate1Count`. -/
theorem ac0Gate1Size_le {n : Nat} {f : (Fin n → Bool) → Bool} {φ : R21AC0Formula n}
    (ha : φ.isAlternating = true) (he : ∀ x, φ.eval x = f x) :
    ac0Gate1Size f ≤ φ.gate1Count :=
  @Nat.find_min' _ (Classical.decPred _) _ _ ⟨φ, ha, he, le_rfl⟩

/-- Existence of a minimal alternating formula for `F(f)`. -/
theorem exists_minimal_ac0Gate1Size {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count = ac0Gate1Size f := by
  obtain ⟨φ, ha, he, hle⟩ := @Nat.find_spec
    (fun s => ∃ φ : R21AC0Formula n, φ.isAlternating = true ∧
      (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s) (Classical.decPred _) _
  have hge := ac0Gate1Size_le ha he
  exact ⟨φ, ha, he, le_antisymm hle hge⟩

/-- Congruence lemmas for semantic `AC⁰` formula size measures. -/
theorem ac0_size_congr {n d : Nat} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) :
    ac0LeafSizeDepth d f = ac0LeafSizeDepth d g ∧
      ac0Gate1SizeDepth d f = ac0Gate1SizeDepth d g ∧
      ac0LeafSize f = ac0LeafSize g ∧
      ac0Gate1Size f = ac0Gate1Size g := by
  have hfg : f = g := funext h
  subst hfg; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negation invariance for `L_d`, `F_d`, `L`, and `F` via `negForm`. -/
theorem ac0_size_not {n d : Nat} (hd2 : 2 ≤ d) (f : (Fin n → Bool) → Bool) :
    ac0LeafSizeDepth d (fun x => !f x) = ac0LeafSizeDepth d f ∧
      ac0Gate1SizeDepth d (fun x => !f x) = ac0Gate1SizeDepth d f ∧
      ac0LeafSize (fun x => !f x) = ac0LeafSize f ∧
      ac0Gate1Size (fun x => !f x) = ac0Gate1Size f := by
  refine ⟨Nat.le_antisymm ?_ ?_, Nat.le_antisymm ?_ ?_, Nat.le_antisymm ?_ ?_,
    Nat.le_antisymm ?_ ?_⟩
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0LeafSizeDepth hd2 f
    calc ac0LeafSizeDepth d (fun x => !f x)
        ≤ φ.negForm.leafSize := ac0LeafSizeDepth_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (by rw [R21AC0Formula.depth_negForm]; exact hd)
          (fun x => by rw [R21AC0Formula.eval_negForm, he x])
      _ = ac0LeafSizeDepth d f := by rw [R21AC0Formula.leafSize_negForm, hsz]
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0LeafSizeDepth hd2 (fun x => !f x)
    calc ac0LeafSizeDepth d f
        ≤ φ.negForm.leafSize := ac0LeafSizeDepth_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (by rw [R21AC0Formula.depth_negForm]; exact hd)
          (fun x => by rw [R21AC0Formula.eval_negForm, he x, Bool.not_not])
      _ = ac0LeafSizeDepth d (fun x => !f x) := by rw [R21AC0Formula.leafSize_negForm, hsz]
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth hd2 f
    calc ac0Gate1SizeDepth d (fun x => !f x)
        ≤ φ.negForm.gate1Count := ac0Gate1SizeDepth_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (by rw [R21AC0Formula.depth_negForm]; exact hd)
          (fun x => by rw [R21AC0Formula.eval_negForm, he x])
      _ = ac0Gate1SizeDepth d f := by rw [R21AC0Formula.gate1Count_negForm, hsz]
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth hd2 (fun x => !f x)
    calc ac0Gate1SizeDepth d f
        ≤ φ.negForm.gate1Count := ac0Gate1SizeDepth_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (by rw [R21AC0Formula.depth_negForm]; exact hd)
          (fun x => by rw [R21AC0Formula.eval_negForm, he x, Bool.not_not])
      _ = ac0Gate1SizeDepth d (fun x => !f x) := by rw [R21AC0Formula.gate1Count_negForm, hsz]
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0LeafSize f
    calc ac0LeafSize (fun x => !f x)
        ≤ φ.negForm.leafSize := ac0LeafSize_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (fun x => by rw [R21AC0Formula.eval_negForm, he x])
      _ = ac0LeafSize f := by rw [R21AC0Formula.leafSize_negForm, hsz]
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0LeafSize (fun x => !f x)
    calc ac0LeafSize f
        ≤ φ.negForm.leafSize := ac0LeafSize_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (fun x => by rw [R21AC0Formula.eval_negForm, he x, Bool.not_not])
      _ = ac0LeafSize (fun x => !f x) := by rw [R21AC0Formula.leafSize_negForm, hsz]
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0Gate1Size f
    calc ac0Gate1Size (fun x => !f x)
        ≤ φ.negForm.gate1Count := ac0Gate1Size_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (fun x => by rw [R21AC0Formula.eval_negForm, he x])
      _ = ac0Gate1Size f := by rw [R21AC0Formula.gate1Count_negForm, hsz]
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0Gate1Size (fun x => !f x)
    calc ac0Gate1Size f
        ≤ φ.negForm.gate1Count := ac0Gate1Size_le
          (by rw [R21AC0Formula.isAlternating_negForm, ha])
          (fun x => by rw [R21AC0Formula.eval_negForm, he x, Bool.not_not])
      _ = ac0Gate1Size (fun x => !f x) := by rw [R21AC0Formula.gate1Count_negForm, hsz]

/-- `L(f) = L*(f)` (`minLeafSize f`) identically via `toDM` and `fromDM`. -/
theorem ac0LeafSize_eq_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) :
    ac0LeafSize f = minLeafSize f := by
  apply Nat.le_antisymm
  · obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
    have hspec := R21AC0Formula.fromDM_spec φ
    calc ac0LeafSize f
        ≤ (R21AC0Formula.fromDM φ).leafSize :=
          ac0LeafSize_le hspec.1 fun x => (hspec.2.1 x).trans (hφ x)
      _ ≤ φ.leafSize := hspec.2.2
      _ = minLeafSize f := hsz
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0LeafSize f
    calc minLeafSize f
        ≤ φ.toDM.leafSize :=
          minLeafSize_le_leafSize fun x => (R21AC0Formula.eval_toDM φ x).trans (he x)
      _ = ac0LeafSize f := by rw [R21AC0Formula.leafSize_toDM, hsz]

/-- Monotonicity and comparisons: `F_d ≤ L_d`, `F ≤ L`, `L ≤ L_d`, and `F ≤ F_d`. -/
theorem ac0_size_hierarchies {n d : Nat} (hd2 : 2 ≤ d) (f : (Fin n → Bool) → Bool) :
    ac0Gate1SizeDepth d f ≤ ac0LeafSizeDepth d f ∧
      ac0Gate1Size f ≤ ac0LeafSize f ∧
      ac0LeafSize f ≤ ac0LeafSizeDepth d f ∧
      ac0Gate1Size f ≤ ac0Gate1SizeDepth d f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0LeafSizeDepth hd2 f
    exact (ac0Gate1SizeDepth_le ha hd he).trans (hsz ▸ R21AC0Formula.gate1Count_le_leafSize φ)
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0LeafSize f
    exact (ac0Gate1Size_le ha he).trans (hsz ▸ R21AC0Formula.gate1Count_le_leafSize φ)
  · obtain ⟨φ, ha, _, he, hsz⟩ := exists_minimal_ac0LeafSizeDepth hd2 f
    exact (ac0LeafSize_le ha he).trans hsz.le
  · obtain ⟨φ, ha, _, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth hd2 f
    exact (ac0Gate1Size_le ha he).trans hsz.le

/-- Convert a list of literals into either `none` (unsatisfiable) or `some C` (`C.consistent`). -/
def litsToClause {n : Nat} : List (Fin n × Bool) → Option (Clause n)
  | [] => some Clause.top
  | (i, b) :: rest =>
      match litsToClause rest with
      | none => none
      | some C =>
          match C i with
          | none => some (Function.update C i (some b))
          | some b' => if b' = b then some C else none

/-- Specification of `litsToClause`. -/
theorem litsToClause_spec {n : Nat} :
    ∀ ls : List (Fin n × Bool),
      (litsToClause ls = none →
        ∀ x : Fin n → Bool, ls.all (fun p => if p.2 then x p.1 else !x p.1) = false) ∧
      (∀ C : Clause n, litsToClause ls = some C →
        ∀ x : Fin n → Bool, C.eval x = ls.all (fun p => if p.2 then x p.1 else !x p.1))
  | [] => ⟨fun h => (by cases h), fun C hC x => (by cases hC; simp)⟩
  | (i, b) :: rest => by
      have ih := litsToClause_spec rest
      constructor
      · intro hnone x
        simp only [litsToClause] at hnone
        cases hrest : litsToClause rest with
        | none =>
            have hx := ih.1 hrest x
            simp [List.all_cons, hx]
        | some C =>
            rw [hrest] at hnone; dsimp only at hnone
            cases hCi : C i with
            | none => rw [hCi] at hnone; dsimp only at hnone; cases hnone
            | some b' =>
                rw [hCi] at hnone; dsimp only at hnone
                by_cases hbb : b' = b
                · simp [hbb] at hnone
                · cases hxi : (if b then x i else !x i) with
                  | false => simp [List.all_cons, hxi]
                  | true =>
                      have hx_eq : x i = b := by cases b <;> simpa using hxi
                      cases hCe : C.eval x with
                      | false =>
                          rw [ih.2 C hrest x] at hCe
                          simp [List.all_cons, hCe]
                      | true =>
                          have hxb' : x i = b' :=
                            ((Clause.eval_eq_true_iff _ _).mp hCe) i b' hCi
                          exact absurd (hxb'.symm.trans hx_eq) hbb
      · intro C' hsome x
        simp only [litsToClause] at hsome
        cases hrest : litsToClause rest with
        | none => rw [hrest] at hsome; dsimp only at hsome; cases hsome
        | some C =>
            rw [hrest] at hsome; dsimp only at hsome
            have heval := ih.2 C hrest
            cases hCi : C i with
            | none =>
                rw [hCi] at hsome; dsimp only at hsome; cases hsome
                rw [List.all_cons]
                have he := heval x
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true]
                rw [Clause.eval_eq_true_iff]
                constructor
                · intro hupd
                  have hi : x i = b := hupd i b (by simp [Function.update])
                  have hrest_c : C.eval x = true := by
                    rw [Clause.eval_eq_true_iff]
                    intro j bj hCj
                    have hne : j ≠ i := fun heq => by subst heq; rw [hCj] at hCi; cases hCi
                    exact hupd j bj (by simp [Function.update, hne, hCj])
                  rw [he] at hrest_c
                  refine ⟨?_, hrest_c⟩
                  cases b <;> simp_all
                · rintro ⟨hbi, hrest_c⟩ j bj hupd
                  by_cases hji : j = i
                  · subst hji; simp [Function.update] at hupd; subst hupd
                    cases b <;> simp_all
                  · simp [Function.update, hji] at hupd
                    rw [← he, Clause.eval_eq_true_iff] at hrest_c
                    exact hrest_c j bj hupd
            | some b' =>
                rw [hCi] at hsome; dsimp only at hsome
                by_cases hbb : b' = b
                · simp only [hbb, ↓reduceIte, Option.some.injEq] at hsome
                  subst hsome; subst hbb
                  rw [List.all_cons, ← heval x]
                  cases hCe : C.eval x with
                  | false => simp
                  | true =>
                      have hxb' : x i = b' := ((Clause.eval_eq_true_iff _ _).mp hCe) i b' hCi
                      cases b' <;> simp [hxb']
                · simp [hbb] at hsome

/-- Extract `(i, pos)` pairs from a list of `.lit` nodes. -/
def ac0LitsToPairs {n : Nat} : List (R21AC0Formula n) → List (Fin n × Bool)
  | [] => []
  | .lit i pos :: t => (i, pos) :: ac0LitsToPairs t
  | .gate _ _ :: t => ac0LitsToPairs t

/-- Exact evaluation of `evalAll` over an all-literal list via `ac0LitsToPairs`. -/
theorem evalAll_ac0LitsToPairs {n : Nat} (cs : List (R21AC0Formula n))
    (hall : R21AC0Formula.allLits cs = true) (x : Fin n → Bool) :
    R21AC0Formula.evalAll cs x =
      (ac0LitsToPairs cs).all (fun p => if p.2 then x p.1 else !x p.1) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
      obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall List.mem_cons_self
      simp only [R21AC0Formula.allLits, List.all_cons, R21AC0Formula.isLit,
        Bool.true_and] at hall
      have hallt : R21AC0Formula.allLits t = true := hall
      simp [R21AC0Formula.evalAll, ac0LitsToPairs, R21AC0Formula.eval, ih hallt]

private theorem dnfSizeAC0_eq_zero {n : Nat} {f : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = true) : dnfSizeAC0 f = 0 := by
  unfold dnfSizeAC0; split_ifs; rfl

private theorem dnfSizeAC0_eq_dnfSize {n : Nat} {f : (Fin n → Bool) → Bool}
    (h : ¬ ∀ x, f x = true) : dnfSizeAC0 f = dnfSize f := by
  unfold dnfSizeAC0; split_ifs; rfl

private theorem cnfSizeAC0_eq_cnfSize {n : Nat} {f : (Fin n → Bool) → Bool}
    (h : ∃ x, f x = true) : cnfSizeAC0 f = cnfSize f := by
  unfold cnfSizeAC0
  rw [dnfSizeAC0_eq_dnfSize, ← cnfSize_eq_dnfSize_not]
  intro hall; obtain ⟨x, hx⟩ := h
  have := hall x; simp [hx] at this

-- Depth-2 alternating formulas compute either DNF or CNF of size `≤ gate1Count`.
private theorem ac0_depth2_min_dnf_cnf {n : Nat} (φ : R21AC0Formula n)
    (halt : φ.isAlternating = true) (hd : φ.depth ≤ 2)
    (hnonconst : (∃ x, φ.eval x = true) ∧ (∃ x, φ.eval x = false)) :
    min (dnfSizeAC0 φ.eval) (cnfSizeAC0 φ.eval) ≤ φ.gate1Count := by
  have helper : ∀ cs : List (R21AC0Formula n),
      (R21AC0Formula.gate true cs).isAlternating = true →
      (R21AC0Formula.gate true cs).depth ≤ 2 →
      ((∃ x, (R21AC0Formula.gate true cs).eval x = true) ∧
        (∃ x, (R21AC0Formula.gate true cs).eval x = false)) →
      min (dnfSizeAC0 (R21AC0Formula.gate true cs).eval)
          (cnfSizeAC0 (R21AC0Formula.gate true cs).eval) ≤
        (R21AC0Formula.gate true cs).gate1Count := by
    intro cs halt' hd' hnc'
    cases cs with
    | nil =>
        obtain ⟨x, hx⟩ := hnc'.1
        simp at hx
    | cons c t =>
        by_cases hall : R21AC0Formula.allLits (c :: t) = true
        · refine (min_le_right _ _).trans ?_
          have hall_neg : R21AC0Formula.allLits (R21AC0Formula.negFormList (c :: t)) = true := by
            rw [R21AC0Formula.allLits, List.all_eq_true]
            intro a ha
            rw [R21AC0Formula.negFormList_eq_map, List.mem_map] at ha
            obtain ⟨b, hb, rfl⟩ := ha
            obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall hb
            rfl
          have hev : ∀ x, R21AC0Formula.evalAll (R21AC0Formula.negFormList (c :: t)) x =
              !(R21AC0Formula.gate true (c :: t)).eval x := fun x => by
            have := R21AC0Formula.eval_negForm (.gate true (c :: t)) x
            simpa using this
          have hdc : dnfSize (fun x => !(R21AC0Formula.gate true (c :: t)).eval x) ≤ 1 := by
            cases hl : litsToClause (ac0LitsToPairs (R21AC0Formula.negFormList (c :: t))) with
            | none =>
                have hzero := (litsToClause_spec _).1 hl
                refine (dnfSize_le (F := []) fun x => ?_).trans (Nat.zero_le 1)
                symm; rw [← hev x, evalAll_ac0LitsToPairs _ hall_neg x, hzero x]; simp [R21DNF.eval]
            | some C =>
                have hC := (litsToClause_spec _).2 C hl
                refine dnfSize_le (F := [C]) fun x => ?_
                symm; rw [← hev x, evalAll_ac0LitsToPairs _ hall_neg x, ← hC x]; simp [R21DNF.eval]
          have hgc1 : (R21AC0Formula.gate true (c :: t)).gate1Count = 1 := by simp [hall]
          rw [hgc1, cnfSizeAC0_eq_cnfSize hnc'.1, cnfSize_eq_dnfSize_not]
          exact hdc
        · refine (min_le_left _ _).trans ?_
          have hgc : (R21AC0Formula.gate true (c :: t)).gate1Count =
              c.gate1Count + R21AC0Formula.gate1CountList t := by
            simp [hall]
          have hc_bound : ∀ g ∈ (c :: t),
              ∃ F : R21DNF n, (∀ x, F.eval x = g.eval x) ∧ F.length ≤ g.gate1Count := by
            intro g hg
            have hg_alt := R21AC0Formula.isAlternating_mem halt' hg
            have hg_dep : g.depth ≤ 1 := by
              have h1 := R21AC0Formula.depthList_add_one_le true (cs := c :: t) (by simp)
              have h2 := R21AC0Formula.depth_le_depthList hg
              omega
            cases g with
            | lit i pos =>
                refine ⟨[fun j => if j = i then some pos else none], fun x => ?_, by simp⟩
                simp [R21DNF.eval, Clause.eval]
                cases pos <;> simp
            | gate b gs =>
                have hb_false : b = false := by
                  have := hg_alt.2 b gs rfl; cases b <;> simp at this ⊢
                subst hb_false
                cases gs with
                | nil =>
                    obtain ⟨x, hx⟩ := hnc'.2
                    exfalso
                    have hmem : R21AC0Formula.evalAny (c :: t) x = true := by
                      rw [R21AC0Formula.evalAny_eq_any, List.any_eq_true]
                      exact ⟨.gate false [], hg, by simp⟩
                    change (R21AC0Formula.gate true (c :: t)).eval x = true at hmem
                    rw [hmem] at hx; cases hx
                | cons a as =>
                    have has_dep : ∀ z ∈ (a :: as), z.depth = 0 := by
                      intro z hz
                      have h1 := R21AC0Formula.depthList_add_one_le false (cs := a :: as)
                        (by simp)
                      have h2 := R21AC0Formula.depth_le_depthList hz
                      omega
                    by_cases hall_g : R21AC0Formula.allLits (a :: as) = true
                    · cases hl : litsToClause (ac0LitsToPairs (a :: as)) with
                      | none =>
                          refine ⟨[], fun x => ?_, Nat.zero_le _⟩
                          simp only [R21DNF.eval, List.any_nil, R21AC0Formula.eval_gate_false]
                          symm; rw [evalAll_ac0LitsToPairs _ hall_g x, (litsToClause_spec _).1 hl x]
                      | some C =>
                          refine ⟨[C], fun x => ?_, by simp [hall_g]⟩
                          simp only [R21DNF.eval, List.any_cons, List.any_nil, Bool.or_false,
                            R21AC0Formula.eval_gate_false]
                          rw [evalAll_ac0LitsToPairs _ hall_g x, (litsToClause_spec _).2 C hl x]
                    · have hex_z : ∃ z ∈ (a :: as), z.isLit = false := by
                        by_contra hno; push Not at hno
                        exact hall_g (List.all_eq_true.mpr fun z hz => by
                          cases hz' : z.isLit <;> [exact absurd hz' (hno z hz); rfl])
                      obtain ⟨z, hz_mem, hz_notlit⟩ := hex_z
                      have hz_dep := has_dep z hz_mem
                      cases z with
                      | lit _ _ => simp [R21AC0Formula.isLit] at hz_notlit
                      | gate bz zgs =>
                          have hbz : bz = true := by
                            have := (R21AC0Formula.isAlternating_mem hg_alt.1 hz_mem).2 bz zgs rfl
                            cases bz <;> simp at this ⊢
                          subst hbz
                          cases zgs with
                          | nil =>
                              refine ⟨[], fun x => ?_, Nat.zero_le _⟩
                              symm
                              simp only [R21DNF.eval, List.any_nil, R21AC0Formula.eval_gate_false]
                              rw [R21AC0Formula.evalAll_eq_all, Bool.eq_false_iff, ne_eq,
                                List.all_eq_true]
                              intro hall'
                              have hf := hall' (.gate true []) hz_mem
                              simp at hf
                          | cons w ws =>
                              simp at hz_dep
          have hfold : ∀ l : List (R21AC0Formula n),
              (∀ g ∈ l, ∃ F : R21DNF n, (∀ x, F.eval x = g.eval x) ∧ F.length ≤ g.gate1Count) →
              ∃ F : R21DNF n, (∀ x, F.eval x = R21AC0Formula.evalAny l x) ∧
                F.length ≤ R21AC0Formula.gate1CountList l := by
            intro l hl
            induction l with
            | nil => exact ⟨[], fun _ => by simp [R21DNF.eval], le_rfl⟩
            | cons g gs ih =>
                obtain ⟨Fg, hFg, hlg⟩ := hl g List.mem_cons_self
                obtain ⟨Fgs, hFgs, hlgs⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
                refine ⟨Fg ++ Fgs, fun x => ?_, ?_⟩
                · simp only [R21DNF.eval, List.any_append, R21AC0Formula.evalAny_cons]
                  rw [← R21DNF.eval, ← R21DNF.eval, hFg x, hFgs x]
                · simp only [List.length_append, R21AC0Formula.gate1CountList_cons]; omega
          obtain ⟨F, hF, hlen⟩ := hfold (c :: t) hc_bound
          have hne : ¬ (∀ x, (R21AC0Formula.gate true (c :: t)).eval x = true) := by
            obtain ⟨x, hx⟩ := hnc'.2; exact fun h => by rw [h x] at hx; cases hx
          calc dnfSizeAC0 (R21AC0Formula.gate true (c :: t)).eval
              = dnfSize (R21AC0Formula.gate true (c :: t)).eval := dnfSizeAC0_eq_dnfSize hne
            _ ≤ F.length := dnfSize_le fun x => hF x
            _ ≤ R21AC0Formula.gate1CountList (c :: t) := hlen
            _ = (R21AC0Formula.gate true (c :: t)).gate1Count := by
                  rw [R21AC0Formula.gate1CountList_cons, hgc]
  cases φ with
  | lit i pos =>
      refine (min_le_left _ _).trans ?_
      simp only [R21AC0Formula.gate1Count_lit]
      have hdle : dnfSize (R21AC0Formula.lit i pos).eval ≤ 1 :=
        dnfSize_le (F := [fun j => if j = i then some pos else none]) fun x => by
          simp [R21DNF.eval, Clause.eval]
          cases pos <;> simp
      have hne : ¬ (∀ x, (R21AC0Formula.lit i pos).eval x = true) := by
        obtain ⟨x, hx⟩ := hnonconst.2; exact fun h => by rw [h x] at hx; cases hx
      rw [dnfSizeAC0_eq_dnfSize hne]
      exact hdle
  | gate isOr cs =>
      cases isOr
      · have hneg_nc : (∃ x, (R21AC0Formula.gate false cs).negForm.eval x = true) ∧
            (∃ x, (R21AC0Formula.gate false cs).negForm.eval x = false) := by
          obtain ⟨xt, hxt⟩ := hnonconst.1
          obtain ⟨xf, hxf⟩ := hnonconst.2
          exact ⟨⟨xf, by rw [R21AC0Formula.eval_negForm, hxf]; rfl⟩,
            ⟨xt, by rw [R21AC0Formula.eval_negForm, hxt]; rfl⟩⟩
        have hnf : R21AC0Formula.gate true (R21AC0Formula.negFormList cs) =
            (R21AC0Formula.gate false cs).negForm := by simp
        have hres := helper (R21AC0Formula.negFormList cs)
          (by rw [hnf]; exact (R21AC0Formula.isAlternating_negForm _).trans halt)
          (by rw [hnf, R21AC0Formula.depth_negForm]; exact hd)
          hneg_nc
        change min (dnfSizeAC0 (R21AC0Formula.gate false cs).negForm.eval)
            (cnfSizeAC0 (R21AC0Formula.gate false cs).negForm.eval) ≤
          (R21AC0Formula.gate false cs).negForm.gate1Count at hres
        have hgc : (R21AC0Formula.gate false cs).negForm.gate1Count =
            (R21AC0Formula.gate false cs).gate1Count := R21AC0Formula.gate1Count_negForm _
        have hd_eq : dnfSizeAC0 (R21AC0Formula.gate false cs).negForm.eval =
            cnfSizeAC0 (R21AC0Formula.gate false cs).eval := by
          unfold cnfSizeAC0
          congr 1; funext x; exact R21AC0Formula.eval_negForm _ x
        have hc_eq : cnfSizeAC0 (R21AC0Formula.gate false cs).negForm.eval =
            dnfSizeAC0 (R21AC0Formula.gate false cs).eval := by
          unfold cnfSizeAC0
          congr 1; funext x; rw [R21AC0Formula.eval_negForm, Bool.not_not]
        rw [hd_eq, hc_eq, hgc, min_comm] at hres
        exact hres
      · exact helper cs halt hd hnonconst

/-- **Exact Depth-2 Identity (`F_2 = min(dnfSizeAC0, cnfSizeAC0) = min(dnfSize, cnfSize)`):**
for every Boolean function `f : (Fin n → Bool) → Bool`. -/
theorem ac0Gate1SizeDepth_two_eq_min {n : Nat} (f : (Fin n → Bool) → Bool) :
    ac0Gate1SizeDepth 2 f = min (dnfSizeAC0 f) (cnfSizeAC0 f) ∧
      ac0Gate1SizeDepth 2 f = min (dnfSize f) (cnfSize f) := by
  have hf_f2_le_dnf : ¬ (∀ x, f x = true) → ac0Gate1SizeDepth 2 f ≤ dnfSizeAC0 f := by
    intro hne
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
    have hx : ∃ x, F.eval x = false := by
      push Not at hne; obtain ⟨x, hx⟩ := hne
      exact ⟨x, (hF x).trans (Bool.eq_false_iff.mpr hx)⟩
    have hs := dnfToAC0_spec F hx
    have hle := ac0Gate1SizeDepth_le hs.1 hs.2.1 (fun x => (hs.2.2.1 x).trans (hF x))
    rw [dnfSizeAC0_eq_dnfSize hne, ← hlen]
    exact hle.trans hs.2.2.2
  have heq_ac0 : ac0Gate1SizeDepth 2 f = min (dnfSizeAC0 f) (cnfSizeAC0 f) := by
    by_cases ht : ∀ x, f x = true
    · have h0 : ac0Gate1SizeDepth 2 f = 0 :=
        Nat.eq_zero_of_le_zero (ac0Gate1SizeDepth_le (φ := .gate false []) (by simp) (by simp)
          fun x => (ht x).symm)
      have hnf : ¬ (∀ x, (!f x) = true) := fun h => by
        have := h (fun _ => false); simp [ht (fun _ => false)] at this
      have hc0 : cnfSizeAC0 f = 0 := by
        unfold cnfSizeAC0
        rw [dnfSizeAC0_eq_dnfSize hnf]
        exact Nat.eq_zero_of_le_zero (dnfSize_le (F := []) fun x => by simp [R21DNF.eval, ht x])
      rw [h0, hc0, Nat.min_zero]
    · by_cases hf : ∀ x, f x = false
      · have h0 : ac0Gate1SizeDepth 2 f = 0 :=
          Nat.eq_zero_of_le_zero (ac0Gate1SizeDepth_le (φ := .gate true []) (by simp) (by simp)
            fun x => (hf x).symm)
        have hnf : ¬ (∀ x, f x = true) := fun h => by
          have := h (fun _ => false); rw [hf (fun _ => false)] at this; cases this
        have hd0 : dnfSizeAC0 f = 0 := by
          rw [dnfSizeAC0_eq_dnfSize hnf]
          exact Nat.eq_zero_of_le_zero (dnfSize_le (F := []) fun x => (hf x).symm)
        rw [h0, hd0, Nat.zero_min]
      · apply Nat.le_antisymm
        · refine le_min (hf_f2_le_dnf ht) ?_
          have hnf : ¬ (∀ x, (!f x) = true) := fun h => by
            apply hf; intro x; have := h x; cases hfx : f x <;> simp_all
          have h2 : ac0Gate1SizeDepth 2 (fun x => !f x) ≤ dnfSizeAC0 (fun x => !f x) := by
            obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x => !f x)
            have hx : ∃ x, F.eval x = false := by
              push Not at hnf; obtain ⟨x, hx⟩ := hnf
              exact ⟨x, (hF x).trans (Bool.eq_false_iff.mpr hx)⟩
            have hs := dnfToAC0_spec F hx
            have hle := ac0Gate1SizeDepth_le hs.1 hs.2.1 (fun x => (hs.2.2.1 x).trans (hF x))
            rw [dnfSizeAC0_eq_dnfSize hnf, ← hlen]
            exact hle.trans hs.2.2.2
          rw [(ac0_size_not (by decide : 2 ≤ 2) f).2.1] at h2
          exact h2
        · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth (by decide : 2 ≤ 2) f
          have hnc : (∃ x, φ.eval x = true) ∧ (∃ x, φ.eval x = false) := by
            push Not at ht hf
            obtain ⟨xf, hxf⟩ := ht
            obtain ⟨xt, hxt⟩ := hf
            exact ⟨⟨xt, (he xt).trans (Bool.eq_true_of_not_eq_false hxt)⟩,
              ⟨xf, (he xf).trans (Bool.eq_false_iff.mpr hxf)⟩⟩
          have hmin := ac0_depth2_min_dnf_cnf φ ha hd hnc
          have heq1 : dnfSizeAC0 φ.eval = dnfSizeAC0 f := by
            congr 1; funext x; exact he x
          have heq2 : cnfSizeAC0 φ.eval = cnfSizeAC0 f := by
            congr 1; funext x; exact he x
          rw [heq1, heq2, hsz] at hmin
          exact hmin
  refine ⟨heq_ac0, ?_⟩
  rw [heq_ac0]
  by_cases ht : ∀ x, f x = true
  · have hc0 : cnfSize f = 0 :=
      Nat.eq_zero_of_le_zero (by
        rw [cnfSize_eq_dnfSize_not]
        exact dnfSize_le (F := []) fun x => by simp [R21DNF.eval, ht x])
    have hnf : ¬ (∀ x, (!f x) = true) := fun h => by
      have := h (fun _ => false); simp [ht (fun _ => false)] at this
    have hca0 : cnfSizeAC0 f = 0 := by
      unfold cnfSizeAC0; rw [dnfSizeAC0_eq_dnfSize hnf, ← cnfSize_eq_dnfSize_not, hc0]
    simp [hc0, hca0]
  · by_cases hf : ∀ x, f x = false
    · have hd0 : dnfSize f = 0 := Nat.eq_zero_of_le_zero (dnfSize_le (F := []) fun x => (hf x).symm)
      have hda0 : dnfSizeAC0 f = 0 := by
        rw [dnfSizeAC0_eq_dnfSize ht, hd0]
      simp [hd0, hda0]
    · have hxt : ∃ x, f x = true := by
        push Not at hf; obtain ⟨x, hx⟩ := hf
        exact ⟨x, Bool.eq_true_of_not_eq_false hx⟩
      rw [dnfSizeAC0_eq_dnfSize ht, cnfSizeAC0_eq_cnfSize hxt]

/-- **`[R21-E8]` Audit Witness — Non-Alternating Depth-2 Formulas Can Strictly Beat `min(DNF, CNF)`:**
On `f(x₀..x₅) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ x₄ ∨ x₅`, allowing a non-alternating `OR`-child inside a
depth-2 `OR`-root gives `φ = OR(AND(x₀, x₁), AND(x₂, x₃), OR(x₄, x₅))` with `depth = 2` and
`gate1Count = 3`, whereas `dnfSize f = 4` and `cnfSize f = 4`, so `min(DNF(f), CNF(f)) = 4 > 3`.
Hence `F_2 = min{DNF, CNF}` in Definition 15 holds for alternating (same-polarity merged) `AC⁰`
formulas. -/
theorem r21_nonalternating_f2_counterexample :
    let φ : R21AC0Formula 6 := .gate true
      [.gate false [.lit 0 true, .lit 1 true],
       .gate false [.lit 2 true, .lit 3 true],
       .gate true [.lit 4 true, .lit 5 true]]
    φ.depth = 2 ∧ φ.gate1Count = 3 ∧
      4 ≤ dnfSize φ.eval ∧ 4 ≤ cnfSize φ.eval ∧ φ.gate1Count < min (dnfSize φ.eval) (cnfSize φ.eval) := by
  let φ : R21AC0Formula 6 := .gate true
    [.gate false [.lit 0 true, .lit 1 true],
     .gate false [.lit 2 true, .lit 3 true],
     .gate true [.lit 4 true, .lit 5 true]]
  have hdep : φ.depth = 2 := by simp [φ]
  have hgc : φ.gate1Count = 3 := by simp [φ, R21AC0Formula.allLits, R21AC0Formula.isLit]
  have hzero : φ.eval (fun _ => false) = false := by simp [φ]
  have hdnf_ge : 4 ≤ dnfSize φ.eval := by
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf φ.eval
    rw [← hlen]
    let v : Fin 4 → Fin 6 → Bool
      | 0 => ![true, true, false, false, false, false]
      | 1 => ![false, false, true, true, false, false]
      | 2 => ![false, false, false, false, true, false]
      | 3 => ![false, false, false, false, false, true]
    have hv_true : ∀ r : Fin 4, F.eval (v r) = true := fun r => by
      rw [hF]; fin_cases r <;> simp [φ, v]
    have hv_disj : ∀ r s : Fin 4, r ≠ s → ∀ i : Fin 6, v r i = true → v s i = false := by
      intro r s hrs i hri
      fin_cases r <;> fin_cases s <;> fin_cases i <;> simp [v] at hrs hri ⊢
    have hpick : ∀ r : Fin 4, ∃ C ∈ F, C.eval (v r) = true := fun r =>
      List.any_eq_true.mp (hv_true r)
    choose cls hcls_mem hcls_eval using hpick
    have hinj : Function.Injective cls := by
      intro r s hrs
      by_contra hne
      have hc0 : (cls r).eval (fun _ => false) = true := by
        rw [Clause.eval_eq_true_iff]
        intro i b hib
        have hri := ((Clause.eval_eq_true_iff _ _).mp (hcls_eval r)) i b hib
        have hsi := ((Clause.eval_eq_true_iff _ _).mp (hrs ▸ hcls_eval s)) i b hib
        cases hb : b
        · rfl
        · subst hb
          have := hv_disj r s hne i hri
          rw [this] at hsi; cases hsi
      have hFz : F.eval (fun _ => false) = true :=
        List.any_eq_true.mpr ⟨cls r, hcls_mem r, hc0⟩
      rw [hF, hzero] at hFz; cases hFz
    have hidx : ∀ r : Fin 4, ∃ i : Fin F.length, F[i] = cls r := fun r => by
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp (hcls_mem r)
      exact ⟨⟨k, hk⟩, hke⟩
    choose idx hidx using hidx
    have hinj_idx : Function.Injective idx := fun r s h =>
      hinj (by rw [← hidx r, ← hidx s]; exact congrArg (fun k : Fin F.length => F[k]) h)
    have hcard := Fintype.card_le_of_injective idx hinj_idx
    simpa using hcard
  have hcnf_ge : 4 ≤ cnfSize φ.eval := by
    rw [cnfSize_eq_dnfSize_not]
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x => !φ.eval x)
    rw [← hlen]
    let w : Fin 4 → Fin 6 → Bool
      | 0 => ![false, true, false, true, false, false]
      | 1 => ![false, true, true, false, false, false]
      | 2 => ![true, false, false, true, false, false]
      | 3 => ![true, false, true, false, false, false]
    have hw_true : ∀ r : Fin 4, F.eval (w r) = true := fun r => by
      rw [hF]; fin_cases r <;> simp [φ, w]
    have hpair_bad : ∀ r s : Fin 4, r ≠ s →
        ∃ u : Fin 6 → Bool, (∀ i, w r i = w s i → u i = w r i) ∧ φ.eval u = true := by
      intro r s hrs
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · exact ⟨![false, true, true, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, false, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, false, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![false, true, true, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact absurd rfl hrs
      · exact ⟨![true, true, false, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, true, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, false, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, false, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact absurd rfl hrs
      · exact ⟨![true, false, true, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, false, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, true, true, false, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact ⟨![true, false, true, true, false, false],
          fun i h => by fin_cases i <;> simp_all [w], by simp [φ]⟩
      · exact absurd rfl hrs
    have hpick : ∀ r : Fin 4, ∃ C ∈ F, C.eval (w r) = true := fun r =>
      List.any_eq_true.mp (hw_true r)
    choose cls hcls_mem hcls_eval using hpick
    have hinj : Function.Injective cls := by
      intro r s hrs
      by_contra hne
      obtain ⟨u, hu_agree, hu_true⟩ := hpair_bad r s hne
      have hcu : (cls r).eval u = true := by
        rw [Clause.eval_eq_true_iff]
        intro i b hib
        have hri := ((Clause.eval_eq_true_iff _ _).mp (hcls_eval r)) i b hib
        have hsi := ((Clause.eval_eq_true_iff _ _).mp (hrs ▸ hcls_eval s)) i b hib
        have hagree : w r i = w s i := hri.trans hsi.symm
        exact (hu_agree i hagree).trans hri
      have hFu : F.eval u = true := List.any_eq_true.mpr ⟨cls r, hcls_mem r, hcu⟩
      rw [hF, hu_true] at hFu; cases hFu
    have hidx : ∀ r : Fin 4, ∃ i : Fin F.length, F[i] = cls r := fun r => by
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp (hcls_mem r)
      exact ⟨⟨k, hk⟩, hke⟩
    choose idx hidx using hidx
    have hinj_idx : Function.Injective idx := fun r s h =>
      hinj (by rw [← hidx r, ← hidx s]; exact congrArg (fun k : Fin F.length => F[k]) h)
    have hcard := Fintype.card_le_of_injective idx hinj_idx
    simpa using hcard
  have hlt : 3 < min (dnfSize φ.eval) (cnfSize φ.eval) := lt_min (by omega) (by omega)
  exact ⟨hdep, hgc, hdnf_ge, hcnf_ge, by rw [hgc]; exact hlt⟩

/-! ## Section 2: `Corollary 16` (`𝔼[F_2(f ↾ R_p) + 1] ≤ (F_2(f) + 1)^{γ(p)}`) -/

/-- **Corollary 16 (Rossman 2021):**
For every Boolean function `f : (Fin n → Bool) → Bool` and every `p ∈ [0, 1]`,
`𝔼[F_2(f ↾ R_p) + 1] ≤ (F_2(f) + 1)^{γ(p)}`.
Holds unconditionally for all `f` (including constants `0` and `1`) via `[R21-E7]` and
`ac0Gate1SizeDepth_two_eq_min`. -/
theorem rossman21_corollary16_f2 {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
      (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma p := by
  have heq_f := (ac0Gate1SizeDepth_two_eq_min f).1
  rw [heq_f]
  by_cases hle : dnfSizeAC0 f ≤ cnfSizeAC0 f
  · rw [min_eq_left hle]
    have hpt : ∀ ρ : Restriction n,
        (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ) ≤
          (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ) := by
      intro ρ
      have hρ := (ac0Gate1SizeDepth_two_eq_min (restrictEval f ρ)).1
      exact_mod_cast Nat.succ_le_succ (hρ.symm ▸ min_le_left _ _)
    exact (restrExpect_mono hp0 hp1 hpt).trans (rossman21_theorem3_dnfAC0 f hp0 hp1)
  · have hlt : cnfSizeAC0 f ≤ dnfSizeAC0 f := Nat.le_of_not_ge hle
    rw [min_eq_right hlt]
    have hpt : ∀ ρ : Restriction n,
        (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ) ≤
          (cnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ) := by
      intro ρ
      have hρ := (ac0Gate1SizeDepth_two_eq_min (restrictEval f ρ)).1
      exact_mod_cast Nat.succ_le_succ (hρ.symm ▸ min_le_right _ _)
    exact (restrExpect_mono hp0 hp1 hpt).trans (rossman21_theorem3_cnfAC0 f hp0 hp1)

/-! ## Section 3: `[R21-E5]` Exact Clause Expectation and `Lemma 17` (`𝔼[L_d(f ↾ R_{1/2})] ≤ F_d(f)`) -/

/-- Exact weighted binomial sum identity:
`∑_{j=0}^k j · C(k, j) · a^j · b^{k-j} = k · a · (a + b)^{k - 1}` for all `1 ≤ k`. -/
theorem sum_choose_mul_rpow {k : Nat} (hk : 1 ≤ k) (a b : ℝ) :
    ∑ j ∈ Finset.range (k + 1),
        (j : ℝ) * (Nat.choose k j : ℝ) * a ^ j * b ^ (k - j) =
      (k : ℝ) * a * (a + b) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((i + 1 : Nat) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) * a ^ (i + 1) * b ^ (m + 1 - (i + 1)) =
        ((m + 1 : Nat) : ℝ) * a * ((Nat.choose m i : ℝ) * a ^ i * b ^ (m - i)) := by
    intro i _
    have hch : (i + 1) * Nat.choose (m + 1) (i + 1) = (m + 1) * Nat.choose m i := by
      rw [Nat.mul_comm, Nat.add_one_mul_choose_eq, Nat.mul_comm]
    have hchR : ((i + 1 : Nat) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) =
        ((m + 1 : Nat) : ℝ) * (Nat.choose m i : ℝ) := by exact_mod_cast hch
    have hsub : m + 1 - (i + 1) = m - i := by omega
    rw [hsub, pow_succ]
    calc ((i + 1 : Nat) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ) * (a ^ i * a) * b ^ (m - i)
        = (((i + 1 : Nat) : ℝ) * (Nat.choose (m + 1) (i + 1) : ℝ)) * (a ^ i * a * b ^ (m - i)) := by
            ring
      _ = (((m + 1 : Nat) : ℝ) * (Nat.choose m i : ℝ)) * (a ^ i * a * b ^ (m - i)) := by
            rw [hchR]
      _ = ((m + 1 : Nat) : ℝ) * a * ((Nat.choose m i : ℝ) * a ^ i * b ^ (m - i)) := by
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_pow]
  have hadd : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * a ^ i * b ^ (m - i)) =
      ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) * (Nat.choose m i : ℝ) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [← hadd]

/-- Surviving literal count of a conjunctive `Clause n` under `ρ` (`0` if `ρ` falsifies `C`). -/
noncomputable def clauseAliveLits {n : Nat} (C : Clause n) (ρ : Restriction n) : Nat :=
  letI := Classical.dec (∃ i b, C i = some b ∧ ρ i = some (!b))
  if (∃ i b, C i = some b ∧ ρ i = some (!b)) then 0
  else (C.vars.filter (fun i => ρ i = none)).card

/-- **`[R21-E5]` Exact Expected Leaf-Size of a Depth-1 `AND_k` Clause under `R_p`:**
For any consistent conjunctive clause `C` of width `k ≥ 1` and any `p : ℝ`,
`𝔼_{ρ ~ R_p}[clauseAliveLits C ρ] = k · p · ((1 + p) / 2)^{k - 1}`. -/
theorem clauseAliveLits_expect {n : Nat} (C : Clause n) (hk : 1 ≤ C.width) (p : ℝ) :
    restrExpect p (fun ρ => (clauseAliveLits C ρ : ℝ)) =
      (C.width : ℝ) * p * ((1 + p) / 2) ^ (C.width - 1) := by
  classical
  let E : Restriction n → Prop := fun ρ => ∀ i ∈ C.vars, ρ i = none ∨ ρ i = C i
  have hval : ∀ ρ : Restriction n,
      (clauseAliveLits C ρ : ℝ) =
        if E ρ then ((C.vars.filter (fun i => ρ i = none)).card : ℝ) else 0 := by
    intro ρ
    unfold clauseAliveLits
    by_cases hkill : ∃ i b, C i = some b ∧ ρ i = some (!b)
    · have hnE : ¬ E ρ := by
        intro hE
        obtain ⟨i, b, hCi, hρi⟩ := hkill
        have hi : i ∈ C.vars := by simp [Clause.vars, hCi]
        rcases hE i hi with hnone | hmatch
        · rw [hnone] at hρi; cases hρi
        · rw [hmatch, hCi] at hρi; cases b <;> cases hρi
      simp only [hkill, ↓reduceIte, hnE, Nat.cast_zero]
    · have hE : E ρ := by
        intro i hi
        cases hCi : C i with
        | none => simp [Clause.vars, hCi] at hi
        | some b =>
            cases hρi : ρ i with
            | none => exact Or.inl rfl
            | some b' =>
                right
                by_cases hbb : b' = b
                · simp [hbb]
                · exfalso; apply hkill
                  refine ⟨i, b, hCi, ?_⟩
                  cases b <;> cases b' <;> simp at hbb ⊢ <;> exact hρi
      simp only [hkill, ↓reduceIte, hE]
  have hsum_eq : restrExpect p (fun ρ => (clauseAliveLits C ρ : ℝ)) =
      ∑ S ∈ C.vars.powerset, (S.card : ℝ) *
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
          E ρ ∧ C.vars.filter (fun i => ρ i = none) = S), restrWeight p ρ := by
    unfold restrExpect
    simp_rw [hval]
    have hpart : ∀ ρ : Restriction n,
        (if E ρ then restrWeight p ρ * ((C.vars.filter (fun i => ρ i = none)).card : ℝ) else 0) =
          ∑ S ∈ C.vars.powerset,
            if (E ρ ∧ C.vars.filter (fun i => ρ i = none) = S) then
              (S.card : ℝ) * restrWeight p ρ
            else 0 := by
      intro ρ
      by_cases hE : E ρ
      · simp only [hE, ↓reduceIte]
        rw [Finset.sum_eq_single (C.vars.filter (fun i => ρ i = none))]
        · simp [mul_comm]
        · intro S _ hSne; simp [Ne.symm hSne]
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      · simp only [hE, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero; intro S _
        simp
    calc ∑ ρ : Restriction n,
          restrWeight p ρ *
            (if E ρ then ((C.vars.filter (fun i => ρ i = none)).card : ℝ) else 0)
        = ∑ ρ : Restriction n,
            if E ρ then restrWeight p ρ * ((C.vars.filter (fun i => ρ i = none)).card : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> ring
      _ = ∑ ρ : Restriction n, ∑ S ∈ C.vars.powerset,
            if (E ρ ∧ C.vars.filter (fun i => ρ i = none) = S) then
              (S.card : ℝ) * restrWeight p ρ
            else 0 := Finset.sum_congr rfl fun ρ _ => hpart ρ
      _ = ∑ S ∈ C.vars.powerset, ∑ ρ : Restriction n,
            if (E ρ ∧ C.vars.filter (fun i => ρ i = none) = S) then
              (S.card : ℝ) * restrWeight p ρ
            else 0 := Finset.sum_comm
      _ = ∑ S ∈ C.vars.powerset, (S.card : ℝ) *
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
              E ρ ∧ C.vars.filter (fun i => ρ i = none) = S), restrWeight p ρ := by
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> ring
  have hfiber : ∀ S ∈ C.vars.powerset,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
        E ρ ∧ C.vars.filter (fun i => ρ i = none) = S), restrWeight p ρ =
        p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) := by
    intro S hS
    have hSc : S ⊆ C.vars := Finset.mem_powerset.mp hS
    let w : Fin n → Option Bool → ℝ := fun i o =>
      if i ∈ S then (if o = none then p else 0)
      else if i ∈ C.vars then (if o = C i then (1 - p) / 2 else 0)
      else coordWeight p o
    have hprod_sum :
        (∑ ρ : Restriction n, ∏ i : Fin n, w i (ρ i)) =
          p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) := by
      rw [← Fintype.prod_sum (fun i o => w i o)]
      have hcoord : ∀ i : Fin n, (∑ o : Option Bool, w i o) =
          (if i ∈ S then p else if i ∈ C.vars then (1 - p) / 2 else 1) := by
        intro i
        by_cases hiS : i ∈ S
        · have hne : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
            decide
          rw [hne]; simp [w, hiS]
        · by_cases hiC : i ∈ C.vars
          · cases hCi : C i with
            | none => simp [Clause.vars, hCi] at hiC
            | some b =>
                have hne : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
                  decide
                rw [hne]
                cases b <;> simp [w, hiS, hiC, hCi]
          · simp only [w, hiS, hiC]; exact sum_coordWeight p
      simp_rw [hcoord]
      have hdisj : Disjoint S (C.vars \ S) := disjoint_sdiff_self_right
      have hunion : S ∪ (C.vars \ S) = C.vars := Finset.union_sdiff_of_subset hSc
      have hsplit : (Finset.univ : Finset (Fin n)) =
          (S ∪ (C.vars \ S)) ∪ (Finset.univ \ C.vars) := by
        rw [hunion]; exact (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
      have hf1 : ∀ i ∈ S, (if i ∈ S then p else if i ∈ C.vars then (1 - p) / 2 else 1) = p :=
        fun i hi => by simp [hi]
      have hf2 : ∀ i ∈ C.vars \ S,
          (if i ∈ S then p else if i ∈ C.vars then (1 - p) / 2 else 1) = (1 - p) / 2 :=
        fun i hi => by
          obtain ⟨hiC, hiS⟩ := Finset.mem_sdiff.mp hi
          simp [hiC, hiS]
      have hf3 : ∀ i ∈ Finset.univ \ C.vars,
          (if i ∈ S then p else if i ∈ C.vars then (1 - p) / 2 else 1) = 1 :=
        fun i hi => by
          obtain ⟨_, hiC⟩ := Finset.mem_sdiff.mp hi
          have hiS : i ∉ S := fun h => hiC (hSc h)
          simp [hiS, hiC]
      have hdisj_all : Disjoint (S ∪ (C.vars \ S)) (Finset.univ \ C.vars) := by
        rw [hunion]; exact disjoint_sdiff_self_right
      rw [hsplit, Finset.prod_union hdisj_all, Finset.prod_union hdisj]
      rw [Finset.prod_congr rfl hf1, Finset.prod_congr rfl hf2, Finset.prod_congr rfl hf3]
      simp only [Finset.prod_const, one_pow, mul_one, Finset.card_sdiff_of_subset hSc]
      rfl
    rw [← hprod_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ρ _
    by_cases hcond : E ρ ∧ C.vars.filter (fun i => ρ i = none) = S
    · simp only [hcond]
      unfold restrWeight
      apply Finset.prod_congr rfl; intro i _
      dsimp only [w]
      by_cases hiS : i ∈ S
      · have hi_mem := hcond.2 ▸ hiS
        have hnone : ρ i = none := (Finset.mem_filter.mp hi_mem).2
        simp [hiS, hnone, coordWeight]
      · by_cases hiC : i ∈ C.vars
        · have hnot_none : ρ i ≠ none := by
            intro hnone
            exact hiS (hcond.2 ▸ Finset.mem_filter.mpr ⟨hiC, hnone⟩)
          have hmatch : ρ i = C i := by
            rcases hcond.1 i hiC with h0 | h1
            · exact absurd h0 hnot_none
            · exact h1
          cases hCi : C i with
          | none => simp [Clause.vars, hCi] at hiC
          | some b => simp [hiS, hiC, hmatch, hCi, coordWeight]
        · simp [hiS, hiC]
    · simp only [hcond, ↓reduceIte]
      symm
      have hex : ∃ i : Fin n, w i (ρ i) = 0 := by
        by_contra hnz
        push Not at hnz
        apply hcond
        refine ⟨?_, ?_⟩
        · intro i hiC
          have hni := hnz i
          dsimp only [w] at hni
          by_cases hiS : i ∈ S
          · left
            by_contra hne
            apply hni; simp [hiS, hne]
          · right
            by_contra hne
            apply hni; simp [hiS, hiC, hne]
        · ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiC, hnone⟩
            by_contra hiS
            have hni := hnz i
            dsimp only [w] at hni
            cases hCi : C i with
            | none => simp [Clause.vars, hCi] at hiC
            | some b => apply hni; simp [hiS, hiC, hnone, hCi]
          · intro hiS
            refine ⟨hSc hiS, ?_⟩
            have hni := hnz i
            dsimp only [w] at hni
            by_contra hne
            apply hni; simp [hiS, hne]
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hsum_eq]
  have hpow : (∑ S ∈ C.vars.powerset,
      (S.card : ℝ) * (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
        E ρ ∧ C.vars.filter (fun i => ρ i = none) = S), restrWeight p ρ)) =
      ∑ S ∈ C.vars.powerset, (S.card : ℝ) * p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) := by
    apply Finset.sum_congr rfl; intro S hS
    rw [hfiber S hS]; ring
  rw [hpow]
  have hfib : (∑ j ∈ Finset.range (C.width + 1),
      ∑ S ∈ C.vars.powersetCard j,
        (S.card : ℝ) * p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card)) =
      ∑ S ∈ C.vars.powerset, (S.card : ℝ) * p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) := by
    have hsplit_eq : ∀ j : Nat,
        C.vars.powersetCard j = C.vars.powerset.filter (fun S => S.card = j) := fun j =>
      Finset.ext fun S => by simp [Finset.mem_powersetCard, Finset.mem_powerset]
    simp_rw [hsplit_eq]
    exact Finset.sum_fiberwise_of_maps_to
      (fun S hS => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))) _
  rw [← hfib]
  have hrange : ∑ j ∈ Finset.range (C.width + 1),
      ∑ S ∈ C.vars.powersetCard j, (S.card : ℝ) * p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) =
      ∑ j ∈ Finset.range (C.width + 1),
        (j : ℝ) * (Nat.choose C.width j : ℝ) * p ^ j * ((1 - p) / 2) ^ (C.width - j) := by
    apply Finset.sum_congr rfl; intro j _
    have hconst : ∀ S ∈ C.vars.powersetCard j,
        (S.card : ℝ) * p ^ S.card * ((1 - p) / 2) ^ (C.width - S.card) =
          (j : ℝ) * p ^ j * ((1 - p) / 2) ^ (C.width - j) := fun S hS => by
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      show C.vars.card = C.width from rfl, nsmul_eq_mul]
    ring
  rw [hrange, sum_choose_mul_rpow hk p ((1 - p) / 2)]
  have h1p : p + (1 - p) / 2 = (1 + p) / 2 := by ring
  rw [h1p]

/-- **`[R21-E5]` Refutation of the Wrong Sign Printed in Lemma 17:**
At `k = 2` and `p = 1/2`, the true expectation is `2 · (1/2) · ((1 + 1/2)/2)^1 = 3/4`, whereas
Rossman's printed `k · p · ((1 - p)/2)^{k - 1}` evaluates to `1/4 ≠ 3/4`. -/
theorem r21_e5_binomial_counterexample :
    ∑ j ∈ Finset.range 3,
        (j : ℝ) * (Nat.choose 2 j : ℝ) * (1 / 2 : ℝ) ^ j * ((1 - 1 / 2 : ℝ) / 2) ^ (2 - j) =
      3 / 4 ∧
    (2 : ℝ) * (1 / 2 : ℝ) * ((1 - 1 / 2 : ℝ) / 2) ^ (2 - 1) = 1 / 4 ∧
    (1 / 4 : ℝ) ≠ 3 / 4 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := sum_choose_mul_rpow (k := 2) (by decide) (1 / 2 : ℝ) ((1 - 1 / 2 : ℝ) / 2)
  simpa using h.trans (by norm_num)

/-- Sharp supremum for `Lemma 17`: `(k / 2) · (3 / 4)^{k - 1} ≤ 27 / 32 < 1` for all `k ≥ 1`. -/
theorem r21_e5_half_clause_bound {k : Nat} (hk : 1 ≤ k) :
    (k : ℝ) * (1 / 2 : ℝ) * ((1 + 1 / 2 : ℝ) / 2) ^ (k - 1) ≤ 27 / 32 ∧
      (27 / 32 : ℝ) < 1 := by
  refine ⟨?_, by norm_num⟩
  have h34 : ((1 + 1 / 2 : ℝ) / 2) = 3 / 4 := by norm_num
  rw [h34]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  clear hk
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases m with _ | _ | _ | m'
      · norm_num
      · norm_num
      · norm_num
      · have hprev := ih (m' + 2) (by omega)
        have hstep : ((m' + 3 + 1 : Nat) : ℝ) * (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (m' + 3) ≤
            ((m' + 2 + 1 : Nat) : ℝ) * (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (m' + 2) := by
          rw [show m' + 3 = (m' + 2) + 1 by omega, pow_succ]
          have hlin : ((m' + 3 + 1 : Nat) : ℝ) * (3 / 4 : ℝ) ≤ ((m' + 2 + 1 : Nat) : ℝ) := by
            push_cast; linarith
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (m' + 2) := by positivity
          nlinarith
        exact hstep.trans hprev

-- Bound function on restrictions for a depth-1 `AC⁰` gate, normalizing duplicates and
-- contradictions via `litsToClause`.
private noncomputable def ac0ExpectBound {n : Nat} : R21AC0Formula n → Restriction n → Nat
  | .lit i _, ρ => if (ρ i).isNone then 1 else 0
  | .gate _ [], _ => 0
  | .gate false (c :: cs), ρ =>
      if R21AC0Formula.allLits (c :: cs) then
        match litsToClause (ac0LitsToPairs (c :: cs)) with
        | none => 0
        | some C => clauseAliveLits C ρ
      else ac0ExpectBound c ρ + ac0ExpectBoundList cs ρ
  | .gate true (c :: cs), ρ =>
      if R21AC0Formula.allLits (c :: cs) then
        match litsToClause (ac0LitsToPairs (R21AC0Formula.negFormList (c :: cs))) with
        | none => 0
        | some C => clauseAliveLits C ρ
      else ac0ExpectBound c ρ + ac0ExpectBoundList cs ρ
where
  ac0ExpectBoundList {n : Nat} : List (R21AC0Formula n) → Restriction n → Nat
    | [], _ => 0
    | c :: cs, ρ => ac0ExpectBound c ρ + ac0ExpectBoundList cs ρ

@[simp] private theorem ac0ExpectBound_lit {n : Nat} (i : Fin n) (pos : Bool)
    (ρ : Restriction n) :
    ac0ExpectBound (.lit i pos) ρ = if (ρ i).isNone then 1 else 0 := by
  rw [ac0ExpectBound]

@[simp] private theorem ac0ExpectBound_gate_nil {n : Nat} (isOr : Bool) (ρ : Restriction n) :
    ac0ExpectBound (.gate (n := n) isOr []) ρ = 0 := by
  rw [ac0ExpectBound]

@[simp] private theorem ac0ExpectBound_gate_false {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) (ρ : Restriction n) :
    ac0ExpectBound (.gate false (c :: cs)) ρ =
      if R21AC0Formula.allLits (c :: cs) then
        match litsToClause (ac0LitsToPairs (c :: cs)) with
        | none => 0
        | some C => clauseAliveLits C ρ
      else ac0ExpectBound c ρ + ac0ExpectBound.ac0ExpectBoundList cs ρ := by
  rw [ac0ExpectBound]

@[simp] private theorem ac0ExpectBound_gate_true {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) (ρ : Restriction n) :
    ac0ExpectBound (.gate true (c :: cs)) ρ =
      if R21AC0Formula.allLits (c :: cs) then
        match litsToClause (ac0LitsToPairs (R21AC0Formula.negFormList (c :: cs))) with
        | none => 0
        | some C => clauseAliveLits C ρ
      else ac0ExpectBound c ρ + ac0ExpectBound.ac0ExpectBoundList cs ρ := by
  rw [ac0ExpectBound]

@[simp] private theorem ac0ExpectBoundList_nil {n : Nat} (ρ : Restriction n) :
    ac0ExpectBound.ac0ExpectBoundList (n := n) [] ρ = 0 := by
  rw [ac0ExpectBound.ac0ExpectBoundList]

@[simp] private theorem ac0ExpectBoundList_cons {n : Nat} (c : R21AC0Formula n)
    (cs : List (R21AC0Formula n)) (ρ : Restriction n) :
    ac0ExpectBound.ac0ExpectBoundList (c :: cs) ρ =
      ac0ExpectBound c ρ + ac0ExpectBound.ac0ExpectBoundList cs ρ := by
  rw [ac0ExpectBound.ac0ExpectBoundList]

-- Structural induction witness for `Lemma 17`: every alternating `φ` admits an alternating
-- restriction formula `ψ(ρ)` computing `restrictEval φ.eval ρ` with `ψ.depth ≤ φ.depth` and
-- `ψ.leafSize ≤ ac0ExpectBound φ ρ`.
private theorem ac0ExpectBound_pointwise {n : Nat} :
    ∀ (φ : R21AC0Formula n) (_halt : φ.isAlternating = true) (ρ : Restriction n),
      ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ φ.depth ∧
        (∀ x, ψ.eval x = restrictEval φ.eval ρ x) ∧ ψ.leafSize ≤ ac0ExpectBound φ ρ := by
  have hclause_and : ∀ (cs : List (R21AC0Formula n)),
      R21AC0Formula.allLits cs = true → ∀ (ρ : Restriction n),
      ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ 1 ∧
        (∀ x, ψ.eval x = restrictEval (R21AC0Formula.evalAll cs) ρ x) ∧
        ψ.leafSize ≤ (match litsToClause (ac0LitsToPairs cs) with
          | none => 0
          | some C => clauseAliveLits C ρ) := by
    intro cs hall ρ
    cases hl : litsToClause (ac0LitsToPairs cs) with
    | none =>
        have hzero := (litsToClause_spec _).1 hl
        refine ⟨.gate true [], by simp, by simp, fun x => ?_, le_rfl⟩
        simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.evalAny_nil, restrictEval]
        symm; rw [evalAll_ac0LitsToPairs cs hall _, hzero _]
    | some C =>
        have hev := (litsToClause_spec _).2 C hl
        have hev' : ∀ x, restrictEval (R21AC0Formula.evalAll cs) ρ x =
            C.eval (fillRestr ρ x) := fun x =>
          (evalAll_ac0LitsToPairs cs hall _).trans (hev _).symm
        by_cases hkill : ∃ i b, C i = some b ∧ ρ i = some (!b)
        · have hf : ∀ x, C.eval (fillRestr ρ x) = false := fun x => by
            obtain ⟨i, b, hCi, hρi⟩ := hkill
            exact Clause.eval_fillRestr_false_of_not_consistent
              (fun hc => by have heq := hc i (!b) b hρi hCi; cases b <;> cases heq) x
          refine ⟨.gate true [], by simp, by simp, fun x => ?_, ?_⟩
          · rw [hev' x, hf x]; simp
          · simp only [R21AC0Formula.leafSize_gate, R21AC0Formula.leafSizeList_nil]
            unfold clauseAliveLits; split_ifs; exact le_rfl
        · let C' := C.restrict ρ
          let ψ := R21AC0Formula.gate false (clauseToAC0Lits C')
          have hcons : C.consistent ρ := fun i a b hρi hCi => by
            by_contra hab
            exact hkill ⟨i, b, hCi, by cases a <;> cases b <;> simp_all⟩
          have hψ_alt : ψ.isAlternating = true := by
            simp only [ψ, R21AC0Formula.isAlternating_gate]
            rw [R21AC0Formula.isAlternatingList_iff]
            intro a ha
            obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits
              (allLits_clauseToAC0Lits C') ha
            exact ⟨by simp, fun _ _ h => by cases h⟩
          have hψ_dep : ψ.depth ≤ 1 := by
            apply R21AC0Formula.depth_gate_le false
            intro a ha
            obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits
              (allLits_clauseToAC0Lits C') ha
            simp
          have hψ_eval : ∀ x, ψ.eval x = restrictEval (R21AC0Formula.evalAll cs) ρ x := by
            intro x
            rw [hev' x]
            simp only [ψ, R21AC0Formula.eval_gate_false]
            rw [eval_clauseToAC0Lits C' x, Clause.eval_restrict_of_consistent hcons x]
          have hψ_leaf : ψ.leafSize ≤ clauseAliveLits C ρ := by
            have hne_kill : clauseAliveLits C ρ = (C.vars.filter fun i => ρ i = none).card := by
              unfold clauseAliveLits; split_ifs; rfl
            rw [hne_kill]
            have hle : (clauseToAC0Lits C').length ≤
                (C.vars.filter fun i => ρ i = none).card := by
              have hsub : (List.finRange n).filterMap (fun i =>
                  (C' i).map fun b => R21AC0Formula.lit i b) =
                  ((List.finRange n).filter (fun i => decide (C' i ≠ none))).filterMap
                    (fun i => (C' i).map fun b => R21AC0Formula.lit i b) := by
                clear hψ_alt hψ_dep hψ_eval hev' hcons hev
                induction (List.finRange n) with
                | nil => rfl
                | cons i is ih =>
                    cases hCi : C' i <;> simp [hCi, ih]
              have hlen_fm : ∀ (l : List (Fin n))
                  (f : Fin n → Option (R21AC0Formula n)), (l.filterMap f).length ≤ l.length := by
                intro l f; induction l with
                | nil => rfl
                | cons i is ih => cases hfi : f i <;> simp [hfi] <;> omega
              calc (clauseToAC0Lits C').length
                  ≤ ((List.finRange n).filter (fun i => decide (C' i ≠ none))).length := by
                      rw [clauseToAC0Lits, hsub]; exact hlen_fm _ _
                _ ≤ (C.vars.filter fun i => ρ i = none).card := by
                      rw [← List.toFinset_card_of_nodup
                        ((List.nodup_finRange n).filter _)]
                      apply Finset.card_le_card
                      intro i hi
                      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
                        decide_eq_true_eq, true_and] at hi
                      simp only [Finset.mem_filter, Clause.vars, Finset.mem_univ, true_and]
                      cases hCi : C i <;> cases hρi : ρ i <;> simp [C', Clause.restrict, hCi, hρi] at hi
                      exact ⟨by simp, rfl⟩
            have hsz_eq : ψ.leafSize = (clauseToAC0Lits C').length := by
              simp only [ψ, R21AC0Formula.leafSize_gate]
              have hsum : ∀ l : List (R21AC0Formula n), R21AC0Formula.allLits l = true →
                  R21AC0Formula.leafSizeList l = l.length := by
                intro l hl
                induction l with
                | nil => simp
                | cons a t ih =>
                    obtain ⟨j, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hl
                      List.mem_cons_self
                    simp only [R21AC0Formula.allLits, List.all_cons, R21AC0Formula.isLit,
                      Bool.true_and] at hl
                    simp only [R21AC0Formula.leafSizeList_cons, R21AC0Formula.leafSize_lit,
                      List.length_cons, ih hl]
                    omega
              exact hsum _ (allLits_clauseToAC0Lits C')
            rw [hsz_eq]; exact hle
          exact ⟨ψ, hψ_alt, hψ_dep, hψ_eval, by simpa [hl] using hψ_leaf⟩
  refine R21AC0Formula.recOnList (fun i pos _ ρ => ?_) (fun isOr cs ih halt ρ => ?_)
  · cases hρ : ρ i with
    | none =>
        exact ⟨.lit i pos, by simp, le_rfl, fun x => by simp [restrictEval, fillRestr, hρ],
          by simp [hρ]⟩
    | some b =>
        refine ⟨if (if pos then b else !b) then .gate false [] else .gate true [], ?_, ?_,
          fun x => ?_, ?_⟩
        · by_cases h : (if pos then b else !b) = true <;> simp [h]
        · by_cases h : (if pos then b else !b) = true <;> simp [h]
        · by_cases h : (if pos then b else !b) = true <;>
            simp [h, restrictEval, fillRestr, hρ]
        · by_cases h : (if pos then b else !b) = true <;>
            simp [h, hρ]
  · cases cs with
    | nil =>
        exact ⟨.gate isOr [], by simp, le_rfl, fun x => by cases isOr <;> simp [restrictEval], by simp⟩
    | cons c t =>
        by_cases hall : R21AC0Formula.allLits (c :: t) = true
        · have hdep1 : 1 ≤ (R21AC0Formula.gate isOr (c :: t)).depth := by simp
          cases isOr
          · obtain ⟨ψ, ha, hd, he, hle⟩ := hclause_and (c :: t) hall ρ
            refine ⟨ψ, ha, hd.trans hdep1, he, ?_⟩
            simpa [hall] using hle
          · have hall_neg : R21AC0Formula.allLits (R21AC0Formula.negFormList (c :: t)) = true := by
              rw [R21AC0Formula.allLits, List.all_eq_true]
              intro a ha
              rw [R21AC0Formula.negFormList_eq_map, List.mem_map] at ha
              obtain ⟨b, hb, rfl⟩ := ha
              obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall hb
              simp [R21AC0Formula.isLit]
            obtain ⟨ψ, ha, hd, he, hle⟩ := hclause_and (R21AC0Formula.negFormList (c :: t)) hall_neg ρ
            refine ⟨ψ.negForm, (R21AC0Formula.isAlternating_negForm ψ).trans ha,
              by rw [R21AC0Formula.depth_negForm]; exact hd.trans hdep1, fun x => ?_, ?_⟩
            · rw [R21AC0Formula.eval_negForm, he x]
              simp only [restrictEval]
              have hev := R21AC0Formula.eval_negForm (.gate true (c :: t)) (fillRestr ρ x)
              simp only [R21AC0Formula.negForm_gate, Bool.not_true,
                R21AC0Formula.eval_gate_false] at hev
              rw [hev, Bool.not_not, R21AC0Formula.eval_gate_true]
            · rw [R21AC0Formula.leafSize_negForm]
              simpa [hall] using hle
        · have hdep1 : 1 ≤ (R21AC0Formula.gate isOr (c :: t)).depth := by simp
          have hch : ∀ a ∈ (c :: t), ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
              ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 ∧
              (∀ x, ψ.eval x = restrictEval a.eval ρ x) ∧ ψ.leafSize ≤ ac0ExpectBound a ρ := by
            intro a ha
            have ha_alt := (R21AC0Formula.isAlternating_mem halt ha).1
            obtain ⟨ψ, hψa, hψd, hψe, hψl⟩ := ih a ha ha_alt ρ
            have hadep : a.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 := by
              have hdl := R21AC0Formula.depth_le_depthList ha
              have hda := R21AC0Formula.depthList_add_one_le isOr (cs := c :: t) (by simp)
              omega
            exact ⟨ψ, hψa, hψd.trans hadep, hψe, hψl⟩
          have hlist : ∀ l : List (R21AC0Formula n),
              (∀ a ∈ l, ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
                ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 ∧
                (∀ x, ψ.eval x = restrictEval a.eval ρ x) ∧ ψ.leafSize ≤ ac0ExpectBound a ρ) →
              ∃ ψs : List (R21AC0Formula n),
                (∀ ψ ∈ ψs, ψ.isAlternating = true) ∧
                (∀ ψ ∈ ψs, ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1) ∧
                (∀ x, (R21AC0Formula.gate isOr ψs).eval x =
                  restrictEval (R21AC0Formula.gate isOr l).eval ρ x) ∧
                R21AC0Formula.leafSizeList ψs ≤ ac0ExpectBound.ac0ExpectBoundList l ρ := by
            intro l hl
            induction l with
            | nil =>
                exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h),
                  (fun x => by cases isOr <;> simp [restrictEval]), le_rfl⟩
            | cons a as ih' =>
                obtain ⟨ψa, ha1, ha2, ha3, ha4⟩ := hl a List.mem_cons_self
                obtain ⟨ψs, hs1, hs2, hs3, hs4⟩ := ih' fun b hb => hl b (List.mem_cons_of_mem _ hb)
                refine ⟨ψa :: ψs, ?_, ?_, fun x => ?_, ?_⟩
                · intro z hz; rcases List.mem_cons.mp hz with rfl | hmem <;> [exact ha1; exact hs1 z hmem]
                · intro z hz; rcases List.mem_cons.mp hz with rfl | hmem <;> [exact ha2; exact hs2 z hmem]
                · have ht := hs3 x
                  cases isOr <;> simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.eval_gate_false,
                    R21AC0Formula.evalAny_cons, R21AC0Formula.evalAll_cons, restrictEval] at ht ⊢ <;>
                    rw [ha3 x, show restrictEval a.eval ρ x = a.eval (fillRestr ρ x) from rfl, ht]
                · simp only [R21AC0Formula.leafSizeList_cons, ac0ExpectBoundList_cons]
                  exact Nat.add_le_add ha4 hs4
          obtain ⟨ψs, hψsa, hψsd, hψse, hψsl⟩ := hlist (c :: t) hch
          have hmk := R21AC0Formula.mkAltGate_spec isOr hψsa
          refine ⟨R21AC0Formula.mkAltGate isOr ψs, hmk.2.2.1, hmk.2.2.2 hdep1 hψsd,
            fun x => (hmk.1 x).trans (hψse x), ?_⟩
          refine hmk.2.1.trans (hψsl.trans ?_)
          cases isOr <;> simp [hall]

-- Expected `ac0ExpectBound φ ρ` under `R_{1/2}` is at most `φ.gate1Count`.
private theorem ac0ExpectBound_expect_half_le {n : Nat} :
    ∀ φ : R21AC0Formula n,
      restrExpect (1 / 2) (fun ρ => (ac0ExpectBound φ ρ : ℝ)) ≤ (φ.gate1Count : ℝ) := by
  have hsingle : ∀ i : Fin n,
      restrExpect (1 / 2) (fun ρ : Restriction n =>
        ((if (ρ i).isNone then 1 else 0 : Nat) : ℝ)) = 1 / 2 := by
    intro i
    have hsplit : (∑ ρ : Restriction n,
        restrWeight (1 / 2) ρ * ((if (ρ i).isNone then 1 else 0 : Nat) : ℝ)) =
        ∑ ρ : Restriction n,
          ∏ j : Fin n, if j = i then (if ρ j = none then (1 / 2 : ℝ) else 0)
            else coordWeight (1 / 2) (ρ j) := by
      apply Finset.sum_congr rfl; intro ρ _
      cases hρi : ρ i with
      | none =>
          simp only [Option.isNone_none, ↓reduceIte, Nat.cast_one, mul_one]
          unfold restrWeight
          apply Finset.prod_congr rfl; intro j _
          by_cases hji : j = i
          · subst hji; simp [hρi, coordWeight]
          · simp [hji]
      | some b =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero]
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hρi]
    unfold restrExpect
    have hps := (Fintype.prod_sum (fun (j : Fin n) (o : Option Bool) =>
      if j = i then (if o = none then (1 / 2 : ℝ) else 0) else coordWeight (1 / 2) o)).symm
    rw [hsplit, hps]
    have hcoord : ∀ j : Fin n,
        (∑ o : Option Bool, if j = i then (if o = none then (1 / 2 : ℝ) else 0)
          else coordWeight (1 / 2) o) = if j = i then 1 / 2 else 1 := by
      intro j
      by_cases hji : j = i
      · have hne : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
          decide
        rw [hne]; simp [hji]
      · simp only [hji, ↓reduceIte]
        exact sum_coordWeight (1 / 2)
    simp_rw [hcoord]
    rw [Finset.prod_ite_eq']
    simp
  have hclause_expect : ∀ C : Clause n,
      restrExpect (1 / 2) (fun ρ => (clauseAliveLits C ρ : ℝ)) ≤ 1 := by
    intro C
    by_cases hw : 1 ≤ C.width
    · rw [clauseAliveLits_expect C hw (1 / 2)]
      exact (r21_e5_half_clause_bound hw).1.trans (by norm_num)
    · have hw0 : C.width = 0 := by omega
      have hcz : ∀ ρ : Restriction n, clauseAliveLits C ρ = 0 := fun ρ => by
        have hcv : C.vars = ∅ := Finset.card_eq_zero.mp hw0
        unfold clauseAliveLits
        split_ifs <;> simp [hcv]
      simp_rw [hcz, Nat.cast_zero]
      rw [restrExpect_const]
      norm_num
  refine R21AC0Formula.recOnList (fun i _ => ?_) (fun isOr cs ih => ?_)
  · simp only [ac0ExpectBound_lit, R21AC0Formula.gate1Count_lit, Nat.cast_one]
    rw [hsingle i]; norm_num
  · cases cs with
    | nil =>
        simp only [ac0ExpectBound_gate_nil, Nat.cast_zero, R21AC0Formula.gate1Count_gate_nil]
        rw [restrExpect_const]
    | cons c t =>
        by_cases hall : R21AC0Formula.allLits (c :: t) = true
        · have hgc1 : (R21AC0Formula.gate isOr (c :: t)).gate1Count = 1 := by simp [hall]
          rw [hgc1, Nat.cast_one]
          cases isOr
          · simp only [ac0ExpectBound_gate_false, hall, ↓reduceIte]
            cases litsToClause (ac0LitsToPairs (c :: t)) with
            | none => simp [restrExpect_const]
            | some C => exact hclause_expect C
          · simp only [ac0ExpectBound_gate_true, hall, ↓reduceIte]
            cases litsToClause (ac0LitsToPairs (R21AC0Formula.negFormList (c :: t))) with
            | none => simp [restrExpect_const]
            | some C => exact hclause_expect C
        · have hgc : (R21AC0Formula.gate isOr (c :: t)).gate1Count =
              c.gate1Count + R21AC0Formula.gate1CountList t := by
            simp [hall]
          have hsum_exp : ∀ l : List (R21AC0Formula n),
              (∀ a ∈ l, restrExpect (1 / 2) (fun ρ => (ac0ExpectBound a ρ : ℝ)) ≤
                (a.gate1Count : ℝ)) →
              restrExpect (1 / 2) (fun ρ => (ac0ExpectBound.ac0ExpectBoundList l ρ : ℝ)) ≤
                (R21AC0Formula.gate1CountList l : ℝ) := by
            intro l hl
            induction l with
            | nil => simp [restrExpect_const]
            | cons a as iha =>
                have ha := hl a List.mem_cons_self
                have has := iha fun b hb => hl b (List.mem_cons_of_mem _ hb)
                have hadd : restrExpect (1 / 2) (fun ρ =>
                    (ac0ExpectBound.ac0ExpectBoundList (a :: as) ρ : ℝ)) =
                    restrExpect (1 / 2) (fun ρ => (ac0ExpectBound a ρ : ℝ)) +
                    restrExpect (1 / 2) (fun ρ => (ac0ExpectBound.ac0ExpectBoundList as ρ : ℝ)) := by
                  simp only [ac0ExpectBoundList_cons, Nat.cast_add]
                  exact restrExpect_add _ _ _
                rw [hadd]
                simp only [R21AC0Formula.gate1CountList_cons, Nat.cast_add]
                exact add_le_add ha has
          have hadd_main : (fun ρ => (ac0ExpectBound (.gate isOr (c :: t)) ρ : ℝ)) =
              (fun ρ => (ac0ExpectBound c ρ : ℝ) +
                (ac0ExpectBound.ac0ExpectBoundList t ρ : ℝ)) := by
            funext ρ
            cases isOr <;> simp [hall, Nat.cast_add]
          rw [hadd_main, restrExpect_add, hgc, Nat.cast_add]
          exact add_le_add (ih c List.mem_cons_self)
            (hsum_exp t fun a ha => ih a (List.mem_cons_of_mem _ ha))

/-- **Lemma 17 (Rossman 2021):**
For every Boolean function `f : (Fin n → Bool) → Bool` and every depth `d ≥ 2`,
`𝔼[L_d(f ↾ R_{1/2})] ≤ F_d(f)` and `𝔼[L(f ↾ R_{1/2})] ≤ F(f)`. -/
theorem rossman21_lemma17 {n d : Nat} (hd2 : 2 ≤ d) (f : (Fin n → Bool) → Bool) :
    restrExpect (1 / 2) (fun ρ => (ac0LeafSizeDepth d (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1SizeDepth d f : ℝ) ∧
      restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1Size f : ℝ) := by
  constructor
  · obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth hd2 f
    have hpt : ∀ ρ : Restriction n,
        (ac0LeafSizeDepth d (restrictEval f ρ) : ℝ) ≤ (ac0ExpectBound φ ρ : ℝ) := by
      intro ρ
      obtain ⟨ψ, hψa, hψd, hψe, hψl⟩ := ac0ExpectBound_pointwise φ ha ρ
      have hev : ∀ x, ψ.eval x = restrictEval f ρ x := fun x => by
        rw [hψe x]; simp [restrictEval, he]
      exact_mod_cast (ac0LeafSizeDepth_le hψa (hψd.trans hd) hev).trans hψl
    exact (restrExpect_mono (by norm_num) (by norm_num) hpt).trans
      ((ac0ExpectBound_expect_half_le φ).trans (by rw [hsz]))
  · obtain ⟨φ, ha, he, hsz⟩ := exists_minimal_ac0Gate1Size f
    have hpt : ∀ ρ : Restriction n,
        (ac0LeafSize (restrictEval f ρ) : ℝ) ≤ (ac0ExpectBound φ ρ : ℝ) := by
      intro ρ
      obtain ⟨ψ, hψa, _, hψe, hψl⟩ := ac0ExpectBound_pointwise φ ha ρ
      have hev : ∀ x, ψ.eval x = restrictEval f ρ x := fun x => by
        rw [hψe x]; simp [restrictEval, he]
      exact_mod_cast (ac0LeafSize_le hψa hev).trans hψl
    exact (restrExpect_mono (by norm_num) (by norm_num) hpt).trans
      ((ac0ExpectBound_expect_half_le φ).trans (by rw [hsz]))

/-- General (non-alternating allowed) unbounded-depth `AC⁰` depth-1 gate-count `F_gen(f)`. -/
noncomputable def ac0Gate1SizeGeneral {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ φ : R21AC0Formula n, (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s)
    (Classical.decPred _)
    (let ⟨φ, _, _, he⟩ := exists_alternating_depth2_ac0 f; ⟨φ.gate1Count, φ, he, le_rfl⟩)

/-- Upper bound `ac0Gate1SizeGeneral f ≤ φ.gate1Count`. -/
theorem ac0Gate1SizeGeneral_le {n : Nat} {f : (Fin n → Bool) → Bool} {φ : R21AC0Formula n}
    (he : ∀ x, φ.eval x = f x) : ac0Gate1SizeGeneral f ≤ φ.gate1Count :=
  @Nat.find_min' _ (Classical.decPred _) _ _ ⟨φ, he, le_rfl⟩

/-- Existence of a minimal general formula for `F_gen(f)`. -/
theorem exists_minimal_ac0Gate1SizeGeneral {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : R21AC0Formula n, (∀ x, φ.eval x = f x) ∧ φ.gate1Count = ac0Gate1SizeGeneral f := by
  obtain ⟨φ, he, hle⟩ := @Nat.find_spec
    (fun s => ∃ φ : R21AC0Formula n, (∀ x, φ.eval x = f x) ∧ φ.gate1Count ≤ s)
    (Classical.decPred _) _
  exact ⟨φ, he, le_antisymm hle (ac0Gate1SizeGeneral_le he)⟩

/-- Comparison hierarchies: `F_gen(f) ≤ F(f)` and `F_gen(f) ≤ L*(f)`. -/
theorem ac0Gate1SizeGeneral_hierarchies {n : Nat} (f : (Fin n → Bool) → Bool) :
    ac0Gate1SizeGeneral f ≤ ac0Gate1Size f ∧ ac0Gate1SizeGeneral f ≤ minLeafSize f := by
  constructor
  · obtain ⟨φ, _, he, hsz⟩ := exists_minimal_ac0Gate1Size f
    exact (ac0Gate1SizeGeneral_le he).trans hsz.le
  · obtain ⟨φ, _, he, hsz⟩ := exists_minimal_ac0LeafSize f
    rw [← ac0LeafSize_eq_minLeafSize, ← hsz]
    exact (ac0Gate1SizeGeneral_le he).trans (R21AC0Formula.gate1Count_le_leafSize φ)

/-- **General `Lemma 17` (`F_gen`):**
`𝔼[L(f ↾ R_{1/2})] ≤ F_gen(f)` for every Boolean function `f : (Fin n → Bool) → Bool`. -/
theorem rossman21_lemma17_general {n : Nat} (f : (Fin n → Bool) → Bool) :
    restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
      (ac0Gate1SizeGeneral f : ℝ) := by
  obtain ⟨φ, he, hsz⟩ := exists_minimal_ac0Gate1SizeGeneral f
  have hpt_gen : ∀ g : R21AC0Formula n, ∀ ρ : Restriction n,
      ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
        (∀ x, ψ.eval x = restrictEval g.eval ρ x) ∧ ψ.leafSize ≤ ac0ExpectBound g ρ := by
    refine R21AC0Formula.recOnList (fun i pos ρ => ?_) (fun isOr cs ihg ρ => ?_)
    · cases hρi : ρ i with
      | none =>
          exact ⟨.lit i pos, by simp,
            fun x => by simp [restrictEval, fillRestr, hρi],
            by simp [hρi]⟩
      | some b =>
          refine ⟨if (if pos then b else !b) then .gate false [] else .gate true [],
            by split_ifs <;> simp, fun x => ?_, ?_⟩
          · by_cases h : (if pos then b else !b) = true <;>
              simp [h, restrictEval, fillRestr, hρi]
          · by_cases h : (if pos then b else !b) = true <;> simp [h, hρi]
    · cases cs with
      | nil =>
          exact ⟨.gate isOr [], by simp, fun x => by cases isOr <;> simp [restrictEval], by simp⟩
      | cons c t =>
          by_cases hall : R21AC0Formula.allLits (c :: t) = true
          · have hc : (R21AC0Formula.gate isOr (c :: t)).isAlternating = true := by
              simp only [R21AC0Formula.isAlternating_gate]
              rw [R21AC0Formula.isAlternatingList_iff]
              intro a ha
              obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall ha
              exact ⟨by simp, fun _ _ h => by cases h⟩
            obtain ⟨ψ, hψa, _, hψe, hψl⟩ := ac0ExpectBound_pointwise (.gate isOr (c :: t)) hc ρ
            exact ⟨ψ, hψa, hψe, hψl⟩
          · have hlist : ∀ l : List (R21AC0Formula n),
                (∀ a ∈ l, ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
                  (∀ x, ψ.eval x = restrictEval a.eval ρ x) ∧
                  ψ.leafSize ≤ ac0ExpectBound a ρ) →
                ∃ ψs : List (R21AC0Formula n),
                  (∀ ψ ∈ ψs, ψ.isAlternating = true) ∧
                  (∀ x, (R21AC0Formula.gate isOr ψs).eval x =
                    restrictEval (R21AC0Formula.gate isOr l).eval ρ x) ∧
                  R21AC0Formula.leafSizeList ψs ≤ ac0ExpectBound.ac0ExpectBoundList l ρ := by
              intro l hl
              induction l with
              | nil =>
                  exact ⟨[], (fun _ h => by cases h),
                    (fun x => by cases isOr <;> simp [restrictEval]), le_rfl⟩
              | cons a as ih' =>
                  obtain ⟨ψa, ha1, ha2, ha3⟩ := hl a List.mem_cons_self
                  obtain ⟨ψs, hs1, hs2, hs3⟩ := ih' fun b hb => hl b (List.mem_cons_of_mem _ hb)
                  refine ⟨ψa :: ψs, ?_, fun x => ?_, ?_⟩
                  · intro z hz; rcases List.mem_cons.mp hz with rfl | hm <;>
                      [exact ha1; exact hs1 z hm]
                  · have ht := hs2 x
                    cases isOr <;> simp only [R21AC0Formula.eval_gate_true,
                      R21AC0Formula.eval_gate_false, R21AC0Formula.evalAny_cons,
                      R21AC0Formula.evalAll_cons, restrictEval] at ht ⊢ <;>
                      rw [ha2 x, show restrictEval a.eval ρ x = a.eval (fillRestr ρ x) from rfl,
                        ht]
                  · simp only [R21AC0Formula.leafSizeList_cons, ac0ExpectBoundList_cons]
                    exact Nat.add_le_add ha3 hs3
            obtain ⟨ψs, hψsa, hψse, hψsl⟩ := hlist (c :: t) fun a ha => ihg a ha ρ
            have hmk := R21AC0Formula.mkAltGate_spec isOr hψsa
            refine ⟨R21AC0Formula.mkAltGate isOr ψs, hmk.2.2.1,
              fun x => (hmk.1 x).trans (hψse x), ?_⟩
            refine hmk.2.1.trans (hψsl.trans ?_)
            cases isOr <;> simp [hall]
  have hpt : ∀ ρ : Restriction n,
      (ac0LeafSize (restrictEval f ρ) : ℝ) ≤ (ac0ExpectBound φ ρ : ℝ) := by
    intro ρ
    obtain ⟨ψ, hψa, hψe, hψl⟩ := hpt_gen φ ρ
    have hev : ∀ x, ψ.eval x = restrictEval f ρ x := fun x => by
      rw [hψe x]; simp [restrictEval, he]
    exact_mod_cast (ac0LeafSize_le hψa hev).trans hψl
  exact (restrExpect_mono (by norm_num) (by norm_num) hpt).trans
    ((ac0ExpectBound_expect_half_le φ).trans (by rw [hsz]))

end PNP.R21AC0Depth2FormulaShrinkageCore
