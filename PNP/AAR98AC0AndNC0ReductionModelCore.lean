/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14CircuitCollapseCore

/-!
# Concrete `AC⁰` / `NC⁰` Function Circuits, Restrictions, and Håstad Switching (AAR98 Core)

This module develops the concrete constant-depth circuit model, closure primitives, restriction
calculus, and iterated switching engine underlying Manindra Agrawal, Eric Allender, and
Steven Rudich, *"Reductions in Circuit Complexity: An Isomorphism Theorem and a Gap Theorem"*,
*Journal of Computer and System Sciences* **57**(2):127–143 (1998),
`doi:10.1006/jcss.1998.1583` (preliminary version in *11th IEEE CCC '96*, pp. 2–11,
`doi:10.1109/ccc.1996.507663`).

## Module Architecture

1. **Section 1 (`AC0Formula` & De Morgan Closure):** Concrete constant-depth unbounded fan-in
   Boolean formulas (`const`, `lit`, `andGate`, `orGate`) with explicit depth, AST size,
   depth-preserving De Morgan negation (`neg`), leaf substitution (`subst`), and subformula
   enumeration (`subformulas`).
2. **Section 2 (`NC0Tree`, Function Circuit Families, & Reduction Closure):** Concrete fan-in-`2`
   `NC⁰` trees (`NC0Tree`) with the unconditional `≤ 2 ^ d` input-bit dependency theorem
   (`nc0Tree_support_card_le`, `nc0_depends_const_bits`), variable-length prefix-gated `AC⁰`
   function circuits (`AC0Fn`, `AC0FnFamily`, `IsAC0Red`), fixed-length `NC⁰` and projection
   reductions (`NC0Fn`, `NC0FnFamily`, `IsNC0Red`, `IsProjRed`), reflexivity and composition
   (`ac0Red_refl`, `ac0Fn_comp`, `ac0Red_trans`), embeddings (`nc0_subset_ac0`,
   `projRed_imp_nc0Red`), and length-increasing / `AC⁰`-invertible / `AC⁰`-isomorphic relations
   (`IsLengthIncreasing`, `IsAC0Invertible`, `IsAC0Isomorphic`).
3. **Section 3 (Restrictions & Clean Decision Trees):** Concrete partial assignments
   `Restr n := Fin n → Option Bool`, formula restriction & simplification (`applyRestriction`),
   clean decision trees (`DT n`), compilation of depth-`s` decision trees into depth-`2 * s`
   `NC⁰` trees (`DT.toNC0Tree`), and conversion of clean decision trees into width-`s` DNFs
   (`DT.toDNF`).
4. **Section 4 (Iterated `d`-Round Switching & AAR98 `AC⁰ → NC⁰` Gap Principle):** Connects our
   `AC0Formula` hierarchy directly to `PNP.Hastad14CommonDecisionTreeCore.hastad14_single_switching_lemma`
   and `PNP.Hastad14CircuitCollapseCore.binomial_liveOn_lower_tail`, iterating Håstad switching
   across all `d` depths simultaneously on all subformulas and combining with multi-block live
   survival to prove `ac0_simplifies_to_nc0_under_restriction`: every polynomial-size depth-`d`
   `AC⁰` multi-output function family collapses under a single block-preserving restriction to a
   constant-depth `NC⁰` function on the `n` surviving live coordinates.
-/

namespace PNP.AAR98AC0AndNC0ReductionModelCore

open scoped BigOperators

/-! ## Section 1: Binary Words, Fixed-Length Vectors, and `AC⁰` Formulas -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Extracts a fixed-length Boolean vector of length `n` from a `Word` (padding out-of-range
indices with `false`). -/
def wordToVec {n : Nat} (x : Word) : Fin n → Bool :=
  fun i => x.getD i.1 false

/-- Converts a fixed-length Boolean vector `Fin n → Bool` into a length-`n` `Word`. -/
def vecToWord {n : Nat} (v : Fin n → Bool) : Word :=
  List.ofFn v

/-- `vecToWord v` has exact length `n`. -/
@[simp] theorem vecToWord_length {n : Nat} (v : Fin n → Bool) : (vecToWord v).length = n := by
  simp [vecToWord]

/-- Reading back `vecToWord v` via `wordToVec` recovers `v` identically. -/
@[simp] theorem wordToVec_vecToWord {n : Nat} (v : Fin n → Bool) :
    wordToVec (vecToWord v) = v := by
  funext i
  simp [wordToVec, vecToWord, List.getD_eq_getElem?_getD]

/-- Converting `wordToVec x` back to a `Word` recovers `x` whenever `x.length = n`. -/
theorem vecToWord_wordToVec {n : Nat} {x : Word} (hx : x.length = n) :
    vecToWord (wordToVec (n := n) x) = x := by
  apply List.ext_getElem
  · simp [vecToWord, hx]
  · intro i h1 h2
    simp only [vecToWord, List.getElem_ofFn, wordToVec, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2]
    rfl

/-- Concrete unbounded-fan-in `AC⁰` Boolean formula in De Morgan normal form on `n` input bits.
Constants and literals (`lit i neg` evaluates `x i` when `neg = false` and `!(x i)` when
`neg = true`) have depth `0`; each `andGate` or `orGate` adds `1` to the maximum child depth. -/
inductive AC0Formula (n : Nat) where
  | const (b : Bool)
  | lit (i : Fin n) (neg : Bool)
  | andGate (cs : List (AC0Formula n))
  | orGate (cs : List (AC0Formula n))
  deriving Repr

/-- Checks whether an `AC0Formula n` is a literal constant `const b`. -/
def AC0Formula.isConst {n : Nat} : AC0Formula n → Option Bool
  | .const b => some b
  | _ => none

private theorem list_attach_map {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.attach_cons, List.map_cons, List.map_map]; exact congrArg (f a :: ·) ih

private theorem list_attach_all {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.all fun x => p x.1) = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.attach_cons, List.all_cons, List.all_map]; exact congrArg (p a && ·) ih

private theorem list_attach_any {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.any fun x => p x.1) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.attach_cons, List.any_cons, List.any_map]; exact congrArg (p a || ·) ih

private theorem list_attach_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      exact congrArg (f a ++ ·) ih

/-- Evaluates an `AC0Formula n` on a Boolean vector `x : Fin n → Bool`. -/
def AC0Formula.eval {n : Nat} (f : AC0Formula n) (x : Fin n → Bool) : Bool :=
  match f with
  | .const b => b
  | .lit i neg => xor (x i) neg
  | .andGate cs => cs.attach.all (fun c => c.1.eval x)
  | .orGate cs => cs.attach.any (fun c => c.1.eval x)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.eval` on `const`. -/
@[simp] theorem AC0Formula.eval_const {n : Nat} (b : Bool) (x : Fin n → Bool) :
    (AC0Formula.const b).eval x = b := by rw [AC0Formula.eval]

/-- Simplifies `AC0Formula.eval` on `lit`. -/
@[simp] theorem AC0Formula.eval_lit {n : Nat} (i : Fin n) (neg : Bool) (x : Fin n → Bool) :
    (AC0Formula.lit i neg).eval x = xor (x i) neg := by rw [AC0Formula.eval]

/-- Simplifies `AC0Formula.eval` on `andGate` into plain `List.all`. -/
@[simp] theorem AC0Formula.eval_andGate {n : Nat} (cs : List (AC0Formula n)) (x : Fin n → Bool) :
    (AC0Formula.andGate cs).eval x = cs.all (fun c => c.eval x) := by
  rw [AC0Formula.eval]; exact list_attach_all cs (fun c => c.eval x)

/-- Simplifies `AC0Formula.eval` on `orGate` into plain `List.any`. -/
@[simp] theorem AC0Formula.eval_orGate {n : Nat} (cs : List (AC0Formula n)) (x : Fin n → Bool) :
    (AC0Formula.orGate cs).eval x = cs.any (fun c => c.eval x) := by
  rw [AC0Formula.eval]; exact list_attach_any cs (fun c => c.eval x)

/-- Maximum of a list of natural numbers (returning `0` on `[]`). -/
def listNatMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listNatMax as)

/-- Sum of a list of natural numbers. -/
def listNatSum : List Nat → Nat
  | [] => 0
  | a :: as => a + listNatSum as

/-- Every element of `xs` is at most `listNatMax xs`. -/
theorem le_listNatMax {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ listNatMax xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      simp only [listNatMax]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (ih hmem).trans (Nat.le_max_right _ _)

/-- `listNatMax xs ≤ B` iff every element of `xs` is `≤ B`. -/
theorem listNatMax_le_iff {xs : List Nat} {B : Nat} :
    listNatMax xs ≤ B ↔ ∀ a ∈ xs, a ≤ B := by
  induction xs with
  | nil => simp [listNatMax]
  | cons x xs ih =>
      simp only [listNatMax, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

/-- `listNatMax` commutes with appending lists via `max`. -/
theorem listNatMax_append (xs ys : List Nat) :
    listNatMax (xs ++ ys) = max (listNatMax xs) (listNatMax ys) := by
  induction xs with
  | nil => simp [listNatMax]
  | cons x xs ih => simp [listNatMax, ih, Nat.max_assoc]

/-- `listNatSum` is additive over list append. -/
theorem listNatSum_append (xs ys : List Nat) :
    listNatSum (xs ++ ys) = listNatSum xs + listNatSum ys := by
  induction xs with
  | nil => simp [listNatSum]
  | cons x xs ih => simp [listNatSum, ih, Nat.add_assoc]

/-- Pointwise bound on `listNatSum`. -/
theorem listNatSum_le_length_mul {xs : List Nat} {B : Nat} (h : ∀ a ∈ xs, a ≤ B) :
    listNatSum xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [listNatSum]
  | cons x xs ih =>
      simp only [listNatSum, List.length_cons, Nat.succ_mul]
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      omega

/-- Pointwise monotonicity of `listNatSum` across `List.map`. -/
theorem listNatSum_map_le {α : Type*} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : listNatSum (xs.map f) ≤ listNatSum (xs.map g) := by
  induction xs with
  | nil => simp [listNatSum]
  | cons x xs ih =>
      simp only [List.map_cons, listNatSum]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Factoring a constant multiplier out of `listNatSum`. -/
theorem listNatSum_map_mul_right {α : Type*} (xs : List α) (f : α → Nat) (c : Nat) :
    listNatSum (xs.map fun x => f x * c) = listNatSum (xs.map f) * c := by
  induction xs with
  | nil => simp [listNatSum]
  | cons x xs ih =>
      simp only [List.map_cons, listNatSum, ih, Nat.add_mul]

/-- Alternation depth of an `AC0Formula n`: `0` on constants and literals, `1 + max child depth`
on `andGate` and `orGate`. -/
def AC0Formula.depth {n : Nat} (f : AC0Formula n) : Nat :=
  match f with
  | .const _ => 0
  | .lit _ _ => 0
  | .andGate cs => 1 + listNatMax (cs.attach.map fun c => c.1.depth)
  | .orGate cs => 1 + listNatMax (cs.attach.map fun c => c.1.depth)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.depth` on `const`. -/
@[simp] theorem AC0Formula.depth_const {n : Nat} (b : Bool) :
    (AC0Formula.const (n := n) b).depth = 0 := by rw [AC0Formula.depth]

/-- Simplifies `AC0Formula.depth` on `lit`. -/
@[simp] theorem AC0Formula.depth_lit {n : Nat} (i : Fin n) (neg : Bool) :
    (AC0Formula.lit i neg).depth = 0 := by rw [AC0Formula.depth]

/-- Simplifies `AC0Formula.depth` on `andGate`. -/
@[simp] theorem AC0Formula.depth_andGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.andGate cs).depth = 1 + listNatMax (cs.map AC0Formula.depth) := by
  rw [AC0Formula.depth, list_attach_map]

/-- Simplifies `AC0Formula.depth` on `orGate`. -/
@[simp] theorem AC0Formula.depth_orGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.orGate cs).depth = 1 + listNatMax (cs.map AC0Formula.depth) := by
  rw [AC0Formula.depth, list_attach_map]

/-- AST node count (size) of an `AC0Formula n`. Always at least `1`. -/
def AC0Formula.size {n : Nat} (f : AC0Formula n) : Nat :=
  match f with
  | .const _ => 1
  | .lit _ _ => 1
  | .andGate cs => 1 + listNatSum (cs.attach.map fun c => c.1.size)
  | .orGate cs => 1 + listNatSum (cs.attach.map fun c => c.1.size)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.size` on `const`. -/
@[simp] theorem AC0Formula.size_const {n : Nat} (b : Bool) :
    (AC0Formula.const (n := n) b).size = 1 := by rw [AC0Formula.size]

/-- Simplifies `AC0Formula.size` on `lit`. -/
@[simp] theorem AC0Formula.size_lit {n : Nat} (i : Fin n) (neg : Bool) :
    (AC0Formula.lit i neg).size = 1 := by rw [AC0Formula.size]

/-- Simplifies `AC0Formula.size` on `andGate`. -/
@[simp] theorem AC0Formula.size_andGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.andGate cs).size = 1 + listNatSum (cs.map AC0Formula.size) := by
  rw [AC0Formula.size, list_attach_map]

/-- Simplifies `AC0Formula.size` on `orGate`. -/
@[simp] theorem AC0Formula.size_orGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.orGate cs).size = 1 + listNatSum (cs.map AC0Formula.size) := by
  rw [AC0Formula.size, list_attach_map]

/-- Every `AC0Formula` has size at least `1`. -/
theorem AC0Formula.size_pos {n : Nat} (f : AC0Formula n) : 1 ≤ f.size := by
  cases f <;> simp

/-- Depth- and size-preserving De Morgan negation on `AC0Formula n`. -/
def AC0Formula.neg {n : Nat} (f : AC0Formula n) : AC0Formula n :=
  match f with
  | .const b => .const (!b)
  | .lit i b => .lit i (!b)
  | .andGate cs => .orGate (cs.attach.map fun c => c.1.neg)
  | .orGate cs => .andGate (cs.attach.map fun c => c.1.neg)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.neg` on `const`. -/
@[simp] theorem AC0Formula.neg_const {n : Nat} (b : Bool) :
    (AC0Formula.const (n := n) b).neg = .const (!b) := by rw [AC0Formula.neg]

/-- Simplifies `AC0Formula.neg` on `lit`. -/
@[simp] theorem AC0Formula.neg_lit {n : Nat} (i : Fin n) (b : Bool) :
    (AC0Formula.lit i b).neg = .lit i (!b) := by rw [AC0Formula.neg]

/-- Simplifies `AC0Formula.neg` on `andGate`. -/
@[simp] theorem AC0Formula.neg_andGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.andGate cs).neg = .orGate (cs.map AC0Formula.neg) := by
  rw [AC0Formula.neg, list_attach_map]

/-- Simplifies `AC0Formula.neg` on `orGate`. -/
@[simp] theorem AC0Formula.neg_orGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.orGate cs).neg = .andGate (cs.map AC0Formula.neg) := by
  rw [AC0Formula.neg, list_attach_map]

/-- Structural induction principle for `AC0Formula n`. -/
theorem AC0Formula.recOnList {n : Nat} {P : AC0Formula n → Prop}
    (hconst : ∀ b, P (.const b))
    (hlit : ∀ i neg, P (.lit i neg))
    (hand : ∀ cs, (∀ c ∈ cs, P c) → P (.andGate cs))
    (hor : ∀ cs, (∀ c ∈ cs, P c) → P (.orGate cs)) :
    ∀ f : AC0Formula n, P f := by
  intro f
  match f with
  | .const b => exact hconst b
  | .lit i neg => exact hlit i neg
  | .andGate cs =>
      exact hand cs (fun c hc =>
        have : sizeOf c < sizeOf (AC0Formula.andGate cs) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp)
        AC0Formula.recOnList hconst hlit hand hor c)
  | .orGate cs =>
      exact hor cs (fun c hc =>
        have : sizeOf c < sizeOf (AC0Formula.orGate cs) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp)
        AC0Formula.recOnList hconst hlit hand hor c)
termination_by f => sizeOf f

/-- De Morgan negation flips the evaluated Boolean value of any `AC0Formula n`. -/
@[simp] theorem AC0Formula.eval_neg {n : Nat} (f : AC0Formula n) (x : Fin n → Bool) :
    f.neg.eval x = !(f.eval x) := by
  induction f using AC0Formula.recOnList with
  | hconst b => simp
  | hlit i neg =>
      simp only [AC0Formula.neg_lit, AC0Formula.eval_lit]
      cases x i <;> cases neg <;> rfl
  | hand cs ih =>
      simp only [AC0Formula.neg_andGate, AC0Formula.eval_orGate, AC0Formula.eval_andGate]
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
          simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_and]
          rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
  | hor cs ih =>
      simp only [AC0Formula.neg_orGate, AC0Formula.eval_andGate, AC0Formula.eval_orGate]
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
          simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or]
          rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]

/-- De Morgan negation preserves formula depth identically. -/
@[simp] theorem AC0Formula.depth_neg {n : Nat} (f : AC0Formula n) : f.neg.depth = f.depth := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit _ _ => simp
  | hand cs ih =>
      simp only [AC0Formula.neg_andGate, AC0Formula.depth_orGate, AC0Formula.depth_andGate,
        List.map_map]
      congr 2
      apply List.map_congr_left
      intro c hc
      exact ih c hc
  | hor cs ih =>
      simp only [AC0Formula.neg_orGate, AC0Formula.depth_andGate, AC0Formula.depth_orGate,
        List.map_map]
      congr 2
      apply List.map_congr_left
      intro c hc
      exact ih c hc

/-- De Morgan negation preserves formula AST size identically. -/
@[simp] theorem AC0Formula.size_neg {n : Nat} (f : AC0Formula n) : f.neg.size = f.size := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit _ _ => simp
  | hand cs ih =>
      simp only [AC0Formula.neg_andGate, AC0Formula.size_orGate, AC0Formula.size_andGate,
        List.map_map]
      congr 2
      apply List.map_congr_left
      intro c hc
      exact ih c hc
  | hor cs ih =>
      simp only [AC0Formula.neg_orGate, AC0Formula.size_andGate, AC0Formula.size_orGate,
        List.map_map]
      congr 2
      apply List.map_congr_left
      intro c hc
      exact ih c hc

/-- Substitutes `gs : Fin m → AC0Formula n` for the literals of `f : AC0Formula m`. -/
def AC0Formula.subst {m n : Nat} (gs : Fin m → AC0Formula n) (f : AC0Formula m) : AC0Formula n :=
  match f with
  | .const b => .const b
  | .lit i neg => if neg then (gs i).neg else gs i
  | .andGate cs => .andGate (cs.attach.map fun c => c.1.subst gs)
  | .orGate cs => .orGate (cs.attach.map fun c => c.1.subst gs)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.subst` on `const`. -/
@[simp] theorem AC0Formula.subst_const {m n : Nat} (gs : Fin m → AC0Formula n) (b : Bool) :
    (AC0Formula.const b).subst gs = .const b := by rw [AC0Formula.subst]

/-- Simplifies `AC0Formula.subst` on `lit`. -/
@[simp] theorem AC0Formula.subst_lit {m n : Nat} (gs : Fin m → AC0Formula n) (i : Fin m)
    (neg : Bool) :
    (AC0Formula.lit i neg).subst gs = if neg then (gs i).neg else gs i := by rw [AC0Formula.subst]

/-- Simplifies `AC0Formula.subst` on `andGate`. -/
@[simp] theorem AC0Formula.subst_andGate {m n : Nat} (gs : Fin m → AC0Formula n)
    (cs : List (AC0Formula m)) :
    (AC0Formula.andGate cs).subst gs = .andGate (cs.map (AC0Formula.subst gs)) := by
  rw [AC0Formula.subst, list_attach_map]

/-- Simplifies `AC0Formula.subst` on `orGate`. -/
@[simp] theorem AC0Formula.subst_orGate {m n : Nat} (gs : Fin m → AC0Formula n)
    (cs : List (AC0Formula m)) :
    (AC0Formula.orGate cs).subst gs = .orGate (cs.map (AC0Formula.subst gs)) := by
  rw [AC0Formula.subst, list_attach_map]

/-- Evaluating `f.subst gs` at `x` equals evaluating `f` at `fun j => (gs j).eval x`. -/
theorem AC0Formula.eval_subst {m n : Nat} (gs : Fin m → AC0Formula n) (f : AC0Formula m)
    (x : Fin n → Bool) :
    (f.subst gs).eval x = f.eval (fun j => (gs j).eval x) := by
  induction f using AC0Formula.recOnList with
  | hconst b => simp
  | hlit i neg =>
      cases neg <;> simp
  | hand cs ih =>
      simp only [AC0Formula.subst_andGate, AC0Formula.eval_andGate]
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
          simp only [List.map_cons, List.all_cons]
          rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
  | hor cs ih =>
      simp only [AC0Formula.subst_orGate, AC0Formula.eval_orGate]
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
          simp only [List.map_cons, List.any_cons]
          rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]

/-- Substitution adds at most the maximum depth of `gs` to `f.depth`. -/
theorem AC0Formula.depth_subst_le {m n : Nat} (gs : Fin m → AC0Formula n) (dG : Nat)
    (hG : ∀ j, (gs j).depth ≤ dG) (f : AC0Formula m) :
    (f.subst gs).depth ≤ f.depth + dG := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit i neg =>
      cases neg <;> simp [hG i]
  | hand cs ih =>
      simp only [AC0Formula.subst_andGate, AC0Formula.depth_andGate, List.map_map, Function.comp_def]
      have hmax : listNatMax (cs.map (fun c => (c.subst gs).depth)) ≤
          listNatMax (cs.map AC0Formula.depth) + dG := by
        rw [listNatMax_le_iff]
        intro a ha
        rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
        exact (ih c hc).trans (Nat.add_le_add_right (le_listNatMax (List.mem_map.mpr ⟨c, hc, rfl⟩)) dG)
      omega
  | hor cs ih =>
      simp only [AC0Formula.subst_orGate, AC0Formula.depth_orGate, List.map_map, Function.comp_def]
      have hmax : listNatMax (cs.map (fun c => (c.subst gs).depth)) ≤
          listNatMax (cs.map AC0Formula.depth) + dG := by
        rw [listNatMax_le_iff]
        intro a ha
        rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
        exact (ih c hc).trans (Nat.add_le_add_right (le_listNatMax (List.mem_map.mpr ⟨c, hc, rfl⟩)) dG)
      omega

/-- Substitution multiplies AST size by at most `max 1 SG` (no exponential depth blowup). -/
theorem AC0Formula.size_subst_le {m n : Nat} (gs : Fin m → AC0Formula n) (SG : Nat)
    (hG : ∀ j, (gs j).size ≤ SG) (f : AC0Formula m) :
    (f.subst gs).size ≤ f.size * max 1 SG := by
  have hM : 1 ≤ max 1 SG := Nat.le_max_left 1 SG
  induction f using AC0Formula.recOnList with
  | hconst _ => simp [hM]
  | hlit i neg =>
      cases neg <;>
      · simp only [AC0Formula.subst_lit, AC0Formula.size_lit, Bool.false_eq_true, ↓reduceIte,
          AC0Formula.size_neg, Nat.one_mul]
        exact (hG i).trans (Nat.le_max_right 1 SG)
  | hand cs ih =>
      simp only [AC0Formula.subst_andGate, AC0Formula.size_andGate, List.map_map, Function.comp_def]
      have hsum : listNatSum (cs.map fun c => (c.subst gs).size) ≤
          listNatSum (cs.map AC0Formula.size) * max 1 SG := by
        rw [← listNatSum_map_mul_right]
        exact listNatSum_map_le cs _ _ (fun c hc => ih c hc)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hM hsum
  | hor cs ih =>
      simp only [AC0Formula.subst_orGate, AC0Formula.size_orGate, List.map_map, Function.comp_def]
      have hsum : listNatSum (cs.map fun c => (c.subst gs).size) ≤
          listNatSum (cs.map AC0Formula.size) * max 1 SG := by
        rw [← listNatSum_map_mul_right]
        exact listNatSum_map_le cs _ _ (fun c hc => ih c hc)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hM hsum

/-- Enumerates all subformulas of `f : AC0Formula n` (including `f` itself). -/
def AC0Formula.subformulas {n : Nat} (f : AC0Formula n) : List (AC0Formula n) :=
  match f with
  | .const b => [.const b]
  | .lit i neg => [.lit i neg]
  | .andGate cs => .andGate cs :: (cs.attach.flatMap fun c => c.1.subformulas)
  | .orGate cs => .orGate cs :: (cs.attach.flatMap fun c => c.1.subformulas)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.subformulas` on `const`. -/
@[simp] theorem AC0Formula.subformulas_const {n : Nat} (b : Bool) :
    (AC0Formula.const (n := n) b).subformulas = [.const b] := by rw [AC0Formula.subformulas]

/-- Simplifies `AC0Formula.subformulas` on `lit`. -/
@[simp] theorem AC0Formula.subformulas_lit {n : Nat} (i : Fin n) (neg : Bool) :
    (AC0Formula.lit i neg).subformulas = [.lit i neg] := by rw [AC0Formula.subformulas]

/-- Simplifies `AC0Formula.subformulas` on `andGate`. -/
@[simp] theorem AC0Formula.subformulas_andGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.andGate cs).subformulas =
      AC0Formula.andGate cs :: cs.flatMap AC0Formula.subformulas := by
  rw [AC0Formula.subformulas, list_attach_flatMap]

/-- Simplifies `AC0Formula.subformulas` on `orGate`. -/
@[simp] theorem AC0Formula.subformulas_orGate {n : Nat} (cs : List (AC0Formula n)) :
    (AC0Formula.orGate cs).subformulas =
      AC0Formula.orGate cs :: cs.flatMap AC0Formula.subformulas := by
  rw [AC0Formula.subformulas, list_attach_flatMap]

/-- Every formula belongs to its own `subformulas` list. -/
theorem AC0Formula.mem_subformulas_self {n : Nat} (f : AC0Formula n) : f ∈ f.subformulas := by
  cases f <;> simp

/-- Transitivity of `subformulas`: any subformula of a child is a subformula of the parent. -/
theorem AC0Formula.subformulas_trans {n : Nat} {f g h : AC0Formula n}
    (hg : g ∈ f.subformulas) (hh : h ∈ g.subformulas) : h ∈ f.subformulas := by
  induction f using AC0Formula.recOnList generalizing g h with
  | hconst b =>
      simp only [AC0Formula.subformulas_const, List.mem_singleton] at hg
      subst hg
      exact hh
  | hlit i neg =>
      simp only [AC0Formula.subformulas_lit, List.mem_singleton] at hg
      subst hg
      exact hh
  | hand cs ih =>
      rw [AC0Formula.subformulas_andGate] at hg ⊢
      rcases List.mem_cons.mp hg with rfl | hmem
      · rwa [AC0Formula.subformulas_andGate] at hh
      · rcases List.mem_flatMap.mp hmem with ⟨c, hc, hgc⟩
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ih c hc hgc hh⟩)
  | hor cs ih =>
      rw [AC0Formula.subformulas_orGate] at hg ⊢
      rcases List.mem_cons.mp hg with rfl | hmem
      · rwa [AC0Formula.subformulas_orGate] at hh
      · rcases List.mem_flatMap.mp hmem with ⟨c, hc, hgc⟩
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ih c hc hgc hh⟩)

/-- The length of `f.subformulas` equals `f.size`. -/
theorem AC0Formula.subformulas_length {n : Nat} (f : AC0Formula n) :
    f.subformulas.length = f.size := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit _ _ => simp
  | hand cs ih =>
      rw [AC0Formula.subformulas_andGate, AC0Formula.size_andGate, List.length_cons]
      have hlen : (cs.flatMap AC0Formula.subformulas).length =
          listNatSum (cs.map AC0Formula.size) := by
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, listNatSum]
            rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
      omega
  | hor cs ih =>
      rw [AC0Formula.subformulas_orGate, AC0Formula.size_orGate, List.length_cons]
      have hlen : (cs.flatMap AC0Formula.subformulas).length =
          listNatSum (cs.map AC0Formula.size) := by
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, listNatSum]
            rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
      omega

/-- Every child of an `andGate` or `orGate` has depth strictly less than the gate's depth. -/
theorem AC0Formula.depth_lt_of_mem_andGate {n : Nat} {cs : List (AC0Formula n)} {c : AC0Formula n}
    (hc : c ∈ cs) : c.depth < (AC0Formula.andGate cs).depth := by
  rw [AC0Formula.depth_andGate]
  have hle : c.depth ≤ listNatMax (cs.map AC0Formula.depth) :=
    le_listNatMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
  omega

/-- Every child of an `orGate` has depth strictly less than the gate's depth. -/
theorem AC0Formula.depth_lt_of_mem_orGate {n : Nat} {cs : List (AC0Formula n)} {c : AC0Formula n}
    (hc : c ∈ cs) : c.depth < (AC0Formula.orGate cs).depth := by
  rw [AC0Formula.depth_orGate]
  have hle : c.depth ≤ listNatMax (cs.map AC0Formula.depth) :=
    le_listNatMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
  omega

/-! ## Section 2: `NC⁰` Trees, Function Circuit Families, and Reduction Closure -/

/-- Concrete fan-in-`2` `NC⁰` Boolean formula tree on `n` input bits. -/
inductive NC0Tree (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (t : NC0Tree n)
  | and (l r : NC0Tree n)
  | or (l r : NC0Tree n)
  deriving DecidableEq, Repr

/-- Evaluates an `NC0Tree n` on `x : Fin n → Bool`. -/
def NC0Tree.eval {n : Nat} : NC0Tree n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not t, x => !(t.eval x)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Depth of an `NC0Tree n` (`const`, `var` have depth `0`; `not` preserves depth; `and`/`or`
add `1` to the max child depth). -/
def NC0Tree.depth {n : Nat} : NC0Tree n → Nat
  | .const _ => 0
  | .var _ => 0
  | .not t => t.depth
  | .and l r => 1 + max l.depth r.depth
  | .or l r => 1 + max l.depth r.depth

/-- AST node count (size) of an `NC0Tree n`. -/
def NC0Tree.size {n : Nat} : NC0Tree n → Nat
  | .const _ => 1
  | .var _ => 1
  | .not t => 1 + t.size
  | .and l r => 1 + l.size + r.size
  | .or l r => 1 + l.size + r.size

/-- Finite set of input coordinates queried by an `NC0Tree n`. -/
def NC0Tree.support {n : Nat} : NC0Tree n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .not t => t.support
  | .and l r => l.support ∪ r.support
  | .or l r => l.support ∪ r.support

/-- Every `NC0Tree n` of depth `d` depends on at most `2 ^ d` input variables. -/
theorem nc0Tree_support_card_le {n : Nat} (t : NC0Tree n) : t.support.card ≤ 2 ^ t.depth := by
  induction t with
  | const _ => simp [NC0Tree.support, NC0Tree.depth]
  | var _ => simp [NC0Tree.support, NC0Tree.depth]
  | not t ih => simpa [NC0Tree.support, NC0Tree.depth] using ih
  | and l r ihl ihr =>
      simp only [NC0Tree.support, NC0Tree.depth]
      have h1 : (l.support ∪ r.support).card ≤ l.support.card + r.support.card :=
        Finset.card_union_le _ _
      have h2 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h3 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have h4 : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
      omega
  | or l r ihl ihr =>
      simp only [NC0Tree.support, NC0Tree.depth]
      have h1 : (l.support ∪ r.support).card ≤ l.support.card + r.support.card :=
        Finset.card_union_le _ _
      have h2 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h3 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have h4 : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
      omega

/-- Evaluating `t : NC0Tree n` depends exclusively on coordinates in `t.support`. -/
theorem nc0Tree_eval_congr_on_support {n : Nat} (t : NC0Tree n) {x y : Fin n → Bool}
    (h : ∀ i ∈ t.support, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | const _ => rfl
  | var i => exact h i (Finset.mem_singleton_self i)
  | not t ih =>
      simp only [NC0Tree.eval]
      rw [ih h]
  | and l r ihl ihr =>
      simp only [NC0Tree.eval]
      rw [ihl (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihr (fun i hi => h i (Finset.mem_union_right _ hi))]
  | or l r ihl ihr =>
      simp only [NC0Tree.eval]
      rw [ihl (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihr (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- Embeds any `NC0Tree n` into an equivalent `AC0Formula n` with identical depth and `≤` size. -/
def NC0Tree.toAC0Formula {n : Nat} : NC0Tree n → AC0Formula n
  | .const b => .const b
  | .var i => .lit i false
  | .not t => t.toAC0Formula.neg
  | .and l r => .andGate [l.toAC0Formula, r.toAC0Formula]
  | .or l r => .orGate [l.toAC0Formula, r.toAC0Formula]

/-- Embedding `NC0Tree.toAC0Formula` preserves evaluation identically. -/
@[simp] theorem NC0Tree.eval_toAC0Formula {n : Nat} (t : NC0Tree n) (x : Fin n → Bool) :
    t.toAC0Formula.eval x = t.eval x := by
  induction t with
  | const _ => simp [NC0Tree.toAC0Formula, NC0Tree.eval]
  | var i => simp [NC0Tree.toAC0Formula, NC0Tree.eval]
  | not t ih => simp [NC0Tree.toAC0Formula, ih, NC0Tree.eval]
  | and l r ihl ihr => simp [NC0Tree.toAC0Formula, ihl, ihr, NC0Tree.eval]
  | or l r ihl ihr => simp [NC0Tree.toAC0Formula, ihl, ihr, NC0Tree.eval]

/-- Embedding `NC0Tree.toAC0Formula` preserves depth identically. -/
@[simp] theorem NC0Tree.depth_toAC0Formula {n : Nat} (t : NC0Tree n) :
    t.toAC0Formula.depth = t.depth := by
  induction t with
  | const _ => simp [NC0Tree.toAC0Formula, NC0Tree.depth]
  | var _ => simp [NC0Tree.toAC0Formula, NC0Tree.depth]
  | not t ih => simp [NC0Tree.toAC0Formula, ih, NC0Tree.depth]
  | and l r ihl ihr =>
      simp [NC0Tree.toAC0Formula, listNatMax, ihl, ihr, NC0Tree.depth]
  | or l r ihl ihr =>
      simp [NC0Tree.toAC0Formula, listNatMax, ihl, ihr, NC0Tree.depth]

/-- Embedding `NC0Tree.toAC0Formula` does not increase AST size. -/
theorem NC0Tree.size_toAC0Formula_le {n : Nat} (t : NC0Tree n) :
    t.toAC0Formula.size ≤ t.size := by
  induction t with
  | const _ => simp [NC0Tree.toAC0Formula, NC0Tree.size]
  | var _ => simp [NC0Tree.toAC0Formula, NC0Tree.size]
  | not t ih =>
      simp only [NC0Tree.toAC0Formula, AC0Formula.size_neg, NC0Tree.size]
      omega
  | and l r ihl ihr =>
      simp only [NC0Tree.toAC0Formula, AC0Formula.size_andGate, List.map_cons, List.map_nil,
        listNatSum, NC0Tree.size]
      omega
  | or l r ihl ihr =>
      simp only [NC0Tree.toAC0Formula, AC0Formula.size_orGate, List.map_cons, List.map_nil,
        listNatSum, NC0Tree.size]
      omega

/-- Substitutes a single literal (or negated literal) `fun i => xor (x (map i)) (flip i)` into
each variable leaf of an `NC0Tree m`, preserving depth identically. -/
def NC0Tree.substLit {m n : Nat} (map : Fin m → Fin n) (flip : Fin m → Bool) :
    NC0Tree m → NC0Tree n
  | .const b => .const b
  | .var i => if flip i then .not (.var (map i)) else .var (map i)
  | .not t => .not (t.substLit map flip)
  | .and l r => .and (l.substLit map flip) (r.substLit map flip)
  | .or l r => .or (l.substLit map flip) (r.substLit map flip)

/-- Semantics of `NC0Tree.substLit`. -/
theorem NC0Tree.eval_substLit {m n : Nat} (map : Fin m → Fin n) (flip : Fin m → Bool)
    (t : NC0Tree m) (x : Fin n → Bool) :
    (t.substLit map flip).eval x = t.eval (fun i => xor (x (map i)) (flip i)) := by
  induction t with
  | const _ => rfl
  | var i =>
      cases hf : flip i <;> simp [NC0Tree.substLit, NC0Tree.eval, hf]
  | not t ih => simp [NC0Tree.substLit, NC0Tree.eval, ih]
  | and l r ihl ihr => simp [NC0Tree.substLit, NC0Tree.eval, ihl, ihr]
  | or l r ihl ihr => simp [NC0Tree.substLit, NC0Tree.eval, ihl, ihr]

/-- `NC0Tree.substLit` preserves depth identically. -/
@[simp] theorem NC0Tree.depth_substLit {m n : Nat} (map : Fin m → Fin n) (flip : Fin m → Bool)
    (t : NC0Tree m) : (t.substLit map flip).depth = t.depth := by
  induction t with
  | const _ => rfl
  | var i => cases hf : flip i <;> simp [NC0Tree.substLit, NC0Tree.depth, hf]
  | not t ih => simp [NC0Tree.substLit, NC0Tree.depth, ih]
  | and l r ihl ihr => simp [NC0Tree.substLit, NC0Tree.depth, ihl, ihr]
  | or l r ihl ihr => simp [NC0Tree.substLit, NC0Tree.depth, ihl, ihr]

/-- `NC0Tree.substLit` at most doubles AST size. -/
theorem NC0Tree.size_substLit_le {m n : Nat} (map : Fin m → Fin n) (flip : Fin m → Bool)
    (t : NC0Tree m) : (t.substLit map flip).size ≤ 2 * t.size := by
  induction t with
  | const _ => simp [NC0Tree.substLit, NC0Tree.size]
  | var i => cases hf : flip i <;> simp [NC0Tree.substLit, NC0Tree.size, hf]
  | not t ih => simp only [NC0Tree.substLit, NC0Tree.size]; omega
  | and l r ihl ihr => simp only [NC0Tree.substLit, NC0Tree.size]; omega
  | or l r ihl ihr => simp only [NC0Tree.substLit, NC0Tree.size]; omega

/-- Leading-`true` prefix length of a Boolean list: stops at the first `false`. -/
def leadingTrueLen : List Bool → Nat
  | [] => 0
  | false :: _ => 0
  | true :: bs => 1 + leadingTrueLen bs

/-- `leadingTrueLen bs` is at most `bs.length`. -/
theorem leadingTrueLen_le (bs : List Bool) : leadingTrueLen bs ≤ bs.length := by
  induction bs with
  | nil => simp [leadingTrueLen]
  | cons b bs ih =>
      cases b
      · simp [leadingTrueLen]
      · simp [leadingTrueLen]; omega

/-- Exact characterization of `leadingTrueLen bs = ℓ`: all entries before `ℓ` are `true`,
and if `ℓ < bs.length` then entry `ℓ` is `false`. -/
theorem leadingTrueLen_eq_iff (bs : List Bool) (ℓ : Nat) :
    leadingTrueLen bs = ℓ ↔
      ℓ ≤ bs.length ∧
      (∀ i, i < ℓ → bs.getD i false = true) ∧
      (ℓ < bs.length → bs.getD ℓ false = false) := by
  induction bs generalizing ℓ with
  | nil =>
      simp only [leadingTrueLen, List.length_nil, Nat.le_zero]
      constructor
      · rintro rfl
        exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
      · rintro ⟨rfl, _, _⟩
        rfl
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [leadingTrueLen, List.length_cons]
          constructor
          · rintro rfl
            exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
          · rintro ⟨_, hall, _⟩
            cases ℓ with
            | zero => rfl
            | succ ℓ' =>
                have h0 := hall 0 (Nat.succ_pos ℓ')
                simp at h0
      | true =>
          simp only [leadingTrueLen, List.length_cons]
          constructor
          · intro h
            cases ℓ with
            | zero => omega
            | succ ℓ' =>
                have h' : leadingTrueLen bs = ℓ' := by omega
                obtain ⟨hle, hall, hstop⟩ := (ih ℓ').mp h'
                refine ⟨Nat.succ_le_succ hle, fun i hi => ?_, fun hlt => ?_⟩
                · cases i with
                  | zero => rfl
                  | succ i' => simpa using hall i' (Nat.lt_of_succ_lt_succ hi)
                · simpa using hstop (Nat.lt_of_succ_lt_succ hlt)
          · rintro ⟨hle, hall, hstop⟩
            cases ℓ with
            | zero =>
                have h0 := hstop (Nat.succ_pos _)
                simp at h0
            | succ ℓ' =>
                have h' : leadingTrueLen bs = ℓ' := (ih ℓ').mpr
                  ⟨Nat.le_of_succ_le_succ hle,
                   fun i hi => by simpa using hall (i + 1) (Nat.succ_lt_succ hi),
                   fun hlt => by simpa using hstop (Nat.succ_lt_succ hlt)⟩
                omega

/-- Concrete `AC⁰` multi-output function circuit mapping `n` input bits to a variable-length word
of at most `m` bits. Channel `j < m` is active while all `active k` (`k ≤ j`) evaluate to `true`
(unary leading-`true` length encoding); setting every `active j = .const true` gives a fixed-length
`m`-bit output. -/
structure AC0Fn (n m : Nat) where
  active : Fin m → AC0Formula n
  bits : Fin m → AC0Formula n

/-- Smart constructor for a fixed-output-length `AC0Fn n m` (every channel always active). -/
def AC0Fn.ofFixed {n m : Nat} (bits : Fin m → AC0Formula n) : AC0Fn n m where
  active := fun _ => .const true
  bits := bits

/-- Maximum depth across all `active` and `bits` formulas in `C : AC0Fn n m`. -/
def AC0Fn.depth {n m : Nat} (C : AC0Fn n m) : Nat :=
  max (listNatMax (List.ofFn fun j => (C.active j).depth))
      (listNatMax (List.ofFn fun j => (C.bits j).depth))

/-- Total AST size across all channels of `C : AC0Fn n m` (at least `1`). -/
def AC0Fn.size {n m : Nat} (C : AC0Fn n m) : Nat :=
  1 + listNatSum (List.ofFn fun j => (C.active j).size) +
      listNatSum (List.ofFn fun j => (C.bits j).size)

/-- Output length computed by `C : AC0Fn n m` on input word `x`. -/
def AC0Fn.outLenAt {n m : Nat} (C : AC0Fn n m) (x : Word) : Nat :=
  leadingTrueLen (List.ofFn fun j : Fin m => (C.active j).eval (wordToVec x))

/-- `C.outLenAt x ≤ m`. -/
theorem AC0Fn.outLenAt_le {n m : Nat} (C : AC0Fn n m) (x : Word) : C.outLenAt x ≤ m := by
  simpa [AC0Fn.outLenAt] using
    leadingTrueLen_le (List.ofFn fun j : Fin m => (C.active j).eval (wordToVec x))

/-- Evaluates `C : AC0Fn n m` on input word `x`, emitting the active prefix of output bits. -/
def evalAC0Fn {n m : Nat} (C : AC0Fn n m) (x : Word) : Word :=
  let ℓ := C.outLenAt x
  List.ofFn fun i : Fin ℓ =>
    (C.bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (C.outLenAt_le x)⟩).eval (wordToVec x)

/-- `evalAC0Fn C x` has exact length `C.outLenAt x`. -/
@[simp] theorem evalAC0Fn_length {n m : Nat} (C : AC0Fn n m) (x : Word) :
    (evalAC0Fn C x).length = C.outLenAt x := by
  simp [evalAC0Fn]

/-- For a fixed-length circuit `AC0Fn.ofFixed bits`, `outLenAt` is always `m`. -/
@[simp] theorem AC0Fn.outLenAt_ofFixed {n m : Nat} (bits : Fin m → AC0Formula n) (x : Word) :
    (AC0Fn.ofFixed bits).outLenAt x = m := by
  rw [AC0Fn.outLenAt, leadingTrueLen_eq_iff]
  refine ⟨by simp, fun i hi => ?_, fun h => by simp at h⟩
  simp [AC0Fn.ofFixed, List.getD_eq_getElem?_getD, hi]

/-- For a fixed-length circuit `AC0Fn.ofFixed bits`, `evalAC0Fn` outputs all `m` bits directly. -/
@[simp] theorem evalAC0Fn_ofFixed {n m : Nat} (bits : Fin m → AC0Formula n) (x : Word) :
    evalAC0Fn (AC0Fn.ofFixed bits) x = List.ofFn (fun j : Fin m => (bits j).eval (wordToVec x)) := by
  apply List.ext_getElem
  · simp [evalAC0Fn]
  · intro i h1 h2
    simp [evalAC0Fn, AC0Fn.ofFixed]

/-- Every `active j` formula has depth `≤ C.depth`. -/
theorem AC0Fn.active_depth_le {n m : Nat} (C : AC0Fn n m) (j : Fin m) :
    (C.active j).depth ≤ C.depth := by
  have h1 : (C.active j).depth ∈ List.ofFn fun k => (C.active k).depth :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  exact (le_listNatMax h1).trans (Nat.le_max_left _ _)

/-- Every `bits j` formula has depth `≤ C.depth`. -/
theorem AC0Fn.bits_depth_le {n m : Nat} (C : AC0Fn n m) (j : Fin m) :
    (C.bits j).depth ≤ C.depth := by
  have h1 : (C.bits j).depth ∈ List.ofFn fun k => (C.bits k).depth :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  exact (le_listNatMax h1).trans (Nat.le_max_right _ _)

/-- Every element of a list is at most `listNatSum`. -/
theorem le_listNatSum {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ listNatSum xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      simp only [listNatSum]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := ih hmem; omega

/-- Every `active j` formula has size `≤ C.size`. -/
theorem AC0Fn.active_size_le {n m : Nat} (C : AC0Fn n m) (j : Fin m) :
    (C.active j).size ≤ C.size := by
  have h1 : (C.active j).size ∈ List.ofFn fun k => (C.active k).size :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have h2 := le_listNatSum h1
  unfold AC0Fn.size
  omega

/-- Every `bits j` formula has size `≤ C.size`. -/
theorem AC0Fn.bits_size_le {n m : Nat} (C : AC0Fn n m) (j : Fin m) :
    (C.bits j).size ≤ C.size := by
  have h1 : (C.bits j).size ∈ List.ofFn fun k => (C.bits k).size :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have h2 := le_listNatSum h1
  unfold AC0Fn.size
  omega

/-- A constant-depth, polynomial-size, polynomial-output-length `AC⁰` function circuit family. -/
structure AC0FnFamily where
  depthBound : Nat
  sizeCoeff : Nat
  sizeDeg : Nat
  outBound : Nat → Nat
  outCoeff : Nat
  outDeg : Nat
  out_le : ∀ n, outBound n ≤ outCoeff * (n + 1) ^ outDeg
  circ : (n : Nat) → AC0Fn n (outBound n)
  depth_le : ∀ n, (circ n).depth ≤ depthBound
  size_le : ∀ n, (circ n).size ≤ sizeCoeff * (n + 1) ^ sizeDeg

/-- Evaluates an `AC0FnFamily` on input word `x` by dispatching to `F.circ x.length`. -/
def AC0FnFamily.eval (F : AC0FnFamily) (x : Word) : Word :=
  evalAC0Fn (F.circ x.length) x

/-- Predicate asserting that `F : AC0FnFamily` is fixed-output-length (every channel always active). -/
def AC0FnFamily.IsFixedLen (F : AC0FnFamily) : Prop :=
  ∀ (n : Nat) (j : Fin (F.outBound n)), (F.circ n).active j = .const true

/-- A function `f : Word → Word` is in `FAC⁰` (`InAC0Fn f`) if computed by an `AC0FnFamily`. -/
def InAC0Fn (f : Word → Word) : Prop :=
  ∃ F : AC0FnFamily, ∀ x, F.eval x = f x

/-- A function `f : Word → Word` is computed by a fixed-output-length `AC⁰` circuit family. -/
def InAC0FixedFn (f : Word → Word) : Prop :=
  ∃ F : AC0FnFamily, F.IsFixedLen ∧ ∀ x, F.eval x = f x

/-- Fixed-output-length `AC⁰` functions are in particular `InAC0Fn`. -/
theorem InAC0FixedFn.toInAC0Fn {f : Word → Word} (h : InAC0FixedFn f) : InAC0Fn f :=
  let ⟨F, _, hF⟩ := h; ⟨F, hF⟩

/-- `A` is many-one `AC⁰`-reducible to `B` (`A ≤_m^{AC⁰} B`). -/
def IsAC0Red (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, InAC0Fn f ∧ ∀ x, A x = B (f x)

/-- `A` is length-regularly `AC⁰`-reducible to `B` (via a fixed-output-length `AC⁰` family). -/
def IsAC0FixedRed (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, InAC0FixedFn f ∧ ∀ x, A x = B (f x)

/-- Every length-regular `AC⁰` reduction is in particular an `AC⁰` reduction. -/
theorem IsAC0FixedRed.toIsAC0Red {A B : Word → Bool} (h : IsAC0FixedRed A B) : IsAC0Red A B :=
  let ⟨f, hf, hred⟩ := h; ⟨f, hf.toInAC0Fn, hred⟩

/-- Concrete `NC⁰` multi-output function circuit mapping `n` input bits to `m` output bits via
fan-in-`2` `NC0Tree`s. -/
structure NC0Fn (n m : Nat) where
  bits : Fin m → NC0Tree n

/-- Maximum depth across all output trees of `C : NC0Fn n m`. -/
def NC0Fn.depth {n m : Nat} (C : NC0Fn n m) : Nat :=
  listNatMax (List.ofFn fun j => (C.bits j).depth)

/-- Total AST size across all output trees of `C : NC0Fn n m`. -/
def NC0Fn.size {n m : Nat} (C : NC0Fn n m) : Nat :=
  1 + listNatSum (List.ofFn fun j => (C.bits j).size)

/-- Evaluates an `NC0Fn n m` on input word `x`, producing an `m`-bit word. -/
def evalNC0Fn {n m : Nat} (C : NC0Fn n m) (x : Word) : Word :=
  List.ofFn fun j : Fin m => (C.bits j).eval (wordToVec x)

/-- `evalNC0Fn C x` always has exact length `m`. -/
@[simp] theorem evalNC0Fn_length {n m : Nat} (C : NC0Fn n m) (x : Word) :
    (evalNC0Fn C x).length = m := by
  simp [evalNC0Fn]

/-- Every output tree `C.bits j` has depth `≤ C.depth`. -/
theorem NC0Fn.bits_depth_le {n m : Nat} (C : NC0Fn n m) (j : Fin m) :
    (C.bits j).depth ≤ C.depth :=
  le_listNatMax (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- **Constant Input-Bit Dependency for `NC⁰` (`nc0_depends_const_bits`):** Every output bit `j`
of an `NC0Fn n m` of depth `≤ d` depends on at most `2 ^ d` input coordinates. -/
theorem nc0_depends_const_bits {n m d : Nat} (C : NC0Fn n m) (hd : C.depth ≤ d) (j : Fin m) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ^ d ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) →
        (C.bits j).eval x = (C.bits j).eval y := by
  refine ⟨(C.bits j).support, ?_, fun x y hxy => nc0Tree_eval_congr_on_support (C.bits j) hxy⟩
  exact (nc0Tree_support_card_le (C.bits j)).trans
    (Nat.pow_le_pow_right (by omega) ((C.bits_depth_le j).trans hd))

/-- Constant-depth, polynomial-size, polynomial-output-length `NC⁰` function circuit family. -/
structure NC0FnFamily where
  depthBound : Nat
  sizeCoeff : Nat
  sizeDeg : Nat
  outLen : Nat → Nat
  outCoeff : Nat
  outDeg : Nat
  out_le : ∀ n, outLen n ≤ outCoeff * (n + 1) ^ outDeg
  circ : (n : Nat) → NC0Fn n (outLen n)
  depth_le : ∀ n, (circ n).depth ≤ depthBound
  size_le : ∀ n, (circ n).size ≤ sizeCoeff * (n + 1) ^ sizeDeg

/-- Evaluates an `NC0FnFamily` on input word `x`. -/
def NC0FnFamily.eval (F : NC0FnFamily) (x : Word) : Word :=
  evalNC0Fn (F.circ x.length) x

/-- A function `f : Word → Word` is in `FNC⁰` (`InNC0Fn f`) if computed by an `NC0FnFamily`. -/
def InNC0Fn (f : Word → Word) : Prop :=
  ∃ F : NC0FnFamily, ∀ x, F.eval x = f x

/-- `A` is many-one `NC⁰`-reducible to `B` (`A ≤_m^{NC⁰} B`). -/
def IsNC0Red (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, InNC0Fn f ∧ ∀ x, A x = B (f x)

/-- `A` is projection-reducible to `B` (`A ≤_proj B`): depth-`0` `NC⁰` reduction where every
output bit is a constant or a single input literal. -/
def IsProjRed (A B : Word → Bool) : Prop :=
  ∃ F : NC0FnFamily, F.depthBound = 0 ∧ ∀ x, A x = B (F.eval x)

/-- Every projection reduction is an `NC⁰` reduction. -/
theorem projRed_imp_nc0Red {A B : Word → Bool} (h : IsProjRed A B) : IsNC0Red A B :=
  let ⟨F, _, hred⟩ := h; ⟨F.eval, ⟨F, fun _ => rfl⟩, hred⟩

/-- Converts an `NC0Fn n m` directly into a fixed-length `AC0Fn n m`. -/
def NC0Fn.toAC0Fn {n m : Nat} (C : NC0Fn n m) : AC0Fn n m :=
  AC0Fn.ofFixed fun j => (C.bits j).toAC0Formula

/-- `C.toAC0Fn` computes the exact same function as `C`. -/
theorem NC0Fn.eval_toAC0Fn {n m : Nat} (C : NC0Fn n m) (x : Word) :
    evalAC0Fn C.toAC0Fn x = evalNC0Fn C x := by
  simp [NC0Fn.toAC0Fn, evalNC0Fn]

/-- `C.toAC0Fn` has exact depth `C.depth`. -/
theorem NC0Fn.depth_toAC0Fn {n m : Nat} (C : NC0Fn n m) : C.toAC0Fn.depth = C.depth := by
  unfold AC0Fn.depth NC0Fn.toAC0Fn AC0Fn.ofFixed NC0Fn.depth
  dsimp only
  have h0 : listNatMax (List.ofFn fun _ : Fin m => (AC0Formula.const (n := n) true).depth) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [listNatMax_le_iff]
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩
    simp
  rw [h0, Nat.zero_max]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- `C.toAC0Fn` has size at most `m + C.size`. -/
theorem NC0Fn.size_toAC0Fn_le {n m : Nat} (C : NC0Fn n m) : C.toAC0Fn.size ≤ m + C.size := by
  unfold AC0Fn.size NC0Fn.toAC0Fn AC0Fn.ofFixed NC0Fn.size
  dsimp only
  have h1 : listNatSum (List.ofFn fun _ : Fin m => (AC0Formula.const (n := n) true).size) ≤ m := by
    have hle := listNatSum_le_length_mul
      (xs := List.ofFn fun _ : Fin m => (AC0Formula.const (n := n) true).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    simpa using hle
  have h2 : listNatSum (List.ofFn fun j : Fin m => (C.bits j).toAC0Formula.size) ≤
      listNatSum (List.ofFn fun j : Fin m => (C.bits j).size) := by
    have hmap1 : (List.ofFn fun j : Fin m => (C.bits j).toAC0Formula.size) =
        (List.finRange m).map (fun j => (C.bits j).toAC0Formula.size) := by
      rw [List.ofFn_eq_map]
    have hmap2 : (List.ofFn fun j : Fin m => (C.bits j).size) =
        (List.finRange m).map (fun j => (C.bits j).size) := by
      rw [List.ofFn_eq_map]
    rw [hmap1, hmap2]
    exact listNatSum_map_le _ _ _ (fun j _ => (C.bits j).size_toAC0Formula_le)
  omega

/-- **Inclusion `NC⁰ ⊆ AC⁰` (`nc0_subset_ac0_fixed`):** Every `NC⁰` function family embeds into a
fixed-output-length `AC⁰` function family. -/
theorem nc0_subset_ac0_fixed {f : Word → Word} (hf : InNC0Fn f) : InAC0FixedFn f := by
  rcases hf with ⟨F, hF⟩
  let deg := max F.outDeg F.sizeDeg
  let coeff := F.outCoeff + F.sizeCoeff
  refine ⟨{
    depthBound := F.depthBound
    sizeCoeff := coeff
    sizeDeg := deg
    outBound := F.outLen
    outCoeff := F.outCoeff
    outDeg := F.outDeg
    out_le := F.out_le
    circ := fun n => (F.circ n).toAC0Fn
    depth_le := fun n => by rw [NC0Fn.depth_toAC0Fn]; exact F.depth_le n
    size_le := fun n => by
      have h1 := (F.circ n).size_toAC0Fn_le
      have h2 : F.outLen n ≤ F.outCoeff * (n + 1) ^ deg :=
        (F.out_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
      have h3 : (F.circ n).size ≤ F.sizeCoeff * (n + 1) ^ deg :=
        (F.size_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))
      have h4 : F.outCoeff * (n + 1) ^ deg + F.sizeCoeff * (n + 1) ^ deg =
          coeff * (n + 1) ^ deg := by
        dsimp only [coeff]; rw [Nat.add_mul]
      omega
  }, fun _ _ => rfl, fun x => by
    change evalAC0Fn (F.circ x.length).toAC0Fn x = f x
    rw [NC0Fn.eval_toAC0Fn]
    exact hF x⟩

/-- Every `NC⁰` function is an `AC⁰` function (`NC⁰ ⊆ AC⁰`). -/
theorem nc0_subset_ac0 {f : Word → Word} (hf : InNC0Fn f) : InAC0Fn f :=
  (nc0_subset_ac0_fixed hf).toInAC0Fn

/-- Every `NC⁰` reduction is a length-regular `AC⁰` reduction. -/
theorem nc0Red_imp_ac0FixedRed {A B : Word → Bool} (h : IsNC0Red A B) : IsAC0FixedRed A B :=
  let ⟨f, hf, hred⟩ := h; ⟨f, nc0_subset_ac0_fixed hf, hred⟩

/-- Every `NC⁰` reduction is an `AC⁰` reduction. -/
theorem nc0Red_imp_ac0Red {A B : Word → Bool} (h : IsNC0Red A B) : IsAC0Red A B :=
  (nc0Red_imp_ac0FixedRed h).toIsAC0Red

/-- The identity function on `Word` is computed by a depth-`0` projection (`NC⁰`) circuit family. -/
theorem id_inNC0Fn : InNC0Fn id := by
  refine ⟨{
    depthBound := 0
    sizeCoeff := 2
    sizeDeg := 1
    outLen := id
    outCoeff := 1
    outDeg := 1
    out_le := fun n => by simp
    circ := fun n => ⟨fun j => .var j⟩
    depth_le := fun n => by
      rw [NC0Fn.depth, listNatMax_le_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩
      rfl
    size_le := fun n => by
      unfold NC0Fn.size
      dsimp only [id]
      have hle := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin n => (NC0Tree.var j).size) (B := 1)
        (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp [NC0Tree.size])
      simp only [List.length_ofFn, Nat.mul_one] at hle
      simp only [Nat.pow_one]
      omega
  }, fun x => by
    change List.ofFn (fun j : Fin x.length => (NC0Tree.var j).eval (wordToVec x)) = x
    simpa [NC0Tree.eval, vecToWord] using vecToWord_wordToVec (n := x.length) (x := x) rfl⟩

/-- Reflexivity of projection, `NC⁰`, and `AC⁰` reducibility (`ac0Red_refl`). -/
theorem projRed_refl (A : Word → Bool) : IsProjRed A A := by
  refine ⟨{
    depthBound := 0
    sizeCoeff := 2
    sizeDeg := 1
    outLen := id
    outCoeff := 1
    outDeg := 1
    out_le := fun n => by simp
    circ := fun n => ⟨fun j => .var j⟩
    depth_le := fun n => by
      rw [NC0Fn.depth, listNatMax_le_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩
      rfl
    size_le := fun n => by
      unfold NC0Fn.size
      dsimp only [id]
      have hle := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin n => (NC0Tree.var j).size) (B := 1)
        (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp [NC0Tree.size])
      simp only [List.length_ofFn, Nat.mul_one, Nat.pow_one] at hle ⊢
      omega
  }, rfl, fun x => by
    have hid : evalNC0Fn (⟨fun j : Fin x.length => .var j⟩ : NC0Fn x.length x.length) x = x := by
      simpa [evalNC0Fn, NC0Tree.eval, vecToWord] using vecToWord_wordToVec (n := x.length) (x := x) rfl
    change A x = A (evalNC0Fn ⟨fun j : Fin x.length => .var j⟩ x)
    rw [hid]⟩

/-- Reflexivity of `IsNC0Red`. -/
theorem nc0Red_refl (A : Word → Bool) : IsNC0Red A A := projRed_imp_nc0Red (projRed_refl A)

/-- Reflexivity of `IsAC0Red`. -/
theorem ac0Red_refl (A : Word → Bool) : IsAC0Red A A := nc0Red_imp_ac0Red (nc0Red_refl A)

/-- Exact-length indicator formula for `C : AC0Fn n m`: evaluates to `true` iff `C.outLenAt x = ℓ`. -/
def AC0Fn.isLenFormula {n m : Nat} (C : AC0Fn n m) (ℓ : Fin (m + 1)) : AC0Formula n :=
  let pref : List (AC0Formula n) :=
    List.ofFn fun i : Fin ℓ.1 => C.active ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩
  if h : ℓ.1 < m then
    .andGate (pref ++ [(C.active ⟨ℓ.1, h⟩).neg])
  else
    .andGate pref

/-- `C.isLenFormula ℓ` evaluates to `true` on `wordToVec x` iff `C.outLenAt x = ℓ.1`. -/
theorem AC0Fn.eval_isLenFormula {n m : Nat} (C : AC0Fn n m) (ℓ : Fin (m + 1)) (x : Word) :
    (C.isLenFormula ℓ).eval (wordToVec x) = decide (C.outLenAt x = ℓ.1) := by
  have hiff := leadingTrueLen_eq_iff
    (List.ofFn fun j : Fin m => (C.active j).eval (wordToVec x)) ℓ.1
  change _ = decide (leadingTrueLen _ = ℓ.1)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hiff]
  unfold AC0Fn.isLenFormula
  split_ifs with hlt
  · simp only [AC0Formula.eval_andGate, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, AC0Formula.eval_neg, Bool.not_eq_true',
      List.length_ofFn]
    constructor
    · rintro ⟨hall, hstop⟩
      refine ⟨Nat.le_of_lt hlt, fun i hi => ?_, fun h => ?_⟩
      · have hi' : i < m := Nat.lt_trans hi hlt
        simpa [List.getD_eq_getElem?_getD, hi'] using hall ⟨i, hi⟩
      · simpa [List.getD_eq_getElem?_getD, hlt] using hstop
    · rintro ⟨_, hall, hstop⟩
      refine ⟨fun i => ?_, ?_⟩
      · have hi' : i.1 < m := Nat.lt_trans i.2 hlt
        have h := hall i.1 i.2
        simpa [List.getD_eq_getElem?_getD, hi'] using h
      · have h := hstop hlt
        simpa [List.getD_eq_getElem?_getD, hlt] using h
  · have heq : ℓ.1 = m := by omega
    simp only [AC0Formula.eval_andGate, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn]
    constructor
    · intro hall
      refine ⟨Nat.le_of_eq heq, fun i hi => ?_, fun h => by omega⟩
      have hi' : i < m := by omega
      simpa [List.getD_eq_getElem?_getD, hi'] using hall ⟨i, hi⟩
    · rintro ⟨_, hall, _⟩ i
      have hi' : i.1 < m := by omega
      have h := hall i.1 i.2
      simpa [List.getD_eq_getElem?_getD, hi'] using h

/-- Depth of `C.isLenFormula ℓ` is at most `C.depth + 1`. -/
theorem AC0Fn.depth_isLenFormula_le {n m : Nat} (C : AC0Fn n m) (ℓ : Fin (m + 1)) :
    (C.isLenFormula ℓ).depth ≤ C.depth + 1 := by
  unfold AC0Fn.isLenFormula
  split_ifs with hlt
  · rw [AC0Formula.depth_andGate]
    have hmax : listNatMax ((List.ofFn (fun i : Fin ℓ.1 =>
        C.active ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩) ++
        [(C.active ⟨ℓ.1, hlt⟩).neg]).map AC0Formula.depth) ≤ C.depth := by
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
      rcases List.mem_append.mp hf with hf1 | hf2
      · rcases List.mem_ofFn.mp hf1 with ⟨i, rfl⟩
        exact C.active_depth_le _
      · simp only [List.mem_singleton] at hf2
        subst hf2
        rw [AC0Formula.depth_neg]
        exact C.active_depth_le _
    omega
  · rw [AC0Formula.depth_andGate]
    have hmax : listNatMax ((List.ofFn (fun i : Fin ℓ.1 =>
        C.active ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)).map AC0Formula.depth) ≤
        C.depth := by
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
      rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
      exact C.active_depth_le _
    omega

/-- Size of `C.isLenFormula ℓ` is at most `(m + 2) * C.size`. -/
theorem AC0Fn.size_isLenFormula_le {n m : Nat} (C : AC0Fn n m) (ℓ : Fin (m + 1)) :
    (C.isLenFormula ℓ).size ≤ (m + 2) * C.size := by
  have hCpos : 1 ≤ C.size := by unfold AC0Fn.size; omega
  unfold AC0Fn.isLenFormula
  split_ifs with hlt
  · rw [AC0Formula.size_andGate]
    have hsum := listNatSum_le_length_mul
      (xs := (List.ofFn (fun i : Fin ℓ.1 =>
        C.active ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩) ++
        [(C.active ⟨ℓ.1, hlt⟩).neg]).map AC0Formula.size) (B := C.size)
      (fun a ha => by
        rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
        rcases List.mem_append.mp hf with hf1 | hf2
        · rcases List.mem_ofFn.mp hf1 with ⟨i, rfl⟩; exact C.active_size_le _
        · simp only [List.mem_singleton] at hf2; subst hf2
          rw [AC0Formula.size_neg]; exact C.active_size_le _)
    simp only [List.length_map, List.length_append, List.length_ofFn, List.length_singleton] at hsum
    have hlen : ℓ.1 + 1 ≤ m + 1 := by omega
    have hmul : (ℓ.1 + 1) * C.size ≤ (m + 1) * C.size := Nat.mul_le_mul_right _ hlen
    nlinarith
  · rw [AC0Formula.size_andGate]
    have hsum := listNatSum_le_length_mul
      (xs := (List.ofFn (fun i : Fin ℓ.1 =>
        C.active ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)).map AC0Formula.size)
      (B := C.size)
      (fun a ha => by
        rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
        rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
        exact C.active_size_le _)
    simp only [List.length_map, List.length_ofFn] at hsum
    have hlen : ℓ.1 ≤ m + 1 := by omega
    have hmul : ℓ.1 * C.size ≤ (m + 1) * C.size := Nat.mul_le_mul_right _ hlen
    nlinarith

/-- Elementary polynomial composition upper bound helper:
`(A * (n + 1) ^ k + 1) ^ r ≤ ((A + 1) ^ r) * (n + 1) ^ (k * r)`. -/
theorem poly_comp_pow_le (A k r n : Nat) :
    (A * (n + 1) ^ k + 1) ^ r ≤ (A + 1) ^ r * (n + 1) ^ (k * r) := by
  have h1 : A * (n + 1) ^ k + 1 ≤ (A + 1) * (n + 1) ^ k := by
    have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    (A * (n + 1) ^ k + 1) ^ r ≤ ((A + 1) * (n + 1) ^ k) ^ r := Nat.pow_le_pow_left h1 r
    _ = (A + 1) ^ r * ((n + 1) ^ k) ^ r := Nat.mul_pow _ _ _
    _ = (A + 1) ^ r * (n + 1) ^ (k * r) := by rw [← Nat.pow_mul]

/-- Composes two `AC0FnFamily` instances `F` then `G` into a single `AC0FnFamily` computing
`G.eval (F.eval x)` by multiplexing across all `ℓ ≤ F.outBound n` in parallel constant depth. -/
def AC0FnFamily.comp (G F : AC0FnFamily) : AC0FnFamily :=
  let outB : Nat → Nat := fun n => G.outCoeff * (F.outBound n + 1) ^ G.outDeg
  let outC := G.outCoeff * (F.outCoeff + 1) ^ G.outDeg
  let outD := F.outDeg * G.outDeg
  let makeChannel : (n : Nat) → (useBits : Bool) → Fin (outB n) → AC0Formula n :=
    fun n useBits j =>
      .orGate (List.ofFn fun ℓ : Fin (F.outBound n + 1) =>
        if h : j.1 < G.outBound ℓ.1 then
          let gForm := if useBits then (G.circ ℓ.1).bits ⟨j.1, h⟩ else (G.circ ℓ.1).active ⟨j.1, h⟩
          let inp : Fin ℓ.1 → AC0Formula n := fun i =>
            (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩
          .andGate [(F.circ n).isLenFormula ℓ, gForm.subst inp]
        else
          .const false)
  let sMaxG : Nat → Nat := fun n => G.sizeCoeff * (F.outBound n + 1) ^ G.sizeDeg
  let sC_G := G.sizeCoeff * (F.outCoeff + 1) ^ G.sizeDeg
  let sD_G := F.outDeg * G.sizeDeg
  let degTot := outD + F.outDeg + F.outDeg + F.sizeDeg + sD_G
  let coeffTot :=
    1 + 2 * (outC + 1) * (F.outCoeff + 2) *
      (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1))
  { depthBound := F.depthBound + G.depthBound + 3
    sizeCoeff := coeffTot
    sizeDeg := degTot
    outBound := outB
    outCoeff := outC
    outDeg := outD
    out_le := fun n => by
      dsimp only [outB, outC, outD]
      calc
        G.outCoeff * (F.outBound n + 1) ^ G.outDeg
            ≤ G.outCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.outDeg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (F.out_le n) 1) _)
        _ ≤ G.outCoeff * ((F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.outDeg n)
        _ = G.outCoeff * (F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg) := by
              rw [Nat.mul_assoc]
    circ := fun n => ⟨makeChannel n false, makeChannel n true⟩
    depth_le := fun n => by
      have hch : ∀ (useBits : Bool) (j : Fin (outB n)),
          (makeChannel n useBits j).depth ≤ F.depthBound + G.depthBound + 3 := by
        intro useBits j
        dsimp only [makeChannel]
        rw [AC0Formula.depth_orGate]
        have hmax : listNatMax ((List.ofFn fun ℓ : Fin (F.outBound n + 1) =>
            if h : j.1 < G.outBound ℓ.1 then
              let gForm := if useBits then (G.circ ℓ.1).bits ⟨j.1, h⟩
                else (G.circ ℓ.1).active ⟨j.1, h⟩
              let inp : Fin ℓ.1 → AC0Formula n := fun i =>
                (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩
              AC0Formula.andGate [(F.circ n).isLenFormula ℓ, gForm.subst inp]
            else AC0Formula.const false).map AC0Formula.depth) ≤ F.depthBound + G.depthBound + 2 := by
          rw [listNatMax_le_iff]
          intro a ha
          rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
          rcases List.mem_ofFn.mp hf with ⟨ℓ, rfl⟩
          by_cases hlt : j.1 < G.outBound ℓ.1
          · simp only [hlt, ↓reduceDIte, AC0Formula.depth_andGate, List.map_cons, List.map_nil,
              listNatMax, Nat.max_zero]
            have hd1 : ((F.circ n).isLenFormula ℓ).depth ≤ F.depthBound + 1 :=
              ((F.circ n).depth_isLenFormula_le ℓ).trans (Nat.add_le_add_right (F.depth_le n) 1)
            have hg : (if useBits then (G.circ ℓ.1).bits ⟨j.1, hlt⟩
                else (G.circ ℓ.1).active ⟨j.1, hlt⟩).depth ≤ G.depthBound := by
              cases useBits
              · exact ((G.circ ℓ.1).active_depth_le _).trans (G.depth_le _)
              · exact ((G.circ ℓ.1).bits_depth_le _).trans (G.depth_le _)
            have hd2 : ((if useBits then (G.circ ℓ.1).bits ⟨j.1, hlt⟩
                else (G.circ ℓ.1).active ⟨j.1, hlt⟩).subst
                  (fun i : Fin ℓ.1 =>
                    (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)).depth ≤
                G.depthBound + F.depthBound :=
              (AC0Formula.depth_subst_le
                (fun i : Fin ℓ.1 =>
                  (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)
                F.depthBound
                (fun i => ((F.circ n).bits_depth_le _).trans (F.depth_le n)) _).trans
                (Nat.add_le_add_right hg F.depthBound)
            omega
          · simp [hlt]
        exact (Nat.add_le_add_left hmax 1).trans (by omega)
      unfold AC0Fn.depth
      dsimp only
      rw [Nat.max_le]
      constructor <;>
      · rw [listNatMax_le_iff]
        intro a ha
        rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
        exact hch _ j
    size_le := fun n => by
      have hFsz : (F.circ n).size ≤ F.sizeCoeff * (n + 1) ^ F.sizeDeg := F.size_le n
      have hFout : F.outBound n ≤ F.outCoeff * (n + 1) ^ F.outDeg := F.out_le n
      have hpos : ∀ e, 1 ≤ (n + 1) ^ e := fun e => Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
      have hOutLe : outB n ≤ outC * (n + 1) ^ outD := by
        dsimp only [outB, outC, outD]
        calc
          G.outCoeff * (F.outBound n + 1) ^ G.outDeg
              ≤ G.outCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.outDeg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hFout 1) _)
          _ ≤ G.outCoeff * ((F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg)) :=
                Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.outDeg n)
          _ = G.outCoeff * (F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg) := by
                rw [Nat.mul_assoc]
      have hGszLe : sMaxG n ≤ sC_G * (n + 1) ^ sD_G := by
        dsimp only [sMaxG, sC_G, sD_G]
        calc
          G.sizeCoeff * (F.outBound n + 1) ^ G.sizeDeg
              ≤ G.sizeCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.sizeDeg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hFout 1) _)
          _ ≤ G.sizeCoeff * ((F.outCoeff + 1) ^ G.sizeDeg * (n + 1) ^ (F.outDeg * G.sizeDeg)) :=
                Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.sizeDeg n)
          _ = G.sizeCoeff * (F.outCoeff + 1) ^ G.sizeDeg * (n + 1) ^ (F.outDeg * G.sizeDeg) := by
                rw [Nat.mul_assoc]
      have hch_sz : ∀ (useBits : Bool) (j : Fin (outB n)),
          (makeChannel n useBits j).size ≤
            (F.outBound n + 1) *
              (2 + (F.outBound n + 2) * (F.circ n).size +
                sMaxG n * max 1 (F.circ n).size) + 1 := by
        intro useBits j
        dsimp only [makeChannel]
        rw [AC0Formula.size_orGate]
        have hbr := listNatSum_le_length_mul
          (xs := (List.ofFn fun ℓ : Fin (F.outBound n + 1) =>
            if h : j.1 < G.outBound ℓ.1 then
              let gForm := if useBits then (G.circ ℓ.1).bits ⟨j.1, h⟩
                else (G.circ ℓ.1).active ⟨j.1, h⟩
              let inp : Fin ℓ.1 → AC0Formula n := fun i =>
                (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩
              AC0Formula.andGate [(F.circ n).isLenFormula ℓ, gForm.subst inp]
            else AC0Formula.const false).map AC0Formula.size)
          (B := 2 + (F.outBound n + 2) * (F.circ n).size + sMaxG n * max 1 (F.circ n).size)
          (fun a ha => by
            rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
            rcases List.mem_ofFn.mp hf with ⟨ℓ, rfl⟩
            by_cases hlt : j.1 < G.outBound ℓ.1
            · simp only [hlt, ↓reduceDIte, AC0Formula.size_andGate, List.map_cons, List.map_nil,
                listNatSum, Nat.add_zero]
              have hs1 := (F.circ n).size_isLenFormula_le ℓ
              have hgsz : (if useBits then (G.circ ℓ.1).bits ⟨j.1, hlt⟩
                  else (G.circ ℓ.1).active ⟨j.1, hlt⟩).size ≤ sMaxG n := by
                have h1 : (if useBits then (G.circ ℓ.1).bits ⟨j.1, hlt⟩
                    else (G.circ ℓ.1).active ⟨j.1, hlt⟩).size ≤ (G.circ ℓ.1).size := by
                  cases useBits
                  · exact (G.circ ℓ.1).active_size_le _
                  · exact (G.circ ℓ.1).bits_size_le _
                have h2 : (G.circ ℓ.1).size ≤ G.sizeCoeff * (ℓ.1 + 1) ^ G.sizeDeg := G.size_le ℓ.1
                have h3 : ℓ.1 + 1 ≤ F.outBound n + 1 := Nat.add_le_add_right (Nat.le_of_lt_succ ℓ.2) 1
                exact h1.trans (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)))
              have hs2 : ((if useBits then (G.circ ℓ.1).bits ⟨j.1, hlt⟩
                  else (G.circ ℓ.1).active ⟨j.1, hlt⟩).subst
                    (fun i : Fin ℓ.1 =>
                      (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)).size ≤
                  sMaxG n * max 1 (F.circ n).size :=
                (AC0Formula.size_subst_le
                  (fun i : Fin ℓ.1 =>
                    (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩)
                  (F.circ n).size
                  (fun i => (F.circ n).bits_size_le _) _).trans
                  (Nat.mul_le_mul_right _ hgsz)
              omega
            · simp [hlt]; omega)
        simp only [List.length_map, List.length_ofFn] at hbr
        omega
      let perCh :=
        (F.outBound n + 1) *
          (2 + (F.outBound n + 2) * (F.circ n).size + sMaxG n * max 1 (F.circ n).size) + 1
      have htot : (AC0Fn.mk (makeChannel n false) (makeChannel n true)).size ≤
          1 + 2 * outB n * perCh := by
        unfold AC0Fn.size
        dsimp only
        have hA := listNatSum_le_length_mul
          (xs := List.ofFn fun j : Fin (outB n) => (makeChannel n false j).size)
          (B := perCh)
          (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hch_sz false j)
        have hB := listNatSum_le_length_mul
          (xs := List.ofFn fun j : Fin (outB n) => (makeChannel n true j).size)
          (B := perCh)
          (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hch_sz true j)
        simp only [List.length_ofFn] at hA hB
        linarith
      have hFsz1 : max 1 (F.circ n).size ≤ (F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg := by
        have h1 : 1 ≤ (n + 1) ^ F.sizeDeg := hpos F.sizeDeg
        rw [Nat.max_le]
        constructor
        · nlinarith
        · exact hFsz.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hFsz' : (F.circ n).size ≤ (F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg :=
        (Nat.le_max_right 1 _).trans hFsz1
      have hFout2 : F.outBound n + 2 ≤ (F.outCoeff + 2) * (n + 1) ^ F.outDeg := by
        have h1 := hpos F.outDeg
        nlinarith
      have hFout1 : F.outBound n + 1 ≤ (F.outCoeff + 2) * (n + 1) ^ F.outDeg := by omega
      have hGsz1 : sMaxG n ≤ (sC_G + 1) * (n + 1) ^ sD_G :=
        hGszLe.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hinner :
          2 + (F.outBound n + 2) * (F.circ n).size + sMaxG n * max 1 (F.circ n).size ≤
            (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
              (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) := by
        have hp1 : 1 ≤ (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) := hpos _
        have hm1 : (F.outBound n + 2) * (F.circ n).size ≤
            (F.outCoeff + 2) * (F.sizeCoeff + 1) * (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) := by
          calc
            (F.outBound n + 2) * (F.circ n).size
                ≤ ((F.outCoeff + 2) * (n + 1) ^ F.outDeg) *
                    ((F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg) :=
                  Nat.mul_le_mul hFout2 hFsz'
            _ = (F.outCoeff + 2) * (F.sizeCoeff + 1) * (n + 1) ^ (F.outDeg + F.sizeDeg) := by
                  rw [Nat.pow_add]; ring
            _ ≤ (F.outCoeff + 2) * (F.sizeCoeff + 1) * (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
        have hm2 : sMaxG n * max 1 (F.circ n).size ≤
            (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) := by
          calc
            sMaxG n * max 1 (F.circ n).size
                ≤ ((sC_G + 1) * (n + 1) ^ sD_G) *
                    ((F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg) :=
                  Nat.mul_le_mul hGsz1 hFsz1
            _ = (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ (sD_G + F.sizeDeg) := by
                  rw [Nat.pow_add]; ring
            _ ≤ (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
        have h2 : 2 ≤ 2 * (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G) := by nlinarith
        have hsum := Nat.add_le_add (Nat.add_le_add h2 hm1) hm2
        simpa only [Nat.add_mul] using hsum
      have hperCh : perCh ≤
          (F.outCoeff + 2) *
            (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
            (n + 1) ^ (F.outDeg + (F.outDeg + F.sizeDeg + sD_G)) := by
        dsimp only [perCh]
        have hmul := Nat.mul_le_mul hFout1 hinner
        have h1 : 1 ≤ (n + 1) ^ (F.outDeg + (F.outDeg + F.sizeDeg + sD_G)) := hpos _
        -- Use that perCh = (F.outBound n + 1) * inner + 1 and inner ≥ 2, so absorb +1 into coeff?
        -- Wait: inner ≥ 2, wait (F.outBound n + 1) ≥ 1, and (F.outCoeff + 2) ≥ 2 > F.outCoeff + 1!
        have hFout1_strict : F.outBound n + 1 + 1 ≤ (F.outCoeff + 2) * (n + 1) ^ F.outDeg := hFout2
        have hinner_pos : 1 ≤ 2 + (F.outBound n + 2) * (F.circ n).size +
            sMaxG n * max 1 (F.circ n).size := by omega
        calc
          (F.outBound n + 1) *
              (2 + (F.outBound n + 2) * (F.circ n).size + sMaxG n * max 1 (F.circ n).size) + 1
              ≤ (F.outBound n + 2) *
                  (2 + (F.outBound n + 2) * (F.circ n).size + sMaxG n * max 1 (F.circ n).size) := by
                nlinarith
          _ ≤ ((F.outCoeff + 2) * (n + 1) ^ F.outDeg) *
                ((2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
                  (n + 1) ^ (F.outDeg + F.sizeDeg + sD_G)) :=
                Nat.mul_le_mul hFout2 hinner
          _ = (F.outCoeff + 2) *
                (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
                (n + 1) ^ (F.outDeg + (F.outDeg + F.sizeDeg + sD_G)) := by
                rw [Nat.pow_add]; ring
      have hOut1 : outB n ≤ (outC + 1) * (n + 1) ^ outD :=
        hOutLe.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hmain : 2 * outB n * perCh ≤
          2 * (outC + 1) * (F.outCoeff + 2) *
            (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
            (n + 1) ^ degTot := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hOut1) hperCh
        have hexp : outD + (F.outDeg + (F.outDeg + F.sizeDeg + sD_G)) = degTot := by
          dsimp only [degTot]; omega
        calc
          2 * outB n * perCh
              ≤ (2 * ((outC + 1) * (n + 1) ^ outD)) *
                  ((F.outCoeff + 2) *
                    (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
                    (n + 1) ^ (F.outDeg + (F.outDeg + F.sizeDeg + sD_G))) := hmul
          _ = 2 * (outC + 1) * (F.outCoeff + 2) *
                (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
                (n + 1) ^ (outD + (F.outDeg + (F.outDeg + F.sizeDeg + sD_G))) := by
                rw [Nat.pow_add]; ring
          _ = _ := by rw [hexp]
      have h1tot : 1 ≤ 1 * (n + 1) ^ degTot := by simpa using hpos degTot
      calc
        (AC0Fn.mk (makeChannel n false) (makeChannel n true)).size
            ≤ 1 + 2 * outB n * perCh := htot
        _ ≤ 1 * (n + 1) ^ degTot +
              2 * (outC + 1) * (F.outCoeff + 2) *
                (2 + (F.outCoeff + 2) * (F.sizeCoeff + 1) + (sC_G + 1) * (F.sizeCoeff + 1)) *
                (n + 1) ^ degTot := Nat.add_le_add h1tot hmain
        _ = coeffTot * (n + 1) ^ degTot := by dsimp only [coeffTot]; ring }

/-- Evaluating `G.comp F` on `x` equals `G.eval (F.eval x)` identically. -/
theorem AC0FnFamily.eval_comp (G F : AC0FnFamily) (x : Word) :
    (G.comp F).eval x = G.eval (F.eval x) := by
  set n := x.length
  set ℓ0 := (F.circ n).outLenAt x
  have hℓ0_le : ℓ0 ≤ F.outBound n := (F.circ n).outLenAt_le x
  have hGout_le : G.outBound ℓ0 ≤ G.outCoeff * (F.outBound n + 1) ^ G.outDeg :=
    (G.out_le ℓ0).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hℓ0_le 1) _))
  have hfx_len : (F.eval x).length = ℓ0 := evalAC0Fn_length (F.circ n) x
  have hfx_vec : ∀ (i : Fin ℓ0),
      ((F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 hℓ0_le⟩).eval (wordToVec x) =
        wordToVec (n := ℓ0) (F.eval x) i := by
    intro i
    simp only [wordToVec, AC0FnFamily.eval, evalAC0Fn, List.getD_eq_getElem?_getD]
    have hi : i.1 < (List.ofFn fun k : Fin ℓ0 =>
        ((F.circ n).bits ⟨k.1, Nat.lt_of_lt_of_le k.2 hℓ0_le⟩).eval (wordToVec x)).length := by
      simp [i.2]
    rw [List.getElem?_eq_getElem hi]
    simp
  have hch_eval : ∀ (useBits : Bool) (j : Fin ((G.comp F).outBound n)),
      (if useBits then ((G.comp F).circ n).bits j else ((G.comp F).circ n).active j).eval
          (wordToVec x) =
        if h : j.1 < G.outBound ℓ0 then
          (if useBits then (G.circ ℓ0).bits ⟨j.1, h⟩ else (G.circ ℓ0).active ⟨j.1, h⟩).eval
            (wordToVec (F.eval x))
        else false := by
    intro useBits j
    have hdef : (if useBits then ((G.comp F).circ n).bits j else ((G.comp F).circ n).active j) =
        .orGate (List.ofFn fun ℓ : Fin (F.outBound n + 1) =>
          if h : j.1 < G.outBound ℓ.1 then
            let gForm := if useBits then (G.circ ℓ.1).bits ⟨j.1, h⟩
              else (G.circ ℓ.1).active ⟨j.1, h⟩
            let inp : Fin ℓ.1 → AC0Formula n := fun i =>
              (F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ ℓ.2)⟩
            .andGate [(F.circ n).isLenFormula ℓ, gForm.subst inp]
          else .const false) := by
      cases useBits <;> rfl
    rw [hdef, AC0Formula.eval_orGate]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and]
    constructor
    · rintro ⟨⟨ℓv, hℓv⟩, hℓ⟩
      by_cases hlt : j.1 < G.outBound ℓv
      · simp only [hlt, ↓reduceDIte, AC0Formula.eval_andGate, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, AC0Fn.eval_isLenFormula, decide_eq_true_eq] at hℓ
        obtain ⟨heq, hval⟩ := hℓ
        have hℓeq : ℓv = ℓ0 := heq.symm
        subst hℓeq
        simp only [hlt, ↓reduceDIte]
        rw [AC0Formula.eval_subst] at hval
        have hfn : (fun i : Fin ℓ0 =>
            ((F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ hℓv)⟩).eval
              (wordToVec x)) = wordToVec (F.eval x) := funext hfx_vec
        simpa only [hfn] using hval
      · simp [hlt] at hℓ
    · intro hr
      by_cases hlt : j.1 < G.outBound ℓ0
      · simp only [hlt, ↓reduceDIte] at hr
        refine ⟨⟨ℓ0, Nat.lt_succ_of_le hℓ0_le⟩, ?_⟩
        simp only [hlt, ↓reduceDIte, AC0Formula.eval_andGate, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, AC0Fn.eval_isLenFormula, decide_eq_true_eq,
          AC0Formula.eval_subst]
        refine ⟨rfl, ?_⟩
        have hfn : (fun i : Fin ℓ0 =>
            ((F.circ n).bits ⟨i.1, Nat.lt_of_lt_of_le i.2 hℓ0_le⟩).eval
              (wordToVec x)) = wordToVec (F.eval x) := funext hfx_vec
        simpa only [hfn] using hr
      · simp [hlt] at hr
  have houtLen : ((G.comp F).circ n).outLenAt x = (G.circ ℓ0).outLenAt (F.eval x) := by
    have hGout_le' : G.outBound ℓ0 ≤ (G.comp F).outBound n := by
      simpa [AC0FnFamily.comp] using hGout_le
    rw [AC0Fn.outLenAt, leadingTrueLen_eq_iff]
    have hG := (leadingTrueLen_eq_iff
      (List.ofFn fun j : Fin (G.outBound ℓ0) => (G.circ ℓ0).active j |>.eval (wordToVec (F.eval x)))
      ((G.circ ℓ0).outLenAt (F.eval x))).mp rfl
    simp only [List.length_ofFn] at hG ⊢
    obtain ⟨hGle, hGall, hGstop⟩ := hG
    refine ⟨hGle.trans hGout_le', fun i hi => ?_, fun hlt => ?_⟩
    · have hi' : i < (G.comp F).outBound n := Nat.lt_of_lt_of_le hi (hGle.trans hGout_le')
      have hiG : i < G.outBound ℓ0 := Nat.lt_of_lt_of_le hi hGle
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some]
      have hact := hch_eval false ⟨i, hi'⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hiG, ↓reduceDIte] at hact
      rw [hact]
      have hg := hGall i hi
      simpa [List.getD_eq_getElem?_getD, hiG] using hg
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
      have hact := hch_eval false ⟨(G.circ ℓ0).outLenAt (F.eval x), hlt⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      rw [hact]
      split_ifs with hlt'
      · have hg := hGstop hlt'
        simpa [List.getD_eq_getElem?_getD, hlt'] using hg
      · rfl
  change evalAC0Fn ((G.comp F).circ n) x = evalAC0Fn (G.circ (F.eval x).length) (F.eval x)
  rw [hfx_len]
  apply List.ext_getElem
  · simp [evalAC0Fn, houtLen]
  · intro i h1 h2
    simp only [evalAC0Fn_length] at h1 h2
    simp only [evalAC0Fn, List.getElem_ofFn]
    have hiG : i < G.outBound ℓ0 := Nat.lt_of_lt_of_le h2 ((G.circ ℓ0).outLenAt_le (F.eval x))
    have hbit := hch_eval true ⟨i, Nat.lt_of_lt_of_le h1 (((G.comp F).circ n).outLenAt_le x)⟩
    simp only [↓reduceIte, hiG, ↓reduceDIte] at hbit
    exact hbit

/-- Composition closure of `InAC0Fn`: if `f` and `g` are `AC⁰`-computable, so is `g ∘ f`. -/
theorem ac0Fn_comp {f g : Word → Word} (hf : InAC0Fn f) (hg : InAC0Fn g) :
    InAC0Fn (fun x => g (f x)) := by
  rcases hf with ⟨F, hF⟩
  rcases hg with ⟨G, hG⟩
  exact ⟨G.comp F, fun x => by rw [AC0FnFamily.eval_comp, hF, hG]⟩

/-- Transitivity of `AC⁰` many-one reducibility (`ac0Red_trans`). -/
theorem ac0Red_trans {A B C : Word → Bool} (hAB : IsAC0Red A B) (hBC : IsAC0Red B C) :
    IsAC0Red A C := by
  rcases hAB with ⟨f, hf, hred1⟩
  rcases hBC with ⟨g, hg, hred2⟩
  exact ⟨fun x => g (f x), ac0Fn_comp hf hg, fun x => (hred1 x).trans (hred2 (f x))⟩

/-- Composes two fixed-output-length `AC⁰` families directly while preserving fixed output length. -/
theorem ac0FixedFn_comp {f g : Word → Word} (hf : InAC0FixedFn f) (hg : InAC0FixedFn g) :
    InAC0FixedFn (fun x => g (f x)) := by
  rcases hf with ⟨F, hFfix, hF⟩
  rcases hg with ⟨G, hGfix, hG⟩
  let outB : Nat → Nat := fun n => G.outBound (F.outBound n)
  let outC := G.outCoeff * (F.outCoeff + 1) ^ G.outDeg
  let outD := F.outDeg * G.outDeg
  let sC_G := G.sizeCoeff * (F.outCoeff + 1) ^ G.sizeDeg
  let sD_G := F.outDeg * G.sizeDeg
  let degTot := outD + sD_G + F.sizeDeg
  let coeffTot := 1 + outC + outC * (sC_G + 1) * (F.sizeCoeff + 1)
  refine ⟨{
    depthBound := G.depthBound + F.depthBound
    sizeCoeff := coeffTot
    sizeDeg := degTot
    outBound := outB
    outCoeff := outC
    outDeg := outD
    out_le := fun n => by
      dsimp only [outB, outC, outD]
      calc
        G.outBound (F.outBound n)
            ≤ G.outCoeff * (F.outBound n + 1) ^ G.outDeg := G.out_le _
        _ ≤ G.outCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.outDeg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (F.out_le n) 1) _)
        _ ≤ G.outCoeff * ((F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.outDeg n)
        _ = _ := by rw [Nat.mul_assoc]
    circ := fun n =>
      AC0Fn.ofFixed fun j => ((G.circ (F.outBound n)).bits j).subst (fun i => (F.circ n).bits i)
    depth_le := fun n => by
      unfold AC0Fn.depth AC0Fn.ofFixed
      rw [Nat.max_le]
      constructor
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
        exact (AC0Formula.depth_subst_le _ F.depthBound
          (fun i => ((F.circ n).bits_depth_le i).trans (F.depth_le n)) _).trans
          (Nat.add_le_add_right (((G.circ _).bits_depth_le j).trans (G.depth_le _)) _)
    size_le := fun n => by
      unfold AC0Fn.size AC0Fn.ofFixed
      dsimp only
      have hpos : ∀ e, 1 ≤ (n + 1) ^ e := fun e => Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
      have hOut : outB n ≤ outC * (n + 1) ^ outD := by
        dsimp only [outB, outC, outD]
        calc
          G.outBound (F.outBound n)
              ≤ G.outCoeff * (F.outBound n + 1) ^ G.outDeg := G.out_le _
          _ ≤ G.outCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.outDeg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (F.out_le n) 1) _)
          _ ≤ G.outCoeff * ((F.outCoeff + 1) ^ G.outDeg * (n + 1) ^ (F.outDeg * G.outDeg)) :=
                Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.outDeg n)
          _ = _ := by rw [Nat.mul_assoc]
      have hGsz : (G.circ (F.outBound n)).size ≤ sC_G * (n + 1) ^ sD_G := by
        dsimp only [sC_G, sD_G]
        calc
          (G.circ (F.outBound n)).size
              ≤ G.sizeCoeff * (F.outBound n + 1) ^ G.sizeDeg := G.size_le _
          _ ≤ G.sizeCoeff * (F.outCoeff * (n + 1) ^ F.outDeg + 1) ^ G.sizeDeg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (F.out_le n) 1) _)
          _ ≤ G.sizeCoeff * ((F.outCoeff + 1) ^ G.sizeDeg * (n + 1) ^ (F.outDeg * G.sizeDeg)) :=
                Nat.mul_le_mul_left _ (poly_comp_pow_le F.outCoeff F.outDeg G.sizeDeg n)
          _ = _ := by rw [Nat.mul_assoc]
      have hFsz1 : max 1 (F.circ n).size ≤ (F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg := by
        have h1 := hpos F.sizeDeg
        rw [Nat.max_le]
        exact ⟨by nlinarith, (F.size_le n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      have hA := listNatSum_le_length_mul
        (xs := List.ofFn fun _ : Fin (outB n) => (AC0Formula.const (n := n) true).size)
        (B := 1) (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
      have hB := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin (outB n) =>
          (((G.circ (F.outBound n)).bits j).subst fun i => (F.circ n).bits i).size)
        (B := (G.circ (F.outBound n)).size * max 1 (F.circ n).size)
        (fun a ha => by
          rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
          exact (AC0Formula.size_subst_le _ (F.circ n).size
            (fun i => (F.circ n).bits_size_le i) _).trans
            (Nat.mul_le_mul_right _ ((G.circ _).bits_size_le j)))
      simp only [List.length_ofFn, Nat.mul_one] at hA hB
      have h1 : 1 ≤ 1 * (n + 1) ^ degTot := by simpa using hpos degTot
      have h2 : outB n ≤ outC * (n + 1) ^ degTot :=
        hOut.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
      have hGsz1 : (G.circ (F.outBound n)).size ≤ (sC_G + 1) * (n + 1) ^ sD_G :=
        hGsz.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have h3 : outB n * ((G.circ (F.outBound n)).size * max 1 (F.circ n).size) ≤
          outC * (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ degTot := by
        calc
          outB n * ((G.circ (F.outBound n)).size * max 1 (F.circ n).size)
              ≤ (outC * (n + 1) ^ outD) *
                  (((sC_G + 1) * (n + 1) ^ sD_G) * ((F.sizeCoeff + 1) * (n + 1) ^ F.sizeDeg)) :=
                Nat.mul_le_mul hOut (Nat.mul_le_mul hGsz1 hFsz1)
          _ = outC * (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ degTot := by
                dsimp only [degTot]; rw [Nat.pow_add, Nat.pow_add]; ring
      calc
        1 + listNatSum _ + listNatSum _
            ≤ 1 + outB n + outB n * ((G.circ (F.outBound n)).size * max 1 (F.circ n).size) := by
              omega
        _ ≤ 1 * (n + 1) ^ degTot + outC * (n + 1) ^ degTot +
              outC * (sC_G + 1) * (F.sizeCoeff + 1) * (n + 1) ^ degTot :=
              Nat.add_le_add (Nat.add_le_add h1 h2) h3
        _ = coeffTot * (n + 1) ^ degTot := by dsimp only [coeffTot]; rw [Nat.add_mul, Nat.add_mul]
  }, fun _ _ => rfl, fun x => by
    have hFfixed : F.circ x.length = AC0Fn.ofFixed (F.circ x.length).bits := by
      cases hc : F.circ x.length with
      | mk act bits =>
          unfold AC0Fn.ofFixed
          congr 1
          funext j
          have h := hFfix x.length j
          simpa [hc] using h
    have hFx : F.eval x = List.ofFn (fun i : Fin (F.outBound x.length) =>
        ((F.circ x.length).bits i).eval (wordToVec x)) := by
      change evalAC0Fn (F.circ x.length) x = _
      conv_lhs => rw [hFfixed]
      rw [evalAC0Fn_ofFixed]
    have hFlen : (F.eval x).length = F.outBound x.length := by rw [hFx, List.length_ofFn]
    have hGfixed : G.circ (F.outBound x.length) =
        AC0Fn.ofFixed (G.circ (F.outBound x.length)).bits := by
      cases hc : G.circ (F.outBound x.length) with
      | mk act bits =>
          unfold AC0Fn.ofFixed
          congr 1
          funext j
          have h := hGfix (F.outBound x.length) j
          simpa [hc] using h
    change evalAC0Fn (AC0Fn.ofFixed _) x = g (f x)
    rw [← hG, ← hF]
    change evalAC0Fn (AC0Fn.ofFixed _) x = evalAC0Fn (G.circ (F.eval x).length) (F.eval x)
    rw [hFlen]
    conv_rhs => rw [hGfixed]
    rw [evalAC0Fn_ofFixed, evalAC0Fn_ofFixed]
    apply List.ext_getElem
    · simp [outB]
    · intro i h1 h2
      simp only [List.getElem_ofFn, AC0Formula.eval_subst]
      congr 1
      funext k
      rw [hFx]
      simp [wordToVec, List.getD_eq_getElem?_getD]⟩

/-- Transitivity of length-regular `AC⁰` reducibility (`ac0FixedRed_trans`). -/
theorem ac0FixedRed_trans {A B C : Word → Bool} (hAB : IsAC0FixedRed A B) (hBC : IsAC0FixedRed B C) :
    IsAC0FixedRed A C := by
  rcases hAB with ⟨f, hf, h1⟩
  rcases hBC with ⟨g, hg, h2⟩
  exact ⟨fun x => g (f x), ac0FixedFn_comp hf hg, fun x => (h1 x).trans (h2 (f x))⟩

/-- A function `f : Word → Word` is strictly length-increasing (`|x| < |f(x)|`). -/
def IsLengthIncreasing (f : Word → Word) : Prop :=
  ∀ x : Word, x.length < (f x).length

/-- A function `f : Word → Word` is length-regular with output length schedule `L : Nat → Nat`. -/
def IsLengthRegular (f : Word → Word) (L : Nat → Nat) : Prop :=
  ∀ x : Word, (f x).length = L x.length

/-- A function `f : Word → Word` is `1-1` and `AC⁰`-invertible (`IsAC0Invertible f`). -/
def IsAC0Invertible (f : Word → Word) : Prop :=
  Function.Injective f ∧ ∃ inv : Word → Word, InAC0Fn inv ∧ ∀ x : Word, inv (f x) = x

/-- Languages `A` and `B` are `AC⁰`-isomorphic (`A ≅_{AC⁰} B`) iff there exists a bijection
`h : Word → Word` with both `h` and `h⁻¹` computable in `AC⁰` preserving membership. -/
def IsAC0Isomorphic (A B : Word → Bool) : Prop :=
  ∃ h hInv : Word → Word,
    InAC0Fn h ∧ InAC0Fn hInv ∧
    (∀ x : Word, hInv (h x) = x) ∧
    (∀ y : Word, h (hInv y) = y) ∧
    (∀ x : Word, A x = B (h x))

/-- Reflexivity of `AC⁰`-isomorphism. -/
theorem ac0Iso_refl (A : Word → Bool) : IsAC0Isomorphic A A :=
  ⟨id, id, nc0_subset_ac0 id_inNC0Fn, nc0_subset_ac0 id_inNC0Fn, fun _ => rfl, fun _ => rfl,
   fun _ => rfl⟩

/-- Symmetry of `AC⁰`-isomorphism. -/
theorem ac0Iso_symm {A B : Word → Bool} (h : IsAC0Isomorphic A B) : IsAC0Isomorphic B A := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hmem⟩
  exact ⟨g, f, hg, hf, hfg, hgf, fun y => by rw [hmem (g y), hfg y]⟩

/-- Transitivity of `AC⁰`-isomorphism. -/
theorem ac0Iso_trans {A B C : Word → Bool}
    (h1 : IsAC0Isomorphic A B) (h2 : IsAC0Isomorphic B C) : IsAC0Isomorphic A C := by
  rcases h1 with ⟨f1, g1, hf1, hg1, hgf1, hfg1, hm1⟩
  rcases h2 with ⟨f2, g2, hf2, hg2, hgf2, hfg2, hm2⟩
  refine ⟨fun x => f2 (f1 x), fun z => g1 (g2 z),
    ac0Fn_comp hf1 hf2, ac0Fn_comp hg2 hg1, ?_, ?_, ?_⟩
  · intro x; dsimp only; rw [hgf2, hgf1]
  · intro z; dsimp only; rw [hfg1, hfg2]
  · intro x; dsimp only; rw [hm1, hm2]

/-! ## Section 3: Restrictions, Formula Simplification, and Clean Decision Trees -/

/-- A restriction on `n` Boolean variables: `some b` fixes coordinate `i` to `b`; `none` leaves
coordinate `i` live. -/
abbrev Restr (n : Nat) := Fin n → Option Bool

/-- The empty restriction leaving all `n` variables live. -/
def emptyRestr (n : Nat) : Restr n := fun _ => none

/-- Extends a restriction `ρ : Restr n` by an assignment `x : Fin n → Bool` on live variables. -/
def extendRestr {n : Nat} (ρ : Restr n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- Updates a restriction `ρ` at coordinate `v` to `some b`. -/
def setRestr {n : Nat} (ρ : Restr n) (v : Fin n) (b : Bool) : Restr n :=
  fun i => if i = v then some b else ρ i

/-- Composes two restrictions `ρ₁` then `ρ₂`: coordinates fixed by `ρ₁` stay fixed; coordinates
left live by `ρ₁` inherit `ρ₂`. -/
def compRestr {n : Nat} (ρ₁ ρ₂ : Restr n) : Restr n :=
  fun i => match ρ₁ i with | some b => some b | none => ρ₂ i

/-- `extendRestr (compRestr ρ₁ ρ₂) x = extendRestr ρ₁ (extendRestr ρ₂ x)`. -/
theorem extendRestr_comp {n : Nat} (ρ₁ ρ₂ : Restr n) (x : Fin n → Bool) :
    extendRestr (compRestr ρ₁ ρ₂) x = extendRestr ρ₁ (extendRestr ρ₂ x) := by
  funext i
  cases h : ρ₁ i <;> simp [extendRestr, compRestr, h]

/-- Number of live (`none`) coordinates of `ρ : Restr n`. -/
def numFree {n : Nat} (ρ : Restr n) : Nat :=
  (Finset.univ.filter fun i : Fin n => (ρ i).isNone).card

/-- Setting a currently live coordinate `v` strictly decreases `numFree` by `1`. -/
theorem numFree_setRestr {n : Nat} (ρ : Restr n) {v : Fin n} (hv : ρ v = none) (b : Bool) :
    numFree (setRestr ρ v b) + 1 = numFree ρ := by
  unfold numFree
  have hsub : (Finset.univ.filter fun i : Fin n => (setRestr ρ v b i).isNone) =
      (Finset.univ.filter fun i : Fin n => (ρ i).isNone).erase v := by
    ext i
    by_cases hi : i = v
    · subst hi; simp [setRestr]
    · simp [setRestr, hi]
  rw [hsub]
  have hmem : v ∈ Finset.univ.filter fun i : Fin n => (ρ i).isNone := by simp [hv]
  exact Finset.card_erase_add_one hmem

/-- Applies restriction `ρ : Restr n` to an `AC0Formula n` with constant-folding simplification
(`andGate` short-circuits on `const false` and drops `const true`; `orGate` short-circuits on
`const true` and drops `const false`). -/
def AC0Formula.applyRestriction {n : Nat} (ρ : Restr n) (f : AC0Formula n) : AC0Formula n :=
  match f with
  | .const b => .const b
  | .lit i neg =>
      match ρ i with
      | some v => .const (xor v neg)
      | none => .lit i neg
  | .andGate cs =>
      let cs' := cs.attach.map fun c => c.1.applyRestriction ρ
      if cs'.any (fun c => decide (c.isConst = some false)) then .const false
      else
        let filt := cs'.filter (fun c => !decide (c.isConst = some true))
        match filt with
        | [] => .const true
        | [c] => c
        | _ => .andGate filt
  | .orGate cs =>
      let cs' := cs.attach.map fun c => c.1.applyRestriction ρ
      if cs'.any (fun c => decide (c.isConst = some true)) then .const true
      else
        let filt := cs'.filter (fun c => !decide (c.isConst = some false))
        match filt with
        | [] => .const false
        | [c] => c
        | _ => .orGate filt
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

/-- Simplifies `AC0Formula.applyRestriction` on `const`. -/
@[simp] theorem AC0Formula.applyRestriction_const {n : Nat} (ρ : Restr n) (b : Bool) :
    (AC0Formula.const b).applyRestriction ρ = .const b := by rw [AC0Formula.applyRestriction]

/-- Simplifies `AC0Formula.applyRestriction` on `lit`. -/
@[simp] theorem AC0Formula.applyRestriction_lit {n : Nat} (ρ : Restr n) (i : Fin n) (neg : Bool) :
    (AC0Formula.lit i neg).applyRestriction ρ =
      match ρ i with
      | some v => .const (xor v neg)
      | none => .lit i neg := by rw [AC0Formula.applyRestriction]

/-- If `c.isConst = some b`, then `c = .const b`. -/
private theorem eq_const_of_isConst {n : Nat} {c : AC0Formula n} {b : Bool}
    (h : c.isConst = some b) : c = .const b := by
  cases c with
  | const b' => simp [AC0Formula.isConst] at h; rw [h]
  | lit _ _ => simp [AC0Formula.isConst] at h
  | andGate _ => simp [AC0Formula.isConst] at h
  | orGate _ => simp [AC0Formula.isConst] at h

/-- Exact soundness of `applyRestriction`: `(f.applyRestriction ρ).eval x = f.eval (extendRestr ρ x)`. -/
theorem AC0Formula.eval_applyRestriction {n : Nat} (ρ : Restr n) (f : AC0Formula n)
    (x : Fin n → Bool) :
    (f.applyRestriction ρ).eval x = f.eval (extendRestr ρ x) := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit i neg =>
      cases h : ρ i <;> simp [extendRestr, h]
  | hand cs ih =>
      rw [AC0Formula.applyRestriction, list_attach_map, AC0Formula.eval_andGate]
      set cs' := cs.map (AC0Formula.applyRestriction ρ)
      have hcs'_eval : cs'.all (fun c => c.eval x) = cs.all (fun c => c.eval (extendRestr ρ x)) := by
        dsimp only [cs']
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
            simp only [List.map_cons, List.all_cons]
            rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
      rw [← hcs'_eval]
      split_ifs with hfalse
      · simp only [List.any_eq_true, decide_eq_true_eq] at hfalse
        rcases hfalse with ⟨c, hc, hcf⟩
        obtain rfl := eq_const_of_isConst hcf
        simp only [AC0Formula.eval_const]
        symm
        rw [Bool.eq_false_iff]
        intro hall
        have := (List.all_eq_true.mp hall) (AC0Formula.const false) hc
        simp at this
      · have hfilt_eq : (cs'.filter (fun c => !decide (c.isConst = some true))).all (fun c => c.eval x) =
            cs'.all (fun c => c.eval x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · intro h c hc
            by_cases hct : c.isConst = some true
            · obtain rfl := eq_const_of_isConst hct; simp
            · exact h c ⟨hc, hct⟩
          · intro h c hc
            exact h c hc.1
        rw [← hfilt_eq]
        dsimp only
        cases hfilt : cs'.filter (fun c => !decide (c.isConst = some true)) with
        | nil => simp
        | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest' => simp
  | hor cs ih =>
      rw [AC0Formula.applyRestriction, list_attach_map, AC0Formula.eval_orGate]
      set cs' := cs.map (AC0Formula.applyRestriction ρ)
      have hcs'_eval : cs'.any (fun c => c.eval x) = cs.any (fun c => c.eval (extendRestr ρ x)) := by
        dsimp only [cs']
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
            simp only [List.map_cons, List.any_cons]
            rw [ih c (List.mem_cons_self ..), ihc (fun d hd => ih d (List.mem_cons_of_mem _ hd))]
      rw [← hcs'_eval]
      split_ifs with htrue
      · simp only [List.any_eq_true, decide_eq_true_eq] at htrue
        rcases htrue with ⟨c, hc, hct⟩
        obtain rfl := eq_const_of_isConst hct
        simp only [AC0Formula.eval_const]
        symm
        exact List.any_eq_true.mpr ⟨AC0Formula.const true, hc, by simp⟩
      · have hfilt_eq : (cs'.filter (fun c => !decide (c.isConst = some false))).any (fun c => c.eval x) =
            cs'.any (fun c => c.eval x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · rintro ⟨c, ⟨hc, _⟩, hce⟩; exact ⟨c, hc, hce⟩
          · rintro ⟨c, hc, hce⟩
            refine ⟨c, ⟨hc, ?_⟩, hce⟩
            intro hcf; obtain rfl := eq_const_of_isConst hcf; simp at hce
        rw [← hfilt_eq]
        dsimp only
        cases hfilt : cs'.filter (fun c => !decide (c.isConst = some false)) with
        | nil => simp
        | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest' => simp

/-- `applyRestriction` never increases formula depth. -/
theorem AC0Formula.depth_applyRestriction_le {n : Nat} (ρ : Restr n) (f : AC0Formula n) :
    (f.applyRestriction ρ).depth ≤ f.depth := by
  induction f using AC0Formula.recOnList with
  | hconst _ => simp
  | hlit i neg => cases h : ρ i <;> simp [h]
  | hand cs ih =>
      rw [AC0Formula.applyRestriction, list_attach_map, AC0Formula.depth_andGate]
      set cs' := cs.map (AC0Formula.applyRestriction ρ)
      have hle_child : ∀ c ∈ cs', c.depth ≤ listNatMax (cs.map AC0Formula.depth) := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
        exact (ih d hd).trans (le_listNatMax (List.mem_map.mpr ⟨d, hd, rfl⟩))
      split_ifs
      · simp
      · dsimp only
        cases hfilt : cs'.filter (fun c => !decide (c.isConst = some true)) with
        | nil => simp
        | cons a rest =>
            cases rest with
            | nil =>
                dsimp only
                have ha : a ∈ cs' := by
                  have hmem : a ∈ cs'.filter (fun c => !decide (c.isConst = some true)) := by
                    rw [hfilt]; exact List.mem_cons_self ..
                  exact (List.mem_filter.mp hmem).1
                have := hle_child a ha
                omega
            | cons b rest' =>
                dsimp only
                rw [AC0Formula.depth_andGate]
                have hmax : listNatMax ((a :: b :: rest').map AC0Formula.depth) ≤
                    listNatMax (cs.map AC0Formula.depth) := by
                  rw [listNatMax_le_iff]
                  intro k hk
                  rcases List.mem_map.mp hk with ⟨c, hc, rfl⟩
                  have hmem : c ∈ cs'.filter (fun c => !decide (c.isConst = some true)) := by
                    rw [hfilt]; exact hc
                  exact hle_child c (List.mem_filter.mp hmem).1
                omega
  | hor cs ih =>
      rw [AC0Formula.applyRestriction, list_attach_map, AC0Formula.depth_orGate]
      set cs' := cs.map (AC0Formula.applyRestriction ρ)
      have hle_child : ∀ c ∈ cs', c.depth ≤ listNatMax (cs.map AC0Formula.depth) := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
        exact (ih d hd).trans (le_listNatMax (List.mem_map.mpr ⟨d, hd, rfl⟩))
      split_ifs
      · simp
      · dsimp only
        cases hfilt : cs'.filter (fun c => !decide (c.isConst = some false)) with
        | nil => simp
        | cons a rest =>
            cases rest with
            | nil =>
                dsimp only
                have ha : a ∈ cs' := by
                  have hmem : a ∈ cs'.filter (fun c => !decide (c.isConst = some false)) := by
                    rw [hfilt]; exact List.mem_cons_self ..
                  exact (List.mem_filter.mp hmem).1
                have := hle_child a ha
                omega
            | cons b rest' =>
                dsimp only
                rw [AC0Formula.depth_orGate]
                have hmax : listNatMax ((a :: b :: rest').map AC0Formula.depth) ≤
                    listNatMax (cs.map AC0Formula.depth) := by
                  rw [listNatMax_le_iff]
                  intro k hk
                  rcases List.mem_map.mp hk with ⟨c, hc, rfl⟩
                  have hmem : c ∈ cs'.filter (fun c => !decide (c.isConst = some false)) := by
                    rw [hfilt]; exact hc
                  exact hle_child c (List.mem_filter.mp hmem).1
                omega

/-- Boolean decision tree on `n` variables (`branch v lo hi` evaluates `hi` when `x v = true`
and `lo` when `x v = false`). -/
inductive DT (n : Nat) where
  | leaf (b : Bool)
  | branch (v : Fin n) (lo hi : DT n)
  deriving DecidableEq, Repr

/-- Evaluates a decision tree `DT n` on `x : Fin n → Bool`. -/
def DT.eval {n : Nat} : DT n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Depth (maximum number of variable queries along any root-to-leaf path) of `DT n`. -/
def DT.depth {n : Nat} : DT n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Negates all leaves of a `DT n`, preserving depth identically. -/
def DT.neg {n : Nat} : DT n → DT n
  | .leaf b => .leaf (!b)
  | .branch v lo hi => .branch v lo.neg hi.neg

/-- `DT.neg` flips the evaluated output bit. -/
@[simp] theorem DT.eval_neg {n : Nat} (t : DT n) (x : Fin n → Bool) :
    t.neg.eval x = !(t.eval x) := by
  induction t with
  | leaf b => rfl
  | branch v lo hi ihlo ihhi =>
      cases hv : x v <;> simp [DT.neg, DT.eval, hv, ihlo, ihhi]

/-- `DT.neg` preserves depth identically. -/
@[simp] theorem DT.depth_neg {n : Nat} (t : DT n) : t.neg.depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi => simp [DT.neg, DT.depth, ihlo, ihhi]

/-- Cleanliness predicate `DT.CleanAvoid seen t`: no variable in `seen` is queried in `t`, and no
variable is queried twice along any root-to-leaf path. -/
def DT.CleanAvoid {n : Nat} (seen : Finset (Fin n)) : DT n → Prop
  | .leaf _ => True
  | .branch v lo hi =>
      v ∉ seen ∧ lo.CleanAvoid (insert v seen) ∧ hi.CleanAvoid (insert v seen)

/-- A decision tree is clean if no variable is queried twice along any path. -/
def DT.Clean {n : Nat} (t : DT n) : Prop := t.CleanAvoid ∅

/-- `DT.CleanAvoid` is preserved by `DT.neg`. -/
theorem DT.cleanAvoid_neg {n : Nat} {seen : Finset (Fin n)} {t : DT n}
    (h : t.CleanAvoid seen) : t.neg.CleanAvoid seen := by
  induction t generalizing seen with
  | leaf _ => trivial
  | branch v lo hi ihlo ihhi =>
      exact ⟨h.1, ihlo h.2.1, ihhi h.2.2⟩

/-- `DT.Clean` is preserved by `DT.neg`. -/
theorem DT.clean_neg {n : Nat} {t : DT n} (h : t.Clean) : t.neg.Clean :=
  DT.cleanAvoid_neg h

/-- Restricts a decision tree `t : DT n` by `ρ : Restr n`, collapsing fixed branches. -/
def DT.restrict {n : Nat} (ρ : Restr n) : DT n → DT n
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match ρ v with
      | some true => hi.restrict ρ
      | some false => lo.restrict ρ
      | none => .branch v (lo.restrict ρ) (hi.restrict ρ)

/-- `DT.restrict` commutes with `extendRestr`. -/
theorem DT.eval_restrict {n : Nat} (ρ : Restr n) (t : DT n) (x : Fin n → Bool) :
    (t.restrict ρ).eval x = t.eval (extendRestr ρ x) := by
  induction t with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      cases h : ρ v with
      | none =>
          simp only [DT.restrict, h, DT.eval, extendRestr, Option.getD_none]
          cases x v <;> simp [ihlo, ihhi]
      | some b =>
          cases b <;> simp [DT.restrict, h, DT.eval, extendRestr, ihlo, ihhi]

/-- `DT.restrict` never increases depth. -/
theorem DT.depth_restrict_le {n : Nat} (ρ : Restr n) (t : DT n) :
    (t.restrict ρ).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [DT.restrict, DT.depth]
  | branch v lo hi ihlo ihhi =>
      cases h : ρ v with
      | none =>
          simp only [DT.restrict, h, DT.depth]
          omega
      | some b =>
          cases b <;> simp only [DT.restrict, h, DT.depth] <;> omega

/-- `DT.CleanAvoid` is monotone in shrinking `seen`. -/
theorem DT.cleanAvoid_mono {n : Nat} {s₁ s₂ : Finset (Fin n)} {t : DT n}
    (hsub : s₁ ⊆ s₂) (h : t.CleanAvoid s₂) : t.CleanAvoid s₁ := by
  induction t generalizing s₁ s₂ with
  | leaf _ => trivial
  | branch v lo hi ihlo ihhi =>
      exact ⟨fun hv => h.1 (hsub hv),
        ihlo (Finset.insert_subset_insert v hsub) h.2.1,
        ihhi (Finset.insert_subset_insert v hsub) h.2.2⟩

/-- `DT.restrict` preserves cleanliness. -/
theorem DT.cleanAvoid_restrict {n : Nat} (ρ : Restr n) {seen : Finset (Fin n)} {t : DT n}
    (h : t.CleanAvoid seen) : (t.restrict ρ).CleanAvoid seen := by
  induction t generalizing seen with
  | leaf _ => trivial
  | branch v lo hi ihlo ihhi =>
      cases hρ : ρ v with
      | none =>
          simp only [DT.restrict, hρ]
          exact ⟨h.1, ihlo h.2.1, ihhi h.2.2⟩
      | some b =>
          cases b <;> simp only [DT.restrict, hρ]
          · exact ihlo (DT.cleanAvoid_mono (Finset.subset_insert v seen) h.2.1)
          · exact ihhi (DT.cleanAvoid_mono (Finset.subset_insert v seen) h.2.2)

/-- Compiles any `DT n` into an equivalent fan-in-`2` `NC0Tree n` of depth at most `2 * t.depth`. -/
def DT.toNC0Tree {n : Nat} : DT n → NC0Tree n
  | .leaf b => .const b
  | .branch v lo hi =>
      .or (.and (.var v) hi.toNC0Tree) (.and (.not (.var v)) lo.toNC0Tree)

/-- `DT.toNC0Tree` preserves evaluation identically. -/
theorem DT.eval_toNC0Tree {n : Nat} (t : DT n) (x : Fin n → Bool) :
    t.toNC0Tree.eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      cases hv : x v <;> simp [DT.toNC0Tree, NC0Tree.eval, DT.eval, hv, ihlo, ihhi]

/-- `DT.toNC0Tree` has depth at most `2 * t.depth`. -/
theorem DT.depth_toNC0Tree_le {n : Nat} (t : DT n) : t.toNC0Tree.depth ≤ 2 * t.depth := by
  induction t with
  | leaf _ => simp [DT.toNC0Tree, NC0Tree.depth, DT.depth]
  | branch v lo hi ihlo ihhi =>
      simp only [DT.toNC0Tree, NC0Tree.depth, DT.depth, Nat.zero_max]
      omega

private theorem dt_toNC0Tree_size_add6 {n : Nat} (t : DT n) :
    t.toNC0Tree.size + 6 ≤ 7 * 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [DT.toNC0Tree, NC0Tree.size, DT.depth]
  | branch v lo hi ihlo ihhi =>
      simp only [DT.toNC0Tree, NC0Tree.size, DT.depth]
      have h1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have h3 : 2 ^ (1 + max lo.depth hi.depth) = 2 * 2 ^ max lo.depth hi.depth := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      omega

/-- `DT.toNC0Tree` has AST size at most `7 * 2 ^ t.depth`. -/
theorem DT.size_toNC0Tree_le {n : Nat} (t : DT n) : t.toNC0Tree.size ≤ 7 * 2 ^ t.depth := by
  have h := dt_toNC0Tree_size_add6 t
  omega

/-- A conjunction term on `n` Boolean variables: a list of `(variable, required_value)` pairs. -/
abbrev Term (n : Nat) := List (Fin n × Bool)

/-- A disjunctive normal form on `n` Boolean variables: a list of terms. -/
abbrev DNF (n : Nat) := List (Term n)

/-- Evaluates a single `Term n` on `x : Fin n → Bool`. -/
def evalTerm {n : Nat} (t : Term n) (x : Fin n → Bool) : Bool :=
  t.all fun p => decide (x p.1 = p.2)

/-- Evaluates a `DNF n` on `x : Fin n → Bool`. -/
def evalDNF {n : Nat} (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any fun t => evalTerm t x

/-- Width-`w` well-formedness for a term: length `≤ w` and all variable indices distinct. -/
def TermValid {n : Nat} (w : Nat) (t : Term n) : Prop :=
  t.length ≤ w ∧ (t.map Prod.fst).Nodup

/-- Width-`w` well-formedness for a DNF: every term satisfies `TermValid w`. -/
def DNFValid {n : Nat} (w : Nat) (F : DNF n) : Prop :=
  ∀ t ∈ F, TermValid w t

/-- Converts a decision tree `t : DT n` into an equivalent DNF by collecting all accepting paths. -/
def DT.toDNF {n : Nat} : DT n → DNF n
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      lo.toDNF.map (fun t => (v, false) :: t) ++ hi.toDNF.map (fun t => (v, true) :: t)

/-- `DT.toDNF` computes the exact same Boolean function as `t`. -/
theorem DT.eval_toDNF {n : Nat} (t : DT n) (x : Fin n → Bool) :
    evalDNF t.toDNF x = t.eval x := by
  induction t with
  | leaf b => cases b <;> rfl
  | branch v lo hi ihlo ihhi =>
      simp only [DT.toDNF, evalDNF, List.any_append, List.any_map, Function.comp_def, DT.eval]
      have hlo : (lo.toDNF.any fun t => evalTerm ((v, false) :: t) x) =
          (decide (x v = false) && evalDNF lo.toDNF x) := by
        unfold evalDNF
        cases hv : x v <;> simp [evalTerm, hv]
      have hhi : (hi.toDNF.any fun t => evalTerm ((v, true) :: t) x) =
          (decide (x v = true) && evalDNF hi.toDNF x) := by
        unfold evalDNF
        cases hv : x v <;> simp [evalTerm, hv]
      rw [hlo, hhi, ihlo, ihhi]
      cases x v <;> simp

/-- Every term emitted by `DT.toDNF` on a clean tree has length `≤ t.depth`, distinct variables,
and avoids `seen`. -/
theorem DT.toDNF_valid_avoid {n : Nat} {seen : Finset (Fin n)} {t : DT n}
    (hc : t.CleanAvoid seen) :
    ∀ term ∈ t.toDNF, term.length ≤ t.depth ∧ (term.map Prod.fst).Nodup ∧
      ∀ p ∈ term, p.1 ∉ seen := by
  induction t generalizing seen with
  | leaf b =>
      cases b with
      | false => intro term ht; simp [DT.toDNF] at ht
      | true =>
          intro term ht
          simp only [DT.toDNF, List.mem_singleton] at ht
          subst ht
          simp [DT.depth]
  | branch v lo hi ihlo ihhi =>
      intro term ht
      simp only [DT.toDNF, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩
      · obtain ⟨hlen, hnd, hav⟩ := ihlo hc.2.1 t0 ht0
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_cons, DT.depth]; omega
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hvmem => ?_, hnd⟩
          rcases List.mem_map.mp hvmem with ⟨p, hp, hpeq⟩
          exact hav p hp (hpeq ▸ Finset.mem_insert_self v seen)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hc.1
          · exact fun h => hav p hp' (Finset.mem_insert_of_mem h)
      · obtain ⟨hlen, hnd, hav⟩ := ihhi hc.2.2 t0 ht0
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_cons, DT.depth]; omega
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hvmem => ?_, hnd⟩
          rcases List.mem_map.mp hvmem with ⟨p, hp, hpeq⟩
          exact hav p hp (hpeq ▸ Finset.mem_insert_self v seen)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hc.1
          · exact fun h => hav p hp' (Finset.mem_insert_of_mem h)

/-- Every clean decision tree `t` of depth `≤ w` yields a valid `w`-DNF `t.toDNF`. -/
theorem DT.toDNF_valid {n : Nat} {w : Nat} {t : DT n} (hc : t.Clean) (hd : t.depth ≤ w) :
    DNFValid w t.toDNF := by
  intro term ht
  obtain ⟨hlen, hnd, _⟩ := DT.toDNF_valid_avoid hc term ht
  exact ⟨hlen.trans hd, hnd⟩

/-! ## Section 4: Iterated Håstad Switching, Block Survival, and the AAR98 Gap Principle -/

/-- Translates a `Hastad14CommonDecisionTreeCore.DT` into an equivalent `DT`. -/
def hdtToDT {n : Nat} : PNP.Hastad14CommonDecisionTreeCore.DT n Bool → DT n
  | .leaf b => .leaf b
  | .branch v lo hi => .branch v (hdtToDT lo) (hdtToDT hi)

/-- `hdtToDT` preserves evaluation identically. -/
theorem hdtToDT_eval {n : Nat} (T : PNP.Hastad14CommonDecisionTreeCore.DT n Bool)
    (x : Fin n → Bool) : (hdtToDT T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      simp only [hdtToDT, DT.eval, PNP.Hastad14CommonDecisionTreeCore.DT.eval]
      cases x v <;> simp [ihlo, ihhi]

/-- `hdtToDT` preserves depth identically. -/
@[simp] theorem hdtToDT_depth {n : Nat} (T : PNP.Hastad14CommonDecisionTreeCore.DT n Bool) :
    (hdtToDT T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ lo hi ihlo ihhi =>
      simp [hdtToDT, DT.depth, PNP.Hastad14CommonDecisionTreeCore.DT.depth, ihlo, ihhi]

/-- Restricts a `Hastad14CommonDecisionTreeCore.DT` by `ρ₂`, preserving `depth ≤` and composing
with `applyRestr`. -/
def hdtRestrict {n : Nat} (ρ₂ : Restr n) :
    PNP.Hastad14CommonDecisionTreeCore.DT n Bool → PNP.Hastad14CommonDecisionTreeCore.DT n Bool
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match ρ₂ v with
      | some true => hdtRestrict ρ₂ hi
      | some false => hdtRestrict ρ₂ lo
      | none => .branch v (hdtRestrict ρ₂ lo) (hdtRestrict ρ₂ hi)

/-- `hdtRestrict` commutes with `applyRestr`. -/
theorem hdtRestrict_eval {n : Nat} (ρ₂ : Restr n)
    (T : PNP.Hastad14CommonDecisionTreeCore.DT n Bool) (x : Fin n → Bool) :
    (hdtRestrict ρ₂ T).eval x = T.eval (PNP.Hastad14CommonDecisionTreeCore.applyRestr ρ₂ x) := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      cases h : ρ₂ v with
      | none =>
          simp only [hdtRestrict, h, PNP.Hastad14CommonDecisionTreeCore.DT.eval,
            PNP.Hastad14CommonDecisionTreeCore.applyRestr]
          cases x v <;> simp [ihlo, ihhi]
      | some b =>
          cases b <;>
          simp [hdtRestrict, h, PNP.Hastad14CommonDecisionTreeCore.DT.eval,
            PNP.Hastad14CommonDecisionTreeCore.applyRestr, ihlo, ihhi]

/-- `hdtRestrict` never increases depth. -/
theorem hdtRestrict_depth_le {n : Nat} (ρ₂ : Restr n)
    (T : PNP.Hastad14CommonDecisionTreeCore.DT n Bool) :
    (hdtRestrict ρ₂ T).depth ≤ T.depth := by
  induction T with
  | leaf _ => simp [hdtRestrict, PNP.Hastad14CommonDecisionTreeCore.DT.depth]
  | branch v lo hi ihlo ihhi =>
      cases h : ρ₂ v with
      | none =>
          simp only [hdtRestrict, h, PNP.Hastad14CommonDecisionTreeCore.DT.depth]
          omega
      | some b =>
          cases b <;> simp only [hdtRestrict, h, PNP.Hastad14CommonDecisionTreeCore.DT.depth] <;> omega

/-- `HasDTDepth` is preserved under further restriction `compRestr ρ₁ ρ₂`. -/
theorem hasDTDepth_compRestr {n t : Nat} {f : (Fin n → Bool) → Bool} {ρ₁ : Restr n}
    (h : PNP.Hastad14CircuitCollapseCore.HasDTDepth f ρ₁ t) (ρ₂ : Restr n) :
    PNP.Hastad14CircuitCollapseCore.HasDTDepth f
      (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t := by
  rcases h with ⟨T, hdep, hev⟩
  refine ⟨hdtRestrict ρ₂ T, (hdtRestrict_depth_le ρ₂ T).trans hdep, fun x => ?_⟩
  rw [hdtRestrict_eval, hev, PNP.Hastad14CommonDecisionTreeCore.applyRestr_compRestr]

/-- Every depth-`0` `AC0Formula` satisfies `HasDTDepth` of depth `≤ t` for any `t ≥ 1` and any `ρ`. -/
theorem hasDTDepth_of_depth_zero {n t : Nat} (ht : 1 ≤ t) (f : AC0Formula n) (hf : f.depth = 0)
    (ρ : Restr n) : PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t := by
  cases f with
  | const b =>
      exact ⟨.leaf b, Nat.zero_le t, fun _ => by simp [PNP.Hastad14CommonDecisionTreeCore.DT.eval]⟩
  | lit i neg =>
      cases hρ : ρ i with
      | some b =>
          refine ⟨.leaf (xor b neg), Nat.zero_le t, fun x => ?_⟩
          simp [PNP.Hastad14CommonDecisionTreeCore.DT.eval,
            PNP.Hastad14CommonDecisionTreeCore.applyRestr, hρ]
      | none =>
          refine ⟨.branch i (.leaf (xor false neg)) (.leaf (xor true neg)),
            by simpa [PNP.Hastad14CommonDecisionTreeCore.DT.depth] using ht, fun x => ?_⟩
          simp only [PNP.Hastad14CommonDecisionTreeCore.DT.eval, AC0Formula.eval_lit,
            PNP.Hastad14CommonDecisionTreeCore.applyRestr, hρ]
          cases x i <;> rfl
  | andGate cs =>
      rw [AC0Formula.depth_andGate] at hf; omega
  | orGate cs =>
      rw [AC0Formula.depth_orGate] at hf; omega

/-- **Single-Formula One-Round Switching (`ac0_single_formula_one_round_switch`):**
If every direct child of `f : AC0Formula n` already collapses under `ρ₁` to a decision tree of
depth `≤ t` (`1 ≤ t`), then under an independent random restriction `ρ₂ ~ R_p` with
`0 ≤ p ≤ 1 / (96 * t)`, `f` fails to collapse to a depth-`≤ t` decision tree under `compRestr ρ₁ ρ₂`
with probability at most `2 * (24 * p * t / (1 - p)) ^ t`. -/
theorem ac0_single_formula_one_round_switch {n t : Nat} (ht : 1 ≤ t)
    {p : ℚ} (hp0 : 0 ≤ p) (hp_le : p ≤ 1 / (96 * (t : ℚ)))
    (ρ₁ : Restr n) (f : AC0Formula n)
    (hchildren : ∀ cs, (f = .andGate cs ∨ f = .orGate cs) →
      ∀ c ∈ cs, PNP.Hastad14CircuitCollapseCore.HasDTDepth c.eval ρ₁ t) :
    @PNP.Hastad14CommonDecisionTreeCore.restrProb n p
      (fun ρ₂ => ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval
        (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t)
      (fun _ => Classical.propDecidable _) ≤
      2 * (24 * p * (t : ℚ) / (1 - p)) ^ t := by
  classical
  have ht_pos : (0 : ℚ) < t := Nat.cast_pos.mpr (by omega)
  have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hp1 : p ≤ 1 / 2 :=
    hp_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hp_le1 : p ≤ 1 := by linarith
  have h1p : (0 : ℚ) < 1 - p := by linarith
  have hrhs_nonneg : 0 ≤ 2 * (24 * p * (t : ℚ) / (1 - p)) ^ t := by positivity
  rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _
    (fun _ => Classical.propDecidable _) _]
  cases f with
  | const b =>
      have hz : PNP.Hastad14CommonDecisionTreeCore.restrProb p
          (fun ρ₂ => ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth (AC0Formula.const b).eval
            (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t) = 0 := by
        unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
        apply Finset.sum_eq_zero; intro ρ₂ _
        have hok := hasDTDepth_of_depth_zero ht (AC0Formula.const b) (by simp)
          (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)
        simp [hok]
      rw [hz]; exact hrhs_nonneg
  | lit i neg =>
      have hz : PNP.Hastad14CommonDecisionTreeCore.restrProb p
          (fun ρ₂ => ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth (AC0Formula.lit i neg).eval
            (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t) = 0 := by
        unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
        apply Finset.sum_eq_zero; intro ρ₂ _
        have hok := hasDTDepth_of_depth_zero ht (AC0Formula.lit i neg) (by simp)
          (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)
        simp [hok]
      rw [hz]; exact hrhs_nonneg
  | orGate cs =>
      have hch := hchildren cs (Or.inr rfl)
      choose T hTdep hTev using fun c : { c // c ∈ cs } => hch c.1 c.2
      let rawDNF : PNP.Hastad14CommonDecisionTreeCore.DNF n :=
        cs.attach.flatMap fun c => PNP.Hastad14CommonDecisionTreeCore.dtToDNF (T c)
      let F : PNP.Hastad14CommonDecisionTreeCore.DNF n := rawDNF.normalize
      have hraw_w : ∀ term ∈ rawDNF, term.length ≤ t := by
        intro term hterm
        rcases List.mem_flatMap.mp hterm with ⟨c, _, hc⟩
        exact (PNP.Hastad14CommonDecisionTreeCore.dtToDNF_width (T c) term hc).trans (hTdep c)
      have hFk : F.IsKDNF t :=
        PNP.Hastad14CommonDecisionTreeCore.DNF.isKDNF_normalize hraw_w
      have hFeval : ∀ x : Fin n → Bool,
          F.eval x = (AC0Formula.orGate cs).eval
            (PNP.Hastad14CommonDecisionTreeCore.applyRestr ρ₁ x) := by
        intro x
        rw [PNP.Hastad14CommonDecisionTreeCore.DNF.eval_normalize]
        unfold PNP.Hastad14CommonDecisionTreeCore.DNF.eval
        rw [AC0Formula.eval_orGate]
        apply Bool.eq_iff_iff.mpr
        simp only [rawDNF, List.any_eq_true, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨term, ⟨c, hc, htm⟩, hev⟩
          refine ⟨c, hc, ?_⟩
          have h1 : (PNP.Hastad14CommonDecisionTreeCore.dtToDNF (T ⟨c, hc⟩)).eval x = true :=
            List.any_eq_true.mpr ⟨term, htm, hev⟩
          rw [PNP.Hastad14CommonDecisionTreeCore.dtToDNF_eval, hTev ⟨c, hc⟩] at h1
          exact h1
        · rintro ⟨c, hc, hce⟩
          have h1 : (PNP.Hastad14CommonDecisionTreeCore.dtToDNF (T ⟨c, hc⟩)).eval x = true := by
            rw [PNP.Hastad14CommonDecisionTreeCore.dtToDNF_eval, hTev ⟨c, hc⟩]
            exact hce
          rcases List.any_eq_true.mp h1 with ⟨term, htm, hev⟩
          exact ⟨term, ⟨c, hc, htm⟩, hev⟩
      have himp : ∀ ρ₂ : Restr n,
          ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth (AC0Formula.orGate cs).eval
            (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t →
          t ≤ (PNP.Hastad14CommonDecisionTreeCore.canonDT F ρ₂).depth := by
        intro ρ₂ hnot
        by_contra hlt
        apply hnot
        refine ⟨PNP.Hastad14CommonDecisionTreeCore.canonDT F ρ₂, by omega, fun x => ?_⟩
        rw [PNP.Hastad14CommonDecisionTreeCore.canonDT_eval, hFeval,
          PNP.Hastad14CommonDecisionTreeCore.applyRestr_compRestr]
      exact (PNP.Hastad14CommonDecisionTreeCore.restrProb_mono hp0 hp_le1 himp).trans
        (PNP.Hastad14CommonDecisionTreeCore.hastad14_single_switching_lemma ht hFk ht hp0 hp_le)
  | andGate cs =>
      have hch := hchildren cs (Or.inl rfl)
      choose T hTdep hTev using fun c : { c // c ∈ cs } => hch c.1 c.2
      let rawDNF : PNP.Hastad14CommonDecisionTreeCore.DNF n :=
        cs.attach.flatMap fun c => PNP.Hastad14CommonDecisionTreeCore.dtToDNF ((T c).map (!·))
      let F : PNP.Hastad14CommonDecisionTreeCore.DNF n := rawDNF.normalize
      have hraw_w : ∀ term ∈ rawDNF, term.length ≤ t := by
        intro term hterm
        rcases List.mem_flatMap.mp hterm with ⟨c, _, hc⟩
        have h1 := PNP.Hastad14CommonDecisionTreeCore.dtToDNF_width ((T c).map (!·)) term hc
        rw [PNP.Hastad14CommonDecisionTreeCore.DT.depth_map] at h1
        exact h1.trans (hTdep c)
      have hFk : F.IsKDNF t :=
        PNP.Hastad14CommonDecisionTreeCore.DNF.isKDNF_normalize hraw_w
      have hFeval : ∀ x : Fin n → Bool,
          F.eval x = !((AC0Formula.andGate cs).eval
            (PNP.Hastad14CommonDecisionTreeCore.applyRestr ρ₁ x)) := by
        intro x
        rw [PNP.Hastad14CommonDecisionTreeCore.DNF.eval_normalize]
        unfold PNP.Hastad14CommonDecisionTreeCore.DNF.eval
        rw [AC0Formula.eval_andGate]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, List.all_eq_true]
        push Not
        simp only [rawDNF, List.any_eq_true, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists, Bool.not_eq_true]
        constructor
        · rintro ⟨term, ⟨c, hc, htm⟩, hev⟩
          refine ⟨c, hc, ?_⟩
          have h1 : (PNP.Hastad14CommonDecisionTreeCore.dtToDNF ((T ⟨c, hc⟩).map (!·))).eval x =
              true := List.any_eq_true.mpr ⟨term, htm, hev⟩
          rw [PNP.Hastad14CommonDecisionTreeCore.dtToDNF_eval,
            PNP.Hastad14CommonDecisionTreeCore.DT.eval_map, hTev ⟨c, hc⟩] at h1
          cases hcval : c.eval (PNP.Hastad14CommonDecisionTreeCore.applyRestr ρ₁ x)
          · rfl
          · rw [hcval] at h1; simp at h1
        · rintro ⟨c, hc, hcf⟩
          have h1 : (PNP.Hastad14CommonDecisionTreeCore.dtToDNF ((T ⟨c, hc⟩).map (!·))).eval x =
              true := by
            rw [PNP.Hastad14CommonDecisionTreeCore.dtToDNF_eval,
              PNP.Hastad14CommonDecisionTreeCore.DT.eval_map, hTev ⟨c, hc⟩, hcf]
            rfl
          rcases List.any_eq_true.mp h1 with ⟨term, htm, hev⟩
          exact ⟨term, ⟨c, hc, htm⟩, hev⟩
      have himp : ∀ ρ₂ : Restr n,
          ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth (AC0Formula.andGate cs).eval
            (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t →
          t ≤ (PNP.Hastad14CommonDecisionTreeCore.canonDT F ρ₂).depth := by
        intro ρ₂ hnot
        by_contra hlt
        apply hnot
        refine ⟨(PNP.Hastad14CommonDecisionTreeCore.canonDT F ρ₂).map (!·), by
          rw [PNP.Hastad14CommonDecisionTreeCore.DT.depth_map]; omega, fun x => ?_⟩
        rw [PNP.Hastad14CommonDecisionTreeCore.DT.eval_map,
          PNP.Hastad14CommonDecisionTreeCore.canonDT_eval, hFeval, Bool.not_not,
          PNP.Hastad14CommonDecisionTreeCore.applyRestr_compRestr]
      exact (PNP.Hastad14CommonDecisionTreeCore.restrProb_mono hp0 hp_le1 himp).trans
        (PNP.Hastad14CommonDecisionTreeCore.hastad14_single_switching_lemma ht hFk ht hp0 hp_le)

private theorem filter_depth_add_layer {n : Nat} (xs : List (AC0Formula n)) (r : Nat) :
    (xs.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length +
      (xs.filter fun f => decide (f.depth = r + 1)).length =
    (xs.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r + 1)).length := by
  induction xs with
  | nil => rfl
  | cons a rest ihc =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      by_cases h1 : 1 ≤ a.depth ∧ a.depth ≤ r
      · have h2 : ¬ (a.depth = r + 1) := by omega
        have h3 : 1 ≤ a.depth ∧ a.depth ≤ r + 1 := by omega
        rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · by_cases h2 : a.depth = r + 1
        · have h3 : 1 ≤ a.depth ∧ a.depth ≤ r + 1 := by omega
          rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have h3 : ¬ (1 ≤ a.depth ∧ a.depth ≤ r + 1) := by omega
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihc

/-- **Iterated `r`-Round Subformula Collapse (`ac0_depth_r_subformulas_collapse`):**
For any child-closed list `allSub : List (AC0Formula n)` and any `r : Nat`, under a composed random
restriction `ρ ~ R_{p ^ r}` with `0 ≤ p ≤ 1 / (96 * t)` (`1 ≤ t`), the probability that some
subformula `f ∈ allSub` of depth `≤ r` fails to collapse to a depth-`≤ t` decision tree is at most
`(count of f ∈ allSub with 1 ≤ f.depth ≤ r) * (2 * (24 * p * t / (1 - p)) ^ t) ≤
allSub.length * (2 * (24 * p * t / (1 - p)) ^ t)`. -/
theorem ac0_depth_r_subformulas_collapse {n t : Nat} (ht : 1 ≤ t)
    {p : ℚ} (hp0 : 0 ≤ p) (hp_le : p ≤ 1 / (96 * (t : ℚ)))
    (allSub : List (AC0Formula n))
    (hclosed : ∀ f ∈ allSub, ∀ cs, (f = .andGate cs ∨ f = .orGate cs) → ∀ c ∈ cs, c ∈ allSub) :
    ∀ r : Nat,
      @PNP.Hastad14CommonDecisionTreeCore.restrProb n (p ^ r)
        (fun ρ => ∃ f ∈ allSub, f.depth ≤ r ∧
          ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t)
        (fun _ => Classical.propDecidable _) ≤
        ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length : ℚ) *
          (2 * (24 * p * (t : ℚ) / (1 - p)) ^ t) := by
  classical
  have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hp_half : p ≤ 1 / 2 :=
    hp_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hp_le1 : p ≤ 1 := by linarith
  have h1p : (0 : ℚ) < 1 - p := by linarith
  set ε : ℚ := 2 * (24 * p * (t : ℚ) / (1 - p)) ^ t
  have hε0 : 0 ≤ ε := by dsimp only [ε]; positivity
  intro r
  induction r with
  | zero =>
      rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _
        (fun _ => Classical.propDecidable _) _]
      have hz : PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ 0)
          (fun ρ => ∃ f ∈ allSub, f.depth ≤ 0 ∧
            ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t) = 0 := by
        unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
        apply Finset.sum_eq_zero; intro ρ _
        have hno : ¬ ∃ f ∈ allSub, f.depth ≤ 0 ∧
            ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t := by
          rintro ⟨f, _, hf0, hnot⟩
          exact hnot (hasDTDepth_of_depth_zero ht f (Nat.eq_zero_of_le_zero hf0) ρ)
        simp only [hno, ↓reduceIte]
      rw [hz]
      positivity
  | succ r ih =>
      have hpr0 : 0 ≤ p ^ r := pow_nonneg hp0 r
      have hpr1 : p ^ r ≤ 1 := pow_le_one₀ hp0 hp_le1
      let P_r : Restr n → Prop := fun ρ =>
        ∃ f ∈ allSub, f.depth ≤ r ∧ ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t
      let P_succ : Restr n → Prop := fun ρ =>
        ∃ f ∈ allSub, f.depth ≤ r + 1 ∧ ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t
      let layer : List (AC0Formula n) :=
        allSub.filter fun f => decide (f.depth = r + 1)
      have hrew : PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ (r + 1)) P_succ =
          ∑ ρ₁ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
            PNP.Hastad14CommonDecisionTreeCore.restrProb p
              (fun ρ₂ => P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)) := by
        have hpow : p ^ (r + 1) = p ^ r * p := pow_succ p r
        rw [hpow]
        have hcomp := PNP.Hastad14CircuitCollapseCore.compRestr_weight_eq (p ^ r) p
          (fun ρ => if P_succ ρ then (1 : ℚ) else 0)
        calc
          PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r * p) P_succ
              = ∑ ρ : Restr n,
                  PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r * p) ρ *
                    (if P_succ ρ then (1 : ℚ) else 0) := by
                unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
                apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> ring
          _ = ∑ ρ₁ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
                (∑ ρ₂ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight p ρ₂ *
                  (if P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)
                    then (1 : ℚ) else 0)) := hcomp.symm
          _ = _ := by
                apply Finset.sum_congr rfl; intro ρ₁ _
                congr 1
                unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
                apply Finset.sum_congr rfl; intro ρ₂ _; split_ifs <;> ring
      have hterm : ∀ ρ₁ : Restr n,
          PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
            PNP.Hastad14CommonDecisionTreeCore.restrProb p
              (fun ρ₂ => P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)) ≤
            (if P_r ρ₁ then PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ else 0) +
              PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
                ((layer.length : ℚ) * ε) := by
        intro ρ₁
        have hw0 : 0 ≤ PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ :=
          PNP.Hastad14CommonDecisionTreeCore.restrWeight_nonneg hpr0 hpr1 ρ₁
        by_cases hPr : P_r ρ₁
        · simp only [hPr, ↓reduceIte]
          have hle1 : PNP.Hastad14CommonDecisionTreeCore.restrProb p
              (fun ρ₂ => P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)) ≤ 1 := by
            calc
              PNP.Hastad14CommonDecisionTreeCore.restrProb p _
                  ≤ ∑ ρ₂ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight p ρ₂ := by
                    unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
                    apply Finset.sum_le_sum; intro ρ₂ _
                    split_ifs
                    · exact le_refl _
                    · exact PNP.Hastad14CommonDecisionTreeCore.restrWeight_nonneg hp0 hp_le1 ρ₂
              _ = 1 := PNP.Hastad14CommonDecisionTreeCore.sum_restrWeight p
          have h1 : PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
              PNP.Hastad14CommonDecisionTreeCore.restrProb p _ ≤
              PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ * 1 :=
            mul_le_mul_of_nonneg_left hle1 hw0
          have h2 : 0 ≤ PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
              ((layer.length : ℚ) * ε) := by positivity
          linarith
        · simp only [hPr, ↓reduceIte, zero_add]
          have hgood_r : ∀ g ∈ allSub, g.depth ≤ r →
              PNP.Hastad14CircuitCollapseCore.HasDTDepth g.eval ρ₁ t := by
            intro g hg hgd
            by_contra hnot
            exact hPr ⟨g, hg, hgd, hnot⟩
          have himp : ∀ ρ₂ : Restr n,
              P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) →
              ∃ f ∈ layer, ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval
                (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t := by
            intro ρ₂ ⟨f, hf, hfd, hnot⟩
            by_cases hle : f.depth ≤ r
            · exact absurd (hasDTDepth_compRestr (hgood_r f hf hle) ρ₂) hnot
            · refine ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (by omega)⟩, hnot⟩
          have hprob_le : PNP.Hastad14CommonDecisionTreeCore.restrProb p
              (fun ρ₂ => P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)) ≤
              (layer.length : ℚ) * ε := by
            calc
              PNP.Hastad14CommonDecisionTreeCore.restrProb p _
                  ≤ PNP.Hastad14CommonDecisionTreeCore.restrProb p
                      (fun ρ₂ => ∃ f ∈ layer, ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval
                        (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂) t) :=
                    PNP.Hastad14CommonDecisionTreeCore.restrProb_mono hp0 hp_le1 himp
              _ ≤ (layer.length : ℚ) * ε := by
                    apply PNP.Hastad14CircuitCollapseCore.restrProb_exists_mem_le hp0 hp_le1
                    intro f hf
                    have hf' := List.mem_filter.mp hf
                    have hf_mem : f ∈ allSub := hf'.1
                    have hf_dep : f.depth = r + 1 := of_decide_eq_true hf'.2
                    have hsw := ac0_single_formula_one_round_switch ht hp0 hp_le ρ₁ f (by
                      intro cs hcs c hc
                      have hc_mem : c ∈ allSub := hclosed f hf_mem cs hcs c hc
                      have hc_lt : c.depth < f.depth := by
                        rcases hcs with rfl | rfl
                        · exact AC0Formula.depth_lt_of_mem_andGate hc
                        · exact AC0Formula.depth_lt_of_mem_orGate hc
                      exact hgood_r c hc_mem (by omega))
                    rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _ _
                      (fun _ => Classical.propDecidable _)]
                    exact hsw
          exact mul_le_mul_of_nonneg_left hprob_le hw0
      have hcount :
          (allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length + layer.length =
            (allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r + 1)).length :=
        filter_depth_add_layer allSub r
      rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _
        (fun _ => Classical.propDecidable _) _]
      rw [hrew]
      have hsum_le :
          ∑ ρ₁ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
            PNP.Hastad14CommonDecisionTreeCore.restrProb p
              (fun ρ₂ => P_succ (PNP.Hastad14CommonDecisionTreeCore.compRestr ρ₁ ρ₂)) ≤
            PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r) P_r +
              (layer.length : ℚ) * ε := by
        calc
          _ ≤ ∑ ρ₁ : Restr n,
                ((if P_r ρ₁ then PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ else 0) +
                  PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁ *
                    ((layer.length : ℚ) * ε)) := Finset.sum_le_sum (fun ρ₁ _ => hterm ρ₁)
          _ = PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r) P_r +
                (∑ ρ₁ : Restr n, PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ r) ρ₁) *
                  ((layer.length : ℚ) * ε) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          _ = PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r) P_r +
                (layer.length : ℚ) * ε := by
                rw [PNP.Hastad14CommonDecisionTreeCore.sum_restrWeight, one_mul]
      have hih : PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r) P_r ≤
          ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length : ℚ) * ε := by
        rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _ _
          (fun _ => Classical.propDecidable _)]
        exact ih
      have hcountQ :
          ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length : ℚ) +
            (layer.length : ℚ) =
          ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r + 1)).length : ℚ) := by
        exact_mod_cast hcount
      calc
        _ ≤ PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ r) P_r + (layer.length : ℚ) * ε :=
              hsum_le
        _ ≤ ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length : ℚ) * ε +
              (layer.length : ℚ) * ε := by linarith
        _ = (((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ r)).length : ℚ) +
              (layer.length : ℚ)) * ε := by ring
        _ = _ := by rw [hcountQ]

/-- Block `i` of size `B` inside `Fin (n * B)`: coordinates `[i * B, (i + 1) * B)`. -/
def blockFinset (n B : Nat) (i : Fin n) : Finset (Fin (n * B)) :=
  (Finset.univ : Finset (Fin B)).image fun j =>
    ⟨i.1 * B + j.1, by
      have h1 : (i.1 + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩

/-- Each block `blockFinset n B i` has exact cardinality `B`. -/
theorem card_blockFinset (n B : Nat) (i : Fin n) : (blockFinset n B i).card = B := by
  unfold blockFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hval := congrArg Fin.val h
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Distinct blocks `blockFinset n B i₁` and `blockFinset n B i₂` (`i₁ ≠ i₂`) are disjoint. -/
theorem blockFinset_disjoint {n B : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    Disjoint (blockFinset n B i₁) (blockFinset n B i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, h2⟩
  have hval := congrArg Fin.val h2
  dsimp only at hval
  have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have h1 : (i₁.1 + 1) * B ≤ i₂.1 * B := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · have h1 : (i₂.1 + 1) * B ≤ i₁.1 * B := Nat.mul_le_mul_right B hgt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

/-- Projection embedding induced by a restriction `ρ : Restr N` and `n` distinct live coordinates
`v : Fin n → Fin N` (`ρ (v i) = none`): places `x i` at `v i` and fixes all other coordinates to
`(ρ j).getD false`. -/
def blockEmbed {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N)
    (x : Fin n → Bool) (j : Fin N) : Bool :=
  match (List.finRange n).find? (fun i => decide (v i = j)) with
  | some i => x i
  | none => (ρ j).getD false

private theorem list_find_decide_eq {α β : Type*} [DecidableEq β] (f : α → β) (b : β) :
    ∀ (l : List α) {a : α}, l.find? (fun x => decide (f x = b)) = some a → f a = b
  | [], _, h => by simp [List.find?] at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hdec : decide (f x = b)
      · rw [hdec] at h; exact list_find_decide_eq f b xs h
      · rw [hdec] at h; simp only [Option.some.injEq] at h; subst h; exact of_decide_eq_true hdec

/-- `blockEmbed ρ v x` agrees with `ρ` on every coordinate fixed by `ρ` (so it is an extension
`applyRestr ρ z` of `ρ`). -/
theorem blockEmbed_eq_applyRestr {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N)
    (hv_live : ∀ i, ρ (v i) = none) (x : Fin n → Bool) :
    blockEmbed ρ v x =
      PNP.Hastad14CommonDecisionTreeCore.applyRestr ρ (blockEmbed ρ v x) := by
  funext j
  unfold PNP.Hastad14CommonDecisionTreeCore.applyRestr
  cases hρ : ρ j with
  | none => rfl
  | some b =>
      unfold blockEmbed
      cases hf : (List.finRange n).find? (fun i => decide (v i = j)) with
      | none => simp [hρ]
      | some i =>
          have hveq : v i = j := list_find_decide_eq v j (List.finRange n) hf
          rw [← hveq, hv_live i] at hρ
          cases hρ

/-- `blockEmbed ρ v x` places `x i` at coordinate `v i` whenever `v` is injective. -/
theorem blockEmbed_at_live {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N)
    (hv_inj : Function.Injective v) (x : Fin n → Bool) (i : Fin n) :
    blockEmbed ρ v x (v i) = x i := by
  unfold blockEmbed
  cases hf : (List.finRange n).find? (fun k => decide (v k = v i)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp at hfalse
  | some k =>
      have hveq : v k = v i := list_find_decide_eq v (v i) (List.finRange n) hf
      rw [hv_inj hveq]

/-- Compiles a `DT N` evaluated on `blockEmbed ρ v x` into an `NC0Tree n` of depth at most
`2 * T.depth` and AST size at most `7 * 2 ^ T.depth`. -/
def dtThroughBlockEmbed {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N) :
    DT N → NC0Tree n
  | .leaf b => .const b
  | .branch j lo hi =>
      match (List.finRange n).find? (fun i => decide (v i = j)) with
      | some i =>
          .or (.and (.var i) (dtThroughBlockEmbed ρ v hi))
              (.and (.not (.var i)) (dtThroughBlockEmbed ρ v lo))
      | none =>
          if (ρ j).getD false then dtThroughBlockEmbed ρ v hi
          else dtThroughBlockEmbed ρ v lo

/-- Exact soundness of `dtThroughBlockEmbed`. -/
theorem eval_dtThroughBlockEmbed {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N)
    (T : DT N) (x : Fin n → Bool) :
    (dtThroughBlockEmbed ρ v T).eval x = T.eval (blockEmbed ρ v x) := by
  induction T with
  | leaf _ => rfl
  | branch j lo hi ihlo ihhi =>
      simp only [dtThroughBlockEmbed, DT.eval]
      cases hf : (List.finRange n).find? (fun i => decide (v i = j)) with
      | some i =>
          have hbe : blockEmbed ρ v x j = x i := by simp [blockEmbed, hf]
          simp only [NC0Tree.eval, ihlo, ihhi, hbe]
          cases x i <;> simp
      | none =>
          have hbe : blockEmbed ρ v x j = (ρ j).getD false := by simp [blockEmbed, hf]
          simp only [hbe]
          cases (ρ j).getD false <;> simp [ihlo, ihhi]

/-- Depth bound `≤ 2 * T.depth` for `dtThroughBlockEmbed`. -/
theorem depth_dtThroughBlockEmbed_le {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N) (T : DT N) :
    (dtThroughBlockEmbed ρ v T).depth ≤ 2 * T.depth := by
  induction T with
  | leaf _ => simp [dtThroughBlockEmbed, NC0Tree.depth, DT.depth]
  | branch j lo hi ihlo ihhi =>
      simp only [dtThroughBlockEmbed, DT.depth]
      cases (List.finRange n).find? (fun i => decide (v i = j)) with
      | some _ =>
          simp only [NC0Tree.depth, Nat.zero_max]
          omega
      | none =>
          dsimp only
          split_ifs <;> omega

private theorem size_dtThroughBlockEmbed_add6 {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N)
    (T : DT N) : (dtThroughBlockEmbed ρ v T).size + 6 ≤ 7 * 2 ^ T.depth := by
  induction T with
  | leaf _ => simp [dtThroughBlockEmbed, NC0Tree.size, DT.depth]
  | branch j lo hi ihlo ihhi =>
      simp only [dtThroughBlockEmbed, DT.depth]
      have h1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have h3 : 2 ^ (1 + max lo.depth hi.depth) = 2 * 2 ^ max lo.depth hi.depth := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      cases (List.finRange n).find? (fun i => decide (v i = j)) with
      | some _ =>
          simp only [NC0Tree.size]
          omega
      | none =>
          dsimp only
          split_ifs <;> omega

/-- Size bound `≤ 7 * 2 ^ T.depth` for `dtThroughBlockEmbed`. -/
theorem size_dtThroughBlockEmbed_le {n N : Nat} (ρ : Restr N) (v : Fin n → Fin N) (T : DT N) :
    (dtThroughBlockEmbed ρ v T).size ≤ 7 * 2 ^ T.depth := by
  have h := size_dtThroughBlockEmbed_add6 ρ v T
  omega

/-- Parameter bundle for the AAR98 multi-output `AC⁰ → NC⁰` switching theorem: given depth `d` and
polynomial total-size parameters `(C_S, K_S)`, produces a **constant** decision-tree depth `t` and
polynomial block-expanded input length `N(n) = n * B(n)` independent of the specific circuit. -/
def aar98DTDepth (d K_S : Nat) : Nat := (d + 2) * K_S + 1

/-- Constant base multiplier `M₀` for AAR98 switching (independent of `n`). -/
def aar98BaseMul (d C_S K_S : Nat) : Nat :=
  let t := aar98DTDepth d K_S
  4 * (C_S + 1) * (9 * (96 * t) ^ d) ^ K_S + 1

/-- Per-round inverse survival probability `q₁(n) = 96 * t * M₀ * (n + 2)`. -/
def aar98StepQ (d C_S K_S n : Nat) : Nat :=
  96 * aar98DTDepth d K_S * aar98BaseMul d C_S K_S * (n + 2)

/-- Per-block Chernoff survival threshold `k_blk(n) = Nat.log 2 (n + 1) + 4`. -/
def aar98BlockK (n : Nat) : Nat := Nat.log 2 (n + 1) + 4

/-- Block size `B(n) = 4 * k_blk(n) * q₁(n) ^ d`. -/
def aar98BlockSize (d C_S K_S n : Nat) : Nat :=
  4 * aar98BlockK n * (aar98StepQ d C_S K_S n) ^ d

/-- Total expanded input length `N(n) = n * B(n)` for `n` disjoint blocks. -/
abbrev aar98ExpandedLen (d C_S K_S n : Nat) : Nat :=
  n * aar98BlockSize d C_S K_S n

/-- Polynomial upper bound on `aar98ExpandedLen d C_S K_S n`. -/
theorem aar98ExpandedLen_le_poly (d C_S K_S n : Nat) :
    aar98ExpandedLen d C_S K_S n + 1 ≤
      9 * (96 * aar98DTDepth d K_S * aar98BaseMul d C_S K_S) ^ d * (n + 2) ^ (d + 2) := by
  unfold aar98ExpandedLen aar98BlockSize aar98BlockK aar98StepQ
  set t := aar98DTDepth d K_S
  set M0 := aar98BaseMul d C_S K_S
  have hlog : Nat.log 2 (n + 1) ≤ n := by
    have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
    omega
  have hk_le : Nat.log 2 (n + 1) + 4 ≤ 2 * (n + 2) := by omega
  have h4nk : n * (4 * (Nat.log 2 (n + 1) + 4)) ≤ 8 * (n + 2) ^ 2 := by
    have h1 : 4 * (Nat.log 2 (n + 1) + 4) ≤ 8 * (n + 2) := by omega
    have h2 : n ≤ n + 2 := by omega
    calc
      n * (4 * (Nat.log 2 (n + 1) + 4))
          ≤ (n + 2) * (8 * (n + 2)) := Nat.mul_le_mul h2 h1
      _ = 8 * (n + 2) ^ 2 := by ring
  have hpow : (96 * t * M0 * (n + 2)) ^ d = (96 * t * M0) ^ d * (n + 2) ^ d :=
    Nat.mul_pow _ _ d
  have hmain : n * (4 * (Nat.log 2 (n + 1) + 4) * (96 * t * M0 * (n + 2)) ^ d) ≤
      8 * (96 * t * M0) ^ d * (n + 2) ^ (d + 2) := by
    rw [← Nat.mul_assoc, hpow]
    calc
      n * (4 * (Nat.log 2 (n + 1) + 4)) * ((96 * t * M0) ^ d * (n + 2) ^ d)
          ≤ (8 * (n + 2) ^ 2) * ((96 * t * M0) ^ d * (n + 2) ^ d) :=
            Nat.mul_le_mul_right _ h4nk
      _ = 8 * (96 * t * M0) ^ d * ((n + 2) ^ d * (n + 2) ^ 2) := by ring
      _ = 8 * (96 * t * M0) ^ d * (n + 2) ^ (d + 2) := by rw [← Nat.pow_add]
  have hpos : 1 ≤ (96 * t * M0) ^ d * (n + 2) ^ (d + 2) := by
    have htpos : 1 ≤ t := by dsimp only [t, aar98DTDepth]; omega
    have hMpos : 1 ≤ M0 := by dsimp only [M0, aar98BaseMul]; omega
    have h1 : 1 ≤ (96 * t * M0) ^ d := Nat.one_le_pow d _ (by nlinarith)
    have h2 : 1 ≤ (n + 2) ^ (d + 2) := Nat.one_le_pow (d + 2) _ (by omega)
    exact Nat.mul_pos h1 h2
  nlinarith

/-- **AAR98 Multi-Output `AC⁰ → NC⁰` Gap Principle (`ac0_simplifies_to_nc0_under_restriction`):**
Given any fixed-length `AC⁰` circuit `C : AC0Fn N m` on `N = aar98ExpandedLen d C_S K_S n` inputs
with depth `≤ d` and total size `C.size ≤ C_S * (N + 1) ^ K_S`, there exists a restriction
`ρ : Restr N` together with `n` live coordinates `v : Fin n → Fin N` (`v i ∈ blockFinset n B i`,
`ρ (v i) = none`, hence pairwise distinct) such that EVERY output bit `j : Fin m` of `C` composed
with `blockEmbed ρ v` is computed by an explicit **`NC0Tree n` of constant depth `≤ 2 * t` and
constant AST size `≤ 7 * 2 ^ t`**, where `t = aar98DTDepth d K_S` is independent of `n`! -/
theorem ac0_simplifies_to_nc0_under_restriction (d C_S K_S n m : Nat)
    (C : AC0Fn (aar98ExpandedLen d C_S K_S n) m)
    (hdep : C.depth ≤ d)
    (hsize : C.size ≤ C_S * (aar98ExpandedLen d C_S K_S n + 1) ^ K_S) :
    ∃ (ρ : Restr (aar98ExpandedLen d C_S K_S n))
      (v : Fin n → Fin (aar98ExpandedLen d C_S K_S n))
      (T : NC0Fn n m),
      (∀ i : Fin n, v i ∈ blockFinset n (aar98BlockSize d C_S K_S n) i) ∧
      (∀ i : Fin n, ρ (v i) = none) ∧
      Function.Injective v ∧
      T.depth ≤ 2 * aar98DTDepth d K_S ∧
      (∀ j : Fin m, (T.bits j).size ≤ 7 * 2 ^ aar98DTDepth d K_S) ∧
      (∀ (x : Fin n → Bool) (j : Fin m),
        (T.bits j).eval x = (C.bits j).eval (blockEmbed ρ v x)) := by
  classical
  let t := aar98DTDepth d K_S
  let M0 := aar98BaseMul d C_S K_S
  let q1 := aar98StepQ d C_S K_S n
  let kblk := aar98BlockK n
  let B := aar98BlockSize d C_S K_S n
  let N := n * B
  have ht : 1 ≤ t := by dsimp only [t, aar98DTDepth]; omega
  have hM0_pos : 1 ≤ M0 := by dsimp only [M0, aar98BaseMul]; omega
  have hq1_ge : 96 * t ≤ q1 := by
    dsimp only [q1, aar98StepQ]
    have h1 : 1 ≤ M0 * (n + 2) := Nat.mul_pos hM0_pos (by omega)
    nlinarith
  let p : ℚ := 1 / (q1 : ℚ)
  have hq1_pos : (0 : ℚ) < q1 := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp_le : p ≤ 1 / (96 * (t : ℚ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq1_ge)
  have ht1Q : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hp_half : p ≤ 1 / 2 :=
    hp_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hp_le1 : p ≤ 1 := by linarith
  have hpd0 : 0 ≤ p ^ d := pow_nonneg hp0 d
  have hpd1 : p ^ d ≤ 1 := pow_le_one₀ hp0 hp_le1
  -- Collect all subformulas of all output bits `C.bits j`.
  let allSub : List (AC0Formula N) :=
    (List.finRange m).flatMap fun j => (C.bits j).subformulas
  have hclosed : ∀ f ∈ allSub, ∀ cs, (f = .andGate cs ∨ f = .orGate cs) → ∀ c ∈ cs, c ∈ allSub := by
    intro f hf cs hcs c hc
    rcases List.mem_flatMap.mp hf with ⟨j, hj, hfj⟩
    refine List.mem_flatMap.mpr ⟨j, hj, AC0Formula.subformulas_trans hfj ?_⟩
    rcases hcs with rfl | rfl
    · rw [AC0Formula.subformulas_andGate]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, c.mem_subformulas_self⟩)
    · rw [AC0Formula.subformulas_orGate]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, c.mem_subformulas_self⟩)
  have hallSub_len : allSub.length ≤ C.size := by
    have h1 : allSub.length = listNatSum (List.ofFn fun j : Fin m => (C.bits j).size) := by
      dsimp only [allSub]
      rw [List.ofFn_eq_map]
      induction (List.finRange m) with
      | nil => rfl
      | cons j js ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, listNatSum,
            AC0Formula.subformulas_length, ih]
    unfold AC0Fn.size
    omega
  -- Bound circuit failure probability strictly below `1 / 4`.
  have hcirc_prob :
      PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ d)
        (fun ρ => ∃ f ∈ allSub, f.depth ≤ d ∧
          ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t) < 1 / 4 := by
    have hsw := ac0_depth_r_subformulas_collapse ht hp0 hp_le allSub hclosed d
    rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _ _
      (fun _ => Classical.propDecidable _)]
    have hfilt_le : (allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ d)).length ≤
        C_S * (N + 1) ^ K_S :=
      (List.length_filter_le _ _).trans (hallSub_len.trans hsize)
    have hα_le : 24 * p * (t : ℚ) / (1 - p) ≤ 1 / (2 * (M0 : ℚ) * ((n + 2 : Nat) : ℚ)) := by
      have h1p_ge : (1 / 2 : ℚ) ≤ 1 - p := by linarith
      have h1p_pos : (0 : ℚ) < 1 - p := by linarith
      have hden_pos : (0 : ℚ) < 2 * (M0 : ℚ) * ((n + 2 : Nat) : ℚ) := by positivity
      rw [div_le_div_iff₀ h1p_pos hden_pos]
      have hq1_eq : (q1 : ℚ) = 96 * (t : ℚ) * (M0 : ℚ) * ((n + 2 : Nat) : ℚ) := by
        dsimp only [q1, aar98StepQ]; push_cast; ring
      have h24 : 24 * p * (t : ℚ) * (2 * (M0 : ℚ) * ((n + 2 : Nat) : ℚ)) = 1 / 2 := by
        dsimp only [p]; rw [hq1_eq]; field_simp; ring
      linarith
    have hα0 : 0 ≤ 24 * p * (t : ℚ) / (1 - p) := by
      have h1p_pos : (0 : ℚ) < 1 - p := by linarith
      positivity
    have hpow_le : 2 * (24 * p * (t : ℚ) / (1 - p)) ^ t ≤
        1 / ((M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t) := by
      have h1 : (24 * p * (t : ℚ) / (1 - p)) ^ t ≤
          (1 / (2 * (M0 : ℚ) * ((n + 2 : Nat) : ℚ))) ^ t := pow_le_pow_left₀ hα0 hα_le t
      have h2 : 2 * (1 / (2 * (M0 : ℚ) * ((n + 2 : Nat) : ℚ))) ^ t ≤
          1 / ((M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t) := by
        have h2pow : (2 : ℚ) ≤ (2 : ℚ) ^ t := by
          have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
          exact_mod_cast this
        have hden_pos : (0 : ℚ) < (M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t := by positivity
        have h2pos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
        rw [one_div_pow, mul_pow, mul_pow]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      linarith
    have hNpow : (N + 1) ^ K_S ≤
        (9 * (96 * t) ^ d) ^ K_S * M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S) := by
      have h1 := Nat.pow_le_pow_left (aar98ExpandedLen_le_poly d C_S K_S n) K_S
      calc
        (N + 1) ^ K_S
            ≤ (9 * (96 * t * M0) ^ d * (n + 2) ^ (d + 2)) ^ K_S := h1
        _ = (9 * ((96 * t) ^ d * M0 ^ d)) ^ K_S * ((n + 2) ^ (d + 2)) ^ K_S := by
              rw [Nat.mul_pow, Nat.mul_pow (96 * t) M0 d]
        _ = ((9 * (96 * t) ^ d) * M0 ^ d) ^ K_S * (n + 2) ^ ((d + 2) * K_S) := by
              rw [Nat.mul_assoc 9, ← Nat.pow_mul]
        _ = (9 * (96 * t) ^ d) ^ K_S * M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S) := by
              rw [Nat.mul_pow, ← Nat.pow_mul]
    have hS_nat : C_S * (N + 1) ^ K_S ≤
        C_S * (9 * (96 * t) ^ d) ^ K_S * M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S) := by
      calc
        C_S * (N + 1) ^ K_S
            ≤ C_S * ((9 * (96 * t) ^ d) ^ K_S * M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) :=
              Nat.mul_le_mul_left _ hNpow
        _ = _ := by ring
    have hM0_exp : M0 * M0 ^ (d * K_S) ≤ M0 ^ t := by
      have hexp : d * K_S + 1 ≤ t := by
        dsimp only [t, aar98DTDepth]; rw [Nat.add_mul]; omega
      calc
        M0 * M0 ^ (d * K_S) = M0 ^ (d * K_S + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ M0 ^ t := Nat.pow_le_pow_right hM0_pos hexp
    have hn_exp : (n + 2) ^ ((d + 2) * K_S) ≤ (n + 2) ^ t :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [t, aar98DTDepth]; omega)
    have hM0_gt : 4 * (C_S * (9 * (96 * t) ^ d) ^ K_S) < M0 := by
      change 4 * (C_S * (9 * (96 * t) ^ d) ^ K_S) < 4 * (C_S + 1) * (9 * (96 * t) ^ d) ^ K_S + 1
      have hle : C_S * (9 * (96 * t) ^ d) ^ K_S ≤ (C_S + 1) * (9 * (96 * t) ^ d) ^ K_S :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hmul : 4 * (C_S * (9 * (96 * t) ^ d) ^ K_S) ≤
          4 * (C_S + 1) * (9 * (96 * t) ^ d) ^ K_S := by
        rw [Nat.mul_assoc 4 (C_S + 1)]
        exact Nat.mul_le_mul_left 4 hle
      omega
    have hfinal_nat : 4 * (C_S * (N + 1) ^ K_S) < M0 ^ t * (n + 2) ^ t := by
      have h1 : 4 * (C_S * (N + 1) ^ K_S) ≤
          (4 * (C_S * (9 * (96 * t) ^ d) ^ K_S)) * M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S) := by
        have := Nat.mul_le_mul_left 4 hS_nat
        linarith
      have hpos1 : 0 < M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S) :=
        Nat.mul_pos (Nat.pow_pos hM0_pos) (Nat.pow_pos (by omega))
      have h2 : (4 * (C_S * (9 * (96 * t) ^ d) ^ K_S)) *
          (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) <
          M0 * (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) :=
        Nat.mul_lt_mul_of_pos_right hM0_gt hpos1
      have h3 : M0 * (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) ≤ M0 ^ t * (n + 2) ^ t := by
        calc
          M0 * (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S))
              = (M0 * M0 ^ (d * K_S)) * (n + 2) ^ ((d + 2) * K_S) := by ring
          _ ≤ M0 ^ t * (n + 2) ^ t := Nat.mul_le_mul hM0_exp hn_exp
      calc
        4 * (C_S * (N + 1) ^ K_S)
            ≤ (4 * (C_S * (9 * (96 * t) ^ d) ^ K_S)) *
                (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) := by linarith
        _ < M0 * (M0 ^ (d * K_S) * (n + 2) ^ ((d + 2) * K_S)) := h2
        _ ≤ M0 ^ t * (n + 2) ^ t := h3
    have hfinal_Q : 4 * ((C_S * (N + 1) ^ K_S : Nat) : ℚ) <
        (M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t := by exact_mod_cast hfinal_nat
    have hden_pos : (0 : ℚ) < (M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t := by positivity
    have hfilt_Q : ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ d)).length : ℚ) ≤
        ((C_S * (N + 1) ^ K_S : Nat) : ℚ) := by exact_mod_cast hfilt_le
    calc
      @PNP.Hastad14CommonDecisionTreeCore.restrProb N (p ^ d)
          (fun ρ => ∃ f ∈ allSub, f.depth ≤ d ∧
            ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t)
          (fun _ => Classical.propDecidable _)
          ≤ ((allSub.filter fun f => decide (1 ≤ f.depth ∧ f.depth ≤ d)).length : ℚ) *
              (2 * (24 * p * (t : ℚ) / (1 - p)) ^ t) := hsw
      _ ≤ ((C_S * (N + 1) ^ K_S : Nat) : ℚ) *
            (1 / ((M0 : ℚ) ^ t * ((n + 2 : Nat) : ℚ) ^ t)) :=
            mul_le_mul hfilt_Q hpow_le (by positivity) (by positivity)
      _ < 1 / 4 := by
            rw [mul_one_div, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 4)]
            linarith
  -- Bound block-death probability strictly below `1 / 4`.
  have hblk_prob :
      PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ d)
        (fun ρ => ∃ i ∈ List.finRange n,
          PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk) < 1 / 4 := by
    have hpd_eq : p ^ d = 1 / ((q1 ^ d : Nat) : ℚ) := by
      dsimp only [p]; rw [one_div_pow]; push_cast; rfl
    have hqd_ge : 1 ≤ q1 ^ d := Nat.one_le_pow d q1 (by omega)
    have hunion := PNP.Hastad14CircuitCollapseCore.restrProb_exists_mem_le hpd0 hpd1
      (List.finRange n)
      (fun i ρ => PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
      ((1 / 2 : ℚ) ^ kblk) (fun i _ => by
        rw [hpd_eq]
        exact PNP.Hastad14CircuitCollapseCore.binomial_liveOn_lower_tail
          (blockFinset n B i) hqd_ge (by
            rw [card_blockFinset]; dsimp only [B, aar98BlockSize]; exact le_refl _))
    rw [List.length_finRange] at hunion
    have h2k : 8 * (n + 1) ≤ 2 ^ kblk := by
      dsimp only [kblk, aar98BlockK]
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (n + 1)
      have hpow : 2 ^ (Nat.log 2 (n + 1) + 4) = 8 * 2 ^ (Nat.log 2 (n + 1) + 1) := by
        rw [show Nat.log 2 (n + 1) + 4 = (Nat.log 2 (n + 1) + 1) + 3 by omega,
          Nat.pow_add, show 2 ^ 3 = 8 by rfl, Nat.mul_comm]
      omega
    have h2kQ : (8 * ((n + 1 : Nat) : ℚ)) ≤ (2 : ℚ) ^ kblk := by exact_mod_cast h2k
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ kblk := by positivity
    rw [PNP.Hastad14CircuitCollapseCore.restrProb_congr_decidable _ _ _
      (fun ρ => List.decidableBEx
        (fun i => PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
        (List.finRange n))]
    calc
      @PNP.Hastad14CommonDecisionTreeCore.restrProb N (p ^ d)
          (fun ρ => ∃ i ∈ List.finRange n,
            PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
          (fun ρ => List.decidableBEx
            (fun i => PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
            (List.finRange n))
          ≤ (n : ℚ) * (1 / 2 : ℚ) ^ kblk := hunion
      _ = (n : ℚ) / (2 : ℚ) ^ kblk := by rw [one_div_pow, mul_one_div]
      _ < 1 / 4 := by
            rw [div_lt_div_iff₀ h2pos (by norm_num : (0 : ℚ) < 4)]
            have hn_lt : (n : ℚ) < ((n + 1 : Nat) : ℚ) := by push_cast; linarith
            linarith
  -- Combine both events: total bad probability `< 1 / 2 < 1`, so a good `ρ` exists!
  let Bad : Restr N → Prop := fun ρ =>
    (∃ f ∈ allSub, f.depth ≤ d ∧ ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t) ∨
    (∃ i ∈ List.finRange n, PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
  have hbad_lt : PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ d) Bad < 1 := by
    have hu := PNP.Hastad14CommonDecisionTreeCore.restrProb_union_le hpd0 hpd1
      (fun ρ => ∃ f ∈ allSub, f.depth ≤ d ∧
        ¬ PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t)
      (fun ρ => ∃ i ∈ List.finRange n,
        PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ ≤ kblk)
    linarith
  have hexists : ∃ ρ : Restr N, ¬ Bad ρ := by
    by_contra hall
    push Not at hall
    have h1 : PNP.Hastad14CommonDecisionTreeCore.restrProb (p ^ d) Bad = 1 := by
      unfold PNP.Hastad14CommonDecisionTreeCore.restrProb
      have : ∑ ρ : Restr N,
          (if Bad ρ then PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ d) ρ else 0) =
          ∑ ρ : Restr N, PNP.Hastad14CommonDecisionTreeCore.restrWeight (p ^ d) ρ := by
        apply Finset.sum_congr rfl; intro ρ _; simp [hall ρ]
      rw [this, PNP.Hastad14CommonDecisionTreeCore.sum_restrWeight]
    linarith
  rcases hexists with ⟨ρ, hgood⟩
  have hcirc_good : ∀ f ∈ allSub, f.depth ≤ d →
      PNP.Hastad14CircuitCollapseCore.HasDTDepth f.eval ρ t := by
    intro f hf hfd
    by_contra hnot
    exact hgood (Or.inl ⟨f, hf, hfd, hnot⟩)
  have hblk_good : ∀ i : Fin n,
      ∃ u ∈ blockFinset n B i, ρ u = none := by
    intro i
    have hgt : kblk < PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ := by
      by_contra hle
      exact hgood (Or.inr ⟨i, List.mem_finRange i, Nat.not_lt.mp hle⟩)
    have hpos : 0 < PNP.Hastad14CircuitCollapseCore.liveOn (blockFinset n B i) ρ := by omega
    unfold PNP.Hastad14CircuitCollapseCore.liveOn at hpos
    rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  choose v hv_mem hv_live using hblk_good
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ hEq
    by_contra hne
    have hdisj := blockFinset_disjoint hne (B := B)
    exact Finset.disjoint_left.mp hdisj (hv_mem i₁) (hEq ▸ hv_mem i₂)
  -- Extract depth-`≤ t` decision trees for every output bit `C.bits j`.
  have hout_dt : ∀ j : Fin m, PNP.Hastad14CircuitCollapseCore.HasDTDepth (C.bits j).eval ρ t := by
    intro j
    have hmem : C.bits j ∈ allSub :=
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, (C.bits j).mem_subformulas_self⟩
    exact hcirc_good (C.bits j) hmem ((C.bits_depth_le j).trans hdep)
  choose Th hTh_dep hTh_ev using hout_dt
  let Tnc : NC0Fn n m := ⟨fun j => dtThroughBlockEmbed ρ v (hdtToDT (Th j))⟩
  refine ⟨ρ, v, Tnc, hv_mem, hv_live, hv_inj, ?_, ?_, ?_⟩
  · unfold NC0Fn.depth
    rw [listNatMax_le_iff]
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
    have hdj := hTh_dep j
    exact (depth_dtThroughBlockEmbed_le ρ v (hdtToDT (Th j))).trans
      (by rw [hdtToDT_depth]; omega)
  · intro j
    exact (size_dtThroughBlockEmbed_le ρ v (hdtToDT (Th j))).trans
      (by rw [hdtToDT_depth]; exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (hTh_dep j)))
  · intro x j
    change (dtThroughBlockEmbed ρ v (hdtToDT (Th j))).eval x = _
    rw [eval_dtThroughBlockEmbed, hdtToDT_eval, hTh_ev j, ← blockEmbed_eq_applyRestr ρ v hv_live x]

end PNP.AAR98AC0AndNC0ReductionModelCore
