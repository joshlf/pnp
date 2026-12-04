/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Nisan91AC0DesignCore
import PNP.RazTalAC0FourierTailCore

/-!
# Nisan (`1991`) `AC⁰` Hybrid-to-Predictor Reduction and Unconditional `PARITY` Inapproximability

This module is the second of four modules formalizing Noam Nisan, *Pseudorandom bits for constant
depth circuits*, *Combinatorica* 11(1):63–70, 1991 (`doi:10.1007/bf01375474`). It establishes the
two core pillars needed for the unconditional polylogarithmic-seed `AC⁰` PRG:

1. **Unbounded Fan-In `AC⁰` DAG Circuits (`WireRef`, `AC0Gate`, `AC0Circuit`):**
   Models arbitrary unbounded fan-in `AND`/`OR` DAG circuits with signed wire references (so
   negation adds `0` gates and `0` depth), together with well-formedness, gate count (`size`),
   and exact `depth`.
2. **Nisan (`1991`) `AC⁰` Hybrid-to-Predictor Reduction (`nisan91_distinguisher_to_ac0_parity_approx`):**
   Given any well-formed depth-`d`, size-`S` `AC0Circuit m` distinguishing `nisanAC0PRG D` (for
   any `(ℓ, a)`-design `D`) from uniform `U_m` with advantage `ε`, Yao next-bit hybrid averaging
   and outside-`S_i` seed fixing yield a predictor for `PARITY_ℓ` with correlation `≥ ε / m`.
   Because every earlier block `j < i` overlaps `S_i` in `k ≤ a` coordinates, its restricted
   parity is synthesized by a depth-2 DNF of at most `2 ^ a` gates (`0` gates for `k ≤ 1`,
   `2 ^ (k - 1) + 1 ≤ 2 ^ k` gates for `k ≥ 2`), yielding a well-formed `AC0Circuit ℓ` of
   depth `≤ d + 2` and size `≤ S + m * 2 ^ a` correlating with `PARITY_ℓ` by `≥ ε / m`.
   A formula-level variant (`nisan91_distinguisher_to_ac0Formula_parity_approx`) collapses the
   overlap parities directly into leaf `DecisionTree`s of depth `≤ a`, preserving depth `≤ d`.
3. **Deduplicated DAG-to-Formula Unrolling (`AC0Circuit.toFormula`):**
   Unrolls any well-formed `AC0Circuit n` of depth `≤ d` and size `S` into a semantically
   equivalent `RazTalAC0FourierTailCore.AC0Formula n` of depth `≤ d`, bottom width `≤ 1`, and
   gate count `≤ (2 * S + 1) ^ d` (independent of input dimension `n`).
4. **Unconditional Average-Case `PARITY` Inapproximability (`nisan91_ac0_parity_avg_hardness`):**
   Combines exact decision-tree parity orthogonality (`decisionTree_parity_sum_zero`: every
   decision tree of depth `< |U|` has zero correlation with `PARITY_U`), exact restriction
   averaging over `RSpace ℓ k`, and multi-round Håstad switching (`ac0_multi_round_switching`) to
   prove that for every well-formed `AC0Circuit ℓ` of depth `≤ d'` and size `≤ S'` and every
   `r ≥ 1` with `(r + 1) * (32 * r) ^ d' ≤ ℓ`,
   `|Pr[C(x) = PARITY_ℓ(x)] - 1/2| ≤ d' * (2 * S' + 1) ^ d' / 2 ^ (r + 1)`.
-/

set_option autoImplicit false

namespace PNP.Nisan91ParityHardnessPRGCore

open scoped BigOperators
open PNP.Nisan91AC0DesignCore
open PNP.RazTalAC0FourierTailCore (DecisionTree AC0Formula ac0BadSet mem_ac0BadSet
  ac0_multi_round_switching foldr_max_le list_sum_le_sum)
open PNP.PRSTExpanderSwitchingLemmaCore (RSpace restrictOf card_RSpace)
open PNP.ExpanderRestrictionAndTseitinCore (completeWith)
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Unbounded Fan-In `AC⁰` DAG Circuits (`WireRef`, `AC0Gate`, `AC0Circuit`) -/

section AC0Circuits

/-- A signed reference to a constant, input variable, or internal gate of an `n`-input `AC⁰`
circuit. Flipping `pos` negates the referenced wire at zero gate and depth cost. -/
inductive WireRef (n : Nat) where
  | const (b : Bool)
  | input (idx : Fin n) (pos : Bool)
  | gate (idx : Nat) (pos : Bool)
  deriving DecidableEq, Repr

/-- Negate a `WireRef n` (`pos ↦ !pos`, `const b ↦ const (!b)`). -/
def WireRef.neg {n : Nat} : WireRef n → WireRef n
  | .const b => .const (!b)
  | .input idx pos => .input idx (!pos)
  | .gate idx pos => .gate idx (!pos)

/-- Conditionally negate a `WireRef n` when `flip = true`. -/
def WireRef.xorFlip {n : Nat} (flip : Bool) (r : WireRef n) : WireRef n :=
  if flip then r.neg else r

/-- Shift all gate indices inside a `WireRef n` upward by `offset`. -/
def WireRef.shift {n : Nat} (offset : Nat) : WireRef n → WireRef n
  | .const b => .const b
  | .input idx pos => .input idx pos
  | .gate idx pos => .gate (idx + offset) pos

/-- Acyclicity bound check for a `WireRef n` against `bound` prior gates. -/
def WireRef.valid {n : Nat} (bound : Nat) : WireRef n → Bool
  | .const _ => true
  | .input _ _ => true
  | .gate idx _ => decide (idx < bound)

/-- `WireRef.valid` is monotone in `bound`. -/
theorem WireRef.valid_mono {n : Nat} {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {r : WireRef n}
    (hr : r.valid b₁ = true) : r.valid b₂ = true := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx _ =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr ⊢
      omega

/-- `WireRef.neg` preserves `valid`. -/
@[simp] theorem WireRef.valid_neg {n : Nat} (bound : Nat) (r : WireRef n) :
    r.neg.valid bound = r.valid bound := by
  cases r <;> rfl

/-- `WireRef.xorFlip` preserves `valid`. -/
@[simp] theorem WireRef.valid_xorFlip {n : Nat} (bound : Nat) (flip : Bool) (r : WireRef n) :
    (r.xorFlip flip).valid bound = r.valid bound := by
  cases flip <;> simp [WireRef.xorFlip]

/-- Evaluate a `WireRef n` on input `x` and prior gate values `prev`. -/
def WireRef.eval {n : Nat} (x : Fin n → Bool) (prev : List Bool) : WireRef n → Bool
  | .const b => b
  | .input idx pos => if pos then x idx else !(x idx)
  | .gate idx pos =>
      let v := prev.getD idx false
      if pos then v else !v

/-- Evaluating `r.neg` negates `r.eval`. -/
@[simp] theorem WireRef.eval_neg {n : Nat} (x : Fin n → Bool) (prev : List Bool) (r : WireRef n) :
    r.neg.eval x prev = !(r.eval x prev) := by
  cases r with
  | const b => rfl
  | input idx pos => cases pos <;> simp [WireRef.neg, WireRef.eval]
  | gate idx pos => cases pos <;> simp [WireRef.neg, WireRef.eval]

/-- Evaluating `r.xorFlip flip` XORs `r.eval` with `flip`. -/
@[simp] theorem WireRef.eval_xorFlip {n : Nat} (x : Fin n → Bool) (prev : List Bool)
    (flip : Bool) (r : WireRef n) :
    (r.xorFlip flip).eval x prev = xor (r.eval x prev) flip := by
  cases flip <;> simp [WireRef.xorFlip]

/-- Unbounded fan-in `AND` / `OR` gate over signed wire references. -/
inductive AC0Gate (n : Nat) where
  | andGate (ins : List (WireRef n))
  | orGate (ins : List (WireRef n))
  deriving DecidableEq, Repr

/-- Acyclicity validity check for an `AC0Gate n` at position `bound`. -/
def AC0Gate.valid {n : Nat} (bound : Nat) : AC0Gate n → Bool
  | .andGate ins | .orGate ins => ins.all (WireRef.valid bound)

/-- Evaluate an `AC0Gate n` on input `x` and prior gate values `prev`. -/
def AC0Gate.eval {n : Nat} (x : Fin n → Bool) (prev : List Bool) : AC0Gate n → Bool
  | .andGate ins => ins.all (WireRef.eval x prev)
  | .orGate ins => ins.any (WireRef.eval x prev)

/-- Unbounded fan-in `AC⁰` DAG circuit over `n` Boolean inputs. -/
structure AC0Circuit (n : Nat) where
  -- Topologically ordered list of `AND`/`OR` gates.
  gates : List (AC0Gate n)
  -- Output wire reference.
  output : WireRef n
  deriving DecidableEq, Repr

/-- Gate count (circuit size) of an `AC0Circuit n`. -/
def AC0Circuit.size {n : Nat} (C : AC0Circuit n) : Nat :=
  C.gates.length

/-- Well-formedness of an `AC0Circuit n`: every gate `i` references only earlier gates `< i`
and `output` references only gates `< C.gates.length`. -/
def AC0Circuit.WellFormed {n : Nat} (C : AC0Circuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Sequentially evaluate a list of gates, appending each output bit to `prev`. -/
def evalGates {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n)) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate an `AC0Circuit n` on input `x : Fin n → Bool`. -/
def AC0Circuit.eval {n : Nat} (C : AC0Circuit n) (x : Fin n → Bool) : Bool :=
  C.output.eval x (evalGates x C.gates [])

/-- Negate the output of an `AC0Circuit n` at zero gate and depth cost. -/
def AC0Circuit.negate {n : Nat} (C : AC0Circuit n) : AC0Circuit n :=
  ⟨C.gates, C.output.neg⟩

/-- `evalGates` appends `gs.length` elements to `prev`. -/
theorem evalGates_length {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n)) (prev : List Bool) :
    (evalGates x gs prev).length = prev.length + gs.length := by
  unfold evalGates
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalGates` distributes over list append. -/
theorem evalGates_append {n : Nat} (x : Fin n → Bool) (gs₁ gs₂ : List (AC0Gate n))
    (prev : List Bool) :
    evalGates x (gs₁ ++ gs₂) prev = evalGates x gs₂ (evalGates x gs₁ prev) := by
  unfold evalGates
  exact List.foldl_append

/-- Prefix preservation of `evalGates`: existing entries `< prev.length` are never altered. -/
theorem evalGates_getD_lt {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (prev : List Bool) {i : Nat} (hi : i < prev.length) :
    (evalGates x gs prev).getD i false = prev.getD i false := by
  unfold evalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hi' : i < (prev ++ [g.eval x prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih (prev ++ [g.eval x prev]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Stability of `WireRef.eval` under appending further gates to `prev`. -/
theorem WireRef.eval_stable {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (prev : List Bool) {r : WireRef n} (hr : r.valid prev.length = true) :
    r.eval x (evalGates x gs prev) = r.eval x prev := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx pos =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.eval, evalGates_getD_lt x gs prev hr]

/-- Exact value of gate `i < gs.length` inside `evalGates x gs prev`. -/
theorem evalGates_getD_eq {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (prev : List Bool) {i : Nat} (hi : i < gs.length) :
    (evalGates x gs prev).getD (prev.length + i) false =
      (gs[i]'hi).eval x (evalGates x (gs.take i) prev) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    have h1 : gs.take (i + 1) ++ gs.drop (i + 1) = gs := List.take_append_drop (i + 1) gs
    have h2 : gs.take (i + 1) = gs.take i ++ [gs[i]'hi] := List.take_succ_eq_append_getElem hi
    rw [← h2, h1]
  conv_lhs => rw [hsplit]
  rw [evalGates_append, evalGates_append]
  have hlen : (evalGates x (gs.take i) prev).length = prev.length + i := by
    rw [evalGates_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlt : prev.length + i <
      (evalGates x [gs[i]'hi] (evalGates x (gs.take i) prev)).length := by
    rw [evalGates_length, hlen, List.length_singleton]; omega
  rw [evalGates_getD_lt x (gs.drop (i + 1)) _ hlt]
  have hsingle : ∀ (g : AC0Gate n) (acc : List Bool),
      evalGates x [g] acc = acc ++ [g.eval x acc] := fun _ _ => rfl
  rw [hsingle, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Exact value of gate `i < C.gates.length` when `C.WellFormed` (evaluating `C.gates[i]` against
the full wire vector `evalGates x C.gates []`). -/
theorem evalGates_getD_full {n : Nat} {C : AC0Circuit n} (hwf : C.WellFormed)
    (x : Fin n → Bool) {i : Nat} (hi : i < C.gates.length) :
    (evalGates x C.gates []).getD i false = (C.gates[i]'hi).eval x (evalGates x C.gates []) := by
  have h0 := evalGates_getD_eq x C.gates [] hi
  simp only [List.length_nil, Nat.zero_add] at h0
  rw [h0]
  have hdrop : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
  have hvalid := hwf.2 ⟨i, hi⟩
  have hlen : (evalGates x (C.gates.take i) []).length = i := by
    rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  cases hg : C.gates[i]'hi with
  | andGate ins =>
      rw [hg] at hvalid
      simp only [AC0Gate.valid, List.all_eq_true] at hvalid
      simp only [AC0Gate.eval]
      conv_rhs => rw [hdrop, evalGates_append]
      apply list_all_congr
      intro r hr
      exact (WireRef.eval_stable x (C.gates.drop i) _ (by rw [hlen]; exact hvalid r hr)).symm
  | orGate ins =>
      rw [hg] at hvalid
      simp only [AC0Gate.valid, List.all_eq_true] at hvalid
      simp only [AC0Gate.eval]
      conv_rhs => rw [hdrop, evalGates_append]
      apply list_any_congr
      intro r hr
      exact (WireRef.eval_stable x (C.gates.drop i) _ (by rw [hlen]; exact hvalid r hr)).symm

/-- Depth of a `WireRef n` given previously computed gate depths `ds`. -/
def WireRef.depthOf {n : Nat} (ds : List Nat) : WireRef n → Nat
  | .const _ => 0
  | .input _ _ => 0
  | .gate idx _ => ds.getD idx 0

/-- `WireRef.neg` preserves `depthOf`. -/
@[simp] theorem WireRef.depthOf_neg {n : Nat} (ds : List Nat) (r : WireRef n) :
    r.neg.depthOf ds = r.depthOf ds := by
  cases r <;> rfl

/-- `WireRef.xorFlip` preserves `depthOf`. -/
@[simp] theorem WireRef.depthOf_xorFlip {n : Nat} (ds : List Nat) (flip : Bool) (r : WireRef n) :
    (r.xorFlip flip).depthOf ds = r.depthOf ds := by
  cases flip <;> simp [WireRef.xorFlip]

/-- Depth of an `AC0Gate n` given previously computed gate depths `ds`. -/
def AC0Gate.depthOf {n : Nat} (ds : List Nat) : AC0Gate n → Nat
  | .andGate ins | .orGate ins => 1 + ins.foldl (fun acc r => max acc (r.depthOf ds)) 0

/-- List of gate depths of `gs` computed in topological order starting from `prev`. -/
def gateDepthsFrom {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depthOf ds]) prev

/-- List of gate depths of `gs` starting from empty prefix. -/
def gateDepths {n : Nat} (gs : List (AC0Gate n)) : List Nat :=
  gateDepthsFrom gs []

/-- Overall depth of an `AC0Circuit n`: maximum gate depth across `C.gates`. -/
def AC0Circuit.depth {n : Nat} (C : AC0Circuit n) : Nat :=
  (gateDepths C.gates).foldl max 0

/-- `gateDepthsFrom` appends `gs.length` entries. -/
theorem gateDepthsFrom_length {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat) :
    (gateDepthsFrom gs prev).length = prev.length + gs.length := by
  unfold gateDepthsFrom
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `gateDepthsFrom` distributes over append. -/
theorem gateDepthsFrom_append {n : Nat} (gs₁ gs₂ : List (AC0Gate n)) (prev : List Nat) :
    gateDepthsFrom (gs₁ ++ gs₂) prev = gateDepthsFrom gs₂ (gateDepthsFrom gs₁ prev) := by
  unfold gateDepthsFrom
  exact List.foldl_append

/-- Prefix preservation of `gateDepthsFrom`. -/
theorem gateDepthsFrom_getD_lt {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat)
    {i : Nat} (hi : i < prev.length) :
    (gateDepthsFrom gs prev).getD i 0 = prev.getD i 0 := by
  unfold gateDepthsFrom
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hi' : i < (prev ++ [g.depthOf prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih (prev ++ [g.depthOf prev]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Stability of `WireRef.depthOf` under appending gates. -/
theorem WireRef.depthOf_stable {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat)
    {r : WireRef n} (hr : r.valid prev.length = true) :
    r.depthOf (gateDepthsFrom gs prev) = r.depthOf prev := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx _ =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.depthOf, gateDepthsFrom_getD_lt gs prev hr]

/-- Exact depth entry of gate `i < gs.length` inside `gateDepthsFrom gs prev`. -/
theorem gateDepthsFrom_getD_eq {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat)
    {i : Nat} (hi : i < gs.length) :
    (gateDepthsFrom gs prev).getD (prev.length + i) 0 =
      (gs[i]'hi).depthOf (gateDepthsFrom (gs.take i) prev) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    have h1 : gs.take (i + 1) ++ gs.drop (i + 1) = gs := List.take_append_drop (i + 1) gs
    have h2 : gs.take (i + 1) = gs.take i ++ [gs[i]'hi] := List.take_succ_eq_append_getElem hi
    rw [← h2, h1]
  conv_lhs => rw [hsplit]
  rw [gateDepthsFrom_append, gateDepthsFrom_append]
  have hlen : (gateDepthsFrom (gs.take i) prev).length = prev.length + i := by
    rw [gateDepthsFrom_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlt : prev.length + i <
      (gateDepthsFrom [gs[i]'hi] (gateDepthsFrom (gs.take i) prev)).length := by
    rw [gateDepthsFrom_length, hlen, List.length_singleton]; omega
  rw [gateDepthsFrom_getD_lt (gs.drop (i + 1)) _ hlt]
  have hsingle : ∀ (g : AC0Gate n) (acc : List Nat),
      gateDepthsFrom [g] acc = acc ++ [g.depthOf acc] := fun _ _ => rfl
  rw [hsingle, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- `foldl max` lower bound against initial accumulator. -/
theorem le_foldl_max_init (xs : List Nat) (init : Nat) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left init a) (ih (max init a))

/-- `foldl max` upper bound when every element and `init` are `≤ B`. -/
theorem foldl_max_le_of_forall {xs : List Nat} {init B : Nat}
    (hinit : init ≤ B) (hxs : ∀ a ∈ xs, a ≤ B) : xs.foldl max init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact ih (max_le hinit (hxs a List.mem_cons_self))
        (fun b hb => hxs b (List.mem_cons_of_mem a hb))

/-- Every element of `xs` is `≤ xs.foldl max init`. -/
theorem mem_le_foldl_max {xs : List Nat} {a : Nat} (ha : a ∈ xs) (init : Nat) :
    a ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons b xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_trans (Nat.le_max_right init a) (le_foldl_max_init xs (max init a))
      · exact ih ha' (max init b)

/-- `foldl (fun acc r => max acc (f r))` bounded above when `init ≤ B` and every `f r ≤ B`. -/
theorem foldl_max_map_le {α : Type} {xs : List α} {f : α → Nat} {init B : Nat}
    (hinit : init ≤ B) (hxs : ∀ r ∈ xs, f r ≤ B) :
    xs.foldl (fun acc r => max acc (f r)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons r rs ih =>
      simp only [List.foldl_cons]
      exact ih (max_le hinit (hxs r List.mem_cons_self))
        (fun r' hr' => hxs r' (List.mem_cons_of_mem r hr'))

/-- Every `f r` for `r ∈ xs` is `≤ xs.foldl (fun acc r => max acc (f r)) init`. -/
theorem mem_le_foldl_max_map {α : Type} {xs : List α} {f : α → Nat} {r : α} (hr : r ∈ xs)
    (init : Nat) : f r ≤ xs.foldl (fun acc r => max acc (f r)) init := by
  induction xs generalizing init with
  | nil => cases hr
  | cons a xs ih =>
      simp only [List.foldl_cons]
      have hinit_le : ∀ (ys : List α) (k : Nat), k ≤ ys.foldl (fun acc y => max acc (f y)) k := by
        intro ys
        induction ys with
        | nil => intro k; exact le_rfl
        | cons y ys ihy =>
            intro k; simp only [List.foldl_cons]
            exact le_trans (Nat.le_max_left k (f y)) (ihy (max k (f y)))
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_trans (Nat.le_max_right init (f r)) (hinit_le xs (max init (f r)))
      · exact ih hr' (max init (f a))

/-- Every valid `WireRef` in `C` has depth at most `C.depth`. -/
theorem WireRef.depthOf_le_circuit_depth {n : Nat} (C : AC0Circuit n) {r : WireRef n} :
    r.depthOf (gateDepths C.gates) ≤ C.depth := by
  cases r with
  | const _ | input _ _ => exact Nat.zero_le _
  | gate idx _ =>
      dsimp only [WireRef.depthOf, AC0Circuit.depth]
      by_cases hlt : idx < (gateDepths C.gates).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact mem_le_foldl_max (List.getElem_mem hlt) 0
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
          Option.getD_none]
        exact Nat.zero_le _

/-- For a well-formed `AC0Circuit n`, the depth entry of gate `i` equals its `depthOf` in the
full depth list `gateDepths C.gates`. -/
theorem gateDepths_getD_full {n : Nat} {C : AC0Circuit n} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) :
    (gateDepths C.gates).getD i 0 = (C.gates[i]'hi).depthOf (gateDepths C.gates) := by
  unfold gateDepths
  have h0 := gateDepthsFrom_getD_eq C.gates [] hi
  simp only [List.length_nil, Nat.zero_add] at h0
  rw [h0]
  have hdrop : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
  have hvalid := hwf.2 ⟨i, hi⟩
  have hlen : (gateDepthsFrom (C.gates.take i) []).length = i := by
    rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  have hfold_congr : ∀ (ins : List (WireRef n)), (∀ r ∈ ins, r.valid i = true) →
      ∀ init : Nat,
        ins.foldl (fun acc r => max acc (r.depthOf (gateDepthsFrom (C.gates.take i) []))) init =
        ins.foldl (fun acc r => max acc (r.depthOf (gateDepthsFrom C.gates []))) init := by
    intro ins hins
    induction ins with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro init
        simp only [List.foldl_cons]
        have hr := hins r List.mem_cons_self
        have hst : r.depthOf (gateDepthsFrom C.gates []) =
            r.depthOf (gateDepthsFrom (C.gates.take i) []) := by
          conv_lhs => rw [hdrop, gateDepthsFrom_append]
          exact WireRef.depthOf_stable (C.gates.drop i) _ (by rw [hlen]; exact hr)
        rw [hst]
        exact ih (fun r' hr' => hins r' (List.mem_cons_of_mem r hr')) _
  cases hg : C.gates[i]'hi with
  | andGate ins | orGate ins =>
      rw [hg] at hvalid
      simp only [AC0Gate.valid, List.all_eq_true] at hvalid
      simp only [AC0Gate.depthOf]
      congr 1
      exact hfold_congr ins hvalid 0

end AC0Circuits

/-! ## Section 2: Depth-2 Parity DNF Synthesis and Nisan's `AC⁰` Predictor Reduction -/

section NisanReduction

/-- Recursive list of conjunctive DNF terms (each a list of input literals) computing
`x ↦ xor target (parityList (vars.map x))`. -/
def parityDNFTerms {ℓ : Nat} : List (Fin ℓ) → Bool → List (List (WireRef ℓ))
  | [], false => []
  | [], true => [[]]
  | v :: vs, target =>
      (parityDNFTerms vs (!target)).map (WireRef.input v true :: ·) ++
        (parityDNFTerms vs target).map (WireRef.input v false :: ·)

/-- Sum of term counts for `false` and `true` targets equals `2 ^ vars.length`. -/
theorem parityDNFTerms_length_sum {ℓ : Nat} :
    ∀ vars : List (Fin ℓ),
      (parityDNFTerms vars false).length + (parityDNFTerms vars true).length = 2 ^ vars.length
  | [] => rfl
  | v :: vs => by
      simp only [parityDNFTerms, Bool.not_false, Bool.not_true, List.length_append,
        List.length_map, List.length_cons, pow_succ]
      have ih := parityDNFTerms_length_sum vs
      omega

/-- For any nonempty `vars`, `parityDNFTerms vars target` has exact length `2 ^ (vars.length - 1)`. -/
theorem parityDNFTerms_length_pos {ℓ : Nat} :
    ∀ (vars : List (Fin ℓ)), 1 ≤ vars.length → ∀ target : Bool,
      (parityDNFTerms vars target).length = 2 ^ (vars.length - 1)
  | [], h, _ => by simp at h
  | [v], _, target => by cases target <;> rfl
  | v :: w :: vs, _, target => by
      have hunf : parityDNFTerms (v :: w :: vs) target =
          (parityDNFTerms (w :: vs) (!target)).map (WireRef.input v true :: ·) ++
            (parityDNFTerms (w :: vs) target).map (WireRef.input v false :: ·) := rfl
      rw [hunf, List.length_append, List.length_map, List.length_map]
      have h1 := parityDNFTerms_length_pos (w :: vs) (by simp) (!target)
      have h2 := parityDNFTerms_length_pos (w :: vs) (by simp) target
      simp only [List.length_cons, Nat.add_sub_cancel] at h1 h2 ⊢
      rw [h1, h2, Nat.pow_succ]
      omega

/-- Semantics of `parityDNFTerms`: disjunction of conjunctions equals
`xor target (parityList (vars.map x))`. -/
theorem eval_parityDNFTerms {ℓ : Nat} (x : Fin ℓ → Bool) (prev : List Bool) :
    ∀ (vars : List (Fin ℓ)) (target : Bool),
      (parityDNFTerms vars target).any (fun term => term.all (WireRef.eval x prev)) =
        xor target (parityList (vars.map x))
  | [], false => rfl
  | [], true => rfl
  | v :: vs, target => by
      simp only [parityDNFTerms, List.any_append, List.any_map, Function.comp_def, List.all_cons,
        List.map_cons, parityList_cons]
      have ih1 := eval_parityDNFTerms x prev vs (!target)
      have ih2 := eval_parityDNFTerms x prev vs target
      cases hx : x v with
      | true =>
          have hfalse : ∀ term ∈ parityDNFTerms vs target,
              ((WireRef.input v false).eval x prev && term.all (WireRef.eval x prev)) = false := by
            intro term _; simp [WireRef.eval, hx]
          have h2 : (parityDNFTerms vs target).any
              (fun term => (WireRef.input v false).eval x prev &&
                term.all (WireRef.eval x prev)) = false := by
            rw [Bool.eq_false_iff]; intro h; obtain ⟨t, ht, htv⟩ := List.any_eq_true.mp h
            rw [hfalse t ht] at htv; cases htv
          have h1 : (parityDNFTerms vs (!target)).any
              (fun term => (WireRef.input v true).eval x prev &&
                term.all (WireRef.eval x prev)) =
              (parityDNFTerms vs (!target)).any (fun term => term.all (WireRef.eval x prev)) := by
            apply list_any_congr; intro term _; simp [WireRef.eval, hx]
          rw [h1, h2, ih1, Bool.or_false]
          cases target <;> cases parityList (vs.map x) <;> rfl
      | false =>
          have hfalse : ∀ term ∈ parityDNFTerms vs (!target),
              ((WireRef.input v true).eval x prev && term.all (WireRef.eval x prev)) = false := by
            intro term _; simp [WireRef.eval, hx]
          have h1 : (parityDNFTerms vs (!target)).any
              (fun term => (WireRef.input v true).eval x prev &&
                term.all (WireRef.eval x prev)) = false := by
            rw [Bool.eq_false_iff]; intro h; obtain ⟨t, ht, htv⟩ := List.any_eq_true.mp h
            rw [hfalse t ht] at htv; cases htv
          have h2 : (parityDNFTerms vs target).any
              (fun term => (WireRef.input v false).eval x prev &&
                term.all (WireRef.eval x prev)) =
              (parityDNFTerms vs target).any (fun term => term.all (WireRef.eval x prev)) := by
            apply list_any_congr; intro term _; simp [WireRef.eval, hx]
          rw [h1, h2, ih2, Bool.false_or]
          cases target <;> cases parityList (vs.map x) <;> rfl

/-- Every wire reference emitted by `parityDNFTerms` is an input literal (valid at bound `0` and
depth `0`). -/
theorem parityDNFTerms_all_inputs {ℓ : Nat} :
    ∀ (vars : List (Fin ℓ)) (target : Bool),
      ∀ term ∈ parityDNFTerms vars target, ∀ r ∈ term, ∃ idx pos, r = WireRef.input idx pos
  | [], false, _, ht => by cases ht
  | [], true, term, ht => by
      simp only [parityDNFTerms, List.mem_singleton] at ht
      subst ht; intro _ hr; cases hr
  | v :: vs, target, term, ht => by
      simp only [parityDNFTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨v, true, rfl⟩
        · exact parityDNFTerms_all_inputs vs (!target) t ht' r hr'
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨v, false, rfl⟩
        · exact parityDNFTerms_all_inputs vs target t ht' r hr'

/-- Emit a depth-`≤ 2` subcircuit computing `x ↦ xor target (parityList (vars.map x))` on top of
existing gates `prev`, returning `(outputWire, newGates)`. Emits `0` gates for `vars.length ≤ 1`
and `2 ^ (vars.length - 1) + 1 ≤ 2 ^ vars.length` gates for `vars.length ≥ 2`. -/
def emitParitySubcircuit {ℓ : Nat} (vars : List (Fin ℓ)) (target : Bool)
    (prev : List (AC0Gate ℓ)) : WireRef ℓ × List (AC0Gate ℓ) :=
  match vars with
  | [] => (.const target, prev)
  | [v] => (.input v (!target), prev)
  | v :: w :: vs =>
      let terms := parityDNFTerms (v :: w :: vs) target
      let base := prev.length
      let andGates : List (AC0Gate ℓ) := terms.map AC0Gate.andGate
      let orRefs : List (WireRef ℓ) :=
        (List.range terms.length).map fun k => WireRef.gate (base + k) true
      let outGate : AC0Gate ℓ := AC0Gate.orGate orRefs
      (WireRef.gate (base + terms.length) true, prev ++ andGates ++ [outGate])

/-- Complete specification of `emitParitySubcircuit`: gate count `≤ 2 ^ vars.length`, preservation
of well-formedness, depth `≤ 2`, and exact pointwise parity semantics. -/
theorem emitParitySubcircuit_spec {ℓ : Nat} (vars : List (Fin ℓ)) (target : Bool)
    (prev : List (AC0Gate ℓ))
    (hprev_wf : ∀ i : Fin prev.length, (prev[i.val]).valid i.val = true)
    (hprev_depth : ∀ d ∈ gateDepths prev, d ≤ 2) :
    let res := emitParitySubcircuit vars target prev
    (∃ ext, res.2 = prev ++ ext ∧ ext.length ≤ 2 ^ vars.length) ∧
    res.1.valid res.2.length = true ∧
    (∀ i : Fin res.2.length, (res.2[i.val]).valid i.val = true) ∧
    (∀ d ∈ gateDepths res.2, d ≤ 2) ∧
    (∀ x : Fin ℓ → Bool,
      res.1.eval x (evalGates x res.2 []) = xor target (parityList (vars.map x))) := by
  match vars with
  | [] =>
      refine ⟨⟨[], by simp [emitParitySubcircuit]⟩, rfl, hprev_wf, hprev_depth, fun x => ?_⟩
      simp [emitParitySubcircuit, WireRef.eval]
  | [v] =>
      refine ⟨⟨[], by simp [emitParitySubcircuit]⟩, rfl, hprev_wf, hprev_depth, fun x => ?_⟩
      simp only [emitParitySubcircuit, WireRef.eval, List.map_cons, List.map_nil, parityList_cons,
        parityList_nil, Bool.xor_false]
      cases target <;> cases x v <;> rfl
  | v :: w :: vs =>
      let terms := parityDNFTerms (v :: w :: vs) target
      let base := prev.length
      let andGates : List (AC0Gate ℓ) := terms.map AC0Gate.andGate
      let orRefs : List (WireRef ℓ) :=
        (List.range terms.length).map fun k => WireRef.gate (base + k) true
      let outGate : AC0Gate ℓ := AC0Gate.orGate orRefs
      have htlen : terms.length = 2 ^ (vs.length + 1) := by
        simpa [terms] using parityDNFTerms_length_pos (v :: w :: vs) (by simp) target
      have hlen_le : andGates.length + 1 ≤ 2 ^ (v :: w :: vs).length := by
        simp only [andGates, List.length_map, htlen, List.length_cons]
        have hpos : 1 ≤ 2 ^ (vs.length + 1) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have hnew_len : (prev ++ andGates ++ [outGate]).length = base + terms.length + 1 := by
        simp [base, andGates, Nat.add_assoc]
      have hall_in : ∀ t ∈ terms, ∀ r ∈ t, ∃ idx pos, r = WireRef.input idx pos :=
        parityDNFTerms_all_inputs (v :: w :: vs) target
      have hand_valid : ∀ (k : Nat) (hk : k < andGates.length) (b : Nat),
          (andGates[k]'hk).valid b = true := by
        intro k hk b
        simp only [andGates, List.getElem_map, AC0Gate.valid, List.all_eq_true]
        intro r hr
        obtain ⟨idx, pos, rfl⟩ := hall_in (terms[k]'(by simpa [andGates] using hk))
          (List.getElem_mem _) r hr
        rfl
      let newG := prev ++ andGates ++ [outGate]
      have hwf_new : ∀ i : Fin newG.length, (newG[i.val]).valid i.val = true := by
        intro ⟨i, hi⟩
        dsimp only [newG] at hi ⊢
        by_cases hpa : i < (prev ++ andGates).length
        · rw [List.getElem_append_left hpa]
          by_cases h1 : i < prev.length
          · rw [List.getElem_append_left h1]
            exact hprev_wf ⟨i, h1⟩
          · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
            have h2 : i - prev.length < andGates.length := by
              simp only [List.length_append] at hpa; omega
            exact hand_valid (i - prev.length) h2 i
        · rw [List.getElem_append_right (Nat.le_of_not_lt hpa)]
          have hidx : i - (prev ++ andGates).length = 0 := by
            simp only [List.length_append, List.length_singleton] at hi hpa ⊢
            omega
          simp only [hidx, List.getElem_cons_zero, outGate, AC0Gate.valid, List.all_eq_true,
            orRefs, List.mem_map, List.mem_range]
          rintro _ ⟨k, hk, rfl⟩
          simp only [WireRef.valid, decide_eq_true_eq]
          simp only [List.length_append, andGates, List.length_map] at hpa
          dsimp only [base]
          omega
      have hand_depth : ∀ (gs : List (AC0Gate ℓ)) (ds : List Nat),
          (∀ g ∈ gs, ∃ t ∈ terms, g = AC0Gate.andGate t) →
          (∀ d ∈ ds, d ≤ 2) →
          ∀ d ∈ gateDepthsFrom gs ds, d ≤ 2 := by
        intro gs
        induction gs with
        | nil => intro ds _ hds; exact hds
        | cons g gs ih =>
            intro ds hgs hds
            unfold gateDepthsFrom
            simp only [List.foldl_cons]
            apply ih (ds ++ [g.depthOf ds]) (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
            intro d hd
            rcases List.mem_append.mp hd with hd' | hd'
            · exact hds d hd'
            · simp only [List.mem_singleton] at hd'
              subst hd'
              obtain ⟨t, ht, rfl⟩ := hgs g List.mem_cons_self
              simp only [AC0Gate.depthOf]
              have h0 : t.foldl (fun acc r => max acc (r.depthOf ds)) 0 ≤ 0 := by
                apply foldl_max_map_le le_rfl
                intro r hr
                obtain ⟨idx, pos, rfl⟩ := hall_in t ht r hr
                rfl
              omega
      have hand_each_depth : ∀ k : Nat, k < terms.length →
          (gateDepthsFrom andGates (gateDepths prev)).getD (base + k) 0 ≤ 1 := by
        intro k hk
        have hk' : k < andGates.length := by simpa [andGates] using hk
        have hlen_p : (gateDepths prev).length = base := by
          unfold gateDepths; rw [gateDepthsFrom_length]; simp [base]
        have heq := gateDepthsFrom_getD_eq andGates (gateDepths prev) hk'
        rw [hlen_p] at heq
        rw [heq]
        have hg_eq : andGates[k]'hk' = AC0Gate.andGate (terms[k]'hk) := by simp [andGates]
        rw [hg_eq]
        simp only [AC0Gate.depthOf]
        have h0 : (terms[k]'hk).foldl
            (fun acc r => max acc (r.depthOf (gateDepthsFrom (andGates.take k) (gateDepths prev))))
            0 ≤ 0 := by
          apply foldl_max_map_le le_rfl
          intro r hr
          obtain ⟨idx, pos, rfl⟩ := hall_in (terms[k]'hk) (List.getElem_mem hk) r hr
          rfl
        omega
      have hdepth_new : ∀ d ∈ gateDepths (prev ++ andGates ++ [outGate]), d ≤ 2 := by
        unfold gateDepths
        rw [gateDepthsFrom_append, gateDepthsFrom_append]
        have hd1 : ∀ d ∈ gateDepthsFrom andGates (gateDepthsFrom prev []), d ≤ 2 :=
          hand_depth andGates (gateDepths prev)
            (fun g hg => by
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
              exact ⟨t, ht, rfl⟩)
            hprev_depth
        intro d hd
        have hsingle : ∀ (g : AC0Gate ℓ) (acc : List Nat),
            gateDepthsFrom [g] acc = acc ++ [g.depthOf acc] := fun _ _ => rfl
        rw [hsingle] at hd
        rcases List.mem_append.mp hd with hd' | hd'
        · exact hd1 d hd'
        · simp only [List.mem_singleton] at hd'
          subst hd'
          simp only [outGate, AC0Gate.depthOf]
          have h1 : orRefs.foldl
              (fun acc r => max acc (r.depthOf (gateDepthsFrom andGates (gateDepthsFrom prev []))))
              0 ≤ 1 := by
            apply foldl_max_map_le (Nat.zero_le 1)
            intro r hr
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
            simp only [List.mem_range] at hk
            exact hand_each_depth k hk
          omega
      refine ⟨⟨andGates ++ [outGate],
          by dsimp only [emitParitySubcircuit, andGates, outGate, orRefs, base, terms]
             rw [List.append_assoc],
          by simpa using hlen_le⟩,
        by dsimp only [emitParitySubcircuit, WireRef.valid]
           simp only [decide_eq_true_eq, List.length_append, List.length_map, List.length_singleton]
           omega,
        hwf_new, hdepth_new, fun x => ?_⟩
      -- Semantics verification
      let allG := prev ++ andGates ++ [outGate]
      change (WireRef.gate (base + terms.length) true).eval x (evalGates x allG []) =
        xor target (parityList ((v :: w :: vs).map x))
      have hlen_pa : (evalGates x (prev ++ andGates) []).length = base + terms.length := by
        rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_append, List.length_map]
      have hout_get : (evalGates x allG []).getD (base + terms.length) false =
          outGate.eval x (evalGates x (prev ++ andGates) []) := by
        have h := evalGates_getD_eq x [outGate] (evalGates x (prev ++ andGates) []) (i := 0)
          (by simp)
        rw [hlen_pa, Nat.add_zero] at h
        have hall : evalGates x allG [] =
            evalGates x [outGate] (evalGates x (prev ++ andGates) []) := by
          dsimp only [allG]; rw [evalGates_append]
        rw [hall]
        exact h
      simp only [WireRef.eval, ↓reduceIte, hout_get, outGate, AC0Gate.eval, orRefs, List.any_map]
      rw [← eval_parityDNFTerms x (evalGates x (prev ++ andGates) []) (v :: w :: vs) target]
      -- Show `orRefs` evaluates each `andGate` to the exact term evaluation!
      have hand_eval : ∀ (k : Nat) (hk : k < terms.length),
          (WireRef.gate (base + k) true).eval x (evalGates x (prev ++ andGates) []) =
            (terms[k]'hk).all (WireRef.eval x (evalGates x (prev ++ andGates) [])) := by
        intro k hk
        have hk' : k < andGates.length := by simpa [andGates] using hk
        rw [evalGates_append]
        have hlen_p : (evalGates x prev []).length = base := by
          rw [evalGates_length, List.length_nil, Nat.zero_add]
        have hget := evalGates_getD_eq x andGates (evalGates x prev []) hk'
        rw [hlen_p] at hget
        simp only [WireRef.eval, ↓reduceIte, hget, andGates, List.getElem_map, AC0Gate.eval]
        apply list_all_congr
        intro r hr
        obtain ⟨idx, pos, rfl⟩ := hall_in (terms[k]'hk) (List.getElem_mem hk) r hr
        rfl
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Function.comp_def, List.mem_range]
      constructor
      · rintro ⟨k, hk, hkv⟩
        refine ⟨terms[k]'hk, List.getElem_mem hk, ?_⟩
        rwa [← hand_eval k hk]
      · rintro ⟨t, ht, htv⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        refine ⟨k, hk, ?_⟩
        rwa [hand_eval k hk]

/-- Overlap variable indices in `Fin ℓ` corresponding to elements of `S_i ∩ S_j`. -/
def overlapVars {t : Nat} (S_i S_j : Finset (Fin t)) (ℓ : Nat) : List (Fin ℓ) :=
  let elems := finsetElems S_i
  (List.finRange ℓ).filter fun k =>
    match elems[k.val]? with
    | some p => decide (p ∈ S_j)
    | none => false

/-- Number of overlap variable indices is at most `(S_i ∩ S_j).card`. -/
theorem overlapVars_length_le {t ℓ : Nat} {S_i S_j : Finset (Fin t)} (hSi : S_i.card = ℓ) :
    (overlapVars S_i S_j ℓ).length ≤ (S_i ∩ S_j).card := by
  let elems := finsetElems S_i
  have hlen : elems.length = ℓ := by dsimp only [elems]; rw [finsetElems_length, hSi]
  have hnd : (overlapVars S_i S_j ℓ).Nodup := (List.nodup_finRange ℓ).filter _
  let f : Fin ℓ → Fin t := fun k => elems[k.val]'(by omega)
  have hf_mem : ∀ k ∈ overlapVars S_i S_j ℓ, f k ∈ S_i ∩ S_j := by
    intro k hk
    simp only [overlapVars, List.mem_filter, List.mem_finRange, true_and] at hk
    have hk' : k.val < elems.length := by omega
    change (match elems[k.val]? with | some p => decide (p ∈ S_j) | none => false) = true at hk
    rw [List.getElem?_eq_getElem hk', decide_eq_true_eq] at hk
    exact Finset.mem_inter.mpr ⟨mem_finsetElems.mp (List.getElem_mem hk'), hk⟩
  have hf_inj : Set.InjOn f ((overlapVars S_i S_j ℓ).toFinset : Set (Fin ℓ)) := by
    intro k₁ _ k₂ _ heq
    have hnd_e : elems.Nodup := finsetElems_nodup S_i
    have h1 : (⟨k₁.val, by omega⟩ : Fin elems.length) = ⟨k₂.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd_e) heq
    exact Fin.ext (congrArg (fun x : Fin elems.length => x.val) h1)
  calc (overlapVars S_i S_j ℓ).length
      = (overlapVars S_i S_j ℓ).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = ((overlapVars S_i S_j ℓ).toFinset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (S_i ∩ S_j).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun k hk =>
        hf_mem k (List.mem_toFinset.mp hk))

/-- Parity of `x` on `overlapVars S_i S_j ℓ` equals `parityOnSet (S_j ∩ S_i) (mergeSeed S_i z_out x)`. -/
theorem parity_overlapVars_eq {t ℓ : Nat} {S_i S_j : Finset (Fin t)} (hSi : S_i.card = ℓ)
    (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    parityList ((overlapVars S_i S_j ℓ).map x) =
      parityOnSet (S_j ∩ S_i) (mergeSeed S_i z_out x) := by
  let elems := finsetElems S_i
  have hlen : elems.length = ℓ := by dsimp only [elems]; rw [finsetElems_length, hSi]
  apply boolSign_injective
  rw [boolSign_parityList, boolSign_parityOnSet, List.map_map]
  have hnd : (overlapVars S_i S_j ℓ).Nodup := (List.nodup_finRange ℓ).filter _
  have hprod_list : ∀ (l : List (Fin ℓ)), l.Nodup →
      (l.map (boolSign ∘ x)).prod = ∏ k ∈ l.toFinset, boolSign (x k) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro hl
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        have ha' : a ∉ l.toFinset := by simpa using ha
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha', ih hl']
        rfl
  rw [hprod_list (overlapVars S_i S_j ℓ) hnd]
  let f : Fin ℓ → Fin t := fun k => elems[k.val]'(by omega)
  refine Finset.prod_bij (fun k _ => f k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := List.mem_toFinset.mp hk
    simp only [overlapVars, List.mem_filter, List.mem_finRange, true_and] at hk'
    have hlt : k.val < elems.length := by omega
    change (match elems[k.val]? with | some p => decide (p ∈ S_j) | none => false) = true at hk'
    rw [List.getElem?_eq_getElem hlt, decide_eq_true_eq] at hk'
    exact Finset.mem_inter.mpr ⟨hk', mem_finsetElems.mp (List.getElem_mem hlt)⟩
  · intro k₁ _ k₂ _ heq
    have hnd_e : elems.Nodup := finsetElems_nodup S_i
    have h1 : (⟨k₁.val, by omega⟩ : Fin elems.length) = ⟨k₂.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd_e) heq
    exact Fin.ext (congrArg (fun x : Fin elems.length => x.val) h1)
  · intro p hp
    obtain ⟨hpj, hpi⟩ := Finset.mem_inter.mp hp
    have hmem : p ∈ elems := mem_finsetElems.mpr hpi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    rw [List.mem_toFinset]
    simp only [overlapVars, List.mem_filter, List.mem_finRange, true_and]
    change (match elems[k]? with | some p => decide (p ∈ S_j) | none => false) = true
    rw [List.getElem?_eq_getElem hk, decide_eq_true_eq]
    exact hpj
  · intro k _
    have hlt : k.val < elems.length := by omega
    dsimp only [f, mergeSeed]
    change boolSign (x k) = boolSign (match listIndexOf elems elems[k.val] with
      | some j => if hj : j < ℓ then x ⟨j, hj⟩ else z_out elems[k.val]
      | none => z_out elems[k.val])
    rw [listIndexOf_getElem elems (finsetElems_nodup S_i) k.val hlt]
    simp [k.isLt]

/-- Pointwise decomposition of `nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j`: equals
`xor (parityOnSet (D.sets j \ D.sets i) z_out) (parityList ((overlapVars (D.sets i) (D.sets j) ℓ).map x))`. -/
theorem nisanAC0PRG_mergeSeed_eq {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (i j : Fin m) (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j =
      xor (parityOnSet (D.sets j \ D.sets i) z_out)
        (parityList ((overlapVars (D.sets i) (D.sets j) ℓ).map x)) := by
  rw [nisanAC0PRG_eq_parityOnSet, parityOnSet_inter_sdiff (D.sets j) (D.sets i),
    parity_overlapVars_eq (D.card_eq i) z_out x, Bool.xor_comm]
  congr 1
  apply boolSign_injective
  rw [boolSign_parityOnSet, boolSign_parityOnSet]
  apply Finset.prod_congr rfl
  intro p hp
  rw [mergeSeed_of_not_mem z_out x (Finset.mem_sdiff.mp hp).2]

/-- Build all `m` input wire references for Nisan's `AC⁰` predictor at hybrid index `i`:
indices `j < i` are synthesized by `emitParitySubcircuit` (each `≤ 2 ^ a` gates, depth `≤ 2`),
and indices `j ≥ i` are constant wire references `.const (r₀ j)` (`0` gates, depth `0`). -/
def buildNisanInputs {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) (i : Fin m)
    (r₀ : Fin m → Bool) (z_out : Fin t → Bool) :
    (k : Nat) → List (AC0Gate ℓ) → List (WireRef ℓ) × List (AC0Gate ℓ)
  | 0, prev => ([], prev)
  | k + 1, prev =>
      let prevRes := buildNisanInputs D i r₀ z_out k prev
      if hk : k < m then
        let j : Fin m := ⟨k, hk⟩
        if k < i.val then
          let vars := overlapVars (D.sets i) (D.sets j) ℓ
          let bias := parityOnSet (D.sets j \ D.sets i) z_out
          let sub := emitParitySubcircuit vars bias prevRes.2
          (prevRes.1 ++ [sub.1], sub.2)
        else
          (prevRes.1 ++ [.const (r₀ j)], prevRes.2)
      else
        (prevRes.1 ++ [.const false], prevRes.2)

/-- Specification of `buildNisanInputs`: for every `k ≤ m`, emits `≤ k * 2 ^ a` gates of depth
`≤ 2`, preserves well-formedness, and matches the hybrid input vector for every `j < k`. -/
theorem buildNisanInputs_spec {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) (i : Fin m)
    (r₀ : Fin m → Bool) (z_out : Fin t → Bool) :
    ∀ k : Nat, k ≤ m →
      let res := buildNisanInputs D i r₀ z_out k []
      res.1.length = k ∧
      res.2.length ≤ k * 2 ^ a ∧
      (∀ idx : Fin res.2.length, (res.2[idx.val]'idx.isLt).valid idx.val = true) ∧
      (∀ r ∈ res.1, r.valid res.2.length = true) ∧
      (∀ d ∈ gateDepths res.2, d ≤ 2) ∧
      ∀ (j : Fin m), j.val < k → ∀ x : Fin ℓ → Bool,
        (res.1.getD j.val (.const false)).eval x (evalGates x res.2 []) =
          if j.val < i.val then nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j else r₀ j := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, Nat.zero_le _, fun idx => absurd idx.isLt (Nat.not_lt_zero _),
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro hkm
      obtain ⟨hp_len, hp_sz, hp_wf, hp_val, hp_dep, hp_eval⟩ := ih (Nat.le_of_succ_le hkm)
      let prev := buildNisanInputs D i r₀ z_out k []
      have hk : k < m := Nat.lt_of_succ_le hkm
      let jk : Fin m := ⟨k, hk⟩
      by_cases hki : k < i.val
      · let vars := overlapVars (D.sets i) (D.sets jk) ℓ
        let bias := parityOnSet (D.sets jk \ D.sets i) z_out
        let sub := emitParitySubcircuit vars bias prev.2
        have hstep : buildNisanInputs D i r₀ z_out (k + 1) [] = (prev.1 ++ [sub.1], sub.2) := by
          change (if hk' : k < m then
            if k < i.val then
              (prev.1 ++ [(emitParitySubcircuit (overlapVars (D.sets i) (D.sets ⟨k, hk'⟩) ℓ)
                (parityOnSet (D.sets ⟨k, hk'⟩ \ D.sets i) z_out) prev.2).1],
               (emitParitySubcircuit (overlapVars (D.sets i) (D.sets ⟨k, hk'⟩) ℓ)
                (parityOnSet (D.sets ⟨k, hk'⟩ \ D.sets i) z_out) prev.2).2)
            else (prev.1 ++ [.const (r₀ ⟨k, hk'⟩)], prev.2)
          else (prev.1 ++ [.const false], prev.2)) = _
          simp only [hk, hki, ↓reduceDIte, ↓reduceIte]
          rfl
        dsimp only
        generalize hres : buildNisanInputs D i r₀ z_out (k + 1) [] = res
        rw [hstep] at hres
        subst hres
        dsimp only
        obtain ⟨⟨ext, hext, hext_len⟩, hs_val, hs_wf, hs_dep, hs_eval⟩ :=
          emitParitySubcircuit_spec vars bias prev.2 hp_wf hp_dep
        have hne : i ≠ jk := fun h => by
          have hv : i.val = k := congrArg Fin.val h
          omega
        have hvars_le : vars.length ≤ a :=
          le_trans (overlapVars_length_le (D.card_eq i)) (D.inter_le i jk hne)
        have hpow_le : 2 ^ vars.length ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hvars_le
        have hprev_len : prev.1.length = k := hp_len
        have hprev_sz : prev.2.length ≤ k * 2 ^ a := hp_sz
        refine ⟨by simp [hprev_len], ?_, hs_wf, ?_, hs_dep, ?_⟩
        · have hsub_len : sub.2.length = prev.2.length + ext.length := by
            dsimp only [sub]; rw [hext, List.length_append]
          rw [Nat.succ_mul]
          omega
        · intro r hr
          rcases List.mem_append.mp hr with hrp | hrs
          · exact WireRef.valid_mono (by
              have hlen_sub : sub.2.length = prev.2.length + ext.length := by
                dsimp only [sub]; rw [hext, List.length_append]
              change prev.2.length ≤ sub.2.length
              omega) (hp_val r hrp)
          · simp only [List.mem_singleton] at hrs; exact hrs ▸ hs_val
        · intro j hj x
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.1.length := by omega
            have hget_l : (prev.1 ++ [sub.1]).getD j.val (.const false) =
                prev.1.getD j.val (.const false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_p]
            have hmem_p : prev.1.getD j.val (.const false) ∈ prev.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_p, Option.getD_some]
              exact List.getElem_mem hlt_p
            rw [hget_l]
            dsimp only [sub]
            rw [hext, evalGates_append,
              WireRef.eval_stable x ext _ (by
                rw [evalGates_length, List.length_nil, Nat.zero_add]
                exact hp_val _ hmem_p)]
            exact hp_eval j hjk x
          · have hjv : j.val = k := by omega
            have hj_eq : j = jk := Fin.ext hjv
            subst hj_eq
            have hget_r : (prev.1 ++ [sub.1]).getD k (.const false) = sub.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprev_len,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            change ((prev.1 ++ [sub.1]).getD k (.const false)).eval x (evalGates x sub.2 []) = _
            rw [hget_r, hs_eval x]
            simp only [jk, hki, ↓reduceIte]
            exact (nisanAC0PRG_mergeSeed_eq D i jk z_out x).symm
      · have hstep : buildNisanInputs D i r₀ z_out (k + 1) [] =
            (prev.1 ++ [.const (r₀ jk)], prev.2) := by
          change (if hk' : k < m then
            if k < i.val then
              (prev.1 ++ [(emitParitySubcircuit (overlapVars (D.sets i) (D.sets ⟨k, hk'⟩) ℓ)
                (parityOnSet (D.sets ⟨k, hk'⟩ \ D.sets i) z_out) prev.2).1],
               (emitParitySubcircuit (overlapVars (D.sets i) (D.sets ⟨k, hk'⟩) ℓ)
                (parityOnSet (D.sets ⟨k, hk'⟩ \ D.sets i) z_out) prev.2).2)
            else (prev.1 ++ [.const (r₀ ⟨k, hk'⟩)], prev.2)
          else (prev.1 ++ [.const false], prev.2)) = _
          simp only [hk, hki, ↓reduceDIte, ↓reduceIte]
          rfl
        dsimp only
        generalize hres : buildNisanInputs D i r₀ z_out (k + 1) [] = res
        rw [hstep] at hres
        subst hres
        dsimp only
        have hprev_len : prev.1.length = k := hp_len
        have hprev_sz : prev.2.length ≤ k * 2 ^ a := hp_sz
        refine ⟨by simp [hprev_len],
          by rw [Nat.succ_mul]; exact le_trans hprev_sz (Nat.le_add_right _ _),
          hp_wf, ?_, hp_dep, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with hrp | hrs
          · exact hp_val r hrp
          · simp only [List.mem_singleton] at hrs; rw [hrs]; rfl
        · intro j hj x
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.1.length := by omega
            have hget_l : (prev.1 ++ [WireRef.const (r₀ jk)]).getD j.val (.const false) =
                prev.1.getD j.val (.const false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_p]
            rw [hget_l]
            exact hp_eval j hjk x
          · have hjv : j.val = k := by omega
            have hj_eq : j = jk := Fin.ext hjv
            subst hj_eq
            have hget_r : (prev.1 ++ [WireRef.const (r₀ jk)]).getD k (.const false) =
                .const (r₀ jk) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprev_len,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            change ((prev.1 ++ [WireRef.const (r₀ jk)]).getD k (.const false)).eval x
              (evalGates x prev.2 []) = _
            rw [hget_r]
            simp only [jk, hki, ↓reduceIte, WireRef.eval]

/-- Substitute a vector of input wire references `inRefs : Fin m → WireRef ℓ` and gate offset
`offset` into a `WireRef m`. -/
def substWireRef {m ℓ : Nat} (offset : Nat) (inRefs : Fin m → WireRef ℓ) :
    WireRef m → WireRef ℓ
  | .const b => .const b
  | .input idx pos => (inRefs idx).xorFlip (!pos)
  | .gate idx pos => .gate (idx + offset) pos

/-- Substitute `inRefs` and `offset` into an `AC0Gate m`. -/
def substAC0Gate {m ℓ : Nat} (offset : Nat) (inRefs : Fin m → WireRef ℓ) :
    AC0Gate m → AC0Gate ℓ
  | .andGate ins => .andGate (ins.map (substWireRef offset inRefs))
  | .orGate ins => .orGate (ins.map (substWireRef offset inRefs))

/-- Compose an `m`-input `AC0Circuit m` `C` on top of precomputed input subcircuits `baseGates`
and input wire references `inRefs`, optionally XORing the output with `outFlip`. -/
def composeAC0Circuit {m ℓ : Nat} (baseGates : List (AC0Gate ℓ)) (inRefs : Fin m → WireRef ℓ)
    (C : AC0Circuit m) (outFlip : Bool) : AC0Circuit ℓ :=
  let offset := baseGates.length
  let topGates := C.gates.map (substAC0Gate offset inRefs)
  ⟨baseGates ++ topGates, (substWireRef offset inRefs C.output).xorFlip outFlip⟩

/-- Soundness, well-formedness, size, and depth specification of `composeAC0Circuit`. -/
theorem composeAC0Circuit_spec {m ℓ : Nat} (baseGates : List (AC0Gate ℓ))
    (inRefs : Fin m → WireRef ℓ) (C : AC0Circuit m) (outFlip : Bool) (dBase : Nat)
    (hbase_wf : ∀ idx : Fin baseGates.length, (baseGates[idx.val]).valid idx.val = true)
    (hin_val : ∀ j : Fin m, (inRefs j).valid baseGates.length = true)
    (hbase_dep : ∀ d ∈ gateDepths baseGates, d ≤ dBase)
    (hC_wf : C.WellFormed) :
    let comp := composeAC0Circuit baseGates inRefs C outFlip
    comp.WellFormed ∧
    comp.size = baseGates.length + C.size ∧
    comp.depth ≤ C.depth + dBase ∧
    ∀ x : Fin ℓ → Bool,
      let inVec : Fin m → Bool := fun j => (inRefs j).eval x (evalGates x baseGates [])
      comp.eval x = xor (C.eval inVec) outFlip := by
  let offset := baseGates.length
  let topGates := C.gates.map (substAC0Gate offset inRefs)
  have hsubst_val : ∀ (b : Nat) (r : WireRef m), r.valid b = true →
      (substWireRef offset inRefs r).valid (offset + b) = true := by
    intro b r hr
    cases r with
    | const _ => rfl
    | input j pos =>
        rw [substWireRef, WireRef.valid_xorFlip]
        exact WireRef.valid_mono (Nat.le_add_right offset b) (hin_val j)
    | gate idx pos =>
        simp only [WireRef.valid, decide_eq_true_eq] at hr
        simp only [substWireRef, WireRef.valid, decide_eq_true_eq]
        omega
  have hwf : (composeAC0Circuit baseGates inRefs C outFlip).WellFormed := by
    constructor
    · simp only [composeAC0Circuit, WireRef.valid_xorFlip, List.length_append, List.length_map]
      exact hsubst_val C.gates.length C.output hC_wf.1
    · intro ⟨idx, hidx⟩
      simp only [composeAC0Circuit]
      by_cases h1 : idx < baseGates.length
      · rw [List.getElem_append_left h1]
        exact hbase_wf ⟨idx, h1⟩
      · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        have hlt : idx - baseGates.length < C.gates.length := by
          simp only [composeAC0Circuit, List.length_append, List.length_map] at hidx
          omega
        simp only [List.getElem_map]
        have hv := hC_wf.2 ⟨idx - baseGates.length, hlt⟩
        have hidx_eq : offset + (idx - baseGates.length) = idx := by dsimp only [offset]; omega
        cases hg : C.gates[idx - baseGates.length]'hlt with
        | andGate ins | orGate ins =>
            rw [hg] at hv
            simp only [AC0Gate.valid, List.all_eq_true] at hv
            simp only [substAC0Gate, AC0Gate.valid, List.all_eq_true, List.mem_map]
            rintro _ ⟨r, hr, rfl⟩
            rw [← hidx_eq]
            exact hsubst_val _ r (hv r hr)
  -- Depth bound: every top gate `k` has depth `≤ (gateDepths C.gates).getD k 0 + dBase`.
  have hin_dep : ∀ (j : Fin m) (ds : List Nat),
      (∀ d ∈ ds, d ≤ dBase) → (inRefs j).depthOf ds ≤ dBase := by
    intro j ds hds
    cases hr : inRefs j with
    | const _ | input _ _ => exact Nat.zero_le _
    | gate idx _ =>
        dsimp only [WireRef.depthOf]
        by_cases hlt : idx < ds.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hds _ (List.getElem_mem hlt)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            Option.getD_none]
          exact Nat.zero_le _
  have hdep_prefix : ∀ (k : Nat), k ≤ C.gates.length →
      ∀ (j : Nat), j < k →
        (gateDepthsFrom (topGates.take k) (gateDepths baseGates)).getD (offset + j) 0 ≤
          (gateDepthsFrom (C.gates.take k) []).getD j 0 + dBase := by
    intro k
    induction k with
    | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk
        have hklt : k < C.gates.length := Nat.lt_of_succ_le hk
        have htake_top : topGates.take (k + 1) = topGates.take k ++ [topGates[k]'(by simpa [topGates] using hklt)] :=
          List.take_succ_eq_append_getElem (by simpa [topGates] using hklt)
        have htake_C : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hklt] :=
          List.take_succ_eq_append_getElem hklt
        intro j hj
        by_cases hjk : j < k
        · have hlen1 : (gateDepthsFrom (topGates.take k) (gateDepths baseGates)).length = offset + k := by
            unfold gateDepths; rw [gateDepthsFrom_length, gateDepthsFrom_length]
            simp [offset, topGates, Nat.min_eq_left (Nat.le_of_lt hklt)]
          have hlen2 : (gateDepthsFrom (C.gates.take k) []).length = k := by
            rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take,
              Nat.min_eq_left (Nat.le_of_lt hklt)]
          rw [htake_top, htake_C, gateDepthsFrom_append, gateDepthsFrom_append]
          rw [gateDepthsFrom_getD_lt [topGates[k]'(by simpa [topGates] using hklt)] _
                (by rw [hlen1]; omega),
              gateDepthsFrom_getD_lt [C.gates[k]'hklt] _ (by rw [hlen2]; omega)]
          exact ih (Nat.le_of_succ_le hk) j hjk
        · have hjeq : j = k := by omega
          subst j
          have hlen_base : (gateDepths baseGates).length = offset := by
            unfold gateDepths; rw [gateDepthsFrom_length]; simp [offset]
          have hlt_take : k < (topGates.take (k + 1)).length := by
            rw [List.length_take, Nat.min_eq_left]; omega; simpa [topGates] using hk
          have hlt_takeC : k < (C.gates.take (k + 1)).length := by
            rw [List.length_take, Nat.min_eq_left hk]; omega
          have h1 := gateDepthsFrom_getD_eq (topGates.take (k + 1)) (gateDepths baseGates) hlt_take
          have h2 := gateDepthsFrom_getD_eq (C.gates.take (k + 1)) [] hlt_takeC
          rw [hlen_base] at h1
          simp only [List.length_nil, Nat.zero_add] at h2
          rw [h1, h2]
          simp only [List.getElem_take, List.take_take, Nat.min_eq_left (Nat.le_succ k)]
          have htop_k : topGates[k]'(by simpa [topGates] using hklt) =
              substAC0Gate offset inRefs (C.gates[k]'hklt) := by
            simp [topGates]
          rw [htop_k]
          have hv := hC_wf.2 ⟨k, hklt⟩
          have hstep_wire : ∀ r : WireRef m, r.valid k = true →
              (substWireRef offset inRefs r).depthOf
                (gateDepthsFrom (topGates.take k) (gateDepths baseGates)) ≤
              r.depthOf (gateDepthsFrom (C.gates.take k) []) + dBase := by
            intro r hr
            cases r with
            | const _ => simp [substWireRef, WireRef.depthOf]
            | input j pos =>
                rw [substWireRef, WireRef.depthOf_xorFlip, WireRef.depthOf, Nat.zero_add]
                rw [WireRef.depthOf_stable (topGates.take k) (gateDepths baseGates)
                  (by rw [hlen_base]; exact hin_val j)]
                exact hin_dep j (gateDepths baseGates) hbase_dep
            | gate idx pos =>
                simp only [WireRef.valid, decide_eq_true_eq] at hr
                simp only [substWireRef, WireRef.depthOf]
                rw [Nat.add_comm idx offset]
                exact ih (Nat.le_of_succ_le hk) idx hr
          cases hg : C.gates[k]'hklt with
          | andGate ins | orGate ins =>
              rw [hg] at hv
              simp only [AC0Gate.valid, List.all_eq_true] at hv
              simp only [substAC0Gate, AC0Gate.depthOf]
              have hfold : (ins.map (substWireRef offset inRefs)).foldl
                  (fun acc r => max acc (r.depthOf
                    (gateDepthsFrom (topGates.take k) (gateDepths baseGates)))) 0 ≤
                  ins.foldl (fun acc r => max acc (r.depthOf (gateDepthsFrom (C.gates.take k) []))) 0
                    + dBase := by
                apply foldl_max_map_le (Nat.zero_le _)
                intro r' hr'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                have hle1 := hstep_wire r (hv r hr)
                have hle2 := mem_le_foldl_max_map (f := WireRef.depthOf (gateDepthsFrom (C.gates.take k) []))
                  hr 0
                omega
              omega
  have hdepth : (composeAC0Circuit baseGates inRefs C outFlip).depth ≤ C.depth + dBase := by
    unfold AC0Circuit.depth gateDepths
    simp only [composeAC0Circuit]
    apply foldl_max_le_of_forall (Nat.zero_le _)
    intro d hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    let dsAll := gateDepthsFrom (baseGates ++ topGates) []
    have hlen_tot : dsAll.length = offset + C.gates.length := by
      dsimp only [dsAll]
      rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_append,
        List.length_map]
    have hget_eq : dsAll[idx]'hidx = dsAll.getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    change dsAll[idx]'hidx ≤ C.depth + dBase
    rw [hget_eq]
    dsimp only [dsAll]
    rw [gateDepthsFrom_append]
    by_cases h1 : idx < offset
    · have hlen_b : (gateDepthsFrom baseGates []).length = offset := by
        rw [gateDepthsFrom_length]; simp [offset]
      rw [gateDepthsFrom_getD_lt topGates _ (by omega)]
      let dsB := gateDepths baseGates
      have hidx_b : idx < dsB.length := by dsimp only [dsB, gateDepths]; omega
      have hm := hbase_dep (dsB[idx]'hidx_b) (List.getElem_mem hidx_b)
      change dsB.getD idx 0 ≤ C.depth + dBase
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_b, Option.getD_some]
      omega
    · have hj : idx - offset < C.gates.length := by
        dsimp only [dsAll, topGates, offset] at hlen_tot ⊢; omega
      have hidx_eq : offset + (idx - offset) = idx := by omega
      have hpre := hdep_prefix C.gates.length le_rfl (idx - offset) hj
      rw [List.take_length, List.take_of_length_le (by simp [topGates]), hidx_eq] at hpre
      have hC_le : (gateDepthsFrom C.gates []).getD (idx - offset) 0 ≤ C.depth := by
        unfold AC0Circuit.depth gateDepths
        have hltC : idx - offset < (gateDepthsFrom C.gates []).length := by
          rw [gateDepthsFrom_length]; simp [hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltC, Option.getD_some]
        exact mem_le_foldl_max (List.getElem_mem hltC) 0
      unfold gateDepths at hpre
      omega
  -- Semantics verification: by strong induction on `k ≤ C.gates.length`, wire `offset + j`
  -- evaluates identically to wire `j` of `C` on `inVec`.
  have heval : ∀ x : Fin ℓ → Bool,
      let inVec : Fin m → Bool := fun j => (inRefs j).eval x (evalGates x baseGates [])
      (composeAC0Circuit baseGates inRefs C outFlip).eval x = xor (C.eval inVec) outFlip := by
    intro x inVec
    have hgate_eq : ∀ k : Nat, k ≤ C.gates.length →
        ∀ j : Nat, j < k →
          (evalGates x (topGates.take k) (evalGates x baseGates [])).getD (offset + j) false =
            (evalGates inVec (C.gates.take k) []).getD j false := by
      intro k
      induction k with
      | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | succ k ih =>
          intro hk
          have hklt : k < C.gates.length := Nat.lt_of_succ_le hk
          have htake_top : topGates.take (k + 1) =
              topGates.take k ++ [topGates[k]'(by simpa [topGates] using hklt)] :=
            List.take_succ_eq_append_getElem (by simpa [topGates] using hklt)
          have htake_C : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hklt] :=
            List.take_succ_eq_append_getElem hklt
          intro j hj
          by_cases hjk : j < k
          · have hlen1 : (evalGates x (topGates.take k) (evalGates x baseGates [])).length =
                offset + k := by
              rw [evalGates_length, evalGates_length]
              simp [offset, topGates, Nat.min_eq_left (Nat.le_of_lt hklt)]
            have hlen2 : (evalGates inVec (C.gates.take k) []).length = k := by
              rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take,
                Nat.min_eq_left (Nat.le_of_lt hklt)]
            rw [htake_top, htake_C, evalGates_append, evalGates_append]
            rw [evalGates_getD_lt x [topGates[k]'(by simpa [topGates] using hklt)] _
                  (by rw [hlen1]; omega),
                evalGates_getD_lt inVec [C.gates[k]'hklt] _ (by rw [hlen2]; omega)]
            exact ih (Nat.le_of_succ_le hk) j hjk
          · have hjeq : j = k := by omega
            subst j
            have hlen_base : (evalGates x baseGates []).length = offset := by
              rw [evalGates_length, List.length_nil, Nat.zero_add]
            have hlt_take : k < (topGates.take (k + 1)).length := by
              rw [List.length_take, Nat.min_eq_left]; omega; simpa [topGates] using hk
            have hlt_takeC : k < (C.gates.take (k + 1)).length := by
              rw [List.length_take, Nat.min_eq_left hk]; omega
            have h1 := evalGates_getD_eq x (topGates.take (k + 1)) (evalGates x baseGates []) hlt_take
            have h2 := evalGates_getD_eq inVec (C.gates.take (k + 1)) [] hlt_takeC
            rw [hlen_base] at h1
            simp only [List.length_nil, Nat.zero_add] at h2
            rw [h1, h2]
            simp only [List.getElem_take, List.take_take, Nat.min_eq_left (Nat.le_succ k)]
            have htop_k : topGates[k]'(by simpa [topGates] using hklt) =
                substAC0Gate offset inRefs (C.gates[k]'hklt) := by simp [topGates]
            rw [htop_k]
            have hv := hC_wf.2 ⟨k, hklt⟩
            have hwire_eq : ∀ r : WireRef m, r.valid k = true →
                (substWireRef offset inRefs r).eval x
                  (evalGates x (topGates.take k) (evalGates x baseGates [])) =
                r.eval inVec (evalGates inVec (C.gates.take k) []) := by
              intro r hr
              cases r with
              | const _ => rfl
              | input j pos =>
                  rw [substWireRef, WireRef.eval_xorFlip,
                    WireRef.eval_stable x (topGates.take k) (evalGates x baseGates [])
                      (by rw [hlen_base]; exact hin_val j)]
                  dsimp only [WireRef.eval, inVec]
                  cases pos <;> cases (inRefs j).eval x (evalGates x baseGates []) <;> simp
              | gate idx pos =>
                  simp only [WireRef.valid, decide_eq_true_eq] at hr
                  simp only [substWireRef, WireRef.eval]
                  rw [Nat.add_comm idx offset, ih (Nat.le_of_succ_le hk) idx hr]
            cases hg : C.gates[k]'hklt with
            | andGate ins =>
                rw [hg] at hv
                simp only [AC0Gate.valid, List.all_eq_true] at hv
                simp only [substAC0Gate, AC0Gate.eval, List.all_map, Function.comp_def]
                apply list_all_congr; intro r hr; exact hwire_eq r (hv r hr)
            | orGate ins =>
                rw [hg] at hv
                simp only [AC0Gate.valid, List.all_eq_true] at hv
                simp only [substAC0Gate, AC0Gate.eval, List.any_map, Function.comp_def]
                apply list_any_congr; intro r hr; exact hwire_eq r (hv r hr)
    simp only [AC0Circuit.eval, composeAC0Circuit, WireRef.eval_xorFlip, evalGates_append]
    congr 1
    have hlen_base : (evalGates x baseGates []).length = offset := by
      rw [evalGates_length, List.length_nil, Nat.zero_add]
    have hfull := hgate_eq C.gates.length le_rfl
    rw [List.take_length, List.take_of_length_le (by simp [topGates])] at hfull
    cases hout : C.output with
    | const _ => rfl
    | input j pos =>
        rw [substWireRef, WireRef.eval_xorFlip,
          WireRef.eval_stable x topGates (evalGates x baseGates [])
            (by rw [hlen_base]; exact hin_val j)]
        dsimp only [WireRef.eval, inVec]
        cases pos <;> cases (inRefs j).eval x (evalGates x baseGates []) <;> simp
    | gate idx pos =>
        have hv := hC_wf.1
        rw [hout] at hv
        simp only [WireRef.valid, decide_eq_true_eq] at hv
        simp only [substWireRef, WireRef.eval]
        rw [Nat.add_comm idx offset, hfull idx hv]
  refine ⟨hwf, ?_, hdepth, heval⟩
  simp [composeAC0Circuit, AC0Circuit.size]

/-- **Nisan (`1991`) `AC⁰` Hybrid-to-Predictor Reduction (`nisan91_distinguisher_to_ac0_parity_approx`):**
Given any well-formed `AC0Circuit m` `C` (`m ≥ 1`) of depth `≤ d` and size `≤ S` and any
`(ℓ, a)`-design `D : NisanDesign m t ℓ a`, there exists a well-formed `AC0Circuit ℓ` `P` of
depth `≤ d + 2` and size `≤ S + m * 2 ^ a` that correlates with `PARITY_ℓ` by at least
`distAdv (nisanAC0PRG D) C.eval / m`. -/
theorem nisan91_distinguisher_to_ac0_parity_approx {m t ℓ a d S : Nat} (hm : 1 ≤ m)
    (D : NisanDesign m t ℓ a) (C : AC0Circuit m) (hwf : C.WellFormed)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ S) :
    ∃ P : AC0Circuit ℓ, P.WellFormed ∧ P.depth ≤ d + 2 ∧ P.size ≤ S + m * 2 ^ a ∧
      distAdv (nisanAC0PRG D) C.eval / (m : ℚ) ≤
        unifProb (fun x : Fin ℓ → Bool => P.eval x == parityVec x) - (1 : ℚ) / 2 := by
  obtain ⟨i, flip, r₀, hyao⟩ := yao_hybrid_next_bit_predictor hm (nisanAC0PRG D) C.eval
  let Q : (Fin t → Bool) → Bool := fun z =>
    nextBitPred C.eval flip i r₀ (nisanAC0PRG D z) == nisanAC0PRG D z i
  have hQ_eq : genProb (nisanAC0PRG D) (fun y => nextBitPred C.eval flip i r₀ y == y i) =
      unifProb Q := rfl
  obtain ⟨z_out, hz⟩ := exists_fixed_outside_ge_prob (D.card_eq i) Q
  obtain ⟨hblen, hbsz, hbwf, hbval, hbdep, hbeval⟩ :=
    buildNisanInputs_spec D i r₀ z_out m le_rfl
  let built := buildNisanInputs D i r₀ z_out m []
  let inRefs : Fin m → WireRef ℓ := fun j => built.1.getD j.val (.const false)
  have hin_val : ∀ j : Fin m, (inRefs j).valid built.2.length = true := by
    intro j
    have hlt : j.val < built.1.length := by dsimp only [built]; omega
    have hmem : built.1.getD j.val (.const false) ∈ built.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact hbval _ hmem
  let outFlip := xor flip (!(r₀ i))
  let P := composeAC0Circuit built.2 inRefs C outFlip
  obtain ⟨hP_wf, hP_sz, hP_dep, hP_eval⟩ :=
    composeAC0Circuit_spec built.2 inRefs C outFlip 2 hbwf hin_val hbdep hwf
  refine ⟨P, hP_wf, le_trans hP_dep (by omega), ?_, ?_⟩
  · rw [hP_sz]
    dsimp only [built] at hbsz ⊢
    omega
  have hagree_eq : ∀ x : Fin ℓ → Bool,
      (P.eval x == parityVec x) = Q (mergeSeed (D.sets i) z_out x) := by
    intro x
    have h1 := hP_eval x
    have hvec : (fun j : Fin m => (inRefs j).eval x (evalGates x built.2 [])) =
        (fun j : Fin m => if j.val < i.val then
          nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j else r₀ j) := by
      funext j
      exact hbeval j j.isLt x
    have hpar : nisanAC0PRG D (mergeSeed (D.sets i) z_out x) i = parityVec x := by
      rw [nisanAC0PRG_eq_parityOnSet, parityOnSet_mergeSeed (D.card_eq i)]
    dsimp only [Q, nextBitPred]
    rw [hpar]
    congr 1
    dsimp only [P] at h1 ⊢
    rw [h1, hvec]
    dsimp only [outFlip]
    have hbool : ∀ a b c : Bool, xor a (xor b (!c)) = if xor a b then c else !c := by decide
    exact hbool _ _ _
  have hprob_eq : unifProb (fun x : Fin ℓ → Bool => P.eval x == parityVec x) =
      unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed (D.sets i) z_out x)) := by
    congr 1; funext x; exact hagree_eq x
  rw [hprob_eq]
  rw [hQ_eq] at hyao
  linarith

end NisanReduction

/-! ## Section 3: Deduplicated Unrolling to `AC0Formula` and Formula-Level Collapse -/

section UnrollingAndFormulaCollapse

/-- Deduplicate a list preserving membership while guaranteeing `Nodup`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
      let rest := dedupList as
      if a ∈ rest then rest else a :: rest

/-- `dedupList l` is duplicate-free. -/
theorem dedupList_nodup {α : Type} [DecidableEq α] : ∀ l : List α, (dedupList l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
      dsimp only [dedupList]
      split_ifs with h
      · exact dedupList_nodup as
      · exact List.nodup_cons.mpr ⟨h, dedupList_nodup as⟩

/-- Membership in `dedupList l` coincides with membership in `l`. -/
@[simp] theorem mem_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ dedupList l ↔ x ∈ l
  | [], _ => by simp [dedupList]
  | a :: as, x => by
      dsimp only [dedupList]
      split_ifs with h
      · rw [mem_dedupList as x]
        constructor
        · intro hx; exact List.mem_cons_of_mem a hx
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (mem_dedupList as x).mp h
          · exact hx'
      · simp [mem_dedupList as x]

/-- `List.all` is invariant under `dedupList`. -/
theorem all_dedupList {α : Type} [DecidableEq α] (l : List α) (p : α → Bool) :
    (dedupList l).all p = l.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h x hx; exact h x ((mem_dedupList l x).mpr hx)
  · intro h x hx; exact h x ((mem_dedupList l x).mp hx)

/-- `List.any` is invariant under `dedupList`. -/
theorem any_dedupList {α : Type} [DecidableEq α] (l : List α) (p : α → Bool) :
    (dedupList l).any p = l.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hpx⟩; exact ⟨x, (mem_dedupList l x).mp hx, hpx⟩
  · rintro ⟨x, hx, hpx⟩; exact ⟨x, (mem_dedupList l x).mpr hx, hpx⟩

/-- Unroll a `WireRef n` of an `AC0Circuit n` with polarity `neg` and fuel `fuel` into a
`RazTalAC0FourierTailCore.AC0Formula n` (using De Morgan's laws and deduplicated fan-in). -/
def unrollWire {n : Nat} (C : AC0Circuit n) : Nat → Bool → WireRef n → AC0Formula n
  | _, neg, .const b => .dt (.leaf (xor b neg))
  | _, neg, .input idx pos =>
      .dt (.branch idx (.leaf (xor (!pos) neg)) (.leaf (xor pos neg)))
  | 0, _, .gate _ _ => .dt (.leaf false)
  | fuel + 1, neg, .gate idx pos =>
      let effNeg := xor (!pos) neg
      match C.gates[idx]? with
      | none => .dt (.leaf false)
      | some (.andGate ins) =>
          if effNeg then .or ((dedupList ins).map (unrollWire C fuel true))
          else .and ((dedupList ins).map (unrollWire C fuel false))
      | some (.orGate ins) =>
          if effNeg then .and ((dedupList ins).map (unrollWire C fuel true))
          else .or ((dedupList ins).map (unrollWire C fuel false))

/-- Unroll a full `AC0Circuit n` into an `AC0Formula n`. -/
def AC0Circuit.toFormula {n : Nat} (C : AC0Circuit n) : AC0Formula n :=
  unrollWire C C.gates.length false C.output

/-- Number of `.gate idx pos` references in a duplicate-free list valid at bound `S` is at most
`2 * S`. -/
theorem card_gate_refs_le {n S : Nat} {l : List (WireRef n)} (hnd : l.Nodup)
    (hval : ∀ r ∈ l, r.valid S = true) :
    (l.filter fun r => match r with | .gate _ _ => true | _ => false).length ≤ 2 * S := by
  let gList := l.filter fun r => match r with | .gate _ _ => true | _ => false
  have hg_nd : gList.Nodup := hnd.filter _
  let box : Finset (Nat × Bool) := (Finset.range S) ×ˢ ({false, true} : Finset Bool)
  let proj : WireRef n → Nat × Bool := fun r =>
    match r with
    | .gate idx pos => (idx, pos)
    | _ => (0, false)
  have hmaps : ∀ r ∈ gList.toFinset, proj r ∈ box := by
    intro r hr
    have hrm := List.mem_toFinset.mp hr
    obtain ⟨hrl, hrg⟩ := List.mem_filter.mp hrm
    cases r with
    | const _ | input _ _ => simp at hrg
    | gate idx pos =>
        have hlt := hval (.gate idx pos) hrl
        simp only [WireRef.valid, decide_eq_true_eq] at hlt
        simp only [proj, box, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨hlt, by cases pos <;> simp⟩
  have hinj : Set.InjOn proj (gList.toFinset : Set (WireRef n)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hr₁)).2
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hr₂)).2
    cases r₁ with
    | const _ | input _ _ => simp at h1
    | gate i₁ p₁ =>
        cases r₂ with
        | const _ | input _ _ => simp at h2
        | gate i₂ p₂ =>
            simp only [proj, Prod.mk.injEq] at heq
            rw [heq.1, heq.2]
  have hbox_card : box.card = 2 * S := by
    simp only [box, Finset.card_product, Finset.card_range]
    have h2 : ({false, true} : Finset Bool).card = 2 := by decide
    rw [h2, mul_comm]
  calc gList.length
      = gList.toFinset.card := (List.toFinset_card_of_nodup hg_nd).symm
    _ = (gList.toFinset.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = 2 * S := hbox_card

/-- Sum over a list splitting into elements matching a predicate and elements where `f = 0`. -/
theorem list_sum_le_filter_mul {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (M : Nat)
    (hzero : ∀ a ∈ l, p a = false → f a = 0)
    (hbound : ∀ a ∈ l, p a = true → f a ≤ M) :
    (l.map f).sum ≤ (l.filter p).length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ih' := ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))
        (fun x hx => hbound x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hp : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hzero a List.mem_cons_self hp, Nat.zero_add]
          exact ih'
      | true =>
          simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          have hfa := hbound a List.mem_cons_self hp
          rw [Nat.add_comm ((as.filter p).length * M) M]
          exact Nat.add_le_add hfa ih'

/-- Complete specification of `unrollWire`: exact semantics, depth, bottom width `≤ 1`, and
gate count `≤ (2 * C.size + 1) ^ depth` (independent of input dimension `n`). -/
theorem unrollWire_spec {n : Nat} {C : AC0Circuit n} (hwf : C.WellFormed) :
    ∀ (fuel : Nat), fuel ≤ C.gates.length → ∀ (neg : Bool) (r : WireRef n),
      r.valid fuel = true →
      (∀ x : Fin n → Bool,
        (unrollWire C fuel neg r).eval x = xor (r.eval x (evalGates x C.gates [])) neg) ∧
      (unrollWire C fuel neg r).depth ≤ r.depthOf (gateDepths C.gates) ∧
      (unrollWire C fuel neg r).bottomWidth ≤ 1 ∧
      (unrollWire C fuel neg r).gateCount ≤
        (2 * C.size + 1) ^ (r.depthOf (gateDepths C.gates)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ neg r hr
      cases r with
      | const b =>
          refine ⟨fun _ => by simp [unrollWire, WireRef.eval, DecisionTree.eval],
            by simp [unrollWire], by simp [unrollWire, DecisionTree.depth], by simp [unrollWire]⟩
      | input idx pos =>
          refine ⟨fun x => ?_, by simp [unrollWire], by simp [unrollWire, DecisionTree.depth],
            by simp [unrollWire]⟩
          simp only [unrollWire, AC0Formula.eval_dt, DecisionTree.eval, WireRef.eval]
          cases pos <;> cases x idx <;> cases neg <;> rfl
      | gate idx pos =>
          simp [WireRef.valid] at hr
  | succ fuel ih =>
      intro hfuel neg r hr
      cases r with
      | const b =>
          refine ⟨fun _ => by simp [unrollWire, WireRef.eval, DecisionTree.eval],
            by simp [unrollWire], by simp [unrollWire, DecisionTree.depth], by simp [unrollWire]⟩
      | input idx pos =>
          refine ⟨fun x => ?_, by simp [unrollWire], by simp [unrollWire, DecisionTree.depth],
            by simp [unrollWire]⟩
          simp only [unrollWire, AC0Formula.eval_dt, DecisionTree.eval, WireRef.eval]
          cases pos <;> cases x idx <;> cases neg <;> rfl
      | gate idx pos =>
          simp only [WireRef.valid, decide_eq_true_eq] at hr
          have hidx : idx < C.gates.length := by omega
          have hvalid_g := hwf.2 ⟨idx, hidx⟩
          have hdep_eq : (WireRef.gate (n := n) idx pos).depthOf (gateDepths C.gates) =
              (C.gates[idx]'hidx).depthOf (gateDepths C.gates) := by
            unfold WireRef.depthOf
            exact gateDepths_getD_full hwf hidx
          have hval_eval : ∀ x : Fin n → Bool,
              (WireRef.gate idx pos).eval x (evalGates x C.gates []) =
                xor ((C.gates[idx]'hidx).eval x (evalGates x C.gates [])) (!pos) := by
            intro x
            simp only [WireRef.eval, evalGates_getD_full hwf x hidx]
            cases pos <;> cases (C.gates[idx]'hidx).eval x (evalGates x C.gates []) <;> rfl
          have hfuel_le : fuel ≤ C.gates.length := Nat.le_of_succ_le hfuel
          have hvalid_sub : ∀ (ins : List (WireRef n)), (∀ s ∈ ins, s.valid idx = true) →
              ∀ s ∈ dedupList ins, s.valid fuel = true := by
            intro ins hins s hs
            exact WireRef.valid_mono (by omega) (hins s ((mem_dedupList ins s).mp hs))
          -- Helper for both `andGate` and `orGate` branches.
          have hbranch_bounds : ∀ (ins : List (WireRef n)) (bneg : Bool)
              (hins : ∀ s ∈ ins, s.valid idx = true),
              let children := (dedupList ins).map (unrollWire C fuel bneg)
              let maxDep := ins.foldl (fun acc s => max acc (s.depthOf (gateDepths C.gates))) 0
              (children.map AC0Formula.depth).foldr max 0 ≤ maxDep ∧
              (children.map AC0Formula.bottomWidth).foldr max 0 ≤ 1 ∧
              1 + (children.map AC0Formula.gateCount).sum ≤ (2 * C.size + 1) ^ (1 + maxDep) := by
            intro ins bneg hins children maxDep
            have hsub := hvalid_sub ins hins
            have hdep_child : ∀ f ∈ children.map AC0Formula.depth, f ≤ maxDep := by
              intro f hf
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
              have hs_ih := ih hfuel_le bneg s (hsub s hs)
              have hs_in : s ∈ ins := (mem_dedupList ins s).mp hs
              have hle := mem_le_foldl_max_map
                (f := WireRef.depthOf (gateDepths C.gates)) hs_in 0
              exact le_trans hs_ih.2.1 hle
            have hbw_child : ∀ f ∈ children.map AC0Formula.bottomWidth, f ≤ 1 := by
              intro f hf
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
              exact (ih hfuel_le bneg s (hsub s hs)).2.2.1
            have hgc_sum : (children.map AC0Formula.gateCount).sum ≤
                2 * C.size * (2 * C.size + 1) ^ maxDep := by
              have hmap : children.map AC0Formula.gateCount =
                  (dedupList ins).map (fun s => (unrollWire C fuel bneg s).gateCount) := by
                simp [children, List.map_map, Function.comp_def]
              rw [hmap]
              let isGate : WireRef n → Bool := fun s =>
                match s with | .gate _ _ => true | _ => false
              have hzero : ∀ s ∈ dedupList ins, isGate s = false →
                  (unrollWire C fuel bneg s).gateCount = 0 := by
                intro s _ hsg
                cases s with
                | const _ => simp [unrollWire]
                | input _ _ => simp [unrollWire]
                | gate _ _ => simp [isGate] at hsg
              have hbound : ∀ s ∈ dedupList ins, isGate s = true →
                  (unrollWire C fuel bneg s).gateCount ≤ (2 * C.size + 1) ^ maxDep := by
                intro s hs _
                have hs_ih := ih hfuel_le bneg s (hsub s hs)
                have hs_in : s ∈ ins := (mem_dedupList ins s).mp hs
                have hle := mem_le_foldl_max_map
                  (f := WireRef.depthOf (gateDepths C.gates)) hs_in 0
                exact le_trans hs_ih.2.2.2 (Nat.pow_le_pow_right (by omega) hle)
              have h1 := list_sum_le_filter_mul (dedupList ins) isGate
                (fun s => (unrollWire C fuel bneg s).gateCount) ((2 * C.size + 1) ^ maxDep)
                hzero hbound
              have h2 : ((dedupList ins).filter isGate).length ≤ 2 * C.size :=
                card_gate_refs_le (S := C.size) (dedupList_nodup ins)
                  (fun s hs => WireRef.valid_mono (by unfold AC0Circuit.size; omega)
                    (hins s ((mem_dedupList ins s).mp hs)))
              exact le_trans h1 (Nat.mul_le_mul_right _ h2)
            refine ⟨foldr_max_le hdep_child, foldr_max_le hbw_child, ?_⟩
            have hpow_pos : 1 ≤ (2 * C.size + 1) ^ maxDep := Nat.one_le_pow maxDep _ (by omega)
            rw [Nat.add_comm 1 maxDep, pow_succ]
            have hmul : (2 * C.size + 1) ^ maxDep * (2 * C.size + 1) =
                2 * C.size * (2 * C.size + 1) ^ maxDep + (2 * C.size + 1) ^ maxDep := by ring
            omega
          simp only [unrollWire, List.getElem?_eq_getElem hidx]
          cases hg : C.gates[idx]'hidx with
          | andGate ins =>
              rw [hg] at hvalid_g hdep_eq
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_g
              simp only [AC0Gate.depthOf] at hdep_eq
              cases heff : xor (!pos) neg with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hb := hbranch_bounds ins false hvalid_g
                  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
                  · simp only [AC0Formula.eval_and, List.all_map, Function.comp_def]
                    have hcongr : (dedupList ins).all (fun s => (unrollWire C fuel false s).eval x) =
                        (dedupList ins).all (WireRef.eval x (evalGates x C.gates [])) := by
                      apply list_all_congr; intro s hs
                      simpa using (ih hfuel_le false s (hvalid_sub ins hvalid_g s hs)).1 x
                    rw [hcongr, all_dedupList, hval_eval x, hg, AC0Gate.eval, Bool.xor_assoc, heff,
                      Bool.xor_false]
                  · rw [hdep_eq]; simp only [AC0Formula.depth]; exact Nat.add_le_add_left hb.1 1
                  · simp only [AC0Formula.bottomWidth]; exact hb.2.1
                  · rw [hdep_eq]; simp only [AC0Formula.gateCount]; exact hb.2.2
              | true =>
                  simp only [↓reduceIte]
                  have hb := hbranch_bounds ins true hvalid_g
                  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
                  · simp only [AC0Formula.eval_or, List.any_map, Function.comp_def]
                    have hcongr : (dedupList ins).any (fun s => (unrollWire C fuel true s).eval x) =
                        (dedupList ins).any (fun s => !(s.eval x (evalGates x C.gates []))) := by
                      apply list_any_congr; intro s hs
                      simpa using (ih hfuel_le true s (hvalid_sub ins hvalid_g s hs)).1 x
                    rw [hcongr, any_dedupList, hval_eval x, hg, AC0Gate.eval, Bool.xor_assoc, heff,
                      Bool.xor_true]
                    rw [Bool.eq_iff_iff, List.any_eq_true]
                    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.all_eq_true,
                      Classical.not_forall, exists_prop]
                  · rw [hdep_eq]; simp only [AC0Formula.depth]; exact Nat.add_le_add_left hb.1 1
                  · simp only [AC0Formula.bottomWidth]; exact hb.2.1
                  · rw [hdep_eq]; simp only [AC0Formula.gateCount]; exact hb.2.2
          | orGate ins =>
              rw [hg] at hvalid_g hdep_eq
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_g
              simp only [AC0Gate.depthOf] at hdep_eq
              cases heff : xor (!pos) neg with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hb := hbranch_bounds ins false hvalid_g
                  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
                  · simp only [AC0Formula.eval_or, List.any_map, Function.comp_def]
                    have hcongr : (dedupList ins).any (fun s => (unrollWire C fuel false s).eval x) =
                        (dedupList ins).any (WireRef.eval x (evalGates x C.gates [])) := by
                      apply list_any_congr; intro s hs
                      simpa using (ih hfuel_le false s (hvalid_sub ins hvalid_g s hs)).1 x
                    rw [hcongr, any_dedupList, hval_eval x, hg, AC0Gate.eval, Bool.xor_assoc, heff,
                      Bool.xor_false]
                  · rw [hdep_eq]; simp only [AC0Formula.depth]; exact Nat.add_le_add_left hb.1 1
                  · simp only [AC0Formula.bottomWidth]; exact hb.2.1
                  · rw [hdep_eq]; simp only [AC0Formula.gateCount]; exact hb.2.2
              | true =>
                  simp only [↓reduceIte]
                  have hb := hbranch_bounds ins true hvalid_g
                  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
                  · simp only [AC0Formula.eval_and, List.all_map, Function.comp_def]
                    have hcongr : (dedupList ins).all (fun s => (unrollWire C fuel true s).eval x) =
                        (dedupList ins).all (fun s => !(s.eval x (evalGates x C.gates []))) := by
                      apply list_all_congr; intro s hs
                      simpa using (ih hfuel_le true s (hvalid_sub ins hvalid_g s hs)).1 x
                    rw [hcongr, all_dedupList, hval_eval x, hg, AC0Gate.eval, Bool.xor_assoc, heff,
                      Bool.xor_true]
                    rw [Bool.eq_iff_iff, List.all_eq_true]
                    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
                      not_exists, not_and]
                  · rw [hdep_eq]; simp only [AC0Formula.depth]; exact Nat.add_le_add_left hb.1 1
                  · simp only [AC0Formula.bottomWidth]; exact hb.2.1
                  · rw [hdep_eq]; simp only [AC0Formula.gateCount]; exact hb.2.2

/-- Soundness, depth, bottom-width, and gate-count bounds for `AC0Circuit.toFormula`. -/
theorem AC0Circuit.toFormula_spec {n : Nat} (C : AC0Circuit n) (hwf : C.WellFormed) :
    (∀ x : Fin n → Bool, C.toFormula.eval x = C.eval x) ∧
    C.toFormula.depth ≤ C.depth ∧
    C.toFormula.bottomWidth ≤ 1 ∧
    C.toFormula.gateCount ≤ (2 * C.size + 1) ^ C.depth := by
  have h := unrollWire_spec hwf C.gates.length le_rfl false C.output hwf.1
  have hdep := WireRef.depthOf_le_circuit_depth C (r := C.output)
  refine ⟨fun x => by simpa [AC0Circuit.toFormula, AC0Circuit.eval] using h.1 x,
    le_trans h.2.1 hdep, h.2.2.1,
    le_trans h.2.2.2 (Nat.pow_le_pow_right (by omega) hdep)⟩

/-- Parity decision tree of depth `vars.length` computing `x ↦ xor target (parityList (vars.map x))`. -/
def parityDT {ℓ : Nat} : List (Fin ℓ) → Bool → DecisionTree ℓ
  | [], target => .leaf target
  | v :: vs, target => .branch v (parityDT vs target) (parityDT vs (!target))

/-- Exact semantics of `parityDT`. -/
theorem parityDT_eval {ℓ : Nat} (x : Fin ℓ → Bool) :
    ∀ (vars : List (Fin ℓ)) (target : Bool),
      (parityDT vars target).eval x = xor target (parityList (vars.map x))
  | [], target => by simp [parityDT, DecisionTree.eval]
  | v :: vs, target => by
      simp only [parityDT, DecisionTree.eval, List.map_cons, parityList_cons]
      rw [parityDT_eval x vs target, parityDT_eval x vs (!target)]
      cases x v <;> cases target <;> cases parityList (vs.map x) <;> rfl

/-- Exact depth of `parityDT`. -/
theorem parityDT_depth {ℓ : Nat} :
    ∀ (vars : List (Fin ℓ)) (target : Bool), (parityDT vars target).depth = vars.length
  | [], _ => rfl
  | _ :: vs, target => by
      simp [parityDT, DecisionTree.depth, parityDT_depth vs target, parityDT_depth vs (!target),
        Nat.add_comm]

/-- Graft `lo` onto `false` leaves and `hi` onto `true` leaves of a `DecisionTree ℓ`. -/
def graftDT {ℓ : Nat} (lo hi : DecisionTree ℓ) : DecisionTree ℓ → DecisionTree ℓ
  | .leaf false => lo
  | .leaf true => hi
  | .branch u l r => .branch u (graftDT lo hi l) (graftDT lo hi r)

/-- Evaluation of `graftDT`. -/
theorem graftDT_eval {ℓ : Nat} (lo hi : DecisionTree ℓ) (x : Fin ℓ → Bool) :
    ∀ t : DecisionTree ℓ, (graftDT lo hi t).eval x = if t.eval x then hi.eval x else lo.eval x
  | .leaf false => rfl
  | .leaf true => rfl
  | .branch u l r => by
      simp only [graftDT, DecisionTree.eval]
      by_cases h : x u = true <;> simp [h, graftDT_eval lo hi x]

/-- Depth bound of `graftDT`. -/
theorem graftDT_depth_le {ℓ : Nat} (lo hi : DecisionTree ℓ) :
    ∀ t : DecisionTree ℓ, (graftDT lo hi t).depth ≤ t.depth + max lo.depth hi.depth
  | .leaf false => by simp [graftDT, DecisionTree.depth]
  | .leaf true => by simp [graftDT, DecisionTree.depth]
  | .branch u l r => by
      simp only [graftDT, DecisionTree.depth]
      have h1 := graftDT_depth_le lo hi l
      have h2 := graftDT_depth_le lo hi r
      omega

/-- Substitute a vector of decision trees `sub : Fin m → DecisionTree ℓ` into a `DecisionTree m`
by composing query branches sequentially. -/
def substDecisionTree {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) :
    DecisionTree m → DecisionTree ℓ
  | .leaf b => .leaf b
  | .branch v lo hi => graftDT (substDecisionTree sub lo) (substDecisionTree sub hi) (sub v)

/-- Evaluation of `substDecisionTree`. -/
theorem substDecisionTree_eval {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) (x : Fin ℓ → Bool) :
    ∀ t : DecisionTree m, (substDecisionTree sub t).eval x = t.eval (fun j => (sub j).eval x)
  | .leaf _ => rfl
  | .branch v lo hi => by
      simp only [substDecisionTree, DecisionTree.eval, graftDT_eval]
      by_cases h : (sub v).eval x = true <;> simp [h, substDecisionTree_eval sub x]

/-- Depth bound of `substDecisionTree`: multiplies leaf depth by max substituted tree depth `w`. -/
theorem substDecisionTree_depth_le {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) (w : Nat)
    (hw : ∀ j, (sub j).depth ≤ w) :
    ∀ t : DecisionTree m, (substDecisionTree sub t).depth ≤ t.depth * w
  | .leaf _ => by simp [substDecisionTree, DecisionTree.depth]
  | .branch v lo hi => by
      dsimp only [substDecisionTree, DecisionTree.depth]
      have hg := graftDT_depth_le (substDecisionTree sub lo) (substDecisionTree sub hi) (sub v)
      have h1 := substDecisionTree_depth_le sub w hw lo
      have h2 := substDecisionTree_depth_le sub w hw hi
      have hv := hw v
      have hmax : max (substDecisionTree sub lo).depth (substDecisionTree sub hi).depth ≤
          max lo.depth hi.depth * w := by
        apply max_le
        · exact le_trans h1 (Nat.mul_le_mul_right w (Nat.le_max_left _ _))
        · exact le_trans h2 (Nat.mul_le_mul_right w (Nat.le_max_right _ _))
      calc (graftDT (substDecisionTree sub lo) (substDecisionTree sub hi) (sub v)).depth
          ≤ (sub v).depth + max (substDecisionTree sub lo).depth (substDecisionTree sub hi).depth := hg
        _ ≤ w + max lo.depth hi.depth * w := Nat.add_le_add hv hmax
        _ = (1 + max lo.depth hi.depth) * w := by ring

/-- Substitute decision trees `sub : Fin m → DecisionTree ℓ` into every leaf of an `AC0Formula m`,
preserving depth and gate count identically while scaling bottom width by `w`. -/
def substAC0Formula {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) : AC0Formula m → AC0Formula ℓ
  | .dt t => .dt (substDecisionTree sub t)
  | .or cs => .or (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c)
  | .and cs => .and (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c)

/-- Semantics of `substAC0Formula`. -/
theorem substAC0Formula_eval {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) (x : Fin ℓ → Bool) :
    ∀ F : AC0Formula m, (substAC0Formula sub F).eval x = F.eval (fun j => (sub j).eval x)
  | .dt t => by simp [substAC0Formula, substDecisionTree_eval]
  | .or cs => by
      simp only [substAC0Formula, AC0Formula.eval_or]
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hce⟩
        exact ⟨c, hc, by rwa [← substAC0Formula_eval sub x c]⟩
      · rintro ⟨c, hc, hce⟩
        exact ⟨substAC0Formula sub c, ⟨c, hc, rfl⟩, by rwa [substAC0Formula_eval sub x c]⟩
  | .and cs => by
      simp only [substAC0Formula, AC0Formula.eval_and]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro h c hc
        rw [← substAC0Formula_eval sub x c]
        exact h (substAC0Formula sub c) ⟨c, hc, rfl⟩
      · rintro h _ ⟨c, hc, rfl⟩
        rw [substAC0Formula_eval sub x c]
        exact h c hc

/-- `substAC0Formula` preserves `depth` exactly. -/
theorem substAC0Formula_depth {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) :
    ∀ F : AC0Formula m, (substAC0Formula sub F).depth = F.depth
  | .dt _ => by simp [substAC0Formula]
  | .or cs => by
      simp only [substAC0Formula, AC0Formula.depth]
      congr 1
      have hmap : (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c).map AC0Formula.depth =
          cs.map AC0Formula.depth := by
        rw [List.map_map]
        have h : (cs.attach.map (AC0Formula.depth ∘ fun x : {c // c ∈ cs} => substAC0Formula sub x.1)) =
            cs.attach.map (fun x : {c // c ∈ cs} => x.1.depth) := by
          apply List.map_congr_left
          intro ⟨c, _⟩ _
          exact substAC0Formula_depth sub c
        rw [h, List.map_attach_eq_pmap]
        simp
      rw [hmap]
  | .and cs => by
      simp only [substAC0Formula, AC0Formula.depth]
      congr 1
      have hmap : (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c).map AC0Formula.depth =
          cs.map AC0Formula.depth := by
        rw [List.map_map]
        have h : (cs.attach.map (AC0Formula.depth ∘ fun x : {c // c ∈ cs} => substAC0Formula sub x.1)) =
            cs.attach.map (fun x : {c // c ∈ cs} => x.1.depth) := by
          apply List.map_congr_left
          intro ⟨c, _⟩ _
          exact substAC0Formula_depth sub c
        rw [h, List.map_attach_eq_pmap]
        simp
      rw [hmap]

/-- `substAC0Formula` preserves `gateCount` exactly. -/
theorem substAC0Formula_gateCount {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) :
    ∀ F : AC0Formula m, (substAC0Formula sub F).gateCount = F.gateCount
  | .dt _ => by simp [substAC0Formula]
  | .or cs => by
      simp only [substAC0Formula, AC0Formula.gateCount]
      congr 1
      have hmap : (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c).map AC0Formula.gateCount =
          cs.map AC0Formula.gateCount := by
        rw [List.map_map]
        have h : (cs.attach.map (AC0Formula.gateCount ∘ fun x : {c // c ∈ cs} => substAC0Formula sub x.1)) =
            cs.attach.map (fun x : {c // c ∈ cs} => x.1.gateCount) := by
          apply List.map_congr_left
          intro ⟨c, _⟩ _
          exact substAC0Formula_gateCount sub c
        rw [h, List.map_attach_eq_pmap]
        simp
      rw [hmap]
  | .and cs => by
      simp only [substAC0Formula, AC0Formula.gateCount]
      congr 1
      have hmap : (cs.attach.map fun ⟨c, _⟩ => substAC0Formula sub c).map AC0Formula.gateCount =
          cs.map AC0Formula.gateCount := by
        rw [List.map_map]
        have h : (cs.attach.map (AC0Formula.gateCount ∘ fun x : {c // c ∈ cs} => substAC0Formula sub x.1)) =
            cs.attach.map (fun x : {c // c ∈ cs} => x.1.gateCount) := by
          apply List.map_congr_left
          intro ⟨c, _⟩ _
          exact substAC0Formula_gateCount sub c
        rw [h, List.map_attach_eq_pmap]
        simp
      rw [hmap]

/-- `substAC0Formula` scales `bottomWidth` by at most `w`. -/
theorem substAC0Formula_bottomWidth_le {m ℓ : Nat} (sub : Fin m → DecisionTree ℓ) (w : Nat)
    (hw : ∀ j, (sub j).depth ≤ w) :
    ∀ F : AC0Formula m, (substAC0Formula sub F).bottomWidth ≤ F.bottomWidth * w
  | .dt t => by
      simp only [substAC0Formula, AC0Formula.bottomWidth_dt]
      exact substDecisionTree_depth_le sub w hw t
  | .or cs => by
      simp only [substAC0Formula, AC0Formula.bottomWidth]
      apply foldr_max_le
      intro b hb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hb
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
      have h1 := substAC0Formula_bottomWidth_le sub w hw c
      have h2 := RazTalAC0FourierTailCore.le_foldr_max
        (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
      exact le_trans h1 (Nat.mul_le_mul_right w h2)
  | .and cs => by
      simp only [substAC0Formula, AC0Formula.bottomWidth]
      apply foldr_max_le
      intro b hb
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hb
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
      have h1 := substAC0Formula_bottomWidth_le sub w hw c
      have h2 := RazTalAC0FourierTailCore.le_foldr_max
        (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
      exact le_trans h1 (Nat.mul_le_mul_right w h2)

/-- Formula-level Nisan hybrid-to-predictor reduction: collapses overlap parities directly into
depth-`≤ a` decision-tree leaves, preserving exact circuit depth `≤ d` while keeping gate count
`≤ (2 * S + 1) ^ d` and bottom width `≤ a`. -/
theorem nisan91_distinguisher_to_ac0Formula_parity_approx {m t ℓ a d S : Nat} (hm : 1 ≤ m)
    (D : NisanDesign m t ℓ a) (C : AC0Circuit m) (hwf : C.WellFormed)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ S) :
    ∃ F : AC0Formula ℓ, F.depth ≤ d ∧ F.bottomWidth ≤ a ∧ F.gateCount ≤ (2 * S + 1) ^ d ∧
      distAdv (nisanAC0PRG D) C.eval / (m : ℚ) ≤
        unifProb (fun x : Fin ℓ → Bool => F.eval x == parityVec x) - (1 : ℚ) / 2 := by
  obtain ⟨i, flip, r₀, hyao⟩ := yao_hybrid_next_bit_predictor hm (nisanAC0PRG D) C.eval
  let Q : (Fin t → Bool) → Bool := fun z =>
    nextBitPred C.eval flip i r₀ (nisanAC0PRG D z) == nisanAC0PRG D z i
  obtain ⟨z_out, hz⟩ := exists_fixed_outside_ge_prob (D.card_eq i) Q
  let Cflip : AC0Circuit m := ⟨C.gates, C.output.xorFlip (xor flip (!(r₀ i)))⟩
  have hCflip_wf : Cflip.WellFormed := ⟨by simp [Cflip, hwf.1], hwf.2⟩
  have hCflip_dep : Cflip.depth ≤ d := hdepth
  have hCflip_sz : Cflip.size ≤ S := hsize
  obtain ⟨hF0_eval, hF0_dep, hF0_bw, hF0_gc⟩ := Cflip.toFormula_spec hCflip_wf
  let sub : Fin m → DecisionTree ℓ := fun j =>
    if j.val < i.val then
      parityDT (overlapVars (D.sets i) (D.sets j) ℓ) (parityOnSet (D.sets j \ D.sets i) z_out)
    else
      .leaf (r₀ j)
  have hsub_dep : ∀ j : Fin m, (sub j).depth ≤ a := by
    intro j
    dsimp only [sub]
    split_ifs with hji
    · rw [parityDT_depth]
      have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      exact le_trans (overlapVars_length_le (D.card_eq i)) (D.inter_le i j hne)
    · exact Nat.zero_le a
  let F := substAC0Formula sub Cflip.toFormula
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [substAC0Formula_depth]; exact le_trans hF0_dep hCflip_dep
  · calc F.bottomWidth ≤ Cflip.toFormula.bottomWidth * a :=
          substAC0Formula_bottomWidth_le sub a hsub_dep Cflip.toFormula
      _ ≤ 1 * a := Nat.mul_le_mul_right a hF0_bw
      _ = a := Nat.one_mul a
  · rw [substAC0Formula_gateCount]
    calc Cflip.toFormula.gateCount ≤ (2 * Cflip.size + 1) ^ Cflip.depth := hF0_gc
      _ ≤ (2 * S + 1) ^ Cflip.depth := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * S + 1) ^ d := Nat.pow_le_pow_right (by omega) hCflip_dep
  · have hagree_eq : ∀ x : Fin ℓ → Bool,
        (F.eval x == parityVec x) = Q (mergeSeed (D.sets i) z_out x) := by
      intro x
      have hsub_eval : (fun j : Fin m => (sub j).eval x) =
          (fun j : Fin m => if j.val < i.val then
            nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j else r₀ j) := by
        funext j
        dsimp only [sub]
        split_ifs with hji
        · rw [parityDT_eval, nisanAC0PRG_mergeSeed_eq]
        · rfl
      have hFe : F.eval x = xor (C.eval (fun j : Fin m => if j.val < i.val then
          nisanAC0PRG D (mergeSeed (D.sets i) z_out x) j else r₀ j)) (xor flip (!(r₀ i))) := by
        dsimp only [F]
        rw [substAC0Formula_eval, hF0_eval, hsub_eval]
        simp [Cflip, AC0Circuit.eval]
      have hpar : nisanAC0PRG D (mergeSeed (D.sets i) z_out x) i = parityVec x := by
        rw [nisanAC0PRG_eq_parityOnSet, parityOnSet_mergeSeed (D.card_eq i)]
      dsimp only [Q, nextBitPred]
      rw [hpar, hFe]
      congr 1
      have hbool : ∀ a b c : Bool, xor a (xor b (!c)) = if xor a b then c else !c := by decide
      exact hbool _ _ _
    have hprob_eq : unifProb (fun x : Fin ℓ → Bool => F.eval x == parityVec x) =
        unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed (D.sets i) z_out x)) := by
      congr 1; funext x; exact hagree_eq x
    rw [hprob_eq]
    have hQ_eq : genProb (nisanAC0PRG D) (fun y => nextBitPred C.eval flip i r₀ y == y i) =
        unifProb Q := rfl
    rw [hQ_eq] at hyao
    linarith

end UnrollingAndFormulaCollapse

/-! ## Section 4: Unconditional Average-Case `PARITY` Inapproximability by `AC⁰` -/

section ParityAvgHardness

/-- Exact orthogonality of a low-depth `DecisionTree ℓ` against `parityOnSet U`: whenever
`Disjoint Q U` and `t.depth < U.card`, the signed correlation over all assignments agreeing with
`fix` on `Q` is identically `0`. -/
theorem decisionTree_parity_sum_zero_aux {ℓ : Nat} :
    ∀ (t : DecisionTree ℓ) (Q U : Finset (Fin ℓ)) (fix : Fin ℓ → Bool),
      Disjoint Q U → t.depth < U.card →
      ∑ y ∈ Finset.univ.filter (fun y : Fin ℓ → Bool => ∀ q ∈ Q, y q = fix q),
        boolSign (t.eval y) * boolSign (parityOnSet U y) = 0
  | .leaf b, Q, U, fix, hdisj, hlt => by
      have hne : U.Nonempty := Finset.card_pos.mp (by simpa [DecisionTree.depth] using hlt)
      obtain ⟨u, hu⟩ := hne
      have huQ : u ∉ Q := Finset.disjoint_right.mp hdisj hu
      let S := Finset.univ.filter (fun y : Fin ℓ → Bool => ∀ q ∈ Q, y q = fix q)
      let flipU : (Fin ℓ → Bool) → (Fin ℓ → Bool) := fun y => Function.update y u (!(y u))
      have hflip_mem : ∀ y ∈ S, flipU y ∈ S := by
        intro y hy
        have hy' := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q hq => ?_⟩
        have hne_qu : q ≠ u := fun h => huQ (h ▸ hq)
        simp [flipU, Function.update_of_ne hne_qu, hy' q hq]
      have hflip_inv : ∀ y, flipU (flipU y) = y := by
        intro y; funext j; by_cases hj : j = u <;> simp [flipU, hj]
      have hsum_neg : ∑ y ∈ S, boolSign (parityOnSet U y) =
          -(∑ y ∈ S, boolSign (parityOnSet U y)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun y _ => flipU y) hflip_mem
          (fun a _ b _ h => by have := congrArg flipU h; rwa [hflip_inv, hflip_inv] at this)
          (fun y hy => ⟨flipU y, hflip_mem y hy, hflip_inv y⟩) ?_
        intro y _
        simp [flipU, parityOnSet_update_not hu, boolSign_not]
      have hsum_zero : ∑ y ∈ S, boolSign (parityOnSet U y) = 0 := by omega
      simp only [DecisionTree.eval, ← Finset.mul_sum]
      rw [hsum_zero, mul_zero]
  | .branch v lo hi, Q, U, fix, hdisj, hlt => by
      simp only [DecisionTree.depth] at hlt
      have hlo : lo.depth < U.card := by omega
      have hhi : hi.depth < U.card := by omega
      let S := Finset.univ.filter (fun y : Fin ℓ → Bool => ∀ q ∈ Q, y q = fix q)
      by_cases hvQ : v ∈ Q
      · cases hfv : fix v with
        | false =>
            have hcongr : ∑ y ∈ S, boolSign ((DecisionTree.branch v lo hi).eval y) *
                boolSign (parityOnSet U y) =
                ∑ y ∈ S, boolSign (lo.eval y) * boolSign (parityOnSet U y) := by
              apply Finset.sum_congr rfl
              intro y hy
              have hyv : y v = false := by
                rw [(Finset.mem_filter.mp hy).2 v hvQ, hfv]
              simp [DecisionTree.eval, hyv]
            rw [hcongr]
            exact decisionTree_parity_sum_zero_aux lo Q U fix hdisj hlo
        | true =>
            have hcongr : ∑ y ∈ S, boolSign ((DecisionTree.branch v lo hi).eval y) *
                boolSign (parityOnSet U y) =
                ∑ y ∈ S, boolSign (hi.eval y) * boolSign (parityOnSet U y) := by
              apply Finset.sum_congr rfl
              intro y hy
              have hyv : y v = true := by
                rw [(Finset.mem_filter.mp hy).2 v hvQ, hfv]
              simp [DecisionTree.eval, hyv]
            rw [hcongr]
            exact decisionTree_parity_sum_zero_aux hi Q U fix hdisj hhi
      · let Q' := insert v Q
        let U' := U.erase v
        have hdisj' : Disjoint Q' U' := by
          rw [Finset.disjoint_left]
          intro q hq hqU
          rcases Finset.mem_insert.mp hq with rfl | hqQ
          · exact (Finset.mem_erase.mp hqU).1 rfl
          · exact Finset.disjoint_left.mp hdisj hqQ (Finset.mem_erase.mp hqU).2
        have hU'_card : U.card - 1 ≤ U'.card := by
          dsimp only [U']
          by_cases hvU : v ∈ U
          · rw [Finset.card_erase_of_mem hvU]
          · rw [Finset.erase_eq_of_notMem hvU]; omega
        have hlo' : lo.depth < U'.card := by omega
        have hhi' : hi.depth < U'.card := by omega
        let S0 := Finset.univ.filter
          (fun y : Fin ℓ → Bool => ∀ q ∈ Q', y q = Function.update fix v false q)
        let S1 := Finset.univ.filter
          (fun y : Fin ℓ → Bool => ∀ q ∈ Q', y q = Function.update fix v true q)
        have hdisjS : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro y h0 h1
          have hv0 := (Finset.mem_filter.mp h0).2 v (Finset.mem_insert_self v Q)
          have hv1 := (Finset.mem_filter.mp h1).2 v (Finset.mem_insert_self v Q)
          simp only [Function.update_self] at hv0 hv1
          rw [hv0] at hv1; cases hv1
        have hunionS : S = S0 ∪ S1 := by
          ext y
          simp only [S, S0, S1, Q', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · intro hy
            cases hyv : y v with
            | false =>
                left; intro q hq
                rcases hq with rfl | hqQ
                · simp [hyv]
                · have hne : q ≠ v := fun h => hvQ (h ▸ hqQ)
                  simp [Function.update_of_ne hne, hy q hqQ]
            | true =>
                right; intro q hq
                rcases hq with rfl | hqQ
                · simp [hyv]
                · have hne : q ≠ v := fun h => hvQ (h ▸ hqQ)
                  simp [Function.update_of_ne hne, hy q hqQ]
          · rintro (h0 | h1) q hqQ
            · have hne : q ≠ v := fun h => hvQ (h ▸ hqQ)
              simpa [Function.update_of_ne hne] using h0 q (Or.inr hqQ)
            · have hne : q ≠ v := fun h => hvQ (h ▸ hqQ)
              simpa [Function.update_of_ne hne] using h1 q (Or.inr hqQ)
        have hpar_split : ∀ (b : Bool) (y : Fin ℓ → Bool), y v = b →
            boolSign (parityOnSet U y) =
              (if v ∈ U then boolSign b else 1) * boolSign (parityOnSet U' y) := by
          intro b y hyv
          rw [boolSign_parityOnSet, boolSign_parityOnSet]
          by_cases hvU : v ∈ U
          · simp only [hvU, ↓reduceIte, U']
            rw [← Finset.mul_prod_erase U _ hvU, hyv]
          · simp only [hvU, ↓reduceIte, one_mul, U', Finset.erase_eq_of_notMem hvU]
        have hsum0 : ∑ y ∈ S0, boolSign ((DecisionTree.branch v lo hi).eval y) *
            boolSign (parityOnSet U y) = 0 := by
          have hcongr : ∑ y ∈ S0, boolSign ((DecisionTree.branch v lo hi).eval y) *
              boolSign (parityOnSet U y) =
              (if v ∈ U then boolSign false else 1) *
                ∑ y ∈ S0, boolSign (lo.eval y) * boolSign (parityOnSet U' y) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            have hyv : y v = false := by
              simpa [Function.update_self] using
                (Finset.mem_filter.mp hy).2 v (Finset.mem_insert_self v Q)
            rw [hpar_split false y hyv]
            simp only [DecisionTree.eval, hyv, Bool.false_eq_true, ↓reduceIte]
            ring
          rw [hcongr, decisionTree_parity_sum_zero_aux lo Q' U' (Function.update fix v false)
            hdisj' hlo', mul_zero]
        have hsum1 : ∑ y ∈ S1, boolSign ((DecisionTree.branch v lo hi).eval y) *
            boolSign (parityOnSet U y) = 0 := by
          have hcongr : ∑ y ∈ S1, boolSign ((DecisionTree.branch v lo hi).eval y) *
              boolSign (parityOnSet U y) =
              (if v ∈ U then boolSign true else 1) *
                ∑ y ∈ S1, boolSign (hi.eval y) * boolSign (parityOnSet U' y) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            have hyv : y v = true := by
              simpa [Function.update_self] using
                (Finset.mem_filter.mp hy).2 v (Finset.mem_insert_self v Q)
            rw [hpar_split true y hyv]
            simp only [DecisionTree.eval, hyv, ↓reduceIte]
            ring
          rw [hcongr, decisionTree_parity_sum_zero_aux hi Q' U' (Function.update fix v true)
            hdisj' hhi', mul_zero]
        change ∑ y ∈ S, _ = 0
        rw [hunionS, Finset.sum_union hdisjS, hsum0, hsum1, add_zero]

/-- Any `DecisionTree ℓ` of depth `< p.1.card` has zero signed correlation with
`y ↦ parityVec (completeWith (restrictOf p) y)`. -/
theorem decisionTree_restricted_parity_sum_zero {ℓ : Nat}
    (p : Finset (Fin ℓ) × Assignment ℓ) (t : DecisionTree ℓ) (hlt : t.depth < p.1.card) :
    ∑ y : Assignment ℓ,
      boolSign (t.eval y) * boolSign (parityVec (completeWith (restrictOf p) y)) = 0 := by
  have hpar : ∀ y : Assignment ℓ,
      boolSign (parityVec (completeWith (restrictOf p) y)) =
        boolSign (parityOnSet (Finset.univ \ p.1) p.2) * boolSign (parityOnSet p.1 y) := by
    intro y
    rw [boolSign_parityVec, boolSign_parityOnSet, boolSign_parityOnSet]
    have hdisj : Disjoint (Finset.univ \ p.1) p.1 :=
      Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
    have hunion : (Finset.univ \ p.1) ∪ p.1 = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      exact (em (i ∈ p.1)).symm
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have hni : i ∉ p.1 := (Finset.mem_sdiff.mp hi).2
      simp [completeWith, restrictOf, hni]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [completeWith, restrictOf, hi]
  have hcongr : (∑ y : Assignment ℓ,
      boolSign (t.eval y) * boolSign (parityVec (completeWith (restrictOf p) y))) =
      boolSign (parityOnSet (Finset.univ \ p.1) p.2) *
        ∑ y ∈ Finset.univ.filter (fun y : Fin ℓ → Bool => ∀ q ∈ (∅ : Finset (Fin ℓ)), y q = false),
          boolSign (t.eval y) * boolSign (parityOnSet p.1 y) := by
    rw [Finset.mul_sum]
    have hfilt : Finset.univ.filter
        (fun y : Fin ℓ → Bool => ∀ q ∈ (∅ : Finset (Fin ℓ)), y q = false) = Finset.univ := by
      ext y; simp
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro y _
    rw [hpar y]; ring
  rw [hcongr, decisionTree_parity_sum_zero_aux t ∅ p.1 (fun _ => false)
    (Finset.disjoint_empty_left p.1) hlt, mul_zero]

/-- Exact restriction averaging identity over `RSpace ℓ k`: summing `f (completeWith (restrictOf p) y)`
over all `(p, y) ∈ RSpace ℓ k × Assignment ℓ` equals `(RSpace ℓ k).card * ∑ x, f x`. -/
theorem sum_RSpace_completeWith {ℓ k : Nat} (f : Assignment ℓ → ℤ) :
    ∑ p ∈ RSpace ℓ k, ∑ y : Assignment ℓ, f (completeWith (restrictOf p) y) =
      ((RSpace ℓ k).card : ℤ) * ∑ x : Assignment ℓ, f x := by
  have hinner : ∀ U : Finset (Fin ℓ),
      ∑ a : Assignment ℓ, ∑ y : Assignment ℓ, f (completeWith (restrictOf (U, a)) y) =
        (2 ^ ℓ : ℤ) * ∑ x : Assignment ℓ, f x := by
    intro U
    let swap : Assignment ℓ × Assignment ℓ → Assignment ℓ × Assignment ℓ :=
      fun p => (completeWith (restrictOf (U, p.1)) p.2, completeWith (restrictOf (U, p.2)) p.1)
    have hswap_inv : ∀ p, swap (swap p) = p := by
      intro ⟨a, y⟩
      apply Prod.ext
      · funext i; by_cases hi : i ∈ U <;> simp [swap, completeWith, restrictOf, hi]
      · funext i; by_cases hi : i ∈ U <;> simp [swap, completeWith, restrictOf, hi]
    have h1 : (∑ a : Assignment ℓ, ∑ y : Assignment ℓ, f (completeWith (restrictOf (U, a)) y)) =
        ∑ p : Assignment ℓ × Assignment ℓ, f (swap p).1 := by
      rw [Fintype.sum_prod_type]
    have h2 : ∑ p : Assignment ℓ × Assignment ℓ, f (swap p).1 =
        ∑ p : Assignment ℓ × Assignment ℓ, f p.1 := by
      refine Finset.sum_bij (fun p _ => swap p) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg swap h; rwa [hswap_inv, hswap_inv] at this)
        (fun b _ => ⟨swap b, Finset.mem_univ _, hswap_inv b⟩) (fun _ _ => rfl)
    have h3 : ∑ p : Assignment ℓ × Assignment ℓ, f p.1 = (2 ^ ℓ : ℤ) * ∑ x : Assignment ℓ, f x := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, h2, h3]
  unfold RSpace
  rw [Finset.sum_product]
  have hcongr : ∑ U ∈ Finset.univ.powersetCard k,
      ∑ a : Assignment ℓ, ∑ y : Assignment ℓ, f (completeWith (restrictOf (U, a)) y) =
      ∑ _U ∈ Finset.univ.powersetCard k, ((2 ^ ℓ : ℤ) * ∑ x : Assignment ℓ, f x) :=
    Finset.sum_congr rfl fun U _ => hinner U
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h := card_RSpace ℓ k
  unfold RSpace at h
  exact_mod_cast h.symm

/-- Exact link between signed correlation sum and `unifProb (fun x => f x == g x) - 1 / 2`. -/
theorem abs_unifProb_agree_sub_half {ℓ : Nat} (f g : (Fin ℓ → Bool) → Bool) :
    |unifProb (fun x => f x == g x) - (1 : ℚ) / 2| =
      (|((∑ x : Fin ℓ → Bool, boolSign (f x) * boolSign (g x) : ℤ) : ℚ)|) / (2 * (2 ^ ℓ : ℚ)) := by
  have hsum_int : ∑ x : Fin ℓ → Bool, boolSign (f x) * boolSign (g x) =
      2 * ((Finset.univ.filter (fun x : Fin ℓ → Bool => (f x == g x) = true)).card : ℤ) -
        (2 ^ ℓ : ℤ) := by
    have hpt : ∀ x : Fin ℓ → Bool, boolSign (f x) * boolSign (g x) =
        (if (f x == g x) = true then (2 : ℤ) else 0) - 1 := by
      intro x; cases f x <;> cases g x <;> rfl
    have h1 : ∑ x : Fin ℓ → Bool, boolSign (f x) * boolSign (g x) =
        ∑ x : Fin ℓ → Bool, ((if (f x == g x) = true then (2 : ℤ) else 0) - 1) :=
      Finset.sum_congr rfl fun x _ => hpt x
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have h2 : ∑ x : Fin ℓ → Bool, (if (f x == g x) = true then (2 : ℤ) else 0) =
        2 * ((Finset.univ.filter (fun x : Fin ℓ → Bool => (f x == g x) = true)).card : ℤ) := by
      have hite : ∀ x : Fin ℓ → Bool,
          (if (f x == g x) = true then (2 : ℤ) else 0) =
            2 * (if (f x == g x) = true then (1 : ℤ) else 0) := by
        intro x; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun x _ => hite x, ← Finset.mul_sum, Finset.sum_boole]
    rw [h2]
    simp
  have hq : ((∑ x : Fin ℓ → Bool, boolSign (f x) * boolSign (g x) : ℤ) : ℚ) =
      2 * ((Finset.univ.filter (fun x : Fin ℓ → Bool => (f x == g x) = true)).card : ℚ) -
        (2 ^ ℓ : ℚ) := by
    exact_mod_cast hsum_int
  unfold unifProb
  have h2l : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
  have h22l : (0 : ℚ) < 2 * (2 ^ ℓ : ℚ) := by positivity
  rw [← abs_of_pos h22l, ← abs_div, hq]
  congr 1
  field_simp [h2l.ne']

/-- **Unconditional Average-Case `PARITY` Inapproximability for `AC0Formula`:**
For any `AC0Formula ℓ` `F` with `F.depth ≤ d`, `F.bottomWidth ≤ r`, `1 ≤ r`, and
`(r + 1) * (32 * r) ^ d ≤ ℓ`, `F` correlates with `PARITY_ℓ` by at most
`(d * F.gateCount) / 2 ^ (r + 1)`. -/
theorem ac0Formula_parity_avg_hardness {ℓ d r : Nat} (F : AC0Formula ℓ)
    (hr : 1 ≤ r) (hdepth : F.depth ≤ d) (hbw : F.bottomWidth ≤ r)
    (hℓ : (r + 1) * (32 * r) ^ d ≤ ℓ) :
    |unifProb (fun x : Fin ℓ → Bool => F.eval x == parityVec x) - (1 : ℚ) / 2| ≤
      ((d * F.gateCount : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := by
  classical
  let B := (32 * r) ^ d
  have hBpos : 0 < B := pow_pos (by omega) d
  have hB_le : B ≤ ℓ := le_trans (by
    have h1 : 1 * B ≤ (r + 1) * B := Nat.mul_le_mul_right B (by omega)
    simpa using h1) hℓ
  let k := ℓ / B
  have hk_ge : r + 1 ≤ k := (Nat.le_div_iff_mul_le hBpos).mpr hℓ
  have hk_le : k ≤ ℓ := Nat.div_le_self ℓ B
  have hR_pos : 0 < (RSpace ℓ k).card := by
    rw [card_RSpace]
    exact Nat.mul_pos (Nat.choose_pos hk_le) (pow_pos (by omega) ℓ)
  let corr : Assignment ℓ → ℤ := fun x => boolSign (F.eval x) * boolSign (parityVec x)
  have havg := sum_RSpace_completeWith (k := k) corr
  -- Every good restriction `p ∈ RSpace ℓ k \ ac0BadSet F r k` contributes `0`!
  have hgood_zero : ∀ p ∈ RSpace ℓ k, p ∉ ac0BadSet F r k →
      ∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y) = 0 := by
    intro p hp hnot
    have hex : ∃ t : DecisionTree ℓ, t.depth ≤ r ∧ ∀ y : Assignment ℓ,
        t.eval y = F.eval (completeWith (restrictOf p) y) := by
      by_contra hnone
      exact hnot (mem_ac0BadSet.mpr ⟨hp, hnone⟩)
    obtain ⟨t, ht_dep, ht_eval⟩ := hex
    have hp_card : p.1.card = k := by
      have hp1 := (Finset.mem_product.mp hp).1
      exact (Finset.mem_powersetCard.mp hp1).2
    have ht_lt : t.depth < p.1.card := by omega
    have hcongr : ∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y) =
        ∑ y : Assignment ℓ, boolSign (t.eval y) *
          boolSign (parityVec (completeWith (restrictOf p) y)) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [corr, ht_eval y]
    rw [hcongr]
    exact decisionTree_restricted_parity_sum_zero p t ht_lt
  -- Every bad restriction contributes at most `2 ^ ℓ` in absolute value.
  have hbad_bound : ∀ p ∈ ac0BadSet F r k,
      |∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y)| ≤ (2 ^ ℓ : ℤ) := by
    intro p _
    calc |∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y)|
        ≤ ∑ y : Assignment ℓ, |corr (completeWith (restrictOf p) y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _y : Assignment ℓ, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro y _
          simp [corr, abs_mul]
      _ = (2 ^ ℓ : ℤ) := by simp
  have hsub : ac0BadSet F r k ⊆ RSpace ℓ k := Finset.filter_subset _ _
  have hsum_eq : ∑ p ∈ RSpace ℓ k, ∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y) =
      ∑ p ∈ ac0BadSet F r k, ∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y) := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hnot
    exact hgood_zero p hp hnot
  have habs_int : ((RSpace ℓ k).card : ℤ) * |∑ x : Assignment ℓ, corr x| ≤
      ((ac0BadSet F r k).card : ℤ) * (2 ^ ℓ : ℤ) := by
    have h1 : ((RSpace ℓ k).card : ℤ) * |∑ x : Assignment ℓ, corr x| =
        |((RSpace ℓ k).card : ℤ) * ∑ x : Assignment ℓ, corr x| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [h1, ← havg, hsum_eq]
    calc |∑ p ∈ ac0BadSet F r k, ∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y)|
        ≤ ∑ p ∈ ac0BadSet F r k, |∑ y : Assignment ℓ, corr (completeWith (restrictOf p) y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ ac0BadSet F r k, (2 ^ ℓ : ℤ) := Finset.sum_le_sum hbad_bound
      _ = ((ac0BadSet F r k).card : ℤ) * (2 ^ ℓ : ℤ) := by simp
  have hsw : (ac0BadSet F r k).card * 2 ^ r ≤ d * F.gateCount * (RSpace ℓ k).card :=
    ac0_multi_round_switching d ℓ r F hr hdepth hbw hB_le
  have hsw_int : ((ac0BadSet F r k).card : ℤ) * (2 ^ r : ℤ) ≤
      ((d * F.gateCount : Nat) : ℤ) * ((RSpace ℓ k).card : ℤ) := by
    exact_mod_cast hsw
  have hmul_int : ((RSpace ℓ k).card : ℤ) * ((2 ^ r : ℤ) * |∑ x : Assignment ℓ, corr x|) ≤
      ((RSpace ℓ k).card : ℤ) * (((d * F.gateCount : Nat) : ℤ) * (2 ^ ℓ : ℤ)) := by
    have h2r : (0 : ℤ) ≤ (2 ^ r : ℤ) := by positivity
    have h2l : (0 : ℤ) ≤ (2 ^ ℓ : ℤ) := by positivity
    calc ((RSpace ℓ k).card : ℤ) * ((2 ^ r : ℤ) * |∑ x : Assignment ℓ, corr x|)
        = (2 ^ r : ℤ) * (((RSpace ℓ k).card : ℤ) * |∑ x : Assignment ℓ, corr x|) := by ring
      _ ≤ (2 ^ r : ℤ) * (((ac0BadSet F r k).card : ℤ) * (2 ^ ℓ : ℤ)) :=
          mul_le_mul_of_nonneg_left habs_int h2r
      _ = (((ac0BadSet F r k).card : ℤ) * (2 ^ r : ℤ)) * (2 ^ ℓ : ℤ) := by ring
      _ ≤ (((d * F.gateCount : Nat) : ℤ) * ((RSpace ℓ k).card : ℤ)) * (2 ^ ℓ : ℤ) :=
          mul_le_mul_of_nonneg_right hsw_int h2l
      _ = ((RSpace ℓ k).card : ℤ) * (((d * F.gateCount : Nat) : ℤ) * (2 ^ ℓ : ℤ)) := by ring
  have hR_int : (0 : ℤ) < ((RSpace ℓ k).card : ℤ) := by exact_mod_cast hR_pos
  have hcancel : (2 ^ r : ℤ) * |∑ x : Assignment ℓ, corr x| ≤
      ((d * F.gateCount : Nat) : ℤ) * (2 ^ ℓ : ℤ) :=
    le_of_mul_le_mul_left hmul_int hR_int
  have hcancel_q : (2 : ℚ) ^ r * |((∑ x : Assignment ℓ, corr x : ℤ) : ℚ)| ≤
      ((d * F.gateCount : Nat) : ℚ) * (2 : ℚ) ^ ℓ := by
    have hq : (2 : ℚ) ^ r * ((|∑ x : Assignment ℓ, corr x| : ℤ) : ℚ) ≤
        ((d * F.gateCount : Nat) : ℚ) * (2 : ℚ) ^ ℓ := by
      exact_mod_cast hcancel
    rwa [Int.cast_abs] at hq
  rw [abs_unifProb_agree_sub_half]
  have h2l_pos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
  have h2r1_pos : (0 : ℚ) < (2 : ℚ) ^ (r + 1) := by positivity
  rw [div_le_div_iff₀ (by positivity) h2r1_pos, pow_succ]
  dsimp only [corr] at hcancel_q
  nlinarith

/-- **Unconditional Average-Case `PARITY` Inapproximability for `AC0Circuit` DAGs
(`nisan91_ac0_parity_avg_hardness`):**
For every well-formed `AC0Circuit ℓ` `C` of depth `≤ d'` and size `≤ S'` and every `r ≥ 1`
with `(r + 1) * (32 * r) ^ d' ≤ ℓ`, `C` correlates with `PARITY_ℓ` by at most
`(d' * (2 * S' + 1) ^ d') / 2 ^ (r + 1)`. -/
theorem nisan91_ac0_parity_avg_hardness {ℓ d' S' r : Nat} (C : AC0Circuit ℓ)
    (hwf : C.WellFormed) (hdepth : C.depth ≤ d') (hsize : C.size ≤ S')
    (hr : 1 ≤ r) (hℓ : (r + 1) * (32 * r) ^ d' ≤ ℓ) :
    |unifProb (fun x : Fin ℓ → Bool => C.eval x == parityVec x) - (1 : ℚ) / 2| ≤
      ((d' * (2 * S' + 1) ^ d' : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := by
  obtain ⟨heval, hdep, hbw, hgc⟩ := C.toFormula_spec hwf
  have hprob : unifProb (fun x : Fin ℓ → Bool => C.eval x == parityVec x) =
      unifProb (fun x : Fin ℓ → Bool => C.toFormula.eval x == parityVec x) := by
    congr 1; funext x; rw [heval x]
  rw [hprob]
  have h1 := ac0Formula_parity_avg_hardness C.toFormula hr (le_trans hdep hdepth)
    (le_trans hbw hr) hℓ
  have hgc_le : d' * C.toFormula.gateCount ≤ d' * (2 * S' + 1) ^ d' := by
    apply Nat.mul_le_mul_left d'
    calc C.toFormula.gateCount ≤ (2 * C.size + 1) ^ C.depth := hgc
      _ ≤ (2 * S' + 1) ^ C.depth := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * S' + 1) ^ d' := Nat.pow_le_pow_right (by omega) hdepth
  have hq : ((d' * C.toFormula.gateCount : Nat) : ℚ) ≤ ((d' * (2 * S' + 1) ^ d' : Nat) : ℚ) := by
    exact_mod_cast hgc_le
  exact le_trans h1 (div_le_div_of_nonneg_right hq (by positivity))

/-- **Exponential-Threshold Specialization (`nisan91_ac0_parity_exp_inapprox`):**
Whenever `r ≥ 1`, `(32 * (r + 1)) ^ (d' + 1) ≤ ℓ` (i.e. `r + 1 ≤ ℓ ^ (1 / (d' + 1)) / 32`), and
`d' * (2 * S' + 1) ^ d' ≤ 2 ^ (r / 2)`, every well-formed depth-`≤ d'`, size-`≤ S'` `AC0Circuit ℓ`
correlates with `PARITY_ℓ` by at most `1 / 2 ^ (r - r / 2 + 1)`. -/
theorem nisan91_ac0_parity_exp_inapprox {ℓ d' S' r : Nat} (C : AC0Circuit ℓ)
    (hwf : C.WellFormed) (hdepth : C.depth ≤ d') (hsize : C.size ≤ S')
    (hr : 1 ≤ r) (hℓ : (32 * (r + 1)) ^ (d' + 1) ≤ ℓ)
    (hS : d' * (2 * S' + 1) ^ d' ≤ 2 ^ (r / 2)) :
    |unifProb (fun x : Fin ℓ → Bool => C.eval x == parityVec x) - (1 : ℚ) / 2| ≤
      (1 : ℚ) / (2 : ℚ) ^ (r - r / 2 + 1) := by
  have hℓ' : (r + 1) * (32 * r) ^ d' ≤ ℓ := by
    have h1 : (r + 1) * (32 * r) ^ d' ≤ 32 * (r + 1) * (32 * (r + 1)) ^ d' := by
      apply Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d')
    have h2 : 32 * (r + 1) * (32 * (r + 1)) ^ d' = (32 * (r + 1)) ^ (d' + 1) := by
      rw [pow_succ']
    omega
  have hbase := nisan91_ac0_parity_avg_hardness C hwf hdepth hsize hr hℓ'
  have hSq : ((d' * (2 * S' + 1) ^ d' : Nat) : ℚ) ≤ (2 : ℚ) ^ (r / 2) := by
    exact_mod_cast hS
  have hpow : (2 : ℚ) ^ (r + 1) = (2 : ℚ) ^ (r / 2) * (2 : ℚ) ^ (r - r / 2 + 1) := by
    rw [← pow_add]
    congr 1; omega
  calc |unifProb (fun x : Fin ℓ → Bool => C.eval x == parityVec x) - (1 : ℚ) / 2|
      ≤ ((d' * (2 * S' + 1) ^ d' : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := hbase
    _ ≤ (2 : ℚ) ^ (r / 2) / (2 : ℚ) ^ (r + 1) :=
        div_le_div_of_nonneg_right hSq (by positivity)
    _ = (1 : ℚ) / (2 : ℚ) ^ (r - r / 2 + 1) := by
        rw [hpow]
        have h1 : (2 : ℚ) ^ (r / 2) ≠ 0 := by positivity
        have h2 : (2 : ℚ) ^ (r - r / 2 + 1) ≠ 0 := by positivity
        field_simp [h1, h2]

end ParityAvgHardness

end PNP.Nisan91ParityHardnessPRGCore
