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
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Constant-Depth Boolean Circuits (`PNP.ABO84ProbAC0CircuitCore`)

This module defines concrete unbounded fan-in Boolean circuits (`AC0Circ`), probabilistic `AC⁰`
circuits (`ProbAC0`), constant-depth circuit combinators (`orMany`, `andMany`, `repOR`, `repAND`),
and exact rational acceptance-probability identities (`accProb_repOR`, `accProb_repAND`) for
formalizing Miklós Ajtai & Michael Ben-Or, *A theorem on probabilistic constant depth computations*,
*16th ACM STOC*, pp. 471–474, 1984 (`doi:10.1145/800057.808715`).

## Core Contents

1. **Unbounded Fan-In `AC⁰` Circuits (`WireRef`, `AC0Gate`, `AC0Circ`)**:
   - Signed wire references (`const`, `input`, `gate`) allow input and gate negation at zero gate
     and depth cost.
   - `AC0Circ.WellFormed`, `AC0Circ.size`, `AC0Circ.depth`, and deterministic evaluation
     `AC0Circ.eval` on `Fin n → Bool`.
   - Variable reindexing (`AC0Circ.mapInput`), coin hardwiring (`AC0Circ.fixCoins`), and general
     unbounded fan-in `OR` / `AND` circuit composition (`orMany`, `andMany`, `orPair`, `andPair`).
2. **Probabilistic `AC⁰` Circuits (`ProbAC0`, `accProb`)**:
   - `ProbAC0 n r := AC0Circ (n + r)` evaluated on `(x, ρ)` via `appendVec x ρ`, with exact
     rational acceptance probability `accProb C x : ℚ` over uniform `ρ : Fin r → Bool`.
   - Error threshold predicates: `OneSidedErr`, `TwoSidedErr`, `PromiseTwoSidedErr`, `PolyGapErr`.
3. **Parallel Repetition & Exact Product Identities (`repOR`, `repAND`)**:
   - `repOR k C` and `repAND k C` combine `k` independent random blocks `(Fin (k * r) → Bool)` in
     depth `≤ C.depth + 1` and size `k * C.size + 1`.
   - Exact rational identities `accProb_repAND : accProb (repAND k C) x = (accProb C x) ^ k` and
     `accProb_repOR : accProb (repOR k C) x = 1 - (1 - accProb C x) ^ k`.
-/

set_option autoImplicit false

namespace PNP.ABO84ProbAC0CircuitCore

open scoped BigOperators

/-! ## Section 1: Signed Wire References and Unbounded Fan-In Gates -/

section Circuits

/-- Signed reference to a constant bit, an input coordinate `Fin n`, or an earlier gate. -/
inductive WireRef (n : Nat) where
  | const (b : Bool)
  | input (idx : Fin n) (pos : Bool)
  | gate (idx : Nat) (pos : Bool)
  deriving DecidableEq, Repr

/-- Negate a `WireRef n` at zero gate and depth cost. -/
def WireRef.neg {n : Nat} : WireRef n → WireRef n
  | .const b => .const (!b)
  | .input idx pos => .input idx (!pos)
  | .gate idx pos => .gate idx (!pos)

/-- Conditionally negate a `WireRef n` when `flip = true`. -/
def WireRef.xorFlip {n : Nat} (flip : Bool) (r : WireRef n) : WireRef n :=
  if flip then r.neg else r

/-- Shift all gate references in `r : WireRef n` upward by `offset`. -/
def WireRef.shift {n : Nat} (offset : Nat) : WireRef n → WireRef n
  | .const b => .const b
  | .input idx pos => .input idx pos
  | .gate idx pos => .gate (idx + offset) pos

/-- Reindex input wires along `f : Fin m₁ → Fin m₂`. -/
def WireRef.mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) : WireRef m₁ → WireRef m₂
  | .const b => .const b
  | .input idx pos => .input (f idx) pos
  | .gate idx pos => .gate idx pos

/-- Concatenate an `n`-bit input `x` and an `r`-bit coin vector `ρ` into `Fin (n + r) → Bool`. -/
def appendVec {n r : Nat} (x : Fin n → Bool) (ρ : Fin r → Bool) : Fin (n + r) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else ρ ⟨i.val - n, by omega⟩

/-- Reading a deterministic input index `< n` of `appendVec x ρ` returns `x`. -/
@[simp] theorem appendVec_left {n r : Nat} (x : Fin n → Bool) (ρ : Fin r → Bool) (i : Fin n) :
    appendVec x ρ ⟨i.val, by omega⟩ = x i := by
  simp [appendVec, i.isLt]

/-- Reading a random coin index `n + u` of `appendVec x ρ` returns `ρ u`. -/
@[simp] theorem appendVec_right {n r : Nat} (x : Fin n → Bool) (ρ : Fin r → Bool) (u : Fin r) :
    appendVec x ρ ⟨n + u.val, by omega⟩ = ρ u := by
  have hnot : ¬ (n + u.val < n) := by omega
  simp [appendVec, hnot]

/-- Hardwire the `r` coin wires of a `WireRef (n + r)` using fixed coins `ρ : Fin r → Bool`. -/
def WireRef.fixRight {n r : Nat} (ρ : Fin r → Bool) : WireRef (n + r) → WireRef n
  | .const b => .const b
  | .input idx pos =>
      if h : idx.val < n then .input ⟨idx.val, h⟩ pos
      else .const (if pos then ρ ⟨idx.val - n, by omega⟩ else !(ρ ⟨idx.val - n, by omega⟩))
  | .gate idx pos => .gate idx pos

/-- Acyclicity bound check: every gate reference in `r` is strictly less than `bound`. -/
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

/-- Shifting a wire reference by `offset` shifts its validity bound by `offset`. -/
@[simp] theorem WireRef.valid_shift {n : Nat} (offset bound : Nat) (r : WireRef n) :
    (r.shift offset).valid (bound + offset) = r.valid bound := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx _ =>
      simp only [WireRef.shift, WireRef.valid]
      by_cases h : idx < bound <;> simp [h]

/-- `WireRef.mapInput` preserves `valid`. -/
@[simp] theorem WireRef.valid_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (bound : Nat)
    (r : WireRef m₁) : (r.mapInput f).valid bound = r.valid bound := by
  cases r <;> rfl

/-- `WireRef.fixRight` preserves `valid`. -/
@[simp] theorem WireRef.valid_fixRight {n r : Nat} (ρ : Fin r → Bool) (bound : Nat)
    (w : WireRef (n + r)) : (w.fixRight ρ).valid bound = w.valid bound := by
  cases w with
  | const _ | gate _ _ => rfl
  | input idx pos =>
      by_cases h : idx.val < n <;> simp [WireRef.fixRight, h, WireRef.valid]

/-- Evaluate a `WireRef n` on input `x : Fin n → Bool` and prior gate outputs `prev`. -/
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

/-- Evaluating `r.mapInput f` on `x` equals evaluating `r` on `x ∘ f`. -/
@[simp] theorem WireRef.eval_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂)
    (x : Fin m₂ → Bool) (prev : List Bool) (r : WireRef m₁) :
    (r.mapInput f).eval x prev = r.eval (fun i => x (f i)) prev := by
  cases r <;> rfl

/-- Evaluating `w.fixRight ρ` on `x` equals evaluating `w` on `appendVec x ρ`. -/
@[simp] theorem WireRef.eval_fixRight {n r : Nat} (ρ : Fin r → Bool)
    (x : Fin n → Bool) (prev : List Bool) (w : WireRef (n + r)) :
    (w.fixRight ρ).eval x prev = w.eval (appendVec x ρ) prev := by
  cases w with
  | const _ | gate _ _ => rfl
  | input idx pos =>
      by_cases h : idx.val < n
      · simp [WireRef.fixRight, h, WireRef.eval, appendVec]
      · simp [WireRef.fixRight, h, WireRef.eval, appendVec]

/-- Unbounded fan-in `AND` or `OR` gate over signed wire references. -/
inductive AC0Gate (n : Nat) where
  | andGate (ins : List (WireRef n))
  | orGate (ins : List (WireRef n))
  deriving DecidableEq, Repr

/-- Shift every wire inside an `AC0Gate n` upward by `offset`. -/
def AC0Gate.shift {n : Nat} (offset : Nat) : AC0Gate n → AC0Gate n
  | .andGate ins => .andGate (ins.map (WireRef.shift offset))
  | .orGate ins => .orGate (ins.map (WireRef.shift offset))

/-- Reindex input wires inside an `AC0Gate` along `f : Fin m₁ → Fin m₂`. -/
def AC0Gate.mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) : AC0Gate m₁ → AC0Gate m₂
  | .andGate ins => .andGate (ins.map (WireRef.mapInput f))
  | .orGate ins => .orGate (ins.map (WireRef.mapInput f))

/-- Hardwire the `r` coin wires inside an `AC0Gate (n + r)` using fixed coins `ρ`. -/
def AC0Gate.fixRight {n r : Nat} (ρ : Fin r → Bool) : AC0Gate (n + r) → AC0Gate n
  | .andGate ins => .andGate (ins.map (WireRef.fixRight ρ))
  | .orGate ins => .orGate (ins.map (WireRef.fixRight ρ))

/-- Acyclicity validity check for an `AC0Gate n` at wire bound `bound`. -/
def AC0Gate.valid {n : Nat} (bound : Nat) : AC0Gate n → Bool
  | .andGate ins | .orGate ins => ins.all (WireRef.valid bound)

/-- Evaluate an `AC0Gate n` on input `x` and prior gate values `prev`. -/
def AC0Gate.eval {n : Nat} (x : Fin n → Bool) (prev : List Bool) : AC0Gate n → Bool
  | .andGate ins => ins.all (WireRef.eval x prev)
  | .orGate ins => ins.any (WireRef.eval x prev)

/-- `AC0Gate.shift` shifts validity bound by `offset`. -/
@[simp] theorem AC0Gate.valid_shift {n : Nat} (offset bound : Nat) (g : AC0Gate n) :
    (g.shift offset).valid (bound + offset) = g.valid bound := by
  cases g with
  | andGate ins | orGate ins =>
      simp [AC0Gate.shift, AC0Gate.valid, List.all_map, Function.comp_def]

/-- `AC0Gate.mapInput` preserves validity. -/
@[simp] theorem AC0Gate.valid_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (bound : Nat)
    (g : AC0Gate m₁) : (g.mapInput f).valid bound = g.valid bound := by
  cases g with
  | andGate ins | orGate ins =>
      simp [AC0Gate.mapInput, AC0Gate.valid, List.all_map, Function.comp_def]

/-- `AC0Gate.fixRight` preserves validity. -/
@[simp] theorem AC0Gate.valid_fixRight {n r : Nat} (ρ : Fin r → Bool) (bound : Nat)
    (g : AC0Gate (n + r)) : (g.fixRight ρ).valid bound = g.valid bound := by
  cases g with
  | andGate ins | orGate ins =>
      simp [AC0Gate.fixRight, AC0Gate.valid, List.all_map, Function.comp_def]

/-- Evaluating `g.mapInput f` equals evaluating `g` on `x ∘ f`. -/
@[simp] theorem AC0Gate.eval_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂)
    (x : Fin m₂ → Bool) (prev : List Bool) (g : AC0Gate m₁) :
    (g.mapInput f).eval x prev = g.eval (fun i => x (f i)) prev := by
  cases g with
  | andGate ins => simp [AC0Gate.mapInput, AC0Gate.eval, List.all_map, Function.comp_def]
  | orGate ins => simp [AC0Gate.mapInput, AC0Gate.eval, List.any_map, Function.comp_def]

/-- Evaluating `g.fixRight ρ` equals evaluating `g` on `appendVec x ρ`. -/
@[simp] theorem AC0Gate.eval_fixRight {n r : Nat} (ρ : Fin r → Bool)
    (x : Fin n → Bool) (prev : List Bool) (g : AC0Gate (n + r)) :
    (g.fixRight ρ).eval x prev = g.eval (appendVec x ρ) prev := by
  cases g with
  | andGate ins => simp [AC0Gate.fixRight, AC0Gate.eval, List.all_map, Function.comp_def]
  | orGate ins => simp [AC0Gate.fixRight, AC0Gate.eval, List.any_map, Function.comp_def]

/-- Unbounded fan-in `AC⁰` DAG circuit over `n` Boolean inputs. -/
structure AC0Circ (n : Nat) where
  -- Topologically ordered `AND`/`OR` gates.
  gates : List (AC0Gate n)
  -- Output wire reference.
  output : WireRef n
  deriving DecidableEq, Repr

/-- Number of internal gates in an `AC0Circ n`. -/
def AC0Circ.size {n : Nat} (C : AC0Circ n) : Nat :=
  C.gates.length

/-- Well-formedness of an `AC0Circ n`: every gate references strictly earlier gates and `output`
references a valid gate or input/constant. -/
def AC0Circ.WellFormed {n : Nat} (C : AC0Circ n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Sequentially evaluate `gs` starting from prefix `prev`. -/
def evalGates {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n)) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate an `AC0Circ n` on input `x : Fin n → Bool`. -/
def AC0Circ.eval {n : Nat} (C : AC0Circ n) (x : Fin n → Bool) : Bool :=
  C.output.eval x (evalGates x C.gates [])

/-- Negate the output of an `AC0Circ n` at zero gate and depth cost. -/
def AC0Circ.negate {n : Nat} (C : AC0Circ n) : AC0Circ n :=
  ⟨C.gates, C.output.neg⟩

/-- Constant-output depth-0, size-0 `AC0Circ n`. -/
def constCirc (n : Nat) (b : Bool) : AC0Circ n :=
  ⟨[], .const b⟩

/-- Input-literal depth-0, size-0 `AC0Circ n`. -/
def inputCirc (n : Nat) (i : Fin n) (pos : Bool := true) : AC0Circ n :=
  ⟨[], .input i pos⟩

/-- `evalGates` appends `gs.length` entries onto `prev`. -/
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

/-- Prefix preservation of `evalGates`: indices `< prev.length` remain unchanged. -/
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

/-- Stability of `WireRef.eval` when further gates are appended onto `prev`. -/
theorem WireRef.eval_stable {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (prev : List Bool) {r : WireRef n} (hr : r.valid prev.length = true) :
    r.eval x (evalGates x gs prev) = r.eval x prev := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx _ =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.eval, evalGates_getD_lt x gs prev hr]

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

/-- Shifting a valid `WireRef n` by `prev.length` reads `acc` after `prev`. -/
theorem WireRef.eval_shift_append {n : Nat} (x : Fin n → Bool) (prev acc : List Bool)
    {r : WireRef n} (hr : r.valid acc.length = true) :
    (r.shift prev.length).eval x (prev ++ acc) = r.eval x acc := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx pos =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.shift, WireRef.eval]
      have hge : prev.length ≤ idx + prev.length := Nat.le_add_left _ _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, Nat.add_sub_cancel]

/-- Shifting a valid `AC0Gate n` by `prev.length` evaluates against `acc` inside `prev ++ acc`. -/
theorem AC0Gate.eval_shift_append {n : Nat} (x : Fin n → Bool) (prev acc : List Bool)
    {g : AC0Gate n} (hg : g.valid acc.length = true) :
    (g.shift prev.length).eval x (prev ++ acc) = g.eval x acc := by
  cases g with
  | andGate ins =>
      simp only [AC0Gate.valid, List.all_eq_true] at hg
      simp only [AC0Gate.shift, AC0Gate.eval, List.all_map]
      apply list_all_congr
      intro r hr
      exact WireRef.eval_shift_append x prev acc (hg r hr)
  | orGate ins =>
      simp only [AC0Gate.valid, List.all_eq_true] at hg
      simp only [AC0Gate.shift, AC0Gate.eval, List.any_map]
      apply list_any_congr
      intro r hr
      exact WireRef.eval_shift_append x prev acc (hg r hr)

/-- Evaluating shifted well-formed gates after `prev` equals `prev ++ evalGates x gs []`. -/
theorem evalGates_shift_append {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true) (prev : List Bool) :
    evalGates x (gs.map (AC0Gate.shift prev.length)) prev = prev ++ evalGates x gs [] := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalGates]
  | append_singleton gs g ih =>
      have hwf_pre : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true := by
        intro ⟨i, hi⟩
        have hlt : i < (gs ++ [g]).length := by simp; omega
        simpa [List.getElem_append_left hi] using hwf ⟨i, hlt⟩
      have hwf_g : g.valid gs.length = true := by
        have hlt : gs.length < (gs ++ [g]).length := by simp
        simpa [List.getElem_append_right le_rfl] using hwf ⟨gs.length, hlt⟩
      rw [List.map_append, List.map_singleton, evalGates_append, ih hwf_pre, evalGates_append]
      have hlen : (evalGates x gs []).length = gs.length := by
        rw [evalGates_length, List.length_nil, Nat.zero_add]
      have h1 : ∀ (g' : AC0Gate n) (acc : List Bool),
          evalGates x [g'] acc = acc ++ [g'.eval x acc] := fun _ _ => rfl
      rw [h1, h1, List.append_assoc]
      exact congrArg (fun z => prev ++ (evalGates x gs [] ++ [z]))
        (AC0Gate.eval_shift_append x prev (evalGates x gs []) (hlen ▸ hwf_g))

/-! ## Section 2: Depth Tracking and Depth-Preserving Transformations -/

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

/-- `WireRef.mapInput` preserves `depthOf`. -/
@[simp] theorem WireRef.depthOf_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (ds : List Nat)
    (r : WireRef m₁) : (r.mapInput f).depthOf ds = r.depthOf ds := by
  cases r <;> rfl

/-- `WireRef.fixRight` preserves `depthOf`. -/
@[simp] theorem WireRef.depthOf_fixRight {n r : Nat} (ρ : Fin r → Bool) (ds : List Nat)
    (w : WireRef (n + r)) : (w.fixRight ρ).depthOf ds = w.depthOf ds := by
  cases w with
  | const _ | gate _ _ => rfl
  | input idx _ => by_cases h : idx.val < n <;> simp [WireRef.fixRight, h, WireRef.depthOf]

/-- Depth of an `AC0Gate n` given prior gate depths `ds`. -/
def AC0Gate.depthOf {n : Nat} (ds : List Nat) : AC0Gate n → Nat
  | .andGate ins | .orGate ins => 1 + ins.foldl (fun acc r => max acc (r.depthOf ds)) 0

/-- `AC0Gate.mapInput` preserves `depthOf`. -/
@[simp] theorem AC0Gate.depthOf_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (ds : List Nat)
    (g : AC0Gate m₁) : (g.mapInput f).depthOf ds = g.depthOf ds := by
  have hfold : ∀ (ins : List (WireRef m₁)) (init : Nat),
      (ins.map (WireRef.mapInput f)).foldl (fun acc r => max acc (r.depthOf ds)) init =
      ins.foldl (fun acc r => max acc (r.depthOf ds)) init := by
    intro ins
    induction ins with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, WireRef.depthOf_mapInput, ih]
  cases g with
  | andGate ins | orGate ins => simp [AC0Gate.mapInput, AC0Gate.depthOf, hfold]

/-- `AC0Gate.fixRight` preserves `depthOf`. -/
@[simp] theorem AC0Gate.depthOf_fixRight {n r : Nat} (ρ : Fin r → Bool) (ds : List Nat)
    (g : AC0Gate (n + r)) : (g.fixRight ρ).depthOf ds = g.depthOf ds := by
  have hfold : ∀ (ins : List (WireRef (n + r))) (init : Nat),
      (ins.map (WireRef.fixRight ρ)).foldl (fun acc w => max acc (w.depthOf ds)) init =
      ins.foldl (fun acc w => max acc (w.depthOf ds)) init := by
    intro ins
    induction ins with
    | nil => intro _; rfl
    | cons w ws ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, WireRef.depthOf_fixRight, ih]
  cases g with
  | andGate ins | orGate ins => simp [AC0Gate.fixRight, AC0Gate.depthOf, hfold]

/-- Compute per-gate depths of `gs` in topological order starting from `prev`. -/
def gateDepthsFrom {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depthOf ds]) prev

/-- Per-gate depth list of `gs` starting from the empty prefix. -/
def gateDepths {n : Nat} (gs : List (AC0Gate n)) : List Nat :=
  gateDepthsFrom gs []

/-- Circuit depth of an `AC0Circ n`: maximum gate depth across `C.gates`. -/
def AC0Circ.depth {n : Nat} (C : AC0Circ n) : Nat :=
  (gateDepths C.gates).foldl max 0

/-- `gateDepthsFrom` appends `gs.length` entries to `prev`. -/
theorem gateDepthsFrom_length {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat) :
    (gateDepthsFrom gs prev).length = prev.length + gs.length := by
  unfold gateDepthsFrom
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `gateDepthsFrom` distributes over list append. -/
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

/-- Stability of `WireRef.depthOf` when appending further gates. -/
theorem WireRef.depthOf_stable {n : Nat} (gs : List (AC0Gate n)) (prev : List Nat)
    {r : WireRef n} (hr : r.valid prev.length = true) :
    r.depthOf (gateDepthsFrom gs prev) = r.depthOf prev := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx _ =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.depthOf, gateDepthsFrom_getD_lt gs prev hr]

/-- Shifting a valid `WireRef n` by `prev.length` preserves `depthOf` inside `prev ++ acc`. -/
theorem WireRef.depthOf_shift_append {n : Nat} (prev acc : List Nat)
    {r : WireRef n} (hr : r.valid acc.length = true) :
    (r.shift prev.length).depthOf (prev ++ acc) = r.depthOf acc := by
  cases r with
  | const _ | input _ _ => rfl
  | gate idx pos =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      simp only [WireRef.shift, WireRef.depthOf]
      have hge : prev.length ≤ idx + prev.length := Nat.le_add_left _ _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, Nat.add_sub_cancel]

/-- Shifting a valid `AC0Gate n` by `prev.length` preserves `depthOf` inside `prev ++ acc`. -/
theorem AC0Gate.depthOf_shift_append {n : Nat} (prev acc : List Nat)
    {g : AC0Gate n} (hg : g.valid acc.length = true) :
    (g.shift prev.length).depthOf (prev ++ acc) = g.depthOf acc := by
  have hfold : ∀ (ins : List (WireRef n)), (∀ r ∈ ins, r.valid acc.length = true) →
      ∀ init : Nat,
        (ins.map (WireRef.shift prev.length)).foldl
          (fun m r => max m (r.depthOf (prev ++ acc))) init =
        ins.foldl (fun m r => max m (r.depthOf acc)) init := by
    intro ins hins
    induction ins with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons]
        rw [WireRef.depthOf_shift_append prev acc (hins r List.mem_cons_self)]
        exact ih (fun r' hr' => hins r' (List.mem_cons_of_mem r hr')) _
  cases g with
  | andGate ins =>
      simp only [AC0Gate.valid, List.all_eq_true] at hg
      simp only [AC0Gate.shift, AC0Gate.depthOf, hfold ins hg]
  | orGate ins =>
      simp only [AC0Gate.valid, List.all_eq_true] at hg
      simp only [AC0Gate.shift, AC0Gate.depthOf, hfold ins hg]

/-- `gateDepthsFrom` on shifted well-formed gates appends `gateDepths gs` onto `prev`. -/
theorem gateDepthsFrom_shift_append {n : Nat} (gs : List (AC0Gate n))
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true) (prev : List Nat) :
    gateDepthsFrom (gs.map (AC0Gate.shift prev.length)) prev = prev ++ gateDepths gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [gateDepths, gateDepthsFrom]
  | append_singleton gs g ih =>
      have hwf_pre : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true := by
        intro ⟨i, hi⟩
        have hlt : i < (gs ++ [g]).length := by simp; omega
        simpa [List.getElem_append_left hi] using hwf ⟨i, hlt⟩
      have hwf_g : g.valid gs.length = true := by
        have hlt : gs.length < (gs ++ [g]).length := by simp
        simpa [List.getElem_append_right le_rfl] using hwf ⟨gs.length, hlt⟩
      rw [List.map_append, List.map_singleton, gateDepthsFrom_append, ih hwf_pre,
        show gateDepths (gs ++ [g]) = gateDepthsFrom [g] (gateDepths gs) from
          gateDepthsFrom_append gs [g] []]
      have hlen : (gateDepths gs).length = gs.length := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have h1 : ∀ (g' : AC0Gate n) (acc : List Nat),
          gateDepthsFrom [g'] acc = acc ++ [g'.depthOf acc] := fun _ _ => rfl
      rw [h1, h1, List.append_assoc]
      exact congrArg (fun z => prev ++ (gateDepths gs ++ [z]))
        (AC0Gate.depthOf_shift_append prev (gateDepths gs) (hlen ▸ hwf_g))

/-- Lower bound on `foldl max` by its initial value. -/
theorem le_foldl_max_init (xs : List Nat) (init : Nat) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left init a) (ih (max init a))

/-- Every member of `xs` is bounded by `xs.foldl max init`. -/
theorem mem_le_foldl_max {xs : List Nat} {a init : Nat} (ha : a ∈ xs) :
    a ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans (Nat.le_max_right init a) (le_foldl_max_init xs (max init a))
      · exact ih (init := max init x) hmem

/-- Upper bound on `xs.foldl max init` when `init ≤ B` and every element is `≤ B`. -/
theorem foldl_max_le_of_forall {xs : List Nat} {init B : Nat} (h0 : init ≤ B)
    (hxs : ∀ x ∈ xs, x ≤ B) : xs.foldl max init ≤ B := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (max_le h0 (hxs x List.mem_cons_self))
        fun y hy => hxs y (List.mem_cons_of_mem x hy)

/-- Every `getD` entry of `ds` is bounded by `ds.foldl max 0`. -/
theorem getD_le_foldl_max (ds : List Nat) (i : Nat) :
    ds.getD i 0 ≤ ds.foldl max 0 := by
  by_cases hi : i < ds.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact mem_le_foldl_max (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact Nat.zero_le _

/-- `WireRef.depthOf (gateDepths C.gates) r` is at most `C.depth` for any wire `r`. -/
theorem WireRef.depthOf_le_depth {n : Nat} (C : AC0Circ n) (r : WireRef n) :
    r.depthOf (gateDepths C.gates) ≤ C.depth := by
  cases r with
  | const _ | input _ _ => exact Nat.zero_le _
  | gate idx _ => exact getD_le_foldl_max (gateDepths C.gates) idx

/-- Upper bound on `AC0Gate.depthOf ds` when every input wire has `depthOf ds ≤ d`. -/
theorem AC0Gate.depthOf_le_succ_of_forall {n : Nat} (ds : List Nat) (g : AC0Gate n) (d : Nat)
    (h : ∀ r, match g with | .andGate ins | .orGate ins => r ∈ ins → r.depthOf ds ≤ d) :
    g.depthOf ds ≤ d + 1 := by
  have hfold : ∀ (ins : List (WireRef n)) (init : Nat),
      init ≤ d → (∀ r ∈ ins, r.depthOf ds ≤ d) →
      ins.foldl (fun acc r => max acc (r.depthOf ds)) init ≤ d := by
    intro ins
    induction ins with
    | nil => intro init hinit _; exact hinit
    | cons r rs ih =>
        intro init hinit hrs
        simp only [List.foldl_cons]
        exact ih (max init (r.depthOf ds))
          (max_le hinit (hrs r List.mem_cons_self))
          fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')
  cases g with
  | andGate ins =>
      simp only [AC0Gate.depthOf]
      have h1 := hfold ins 0 (Nat.zero_le d) h
      omega
  | orGate ins =>
      simp only [AC0Gate.depthOf]
      have h1 := hfold ins 0 (Nat.zero_le d) h
      omega

/-- Negating the output wire preserves `WellFormed`, `size`, `depth`, and negates `eval`. -/
theorem AC0Circ.negate_wellFormed {n : Nat} {C : AC0Circ n} (hwf : C.WellFormed) :
    C.negate.WellFormed :=
  ⟨by simp [AC0Circ.negate, hwf.1], hwf.2⟩

/-- `AC0Circ.negate` preserves circuit size. -/
@[simp] theorem AC0Circ.negate_size {n : Nat} (C : AC0Circ n) :
    C.negate.size = C.size := rfl

/-- `AC0Circ.negate` preserves circuit depth. -/
@[simp] theorem AC0Circ.negate_depth {n : Nat} (C : AC0Circ n) :
    C.negate.depth = C.depth := rfl

/-- `AC0Circ.negate` negates circuit evaluation pointwise. -/
@[simp] theorem AC0Circ.negate_eval {n : Nat} (C : AC0Circ n) (x : Fin n → Bool) :
    C.negate.eval x = !(C.eval x) := by
  simp [AC0Circ.negate, AC0Circ.eval]

/-- `constCirc` is well-formed. -/
theorem constCirc_wellFormed (n : Nat) (b : Bool) : (constCirc n b).WellFormed :=
  ⟨rfl, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩

/-- `constCirc` has size `0` and depth `0`. -/
@[simp] theorem constCirc_size (n : Nat) (b : Bool) : (constCirc n b).size = 0 := rfl

/-- `constCirc` has depth `0`. -/
@[simp] theorem constCirc_depth (n : Nat) (b : Bool) : (constCirc n b).depth = 0 := rfl

/-- `constCirc` evaluates to `b`. -/
@[simp] theorem constCirc_eval (n : Nat) (b : Bool) (x : Fin n → Bool) :
    (constCirc n b).eval x = b := rfl

/-- `inputCirc` is well-formed. -/
theorem inputCirc_wellFormed (n : Nat) (i : Fin n) (pos : Bool) :
    (inputCirc n i pos).WellFormed :=
  ⟨rfl, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩

/-- `inputCirc` has size `0`. -/
@[simp] theorem inputCirc_size (n : Nat) (i : Fin n) (pos : Bool) :
    (inputCirc n i pos).size = 0 := rfl

/-- `inputCirc` has depth `0`. -/
@[simp] theorem inputCirc_depth (n : Nat) (i : Fin n) (pos : Bool) :
    (inputCirc n i pos).depth = 0 := rfl

/-- `inputCirc` evaluates to `x i` (or `!(x i)` when `pos = false`). -/
@[simp] theorem inputCirc_eval (n : Nat) (i : Fin n) (pos : Bool) (x : Fin n → Bool) :
    (inputCirc n i pos).eval x = (if pos then x i else !(x i)) := rfl

/-- Reindex all input wires of an `AC0Circ m₁` along `f : Fin m₁ → Fin m₂`. -/
def AC0Circ.mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (C : AC0Circ m₁) : AC0Circ m₂ :=
  ⟨C.gates.map (AC0Gate.mapInput f), C.output.mapInput f⟩

/-- `AC0Circ.mapInput` preserves well-formedness. -/
theorem AC0Circ.mapInput_wellFormed {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) {C : AC0Circ m₁}
    (hwf : C.WellFormed) : (C.mapInput f).WellFormed := by
  refine ⟨by simp [AC0Circ.mapInput, hwf.1], fun ⟨i, hi⟩ => ?_⟩
  simp only [AC0Circ.mapInput, List.length_map] at hi ⊢
  rw [List.getElem_map, AC0Gate.valid_mapInput]
  exact hwf.2 ⟨i, hi⟩

/-- `AC0Circ.mapInput` preserves circuit size. -/
@[simp] theorem AC0Circ.mapInput_size {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (C : AC0Circ m₁) :
    (C.mapInput f).size = C.size := by
  simp [AC0Circ.mapInput, AC0Circ.size]

private theorem gateDepthsFrom_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂)
    (gs : List (AC0Gate m₁)) (prev : List Nat) :
    gateDepthsFrom (gs.map (AC0Gate.mapInput f)) prev = gateDepthsFrom gs prev := by
  unfold gateDepthsFrom
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, AC0Gate.depthOf_mapInput, ih]

/-- `AC0Circ.mapInput` preserves circuit depth. -/
@[simp] theorem AC0Circ.mapInput_depth {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (C : AC0Circ m₁) :
    (C.mapInput f).depth = C.depth := by
  simp [AC0Circ.mapInput, AC0Circ.depth, gateDepths, gateDepthsFrom_mapInput]

private theorem evalGates_mapInput {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂)
    (x : Fin m₂ → Bool) (gs : List (AC0Gate m₁)) (prev : List Bool) :
    evalGates x (gs.map (AC0Gate.mapInput f)) prev = evalGates (fun i => x (f i)) gs prev := by
  unfold evalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, AC0Gate.eval_mapInput, ih]

/-- Evaluating `C.mapInput f` on `x` equals evaluating `C` on `x ∘ f`. -/
@[simp] theorem AC0Circ.mapInput_eval {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂)
    (C : AC0Circ m₁) (x : Fin m₂ → Bool) :
    (C.mapInput f).eval x = C.eval (fun i => x (f i)) := by
  simp [AC0Circ.mapInput, AC0Circ.eval, evalGates_mapInput]

/-- Hardwire the `r` random coin wires of `C : AC0Circ (n + r)` with fixed coins `ρ`. -/
def AC0Circ.fixCoins {n r : Nat} (C : AC0Circ (n + r)) (ρ : Fin r → Bool) : AC0Circ n :=
  ⟨C.gates.map (AC0Gate.fixRight ρ), C.output.fixRight ρ⟩

/-- `AC0Circ.fixCoins` preserves well-formedness. -/
theorem AC0Circ.fixCoins_wellFormed {n r : Nat} {C : AC0Circ (n + r)} (hwf : C.WellFormed)
    (ρ : Fin r → Bool) : (C.fixCoins ρ).WellFormed := by
  refine ⟨by simp [AC0Circ.fixCoins, hwf.1], fun ⟨i, hi⟩ => ?_⟩
  simp only [AC0Circ.fixCoins, List.length_map] at hi ⊢
  rw [List.getElem_map, AC0Gate.valid_fixRight]
  exact hwf.2 ⟨i, hi⟩

/-- `AC0Circ.fixCoins` preserves circuit size. -/
@[simp] theorem AC0Circ.fixCoins_size {n r : Nat} (C : AC0Circ (n + r)) (ρ : Fin r → Bool) :
    (C.fixCoins ρ).size = C.size := by
  simp [AC0Circ.fixCoins, AC0Circ.size]

private theorem gateDepthsFrom_fixRight {n r : Nat} (ρ : Fin r → Bool)
    (gs : List (AC0Gate (n + r))) (prev : List Nat) :
    gateDepthsFrom (gs.map (AC0Gate.fixRight ρ)) prev = gateDepthsFrom gs prev := by
  unfold gateDepthsFrom
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, AC0Gate.depthOf_fixRight, ih]

/-- `AC0Circ.fixCoins` preserves circuit depth. -/
@[simp] theorem AC0Circ.fixCoins_depth {n r : Nat} (C : AC0Circ (n + r)) (ρ : Fin r → Bool) :
    (C.fixCoins ρ).depth = C.depth := by
  simp [AC0Circ.fixCoins, AC0Circ.depth, gateDepths, gateDepthsFrom_fixRight]

private theorem evalGates_fixRight {n r : Nat} (ρ : Fin r → Bool)
    (x : Fin n → Bool) (gs : List (AC0Gate (n + r))) (prev : List Bool) :
    evalGates x (gs.map (AC0Gate.fixRight ρ)) prev = evalGates (appendVec x ρ) gs prev := by
  unfold evalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, AC0Gate.eval_fixRight, ih]

/-- Evaluating `C.fixCoins ρ` on `x` equals evaluating `C` on `appendVec x ρ`. -/
@[simp] theorem AC0Circ.fixCoins_eval {n r : Nat} (C : AC0Circ (n + r)) (ρ : Fin r → Bool)
    (x : Fin n → Bool) : (C.fixCoins ρ).eval x = C.eval (appendVec x ρ) := by
  simp [AC0Circ.fixCoins, AC0Circ.eval, evalGates_fixRight]

/-! ## Section 3: Unbounded Fan-In `OR` and `AND` Circuit Combinators -/

private def collectStep {n : Nat} (acc : List (AC0Gate n) × List (WireRef n))
    (C : AC0Circ n) : List (AC0Gate n) × List (WireRef n) :=
  let off := acc.1.length
  (acc.1 ++ C.gates.map (AC0Gate.shift off), acc.2 ++ [C.output.shift off])

private def collectCircs {n : Nat} (Cs : List (AC0Circ n)) :
    List (AC0Gate n) × List (WireRef n) :=
  Cs.foldl collectStep ([], [])

/-- Combine a list of `AC0Circ n` circuits using a single top `AND` (`isAnd = true`) or `OR`
(`isAnd = false`) gate, adding `+1` depth and summing gate counts plus `1`. -/
def combineMany (isAnd : Bool) {n : Nat} (Cs : List (AC0Circ n)) : AC0Circ n :=
  let res := collectCircs Cs
  let topGate : AC0Gate n := if isAnd then .andGate res.2 else .orGate res.2
  ⟨res.1 ++ [topGate], .gate res.1.length true⟩

/-- Unbounded fan-in `OR` over a list of `AC0Circ n` circuits. -/
def orMany {n : Nat} (Cs : List (AC0Circ n)) : AC0Circ n :=
  combineMany false Cs

/-- Unbounded fan-in `AND` over a list of `AC0Circ n` circuits. -/
def andMany {n : Nat} (Cs : List (AC0Circ n)) : AC0Circ n :=
  combineMany true Cs

/-- Binary `OR` of two `AC0Circ n` circuits in `+1` depth. -/
def orPair {n : Nat} (C₁ C₂ : AC0Circ n) : AC0Circ n :=
  orMany [C₁, C₂]

/-- Binary `AND` of two `AC0Circ n` circuits in `+1` depth. -/
def andPair {n : Nat} (C₁ C₂ : AC0Circ n) : AC0Circ n :=
  andMany [C₁, C₂]

/-- Unbounded fan-in `OR` over a `Fin k`-indexed family of `AC0Circ n` circuits. -/
def orK {n k : Nat} (Cs : Fin k → AC0Circ n) : AC0Circ n :=
  orMany ((List.finRange k).map Cs)

/-- Unbounded fan-in `AND` over a `Fin k`-indexed family of `AC0Circ n` circuits. -/
def andK {n k : Nat} (Cs : Fin k → AC0Circ n) : AC0Circ n :=
  andMany ((List.finRange k).map Cs)

private theorem collectCircs_spec {n : Nat} (Cs : List (AC0Circ n))
    (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (collectCircs Cs).1.length = (Cs.map AC0Circ.size).sum ∧
    (collectCircs Cs).2.length = Cs.length ∧
    (∀ i : Nat, i < (collectCircs Cs).1.length →
      ((collectCircs Cs).1.getD i (.andGate [])).valid i = true) ∧
    (∀ r ∈ (collectCircs Cs).2, r.valid (collectCircs Cs).1.length = true) ∧
    (∀ d : Nat, (∀ C ∈ Cs, C.depth ≤ d) →
      (∀ x ∈ gateDepths (collectCircs Cs).1, x ≤ d) ∧
      (∀ r ∈ (collectCircs Cs).2, r.depthOf (gateDepths (collectCircs Cs).1) ≤ d)) ∧
    (∀ (x : Fin n → Bool),
      (collectCircs Cs).2.map (fun r => r.eval x (evalGates x (collectCircs Cs).1 [])) =
        Cs.map (fun C => C.eval x)) := by
  induction Cs using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ h => absurd h List.not_mem_nil,
        fun _ _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
        fun _ => rfl⟩
  | append_singleton Cs C ih =>
      have hwf_pre : ∀ C' ∈ Cs, C'.WellFormed :=
        fun C' hC' => hwf C' (List.mem_append_left [C] hC')
      have hwf_C : C.WellFormed := hwf C (List.mem_append_right Cs List.mem_cons_self)
      obtain ⟨hp_sz, hp_len, hp_wf, hp_out, hp_dep, hp_eval⟩ := ih hwf_pre
      let prev := collectCircs Cs
      have hstep : collectCircs (Cs ++ [C]) = collectStep prev C := by
        unfold collectCircs; rw [List.foldl_append]; rfl
      rw [hstep]
      dsimp only [collectStep]
      let off := prev.1.length
      let shifted := C.gates.map (AC0Gate.shift off)
      let newGs := prev.1 ++ shifted
      let newOut := C.output.shift off
      have hlen_gs : shifted.length = C.size := by
        simp [shifted, AC0Circ.size]
      have hsz : newGs.length = ((Cs ++ [C]).map AC0Circ.size).sum := by
        simp [newGs, hlen_gs, List.map_append, List.sum_append, hp_sz, prev]
      have hlen2 : (prev.2 ++ [newOut]).length = (Cs ++ [C]).length := by
        simp [hp_len, prev]
      have hwf_new : ∀ i : Nat, i < newGs.length →
          (newGs.getD i (.andGate [])).valid i = true := by
        intro i hi
        by_cases hlt : i < prev.1.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            ← List.getD_eq_getElem?_getD]
          exact hp_wf i hlt
        · have hge : prev.1.length ≤ i := Nat.le_of_not_lt hlt
          have hsub : i - prev.1.length < C.gates.length := by
            simp only [newGs, List.length_append, shifted, List.length_map] at hi
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
            List.getElem?_eq_getElem (by simpa [shifted] using hsub), Option.getD_some]
          simp only [shifted, List.getElem_map]
          have hadd : i - prev.1.length + prev.1.length = i := Nat.sub_add_cancel hge
          have hval := hwf_C.2 ⟨i - prev.1.length, hsub⟩
          have hsh := AC0Gate.valid_shift off (i - prev.1.length) (C.gates[i - prev.1.length])
          rw [hadd] at hsh
          rw [hsh]
          exact hval
      have hout_new : ∀ r ∈ prev.2 ++ [newOut], r.valid newGs.length = true := by
        intro r hr
        rcases List.mem_append.mp hr with hrp | hrs
        · exact WireRef.valid_mono (by simp [newGs, prev]) (hp_out r hrp)
        · simp only [List.mem_singleton] at hrs
          rw [hrs]
          dsimp only [newOut, newGs, off]
          rw [List.length_append, hlen_gs, AC0Circ.size, Nat.add_comm prev.1.length C.gates.length,
            WireRef.valid_shift]
          exact hwf_C.1
      have hgd_eq : gateDepths newGs = gateDepths prev.1 ++ gateDepths C.gates := by
        unfold gateDepths
        rw [gateDepthsFrom_append]
        have hgd_len : (gateDepthsFrom prev.1 []).length = off := by
          rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
        have h := gateDepthsFrom_shift_append C.gates hwf_C.2 (gateDepthsFrom prev.1 [])
        rw [hgd_len] at h
        exact h
      have hgd_len_prev : (gateDepths prev.1).length = off := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have hdep_new : ∀ d : Nat, (∀ C' ∈ Cs ++ [C], C'.depth ≤ d) →
          (∀ x ∈ gateDepths newGs, x ≤ d) ∧
          (∀ r ∈ prev.2 ++ [newOut], r.depthOf (gateDepths newGs) ≤ d) := by
        intro d hd
        have hd_pre : ∀ C' ∈ Cs, C'.depth ≤ d :=
          fun C' hC' => hd C' (List.mem_append_left [C] hC')
        have hd_C : C.depth ≤ d := hd C (List.mem_append_right Cs List.mem_cons_self)
        obtain ⟨hdp1, hdp2⟩ := hp_dep d hd_pre
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [hgd_eq] at hx
          rcases List.mem_append.mp hx with hxp | hxc
          · exact hdp1 x hxp
          · exact le_trans (mem_le_foldl_max hxc) hd_C
        · intro r hr
          rw [hgd_eq]
          rcases List.mem_append.mp hr with hrp | hrs
          · have hst : r.depthOf (gateDepths prev.1 ++ gateDepths C.gates) =
                r.depthOf (gateDepths prev.1) := by
              have := WireRef.depthOf_stable shifted (gateDepthsFrom prev.1 [])
                (by rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]; exact hp_out r hrp)
              have hgd2 : gateDepthsFrom shifted (gateDepthsFrom prev.1 []) =
                  gateDepths prev.1 ++ gateDepths C.gates := by
                rw [← gateDepthsFrom_append]; exact hgd_eq
              simpa [gateDepths, hgd2] using this
            rw [hst]
            exact hdp2 r hrp
          · simp only [List.mem_singleton] at hrs
            rw [hrs]
            have hgd_len_C : (gateDepths C.gates).length = C.gates.length := by
              unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
            have hsh := WireRef.depthOf_shift_append (gateDepths prev.1) (gateDepths C.gates)
              (hgd_len_C ▸ hwf_C.1)
            rw [hgd_len_prev] at hsh
            rw [hsh]
            exact le_trans (WireRef.depthOf_le_depth C C.output) hd_C
      have hev_new : ∀ x : Fin n → Bool,
          (prev.2 ++ [newOut]).map (fun r => r.eval x (evalGates x newGs [])) =
          (Cs ++ [C]).map (fun C' => C'.eval x) := by
        intro x
        have hev_eq : evalGates x newGs [] = evalGates x prev.1 [] ++ evalGates x C.gates [] := by
          rw [show newGs = prev.1 ++ shifted from rfl, evalGates_append]
          have hev_len : (evalGates x prev.1 []).length = off := by
            rw [evalGates_length, List.length_nil, Nat.zero_add]
          have h := evalGates_shift_append x C.gates hwf_C.2 (evalGates x prev.1 [])
          rw [hev_len] at h
          exact h
        rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
        congr 1
        · rw [← hp_eval x]
          apply List.map_congr_left
          intro r hr
          have hst : r.eval x (evalGates x newGs []) = r.eval x (evalGates x prev.1 []) := by
            rw [show newGs = prev.1 ++ shifted from rfl, evalGates_append]
            exact WireRef.eval_stable x shifted (evalGates x prev.1 [])
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hp_out r hr)
          exact hst
        · have hev_len_prev : (evalGates x prev.1 []).length = off := by
            rw [evalGates_length, List.length_nil, Nat.zero_add]
          have hev_len_C : (evalGates x C.gates []).length = C.gates.length := by
            rw [evalGates_length, List.length_nil, Nat.zero_add]
          rw [hev_eq]
          have hsh := WireRef.eval_shift_append x (evalGates x prev.1 []) (evalGates x C.gates [])
            (hev_len_C ▸ hwf_C.1)
          rw [hev_len_prev] at hsh
          simpa [newOut, off, AC0Circ.eval] using hsh
      exact ⟨hsz, hlen2, hwf_new, hout_new, hdep_new, hev_new⟩

/-- `combineMany isAnd Cs` is well-formed whenever every circuit in `Cs` is well-formed. -/
theorem combineMany_wellFormed (isAnd : Bool) {n : Nat} {Cs : List (AC0Circ n)}
    (hwf : ∀ C ∈ Cs, C.WellFormed) : (combineMany isAnd Cs).WellFormed := by
  obtain ⟨_, _, hwf_gs, hout, _, _⟩ := collectCircs_spec Cs hwf
  unfold combineMany
  refine ⟨by simp [WireRef.valid], fun ⟨i, hi⟩ => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < (collectCircs Cs).1.length
  · rw [List.getElem_append_left hlt]
    have hget := hwf_gs i hlt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
  · have hieq : i = (collectCircs Cs).1.length := by omega
    subst hieq
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    cases isAnd <;> simpa [AC0Gate.valid, List.all_eq_true] using hout

/-- Gate count of `combineMany isAnd Cs` is `(Cs.map AC0Circ.size).sum + 1`. -/
theorem combineMany_size (isAnd : Bool) {n : Nat} {Cs : List (AC0Circ n)}
    (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (combineMany isAnd Cs).size = (Cs.map AC0Circ.size).sum + 1 := by
  obtain ⟨hsz, _⟩ := collectCircs_spec Cs hwf
  simp [combineMany, AC0Circ.size, hsz]

/-- Depth of `combineMany isAnd Cs` is at most `d + 1` whenever all `C ∈ Cs` have `C.depth ≤ d`. -/
theorem combineMany_depth_le (isAnd : Bool) {n : Nat} {Cs : List (AC0Circ n)}
    (hwf : ∀ C ∈ Cs, C.WellFormed) (d : Nat) (hdep : ∀ C ∈ Cs, C.depth ≤ d) :
    (combineMany isAnd Cs).depth ≤ d + 1 := by
  obtain ⟨_, _, _, hout, hdep_c, _⟩ := collectCircs_spec Cs hwf
  obtain ⟨hds, houts⟩ := hdep_c d hdep
  unfold combineMany AC0Circ.depth gateDepths
  rw [gateDepthsFrom_append]
  set prevDs := gateDepthsFrom (collectCircs Cs).1 []
  set topGate : AC0Gate n := if isAnd then .andGate (collectCircs Cs).2 else .orGate (collectCircs Cs).2
  have htop_le : topGate.depthOf prevDs ≤ d + 1 := by
    cases isAnd
    · exact AC0Gate.depthOf_le_succ_of_forall prevDs (.orGate (collectCircs Cs).2) d houts
    · exact AC0Gate.depthOf_le_succ_of_forall prevDs (.andGate (collectCircs Cs).2) d houts
  have h1 : ∀ (g : AC0Gate n) (ds : List Nat), gateDepthsFrom [g] ds = ds ++ [g.depthOf ds] :=
    fun _ _ => rfl
  rw [h1]
  apply foldl_max_le_of_forall (Nat.zero_le _)
  intro x hx
  rcases List.mem_append.mp hx with hxp | hxt
  · exact le_trans (hds x hxp) (Nat.le_succ d)
  · simp only [List.mem_singleton] at hxt
    rw [hxt]
    exact htop_le

/-- Exact evaluation of `orMany Cs`: logical OR of `C.eval x` across `C ∈ Cs`. -/
theorem orMany_eval {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed)
    (x : Fin n → Bool) : (orMany Cs).eval x = Cs.any (fun C => C.eval x) := by
  obtain ⟨_, _, _, _, _, hev⟩ := collectCircs_spec Cs hwf
  unfold orMany combineMany
  conv_lhs => unfold AC0Circ.eval
  dsimp only
  rw [evalGates_append]
  have hlen : (evalGates x (collectCircs Cs).1 []).length = (collectCircs Cs).1.length := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  have h1 : ∀ (g : AC0Gate n) (acc : List Bool), evalGates x [g] acc = acc ++ [g.eval x acc] :=
    fun _ _ => rfl
  rw [h1]
  simp only [WireRef.eval, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some, Bool.false_eq_true, ↓reduceIte, AC0Gate.eval]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hrev⟩
    have hm : r.eval x (evalGates x (collectCircs Cs).1 []) ∈
        (collectCircs Cs).2.map (fun r => r.eval x (evalGates x (collectCircs Cs).1 [])) :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [hev x] at hm
    obtain ⟨C, hC, hCev⟩ := List.mem_map.mp hm
    exact ⟨C, hC, hCev ▸ hrev⟩
  · rintro ⟨C, hC, hCev⟩
    have hm : C.eval x ∈ Cs.map (fun C => C.eval x) := List.mem_map.mpr ⟨C, hC, rfl⟩
    rw [← hev x] at hm
    obtain ⟨r, hr, hrev⟩ := List.mem_map.mp hm
    exact ⟨r, hr, hrev ▸ hCev⟩

/-- Exact evaluation of `andMany Cs`: logical AND of `C.eval x` across `C ∈ Cs`. -/
theorem andMany_eval {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed)
    (x : Fin n → Bool) : (andMany Cs).eval x = Cs.all (fun C => C.eval x) := by
  obtain ⟨_, _, _, _, _, hev⟩ := collectCircs_spec Cs hwf
  unfold andMany combineMany
  conv_lhs => unfold AC0Circ.eval
  dsimp only
  rw [evalGates_append]
  have hlen : (evalGates x (collectCircs Cs).1 []).length = (collectCircs Cs).1.length := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  have h1 : ∀ (g : AC0Gate n) (acc : List Bool), evalGates x [g] acc = acc ++ [g.eval x acc] :=
    fun _ _ => rfl
  rw [h1]
  simp only [WireRef.eval, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some, ↓reduceIte, AC0Gate.eval]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h C hC
    have hm : C.eval x ∈ Cs.map (fun C => C.eval x) := List.mem_map.mpr ⟨C, hC, rfl⟩
    rw [← hev x] at hm
    obtain ⟨r, hr, hrev⟩ := List.mem_map.mp hm
    exact hrev ▸ h r hr
  · intro h r hr
    have hm : r.eval x (evalGates x (collectCircs Cs).1 []) ∈
        (collectCircs Cs).2.map (fun r => r.eval x (evalGates x (collectCircs Cs).1 [])) :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [hev x] at hm
    obtain ⟨C, hC, hCev⟩ := List.mem_map.mp hm
    exact hCev ▸ h C hC

/-- `orMany` preserves well-formedness. -/
theorem orMany_wellFormed {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (orMany Cs).WellFormed :=
  combineMany_wellFormed false hwf

/-- `andMany` preserves well-formedness. -/
theorem andMany_wellFormed {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (andMany Cs).WellFormed :=
  combineMany_wellFormed true hwf

/-- Size of `orMany Cs`. -/
theorem orMany_size {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (orMany Cs).size = (Cs.map AC0Circ.size).sum + 1 :=
  combineMany_size false hwf

/-- Size of `andMany Cs`. -/
theorem andMany_size {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed) :
    (andMany Cs).size = (Cs.map AC0Circ.size).sum + 1 :=
  combineMany_size true hwf

/-- Depth bound of `orMany Cs`. -/
theorem orMany_depth_le {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed)
    (d : Nat) (hdep : ∀ C ∈ Cs, C.depth ≤ d) : (orMany Cs).depth ≤ d + 1 :=
  combineMany_depth_le false hwf d hdep

/-- Depth bound of `andMany Cs`. -/
theorem andMany_depth_le {n : Nat} {Cs : List (AC0Circ n)} (hwf : ∀ C ∈ Cs, C.WellFormed)
    (d : Nat) (hdep : ∀ C ∈ Cs, C.depth ≤ d) : (andMany Cs).depth ≤ d + 1 :=
  combineMany_depth_le true hwf d hdep

/-- `orPair C₁ C₂` is well-formed. -/
theorem orPair_wellFormed {n : Nat} {C₁ C₂ : AC0Circ n} (h1 : C₁.WellFormed) (h2 : C₂.WellFormed) :
    (orPair C₁ C₂).WellFormed :=
  orMany_wellFormed fun C hC => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> assumption

/-- `andPair C₁ C₂` is well-formed. -/
theorem andPair_wellFormed {n : Nat} {C₁ C₂ : AC0Circ n} (h1 : C₁.WellFormed) (h2 : C₂.WellFormed) :
    (andPair C₁ C₂).WellFormed :=
  andMany_wellFormed fun C hC => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> assumption

/-- Exact evaluation of `orPair C₁ C₂`. -/
theorem orPair_eval {n : Nat} {C₁ C₂ : AC0Circ n} (h1 : C₁.WellFormed) (h2 : C₂.WellFormed)
    (x : Fin n → Bool) : (orPair C₁ C₂).eval x = (C₁.eval x || C₂.eval x) := by
  have h := orMany_eval (Cs := [C₁, C₂])
    (fun C hC => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> assumption) x
  simpa [orPair] using h

/-- Exact evaluation of `andPair C₁ C₂`. -/
theorem andPair_eval {n : Nat} {C₁ C₂ : AC0Circ n} (h1 : C₁.WellFormed) (h2 : C₂.WellFormed)
    (x : Fin n → Bool) : (andPair C₁ C₂).eval x = (C₁.eval x && C₂.eval x) := by
  have h := andMany_eval (Cs := [C₁, C₂])
    (fun C hC => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> assumption) x
  simpa [andPair] using h

/-- `orK Cs` is well-formed whenever each `Cs j` is well-formed. -/
theorem orK_wellFormed {n k : Nat} {Cs : Fin k → AC0Circ n} (hwf : ∀ j, (Cs j).WellFormed) :
    (orK Cs).WellFormed :=
  orMany_wellFormed fun _ h => let ⟨j, _, hj⟩ := List.mem_map.mp h; hj ▸ hwf j

/-- `andK Cs` is well-formed whenever each `Cs j` is well-formed. -/
theorem andK_wellFormed {n k : Nat} {Cs : Fin k → AC0Circ n} (hwf : ∀ j, (Cs j).WellFormed) :
    (andK Cs).WellFormed :=
  andMany_wellFormed fun _ h => let ⟨j, _, hj⟩ := List.mem_map.mp h; hj ▸ hwf j

/-- `orK Cs` evaluates to `true` iff some `j : Fin k` has `(Cs j).eval x = true`. -/
theorem orK_eval_eq_true_iff {n k : Nat} {Cs : Fin k → AC0Circ n}
    (hwf : ∀ j, (Cs j).WellFormed) (x : Fin n → Bool) :
    (orK Cs).eval x = true ↔ ∃ j : Fin k, (Cs j).eval x = true := by
  unfold orK
  rw [orMany_eval (fun _ h => let ⟨j, _, hj⟩ := List.mem_map.mp h; hj ▸ hwf j)]
  simp only [List.any_map, List.any_eq_true, Function.comp_def, List.mem_finRange, true_and]

/-- `andK Cs` evaluates to `true` iff every `j : Fin k` has `(Cs j).eval x = true`. -/
theorem andK_eval_eq_true_iff {n k : Nat} {Cs : Fin k → AC0Circ n}
    (hwf : ∀ j, (Cs j).WellFormed) (x : Fin n → Bool) :
    (andK Cs).eval x = true ↔ ∀ j : Fin k, (Cs j).eval x = true := by
  unfold andK
  rw [andMany_eval (fun _ h => let ⟨j, _, hj⟩ := List.mem_map.mp h; hj ▸ hwf j)]
  simp only [List.all_map, List.all_eq_true, Function.comp_def, List.mem_finRange, true_implies]

end Circuits

/-! ## Section 4: Probabilistic `AC⁰` Circuits, Error Predicates, and Parallel Repetition -/

section ProbabilisticCircuits

/-- Probabilistic `AC⁰` circuit on `n` deterministic inputs and `r` uniformly random bits. -/
abbrev ProbAC0 (n r : Nat) : Type := AC0Circ (n + r)

/-- Evaluate a `ProbAC0 n r` circuit on input `x` and random string `ρ`. -/
def ProbAC0.evalCoins {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) (ρ : Fin r → Bool) :
    Bool :=
  AC0Circ.eval C (appendVec x ρ)

/-- Exact rational acceptance probability of `C : ProbAC0 n r` on input `x` over uniform
`ρ : Fin r → Bool`. -/
def accProb {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) : ℚ :=
  ((Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true)).card : ℚ) /
    (2 ^ r : ℚ)

/-- Exact rational error probability `Pr_ρ[C(x, ρ) ≠ target]`. -/
def errProb {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) (target : Bool) : ℚ :=
  ((Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) ≠ target)).card : ℚ) /
    (2 ^ r : ℚ)

/-- Non-negativity of `accProb`. -/
theorem accProb_nonneg {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    0 ≤ accProb C x := by
  unfold accProb
  positivity

/-- Upper bound `accProb C x ≤ 1`. -/
theorem accProb_le_one {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    accProb C x ≤ 1 := by
  unfold accProb
  have hcard : (Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true)).card ≤
      2 ^ r := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin r → Bool)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ r := by simp
  have hpos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

/-- Exact complementation law `accProb C.negate x = 1 - accProb C x`. -/
theorem accProb_negate {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    accProb C.negate x = 1 - accProb C x := by
  unfold accProb
  have hsum :
      (Finset.univ.filter (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true)).card +
      (Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true)).card = 2 ^ r := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true))
        (Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true)) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AC0Circ.negate_eval,
        Bool.not_eq_true'] at h1 h2
      rw [h1] at h2
      cases h2
    have hunion :
        Finset.univ.filter (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true) ∪
        Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true) =
        Finset.univ := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        AC0Circ.negate_eval, Bool.not_eq_true', iff_true]
      cases C.eval (appendVec x ρ) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hq : ((Finset.univ.filter
      (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true)).card : ℚ) =
      (2 ^ r : ℚ) -
      ((Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true)).card : ℚ) := by
    have := congrArg (fun k : Nat => (k : ℚ)) hsum
    push_cast at this
    linarith
  have hpos : (2 ^ r : ℚ) ≠ 0 := by positivity
  rw [hq, sub_div, div_self hpos]

/-- On `target = true`, `errProb C x true = 1 - accProb C x`. -/
theorem errProb_true {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    errProb C x true = 1 - accProb C x := by
  unfold errProb
  have heq : Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) ≠ true) =
      Finset.univ.filter (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true) := by
    ext ρ
    simp [AC0Circ.negate_eval]
  rw [heq]
  exact accProb_negate C x

/-- On `target = false`, `errProb C x false = accProb C x`. -/
theorem errProb_false {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    errProb C x false = accProb C x := by
  unfold errProb accProb
  have heq : Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) ≠ false) =
      Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true) := by
    ext ρ
    simp
  rw [heq]

/-- A deterministic circuit viewed with `r = 0` coins has `accProb` equal to `1` or `0`. -/
theorem accProb_zero_coins {n : Nat} (C : ProbAC0 n 0) (x : Fin n → Bool) :
    accProb C x = if C.eval (appendVec x (fun u => absurd u.isLt (Nat.not_lt_zero _)))
      then 1 else 0 := by
  unfold accProb
  have hsub : ∀ ρ : Fin 0 → Bool, ρ = (fun u => absurd u.isLt (Nat.not_lt_zero _)) :=
    fun ρ => funext fun u => absurd u.isLt (Nat.not_lt_zero _)
  cases hev : C.eval (appendVec x (fun u => absurd u.isLt (Nat.not_lt_zero _)))
  · have hfilt : Finset.univ.filter (fun ρ : Fin 0 → Bool => C.eval (appendVec x ρ) = true) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hsub ρ, hev]
      decide
    simp [hfilt]
  · have hfilt : Finset.univ.filter (fun ρ : Fin 0 → Bool => C.eval (appendVec x ρ) = true) =
        Finset.univ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hsub ρ, hev]
    simp [hfilt]

/-- One-sided error threshold `δ`: accepts `L` with probability `≥ δ`, rejects `Lᶜ` with `0`. -/
def OneSidedErr {n r : Nat} (C : ProbAC0 n r) (L : (Fin n → Bool) → Bool) (δ : ℚ) : Prop :=
  ∀ x : Fin n → Bool, (L x = true → δ ≤ accProb C x) ∧ (L x = false → accProb C x = 0)

/-- Two-sided error thresholds `(p₀, p₁)`: rejects `Lᶜ` at `≤ p₀`, accepts `L` at `≥ p₁`. -/
def TwoSidedErr {n r : Nat} (C : ProbAC0 n r) (L : (Fin n → Bool) → Bool)
    (p₀ p₁ : ℚ) : Prop :=
  ∀ x : Fin n → Bool, (L x = true → p₁ ≤ accProb C x) ∧ (L x = false → accProb C x ≤ p₀)

/-- Promise two-sided error thresholds `(p₀, p₁)` on disjoint predicates `(Yes, No)`. -/
def PromiseTwoSidedErr {n r : Nat} (C : ProbAC0 n r)
    (Yes No : (Fin n → Bool) → Prop) (p₀ p₁ : ℚ) : Prop :=
  ∀ x : Fin n → Bool, (Yes x → p₁ ≤ accProb C x) ∧ (No x → accProb C x ≤ p₀)

/-- Polynomial-gap two-sided error: `TwoSidedErr C L p₀ p₁` together with `δ ≤ p₁ - p₀`. -/
def PolyGapErr {n r : Nat} (C : ProbAC0 n r) (L : (Fin n → Bool) → Bool)
    (p₀ p₁ δ : ℚ) : Prop :=
  TwoSidedErr C L p₀ p₁ ∧ δ ≤ p₁ - p₀

/-- Every total `TwoSidedErr` is a `PromiseTwoSidedErr` on `(L · = true, L · = false)`. -/
theorem TwoSidedErr.toPromise {n r : Nat} {C : ProbAC0 n r} {L : (Fin n → Bool) → Bool}
    {p₀ p₁ : ℚ} (h : TwoSidedErr C L p₀ p₁) :
    PromiseTwoSidedErr C (fun x => L x = true) (fun x => L x = false) p₀ p₁ := h

/-- Reindex the `(n + r)` inputs of copy `j : Fin k` into `(n + k * r)` total wires. -/
def copyEmbedding (n r k : Nat) (j : Fin k) : Fin (n + r) → Fin (n + k * r) :=
  fun i =>
    if h : i.val < n then ⟨i.val, by omega⟩
    else
      have hu : i.val - n < r := by omega
      have hmul : j.val * r + (i.val - n) < k * r := by
        calc j.val * r + (i.val - n) < j.val * r + r := Nat.add_lt_add_left hu _
          _ = (j.val + 1) * r := (Nat.succ_mul j.val r).symm
          _ ≤ k * r := Nat.mul_le_mul_right r j.isLt
      ⟨n + (j.val * r + (i.val - n)), by omega⟩

/-- Splitting a flat coin string `Fin (k * r) → Bool` into `k` independent `r`-bit blocks. -/
def blockEquiv (k r : Nat) : (Fin (k * r) → Bool) ≃ (Fin k → Fin r → Bool) where
  toFun ρ j u :=
    have hmul : j.val * r + u.val < k * r := by
      calc j.val * r + u.val < j.val * r + r := Nat.add_lt_add_left u.isLt _
        _ = (j.val + 1) * r := (Nat.succ_mul j.val r).symm
        _ ≤ k * r := Nat.mul_le_mul_right r j.isLt
    ρ ⟨j.val * r + u.val, hmul⟩
  invFun b idx :=
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact absurd idx.isLt (by simp)
      · exact hpos
    b ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr idx.isLt⟩
      ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩
  left_inv ρ := by
    funext idx
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact absurd idx.isLt (by simp)
      · exact hpos
    exact congrArg ρ (Fin.ext (by
      dsimp only
      rw [Nat.mul_comm (idx.val / r) r]
      exact Nat.div_add_mod idx.val r))
  right_inv b := by
    funext j u
    have hr_pos : 0 < r := Nat.zero_lt_of_lt u.isLt
    have hdiv : (j.val * r + u.val) / r = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    have hmod : (j.val * r + u.val) % r = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    exact congr (congrArg b (Fin.ext hdiv)) (Fin.ext hmod)

/-- `appendVec x ρ` restricted through `copyEmbedding n r k j` is `appendVec x (blockEquiv k r ρ j)`. -/
theorem appendVec_comp_copyEmbedding {n r k : Nat} (x : Fin n → Bool)
    (ρ : Fin (k * r) → Bool) (j : Fin k) :
    (fun i => appendVec x ρ (copyEmbedding n r k j i)) =
      appendVec x (blockEquiv k r ρ j) := by
  funext i
  by_cases hi : i.val < n
  · simp [copyEmbedding, hi, appendVec]
  · have hnot : ¬ (n + (j.val * r + (i.val - n)) < n) := by omega
    dsimp only [copyEmbedding, appendVec, blockEquiv]
    simp only [hi, ↓reduceDIte, hnot]
    exact congrArg ρ (Fin.ext (Nat.add_sub_cancel_left n (j.val * r + (i.val - n))))

/-- Parallel `OR` of `k` independent copies of `C : ProbAC0 n r`. -/
def repOR {n r : Nat} (k : Nat) (C : ProbAC0 n r) : ProbAC0 n (k * r) :=
  orMany ((List.finRange k).map fun j => C.mapInput (copyEmbedding n r k j))

/-- Parallel `AND` of `k` independent copies of `C : ProbAC0 n r`. -/
def repAND {n r : Nat} (k : Nat) (C : ProbAC0 n r) : ProbAC0 n (k * r) :=
  andMany ((List.finRange k).map fun j => C.mapInput (copyEmbedding n r k j))

/-- `repOR k C` preserves well-formedness. -/
theorem repOR_wellFormed {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repOR k C).WellFormed := by
  apply orMany_wellFormed
  intro C' hC'
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
  exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

/-- `repAND k C` preserves well-formedness. -/
theorem repAND_wellFormed {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repAND k C).WellFormed := by
  apply andMany_wellFormed
  intro C' hC'
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
  exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Gate count of `repOR k C` equals `k * C.size + 1`. -/
theorem repOR_size {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repOR k C).size = k * C.size + 1 := by
  unfold repOR
  rw [orMany_size]
  · rw [List.map_map]
    have hconst : (List.finRange k).map (AC0Circ.size ∘ fun j => C.mapInput (copyEmbedding n r k j)) =
        (List.finRange k).map (fun _ => C.size) := by
      apply List.map_congr_left
      intro j _
      simp
    rw [hconst, sum_map_const, List.length_finRange]
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

/-- Gate count of `repAND k C` equals `k * C.size + 1`. -/
theorem repAND_size {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repAND k C).size = k * C.size + 1 := by
  unfold repAND
  rw [andMany_size]
  · rw [List.map_map]
    have hconst : (List.finRange k).map (AC0Circ.size ∘ fun j => C.mapInput (copyEmbedding n r k j)) =
        (List.finRange k).map (fun _ => C.size) := by
      apply List.map_congr_left
      intro j _
      simp
    rw [hconst, sum_map_const, List.length_finRange]
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

/-- Depth of `repOR k C` is at most `C.depth + 1`. -/
theorem repOR_depth_le {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repOR k C).depth ≤ C.depth + 1 := by
  unfold repOR
  apply orMany_depth_le
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    simp

/-- Depth of `repAND k C` is at most `C.depth + 1`. -/
theorem repAND_depth_le {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (repAND k C).depth ≤ C.depth + 1 := by
  unfold repAND
  apply andMany_depth_le
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    simp

/-- `repOR k C` accepts `(x, ρ)` iff some block `blockEquiv k r ρ j` is accepted by `C`. -/
theorem repOR_eval_iff {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) (ρ : Fin (k * r) → Bool) :
    (repOR k C).eval (appendVec x ρ) = true ↔
      ∃ j : Fin k, C.eval (appendVec x (blockEquiv k r ρ j)) = true := by
  unfold repOR
  rw [orMany_eval]
  · simp only [List.any_map, List.any_eq_true, Function.comp_def, List.mem_finRange, true_and,
      AC0Circ.mapInput_eval, appendVec_comp_copyEmbedding]
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

/-- `repAND k C` accepts `(x, ρ)` iff every block `blockEquiv k r ρ j` is accepted by `C`. -/
theorem repAND_eval_iff {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) (ρ : Fin (k * r) → Bool) :
    (repAND k C).eval (appendVec x ρ) = true ↔
      ∀ j : Fin k, C.eval (appendVec x (blockEquiv k r ρ j)) = true := by
  unfold repAND
  rw [andMany_eval]
  · simp only [List.all_map, List.all_eq_true, Function.comp_def, List.mem_finRange, true_implies,
      AC0Circ.mapInput_eval, appendVec_comp_copyEmbedding]
  · intro C' hC'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    exact C.mapInput_wellFormed (copyEmbedding n r k j) hwf

private theorem card_filter_forall_fin {α : Type} [Fintype α] [DecidableEq α]
    (k : Nat) (P : α → Bool) :
    (Finset.univ.filter (fun b : Fin k → α => ∀ j : Fin k, P (b j) = true)).card =
      (Finset.univ.filter (fun a : α => P a = true)).card ^ k := by
  induction k with
  | zero =>
      have huniq : Finset.univ.filter (fun b : Fin 0 → α => ∀ j : Fin 0, P (b j) = true) =
          Finset.univ := by
        ext b
        simp
      rw [huniq, Finset.card_univ, pow_zero]
      exact Fintype.card_unique
  | succ k ih =>
      let S := Finset.univ.filter (fun a : α => P a = true)
      let T := Finset.univ.filter (fun b : Fin k → α => ∀ j : Fin k, P (b j) = true)
      have hcard :
          (Finset.univ.filter (fun b : Fin (k + 1) → α => ∀ j : Fin (k + 1), P (b j) = true)).card =
          (S ×ˢ T).card := by
        refine Finset.card_bij
          (fun b _ => (b 0, fun j : Fin k => b j.succ)) ?_ ?_ ?_
        · intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          rw [Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb' 0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hb' j.succ⟩⟩
        · intro b₁ _ b₂ _ heq
          obtain ⟨h0, htail⟩ := Prod.ext_iff.mp heq
          funext j
          refine Fin.cases h0 ?_ j
          intro i
          exact congrFun htail i
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun j => Fin.cases ?_ ?_ j⟩
            · exact (Finset.mem_filter.mp hp1).2
            · intro i; exact (Finset.mem_filter.mp hp2).2 i
          · ext <;> simp [Fin.cons]
      rw [hcard, Finset.card_product, ih, pow_succ']

/-- Exact product-probability identity for `repAND`:
`accProb (repAND k C) x = (accProb C x) ^ k`. -/
theorem accProb_repAND {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) :
    accProb (repAND k C) x = (accProb C x) ^ k := by
  unfold accProb
  have hcard :
      (Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
        (repAND k C).eval (appendVec x ρ) = true)).card =
      (Finset.univ.filter (fun σ : Fin r → Bool => C.eval (appendVec x σ) = true)).card ^ k := by
    rw [← card_filter_forall_fin k (fun σ : Fin r → Bool => C.eval (appendVec x σ))]
    refine Finset.card_bij (fun ρ _ => blockEquiv k r ρ) ?_ ?_ ?_
    · intro ρ hρ
      have hρ' := (Finset.mem_filter.mp hρ).2
      rw [repAND_eval_iff k hwf] at hρ'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ'⟩
    · intro ρ₁ _ ρ₂ _ heq
      exact (blockEquiv k r).injective heq
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨(blockEquiv k r).symm b, ?_, (blockEquiv k r).apply_symm_apply b⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [repAND_eval_iff k hwf]
      intro j
      rw [(blockEquiv k r).apply_symm_apply b]
      exact hb' j
  rw [hcard]
  push_cast
  rw [div_pow, Nat.mul_comm k r, pow_mul]

/-- Exact product-probability identity for `repOR`:
`accProb (repOR k C) x = 1 - (1 - accProb C x) ^ k`. -/
theorem accProb_repOR {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) :
    accProb (repOR k C) x = 1 - (1 - accProb C x) ^ k := by
  have hcompl : accProb (repOR k C) x = 1 - accProb (repAND k C.negate) x := by
    have hdisj :
        (Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
          (repOR k C).eval (appendVec x ρ) = true)).card +
        (Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
          (repAND k C.negate).eval (appendVec x ρ) = true)).card = 2 ^ (k * r) := by
      have hd : Disjoint
          (Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
            (repOR k C).eval (appendVec x ρ) = true))
          (Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
            (repAND k C.negate).eval (appendVec x ρ) = true)) := by
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        have h1' := (repOR_eval_iff k hwf x ρ).mp (Finset.mem_filter.mp h1).2
        have h2' := (repAND_eval_iff k (C.negate_wellFormed hwf) x ρ).mp
          (Finset.mem_filter.mp h2).2
        obtain ⟨j, hj⟩ := h1'
        have hj2 := h2' j
        simp only [AC0Circ.negate_eval, Bool.not_eq_true'] at hj2
        rw [hj] at hj2
        cases hj2
      have hu :
          Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
            (repOR k C).eval (appendVec x ρ) = true) ∪
          Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
            (repAND k C.negate).eval (appendVec x ρ) = true) = Finset.univ := by
        ext ρ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hor : (repOR k C).eval (appendVec x ρ) = true
        · exact Or.inl hor
        · refine Or.inr ?_
          rw [repAND_eval_iff k (C.negate_wellFormed hwf)]
          intro j
          simp only [AC0Circ.negate_eval, Bool.not_eq_true']
          by_contra hc
          have htrue : C.eval (appendVec x (blockEquiv k r ρ j)) = true := by
            cases hv : C.eval (appendVec x (blockEquiv k r ρ j)) <;> simp_all
          exact hor ((repOR_eval_iff k hwf x ρ).mpr ⟨j, htrue⟩)
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    unfold accProb
    have hq : ((Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
        (repOR k C).eval (appendVec x ρ) = true)).card : ℚ) =
        (2 ^ (k * r) : ℚ) -
        ((Finset.univ.filter (fun ρ : Fin (k * r) → Bool =>
          (repAND k C.negate).eval (appendVec x ρ) = true)).card : ℚ) := by
      have := congrArg (fun m : Nat => (m : ℚ)) hdisj
      push_cast at this
      linarith
    have hne : (2 ^ (k * r) : ℚ) ≠ 0 := by positivity
    rw [hq, sub_div, div_self hne]
  rw [hcompl, accProb_repAND k (C.negate_wellFormed hwf) x, accProb_negate]

end ProbabilisticCircuits

end PNP.ABO84ProbAC0CircuitCore
