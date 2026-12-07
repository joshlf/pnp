/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Concrete Fan-in-2 Circuits, Programmable Switches, König 2-Coloring, & Beneš Networks

This module lays the combinatorial and circuit-theoretic foundation for Leslie G. Valiant's
STOC '76 universal circuit construction (*Universal circuits (Preliminary Report)*,
STOC '76, pp. 196–203, 1976, `doi:10.1145/800113.803649`; cf. V. E. Beneš 1964 and
I. Wegener, *The Complexity of Boolean Functions*, Ch. 6, 1987):

1. **Concrete Fan-in-2 Boolean Circuits (`BinOp`, `GateSpec`, `BoolCircuit`):**
   - Full binary basis `B₂` of all 16 two-input Boolean truth tables (`BinOp`), together with
     an explicit `{const, NOT, AND, OR}` sub-basis predicate (`GateSpec.IsAON`), acyclic
     well-formedness (`CircuitWF`), recursion-based semantics (`evalWire`), prefix-invariance
     (`evalWire_append`), and a linear-time forward-pass array evaluator (`evalWireTable`)
     proven equivalent to `evalWire` (`evalWireTable_eq_evalWire`).
   - Explicit gate-level realizations of a 2-to-1 multiplexer (`muxGateAON`, 4 `{NOT,AND,OR}`
     gates) and 2-input programmable swap switches both in `{NOT, AND, OR}` (`switchGateAON`,
     7 gates) and in `B₂` (`switchGateB2`, **4 gates**: `XOR`, `AND`, `XOR`, `XOR`).
2. **Dihedral Involution 2-Coloring & König's `Δ = 2` Edge-Coloring Theorem:**
   - Completely computable 2-coloring (`dihedralColor`) for any pair of fixed-point-free
     involutions `α, β : Equiv.Perm (Fin N)` via the dihedral conjugation identity
     `α * τ^m = τ^(-m) * α` (`τ = β * α`), proving that every `(α, β)`-component splits into
     two disjoint `τ`-orbits swapped by both `α` and `β`.
   - Doubling every edge of a degree-`≤ 2` bipartite multigraph (`Fin E ⊕ Fin E`) converts
     open paths into even cycles and yields a constructive 2-edge-coloring (`konigColor2`)
     for every degree-`≤ 2` bipartite multigraph (`konig_bipartite_deg2_coloring`).
3. **Recursive Beneš Permutation Networks (`benesNet` / `evalBenes`) & Flagship Theorem 1:**
   - Recursive Beneš network on `2^k` wires with `2k - 1` switch stages and exact switch count
     `(2k - 1) * 2^(k - 1)` for `k ≥ 1` (`benesSwitchCount_eq`), plus an explicit gate-level
     realization (`benesCircuitB2`) using `4 * (2k - 1) * 2^(k - 1)` fan-in-2 gates.
   - **Flagship Theorem 1 (`benes_rearrangeable`):** constructive computable routing algorithm
     `benesRoute k π` proving that for every `k : Nat` and every permutation
     `π : Equiv.Perm (Fin (2^k))`, `evalBenes k (benesRoute k π) v = fun i => v (π⁻¹ i)`.
4. **Copy-Routing / Fan-out-`≤ 2` Bipartite Routing Extension (`benesDoubleRoute`):**
   - Extending partial injections on `Fin N` to permutations (`extendPartialInj`) combines
     with `konigColor2` and `benesRoute` to route every degree-`≤ 2` bipartite multigraph
     (and every bounded-fan-out function `g : Fin (2^k) → Fin (2^k)` with fiber size `≤ 2`)
     through two parallel Beneš networks (`benes_double_routes_deg2_bipartite`,
     `benes_routes_bounded_fanout_fn`).
-/

set_option autoImplicit false

namespace PNP.Valiant76BenesSwitchNetworkCore

/-! ## Section 1: Concrete Fan-in-2 Boolean Circuits and Programmable Switches -/

/-- A truth table specifying one of the 16 binary Boolean operations `Bool → Bool → Bool`. -/
structure BinOp where
  -- Output on `(false, false)`.
  t00 : Bool
  -- Output on `(false, true)`.
  t01 : Bool
  -- Output on `(true, false)`.
  t10 : Bool
  -- Output on `(true, true)`.
  t11 : Bool
  deriving DecidableEq, Repr

/-- Evaluates a binary Boolean operation `op` on inputs `a, b : Bool`. -/
@[simp] def BinOp.eval (op : BinOp) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.t00
  | false, true  => op.t01
  | true,  false => op.t10
  | true,  true  => op.t11

/-- Constant `false` binary gate. -/
def BinOp.constFalse : BinOp := ⟨false, false, false, false⟩
/-- Constant `true` binary gate. -/
def BinOp.constTrue : BinOp := ⟨true, true, true, true⟩
/-- Left projection `(a, b) ↦ a`. -/
def BinOp.idLeft : BinOp := ⟨false, false, true, true⟩
/-- Right projection `(a, b) ↦ b`. -/
def BinOp.idRight : BinOp := ⟨false, true, false, true⟩
/-- Left negation `(a, b) ↦ !a`. -/
def BinOp.notLeft : BinOp := ⟨true, true, false, false⟩
/-- Logical conjunction `(a, b) ↦ a && b`. -/
def BinOp.and : BinOp := ⟨false, false, false, true⟩
/-- Logical disjunction `(a, b) ↦ a || b`. -/
def BinOp.or : BinOp := ⟨false, true, true, true⟩
/-- Exclusive-or `(a, b) ↦ xor a b`. -/
def BinOp.xor : BinOp := ⟨false, true, true, false⟩
/-- Swaps the argument order of a binary Boolean operation: `(a, b) ↦ op.eval b a`. -/
def BinOp.swapArgs (op : BinOp) : BinOp := ⟨op.t00, op.t10, op.t01, op.t11⟩

/-- Evaluating `op.swapArgs` on `(a, b)` equals evaluating `op` on `(b, a)`. -/
@[simp] theorem BinOp.eval_swapArgs (op : BinOp) (a b : Bool) :
    op.swapArgs.eval a b = op.eval b a := by
  cases a <;> cases b <;> rfl

/-- `BinOp.and` evaluates to `a && b`. -/
@[simp] theorem BinOp.eval_and (a b : Bool) : BinOp.and.eval a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- `BinOp.or` evaluates to `a || b`. -/
@[simp] theorem BinOp.eval_or (a b : Bool) : BinOp.or.eval a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- `BinOp.xor` evaluates to `Bool.xor a b`. -/
@[simp] theorem BinOp.eval_xor (a b : Bool) : BinOp.xor.eval a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

/-- `BinOp.idLeft` evaluates to `a`. -/
@[simp] theorem BinOp.eval_idLeft (a b : Bool) : BinOp.idLeft.eval a b = a := by
  cases a <;> cases b <;> rfl

/-- `BinOp.idRight` evaluates to `b`. -/
@[simp] theorem BinOp.eval_idRight (a b : Bool) : BinOp.idRight.eval a b = b := by
  cases a <;> cases b <;> rfl

/-- `BinOp.notLeft` evaluates to `!a`. -/
@[simp] theorem BinOp.eval_notLeft (a b : Bool) : BinOp.notLeft.eval a b = !a := by
  cases a <;> cases b <;> rfl

/-- `BinOp.constFalse` evaluates to `false`. -/
@[simp] theorem BinOp.eval_constFalse (a b : Bool) : BinOp.constFalse.eval a b = false := by
  cases a <;> cases b <;> rfl

/-- `BinOp.constTrue` evaluates to `true`. -/
@[simp] theorem BinOp.eval_constTrue (a b : Bool) : BinOp.constTrue.eval a b = true := by
  cases a <;> cases b <;> rfl

/-- A single gate specification in a topologically ordered fan-in-2 Boolean circuit.
Wires `0 .. n - 1` are external inputs; gate `j` sits at wire index `n + j`. -/
inductive GateSpec where
  -- Constant Boolean wire.
  | const (b : Bool)
  -- Unary buffer / copy of wire `a` (fan-in 1).
  | id (a : Nat)
  -- Unary negation of wire `a`.
  | not (a : Nat)
  -- Arbitrary fan-in-2 Boolean gate `op` applied to wires `l` and `r`.
  | bin (op : BinOp) (l r : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying gates strictly in the standard `{const, NOT, AND, OR}` basis. -/
def GateSpec.IsAON : GateSpec → Prop
  | .const _ => True
  | .id _ => True
  | .not _ => True
  | .bin op _ _ => op = BinOp.and ∨ op = BinOp.or

/-- Well-formedness of a gate placed at wire index `w`: all referenced wires are strictly `< w`. -/
def GateWF (w : Nat) : GateSpec → Prop
  | .const _ => True
  | .id a => a < w
  | .not a => a < w
  | .bin _ l r => l < w ∧ r < w

/-- Well-formedness of a list of gates on `n` input wires: every gate `j` references only wires `< n + j`. -/
def CircuitWF (n : Nat) (gs : List GateSpec) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), GateWF (n + j) gs[j]

/-- Every gate in a gate list lies in the `{const, NOT, AND, OR}` basis. -/
def AllAON (gs : List GateSpec) : Prop :=
  ∀ g ∈ gs, g.IsAON

/-- Recursive semantic value of wire `w` in a fan-in-2 gate list `gs` on `n` inputs `x`. -/
def evalWire (n : Nat) (gs : List GateSpec) (x : Fin n → Bool) (w : Nat) : Bool :=
  if h : w < n then
    x ⟨w, h⟩
  else
    match gs[w - n]? with
    | none => false
    | some (.const b) => b
    | some (.id a) => if _ : a < w then evalWire n gs x a else false
    | some (.not a) => if _ : a < w then !(evalWire n gs x a) else false
    | some (.bin op l r) =>
        op.eval
          (if _ : l < w then evalWire n gs x l else false)
          (if _ : r < w then evalWire n gs x r else false)
termination_by w

/-- On an input wire `w < n`, `evalWire` returns `x ⟨w, h⟩`. -/
theorem evalWire_input (n : Nat) (gs : List GateSpec) (x : Fin n → Bool) (w : Nat) (h : w < n) :
    evalWire n gs x w = x ⟨w, h⟩ := by
  rw [evalWire]
  simp only [h, ↓reduceDIte]

/-- On a `.const b` gate at index `n + j`, `evalWire` returns `b`. -/
theorem evalWire_const {n j : Nat} {gs : List GateSpec} {x : Fin n → Bool} {b : Bool}
    (hg : gs[j]? = some (.const b)) :
    evalWire n gs x (n + j) = b := by
  rw [evalWire]
  have hlt : ¬ (n + j < n) := by omega
  simp [hlt, hg]

/-- On a `.id a` buffer gate at index `n + j` with `a < n + j`, `evalWire` returns `evalWire ... a`. -/
theorem evalWire_id {n j a : Nat} {gs : List GateSpec} {x : Fin n → Bool}
    (hg : gs[j]? = some (.id a)) (ha : a < n + j) :
    evalWire n gs x (n + j) = evalWire n gs x a := by
  rw [evalWire]
  have hlt : ¬ (n + j < n) := by omega
  simp [hlt, hg, ha]

/-- On a `.not a` gate at index `n + j` with `a < n + j`, `evalWire` returns `!evalWire ... a`. -/
theorem evalWire_not {n j a : Nat} {gs : List GateSpec} {x : Fin n → Bool}
    (hg : gs[j]? = some (.not a)) (ha : a < n + j) :
    evalWire n gs x (n + j) = !(evalWire n gs x a) := by
  rw [evalWire]
  have hlt : ¬ (n + j < n) := by omega
  simp [hlt, hg, ha]

/-- On a `.bin op l r` gate at index `n + j` with `l, r < n + j`, `evalWire` applies `op.eval`. -/
theorem evalWire_bin {n j l r : Nat} {op : BinOp} {gs : List GateSpec} {x : Fin n → Bool}
    (hg : gs[j]? = some (.bin op l r)) (hl : l < n + j) (hr : r < n + j) :
    evalWire n gs x (n + j) = op.eval (evalWire n gs x l) (evalWire n gs x r) := by
  rw [evalWire]
  have hlt : ¬ (n + j < n) := by omega
  simp [hlt, hg, hl, hr]

/-- Prefix invariance: appending additional gates does not alter the value of any existing wire `< n + gs.length`. -/
theorem evalWire_append (n : Nat) (gs gs' : List GateSpec) (x : Fin n → Bool) :
    ∀ w < n + gs.length, evalWire n (gs ++ gs') x w = evalWire n gs x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hlt : w < n
    · rw [evalWire_input _ _ _ _ hlt, evalWire_input _ _ _ _ hlt]
    · have hj : w - n < gs.length := by omega
      have hget : (gs ++ gs')[w - n]? = gs[w - n]? := by
        rw [List.getElem?_append_left hj]
      conv_lhs => rw [evalWire]; simp only [hlt, ↓reduceDIte, hget]
      conv_rhs => rw [evalWire]; simp only [hlt, ↓reduceDIte]
      cases hspec : gs[w - n]? with
      | none => rfl
      | some g =>
        cases g with
        | const b => rfl
        | id a =>
          by_cases ha : a < w
          · simp only [ha, ↓reduceDIte, ih a ha (by omega)]
          · simp only [ha, ↓reduceDIte]
        | not a =>
          by_cases ha : a < w
          · simp only [ha, ↓reduceDIte, ih a ha (by omega)]
          · simp only [ha, ↓reduceDIte]
        | bin op l r =>
          by_cases hl : l < w <;> by_cases hr : r < w
          · simp only [hl, hr, ↓reduceDIte, ih l hl (by omega), ih r hr (by omega)]
          · simp only [hl, hr, ↓reduceDIte, ih l hl (by omega)]
          · simp only [hl, hr, ↓reduceDIte, ih r hr (by omega)]
          · simp only [hl, hr, ↓reduceDIte]

/-- Well-formedness of an appended gate list `gs ++ gs'`. -/
theorem circuitWF_append {n : Nat} {gs gs' : List GateSpec}
    (h1 : CircuitWF n gs)
    (h2 : ∀ (j : Nat) (hj : j < gs'.length), GateWF (n + gs.length + j) gs'[j]) :
    CircuitWF n (gs ++ gs') := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hlt : j < gs.length
  · rw [List.getElem_append_left hlt]
    exact h1 j hlt
  · have hj' : j - gs.length < gs'.length := by omega
    rw [List.getElem_append_right (by omega)]
    have hidx : n + j = n + gs.length + (j - gs.length) := by omega
    rw [hidx]
    exact h2 (j - gs.length) hj'

/-- Linear-time forward-pass evaluator storing all wire values `0 .. n + gs.length - 1` in an `Array Bool`. -/
def evalWireTable (n : Nat) (gs : List GateSpec) (x : Fin n → Bool) : Array Bool :=
  let init : Array Bool := Array.ofFn x
  gs.foldl
    (fun acc g =>
      let w := acc.size
      let v : Bool :=
        match g with
        | .const b => b
        | .id a => if h : a < w then acc[a]'h else false
        | .not a => if h : a < w then !(acc[a]'h) else false
        | .bin op l r =>
            op.eval (if hl : l < w then acc[l]'hl else false)
                    (if hr : r < w then acc[r]'hr else false)
      acc.push v)
    init

private theorem evalWireTable_foldl_spec (n : Nat) (x : Fin n → Bool) :
    ∀ (gs : List GateSpec) (pref : List GateSpec) (acc : Array Bool),
      acc.size = n + pref.length →
      (∀ (w : Nat) (hw : w < acc.size), acc[w]'hw = evalWire n pref x w) →
      let res := gs.foldl
        (fun a g =>
          let w := a.size
          let v : Bool :=
            match g with
            | .const b => b
            | .id idx => if h : idx < w then a[idx]'h else false
            | .not idx => if h : idx < w then !(a[idx]'h) else false
            | .bin op l r =>
                op.eval (if hl : l < w then a[l]'hl else false)
                        (if hr : r < w then a[r]'hr else false)
          a.push v)
        acc
      res.size = n + (pref ++ gs).length ∧
      (∀ (w : Nat) (hw : w < res.size), res[w]'hw = evalWire n (pref ++ gs) x w) := by
  intro gs
  induction gs with
  | nil =>
    intro pref acc hsize hacc
    simpa [List.append_nil] using ⟨hsize, hacc⟩
  | cons g rest ih =>
    intro pref acc hsize hacc
    let v : Bool :=
      match g with
      | .const b => b
      | .id idx => if h : idx < acc.size then acc[idx]'h else false
      | .not idx => if h : idx < acc.size then !(acc[idx]'h) else false
      | .bin op l r =>
          op.eval (if hl : l < acc.size then acc[l]'hl else false)
                  (if hr : r < acc.size then acc[r]'hr else false)
    have hstep_size : (acc.push v).size = n + (pref ++ [g]).length := by
      simp [Array.size_push, hsize, List.length_append]; omega
    have hstep_val :
        ∀ (w : Nat) (hw : w < (acc.push v).size),
          (acc.push v)[w]'hw = evalWire n (pref ++ [g]) x w := by
      intro w hw
      by_cases hlt : w < acc.size
      · rw [Array.getElem_push_lt hlt, hacc w hlt]
        exact (evalWire_append n pref [g] x w (by omega)).symm
      · have hweq : w = acc.size := by
          rw [Array.size_push] at hw
          omega
        subst hweq
        rw [Array.getElem_push_eq]
        have hidx : acc.size = n + pref.length := hsize
        have hget : (pref ++ [g])[pref.length]? = some g := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
        cases g with
        | const b =>
          rw [hidx, evalWire_const hget]
        | id a =>
          dsimp only [v]
          have hnotlt : ¬ (n + pref.length < n) := by omega
          by_cases ha : a < acc.size
          · have ha' : a < n + pref.length := by omega
            simp only [ha, ↓reduceDIte]
            rw [hacc a ha, hidx, evalWire_id hget ha', evalWire_append n pref [.id a] x a ha']
          · have ha' : ¬ (a < n + pref.length) := by omega
            simp only [ha, ↓reduceDIte]
            rw [hidx, evalWire]
            simp [hnotlt, ha']
        | not a =>
          dsimp only [v]
          have hnotlt : ¬ (n + pref.length < n) := by omega
          by_cases ha : a < acc.size
          · have ha' : a < n + pref.length := by omega
            simp only [ha, ↓reduceDIte]
            rw [hacc a ha, hidx, evalWire_not hget ha', evalWire_append n pref [.not a] x a ha']
          · have ha' : ¬ (a < n + pref.length) := by omega
            simp only [ha, ↓reduceDIte]
            rw [hidx, evalWire]
            simp [hnotlt, ha']
        | bin op l r =>
          dsimp only [v]
          have hnotlt : ¬ (n + pref.length < n) := by omega
          have hL : (if hl : l < acc.size then acc[l]'hl else false) =
              (if hl : l < n + pref.length then evalWire n (pref ++ [.bin op l r]) x l else false) := by
            by_cases hl : l < acc.size
            · have hl' : l < n + pref.length := by omega
              simp only [hl, hl', ↓reduceDIte, hacc l hl, evalWire_append n pref [.bin op l r] x l hl']
            · have hl' : ¬ (l < n + pref.length) := by omega
              simp only [hl, hl', ↓reduceDIte]
          have hR : (if hr : r < acc.size then acc[r]'hr else false) =
              (if hr : r < n + pref.length then evalWire n (pref ++ [.bin op l r]) x r else false) := by
            by_cases hr : r < acc.size
            · have hr' : r < n + pref.length := by omega
              simp only [hr, hr', ↓reduceDIte, hacc r hr, evalWire_append n pref [.bin op l r] x r hr']
            · have hr' : ¬ (r < n + pref.length) := by omega
              simp only [hr, hr', ↓reduceDIte]
          rw [hL, hR]
          conv_rhs => rw [hidx, evalWire]; simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, hget]
    have hrec := ih (pref ++ [g]) (acc.push v) hstep_size hstep_val
    simpa [List.foldl_cons, List.append_assoc, v] using hrec

/-- Size of the forward-pass wire table `evalWireTable n gs x` equals `n + gs.length`. -/
theorem evalWireTable_size (n : Nat) (gs : List GateSpec) (x : Fin n → Bool) :
    (evalWireTable n gs x).size = n + gs.length := by
  have h0 : (Array.ofFn x).size = n + ([] : List GateSpec).length := by simp
  have hv : ∀ (w : Nat) (hw : w < (Array.ofFn x).size),
      (Array.ofFn x)[w]'hw = evalWire n [] x w := by
    intro w hw
    have hw' : w < n := by simpa using hw
    rw [Array.getElem_ofFn, evalWire_input n [] x w hw']
  simpa [evalWireTable] using (evalWireTable_foldl_spec n x gs [] (Array.ofFn x) h0 hv).1

/-- Every entry of the linear-time table `evalWireTable n gs x` equals `evalWire n gs x w`. -/
theorem evalWireTable_eq_evalWire (n : Nat) (gs : List GateSpec) (x : Fin n → Bool)
    (w : Nat) (hw : w < n + gs.length) :
    (evalWireTable n gs x)[w]'(by rw [evalWireTable_size]; exact hw) = evalWire n gs x w := by
  have h0 : (Array.ofFn x).size = n + ([] : List GateSpec).length := by simp
  have hv : ∀ (u : Nat) (hu : u < (Array.ofFn x).size),
      (Array.ofFn x)[u]'hu = evalWire n [] x u := by
    intro u hu
    have hu' : u < n := by simpa using hu
    rw [Array.getElem_ofFn, evalWire_input n [] x u hu']
  have hspec := (evalWireTable_foldl_spec n x gs [] (Array.ofFn x) h0 hv).2
  exact hspec w (by change w < (evalWireTable n gs x).size; rw [evalWireTable_size]; exact hw)

/-- A concrete single-output fan-in-2 Boolean circuit on `n` input bits. -/
structure BoolCircuit (n : Nat) where
  -- List of gates in topological order (gate `j` sits at wire index `n + j`).
  gates : List GateSpec
  -- Wire index of the designated circuit output.
  out : Nat
  -- Acyclic well-formedness of all gates.
  wf : CircuitWF n gates
  -- Output wire index is within `0 .. n + gates.length - 1`.
  out_lt : out < n + gates.length

/-- Gate count (size) of a `BoolCircuit`. -/
def BoolCircuit.size {n : Nat} (C : BoolCircuit n) : Nat := C.gates.length

/-- Evaluates a `BoolCircuit n` on input assignment `x : Fin n → Bool`. -/
def BoolCircuit.eval {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  evalWire n C.gates x C.out

/-- Linear-time evaluation of a `BoolCircuit n` using `evalWireTable`. -/
def BoolCircuit.evalFast {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  (evalWireTable n C.gates x)[C.out]'(by rw [evalWireTable_size]; exact C.out_lt)

/-- `BoolCircuit.evalFast` agrees identically with `BoolCircuit.eval`. -/
theorem BoolCircuit.evalFast_eq_eval {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    C.evalFast x = C.eval x :=
  evalWireTable_eq_evalWire n C.gates x C.out C.out_lt

/-- Explicit 4-gate `{NOT, AND, OR}` multiplexer gadget placed starting at wire `base`:
computes `if c then b else a` at output wire `base + 3`. -/
def muxGateAON (c a b base : Nat) : List GateSpec :=
  [ .not c,
    .bin BinOp.and base a,
    .bin BinOp.and c b,
    .bin BinOp.or (base + 1) (base + 2) ]

/-- `muxGateAON` uses exactly 4 gates. -/
@[simp] theorem muxGateAON_length (c a b base : Nat) :
    (muxGateAON c a b base).length = 4 := rfl

/-- Every gate in `muxGateAON` lies in `{const, NOT, AND, OR}`. -/
theorem muxGateAON_allAON (c a b base : Nat) : AllAON (muxGateAON c a b base) := by
  intro g hg
  simp only [muxGateAON, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [GateSpec.IsAON]

/-- Well-formedness of `muxGateAON` when `c, a, b < base`. -/
theorem muxGateAON_wf {n : Nat} {gs : List GateSpec} {c a b : Nat}
    (hc : c < n + gs.length) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    ∀ (j : Nat) (hj : j < (muxGateAON c a b (n + gs.length)).length),
      GateWF (n + gs.length + j) (muxGateAON c a b (n + gs.length))[j] := by
  intro j hj
  rcases j with _ | _ | _ | _ | j
  · simp [muxGateAON, GateWF]; omega
  · simp [muxGateAON, GateWF]; omega
  · simp [muxGateAON, GateWF]; omega
  · simp [muxGateAON, GateWF]
  · simp [muxGateAON] at hj; omega

/-- Semantics of `muxGateAON`: wire `n + gs.length + 3` equals `if val c then val b else val a`. -/
theorem evalWire_muxGateAON {n : Nat} {gs : List GateSpec} {x : Fin n → Bool} {c a b : Nat}
    (hc : c < n + gs.length) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    let gs' := gs ++ muxGateAON c a b (n + gs.length)
    evalWire n gs' x (n + gs.length + 3) =
      if evalWire n gs x c then evalWire n gs x b else evalWire n gs x a := by
  intro gs'
  have h0 : gs'[gs.length]? = some (.not c) := by simp [gs', muxGateAON]
  have h1 : gs'[gs.length + 1]? = some (.bin BinOp.and (n + gs.length) a) := by simp [gs', muxGateAON]
  have h2 : gs'[gs.length + 2]? = some (.bin BinOp.and c b) := by simp [gs', muxGateAON]
  have h3 : gs'[gs.length + 3]? = some (.bin BinOp.or (n + gs.length + 1) (n + gs.length + 2)) := by
    simp [gs', muxGateAON]
  have evC : evalWire n gs' x c = evalWire n gs x c := evalWire_append n gs _ x c hc
  have evA : evalWire n gs' x a = evalWire n gs x a := evalWire_append n gs _ x a ha
  have evB : evalWire n gs' x b = evalWire n gs x b := evalWire_append n gs _ x b hb
  have ev0 : evalWire n gs' x (n + gs.length) = !(evalWire n gs x c) := by
    rw [evalWire_not h0 hc, evC]
  have ev1 : evalWire n gs' x (n + gs.length + 1) = (!(evalWire n gs x c) && evalWire n gs x a) := by
    have hidx : n + gs.length + 1 = n + (gs.length + 1) := by omega
    rw [hidx, evalWire_bin h1 (by omega) (by omega), BinOp.eval_and, ev0, evA]
  have ev2 : evalWire n gs' x (n + gs.length + 2) = (evalWire n gs x c && evalWire n gs x b) := by
    have hidx : n + gs.length + 2 = n + (gs.length + 2) := by omega
    rw [hidx, evalWire_bin h2 (by omega) (by omega), BinOp.eval_and, evC, evB]
  have hidx3 : n + gs.length + 3 = n + (gs.length + 3) := by omega
  rw [hidx3, evalWire_bin h3 (by omega) (by omega), BinOp.eval_or, ev1, ev2]
  cases evalWire n gs x c <;> cases evalWire n gs x a <;> cases evalWire n gs x b <;> rfl

/-- Abstract 2-input programmable swap switch semantics:
outputs `(x, y)` when `c = false` and `(y, x)` when `c = true`. -/
@[simp] def switchStep (c x y : Bool) : Bool × Bool :=
  if c then (y, x) else (x, y)

/-- Explicit **4-gate** `B₂` swap-switch gadget (`XOR`, `AND`, `XOR`, `XOR`) placed at `base`:
outputs `out0` at `base + 2` and `out1` at `base + 3`, satisfying `(out0, out1) = switchStep c x y`. -/
def switchGateB2 (c x y base : Nat) : List GateSpec :=
  [ .bin BinOp.xor x y,
    .bin BinOp.and c base,
    .bin BinOp.xor x (base + 1),
    .bin BinOp.xor y (base + 1) ]

/-- `switchGateB2` uses exactly 4 fan-in-2 gates (`≤ 6`). -/
@[simp] theorem switchGateB2_length (c x y base : Nat) :
    (switchGateB2 c x y base).length = 4 := rfl

/-- Well-formedness of `switchGateB2` when `c, x, y < base`. -/
theorem switchGateB2_wf {n : Nat} {gs : List GateSpec} {c x y : Nat}
    (hc : c < n + gs.length) (hx : x < n + gs.length) (hy : y < n + gs.length) :
    ∀ (j : Nat) (hj : j < (switchGateB2 c x y (n + gs.length)).length),
      GateWF (n + gs.length + j) (switchGateB2 c x y (n + gs.length))[j] := by
  intro j hj
  rcases j with _ | _ | _ | _ | j
  · simp [switchGateB2, GateWF]; omega
  · simp [switchGateB2, GateWF]; omega
  · simp [switchGateB2, GateWF]; omega
  · simp [switchGateB2, GateWF]; omega
  · simp [switchGateB2] at hj; omega

/-- Semantics of `switchGateB2`: wires `base + 2` and `base + 3` compute `switchStep c x y`. -/
theorem evalWire_switchGateB2 {n : Nat} {gs : List GateSpec} {inp : Fin n → Bool} {c x y : Nat}
    (hc : c < n + gs.length) (hx : x < n + gs.length) (hy : y < n + gs.length) :
    let gs' := gs ++ switchGateB2 c x y (n + gs.length)
    (evalWire n gs' inp (n + gs.length + 2), evalWire n gs' inp (n + gs.length + 3)) =
      switchStep (evalWire n gs inp c) (evalWire n gs inp x) (evalWire n gs inp y) := by
  intro gs'
  have h0 : gs'[gs.length]? = some (.bin BinOp.xor x y) := by simp [gs', switchGateB2]
  have h1 : gs'[gs.length + 1]? = some (.bin BinOp.and c (n + gs.length)) := by simp [gs', switchGateB2]
  have h2 : gs'[gs.length + 2]? = some (.bin BinOp.xor x (n + gs.length + 1)) := by simp [gs', switchGateB2]
  have h3 : gs'[gs.length + 3]? = some (.bin BinOp.xor y (n + gs.length + 1)) := by simp [gs', switchGateB2]
  have evC : evalWire n gs' inp c = evalWire n gs inp c := evalWire_append n gs _ inp c hc
  have evX : evalWire n gs' inp x = evalWire n gs inp x := evalWire_append n gs _ inp x hx
  have evY : evalWire n gs' inp y = evalWire n gs inp y := evalWire_append n gs _ inp y hy
  have ev0 : evalWire n gs' inp (n + gs.length) = xor (evalWire n gs inp x) (evalWire n gs inp y) := by
    rw [evalWire_bin h0 hx hy, BinOp.eval_xor, evX, evY]
  have ev1 : evalWire n gs' inp (n + gs.length + 1) =
      (evalWire n gs inp c && xor (evalWire n gs inp x) (evalWire n gs inp y)) := by
    have hidx : n + gs.length + 1 = n + (gs.length + 1) := by omega
    rw [hidx, evalWire_bin h1 (by omega) (by omega), BinOp.eval_and, evC, ev0]
  have hidx2 : n + gs.length + 2 = n + (gs.length + 2) := by omega
  have hidx3 : n + gs.length + 3 = n + (gs.length + 3) := by omega
  rw [hidx2, evalWire_bin h2 (by omega) (by omega), BinOp.eval_xor, evX, ev1]
  rw [hidx3, evalWire_bin h3 (by omega) (by omega), BinOp.eval_xor, evY, ev1]
  cases evalWire n gs inp c <;> cases evalWire n gs inp x <;> cases evalWire n gs inp y <;> rfl

/-- Explicit **7-gate** `{NOT, AND, OR}` swap-switch gadget sharing a single `NOT c` gate:
outputs `out0` at `base + 3` and `out1` at `base + 6`, satisfying `(out0, out1) = switchStep c x y`. -/
def switchGateAON (c x y base : Nat) : List GateSpec :=
  [ .not c,
    .bin BinOp.and base x,
    .bin BinOp.and c y,
    .bin BinOp.or (base + 1) (base + 2),
    .bin BinOp.and base y,
    .bin BinOp.and c x,
    .bin BinOp.or (base + 4) (base + 5) ]

/-- `switchGateAON` uses exactly 7 `{NOT, AND, OR}` gates. -/
@[simp] theorem switchGateAON_length (c x y base : Nat) :
    (switchGateAON c x y base).length = 7 := rfl

/-- Every gate in `switchGateAON` lies in `{const, NOT, AND, OR}`. -/
theorem switchGateAON_allAON (c x y base : Nat) : AllAON (switchGateAON c x y base) := by
  intro g hg
  simp only [switchGateAON, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [GateSpec.IsAON]

/-- Semantics of `switchGateAON`: wires `base + 3` and `base + 6` compute `switchStep c x y`. -/
theorem evalWire_switchGateAON {n : Nat} {gs : List GateSpec} {inp : Fin n → Bool} {c x y : Nat}
    (hc : c < n + gs.length) (hx : x < n + gs.length) (hy : y < n + gs.length) :
    let gs' := gs ++ switchGateAON c x y (n + gs.length)
    (evalWire n gs' inp (n + gs.length + 3), evalWire n gs' inp (n + gs.length + 6)) =
      switchStep (evalWire n gs inp c) (evalWire n gs inp x) (evalWire n gs inp y) := by
  intro gs'
  have h0 : gs'[gs.length]? = some (.not c) := by simp [gs', switchGateAON]
  have h1 : gs'[gs.length + 1]? = some (.bin BinOp.and (n + gs.length) x) := by simp [gs', switchGateAON]
  have h2 : gs'[gs.length + 2]? = some (.bin BinOp.and c y) := by simp [gs', switchGateAON]
  have h3 : gs'[gs.length + 3]? = some (.bin BinOp.or (n + gs.length + 1) (n + gs.length + 2)) := by
    simp [gs', switchGateAON]
  have h4 : gs'[gs.length + 4]? = some (.bin BinOp.and (n + gs.length) y) := by simp [gs', switchGateAON]
  have h5 : gs'[gs.length + 5]? = some (.bin BinOp.and c x) := by simp [gs', switchGateAON]
  have h6 : gs'[gs.length + 6]? = some (.bin BinOp.or (n + gs.length + 4) (n + gs.length + 5)) := by
    simp [gs', switchGateAON]
  have evC : evalWire n gs' inp c = evalWire n gs inp c := evalWire_append n gs _ inp c hc
  have evX : evalWire n gs' inp x = evalWire n gs inp x := evalWire_append n gs _ inp x hx
  have evY : evalWire n gs' inp y = evalWire n gs inp y := evalWire_append n gs _ inp y hy
  have ev0 : evalWire n gs' inp (n + gs.length) = !(evalWire n gs inp c) := by
    rw [evalWire_not h0 hc, evC]
  have ev1 : evalWire n gs' inp (n + gs.length + 1) = (!(evalWire n gs inp c) && evalWire n gs inp x) := by
    have hidx : n + gs.length + 1 = n + (gs.length + 1) := by omega
    rw [hidx, evalWire_bin h1 (by omega) (by omega), BinOp.eval_and, ev0, evX]
  have ev2 : evalWire n gs' inp (n + gs.length + 2) = (evalWire n gs inp c && evalWire n gs inp y) := by
    have hidx : n + gs.length + 2 = n + (gs.length + 2) := by omega
    rw [hidx, evalWire_bin h2 (by omega) (by omega), BinOp.eval_and, evC, evY]
  have ev4 : evalWire n gs' inp (n + gs.length + 4) = (!(evalWire n gs inp c) && evalWire n gs inp y) := by
    have hidx : n + gs.length + 4 = n + (gs.length + 4) := by omega
    rw [hidx, evalWire_bin h4 (by omega) (by omega), BinOp.eval_and, ev0, evY]
  have ev5 : evalWire n gs' inp (n + gs.length + 5) = (evalWire n gs inp c && evalWire n gs inp x) := by
    have hidx : n + gs.length + 5 = n + (gs.length + 5) := by omega
    rw [hidx, evalWire_bin h5 (by omega) (by omega), BinOp.eval_and, evC, evX]
  have hidx3 : n + gs.length + 3 = n + (gs.length + 3) := by omega
  have hidx6 : n + gs.length + 6 = n + (gs.length + 6) := by omega
  rw [hidx3, evalWire_bin h3 (by omega) (by omega), BinOp.eval_or, ev1, ev2]
  rw [hidx6, evalWire_bin h6 (by omega) (by omega), BinOp.eval_or, ev4, ev5]
  cases evalWire n gs inp c <;> cases evalWire n gs inp x <;> cases evalWire n gs inp y <;> rfl

/-! ## Section 2: Dihedral Involution 2-Coloring and König's `Δ = 2` Theorem -/

/-- A fixed-point-free involution on `Fin N`. -/
structure FpfInvolution (N : Nat) where
  -- Underlying permutation.
  perm : Equiv.Perm (Fin N)
  -- Involution property `perm (perm x) = x`.
  invol : ∀ x, perm (perm x) = x
  -- Fixed-point-free property `perm x ≠ x`.
  fpf : ∀ x, perm x ≠ x

/-- Applying `α.perm` twice is the identity permutation. -/
theorem FpfInvolution.mul_self {N : Nat} (α : FpfInvolution N) : α.perm * α.perm = 1 := by
  ext x
  exact congrArg Fin.val (α.invol x)

/-- The inverse of a fixed-point-free involution is itself. -/
theorem FpfInvolution.inv_eq {N : Nat} (α : FpfInvolution N) : α.perm⁻¹ = α.perm := by
  rw [inv_eq_iff_mul_eq_one]
  exact α.mul_self

private theorem zpow_dihedral_conj {N : Nat} (α β : FpfInvolution N) :
    ∀ (m : Int) (x : Fin N),
      α.perm (((β.perm * α.perm) ^ m) x) = (((β.perm * α.perm) ^ (-m)) (α.perm x)) := by
  let τ := β.perm * α.perm
  have hstep : α.perm * τ = τ⁻¹ * α.perm := by
    have hτinv : τ⁻¹ = α.perm * β.perm := by
      simp [τ, mul_inv_rev, α.inv_eq, β.inv_eq]
    rw [hτinv]
    simp [τ, mul_assoc]
  have hstep_inv : α.perm * τ⁻¹ = τ * α.perm := by
    have hτinv : τ⁻¹ = α.perm * β.perm := by
      simp [τ, mul_inv_rev, α.inv_eq, β.inv_eq]
    rw [hτinv]
    calc α.perm * (α.perm * β.perm)
        = (α.perm * α.perm) * β.perm := (mul_assoc _ _ _).symm
      _ = β.perm := by rw [α.mul_self, one_mul]
      _ = β.perm * (α.perm * α.perm) := by rw [α.mul_self, mul_one]
      _ = (β.perm * α.perm) * α.perm := (mul_assoc _ _ _).symm
  have hnat : ∀ (k : Nat), α.perm * τ ^ k = (τ⁻¹) ^ k * α.perm := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc α.perm * τ ^ (k + 1)
          = (α.perm * τ ^ k) * τ := by rw [pow_succ, mul_assoc]
        _ = (τ⁻¹) ^ k * (α.perm * τ) := by rw [ih, mul_assoc]
        _ = (τ⁻¹) ^ k * (τ⁻¹ * α.perm) := by rw [hstep]
        _ = (τ⁻¹) ^ (k + 1) * α.perm := by rw [← mul_assoc, ← pow_succ]
  have hnat_inv : ∀ (k : Nat), α.perm * (τ⁻¹) ^ k = τ ^ k * α.perm := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc α.perm * (τ⁻¹) ^ (k + 1)
          = (α.perm * (τ⁻¹) ^ k) * τ⁻¹ := by rw [pow_succ, mul_assoc]
        _ = τ ^ k * (α.perm * τ⁻¹) := by rw [ih, mul_assoc]
        _ = τ ^ k * (τ * α.perm) := by rw [hstep_inv]
        _ = τ ^ (k + 1) * α.perm := by rw [← mul_assoc, ← pow_succ]
  intro m x
  cases m with
  | ofNat k =>
    have heq : α.perm * τ ^ (k : Int) = τ ^ (-(k : Int)) * α.perm := by
      simpa [zpow_natCast, zpow_neg, inv_pow] using hnat k
    simpa [Equiv.Perm.mul_apply] using congrArg (fun p => p x) heq
  | negSucc k =>
    have heq : α.perm * τ ^ (Int.negSucc k) = τ ^ (-(Int.negSucc k)) * α.perm := by
      have hneg : -(Int.negSucc k) = ((k + 1 : Nat) : Int) := rfl
      rw [hneg, zpow_natCast, zpow_negSucc, ← inv_pow]
      exact hnat_inv (k + 1)
    simpa [Equiv.Perm.mul_apply] using congrArg (fun p => p x) heq

/-- Core dihedral disjointness lemma: for any two fixed-point-free involutions `α, β`,
the `τ`-orbit (`τ = β * α`) of any element `x₀` is disjoint from its `α`-image. -/
theorem dihedral_orbit_disjoint_alpha {N : Nat} (α β : FpfInvolution N)
    (x₀ : Fin N) (k j : Int) :
    α.perm (((β.perm * α.perm) ^ k) x₀) ≠ ((β.perm * α.perm) ^ j) x₀ := by
  let τ := β.perm * α.perm
  intro heq
  have h1 : (τ ^ (-j)) (α.perm ((τ ^ k) x₀)) = x₀ := by
    rw [heq, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have h2 : α.perm ((τ ^ (j + k)) x₀) = x₀ := by
    have hconj := zpow_dihedral_conj α β j ((τ ^ k) x₀)
    have h3 : (τ ^ (-j)) (α.perm ((τ ^ k) x₀)) = α.perm ((τ ^ j) ((τ ^ k) x₀)) := hconj.symm
    rw [h3] at h1
    have hmul : (τ ^ j) ((τ ^ k) x₀) = (τ ^ (j + k)) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
    rw [hmul] at h1
    exact h1
  have hαx0 : (τ ^ (j + k)) x₀ = α.perm x₀ := by
    have := congrArg α.perm h2
    simpa [α.invol] using this
  let m : Int := j + k
  rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- Even case `m = r + r`: `z = τ^r x₀` is a fixed point of `α`.
    let z := (τ ^ r) x₀
    have hfix : α.perm z = z := by
      calc α.perm z
          = (τ ^ (-r)) (α.perm x₀) := zpow_dihedral_conj α β r x₀
        _ = (τ ^ (-r)) ((τ ^ m) x₀) := by rw [← hαx0]
        _ = (τ ^ (-r + m)) x₀ := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (τ ^ r) x₀ := by rw [hr]; congr 2; omega
    exact α.fpf z hfix
  · -- Odd case `m = 2 * r + 1`: `z = τ^(r + 1) x₀` is a fixed point of `β`.
    let z := (τ ^ (r + 1)) x₀
    have hαr : α.perm ((τ ^ r) x₀) = z := by
      calc α.perm ((τ ^ r) x₀)
          = (τ ^ (-r)) (α.perm x₀) := zpow_dihedral_conj α β r x₀
        _ = (τ ^ (-r)) ((τ ^ m) x₀) := by rw [← hαx0]
        _ = (τ ^ (-r + m)) x₀ := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (τ ^ (r + 1)) x₀ := by rw [hr]; congr 2; omega
    have hfix : β.perm z = z := by
      calc β.perm z
          = β.perm (α.perm ((τ ^ r) x₀)) := by rw [← hαr]
        _ = (τ * (τ ^ r)) x₀ := rfl
        _ = (τ ^ (1 + r)) x₀ := by rw [← zpow_one_add]
        _ = (τ ^ (r + 1)) x₀ := by congr 2; omega
    exact β.fpf z hfix

private theorem perm_zpow_in_nat_range {N : Nat} (τ : Equiv.Perm (Fin N)) (x : Fin N) :
    ∀ m : Int, ∃ k : Nat, k < N ∧ (τ ^ k) x = (τ ^ m) x := by
  have hord : ∃ d : Nat, 0 < d ∧ d ≤ N ∧ (τ ^ d) x = x := by
    have hne : ¬ Function.Injective (fun i : Fin (N + 1) => (τ ^ i.val) x) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hne
    push Not at hne
    obtain ⟨a, b, hab, hneab⟩ := hne
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hneab.symm (by omega)
    refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have hmul : (τ ^ a.val) ((τ ^ (b.val - a.val)) x) = (τ ^ a.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      exact hab.symm
    exact (τ ^ a.val).injective hmul
  obtain ⟨d, hdpos, hdle, hd⟩ := hord
  have hperiod : ∀ q : Int, (τ ^ (q * (d : Int))) x = x := by
    have hdz : (τ ^ (d : Int)) x = x := by simpa [zpow_natCast] using hd
    have hdinv : (τ ^ (-(d : Int))) x = x := by
      have htmp := congrArg (τ ^ (-(d : Int))) hdz
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at htmp
      exact htmp.symm
    have hnat : ∀ n : Nat, (τ ^ ((n : Int) * (d : Int))) x = x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : ((n + 1 : Nat) : Int) * (d : Int) = (d : Int) + (n : Int) * (d : Int) := by
          push_cast; ring
        rw [hsplit, zpow_add, Equiv.Perm.mul_apply, ih, hdz]
    intro q
    cases q with
    | ofNat n => exact hnat n
    | negSucc n =>
      have hneg : ∀ k : Nat, (τ ^ (-((k : Int) * (d : Int)))) x = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hsplit : -(((k + 1 : Nat) : Int) * (d : Int)) = -(d : Int) + -((k : Int) * (d : Int)) := by
            push_cast; ring
          rw [hsplit, zpow_add, Equiv.Perm.mul_apply, ih, hdinv]
      have hrew : Int.negSucc n * (d : Int) = -(((n + 1 : Nat) : Int) * (d : Int)) := by
        simp [Int.negSucc_eq]; ring
      rw [hrew]
      exact hneg (n + 1)
  intro m
  have hdne : (d : Int) ≠ 0 := by omega
  let r : Int := m % (d : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg m hdne
  have hrlt : r < (d : Int) := Int.emod_lt_of_pos m (by omega)
  refine ⟨r.toNat, by omega, ?_⟩
  have hdecomp : m = r + (m / (d : Int)) * (d : Int) := by
    have := Int.mul_ediv_add_emod m (d : Int)
    dsimp only [r]
    linarith
  have hcast : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr0
  calc (τ ^ r.toNat) x
      = (τ ^ ((r.toNat : Nat) : Int)) x := by rw [zpow_natCast]
    _ = (τ ^ r) x := by rw [hcast]
    _ = (τ ^ r) ((τ ^ ((m / (d : Int)) * (d : Int))) x) := by rw [hperiod (m / (d : Int))]
    _ = (τ ^ (r + (m / (d : Int)) * (d : Int))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
    _ = (τ ^ m) x := by rw [← hdecomp]

/-- The finite `τ`-orbit of `x` (`τ = β * α`). -/
def dihedralOrbit {N : Nat} (α β : FpfInvolution N) (x : Fin N) : Finset (Fin N) :=
  (Finset.range N).image (fun k => ((β.perm * α.perm) ^ k) x)

/-- The connected `(α, β)`-component of `x`: union of its `τ`-orbit and its `α`-shifted `τ`-orbit. -/
def dihedralComponent {N : Nat} (α β : FpfInvolution N) (x : Fin N) : Finset (Fin N) :=
  dihedralOrbit α β x ∪ (dihedralOrbit α β x).image α.perm

private theorem mem_dihedralOrbit_iff {N : Nat} (α β : FpfInvolution N) (x y : Fin N) :
    y ∈ dihedralOrbit α β x ↔ ∃ m : Int, ((β.perm * α.perm) ^ m) x = y := by
  constructor
  · intro hy
    simp only [dihedralOrbit, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact ⟨(k : Int), by rw [zpow_natCast]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨k, hk, heq⟩ := perm_zpow_in_nat_range (β.perm * α.perm) x m
    simp only [dihedralOrbit, Finset.mem_image, Finset.mem_range]
    exact ⟨k, hk, heq⟩

private theorem mem_dihedralComponent_iff {N : Nat} (α β : FpfInvolution N) (x y : Fin N) :
    y ∈ dihedralComponent α β x ↔
      (∃ m : Int, ((β.perm * α.perm) ^ m) x = y) ∨
      (∃ m : Int, α.perm (((β.perm * α.perm) ^ m) x) = y) := by
  simp only [dihedralComponent, Finset.mem_union, Finset.mem_image, mem_dihedralOrbit_iff]
  constructor
  · rintro (h | ⟨z, ⟨m, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, rfl⟩
  · rintro (h | ⟨m, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨((β.perm * α.perm) ^ m) x, ⟨m, rfl⟩, rfl⟩

private theorem self_mem_dihedralComponent {N : Nat} (α β : FpfInvolution N) (x : Fin N) :
    x ∈ dihedralComponent α β x := by
  rw [mem_dihedralComponent_iff]
  exact Or.inl ⟨0, by simp⟩

private theorem dihedralComponent_alpha {N : Nat} (α β : FpfInvolution N) (x : Fin N) :
    dihedralComponent α β (α.perm x) = dihedralComponent α β x := by
  ext y
  rw [mem_dihedralComponent_iff, mem_dihedralComponent_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · refine Or.inr ⟨-m, ?_⟩
      simpa using (zpow_dihedral_conj α β (-m) x)
    · refine Or.inl ⟨-m, ?_⟩
      have h := zpow_dihedral_conj α β (-m) x
      have h2 := congrArg α.perm h
      simpa [α.invol] using h2
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · refine Or.inr ⟨-m, ?_⟩
      have h := zpow_dihedral_conj α β m x
      have h2 := congrArg α.perm h
      simpa [α.invol] using h2.symm
    · refine Or.inl ⟨-m, ?_⟩
      exact (zpow_dihedral_conj α β m x).symm

private theorem dihedralComponent_beta {N : Nat} (α β : FpfInvolution N) (x : Fin N) :
    dihedralComponent α β (β.perm x) = dihedralComponent α β x := by
  have hstep : β.perm x = (β.perm * α.perm) (α.perm x) := by
    simp [Equiv.Perm.mul_apply, α.invol]
  have htau : ∀ z : Fin N, dihedralComponent α β ((β.perm * α.perm) z) = dihedralComponent α β z := by
    intro z
    ext y
    rw [mem_dihedralComponent_iff, mem_dihedralComponent_iff]
    constructor
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact Or.inl ⟨m + 1, by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
      · exact Or.inr ⟨m + 1, by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact Or.inl ⟨m - 1, by rw [← Equiv.Perm.mul_apply, ← zpow_add_one]; congr 2; omega⟩
      · refine Or.inr ⟨m - 1, ?_⟩
        congr 1
        rw [← Equiv.Perm.mul_apply, ← zpow_add_one]
        congr 2
        omega
  rw [hstep, htau, dihedralComponent_alpha]

/-- Computable canonical 2-coloring of `Fin N` with respect to two fixed-point-free involutions `α, β`:
colors `x` with `true` iff `x` lies in the `τ`-orbit of the minimum element of its `(α, β)`-component. -/
def dihedralColor {N : Nat} (α β : FpfInvolution N) (x : Fin N) : Bool :=
  let rep := (dihedralComponent α β x).min' ⟨x, self_mem_dihedralComponent α β x⟩
  decide (x ∈ dihedralOrbit α β rep)

private theorem dihedralComponent_eq_of_mem {N : Nat} (α β : FpfInvolution N) {x r : Fin N}
    (hr : r ∈ dihedralComponent α β x) :
    dihedralComponent α β r = dihedralComponent α β x := by
  rw [mem_dihedralComponent_iff] at hr
  have htau_zpow : ∀ (m : Int) (z : Fin N),
      dihedralComponent α β (((β.perm * α.perm) ^ m) z) = dihedralComponent α β z := by
    intro m z
    ext y
    rw [mem_dihedralComponent_iff, mem_dihedralComponent_iff]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl ⟨k + m, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
      · exact Or.inr ⟨k + m, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl ⟨k - m, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; omega⟩
      · refine Or.inr ⟨k - m, ?_⟩
        congr 1
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
        congr 2
        omega
  rcases hr with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact htau_zpow m x
  · rw [dihedralComponent_alpha, htau_zpow m x]

/-- `dihedralColor α β` flips color across every `α`-edge. -/
theorem dihedralColor_alpha {N : Nat} (α β : FpfInvolution N) (x : Fin N) :
    dihedralColor α β (α.perm x) = !(dihedralColor α β x) := by
  let rep := (dihedralComponent α β x).min' ⟨x, self_mem_dihedralComponent α β x⟩
  have hrep_eq :
      (dihedralComponent α β (α.perm x)).min' ⟨α.perm x, self_mem_dihedralComponent α β (α.perm x)⟩ = rep := by
    simp only [rep, dihedralComponent_alpha]
  have hx_mem : x ∈ dihedralComponent α β rep := by
    have hrmem : rep ∈ dihedralComponent α β x := Finset.min'_mem _ _
    rw [dihedralComponent_eq_of_mem α β hrmem]
    exact self_mem_dihedralComponent α β x
  unfold dihedralColor
  rw [hrep_eq]
  change decide (α.perm x ∈ dihedralOrbit α β rep) = !decide (x ∈ dihedralOrbit α β rep)
  rw [mem_dihedralComponent_iff] at hx_mem
  rcases hx_mem with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hx_in : x ∈ dihedralOrbit α β rep := (mem_dihedralOrbit_iff α β rep x).mpr ⟨m, hm⟩
    have hax_notin : α.perm x ∉ dihedralOrbit α β rep := by
      intro hmem
      obtain ⟨j, hj⟩ := (mem_dihedralOrbit_iff α β rep (α.perm x)).mp hmem
      rw [← hm] at hj
      exact dihedral_orbit_disjoint_alpha α β rep m j hj.symm
    simp [hx_in, hax_notin]
  · have hx_notin : x ∉ dihedralOrbit α β rep := by
      intro hmem
      obtain ⟨j, hj⟩ := (mem_dihedralOrbit_iff α β rep x).mp hmem
      rw [← hm] at hj
      exact dihedral_orbit_disjoint_alpha α β rep m j hj.symm
    have hax_in : α.perm x ∈ dihedralOrbit α β rep := by
      rw [mem_dihedralOrbit_iff]
      refine ⟨m, ?_⟩
      have := congrArg α.perm hm
      simpa [α.invol] using this
    simp [hx_notin, hax_in]

/-- `dihedralColor α β` flips color across every `β`-edge. -/
theorem dihedralColor_beta {N : Nat} (α β : FpfInvolution N) (x : Fin N) :
    dihedralColor α β (β.perm x) = !(dihedralColor α β x) := by
  let rep := (dihedralComponent α β x).min' ⟨x, self_mem_dihedralComponent α β x⟩
  have hrep_eq :
      (dihedralComponent α β (β.perm x)).min' ⟨β.perm x, self_mem_dihedralComponent α β (β.perm x)⟩ = rep := by
    simp only [rep, dihedralComponent_beta]
  have hx_mem : x ∈ dihedralComponent α β rep := by
    have hrmem : rep ∈ dihedralComponent α β x := Finset.min'_mem _ _
    rw [dihedralComponent_eq_of_mem α β hrmem]
    exact self_mem_dihedralComponent α β x
  unfold dihedralColor
  rw [hrep_eq]
  change decide (β.perm x ∈ dihedralOrbit α β rep) = !decide (x ∈ dihedralOrbit α β rep)
  rw [mem_dihedralComponent_iff] at hx_mem
  rcases hx_mem with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hx_in : x ∈ dihedralOrbit α β rep := (mem_dihedralOrbit_iff α β rep x).mpr ⟨m, hm⟩
    have hbx_eq : β.perm x = α.perm (((β.perm * α.perm) ^ (m - 1)) rep) := by
      have h1 : α.perm (((β.perm * α.perm) ^ (m - 1)) rep) =
          ((β.perm * α.perm) ^ (1 - m)) (α.perm rep) := by
        simpa [neg_sub] using zpow_dihedral_conj α β (m - 1) rep
      have h2 : β.perm (((β.perm * α.perm) ^ m) rep) =
          α.perm (((β.perm * α.perm) ^ (m - 1)) rep) := by
        have hstep : (β.perm * α.perm) (((β.perm * α.perm) ^ (m - 1)) rep) =
            ((β.perm * α.perm) ^ m) rep := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
          congr 2
          omega
        have := congrArg β.perm hstep
        simpa [Equiv.Perm.mul_apply, β.invol] using this.symm
      rw [← hm, h2]
    have hbx_notin : β.perm x ∉ dihedralOrbit α β rep := by
      intro hmem
      obtain ⟨j, hj⟩ := (mem_dihedralOrbit_iff α β rep (β.perm x)).mp hmem
      rw [hbx_eq] at hj
      exact dihedral_orbit_disjoint_alpha α β rep (m - 1) j hj.symm
    simp [hx_in, hbx_notin]
  · have hx_notin : x ∉ dihedralOrbit α β rep := by
      intro hmem
      obtain ⟨j, hj⟩ := (mem_dihedralOrbit_iff α β rep x).mp hmem
      rw [← hm] at hj
      exact dihedral_orbit_disjoint_alpha α β rep m j hj.symm
    have hbx_in : β.perm x ∈ dihedralOrbit α β rep := by
      rw [mem_dihedralOrbit_iff]
      refine ⟨1 + m, ?_⟩
      rw [← hm]
      show ((β.perm * α.perm) ^ (1 + m)) rep = β.perm (α.perm (((β.perm * α.perm) ^ m) rep))
      rw [zpow_one_add, Equiv.Perm.mul_apply]
      rfl
    simp [hx_notin, hbx_in]

/-- A finite bipartite multigraph with `E` edges and maximum degree `≤ 2` on both sides. -/
structure BipartiteDeg2 (L R : Type) [DecidableEq L] [DecidableEq R] (E : Nat) where
  -- Left endpoint of edge `e`.
  src : Fin E → L
  -- Right endpoint of edge `e`.
  dst : Fin E → R
  -- Every left vertex has at most 2 incident edges.
  degL_le_two : ∀ u : L, (Finset.univ.filter fun e : Fin E => src e = u).card ≤ 2
  -- Every right vertex has at most 2 incident edges.
  degR_le_two : ∀ v : R, (Finset.univ.filter fun e : Fin E => dst e = v).card ≤ 2

private def findPartner {α : Type} [DecidableEq α] {E : Nat} (f : Fin E → α) (e : Fin E) : Option (Fin E) :=
  (List.finRange E).find? (fun e' => decide (e' ≠ e ∧ f e' = f e))

private theorem findPartner_spec {α : Type} [DecidableEq α] {E : Nat} (f : Fin E → α)
    (hdeg : ∀ u : α, (Finset.univ.filter fun e : Fin E => f e = u).card ≤ 2) (e : Fin E) :
    match findPartner f e with
    | some e' => e' ≠ e ∧ f e' = f e ∧ findPartner f e' = some e
    | none => ∀ e' : Fin E, f e' = f e → e' = e := by
  have huniq : ∀ e₁ e₂ : Fin E, e₁ ≠ e → e₂ ≠ e → f e₁ = f e → f e₂ = f e → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hf1 hf2
    by_contra hne
    let S := Finset.univ.filter (fun x : Fin E => f x = f e)
    have hsub : ({e, e₁, e₂} : Finset (Fin E)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact hf1
      · exact hf2
    have hcard3 : ({e, e₁, e₂} : Finset (Fin E)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [h1.symm, h2.symm]
    have hle := (Finset.card_le_card hsub).trans (hdeg (f e))
    omega
  cases hfp : findPartner f e with
  | none =>
    intro e' hfe'
    by_contra hne
    have hmem : e' ∈ List.finRange E := List.mem_finRange e'
    have hnone := List.find?_eq_none.mp hfp e' hmem
    simp [hne, hfe'] at hnone
  | some e' =>
    have hsat := List.find?_some hfp
    simp only [decide_eq_true_eq] at hsat
    refine ⟨hsat.1, hsat.2, ?_⟩
    cases hfp2 : findPartner f e' with
    | none =>
      have hmem : e ∈ List.finRange E := List.mem_finRange e
      have hnone := List.find?_eq_none.mp hfp2 e hmem
      simp [hsat.1.symm, hsat.2.symm] at hnone
    | some e'' =>
      have hsat2 := List.find?_some hfp2
      simp only [decide_eq_true_eq] at hsat2
      congr 1
      by_contra hne
      have heq := huniq e' e'' hsat.1 hne hsat.2 (hsat2.2.trans hsat.2)
      exact hsat2.1 heq.symm

/-- Canonical equivalence `Bool × Fin E ≃ Fin (2 * E)` used to double edges into `Fin (2 * E)`. -/
def doubleEquiv (E : Nat) : Bool × Fin E ≃ Fin (2 * E) where
  toFun
    | (false, i) => ⟨i.val, by omega⟩
    | (true, i) => ⟨i.val + E, by omega⟩
  invFun x :=
    if h : x.val < E then (false, ⟨x.val, h⟩) else (true, ⟨x.val - E, by omega⟩)
  left_inv := by
    rintro ⟨b, i⟩
    cases b with
    | false => simp [i.isLt]
    | true =>
      have h : ¬ (i.val + E < E) := by omega
      simp [h]
  right_inv := by
    intro x
    ext
    by_cases h : x.val < E
    · simp [h]
    · simp [h]
      omega

private def sideInvolution {α : Type} [DecidableEq α] {E : Nat} (f : Fin E → α)
    (hdeg : ∀ u : α, (Finset.univ.filter fun e : Fin E => f e = u).card ≤ 2) :
    FpfInvolution (2 * E) :=
  let stepPair : Bool × Fin E → Bool × Fin E := fun (b, e) =>
    match findPartner f e with
    | some e' => (b, e')
    | none => (!b, e)
  have hstep_invol : ∀ p : Bool × Fin E, stepPair (stepPair p) = p := by
    rintro ⟨b, e⟩
    have hsp := findPartner_spec f hdeg e
    cases hfp : findPartner f e with
    | none => simp [stepPair, hfp]
    | some e' =>
      rw [hfp] at hsp
      simp [stepPair, hfp, hsp.2.2]
  have hstep_fpf : ∀ p : Bool × Fin E, stepPair p ≠ p := by
    rintro ⟨b, e⟩
    have hsp := findPartner_spec f hdeg e
    cases hfp : findPartner f e with
    | none =>
      simp only [stepPair, hfp, ne_eq, Prod.mk.injEq, not_and]
      intro hb _
      cases b <;> cases hb
    | some e' =>
      rw [hfp] at hsp
      simp only [stepPair, hfp, ne_eq, Prod.mk.injEq, not_and]
      intro _ heq
      exact hsp.1 heq
  let permPair : Equiv.Perm (Bool × Fin E) :=
    ⟨stepPair, stepPair, hstep_invol, hstep_invol⟩
  let permFin : Equiv.Perm (Fin (2 * E)) :=
    (doubleEquiv E).symm.trans (permPair.trans (doubleEquiv E))
  { perm := permFin
    invol := fun x => by
      simp [permFin, permPair, hstep_invol]
    fpf := fun x h => by
      have h' : permPair ((doubleEquiv E).symm x) = (doubleEquiv E).symm x := by
        have := congrArg (doubleEquiv E).symm h
        simpa [permFin] using this
      exact hstep_fpf ((doubleEquiv E).symm x) h' }

/-- Constructive König 2-edge-coloring of a degree-`≤ 2` bipartite multigraph. -/
def konigColor2 {L R : Type} [DecidableEq L] [DecidableEq R] {E : Nat}
    (G : BipartiteDeg2 L R E) (e : Fin E) : Bool :=
  dihedralColor (sideInvolution G.src G.degL_le_two) (sideInvolution G.dst G.degR_le_two)
    (doubleEquiv E (false, e))

/-- **König's `Δ = 2` Bipartite Edge-Coloring Theorem:**
distinct edges sharing a left or right endpoint receive opposite colors under `konigColor2`. -/
theorem konig_bipartite_deg2_coloring {L R : Type} [DecidableEq L] [DecidableEq R] {E : Nat}
    (G : BipartiteDeg2 L R E) :
    (∀ e₁ e₂ : Fin E, e₁ ≠ e₂ → G.src e₁ = G.src e₂ → konigColor2 G e₁ ≠ konigColor2 G e₂) ∧
    (∀ e₁ e₂ : Fin E, e₁ ≠ e₂ → G.dst e₁ = G.dst e₂ → konigColor2 G e₁ ≠ konigColor2 G e₂) := by
  let α := sideInvolution G.src G.degL_le_two
  let β := sideInvolution G.dst G.degR_le_two
  have hpartner : ∀ {γ : Type} [DecidableEq γ] (f : Fin E → γ)
      (hdeg : ∀ u : γ, (Finset.univ.filter fun e : Fin E => f e = u).card ≤ 2)
      (e₁ e₂ : Fin E), e₁ ≠ e₂ → f e₁ = f e₂ →
      (sideInvolution f hdeg).perm (doubleEquiv E (false, e₁)) = doubleEquiv E (false, e₂) := by
    intro γ _ f hdeg e₁ e₂ hne hf
    have hsp := findPartner_spec f hdeg e₁
    cases hfp : findPartner f e₁ with
    | none =>
      rw [hfp] at hsp
      exact absurd (hsp e₂ hf.symm) hne.symm
    | some e' =>
      rw [hfp] at hsp
      have heq : e' = e₂ := by
        by_contra hne'
        let S := Finset.univ.filter (fun x : Fin E => f x = f e₁)
        have hsub : ({e₁, e₂, e'} : Finset (Fin E)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl | rfl
          · rfl
          · exact hf.symm
          · exact hsp.2.1
        have hcard3 : ({e₁, e₂, e'} : Finset (Fin E)).card = 3 := by
          have hne2 : e₂ ≠ e' := fun h => hne' h.symm
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne2]
          · simp [hne, hsp.1.symm]
        have hle := (Finset.card_le_card hsub).trans (hdeg (f e₁))
        omega
      subst heq
      simp [sideInvolution, hfp]
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ hne hsrc
    have hα : α.perm (doubleEquiv E (false, e₁)) = doubleEquiv E (false, e₂) :=
      hpartner G.src G.degL_le_two e₁ e₂ hne hsrc
    have hflip := dihedralColor_alpha α β (doubleEquiv E (false, e₁))
    rw [hα] at hflip
    change dihedralColor α β (doubleEquiv E (false, e₁)) ≠ dihedralColor α β (doubleEquiv E (false, e₂))
    rw [hflip]
    cases dihedralColor α β (doubleEquiv E (false, e₁)) <;> decide
  · intro e₁ e₂ hne hdst
    have hβ : β.perm (doubleEquiv E (false, e₁)) = doubleEquiv E (false, e₂) :=
      hpartner G.dst G.degR_le_two e₁ e₂ hne hdst
    have hflip := dihedralColor_beta α β (doubleEquiv E (false, e₁))
    rw [hβ] at hflip
    change dihedralColor α β (doubleEquiv E (false, e₁)) ≠ dihedralColor α β (doubleEquiv E (false, e₂))
    rw [hflip]
    cases dihedralColor α β (doubleEquiv E (false, e₁)) <;> decide

/-! ## Section 3: Recursive Beneš Permutation Network and Flagship Theorem 1 -/

/-- Canonical halving bijection `Bool × Fin (2^k) ≃ Fin (2^(k + 1))`:
`false` indexes the upper half `0 .. 2^k - 1` and `true` indexes the lower half `2^k .. 2^(k+1) - 1`. -/
def splitPow2 (k : Nat) : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun
    | (false, i) => ⟨i.val, by have := i.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega⟩
    | (true, i) => ⟨i.val + 2 ^ k, by have := i.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega⟩
  invFun x :=
    if h : x.val < 2 ^ k then (false, ⟨x.val, h⟩)
    else (true, ⟨x.val - 2 ^ k, by have := x.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega⟩)
  left_inv := by
    rintro ⟨b, i⟩
    cases b with
    | false => simp [i.isLt]
    | true =>
      have h : ¬ (i.val + 2 ^ k < 2 ^ k) := by omega
      simp [h]
  right_inv := by
    intro x
    ext
    by_cases h : x.val < 2 ^ k
    · simp [h]
    · simp [h]
      omega

/-- Recursive control-bit configuration of the `2^k`-wire Beneš permutation network:
- `k = 0`: `1` wire, `0` switches.
- `k = 1`: `2` wires, `1` programmable swap switch.
- `k + 2`: input switch layer (`2^(k+1)` switches), two parallel `k + 1` sub-networks,
  and output switch layer (`2^(k+1)` switches). -/
def BenesCfg : Nat → Type
  | 0 => Unit
  | 1 => Bool
  | k + 2 =>
      (Fin (2 ^ (k + 1)) → Bool) ×
      BenesCfg (k + 1) ×
      BenesCfg (k + 1) ×
      (Fin (2 ^ (k + 1)) → Bool)

/-- Number of switch stages in `benesNet k`: `0` for `k = 0`, and `2 * k - 1` for `k ≥ 1`. -/
def benesStageCount : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => 1 + benesStageCount (k + 1) + 1

/-- Closed-form stage count: for every `k ≥ 1`, `benesStageCount k = 2 * k - 1`. -/
theorem benesStageCount_eq (k : Nat) (hk : 1 ≤ k) : benesStageCount k = 2 * k - 1 := by
  match k with
  | 0 => omega
  | 1 => rfl
  | k + 2 =>
    have ih := benesStageCount_eq (k + 1) (by omega)
    simp only [benesStageCount]
    omega

/-- Exact number of 2-input programmable swap switches in `benesNet k`. -/
def benesSwitchCount : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ (k + 1) + benesSwitchCount (k + 1) + benesSwitchCount (k + 1) + 2 ^ (k + 1)

/-- Exact closed-form switch count: for every `k ≥ 1`, `benesSwitchCount k = (2 * k - 1) * 2 ^ (k - 1)`. -/
theorem benesSwitchCount_eq (k : Nat) (hk : 1 ≤ k) :
    benesSwitchCount k = (2 * k - 1) * 2 ^ (k - 1) := by
  match k with
  | 0 => omega
  | 1 => rfl
  | k + 2 =>
    have ih := benesSwitchCount_eq (k + 1) (by omega)
    simp only [benesSwitchCount, ih, Nat.add_sub_cancel]
    have hsub : k + 2 - 1 = k + 1 := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rw [hsub, hpow, h1, h2]
    ring

/-- Permutation realized by one layer of `2^k` parallel swap switches controlled by `sw : Fin (2^k) → Bool`. -/
def switchLayerPerm (k : Nat) (sw : Fin (2 ^ k) → Bool) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  let pairPerm : Equiv.Perm (Bool × Fin (2 ^ k)) :=
    { toFun := fun (b, p) => (xor b (sw p), p)
      invFun := fun (b, p) => (xor b (sw p), p)
      left_inv := fun ⟨b, p⟩ => by dsimp only; cases b <;> cases sw p <;> rfl
      right_inv := fun ⟨b, p⟩ => by dsimp only; cases b <;> cases sw p <;> rfl }
  (splitPow2 k).symm.trans (pairPerm.trans (splitPow2 k))

/-- Applies one layer of `2^k` parallel swap switches directly to a `2^(k+1)`-bit wire vector. -/
def evalSwitchLayer (k : Nat) (sw : Fin (2 ^ k) → Bool) (v : Fin (2 ^ (k + 1)) → Bool) :
    Fin (2 ^ (k + 1)) → Bool :=
  fun i =>
    let (b, p) := (splitPow2 k).symm i
    let pair := switchStep (sw p) (v (splitPow2 k (false, p))) (v (splitPow2 k (true, p)))
    if b then pair.2 else pair.1

private theorem evalSwitchLayer_eq_perm (k : Nat) (sw : Fin (2 ^ k) → Bool)
    (v : Fin (2 ^ (k + 1)) → Bool) :
    evalSwitchLayer k sw v = fun i => v ((switchLayerPerm k sw)⁻¹ i) := by
  funext i
  simp only [evalSwitchLayer, switchLayerPerm, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
    Equiv.symm_symm, switchStep]
  rcases h : (splitPow2 k).symm i with ⟨b, p⟩
  dsimp only
  cases b <;> cases hsw : sw p <;> simp [hsw]

/-- Evaluates the recursive `2^k`-wire Beneš network on configuration `cfg` and input bits `v`. -/
def evalBenes : (k : Nat) → BenesCfg k → (Fin (2 ^ k) → Bool) → (Fin (2 ^ k) → Bool)
  | 0, (), v => v
  | 1, c, v => fun i =>
      let pair := switchStep c (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
      if i.val == 0 then pair.1 else pair.2
  | k + 2, (inCfg, sub0, sub1, outCfg), v =>
      let afterIn := evalSwitchLayer (k + 1) inCfg v
      let topOut := evalBenes (k + 1) sub0 (fun p => afterIn (splitPow2 (k + 1) (false, p)))
      let botOut := evalBenes (k + 1) sub1 (fun p => afterIn (splitPow2 (k + 1) (true, p)))
      let afterMid : Fin (2 ^ (k + 2)) → Bool := fun i =>
        let (b, p) := (splitPow2 (k + 1)).symm i
        if b then botOut p else topOut p
      evalSwitchLayer (k + 1) outCfg afterMid

/-- Exact permutation realized by the Beneš network under configuration `cfg`. -/
def benesPerm : (k : Nat) → BenesCfg k → Equiv.Perm (Fin (2 ^ k))
  | 0, () => 1
  | 1, c => switchLayerPerm 0 (fun _ => c)
  | k + 2, (inCfg, sub0, sub1, outCfg) =>
      let midPair : Equiv.Perm (Bool × Fin (2 ^ (k + 1))) :=
        { toFun := fun (b, p) => (b, if b then benesPerm (k + 1) sub1 p else benesPerm (k + 1) sub0 p)
          invFun := fun (b, p) => (b, if b then (benesPerm (k + 1) sub1)⁻¹ p else (benesPerm (k + 1) sub0)⁻¹ p)
          left_inv := fun (b, p) => by cases b <;> simp
          right_inv := fun (b, p) => by cases b <;> simp }
      let midPerm : Equiv.Perm (Fin (2 ^ (k + 2))) :=
        (splitPow2 (k + 1)).symm.trans (midPair.trans (splitPow2 (k + 1)))
      switchLayerPerm (k + 1) outCfg * (midPerm * switchLayerPerm (k + 1) inCfg)

/-- `evalBenes k cfg v` routes wire `i` from `(benesPerm k cfg)⁻¹ i`. -/
theorem evalBenes_eq_perm :
    ∀ (k : Nat) (cfg : BenesCfg k) (v : Fin (2 ^ k) → Bool),
      evalBenes k cfg v = fun i => v ((benesPerm k cfg)⁻¹ i)
  | 0, (), v => rfl
  | 1, c, v => by
    funext i
    fin_cases i <;> cases c <;> rfl
  | k + 2, (inCfg, sub0, sub1, outCfg), v => by
    simp only [evalBenes, evalSwitchLayer_eq_perm]
    rw [evalBenes_eq_perm (k + 1) sub0, evalBenes_eq_perm (k + 1) sub1]
    funext i
    simp only [benesPerm, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_trans_apply, Equiv.symm_symm]
    rcases h : (splitPow2 (k + 1)).symm ((switchLayerPerm (k + 1) outCfg).symm i) with ⟨b, p⟩
    dsimp only
    cases b <;> rfl

private theorem perm_apply_inv {α : Type} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private theorem perm_inv_apply {α : Type} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

private def flipSidePerm (k : Nat) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  switchLayerPerm k (fun _ => true)

private theorem flipSidePerm_apply (k : Nat) (b : Bool) (p : Fin (2 ^ k)) :
    flipSidePerm k (splitPow2 k (b, p)) = splitPow2 k (!b, p) := by
  simp only [flipSidePerm, switchLayerPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

private def inputFlipInv (k : Nat) : FpfInvolution (2 ^ (k + 1)) where
  perm := flipSidePerm k
  invol := fun x => by
    rcases h : (splitPow2 k).symm x with ⟨b, p⟩
    have hback : splitPow2 k (b, p) = x := by rw [← h, Equiv.apply_symm_apply]
    rw [← hback, flipSidePerm_apply, flipSidePerm_apply]
    cases b <;> rfl
  fpf := fun x hx => by
    rcases h : (splitPow2 k).symm x with ⟨b, p⟩
    have hback : splitPow2 k (b, p) = x := by rw [← h, Equiv.apply_symm_apply]
    rw [← hback, flipSidePerm_apply] at hx
    have hpair := (splitPow2 k).injective hx
    cases b <;> simp at hpair

private def outputFlipInv (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) : FpfInvolution (2 ^ (k + 1)) where
  perm := π⁻¹ * flipSidePerm k * π
  invol := fun x => by
    have hi := (inputFlipInv k).invol (π x)
    show π⁻¹ (flipSidePerm k (π (π⁻¹ (flipSidePerm k (π x))))) = x
    rw [perm_apply_inv]
    change π⁻¹ ((inputFlipInv k).perm ((inputFlipInv k).perm (π x))) = x
    rw [hi, perm_inv_apply]
  fpf := fun x hx => by
    have h' : π (π⁻¹ (flipSidePerm k (π x))) = π x := congrArg π hx
    rw [perm_apply_inv] at h'
    exact (inputFlipInv k).fpf (π x) h'

private def benesCol (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) : Fin (2 ^ (k + 1)) → Bool :=
  dihedralColor (inputFlipInv k) (outputFlipInv k π)

private def benesInCfg (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) : Fin (2 ^ k) → Bool :=
  fun p => benesCol k π (splitPow2 k (false, p))

private def benesOutCfg (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) : Fin (2 ^ k) → Bool :=
  fun q => benesCol k π (π⁻¹ (splitPow2 k (false, q)))

private theorem benesCol_in (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (b : Bool) (p : Fin (2 ^ k)) :
    benesCol k π (splitPow2 k (b, p)) = xor b (benesInCfg k π p) := by
  cases b with
  | false => simp [benesInCfg]
  | true =>
    have hflip := dihedralColor_alpha (inputFlipInv k) (outputFlipInv k π) (splitPow2 k (false, p))
    have hα : (inputFlipInv k).perm (splitPow2 k (false, p)) = splitPow2 k (true, p) :=
      flipSidePerm_apply k false p
    rw [hα] at hflip
    simpa [benesCol, benesInCfg] using hflip

private theorem benesCol_out (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (b : Bool) (q : Fin (2 ^ k)) :
    benesCol k π (π⁻¹ (splitPow2 k (b, q))) = xor b (benesOutCfg k π q) := by
  cases b with
  | false => simp [benesOutCfg]
  | true =>
    have hflip := dihedralColor_beta (inputFlipInv k) (outputFlipInv k π)
      (π⁻¹ (splitPow2 k (false, q)))
    have hβ : (outputFlipInv k π).perm (π⁻¹ (splitPow2 k (false, q))) =
        π⁻¹ (splitPow2 k (true, q)) := by
      show π⁻¹ (flipSidePerm k (π (π⁻¹ (splitPow2 k (false, q))))) = π⁻¹ (splitPow2 k (true, q))
      rw [perm_apply_inv, flipSidePerm_apply]
      rfl
    rw [hβ] at hflip
    simpa [benesCol, benesOutCfg] using hflip

private def benesSubFwd (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (s : Bool)
    (p : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ((splitPow2 k).symm (π (splitPow2 k (xor s (benesInCfg k π p), p)))).2

private def benesSubBwd (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (s : Bool)
    (q : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ((splitPow2 k).symm (π⁻¹ (splitPow2 k (xor s (benesOutCfg k π q), q)))).2

private theorem benesSub_left_inv (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (s : Bool)
    (p : Fin (2 ^ k)) :
    benesSubBwd k π s (benesSubFwd k π s p) = p := by
  let x := splitPow2 k (xor s (benesInCfg k π p), p)
  have hcol_x : benesCol k π x = s := by
    dsimp only [x]
    rw [benesCol_in]
    cases s <;> cases benesInCfg k π p <;> rfl
  rcases hπ : (splitPow2 k).symm (π x) with ⟨b', q⟩
  have hπ_eq : splitPow2 k (b', q) = π x := by rw [← hπ, Equiv.apply_symm_apply]
  have hx_inv : x = π⁻¹ (splitPow2 k (b', q)) := by rw [hπ_eq, perm_inv_apply]
  have hb' : b' = xor s (benesOutCfg k π q) := by
    have hco : benesCol k π x = xor b' (benesOutCfg k π q) := by rw [hx_inv, benesCol_out]
    rw [hcol_x] at hco
    cases s <;> cases b' <;> cases hq : benesOutCfg k π q <;> rw [hq] at hco <;>
      first | rfl | exact absurd hco (by decide)
  have hfwd : benesSubFwd k π s p = q := by
    dsimp only [benesSubFwd, x]
    rw [hπ]
  rw [hfwd]
  dsimp only [benesSubBwd]
  rw [← hb', ← hx_inv]
  simp [x]

private theorem benesSub_right_inv (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (s : Bool)
    (q : Fin (2 ^ k)) :
    benesSubFwd k π s (benesSubBwd k π s q) = q := by
  let y := splitPow2 k (xor s (benesOutCfg k π q), q)
  have hcol_y : benesCol k π (π⁻¹ y) = s := by
    dsimp only [y]
    rw [benesCol_out]
    cases s <;> cases benesOutCfg k π q <;> rfl
  rcases hinv : (splitPow2 k).symm (π⁻¹ y) with ⟨b, p⟩
  have hinv_eq : splitPow2 k (b, p) = π⁻¹ y := by rw [← hinv, Equiv.apply_symm_apply]
  have hb : b = xor s (benesInCfg k π p) := by
    have hci : benesCol k π (π⁻¹ y) = xor b (benesInCfg k π p) := by rw [← hinv_eq, benesCol_in]
    rw [hcol_y] at hci
    cases s <;> cases b <;> cases hp : benesInCfg k π p <;> rw [hp] at hci <;>
      first | rfl | exact absurd hci (by decide)
  have hbwd : benesSubBwd k π s q = p := by
    dsimp only [benesSubBwd, y]
    rw [hinv]
  rw [hbwd]
  dsimp only [benesSubFwd]
  rw [← hb, hinv_eq, perm_apply_inv]
  simp [y]

private def benesSubPerm (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (s : Bool) :
    Equiv.Perm (Fin (2 ^ k)) where
  toFun := benesSubFwd k π s
  invFun := benesSubBwd k π s
  left_inv := benesSub_left_inv k π s
  right_inv := benesSub_right_inv k π s

private theorem benesDecompose_correct (k : Nat) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) :
    let inCfg := benesInCfg k π
    let outCfg := benesOutCfg k π
    let π0 := benesSubPerm k π false
    let π1 := benesSubPerm k π true
    let midPair : Equiv.Perm (Bool × Fin (2 ^ k)) :=
      { toFun := fun (b, p) => (b, if b then π1 p else π0 p)
        invFun := fun (b, p) => (b, if b then π1⁻¹ p else π0⁻¹ p)
        left_inv := fun ⟨b, p⟩ => by dsimp only; cases b <;> simp
        right_inv := fun ⟨b, p⟩ => by dsimp only; cases b <;> simp }
    let midPerm : Equiv.Perm (Fin (2 ^ (k + 1))) :=
      (splitPow2 k).symm.trans (midPair.trans (splitPow2 k))
    switchLayerPerm k outCfg * (midPerm * switchLayerPerm k inCfg) = π := by
  ext x
  simp only [Equiv.Perm.mul_apply, switchLayerPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases hx : (splitPow2 k).symm x with ⟨b, p⟩
  have hx_eq : splitPow2 k (b, p) = x := by rw [← hx, Equiv.apply_symm_apply]
  let s : Bool := xor b (benesInCfg k π p)
  have hsrc : splitPow2 k (xor s (benesInCfg k π p), p) = x := by
    have hb : xor s (benesInCfg k π p) = b := by
      dsimp only [s]; cases b <;> cases benesInCfg k π p <;> rfl
    rw [hb, hx_eq]
  have hs_col : s = benesCol k π x := by
    rw [← hx_eq, benesCol_in]
  rcases hπx : (splitPow2 k).symm (π x) with ⟨b', q⟩
  have hπx_eq : splitPow2 k (b', q) = π x := by rw [← hπx, Equiv.apply_symm_apply]
  have hx_from_π : x = π⁻¹ (splitPow2 k (b', q)) := by
    rw [hπx_eq, perm_inv_apply]
  have hcol_x_out : benesCol k π x = xor b' (benesOutCfg k π q) := by
    rw [hx_from_π, benesCol_out]
  have hmid_val : (if s then benesSubPerm k π true p else benesSubPerm k π false p) = q := by
    cases hs : s with
    | false =>
      have hsrc' : splitPow2 k (xor false (benesInCfg k π p), p) = x := by simpa [hs] using hsrc
      show benesSubFwd k π false p = q
      rw [benesSubFwd, hsrc', hπx]
    | true =>
      have hsrc' : splitPow2 k (xor true (benesInCfg k π p), p) = x := by simpa [hs] using hsrc
      show benesSubFwd k π true p = q
      rw [benesSubFwd, hsrc', hπx]
  change (splitPow2 k (xor s (benesOutCfg k π
      (if s then benesSubPerm k π true p else benesSubPerm k π false p)),
      if s then benesSubPerm k π true p else benesSubPerm k π false p)).val = (π x).val
  rw [hmid_val]
  have hside : xor s (benesOutCfg k π q) = b' := by
    rw [hs_col, hcol_x_out]
    cases b' <;> cases benesOutCfg k π q <;> rfl
  rw [hside, hπx_eq]

/-- Constructive computable Beneš routing algorithm: maps any permutation `π : Equiv.Perm (Fin (2^k))`
to a control-bit configuration `BenesCfg k` realizing `π`. -/
def benesRoute : (k : Nat) → Equiv.Perm (Fin (2 ^ k)) → BenesCfg k
  | 0, _ => ()
  | 1, π => decide (π ⟨0, by decide⟩ ≠ ⟨0, by decide⟩)
  | k + 2, π =>
      (benesInCfg (k + 1) π,
       benesRoute (k + 1) (benesSubPerm (k + 1) π false),
       benesRoute (k + 1) (benesSubPerm (k + 1) π true),
       benesOutCfg (k + 1) π)

/-- The permutation realized by `benesRoute k π` equals `π` identically. -/
theorem benesPerm_benesRoute :
    ∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))), benesPerm k (benesRoute k π) = π
  | 0, π => by
    ext x
    fin_cases x
    have h := (π ⟨0, by decide⟩).isLt
    omega
  | 1, π => by
    ext x
    have h0 : π 0 = 0 ∨ π 0 = 1 := by
      have hlt := (π 0).isLt
      rcases hv : (π 0).val with _ | _ | _
      · left; exact Fin.ext hv
      · right; exact Fin.ext hv
      · omega
    rcases h0 with h0 | h0
    · have h1 : π 1 = 1 := by
        have hne : π 1 ≠ π 0 := fun heq => absurd (π.injective heq) (by decide)
        rw [h0] at hne
        have hlt := (π 1).isLt
        rcases hv : (π 1).val with _ | _ | _
        · exact absurd (Fin.ext hv) hne
        · exact Fin.ext hv
        · omega
      fin_cases x <;> simp [benesPerm, benesRoute, switchLayerPerm, splitPow2, h0, h1]
    · have h1 : π 1 = 0 := by
        have hne : π 1 ≠ π 0 := fun heq => absurd (π.injective heq) (by decide)
        rw [h0] at hne
        have hlt := (π 1).isLt
        rcases hv : (π 1).val with _ | _ | _
        · exact Fin.ext hv
        · exact absurd (Fin.ext hv) hne
        · omega
      fin_cases x <;> simp [benesPerm, benesRoute, switchLayerPerm, splitPow2, h0, h1]
  | k + 2, π => by
    simp only [benesRoute, benesPerm,
      benesPerm_benesRoute (k + 1) (benesSubPerm (k + 1) π false),
      benesPerm_benesRoute (k + 1) (benesSubPerm (k + 1) π true)]
    exact benesDecompose_correct (k + 1) π

/-- **Flagship Theorem 1 (Beneš–Waksman Rearrangeability / Permutation Routing Theorem):**
for every `k : Nat` and every permutation `π : Equiv.Perm (Fin (2^k))`, `benesRoute k π`
routes every input wire vector `v` according to `π` using `(2k - 1) * 2^(k - 1)` switches. -/
theorem benes_rearrangeable (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) :
    (∀ v : Fin (2 ^ k) → Bool, evalBenes k (benesRoute k π) v = fun i => v (π⁻¹ i)) ∧
    (1 ≤ k → benesSwitchCount k = (2 * k - 1) * 2 ^ (k - 1)) :=
  ⟨fun v => by rw [evalBenes_eq_perm, benesPerm_benesRoute], benesSwitchCount_eq k⟩

/-! ### Explicit Gate-Level Realization of `benesNet k` in Fan-in-2 Boolean Gates -/

/-- Flattens a `BenesCfg k` into a list of `benesSwitchCount k` Boolean control bits. -/
def benesCfgBits : (k : Nat) → BenesCfg k → List Bool
  | 0, () => []
  | 1, c => [c]
  | k + 2, (inCfg, sub0, sub1, outCfg) =>
      List.ofFn inCfg ++ benesCfgBits (k + 1) sub0 ++ benesCfgBits (k + 1) sub1 ++ List.ofFn outCfg

/-- `benesCfgBits k cfg` has exact length `benesSwitchCount k`. -/
theorem benesCfgBits_length : ∀ (k : Nat) (cfg : BenesCfg k), (benesCfgBits k cfg).length = benesSwitchCount k
  | 0, () => rfl
  | 1, _ => rfl
  | k + 2, (inCfg, sub0, sub1, outCfg) => by
    simp only [benesCfgBits, benesSwitchCount, List.length_append, List.length_ofFn,
      benesCfgBits_length (k + 1) sub0, benesCfgBits_length (k + 1) sub1]

/-- Gate-level builder for one switch layer on `2^(k+1)` wires using `4 * 2^k` `B₂` gates:
returns `(newGates, outWireMap)` given current `base` wire count, `ctrlStart` control-wire offset,
and current wire map `wires : Fin (2^(k+1)) → Nat`. -/
def buildSwitchLayerB2 (k : Nat) (base ctrlStart : Nat) (wires : Fin (2 ^ (k + 1)) → Nat) :
    List GateSpec × (Fin (2 ^ (k + 1)) → Nat) :=
  let gates : List GateSpec :=
    (List.finRange (2 ^ k)).flatMap fun p =>
      switchGateB2 (ctrlStart + p.val) (wires (splitPow2 k (false, p)))
        (wires (splitPow2 k (true, p))) (base + 4 * p.val)
  let outWires : Fin (2 ^ (k + 1)) → Nat := fun i =>
    let (b, p) := (splitPow2 k).symm i
    if b then base + 4 * p.val + 3 else base + 4 * p.val + 2
  (gates, outWires)

/-- Exact gate count of `buildSwitchLayerB2`: `4 * 2^k` fan-in-2 gates. -/
theorem buildSwitchLayerB2_length (k base ctrlStart : Nat) (wires : Fin (2 ^ (k + 1)) → Nat) :
    (buildSwitchLayerB2 k base ctrlStart wires).1.length = 4 * 2 ^ k := by
  simp only [buildSwitchLayerB2, List.length_flatMap, switchGateB2_length, List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- Gate-level recursive builder for the entire `2^k`-wire Beneš network in `B₂` gates,
returning `(gates, outWires)` with exact gate count `4 * benesSwitchCount k`. -/
def buildBenesB2 : (k : Nat) → (base ctrlStart : Nat) → (Fin (2 ^ k) → Nat) →
    List GateSpec × (Fin (2 ^ k) → Nat)
  | 0, _, _, wires => ([], wires)
  | 1, base, ctrlStart, wires =>
      let gs := switchGateB2 ctrlStart (wires ⟨0, by decide⟩) (wires ⟨1, by decide⟩) base
      let outW : Fin 2 → Nat := fun i => if i.val == 0 then base + 2 else base + 3
      (gs, outW)
  | k + 2, base, ctrlStart, wires =>
      let (gIn, wIn) := buildSwitchLayerB2 (k + 1) base ctrlStart wires
      let base1 := base + gIn.length
      let ctrl1 := ctrlStart + 2 ^ (k + 1)
      let (gTop, wTop) :=
        buildBenesB2 (k + 1) base1 ctrl1 (fun p => wIn (splitPow2 (k + 1) (false, p)))
      let base2 := base1 + gTop.length
      let ctrl2 := ctrl1 + benesSwitchCount (k + 1)
      let (gBot, wBot) :=
        buildBenesB2 (k + 1) base2 ctrl2 (fun p => wIn (splitPow2 (k + 1) (true, p)))
      let base3 := base2 + gBot.length
      let ctrl3 := ctrl2 + benesSwitchCount (k + 1)
      let wMid : Fin (2 ^ (k + 2)) → Nat := fun i =>
        let (b, p) := (splitPow2 (k + 1)).symm i
        if b then wBot p else wTop p
      let (gOut, wOut) := buildSwitchLayerB2 (k + 1) base3 ctrl3 wMid
      (gIn ++ gTop ++ gBot ++ gOut, wOut)

/-- Exact gate count of the concrete fan-in-2 Beneš circuit `buildBenesB2`:
exactly `4 * benesSwitchCount k` gates (hence `4 * (2k - 1) * 2^(k - 1)` for `k ≥ 1`). -/
theorem buildBenesB2_length :
    ∀ (k base ctrlStart : Nat) (wires : Fin (2 ^ k) → Nat),
      (buildBenesB2 k base ctrlStart wires).1.length = 4 * benesSwitchCount k
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | k + 2, base, ctrlStart, wires => by
    unfold buildBenesB2
    dsimp only
    rw [List.length_append, List.length_append, List.length_append,
      buildSwitchLayerB2_length, buildBenesB2_length (k + 1),
      buildBenesB2_length (k + 1), buildSwitchLayerB2_length, benesSwitchCount]
    ring

/-! ## Section 4: Copy-Routing / Fan-Out-`≤ 2` Bipartite Routing Extension -/

/-- Extends any partial injection defined on a subset `S ⊆ Fin N` into `Fin N` to a full permutation
`Equiv.Perm (Fin N)` by pairing unmatched domain elements with unmatched codomain elements in order. -/
noncomputable def extendPartialInj {N : Nat} (S : Finset (Fin N)) (f : Fin N → Fin N)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) : Equiv.Perm (Fin N) := by
  classical
  let T : Finset (Fin N) := S.image f
  have hcard : S.card = T.card := by
    symm
    exact Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)
  have hcardCompl : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have hcardSub : Fintype.card {x : Fin N // x ∈ Sᶜ} = Fintype.card {y : Fin N // y ∈ Tᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe, hcardCompl]
  let eCompl : {x : Fin N // x ∈ Sᶜ} ≃ {y : Fin N // y ∈ Tᶜ} :=
    Fintype.equivOfCardEq hcardSub
  let g : Fin N → Fin N := fun x =>
    if hx : x ∈ S then f x else (eCompl ⟨x, Finset.mem_compl.mpr hx⟩).val
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact hinj a ha b hb hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hmemT : f a ∈ T := Finset.mem_image_of_mem f ha
      have hnotT : (eCompl ⟨b, Finset.mem_compl.mpr hb⟩).val ∉ T :=
        Finset.mem_compl.mp (eCompl ⟨b, Finset.mem_compl.mpr hb⟩).property
      exact absurd (hab ▸ hmemT) hnotT
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hmemT : f b ∈ T := Finset.mem_image_of_mem f hb
      have hnotT : (eCompl ⟨a, Finset.mem_compl.mpr ha⟩).val ∉ T :=
        Finset.mem_compl.mp (eCompl ⟨a, Finset.mem_compl.mpr ha⟩).property
      exact absurd (hab.symm ▸ hmemT) hnotT
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hsub : eCompl ⟨a, Finset.mem_compl.mpr ha⟩ = eCompl ⟨b, Finset.mem_compl.mpr hb⟩ :=
        Subtype.ext hab
      have := eCompl.injective hsub
      exact congrArg Subtype.val this
  exact Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)

/-- `extendPartialInj` agrees with `f` on every element of `S`. -/
theorem extendPartialInj_apply {N : Nat} (S : Finset (Fin N)) (f : Fin N → Fin N)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) {x : Fin N} (hx : x ∈ S) :
    extendPartialInj S f hinj x = f x := by
  simp [extendPartialInj, hx]

/-- **Double-Beneš Copy-Routing Theorem for Degree-`≤ 2` Bipartite Multigraphs:**
every degree-`≤ 2` bipartite multigraph `G` on `(Fin (2^k), Fin (2^k))` decomposes via
König's `Δ = 2` theorem into two edge-disjoint matchings routed simultaneously by two
Beneš configurations `cfg₀, cfg₁ : BenesCfg k` (total switches `2 * (2k - 1) * 2^(k - 1)`). -/
theorem benes_double_routes_deg2_bipartite {k E : Nat} (G : BipartiteDeg2 (Fin (2 ^ k)) (Fin (2 ^ k)) E) :
    ∃ (cfg₀ cfg₁ : BenesCfg k) (col : Fin E → Bool),
      (∀ e : Fin E, ∀ v : Fin (2 ^ k) → Bool,
        (if col e then evalBenes k cfg₁ v (G.dst e) else evalBenes k cfg₀ v (G.dst e)) = v (G.src e)) ∧
      (∀ e₁ e₂ : Fin E, e₁ ≠ e₂ → col e₁ = col e₂ → G.src e₁ ≠ G.src e₂ ∧ G.dst e₁ ≠ G.dst e₂) := by
  classical
  let col := konigColor2 G
  have hkonig := konig_bipartite_deg2_coloring G
  have mkPerm : ∀ c : Bool, ∃ π : Equiv.Perm (Fin (2 ^ k)),
      ∀ e : Fin E, col e = c → π (G.src e) = G.dst e := by
    intro c
    let Sc : Finset (Fin (2 ^ k)) :=
      (Finset.univ.filter (fun e : Fin E => col e = c)).image G.src
    let fc : Fin (2 ^ k) → Fin (2 ^ k) := fun u =>
      if h : ∃ e : Fin E, col e = c ∧ G.src e = u then G.dst (Classical.choose h) else u
    have hfc_edge : ∀ e : Fin E, col e = c → fc (G.src e) = G.dst e := by
      intro e he
      have hex : ∃ e' : Fin E, col e' = c ∧ G.src e' = G.src e := ⟨e, he, rfl⟩
      simp only [fc, hex, ↓reduceDIte]
      have hch := Classical.choose_spec hex
      have heq : Classical.choose hex = e := by
        by_contra hne
        exact hkonig.1 _ _ hne hch.2 (hch.1.trans he.symm)
      rw [heq]
    have hfc_inj : ∀ a ∈ Sc, ∀ b ∈ Sc, fc a = fc b → a = b := by
      intro a ha b hb hfeq
      simp only [Sc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨ea, hea, rfl⟩ := ha
      obtain ⟨eb, heb, rfl⟩ := hb
      rw [hfc_edge ea hea, hfc_edge eb heb] at hfeq
      have heq : ea = eb := by
        by_contra hne
        exact hkonig.2 ea eb hne hfeq (hea.trans heb.symm)
      rw [heq]
    refine ⟨extendPartialInj Sc fc hfc_inj, fun e he => ?_⟩
    have hmem : G.src e ∈ Sc := by
      simp only [Sc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e, he, rfl⟩
    rw [extendPartialInj_apply Sc fc hfc_inj hmem, hfc_edge e he]
  obtain ⟨π₀, hπ₀⟩ := mkPerm false
  obtain ⟨π₁, hπ₁⟩ := mkPerm true
  refine ⟨benesRoute k π₀, benesRoute k π₁, col, ?_, ?_⟩
  · intro e v
    cases hc : col e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, (benes_rearrangeable k π₀).1 v]
      rw [← hπ₀ e hc, perm_inv_apply]
    | true =>
      simp only [↓reduceIte, (benes_rearrangeable k π₁).1 v]
      rw [← hπ₁ e hc, perm_inv_apply]
  · intro e₁ e₂ hne hcol
    exact ⟨fun hs => hkonig.1 e₁ e₂ hne hs hcol, fun hd => hkonig.2 e₁ e₂ hne hd hcol⟩

/-- **Bounded-Fan-Out Function Routing Corollary:**
any wire assignment `g : Fin (2^k) → Fin (2^k)` where every input wire has fan-out `≤ 2`
is realized by two parallel Beneš networks together with a per-output 1-bit selector `sel`. -/
theorem benes_routes_bounded_fanout_fn {k : Nat} (g : Fin (2 ^ k) → Fin (2 ^ k))
    (hfanout : ∀ u : Fin (2 ^ k), (Finset.univ.filter fun y : Fin (2 ^ k) => g y = u).card ≤ 2) :
    ∃ (cfg₀ cfg₁ : BenesCfg k) (sel : Fin (2 ^ k) → Bool),
      ∀ (v : Fin (2 ^ k) → Bool) (y : Fin (2 ^ k)),
        (if sel y then evalBenes k cfg₁ v y else evalBenes k cfg₀ v y) = v (g y) := by
  let G : BipartiteDeg2 (Fin (2 ^ k)) (Fin (2 ^ k)) (2 ^ k) :=
    { src := g
      dst := id
      degL_le_two := hfanout
      degR_le_two := fun y => by
        have hsub : Finset.univ.filter (fun e : Fin (2 ^ k) => id e = y) ⊆ {y} := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, id_eq, true_and] at he
          simp [he]
        exact (Finset.card_le_card hsub).trans (by simp) }
  obtain ⟨cfg₀, cfg₁, col, hroute, _⟩ := benes_double_routes_deg2_bipartite G
  exact ⟨cfg₀, cfg₁, col, fun v y => hroute y v⟩

end PNP.Valiant76BenesSwitchNetworkCore
