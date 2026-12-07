/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kabanets (2001) Small-Circuit Enumeration & Deterministic Hardness Test Core

Foundational formalization of the finite Boolean-circuit model, exhaustive small-circuit
enumeration, deterministic circuit-correlation hardness test (`isHardTruthTable`), and exponential
concentration counting theorem (`kab01_hard_truth_tables_abundant`) underlying Valentine Kabanets,
*Easiness Assumptions and Hardness Tests: Trading Time for Zero Error*, *Journal of Computer and
System Sciences* 63(2):236–252 (2001, `doi:10.1006/jcss.2001.1763`).

## Structure of this Module

1. **Binary Indexing & Truth Tables (`Section 1`):**
   Constructive bijections `vecToFin` / `finToVec` between `{0, 1}^n` and `Fin (2 ^ n)`, truth-table
   evaluation `evalTT`, and list-word conversions `tableToWord` / `wordToTable`.

2. **Concrete Fan-in-2 DAG Circuits & Composition (`Section 2`):**
   Type-safe straight-line Boolean DAGs `GateList n s` and `SmallCircuit n s` over the universal
   De Morgan basis `{const, not, and, or}`, supporting size padding (`pad`), output negation
   (`notOut`), arbitrary wire-remapped composition (`appendMap`, `compose`), sequential batching
   (`appendSeq`), and exact Shannon-multiplexer synthesis (`shannonCircuit`, `junta_circuit`) for
   any Boolean function depending on at most `a` input coordinates (`≤ 5 · 2^a` gates).

3. **Canonical Circuit Enumeration & Cardinality Bounds (`Section 3`):**
   Duplicate-free complete enumeration `enumCircuits n s : List (SmallCircuit n s)` with explicit
   closed-form cardinality bound `circuitEnumBound n s = (n + s) * (2 + (n + s) + 2*(n + s)^2)^s`.

4. **Deterministic Circuit-Correlation Hardness Test (`Section 4`):**
   Computable test `isHardTruthTable n s T h : Bool` verifying that every circuit in
   `enumCircuits n s` has agreement with `h : Fin (2 ^ n) → Bool` strictly within
   `(2^(n - 1) - T, 2^(n - 1) + T)`.

5. **Pure-Algebraic Exponential Hoeffding Bound & Abundance (`Section 5`):**
   Elementary natural-number moment-generating-function proof of the exponential two-sided tail
   bound `2^(T^2 / (4 * 2^n)) · |{h : isCorrelatedTT T f h}| ≤ 2 · 2^(2^n)`, yielding the union
   bound `kab01_hard_truth_tables_abundant` and the constructive non-vacuity parameter theorem
   `kab01_exists_abundant_hardness_params`.
-/

namespace PNP.Kab01SmallCircuitEnumAndHardnessTestCore

open scoped BigOperators

/-! ## Section 1: Binary Indexing Bijection and Truth Tables -/

section BinaryIndexing

/-- Truth table of an `n`-variable Boolean function, indexed by `Fin (2 ^ n)`. -/
abbrev TruthTable (n : Nat) : Type := Fin (2 ^ n) → Bool

/-- Encodes a bit vector `x : Fin n → Bool` as a natural number in `[0, 2^n)` (LSB-first). -/
def vecToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 2 * vecToNat (fun i => x i.succ)

/-- Every bit vector on `n` bits encodes to a natural number strictly below `2 ^ n`. -/
theorem vecToNat_lt : ∀ {n : Nat} (x : Fin n → Bool), vecToNat x < 2 ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, x => by
    have ih := vecToNat_lt (fun i : Fin n => x i.succ)
    simp only [vecToNat, pow_succ]
    cases x 0 <;> simp <;> omega

/-- Encodes `x : Fin n → Bool` canonically into `Fin (2 ^ n)`. -/
def vecToFin {n : Nat} (x : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨vecToNat x, vecToNat_lt x⟩

/-- Decodes `idx : Fin (2 ^ n)` back to its `n`-bit vector (LSB-first). -/
def finToVec {n : Nat} (idx : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => (idx.val / 2 ^ i.val) % 2 == 1

/-- Bit extraction of `vecToNat x` at position `i` recovers `x i`. -/
theorem vecToNat_div_pow_mod_two :
    ∀ {n : Nat} (x : Fin n → Bool) (i : Fin n),
      (vecToNat x / 2 ^ i.val) % 2 = if x i then 1 else 0
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [vecToNat, Fin.val_zero, pow_zero, Nat.div_one]
      cases x 0 <;> simp
    · intro j
      have ih := vecToNat_div_pow_mod_two (fun k : Fin n => x k.succ) j
      simp only [vecToNat, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : ((if x 0 then 1 else 0) + 2 * vecToNat (fun k : Fin n => x k.succ)) / 2 =
          vecToNat (fun k : Fin n => x k.succ) := by
        cases x 0 <;> (simp; try omega)
      rw [hdiv]
      exact ih

/-- Decoding after encoding recovers the original bit vector. -/
@[simp]
theorem finToVec_vecToFin {n : Nat} (x : Fin n → Bool) :
    finToVec (vecToFin x) = x := by
  funext i
  simp only [finToVec, vecToFin, vecToNat_div_pow_mod_two]
  cases x i <;> rfl

/-- Natural-number helper: `vecToNat` on the bits of `k < 2 ^ n` equals `k`. -/
theorem vecToNat_bits :
    ∀ (n k : Nat), k < 2 ^ n →
      vecToNat (fun i : Fin n => (k / 2 ^ i.val) % 2 == 1) = k
  | 0, k, hk => by simp [vecToNat]; omega
  | n + 1, k, hk => by
    have hk2 : k / 2 < 2 ^ n := by
      rw [pow_succ'] at hk
      omega
    have ih := vecToNat_bits n (k / 2) hk2
    simp only [vecToNat, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]
    rw [ih]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Encoding after decoding recovers the original index in `Fin (2 ^ n)`. -/
@[simp]
theorem vecToFin_finToVec {n : Nat} (idx : Fin (2 ^ n)) :
    vecToFin (finToVec idx) = idx := by
  apply Fin.ext
  exact vecToNat_bits n idx.val idx.isLt

/-- Canonical equivalence between `{0, 1}^n` and `Fin (2 ^ n)`. -/
def vecFinEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := vecToFin
  invFun := finToVec
  left_inv := finToVec_vecToFin
  right_inv := vecToFin_finToVec

/-- Evaluates a truth table `h : TruthTable n` on an `n`-bit input vector `x`. -/
def evalTT {n : Nat} (h : TruthTable n) (x : Fin n → Bool) : Bool :=
  h (vecToFin x)

/-- Converts a Boolean function `f : (Fin n → Bool) → Bool` into its `2^n`-bit truth table. -/
def tableOfFn {n : Nat} (f : (Fin n → Bool) → Bool) : TruthTable n :=
  fun i => f (finToVec i)

/-- Evaluating `tableOfFn f` recovers `f`. -/
@[simp]
theorem evalTT_tableOfFn {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    evalTT (tableOfFn f) x = f x := by
  simp [evalTT, tableOfFn]

/-- Taking the truth table of `evalTT h` recovers `h`. -/
@[simp]
theorem tableOfFn_evalTT {n : Nat} (h : TruthTable n) :
    tableOfFn (evalTT h) = h := by
  funext i
  simp [evalTT, tableOfFn]

/-- Serializes a truth table `h : TruthTable n` as a `List Bool` of length `2 ^ n`. -/
def tableToWord {n : Nat} (h : TruthTable n) : List Bool :=
  (List.finRange (2 ^ n)).map h

/-- Deserializes a `List Bool` into a `TruthTable n` (padding missing entries with `false`). -/
def wordToTable (n : Nat) (w : List Bool) : TruthTable n :=
  fun i => w.getD i.val false

/-- The serialized word of any `TruthTable n` has length `2 ^ n`. -/
@[simp]
theorem tableToWord_length {n : Nat} (h : TruthTable n) :
    (tableToWord h).length = 2 ^ n := by
  simp [tableToWord]

/-- Deserializing a serialized truth table recovers the original truth table. -/
@[simp]
theorem wordToTable_tableToWord {n : Nat} (h : TruthTable n) :
    wordToTable n (tableToWord h) = h := by
  funext i
  simp [wordToTable, tableToWord, List.getD_eq_getElem?_getD]

/-- Serializing a deserialized word of length `2 ^ n` recovers the original word. -/
theorem tableToWord_wordToTable {n : Nat} {w : List Bool} (hw : w.length = 2 ^ n) :
    tableToWord (wordToTable n w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi1 hi2
    simp [tableToWord, wordToTable, List.getD_eq_getElem?_getD, hi2]

/-- `tableToWord` is injective on `TruthTable n`. -/
theorem tableToWord_injective {n : Nat} {h₁ h₂ : TruthTable n}
    (heq : tableToWord h₁ = tableToWord h₂) : h₁ = h₂ := by
  have := congrArg (wordToTable n) heq
  simpa using this

end BinaryIndexing

/-! ## Section 2: Concrete Fan-in-2 DAG Circuits, Composition, and Shannon Synthesis -/

section SmallCircuits

/-- A single fan-in-2 Boolean gate over the universal De Morgan basis `{const, not, and, or}`
whose input wire indices lie strictly below `w`. -/
inductive GateOp (w : Nat) : Type where
  -- Constant Boolean gate `false` or `true`.
  | const (b : Bool) : GateOp w
  -- Unary negation gate referencing wire `a < w`.
  | not (a : Fin w) : GateOp w
  -- Binary conjunction gate referencing wires `a, b < w`.
  | and (a b : Fin w) : GateOp w
  -- Binary disjunction gate referencing wires `a, b < w`.
  | or (a b : Fin w) : GateOp w
  deriving DecidableEq, Repr

/-- Evaluates a single gate given the Boolean values of all `w` preceding wires. -/
def evalGateOp {w : Nat} (wires : Fin w → Bool) : GateOp w → Bool
  | .const b => b
  | .not a => !(wires a)
  | .and a b => wires a && wires b
  | .or a b => wires a || wires b

/-- Remaps the wire references inside a gate along `f : Fin w₁ → Fin w₂`. -/
def GateOp.mapWires {w₁ w₂ : Nat} (f : Fin w₁ → Fin w₂) : GateOp w₁ → GateOp w₂
  | .const b => .const b
  | .not a => .not (f a)
  | .and a b => .and (f a) (f b)
  | .or a b => .or (f a) (f b)

/-- Wire remapping commutes with gate evaluation. -/
@[simp]
theorem evalGateOp_mapWires {w₁ w₂ : Nat} (f : Fin w₁ → Fin w₂)
    (wires : Fin w₂ → Bool) (g : GateOp w₁) :
    evalGateOp wires (g.mapWires f) = evalGateOp (fun i => wires (f i)) g := by
  cases g <;> rfl

/-- A straight-line acyclic list of `s` fan-in-2 gates over `n` input wires.
Gate `k` may reference any of the `n + k` earlier wires (inputs `0 .. n - 1` and gates
`0 .. k - 1`), so acyclicity holds by construction. -/
inductive GateList (n : Nat) : Nat → Type where
  -- Empty gate list with `0` gates (only the `n` input wires exist).
  | nil : GateList n 0
  -- Appends a gate `g` referencing wires in `Fin (n + s)` onto a list of `s` gates.
  | snoc {s : Nat} (prev : GateList n s) (g : GateOp (n + s)) : GateList n (s + 1)
  deriving DecidableEq, Repr

/-- Evaluates every wire `w : Fin (n + s)` of a straight-line gate list on input `x`. -/
def evalWires {n : Nat} : {s : Nat} → GateList n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil, x, w => x w
  | s + 1, .snoc prev g, x, w =>
    if h : w.val < n + s then
      evalWires prev x ⟨w.val, h⟩
    else
      evalGateOp (evalWires prev x) g

/-- Appending a gate preserves the values of all earlier wires `w < n + s`. -/
@[simp]
theorem evalWires_snoc_lt {n s : Nat} (prev : GateList n s) (g : GateOp (n + s))
    (x : Fin n → Bool) (w : Fin (n + (s + 1))) (hw : w.val < n + s) :
    evalWires (.snoc prev g) x w = evalWires prev x ⟨w.val, hw⟩ := by
  simp [evalWires, hw]

/-- The newly appended wire `n + s` evaluates to `evalGateOp (evalWires prev x) g`. -/
@[simp]
theorem evalWires_snoc_last {n s : Nat} (prev : GateList n s) (g : GateOp (n + s))
    (x : Fin n → Bool) :
    evalWires (.snoc prev g) x ⟨n + s, by omega⟩ = evalGateOp (evalWires prev x) g := by
  simp [evalWires]

/-- Any wire with value `n + s` evaluates to the newly appended gate `g`. -/
theorem evalWires_snoc_eq_last {n s : Nat} (prev : GateList n s) (g : GateOp (n + s))
    (x : Fin n → Bool) (w : Fin (n + (s + 1))) (hw : w.val = n + s) :
    evalWires (.snoc prev g) x w = evalGateOp (evalWires prev x) g := by
  have hnot : ¬ w.val < n + s := by omega
  simp [evalWires, hnot]

/-- Every input wire `i < n` retains its input value `x i` regardless of the gates appended. -/
theorem evalWires_input {n : Nat} :
    ∀ {s : Nat} (gl : GateList n s) (x : Fin n → Bool) (i : Fin n),
      evalWires gl x ⟨i.val, by omega⟩ = x i
  | 0, .nil, x, i => rfl
  | s + 1, .snoc prev g, x, i => by
    have hi : i.val < n + s := by omega
    rw [evalWires_snoc_lt prev g x ⟨i.val, by omega⟩ hi]
    exact evalWires_input prev x i

/-- A concrete fan-in-2 Boolean DAG circuit with `n` inputs, `s` gates, and output wire `out`. -/
structure SmallCircuit (n s : Nat) : Type where
  -- Straight-line list of `s` acyclic fan-in-2 gates.
  gates : GateList n s
  -- Index of the designated output wire among the `n + s` available wires.
  out : Fin (n + s)
  deriving DecidableEq, Repr

/-- Evaluates a `SmallCircuit n s` on an `n`-bit input vector `x`. -/
def SmallCircuit.eval {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool) : Bool :=
  evalWires C.gates x C.out

/-- The `2 ^ n`-bit truth table computed by a `SmallCircuit n s`. -/
def SmallCircuit.truthTable {n s : Nat} (C : SmallCircuit n s) : TruthTable n :=
  tableOfFn C.eval

/-- Evaluating `C.truthTable` at `x` agrees identically with `C.eval x`. -/
@[simp]
theorem SmallCircuit.evalTT_truthTable {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool) :
    evalTT C.truthTable x = C.eval x :=
  evalTT_tableOfFn C.eval x

/-- Pads a gate list with `d` dummy `const false` gates. -/
def GateList.padBy {n : Nat} : {s : Nat} → GateList n s → (d : Nat) → GateList n (s + d)
  | _, gl, 0 => gl
  | _, gl, d + 1 => .snoc (gl.padBy d) (.const false)

/-- Padding preserves the value of every original wire. -/
theorem evalWires_padBy {n s : Nat} (gl : GateList n s) (d : Nat)
    (x : Fin n → Bool) (w : Fin (n + s)) :
    evalWires (gl.padBy d) x ⟨w.val, by omega⟩ = evalWires gl x w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hw : w.val < n + (s + d) := by omega
    rw [GateList.padBy, evalWires_snoc_lt _ _ x _ hw]
    exact ih

/-- Embeds a `SmallCircuit n s` into `SmallCircuit n s'` for any `s ≤ s'` without changing
the computed Boolean function. -/
def SmallCircuit.pad {n s s' : Nat} (C : SmallCircuit n s) (h : s ≤ s') : SmallCircuit n s' :=
  have heq : s + (s' - s) = s' := Nat.add_sub_of_le h
  { gates := heq ▸ C.gates.padBy (s' - s)
    out := ⟨C.out.val, by omega⟩ }

/-- Transporting a gate list across a size equality preserves wire evaluation. -/
theorem evalWires_cast {n s₁ s₂ : Nat} (h : s₁ = s₂) (gl : GateList n s₁)
    (x : Fin n → Bool) (w : Fin (n + s₁)) :
    evalWires (h ▸ gl) x ⟨w.val, by omega⟩ = evalWires gl x w := by
  subst h
  rfl

/-- Padding preserves circuit evaluation pointwise. -/
@[simp]
theorem SmallCircuit.eval_pad {n s s' : Nat} (C : SmallCircuit n s) (h : s ≤ s')
    (x : Fin n → Bool) :
    (C.pad h).eval x = C.eval x := by
  unfold SmallCircuit.eval SmallCircuit.pad
  dsimp only
  rw [evalWires_cast (Nat.add_sub_of_le h) (C.gates.padBy (s' - s)) x ⟨C.out.val, by omega⟩]
  exact evalWires_padBy C.gates (s' - s) x C.out

/-- Padding preserves the truth table of a circuit. -/
@[simp]
theorem SmallCircuit.truthTable_pad {n s s' : Nat} (C : SmallCircuit n s) (h : s ≤ s') :
    (C.pad h).truthTable = C.truthTable := by
  funext i
  simp [SmallCircuit.truthTable, tableOfFn]

/-- Negates the output of a circuit at the cost of one additional `not` gate. -/
def SmallCircuit.notOut {n s : Nat} (C : SmallCircuit n s) : SmallCircuit n (s + 1) where
  gates := .snoc C.gates (.not C.out)
  out := ⟨n + s, by omega⟩

/-- `C.notOut` computes the pointwise Boolean negation of `C`. -/
@[simp]
theorem SmallCircuit.eval_notOut {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool) :
    C.notOut.eval x = !(C.eval x) := by
  simp [SmallCircuit.eval, SmallCircuit.notOut, evalGateOp]

/-- Conditionally negates the output of `C` using exactly `1` additional gate (either `not` or
a dummy gate keeping the original wire) so the output size is always `s + 1`. -/
def SmallCircuit.condNotOut {n s : Nat} (flip : Bool) (C : SmallCircuit n s) :
    SmallCircuit n (s + 1) :=
  if flip then C.notOut else C.pad (Nat.le_succ s)

/-- `C.condNotOut flip` computes `xor (C.eval x) flip`. -/
@[simp]
theorem SmallCircuit.eval_condNotOut {n s : Nat} (flip : Bool) (C : SmallCircuit n s)
    (x : Fin n → Bool) :
    (C.condNotOut flip).eval x = xor (C.eval x) flip := by
  cases flip <;> simp [SmallCircuit.condNotOut]

/-- Constant Boolean circuit of size `1` over `n` inputs. -/
def SmallCircuit.constCircuit (n : Nat) (b : Bool) : SmallCircuit n 1 where
  gates := .snoc .nil (.const b)
  out := ⟨n, by omega⟩

/-- `constCircuit n b` evaluates to `b` on every input. -/
@[simp]
theorem SmallCircuit.eval_constCircuit (n : Nat) (b : Bool) (x : Fin n → Bool) :
    (SmallCircuit.constCircuit n b).eval x = b := by
  unfold SmallCircuit.eval SmallCircuit.constCircuit
  dsimp only
  rw [evalWires_snoc_eq_last .nil (.const b) x ⟨n, by omega⟩ (by dsimp)]
  rfl

/-- Projection (dictator) circuit of size `0` outputting input coordinate `i : Fin n`. -/
def SmallCircuit.projCircuit {n : Nat} (i : Fin n) : SmallCircuit n 0 where
  gates := .nil
  out := i

/-- `projCircuit i` evaluates to `x i`. -/
@[simp]
theorem SmallCircuit.eval_projCircuit {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    (SmallCircuit.projCircuit i).eval x = x i :=
  rfl

/-- Wire-lifting helper for DAG composition: maps inputs `j < m` via `ρ` into `Fin (n + s₁)`
and shifts internal gate wires `m + k` to `n + s₁ + k`. -/
def liftWire {n s₁ m k : Nat} (ρ : Fin m → Fin (n + s₁)) (w : Fin (m + k)) :
    Fin (n + (s₁ + k)) :=
  if h : w.val < m then
    ⟨(ρ ⟨w.val, h⟩).val, by have := (ρ ⟨w.val, h⟩).isLt; omega⟩
  else
    ⟨n + s₁ + (w.val - m), by omega⟩

/-- Appends a gate list `gl₂ : GateList m s₂` onto `gl₁ : GateList n s₁`, wiring each input
`j : Fin m` of `gl₂` to wire `ρ j` of `gl₁`. -/
def GateList.appendMap {n s₁ m : Nat} (gl₁ : GateList n s₁) :
    {s₂ : Nat} → GateList m s₂ → (Fin m → Fin (n + s₁)) → GateList n (s₁ + s₂)
  | 0, .nil, _ => gl₁
  | s₂ + 1, .snoc prev g, ρ =>
    let base := gl₁.appendMap prev ρ
    let g' : GateOp (n + (s₁ + s₂)) := g.mapWires (liftWire ρ)
    .snoc base g'

/-- Earlier wires from `gl₁` are unchanged by `appendMap`. -/
theorem evalWires_appendMap_left {n s₁ m : Nat} (gl₁ : GateList n s₁) :
    ∀ {s₂ : Nat} (gl₂ : GateList m s₂) (ρ : Fin m → Fin (n + s₁))
      (x : Fin n → Bool) (w : Fin (n + s₁)),
      evalWires (gl₁.appendMap gl₂ ρ) x ⟨w.val, by omega⟩ = evalWires gl₁ x w
  | 0, .nil, _, _, _ => rfl
  | s₂ + 1, .snoc prev g, ρ, x, w => by
    have hw : w.val < n + (s₁ + s₂) := by omega
    rw [GateList.appendMap, evalWires_snoc_lt _ _ x _ hw]
    exact evalWires_appendMap_left gl₁ prev ρ x w

/-- Lifted wires of `gl₂` evaluate to `evalWires gl₂` on the wired subcircuit values `ρ`. -/
theorem evalWires_appendMap_liftWire {n s₁ m : Nat} (gl₁ : GateList n s₁) :
    ∀ {s₂ : Nat} (gl₂ : GateList m s₂) (ρ : Fin m → Fin (n + s₁))
      (x : Fin n → Bool) (w : Fin (m + s₂)),
      evalWires (gl₁.appendMap gl₂ ρ) x (liftWire ρ w) =
        evalWires gl₂ (fun j => evalWires gl₁ x (ρ j)) w
  | 0, .nil, ρ, x, w => by
    have hw : w.val < m := w.isLt
    simp only [GateList.appendMap, liftWire, hw, ↓reduceDIte, evalWires]
    rfl
  | s₂ + 1, .snoc prev g, ρ, x, w => by
    by_cases hw : w.val < m + s₂
    · rw [evalWires_snoc_lt prev g _ w hw]
      have hlift_lt : (liftWire (k := s₂ + 1) ρ w).val < n + (s₁ + s₂) := by
        unfold liftWire
        split_ifs with hm
        · dsimp only
          have := (ρ ⟨w.val, hm⟩).isLt
          omega
        · dsimp only
          omega
      rw [GateList.appendMap, evalWires_snoc_lt _ _ x _ hlift_lt]
      have hfin : (⟨(liftWire (k := s₂ + 1) ρ w).val, hlift_lt⟩ : Fin (n + (s₁ + s₂))) =
          liftWire (k := s₂) ρ ⟨w.val, hw⟩ := by
        apply Fin.ext
        unfold liftWire
        split_ifs <;> rfl
      rw [hfin]
      exact evalWires_appendMap_liftWire gl₁ prev ρ x ⟨w.val, hw⟩
    · have hw_eq : w.val = m + s₂ := by omega
      have hnotm : ¬ w.val < m := by omega
      have hlift_val : (liftWire (k := s₂ + 1) ρ w).val = n + (s₁ + s₂) := by
        simp only [liftWire, hnotm, ↓reduceDIte]
        omega
      rw [GateList.appendMap, evalWires_snoc_eq_last _ _ x _ hlift_val,
        evalWires_snoc_eq_last prev g _ w hw_eq, evalGateOp_mapWires]
      congr 1
      funext u
      exact evalWires_appendMap_liftWire gl₁ prev ρ x u

/-- Composes a circuit `E : SmallCircuit m s₂` on top of a gate list `gl₁ : GateList n s₁`
whose `m` selected wires `ρ` supply the inputs to `E`. -/
def SmallCircuit.compose {n s₁ m s₂ : Nat} (gl₁ : GateList n s₁) (ρ : Fin m → Fin (n + s₁))
    (E : SmallCircuit m s₂) : SmallCircuit n (s₁ + s₂) where
  gates := gl₁.appendMap E.gates ρ
  out := liftWire ρ E.out

/-- Composition computes `E.eval` applied to the wire values selected by `ρ`. -/
theorem SmallCircuit.eval_compose {n s₁ m s₂ : Nat} (gl₁ : GateList n s₁)
    (ρ : Fin m → Fin (n + s₁)) (E : SmallCircuit m s₂) (x : Fin n → Bool) :
    (SmallCircuit.compose gl₁ ρ E).eval x = E.eval (fun j => evalWires gl₁ x (ρ j)) :=
  evalWires_appendMap_liftWire gl₁ E.gates ρ x E.out

/-- Identity input-wire map embedding `Fin n` into `Fin (n + s)`. -/
def inputWireMap (n s : Nat) : Fin n → Fin (n + s) :=
  fun i => ⟨i.val, by omega⟩

/-- Evaluating a gate list on `inputWireMap n s` recovers the raw input vector `x`. -/
theorem evalWires_inputWireMap {n s : Nat} (gl : GateList n s) (x : Fin n → Bool) :
    (fun i : Fin n => evalWires gl x (inputWireMap n s i)) = x := by
  funext i
  exact evalWires_input gl x i

/-- Sequentially concatenates `m` circuits `fs : Fin m → SmallCircuit n b` (all sharing the
same `n` inputs) into a single gate list of size `b * m` together with their `m` output wires. -/
def GateList.appendSeq {n b : Nat} :
    (m : Nat) → (Fin m → SmallCircuit n b) →
      GateList n (b * m) × (Fin m → Fin (n + b * m))
  | 0, _ => (.nil, Fin.elim0)
  | m + 1, fs =>
    let prev := GateList.appendSeq m (fun j => fs j.castSucc)
    let lastC := fs (Fin.last m)
    let gl : GateList n (b * m + b) := prev.1.appendMap lastC.gates (inputWireMap n (b * m))
    let outs : Fin (m + 1) → Fin (n + (b * m + b)) :=
      Fin.lastCases
        (liftWire (inputWireMap n (b * m)) lastC.out)
        (fun j => ⟨(prev.2 j).val, by have := (prev.2 j).isLt; omega⟩)
    (gl, outs)

/-- Each output wire produced by `GateList.appendSeq` evaluates to the corresponding circuit. -/
theorem evalWires_appendSeq {n b : Nat} :
    ∀ (m : Nat) (fs : Fin m → SmallCircuit n b) (x : Fin n → Bool) (j : Fin m),
      evalWires (GateList.appendSeq m fs).1 x ((GateList.appendSeq m fs).2 j) = (fs j).eval x
  | 0, _, _, j => Fin.elim0 j
  | m + 1, fs, x, j => by
    refine Fin.lastCases ?_ ?_ j
    · dsimp only [GateList.appendSeq]
      rw [Fin.lastCases_last, evalWires_appendMap_liftWire, evalWires_inputWireMap]
      rfl
    · intro k
      dsimp only [GateList.appendSeq]
      rw [Fin.lastCases_castSucc, evalWires_appendMap_left]
      exact evalWires_appendSeq m (fun i => fs i.castSucc) x k

/-- Appends a 4-gate `if sel then t else e` multiplexer onto a gate list `gl`. -/
def iteExtend {n s : Nat} (gl : GateList n s) (sel t e : Fin (n + s)) :
    SmallCircuit n (s + 4) :=
  let gl1 : GateList n (s + 1) := .snoc gl (.not sel)
  let sel1 : Fin (n + (s + 1)) := ⟨sel.val, by omega⟩
  let t1 : Fin (n + (s + 1)) := ⟨t.val, by omega⟩
  let gl2 : GateList n (s + 2) := .snoc gl1 (.and sel1 t1)
  let notSel2 : Fin (n + (s + 2)) := ⟨n + s, by omega⟩
  let e2 : Fin (n + (s + 2)) := ⟨e.val, by omega⟩
  let gl3 : GateList n (s + 3) := .snoc gl2 (.and notSel2 e2)
  let bTrue3 : Fin (n + (s + 3)) := ⟨n + (s + 1), by omega⟩
  let bFalse3 : Fin (n + (s + 3)) := ⟨n + (s + 2), by omega⟩
  let gl4 : GateList n (s + 4) := .snoc gl3 (.or bTrue3 bFalse3)
  ⟨gl4, ⟨n + (s + 3), by omega⟩⟩

/-- `iteExtend` evaluates to `if evalWires gl x sel then evalWires gl x t else evalWires gl x e`. -/
theorem eval_iteExtend {n s : Nat} (gl : GateList n s) (sel t e : Fin (n + s))
    (x : Fin n → Bool) :
    (iteExtend gl sel t e).eval x =
      if evalWires gl x sel then evalWires gl x t else evalWires gl x e := by
  have hsel : sel.val < n + s := sel.isLt
  have ht : t.val < n + s := t.isLt
  have he : e.val < n + s := e.isLt
  unfold SmallCircuit.eval iteExtend
  dsimp only
  rw [evalWires_snoc_eq_last _ _ x _ (by dsimp)]
  dsimp only [evalGateOp]
  rw [evalWires_snoc_lt _ _ x _ (by dsimp; omega), evalWires_snoc_eq_last _ _ x _ (by dsimp)]
  rw [evalWires_snoc_eq_last _ _ x _ (by dsimp)]
  dsimp only [evalGateOp]
  rw [evalWires_snoc_lt _ _ x _ (by dsimp; omega), evalWires_snoc_lt _ _ x _ (by dsimp; omega)]
  rw [evalWires_snoc_lt _ _ x _ (by dsimp; omega), evalWires_snoc_eq_last _ _ x _ (by dsimp)]
  rw [evalWires_snoc_lt _ _ x _ (by dsimp; omega), evalWires_snoc_lt _ _ x _ (by dsimp; omega)]
  dsimp only [evalGateOp]
  cases evalWires gl x sel <;> cases evalWires gl x t <;> cases evalWires gl x e <;> rfl

/-- Exact gate count of the Shannon multiplexer tree on `r` variables (`5 * 2^r - 4`). -/
def shannonSize : Nat → Nat
  | 0 => 1
  | r + 1 => shannonSize r + shannonSize r + 4

/-- Exact identity `shannonSize r + 4 = 5 * 2 ^ r`. -/
theorem shannonSize_add_four (r : Nat) : shannonSize r + 4 = 5 * 2 ^ r := by
  induction r with
  | zero => simp [shannonSize]
  | succ r ih =>
    simp only [shannonSize, pow_succ']
    omega

/-- `shannonSize r` is strictly bounded by `5 * 2 ^ r`. -/
theorem shannonSize_le (r : Nat) : shannonSize r ≤ 5 * 2 ^ r := by
  have := shannonSize_add_four r
  omega

/-- Constructs a concrete Shannon-multiplexer DAG circuit of size `shannonSize r` computing
`x ↦ f (fun k => x (vars k))` for any `r` selected input wires `vars : Fin r → Fin n`. -/
def shannonCircuit {n : Nat} :
    {r : Nat} → (vars : Fin r → Fin n) → ((Fin r → Bool) → Bool) →
      SmallCircuit n (shannonSize r)
  | 0, _, f => SmallCircuit.constCircuit n (f Fin.elim0)
  | r + 1, vars, f =>
    let varsTail : Fin r → Fin n := fun k => vars k.succ
    let fTrue : (Fin r → Bool) → Bool := fun y => f (Fin.cons true y)
    let fFalse : (Fin r → Bool) → Bool := fun y => f (Fin.cons false y)
    let cTrue := shannonCircuit varsTail fTrue
    let cFalse := shannonCircuit varsTail fFalse
    let glBoth : GateList n (shannonSize r + shannonSize r) :=
      cTrue.gates.appendMap cFalse.gates (inputWireMap n (shannonSize r))
    let selWire : Fin (n + (shannonSize r + shannonSize r)) :=
      ⟨(vars 0).val, by have := (vars 0).isLt; omega⟩
    let tWire : Fin (n + (shannonSize r + shannonSize r)) :=
      ⟨cTrue.out.val, by have := cTrue.out.isLt; omega⟩
    let eWire : Fin (n + (shannonSize r + shannonSize r)) :=
      liftWire (inputWireMap n (shannonSize r)) cFalse.out
    iteExtend glBoth selWire tWire eWire

/-- `shannonCircuit vars f` evaluates identically to `f (fun k => x (vars k))`. -/
theorem eval_shannonCircuit {n : Nat} :
    ∀ {r : Nat} (vars : Fin r → Fin n) (f : (Fin r → Bool) → Bool) (x : Fin n → Bool),
      (shannonCircuit vars f).eval x = f (fun k => x (vars k))
  | 0, vars, f, x => by
    change (SmallCircuit.constCircuit n (f Fin.elim0)).eval x = f (fun k => x (vars k))
    rw [SmallCircuit.eval_constCircuit]
    apply congrArg f
    funext k
    exact Fin.elim0 k
  | r + 1, vars, f, x => by
    change (iteExtend
        ((shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons true y))).gates.appendMap
          (shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons false y))).gates
          (inputWireMap n (shannonSize r)))
        ⟨(vars 0).val, _⟩
        ⟨(shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons true y))).out.val, _⟩
        (liftWire (inputWireMap n (shannonSize r))
          (shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons false y))).out)).eval x =
      f (fun k => x (vars k))
    rw [eval_iteExtend]
    rw [evalWires_input, evalWires_appendMap_left, evalWires_appendMap_liftWire,
      evalWires_inputWireMap]
    change (if x (vars 0) then
        (shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons true y))).eval x
      else
        (shannonCircuit (fun k : Fin r => vars k.succ) (fun y => f (Fin.cons false y))).eval x) =
      f (fun k => x (vars k))
    rw [eval_shannonCircuit, eval_shannonCircuit]
    have hcons : ∀ (b : Bool), x (vars 0) = b →
        Fin.cons b (fun k : Fin r => x (vars k.succ)) = (fun k : Fin (r + 1) => x (vars k)) := by
      intro b hb
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [hb]
      · intro j; simp
    cases h0 : x (vars 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hcons false h0]
    · simp only [↓reduceIte]
      rw [hcons true h0]

/-- **Junta Circuit Synthesis (`junta_circuit`):**
Any Boolean function `g : (Fin n → Bool) → Bool` depending only on coordinates in a subset
`S : Finset (Fin n)` of cardinality `≤ a` is computed by a concrete `SmallCircuit n (5 * 2 ^ a)`. -/
theorem junta_circuit {n a : Nat} (S : Finset (Fin n)) (hcard : S.card ≤ a)
    (g : (Fin n → Bool) → Bool)
    (hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → g x = g y) :
    ∃ C : SmallCircuit n (5 * 2 ^ a), ∀ x : Fin n → Bool, C.eval x = g x := by
  let L : List (Fin n) := S.toList
  have hlen : L.length = S.card := Finset.length_toList S
  let r : Nat := L.length
  let vars : Fin r → Fin n := fun k => L[k.val]'k.isLt
  have hvars_nodup : Function.Injective vars := by
    intro k₁ k₂ heq
    have hnd : L.Nodup := Finset.nodup_toList S
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  let extend : (Fin r → Bool) → (Fin n → Bool) := fun y i =>
    match L.idxOf? i with
    | some k => if hk : k < r then y ⟨k, hk⟩ else false
    | none => false
  let f : (Fin r → Bool) → Bool := fun y => g (extend y)
  have hsh_le : shannonSize r ≤ 5 * 2 ^ a := by
    have h1 := shannonSize_le r
    have hr : r ≤ a := by omega
    have hpow : 2 ^ r ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hr
    omega
  refine ⟨(shannonCircuit vars f).pad hsh_le, fun x => ?_⟩
  rw [SmallCircuit.eval_pad, eval_shannonCircuit]
  dsimp only [f]
  apply hdep
  intro i hi
  have hiL : i ∈ L := (Finset.mem_toList).mpr hi
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hiL
  have hidx : L.idxOf? i = some k := by
    have hnd : L.Nodup := Finset.nodup_toList S
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hk, hget, fun j hj hji => ?_⟩
    have hj_lt : j < L.length := Nat.lt_trans hj hk
    have heq := (List.Nodup.getElem_inj_iff hnd).mp (hji.trans hget.symm)
    omega
  simp only [extend, hidx]
  have hkr : k < r := hk
  simp only [hkr, ↓reduceDIte, vars, hget]

end SmallCircuits

/-! ## Section 3: Canonical Circuit Enumeration and Cardinality Bounds -/

section CircuitEnumeration

/-- Complete duplicate-free enumeration of all `GateOp w` gates. -/
def enumGateOp (w : Nat) : List (GateOp w) :=
  let ws := List.finRange w
  [GateOp.const false, GateOp.const true] ++
    ws.map GateOp.not ++
    (ws.flatMap fun a => ws.map fun b => GateOp.and a b) ++
    (ws.flatMap fun a => ws.map fun b => GateOp.or a b)

/-- Every `GateOp w` appears in `enumGateOp w`. -/
theorem mem_enumGateOp {w : Nat} (g : GateOp w) : g ∈ enumGateOp w := by
  unfold enumGateOp
  cases g with
  | const b => cases b <;> simp
  | not a => simp
  | and a b => simp
  | or a b => simp

/-- Exact cardinality of `enumGateOp w`: `2 + w + 2 * w * w`. -/
theorem enumGateOp_length (w : Nat) :
    (enumGateOp w).length = 2 + w + 2 * w * w := by
  simp only [enumGateOp, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.nsmul_eq_mul]
  ring

/-- `enumGateOp w` contains no duplicate gates. -/
theorem enumGateOp_nodup (w : Nat) : (enumGateOp w).Nodup := by
  unfold enumGateOp
  have hfin : (List.finRange w).Nodup := List.nodup_finRange w
  have hnot : ((List.finRange w).map GateOp.not).Nodup :=
    hfin.map (fun _ _ h => GateOp.not.inj h)
  have hand : ((List.finRange w).flatMap fun a =>
      (List.finRange w).map fun b => GateOp.and a b).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => hfin.map (fun _ _ h => (GateOp.and.inj h).2), ?_⟩
    refine hfin.pairwise_of_forall_ne (fun a _ b _ hab => ?_)
    intro g hga hgb
    simp only [List.mem_map] at hga hgb
    obtain ⟨_, _, rfl⟩ := hga
    obtain ⟨_, _, hEq⟩ := hgb
    exact hab (GateOp.and.inj hEq).1.symm
  have hor : ((List.finRange w).flatMap fun a =>
      (List.finRange w).map fun b => GateOp.or a b).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => hfin.map (fun _ _ h => (GateOp.or.inj h).2), ?_⟩
    refine hfin.pairwise_of_forall_ne (fun a _ b _ hab => ?_)
    intro g hga hgb
    simp only [List.mem_map] at hga hgb
    obtain ⟨_, _, rfl⟩ := hga
    obtain ⟨_, _, hEq⟩ := hgb
    exact hab (GateOp.or.inj hEq).1.symm
  have hconst : ([GateOp.const false, GateOp.const true] : List (GateOp w)).Nodup := by simp
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hconst, hnot, ?_⟩, hand, ?_⟩, hor, ?_⟩
  · intro g₁ hg1 g₂ hg2 hEq
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg1 hg2
    rcases hg2 with ⟨_, _, rfl⟩
    rcases hg1 with h | h <;> cases h
  · intro g₁ hg1 g₂ hg2 hEq
    subst hEq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatMap] at hg1 hg2
    rcases hg2 with ⟨_, _, _, _, rfl⟩
    rcases hg1 with (h | h) | ⟨_, _, h⟩ <;> cases h
  · intro g₁ hg1 g₂ hg2 hEq
    subst hEq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatMap] at hg1 hg2
    rcases hg2 with ⟨_, _, _, _, rfl⟩
    rcases hg1 with ((h | h) | ⟨_, _, h⟩) | ⟨_, _, _, _, h⟩ <;> cases h

/-- Complete duplicate-free enumeration of all straight-line gate lists `GateList n s`. -/
def enumGateList (n : Nat) : (s : Nat) → List (GateList n s)
  | 0 => [.nil]
  | s + 1 =>
    (enumGateList n s).flatMap fun prev =>
      (enumGateOp (n + s)).map fun g => .snoc prev g

/-- Every `GateList n s` appears in `enumGateList n s`. -/
theorem mem_enumGateList {n : Nat} : ∀ {s : Nat} (gl : GateList n s), gl ∈ enumGateList n s
  | 0, .nil => by simp [enumGateList]
  | s + 1, .snoc prev g => by
    simp only [enumGateList, List.mem_flatMap, List.mem_map]
    exact ⟨prev, mem_enumGateList prev, g, mem_enumGateOp g, rfl⟩

/-- `enumGateList n s` has no duplicates. -/
theorem enumGateList_nodup (n : Nat) : ∀ s : Nat, (enumGateList n s).Nodup
  | 0 => by simp [enumGateList]
  | s + 1 => by
    simp only [enumGateList]
    rw [List.nodup_flatMap]
    refine ⟨fun prev _ => (enumGateOp_nodup (n + s)).map (fun _ _ h => (GateList.snoc.inj h).2), ?_⟩
    refine (enumGateList_nodup n s).pairwise_of_forall_ne (fun gl₁ _ gl₂ _ hne => ?_)
    intro gl h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, hEq⟩ := h2
    exact hne (GateList.snoc.inj hEq).1.symm

/-- Length recurrence for `enumGateList n (s + 1)`. -/
theorem enumGateList_length_succ (n s : Nat) :
    (enumGateList n (s + 1)).length =
      (enumGateList n s).length * (2 + (n + s) + 2 * (n + s) * (n + s)) := by
  simp only [enumGateList, List.length_flatMap, List.length_map, enumGateOp_length,
    List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]

/-- Closed-form upper bound on the number of gate lists of size `s` over `n` inputs. -/
theorem enumGateList_length_le (n s : Nat) :
    (enumGateList n s).length ≤ (2 + (n + s) + 2 * (n + s) * (n + s)) ^ s := by
  induction s with
  | zero => simp [enumGateList]
  | succ s ih =>
    rw [enumGateList_length_succ, pow_succ]
    have hstep : 2 + (n + s) + 2 * (n + s) * (n + s) ≤
        2 + (n + (s + 1)) + 2 * (n + (s + 1)) * (n + (s + 1)) := by nlinarith
    have hpow : (2 + (n + s) + 2 * (n + s) * (n + s)) ^ s ≤
        (2 + (n + (s + 1)) + 2 * (n + (s + 1)) * (n + (s + 1))) ^ s :=
      Nat.pow_le_pow_left hstep s
    exact Nat.mul_le_mul (le_trans ih hpow) hstep

/-- Complete duplicate-free enumeration of all `SmallCircuit n s` circuits. -/
def enumCircuits (n s : Nat) : List (SmallCircuit n s) :=
  (enumGateList n s).flatMap fun gl =>
    (List.finRange (n + s)).map fun out => SmallCircuit.mk gl out

/-- Every `SmallCircuit n s` appears in `enumCircuits n s`. -/
theorem mem_enumCircuits {n s : Nat} (C : SmallCircuit n s) : C ∈ enumCircuits n s := by
  cases C with
  | mk gl out =>
    simp only [enumCircuits, List.mem_flatMap, List.mem_map]
    exact ⟨gl, mem_enumGateList gl, out, List.mem_finRange out, rfl⟩

/-- `enumCircuits n s` contains no duplicate circuits. -/
theorem enumCircuits_nodup (n s : Nat) : (enumCircuits n s).Nodup := by
  unfold enumCircuits
  rw [List.nodup_flatMap]
  refine ⟨fun gl _ => (List.nodup_finRange (n + s)).map (fun _ _ h => (SmallCircuit.mk.inj h).2), ?_⟩
  refine (enumGateList_nodup n s).pairwise_of_forall_ne (fun gl₁ _ gl₂ _ hne => ?_)
  intro C h1 h2
  simp only [List.mem_map] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, hEq⟩ := h2
  exact hne (SmallCircuit.mk.inj hEq).1.symm

/-- Explicit closed-form upper bound on `|enumCircuits n s|`. -/
def circuitEnumBound (n s : Nat) : Nat :=
  (n + s) * (2 + (n + s) + 2 * (n + s) * (n + s)) ^ s

/-- Exact cardinality relation between `enumCircuits n s` and `enumGateList n s`. -/
theorem enumCircuits_length (n s : Nat) :
    (enumCircuits n s).length = (enumGateList n s).length * (n + s) := by
  simp only [enumCircuits, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]

/-- The number of circuits in `enumCircuits n s` is at most `circuitEnumBound n s`. -/
theorem enumCircuits_length_le (n s : Nat) :
    (enumCircuits n s).length ≤ circuitEnumBound n s := by
  rw [enumCircuits_length, circuitEnumBound, mul_comm (n + s)]
  exact Nat.mul_le_mul_right (n + s) (enumGateList_length_le n s)

/-- `hasSmallCircuit n s h` holds iff some fan-in-2 DAG circuit of size `s` computes `h`. -/
def hasSmallCircuit (n s : Nat) (h : TruthTable n) : Prop :=
  ∃ C : SmallCircuit n s, C.truthTable = h

/-- `hasSmallCircuit n s h` is equivalent to membership in the truth tables of `enumCircuits n s`. -/
theorem hasSmallCircuit_iff_any_enum (n s : Nat) (h : TruthTable n) :
    hasSmallCircuit n s h ↔ (enumCircuits n s).any (fun C => decide (C.truthTable = h)) = true := by
  simp only [hasSmallCircuit, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C, mem_enumCircuits C, rfl⟩
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩

/-- Circuit-size computability is monotone in the size bound `s`. -/
theorem hasSmallCircuit_mono {n s s' : Nat} (hs : s ≤ s') {h : TruthTable n}
    (hC : hasSmallCircuit n s h) : hasSmallCircuit n s' h := by
  obtain ⟨C, rfl⟩ := hC
  exact ⟨C.pad hs, SmallCircuit.truthTable_pad C hs⟩

end CircuitEnumeration

/-! ## Section 4: Deterministic Circuit-Correlation Hardness Test (`isHardTruthTable`) -/

section HardnessTest

/-- Number of inputs `i : Fin (2 ^ n)` on which two truth tables `f, h : TruthTable n` agree. -/
def agreeCountTT {n : Nat} (f h : TruthTable n) : Nat :=
  ((Finset.univ : Finset (Fin (2 ^ n))).filter (fun i => f i == h i)).card

/-- Number of `n`-bit inputs `x : Fin n → Bool` on which two Boolean functions agree. -/
def agreeCountFn {n : Nat} (f h : (Fin n → Bool) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => f x == h x)).card

/-- `agreeCountTT` equals `agreeCountFn` under the canonical `vecFinEquiv` bijection. -/
theorem agreeCountTT_eq_agreeCountFn {n : Nat} (f h : TruthTable n) :
    agreeCountTT f h = agreeCountFn (evalTT f) (evalTT h) := by
  unfold agreeCountTT agreeCountFn evalTT
  refine Finset.card_bij (fun i _ => finToVec i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecToFin_finToVec] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ heq
    have := congrArg vecToFin heq
    simpa using this
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨vecToFin x, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx,
      finToVec_vecToFin x⟩

/-- Agreement count is at most `2 ^ n`. -/
theorem agreeCountTT_le {n : Nat} (f h : TruthTable n) : agreeCountTT f h ≤ 2 ^ n := by
  calc agreeCountTT f h ≤ (Finset.univ : Finset (Fin (2 ^ n))).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Complementing `h` complements the agreement count: `agree(f, !h) = 2 ^ n - agree(f, h)`. -/
theorem agreeCountTT_not_right {n : Nat} (f h : TruthTable n) :
    agreeCountTT f (fun i => !(h i)) + agreeCountTT f h = 2 ^ n := by
  unfold agreeCountTT
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ n)))) (p := fun i => (f i == h i) = true)
  have h1 : (Finset.univ.filter (fun i : Fin (2 ^ n) => (f i == !(h i)) = true)) =
      (Finset.univ.filter (fun i : Fin (2 ^ n) => ¬((f i == h i) = true))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases f i <;> cases h i <;> decide
  rw [h1, add_comm]
  simpa using hpart

/-- Self-agreement of any truth table equals `2 ^ n`. -/
@[simp]
theorem agreeCountTT_self {n : Nat} (h : TruthTable n) : agreeCountTT h h = 2 ^ n := by
  unfold agreeCountTT
  have hfilt : (Finset.univ.filter (fun i : Fin (2 ^ n) => (h i == h i) = true)) = Finset.univ := by
    ext i; simp
  rw [hfilt]
  simp

/-- Boolean correlation predicate: `f` and `h` correlate with bias at least `T / 2^n`,
i.e., `|2 * agreeCountTT f h - 2 ^ n| ≥ 2 * T`. -/
def isCorrelatedTT {n : Nat} (T : Nat) (f h : TruthTable n) : Bool :=
  decide (2 ^ n + 2 * T ≤ 2 * agreeCountTT f h ∨ 2 * agreeCountTT f h + 2 * T ≤ 2 ^ n)

/-- **Kabanets Deterministic Circuit-Correlation Hardness Test (`isHardTruthTable`):**
Exhaustively enumerates all `C ∈ enumCircuits n s` and returns `true` iff EVERY size-`s`
circuit has agreement with `h` strictly within `(2^n / 2 - T, 2^n / 2 + T)`. -/
def isHardTruthTable (n s T : Nat) (h : TruthTable n) : Bool :=
  (enumCircuits n s).all (fun C => !(isCorrelatedTT T C.truthTable h))

/-- Exact characterization of `isHardTruthTable n s T h = true`. -/
theorem isHardTruthTable_eq_true_iff (n s T : Nat) (h : TruthTable n) :
    isHardTruthTable n s T h = true ↔
      ∀ C : SmallCircuit n s,
        2 * agreeCountTT C.truthTable h < 2 ^ n + 2 * T ∧
        2 ^ n < 2 * agreeCountTT C.truthTable h + 2 * T := by
  simp only [isHardTruthTable, List.all_eq_true, Bool.not_eq_true', isCorrelatedTT,
    decide_eq_false_iff_not, not_or, not_le]
  constructor
  · intro hall C
    exact hall C (mem_enumCircuits C)
  · intro hall C _
    exact hall C

/-- Rational probability characterization of `isHardTruthTable n s T h = true`. -/
theorem isHardTruthTable_eq_true_iff_rat (n s T : Nat) (h : TruthTable n) :
    isHardTruthTable n s T h = true ↔
      ∀ C : SmallCircuit n s,
        |(agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ) - (1 : ℚ) / 2| <
          (T : ℚ) / (2 ^ n : ℚ) := by
  rw [isHardTruthTable_eq_true_iff]
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  constructor
  · intro hall C
    obtain ⟨hhi, hlo⟩ := hall C
    have hhiQ : (2 * (agreeCountTT C.truthTable h : ℚ)) < (2 ^ n : ℚ) + 2 * (T : ℚ) := by
      exact_mod_cast hhi
    have hloQ : (2 ^ n : ℚ) < (2 * (agreeCountTT C.truthTable h : ℚ)) + 2 * (T : ℚ) := by
      exact_mod_cast hlo
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt]
      have hmul : (-((T : ℚ) / (2 ^ n : ℚ)) + (1 : ℚ) / 2) * (2 * (2 ^ n : ℚ)) <
          ((agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ)) * (2 * (2 ^ n : ℚ)) := by
        have h1 : (-((T : ℚ) / (2 ^ n : ℚ)) + (1 : ℚ) / 2) * (2 * (2 ^ n : ℚ)) =
            (2 ^ n : ℚ) - 2 * (T : ℚ) := by field_simp; ring
        have h2 : ((agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ)) * (2 * (2 ^ n : ℚ)) =
            2 * (agreeCountTT C.truthTable h : ℚ) := by field_simp
        linarith
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    · have hmul : ((agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ) - (1 : ℚ) / 2) *
          (2 * (2 ^ n : ℚ)) < ((T : ℚ) / (2 ^ n : ℚ)) * (2 * (2 ^ n : ℚ)) := by
        have h1 : ((agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ) - (1 : ℚ) / 2) *
            (2 * (2 ^ n : ℚ)) = 2 * (agreeCountTT C.truthTable h : ℚ) - (2 ^ n : ℚ) := by
          field_simp
        have h2 : ((T : ℚ) / (2 ^ n : ℚ)) * (2 * (2 ^ n : ℚ)) = 2 * (T : ℚ) := by field_simp
        linarith
      exact lt_of_mul_lt_mul_right hmul (by positivity)
  · intro hall C
    have hC := hall C
    rw [abs_lt] at hC
    rcases hC with ⟨h1, h2⟩
    have h2' : (agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ) <
        (T : ℚ) / (2 ^ n : ℚ) + (1 : ℚ) / 2 := by linarith
    have h1' : (1 : ℚ) / 2 - (T : ℚ) / (2 ^ n : ℚ) <
        (agreeCountTT C.truthTable h : ℚ) / (2 ^ n : ℚ) := by linarith
    have hmul2 : (agreeCountTT C.truthTable h : ℚ) <
        (T : ℚ) + (2 ^ n : ℚ) / 2 := by
      have := (mul_lt_mul_of_pos_right h2' h2n_pos)
      field_simp at this
      linarith
    have hmul1 : (2 ^ n : ℚ) / 2 - (T : ℚ) < (agreeCountTT C.truthTable h : ℚ) := by
      have := (mul_lt_mul_of_pos_right h1' h2n_pos)
      field_simp at this
      linarith
    constructor
    · have hQ : (2 * (agreeCountTT C.truthTable h : ℚ)) < (2 ^ n : ℚ) + 2 * (T : ℚ) := by
        linarith
      exact_mod_cast hQ
    · have hQ : (2 ^ n : ℚ) < (2 * (agreeCountTT C.truthTable h : ℚ)) + 2 * (T : ℚ) := by
        linarith
      exact_mod_cast hQ

/-- Passing the hardness test at size `s'` implies passing at every smaller size `s ≤ s'`. -/
theorem isHardTruthTable_anti_size {n s s' T : Nat} (hs : s ≤ s') {h : TruthTable n}
    (hhard : isHardTruthTable n s' T h = true) :
    isHardTruthTable n s T h = true := by
  rw [isHardTruthTable_eq_true_iff] at hhard ⊢
  intro C
  have hpad := hhard (C.pad hs)
  rwa [SmallCircuit.truthTable_pad] at hpad

/-- Passing the hardness test at threshold `T` implies passing at every looser threshold `T ≤ T'`. -/
theorem isHardTruthTable_mono_thresh {n s T T' : Nat} (hT : T ≤ T') {h : TruthTable n}
    (hhard : isHardTruthTable n s T h = true) :
    isHardTruthTable n s T' h = true := by
  rw [isHardTruthTable_eq_true_iff] at hhard ⊢
  intro C
  obtain ⟨h1, h2⟩ := hhard C
  omega

/-- Whenever `2 * T ≤ 2 ^ n`, any truth table passing `isHardTruthTable n s T` has NO circuit
of size `≤ s` computing it exactly. -/
theorem isHardTruthTable_implies_no_small_circuit {n s T : Nat} (hT : 2 * T ≤ 2 ^ n)
    {h : TruthTable n} (hhard : isHardTruthTable n s T h = true) :
    ¬ hasSmallCircuit n s h := by
  rintro ⟨C, hC⟩
  rw [isHardTruthTable_eq_true_iff] at hhard
  have h1 := (hhard C).1
  rw [hC, agreeCountTT_self] at h1
  omega

/-- Whenever `1 ≤ s` and `2 * T ≤ 2 ^ n`, every constant truth table fails `isHardTruthTable`. -/
theorem isHardTruthTable_const_false {n s T : Nat} (hs : 1 ≤ s) (hT : 2 * T ≤ 2 ^ n)
    (b : Bool) :
    isHardTruthTable n s T (fun _ => b) = false := by
  by_contra hne
  have htrue : isHardTruthTable n s T (fun _ => b) = true := by
    cases h : isHardTruthTable n s T (fun _ => b)
    · exact absurd h hne
    · rfl
  have hno := isHardTruthTable_implies_no_small_circuit hT htrue
  apply hno
  refine ⟨(SmallCircuit.constCircuit n b).pad hs, ?_⟩
  rw [SmallCircuit.truthTable_pad]
  funext i
  simp [SmallCircuit.truthTable, tableOfFn]

end HardnessTest

/-! ## Section 5: Pure-Algebraic Exponential Hoeffding Tail & Hardness Abundance -/

section ExponentialCounting

/-- Agreement count on an arbitrary finite length `N` (decoupled from `2 ^ n` for induction). -/
def agreeCountFin {N : Nat} (f h : Fin N → Bool) : Nat :=
  ((Finset.univ : Finset (Fin N)).filter (fun i => f i == h i)).card

/-- On `N = 2 ^ n`, `agreeCountFin` coincides identically with `agreeCountTT`. -/
@[simp]
theorem agreeCountFin_eq_agreeCountTT {n : Nat} (f h : TruthTable n) :
    agreeCountFin f h = agreeCountTT f h :=
  rfl

/-- Exact moment-generating-function identity in `ℕ`:
`∑_{h : Fin N → Bool} (k + 1)^(agree(f, h)) * (k - 1)^(N - agree(f, h)) = (2 * k)^N`
for every `N`, every `k ≥ 1`, and every reference vector `f : Fin N → Bool`. -/
theorem sum_mgf_agree (k : Nat) (hk : 1 ≤ k) :
    ∀ (N : Nat) (f : Fin N → Bool),
      ∑ h : Fin N → Bool,
        (k + 1) ^ (agreeCountFin f h) * (k - 1) ^ (N - agreeCountFin f h) =
        (2 * k) ^ N
  | 0, f => by
    have hcard : ∀ h : Fin 0 → Bool, agreeCountFin f h = 0 := fun h => by
      simp [agreeCountFin]
    simp [hcard]
  | N + 1, f => by
    let e : (Fin (N + 1) → Bool) ≃ Bool × (Fin N → Bool) :=
      { toFun := fun h => (h 0, fun i => h i.succ)
        invFun := fun p => (Fin.cons p.1 p.2 : Fin (N + 1) → Bool)
        left_inv := fun h => by
          funext i
          refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨b, h'⟩ => by
          simp }
    have hagree_cons : ∀ (b : Bool) (h' : Fin N → Bool),
        agreeCountFin f (Fin.cons (α := fun _ => Bool) b h') =
          (if f 0 == b then 1 else 0) + agreeCountFin (fun i => f i.succ) h' := by
      intro b h'
      unfold agreeCountFin
      have hsplit : (Finset.univ : Finset (Fin (N + 1))).filter
            (fun i => (f i == Fin.cons (α := fun _ => Bool) b h' i) = true) =
          (if f 0 == b then {0} else ∅) ∪
            ((Finset.univ : Finset (Fin N)).filter
              (fun j => (f j.succ == h' j) = true)).map
              ⟨Fin.succ, Fin.succ_injective N⟩ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          cases hfb : (f 0 == b)
          · simp [Fin.succ_ne_zero]
          · simp
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          cases hfb : (f 0 == b)
          · simp [Fin.succ_injective N |>.eq_iff]
          · simp [Fin.succ_ne_zero, Fin.succ_injective N |>.eq_iff]
      rw [hsplit, Finset.card_union_of_disjoint]
      · simp only [Finset.card_map]
        cases f 0 == b <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx2
        obtain ⟨j, _, rfl⟩ := hx2
        cases hfb : (f 0 == b) <;> simp [hfb] at hx1
    have hle : ∀ (h' : Fin N → Bool), agreeCountFin (fun i => f i.succ) h' ≤ N := fun h' => by
      calc agreeCountFin (fun i => f i.succ) h'
          ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := by simp
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_prod_type]
    have hbool : ∑ b : Bool, ∑ h' : Fin N → Bool,
          (k + 1) ^ agreeCountFin f (Fin.cons b h') *
          (k - 1) ^ (N + 1 - agreeCountFin f (Fin.cons b h')) =
        ((k + 1) + (k - 1)) * ∑ h' : Fin N → Bool,
          (k + 1) ^ agreeCountFin (fun i => f i.succ) h' *
          (k - 1) ^ (N - agreeCountFin (fun i => f i.succ) h') := by
      rw [Fintype.sum_bool, add_mul, Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ (b : Bool) (h' : Fin N → Bool),
          (k + 1) ^ agreeCountFin f (Fin.cons b h') *
            (k - 1) ^ (N + 1 - agreeCountFin f (Fin.cons b h')) =
          (if f 0 == b then k + 1 else k - 1) *
            ((k + 1) ^ agreeCountFin (fun i => f i.succ) h' *
             (k - 1) ^ (N - agreeCountFin (fun i => f i.succ) h')) := by
        intro b h'
        rw [hagree_cons]
        have hle' := hle h'
        cases hfb : (f 0 == b)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          have hsub : N + 1 - agreeCountFin (fun i => f i.succ) h' =
              (N - agreeCountFin (fun i => f i.succ) h') + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · simp only [↓reduceIte]
          have hsub : N + 1 - (1 + agreeCountFin (fun i => f i.succ) h') =
              N - agreeCountFin (fun i => f i.succ) h' := by omega
          rw [hsub, add_comm 1, pow_succ]
          ring
      simp_rw [hterm]
      cases hf0 : f 0
      · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
        rw [add_comm]
      · simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
    rw [hbool, sum_mgf_agree k hk N (fun i => f i.succ)]
    have h2k : k + 1 + (k - 1) = 2 * k := by omega
    rw [h2k, pow_succ']

/-- Pure-`ℕ` Markov upper-tail inequality derived from the exact MGF identity:
for `1 ≤ k` and `K ≤ N`, `|{h : agree ≥ K}| * (k + 1)^K * (k - 1)^(N - K) ≤ (2 * k)^N`. -/
theorem card_upper_tail_mgf {N k K : Nat} (hk : 1 ≤ k) (hK : K ≤ N) (f : Fin N → Bool) :
    ((Finset.univ : Finset (Fin N → Bool)).filter (fun h => K ≤ agreeCountFin f h)).card *
      ((k + 1) ^ K * (k - 1) ^ (N - K)) ≤ (2 * k) ^ N := by
  let S := (Finset.univ : Finset (Fin N → Bool)).filter (fun h => K ≤ agreeCountFin f h)
  have hmono : ∀ h ∈ S,
      (k + 1) ^ K * (k - 1) ^ (N - K) ≤
        (k + 1) ^ agreeCountFin f h * (k - 1) ^ (N - agreeCountFin f h) := by
    intro h hh
    have hK_le : K ≤ agreeCountFin f h := (Finset.mem_filter.mp hh).2
    have hleN : agreeCountFin f h ≤ N := by
      calc agreeCountFin f h ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := by simp
    set d := agreeCountFin f h - K
    have hA : agreeCountFin f h = K + d := by omega
    have hB : N - K = (N - agreeCountFin f h) + d := by omega
    have hpow : (k - 1) ^ d ≤ (k + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc (k + 1) ^ K * (k - 1) ^ (N - K)
        = (k + 1) ^ K * (k - 1) ^ ((N - agreeCountFin f h) + d) := by rw [hB]
      _ = (k + 1) ^ K * (k - 1) ^ (N - agreeCountFin f h) * (k - 1) ^ d := by
          rw [pow_add]; ring
      _ ≤ (k + 1) ^ K * (k - 1) ^ (N - agreeCountFin f h) * (k + 1) ^ d :=
          Nat.mul_le_mul_left _ hpow
      _ = (k + 1) ^ (K + d) * (k - 1) ^ (N - agreeCountFin f h) := by
          rw [pow_add]; ring
      _ = (k + 1) ^ agreeCountFin f h * (k - 1) ^ (N - agreeCountFin f h) := by rw [← hA]
  calc S.card * ((k + 1) ^ K * (k - 1) ^ (N - K))
      = ∑ _h ∈ S, ((k + 1) ^ K * (k - 1) ^ (N - K)) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ h ∈ S, ((k + 1) ^ agreeCountFin f h * (k - 1) ^ (N - agreeCountFin f h)) :=
          Finset.sum_le_sum hmono
    _ ≤ ∑ h : Fin N → Bool,
          ((k + 1) ^ agreeCountFin f h * (k - 1) ^ (N - agreeCountFin f h)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = (2 * k) ^ N := sum_mgf_agree k hk N f

/-- Bernoulli's inequality in `ℚ` for `1 - x` (`0 ≤ x ≤ 1`): `1 - m * x ≤ (1 - x) ^ m`. -/
theorem one_sub_pow_ge {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : Nat, 1 - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_ge hx0 hx1 m
    have hnonneg : 0 ≤ 1 - x := by linarith
    have h1 : (1 - (m : ℚ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have h2 : 0 ≤ (m : ℚ) * x * x := by positivity
    rw [pow_succ]
    push_cast
    nlinarith

/-- Bernoulli's inequality in `ℚ` for `1 + x` (`0 ≤ x`): `1 + m * x ≤ (1 + x) ^ m`. -/
theorem one_add_pow_ge {x : ℚ} (hx0 : 0 ≤ x) :
    ∀ m : Nat, 1 + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_add_pow_ge hx0 m
    have hnonneg : 0 ≤ 1 + x := by linarith
    have h1 : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have h2 : 0 ≤ (m : ℚ) * x * x := by positivity
    rw [pow_succ]
    push_cast
    nlinarith

/-- Core rational lower bound for the tilted binomial MGF ratio:
for `k ≥ 2`, `((k^2 - 1) / k^2)^k * ((k + 1) / k)^2 ≥ 1 + 1 / (4 * k)`. -/
theorem mgf_unit_ratio_ge (k : Nat) (hk : 2 ≤ k) :
    (1 : ℚ) + 1 / (4 * (k : ℚ)) ≤
      (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ 2 := by
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
  have hrew : ((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2 = 1 - 1 / (k : ℚ) ^ 2 := by field_simp
  rw [hrew]
  have hx0 : (0 : ℚ) ≤ 1 / (k : ℚ) ^ 2 := by positivity
  have hx1 : 1 / (k : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one hk2_pos]
    nlinarith
  have hbern := one_sub_pow_ge hx0 hx1 k
  have hstep1 : 1 - (k : ℚ) * (1 / (k : ℚ) ^ 2) = ((k : ℚ) - 1) / (k : ℚ) := by
    field_simp
  rw [hstep1] at hbern
  have hsq_nonneg : (0 : ℚ) ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbern hsq_nonneg
  have hpoly : 1 + 1 / (4 * (k : ℚ)) ≤
      (((k : ℚ) - 1) / (k : ℚ)) * (((k : ℚ) + 1) / (k : ℚ)) ^ 2 := by
    have h4k_pos : (0 : ℚ) < 4 * (k : ℚ) ^ 3 := by positivity
    rw [← sub_nonneg]
    have hident : (((k : ℚ) - 1) / (k : ℚ)) * (((k : ℚ) + 1) / (k : ℚ)) ^ 2 -
        (1 + 1 / (4 * (k : ℚ))) =
        (3 * (k : ℚ) ^ 2 - 4 * (k : ℚ) - 4) / (4 * (k : ℚ) ^ 3) := by
      field_simp
      ring
    rw [hident]
    apply div_nonneg _ (le_of_lt h4k_pos)
    nlinarith
  exact le_trans hpoly hmul

/-- **Pure-`ℕ` Exponential Upper-Tail Concentration (`card_upper_tail_exp_bound`):**
For `M ≥ 1`, `1 ≤ T ≤ M`, and any fixed `f : Fin (2 * M) → Bool`,
`2 ^ (T ^ 2 / (8 * M)) * |{h : agree(f, h) ≥ M + T}| ≤ 2 ^ (2 * M)`. -/
theorem card_upper_tail_exp_bound {M T : Nat} (hT1 : 1 ≤ T) (hTM : T ≤ M)
    (f : Fin (2 * M) → Bool) :
    2 ^ (T ^ 2 / (8 * M)) *
      ((Finset.univ : Finset (Fin (2 * M) → Bool)).filter
        (fun h => M + T ≤ agreeCountFin f h)).card ≤
      2 ^ (2 * M) := by
  let k : Nat := M / T + 1
  have hk2 : 2 ≤ k := by
    have hdiv : 1 ≤ M / T := Nat.div_pos hTM hT1
    omega
  have hk1 : 1 ≤ k := by omega
  have hMT : M + T ≤ 2 * M := by omega
  have hmgf := card_upper_tail_mgf (N := 2 * M) (k := k) (K := M + T) hk1 hMT f
  have hsub : 2 * M - (M + T) = M - T := by omega
  rw [hsub] at hmgf
  set cnt := ((Finset.univ : Finset (Fin (2 * M) → Bool)).filter
    (fun h => M + T ≤ agreeCountFin f h)).card
  set q := T ^ 2 / (8 * M)
  -- Show `(2^q : ℚ) * (k^(2*M) : ℚ) ≤ ((k+1)^(M+T) * (k-1)^(M-T) : ℚ)`.
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk2M_pos : (0 : ℚ) < (k : ℚ) ^ (2 * M) := by positivity
  have hfactor : (((k + 1 : Nat) ^ (M + T) * (k - 1 : Nat) ^ (M - T) : Nat) : ℚ) /
      (k : ℚ) ^ (2 * M) =
      (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (M - T) * (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * T) := by
    have hk_sub : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
    push_cast
    rw [hk_sub]
    have hMT_split : M + T = (M - T) + 2 * T := by omega
    have h2M_split : 2 * M = 2 * (M - T) + 2 * T := by omega
    rw [hMT_split, pow_add ((k : ℚ) + 1) (M - T) (2 * T), h2M_split,
      pow_add (k : ℚ) (2 * (M - T)) (2 * T), pow_mul (k : ℚ) 2 (M - T)]
    have hdiff : ((k : ℚ) + 1) ^ (M - T) * ((k : ℚ) - 1) ^ (M - T) =
        ((k : ℚ) ^ 2 - 1) ^ (M - T) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [div_pow, div_pow]
    calc ((k : ℚ) + 1) ^ (M - T) * ((k : ℚ) + 1) ^ (2 * T) * ((k : ℚ) - 1) ^ (M - T) /
            (((k : ℚ) ^ 2) ^ (M - T) * (k : ℚ) ^ (2 * T))
        = (((k : ℚ) + 1) ^ (M - T) * ((k : ℚ) - 1) ^ (M - T)) * ((k : ℚ) + 1) ^ (2 * T) /
            (((k : ℚ) ^ 2) ^ (M - T) * (k : ℚ) ^ (2 * T)) := by ring
      _ = ((k : ℚ) ^ 2 - 1) ^ (M - T) * ((k : ℚ) + 1) ^ (2 * T) /
            (((k : ℚ) ^ 2) ^ (M - T) * (k : ℚ) ^ (2 * T)) := by rw [hdiff]
      _ = ((k : ℚ) ^ 2 - 1) ^ (M - T) / ((k : ℚ) ^ 2) ^ (M - T) *
            (((k : ℚ) + 1) ^ (2 * T) / (k : ℚ) ^ (2 * T)) := by
          rw [mul_div_mul_comm]
  have hMT_le_kT : M - T ≤ k * T := by
    have hlt : M < (M / T + 1) * T := by
      have hmod := Nat.div_add_mod M T
      have hmlt : M % T < T := Nat.mod_lt M hT1
      nlinarith
    dsimp only [k]
    omega
  have hbase_le_one : ((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hbase_nonneg : (0 : ℚ) ≤ ((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2 := by
    apply div_nonneg _ (by positivity)
    nlinarith
  have hpow_anti : (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (k * T) ≤
      (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (M - T) :=
    pow_le_pow_of_le_one hbase_nonneg hbase_le_one hMT_le_kT
  have hunit := mgf_unit_ratio_ge k hk2
  have h1_4k_nonneg : (0 : ℚ) ≤ 1 + 1 / (4 * (k : ℚ)) := by positivity
  have hpow_T : (1 + 1 / (4 * (k : ℚ))) ^ T ≤
      (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (M - T) * (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * T) := by
    calc (1 + 1 / (4 * (k : ℚ))) ^ T
        ≤ ((((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ 2) ^ T :=
          pow_le_pow_left₀ h1_4k_nonneg hunit T
      _ = (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (k * T) *
            (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * T) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (M - T) *
            (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * T) :=
          mul_le_mul_of_nonneg_right hpow_anti (by positivity)
  have h4kq_le_T : 4 * k * q ≤ T := by
    have hTk : T * k ≤ 2 * M := by
      have hdiv_mul : T * (M / T) ≤ M := Nat.mul_div_le M T
      change T * (M / T + 1) ≤ 2 * M
      nlinarith
    have h8Mq : 8 * M * q ≤ T * T := by
      have h1 : 8 * M * q ≤ T ^ 2 := Nat.mul_div_le (T ^ 2) (8 * M)
      have h2 : T ^ 2 = T * T := sq T
      omega
    have hmul : T * (4 * k * q) ≤ T * T := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hT1
  have h2_le_step : (2 : ℚ) ≤ (1 + 1 / (4 * (k : ℚ))) ^ (4 * k) := by
    have hbern := one_add_pow_ge (x := 1 / (4 * (k : ℚ))) (by positivity) (4 * k)
    have hsimp : (1 : ℚ) + ((4 * k : Nat) : ℚ) * (1 / (4 * (k : ℚ))) = 2 := by
      push_cast
      field_simp
      ring
    linarith
  have h2q_le : (2 : ℚ) ^ q ≤ (1 + 1 / (4 * (k : ℚ))) ^ T := by
    have h1_ge : (1 : ℚ) ≤ 1 + 1 / (4 * (k : ℚ)) := by
      have : (0 : ℚ) ≤ 1 / (4 * (k : ℚ)) := by positivity
      linarith
    calc (2 : ℚ) ^ q
        ≤ ((1 + 1 / (4 * (k : ℚ))) ^ (4 * k)) ^ q := pow_le_pow_left₀ (by norm_num) h2_le_step q
      _ = (1 + 1 / (4 * (k : ℚ))) ^ (4 * k * q) := by rw [← pow_mul]
      _ ≤ (1 + 1 / (4 * (k : ℚ))) ^ T := pow_le_pow_right₀ h1_ge h4kq_le_T
  have hratio_ge : (2 : ℚ) ^ q ≤
      (((k + 1 : Nat) ^ (M + T) * (k - 1 : Nat) ^ (M - T) : Nat) : ℚ) / (k : ℚ) ^ (2 * M) := by
    rw [hfactor]
    exact le_trans h2q_le hpow_T
  have hnat_bound : 2 ^ q * k ^ (2 * M) ≤ (k + 1) ^ (M + T) * (k - 1) ^ (M - T) := by
    have hQ : (2 : ℚ) ^ q * (k : ℚ) ^ (2 * M) ≤
        (((k + 1 : Nat) ^ (M + T) * (k - 1 : Nat) ^ (M - T) : Nat) : ℚ) :=
      (le_div_iff₀ hk2M_pos).mp hratio_ge
    have hQ' : ((2 ^ q * k ^ (2 * M) : Nat) : ℚ) ≤
        (((k + 1) ^ (M + T) * (k - 1) ^ (M - T) : Nat) : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hQ
    exact_mod_cast hQ'
  have hk2M_nat_pos : 0 < k ^ (2 * M) := Nat.pow_pos (by omega)
  have hfinal : cnt * (2 ^ q * k ^ (2 * M)) ≤ 2 ^ (2 * M) * k ^ (2 * M) := by
    calc cnt * (2 ^ q * k ^ (2 * M))
        ≤ cnt * ((k + 1) ^ (M + T) * (k - 1) ^ (M - T)) := Nat.mul_le_mul_left cnt hnat_bound
      _ ≤ (2 * k) ^ (2 * M) := hmgf
      _ = 2 ^ (2 * M) * k ^ (2 * M) := Nat.mul_pow 2 k (2 * M)
  have hfinal' : (2 ^ q * cnt) * k ^ (2 * M) ≤ 2 ^ (2 * M) * k ^ (2 * M) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hfinal
  exact Nat.le_of_mul_le_mul_right hfinal' hk2M_nat_pos

/-- **Two-Sided Exponential Concentration (`card_correlated_exp_bound`):**
For `n ≥ 1`, `1 ≤ T ≤ 2 ^ (n - 1)`, and any fixed `f : TruthTable n`,
`2 ^ (T ^ 2 / (4 * 2 ^ n)) * |{h : isCorrelatedTT T f h = true}| ≤ 2 * 2 ^ (2 ^ n)`. -/
theorem card_correlated_exp_bound {n T : Nat} (hn : 1 ≤ n) (hT1 : 1 ≤ T)
    (hTM : T ≤ 2 ^ (n - 1)) (f : TruthTable n) :
    2 ^ (T ^ 2 / (4 * 2 ^ n)) *
      ((Finset.univ : Finset (TruthTable n)).filter
        (fun h => isCorrelatedTT T f h = true)).card ≤
      2 * 2 ^ (2 ^ n) := by
  let M : Nat := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ']
  have h8M : 8 * M = 4 * 2 ^ n := by omega
  let e : Fin (2 ^ n) ≃ Fin (2 * M) := finCongr h2M.symm
  let f' : Fin (2 * M) → Bool := fun i => f (e.symm i)
  let upSet := (Finset.univ : Finset (TruthTable n)).filter
    (fun h => 2 ^ n + 2 * T ≤ 2 * agreeCountTT f h)
  let loSet := (Finset.univ : Finset (TruthTable n)).filter
    (fun h => 2 * agreeCountTT f h + 2 * T ≤ 2 ^ n)
  have hcov : ((Finset.univ : Finset (TruthTable n)).filter
      (fun h => isCorrelatedTT T f h = true)) ⊆ upSet ∪ loSet := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCorrelatedTT,
      decide_eq_true_eq] at hh
    simp only [Finset.mem_union, upSet, loSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hh
  have hcard_union : ((Finset.univ : Finset (TruthTable n)).filter
      (fun h => isCorrelatedTT T f h = true)).card ≤ upSet.card + loSet.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le upSet loSet)
  have hlo_eq_up : loSet.card = upSet.card := by
    refine Finset.card_bij (fun h _ => fun i => !(h i)) ?_ ?_ ?_
    · intro h hh
      simp only [loSet, upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have hcomp := agreeCountTT_not_right f h
      omega
    · intro h₁ _ h₂ _ heq
      funext i
      have hpt : (!(h₁ i)) = (!(h₂ i)) := congrFun heq i
      cases hb1 : h₁ i <;> cases hb2 : h₂ i <;> simp [hb1, hb2] at hpt ⊢
    · intro h hh
      refine ⟨fun i => !(h i), ?_, by funext i; simp⟩
      simp only [loSet, upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have hcomp := agreeCountTT_not_right f (fun i => !(h i))
      have hnn : (fun i => !!(h i)) = h := by funext i; simp
      rw [hnn] at hcomp
      omega
  have hup_eq : upSet.card =
      ((Finset.univ : Finset (Fin (2 * M) → Bool)).filter
        (fun h' => M + T ≤ agreeCountFin f' h')).card := by
    refine Finset.card_bij (fun h _ => fun i => h (e.symm i)) ?_ ?_ ?_
    · intro h hh
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have hagree : agreeCountFin f' (fun i => h (e.symm i)) = agreeCountTT f h := by
        unfold agreeCountFin agreeCountTT
        refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ hEq; exact e.symm.injective hEq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨e j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', Equiv.symm_apply_apply]
          exact hj
      rw [hagree]
      omega
    · intro h₁ _ h₂ _ heq
      funext j
      have := congrFun heq (e j)
      simpa using this
    · intro h' hh'
      refine ⟨fun j => h' (e j), ?_, by funext i; simp⟩
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢
      have hagree : agreeCountTT f (fun j => h' (e j)) = agreeCountFin f' h' := by
        unfold agreeCountTT agreeCountFin
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [f'] using hj
        · intro j₁ _ j₂ _ hEq; exact e.injective hEq
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨e.symm i, by simpa [f'] using hi, by simp⟩
      rw [hagree]
      omega
  have hexp := card_upper_tail_exp_bound (M := M) (T := T) hT1 hTM f'
  rw [h8M, ← hup_eq] at hexp
  have h2M_pow : 2 ^ (2 * M) = 2 ^ (2 ^ n) := by rw [h2M]
  rw [h2M_pow] at hexp
  calc 2 ^ (T ^ 2 / (4 * 2 ^ n)) *
        ((Finset.univ : Finset (TruthTable n)).filter
          (fun h => isCorrelatedTT T f h = true)).card
      ≤ 2 ^ (T ^ 2 / (4 * 2 ^ n)) * (upSet.card + loSet.card) :=
        Nat.mul_le_mul_left _ hcard_union
    _ = 2 * (2 ^ (T ^ 2 / (4 * 2 ^ n)) * upSet.card) := by rw [hlo_eq_up]; ring
    _ ≤ 2 * 2 ^ (2 ^ n) := Nat.mul_le_mul_left 2 hexp

/-- Number of truth tables `h : TruthTable n` passing `isHardTruthTable n s T h = true`. -/
def hardTableCount (n s T : Nat) : Nat :=
  ((Finset.univ : Finset (TruthTable n)).filter (fun h => isHardTruthTable n s T h = true)).card

/-- Number of truth tables `h : TruthTable n` failing `isHardTruthTable n s T h = false`. -/
def nonHardTableCount (n s T : Nat) : Nat :=
  ((Finset.univ : Finset (TruthTable n)).filter (fun h => isHardTruthTable n s T h = false)).card

/-- Every truth table either passes or fails `isHardTruthTable n s T`. -/
theorem hardTableCount_add_nonHardTableCount (n s T : Nat) :
    hardTableCount n s T + nonHardTableCount n s T = 2 ^ (2 ^ n) := by
  unfold hardTableCount nonHardTableCount
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (TruthTable n)))
    (p := fun h => isHardTruthTable n s T h = true)
  have hneg : (Finset.univ.filter (fun h : TruthTable n => ¬(isHardTruthTable n s T h = true))) =
      (Finset.univ.filter (fun h : TruthTable n => isHardTruthTable n s T h = false)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases isHardTruthTable n s T h <;> simp
  rw [hneg] at hpart
  simpa using hpart

/-- Exact fraction of truth tables in `{0, 1}^{2^n}` passing `isHardTruthTable n s T`. -/
def hardTableProb (n s T : Nat) : ℚ :=
  (hardTableCount n s T : ℚ) / (2 ^ (2 ^ n) : ℚ)

/-- Exact fraction of truth tables in `{0, 1}^{2^n}` failing `isHardTruthTable n s T`. -/
def nonHardTableProb (n s T : Nat) : ℚ :=
  (nonHardTableCount n s T : ℚ) / (2 ^ (2 ^ n) : ℚ)

/-- `hardTableProb + nonHardTableProb = 1`. -/
theorem hardTableProb_add_nonHardTableProb (n s T : Nat) :
    hardTableProb n s T + nonHardTableProb n s T = 1 := by
  unfold hardTableProb nonHardTableProb
  rw [← add_div]
  have hsum : ((hardTableCount n s T : ℚ) + (nonHardTableCount n s T : ℚ)) =
      (2 ^ (2 ^ n) : ℚ) := by
    exact_mod_cast hardTableCount_add_nonHardTableCount n s T
  rw [hsum, div_self (by positivity)]

/-- **Pure-`ℕ` Union-Bound Hardness Abundance (`kab01_hard_truth_tables_abundant_nat`):**
For `n ≥ 1` and `1 ≤ T ≤ 2 ^ (n - 1)`, the number of truth tables failing `isHardTruthTable n s T`
satisfies `2 ^ (T ^ 2 / (4 * 2 ^ n)) * nonHardTableCount n s T ≤ 2 * |enumCircuits n s| * 2^(2^n)`. -/
theorem kab01_hard_truth_tables_abundant_nat {n s T : Nat} (hn : 1 ≤ n) (hT1 : 1 ≤ T)
    (hTM : T ≤ 2 ^ (n - 1)) :
    2 ^ (T ^ 2 / (4 * 2 ^ n)) * nonHardTableCount n s T ≤
      2 * (enumCircuits n s).length * 2 ^ (2 ^ n) := by
  have hcov : ((Finset.univ : Finset (TruthTable n)).filter
      (fun h => isHardTruthTable n s T h = false)) ⊆
      (enumCircuits n s).toFinset.biUnion (fun C =>
        (Finset.univ : Finset (TruthTable n)).filter
          (fun h => isCorrelatedTT T C.truthTable h = true)) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHardTruthTable,
      List.all_eq_false] at hh
    obtain ⟨C, hCmem, hcorr⟩ := hh
    have hcorr_true : isCorrelatedTT T C.truthTable h = true := by
      cases hc : isCorrelatedTT T C.truthTable h
      · simp [hc] at hcorr
      · rfl
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C, hCmem, hcorr_true⟩
  have hcard_le : nonHardTableCount n s T ≤
      ∑ C ∈ (enumCircuits n s).toFinset,
        ((Finset.univ : Finset (TruthTable n)).filter
          (fun h => isCorrelatedTT T C.truthTable h = true)).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have htoFinset_card : (enumCircuits n s).toFinset.card ≤ (enumCircuits n s).length :=
    List.toFinset_card_le (enumCircuits n s)
  calc 2 ^ (T ^ 2 / (4 * 2 ^ n)) * nonHardTableCount n s T
      ≤ 2 ^ (T ^ 2 / (4 * 2 ^ n)) * ∑ C ∈ (enumCircuits n s).toFinset,
          ((Finset.univ : Finset (TruthTable n)).filter
            (fun h => isCorrelatedTT T C.truthTable h = true)).card :=
        Nat.mul_le_mul_left _ hcard_le
    _ = ∑ C ∈ (enumCircuits n s).toFinset,
          2 ^ (T ^ 2 / (4 * 2 ^ n)) *
            ((Finset.univ : Finset (TruthTable n)).filter
              (fun h => isCorrelatedTT T C.truthTable h = true)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _C ∈ (enumCircuits n s).toFinset, (2 * 2 ^ (2 ^ n)) :=
        Finset.sum_le_sum (fun C _ => card_correlated_exp_bound hn hT1 hTM C.truthTable)
    _ = (enumCircuits n s).toFinset.card * (2 * 2 ^ (2 ^ n)) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ (enumCircuits n s).length * (2 * 2 ^ (2 ^ n)) :=
        Nat.mul_le_mul_right _ htoFinset_card
    _ = 2 * (enumCircuits n s).length * 2 ^ (2 ^ n) := by ring

/-- **Kabanets Shannon Hardness-Test Abundance Theorem (`kab01_hard_truth_tables_abundant`):**
For `n ≥ 1` and `1 ≤ T ≤ 2 ^ (n - 1)`, a uniform random truth table `h : TruthTable n` passes
`isHardTruthTable n s T` with probability at least
`1 - 2 * |enumCircuits n s| / 2 ^ (T ^ 2 / (4 * 2 ^ n))` (and hence at least
`1 - 2 * circuitEnumBound n s / 2 ^ (T ^ 2 / (4 * 2 ^ n))`). -/
theorem kab01_hard_truth_tables_abundant {n s T : Nat} (hn : 1 ≤ n) (hT1 : 1 ≤ T)
    (hTM : T ≤ 2 ^ (n - 1)) :
    1 - (2 * ((enumCircuits n s).length : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
      hardTableProb n s T ∧
    1 - (2 * (circuitEnumBound n s : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
      hardTableProb n s T := by
  have hnat := kab01_hard_truth_tables_abundant_nat (s := s) hn hT1 hTM
  have hnatQ : ((2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) * (nonHardTableCount n s T : ℚ)) ≤
      (2 * ((enumCircuits n s).length : ℚ)) * (2 ^ (2 ^ n) : ℚ) := by
    exact_mod_cast hnat
  have h2pow_pos : (0 : ℚ) < (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) := by positivity
  have h22n_pos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
  have hnonHard : nonHardTableProb n s T ≤
      (2 * ((enumCircuits n s).length : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) := by
    unfold nonHardTableProb
    rw [div_le_div_iff₀ h22n_pos h2pow_pos]
    linarith
  have h1 : 1 - (2 * ((enumCircuits n s).length : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
      hardTableProb n s T := by
    have hsum := hardTableProb_add_nonHardTableProb n s T
    linarith
  have hlen_le : ((enumCircuits n s).length : ℚ) ≤ (circuitEnumBound n s : ℚ) := by
    exact_mod_cast enumCircuits_length_le n s
  have h2 : 1 - (2 * (circuitEnumBound n s : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
      hardTableProb n s T := by
    have hdiv : (2 * ((enumCircuits n s).length : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
        (2 * (circuitEnumBound n s : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pow_pos)
    linarith
  exact ⟨h1, h2⟩

/-- Elementary dominance lemma: `2 ^ n` eventually dominates `C * n ^ k`. -/
theorem exists_two_pow_ge_mul_pow (C k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * n ^ k ≤ 2 ^ n := by
  have hsq : ∀ u : Nat, 4 ≤ u → u * u ≤ 2 ^ u := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu4 : u < 4
      · have : u = 3 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        rw [pow_succ']
        nlinarith
  let d : Nat := k + 2
  let q₀ : Nat := 2 * d + C + 4
  refine ⟨d * q₀, fun n hn => ?_⟩
  let q : Nat := n / d
  have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by nlinarith)
  have hq4 : 4 ≤ q := by omega
  have h2q : q * q ≤ 2 ^ q := hsq q hq4
  have hn_le : n ≤ d * (q + 1) := by
    have hdiv : d * q + n % d = n := Nat.div_add_mod n d
    have hmod : n % d < d := Nat.mod_lt n (by omega : 0 < d)
    nlinarith
  have hn_le_2q : n ≤ 2 ^ q := by
    have h1 : d * (q + 1) ≤ 2 * d * q := by nlinarith
    have h2 : 2 * d * q ≤ q * q := by
      have h2d_le_q : 2 * d ≤ q := by dsimp only [q₀] at hq_ge; omega
      exact Nat.mul_le_mul_right q h2d_le_q
    exact le_trans hn_le (le_trans h1 (le_trans h2 h2q))
  have hC_le_2q : C ≤ 2 ^ q := by
    have hC_le_q : C ≤ q := by dsimp only [q₀] at hq_ge; omega
    have hq_le_sq : q ≤ q * q := Nat.le_mul_self q
    exact le_trans hC_le_q (le_trans hq_le_sq h2q)
  have hexp_le : (k + 1) * q ≤ n := by
    have hdq : d * q ≤ n := Nat.mul_div_le n d
    have hkd : k + 1 ≤ d := by dsimp only [d]; omega
    exact le_trans (Nat.mul_le_mul_right q hkd) hdq
  calc C * n ^ k
      ≤ 2 ^ q * (2 ^ q) ^ k :=
        Nat.mul_le_mul hC_le_2q (Nat.pow_le_pow_left hn_le_2q k)
    _ = 2 ^ q * 2 ^ (q * k) := by rw [← pow_mul]
    _ = 2 ^ (q + q * k) := by rw [← pow_add]
    _ = 2 ^ ((k + 1) * q) := by congr 1; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp_le

/-- Explicit polynomial upper bound on `circuitEnumBound (A + v) s` in terms of `v + 1`. -/
theorem circuitEnumBound_poly_le (A s v : Nat) :
    circuitEnumBound (A + v) s ≤
      (A + s + 1) * (5 * (A + s + 1) ^ 2) ^ s * (v + 1) ^ (2 * s + 1) := by
  unfold circuitEnumBound
  set B := A + s + 1
  have hlin : A + v + s ≤ B * (v + 1) := by
    change A + v + s ≤ (A + s + 1) * (v + 1)
    nlinarith
  have hquad : 2 + (A + v + s) + 2 * (A + v + s) * (A + v + s) ≤
      5 * B ^ 2 * (v + 1) ^ 2 := by
    have h1 : 1 ≤ B := by omega
    have h2 : 1 ≤ v + 1 := by omega
    have h3 : 1 ≤ B * (v + 1) := by nlinarith
    nlinarith
  have hpow : (2 + (A + v + s) + 2 * (A + v + s) * (A + v + s)) ^ s ≤
      (5 * B ^ 2) ^ s * (v + 1) ^ (2 * s) := by
    calc (2 + (A + v + s) + 2 * (A + v + s) * (A + v + s)) ^ s
        ≤ (5 * B ^ 2 * (v + 1) ^ 2) ^ s := Nat.pow_le_pow_left hquad s
      _ = (5 * B ^ 2) ^ s * ((v + 1) ^ 2) ^ s := Nat.mul_pow _ _ s
      _ = (5 * B ^ 2) ^ s * (v + 1) ^ (2 * s) := by rw [← pow_mul]
  calc (A + v + s) * (2 + (A + v + s) + 2 * (A + v + s) * (A + v + s)) ^ s
      ≤ (B * (v + 1)) * ((5 * B ^ 2) ^ s * (v + 1) ^ (2 * s)) :=
        Nat.mul_le_mul hlin hpow
    _ = B * (5 * B ^ 2) ^ s * (v + 1) ^ (2 * s + 1) := by
        rw [pow_succ]; ring

/-- **Non-Vacuous Parameter Existence (`kab01_exists_abundant_hardness_params`):**
For every circuit-size bound `s`, target inverse failure rate `invDelta ≥ 1`, and threshold
denominator `R ≥ 1`, there exist explicit parameters `n ≥ 1` and `T ≥ 1` such that:
1. `2 * R * T ≤ 2 ^ n` (so `T ≤ 2 ^ (n - 1)` and `T / 2^n ≤ 1 / (2 * R)`), and
2. `1 - 1 / invDelta ≤ hardTableProb n s T`. -/
theorem kab01_exists_abundant_hardness_params (s invDelta R : Nat)
    (hDelta : 1 ≤ invDelta) (hR : 1 ≤ R) :
    ∃ (n T : Nat),
      1 ≤ n ∧ 1 ≤ T ∧ 2 * R * T ≤ 2 ^ n ∧
      (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤ hardTableProb n s T := by
  let r : Nat := 2 * R
  have hr1 : 1 ≤ r := by omega
  have h2R_le : 2 * R ≤ 2 ^ r := le_of_lt (Nat.lt_two_pow_self (n := r))
  let A : Nat := 2 * r + 2
  let C₀ : Nat := 2 * invDelta * ((A + s + 1) * (5 * (A + s + 1) ^ 2) ^ s)
  obtain ⟨v₀, hv₀⟩ := exists_two_pow_ge_mul_pow (2 * C₀) (2 * s + 1)
  let v : Nat := v₀
  let n : Nat := A + v
  let T : Nat := 2 ^ (r + 2 + v)
  have hn1 : 1 ≤ n := by omega
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have h2RT : 2 * R * T ≤ 2 ^ n := by
    have hexp : r + (r + 2 + v) = n := by omega
    calc 2 * R * T ≤ 2 ^ r * 2 ^ (r + 2 + v) := Nat.mul_le_mul_right T h2R_le
      _ = 2 ^ (r + (r + 2 + v)) := by rw [← pow_add]
      _ = 2 ^ n := by rw [hexp]
  have hTM : T ≤ 2 ^ (n - 1) := by
    have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ']
    have h2T : 2 * T ≤ 2 ^ n := by
      calc 2 * T = 2 * 1 * T := by ring
        _ ≤ 2 * R * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 hR)
        _ ≤ 2 ^ n := h2RT
    omega
  have hTsq_div : T ^ 2 / (4 * 2 ^ n) = 2 ^ v := by
    have hTsq : T ^ 2 = 2 ^ (2 * r + 4 + 2 * v) := by
      dsimp only [T]
      rw [← pow_mul]
      congr 1
      ring
    have hden : 4 * 2 ^ n = 2 ^ (2 * r + 4 + v) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← pow_add]
      congr 1
      omega
    have hsplit : 2 ^ (2 * r + 4 + 2 * v) = 2 ^ (2 * r + 4 + v) * 2 ^ v := by
      rw [← pow_add]
      congr 1
      omega
    rw [hTsq, hden, hsplit, Nat.mul_div_right _ (Nat.pow_pos (by omega))]
  have hv_bound : 2 * invDelta * circuitEnumBound n s ≤ 2 ^ (2 ^ v) := by
    have hpoly := circuitEnumBound_poly_le A s v
    have hdom := hv₀ (v + 1) (by omega)
    have h2v_le : 2 ^ (v + 1) ≤ 2 ^ (2 ^ v) := by
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.lt_two_pow_self (n := v)
    calc 2 * invDelta * circuitEnumBound n s
        ≤ 2 * invDelta * ((A + s + 1) * (5 * (A + s + 1) ^ 2) ^ s * (v + 1) ^ (2 * s + 1)) :=
          Nat.mul_le_mul_left _ hpoly
      _ = C₀ * (v + 1) ^ (2 * s + 1) := by dsimp only [C₀]; ring
      _ ≤ (2 * C₀) * (v + 1) ^ (2 * s + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (v + 1) := hdom
      _ ≤ 2 ^ (2 ^ v) := h2v_le
  have hab := (kab01_hard_truth_tables_abundant (n := n) (s := s) (T := T) hn1 hT1 hTM).2
  rw [hTsq_div] at hab
  have hinv_pos : (0 : ℚ) < (invDelta : ℚ) := by exact_mod_cast hDelta
  have h22v_pos : (0 : ℚ) < (2 ^ (2 ^ v) : ℚ) := by positivity
  have hfrac : (2 * (circuitEnumBound n s : ℚ)) / (2 ^ (2 ^ v) : ℚ) ≤
      (1 : ℚ) / (invDelta : ℚ) := by
    rw [div_le_div_iff₀ h22v_pos hinv_pos]
    have hvQ : (2 * (invDelta : ℚ) * (circuitEnumBound n s : ℚ)) ≤ (2 ^ (2 ^ v) : ℚ) := by
      exact_mod_cast hv_bound
    linarith
  refine ⟨n, T, hn1, hT1, h2RT, by linarith⟩

/-- Immediate existential corollary: for any circuit size `s` and threshold denominator `R ≥ 1`,
there exist `n ≥ 1`, `T ≥ 1`, and a concrete truth table `h : TruthTable n` passing
`isHardTruthTable n s T h = true` with `2 * R * T ≤ 2 ^ n`. -/
theorem kab01_exists_hard_truth_table (s R : Nat) (hR : 1 ≤ R) :
    ∃ (n T : Nat) (h : TruthTable n),
      1 ≤ n ∧ 1 ≤ T ∧ 2 * R * T ≤ 2 ^ n ∧ isHardTruthTable n s T h = true := by
  obtain ⟨n, T, hn1, hT1, h2RT, hprob⟩ := kab01_exists_abundant_hardness_params s 2 R (by omega) hR
  have hpos : (0 : ℚ) < hardTableProb n s T := by linarith
  have hcnt_pos : 0 < hardTableCount n s T := by
    unfold hardTableProb at hpos
    have hden_pos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
    have hnum_pos : (0 : ℚ) < (hardTableCount n s T : ℚ) := (div_pos_iff_of_pos_right hden_pos).mp hpos
    exact_mod_cast hnum_pos
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hcnt_pos
  have hhard : isHardTruthTable n s T h = true := (Finset.mem_filter.mp hh).2
  exact ⟨n, T, h, hn1, hT1, h2RT, hhard⟩

end ExponentialCounting

end PNP.Kab01SmallCircuitEnumAndHardnessTestCore
