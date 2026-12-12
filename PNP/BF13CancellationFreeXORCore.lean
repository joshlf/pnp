/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.GKW21LinearCircuitRigidityCore
import PNP.GKPV12XORCircuitAndChernoffCore

/-!
# Cancellation-Free XOR Circuits, Monotone OR Circuits, NMPW, & Constructive Lupanov (BF13)

Core formalization for Joan Boyar and Magnus Gausdal Find, *"Cancellation-Free Circuits in
Unbounded and Bounded Depth"*, *Theoretical Computer Science* `572`:1–15 (2015,
`https://doi.org/10.1016/j.tcs.2014.10.014`; preliminary version *FCT* 2013,
`https://doi.org/10.1007/978-3-642-40164-0_17`; preprint `arXiv:1305.3041v2`,
`https://arxiv.org/abs/1305.3041`).

## Main Components

1. **Cancellation-Free `F2LinearCircuit` Semantics (`§2`):**
   Defines `IsCancellationFree` (disjoint child variable supports at every `⊕` gate) and
   `AncestorMonotone` (support inclusion along every directed DAG path) on
   `GKW21LinearCircuitRigidityCore.F2LinearCircuit`, and proves their exact equivalence
   (`bf13_isCancellationFree_iff_ancestorMonotone`).
2. **Monotone `OR` Circuits & Proposition 1 (`C_∨ ≤ C_{CF}`):**
   Defines fan-in-2 `BF13ORCircuit` and unbounded-fan-in depth-`d` `DepthORCircuit`, sequential
   composition (`compF2Linear`, `BF13ORCircuit.comp`), and proves Proposition 1 in both unbounded
   depth (`bf13_prop1_or_le_cf`) and bounded depth (`bf13_prop1_depth_or_le_cf`).
3. **Concrete Small Separations (`§2`, Figure 1 & Matrix `B`):**
   Proves `C_⊕(A_fig1) = 4 < 5 = C_∨(A_fig1) = C_{CF}(A_fig1)` (`bf13_fig1_separation`) and
   `C_∨(B_sep) = 6 < 7 ≤ C_{CF}(B_sep)` (`bf13_sepB_separation`).
4. **Inline NMPW Lemma 1 (`k`-Free Lower Bounds):**
   Proves from first principles that any `k`-free `m × n` Boolean matrix `A` (`1 ≤ k`) satisfies
   `|A| ≤ 2 k² C.size + k m` for fan-in-2 `BF13ORCircuit` (`bf13_lem1_nmpw_or_gate_lb`) and
   `|A| ≤ k² C.wireCount` for unbounded-fan-in `DepthORCircuit` (`bf13_lem1_nmpw_depth_wire_lb`).
5. **Inline Constructive Lupanov (`Thm 2` & `Thm 8`) & Depth-1 `XORCircuit`:**
   Constructs column-block and row-strip bucket cancellation-free fan-in-2 circuits
   (`bf13_lupanov_col_cf`, `bf13_lupanov_row_cf`), depth-2 `XORCircuit`s via
   `XORCircuit.ofBipartite`, `XORCircuit.comp`, and `XORCircuit.transpose`
   (`bf13_lupanov_depth2_col`, `bf13_lupanov_depth2_row`), and depth-1 `XORCircuit`s
   (`bf13_depth1_xor_circuit`).
-/

set_option autoImplicit false

namespace PNP.BF13CancellationFreeXORCore

open scoped BigOperators Matrix
open PNP.GKW21LinearCircuitRigidityCore
open PNP.GKPV12ArbitraryGateCodeMatroid
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore

/-! ## Section 1: Cancellation-Free Predicate & Ancestor Monotonicity (`§2`) -/

/-- Boolean conversion of an `𝔽₂` matrix (`1 ↦ true`, `0 ↦ false`). -/
def z2MatToBool {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j => z2ToBool (M i j)

/-- `𝔽₂` conversion of a Boolean matrix (`true ↦ 1`, `false ↦ 0`). -/
def boolMatToZ2 {m n : Nat} (A : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => boolToZ2 (A i j)

/-- Integer `0/1` conversion of an `𝔽₂` matrix (`1 ↦ 1`, `0 ↦ 0`). -/
def z2MatToInt {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => if M i j = 1 then 1 else 0

/-- Hamming weight `|A|` (number of `true` entries) of a Boolean matrix. -/
def matWeight {m n : Nat} (A : Matrix (Fin m) (Fin n) Bool) : Nat :=
  (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 = true).card

/-- Hamming weight `|M|` (number of `1` entries) of an `𝔽₂` matrix. -/
def matWeightZ2 {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Nat :=
  matWeight (z2MatToBool M)

/-- Input-variable support of wire `w` in an `F2LinearCircuit`: `{ i | wireVec w i = 1 }`. -/
def wireSupp (C : F2LinearCircuit) (w : Nat) : Finset (Fin C.varCount) :=
  Finset.univ.filter fun i => C.wireVec w i = 1

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- `z2ToBool a = true ↔ a = 1`. -/
theorem z2ToBool_eq_true_iff (a : ZMod 2) : z2ToBool a = true ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- `boolToZ2 b = 1 ↔ b = true`. -/
theorem boolToZ2_eq_one_iff (b : Bool) : boolToZ2 b = 1 ↔ b = true := by
  cases b <;> decide

/-- Wire `0` has empty support. -/
theorem wireSupp_zero (C : F2LinearCircuit) : wireSupp C 0 = ∅ := by
  ext i
  simp [wireSupp, F2LinearCircuit.wireVec, F2LinearCircuit.evalWire_zero]

/-- Input wire `1 + i` has singleton support `{i}`. -/
theorem wireSupp_input (C : F2LinearCircuit) (i : Fin C.varCount) :
    wireSupp C (1 + i.val) = {i} := by
  ext j
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    F2LinearCircuit.wireVec, F2LinearCircuit.evalWire_input]
  constructor
  · intro h
    by_contra hne
    have h0 : (if i = j then (1 : ZMod 2) else 0) = 0 := by simp [Ne.symm hne]
    rw [h0] at h
    exact zero_ne_one h
  · intro h
    subst h
    simp

/-- Characteristic vector of gate `j` equals the `𝔽₂` sum of its two children's vectors. -/
theorem wireVec_gate {C : F2LinearCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) (i : Fin C.varCount) :
    C.wireVec (1 + C.varCount + j) i =
      C.wireVec (C.gates[j]'hj).lhs i + C.wireVec (C.gates[j]'hj).rhs i :=
  C.evalWire_gate hwf (fun k => if k = i then 1 else 0) hj

/-- Local cancellation-free predicate on `F2LinearCircuit`: every `⊕` gate combines two wires
with disjoint input-variable supports. -/
def IsCancellationFree (C : F2LinearCircuit) : Prop :=
  ∀ (j : Nat) (hj : j < C.gates.length),
    Disjoint (wireSupp C (C.gates[j]'hj).lhs) (wireSupp C (C.gates[j]'hj).rhs)

/-- Single directed wire step `u → v` from a child `u` to a gate wire `v` in `C`. -/
def GateStep (C : F2LinearCircuit) (u v : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < C.gates.length),
    v = 1 + C.varCount + j ∧ (u = (C.gates[j]'hj).lhs ∨ u = (C.gates[j]'hj).rhs)

/-- Directed reachability `u ⇝ v` in the circuit DAG of `C`. -/
def Reaches (C : F2LinearCircuit) (u v : Nat) : Prop :=
  Relation.ReflTransGen (GateStep C) u v

/-- Boyar–Find (`§2`) ancestor-monotonicity definition of cancellation-freeness: whenever wire `v`
is an ancestor of wire `u` (`Reaches C u v`), `supp(u) ⊆ supp(v)`. -/
def AncestorMonotone (C : F2LinearCircuit) : Prop :=
  ∀ u v : Nat, Reaches C u v → wireSupp C u ⊆ wireSupp C v

/-- In a cancellation-free `F2LinearCircuit`, the support of gate `j` is the exact union of its
two children's supports. -/
theorem wireSupp_gate_of_cf {C : F2LinearCircuit} (hwf : C.WellFormed)
    (hcf : IsCancellationFree C) {j : Nat} (hj : j < C.gates.length) :
    wireSupp C (1 + C.varCount + j) =
      wireSupp C (C.gates[j]'hj).lhs ∪ wireSupp C (C.gates[j]'hj).rhs := by
  have hdisj := hcf j hj
  ext i
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [wireVec_gate hwf hj i]
  have hnotboth : ¬ (C.wireVec (C.gates[j]'hj).lhs i = 1 ∧ C.wireVec (C.gates[j]'hj).rhs i = 1) := by
    rintro ⟨hl, hr⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  rcases zmod2_eq_zero_or_one (C.wireVec (C.gates[j]'hj).lhs i) with hl | hl <;>
    rcases zmod2_eq_zero_or_one (C.wireVec (C.gates[j]'hj).rhs i) with hr | hr
  · simp [hl, hr]
  · simp [hl, hr]
  · simp [hl, hr]
  · exact absurd ⟨hl, hr⟩ hnotboth

/-- **Equivalence of Local Disjointness and BF13 Ancestor Monotonicity (`§2`):**
A well-formed `F2LinearCircuit` has disjoint child supports at every gate iff every directed
ancestor wire has superset support. -/
theorem bf13_isCancellationFree_iff_ancestorMonotone {C : F2LinearCircuit} (hwf : C.WellFormed) :
    IsCancellationFree C ↔ AncestorMonotone C := by
  constructor
  · intro hcf u v hreach
    induction hreach with
    | refl => exact Finset.Subset.refl _
    | tail _ hstep ih =>
        rcases hstep with ⟨j, hj, rfl, rfl | rfl⟩
        · rw [wireSupp_gate_of_cf hwf hcf hj]
          exact ih.trans Finset.subset_union_left
        · rw [wireSupp_gate_of_cf hwf hcf hj]
          exact ih.trans Finset.subset_union_right
  · intro hmono j hj
    rw [Finset.disjoint_left]
    intro i hl hr
    have hstepL : Reaches C (C.gates[j]'hj).lhs (1 + C.varCount + j) :=
      Relation.ReflTransGen.single ⟨j, hj, rfl, Or.inl rfl⟩
    have hin : i ∈ wireSupp C (1 + C.varCount + j) := hmono _ _ hstepL hl
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr hin
    rw [wireVec_gate hwf hj i, hl, hr] at hin
    exact absurd hin (by decide)

/-! ## Section 2: Monotone `OR` Circuits (Fan-in 2 & Depth-`d`) & Proposition 1 -/

/-- Multi-output monotone fan-in-2 `OR` circuit: wire `0` is constant `false`, wires
`1 .. varCount` are inputs `x_0 .. x_{varCount-1}`, and wire `1 + varCount + j` computes
`lhs || rhs`. -/
structure BF13ORCircuit where
  -- Number of input variables `n`.
  varCount : Nat
  -- Number of output coordinates `m`.
  outCount : Nat
  -- Topologically ordered binary `OR` gates.
  gates : List F2LinGate
  -- Output wire index for each output coordinate `o : Fin outCount`.
  outputs : Fin outCount → Nat

/-- Gate count of a `BF13ORCircuit`. -/
def BF13ORCircuit.size (C : BF13ORCircuit) : Nat := C.gates.length

/-- Topological well-formedness of a `BF13ORCircuit`. -/
def BF13ORCircuit.WellFormed (C : BF13ORCircuit) : Prop :=
  (∀ o : Fin C.outCount, C.outputs o < 1 + C.varCount + C.gates.length) ∧
  ∀ (j : Nat) (hj : j < C.gates.length),
    (C.gates[j]'hj).lhs < 1 + C.varCount + j ∧
    (C.gates[j]'hj).rhs < 1 + C.varCount + j

/-- Lookup wire `w` in a Boolean wire table, defaulting to `false` out of bounds. -/
def lookupBool (vals : List Bool) (w : Nat) : Bool := (vals[w]?).getD false

/-- Initial Boolean wire table `[false, x 0, ..., x (n - 1)]`. -/
def initORVals {n : Nat} (x : Fin n → Bool) : List Bool :=
  false :: (List.finRange n).map x

/-- Length of `initORVals x` is `1 + n`. -/
@[simp] theorem initORVals_length {n : Nat} (x : Fin n → Bool) :
    (initORVals x).length = 1 + n := by
  simp [initORVals, Nat.add_comm]

/-- Sequentially evaluate binary `OR` gates onto a Boolean wire table. -/
def evalORGates : List F2LinGate → List Bool → List Bool
  | [], vals => vals
  | g :: gs, vals =>
      evalORGates gs (vals ++ [lookupBool vals g.lhs || lookupBool vals g.rhs])

/-- Length of `evalORGates gs vals`. -/
theorem evalORGates_length (gs : List F2LinGate) (vals : List Bool) :
    (evalORGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalORGates]
  | cons g gs ih =>
      simp only [evalORGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalORGates` composes across list concatenation. -/
theorem evalORGates_append (gs₁ gs₂ : List F2LinGate) (vals : List Bool) :
    evalORGates (gs₁ ++ gs₂) vals = evalORGates gs₂ (evalORGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalORGates, ih]

private theorem lookupBool_append_left {vals ys : List Bool} {k : Nat} (hk : k < vals.length) :
    lookupBool (vals ++ ys) k = lookupBool vals k := by
  simp only [lookupBool, List.getElem?_append_left hk]

private theorem lookupBool_append_singleton_eq {vals : List Bool} {v : Bool} {k : Nat}
    (hk : vals.length = k) :
    lookupBool (vals ++ [v]) k = v := by
  subst hk
  simp only [lookupBool, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem evalORGates_prefix (gs : List F2LinGate) (vals : List Bool) {k : Nat}
    (hk : k < vals.length) :
    lookupBool (evalORGates gs vals) k = lookupBool vals k := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalORGates]
      rw [ih (vals ++ [_]) (by simp; omega)]
      exact lookupBool_append_left hk

/-- Wire value of wire `w` in a `BF13ORCircuit`. -/
def BF13ORCircuit.evalWire (C : BF13ORCircuit) (x : Fin C.varCount → Bool) (w : Nat) : Bool :=
  lookupBool (evalORGates C.gates (initORVals x)) w

/-- Output vector of a `BF13ORCircuit`. -/
def BF13ORCircuit.eval (C : BF13ORCircuit) (x : Fin C.varCount → Bool) : Fin C.outCount → Bool :=
  fun o => C.evalWire x (C.outputs o)

/-- Wire `0` evaluates to `false`. -/
theorem BF13ORCircuit.evalWire_zero (C : BF13ORCircuit) (x : Fin C.varCount → Bool) :
    C.evalWire x 0 = false := by
  dsimp only [BF13ORCircuit.evalWire]
  rw [evalORGates_prefix _ _ (by simp)]
  rfl

/-- Input wire `1 + i` evaluates to `x i`. -/
theorem BF13ORCircuit.evalWire_input (C : BF13ORCircuit) (x : Fin C.varCount → Bool)
    (i : Fin C.varCount) :
    C.evalWire x (1 + i.val) = x i := by
  dsimp only [BF13ORCircuit.evalWire]
  rw [evalORGates_prefix _ _ (by rw [initORVals_length]; omega)]
  dsimp only [lookupBool, initORVals]
  rw [Nat.add_comm 1 i.val]
  simp only [List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [i.isLt] : i.val < (List.finRange C.varCount).length),
    List.getElem_finRange, Option.map_some, Option.getD_some]
  rfl

/-- Gate wire `1 + C.varCount + j` evaluates to the Boolean `OR` of its two children. -/
theorem BF13ORCircuit.evalWire_gate {C : BF13ORCircuit} (hwf : C.WellFormed)
    (x : Fin C.varCount → Bool) {j : Nat} (hj : j < C.gates.length) :
    C.evalWire x (1 + C.varCount + j) =
      (C.evalWire x (C.gates[j]'hj).lhs || C.evalWire x (C.gates[j]'hj).rhs) := by
  let pfx := evalORGates (C.gates.take j) (initORVals x)
  have hpfx_len : pfx.length = 1 + C.varCount + j := by
    dsimp only [pfx]
    rw [evalORGates_length, initORVals_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall : evalORGates C.gates (initORVals x) =
      evalORGates (C.gates.drop (j + 1))
        (pfx ++ [lookupBool pfx (C.gates[j]'hj).lhs || lookupBool pfx (C.gates[j]'hj).rhs]) := by
    conv_lhs => rw [hsp]
    rw [evalORGates_append, evalORGates_append]
    rfl
  have hwf_j := hwf.2 j hj
  have hpre : ∀ w < 1 + C.varCount + j, C.evalWire x w = lookupBool pfx w := by
    intro w hw
    dsimp only [BF13ORCircuit.evalWire]
    rw [hall, evalORGates_prefix _ _ (by simp [hpfx_len]; omega),
      lookupBool_append_left (hpfx_len.symm ▸ hw)]
  rw [hpre _ hwf_j.1, hpre _ hwf_j.2]
  dsimp only [BF13ORCircuit.evalWire]
  rw [hall, evalORGates_prefix _ _ (by simp [hpfx_len]),
    lookupBool_append_singleton_eq hpfx_len]

/-- Input-variable support of wire `w` in a `BF13ORCircuit`. -/
def BF13ORCircuit.wireSupp (C : BF13ORCircuit) (w : Nat) : Finset (Fin C.varCount) :=
  Finset.univ.filter fun i => C.evalWire (fun k => decide (k = i)) w = true

/-- Wire `0` has empty support in a `BF13ORCircuit`. -/
theorem BF13ORCircuit.wireSupp_zero (C : BF13ORCircuit) : C.wireSupp 0 = ∅ := by
  ext i; simp [BF13ORCircuit.wireSupp, BF13ORCircuit.evalWire_zero]

/-- Input wire `1 + i` has singleton support `{i}` in a `BF13ORCircuit`. -/
theorem BF13ORCircuit.wireSupp_input (C : BF13ORCircuit) (i : Fin C.varCount) :
    C.wireSupp (1 + i.val) = {i} := by
  ext j; simp [BF13ORCircuit.wireSupp, BF13ORCircuit.evalWire_input, eq_comm]

/-- Gate wire support in a `BF13ORCircuit` equals the union of its children's supports. -/
theorem BF13ORCircuit.wireSupp_gate {C : BF13ORCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    C.wireSupp (1 + C.varCount + j) =
      C.wireSupp (C.gates[j]'hj).lhs ∪ C.wireSupp (C.gates[j]'hj).rhs := by
  ext i; simp [BF13ORCircuit.wireSupp, C.evalWire_gate hwf _ hj]

/-- Monotone Boolean evaluation equals existential disjunction over `wireSupp`. -/
theorem BF13ORCircuit.evalWire_eq_true_iff {C : BF13ORCircuit} (hwf : C.WellFormed)
    (x : Fin C.varCount → Bool) :
    ∀ w < 1 + C.varCount + C.gates.length,
      C.evalWire x w = true ↔ ∃ i ∈ C.wireSupp w, x i = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases h0 : w = 0
      · subst h0; simp [BF13ORCircuit.evalWire_zero, BF13ORCircuit.wireSupp_zero]
      · by_cases hin : w < 1 + C.varCount
        · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
          have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
          rw [hw_eq, BF13ORCircuit.evalWire_input, BF13ORCircuit.wireSupp_input]; simp
        · let j : Nat := w - (1 + C.varCount)
          have hj : j < C.gates.length := by omega
          have hw_eq : w = 1 + C.varCount + j := by dsimp only [j]; omega
          rw [hw_eq, C.evalWire_gate hwf x hj, C.wireSupp_gate hwf hj, Bool.or_eq_true]
          have hwf_j := hwf.2 j hj
          rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
          simp only [Finset.mem_union]
          exact ⟨fun h => h.elim (fun ⟨i, hi, hx⟩ => ⟨i, Or.inl hi, hx⟩)
            (fun ⟨i, hi, hx⟩ => ⟨i, Or.inr hi, hx⟩),
            fun ⟨i, hi, hx⟩ => hi.elim (fun h => Or.inl ⟨i, h, hx⟩) (fun h => Or.inr ⟨i, h, hx⟩)⟩

/-- Boolean matrix-vector multiplication over the `(∨, ∧)` Boolean semiring. -/
def boolOrMulVec {m n : Nat} (A : Matrix (Fin m) (Fin n) Bool) (x : Fin n → Bool) :
    Fin m → Bool :=
  fun o => decide (∃ i : Fin n, A o i = true ∧ x i = true)

/-- Boolean matrix product `A ·_{OR} B` over the `(∨, ∧)` Boolean semiring. -/
def boolOrMatMul {m k n : Nat} (A : Matrix (Fin m) (Fin k) Bool)
    (B : Matrix (Fin k) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j => decide (∃ r : Fin k, A i r = true ∧ B r j = true)

/-- `C` computes the Boolean matrix `A : Matrix (Fin m) (Fin n) Bool` over `(∨, ∧)`. -/
def BF13ORCircuit.ComputesBoolMatrix {m n : Nat} (C : BF13ORCircuit)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∃ (hvc : C.varCount = n) (hoc : C.outCount = m),
    ∀ (x : Fin n → Bool) (o : Fin m),
      C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ =
        boolOrMulVec A x o

/-- `C` computes the `𝔽₂` matrix `M` interpreted over `(∨, ∧)`. -/
def BF13ORCircuit.ComputesZ2Matrix {m n : Nat} (C : BF13ORCircuit)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  C.ComputesBoolMatrix (z2MatToBool M)

/-- A well-formed `BF13ORCircuit` computes `A` iff output wire supports match the rows of `A`. -/
theorem BF13ORCircuit.computesBoolMatrix_iff_wireSupp {m n : Nat} {C : BF13ORCircuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hoc : C.outCount = m)
    (A : Matrix (Fin m) (Fin n) Bool) :
    (∀ (x : Fin n → Bool) (o : Fin m),
      C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ =
        boolOrMulVec A x o) ↔
    (∀ (o : Fin m) (i : Fin n),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        C.wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ A o i = true) := by
  constructor
  · intro hcomp o i
    have h := hcomp (fun k => decide (k = i)) o
    have heq : (fun k : Fin C.varCount => decide ((⟨k.val, hvc ▸ k.isLt⟩ : Fin n) = i)) =
        (fun k : Fin C.varCount => decide (k = ⟨i.val, hvc.symm ▸ i.isLt⟩)) := by
      funext k; simp [Fin.ext_iff]
    dsimp only [BF13ORCircuit.eval, boolOrMulVec] at h
    rw [heq] at h
    have hiff : C.evalWire (fun k => decide (k = ⟨i.val, hvc.symm ▸ i.isLt⟩))
        (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) = true ↔ A o i = true := by rw [h]; simp
    simpa [BF13ORCircuit.wireSupp] using hiff
  · intro hsupp x o
    apply Bool.eq_iff_iff.mpr
    dsimp only [BF13ORCircuit.eval, boolOrMulVec]
    rw [C.evalWire_eq_true_iff hwf _ _ (hwf.1 _), decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hx⟩
      let i : Fin n := ⟨k.val, hvc ▸ k.isLt⟩
      have hk' : (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) = k := by ext; rfl
      exact ⟨i, (hsupp o i).mp (hk'.symm ▸ hk), hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i.val, hvc.symm ▸ i.isLt⟩, (hsupp o i).mpr hi, hx⟩

/-- Reinterpret an `F2LinearCircuit` directly as a `BF13ORCircuit` with identical gate list. -/
def toORCircuit (C : F2LinearCircuit) : BF13ORCircuit where
  varCount := C.varCount
  outCount := C.outCount
  gates := C.gates
  outputs := C.outputs

/-- **BF13 Proposition 1 (`C_∨(A) ≤ C_{CF}(A)`):**
Every well-formed cancellation-free `F2LinearCircuit` `C` computing `M` yields a well-formed
`BF13ORCircuit` (`toORCircuit C`) of identical size computing `M` over `(∨, ∧)`. -/
theorem bf13_prop1_or_le_cf {m n : Nat} {C : F2LinearCircuit} (hwf : C.WellFormed)
    (hcf : IsCancellationFree C) {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hcomp : C.ComputesMatrix M) :
    (toORCircuit C).WellFormed ∧
    (toORCircuit C).size = C.size ∧
    (toORCircuit C).ComputesZ2Matrix M := by
  have hwfOR : (toORCircuit C).WellFormed := hwf
  have hsupp_eq : ∀ w < 1 + C.varCount + C.gates.length,
      ∀ i : Fin C.varCount, i ∈ (toORCircuit C).wireSupp w ↔ i ∈ wireSupp C w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw i
        by_cases h0 : w = 0
        · subst h0
          rw [BF13ORCircuit.wireSupp_zero, wireSupp_zero]
          rfl
        · by_cases hin : w < 1 + C.varCount
          · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
            have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
            rw [hw_eq]
            change i ∈ (toORCircuit C).wireSupp (1 + i₀.val) ↔ i ∈ wireSupp C (1 + i₀.val)
            rw [BF13ORCircuit.wireSupp_input (toORCircuit C) i₀, wireSupp_input]
            rfl
          · let j : Nat := w - (1 + C.varCount)
            have hj : j < C.gates.length := by omega
            have hw_eq : w = 1 + C.varCount + j := by dsimp only [j]; omega
            rw [hw_eq]
            have h1 := (toORCircuit C).wireSupp_gate hwfOR hj
            have h2 := wireSupp_gate_of_cf hwf hcf hj
            have hwf_j := hwf.2 j hj
            have h1' : (toORCircuit C).wireSupp (1 + C.varCount + j) =
                (toORCircuit C).wireSupp (C.gates[j]'hj).lhs ∪
                (toORCircuit C).wireSupp (C.gates[j]'hj).rhs := h1
            rw [h1', h2]
            exact Finset.mem_union.trans
              ((or_congr (ih (C.gates[j]'hj).lhs (by omega) (by omega) i)
                (ih (C.gates[j]'hj).rhs (by omega) (by omega) i)).trans Finset.mem_union.symm)
  refine ⟨hwfOR, rfl, ?_⟩
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  refine ⟨hvc, hoc, ?_⟩
  rw [(toORCircuit C).computesBoolMatrix_iff_wireSupp hwfOR hvc hoc (z2MatToBool M)]
  intro o i
  change (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
    (toORCircuit C).wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ _
  rw [hsupp_eq _ (hwf.1 _)]
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, z2MatToBool, Matrix.of_apply,
    z2ToBool_eq_true_iff]
  have he := hceval (fun k => if k = i then 1 else 0) o
  have hdot : M.mulVec (fun k => if k = i then 1 else 0) o = M o i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hdot] at he
  have hin_eq : (fun k : Fin C.varCount => if (⟨k.val, hvc ▸ k.isLt⟩ : Fin n) = i then (1 : ZMod 2)
      else 0) = (fun k : Fin C.varCount => if k = ⟨i.val, hvc.symm ▸ i.isLt⟩ then 1 else 0) := by
    funext k; simp [Fin.ext_iff]
  dsimp only [F2LinearCircuit.eval] at he
  rw [hin_eq] at he
  exact ⟨fun h => by rw [← he]; exact h, fun h => by rw [← he] at h; exact h⟩

/-- Wire remapping helper for sequential circuit composition. -/
private def compRemap (v₁ g₁ v₂ : Nat) (outs₁ : Fin v₂ → Nat) (w : Nat) : Nat :=
  if h0 : w = 0 then 0
  else if hw : w < 1 + v₂ then outs₁ ⟨w - 1, by omega⟩
  else 1 + v₁ + g₁ + (w - (1 + v₂))

private theorem compRemap_lt {v₁ g₁ v₂ : Nat} {outs₁ : Fin v₂ → Nat}
    (houts : ∀ i : Fin v₂, outs₁ i < 1 + v₁ + g₁) {w k : Nat} (hw : w < 1 + v₂ + k) :
    compRemap v₁ g₁ v₂ outs₁ w < 1 + v₁ + (g₁ + k) := by
  dsimp only [compRemap]
  split_ifs with h0 hin
  · omega
  · have := houts ⟨w - 1, by omega⟩; omega
  · omega

/-- Sequential composition of two `F2LinearCircuit`s (`C₁` followed by `C₂`). -/
def compF2Linear (C₁ C₂ : F2LinearCircuit) (hmid : C₂.varCount = C₁.outCount) :
    F2LinearCircuit :=
  let f := compRemap C₁.varCount C₁.gates.length C₂.varCount
    (fun i => C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩)
  { varCount := C₁.varCount
    outCount := C₂.outCount
    gates := C₁.gates ++ C₂.gates.map fun g => ⟨f g.lhs, f g.rhs⟩
    outputs := fun o => f (C₂.outputs o) }

/-- Composition of two `F2LinearCircuit`s computing `M₁` (`k × n`) and `M₂` (`m × k`) computes
`M₂ * M₁` (`m × n`) over `𝔽₂` with size `C₁.size + C₂.size`. -/
theorem compF2Linear_computesMatrix {m k n : Nat} {C₁ C₂ : F2LinearCircuit}
    (hwf₁ : C₁.WellFormed) (hwf₂ : C₂.WellFormed)
    {M₁ : Matrix (Fin k) (Fin n) (ZMod 2)} {M₂ : Matrix (Fin m) (Fin k) (ZMod 2)}
    (h1 : C₁.ComputesMatrix M₁) (h2 : C₂.ComputesMatrix M₂) :
    ∃ C : F2LinearCircuit, C.WellFormed ∧ C.size = C₁.size + C₂.size ∧
      C.ComputesMatrix (M₂ * M₁) := by
  rcases h1 with ⟨hvc₁, hoc₁, he₁⟩
  rcases h2 with ⟨hvc₂, hoc₂, he₂⟩
  have hmid : C₂.varCount = C₁.outCount := by omega
  let C := compF2Linear C₁ C₂ hmid
  let f := compRemap C₁.varCount C₁.gates.length C₂.varCount
    (fun i => C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩)
  have houts₁ : ∀ i : Fin C₂.varCount, C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩ < 1 + C₁.varCount + C₁.gates.length :=
    fun i => hwf₁.1 _
  have hwfC : C.WellFormed := by
    constructor
    · intro o
      dsimp only [C, compF2Linear]
      rw [List.length_append, List.length_map]
      exact compRemap_lt houts₁ (hwf₂.1 o)
    · intro j hj
      dsimp only [C, compF2Linear] at hj ⊢
      by_cases hlt : j < C₁.gates.length
      · rw [List.getElem_append_left hlt]; exact hwf₁.2 j hlt
      · have hj₂ : j - C₁.gates.length < C₂.gates.length := by
          rw [List.length_append, List.length_map] at hj; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map]
        have h2j := hwf₂.2 (j - C₁.gates.length) hj₂
        have heq : 1 + C₁.varCount + (C₁.gates.length + (j - C₁.gates.length)) =
            1 + C₁.varCount + j := by omega
        exact ⟨heq ▸ compRemap_lt houts₁ h2j.1, heq ▸ compRemap_lt houts₁ h2j.2⟩
  refine ⟨C, hwfC, by simp [C, compF2Linear, F2LinearCircuit.size], hvc₁, hoc₂, ?_⟩
  intro x o
  let x' : Fin C₁.varCount → ZMod 2 := fun i => x ⟨i.val, hvc₁ ▸ i.isLt⟩
  have hp1 : ∀ w < 1 + C₁.varCount + C₁.gates.length, C.evalWire x' w = C₁.evalWire x' w := by
    intro w hw
    dsimp only [F2LinearCircuit.evalWire, C, compF2Linear]
    rw [evalLinGates_append, evalLinGates_prefix _ _ (by rw [evalLinGates_length, initLinVals_length]; omega)]
  have hp2 : ∀ w < 1 + C₂.varCount + C₂.gates.length,
      C.evalWire x' (f w) = C₂.evalWire (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw
        by_cases h0 : w = 0
        · subst h0
          have hf0 : f 0 = 0 := by simp [f, compRemap]
          rw [hf0]
          have hcz := F2LinearCircuit.evalWire_zero C x'
          rw [hcz, C₂.evalWire_zero]
        · by_cases hin : w < 1 + C₂.varCount
          · have hfw : f w = C₁.outputs ⟨w - 1, hmid ▸ (by omega)⟩ := by
              dsimp only [f, compRemap]; simp [h0, hin]
            rw [hfw, hp1 _ (hwf₁.1 _)]
            let i₀ : Fin C₂.varCount := ⟨w - 1, by omega⟩
            have hw' : w = 1 + i₀.val := by dsimp only [i₀]; omega
            have hi := C₂.evalWire_input (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) i₀
            rw [← hw'] at hi; rw [hi]; rfl
          · let r : Nat := w - (1 + C₂.varCount)
            have hr : r < C₂.gates.length := by omega
            have hfw : f w = 1 + C.varCount + (C₁.gates.length + r) := by
              dsimp only [f, compRemap, C, compF2Linear]; simp [h0, hin, r]; omega
            have hjr : C₁.gates.length + r < C.gates.length := by
              simp [C, compF2Linear]; omega
            rw [hfw, F2LinearCircuit.evalWire_gate hwfC x' hjr]
            have hg : C.gates[C₁.gates.length + r]'hjr =
                ⟨f (C₂.gates[r]'hr).lhs, f (C₂.gates[r]'hr).rhs⟩ := by
              simp [C, compF2Linear, f]
            rw [hg]
            have hwf_r := hwf₂.2 r hr
            have hw' : w = 1 + C₂.varCount + r := by dsimp only [r]; omega
            have hg2 := C₂.evalWire_gate hwf₂ (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) hr
            rw [← hw'] at hg2
            rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), hg2]
  change C.evalWire x' (f (C₂.outputs ⟨o.val, hoc₂.symm ▸ o.isLt⟩)) = _
  rw [hp2 _ (hwf₂.1 _)]
  have hinner : (fun i : Fin C₂.varCount => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) =
      (fun i : Fin C₂.varCount => M₁.mulVec x ⟨i.val, hvc₂ ▸ i.isLt⟩) := by
    funext i; exact he₁ x ⟨i.val, hvc₂ ▸ i.isLt⟩
  rw [hinner]
  have h2o := he₂ (M₁.mulVec x) o
  dsimp only [F2LinearCircuit.eval] at h2o
  rw [h2o, Matrix.mulVec_mulVec]

/-- Sequential composition of two `BF13ORCircuit`s (`C₁` followed by `C₂`). -/
def BF13ORCircuit.comp (C₁ C₂ : BF13ORCircuit) (hmid : C₂.varCount = C₁.outCount) :
    BF13ORCircuit :=
  let f := compRemap C₁.varCount C₁.gates.length C₂.varCount
    (fun i => C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩)
  { varCount := C₁.varCount
    outCount := C₂.outCount
    gates := C₁.gates ++ C₂.gates.map fun g => ⟨f g.lhs, f g.rhs⟩
    outputs := fun o => f (C₂.outputs o) }

/-- Composition of two `BF13ORCircuit`s computing `B` (`k × n`) and `A` (`m × k`) computes
`boolOrMatMul A B` (`m × n`) with size `C₁.size + C₂.size`. -/
theorem BF13ORCircuit.comp_computesBoolMatrix {m k n : Nat} {C₁ C₂ : BF13ORCircuit}
    (hwf₁ : C₁.WellFormed) (hwf₂ : C₂.WellFormed)
    {B : Matrix (Fin k) (Fin n) Bool} {A : Matrix (Fin m) (Fin k) Bool}
    (h1 : C₁.ComputesBoolMatrix B) (h2 : C₂.ComputesBoolMatrix A) :
    ∃ C : BF13ORCircuit, C.WellFormed ∧ C.size = C₁.size + C₂.size ∧
      C.ComputesBoolMatrix (boolOrMatMul A B) := by
  rcases h1 with ⟨hvc₁, hoc₁, he₁⟩
  rcases h2 with ⟨hvc₂, hoc₂, he₂⟩
  have hmid : C₂.varCount = C₁.outCount := by omega
  let C := C₁.comp C₂ hmid
  let f := compRemap C₁.varCount C₁.gates.length C₂.varCount
    (fun i => C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩)
  have houts₁ : ∀ i : Fin C₂.varCount, C₁.outputs ⟨i.val, hmid ▸ i.isLt⟩ < 1 + C₁.varCount + C₁.gates.length :=
    fun i => hwf₁.1 _
  have hwfC : C.WellFormed := by
    constructor
    · intro o
      dsimp only [C, BF13ORCircuit.comp]
      rw [List.length_append, List.length_map]
      exact compRemap_lt houts₁ (hwf₂.1 o)
    · intro j hj
      dsimp only [C, BF13ORCircuit.comp] at hj ⊢
      by_cases hlt : j < C₁.gates.length
      · rw [List.getElem_append_left hlt]; exact hwf₁.2 j hlt
      · have hj₂ : j - C₁.gates.length < C₂.gates.length := by
          rw [List.length_append, List.length_map] at hj; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map]
        have h2j := hwf₂.2 (j - C₁.gates.length) hj₂
        have heq : 1 + C₁.varCount + (C₁.gates.length + (j - C₁.gates.length)) =
            1 + C₁.varCount + j := by omega
        exact ⟨heq ▸ compRemap_lt houts₁ h2j.1, heq ▸ compRemap_lt houts₁ h2j.2⟩
  refine ⟨C, hwfC, by simp [C, BF13ORCircuit.comp, BF13ORCircuit.size], hvc₁, hoc₂, ?_⟩
  intro x o
  let x' : Fin C₁.varCount → Bool := fun i => x ⟨i.val, hvc₁ ▸ i.isLt⟩
  have hp1 : ∀ w < 1 + C₁.varCount + C₁.gates.length, C.evalWire x' w = C₁.evalWire x' w := by
    intro w hw
    dsimp only [BF13ORCircuit.evalWire, C, BF13ORCircuit.comp]
    rw [evalORGates_append, evalORGates_prefix _ _ (by rw [evalORGates_length, initORVals_length]; omega)]
  have hp2 : ∀ w < 1 + C₂.varCount + C₂.gates.length,
      C.evalWire x' (f w) = C₂.evalWire (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw
        by_cases h0 : w = 0
        · subst h0
          have hf0 : f 0 = 0 := by simp [f, compRemap]
          rw [hf0]
          have hcz := BF13ORCircuit.evalWire_zero C x'
          rw [hcz, C₂.evalWire_zero]
        · by_cases hin : w < 1 + C₂.varCount
          · have hfw : f w = C₁.outputs ⟨w - 1, hmid ▸ (by omega)⟩ := by
              dsimp only [f, compRemap]; simp [h0, hin]
            rw [hfw, hp1 _ (hwf₁.1 _)]
            let i₀ : Fin C₂.varCount := ⟨w - 1, by omega⟩
            have hw' : w = 1 + i₀.val := by dsimp only [i₀]; omega
            have hi := C₂.evalWire_input (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) i₀
            rw [← hw'] at hi; rw [hi]; rfl
          · let r : Nat := w - (1 + C₂.varCount)
            have hr : r < C₂.gates.length := by omega
            have hfw : f w = 1 + C.varCount + (C₁.gates.length + r) := by
              dsimp only [f, compRemap, C, BF13ORCircuit.comp]; simp [h0, hin, r]; omega
            have hjr : C₁.gates.length + r < C.gates.length := by
              simp [C, BF13ORCircuit.comp]; omega
            rw [hfw, BF13ORCircuit.evalWire_gate hwfC x' hjr]
            have hg : C.gates[C₁.gates.length + r]'hjr =
                ⟨f (C₂.gates[r]'hr).lhs, f (C₂.gates[r]'hr).rhs⟩ := by
              simp [C, BF13ORCircuit.comp, f]
            rw [hg]
            have hwf_r := hwf₂.2 r hr
            have hw' : w = 1 + C₂.varCount + r := by dsimp only [r]; omega
            have hg2 := C₂.evalWire_gate hwf₂ (fun i => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) hr
            rw [← hw'] at hg2
            rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), hg2]
  change C.evalWire x' (f (C₂.outputs ⟨o.val, hoc₂.symm ▸ o.isLt⟩)) = _
  rw [hp2 _ (hwf₂.1 _)]
  have hinner : (fun i : Fin C₂.varCount => C₁.eval x' ⟨i.val, hmid ▸ i.isLt⟩) =
      (fun i : Fin C₂.varCount => boolOrMulVec B x ⟨i.val, hvc₂ ▸ i.isLt⟩) := by
    funext i; exact he₁ x ⟨i.val, hvc₂ ▸ i.isLt⟩
  rw [hinner]
  have h2o := he₂ (boolOrMulVec B x) o
  dsimp only [BF13ORCircuit.eval] at h2o
  rw [h2o]
  suffices h : (boolOrMulVec A (boolOrMulVec B x) o = true) ↔
      (boolOrMulVec (boolOrMatMul A B) x o = true) by
    cases h1 : boolOrMulVec A (boolOrMulVec B x) o <;>
      cases h2 : boolOrMulVec (boolOrMatMul A B) x o <;> simp_all
  unfold boolOrMulVec boolOrMatMul
  simp only [Matrix.of_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨r, har, j, hbj, hxj⟩; exact ⟨j, ⟨r, har, hbj⟩, hxj⟩
  · rintro ⟨j, ⟨r, har, hbj⟩, hxj⟩; exact ⟨r, har, j, hbj, hxj⟩

/-- Unbounded-fan-in directed acyclic monotone `OR` circuit on `N` topologically ordered vertices
with `n` inputs and `m` outputs, matching `GKPV12.XORCircuit`'s DAG layout. -/
structure DepthORCircuit (n m N : Nat) where
  -- Directed wire adjacency matrix on `Fin N`.
  edge : Fin N → Fin N → Bool
  -- Strict topological ordering ensuring acyclicity.
  dag : ∀ u v : Fin N, edge u v = true → u.val < v.val
  -- Injection selecting the `n` input vertices.
  inputs : Fin n ↪ Fin N
  -- Injection selecting the `m` output vertices.
  outputs : Fin m ↪ Fin N
  -- Input vertices have indegree `0`.
  inputs_indeg_zero : ∀ (i : Fin n) (u : Fin N), edge u (inputs i) = false
  -- Output vertices have outdegree `0`.
  outputs_outdeg_zero : ∀ (o : Fin m) (v : Fin N), edge (outputs o) v = false
  -- Input and output vertices are disjoint.
  inputs_outputs_disjoint : ∀ (i : Fin n) (o : Fin m), inputs i ≠ outputs o

/-- Total number of directed wires in a `DepthORCircuit`. -/
def DepthORCircuit.wireCount {n m N : Nat} (C : DepthORCircuit n m N) : Nat :=
  (Finset.univ.filter fun p : Fin N × Fin N => C.edge p.1 p.2 = true).card

/-- Depth bound `d` on a `DepthORCircuit`. -/
def DepthORCircuit.HasDepth {n m N : Nat} (C : DepthORCircuit n m N) (d : Nat) : Prop :=
  ∃ L : Fin N → Nat, (∀ u v : Fin N, C.edge u v = true → L u < L v) ∧ ∀ v : Fin N, L v ≤ d

/-- Directed reachability in a `DepthORCircuit`. -/
def DepthORCircuit.Reaches {n m N : Nat} (C : DepthORCircuit n m N) (u v : Fin N) : Prop :=
  Relation.ReflTransGen (fun a b => C.edge a b = true) u v

/-- Boolean evaluation of vertex `v` in a `DepthORCircuit`. -/
noncomputable def DepthORCircuit.evalVal {n m N : Nat} (C : DepthORCircuit n m N)
    (x : Fin n → Bool) (v : Fin N) : Bool :=
  if h : ∃ i : Fin n, C.inputs i = v then
    x (Classical.choose h)
  else
    decide (∃ u : { u : Fin N // C.edge u v = true }, C.evalVal x u.1 = true)
termination_by v.val
decreasing_by all_goals first | exact C.dag u.1 v u.2 | exact C.dag a.1 v a.2

/-- On an input vertex `C.inputs i`, `DepthORCircuit.evalVal` returns `x i`. -/
theorem DepthORCircuit.evalVal_input {n m N : Nat} (C : DepthORCircuit n m N)
    (x : Fin n → Bool) (i : Fin n) :
    C.evalVal x (C.inputs i) = x i := by
  rw [DepthORCircuit.evalVal]
  have hex : ∃ j : Fin n, C.inputs j = C.inputs i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [C.inputs.injective (Classical.choose_spec hex)]

/-- On a non-input vertex `v`, `DepthORCircuit.evalVal` computes the `OR` of incoming vertices. -/
theorem DepthORCircuit.evalVal_nonInput {n m N : Nat} (C : DepthORCircuit n m N)
    (x : Fin n → Bool) {v : Fin N} (hv : ∀ i : Fin n, C.inputs i ≠ v) :
    C.evalVal x v = decide (∃ u : Fin N, C.edge u v = true ∧ C.evalVal x u = true) := by
  rw [DepthORCircuit.evalVal]
  have hno : ¬ ∃ i : Fin n, C.inputs i = v := by rintro ⟨i, hi⟩; exact hv i hi
  simp only [hno, ↓reduceDIte]
  apply Bool.eq_iff_iff.mpr; simp [Subtype.exists]

/-- Output evaluation of a `DepthORCircuit`. -/
noncomputable def DepthORCircuit.eval {n m N : Nat} (C : DepthORCircuit n m N)
    (x : Fin n → Bool) : Fin m → Bool :=
  fun o => C.evalVal x (C.outputs o)

/-- `DepthORCircuit` computes Boolean matrix `A`. -/
def DepthORCircuit.ComputesBoolMatrix {n m N : Nat} (C : DepthORCircuit n m N)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ (x : Fin n → Bool) (o : Fin m), C.eval x o = boolOrMulVec A x o

private theorem depthOR_reaches_input_eq {n m N : Nat} (C : DepthORCircuit n m N)
    {u : Fin N} {i : Fin n} (h : C.Reaches u (C.inputs i)) : u = C.inputs i := by
  generalize hv : C.inputs i = v at h
  cases h with
  | refl => rfl
  | tail _ he =>
      subst hv
      rw [C.inputs_indeg_zero i _] at he
      exact absurd he (by decide)

/-- Input-reachability equivalence for `DepthORCircuit.evalVal`. -/
theorem DepthORCircuit.evalVal_eq_true_iff_reaches {n m N : Nat} (C : DepthORCircuit n m N)
    (x : Fin n → Bool) (v : Fin N) :
    C.evalVal x v = true ↔ ∃ i : Fin n, C.Reaches (C.inputs i) v ∧ x i = true := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hex : ∃ i : Fin n, C.inputs i = v
      · rcases hex with ⟨i, rfl⟩
        rw [C.evalVal_input]
        constructor
        · intro hx; exact ⟨i, Relation.ReflTransGen.refl, hx⟩
        · rintro ⟨j, hreach, hxj⟩
          have hji := C.inputs.injective (depthOR_reaches_input_eq C hreach)
          subst hji; exact hxj
      · have hno : ∀ i : Fin n, C.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
        rw [C.evalVal_nonInput x hno, decide_eq_true_eq]
        constructor
        · rintro ⟨u, huv, hu⟩
          have hlt : u.val < k := hv ▸ C.dag u v huv
          rcases (ih u.val hlt u rfl).mp hu with ⟨i, hiu, hxi⟩
          exact ⟨i, Relation.ReflTransGen.tail hiu huv, hxi⟩
        · rintro ⟨i, hreach, hxi⟩
          cases hreach with
          | refl => exact absurd rfl (hno i)
          | @tail u _ hiu huv =>
              have hlt : u.val < k := hv ▸ C.dag u v huv
              exact ⟨u, huv, (ih u.val hlt u rfl).mpr ⟨i, hiu, hxi⟩⟩

/-- Convert an unbounded-fan-in `GKPV12.XORCircuit` directly into a `DepthORCircuit`. -/
def xorCircuitToDepthOR {n m N : Nat} (C : XORCircuit n m N) : DepthORCircuit n m N where
  edge := C.edge
  dag := C.dag
  inputs := C.inputs
  outputs := C.outputs
  inputs_indeg_zero := C.inputs_indeg_zero
  outputs_outdeg_zero := C.outputs_outdeg_zero
  inputs_outputs_disjoint := C.inputs_outputs_disjoint

/-- Input support of vertex `v` in an unbounded-fan-in `XORCircuit`. -/
noncomputable def xorVertexSupp {n m N : Nat} (C : XORCircuit n m N) (v : Fin N) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => C.evalValZ2 (fun k => if k = i then 1 else 0) v = 1

/-- Cancellation-free predicate on an unbounded-fan-in `XORCircuit`. -/
def XORCircuitIsCancellationFree {n m N : Nat} (C : XORCircuit n m N) : Prop :=
  ∀ (v u₁ u₂ : Fin N),
    C.edge u₁ v = true → C.edge u₂ v = true → u₁ ≠ u₂ →
      Disjoint (xorVertexSupp C u₁) (xorVertexSupp C u₂)

/-- **Bounded-Depth Proposition 1 (`C_∨^d(A) ≤ C_{CF}^d(A)`):**
Every cancellation-free unbounded-fan-in `XORCircuit` computing `M` yields a `DepthORCircuit`
with identical `wireCount` and `HasDepth d` computing `z2MatToBool M`. -/
theorem bf13_prop1_depth_or_le_cf {n m N d : Nat} (C : XORCircuit n m N)
    (hcf : XORCircuitIsCancellationFree C) (hdepth : C.HasDepth d)
    {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hcomp : ∀ (x : Fin n → ZMod 2) (o : Fin m), C.evalZ2 x o = M.mulVec x o) :
    (xorCircuitToDepthOR C).wireCount = C.wireCount ∧
    (xorCircuitToDepthOR C).HasDepth d ∧
    (xorCircuitToDepthOR C).ComputesBoolMatrix (z2MatToBool M) := by
  classical
  have hsupp_reach : ∀ (v : Fin N) (i : Fin n),
      i ∈ xorVertexSupp C v ↔ (xorCircuitToDepthOR C).Reaches (C.inputs i) v := by
    intro v
    induction hv : v.val using Nat.strong_induction_on generalizing v with
    | h k ih =>
        intro i
        by_cases hex : ∃ j : Fin n, C.inputs j = v
        · rcases hex with ⟨j, rfl⟩
          simp only [xorVertexSupp, Finset.mem_filter, Finset.mem_univ, true_and,
            C.evalValZ2_input]
          constructor
          · intro h1
            have hji : j = i := by
              by_contra hne
              have h0 : (if j = i then (1 : ZMod 2) else 0) = 0 := by simp [hne]
              rw [h0] at h1; exact zero_ne_one h1
            subst hji; exact Relation.ReflTransGen.refl
          · intro hr
            have hji := C.inputs.injective
              (depthOR_reaches_input_eq (xorCircuitToDepthOR C) hr)
            subst hji; simp
        · have hno : ∀ j : Fin n, C.inputs j ≠ v := fun j hj => hex ⟨j, hj⟩
          simp only [xorVertexSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [C.evalValZ2_nonInput _ hno]
          have hdisj : ∀ u₁ u₂ : Fin N, C.edge u₁ v = true → C.edge u₂ v = true →
              C.evalValZ2 (fun r => if r = i then 1 else 0) u₁ = 1 →
              C.evalValZ2 (fun r => if r = i then 1 else 0) u₂ = 1 → u₁ = u₂ := by
            intro u₁ u₂ he1 he2 h1 h2
            by_contra hne
            exact Finset.disjoint_left.mp (hcf v u₁ u₂ he1 he2 hne)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          constructor
          · intro hsum
            have hexu : ∃ u : Fin N, C.edge u v = true ∧
                C.evalValZ2 (fun r => if r = i then 1 else 0) u = 1 := by
              by_contra hnone
              push Not at hnone
              have hz : (∑ u : Fin N, if C.edge u v = true then
                  C.evalValZ2 (fun r => if r = i then 1 else 0) u else 0) = 0 := by
                apply Finset.sum_eq_zero; intro u _
                split_ifs with he
                · rcases zmod2_eq_zero_or_one
                      (C.evalValZ2 (fun r => if r = i then 1 else 0) u) with h0 | h1
                  · exact h0
                  · exact absurd h1 (hnone u he)
                · rfl
              rw [hz] at hsum; exact zero_ne_one hsum
            rcases hexu with ⟨u, huv, hu⟩
            have hlt : u.val < k := hv ▸ C.dag u v huv
            have hiu := (ih u.val hlt u rfl i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            exact Relation.ReflTransGen.tail hiu huv
          · intro hreach
            cases hreach with
            | refl => exact absurd rfl (hno i)
            | @tail u₀ _ hiu₀ hu₀v =>
                have hlt : u₀.val < k := hv ▸ C.dag u₀ v hu₀v
                have hu₀1 : C.evalValZ2 (fun r => if r = i then 1 else 0) u₀ = 1 := by
                  simpa [xorVertexSupp] using (ih u₀.val hlt u₀ rfl i).mpr hiu₀
                rw [Finset.sum_eq_single u₀]
                · simp [show C.edge u₀ v = true from hu₀v, hu₀1]
                · intro u _ hne
                  split_ifs with huv
                  · rcases zmod2_eq_zero_or_one
                        (C.evalValZ2 (fun r => if r = i then 1 else 0) u) with h0 | h1
                    · exact h0
                    · exact absurd (hdisj u u₀ huv hu₀v h1 hu₀1) hne
                  · rfl
                · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
  refine ⟨?_, hdepth, ?_⟩
  · unfold DepthORCircuit.wireCount XORCircuit.wireCount ArbitraryGateCircuit.wireCount
      ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit
      xorCircuitToDepthOR
    rfl
  · intro x o
    apply Bool.eq_iff_iff.mpr
    dsimp only [DepthORCircuit.eval, boolOrMulVec]
    rw [(xorCircuitToDepthOR C).evalVal_eq_true_iff_reaches x _, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hr, hxi⟩
      refine ⟨i, ?_, hxi⟩
      have hmem := (hsupp_reach (C.outputs o) i).mpr hr
      simp only [xorVertexSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hco := hcomp (fun k => if k = i then 1 else 0) o
      have hdot : M.mulVec (fun k => if k = i then 1 else 0) o = M o i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hdot] at hco
      dsimp only [XORCircuit.evalZ2] at hco
      rw [hmem] at hco
      simp [z2MatToBool, z2ToBool_eq_true_iff, hco.symm]
    · rintro ⟨i, hmi, hxi⟩
      refine ⟨i, (hsupp_reach (C.outputs o) i).mp ?_, hxi⟩
      simp only [z2MatToBool, Matrix.of_apply, z2ToBool_eq_true_iff] at hmi
      have hco := hcomp (fun k => if k = i then 1 else 0) o
      have hdot : M.mulVec (fun k => if k = i then 1 else 0) o = M o i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hdot, hmi] at hco
      simpa [xorVertexSupp, XORCircuit.evalZ2] using hco

/-! ## Section 3: Concrete Small Separations (`§2`, Figure 1 & Matrix `B`) -/

/-- The `4 × 4` matrix `A` from Boyar–Find Figure 1 (`§2`), separating general `XOR` circuits
(`C_⊕ = 4`) from `OR` and cancellation-free circuits (`C_∨ = C_{CF} = 5`). -/
def fig1Matrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 0, 1 => 1
    | 1, 0 | 1, 1 | 1, 2 => 1
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 => 1
    | 3, 1 | 3, 2 | 3, 3 => 1
    | _, _ => 0

/-- Optimal `4`-gate general `XOR` circuit (using cancellation at gate 4) for `fig1Matrix`. -/
def fig1XORCircuit : F2LinearCircuit where
  varCount := 4
  outCount := 4
  gates := [⟨1, 2⟩, ⟨5, 3⟩, ⟨6, 4⟩, ⟨7, 1⟩]
  outputs := fun o => 5 + o.val

/-- Optimal `5`-gate cancellation-free `XOR` circuit for `fig1Matrix`. -/
def fig1CFCircuit : F2LinearCircuit where
  varCount := 4
  outCount := 4
  gates := [⟨1, 2⟩, ⟨5, 3⟩, ⟨6, 4⟩, ⟨2, 3⟩, ⟨8, 4⟩]
  outputs := fun o => match o.val with | 0 => 5 | 1 => 6 | 2 => 7 | _ => 9

/-- Exact `OR`-circuit lower bound for `fig1Matrix`: every well-formed `BF13ORCircuit` computing
`fig1Matrix` requires at least `5` gates. -/
theorem bf13_fig1_or_lb {C : BF13ORCircuit} (hwf : C.WellFormed)
    (hcomp : C.ComputesZ2Matrix fig1Matrix) :
    5 ≤ C.size := by
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  have hsupp := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc (z2MatToBool fig1Matrix)).mp hceval
  have hsupp_eq : ∀ (o i : Fin 4),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        C.wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ fig1Matrix o i = 1 := by
    intro o i
    have h := hsupp o i
    simpa only [z2MatToBool, Matrix.of_apply, z2ToBool_eq_true_iff] using h
  have hrow_card : ∀ o : Fin 4, 2 ≤ (C.wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).card := by
    intro o
    have hge : ∀ a b : Fin 4, a ≠ b → fig1Matrix o a = 1 → fig1Matrix o b = 1 →
        2 ≤ (C.wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).card := by
      intro a b hab ha hb
      let a' : Fin C.varCount := ⟨a.val, hvc.symm ▸ a.isLt⟩
      let b' : Fin C.varCount := ⟨b.val, hvc.symm ▸ b.isLt⟩
      have hab' : a' ≠ b' := fun h => hab (Fin.ext (congrArg (fun x : Fin C.varCount => x.val) h))
      have hsub : ({a', b'} : Finset (Fin C.varCount)) ⊆
          C.wireSupp (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hsupp_eq o a).mpr ha
        · exact (hsupp_eq o b).mpr hb
      simpa [Finset.card_pair hab'] using Finset.card_le_card hsub
    fin_cases o
    · exact hge 0 1 (by decide) (by decide) (by decide)
    · exact hge 0 1 (by decide) (by decide) (by decide)
    · exact hge 0 1 (by decide) (by decide) (by decide)
    · exact hge 1 2 (by decide) (by decide) (by decide)
  have hout_ge : ∀ o : Fin 4, 1 + C.varCount ≤ C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ := by
    intro o; by_contra hlt
    have hcard := hrow_card o; have hw := Nat.lt_of_not_le hlt
    by_cases h0 : C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ = 0
    · rw [h0, BF13ORCircuit.wireSupp_zero] at hcard; simp at hcard
    · let i₀ : Fin C.varCount := ⟨C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - 1, by omega⟩
      have heq : C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ = 1 + i₀.val := by dsimp only [i₀]; omega
      rw [heq, BF13ORCircuit.wireSupp_input] at hcard; simp at hcard
  have hout_inj : Function.Injective (fun o : Fin 4 => C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) := by
    intro o₁ o₂ heq
    dsimp only at heq
    have hiff : ∀ i : Fin 4, fig1Matrix o₁ i = 1 ↔ fig1Matrix o₂ i = 1 := by
      intro i
      have h1 := hsupp_eq o₁ i; have h2 := hsupp_eq o₂ i; rw [heq] at h1
      exact h1.symm.trans h2
    fin_cases o₁ <;> fin_cases o₂ <;> first | rfl |
      (exfalso; first
        | (have := (hiff 0).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 0).mpr (by decide); exact absurd this (by decide))
        | (have := (hiff 2).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 2).mpr (by decide); exact absurd this (by decide))
        | (have := (hiff 3).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 3).mpr (by decide); exact absurd this (by decide)))
  let f : Fin 4 → Fin C.gates.length := fun o =>
    ⟨C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - (1 + C.varCount),
     by have := hwf.1 ⟨o.val, hoc.symm ▸ o.isLt⟩; have := hout_ge o; omega⟩
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ h
    have hv : (f o₁).val = (f o₂).val := congrArg Fin.val h
    have h1 := hout_ge o₁; have h2 := hout_ge o₂
    dsimp only [f] at hv
    exact hout_inj (show C.outputs ⟨o₁.val, hoc.symm ▸ o₁.isLt⟩ =
      C.outputs ⟨o₂.val, hoc.symm ▸ o₂.isLt⟩ by omega)
  have hge4 : 4 ≤ C.gates.length := by simpa using Fintype.card_le_of_injective f hf_inj
  by_contra hlt5
  have hsz4 : C.gates.length = 4 := by
    have : C.size < 5 := Nat.lt_of_not_le hlt5
    dsimp only [BF13ORCircuit.size] at this; omega
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hsz4]⟩ |>.2
  let g3 := f 3
  have hg3_out : 1 + C.varCount + g3.val = C.outputs ⟨3, hoc.symm ▸ by decide⟩ := by
    have h3 : 1 + C.varCount ≤ C.outputs ⟨3, hoc.symm ▸ by decide⟩ := hout_ge 3
    dsimp only [g3, f]
    change 1 + C.varCount + (C.outputs ⟨3, hoc.symm ▸ by decide⟩ - (1 + C.varCount)) =
      C.outputs ⟨3, hoc.symm ▸ by decide⟩
    omega
  have hg3_supp := C.wireSupp_gate hwf g3.isLt
  have hchild_le1 : ∀ w < 1 + C.varCount + g3.val,
      C.wireSupp w ⊆ C.wireSupp (1 + C.varCount + g3.val) → (C.wireSupp w).card ≤ 1 := by
    intro w hw hsub
    by_cases h0 : w = 0
    · subst h0; rw [BF13ORCircuit.wireSupp_zero]; simp
    · by_cases hin : w < 1 + C.varCount
      · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
        have heq : w = 1 + i₀.val := by dsimp only [i₀]; omega
        rw [heq, BF13ORCircuit.wireSupp_input]; simp
      · exfalso
        let g : Fin C.gates.length := ⟨w - (1 + C.varCount), by omega⟩
        rcases hf_surj g with ⟨o, ho⟩
        have ho_ne3 : o ≠ 3 := by
          intro h3; subst h3
          have hv : (f 3).val = g.val := congrArg Fin.val ho
          dsimp only [g, g3] at hv; omega
        have hw_out : w = C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ := by
          have hv : (f o).val = g.val := congrArg Fin.val ho
          dsimp only [g, f] at hv; have := hout_ge o; omega
        have h0_in_o : (⟨0, hvc.symm ▸ by decide⟩ : Fin C.varCount) ∈ C.wireSupp w := by
          rw [hw_out]; apply (hsupp_eq o 0).mpr
          fin_cases o
          · decide
          · decide
          · decide
          · exact absurd rfl ho_ne3
        have h0_in_3 := hsub h0_in_o
        rw [hg3_out] at h0_in_3
        exact absurd ((hsupp_eq 3 0).mp h0_in_3) (by decide)
  have hwf3 := hwf.2 g3.val g3.isLt
  have hl_le := hchild_le1 _ hwf3.1 (hg3_supp ▸ Finset.subset_union_left)
  have hr_le := hchild_le1 _ hwf3.2 (hg3_supp ▸ Finset.subset_union_right)
  have hunion_le : (C.wireSupp (1 + C.varCount + g3.val)).card ≤ 2 := by
    rw [hg3_supp]; exact (Finset.card_union_le _ _).trans (by omega)
  have hcard3 : 3 ≤ (C.wireSupp (1 + C.varCount + g3.val)).card := by
    rw [hg3_out]
    let i1 : Fin C.varCount := ⟨1, hvc.symm ▸ by decide⟩
    let i2 : Fin C.varCount := ⟨2, hvc.symm ▸ by decide⟩
    let i3 : Fin C.varCount := ⟨3, hvc.symm ▸ by decide⟩
    have hsub : ({i1, i2, i3} : Finset (Fin C.varCount)) ⊆
        C.wireSupp (C.outputs ⟨3, hoc.symm ▸ by decide⟩) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hsupp_eq 3 1).mpr (by decide)
      · exact (hsupp_eq 3 2).mpr (by decide)
      · exact (hsupp_eq 3 3).mpr (by decide)
    have h3 : ({i1, i2, i3} : Finset (Fin C.varCount)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [i2, i3, Fin.ext_iff]
      · simp [i1, i2, i3, Fin.ext_iff]
    have hc := Finset.card_le_card hsub
    rw [h3] at hc
    exact hc
  omega

/-- **BF13 Figure 1 Exact Separation (`C_⊕(A) = 4 < 5 = C_∨(A) = C_{CF}(A)`):**
Witnesses `fig1XORCircuit` (size `4`) and `fig1CFCircuit` (size `5`, cancellation-free) alongside
the matching lower bound `5 ≤ C.size` for every `OR` and every cancellation-free `XOR` circuit. -/
theorem bf13_fig1_separation :
    (fig1XORCircuit.WellFormed ∧ fig1XORCircuit.size = 4 ∧
      fig1XORCircuit.ComputesMatrix fig1Matrix) ∧
    (fig1CFCircuit.WellFormed ∧ IsCancellationFree fig1CFCircuit ∧
      fig1CFCircuit.size = 5 ∧ fig1CFCircuit.ComputesMatrix fig1Matrix) ∧
    (∀ C : BF13ORCircuit, C.WellFormed → C.ComputesZ2Matrix fig1Matrix → 5 ≤ C.size) ∧
    (∀ C : F2LinearCircuit, C.WellFormed → IsCancellationFree C →
      C.ComputesMatrix fig1Matrix → 5 ≤ C.size) := by
  have hwfX : fig1XORCircuit.WellFormed :=
    ⟨fun o => by fin_cases o <;> decide, fun j hj => by
      have h : ∀ g : Fin 4, (fig1XORCircuit.gates[g.val]'g.isLt).lhs <
          1 + fig1XORCircuit.varCount + g.val ∧
          (fig1XORCircuit.gates[g.val]'g.isLt).rhs <
          1 + fig1XORCircuit.varCount + g.val := by decide
      exact h ⟨j, hj⟩⟩
  have hcompX : fig1XORCircuit.ComputesMatrix fig1Matrix := by
    refine ⟨rfl, rfl, fun x o => ?_⟩
    have hx : (fun i : Fin 4 => x ⟨i.val, i.isLt⟩) = x := rfl
    change fig1XORCircuit.eval (fun i : Fin 4 => x ⟨i.val, i.isLt⟩) o = fig1Matrix.mulVec x o
    rw [hx, congrFun (fig1XORCircuit.eval_eq_toMatrix_mulVec hwfX x) o]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hwfCF : fig1CFCircuit.WellFormed :=
    ⟨fun o => by fin_cases o <;> decide, fun j hj => by
      have h : ∀ g : Fin 5, (fig1CFCircuit.gates[g.val]'g.isLt).lhs <
          1 + fig1CFCircuit.varCount + g.val ∧
          (fig1CFCircuit.gates[g.val]'g.isLt).rhs <
          1 + fig1CFCircuit.varCount + g.val := by decide
      exact h ⟨j, hj⟩⟩
  have hcfCF : IsCancellationFree fig1CFCircuit := by
    have hcheck : ∀ (g : Fin 5) (i : Fin 4),
        fig1CFCircuit.wireVec (fig1CFCircuit.gates[g.val]'g.isLt).lhs i = 1 →
        fig1CFCircuit.wireVec (fig1CFCircuit.gates[g.val]'g.isLt).rhs i = 1 → False := by
      intro g i hl hr
      fin_cases g <;> fin_cases i <;>
        first | exact absurd hl (by decide) | exact absurd hr (by decide)
    intro j hj; rw [Finset.disjoint_left]; intro i hl hr
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    exact hcheck ⟨j, hj⟩ i hl hr
  have hcompCF : fig1CFCircuit.ComputesMatrix fig1Matrix := by
    refine ⟨rfl, rfl, fun x o => ?_⟩
    have hx : (fun i : Fin 4 => x ⟨i.val, i.isLt⟩) = x := rfl
    change fig1CFCircuit.eval (fun i : Fin 4 => x ⟨i.val, i.isLt⟩) o = fig1Matrix.mulVec x o
    rw [hx, congrFun (fig1CFCircuit.eval_eq_toMatrix_mulVec hwfCF x) o]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨hwfX, rfl, hcompX⟩, ⟨hwfCF, hcfCF, rfl, hcompCF⟩,
    fun C hwf hc => bf13_fig1_or_lb hwf hc,
    fun C hwf hcf hc => ?_⟩
  have hor := bf13_prop1_or_le_cf hwf hcf hc
  rw [← hor.2.1]
  exact bf13_fig1_or_lb hor.1 hor.2.2

/-- The `6 × 6` matrix `B` from BF13 `§2` separating `OR` circuits (`C_∨(B) = 6`) from
cancellation-free circuits (`C_{CF}(B) ≥ 7`). -/
def sepBMatrix : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 2 | 0, 3 => 1
    | 1, 1 | 1, 2 | 1, 3 => 1
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 => 1
    | 3, 2 | 3, 3 | 3, 4 => 1
    | 4, 2 | 4, 3 | 4, 4 | 4, 5 => 1
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => 1
    | _, _ => 0

/-- Optimal `6`-gate `BF13ORCircuit` for `sepBMatrix` (reusing overlap `{2, 3}` at gate 5). -/
def sepBORCircuit : BF13ORCircuit where
  varCount := 6
  outCount := 6
  gates := [⟨3, 4⟩, ⟨7, 2⟩, ⟨8, 1⟩, ⟨7, 5⟩, ⟨10, 6⟩, ⟨9, 11⟩]
  outputs := fun o => 7 + o.val

/-- **BF13 `§2` `OR` vs. Cancellation-Free Separation (`C_∨(B) = 6 < 7 ≤ C_{CF}(B)`):**
`sepBORCircuit` computes `sepBMatrix` in `6` `OR` gates, while every well-formed
cancellation-free `F2LinearCircuit` computing `sepBMatrix` requires at least `7` gates. -/
theorem bf13_sepB_separation :
    (sepBORCircuit.WellFormed ∧ sepBORCircuit.size = 6 ∧
      sepBORCircuit.ComputesZ2Matrix sepBMatrix) ∧
    (∀ C : F2LinearCircuit, C.WellFormed → IsCancellationFree C →
      C.ComputesMatrix sepBMatrix → 7 ≤ C.size) := by
  have hwfB : sepBORCircuit.WellFormed :=
    ⟨fun o => by fin_cases o <;> decide, fun j hj => by
      have h : ∀ g : Fin 6, (sepBORCircuit.gates[g.val]'g.isLt).lhs <
          1 + sepBORCircuit.varCount + g.val ∧
          (sepBORCircuit.gates[g.val]'g.isLt).rhs <
          1 + sepBORCircuit.varCount + g.val := by decide
      exact h ⟨j, hj⟩⟩
  have hcompB : sepBORCircuit.ComputesZ2Matrix sepBMatrix := by
    refine ⟨rfl, rfl, ?_⟩
    exact (sepBORCircuit.computesBoolMatrix_iff_wireSupp hwfB rfl rfl (z2MatToBool sepBMatrix)).mpr
      fun o i => by fin_cases o <;> fin_cases i <;> decide
  refine ⟨⟨hwfB, rfl, hcompB⟩, ?_⟩
  intro C hwf hcf hcomp
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  have hsupp : ∀ (o i : Fin 6),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ sepBMatrix o i = 1 := by
    intro o i
    have he := hceval (fun k => if k = i then 1 else 0) o
    have hdot : sepBMatrix.mulVec (fun k => if k = i then 1 else 0) o = sepBMatrix o i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hdot] at he
    have hin_eq : (fun k : Fin C.varCount => if (⟨k.val, hvc ▸ k.isLt⟩ : Fin 6) = i
        then (1 : ZMod 2) else 0) =
        (fun k : Fin C.varCount => if k = ⟨i.val, hvc.symm ▸ i.isLt⟩ then 1 else 0) := by
      funext k; simp [Fin.ext_iff]
    dsimp only [F2LinearCircuit.eval] at he
    rw [hin_eq] at he
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [F2LinearCircuit.wireVec]
    rw [he]
  have hrow_card2 : ∀ o : Fin 6,
      2 ≤ (wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).card := by
    intro o
    let i2 : Fin C.varCount := ⟨2, hvc.symm ▸ by decide⟩
    let i3 : Fin C.varCount := ⟨3, hvc.symm ▸ by decide⟩
    have hsub : ({i2, i3} : Finset (Fin C.varCount)) ⊆
        wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hsupp o 2).mpr (by fin_cases o <;> decide)
      · exact (hsupp o 3).mpr (by fin_cases o <;> decide)
    simpa [Finset.card_pair (by simp [i2, i3, Fin.ext_iff] : i2 ≠ i3)] using Finset.card_le_card hsub
  have hout_ge : ∀ o : Fin 6, 1 + C.varCount ≤ C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ := by
    intro o; by_contra hlt
    have hcard := hrow_card2 o; have hw := Nat.lt_of_not_le hlt
    by_cases h0 : C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ = 0
    · rw [h0, wireSupp_zero] at hcard; simp at hcard
    · let i₀ : Fin C.varCount := ⟨C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - 1, by omega⟩
      have heq : C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ = 1 + i₀.val := by dsimp only [i₀]; omega
      rw [heq, wireSupp_input] at hcard; simp at hcard
  have hout_inj : Function.Injective (fun o : Fin 6 => C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) := by
    intro o₁ o₂ heq
    dsimp only at heq
    have hiff : ∀ i : Fin 6, sepBMatrix o₁ i = 1 ↔ sepBMatrix o₂ i = 1 := by
      intro i
      have h1 := hsupp o₁ i; have h2 := hsupp o₂ i; rw [heq] at h1
      exact h1.symm.trans h2
    fin_cases o₁ <;> fin_cases o₂ <;> first | rfl |
      (exfalso; first
        | (have := (hiff 0).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 0).mpr (by decide); exact absurd this (by decide))
        | (have := (hiff 1).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 1).mpr (by decide); exact absurd this (by decide))
        | (have := (hiff 4).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 4).mpr (by decide); exact absurd this (by decide))
        | (have := (hiff 5).mp (by decide); exact absurd this (by decide))
        | (have := (hiff 5).mpr (by decide); exact absurd this (by decide)))
  let f : Fin 6 → Fin C.gates.length := fun o =>
    ⟨C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - (1 + C.varCount),
     by have := hwf.1 ⟨o.val, hoc.symm ▸ o.isLt⟩; have := hout_ge o; omega⟩
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ h
    have hv : (f o₁).val = (f o₂).val := congrArg Fin.val h
    have h1 := hout_ge o₁; have h2 := hout_ge o₂
    dsimp only [f] at hv
    exact hout_inj (show C.outputs ⟨o₁.val, hoc.symm ▸ o₁.isLt⟩ =
      C.outputs ⟨o₂.val, hoc.symm ▸ o₂.isLt⟩ by omega)
  have hge6 : 6 ≤ C.gates.length := by simpa using Fintype.card_le_of_injective f hf_inj
  by_contra hlt7
  have hsz6 : C.gates.length = 6 := by
    have : C.size < 7 := Nat.lt_of_not_le hlt7
    dsimp only [F2LinearCircuit.size] at this; omega
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hsz6]⟩ |>.2
  let g5 := f 5
  have hg5_out : 1 + C.varCount + g5.val = C.outputs ⟨5, hoc.symm ▸ by decide⟩ := by
    have h5 : 1 + C.varCount ≤ C.outputs ⟨5, hoc.symm ▸ by decide⟩ := hout_ge 5
    dsimp only [g5, f]
    change 1 + C.varCount + (C.outputs ⟨5, hoc.symm ▸ by decide⟩ - (1 + C.varCount)) =
      C.outputs ⟨5, hoc.symm ▸ by decide⟩
    omega
  have hdisj5 := hcf g5.val g5.isLt
  have hunion5 := wireSupp_gate_of_cf hwf hcf g5.isLt
  have hcard_sum : (wireSupp C (C.gates[g5.val]'g5.isLt).lhs).card +
      (wireSupp C (C.gates[g5.val]'g5.isLt).rhs).card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj5, ← hunion5, hg5_out]
    have hall : wireSupp C (C.outputs ⟨5, hoc.symm ▸ by decide⟩) = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      let i : Fin 6 := ⟨x.val, hvc ▸ x.isLt⟩
      have hx : (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) = x := by ext; rfl
      have hi5 : ∀ k : Fin 6, sepBMatrix 5 k = 1 := by decide
      rw [← hx]; exact (hsupp 5 i).mpr (hi5 i)
    rw [hall, Finset.card_univ, Fintype.card_fin, hvc]
  have hwf5 := hwf.2 g5.val g5.isLt
  have hwire_case : ∀ w < 1 + C.varCount + g5.val,
      (wireSupp C w).card ≤ 1 ∨
      ((wireSupp C w).card ≤ 4 ∧ (⟨2, hvc.symm ▸ by decide⟩ : Fin C.varCount) ∈ wireSupp C w) := by
    intro w hw
    by_cases h0 : w = 0
    · left; subst h0; rw [wireSupp_zero]; simp
    · by_cases hin : w < 1 + C.varCount
      · left
        let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
        have heq : w = 1 + i₀.val := by dsimp only [i₀]; omega
        rw [heq, wireSupp_input]; simp
      · right
        let g : Fin C.gates.length := ⟨w - (1 + C.varCount), by omega⟩
        rcases hf_surj g with ⟨o, ho⟩
        have ho_ne5 : o ≠ 5 := by
          intro h5; subst h5
          have hv : (f 5).val = g.val := congrArg Fin.val ho
          dsimp only [g, g5] at hv; omega
        have hw_out : w = C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ := by
          have hv : (f o).val = g.val := congrArg Fin.val ho
          dsimp only [g, f] at hv; have := hout_ge o; omega
        rw [hw_out]
        refine ⟨?_, (hsupp o 2).mpr (by fin_cases o <;> decide)⟩
        have hmiss : ∃ a b : Fin 6, a ≠ b ∧ sepBMatrix o a ≠ 1 ∧ sepBMatrix o b ≠ 1 := by
          fin_cases o
          · exact ⟨0, 1, by decide, by decide, by decide⟩
          · exact ⟨0, 4, by decide, by decide, by decide⟩
          · exact ⟨4, 5, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
          · exact absurd rfl ho_ne5
        rcases hmiss with ⟨a, b, hab, ha, hb⟩
        let a' : Fin C.varCount := ⟨a.val, hvc.symm ▸ a.isLt⟩
        let b' : Fin C.varCount := ⟨b.val, hvc.symm ▸ b.isLt⟩
        have hab' : a' ≠ b' := fun h => hab (Fin.ext (congrArg (fun x : Fin C.varCount => x.val) h))
        have hsub : wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ⊆
            (Finset.univ : Finset (Fin C.varCount)) \ {a', b'} := by
          intro x hx
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact ha ((hsupp o a).mp hx)
          · exact hb ((hsupp o b).mp hx)
        have hc := Finset.card_le_card hsub
        have hcard_u : (Finset.univ : Finset (Fin C.varCount)).card = 6 := by
          rw [Finset.card_univ, Fintype.card_fin, hvc]
        rw [Finset.card_sdiff, Finset.inter_univ, hcard_u, Finset.card_pair hab'] at hc
        omega
  rcases hwire_case _ hwf5.1 with hl1 | ⟨hl4, hl2⟩ <;>
    rcases hwire_case _ hwf5.2 with hr1 | ⟨hr4, hr2⟩
  · omega
  · omega
  · omega
  · exact Finset.disjoint_left.mp hdisj5 hl2 hr2

/-! ## Section 4: Inline NMPW Lemma 1 (`k`-Free Lower Bounds) -/

/-- A Boolean `m × n` matrix `A` is `k`-free if it contains no `(k + 1) × (k + 1)` all-`true`
submatrix. -/
def IsKFree {m n : Nat} (A : Matrix (Fin m) (Fin n) Bool) (k : Nat) : Prop :=
  ¬ ∃ (R : Finset (Fin m)) (S : Finset (Fin n)),
    R.card = k + 1 ∧ S.card = k + 1 ∧ ∀ i ∈ R, ∀ j ∈ S, A i j = true

/-- Directed wire step in a `BF13ORCircuit`. -/
def ORGateStep (C : BF13ORCircuit) (u v : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < C.gates.length),
    v = 1 + C.varCount + j ∧ (u = (C.gates[j]'hj).lhs ∨ u = (C.gates[j]'hj).rhs)

/-- Directed reachability in a `BF13ORCircuit`. -/
def ORReaches (C : BF13ORCircuit) (u v : Nat) : Prop :=
  Relation.ReflTransGen (ORGateStep C) u v

private theorem orReaches_wireSupp_subset {C : BF13ORCircuit} (hwf : C.WellFormed)
    {u v : Nat} (h : ORReaches C u v) : C.wireSupp u ⊆ C.wireSupp v := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih =>
      rcases hstep with ⟨j, hj, rfl, rfl | rfl⟩
      · rw [C.wireSupp_gate hwf hj]; exact ih.trans Finset.subset_union_left
      · rw [C.wireSupp_gate hwf hj]; exact ih.trans Finset.subset_union_right

private theorem orReaches_from_wireSupp {C : BF13ORCircuit} (hwf : C.WellFormed) :
    ∀ w < 1 + C.varCount + C.gates.length, ∀ i ∈ C.wireSupp w, ORReaches C (1 + i.val) w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw i hi
      by_cases h0 : w = 0
      · subst h0; rw [BF13ORCircuit.wireSupp_zero] at hi; exact absurd hi (by simp)
      · by_cases hin : w < 1 + C.varCount
        · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
          have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
          rw [hw_eq, BF13ORCircuit.wireSupp_input, Finset.mem_singleton] at hi
          subst hi; rw [hw_eq]; exact Relation.ReflTransGen.refl
        · let j : Nat := w - (1 + C.varCount)
          have hj : j < C.gates.length := by omega
          have hw_eq : w = 1 + C.varCount + j := by dsimp only [j]; omega
          rw [hw_eq, C.wireSupp_gate hwf hj, Finset.mem_union] at hi
          have hwf_j := hwf.2 j hj
          rcases hi with hl | hr
          · exact Relation.ReflTransGen.tail (ih _ (by omega) (by omega) i hl)
              ⟨j, hj, hw_eq, Or.inl rfl⟩
          · exact Relation.ReflTransGen.tail (ih _ (by omega) (by omega) i hr)
              ⟨j, hj, hw_eq, Or.inr rfl⟩

/-- **Inline NMPW Lemma 1 (Fan-in-2 `OR` Circuit Lower Bound):**
For every `k`-free `m × n` Boolean matrix `A` (`1 ≤ k`) and every well-formed `BF13ORCircuit`
computing `A`, `|A| ≤ 2 * k * k * C.size + k * m`. -/
theorem bf13_lem1_nmpw_or_gate_lb {m n k : Nat} (hk : 1 ≤ k)
    {A : Matrix (Fin m) (Fin n) Bool} (hfree : IsKFree A k)
    {C : BF13ORCircuit} (hwf : C.WellFormed) (hcomp : C.ComputesBoolMatrix A) :
    matWeight A ≤ 2 * k * k * C.size + k * m := by
  classical
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  have hsupp := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc A).mp hceval
  let outSet (w : Nat) : Finset (Fin m) :=
    Finset.univ.filter fun o => ORReaches C w (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)
  let inSet (w : Nat) : Finset (Fin n) :=
    Finset.univ.filter fun i => (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈ C.wireSupp w
  have hin_card_eq : ∀ w, (inSet w).card = (C.wireSupp w).card := by
    intro w
    let e : Fin n ≃ Fin C.varCount := finCongr hvc.symm
    refine Finset.card_bij (fun i _ => e i) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => e.injective h) (fun y hy => ⟨e.symm y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hy⟩, by simp⟩)
  have hrect : ∀ w, (inSet w).card ≤ k ∨ (outSet w).card ≤ k := by
    intro w; by_contra hboth; push Not at hboth
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hboth.2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hboth.1
    apply hfree
    refine ⟨R, S, hRcard, hScard, fun o ho i hi => ?_⟩
    exact (hsupp o i).mp (orReaches_wireSupp_subset hwf (Finset.mem_filter.mp (hRsub ho)).2
      (Finset.mem_filter.mp (hSsub hi)).2)
  let ones : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 = true
  let onesL := ones.filter fun p => (inSet (C.outputs ⟨p.1.val, hoc.symm ▸ p.1.isLt⟩)).card ≤ k
  let onesH := ones.filter fun p => ¬ ((inSet (C.outputs ⟨p.1.val, hoc.symm ▸ p.1.isLt⟩)).card ≤ k)
  have hones_card : ones.card = onesL.card + onesH.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [onesL, onesH, Finset.mem_union, Finset.mem_filter]
      by_cases h : (inSet (C.outputs ⟨p.1.val, hoc.symm ▸ p.1.isLt⟩)).card ≤ k <;> simp [h]
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hL_le : onesL.card ≤ k * m := by
    have hsub : onesL ⊆ Finset.univ.biUnion fun o : Fin m =>
        if (inSet (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).card ≤ k then
          (inSet (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).image fun i => (o, i)
        else ∅ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hle⟩
      rw [Finset.mem_biUnion]
      refine ⟨p.1, Finset.mem_univ _, ?_⟩
      simp only [hle, ↓reduceIte, Finset.mem_image]
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hsupp p.1 p.2).mpr (Finset.mem_filter.mp hp1).2⟩, rfl⟩
    calc onesL.card
        ≤ ∑ o : Fin m, (if (inSet (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).card ≤ k then
            ((inSet (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩)).image fun i => (o, i)).card
            else 0) := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun o _ => by split_ifs <;> simp))
      _ ≤ ∑ _o : Fin m, k := Finset.sum_le_sum fun o _ => by
            split_ifs with hle
            · exact Finset.card_image_le.trans hle
            · exact Nat.zero_le _
      _ = k * m := by simp [Nat.mul_comm]
  have hcross : ∀ u v : Nat, ORReaches C u v →
      (inSet u).card ≤ k → k < (inSet v).card →
      ∃ (j : Nat) (hj : j < C.gates.length) (c : Nat),
        (c = (C.gates[j]'hj).lhs ∨ c = (C.gates[j]'hj).rhs) ∧
        ORReaches C u c ∧ ORReaches C (1 + C.varCount + j) v ∧
        (inSet c).card ≤ k ∧ k < (inSet (1 + C.varCount + j)).card := by
    intro u v hreach
    induction hreach with
    | refl => intro h1 h2; omega
    | @tail b d hub hbd ih =>
        intro hu hd
        by_cases hb : (inSet b).card ≤ k
        · rcases hbd with ⟨j, hj, rfl, hbc⟩
          exact ⟨j, hj, b, hbc, hub, Relation.ReflTransGen.refl, hb, hd⟩
        · rcases ih hu (Nat.lt_of_not_le hb) with ⟨j, hj, c, hc, huc, hjb, hcl, hjl⟩
          exact ⟨j, hj, c, hc, huc, Relation.ReflTransGen.tail hjb hbd, hcl, hjl⟩
  let gateCover (j : Fin C.gates.length) : Finset (Fin m × Fin n) :=
    if k < (inSet (1 + C.varCount + j.val)).card then
      (if (inSet (C.gates[j.val]'j.isLt).lhs).card ≤ k then
        outSet (1 + C.varCount + j.val) ×ˢ inSet (C.gates[j.val]'j.isLt).lhs else ∅) ∪
      (if (inSet (C.gates[j.val]'j.isLt).rhs).card ≤ k then
        outSet (1 + C.varCount + j.val) ×ˢ inSet (C.gates[j.val]'j.isLt).rhs else ∅)
    else ∅
  have hH_sub : onesH ⊆ Finset.univ.biUnion gateCover := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp1, hgt⟩
    let i' : Fin C.varCount := ⟨p.2.val, hvc.symm ▸ p.2.isLt⟩
    have hreach := orReaches_from_wireSupp hwf _ (hwf.1 _) i'
      ((hsupp p.1 p.2).mpr (Finset.mem_filter.mp hp1).2)
    have hin_i : (inSet (1 + i'.val)).card ≤ k := by
      rw [hin_card_eq, BF13ORCircuit.wireSupp_input, Finset.card_singleton]; exact hk
    rcases hcross _ _ hreach hin_i (Nat.lt_of_not_le hgt) with
      ⟨j, hj, c, hc, hic, hjo, hcl, hjl⟩
    rw [Finset.mem_biUnion]
    refine ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
    dsimp only [gateCover]
    simp only [hjl, ↓reduceIte, Finset.mem_union]
    have ho_mem : p.1 ∈ outSet (1 + C.varCount + j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjo⟩
    have hi_mem : p.2 ∈ inSet c := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, orReaches_wireSupp_subset hwf hic ?_⟩
      rw [BF13ORCircuit.wireSupp_input]; exact Finset.mem_singleton_self _
    rcases hc with rfl | rfl
    · left; simp only [hcl, ↓reduceIte]; exact Finset.mem_product.mpr ⟨ho_mem, hi_mem⟩
    · right; simp only [hcl, ↓reduceIte]; exact Finset.mem_product.mpr ⟨ho_mem, hi_mem⟩
  have hH_le : onesH.card ≤ 2 * k * k * C.size := by
    calc onesH.card
        ≤ ∑ j : Fin C.gates.length, (gateCover j).card :=
          (Finset.card_le_card hH_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin C.gates.length, 2 * k * k := by
          apply Finset.sum_le_sum; intro j _
          dsimp only [gateCover]
          by_cases hjl : k < (inSet (1 + C.varCount + j.val)).card
          · simp only [hjl, ↓reduceIte]
            have ho_le := (hrect (1 + C.varCount + j.val)).resolve_left (Nat.not_le.mpr hjl)
            have hside : ∀ c : Nat,
                (if (inSet c).card ≤ k then outSet (1 + C.varCount + j.val) ×ˢ inSet c else ∅).card
                  ≤ k * k := by
              intro c; split_ifs with hc
              · rw [Finset.card_product]; exact Nat.mul_le_mul ho_le hc
              · exact Nat.zero_le _
            exact (Finset.card_union_le _ _).trans (by
              have h1 := hside (C.gates[j.val]'j.isLt).lhs
              have h2 := hside (C.gates[j.val]'j.isLt).rhs
              nlinarith)
          · simp [hjl]
      _ = 2 * k * k * C.size := by simp [BF13ORCircuit.size, Nat.mul_comm]
  change ones.card ≤ _
  omega

/-- **Inline NMPW Lemma 1 (Unbounded-Fan-in `DepthORCircuit` Wire Lower Bound):**
For every `k`-free `m × n` Boolean matrix `A` (`1 ≤ k`) and every `DepthORCircuit n m N`
computing `A`, `|A| ≤ k * k * C.wireCount`. -/
theorem bf13_lem1_nmpw_depth_wire_lb {n m N k : Nat} (hk : 1 ≤ k)
    {A : Matrix (Fin m) (Fin n) Bool} (hfree : IsKFree A k)
    (C : DepthORCircuit n m N) (hcomp : C.ComputesBoolMatrix A) :
    matWeight A ≤ k * k * C.wireCount := by
  classical
  let inSet (v : Fin N) : Finset (Fin n) :=
    Finset.univ.filter fun i => C.Reaches (C.inputs i) v
  let outSet (v : Fin N) : Finset (Fin m) :=
    Finset.univ.filter fun o => C.Reaches v (C.outputs o)
  have hreach_A : ∀ o i, C.Reaches (C.inputs i) (C.outputs o) ↔ A o i = true := by
    intro o i
    have h := hcomp (fun r => decide (r = i)) o
    dsimp only [DepthORCircuit.eval, boolOrMulVec] at h
    have hiff := C.evalVal_eq_true_iff_reaches (fun r => decide (r = i)) (C.outputs o)
    rw [h, decide_eq_true_eq] at hiff
    constructor
    · intro hr
      rcases hiff.mpr ⟨i, hr, by simp⟩ with ⟨j, hAj, hji⟩
      simp only [decide_eq_true_eq] at hji; subst hji; exact hAj
    · intro hA
      rcases hiff.mp ⟨i, hA, by simp⟩ with ⟨j, hr, hji⟩
      simp only [decide_eq_true_eq] at hji; subst hji; exact hr
  have hrect : ∀ v : Fin N, (inSet v).card ≤ k ∨ (outSet v).card ≤ k := by
    intro v; by_contra hboth; push Not at hboth
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hboth.2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hboth.1
    apply hfree
    refine ⟨R, S, hRcard, hScard, fun o ho i hi => (hreach_A o i).mp ?_⟩
    exact Relation.ReflTransGen.trans
      (Finset.mem_filter.mp (hSsub hi)).2 (Finset.mem_filter.mp (hRsub ho)).2
  have hin_input : ∀ i : Fin n, (inSet (C.inputs i)).card ≤ k := by
    intro i
    have hsub : inSet (C.inputs i) ⊆ {i} := fun j hj => by
      have hji := C.inputs.injective (depthOR_reaches_input_eq C (Finset.mem_filter.mp hj).2)
      subst hji; exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp [hk])
  have hout_output : ∀ o : Fin m, (outSet (C.outputs o)).card ≤ 1 := by
    intro o
    have hno : ∀ v, C.Reaches (C.outputs o) v → v = C.outputs o := by
      intro v hv
      induction hv with
      | refl => rfl
      | tail _ he ih =>
          subst ih; rw [C.outputs_outdeg_zero o _] at he; exact absurd he (by decide)
    have hsub : outSet (C.outputs o) ⊆ {o} := fun o' ho' => by
      have heq := C.outputs.injective (hno _ (Finset.mem_filter.mp ho').2)
      subst heq; exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  let edges : Finset (Fin N × Fin N) := Finset.univ.filter fun p => C.edge p.1 p.2 = true
  let wireCover (e : Fin N × Fin N) : Finset (Fin m × Fin n) :=
    if (inSet e.1).card ≤ k ∧
        (k < (inSet e.2).card ∨ ∃ o : Fin m, C.outputs o = e.2) then
      outSet e.2 ×ˢ inSet e.1
    else ∅
  have hcross : ∀ u v : Fin N, C.Reaches u v →
      (inSet u).card ≤ k → k < (inSet v).card →
      ∃ e ∈ edges, C.Reaches u e.1 ∧ C.Reaches e.2 v ∧
        (inSet e.1).card ≤ k ∧ k < (inSet e.2).card := by
    intro u v hr
    induction hr with
    | refl => intro h1 h2; omega
    | @tail b d hub hbd ih =>
        intro hu hd
        by_cases hb : (inSet b).card ≤ k
        · exact ⟨(b, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩,
            hub, Relation.ReflTransGen.refl, hb, hd⟩
        · rcases ih hu (Nat.lt_of_not_le hb) with ⟨e, he, hue, hed, h1, h2⟩
          exact ⟨e, he, hue, Relation.ReflTransGen.tail hed hbd, h1, h2⟩
  let ones : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 = true
  have hsub : ones ⊆ edges.biUnion wireCover := by
    intro p hp
    have hr : C.Reaches (C.inputs p.2) (C.outputs p.1) :=
      (hreach_A p.1 p.2).mpr (Finset.mem_filter.mp hp).2
    by_cases hheavy : k < (inSet (C.outputs p.1)).card
    · rcases hcross _ _ hr (hin_input p.2) hheavy with ⟨e, he, hie, heo, h1, h2⟩
      rw [Finset.mem_biUnion]
      refine ⟨e, he, ?_⟩
      dsimp only [wireCover]
      have hcond : (inSet e.1).card ≤ k ∧ (k < (inSet e.2).card ∨ ∃ o, C.outputs o = e.2) :=
        ⟨h1, Or.inl h2⟩
      rw [ite_eq_left_iff.mpr fun hc => absurd hcond hc]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heo⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hie⟩⟩
    · have hlight : (inSet (C.outputs p.1)).card ≤ k := Nat.le_of_not_lt hheavy
      generalize hvo : C.outputs p.1 = vo at hr
      cases hr with
      | refl => exact absurd hvo.symm (C.inputs_outputs_disjoint p.2 p.1)
      | @tail u _ hiu huo =>
          subst hvo
          have hu_sub : inSet u ⊆ inSet (C.outputs p.1) := fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hj).2 huo⟩
          have hu_light : (inSet u).card ≤ k := (Finset.card_le_card hu_sub).trans hlight
          rw [Finset.mem_biUnion]
          refine ⟨(u, C.outputs p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huo⟩, ?_⟩
          dsimp only [wireCover]
          have hcond : (inSet u).card ≤ k ∧
              (k < (inSet (C.outputs p.1)).card ∨ ∃ o, C.outputs o = C.outputs p.1) :=
            ⟨hu_light, Or.inr ⟨p.1, rfl⟩⟩
          rw [ite_eq_left_iff.mpr fun hc => absurd hcond hc]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩⟩
  calc matWeight A
      = ones.card := rfl
    _ ≤ ∑ e ∈ edges, (wireCover e).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ edges, k * k := Finset.sum_le_sum fun e _ => by
        dsimp only [wireCover]
        split_ifs with hc
        · rw [Finset.card_product]
          rcases hc.2 with hheavy | ⟨o, ho⟩
          · exact Nat.mul_le_mul ((hrect e.2).resolve_left (Nat.not_le.mpr hheavy)) hc.1
          · rw [← ho]; exact Nat.mul_le_mul ((hout_output o).trans hk) hc.1
        · exact Nat.zero_le _
    _ = k * k * C.wireCount := by simp [DepthORCircuit.wireCount, edges, Nat.mul_comm]

/-! ## Section 5: Inline Constructive Lupanov (`Thm 2` & `Thm 8`) & Depth-1 `XORCircuit` -/

/-- Encode a `b`-bit Boolean function `f : Fin b → Bool` into a natural number `< 2 ^ b`. -/
def bitMask {b : Nat} (f : Fin b → Bool) : Nat :=
  ∑ r : Fin b, if f r then 2 ^ r.val else 0

private theorem sum_two_pow_fin (b : Nat) : (∑ r : Fin b, 2 ^ r.val) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ, Nat.mul_two]; omega

/-- `bitMask f` is strictly less than `2 ^ b`. -/
theorem bitMask_lt {b : Nat} (f : Fin b → Bool) : bitMask f < 2 ^ b := by
  have hle : bitMask f ≤ ∑ r : Fin b, 2 ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have hs := sum_two_pow_fin b
  omega

/-- Bit `r` of `bitMask f` equals `f r`. -/
theorem bitMask_testBit {b : Nat} (f : Fin b → Bool) (r : Fin b) :
    (bitMask f).testBit r.val = f r := by
  induction b with
  | zero => exact Fin.elim0 r
  | succ k ih =>
      dsimp only [bitMask]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      let lo := bitMask (fun j : Fin k => f j.castSucc)
      have hlo_lt : lo < 2 ^ k := bitMask_lt _
      change (lo + if f (Fin.last k) = true then 2 ^ k else 0).testBit r.val = f r
      cases hfk : f (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hrl : r.val < k
        · exact ih (fun j => f j.castSucc) ⟨r.val, hrl⟩
        · have hrk : r = Fin.last k := Fin.ext (by simp; omega)
          subst hrk; simpa [hfk] using Nat.testBit_lt_two_pow hlo_lt
      · simp only [↓reduceIte]
        rw [add_comm]
        by_cases hrl : r.val < k
        · rw [Nat.testBit_two_pow_add_gt hrl]
          exact ih (fun j => f j.castSucc) ⟨r.val, hrl⟩
        · have hrk : r = Fin.last k := Fin.ext (by simp; omega)
          subst hrk
          simp only [Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlo_lt,
            Bool.not_false, hfk]

/-- Append a cancellation-free binary fold of wire list `ws` to prefix gate list `gs`. -/
def foldDisjointWires (n : Nat) (gs : List F2LinGate) (ws : List Nat) : List F2LinGate × Nat :=
  match ws with
  | [] => (gs, 0)
  | [w] => (gs, w)
  | w₁ :: w₂ :: rest =>
      foldDisjointWires n (gs ++ [⟨w₁, w₂⟩]) ((1 + n + gs.length) :: rest)
termination_by ws.length

/-- Gate count added by `foldDisjointWires` is at most `ws.length`. -/
theorem foldDisjointWires_length (n : Nat) (gs : List F2LinGate) (ws : List Nat) :
    (foldDisjointWires n gs ws).1.length ≤ gs.length + ws.length := by
  induction hlen : ws.length using Nat.strongRecOn generalizing gs ws with
  | ind m ih =>
      match ws with
      | [] => simp [foldDisjointWires]
      | [w] => simp [foldDisjointWires]
      | w₁ :: w₂ :: rest =>
          rw [foldDisjointWires]
          have h := ih (rest.length + 1) (by simp at hlen; omega)
            (gs ++ [⟨w₁, w₂⟩]) ((1 + n + gs.length) :: rest) (by simp)
          have h1 : (gs ++ [({ lhs := w₁, rhs := w₂ } : F2LinGate)]).length = gs.length + 1 := by
            simp
          have h2 : ((1 + n + gs.length) :: rest).length = rest.length + 1 := rfl
          have h3 : (w₁ :: w₂ :: rest).length = rest.length + 2 := rfl
          omega

/-- Input support of wire `w` inside a raw gate list `gs` on `n` input variables. -/
private def gateSupp (n : Nat) (gs : List F2LinGate) (w : Nat) : Finset (Fin n) :=
  wireSupp ⟨n, 0, gs, Fin.elim0⟩ w

private theorem gateSupp_append_prefix {n : Nat} (g₁ g₂ : List F2LinGate) {w : Nat}
    (hw : w < 1 + n + g₁.length) :
    gateSupp n (g₁ ++ g₂) w = gateSupp n g₁ w := by
  ext i
  simp only [gateSupp, wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [F2LinearCircuit.wireVec, F2LinearCircuit.evalWire]
  rw [evalLinGates_append,
    evalLinGates_prefix _ _ (by rw [evalLinGates_length, initLinVals_length]; omega)]

private theorem foldDisjointWires_spec {n : Nat} (gs : List F2LinGate) (ws : List Nat)
    (hwf_gs : ∀ j (hj : j < gs.length),
      (gs[j]'hj).lhs < 1 + n + j ∧ (gs[j]'hj).rhs < 1 + n + j)
    (hcf_gs : ∀ j (hj : j < gs.length),
      Disjoint (gateSupp n gs (gs[j]'hj).lhs) (gateSupp n gs (gs[j]'hj).rhs))
    (hws_lt : ∀ w ∈ ws, w < 1 + n + gs.length)
    (hws_disj : ws.Pairwise fun a b => Disjoint (gateSupp n gs a) (gateSupp n gs b)) :
    let res := foldDisjointWires n gs ws
    (∃ ext : List F2LinGate, res.1 = gs ++ ext) ∧
    (∀ j (hj : j < res.1.length),
      (res.1[j]'hj).lhs < 1 + n + j ∧ (res.1[j]'hj).rhs < 1 + n + j) ∧
    (∀ j (hj : j < res.1.length),
      Disjoint (gateSupp n res.1 (res.1[j]'hj).lhs) (gateSupp n res.1 (res.1[j]'hj).rhs)) ∧
    res.2 < 1 + n + res.1.length ∧
    gateSupp n res.1 res.2 = (ws.map fun w => gateSupp n gs w).foldr (· ∪ ·) ∅ := by
  induction hlen : ws.length using Nat.strongRecOn generalizing gs ws with
  | ind m ih =>
      match ws with
      | [] =>
          rw [foldDisjointWires]
          refine ⟨⟨[], by simp⟩, hwf_gs, hcf_gs, by dsimp; omega, ?_⟩
          exact wireSupp_zero ⟨n, 0, gs, Fin.elim0⟩
      | [w₁] =>
          rw [foldDisjointWires]
          exact ⟨⟨[], by simp⟩, hwf_gs, hcf_gs, hws_lt w₁ List.mem_cons_self, by simp⟩
      | w₁ :: w₂ :: ws' =>
          let gs' := gs ++ [⟨w₁, w₂⟩]
          let wNew := 1 + n + gs.length
          have hw1 : w₁ < 1 + n + gs.length := hws_lt w₁ List.mem_cons_self
          have hw2 : w₂ < 1 + n + gs.length := hws_lt w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf' : ∀ j (hj : j < gs'.length),
              (gs'[j]'hj).lhs < 1 + n + j ∧ (gs'[j]'hj).rhs < 1 + n + j := by
            intro j hj
            by_cases hlt : j < gs.length
            · simp only [gs', List.getElem_append_left hlt]; exact hwf_gs j hlt
            · have hjeq : j = gs.length := by simp [gs'] at hj; omega
              subst hjeq
              simp only [gs', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨hw1, hw2⟩
          have hcf' : ∀ j (hj : j < gs'.length),
              Disjoint (gateSupp n gs' (gs'[j]'hj).lhs) (gateSupp n gs' (gs'[j]'hj).rhs) := by
            intro j hj
            by_cases hlt : j < gs.length
            · have hwg := hwf_gs j hlt
              simp only [gs', List.getElem_append_left hlt]
              rw [gateSupp_append_prefix gs _ (by omega), gateSupp_append_prefix gs _ (by omega)]
              exact hcf_gs j hlt
            · have hjeq : j = gs.length := by simp [gs'] at hj; omega
              subst hjeq
              simp only [gs', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              rw [gateSupp_append_prefix gs _ hw1, gateSupp_append_prefix gs _ hw2]
              exact (List.pairwise_cons.mp hws_disj).1 w₂ List.mem_cons_self
          have hwNew_supp : gateSupp n gs' wNew = gateSupp n gs w₁ ∪ gateSupp n gs w₂ := by
            have hstep := wireSupp_gate_of_cf (C := ⟨n, 0, gs', Fin.elim0⟩)
              ⟨fun o => Fin.elim0 o, hwf'⟩ hcf' (by simp [gs'] : gs.length < gs'.length)
            simp only [gs', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at hstep
            change gateSupp n gs' wNew = gateSupp n gs' w₁ ∪ gateSupp n gs' w₂ at hstep
            rw [gateSupp_append_prefix gs _ hw1, gateSupp_append_prefix gs _ hw2] at hstep
            exact hstep
          have hws'_lt : ∀ w ∈ wNew :: ws', w < 1 + n + gs'.length := fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp [wNew, gs']
            · have := hws_lt w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw'))
              simp [gs']; omega
          have hws'_disj : (wNew :: ws').Pairwise fun a b =>
              Disjoint (gateSupp n gs' a) (gateSupp n gs' b) := by
            rw [List.pairwise_cons]
            have hp1 := List.pairwise_cons.mp hws_disj
            have hp2 := List.pairwise_cons.mp hp1.2
            refine ⟨fun b hb => ?_, hp2.2.imp_of_mem fun {a b} ha hb hab => ?_⟩
            · rw [hwNew_supp, gateSupp_append_prefix gs _
                (hws_lt b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))]
              exact Finset.disjoint_union_left.mpr
                ⟨hp1.1 b (List.mem_cons_of_mem _ hb), hp2.1 b hb⟩
            · rw [gateSupp_append_prefix gs _
                  (hws_lt a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))),
                gateSupp_append_prefix gs _
                  (hws_lt b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))]
              exact hab
          rcases ih (ws'.length + 1) (by simp at hlen; omega) gs' (wNew :: ws') hwf' hcf'
            hws'_lt hws'_disj (by simp) with
            ⟨⟨ext, hext⟩, hwf_res, hcf_res, hlt_res, hsupp_res⟩
          have hfold_eq : foldDisjointWires n gs (w₁ :: w₂ :: ws') =
              foldDisjointWires n gs' (wNew :: ws') := by rw [foldDisjointWires]
          rw [hfold_eq]
          refine ⟨⟨⟨w₁, w₂⟩ :: ext, by simpa [gs', List.append_assoc] using hext⟩,
            hwf_res, hcf_res, hlt_res, ?_⟩
          rw [hsupp_res]
          simp only [List.map_cons, List.foldr_cons, hwNew_supp, Finset.union_assoc]
          have hmap : List.map (fun w => gateSupp n gs' w) ws' =
              List.map (fun w => gateSupp n gs w) ws' :=
            List.map_congr_left fun b hb => gateSupp_append_prefix gs _
              (hws_lt b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
          rw [hmap]

/-- Fold a list of row wire lists onto a base gate list. -/
def foldManyRows (n : Nat) (gs : List F2LinGate) : List (List Nat) → List F2LinGate × List Nat
  | [] => (gs, [])
  | ws :: rest =>
      let r1 := foldDisjointWires n gs ws
      let r2 := foldManyRows n r1.1 rest
      (r2.1, r1.2 :: r2.2)

private theorem foldManyRows_snd_length (n : Nat) (gs : List F2LinGate) (rows : List (List Nat)) :
    (foldManyRows n gs rows).2.length = rows.length := by
  induction rows generalizing gs with
  | nil => rfl
  | cons ws rest ih => simp [foldManyRows, ih]

private theorem foldManyRows_spec {n : Nat} (gs : List F2LinGate) (rows : List (List Nat))
    (hwf_gs : ∀ j (hj : j < gs.length),
      (gs[j]'hj).lhs < 1 + n + j ∧ (gs[j]'hj).rhs < 1 + n + j)
    (hcf_gs : ∀ j (hj : j < gs.length),
      Disjoint (gateSupp n gs (gs[j]'hj).lhs) (gateSupp n gs (gs[j]'hj).rhs))
    (hrows_lt : ∀ ws ∈ rows, ∀ w ∈ ws, w < 1 + n + gs.length)
    (hrows_disj : ∀ ws ∈ rows, ws.Pairwise fun a b => Disjoint (gateSupp n gs a) (gateSupp n gs b)) :
    let res := foldManyRows n gs rows
    (∃ ext : List F2LinGate, res.1 = gs ++ ext) ∧
    res.1.length ≤ gs.length + (rows.map List.length).sum ∧
    (∀ j (hj : j < res.1.length),
      (res.1[j]'hj).lhs < 1 + n + j ∧ (res.1[j]'hj).rhs < 1 + n + j) ∧
    (∀ j (hj : j < res.1.length),
      Disjoint (gateSupp n res.1 (res.1[j]'hj).lhs) (gateSupp n res.1 (res.1[j]'hj).rhs)) ∧
    (∀ w ∈ res.2, w < 1 + n + res.1.length) ∧
    ∀ (idx : Nat) (hidx : idx < rows.length),
      gateSupp n res.1 (res.2[idx]'(foldManyRows_snd_length n gs rows ▸ hidx)) =
        ((rows[idx]'hidx).map fun w => gateSupp n gs w).foldr (· ∪ ·) ∅ := by
  induction rows generalizing gs with
  | nil =>
      exact ⟨⟨[], by simp [foldManyRows]⟩, by simp [foldManyRows], hwf_gs, hcf_gs,
        fun _ h => by simp [foldManyRows] at h, fun _ h => by simp at h⟩
  | cons ws rest ih =>
      rcases foldDisjointWires_spec gs ws hwf_gs hcf_gs (hrows_lt ws List.mem_cons_self)
        (hrows_disj ws List.mem_cons_self) with ⟨⟨ext1, hext1⟩, hwf1, hcf1, hlt1, hsupp1⟩
      let r1 := foldDisjointWires n gs ws
      have hlen1 := foldDisjointWires_length n gs ws
      have hrest_lt : ∀ ws' ∈ rest, ∀ w ∈ ws', w < 1 + n + r1.1.length := fun ws' hws' w hw => by
        have := hrows_lt ws' (List.mem_cons_of_mem _ hws') w hw
        have hle : gs.length ≤ r1.1.length := by rw [hext1, List.length_append]; omega
        omega
      have hrest_disj : ∀ ws' ∈ rest, ws'.Pairwise fun a b =>
          Disjoint (gateSupp n r1.1 a) (gateSupp n r1.1 b) :=
        fun ws' hws' => (hrows_disj ws' (List.mem_cons_of_mem _ hws')).imp_of_mem
          fun {a b} ha hb hab => by
            rw [hext1, gateSupp_append_prefix gs ext1 (hrows_lt ws' (List.mem_cons_of_mem _ hws') a ha),
              gateSupp_append_prefix gs ext1 (hrows_lt ws' (List.mem_cons_of_mem _ hws') b hb)]
            exact hab
      rcases ih r1.1 hwf1 hcf1 hrest_lt hrest_disj with
        ⟨⟨ext2, hext2⟩, hlen2, hwf2, hcf2, hlt2, hsupp2⟩
      refine ⟨⟨ext1 ++ ext2, by
          change (foldManyRows n r1.1 rest).1 = gs ++ (ext1 ++ ext2)
          rw [hext2, hext1, List.append_assoc]⟩,
        by
          have h1 : r1.1.length ≤ gs.length + ws.length := hlen1
          have h2 : (foldManyRows n r1.1 rest).1.length ≤ r1.1.length + (rest.map List.length).sum := hlen2
          change (foldManyRows n r1.1 rest).1.length ≤ gs.length + (ws.length + (rest.map List.length).sum)
          omega,
        hwf2, hcf2, ?_, ?_⟩
      · intro w hw
        simp only [foldManyRows, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · have hle : r1.1.length ≤ (foldManyRows n r1.1 rest).1.length := by
            rw [hext2, List.length_append]; omega
          have hlt1' : r1.2 < 1 + n + r1.1.length := hlt1
          change r1.2 < 1 + n + (foldManyRows n r1.1 rest).1.length
          omega
        · exact hlt2 w hw'
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [foldManyRows, List.getElem_cons_zero]
            change gateSupp n (foldManyRows n r1.1 rest).1 r1.2 = _
            rw [hext2, gateSupp_append_prefix r1.1 ext2 hlt1, hsupp1]
        | succ idx' =>
            have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
            simp only [foldManyRows, List.getElem_cons_succ]
            rw [hsupp2 idx' hidx']
            congr 1; apply List.map_congr_left; intro w hw
            rw [hext1, gateSupp_append_prefix gs ext1
              (hrows_lt (rest[idx']'hidx') (List.mem_cons_of_mem _ (List.getElem_mem hidx')) w hw)]

private theorem mem_foldr_union_iff {α β : Type} [DecidableEq β] (L : List α)
    (f : α → Finset β) (x : β) :
    x ∈ (L.map f).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ L, x ∈ f a := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private theorem z2_eq_of_wireSupp_iff {C : F2LinearCircuit} (hwf : C.WellFormed)
    {m n : Nat} (hvc : C.varCount = n) (hoc : C.outCount = m)
    {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hiff : ∀ (o : Fin m) (i : Fin n),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ M o i = 1) :
    C.ComputesMatrix M := by
  refine ⟨hvc, hoc, fun x o => ?_⟩
  rw [show C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ =
      C.toMatrix.mulVec (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ from
    congrFun (C.eval_eq_toMatrix_mulVec hwf _) _]
  dsimp only [F2LinearCircuit.toMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  let e : Fin n ≃ Fin C.varCount := finCongr hvc.symm
  rw [← Fintype.sum_equiv e _ _ (fun i => by rfl)]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  have hmi := hiff o i
  rcases zmod2_eq_zero_or_one (C.wireVec (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) (e i)) with h0 | h1 <;>
    rcases zmod2_eq_zero_or_one (M o i) with m0 | m1
  · rw [h0, m0]
  · exfalso; have := hmi.mpr m1
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    change C.wireVec _ (e i) = 1 at this; rw [h0] at this; exact zero_ne_one this
  · exfalso; have := hmi.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    rw [m0] at this; exact zero_ne_one this
  · rw [h1, m1]

/-- **Constructive Column-Block Lupanov (`Thm 2`, Fan-in-2 Cancellation-Free):**
For every `m × n` matrix `M` over `𝔽₂` and block size `1 ≤ b` (`q = (n + b - 1) / b`), there
exists a well-formed **cancellation-free** `F2LinearCircuit` computing `M` with size at most
`q * 2 ^ b + m * q`. -/
theorem bf13_lupanov_col_cf {m n b : Nat} (hb : 1 ≤ b)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ C : F2LinearCircuit, C.WellFormed ∧ IsCancellationFree C ∧
      C.size ≤ ((n + b - 1) / b) * 2 ^ b + m * ((n + b - 1) / b) ∧
      C.ComputesMatrix M := by
  let q := (n + b - 1) / b
  let B := 2 ^ b - 1
  have hB_pos : 0 < B := by
    have : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    omega
  let blockWire (p mask : Nat) : Nat := if mask = 0 then 0 else 1 + n + p * B + (mask - 1)
  let varWire (p r : Nat) : Nat := if p * b + r < n then 1 + (p * b + r) else 0
  let stage1 : List F2LinGate :=
    (List.finRange (q * B)).map fun idx =>
      let p := idx.val / B
      let mask := idx.val % B + 1
      let r := Nat.log 2 mask
      ⟨blockWire p (mask - 2 ^ r), varWire p r⟩
  have hs1_len : stage1.length = q * B := by simp [stage1]
  have hwf1 : ∀ j (hj : j < stage1.length),
      (stage1[j]'hj).lhs < 1 + n + j ∧ (stage1[j]'hj).rhs < 1 + n + j := by
    intro j hj
    have hg : stage1[j]'hj =
        ⟨blockWire (j / B) ((j % B + 1) - 2 ^ Nat.log 2 (j % B + 1)),
         varWire (j / B) (Nat.log 2 (j % B + 1))⟩ := by simp [stage1]
    rw [hg]
    have hpow_le : 2 ^ Nat.log 2 (j % B + 1) ≤ j % B + 1 := Nat.pow_log_le_self 2 (by omega)
    have hpow_pos : 0 < 2 ^ Nat.log 2 (j % B + 1) := Nat.pow_pos (by decide)
    have hj_eq : j = (j / B) * B + j % B := by
      have := Nat.div_add_mod j B; rw [Nat.mul_comm] at this; omega
    constructor
    · dsimp only [blockWire]; split_ifs <;> omega
    · dsimp only [varWire]; split_ifs <;> omega
  let blockTarget (p mask : Nat) : Finset (Fin n) :=
    Finset.univ.filter fun i =>
      p * b ≤ i.val ∧ i.val < (p + 1) * b ∧ mask.testBit (i.val - p * b) = true
  let C1 : F2LinearCircuit := ⟨n, 0, stage1, Fin.elim0⟩
  have hwfC1 : C1.WellFormed := ⟨fun o => Fin.elim0 o, hwf1⟩
  have hv_supp : ∀ p r, wireSupp C1 (varWire p r) =
      Finset.univ.filter fun i : Fin n => i.val = p * b + r := by
    intro p r; dsimp only [varWire]; split_ifs with hlt
    · rw [wireSupp_input C1 ⟨p * b + r, hlt⟩]; ext i; simp [Fin.ext_iff]
    · rw [wireSupp_zero]; ext i; simp only [Finset.notMem_empty, Finset.mem_filter,
        Finset.mem_univ, true_and, false_iff]; omega
  have hsupp_mask : ∀ p < q, ∀ mask < 2 ^ b, wireSupp C1 (blockWire p mask) = blockTarget p mask := by
    intro p hp mask
    induction mask using Nat.strongRecOn with
    | ind mask ih =>
        intro hmask
        by_cases hm0 : mask = 0
        · subst hm0; simp only [blockWire, ↓reduceIte, wireSupp_zero]; ext i; simp [blockTarget]
        · have hmp : 0 < mask := Nat.pos_of_ne_zero hm0
          let r := Nat.log 2 mask
          let u := mask - 2 ^ r
          have hpl : 2 ^ r ≤ mask := Nat.pow_log_le_self 2 hm0
          have hpu : mask < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) mask
          have hu_lt : u < 2 ^ r := by dsimp only [u]; rw [Nat.pow_succ, Nat.mul_two] at hpu; omega
          have hr_lt_b : r < b := by
            by_contra hge
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hge); omega
          let j := p * B + (mask - 1)
          have hj : j < stage1.length := by
            rw [hs1_len]
            have h1 : (p + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hdiv : j / B = p := by
            dsimp only [j]; rw [Nat.mul_comm p B, Nat.mul_add_div hB_pos,
              Nat.div_eq_of_lt (by omega : mask - 1 < B), Nat.add_zero]
          have hmod : j % B = mask - 1 := by
            dsimp only [j]; rw [Nat.mul_comm p B, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : mask - 1 < B)]
          have hg : C1.gates[j]'hj = ⟨blockWire p u, varWire p r⟩ := by
            have hsub_add : j % B + 1 = mask := by rw [hmod]; omega
            simp [C1, stage1, hdiv, hsub_add, r, u]
          have hu_supp := ih u (by omega) (by omega)
          have hdisj_j : Disjoint (wireSupp C1 (blockWire p u)) (wireSupp C1 (varWire p r)) := by
            rw [hu_supp, hv_supp, Finset.disjoint_left]; intro i h1 h2
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            rw [show i.val - p * b = r by omega, Nat.testBit_lt_two_pow hu_lt] at h1'
            exact absurd h1'.2.2 (by decide)
          have hgate_eq : wireSupp C1 (blockWire p mask) =
              wireSupp C1 (blockWire p u) ∪ wireSupp C1 (varWire p r) := by
            have hbw : blockWire p mask = 1 + C1.varCount + j := by
              dsimp only [blockWire, C1, j]; simp [hm0]; omega
            rw [hbw]; ext i
            simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            rw [wireVec_gate hwfC1 hj i, hg]
            have hnb : ¬ (C1.wireVec (blockWire p u) i = 1 ∧ C1.wireVec (varWire p r) i = 1) := by
              rintro ⟨hl, hr⟩
              exact Finset.disjoint_left.mp hdisj_j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
            rcases zmod2_eq_zero_or_one (C1.wireVec (blockWire p u) i) with hl | hl <;>
              rcases zmod2_eq_zero_or_one (C1.wireVec (varWire p r) i) with hr | hr
            · simp [hl, hr]
            · simp [hl, hr]
            · simp [hl, hr]
            · exact absurd ⟨hl, hr⟩ hnb
          rw [hgate_eq, hu_supp, hv_supp]; ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, blockTarget]
          have hbit_eq : ∀ d : Nat, mask.testBit d = (decide (d = r) || u.testBit d) := by
            intro d
            rw [show mask = 2 ^ r + u by dsimp only [u]; omega]
            rcases lt_trichotomy d r with hlt | rfl | hgt
            · rw [Nat.testBit_two_pow_add_gt hlt]
              simp [Nat.ne_of_lt hlt]
            · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu_lt]
            · have h1 : 2 ^ r + u < 2 ^ d := by
                have h2 : 2 ^ (r + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hgt
                rw [Nat.pow_succ, Nat.mul_two] at h2; omega
              have h2 : u < 2 ^ d := by omega
              rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
              simp [Nat.ne_of_gt hgt]
          constructor
          · rintro (⟨hlo, hhi, hbu⟩ | heq)
            · exact ⟨hlo, hhi, by rw [hbit_eq, hbu, Bool.or_true]⟩
            · refine ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              rw [show i.val - p * b = r by omega, hbit_eq]; simp
          · rintro ⟨hlo, hhi, hbm⟩
            rw [hbit_eq, Bool.or_eq_true, decide_eq_true_eq] at hbm
            exact hbm.elim (fun hdr => Or.inr (by omega)) (fun hbu => Or.inl ⟨hlo, hhi, hbu⟩)
  have hcf1 : ∀ j (hj : j < stage1.length),
      Disjoint (wireSupp C1 (stage1[j]'hj).lhs) (wireSupp C1 (stage1[j]'hj).rhs) := by
    intro j hj
    have hj' : j < q * B := hs1_len ▸ hj
    let p := j / B; let mask := j % B + 1; let r := Nat.log 2 mask; let u := mask - 2 ^ r
    have hp : p < q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hml : mask < 2 ^ b := by have := Nat.mod_lt j hB_pos; omega
    have hpl : 2 ^ r ≤ mask := Nat.pow_log_le_self 2 (by omega)
    have hpu : mask < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) mask
    have hu_lt : u < 2 ^ r := by dsimp only [u]; rw [Nat.pow_succ, Nat.mul_two] at hpu; omega
    have hg : stage1[j]'hj = ⟨blockWire p u, varWire p r⟩ := by simp [stage1, p, mask, r, u]
    rw [hg, hsupp_mask p hp u (by omega), hv_supp, Finset.disjoint_left]
    intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
    rw [show i.val - p * b = r by omega, Nat.testBit_lt_two_pow hu_lt] at h1'
    exact absurd h1'.2.2 (by decide)
  let rowBit (o : Fin m) (p : Fin q) (r : Fin b) : Bool :=
    if h : p.val * b + r.val < n then decide (M o ⟨p.val * b + r.val, h⟩ = 1) else false
  let rowMask (o : Fin m) (p : Fin q) : Nat := bitMask (rowBit o p)
  let rowWires : List (List Nat) :=
    (List.finRange m).map fun o => (List.finRange q).map fun p => blockWire p.val (rowMask o p)
  have hrows_lt : ∀ ws ∈ rowWires, ∀ w ∈ ws, w < 1 + n + stage1.length := by
    intro ws hws w hw
    simp only [rowWires, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨o, rfl⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with ⟨p, rfl⟩
    dsimp only [blockWire]; rw [hs1_len]; split_ifs with h0
    · omega
    · have hm : rowMask o p < 2 ^ b := bitMask_lt _
      have h1 : (p.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B p.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hrows_disj : ∀ ws ∈ rowWires, ws.Pairwise fun a c =>
      Disjoint (wireSupp C1 a) (wireSupp C1 c) := by
    intro ws hws
    simp only [rowWires, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨o, rfl⟩
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {p₁ p₂} _ _ hne => ?_) (List.nodup_finRange q)
    rw [hsupp_mask p₁.val p₁.isLt _ (bitMask_lt _), hsupp_mask p₂.val p₂.isLt _ (bitMask_lt _),
      Finset.disjoint_left]
    intro i h1 h2
    have hi1 := (Finset.mem_filter.mp h1).2; have hi2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have : (p₁.val + 1) * b ≤ p₂.val * b := Nat.mul_le_mul_right b h; omega
    · have : (p₂.val + 1) * b ≤ p₁.val * b := Nat.mul_le_mul_right b h; omega
  rcases foldManyRows_spec stage1 rowWires hwf1 hcf1 hrows_lt hrows_disj with
    ⟨_, hlen_res, hwf_res, hcf_res, hout_lt, hsupp_res⟩
  let res := foldManyRows n stage1 rowWires
  have hout_len_m : res.2.length = m := by
    have := foldManyRows_snd_length n stage1 rowWires
    simpa [res, rowWires] using this
  let C : F2LinearCircuit :=
    ⟨n, m, res.1, fun o => res.2[o.val]'(hout_len_m.symm ▸ o.isLt)⟩
  have hwfC : C.WellFormed := ⟨fun o => hout_lt _ (List.getElem_mem _), hwf_res⟩
  have hszC : C.size ≤ q * 2 ^ b + m * q := by
    have hms : (rowWires.map List.length).sum = m * q := by
      simp [rowWires, List.map_map, Function.comp_def, List.sum_replicate]
    have hB_le : q * B ≤ q * 2 ^ b := Nat.mul_le_mul_left q (by omega)
    dsimp only [F2LinearCircuit.size, C, res]; rw [hs1_len, hms] at hlen_res; omega
  refine ⟨C, hwfC, fun j hj => by exact hcf_res j hj, hszC, z2_eq_of_wireSupp_iff hwfC rfl rfl fun o i => ?_⟩
  change i ∈ gateSupp n res.1 (res.2[o.val]'(hout_len_m.symm ▸ o.isLt)) ↔ _
  have hidx : o.val < rowWires.length := by
    rw [List.length_map, List.length_finRange]; exact o.isLt
  rw [hsupp_res o.val hidx]
  have hrow_eq : rowWires[o.val]'hidx = (List.finRange q).map fun p => blockWire p.val (rowMask o p) := by
    simp [rowWires]
  rw [hrow_eq, List.map_map, mem_foldr_union_iff]
  simp only [Function.comp_apply, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    change i ∈ wireSupp C1 (blockWire p.val (rowMask o p)) at hp
    rw [hsupp_mask p.val p.isLt _ (bitMask_lt _)] at hp
    have hp' := (Finset.mem_filter.mp hp).2
    let r : Fin b := ⟨i.val - p.val * b, by rw [Nat.add_mul, Nat.one_mul] at hp'; omega⟩
    have hpr : p.val * b + r.val = i.val := by dsimp only [r]; omega
    have htb : (rowMask o p).testBit r.val = rowBit o p r := bitMask_testBit _ _
    rw [htb] at hp'
    dsimp only [rowBit] at hp'
    have hlt : p.val * b + r.val < n := hpr ▸ i.isLt
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hp'
    exact (show (⟨p.val * b + r.val, hlt⟩ : Fin n) = i from Fin.ext hpr) ▸ hp'.2.2
  · intro hM
    have hqb : n ≤ q * b := by
      dsimp only [q]; have := Nat.div_add_mod (n + b - 1) b
      have hm := Nat.mod_lt (n + b - 1) (by omega : 0 < b); rw [Nat.mul_comm] at this; omega
    let p : Fin q := ⟨i.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le i.isLt hqb)⟩
    let r : Fin b := ⟨i.val % b, Nat.mod_lt _ (by omega)⟩
    have hpr : p.val * b + r.val = i.val := by
      have := Nat.div_add_mod i.val b; dsimp only [p, r]; rw [Nat.mul_comm]; omega
    refine ⟨p, ?_⟩
    change i ∈ wireSupp C1 (blockWire p.val (rowMask o p))
    rw [hsupp_mask p.val p.isLt _ (bitMask_lt _)]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
    rw [show i.val - p.val * b = r.val by omega, bitMask_testBit]
    dsimp only [rowBit]
    have hlt : p.val * b + r.val < n := hpr ▸ i.isLt
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
    exact (show (⟨p.val * b + r.val, hlt⟩ : Fin n) = i from Fin.ext hpr).symm ▸ hM

/-- **Constructive Row-Strip Bucket Lupanov (`Thm 2` Dual, Fan-in-2 Cancellation-Free):**
For every `m × n` matrix `M` over `𝔽₂` and strip height `1 ≤ b` (`q = (m + b - 1) / b`), there
exists a well-formed **cancellation-free** `F2LinearCircuit` computing `M` with size at most
`q * (n + b * 2 ^ b)`. -/
theorem bf13_lupanov_row_cf {m n b : Nat} (hb : 1 ≤ b)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ C : F2LinearCircuit, C.WellFormed ∧ IsCancellationFree C ∧
      C.size ≤ ((m + b - 1) / b) * (n + b * 2 ^ b) ∧
      C.ComputesMatrix M := by
  let q := (m + b - 1) / b
  have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  let colBit (p : Fin q) (j : Fin n) (r : Fin b) : Bool :=
    if h : p.val * b + r.val < m then decide (M ⟨p.val * b + r.val, h⟩ j = 1) else false
  let colPat (p : Fin q) (j : Fin n) : Nat := bitMask (colBit p j)
  let bucketLists : List (List Nat) :=
    (List.finRange (q * 2 ^ b)).map fun idx =>
      let p : Fin q := ⟨idx.val / 2 ^ b, Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ idx.isLt)⟩
      ((List.finRange n).filter fun j => decide (colPat p j = idx.val % 2 ^ b)).map fun j => 1 + j.val
  have hb_lt : ∀ ws ∈ bucketLists, ∀ w ∈ ws, w < 1 + n + ([] : List F2LinGate).length := by
    intro ws hws w hw
    simp only [bucketLists, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨idx, rfl⟩
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hw
    rcases hw with ⟨j, _, rfl⟩; simp
  have hb_disj : ∀ ws ∈ bucketLists, ws.Pairwise fun a c =>
      Disjoint (gateSupp n [] a) (gateSupp n [] c) := by
    intro ws hws
    simp only [bucketLists, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨idx, rfl⟩
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {j₁ j₂} _ _ hne => ?_) ((List.nodup_finRange n).filter _)
    dsimp only [gateSupp]
    rw [wireSupp_input, wireSupp_input, Finset.disjoint_singleton]; exact hne
  rcases foldManyRows_spec [] bucketLists (fun _ h => by simp at h) (fun _ h => by simp at h)
    hb_lt hb_disj with ⟨_, hlen1, hwf1, hcf1, hout1_lt, hsupp1⟩
  let r1 := foldManyRows n [] bucketLists
  have hout1_len_eq : r1.2.length = q * 2 ^ b := by
    have := foldManyRows_snd_length n [] bucketLists
    simpa [r1, bucketLists] using this
  have hbucket_sum : (bucketLists.map List.length).sum = q * n := by
    let fLen (idx : Fin (q * 2 ^ b)) : Nat :=
      ((List.finRange n).filter fun j =>
        decide (colPat ⟨idx.val / 2 ^ b,
          Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ idx.isLt)⟩ j = idx.val % 2 ^ b)).length
    have hsum_eq : (bucketLists.map List.length).sum = ∑ idx : Fin (q * 2 ^ b), fLen idx := by
      rw [Fin.sum_univ_def]
      simp only [bucketLists, List.map_map, Function.comp_def, List.length_map, fLen]
    rw [hsum_eq, ← Fintype.sum_equiv (finProdFinEquiv (m := q) (n := 2 ^ b)) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ p : Fin q, (∑ u : Fin (2 ^ b), fLen (finProdFinEquiv (p, u))) = n := by
      intro p
      have hsimp : ∀ u : Fin (2 ^ b), fLen (finProdFinEquiv (p, u)) =
          ((Finset.univ : Finset (Fin n)).filter fun j => colPat p j = u.val).card := by
        intro u
        have hval : (finProdFinEquiv (p, u)).val = 2 ^ b * p.val + u.val := by
          simp [finProdFinEquiv]; ring
        have hdiv : (finProdFinEquiv (p, u)).val / 2 ^ b = p.val := by
          rw [hval, Nat.mul_add_div h2b_pos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
        have hmod : (finProdFinEquiv (p, u)).val % 2 ^ b = u.val := by
          rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        have hp_eq : (⟨(finProdFinEquiv (p, u)).val / 2 ^ b,
            Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ (finProdFinEquiv (p, u)).isLt)⟩ : Fin q) = p :=
          Fin.ext hdiv
        dsimp only [fLen]
        simp only [hp_eq, hmod]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        congr 1; ext j; simp
      simp_rw [hsimp]
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin (2 ^ b))))
        (f := fun j => (⟨colPat p j, bitMask_lt _⟩ : Fin (2 ^ b))) (fun _ _ => Finset.mem_univ _)
      have hcard_n : (Finset.univ : Finset (Fin n)).card = n := by simp
      rw [hcard_n] at hpart
      exact (Finset.sum_congr rfl fun u _ => by congr 1; ext j; simp [Fin.ext_iff]).trans hpart.symm
    simp_rw [hinner]; simp
  let bWire (p : Fin q) (u : Fin (2 ^ b)) : Nat :=
    r1.2[p.val * 2 ^ b + u.val]'(by
      rw [hout1_len_eq]
      have h1 : (p.val + 1) * 2 ^ b ≤ q * 2 ^ b := Nat.mul_le_mul_right _ p.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega)
  have hbWire_supp : ∀ (p : Fin q) (u : Fin (2 ^ b)),
      gateSupp n r1.1 (bWire p u) =
        Finset.univ.filter fun j : Fin n => colPat p j = u.val := by
    intro p u
    have hidx : p.val * 2 ^ b + u.val < bucketLists.length := by
      simp only [bucketLists, List.length_map, List.length_finRange]
      have h1 : (p.val + 1) * 2 ^ b ≤ q * 2 ^ b := Nat.mul_le_mul_right _ p.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    dsimp only [bWire]; rw [hsupp1 (p.val * 2 ^ b + u.val) hidx]
    have hdiv : (p.val * 2 ^ b + u.val) / 2 ^ b = p.val := by
      rw [Nat.mul_comm p.val (2 ^ b), Nat.mul_add_div h2b_pos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    have hmod : (p.val * 2 ^ b + u.val) % 2 ^ b = u.val := by
      rw [Nat.mul_comm p.val (2 ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    have hbl : bucketLists[p.val * 2 ^ b + u.val]'hidx =
        ((List.finRange n).filter fun j => decide (colPat p j = u.val)).map fun j => 1 + j.val := by
      simp only [bucketLists, List.getElem_map, List.getElem_finRange]
      congr 1; apply List.filter_congr; intro j _
      simp only [Fin.val_cast, hmod]
      rw [show (⟨(p.val * 2 ^ b + u.val) / 2 ^ b, _⟩ : Fin q) = p from Fin.ext hdiv]
    rw [hbl, List.map_map]; ext j; rw [mem_foldr_union_iff]
    simp only [Function.comp_apply, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, gateSupp, wireSupp_input, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ]
    exact ⟨fun ⟨j', hj', h⟩ => by subst h; exact hj', fun hj => ⟨j, hj, rfl⟩⟩
  have hqb_m : m ≤ q * b := by
    dsimp only [q]; have := Nat.div_add_mod (m + b - 1) b
    have hm := Nat.mod_lt (m + b - 1) (by omega : 0 < b); rw [Nat.mul_comm] at this; omega
  let rowBucketLists : List (List Nat) :=
    (List.finRange m).map fun o =>
      let p : Fin q := ⟨o.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ((List.finRange (2 ^ b)).filter fun u => u.val.testBit (o.val % b)).map fun u => bWire p u
  have hr2_lt : ∀ ws ∈ rowBucketLists, ∀ w ∈ ws, w < 1 + n + r1.1.length := by
    intro ws hws w hw
    simp only [rowBucketLists, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨o, rfl⟩
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hw
    rcases hw with ⟨u, _, rfl⟩; exact hout1_lt _ (List.getElem_mem _)
  have hr2_disj : ∀ ws ∈ rowBucketLists, ws.Pairwise fun a c =>
      Disjoint (gateSupp n r1.1 a) (gateSupp n r1.1 c) := by
    intro ws hws
    simp only [rowBucketLists, List.mem_map, List.mem_finRange, true_and] at hws
    rcases hws with ⟨o, rfl⟩
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {u₁ u₂} _ _ hne => ?_) ((List.nodup_finRange (2 ^ b)).filter _)
    rw [hbWire_supp, hbWire_supp, Finset.disjoint_left]; intro j h1 h2
    exact hne (Fin.ext (by have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega))
  rcases foldManyRows_spec r1.1 rowBucketLists hwf1 hcf1 hr2_lt hr2_disj with
    ⟨_, hlen2, hwf2, hcf2, hout2_lt, hsupp2⟩
  let r2 := foldManyRows n r1.1 rowBucketLists
  have hout2_len_m : r2.2.length = m := by
    have := foldManyRows_snd_length n r1.1 rowBucketLists
    simpa [r2, rowBucketLists] using this
  let C : F2LinearCircuit :=
    ⟨n, m, r2.1, fun o => r2.2[o.val]'(hout2_len_m.symm ▸ o.isLt)⟩
  have hwfC : C.WellFormed := ⟨fun o => hout2_lt _ (List.getElem_mem _), hwf2⟩
  have hlen2_sum : (rowBucketLists.map List.length).sum ≤ m * 2 ^ b := by
    have hsum_le : ∀ (L : List Nat) (K : Nat), (∀ x ∈ L, x ≤ K) → L.sum ≤ L.length * K := by
      intro L K; induction L with
      | nil => intro _; simp
      | cons a L ih =>
          intro h; simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := h a List.mem_cons_self; have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); omega
    have h := hsum_le (rowBucketLists.map List.length) (2 ^ b) fun x hx => by
      simp only [rowBucketLists, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨_, ⟨o, rfl⟩, rfl⟩
      rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    simpa [rowBucketLists] using h
  have hszC : C.size ≤ q * (n + b * 2 ^ b) := by
    dsimp only [F2LinearCircuit.size, C, r2]
    have hmqb : m * 2 ^ b ≤ q * (b * 2 ^ b) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hqb_m
    have hlen1' : r1.1.length ≤ q * n := by
      dsimp only [r1]; rw [hbucket_sum, List.length_nil, Nat.zero_add] at hlen1; exact hlen1
    rw [Nat.mul_add]; omega
  refine ⟨C, hwfC, fun j hj => by exact hcf2 j hj, hszC, z2_eq_of_wireSupp_iff hwfC rfl rfl fun o j => ?_⟩
  change j ∈ gateSupp n r2.1 (r2.2[o.val]'(hout2_len_m.symm ▸ o.isLt)) ↔ _
  have hidx : o.val < rowBucketLists.length := by
    rw [List.length_map, List.length_finRange]; exact o.isLt
  rw [hsupp2 o.val hidx]
  let p : Fin q := ⟨o.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le o.isLt hqb_m)⟩
  let r : Fin b := ⟨o.val % b, Nat.mod_lt _ (by omega)⟩
  have hrl : rowBucketLists[o.val]'hidx =
      ((List.finRange (2 ^ b)).filter fun u => u.val.testBit r.val).map fun u => bWire p u := by
    simp [rowBucketLists, p, r]
  rw [hrl, List.map_map, mem_foldr_union_iff]
  simp only [Function.comp_apply, List.mem_filter, List.mem_finRange, true_and]
  have hpr : p.val * b + r.val = o.val := by
    have := Nat.div_add_mod o.val b; dsimp only [p, r]; rw [Nat.mul_comm]; omega
  constructor
  · rintro ⟨u, hutb, hj⟩
    rw [hbWire_supp] at hj
    have hcp := (Finset.mem_filter.mp hj).2
    rw [← hcp, bitMask_testBit] at hutb
    dsimp only [colBit] at hutb
    have hlt : p.val * b + r.val < m := hpr ▸ o.isLt
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hutb
    exact (show (⟨p.val * b + r.val, hlt⟩ : Fin m) = o from Fin.ext hpr) ▸ hutb
  · intro hM
    let u : Fin (2 ^ b) := ⟨colPat p j, bitMask_lt _⟩
    refine ⟨u, ?_, by rw [hbWire_supp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    dsimp only [u]; rw [bitMask_testBit]; dsimp only [colBit]
    have hlt : p.val * b + r.val < m := hpr ▸ o.isLt
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
    exact (show (⟨p.val * b + r.val, hlt⟩ : Fin m) = o from Fin.ext hpr).symm ▸ hM

/-- **Direct Depth-1 `XORCircuit` for Any `m × n` Matrix (`wireCount ≤ m * n`):**
Instantiates `GKPV12.XORCircuit.ofBipartite` on `z2MatToBool M`. -/
theorem bf13_depth1_xor_circuit {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ C : XORCircuit n m (n + m),
      C.HasDepth 1 ∧ C.wireCount ≤ m * n ∧
      ∀ (x : Fin n → ZMod 2) (o : Fin m), C.evalZ2 x o = M.mulVec x o := by
  let B : Fin m → Fin n → Bool := fun o i => z2ToBool (M o i)
  refine ⟨XORCircuit.ofBipartite B, XORCircuit.ofBipartite_hasDepth B, ?_, ?_⟩
  · rw [XORCircuit.ofBipartite_wireCount]
    calc ∑ o : Fin m, ∑ i : Fin n, (if B o i = true then 1 else 0)
        ≤ ∑ _o : Fin m, ∑ _i : Fin n, 1 := Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = m * n := by simp
  · intro x o
    rw [XORCircuit.ofBipartite_evalZ2]
    dsimp only [Matrix.mulVec, dotProduct, B]
    apply Finset.sum_congr rfl; intro i _
    rcases zmod2_eq_zero_or_one (M o i) with hm | hm <;> simp [hm, z2ToBool_eq_true_iff]

/-- **Constructive Depth-2 Column-Block Lupanov (`Thm 8`, Unbounded Fan-in `XORCircuit`):**
Built directly as the composition of two depth-1 bipartite `XORCircuit`s (`ofBipartite.comp`),
yielding a depth-2 `XORCircuit n m N` computing `M` with at most `q * b * 2 ^ b + m * q` wires. -/
theorem bf13_lupanov_depth2_col {m n b : Nat} (hb : 1 ≤ b)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ (N : Nat) (C : XORCircuit n m N),
      C.HasDepth 2 ∧
      C.wireCount ≤ ((n + b - 1) / b) * b * 2 ^ b + m * ((n + b - 1) / b) ∧
      ∀ (x : Fin n → ZMod 2) (o : Fin m), C.evalZ2 x o = M.mulVec x o := by
  let q := (n + b - 1) / b
  have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hqb : n ≤ q * b := by
    dsimp only [q]; have := Nat.div_add_mod (n + b - 1) b
    have hm := Nat.mod_lt (n + b - 1) (by omega : 0 < b); rw [Nat.mul_comm] at this; omega
  let rowBit (o : Fin m) (p : Fin q) (r : Fin b) : Bool :=
    if h : p.val * b + r.val < n then decide (M o ⟨p.val * b + r.val, h⟩ = 1) else false
  let rowMask (o : Fin m) (p : Fin q) : Nat := bitMask (rowBit o p)
  -- Layer 1 (`n → q * 2^b`): vertex `(p, mask)` sums input bits in block `p` selected by `mask`.
  let L1 : Fin (q * 2 ^ b) → Fin n → Bool := fun v i =>
    let p := v.val / 2 ^ b
    let mask := v.val % 2 ^ b
    decide (p * b ≤ i.val ∧ i.val < (p + 1) * b ∧ mask.testBit (i.val - p * b) = true)
  -- Layer 2 (`q * 2^b → m`): output `o` sums `(p, rowMask o p)` over all `p : Fin q`.
  let L2 : Fin m → Fin (q * 2 ^ b) → Bool := fun o v =>
    let p : Fin q := ⟨v.val / 2 ^ b, Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ v.isLt)⟩
    decide (v.val % 2 ^ b = rowMask o p)
  let C1 := XORCircuit.ofBipartite L1
  let C2 := XORCircuit.ofBipartite L2
  refine ⟨(n + q * 2 ^ b) + (q * 2 ^ b + m), C1.comp C2,
    C1.comp_hasDepth C2 (XORCircuit.ofBipartite_hasDepth L1) (XORCircuit.ofBipartite_hasDepth L2),
    ?_, ?_⟩
  · rw [C1.comp_wireCount C2, XORCircuit.ofBipartite_wireCount, XORCircuit.ofBipartite_wireCount]
    have h1 : (∑ v : Fin (q * 2 ^ b), ∑ i : Fin n, if L1 v i = true then 1 else 0) ≤
        q * b * 2 ^ b := by
      have hver : ∀ v : Fin (q * 2 ^ b), (∑ i : Fin n, if L1 v i = true then 1 else 0) ≤ b := by
        intro v
        let p := v.val / 2 ^ b
        rw [← Finset.card_filter]
        let S := Finset.univ.filter fun i : Fin n => L1 v i = true
        have hcard : Fintype.card S ≤ Fintype.card (Fin b) := by
          refine Fintype.card_le_of_injective (fun x : S =>
            ⟨x.1.val - p * b, by
              have hx := (Finset.mem_filter.mp x.2).2
              simp only [L1, decide_eq_true_eq] at hx
              dsimp only [p]; rw [Nat.add_mul, Nat.one_mul] at hx; omega⟩) fun a c h => by
            have ha := (Finset.mem_filter.mp a.2).2
            have hc := (Finset.mem_filter.mp c.2).2
            simp only [L1, decide_eq_true_eq] at ha hc
            have hv := congrArg Fin.val h; dsimp only [p] at hv ⊢
            exact Subtype.ext (Fin.ext (by omega))
        rw [Fintype.card_coe, Fintype.card_fin] at hcard
        exact hcard
      calc ∑ v : Fin (q * 2 ^ b), ∑ i : Fin n, (if L1 v i = true then 1 else 0)
          ≤ ∑ _v : Fin (q * 2 ^ b), b := Finset.sum_le_sum fun v _ => hver v
        _ = q * b * 2 ^ b := by simp; ring
    have h2 : (∑ o : Fin m, ∑ v : Fin (q * 2 ^ b), if L2 o v = true then 1 else 0) ≤ m * q := by
      have horow : ∀ o : Fin m, (∑ v : Fin (q * 2 ^ b), if L2 o v = true then 1 else 0) ≤ q := by
        intro o
        rw [← Finset.card_filter]
        let S := Finset.univ.filter fun v : Fin (q * 2 ^ b) => L2 o v = true
        have hcard : Fintype.card S ≤ Fintype.card (Fin q) := by
          refine Fintype.card_le_of_injective (fun x : S =>
            ⟨x.1.val / 2 ^ b, Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ x.1.isLt)⟩)
            fun a c h => by
              have ha := (Finset.mem_filter.mp a.2).2
              have hc := (Finset.mem_filter.mp c.2).2
              simp only [L2, decide_eq_true_eq] at ha hc
              have hdv : a.1.val / 2 ^ b = c.1.val / 2 ^ b := congrArg Fin.val h
              have hmod : a.1.val % 2 ^ b = c.1.val % 2 ^ b := by
                rw [ha, hc]; exact congrArg (rowMask o) (Fin.ext hdv)
              exact Subtype.ext (Fin.ext (by
                rw [← Nat.div_add_mod a.1.val (2 ^ b), ← Nat.div_add_mod c.1.val (2 ^ b),
                  hdv, hmod]))
        rw [Fintype.card_coe, Fintype.card_fin] at hcard
        exact hcard
      calc ∑ o : Fin m, ∑ v : Fin (q * 2 ^ b), (if L2 o v = true then 1 else 0)
          ≤ ∑ _o : Fin m, q := Finset.sum_le_sum fun o _ => horow o
        _ = m * q := by simp
    exact Nat.add_le_add h1 h2
  · intro x o
    rw [C1.comp_evalZ2 C2 x o]
    dsimp only [C1, C2]
    rw [XORCircuit.ofBipartite_evalZ2]
    simp_rw [XORCircuit.ofBipartite_evalZ2]
    rw [← Fintype.sum_equiv (finProdFinEquiv (m := q) (n := 2 ^ b)) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hcollapse : ∀ p : Fin q,
        (∑ u : Fin (2 ^ b),
          if L2 o (finProdFinEquiv (p, u)) = true then
            ∑ i : Fin n, if L1 (finProdFinEquiv (p, u)) i = true then x i else 0
          else 0) =
        ∑ i : Fin n,
          if p.val * b ≤ i.val ∧ i.val < (p.val + 1) * b ∧
             (rowMask o p).testBit (i.val - p.val * b) = true
          then x i else 0 := by
      intro p
      let u₀ : Fin (2 ^ b) := ⟨rowMask o p, bitMask_lt _⟩
      have hdiv : ∀ u : Fin (2 ^ b), (finProdFinEquiv (p, u)).val / 2 ^ b = p.val := fun u => by
        have hv : (finProdFinEquiv (p, u)).val = 2 ^ b * p.val + u.val := by
          simp [finProdFinEquiv]; ring
        rw [hv, Nat.mul_add_div h2b_pos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
      have hmod : ∀ u : Fin (2 ^ b), (finProdFinEquiv (p, u)).val % 2 ^ b = u.val := fun u => by
        have hv : (finProdFinEquiv (p, u)).val = 2 ^ b * p.val + u.val := by
          simp [finProdFinEquiv]; ring
        rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
      rw [Finset.sum_eq_single u₀]
      · have hp_eq : (⟨(finProdFinEquiv (p, u₀)).val / 2 ^ b,
            Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ (finProdFinEquiv (p, u₀)).isLt)⟩ :
            Fin q) = p := Fin.ext (hdiv u₀)
        have hL2 : L2 o (finProdFinEquiv (p, u₀)) = true := by
          dsimp only [L2]; simp only [hp_eq, hmod u₀, decide_eq_true_eq]; rfl
        simp only [hL2, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ =>
          if_congr (by simp only [L1, hdiv u₀, hmod u₀, u₀, decide_eq_true_eq]) rfl rfl
      · intro u _ hne
        have hp_eq : (⟨(finProdFinEquiv (p, u)).val / 2 ^ b,
            Nat.div_lt_of_lt_mul (Nat.mul_comm q (2 ^ b) ▸ (finProdFinEquiv (p, u)).isLt)⟩ :
            Fin q) = p := Fin.ext (hdiv u)
        have hL2 : L2 o (finProdFinEquiv (p, u)) ≠ true := by
          intro heq
          dsimp only [L2] at heq
          simp only [hp_eq, hmod u, decide_eq_true_eq] at heq
          exact hne (Fin.ext heq)
        simp [hL2]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    simp_rw [hcollapse]
    rw [Finset.sum_comm]
    dsimp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro i _
    let p₀ : Fin q := ⟨i.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let r₀ : Fin b := ⟨i.val % b, Nat.mod_lt _ (by omega)⟩
    have hpr : p₀.val * b + r₀.val = i.val := by
      have := Nat.div_add_mod i.val b; dsimp only [p₀, r₀]; rw [Nat.mul_comm]; omega
    rw [Finset.sum_eq_single p₀]
    · have hlo : p₀.val * b ≤ i.val := by omega
      have hhi : i.val < (p₀.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [show i.val - p₀.val * b = r₀.val by omega, bitMask_testBit]
      dsimp only [rowBit]
      have hlt : p₀.val * b + r₀.val < n := hpr ▸ i.isLt
      simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
      rw [show (⟨p₀.val * b + r₀.val, hlt⟩ : Fin n) = i from Fin.ext hpr]
      rcases zmod2_eq_zero_or_one (M o i) with hm | hm <;> simp [hlo, hhi, hm]
    · intro p _ hne
      have hnot : ¬ (p.val * b ≤ i.val ∧ i.val < (p.val + 1) * b) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have := Nat.mul_le_mul_right b h
          rw [Nat.succ_mul] at this; rw [Nat.add_mul, Nat.one_mul] at h2; omega
        · have := Nat.mul_le_mul_right b h
          rw [Nat.succ_mul] at this; have := r₀.isLt; omega
      simp only [ite_eq_right_iff]
      intro h1; exact absurd ⟨h1.1, h1.2.1⟩ hnot
    · intro h; exact absurd (Finset.mem_univ p₀) h

/-- **Constructive Depth-2 Row-Block Lupanov (`Thm 8` Dual via `GKPV12.XORCircuit.transpose`):**
Transposing `bf13_lupanov_depth2_col` on `Mᵀ` yields a depth-2 `XORCircuit n m N` computing `M`
with at most `((m + b - 1) / b) * b * 2 ^ b + n * ((m + b - 1) / b)` wires. -/
theorem bf13_lupanov_depth2_row {m n b : Nat} (hb : 1 ≤ b)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ (N : Nat) (C : XORCircuit n m N),
      C.HasDepth 2 ∧
      C.wireCount ≤ ((m + b - 1) / b) * b * 2 ^ b + n * ((m + b - 1) / b) ∧
      ∀ (x : Fin n → ZMod 2) (o : Fin m), C.evalZ2 x o = M.mulVec x o := by
  rcases bf13_lupanov_depth2_col hb Mᵀ with ⟨N, CT, hdep, hwc, hcompT⟩
  refine ⟨N, CT.transpose, CT.transpose_hasDepth hdep, by rwa [CT.transpose_wireCount], ?_⟩
  intro x o
  let eo : Fin m → ZMod 2 := fun r => if r = o then 1 else 0
  have hdot := CT.transpose_dot_eq eo x
  have hlhs : (∑ j : Fin n, CT.evalZ2 eo j * x j) = M.mulVec x o := by
    simp_rw [hcompT eo]; dsimp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro j _
    congr 1; rw [Finset.sum_eq_single o]
    · simp [eo]
    · intro r _ hr; simp [eo, hr]
    · intro h; exact absurd (Finset.mem_univ o) h
  have hrhs : (∑ r : Fin m, eo r * CT.transpose.evalZ2 x r) = CT.transpose.evalZ2 x o := by
    rw [Finset.sum_eq_single o]
    · simp [eo]
    · intro r _ hr; simp [eo, hr]
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [← hrhs, ← hdot, hlhs]

end PNP.BF13CancellationFreeXORCore
