/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Weight Threshold Circuits, Wires, Restrictions, and the `PARITY` Base Cases

This module sets up the circuit model used in the Impagliazzo–Paturi–Saks wire lower bound
development (*Size-depth tradeoffs for threshold circuits*, STOC 1993 pp. 196–204 and
*SIAM J. Comput.* 26(3):693–707, 1997). It also proves the depth-one and depth-two facts about
`PARITY` that anchor that development.

1. **Circuit model (`Section 1`).** A `Circuit n` is a list of linear threshold gates over
   `n` Boolean inputs. Gate `j` fires when `thr ≤ ∑ wᵢ · uᵢ`, where every weight `wᵢ : Int`
   is an arbitrary integer: the model imposes no bound on weight magnitude. A wire source is
   either an input `x_i` or an earlier gate. The model counts total wires (`Circuit.wires`),
   gates (`Circuit.size`), and the longest input-to-output path (`Circuit.depth`). Evaluation
   and depth both use one prefix scan (`scanGates`); `scanGates_sim` turns a per-gate
   simulation step into a statement about whole circuits.
2. **Rewiring and restrictions (`Section 2`).** `rewire` replaces each wire source by a source
   of a new circuit or by a literal (`Lit`: a constant, `y_j`, or `¬y_j`). Literal sources are
   absorbed into the gate threshold, so rewiring never adds wires (`rewire_wires_le`) and
   keeps every gate. A restriction `σ : Fin n → Lit m` substitutes literals for the inputs
   (`restrict`), and `restrict_eval` proves that `restrict C σ` computes `C ∘ σ`.
3. **`PARITY` under restrictions (`Section 3`).** If each free variable occurs exactly once
   among the substituted literals (`IsParityRestriction`), then `PARITY_n ∘ σ` equals
   `PARITY_m` XOR a constant bit (`parity_restrict`).
4. **Base cases and sharpness (`Section 4`).** A circuit of depth at most one computes a single
   threshold function of its inputs. For `n ≥ 2` no such circuit computes `PARITY_n` or its
   negation (`parity_not_single_threshold_gate`, `depth_le_one_not_parity`); the proof
   compares the four corners `00`, `10`, `01`, `11` of a two-dimensional face. Every circuit
   computing `PARITY_n ⊕ b` has at least `n` wires (`parity_wires_ge`). Finally,
   `parity_depth2_linear_gates` builds a depth-two circuit for `PARITY_n` with `n + 1` gates
   and `n ^ 2 + n` wires: the bottom gates compute `[∑ x ≥ k]` for `k = 1, …, n`, and the
   output gate takes their alternating `±1` sum.

The fourth item shows that the cost of `PARITY` at depth two lies in its wires, not its gates.
The Impagliazzo–Paturi–Saks theorem makes this precise: at every fixed depth `d`, `PARITY_n`
needs `n^{1 + ε(d)}` wires even though `n + 1` gates suffice at depth two. The companion
modules `PNP.IPSWireEliminationSwitching`, `PNP.IPSSuperlinearTC0WireLowerBound`, and
`PNP.TC0WireVsGateFrontierAtlas` build on the definitions here.

## Attribution and Prior Art

The circuit model follows the standard arbitrary-weight linear threshold circuit definition
(Pippenger, *IEEE Trans. Comput.* 1987; Siu–Roychowdhury–Kailath, *IEEE Trans. Inf. Theory*
1991). The depth-two `PARITY` circuit is the classical symmetric-function construction (see
Siu–Roychowdhury–Kailath). Related Lean 4 formalizations of threshold circuits appear in
`cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/TC0/*` and the weighted
threshold development), which inspired the separation between wire sources and gates here.

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.ThresholdGateRestrictionCore

/-! ## Section 1: The Arbitrary-Weight Threshold Circuit Model -/

/-- A wire source in a circuit over `n` inputs: either the input variable `x_i` or the output
of gate number `j`. A reference to a gate that does not precede the reading gate is
*dangling* and reads as `false`. -/
inductive Src (n : Nat) : Type where
  -- The input variable `x_i`.
  | input : Fin n → Src n
  -- The output of gate number `j`.
  | gate : Nat → Src n
  deriving DecidableEq

/-- A linear threshold gate with arbitrary integer weights. Each wire is a pair
`(source, weight)`. The gate fires when `thr ≤ ∑ weight · [source]`. -/
structure Gate (n : Nat) : Type where
  -- The incoming wires with their integer weights.
  wires : List (Src n × Int)
  -- The integer firing threshold.
  thr : Int

/-- An arbitrary-weight threshold circuit over `n` inputs: gates listed in topological order
together with the index of the output gate. -/
structure Circuit (n : Nat) : Type where
  -- The gates, in evaluation order.
  gates : List (Gate n)
  -- The index of the output gate.
  out : Nat

section Scan

variable {α : Type} {n : Nat}

/-- Prefix scan over a gate list: the value of gate `j` is `f acc g_j`, where `acc` lists the
values already computed for gates `0, …, j - 1`. Both evaluation and depth use this scan. -/
def scanGates (f : List α → Gate n → α) (gs : List (Gate n)) : List α :=
  gs.foldl (fun acc g => acc ++ [f acc g]) []

/-- Unfolding `scanGates` at a final gate. -/
theorem scanGates_append (f : List α → Gate n → α) (gs : List (Gate n)) (g : Gate n) :
    scanGates f (gs ++ [g]) = scanGates f gs ++ [f (scanGates f gs) g] := by
  simp [scanGates, List.foldl_append]

/-- The scan produces exactly one value per gate. -/
theorem length_scanGates (f : List α → Gate n → α) (gs : List (Gate n)) :
    (scanGates f gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [scanGates_append, ih]

/-- The scan of a prefix is the corresponding prefix of the scan. -/
theorem scanGates_take (f : List α → Gate n → α) (gs : List (Gate n)) (k : Nat) :
    scanGates f (gs.take k) = (scanGates f gs).take k := by
  induction gs using List.reverseRecOn generalizing k with
  | nil => simp [scanGates]
  | append_singleton gs g ih =>
    rw [scanGates_append]
    by_cases hk : k ≤ gs.length
    · rw [List.take_append_of_le_length hk, ih,
        List.take_append_of_le_length (by rw [length_scanGates]; exact hk)]
    · rw [Nat.not_le] at hk
      have h1 : (gs ++ [g]).take k = gs ++ [g] := by
        apply List.take_of_length_le; simp; omega
      have h2 : (scanGates f gs ++ [f (scanGates f gs) g]).take k =
          scanGates f gs ++ [f (scanGates f gs) g] := by
        apply List.take_of_length_le; simp [length_scanGates]; omega
      rw [h1, h2, scanGates_append]

/-- Reading entry `i < k` of a scan is unaffected by truncating the gate list to length `k`. -/
theorem getD_scanGates_take (f : List α → Gate n → α) (gs : List (Gate n)) {i k : Nat}
    (hik : i < k) (a : α) :
    (scanGates f (gs.take k)).getD i a = (scanGates f gs).getD i a := by
  rw [scanGates_take]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [hik]

/-- Entry `j` of a scan is `f` applied to the scan prefix of length `j` and gate `j`. -/
theorem getD_scanGates (f : List α → Gate n → α) (gs : List (Gate n)) {j : Nat}
    (hj : j < gs.length) (a : α) :
    (scanGates f gs).getD j a = f ((scanGates f gs).take j) gs[j] := by
  have hsplit : gs.take (j + 1) = gs.take j ++ [gs[j]] := List.take_succ_eq_append_getElem hj
  have h := getD_scanGates_take f gs (Nat.lt_succ_self j) a
  rw [hsplit, scanGates_append] at h
  rw [← h, scanGates_take]
  have hlen : ((scanGates f gs).take j).length = j := by
    simp [length_scanGates]; omega
  simp [List.getD_eq_getElem?_getD, hlen]

/-- **Scan simulation.** Suppose that at every gate `j`, whenever the two prefix scans agree
(under `R`) below `j`, the new entries also satisfy `R`. Then every entry of the two scans
satisfies `R`. The step hypothesis receives the actual prefixes, so it may use facts about the
original scan. -/
theorem scanGates_sim {β : Type} {m : Nat} (f : List α → Gate n → α) (f' : List β → Gate m → β)
    (gs : List (Gate n)) (gs' : List (Gate m)) (hlen : gs'.length = gs.length)
    (a0 : α) (b0 : β) (R : Nat → α → β → Prop)
    (hstep : ∀ j (hj : j < gs.length),
      (∀ i < j, R i ((scanGates f gs).getD i a0) ((scanGates f' gs').getD i b0)) →
      R j (f ((scanGates f gs).take j) gs[j])
        (f' ((scanGates f' gs').take j) (gs'[j]'(hlen ▸ hj)))) :
    ∀ i < gs.length, R i ((scanGates f gs).getD i a0) ((scanGates f' gs').getD i b0) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [getD_scanGates f gs hi, getD_scanGates f' gs' (hlen ▸ hi)]
    exact hstep i hi (fun k hk => ih k hk (Nat.lt_trans hk hi))

end Scan

section Eval

variable {n : Nat}

/-- Value of a wire source, given the input `x` and the values `vals` of the earlier gates.
Dangling gate references read as `false`. -/
def srcVal (x : Fin n → Bool) (vals : List Bool) : Src n → Bool
  | .input i => x i
  | .gate j => vals.getD j false

/-- Weighted sum `∑ w · [v s]` over a wire list. -/
def wsum (v : Src n → Bool) : List (Src n × Int) → Int
  | [] => 0
  | p :: ps => (if v p.1 then p.2 else 0) + wsum v ps

/-- `wsum` of an empty wire list. -/
@[simp] theorem wsum_nil (v : Src n → Bool) : wsum v [] = 0 := rfl

/-- `wsum` of a cons. -/
@[simp] theorem wsum_cons (v : Src n → Bool) (p : Src n × Int) (ps : List (Src n × Int)) :
    wsum v (p :: ps) = (if v p.1 then p.2 else 0) + wsum v ps := rfl

/-- `wsum` of an append. -/
theorem wsum_append (v : Src n → Bool) (ps qs : List (Src n × Int)) :
    wsum v (ps ++ qs) = wsum v ps + wsum v qs := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]; ring

/-- `wsum` only depends on the values of the sources that occur in the wire list. -/
theorem wsum_congr {v v' : Src n → Bool} (ps : List (Src n × Int))
    (h : ∀ p ∈ ps, v p.1 = v' p.1) : wsum v ps = wsum v' ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [wsum_cons]
    rw [h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

/-- A gate fires on source valuation `v` when its threshold is at most its weighted sum. -/
def Gate.fire (v : Src n → Bool) (g : Gate n) : Bool :=
  decide (g.thr ≤ wsum v g.wires)

/-- Values of all gates on input `x`. -/
def evalVals (x : Fin n → Bool) (gs : List (Gate n)) : List Bool :=
  scanGates (fun vals g => g.fire (srcVal x vals)) gs

/-- Output of a circuit on input `x`. An out-of-range output index reads as `false`. -/
def Circuit.eval (C : Circuit n) (x : Fin n → Bool) : Bool :=
  (evalVals x C.gates).getD C.out false

/-- Depth contribution of a wire source: `0` for inputs and dangling references, otherwise the
depth of the referenced gate. -/
def srcDepth (ds : List Nat) : Src n → Nat
  | .input _ => 0
  | .gate j => ds.getD j 0

/-- Depth of a gate, given the depths `ds` of earlier gates: one more than the largest depth of
its sources. -/
def Gate.depthWith (ds : List Nat) (g : Gate n) : Nat :=
  1 + (g.wires.map fun p => srcDepth ds p.1).foldr max 0

/-- Depths of all gates. -/
def depthVals (gs : List (Gate n)) : List Nat :=
  scanGates (fun ds g => g.depthWith ds) gs

/-- Depth of a circuit: the depth of its output gate, i.e. the length of the longest path from
an input to the output (`0` for an out-of-range output index). -/
def Circuit.depth (C : Circuit n) : Nat :=
  (depthVals C.gates).getD C.out 0

/-- Total number of wires of a circuit, counting input-to-gate and gate-to-gate wires. -/
def Circuit.wires (C : Circuit n) : Nat :=
  (C.gates.map fun g => g.wires.length).sum

/-- Number of gates of a circuit. -/
def Circuit.size (C : Circuit n) : Nat :=
  C.gates.length

/-- Value of gate `j` of `C` on input `x`. -/
def Circuit.gateVal (C : Circuit n) (j : Nat) (x : Fin n → Bool) : Bool :=
  (evalVals x C.gates).getD j false

/-- Depth of gate `j` of `C`. -/
def Circuit.gateDepth (C : Circuit n) (j : Nat) : Nat :=
  (depthVals C.gates).getD j 0

/-- Every element of a list is at most its `foldr max 0`. -/
theorem le_foldr_max {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- `foldr max 0` is bounded by any common upper bound. -/
theorem foldr_max_le {l : List Nat} {B : Nat} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons b l ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem b ha)⟩

/-- Every gate of a circuit has depth at least one. -/
theorem gateDepth_pos (C : Circuit n) {j : Nat} (hj : j < C.gates.length) :
    1 ≤ C.gateDepth j := by
  unfold Circuit.gateDepth depthVals
  rw [getD_scanGates _ _ hj]
  unfold Gate.depthWith
  omega

/-- Unfolding gate values: gate `j` fires according to its wires, read against the earlier
gate values. -/
theorem gateVal_eq (C : Circuit n) {j : Nat} (hj : j < C.gates.length) (x : Fin n → Bool) :
    C.gateVal j x = C.gates[j].fire (srcVal x ((evalVals x C.gates).take j)) := by
  unfold Circuit.gateVal evalVals
  rw [getD_scanGates _ _ hj]

/-- Unfolding gate depths. -/
theorem gateDepth_eq (C : Circuit n) {j : Nat} (hj : j < C.gates.length) :
    C.gateDepth j = C.gates[j].depthWith ((depthVals C.gates).take j) := by
  unfold Circuit.gateDepth depthVals
  rw [getD_scanGates _ _ hj]

/-- The value of a source read against a length-`j` prefix of the gate values: inputs read the
input, earlier gates read their values, and dangling references read `false`. -/
theorem srcVal_take (x : Fin n → Bool) (vals : List Bool) (j : Nat) (s : Src n) :
    srcVal x (vals.take j) s =
      match s with
      | .input i => x i
      | .gate k => if k < j then vals.getD k false else false := by
  cases s with
  | input i => rfl
  | gate k =>
    simp only [srcVal, List.getD_eq_getElem?_getD, List.getElem?_take]
    split_ifs <;> simp

/-- The depth of a source read against a length-`j` prefix of the gate depths. -/
theorem srcDepth_take (ds : List Nat) (j : Nat) (s : Src n) :
    srcDepth (ds.take j) s =
      match s with
      | .input _ => 0
      | .gate k => if k < j then ds.getD k 0 else 0 := by
  cases s with
  | input i => rfl
  | gate k =>
    simp only [srcDepth, List.getD_eq_getElem?_getD, List.getElem?_take]
    split_ifs <;> simp

/-- If a valid gate `j` reads gate `k < j`, then gate `k` has strictly smaller depth. -/
theorem gateDepth_src_lt (C : Circuit n) {j k : Nat} (hj : j < C.gates.length) {w : Int}
    (hw : (Src.gate k, w) ∈ C.gates[j].wires) (hkj : k < j) :
    C.gateDepth k + 1 ≤ C.gateDepth j := by
  rw [gateDepth_eq C hj]
  unfold Gate.depthWith
  have hmem : srcDepth ((depthVals C.gates).take j) (Src.gate k : Src n) ∈
      C.gates[j].wires.map fun p => srcDepth ((depthVals C.gates).take j) p.1 :=
    List.mem_map.mpr ⟨_, hw, rfl⟩
  have hle := le_foldr_max hmem
  rw [srcDepth_take] at hle
  simp only [hkj, ite_true] at hle
  unfold Circuit.gateDepth
  omega

end Eval

/-! ## Section 2: Literals, Rewiring, and Restrictions -/

section Rewire

variable {n m : Nat}

/-- A literal over `m` variables: a constant, a variable `y_j`, or a negated variable `¬y_j`. -/
inductive Lit (m : Nat) : Type where
  -- The constant `b`.
  | const : Bool → Lit m
  -- The positive literal `y_j`.
  | pos : Fin m → Lit m
  -- The negative literal `¬y_j`.
  | neg : Fin m → Lit m
  deriving DecidableEq

/-- Value of a literal on `y`. -/
def Lit.eval (y : Fin m → Bool) : Lit m → Bool
  | .const b => b
  | .pos j => y j
  | .neg j => !y j

/-- Rewiring one wire of weight `w` whose source now computes `t`, where `t` is a source of the
new circuit (`Sum.inl`) or a literal (`Sum.inr`). Returns the replacement wire (if any) and the
amount by which the gate threshold must be lowered. -/
def rewireWire (t : Src m ⊕ Lit m) (w : Int) : Option (Src m × Int) × Int :=
  match t with
  | .inl s => (some (s, w), 0)
  | .inr (.const b) => (none, if b then w else 0)
  | .inr (.pos j) => (some (.input j, w), 0)
  | .inr (.neg j) => (some (.input j, -w), w)

/-- Value of a rewiring target: a source read against the new gate values, or a literal. -/
def targetVal (y : Fin m → Bool) (vals : List Bool) : Src m ⊕ Lit m → Bool
  | .inl s => srcVal y vals s
  | .inr l => l.eval y

/-- Rewire one gate along a source map `φ`. Literal targets are absorbed: constants move into
the threshold, and `¬y_j` becomes a negated-weight wire from `y_j` plus a threshold shift. -/
def rewireGate (φ : Src n → Src m ⊕ Lit m) (g : Gate n) : Gate m where
  wires := g.wires.filterMap fun p => (rewireWire (φ p.1) p.2).1
  thr := g.thr - (g.wires.map fun p => (rewireWire (φ p.1) p.2).2).sum

/-- The contribution of one rewired wire, plus its threshold shift, equals the contribution of
the original wire. -/
theorem rewireWire_contrib (y : Fin m → Bool) (vals : List Bool) (t : Src m ⊕ Lit m) (w : Int) :
    wsum (srcVal y vals) (rewireWire t w).1.toList + (rewireWire t w).2 =
      if targetVal y vals t then w else 0 := by
  rcases t with s | (b | j | j)
  · by_cases h : srcVal y vals s <;> simp [rewireWire, targetVal, h]
  · cases b <;> simp [rewireWire, targetVal, Lit.eval]
  · cases h : y j <;> simp [rewireWire, targetVal, Lit.eval, srcVal, h]
  · cases h : y j <;> simp [rewireWire, targetVal, Lit.eval, srcVal, h]

/-- `filterMap` over a cons, as an append of an `Option.toList`. -/
theorem filterMap_cons_toList {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
  cases h : f a <;> simp [h]

/-- **Rewiring preserves weighted sums.** If every original source has the same value as its
target, then the original weighted sum equals the rewired weighted sum plus the total
threshold shift. -/
theorem wsum_rewire (φ : Src n → Src m ⊕ Lit m) (v : Src n → Bool) (y : Fin m → Bool)
    (vals : List Bool) (ps : List (Src n × Int))
    (h : ∀ p ∈ ps, v p.1 = targetVal y vals (φ p.1)) :
    wsum v ps = wsum (srcVal y vals) (ps.filterMap fun p => (rewireWire (φ p.1) p.2).1) +
      (ps.map fun p => (rewireWire (φ p.1) p.2).2).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [filterMap_cons_toList, wsum_append, List.map_cons, List.sum_cons, wsum_cons,
      h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq)),
      ← rewireWire_contrib y vals (φ p.1) p.2]
    ring

/-- Rewiring a gate preserves its firing behavior. -/
theorem fire_rewireGate (φ : Src n → Src m ⊕ Lit m) (v : Src n → Bool) (y : Fin m → Bool)
    (vals : List Bool) (g : Gate n) (h : ∀ p ∈ g.wires, v p.1 = targetVal y vals (φ p.1)) :
    (rewireGate φ g).fire (srcVal y vals) = g.fire v := by
  unfold Gate.fire rewireGate
  simp only
  rw [wsum_rewire φ v y vals g.wires h]
  exact decide_eq_decide.mpr (by constructor <;> intro hh <;> linarith)

/-- Rewiring never increases the number of wires of a gate. -/
theorem rewireGate_wires_le (φ : Src n → Src m ⊕ Lit m) (g : Gate n) :
    (rewireGate φ g).wires.length ≤ g.wires.length :=
  List.length_filterMap_le _ _

/-- Rewire a gate list, where the source map may depend on the index of the reading gate. -/
def rewireList (φ : Nat → Src n → Src m ⊕ Lit m) : Nat → List (Gate n) → List (Gate m)
  | _, [] => []
  | k, g :: gs => rewireGate (φ k) g :: rewireList φ (k + 1) gs

/-- `rewireList` preserves length. -/
theorem length_rewireList (φ : Nat → Src n → Src m ⊕ Lit m) (k : Nat) (gs : List (Gate n)) :
    (rewireList φ k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [rewireList, ih]

/-- Indexing into `rewireList`. -/
theorem getElem_rewireList (φ : Nat → Src n → Src m ⊕ Lit m) (k : Nat) (gs : List (Gate n))
    (j : Nat) (hj : j < (rewireList φ k gs).length) :
    (rewireList φ k gs)[j] =
      rewireGate (φ (k + j)) (gs[j]'(by rw [length_rewireList] at hj; exact hj)) := by
  induction gs generalizing k j with
  | nil => simp [rewireList] at hj
  | cons g gs ih =>
    cases j with
    | zero => simp [rewireList]
    | succ j =>
      simp only [rewireList, List.getElem_cons_succ]
      rw [ih (k + 1) j]
      congr 2
      omega

/-- `rewireList` never increases the total number of wires. -/
theorem rewireList_wires_le (φ : Nat → Src n → Src m ⊕ Lit m) (k : Nat) (gs : List (Gate n)) :
    ((rewireList φ k gs).map fun g => g.wires.length).sum ≤ (gs.map fun g => g.wires.length).sum := by
  induction gs generalizing k with
  | nil => simp [rewireList]
  | cons g gs ih =>
    simp only [rewireList, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (rewireGate_wires_le _ g) (ih (k + 1))

/-- Rewire a whole circuit; gate `j` is rewired along `φ j`, and the output index is kept. -/
def rewire (φ : Nat → Src n → Src m ⊕ Lit m) (C : Circuit n) : Circuit m where
  gates := rewireList φ 0 C.gates
  out := C.out

/-- Rewiring preserves the number of gates. -/
theorem rewire_size (φ : Nat → Src n → Src m ⊕ Lit m) (C : Circuit n) :
    (rewire φ C).size = C.size :=
  length_rewireList φ 0 C.gates

/-- Rewiring never increases the number of wires. -/
theorem rewire_wires_le (φ : Nat → Src n → Src m ⊕ Lit m) (C : Circuit n) :
    (rewire φ C).wires ≤ C.wires :=
  rewireList_wires_le φ 0 C.gates

/-- Gate `j` of a rewired circuit. -/
theorem rewire_gate (φ : Nat → Src n → Src m ⊕ Lit m) (C : Circuit n) (j : Nat)
    (hj : j < C.gates.length) :
    (rewire φ C).gates[j]'(by simp [rewire, length_rewireList, hj]) =
      rewireGate (φ j) C.gates[j] := by
  simp only [rewire]
  rw [getElem_rewireList]
  simp

/-- **Semantics of rewiring.** Let `K` be a set of gate indices. Suppose that for every gate
`j ∈ K`, each source read by gate `j` has the same value as its target. The new gate values
`vals'` may be used here, provided they agree with the original values on `K` below `j`. Then
every gate in `K` computes the same value after rewiring. -/
theorem rewire_gateVal (C : Circuit n) (φ : Nat → Src n → Src m ⊕ Lit m)
    (x : Fin n → Bool) (y : Fin m → Bool) (K : Nat → Prop)
    (hK : ∀ j (hj : j < C.gates.length), K j → ∀ p ∈ (C.gates[j]).wires,
      ∀ vals' : List Bool, vals'.length = j →
        (∀ i < j, K i → vals'.getD i false = C.gateVal i x) →
        srcVal x ((evalVals x C.gates).take j) p.1 = targetVal y vals' (φ j p.1)) :
    ∀ j < C.gates.length, K j → (rewire φ C).gateVal j y = C.gateVal j x := by
  have hlen : (rewire φ C).gates.length = C.gates.length := length_rewireList φ 0 C.gates
  have key := scanGates_sim (fun vals g => g.fire (srcVal x vals))
    (fun vals g => g.fire (srcVal y vals)) C.gates (rewire φ C).gates hlen false false
    (fun i a b => K i → b = a) ?_
  · intro j hj hKj
    exact key j hj hKj
  · intro j hj ih hKj
    rw [rewire_gate φ C j hj]
    apply fire_rewireGate
    intro p hp
    apply hK j hj hKj p hp
    · simp [length_scanGates, hlen]; omega
    · intro i hi hKi
      have hgi : ((scanGates (fun vals g => g.fire (srcVal y vals)) (rewire φ C).gates).take j).getD
          i false = (scanGates (fun vals g => g.fire (srcVal y vals)) (rewire φ C).gates).getD
          i false := by
        rw [← scanGates_take, getD_scanGates_take _ _ hi]
      rw [hgi]
      exact ih i hi hKi

/-- Gates of index at least the gate count read as `false`. -/
theorem gateVal_of_ge (C : Circuit n) {j : Nat} (hj : C.gates.length ≤ j) (x : Fin n → Bool) :
    C.gateVal j x = false := by
  unfold Circuit.gateVal evalVals
  simp [List.getD_eq_getElem?_getD, length_scanGates, hj]

/-- The source map of a restriction `σ`: inputs become literals, gate references stay. -/
def restrictMap (σ : Fin n → Lit m) (_j : Nat) : Src n → Src m ⊕ Lit m
  | .input i => .inr (σ i)
  | .gate k => .inl (.gate k)

/-- Apply the restriction `σ : Fin n → Lit m` to the inputs of a circuit. -/
def restrict (C : Circuit n) (σ : Fin n → Lit m) : Circuit m :=
  rewire (restrictMap σ) C

/-- The input assignment induced by a restriction and an assignment to the free variables. -/
def Lit.subst (σ : Fin n → Lit m) (y : Fin m → Bool) : Fin n → Bool :=
  fun i => (σ i).eval y

/-- **Restriction semantics (gates).** Every gate of `restrict C σ` computes, on `y`, the value
of the same gate of `C` on `σ`-substituted inputs. -/
theorem restrict_gateVal (C : Circuit n) (σ : Fin n → Lit m) (y : Fin m → Bool) (j : Nat) :
    (restrict C σ).gateVal j y = C.gateVal j (Lit.subst σ y) := by
  by_cases hj : j < C.gates.length
  · refine rewire_gateVal C (restrictMap σ) (Lit.subst σ y) y (fun _ => True) ?_ j hj trivial
    intro j _ _ p _ vals' hlen hagree
    rcases p with ⟨s, w⟩
    cases s with
    | input i => rfl
    | gate k =>
      show srcVal _ _ (Src.gate k) = srcVal y vals' (Src.gate k)
      rw [srcVal_take]
      simp only [srcVal]
      split_ifs with hk
      · rw [hagree k hk trivial]; rfl
      · have hk' : vals'.length ≤ k := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk']
  · rw [Nat.not_lt] at hj
    rw [gateVal_of_ge _ hj, gateVal_of_ge]
    simp [restrict, rewire, length_rewireList, hj]

/-- **Restriction semantics.** `restrict C σ` computes `C ∘ σ`. -/
theorem restrict_eval (C : Circuit n) (σ : Fin n → Lit m) (y : Fin m → Bool) :
    (restrict C σ).eval y = C.eval (Lit.subst σ y) :=
  restrict_gateVal C σ y C.out

/-- Restriction never increases the number of wires. -/
theorem restrict_wires_le (C : Circuit n) (σ : Fin n → Lit m) :
    (restrict C σ).wires ≤ C.wires :=
  rewire_wires_le _ C

/-- Restriction preserves the number of gates. -/
theorem restrict_size (C : Circuit n) (σ : Fin n → Lit m) : (restrict C σ).size = C.size :=
  rewire_size _ C

end Rewire

/-! ## Section 3: `PARITY` and Restrictions -/

section Parity

variable {n m : Nat}

/-- Number of true coordinates of `x`, taken modulo `2`. -/
def paritySum (x : Fin n → Bool) : ZMod 2 :=
  ∑ i, ((x i).toNat : ZMod 2)

/-- The parity function `PARITY_n`: `true` iff an odd number of coordinates are `true`. -/
def parity (x : Fin n → Bool) : Bool :=
  decide (paritySum x = 1)

/-- Changing coordinate `i` of `x` to `c` changes `paritySum` by the difference of the bits. -/
theorem paritySum_update (x : Fin n → Bool) (i : Fin n) (c : Bool) :
    paritySum (Function.update x i c) + ((x i).toNat : ZMod 2) =
      paritySum x + (c.toNat : ZMod 2) := by
  unfold paritySum
  have hfun : (fun j => ((Function.update x i c j).toNat : ZMod 2)) =
      Function.update (fun j => ((x j).toNat : ZMod 2)) i (c.toNat : ZMod 2) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ (fun j => ((x j).toNat : ZMod 2)) (Finset.mem_univ i)]
  ring

/-- Flipping one coordinate flips `PARITY`. -/
theorem parity_update_not (x : Fin n → Bool) (i : Fin n) :
    parity (Function.update x i (!x i)) = !parity x := by
  have h := paritySum_update x i (!x i)
  have h2 : paritySum (Function.update x i (!x i)) = paritySum x + 1 := by
    have hb : ∀ b : Bool, ((!b).toNat : ZMod 2) = (b.toNat : ZMod 2) + 1 := by decide
    rw [hb] at h
    linear_combination h
  unfold parity
  rw [h2]
  generalize paritySum x = a
  revert a
  decide

/-- The variable of a literal, if any. -/
def Lit.var : Lit m → Option (Fin m)
  | .const _ => none
  | .pos j => some j
  | .neg j => some j

/-- The constant offset of a literal modulo `2`: the constant itself, `0` for `y_j`, and `1` for
`¬y_j`. -/
def Lit.bias : Lit m → ZMod 2
  | .const b => (b.toNat : ZMod 2)
  | .pos _ => 0
  | .neg _ => 1

/-- Modulo `2`, every literal is its bias plus its variable (if any). -/
theorem Lit.eval_toNat (l : Lit m) (y : Fin m → Bool) :
    ((l.eval y).toNat : ZMod 2) =
      l.bias + ∑ j, if l.var = some j then ((y j).toNat : ZMod 2) else 0 := by
  cases l with
  | const b => simp [Lit.eval, Lit.bias, Lit.var]
  | pos j => simp [Lit.eval, Lit.bias, Lit.var]
  | neg j =>
    simp only [Lit.eval, Lit.bias, Lit.var, Option.some.injEq, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    cases y j <;> decide

/-- A restriction `σ : Fin n → Lit m` is a *parity restriction* if each free variable `y_j`
occurs (positively or negatively) in exactly one substituted literal. -/
def IsParityRestriction (σ : Fin n → Lit m) : Prop :=
  ∀ j : Fin m, (Finset.univ.filter fun i => (σ i).var = some j).card = 1

/-- The constant offset of a restriction modulo `2`. -/
def restrictionBias (σ : Fin n → Lit m) : ZMod 2 :=
  ∑ i, (σ i).bias

/-- Under a parity restriction, `paritySum (σ y) = bias + paritySum y`. -/
theorem paritySum_subst (σ : Fin n → Lit m) (hσ : IsParityRestriction σ) (y : Fin m → Bool) :
    paritySum (Lit.subst σ y) = restrictionBias σ + paritySum y := by
  unfold paritySum restrictionBias Lit.subst
  simp_rw [Lit.eval_toNat]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, hσ j, one_smul]

/-- `decide (a + b = 1)` in `ZMod 2` is the XOR of the two decisions. -/
theorem decide_add_eq_one (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  revert a b
  decide

/-- **`PARITY` under a parity restriction.** `PARITY_n ∘ σ = PARITY_m ⊕ c(σ)`. -/
theorem parity_restrict (σ : Fin n → Lit m) (hσ : IsParityRestriction σ) (y : Fin m → Bool) :
    parity (Lit.subst σ y) = xor (decide (restrictionBias σ = 1)) (parity y) := by
  unfold parity
  rw [paritySum_subst σ hσ, decide_add_eq_one]

/-- The identity restriction is a parity restriction. -/
theorem isParityRestriction_id : IsParityRestriction (fun i : Fin n => Lit.pos i) := by
  intro j
  rw [Finset.card_eq_one]
  exact ⟨j, by ext i; simp [Lit.var]⟩

end Parity

/-! ## Section 4: Depth-One Impossibility, the Linear Wire Bound, and Depth-Two Sharpness -/

section BaseCases

variable {n : Nat}

/-- Four-corner identity for weighted sums: if each source value satisfies
`v₀₀ + v₁₁ = v₁₀ + v₀₁` (as bits), then so do the weighted sums. -/
theorem wsum_corner (v00 v10 v01 v11 : Src n → Bool) (ps : List (Src n × Int))
    (h : ∀ p ∈ ps, (v00 p.1).toNat + (v11 p.1).toNat = (v10 p.1).toNat + (v01 p.1).toNat) :
    wsum v00 ps + wsum v11 ps = wsum v10 ps + wsum v01 ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [wsum_cons]
    have hp := h p List.mem_cons_self
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    cases h00 : v00 p.1 <;> cases h10 : v10 p.1 <;> cases h01 : v01 p.1 <;>
      cases h11 : v11 p.1 <;> simp_all <;> linarith

/-- A threshold test cannot separate the four corners of a two-dimensional face in the
`PARITY` pattern (`00, 11` on one side, `10, 01` on the other). -/
theorem threshold_corner_impossible (θ L00 L10 L01 L11 : Int) (β : Bool)
    (hsum : L00 + L11 = L10 + L01) (h00 : decide (θ ≤ L00) = β) (h11 : decide (θ ≤ L11) = β)
    (h10 : decide (θ ≤ L10) = !β) (h01 : decide (θ ≤ L01) = !β) : False := by
  cases β <;> simp at h00 h11 h10 h01 <;> omega

/-- The corner inputs: all-false, with coordinates `i₀` and/or `i₁` switched on. -/
def corner (i0 i1 : Fin n) (a b : Bool) : Fin n → Bool :=
  Function.update (Function.update (fun _ => false) i0 a) i1 b

/-- Coordinatewise four-corner identity for the corner inputs. -/
theorem corner_toNat (i0 i1 : Fin n) (h : i0 ≠ i1) (i : Fin n) :
    (corner i0 i1 false false i).toNat + (corner i0 i1 true true i).toNat =
      (corner i0 i1 true false i).toNat + (corner i0 i1 false true i).toNat := by
  unfold corner
  by_cases h1 : i = i1
  · subst h1; simp
  · by_cases h0 : i = i0
    · subst h0; simp [h1]
    · simp [h0, h1]

/-- `PARITY` on the corners: switching on one coordinate flips it, switching on two keeps it. -/
theorem parity_corner (i0 i1 : Fin n) (h : i0 ≠ i1) :
    parity (corner i0 i1 true false) = !parity (corner i0 i1 false false) ∧
    parity (corner i0 i1 false true) = !parity (corner i0 i1 false false) ∧
    parity (corner i0 i1 true true) = parity (corner i0 i1 false false) := by
  have e1 : corner i0 i1 true false = Function.update (corner i0 i1 false false) i0
      (!corner i0 i1 false false i0) := by
    funext i; unfold corner
    by_cases h0 : i = i0
    · subst h0; simp [h]
    · by_cases h1 : i = i1
      · subst h1; simp [Function.update_apply, h0]
      · simp [Function.update_apply, h0, h1]
  have e2 : corner i0 i1 false true = Function.update (corner i0 i1 false false) i1
      (!corner i0 i1 false false i1) := by
    funext i; unfold corner
    by_cases h1 : i = i1
    · subst h1; simp
    · simp [h1]
  have e3 : corner i0 i1 true true = Function.update (corner i0 i1 true false) i1
      (!corner i0 i1 true false i1) := by
    funext i; unfold corner
    by_cases h1 : i = i1
    · subst h1; simp
    · simp [Function.update_apply, h1]
  have p1 : parity (corner i0 i1 true false) = !parity (corner i0 i1 false false) := by
    rw [e1, parity_update_not]
  refine ⟨p1, by rw [e2, parity_update_not], ?_⟩
  rw [e3, parity_update_not, p1, Bool.not_not]

/-- **Single-gate impossibility, general form.** Let `V x` be a source valuation in which every
source of the wire list reads either one fixed input coordinate or one fixed constant. For
`n ≥ 2`, no threshold test `θ ≤ ∑ w · V x` equals `PARITY_n ⊕ b` on all inputs. -/
theorem threshold_not_parity_of_affine (hn : 2 ≤ n) (V : (Fin n → Bool) → Src n → Bool)
    (ps : List (Src n × Int))
    (hV : ∀ p ∈ ps, (∃ i, ∀ x, V x p.1 = x i) ∨ (∃ c, ∀ x, V x p.1 = c))
    (θ : Int) (b : Bool) :
    ¬ ∀ x, decide (θ ≤ wsum (V x) ps) = xor (parity x) b := by
  intro hall
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsum := wsum_corner (V (corner i0 i1 false false)) (V (corner i0 i1 true false))
    (V (corner i0 i1 false true)) (V (corner i0 i1 true true)) ps (by
      intro p hp
      rcases hV p hp with ⟨i, hi⟩ | ⟨c, hc⟩
      · rw [hi, hi, hi, hi]; exact corner_toNat i0 i1 hne i
      · rw [hc, hc, hc, hc])
  obtain ⟨p10, p01, p11⟩ := parity_corner i0 i1 hne
  have h00 := hall (corner i0 i1 false false)
  have h10 := hall (corner i0 i1 true false)
  have h01 := hall (corner i0 i1 false true)
  have h11 := hall (corner i0 i1 true true)
  rw [p10] at h10
  rw [p01] at h01
  rw [p11] at h11
  refine threshold_corner_impossible θ _ _ _ _ (xor (parity (corner i0 i1 false false)) b)
    hsum h00 h11 ?_ ?_
  · rw [h10]; cases parity (corner i0 i1 false false) <;> cases b <;> rfl
  · rw [h01]; cases parity (corner i0 i1 false false) <;> cases b <;> rfl

/-- **`PARITY_n` is not a single threshold gate (`n ≥ 2`).** No arbitrary-weight linear
threshold gate whose wires all come from inputs computes `PARITY_n` or its negation. -/
theorem parity_not_single_threshold_gate (hn : 2 ≤ n) (g : Gate n)
    (hin : ∀ p ∈ g.wires, ∃ i, p.1 = Src.input i) (b : Bool) :
    ¬ ∀ x, g.fire (srcVal x []) = xor (parity x) b := by
  apply threshold_not_parity_of_affine hn (fun x => srcVal x []) g.wires _ g.thr b
  intro p hp
  obtain ⟨i, hi⟩ := hin p hp
  exact Or.inl ⟨i, fun x => by rw [hi]; rfl⟩

/-- A circuit with an out-of-range output index computes the constant `false`. -/
theorem eval_of_out_ge (C : Circuit n) (h : C.gates.length ≤ C.out) (x : Fin n → Bool) :
    C.eval x = false :=
  gateVal_of_ge C h x

/-- **Depth-one impossibility.** For `n ≥ 2`, no arbitrary-weight threshold circuit of depth at
most one computes `PARITY_n ⊕ b`. -/
theorem depth_le_one_not_parity (hn : 2 ≤ n) (C : Circuit n) (hd : C.depth ≤ 1) (b : Bool) :
    ¬ ∀ x, C.eval x = xor (parity x) b := by
  intro hall
  by_cases hout : C.out < C.gates.length
  · have hdep : C.gateDepth C.out ≤ 1 := hd
    rw [gateDepth_eq C hout] at hdep
    unfold Gate.depthWith at hdep
    have hzero : ∀ p ∈ C.gates[C.out].wires,
        srcDepth ((depthVals C.gates).take C.out) p.1 = 0 := by
      intro p hp
      have := le_foldr_max (List.mem_map.mpr ⟨p, hp, rfl⟩ :
        srcDepth ((depthVals C.gates).take C.out) p.1 ∈
          C.gates[C.out].wires.map fun p => srcDepth ((depthVals C.gates).take C.out) p.1)
      omega
    apply threshold_not_parity_of_affine hn (fun x => srcVal x ((evalVals x C.gates).take C.out))
      C.gates[C.out].wires _ C.gates[C.out].thr b
    · intro x
      have := hall x
      rw [← this]
      exact (gateVal_eq C hout x).symm
    · intro p hp
      rcases p with ⟨s, w⟩
      cases s with
      | input i => exact Or.inl ⟨i, fun x => rfl⟩
      | gate k =>
        have hz := hzero _ hp
        rw [srcDepth_take] at hz
        simp only at hz
        split_ifs at hz with hk
        · have hpos := gateDepth_pos C (Nat.lt_trans hk hout)
          unfold Circuit.gateDepth at hpos
          omega
        · refine Or.inr ⟨false, fun x => ?_⟩
          show srcVal x _ (Src.gate k) = false
          rw [srcVal_take]
          simp [hk]
  · rw [Nat.not_lt] at hout
    have h1 := hall (fun _ => false)
    have h2 := hall (Function.update (fun _ => false) ⟨0, by omega⟩ true)
    rw [eval_of_out_ge C hout] at h1 h2
    have hp : parity (Function.update (fun _ : Fin n => false) ⟨0, by omega⟩ true) =
        !parity (fun _ : Fin n => false) := parity_update_not (fun _ => false) ⟨0, by omega⟩
    rw [hp] at h2
    cases hq : parity (fun _ : Fin n => false) <;> cases b <;> simp [hq] at h1 h2

/-- If no wire of `C` reads input `i`, then `C` does not depend on `x_i`. -/
theorem gateVal_indep_of_unread (C : Circuit n) (i : Fin n)
    (hunread : ∀ g ∈ C.gates, ∀ p ∈ g.wires, p.1 ≠ Src.input i) (x : Fin n → Bool) (c : Bool)
    (j : Nat) : C.gateVal j (Function.update x i c) = C.gateVal j x := by
  by_cases hj : j < C.gates.length
  · have key := scanGates_sim (fun vals g => g.fire (srcVal (Function.update x i c) vals))
      (fun vals g => g.fire (srcVal x vals)) C.gates C.gates rfl false false
      (fun _ a b => a = b) ?_ j hj
    · exact key
    · intro j hj ih
      unfold Gate.fire
      congr 1
      rw [wsum_congr]
      intro p hp
      rcases p with ⟨s, w⟩
      cases s with
      | input i' =>
        have hne : i' ≠ i := by
          intro h; subst h
          exact hunread _ (List.getElem_mem hj) _ hp rfl
        simp [srcVal, hne]
      | gate k =>
        show srcVal _ _ (Src.gate k) = srcVal _ _ (Src.gate k)
        rw [srcVal_take, srcVal_take]
        simp only
        split_ifs with hk
        · exact ih k hk
        · rfl
  · rw [Nat.not_lt] at hj
    rw [gateVal_of_ge C hj, gateVal_of_ge C hj]

/-- **Every input is read.** A circuit computing `PARITY_n ⊕ b` has a wire from every input. -/
theorem parity_reads_every_input (C : Circuit n) (b : Bool)
    (hC : ∀ x, C.eval x = xor (parity x) b) (i : Fin n) :
    ∃ g ∈ C.gates, ∃ p ∈ g.wires, p.1 = Src.input i := by
  by_contra hcon
  push Not at hcon
  have h1 := hC (fun _ => false)
  have h2 := hC (Function.update (fun _ => false) i (!false))
  have hind := gateVal_indep_of_unread C i hcon (fun _ => false) (!false) C.out
  unfold Circuit.eval at h1 h2
  change C.gateVal C.out _ = _ at h1 h2
  rw [hind, h1, parity_update_not] at h2
  cases parity (fun _ : Fin n => false) <;> cases b <;> simp at h2

/-- **Linear wire lower bound.** Every circuit computing `PARITY_n ⊕ b` has at least `n`
wires. -/
theorem parity_wires_ge (C : Circuit n) (b : Bool) (hC : ∀ x, C.eval x = xor (parity x) b) :
    n ≤ C.wires := by
  classical
  let srcs : List (Src n) := (C.gates.flatMap Gate.wires).map Prod.fst
  have hsub : (Finset.univ.image Src.input) ⊆ srcs.toFinset := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨g, hg, p, hp, hpi⟩ := parity_reads_every_input C b hC i
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨g, hg, hp⟩, hpi⟩
  have hinj : Function.Injective (Src.input : Fin n → Src n) := fun a b h => Src.input.inj h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  have hlen : srcs.length = C.wires := by
    simp [srcs, Circuit.wires, List.length_flatMap]
  exact Nat.le_trans hcard (Nat.le_trans (List.toFinset_card_le srcs) hlen.le)

end BaseCases

/-! ## Section 5: The Depth-Two `PARITY` Circuit with `n + 1` Gates and `n ^ 2 + n` Wires -/

section DepthTwo

variable {n : Nat}

/-- Number of `true` coordinates of `x`. -/
def countTrue (x : Fin n → Bool) : Nat :=
  ∑ i, (x i).toNat

/-- At most `n` coordinates are `true`. -/
theorem countTrue_le (x : Fin n → Bool) : countTrue x ≤ n := by
  unfold countTrue
  calc ∑ i, (x i).toNat ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => Bool.toNat_le (x i)
    _ = n := by simp

/-- `PARITY` is the parity of `countTrue`. -/
theorem parity_eq_countTrue (x : Fin n → Bool) : parity x = decide (countTrue x % 2 = 1) := by
  unfold parity paritySum countTrue
  rw [← Nat.cast_sum]
  generalize ∑ i, (x i).toNat = s
  rw [← ZMod.natCast_mod s 2]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> decide

/-- `wsum` over a mapped list. -/
theorem wsum_map {α : Type} (v : Src n → Bool) (l : List α) (f : α → Src n × Int) :
    wsum v (l.map f) = (l.map fun a => if v (f a).1 then (f a).2 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- One unit-weight wire from every input. -/
def allInputsWires (n : Nat) : List (Src n × Int) :=
  (List.finRange n).map fun i => (Src.input i, 1)

/-- The symmetric threshold gate `[∑ᵢ xᵢ ≥ k]` reading all `n` inputs. -/
def countGate (n : Nat) (k : Nat) : Gate n where
  wires := allInputsWires n
  thr := k

/-- The unit-weight sum over all inputs counts the `true` coordinates. -/
theorem wsum_allInputsWires (x : Fin n → Bool) (vals : List Bool) :
    wsum (srcVal x vals) (allInputsWires n) = (countTrue x : Int) := by
  unfold allInputsWires countTrue
  rw [wsum_map, Nat.cast_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : x i <;> simp [srcVal, h]

/-- Alternating `±1` weights: `+1` on even indices and `-1` on odd indices. -/
def altWeight (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- The output gate `[∑ₖ (-1)^k g_k ≥ 1]` over gates `0, …, n - 1`. -/
def altOutGate (n : Nat) : Gate n where
  wires := (List.range n).map fun k => (Src.gate k, altWeight k)
  thr := 1

/-- The depth-two `PARITY_n` circuit: gates `0, …, n - 1` compute `[∑ x ≥ k + 1]`, and gate `n`
outputs their alternating sum. -/
def parityDepth2 (n : Nat) : Circuit n where
  gates := (List.range n).map (fun k => countGate n (k + 1)) ++ [altOutGate n]
  out := n

/-- Truncated alternating sums: `∑_{k < min(n, s)} (-1)^k` is `1` if `min(n, s)` is odd and `0`
otherwise. -/
theorem altSum_range (n s : Nat) :
    ((List.range n).map fun k => if k < s then altWeight k else 0).sum =
      if min n s % 2 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hn : n < s
    · rw [Nat.min_eq_left (Nat.le_of_lt hn), Nat.min_eq_left (Nat.succ_le_of_lt hn)]
      simp only [hn, ite_true, altWeight]
      split_ifs <;> omega
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      simp [hn]

/-- The depth-two circuit has `n + 1` gates. -/
theorem parityDepth2_length : (parityDepth2 n).gates.length = n + 1 := by
  simp [parityDepth2]

/-- Bottom gate `k < n` of the depth-two circuit. -/
theorem parityDepth2_gate_lt {k : Nat} (hk : k < n) :
    (parityDepth2 n).gates[k]'(by rw [parityDepth2_length]; omega) = countGate n (k + 1) := by
  simp [parityDepth2, List.getElem_append_left, hk]

/-- The output gate of the depth-two circuit. -/
theorem parityDepth2_gate_out :
    (parityDepth2 n).gates[n]'(by rw [parityDepth2_length]; omega) = altOutGate n := by
  simp [parityDepth2]

/-- Bottom gate `k < n` fires exactly when more than `k` inputs are `true`. -/
theorem parityDepth2_gateVal_lt {k : Nat} (hk : k < n) (x : Fin n → Bool) :
    (parityDepth2 n).gateVal k x = decide (k < countTrue x) := by
  rw [gateVal_eq _ (by rw [parityDepth2_length]; omega), parityDepth2_gate_lt hk]
  unfold Gate.fire countGate
  simp only
  rw [wsum_allInputsWires]
  exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

/-- **Correctness of the depth-two circuit.** `parityDepth2 n` computes `PARITY_n`. -/
theorem parityDepth2_eval (x : Fin n → Bool) : (parityDepth2 n).eval x = parity x := by
  change (parityDepth2 n).gateVal n x = parity x
  rw [gateVal_eq _ (by rw [parityDepth2_length]; omega), parityDepth2_gate_out,
    parity_eq_countTrue]
  unfold Gate.fire altOutGate
  simp only
  rw [wsum_map]
  have hmap : ((List.range n).map fun k =>
      if srcVal x ((evalVals x (parityDepth2 n).gates).take n) (Src.gate k : Src n) then
        altWeight k else 0) =
      (List.range n).map fun k => if k < countTrue x then altWeight k else 0 := by
    apply List.map_congr_left
    intro k hk
    have hk' : k < n := List.mem_range.mp hk
    rw [srcVal_take]
    simp only [hk', ite_true]
    have := parityDepth2_gateVal_lt hk' x
    unfold Circuit.gateVal at this
    rw [this]
    simp
  rw [hmap, altSum_range, Nat.min_eq_right (countTrue_le x)]
  split_ifs with h <;> simp [h]

/-- Bottom gates of the depth-two circuit have depth one. -/
theorem parityDepth2_gateDepth_lt {k : Nat} (hk : k < n) : (parityDepth2 n).gateDepth k = 1 := by
  rw [gateDepth_eq _ (by rw [parityDepth2_length]; omega), parityDepth2_gate_lt hk]
  unfold Gate.depthWith countGate allInputsWires
  have : ((((List.finRange n).map fun i => ((Src.input i : Src n), (1 : Int)))).map
      fun p => srcDepth ((depthVals (parityDepth2 n).gates).take k) p.1).foldr max 0 ≤ 0 := by
    apply foldr_max_le
    intro a ha
    simp only [List.map_map, List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    rfl
  simp only at this ⊢
  omega

/-- The depth-two circuit has depth at most two. -/
theorem parityDepth2_depth : (parityDepth2 n).depth ≤ 2 := by
  change (parityDepth2 n).gateDepth n ≤ 2
  rw [gateDepth_eq _ (by rw [parityDepth2_length]; omega), parityDepth2_gate_out]
  unfold Gate.depthWith altOutGate
  have : (((List.range n).map fun k => ((Src.gate k : Src n), altWeight k)).map
      fun p => srcDepth ((depthVals (parityDepth2 n).gates).take n) p.1).foldr max 0 ≤ 1 := by
    apply foldr_max_le
    intro a ha
    simp only [List.map_map, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    simp only [Function.comp, srcDepth_take, hk, ite_true]
    have := parityDepth2_gateDepth_lt hk
    unfold Circuit.gateDepth at this
    omega
  simp only at this ⊢
  omega

/-- The depth-two circuit has exactly `n * n + n` wires. -/
theorem parityDepth2_wires : (parityDepth2 n).wires = n * n + n := by
  unfold Circuit.wires parityDepth2
  simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  have h : ((fun g : Gate n => g.wires.length) ∘ fun k => countGate n (k + 1)) = fun _ => n := by
    funext k; simp [countGate, allInputsWires]
  rw [h]
  simp [altOutGate]

/-- **Depth-two sharpness (`parity_depth2_linear_gates`).** For every `n`, an arbitrary-weight
threshold circuit of depth at most two with `n + 1` gates and `n * n + n` wires computes
`PARITY_n`. The `n` symmetric bottom gates each read all `n` inputs, so this circuit uses
linearly many gates but quadratically many wires. -/
theorem parity_depth2_linear_gates (n : Nat) :
    ∃ C : Circuit n, C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = parity x :=
  ⟨parityDepth2 n, parityDepth2_depth, parityDepth2_length, parityDepth2_wires,
    parityDepth2_eval⟩

end DepthTwo

end PNP.ThresholdGateRestrictionCore
