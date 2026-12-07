/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWGraphPebblingHardDAGCore
import Mathlib.Data.Nat.Log

/-!
# Fan-In-2 Boolean Circuits and the Paterson–Valiant Two-Player Pebble Game

This module establishes the foundational circuit model and two-player pebble game underlying
M. S. Paterson and L. G. Valiant, *"Circuit size is nonlinear in depth"*, *Theoretical Computer
Science* 2(3):397–400, 1976 (`doi:10.1016/0304-3975(76)90090-6`).

## Main definitions and theorems

1. **Full binary basis `B₂` and fan-in-2 Boolean circuits (`BinOp`, `FanIn2Circuit n`):**
   An acyclic sequence of `size` gates over all 16 binary Boolean connectives, with exact
   evaluation `FanIn2Circuit.eval`, depth `FanIn2Circuit.depth`, and index-DAG projection
   `circuitToIdxDAG` into `PNP.BSIWGraphPebblingHardDAGCore.IdxDAG` with in-degree `≤ 2`.
2. **Binary formulas (`BinFormula n`) and circuit embedding (`BinFormula.toCircuit`):**
   Fan-out-1 tree circuits with exact depth-preserving embedding into `FanIn2Circuit n` and
   exact unwinding `FanIn2Circuit.unwind` of any depth-`d` circuit into a depth-`≤ d` formula.
3. **Paterson–Valiant two-player pebble game (`PVWin`, `PVWinIn`):**
   Pebbler selects a gate `v`; Challenger either accepts `v` (adding `v` to the known set `K`)
   or challenges `v` (shifting the active target to `v`). Pebbler wins once the target or all
   of its gate predecessors are in `K`.
4. **Structural game combinators:**
   Monotonicity in `K`, `R`, and active index intervals; the batch-query lemma (`pvWinIn_batch`);
   cut-below equivalence (`pvWinIn_of_cut_below`); and the shallow-prefix stripping lemma
   (`pvWinIn_strip_prefix`, giving `R_U + 2 + R_B` rounds across any topological split).
5. **Exact game-to-circuit compiler (`pv_game_to_depth_circuit`):**
   Every `R`-round winning strategy in `PVWin (circuitToIdxDAG c) ∅ target R` compiles
   unconditionally into an equivalent `FanIn2Circuit n` of depth `≤ 2 * R + 1` using parallel
   depth-2 `ite` multiplexers over `B₂`.
6. **Spira's tree specialization (`pv_tree_log_rounds`, `spira_formula_balancing_via_pv_game`):**
   For every fan-out-`≤ 1` (tree) DAG `G`, selecting a `[m / 3, 2 * m / 3]`-balanced ancestor
   wins the pebble game in `≤ 2 * Nat.log 2 m + 2` rounds, recovering Spira's `O(log L)` formula
   depth balancing as an immediate corollary.
-/

namespace PNP

namespace PV76DAGSeparatorAndDepthCore

open PNP.BSIWGraphPebblingHardDAGCore

/-! ## Section 1: Full binary basis `B₂` and fan-in-2 Boolean circuits -/

/-- A truth table representing one of the 16 binary Boolean connectives in the full basis `B₂`. -/
structure BinOp where
  -- Output on `(false, false)`.
  ff : Bool
  -- Output on `(false, true)`.
  ft : Bool
  -- Output on `(true, false)`.
  tf : Bool
  -- Output on `(true, true)`.
  tt : Bool
  deriving DecidableEq, Repr

/-- Evaluate a binary Boolean connective on two Boolean inputs. -/
def BinOp.eval (op : BinOp) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.ff
  | false, true => op.ft
  | true, false => op.tf
  | true, true => op.tt

/-- Binary conjunction `a ∧ b`. -/
def BinOp.andOp : BinOp := ⟨false, false, false, true⟩

/-- Binary disjunction `a ∨ b`. -/
def BinOp.orOp : BinOp := ⟨false, true, true, true⟩

/-- Binary connective `¬a ∧ b` (used together with `andOp` and `orOp` for depth-2 `ite`). -/
def BinOp.andNotOp : BinOp := ⟨false, true, false, false⟩

/-- Binary exclusive-or `a ⊕ b`. -/
def BinOp.xorOp : BinOp := ⟨false, true, true, false⟩

/-- Constant-false binary gate. -/
def BinOp.constFalse : BinOp := ⟨false, false, false, false⟩

/-- Constant-true binary gate. -/
def BinOp.constTrue : BinOp := ⟨true, true, true, true⟩

/-- First-projection binary gate `(a, b) ↦ a`. -/
def BinOp.fstOp : BinOp := ⟨false, false, true, true⟩

/-- Depth-2 multiplexer identity: `(c ∧ t) ∨ (¬c ∧ e) = if c then t else e`. -/
theorem BinOp.ite_eq (c t e : Bool) :
    BinOp.orOp.eval (BinOp.andOp.eval c t) (BinOp.andNotOp.eval c e) =
      if c then t else e := by
  cases c <;> cases t <;> cases e <;> rfl

/-- Evaluation of `xorOp` matches `Bool.xor`. -/
theorem BinOp.xorOp_eval (a b : Bool) : BinOp.xorOp.eval a b = xor a b := by
  cases a <;> cases b <;> rfl

/-- A wire in an `n`-input fan-in-2 Boolean circuit: a constant, a primary input, or a gate. -/
inductive Wire (n : Nat) where
  -- A Boolean constant `false` or `true`.
  | const (b : Bool) : Wire n
  -- A primary input bit indexed by `Fin n`.
  | inp (i : Fin n) : Wire n
  -- The output of internal gate `g`.
  | gate (g : Nat) : Wire n
  deriving DecidableEq, Repr

/-- A wire is valid before gate index `k` if any gate reference points strictly below `k`. -/
def Wire.ValidBefore {n : Nat} (k : Nat) : Wire n → Prop
  | .const _ => True
  | .inp _ => True
  | .gate g => g < k

/-- Monotonicity of `Wire.ValidBefore` in the gate index bound. -/
theorem Wire.ValidBefore.mono {n : Nat} {k k' : Nat} {w : Wire n}
    (hw : w.ValidBefore k) (hkk' : k ≤ k') : w.ValidBefore k' := by
  cases w with
  | const _ => trivial
  | inp _ => trivial
  | gate g => exact lt_of_lt_of_le hw hkk'

/-- Shift a wire's gate reference upward by `off` (leaving constants and inputs unchanged). -/
def Wire.shift {n : Nat} (off : Nat) : Wire n → Wire n
  | .const b => .const b
  | .inp i => .inp i
  | .gate g => .gate (g + off)

/-- Shifting a wire valid before `k` yields a wire valid before `k + off`. -/
theorem Wire.ValidBefore.shift {n : Nat} {k off : Nat} {w : Wire n}
    (hw : w.ValidBefore k) : (w.shift off).ValidBefore (k + off) := by
  cases w with
  | const _ => trivial
  | inp _ => trivial
  | gate g => simp only [Wire.shift, Wire.ValidBefore] at hw ⊢; omega

/-- A single fan-in-2 Boolean gate over `B₂`. -/
structure Gate (n : Nat) where
  -- Binary Boolean connective computed by this gate.
  op : BinOp
  -- Left input wire.
  lhs : Wire n
  -- Right input wire.
  rhs : Wire n
  deriving DecidableEq, Repr

/-- Shift both input wires of a gate upward by `off`. -/
def Gate.shift {n : Nat} (off : Nat) (g : Gate n) : Gate n :=
  ⟨g.op, g.lhs.shift off, g.rhs.shift off⟩

/-- An explicit acyclic fan-in-2 Boolean circuit on `n` input bits over the full binary basis
`B₂`. Gate `i` (`i < size`) reads constants, primary inputs, or strictly earlier gates `< i`. -/
structure FanIn2Circuit (n : Nat) where
  -- Number of internal fan-in-2 gates (circuit size).
  size : Nat
  -- Gate table (only indices `< size` are active).
  gates : Nat → Gate n
  -- Topological acyclicity: every active gate reads only strictly earlier gates.
  acyclic : ∀ i, i < size → (gates i).lhs.ValidBefore i ∧ (gates i).rhs.ValidBefore i
  -- Output wire of the circuit.
  out : Wire n
  -- The output wire is valid below `size`.
  out_valid : out.ValidBefore size

/-- Helper to evaluate a wire given a bounded gate-evaluation callback. -/
def evalWireAux {n : Nat} (x : Fin n → Bool) {bound : Nat}
    (f : ∀ j, j < bound → Bool) : (w : Wire n) → w.ValidBefore bound → Bool
  | .const b, _ => b
  | .inp k, _ => x k
  | .gate g, hg => f g hg

/-- Evaluate internal gate `i` of a fan-in-2 circuit on input assignment `x`. -/
def FanIn2Circuit.evalGate {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < c.size then
    let g := c.gates i
    let hac := c.acyclic i h
    g.op.eval
      (evalWireAux x (fun j _ => c.evalGate x j) g.lhs hac.1)
      (evalWireAux x (fun j _ => c.evalGate x j) g.rhs hac.2)
  else false
termination_by i

/-- Evaluate an arbitrary wire in a fan-in-2 circuit on input assignment `x`. -/
def FanIn2Circuit.evalWire {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool) : Wire n → Bool
  | .const b => b
  | .inp k => x k
  | .gate g => c.evalGate x g

/-- Evaluate the output of a fan-in-2 circuit on input assignment `x`. -/
def FanIn2Circuit.eval {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool) : Bool :=
  c.evalWire x c.out

/-- Unfolding equation for `FanIn2Circuit.evalGate` at any active gate `i < c.size`. -/
theorem FanIn2Circuit.evalGate_eq {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool)
    {i : Nat} (hi : i < c.size) :
    c.evalGate x i =
      (c.gates i).op.eval (c.evalWire x (c.gates i).lhs) (c.evalWire x (c.gates i).rhs) := by
  rw [FanIn2Circuit.evalGate]
  simp only [hi, ↓reduceDIte]
  have haux : ∀ (w : Wire n) (hw : w.ValidBefore i),
      evalWireAux x (fun j _ => c.evalGate x j) w hw = c.evalWire x w := by
    intro w hw
    cases w <;> rfl
  rw [haux, haux]

/-- Helper to compute wire depth given a bounded gate-depth callback. -/
def wireDepthAux {n : Nat} {bound : Nat} (f : ∀ j, j < bound → Nat) :
    (w : Wire n) → w.ValidBefore bound → Nat
  | .const _, _ => 0
  | .inp _, _ => 0
  | .gate g, hg => f g hg

/-- Depth of internal gate `i` (length of longest path from constants/inputs to gate `i`). -/
def FanIn2Circuit.gateDepth {n : Nat} (c : FanIn2Circuit n) (i : Nat) : Nat :=
  if h : i < c.size then
    let g := c.gates i
    let hac := c.acyclic i h
    1 + max
      (wireDepthAux (fun j _ => c.gateDepth j) g.lhs hac.1)
      (wireDepthAux (fun j _ => c.gateDepth j) g.rhs hac.2)
  else 0
termination_by i

/-- Depth of a wire in a fan-in-2 circuit (`0` for constants and primary inputs). -/
def FanIn2Circuit.wireDepth {n : Nat} (c : FanIn2Circuit n) : Wire n → Nat
  | .const _ => 0
  | .inp _ => 0
  | .gate g => c.gateDepth g

/-- Depth of a fan-in-2 circuit (depth of its output wire). -/
def FanIn2Circuit.depth {n : Nat} (c : FanIn2Circuit n) : Nat :=
  c.wireDepth c.out

/-- Unfolding equation for `FanIn2Circuit.gateDepth` at any active gate `i < c.size`. -/
theorem FanIn2Circuit.gateDepth_eq {n : Nat} (c : FanIn2Circuit n) {i : Nat} (hi : i < c.size) :
    c.gateDepth i =
      1 + max (c.wireDepth (c.gates i).lhs) (c.wireDepth (c.gates i).rhs) := by
  rw [FanIn2Circuit.gateDepth]
  simp only [hi, ↓reduceDIte]
  have haux : ∀ (w : Wire n) (hw : w.ValidBefore i),
      wireDepthAux (fun j _ => c.gateDepth j) w hw = c.wireDepth w := by
    intro w hw
    cases w <;> rfl
  rw [haux, haux]

/-- Every gate `i` has depth at most `i + 1`. -/
theorem FanIn2Circuit.gateDepth_le_succ {n : Nat} (c : FanIn2Circuit n) (i : Nat) :
    c.gateDepth i ≤ i + 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      by_cases hi : i < c.size
      · rw [c.gateDepth_eq hi]
        have hac := c.acyclic i hi
        have hwire : ∀ (w : Wire n), w.ValidBefore i → c.wireDepth w ≤ i := by
          intro w hw
          cases w with
          | const _ => simp [FanIn2Circuit.wireDepth]
          | inp _ => simp [FanIn2Circuit.wireDepth]
          | gate g =>
              simp only [Wire.ValidBefore] at hw
              simp only [FanIn2Circuit.wireDepth]
              have := ih g hw
              omega
        have hl := hwire _ hac.1
        have hr := hwire _ hac.2
        omega
      · rw [FanIn2Circuit.gateDepth]
        simp [hi]

/-- Every fan-in-2 circuit has depth at most its size. -/
theorem FanIn2Circuit.depth_le_size {n : Nat} (c : FanIn2Circuit n) : c.depth ≤ c.size := by
  unfold FanIn2Circuit.depth
  have hv := c.out_valid
  cases h : c.out with
  | const _ => simp [FanIn2Circuit.wireDepth]
  | inp _ => simp [FanIn2Circuit.wireDepth]
  | gate g =>
      rw [h] at hv
      simp only [Wire.ValidBefore] at hv
      simp only [FanIn2Circuit.wireDepth]
      have := c.gateDepth_le_succ g
      omega

/-- Extract the gate predecessor list (length `0` or `1`) of a single wire. -/
def wirePreds {n : Nat} : Wire n → List Nat
  | .const _ => []
  | .inp _ => []
  | .gate g => [g]

/-- Extract the internal gate predecessor list (length `≤ 2`) of a gate. -/
def gatePreds {n : Nat} (g : Gate n) : List Nat :=
  wirePreds g.lhs ++ wirePreds g.rhs

/-- Every gate has at most two internal gate predecessors. -/
theorem gatePreds_length_le_two {n : Nat} (g : Gate n) : (gatePreds g).length ≤ 2 := by
  unfold gatePreds
  cases g.lhs <;> cases g.rhs <;> simp [wirePreds]

/-- Project a fan-in-2 circuit to its underlying `IdxDAG` of internal gates. -/
def circuitToIdxDAG {n : Nat} (c : FanIn2Circuit n) : IdxDAG where
  size := c.size
  preds := fun v => if v < c.size then gatePreds (c.gates v) else []
  pred_lt := by
    intro v hv u hu
    simp only [hv, ↓reduceIte, gatePreds, List.mem_append] at hu
    have hac := c.acyclic v hv
    rcases hu with hl | hr
    · cases h1 : (c.gates v).lhs with
      | const _ => simp [h1, wirePreds] at hl
      | inp _ => simp [h1, wirePreds] at hl
      | gate g =>
          simp only [h1, wirePreds, List.mem_singleton] at hl
          subst hl
          have h1' := hac.1
          rw [h1] at h1'
          exact h1'
    · cases h2 : (c.gates v).rhs with
      | const _ => simp [h2, wirePreds] at hr
      | inp _ => simp [h2, wirePreds] at hr
      | gate g =>
          simp only [h2, wirePreds, List.mem_singleton] at hr
          subst hr
          have h2' := hac.2
          rw [h2] at h2'
          exact h2'

/-- Every vertex in `circuitToIdxDAG c` has at most `2` predecessors. -/
theorem circuitToIdxDAG_preds_length_le_two {n : Nat} (c : FanIn2Circuit n) (v : Nat) :
    ((circuitToIdxDAG c).preds v).length ≤ 2 := by
  dsimp only [circuitToIdxDAG]
  split
  · exact gatePreds_length_le_two (c.gates v)
  · simp

/-- `circuitToIdxDAG c` has at most `2 * c.size` edges. -/
theorem circuitToIdxDAG_card_edges_le {n : Nat} (c : FanIn2Circuit n) :
    (circuitToIdxDAG c).edges.card ≤ 2 * c.size :=
  (circuitToIdxDAG c).card_edges_le 2 (circuitToIdxDAG_preds_length_le_two c)

/-- If the left wire of active gate `v` is `.gate u`, then `u` is a predecessor in
`circuitToIdxDAG c`. -/
theorem mem_circuitToIdxDAG_preds_lhs {n : Nat} (c : FanIn2Circuit n) {v u : Nat}
    (hv : v < c.size) (hl : (c.gates v).lhs = .gate u) :
    u ∈ (circuitToIdxDAG c).preds v := by
  simp [circuitToIdxDAG, hv, gatePreds, hl, wirePreds]

/-- If the right wire of active gate `v` is `.gate u`, then `u` is a predecessor in
`circuitToIdxDAG c`. -/
theorem mem_circuitToIdxDAG_preds_rhs {n : Nat} (c : FanIn2Circuit n) {v u : Nat}
    (hv : v < c.size) (hr : (c.gates v).rhs = .gate u) :
    u ∈ (circuitToIdxDAG c).preds v := by
  simp [circuitToIdxDAG, hv, gatePreds, hr, wirePreds]

/-! ## Section 2: Binary Boolean formulas (`BinFormula n`) and circuit embedding -/

/-- A binary Boolean formula (fan-out-1 tree circuit) on `n` input variables over `B₂`. -/
inductive BinFormula (n : Nat) where
  -- Boolean constant leaf.
  | const (b : Bool) : BinFormula n
  -- Primary input variable leaf.
  | inp (i : Fin n) : BinFormula n
  -- Internal binary gate combining two subformulas.
  | node (op : BinOp) (l r : BinFormula n) : BinFormula n
  deriving DecidableEq, Repr

/-- Evaluate a binary Boolean formula on input assignment `x`. -/
def BinFormula.eval {n : Nat} : BinFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .inp i, x => x i
  | .node op l r, x => op.eval (l.eval x) (r.eval x)

/-- Depth of a binary Boolean formula (`0` for leaves). -/
def BinFormula.depth {n : Nat} : BinFormula n → Nat
  | .const _ => 0
  | .inp _ => 0
  | .node _ l r => 1 + max l.depth r.depth

/-- Leaf count of a binary Boolean formula (`≥ 1`). -/
def BinFormula.leaves {n : Nat} : BinFormula n → Nat
  | .const _ => 1
  | .inp _ => 1
  | .node _ l r => l.leaves + r.leaves

/-- Internal gate count of a binary Boolean formula (`leaves - 1`). -/
def BinFormula.gateCount {n : Nat} : BinFormula n → Nat
  | .const _ => 0
  | .inp _ => 0
  | .node _ l r => l.gateCount + r.gateCount + 1

/-- Every binary formula has `leaves = gateCount + 1`. -/
theorem BinFormula.leaves_eq_gateCount_succ {n : Nat} (φ : BinFormula n) :
    φ.leaves = φ.gateCount + 1 := by
  induction φ with
  | const _ => rfl
  | inp _ => rfl
  | node _ _ _ ihl ihr => simp [BinFormula.leaves, BinFormula.gateCount]; omega

/-- Depth-2 `ite` multiplexer on binary formulas using `orOp`, `andOp`, and `andNotOp`. -/
def BinFormula.ite {n : Nat} (cond t e : BinFormula n) : BinFormula n :=
  .node .orOp (.node .andOp cond t) (.node .andNotOp cond e)

/-- Exact semantics of `BinFormula.ite`. -/
theorem BinFormula.eval_ite {n : Nat} (cond t e : BinFormula n) (x : Fin n → Bool) :
    (BinFormula.ite cond t e).eval x = if cond.eval x then t.eval x else e.eval x := by
  simp only [BinFormula.ite, BinFormula.eval]
  exact BinOp.ite_eq (cond.eval x) (t.eval x) (e.eval x)

/-- Depth of `BinFormula.ite`: strictly adds `2` to the maximum child depth. -/
theorem BinFormula.depth_ite {n : Nat} (cond t e : BinFormula n) :
    (BinFormula.ite cond t e).depth = 2 + max cond.depth (max t.depth e.depth) := by
  simp only [BinFormula.ite, BinFormula.depth]
  omega

/-- Combine two fan-in-2 circuits side by side with a new root binary gate `op`. -/
def FanIn2Circuit.combine {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) : FanIn2Circuit n where
  size := c1.size + c2.size + 1
  gates := fun i =>
    if i < c1.size then c1.gates i
    else if i < c1.size + c2.size then (c2.gates (i - c1.size)).shift c1.size
    else ⟨op, c1.out, c2.out.shift c1.size⟩
  acyclic := by
    intro i hi
    by_cases h1 : i < c1.size
    · simp only [h1, ↓reduceIte]
      exact c1.acyclic i h1
    · by_cases h2 : i < c1.size + c2.size
      · simp only [h1, h2, ↓reduceIte, Gate.shift]
        have hsub : i - c1.size < c2.size := by omega
        have hac2 := c2.acyclic (i - c1.size) hsub
        have heq : (i - c1.size) + c1.size = i := by omega
        have hl : ((c2.gates (i - c1.size)).lhs.shift c1.size).ValidBefore i := by
          have := hac2.1.shift (off := c1.size)
          rwa [heq] at this
        have hr : ((c2.gates (i - c1.size)).rhs.shift c1.size).ValidBefore i := by
          have := hac2.2.shift (off := c1.size)
          rwa [heq] at this
        exact ⟨hl, hr⟩
      · simp only [h1, h2, ↓reduceIte]
        have hi_eq : i = c1.size + c2.size := by omega
        rw [hi_eq]
        have h1v := c1.out_valid.mono (Nat.le_add_right c1.size c2.size)
        have h2v := c2.out_valid.shift (off := c1.size)
        rw [Nat.add_comm] at h2v
        exact ⟨h1v, h2v⟩
  out := .gate (c1.size + c2.size)
  out_valid := by simp [Wire.ValidBefore]

/-- Evaluation of gate `i < c1.size` inside `FanIn2Circuit.combine` matches `c1`. -/
theorem FanIn2Circuit.combine_evalGate_left {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) (x : Fin n → Bool) (i : Nat) (hi : i < c1.size) :
    (FanIn2Circuit.combine op c1 c2).evalGate x i = c1.evalGate x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      have hi' : i < (FanIn2Circuit.combine op c1 c2).size := by
        dsimp [FanIn2Circuit.combine]; omega
      rw [(FanIn2Circuit.combine op c1 c2).evalGate_eq x hi', c1.evalGate_eq x hi]
      have hg : (FanIn2Circuit.combine op c1 c2).gates i = c1.gates i := by
        dsimp [FanIn2Circuit.combine]; simp [hi]
      rw [hg]
      have hwire : ∀ (w : Wire n), w.ValidBefore i →
          (FanIn2Circuit.combine op c1 c2).evalWire x w = c1.evalWire x w := by
        intro w hw
        cases w with
        | const _ => rfl
        | inp _ => rfl
        | gate g =>
            simp only [Wire.ValidBefore] at hw
            exact ih g hw (lt_trans hw hi)
      have hac := c1.acyclic i hi
      rw [hwire _ hac.1, hwire _ hac.2]

/-- Evaluation of shifted gate `j + c1.size` inside `FanIn2Circuit.combine` matches `c2`. -/
theorem FanIn2Circuit.combine_evalGate_right {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) (x : Fin n → Bool) (j : Nat) (hj : j < c2.size) :
    (FanIn2Circuit.combine op c1 c2).evalGate x (j + c1.size) = c2.evalGate x j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      have hi' : j + c1.size < (FanIn2Circuit.combine op c1 c2).size := by
        dsimp [FanIn2Circuit.combine]; omega
      rw [(FanIn2Circuit.combine op c1 c2).evalGate_eq x hi', c2.evalGate_eq x hj]
      have hnot1 : ¬ (j + c1.size < c1.size) := by omega
      have h2 : j + c1.size < c1.size + c2.size := by omega
      have hsub : j + c1.size - c1.size = j := by omega
      have hg : (FanIn2Circuit.combine op c1 c2).gates (j + c1.size) =
          (c2.gates j).shift c1.size := by
        dsimp [FanIn2Circuit.combine]
        simp [hnot1, h2, hsub]
      rw [hg]
      dsimp only [Gate.shift]
      have hwire : ∀ (w : Wire n), w.ValidBefore j →
          (FanIn2Circuit.combine op c1 c2).evalWire x (w.shift c1.size) = c2.evalWire x w := by
        intro w hw
        cases w with
        | const _ => rfl
        | inp _ => rfl
        | gate g =>
            simp only [Wire.ValidBefore] at hw
            exact ih g hw (lt_trans hw hj)
      have hac := c2.acyclic j hj
      rw [hwire _ hac.1, hwire _ hac.2]

/-- Exact output evaluation of `FanIn2Circuit.combine`. -/
theorem FanIn2Circuit.combine_eval {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) (x : Fin n → Bool) :
    (FanIn2Circuit.combine op c1 c2).eval x = op.eval (c1.eval x) (c2.eval x) := by
  change (FanIn2Circuit.combine op c1 c2).evalGate x (c1.size + c2.size) =
    op.eval (c1.eval x) (c2.eval x)
  have htop : c1.size + c2.size < (FanIn2Circuit.combine op c1 c2).size := by
    dsimp [FanIn2Circuit.combine]; omega
  rw [(FanIn2Circuit.combine op c1 c2).evalGate_eq x htop]
  have h1 : ¬ (c1.size + c2.size < c1.size) := by omega
  have hg : (FanIn2Circuit.combine op c1 c2).gates (c1.size + c2.size) =
      ⟨op, c1.out, c2.out.shift c1.size⟩ := by
    dsimp [FanIn2Circuit.combine]; simp [h1]
  rw [hg]
  have hw1 : (FanIn2Circuit.combine op c1 c2).evalWire x c1.out = c1.eval x := by
    have hv := c1.out_valid
    cases h : c1.out with
    | const _ => simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, h]
    | inp _ => simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, h]
    | gate g =>
        rw [h] at hv
        simp only [Wire.ValidBefore] at hv
        simp only [FanIn2Circuit.eval, FanIn2Circuit.evalWire, h]
        exact FanIn2Circuit.combine_evalGate_left op c1 c2 x g hv
  have hw2 : (FanIn2Circuit.combine op c1 c2).evalWire x (c2.out.shift c1.size) = c2.eval x := by
    have hv := c2.out_valid
    cases h : c2.out with
    | const _ => simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, Wire.shift, h]
    | inp _ => simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, Wire.shift, h]
    | gate g =>
        rw [h] at hv
        simp only [Wire.ValidBefore] at hv
        simp only [FanIn2Circuit.eval, FanIn2Circuit.evalWire, Wire.shift, h]
        exact FanIn2Circuit.combine_evalGate_right op c1 c2 x g hv
  rw [hw1, hw2]

/-- Depth of gate `i < c1.size` inside `FanIn2Circuit.combine` matches `c1`. -/
theorem FanIn2Circuit.combine_gateDepth_left {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) (i : Nat) (hi : i < c1.size) :
    (FanIn2Circuit.combine op c1 c2).gateDepth i = c1.gateDepth i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      have hi' : i < (FanIn2Circuit.combine op c1 c2).size := by
        dsimp [FanIn2Circuit.combine]; omega
      rw [(FanIn2Circuit.combine op c1 c2).gateDepth_eq hi', c1.gateDepth_eq hi]
      have hg : (FanIn2Circuit.combine op c1 c2).gates i = c1.gates i := by
        dsimp [FanIn2Circuit.combine]; simp [hi]
      rw [hg]
      have hwire : ∀ (w : Wire n), w.ValidBefore i →
          (FanIn2Circuit.combine op c1 c2).wireDepth w = c1.wireDepth w := by
        intro w hw
        cases w with
        | const _ => rfl
        | inp _ => rfl
        | gate g =>
            simp only [Wire.ValidBefore] at hw
            exact ih g hw (lt_trans hw hi)
      have hac := c1.acyclic i hi
      rw [hwire _ hac.1, hwire _ hac.2]

/-- Depth of shifted gate `j + c1.size` inside `FanIn2Circuit.combine` matches `c2`. -/
theorem FanIn2Circuit.combine_gateDepth_right {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) (j : Nat) (hj : j < c2.size) :
    (FanIn2Circuit.combine op c1 c2).gateDepth (j + c1.size) = c2.gateDepth j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      have hi' : j + c1.size < (FanIn2Circuit.combine op c1 c2).size := by
        dsimp [FanIn2Circuit.combine]; omega
      rw [(FanIn2Circuit.combine op c1 c2).gateDepth_eq hi', c2.gateDepth_eq hj]
      have hnot1 : ¬ (j + c1.size < c1.size) := by omega
      have h2 : j + c1.size < c1.size + c2.size := by omega
      have hsub : j + c1.size - c1.size = j := by omega
      have hg : (FanIn2Circuit.combine op c1 c2).gates (j + c1.size) =
          (c2.gates j).shift c1.size := by
        dsimp [FanIn2Circuit.combine]
        simp [hnot1, h2, hsub]
      rw [hg]
      dsimp only [Gate.shift]
      have hwire : ∀ (w : Wire n), w.ValidBefore j →
          (FanIn2Circuit.combine op c1 c2).wireDepth (w.shift c1.size) = c2.wireDepth w := by
        intro w hw
        cases w with
        | const _ => rfl
        | inp _ => rfl
        | gate g =>
            simp only [Wire.ValidBefore] at hw
            exact ih g hw (lt_trans hw hj)
      have hac := c2.acyclic j hj
      rw [hwire _ hac.1, hwire _ hac.2]

/-- Exact output depth of `FanIn2Circuit.combine`. -/
theorem FanIn2Circuit.combine_depth {n : Nat} (op : BinOp)
    (c1 c2 : FanIn2Circuit n) :
    (FanIn2Circuit.combine op c1 c2).depth = 1 + max c1.depth c2.depth := by
  change (FanIn2Circuit.combine op c1 c2).gateDepth (c1.size + c2.size) =
    1 + max c1.depth c2.depth
  have htop : c1.size + c2.size < (FanIn2Circuit.combine op c1 c2).size := by
    dsimp [FanIn2Circuit.combine]; omega
  rw [(FanIn2Circuit.combine op c1 c2).gateDepth_eq htop]
  have h1 : ¬ (c1.size + c2.size < c1.size) := by omega
  have hg : (FanIn2Circuit.combine op c1 c2).gates (c1.size + c2.size) =
      ⟨op, c1.out, c2.out.shift c1.size⟩ := by
    dsimp [FanIn2Circuit.combine]; simp [h1]
  rw [hg]
  have hw1 : (FanIn2Circuit.combine op c1 c2).wireDepth c1.out = c1.depth := by
    have hv := c1.out_valid
    cases h : c1.out with
    | const _ => simp [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, h]
    | inp _ => simp [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, h]
    | gate g =>
        rw [h] at hv
        simp only [Wire.ValidBefore] at hv
        simp only [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, h]
        exact FanIn2Circuit.combine_gateDepth_left op c1 c2 g hv
  have hw2 : (FanIn2Circuit.combine op c1 c2).wireDepth (c2.out.shift c1.size) = c2.depth := by
    have hv := c2.out_valid
    cases h : c2.out with
    | const _ => simp [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, Wire.shift, h]
    | inp _ => simp [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, Wire.shift, h]
    | gate g =>
        rw [h] at hv
        simp only [Wire.ValidBefore] at hv
        simp only [FanIn2Circuit.depth, FanIn2Circuit.wireDepth, Wire.shift, h]
        exact FanIn2Circuit.combine_gateDepth_right op c1 c2 g hv
  rw [hw1, hw2]

/-- Embed a binary Boolean formula into a fan-in-2 circuit with exact size and depth. -/
def BinFormula.toCircuit {n : Nat} : BinFormula n → FanIn2Circuit n
  | .const b =>
      { size := 0
        gates := fun _ => ⟨.constFalse, .const false, .const false⟩
        acyclic := fun _ h => by omega
        out := .const b
        out_valid := trivial }
  | .inp i =>
      { size := 0
        gates := fun _ => ⟨.constFalse, .const false, .const false⟩
        acyclic := fun _ h => by omega
        out := .inp i
        out_valid := trivial }
  | .node op l r => FanIn2Circuit.combine op l.toCircuit r.toCircuit

/-- Exact evaluation preservation of `BinFormula.toCircuit`. -/
theorem BinFormula.toCircuit_eval {n : Nat} (φ : BinFormula n) (x : Fin n → Bool) :
    φ.toCircuit.eval x = φ.eval x := by
  induction φ with
  | const b => rfl
  | inp i => rfl
  | node op l r ihl ihr =>
      simp only [BinFormula.toCircuit, BinFormula.eval]
      rw [FanIn2Circuit.combine_eval, ihl, ihr]

/-- Exact depth preservation of `BinFormula.toCircuit`. -/
theorem BinFormula.toCircuit_depth {n : Nat} (φ : BinFormula n) :
    φ.toCircuit.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | inp _ => rfl
  | node op l r ihl ihr =>
      simp only [BinFormula.toCircuit, BinFormula.depth]
      rw [FanIn2Circuit.combine_depth, ihl, ihr]

/-- Exact gate-count preservation of `BinFormula.toCircuit`. -/
theorem BinFormula.toCircuit_size {n : Nat} (φ : BinFormula n) :
    φ.toCircuit.size = φ.gateCount := by
  induction φ with
  | const _ => rfl
  | inp _ => rfl
  | node op l r ihl ihr =>
      simp only [BinFormula.toCircuit, BinFormula.gateCount, FanIn2Circuit.combine, ihl, ihr]

/-- Helper to unwind a wire into a binary formula given a bounded gate-unwinding callback. -/
def unwindWireAux {n : Nat} {bound : Nat} (f : ∀ j, j < bound → BinFormula n) :
    (w : Wire n) → w.ValidBefore bound → BinFormula n
  | .const b, _ => .const b
  | .inp k, _ => .inp k
  | .gate g, hg => f g hg

/-- Unwind gate `i` of a fan-in-2 circuit into an equivalent binary formula of identical depth. -/
def FanIn2Circuit.unwindGate {n : Nat} (c : FanIn2Circuit n) (i : Nat) : BinFormula n :=
  if h : i < c.size then
    let g := c.gates i
    let hac := c.acyclic i h
    .node g.op
      (unwindWireAux (fun j _ => c.unwindGate j) g.lhs hac.1)
      (unwindWireAux (fun j _ => c.unwindGate j) g.rhs hac.2)
  else .const false
termination_by i

/-- Unwind a wire of a fan-in-2 circuit into an equivalent binary formula. -/
def FanIn2Circuit.unwindWire {n : Nat} (c : FanIn2Circuit n) : Wire n → BinFormula n
  | .const b => .const b
  | .inp k => .inp k
  | .gate g => c.unwindGate g

/-- Unwind a fan-in-2 circuit into an equivalent binary formula of the exact same depth. -/
def FanIn2Circuit.unwind {n : Nat} (c : FanIn2Circuit n) : BinFormula n :=
  c.unwindWire c.out

/-- Unwinding a gate preserves exact Boolean evaluation. -/
theorem FanIn2Circuit.unwindGate_eval {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool)
    (i : Nat) : (c.unwindGate i).eval x = c.evalGate x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      by_cases hi : i < c.size
      · rw [FanIn2Circuit.unwindGate, c.evalGate_eq x hi]
        simp only [hi, ↓reduceDIte, BinFormula.eval]
        have haux : ∀ (w : Wire n) (hw : w.ValidBefore i),
            (unwindWireAux (fun j _ => c.unwindGate j) w hw).eval x = c.evalWire x w := by
          intro w hw
          cases w with
          | const _ => rfl
          | inp _ => rfl
          | gate g =>
              simp only [Wire.ValidBefore] at hw
              exact ih g hw
        rw [haux, haux]
      · rw [FanIn2Circuit.unwindGate, FanIn2Circuit.evalGate]
        simp [hi, BinFormula.eval]

/-- Unwinding a fan-in-2 circuit preserves exact Boolean evaluation on every input. -/
theorem FanIn2Circuit.unwind_eval {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool) :
    c.unwind.eval x = c.eval x := by
  unfold FanIn2Circuit.unwind FanIn2Circuit.eval
  cases c.out with
  | const _ => rfl
  | inp _ => rfl
  | gate g => exact c.unwindGate_eval x g

/-- Unwinding a gate preserves exact depth. -/
theorem FanIn2Circuit.unwindGate_depth {n : Nat} (c : FanIn2Circuit n) (i : Nat) :
    (c.unwindGate i).depth = c.gateDepth i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      by_cases hi : i < c.size
      · rw [FanIn2Circuit.unwindGate, c.gateDepth_eq hi]
        simp only [hi, ↓reduceDIte, BinFormula.depth]
        have haux : ∀ (w : Wire n) (hw : w.ValidBefore i),
            (unwindWireAux (fun j _ => c.unwindGate j) w hw).depth = c.wireDepth w := by
          intro w hw
          cases w with
          | const _ => rfl
          | inp _ => rfl
          | gate g =>
              simp only [Wire.ValidBefore] at hw
              exact ih g hw
        rw [haux, haux]
      · rw [FanIn2Circuit.unwindGate, FanIn2Circuit.gateDepth]
        simp [hi, BinFormula.depth]

/-- Unwinding a fan-in-2 circuit preserves exact depth. -/
theorem FanIn2Circuit.unwind_depth {n : Nat} (c : FanIn2Circuit n) :
    c.unwind.depth = c.depth := by
  unfold FanIn2Circuit.unwind FanIn2Circuit.depth
  cases c.out with
  | const _ => rfl
  | inp _ => rfl
  | gate g => exact c.unwindGate_depth g

/-! ## Section 3: Paterson–Valiant two-player pebble game (`PVWin`, `PVWinIn`) -/

/-- The **Paterson–Valiant two-player pebble game** localized to the topological vertex interval
`[lo, hi)`. `PVWinIn G lo hi K target R` holds iff Pebbler has an `R`-round winning strategy
for `target` given known (accepted) gate set `K`, querying only gates `v ∈ [lo, hi)`. -/
inductive PVWinIn (G : IdxDAG) (lo hi : Nat) : Finset Nat → Nat → Nat → Prop where
  -- Immediate win: `target` is already known, or every gate predecessor of `target` is known.
  | win_now {K : Finset Nat} {target R : Nat} :
      (target ∈ K ∨ ∀ u ∈ G.preds target, u ∈ K) → PVWinIn G lo hi K target R
  -- One round: Pebbler selects a gate `v ∈ [lo, hi)`; Challenger either challenges `v`
  -- (shifting the active target to `v`) or accepts `v` (adding `v` to `K`).
  | step {K : Finset Nat} {target R : Nat} (v : Nat) :
      lo ≤ v → v < hi →
      PVWinIn G lo hi K v R →
      PVWinIn G lo hi (insert v K) target R →
      PVWinIn G lo hi K target (R + 1)

/-- The unrestricted Paterson–Valiant two-player pebble game on `G`: all gates `< G.size` may be
queried. -/
abbrev PVWin (G : IdxDAG) (K : Finset Nat) (target R : Nat) : Prop :=
  PVWinIn G 0 G.size K target R

/-- Winning an interval game on `[lo, hi)` is monotone under enlarging the known set `K`. -/
theorem PVWinIn.mono_K {G : IdxDAG} {lo hi : Nat} {K K' : Finset Nat} {target R : Nat}
    (h : PVWinIn G lo hi K target R) (hsub : K ⊆ K') : PVWinIn G lo hi K' target R := by
  induction h generalizing K' with
  | win_now hnow =>
      apply PVWinIn.win_now
      rcases hnow with ht | hp
      · exact Or.inl (hsub ht)
      · exact Or.inr (fun u hu => hsub (hp u hu))
  | step v hlo hhi _ _ ihc iha =>
      exact PVWinIn.step v hlo hhi (ihc hsub) (iha (Finset.insert_subset_insert v hsub))

/-- Winning an interval game is monotone in the round budget `R`. -/
theorem PVWinIn.mono_R {G : IdxDAG} {lo hi : Nat} {K : Finset Nat} {target R R' : Nat}
    (h : PVWinIn G lo hi K target R) (hRR' : R ≤ R') : PVWinIn G lo hi K target R' := by
  induction h generalizing R' with
  | win_now hnow => exact PVWinIn.win_now hnow
  | step v hlo hhi _ _ ihc iha =>
      cases R' with
      | zero => omega
      | succ R'' =>
          exact PVWinIn.step v hlo hhi (ihc (by omega)) (iha (by omega))

/-- Winning an interval game is monotone under widening the allowed query interval `[lo, hi)`. -/
theorem PVWinIn.mono_interval {G : IdxDAG} {lo hi lo' hi' : Nat} {K : Finset Nat}
    {target R : Nat} (h : PVWinIn G lo hi K target R) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    PVWinIn G lo' hi' K target R := by
  induction h with
  | win_now hnow => exact PVWinIn.win_now hnow
  | step v hvlo hvhi _ _ ihc iha =>
      exact PVWinIn.step v (le_trans hlo hvlo) (lt_of_lt_of_le hvhi hhi) ihc iha

/-- **Batch-query lemma:** querying a list `L` of gates inside `[lo, hi)` one by one wins in
`L.length + R` rounds whenever every gate in `L` can be defended in `R` rounds and `target`
can be won in `R` rounds once all of `L` is accepted. -/
theorem pvWinIn_batch {G : IdxDAG} {lo hi : Nat} {K : Finset Nat} {target R : Nat}
    (L : List Nat) (hbounds : ∀ v ∈ L, lo ≤ v ∧ v < hi)
    (hchal : ∀ v ∈ L, PVWinIn G lo hi K v R)
    (hacc : PVWinIn G lo hi (K ∪ L.toFinset) target R) :
    PVWinIn G lo hi K target (L.length + R) := by
  induction L generalizing K with
  | nil =>
      simpa using hacc
  | cons v vs ih =>
      simp only [List.length_cons, Nat.succ_add]
      have hv_b := hbounds v (by simp)
      have hv_c := hchal v (by simp)
      refine PVWinIn.step v hv_b.1 hv_b.2 (hv_c.mono_R (by omega)) ?_
      apply ih
      · intro w hw; exact hbounds w (by simp [hw])
      · intro w hw; exact (hchal w (by simp [hw])).mono_K (Finset.subset_insert v K)
      · have hEq : insert v K ∪ vs.toFinset = K ∪ (v :: vs).toFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
          tauto
        rw [hEq]
        exact hacc

/-- **Cut-below equivalence:** if two known sets `K₁, K₂` agree upward on `[mid, hi)` (`K₁ ⊆ K₂`
on `[mid, hi)`) and every edge entering `[mid, hi)` from `< mid` already has its tail in `K₂`,
then any `[mid, hi)`-localized winning strategy under `K₁` transfers directly to `K₂`. -/
theorem pvWinIn_of_cut_below {G : IdxDAG} {mid hi : Nat} {K₁ K₂ : Finset Nat}
    {target R : Nat} (hhi : hi ≤ G.size) (htlo : mid ≤ target) (hthi : target < hi)
    (hsub : ∀ w, mid ≤ w → w < hi → w ∈ K₁ → w ∈ K₂)
    (hcut : ∀ v, mid ≤ v → v < hi → v ∉ K₂ → ∀ u ∈ G.preds v, u < mid → u ∈ K₂)
    (hwin : PVWinIn G mid hi K₁ target R) :
    PVWinIn G mid hi K₂ target R := by
  induction hwin generalizing K₂ with
  | @win_now K₁ target R hnow =>
      apply PVWinIn.win_now
      rcases hnow with ht | hp
      · exact Or.inl (hsub target htlo hthi ht)
      · by_cases ht2 : target ∈ K₂
        · exact Or.inl ht2
        · right
          intro u hu
          by_cases hum : u < mid
          · exact hcut target htlo hthi ht2 u hu hum
          · have hlt := G.pred_lt target (lt_of_lt_of_le hthi hhi) u hu
            exact hsub u (by omega) (lt_trans hlt hthi) (hp u hu)
  | @step K₁ target R v hvlo hvhi _ _ ihc iha =>
      refine PVWinIn.step v hvlo hvhi (ihc hvlo hvhi hsub hcut) ?_
      apply iha htlo hthi
      · intro w hwlo hwhi hw
        simp only [Finset.mem_insert] at hw ⊢
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (hsub w hwlo hwhi hw)
      · intro w hwlo hwhi hw u hu hum
        have hw' : w ∉ K₂ := fun h => hw (Finset.mem_insert_of_mem h)
        exact Finset.mem_insert_of_mem (hcut w hwlo hwhi hw' u hu hum)

/-- **Shallow-prefix stripping lemma:** for any fan-in-2 DAG `G` and topological split
`lo ≤ mid ≤ hi`, if every target in `[lo, mid)` is winnable in `R_B` rounds under `K`
(with all `< lo` known) and every target in `[mid, hi)` is winnable in `R_U` rounds once
`< mid` is known, then every target in `[lo, hi)` is winnable in `R_U + 2 + R_B` rounds. -/
theorem pvWinIn_strip_prefix {G : IdxDAG} (hdeg : ∀ v, (G.preds v).length ≤ 2)
    {lo mid hi R_B R_U : Nat} {K : Finset Nat}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hknown : ∀ w, w < lo → w ∈ K)
    (hB : ∀ t, lo ≤ t → t < mid → PVWinIn G lo mid K t R_B)
    (hU : ∀ t, mid ≤ t → t < hi → PVWinIn G mid hi (K ∪ Finset.range mid) t R_U) :
    ∀ t, lo ≤ t → t < hi → PVWinIn G lo hi K t (R_U + 2 + R_B) := by
  intro t htlo hthi
  by_cases htm : t < mid
  · exact ((hB t htlo htm).mono_interval (le_refl lo) hmh).mono_R (by omega)
  · have htmid : mid ≤ t := by omega
    have haux : ∀ (K' : Finset Nat) (t' R' : Nat),
        K ⊆ K' → mid ≤ t' → t' < hi →
        PVWinIn G mid hi (K' ∪ Finset.range mid) t' R' →
        PVWinIn G lo hi K' t' (R' + 2 + R_B) := by
      intro K' t' R' hKK' ht'lo ht'hi hwin
      generalize hKeq : K' ∪ Finset.range mid = K₁ at hwin
      induction hwin generalizing K' with
      | @win_now K₁ t' R' hnow =>
          subst hKeq
          rcases hnow with htmem | hpreds
          · simp only [Finset.mem_union, Finset.mem_range] at htmem
            have htK' : t' ∈ K' := by
              rcases htmem with h1 | h2
              · exact h1
              · omega
            exact PVWinIn.win_now (Or.inl htK')
          · classical
            let L : List Nat := (G.preds t').filter (fun u => decide (u ∉ K'))
            have hLlen : L.length ≤ 2 :=
              le_trans (List.length_filter_le _ _) (hdeg t')
            have hLmem : ∀ u ∈ L, u ∈ G.preds t' ∧ u ∉ K' := by
              intro u hu
              simp only [L, List.mem_filter, decide_eq_true_eq] at hu
              exact hu
            have hLbounds : ∀ u ∈ L, lo ≤ u ∧ u < mid := by
              intro u hu
              obtain ⟨hup, huK'⟩ := hLmem u hu
              have humin : u ∈ K' ∪ Finset.range mid := hpreds u hup
              simp only [Finset.mem_union, Finset.mem_range] at humin
              have hum : u < mid := by
                rcases humin with h1 | h2
                · exact absurd h1 huK'
                · exact h2
              have hulo : lo ≤ u := by
                by_contra hlt
                exact huK' (hKK' (hknown u (by omega)))
              exact ⟨hulo, hum⟩
            have hbatch : PVWinIn G lo hi K' t' (L.length + R_B) := by
              apply pvWinIn_batch L
              · intro u hu
                have hb := hLbounds u hu
                exact ⟨hb.1, lt_of_lt_of_le hb.2 hmh⟩
              · intro u hu
                have hb := hLbounds u hu
                exact ((hB u hb.1 hb.2).mono_interval (le_refl lo) hmh).mono_K hKK'
              · apply PVWinIn.win_now
                right
                intro u hu
                by_cases huK' : u ∈ K'
                · exact Finset.mem_union_left _ huK'
                · apply Finset.mem_union_right
                  rw [List.mem_toFinset]
                  simp [L, hu, huK']
            exact hbatch.mono_R (by omega)
      | @step K₁ t' R' v hvlo hvhi _ _ ihc iha =>
          have hstep : R' + 1 + 2 + R_B = (R' + 2 + R_B) + 1 := by omega
          rw [hstep]
          refine PVWinIn.step v (le_trans hlm hvlo) hvhi
            (ihc K' hKK' hvlo hvhi hKeq) ?_
          apply iha (insert v K') (Finset.Subset.trans hKK' (Finset.subset_insert v K'))
            ht'lo ht'hi
          rw [← hKeq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
    exact haux K t R_U (Finset.Subset.refl K) htmid hthi (hU t htmid hthi)

/-! ## Section 4: Exact game-to-circuit compiler (`pv_game_to_depth_circuit`) -/

/-- Helper: compile a single wire of gate `target` into a depth-0 formula when all gate
predecessors of `target` belong to `K` and are supplied by `env`. -/
def compileKnownWire {n : Nat} (env : Nat → Bool) : Wire n → BinFormula n
  | .const b => .const b
  | .inp i => .inp i
  | .gate u => .const (env u)

/-- `compileKnownWire` always has depth `0`. -/
theorem compileKnownWire_depth {n : Nat} (env : Nat → Bool) (w : Wire n) :
    (compileKnownWire env w).depth = 0 := by
  cases w <;> rfl

/-- Evaluation of `compileKnownWire` agrees with `c.evalWire x` whenever `env` agrees with
`c.evalGate x` on any gate referenced by `w`. -/
theorem compileKnownWire_eval {n : Nat} (c : FanIn2Circuit n) (x : Fin n → Bool)
    (env : Nat → Bool) (w : Wire n)
    (hagree : ∀ u, w = .gate u → env u = c.evalGate x u) :
    (compileKnownWire env w).eval x = c.evalWire x w := by
  cases w with
  | const b => rfl
  | inp i => rfl
  | gate u =>
      simp only [compileKnownWire, BinFormula.eval, FanIn2Circuit.evalWire]
      exact hagree u rfl

/-- **Exact game-to-formula compiler (inductive core):** any winning `R`-round strategy in
`PVWin (circuitToIdxDAG c) K target R` compiles, for any speculated assignment `env` on `K`,
into a binary formula `φ` of depth `≤ 2 * R + 1` that evaluates to `c.evalGate x target` on
every input `x` consistent with `env` on `K`. -/
theorem pv_game_to_formula_aux {n : Nat} (c : FanIn2Circuit n) {K : Finset Nat}
    {target R : Nat} (ht : target < c.size)
    (hwin : PVWin (circuitToIdxDAG c) K target R) :
    ∀ env : Nat → Bool, ∃ φ : BinFormula n, φ.depth ≤ 2 * R + 1 ∧
      ∀ x : Fin n → Bool, (∀ g ∈ K, g < c.size → env g = c.evalGate x g) →
        φ.eval x = c.evalGate x target := by
  induction hwin with
  | @win_now K target R hnow =>
      intro env
      rcases hnow with htK | hpreds
      · refine ⟨.const (env target), by simp [BinFormula.depth], ?_⟩
        intro x hagree
        exact hagree target htK ht
      · let g := c.gates target
        let φ : BinFormula n :=
          .node g.op (compileKnownWire env g.lhs) (compileKnownWire env g.rhs)
        refine ⟨φ, ?_, ?_⟩
        · simp only [φ, BinFormula.depth, compileKnownWire_depth]
          omega
        · intro x hagree
          rw [c.evalGate_eq x ht]
          simp only [φ, BinFormula.eval]
          have hl : (compileKnownWire env g.lhs).eval x = c.evalWire x g.lhs := by
            apply compileKnownWire_eval
            intro u hu
            have hmem : u ∈ (circuitToIdxDAG c).preds target :=
              mem_circuitToIdxDAG_preds_lhs c ht hu
            have hult : u < c.size := lt_trans ((circuitToIdxDAG c).pred_lt target ht u hmem) ht
            exact hagree u (hpreds u hmem) hult
          have hr : (compileKnownWire env g.rhs).eval x = c.evalWire x g.rhs := by
            apply compileKnownWire_eval
            intro u hu
            have hmem : u ∈ (circuitToIdxDAG c).preds target :=
              mem_circuitToIdxDAG_preds_rhs c ht hu
            have hult : u < c.size := lt_trans ((circuitToIdxDAG c).pred_lt target ht u hmem) ht
            exact hagree u (hpreds u hmem) hult
          rw [hl, hr]
  | @step K target R v _ hvhi _ _ ihc iha =>
      intro env
      have hv_lt : v < c.size := hvhi
      obtain ⟨φv, hdv, hev⟩ := ihc hv_lt env
      let envF : Nat → Bool := fun u => if u = v then false else env u
      let envT : Nat → Bool := fun u => if u = v then true else env u
      obtain ⟨φ0, hd0, he0⟩ := iha ht envF
      obtain ⟨φ1, hd1, he1⟩ := iha ht envT
      refine ⟨BinFormula.ite φv φ1 φ0, ?_, ?_⟩
      · rw [BinFormula.depth_ite]
        omega
      · intro x hagree
        rw [BinFormula.eval_ite, hev x hagree]
        cases hval : c.evalGate x v with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply he0 x
            intro g hg hglt
            simp only [Finset.mem_insert] at hg
            rcases hg with rfl | hgK
            · simp [envF, hval]
            · by_cases hgv : g = v
              · subst hgv; simp [envF, hval]
              · simp [envF, hgv, hagree g hgK hglt]
        | true =>
            simp only [↓reduceIte]
            apply he1 x
            intro g hg hglt
            simp only [Finset.mem_insert] at hg
            rcases hg with rfl | hgK
            · simp [envT, hval]
            · by_cases hgv : g = v
              · subst hgv; simp [envT, hval]
              · simp [envT, hgv, hagree g hgK hglt]

/-- **Exact game-to-circuit compiler:** any winning `R`-round strategy in
`PVWin (circuitToIdxDAG c) ∅ target R` compiles unconditionally into an equivalent fan-in-2
Boolean circuit computing gate `target` in depth `≤ 2 * R + 1`. -/
theorem pv_game_to_depth_circuit_gate {n : Nat} (c : FanIn2Circuit n) {target R : Nat}
    (ht : target < c.size) (hwin : PVWin (circuitToIdxDAG c) ∅ target R) :
    ∃ c' : FanIn2Circuit n, c'.depth ≤ 2 * R + 1 ∧
      ∀ x : Fin n → Bool, c'.eval x = c.evalGate x target := by
  obtain ⟨φ, hd, hev⟩ := pv_game_to_formula_aux c ht hwin (fun _ => false)
  refine ⟨φ.toCircuit, ?_, ?_⟩
  · rw [φ.toCircuit_depth]; exact hd
  · intro x
    rw [φ.toCircuit_eval]
    exact hev x (fun g hg => absurd hg (Finset.notMem_empty g))

/-- **Exact game-to-circuit compiler (circuit output form):** if Pebbler wins the `R`-round
Paterson–Valiant pebble game on every gate of `c` (or specifically on `c.out` when `c.out` is
a gate), then `c` has an equivalent fan-in-2 circuit of depth `≤ 2 * R + 1`. -/
theorem pv_game_to_depth_circuit {n : Nat} (c : FanIn2Circuit n) (R : Nat)
    (hwin : ∀ g, g < c.size → PVWin (circuitToIdxDAG c) ∅ g R) :
    ∃ c' : FanIn2Circuit n, c'.depth ≤ 2 * R + 1 ∧
      ∀ x : Fin n → Bool, c'.eval x = c.eval x := by
  have hv := c.out_valid
  cases hout : c.out with
  | const b =>
      refine ⟨(BinFormula.const b).toCircuit, ?_, ?_⟩
      · simp [BinFormula.toCircuit_depth, BinFormula.depth]
      · intro x
        rw [BinFormula.toCircuit_eval]
        simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, hout, BinFormula.eval]
  | inp i =>
      refine ⟨(BinFormula.inp i).toCircuit, ?_, ?_⟩
      · simp [BinFormula.toCircuit_depth, BinFormula.depth]
      · intro x
        rw [BinFormula.toCircuit_eval]
        simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, hout, BinFormula.eval]
  | gate g =>
      rw [hout] at hv
      simp only [Wire.ValidBefore] at hv
      obtain ⟨c', hd, hev⟩ := pv_game_to_depth_circuit_gate c hv (hwin g hv)
      refine ⟨c', hd, ?_⟩
      intro x
      rw [hev x]
      simp [FanIn2Circuit.eval, FanIn2Circuit.evalWire, hout]

/-! ## Section 5: Spira's tree specialization of the Paterson–Valiant pebble game -/

/-- A fan-in-2 index DAG `G` is a **tree DAG** (`IsTreeDAG G`) if every gate has distinct
predecessors (`Nodup`) and fan-out at most `1`: no gate appears in the predecessor lists of
two distinct gates. -/
def IsTreeDAG (G : IdxDAG) : Prop :=
  (∀ v, (G.preds v).length ≤ 2) ∧
  (∀ v, (G.preds v).Nodup) ∧
  (∀ u v₁ v₂, v₁ < G.size → v₂ < G.size → u ∈ G.preds v₁ → u ∈ G.preds v₂ → v₁ = v₂)

/-- Active ancestor cone of vertex `v` in `G` outside the known set `K`. -/
def ancCone (G : IdxDAG) (K : Finset Nat) (v : Nat) : Finset Nat :=
  if _h : v < G.size ∧ v ∉ K then
    insert v ((G.preds v).attach.foldr (fun ⟨u, _⟩ acc => ancCone G K u ∪ acc) ∅)
  else ∅
termination_by v
decreasing_by exact G.pred_lt v _h.1 u ‹_›

/-- Unfolding lemma for `ancCone` when `v < G.size` and `v ∉ K`. -/
theorem ancCone_eq {G : IdxDAG} {K : Finset Nat} {v : Nat} (hv : v < G.size) (hvK : v ∉ K) :
    ancCone G K v =
      insert v ((G.preds v).foldr (fun u acc => ancCone G K u ∪ acc) ∅) := by
  rw [ancCone]
  simp only [hv, hvK, not_false_eq_true, and_self, ↓reduceDIte]
  congr 1
  have hfold : ∀ (L : List Nat) (hL : ∀ u ∈ L, u ∈ G.preds v),
      L.attach.foldr (fun ⟨u, _⟩ acc => ancCone G K u ∪ acc) ∅ =
        L.foldr (fun u acc => ancCone G K u ∪ acc) ∅ := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a as ih =>
        simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
        congr 1
        exact ih (fun u hu => hL u (List.mem_cons_of_mem a hu))
  exact hfold (G.preds v) (fun _ h => h)

/-- When `v ∈ K` or `v ≥ G.size`, the active ancestor cone is empty. -/
theorem ancCone_eq_empty {G : IdxDAG} {K : Finset Nat} {v : Nat}
    (h : ¬ (v < G.size ∧ v ∉ K)) : ancCone G K v = ∅ := by
  rw [ancCone]
  simp [h]

/-- Membership characterization for `foldr (fun u acc => f u ∪ acc) ∅`. -/
theorem mem_foldr_union {α : Type*} [DecidableEq α] (f : Nat → Finset α) (L : List Nat) (x : α) :
    x ∈ L.foldr (fun u acc => f u ∪ acc) ∅ ↔ ∃ u ∈ L, x ∈ f u := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (ha | ⟨u, hu, hxu⟩)
        · exact ⟨a, Or.inl rfl, ha⟩
        · exact ⟨u, Or.inr hu, hxu⟩
      · rintro ⟨u, rfl | hu, hxu⟩
        · exact Or.inl hxu
        · exact Or.inr ⟨u, hu, hxu⟩

/-- Every element of `ancCone G K v` is `≤ v`, `< G.size`, and not in `K`. -/
theorem ancCone_mem_spec {G : IdxDAG} {K : Finset Nat} {v x : Nat}
    (hx : x ∈ ancCone G K v) : x ≤ v ∧ x < G.size ∧ x ∉ K := by
  induction v using Nat.strongRecOn generalizing x with
  | ind v ih =>
      by_cases hv : v < G.size ∧ v ∉ K
      · rw [ancCone_eq hv.1 hv.2, Finset.mem_insert, mem_foldr_union] at hx
        rcases hx with hxv | ⟨u, hu, hxu⟩
        · subst hxv; exact ⟨le_refl _, hv.1, hv.2⟩
        · have huv := G.pred_lt v hv.1 u hu
          have hspec := ih u huv hxu
          exact ⟨le_trans hspec.1 (le_of_lt huv), hspec.2.1, hspec.2.2⟩
      · rw [ancCone_eq_empty hv] at hx
        exact absurd hx (Finset.notMem_empty x)

/-- Every active vertex `v` belongs to its own active ancestor cone. -/
theorem self_mem_ancCone {G : IdxDAG} {K : Finset Nat} {v : Nat}
    (hv : v < G.size) (hvK : v ∉ K) : v ∈ ancCone G K v := by
  rw [ancCone_eq hv hvK]
  exact Finset.mem_insert_self _ _

/-- Active ancestor cones are transitive: if `u ∈ ancCone G K v`, then
`ancCone G K u ⊆ ancCone G K v`. -/
theorem ancCone_subset_of_mem {G : IdxDAG} {K : Finset Nat} {v u : Nat}
    (hu : u ∈ ancCone G K v) : ancCone G K u ⊆ ancCone G K v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      by_cases hv : v < G.size ∧ v ∉ K
      · rw [ancCone_eq hv.1 hv.2, Finset.mem_insert, mem_foldr_union] at hu
        rcases hu with rfl | ⟨w, hw, huw⟩
        · exact Finset.Subset.refl _
        · intro x hx
          have hsub := ih w (G.pred_lt v hv.1 w hw) huw hx
          rw [ancCone_eq hv.1 hv.2, Finset.mem_insert, mem_foldr_union]
          exact Or.inr ⟨w, hw, hsub⟩
      · rw [ancCone_eq_empty hv] at hu
        exact absurd hu (Finset.notMem_empty u)

/-- Enlarging `K` shrinks active ancestor cones. -/
theorem ancCone_anti_K {G : IdxDAG} {K K' : Finset Nat} (hsub : K ⊆ K') (v : Nat) :
    ancCone G K' v ⊆ ancCone G K v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      by_cases hv' : v < G.size ∧ v ∉ K'
      · have hvK : v ∉ K := fun h => hv'.2 (hsub h)
        intro x hx
        rw [ancCone_eq hv'.1 hv'.2, Finset.mem_insert, mem_foldr_union] at hx
        rw [ancCone_eq hv'.1 hvK, Finset.mem_insert, mem_foldr_union]
        rcases hx with rfl | ⟨u, hu, hxu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu, ih u (G.pred_lt v hv'.1 u hu) hxu⟩
      · rw [ancCone_eq_empty hv']
        exact Finset.empty_subset _

/-- In a tree DAG (`IsTreeDAG G`), if `x ∈ ancCone G K u` and `x ∈ ancCone G K v`, then one of
`u, v` lies in the active ancestor cone of the other. -/
theorem tree_ancCone_comparable {G : IdxDAG} (htree : IsTreeDAG G) {K : Finset Nat}
    {u v x : Nat} (hu : x ∈ ancCone G K u) (hv : x ∈ ancCone G K v) :
    u ∈ ancCone G K v ∨ v ∈ ancCone G K u := by
  -- Strong induction on `u + v`.
  suffices h : ∀ s u v, u + v = s →
      x ∈ ancCone G K u → x ∈ ancCone G K v → u ∈ ancCone G K v ∨ v ∈ ancCone G K u from
    h (u + v) u v rfl hu hv
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro u v hsum hxu hxv
      by_cases heq : u = v
      · subst heq
        have hspec := ancCone_mem_spec hxu
        by_cases hu' : u < G.size ∧ u ∉ K
        · exact Or.inl (self_mem_ancCone hu'.1 hu'.2)
        · rw [ancCone_eq_empty hu'] at hxu; exact absurd hxu (Finset.notMem_empty x)
      · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · -- `u < v`: unpack `x ∈ ancCone G K v`.
          have hv' : v < G.size ∧ v ∉ K := by
            by_contra h
            rw [ancCone_eq_empty h] at hxv
            exact Finset.notMem_empty x hxv
          rw [ancCone_eq hv'.1 hv'.2, Finset.mem_insert, mem_foldr_union] at hxv
          rcases hxv with rfl | ⟨w, hw, hxw⟩
          · have hxu_le := (ancCone_mem_spec hxu).1
            omega
          · have hwv := G.pred_lt v hv'.1 w hw
            have hcmp := ih (u + w) (by omega) u w rfl hxu hxw
            rcases hcmp with huw | hwu
            · left
              rw [ancCone_eq hv'.1 hv'.2, Finset.mem_insert, mem_foldr_union]
              exact Or.inr ⟨w, hw, huw⟩
            · by_cases huw_eq : u = w
              · subst huw_eq
                left
                have hspec_u : u < G.size ∧ u ∉ K := by
                  by_contra h
                  rw [ancCone_eq_empty h] at hwu
                  exact Finset.notMem_empty u hwu
                rw [ancCone_eq hv'.1 hv'.2, Finset.mem_insert, mem_foldr_union]
                exact Or.inr ⟨u, hw, self_mem_ancCone hspec_u.1 hspec_u.2⟩
              · exfalso
                have hex_parent : ∀ a, w ∈ ancCone G K a → a ≠ w →
                    ∃ p, p ≤ a ∧ p < G.size ∧ w ∈ G.preds p := by
                  intro a
                  induction a using Nat.strongRecOn with
                  | ind a iha =>
                      intro hwa hne
                      have ha' : a < G.size ∧ a ∉ K := by
                        by_contra h
                        rw [ancCone_eq_empty h] at hwa
                        exact Finset.notMem_empty w hwa
                      rw [ancCone_eq ha'.1 ha'.2, Finset.mem_insert, mem_foldr_union] at hwa
                      rcases hwa with rfl | ⟨b, hb, hwb⟩
                      · exact absurd rfl hne
                      · by_cases hbw : b = w
                        · subst hbw; exact ⟨a, le_refl a, ha'.1, hb⟩
                        · obtain ⟨p, hpb, hps, hwp⟩ := iha b (G.pred_lt a ha'.1 b hb) hwb hbw
                          exact ⟨p, le_trans hpb (le_of_lt (G.pred_lt a ha'.1 b hb)), hps, hwp⟩
                obtain ⟨p, hpu, hps, hwp⟩ := hex_parent u hwu huw_eq
                have hpv : p = v := htree.2.2 w p v hps hv'.1 hwp hw
                omega
        · -- Symmetric case `v < u`: swap `u` and `v` via the same argument.
          have hu' : u < G.size ∧ u ∉ K := by
            by_contra h
            rw [ancCone_eq_empty h] at hxu
            exact Finset.notMem_empty x hxu
          rw [ancCone_eq hu'.1 hu'.2, Finset.mem_insert, mem_foldr_union] at hxu
          rcases hxu with rfl | ⟨w, hw, hxw⟩
          · have hxv_le := (ancCone_mem_spec hxv).1
            omega
          · have hwu := G.pred_lt u hu'.1 w hw
            have hcmp := ih (w + v) (by omega) w v rfl hxw hxv
            rcases hcmp with hwv | hvw
            · by_cases hvw_eq : v = w
              · subst hvw_eq
                right
                have hv' : v < G.size ∧ v ∉ K := by
                  by_contra h
                  rw [ancCone_eq_empty h] at hxv
                  exact Finset.notMem_empty x hxv
                rw [ancCone_eq hu'.1 hu'.2, Finset.mem_insert, mem_foldr_union]
                exact Or.inr ⟨v, hw, self_mem_ancCone hv'.1 hv'.2⟩
              · exfalso
                have hex_parent : ∀ a, w ∈ ancCone G K a → a ≠ w →
                    ∃ p, p ≤ a ∧ p < G.size ∧ w ∈ G.preds p := by
                  intro a
                  induction a using Nat.strongRecOn with
                  | ind a iha =>
                      intro hwa hne
                      have ha' : a < G.size ∧ a ∉ K := by
                        by_contra h
                        rw [ancCone_eq_empty h] at hwa
                        exact Finset.notMem_empty w hwa
                      rw [ancCone_eq ha'.1 ha'.2, Finset.mem_insert, mem_foldr_union] at hwa
                      rcases hwa with rfl | ⟨b, hb, hwb⟩
                      · exact absurd rfl hne
                      · by_cases hbw : b = w
                        · subst hbw; exact ⟨a, le_refl a, ha'.1, hb⟩
                        · obtain ⟨p, hpb, hps, hwp⟩ := iha b (G.pred_lt a ha'.1 b hb) hwb hbw
                          exact ⟨p, le_trans hpb (le_of_lt (G.pred_lt a ha'.1 b hb)), hps, hwp⟩
                obtain ⟨p, hpv, hps, hwp⟩ := hex_parent v hwv hvw_eq
                have hpu : p = u := htree.2.2 w p u hps hu'.1 hwp hw
                omega
            · right
              rw [ancCone_eq hu'.1 hu'.2, Finset.mem_insert, mem_foldr_union]
              exact Or.inr ⟨w, hw, hvw⟩

/-- In a tree DAG, two distinct predecessors of the same active gate have disjoint active
ancestor cones. -/
theorem tree_preds_disjoint {G : IdxDAG} (htree : IsTreeDAG G) {K : Finset Nat}
    {v u₁ u₂ : Nat} (hv : v < G.size) (hu₁ : u₁ ∈ G.preds v) (hu₂ : u₂ ∈ G.preds v)
    (hne : u₁ ≠ u₂) : Disjoint (ancCone G K u₁) (ancCone G K u₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hcmp := tree_ancCone_comparable htree hx₁ hx₂
  have hex_parent : ∀ w a, w ∈ ancCone G K a → a ≠ w →
      ∃ p, p ≤ a ∧ p < G.size ∧ w ∈ G.preds p := by
    intro w a
    induction a using Nat.strongRecOn with
    | ind a iha =>
        intro hwa hne'
        have ha' : a < G.size ∧ a ∉ K := by
          by_contra h
          rw [ancCone_eq_empty h] at hwa
          exact Finset.notMem_empty w hwa
        rw [ancCone_eq ha'.1 ha'.2, Finset.mem_insert, mem_foldr_union] at hwa
        rcases hwa with rfl | ⟨b, hb, hwb⟩
        · exact absurd rfl hne'
        · by_cases hbw : b = w
          · subst hbw; exact ⟨a, le_refl a, ha'.1, hb⟩
          · obtain ⟨p, hpb, hps, hwp⟩ := iha b (G.pred_lt a ha'.1 b hb) hwb hbw
            exact ⟨p, le_trans hpb (le_of_lt (G.pred_lt a ha'.1 b hb)), hps, hwp⟩
  rcases hcmp with h12 | h21
  · obtain ⟨p, hpu2, hps, hup⟩ := hex_parent u₁ u₂ h12 hne.symm
    have hpv := htree.2.2 u₁ p v hps hv hup hu₁
    have hu2v := G.pred_lt v hv u₂ hu₂
    omega
  · obtain ⟨p, hpu1, hps, hup⟩ := hex_parent u₂ u₁ h21 hne
    have hpv := htree.2.2 u₂ p v hps hv hup hu₂
    have hu1v := G.pred_lt v hv u₁ hu₁
    omega

/-- In a tree DAG, freezing a gate `u ∈ ancCone G K v` disconnects the entire cone
`ancCone G K u` from `v`. -/
theorem tree_freeze_disjoint {G : IdxDAG} (htree : IsTreeDAG G) {K : Finset Nat}
    {v u : Nat} (hu : u ∈ ancCone G K v) :
    Disjoint (ancCone G (insert u K) v) (ancCone G K u) := by
  rw [Finset.disjoint_left]
  intro x hxv hxu
  induction v using Nat.strongRecOn with
  | ind v ih =>
      by_cases hv : v < G.size ∧ v ∉ insert u K
      · have hvK : v ∉ K := fun h => hv.2 (Finset.mem_insert_of_mem h)
        have hvu : v ≠ u := fun h => hv.2 (h ▸ Finset.mem_insert_self u K)
        rw [ancCone_eq hv.1 hv.2, Finset.mem_insert, mem_foldr_union] at hxv
        rw [ancCone_eq hv.1 hvK, Finset.mem_insert, mem_foldr_union] at hu
        rcases hu with rfl | ⟨w₁, hw₁, huw₁⟩
        · exact hvu rfl
        · rcases hxv with hxv_eq | ⟨w₂, hw₂, hxw₂⟩
          · have hle1 := (ancCone_mem_spec hxu).1
            have hle2 := (ancCone_mem_spec huw₁).1
            have hw1v := G.pred_lt v hv.1 w₁ hw₁
            omega
          · by_cases hw : w₁ = w₂
            · subst hw
              exact ih w₁ (G.pred_lt v hv.1 w₁ hw₁) huw₁ hxw₂
            · have hdisj := tree_preds_disjoint htree (K := K) hv.1 hw₁ hw₂ hw
              have hx1 : x ∈ ancCone G K w₁ := ancCone_subset_of_mem huw₁ hxu
              have hx2 : x ∈ ancCone G K w₂ :=
                ancCone_anti_K (Finset.subset_insert u K) w₂ hxw₂
              exact Finset.disjoint_left.mp hdisj hx1 hx2
      · rw [ancCone_eq_empty hv] at hxv
        exact Finset.notMem_empty x hxv

/-- Cardinality of `ancCone G K v` in a tree DAG after freezing `u ∈ ancCone G K v`. -/
theorem tree_freeze_card_le {G : IdxDAG} (htree : IsTreeDAG G) {K : Finset Nat}
    {v u : Nat} (hu : u ∈ ancCone G K v) :
    (ancCone G (insert u K) v).card + (ancCone G K u).card ≤ (ancCone G K v).card := by
  have hdisj := tree_freeze_disjoint htree hu
  have hsub : ancCone G (insert u K) v ∪ ancCone G K u ⊆ ancCone G K v :=
    Finset.union_subset (ancCone_anti_K (Finset.subset_insert u K) v) (ancCone_subset_of_mem hu)
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- **Balanced tree separator lemma:** in any fan-in-2 tree DAG `G`, every active vertex `v`
with `m = (ancCone G K v).card ≥ 3` has an active ancestor `u ∈ ancCone G K v` satisfying
`(ancCone G K u).card ≤ (2 * m + 1) / 3` and `m ≤ 3 * (ancCone G K u).card`. -/
theorem tree_exists_balanced_node {G : IdxDAG} (htree : IsTreeDAG G) {K : Finset Nat}
    {v : Nat} (hm : 3 ≤ (ancCone G K v).card) :
    ∃ u ∈ ancCone G K v,
      (ancCone G K u).card ≤ (2 * (ancCone G K v).card + 1) / 3 ∧
      (ancCone G K v).card ≤ 3 * (ancCone G K u).card := by
  set M := (ancCone G K v).card
  have hwalk : ∀ w, w ∈ ancCone G K v → M ≤ 3 * (ancCone G K w).card →
      ∃ u ∈ ancCone G K v,
        (ancCone G K u).card ≤ (2 * M + 1) / 3 ∧ M ≤ 3 * (ancCone G K u).card := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw hge
        by_cases hle : (ancCone G K w).card ≤ (2 * M + 1) / 3
        · exact ⟨w, hw, hle, hge⟩
        · have hwspec := ancCone_mem_spec hw
          have hbig : (2 * M + 1) / 3 + 1 ≤ (ancCone G K w).card := by omega
          have hcard_w : (ancCone G K w).card =
              1 + ((G.preds w).foldr (fun u acc => ancCone G K u ∪ acc) ∅).card := by
            rw [ancCone_eq hwspec.2.1 hwspec.2.2, Finset.card_insert_of_notMem]
            · omega
            · rw [mem_foldr_union]
              rintro ⟨p, hp, hwp⟩
              have hle' := (ancCone_mem_spec hwp).1
              have hlt' := G.pred_lt w hwspec.2.1 p hp
              omega
          have hlen := htree.1 w
          cases hps : G.preds w with
          | nil =>
              rw [hps] at hcard_w
              simp only [List.foldr_nil, Finset.card_empty, Nat.add_zero] at hcard_w
              omega
          | cons a rest =>
              cases rest with
              | nil =>
                  rw [hps] at hcard_w
                  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hcard_w
                  have ha_mem : a ∈ ancCone G K v := by
                    apply ancCone_subset_of_mem hw
                    rw [ancCone_eq hwspec.2.1 hwspec.2.2, Finset.mem_insert, mem_foldr_union]
                    have ha_nonempty : (ancCone G K a).Nonempty :=
                      Finset.card_pos.mp (by omega)
                    obtain ⟨y, hy⟩ := ha_nonempty
                    have ha_spec : a < G.size ∧ a ∉ K := by
                      by_contra h
                      rw [ancCone_eq_empty h] at hy
                      exact Finset.notMem_empty y hy
                    exact Or.inr ⟨a, by simp [hps], self_mem_ancCone ha_spec.1 ha_spec.2⟩
                  have halt : a < w := G.pred_lt w hwspec.2.1 a (by simp [hps])
                  exact ih a halt ha_mem (by omega)
              | cons b rest' =>
                  cases rest' with
                  | nil =>
                      rw [hps] at hcard_w
                      simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hcard_w
                      have hnd := htree.2.1 w
                      rw [hps] at hnd
                      have hab : a ≠ b := by
                        simp only [List.nodup_cons, List.mem_singleton] at hnd
                        exact hnd.1
                      have hdisj := tree_preds_disjoint htree (K := K) hwspec.2.1
                        (by simp [hps]) (by simp [hps]) hab
                      rw [Finset.card_union_of_disjoint hdisj] at hcard_w
                      by_cases hcmp : (ancCone G K b).card ≤ (ancCone G K a).card
                      · have ha_pos : 0 < (ancCone G K a).card := by omega
                        obtain ⟨y, hy⟩ := Finset.card_pos.mp ha_pos
                        have ha_spec : a < G.size ∧ a ∉ K := by
                          by_contra h
                          rw [ancCone_eq_empty h] at hy
                          exact Finset.notMem_empty y hy
                        have ha_mem : a ∈ ancCone G K v := by
                          apply ancCone_subset_of_mem hw
                          rw [ancCone_eq hwspec.2.1 hwspec.2.2, Finset.mem_insert, mem_foldr_union]
                          exact Or.inr ⟨a, by simp [hps], self_mem_ancCone ha_spec.1 ha_spec.2⟩
                        have halt : a < w := G.pred_lt w hwspec.2.1 a (by simp [hps])
                        exact ih a halt ha_mem (by omega)
                      · have hb_pos : 0 < (ancCone G K b).card := by omega
                        obtain ⟨y, hy⟩ := Finset.card_pos.mp hb_pos
                        have hb_spec : b < G.size ∧ b ∉ K := by
                          by_contra h
                          rw [ancCone_eq_empty h] at hy
                          exact Finset.notMem_empty y hy
                        have hb_mem : b ∈ ancCone G K v := by
                          apply ancCone_subset_of_mem hw
                          rw [ancCone_eq hwspec.2.1 hwspec.2.2, Finset.mem_insert, mem_foldr_union]
                          exact Or.inr ⟨b, by simp [hps], self_mem_ancCone hb_spec.1 hb_spec.2⟩
                        have hblt : b < w := G.pred_lt w hwspec.2.1 b (by simp [hps])
                        exact ih b hblt hb_mem (by omega)
                  | cons _ _ =>
                      rw [hps] at hlen; simp at hlen
  have hv_spec : v < G.size ∧ v ∉ K := by
    by_contra h
    have : (ancCone G K v).card = 0 := by rw [ancCone_eq_empty h]; simp
    omega
  exact hwalk v (self_mem_ancCone hv_spec.1 hv_spec.2) (by omega)

/-- Trivial active-cone bound on any DAG: if `(ancCone G K v).card ≤ k` and `v < G.size`,
then Pebbler wins in `k` rounds by querying any active predecessor one at a time. -/
theorem pv_win_of_ancCone_card {G : IdxDAG} :
    ∀ k K v, v < G.size → (ancCone G K v).card ≤ k → PVWin G K v k := by
  intro k
  induction k with
  | zero =>
      intro K v hv hcard
      apply PVWinIn.win_now
      by_cases hvK : v ∈ K
      · exact Or.inl hvK
      · have hpos : 0 < (ancCone G K v).card :=
          Finset.card_pos.mpr ⟨v, self_mem_ancCone hv hvK⟩
        omega
  | succ k ih =>
      intro K v hv hcard
      by_cases hvK : v ∈ K
      · exact PVWinIn.win_now (Or.inl hvK)
      · by_cases hall : ∀ u ∈ G.preds v, u ∈ K
        · exact PVWinIn.win_now (Or.inr hall)
        · push Not at hall
          obtain ⟨u, hu, huK⟩ := hall
          have hult := G.pred_lt v hv u hu
          have husz : u < G.size := lt_trans hult hv
          have hu_in : u ∈ ancCone G K v := by
            rw [ancCone_eq hv hvK, Finset.mem_insert, mem_foldr_union]
            exact Or.inr ⟨u, hu, self_mem_ancCone husz huK⟩
          refine PVWinIn.step u (Nat.zero_le u) husz ?_ ?_
          · apply ih K u husz
            have hsub : ancCone G K u ⊆ (ancCone G K v).erase v := by
              intro x hx
              rw [Finset.mem_erase]
              have hle := (ancCone_mem_spec hx).1
              exact ⟨by omega, ancCone_subset_of_mem hu_in hx⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (self_mem_ancCone hv hvK)] at hc
            omega
          · apply ih (insert u K) v hv
            have hsub : ancCone G (insert u K) v ⊆ (ancCone G K v).erase u := by
              intro x hx
              rw [Finset.mem_erase]
              have hspec := ancCone_mem_spec hx
              have hne : x ≠ u := fun h => hspec.2.2 (h ▸ Finset.mem_insert_self u K)
              exact ⟨hne, ancCone_anti_K (Finset.subset_insert u K) v hx⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu_in] at hc
            omega

/-- **Spira's tree specialization of the Paterson–Valiant pebble game:** on any fan-in-2 tree
DAG `G`, every gate `v < G.size` with active cone size `m = (ancCone G K v).card` is winnable
in `≤ 2 * Nat.log 2 m + 5` rounds. -/
theorem pv_tree_log_rounds {G : IdxDAG} (htree : IsTreeDAG G) :
    ∀ m K v, v < G.size → (ancCone G K v).card ≤ m → PVWin G K v (2 * Nat.log 2 m + 5) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro K v hv hcard
      by_cases hm5 : m ≤ 5
      · exact (pv_win_of_ancCone_card m K v hv hcard).mono_R (by omega)
      · by_cases hvK : v ∈ K
        · exact PVWinIn.win_now (Or.inl hvK)
        · by_cases hcv5 : (ancCone G K v).card ≤ 5
          · exact (pv_win_of_ancCone_card 5 K v hv hcv5).mono_R (by omega)
          · have hcv3 : 3 ≤ (ancCone G K v).card := by omega
            obtain ⟨u, hu_mem, hu_hi, hu_lo⟩ := tree_exists_balanced_node htree hcv3
            have hu_spec := ancCone_mem_spec hu_mem
            have htwo : ∀ K' w, w < G.size → (ancCone G K' w).card ≤ (2 * m + 1) / 3 →
                PVWin G K' w (2 * Nat.log 2 m + 4) := by
              intro K' w hw hcw
              by_cases hcw5 : (ancCone G K' w).card ≤ 5
              · have hlog1 : 1 ≤ Nat.log 2 m := by
                  have hle := Nat.log_mono_right (b := 2) (by omega : 2 ≤ m)
                  have h2 : Nat.log 2 2 = 1 := by decide
                  omega
                exact (pv_win_of_ancCone_card 5 K' w hw hcw5).mono_R (by omega)
              · have hcw3 : 3 ≤ (ancCone G K' w).card := by omega
                obtain ⟨z, hz_mem, hz_hi, hz_lo⟩ := tree_exists_balanced_node htree hcw3
                have hz_spec := ancCone_mem_spec hz_mem
                have hz_half : (ancCone G K' z).card ≤ m / 2 := by omega
                have hacc_half : (ancCone G (insert z K') w).card ≤ m / 2 := by
                  have hf := tree_freeze_card_le htree hz_mem
                  omega
                have hlog_drop : Nat.log 2 (m / 2) + 1 ≤ Nat.log 2 m := by
                  have h1 := Nat.log_mul_base (b := 2) (by decide) (by omega : m / 2 ≠ 0)
                  have h2 := Nat.log_mono_right (b := 2) (by omega : m / 2 * 2 ≤ m)
                  omega
                have hr_eq : 2 * Nat.log 2 m + 4 = (2 * Nat.log 2 m + 3) + 1 := by omega
                rw [hr_eq]
                refine PVWinIn.step z (Nat.zero_le z) hz_spec.2.1 ?_ ?_
                · exact (ih (m / 2) (by omega) K' z hz_spec.2.1 hz_half).mono_R (by omega)
                · exact (ih (m / 2) (by omega) (insert z K') w hw hacc_half).mono_R (by omega)
            have hr1 : 2 * Nat.log 2 m + 5 = (2 * Nat.log 2 m + 4) + 1 := by omega
            rw [hr1]
            refine PVWinIn.step u (Nat.zero_le u) hu_spec.2.1 ?_ ?_
            · exact htwo K u hu_spec.2.1 (by omega)
            · exact htwo (insert u K) v hv (by
                have hf := tree_freeze_card_le htree hu_mem
                omega)

/-- Every gate in a `BinFormula.toCircuit` has predecessors matching the tree structure,
making `circuitToIdxDAG φ.toCircuit` a fan-in-2 tree DAG (`IsTreeDAG`). -/
theorem binFormula_toCircuit_isTreeDAG {n : Nat} (φ : BinFormula n) :
    IsTreeDAG (circuitToIdxDAG φ.toCircuit) := by
  -- Helper: track that `out` is not used as a predecessor of any gate inside `c`.
  suffices h : IsTreeDAG (circuitToIdxDAG φ.toCircuit) ∧
      ∀ g, φ.toCircuit.out = .gate g →
        ∀ v, v < φ.toCircuit.size → g ∉ (circuitToIdxDAG φ.toCircuit).preds v from h.1
  induction φ with
  | const b =>
      refine ⟨⟨fun _ => by simp [BinFormula.toCircuit, circuitToIdxDAG],
        fun _ => by simp [BinFormula.toCircuit, circuitToIdxDAG],
        fun _ _ _ h1 => by simp [BinFormula.toCircuit, circuitToIdxDAG] at h1⟩,
        fun _ h => by simp [BinFormula.toCircuit] at h⟩
  | inp i =>
      refine ⟨⟨fun _ => by simp [BinFormula.toCircuit, circuitToIdxDAG],
        fun _ => by simp [BinFormula.toCircuit, circuitToIdxDAG],
        fun _ _ _ h1 => by simp [BinFormula.toCircuit, circuitToIdxDAG] at h1⟩,
        fun _ h => by simp [BinFormula.toCircuit] at h⟩
  | node op l r ihl ihr =>
      set c1 := l.toCircuit
      set c2 := r.toCircuit
      set c := FanIn2Circuit.combine op c1 c2
      change IsTreeDAG (circuitToIdxDAG c) ∧
        ∀ g, c.out = .gate g → ∀ v, v < c.size → g ∉ (circuitToIdxDAG c).preds v
      have hsz : c.size = c1.size + c2.size + 1 := rfl
      have hpred_left : ∀ v, v < c1.size →
          (circuitToIdxDAG c).preds v = (circuitToIdxDAG c1).preds v := by
        intro v hv
        have hv' : v < c1.size + c2.size + 1 := by omega
        simp only [circuitToIdxDAG, c, FanIn2Circuit.combine, hv, hv', ↓reduceIte]
      have hpred_right : ∀ v, c1.size ≤ v → v < c1.size + c2.size →
          (circuitToIdxDAG c).preds v =
            ((circuitToIdxDAG c2).preds (v - c1.size)).map (· + c1.size) := by
        intro v h1 h2
        have hv' : v < c1.size + c2.size + 1 := by omega
        have hnot1 : ¬ v < c1.size := by omega
        have hsub : v - c1.size < c2.size := by omega
        simp only [circuitToIdxDAG, c, FanIn2Circuit.combine, hv', hsub, hnot1, h2, ↓reduceIte,
          Gate.shift, gatePreds, List.map_append]
        have hw : ∀ w : Wire n, wirePreds (w.shift c1.size) = (wirePreds w).map (· + c1.size) := by
          intro w; cases w <;> rfl
        rw [hw, hw]
      have hpred_top : (circuitToIdxDAG c).preds (c1.size + c2.size) =
          wirePreds c1.out ++ (wirePreds c2.out).map (· + c1.size) := by
        have hv' : c1.size + c2.size < c1.size + c2.size + 1 := by omega
        have h1 : ¬ c1.size + c2.size < c1.size := by omega
        have h2 : ¬ c1.size + c2.size < c1.size + c2.size := by omega
        simp only [circuitToIdxDAG, c, FanIn2Circuit.combine, hv', h1, h2, ↓reduceIte, gatePreds]
        have hw : ∀ w : Wire n, wirePreds (w.shift c1.size) = (wirePreds w).map (· + c1.size) := by
          intro w; cases w <;> rfl
        rw [hw]
      have htop_mem_left : ∀ u ∈ wirePreds c1.out, u < c1.size ∧ c1.out = .gate u := by
        intro u hu
        have hv := c1.out_valid
        cases h : c1.out with
        | const _ => simp [h, wirePreds] at hu
        | inp _ => simp [h, wirePreds] at hu
        | gate g =>
            rw [h] at hv hu
            simp only [wirePreds, List.mem_singleton] at hu
            subst hu
            exact ⟨hv, rfl⟩
      have htop_mem_right : ∀ u ∈ (wirePreds c2.out).map (· + c1.size),
          c1.size ≤ u ∧ u < c1.size + c2.size ∧ c2.out = .gate (u - c1.size) := by
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨g, hg, rfl⟩ := hu
        have hv := c2.out_valid
        cases h : c2.out with
        | const _ => simp [h, wirePreds] at hg
        | inp _ => simp [h, wirePreds] at hg
        | gate g' =>
            rw [h] at hv hg
            simp only [wirePreds, List.mem_singleton] at hg
            subst hg
            simp only [Wire.ValidBefore] at hv
            exact ⟨by omega, by omega, by simp⟩
      refine ⟨⟨circuitToIdxDAG_preds_length_le_two c, ?_, ?_⟩, ?_⟩
      · -- `Nodup`
        intro v
        by_cases h1 : v < c1.size
        · rw [hpred_left v h1]; exact ihl.1.2.1 v
        · by_cases h2 : v < c1.size + c2.size
          · rw [hpred_right v (by omega) h2]
            exact (ihr.1.2.1 (v - c1.size)).map (fun _ _ h => by omega)
          · by_cases h3 : v = c1.size + c2.size
            · subst h3
              rw [hpred_top, List.nodup_append]
              refine ⟨?_, ?_, ?_⟩
              · cases c1.out <;> simp [wirePreds]
              · cases c2.out <;> simp [wirePreds]
              · intro a ha b hb hab
                have ha' := (htop_mem_left a ha).1
                have hb' := (htop_mem_right b hb).1
                omega
            · have hv' : ¬ v < c.size := by omega
              simp [circuitToIdxDAG, hv']
      · -- Fan-out ≤ 1
        intro u v₁ v₂ hv₁ hv₂ hu₁ hu₂
        -- Classify where `v₁` and `v₂` lie: `< c1.size`, `[c1.size, c1.size + c2.size)`, or top.
        have hloc : ∀ v, v < c.size → u ∈ (circuitToIdxDAG c).preds v →
            (v < c1.size ∧ u < c1.size ∧ u ∈ (circuitToIdxDAG c1).preds v) ∨
            (c1.size ≤ v ∧ v < c1.size + c2.size ∧ c1.size ≤ u ∧
              u - c1.size ∈ (circuitToIdxDAG c2).preds (v - c1.size)) ∨
            (v = c1.size + c2.size ∧
              ((u < c1.size ∧ c1.out = .gate u) ∨
               (c1.size ≤ u ∧ c2.out = .gate (u - c1.size)))) := by
          intro v hv huv
          by_cases h1 : v < c1.size
          · rw [hpred_left v h1] at huv
            left
            exact ⟨h1, lt_trans ((circuitToIdxDAG c1).pred_lt v h1 u huv) h1, huv⟩
          · by_cases h2 : v < c1.size + c2.size
            · rw [hpred_right v (by omega) h2, List.mem_map] at huv
              obtain ⟨g, hg, rfl⟩ := huv
              right; left
              exact ⟨by omega, h2, by omega, by simpa using hg⟩
            · have hv_eq : v = c1.size + c2.size := by omega
              subst hv_eq
              rw [hpred_top, List.mem_append] at huv
              right; right
              refine ⟨rfl, ?_⟩
              rcases huv with hl | hr
              · exact Or.inl (htop_mem_left u hl)
              · have hr' := htop_mem_right u hr
                exact Or.inr ⟨hr'.1, hr'.2.2⟩
        rcases hloc v₁ hv₁ hu₁ with ⟨hv1, hu1, hp1⟩ | ⟨hv1l, hv1r, hu1, hp1⟩ | ⟨rfl, htop1⟩ <;>
        rcases hloc v₂ hv₂ hu₂ with ⟨hv2, hu2, hp2⟩ | ⟨hv2l, hv2r, hu2, hp2⟩ | ⟨rfl, htop2⟩
        · exact ihl.1.2.2 u v₁ v₂ hv1 hv2 hp1 hp2
        · omega
        · rcases htop2 with ⟨_, hout1⟩ | ⟨_, _⟩
          · exact absurd hp1 (ihl.2 u hout1 v₁ hv1)
          · omega
        · omega
        · have hsub := ihr.1.2.2 (u - c1.size) (v₁ - c1.size) (v₂ - c1.size)
            (show v₁ - c1.size < (circuitToIdxDAG c2).size by dsimp [circuitToIdxDAG]; omega)
            (show v₂ - c1.size < (circuitToIdxDAG c2).size by dsimp [circuitToIdxDAG]; omega)
            hp1 hp2
          omega
        · rcases htop2 with ⟨_, _⟩ | ⟨_, hout2⟩
          · omega
          · exact absurd hp1 (ihr.2 (u - c1.size) hout2 (v₁ - c1.size) (by omega))
        · rcases htop1 with ⟨_, hout1⟩ | ⟨_, _⟩
          · exact absurd hp2 (ihl.2 u hout1 v₂ hv2)
          · omega
        · rcases htop1 with ⟨_, _⟩ | ⟨_, hout2⟩
          · omega
          · exact absurd hp2 (ihr.2 (u - c1.size) hout2 (v₂ - c1.size) (by omega))
        · rfl
      · -- Root gate `c1.size + c2.size` is never a predecessor of any gate `< c.size`.
        intro g hg v hv hmem
        have hg' : c1.size + c2.size = g := by
          simpa [c, FanIn2Circuit.combine] using hg
        subst hg'
        have hlt := (circuitToIdxDAG c).pred_lt v hv (c1.size + c2.size) hmem
        omega

/-- **Spira's `O(log L)` formula depth balancing via the Paterson–Valiant pebble game:**
every binary Boolean formula `φ` with `L = φ.leaves` leaves has an equivalent fan-in-2
Boolean circuit of depth `≤ 4 * Nat.log 2 L + 11`. -/
theorem spira_formula_balancing_via_pv_game {n : Nat} (φ : BinFormula n) :
    ∃ c' : FanIn2Circuit n, c'.depth ≤ 4 * Nat.log 2 φ.leaves + 11 ∧
      ∀ x : Fin n → Bool, c'.eval x = φ.eval x := by
  have htree := binFormula_toCircuit_isTreeDAG φ
  have hwin : ∀ g, g < φ.toCircuit.size →
      PVWin (circuitToIdxDAG φ.toCircuit) ∅ g (2 * Nat.log 2 φ.leaves + 5) := by
    intro g hg
    apply pv_tree_log_rounds htree φ.leaves ∅ g hg
    have hsub : ancCone (circuitToIdxDAG φ.toCircuit) ∅ g ⊆ Finset.range φ.toCircuit.size := by
      intro x hx
      exact Finset.mem_range.mpr (ancCone_mem_spec hx).2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, φ.toCircuit_size] at hle
    have hleaves := φ.leaves_eq_gateCount_succ
    omega
  obtain ⟨c', hd, hev⟩ := pv_game_to_depth_circuit φ.toCircuit (2 * Nat.log 2 φ.leaves + 5) hwin
  refine ⟨c', by omega, fun x => ?_⟩
  rw [hev x, φ.toCircuit_eval]

end PV76DAGSeparatorAndDepthCore

end PNP
