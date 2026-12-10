/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS15AC0pCompressionLowerBoundCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.CGJWXDepth4IPLowerBoundTheorem

/-!
# OS '15 `AC⁰[p]`-Oracle Circuits (`Prop 5.1` / `Cor 5.3`) & `MAJ ∘ MAJ` Compression of `IP_n`
  (`Prop 6.1`)

This module formalizes the `AC⁰_d[p]`-oracle circuit model and interactive simulation lower bounds
(`Section 5`, `Proposition 5.1`, and `Corollary 1.2 / Corollary 5.3`) together with the `TC⁰_2`
(`MAJ ∘ MAJ`) `O(log n)`-bit interactive compression of Boolean Inner Product `IP_n` (`Section 6`,
`Proposition 6.1`) from Igor Carboni Oliveira and Rahul Santhanam, *Majority is Incompressible by
`AC⁰[p]` Circuits*, *30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33,
pp. 124–157 (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*,
`https://eccc.weizmann.ac.il/report/2014/173/`):

1. **`AC⁰_d[p]`-Oracle Circuits, `Proposition 5.1`, & `Corollary 1.2 / 5.3` (`Section 1`):**
   - Defines `AC0pOracleDagCircuit n p` supporting arbitrary multi-output oracle gates
     `f_u : Cube s_u → Cube t_u` interleaved with `AC⁰[p]` gates, with `subcircuitWireDepth`
     resetting to `0` at oracle outputs (maximal oracle-free subcircuit depth).
   - Proves `os15_prop_5_1_oracle_circuit_to_protocol`: anchor-sorting the `r` oracle gates yields
     an automatic topological order, and negated-output `.not` injection simulates `C` in `r + 1`
     rounds with communication `cost = C.totalOracleFanIn + 1`, **zero** depth increase
     (`maxDepth ≤ C.subcircuitDepth`), and **zero** size increase (`maxSize ≤ C.numGates`).
   - Deduces **`Corollary 1.2 / Corollary 5.3`** (`os15_corollary_5_3_majority_oracle_fanin_lb`,
     `os15_corollary_5_3_modQ_oracle_fanin_lb`, and `os15_corollary_5_3_layered_cut_width_lb`):
     any polynomial-size `AC⁰_d[p]`-oracle circuit computing `Majority_N` requires total oracle
     fan-in `≥ N / (log N)^(2d + 12)` for every prime `p`.
2. **`Proposition 6.1` — `TC⁰_2` (`MAJ ∘ MAJ`) `O(log n)` Compression of `IP_n` (`Section 2`):**
   - Defines two-party `TC⁰`-compression protocols `TC0CompressionProtocol m` over
     `ThresholdAndNaturalProofsFrontier.TC0Circuit` and pure majority-only threshold circuits
     `IsPureMajOnlyTC0` / `IsPureMajOnlyProtocol` (`0` `.ltf` gates, `0` `.neg` gates,
     `maxAbsWeight = 0`).
   - Constructs explicit depth-2, `(4n + 3)`-gate pure `.maj ∘ .maj` circuits
     `ipWeightCompareRound0Circuit` and `ipWeightCompareRoundPosCircuit` computing
     `[∑_{i < n} (x_i ∧ y_i) ≥ m]` via `3`-input `.maj` conjunctions `[x_i, y_i, false]` in
     Layer 1 and a `(2n + 1)`-input `.maj` comparator `[z_0..z_{n-1}, v_0..v_{n-1}, true]` in
     Layer 2.
   - Proves **`Proposition 6.1`** (`os15_prop_6_1_maj_comp_maj_ip_compression`) and the interactive
     compression vs. standalone computation contrast (`os15_sec_6_compression_vs_computation_contrast`)
     bridging `CGJWXDepth4IPLowerBoundTheorem.innerProdCube` and
     `ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound`.
-/

set_option autoImplicit false

namespace PNP.OS15OracleCircuitAndTC0ContrastCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.OS15ProbPolyLowErrorCore
open PNP.OS15DisjointORModQLowerBoundCore
open PNP.OS15AC0pCompressionLowerBoundCore
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.CGJWXDepth4IPLowerBoundTheorem

/-! ## Section 1: `AC⁰_d[p]`-Oracle Circuits, `Proposition 5.1`, & `Corollary 1.2 / 5.3` -/

/-- A single gate of an `AC⁰[p]`-oracle DAG circuit referencing earlier wires in `Fin m` or reading
output bit `outIdx` of an arbitrary Boolean oracle gate `oid : Fin numOracles` (Section 5 of
Oliveira–Santhanam '15). -/
inductive AC0pOracleGateOp (m numOracles : Nat) (oracleFanOut : Fin numOracles → Nat) where
  -- Constant Boolean gate `true` or `false`.
  | const (b : Bool)
  -- Unary negation of wire `u`.
  | not (u : Fin m)
  -- Unbounded-fan-in disjunction over `ws`.
  | bigOr (ws : Finset (Fin m))
  -- Unbounded-fan-in conjunction over `ws`.
  | bigAnd (ws : Finset (Fin m))
  -- Unbounded-fan-in modular-counting gate `MOD_p` (`p ∤ ∑_{u ∈ ws} wire(u)`).
  | modP (ws : Finset (Fin m))
  -- Output bit `outIdx` of oracle gate `oid`.
  | oracleOut (oid : Fin numOracles) (outIdx : Fin (oracleFanOut oid))

/-- Acyclic `AC⁰[p]` circuit augmented with `numOracles` arbitrary multi-output Boolean oracle gates
`f_u : {0, 1}^{s_u} → {0, 1}^{t_u}` (Section 5 of Oliveira–Santhanam '15).
Each oracle gate `oid` has topological anchor `oracleAnchor oid ≤ numGates`: its input wires lie in
`Fin (n + oracleAnchor oid)`, and any `.oracleOut oid outIdx` gate occurs at index
`i ≥ oracleAnchor oid`, guaranteeing strict acyclicity. -/
structure AC0pOracleDagCircuit (n p : Nat) where
  -- Number of internal gates (both `AC⁰[p]` gates and oracle-output wires).
  numGates : Nat
  -- Number of arbitrary Boolean oracle gates.
  numOracles : Nat
  -- Input fan-in `s_u` of oracle gate `u`.
  oracleFanIn : Fin numOracles → Nat
  -- Output fan-out `t_u` of oracle gate `u`.
  oracleFanOut : Fin numOracles → Nat
  -- Acyclic gate-index anchor of oracle gate `u`: all inputs of `u` precede `n + oracleAnchor u`.
  oracleAnchor : Fin numOracles → Nat
  -- Every oracle anchor lies within `0 .. numGates`.
  anchor_le : ∀ oid : Fin numOracles, oracleAnchor oid ≤ numGates
  -- Input wires fed to oracle gate `oid`.
  oracleInputs : (oid : Fin numOracles) → Fin (oracleFanIn oid) → Fin (n + oracleAnchor oid)
  -- Arbitrary Boolean truth table computed by oracle gate `oid`.
  oracleFn : (oid : Fin numOracles) → Cube (oracleFanIn oid) → Cube (oracleFanOut oid)
  -- Internal gates in topological order.
  gates : (i : Fin numGates) → AC0pOracleGateOp (n + i.val) numOracles oracleFanOut
  -- Causality: any `.oracleOut oid _` gate appears at index `i ≥ oracleAnchor oid`.
  oracle_causal : ∀ (i : Fin numGates) (oid : Fin numOracles) (outIdx : Fin (oracleFanOut oid)),
    gates i = .oracleOut oid outIdx → oracleAnchor oid ≤ i.val
  -- Designated output wire of the oracle circuit.
  output : Fin (n + numGates)

/-- Evaluates wire `w : Fin (n + C.numGates)` of an `AC0pOracleDagCircuit` on `x : Cube n`. -/
def AC0pOracleDagCircuit.evalWire {n p : Nat} (C : AC0pOracleDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) : Bool :=
  if hw : w.val < n then
    x ⟨w.val, hw⟩
  else
    let i : Fin C.numGates := ⟨w.val - n, by have := w.isLt; omega⟩
    have hi_val : i.val = w.val - n := rfl
    match hgate : C.gates i with
    | .const b => b
    | .not u =>
        have _ : u.val < w.val := by have := u.isLt; omega
        !(C.evalWire x ⟨u.val, by have := u.isLt; have := w.isLt; omega⟩)
    | .bigOr ws =>
        decide (∃ u ∈ ws.attach,
          have _ : u.1.val < w.val := by have := u.1.isLt; omega
          C.evalWire x ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩ = true)
    | .bigAnd ws =>
        decide (∀ u ∈ ws.attach,
          have _ : u.1.val < w.val := by have := u.1.isLt; omega
          C.evalWire x ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩ = true)
    | .modP ws =>
        decide ((ws.attach.filter (fun u : {v // v ∈ ws} =>
          have _ : u.1.val < w.val := by have := u.1.isLt; omega
          C.evalWire x ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩ = true)).card % p ≠ 0)
    | .oracleOut oid outIdx =>
        have hanc : C.oracleAnchor oid ≤ i.val := C.oracle_causal i oid outIdx hgate
        C.oracleFn oid (fun k =>
          let u := C.oracleInputs oid k
          have _ : u.val < w.val := by have := u.isLt; omega
          C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le oid; omega⟩) outIdx
termination_by w.val
decreasing_by
  all_goals omega

/-- Boolean function computed by an `AC0pOracleDagCircuit`. -/
def AC0pOracleDagCircuit.eval {n p : Nat} (C : AC0pOracleDagCircuit n p) (x : Cube n) : Bool :=
  C.evalWire x C.output

/-- Maximal oracle-free `AC⁰[p]` subcircuit depth reaching wire `w` of `C`: primary inputs,
constants, and `.oracleOut` wires have subcircuit depth `0`, `.not` preserves depth, and
`.bigOr`/`.bigAnd`/`.modP` add `1`. -/
def AC0pOracleDagCircuit.subcircuitWireDepth {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (w : Fin (n + C.numGates)) : Nat :=
  if hw : w.val < n then
    0
  else
    let i : Fin C.numGates := ⟨w.val - n, by have := w.isLt; omega⟩
    have hi_val : i.val = w.val - n := rfl
    match C.gates i with
    | .const _ => 0
    | .oracleOut _ _ => 0
    | .not u => C.subcircuitWireDepth ⟨u.val, by have := u.isLt; have := w.isLt; omega⟩
    | .bigOr ws =>
        1 + ws.attach.sup (fun u : {v // v ∈ ws} =>
          C.subcircuitWireDepth ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩)
    | .bigAnd ws =>
        1 + ws.attach.sup (fun u : {v // v ∈ ws} =>
          C.subcircuitWireDepth ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩)
    | .modP ws =>
        1 + ws.attach.sup (fun u : {v // v ∈ ws} =>
          C.subcircuitWireDepth ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩)
termination_by w.val
decreasing_by
  · have := u.isLt; omega
  · have := u.1.isLt; omega
  · have := u.1.isLt; omega
  · have := u.1.isLt; omega

/-- Maximum oracle-free `AC⁰[p]` subcircuit depth across all wires of `C`. -/
def AC0pOracleDagCircuit.subcircuitDepth {n p : Nat} (C : AC0pOracleDagCircuit n p) : Nat :=
  Finset.univ.sup C.subcircuitWireDepth

/-- Total fan-in `∑_u s_u` summed over all oracle gates of `C`. -/
def AC0pOracleDagCircuit.totalOracleFanIn {n p : Nat} (C : AC0pOracleDagCircuit n p) : Nat :=
  ∑ oid : Fin C.numOracles, C.oracleFanIn oid

/-- Total fan-out `∑_u t_u` summed over all oracle gates of `C`. -/
def AC0pOracleDagCircuit.totalOracleFanOut {n p : Nat} (C : AC0pOracleDagCircuit n p) : Nat :=
  ∑ oid : Fin C.numOracles, C.oracleFanOut oid

private theorem oracleEvalWire_input {n p : Nat} (C : AC0pOracleDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) (hw : w.val < n) :
    C.evalWire x w = x ⟨w.val, hw⟩ := by
  unfold AC0pOracleDagCircuit.evalWire; simp [hw]

private theorem oracleSubWireDepth_input {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (w : Fin (n + C.numGates)) (hw : w.val < n) :
    C.subcircuitWireDepth w = 0 := by
  unfold AC0pOracleDagCircuit.subcircuitWireDepth; simp [hw]

private theorem oracleEvalWire_gate {n p : Nat} (C : AC0pOracleDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) (hnw : ¬ w.val < n) (i : Fin C.numGates)
    (hi : i = ⟨w.val - n, by have := w.isLt; omega⟩) :
    C.evalWire x w =
      match C.gates i with
      | .const b => b
      | .not u => !(C.evalWire x ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩)
      | .bigOr ws =>
          decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩ = true)
      | .bigAnd ws =>
          decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩ = true)
      | .modP ws =>
          decide ((ws.filter (fun u =>
            C.evalWire x ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩ = true)).card % p ≠ 0)
      | .oracleOut oid outIdx =>
          C.oracleFn oid (fun k =>
            let u := C.oracleInputs oid k
            C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le oid; omega⟩) outIdx := by
  subst hi
  conv_lhs => unfold AC0pOracleDagCircuit.evalWire
  simp only [hnw, ↓reduceDIte]
  split
  · rename_i b hgate; simp only [hgate]
  · rename_i u hgate; simp only [hgate]
  · rename_i ws hgate; simp only [hgate]
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨u, _, he⟩ => ⟨u.1, u.2, he⟩,
      fun ⟨u, hu, he⟩ => ⟨⟨u, hu⟩, Finset.mem_attach _ _, he⟩⟩
  · rename_i ws hgate; simp only [hgate]
    apply decide_eq_decide.mpr
    exact ⟨fun hall u hu => hall ⟨u, hu⟩ (Finset.mem_attach _ _),
      fun hall u _ => hall u.1 u.2⟩
  · rename_i ws hgate; simp only [hgate]
    apply decide_eq_decide.mpr
    have hcard : (ws.attach.filter (fun u : {v // v ∈ ws} =>
        C.evalWire x ⟨u.1.val, by have := u.1.isLt; have := w.isLt; omega⟩ = true)).card =
      (ws.filter (fun u =>
        C.evalWire x ⟨u.val, by have := u.isLt; have := w.isLt; omega⟩ = true)).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨u.2, hu.2⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro u hu; simp only [Finset.mem_filter] at hu
        exact ⟨⟨u, hu.1⟩, by simp [hu.2], rfl⟩
    rw [hcard]
  · rename_i oid outIdx hgate; simp only [hgate]

private theorem oracleSubWireDepth_gate {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (w : Fin (n + C.numGates)) (hnw : ¬ w.val < n) (i : Fin C.numGates)
    (hi : i = ⟨w.val - n, by have := w.isLt; omega⟩) :
    C.subcircuitWireDepth w =
      match C.gates i with
      | .const _ => 0
      | .oracleOut _ _ => 0
      | .not u => C.subcircuitWireDepth ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩
      | .bigOr ws =>
          1 + ws.sup (fun u =>
            C.subcircuitWireDepth ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩)
      | .bigAnd ws =>
          1 + ws.sup (fun u =>
            C.subcircuitWireDepth ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩)
      | .modP ws =>
          1 + ws.sup (fun u =>
            C.subcircuitWireDepth ⟨u.val, by have := u.isLt; have := i.isLt; omega⟩) := by
  subst hi
  conv_lhs => unfold AC0pOracleDagCircuit.subcircuitWireDepth
  simp only [hnw, ↓reduceDIte]
  cases C.gates ⟨w.val - n, by have := w.isLt; omega⟩ with
  | const _ => rfl
  | oracleOut _ _ => rfl
  | not _ => rfl
  | bigOr ws | bigAnd ws | modP ws =>
    dsimp only; congr 1
    apply le_antisymm
    · apply Finset.sup_le; intro u _
      exact Finset.le_sup
        (f := fun v => C.subcircuitWireDepth ⟨v.val, by have := v.isLt; have := w.isLt; omega⟩) u.2
    · apply Finset.sup_le; intro u hu
      exact Finset.le_sup
        (f := fun v : {v // v ∈ ws} =>
          C.subcircuitWireDepth ⟨v.1.val, by have := v.1.isLt; have := w.isLt; omega⟩)
        (Finset.mem_attach ws ⟨u, hu⟩)

private def insAnchor {r : Nat} (key : Fin r → Nat) (x : Fin r) : List (Fin r) → List (Fin r)
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insAnchor key x ys

private def sortAnchors {r : Nat} (key : Fin r → Nat) : List (Fin r) → List (Fin r)
  | [] => []
  | x :: xs => insAnchor key x (sortAnchors key xs)

private theorem insAnchor_length {r : Nat} (key : Fin r → Nat) (x : Fin r) (xs : List (Fin r)) :
    (insAnchor key x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => dsimp only [insAnchor]; split_ifs <;> simp [ih]

private theorem insAnchor_mem {r : Nat} (key : Fin r → Nat) (x z : Fin r) (xs : List (Fin r)) :
    z ∈ insAnchor key x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insAnchor]
  | cons y ys ih =>
    dsimp only [insAnchor]
    split_ifs <;> simp [ih]; tauto

private theorem insAnchor_nodup {r : Nat} (key : Fin r → Nat) (x : Fin r) {xs : List (Fin r)}
    (hx : x ∉ xs) (hnd : xs.Nodup) : (insAnchor key x xs).Nodup := by
  induction xs with
  | nil => simp [insAnchor]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    dsimp only [insAnchor]; split_ifs
    · rw [List.nodup_cons]; exact ⟨hx, List.nodup_cons.mpr hnd⟩
    · rw [List.nodup_cons]
      refine ⟨fun hy => ?_, ih hxys hnd.2⟩
      rw [insAnchor_mem] at hy
      exact hy.elim (fun h => hxy h.symm) hnd.1

private theorem insAnchor_pairwise {r : Nat} (key : Fin r → Nat) (x : Fin r) {xs : List (Fin r)}
    (hp : xs.Pairwise (fun a b => key a ≤ key b)) :
    (insAnchor key x xs).Pairwise (fun a b => key a ≤ key b) := by
  induction xs with
  | nil => simp [insAnchor]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hp
    dsimp only [insAnchor]; split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact hxy.trans (hp.1 z hzy)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hp.2⟩
      rw [insAnchor_mem] at hz
      rcases hz with rfl | hzy
      · omega
      · exact hp.1 z hzy

private theorem sortAnchors_spec {r : Nat} (key : Fin r → Nat) :
    let ord := sortAnchors key (List.finRange r)
    ord.length = r ∧ ord.Nodup ∧ (∀ x : Fin r, x ∈ ord) ∧
      ord.Pairwise (fun a b => key a ≤ key b) := by
  have hgen : ∀ l : List (Fin r), l.Nodup →
      (sortAnchors key l).length = l.length ∧
      (sortAnchors key l).Nodup ∧
      (∀ z, z ∈ sortAnchors key l ↔ z ∈ l) ∧
      (sortAnchors key l).Pairwise (fun a b => key a ≤ key b) := by
    intro l; induction l with
    | nil => intro _; simp [sortAnchors]
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hlen, hnd', hmem, hpw⟩ := ih hnd.2
      refine ⟨by dsimp only [sortAnchors]; rw [insAnchor_length, hlen, List.length_cons],
        insAnchor_nodup key x (fun h => hnd.1 ((hmem x).mp h)) hnd',
        fun z => by dsimp only [sortAnchors]; rw [insAnchor_mem, hmem, List.mem_cons],
        insAnchor_pairwise key x hpw⟩
  obtain ⟨hlen, hnd, hmem, hpw⟩ := hgen (List.finRange r) (List.nodup_finRange r)
  exact ⟨hlen.trans (List.length_finRange), hnd,
    fun x => (hmem x).mpr (List.mem_finRange x), hpw⟩

private def oracleBobPref {r : Nat} (fanOut : Fin r → Nat) (m : Nat) : Nat :=
  ∑ j ∈ Finset.range m, if h : j < r then fanOut ⟨j, h⟩ else 0

private theorem oracleBobPref_succ {r : Nat} (fanOut : Fin r → Nat) (j : Nat) (hj : j < r) :
    oracleBobPref fanOut (j + 1) = oracleBobPref fanOut j + fanOut ⟨j, hj⟩ := by
  dsimp only [oracleBobPref]; rw [Finset.sum_range_succ]; simp [hj]

private theorem oracleBobPref_mono {r : Nat} (fanOut : Fin r → Nat) {a b : Nat} (hab : a ≤ b) :
    oracleBobPref fanOut a ≤ oracleBobPref fanOut b := by
  dsimp only [oracleBobPref]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private def oracleBobWireList {n r : Nat} (fanOut : Fin r → Nat)
    (aliceBits bobBits : Fin (r + 1) → Nat)
    (hbob : ∀ j (hj : j < r), bobBits ⟨j, Nat.lt_succ_of_lt hj⟩ = fanOut ⟨j, hj⟩)
    (t : Fin (r + 1)) :
    (m : Nat) → m ≤ t.val → List (ProtocolWireSource n (r + 1) aliceBits bobBits t)
  | 0, _ => []
  | m + 1, hm =>
      have hmr : m < r := by have := t.isLt; omega
      let jRound : Fin (r + 1) := ⟨m, by omega⟩
      let chunk := (List.finRange (fanOut ⟨m, hmr⟩)).map (fun outIdx =>
        ProtocolWireSource.prevBob jRound (show jRound.val < t.val by dsimp [jRound]; omega)
          ⟨outIdx.val, by rw [hbob m hmr]; exact outIdx.isLt⟩)
      oracleBobWireList fanOut aliceBits bobBits hbob t m (Nat.le_of_succ_le hm) ++ chunk

private theorem oracleBobWireList_len {n r : Nat} (fanOut : Fin r → Nat)
    (aliceBits bobBits : Fin (r + 1) → Nat)
    (hbob : ∀ j (hj : j < r), bobBits ⟨j, Nat.lt_succ_of_lt hj⟩ = fanOut ⟨j, hj⟩)
    (t : Fin (r + 1)) (m : Nat) (hm : m ≤ t.val) :
    (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m hm).length =
      oracleBobPref fanOut m := by
  induction m with
  | zero => simp [oracleBobWireList, oracleBobPref]
  | succ m ih =>
    have hmr : m < r := by have := t.isLt; omega
    dsimp only [oracleBobWireList]
    rw [List.length_append, ih (Nat.le_of_succ_le hm), List.length_map, List.length_finRange,
      oracleBobPref_succ fanOut m hmr]

private theorem oracleBobWireList_get {n r : Nat} (fanOut : Fin r → Nat)
    (aliceBits bobBits : Fin (r + 1) → Nat)
    (hbob : ∀ j (hj : j < r), bobBits ⟨j, Nat.lt_succ_of_lt hj⟩ = fanOut ⟨j, hj⟩)
    (t : Fin (r + 1)) (m : Nat) (hm : m ≤ t.val)
    (pos : Fin r) (hpm : pos.val < m) (outIdx : Fin (fanOut pos))
    (hidx : oracleBobPref fanOut pos.val + outIdx.val <
      (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m hm).length) :
    getElem (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m hm)
        (oracleBobPref fanOut pos.val + outIdx.val) hidx =
      ProtocolWireSource.prevBob ⟨pos.val, by omega⟩ (by dsimp; omega)
        ⟨outIdx.val, by rw [hbob pos.val pos.isLt]; exact outIdx.isLt⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hmr : m < r := by have := t.isLt; omega
    by_cases hlt : pos.val < m
    · have hleft : oracleBobPref fanOut pos.val + outIdx.val <
          (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m
            (Nat.le_of_succ_le hm)).length := by
        rw [oracleBobWireList_len]
        have h1 : oracleBobPref fanOut pos.val + outIdx.val <
            oracleBobPref fanOut (pos.val + 1) := by
          rw [oracleBobPref_succ fanOut pos.val pos.isLt]
          exact Nat.add_lt_add_left outIdx.isLt _
        exact lt_of_lt_of_le h1 (oracleBobPref_mono fanOut hlt)
      dsimp only [oracleBobWireList] at hidx ⊢
      rw [List.getElem_append_left hleft]
      exact ih (Nat.le_of_succ_le hm) hlt hleft
    · have hpeq : pos = ⟨m, hmr⟩ := Fin.ext (by dsimp; omega)
      subst hpeq
      have hge : (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m
          (Nat.le_of_succ_le hm)).length ≤ oracleBobPref fanOut m + outIdx.val := by
        rw [oracleBobWireList_len]; omega
      dsimp only [oracleBobWireList] at hidx ⊢
      rw [List.getElem_append_right hge]
      have hsub : oracleBobPref fanOut m + outIdx.val -
          (oracleBobWireList (n := n) fanOut aliceBits bobBits hbob t m
            (Nat.le_of_succ_le hm)).length = outIdx.val := by
        rw [oracleBobWireList_len]; omega
      simp only [hsub, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private def oracleRemapWire (n ar m : Nat) (har : n ≤ ar) (u : Fin (n + m)) : Fin (ar + m) :=
  if hu : u.val < n then
    ⟨u.val, by omega⟩
  else
    ⟨ar + (u.val - n), by have := u.isLt; omega⟩

private theorem oracleRemapWire_inj (n ar m : Nat) (har : n ≤ ar) :
    Function.Injective (oracleRemapWire n ar m har) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp only [oracleRemapWire] at hv
  by_cases ha : a.val < n <;> by_cases hb : b.val < n
  · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [ha, hb, ↓reduceDIte] at hv; omega
  · simp only [ha, hb, ↓reduceDIte] at hv; omega
  · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext (by omega)

private def oracleRemapGateAux {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (i : Fin A)
    (g : AC0pOracleGateOp (n + i.val) C.numOracles C.oracleFanOut)
    (hgate : C.gates ⟨i.val, lt_of_lt_of_le i.isLt hA⟩ = g) :
    AC0pGateOp (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val + i.val) :=
  let fanOut : Fin C.numOracles → Nat := fun j => C.oracleFanOut (ordEquiv j)
  let ar : Nat := n + oracleBobPref fanOut t.val
  have har : n ≤ ar := Nat.le_add_right _ _
  match g with
  | .const b => .const b
  | .not u => .not (oracleRemapWire n ar i.val har u)
  | .bigOr ws => .bigOr (ws.map ⟨oracleRemapWire n ar i.val har, oracleRemapWire_inj n ar i.val har⟩)
  | .bigAnd ws => .bigAnd (ws.map ⟨oracleRemapWire n ar i.val har, oracleRemapWire_inj n ar i.val har⟩)
  | .modP ws => .modP (ws.map ⟨oracleRemapWire n ar i.val har, oracleRemapWire_inj n ar i.val har⟩)
  | .oracleOut oid outIdx =>
      have hanc_lt : C.oracleAnchor oid < A :=
        lt_of_le_of_lt (C.oracle_causal ⟨i.val, lt_of_lt_of_le i.isLt hA⟩ oid outIdx hgate) i.isLt
      let pos := ordEquiv.symm oid
      have hpos_lt : pos.val < t.val := hprev oid hanc_lt
      have hout_lt : outIdx.val < fanOut pos := by
        dsimp only [fanOut, pos]; simp [outIdx.isLt]
      have hbob_idx : n + oracleBobPref fanOut pos.val + outIdx.val < ar + i.val := by
        have h1 : oracleBobPref fanOut pos.val + outIdx.val < oracleBobPref fanOut (pos.val + 1) := by
          rw [oracleBobPref_succ fanOut pos.val pos.isLt]; exact Nat.add_lt_add_left hout_lt _
        have h2 : oracleBobPref fanOut (pos.val + 1) ≤ oracleBobPref fanOut t.val :=
          oracleBobPref_mono fanOut hpos_lt
        dsimp only [ar]; omega
      .not ⟨n + oracleBobPref fanOut pos.val + outIdx.val, hbob_idx⟩

private def buildOracleSubCircuit {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (target : Fin (n + A)) :
    AC0pDagCircuit (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val) p where
  numGates := A
  gates := fun i =>
    oracleRemapGateAux C ordEquiv t A hA hprev i (C.gates ⟨i.val, lt_of_lt_of_le i.isLt hA⟩) rfl
  output := oracleRemapWire n (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val)
    A (Nat.le_add_right _ _) target

private theorem buildOracleSubCircuit_gate_eq {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (target : Fin (n + A)) (i : Fin A)
    (g : AC0pOracleGateOp (n + i.val) C.numOracles C.oracleFanOut)
    (hgt : C.gates ⟨i.val, lt_of_lt_of_le i.isLt hA⟩ = g) :
    (buildOracleSubCircuit C ordEquiv t A hA hprev target).gates i =
      oracleRemapGateAux C ordEquiv t A hA hprev i g hgt := by
  subst hgt; rfl

private theorem buildOracleSubCircuit_depth {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (target : Fin (n + A)) (w₀ : Fin (n + A)) :
    let ar := n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val
    (buildOracleSubCircuit C ordEquiv t A hA hprev target).wireDepth
        (oracleRemapWire n ar A (Nat.le_add_right _ _) w₀) =
      C.subcircuitWireDepth ⟨w₀.val, by have := w₀.isLt; omega⟩ := by
  let fanOut : Fin C.numOracles → Nat := fun j => C.oracleFanOut (ordEquiv j)
  let ar : Nat := n + oracleBobPref fanOut t.val
  have har : n ≤ ar := Nat.le_add_right _ _
  let D := buildOracleSubCircuit C ordEquiv t A hA hprev target
  have hDn : D.numGates = A := rfl
  suffices ∀ (m : Nat) (w : Fin (n + A)), w.val = m →
      D.wireDepth (oracleRemapWire n ar A har w) =
        C.subcircuitWireDepth ⟨w.val, by have := w.isLt; omega⟩ from
    this w₀.val w₀ rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm
    by_cases hw : w.val < n
    · have hrw : oracleRemapWire n ar A har w = ⟨w.val, by omega⟩ := by
        dsimp only [oracleRemapWire]; simp only [hw, ↓reduceDIte]
      rw [hrw, oracleSubWireDepth_input C _ hw]
      exact wireDepth_input D _ (by dsimp only [ar]; omega)
    · have hrw : oracleRemapWire n ar A har w = ⟨ar + (w.val - n), by have := w.isLt; omega⟩ := by
        dsimp only [oracleRemapWire]; simp only [hw, ↓reduceDIte]
      have hrw_val : (oracleRemapWire n ar A har w).val = ar + (w.val - n) := by rw [hrw]
      have hnw_D : ¬ (oracleRemapWire n ar A har w).val < ar := by rw [hrw_val]; omega
      have hiA : w.val - n < A := by have := w.isLt; omega
      have hiC : w.val - n < C.numGates := lt_of_lt_of_le hiA hA
      rw [wireDepth_gate D (oracleRemapWire n ar A har w) hnw_D ⟨w.val - n, hiA⟩ (Fin.ext (by
        dsimp only; rw [hrw_val]; exact (Nat.add_sub_cancel_left ar (w.val - n)).symm)),
        oracleSubWireDepth_gate C ⟨w.val, by have := w.isLt; omega⟩ hw ⟨w.val - n, hiC⟩ rfl]
      have hih_u : ∀ (u : Fin (n + (⟨w.val - n, hiC⟩ : Fin C.numGates).val))
          (hlt : (oracleRemapWire n ar (w.val - n) har u).val <
            n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val + D.numGates),
          D.wireDepth ⟨(oracleRemapWire n ar (w.val - n) har u).val, hlt⟩ =
            C.subcircuitWireDepth ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ := by
        intro u hlt
        have hu_lt : u.val < m := by have := u.isLt; dsimp at this; omega
        have heq : (⟨(oracleRemapWire n ar (w.val - n) har u).val, hlt⟩ :
            Fin (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val + D.numGates)) =
            oracleRemapWire n ar A har ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ := by
          apply Fin.ext; dsimp only [oracleRemapWire, ar, fanOut]
          by_cases hu : u.val < n <;> simp [hu]
        rw [heq]
        exact ih u.val hu_lt ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ rfl
      have hge : ∀ g (hgt : C.gates ⟨w.val - n, hiC⟩ = g),
          D.gates ⟨w.val - n, hiA⟩ =
            oracleRemapGateAux C ordEquiv t A hA hprev ⟨w.val - n, hiA⟩ g hgt :=
        fun g hgt => buildOracleSubCircuit_gate_eq C ordEquiv t A hA hprev target ⟨w.val - n, hiA⟩ g hgt
      cases hgt : C.gates ⟨w.val - n, hiC⟩ with
      | const b =>
        rw [hge _ hgt]; rfl
      | oracleOut oid outIdx =>
        rw [hge _ hgt]
        dsimp only [oracleRemapGateAux]
        have hanc_lt : C.oracleAnchor oid < A :=
          lt_of_le_of_lt (C.oracle_causal ⟨w.val - n, hiC⟩ oid outIdx hgt) hiA
        have hpos_lt := hprev oid hanc_lt
        have hout_lt : outIdx.val < fanOut (ordEquiv.symm oid) := by
          dsimp only [fanOut]; simp [outIdx.isLt]
        have hlt_ar : n + oracleBobPref fanOut (ordEquiv.symm oid).val + outIdx.val < ar := by
          have h1 : oracleBobPref fanOut (ordEquiv.symm oid).val + outIdx.val <
              oracleBobPref fanOut ((ordEquiv.symm oid).val + 1) := by
            rw [oracleBobPref_succ fanOut _ (ordEquiv.symm oid).isLt]
            exact Nat.add_lt_add_left hout_lt _
          have h2 : oracleBobPref fanOut ((ordEquiv.symm oid).val + 1) ≤
              oracleBobPref fanOut t.val := oracleBobPref_mono fanOut hpos_lt
          dsimp only [ar]; omega
        exact wireDepth_input D _ hlt_ar
      | not u =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]
        exact hih_u u _
      | bigOr ws | bigAnd ws | modP ws =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]; congr 1
        rw [Finset.sup_map]
        apply Finset.sup_congr rfl; intro u _
        exact hih_u u _

private theorem buildOracleSubCircuit_output_depth {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (target : Fin (n + A)) :
    (buildOracleSubCircuit C ordEquiv t A hA hprev target).depth =
      C.subcircuitWireDepth ⟨target.val, by have := target.isLt; omega⟩ :=
  buildOracleSubCircuit_depth C ordEquiv t A hA hprev target target

private theorem buildOracleSubCircuit_eval {n p : Nat} (C : AC0pOracleDagCircuit n p)
    (ordEquiv : Fin C.numOracles ≃ Fin C.numOracles) (x : Cube n)
    (t : Fin (C.numOracles + 1)) (A : Nat) (hA : A ≤ C.numGates)
    (hprev : ∀ oid : Fin C.numOracles,
      C.oracleAnchor oid < A → (ordEquiv.symm oid).val < t.val)
    (target : Fin (n + A)) (w₀ : Fin (n + A))
    (rinp : Cube (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val))
    (hrinp_in : ∀ u : Fin n, rinp ⟨u.val, by omega⟩ = x u)
    (hrinp_bob : ∀ (pos : Fin C.numOracles) (_hpt : pos.val < t.val)
      (outIdx : Fin (C.oracleFanOut (ordEquiv pos)))
      (hlt : n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) pos.val + outIdx.val <
        n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val),
      rinp ⟨n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) pos.val + outIdx.val, hlt⟩ =
        !(C.oracleFn (ordEquiv pos) (fun k =>
          let u := C.oracleInputs (ordEquiv pos) k
          C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le (ordEquiv pos); omega⟩)
          outIdx)) :
    let ar := n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val
    (buildOracleSubCircuit C ordEquiv t A hA hprev target).evalWire rinp
        (oracleRemapWire n ar A (Nat.le_add_right _ _) w₀) =
      C.evalWire x ⟨w₀.val, by have := w₀.isLt; omega⟩ := by
  let fanOut : Fin C.numOracles → Nat := fun j => C.oracleFanOut (ordEquiv j)
  let ar : Nat := n + oracleBobPref fanOut t.val
  have har : n ≤ ar := Nat.le_add_right _ _
  let D := buildOracleSubCircuit C ordEquiv t A hA hprev target
  have hDn : D.numGates = A := rfl
  suffices ∀ (m : Nat) (w : Fin (n + A)), w.val = m →
      D.evalWire rinp (oracleRemapWire n ar A har w) =
        C.evalWire x ⟨w.val, by have := w.isLt; omega⟩ from
    this w₀.val w₀ rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm
    by_cases hw : w.val < n
    · have hrw : oracleRemapWire n ar A har w = ⟨w.val, by omega⟩ := by
        dsimp only [oracleRemapWire]; simp only [hw, ↓reduceDIte]
      rw [hrw, oracleEvalWire_input C x _ hw]
      exact (evalWire_input D rinp _ (by dsimp only [ar]; omega)).trans (hrinp_in ⟨w.val, hw⟩)
    · have hrw : oracleRemapWire n ar A har w = ⟨ar + (w.val - n), by have := w.isLt; omega⟩ := by
        dsimp only [oracleRemapWire]; simp only [hw, ↓reduceDIte]
      have hrw_val : (oracleRemapWire n ar A har w).val = ar + (w.val - n) := by rw [hrw]
      have hnw_D : ¬ (oracleRemapWire n ar A har w).val < ar := by rw [hrw_val]; omega
      have hiA : w.val - n < A := by have := w.isLt; omega
      have hiC : w.val - n < C.numGates := lt_of_lt_of_le hiA hA
      rw [evalWire_gate D rinp (oracleRemapWire n ar A har w) hnw_D ⟨w.val - n, hiA⟩ (Fin.ext (by
        dsimp only; rw [hrw_val]; exact (Nat.add_sub_cancel_left ar (w.val - n)).symm)),
        oracleEvalWire_gate C x ⟨w.val, by have := w.isLt; omega⟩ hw ⟨w.val - n, hiC⟩ rfl]
      have hih_u : ∀ (u : Fin (n + (⟨w.val - n, hiC⟩ : Fin C.numGates).val))
          (hlt : (oracleRemapWire n (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val)
              (w.val - n) har u).val <
            n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val + D.numGates),
          D.evalWire rinp ⟨(oracleRemapWire n
              (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val)
              (w.val - n) har u).val, hlt⟩ =
            C.evalWire x ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ := by
        intro u hlt
        have hu_lt : u.val < m := by have := u.isLt; dsimp at this; omega
        have heq : (⟨(oracleRemapWire n
              (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val)
              (w.val - n) har u).val, hlt⟩ :
            Fin (n + oracleBobPref (fun j => C.oracleFanOut (ordEquiv j)) t.val + D.numGates)) =
            oracleRemapWire n ar A har ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ := by
          apply Fin.ext; dsimp only [oracleRemapWire, ar, fanOut]
          by_cases hu : u.val < n <;> simp [hu]
        rw [heq]
        exact ih u.val hu_lt ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ rfl
      have hge : ∀ g (hgt : C.gates ⟨w.val - n, hiC⟩ = g),
          D.gates ⟨w.val - n, hiA⟩ =
            oracleRemapGateAux C ordEquiv t A hA hprev ⟨w.val - n, hiA⟩ g hgt :=
        fun g hgt => buildOracleSubCircuit_gate_eq C ordEquiv t A hA hprev target ⟨w.val - n, hiA⟩ g hgt
      cases hgt : C.gates ⟨w.val - n, hiC⟩ with
      | const b =>
        rw [hge _ hgt]; rfl
      | oracleOut oid outIdx =>
        rw [hge _ hgt]
        dsimp only [oracleRemapGateAux]
        have hanc_lt : C.oracleAnchor oid < A :=
          lt_of_le_of_lt (C.oracle_causal ⟨w.val - n, hiC⟩ oid outIdx hgt) hiA
        let pos := ordEquiv.symm oid
        have hpos_lt : pos.val < t.val := hprev oid hanc_lt
        have hoid_eq : ordEquiv pos = oid := ordEquiv.apply_symm_apply oid
        have hout_lt : outIdx.val < C.oracleFanOut (ordEquiv pos) := by
          simp [pos, outIdx.isLt]
        have hlt_ar : n + oracleBobPref fanOut pos.val + outIdx.val < ar := by
          have h1 : oracleBobPref fanOut pos.val + outIdx.val <
              oracleBobPref fanOut (pos.val + 1) := by
            rw [oracleBobPref_succ fanOut pos.val pos.isLt]; exact Nat.add_lt_add_left hout_lt _
          have h2 : oracleBobPref fanOut (pos.val + 1) ≤ oracleBobPref fanOut t.val :=
            oracleBobPref_mono fanOut hpos_lt
          dsimp only [ar]; omega
        have hei_b : D.evalWire rinp ⟨n + oracleBobPref fanOut pos.val + outIdx.val, by
              dsimp only [ar, fanOut] at hlt_ar ⊢; omega⟩ =
            rinp ⟨n + oracleBobPref fanOut pos.val + outIdx.val, hlt_ar⟩ :=
          evalWire_input D rinp _ hlt_ar
        rw [hei_b, hrinp_bob pos hpos_lt ⟨outIdx.val, hout_lt⟩ hlt_ar, Bool.not_not]
        have hcast_out : ∀ (o1 o2 : Fin C.numOracles) (ho : o1 = o2)
            (idx1 : Fin (C.oracleFanOut o1)) (idx2 : Fin (C.oracleFanOut o2)),
            idx1.val = idx2.val →
            C.oracleFn o1 (fun k =>
              let u := C.oracleInputs o1 k
              C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le o1; omega⟩) idx1 =
            C.oracleFn o2 (fun k =>
              let u := C.oracleInputs o2 k
              C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le o2; omega⟩) idx2 := by
          rintro o1 _ rfl idx1 idx2 hv
          have : idx1 = idx2 := Fin.ext hv; subst this; rfl
        exact hcast_out (ordEquiv pos) oid hoid_eq ⟨outIdx.val, hout_lt⟩ outIdx rfl
      | not u =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]
        exact congrArg Bool.not (hih_u u _)
      | bigOr ws =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]; apply decide_eq_decide.mpr
        constructor
        · rintro ⟨w', hw', hev'⟩
          simp only [Finset.mem_map] at hw'
          rcases hw' with ⟨u, hu, rfl⟩
          dsimp only [Function.Embedding.coeFn_mk] at hev'
          rw [hih_u u _] at hev'
          exact ⟨u, hu, hev'⟩
        · rintro ⟨u, hu, hev⟩
          refine ⟨oracleRemapWire n ar (w.val - n) har u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
          rw [hih_u u _]; exact hev
      | bigAnd ws =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]; apply decide_eq_decide.mpr
        constructor
        · intro hall u hu
          have hev' := hall (oracleRemapWire n ar (w.val - n) har u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
          rwa [hih_u u _] at hev'
        · intro hall w' hw'
          simp only [Finset.mem_map] at hw'
          rcases hw' with ⟨u, hu, rfl⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [hih_u u _]; exact hall u hu
      | modP ws =>
        rw [hge _ hgt]; dsimp only [oracleRemapGateAux]; apply decide_eq_decide.mpr
        have hcard : ((ws.map ⟨oracleRemapWire n ar (w.val - n) har,
              oracleRemapWire_inj n ar (w.val - n) har⟩).filter
            (fun w' => D.evalWire rinp ⟨w'.val, by
                have := w'.isLt; dsimp only [ar, fanOut] at this ⊢; omega⟩ =
              true)).card =
            (ws.filter (fun u =>
              C.evalWire x ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ = true)).card := by
          rw [Finset.filter_map, Finset.card_map]
          congr 1; apply Finset.filter_congr; intro u _
          dsimp only [Function.comp_def, Function.Embedding.coeFn_mk]
          rw [hih_u u _]
        rw [hcard]

/-- **Oracle-Circuit to Interactive-Compression Compiler (`Proposition 5.1` of Oliveira–Santhanam
'15):**
Every `AC⁰[p]`-oracle DAG circuit `C : AC0pOracleDagCircuit n p` with `r = C.numOracles` arbitrary
multi-output oracle gates can be simulated by a deterministic `(r + 1)`-round `AC⁰[p]`-compression
protocol `proto : AC0pCompressionProtocol n p` with:
1. `proto.rounds = C.numOracles + 1`,
2. `proto.cost = C.totalOracleFanIn + 1`,
3. **zero** depth increase: `proto.maxDepth ≤ C.subcircuitDepth`,
4. **zero** gate-count increase: `proto.maxSize ≤ C.numGates`,
5. `proto.maxArity ≤ n + C.totalOracleFanOut`,
6. exact correctness: `∀ x : Cube n, proto.eval x = C.eval x`. -/
theorem os15_prop_5_1_oracle_circuit_to_protocol {n p : Nat} (C : AC0pOracleDagCircuit n p) :
    ∃ proto : AC0pCompressionProtocol n p,
      proto.rounds = C.numOracles + 1 ∧
      proto.cost = C.totalOracleFanIn + 1 ∧
      proto.maxDepth ≤ C.subcircuitDepth ∧
      proto.maxSize ≤ C.numGates ∧
      proto.maxArity ≤ n + C.totalOracleFanOut ∧
      (∀ x : Cube n, proto.eval x = C.eval x) := by
  let r := C.numOracles
  let ord := sortAnchors C.oracleAnchor (List.finRange r)
  obtain ⟨hord_len, hord_nd, hord_mem, hord_pw⟩ := sortAnchors_spec C.oracleAnchor
  let ordAt : Fin r → Fin r := fun t => ord[t.val]'(by rw [hord_len]; exact t.isLt)
  have hordAt_inj : Function.Injective ordAt := fun a b hab => by
    have hidx := (List.Nodup.getElem_inj_iff hord_nd).mp hab
    exact Fin.ext hidx
  let ordEquiv : Fin r ≃ Fin r :=
    Equiv.ofBijective ordAt (Finite.injective_iff_bijective.mp hordAt_inj)
  have hord_lt : ∀ a b : Fin r,
      C.oracleAnchor a < C.oracleAnchor b → (ordEquiv.symm a).val < (ordEquiv.symm b).val := by
    intro a b hlt
    by_contra hge
    have hle : (ordEquiv.symm b).val ≤ (ordEquiv.symm a).val := by omega
    rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · have hfeq : ordEquiv.symm b = ordEquiv.symm a := Fin.ext heq
      have hab : b = a := ordEquiv.symm.injective hfeq
      subst hab; omega
    · have hpw_ab := (List.pairwise_iff_getElem.mp hord_pw)
        (ordEquiv.symm b).val (ordEquiv.symm a).val
        (by rw [hord_len]; exact (ordEquiv.symm b).isLt)
        (by rw [hord_len]; exact (ordEquiv.symm a).isLt) hlt'
      have hb_eq : ord[(ordEquiv.symm b).val]'(by rw [hord_len]; exact (ordEquiv.symm b).isLt) =
          b := by
        change ordAt (ordEquiv.symm b) = b
        exact ordEquiv.apply_symm_apply b
      have ha_eq : ord[(ordEquiv.symm a).val]'(by rw [hord_len]; exact (ordEquiv.symm a).isLt) =
          a := by
        change ordAt (ordEquiv.symm a) = a
        exact ordEquiv.apply_symm_apply a
      rw [hb_eq, ha_eq] at hpw_ab
      omega
  let fanOut : Fin r → Nat := fun j => C.oracleFanOut (ordEquiv j)
  let aliceBits : Fin (r + 1) → Nat :=
    fun t => if h : t.val < r then C.oracleFanIn (ordEquiv ⟨t.val, h⟩) else 1
  let bobBits : Fin (r + 1) → Nat :=
    fun t => if h : t.val < r then C.oracleFanOut (ordEquiv ⟨t.val, h⟩) else 0
  have hbob_eq : ∀ j (hj : j < r), bobBits ⟨j, Nat.lt_succ_of_lt hj⟩ = fanOut ⟨j, hj⟩ := by
    intro j hj; dsimp only [bobBits, fanOut]; simp [hj]
  let bobPref : Nat → Nat := oracleBobPref fanOut
  have hbobPref_r : bobPref r = C.totalOracleFanOut := by
    dsimp only [bobPref, oracleBobPref, fanOut, AC0pOracleDagCircuit.totalOracleFanOut]
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr :
        (∑ j : Fin r, if h : j.val < r then C.oracleFanOut (ordEquiv ⟨j.val, h⟩) else 0) =
        ∑ j : Fin r, C.oracleFanOut (ordEquiv j) := by
      apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    rw [hcongr, Equiv.sum_comp ordEquiv C.oracleFanOut]
  let bobWireList : (t : Fin (r + 1)) → (m : Nat) → m ≤ t.val →
      List (ProtocolWireSource n (r + 1) aliceBits bobBits t) :=
    oracleBobWireList (n := n) fanOut aliceBits bobBits hbob_eq
  have hbobWireList_len : ∀ (t : Fin (r + 1)) (m : Nat) (hm : m ≤ t.val),
      (bobWireList t m hm).length = bobPref m :=
    oracleBobWireList_len (n := n) fanOut aliceBits bobBits hbob_eq
  let roundArity : Fin (r + 1) → Nat := fun t => n + bobPref t.val
  let wireSource : (t : Fin (r + 1)) → Fin (roundArity t) →
      ProtocolWireSource n (r + 1) aliceBits bobBits t :=
    fun t u =>
      if hu : u.val < n then
        .inputBit ⟨u.val, hu⟩
      else
        getElem (bobWireList t t.val (le_refl _)) (u.val - n) (by
          rw [hbobWireList_len]; have := u.isLt; dsimp only [roundArity] at this; omega)
  let proto : AC0pCompressionProtocol n p :=
    { rounds := r + 1
      aliceBits := aliceBits
      bobBits := bobBits
      roundArity := roundArity
      wireSource := wireSource
      aliceCircuits := fun t k =>
        if ht : t.val < r then
          let oid := ordEquiv ⟨t.val, ht⟩
          have hk : k.val < C.oracleFanIn oid := by
            have := k.isLt; dsimp only [aliceBits] at this; simp only [ht, ↓reduceDIte] at this
            exact this
          buildOracleSubCircuit C ordEquiv t (C.oracleAnchor oid) (C.anchor_le oid)
            (fun oid' hlt => by
              have h1 := hord_lt oid' oid hlt
              simpa [oid] using h1)
            (C.oracleInputs oid ⟨k.val, hk⟩)
        else
          buildOracleSubCircuit C ordEquiv t C.numGates (le_refl _)
            (fun oid' _ => by have := (ordEquiv.symm oid').isLt; omega)
            C.output
      bobStrategy := fun t aPref =>
        if ht : t.val < r then
          let oid := ordEquiv ⟨t.val, ht⟩
          let inp : Cube (C.oracleFanIn oid) := fun k =>
            aPref t (le_refl _) ⟨k.val, by dsimp only [aliceBits]; simp [ht]; exact k.isLt⟩
          fun outBit =>
            have hout : outBit.val < C.oracleFanOut oid := by
              have := outBit.isLt; dsimp only [bobBits] at this; simp only [ht, ↓reduceDIte] at this
              exact this
            !(C.oracleFn oid inp ⟨outBit.val, hout⟩)
        else
          fun outBit =>
            have h0 : outBit.val < 0 := by
              have := outBit.isLt; dsimp only [bobBits] at this; simp only [ht, ↓reduceDIte] at this
              exact this
            absurd h0 (Nat.not_lt_zero _)
      accept := fun w =>
        (w ⟨r, Nat.lt_succ_self r⟩).1 ⟨0, by dsimp only [aliceBits]; simp⟩ }
  have hcost_eq : proto.cost = C.totalOracleFanIn + 1 := by
    dsimp only [AC0pCompressionProtocol.cost, proto, AC0pOracleDagCircuit.totalOracleFanIn]
    rw [Fin.sum_univ_castSucc]
    have hlast : aliceBits (Fin.last r) = 1 := by dsimp only [aliceBits]; simp
    have hhead : (∑ t : Fin r, aliceBits t.castSucc) = ∑ oid : Fin r, C.oracleFanIn oid := by
      have h1 : (∑ t : Fin r, aliceBits t.castSucc) = ∑ t : Fin r, C.oracleFanIn (ordEquiv t) := by
        apply Finset.sum_congr rfl; intro t _
        dsimp only [aliceBits]; simp [t.isLt]
      rw [h1, Equiv.sum_comp ordEquiv C.oracleFanIn]
    rw [hhead, hlast]
  have hdepth_le : proto.maxDepth ≤ C.subcircuitDepth := by
    dsimp only [AC0pCompressionProtocol.maxDepth, proto, AC0pOracleDagCircuit.subcircuitDepth]
    apply Finset.sup_le; intro t _
    apply Finset.sup_le; intro k _
    by_cases ht : t.val < r
    · simp only [ht, ↓reduceDIte]
      rw [buildOracleSubCircuit_output_depth]
      exact Finset.le_sup (f := C.subcircuitWireDepth) (Finset.mem_univ _)
    · simp only [ht, ↓reduceDIte]
      rw [buildOracleSubCircuit_output_depth]
      exact Finset.le_sup (f := C.subcircuitWireDepth) (Finset.mem_univ _)
  have hsize_le : proto.maxSize ≤ C.numGates := by
    dsimp only [AC0pCompressionProtocol.maxSize, proto]
    apply Finset.sup_le; intro t _
    apply Finset.sup_le; intro k _
    by_cases ht : t.val < r
    · simp only [ht, ↓reduceDIte]
      exact C.anchor_le (ordEquiv ⟨t.val, ht⟩)
    · simp only [ht, ↓reduceDIte]
      exact le_refl C.numGates
  have harity_le : proto.maxArity ≤ n + C.totalOracleFanOut := by
    dsimp only [AC0pCompressionProtocol.maxArity, proto, roundArity]
    apply Finset.sup_le; intro t _
    rw [← hbobPref_r]
    exact Nat.add_le_add_left (oracleBobPref_mono fanOut (by have := t.isLt; omega)) n
  have heval_eq : ∀ x : Cube n, proto.eval x = C.eval x := by
    intro x
    have hpr : proto.rounds = r + 1 := rfl
    obtain ⟨hA_tr, hB_tr, _⟩ := proto.transcript_consistent_unique x
    have hrinp_in : ∀ (t : Fin (r + 1)) (u : Fin n),
        proto.evalRoundInput t x (proto.transcript x) ⟨u.val, by dsimp only [proto, roundArity]; omega⟩ =
          x u := by
      intro t u
      dsimp only [AC0pCompressionProtocol.evalRoundInput, proto, wireSource]
      simp only [u.isLt, ↓reduceDIte]
    have hrinp_bob_wire : ∀ (t : Fin (r + 1)) (pos : Fin r) (hpt : pos.val < t.val)
        (outIdx : Fin (C.oracleFanOut (ordEquiv pos)))
        (hlt : n + bobPref pos.val + outIdx.val < roundArity t),
        proto.evalRoundInput t x (proto.transcript x) ⟨n + bobPref pos.val + outIdx.val, hlt⟩ =
          ((proto.transcript x) ⟨pos.val, by have := pos.isLt; omega⟩).2
            ⟨outIdx.val, by dsimp only [proto, bobBits]; simp [pos.isLt, outIdx.isLt]⟩ := by
      intro t pos hpt outIdx hlt
      dsimp only [AC0pCompressionProtocol.evalRoundInput, proto]
      have hws : wireSource t ⟨n + bobPref pos.val + outIdx.val, hlt⟩ =
          ProtocolWireSource.prevBob ⟨pos.val, by have := pos.isLt; omega⟩ (by dsimp; omega)
            ⟨outIdx.val, by dsimp only [bobBits]; simp [pos.isLt, outIdx.isLt]⟩ := by
        dsimp only [wireSource]
        have hnotn : ¬ (n + bobPref pos.val + outIdx.val < n) := by omega
        simp only [hnotn, ↓reduceDIte]
        have hsub : n + bobPref pos.val + outIdx.val - n = bobPref pos.val + outIdx.val := by omega
        simp only [hsub]
        simpa [bobWireList, bobPref, fanOut] using
          oracleBobWireList_get (n := n) fanOut aliceBits bobBits hbob_eq t t.val (le_refl _)
            pos hpt outIdx (by
              rw [oracleBobWireList_len]
              have h1 : oracleBobPref fanOut pos.val + outIdx.val <
                  oracleBobPref fanOut (pos.val + 1) := by
                rw [oracleBobPref_succ fanOut pos.val pos.isLt]
                exact Nat.add_lt_add_left outIdx.isLt _
              exact lt_of_lt_of_le h1 (oracleBobPref_mono fanOut hpt))
      rw [hws]
    have hbob_all : ∀ (m : Nat) (pos : Fin r), pos.val < m →
        ∀ outIdx : Fin (C.oracleFanOut (ordEquiv pos)),
          ((proto.transcript x) ⟨pos.val, by have := pos.isLt; omega⟩).2
            ⟨outIdx.val, by dsimp only [proto, bobBits]; simp [pos.isLt, outIdx.isLt]⟩ =
          !(C.oracleFn (ordEquiv pos) (fun k =>
            let u := C.oracleInputs (ordEquiv pos) k
            C.evalWire x ⟨u.val, by have := u.isLt; have := C.anchor_le (ordEquiv pos); omega⟩)
            outIdx) := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro pos hpm outIdx
        by_cases hlt : pos.val < m
        · exact ih pos hlt outIdx
        · have hpeq : pos.val = m := by omega
          have hB_pos := hB_tr ⟨pos.val, by have := pos.isLt; omega⟩
          have hA_pos : ∀ k : Fin (C.oracleFanIn (ordEquiv pos)),
              ((proto.transcript x) ⟨pos.val, by have := pos.isLt; omega⟩).1
                ⟨k.val, by dsimp only [proto, aliceBits]; simp [pos.isLt, k.isLt]⟩ =
              C.evalWire x ⟨(C.oracleInputs (ordEquiv pos) k).val, by
                have := (C.oracleInputs (ordEquiv pos) k).isLt
                have := C.anchor_le (ordEquiv pos); omega⟩ := by
            intro k
            have h1 := hA_tr ⟨pos.val, by have := pos.isLt; omega⟩
              ⟨k.val, by dsimp only [proto, aliceBits]; simp [pos.isLt, k.isLt]⟩
            rw [h1]
            dsimp only [proto]
            simp only [pos.isLt, ↓reduceDIte]
            exact buildOracleSubCircuit_eval C ordEquiv x ⟨pos.val, by have := pos.isLt; omega⟩
              (C.oracleAnchor (ordEquiv pos)) (C.anchor_le _) _ _ _
              (proto.evalRoundInput ⟨pos.val, by have := pos.isLt; omega⟩ x (proto.transcript x))
              (hrinp_in ⟨pos.val, by have := pos.isLt; omega⟩)
              (fun pos' hlt' out' hlt_ar => by
                rw [hrinp_bob_wire ⟨pos.val, by have := pos.isLt; omega⟩ pos' hlt' out' hlt_ar]
                exact ih pos' (by dsimp at hlt'; omega) out')
          have hB_bit := congrFun hB_pos
            ⟨outIdx.val, by dsimp only [proto, bobBits]; simp [pos.isLt, outIdx.isLt]⟩
          rw [hB_bit]
          dsimp only [proto]
          simp only [pos.isLt, ↓reduceDIte]
          congr 1; congr 1
          funext k
          exact hA_pos k
    dsimp only [AC0pCompressionProtocol.eval, proto]
    have hfinal := hA_tr ⟨r, Nat.lt_succ_self r⟩ ⟨0, by dsimp only [proto, aliceBits]; simp⟩
    rw [hfinal]
    dsimp only [proto]
    have hnr : ¬ (r < r) := lt_irrefl r
    simp only [hnr, ↓reduceDIte]
    exact buildOracleSubCircuit_eval C ordEquiv x ⟨r, Nat.lt_succ_self r⟩ C.numGates (le_refl _)
      (fun oid' _ => (ordEquiv.symm oid').isLt) C.output C.output
      (proto.evalRoundInput ⟨r, Nat.lt_succ_self r⟩ x (proto.transcript x))
      (hrinp_in ⟨r, Nat.lt_succ_self r⟩)
      (fun pos' hlt' out' hlt_ar => by
        rw [hrinp_bob_wire ⟨r, Nat.lt_succ_self r⟩ pos' hlt' out' hlt_ar]
        exact hbob_all r pos' hlt' out')
  exact ⟨proto, rfl, hcost_eq, hdepth_le, hsize_le, harity_le, heval_eq⟩

private theorem cor53_oracle_fanin_of_protocol_lb {p : Nat} (f : ∀ N, Cube N → Bool)
    (d k E : Nat) (hk : 1 ≤ k)
    (hproto : ∃ N₁ : Nat, ∀ N ≥ N₁, ∀ proto : AC0pCompressionProtocol N p,
      proto.maxDepth ≤ d → proto.maxSize ≤ N ^ (k + 1) → proto.maxArity ≤ N ^ (k + 1) →
      (∀ x : Cube N, proto.eval x = f N x) →
      (N : ℝ) / (Real.log (N : ℝ)) ^ E ≤ (proto.cost : ℝ)) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ C : AC0pOracleDagCircuit N p,
      C.subcircuitDepth ≤ d → C.numGates ≤ N ^ k → C.totalOracleFanOut ≤ N ^ k →
      (∀ x : Cube N, C.eval x = f N x) →
      (N : ℝ) / (Real.log (N : ℝ)) ^ (E + 1) ≤ (C.totalOracleFanIn : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := hproto
  obtain ⟨N₂, hN₂⟩ := exists_nat_threshold_polylog_le_sqrt (E + 1) 4 (A := 2) (by norm_num)
  refine ⟨max (max N₁ N₂) 4, fun N hN C hdep hgates hfo hev => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨proto, _, hcost, hpd, hps, hpa, hpev⟩ := os15_prop_5_1_oracle_circuit_to_protocol C
  have hNk_le : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hN_le_Nk : N ≤ N ^ k := by
    simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ N by omega) hk
  have har_le : proto.maxArity ≤ N ^ (k + 1) := by
    calc proto.maxArity ≤ N + C.totalOracleFanOut := hpa
      _ ≤ N ^ k + N ^ k := Nat.add_le_add hN_le_Nk hfo
      _ = 2 * N ^ k := (two_mul _).symm
      _ ≤ N * N ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ (k + 1) := (pow_succ' N k).symm
  have hlb := hN₁ N hN1 proto (hpd.trans hdep) (hps.trans (hgates.trans hNk_le)) har_le
    (fun x => (hpev x).trans (hev x))
  rw [hcost] at hlb
  obtain ⟨_, hlog4, hpoly⟩ := hN₂ N hN2
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hterm_ge2 : (2 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (E + 1) := by
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)
    exact hpoly.trans hsqrt_le
  have hratio : (N : ℝ) / (Real.log (N : ℝ)) ^ (E + 1) * 2 ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ E := by
    rw [pow_succ]
    calc (N : ℝ) / ((Real.log (N : ℝ)) ^ E * Real.log (N : ℝ)) * 2
        = ((N : ℝ) / (Real.log (N : ℝ)) ^ E) * (2 / Real.log (N : ℝ)) := by
            field_simp [ne_of_gt hlog_pos]
      _ ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ E) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hlog_pos]; linarith
      _ = (N : ℝ) / (Real.log (N : ℝ)) ^ E := mul_one _
  push_cast at hlb; linarith

/-- **Headline `Corollary 1.2 / Corollary 5.3` — `Majority_N` `AC⁰_d[p]`-Oracle Circuit Total
Fan-In Lower Bound:**
For **every** prime `p`, every oracle-free subcircuit depth `d : Nat`, and every polynomial size
exponent `k ≥ 1`, there exists `N₀ : Nat` such that for all `N ≥ N₀`, every `AC⁰_d[p]`-oracle DAG
circuit `C : AC0pOracleDagCircuit N p` computing `Majority_N` (`majBool N`) with
`C.subcircuitDepth ≤ d`, `C.numGates ≤ N^k`, and `C.totalOracleFanOut ≤ N^k` must have total
oracle fan-in `(N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1)) ≤ (C.totalOracleFanIn : ℝ)`. -/
theorem os15_corollary_5_3_majority_oracle_fanin_lb {p : Nat} [Fact p.Prime]
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ C : AC0pOracleDagCircuit N p,
      C.subcircuitDepth ≤ d →
      C.numGates ≤ N ^ k →
      C.totalOracleFanOut ≤ N ^ k →
      (∀ x : Cube N, C.eval x = majBool N x) →
      (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1)) ≤
        (C.totalOracleFanIn : ℝ) := by
  simpa [Nat.add_assoc] using cor53_oracle_fanin_of_protocol_lb (p := p) majBool d k
    (2 * d + os15Thm37Const) hk (os15_theorem_3_7_majority_deterministic_lb (p := p) d (k + 1) (by omega))

/-- **`Corollary 5.3` (`MOD_q` Variant) — Coprime `MOD_q` `AC⁰_d[p]`-Oracle Circuit Total Fan-In
Lower Bound:**
For distinct primes `p ≠ q`, depth `d : Nat`, and polynomial size exponent `k ≥ 1`, every
`AC⁰_d[p]`-oracle DAG circuit computing `MOD_q` with `subcircuitDepth ≤ d`, `numGates ≤ n^k`, and
`totalOracleFanOut ≤ n^k` has total oracle fan-in `≥ n / (log n)^(2d + 10)` for all `n ≥ N₀`. -/
theorem os15_corollary_5_3_modQ_oracle_fanin_lb {p q : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ C : AC0pOracleDagCircuit n p,
      C.subcircuitDepth ≤ d →
      C.numGates ≤ n ^ k →
      C.totalOracleFanOut ≤ n ^ k →
      (∀ x : Cube n, C.eval x = modQZeroBool q n x) →
      (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 10) ≤ (C.totalOracleFanIn : ℝ) := by
  simpa [Nat.add_assoc] using cor53_oracle_fanin_of_protocol_lb (p := p) (modQZeroBool q) d k
    (2 * d + 9) hk (os15_theorem_3_7_modQ_deterministic_lb (p := p) hq hne d (k + 1) (by omega))

/-- **Layered Oracle Cut-Width Pigeonhole Corollary (`os15_corollary_5_3_layered_cut_width_lb`):**
Under the hypotheses of `Corollary 5.3` for `Majority_N`, any `AC⁰_d[p]`-oracle circuit with
`1 ≤ C.numOracles` arbitrary oracle gates must contain at least one oracle gate `oid` of fan-in
`≥ N / (C.numOracles * (log N)^(2d + 12))` (ruling out small-cut decompositions of `Majority_N`
into `AC⁰_d[p]` subcircuits glued across narrow oracle interfaces). -/
theorem os15_corollary_5_3_layered_cut_width_lb {p : Nat} [Fact p.Prime]
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ C : AC0pOracleDagCircuit N p,
      1 ≤ C.numOracles →
      C.subcircuitDepth ≤ d →
      C.numGates ≤ N ^ k →
      C.totalOracleFanOut ≤ N ^ k →
      (∀ x : Cube N, C.eval x = majBool N x) →
      ∃ oid : Fin C.numOracles,
        (N : ℝ) / ((C.numOracles : ℝ) * (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1))) ≤
          (C.oracleFanIn oid : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := os15_corollary_5_3_majority_oracle_fanin_lb (p := p) d k hk
  refine ⟨N₀, fun N hN C hor hdep hgates hfo hev => ?_⟩
  have htot := hN₀ N hN C hdep hgates hfo hev
  have hr_pos : (0 : ℝ) < (C.numOracles : ℝ) := by exact_mod_cast hor
  by_contra hnone
  push Not at hnone
  have hsum_lt : (C.totalOracleFanIn : ℝ) <
      (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1)) := by
    have hcast : (C.totalOracleFanIn : ℝ) = ∑ oid : Fin C.numOracles, (C.oracleFanIn oid : ℝ) := by
      dsimp only [AC0pOracleDagCircuit.totalOracleFanIn]; push_cast; rfl
    rw [hcast]
    have hne : (Finset.univ : Finset (Fin C.numOracles)).Nonempty :=
      ⟨⟨0, hor⟩, Finset.mem_univ _⟩
    calc (∑ oid : Fin C.numOracles, (C.oracleFanIn oid : ℝ))
        < ∑ _oid : Fin C.numOracles,
            (N : ℝ) / ((C.numOracles : ℝ) *
              (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1))) :=
          Finset.sum_lt_sum_of_nonempty hne fun oid _ => hnone oid
      _ = (C.numOracles : ℝ) *
            ((N : ℝ) / ((C.numOracles : ℝ) *
              (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1)))) := by simp
      _ = (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + (os15Thm37Const + 1)) := by
          field_simp [ne_of_gt hr_pos]
  linarith

/-! ## Section 2: `Proposition 6.1` — `TC⁰_2` (`MAJ ∘ MAJ`) Compression of `IP_n` & Contrast -/

/-- Predicate stating that a `TC0Circuit` uses only `.const`, `.input`, and unweighted `.maj`
gates (zero `.ltf` gates and zero `.neg` gates). -/
def IsPureMajOnlyTC0 (C : TC0Circuit) : Prop :=
  ∀ g ∈ C.gates, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx) ∨ (∃ srcs, g = .maj srcs)

/-- Every pure majority-only `TC0Circuit` has `maxAbsWeight = 0`. -/
theorem isPureMajOnlyTC0_maxAbsWeight_zero {C : TC0Circuit} (h : IsPureMajOnlyTC0 C) :
    C.maxAbsWeight = 0 := by
  have hgen : ∀ gs : List TC0GateOp,
      (∀ g ∈ gs, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx) ∨ (∃ srcs, g = .maj srcs)) →
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) 0 = 0 := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
      intro hmem
      have hg := hmem g List.mem_cons_self
      have hrest := ih (fun g' hg' => hmem g' (List.mem_cons_of_mem g hg'))
      rcases hg with ⟨b, rfl⟩ | ⟨idx, rfl⟩ | ⟨srcs, rfl⟩ <;>
        simpa [List.foldl_cons] using hrest
  exact hgen C.gates h

/-- Two-party deterministic `TC⁰`-compression protocol on `m`-bit inputs `x : Cube m`, where Alice
computes each message bit via a well-formed `ThresholdAndNaturalProofsFrontier.TC0Circuit` over
inputs and prior transcript bits, while Bob is computationally unbounded. -/
structure TC0CompressionProtocol (m : Nat) where
  -- Number of interaction rounds `r`.
  rounds : Nat
  -- Number of bits sent by Alice in round `i`.
  aliceBits : Fin rounds → Nat
  -- Number of bits sent by Bob in round `i`.
  bobBits : Fin rounds → Nat
  -- Total wire arity fed into Alice's round-`i` `TC⁰` circuits.
  roundArity : Fin rounds → Nat
  -- Raw input/transcript wire mapping for round `i`.
  wireSource : (i : Fin rounds) → Fin (roundArity i) →
    ProtocolWireSource m rounds aliceBits bobBits i
  -- Alice's `TC⁰` circuit computing bit `k < aliceBits i` in round `i`.
  aliceCircuits : (i : Fin rounds) → Fin (aliceBits i) → TC0Circuit
  -- Every Alice circuit is well-formed.
  alice_wf : ∀ (i : Fin rounds) (k : Fin (aliceBits i)), (aliceCircuits i k).WellFormed
  -- Every Alice circuit has `varCount = roundArity i`.
  alice_varCount : ∀ (i : Fin rounds) (k : Fin (aliceBits i)),
    (aliceCircuits i k).varCount = roundArity i
  -- Bob's computationally unbounded reply strategy after round `i` (reading `w^{(A, j)}` for `j ≤ i`).
  bobStrategy : (i : Fin rounds) →
    ((j : Fin rounds) → j.val ≤ i.val → Cube (aliceBits j)) → Cube (bobBits i)
  -- Acceptance predicate on full transcripts.
  accept : (∀ i : Fin rounds, Cube (aliceBits i) × Cube (bobBits i)) → Bool

/-- Type of full transcripts `(w^{(A, i)}, w^{(B, i)})_{i < r}` of a `TC0CompressionProtocol`. -/
abbrev TC0CompressionProtocol.Transcript {m : Nat} (proto : TC0CompressionProtocol m) :=
  ∀ i : Fin proto.rounds, Cube (proto.aliceBits i) × Cube (proto.bobBits i)

/-- Communication cost of a `TC0CompressionProtocol`: total bits sent by Alice. -/
def TC0CompressionProtocol.cost {m : Nat} (proto : TC0CompressionProtocol m) : Nat :=
  ∑ i : Fin proto.rounds, proto.aliceBits i

/-- Maximum threshold depth across all Alice circuits of `proto`. -/
def TC0CompressionProtocol.maxDepth {m : Nat} (proto : TC0CompressionProtocol m) : Nat :=
  Finset.univ.sup (fun i : Fin proto.rounds =>
    Finset.univ.sup (fun k : Fin (proto.aliceBits i) => (proto.aliceCircuits i k).depth))

/-- Maximum gate count across all Alice circuits of `proto`. -/
def TC0CompressionProtocol.maxGates {m : Nat} (proto : TC0CompressionProtocol m) : Nat :=
  Finset.univ.sup (fun i : Fin proto.rounds =>
    Finset.univ.sup (fun k : Fin (proto.aliceBits i) => (proto.aliceCircuits i k).gates.length))

/-- Predicate stating that every Alice circuit in `proto` is a pure majority-only `TC⁰` circuit. -/
def IsPureMajOnlyProtocol {m : Nat} (proto : TC0CompressionProtocol m) : Prop :=
  ∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
    IsPureMajOnlyTC0 (proto.aliceCircuits i k)

/-- Round-`i` input word (`List Bool` of length `proto.roundArity i`) fed to Alice's `TC0Circuit`s. -/
def TC0CompressionProtocol.evalRoundWord {m : Nat} (proto : TC0CompressionProtocol m)
    (i : Fin proto.rounds) (x : Cube m) (w : proto.Transcript) : Word :=
  List.ofFn (fun u : Fin (proto.roundArity i) =>
    match proto.wireSource i u with
    | .inputBit idx => x idx
    | .prevAlice j _ k => (w j).1 k
    | .prevBob j _ k => (w j).2 k)

/-- Alice-consistency predicate for `TC0CompressionProtocol`. -/
def TC0CompressionProtocol.IsAliceConsistent {m : Nat} (proto : TC0CompressionProtocol m)
    (x : Cube m) (w : proto.Transcript) : Prop :=
  ∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
    (w i).1 k = (proto.aliceCircuits i k).eval (proto.evalRoundWord i x w)

/-- Bob-consistency predicate for `TC0CompressionProtocol`. -/
def TC0CompressionProtocol.IsBobConsistent {m : Nat} (proto : TC0CompressionProtocol m)
    (w : proto.Transcript) : Prop :=
  ∀ i : Fin proto.rounds, (w i).2 = proto.bobStrategy i (fun j _ => (w j).1)

/-- Prefix execution building rounds `0 .. t - 1` of `proto` on input `x : Cube m`. -/
def TC0CompressionProtocol.runPrefix {m : Nat} (proto : TC0CompressionProtocol m)
    (x : Cube m) : (t : Nat) → (ht : t ≤ proto.rounds) →
      (∀ j : Fin t, Cube (proto.aliceBits ⟨j.val, by omega⟩) ×
        Cube (proto.bobBits ⟨j.val, by omega⟩))
  | 0, _ => fun j => Fin.elim0 j
  | t + 1, ht =>
      let prev := proto.runPrefix x t (Nat.le_of_succ_le ht)
      let i_cur : Fin proto.rounds := ⟨t, ht⟩
      let dummy : proto.Transcript := fun j =>
        if h : j.val < t then prev ⟨j.val, h⟩ else (fun _ => false, fun _ => false)
      let a_cur : Cube (proto.aliceBits i_cur) :=
        fun k => (proto.aliceCircuits i_cur k).eval (proto.evalRoundWord i_cur x dummy)
      let b_cur : Cube (proto.bobBits i_cur) :=
        proto.bobStrategy i_cur (fun j hj =>
          if hlt : j.val < t then (prev ⟨j.val, hlt⟩).1
          else
            have heq : j = i_cur := Fin.ext (by dsimp [i_cur] at hj ⊢; omega)
            heq ▸ a_cur)
      fun j =>
        if hlt : j.val < t then prev ⟨j.val, hlt⟩
        else
          have heq : (⟨j.val, by omega⟩ : Fin proto.rounds) = i_cur :=
            Fin.ext (by dsimp [i_cur]; omega)
          (heq.symm ▸ a_cur, heq.symm ▸ b_cur)

/-- Full execution transcript of `proto` on input `x : Cube m`. -/
def TC0CompressionProtocol.transcript {m : Nat} (proto : TC0CompressionProtocol m)
    (x : Cube m) : proto.Transcript :=
  fun i => proto.runPrefix x proto.rounds (le_refl _) i

/-- Boolean function computed by a `TC0CompressionProtocol`. -/
def TC0CompressionProtocol.eval {m : Nat} (proto : TC0CompressionProtocol m)
    (x : Cube m) : Bool :=
  proto.accept (proto.transcript x)

private theorem tc0EvalRoundWord_congr {m : Nat} (proto : TC0CompressionProtocol m)
    (i : Fin proto.rounds) (x : Cube m) (w₁ w₂ : proto.Transcript)
    (h : ∀ j : Fin proto.rounds, j.val < i.val → w₁ j = w₂ j) :
    proto.evalRoundWord i x w₁ = proto.evalRoundWord i x w₂ := by
  dsimp only [TC0CompressionProtocol.evalRoundWord]
  congr 1; funext u
  cases proto.wireSource i u with
  | inputBit _ => rfl
  | prevAlice j hj k => dsimp only; rw [h j hj]
  | prevBob j hj k => dsimp only; rw [h j hj]

private theorem tc0RunPrefix_extend {m : Nat} (proto : TC0CompressionProtocol m) (x : Cube m)
    (t₁ t₂ : Nat) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ proto.rounds) (j : Fin t₁) :
    proto.runPrefix x t₂ h2 ⟨j.val, by omega⟩ = proto.runPrefix x t₁ (by omega) j := by
  induction t₂ with
  | zero => have := j.isLt; omega
  | succ t ih =>
    by_cases hle : t₁ ≤ t
    · dsimp only [TC0CompressionProtocol.runPrefix]
      have hj : j.val < t := by have := j.isLt; omega
      simp only [hj, ↓reduceDIte]
      exact ih hle (Nat.le_of_succ_le h2)
    · have heq : t₁ = t + 1 := by omega
      subst heq; rfl

/-- `proto.transcript x` is the unique Alice- and Bob-consistent transcript on input `x`. -/
theorem TC0CompressionProtocol.transcript_consistent_unique {m : Nat}
    (proto : TC0CompressionProtocol m) (x : Cube m) :
    proto.IsAliceConsistent x (proto.transcript x) ∧
    proto.IsBobConsistent (proto.transcript x) ∧
    (∀ w : proto.Transcript,
      proto.IsAliceConsistent x w → proto.IsBobConsistent w → w = proto.transcript x) := by
  have hcongr_cur : ∀ i : Fin proto.rounds,
      proto.evalRoundWord i x (fun j => if h : j.val < i.val then
          proto.runPrefix x i.val (Nat.le_of_lt i.isLt) ⟨j.val, h⟩
        else (fun _ => false, fun _ => false)) =
      proto.evalRoundWord i x (proto.transcript x) := fun i => by
    apply tc0EvalRoundWord_congr; intro j hj; simp only [hj, ↓reduceDIte]
    exact (tc0RunPrefix_extend proto x i.val proto.rounds (Nat.le_of_lt i.isLt) (le_refl _)
      ⟨j.val, hj⟩).symm
  have hcur_eq : ∀ i : Fin proto.rounds,
      proto.transcript x i = proto.runPrefix x (i.val + 1) i.isLt ⟨i.val, Nat.lt_succ_self i.val⟩ :=
    fun i => tc0RunPrefix_extend proto x (i.val + 1) proto.rounds i.isLt (le_refl _)
      ⟨i.val, Nat.lt_succ_self i.val⟩
  have hA : proto.IsAliceConsistent x (proto.transcript x) := fun i k => by
    rw [hcur_eq i]; dsimp only [TC0CompressionProtocol.runPrefix]
    simp only [lt_irrefl i.val, ↓reduceDIte]
    exact congrArg (proto.aliceCircuits i k).eval (hcongr_cur i)
  have hB : proto.IsBobConsistent (proto.transcript x) := fun i => by
    rw [hcur_eq i]; dsimp only [TC0CompressionProtocol.runPrefix]
    simp only [lt_irrefl i.val, ↓reduceDIte]
    congr 1; funext j hj
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceDIte]
      exact congrArg Prod.fst (tc0RunPrefix_extend proto x i.val proto.rounds (Nat.le_of_lt i.isLt)
        (le_refl _) ⟨j.val, hlt⟩).symm
    · simp only [hlt, ↓reduceDIte]
      have hji : j = i := Fin.ext (by omega); subst hji; funext k
      rw [hA j k]; exact congrArg (proto.aliceCircuits j k).eval (hcongr_cur j)
  refine ⟨hA, hB, fun w hwA hwB => funext fun i => ?_⟩
  suffices ∀ (k : Nat) (j : Fin proto.rounds), j.val = k → w j = proto.transcript x j from
    this i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk
    have hprev : ∀ l : Fin proto.rounds, l.val < j.val → w l = proto.transcript x l :=
      fun l hl => ih l.val (by omega) l rfl
    have hA_eq : (w j).1 = (proto.transcript x j).1 := funext fun b => by
      rw [hwA j b, hA j b, tc0EvalRoundWord_congr proto j x w (proto.transcript x) hprev]
    have hB_eq : (w j).2 = (proto.transcript x j).2 := by
      rw [hwB j, hB j]; congr 1; funext l hl
      by_cases hlt : l.val < j.val
      · exact congrArg Prod.fst (hprev l hlt)
      · have hlj : l = j := Fin.ext (by omega); subst hlj; exact hA_eq
    exact Prod.ext hA_eq hB_eq

/-- Layer-1 `3`-input majority conjunction gate `[x_i, y_i, false]`, computing `x_i ∧ y_i`. -/
def ipMajAndGate (n i : Nat) : TC0GateOp :=
  .maj [i, n + i, 3 * n]

/-- Top Layer-2 `(2n + 1)`-input majority comparator wire list: `n` conjunction wires
`3n + 2 .. 4n + 1`, `n` Bob padding wires `2n .. 3n - 1`, and constant-`true` tie-breaker `3n + 1`. -/
def ipMajTopSrcs (n : Nat) : List Nat :=
  (List.range n).map (fun i => 3 * n + 2 + i) ++
    (List.range n).map (fun j => 2 * n + j) ++ [3 * n + 1]

/-- Unified `(n + 3)`-gate `MAJ ∘ MAJ` suffix appended after any `3n`-wire depth-`0` prefix holding
`(x_0..x_{n-1}, y_0..y_{n-1}, v_0..v_{n-1})`. -/
def ipMajCompMajSuffix (n : Nat) : List TC0GateOp :=
  [.const false, .const true] ++ (List.range n).map (ipMajAndGate n) ++ [.maj (ipMajTopSrcs n)]

/-- Round-`0` pure `MAJ ∘ MAJ` circuit (`varCount = 2n`, `4n + 3` gates, depth `≤ 2`, zero weights)
computing `[∑_{i < n} (x_i ∧ y_i) ≥ m₀]` with hardcoded initial padding `unaryPadVec n m₀`. -/
def ipWeightCompareRound0Circuit (n m₀ : Nat) : TC0Circuit where
  varCount := 2 * n
  gates := (List.range (2 * n)).map .input ++
    (List.finRange n).map (fun j => .const (unaryPadVec n m₀ j)) ++ ipMajCompMajSuffix n
  output := 4 * n + 2

/-- Round-`t ≥ 1` pure `MAJ ∘ MAJ` circuit (`varCount = 3n`, `4n + 3` gates, depth `≤ 2`, zero
weights) computing `[∑_{i < n} (x_i ∧ y_i) ≥ m]` from `(x, y)` and Bob's `n`-bit padding `v`. -/
def ipWeightCompareRoundPosCircuit (n : Nat) : TC0Circuit where
  varCount := 3 * n
  gates := (List.range (3 * n)).map .input ++ ipMajCompMajSuffix n
  output := 4 * n + 2

private theorem tc0Depths_const_or_input_zero (gs : List TC0GateOp)
    (h : ∀ g ∈ gs, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx)) :
    tc0Depths gs = List.replicate gs.length 0 := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs' g ih =>
    have h' := ih (fun g' hg' => h g' (List.mem_append_left _ hg'))
    have hg := h g (List.mem_append_right _ List.mem_cons_self)
    rw [tc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change tc0Depths gs' ++ [tc0GateDepth (tc0Depths gs') g] = _
    rw [h', List.length_append, List.length_singleton, List.replicate_succ']
    rcases hg with ⟨b, rfl⟩ | ⟨idx, rfl⟩ <;> rfl

private theorem foldl_max_le_bound {α : Type} (l : List α) (f : α → Nat) (init B : Nat)
    (hi : init ≤ B) (hl : ∀ a ∈ l, f a ≤ B) :
    l.foldl (fun acc a => max acc (f a)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
      (fun b hb => hl b (List.mem_cons_of_mem a hb))

private theorem tc0Depths_maj_layer_one (N : Nat) (gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs, g = .maj srcs ∧ ∀ s ∈ srcs, s < N) :
    ∀ pre : List TC0GateOp, tc0Depths pre = List.replicate N 0 →
      tc0Depths (pre ++ gs) = List.replicate N 0 ++ List.replicate gs.length 1 := by
  intro pre hpre
  induction gs using List.reverseRecOn with
  | nil => simp [hpre]
  | append_singleton gs' g ih =>
    have ih' := ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    obtain ⟨srcs, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, tc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change tc0Depths (pre ++ gs') ++ [tc0GateDepth (tc0Depths (pre ++ gs')) (.maj srcs)] = _
    rw [ih', List.length_append, List.length_singleton, List.replicate_succ', ← List.append_assoc]
    congr 2
    have hfold : srcs.foldl
        (fun acc s => max acc ((List.replicate N 0 ++ List.replicate gs'.length 1).getD s 0)) 0 ≤
        0 :=
      foldl_max_le_bound srcs _ 0 0 (le_refl 0) fun s hs => by
        have hsN := hsrcs s hs
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_replicate]; exact hsN)]
        simp [hsN]
    change 1 + srcs.foldl _ 0 = 1
    omega

private theorem lookup_append_left_lt (xs ys : List Bool) {k : Nat} (hk : k < xs.length) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup xs k := by
  simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem lookup_append_right_ge (xs ys : List Bool) {k : Nat} (hk : xs.length ≤ k) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup ys (k - xs.length) := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right hk]

private theorem range_filter_eq_hammingWeight {n : Nat} (f : Cube n) :
    ((List.range n).filter (fun i => if h : i < n then f ⟨i, h⟩ else false)).length =
      hammingWeight f := by
  have hnodup : ((List.range n).filter (fun i => if h : i < n then f ⟨i, h⟩ else false)).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold hammingWeight
  refine Finset.card_bij (fun i hi => ⟨i, by
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; exact hi.1⟩) ?_ ?_ ?_
  · intro i hi
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [hi.1] using hi.2
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u.val, ?_, Fin.eta u u.isLt⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨u.isLt, by simp [u.isLt, hu]⟩

private theorem ipMajCompMaj_core_spec {n varCount : Nat} (pref : List TC0GateOp)
    (w : Word) (x y v : Cube n)
    (hlen : pref.length = 3 * n)
    (hval : ∀ i : Fin pref.length, (pref[i.val]).valid varCount i.val = true)
    (hpure : ∀ g ∈ pref, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx))
    (hev_len : (tc0EvalGates w pref []).length = 3 * n)
    (hev_x : ∀ i : Fin n, OracleCircuit.lookup (tc0EvalGates w pref []) i.val = x i)
    (hev_y : ∀ i : Fin n, OracleCircuit.lookup (tc0EvalGates w pref []) (n + i.val) = y i)
    (hev_v : ∀ j : Fin n, OracleCircuit.lookup (tc0EvalGates w pref []) (2 * n + j.val) = v j) :
    let C : TC0Circuit := ⟨varCount, pref ++ ipMajCompMajSuffix n, 4 * n + 2⟩
    C.WellFormed ∧ IsPureMajOnlyTC0 C ∧ C.depth ≤ 2 ∧ C.gates.length = 4 * n + 3 ∧
      C.maxAbsWeight = 0 ∧
      C.eval w = decide (2 * n + 2 ≤ 2 * (hammingWeight (fun i => x i && y i) +
        hammingWeight v + 1)) := by
  intro C
  have hsuf_len : (ipMajCompMajSuffix n).length = n + 3 := by
    simp [ipMajCompMajSuffix]
  have hC_len : C.gates.length = 4 * n + 3 := by
    dsimp only [C]; rw [List.length_append, hlen, hsuf_len]; omega
  have hC_pure : IsPureMajOnlyTC0 C := by
    intro g hg; dsimp only [C] at hg
    rcases List.mem_append.mp hg with hp | hs
    · rcases hpure g hp with ⟨b, rfl⟩ | ⟨idx, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
      · exact Or.inr (Or.inl ⟨idx, rfl⟩)
    · dsimp only [ipMajCompMajSuffix] at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
      rcases hs with ((rfl | rfl) | ⟨i, _, rfl⟩) | rfl
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inl ⟨true, rfl⟩
      · exact Or.inr (Or.inr ⟨[i, n + i, 3 * n], rfl⟩)
      · exact Or.inr (Or.inr ⟨ipMajTopSrcs n, rfl⟩)
  have hC_wf : C.WellFormed := by
    refine ⟨by change 4 * n + 2 < C.gates.length; omega, fun ⟨i, hi⟩ => ?_⟩
    dsimp only [C] at hi ⊢
    by_cases h1 : i < 3 * n
    · have hi' : i < pref.length := by omega
      rw [List.getElem_append_left hi']
      exact hval ⟨i, hi'⟩
    · have hge : pref.length ≤ i := by omega
      rw [List.getElem_append_right hge]
      have hsub_lt : i - pref.length < (ipMajCompMajSuffix n).length := by
        rw [List.length_append] at hi; omega
      by_cases h2 : i < 3 * n + 2
      · have hidx : i - pref.length = 0 ∨ i - pref.length = 1 := by omega
        rcases hidx with h0 | h0 <;>
          simp [ipMajCompMajSuffix, h0, TC0GateOp.valid]
      · by_cases h3 : i < 4 * n + 2
        · have hlt1 : i - pref.length < ([TC0GateOp.const false, .const true] ++
              (List.range n).map (ipMajAndGate n)).length := by simp; omega
          have hge1 : ([TC0GateOp.const false, .const true] : List TC0GateOp).length ≤
              i - pref.length := by simp; omega
          simp only [ipMajCompMajSuffix]
          rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
          simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_range,
            ipMajAndGate, TC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, decide_eq_true_eq]
          omega
        · have hge2 : ([TC0GateOp.const false, .const true] ++
              (List.range n).map (ipMajAndGate n)).length ≤ i - pref.length := by simp; omega
          have h0 : i - pref.length - ([TC0GateOp.const false, .const true] ++
              (List.range n).map (ipMajAndGate n)).length = 0 := by simp; omega
          simp only [ipMajCompMajSuffix]
          rw [List.getElem_append_right hge2]
          simp only [h0, List.getElem_cons_zero, TC0GateOp.valid, List.all_eq_true,
            decide_eq_true_eq, ipMajTopSrcs, List.mem_append, List.mem_map, List.mem_range,
            List.mem_singleton]
          intro s hs
          rcases hs with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | rfl <;> omega
  have hC_depth : C.depth ≤ 2 := by
    let p2 := pref ++ [TC0GateOp.const false, .const true]
    have hp2_ds : tc0Depths p2 = List.replicate (3 * n + 2) 0 := by
      have hp2_len : p2.length = 3 * n + 2 := by simp [p2, hlen]
      rw [← hp2_len]
      apply tc0Depths_const_or_input_zero
      intro g hg; rcases List.mem_append.mp hg with hp | hc
      · exact hpure g hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
    let ands := (List.range n).map (ipMajAndGate n)
    have hands_ds : tc0Depths (p2 ++ ands) = List.replicate (3 * n + 2) 0 ++ List.replicate n 1 := by
      have hlen_a : ands.length = n := by simp [ands]
      simpa [hlen_a] using tc0Depths_maj_layer_one (3 * n + 2) ands (fun g hg => by
        rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
        have hi_n := List.mem_range.mp hi
        refine ⟨[i, n + i, 3 * n], rfl, fun s hs => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> omega) p2 hp2_ds
    have hpre_le1 : ∀ d ∈ tc0Depths (p2 ++ ands), d ≤ 1 := by
      intro d hd; rw [hands_ds] at hd
      rcases List.mem_append.mp hd with h0 | h1
      · rw [List.eq_of_mem_replicate h0]; exact Nat.zero_le 1
      · rw [List.eq_of_mem_replicate h1]
    have hC_eq : C.gates = (p2 ++ ands) ++ [TC0GateOp.maj (ipMajTopSrcs n)] := by
      dsimp only [C, p2, ands, ipMajCompMajSuffix]; simp [List.append_assoc]
    dsimp only [TC0Circuit.depth]
    rw [hC_eq, tc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (tc0Depths (p2 ++ ands) ++
      [tc0GateDepth (tc0Depths (p2 ++ ands)) (.maj (ipMajTopSrcs n))]).foldl max 0 ≤ 2
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : (tc0Depths (p2 ++ ands)).foldl max 0 ≤ 1 :=
      foldl_max_le_bound _ id 0 1 (Nat.zero_le 1) hpre_le1
    have h2 : tc0GateDepth (tc0Depths (p2 ++ ands)) (.maj (ipMajTopSrcs n)) ≤ 2 := by
      change 1 + (ipMajTopSrcs n).foldl
        (fun acc s => max acc ((tc0Depths (p2 ++ ands)).getD s 0)) 0 ≤ 2
      have hfold : (ipMajTopSrcs n).foldl
          (fun acc s => max acc ((tc0Depths (p2 ++ ands)).getD s 0)) 0 ≤ 1 :=
        foldl_max_le_bound _ _ 0 1 (Nat.zero_le 1) fun s _ => by
          rw [List.getD_eq_getElem?_getD]
          by_cases hlt : s < (tc0Depths (p2 ++ ands)).length
          · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hpre_le1 _ (List.getElem_mem hlt)
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]; omega
      omega
    exact Nat.max_le.mpr ⟨by omega, h2⟩
  have hC_eval : C.eval w =
      decide (2 * n + 2 ≤ 2 * (hammingWeight (fun i => x i && y i) + hammingWeight v + 1)) := by
    let vals0 := tc0EvalGates w pref []
    let vals1 := vals0 ++ [false, true]
    have hvals1_len : vals1.length = 3 * n + 2 := by simp [vals1, vals0, hev_len]
    have hand_eval : ∀ k ≤ n,
        tc0EvalGates w ((List.range k).map (ipMajAndGate n)) vals1 =
          vals1 ++ (List.range k).map (fun i =>
            if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false) := by
      intro k hk; induction k with
      | zero => simp [tc0EvalGates]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        dsimp only [tc0EvalGates]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change tc0EvalGates w ((List.range k).map (ipMajAndGate n)) vals1 ++
          [(ipMajAndGate n k).eval w (tc0EvalGates w ((List.range k).map (ipMajAndGate n)) vals1)] = _
        rw [ih (Nat.le_of_lt hk), List.map_append, List.map_cons, List.map_nil,
          ← List.append_assoc]
        congr 1; congr 1
        have hkn : k < n := hk
        have hv0_len : vals0.length = 3 * n := hev_len
        have hlk1 : OracleCircuit.lookup (vals1 ++ (List.range k).map (fun i =>
            if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false)) k = x ⟨k, hkn⟩ := by
          rw [lookup_append_left_lt _ _ (by rw [hvals1_len]; omega),
            lookup_append_left_lt vals0 [false, true] (by rw [hv0_len]; omega)]
          exact hev_x ⟨k, hkn⟩
        have hlk2 : OracleCircuit.lookup (vals1 ++ (List.range k).map (fun i =>
            if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false)) (n + k) = y ⟨k, hkn⟩ := by
          rw [lookup_append_left_lt _ _ (by rw [hvals1_len]; omega),
            lookup_append_left_lt vals0 [false, true] (by rw [hv0_len]; omega)]
          exact hev_y ⟨k, hkn⟩
        have hlk3 : OracleCircuit.lookup (vals1 ++ (List.range k).map (fun i =>
            if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false)) (3 * n) = false := by
          rw [lookup_append_left_lt _ _ (by rw [hvals1_len]; omega),
            lookup_append_right_ge vals0 [false, true] (by rw [hv0_len]), hv0_len, Nat.sub_self]
          rfl
        have h3 : (ipMajAndGate n k).eval w (vals1 ++ (List.range k).map (fun i =>
            if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false)) = (x ⟨k, hkn⟩ && y ⟨k, hkn⟩) := by
          dsimp only [ipMajAndGate, TC0GateOp.eval]
          simp only [List.length_cons, List.length_nil, List.filter_cons, List.filter_nil,
            hlk1, hlk2, hlk3]
          cases x ⟨k, hkn⟩ <;> cases y ⟨k, hkn⟩ <;> rfl
        simp [hkn, h3]
    let andVals := (List.range n).map (fun i => if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false)
    let vals2 := vals1 ++ andVals
    have hvals2_len : vals2.length = 4 * n + 2 := by
      simp [vals2, hvals1_len, andVals]; omega
    have hfull_eval : tc0EvalGates w C.gates [] =
        vals2 ++ [(TC0GateOp.maj (ipMajTopSrcs n)).eval w vals2] := by
      have hC_split : C.gates =
          ((pref ++ [TC0GateOp.const false, .const true]) ++
            (List.range n).map (ipMajAndGate n)) ++ [TC0GateOp.maj (ipMajTopSrcs n)] := by
        dsimp only [C, ipMajCompMajSuffix]; simp [List.append_assoc]
      rw [hC_split]
      dsimp only [tc0EvalGates]
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
      have hv1 : [TC0GateOp.const false, .const true].foldl
          (fun acc g => acc ++ [g.eval w acc]) vals0 = vals1 := by
        simp [vals1, TC0GateOp.eval]
      change ([TC0GateOp.maj (ipMajTopSrcs n)].foldl (fun acc g => acc ++ [g.eval w acc])
        (tc0EvalGates w ((List.range n).map (ipMajAndGate n))
          ([TC0GateOp.const false, .const true].foldl (fun acc g => acc ++ [g.eval w acc]) vals0))) = _
      rw [hv1, hand_eval n (le_refl n)]
      rfl
    dsimp only [TC0Circuit.eval]
    rw [hfull_eval]
    change OracleCircuit.lookup (vals2 ++ [(TC0GateOp.maj (ipMajTopSrcs n)).eval w vals2])
      (4 * n + 2) = _
    rw [lookup_append_right_ge vals2 _ (by rw [hvals2_len]), hvals2_len, Nat.sub_self]
    change (TC0GateOp.maj (ipMajTopSrcs n)).eval w vals2 = _
    dsimp only [TC0GateOp.eval]
    have htop_len : (ipMajTopSrcs n).length = 2 * n + 1 := by
      simp [ipMajTopSrcs]; omega
    have htop_filt : ((ipMajTopSrcs n).filter (OracleCircuit.lookup vals2)).length =
        hammingWeight (fun i => x i && y i) + hammingWeight v + 1 := by
      dsimp only [ipMajTopSrcs]
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
        List.filter_map, List.length_map, List.filter_map, List.length_map]
      have hf1 : ((List.range n).filter (OracleCircuit.lookup vals2 ∘ fun i => 3 * n + 2 + i)) =
          (List.range n).filter (fun i => if h : i < n then x ⟨i, h⟩ && y ⟨i, h⟩ else false) := by
        apply List.filter_congr; intro i hi
        have hin := List.mem_range.mp hi
        dsimp only [Function.comp_def, vals2]
        rw [lookup_append_right_ge vals1 andVals (by rw [hvals1_len]; omega), hvals1_len,
          Nat.add_sub_cancel_left]
        simp [OracleCircuit.lookup, andVals, hin]
      have hf2 : ((List.range n).filter (OracleCircuit.lookup vals2 ∘ fun j => 2 * n + j)) =
          (List.range n).filter (fun j => if h : j < n then v ⟨j, h⟩ else false) := by
        apply List.filter_congr; intro j hj
        have hjn := List.mem_range.mp hj
        dsimp only [Function.comp_def, vals2]
        rw [lookup_append_left_lt vals1 andVals (by rw [hvals1_len]; omega),
          lookup_append_left_lt vals0 [false, true] (by rw [hev_len]; omega)]
        simpa [hjn] using hev_v ⟨j, hjn⟩
      have hf3 : ([3 * n + 1].filter (OracleCircuit.lookup vals2)).length = 1 := by
        have htr : OracleCircuit.lookup vals2 (3 * n + 1) = true := by
          dsimp only [vals2]
          rw [lookup_append_left_lt vals1 andVals (by rw [hvals1_len]; omega),
            lookup_append_right_ge vals0 [false, true] (by rw [hev_len]; omega), hev_len]
          have hsub : 3 * n + 1 - 3 * n = 1 := by omega
          rw [hsub]; rfl
        simp [htr]
      rw [hf1, hf2, hf3, range_filter_eq_hammingWeight (fun i => x i && y i),
        range_filter_eq_hammingWeight v]
    rw [htop_len, htop_filt]
  exact ⟨hC_wf, hC_pure, hC_depth, hC_len, isPureMajOnlyTC0_maxAbsWeight_zero hC_pure, hC_eval⟩

private theorem tc0EvalGates_range_inputs (w : Word) (k : Nat) :
    tc0EvalGates w ((List.range k).map TC0GateOp.input) [] =
      (List.range k).map (OracleCircuit.lookup w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    dsimp only [tc0EvalGates]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change tc0EvalGates w ((List.range k).map TC0GateOp.input) [] ++ _ = _
    rw [ih, List.map_append, List.map_cons, List.map_nil]
    rfl

private theorem tc0EvalGates_consts (w : Word) (bs : List Bool) (prev : List Bool) :
    tc0EvalGates w (bs.map TC0GateOp.const) prev = prev ++ bs := by
  induction bs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons b rest ih =>
    simp only [List.map_cons, tc0EvalGates, List.foldl_cons]
    change tc0EvalGates w (rest.map TC0GateOp.const) (prev ++ [b]) = prev ++ b :: rest
    rw [ih (prev ++ [b]), List.append_assoc]; rfl

/-- Specification of `ipWeightCompareRound0Circuit n m₀`: well-formed, pure majority-only, depth
`≤ 2`, `4n + 3` gates, `maxAbsWeight = 0`, and evaluates to `decide (m₀ ≤ |x ∧ y|_1)` whenever
`m₀ ≤ n`. -/
theorem ipWeightCompareRound0Circuit_spec {n m₀ : Nat} (hm₀ : m₀ ≤ n) :
    let C := ipWeightCompareRound0Circuit n m₀
    C.WellFormed ∧ IsPureMajOnlyTC0 C ∧ C.depth ≤ 2 ∧ C.gates.length = 4 * n + 3 ∧
      C.maxAbsWeight = 0 ∧
      (∀ z : Cube (2 * n), C.eval (List.ofFn z) =
        decide (m₀ ≤ hammingWeight (fun i : Fin n => splitLeft z i && splitRight z i))) := by
  let pref := (List.range (2 * n)).map TC0GateOp.input ++
    (List.finRange n).map (fun j => TC0GateOp.const (unaryPadVec n m₀ j))
  have hlen : pref.length = 3 * n := by simp [pref]; omega
  have hval : ∀ i : Fin pref.length, (pref[i.val]).valid (2 * n) i.val = true := by
    intro ⟨i, hi⟩
    by_cases h1 : i < 2 * n
    · have h1' : i < ((List.range (2 * n)).map TC0GateOp.input).length := by simp; omega
      dsimp only [pref]; rw [List.getElem_append_left h1']
      simp [TC0GateOp.valid, h1]
    · have hge : ((List.range (2 * n)).map TC0GateOp.input).length ≤ i := by simp; omega
      dsimp only [pref]; rw [List.getElem_append_right hge]
      simp [TC0GateOp.valid]
  have hpure : ∀ g ∈ pref, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx) := by
    intro g hg; rcases List.mem_append.mp hg with hi | hc
    · rcases List.mem_map.mp hi with ⟨idx, _, rfl⟩; exact Or.inr ⟨idx, rfl⟩
    · rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; exact Or.inl ⟨unaryPadVec n m₀ j, rfl⟩
  have hspec_z : ∀ z : Cube (2 * n),
      let C := ipWeightCompareRound0Circuit n m₀
      C.WellFormed ∧ IsPureMajOnlyTC0 C ∧ C.depth ≤ 2 ∧ C.gates.length = 4 * n + 3 ∧
        C.maxAbsWeight = 0 ∧
        C.eval (List.ofFn z) =
          decide (m₀ ≤ hammingWeight (fun i : Fin n => splitLeft z i && splitRight z i)) := by
    intro z
    have hev_pref : tc0EvalGates (List.ofFn z) pref [] =
        (List.range (2 * n)).map (OracleCircuit.lookup (List.ofFn z)) ++
          (List.finRange n).map (unaryPadVec n m₀) := by
      dsimp only [pref, tc0EvalGates]; rw [List.foldl_append]
      change tc0EvalGates (List.ofFn z)
        ((List.finRange n).map (fun j => TC0GateOp.const (unaryPadVec n m₀ j)))
        (tc0EvalGates (List.ofFn z) ((List.range (2 * n)).map TC0GateOp.input) []) = _
      rw [tc0EvalGates_range_inputs]
      have hmap : (List.finRange n).map (fun j => TC0GateOp.const (unaryPadVec n m₀ j)) =
          ((List.finRange n).map (unaryPadVec n m₀)).map TC0GateOp.const := by simp [List.map_map]
      rw [hmap]
      exact tc0EvalGates_consts (List.ofFn z) ((List.finRange n).map (unaryPadVec n m₀)) _
    have hcore := ipMajCompMaj_core_spec (n := n) (varCount := 2 * n) pref (List.ofFn z)
      (splitLeft z) (splitRight z) (unaryPadVec n m₀) hlen hval hpure
      (by rw [hev_pref]; simp; omega)
      (fun i => by
        rw [hev_pref, lookup_append_left_lt _ _ (by simp; omega)]
        simp [OracleCircuit.lookup, splitLeft, show i.val < 2 * n by omega])
      (fun i => by
        rw [hev_pref, lookup_append_left_lt _ _ (by simp; omega)]
        simp [OracleCircuit.lookup, splitRight, show n + i.val < 2 * n by omega])
      (fun j => by
        rw [hev_pref, lookup_append_right_ge _ _ (by simp)]
        simp [OracleCircuit.lookup, j.isLt])
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, ?_⟩
    exact hcore.2.2.2.2.2.trans (by
      rw [hammingWeight_unaryPadVec hm₀]; apply decide_eq_decide.mpr; omega)
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hspec_z (fun _ => false)
  exact ⟨h1, h2, h3, h4, h5, fun z => (hspec_z z).2.2.2.2.2⟩

/-- Specification of `ipWeightCompareRoundPosCircuit n`: well-formed, pure majority-only, depth
`≤ 2`, `4n + 3` gates, `maxAbsWeight = 0`, and evaluates to `decide (m ≤ |x ∧ y|_1)` whenever Bob
supplies `v = unaryPadVec n m` (`m ≤ n`). -/
theorem ipWeightCompareRoundPosCircuit_spec (n : Nat) :
    let C := ipWeightCompareRoundPosCircuit n
    C.WellFormed ∧ IsPureMajOnlyTC0 C ∧ C.depth ≤ 2 ∧ C.gates.length = 4 * n + 3 ∧
      C.maxAbsWeight = 0 ∧
      (∀ (z : Cube (2 * n)) (m : Nat), m ≤ n →
        C.eval (List.ofFn (fun u : Fin (3 * n) =>
          if hu : u.val < 2 * n then z ⟨u.val, hu⟩
          else unaryPadVec n m ⟨u.val - 2 * n, by omega⟩)) =
        decide (m ≤ hammingWeight (fun i : Fin n => splitLeft z i && splitRight z i))) := by
  let pref := (List.range (3 * n)).map TC0GateOp.input
  have hlen : pref.length = 3 * n := by simp [pref]
  have hval : ∀ i : Fin pref.length, (pref[i.val]).valid (3 * n) i.val = true := by
    intro ⟨i, hi⟩
    have hi3 : i < 3 * n := by simp [pref] at hi; exact hi
    simp [pref, TC0GateOp.valid, hi3]
  have hpure : ∀ g ∈ pref, (∃ b, g = .const b) ∨ (∃ idx, g = .input idx) := by
    intro g hg; rcases List.mem_map.mp hg with ⟨idx, _, rfl⟩; exact Or.inr ⟨idx, rfl⟩
  have hspec_zm : ∀ (z : Cube (2 * n)) (m : Nat), m ≤ n →
      let C := ipWeightCompareRoundPosCircuit n
      C.WellFormed ∧ IsPureMajOnlyTC0 C ∧ C.depth ≤ 2 ∧ C.gates.length = 4 * n + 3 ∧
        C.maxAbsWeight = 0 ∧
        C.eval (List.ofFn (fun u : Fin (3 * n) =>
          if hu : u.val < 2 * n then z ⟨u.val, hu⟩
          else unaryPadVec n m ⟨u.val - 2 * n, by omega⟩)) =
        decide (m ≤ hammingWeight (fun i : Fin n => splitLeft z i && splitRight z i)) := by
    intro z m hm
    let w := List.ofFn (fun u : Fin (3 * n) =>
      if hu : u.val < 2 * n then z ⟨u.val, hu⟩ else unaryPadVec n m ⟨u.val - 2 * n, by omega⟩)
    have hev_pref : tc0EvalGates w pref [] = (List.range (3 * n)).map (OracleCircuit.lookup w) :=
      tc0EvalGates_range_inputs w (3 * n)
    have hcore := ipMajCompMaj_core_spec (n := n) (varCount := 3 * n) pref w
      (splitLeft z) (splitRight z) (unaryPadVec n m) hlen hval hpure
      (by rw [hev_pref]; simp)
      (fun i => by
        rw [hev_pref]; simp [OracleCircuit.lookup, w, splitLeft, show i.val < 2 * n by omega,
          show i.val < 3 * n by omega])
      (fun i => by
        rw [hev_pref]; simp [OracleCircuit.lookup, w, splitRight, show n + i.val < 2 * n by omega,
          show n + i.val < 3 * n by omega])
      (fun j => by
        rw [hev_pref]
        have hnot : ¬ (2 * n + j.val < 2 * n) := by omega
        have hlt3 : 2 * n + j.val < 3 * n := by omega
        simp [OracleCircuit.lookup, w, hnot, hlt3])
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, ?_⟩
    exact hcore.2.2.2.2.2.trans (by
      rw [hammingWeight_unaryPadVec hm]; apply decide_eq_decide.mpr; omega)
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hspec_zm (fun _ => false) 0 (Nat.zero_le n)
  exact ⟨h1, h2, h3, h4, h5, fun z m hm => (hspec_zm z m hm).2.2.2.2.2⟩

private theorem bsearchBounds_congr_local (n : Nat) (ans₁ ans₂ : Nat → Bool) (T : Nat)
    (h : ∀ t < T, ans₁ t = ans₂ t) :
    bsearchBounds n ans₁ T = bsearchBounds n ans₂ T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hT := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hlast := h T (Nat.lt_succ_self T)
    dsimp only [bsearchBounds]
    rw [hT, hlast]

/-- Bridge between `ThresholdAndNaturalProofsFrontier.ip2` on `List.ofFn` and
`CGJWXDepth4IPLowerBoundTheorem.innerProdBool`. -/
theorem ip2_ofFn_eq_innerProdBool (n : Nat) (x y : Cube n) :
    ip2 (List.ofFn x) (List.ofFn y) = innerProdBool n x y := by
  rw [innerProdBool_eq_card_mod_two]
  have hwt : (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card =
      hammingWeight (fun i : Fin n => x i && y i) := by
    unfold hammingWeight; congr 1; ext i; simp
  rw [hwt]; clear hwt
  induction n with
  | zero => simp [ip2, hammingWeight]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, ip2, ih (fun i => x i.succ) (fun i => y i.succ)]
    have hsplit : hammingWeight (fun i : Fin (n + 1) => x i && y i) =
        (if (x 0 && y 0) = true then 1 else 0) +
          hammingWeight (fun i : Fin n => x i.succ && y i.succ) := by
      unfold hammingWeight
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rw [hsplit]
    cases x 0 <;> cases y 0 <;> simp only [Bool.false_and, Bool.true_and, Bool.false_xor,
      Bool.true_xor, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    set k := hammingWeight (fun i : Fin n => x i.succ && y i.succ)
    have hmod : (1 + k) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    by_cases hk : k % 2 = 1 <;> simp [hk, hmod]

/-- Bridge between `ThresholdAndNaturalProofsFrontier.ip2Word` on `List.ofFn z` and
`CGJWXDepth4IPLowerBoundTheorem.innerProdCube n z`. -/
theorem ip2Word_ofFn_eq_innerProdCube (n : Nat) (z : Cube (2 * n)) :
    ip2Word (List.ofFn z) = innerProdCube n z := by
  dsimp only [ip2Word, innerProdCube]
  have hlen : (List.ofFn z).length / 2 = n := by rw [List.length_ofFn]; omega
  rw [hlen]
  have htake : (List.ofFn z).take n = List.ofFn (splitLeft z) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 _; simp [splitLeft]
  have hdrop : (List.ofFn z).drop n = List.ofFn (splitRight z) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 _; simp [splitRight]
  rw [htake, hdrop, ip2_ofFn_eq_innerProdBool]

/-- **Headline `Proposition 6.1` of Oliveira–Santhanam '15 — `O(log n)`-Bit `MAJ ∘ MAJ` (`TC⁰_2`)
Interactive Compression of Boolean Inner Product `IP_n`:**
For every `n : Nat`, there exists a deterministic `TC0CompressionProtocol (2 * n)` where:
1. every Alice circuit is a **pure majority-only** (`MAJ ∘ MAJ`) `TC⁰` circuit (`IsPureMajOnlyProtocol`,
   zero `.ltf` gates, zero `.neg` gates, `maxAbsWeight = 0`),
2. `proto.rounds = Nat.clog 2 (n + 1)` and communication `proto.cost = Nat.clog 2 (n + 1)`,
3. `proto.maxDepth ≤ 2` and `proto.maxGates ≤ 4 * n + 3`,
4. `proto.eval z = innerProdCube n z = ip2Word (List.ofFn z)` for all `z : Cube (2 * n)`. -/
theorem os15_prop_6_1_maj_comp_maj_ip_compression (n : Nat) :
    ∃ proto : TC0CompressionProtocol (2 * n),
      IsPureMajOnlyProtocol proto ∧
      proto.rounds = Nat.clog 2 (n + 1) ∧
      proto.cost = Nat.clog 2 (n + 1) ∧
      proto.maxDepth ≤ 2 ∧
      proto.maxGates ≤ 4 * n + 3 ∧
      (∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
        (proto.aliceCircuits i k).maxAbsWeight = 0) ∧
      (∀ z : Cube (2 * n), proto.eval z = innerProdCube n z) ∧
      (∀ z : Cube (2 * n), proto.eval z = ip2Word (List.ofFn z)) := by
  let K := Nat.clog 2 (n + 1)
  let m₀ := bsearchQuery n (fun _ => false) 0
  have hm₀_le : m₀ ≤ n := by dsimp only [m₀, bsearchQuery, bsearchBounds]; omega
  obtain ⟨hwf0, hpure0, hdep0, hlen0, hwt0, hev0⟩ := ipWeightCompareRound0Circuit_spec hm₀_le
  obtain ⟨hwfP, hpureP, hdepP, hlenP, hwtP, hevP⟩ := ipWeightCompareRoundPosCircuit_spec n
  let proto : TC0CompressionProtocol (2 * n) :=
    { rounds := K
      aliceBits := fun _ => 1
      bobBits := fun _ => n
      roundArity := fun t => if t.val = 0 then 2 * n else 3 * n
      wireSource := fun t u =>
        if ht0 : t.val = 0 then
          .inputBit ⟨u.val, by have := u.isLt; simp only [ht0, ↓reduceIte] at this; exact this⟩
        else
          if hu : u.val < 2 * n then
            .inputBit ⟨u.val, hu⟩
          else
            .prevBob ⟨t.val - 1, by have := t.isLt; omega⟩ (by dsimp; omega)
              ⟨u.val - 2 * n, by have := u.isLt; simp only [ht0, ↓reduceIte] at this; omega⟩
      aliceCircuits := fun t _ =>
        if t.val = 0 then ipWeightCompareRound0Circuit n m₀
        else ipWeightCompareRoundPosCircuit n
      alice_wf := fun t _ => by split_ifs <;> [exact hwf0; exact hwfP]
      alice_varCount := fun t _ => by split_ifs <;> rfl
      bobStrategy := fun t aPref =>
        let ans : Nat → Bool := fun j =>
          if h : j ≤ t.val then aPref ⟨j, by have := t.isLt; omega⟩ h ⟨0, Nat.zero_lt_one⟩
          else false
        unaryPadVec n (bsearchQuery n ans (t.val + 1))
      accept := fun w =>
        let ans : Nat → Bool := fun j =>
          if h : j < K then (w ⟨j, h⟩).1 ⟨0, Nat.zero_lt_one⟩ else false
        decide (bsearchWeight n ans % 2 = 1) }
  have hpure_proto : IsPureMajOnlyProtocol proto := fun t _ => by
    dsimp only [proto]; split_ifs <;> [exact hpure0; exact hpureP]
  have hcost_eq : proto.cost = K := by simp [TC0CompressionProtocol.cost, proto]
  have hdep_le : proto.maxDepth ≤ 2 := by
    dsimp only [TC0CompressionProtocol.maxDepth, proto]
    apply Finset.sup_le; intro t _; apply Finset.sup_le; intro _ _
    split_ifs <;> [exact hdep0; exact hdepP]
  have hgates_le : proto.maxGates ≤ 4 * n + 3 := by
    dsimp only [TC0CompressionProtocol.maxGates, proto]
    apply Finset.sup_le; intro t _; apply Finset.sup_le; intro _ _
    split_ifs <;> [exact le_of_eq hlen0; exact le_of_eq hlenP]
  have hwt_zero : ∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
      (proto.aliceCircuits i k).maxAbsWeight = 0 := fun i _ => by
    dsimp only [proto]; split_ifs <;> [exact hwt0; exact hwtP]
  have heval_eq : ∀ z : Cube (2 * n), proto.eval z = innerProdCube n z := by
    intro z
    have hpr : proto.rounds = K := rfl
    obtain ⟨hA_tr, hB_tr, _⟩ := proto.transcript_consistent_unique z
    let w := hammingWeight (fun i : Fin n => splitLeft z i && splitRight z i)
    have hw_le : w ≤ n := hammingWeight_le _
    let fullAns : Nat → Bool := fun j =>
      if h : j < K then ((proto.transcript z) ⟨j, h⟩).1 ⟨0, Nat.zero_lt_one⟩ else false
    have hans_ok : ∀ T ≤ K, ∀ t < T, fullAns t = decide (bsearchQuery n fullAns t ≤ w) := by
      intro T; induction T with
      | zero => intro _ _ ht; omega
      | succ T ih =>
        intro hTK t ht
        by_cases hlt : t < T
        · exact ih (Nat.le_of_succ_le hTK) t hlt
        · have hteq : t = T := by omega
          subst t
          have hTK_lt : T < K := hTK
          have hAT := hA_tr ⟨T, hTK_lt⟩ ⟨0, Nat.zero_lt_one⟩
          have hfullT : fullAns T = ((proto.transcript z) ⟨T, hTK_lt⟩).1 ⟨0, Nat.zero_lt_one⟩ := by
            dsimp only [fullAns]; simp [hTK_lt]
          rw [hfullT, hAT]
          cases T with
          | zero =>
            dsimp only [proto]
            simp only [↓reduceIte]
            have hword0 : proto.evalRoundWord ⟨0, hTK_lt⟩ z (proto.transcript z) = List.ofFn z := by
              dsimp only [TC0CompressionProtocol.evalRoundWord, proto]
              apply List.ext_getElem (by simp)
              intro i _ _; simp
            rw [hword0, hev0 z]
            rfl
          | succ T' =>
            have hT'K : T' < K := by omega
            have hinv := bsearchBounds_prefix_inv hw_le fullAns (T' + 1)
              (ih (Nat.le_of_succ_le hTK)) (T' + 1) (le_refl _)
            have hq_le : bsearchQuery n fullAns (T' + 1) ≤ n := hinv.2.2.2.1
            have hB_prev := hB_tr ⟨T', hT'K⟩
            have hbob_eq : ((proto.transcript z) ⟨T', hT'K⟩).2 =
                unaryPadVec n (bsearchQuery n fullAns (T' + 1)) := by
              have hbb : bsearchBounds n (fun j => if h : j ≤ T' then
                  ((proto.transcript z) ⟨j, by omega⟩).1 ⟨0, Nat.zero_lt_one⟩ else false) (T' + 1) =
                  bsearchBounds n fullAns (T' + 1) := by
                apply bsearchBounds_congr_local
                intro j hj
                have hle : j ≤ T' := by omega
                have hjK : j < K := by omega
                dsimp only [fullAns]; simp [hle, hjK]
              rw [hB_prev]
              change unaryPadVec n (bsearchQuery n (fun j => if h : j ≤ T' then
                ((proto.transcript z) ⟨j, by omega⟩).1 ⟨0, Nat.zero_lt_one⟩ else false) (T' + 1)) =
                unaryPadVec n (bsearchQuery n fullAns (T' + 1))
              dsimp only [bsearchQuery]; rw [hbb]
            have hwordP : proto.evalRoundWord ⟨T' + 1, hTK_lt⟩ z (proto.transcript z) =
                List.ofFn (fun u : Fin (3 * n) =>
                  if hu : u.val < 2 * n then z ⟨u.val, hu⟩
                  else unaryPadVec n (bsearchQuery n fullAns (T' + 1))
                    ⟨u.val - 2 * n, by omega⟩) := by
              dsimp only [TC0CompressionProtocol.evalRoundWord, proto]
              apply List.ext_getElem (by simp)
              intro i hi1 _
              simp only [List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, Fin.val_cast]
              by_cases hu : i < 2 * n
              · simp only [hu, ↓reduceDIte]
              · simp only [hu, ↓reduceDIte]
                exact congrFun hbob_eq _
            have hcirc : proto.aliceCircuits ⟨T' + 1, hTK_lt⟩ ⟨0, Nat.zero_lt_one⟩ =
                ipWeightCompareRoundPosCircuit n := by dsimp only [proto]; simp
            rw [hcirc, hwordP, hevP z (bsearchQuery n fullAns (T' + 1)) hq_le]
    have hbw : bsearchWeight n fullAns = w :=
      bsearchWeight_spec hw_le fullAns (hans_ok K (le_refl K))
    dsimp only [TC0CompressionProtocol.eval, proto]
    change decide (bsearchWeight n fullAns % 2 = 1) = innerProdCube n z
    rw [hbw, innerProdCube, innerProdBool_eq_card_mod_two]
    have hwt_eq : (Finset.univ.filter (fun i : Fin n =>
        splitLeft z i = true ∧ splitRight z i = true)).card = w := by
      dsimp only [w, hammingWeight]; congr 1; ext i; simp
    rw [hwt_eq]
  exact ⟨proto, hpure_proto, rfl, hcost_eq, hdep_le, hgates_le, hwt_zero, heval_eq,
    fun z => (heval_eq z).trans (ip2Word_ofFn_eq_innerProdCube n z).symm⟩

/-- **Section 6 Interactive Compression vs. Standalone Computation Contrast
(`os15_sec_6_compression_vs_computation_contrast`):**
Unites Oliveira–Santhanam's `TC⁰_2` compression-vs-computation separation with their `AC⁰[p]`
incompressibility theorem:
1. **`IP_n` is `O(log n)`-compressible by pure `MAJ ∘ MAJ` (`TC⁰_2`):**
   `os15_prop_6_1_maj_comp_maj_ip_compression` (`⌈log₂(n + 1)⌉` bits, depth `≤ 2`, `4n + 3` gates,
   zero `.ltf` weights);
2. **Yet `IP_2` requires exponential `2^{n/2}` size in non-interactive depth-2 `MAJ ∘ LTF`:**
   `ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound` (and drops to linear size
   at depth `3` via `ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3`);
3. **Whereas `Majority_N` remains `N / (log N)^(2d + 11)`-incompressible by `AC⁰_d[p]` for every
   prime `p`:** `os15_theorem_3_7_majority_deterministic_lb`. -/
theorem os15_sec_6_compression_vs_computation_contrast :
    (∀ n : Nat, ∃ proto : TC0CompressionProtocol (2 * n),
      IsPureMajOnlyProtocol proto ∧
      proto.rounds = Nat.clog 2 (n + 1) ∧
      proto.cost = Nat.clog 2 (n + 1) ∧
      proto.maxDepth ≤ 2 ∧
      proto.maxGates ≤ 4 * n + 3 ∧
      (∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
        (proto.aliceCircuits i k).maxAbsWeight = 0) ∧
      (∀ z : Cube (2 * n), proto.eval z = innerProdCube n z) ∧
      (∀ z : Cube (2 * n), proto.eval z = ip2Word (List.ofFn z))) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ip2 x y) →
      2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ m : Nat,
      (ip2TC0Depth3Circuit m).WellFormed ∧ (ip2TC0Depth3Circuit m).varCount = m ∧
      (ip2TC0Depth3Circuit m).depth ≤ 3 ∧ (ip2TC0Depth3Circuit m).gates.length ≤ 2 * m + 2 ∧
      (ip2TC0Depth3Circuit m).maxAbsWeight ≤ 1 ∧
      (∀ z : Word, z.length = m → (ip2TC0Depth3Circuit m).eval z = ip2Word z)) ∧
    (∀ (p : Nat) [Fact p.Prime] (d k : Nat), 1 ≤ k →
      ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ proto : AC0pCompressionProtocol N p,
        proto.maxDepth ≤ d → proto.maxSize ≤ N ^ k → proto.maxArity ≤ N ^ k →
        (∀ x : Cube N, proto.eval x = majBool N x) →
        (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) ≤ (proto.cost : ℝ)) :=
  ⟨os15_prop_6_1_maj_comp_maj_ip_compression,
   ip2_depth2_tc0_exp_lower_bound,
   ip2_in_TC0_depth3,
   fun _ _ d k hk => os15_theorem_3_7_majority_deterministic_lb d k hk⟩

end PNP.OS15OracleCircuitAndTC0ContrastCore
