/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Slivovsky24QBFExpModelCore

/-!
# Boolean Circuit DAGs and Symmetric Resolution Interpolation (Slivovsky 2024, Section 3 & 4.1)

Formalizes shared-DAG Boolean circuits (`CircDAG`) with structural gate-index evaluation and
variable-scope tracking, reverse partial interpolants (`Definition 2`, `Proposition 3`),
the symmetric resolution interpolation system (`Figure 2`, `Theorem 4`, `Lemma 5`) proved
inline without black-box axioms, single-variable QBF bipartition interpolation (`Proposition 6`),
and the concrete `Figure 3` counterexample to uncoordinated naive interpolation from:
- Friedrich Slivovsky, *"Strategy Extraction by Interpolation"*, *SAT 2024*, LIPIcs Vol. 305,
  Article No. 28, pp. 28:1-28:20 (`doi:10.4230/LIPIcs.SAT.2024.28`, Sections 3 and 4.1).

## Main Components

1. **Shared-DAG Boolean Circuits (`Section 1`):**
   - `Gate`, `CircDAG`, well-formedness (`wfNodes`, `CircDAG.wf`), `evalNode`,
     `GateVarsIn`, append-invariance (`evalNode_append`, `GateVarsIn_append`), scope congruence
     (`evalNode_congr`), incremental DAG builders (`pushConst`, `pushVar`, `pushNeg`, `pushAnd`,
     `pushOr`, `pushIte`, `pushIff`), and the exact bridge `gateToBForm` into
     `PNP.FregeTreeAndDepth.BForm`.
2. **Reverse Partial Interpolants (`Section 2`):**
   - `CNF.vars`, `CNF.eval`, `restrictClause`, `IsPartialInterpolant` (`Definition 2`),
     `IsInterpolant`, and **Proposition 3** (`prop3_interpolant_iff`).
3. **Symmetric Resolution Interpolation (`Section 3`):**
   - `ResRefProof` with explicit `AxSide` provenance, `symInterp`, **Theorem 4**
     (`thm4_symInterp_partial_interpolant`, `thm4_symInterp_interpolant`), and **Lemma 5**
     (`lem5_symInterp_symmetric`).
4. **Bipartition Interpolation & Naive Counterexample (`Section 4`):**
   - `expVarSlice`, **Proposition 6** (`prop6_bipartition_interpolant`), the running example QBF
     `psiFig3`, its `Exp+Res` refutation, and `fig3_naive_counterexample` proving `(b, a)` fails
     on `(not a, not b, not u1, not u2, l)`.
-/

set_option autoImplicit false

namespace PNP.Slivovsky24

open PNP.FregeTreeAndDepth
open PNP.BussK14

/-! ## Section 1: Shared-DAG Boolean Circuits (`CircDAG`) and `BForm` Bridge -/

/-- Gate node in a topologically ordered shared Boolean circuit DAG (`CircDAG`). -/
inductive Gate where
  -- Constant Boolean gate `0` or `1`.
  | const (b : Bool)
  -- Input variable gate `v`.
  | var (v : Nat)
  -- Negation of gate `a`.
  | neg (a : Nat)
  -- Conjunction of gates `a` and `b`.
  | and (a b : Nat)
  -- Disjunction of gates `a` and `b`.
  | or (a b : Nat)
  -- If-then-else gate `ite(c, a, b)`.
  | ite (c a b : Nat)
  deriving DecidableEq, Repr

/-- Topological well-formedness condition on a gate at index `idx`: all child gate
references are strictly smaller than `idx`. -/
def Gate.refsBelow (idx : Nat) : Gate -> Prop
  | .const _ => True
  | .var _ => True
  | .neg a => a < idx
  | .and a b => a < idx /\ b < idx
  | .or a b => a < idx /\ b < idx
  | .ite c a b => c < idx /\ a < idx /\ b < idx

/-- Multi-output shared Boolean circuit DAG over `Nat`-indexed variables. -/
structure CircDAG where
  -- Topologically ordered sequence of gates (`0 .. nodes.length - 1`).
  nodes : List Gate
  -- Gate indices designated as circuit outputs.
  outputs : List Nat
  deriving DecidableEq, Repr

/-- Topological well-formedness of a gate list `nodes`. -/
def wfNodes (nodes : List Gate) : Prop :=
  forall i : Nat, i < nodes.length ->
    forall g : Gate, nodes[i]? = some g -> g.refsBelow i

/-- Full well-formedness of a `CircDAG`: topological nodes and in-bounds outputs. -/
def CircDAG.wf (D : CircDAG) : Prop :=
  wfNodes D.nodes /\ forall o : Nat, Membership.mem D.outputs o -> o < D.nodes.length

/-- Number of gates in a `CircDAG`. -/
def CircDAG.gateSize (D : CircDAG) : Nat :=
  D.nodes.length

/-- Evaluate gate `idx` of a `CircDAG` under variable assignment `rho : Nat -> Bool`. -/
def evalNode (nodes : List Gate) (rho : Nat -> Bool) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | none => false
  | some g =>
    match g with
    | .const b => b
    | .var v => rho v
    | .neg a => if _ : a < idx then !(evalNode nodes rho a) else false
    | .and a b =>
      (if _ : a < idx then evalNode nodes rho a else false) &&
      (if _ : b < idx then evalNode nodes rho b else false)
    | .or a b =>
      (if _ : a < idx then evalNode nodes rho a else false) ||
      (if _ : b < idx then evalNode nodes rho b else false)
    | .ite c a b =>
      if (if _ : c < idx then evalNode nodes rho c else false)
      then (if _ : a < idx then evalNode nodes rho a else false)
      else (if _ : b < idx then evalNode nodes rho b else false)
termination_by idx

private theorem dif_bool_pos {P : Prop} [Decidable P] (h : P) (x y : Bool) :
    (if _ : P then x else y) = x := by
  split
  . rfl
  . contradiction

/-- `evalNode` on a `.const` gate. -/
theorem evalNode_const {nodes : List Gate} {rho : Nat -> Bool} {idx : Nat} {b : Bool}
    (hget : nodes[idx]? = some (.const b)) : evalNode nodes rho idx = b := by
  rw [evalNode, hget]

/-- `evalNode` on a `.var` gate. -/
theorem evalNode_var {nodes : List Gate} {rho : Nat -> Bool} {idx v : Nat}
    (hget : nodes[idx]? = some (.var v)) : evalNode nodes rho idx = rho v := by
  rw [evalNode, hget]

/-- `evalNode` on a well-formed `.neg` gate. -/
theorem evalNode_neg {nodes : List Gate} {rho : Nat -> Bool} {idx a : Nat}
    (hget : nodes[idx]? = some (.neg a)) (ha : a < idx) :
    evalNode nodes rho idx = !(evalNode nodes rho a) := by
  rw [evalNode, hget]
  dsimp only
  rw [dif_bool_pos ha]

/-- `evalNode` on a well-formed `.and` gate. -/
theorem evalNode_and {nodes : List Gate} {rho : Nat -> Bool} {idx a b : Nat}
    (hget : nodes[idx]? = some (.and a b)) (ha : a < idx) (hb : b < idx) :
    evalNode nodes rho idx = (evalNode nodes rho a && evalNode nodes rho b) := by
  rw [evalNode, hget]
  dsimp only
  rw [dif_bool_pos ha, dif_bool_pos hb]

/-- `evalNode` on a well-formed `.or` gate. -/
theorem evalNode_or {nodes : List Gate} {rho : Nat -> Bool} {idx a b : Nat}
    (hget : nodes[idx]? = some (.or a b)) (ha : a < idx) (hb : b < idx) :
    evalNode nodes rho idx = (evalNode nodes rho a || evalNode nodes rho b) := by
  rw [evalNode, hget]
  dsimp only
  rw [dif_bool_pos ha, dif_bool_pos hb]

/-- `evalNode` on a well-formed `.ite` gate. -/
theorem evalNode_ite {nodes : List Gate} {rho : Nat -> Bool} {idx c a b : Nat}
    (hget : nodes[idx]? = some (.ite c a b)) (hc : c < idx) (ha : a < idx) (hb : b < idx) :
    evalNode nodes rho idx =
      if evalNode nodes rho c then evalNode nodes rho a else evalNode nodes rho b := by
  rw [evalNode, hget]
  dsimp only
  rw [dif_bool_pos hc, dif_bool_pos ha, dif_bool_pos hb]

/-- Appending new gates preserves evaluation of all existing gates `idx < nodes.length`. -/
theorem evalNode_append {nodes ext : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {idx : Nat} (hlt : idx < nodes.length) :
    evalNode (nodes ++ ext) rho idx = evalNode nodes rho idx := by
  refine nat_strong_ind
    (P := fun k => k < nodes.length -> evalNode (nodes ++ ext) rho k = evalNode nodes rho k)
    (fun k ih hk => ?_) idx hlt
  have hget : (nodes ++ ext)[k]? = nodes[k]? := List.getElem?_append_left hk
  cases hg : nodes[k]? with
  | none =>
    have hsome : (nodes[k]?).isSome := by simp [hk]
    rw [hg] at hsome
    cases hsome
  | some g =>
    have hrel := hwf k hk g hg
    have hget' : (nodes ++ ext)[k]? = some g := by rw [hget, hg]
    cases g with
    | const b => rw [evalNode_const hget', evalNode_const hg]
    | var v => rw [evalNode_var hget', evalNode_var hg]
    | neg a =>
      dsimp only [Gate.refsBelow] at hrel
      rw [evalNode_neg hget' hrel, evalNode_neg hg hrel, ih a hrel (Nat.lt_trans hrel hk)]
    | and a b =>
      dsimp only [Gate.refsBelow] at hrel
      rw [evalNode_and hget' hrel.1 hrel.2, evalNode_and hg hrel.1 hrel.2,
        ih a hrel.1 (Nat.lt_trans hrel.1 hk), ih b hrel.2 (Nat.lt_trans hrel.2 hk)]
    | or a b =>
      dsimp only [Gate.refsBelow] at hrel
      rw [evalNode_or hget' hrel.1 hrel.2, evalNode_or hg hrel.1 hrel.2,
        ih a hrel.1 (Nat.lt_trans hrel.1 hk), ih b hrel.2 (Nat.lt_trans hrel.2 hk)]
    | ite c a b =>
      dsimp only [Gate.refsBelow] at hrel
      rw [evalNode_ite hget' hrel.1 hrel.2.1 hrel.2.2, evalNode_ite hg hrel.1 hrel.2.1 hrel.2.2,
        ih c hrel.1 (Nat.lt_trans hrel.1 hk),
        ih a hrel.2.1 (Nat.lt_trans hrel.2.1 hk),
        ih b hrel.2.2 (Nat.lt_trans hrel.2.2 hk)]

/-- Variable-scope invariant: gate `idx` is well-formed within `nodes` and every input
variable reachable from `idx` satisfies `P`. -/
def GateVarsIn (nodes : List Gate) (P : Nat -> Prop) (idx : Nat) : Prop :=
  match nodes[idx]? with
  | none => False
  | some g =>
    match g with
    | .const _ => True
    | .var v => P v
    | .neg a => if _ : a < idx then GateVarsIn nodes P a else False
    | .and a b =>
      (if _ : a < idx then GateVarsIn nodes P a else False) /\
      (if _ : b < idx then GateVarsIn nodes P b else False)
    | .or a b =>
      (if _ : a < idx then GateVarsIn nodes P a else False) /\
      (if _ : b < idx then GateVarsIn nodes P b else False)
    | .ite c a b =>
      (if _ : c < idx then GateVarsIn nodes P c else False) /\
      (if _ : a < idx then GateVarsIn nodes P a else False) /\
      (if _ : b < idx then GateVarsIn nodes P b else False)
termination_by idx

private theorem dif_prop_eq_false {P : Prop} [Decidable P] (A : Prop) (h : (if _ : P then A else False)) :
    P /\ A := by
  split at h
  . rename_i hp; exact And.intro hp h
  . exact False.elim h

private theorem dif_prop_of_pos {P : Prop} [Decidable P] (A : Prop) (hp : P) (ha : A) :
    (if _ : P then A else False) := by
  split
  . exact ha
  . contradiction

/-- Every gate satisfying `GateVarsIn` has index `< nodes.length`. -/
theorem GateVarsIn.lt {nodes : List Gate} {P : Nat -> Prop} {idx : Nat}
    (hv : GateVarsIn nodes P idx) : idx < nodes.length := by
  unfold GateVarsIn at hv
  cases hget : nodes[idx]? with
  | none => rw [hget] at hv; exact False.elim hv
  | some _ => exact (List.getElem?_eq_some_iff.mp hget).1

/-- Characterization of `GateVarsIn` on `.const`. -/
theorem gateVarsIn_const_iff {nodes : List Gate} {P : Nat -> Prop} {idx : Nat} {b : Bool}
    (hget : nodes[idx]? = some (.const b)) :
    GateVarsIn nodes P idx <-> True := by
  rw [GateVarsIn.eq_1, hget]

/-- Characterization of `GateVarsIn` on `.var`. -/
theorem gateVarsIn_var_iff {nodes : List Gate} {P : Nat -> Prop} {idx v : Nat}
    (hget : nodes[idx]? = some (.var v)) :
    GateVarsIn nodes P idx <-> P v := by
  rw [GateVarsIn.eq_1, hget]

/-- Characterization of `GateVarsIn` on `.neg`. -/
theorem gateVarsIn_neg_iff {nodes : List Gate} {P : Nat -> Prop} {idx a : Nat}
    (hget : nodes[idx]? = some (.neg a)) :
    GateVarsIn nodes P idx <-> (a < idx /\ GateVarsIn nodes P a) := by
  rw [GateVarsIn.eq_1, hget]
  exact Iff.intro (fun h => dif_prop_eq_false _ h) (fun h => dif_prop_of_pos _ h.1 h.2)

/-- Characterization of `GateVarsIn` on `.and`. -/
theorem gateVarsIn_and_iff {nodes : List Gate} {P : Nat -> Prop} {idx a b : Nat}
    (hget : nodes[idx]? = some (.and a b)) :
    GateVarsIn nodes P idx <->
      (a < idx /\ GateVarsIn nodes P a /\ b < idx /\ GateVarsIn nodes P b) := by
  rw [GateVarsIn.eq_1, hget]
  constructor
  . intro h
    have h1 := dif_prop_eq_false _ h.1
    have h2 := dif_prop_eq_false _ h.2
    exact And.intro h1.1 (And.intro h1.2 (And.intro h2.1 h2.2))
  . intro h
    exact And.intro (dif_prop_of_pos _ h.1 h.2.1) (dif_prop_of_pos _ h.2.2.1 h.2.2.2)

/-- Characterization of `GateVarsIn` on `.or`. -/
theorem gateVarsIn_or_iff {nodes : List Gate} {P : Nat -> Prop} {idx a b : Nat}
    (hget : nodes[idx]? = some (.or a b)) :
    GateVarsIn nodes P idx <->
      (a < idx /\ GateVarsIn nodes P a /\ b < idx /\ GateVarsIn nodes P b) := by
  rw [GateVarsIn.eq_1, hget]
  constructor
  . intro h
    have h1 := dif_prop_eq_false _ h.1
    have h2 := dif_prop_eq_false _ h.2
    exact And.intro h1.1 (And.intro h1.2 (And.intro h2.1 h2.2))
  . intro h
    exact And.intro (dif_prop_of_pos _ h.1 h.2.1) (dif_prop_of_pos _ h.2.2.1 h.2.2.2)

/-- Characterization of `GateVarsIn` on `.ite`. -/
theorem gateVarsIn_ite_iff {nodes : List Gate} {P : Nat -> Prop} {idx c a b : Nat}
    (hget : nodes[idx]? = some (.ite c a b)) :
    GateVarsIn nodes P idx <->
      (c < idx /\ GateVarsIn nodes P c /\
       a < idx /\ GateVarsIn nodes P a /\
       b < idx /\ GateVarsIn nodes P b) := by
  rw [GateVarsIn.eq_1, hget]
  constructor
  . intro h
    have h1 := dif_prop_eq_false _ h.1
    have h2 := dif_prop_eq_false _ h.2.1
    have h3 := dif_prop_eq_false _ h.2.2
    exact And.intro h1.1 (And.intro h1.2 (And.intro h2.1 (And.intro h2.2 (And.intro h3.1 h3.2))))
  . intro h
    exact And.intro (dif_prop_of_pos _ h.1 h.2.1)
      (And.intro (dif_prop_of_pos _ h.2.2.1 h.2.2.2.1)
        (dif_prop_of_pos _ h.2.2.2.2.1 h.2.2.2.2.2))

/-- Every gate satisfying `GateVarsIn` has `g.refsBelow idx` when fetched. -/
theorem GateVarsIn.refsBelow {nodes : List Gate} {P : Nat -> Prop} {idx : Nat} {g : Gate}
    (hv : GateVarsIn nodes P idx) (hget : nodes[idx]? = some g) : g.refsBelow idx := by
  cases g with
  | const _ => trivial
  | var _ => trivial
  | neg a => exact ((gateVarsIn_neg_iff hget).mp hv).1
  | and a b =>
    have h := (gateVarsIn_and_iff hget).mp hv
    exact And.intro h.1 h.2.2.1
  | or a b =>
    have h := (gateVarsIn_or_iff hget).mp hv
    exact And.intro h.1 h.2.2.1
  | ite c a b =>
    have h := (gateVarsIn_ite_iff hget).mp hv
    exact And.intro h.1 (And.intro h.2.2.1 h.2.2.2.2.1)

/-- Appending gates preserves `GateVarsIn` for all existing indices. -/
theorem GateVarsIn.append {nodes ext : List Gate} {P : Nat -> Prop} {idx : Nat}
    (hv : GateVarsIn nodes P idx) : GateVarsIn (nodes ++ ext) P idx := by
  refine nat_strong_ind
    (P := fun k => GateVarsIn nodes P k -> GateVarsIn (nodes ++ ext) P k)
    (fun k ih hvk => ?_) idx hv
  have hlt := hvk.lt
  have hget : (nodes ++ ext)[k]? = nodes[k]? := List.getElem?_append_left hlt
  cases hg : nodes[k]? with
  | none =>
    unfold GateVarsIn at hvk; rw [hg] at hvk; exact False.elim hvk
  | some g =>
    have hget' : (nodes ++ ext)[k]? = some g := by rw [hget, hg]
    cases g with
    | const _ => exact (gateVarsIn_const_iff hget').mpr trivial
    | var v =>
      exact (gateVarsIn_var_iff hget').mpr ((gateVarsIn_var_iff hg).mp hvk)
    | neg a =>
      have h := (gateVarsIn_neg_iff hg).mp hvk
      exact (gateVarsIn_neg_iff hget').mpr (And.intro h.1 (ih a h.1 h.2))
    | and a b =>
      have h := (gateVarsIn_and_iff hg).mp hvk
      exact (gateVarsIn_and_iff hget').mpr
        (And.intro h.1 (And.intro (ih a h.1 h.2.1)
          (And.intro h.2.2.1 (ih b h.2.2.1 h.2.2.2))))
    | or a b =>
      have h := (gateVarsIn_or_iff hg).mp hvk
      exact (gateVarsIn_or_iff hget').mpr
        (And.intro h.1 (And.intro (ih a h.1 h.2.1)
          (And.intro h.2.2.1 (ih b h.2.2.1 h.2.2.2))))
    | ite c a b =>
      have h := (gateVarsIn_ite_iff hg).mp hvk
      exact (gateVarsIn_ite_iff hget').mpr
        (And.intro h.1 (And.intro (ih c h.1 h.2.1)
          (And.intro h.2.2.1 (And.intro (ih a h.2.2.1 h.2.2.2.1)
            (And.intro h.2.2.2.2.1 (ih b h.2.2.2.2.1 h.2.2.2.2.2))))))

/-- Monotonicity of `GateVarsIn` in the variable-scope predicate. -/
theorem GateVarsIn.mono {nodes : List Gate} {P Q : Nat -> Prop}
    (hpq : forall v : Nat, P v -> Q v) {idx : Nat} (hv : GateVarsIn nodes P idx) :
    GateVarsIn nodes Q idx := by
  refine nat_strong_ind
    (P := fun k => GateVarsIn nodes P k -> GateVarsIn nodes Q k)
    (fun k ih hvk => ?_) idx hv
  cases hg : nodes[k]? with
  | none =>
    unfold GateVarsIn at hvk; rw [hg] at hvk; exact False.elim hvk
  | some g =>
    cases g with
    | const _ => exact (gateVarsIn_const_iff hg).mpr trivial
    | var v =>
      exact (gateVarsIn_var_iff hg).mpr (hpq v ((gateVarsIn_var_iff hg).mp hvk))
    | neg a =>
      have h := (gateVarsIn_neg_iff hg).mp hvk
      exact (gateVarsIn_neg_iff hg).mpr (And.intro h.1 (ih a h.1 h.2))
    | and a b =>
      have h := (gateVarsIn_and_iff hg).mp hvk
      exact (gateVarsIn_and_iff hg).mpr
        (And.intro h.1 (And.intro (ih a h.1 h.2.1)
          (And.intro h.2.2.1 (ih b h.2.2.1 h.2.2.2))))
    | or a b =>
      have h := (gateVarsIn_or_iff hg).mp hvk
      exact (gateVarsIn_or_iff hg).mpr
        (And.intro h.1 (And.intro (ih a h.1 h.2.1)
          (And.intro h.2.2.1 (ih b h.2.2.1 h.2.2.2))))
    | ite c a b =>
      have h := (gateVarsIn_ite_iff hg).mp hvk
      exact (gateVarsIn_ite_iff hg).mpr
        (And.intro h.1 (And.intro (ih c h.1 h.2.1)
          (And.intro h.2.2.1 (And.intro (ih a h.2.2.1 h.2.2.2.1)
            (And.intro h.2.2.2.2.1 (ih b h.2.2.2.2.1 h.2.2.2.2.2))))))

/-- Semantic congruence: `evalNode` depends only on variables satisfying `P`. -/
theorem evalNode_congr {nodes : List Gate} {P : Nat -> Prop} {idx : Nat}
    (hv : GateVarsIn nodes P idx) {rho1 rho2 : Nat -> Bool}
    (heq : forall v : Nat, P v -> rho1 v = rho2 v) :
    evalNode nodes rho1 idx = evalNode nodes rho2 idx := by
  refine nat_strong_ind
    (P := fun k => GateVarsIn nodes P k -> evalNode nodes rho1 k = evalNode nodes rho2 k)
    (fun k ih hvk => ?_) idx hv
  cases hg : nodes[k]? with
  | none =>
    unfold GateVarsIn at hvk; rw [hg] at hvk; exact False.elim hvk
  | some g =>
    cases g with
    | const _ => rw [evalNode_const hg, evalNode_const hg]
    | var v =>
      rw [evalNode_var hg, evalNode_var hg]
      exact heq v ((gateVarsIn_var_iff hg).mp hvk)
    | neg a =>
      have h := (gateVarsIn_neg_iff hg).mp hvk
      rw [evalNode_neg hg h.1, evalNode_neg hg h.1, ih a h.1 h.2]
    | and a b =>
      have h := (gateVarsIn_and_iff hg).mp hvk
      rw [evalNode_and hg h.1 h.2.2.1, evalNode_and hg h.1 h.2.2.1,
        ih a h.1 h.2.1, ih b h.2.2.1 h.2.2.2]
    | or a b =>
      have h := (gateVarsIn_or_iff hg).mp hvk
      rw [evalNode_or hg h.1 h.2.2.1, evalNode_or hg h.1 h.2.2.1,
        ih a h.1 h.2.1, ih b h.2.2.1 h.2.2.2]
    | ite c a b =>
      have h := (gateVarsIn_ite_iff hg).mp hvk
      rw [evalNode_ite hg h.1 h.2.2.1 h.2.2.2.2.1,
        evalNode_ite hg h.1 h.2.2.1 h.2.2.2.2.1,
        ih c h.1 h.2.1, ih a h.2.2.1 h.2.2.2.1, ih b h.2.2.2.2.1 h.2.2.2.2.2]

/-- Append one gate `g` to `nodes`, returning `(newNodes, gateIdx)`. -/
def pushGate (nodes : List Gate) (g : Gate) : Prod (List Gate) Nat :=
  (nodes ++ [g], nodes.length)

/-- Lookup of the newly pushed gate at `nodes.length`. -/
@[simp] theorem getElem?_pushGate (nodes : List Gate) (g : Gate) :
    (pushGate nodes g).1[nodes.length]? = some g := by
  dsimp only [pushGate]
  simp

/-- Preserving `wfNodes` across `pushGate` when `g.refsBelow nodes.length`. -/
theorem wfNodes_pushGate {nodes : List Gate} (hwf : wfNodes nodes) {g : Gate}
    (hrel : g.refsBelow nodes.length) : wfNodes (pushGate nodes g).1 := by
  intro i hi g' hg'
  dsimp only [pushGate] at hi hg'
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < nodes.length
  . have h1 : (nodes ++ [g])[i]? = nodes[i]? := List.getElem?_append_left hlt
    rw [h1] at hg'
    exact hwf i hlt g' hg'
  . have heq : i = nodes.length := by omega
    subst heq
    have hg'' : (nodes ++ [g])[nodes.length]? = some g := getElem?_pushGate nodes g
    rw [hg''] at hg'
    injection hg' with hgg
    subst hgg
    exact hrel

/-- Tree-unfolding bridge from a `CircDAG` gate `idx` to `PNP.FregeTreeAndDepth.BForm`. -/
def gateToBForm (nodes : List Gate) (idx : Nat) : BForm :=
  match nodes[idx]? with
  | none => .bot
  | some g =>
    match g with
    | .const true => .top
    | .const false => .bot
    | .var v => .var v
    | .neg a => if _ : a < idx then .neg (gateToBForm nodes a) else .bot
    | .and a b =>
      .and (if _ : a < idx then gateToBForm nodes a else .bot)
           (if _ : b < idx then gateToBForm nodes b else .bot)
    | .or a b =>
      .or (if _ : a < idx then gateToBForm nodes a else .bot)
          (if _ : b < idx then gateToBForm nodes b else .bot)
    | .ite c a b =>
      let cf := if _ : c < idx then gateToBForm nodes c else .bot
      let af := if _ : a < idx then gateToBForm nodes a else .bot
      let bf := if _ : b < idx then gateToBForm nodes b else .bot
      BForm.or (.and cf af) (.and (.neg cf) bf)
termination_by idx

/-- `gateToBForm` preserves exact Boolean semantics into `FregeTreeAndDepth.BForm.bEval`. -/
theorem bEval_gateToBForm {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {idx : Nat} (hlt : idx < nodes.length) :
    (gateToBForm nodes idx).bEval rho = evalNode nodes rho idx := by
  refine nat_strong_ind
    (P := fun k => k < nodes.length -> (gateToBForm nodes k).bEval rho = evalNode nodes rho k)
    (fun k ih hk => ?_) idx hlt
  cases hg : nodes[k]? with
  | none =>
    have hsome : (nodes[k]?).isSome := by simp [hk]
    rw [hg] at hsome
    cases hsome
  | some g =>
    have hrel := hwf k hk g hg
    rw [gateToBForm.eq_1, hg]
    dsimp only
    cases g with
    | const b =>
      cases b <;> rw [evalNode_const hg] <;> rfl
    | var v =>
      rw [evalNode_var hg]; rfl
    | neg a =>
      dsimp only [Gate.refsBelow] at hrel
      dsimp only
      rw [evalNode_neg hg hrel, dif_bool_pos_bform hrel]
      dsimp only [BForm.bEval]
      rw [ih a hrel (Nat.lt_trans hrel hk)]
    | and a b =>
      dsimp only [Gate.refsBelow] at hrel
      dsimp only
      rw [evalNode_and hg hrel.1 hrel.2, dif_bool_pos_bform hrel.1, dif_bool_pos_bform hrel.2]
      dsimp only [BForm.bEval]
      rw [ih a hrel.1 (Nat.lt_trans hrel.1 hk), ih b hrel.2 (Nat.lt_trans hrel.2 hk)]
    | or a b =>
      dsimp only [Gate.refsBelow] at hrel
      dsimp only
      rw [evalNode_or hg hrel.1 hrel.2, dif_bool_pos_bform hrel.1, dif_bool_pos_bform hrel.2]
      dsimp only [BForm.bEval]
      rw [ih a hrel.1 (Nat.lt_trans hrel.1 hk), ih b hrel.2 (Nat.lt_trans hrel.2 hk)]
    | ite c a b =>
      dsimp only [Gate.refsBelow] at hrel
      dsimp only
      rw [evalNode_ite hg hrel.1 hrel.2.1 hrel.2.2]
      rw [dif_bool_pos_bform hrel.1, dif_bool_pos_bform hrel.2.1, dif_bool_pos_bform hrel.2.2]
      dsimp only [BForm.bEval]
      rw [ih c hrel.1 (Nat.lt_trans hrel.1 hk),
        ih a hrel.2.1 (Nat.lt_trans hrel.2.1 hk),
        ih b hrel.2.2 (Nat.lt_trans hrel.2.2 hk)]
      cases evalNode nodes rho c <;> simp
where
  dif_bool_pos_bform {P : Prop} [Decidable P] (h : P) (x y : BForm) :
      (if _ : P then x else y) = x := by
    split
    . rfl
    . contradiction

/-- Incremental DAG gate constructors (`pushConst`, `pushVar`, `pushNeg`, `pushAnd`,
`pushOr`, `pushIte`) with exact evaluation and variable-scope theorems. -/
theorem evalNode_pushGate_const (nodes : List Gate) (rho : Nat -> Bool) (b : Bool) :
    evalNode (pushGate nodes (.const b)).1 rho (pushGate nodes (.const b)).2 = b :=
  evalNode_const (getElem?_pushGate nodes (.const b))

/-- Evaluation of a newly pushed `.var` gate. -/
theorem evalNode_pushGate_var (nodes : List Gate) (rho : Nat -> Bool) (v : Nat) :
    evalNode (pushGate nodes (.var v)).1 rho (pushGate nodes (.var v)).2 = rho v :=
  evalNode_var (getElem?_pushGate nodes (.var v))

/-- Evaluation of a newly pushed `.neg` gate. -/
theorem evalNode_pushGate_neg {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {a : Nat} (ha : a < nodes.length) :
    evalNode (pushGate nodes (.neg a)).1 rho (pushGate nodes (.neg a)).2 =
      !(evalNode nodes rho a) := by
  dsimp only [pushGate]
  rw [evalNode_neg (by simp) ha, evalNode_append hwf rho ha]

/-- Evaluation of a newly pushed `.and` gate. -/
theorem evalNode_pushGate_and {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {a b : Nat} (ha : a < nodes.length) (hb : b < nodes.length) :
    evalNode (pushGate nodes (.and a b)).1 rho (pushGate nodes (.and a b)).2 =
      (evalNode nodes rho a && evalNode nodes rho b) := by
  dsimp only [pushGate]
  rw [evalNode_and (by simp) ha hb, evalNode_append hwf rho ha, evalNode_append hwf rho hb]

/-- Evaluation of a newly pushed `.or` gate. -/
theorem evalNode_pushGate_or {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {a b : Nat} (ha : a < nodes.length) (hb : b < nodes.length) :
    evalNode (pushGate nodes (.or a b)).1 rho (pushGate nodes (.or a b)).2 =
      (evalNode nodes rho a || evalNode nodes rho b) := by
  dsimp only [pushGate]
  rw [evalNode_or (by simp) ha hb, evalNode_append hwf rho ha, evalNode_append hwf rho hb]

/-- Evaluation of a newly pushed `.ite` gate. -/
theorem evalNode_pushGate_ite {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    {c a b : Nat} (hc : c < nodes.length) (ha : a < nodes.length) (hb : b < nodes.length) :
    evalNode (pushGate nodes (.ite c a b)).1 rho (pushGate nodes (.ite c a b)).2 =
      if evalNode nodes rho c then evalNode nodes rho a else evalNode nodes rho b := by
  dsimp only [pushGate]
  rw [evalNode_ite (by simp) hc ha hb,
    evalNode_append hwf rho hc, evalNode_append hwf rho ha, evalNode_append hwf rho hb]

/-- Scope preservation for `pushGate (.const b)`. -/
theorem gateVarsIn_pushGate_const (nodes : List Gate) (P : Nat -> Prop) (b : Bool) :
    GateVarsIn (pushGate nodes (.const b)).1 P (pushGate nodes (.const b)).2 :=
  (gateVarsIn_const_iff (getElem?_pushGate nodes (.const b))).mpr trivial

/-- Scope preservation for `pushGate (.var v)`. -/
theorem gateVarsIn_pushGate_var (nodes : List Gate) {P : Nat -> Prop} {v : Nat} (hv : P v) :
    GateVarsIn (pushGate nodes (.var v)).1 P (pushGate nodes (.var v)).2 :=
  (gateVarsIn_var_iff (getElem?_pushGate nodes (.var v))).mpr hv

/-- Scope preservation for `pushGate (.neg a)`. -/
theorem gateVarsIn_pushGate_neg {nodes : List Gate} {P : Nat -> Prop} {a : Nat}
    (ha : GateVarsIn nodes P a) :
    GateVarsIn (pushGate nodes (.neg a)).1 P (pushGate nodes (.neg a)).2 :=
  (gateVarsIn_neg_iff (getElem?_pushGate nodes (.neg a))).mpr
    (And.intro ha.lt ha.append)

/-- Scope preservation for `pushGate (.and a b)`. -/
theorem gateVarsIn_pushGate_and {nodes : List Gate} {P : Nat -> Prop} {a b : Nat}
    (ha : GateVarsIn nodes P a) (hb : GateVarsIn nodes P b) :
    GateVarsIn (pushGate nodes (.and a b)).1 P (pushGate nodes (.and a b)).2 :=
  (gateVarsIn_and_iff (getElem?_pushGate nodes (.and a b))).mpr
    (And.intro ha.lt (And.intro ha.append (And.intro hb.lt hb.append)))

/-- Scope preservation for `pushGate (.or a b)`. -/
theorem gateVarsIn_pushGate_or {nodes : List Gate} {P : Nat -> Prop} {a b : Nat}
    (ha : GateVarsIn nodes P a) (hb : GateVarsIn nodes P b) :
    GateVarsIn (pushGate nodes (.or a b)).1 P (pushGate nodes (.or a b)).2 :=
  (gateVarsIn_or_iff (getElem?_pushGate nodes (.or a b))).mpr
    (And.intro ha.lt (And.intro ha.append (And.intro hb.lt hb.append)))

/-- Scope preservation for `pushGate (.ite c a b)`. -/
theorem gateVarsIn_pushGate_ite {nodes : List Gate} {P : Nat -> Prop} {c a b : Nat}
    (hc : GateVarsIn nodes P c) (ha : GateVarsIn nodes P a) (hb : GateVarsIn nodes P b) :
    GateVarsIn (pushGate nodes (.ite c a b)).1 P (pushGate nodes (.ite c a b)).2 :=
  (gateVarsIn_ite_iff (getElem?_pushGate nodes (.ite c a b))).mpr
    (And.intro hc.lt (And.intro hc.append
      (And.intro ha.lt (And.intro ha.append (And.intro hb.lt hb.append)))))

/-! ## Section 2: Reverse Partial Interpolants (`Definition 2` and `Proposition 3`) -/

/-- All variable identifiers occurring in a CNF `phi : QCNF`. -/
def CNF.vars (phi : QCNF) : List Nat :=
  phi.flatMap Clause.vars

/-- Membership in `CNF.vars phi` characterizes variables occurring in some clause of `phi`. -/
theorem mem_cnfVars_iff (phi : QCNF) (v : Nat) :
    Membership.mem (CNF.vars phi) v <->
      Exists fun c : QClause => Membership.mem phi c /\
        Exists fun l : QLit => Membership.mem c l /\ l.var = v := by
  dsimp only [CNF.vars]
  rw [List.mem_flatMap]
  constructor
  . intro h
    match h with
    | Exists.intro c (And.intro hc hv) =>
      rw [mem_vars_iff] at hv
      exact Exists.intro c (And.intro hc hv)
  . intro h
    match h with
    | Exists.intro c (And.intro hc hv) =>
      exact Exists.intro c (And.intro hc (mem_vars_iff.mpr hv))

/-- Boolean satisfaction evaluation of a propositional CNF `phi : QCNF`. -/
def CNF.eval (rho : Nat -> Bool) (phi : QCNF) : Bool :=
  phi.all (Clause.eval rho)

/-- Propositional satisfiability of a CNF `phi`. -/
def CNF.Sat (phi : QCNF) : Prop :=
  Exists fun rho : Nat -> Bool => CNF.eval rho phi = true

/-- Propositional unsatisfiability of a CNF `phi`. -/
def CNF.Unsat (phi : QCNF) : Prop :=
  forall rho : Nat -> Bool, CNF.eval rho phi = false

/-- Restriction `C|_vs` of a clause `C` to literals whose variable appears in `vs`. -/
def restrictClause (vs : List Nat) (C : QClause) : QClause :=
  C.filter (fun l => vs.contains l.var)

/-- Membership in `restrictClause vs C`. -/
@[simp] theorem mem_restrictClause_iff (vs : List Nat) (C : QClause) (l : QLit) :
    Membership.mem (restrictClause vs C) l <->
      Membership.mem C l /\ Membership.mem vs l.var := by
  dsimp only [restrictClause]
  rw [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]

/-- If `C` belongs to `phi`, then `restrictClause (CNF.vars phi) C = C`. -/
theorem restrictClause_self_of_mem {phi : QCNF} {C : QClause} (hC : Membership.mem phi C) :
    restrictClause (CNF.vars phi) C = C := by
  dsimp only [restrictClause]
  apply List.filter_eq_self.mpr
  intro l hl
  rw [List.contains_eq_mem, decide_eq_true_eq, mem_cnfVars_iff]
  exact Exists.intro C (And.intro hC (Exists.intro l (And.intro hl rfl)))

/-- **Definition 2 (Partial Interpolant):** A reverse partial interpolant between `phi` and
`psi` for clause `C` is a circuit `I = (nodes, out)` using only shared variables
`var(phi) cap var(psi)` such that `phi |= C|_phi \/ I` and `psi |= C|_psi \/ not I`. -/
def IsPartialInterpolant (phi psi : QCNF) (C : QClause) (nodes : List Gate) (out : Nat) : Prop :=
  GateVarsIn nodes (fun v => Membership.mem (CNF.vars phi) v /\ Membership.mem (CNF.vars psi) v) out /\
    (forall rho : Nat -> Bool, CNF.eval rho phi = true ->
      (restrictClause (CNF.vars phi) C).eval rho = true \/ evalNode nodes rho out = true) /\
    (forall rho : Nat -> Bool, CNF.eval rho psi = true ->
      (restrictClause (CNF.vars psi) C).eval rho = true \/ evalNode nodes rho out = false)

/-- **Definition 2 (Interpolant):** A reverse interpolant between `phi` and `psi`
(`C = []` specialization of `IsPartialInterpolant`). -/
def IsInterpolant (phi psi : QCNF) (nodes : List Gate) (out : Nat) : Prop :=
  IsPartialInterpolant phi psi [] nodes out

/-- **Proposition 3:** When `phi /\ psi` is unsatisfiable, a circuit `I` over shared
variables `var(phi) cap var(psi)` is an interpolant between `phi` and `psi` iff
`I(tau) = 0 -> UNSAT(phi /\ tau|_shared)` and `I(tau) = 1 -> UNSAT(psi /\ tau|_shared)`. -/
theorem prop3_interpolant_iff (phi psi : QCNF) (nodes : List Gate) (out : Nat)
    (hvars : GateVarsIn nodes
      (fun v => Membership.mem (CNF.vars phi) v /\ Membership.mem (CNF.vars psi) v) out) :
    IsInterpolant phi psi nodes out <->
      (forall tau : Nat -> Bool,
        (evalNode nodes tau out = false ->
          forall rho : Nat -> Bool,
            (forall v : Nat,
              Membership.mem (CNF.vars phi) v /\ Membership.mem (CNF.vars psi) v ->
              rho v = tau v) ->
            CNF.eval rho phi = false) /\
        (evalNode nodes tau out = true ->
          forall rho : Nat -> Bool,
            (forall v : Nat,
              Membership.mem (CNF.vars phi) v /\ Membership.mem (CNF.vars psi) v ->
              rho v = tau v) ->
            CNF.eval rho psi = false)) := by
  constructor
  . intro hi tau
    refine And.intro ?_ ?_
    . intro hfalse rho hagree
      have hc := evalNode_congr hvars hagree
      rw [hfalse] at hc
      cases hphi : CNF.eval rho phi
      . rfl
      . cases hi.2.1 rho hphi with
        | inl hnil => simp [restrictClause, Clause.eval] at hnil
        | inr htrue => rw [htrue] at hc; cases hc
    . intro htrue rho hagree
      have hc := evalNode_congr hvars hagree
      rw [htrue] at hc
      cases hpsi : CNF.eval rho psi
      . rfl
      . cases hi.2.2 rho hpsi with
        | inl hnil => simp [restrictClause, Clause.eval] at hnil
        | inr hfalse => rw [hfalse] at hc; cases hc
  . intro hsem
    refine And.intro hvars (And.intro ?_ ?_)
    . intro rho hphi
      right
      cases he : evalNode nodes rho out
      . exfalso
        have hunsat := (hsem rho).1 he rho (fun _ _ => rfl)
        rw [hphi] at hunsat
        cases hunsat
      . rfl
    . intro rho hpsi
      right
      cases he : evalNode nodes rho out
      . rfl
      . exfalso
        have hunsat := (hsem rho).2 he rho (fun _ _ => rfl)
        rw [hpsi] at hunsat
        cases hunsat

/-! ## Section 3: Symmetric Resolution Interpolation (`Figure 2`, `Theorem 4`, `Lemma 5`) -/

/-- Source formula provenance (`phi` = `left`, `psi` = `right`) for resolution axioms. -/
inductive AxSide where
  -- Axiom clause belongs to the left CNF `phi`.
  | left
  -- Axiom clause belongs to the right CNF `psi`.
  | right
  deriving DecidableEq, Repr

/-- Swap `left` and `right` axiom provenance. -/
def AxSide.flip : AxSide -> AxSide
  | .left => .right
  | .right => .left

/-- Line in a propositional resolution refutation DAG of `phi /\ psi`. -/
inductive ResRefLine where
  -- Axiom leaf from `phi` (`side = .left`) or `psi` (`side = .right`).
  | ax (side : AxSide) (c : QClause)
  -- Binary resolution step on variable `piv` from earlier lines `leftIdx` and `rightIdx`.
  | res (piv : Nat) (c : QClause) (leftIdx rightIdx : Nat)
  deriving DecidableEq, Repr

/-- Conclusion clause of a `ResRefLine`. -/
def ResRefLine.clause : ResRefLine -> QClause
  | .ax _ c => c
  | .res _ c _ _ => c

/-- Swap axiom sides across a `ResRefLine` (`phi <-> psi`). -/
def ResRefLine.flip : ResRefLine -> ResRefLine
  | .ax s c => .ax s.flip c
  | .res piv c l r => .res piv c l r

/-- Sequence of resolution lines forming a DAG refutation of `phi /\ psi`. -/
abbrev ResRefProof := List ResRefLine

/-- Swap axiom sides across all lines of a `ResRefProof`. -/
def ResRefProof.flip (pi : ResRefProof) : ResRefProof :=
  pi.map ResRefLine.flip

/-- Strict propositional resolution step on pivot variable `piv`: `A` contains `+piv`,
`B` contains `-piv`, and `C` is set-equivalent to `(A \ {+piv}) \/ (B \ {-piv})`. -/
def ValidResStep (piv : Nat) (A B C : QClause) : Prop :=
  Membership.mem A { var := piv, pos := true } /\
    Membership.mem B { var := piv, pos := false } /\
    Clause.Eqv C (resolventList { var := piv, pos := true } A B)

/-- Local validity of line `idx` in a `ResRefProof` for `(phi, psi)`. -/
def ResRefProof.ValidAt (phi psi : QCNF) (pi : ResRefProof) (idx : Nat) : ResRefLine -> Prop
  | .ax .left c => Membership.mem phi c
  | .ax .right c => Membership.mem psi c
  | .res piv c li ri =>
    li < idx /\ ri < idx /\
      Exists fun l1 : ResRefLine => Exists fun l2 : ResRefLine =>
        pi[li]? = some l1 /\ pi[ri]? = some l2 /\
          ValidResStep piv l1.clause l2.clause c

/-- Global validity of a `ResRefProof`. -/
def ResRefProof.Valid (phi psi : QCNF) (pi : ResRefProof) : Prop :=
  pi != [] /\
    forall idx : Nat, idx < pi.length ->
      forall line : ResRefLine, pi[idx]? = some line -> pi.ValidAt phi psi idx line

/-- Refutation predicate for `ResRefProof`: valid DAG whose final line is empty. -/
def ResRefProof.Refutes (phi psi : QCNF) (pi : ResRefProof) : Prop :=
  pi.Valid phi psi /\ Exists fun last : ResRefLine => pi.getLast? = some last /\ last.clause = []

/-- Flipping sides preserves validity under swapped `(psi, phi)`. -/
theorem ResRefProof.Valid.flip {phi psi : QCNF} {pi : ResRefProof}
    (hv : pi.Valid phi psi) : pi.flip.Valid psi phi := by
  refine And.intro ?_ ?_
  . cases pi with
    | nil => simp [ResRefProof.Valid] at hv
    | cons _ _ => rfl
  . intro idx hlt line hget
    dsimp only [ResRefProof.flip] at hlt hget
    rw [List.length_map] at hlt
    rw [List.getElem?_map] at hget
    cases hpi : pi[idx]? with
    | none => rw [hpi] at hget; cases hget
    | some line0 =>
      rw [hpi] at hget
      injection hget with hl
      subst hl
      have hv0 := hv.2 idx hlt line0 hpi
      cases line0 with
      | ax s c =>
        cases s <;> exact hv0
      | res piv c li ri =>
        match hv0 with
        | And.intro hli (And.intro hri (Exists.intro l1 (Exists.intro l2
            (And.intro hl1 (And.intro hl2 hstep))))) =>
          refine And.intro hli (And.intro hri
            (Exists.intro l1.flip (Exists.intro l2.flip (And.intro ?_ (And.intro ?_ ?_)))))
          . dsimp only [ResRefProof.flip]; rw [List.getElem?_map, hl1]; rfl
          . dsimp only [ResRefProof.flip]; rw [List.getElem?_map, hl2]; rfl
          . cases l1 <;> cases l2 <;> exact hstep

/-- Single step of the Figure 2 symmetric resolution interpolation system. -/
def symInterpStep (phiVars psiVars : List Nat) (st : Prod (List Gate) (List Nat))
    (line : ResRefLine) : Prod (List Gate) (List Nat) :=
  match line with
  | .ax .left _ =>
    let p := pushGate st.1 (.const false)
    (p.1, st.2 ++ [p.2])
  | .ax .right _ =>
    let p := pushGate st.1 (.const true)
    (p.1, st.2 ++ [p.2])
  | .res piv _ li ri =>
    let o1 := st.2.getD li 0
    let o2 := st.2.getD ri 0
    if phiVars.contains piv && !(psiVars.contains piv) then
      let p := pushGate st.1 (.or o1 o2)
      (p.1, st.2 ++ [p.2])
    else if psiVars.contains piv && !(phiVars.contains piv) then
      let p := pushGate st.1 (.and o1 o2)
      (p.1, st.2 ++ [p.2])
    else
      let p1 := pushGate st.1 (.var piv)
      let p2 := pushGate p1.1 (.neg p1.2)
      let p3 := pushGate p2.1 (.ite p2.2 o1 o2)
      (p3.1, st.2 ++ [p3.2])

/-- Compute the Figure 2 symmetric interpolant `CircDAG` for all lines of `pi`. -/
def symInterpDAG (phi psi : QCNF) (pi : ResRefProof) : CircDAG :=
  let res := pi.foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])
  { nodes := res.1, outputs := [res.2.getLastD 0] }

private theorem cnf_eval_true_mem {phi : QCNF} {rho : Nat -> Bool} (hphi : CNF.eval rho phi = true)
    {C : QClause} (hC : Membership.mem phi C) : C.eval rho = true :=
  (List.all_eq_true.mp hphi) C hC

private theorem clause_true_of_pi_left {phi psi : QCNF} {c : QClause} {nodes : List Gate} {out : Nat}
    {rho : Nat -> Bool} (hpi : IsPartialInterpolant phi psi c nodes out)
    (hphi : CNF.eval rho phi = true) (h0 : evalNode nodes rho out = false) :
    (restrictClause (CNF.vars phi) c).eval rho = true := by
  cases hpi.2.1 rho hphi with | inl h => exact h | inr h1 => rw [h1] at h0; cases h0

private theorem clause_true_of_pi_right {phi psi : QCNF} {c : QClause} {nodes : List Gate} {out : Nat}
    {rho : Nat -> Bool} (hpi : IsPartialInterpolant phi psi c nodes out)
    (hpsi : CNF.eval rho psi = true) (h1 : evalNode nodes rho out = true) :
    (restrictClause (CNF.vars psi) c).eval rho = true := by
  cases hpi.2.2 rho hpsi with | inl h => exact h | inr h0 => rw [h0] at h1; cases h1

private theorem valid_res_step_clauses_vars {phi psi : QCNF} {pi : ResRefProof}
    (hv : pi.Valid phi psi) :
    forall idx : Nat, idx < pi.length ->
      forall line : ResRefLine, pi[idx]? = some line ->
        forall l : QLit, Membership.mem line.clause l ->
          Membership.mem (CNF.vars phi) l.var \/ Membership.mem (CNF.vars psi) l.var := by
  intro idx
  refine nat_strong_ind
    (P := fun k => k < pi.length -> forall line : ResRefLine, pi[k]? = some line ->
      forall l : QLit, Membership.mem line.clause l ->
        Membership.mem (CNF.vars phi) l.var \/ Membership.mem (CNF.vars psi) l.var)
    (fun k ih hk line hget l hl => ?_) idx
  have hvk := hv.2 k hk line hget
  cases line with
  | ax s c =>
    cases s
    . left; rw [mem_cnfVars_iff]
      exact Exists.intro c (And.intro hvk (Exists.intro l (And.intro hl rfl)))
    . right; rw [mem_cnfVars_iff]
      exact Exists.intro c (And.intro hvk (Exists.intro l (And.intro hl rfl)))
  | res piv c li ri =>
    match hvk with
    | And.intro hli (And.intro hri (Exists.intro l1 (Exists.intro l2
        (And.intro hl1 (And.intro hl2 (And.intro _ (And.intro _ heqv))))))) =>
      have hm := (heqv l).mp hl
      rw [mem_resolventList_iff] at hm
      cases hm with
      | inl h1 => exact ih li hli (Nat.lt_trans hli hk) l1 hl1 l h1.1
      | inr h2 => exact ih ri hri (Nat.lt_trans hri hk) l2 hl2 l h2.1

private theorem restrict_resolvent_left {vs : List Nat} {piv : Nat} {c l1 l2 : QClause}
    {rho : Nat -> Bool}
    (heqv : forall l : QLit, Membership.mem c l <->
      Membership.mem (resolventList { var := piv, pos := true } l1 l2) l)
    (hc1 : (restrictClause vs l1).eval rho = true)
    (hn : Not (Membership.mem vs piv) \/ rho piv = false) :
    (restrictClause vs c).eval rho = true := by
  rw [Clause.eval_eq_true_iff] at hc1
  rw [Clause.eval_eq_true_iff]
  match hc1 with
  | Exists.intro l (And.intro hl hlt) =>
    have hl' := (mem_restrictClause_iff vs l1 l).mp hl
    have hne : l = { var := piv, pos := true } -> False := by
      intro heq
      subst heq
      cases hn with
      | inl hnv => exact hnv hl'.2
      | inr hrf => dsimp only [Lit.eval] at hlt; rw [hrf] at hlt; cases hlt
    have hmr : Membership.mem (resolventList { var := piv, pos := true } l1 l2) l :=
      mem_resolventList_iff.mpr (Or.inl (And.intro hl'.1 hne))
    exact Exists.intro l (And.intro
      ((mem_restrictClause_iff vs c l).mpr (And.intro ((heqv l).mpr hmr) hl'.2)) hlt)

private theorem restrict_resolvent_right {vs : List Nat} {piv : Nat} {c l1 l2 : QClause}
    {rho : Nat -> Bool}
    (heqv : forall l : QLit, Membership.mem c l <->
      Membership.mem (resolventList { var := piv, pos := true } l1 l2) l)
    (hc2 : (restrictClause vs l2).eval rho = true)
    (hn : Not (Membership.mem vs piv) \/ rho piv = true) :
    (restrictClause vs c).eval rho = true := by
  rw [Clause.eval_eq_true_iff] at hc2
  rw [Clause.eval_eq_true_iff]
  match hc2 with
  | Exists.intro l (And.intro hl hlt) =>
    have hl' := (mem_restrictClause_iff vs l2 l).mp hl
    have hne : l = ({ var := piv, pos := true } : QLit).neg -> False := by
      intro heq
      subst heq
      cases hn with
      | inl hnv => exact hnv hl'.2
      | inr hrt => dsimp only [Lit.eval, Lit.neg] at hlt; rw [hrt] at hlt; cases hlt
    have hmr : Membership.mem (resolventList { var := piv, pos := true } l1 l2) l :=
      mem_resolventList_iff.mpr (Or.inr (And.intro hl'.1 hne))
    exact Exists.intro l (And.intro
      ((mem_restrictClause_iff vs c l).mpr (And.intro ((heqv l).mpr hmr) hl'.2)) hlt)

private theorem wfNodes_iteNegVar {nodes : List Gate} (hwf : wfNodes nodes)
    (piv : Nat) {o1 o2 : Nat} (ho1 : o1 < nodes.length) (ho2 : o2 < nodes.length) :
    wfNodes (nodes ++ [.var piv, .neg nodes.length, .ite (nodes.length + 1) o1 o2]) := by
  have hw1 : wfNodes (pushGate nodes (.var piv)).1 := wfNodes_pushGate hwf trivial
  have hw2 : wfNodes (pushGate (pushGate nodes (.var piv)).1 (.neg nodes.length)).1 :=
    wfNodes_pushGate hw1 (by dsimp only [Gate.refsBelow, pushGate]; simp)
  have hw3 : wfNodes (pushGate (pushGate (pushGate nodes (.var piv)).1 (.neg nodes.length)).1
      (.ite (nodes.length + 1) o1 o2)).1 :=
    wfNodes_pushGate hw2 (by
      dsimp only [Gate.refsBelow, pushGate]
      refine And.intro (by simp)
        (And.intro (Nat.lt_trans ho1 (by simp)) (Nat.lt_trans ho2 (by simp))))
  simpa [pushGate, List.append_assoc] using hw3

private theorem evalNode_iteNegVar {nodes : List Gate} (hwf : wfNodes nodes) (rho : Nat -> Bool)
    (piv : Nat) {o1 o2 : Nat} (ho1 : o1 < nodes.length) (ho2 : o2 < nodes.length) :
    evalNode (nodes ++ [.var piv, .neg nodes.length, .ite (nodes.length + 1) o1 o2]) rho
      (nodes.length + 2) =
      if !(rho piv) then evalNode nodes rho o1 else evalNode nodes rho o2 := by
  let ext : List Gate := [.var piv, .neg nodes.length, .ite (nodes.length + 1) o1 o2]
  have hite := evalNode_ite (rho := rho) (nodes := nodes ++ ext)
    (idx := nodes.length + 2) (c := nodes.length + 1) (a := o1) (b := o2)
    (by rw [List.getElem?_append_right (by omega)]; simp [ext])
    (by simp) (Nat.lt_of_lt_of_le ho1 (Nat.le_add_right _ _))
    (Nat.lt_of_lt_of_le ho2 (Nat.le_add_right _ _))
  have hneg := evalNode_neg (rho := rho) (nodes := nodes ++ ext)
    (idx := nodes.length + 1) (a := nodes.length)
    (by rw [List.getElem?_append_right (by omega)]; simp [ext]) (by simp)
  have hvar := evalNode_var (rho := rho) (nodes := nodes ++ ext)
    (idx := nodes.length) (v := piv)
    (by rw [List.getElem?_append_right (by omega)]; simp [ext])
  have ha1 := evalNode_append hwf rho ho1 (ext := ext)
  have ha2 := evalNode_append hwf rho ho2 (ext := ext)
  rw [hite, hneg, hvar, ha1, ha2]

private theorem gateVarsIn_iteNegVar (nodes : List Gate) {P : Nat -> Prop} {piv o1 o2 : Nat}
    (hpiv : P piv) (ho1 : GateVarsIn nodes P o1) (ho2 : GateVarsIn nodes P o2) :
    GateVarsIn (nodes ++ [.var piv, .neg nodes.length, .ite (nodes.length + 1) o1 o2]) P
      (nodes.length + 2) := by
  have hv1 : GateVarsIn (pushGate nodes (.var piv)).1 P (pushGate nodes (.var piv)).2 :=
    gateVarsIn_pushGate_var nodes hpiv
  have hv2 : GateVarsIn (pushGate (pushGate nodes (.var piv)).1 (.neg nodes.length)).1 P
      (pushGate (pushGate nodes (.var piv)).1 (.neg nodes.length)).2 :=
    gateVarsIn_pushGate_neg hv1
  have hv3 := gateVarsIn_pushGate_ite hv2 ho1.append.append ho2.append.append
  simpa [pushGate, List.append_assoc] using hv3

private theorem symInterp_prefix_inv (phi psi : QCNF) (pi : ResRefProof) (hv : pi.Valid phi psi) :
    forall k : Nat, k <= pi.length ->
      let st := (pi.take k).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])
      wfNodes st.1 /\ st.2.length = k /\
        forall idx : Nat, idx < k ->
          forall line : ResRefLine, pi[idx]? = some line ->
            Exists fun out : Nat => st.2[idx]? = some out /\
              IsPartialInterpolant phi psi line.clause st.1 out := by
  intro k
  induction k with
  | zero =>
    intro _
    refine And.intro (fun i hi => by simp at hi) (And.intro rfl ?_)
    intro idx hlt; omega
  | succ k ih =>
    intro hkle
    have hk : k < pi.length := by omega
    have ihk := ih (Nat.le_of_lt hk)
    match ihk with
    | And.intro hwf (And.intro hlen hprev) =>
      cases hgetk : pi[k]? with
      | none =>
        have hsome : (pi[k]?).isSome := by simp [hk]
        rw [hgetk] at hsome; cases hsome
      | some linek =>
        have htake : pi.take (k + 1) = pi.take k ++ [linek] := by
          have h1 := List.take_succ_eq_append_getElem hk
          have heq : pi[k] = linek := (List.getElem?_eq_some_iff.mp hgetk).2
          rw [heq] at h1
          exact h1
        let st := (pi.take k).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])
        have hst : wfNodes st.1 /\ st.2.length = k /\
            forall idx : Nat, idx < k ->
              forall line : ResRefLine, pi[idx]? = some line ->
                Exists fun out : Nat => st.2[idx]? = some out /\
                  IsPartialInterpolant phi psi line.clause st.1 out :=
          ih (Nat.le_of_lt hk)
        have hwf : wfNodes st.1 := hst.1
        have hlen : st.2.length = k := hst.2.1
        have hprev := hst.2.2
        have hstep_fold :
            (pi.take (k + 1)).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], []) =
              symInterpStep (CNF.vars phi) (CNF.vars psi) st linek := by
          rw [htake, List.foldl_append]; rfl
        rw [hstep_fold]
        have hvk := hv.2 k hk linek hgetk
        have hprev_lift : forall (ext : List Gate) (newOut : Nat),
            wfNodes (st.1 ++ ext) ->
            IsPartialInterpolant phi psi linek.clause (st.1 ++ ext) newOut ->
            forall idx : Nat, idx < k + 1 ->
              forall line : ResRefLine, pi[idx]? = some line ->
                Exists fun out : Nat => (st.2 ++ [newOut])[idx]? = some out /\
                  IsPartialInterpolant phi psi line.clause (st.1 ++ ext) out := by
          intro ext newOut _ hnew idx hidx line hline
          by_cases hlt : idx < k
          . match hprev idx hlt line hline with
            | Exists.intro o (And.intro ho hpi) =>
              have hget_o : (st.2 ++ [newOut])[idx]? = some o := by
                rw [List.getElem?_append_left (by omega), ho]
              refine Exists.intro o (And.intro hget_o ?_)
              refine And.intro hpi.1.append (And.intro ?_ ?_)
              . intro rho hphi
                cases hpi.2.1 rho hphi with
                | inl hc => exact Or.inl hc
                | inr hval =>
                  right
                  rw [evalNode_append hwf rho hpi.1.lt]
                  exact hval
              . intro rho hpsi
                cases hpi.2.2 rho hpsi with
                | inl hc => exact Or.inl hc
                | inr hval =>
                  right
                  rw [evalNode_append hwf rho hpi.1.lt]
                  exact hval
          . have heq : idx = k := by omega
            rw [heq] at hline
            have hget_n : (st.2 ++ [newOut])[idx]? = some newOut := by
              rw [heq, <- hlen]; simp
            have hline_eq : line = linek := by
              rw [hgetk] at hline; injection hline with h'; exact h'.symm
            rw [hline_eq]
            exact Exists.intro newOut (And.intro hget_n hnew)
        cases linek with
        | ax side c =>
          cases side
          . dsimp only [symInterpStep, pushGate]
            have hwf' : wfNodes (st.1 ++ [.const false]) := wfNodes_pushGate hwf trivial
            refine And.intro hwf' (And.intro (by simp [hlen]) ?_)
            apply hprev_lift [.const false] st.1.length hwf'
            refine And.intro (gateVarsIn_pushGate_const st.1 _ false) (And.intro ?_ ?_)
            . intro rho hphi
              left
              dsimp only [ResRefLine.clause]
              rw [restrictClause_self_of_mem hvk]
              exact cnf_eval_true_mem hphi hvk
            . intro _ _
              right
              exact evalNode_pushGate_const st.1 _ false
          . dsimp only [symInterpStep, pushGate]
            have hwf' : wfNodes (st.1 ++ [.const true]) := wfNodes_pushGate hwf trivial
            refine And.intro hwf' (And.intro (by simp [hlen]) ?_)
            apply hprev_lift [.const true] st.1.length hwf'
            refine And.intro (gateVarsIn_pushGate_const st.1 _ true) (And.intro ?_ ?_)
            . intro _ _
              right
              exact evalNode_pushGate_const st.1 _ true
            . intro rho hpsi
              left
              dsimp only [ResRefLine.clause]
              rw [restrictClause_self_of_mem hvk]
              exact cnf_eval_true_mem hpsi hvk
        | res piv c li ri =>
          match hvk with
          | And.intro hli (And.intro hri (Exists.intro l1 (Exists.intro l2
              (And.intro hl1 (And.intro hl2 (And.intro hmem1 (And.intro hmem2 heqv))))))) =>
            match hprev li hli l1 hl1, hprev ri hri l2 hl2 with
            | Exists.intro o1 (And.intro ho1 hpi1), Exists.intro o2 (And.intro ho2 hpi2) =>
              have hg1 : st.2.getD li 0 = o1 := by simp [List.getD, ho1]
              have hg2 : st.2.getD ri 0 = o2 := by simp [List.getD, ho2]
              have ho1_lt : o1 < st.1.length := hpi1.1.lt
              have ho2_lt : o2 < st.1.length := hpi2.1.lt
              have hpiv_in : Membership.mem (CNF.vars phi) piv \/
                  Membership.mem (CNF.vars psi) piv :=
                valid_res_step_clauses_vars hv li (Nat.lt_trans hli hk) l1 hl1
                  { var := piv, pos := true } hmem1
              dsimp only [symInterpStep]
              rw [hg1, hg2]
              by_cases hphi_only : ((CNF.vars phi).contains piv && !(CNF.vars psi).contains piv) = true
              . rw [ite_true_of hphi_only]
                have hpiv_p : Membership.mem (CNF.vars phi) piv := by
                  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hphi_only
                  exact hphi_only.1
                have hpiv_not_q : Not (Membership.mem (CNF.vars psi) piv) := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                    decide_eq_true_eq, decide_eq_false_iff_not] at hphi_only
                  exact hphi_only.2
                dsimp only [pushGate]
                have hwf' : wfNodes (st.1 ++ [.or o1 o2]) :=
                  wfNodes_pushGate hwf (And.intro ho1_lt ho2_lt)
                refine And.intro hwf' (And.intro (by simp [hlen]) ?_)
                apply hprev_lift [.or o1 o2] st.1.length hwf'
                refine And.intro (gateVarsIn_pushGate_or hpi1.1 hpi2.1) (And.intro ?_ ?_)
                . intro rho hphi
                  have hev_r : evalNode (st.1 ++ [.or o1 o2]) rho st.1.length =
                      (evalNode st.1 rho o1 || evalNode st.1 rho o2) :=
                    evalNode_pushGate_or hwf rho ho1_lt ho2_lt
                  rw [hev_r, Bool.or_eq_true]
                  cases hi1 : evalNode st.1 rho o1
                  . cases hi2 : evalNode st.1 rho o2
                    . left
                      dsimp only [ResRefLine.clause]
                      cases hr : rho piv
                      . exact restrict_resolvent_left heqv (clause_true_of_pi_left hpi1 hphi hi1) (Or.inr hr)
                      . exact restrict_resolvent_right heqv (clause_true_of_pi_left hpi2 hphi hi2) (Or.inr hr)
                    . right; exact Or.inr rfl
                  . right; exact Or.inl rfl
                . intro rho hpsi
                  have hev_r : evalNode (st.1 ++ [.or o1 o2]) rho st.1.length =
                      (evalNode st.1 rho o1 || evalNode st.1 rho o2) :=
                    evalNode_pushGate_or hwf rho ho1_lt ho2_lt
                  rw [hev_r]
                  cases hi1 : evalNode st.1 rho o1
                  . cases hi2 : evalNode st.1 rho o2
                    . right; rfl
                    . left
                      dsimp only [ResRefLine.clause]
                      exact restrict_resolvent_right heqv (clause_true_of_pi_right hpi2 hpsi hi2)
                        (Or.inl hpiv_not_q)
                  . left
                    dsimp only [ResRefLine.clause]
                    exact restrict_resolvent_left heqv (clause_true_of_pi_right hpi1 hpsi hi1)
                      (Or.inl hpiv_not_q)
              . rw [ite_false_of hphi_only]
                by_cases hpsi_only : ((CNF.vars psi).contains piv && !(CNF.vars phi).contains piv) = true
                . rw [ite_true_of hpsi_only]
                  have hpiv_not_p : Not (Membership.mem (CNF.vars phi) piv) := by
                    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                      decide_eq_true_eq, decide_eq_false_iff_not] at hpsi_only
                    exact hpsi_only.2
                  dsimp only [pushGate]
                  have hwf' : wfNodes (st.1 ++ [.and o1 o2]) :=
                    wfNodes_pushGate hwf (And.intro ho1_lt ho2_lt)
                  refine And.intro hwf' (And.intro (by simp [hlen]) ?_)
                  apply hprev_lift [.and o1 o2] st.1.length hwf'
                  refine And.intro (gateVarsIn_pushGate_and hpi1.1 hpi2.1) (And.intro ?_ ?_)
                  . intro rho hphi
                    have hev_r : evalNode (st.1 ++ [.and o1 o2]) rho st.1.length =
                        (evalNode st.1 rho o1 && evalNode st.1 rho o2) :=
                      evalNode_pushGate_and hwf rho ho1_lt ho2_lt
                    rw [hev_r]
                    cases hi1 : evalNode st.1 rho o1
                    . left
                      dsimp only [ResRefLine.clause]
                      exact restrict_resolvent_left heqv (clause_true_of_pi_left hpi1 hphi hi1)
                        (Or.inl hpiv_not_p)
                    . cases hi2 : evalNode st.1 rho o2
                      . left
                        dsimp only [ResRefLine.clause]
                        exact restrict_resolvent_right heqv (clause_true_of_pi_left hpi2 hphi hi2)
                          (Or.inl hpiv_not_p)
                      . right; rfl
                  . intro rho hpsi
                    have hev_r : evalNode (st.1 ++ [.and o1 o2]) rho st.1.length =
                        (evalNode st.1 rho o1 && evalNode st.1 rho o2) :=
                      evalNode_pushGate_and hwf rho ho1_lt ho2_lt
                    rw [hev_r]
                    cases hi1 : evalNode st.1 rho o1
                    . right; rfl
                    . cases hi2 : evalNode st.1 rho o2
                      . right; rfl
                      . left
                        dsimp only [ResRefLine.clause]
                        cases hr : rho piv
                        . exact restrict_resolvent_left heqv (clause_true_of_pi_right hpi1 hpsi hi1) (Or.inr hr)
                        . exact restrict_resolvent_right heqv (clause_true_of_pi_right hpi2 hpsi hi2) (Or.inr hr)
                . rw [ite_false_of hpsi_only]
                  have hpiv_both : Membership.mem (CNF.vars phi) piv /\
                      Membership.mem (CNF.vars psi) piv := by
                    cases hpiv_in with
                    | inl hp =>
                      refine And.intro hp ?_
                      cases hq : (CNF.vars psi).contains piv
                      . exfalso; apply hphi_only
                        rw [Bool.and_eq_true, Bool.not_eq_true', hq, List.contains_eq_mem, decide_eq_true_eq]
                        exact And.intro hp rfl
                      . rw [List.contains_eq_mem, decide_eq_true_eq] at hq; exact hq
                    | inr hq =>
                      refine And.intro ?_ hq
                      cases hp : (CNF.vars phi).contains piv
                      . exfalso; apply hpsi_only
                        rw [Bool.and_eq_true, Bool.not_eq_true', hp, List.contains_eq_mem, decide_eq_true_eq]
                        exact And.intro hq rfl
                      . rw [List.contains_eq_mem, decide_eq_true_eq] at hp; exact hp
                  have hwf3 : wfNodes (st.1 ++ [.var piv, .neg st.1.length,
                      .ite (st.1.length + 1) o1 o2]) :=
                    wfNodes_iteNegVar hwf piv ho1_lt ho2_lt
                  have hv_ite : GateVarsIn
                      (st.1 ++ [.var piv, .neg st.1.length, .ite (st.1.length + 1) o1 o2])
                      (fun v => Membership.mem (CNF.vars phi) v /\ Membership.mem (CNF.vars psi) v)
                      (st.1.length + 2) :=
                    gateVarsIn_iteNegVar st.1 hpiv_both hpi1.1 hpi2.1
                  have heval_ite : forall rho : Nat -> Bool,
                      evalNode (st.1 ++ [.var piv, .neg st.1.length,
                          .ite (st.1.length + 1) o1 o2]) rho (st.1.length + 2) =
                        if !(rho piv) then evalNode st.1 rho o1 else evalNode st.1 rho o2 :=
                    fun rho => evalNode_iteNegVar hwf rho piv ho1_lt ho2_lt
                  have hstep_full :
                      (let p1 := pushGate st.1 (.var piv)
                       let p2 := pushGate p1.1 (.neg p1.2)
                       let p3 := pushGate p2.1 (.ite p2.2 o1 o2)
                       (p3.1, st.2 ++ [p3.2])) =
                      (st.1 ++ [.var piv, .neg st.1.length, .ite (st.1.length + 1) o1 o2],
                       st.2 ++ [st.1.length + 2]) := by
                    dsimp only [pushGate]; simp [List.append_assoc]
                  rw [hstep_full]
                  refine And.intro hwf3 (And.intro (by simp [hlen]) ?_)
                  apply hprev_lift [.var piv, .neg st.1.length, .ite (st.1.length + 1) o1 o2]
                    (st.1.length + 2) hwf3
                  refine And.intro hv_ite (And.intro ?_ ?_)
                  . intro rho hphi
                    rw [heval_ite rho]
                    cases hr : rho piv
                    . simp only [Bool.not_false, ite_true]
                      cases hi1 : evalNode st.1 rho o1
                      . left; dsimp only [ResRefLine.clause]
                        exact restrict_resolvent_left heqv (clause_true_of_pi_left hpi1 hphi hi1) (Or.inr hr)
                      . right; rfl
                    . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                      cases hi2 : evalNode st.1 rho o2
                      . left; dsimp only [ResRefLine.clause]
                        exact restrict_resolvent_right heqv (clause_true_of_pi_left hpi2 hphi hi2) (Or.inr hr)
                      . right; rfl
                  . intro rho hpsi
                    rw [heval_ite rho]
                    cases hr : rho piv
                    . simp only [Bool.not_false, ite_true]
                      cases hi1 : evalNode st.1 rho o1
                      . right; rfl
                      . left; dsimp only [ResRefLine.clause]
                        exact restrict_resolvent_left heqv (clause_true_of_pi_right hpi1 hpsi hi1) (Or.inr hr)
                    . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                      cases hi2 : evalNode st.1 rho o2
                      . right; rfl
                      . left; dsimp only [ResRefLine.clause]
                        exact restrict_resolvent_right heqv (clause_true_of_pi_right hpi2 hpsi hi2) (Or.inr hr)

/-- **Theorem 4 (Inline, `0`-BB):** For any valid resolution refutation `pi` of `phi /\ psi`,
`symInterpDAG phi psi pi` constructs a valid `CircDAG` whose output is a reverse
interpolant between `phi` and `psi`. -/
theorem thm4_symInterp_interpolant (phi psi : QCNF) (pi : ResRefProof)
    (href : pi.Refutes phi psi) :
    (symInterpDAG phi psi pi).wf /\
      IsInterpolant phi psi (symInterpDAG phi psi pi).nodes
        ((symInterpDAG phi psi pi).outputs.getD 0 0) := by
  match href with
  | And.intro hv (Exists.intro last (And.intro hlast hcl)) =>
  have hlen : 0 < pi.length := by
    cases pi with
    | nil => simp [ResRefProof.Valid] at hv
    | cons _ _ => simp
  have hinv := symInterp_prefix_inv phi psi pi hv pi.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  match hinv with
  | And.intro hwf (And.intro hslen hlines) =>
    have hget : pi[pi.length - 1]? = some last := by
      rw [List.getLast?_eq_getElem?] at hlast
      exact hlast
    match hlines (pi.length - 1) (Nat.sub_lt hlen (by omega)) last hget with
    | Exists.intro out (And.intro hout hpi) =>
      have hlast_out :
          (pi.foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])).2.getLastD 0 = out := by
        cases hxs : (pi.foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])).2 with
        | nil => rw [hxs] at hslen; simp at hslen; omega
        | cons a as =>
          rw [hxs] at hout hslen
          have hge : (a :: as)[(a :: as).length - 1] = out := by
            rw [<- hslen] at hout
            exact (List.getElem?_eq_some_iff.mp hout).2
          dsimp only [List.getLastD]
          rw [List.getLast_eq_getElem]
          exact hge
      dsimp only [symInterpDAG]
      rw [hlast_out]
      rw [hcl] at hpi
      refine And.intro (And.intro hwf ?_) hpi
      intro o ho
      rw [List.mem_singleton] at ho
      subst ho
      exact hpi.1.lt

private theorem symInterpStep_both (phiVars psiVars : List Nat)
    (st : Prod (List Gate) (List Nat)) (piv : Nat) (c : QClause) (li ri : Nat)
    (h1 : (phiVars.contains piv && !(psiVars.contains piv)) = false)
    (h2 : (psiVars.contains piv && !(phiVars.contains piv)) = false) :
    symInterpStep phiVars psiVars st (.res piv c li ri) =
      (st.1 ++ [.var piv, .neg st.1.length,
        .ite (st.1.length + 1) (st.2.getD li 0) (st.2.getD ri 0)],
       st.2 ++ [st.1.length + 2]) := by
  dsimp only [symInterpStep, pushGate]
  rw [h1, h2]
  simp [List.append_assoc]

private theorem symInterp_flip_prefix_inv (phi psi : QCNF) (pi : ResRefProof)
    (hv : pi.Valid phi psi) (rho : Nat -> Bool) :
    forall k : Nat, k <= pi.length ->
      let st1 := (pi.take k).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])
      let st2 := (pi.flip.take k).foldl (symInterpStep (CNF.vars psi) (CNF.vars phi)) ([], [])
      wfNodes st1.1 /\ wfNodes st2.1 /\ st1.2.length = k /\ st2.2.length = k /\
        forall idx : Nat, idx < k ->
          Exists fun o1 : Nat => Exists fun o2 : Nat =>
            st1.2[idx]? = some o1 /\ st2.2[idx]? = some o2 /\
            o1 < st1.1.length /\ o2 < st2.1.length /\
            evalNode st1.1 rho o1 = !(evalNode st2.1 rho o2) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine And.intro (fun i hi => by simp at hi)
      (And.intro (fun i hi => by simp at hi)
        (And.intro rfl (And.intro rfl ?_)))
    intro idx hlt; omega
  | succ k ih =>
    intro hkle
    have hk : k < pi.length := by omega
    let st1 := (pi.take k).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])
    let st2 := (pi.flip.take k).foldl (symInterpStep (CNF.vars psi) (CNF.vars phi)) ([], [])
    have hih : wfNodes st1.1 /\ wfNodes st2.1 /\ st1.2.length = k /\ st2.2.length = k /\
        forall idx : Nat, idx < k ->
          Exists fun o1 : Nat => Exists fun o2 : Nat =>
            st1.2[idx]? = some o1 /\ st2.2[idx]? = some o2 /\
            o1 < st1.1.length /\ o2 < st2.1.length /\
            evalNode st1.1 rho o1 = !(evalNode st2.1 rho o2) :=
      ih (Nat.le_of_lt hk)
    have hwf1 : wfNodes st1.1 := hih.1
    have hwf2 : wfNodes st2.1 := hih.2.1
    have hlen1 : st1.2.length = k := hih.2.2.1
    have hlen2 : st2.2.length = k := hih.2.2.2.1
    have hprev := hih.2.2.2.2
    cases hgetk : pi[k]? with
    | none =>
      have hsome : (pi[k]?).isSome := by simp [hk]
      rw [hgetk] at hsome; cases hsome
    | some linek =>
        have hlinek : pi[k] = linek := (List.getElem?_eq_some_iff.mp hgetk).2
        have hk_flip : k < pi.flip.length := by
          dsimp only [ResRefProof.flip]; rw [List.length_map]; exact hk
        have hget_flip : pi.flip[k]? = some linek.flip := by
          dsimp only [ResRefProof.flip]; rw [List.getElem?_map, hgetk]; rfl
        have hlinek_flip : pi.flip[k] = linek.flip := (List.getElem?_eq_some_iff.mp hget_flip).2
        have htake1 : pi.take (k + 1) = pi.take k ++ [linek] := by
          have h1 := List.take_succ_eq_append_getElem hk; rw [hlinek] at h1; exact h1
        have htake2 : pi.flip.take (k + 1) = pi.flip.take k ++ [linek.flip] := by
          have h1 := List.take_succ_eq_append_getElem hk_flip; rw [hlinek_flip] at h1; exact h1
        have hf1 : (pi.take (k + 1)).foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], []) =
            symInterpStep (CNF.vars phi) (CNF.vars psi) st1 linek := by
          rw [htake1, List.foldl_append]; rfl
        have hf2 : (pi.flip.take (k + 1)).foldl (symInterpStep (CNF.vars psi) (CNF.vars phi)) ([], []) =
            symInterpStep (CNF.vars psi) (CNF.vars phi) st2 linek.flip := by
          rw [htake2, List.foldl_append]; rfl
        rw [hf1, hf2]
        have hvk := hv.2 k hk linek hgetk
        have hfinish : forall (ext1 ext2 : List Gate) (n1 n2 : Nat),
            wfNodes (st1.1 ++ ext1) -> wfNodes (st2.1 ++ ext2) ->
            n1 < (st1.1 ++ ext1).length -> n2 < (st2.1 ++ ext2).length ->
            evalNode (st1.1 ++ ext1) rho n1 = !(evalNode (st2.1 ++ ext2) rho n2) ->
            wfNodes (st1.1 ++ ext1) /\ wfNodes (st2.1 ++ ext2) /\
              (st1.2 ++ [n1]).length = k + 1 /\ (st2.2 ++ [n2]).length = k + 1 /\
              forall idx : Nat, idx < k + 1 ->
                Exists fun o1 : Nat => Exists fun o2 : Nat =>
                  (st1.2 ++ [n1])[idx]? = some o1 /\ (st2.2 ++ [n2])[idx]? = some o2 /\
                  o1 < (st1.1 ++ ext1).length /\ o2 < (st2.1 ++ ext2).length /\
                  evalNode (st1.1 ++ ext1) rho o1 = !(evalNode (st2.1 ++ ext2) rho o2) := by
          intro ext1 ext2 n1 n2 hw1' hw2' hn1 hn2 hev
          refine And.intro hw1' (And.intro hw2'
            (And.intro (by simp [hlen1]) (And.intro (by simp [hlen2]) ?_)))
          intro idx hidx
          by_cases hlt : idx < k
          . match hprev idx hlt with
            | Exists.intro o1 (Exists.intro o2 (And.intro ho1 (And.intro ho2
                (And.intro hl1 (And.intro hl2 heq))))) =>
              refine Exists.intro o1 (Exists.intro o2
                (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
              . rw [List.getElem?_append_left (by omega), ho1]
              . rw [List.getElem?_append_left (by omega), ho2]
              . rw [List.length_append]; exact Nat.lt_of_lt_of_le hl1 (Nat.le_add_right _ _)
              . rw [List.length_append]; exact Nat.lt_of_lt_of_le hl2 (Nat.le_add_right _ _)
              . rw [evalNode_append hwf1 rho hl1, evalNode_append hwf2 rho hl2]; exact heq
          . have heq : idx = k := by omega
            rw [heq]
            refine Exists.intro n1 (Exists.intro n2
              (And.intro ?_ (And.intro ?_ (And.intro hn1 (And.intro hn2 hev)))))
            . rw [<- hlen1]; simp
            . rw [<- hlen2]; simp
        cases linek with
        | ax side c =>
          cases side
          . dsimp only [ResRefLine.flip, AxSide.flip, symInterpStep, pushGate]
            apply hfinish [.const false] [.const true] st1.1.length st2.1.length
            . exact wfNodes_pushGate hwf1 trivial
            . exact wfNodes_pushGate hwf2 trivial
            . simp
            . simp
            . have h1 := evalNode_pushGate_const st1.1 rho false
              have h2 := evalNode_pushGate_const st2.1 rho true
              dsimp only [pushGate] at h1 h2
              rw [h1, h2]; rfl
          . dsimp only [ResRefLine.flip, AxSide.flip, symInterpStep, pushGate]
            apply hfinish [.const true] [.const false] st1.1.length st2.1.length
            . exact wfNodes_pushGate hwf1 trivial
            . exact wfNodes_pushGate hwf2 trivial
            . simp
            . simp
            . have h1 := evalNode_pushGate_const st1.1 rho true
              have h2 := evalNode_pushGate_const st2.1 rho false
              dsimp only [pushGate] at h1 h2
              rw [h1, h2]; rfl
        | res piv c li ri =>
          match hvk with
          | And.intro hli (And.intro hri _) =>
            match hprev li hli, hprev ri hri with
            | Exists.intro o1a (Exists.intro o1b (And.intro ho1a (And.intro ho1b
                (And.intro hl1a (And.intro hl1b heq1))))),
              Exists.intro o2a (Exists.intro o2b (And.intro ho2a (And.intro ho2b
                (And.intro hl2a (And.intro hl2b heq2))))) =>
              have hg1a : st1.2.getD li 0 = o1a := by simp [List.getD, ho1a]
              have hg1b : st2.2.getD li 0 = o1b := by simp [List.getD, ho1b]
              have hg2a : st1.2.getD ri 0 = o2a := by simp [List.getD, ho2a]
              have hg2b : st2.2.getD ri 0 = o2b := by simp [List.getD, ho2b]
              dsimp only [ResRefLine.flip]
              cases hc1 : (CNF.vars phi).contains piv && !(CNF.vars psi).contains piv
              . cases hc2 : (CNF.vars psi).contains piv && !(CNF.vars phi).contains piv
                . rw [symInterpStep_both (CNF.vars phi) (CNF.vars psi) st1 piv c li ri hc1 hc2]
                  rw [symInterpStep_both (CNF.vars psi) (CNF.vars phi) st2 piv c li ri hc2 hc1]
                  rw [hg1a, hg2a, hg1b, hg2b]
                  let ext1 : List Gate :=
                    [.var piv, .neg st1.1.length, .ite (st1.1.length + 1) o1a o2a]
                  let ext2 : List Gate :=
                    [.var piv, .neg st2.1.length, .ite (st2.1.length + 1) o1b o2b]
                  have hwf1_3 : wfNodes (st1.1 ++ ext1) := wfNodes_iteNegVar hwf1 piv hl1a hl2a
                  have hwf2_3 : wfNodes (st2.1 ++ ext2) := wfNodes_iteNegVar hwf2 piv hl1b hl2b
                  apply hfinish ext1 ext2 (st1.1.length + 2) (st2.1.length + 2)
                    hwf1_3 hwf2_3 (by simp [ext1]) (by simp [ext2])
                  have hev1 : evalNode (st1.1 ++ ext1) rho (st1.1.length + 2) =
                      if !(rho piv) then evalNode st1.1 rho o1a else evalNode st1.1 rho o2a :=
                    evalNode_iteNegVar hwf1 rho piv hl1a hl2a
                  have hev2 : evalNode (st2.1 ++ ext2) rho (st2.1.length + 2) =
                      if !(rho piv) then evalNode st2.1 rho o1b else evalNode st2.1 rho o2b :=
                    evalNode_iteNegVar hwf2 rho piv hl1b hl2b
                  rw [hev1, hev2, heq1, heq2]
                  cases rho piv <;> simp
                . dsimp only [symInterpStep]
                  rw [hg1a, hg2a, hg1b, hg2b]
                  simp only [hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
                  dsimp only [pushGate]
                  apply hfinish [.and o1a o2a] [.or o1b o2b] st1.1.length st2.1.length
                  . exact wfNodes_pushGate hwf1 (And.intro hl1a hl2a)
                  . exact wfNodes_pushGate hwf2 (And.intro hl1b hl2b)
                  . simp
                  . simp
                  . have h1a : evalNode (st1.1 ++ [.and o1a o2a]) rho st1.1.length =
                        (evalNode st1.1 rho o1a && evalNode st1.1 rho o2a) :=
                      evalNode_pushGate_and hwf1 rho hl1a hl2a
                    have h2b : evalNode (st2.1 ++ [.or o1b o2b]) rho st2.1.length =
                        (evalNode st2.1 rho o1b || evalNode st2.1 rho o2b) :=
                      evalNode_pushGate_or hwf2 rho hl1b hl2b
                    rw [h1a, h2b, heq1, heq2]
                    cases evalNode st2.1 rho o1b <;> cases evalNode st2.1 rho o2b <;> rfl
              . dsimp only [symInterpStep]
                rw [hg1a, hg2a, hg1b, hg2b]
                have hc2 : ((CNF.vars psi).contains piv && !(CNF.vars phi).contains piv) = false := by
                  rw [Bool.and_eq_true, Bool.not_eq_true'] at hc1
                  rw [hc1.2, Bool.false_and]
                simp only [hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
                dsimp only [pushGate]
                apply hfinish [.or o1a o2a] [.and o1b o2b] st1.1.length st2.1.length
                . exact wfNodes_pushGate hwf1 (And.intro hl1a hl2a)
                . exact wfNodes_pushGate hwf2 (And.intro hl1b hl2b)
                . simp
                . simp
                . have h1a : evalNode (st1.1 ++ [.or o1a o2a]) rho st1.1.length =
                      (evalNode st1.1 rho o1a || evalNode st1.1 rho o2a) :=
                    evalNode_pushGate_or hwf1 rho hl1a hl2a
                  have h2b : evalNode (st2.1 ++ [.and o1b o2b]) rho st2.1.length =
                      (evalNode st2.1 rho o1b && evalNode st2.1 rho o2b) :=
                    evalNode_pushGate_and hwf2 rho hl1b hl2b
                  rw [h1a, h2b, heq1, heq2]
                  cases evalNode st2.1 rho o1b <;> cases evalNode st2.1 rho o2b <;> rfl

/-- **Lemma 5 (`[21]`):** The Figure 2 symmetric interpolation system satisfies
`I(phi, psi) <-> not I(psi, phi)`. -/
theorem lem5_symInterp_symmetric (phi psi : QCNF) (pi : ResRefProof) (hv : pi.Valid phi psi)
    (rho : Nat -> Bool) :
    evalNode (symInterpDAG phi psi pi).nodes rho ((symInterpDAG phi psi pi).outputs.getD 0 0) =
      !(evalNode (symInterpDAG psi phi pi.flip).nodes rho
        ((symInterpDAG psi phi pi.flip).outputs.getD 0 0)) := by
  have hlen : 0 < pi.length := by
    cases pi with
    | nil => simp [ResRefProof.Valid] at hv
    | cons _ _ => simp
  have hinv := symInterp_flip_prefix_inv phi psi pi hv rho pi.length (Nat.le_refl _)
  have hfl : pi.length = pi.flip.length := by dsimp only [ResRefProof.flip]; rw [List.length_map]
  have htake_flip : pi.flip.take pi.length = pi.flip := by
    rw [hfl]; exact List.take_length
  rw [List.take_length, htake_flip] at hinv
  match hinv with
  | And.intro _ (And.intro _ (And.intro hsl1 (And.intro hsl2 hlines))) =>
    match hlines (pi.length - 1) (Nat.sub_lt hlen (by omega)) with
    | Exists.intro o1 (Exists.intro o2 (And.intro ho1 (And.intro ho2
        (And.intro _ (And.intro _ heq))))) =>
      have hg1 :
          (pi.foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])).2.getLastD 0 = o1 := by
        cases hxs : (pi.foldl (symInterpStep (CNF.vars phi) (CNF.vars psi)) ([], [])).2 with
        | nil => rw [hxs] at hsl1; simp at hsl1; omega
        | cons a as =>
          rw [hxs] at ho1 hsl1
          dsimp only [List.getLastD]; rw [List.getLast_eq_getElem]
          rw [<- hsl1] at ho1; exact (List.getElem?_eq_some_iff.mp ho1).2
      have hg2 :
          (pi.flip.foldl (symInterpStep (CNF.vars psi) (CNF.vars phi)) ([], [])).2.getLastD 0 = o2 := by
        cases hxs : (pi.flip.foldl (symInterpStep (CNF.vars psi) (CNF.vars phi)) ([], [])).2 with
        | nil => rw [hxs] at hsl2; simp at hsl2; omega
        | cons a as =>
          rw [hxs] at ho2 hsl2
          dsimp only [List.getLastD]; rw [List.getLast_eq_getElem]
          rw [<- hsl2] at ho2; exact (List.getElem?_eq_some_iff.mp ho2).2
      dsimp only [symInterpDAG]
      rw [hg1, hg2]
      exact heq

/-! ## Section 4: Bipartition Interpolation (`Proposition 6`) and Figure 3 Counterexample -/

/-- Filtered slice of `exp(Phi)` retaining universal assignments satisfying predicate `pred`. -/
def expFilter (Phi : QBF) (pred : List Bool -> Bool) : AnnCNF :=
  ((allBoolLists Phi.univCount).filter pred).flatMap (expAtAssign Phi)

/-- Bipartition half `phi_{u_i = p}` of `exp(Phi)` at universal coordinate `i` (`0`-based). -/
def expPart (Phi : QBF) (i : Nat) (p : Bool) : AnnCNF :=
  expFilter Phi (fun sigma => sigma.getD i false == p)

/-- Clause evaluation of `c.toBussClause` under `rho` equals `AnnClause.eval` under `rho o AnnVar.toNat`. -/
theorem annClause_eval_toBussClause_eq (c : AnnClause) (rho : Nat -> Bool) :
    c.toBussClause.eval rho = c.eval (fun av => rho av.toNat) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    dsimp only [AnnClause.toBussClause, Clause.eval, AnnClause.eval] at ih
    dsimp only [AnnClause.toBussClause, Clause.eval, AnnClause.eval]
    rw [List.map_cons, List.any_cons, List.any_cons, ih]
    rfl

/-- CNF evaluation of `phi.toBussCNF` under `rho` equals `AnnCNF.eval` under `rho o AnnVar.toNat`. -/
theorem annCNF_eval_toBussCNF_eq (phi : AnnCNF) (rho : Nat -> Bool) :
    CNF.eval rho phi.toBussCNF = phi.eval (fun av => rho av.toNat) := by
  induction phi with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [CNF.eval, AnnCNF.toBussCNF, AnnCNF.eval] at ih
    dsimp only [CNF.eval, AnnCNF.toBussCNF, AnnCNF.eval]
    rw [List.map_cons, List.all_cons, List.all_cons, annClause_eval_toBussClause_eq, ih]

/-- For an unsatisfiable expansion `exp(Phi)`, any predicate bipartition `(expFilter pred, expFilter !pred)`
is jointly unsatisfiable under every `Nat -> Bool` valuation `rho`. -/
theorem expFilter_bipartition_unsat (Phi : QBF) (pred : List Bool -> Bool)
    (hunsat : (expPhi Phi).Unsat) (rho : Nat -> Bool) :
    CNF.eval rho (expFilter Phi pred).toBussCNF = false \/
      CNF.eval rho (expFilter Phi (fun s => !(pred s))).toBussCNF = false := by
  rw [annCNF_eval_toBussCNF_eq, annCNF_eval_toBussCNF_eq]
  cases hl : (expFilter Phi pred).eval (fun av => rho av.toNat)
  . exact Or.inl rfl
  . cases hr : (expFilter Phi (fun s => !(pred s))).eval (fun av => rho av.toNat)
    . exact Or.inr rfl
    . exfalso
      have hexp : (expPhi Phi).eval (fun av => rho av.toNat) = true := by
        rw [eval_expPhi_eq_true_iff]
        intro sigma hlen C hC hsat
        dsimp only [expFilter, AnnCNF.eval] at hl hr
        rw [List.all_eq_true] at hl hr
        have hinst : Membership.mem (expAtAssign Phi sigma) (instClause Phi sigma C) := by
          dsimp only [expAtAssign]
          rw [List.mem_map]
          exact Exists.intro C (And.intro (List.mem_filter.mpr (And.intro hC (by simp [hsat]))) rfl)
        cases hp : pred sigma
        . apply hr
          rw [List.mem_flatMap]
          exact Exists.intro sigma (And.intro
            (List.mem_filter.mpr (And.intro ((mem_allBoolLists Phi.univCount sigma).mpr hlen)
              (by simp [hp]))) hinst)
        . apply hl
          rw [List.mem_flatMap]
          exact Exists.intro sigma (And.intro
            (List.mem_filter.mpr (And.intro ((mem_allBoolLists Phi.univCount sigma).mpr hlen) hp))
            hinst)
      have hfalse := hunsat (fun av => rho av.toNat)
      rw [hexp] at hfalse
      cases hfalse

/-- Map an `ExpResLine` to a `ResRefLine` relative to universal bipartition predicate `pred`. -/
def ExpResLine.toResRefLine (pred : List Bool -> Bool) : ExpResLine -> ResRefLine
  | .ax _ sigma c => .ax (if pred sigma then .left else .right) c.toBussClause
  | .res piv c li ri => .res piv.toNat c.toBussClause li ri

/-- Map an `ExpResProof` DAG to a `ResRefProof` DAG under bipartition predicate `pred`. -/
def ExpResProof.toResRefProofBy (pred : List Bool -> Bool) (pi : ExpResProof) : ResRefProof :=
  pi.map (ExpResLine.toResRefLine pred)

private theorem toResRefLine_clause (pred : List Bool -> Bool) (l : ExpResLine) :
    (l.toResRefLine pred).clause = l.clause.toBussClause := by
  cases l <;> rfl

private theorem annLit_toBussLit_inj {l1 l2 : AnnLit} (h : l1.toBussLit = l2.toBussLit) :
    l1 = l2 := by
  dsimp only [AnnLit.toBussLit] at h
  injection h with hav hpos
  cases l1; cases l2; dsimp only at hav hpos; rw [AnnVar.toNat_inj hav, hpos]

private theorem mem_toBussClause_iff {c : AnnClause} {l' : QLit} :
    Membership.mem c.toBussClause l' <-> Exists fun l : AnnLit => Membership.mem c l /\ l.toBussLit = l' := by
  dsimp only [AnnClause.toBussClause]
  rw [List.mem_map]

/-- Translation `toResRefProofBy pred` preserves DAG validity between the `pred`/`!pred` expansion halves. -/
theorem ExpResProof.Valid.toResRefProofBy {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    (pred : List Bool -> Bool) :
    (pi.toResRefProofBy pred).Valid
      (expFilter Phi pred).toBussCNF
      (expFilter Phi (fun s => !(pred s))).toBussCNF := by
  refine And.intro ?_ ?_
  . cases pi with
    | nil => simp [ExpResProof.Valid] at hv
    | cons _ _ => rfl
  . intro idx hlt line hget
    dsimp only [ExpResProof.toResRefProofBy] at hlt hget
    rw [List.length_map] at hlt
    rw [List.getElem?_map] at hget
    cases hpi : pi[idx]? with
    | none => rw [hpi] at hget; cases hget
    | some line0 =>
      rw [hpi] at hget; injection hget with hl; subst hl
      have hv0 := hv.2 idx hlt line0 hpi
      cases line0 with
      | ax base sigma c =>
        match hv0 with
        | And.intro hbase (And.intro hslen (And.intro hsat hc)) =>
          dsimp only [ExpResLine.toResRefLine, ResRefProof.ValidAt]
          have hmem_inst : Membership.mem (expAtAssign Phi sigma) (instClause Phi sigma base) := by
            dsimp only [expAtAssign]; rw [List.mem_map]
            exact Exists.intro base (And.intro
              (List.mem_filter.mpr (And.intro hbase (by simp [hsat]))) rfl)
          cases hp : pred sigma
          . simp only [Bool.false_eq_true, ite_false]
            dsimp only [AnnCNF.toBussCNF, expFilter]; rw [List.mem_map]
            refine Exists.intro c (And.intro ?_ rfl); rw [hc, List.mem_flatMap]
            exact Exists.intro sigma (And.intro (List.mem_filter.mpr
              (And.intro ((mem_allBoolLists Phi.univCount sigma).mpr hslen) (by rw [hp]; rfl))) hmem_inst)
          . simp only [ite_true]
            dsimp only [AnnCNF.toBussCNF, expFilter]; rw [List.mem_map]
            refine Exists.intro c (And.intro ?_ rfl); rw [hc, List.mem_flatMap]
            exact Exists.intro sigma (And.intro (List.mem_filter.mpr
              (And.intro ((mem_allBoolLists Phi.univCount sigma).mpr hslen) hp)) hmem_inst)
      | res piv c li ri =>
        match hv0 with
        | And.intro hli (And.intro hri (And.intro _ (And.intro _ (Exists.intro l1 (Exists.intro l2
            (And.intro hl1 (And.intro hl2 (And.intro hm1 (And.intro hm2 heqv))))))))) =>
          dsimp only [ExpResLine.toResRefLine, ResRefProof.ValidAt]
          refine And.intro hli (And.intro hri
            (Exists.intro (l1.toResRefLine pred) (Exists.intro (l2.toResRefLine pred)
              (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
          . dsimp only [ExpResProof.toResRefProofBy]; rw [List.getElem?_map, hl1]; rfl
          . dsimp only [ExpResProof.toResRefProofBy]; rw [List.getElem?_map, hl2]; rfl
          . rw [toResRefLine_clause, mem_toBussClause_iff]
            exact Exists.intro { av := piv, pos := true } (And.intro hm1 rfl)
          . rw [toResRefLine_clause, mem_toBussClause_iff]
            exact Exists.intro { av := piv, pos := false } (And.intro hm2 rfl)
          . rw [toResRefLine_clause, toResRefLine_clause]
            intro l'
            rw [mem_toBussClause_iff, mem_resolventList_iff, mem_toBussClause_iff, mem_toBussClause_iff]
            constructor
            . intro hmem
              match hmem with
              | Exists.intro l (And.intro hl hle) =>
                have ha := (heqv l).mp hl
                simp only [annResolvent, List.mem_append, List.mem_filter, bne_iff_ne] at ha
                cases ha with
                | inl ha1 =>
                  exact Or.inl (And.intro (Exists.intro l (And.intro ha1.1 hle))
                    (fun hb => ha1.2 (annLit_toBussLit_inj (by rw [hle, hb]; rfl))))
                | inr ha2 =>
                  exact Or.inr (And.intro (Exists.intro l (And.intro ha2.1 hle))
                    (fun hb => ha2.2 (annLit_toBussLit_inj (by rw [hle, hb]; rfl))))
            . intro hres
              cases hres with
              | inl hr1 =>
                match hr1 with
                | And.intro (Exists.intro l (And.intro hl1m hle)) hne =>
                  have hin : Membership.mem (annResolvent piv l1.clause l2.clause) l := by
                    simp only [annResolvent, List.mem_append, List.mem_filter, bne_iff_ne]
                    exact Or.inl (And.intro hl1m (fun heq => hne (by rw [<- hle, heq]; rfl)))
                  exact Exists.intro l (And.intro ((heqv l).mpr hin) hle)
              | inr hr2 =>
                match hr2 with
                | And.intro (Exists.intro l (And.intro hl2m hle)) hne =>
                  have hin : Membership.mem (annResolvent piv l1.clause l2.clause) l := by
                    simp only [annResolvent, List.mem_append, List.mem_filter, bne_iff_ne]
                    exact Or.inr (And.intro hl2m (fun heq => hne (by rw [<- hle, heq]; rfl)))
                  exact Exists.intro l (And.intro ((heqv l).mpr hin) hle)

/-- Translation `toResRefProofBy pred` preserves empty-clause refutations across bipartitions. -/
theorem ExpResProof.Refutes.toResRefProofBy {Phi : QBF} {pi : ExpResProof} (href : pi.Refutes Phi)
    (pred : List Bool -> Bool) :
    (pi.toResRefProofBy pred).Refutes
      (expFilter Phi pred).toBussCNF
      (expFilter Phi (fun s => !(pred s))).toBussCNF := by
  match href with
  | And.intro hv (Exists.intro last (And.intro hlast hcl)) =>
    refine And.intro (hv.toResRefProofBy pred) (Exists.intro (last.toResRefLine pred) (And.intro ?_ ?_))
    . dsimp only [ExpResProof.toResRefProofBy]
      rw [List.getLast?_map, hlast]
      rfl
    . cases last with
      | ax _ _ c =>
        dsimp only [ExpResLine.clause] at hcl
        dsimp only [ExpResLine.toResRefLine, ResRefLine.clause]; rw [hcl]; rfl
      | res _ c _ _ =>
        dsimp only [ExpResLine.clause] at hcl
        dsimp only [ExpResLine.toResRefLine, ResRefLine.clause]; rw [hcl]; rfl

/-- Decidable `AnnClause.eqv` checker for concrete `Exp+Res` proof verification. -/
def decAnnClauseEqv (c1 c2 : AnnClause) : Bool :=
  c1.all (fun l => c2.contains l) && c2.all (fun l => c1.contains l)

private theorem annClauseEqv_of_dec {c1 c2 : AnnClause} (h : decAnnClauseEqv c1 c2 = true) :
    AnnClause.eqv c1 c2 := by
  dsimp only [decAnnClauseEqv] at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  intro l
  constructor
  . intro hl
    have hc := h.1 l hl; rw [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hc
  . intro hl
    have hc := h.2 l hl; rw [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hc

/-- Boolean checker for `ExpResProof.ValidAt`. -/
def expResProofValidAtBool (Phi : QBF) (pi : ExpResProof) (idx : Nat) : ExpResLine -> Bool
  | .ax base sigma c =>
    Phi.matrix.contains base && (sigma.length == Phi.univCount) &&
      !(clauseSatByUniv Phi sigma base) && (c == instClause Phi sigma base)
  | .res piv c li ri =>
    decide (li < idx) && decide (ri < idx) &&
      Phi.isExist piv.var && (piv.ann.length == Phi.univBeforeCount piv.var) &&
      match pi[li]?, pi[ri]? with
      | some l1, some l2 =>
        l1.clause.contains { av := piv, pos := true } &&
          l2.clause.contains { av := piv, pos := false } &&
          decAnnClauseEqv c (annResolvent piv l1.clause l2.clause)
      | _, _ => false

/-- Boolean checker for `ExpResProof.Refutes`. -/
def expResProofRefutesBool (Phi : QBF) (pi : ExpResProof) : Bool :=
  !(pi.isEmpty) &&
    (List.range pi.length).all (fun idx =>
      match pi[idx]? with | some line => expResProofValidAtBool Phi pi idx line | none => false) &&
    match pi.getLast? with | some last => last.clause.isEmpty | none => false

/-- Soundness of `expResProofRefutesBool`: acceptance implies `ExpResProof.Refutes Phi pi`. -/
theorem expResProof_refutes_of_bool {Phi : QBF} {pi : ExpResProof}
    (h : expResProofRefutesBool Phi pi = true) : pi.Refutes Phi := by
  dsimp only [expResProofRefutesBool] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  match h with
  | And.intro (And.intro hne hall) hlast =>
    refine And.intro (And.intro ?_ ?_) ?_
    . cases pi with
      | nil => simp at hne
      | cons _ _ => rfl
    . intro idx hlt line hget
      rw [List.all_eq_true] at hall
      have hidx := hall idx (List.mem_range.mpr hlt)
      rw [hget] at hidx
      cases line with
      | ax base sigma c =>
        dsimp only [expResProofValidAtBool] at hidx
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_true_eq, beq_iff_eq] at hidx
        exact And.intro hidx.1.1.1 (And.intro hidx.1.1.2 (And.intro hidx.1.2 hidx.2))
      | res piv c li ri =>
        dsimp only [expResProofValidAtBool] at hidx
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hidx
        cases hl1 : pi[li]? with
        | none => rw [hl1] at hidx; cases hidx.2
        | some l1 =>
          cases hl2 : pi[ri]? with
          | none => rw [hl1, hl2] at hidx; cases hidx.2
          | some l2 =>
            rw [hl1, hl2] at hidx
            simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hidx
            exact And.intro hidx.1.1.1.1 (And.intro hidx.1.1.1.2
              (And.intro hidx.1.1.2 (And.intro hidx.1.2
                (Exists.intro l1 (Exists.intro l2 (And.intro hl1 (And.intro hl2
                  (And.intro hidx.2.1.1 (And.intro hidx.2.1.2 (annClauseEqv_of_dec hidx.2.2))))))))))
    . cases hgl : pi.getLast? with
      | none => rw [hgl] at hlast; cases hlast
      | some last =>
        rw [hgl] at hlast
        dsimp only at hlast
        refine Exists.intro last (And.intro rfl ?_)
        cases hcl : last.clause
        . rfl
        . rw [hcl] at hlast; cases hlast

/-- **Proposition 6:** Given a false QBF (`(expPhi Phi).Unsat`), `expPart Phi i false` and
`expPart Phi i true` are jointly unsatisfiable, and for any interpolant `(nodes, out)` between them
and any valuation `tau`, `expPart Phi i (evalNode nodes tau out)` is unsatisfiable under any `rho`
agreeing with `tau` on the shared variables `var(phi_{not u}) cap var(phi_u)`. -/
theorem prop6_bipartition_interpolant (Phi : QBF) (i : Nat) (hunsat : (expPhi Phi).Unsat)
    {nodes : List Gate} {out : Nat}
    (hi : IsInterpolant (expPart Phi i false).toBussCNF (expPart Phi i true).toBussCNF nodes out)
    (tau : Nat -> Bool) :
    (forall rho : Nat -> Bool,
      CNF.eval rho (expPart Phi i false).toBussCNF = false \/
        CNF.eval rho (expPart Phi i true).toBussCNF = false) /\
    (forall rho : Nat -> Bool,
      (forall v : Nat,
        Membership.mem (CNF.vars (expPart Phi i false).toBussCNF) v /\
          Membership.mem (CNF.vars (expPart Phi i true).toBussCNF) v ->
        rho v = tau v) ->
      CNF.eval rho (expPart Phi i (evalNode nodes tau out)).toBussCNF = false) := by
  refine And.intro ?_ ?_
  . intro rho
    have h1 : expPart Phi i false = expFilter Phi (fun s => !(s.getD i false)) := by
      dsimp only [expPart, expFilter]
      have hf : (fun s : List Bool => s.getD i false == false) = (fun s : List Bool => !(s.getD i false)) := by
        funext s; cases s.getD i false <;> rfl
      rw [hf]
    have h2 : expPart Phi i true = expFilter Phi (fun s => !(!(s.getD i false))) := by
      dsimp only [expPart, expFilter]
      have hf : (fun s : List Bool => s.getD i false == true) = (fun s : List Bool => !(!(s.getD i false))) := by
        funext s; cases s.getD i false <;> rfl
      rw [hf]
    rw [h1, h2]
    exact expFilter_bipartition_unsat Phi (fun s => !(s.getD i false)) hunsat rho
  . intro rho hagree
    have hsem := (prop3_interpolant_iff _ _ _ _ hi.1).mp hi tau
    cases hev : evalNode nodes tau out
    . exact hsem.1 hev rho hagree
    . exact hsem.2 hev rho hagree

/-- Running example QBF `Psi = exists a exists b forall u1 forall u2 exists l . psi` from Figure 3. -/
def psiFig3 : QBF :=
  { pref :=
      [ { q := .exist, var := 0 }, { q := .exist, var := 1 }
      , { q := .univ, var := 2 }, { q := .univ, var := 3 }, { q := .exist, var := 4 } ]
    matrix :=
      [ [{ var := 0, pos := true }, { var := 2, pos := false }, { var := 3, pos := true }]
      , [{ var := 1, pos := true }, { var := 2, pos := true }, { var := 3, pos := false }]
      , [{ var := 0, pos := false }, { var := 2, pos := false },
         { var := 3, pos := false }, { var := 4, pos := true }]
      , [{ var := 1, pos := false }, { var := 2, pos := false },
         { var := 3, pos := false }, { var := 4, pos := false }] ] }

/-- Concrete Figure 3 `Exp+Res` refutation DAG of `psiFig3` (`7` lines). -/
def fig3Proof : ExpResProof :=
  [ .ax [{ var := 0, pos := true }, { var := 2, pos := false }, { var := 3, pos := true }]
        [true, false] [{ av := { var := 0, ann := [] }, pos := true }]
  , .ax [{ var := 0, pos := false }, { var := 2, pos := false },
         { var := 3, pos := false }, { var := 4, pos := true }]
        [true, true]
        [{ av := { var := 0, ann := [] }, pos := false }, { av := { var := 4, ann := [true, true] }, pos := true }]
  , .res { var := 0, ann := [] } [{ av := { var := 4, ann := [true, true] }, pos := true }] 0 1
  , .ax [{ var := 1, pos := true }, { var := 2, pos := true }, { var := 3, pos := false }]
        [false, true] [{ av := { var := 1, ann := [] }, pos := true }]
  , .ax [{ var := 1, pos := false }, { var := 2, pos := false },
         { var := 3, pos := false }, { var := 4, pos := false }]
        [true, true]
        [{ av := { var := 1, ann := [] }, pos := false }, { av := { var := 4, ann := [true, true] }, pos := false }]
  , .res { var := 1, ann := [] } [{ av := { var := 4, ann := [true, true] }, pos := false }] 3 4
  , .res { var := 4, ann := [true, true] } [] 2 5 ]

/-- `fig3Proof` is a valid `Exp+Res` refutation of `psiFig3`. -/
theorem fig3Proof_refutes : fig3Proof.Refutes psiFig3 :=
  expResProof_refutes_of_bool rfl

/-- Naive Figure 2 interpolant of `fig3Proof` for `u1` (`i = 0`) equals `b`. -/
theorem fig3_naive_u1_eq_b (rho : Nat -> Bool) :
    let dag := symInterpDAG (expPart psiFig3 0 false).toBussCNF (expPart psiFig3 0 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 0 false)))
    evalNode dag.nodes rho (dag.outputs.getD 0 0) = rho ({ var := 1, ann := [] } : AnnVar).toNat := by
  let vB := ({ var := 1, ann := [] } : AnnVar).toNat
  let nodes0 : List Gate :=
    [ .const true, .const true, .and 0 1, .const false, .const true
    , .var vB, .neg 5, .ite 6 3 4, .and 2 7 ]
  have hdag : symInterpDAG (expPart psiFig3 0 false).toBussCNF (expPart psiFig3 0 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 0 false))) =
      { nodes := nodes0, outputs := [8] } := rfl
  dsimp only; rw [hdag]
  rw [evalNode_and (by rfl) (by decide) (by decide), evalNode_and (by rfl) (by decide) (by decide),
    evalNode_const (by rfl), evalNode_const (by rfl),
    evalNode_ite (by rfl) (by decide) (by decide) (by decide),
    evalNode_neg (by rfl) (by decide), evalNode_var (by rfl),
    evalNode_const (by rfl), evalNode_const (by rfl)]
  cases rho vB <;> rfl

/-- Naive Figure 2 interpolant of `fig3Proof` for `u2` (`i = 1`) equals `a`. -/
theorem fig3_naive_u2_eq_a (rho : Nat -> Bool) :
    let dag := symInterpDAG (expPart psiFig3 1 false).toBussCNF (expPart psiFig3 1 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 1 false)))
    evalNode dag.nodes rho (dag.outputs.getD 0 0) = rho ({ var := 0, ann := [] } : AnnVar).toNat := by
  let vA := ({ var := 0, ann := [] } : AnnVar).toNat
  let nodes1 : List Gate :=
    [ .const false, .const true, .var vA, .neg 2, .ite 3 0 1
    , .const true, .const true, .and 5 6, .and 4 7 ]
  have hdag : symInterpDAG (expPart psiFig3 1 false).toBussCNF (expPart psiFig3 1 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 1 false))) =
      { nodes := nodes1, outputs := [8] } := rfl
  dsimp only; rw [hdag]
  rw [evalNode_and (by rfl) (by decide) (by decide),
    evalNode_ite (by rfl) (by decide) (by decide) (by decide),
    evalNode_neg (by rfl) (by decide), evalNode_var (by rfl),
    evalNode_const (by rfl), evalNode_const (by rfl),
    evalNode_and (by rfl) (by decide) (by decide),
    evalNode_const (by rfl), evalNode_const (by rfl)]
  cases rho vA <;> rfl

/-- **Figure 3 Naive Counterexample:** The uncoordinated `(b, a)` pair extracted by independent
bipartition interpolation does not refute `psiFig3.matrix` under `(a=false, b=false, u1=false, u2=false, l=true)`. -/
theorem fig3_naive_counterexample :
    let dag1 := symInterpDAG (expPart psiFig3 0 false).toBussCNF (expPart psiFig3 0 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 0 false)))
    let dag2 := symInterpDAG (expPart psiFig3 1 false).toBussCNF (expPart psiFig3 1 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 1 false)))
    Exists fun rho : Nat -> Bool =>
      rho 2 = evalNode dag1.nodes (fun av => rho (decodeAnnVar av).var) (dag1.outputs.getD 0 0) /\
      rho 3 = evalNode dag2.nodes (fun av => rho (decodeAnnVar av).var) (dag2.outputs.getD 0 0) /\
      CNF.eval rho psiFig3.matrix = true := by
  refine Exists.intro (fun v => v == 4) (And.intro ?_ (And.intro ?_ rfl))
  . rw [fig3_naive_u1_eq_b]; rfl
  . rw [fig3_naive_u2_eq_a]; rfl

end PNP.Slivovsky24
