/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07StratificationCore

/-!
# Searchable Graphs, Graph-Walking Pebble Automata, and Lemma 7.1 (Engelfriet-Hoogeboom 2007, Section 7 Core)

This module establishes the zero-Mathlib, zero-black-box foundations for Section 7 (searchable and
`k`-searchable graphs) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Bounded-Degree Locally Injective Edge-Labeled Graphs (Section 7, p. 18):**
   - `LabeledGraph`, `HasEdge`, `GraphFamily`, `relabelNodes`, `NodeLabelInsensitive`,
     `constTuple`, and `gUpdateHead`.
2. **First-Order Logic with `k`-ary Transitive Closure on Graphs (Section 7, p. 19):**
   - `GFormula`, `evalGFormula`, fragments (`GIsFO`, `GIsFunctionalOn`, `GIsFunctional`,
     `GIsDTCOn`, `GIsDTC`, `GIsPosTC`, `GIsPosDTCOn`, `GIsPosDTC`, `GIsNNFPosTC`),
     `toGNNFPosTC`, `gRenameVars`, `gDisjList`, `gConjList`, `gExMany`, `gExK`, `gEx2k`,
     language classes, and the all-zero node-label language `gLangL0` (`formulaL0`).
3. **`k`-Head Graph-Walking Automata with Nested Pebbles and Head-Jumps (Section 7, pp. 18-23):**
   - Unified `GNPWA` model supporting `inmove`, `outmove`, `stay`, `drop`, `retrieve`, and head-jump
     `jump` instructions, together with the `NoJumps` restriction, exact syntactic determinism
     `GNPWA.IsDet`, stack lookup `gStackLookup`, step/reachability semantics, start-node
     independence `StartIndependentOn`, always-halting `GAlwaysHaltsOn`, and searchability
     (`IsGuideOn`, `Searchable`, `KSearchableNoJump`, `KSearchableJump`, monotonicity).
4. **Graph Computation Closure and Canonical Stack Stratification (for Lemma 7.1, p. 19):**
   - Graph McNaughton-Yamada computation closure `gCompClosure` (Parts 1, 2, 3: semi-determinism,
     positive NNF `FO+posTC^k`, and global `FO+posDTC^k`).
   - Canonical stack stratification `gStratify` with 1-step post-`drop` separation, preserving
     `IsDet`, halting configurations, and exact `GAcceptsFrom` acceptance, together with exact
     stack-depth classification of all stratified instructions.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07StratificationCore

namespace PNP.EngelfrietH07SearchableGraphCore

/-! ## Section 1: Bounded-Degree Locally Injective Edge-Labeled Graphs -/

/-- A nonempty finite weakly connected directed graph whose nodes and edges are labeled over
`Fin numSyms`, such that every edge label defines a partial injective function on nodes
(no node has two outgoing edges or two incoming edges with the same label; parallel edges with
distinct labels and self-loops are permitted; Section 7, p. 18). -/
structure LabeledGraph (numSyms : Nat) where
  -- Number of nodes in the finite graph.
  numNodes : Nat
  -- Nonemptiness witness (`0 < numNodes`).
  numNodes_pos : 0 < numNodes
  -- Node labeling function mapping each node to a symbol in `Fin numSyms`.
  nodeLabel : Fin numNodes -> Fin numSyms
  -- Partial outgoing edge map: `outEdge s u = some v` iff there is an `s`-edge from `u` to `v`.
  outEdge : Fin numSyms -> Fin numNodes -> Option (Fin numNodes)
  -- Partial incoming edge map: `inEdge s v = some u` iff there is an `s`-edge from `u` to `v`.
  inEdge : Fin numSyms -> Fin numNodes -> Option (Fin numNodes)
  -- Outgoing and incoming edge maps are exact partial inverses (local injectivity).
  out_in_iff : forall (s : Fin numSyms) (u v : Fin numNodes),
    outEdge s u = some v <-> inEdge s v = some u
  -- Weak connectedness: every pair of nodes is connected by an undirected edge path.
  weaklyConnected : forall u v : Fin numNodes,
    RTC (fun x y => Exists fun s : Fin numSyms => outEdge s x = some y \/ outEdge s y = some x) u v

/-- Every `LabeledGraph numSyms` witnesses `0 < numSyms` via the label of node `0`. -/
theorem LabeledGraph.numSyms_pos {numSyms : Nat} (g : LabeledGraph numSyms) : 0 < numSyms :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (g.nodeLabel (Fin.mk 0 g.numNodes_pos)).isLt

/-- Edge relation `edg_s(u, v)` in a locally injective labeled graph. -/
def HasEdge {numSyms : Nat} (g : LabeledGraph numSyms) (s : Fin numSyms)
    (u v : Fin g.numNodes) : Prop :=
  g.outEdge s u = some v

/-- Outgoing edge uniqueness for a fixed source node and edge label. -/
theorem hasEdge_out_unique {numSyms : Nat} {g : LabeledGraph numSyms} {s : Fin numSyms}
    {u v1 v2 : Fin g.numNodes} (h1 : HasEdge g s u v1) (h2 : HasEdge g s u v2) : v1 = v2 := by
  have heq : some v1 = some v2 := h1.symm.trans h2
  exact Option.some.inj heq

/-- Incoming edge uniqueness for a fixed target node and edge label. -/
theorem hasEdge_in_unique {numSyms : Nat} {g : LabeledGraph numSyms} {s : Fin numSyms}
    {u1 u2 v : Fin g.numNodes} (h1 : HasEdge g s u1 v) (h2 : HasEdge g s u2 v) : u1 = u2 := by
  have hi1 := (g.out_in_iff s u1 v).mp h1
  have hi2 := (g.out_in_iff s u2 v).mp h2
  exact Option.some.inj (hi1.symm.trans hi2)

/-- Equivalent incoming-edge characterization of `HasEdge`. -/
theorem hasEdge_iff_inEdge {numSyms : Nat} (g : LabeledGraph numSyms) (s : Fin numSyms)
    (u v : Fin g.numNodes) : HasEdge g s u v <-> g.inEdge s v = some u :=
  g.out_in_iff s u v

/-- A family of labeled graphs over `Fin numSyms`. -/
abbrev GraphFamily (numSyms : Nat) : Type := LabeledGraph numSyms -> Prop

/-- Relabel the nodes of a labeled graph `g` using `f`, preserving all edges and topology. -/
def relabelNodes {numSyms : Nat} (g : LabeledGraph numSyms)
    (f : Fin g.numNodes -> Fin numSyms) : LabeledGraph numSyms where
  numNodes := g.numNodes
  numNodes_pos := g.numNodes_pos
  nodeLabel := f
  outEdge := g.outEdge
  inEdge := g.inEdge
  out_in_iff := g.out_in_iff
  weaklyConnected := g.weaklyConnected

/-- Relabel every node of `g` to symbol `0`. -/
def relabelAllZero {numSyms : Nat} (g : LabeledGraph numSyms) (h0 : 0 < numSyms) :
    LabeledGraph numSyms :=
  relabelNodes g (fun _ => Fin.mk 0 h0)

/-- Relabel a single node `w` of `g` to symbol `sym`, leaving all other node labels unchanged. -/
def relabelOne {numSyms : Nat} (g : LabeledGraph numSyms) (w : Fin g.numNodes)
    (sym : Fin numSyms) : LabeledGraph numSyms :=
  relabelNodes g (fun v => if v = w then sym else g.nodeLabel v)

/-- Node-label-insensitivity of a graph family (Section 7, p. 23): membership in `F` does not
depend on node labels. -/
def NodeLabelInsensitive {numSyms : Nat} (F : GraphFamily numSyms) : Prop :=
  forall (g : LabeledGraph numSyms) (f : Fin g.numNodes -> Fin numSyms),
    F g -> F (relabelNodes g f)

/-- Constant `k`-tuple `(u, ..., u)` of graph nodes. -/
def constTuple {numSyms : Nat} {g : LabeledGraph numSyms} (k : Nat) (u : Fin g.numNodes) :
    Fin k -> Fin g.numNodes :=
  fun _ => u

/-- Update head `i` of a `k`-tuple `u` to node `w`, preserving all other heads. -/
def gUpdateHead {numSyms k : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (i : Fin k) (w : Fin g.numNodes) : Fin k -> Fin g.numNodes :=
  fun h => if h = i then w else u h

/-- Reading back the updated head after `gUpdateHead`. -/
theorem gUpdateHead_self {numSyms k : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (i : Fin k) (w : Fin g.numNodes) :
    gUpdateHead u i w i = w := by
  unfold gUpdateHead; simp only [ite_true]

/-- Reading an unchanged head after `gUpdateHead`. -/
theorem gUpdateHead_other {numSyms k : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) {i h : Fin k} (hne : Not (h = i)) (w : Fin g.numNodes) :
    gUpdateHead u i w h = u h := by
  unfold gUpdateHead; simp only [hne, ite_false]

/-- Updating head `i` twice overwrites the first update. -/
theorem gUpdateHead_twice {numSyms k : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (i : Fin k) (w1 w2 : Fin g.numNodes) :
    gUpdateHead (gUpdateHead u i w1) i w2 = gUpdateHead u i w2 := by
  funext h; unfold gUpdateHead
  by_cases hh : h = i
  . simp only [hh, ite_true]
  . simp only [hh, ite_false]

/-- Updating head `i` to its current value leaves the tuple unchanged. -/
theorem gUpdateHead_id {numSyms k : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (i : Fin k) :
    gUpdateHead u i (u i) = u := by
  funext h; unfold gUpdateHead
  by_cases hh : h = i
  . subst hh; simp only [ite_true]
  . simp only [hh, ite_false]

/-! ## Section 2: First-Order Logic with `k`-ary Transitive Closure on Graphs -/

/-- Context-indexed syntax of `FO+TC^k` over labeled graphs with alphabet `Fin numSyms`
(Section 7, p. 19: atomic formulas `lab_s(x)`, `edg_s(x, y)`, and `x = y`, with no `anc`). -/
inductive GFormula (numSyms k : Nat) : Nat -> Type where
  -- Logical falsity.
  | ff {n : Nat} : GFormula numSyms k n
  -- Logical truth.
  | tt {n : Nat} : GFormula numSyms k n
  -- Node-label atom `lab_s(x)`.
  | lab {n : Nat} (s : Fin numSyms) (x : Fin n) : GFormula numSyms k n
  -- Directed edge atom `edg_s(x, y)`.
  | edg {n : Nat} (s : Fin numSyms) (x y : Fin n) : GFormula numSyms k n
  -- Node equality atom `x = y`.
  | eq {n : Nat} (x y : Fin n) : GFormula numSyms k n
  -- Boolean negation.
  | neg {n : Nat} (phi : GFormula numSyms k n) : GFormula numSyms k n
  -- Boolean conjunction.
  | conj {n : Nat} (phi psi : GFormula numSyms k n) : GFormula numSyms k n
  -- Boolean disjunction.
  | disj {n : Nat} (phi psi : GFormula numSyms k n) : GFormula numSyms k n
  -- Existential node quantification binding variable `n`.
  | ex {n : Nat} (phi : GFormula numSyms k (n + 1)) : GFormula numSyms k n
  -- Universal node quantification binding variable `n`.
  | all {n : Nat} (phi : GFormula numSyms k (n + 1)) : GFormula numSyms k n
  -- `k`-ary reflexive-transitive closure `(tc(x, y) phi(x, y))(u, v)`.
  | tc {n : Nat} (phi : GFormula numSyms k (n + 2 * k))
      (u v : Fin k -> Fin n) : GFormula numSyms k n

/-- Satisfaction semantics of `GFormula` on a labeled graph `g` under assignment `env`. -/
def evalGFormula {numSyms k : Nat} (g : LabeledGraph numSyms) :
    forall {n : Nat}, GFormula numSyms k n -> (Fin n -> Fin g.numNodes) -> Prop
  | _, .ff, _ => False
  | _, .tt, _ => True
  | _, .lab s x, env => g.nodeLabel (env x) = s
  | _, .edg s x y, env => HasEdge g s (env x) (env y)
  | _, .eq x y, env => env x = env y
  | _, .neg phi, env => Not (evalGFormula g phi env)
  | _, .conj phi psi, env => evalGFormula g phi env /\ evalGFormula g psi env
  | _, .disj phi psi, env => evalGFormula g phi env \/ evalGFormula g psi env
  | _, .ex phi, env => Exists fun w : Fin g.numNodes => evalGFormula g phi (snocEnv env w)
  | _, .all phi, env => forall w : Fin g.numNodes, evalGFormula g phi (snocEnv env w)
  | _, .tc phi u v, env =>
    RTC (fun a b => evalGFormula g phi (append2k env a b)) (fun i => env (u i)) (fun i => env (v i))

/-- Pure first-order fragment (`FO`, no `tc`). -/
def GIsFO {numSyms k : Nat} : forall {n : Nat}, GFormula numSyms k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ => True
  | _, .neg phi => GIsFO phi
  | _, .conj phi psi | _, .disj phi psi => GIsFO phi /\ GIsFO psi
  | _, .ex phi | _, .all phi => GIsFO phi
  | _, .tc _ _ _ => False

/-- Functionality of a `2k`-ary transition formula on a graph family `F`. -/
def GIsFunctionalOn {numSyms k n : Nat} (F : GraphFamily numSyms)
    (phi : GFormula numSyms k (n + 2 * k)) : Prop :=
  forall (g : LabeledGraph numSyms), F g ->
    forall (env : Fin n -> Fin g.numNodes) (a b1 b2 : Fin k -> Fin g.numNodes),
      evalGFormula g phi (append2k env a b1) ->
      evalGFormula g phi (append2k env a b2) ->
      b1 = b2

/-- Global functionality of a `2k`-ary transition formula across all labeled graphs. -/
def GIsFunctional {numSyms k n : Nat} (phi : GFormula numSyms k (n + 2 * k)) : Prop :=
  GIsFunctionalOn (fun _ => True) phi

/-- `FO+DTC^k` fragment relative to a graph family `F`: every `tc` body is functional on `F`. -/
def GIsDTCOn {numSyms k : Nat} (F : GraphFamily numSyms) :
    forall {n : Nat}, GFormula numSyms k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ => True
  | _, .neg phi => GIsDTCOn F phi
  | _, .conj phi psi | _, .disj phi psi => GIsDTCOn F phi /\ GIsDTCOn F psi
  | _, .ex phi | _, .all phi => GIsDTCOn F phi
  | _, .tc phi _ _ => GIsDTCOn F phi /\ GIsFunctionalOn F phi

/-- Global `FO+DTC^k` fragment: every `tc` body is functional on all labeled graphs. -/
def GIsDTC {numSyms k n : Nat} (phi : GFormula numSyms k n) : Prop :=
  GIsDTCOn (fun _ => True) phi

/-- Global functionality implies functionality on any family `F`. -/
theorem gIsFunctional_implies_on {numSyms k n : Nat} {F : GraphFamily numSyms}
    {phi : GFormula numSyms k (n + 2 * k)} (h : GIsFunctional phi) : GIsFunctionalOn F phi :=
  fun g _ => h g trivial

/-- Global `GIsDTC` implies `GIsDTCOn F` for any family `F`. -/
theorem gIsDTC_implies_on {numSyms k : Nat} {F : GraphFamily numSyms} :
    forall {n : Nat} {phi : GFormula numSyms k n}, GIsDTC phi -> GIsDTCOn F phi
  | _, .ff, _ | _, .tt, _ | _, .lab _ _, _ | _, .edg _ _ _, _ | _, .eq _ _, _ => trivial
  | _, .neg phi, h => gIsDTC_implies_on (phi := phi) h
  | _, .conj phi psi, h => And.intro (gIsDTC_implies_on (phi := phi) h.1) (gIsDTC_implies_on (phi := psi) h.2)
  | _, .disj phi psi, h => And.intro (gIsDTC_implies_on (phi := phi) h.1) (gIsDTC_implies_on (phi := psi) h.2)
  | _, .ex phi, h => gIsDTC_implies_on (phi := phi) h
  | _, .all phi, h => gIsDTC_implies_on (phi := phi) h
  | _, .tc phi _ _, h => And.intro (gIsDTC_implies_on (phi := phi) h.1) (gIsFunctional_implies_on h.2)

/-- `GIsFO` implies global `GIsDTC`. -/
theorem gIsFO_implies_isDTC {numSyms k : Nat} :
    forall {n : Nat} {phi : GFormula numSyms k n}, GIsFO phi -> GIsDTC phi
  | _, .ff, _ | _, .tt, _ | _, .lab _ _, _ | _, .edg _ _ _, _ | _, .eq _ _, _ => trivial
  | _, .neg phi, h => gIsFO_implies_isDTC (phi := phi) h
  | _, .conj phi psi, h => And.intro (gIsFO_implies_isDTC (phi := phi) h.1) (gIsFO_implies_isDTC (phi := psi) h.2)
  | _, .disj phi psi, h => And.intro (gIsFO_implies_isDTC (phi := phi) h.1) (gIsFO_implies_isDTC (phi := psi) h.2)
  | _, .ex phi, h => gIsFO_implies_isDTC (phi := phi) h
  | _, .all phi, h => gIsFO_implies_isDTC (phi := phi) h
  | _, .tc _ _ _, h => False.elim h

/-- Positive transitive closure polarity predicate (`FO+posTC^k`). -/
def GIsPosTC {numSyms k : Nat} : Bool -> forall {n : Nat}, GFormula numSyms k n -> Prop
  | _, _, .ff | _, _, .tt | _, _, .lab _ _ | _, _, .edg _ _ _ | _, _, .eq _ _ => True
  | pol, _, .neg phi => GIsPosTC (!pol) phi
  | pol, _, .conj phi psi | pol, _, .disj phi psi => GIsPosTC pol phi /\ GIsPosTC pol psi
  | pol, _, .ex phi | pol, _, .all phi => GIsPosTC pol phi
  | pol, _, .tc phi _ _ => pol = true /\ GIsPosTC true phi

/-- `GIsFO` implies `GIsPosTC pol` for every polarity `pol`. -/
theorem gIsFO_implies_isPosTC {numSyms k : Nat} :
    forall (pol : Bool) {n : Nat} {phi : GFormula numSyms k n}, GIsFO phi -> GIsPosTC pol phi
  | _, _, .ff, _ | _, _, .tt, _ | _, _, .lab _ _, _ | _, _, .edg _ _ _, _ | _, _, .eq _ _, _ => trivial
  | pol, _, .neg phi, h => gIsFO_implies_isPosTC (!pol) (phi := phi) h
  | pol, _, .conj phi psi, h =>
    And.intro (gIsFO_implies_isPosTC pol (phi := phi) h.1) (gIsFO_implies_isPosTC pol (phi := psi) h.2)
  | pol, _, .disj phi psi, h =>
    And.intro (gIsFO_implies_isPosTC pol (phi := phi) h.1) (gIsFO_implies_isPosTC pol (phi := psi) h.2)
  | pol, _, .ex phi, h => gIsFO_implies_isPosTC pol (phi := phi) h
  | pol, _, .all phi, h => gIsFO_implies_isPosTC pol (phi := phi) h
  | _, _, .tc _ _ _, h => False.elim h

/-- Positive deterministic transitive closure fragment relative to `F`. -/
def GIsPosDTCOn {numSyms k n : Nat} (F : GraphFamily numSyms)
    (phi : GFormula numSyms k n) : Prop :=
  GIsDTCOn F phi /\ GIsPosTC true phi

/-- Global positive deterministic transitive closure fragment. -/
def GIsPosDTC {numSyms k n : Nat} (phi : GFormula numSyms k n) : Prop :=
  GIsDTC phi /\ GIsPosTC true phi

/-- Atomic graph formula predicate. -/
def GIsAtom {numSyms k : Nat} : forall {n : Nat}, GFormula numSyms k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ => True
  | _, _ => False

/-- Negation normal form with positive `tc` (`GIsNNFPosTC`): negation appears only on atoms. -/
def GIsNNFPosTC {numSyms k : Nat} : forall {n : Nat}, GFormula numSyms k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ => True
  | _, .neg phi => GIsAtom phi
  | _, .conj phi psi | _, .disj phi psi => GIsNNFPosTC phi /\ GIsNNFPosTC psi
  | _, .ex phi | _, .all phi => GIsNNFPosTC phi
  | _, .tc phi _ _ => GIsNNFPosTC phi

/-- Every `GIsNNFPosTC` formula satisfies `GIsPosTC true`. -/
theorem gIsNNFPosTC_implies_isPosTC {numSyms k : Nat} :
    forall {n : Nat} {phi : GFormula numSyms k n}, GIsNNFPosTC phi -> GIsPosTC true phi
  | _, .ff, _ | _, .tt, _ | _, .lab _ _, _ | _, .edg _ _ _, _ | _, .eq _ _, _ => trivial
  | _, .neg psi, h => by
    cases psi with
    | ff | tt | lab _ _ | edg _ _ _ | eq _ _ => trivial
    | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim h
  | _, .conj phi psi, h =>
    And.intro (gIsNNFPosTC_implies_isPosTC (phi := phi) h.1) (gIsNNFPosTC_implies_isPosTC (phi := psi) h.2)
  | _, .disj phi psi, h =>
    And.intro (gIsNNFPosTC_implies_isPosTC (phi := phi) h.1) (gIsNNFPosTC_implies_isPosTC (phi := psi) h.2)
  | _, .ex phi, h => gIsNNFPosTC_implies_isPosTC (phi := phi) h
  | _, .all phi, h => gIsNNFPosTC_implies_isPosTC (phi := phi) h
  | _, .tc phi _ _, h => And.intro rfl (gIsNNFPosTC_implies_isPosTC (phi := phi) h)

/-- Push negations down to atoms for `FO+posTC^k` formulas. -/
def toGNNFPosTC {numSyms k : Nat} :
    Bool -> forall {n : Nat}, GFormula numSyms k n -> GFormula numSyms k n
  | true, _, .ff => .ff
  | false, _, .ff => .tt
  | true, _, .tt => .tt
  | false, _, .tt => .ff
  | true, _, .lab s x => .lab s x
  | false, _, .lab s x => .neg (.lab s x)
  | true, _, .edg s x y => .edg s x y
  | false, _, .edg s x y => .neg (.edg s x y)
  | true, _, .eq x y => .eq x y
  | false, _, .eq x y => .neg (.eq x y)
  | pol, _, .neg phi => toGNNFPosTC (!pol) phi
  | true, _, .conj phi psi => .conj (toGNNFPosTC true phi) (toGNNFPosTC true psi)
  | false, _, .conj phi psi => .disj (toGNNFPosTC false phi) (toGNNFPosTC false psi)
  | true, _, .disj phi psi => .disj (toGNNFPosTC true phi) (toGNNFPosTC true psi)
  | false, _, .disj phi psi => .conj (toGNNFPosTC false phi) (toGNNFPosTC false psi)
  | true, _, .ex phi => .ex (toGNNFPosTC true phi)
  | false, _, .ex phi => .all (toGNNFPosTC false phi)
  | true, _, .all phi => .all (toGNNFPosTC true phi)
  | false, _, .all phi => .ex (toGNNFPosTC false phi)
  | _, _, .tc phi u v => .tc (toGNNFPosTC true phi) u v

/-- `toGNNFPosTC` always produces a `GIsNNFPosTC` formula. -/
theorem toGNNFPosTC_isNNF {numSyms k : Nat} :
    forall (pol : Bool) {n : Nat} (phi : GFormula numSyms k n), GIsNNFPosTC (toGNNFPosTC pol phi)
  | true, _, .ff | false, _, .ff | true, _, .tt | false, _, .tt
  | true, _, .lab _ _ | false, _, .lab _ _ | true, _, .edg _ _ _ | false, _, .edg _ _ _
  | true, _, .eq _ _ | false, _, .eq _ _ => trivial
  | true, _, .neg phi => toGNNFPosTC_isNNF false phi
  | false, _, .neg phi => toGNNFPosTC_isNNF true phi
  | true, _, .conj phi psi | false, _, .conj phi psi
  | true, _, .disj phi psi | false, _, .disj phi psi =>
    And.intro (toGNNFPosTC_isNNF _ phi) (toGNNFPosTC_isNNF _ psi)
  | true, _, .ex phi | false, _, .ex phi | true, _, .all phi | false, _, .all phi =>
    toGNNFPosTC_isNNF _ phi
  | true, _, .tc phi _ _ => toGNNFPosTC_isNNF true phi
  | false, _, .tc phi _ _ => toGNNFPosTC_isNNF true phi

/-- Semantic equivalence of `toGNNFPosTC` for `GIsPosTC pol` formulas. -/
theorem evalGFormula_toGNNFPosTC {numSyms k : Nat} (g : LabeledGraph numSyms) :
    forall (pol : Bool) {n : Nat} (phi : GFormula numSyms k n),
      GIsPosTC pol phi -> forall env : Fin n -> Fin g.numNodes,
        evalGFormula g (toGNNFPosTC pol phi) env <->
          (if pol then evalGFormula g phi env else Not (evalGFormula g phi env))
  | true, _, .ff, _, _ => Iff.rfl
  | false, _, .ff, _, _ => Iff.intro (fun _ h => h) (fun _ => trivial)
  | true, _, .tt, _, _ => Iff.rfl
  | false, _, .tt, _, _ => Iff.intro (fun h _ => h) (fun h => h trivial)
  | true, _, .lab _ _, _, _ | false, _, .lab _ _, _, _
  | true, _, .edg _ _ _, _, _ | false, _, .edg _ _ _, _, _
  | true, _, .eq _ _, _, _ | false, _, .eq _ _, _, _ => Iff.rfl
  | true, _, .neg phi, hpos, env => evalGFormula_toGNNFPosTC g false phi hpos env
  | false, _, .neg phi, hpos, env => by
    have ih := evalGFormula_toGNNFPosTC g true phi hpos env
    simp only [toGNNFPosTC, Bool.not_false, ite_true, evalGFormula] at ih |-
    exact ih.trans (Iff.intro (fun h hnot => hnot h) (fun hdn => Classical.byContradiction hdn))
  | true, _, .conj phi psi, hpos, env => by
    have h1 := evalGFormula_toGNNFPosTC g true phi hpos.1 env
    have h2 := evalGFormula_toGNNFPosTC g true psi hpos.2 env
    simp only [toGNNFPosTC, ite_true, evalGFormula] at h1 h2 |-
    exact Iff.intro (fun h => And.intro (h1.mp h.1) (h2.mp h.2))
      (fun h => And.intro (h1.mpr h.1) (h2.mpr h.2))
  | false, _, .conj phi psi, hpos, env => by
    have h1 := evalGFormula_toGNNFPosTC g false phi hpos.1 env
    have h2 := evalGFormula_toGNNFPosTC g false psi hpos.2 env
    simp only [toGNNFPosTC, evalGFormula] at h1 h2 |-
    constructor
    . intro h hboth
      cases h with
      | inl hl => exact (h1.mp hl) hboth.1
      | inr hr => exact (h2.mp hr) hboth.2
    . intro hnot
      by_cases hp : evalGFormula g phi env
      . exact Or.inr (h2.mpr fun hq => hnot (And.intro hp hq))
      . exact Or.inl (h1.mpr hp)
  | true, _, .disj phi psi, hpos, env => by
    have h1 := evalGFormula_toGNNFPosTC g true phi hpos.1 env
    have h2 := evalGFormula_toGNNFPosTC g true psi hpos.2 env
    simp only [toGNNFPosTC, ite_true, evalGFormula] at h1 h2 |-
    exact Iff.intro (fun h => h.elim (fun a => Or.inl (h1.mp a)) (fun b => Or.inr (h2.mp b)))
      (fun h => h.elim (fun a => Or.inl (h1.mpr a)) (fun b => Or.inr (h2.mpr b)))
  | false, _, .disj phi psi, hpos, env => by
    have h1 := evalGFormula_toGNNFPosTC g false phi hpos.1 env
    have h2 := evalGFormula_toGNNFPosTC g false psi hpos.2 env
    simp only [toGNNFPosTC, evalGFormula] at h1 h2 |-
    constructor
    . intro h hor
      cases hor with
      | inl hp => exact (h1.mp h.1) hp
      | inr hq => exact (h2.mp h.2) hq
    . intro hnot
      exact And.intro (h1.mpr fun hp => hnot (Or.inl hp)) (h2.mpr fun hq => hnot (Or.inr hq))
  | true, _, .ex phi, hpos, env => by
    simp only [toGNNFPosTC, ite_true, evalGFormula]
    constructor
    . intro h; cases h with | intro w hw =>
        exact Exists.intro w ((evalGFormula_toGNNFPosTC g true phi hpos (snocEnv env w)).mp hw)
    . intro h; cases h with | intro w hw =>
        exact Exists.intro w ((evalGFormula_toGNNFPosTC g true phi hpos (snocEnv env w)).mpr hw)
  | false, _, .ex phi, hpos, env => by
    simp only [toGNNFPosTC, evalGFormula]
    constructor
    . intro h hex; cases hex with | intro w hw =>
        exact ((evalGFormula_toGNNFPosTC g false phi hpos (snocEnv env w)).mp (h w)) hw
    . intro hnot w
      exact (evalGFormula_toGNNFPosTC g false phi hpos (snocEnv env w)).mpr
        (fun hw => hnot (Exists.intro w hw))
  | true, _, .all phi, hpos, env => by
    simp only [toGNNFPosTC, ite_true, evalGFormula]
    exact Iff.intro
      (fun h w => (evalGFormula_toGNNFPosTC g true phi hpos (snocEnv env w)).mp (h w))
      (fun h w => (evalGFormula_toGNNFPosTC g true phi hpos (snocEnv env w)).mpr (h w))
  | false, _, .all phi, hpos, env => by
    simp only [toGNNFPosTC, evalGFormula]
    constructor
    . intro h hall; cases h with | intro w hw =>
        exact ((evalGFormula_toGNNFPosTC g false phi hpos (snocEnv env w)).mp hw) (hall w)
    . intro hnot
      exact Classical.byContradiction fun hnex =>
        hnot fun w => Classical.byContradiction fun hnw =>
          hnex (Exists.intro w ((evalGFormula_toGNNFPosTC g false phi hpos (snocEnv env w)).mpr hnw))
  | true, _, .tc phi u v, hpos, env => by
    simp only [toGNNFPosTC, ite_true, evalGFormula]
    constructor
    . exact RTC.mono fun a b h =>
        (evalGFormula_toGNNFPosTC g true phi hpos.2 (append2k env a b)).mp h
    . exact RTC.mono fun a b h =>
        (evalGFormula_toGNNFPosTC g true phi hpos.2 (append2k env a b)).mpr h
  | false, _, .tc _ _ _, hpos, _ => by cases hpos.1

/-- Capture-avoiding variable renaming on `GFormula`. -/
def gRenameVars {numSyms k : Nat} :
    forall {n m : Nat}, (Fin n -> Fin m) -> GFormula numSyms k n -> GFormula numSyms k m
  | _, _, _, .ff => .ff
  | _, _, _, .tt => .tt
  | _, _, f, .lab s x => .lab s (f x)
  | _, _, f, .edg s x y => .edg s (f x) (f y)
  | _, _, f, .eq x y => .eq (f x) (f y)
  | _, _, f, .neg phi => .neg (gRenameVars f phi)
  | _, _, f, .conj phi psi => .conj (gRenameVars f phi) (gRenameVars f psi)
  | _, _, f, .disj phi psi => .disj (gRenameVars f phi) (gRenameVars f psi)
  | _, _, f, .ex phi => .ex (gRenameVars (liftVar1 f) phi)
  | _, _, f, .all phi => .all (gRenameVars (liftVar1 f) phi)
  | _, _, f, .tc phi u v => .tc (gRenameVars (liftVar2k k f) phi) (fun i => f (u i)) (fun i => f (v i))

/-- Substitution lemma for `gRenameVars`. -/
theorem evalGFormula_gRenameVars {numSyms k : Nat} (g : LabeledGraph numSyms) :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : GFormula numSyms k n)
      (env : Fin m -> Fin g.numNodes),
      evalGFormula g (gRenameVars f phi) env <-> evalGFormula g phi (fun i => env (f i))
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, f, .neg phi, env => by
    simp only [gRenameVars, evalGFormula]
    have ih := evalGFormula_gRenameVars g f phi env
    exact Iff.intro (fun h1 h2 => h1 (ih.mpr h2)) (fun h1 h2 => h1 (ih.mp h2))
  | _, _, f, .conj phi psi, env => by
    simp only [gRenameVars, evalGFormula]
    have h1 := evalGFormula_gRenameVars g f phi env
    have h2 := evalGFormula_gRenameVars g f psi env
    exact Iff.intro (fun h => And.intro (h1.mp h.1) (h2.mp h.2))
      (fun h => And.intro (h1.mpr h.1) (h2.mpr h.2))
  | _, _, f, .disj phi psi, env => by
    simp only [gRenameVars, evalGFormula]
    have h1 := evalGFormula_gRenameVars g f phi env
    have h2 := evalGFormula_gRenameVars g f psi env
    exact Iff.intro (fun h => h.elim (fun a => Or.inl (h1.mp a)) (fun b => Or.inr (h2.mp b)))
      (fun h => h.elim (fun a => Or.inl (h1.mpr a)) (fun b => Or.inr (h2.mpr b)))
  | _, _, f, .ex phi, env => by
    simp only [gRenameVars, evalGFormula]
    constructor
    . intro h; cases h with | intro w hw =>
        refine Exists.intro w ?_
        have ih := (evalGFormula_gRenameVars g (liftVar1 f) phi (snocEnv env w)).mp hw
        rwa [snocEnv_comp_liftVar1] at ih
    . intro h; cases h with | intro w hw =>
        refine Exists.intro w ?_
        rw [<- snocEnv_comp_liftVar1] at hw
        exact (evalGFormula_gRenameVars g (liftVar1 f) phi (snocEnv env w)).mpr hw
  | _, _, f, .all phi, env => by
    simp only [gRenameVars, evalGFormula]
    constructor
    . intro h w
      have ih := (evalGFormula_gRenameVars g (liftVar1 f) phi (snocEnv env w)).mp (h w)
      rwa [snocEnv_comp_liftVar1] at ih
    . intro h w
      have hw := h w
      rw [<- snocEnv_comp_liftVar1] at hw
      exact (evalGFormula_gRenameVars g (liftVar1 f) phi (snocEnv env w)).mpr hw
  | _, _, f, .tc phi u v, env => by
    simp only [gRenameVars, evalGFormula]
    constructor
    . exact RTC.mono fun a b h => by
        have ih := (evalGFormula_gRenameVars g (liftVar2k k f) phi (append2k env a b)).mp h
        rwa [append2k_comp_liftVar2k] at ih
    . exact RTC.mono fun a b h => by
        rw [<- append2k_comp_liftVar2k] at h
        exact (evalGFormula_gRenameVars g (liftVar2k k f) phi (append2k env a b)).mpr h

/-- `gRenameVars` preserves `GIsFunctionalOn`. -/
theorem gIsFunctionalOn_gRenameVars {numSyms k n m : Nat} {F : GraphFamily numSyms}
    (f : Fin n -> Fin m) (phi : GFormula numSyms k (n + 2 * k))
    (hfunc : GIsFunctionalOn F phi) :
    GIsFunctionalOn F (gRenameVars (liftVar2k k f) phi) := by
  intro g hFg env a b1 b2 h1 h2
  have h1' := (evalGFormula_gRenameVars g (liftVar2k k f) phi (append2k env a b1)).mp h1
  have h2' := (evalGFormula_gRenameVars g (liftVar2k k f) phi (append2k env a b2)).mp h2
  rw [append2k_comp_liftVar2k] at h1' h2'
  exact hfunc g hFg (fun i => env (f i)) a b1 b2 h1' h2'

/-- `gRenameVars` preserves `GIsDTCOn`. -/
theorem gIsDTCOn_gRenameVars {numSyms k : Nat} {F : GraphFamily numSyms} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : GFormula numSyms k n),
      GIsDTCOn F phi -> GIsDTCOn F (gRenameVars f phi)
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .eq _ _, _ => trivial
  | _, _, f, .neg phi, h => gIsDTCOn_gRenameVars f phi h
  | _, _, f, .conj phi psi, h | _, _, f, .disj phi psi, h =>
    And.intro (gIsDTCOn_gRenameVars f phi h.1) (gIsDTCOn_gRenameVars f psi h.2)
  | _, _, f, .ex phi, h | _, _, f, .all phi, h => gIsDTCOn_gRenameVars (liftVar1 f) phi h
  | _, _, f, .tc phi _ _, h =>
    And.intro (gIsDTCOn_gRenameVars (liftVar2k k f) phi h.1) (gIsFunctionalOn_gRenameVars f phi h.2)

/-- `gRenameVars` preserves `GIsPosTC`. -/
theorem gIsPosTC_gRenameVars {numSyms k : Nat} :
    forall (pol : Bool) {n m : Nat} (f : Fin n -> Fin m) (phi : GFormula numSyms k n),
      GIsPosTC pol phi -> GIsPosTC pol (gRenameVars f phi)
  | _, _, _, _, .ff, _ | _, _, _, _, .tt, _ | _, _, _, _, .lab _ _, _
  | _, _, _, _, .edg _ _ _, _ | _, _, _, _, .eq _ _, _ => trivial
  | pol, _, _, f, .neg phi, h => gIsPosTC_gRenameVars (!pol) f phi h
  | pol, _, _, f, .conj phi psi, h | pol, _, _, f, .disj phi psi, h =>
    And.intro (gIsPosTC_gRenameVars pol f phi h.1) (gIsPosTC_gRenameVars pol f psi h.2)
  | pol, _, _, f, .ex phi, h | pol, _, _, f, .all phi, h =>
    gIsPosTC_gRenameVars pol (liftVar1 f) phi h
  | _, _, _, f, .tc phi _ _, h =>
    And.intro h.1 (gIsPosTC_gRenameVars true (liftVar2k k f) phi h.2)

/-- `gRenameVars` preserves `GIsNNFPosTC`. -/
theorem gIsNNFPosTC_gRenameVars {numSyms k : Nat} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : GFormula numSyms k n),
      GIsNNFPosTC phi -> GIsNNFPosTC (gRenameVars f phi)
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .eq _ _, _ => trivial
  | _, _, _, .neg psi, h => by
    cases psi with
    | ff | tt | lab _ _ | edg _ _ _ | eq _ _ => trivial
    | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim h
  | _, _, f, .conj phi psi, h | _, _, f, .disj phi psi, h =>
    And.intro (gIsNNFPosTC_gRenameVars f phi h.1) (gIsNNFPosTC_gRenameVars f psi h.2)
  | _, _, f, .ex phi, h | _, _, f, .all phi, h => gIsNNFPosTC_gRenameVars (liftVar1 f) phi h
  | _, _, f, .tc phi _ _, h => gIsNNFPosTC_gRenameVars (liftVar2k k f) phi h

/-- Disjunction of a finite list of graph formulas. -/
def gDisjList {numSyms k n : Nat} : List (GFormula numSyms k n) -> GFormula numSyms k n
  | [] => .ff
  | f :: fs => .disj f (gDisjList fs)

/-- Semantics of `gDisjList`. -/
theorem evalGFormula_gDisjList {numSyms k n : Nat} (g : LabeledGraph numSyms)
    (fs : List (GFormula numSyms k n)) (env : Fin n -> Fin g.numNodes) :
    evalGFormula g (gDisjList fs) env <->
      Exists fun f => Membership.mem fs f /\ evalGFormula g f env := by
  induction fs with
  | nil => simp [gDisjList, evalGFormula]
  | cons f fs ih =>
    simp only [gDisjList, evalGFormula, List.mem_cons]
    constructor
    . intro h; cases h with
      | inl hf => exact Exists.intro f (And.intro (Or.inl rfl) hf)
      | inr hr => cases ih.mp hr with | intro a ha => exact Exists.intro a (And.intro (Or.inr ha.1) ha.2)
    . intro h; cases h with
      | intro a ha => cases ha.1 with
        | inl he => subst he; exact Or.inl ha.2
        | inr hm => exact Or.inr (ih.mpr (Exists.intro a (And.intro hm ha.2)))

/-- Conjunction of a finite list of graph formulas. -/
def gConjList {numSyms k n : Nat} : List (GFormula numSyms k n) -> GFormula numSyms k n
  | [] => .tt
  | f :: fs => .conj f (gConjList fs)

/-- Semantics of `gConjList`. -/
theorem evalGFormula_gConjList {numSyms k n : Nat} (g : LabeledGraph numSyms)
    (fs : List (GFormula numSyms k n)) (env : Fin n -> Fin g.numNodes) :
    evalGFormula g (gConjList fs) env <->
      forall f, Membership.mem fs f -> evalGFormula g f env := by
  induction fs with
  | nil => simp [gConjList, evalGFormula]
  | cons f fs ih =>
    simp only [gConjList, evalGFormula, List.mem_cons]
    constructor
    . intro h a ha; cases ha with
      | inl he => subst he; exact h.1
      | inr hm => exact ih.mp h.2 a hm
    . intro hall
      exact And.intro (hall f (Or.inl rfl)) (ih.mpr (fun a ha => hall a (Or.inr ha)))

/-- Fragment preservation for `gDisjList`. -/
theorem gDisjList_preserves {numSyms k n : Nat} {F : GraphFamily numSyms}
    (fs : List (GFormula numSyms k n)) :
    ((forall f, Membership.mem fs f -> GIsDTCOn F f) -> GIsDTCOn F (gDisjList fs)) /\
    (forall pol, (forall f, Membership.mem fs f -> GIsPosTC pol f) -> GIsPosTC pol (gDisjList fs)) /\
    ((forall f, Membership.mem fs f -> GIsNNFPosTC f) -> GIsNNFPosTC (gDisjList fs)) := by
  induction fs with
  | nil => exact And.intro (fun _ => trivial) (And.intro (fun _ _ => trivial) (fun _ => trivial))
  | cons f fs ih =>
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.1 fun a ha => h a (List.mem_cons_of_mem _ ha))
    . intro pol h
      exact And.intro (h f (List.mem_cons_self ..)) (ih.2.1 pol fun a ha => h a (List.mem_cons_of_mem _ ha))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2 fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Fragment preservation for `gConjList`. -/
theorem gConjList_preserves {numSyms k n : Nat} {F : GraphFamily numSyms}
    (fs : List (GFormula numSyms k n)) :
    ((forall f, Membership.mem fs f -> GIsDTCOn F f) -> GIsDTCOn F (gConjList fs)) /\
    (forall pol, (forall f, Membership.mem fs f -> GIsPosTC pol f) -> GIsPosTC pol (gConjList fs)) /\
    ((forall f, Membership.mem fs f -> GIsNNFPosTC f) -> GIsNNFPosTC (gConjList fs)) := by
  induction fs with
  | nil => exact And.intro (fun _ => trivial) (And.intro (fun _ _ => trivial) (fun _ => trivial))
  | cons f fs ih =>
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.1 fun a ha => h a (List.mem_cons_of_mem _ ha))
    . intro pol h
      exact And.intro (h f (List.mem_cons_self ..)) (ih.2.1 pol fun a ha => h a (List.mem_cons_of_mem _ ha))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2 fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Existentially quantify `r` trailing variables `c .. c + r - 1` on a graph formula. -/
def gExMany {numSyms k : Nat} :
    forall {c : Nat} (r : Nat), GFormula numSyms k (c + r) -> GFormula numSyms k c
  | _, 0, phi => phi
  | _, r + 1, phi => gExMany r (.ex phi)

/-- Exact semantics of `gExMany`. -/
theorem evalGFormula_gExMany {numSyms k : Nat} (g : LabeledGraph numSyms) :
    forall {c : Nat} (r : Nat) (phi : GFormula numSyms k (c + r)) (env : Fin c -> Fin g.numNodes),
      evalGFormula g (gExMany r phi) env <->
        Exists fun w : Fin r -> Fin g.numNodes => evalGFormula g phi (appendTuple env w)
  | c, 0, phi, env => by
    have happ : appendTuple env (Fin.elim0 : Fin 0 -> Fin g.numNodes) = env := by
      funext i; unfold appendTuple; simp
    constructor
    . intro h; exact Exists.intro Fin.elim0 (by rw [happ]; exact h)
    . intro h; cases h with | intro w hw =>
        have hweq : w = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [hweq, happ] at hw; exact hw
  | c, r + 1, phi, env => by
    unfold gExMany
    rw [evalGFormula_gExMany g r (.ex phi) env]
    simp only [evalGFormula]
    constructor
    . intro h; cases h with | intro w' hw' => cases hw' with | intro a ha =>
        rw [snocEnv_appendTuple] at ha; exact Exists.intro (snocEnv w' a) ha
    . intro h; cases h with | intro w hw =>
        let w' : Fin r -> Fin g.numNodes := fun i => w (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))
        let a : Fin g.numNodes := w (Fin.mk r (Nat.lt_succ_self r))
        have hsnoc : snocEnv w' a = w := by
          funext i; unfold snocEnv w' a
          by_cases hi : i.val < r
          . simp only [hi, dite_true]
          . simp only [hi, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
        refine Exists.intro w' (Exists.intro a ?_)
        rw [snocEnv_appendTuple, hsnoc]; exact hw

/-- Fragment preservation for `gExMany`. -/
theorem gExMany_preserves {numSyms k : Nat} {F : GraphFamily numSyms} :
    forall {c : Nat} (r : Nat) (phi : GFormula numSyms k (c + r)),
      (GIsDTCOn F phi -> GIsDTCOn F (gExMany r phi)) /\
      (forall pol, GIsPosTC pol phi -> GIsPosTC pol (gExMany r phi)) /\
      (GIsNNFPosTC phi -> GIsNNFPosTC (gExMany r phi))
  | _, 0, _ => And.intro (fun h => h) (And.intro (fun _ h => h) (fun h => h))
  | _, r + 1, phi => gExMany_preserves r (.ex phi)

/-- Existentially quantify a pair of `k`-tuples (`2 * k` trailing variables). -/
def gEx2k {numSyms k c : Nat} (phi : GFormula numSyms k (c + 2 * k)) : GFormula numSyms k c :=
  gExMany (2 * k) phi

/-- Exact semantics of `gEx2k` using `append2k`. -/
theorem evalGFormula_gEx2k {numSyms k c : Nat} (g : LabeledGraph numSyms)
    (phi : GFormula numSyms k (c + 2 * k)) (env : Fin c -> Fin g.numNodes) :
    evalGFormula g (gEx2k phi) env <->
      Exists fun a : Fin k -> Fin g.numNodes => Exists fun b : Fin k -> Fin g.numNodes =>
        evalGFormula g phi (append2k env a b) := by
  unfold gEx2k
  rw [evalGFormula_gExMany]
  constructor
  . intro h; cases h with | intro w hw =>
      let a : Fin k -> Fin g.numNodes := fun i => w (Fin.mk i.val (by have := i.isLt; omega))
      let b : Fin k -> Fin g.numNodes := fun i => w (Fin.mk (k + i.val) (by have := i.isLt; omega))
      have heq : appendTuple env w = append2k env a b := by
        funext i; unfold appendTuple append2k a b
        by_cases h1 : i.val < c
        . simp only [h1, dite_true]
        . by_cases h2 : i.val < c + k
          . have h2' : i.val - c < k := by omega
            simp only [h1, h2, dite_false, dite_true]
          . simp only [h1, h2, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      rw [heq] at hw; exact Exists.intro a (Exists.intro b hw)
  . intro h; cases h with | intro a ha => cases ha with | intro b hab =>
      let w : Fin (2 * k) -> Fin g.numNodes := fun i =>
        if h1 : i.val < k then a (Fin.mk i.val h1) else b (Fin.mk (i.val - k) (by omega))
      have heq : appendTuple env w = append2k env a b := by
        funext i; unfold appendTuple append2k w
        by_cases h1 : i.val < c
        . simp only [h1, dite_true]
        . by_cases h2 : i.val < c + k
          . have h2' : i.val - c < k := by omega
            simp only [h1, h2, h2', dite_false, dite_true]
          . have h2' : Not (i.val - c < k) := by omega
            simp only [h1, h2, h2', dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      exact Exists.intro w (by rw [heq]; exact hab)

/-- Graph language defined by a closed formula `phi : GFormula numSyms k 0`. -/
def GFormulaLang {numSyms k : Nat} (phi : GFormula numSyms k 0) : LabeledGraph numSyms -> Prop :=
  fun g => evalGFormula g phi emptyEnv

/-- `FO+TC^k` language class on a graph family `F`. -/
def InGFOTCOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun phi : GFormula numSyms k 0 => forall g, F g -> (GFormulaLang phi g <-> L g)

/-- Global-functionality `FO+DTC^k` language class on a graph family `F`. -/
def InGFODTCOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun phi : GFormula numSyms k 0 => GIsDTC phi /\ forall g, F g -> (GFormulaLang phi g <-> L g)

/-- Family-functional `FO+DTC^k` language class on a graph family `F`. -/
def InGFODTCRel {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun phi : GFormula numSyms k 0 => GIsDTCOn F phi /\ forall g, F g -> (GFormulaLang phi g <-> L g)

/-- `FO+posTC^k` language class on a graph family `F`. -/
def InGFOposTCOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun phi : GFormula numSyms k 0 => GIsPosTC true phi /\ forall g, F g -> (GFormulaLang phi g <-> L g)

/-- Global-functionality `FO+posDTC^k` language class on a graph family `F`. -/
def InGFOposDTCOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun phi : GFormula numSyms k 0 => GIsPosDTC phi /\ forall g, F g -> (GFormulaLang phi g <-> L g)

/-- All-zero node-label language `L_0 = { g | forall x, lab_0(x) }` (Section 7, p. 23). -/
def gLangL0 {numSyms : Nat} (h0 : 0 < numSyms) : LabeledGraph numSyms -> Prop :=
  fun g => forall v : Fin g.numNodes, g.nodeLabel v = Fin.mk 0 h0

/-- First-order sentence `(forall x) lab_0(x)` defining `L_0`. -/
def formulaL0 {numSyms : Nat} (k : Nat) (h0 : 0 < numSyms) : GFormula numSyms k 0 :=
  .all (.lab (Fin.mk 0 h0) (Fin.mk 0 (Nat.zero_lt_one)))

/-- `formulaL0` is pure `FO`, `GIsPosDTC`, and defines `gLangL0`. -/
theorem formulaL0_spec {numSyms : Nat} (k : Nat) (h0 : 0 < numSyms) :
    GIsFO (formulaL0 k h0) /\ GIsPosDTC (formulaL0 k h0) /\
      forall g : LabeledGraph numSyms, GFormulaLang (formulaL0 k h0) g <-> gLangL0 h0 g := by
  refine And.intro trivial (And.intro (And.intro trivial trivial) fun g => ?_)
  simp only [GFormulaLang, formulaL0, evalGFormula, gLangL0]
  constructor
  . intro h v
    have hv := h v
    simp only [snocEnv, Nat.not_lt_zero, dite_false] at hv
    exact hv
  . intro h v
    simp only [snocEnv, Nat.not_lt_zero, dite_false]
    exact h v

/-! ## Section 3: `k`-Head Graph-Walking Automata with Nested Pebbles and Head-Jumps -/

/-- Atomic tests of a `k`-head graph-walking automaton with nested pebbles (Section 7, p. 18). -/
inductive GPebTest (numSyms k numPebbles : Nat) where
  -- Test `lab_{i, s}`: node under head `i` has label `s`.
  | lab (head : Fin k) (sym : Fin numSyms) : GPebTest numSyms k numPebbles
  -- Test `inedge_{i, s}`: node under head `i` has an incoming edge labeled `s`.
  | inedge (head : Fin k) (sym : Fin numSyms) : GPebTest numSyms k numPebbles
  -- Test `outedge_{i, s}`: node under head `i` has an outgoing edge labeled `s`.
  | outedge (head : Fin k) (sym : Fin numSyms) : GPebTest numSyms k numPebbles
  -- Test `peb_i(x)`: pebble `x` lies on the node under head `i`.
  | peb (head : Fin k) (pebble : Fin numPebbles) : GPebTest numSyms k numPebbles
  deriving DecidableEq

/-- Operations of a `k`-head graph-walking automaton with nested pebbles and optional head-jumps
(Section 7, pp. 18, 22-23). -/
inductive GPebOp (numSyms k numPebbles : Nat) where
  -- Stay in place without modifying heads or pebbles.
  | stay : GPebOp numSyms k numPebbles
  -- Move head `i` backward along its unique incoming `s`-edge (`inmove_{i, s}`).
  | inmove (head : Fin k) (sym : Fin numSyms) : GPebOp numSyms k numPebbles
  -- Move head `i` forward along its unique outgoing `s`-edge (`outmove_{i, s}`).
  | outmove (head : Fin k) (sym : Fin numSyms) : GPebOp numSyms k numPebbles
  -- Drop pebble `x` on the node under head `i` (`drop_i(x)`).
  | drop (head : Fin k) (pebble : Fin numPebbles) : GPebOp numSyms k numPebbles
  -- Retrieve the most recently dropped pebble `x` from anywhere (`retrieve(x)`).
  | retrieve (pebble : Fin numPebbles) : GPebOp numSyms k numPebbles
  -- Move head `i` directly to the node currently marked by pebble `x` (`jump_i(x)`, p. 22).
  | jump (head : Fin k) (pebble : Fin numPebbles) : GPebOp numSyms k numPebbles
  deriving DecidableEq

/-- Predicate asserting an operation is not a head-jump instruction. -/
def GPebOp.IsNoJump {numSyms k numPebbles : Nat} : GPebOp numSyms k numPebbles -> Prop
  | .jump _ _ => False
  | _ => True

/-- Instruction label `chi`: an operation, a positive test, or a negated test. -/
inductive GPebLabel (numSyms k numPebbles : Nat) where
  -- Execute an operation.
  | op (o : GPebOp numSyms k numPebbles) : GPebLabel numSyms k numPebbles
  -- Execute a positive test.
  | posTest (t : GPebTest numSyms k numPebbles) : GPebLabel numSyms k numPebbles
  -- Execute a negated test.
  | negTest (t : GPebTest numSyms k numPebbles) : GPebLabel numSyms k numPebbles
  deriving DecidableEq

/-- Predicate asserting an instruction label uses no head-jump operation. -/
def GPebLabel.IsNoJump {numSyms k numPebbles : Nat} : GPebLabel numSyms k numPebbles -> Prop
  | .op o => o.IsNoJump
  | .posTest _ | .negTest _ => True

/-- Complementary test-label relation (`chi1 = ~chi2` or `chi2 = ~chi1`). -/
def GPebLabel.IsComplement {numSyms k numPebbles : Nat} :
    GPebLabel numSyms k numPebbles -> GPebLabel numSyms k numPebbles -> Prop
  | .posTest t1, .negTest t2 => t1 = t2
  | .negTest t1, .posTest t2 => t1 = t2
  | _, _ => False

/-- Boolean decision procedure for complementary test labels. -/
def GPebLabel.isCompBool {numSyms k numPebbles : Nat} :
    GPebLabel numSyms k numPebbles -> GPebLabel numSyms k numPebbles -> Bool
  | .posTest t1, .negTest t2 => decide (t1 = t2)
  | .negTest t1, .posTest t2 => decide (t1 = t2)
  | _, _ => false

/-- Soundness of `GPebLabel.isCompBool`. -/
theorem GPebLabel.isComplement_of_isCompBool {numSyms k numPebbles : Nat}
    (l1 l2 : GPebLabel numSyms k numPebbles) (h : l1.isCompBool l2 = true) : l1.IsComplement l2 := by
  cases l1 <;> cases l2 <;> simp [isCompBool, IsComplement] at h |-
  . exact h
  . exact h

/-- An instruction `<src, lbl, dst>` of a `k`-head graph-walking automaton. -/
structure GPebInstr (numSyms k numStates numPebbles : Nat) where
  -- Source control state.
  src : Fin numStates
  -- Operation or (possibly negated) test.
  lbl : GPebLabel numSyms k numPebbles
  -- Target control state.
  dst : Fin numStates
  deriving DecidableEq

/-- A `k`-head graph-walking automaton with nested pebbles (and optional head-jump instructions). -/
structure GNPWA (numSyms k : Nat) where
  -- Number of finite control states.
  numStates : Nat
  -- Number of available nested pebbles.
  numPebbles : Nat
  -- Initial control state `q_0`.
  init : Fin numStates
  -- Accepting state predicate.
  acc : Fin numStates -> Bool
  -- Finite list of transition instructions.
  instrs : List (GPebInstr numSyms k numStates numPebbles)

/-- Predicate asserting a `GNPWA` uses no head-jump instructions (standard Section 7 model). -/
def GNPWA.NoJumps {numSyms k : Nat} (M : GNPWA numSyms k) : Prop :=
  forall ins, Membership.mem M.instrs ins -> ins.lbl.IsNoJump

/-- Determinism predicate: distinct instructions from the same state carry complementary tests. -/
def GNPWA.IsDet {numSyms k : Nat} (M : GNPWA numSyms k) : Prop :=
  forall i1 i2 : GPebInstr numSyms k M.numStates M.numPebbles,
    Membership.mem M.instrs i1 -> Membership.mem M.instrs i2 ->
    i1.src = i2.src -> Not (i1 = i2) -> GPebLabel.IsComplement i1.lbl i2.lbl

/-- Boolean checker for `GNPWA.IsDet`. -/
def GNPWA.isDetBool {numSyms k : Nat} (M : GNPWA numSyms k) : Bool :=
  M.instrs.all fun i1 =>
    M.instrs.all fun i2 =>
      !(decide (i1.src = i2.src)) || decide (i1 = i2) || i1.lbl.isCompBool i2.lbl

/-- Soundness of `GNPWA.isDetBool`. -/
theorem GNPWA.isDet_of_isDetBool {numSyms k : Nat} (M : GNPWA numSyms k)
    (h : M.isDetBool = true) : M.IsDet := by
  intro i1 i2 h1 h2 hsrc hne
  unfold isDetBool at h
  have h1' := List.all_eq_true.mp h i1 h1
  have h2' := List.all_eq_true.mp h1' i2 h2
  simp only [hsrc, hne, decide_true, decide_false, Bool.not_true, Bool.false_or] at h2'
  exact GPebLabel.isComplement_of_isCompBool i1.lbl i2.lbl h2'

/-- Boolean checker for `GNPWA.NoJumps`. -/
def GNPWA.noJumpsBool {numSyms k : Nat} (M : GNPWA numSyms k) : Bool :=
  M.instrs.all fun ins =>
    match ins.lbl with
    | .op (.jump _ _) => false
    | _ => true

/-- Soundness of `GNPWA.noJumpsBool`. -/
theorem GNPWA.noJumps_of_noJumpsBool {numSyms k : Nat} (M : GNPWA numSyms k)
    (h : M.noJumpsBool = true) : M.NoJumps := by
  intro ins hm
  have h' := List.all_eq_true.mp h ins hm
  cases hlbl : ins.lbl with
  | op o =>
    cases o <;> simp [hlbl] at h' <;> trivial
  | posTest _ => trivial
  | negTest _ => trivial

/-- LIFO pebble stack stored top-first (head is the most recently dropped pebble). -/
abbrev GPebStack {numSyms : Nat} (g : LabeledGraph numSyms) (numPebbles : Nat) : Type :=
  List (Prod (Fin numPebbles) (Fin g.numNodes))

/-- Look up the topmost position of pebble `x` in `alpha` (`none` if absent). -/
def gStackLookup {numSyms P : Nat} {g : LabeledGraph numSyms} :
    GPebStack g P -> Fin P -> Option (Fin g.numNodes)
  | [], _ => none
  | (y, w) :: rest, x => if y = x then some w else gStackLookup rest x

/-- If `gStackLookup alpha x = some w`, then `(x, w)` is a member of `alpha`. -/
theorem gStackLookup_mem {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (alpha : GPebStack g P) (x : Fin P) (w : Fin g.numNodes),
      gStackLookup alpha x = some w -> Membership.mem alpha (Prod.mk x w)
  | [], _, _, h => by cases h
  | (y, w0) :: rest, x, w, h => by
    unfold gStackLookup at h
    by_cases hyx : y = x
    . subst hyx; simp only [ite_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
    . simp only [hyx, ite_false] at h
      exact List.mem_cons_of_mem _ (gStackLookup_mem rest x w h)

/-- On a duplicate-free key stack, `gStackLookup alpha x = some w` iff `(x, w)` is in `alpha`. -/
theorem gStackLookup_eq_some_iff_mem {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (alpha : GPebStack g P), (alpha.map Prod.fst).Nodup ->
      forall (x : Fin P) (w : Fin g.numNodes),
        gStackLookup alpha x = some w <-> Membership.mem alpha (Prod.mk x w)
  | [], _, _, _ => by simp [gStackLookup]
  | (y, w0) :: rest, hnd, x, w => by
    have hcons := List.nodup_cons.mp hnd
    constructor
    . exact gStackLookup_mem _ _ _
    . intro hm
      unfold gStackLookup
      cases List.mem_cons.mp hm with
      | inl he =>
        have hxy : y = x := (Prod.mk.inj he).1.symm
        have hww : w0 = w := (Prod.mk.inj he).2.symm
        subst hxy; subst hww; simp only [ite_true]
      | inr hrest =>
        have hne : Not (y = x) := fun hyx => by
          subst hyx
          exact hcons.1 (List.mem_map.mpr (Exists.intro (Prod.mk y w) (And.intro hrest rfl)))
        simp only [hne, ite_false]
        exact (gStackLookup_eq_some_iff_mem rest hcons.2 x w).mpr hrest

/-- Configuration `[p, u, alpha]` of a `k`-head graph-walking automaton `M` on graph `g`. -/
structure GConfig {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms) where
  -- Current finite control state.
  state : Fin M.numStates
  -- Current node positions of the `k` heads.
  heads : Fin k -> Fin g.numNodes
  -- Current LIFO pebble stack (top-first).
  stack : GPebStack g M.numPebbles

/-- Initial configuration `[q_0, u^k, eps]` with all `k` heads on starting node `u`. -/
def gInitConfig {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (u : Fin g.numNodes) : GConfig M g :=
  GConfig.mk M.init (constTuple k u) []

/-- Evaluate a positive atomic graph test on head tuple `u` and pebble stack `alpha`. -/
def gEvalTest {numSyms k numPebbles : Nat} (g : LabeledGraph numSyms)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g numPebbles) :
    GPebTest numSyms k numPebbles -> Prop
  | .lab i s => g.nodeLabel (u i) = s
  | .inedge i s => (g.inEdge s (u i)).isSome = true
  | .outedge i s => (g.outEdge s (u i)).isSome = true
  | .peb i x => Membership.mem alpha (Prod.mk x (u i))

/-- Single-instruction step relation `[p, u, alpha] |-_{ins} [q, v, beta]`. -/
def GStepInstr {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (ins : GPebInstr numSyms k M.numStates M.numPebbles) (c1 c2 : GConfig M g) : Prop :=
  c1.state = ins.src /\ c2.state = ins.dst /\
  match ins.lbl with
  | .op .stay =>
    c2.heads = c1.heads /\ c2.stack = c1.stack
  | .op (.inmove i s) =>
    g.inEdge s (c1.heads i) = some (c2.heads i) /\
    (forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h) /\
    c2.stack = c1.stack
  | .op (.outmove i s) =>
    g.outEdge s (c1.heads i) = some (c2.heads i) /\
    (forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h) /\
    c2.stack = c1.stack
  | .op (.drop i x) =>
    Not (Membership.mem (c1.stack.map Prod.fst) x) /\
    c2.heads = c1.heads /\
    c2.stack = Prod.mk x (c1.heads i) :: c1.stack
  | .op (.retrieve x) =>
    c2.heads = c1.heads /\
    Exists fun w : Fin g.numNodes => c1.stack = Prod.mk x w :: c2.stack
  | .op (.jump i x) =>
    gStackLookup c1.stack x = some (c2.heads i) /\
    (forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h) /\
    c2.stack = c1.stack
  | .posTest tst =>
    gEvalTest g c1.heads c1.stack tst /\ c2.heads = c1.heads /\ c2.stack = c1.stack
  | .negTest tst =>
    Not (gEvalTest g c1.heads c1.stack tst) /\ c2.heads = c1.heads /\ c2.stack = c1.stack

/-- One-step configuration transition relation `|-_{M, g}`. -/
def GStep {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c1 c2 : GConfig M g) : Prop :=
  Exists fun ins => Membership.mem M.instrs ins /\ GStepInstr M g ins c1 c2

/-- Multi-step reachability `|-*_{M, g}`. -/
def GReach {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c1 c2 : GConfig M g) : Prop :=
  RTC (GStep M g) c1 c2

/-- Halting configuration predicate (no outgoing step exists). -/
def GIsHalting {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c : GConfig M g) : Prop :=
  forall c', Not (GStep M g c c')

/-- Accepting configuration predicate (Footnote 7, p. 18): halting with empty pebble stack and
accepting control state (at any `k`-tuple of head positions). -/
def GIsAcceptingConfig {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c : GConfig M g) : Prop :=
  GIsHalting M g c /\ c.stack = [] /\ M.acc c.state = true

/-- Acceptance from a specific starting node `u` (`acc(u)` of Footnote 7, p. 18). -/
def GAcceptsFrom {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (u : Fin g.numNodes) : Prop :=
  Exists fun c : GConfig M g => GReach M g (gInitConfig M g u) c /\ GIsAcceptingConfig M g c

/-- Universal-start acceptance `L(M)`: `acc(u)` holds for every node `u` of `g`. -/
def GAcceptsAll {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms) : Prop :=
  forall u : Fin g.numNodes, GAcceptsFrom M g u

/-- Existential-start acceptance: `acc(u)` holds for some node `u` of `g`. -/
def GAcceptsExists {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms) : Prop :=
  Exists fun u : Fin g.numNodes => GAcceptsFrom M g u

/-- Start-node independence on a graph family `F` (Section 7, p. 18 & Footnote 7). -/
def StartIndependentOn {numSyms k : Nat} (M : GNPWA numSyms k) (F : GraphFamily numSyms) : Prop :=
  forall g : LabeledGraph numSyms, F g ->
    forall u1 u2 : Fin g.numNodes, GAcceptsFrom M g u1 -> GAcceptsFrom M g u2

/-- Under `StartIndependentOn M F`, universal and existential start acceptance coincide on `F`. -/
theorem gAcceptsAll_iff_exists_of_startIndep {numSyms k : Nat} {M : GNPWA numSyms k}
    {F : GraphFamily numSyms} (hind : StartIndependentOn M F) {g : LabeledGraph numSyms}
    (hg : F g) : GAcceptsAll M g <-> GAcceptsExists M g := by
  constructor
  . intro hall; exact Exists.intro (Fin.mk 0 g.numNodes_pos) (hall (Fin.mk 0 g.numNodes_pos))
  . intro hex u; cases hex with | intro u0 hu0 => exact hind g hg u0 u hu0

/-- Always-halting automaton on a family `F`: from every starting node, halts with empty stack. -/
def GAlwaysHaltsOn {numSyms k : Nat} (M : GNPWA numSyms k) (F : GraphFamily numSyms) : Prop :=
  forall g : LabeledGraph numSyms, F g ->
    forall u : Fin g.numNodes,
      Exists fun c : GConfig M g =>
        GReach M g (gInitConfig M g u) c /\ GIsHalting M g c /\ c.stack = []

/-- Every single instruction determines its successor configuration uniquely. -/
theorem gStepInstr_unique {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (ins : GPebInstr numSyms k M.numStates M.numPebbles) {c c1 c2 : GConfig M g}
    (h1 : GStepInstr M g ins c c1) (h2 : GStepInstr M g ins c c2) : c1 = c2 := by
  cases c1 with | mk s1 hd1 st1 =>
  cases c2 with | mk s2 hd2 st2 =>
  have hseq : s1 = s2 := h1.2.1.trans h2.2.1.symm
  subst hseq
  have hb1 := h1.2.2; have hb2 := h2.2.2
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb1 hb2
    cases o with
    | stay =>
      have hh : hd1 = hd2 := hb1.1.trans hb2.1.symm
      have hs : st1 = st2 := hb1.2.trans hb2.2.symm
      subst hh; subst hs; rfl
    | inmove i sym =>
      have hh : hd1 = hd2 := funext fun h => by
        by_cases hhi : h = i
        . subst hhi; exact Option.some.inj (hb1.1.symm.trans hb2.1)
        . exact (hb1.2.1 h hhi).trans (hb2.2.1 h hhi).symm
      have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
      subst hh; subst hs; rfl
    | outmove i sym =>
      have hh : hd1 = hd2 := funext fun h => by
        by_cases hhi : h = i
        . subst hhi; exact Option.some.inj (hb1.1.symm.trans hb2.1)
        . exact (hb1.2.1 h hhi).trans (hb2.2.1 h hhi).symm
      have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
      subst hh; subst hs; rfl
    | drop i x =>
      have hh : hd1 = hd2 := hb1.2.1.trans hb2.2.1.symm
      have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
      subst hh; subst hs; rfl
    | retrieve x =>
      have hh : hd1 = hd2 := hb1.1.trans hb2.1.symm
      cases hb1.2 with | intro w1 hw1 =>
      cases hb2.2 with | intro w2 hw2 =>
      have hs : st1 = st2 := (List.cons.inj (hw1.symm.trans hw2)).2
      subst hh; subst hs; rfl
    | jump i x =>
      have hh : hd1 = hd2 := funext fun h => by
        by_cases hhi : h = i
        . subst hhi; exact Option.some.inj (hb1.1.symm.trans hb2.1)
        . exact (hb1.2.1 h hhi).trans (hb2.2.1 h hhi).symm
      have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
      subst hh; subst hs; rfl
  | posTest tst =>
    rw [hlbl] at hb1 hb2
    have hh : hd1 = hd2 := hb1.2.1.trans hb2.2.1.symm
    have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
    subst hh; subst hs; rfl
  | negTest tst =>
    rw [hlbl] at hb1 hb2
    have hh : hd1 = hd2 := hb1.2.1.trans hb2.2.1.symm
    have hs : st1 = st2 := hb1.2.2.trans hb2.2.2.symm
    subst hh; subst hs; rfl

/-- Step determinism for deterministic `GNPWA`. -/
theorem gStep_deterministic {numSyms k : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    (g : LabeledGraph numSyms) {c c1 c2 : GConfig M g}
    (h1 : GStep M g c c1) (h2 : GStep M g c c2) : c1 = c2 := by
  cases h1 with | intro ins1 hi1 =>
  cases h2 with | intro ins2 hi2 =>
  by_cases heq : ins1 = ins2
  . subst heq; exact gStepInstr_unique M g ins1 hi1.2 hi2.2
  . have hsrc : ins1.src = ins2.src := hi1.2.1.symm.trans hi2.2.1
    have hcomp := hdet ins1 ins2 hi1.1 hi2.1 hsrc heq
    have hb1 := hi1.2.2.2; have hb2 := hi2.2.2.2
    cases hl1 : ins1.lbl with
    | op _ => rw [hl1] at hcomp; cases ins2.lbl <;> exact False.elim hcomp
    | posTest t1 =>
      rw [hl1] at hcomp hb1
      cases hl2 : ins2.lbl with
      | op _ => rw [hl2] at hcomp; exact False.elim hcomp
      | posTest _ => rw [hl2] at hcomp; exact False.elim hcomp
      | negTest t2 =>
        rw [hl2] at hcomp hb2; subst hcomp
        exact absurd hb1.1 hb2.1
    | negTest t1 =>
      rw [hl1] at hcomp hb1
      cases hl2 : ins2.lbl with
      | op _ => rw [hl2] at hcomp; exact False.elim hcomp
      | negTest _ => rw [hl2] at hcomp; exact False.elim hcomp
      | posTest t2 =>
        rw [hl2] at hcomp hb2; subst hcomp
        exact absurd hb2.1 hb1.1

/-- Deterministic reachability to halting configurations is unique. -/
theorem gReach_halting_unique {numSyms k : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet)
    (g : LabeledGraph numSyms) {c0 c1 c2 : GConfig M g}
    (hr1 : GReach M g c0 c1) (hh1 : GIsHalting M g c1)
    (hr2 : GReach M g c0 c2) (hh2 : GIsHalting M g c2) : c1 = c2 := by
  induction hr1 with
  | refl a =>
    cases hr2 with
    | refl _ => rfl
    | step hst _ => exact False.elim (hh1 _ hst)
  | step hst1 _ ih =>
    cases hr2 with
    | refl _ => exact False.elim (hh2 _ hst1)
    | step hst2 hr2' =>
      have heq := gStep_deterministic hdet g hst1 hst2
      subst heq; exact ih hh1 hr2'

/-- Every step preserves duplicate-freeness of pebble keys on the stack. -/
theorem gStep_preserves_nodup {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig M g} (hst : GStep M g c1 c2) (hnd : (c1.stack.map Prod.fst).Nodup) :
    (c2.stack.map Prod.fst).Nodup := by
  cases hst with | intro ins hi =>
  have hb := hi.2.2.2
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay => rw [hb.2]; exact hnd
    | inmove _ _ | outmove _ _ | jump _ _ => rw [hb.2.2]; exact hnd
    | drop _ x =>
      rw [hb.2.2, List.map_cons]
      exact List.nodup_cons.mpr (And.intro hb.1 hnd)
    | retrieve x =>
      cases hb.2 with | intro w hw =>
      rw [hw, List.map_cons] at hnd
      exact (List.nodup_cons.mp hnd).2
  | posTest _ | negTest _ =>
    rw [hlbl] at hb; rw [hb.2.2]; exact hnd

/-- Multi-step reachability preserves duplicate-freeness of pebble keys on the stack. -/
theorem gReach_preserves_nodup {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig M g} (hr : GReach M g c1 c2) (hnd : (c1.stack.map Prod.fst).Nodup) :
    (c2.stack.map Prod.fst).Nodup := by
  induction hr with
  | refl _ => exact hnd
  | step hst _ ih => exact ih (gStep_preserves_nodup M g hst hnd)

/-- Any step of a `GNPWA` changes at most one head position (p. 22). -/
theorem gStep_changes_at_most_one_head {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) {c1 c2 : GConfig M g} (hst : GStep M g c1 c2) :
    (c2.heads = c1.heads) \/
      Exists fun i : Fin k => forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h := by
  cases hst with | intro ins hi =>
  have hb := hi.2.2.2
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay => exact Or.inl hb.1
    | inmove i _ => exact Or.inr (Exists.intro i hb.2.1)
    | outmove i _ => exact Or.inr (Exists.intro i hb.2.1)
    | drop _ _ => exact Or.inl hb.2.1
    | retrieve _ => exact Or.inl hb.1
    | jump i _ => exact Or.inr (Exists.intro i hb.2.1)
  | posTest _ => rw [hlbl] at hb; exact Or.inl hb.2.1
  | negTest _ => rw [hlbl] at hb; exact Or.inl hb.2.1

/-- Standard `DPW_k A` class on a graph family `F` (deterministic, no jumps, start-independent). -/
def InGDPWkAOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k =>
    M.IsDet /\ M.NoJumps /\ StartIndependentOn M F /\
      forall g, F g -> (GAcceptsAll M g <-> L g)

/-- Standard `NPW_k A` class on a graph family `F` (nondeterministic, no jumps, start-independent). -/
def InGNPWkAOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k =>
    M.NoJumps /\ StartIndependentOn M F /\
      forall g, F g -> (GAcceptsAll M g <-> L g)

/-- `DPW_k A` class with head-jump instructions on a graph family `F` (Theorem 7.4). -/
def InGDPWkAJumpOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k =>
    M.IsDet /\ StartIndependentOn M F /\
      forall g, F g -> (GAcceptsAll M g <-> L g)

/-- `NPW_k A` class with head-jump instructions on a graph family `F` (Theorem 7.4). -/
def InGNPWkAJumpOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k =>
    StartIndependentOn M F /\
      forall g, F g -> (GAcceptsAll M g <-> L g)

/-- Universal-start `DPW_k A` class without requiring start-node independence (Footnote 7). -/
def InGDPWkAJumpAllOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k => M.IsDet /\ forall g, F g -> (GAcceptsAll M g <-> L g)

/-- Existential-start `DPW_k A` class without requiring start-node independence (Footnote 7). -/
def InGDPWkAJumpExistsOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k => M.IsDet /\ forall g, F g -> (GAcceptsExists M g <-> L g)

/-- Universal-start `NPW_k A` class without requiring start-node independence (Footnote 7). -/
def InGNPWkAJumpAllOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k => forall g, F g -> (GAcceptsAll M g <-> L g)

/-- Existential-start `NPW_k A` class without requiring start-node independence (Footnote 7). -/
def InGNPWkAJumpExistsOn {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat)
    (L : LabeledGraph numSyms -> Prop) : Prop :=
  Exists fun M : GNPWA numSyms k => forall g, F g -> (GAcceptsExists M g <-> L g)

/-- Guide predicate on a graph family `F` (Section 7, pp. 19, 22): deterministic `k`-head GWA
that, from every starting node of every graph in `F`, halts and visits every node at least once. -/
def IsGuideOn {numSyms k : Nat} (G : GNPWA numSyms k) (F : GraphFamily numSyms) : Prop :=
  G.IsDet /\
  forall g : LabeledGraph numSyms, F g ->
    forall u : Fin g.numNodes,
      (Exists fun c : GConfig G g => GReach G g (gInitConfig G g u) c /\ GIsHalting G g c) /\
      (forall w : Fin g.numNodes,
        Exists fun c' : GConfig G g =>
          GReach G g (gInitConfig G g u) c' /\ Exists fun j : Fin k => c'.heads j = w)

/-- Searchable graph family (Section 7, p. 19): admits a `1`-head `NoJumps` guide. -/
def Searchable {numSyms : Nat} (F : GraphFamily numSyms) : Prop :=
  Exists fun G : GNPWA numSyms 1 => G.NoJumps /\ IsGuideOn G F

/-- `k`-searchable graph family with optional head-jumps (Section 7, p. 22). -/
def KSearchableJump {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat) : Prop :=
  Exists fun G : GNPWA numSyms k => IsGuideOn G F

/-- `k`-searchable graph family without head-jumps. -/
def KSearchableNoJump {numSyms : Nat} (F : GraphFamily numSyms) (k : Nat) : Prop :=
  Exists fun G : GNPWA numSyms k => G.NoJumps /\ IsGuideOn G F

/-- Any subfamily of a searchable family is searchable by the same guide (p. 19). -/
theorem searchable_subset {numSyms : Nat} {F F' : GraphFamily numSyms}
    (hsub : forall g, F' g -> F g) (hS : Searchable F) : Searchable F' := by
  cases hS with | intro G hG =>
  exact Exists.intro G (And.intro hG.1 (And.intro hG.2.1 fun g hg => hG.2.2 g (hsub g hg)))

/-- Any subfamily of a `k`-searchable family is `k`-searchable by the same guide. -/
theorem kSearchableJump_subset {numSyms k : Nat} {F F' : GraphFamily numSyms}
    (hsub : forall g, F' g -> F g) (hS : KSearchableJump F k) : KSearchableJump F' k := by
  cases hS with | intro G hG =>
  exact Exists.intro G (And.intro hG.1 fun g hg => hG.2 g (hsub g hg))

/-- Embed a `GPebTest` from `k'` heads into `k` heads (`k' <= k`). -/
def liftGPebTestHeads {numSyms k' k P : Nat} (hle : k' <= k) :
    GPebTest numSyms k' P -> GPebTest numSyms k P
  | .lab i s => .lab (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) s
  | .inedge i s => .inedge (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) s
  | .outedge i s => .outedge (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) s
  | .peb i x => .peb (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) x

/-- Embed a `GPebOp` from `k'` heads into `k` heads (`k' <= k`). -/
def liftGPebOpHeads {numSyms k' k P : Nat} (hle : k' <= k) :
    GPebOp numSyms k' P -> GPebOp numSyms k P
  | .stay => .stay
  | .inmove i s => .inmove (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) s
  | .outmove i s => .outmove (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) s
  | .drop i x => .drop (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) x
  | .retrieve x => .retrieve x
  | .jump i x => .jump (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) x

/-- Embed a `GPebLabel` from `k'` heads into `k` heads (`k' <= k`). -/
def liftGPebLabelHeads {numSyms k' k P : Nat} (hle : k' <= k) :
    GPebLabel numSyms k' P -> GPebLabel numSyms k P
  | .op o => .op (liftGPebOpHeads hle o)
  | .posTest t => .posTest (liftGPebTestHeads hle t)
  | .negTest t => .negTest (liftGPebTestHeads hle t)

/-- Embed a `GPebInstr` from `k'` heads into `k` heads (`k' <= k`). -/
def liftGPebInstrHeads {numSyms k' k Q P : Nat} (hle : k' <= k)
    (ins : GPebInstr numSyms k' Q P) : GPebInstr numSyms k Q P :=
  GPebInstr.mk ins.src (liftGPebLabelHeads hle ins.lbl) ins.dst

/-- Embed a `k'`-head `GNPWA` into `k` heads (`k' <= k`), leaving extra heads stationary. -/
def liftGNPWAHeads {numSyms k' k : Nat} (hle : k' <= k) (M : GNPWA numSyms k') : GNPWA numSyms k where
  numStates := M.numStates
  numPebbles := M.numPebbles
  init := M.init
  acc := M.acc
  instrs := M.instrs.map (liftGPebInstrHeads hle)

/-- `liftGPebTestHeads` is injective. -/
theorem liftGPebTestHeads_inj {numSyms k' k P : Nat} (hle : k' <= k)
    {t1 t2 : GPebTest numSyms k' P}
    (h : liftGPebTestHeads hle t1 = liftGPebTestHeads hle t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [liftGPebTestHeads] at h
  all_goals
    cases h with | intro h1 h2 =>
      subst h2; congr 1; apply Fin.ext; exact h1

/-- `liftGPebOpHeads` is injective. -/
theorem liftGPebOpHeads_inj {numSyms k' k P : Nat} (hle : k' <= k)
    {o1 o2 : GPebOp numSyms k' P}
    (h : liftGPebOpHeads hle o1 = liftGPebOpHeads hle o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [liftGPebOpHeads] at h
  . rfl
  . cases h with | intro h1 h2 => subst h2; congr 1; apply Fin.ext; exact h1
  . cases h with | intro h1 h2 => subst h2; congr 1; apply Fin.ext; exact h1
  . cases h with | intro h1 h2 => subst h2; congr 1; apply Fin.ext; exact h1
  . exact congrArg GPebOp.retrieve h
  . cases h with | intro h1 h2 => subst h2; congr 1; apply Fin.ext; exact h1

/-- `liftGPebInstrHeads` is injective. -/
theorem liftGPebInstrHeads_inj {numSyms k' k Q P : Nat} (hle : k' <= k)
    {i1 i2 : GPebInstr numSyms k' Q P}
    (h : liftGPebInstrHeads hle i1 = liftGPebInstrHeads hle i2) : i1 = i2 := by
  cases i1 with | mk s1 l1 d1 =>
  cases i2 with | mk s2 l2 d2 =>
  simp only [liftGPebInstrHeads, GPebInstr.mk.injEq] at h
  cases h with | intro hs h2 =>
  cases h2 with | intro hl hd =>
  subst hs; subst hd; congr 1
  cases l1 <;> cases l2 <;> simp [liftGPebLabelHeads] at hl
  . exact congrArg GPebLabel.op (liftGPebOpHeads_inj hle hl)
  . exact congrArg GPebLabel.posTest (liftGPebTestHeads_inj hle hl)
  . exact congrArg GPebLabel.negTest (liftGPebTestHeads_inj hle hl)

/-- `liftGNPWAHeads` preserves `IsDet`. -/
theorem liftGNPWAHeads_isDet {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    (hdet : M.IsDet) : (liftGNPWAHeads hle M).IsDet := by
  intro i1 i2 hm1 hm2 hsrc hne
  cases List.mem_map.mp hm1 with | intro a1 ha1 =>
  cases List.mem_map.mp hm2 with | intro a2 ha2 =>
  rw [<- ha1.2, <- ha2.2] at hsrc hne |-
  have hne' : Not (a1 = a2) := fun he => hne (congrArg (liftGPebInstrHeads hle) he)
  have hcomp := hdet a1 a2 ha1.1 ha2.1 hsrc hne'
  dsimp only [liftGPebInstrHeads]
  cases hl1 : a1.lbl <;> cases hl2 : a2.lbl <;>
    simp only [hl1, hl2, GPebLabel.IsComplement, liftGPebLabelHeads] at hcomp |-
  . exact congrArg (liftGPebTestHeads hle) hcomp
  . exact congrArg (liftGPebTestHeads hle) hcomp

/-- `liftGNPWAHeads` preserves `NoJumps`. -/
theorem liftGNPWAHeads_noJumps {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    (hnj : M.NoJumps) : (liftGNPWAHeads hle M).NoJumps := by
  intro ins hm
  cases List.mem_map.mp hm with | intro a ha =>
  rw [<- ha.2]
  have ha' := hnj a ha.1
  dsimp only [liftGPebInstrHeads]
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at ha'
    cases o <;> simp [liftGPebLabelHeads, liftGPebOpHeads, GPebLabel.IsNoJump, GPebOp.IsNoJump] at ha' |-
  | posTest _ | negTest _ => trivial

/-- Lift a `k'`-head configuration to `k` heads (`k' <= k`), fixing extra heads at `u0`. -/
def liftGConfigHeads {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    {g : LabeledGraph numSyms} (u0 : Fin g.numNodes) (c : GConfig M g) :
    GConfig (liftGNPWAHeads hle M) g :=
  GConfig.mk c.state
    (fun h => if hh : h.val < k' then c.heads (Fin.mk h.val hh) else u0) c.stack

/-- Project a `k`-head configuration of `liftGNPWAHeads` back to `k'` heads. -/
def projGConfigHeads {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    {g : LabeledGraph numSyms} (c : GConfig (liftGNPWAHeads hle M) g) : GConfig M g :=
  GConfig.mk c.state (fun i => c.heads (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle))) c.stack

/-- Exact step simulation for `liftGNPWAHeads` forward. -/
theorem gStep_liftGNPWAHeads_fwd {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    {g : LabeledGraph numSyms} (u0 : Fin g.numNodes) {c1 c2 : GConfig M g}
    (hst : GStep M g c1 c2) :
    GStep (liftGNPWAHeads hle M) g (liftGConfigHeads hle u0 c1) (liftGConfigHeads hle u0 c2) := by
  cases hst with | intro ins hi =>
  refine Exists.intro (liftGPebInstrHeads hle ins)
    (And.intro (List.mem_map.mpr (Exists.intro ins (And.intro hi.1 rfl))) ?_)
  refine And.intro hi.2.1 (And.intro hi.2.2.1 ?_)
  have hb := hi.2.2.2
  dsimp only [liftGPebInstrHeads, liftGConfigHeads]
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads]
      exact And.intro (funext fun h => by by_cases hh : h.val < k' <;> simp [hh, hb.1]) hb.2
    | inmove i sym =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads, i.isLt, dite_true]
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      by_cases hh : h.val < k'
      . simp only [hh, dite_true]
        exact hb.2.1 (Fin.mk h.val hh)
          (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
      . simp only [hh, dite_false]
    | outmove i sym =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads, i.isLt, dite_true]
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      by_cases hh : h.val < k'
      . simp only [hh, dite_true]
        exact hb.2.1 (Fin.mk h.val hh)
          (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
      . simp only [hh, dite_false]
    | drop i x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads, i.isLt, dite_true]
      exact And.intro hb.1 (And.intro
        (funext fun h => by by_cases hh : h.val < k' <;> simp [hh, hb.2.1]) hb.2.2)
    | retrieve x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads]
      exact And.intro (funext fun h => by by_cases hh : h.val < k' <;> simp [hh, hb.1]) hb.2
    | jump i x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads, i.isLt, dite_true]
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      by_cases hh : h.val < k'
      . simp only [hh, dite_true]
        exact hb.2.1 (Fin.mk h.val hh)
          (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
      . simp only [hh, dite_false]
  | posTest tst =>
    rw [hlbl] at hb
    simp only [liftGPebLabelHeads]
    refine And.intro ?_ (And.intro
      (funext fun h => by by_cases hh : h.val < k' <;> simp [hh, hb.2.1]) hb.2.2)
    cases tst <;> simp only [liftGPebTestHeads, gEvalTest, Fin.isLt, dite_true] <;> exact hb.1
  | negTest tst =>
    rw [hlbl] at hb
    simp only [liftGPebLabelHeads]
    refine And.intro ?_ (And.intro
      (funext fun h => by by_cases hh : h.val < k' <;> simp [hh, hb.2.1]) hb.2.2)
    cases tst <;> simp only [liftGPebTestHeads, gEvalTest, Fin.isLt, dite_true] <;> exact hb.1

/-- Exact step simulation for `liftGNPWAHeads` backward (projection). -/
theorem gStep_liftGNPWAHeads_bwd {numSyms k' k : Nat} (hle : k' <= k) {M : GNPWA numSyms k'}
    {g : LabeledGraph numSyms} {c1 c2 : GConfig (liftGNPWAHeads hle M) g}
    (hst : GStep (liftGNPWAHeads hle M) g c1 c2) :
    GStep M g (projGConfigHeads hle c1) (projGConfigHeads hle c2) := by
  cases hst with | intro ins hi =>
  cases List.mem_map.mp hi.1 with | intro a ha =>
  rw [<- ha.2] at hi
  refine Exists.intro a (And.intro ha.1 (And.intro hi.2.1 (And.intro hi.2.2.1 ?_)))
  have hb := hi.2.2.2
  dsimp only [liftGPebInstrHeads, projGConfigHeads] at hb |-
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      exact And.intro (funext fun i => congrFun hb.1 _) hb.2
    | inmove i sym =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      exact hb.2.1 (Fin.mk h.val (Nat.lt_of_lt_of_le h.isLt hle))
        (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
    | outmove i sym =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      exact hb.2.1 (Fin.mk h.val (Nat.lt_of_lt_of_le h.isLt hle))
        (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
    | drop i x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      exact And.intro hb.1 (And.intro (funext fun h => congrFun hb.2.1 _) hb.2.2)
    | retrieve x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      exact And.intro (funext fun h => congrFun hb.1 _) hb.2
    | jump i x =>
      simp only [liftGPebLabelHeads, liftGPebOpHeads] at hb
      refine And.intro hb.1 (And.intro (fun h hne => ?_) hb.2.2)
      exact hb.2.1 (Fin.mk h.val (Nat.lt_of_lt_of_le h.isLt hle))
        (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; exact this)))
  | posTest tst =>
    rw [hlbl] at hb; simp only [liftGPebLabelHeads] at hb
    refine And.intro ?_ (And.intro (funext fun h => congrFun hb.2.1 _) hb.2.2)
    cases tst <;> simp only [liftGPebTestHeads, gEvalTest] at hb <;> exact hb.1
  | negTest tst =>
    rw [hlbl] at hb; simp only [liftGPebLabelHeads] at hb
    refine And.intro ?_ (And.intro (funext fun h => congrFun hb.2.1 _) hb.2.2)
    cases tst <;> simp only [liftGPebTestHeads, gEvalTest] at hb <;> exact hb.1

/-- Monotonicity of `k`-searchability (p. 23): if `F` is `k'`-searchable and `k' <= k`, then `F`
is `k`-searchable (preserving `NoJumps`). -/
theorem kSearchableJump_mono {numSyms k' k : Nat} (hle : k' <= k) {F : GraphFamily numSyms}
    (hS : KSearchableJump F k') : KSearchableJump F k := by
  cases hS with | intro G hG =>
  refine Exists.intro (liftGNPWAHeads hle G) (And.intro (liftGNPWAHeads_isDet hle hG.1) ?_)
  intro g hg u
  have hinit : liftGConfigHeads hle u (gInitConfig G g u) = gInitConfig (liftGNPWAHeads hle G) g u := by
    unfold liftGConfigHeads gInitConfig constTuple liftGNPWAHeads
    congr 1; funext h; by_cases hh : h.val < k' <;> simp [hh]
  cases hG.2 g hg u with | intro hhalt hvis =>
  constructor
  . cases hhalt with | intro c hc =>
    refine Exists.intro (liftGConfigHeads hle u c) (And.intro ?_ ?_)
    . rw [<- hinit]
      exact RTC.map (liftGConfigHeads hle u) (fun _ _ h => gStep_liftGNPWAHeads_fwd hle u h) hc.1
    . intro c' hst
      have hst' := gStep_liftGNPWAHeads_bwd hle hst
      have hproj : projGConfigHeads hle (liftGConfigHeads hle u c) = c := by
        cases c with | mk st hd stck =>
        unfold projGConfigHeads liftGConfigHeads; congr 1
        funext i; simp only [i.isLt, dite_true]
      rw [hproj] at hst'
      exact hc.2 _ hst'
  . intro w
    cases hvis w with | intro c' hc' =>
    cases hc'.2 with | intro j hj =>
    refine Exists.intro (liftGConfigHeads hle u c') (And.intro ?_ ?_)
    . rw [<- hinit]
      exact RTC.map (liftGConfigHeads hle u) (fun _ _ h => gStep_liftGNPWAHeads_fwd hle u h) hc'.1
    . refine Exists.intro (Fin.mk j.val (Nat.lt_of_lt_of_le j.isLt hle)) ?_
      dsimp only [liftGConfigHeads]; simp only [j.isLt, dite_true]; exact hj

/-- Every searchable family (`1`-searchable, no jumps) is `k`-searchable for every `k >= 1`. -/
theorem searchable_implies_kSearchableJump {numSyms k : Nat} (hk : 1 <= k)
    {F : GraphFamily numSyms} (hS : Searchable F) : KSearchableJump F k := by
  cases hS with | intro G hG =>
  exact kSearchableJump_mono hk (Exists.intro G hG.2)

/-! ## Section 4: Lemma 7.1 (Graph Automata to Logic via McNaughton-Yamada and Stratification) -/

/-! ### Part 4A: Graph Computation Closure `Phi#` (McNaughton-Yamada) -/

/-- An `m x m` matrix of `2k`-ary transition graph formulas with `n` outer parameter variables. -/
abbrev GMatrixPhi (numSyms k n m : Nat) : Type :=
  Fin m -> Fin m -> GFormula numSyms k (n + 2 * k)

/-- Nonempty path relation in `Phi` whose strictly intermediate states all satisfy `r.val < bound`. -/
inductive GMatrixPathBounded {numSyms k n m : Nat} (g : LabeledGraph numSyms)
    (env : Fin n -> Fin g.numNodes) (Phi : GMatrixPhi numSyms k n m) (bound : Nat) :
    Fin m -> (Fin k -> Fin g.numNodes) -> Fin m -> (Fin k -> Fin g.numNodes) -> Prop where
  -- Single-step transition in `Phi`.
  | single {p q : Fin m} {a b : Fin k -> Fin g.numNodes}
      (h : evalGFormula g (Phi p q) (append2k env a b)) :
      GMatrixPathBounded g env Phi bound p a q b
  -- Step through an intermediate state `r` with `r.val < bound`.
  | step {p r q : Fin m} {a c b : Fin k -> Fin g.numNodes}
      (hr : r.val < bound) (h1 : evalGFormula g (Phi p r) (append2k env a c))
      (h2 : GMatrixPathBounded g env Phi bound r c q b) :
      GMatrixPathBounded g env Phi bound p a q b

/-- Full nonempty path relation `Phi#` across all `m` states. -/
abbrev GMatrixPath {numSyms k n m : Nat} (g : LabeledGraph numSyms)
    (env : Fin n -> Fin g.numNodes) (Phi : GMatrixPhi numSyms k n m) :
    Fin m -> (Fin k -> Fin g.numNodes) -> Fin m -> (Fin k -> Fin g.numNodes) -> Prop :=
  GMatrixPathBounded g env Phi m

/-- Deterministic matrix predicate: each `(p, a)` has at most one `(q, b)` transition. -/
def GIsDetMatrix {numSyms k n m : Nat} (Phi : GMatrixPhi numSyms k n m) : Prop :=
  forall (g : LabeledGraph numSyms) (env : Fin n -> Fin g.numNodes)
    (p q1 q2 : Fin m) (a b1 b2 : Fin k -> Fin g.numNodes),
    evalGFormula g (Phi p q1) (append2k env a b1) ->
    evalGFormula g (Phi p q2) (append2k env a b2) ->
    q1 = q2 /\ b1 = b2

/-- Final state of a transition matrix `Phi`: has no outgoing transitions on any graph. -/
def GIsFinalState {numSyms k n m : Nat} (Phi : GMatrixPhi numSyms k n m) (q : Fin m) : Prop :=
  forall (g : LabeledGraph numSyms) (env : Fin n -> Fin g.numNodes)
    (a b : Fin k -> Fin g.numNodes) (r : Fin m),
    Not (evalGFormula g (Phi q r) (append2k env a b))

/-- Semi-determinism of a matrix `Psi` relative to final states of `Phi`. -/
def GIsSemiDetMatrix {numSyms k n m : Nat} (Phi Psi : GMatrixPhi numSyms k n m) : Prop :=
  forall (g : LabeledGraph numSyms) (env : Fin n -> Fin g.numNodes)
    (p q1 q2 : Fin m) (a b1 b2 : Fin k -> Fin g.numNodes),
    GIsFinalState Phi q1 -> GIsFinalState Phi q2 ->
    evalGFormula g (Psi p q1) (append2k env a b1) ->
    evalGFormula g (Psi p q2) (append2k env a b2) ->
    q1 = q2 /\ b1 = b2

/-- Transitivity of `GMatrixPathBounded` through an intermediate state `< bound`. -/
theorem gMatrixPathBounded_trans {numSyms k n m : Nat} {g : LabeledGraph numSyms}
    {env : Fin n -> Fin g.numNodes} {Phi : GMatrixPhi numSyms k n m} {bound : Nat}
    {p r q : Fin m} {a c b : Fin k -> Fin g.numNodes}
    (hr : r.val < bound) (h1 : GMatrixPathBounded g env Phi bound p a r c)
    (h2 : GMatrixPathBounded g env Phi bound r c q b) :
    GMatrixPathBounded g env Phi bound p a q b := by
  induction h1 with
  | single hs => exact GMatrixPathBounded.step hr hs h2
  | step hr' hs _ ih => exact GMatrixPathBounded.step hr' hs (ih hr h2)

/-- Monotonicity of `GMatrixPathBounded` in the intermediate-state bound. -/
theorem gMatrixPathBounded_mono {numSyms k n m : Nat} {g : LabeledGraph numSyms}
    {env : Fin n -> Fin g.numNodes} {Phi : GMatrixPhi numSyms k n m} {b1 b2 : Nat}
    (hle : b1 <= b2) {p q : Fin m} {a b : Fin k -> Fin g.numNodes}
    (h : GMatrixPathBounded g env Phi b1 p a q b) :
    GMatrixPathBounded g env Phi b2 p a q b := by
  induction h with
  | single hs => exact GMatrixPathBounded.single hs
  | step hr hs _ ih => exact GMatrixPathBounded.step (Nat.lt_of_lt_of_le hr hle) hs ih

/-- Bounded-path determinism: in a deterministic matrix, any two paths with intermediate states
`< bound` that end at states `>= bound` must agree on endpoint state and tuple. -/
theorem gMatrixPathBounded_det {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hdet : GIsDetMatrix Phi) {g : LabeledGraph numSyms} {env : Fin n -> Fin g.numNodes}
    {bound : Nat} {p q1 q2 : Fin m} {a b1 b2 : Fin k -> Fin g.numNodes}
    (h1 : GMatrixPathBounded g env Phi bound p a q1 b1)
    (h2 : GMatrixPathBounded g env Phi bound p a q2 b2)
    (hq1 : bound <= q1.val) (hq2 : bound <= q2.val) :
    q1 = q2 /\ b1 = b2 := by
  induction h1 with
  | single hs1 =>
    cases h2 with
    | single hs2 => exact hdet g env _ _ _ _ _ _ hs1 hs2
    | step hr2 hs2 _ =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      rw [heq.1] at hq1; exact absurd hr2 (Nat.not_lt_of_ge hq1)
  | step hr1 hs1 _ ih =>
    cases h2 with
    | single hs2 =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      rw [<- heq.1] at hq2; exact absurd hr1 (Nat.not_lt_of_ge hq2)
    | step hr2 hs2 hrest2 =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      cases heq with | intro hreq hceq =>
      subst hreq; subst hceq
      exact ih hrest2 hq1

/-- Final-state determinism for full nonempty paths `GMatrixPath`. -/
theorem gMatrixPath_final_det {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hdet : GIsDetMatrix Phi) {g : LabeledGraph numSyms} {env : Fin n -> Fin g.numNodes}
    {p q1 q2 : Fin m} {a b1 b2 : Fin k -> Fin g.numNodes}
    (hf1 : GIsFinalState Phi q1) (hf2 : GIsFinalState Phi q2)
    (h1 : GMatrixPath g env Phi p a q1 b1) (h2 : GMatrixPath g env Phi p a q2 b2) :
    q1 = q2 /\ b1 = b2 := by
  induction h1 with
  | single hs1 =>
    cases h2 with
    | single hs2 => exact hdet g env _ _ _ _ _ _ hs1 hs2
    | step _ hs2 hrest2 =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      cases heq with | intro hq hc =>
      subst hq; subst hc
      cases hrest2 with
      | single hs' => exact False.elim (hf1 g env _ _ _ hs')
      | step _ hs' _ => exact False.elim (hf1 g env _ _ _ hs')
  | step _ hs1 hrest1 ih =>
    cases h2 with
    | single hs2 =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      cases heq with | intro hq hc =>
      subst hq; subst hc
      cases hrest1 with
      | single hs' => exact False.elim (hf2 g env _ _ _ hs')
      | step _ hs' _ => exact False.elim (hf2 g env _ _ _ hs')
    | step _ hs2 hrest2 =>
      have heq := hdet g env _ _ _ _ _ _ hs1 hs2
      cases heq with | intro hreq hceq =>
      subst hreq; subst hceq
      exact ih hf1 hrest2

/-- Decomposition of `GMatrixPathBounded` at bound `l + 1` into paths bounded by `l` and
`RTC` of self-loops at `l`. -/
theorem gMatrixPathBounded_succ_iff {numSyms k n m : Nat} {g : LabeledGraph numSyms}
    {env : Fin n -> Fin g.numNodes} {Phi : GMatrixPhi numSyms k n m}
    (l : Fin m) (p q : Fin m) (a b : Fin k -> Fin g.numNodes) :
    GMatrixPathBounded g env Phi (l.val + 1) p a q b <->
      GMatrixPathBounded g env Phi l.val p a q b \/
      Exists fun z1 : Fin k -> Fin g.numNodes =>
        Exists fun z2 : Fin k -> Fin g.numNodes =>
          GMatrixPathBounded g env Phi l.val p a l z1 /\
          RTC (fun x y => GMatrixPathBounded g env Phi l.val l x l y) z1 z2 /\
          GMatrixPathBounded g env Phi l.val l z2 q b := by
  constructor
  . intro h
    induction h with
    | single hs => exact Or.inl (GMatrixPathBounded.single hs)
    | @step p r q a c b hr hs _ ih =>
      by_cases hrl : r = l
      . subst hrl
        cases ih with
        | inl hrest =>
          exact Or.inr (Exists.intro c (Exists.intro c
            (And.intro (GMatrixPathBounded.single hs) (And.intro (RTC.refl c) hrest))))
        | inr hex =>
          cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
          exact Or.inr (Exists.intro c (Exists.intro z2
            (And.intro (GMatrixPathBounded.single hs)
              (And.intro (RTC.step hz2.1 hz2.2.1) hz2.2.2))))
      . have hrlt : r.val < l.val := by
          have hne : Not (r.val = l.val) := fun he => hrl (Fin.ext he)
          omega
        cases ih with
        | inl hrest => exact Or.inl (GMatrixPathBounded.step hrlt hs hrest)
        | inr hex =>
          cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
          exact Or.inr (Exists.intro z1 (Exists.intro z2
            (And.intro (GMatrixPathBounded.step hrlt hs hz2.1) hz2.2)))
  . intro h
    cases h with
    | inl h0 => exact gMatrixPathBounded_mono (Nat.le_succ l.val) h0
    | inr hex =>
      cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
      have hhead := hz2.1
      have hrtc := hz2.2.1
      have htail := hz2.2.2
      clear hz2
      have hmid : forall x y, RTC (fun a0 b0 => GMatrixPathBounded g env Phi l.val l a0 l b0) x y ->
          GMatrixPathBounded g env Phi l.val l y q b ->
          GMatrixPathBounded g env Phi (l.val + 1) l x q b := by
        intro x y hr
        induction hr with
        | refl _ => intro ht; exact gMatrixPathBounded_mono (Nat.le_succ l.val) ht
        | step hloop _ ih =>
          intro ht
          exact gMatrixPathBounded_trans (Nat.lt_succ_self l.val)
            (gMatrixPathBounded_mono (Nat.le_succ l.val) hloop) (ih ht)
      exact gMatrixPathBounded_trans (Nat.lt_succ_self l.val)
        (gMatrixPathBounded_mono (Nat.le_succ l.val) hhead) (hmid z1 z2 hrtc htail)

/-- Variable-renaming helper mapping `env, x, y` to `env, a, z1` inside `gEx2k`. -/
def gMYMapFirst (n k : Nat) (i : Fin (n + 2 * k)) : Fin ((n + 2 * k) + 2 * k) :=
  if h1 : i.val < n then
    Fin.mk i.val (by omega)
  else if h2 : i.val < n + k then
    Fin.mk i.val (by omega)
  else
    Fin.mk (n + 2 * k + (i.val - (n + k))) (by have := i.isLt; omega)

/-- Variable-renaming helper mapping `env, x, y` to `env, z2, b` inside `gEx2k`. -/
def gMYMapLast (n k : Nat) (i : Fin (n + 2 * k)) : Fin ((n + 2 * k) + 2 * k) :=
  if h1 : i.val < n then
    Fin.mk i.val (by omega)
  else if h2 : i.val < n + k then
    Fin.mk (n + 3 * k + (i.val - n)) (by omega)
  else
    Fin.mk i.val (by have := i.isLt; omega)

/-- Variable-renaming helper embedding outer `env` into `(n + 2 * k) + 2 * k`. -/
def gMYMapEnv (n k : Nat) (i : Fin n) : Fin ((n + 2 * k) + 2 * k) :=
  Fin.mk i.val (by have := i.isLt; omega)

/-- Environment equation for `gMYMapFirst`. -/
theorem gMYMapFirst_eval {alpha : Type} {n k : Nat} (env : Fin n -> alpha)
    (a b z1 z2 : Fin k -> alpha) :
    (fun i => append2k (append2k env a b) z1 z2 (gMYMapFirst n k i)) = append2k env a z1 := by
  funext i; unfold gMYMapFirst append2k
  by_cases h1 : i.val < n
  . have h1a : i.val < n + 2 * k := by omega
    simp only [h1, h1a, dite_true]
  . by_cases h2 : i.val < n + k
    . have h2a : i.val < n + 2 * k := by omega
      simp only [h1, h2, h2a, dite_false, dite_true]
    . have h3a : Not (n + 2 * k + (i.val - (n + k)) < n + 2 * k) := by omega
      have h3b : n + 2 * k + (i.val - (n + k)) < n + 2 * k + k := by have := i.isLt; omega
      simp only [h1, h2, h3a, h3b, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Environment equation for `gMYMapLast`. -/
theorem gMYMapLast_eval {alpha : Type} {n k : Nat} (env : Fin n -> alpha)
    (a b z1 z2 : Fin k -> alpha) :
    (fun i => append2k (append2k env a b) z1 z2 (gMYMapLast n k i)) = append2k env z2 b := by
  funext i; unfold gMYMapLast append2k
  by_cases h1 : i.val < n
  . have h1a : i.val < n + 2 * k := by omega
    simp only [h1, h1a, dite_true]
  . by_cases h2 : i.val < n + k
    . have h2a : Not (n + 3 * k + (i.val - n) < n + 2 * k) := by omega
      have h2b : Not (n + 3 * k + (i.val - n) < n + 2 * k + k) := by omega
      simp only [h1, h2, h2a, h2b, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    . have h3a : i.val < n + 2 * k := i.isLt
      simp only [h1, h2, h3a, dite_false, dite_true]

/-- Environment equation for `gMYMapEnv`. -/
theorem gMYMapEnv_eval {alpha : Type} {n k : Nat} (env : Fin n -> alpha)
    (a b z1 z2 : Fin k -> alpha) :
    (fun i => append2k (append2k env a b) z1 z2 (gMYMapEnv n k i)) = env := by
  funext i; unfold gMYMapEnv append2k
  have h1 : i.val < n := i.isLt
  have h2 : i.val < n + 2 * k := by omega
  simp only [h1, h2, dite_true]

/-- One McNaughton-Yamada state-elimination step adding state `l` to the allowed intermediates. -/
def gMYStep {numSyms k n m : Nat} (Phi : GMatrixPhi numSyms k n m) (l : Fin m) :
    GMatrixPhi numSyms k n m :=
  fun p q =>
    .disj (Phi p q)
      (gEx2k
        (.conj (gRenameVars (gMYMapFirst n k) (Phi p l))
          (.conj
            (.tc (gRenameVars (liftVar2k k (gMYMapEnv n k)) (Phi l l))
              (fun i => Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega))
              (fun i => Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega)))
            (gRenameVars (gMYMapLast n k) (Phi l q)))))

/-- Exact semantics of `gMYStep`. -/
theorem evalGFormula_gMYStep {numSyms k n m : Nat} (g : LabeledGraph numSyms)
    (Phi : GMatrixPhi numSyms k n m) (l p q : Fin m)
    (env : Fin n -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gMYStep Phi l p q) (append2k env a b) <->
      evalGFormula g (Phi p q) (append2k env a b) \/
      Exists fun z1 : Fin k -> Fin g.numNodes =>
        Exists fun z2 : Fin k -> Fin g.numNodes =>
          evalGFormula g (Phi p l) (append2k env a z1) /\
          RTC (fun x y => evalGFormula g (Phi l l) (append2k env x y)) z1 z2 /\
          evalGFormula g (Phi l q) (append2k env z2 b) := by
  unfold gMYStep
  simp only [evalGFormula, evalGFormula_gEx2k]
  constructor
  . intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr hex =>
      cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
      have hf1 := (evalGFormula_gRenameVars g (gMYMapFirst n k) (Phi p l) _).mp hz2.1
      rw [gMYMapFirst_eval] at hf1
      have hf3 := (evalGFormula_gRenameVars g (gMYMapLast n k) (Phi l q) _).mp hz2.2.2
      rw [gMYMapLast_eval] at hf3
      have hz1Eq : (fun i : Fin k => append2k (append2k env a b) z1 z2
          (Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega))) = z1 := by
        funext i; unfold append2k
        have h1 : Not (n + 2 * k + i.val < n + 2 * k) := by omega
        have h2 : n + 2 * k + i.val < n + 2 * k + k := by have := i.isLt; omega
        simp only [h1, h2, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
      have hz2Eq : (fun i : Fin k => append2k (append2k env a b) z1 z2
          (Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega))) = z2 := by
        funext i; unfold append2k
        have h1 : Not (n + 3 * k + i.val < n + 2 * k) := by omega
        have h2 : Not (n + 3 * k + i.val < n + 2 * k + k) := by omega
        simp only [h1, h2, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      have htc := hz2.2.1
      rw [hz1Eq, hz2Eq] at htc
      have htc' : RTC (fun x y => evalGFormula g (Phi l l) (append2k env x y)) z1 z2 :=
        RTC.mono (fun x y hxy => by
          have hxy' := (evalGFormula_gRenameVars g (liftVar2k k (gMYMapEnv n k)) (Phi l l) _).mp hxy
          rw [append2k_comp_liftVar2k, gMYMapEnv_eval] at hxy'; exact hxy') htc
      exact Or.inr (Exists.intro z1 (Exists.intro z2 (And.intro hf1 (And.intro htc' hf3))))
  . intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr hex =>
      cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
      refine Or.inr (Exists.intro z1 (Exists.intro z2 (And.intro ?_ (And.intro ?_ ?_))))
      . exact (evalGFormula_gRenameVars g (gMYMapFirst n k) (Phi p l) _).mpr
          (by rw [gMYMapFirst_eval]; exact hz2.1)
      . have hz1Eq : (fun i : Fin k => append2k (append2k env a b) z1 z2
            (Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega))) = z1 := by
          funext i; unfold append2k
          have h1 : Not (n + 2 * k + i.val < n + 2 * k) := by omega
          have h2 : n + 2 * k + i.val < n + 2 * k + k := by have := i.isLt; omega
          simp only [h1, h2, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
        have hz2Eq : (fun i : Fin k => append2k (append2k env a b) z1 z2
            (Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega))) = z2 := by
          funext i; unfold append2k
          have h1 : Not (n + 3 * k + i.val < n + 2 * k) := by omega
          have h2 : Not (n + 3 * k + i.val < n + 2 * k + k) := by omega
          simp only [h1, h2, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hz1Eq, hz2Eq]
        exact RTC.mono (fun x y hxy =>
          (evalGFormula_gRenameVars g (liftVar2k k (gMYMapEnv n k)) (Phi l l) _).mpr
            (by rw [append2k_comp_liftVar2k, gMYMapEnv_eval]; exact hxy)) hz2.2.1
      . exact (evalGFormula_gRenameVars g (gMYMapLast n k) (Phi l q) _).mpr
          (by rw [gMYMapLast_eval]; exact hz2.2.2)

/-- Iterated McNaughton-Yamada matrix `Phi^(l)` allowing intermediates `< l`. -/
def gMYIter {numSyms k n m : Nat} (Phi : GMatrixPhi numSyms k n m) :
    (l : Nat) -> l <= m -> GMatrixPhi numSyms k n m
  | 0, _ => Phi
  | l + 1, hle => gMYStep (gMYIter Phi l (Nat.le_of_succ_le hle)) (Fin.mk l hle)

/-- Full computation-closure matrix `Phi#` (`gMYIter Phi m`). -/
def gCompClosure {numSyms k n m : Nat} (Phi : GMatrixPhi numSyms k n m) :
    GMatrixPhi numSyms k n m :=
  gMYIter Phi m (Nat.le_refl m)

/-- Exact path semantics of `gMYIter`. -/
theorem evalGFormula_gMYIter {numSyms k n m : Nat} (g : LabeledGraph numSyms)
    (Phi : GMatrixPhi numSyms k n m) :
    forall (l : Nat) (hle : l <= m) (p q : Fin m)
      (env : Fin n -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes),
      evalGFormula g (gMYIter Phi l hle p q) (append2k env a b) <->
        GMatrixPathBounded g env Phi l p a q b
  | 0, _, p, q, env, a, b => by
    unfold gMYIter
    constructor
    . intro h; exact GMatrixPathBounded.single h
    . intro h; cases h with
      | single hs => exact hs
      | step hr _ _ => exact absurd hr (Nat.not_lt_zero _)
  | l + 1, hle, p, q, env, a, b => by
    unfold gMYIter
    have ih := evalGFormula_gMYIter g Phi l (Nat.le_of_succ_le hle)
    rw [evalGFormula_gMYStep, gMatrixPathBounded_succ_iff (Fin.mk l hle)]
    constructor
    . intro h; cases h with
      | inl h0 => exact Or.inl ((ih p q env a b).mp h0)
      | inr hex =>
        cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
        refine Or.inr (Exists.intro z1 (Exists.intro z2 (And.intro
          ((ih p (Fin.mk l hle) env a z1).mp hz2.1)
          (And.intro (RTC.mono (fun x y hxy => (ih (Fin.mk l hle) (Fin.mk l hle) env x y).mp hxy) hz2.2.1)
            ((ih (Fin.mk l hle) q env z2 b).mp hz2.2.2)))))
    . intro h; cases h with
      | inl h0 => exact Or.inl ((ih p q env a b).mpr h0)
      | inr hex =>
        cases hex with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
        refine Or.inr (Exists.intro z1 (Exists.intro z2 (And.intro
          ((ih p (Fin.mk l hle) env a z1).mpr hz2.1)
          (And.intro (RTC.mono (fun x y hxy => (ih (Fin.mk l hle) (Fin.mk l hle) env x y).mpr hxy) hz2.2.1)
            ((ih (Fin.mk l hle) q env z2 b).mpr hz2.2.2)))))

/-- Exact path semantics of `gCompClosure` (`Phi#`). -/
theorem evalGFormula_gCompClosure {numSyms k n m : Nat} (g : LabeledGraph numSyms)
    (Phi : GMatrixPhi numSyms k n m) (p q : Fin m)
    (env : Fin n -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gCompClosure Phi p q) (append2k env a b) <->
      GMatrixPath g env Phi p a q b :=
  evalGFormula_gMYIter g Phi m (Nat.le_refl m) p q env a b

/-- Graph Lemma 5.1 Part 1: if `Phi` is deterministic, `gCompClosure Phi` is semi-deterministic. -/
theorem gLemma5_1_part1_semiDet {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hdet : GIsDetMatrix Phi) : GIsSemiDetMatrix Phi (gCompClosure Phi) := by
  intro g env p q1 q2 a b1 b2 hf1 hf2 h1 h2
  exact gMatrixPath_final_det hdet hf1 hf2
    ((evalGFormula_gCompClosure g Phi p q1 env a b1).mp h1)
    ((evalGFormula_gCompClosure g Phi p q2 env a b2).mp h2)

/-- `gMYIter` preserves `GIsNNFPosTC` (and hence `GIsPosTC true`). -/
theorem gMYIter_isNNFPosTC {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hnnf : forall p q, GIsNNFPosTC (Phi p q)) :
    forall (l : Nat) (hle : l <= m) (p q : Fin m), GIsNNFPosTC (gMYIter Phi l hle p q)
  | 0, _, p, q => hnnf p q
  | l + 1, hle, p, q => by
    have ih := gMYIter_isNNFPosTC hnnf l (Nat.le_of_succ_le hle)
    unfold gMYIter gMYStep gEx2k
    refine And.intro (ih p q) ?_
    apply (gExMany_preserves (F := fun _ => True) (2 * k) _).2.2
    exact And.intro (gIsNNFPosTC_gRenameVars _ _ (ih p (Fin.mk l hle)))
      (And.intro (gIsNNFPosTC_gRenameVars _ _ (ih (Fin.mk l hle) (Fin.mk l hle)))
        (gIsNNFPosTC_gRenameVars _ _ (ih (Fin.mk l hle) q)))

/-- Graph Lemma 5.1 Part 2: `gCompClosure` preserves `GIsNNFPosTC` and `GIsPosTC true`. -/
theorem gLemma5_1_part2_posTC {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hnnf : forall p q, GIsNNFPosTC (Phi p q)) (p q : Fin m) :
    GIsNNFPosTC (gCompClosure Phi p q) /\ GIsPosTC true (gCompClosure Phi p q) := by
  have h := gMYIter_isNNFPosTC hnnf m (Nat.le_refl m) p q
  exact And.intro h (gIsNNFPosTC_implies_isPosTC h)

/-- `gMYIter` preserves global `GIsDTC` whenever `Phi` is deterministic. -/
theorem gMYIter_isDTC {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hdet : GIsDetMatrix Phi) (hdtc : forall p q, GIsDTC (Phi p q)) :
    forall (l : Nat) (hle : l <= m) (p q : Fin m), GIsDTC (gMYIter Phi l hle p q)
  | 0, _, p, q => hdtc p q
  | l + 1, hle, p, q => by
    have ih := gMYIter_isDTC hdet hdtc l (Nat.le_of_succ_le hle)
    unfold gMYIter gMYStep gEx2k
    refine And.intro (ih p q) ?_
    apply (gExMany_preserves (F := fun _ => True) (2 * k) _).1
    have hfuncL : GIsFunctional (gMYIter Phi l (Nat.le_of_succ_le hle) (Fin.mk l hle) (Fin.mk l hle)) := by
      intro g _ env a b1 b2 h1 h2
      have hp1 := (evalGFormula_gMYIter g Phi l (Nat.le_of_succ_le hle) _ _ env a b1).mp h1
      have hp2 := (evalGFormula_gMYIter g Phi l (Nat.le_of_succ_le hle) _ _ env a b2).mp h2
      exact (gMatrixPathBounded_det hdet hp1 hp2 (Nat.le_refl l) (Nat.le_refl l)).2
    exact And.intro (gIsDTCOn_gRenameVars _ _ (ih p (Fin.mk l hle)))
      (And.intro (And.intro (gIsDTCOn_gRenameVars _ _ (ih (Fin.mk l hle) (Fin.mk l hle)))
          (gIsFunctionalOn_gRenameVars (gMYMapEnv n k) _ hfuncL))
        (gIsDTCOn_gRenameVars _ _ (ih (Fin.mk l hle) q)))

/-- Graph Lemma 5.1 Part 3: for a deterministic matrix of `GIsDTC /\ GIsNNFPosTC` entries,
`gCompClosure` produces global `GIsPosDTC /\ GIsNNFPosTC` formulas. -/
theorem gLemma5_1_part3_posDTC {numSyms k n m : Nat} {Phi : GMatrixPhi numSyms k n m}
    (hdet : GIsDetMatrix Phi) (hdtc : forall p q, GIsDTC (Phi p q))
    (hnnf : forall p q, GIsNNFPosTC (Phi p q)) (p q : Fin m) :
    GIsPosDTC (gCompClosure Phi p q) /\ GIsNNFPosTC (gCompClosure Phi p q) := by
  have h1 := gMYIter_isDTC hdet hdtc m (Nat.le_refl m) p q
  have h2 := gLemma5_1_part2_posTC hnnf p q
  exact And.intro (And.intro h1 h2.2) h2.1

/-! ### Part 4B: Canonical Stack Stratification with Post-`drop` Separation -/

/-- Canonical stack of depth `d <= P` holding `env : Fin d -> Fin g.numNodes` bottom-up
(slot `0` at bottom, slot `d - 1` on top). -/
def canonStack {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (d : Nat), d <= P -> (Fin d -> Fin g.numNodes) -> GPebStack g P
  | 0, _, _ => []
  | d + 1, hle, env =>
    Prod.mk (Fin.mk d hle) (env (Fin.mk d (Nat.lt_succ_self d))) ::
      canonStack d (Nat.le_of_succ_le hle) (fun i => env (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))

/-- `canonStack` on `snocEnv env w` pushes `(d, w)` onto `canonStack d env`. -/
theorem canonStack_snoc {numSyms P d : Nat} {g : LabeledGraph numSyms}
    (hle : d + 1 <= P) (env : Fin d -> Fin g.numNodes) (w : Fin g.numNodes) :
    canonStack (d + 1) hle (snocEnv env w) =
      Prod.mk (Fin.mk d hle) w :: canonStack d (Nat.le_of_succ_le hle) env := by
  have hw : snocEnv env w (Fin.mk d (Nat.lt_succ_self d)) = w := by
    unfold snocEnv; simp only [Nat.lt_irrefl, dite_false]
  have htail : (fun i : Fin d => snocEnv env w (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) = env := by
    funext i; unfold snocEnv; simp only [i.isLt, dite_true]
  conv => lhs; unfold canonStack
  rw [hw, htail]

/-- Membership characterization for `canonStack`. -/
theorem mem_canonStack_iff {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (d : Nat) (hle : d <= P) (env : Fin d -> Fin g.numNodes)
      (r : Fin P) (w : Fin g.numNodes),
      Membership.mem (canonStack d hle env) (Prod.mk r w) <->
        Exists fun hr : r.val < d => env (Fin.mk r.val hr) = w
  | 0, _, _, _, _ => by
    unfold canonStack; simp only [List.not_mem_nil, false_iff]
    intro h; cases h with | intro hr _ => exact Nat.not_lt_zero _ hr
  | d + 1, hle, env, r, w => by
    unfold canonStack
    rw [List.mem_cons, mem_canonStack_iff d (Nat.le_of_succ_le hle)]
    constructor
    . intro h; cases h with
      | inl he =>
        have hr : r = Fin.mk d hle := (Prod.mk.inj he).1
        have hw : w = env (Fin.mk d (Nat.lt_succ_self d)) := (Prod.mk.inj he).2
        subst hr; subst hw
        exact Exists.intro (Nat.lt_succ_self d) rfl
      | inr hex =>
        cases hex with | intro hr heq =>
        exact Exists.intro (Nat.lt_succ_of_lt hr) heq
    . intro h; cases h with | intro hr heq =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
      | inl hd =>
        left; apply Prod.ext
        . exact Fin.ext (by dsimp only; exact hd)
        . dsimp only; rw [<- heq]; congr 1; exact Fin.ext hd
      | inr hlt => right; exact Exists.intro hlt heq

/-- Lookup characterization for `canonStack`. -/
theorem gStackLookup_canonStack {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall (d : Nat) (hle : d <= P) (env : Fin d -> Fin g.numNodes) (r : Fin P),
      gStackLookup (canonStack d hle env) r =
        if hr : r.val < d then some (env (Fin.mk r.val hr)) else none
  | 0, _, _, _ => by unfold canonStack gStackLookup; simp only [Nat.not_lt_zero, dite_false]
  | d + 1, hle, env, r => by
    unfold canonStack gStackLookup
    by_cases hrd : Fin.mk d hle = r
    . subst hrd
      simp only [ite_true, Nat.lt_succ_self, dite_true]
    . simp only [hrd, ite_false]
      rw [gStackLookup_canonStack d (Nat.le_of_succ_le hle)]
      have hne : Not (r.val = d) := fun he => hrd (Fin.ext he.symm)
      by_cases hlt : r.val < d
      . have hlt' : r.val < d + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt', dite_true]
      . have hlt' : Not (r.val < d + 1) := by omega
        simp only [hlt, hlt', dite_false]

/-- Inductive correspondence between an arbitrary LIFO graph stack `alpha` with key list `s`
and a canonically numbered stack `beta` using slots `0 .. s.length - 1` bottom-up. -/
inductive GStackMatch {numSyms P : Nat} {g : LabeledGraph numSyms} :
    List (Fin P) -> GPebStack g P -> GPebStack g P -> Prop where
  -- Empty stacks correspond to `[]`.
  | nil : GStackMatch [] [] []
  -- Pushing `(x, w)` onto `alpha` pushes canonical slot `s.length` onto `beta`.
  | cons {x : Fin P} {w : Fin g.numNodes} {s : List (Fin P)} {alpha beta : GPebStack g P}
      (hlt : s.length < P) (h : GStackMatch s alpha beta) :
      GStackMatch (x :: s) (Prod.mk x w :: alpha) (Prod.mk (Fin.mk s.length hlt) w :: beta)

/-- Under `GStackMatch s alpha beta`, the keys of `alpha` equal `s`. -/
theorem gStackMatch_alpha_fst {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta) :
    alpha.map Prod.fst = s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

/-- Under `GStackMatch s alpha beta`, every pebble key in `beta` is `< s.length`. -/
theorem gStackMatch_beta_lt {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta) :
    forall p w, Membership.mem beta (Prod.mk p w) -> p.val < s.length := by
  induction h with
  | nil => intro _ _ hm; cases hm
  | cons _ _ ih =>
    intro p w hm
    cases List.mem_cons.mp hm with
    | inl he => rw [(Prod.mk.inj he).1]; simp only [List.length_cons]; omega
    | inr hrest => have := ih p w hrest; simp only [List.length_cons]; omega

/-- Under `GStackMatch s alpha beta`, `beta` is duplicate-free on keys. -/
theorem gStackMatch_beta_nodup {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta) :
    (beta.map Prod.fst).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hlt h' ih =>
    rw [List.map_cons]
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) ih)
    cases List.mem_map.mp hm with | intro pair hp =>
    have hlt' := gStackMatch_beta_lt h' pair.1 pair.2 hp.1
    rw [hp.2] at hlt'; exact Nat.lt_irrefl _ hlt'

/-- Exact membership correspondence under `GStackMatch` and `remapPebId`. -/
theorem gStackMatch_mem_remapPebId {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta)
    (hs : s.Nodup) (x : Fin P) (w : Fin g.numNodes) :
    Membership.mem alpha (Prod.mk x w) <->
      Membership.mem beta (Prod.mk (remapPebId P s hs x) w) := by
  induction h with
  | nil => simp only [List.not_mem_nil]
  | @cons y w0 s' alpha' beta' hlt h' ih =>
    have hnd := List.nodup_cons.mp hs
    by_cases hxy : x = y
    . subst hxy
      have hmem : Membership.mem (x :: s') x := List.mem_cons_self ..
      have hslot : remapPebId P (x :: s') hs x = Fin.mk s'.length hlt := by
        unfold remapPebId; simp only [hmem, dite_true]
        apply Fin.ext; dsimp only [findIdxOf, List.length_cons]; simp only [ite_true]; omega
      rw [hslot]; simp only [List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      . intro hm; cases hm with
        | inl he => exact Or.inl he
        | inr hrest =>
          have hfst : Membership.mem (alpha'.map Prod.fst) x :=
            List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro hrest rfl))
          rw [gStackMatch_alpha_fst h'] at hfst; exact absurd hfst hnd.1
      . intro hm; cases hm with
        | inl he => exact Or.inl he
        | inr hrest => exact absurd (gStackMatch_beta_lt h' _ w hrest) (Nat.lt_irrefl _)
    . have ih' := ih hnd.2
      by_cases hms : Membership.mem s' x
      . have hmem : Membership.mem (y :: s') x := List.mem_cons_of_mem y hms
        have hslot : remapPebId P (y :: s') hs x = remapPebId P s' hnd.2 x := by
          unfold remapPebId; simp only [hmem, hms, dite_true]
          apply Fin.ext; dsimp only [findIdxOf, List.length_cons]; simp only [hxy, ite_false]; omega
        have hltSlot : (remapPebId P s' hnd.2 x).val < s'.length := by
          unfold remapPebId; simp only [hms, dite_true]
          have := findIdxOf_lt x s' hms; omega
        rw [hslot]; simp only [List.mem_cons, Prod.mk.injEq, hxy, false_and, false_or]
        have hneSlot : Not (remapPebId P s' hnd.2 x = Fin.mk s'.length hlt) := fun he => by
          have := congrArg Fin.val he; dsimp only at this; omega
        simp only [hneSlot, false_and, false_or]; exact ih'
      . have hnot : Not (Membership.mem (y :: s') x) := fun hm => (List.mem_cons.mp hm).elim hxy hms
        have hslot : remapPebId P (y :: s') hs x =
            Fin.mk (s'.length + 1) (nodup_not_mem_length_lt P x (y :: s') hnot hs) := by
          unfold remapPebId; simp only [hnot, dite_false, List.length_cons]
        rw [hslot]
        constructor
        . intro hm
          have hfst : Membership.mem ((Prod.mk y w0 :: alpha').map Prod.fst) x :=
            List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro hm rfl))
          simp only [List.map_cons, gStackMatch_alpha_fst h'] at hfst; exact absurd hfst hnot
        . intro hm
          have hblt := gStackMatch_beta_lt (GStackMatch.cons (x := y) hlt h') _ w hm
          simp only [List.length_cons] at hblt; exact absurd hblt (Nat.lt_irrefl _)

/-- Under `GStackMatch`, `gStackLookup` commutes with `remapPebId`. -/
theorem gStackMatch_lookup_remapPebId {numSyms P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta)
    (hs : s.Nodup) (x : Fin P) (w : Fin g.numNodes) :
    gStackLookup alpha x = some w <-> gStackLookup beta (remapPebId P s hs x) = some w := by
  have hnda : (alpha.map Prod.fst).Nodup := by rw [gStackMatch_alpha_fst h]; exact hs
  rw [gStackLookup_eq_some_iff_mem alpha hnda,
      gStackLookup_eq_some_iff_mem beta (gStackMatch_beta_nodup h)]
  exact gStackMatch_mem_remapPebId h hs x w

/-- Remap pebble references inside a `GPebTest` relative to stack `s`. -/
def gRemapPebTest {numSyms k P : Nat} (s : List (Fin P)) (hs : s.Nodup) :
    GPebTest numSyms k P -> GPebTest numSyms k P
  | .lab i sym => .lab i sym
  | .inedge i sym => .inedge i sym
  | .outedge i sym => .outedge i sym
  | .peb i x => .peb i (remapPebId P s hs x)

/-- Under `GStackMatch`, `gEvalTest` commutes with `gRemapPebTest`. -/
theorem gStackMatch_evalTest {numSyms k P : Nat} {g : LabeledGraph numSyms}
    {s : List (Fin P)} {alpha beta : GPebStack g P} (h : GStackMatch s alpha beta)
    (hs : s.Nodup) (u : Fin k -> Fin g.numNodes) (tst : GPebTest numSyms k P) :
    gEvalTest g u alpha tst <-> gEvalTest g u beta (gRemapPebTest s hs tst) := by
  cases tst with
  | lab _ _ | inedge _ _ | outedge _ _ => exact Iff.rfl
  | peb i x => exact gStackMatch_mem_remapPebId h hs x (u i)

/-- Encode stratified state `(q, si, phase)` into `Fin (2 * Q * S)`. -/
def gStratEnc (Q S : Nat) (q : Fin Q) (si : Fin S) (phase : Bool) : Fin (2 * Q * S) :=
  Fin.mk ((cond phase 1 0) * (Q * S) + (q.val * S + si.val)) (by
    have hq := q.isLt; have hsi := si.isLt
    have hqs : q.val * S + si.val < Q * S := by
      have h1 : q.val + 1 <= Q := hq
      have h2 : (q.val + 1) * S <= Q * S := Nat.mul_le_mul_right S h1
      rw [Nat.succ_mul] at h2; omega
    have h2qs : 2 * Q * S = Q * S + Q * S := by rw [Nat.two_mul, Nat.add_mul]
    rw [h2qs]
    cases phase
    . dsimp only [cond]; rw [Nat.zero_mul, Nat.zero_add]; omega
    . dsimp only [cond]; rw [Nat.one_mul]; omega)

/-- Injectivity of `gStratEnc`. -/
theorem gStratEnc_inj {Q S : Nat} {q1 q2 : Fin Q} {si1 si2 : Fin S} {ph1 ph2 : Bool}
    (h : gStratEnc Q S q1 si1 ph1 = gStratEnc Q S q2 si2 ph2) :
    q1 = q2 /\ si1 = si2 /\ ph1 = ph2 := by
  have hv := congrArg Fin.val h
  dsimp only [gStratEnc] at hv
  have hqs1 : q1.val * S + si1.val < Q * S := by
    have h1 := Nat.mul_le_mul_right S q1.isLt; rw [Nat.succ_mul] at h1; have := si1.isLt; omega
  have hqs2 : q2.val * S + si2.val < Q * S := by
    have h1 := Nat.mul_le_mul_right S q2.isLt; rw [Nat.succ_mul] at h1; have := si2.isLt; omega
  have hm1 := mul_add_inj hqs1 hqs2 hv
  have hph : ph1 = ph2 := by
    cases ph1 <;> cases ph2
    . rfl
    . dsimp only [cond] at hm1; exact absurd hm1.1 (by omega)
    . dsimp only [cond] at hm1; exact absurd hm1.1 (by omega)
    . rfl
  have hm2 := mul_add_inj si1.isLt si2.isLt hm1.2
  exact And.intro (Fin.ext hm2.1) (And.intro (Fin.ext hm2.2) hph)

/-- Stack depth of an encoded stratified state `r : Fin (2 * Q * (allNodupLists P).length)`. -/
def gStratDepth (Q P : Nat) (r : Fin (2 * Q * (allNodupLists P).length)) : Nat :=
  let S := (allNodupLists P).length
  let hS : 0 < S := allNodupLists_length_pos P
  (stackOfIdx P (Fin.mk (r.val % S) (Nat.mod_lt r.val hS))).length

/-- Depth of `gStratEnc Q S q si ph` equals `(stackOfIdx P si).length`. -/
theorem gStratDepth_enc (Q P : Nat) (q : Fin Q)
    (si : Fin (allNodupLists P).length) (ph : Bool) :
    gStratDepth Q P (gStratEnc Q (allNodupLists P).length q si ph) = (stackOfIdx P si).length := by
  unfold gStratDepth gStratEnc
  have hmod : (((cond ph 1 0) * (Q * (allNodupLists P).length) +
      (q.val * (allNodupLists P).length + si.val)) % (allNodupLists P).length) = si.val := by
    have heq : (cond ph 1 0) * (Q * (allNodupLists P).length) +
        (q.val * (allNodupLists P).length + si.val) =
        si.val + ((cond ph 1 0) * Q + q.val) * (allNodupLists P).length := by
      cases ph
      . dsimp only [cond]; rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add, Nat.add_comm]
      . dsimp only [cond]; rw [Nat.one_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm si.val, Nat.add_assoc]
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt si.isLt]
  have hfi : Fin.mk (((cond ph 1 0) * (Q * (allNodupLists P).length) +
      (q.val * (allNodupLists P).length + si.val)) % (allNodupLists P).length)
      (Nat.mod_lt _ (allNodupLists_length_pos P)) = si := Fin.ext hmod
  dsimp only; rw [hfi]

/-- Depth of any stratified state is at most `P`. -/
theorem gStratDepth_le (Q P : Nat) (r : Fin (2 * Q * (allNodupLists P).length)) :
    gStratDepth Q P r <= P :=
  nodup_fin_length_le P _ (stackOfIdx_nodup P _)

/-- Helper translating a `retrieve x` instruction given an explicit duplicate-free key stack `s`. -/
def gStratRetrieveInstr {numSyms k Q P : Nat}
    (src dst : Fin Q) (si : Fin (allNodupLists P).length) (x : Fin P) :
    (s : List (Fin P)) -> s.Nodup ->
      List (GPebInstr numSyms k (2 * Q * (allNodupLists P).length) P)
  | [], _ => []
  | y :: s', hnd =>
    if x = y then
      have hlen : s'.length < P := by
        have hle := nodup_fin_length_le P (y :: s') hnd
        simp only [List.length_cons] at hle; omega
      let si' := idxOfStack P s' (List.nodup_cons.mp hnd).2
      [GPebInstr.mk (gStratEnc Q (allNodupLists P).length src si false)
        (.op (.retrieve (Fin.mk s'.length hlen)))
        (gStratEnc Q (allNodupLists P).length dst si' false)]
    else []

/-- Translate a single instruction of `M` at stack index `si` into stratified instructions. -/
def gStratTranslateInstr {numSyms k : Nat} (M : GNPWA numSyms k)
    (si : Fin (allNodupLists M.numPebbles).length)
    (ins : GPebInstr numSyms k M.numStates M.numPebbles) :
    List (GPebInstr numSyms k (2 * M.numStates * (allNodupLists M.numPebbles).length) M.numPebbles) :=
  let P := M.numPebbles
  let Q := M.numStates
  let S := (allNodupLists P).length
  let s := stackOfIdx P si
  let hs := stackOfIdx_nodup P si
  match ins.lbl with
  | .op .stay =>
    [GPebInstr.mk (gStratEnc Q S ins.src si false) (.op .stay) (gStratEnc Q S ins.dst si false)]
  | .op (.inmove i sym) =>
    [GPebInstr.mk (gStratEnc Q S ins.src si false) (.op (.inmove i sym)) (gStratEnc Q S ins.dst si false)]
  | .op (.outmove i sym) =>
    [GPebInstr.mk (gStratEnc Q S ins.src si false) (.op (.outmove i sym)) (gStratEnc Q S ins.dst si false)]
  | .op (.drop i x) =>
    if hx : Membership.mem s x then
      []
    else
      let hlt : s.length < P := nodup_not_mem_length_lt P x s hx hs
      let hs' : (x :: s).Nodup := List.nodup_cons.mpr (And.intro hx hs)
      let si' := idxOfStack P (x :: s) hs'
      [GPebInstr.mk (gStratEnc Q S ins.src si false)
        (.op (.drop i (Fin.mk s.length hlt)))
        (gStratEnc Q S ins.dst si' true)]
  | .op (.retrieve x) =>
    gStratRetrieveInstr ins.src ins.dst si x s hs
  | .op (.jump i x) =>
    if Membership.mem s x then
      [GPebInstr.mk (gStratEnc Q S ins.src si false)
        (.op (.jump i (remapPebId P s hs x)))
        (gStratEnc Q S ins.dst si false)]
    else []
  | .posTest tst =>
    [GPebInstr.mk (gStratEnc Q S ins.src si false)
      (.posTest (gRemapPebTest s hs tst))
      (gStratEnc Q S ins.dst si false)]
  | .negTest tst =>
    [GPebInstr.mk (gStratEnc Q S ins.src si false)
      (.negTest (gRemapPebTest s hs tst))
      (gStratEnc Q S ins.dst si false)]

/-- Post-`drop` separation `stay` instructions for all `(q, si)` pairs. -/
def gStratStayInstrs {numSyms k : Nat} (M : GNPWA numSyms k) :
    List (GPebInstr numSyms k (2 * M.numStates * (allNodupLists M.numPebbles).length) M.numPebbles) :=
  let Q := M.numStates
  let S := (allNodupLists M.numPebbles).length
  (List.finRange Q).flatMap fun q =>
    (List.finRange S).map fun si =>
      GPebInstr.mk (gStratEnc Q S q si true) (.op .stay) (gStratEnc Q S q si false)

/-- Canonical stack-stratified graph automaton with 1-step post-`drop` separation. -/
def gStratify {numSyms k : Nat} (M : GNPWA numSyms k) : GNPWA numSyms k where
  numStates := 2 * M.numStates * (allNodupLists M.numPebbles).length
  numPebbles := M.numPebbles
  init := gStratEnc M.numStates (allNodupLists M.numPebbles).length
    M.init (idxOfStack M.numPebbles [] List.nodup_nil) false
  acc := fun r =>
    let Q := M.numStates
    let S := (allNodupLists M.numPebbles).length
    if hlt : r.val < Q * S then
      let hq : r.val / S < Q := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm Q S))
      M.acc (Fin.mk (r.val / S) hq)
    else false
  instrs :=
    gStratStayInstrs M ++
    (List.finRange (allNodupLists M.numPebbles).length).flatMap fun si =>
      M.instrs.flatMap fun ins => gStratTranslateInstr M si ins

/-- Accepting predicate of `gStratify M` on normal states `(q, si, false)`. -/
theorem gStratify_acc_false {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates)
    (si : Fin (allNodupLists M.numPebbles).length) :
    (gStratify M).acc (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false) = M.acc q := by
  have hval : (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false).val =
      q.val * (allNodupLists M.numPebbles).length + si.val := by
    unfold gStratEnc; dsimp only [cond]; rw [Nat.zero_mul, Nat.zero_add]
  have hS := allNodupLists_length_pos M.numPebbles
  have hqs : q.val * (allNodupLists M.numPebbles).length + si.val <
      M.numStates * (allNodupLists M.numPebbles).length := by
    have h1 := Nat.mul_le_mul_right (allNodupLists M.numPebbles).length q.isLt
    rw [Nat.succ_mul] at h1; have := si.isLt; omega
  unfold gStratify; dsimp only
  simp only [hval, hqs, dite_true]
  have hdiv : (q.val * (allNodupLists M.numPebbles).length + si.val) /
      (allNodupLists M.numPebbles).length = q.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt si.isLt, Nat.zero_add]
  congr 1; exact Fin.ext hdiv

/-- Every instruction from `gStratRetrieveInstr` has `src = gStratEnc src si false`. -/
theorem mem_gStratRetrieveInstr_src {numSyms k Q P : Nat}
    {src dst : Fin Q} {si : Fin (allNodupLists P).length} {x : Fin P}
    {s : List (Fin P)} {hs : s.Nodup}
    {ins' : GPebInstr numSyms k (2 * Q * (allNodupLists P).length) P}
    (hm : Membership.mem (gStratRetrieveInstr src dst si x s hs) ins') :
    ins'.src = gStratEnc Q (allNodupLists P).length src si false := by
  cases s with
  | nil => simp [gStratRetrieveInstr] at hm
  | cons y s' =>
    unfold gStratRetrieveInstr at hm
    by_cases hxy : x = y
    . simp only [hxy, ite_true] at hm; cases List.mem_singleton.mp hm; rfl
    . simp only [hxy, ite_false] at hm; cases hm

/-- `gStratRetrieveInstr` produces at most one instruction. -/
theorem gStratRetrieveInstr_length_le {numSyms k Q P : Nat}
    (src dst : Fin Q) (si : Fin (allNodupLists P).length) (x : Fin P)
    (s : List (Fin P)) (hs : s.Nodup) :
    (gStratRetrieveInstr (numSyms := numSyms) (k := k) src dst si x s hs).length <= 1 := by
  cases s with
  | nil => exact Nat.zero_le 1
  | cons y s' =>
    unfold gStratRetrieveInstr
    by_cases hxy : x = y
    . simp only [hxy, ite_true, List.length_singleton]; exact Nat.le_refl 1
    . simp only [hxy, ite_false, List.length_nil]; exact Nat.zero_le 1

/-- Exact membership characterization for `gStratRetrieveInstr`. -/
theorem mem_gStratRetrieveInstr_iff {numSyms k Q P : Nat}
    (src dst : Fin Q) (si : Fin (allNodupLists P).length) (x : Fin P)
    (s : List (Fin P)) (hs : s.Nodup)
    (ins' : GPebInstr numSyms k (2 * Q * (allNodupLists P).length) P) :
    Membership.mem (gStratRetrieveInstr src dst si x s hs) ins' <->
      Exists fun s' : List (Fin P) => s = x :: s' /\
        Exists fun hlen : s'.length < P => Exists fun hs' : s'.Nodup =>
          ins' = GPebInstr.mk (gStratEnc Q (allNodupLists P).length src si false)
            (.op (.retrieve (Fin.mk s'.length hlen)))
            (gStratEnc Q (allNodupLists P).length dst (idxOfStack P s' hs') false) := by
  cases s with
  | nil =>
    unfold gStratRetrieveInstr; simp only [List.not_mem_nil, false_iff]
    intro h; cases h with | intro _ h1 => cases h1.1
  | cons y s' =>
    unfold gStratRetrieveInstr
    by_cases hxy : x = y
    . subst hxy
      simp only [ite_true, List.mem_singleton]
      constructor
      . intro he
        have hlen : s'.length < P := by
          have hle := nodup_fin_length_le P (x :: s') hs; simp only [List.length_cons] at hle; omega
        exact Exists.intro s' (And.intro rfl (Exists.intro hlen
          (Exists.intro (List.nodup_cons.mp hs).2 he)))
      . intro h
        cases h with | intro s'' h1 =>
        have hsEq : s'' = s' := (List.cons.inj h1.1).2.symm
        subst hsEq
        cases h1.2 with | intro _ h2 => cases h2 with | intro _ he => exact he
    . simp only [hxy, ite_false, List.not_mem_nil, false_iff]
      intro h; cases h with | intro _ h1 => exact hxy (List.cons.inj h1.1).1.symm

/-- Every instruction from `gStratTranslateInstr` has `src = gStratEnc ins.src si false`. -/
theorem mem_gStratTranslateInstr_src {numSyms k : Nat} {M : GNPWA numSyms k}
    {si : Fin (allNodupLists M.numPebbles).length}
    {ins : GPebInstr numSyms k M.numStates M.numPebbles}
    {ins' : GPebInstr numSyms k (2 * M.numStates * (allNodupLists M.numPebbles).length) M.numPebbles}
    (hm : Membership.mem (gStratTranslateInstr M si ins) ins') :
    ins'.src = gStratEnc M.numStates (allNodupLists M.numPebbles).length ins.src si false := by
  unfold gStratTranslateInstr at hm
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hm; dsimp only at hm
    cases o with
    | stay | inmove _ _ | outmove _ _ =>
      cases List.mem_singleton.mp hm; rfl
    | drop i x =>
      by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
      . simp only [hx, dite_true] at hm; cases hm
      . simp only [hx, dite_false] at hm; cases List.mem_singleton.mp hm; rfl
    | retrieve x =>
      exact mem_gStratRetrieveInstr_src hm
    | jump i x =>
      by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
      . simp only [hx, ite_true] at hm; cases List.mem_singleton.mp hm; rfl
      . simp only [hx, ite_false] at hm; cases hm
  | posTest tst | negTest tst =>
    rw [hlbl] at hm; dsimp only at hm; cases List.mem_singleton.mp hm; rfl

/-- `gStratify` preserves `IsDet`. -/
theorem gStratify_isDet {numSyms k : Nat} {M : GNPWA numSyms k} (hdet : M.IsDet) :
    (gStratify M).IsDet := by
  intro i1 i2 hm1 hm2 hsrc hne
  unfold gStratify at hm1 hm2
  cases List.mem_append.mp hm1 with
  | inl hs1 =>
    unfold gStratStayInstrs at hs1
    cases List.mem_flatMap.mp hs1 with | intro q1 hq1 =>
    cases List.mem_map.mp hq1.2 with | intro si1 hsi1 =>
    rw [<- hsi1.2] at hsrc hne
    cases List.mem_append.mp hm2 with
    | inl hs2 =>
      unfold gStratStayInstrs at hs2
      cases List.mem_flatMap.mp hs2 with | intro q2 hq2 =>
      cases List.mem_map.mp hq2.2 with | intro si2 hsi2 =>
      rw [<- hsi2.2] at hsrc hne
      have hinj := gStratEnc_inj hsrc
      rw [hinj.1, hinj.2.1] at hne
      exact absurd rfl hne
    | inr ht2 =>
      cases List.mem_flatMap.mp ht2 with | intro si2 hsi2 =>
      cases List.mem_flatMap.mp hsi2.2 with | intro a2 ha2 =>
      have hsrc2 := mem_gStratTranslateInstr_src ha2.2
      rw [hsrc2] at hsrc
      have hph := (gStratEnc_inj hsrc).2.2
      cases hph
  | inr ht1 =>
    cases List.mem_flatMap.mp ht1 with | intro si1 hsi1 =>
    cases List.mem_flatMap.mp hsi1.2 with | intro a1 ha1 =>
    have hsrc1 := mem_gStratTranslateInstr_src ha1.2
    cases List.mem_append.mp hm2 with
    | inl hs2 =>
      unfold gStratStayInstrs at hs2
      cases List.mem_flatMap.mp hs2 with | intro q2 hq2 =>
      cases List.mem_map.mp hq2.2 with | intro si2 hsi2 =>
      rw [hsrc1, <- hsi2.2] at hsrc
      have hph := (gStratEnc_inj hsrc).2.2
      cases hph
    | inr ht2 =>
      cases List.mem_flatMap.mp ht2 with | intro si2 hsi2 =>
      cases List.mem_flatMap.mp hsi2.2 with | intro a2 ha2 =>
      have hsrc2 := mem_gStratTranslateInstr_src ha2.2
      rw [hsrc1, hsrc2] at hsrc
      have hinj := gStratEnc_inj hsrc
      have hsiEq : si1 = si2 := hinj.2.1
      subst hsiEq
      by_cases haEq : a1 = a2
      . subst haEq
        have hlen1 : (gStratTranslateInstr M si1 a1).length <= 1 := by
          unfold gStratTranslateInstr
          cases a1.lbl with
          | op o =>
            cases o with
            | stay | inmove _ _ | outmove _ _ => exact Nat.le_refl 1
            | drop _ x => by_cases hx : Membership.mem (stackOfIdx M.numPebbles si1) x <;> simp [hx]
            | retrieve x => exact gStratRetrieveInstr_length_le _ _ _ _ _ _
            | jump _ x => by_cases hx : Membership.mem (stackOfIdx M.numPebbles si1) x <;> simp [hx]
          | posTest _ | negTest _ => exact Nat.le_refl 1
        have hiEq : i1 = i2 := by
          cases hxs : gStratTranslateInstr M si1 a1 with
          | nil => rw [hxs] at ha1; cases ha1.2
          | cons u us =>
            rw [hxs] at hlen1 ha1 ha2
            cases us with
            | nil =>
              exact (List.mem_singleton.mp ha1.2).trans (List.mem_singleton.mp ha2.2).symm
            | cons _ _ => simp at hlen1
        exact absurd hiEq hne
      . have hcomp := hdet a1 a2 ha1.1 ha2.1 hinj.1 haEq
        have h1 := ha1.2; have h2 := ha2.2
        unfold gStratTranslateInstr at h1 h2
        cases hl1 : a1.lbl <;> cases hl2 : a2.lbl <;>
          simp only [hl1, hl2, GPebLabel.IsComplement] at hcomp h1 h2
        . rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
          exact congrArg (gRemapPebTest _ _) hcomp
        . rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
          exact congrArg (gRemapPebTest _ _) hcomp

/-- Forward nonempty simulation from `M` to `gStratify M` (1 or 2 steps under `GStackMatch`). -/
theorem gStratify_step_fwd {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig M g} (hst : GStep M g c1 c2)
    (si : Fin (allNodupLists M.numPebbles).length) {beta : GPebStack g M.numPebbles}
    (hm : GStackMatch (stackOfIdx M.numPebbles si) c1.stack beta) :
    Exists fun si' : Fin (allNodupLists M.numPebbles).length =>
      Exists fun beta' : GPebStack g M.numPebbles =>
        GStackMatch (stackOfIdx M.numPebbles si') c2.stack beta' /\
        Exists fun cMid : GConfig (gStratify M) g =>
          GStep (gStratify M) g
            (GConfig.mk (M := gStratify M)
              (gStratEnc M.numStates (allNodupLists M.numPebbles).length c1.state si false)
              c1.heads beta) cMid /\
          GReach (gStratify M) g cMid
            (GConfig.mk (M := gStratify M)
              (gStratEnc M.numStates (allNodupLists M.numPebbles).length c2.state si' false)
              c2.heads beta') := by
  let Q := M.numStates; let P := M.numPebbles; let S := (allNodupLists P).length
  let s := stackOfIdx P si; let hs := stackOfIdx_nodup P si
  cases hst with | intro ins hi =>
  have hsrc : c1.state = ins.src := hi.2.1
  have hdst : c2.state = ins.dst := hi.2.2.1
  have hb := hi.2.2.2
  have hmemT : forall ins', Membership.mem (gStratTranslateInstr M si ins) ins' ->
      Membership.mem (gStratify M).instrs ins' := fun ins' h' =>
    List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro si (And.intro (List.mem_finRange si)
      (List.mem_flatMap.mpr (Exists.intro ins (And.intro hi.1 h'))))))
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2]; exact hm)
        (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
      refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false) (.op .stay)
          (gStratEnc Q S ins.dst si false))
        (And.intro (hmemT _ (by unfold gStratTranslateInstr; rw [hlbl]; exact List.mem_singleton.mpr rfl)) ?_)
      exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hb.1 rfl))
    | inmove i sym =>
      refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2.2]; exact hm)
        (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
      refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false) (.op (.inmove i sym))
          (gStratEnc Q S ins.dst si false))
        (And.intro (hmemT _ (by unfold gStratTranslateInstr; rw [hlbl]; exact List.mem_singleton.mpr rfl)) ?_)
      exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hb.1 (And.intro hb.2.1 rfl)))
    | outmove i sym =>
      refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2.2]; exact hm)
        (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
      refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false) (.op (.outmove i sym))
          (gStratEnc Q S ins.dst si false))
        (And.intro (hmemT _ (by unfold gStratTranslateInstr; rw [hlbl]; exact List.mem_singleton.mpr rfl)) ?_)
      exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hb.1 (And.intro hb.2.1 rfl)))
    | drop i x =>
      have hx : Not (Membership.mem (stackOfIdx M.numPebbles si) x) := by
        rw [<- gStackMatch_alpha_fst hm]; exact hb.1
      have hlt : (stackOfIdx M.numPebbles si).length < M.numPebbles :=
        nodup_not_mem_length_lt M.numPebbles x (stackOfIdx M.numPebbles si) hx hs
      have hs' : (x :: stackOfIdx M.numPebbles si).Nodup := List.nodup_cons.mpr (And.intro hx hs)
      let si' := idxOfStack M.numPebbles (x :: stackOfIdx M.numPebbles si) hs'
      let beta' := Prod.mk (Fin.mk (stackOfIdx M.numPebbles si).length hlt) (c1.heads i) :: beta
      have hm' : GStackMatch (stackOfIdx M.numPebbles si') c2.stack beta' := by
        rw [stackOfIdx_idxOfStack, hb.2.2]; exact GStackMatch.cons hlt hm
      have hnotB : Not (Membership.mem (beta.map Prod.fst)
          (Fin.mk (stackOfIdx M.numPebbles si).length hlt)) := fun hmem => by
        cases List.mem_map.mp hmem with | intro pr hpr =>
        have := gStackMatch_beta_lt hm pr.1 pr.2 hpr.1
        rw [hpr.2] at this; exact Nat.lt_irrefl _ this
      have hstep1 : GStep (gStratify M) g
          (GConfig.mk (M := gStratify M) (gStratEnc Q S c1.state si false) c1.heads beta)
          (GConfig.mk (M := gStratify M) (gStratEnc Q S c2.state si' true) c2.heads beta') := by
        refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false)
            (.op (.drop i (Fin.mk (stackOfIdx M.numPebbles si).length hlt)))
            (gStratEnc Q S ins.dst si' true))
          (And.intro (hmemT _ (by
            unfold gStratTranslateInstr; rw [hlbl]; dsimp only
            simp only [hx, dite_false]; exact List.mem_singleton.mpr rfl)) ?_)
        exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hnotB (And.intro hb.2.1 rfl)))
      have hstep2 : GStep (gStratify M) g
          (GConfig.mk (M := gStratify M) (gStratEnc Q S c2.state si' true) c2.heads beta')
          (GConfig.mk (M := gStratify M) (gStratEnc Q S c2.state si' false) c2.heads beta') := by
        refine Exists.intro (GPebInstr.mk (gStratEnc Q S c2.state si' true) (.op .stay)
            (gStratEnc Q S c2.state si' false))
          (And.intro (List.mem_append_left _ (by
            unfold gStratStayInstrs
            exact List.mem_flatMap.mpr (Exists.intro c2.state (And.intro (List.mem_finRange _)
              (List.mem_map.mpr (Exists.intro si' (And.intro (List.mem_finRange _) rfl))))))) ?_)
        exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
      exact Exists.intro si' (Exists.intro beta' (And.intro hm'
        (Exists.intro _ (And.intro hstep1 (RTC.of_rel hstep2)))))
    | retrieve x =>
      cases hb.2 with | intro w hw =>
      have hfst := gStackMatch_alpha_fst hm
      rw [hw, List.map_cons] at hfst
      generalize hsGen : stackOfIdx M.numPebbles si = sl at hm hfst
      generalize hsk : c1.stack = sk1 at hm hw
      cases hm with
      | nil => cases hw
      | @cons y w0 s' alpha' beta' hlt hsub =>
        have hxy : x = y := (Prod.mk.inj (List.cons.inj hw).1.symm).1
        have hst2 : c2.stack = alpha' := (List.cons.inj hw).2.symm
        have hsEq : stackOfIdx M.numPebbles si = y :: s' := hsGen
        have hnd' : (y :: s').Nodup := by rw [<- hsEq]; exact hs
        let si' := idxOfStack M.numPebbles s' (List.nodup_cons.mp hnd').2
        have hm' : GStackMatch (stackOfIdx M.numPebbles si') c2.stack beta' := by
          rw [stackOfIdx_idxOfStack, hst2]; exact hsub
        refine Exists.intro si' (Exists.intro beta' (And.intro hm'
          (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
        have hlen : s'.length < M.numPebbles := by
          have hle := nodup_fin_length_le M.numPebbles (y :: s') hnd'
          simp only [List.length_cons] at hle; omega
        refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false)
          (.op (.retrieve (Fin.mk s'.length hlen))) (gStratEnc Q S ins.dst si' false))
          (And.intro (hmemT _ ?_) ?_)
        . unfold gStratTranslateInstr; rw [hlbl]; dsimp only
          exact (mem_gStratRetrieveInstr_iff ins.src ins.dst si x _ _ _).mpr
            (Exists.intro s' (And.intro (by rw [hsEq, hxy])
              (Exists.intro hlen (Exists.intro (List.nodup_cons.mp hnd').2 rfl))))
        . exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hb.1 (Exists.intro w0 rfl)))
    | jump i x =>
      have hmemA := gStackLookup_mem c1.stack x (c2.heads i) hb.1
      have hx : Membership.mem (stackOfIdx M.numPebbles si) x := by
        rw [<- gStackMatch_alpha_fst hm]
        exact List.mem_map.mpr (Exists.intro (Prod.mk x (c2.heads i)) (And.intro hmemA rfl))
      have hlk := (gStackMatch_lookup_remapPebId hm hs x (c2.heads i)).mp hb.1
      refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2.2]; exact hm)
        (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
      refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false)
          (.op (.jump i (remapPebId M.numPebbles (stackOfIdx M.numPebbles si) hs x)))
          (gStratEnc Q S ins.dst si false))
        (And.intro (hmemT _ (by
          unfold gStratTranslateInstr; rw [hlbl]; dsimp only
          simp only [hx, ite_true]; exact List.mem_singleton.mpr rfl)) ?_)
      exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst]) (And.intro hlk (And.intro hb.2.1 rfl)))
  | posTest tst =>
    rw [hlbl] at hb
    refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2.2]; exact hm)
      (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
    refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false)
        (.posTest (gRemapPebTest (stackOfIdx P si) hs tst)) (gStratEnc Q S ins.dst si false))
      (And.intro (hmemT _ (by unfold gStratTranslateInstr; rw [hlbl]; exact List.mem_singleton.mpr rfl)) ?_)
    exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst])
      (And.intro ((gStackMatch_evalTest hm hs c1.heads tst).mp hb.1) (And.intro hb.2.1 rfl)))
  | negTest tst =>
    rw [hlbl] at hb
    refine Exists.intro si (Exists.intro beta (And.intro (by rw [hb.2.2]; exact hm)
      (Exists.intro _ (And.intro ?_ (RTC.refl _)))))
    refine Exists.intro (GPebInstr.mk (gStratEnc Q S ins.src si false)
        (.negTest (gRemapPebTest (stackOfIdx P si) hs tst)) (gStratEnc Q S ins.dst si false))
      (And.intro (hmemT _ (by unfold gStratTranslateInstr; rw [hlbl]; exact List.mem_singleton.mpr rfl)) ?_)
    exact And.intro (by rw [hsrc]) (And.intro (by rw [hdst])
      (And.intro (fun ht => hb.1 ((gStackMatch_evalTest hm hs c1.heads tst).mpr ht))
        (And.intro hb.2.1 rfl)))

/-- Backward simulation of a single step of `gStratify M` from a normal state `(q, si, false)`. -/
theorem gStratify_step_bwd {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length)
    (u : Fin k -> Fin g.numNodes) {alpha beta : GPebStack g M.numPebbles}
    (hm : GStackMatch (stackOfIdx M.numPebbles si) alpha beta)
    {c2 : GConfig (gStratify M) g}
    (hst : GStep (gStratify M) g
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false) u beta) c2) :
    Exists fun q' : Fin M.numStates =>
      Exists fun si' : Fin (allNodupLists M.numPebbles).length =>
        Exists fun ph' : Bool =>
          Exists fun alpha' : GPebStack g M.numPebbles =>
            c2.state = gStratEnc M.numStates (allNodupLists M.numPebbles).length q' si' ph' /\
            GStackMatch (stackOfIdx M.numPebbles si') alpha' c2.stack /\
            GStep M g (GConfig.mk q u alpha) (GConfig.mk q' c2.heads alpha') := by
  let Q := M.numStates; let P := M.numPebbles; let S := (allNodupLists P).length
  cases hst with | intro ins' hi' =>
  have hmInstr : Membership.mem (gStratify M).instrs ins' := hi'.1
  dsimp only [gStratify] at hmInstr
  cases List.mem_append.mp hmInstr with
  | inl hstay =>
    unfold gStratStayInstrs at hstay
    cases List.mem_flatMap.mp hstay with | intro q0 hq0 =>
    cases List.mem_map.mp hq0.2 with | intro si0 hsi0 =>
    have hsrc := hi'.2.1; rw [<- hsi0.2] at hsrc
    cases (gStratEnc_inj hsrc).2.2
  | inr htr =>
    cases List.mem_flatMap.mp htr with | intro si0 hsi0 =>
    cases List.mem_flatMap.mp hsi0.2 with | intro ins hins =>
    have hsrc0 := mem_gStratTranslateInstr_src hins.2
    have hsrc := hi'.2.1; rw [hsrc0] at hsrc
    have hinj := gStratEnc_inj hsrc
    have hqEq : q = ins.src := hinj.1
    have hsiEq : si = si0 := hinj.2.1
    subst hsiEq
    have htrM := hins.2
    have hdst := hi'.2.2.1; have hb := hi'.2.2.2
    let hs := stackOfIdx_nodup M.numPebbles si
    cases hlbl : ins.lbl with
    | op o =>
      unfold gStratTranslateInstr at htrM; rw [hlbl] at htrM; dsimp only at htrM
      cases o with
      | stay =>
        have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
        exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
          (And.intro hdst (And.intro (by rw [hb.2]; exact hm)
            (Exists.intro ins (And.intro hins.1
              (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro hb.1 rfl))))))))))
      | inmove i sym =>
        have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
        exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
          (And.intro hdst (And.intro (by rw [hb.2.2]; exact hm)
            (Exists.intro ins (And.intro hins.1
              (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)))))))))))
      | outmove i sym =>
        have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
        exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
          (And.intro hdst (And.intro (by rw [hb.2.2]; exact hm)
            (Exists.intro ins (And.intro hins.1
              (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)))))))))))
      | drop i x =>
        by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
        . simp only [hx, dite_true] at htrM; cases htrM
        . simp only [hx, dite_false] at htrM
          have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
          have hlt := nodup_not_mem_length_lt M.numPebbles x (stackOfIdx M.numPebbles si) hx hs
          have hs' : (x :: stackOfIdx M.numPebbles si).Nodup := List.nodup_cons.mpr (And.intro hx hs)
          let si' := idxOfStack M.numPebbles (x :: stackOfIdx M.numPebbles si) hs'
          refine Exists.intro ins.dst (Exists.intro si' (Exists.intro true
            (Exists.intro (Prod.mk x (u i) :: alpha) (And.intro hdst (And.intro ?_ ?_)))))
          . rw [stackOfIdx_idxOfStack, hb.2.2]; exact GStackMatch.cons hlt hm
          . refine Exists.intro ins (And.intro hins.1 (And.intro hqEq (And.intro rfl ?_)))
            rw [hlbl]; exact And.intro (by rw [gStackMatch_alpha_fst hm]; exact hx) (And.intro hb.2.1 rfl)
      | retrieve x =>
        dsimp only at htrM
        cases (mem_gStratRetrieveInstr_iff ins.src ins.dst si x _ _ ins').mp htrM with
        | intro s' hs' =>
          cases hs'.2 with | intro hlen hrest =>
          cases hrest with | intro hnd' hEq =>
          subst hEq; dsimp only at hb
          let si' := idxOfStack M.numPebbles s' hnd'
          have hm1 : GStackMatch (x :: s') alpha beta := by rw [<- hs'.1]; exact hm
          cases hm1 with
          | @cons _ w0 _ alpha' beta' _ hsub =>
            cases hb.2 with | intro w1 hw1 =>
            have hstEq : c2.stack = beta' := (List.cons.inj hw1).2.symm
            refine Exists.intro ins.dst (Exists.intro si' (Exists.intro false (Exists.intro alpha'
              (And.intro hdst (And.intro (by rw [stackOfIdx_idxOfStack, hstEq]; exact hsub) ?_)))))
            refine Exists.intro ins (And.intro hins.1 (And.intro hqEq (And.intro rfl ?_)))
            rw [hlbl]; exact And.intro hb.1 (Exists.intro w0 rfl)
      | jump i x =>
        by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
        . simp only [hx, ite_true] at htrM
          have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
          have hlk := (gStackMatch_lookup_remapPebId hm hs x (c2.heads i)).mpr hb.1
          exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
            (And.intro hdst (And.intro (by rw [hb.2.2]; exact hm)
              (Exists.intro ins (And.intro hins.1
                (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro hlk (And.intro hb.2.1 rfl)))))))))))
        . simp only [hx, ite_false] at htrM; cases htrM
    | posTest tst =>
      unfold gStratTranslateInstr at htrM; rw [hlbl] at htrM; dsimp only at htrM
      have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
      have ht := (gStackMatch_evalTest hm hs u tst).mpr hb.1
      exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
        (And.intro hdst (And.intro (by rw [hb.2.2]; exact hm)
          (Exists.intro ins (And.intro hins.1
            (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro ht (And.intro hb.2.1 rfl)))))))))))
    | negTest tst =>
      unfold gStratTranslateInstr at htrM; rw [hlbl] at htrM; dsimp only at htrM
      have hEq := List.mem_singleton.mp htrM; subst hEq; dsimp only at hb
      have ht : Not (gEvalTest g u alpha tst) := fun h => hb.1 ((gStackMatch_evalTest hm hs u tst).mp h)
      exact Exists.intro ins.dst (Exists.intro si (Exists.intro false (Exists.intro alpha
        (And.intro hdst (And.intro (by rw [hb.2.2]; exact hm)
          (Exists.intro ins (And.intro hins.1
            (And.intro hqEq (And.intro rfl (by rw [hlbl]; exact And.intro ht (And.intro hb.2.1 rfl)))))))))))

/-- A `phase = true` state in `gStratify M` always has a unique outgoing `stay` step to `phase = false`. -/
theorem gStratify_true_step_inv {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length)
    (u : Fin k -> Fin g.numNodes) (beta : GPebStack g M.numPebbles)
    {c2 : GConfig (gStratify M) g}
    (hst : GStep (gStratify M) g
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si true) u beta) c2) :
    c2 = GConfig.mk (M := gStratify M)
      (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false) u beta := by
  cases hst with | intro ins' hi' =>
  have hmInstr : Membership.mem (gStratify M).instrs ins' := hi'.1
  dsimp only [gStratify] at hmInstr
  cases List.mem_append.mp hmInstr with
  | inl hstay =>
    unfold gStratStayInstrs at hstay
    cases List.mem_flatMap.mp hstay with | intro q0 hq0 =>
    cases List.mem_map.mp hq0.2 with | intro si0 hsi0 =>
    rw [<- hsi0.2] at hi'
    have hinj := gStratEnc_inj hi'.2.1
    cases c2 with | mk s2 h2 st2 =>
    have hs2' : s2 = gStratEnc M.numStates (allNodupLists M.numPebbles).length q0 si0 false := hi'.2.2.1
    have hh2' : h2 = u := hi'.2.2.2.1
    have hst2' : st2 = beta := hi'.2.2.2.2
    rw [hs2', hh2', hst2', hinj.1, hinj.2.1]
  | inr htr =>
    cases List.mem_flatMap.mp htr with | intro si0 hsi0 =>
    cases List.mem_flatMap.mp hsi0.2 with | intro ins hins =>
    have hsrc0 := mem_gStratTranslateInstr_src hins.2
    have hsrc := hi'.2.1; rw [hsrc0] at hsrc
    cases (gStratEnc_inj hsrc).2.2

/-- A `phase = true` state in `gStratify M` is never halting. -/
theorem gStratify_not_halting_true {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length)
    (u : Fin k -> Fin g.numNodes) (beta : GPebStack g M.numPebbles) :
    Not (GIsHalting (gStratify M) g
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si true) u beta)) := by
  intro hh
  have hst : GStep (gStratify M) g
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si true) u beta)
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false) u beta) := by
    refine Exists.intro (GPebInstr.mk (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si true)
        (.op .stay) (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false))
      (And.intro (List.mem_append_left _ (by
        unfold gStratStayInstrs
        exact List.mem_flatMap.mpr (Exists.intro q (And.intro (List.mem_finRange _)
          (List.mem_map.mpr (Exists.intro si (And.intro (List.mem_finRange _) rfl))))))) ?_)
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  exact hh _ hst

/-- Exact halting correspondence between `M` and `gStratify M` on normal states. -/
theorem gStratify_halting_iff {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length)
    (u : Fin k -> Fin g.numNodes) {alpha beta : GPebStack g M.numPebbles}
    (hm : GStackMatch (stackOfIdx M.numPebbles si) alpha beta) :
    GIsHalting (gStratify M) g
      (GConfig.mk (M := gStratify M)
        (gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false) u beta) <->
      GIsHalting M g (GConfig.mk q u alpha) := by
  constructor
  . intro hh c2 hst
    cases gStratify_step_fwd M g hst si hm with | intro si' h1 =>
    cases h1 with | intro beta' h2 =>
    cases h2.2 with | intro cMid hcMid =>
    exact hh cMid hcMid.1
  . intro hh c2 hst
    cases gStratify_step_bwd M g q si u hm hst with | intro q' h1 =>
    cases h1 with | intro si' h2 => cases h2 with | intro ph' h3 => cases h3 with | intro alpha' h4 =>
    exact hh _ h4.2.2

/-- Multi-step forward reachability simulation from `M` to `gStratify M`. -/
theorem gStratify_reach_fwd {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig M g} (hr : GReach M g c1 c2)
    (si : Fin (allNodupLists M.numPebbles).length) {beta : GPebStack g M.numPebbles}
    (hm : GStackMatch (stackOfIdx M.numPebbles si) c1.stack beta) :
    Exists fun si' : Fin (allNodupLists M.numPebbles).length =>
      Exists fun beta' : GPebStack g M.numPebbles =>
        GStackMatch (stackOfIdx M.numPebbles si') c2.stack beta' /\
        GReach (gStratify M) g
          (GConfig.mk (M := gStratify M)
            (gStratEnc M.numStates (allNodupLists M.numPebbles).length c1.state si false)
            c1.heads beta)
          (GConfig.mk (M := gStratify M)
            (gStratEnc M.numStates (allNodupLists M.numPebbles).length c2.state si' false)
            c2.heads beta') := by
  induction hr generalizing si beta with
  | refl _ => exact Exists.intro si (Exists.intro beta (And.intro hm (RTC.refl _)))
  | step hst _ ih =>
    cases gStratify_step_fwd M g hst si hm with | intro si1 h1 =>
    cases h1 with | intro beta1 h2 =>
    cases h2.2 with | intro cMid hcMid =>
    cases ih si1 h2.1 with | intro si2 h3 =>
    cases h3 with | intro beta2 h4 =>
    exact Exists.intro si2 (Exists.intro beta2
      (And.intro h4.1 (RTC.step hcMid.1 (RTC.trans hcMid.2 h4.2))))

/-- Multi-step backward reachability simulation from `gStratify M` to `M`. -/
theorem gStratify_reach_bwd {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig (gStratify M) g} (hr : GReach (gStratify M) g c1 c2) :
    forall (q1 : Fin M.numStates) (si1 : Fin (allNodupLists M.numPebbles).length) (ph1 : Bool)
      (alpha1 : GPebStack g M.numPebbles),
      c1.state = gStratEnc M.numStates (allNodupLists M.numPebbles).length q1 si1 ph1 ->
      GStackMatch (stackOfIdx M.numPebbles si1) alpha1 c1.stack ->
      Exists fun q2 : Fin M.numStates =>
        Exists fun si2 : Fin (allNodupLists M.numPebbles).length =>
          Exists fun ph2 : Bool =>
            Exists fun alpha2 : GPebStack g M.numPebbles =>
              c2.state = gStratEnc M.numStates (allNodupLists M.numPebbles).length q2 si2 ph2 /\
              GStackMatch (stackOfIdx M.numPebbles si2) alpha2 c2.stack /\
              GReach M g (GConfig.mk q1 c1.heads alpha1) (GConfig.mk q2 c2.heads alpha2) := by
  induction hr with
  | refl c =>
    intro q1 si1 ph1 alpha1 hst hm
    exact Exists.intro q1 (Exists.intro si1 (Exists.intro ph1 (Exists.intro alpha1
      (And.intro hst (And.intro hm (RTC.refl _))))))
  | @step cA cB cC hstep _ ih =>
    intro q1 si1 ph1 alpha1 hst hm
    cases cA with | mk sA hA stA =>
    dsimp only at hst hm
    subst hst
    cases ph1 with
    | false =>
      cases gStratify_step_bwd M g q1 si1 hA hm hstep with | intro q' h1 =>
      cases h1 with | intro si' h2 => cases h2 with | intro ph' h3 => cases h3 with | intro alpha' h4 =>
      cases ih q' si' ph' alpha' h4.1 h4.2.1 with | intro q2 r1 =>
      cases r1 with | intro si2 r2 => cases r2 with | intro ph2 r3 => cases r3 with | intro alpha2 r4 =>
      exact Exists.intro q2 (Exists.intro si2 (Exists.intro ph2 (Exists.intro alpha2
        (And.intro r4.1 (And.intro r4.2.1 (RTC.step h4.2.2 r4.2.2))))))
    | true =>
      have hB := gStratify_true_step_inv M g q1 si1 hA stA hstep
      subst hB
      exact ih q1 si1 false alpha1 rfl hm

/-- Exact acceptance correspondence: `GAcceptsFrom (gStratify M) g u <-> GAcceptsFrom M g u`. -/
theorem gStratify_acceptsFrom_iff {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (u : Fin g.numNodes) :
    GAcceptsFrom (gStratify M) g u <-> GAcceptsFrom M g u := by
  let si0 := idxOfStack M.numPebbles [] List.nodup_nil
  have hm0 : GStackMatch (stackOfIdx M.numPebbles si0) ([] : GPebStack g M.numPebbles) [] := by
    rw [stackOfIdx_idxOfStack]; exact GStackMatch.nil
  constructor
  . intro hacc
    cases hacc with | intro c hc =>
    cases gStratify_reach_bwd M g hc.1 M.init si0 false [] rfl hm0 with | intro q2 r1 =>
    cases r1 with | intro si2 r2 => cases r2 with | intro ph2 r3 => cases r3 with | intro alpha2 r4 =>
    cases c with | mk sc hcH hcS =>
    dsimp only [GIsAcceptingConfig] at hc r4
    have hph : ph2 = false := by
      cases ph2 with
      | false => rfl
      | true =>
        rw [r4.1] at hc
        exact False.elim (gStratify_not_halting_true M g q2 si2 hcH hcS hc.2.1)
    subst hph
    have halpha : alpha2 = [] := by
      have hm2 := r4.2.1
      rw [hc.2.2.1] at hm2
      generalize stackOfIdx M.numPebbles si2 = sl at hm2
      cases hm2; rfl
    have hhalt : GIsHalting M g (GConfig.mk q2 hcH alpha2) := by
      rw [r4.1] at hc
      exact (gStratify_halting_iff M g q2 si2 hcH r4.2.1).mp hc.2.1
    have haccQ : M.acc q2 = true := by
      have ha := hc.2.2.2
      rw [r4.1, gStratify_acc_false] at ha; exact ha
    exact Exists.intro (GConfig.mk q2 hcH alpha2)
      (And.intro r4.2.2 (And.intro hhalt (And.intro halpha haccQ)))
  . intro hacc
    cases hacc with | intro c hc =>
    cases gStratify_reach_fwd M g hc.1 si0 hm0 with | intro si2 r1 =>
    cases r1 with | intro beta2 r2 =>
    have hbeta : beta2 = [] := by
      have hm2 := r2.1
      rw [hc.2.2.1] at hm2
      generalize stackOfIdx M.numPebbles si2 = sl at hm2
      cases hm2; rfl
    have hhalt : GIsHalting (gStratify M) g
        (GConfig.mk (M := gStratify M)
          (gStratEnc M.numStates (allNodupLists M.numPebbles).length c.state si2 false)
          c.heads beta2) :=
      (gStratify_halting_iff M g c.state si2 c.heads r2.1).mpr hc.2.1
    refine Exists.intro _ (And.intro r2.2 (And.intro hhalt (And.intro hbeta ?_)))
    rw [gStratify_acc_false]; exact hc.2.2.2

/-- Exact stack-depth and phase invariant for every instruction of `gStratify M`. -/
theorem gStratify_instr_props {numSyms k : Nat} (M : GNPWA numSyms k)
    (ins' : GPebInstr numSyms k (gStratify M).numStates (gStratify M).numPebbles)
    (hm : Membership.mem (gStratify M).instrs ins') :
    match ins'.lbl with
    | .op (.drop _ x) =>
      gStratDepth M.numStates M.numPebbles ins'.src = x.val /\
      gStratDepth M.numStates M.numPebbles ins'.dst = x.val + 1 /\
      Exists fun q => Exists fun si =>
        ins'.dst = gStratEnc M.numStates (allNodupLists M.numPebbles).length q si true
    | .op (.retrieve x) =>
      gStratDepth M.numStates M.numPebbles ins'.src = x.val + 1 /\
      gStratDepth M.numStates M.numPebbles ins'.dst = x.val /\
      Exists fun q => Exists fun si =>
        ins'.src = gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false
    | _ =>
      gStratDepth M.numStates M.numPebbles ins'.dst =
        gStratDepth M.numStates M.numPebbles ins'.src := by
  have hm0 : Membership.mem (gStratify M).instrs ins' := hm
  dsimp only [gStratify] at hm0
  cases List.mem_append.mp hm0 with
  | inl hstay =>
    unfold gStratStayInstrs at hstay
    cases List.mem_flatMap.mp hstay with | intro q0 hq0 =>
    cases List.mem_map.mp hq0.2 with | intro si0 hsi0 =>
    rw [<- hsi0.2]; dsimp only
    rw [gStratDepth_enc, gStratDepth_enc]
  | inr htr =>
    cases List.mem_flatMap.mp htr with | intro si0 hsi0 =>
    cases List.mem_flatMap.mp hsi0.2 with | intro ins hins =>
    have htrM := hins.2
    unfold gStratTranslateInstr at htrM
    cases hlbl : ins.lbl with
    | op o =>
      rw [hlbl] at htrM; dsimp only at htrM
      cases o with
      | stay | inmove _ _ | outmove _ _ =>
        have hEq := List.mem_singleton.mp htrM; rw [hEq]; dsimp only
        rw [gStratDepth_enc, gStratDepth_enc]
      | drop i x =>
        by_cases hx : Membership.mem (stackOfIdx M.numPebbles si0) x
        . simp only [hx, dite_true] at htrM; cases htrM
        . simp only [hx, dite_false] at htrM
          have hEq := List.mem_singleton.mp htrM; rw [hEq]; dsimp only
          rw [gStratDepth_enc, gStratDepth_enc, stackOfIdx_idxOfStack, List.length_cons]
          exact And.intro rfl (And.intro rfl (Exists.intro ins.dst (Exists.intro _ rfl)))
      | retrieve x =>
        dsimp only at htrM
        cases (mem_gStratRetrieveInstr_iff ins.src ins.dst si0 x _ _ ins').mp htrM with
        | intro s' hs' =>
          cases hs'.2 with | intro hlen hrest =>
          cases hrest with | intro hnd' hEq =>
          rw [hEq]; dsimp only
          rw [gStratDepth_enc, gStratDepth_enc, hs'.1, stackOfIdx_idxOfStack, List.length_cons]
          exact And.intro rfl (And.intro rfl (Exists.intro ins.src (Exists.intro si0 rfl)))
      | jump i x =>
        by_cases hx : Membership.mem (stackOfIdx M.numPebbles si0) x
        . simp only [hx, ite_true] at htrM
          have hEq := List.mem_singleton.mp htrM; rw [hEq]; dsimp only
          rw [gStratDepth_enc, gStratDepth_enc]
        . simp only [hx, ite_false] at htrM; cases htrM
    | posTest tst | negTest tst =>
      rw [hlbl] at htrM; dsimp only at htrM
      have hEq := List.mem_singleton.mp htrM; rw [hEq]; dsimp only
      rw [gStratDepth_enc, gStratDepth_enc]

end PNP.EngelfrietH07SearchableGraphCore
