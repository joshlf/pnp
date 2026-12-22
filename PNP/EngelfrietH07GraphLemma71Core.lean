/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore

/-!
# Lemma 7.1: Graph Automata to Transitive-Closure Logic (Engelfriet-Hoogeboom 2007, Section 7)

This module establishes Lemma 7.1 (Section 7, p. 19) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

For every arbitrary graph family `F`, every `k`, and every `k`-head graph-walking automaton with
nested pebbles (with or without head-jump instructions):
- `DPW_k A <= FO+posDTC^k <= FO+DTC^k`, and
- `NPW_k A <= FO+posTC^k <= FO+TC^k`,
for both universal-start acceptance (`GAcceptsAll`) and existential-start acceptance
(`GAcceptsExists`), with no start-independence assumption required.

## Main Components

- **Single-Step & Macro-Step Matrix Encoding:** `gLabelFormula`, `gFlatLevelMatrix`,
  `gMacroSubMap`, `gMacroLevelMatrix`, and bottom-up stratified level matrices `gLevelMatrix`.
- **Balanced-Run Induction:** `GRunAbove`, `gRunAbove_first_return`, and `gLevelMatrix_spec`
  proving exact equivalence between `GMatrixPath` and balanced runs above `canonStack`, preserving
  `GIsNNFPosTC`, `GIsDetMatrix`, and global `GIsDTC` for deterministic automata.
- **Empty-Stack Halting & Main Theorem:** `gHaltingEmptyFormula`, `gAcceptsFromFormula`,
  `lemma7_1_acceptsFrom_formula`, and full inclusion corollaries across standard (`NoJumps`),
  jump-enabled, universal-start, and existential-start graph-walking automata.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore

namespace PNP.EngelfrietH07GraphLemma71Core

/-! ## Section 1: Lemma 7.1 (Bottom-Up Stratified Elimination for Graph Automata) -/

/-- Variable index for outer pebble `r : Fin d` in context `d + 2 * k`. -/
def gEnvVar (d k : Nat) (r : Fin d) : Fin (d + 2 * k) :=
  Fin.mk r.val (by have := r.isLt; omega)

/-- Variable index for source head `i : Fin k` in context `d + 2 * k`. -/
def gSrcVar (d k : Nat) (i : Fin k) : Fin (d + 2 * k) :=
  Fin.mk (d + i.val) (by have := i.isLt; omega)

/-- Variable index for destination head `i : Fin k` in context `d + 2 * k`. -/
def gDstVar (d k : Nat) (i : Fin k) : Fin (d + 2 * k) :=
  Fin.mk (d + k + i.val) (by have := i.isLt; omega)

/-- Evaluation of `gEnvVar` under `append2k env a b`. -/
theorem append2k_gEnvVar {alpha : Type} {d k : Nat} (env : Fin d -> alpha)
    (a b : Fin k -> alpha) (r : Fin d) :
    append2k env a b (gEnvVar d k r) = env r := by
  unfold append2k gEnvVar; simp only [r.isLt, dite_true]

/-- Evaluation of `gSrcVar` under `append2k env a b`. -/
theorem append2k_gSrcVar {alpha : Type} {d k : Nat} (env : Fin d -> alpha)
    (a b : Fin k -> alpha) (i : Fin k) :
    append2k env a b (gSrcVar d k i) = a i := by
  unfold append2k gSrcVar
  have h1 : Not (d + i.val < d) := by omega
  have h2 : d + i.val < d + k := by have := i.isLt; omega
  simp only [h1, h2, dite_false, dite_true]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Evaluation of `gDstVar` under `append2k env a b`. -/
theorem append2k_gDstVar {alpha : Type} {d k : Nat} (env : Fin d -> alpha)
    (a b : Fin k -> alpha) (i : Fin k) :
    append2k env a b (gDstVar d k i) = b i := by
  unfold append2k gDstVar
  have h1 : Not (d + k + i.val < d) := by omega
  have h2 : Not (d + k + i.val < d + k) := by omega
  simp only [h1, h2, dite_false]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Conjunction asserting `b = a` across all `k` heads. -/
def gHeadsEqFormula (numSyms d k : Nat) : GFormula numSyms k (d + 2 * k) :=
  gConjList ((List.finRange k).map fun i => .eq (gDstVar d k i) (gSrcVar d k i))

/-- Conjunction asserting `b h = a h` for all heads `h != i`. -/
def gOtherHeadsEqFormula (numSyms d k : Nat) (i : Fin k) : GFormula numSyms k (d + 2 * k) :=
  gConjList (((List.finRange k).filter fun h => !(decide (h = i))).map fun h =>
    .eq (gDstVar d k h) (gSrcVar d k h))

/-- Exact semantics of `gHeadsEqFormula`. -/
theorem evalGFormula_gHeadsEqFormula {numSyms d k : Nat} (g : LabeledGraph numSyms)
    (env : Fin d -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gHeadsEqFormula numSyms d k) (append2k env a b) <-> b = a := by
  unfold gHeadsEqFormula
  rw [evalGFormula_gConjList]
  constructor
  . intro hall; funext i
    have hi := hall (.eq (gDstVar d k i) (gSrcVar d k i))
      (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl)))
    simp only [evalGFormula, append2k_gDstVar, append2k_gSrcVar] at hi; exact hi
  . intro heq f hf
    cases List.mem_map.mp hf with | intro i hi =>
    rw [<- hi.2]; simp only [evalGFormula, append2k_gDstVar, append2k_gSrcVar, heq]

/-- Exact semantics of `gOtherHeadsEqFormula`. -/
theorem evalGFormula_gOtherHeadsEqFormula {numSyms d k : Nat} (g : LabeledGraph numSyms)
    (env : Fin d -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes) (i : Fin k) :
    evalGFormula g (gOtherHeadsEqFormula numSyms d k i) (append2k env a b) <->
      forall h : Fin k, Not (h = i) -> b h = a h := by
  unfold gOtherHeadsEqFormula
  rw [evalGFormula_gConjList]
  constructor
  . intro hall h hne
    have hm : Membership.mem ((List.finRange k).filter fun x => !(decide (x = i))) h :=
      List.mem_filter.mpr (And.intro (List.mem_finRange h) (by simp [hne]))
    have hf := hall (.eq (gDstVar d k h) (gSrcVar d k h))
      (List.mem_map.mpr (Exists.intro h (And.intro hm rfl)))
    simp only [evalGFormula, append2k_gDstVar, append2k_gSrcVar] at hf; exact hf
  . intro hall f hf
    cases List.mem_map.mp hf with | intro h hh =>
    have hflt := List.mem_filter.mp hh.1
    have hne : Not (h = i) := by
      have h2 := hflt.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2; exact h2
    rw [<- hh.2]; simp only [evalGFormula, append2k_gDstVar, append2k_gSrcVar]
    exact hall h hne

/-- Pure-FO NNF formula encoding a positive or negated atomic graph test at canonical stack depth `d`. -/
def gTestFormula {numSyms k P : Nat} (d : Nat) :
    Bool -> GPebTest numSyms k P -> GFormula numSyms k (d + 2 * k)
  | true, .lab i s => .lab s (gSrcVar d k i)
  | false, .lab i s => .neg (.lab s (gSrcVar d k i))
  | true, .inedge i s =>
    .ex (.edg s (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) (Fin.mk (d + i.val) (by have := i.isLt; omega)))
  | false, .inedge i s =>
    .all (.neg (.edg s (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) (Fin.mk (d + i.val) (by have := i.isLt; omega))))
  | true, .outedge i s =>
    .ex (.edg s (Fin.mk (d + i.val) (by have := i.isLt; omega)) (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)))
  | false, .outedge i s =>
    .all (.neg (.edg s (Fin.mk (d + i.val) (by have := i.isLt; omega)) (Fin.mk (d + 2 * k) (Nat.lt_succ_self _))))
  | true, .peb i r =>
    if hr : r.val < d then .eq (gSrcVar d k i) (gEnvVar d k (Fin.mk r.val hr)) else .ff
  | false, .peb i r =>
    if hr : r.val < d then .neg (.eq (gSrcVar d k i) (gEnvVar d k (Fin.mk r.val hr))) else .tt

/-- `gTestFormula` is pure `GIsFO` and `GIsNNFPosTC`. -/
theorem gTestFormula_isFO_and_nnf {numSyms k P : Nat} (d : Nat) (pol : Bool)
    (tst : GPebTest numSyms k P) :
    GIsFO (gTestFormula d pol tst) /\ GIsNNFPosTC (gTestFormula d pol tst) := by
  cases pol <;> cases tst with
  | lab _ _ | inedge _ _ | outedge _ _ => exact And.intro trivial trivial
  | peb _ r =>
    unfold gTestFormula
    by_cases hr : r.val < d
    . simp only [hr, dite_true]; exact And.intro trivial trivial
    . simp only [hr, dite_false]; exact And.intro trivial trivial

/-- Exact semantics of `gTestFormula` at `canonStack d hle env`. -/
theorem evalGFormula_gTestFormula {numSyms k P d : Nat} (hle : d <= P)
    (g : LabeledGraph numSyms) (env : Fin d -> Fin g.numNodes) (a b : Fin k -> Fin g.numNodes)
    (pol : Bool) (tst : GPebTest numSyms k P) :
    evalGFormula g (gTestFormula d pol tst) (append2k env a b) <->
      (if pol then gEvalTest g a (canonStack d hle env) tst
       else Not (gEvalTest g a (canonStack d hle env) tst)) := by
  cases tst with
  | lab i s =>
    cases pol <;> simp [gTestFormula, evalGFormula, gEvalTest, append2k_gSrcVar]
  | inedge i s =>
    have hu : forall w : Fin g.numNodes,
        snocEnv (append2k env a b) w (Fin.mk (d + i.val) (by have := i.isLt; omega)) = a i := by
      intro w; unfold snocEnv
      have h1 : d + i.val < d + 2 * k := by have := i.isLt; omega
      simp only [h1, dite_true]
      exact append2k_gSrcVar env a b i
    have hw : forall w : Fin g.numNodes,
        snocEnv (append2k env a b) w (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) = w := by
      intro w; unfold snocEnv; simp only [Nat.lt_irrefl, dite_false]
    have his : (g.inEdge s (a i)).isSome = true <-> Exists fun w => HasEdge g s w (a i) := by
      cases h : g.inEdge s (a i) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hex; cases hex with | intro w hw0 =>
        have hi0 := (hasEdge_iff_inEdge g s w (a i)).mp hw0
        rw [h] at hi0; cases hi0
      | some w =>
        simp only [Option.isSome_some, true_iff]
        exact Exists.intro w ((hasEdge_iff_inEdge g s w (a i)).mpr h)
    cases pol with
    | true =>
      simp only [gTestFormula, ite_true, evalGFormula, gEvalTest, hu, hw, his]
    | false =>
      simp only [gTestFormula, evalGFormula, gEvalTest, hu, hw, his]
      constructor
      . intro hall hex; cases hex with | intro w hw0 => exact hall w hw0
      . intro hnot w hw0; exact hnot (Exists.intro w hw0)
  | outedge i s =>
    have hu : forall w : Fin g.numNodes,
        snocEnv (append2k env a b) w (Fin.mk (d + i.val) (by have := i.isLt; omega)) = a i := by
      intro w; unfold snocEnv
      have h1 : d + i.val < d + 2 * k := by have := i.isLt; omega
      simp only [h1, dite_true]
      exact append2k_gSrcVar env a b i
    have hw : forall w : Fin g.numNodes,
        snocEnv (append2k env a b) w (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) = w := by
      intro w; unfold snocEnv; simp only [Nat.lt_irrefl, dite_false]
    have his : (g.outEdge s (a i)).isSome = true <-> Exists fun w => HasEdge g s (a i) w := by
      cases h : g.outEdge s (a i) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hex; cases hex with | intro w hw0 =>
        unfold HasEdge at hw0; rw [h] at hw0; cases hw0
      | some w =>
        simp only [Option.isSome_some, true_iff]
        exact Exists.intro w h
    cases pol with
    | true =>
      simp only [gTestFormula, ite_true, evalGFormula, gEvalTest, hu, hw, his]
    | false =>
      simp only [gTestFormula, evalGFormula, gEvalTest, hu, hw, his]
      constructor
      . intro hall hex; cases hex with | intro w hw0 => exact hall w hw0
      . intro hnot w hw0; exact hnot (Exists.intro w hw0)
  | peb i r =>
    dsimp only [gEvalTest]
    rw [mem_canonStack_iff]
    cases pol with
    | true =>
      unfold gTestFormula
      by_cases hr : r.val < d
      . simp only [hr, dite_true, ite_true, evalGFormula, append2k_gSrcVar, append2k_gEnvVar]
        constructor
        . intro heq; exact Exists.intro trivial heq.symm
        . intro hex; cases hex with | intro _ heq => exact heq.symm
      . simp only [hr, dite_false, ite_true, evalGFormula, false_iff]
        intro hex; cases hex with | intro hr' _ => exact hr'
    | false =>
      unfold gTestFormula
      by_cases hr : r.val < d
      . simp only [hr, dite_true, evalGFormula, append2k_gSrcVar, append2k_gEnvVar]
        constructor
        . intro hne hex; cases hex with | intro _ heq => exact hne heq.symm
        . intro hnot heq; exact hnot (Exists.intro trivial heq.symm)
      . simp only [hr, dite_false, evalGFormula, true_iff]
        intro hex; cases hex with | intro hr' _ => exact hr'

/-- Pure-FO NNF formula encoding a single non-`drop`, non-`retrieve` instruction label at depth `d`. -/
def gLabelFormula {numSyms k P : Nat} (d : Nat) :
    GPebLabel numSyms k P -> GFormula numSyms k (d + 2 * k)
  | .op .stay => gHeadsEqFormula numSyms d k
  | .op (.inmove i s) =>
    .conj (.edg s (gDstVar d k i) (gSrcVar d k i)) (gOtherHeadsEqFormula numSyms d k i)
  | .op (.outmove i s) =>
    .conj (.edg s (gSrcVar d k i) (gDstVar d k i)) (gOtherHeadsEqFormula numSyms d k i)
  | .op (.drop _ _) => .ff
  | .op (.retrieve _) => .ff
  | .op (.jump i r) =>
    if hr : r.val < d then
      .conj (.eq (gDstVar d k i) (gEnvVar d k (Fin.mk r.val hr))) (gOtherHeadsEqFormula numSyms d k i)
    else .ff
  | .posTest tst => .conj (gTestFormula d true tst) (gHeadsEqFormula numSyms d k)
  | .negTest tst => .conj (gTestFormula d false tst) (gHeadsEqFormula numSyms d k)

/-- Helper: `gHeadsEqFormula` and `gOtherHeadsEqFormula` are `GIsFO` and `GIsNNFPosTC`. -/
theorem gHeadsEq_isFO_and_nnf (numSyms d k : Nat) (i : Fin k) :
    (GIsFO (gHeadsEqFormula numSyms d k) /\ GIsNNFPosTC (gHeadsEqFormula numSyms d k)) /\
    (GIsFO (gOtherHeadsEqFormula numSyms d k i) /\ GIsNNFPosTC (gOtherHeadsEqFormula numSyms d k i)) := by
  have hfoConj : forall (fs : List (GFormula numSyms k (d + 2 * k))),
      (forall f, Membership.mem fs f -> GIsFO f) -> GIsFO (gConjList fs) := by
    intro fs; induction fs with
    | nil => intro _; trivial
    | cons f fs ih =>
      intro h; exact And.intro (h f (List.mem_cons_self ..))
        (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  . exact hfoConj _ (fun f hf => by cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  . exact (gConjList_preserves (F := fun _ => True) _).2.2
      (fun f hf => by cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  . exact hfoConj _ (fun f hf => by cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  . exact (gConjList_preserves (F := fun _ => True) _).2.2
      (fun f hf => by cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)

/-- `gLabelFormula` is pure `GIsFO`, global `GIsDTC`, and `GIsNNFPosTC`. -/
theorem gLabelFormula_fragments {numSyms k P : Nat} (d : Nat) (lbl : GPebLabel numSyms k P) :
    GIsFO (gLabelFormula d lbl) /\ GIsDTC (gLabelFormula d lbl) /\ GIsNNFPosTC (gLabelFormula d lbl) := by
  have hfoConj : forall (fs : List (GFormula numSyms k (d + 2 * k))),
      (forall f, Membership.mem fs f -> GIsFO f) -> GIsFO (gConjList fs) := by
    intro fs; induction fs with
    | nil => intro _; trivial
    | cons f fs ih =>
      intro h; exact And.intro (h f (List.mem_cons_self ..))
        (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  have hheq : GIsFO (gHeadsEqFormula numSyms d k) /\ GIsNNFPosTC (gHeadsEqFormula numSyms d k) := by
    refine And.intro (hfoConj _ fun f hf => ?_) ((gConjList_preserves (F := fun _ => True) _).2.2 fun f hf => ?_)
    . cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial
    . cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial
  have h1 : GIsFO (gLabelFormula d lbl) /\ GIsNNFPosTC (gLabelFormula d lbl) := by
    cases lbl with
    | op o =>
      cases o with
      | stay => exact hheq
      | inmove i _ =>
        exact And.intro (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.1)
          (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.2)
      | outmove i _ =>
        exact And.intro (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.1)
          (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.2)
      | drop _ _ | retrieve _ => exact And.intro trivial trivial
      | jump i r =>
        unfold gLabelFormula
        by_cases hr : r.val < d
        . simp only [hr, dite_true]
          exact And.intro (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.1)
            (And.intro trivial (gHeadsEq_isFO_and_nnf numSyms d k i).2.2)
        . simp only [hr, dite_false]; exact And.intro trivial trivial
    | posTest tst =>
      have ht := gTestFormula_isFO_and_nnf d true tst
      exact And.intro (And.intro ht.1 hheq.1) (And.intro ht.2 hheq.2)
    | negTest tst =>
      have ht := gTestFormula_isFO_and_nnf d false tst
      exact And.intro (And.intro ht.1 hheq.1) (And.intro ht.2 hheq.2)
  exact And.intro h1.1 (And.intro (gIsFO_implies_isDTC h1.1) h1.2)

/-- Predicate asserting a label is neither `drop` nor `retrieve`. -/
def isFlatLabel {numSyms k P : Nat} : GPebLabel numSyms k P -> Prop
  | .op (.drop _ _) => False
  | .op (.retrieve _) => False
  | _ => True

/-- Exact semantics of `gLabelFormula`: matches `GStepInstr` for flat instructions preserving
`canonStack d hle env`. -/
theorem evalGFormula_gLabelFormula {numSyms k : Nat} (M : GNPWA numSyms k) {d : Nat}
    (hle : d <= M.numPebbles) (g : LabeledGraph numSyms)
    (env : Fin d -> Fin g.numNodes) (ins : GPebInstr numSyms k M.numStates M.numPebbles)
    (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gLabelFormula d ins.lbl) (append2k env a b) <->
      isFlatLabel ins.lbl /\
      GStepInstr M g ins (GConfig.mk ins.src a (canonStack d hle env))
        (GConfig.mk ins.dst b (canonStack d hle env)) := by
  unfold GStepInstr
  cases hlbl : ins.lbl with
  | op o =>
    cases o with
    | stay =>
      simp only [gLabelFormula, evalGFormula_gHeadsEqFormula, isFlatLabel, true_and, and_true]
    | inmove i s =>
      simp only [gLabelFormula, evalGFormula, append2k_gDstVar, append2k_gSrcVar,
        evalGFormula_gOtherHeadsEqFormula, isFlatLabel, hasEdge_iff_inEdge, true_and, and_true]
    | outmove i s =>
      simp only [gLabelFormula, evalGFormula, append2k_gDstVar, append2k_gSrcVar,
        evalGFormula_gOtherHeadsEqFormula, isFlatLabel, HasEdge, true_and, and_true]
    | drop _ _ =>
      simp only [gLabelFormula, evalGFormula, isFlatLabel, false_and]
    | retrieve _ =>
      simp only [gLabelFormula, evalGFormula, isFlatLabel, false_and]
    | jump i r =>
      unfold gLabelFormula
      simp only [isFlatLabel, gStackLookup_canonStack, true_and, and_true]
      by_cases hr : r.val < d
      . simp only [hr, dite_true, evalGFormula, append2k_gDstVar, append2k_gEnvVar,
          evalGFormula_gOtherHeadsEqFormula, Option.some.injEq]
        exact Iff.intro (fun h => And.intro h.1.symm h.2) (fun h => And.intro h.1.symm h.2)
      . simp only [hr, dite_false, evalGFormula, false_iff]
        intro h; cases h.1
  | posTest tst =>
    simp only [gLabelFormula, evalGFormula, evalGFormula_gTestFormula hle,
      evalGFormula_gHeadsEqFormula, isFlatLabel, ite_true, true_and, and_true]
  | negTest tst =>
    simp only [gLabelFormula, evalGFormula, evalGFormula_gTestFormula hle,
      evalGFormula_gHeadsEqFormula, isFlatLabel, Bool.false_eq_true, ite_false, true_and, and_true]

/-- Variable substitution map for macro-step elimination: substitutes dropped pebble `d` with
head `i` of `a`, keeping `env` (`0..d-1`), `a` (`d..d+k-1`), and `b` (`d+k..d+2k-1`). -/
def gMacroSubMap (d k : Nat) (i : Fin k) (r : Fin ((d + 1) + 2 * k)) : Fin (d + 2 * k) :=
  if h1 : r.val < d then
    Fin.mk r.val (by omega)
  else if h2 : r.val = d then
    Fin.mk (d + i.val) (by have := i.isLt; omega)
  else if h3 : r.val < d + 1 + k then
    Fin.mk (d + (r.val - (d + 1))) (by omega)
  else
    Fin.mk (d + k + (r.val - (d + 1 + k))) (by have := r.isLt; omega)

/-- Environment equation for `gMacroSubMap`. -/
theorem gMacroSubMap_eval {alpha : Type} {d k : Nat} (i : Fin k)
    (env : Fin d -> alpha) (a b : Fin k -> alpha) :
    (fun r => append2k env a b (gMacroSubMap d k i r)) = append2k (snocEnv env (a i)) a b := by
  funext r; unfold gMacroSubMap append2k snocEnv
  by_cases h1 : r.val < d
  . have h1a : r.val < d + 1 := by omega
    simp only [h1, h1a, dite_true]
  . by_cases h2 : r.val = d
    . have h2a : r.val < d + 1 := by omega
      have h2b : Not (d + i.val < d) := by omega
      have h2c : d + i.val < d + k := by have := i.isLt; omega
      simp only [h1, h2a, dite_false, dite_true]
      simp only [h2, dite_true, h2b, h2c, dite_false]
      congr 1; apply Fin.ext; dsimp only; omega
    . by_cases h3 : r.val < d + 1 + k
      . have h3a : Not (r.val < d + 1) := by omega
        have h3b : Not (d + (r.val - (d + 1)) < d) := by omega
        have h3c : d + (r.val - (d + 1)) < d + k := by omega
        simp only [h1, h2, h3, h3a, h3b, h3c, dite_false, dite_true]
        congr 1; apply Fin.ext; dsimp only; omega
      . have h4a : Not (r.val < d + 1) := by omega
        have h4b : Not (d + k + (r.val - (d + 1 + k)) < d) := by omega
        have h4c : Not (d + k + (r.val - (d + 1 + k)) < d + k) := by omega
        simp only [h1, h2, h3, h4a, h4b, h4c, dite_false]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Helper: single-step flat formula matrix at depth `d` for `gStratify M`. -/
def gFlatLevelMatrix {numSyms k : Nat} (M : GNPWA numSyms k) (d : Nat) :
    GMatrixPhi numSyms k d (gStratify M).numStates :=
  fun p q =>
    if gStratDepth M.numStates M.numPebbles p = d then
      gDisjList (((gStratify M).instrs.filter fun ins =>
        decide (ins.src = p) && decide (ins.dst = q)).map fun ins =>
        gLabelFormula d ins.lbl)
    else .ff

/-- Helper: macro-step formula matrix at depth `d` built from closure `Psi` at depth `d + 1`. -/
def gMacroLevelMatrix {numSyms k : Nat} (M : GNPWA numSyms k) (d : Nat)
    (Psi : GMatrixPhi numSyms k (d + 1) (gStratify M).numStates) :
    GMatrixPhi numSyms k d (gStratify M).numStates :=
  fun p q =>
    gDisjList ((gStratify M).instrs.flatMap fun insD =>
      if insD.src = p then
        match insD.lbl with
        | .op (.drop i x) =>
          if x.val = d then
            (gStratify M).instrs.flatMap fun insR =>
              if insR.dst = q then
                match insR.lbl with
                | .op (.retrieve y) =>
                  if y.val = d then [gRenameVars (gMacroSubMap d k i) (Psi insD.dst insR.src)]
                  else []
                | _ => []
              else []
          else []
        | _ => []
      else [])

/-- Bottom-up stratified level matrix `Phi^{(d)}` at depth `d` (`rem = M.numPebbles - d`). -/
def gLevelMatrix {numSyms k : Nat} (M : GNPWA numSyms k) :
    (rem d : Nat) -> d + rem = M.numPebbles -> GMatrixPhi numSyms k d (gStratify M).numStates
  | 0, d, _ => gFlatLevelMatrix M d
  | rem + 1, d, hd =>
    let nextClosure := gCompClosure (gLevelMatrix M rem (d + 1) (by omega))
    fun p q => .disj (gFlatLevelMatrix M d p q) (gMacroLevelMatrix M d nextClosure p q)

/-- Exact semantics of `gFlatLevelMatrix`. -/
theorem evalGFormula_gFlatLevelMatrix {numSyms k : Nat} (M : GNPWA numSyms k) {d : Nat}
    (hle : d <= M.numPebbles) (g : LabeledGraph numSyms) (env : Fin d -> Fin g.numNodes)
    (p q : Fin (gStratify M).numStates) (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gFlatLevelMatrix M d p q) (append2k env a b) <->
      gStratDepth M.numStates M.numPebbles p = d /\
      Exists fun ins =>
        Membership.mem (gStratify M).instrs ins /\ ins.src = p /\ ins.dst = q /\
        isFlatLabel ins.lbl /\
        GStepInstr (gStratify M) g ins
          (GConfig.mk p a (canonStack d hle env))
          (GConfig.mk q b (canonStack d hle env)) := by
  unfold gFlatLevelMatrix
  by_cases hd : gStratDepth M.numStates M.numPebbles p = d
  . simp only [hd, ite_true, evalGFormula_gDisjList, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, true_and]
    constructor
    . intro h
      cases h with | intro f hf =>
      cases hf.1 with | intro ins hins =>
      rw [<- hins.2] at hf
      have hsrc : ins.src = p := hins.1.2.1
      have hdst : ins.dst = q := hins.1.2.2
      have hev := (evalGFormula_gLabelFormula (gStratify M) hle g env ins a b).mp hf.2
      rw [hsrc, hdst] at hev
      exact Exists.intro ins (And.intro hins.1.1 (And.intro hsrc (And.intro hdst hev)))
    . intro h
      cases h with | intro ins hi =>
      refine Exists.intro (gLabelFormula d ins.lbl)
        (And.intro (Exists.intro ins (And.intro (And.intro hi.1 (And.intro hi.2.1 hi.2.2.1)) rfl)) ?_)
      have hev := hi.2.2.2
      rw [<- hi.2.1, <- hi.2.2.1] at hev
      exact (evalGFormula_gLabelFormula (gStratify M) hle g env ins a b).mpr hev
  . simp only [hd, ite_false, evalGFormula, false_and]

/-- Exact semantics of `gMacroLevelMatrix`. -/
theorem evalGFormula_gMacroLevelMatrix {numSyms k : Nat} (M : GNPWA numSyms k) {d : Nat}
    (Psi : GMatrixPhi numSyms k (d + 1) (gStratify M).numStates)
    (g : LabeledGraph numSyms) (env : Fin d -> Fin g.numNodes)
    (p q : Fin (gStratify M).numStates) (a b : Fin k -> Fin g.numNodes) :
    evalGFormula g (gMacroLevelMatrix M d Psi p q) (append2k env a b) <->
      Exists fun insD => Exists fun i : Fin k => Exists fun x : Fin (gStratify M).numPebbles =>
        Exists fun insR => Exists fun y : Fin (gStratify M).numPebbles =>
          Membership.mem (gStratify M).instrs insD /\ insD.src = p /\
          insD.lbl = .op (.drop i x) /\ x.val = d /\
          Membership.mem (gStratify M).instrs insR /\ insR.dst = q /\
          insR.lbl = .op (.retrieve y) /\ y.val = d /\
          evalGFormula g (Psi insD.dst insR.src) (append2k (snocEnv env (a i)) a b) := by
  unfold gMacroLevelMatrix
  rw [evalGFormula_gDisjList]
  constructor
  . intro h
    cases h with | intro f hf =>
    cases List.mem_flatMap.mp hf.1 with | intro insD hD =>
    by_cases hsrc : insD.src = p
    . simp only [hsrc, ite_true] at hD
      cases hlblD : insD.lbl with
      | op oD =>
        rw [hlblD] at hD
        cases oD with
        | drop i x =>
          by_cases hxd : x.val = d
          . simp only [hxd, ite_true] at hD
            cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
            by_cases hdst : insR.dst = q
            . simp only [hdst, ite_true] at hR
              cases hlblR : insR.lbl with
              | op oR =>
                rw [hlblR] at hR
                cases oR with
                | retrieve y =>
                  by_cases hyd : y.val = d
                  . simp only [hyd, ite_true, List.mem_singleton] at hR
                    have hfEq : f = gRenameVars (gMacroSubMap d k i) (Psi insD.dst insR.src) := hR.2
                    rw [hfEq, evalGFormula_gRenameVars, gMacroSubMap_eval] at hf
                    exact Exists.intro insD (Exists.intro i (Exists.intro x (Exists.intro insR (Exists.intro y
                      (And.intro hD.1 (And.intro hsrc (And.intro hlblD (And.intro hxd
                        (And.intro hR.1 (And.intro hdst (And.intro hlblR (And.intro hyd hf.2))))))))))))
                  . simp only [hyd, ite_false] at hR; cases hR.2
                | stay | inmove _ _ | outmove _ _ | drop _ _ | jump _ _ => cases hR.2
              | posTest _ | negTest _ => rw [hlblR] at hR; cases hR.2
            . simp only [hdst, ite_false] at hR; cases hR.2
          . simp only [hxd, ite_false] at hD; cases hD.2
        | stay | inmove _ _ | outmove _ _ | retrieve _ | jump _ _ => cases hD.2
      | posTest _ | negTest _ => rw [hlblD] at hD; cases hD.2
    . simp only [hsrc, ite_false] at hD; cases hD.2
  . intro h
    cases h with | intro insD h1 => cases h1 with | intro i h2 => cases h2 with | intro x h3 =>
    cases h3 with | intro insR h4 => cases h4 with | intro y h5 =>
    refine Exists.intro (gRenameVars (gMacroSubMap d k i) (Psi insD.dst insR.src)) (And.intro ?_ ?_)
    . refine List.mem_flatMap.mpr (Exists.intro insD (And.intro h5.1 ?_))
      simp only [h5.2.1, h5.2.2.1, h5.2.2.2.1, ite_true]
      refine List.mem_flatMap.mpr (Exists.intro insR (And.intro h5.2.2.2.2.1 ?_))
      simp only [h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, ite_true, List.mem_singleton]
    . rw [evalGFormula_gRenameVars, gMacroSubMap_eval]
      exact h5.2.2.2.2.2.2.2.2

/-- Nonempty run of `gStratify M` of length `len + 1` staying at stacks extending `base`. -/
inductive GRunAbove {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (base : GPebStack g M.numPebbles) : Nat -> GConfig M g -> GConfig M g -> Prop where
  -- Single step between configurations extending `base`.
  | single {c1 c2 : GConfig M g} (hst : GStep M g c1 c2) : GRunAbove M g base 0 c1 c2
  -- Multi-step path whose intermediate stack extends `base` (`cMid.stack = pref ++ base`).
  | step {len : Nat} {c1 cMid c2 : GConfig M g}
      (hst : GStep M g c1 cMid)
      (hext : Exists fun pref => cMid.stack = pref ++ base)
      (hrest : GRunAbove M g base len cMid c2) :
      GRunAbove M g base (len + 1) c1 c2

/-- Append a `GRunAbove` to another `GRunAbove` through an endpoint extending `base`. -/
theorem gRunAbove_trans {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {base : GPebStack g M.numPebbles} {l1 l2 : Nat} {c1 c2 c3 : GConfig M g}
    (h1 : GRunAbove M g base l1 c1 c2) (hext : Exists fun pref => c2.stack = pref ++ base)
    (h2 : GRunAbove M g base l2 c2 c3) :
    GRunAbove M g base (l1 + l2 + 1) c1 c3 := by
  induction h1 with
  | single hst =>
    have heq : 0 + l2 + 1 = l2 + 1 := by omega
    rw [heq]; exact GRunAbove.step hst hext h2
  | @step n _ _ _ hst hm _ ih =>
    have heq : n + 1 + l2 + 1 = (n + l2 + 1) + 1 := by omega
    rw [heq]; exact GRunAbove.step hst hm (ih hext h2)

/-- Lift `GRunAbove` from an extended base `top :: base` to `base`. -/
theorem gRunAbove_weaken_base {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {top : Prod (Fin M.numPebbles) (Fin g.numNodes)} {base : GPebStack g M.numPebbles}
    {len : Nat} {c1 c2 : GConfig M g}
    (h : GRunAbove M g (top :: base) len c1 c2) : GRunAbove M g base len c1 c2 := by
  induction h with
  | single hst => exact GRunAbove.single hst
  | step hst hext _ ih =>
    cases hext with | intro pref hp =>
    exact GRunAbove.step hst (Exists.intro (pref ++ [top]) (by rw [List.append_assoc]; exact hp)) ih

/-- Nonempty reachability `GReachPlus` equals `Exists len, GRunAbove M g [] len`. -/
theorem gRunAbove_nil_iff {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (c1 c2 : GConfig M g) :
    (Exists fun len => GRunAbove M g [] len c1 c2) <->
      Exists fun cMid => GStep M g c1 cMid /\ GReach M g cMid c2 := by
  constructor
  . intro h; cases h with | intro len hrun =>
    induction hrun with
    | single hst => exact Exists.intro _ (And.intro hst (RTC.refl _))
    | step hst _ _ ih =>
      cases ih with | intro cM hcM =>
      exact Exists.intro _ (And.intro hst (RTC.step hcM.1 hcM.2))
  . intro h; cases h with | intro cMid hcM =>
    cases hcM with | intro h1 h2 =>
    induction h2 generalizing c1 with
    | refl _ => exact Exists.intro 0 (GRunAbove.single h1)
    | step hst2 _ ih =>
      cases ih _ hst2 with | intro len hrun =>
      exact Exists.intro (len + 1) (GRunAbove.step h1 (Exists.intro _ (List.append_nil _).symm) hrun)

/-- First-return decomposition for a run starting at `top :: base` and ending at `base`:
splits into a (possibly 0-step) prefix staying at `>= top :: base` followed by the first step
whose target stack is `base` (which must pop `top`), followed by the remaining suffix above `base`. -/
theorem gRunAbove_first_return {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms)
    (top : Prod (Fin M.numPebbles) (Fin g.numNodes)) (base : GPebStack g M.numPebbles) :
    forall (len : Nat) (c1 c2 : GConfig M g),
      GRunAbove M g base len c1 c2 ->
      (Exists fun pref => c1.stack = pref ++ (top :: base)) ->
      c2.stack = base ->
      Exists fun cRet : GConfig M g =>
        Exists fun cAfter : GConfig M g =>
          cRet.stack = top :: base /\
          cAfter.stack = base /\
          GStep M g cRet cAfter /\
          ((c1 = cRet) \/ Exists fun l1 => l1 < len /\ GRunAbove M g (top :: base) l1 c1 cRet) /\
          ((cAfter = c2) \/ Exists fun l2 => l2 < len /\ GRunAbove M g base l2 cAfter c2) := by
  intro len; induction len with
  | zero =>
    intro c1 c2 hrun hext1 hst2
    cases hrun with
    | single hst =>
      cases hext1 with | intro pref hp =>
      have hlen : c1.stack.length <= base.length + 1 := by
        cases hst with | intro ins hi =>
        have hb := hi.2.2.2
        cases hlbl : ins.lbl with
        | op o =>
          rw [hlbl] at hb
          cases o with
          | stay => rw [<- hb.2, hst2]; omega
          | inmove _ _ | outmove _ _ | jump _ _ => rw [<- hb.2.2, hst2]; omega
          | drop _ _ =>
            have := congrArg List.length (hst2.symm.trans hb.2.2)
            simp only [List.length_cons] at this; omega
          | retrieve _ => cases hb.2 with | intro w hw => rw [hw, hst2]; simp
        | posTest _ | negTest _ => rw [hlbl] at hb; rw [<- hb.2.2, hst2]; omega
      have hpref : pref = [] := by
        cases pref with
        | nil => rfl
        | cons _ _ => rw [hp] at hlen; simp only [List.cons_append, List.length_cons, List.length_append] at hlen; omega
      subst hpref
      exact Exists.intro c1 (Exists.intro c2 (And.intro hp (And.intro hst2 (And.intro hst
        (And.intro (Or.inl rfl) (Or.inl rfl))))))
  | succ len' ih =>
    intro c1 c2 hrun hext1 hst2
    cases hrun with
    | @step _ _ cMid _ hst hm hrest =>
      by_cases hmidBase : cMid.stack = base
      . cases hext1 with | intro pref hp =>
        have hlen : c1.stack.length <= base.length + 1 := by
          cases hst with | intro ins hi =>
          have hb := hi.2.2.2
          cases hlbl : ins.lbl with
          | op o =>
            rw [hlbl] at hb
            cases o with
            | stay => rw [<- hb.2, hmidBase]; omega
            | inmove _ _ | outmove _ _ | jump _ _ => rw [<- hb.2.2, hmidBase]; omega
            | drop _ _ =>
              have := congrArg List.length (hmidBase.symm.trans hb.2.2)
              simp only [List.length_cons] at this; omega
            | retrieve _ => cases hb.2 with | intro w hw => rw [hw, hmidBase]; simp
          | posTest _ | negTest _ => rw [hlbl] at hb; rw [<- hb.2.2, hmidBase]; omega
        have hpref : pref = [] := by
          cases pref with
          | nil => rfl
          | cons _ _ =>
            rw [hp] at hlen
            simp only [List.cons_append, List.length_cons, List.length_append] at hlen; omega
        subst hpref
        exact Exists.intro c1 (Exists.intro cMid (And.intro hp (And.intro hmidBase (And.intro hst
          (And.intro (Or.inl rfl) (Or.inr (Exists.intro len' (And.intro (Nat.lt_succ_self len') hrest))))))))
      . have hextMid : Exists fun pref => cMid.stack = pref ++ (top :: base) := by
          cases hext1 with | intro p1 hp1 =>
          cases hst with | intro ins hi =>
          have hb := hi.2.2.2
          cases hlbl : ins.lbl with
          | op o =>
            rw [hlbl] at hb
            cases o with
            | stay => exact Exists.intro p1 (by rw [hb.2, hp1])
            | inmove _ _ | outmove _ _ | jump _ _ => exact Exists.intro p1 (by rw [hb.2.2, hp1])
            | drop i x => exact Exists.intro (Prod.mk x (c1.heads i) :: p1) (by rw [hb.2.2, hp1]; rfl)
            | retrieve _ =>
              cases hb.2 with | intro w hw =>
              cases p1 with
              | nil =>
                rw [List.nil_append] at hp1
                have heq := List.cons.inj (hw.symm.trans hp1)
                exact absurd heq.2 hmidBase
              | cons z zs =>
                rw [List.cons_append] at hp1
                have heq := List.cons.inj (hw.symm.trans hp1)
                exact Exists.intro zs heq.2
          | posTest _ | negTest _ => rw [hlbl] at hb; exact Exists.intro p1 (by rw [hb.2.2, hp1])
        cases ih cMid c2 hrest hextMid hst2 with | intro cRet h1 =>
        cases h1 with | intro cAfter h2 =>
        refine Exists.intro cRet (Exists.intro cAfter
          (And.intro h2.1 (And.intro h2.2.1 (And.intro h2.2.2.1 (And.intro ?_ ?_)))))
        . cases h2.2.2.2.1 with
          | inl heq =>
            subst heq
            exact Or.inr (Exists.intro 0 (And.intro (Nat.zero_lt_succ len') (GRunAbove.single hst)))
          | inr hex =>
            cases hex with | intro l1 hl1 =>
            exact Or.inr (Exists.intro (l1 + 1) (And.intro (Nat.succ_lt_succ hl1.1)
              (GRunAbove.step hst hextMid hl1.2)))
        . cases h2.2.2.2.2 with
          | inl heq => exact Or.inl heq
          | inr hex =>
            cases hex with | intro l2 hl2 =>
            exact Or.inr (Exists.intro l2 (And.intro (Nat.lt_succ_of_lt hl2.1) hl2.2))

/-- Simultaneous induction for `gLevelMatrix`: exact equivalence with balanced `GRunAbove`,
determinism (`GIsDetMatrix` when `M.IsDet`), and fragment preservation (`GIsNNFPosTC`, and
global `GIsDTC` when `M.IsDet`). -/
theorem gLevelMatrix_spec {numSyms k : Nat} (M : GNPWA numSyms k) :
    forall (rem d : Nat) (hd : d + rem = M.numPebbles),
      (forall p q, GIsNNFPosTC (gLevelMatrix M rem d hd p q)) /\
      (M.IsDet -> GIsDetMatrix (gLevelMatrix M rem d hd) /\
        forall p q, GIsDTC (gLevelMatrix M rem d hd p q)) /\
      (forall (g : LabeledGraph numSyms) (env : Fin d -> Fin g.numNodes)
        (p q : Fin (gStratify M).numStates) (a b : Fin k -> Fin g.numNodes),
        gStratDepth M.numStates M.numPebbles p = d ->
        (GMatrixPath g env (gLevelMatrix M rem d hd) p a q b <->
          Exists fun len =>
            GRunAbove (gStratify M) g (canonStack d (by change d <= M.numPebbles; omega) env) len
              (GConfig.mk p a (canonStack d (by change d <= M.numPebbles; omega) env))
              (GConfig.mk q b (canonStack d (by change d <= M.numPebbles; omega) env)))) := by
  intro rem; induction rem with
  | zero =>
    intro d hd
    have hle : d <= M.numPebbles := by omega
    have hnnf : forall p q, GIsNNFPosTC (gLevelMatrix M 0 d hd p q) := fun p q => by
      unfold gLevelMatrix gFlatLevelMatrix
      by_cases hpd : gStratDepth M.numStates M.numPebbles p = d
      . simp only [hpd, ite_true]
        exact (gDisjList_preserves (F := fun _ => True) _).2.2 fun f hf => by
          cases List.mem_map.mp hf with | intro ins hi => rw [<- hi.2]; exact (gLabelFormula_fragments d ins.lbl).2.2
      . simp only [hpd, ite_false]; trivial
    have hdetDtc : M.IsDet -> GIsDetMatrix (gLevelMatrix M 0 d hd) /\
        forall p q, GIsDTC (gLevelMatrix M 0 d hd p q) := fun hdet => by
      refine And.intro ?_ (fun p q => ?_)
      . intro g env p q1 q2 a b1 b2 h1 h2
        have e1 := (evalGFormula_gFlatLevelMatrix M hle g env p q1 a b1).mp h1
        have e2 := (evalGFormula_gFlatLevelMatrix M hle g env p q2 a b2).mp h2
        cases e1.2 with | intro i1 hi1 => cases e2.2 with | intro i2 hi2 =>
        have hst1 : GStep (gStratify M) g _ _ := Exists.intro i1 (And.intro hi1.1 hi1.2.2.2.2)
        have hst2 : GStep (gStratify M) g _ _ := Exists.intro i2 (And.intro hi2.1 hi2.2.2.2.2)
        have heq := gStep_deterministic (gStratify_isDet hdet) g hst1 hst2
        exact And.intro (congrArg GConfig.state heq) (congrArg GConfig.heads heq)
      . unfold gLevelMatrix gFlatLevelMatrix
        by_cases hpd : gStratDepth M.numStates M.numPebbles p = d
        . simp only [hpd, ite_true]
          exact (gDisjList_preserves (F := fun _ => True) _).1 fun f hf => by
            cases List.mem_map.mp hf with | intro ins hi => rw [<- hi.2]; exact (gLabelFormula_fragments d ins.lbl).2.1
        . simp only [hpd, ite_false]; trivial
    refine And.intro hnnf (And.intro hdetDtc fun g env p q a b hpd => ?_)
    constructor
    . intro hpath
      induction hpath with
      | single hs =>
        have hev := (evalGFormula_gFlatLevelMatrix M hle g env _ _ _ _).mp hs
        cases hev.2 with | intro ins hi =>
        exact Exists.intro 0 (GRunAbove.single (Exists.intro ins (And.intro hi.1 hi.2.2.2.2)))
      | step _ hs _ ih =>
        have hev := (evalGFormula_gFlatLevelMatrix M hle g env _ _ _ _).mp hs
        cases hev.2 with | intro ins hi =>
        have hst : GStep (gStratify M) g _ _ := Exists.intro ins (And.intro hi.1 hi.2.2.2.2)
        have hdR : gStratDepth M.numStates M.numPebbles ins.dst = d := by
          have hp := gStratify_instr_props M ins hi.1
          rw [hi.2.1] at hp
          cases hlbl : ins.lbl with
          | op o =>
            cases o with
            | drop _ _ | retrieve _ => rw [hlbl] at hi; exact False.elim hi.2.2.2.1
            | stay | inmove _ _ | outmove _ _ | jump _ _ => rw [hlbl] at hp; exact hp.trans hev.1
          | posTest _ | negTest _ => rw [hlbl] at hp; exact hp.trans hev.1
        rw [hi.2.2.1] at hdR
        cases ih hdR with | intro len hrun =>
        exact Exists.intro (len + 1) (GRunAbove.step hst (Exists.intro [] rfl) hrun)
    . intro hrun
      cases hrun with | intro len hr =>
      induction len generalizing p a with
      | zero =>
        cases hr with
        | single hst =>
          cases hst with | intro ins hi =>
          have hprops := gStratify_instr_props M ins hi.1
          have hflat : isFlatLabel ins.lbl := by
            cases hlbl : ins.lbl with
            | op o =>
              cases o with
              | drop _ x =>
                rw [hlbl] at hprops; rw [<- hi.2.1] at hprops
                have hx : x.val < M.numPebbles := x.isLt
                have h1 : gStratDepth M.numStates M.numPebbles p = x.val := hprops.1
                omega
              | retrieve _ =>
                have hb := hi.2.2.2; rw [hlbl] at hb
                cases hb.2 with | intro w hw =>
                have hlen : (canonStack d hle env).length = (canonStack d hle env).length + 1 := by
                  have := congrArg List.length hw; simp only [List.length_cons] at this; exact this
                omega
              | stay | inmove _ _ | outmove _ _ | jump _ _ => trivial
            | posTest _ | negTest _ => trivial
          apply GMatrixPathBounded.single
          exact (evalGFormula_gFlatLevelMatrix M hle g env p q a b).mpr
            (And.intro hpd (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
              (And.intro hi.2.2.1.symm (And.intro hflat hi.2))))))
      | succ len' ihL =>
        cases hr with
        | @step _ _ cMid _ hst hm hrest =>
          cases cMid with | mk sMid hMid stMid =>
          cases hst with | intro ins hi =>
          have hprops := gStratify_instr_props M ins hi.1
          have hflat : isFlatLabel ins.lbl /\ stMid = canonStack d hle env := by
            have hb := hi.2.2.2
            cases hlbl : ins.lbl with
            | op o =>
              rw [hlbl] at hb hprops
              cases o with
              | drop _ x =>
                rw [<- hi.2.1] at hprops
                have hx : x.val < M.numPebbles := x.isLt
                have h1 : gStratDepth M.numStates M.numPebbles p = x.val := hprops.1
                omega
              | retrieve _ =>
                cases hb.2 with | intro w hw =>
                cases hm with | intro pref hp =>
                have hlen := congrArg List.length (hw.trans (congrArg (fun x => Prod.mk _ w :: x) hp))
                simp only [List.length_cons, List.length_append] at hlen; omega
              | stay => exact And.intro trivial hb.2
              | inmove _ _ | outmove _ _ | jump _ _ => exact And.intro trivial hb.2.2
            | posTest _ | negTest _ => rw [hlbl] at hb; exact And.intro trivial hb.2.2
          have hstEq := hflat.2; subst hstEq
          have hdMid : gStratDepth M.numStates M.numPebbles sMid = d := by
            rw [<- hi.2.1, <- hi.2.2.1] at hprops
            cases hlbl : ins.lbl with
            | op o =>
              cases o with
              | drop _ _ | retrieve _ => rw [hlbl] at hflat; exact False.elim hflat.1
              | stay | inmove _ _ | outmove _ _ | jump _ _ => rw [hlbl] at hprops; exact hprops.trans hpd
            | posTest _ | negTest _ => rw [hlbl] at hprops; exact hprops.trans hpd
          have h1 : evalGFormula g (gLevelMatrix M 0 d hd p sMid) (append2k env a hMid) :=
            (evalGFormula_gFlatLevelMatrix M hle g env p sMid a hMid).mpr
              (And.intro hpd (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
                (And.intro hi.2.2.1.symm (And.intro hflat.1 hi.2))))))
          exact GMatrixPathBounded.step sMid.isLt h1 (ihL sMid hMid hdMid hrest)
  | succ rem' ih =>
    intro d hd
    have hle : d <= (gStratify M).numPebbles := by change d <= M.numPebbles; omega
    have hle1 : d + 1 <= (gStratify M).numPebbles := by change d + 1 <= M.numPebbles; omega
    have hNext := ih (d + 1) (by omega)
    let nextMat := gLevelMatrix M rem' (d + 1) (by omega)
    let nextCl := gCompClosure nextMat
    have hNextClNNF : forall r s, GIsNNFPosTC (nextCl r s) :=
      fun r s => (gLemma5_1_part2_posTC hNext.1 r s).1
    have hnnf : forall p q, GIsNNFPosTC (gLevelMatrix M (rem' + 1) d hd p q) := fun p q => by
      refine And.intro ?_ ?_
      . unfold gFlatLevelMatrix
        by_cases hpd : gStratDepth M.numStates M.numPebbles p = d
        . simp only [hpd, ite_true]
          exact (gDisjList_preserves (F := fun _ => True) _).2.2 fun f hf => by
            cases List.mem_map.mp hf with | intro ins hi => rw [<- hi.2]; exact (gLabelFormula_fragments d ins.lbl).2.2
        . simp only [hpd, ite_false]; trivial
      . unfold gMacroLevelMatrix
        exact (gDisjList_preserves (F := fun _ => True) _).2.2 fun f hf => by
          cases List.mem_flatMap.mp hf with | intro insD hD =>
          by_cases hsrc : insD.src = p
          . simp only [hsrc, ite_true] at hD
            cases hlblD : insD.lbl with
            | op oD =>
              rw [hlblD] at hD
              cases oD with
              | drop i x =>
                by_cases hxd : x.val = d
                . simp only [hxd, ite_true] at hD
                  cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
                  by_cases hdst : insR.dst = q
                  . simp only [hdst, ite_true] at hR
                    cases hlblR : insR.lbl with
                    | op oR =>
                      rw [hlblR] at hR
                      cases oR with
                      | retrieve y =>
                        by_cases hyd : y.val = d
                        . simp only [hyd, ite_true, List.mem_singleton] at hR
                          rw [hR.2]; exact gIsNNFPosTC_gRenameVars _ _ (hNextClNNF insD.dst insR.src)
                        . simp only [hyd, ite_false] at hR; cases hR.2
                      | stay | inmove _ _ | outmove _ _ | drop _ _ | jump _ _ => cases hR.2
                    | posTest _ | negTest _ => rw [hlblR] at hR; cases hR.2
                  . simp only [hdst, ite_false] at hR; cases hR.2
                . simp only [hxd, ite_false] at hD; cases hD.2
              | stay | inmove _ _ | outmove _ _ | retrieve _ | jump _ _ => cases hD.2
            | posTest _ | negTest _ => rw [hlblD] at hD; cases hD.2
          . simp only [hsrc, ite_false] at hD; cases hD.2
    have hdetDtc : M.IsDet -> GIsDetMatrix (gLevelMatrix M (rem' + 1) d hd) /\
        forall p q, GIsDTC (gLevelMatrix M (rem' + 1) d hd p q) := fun hdet => by
      have hNextDet := (hNext.2.1 hdet).1
      have hNextDTC := (hNext.2.1 hdet).2
      have hClDet := gLemma5_1_part1_semiDet hNextDet
      have hClDTC : forall r s, GIsDTC (nextCl r s) :=
        fun r s => (gLemma5_1_part3_posDTC hNextDet hNextDTC hNext.1 r s).1.1
      have hRetFinal : forall (insR : GPebInstr numSyms k (gStratify M).numStates (gStratify M).numPebbles)
          (y : Fin (gStratify M).numPebbles),
          Membership.mem (gStratify M).instrs insR -> insR.lbl = .op (.retrieve y) ->
          GIsFinalState nextMat insR.src := by
        intro insR y hmR hlblR g0 env0 a0 b0 r0 hev
        have hstepEx : Exists fun ins' =>
            Membership.mem (gStratify M).instrs ins' /\ ins'.src = insR.src /\ Not (ins' = insR) := by
          cases rem' with
          | zero =>
            have ef := (evalGFormula_gFlatLevelMatrix M hle1 g0 env0 insR.src r0 a0 b0).mp hev
            cases ef.2 with | intro ins' hi' =>
            refine Exists.intro ins' (And.intro hi'.1 (And.intro hi'.2.1 fun hEq => ?_))
            rw [hEq, hlblR] at hi'; exact hi'.2.2.2.1
          | succ rem'' =>
            cases hev with
            | inl hf =>
              have ef := (evalGFormula_gFlatLevelMatrix M hle1 g0 env0 insR.src r0 a0 b0).mp hf
              cases ef.2 with | intro ins' hi' =>
              refine Exists.intro ins' (And.intro hi'.1 (And.intro hi'.2.1 fun hEq => ?_))
              rw [hEq, hlblR] at hi'; exact hi'.2.2.2.1
            | inr hm =>
              have em := (evalGFormula_gMacroLevelMatrix M _ g0 env0 insR.src r0 a0 b0).mp hm
              cases em with | intro insD h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
              cases h3 with | intro _ h4 => cases h4 with | intro _ h5 =>
              refine Exists.intro insD (And.intro h5.1 (And.intro h5.2.1 fun hEq => ?_))
              rw [hEq, hlblR] at h5; cases h5.2.2.1
        cases hstepEx with | intro ins' hi' =>
        have hcomp := gStratify_isDet hdet ins' insR hi'.1 hmR hi'.2.1 hi'.2.2
        rw [hlblR] at hcomp
        cases hlbl' : ins'.lbl <;> (rw [hlbl'] at hcomp; exact False.elim hcomp)
      refine And.intro ?_ (fun p q => ?_)
      . intro g env p q1 q2 a b1 b2 h1 h2
        cases h1 with
        | inl hf1 =>
          have ef1 := (evalGFormula_gFlatLevelMatrix M hle g env p q1 a b1).mp hf1
          cases ef1.2 with | intro i1 hi1 =>
          cases h2 with
          | inl hf2 =>
            have ef2 := (evalGFormula_gFlatLevelMatrix M hle g env p q2 a b2).mp hf2
            cases ef2.2 with | intro i2 hi2 =>
            have heq := gStep_deterministic (gStratify_isDet hdet) g
              (Exists.intro i1 (And.intro hi1.1 hi1.2.2.2.2))
              (Exists.intro i2 (And.intro hi2.1 hi2.2.2.2.2))
            exact And.intro (congrArg GConfig.state heq) (congrArg GConfig.heads heq)
          | inr hm2 =>
            have em2 := (evalGFormula_gMacroLevelMatrix M nextCl g env p q2 a b2).mp hm2
            cases em2 with | intro insD hD1 => cases hD1 with | intro _ hD2 => cases hD2 with | intro _ hD3 =>
            cases hD3 with | intro _ hD4 => cases hD4 with | intro _ hD5 =>
            have hne : Not (i1 = insD) := fun hEq => by
              rw [hEq, hD5.2.2.1] at hi1; exact hi1.2.2.2.1
            have hcomp := gStratify_isDet hdet i1 insD hi1.1 hD5.1 (hi1.2.1.trans hD5.2.1.symm) hne
            rw [hD5.2.2.1] at hcomp
            cases hlbl1 : i1.lbl <;> (rw [hlbl1] at hcomp; exact False.elim hcomp)
        | inr hm1 =>
          have em1 := (evalGFormula_gMacroLevelMatrix M nextCl g env p q1 a b1).mp hm1
          cases em1 with | intro insD1 hD1 => cases hD1 with | intro i1 hD2 => cases hD2 with | intro x1 hD3 =>
          cases hD3 with | intro insR1 hD4 => cases hD4 with | intro y1 hD5 =>
          cases h2 with
          | inl hf2 =>
            have ef2 := (evalGFormula_gFlatLevelMatrix M hle g env p q2 a b2).mp hf2
            cases ef2.2 with | intro i2 hi2 =>
            have hne : Not (i2 = insD1) := fun hEq => by
              rw [hEq, hD5.2.2.1] at hi2; exact hi2.2.2.2.1
            have hcomp := gStratify_isDet hdet i2 insD1 hi2.1 hD5.1 (hi2.2.1.trans hD5.2.1.symm) hne
            rw [hD5.2.2.1] at hcomp
            cases hlbl2 : i2.lbl <;> (rw [hlbl2] at hcomp; exact False.elim hcomp)
          | inr hm2 =>
            have em2 := (evalGFormula_gMacroLevelMatrix M nextCl g env p q2 a b2).mp hm2
            cases em2 with | intro insD2 hE1 => cases hE1 with | intro i2 hE2 => cases hE2 with | intro x2 hE3 =>
            cases hE3 with | intro insR2 hE4 => cases hE4 with | intro y2 hE5 =>
            have hDEq : insD1 = insD2 := Classical.byContradiction fun hne => by
              have hcomp := gStratify_isDet hdet insD1 insD2 hD5.1 hE5.1
                (hD5.2.1.trans hE5.2.1.symm) hne
              rw [hD5.2.2.1, hE5.2.2.1] at hcomp; exact hcomp
            subst hDEq
            have hiEq : i1 = i2 := by
              have h0 := hD5.2.2.1.symm.trans hE5.2.2.1
              exact (GPebOp.drop.inj (GPebLabel.op.inj h0)).1
            subst hiEq
            have hf1 := hRetFinal insR1 y1 hD5.2.2.2.2.1 hD5.2.2.2.2.2.2.1
            have hf2 := hRetFinal insR2 y2 hE5.2.2.2.2.1 hE5.2.2.2.2.2.2.1
            have hsemi := hClDet g (snocEnv env (a i1)) insD1.dst insR1.src insR2.src a b1 b2
              hf1 hf2 hD5.2.2.2.2.2.2.2.2 hE5.2.2.2.2.2.2.2.2
            have hREq : insR1 = insR2 := Classical.byContradiction fun hne => by
              have hcomp := gStratify_isDet hdet insR1 insR2 hD5.2.2.2.2.1 hE5.2.2.2.2.1 hsemi.1 hne
              rw [hD5.2.2.2.2.2.2.1, hE5.2.2.2.2.2.2.1] at hcomp; exact hcomp
            subst hREq
            exact And.intro (hD5.2.2.2.2.2.1.symm.trans hE5.2.2.2.2.2.1) hsemi.2
      . refine And.intro ?_ ?_
        . unfold gFlatLevelMatrix
          by_cases hpd : gStratDepth M.numStates M.numPebbles p = d
          . simp only [hpd, ite_true]
            exact (gDisjList_preserves (F := fun _ => True) _).1 fun f hf => by
              cases List.mem_map.mp hf with | intro ins hi =>
              rw [<- hi.2]; exact (gLabelFormula_fragments d ins.lbl).2.1
          . simp only [hpd, ite_false]; trivial
        . unfold gMacroLevelMatrix
          exact (gDisjList_preserves (F := fun _ => True) _).1 fun f hf => by
            cases List.mem_flatMap.mp hf with | intro insD hD =>
            by_cases hsrc : insD.src = p
            . simp only [hsrc, ite_true] at hD
              cases hlblD : insD.lbl with
              | op oD =>
                rw [hlblD] at hD
                cases oD with
                | drop i x =>
                  by_cases hxd : x.val = d
                  . simp only [hxd, ite_true] at hD
                    cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
                    by_cases hdst : insR.dst = q
                    . simp only [hdst, ite_true] at hR
                      cases hlblR : insR.lbl with
                      | op oR =>
                        rw [hlblR] at hR
                        cases oR with
                        | retrieve y =>
                          by_cases hyd : y.val = d
                          . simp only [hyd, ite_true, List.mem_singleton] at hR
                            rw [hR.2]; exact gIsDTCOn_gRenameVars _ _ (hClDTC insD.dst insR.src)
                          . simp only [hyd, ite_false] at hR; cases hR.2
                        | stay | inmove _ _ | outmove _ _ | drop _ _ | jump _ _ => cases hR.2
                      | posTest _ | negTest _ => rw [hlblR] at hR; cases hR.2
                    . simp only [hdst, ite_false] at hR; cases hR.2
                  . simp only [hxd, ite_false] at hD; cases hD.2
                | stay | inmove _ _ | outmove _ _ | retrieve _ | jump _ _ => cases hD.2
              | posTest _ | negTest _ => rw [hlblD] at hD; cases hD.2
            . simp only [hsrc, ite_false] at hD; cases hD.2
    refine And.intro hnnf (And.intro hdetDtc fun g env p q a b hpd => ?_)
    have hSingleToRun : forall (p0 q0 : Fin (gStratify M).numStates) (a0 b0 : Fin k -> Fin g.numNodes),
        evalGFormula g (gLevelMatrix M (rem' + 1) d hd p0 q0) (append2k env a0 b0) ->
        gStratDepth M.numStates M.numPebbles q0 = d /\
        Exists fun len =>
          GRunAbove (gStratify M) g (canonStack d hle env) len
            (GConfig.mk p0 a0 (canonStack d hle env))
            (GConfig.mk q0 b0 (canonStack d hle env)) := by
      intro p0 q0 a0 b0 hs
      cases hs with
      | inl hf =>
        have ef := (evalGFormula_gFlatLevelMatrix M hle g env p0 q0 a0 b0).mp hf
        cases ef.2 with | intro ins hi =>
        have hprops := gStratify_instr_props M ins hi.1
        rw [hi.2.1, hi.2.2.1] at hprops
        have hqd : gStratDepth M.numStates M.numPebbles q0 = d := by
          cases hlbl : ins.lbl with
          | op o =>
            cases o with
            | drop _ _ | retrieve _ => rw [hlbl] at hi; exact False.elim hi.2.2.2.1
            | stay | inmove _ _ | outmove _ _ | jump _ _ => rw [hlbl] at hprops; exact hprops.trans ef.1
          | posTest _ | negTest _ => rw [hlbl] at hprops; exact hprops.trans ef.1
        exact And.intro hqd (Exists.intro 0 (GRunAbove.single (Exists.intro ins (And.intro hi.1 hi.2.2.2.2))))
      | inr hm =>
        have em := (evalGFormula_gMacroLevelMatrix M nextCl g env p0 q0 a0 b0).mp hm
        cases em with | intro insD h1 => cases h1 with | intro i h2 => cases h2 with | intro x h3 =>
        cases h3 with | intro insR h4 => cases h4 with | intro y h5 =>
        have hxEq : x = Fin.mk d hle1 := Fin.ext h5.2.2.2.1
        have hyEq : y = Fin.mk d hle1 := Fin.ext h5.2.2.2.2.2.2.2.1
        subst hxEq; subst hyEq
        have hpD := gStratify_instr_props M insD h5.1
        rw [h5.2.2.1] at hpD
        have hpR := gStratify_instr_props M insR h5.2.2.2.2.1
        rw [h5.2.2.2.2.2.2.1] at hpR
        have hqd : gStratDepth M.numStates M.numPebbles q0 = d := by rw [<- h5.2.2.2.2.2.1]; exact hpR.2.1
        have hpathNext := (evalGFormula_gCompClosure g nextMat insD.dst insR.src (snocEnv env (a0 i)) a0 b0).mp
          h5.2.2.2.2.2.2.2.2
        have hinner := (hNext.2.2 g (snocEnv env (a0 i)) insD.dst insR.src a0 b0 hpD.2.1).mp hpathNext
        cases hinner with | intro lenIn hrunIn =>
        rw [canonStack_snoc hle1 env (a0 i)] at hrunIn
        have hnotIn : Not (Membership.mem ((canonStack d hle env).map Prod.fst) (Fin.mk d hle1)) := fun hmem => by
          cases List.mem_map.mp hmem with | intro pr hpr =>
          cases (mem_canonStack_iff d hle env pr.1 pr.2).mp hpr.1 with | intro hlt _ =>
          rw [hpr.2] at hlt; exact Nat.lt_irrefl d hlt
        have hstepD : GStep (gStratify M) g
            (GConfig.mk p0 a0 (canonStack d hle env))
            (GConfig.mk insD.dst a0 (Prod.mk (Fin.mk d hle1) (a0 i) :: canonStack d hle env)) :=
          Exists.intro insD (And.intro h5.1 (And.intro h5.2.1.symm (And.intro rfl (by
            rw [h5.2.2.1]; exact And.intro hnotIn (And.intro rfl rfl)))))
        have hstepR : GStep (gStratify M) g
            (GConfig.mk insR.src b0 (Prod.mk (Fin.mk d hle1) (a0 i) :: canonStack d hle env))
            (GConfig.mk q0 b0 (canonStack d hle env)) :=
          Exists.intro insR (And.intro h5.2.2.2.2.1 (And.intro rfl (And.intro h5.2.2.2.2.2.1.symm (by
            rw [h5.2.2.2.2.2.2.1]; exact And.intro rfl (Exists.intro (a0 i) rfl)))))
        have hweak := gRunAbove_weaken_base hrunIn
        have hcomb := gRunAbove_trans hweak
          (Exists.intro [Prod.mk (Fin.mk d hle1) (a0 i)] rfl) (GRunAbove.single hstepR)
        exact And.intro hqd (Exists.intro _ (GRunAbove.step hstepD
          (Exists.intro [Prod.mk (Fin.mk d hle1) (a0 i)] rfl) hcomb))
    constructor
    . intro hpath
      induction hpath with
      | single hs => exact (hSingleToRun _ _ _ _ hs).2
      | step _ hs _ ih =>
        have h1 := hSingleToRun _ _ _ _ hs
        cases h1.2 with | intro l1 hr1 =>
        cases ih h1.1 with | intro l2 hr2 =>
        exact Exists.intro _ (gRunAbove_trans hr1 (Exists.intro [] rfl) hr2)
    . intro hrun
      cases hrun with | intro len hr =>
      have hStrong : forall (bound : Nat) (len0 : Nat) (p0 : Fin (gStratify M).numStates)
          (a0 : Fin k -> Fin g.numNodes),
          len0 <= bound -> gStratDepth M.numStates M.numPebbles p0 = d ->
          GRunAbove (gStratify M) g (canonStack d hle env) len0
            (GConfig.mk p0 a0 (canonStack d hle env))
            (GConfig.mk q b (canonStack d hle env)) ->
          GMatrixPath g env (gLevelMatrix M (rem' + 1) d hd) p0 a0 q b := by
        intro bound; induction bound with
        | zero =>
          intro len0 p0 a0 hlb hp0d hr0
          have hlen0 : len0 = 0 := by omega
          subst hlen0
          cases hr0 with
          | single hst =>
            cases hst with | intro ins hi =>
            have hflat : isFlatLabel ins.lbl := by
              have hb := hi.2.2.2
              cases hlbl : ins.lbl with
              | op o =>
                rw [hlbl] at hb
                cases o with
                | drop _ _ =>
                  have := congrArg List.length hb.2.2; simp only [List.length_cons] at this; omega
                | retrieve _ =>
                  cases hb.2 with | intro w hw =>
                  have := congrArg List.length hw; simp only [List.length_cons] at this; omega
                | stay | inmove _ _ | outmove _ _ | jump _ _ => trivial
              | posTest _ | negTest _ => trivial
            apply GMatrixPathBounded.single
            exact Or.inl ((evalGFormula_gFlatLevelMatrix M hle g env p0 q a0 b).mpr
              (And.intro hp0d (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
                (And.intro hi.2.2.1.symm (And.intro hflat hi.2)))))))
        | succ bnd ihB =>
          intro len0 p0 a0 hlb hp0d hr0
          cases len0 with
          | zero => exact ihB 0 p0 a0 (Nat.zero_le bnd) hp0d hr0
          | succ len1 =>
            cases hr0 with
            | @step _ _ cMid _ hst hm hrest =>
              cases cMid with | mk sMid hMid stMid =>
              cases hst with | intro ins hi =>
              have hprops := gStratify_instr_props M ins hi.1
              have hb := hi.2.2.2
              cases hlbl : ins.lbl with
              | op o =>
                rw [hlbl] at hb hprops
                cases o with
                | stay =>
                  have hstEq : stMid = canonStack d hle env := hb.2
                  subst hstEq
                  have hdMid : gStratDepth M.numStates M.numPebbles sMid = d := by
                    rw [<- hi.2.1, <- hi.2.2.1] at hprops; exact hprops.trans hp0d
                  have h1 : evalGFormula g (gLevelMatrix M (rem' + 1) d hd p0 sMid) (append2k env a0 hMid) :=
                    Or.inl ((evalGFormula_gFlatLevelMatrix M hle g env p0 sMid a0 hMid).mpr
                      (And.intro hp0d (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
                        (And.intro hi.2.2.1.symm (And.intro (by rw [hlbl]; trivial) hi.2)))))))
                  exact GMatrixPathBounded.step sMid.isLt h1 (ihB len1 sMid hMid (by omega) hdMid hrest)
                | inmove _ _ | outmove _ _ | jump _ _ =>
                  have hstEq : stMid = canonStack d hle env := hb.2.2
                  subst hstEq
                  have hdMid : gStratDepth M.numStates M.numPebbles sMid = d := by
                    rw [<- hi.2.1, <- hi.2.2.1] at hprops; exact hprops.trans hp0d
                  have h1 : evalGFormula g (gLevelMatrix M (rem' + 1) d hd p0 sMid) (append2k env a0 hMid) :=
                    Or.inl ((evalGFormula_gFlatLevelMatrix M hle g env p0 sMid a0 hMid).mpr
                      (And.intro hp0d (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
                        (And.intro hi.2.2.1.symm (And.intro (by rw [hlbl]; trivial) hi.2)))))))
                  exact GMatrixPathBounded.step sMid.isLt h1 (ihB len1 sMid hMid (by omega) hdMid hrest)
                | retrieve _ =>
                  cases hb.2 with | intro w hw =>
                  cases hm with | intro pref hp =>
                  have hlen := congrArg List.length (hw.trans (congrArg (fun x => Prod.mk _ w :: x) hp))
                  simp only [List.length_cons, List.length_append] at hlen; omega
                | drop i x =>
                  have hxd : x.val = d := by rw [<- hi.2.1] at hprops; exact hprops.1.symm.trans hp0d
                  have hxEq : x = Fin.mk d hle1 := Fin.ext hxd
                  subst hxEq
                  have hMidHead : hMid = a0 := hb.2.1
                  have hMidStack : stMid = Prod.mk (Fin.mk d hle1) (a0 i) :: canonStack d hle env := hb.2.2
                  rw [hMidHead, hMidStack] at hrest
                  cases gRunAbove_first_return (gStratify M) g (Prod.mk (Fin.mk d hle1) (a0 i))
                      (canonStack d hle env) len1 _ _ hrest (Exists.intro [] rfl) rfl with
                  | intro cRet h1 =>
                  cases h1 with | intro cAfter h2 =>
                  cases cRet with | mk sRet hRet stRet =>
                  cases cAfter with | mk sAfter hAfter stAfter =>
                  dsimp only at h2
                  have hstRet : stRet = Prod.mk (Fin.mk d hle1) (a0 i) :: canonStack d hle env := h2.1
                  have hstAft : stAfter = canonStack d hle env := h2.2.1
                  subst hstRet; subst hstAft
                  cases h2.2.2.1 with | intro insR hiR =>
                  have hpropsR := gStratify_instr_props M insR hiR.1
                  have hbR := hiR.2.2.2
                  have hIsRet : Exists fun y : Fin (gStratify M).numPebbles =>
                      insR.lbl = .op (.retrieve y) /\ y.val = d /\ hAfter = hRet := by
                    cases hlblR : insR.lbl with
                    | op oR =>
                      rw [hlblR] at hbR hpropsR; dsimp only at hbR
                      cases oR with
                      | stay =>
                        have := congrArg List.length hbR.2; simp only [List.length_cons] at this; omega
                      | inmove _ _ | outmove _ _ | jump _ _ =>
                        have := congrArg List.length hbR.2.2; simp only [List.length_cons] at this; omega
                      | drop _ _ =>
                        have := congrArg List.length hbR.2.2; simp only [List.length_cons] at this; omega
                      | retrieve y =>
                        cases hbR.2 with | intro w hw =>
                        have hy : y = Fin.mk d hle1 := (Prod.mk.inj (List.cons.inj hw).1).1.symm
                        exact Exists.intro y (And.intro rfl (And.intro (congrArg Fin.val hy) hbR.1))
                    | posTest _ | negTest _ =>
                      rw [hlblR] at hbR; dsimp only at hbR
                      have := congrArg List.length hbR.2.2; simp only [List.length_cons] at this; omega
                  cases hIsRet with | intro y hy =>
                  have hneMidRet : Not (sMid = sRet) := fun hEq => by
                    rw [<- hi.2.2.1] at hprops
                    rw [hy.1] at hpropsR
                    cases hprops.2.2 with | intro qD hqD => cases hqD with | intro siD hsiD =>
                    cases hpropsR.2.2 with | intro qR hqR => cases hqR with | intro siR hsiR =>
                    have hEq2 : gStratEnc M.numStates (allNodupLists M.numPebbles).length qD siD true =
                        gStratEnc M.numStates (allNodupLists M.numPebbles).length qR siR false :=
                      hsiD.symm.trans (hEq.trans (hiR.2.1.trans hsiR))
                    cases (gStratEnc_inj hEq2).2.2
                  have hInnerRun : Exists fun l1 =>
                      GRunAbove (gStratify M) g (canonStack (d + 1) hle1 (snocEnv env (a0 i))) l1
                        (GConfig.mk sMid a0 (canonStack (d + 1) hle1 (snocEnv env (a0 i))))
                        (GConfig.mk sRet hRet (canonStack (d + 1) hle1 (snocEnv env (a0 i)))) := by
                    cases h2.2.2.2.1 with
                    | inl heq => exact absurd (congrArg GConfig.state heq) hneMidRet
                    | inr hex =>
                      cases hex with | intro l1 hl1 =>
                      rw [canonStack_snoc (P := (gStratify M).numPebbles) hle1 env (a0 i)]
                      exact Exists.intro l1 hl1.2
                  have hdMid : gStratDepth M.numStates M.numPebbles sMid = d + 1 := by
                    rw [<- hi.2.2.1] at hprops; exact hprops.2.1
                  have hPathNext := (hNext.2.2 g (snocEnv env (a0 i)) sMid sRet a0 hRet hdMid).mpr hInnerRun
                  have hClEv := (evalGFormula_gCompClosure g nextMat sMid sRet (snocEnv env (a0 i)) a0 hRet).mpr
                    hPathNext
                  have hMacroEv : evalGFormula g (gLevelMatrix M (rem' + 1) d hd p0 sAfter)
                      (append2k env a0 hAfter) := by
                    right
                    rw [evalGFormula_gMacroLevelMatrix]
                    refine Exists.intro ins (Exists.intro i (Exists.intro (Fin.mk d hle1)
                      (Exists.intro insR (Exists.intro y (And.intro hi.1 (And.intro hi.2.1.symm
                        (And.intro hlbl (And.intro rfl (And.intro hiR.1 (And.intro hiR.2.2.1.symm
                          (And.intro hy.1 (And.intro hy.2.1 ?_))))))))))))
                    rw [<- hi.2.2.1, <- hiR.2.1, hy.2.2]; exact hClEv
                  cases h2.2.2.2.2 with
                  | inl heq =>
                    have hsEq := congrArg GConfig.state heq
                    have hhEq := congrArg GConfig.heads heq
                    dsimp only at hsEq hhEq
                    rw [hsEq, hhEq] at hMacroEv
                    exact GMatrixPathBounded.single hMacroEv
                  | inr hex =>
                    cases hex with | intro l2 hl2 =>
                    have hdAft : gStratDepth M.numStates M.numPebbles sAfter = d := by
                      rw [hy.1] at hpropsR; dsimp only at hpropsR
                      rw [<- hiR.2.2.1] at hpropsR; rw [hy.2.1] at hpropsR; exact hpropsR.2.1
                    exact GMatrixPathBounded.step sAfter.isLt hMacroEv
                      (ihB l2 sAfter hAfter (by omega) hdAft hl2.2)
              | posTest tst | negTest tst =>
                rw [hlbl] at hb hprops
                have hstEq : stMid = canonStack d hle env := hb.2.2
                subst hstEq
                have hdMid : gStratDepth M.numStates M.numPebbles sMid = d := by
                  rw [<- hi.2.1, <- hi.2.2.1] at hprops; exact hprops.trans hp0d
                have h1 : evalGFormula g (gLevelMatrix M (rem' + 1) d hd p0 sMid) (append2k env a0 hMid) :=
                  Or.inl ((evalGFormula_gFlatLevelMatrix M hle g env p0 sMid a0 hMid).mpr
                    (And.intro hp0d (Exists.intro ins (And.intro hi.1 (And.intro hi.2.1.symm
                      (And.intro hi.2.2.1.symm (And.intro (by rw [hlbl]; trivial) hi.2)))))))
                exact GMatrixPathBounded.step sMid.isLt h1 (ihB len1 sMid hMid (by omega) hdMid hrest)
      exact hStrong len len p a (Nat.le_refl len) hpd hr

/-- Pure-FO NNF formula in context `k` asserting instruction `ins` of `M` is disabled at empty stack. -/
def gInstrDisabledEmptyFormula {numSyms k Q P : Nat}
    (ins : GPebInstr numSyms k Q P) : GFormula numSyms k k :=
  match ins.lbl with
  | .op .stay => .ff
  | .op (.drop _ _) => .ff
  | .op (.retrieve _) => .tt
  | .op (.jump _ _) => .tt
  | .op (.inmove i s) =>
    .all (.neg (.edg s (Fin.mk k (Nat.lt_succ_self k)) (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))))
  | .op (.outmove i s) =>
    .all (.neg (.edg s (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) (Fin.mk k (Nat.lt_succ_self k))))
  | .posTest (.lab i s) => .neg (.lab s i)
  | .posTest (.inedge i s) =>
    .all (.neg (.edg s (Fin.mk k (Nat.lt_succ_self k)) (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))))
  | .posTest (.outedge i s) =>
    .all (.neg (.edg s (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) (Fin.mk k (Nat.lt_succ_self k))))
  | .posTest (.peb _ _) => .tt
  | .negTest (.lab i s) => .lab s i
  | .negTest (.inedge i s) =>
    .ex (.edg s (Fin.mk k (Nat.lt_succ_self k)) (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
  | .negTest (.outedge i s) =>
    .ex (.edg s (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) (Fin.mk k (Nat.lt_succ_self k)))
  | .negTest (.peb _ _) => .ff

/-- `gInstrDisabledEmptyFormula` is pure `GIsFO`, global `GIsDTC`, and `GIsNNFPosTC`. -/
theorem gInstrDisabledEmptyFormula_fragments {numSyms k Q P : Nat}
    (ins : GPebInstr numSyms k Q P) :
    GIsFO (gInstrDisabledEmptyFormula ins) /\ GIsDTC (gInstrDisabledEmptyFormula ins) /\
      GIsNNFPosTC (gInstrDisabledEmptyFormula ins) := by
  have h : GIsFO (gInstrDisabledEmptyFormula ins) /\ GIsNNFPosTC (gInstrDisabledEmptyFormula ins) := by
    cases hlbl : ins.lbl with
    | op o => cases o <;> simp [gInstrDisabledEmptyFormula, hlbl] <;> exact And.intro trivial trivial
    | posTest tst => cases tst <;> simp [gInstrDisabledEmptyFormula, hlbl] <;> exact And.intro trivial trivial
    | negTest tst => cases tst <;> simp [gInstrDisabledEmptyFormula, hlbl] <;> exact And.intro trivial trivial
  exact And.intro h.1 (And.intro (gIsFO_implies_isDTC h.1) h.2)

/-- Exact semantics of `gInstrDisabledEmptyFormula`: true iff `ins` cannot fire from `[ins.src, v, []]`. -/
theorem evalGFormula_gInstrDisabledEmptyFormula {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (ins : GPebInstr numSyms k M.numStates M.numPebbles)
    (v : Fin k -> Fin g.numNodes) :
    evalGFormula g (gInstrDisabledEmptyFormula ins) v <->
      forall c2 : GConfig M g, Not (GStepInstr M g ins (GConfig.mk ins.src v []) c2) := by
  have hsnocI : forall (i : Fin k) (w : Fin g.numNodes),
      snocEnv v w (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) = v i := fun i w => by
    unfold snocEnv; simp only [i.isLt, dite_true]
  have hsnocW : forall (w : Fin g.numNodes),
      snocEnv v w (Fin.mk k (Nat.lt_succ_self k)) = w := fun w => by
    unfold snocEnv; simp only [Nat.lt_irrefl, dite_false]
  unfold gInstrDisabledEmptyFormula
  cases hlbl : ins.lbl with
  | op o =>
    cases o with
    | stay =>
      simp only [evalGFormula, false_iff]
      intro h; exact h (GConfig.mk ins.dst v [])
        (And.intro rfl (And.intro rfl (by rw [hlbl]; exact And.intro rfl rfl)))
    | drop i x =>
      simp only [evalGFormula, false_iff]
      intro h
      exact h (GConfig.mk ins.dst v [Prod.mk x (v i)])
        (And.intro rfl (And.intro rfl (by rw [hlbl]; exact And.intro List.not_mem_nil (And.intro rfl rfl))))
    | retrieve x =>
      simp only [evalGFormula, true_iff]
      intro c2 h; have hb := h.2.2; rw [hlbl] at hb; cases hb.2 with | intro w hw => cases hw
    | jump i x =>
      simp only [evalGFormula, true_iff]
      intro c2 h; have hb := h.2.2; rw [hlbl] at hb; cases hb.1
    | inmove i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hall c2 h
        have hb := h.2.2; rw [hlbl] at hb
        have hed := (hasEdge_iff_inEdge g s (c2.heads i) (v i)).mpr hb.1
        exact hall (c2.heads i) hed
      . intro hno w hw
        have hin := (hasEdge_iff_inEdge g s w (v i)).mp hw
        exact hno (GConfig.mk ins.dst (gUpdateHead v i w) [])
          (And.intro rfl (And.intro rfl (by
            rw [hlbl]; exact And.intro (by dsimp only; rw [gUpdateHead_self]; exact hin)
              (And.intro (fun h hne => gUpdateHead_other v hne w) rfl))))
    | outmove i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hall c2 h; have hb := h.2.2; rw [hlbl] at hb; exact hall (c2.heads i) hb.1
      . intro hno w hw
        exact hno (GConfig.mk ins.dst (gUpdateHead v i w) [])
          (And.intro rfl (And.intro rfl (by
            rw [hlbl]; exact And.intro (by dsimp only; rw [gUpdateHead_self]; exact hw)
              (And.intro (fun h hne => gUpdateHead_other v hne w) rfl))))
  | posTest tst =>
    cases tst with
    | lab i s =>
      simp only [evalGFormula]
      constructor
      . intro hne c2 h; have hb := h.2.2; rw [hlbl] at hb; exact hne hb.1
      . intro hno heq
        exact hno (GConfig.mk ins.dst v [])
          (And.intro rfl (And.intro rfl (by rw [hlbl]; exact And.intro heq (And.intro rfl rfl))))
    | inedge i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hall c2 h
        have hb := h.2.2; rw [hlbl] at hb
        cases hopt : g.inEdge s (v i) with
        | none => have h1 := hb.1; dsimp only [gEvalTest] at h1; rw [hopt] at h1; cases h1
        | some w => exact hall w ((hasEdge_iff_inEdge g s w (v i)).mpr hopt)
      . intro hno w hw
        have hin := (hasEdge_iff_inEdge g s w (v i)).mp hw
        exact hno (GConfig.mk ins.dst v []) (And.intro rfl (And.intro rfl
          (by rw [hlbl]; exact And.intro (by dsimp only [gEvalTest]; rw [hin]; rfl) (And.intro rfl rfl))))
    | outedge i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hall c2 h
        have hb := h.2.2; rw [hlbl] at hb
        cases hopt : g.outEdge s (v i) with
        | none => have h1 := hb.1; dsimp only [gEvalTest] at h1; rw [hopt] at h1; cases h1
        | some w => exact hall w hopt
      . intro hno w hw
        exact hno (GConfig.mk ins.dst v []) (And.intro rfl (And.intro rfl
          (by rw [hlbl]; exact And.intro (by dsimp only [gEvalTest]; rw [hw]; rfl) (And.intro rfl rfl))))
    | peb i x =>
      simp only [evalGFormula, true_iff]
      intro c2 h; have hb := h.2.2; rw [hlbl] at hb; cases hb.1
  | negTest tst =>
    cases tst with
    | lab i s =>
      simp only [evalGFormula]
      constructor
      . intro heq c2 h; have hb := h.2.2; rw [hlbl] at hb; exact hb.1 heq
      . intro hno
        exact Classical.byContradiction fun hne =>
          hno (GConfig.mk ins.dst v [])
            (And.intro rfl (And.intro rfl (by rw [hlbl]; exact And.intro hne (And.intro rfl rfl))))
    | inedge i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hex c2 h; cases hex with | intro w hw =>
        have hb := h.2.2; rw [hlbl] at hb
        exact hb.1 (by dsimp only [gEvalTest]; rw [(hasEdge_iff_inEdge g s w (v i)).mp hw]; rfl)
      . intro hno
        cases hopt : g.inEdge s (v i) with
        | some w => exact Exists.intro w ((hasEdge_iff_inEdge g s w (v i)).mpr hopt)
        | none =>
          exact False.elim (hno (GConfig.mk ins.dst v [])
            (And.intro rfl (And.intro rfl (by
              rw [hlbl]; exact And.intro (by dsimp only [gEvalTest]; rw [hopt]; simp) (And.intro rfl rfl)))))
    | outedge i s =>
      simp only [evalGFormula, hsnocI, hsnocW]
      constructor
      . intro hex c2 h; cases hex with | intro w hw =>
        have hb := h.2.2; rw [hlbl] at hb
        exact hb.1 (by dsimp only [gEvalTest]; rw [hw]; rfl)
      . intro hno
        cases hopt : g.outEdge s (v i) with
        | some w => exact Exists.intro w hopt
        | none =>
          exact False.elim (hno (GConfig.mk ins.dst v [])
            (And.intro rfl (And.intro rfl (by
              rw [hlbl]; exact And.intro (by dsimp only [gEvalTest]; rw [hopt]; simp) (And.intro rfl rfl)))))
    | peb i x =>
      simp only [evalGFormula, false_iff]
      intro hno
      exact hno (GConfig.mk ins.dst v [])
        (And.intro rfl (And.intro rfl (by rw [hlbl]; exact And.intro List.not_mem_nil (And.intro rfl rfl))))

/-- Pure-FO NNF formula asserting `[q, v, []]` is halting in `M`. -/
def gHaltingEmptyFormula {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates) :
    GFormula numSyms k k :=
  gConjList ((M.instrs.filter fun ins => decide (ins.src = q)).map gInstrDisabledEmptyFormula)

/-- `gHaltingEmptyFormula` is pure `GIsFO`, global `GIsDTC`, and `GIsNNFPosTC`. -/
theorem gHaltingEmptyFormula_fragments {numSyms k : Nat} (M : GNPWA numSyms k) (q : Fin M.numStates) :
    GIsDTC (gHaltingEmptyFormula M q) /\ GIsNNFPosTC (gHaltingEmptyFormula M q) := by
  unfold gHaltingEmptyFormula
  refine And.intro ?_ ?_
  . exact (gConjList_preserves (F := fun _ => True) _).1 fun f hf => by
      cases List.mem_map.mp hf with | intro ins hi => rw [<- hi.2]; exact (gInstrDisabledEmptyFormula_fragments ins).2.1
  . exact (gConjList_preserves (F := fun _ => True) _).2.2 fun f hf => by
      cases List.mem_map.mp hf with | intro ins hi => rw [<- hi.2]; exact (gInstrDisabledEmptyFormula_fragments ins).2.2

/-- Exact semantics of `gHaltingEmptyFormula`. -/
theorem evalGFormula_gHaltingEmptyFormula {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (q : Fin M.numStates) (v : Fin k -> Fin g.numNodes) :
    evalGFormula g (gHaltingEmptyFormula M q) v <-> GIsHalting M g (GConfig.mk q v []) := by
  unfold gHaltingEmptyFormula GIsHalting GStep
  rw [evalGFormula_gConjList]
  constructor
  . intro hall c2 hst
    cases hst with | intro ins hi =>
    have hsrc : ins.src = q := hi.2.1.symm
    have hflt : Membership.mem (M.instrs.filter fun x => decide (x.src = q)) ins :=
      List.mem_filter.mpr (And.intro hi.1 (by simp [hsrc]))
    have hf := hall (gInstrDisabledEmptyFormula ins)
      (List.mem_map.mpr (Exists.intro ins (And.intro hflt rfl)))
    have hdis := (evalGFormula_gInstrDisabledEmptyFormula M g ins v).mp hf c2
    rw [<- hsrc] at hi
    exact hdis hi.2
  . intro hh f hf
    cases List.mem_map.mp hf with | intro ins hi =>
    have hflt := List.mem_filter.mp hi.1
    have hsrc : ins.src = q := by have := hflt.2; simp only [decide_eq_true_eq] at this; exact this
    rw [<- hi.2]
    refine (evalGFormula_gInstrDisabledEmptyFormula M g ins v).mpr fun c2 hst => ?_
    rw [hsrc] at hst
    exact hh c2 (Exists.intro ins (And.intro hflt.1 hst))

/-- Lemma 7.1 core formula (context `1`, variable `0` is starting node `x`): defines `GAcceptsFrom M g x`
in `GIsNNFPosTC`, and in global `GIsPosDTC` whenever `M.IsDet`. -/
def gAcceptsFromFormula {numSyms k : Nat} (M : GNPWA numSyms k) : GFormula numSyms k 1 :=
  let si0 := idxOfStack M.numPebbles [] List.nodup_nil
  let p0 := gStratEnc M.numStates (allNodupLists M.numPebbles).length M.init si0 false
  let cl0 := gCompClosure (gLevelMatrix M M.numPebbles 0 (Nat.zero_add M.numPebbles))
  let mapCl : Fin (0 + 2 * k) -> Fin (1 + k) := fun r =>
    if r.val < k then Fin.mk 0 (by omega)
    else Fin.mk (1 + (r.val - k)) (by have := r.isLt; omega)
  let mapHalt : Fin k -> Fin (1 + k) := fun i => Fin.mk (1 + i.val) (by have := i.isLt; omega)
  let eqConst : GFormula numSyms k (1 + k) :=
    gConjList ((List.finRange k).map fun i =>
      .eq (Fin.mk (1 + i.val) (by have := i.isLt; omega)) (Fin.mk 0 (by omega)))
  let emptySis := (List.finRange (allNodupLists M.numPebbles).length).filter fun si =>
    (stackOfIdx M.numPebbles si).isEmpty
  gExMany k
    (gDisjList (((List.finRange M.numStates).filter fun q => M.acc q).flatMap fun q =>
      emptySis.map fun si =>
        let qEnc := gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false
        let reachF := gRenameVars mapCl (cl0 p0 qEnc)
        let reachOrEq := if q = M.init then .disj eqConst reachF else reachF
        .conj reachOrEq (gRenameVars mapHalt (gHaltingEmptyFormula M q))))

/-- Lemma 7.1 (accepts-from form): exact formula translation for any `k`-head GWA (including jumps). -/
theorem lemma7_1_acceptsFrom_formula {numSyms k : Nat} (M : GNPWA numSyms k) :
    GIsNNFPosTC (gAcceptsFromFormula M) /\
    GIsPosTC true (gAcceptsFromFormula M) /\
    (M.IsDet -> GIsPosDTC (gAcceptsFromFormula M)) /\
    forall (g : LabeledGraph numSyms) (u : Fin g.numNodes),
      evalGFormula g (gAcceptsFromFormula M) (fun _ => u) <-> GAcceptsFrom M g u := by
  let si0 := idxOfStack M.numPebbles [] List.nodup_nil
  let p0 := gStratEnc M.numStates (allNodupLists M.numPebbles).length M.init si0 false
  let mat0 := gLevelMatrix M M.numPebbles 0 (Nat.zero_add M.numPebbles)
  let cl0 := gCompClosure mat0
  let hSpec := gLevelMatrix_spec M M.numPebbles 0 (Nat.zero_add M.numPebbles)
  have hnnfCl : forall r s, GIsNNFPosTC (cl0 r s) := fun r s => (gLemma5_1_part2_posTC hSpec.1 r s).1
  have heqConstFrag : GIsDTC (gConjList ((List.finRange k).map fun i : Fin k =>
      GFormula.eq (numSyms := numSyms) (k := k) (n := 1 + k)
        (Fin.mk (1 + i.val) (by have := i.isLt; omega)) (Fin.mk 0 (by omega)))) /\
      GIsNNFPosTC (gConjList ((List.finRange k).map fun i : Fin k =>
      GFormula.eq (numSyms := numSyms) (k := k) (n := 1 + k)
        (Fin.mk (1 + i.val) (by have := i.isLt; omega)) (Fin.mk 0 (by omega)))) := by
    refine And.intro ((gConjList_preserves (F := fun _ => True) _).1 fun f hf => ?_)
      ((gConjList_preserves (F := fun _ => True) _).2.2 fun f hf => ?_)
    . cases List.mem_map.mp hf with | intro _ hi => rw [<- hi.2]; trivial
    . cases List.mem_map.mp hf with | intro _ hi => rw [<- hi.2]; trivial
  have hNNF : GIsNNFPosTC (gAcceptsFromFormula M) := by
    unfold gAcceptsFromFormula
    apply (gExMany_preserves (F := fun _ => True) k _).2.2
    apply (gDisjList_preserves (F := fun _ => True) _).2.2
    intro f hf
    cases List.mem_flatMap.mp hf with | intro q hq =>
    cases List.mem_map.mp hq.2 with | intro si hsi =>
    rw [<- hsi.2]
    refine And.intro ?_ (gIsNNFPosTC_gRenameVars _ _ (gHaltingEmptyFormula_fragments M q).2)
    by_cases hqi : q = M.init
    . simp only [hqi, ite_true]
      exact And.intro heqConstFrag.2 (gIsNNFPosTC_gRenameVars _ _ (hnnfCl _ _))
    . simp only [hqi, ite_false]
      exact gIsNNFPosTC_gRenameVars _ _ (hnnfCl _ _)
  have hPosTC : GIsPosTC true (gAcceptsFromFormula M) := gIsNNFPosTC_implies_isPosTC hNNF
  have hDet : M.IsDet -> GIsPosDTC (gAcceptsFromFormula M) := fun hdet => by
    refine And.intro ?_ hPosTC
    have hMDet := hSpec.2.1 hdet
    have hdtcCl : forall r s, GIsDTC (cl0 r s) :=
      fun r s => (gLemma5_1_part3_posDTC hMDet.1 hMDet.2 hSpec.1 r s).1.1
    unfold gAcceptsFromFormula
    apply (gExMany_preserves (F := fun _ => True) k _).1
    apply (gDisjList_preserves (F := fun _ => True) _).1
    intro f hf
    cases List.mem_flatMap.mp hf with | intro q hq =>
    cases List.mem_map.mp hq.2 with | intro si hsi =>
    rw [<- hsi.2]
    refine And.intro ?_ (gIsDTCOn_gRenameVars _ _ (gHaltingEmptyFormula_fragments M q).1)
    by_cases hqi : q = M.init
    . simp only [hqi, ite_true]
      exact And.intro heqConstFrag.1 (gIsDTCOn_gRenameVars _ _ (hdtcCl _ _))
    . simp only [hqi, ite_false]
      exact gIsDTCOn_gRenameVars _ _ (hdtcCl _ _)
  refine And.intro hNNF (And.intro hPosTC (And.intro hDet fun g u => ?_))
  rw [<- gStratify_acceptsFrom_iff M g u]
  have hdp0 : gStratDepth M.numStates M.numPebbles p0 = 0 := by
    unfold p0; rw [gStratDepth_enc, stackOfIdx_idxOfStack]; rfl
  have hm0 : GStackMatch (stackOfIdx M.numPebbles si0) ([] : GPebStack g M.numPebbles) [] := by
    rw [stackOfIdx_idxOfStack]; exact GStackMatch.nil
  unfold gAcceptsFromFormula
  rw [evalGFormula_gExMany]
  have hmapCl : forall (v : Fin k -> Fin g.numNodes),
      (fun r : Fin (0 + 2 * k) =>
        appendTuple (fun _ : Fin 1 => u) v
          (if r.val < k then Fin.mk 0 (by omega)
           else Fin.mk (1 + (r.val - k)) (by have := r.isLt; omega))) =
      append2k (emptyEnv : Fin 0 -> Fin g.numNodes) (constTuple k u) v := by
    intro v; funext r; unfold appendTuple append2k constTuple
    by_cases h1 : r.val < k
    . have h1a : 0 < 1 := Nat.zero_lt_one
      have h1b : Not (r.val < 0) := Nat.not_lt_zero _
      have h1c : r.val < 0 + k := by omega
      simp only [h1, h1a, h1b, h1c, ite_true, dite_false, dite_true]
    . have h2a : Not (1 + (r.val - k) < 1) := by omega
      have h2b : Not (r.val < 0) := Nat.not_lt_zero _
      have h2c : Not (r.val < 0 + k) := by omega
      simp only [h1, h2a, h2b, h2c, ite_false, dite_false]
      congr 1; apply Fin.ext; dsimp only; omega
  have hmapHalt : forall (v : Fin k -> Fin g.numNodes),
      (fun i : Fin k => appendTuple (fun _ : Fin 1 => u) v
        (Fin.mk (1 + i.val) (by have := i.isLt; omega))) = v := by
    intro v; funext i; unfold appendTuple
    have h1 : Not (1 + i.val < 1) := by omega
    simp only [h1, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
  have heqConstEv : forall (v : Fin k -> Fin g.numNodes),
      evalGFormula g (gConjList ((List.finRange k).map fun i : Fin k =>
        GFormula.eq (numSyms := numSyms) (k := k) (n := 1 + k)
          (Fin.mk (1 + i.val) (by have := i.isLt; omega))
          (Fin.mk 0 (by omega)))) (appendTuple (fun _ : Fin 1 => u) v) <->
        v = constTuple k u := by
    intro v; rw [evalGFormula_gConjList]; constructor
    . intro hall; funext i
      have hi := hall _ (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl)))
      simp only [evalGFormula] at hi
      have h1 : appendTuple (fun _ : Fin 1 => u) v (Fin.mk (1 + i.val) (by have := i.isLt; omega)) = v i :=
        congrFun (hmapHalt v) i
      have h2 : appendTuple (fun _ : Fin 1 => u) v (Fin.mk 0 (by omega)) = u := by
        unfold appendTuple; simp
      rw [h1, h2] at hi; exact hi
    . intro heq f hf; cases List.mem_map.mp hf with | intro i hi =>
      rw [<- hi.2]; simp only [evalGFormula]
      have h1 : appendTuple (fun _ : Fin 1 => u) v (Fin.mk (1 + i.val) (by have := i.isLt; omega)) = v i :=
        congrFun (hmapHalt v) i
      have h2 : appendTuple (fun _ : Fin 1 => u) v (Fin.mk 0 (by omega)) = u := by
        unfold appendTuple; simp
      rw [h1, h2, heq]; rfl
  constructor
  . intro hex
    cases hex with | intro v hv =>
    rw [evalGFormula_gDisjList] at hv
    cases hv with | intro f hf =>
    cases List.mem_flatMap.mp hf.1 with | intro q hq =>
    cases List.mem_map.mp hq.2 with | intro si hsi =>
    have haccQ : M.acc q = true := (List.mem_filter.mp hq.1).2
    have hsiEmpty : stackOfIdx M.numPebbles si = [] :=
      List.isEmpty_iff.mp (List.mem_filter.mp hsi.1).2
    have hmSi : GStackMatch (stackOfIdx M.numPebbles si) ([] : GPebStack g M.numPebbles) [] := by
      rw [hsiEmpty]; exact GStackMatch.nil
    rw [<- hsi.2] at hf
    have hHaltF := (evalGFormula_gRenameVars g _ _ _).mp hf.2.2
    rw [hmapHalt] at hHaltF
    have hHaltM := (evalGFormula_gHaltingEmptyFormula M g q v).mp hHaltF
    have hHaltS := (gStratify_halting_iff M g q si v hmSi).mpr hHaltM
    let qEnc := gStratEnc M.numStates (allNodupLists M.numPebbles).length q si false
    have hrPart := hf.2.1
    by_cases hqi : q = M.init
    . subst hqi
      simp only [ite_true, evalGFormula] at hrPart
      cases hrPart with
      | inl hEq =>
        have hvEq := (heqConstEv v).mp hEq
        subst hvEq
        have hHaltS0 := (gStratify_halting_iff M g M.init si0 (constTuple k u) hm0).mpr hHaltM
        refine Exists.intro (gInitConfig (gStratify M) g u)
          (And.intro (RTC.refl _) (And.intro hHaltS0 (And.intro rfl ?_)))
        change (gStratify M).acc
          (gStratEnc M.numStates (allNodupLists M.numPebbles).length M.init si0 false) = true
        rw [gStratify_acc_false]; exact haccQ
      | inr hCl =>
        have hCl' := (evalGFormula_gRenameVars g _ _ _).mp hCl
        rw [hmapCl] at hCl'
        have hPath := (evalGFormula_gCompClosure g mat0 p0 qEnc emptyEnv (constTuple k u) v).mp hCl'
        have hRun := (hSpec.2.2 g emptyEnv p0 qEnc (constTuple k u) v hdp0).mp hPath
        cases (gRunAbove_nil_iff (gStratify M) g _ _).mp hRun with | intro cM hcM =>
        refine Exists.intro (GConfig.mk qEnc v [])
          (And.intro (RTC.step hcM.1 hcM.2) (And.intro hHaltS (And.intro rfl ?_)))
        unfold qEnc; rw [gStratify_acc_false]; exact haccQ
    . simp only [hqi, ite_false] at hrPart
      have hCl' := (evalGFormula_gRenameVars g _ _ _).mp hrPart
      rw [hmapCl] at hCl'
      have hPath := (evalGFormula_gCompClosure g mat0 p0 qEnc emptyEnv (constTuple k u) v).mp hCl'
      have hRun := (hSpec.2.2 g emptyEnv p0 qEnc (constTuple k u) v hdp0).mp hPath
      cases (gRunAbove_nil_iff (gStratify M) g _ _).mp hRun with | intro cM hcM =>
      refine Exists.intro (GConfig.mk qEnc v [])
        (And.intro (RTC.step hcM.1 hcM.2) (And.intro hHaltS (And.intro rfl ?_)))
      unfold qEnc; rw [gStratify_acc_false]; exact haccQ
  . intro hacc
    cases hacc with | intro c hc =>
    cases gStratify_reach_bwd M g hc.1 M.init si0 false [] rfl hm0 with | intro q2 r1 =>
    cases r1 with | intro si2 r2 => cases r2 with | intro ph2 r3 => cases r3 with | intro alpha2 r4 =>
    cases c with | mk sc hcH hcS =>
    dsimp only [GIsAcceptingConfig] at hc r4
    have hstNil : hcS = [] := hc.2.2.1
    subst hstNil
    have hph : ph2 = false := by
      cases ph2 with
      | false => rfl
      | true => rw [r4.1] at hc; exact False.elim (gStratify_not_halting_true M g q2 si2 hcH [] hc.2.1)
    subst hph
    have hsi2Nil : stackOfIdx M.numPebbles si2 = [] := by
      have hm2 := r4.2.1
      generalize hsG : stackOfIdx M.numPebbles si2 = sl at hm2
      cases hm2; rfl
    have hscEq : sc = gStratEnc M.numStates (allNodupLists M.numPebbles).length q2 si2 false := r4.1
    subst hscEq
    have haccQ : M.acc q2 = true := by
      have ha := hc.2.2.2; rw [gStratify_acc_false] at ha; exact ha
    have hHaltM : GIsHalting M g (GConfig.mk q2 hcH []) := by
      have halpha : alpha2 = [] := by
        have hm2 := r4.2.1; rw [hsi2Nil] at hm2; cases hm2; rfl
      rw [halpha] at r4
      exact (gStratify_halting_iff M g q2 si2 hcH r4.2.1).mp hc.2.1
    refine Exists.intro hcH ?_
    rw [evalGFormula_gDisjList]
    have hsi2Mem : Membership.mem ((List.finRange (allNodupLists M.numPebbles).length).filter fun si =>
        (stackOfIdx M.numPebbles si).isEmpty) si2 :=
      List.mem_filter.mpr (And.intro (List.mem_finRange si2) (List.isEmpty_iff.mpr hsi2Nil))
    refine Exists.intro _ (And.intro (List.mem_flatMap.mpr (Exists.intro q2 (And.intro
      (List.mem_filter.mpr (And.intro (List.mem_finRange q2) haccQ))
      (List.mem_map.mpr (Exists.intro si2 (And.intro hsi2Mem rfl)))))) (And.intro ?_ ?_))
    . have hreach := hc.1
      generalize hinitG : gInitConfig (gStratify M) g u = cInit at hreach
      cases hreach with
      | refl _ =>
        have hqEq : q2 = M.init := (gStratEnc_inj (congrArg GConfig.state hinitG).symm).1
        have hhEq : hcH = constTuple k u := (congrArg GConfig.heads hinitG).symm
        simp only [hqEq, ite_true, evalGFormula]
        exact Or.inl ((heqConstEv hcH).mpr hhEq)
      | step hst1 hrest =>
        rw [<- hinitG] at hst1
        have hRun : Exists fun len =>
            GRunAbove (gStratify M) g (canonStack 0 (Nat.zero_le _) emptyEnv) len
              (GConfig.mk p0 (constTuple k u) (canonStack 0 (Nat.zero_le _) emptyEnv))
              (GConfig.mk (gStratEnc M.numStates (allNodupLists M.numPebbles).length q2 si2 false) hcH
                (canonStack 0 (Nat.zero_le _) emptyEnv)) :=
          (gRunAbove_nil_iff (gStratify M) g _ _).mpr (Exists.intro _ (And.intro hst1 hrest))
        have hPath := (hSpec.2.2 g emptyEnv p0 _ (constTuple k u) hcH hdp0).mpr hRun
        have hCl := (evalGFormula_gCompClosure g mat0 p0 _ emptyEnv (constTuple k u) hcH).mpr hPath
        have hRen : evalGFormula g (gRenameVars _ (cl0 p0 _)) (appendTuple (fun _ : Fin 1 => u) hcH) :=
          (evalGFormula_gRenameVars g _ _ _).mpr (by rw [hmapCl]; exact hCl)
        by_cases hqi : q2 = M.init
        . subst hqi; simp only [ite_true, evalGFormula]; exact Or.inr hRen
        . simp only [hqi, ite_false]; exact hRen
    . exact (evalGFormula_gRenameVars g _ _ _).mpr
        (by rw [hmapHalt]; exact (evalGFormula_gHaltingEmptyFormula M g q2 hcH).mpr hHaltM)

/-- Lemma 7.1 (universal-start `DPW_k A` with jumps -> `FO+posDTC^k`, no start-independence needed). -/
theorem lemma7_1_dpwkAJump_all_subseteq_foPosDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAJumpAllOn F k L) :
    InGFOposDTCOn F k L := by
  cases hL with | intro M hM =>
  have h71 := lemma7_1_acceptsFrom_formula M
  refine Exists.intro (.all (gAcceptsFromFormula M)) (And.intro (h71.2.2.1 hM.1) fun g hg => ?_)
  have hev : GFormulaLang (.all (gAcceptsFromFormula M)) g <-> GAcceptsAll M g := by
    unfold GFormulaLang evalGFormula GAcceptsAll
    constructor
    . intro hall u
      have hu := hall u
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn] at hu; exact (h71.2.2.2 g u).mp hu
    . intro hall u
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn]; exact (h71.2.2.2 g u).mpr (hall u)
  exact hev.trans (hM.2 g hg)

/-- Lemma 7.1 (existential-start `DPW_k A` with jumps -> `FO+posDTC^k`, no start-independence needed). -/
theorem lemma7_1_dpwkAJump_exists_subseteq_foPosDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAJumpExistsOn F k L) :
    InGFOposDTCOn F k L := by
  cases hL with | intro M hM =>
  have h71 := lemma7_1_acceptsFrom_formula M
  refine Exists.intro (.ex (gAcceptsFromFormula M)) (And.intro (h71.2.2.1 hM.1) fun g hg => ?_)
  have hev : GFormulaLang (.ex (gAcceptsFromFormula M)) g <-> GAcceptsExists M g := by
    unfold GFormulaLang evalGFormula GAcceptsExists
    constructor
    . intro hex; cases hex with | intro u hu =>
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn] at hu; exact Exists.intro u ((h71.2.2.2 g u).mp hu)
    . intro hex; cases hex with | intro u hu =>
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      exact Exists.intro u (by rw [hsn]; exact (h71.2.2.2 g u).mpr hu)
  exact hev.trans (hM.2 g hg)

/-- Lemma 7.1 (`DPW_k A` with jumps <= `FO+DTC^k`, Section 7, pp. 19, 23). -/
theorem lemma7_1_dpwkAJump_subseteq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAJumpOn F k L) :
    InGFODTCOn F k L := by
  cases hL with | intro M hM =>
  cases lemma7_1_dpwkAJump_all_subseteq_foPosDTC (Exists.intro M (And.intro hM.1 hM.2.2)) with
  | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.1 hphi.2)

/-- Lemma 7.1 (standard `DPW_k A` without jumps <= `FO+DTC^k`, Section 7, p. 19). -/
theorem lemma7_1_dpwkA_subseteq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAOn F k L) :
    InGFODTCOn F k L := by
  cases hL with | intro M hM =>
  exact lemma7_1_dpwkAJump_subseteq_foDTC (Exists.intro M (And.intro hM.1 hM.2.2))

/-- Lemma 7.1 (universal-start `NPW_k A` with jumps -> `FO+posTC^k`, no start-independence needed). -/
theorem lemma7_1_npwkAJump_all_subseteq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAJumpAllOn F k L) :
    InGFOposTCOn F k L := by
  cases hL with | intro M hM =>
  have h71 := lemma7_1_acceptsFrom_formula M
  refine Exists.intro (.all (gAcceptsFromFormula M)) (And.intro h71.2.1 fun g hg => ?_)
  have hev : GFormulaLang (.all (gAcceptsFromFormula M)) g <-> GAcceptsAll M g := by
    unfold GFormulaLang evalGFormula GAcceptsAll
    constructor
    . intro hall u
      have hu := hall u
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn] at hu; exact (h71.2.2.2 g u).mp hu
    . intro hall u
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn]; exact (h71.2.2.2 g u).mpr (hall u)
  exact hev.trans (hM g hg)

/-- Lemma 7.1 (existential-start `NPW_k A` with jumps -> `FO+posTC^k`, no start-independence needed). -/
theorem lemma7_1_npwkAJump_exists_subseteq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAJumpExistsOn F k L) :
    InGFOposTCOn F k L := by
  cases hL with | intro M hM =>
  have h71 := lemma7_1_acceptsFrom_formula M
  refine Exists.intro (.ex (gAcceptsFromFormula M)) (And.intro h71.2.1 fun g hg => ?_)
  have hev : GFormulaLang (.ex (gAcceptsFromFormula M)) g <-> GAcceptsExists M g := by
    unfold GFormulaLang evalGFormula GAcceptsExists
    constructor
    . intro hex; cases hex with | intro u hu =>
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      rw [hsn] at hu; exact Exists.intro u ((h71.2.2.2 g u).mp hu)
    . intro hex; cases hex with | intro u hu =>
      have hsn : snocEnv (emptyEnv : Fin 0 -> Fin g.numNodes) u = fun _ => u := by
        funext i; unfold snocEnv; simp only [Nat.not_lt_zero, dite_false]
      exact Exists.intro u (by rw [hsn]; exact (h71.2.2.2 g u).mpr hu)
  exact hev.trans (hM g hg)

/-- Lemma 7.1 (`NPW_k A` with jumps <= `FO+posTC^k`). -/
theorem lemma7_1_npwkAJump_subseteq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAJumpOn F k L) :
    InGFOposTCOn F k L := by
  cases hL with | intro M hM =>
  exact lemma7_1_npwkAJump_all_subseteq_foPosTC (Exists.intro M hM.2)

/-- Lemma 7.1 (`DPW_k A` with jumps <= `FO+posDTC^k`, Section 7, pp. 19, 23). -/
theorem lemma7_1_dpwkAJump_subseteq_foPosDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAJumpOn F k L) :
    InGFOposDTCOn F k L := by
  cases hL with | intro M hM =>
  exact lemma7_1_dpwkAJump_all_subseteq_foPosDTC (Exists.intro M (And.intro hM.1 hM.2.2))

/-- Lemma 7.1 (standard `DPW_k A` without jumps <= `FO+posDTC^k`, Section 7, p. 19). -/
theorem lemma7_1_dpwkA_subseteq_foPosDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAOn F k L) :
    InGFOposDTCOn F k L := by
  cases hL with | intro M hM =>
  exact lemma7_1_dpwkAJump_subseteq_foPosDTC (Exists.intro M (And.intro hM.1 hM.2.2))

/-- Lemma 7.1 (standard `NPW_k A` without jumps <= `FO+posTC^k`, Section 7, p. 19). -/
theorem lemma7_1_npwkA_subseteq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAOn F k L) :
    InGFOposTCOn F k L := by
  cases hL with | intro M hM =>
  exact lemma7_1_npwkAJump_all_subseteq_foPosTC (Exists.intro M hM.2.2)

/-- Lemma 7.1 (`NPW_k A` with jumps <= `FO+TC^k`, Section 7, pp. 19, 23). -/
theorem lemma7_1_npwkAJump_subseteq_foTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAJumpOn F k L) :
    InGFOTCOn F k L := by
  cases lemma7_1_npwkAJump_subseteq_foPosTC hL with | intro phi hphi =>
  exact Exists.intro phi hphi.2

/-- Lemma 7.1 (standard `NPW_k A` without jumps <= `FO+TC^k`, Section 7, p. 19). -/
theorem lemma7_1_npwkA_subseteq_foTC {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAOn F k L) :
    InGFOTCOn F k L := by
  cases lemma7_1_npwkA_subseteq_foPosTC hL with | intro phi hphi =>
  exact Exists.intro phi hphi.2

end PNP.EngelfrietH07GraphLemma71Core
