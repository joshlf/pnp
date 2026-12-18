/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErkensLaveaux21ConsistencyTheorem

/-!
# Erkens and Laveaux (2021) Module 4a: ANPMA Core, Compiler, and Construction (`Def. 5.1`, `Alg. 5` - `Alg. 6`)

Lean-core-only formalization (zero external library dependencies) of the Adaptive Non-linear Pattern
Matching Automaton (ANPMA) data structure, evaluation semantics, tree compiler, and adaptive
construction algorithm from Section 5 (`Def. 5.1`, `Alg. 5`, `Alg. 6`) of Rick Erkens and Maurice
Laveaux, *"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods in Computer Science*,
Vol. 17, Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`, `arXiv:2011.13752`),
building on `PNP.ErkensLaveaux21TermsAndRenameCore`, `PNP.ErkensLaveaux21APMACore`,
`PNP.ErkensLaveaux21APMACorrectness`, and `PNP.ErkensLaveaux21ConsistencyTheorem`.

## Main Results

1. **ANPMA Data Structure and Evaluation (`Def. 5.1`, `Alg. 5`):**
   - `ANPMAState F V I` stores indexed patterns `List (IndexedPattern F V I)` on final states
     (representing `2^{T x I}`), unifying `Def. 5.1` and `Alg. 6`.
   - `ANPMA`, `statesM`/`statesC`/`statesF` with pairwise disjointness (`anpma_states_partition`),
     `ANPMALabel`, `delta`, `ForwardOrdered`, `IsTree` (requiring initial state `s0 = 0 in statesM`),
     `evalANPMAWithDepthFrom`, `matchANPMAFrom` (`Alg. 5`, emitting `L_F(s)` on final states),
     `evalDepthANPMAFrom`, and `ANPMALe`.
2. **`ANPMATree` IR, Pre-order DFS Compiler, and Exact Simulation:**
   - `ANPMATree`, `ANPMATree.size`, `ANPMATree.ind`, `evalANPMATreeWithDepth`, `evalANPMATree`,
     `evalDepthANPMATree`, `compileANPMATree`, `compileANPMABranches`, `compileANPMA`,
     `ANPMASliceMatchesTree`, `ANPMATreeNodupBranches`, `compileANPMA_forwardOrdered`,
     `compileANPMA_isTree`, and `matchANPMA_compile_eq`.
3. **ANPMA Construction (`Alg. 6`) and Node Invariants:**
   - `ANPMARootPrecond` (non-empty family of well-arity non-variable patterns with unique indices),
     `anpmaActive`, `anpmaWorkF`, `anpmaWorkC`, `anpmaFinalPats`, `ANPMASelectValid`,
     `safeSelectANPMA`.
   - `constructANPMATreeAux` terminating via the single additive measure
     `pendingPosCount allPos pref + pendingPairsCount allPairs E N`, together with a structurally
     recursive fuel twin `constructANPMATreeFuel` (`constructANPMATree_eq_fuel`), `constructANPMA`,
     `matchANPMA`, `ValidANPMANode`, `ANPMANodeProps`, and `constructANPMATree_valid`.
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: ANPMA Data Structure (`Def. 5.1`) and Evaluation (`Alg. 5`) -/

/-- State of an Adaptive Non-linear Pattern Matching Automaton (`Def. 5.1`): final leaf storing
indexed patterns `2^{T x I}`, APMA match state, or CA consistency-check state. -/
inductive ANPMAState (F V I : Type) : Type where
  -- Final state labelled with matching indexed patterns `L_F(s)`.
  | finalSt (pats : List (IndexedPattern F V I)) : ANPMAState F V I
  -- Match state labelled with position `L_M(s)`, function-symbol edges, and optional `bot` edge.
  | matchSt (pos : Pos) (edges : List (Prod F Nat)) (botTarget : Option Nat) : ANPMAState F V I
  -- Consistency state labelled with position pair `L_C(s)` and equal/unequal target IDs.
  | consSt (pair : PosPair) (eqTarget neqTarget : Nat) : ANPMAState F V I

/-- Finite-state Adaptive Non-linear Pattern Matching Automaton (`Def. 5.1`) with root `s0 = 0`. -/
structure ANPMA (F V I : Type) : Type where
  -- Table of states indexed by `0, ..., states.length - 1`.
  states : List (ANPMAState F V I)

/-- Total number of states `|S|` in an `ANPMA`. -/
def ANPMA.numStates {F V I : Type} (M : ANPMA F V I) : Nat := M.states.length

/-- All state indices `0 .. states.length - 1`. -/
def ANPMA.statesAll {F V I : Type} (M : ANPMA F V I) : List Nat := List.range M.states.length

/-- Match states `S_M` of an `ANPMA`. -/
def ANPMA.statesM {F V I : Type} (M : ANPMA F V I) : List Nat :=
  M.statesAll.filter (fun s => match M.states[s]? with | some (.matchSt _ _ _) => true | _ => false)

/-- Consistency states `S_C` of an `ANPMA`. -/
def ANPMA.statesC {F V I : Type} (M : ANPMA F V I) : List Nat :=
  M.statesAll.filter (fun s => match M.states[s]? with | some (.consSt _ _ _) => true | _ => false)

/-- Final states `S_F` of an `ANPMA`. -/
def ANPMA.statesF {F V I : Type} (M : ANPMA F V I) : List Nat :=
  M.statesAll.filter (fun s => match M.states[s]? with | some (.finalSt _) => true | _ => false)

/-- Partition property of `S = S_M uplus S_C uplus S_F` (`Def. 5.1`). -/
def ANPMA.StatesPartition {F V I : Type} (M : ANPMA F V I) : Prop :=
  (forall s : Nat, Not (Membership.mem M.statesM s /\ Membership.mem M.statesC s)) /\
  (forall s : Nat, Not (Membership.mem M.statesM s /\ Membership.mem M.statesF s)) /\
  (forall s : Nat, Not (Membership.mem M.statesC s /\ Membership.mem M.statesF s)) /\
  (forall s : Nat, s < M.states.length ->
    Membership.mem M.statesM s \/ Membership.mem M.statesC s \/ Membership.mem M.statesF s)

/-- Every `ANPMA` partitions `0 .. numStates - 1` into pairwise-disjoint `statesM`, `statesC`, `statesF`. -/
theorem anpma_states_partition {F V I : Type} (M : ANPMA F V I) : M.StatesPartition := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro s h; have h1 := (List.mem_filter.mp h.1).2; have h2 := (List.mem_filter.mp h.2).2
    cases hst : M.states[s]? with
    | none => simp only [hst] at h1; cases h1
    | some st => cases st <;> (simp only [hst] at h1 h2; try cases h1; try cases h2)
  . intro s h; have h1 := (List.mem_filter.mp h.1).2; have h2 := (List.mem_filter.mp h.2).2
    cases hst : M.states[s]? with
    | none => simp only [hst] at h1; cases h1
    | some st => cases st <;> (simp only [hst] at h1 h2; try cases h1; try cases h2)
  . intro s h; have h1 := (List.mem_filter.mp h.1).2; have h2 := (List.mem_filter.mp h.2).2
    cases hst : M.states[s]? with
    | none => simp only [hst] at h1; cases h1
    | some st => cases st <;> (simp only [hst] at h1 h2; try cases h1; try cases h2)
  . intro s hs; have hmem : Membership.mem M.statesAll s := List.mem_range.mpr hs
    cases hst : M.states[s]? with
    | none => rw [List.getElem?_eq_getElem hs] at hst; cases hst
    | some st =>
      cases st with
      | matchSt _ _ _ => exact Or.inl (List.mem_filter.mpr (And.intro hmem (by rw [hst])))
      | consSt _ _ _ => exact Or.inr (Or.inl (List.mem_filter.mpr (And.intro hmem (by rw [hst]))))
      | finalSt _ => exact Or.inr (Or.inr (List.mem_filter.mpr (And.intro hmem (by rw [hst]))))

/-- Transition label alphabet `F_bot uplus {check, cross}` of an `ANPMA` (`Def. 5.1`). -/
inductive ANPMALabel (F : Type) : Type where
  -- Function-symbol match transition `f in F`.
  | funSym (f : F) : ANPMALabel F
  -- Fallback wildcard/forbidden-head transition `bot`.
  | bot : ANPMALabel F
  -- Consistency equal transition (`check`).
  | eqYes : ANPMALabel F
  -- Consistency unequal transition (`cross`).
  | eqNo : ANPMALabel F

/-- Match-state function-symbol transition `delta_M(s, f)`. -/
def ANPMA.deltaM_f {F V I : Type} [DecidableEq F] (M : ANPMA F V I) (s : Nat) (f : F) : Option Nat :=
  match M.states[s]? with | some (.matchSt _ edges _) => assocLookup edges f | _ => none

/-- Match-state fallback transition `delta_M(s, bot)`. -/
def ANPMA.deltaM_bot {F V I : Type} (M : ANPMA F V I) (s : Nat) : Option Nat :=
  match M.states[s]? with | some (.matchSt _ _ botT) => botT | _ => none

/-- Consistency-state transition `delta_C(s, check/cross)`. -/
def ANPMA.deltaC {F V I : Type} (M : ANPMA F V I) (s : Nat) (eqB : Bool) : Option Nat :=
  match M.states[s]? with | some (.consSt _ eqT neqT) => if eqB then some eqT else some neqT | _ => none

/-- Unified partial transition function `delta = delta_M uplus delta_C` (`Def. 5.1`). -/
def ANPMA.delta {F V I : Type} [DecidableEq F] (M : ANPMA F V I) (s : Nat)
    (lbl : ANPMALabel F) : Option Nat :=
  match lbl with
  | .funSym f => M.deltaM_f s f
  | .bot => M.deltaM_bot s
  | .eqYes => M.deltaC s true
  | .eqNo => M.deltaC s false

/-- If `M.delta s lbl = some tgt`, then `s < M.states.length`. -/
theorem anpma_delta_src_lt {F V I : Type} [DecidableEq F] {M : ANPMA F V I} {s tgt : Nat}
    {lbl : ANPMALabel F} (hd : M.delta s lbl = some tgt) : s < M.states.length := by
  cases hst : M.states[s]? with
  | some _ => exact lt_length_of_getElem?_eq_some hst
  | none =>
    cases lbl <;> simp only [ANPMA.delta, ANPMA.deltaM_f, ANPMA.deltaM_bot, ANPMA.deltaC, hst] at hd <;> cases hd

/-- Position label `L_M(s)` of a match state. -/
def ANPMA.labelM_pos {F V I : Type} (M : ANPMA F V I) (s : Nat) : Option Pos :=
  match M.states[s]? with | some (.matchSt pos _ _) => some pos | _ => none

/-- Position-pair label `L_C(s)` of a consistency state. -/
def ANPMA.labelC_pair {F V I : Type} (M : ANPMA F V I) (s : Nat) : Option PosPair :=
  match M.states[s]? with | some (.consSt pr _ _) => some pr | _ => none

/-- Final pattern-list label `L_F(s)` of a final state (`Def. 5.1` / `Alg. 5`). -/
def ANPMA.labelF {F V I : Type} (M : ANPMA F V I) (s : Nat) : List (IndexedPattern F V I) :=
  match M.states[s]? with | some (.finalSt pats) => pats | _ => []

/-- Forward-ordering invariant ensuring termination of `evalANPMAWithDepthFrom` on tree/DAG `ANPMA`s. -/
def ANPMA.ForwardOrdered {F V I : Type} (M : ANPMA F V I) : Prop :=
  forall s : Nat, match M.states[s]? with
    | some (.matchSt _ edges botT) =>
        (forall f tgt, Membership.mem edges (f, tgt) -> s < tgt /\ tgt < M.states.length) /\
        (forall tgt, botT = some tgt -> s < tgt /\ tgt < M.states.length)
    | some (.consSt _ eqT neqT) =>
        s < eqT /\ eqT < M.states.length /\ s < neqT /\ neqT < M.states.length
    | _ => True

/-- Tree-structure predicate (`Def. 5.1`): non-empty table, `0 in S_M`, in-bounds injective `delta`, no edge to `0`. -/
def ANPMA.IsTree {F V I : Type} [DecidableEq F] (M : ANPMA F V I) : Prop :=
  0 < M.states.length /\
  Membership.mem M.statesM 0 /\
  (forall s lbl tgt, M.delta s lbl = some tgt -> s < M.states.length /\ tgt < M.states.length) /\
  (forall s1 s2 lbl1 lbl2 tgt, M.delta s1 lbl1 = some tgt -> M.delta s2 lbl2 = some tgt ->
    s1 = s2 /\ lbl1 = lbl2) /\
  (forall s lbl, Not (M.delta s lbl = some 0))

/-- Combined evaluation and depth counter for a `ForwardOrdered` `ANPMA` starting at `s` (`Alg. 5`). -/
def evalANPMAWithDepthFrom {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (t : Term F W) (s : Nat) :
    Prod (List (IndexedPattern F V I)) Nat :=
  match hst : M.states[s]? with
  | none => ([], 0)
  | some (.finalSt pats) => (pats, 0)
  | some (.matchSt pos edges botT) =>
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup edges f with
          | some s' =>
              have : M.states.length - s' < M.states.length - s := by
                have hsp := hord s; rw [hst] at hsp
                have hbd := hsp.1 f s' (mem_of_assocLookup_eq_some hf)
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              let res := evalANPMAWithDepthFrom M hord t s'
              (res.1, 1 + res.2)
          | none =>
              match hb : botT with
              | some s' =>
                  have : M.states.length - s' < M.states.length - s := by
                    have hsp := hord s; rw [hst] at hsp
                    have hbd := hsp.2 s' rfl
                    exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
                  let res := evalANPMAWithDepthFrom M hord t s'
                  (res.1, 1 + res.2)
              | none => ([], 1)
      | none =>
          match hb : botT with
          | some s' =>
              have : M.states.length - s' < M.states.length - s := by
                have hsp := hord s; rw [hst] at hsp
                have hbd := hsp.2 s' rfl
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              let res := evalANPMAWithDepthFrom M hord t s'
              (res.1, 1 + res.2)
          | none => ([], 1)
  | some (.consSt pr eqT neqT) =>
      if termSubtermEqB t pr.fst pr.snd then
        have : M.states.length - eqT < M.states.length - s := by
          have hsp := hord s; rw [hst] at hsp
          exact nat_sub_lt_sub_left hsp.1 (Nat.le_of_lt hsp.2.1)
        let res := evalANPMAWithDepthFrom M hord t eqT
        (res.1, 1 + res.2)
      else
        have : M.states.length - neqT < M.states.length - s := by
          have hsp := hord s; rw [hst] at hsp
          exact nat_sub_lt_sub_left hsp.2.2.1 (Nat.le_of_lt hsp.2.2.2)
        let res := evalANPMAWithDepthFrom M hord t neqT
        (res.1, 1 + res.2)
termination_by M.states.length - s

/-- Evaluation of a `ForwardOrdered` `ANPMA` starting at `s` (`Alg. 5`, emitting `L_F(s)` on final states). -/
def matchANPMAFrom {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (t : Term F W) (s : Nat) :
    List (IndexedPattern F V I) :=
  (evalANPMAWithDepthFrom M hord t s).1

/-- Evaluation depth of `matchANPMAFrom`: counts visited match and consistency states. -/
def evalDepthANPMAFrom {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (t : Term F W) (s : Nat) : Nat :=
  (evalANPMAWithDepthFrom M hord t s).2

/-- Relative evaluation-depth preorder `M <= M'` for `ANPMA`s. -/
def ANPMALe {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M M' : ANPMA F V I) (hord : M.ForwardOrdered) (hord' : M'.ForwardOrdered) : Prop :=
  forall t : Term F W, evalDepthANPMAFrom M hord t 0 <= evalDepthANPMAFrom M' hord' t 0

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.finalSt`. -/
theorem evalANPMAWithDepthFrom_final {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pats : List (IndexedPattern F V I)} (hs : M.states[s]? = some (.finalSt pats)) :
    evalANPMAWithDepthFrom M hord t s = (pats, 0) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h; try rfl)

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.matchSt` when `termHeadFun? t pos = none`. -/
theorem evalANPMAWithDepthFrom_match_head_none {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botT : Option Nat}
    (hs : M.states[s]? = some (.matchSt pos edges botT)) (hhd : termHeadFun? t pos = none) :
    evalANPMAWithDepthFrom M hord t s =
      match botT with
      | some s' => ((evalANPMAWithDepthFrom M hord t s').1, 1 + (evalANPMAWithDepthFrom M hord t s').2)
      | none => ([], 1) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h)
  rw [hhd]; dsimp only; cases botT <;> rfl

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.matchSt` taking an `f`-edge. -/
theorem evalANPMAWithDepthFrom_match_edge_some {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s s' : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botT : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botT))
    (hhd : termHeadFun? t pos = some f) (hlu : assocLookup edges f = some s') :
    evalANPMAWithDepthFrom M hord t s =
      ((evalANPMAWithDepthFrom M hord t s').1, 1 + (evalANPMAWithDepthFrom M hord t s').2) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h)
  rw [hhd]; dsimp only; split <;> (rename_i he; rw [hlu] at he; cases he; try rfl)

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.matchSt` missing an `f`-edge. -/
theorem evalANPMAWithDepthFrom_match_edge_none {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botT : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botT))
    (hhd : termHeadFun? t pos = some f) (hlu : assocLookup edges f = none) :
    evalANPMAWithDepthFrom M hord t s =
      match botT with
      | some s' => ((evalANPMAWithDepthFrom M hord t s').1, 1 + (evalANPMAWithDepthFrom M hord t s').2)
      | none => ([], 1) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h)
  rw [hhd]; dsimp only
  split
  . next _ he => rw [hlu] at he; cases he
  . cases botT <;> rfl

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.consSt` on the equal branch. -/
theorem evalANPMAWithDepthFrom_cons_eq {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT)) (heq : termSubtermEqB t pr.fst pr.snd = true) :
    evalANPMAWithDepthFrom M hord t s =
      ((evalANPMAWithDepthFrom M hord t eqT).1, 1 + (evalANPMAWithDepthFrom M hord t eqT).2) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h)
  simp only [heq, ite_true]

/-- Single-step unfolding of `evalANPMAWithDepthFrom` at `.consSt` on the unequal branch. -/
theorem evalANPMAWithDepthFrom_cons_neq {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT)) (hneq : termSubtermEqB t pr.fst pr.snd = false) :
    evalANPMAWithDepthFrom M hord t s =
      ((evalANPMAWithDepthFrom M hord t neqT).1, 1 + (evalANPMAWithDepthFrom M hord t neqT).2) := by
  rw [evalANPMAWithDepthFrom]; split <;> (rename_i h; rw [hs] at h; cases h)
  simp only [hneq, Bool.false_eq_true, ite_false]

/-! ## Section 2: `ANPMATree` IR, Pre-order DFS Compiler, and Exact Simulation -/

/-- Inductive tree IR for `ANPMA`s prior to pre-order DFS compilation to finite-state `ANPMA`. -/
inductive ANPMATree (F V I : Type) : Type where
  -- Final leaf labelled with matching original indexed patterns.
  | final (pats : List (IndexedPattern F V I)) : ANPMATree F V I
  -- Match node inspecting `pos`, branching on head function symbols and optional `bot`.
  | matchNode (pos : Pos) (fBranches : List (Prod F (ANPMATree F V I)))
      (botBranch : Option (ANPMATree F V I)) : ANPMATree F V I
  -- Consistency node branching on `t[pair.fst] = t[pair.snd]`.
  | consNode (pair : PosPair) (eqBranch neqBranch : ANPMATree F V I) : ANPMATree F V I

mutual
  /-- Node count of an `ANPMATree` (equals compiled state count). -/
  def ANPMATree.size {F V I : Type} : ANPMATree F V I -> Nat
    | .final _ => 1
    | .matchNode _ fBranches botBranch =>
        1 + ANPMATree.branchesSize fBranches +
          match botBranch with | none => 0 | some bt => ANPMATree.size bt
    | .consNode _ eqB neqB => 1 + ANPMATree.size eqB + ANPMATree.size neqB

  /-- Sum of node counts across a list of `(F, ANPMATree)` branches. -/
  def ANPMATree.branchesSize {F V I : Type} : List (Prod F (ANPMATree F V I)) -> Nat
    | [] => 0
    | (_, child) :: rest => ANPMATree.size child + ANPMATree.branchesSize rest
end

/-- Every `ANPMATree` has strictly positive size. -/
theorem anpmaTree_size_pos {F V I : Type} (tree : ANPMATree F V I) : 0 < tree.size := by
  cases tree with
  | final _ => exact Nat.zero_lt_succ 0
  | matchNode _ fBranches botBranch =>
      have h1 : 0 < 1 + ANPMATree.branchesSize fBranches := by rw [Nat.add_comm]; exact Nat.zero_lt_succ _
      cases botBranch with | none => exact h1 | some _ => exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  | consNode _ _ _ =>
      simp only [ANPMATree.size, Nat.add_assoc, Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)

/-- Helper: any function-branch child of a `.matchNode` has strictly smaller `size`. -/
theorem anpmaTree_size_mem_lt {F V I : Type} {pos : Pos}
    {fBranches : List (Prod F (ANPMATree F V I))} {botBranch : Option (ANPMATree F V I)}
    {f : F} {child : ANPMATree F V I} (hmem : Membership.mem fBranches (f, child)) :
    child.size < (ANPMATree.matchNode pos fBranches botBranch).size := by
  have hle : child.size <= ANPMATree.branchesSize fBranches := by
    induction fBranches with
    | nil => cases hmem
    | cons pr rest ih =>
      cases pr with | mk f0 ch0 =>
        simp only [ANPMATree.branchesSize]
        cases hmem with
        | head => exact Nat.le_add_right _ _
        | tail _ hr => exact Nat.le_trans (ih hr) (Nat.le_add_left _ _)
  have hsz : (ANPMATree.matchNode pos fBranches botBranch).size =
      1 + ANPMATree.branchesSize fBranches + match botBranch with | none => 0 | some bt => bt.size := by
    cases botBranch <;> rfl
  rw [hsz]
  exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm 1]; exact Nat.lt_succ_of_le hle) (Nat.le_add_right _ _)

/-- Helper: any `bot` child of a `.matchNode` has strictly smaller `size`. -/
theorem anpmaTree_size_bot_lt {F V I : Type} {pos : Pos}
    {fBranches : List (Prod F (ANPMATree F V I))} {botBranch : Option (ANPMATree F V I)}
    {bt : ANPMATree F V I} (hbt : botBranch = some bt) :
    bt.size < (ANPMATree.matchNode pos fBranches botBranch).size := by
  subst hbt; simp only [ANPMATree.size]
  exact Nat.lt_add_of_pos_left (by rw [Nat.add_comm]; exact Nat.zero_lt_succ _)

/-- Helper: equal child of `.consNode` has strictly smaller `size`. -/
theorem anpmaTree_size_eq_lt {F V I : Type} {pr : PosPair} {eqB neqB : ANPMATree F V I} :
    eqB.size < (ANPMATree.consNode pr eqB neqB).size := by
  simp only [ANPMATree.size]
  exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.lt_succ_self _) (Nat.le_add_right _ _)

/-- Helper: unequal child of `.consNode` has strictly smaller `size`. -/
theorem anpmaTree_size_neq_lt {F V I : Type} {pr : PosPair} {eqB neqB : ANPMATree F V I} :
    neqB.size < (ANPMATree.consNode pr eqB neqB).size := by
  simp only [ANPMATree.size]
  exact Nat.lt_add_of_pos_left (by rw [Nat.add_comm]; exact Nat.zero_lt_succ _)

/-- Structural induction principle for `ANPMATree`. -/
theorem ANPMATree.ind {F V I : Type} {P : ANPMATree F V I -> Prop}
    (hfin : forall pats, P (.final pats))
    (hmatch : forall pos fBranches botBranch,
      (forall f child, Membership.mem fBranches (f, child) -> P child) ->
      (forall bt, botBranch = some bt -> P bt) ->
      P (.matchNode pos fBranches botBranch))
    (hcons : forall pr eqB neqB, P eqB -> P neqB -> P (.consNode pr eqB neqB)) :
    forall tree, P tree
  | .final pats => hfin pats
  | .matchNode pos fBranches botBranch =>
      hmatch pos fBranches botBranch
        (fun f child hmem =>
          have : child.size < (ANPMATree.matchNode pos fBranches botBranch).size :=
            anpmaTree_size_mem_lt hmem
          ANPMATree.ind hfin hmatch hcons child)
        (fun bt hbt =>
          have : bt.size < (ANPMATree.matchNode pos fBranches botBranch).size :=
            anpmaTree_size_bot_lt hbt
          ANPMATree.ind hfin hmatch hcons bt)
  | .consNode pr eqB neqB =>
      have : eqB.size < (ANPMATree.consNode pr eqB neqB).size := anpmaTree_size_eq_lt
      have : neqB.size < (ANPMATree.consNode pr eqB neqB).size := anpmaTree_size_neq_lt
      hcons pr eqB neqB (ANPMATree.ind hfin hmatch hcons eqB) (ANPMATree.ind hfin hmatch hcons neqB)
termination_by tree => tree.size

/-- Combined direct evaluator and depth counter on `ANPMATree`. -/
def evalANPMATreeWithDepth {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : ANPMATree F V I) (t : Term F W) : Prod (List (IndexedPattern F V I)) Nat :=
  match tree with
  | .final pats => (pats, 0)
  | .matchNode pos fBranches botBranch =>
      let tryBot : Prod (List (IndexedPattern F V I)) Nat :=
        match hbot : botBranch with
        | none => ([], 1)
        | some bt =>
            have : bt.size < (ANPMATree.matchNode pos fBranches botBranch).size := anpmaTree_size_bot_lt hbot
            let res := evalANPMATreeWithDepth bt t
            (res.1, 1 + res.2)
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup fBranches f with
          | some child =>
              have : child.size < (ANPMATree.matchNode pos fBranches botBranch).size :=
                anpmaTree_size_mem_lt (mem_of_assocLookup_eq_some hf)
              let res := evalANPMATreeWithDepth child t
              (res.1, 1 + res.2)
          | none => tryBot
      | none => tryBot
  | .consNode pr eqB neqB =>
      if termSubtermEqB t pr.fst pr.snd then
        have : eqB.size < (ANPMATree.consNode pr eqB neqB).size := anpmaTree_size_eq_lt
        let res := evalANPMATreeWithDepth eqB t
        (res.1, 1 + res.2)
      else
        have : neqB.size < (ANPMATree.consNode pr eqB neqB).size := anpmaTree_size_neq_lt
        let res := evalANPMATreeWithDepth neqB t
        (res.1, 1 + res.2)
termination_by tree.size

/-- Direct evaluation of an `ANPMATree` on `t : Term F W`. -/
def evalANPMATree {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : ANPMATree F V I) (t : Term F W) : List (IndexedPattern F V I) :=
  (evalANPMATreeWithDepth tree t).1

/-- Direct evaluation depth of an `ANPMATree` on `t : Term F W`. -/
def evalDepthANPMATree {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : ANPMATree F V I) (t : Term F W) : Nat :=
  (evalANPMATreeWithDepth tree t).2

/-- Single-step unfolding of `evalANPMATreeWithDepth` at `.final`. -/
theorem evalANPMATreeWithDepth_final {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (pats : List (IndexedPattern F V I)) (t : Term F W) :
    evalANPMATreeWithDepth (.final pats) t = (pats, 0) := by rw [evalANPMATreeWithDepth.eq_def]

/-- Single-step unfolding of `evalANPMATreeWithDepth` at `.matchNode` when `termHeadFun? t pos = none`. -/
theorem evalANPMATreeWithDepth_match_head_none {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (pos : Pos) (fBranches : List (Prod F (ANPMATree F V I)))
    (botBranch : Option (ANPMATree F V I)) (t : Term F W) (hhd : termHeadFun? t pos = none) :
    evalANPMATreeWithDepth (.matchNode pos fBranches botBranch) t =
      match botBranch with
      | none => ([], 1)
      | some bt => ((evalANPMATreeWithDepth bt t).1, 1 + (evalANPMATreeWithDepth bt t).2) := by
  rw [evalANPMATreeWithDepth.eq_def]; dsimp only; rw [hhd]; dsimp only; cases botBranch <;> rfl

/-- Single-step unfolding of `evalANPMATreeWithDepth` at `.matchNode` on an `f`-edge hit. -/
theorem evalANPMATreeWithDepth_match_edge_some {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {pos : Pos} {fBranches : List (Prod F (ANPMATree F V I))}
    {botBranch : Option (ANPMATree F V I)} {t : Term F W} {f : F} {child : ANPMATree F V I}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = some child) :
    evalANPMATreeWithDepth (.matchNode pos fBranches botBranch) t =
      ((evalANPMATreeWithDepth child t).1, 1 + (evalANPMATreeWithDepth child t).2) := by
  rw [evalANPMATreeWithDepth.eq_def]; dsimp only; rw [hhd]; dsimp only
  split <;> (rename_i he; rw [hf] at he; cases he; try rfl)

/-- Single-step unfolding of `evalANPMATreeWithDepth` at `.matchNode` on an `f`-edge miss. -/
theorem evalANPMATreeWithDepth_match_edge_none {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {pos : Pos} {fBranches : List (Prod F (ANPMATree F V I))}
    {botBranch : Option (ANPMATree F V I)} {t : Term F W} {f : F}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = none) :
    evalANPMATreeWithDepth (.matchNode pos fBranches botBranch) t =
      match botBranch with
      | none => ([], 1)
      | some bt => ((evalANPMATreeWithDepth bt t).1, 1 + (evalANPMATreeWithDepth bt t).2) := by
  rw [evalANPMATreeWithDepth.eq_def]; dsimp only; rw [hhd]; dsimp only
  split
  . next _ he => rw [hf] at he; cases he
  . cases botBranch <;> rfl

/-- Single-step unfolding of `evalANPMATreeWithDepth` at `.consNode` on equal and unequal branches. -/
theorem evalANPMATreeWithDepth_cons {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (pr : PosPair) (eqB neqB : ANPMATree F V I) (t : Term F W) :
    evalANPMATreeWithDepth (.consNode pr eqB neqB) t =
      if termSubtermEqB t pr.fst pr.snd then
        ((evalANPMATreeWithDepth eqB t).1, 1 + (evalANPMATreeWithDepth eqB t).2)
      else
        ((evalANPMATreeWithDepth neqB t).1, 1 + (evalANPMATreeWithDepth neqB t).2) := by
  rw [evalANPMATreeWithDepth.eq_def]

mutual
  /-- Pre-order DFS compiler from `ANPMATree` to state-list slice starting at `base`. -/
  def compileANPMATree {F V I : Type} (base : Nat) : ANPMATree F V I -> List (ANPMAState F V I)
    | .final pats => [.finalSt pats]
    | .matchNode pos fBranches botBranch =>
        let compiled := compileANPMABranches (base + 1) fBranches
        let edges := compiled.1
        let childStates := compiled.2.1
        let nextAfterF := compiled.2.2
        let botPair :=
          match botBranch with
          | none => (none, [])
          | some bt => (some nextAfterF, compileANPMATree nextAfterF bt)
        (.matchSt pos edges botPair.1) :: (childStates ++ botPair.2)
    | .consNode pr eqB neqB =>
        let eqId := base + 1
        let eqSts := compileANPMATree eqId eqB
        let neqId := eqId + eqSts.length
        let neqSts := compileANPMATree neqId neqB
        [.consSt pr eqId neqId] ++ eqSts ++ neqSts

  /-- Pre-order DFS compilation of match-node child branches starting at `nextId`. -/
  def compileANPMABranches {F V I : Type} (nextId : Nat) :
      List (Prod F (ANPMATree F V I)) ->
        Prod (List (Prod F Nat)) (Prod (List (ANPMAState F V I)) Nat)
    | [] => ([], [], nextId)
    | (f, child) :: rest =>
        let cs := compileANPMATree nextId child
        let restRes := compileANPMABranches (nextId + cs.length) rest
        ((f, nextId) :: restRes.1, cs ++ restRes.2.1, restRes.2.2)
end

/-- Compile an `ANPMATree` to a finite-state `ANPMA` rooted at `0`. -/
def compileANPMA {F V I : Type} (tree : ANPMATree F V I) : ANPMA F V I :=
  { states := compileANPMATree 0 tree }

/-- Helper: optional `bot` target ID when compiling a match node. -/
def anpmaOptBotTarget {F V I : Type} (nextId : Nat) : Option (ANPMATree F V I) -> Option Nat
  | none => none
  | some _ => some nextId

/-- Helper: optional compiled `bot` state list when compiling a match node. -/
def anpmaOptCompiledStates {F V I : Type} (nextId : Nat) :
    Option (ANPMATree F V I) -> List (ANPMAState F V I)
  | none => []
  | some bt => compileANPMATree nextId bt

/-- Unfolding `compileANPMATree` on `.matchNode` using the optional `bot` helpers. -/
theorem compileANPMATree_match_eq {F V I : Type} (base : Nat) (pos : Pos)
    (fBranches : List (Prod F (ANPMATree F V I))) (botBranch : Option (ANPMATree F V I)) :
    compileANPMATree base (.matchNode pos fBranches botBranch) =
      [.matchSt pos (compileANPMABranches (base + 1) fBranches).1
        (anpmaOptBotTarget (compileANPMABranches (base + 1) fBranches).2.2 botBranch)] ++
      (compileANPMABranches (base + 1) fBranches).2.1 ++
      anpmaOptCompiledStates (compileANPMABranches (base + 1) fBranches).2.2 botBranch := by
  cases botBranch <;> rfl

/-- Compiled length equals `ANPMATree.size` and `compileANPMABranches` end ID advances by `branchesSize`. -/
theorem compileANPMATree_length_and_branches {F V I : Type} :
    (forall (tree : ANPMATree F V I) (base : Nat),
      (compileANPMATree base tree).length = ANPMATree.size tree) /\
    (forall (fBranches : List (Prod F (ANPMATree F V I))) (nextId : Nat),
      let res := compileANPMABranches nextId fBranches
      res.2.1.length = ANPMATree.branchesSize fBranches /\
      res.2.2 = nextId + ANPMATree.branchesSize fBranches) := by
  have htree : forall (tree : ANPMATree F V I) (base : Nat),
      (compileANPMATree base tree).length = ANPMATree.size tree := by
    intro tree
    refine ANPMATree.ind (P := fun tr => forall base, (compileANPMATree base tr).length = tr.size)
      ?_ ?_ ?_ tree
    . intro _ _; rfl
    . intro pos fBranches botBranch ihF ihBot base
      have hb : forall (bs : List (Prod F (ANPMATree F V I))),
          (forall f ch, Membership.mem bs (f, ch) -> forall b, (compileANPMATree b ch).length = ch.size) ->
          forall nid,
            (compileANPMABranches nid bs).2.1.length = ANPMATree.branchesSize bs /\
            (compileANPMABranches nid bs).2.2 = nid + ANPMATree.branchesSize bs := by
        intro bs hbs
        induction bs with
        | nil => intro nid; exact And.intro rfl (Nat.add_zero nid).symm
        | cons pr rest ihr =>
          cases pr with | mk f ch =>
            intro nid
            simp only [compileANPMABranches, ANPMATree.branchesSize, List.length_append]
            have hch := hbs f ch List.mem_cons_self nid
            have hrest := ihr (fun f' ch' hm => hbs f' ch' (List.mem_cons_of_mem (f, ch) hm))
              (nid + (compileANPMATree nid ch).length)
            rw [hch] at hrest |-
            exact And.intro (congrArg (fun x => ch.size + x) hrest.1)
              (hrest.2.trans (Nat.add_assoc nid ch.size (ANPMATree.branchesSize rest)))
      have hbr := hb fBranches ihF (base + 1)
      cases botBranch with
      | none =>
        have hlen1 : (compileANPMATree base (.matchNode pos fBranches none)).length =
            1 + (compileANPMABranches (base + 1) fBranches).2.1.length := by simp [compileANPMATree, Nat.add_comm 1]
        have hsz1 : (ANPMATree.matchNode pos fBranches none).size = 1 + ANPMATree.branchesSize fBranches := rfl
        rw [hlen1, hsz1, hbr.1]
      | some bt =>
        have hbt := ihBot bt rfl (compileANPMABranches (base + 1) fBranches).2.2
        have hlen2 : (compileANPMATree base (.matchNode pos fBranches (some bt))).length =
            1 + ((compileANPMABranches (base + 1) fBranches).2.1.length +
              (compileANPMATree (compileANPMABranches (base + 1) fBranches).2.2 bt).length) := by
          simp [compileANPMATree, Nat.add_comm 1]
        have hsz2 : (ANPMATree.matchNode pos fBranches (some bt)).size =
            1 + ANPMATree.branchesSize fBranches + bt.size := rfl
        rw [hlen2, hsz2, hbr.1, hbt, Nat.add_assoc]
    . intro pr eqB neqB ihEq ihNeq base
      simp only [compileANPMATree, ANPMATree.size, List.length_append, List.length_singleton, ihEq, ihNeq]
  refine And.intro htree (fun fBranches nextId => ?_)
  induction fBranches generalizing nextId with
  | nil => exact And.intro rfl (Nat.add_zero nextId).symm
  | cons pr rest ihr =>
    cases pr with | mk f ch =>
      simp only [compileANPMABranches, ANPMATree.branchesSize, List.length_append]
      have hch := htree ch nextId
      have hrest := ihr (nextId + (compileANPMATree nextId ch).length)
      rw [hch] at hrest |-
      exact And.intro (congrArg (fun x => ch.size + x) hrest.1)
        (hrest.2.trans (Nat.add_assoc nextId ch.size (ANPMATree.branchesSize rest)))

/-- Length of `compileANPMATree base tree` equals `tree.size`. -/
theorem length_compileANPMATree {F V I : Type} (tree : ANPMATree F V I) (base : Nat) :
    (compileANPMATree base tree).length = tree.size :=
  compileANPMATree_length_and_branches.1 tree base

/-- Slice invariant: `states[base .. base + tree.size)` equals `compileANPMATree base tree`. -/
def ANPMASliceMatchesTree {F V I : Type} (states : List (ANPMAState F V I)) (base : Nat)
    (tree : ANPMATree F V I) : Prop :=
  Exists fun pre : List (ANPMAState F V I) => Exists fun post : List (ANPMAState F V I) =>
    pre.length = base /\ states = pre ++ compileANPMATree base tree ++ post

/-- Reading `states[base + k]?` inside an `ANPMASliceMatchesTree`. -/
theorem getElem?_of_anpmaSlice {F V I : Type} {states : List (ANPMAState F V I)} {base k : Nat}
    {tree : ANPMATree F V I} (hsl : ANPMASliceMatchesTree states base tree)
    (hk : k < (compileANPMATree base tree).length) :
    states[base + k]? = some ((compileANPMATree base tree)[k]'hk) := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    rw [hp.2, List.append_assoc]
    have hge : pre.length <= base + k := by rw [hp.1]; exact Nat.le_add_right base k
    rw [List.getElem?_append_right hge]
    have hsub : base + k - pre.length = k := by rw [hp.1]; exact Nat.add_sub_cancel_left base k
    rw [hsub, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- Root `ANPMASliceMatchesTree` for `compileANPMA tree`. -/
theorem anpmaSlice_root {F V I : Type} (tree : ANPMATree F V I) :
    ANPMASliceMatchesTree (compileANPMATree 0 tree) 0 tree :=
  Exists.intro [] (Exists.intro [] (And.intro rfl (by simp)))

/-- Head state of an `ANPMASliceMatchesTree` for `.matchNode`. -/
theorem anpmaSlice_match_head {F V I : Type} {states : List (ANPMAState F V I)} {base : Nat}
    {pos : Pos} {fBranches : List (Prod F (ANPMATree F V I))} {botBranch : Option (ANPMATree F V I)}
    (hsl : ANPMASliceMatchesTree states base (.matchNode pos fBranches botBranch)) :
    states[base]? = some (.matchSt pos (compileANPMABranches (base + 1) fBranches).1
      (anpmaOptBotTarget (compileANPMABranches (base + 1) fBranches).2.2 botBranch)) := by
  have hk : 0 < (compileANPMATree base (.matchNode pos fBranches botBranch)).length := by
    rw [length_compileANPMATree]; exact anpmaTree_size_pos _
  have hget := getElem?_of_anpmaSlice hsl hk; rw [Nat.add_zero] at hget
  simpa [compileANPMATree_match_eq] using hget

/-- Head state of an `ANPMASliceMatchesTree` for `.consNode`. -/
theorem anpmaSlice_cons_head {F V I : Type} {states : List (ANPMAState F V I)} {base : Nat}
    {pr : PosPair} {eqB neqB : ANPMATree F V I}
    (hsl : ANPMASliceMatchesTree states base (.consNode pr eqB neqB)) :
    states[base]? = some (.consSt pr (base + 1) (base + 1 + eqB.size)) := by
  have hk : 0 < (compileANPMATree base (.consNode pr eqB neqB)).length := by
    rw [length_compileANPMATree]; exact anpmaTree_size_pos _
  have hget := getElem?_of_anpmaSlice hsl hk; rw [Nat.add_zero] at hget
  simpa [compileANPMATree, length_compileANPMATree] using hget

/-- Child slice for the `eqBranch` of a `.consNode`. -/
theorem anpmaSlice_eq_child {F V I : Type} {states : List (ANPMAState F V I)} {base : Nat}
    {pr : PosPair} {eqB neqB : ANPMATree F V I}
    (hsl : ANPMASliceMatchesTree states base (.consNode pr eqB neqB)) :
    ANPMASliceMatchesTree states (base + 1) eqB := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    refine Exists.intro (pre ++ [.consSt pr (base + 1) (base + 1 + (compileANPMATree (base + 1) eqB).length)])
      (Exists.intro (compileANPMATree (base + 1 + (compileANPMATree (base + 1) eqB).length) neqB ++ post)
        (And.intro (by simp [List.length_append, hp.1]) ?_))
    rw [hp.2]; simp only [compileANPMATree, List.append_assoc]

/-- Child slice for the `neqBranch` of a `.consNode`. -/
theorem anpmaSlice_neq_child {F V I : Type} {states : List (ANPMAState F V I)} {base : Nat}
    {pr : PosPair} {eqB neqB : ANPMATree F V I}
    (hsl : ANPMASliceMatchesTree states base (.consNode pr eqB neqB)) :
    ANPMASliceMatchesTree states (base + 1 + eqB.size) neqB := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    let eqSts := compileANPMATree (base + 1) eqB
    have hlen : eqSts.length = eqB.size := length_compileANPMATree eqB (base + 1)
    refine Exists.intro (pre ++ [.consSt pr (base + 1) (base + 1 + eqSts.length)] ++ eqSts)
      (Exists.intro post (And.intro (by simp only [List.length_append, List.length_singleton, hp.1, hlen]) ?_))
    rw [hp.2]; simp only [compileANPMATree, eqSts, hlen, List.append_assoc]

/-- Child slice for the `bot` branch of a `.matchNode`. -/
theorem anpmaSlice_bot_child {F V I : Type} {states : List (ANPMAState F V I)} {base : Nat}
    {pos : Pos} {fBranches : List (Prod F (ANPMATree F V I))} {bt : ANPMATree F V I}
    (hsl : ANPMASliceMatchesTree states base (.matchNode pos fBranches (some bt))) :
    ANPMASliceMatchesTree states (compileANPMABranches (base + 1) fBranches).2.2 bt := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    let comp := compileANPMABranches (base + 1) fBranches
    have hbr := compileANPMATree_length_and_branches.2 fBranches (base + 1)
    refine Exists.intro (pre ++ [.matchSt pos comp.1 (some comp.2.2)] ++ comp.2.1)
      (Exists.intro post (And.intro
        (by simp only [List.length_append, List.length_singleton, hp.1, comp, hbr.1, hbr.2]) ?_))
    rw [hp.2, compileANPMATree_match_eq]
    simp only [comp, anpmaOptBotTarget, anpmaOptCompiledStates, List.append_assoc]

/-- Edge bounds and key preservation for `compileANPMABranches`. -/
theorem compileANPMABranches_edges_spec {F V I : Type}
    (fBranches : List (Prod F (ANPMATree F V I))) :
    forall nid : Nat,
      (forall f tgt, Membership.mem (compileANPMABranches nid fBranches).1 (f, tgt) ->
        nid <= tgt /\ tgt < (compileANPMABranches nid fBranches).2.2) /\
      (compileANPMABranches nid fBranches).1.map Prod.fst = fBranches.map Prod.fst := by
  induction fBranches with
  | nil => intro nid; exact And.intro (fun _ _ h => by cases h) rfl
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro nid
      have hbr_r := compileANPMATree_length_and_branches.2 rest (nid + (compileANPMATree nid ch0).length)
      have hch_len := length_compileANPMATree ch0 nid
      have hih := ih (nid + (compileANPMATree nid ch0).length)
      refine And.intro ?_ (by simp only [compileANPMABranches, List.map_cons, hih.2])
      intro f tgt hm; simp only [compileANPMABranches] at hm |-
      cases hm with
      | head =>
        refine And.intro (Nat.le_refl nid) ?_
        rw [hbr_r.2, hch_len]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (anpmaTree_size_pos ch0)) (Nat.le_add_right _ _)
      | tail _ hr =>
        have hsub := hih.1 f tgt hr; exact And.intro (Nat.le_trans (Nat.le_add_right _ _) hsub.1) hsub.2

/-- Slice lookup correspondence between `fBranches` and `compileANPMABranches`. -/
theorem slice_of_compileANPMABranches {F V I : Type} [DecidableEq F]
    {states pre post : List (ANPMAState F V I)} {nid : Nat}
    {fBranches : List (Prod F (ANPMATree F V I))}
    (hpre : pre.length = nid)
    (hstates : states = pre ++ (compileANPMABranches nid fBranches).2.1 ++ post) :
    (forall f ch, assocLookup fBranches f = some ch ->
      Exists fun cid : Nat =>
        assocLookup (compileANPMABranches nid fBranches).1 f = some cid /\
        ANPMASliceMatchesTree states cid ch) /\
    (forall f cid, assocLookup (compileANPMABranches nid fBranches).1 f = some cid ->
      Exists fun ch : ANPMATree F V I =>
        assocLookup fBranches f = some ch /\
        ANPMASliceMatchesTree states cid ch) := by
  induction fBranches generalizing pre nid with
  | nil => exact And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      simp only [compileANPMABranches] at hstates |-
      let cs := compileANPMATree nid ch0
      have hih := ih (pre := pre ++ cs) (nid := nid + cs.length)
        (by simp [List.length_append, hpre]) (by rw [hstates]; simp only [cs, List.append_assoc])
      constructor
      . intro f ch hlu; simp only [assocLookup] at hlu |-
        cases hbeq : (f == f0) with
        | true =>
          simp only [hbeq, ite_true] at hlu |-; cases hlu
          exact Exists.intro nid (And.intro rfl (Exists.intro pre
            (Exists.intro ((compileANPMABranches (nid + cs.length) rest).2.1 ++ post)
              (And.intro hpre (by rw [hstates]; simp only [cs, List.append_assoc])))))
        | false => simp only [hbeq, Bool.false_eq_true, ite_false] at hlu |-; exact hih.1 f ch hlu
      . intro f cid hlu; simp only [assocLookup] at hlu |-
        cases hbeq : (f == f0) with
        | true =>
          simp only [hbeq, ite_true] at hlu |-; cases hlu
          exact Exists.intro ch0 (And.intro rfl (Exists.intro pre
            (Exists.intro ((compileANPMABranches (nid + cs.length) rest).2.1 ++ post)
              (And.intro hpre (by rw [hstates]; simp only [cs, List.append_assoc])))))
        | false => simp only [hbeq, Bool.false_eq_true, ite_false] at hlu |-; exact hih.2 f cid hlu

/-- Locates the branch `(f0, ch0, childId)` containing state `s` inside compiled `bs` (no `Nodup` needed). -/
theorem find_anpma_branch_raw {F V I : Type} {M : ANPMA F V I}
    (bs : List (Prod F (ANPMATree F V I))) :
    forall (pre post : List (ANPMAState F V I)) (nid s : Nat),
      pre.length = nid ->
      M.states = pre ++ (compileANPMABranches nid bs).2.1 ++ post ->
      nid <= s -> s < nid + (compileANPMABranches nid bs).2.1.length ->
      Exists fun f0 : F => Exists fun ch0 : ANPMATree F V I => Exists fun childId : Nat =>
        Membership.mem bs (f0, ch0) /\
        ANPMASliceMatchesTree M.states childId ch0 /\
        childId <= s /\ s < childId + ch0.size /\
        childId + ch0.size <= nid + (compileANPMABranches nid bs).2.1.length := by
  induction bs with
  | nil =>
    intro _ _ nid s _ _ hs1 hs2
    exact False.elim (Nat.not_lt_of_ge hs1 (by simpa [compileANPMABranches] using hs2))
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro pre post nid s hpre hstates hs1 hs2
      simp only [compileANPMABranches, List.length_append] at hstates hs2 |-
      have hlen0 := length_compileANPMATree ch0 nid
      let restNid := nid + (compileANPMATree nid ch0).length
      cases Nat.lt_or_ge s restNid with
      | inl hs_c =>
        have hsl0 : ANPMASliceMatchesTree M.states nid ch0 :=
          Exists.intro pre (Exists.intro ((compileANPMABranches restNid rest).2.1 ++ post)
            (And.intro hpre (by rw [hstates]; simp only [restNid, List.append_assoc])))
        refine Exists.intro f0 (Exists.intro ch0 (Exists.intro nid
          (And.intro List.mem_cons_self (And.intro hsl0 (And.intro hs1
            (And.intro (by rw [<- hlen0]; exact hs_c) ?_))))))
        rw [<- hlen0, <- Nat.add_assoc]; exact Nat.le_add_right _ _
      | inr hs_r =>
        have hih := ih (pre ++ compileANPMATree nid ch0) post restNid s
          (by simp [restNid, List.length_append, hpre])
          (by rw [hstates]; simp only [restNid, List.append_assoc]) hs_r (by rw [Nat.add_assoc]; exact hs2)
        cases hih with | intro f1 r1 => cases r1 with | intro ch1 r2 => cases r2 with | intro cid hc =>
          exact Exists.intro f1 (Exists.intro ch1 (Exists.intro cid
            (And.intro (List.mem_cons_of_mem (f0, ch0) hc.1) (And.intro hc.2.1
              (And.intro hc.2.2.1 (And.intro hc.2.2.2.1 (by rw [<- Nat.add_assoc]; exact hc.2.2.2.2)))))))

/-- When `(bs.map Prod.fst).Nodup`, locates the unique branch `(f0, ch0, childId)` containing `s`
with disjointness against every other lookup key `f'`. -/
theorem find_anpma_branch_nodup {F V I : Type} [DecidableEq F] {M : ANPMA F V I}
    (bs : List (Prod F (ANPMATree F V I))) :
    forall (pre post : List (ANPMAState F V I)) (nid s : Nat),
      (bs.map Prod.fst).Nodup -> pre.length = nid ->
      M.states = pre ++ (compileANPMABranches nid bs).2.1 ++ post ->
      nid <= s -> s < nid + (compileANPMABranches nid bs).2.1.length ->
      Exists fun f0 : F => Exists fun ch0 : ANPMATree F V I => Exists fun childId : Nat =>
        Membership.mem bs (f0, ch0) /\
        ANPMASliceMatchesTree M.states childId ch0 /\
        childId <= s /\ s < childId + ch0.size /\
        childId + ch0.size <= nid + (compileANPMABranches nid bs).2.1.length /\
        assocLookup (compileANPMABranches nid bs).1 f0 = some childId /\
        (forall f' mid, assocLookup (compileANPMABranches nid bs).1 f' = some mid ->
          f' = f0 \/ Exists fun ch' : ANPMATree F V I => Membership.mem bs (f', ch') /\
            ((mid + ch'.size <= childId) \/ (childId + ch0.size <= mid))) := by
  induction bs with
  | nil =>
    intro _ _ nid s _ _ _ hs1 hs2
    exact False.elim (Nat.not_lt_of_ge hs1 (by simpa [compileANPMABranches] using hs2))
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro pre post nid s hnd hpre hstates hs1 hs2
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [compileANPMABranches, List.length_append] at hstates hs2 |-
      have hlen0 := length_compileANPMATree ch0 nid
      let restNid := nid + (compileANPMATree nid ch0).length
      have hsl0 : ANPMASliceMatchesTree M.states nid ch0 :=
        Exists.intro pre (Exists.intro ((compileANPMABranches restNid rest).2.1 ++ post)
          (And.intro hpre (by rw [hstates]; simp only [restNid, List.append_assoc])))
      cases Nat.lt_or_ge s restNid with
      | inl hs_c =>
        refine Exists.intro f0 (Exists.intro ch0 (Exists.intro nid
          (And.intro List.mem_cons_self (And.intro hsl0 (And.intro hs1 (And.intro (by rw [<- hlen0]; exact hs_c)
            (And.intro (by rw [<- hlen0, <- Nat.add_assoc]; exact Nat.le_add_right _ _)
              (And.intro (by simp [assocLookup]) (fun f' mid hlu => ?_)))))))))
        simp only [assocLookup] at hlu
        by_cases hff0 : f' = f0
        . exact Or.inl hff0
        . have hbe : (f' == f0) = false := beq_false_of_ne hff0
          simp only [hbe, Bool.false_eq_true, ite_false] at hlu
          have hbd_r := (compileANPMABranches_edges_spec rest restNid).1 f' mid (mem_of_assocLookup_eq_some hlu)
          have hsl_r := (slice_of_compileANPMABranches (states := M.states)
            (pre := pre ++ compileANPMATree nid ch0) (post := post)
            (nid := restNid) (fBranches := rest) (by simp [restNid, List.length_append, hpre])
            (by rw [hstates]; simp only [restNid, List.append_assoc])).2 f' mid hlu
          cases hsl_r with | intro ch' hch' =>
            exact Or.inr (Exists.intro ch' (And.intro
              (List.mem_cons_of_mem (f0, ch0) (mem_of_assocLookup_eq_some hch'.1))
              (Or.inr (by rw [<- hlen0]; exact hbd_r.1))))
      | inr hs_r =>
        have hih := ih (pre ++ compileANPMATree nid ch0) post restNid s hnd.2
          (by simp [restNid, List.length_append, hpre])
          (by rw [hstates]; simp only [restNid, List.append_assoc]) hs_r (by rw [Nat.add_assoc]; exact hs2)
        cases hih with | intro f1 r1 => cases r1 with | intro ch1 r2 => cases r2 with | intro cid hc =>
          have hne_f : Not (f1 = f0) := fun heq => by
            subst heq; exact hnd.1 (List.mem_map.mpr (Exists.intro (f1, ch1) (And.intro hc.1 rfl)))
          have hbe1 : (f1 == f0) = false := beq_false_of_ne hne_f
          refine Exists.intro f1 (Exists.intro ch1 (Exists.intro cid
            (And.intro (List.mem_cons_of_mem (f0, ch0) hc.1) (And.intro hc.2.1 (And.intro hc.2.2.1
              (And.intro hc.2.2.2.1 (And.intro (by rw [<- Nat.add_assoc]; exact hc.2.2.2.2.1)
                (And.intro (by simp only [assocLookup, hbe1, Bool.false_eq_true, ite_false]; exact hc.2.2.2.2.2.1)
                  (fun f' mid hlu => ?_)))))))))
          simp only [assocLookup] at hlu
          by_cases hff0 : f' = f0
          . subst hff0; simp only [beq_self_eq_true, ite_true] at hlu
            have hmid : mid = nid := (Option.some.inj hlu).symm
            have hbd_c := (compileANPMABranches_edges_spec rest restNid).1 f1 cid
              (mem_of_assocLookup_eq_some hc.2.2.2.2.2.1)
            exact Or.inr (Exists.intro ch0 (And.intro List.mem_cons_self
              (Or.inl (by rw [hmid, <- hlen0]; exact hbd_c.1))))
          . have hbe : (f' == f0) = false := beq_false_of_ne hff0
            simp only [hbe, Bool.false_eq_true, ite_false] at hlu
            cases hc.2.2.2.2.2.2 f' mid hlu with
            | inl heq => exact Or.inl heq
            | inr hex =>
              cases hex with | intro ch' hch' =>
                exact Or.inr (Exists.intro ch' (And.intro (List.mem_cons_of_mem (f0, ch0) hch'.1) hch'.2))

/-- Distinct function-symbol edge labels at every `.matchNode` inside an `ANPMATree`. -/
inductive ANPMATreeNodupBranches {F V I : Type} : ANPMATree F V I -> Prop where
  -- Final leaves vacuously have duplicate-free branches.
  | final (pats : List (IndexedPattern F V I)) : ANPMATreeNodupBranches (.final pats)
  -- Match node with duplicate-free head symbols and recursively valid children.
  | matchNode (pos : Pos) (fBranches : List (Prod F (ANPMATree F V I)))
      (botBranch : Option (ANPMATree F V I))
      (hnd : (fBranches.map Prod.fst).Nodup)
      (hch : forall f ch, Membership.mem fBranches (f, ch) -> ANPMATreeNodupBranches ch)
      (hbot : forall bt, botBranch = some bt -> ANPMATreeNodupBranches bt) :
      ANPMATreeNodupBranches (.matchNode pos fBranches botBranch)
  -- Consistency node with recursively valid equal and unequal subtrees.
  | consNode (pr : PosPair) (eqB neqB : ANPMATree F V I)
      (heq : ANPMATreeNodupBranches eqB) (hneq : ANPMATreeNodupBranches neqB) :
      ANPMATreeNodupBranches (.consNode pr eqB neqB)

/-- Forward-bound predicate for state `s` within upper bound `ub`. -/
def ANPMAStateBounded {F V I : Type} (M : ANPMA F V I) (s ub : Nat) : Prop :=
  match M.states[s]? with
  | some (.matchSt _ edges botT) =>
      (forall f tgt, Membership.mem edges (f, tgt) -> s < tgt /\ tgt < ub) /\
      (forall tgt, botT = some tgt -> s < tgt /\ tgt < ub)
  | some (.consSt _ eqT neqT) => s < eqT /\ eqT < ub /\ s < neqT /\ neqT < ub
  | _ => True

/-- Monotonicity of `ANPMAStateBounded` in the upper bound `ub`. -/
theorem anpmaStateBounded_mono {F V I : Type} {M : ANPMA F V I} {s ub1 ub2 : Nat}
    (hb : ANPMAStateBounded M s ub1) (hle : ub1 <= ub2) : ANPMAStateBounded M s ub2 := by
  unfold ANPMAStateBounded at hb |-
  cases hst : M.states[s]? with
  | none => trivial
  | some st =>
    rw [hst] at hb
    cases st with
    | finalSt _ => trivial
    | matchSt _ _ _ =>
      exact And.intro (fun f tgt hm => And.intro (hb.1 f tgt hm).1 (Nat.lt_of_lt_of_le (hb.1 f tgt hm).2 hle))
        (fun tgt h => And.intro (hb.2 tgt h).1 (Nat.lt_of_lt_of_le (hb.2 tgt h).2 hle))
    | consSt _ _ _ =>
      exact And.intro hb.1 (And.intro (Nat.lt_of_lt_of_le hb.2.1 hle)
        (And.intro hb.2.2.1 (Nat.lt_of_lt_of_le hb.2.2.2 hle)))

/-- Every state inside a compiled slice `[base, base + tree.size)` satisfies `ANPMAStateBounded`. -/
theorem anpma_slice_state_bounds {F V I : Type} {M : ANPMA F V I} :
    forall (tree : ANPMATree F V I) (base s : Nat),
      ANPMASliceMatchesTree M.states base tree ->
      base <= s -> s < base + tree.size ->
      ANPMAStateBounded M s (base + tree.size) := by
  intro tree
  refine ANPMATree.ind (P := fun tr =>
    forall base s, ANPMASliceMatchesTree M.states base tr ->
      base <= s -> s < base + tr.size -> ANPMAStateBounded M s (base + tr.size)) ?_ ?_ ?_ tree
  . intro pats base s hsl hs1 hs2
    have heq : s = base := Nat.le_antisymm (Nat.le_of_lt_succ hs2) hs1; subst heq
    have hget := getElem?_of_anpmaSlice hsl (k := 0) (by simp [compileANPMATree])
    rw [Nat.add_zero] at hget; simp [ANPMAStateBounded, hget, compileANPMATree]
  . intro pos fBranches botBranch ihF ihBot base s hsl hs1 hs2
    have hhead := anpmaSlice_match_head hsl
    have hbr := compileANPMATree_length_and_branches.2 fBranches (base + 1)
    let endF := (compileANPMABranches (base + 1) fBranches).2.2
    have hend : endF = base + 1 + ANPMATree.branchesSize fBranches := hbr.2
    have hsz : (ANPMATree.matchNode pos fBranches botBranch).size =
        1 + ANPMATree.branchesSize fBranches +
          match botBranch with | none => 0 | some bt => bt.size := by cases botBranch <;> rfl
    have hle_end : endF <= base + (ANPMATree.matchNode pos fBranches botBranch).size := by
      rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend]; exact Nat.le_add_right _ _
    by_cases hs0 : s = base
    . subst hs0; unfold ANPMAStateBounded; rw [hhead]; dsimp only
      refine And.intro ?_ ?_
      . intro f tgt hm
        have hbd := (compileANPMABranches_edges_spec fBranches (s + 1)).1 f tgt hm
        exact And.intro (Nat.lt_of_lt_of_le (nat_lt_succ s) hbd.1) (Nat.lt_of_lt_of_le hbd.2 hle_end)
      . intro tgt hb
        cases botBranch with | none => cases hb | some bt =>
          simp only [anpmaOptBotTarget] at hb; cases hb
          refine And.intro (by rw [hbr.2]; exact Nat.lt_of_lt_of_le (nat_lt_succ s) (Nat.le_add_right _ _)) ?_
          rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hbr.2]
          exact Nat.lt_add_of_pos_right (anpmaTree_size_pos bt)
    . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun h => hs0 h.symm)
      cases Nat.lt_or_ge s endF with
      | inl hlt_f =>
        cases hsl with | intro pre r => cases r with | intro post hp =>
          have hfind := find_anpma_branch_raw (M := M) fBranches
            (pre ++ [.matchSt pos (compileANPMABranches (base + 1) fBranches).1 (anpmaOptBotTarget endF botBranch)])
            (anpmaOptCompiledStates endF botBranch ++ post) (base + 1) s
            (by simp [List.length_append, hp.1])
            (by rw [hp.2, compileANPMATree_match_eq]; simp only [endF, List.append_assoc])
            hs_gt (by rw [hbr.1, <- hend]; exact hlt_f)
          cases hfind with | intro f0 r1 => cases r1 with | intro ch0 r2 => cases r2 with | intro cid hc =>
            have hle_cid : cid + ch0.size <= endF := by rw [hbr.1, <- hend] at hc; exact hc.2.2.2.2
            exact anpmaStateBounded_mono (ihF f0 ch0 hc.1 cid s hc.2.1 hc.2.2.1 hc.2.2.2.1)
              (Nat.le_trans hle_cid hle_end)
      | inr hge_f =>
        cases botBranch with
        | none =>
          rw [hsz, Nat.add_zero, <- Nat.add_assoc, <- hend] at hs2
          exact False.elim (Nat.not_lt_of_ge hge_f hs2)
        | some bt =>
          have htot : endF + bt.size = base + (ANPMATree.matchNode pos fBranches (some bt)).size := by
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend]
          have hres := ihBot bt rfl endF s (anpmaSlice_bot_child hsl) hge_f (by rw [htot]; exact hs2)
          rw [htot] at hres; exact hres
  . intro pr eqB neqB ihEq ihNeq base s hsl hs1 hs2
    have hhead := anpmaSlice_cons_head hsl
    have hsz : (ANPMATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
    have htot : base + 1 + eqB.size + neqB.size = base + (ANPMATree.consNode pr eqB neqB).size := by
      rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]
    by_cases hs0 : s = base
    . subst hs0; unfold ANPMAStateBounded; rw [hhead]; dsimp only
      refine And.intro (nat_lt_succ s) (And.intro ?_
        (And.intro (Nat.lt_of_lt_of_le (nat_lt_succ s) (Nat.le_add_right _ _)) ?_))
      . rw [<- htot]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (anpmaTree_size_pos eqB)) (Nat.le_add_right _ _)
      . rw [<- htot]; exact Nat.lt_add_of_pos_right (anpmaTree_size_pos neqB)
    . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun h => hs0 h.symm)
      cases Nat.lt_or_ge s (base + 1 + eqB.size) with
      | inl hlt_e =>
        exact anpmaStateBounded_mono (ihEq (base + 1) s (anpmaSlice_eq_child hsl) hs_gt hlt_e)
          (by rw [<- htot]; exact Nat.le_add_right _ _)
      | inr hge_n =>
        have hres := ihNeq (base + 1 + eqB.size) s (anpmaSlice_neq_child hsl) hge_n (by rw [htot]; exact hs2)
        rw [htot] at hres; exact hres

/-- Every transition inside an `ANPMASliceMatchesTree` moves strictly forward within `[base, base + size)`. -/
theorem anpma_delta_bounds_of_slice {F V I : Type} [DecidableEq F] {M : ANPMA F V I}
    (tree : ANPMATree F V I) (base s tgt : Nat) (lbl : ANPMALabel F)
    (hsl : ANPMASliceMatchesTree M.states base tree)
    (hs1 : base <= s) (hs2 : s < base + tree.size)
    (hd : M.delta s lbl = some tgt) : s < tgt /\ tgt < base + tree.size := by
  have hst_bd := anpma_slice_state_bounds (M := M) tree base s hsl hs1 hs2
  unfold ANPMAStateBounded at hst_bd
  cases hst : M.states[s]? with
  | none =>
    cases lbl <;> simp only [ANPMA.delta, ANPMA.deltaM_f, ANPMA.deltaM_bot, ANPMA.deltaC, hst] at hd <;> cases hd
  | some st =>
    rw [hst] at hst_bd
    cases st with
    | finalSt _ =>
      cases lbl <;> simp only [ANPMA.delta, ANPMA.deltaM_f, ANPMA.deltaM_bot, ANPMA.deltaC, hst] at hd <;> cases hd
    | matchSt _ edges botT =>
      cases lbl with
      | funSym f =>
        simp only [ANPMA.delta, ANPMA.deltaM_f, hst] at hd
        exact hst_bd.1 f tgt (mem_of_assocLookup_eq_some hd)
      | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hst] at hd; exact hst_bd.2 tgt hd
      | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hst] at hd; cases hd
      | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hst] at hd; cases hd
    | consSt _ eqT neqT =>
      cases lbl with
      | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hst] at hd; cases hd
      | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hst] at hd; cases hd
      | eqYes =>
        simp only [ANPMA.delta, ANPMA.deltaC, hst, ite_true] at hd; cases hd
        exact And.intro hst_bd.1 hst_bd.2.1
      | eqNo =>
        simp only [ANPMA.delta, ANPMA.deltaC, hst, Bool.false_eq_true, ite_false] at hd; cases hd
        exact And.intro hst_bd.2.2.1 hst_bd.2.2.2

/-- Every compiled `ANPMATree` is `ForwardOrdered`. -/
theorem compileANPMA_forwardOrdered {F V I : Type} (tree : ANPMATree F V I) :
    (compileANPMA tree).ForwardOrdered := by
  intro s
  have hlen : (compileANPMA tree).states.length = tree.size := length_compileANPMATree tree 0
  cases Nat.lt_or_ge s (compileANPMA tree).states.length with
  | inr hge => rw [List.getElem?_eq_none hge]; trivial
  | inl hlt =>
    have hbd := anpma_slice_state_bounds (M := compileANPMA tree) tree 0 s (anpmaSlice_root tree)
      (Nat.zero_le s) (by rw [Nat.zero_add, <- hlen]; exact hlt)
    rw [Nat.zero_add, <- hlen] at hbd; exact hbd

/-- Transitions from two disjoint compiled slices cannot hit the same target state. -/
theorem anpma_delta_disjoint_slices {F V I : Type} [DecidableEq F] {M : ANPMA F V I}
    {t1 t2 : ANPMATree F V I} {b1 b2 s1 s2 tgt : Nat} {l1 l2 : ANPMALabel F}
    (hsl1 : ANPMASliceMatchesTree M.states b1 t1) (hsl2 : ANPMASliceMatchesTree M.states b2 t2)
    (hdisj : b1 + t1.size <= b2)
    (hs1a : b1 <= s1) (hs1b : s1 < b1 + t1.size) (hs2a : b2 <= s2) (hs2b : s2 < b2 + t2.size)
    (hd1 : M.delta s1 l1 = some tgt) (hd2 : M.delta s2 l2 = some tgt) : False := by
  have hb1 := anpma_delta_bounds_of_slice t1 b1 s1 tgt l1 hsl1 hs1a hs1b hd1
  have hb2 := anpma_delta_bounds_of_slice t2 b2 s2 tgt l2 hsl2 hs2a hs2b hd2
  exact Nat.not_lt_of_ge (Nat.le_trans hdisj (Nat.le_trans hs2a (Nat.le_of_lt hb2.1))) hb1.2

/-- Transition injectivity inside an `ANPMASliceMatchesTree` with `ANPMATreeNodupBranches`. -/
theorem anpma_slice_delta_inj {F V I : Type} [DecidableEq F] {M : ANPMA F V I} :
    forall (tree : ANPMATree F V I) (base s1 s2 tgt : Nat) (lbl1 lbl2 : ANPMALabel F),
      ANPMASliceMatchesTree M.states base tree -> ANPMATreeNodupBranches tree ->
      base <= s1 -> s1 < base + tree.size -> base <= s2 -> s2 < base + tree.size ->
      M.delta s1 lbl1 = some tgt -> M.delta s2 lbl2 = some tgt ->
      s1 = s2 /\ lbl1 = lbl2 := by
  intro tree
  refine ANPMATree.ind (P := fun tr =>
    forall (base s1 s2 tgt : Nat) (lbl1 lbl2 : ANPMALabel F),
      ANPMASliceMatchesTree M.states base tr -> ANPMATreeNodupBranches tr ->
      base <= s1 -> s1 < base + tr.size -> base <= s2 -> s2 < base + tr.size ->
      M.delta s1 lbl1 = some tgt -> M.delta s2 lbl2 = some tgt -> s1 = s2 /\ lbl1 = lbl2) ?_ ?_ ?_ tree
  . intro pats base s1 s2 tgt lbl1 lbl2 hsl _ hs1a hs1b _ _ hd1 _
    have heq : s1 = base := Nat.le_antisymm (Nat.le_of_lt_succ hs1b) hs1a; subst heq
    have hget := getElem?_of_anpmaSlice hsl (k := 0) (by simp [compileANPMATree]); rw [Nat.add_zero] at hget
    cases lbl1 <;>
      simp only [ANPMA.delta, ANPMA.deltaM_f, ANPMA.deltaM_bot, ANPMA.deltaC, hget, compileANPMATree] at hd1 <;>
      cases hd1
  . intro pos fBranches botBranch ihF ihBot base s1 s2 tgt lbl1 lbl2 hsl hnd hs1a hs1b hs2a hs2b hd1 hd2
    cases hnd with | matchNode _ _ _ hnd_fst hnd_ch hnd_bot =>
      have hhead := anpmaSlice_match_head hsl
      have hbr := compileANPMATree_length_and_branches.2 fBranches (base + 1)
      let endF := (compileANPMABranches (base + 1) fBranches).2.2
      have hend : endF = base + 1 + ANPMATree.branchesSize fBranches := hbr.2
      have hsz : (ANPMATree.matchNode pos fBranches botBranch).size =
          1 + ANPMATree.branchesSize fBranches +
            match botBranch with | none => 0 | some bt => bt.size := by cases botBranch <;> rfl
      cases hsl with | intro pre r => cases r with | intro post hp =>
        have hsl' : ANPMASliceMatchesTree M.states base (.matchNode pos fBranches botBranch) :=
          Exists.intro pre (Exists.intro post hp)
        let brPre := pre ++ [.matchSt pos (compileANPMABranches (base + 1) fBranches).1
          (anpmaOptBotTarget endF botBranch)]
        let brPost := anpmaOptCompiledStates endF botBranch ++ post
        have hbr_pre_len : brPre.length = base + 1 := by simp [brPre, List.length_append, hp.1]
        have hbr_st : M.states = brPre ++ (compileANPMABranches (base + 1) fBranches).2.1 ++ brPost := by
          rw [hp.2, compileANPMATree_match_eq]; simp only [brPre, brPost, endF, List.append_assoc]
        have h_no_head : forall (u : Nat) (lu lh : ANPMALabel F),
            base + 1 <= u -> u < base + (ANPMATree.matchNode pos fBranches botBranch).size ->
            M.delta base lh = some tgt -> M.delta u lu = some tgt -> False := by
          intro u lu lh hu1 hu2 hdh hdu
          cases Nat.lt_or_ge u endF with
          | inl hu_f =>
            cases find_anpma_branch_nodup (M := M) fBranches brPre brPost (base + 1) u
                hnd_fst hbr_pre_len hbr_st hu1 (by rw [hbr.1, <- hend]; exact hu_f) with
            | intro fu r1 => cases r1 with | intro chu r2 => cases r2 with | intro cidu hcu =>
              have hbd_u := anpma_delta_bounds_of_slice chu cidu u tgt lu hcu.2.1 hcu.2.2.1 hcu.2.2.2.1 hdu
              cases lh with
              | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hdh; cases hdh
              | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hdh; cases hdh
              | bot =>
                simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hdh
                cases botBranch with | none => cases hdh | some _ =>
                  simp only [anpmaOptBotTarget] at hdh; cases hdh
                  have hle_end : cidu + chu.size <= endF := by rw [hbr.1, <- hend] at hcu; exact hcu.2.2.2.2.1
                  exact Nat.not_lt_of_ge hle_end hbd_u.2
              | funSym fh =>
                simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hdh
                cases hcu.2.2.2.2.2.2 fh tgt hdh with
                | inl heqf =>
                  subst heqf; rw [hcu.2.2.2.2.2.1] at hdh; cases hdh
                  exact Nat.not_lt_of_ge hcu.2.2.1 hbd_u.1
                | inr hex =>
                  cases hex with | intro ch' hch' =>
                    cases hch'.2 with
                    | inl hle1 =>
                      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt
                        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (anpmaTree_size_pos ch')) hle1)) hcu.2.2.1) hbd_u.1
                    | inr hle2 => exact Nat.not_lt_of_ge hle2 hbd_u.2
          | inr hu_b =>
            cases botBranch with
            | none => rw [hsz, Nat.add_zero, <- Nat.add_assoc, <- hend] at hu2; exact Nat.not_lt_of_ge hu_b hu2
            | some bt =>
              have hu_lt : u < endF + bt.size := by
                rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend] at hu2; exact hu2
              have hbd_u := anpma_delta_bounds_of_slice bt endF u tgt lu (anpmaSlice_bot_child hsl') hu_b hu_lt hdu
              cases lh with
              | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hdh; cases hdh
              | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hdh; cases hdh
              | bot =>
                simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead, anpmaOptBotTarget] at hdh; cases hdh
                exact Nat.not_lt_of_ge hu_b hbd_u.1
              | funSym fh =>
                simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hdh
                have hbd_f := (compileANPMABranches_edges_spec fBranches (base + 1)).1 fh tgt
                  (mem_of_assocLookup_eq_some hdh)
                exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt hbd_f.2) hu_b) hbd_u.1
        have h_f_vs_bot : forall (uf ub : Nat) (lf lb : ANPMALabel F),
            base + 1 <= uf -> uf < endF -> endF <= ub ->
            ub < base + (ANPMATree.matchNode pos fBranches botBranch).size ->
            M.delta uf lf = some tgt -> M.delta ub lb = some tgt -> False := by
          intro uf ub lf lb huf1 huf2 hub1 hub2 hdf hdb
          cases find_anpma_branch_raw (M := M) fBranches brPre brPost (base + 1) uf
              hbr_pre_len hbr_st huf1 (by rw [hbr.1, <- hend]; exact huf2) with
          | intro fu r1 => cases r1 with | intro chu r2 => cases r2 with | intro cidu hcu =>
            have hle_end : cidu + chu.size <= endF := by rw [hbr.1, <- hend] at hcu; exact hcu.2.2.2.2
            cases botBranch with
            | none => rw [hsz, Nat.add_zero, <- Nat.add_assoc, <- hend] at hub2; exact Nat.not_lt_of_ge hub1 hub2
            | some bt =>
              have hub_lt : ub < endF + bt.size := by
                rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend] at hub2; exact hub2
              exact anpma_delta_disjoint_slices hcu.2.1 (anpmaSlice_bot_child hsl') hle_end
                hcu.2.2.1 hcu.2.2.2.1 hub1 hub_lt hdf hdb
        by_cases h10 : s1 = base
        . subst s1
          by_cases h20 : s2 = base
          . subst s2; refine And.intro rfl ?_
            cases lbl1 with
            | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd1; cases hd1
            | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd1; cases hd1
            | bot =>
              simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hd1
              cases lbl2 with
              | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd2; cases hd2
              | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd2; cases hd2
              | bot => rfl
              | funSym f2 =>
                simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd2
                cases botBranch with | none => cases hd1 | some _ =>
                  simp only [anpmaOptBotTarget] at hd1; cases hd1
                  have hbd := (compileANPMABranches_edges_spec fBranches (base + 1)).1 f2 _
                    (mem_of_assocLookup_eq_some hd2)
                  exact False.elim (Nat.lt_irrefl _ hbd.2)
            | funSym f1 =>
              simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd1
              cases lbl2 with
              | eqYes => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd2; cases hd2
              | eqNo => simp only [ANPMA.delta, ANPMA.deltaC, hhead] at hd2; cases hd2
              | bot =>
                simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hd2
                cases botBranch with | none => cases hd2 | some _ =>
                  simp only [anpmaOptBotTarget] at hd2; cases hd2
                  have hbd := (compileANPMABranches_edges_spec fBranches (base + 1)).1 f1 _
                    (mem_of_assocLookup_eq_some hd1)
                  exact False.elim (Nat.lt_irrefl _ hbd.2)
              | funSym f2 =>
                simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd2
                have hbd1 := (compileANPMABranches_edges_spec fBranches (base + 1)).1 f1 tgt
                  (mem_of_assocLookup_eq_some hd1)
                cases find_anpma_branch_nodup (M := M) fBranches brPre brPost (base + 1) tgt
                    hnd_fst hbr_pre_len hbr_st hbd1.1 (by rw [hbr.1, <- hend]; exact hbd1.2) with
                | intro f0 r1 => cases r1 with | intro ch0 r2 => cases r2 with | intro cid hc =>
                  have huniq_f : forall f,
                      assocLookup (compileANPMABranches (base + 1) fBranches).1 f = some tgt -> f = f0 := by
                    intro f hf
                    cases hc.2.2.2.2.2.2 f tgt hf with
                    | inl h => exact h
                    | inr hex =>
                      cases hex with | intro ch' hch' =>
                        cases hch'.2 with
                        | inl hle1 =>
                          have hlt1 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (anpmaTree_size_pos ch')) hle1
                          exact False.elim (Nat.not_lt_of_ge hc.2.2.1 hlt1)
                        | inr hle2 => exact False.elim (Nat.not_lt_of_ge hle2 hc.2.2.2.1)
                  rw [huniq_f f1 hd1, huniq_f f2 hd2]
          . exact False.elim (h_no_head s2 lbl2 lbl1 (Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)) hs2b hd1 hd2)
        . have hs1_gt : base + 1 <= s1 := Nat.lt_of_le_of_ne hs1a (fun h => h10 h.symm)
          by_cases h20 : s2 = base
          . subst h20; exact False.elim (h_no_head s1 lbl1 lbl2 hs1_gt hs1b hd2 hd1)
          . have hs2_gt : base + 1 <= s2 := Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)
            cases Nat.lt_or_ge s1 endF with
            | inl h1f =>
              cases Nat.lt_or_ge s2 endF with
              | inl h2f =>
                cases find_anpma_branch_nodup (M := M) fBranches brPre brPost (base + 1) s1
                    hnd_fst hbr_pre_len hbr_st hs1_gt (by rw [hbr.1, <- hend]; exact h1f) with
                | intro f1 r1 => cases r1 with | intro ch1 r2 => cases r2 with | intro c1 h1 =>
                  cases find_anpma_branch_nodup (M := M) fBranches brPre brPost (base + 1) s2
                      hnd_fst hbr_pre_len hbr_st hs2_gt (by rw [hbr.1, <- hend]; exact h2f) with
                  | intro f2 r3 => cases r3 with | intro ch2 r4 => cases r4 with | intro c2 h2 =>
                    cases h1.2.2.2.2.2.2 f2 c2 h2.2.2.2.2.2.1 with
                    | inl hfeq =>
                      subst hfeq
                      have hc_eq : c1 = c2 := Option.some.inj (h1.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.1); subst hc_eq
                      have hch_eq : ch1 = ch2 := Option.some.inj
                        ((assocLookup_eq_some_of_nodup hnd_fst h1.1).symm.trans
                          (assocLookup_eq_some_of_nodup hnd_fst h2.1))
                      subst hch_eq
                      exact ihF f2 ch1 h1.1 c1 s1 s2 tgt lbl1 lbl2 h1.2.1 (hnd_ch f2 ch1 h1.1)
                        h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1 hd1 hd2
                    | inr hex =>
                      cases hex with | intro ch' hch' =>
                        have hcheq : ch2 = ch' := Option.some.inj
                          ((assocLookup_eq_some_of_nodup hnd_fst h2.1).symm.trans
                            (assocLookup_eq_some_of_nodup hnd_fst hch'.1))
                        subst hcheq
                        cases hch'.2 with
                        | inl hle1 =>
                          exact False.elim (anpma_delta_disjoint_slices h2.2.1 h1.2.1 hle1
                            h2.2.2.1 h2.2.2.2.1 h1.2.2.1 h1.2.2.2.1 hd2 hd1)
                        | inr hle2 =>
                          exact False.elim (anpma_delta_disjoint_slices h1.2.1 h2.2.1 hle2
                            h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1 hd1 hd2)
              | inr h2b => exact False.elim (h_f_vs_bot s1 s2 lbl1 lbl2 hs1_gt h1f h2b hs2b hd1 hd2)
            | inr h1b =>
              cases Nat.lt_or_ge s2 endF with
              | inl h2f => exact False.elim (h_f_vs_bot s2 s1 lbl2 lbl1 hs2_gt h2f h1b hs1b hd2 hd1)
              | inr h2b =>
                cases botBranch with
                | none =>
                  rw [hsz, Nat.add_zero, <- Nat.add_assoc, <- hend] at hs1b
                  exact False.elim (Nat.not_lt_of_ge h1b hs1b)
                | some bt =>
                  have h1lt : s1 < endF + bt.size := by
                    rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend] at hs1b; exact hs1b
                  have h2lt : s2 < endF + bt.size := by
                    rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc, <- hend] at hs2b; exact hs2b
                  exact ihBot bt rfl endF s1 s2 tgt lbl1 lbl2 (anpmaSlice_bot_child hsl') (hnd_bot bt rfl)
                    h1b h1lt h2b h2lt hd1 hd2
  . intro pr eqB neqB ihEq ihNeq base s1 s2 tgt lbl1 lbl2 hsl hnd hs1a hs1b hs2a hs2b hd1 hd2
    cases hnd with | consNode _ _ _ hndE hndN =>
      have hhead := anpmaSlice_cons_head hsl
      have hsz : (ANPMATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
      have h_head_vs_tail : forall (u : Nat) (lu lh : ANPMALabel F),
          base + 1 <= u -> u < base + (ANPMATree.consNode pr eqB neqB).size ->
          M.delta base lh = some tgt -> M.delta u lu = some tgt -> False := by
        intro u lu lh hu1 hu2 hdh hdu
        cases Nat.lt_or_ge u (base + 1 + eqB.size) with
        | inl hu_eq =>
          have hbd := anpma_delta_bounds_of_slice eqB (base + 1) u tgt lu (anpmaSlice_eq_child hsl) hu1 hu_eq hdu
          cases lh with
          | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hdh; cases hdh
          | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hdh; cases hdh
          | eqYes =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, ite_true] at hdh; cases hdh
            exact Nat.not_lt_of_ge hu1 hbd.1
          | eqNo =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, Bool.false_eq_true, ite_false] at hdh; cases hdh
            exact Nat.lt_irrefl _ hbd.2
        | inr hu_neq =>
          have hu_lt : u < base + 1 + eqB.size + neqB.size := by
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hu2; exact hu2
          have hbd := anpma_delta_bounds_of_slice neqB (base + 1 + eqB.size) u tgt lu
            (anpmaSlice_neq_child hsl) hu_neq hu_lt hdu
          cases lh with
          | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hdh; cases hdh
          | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hdh; cases hdh
          | eqYes =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, ite_true] at hdh; cases hdh
            exact Nat.not_lt_of_ge (Nat.le_trans
              (Nat.le_of_lt (Nat.lt_add_of_pos_right (anpmaTree_size_pos eqB))) hu_neq) hbd.1
          | eqNo =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, Bool.false_eq_true, ite_false] at hdh; cases hdh
            exact Nat.not_lt_of_ge hu_neq hbd.1
      by_cases h10 : s1 = base
      . subst s1
        by_cases h20 : s2 = base
        . subst s2; refine And.intro rfl ?_
          cases lbl1 with
          | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd1; cases hd1
          | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hd1; cases hd1
          | eqYes =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, ite_true] at hd1
            cases lbl2 with
            | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd2; cases hd2
            | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hd2; cases hd2
            | eqYes => rfl
            | eqNo =>
              simp only [ANPMA.delta, ANPMA.deltaC, hhead, Bool.false_eq_true, ite_false] at hd2
              have heq : base + 1 = base + 1 + eqB.size := (Option.some.inj hd1).trans (Option.some.inj hd2).symm
              have hlt := Nat.lt_add_of_pos_right (n := base + 1) (anpmaTree_size_pos eqB); rw [<- heq] at hlt
              exact False.elim (Nat.lt_irrefl _ hlt)
          | eqNo =>
            simp only [ANPMA.delta, ANPMA.deltaC, hhead, Bool.false_eq_true, ite_false] at hd1
            cases lbl2 with
            | funSym _ => simp only [ANPMA.delta, ANPMA.deltaM_f, hhead] at hd2; cases hd2
            | bot => simp only [ANPMA.delta, ANPMA.deltaM_bot, hhead] at hd2; cases hd2
            | eqNo => rfl
            | eqYes =>
              simp only [ANPMA.delta, ANPMA.deltaC, hhead, ite_true] at hd2
              have heq : base + 1 = base + 1 + eqB.size := (Option.some.inj hd2).trans (Option.some.inj hd1).symm
              have hlt := Nat.lt_add_of_pos_right (n := base + 1) (anpmaTree_size_pos eqB); rw [<- heq] at hlt
              exact False.elim (Nat.lt_irrefl _ hlt)
        . exact False.elim (h_head_vs_tail s2 lbl2 lbl1 (Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)) hs2b hd1 hd2)
      . have hs1_gt : base + 1 <= s1 := Nat.lt_of_le_of_ne hs1a (fun h => h10 h.symm)
        by_cases h20 : s2 = base
        . subst h20; exact False.elim (h_head_vs_tail s1 lbl1 lbl2 hs1_gt hs1b hd2 hd1)
        . have hs2_gt : base + 1 <= s2 := Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)
          cases Nat.lt_or_ge s1 (base + 1 + eqB.size) with
          | inl h1e =>
            cases Nat.lt_or_ge s2 (base + 1 + eqB.size) with
            | inl h2e =>
              exact ihEq (base + 1) s1 s2 tgt lbl1 lbl2 (anpmaSlice_eq_child hsl) hndE
                hs1_gt h1e hs2_gt h2e hd1 hd2
            | inr h2n =>
              have h2n_lt : s2 < base + 1 + eqB.size + neqB.size := by
                rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2b; exact hs2b
              exact False.elim (anpma_delta_disjoint_slices (anpmaSlice_eq_child hsl) (anpmaSlice_neq_child hsl)
                (Nat.le_refl _) hs1_gt h1e h2n h2n_lt hd1 hd2)
          | inr h1n =>
            have h1n_lt : s1 < base + 1 + eqB.size + neqB.size := by
              rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs1b; exact hs1b
            cases Nat.lt_or_ge s2 (base + 1 + eqB.size) with
            | inl h2e =>
              exact False.elim (anpma_delta_disjoint_slices (anpmaSlice_eq_child hsl) (anpmaSlice_neq_child hsl)
                (Nat.le_refl _) hs2_gt h2e h1n h1n_lt hd2 hd1)
            | inr h2n =>
              have h2n_lt : s2 < base + 1 + eqB.size + neqB.size := by
                rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2b; exact hs2b
              exact ihNeq (base + 1 + eqB.size) s1 s2 tgt lbl1 lbl2 (anpmaSlice_neq_child hsl) hndN
                h1n h1n_lt h2n h2n_lt hd1 hd2

/-- Every match-rooted compiled `ANPMATree` with `ANPMATreeNodupBranches` satisfies `ANPMA.IsTree`
(including `0 in statesM`). -/
theorem compileANPMA_isTree {F V I : Type} [DecidableEq F] {tree : ANPMATree F V I}
    (hnd : ANPMATreeNodupBranches tree)
    (hmatchRoot : Exists fun pos => Exists fun fb => Exists fun bb => tree = .matchNode pos fb bb) :
    (compileANPMA tree).IsTree := by
  have hlen : (compileANPMA tree).states.length = tree.size := length_compileANPMATree tree 0
  have hpos : 0 < (compileANPMA tree).states.length := by rw [hlen]; exact anpmaTree_size_pos tree
  have h0M : Membership.mem (compileANPMA tree).statesM 0 := by
    cases hmatchRoot with | intro pos r1 => cases r1 with | intro fb r2 => cases r2 with | intro bb heq =>
      subst heq
      have hhead := anpmaSlice_match_head (anpmaSlice_root (.matchNode pos fb bb))
      exact List.mem_filter.mpr (And.intro (List.mem_range.mpr hpos) (by
        change (match (compileANPMATree 0 (.matchNode pos fb bb))[0]? with
          | some (.matchSt _ _ _) => true | _ => false) = true
        rw [hhead]))
  refine And.intro hpos (And.intro h0M (And.intro ?_ (And.intro ?_ ?_)))
  . intro s lbl tgt hd; have hs_lt := anpma_delta_src_lt hd
    have hbd := anpma_delta_bounds_of_slice (M := compileANPMA tree) tree 0 s tgt lbl
      (anpmaSlice_root tree) (Nat.zero_le s) (by rw [Nat.zero_add, <- hlen]; exact hs_lt) hd
    rw [Nat.zero_add, <- hlen] at hbd; exact And.intro hs_lt hbd.2
  . intro s1 s2 lbl1 lbl2 tgt hd1 hd2
    have hs1 := anpma_delta_src_lt hd1; have hs2 := anpma_delta_src_lt hd2
    exact anpma_slice_delta_inj (M := compileANPMA tree) tree 0 s1 s2 tgt lbl1 lbl2
      (anpmaSlice_root tree) hnd (Nat.zero_le s1) (by rw [Nat.zero_add, <- hlen]; exact hs1)
      (Nat.zero_le s2) (by rw [Nat.zero_add, <- hlen]; exact hs2) hd1 hd2
  . intro s lbl hd; have hs_lt := anpma_delta_src_lt hd
    have hbd := anpma_delta_bounds_of_slice (M := compileANPMA tree) tree 0 s 0 lbl
      (anpmaSlice_root tree) (Nat.zero_le s) (by rw [Nat.zero_add, <- hlen]; exact hs_lt) hd
    exact Nat.not_lt_zero s hbd.1

/-- Exact combined simulation of `evalANPMAWithDepthFrom` and `evalANPMATreeWithDepth` on any slice. -/
theorem evalANPMAWithDepth_slice_eq {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) (t : Term F W) :
    forall (tree : ANPMATree F V I) (base : Nat),
      ANPMASliceMatchesTree M.states base tree ->
      evalANPMAWithDepthFrom M hord t base = evalANPMATreeWithDepth tree t := by
  intro tree
  refine ANPMATree.ind (P := fun tr =>
    forall base, ANPMASliceMatchesTree M.states base tr ->
      evalANPMAWithDepthFrom M hord t base = evalANPMATreeWithDepth tr t) ?_ ?_ ?_ tree
  . intro pats base hsl
    have hget := getElem?_of_anpmaSlice hsl (k := 0) (by simp [compileANPMATree])
    rw [Nat.add_zero] at hget; simp only [compileANPMATree, List.getElem_cons_zero] at hget
    exact (evalANPMAWithDepthFrom_final hord t hget).trans (evalANPMATreeWithDepth_final pats t).symm
  . intro pos fBranches botBranch ihF ihBot base hsl
    have hhead := anpmaSlice_match_head hsl
    cases hsl with | intro pre r => cases r with | intro post hp =>
      have hsl' : ANPMASliceMatchesTree M.states base (.matchNode pos fBranches botBranch) :=
        Exists.intro pre (Exists.intro post hp)
      let comp := compileANPMABranches (base + 1) fBranches
      have hbr_sl := slice_of_compileANPMABranches (states := M.states)
        (pre := pre ++ [.matchSt pos comp.1 (anpmaOptBotTarget comp.2.2 botBranch)])
        (post := anpmaOptCompiledStates comp.2.2 botBranch ++ post)
        (nid := base + 1) (fBranches := fBranches) (by simp [List.length_append, hp.1])
        (by rw [hp.2, compileANPMATree_match_eq]; simp only [comp, List.append_assoc])
      cases hhd : termHeadFun? t pos with
      | none =>
        rw [evalANPMAWithDepthFrom_match_head_none hord t hhead hhd,
          evalANPMATreeWithDepth_match_head_none pos fBranches botBranch t hhd]
        cases botBranch with
        | none => rfl
        | some bt =>
          dsimp only [anpmaOptBotTarget]
          rw [ihBot bt rfl comp.2.2 (anpmaSlice_bot_child hsl')]
      | some f =>
        cases hlu : assocLookup fBranches f with
        | some ch =>
          cases hbr_sl.1 f ch hlu with | intro cid hcid =>
            rw [evalANPMAWithDepthFrom_match_edge_some hord t hhead hhd hcid.1,
              evalANPMATreeWithDepth_match_edge_some hhd hlu,
              ihF f ch (mem_of_assocLookup_eq_some hlu) cid hcid.2]
        | none =>
          have hlu_c : assocLookup comp.1 f = none := by
            cases hc : assocLookup comp.1 f with
            | none => rfl
            | some cid => cases hbr_sl.2 f cid hc with | intro ch hch => rw [hlu] at hch; cases hch.1
          rw [evalANPMAWithDepthFrom_match_edge_none hord t hhead hhd hlu_c,
            evalANPMATreeWithDepth_match_edge_none hhd hlu]
          cases botBranch with
          | none => rfl
          | some bt =>
            dsimp only [anpmaOptBotTarget]
            rw [ihBot bt rfl comp.2.2 (anpmaSlice_bot_child hsl')]
  . intro pr eqB neqB ihEq ihNeq base hsl
    have hhead := anpmaSlice_cons_head hsl
    rw [evalANPMATreeWithDepth_cons]
    cases hb : termSubtermEqB t pr.fst pr.snd with
    | true =>
      rw [evalANPMAWithDepthFrom_cons_eq hord t hhead hb, ihEq (base + 1) (anpmaSlice_eq_child hsl)]
      simp only [ite_true]
    | false =>
      rw [evalANPMAWithDepthFrom_cons_neq hord t hhead hb, ihNeq (base + 1 + eqB.size) (anpmaSlice_neq_child hsl)]
      simp only [Bool.false_eq_true, ite_false]

/-- Exact root simulation between `compileANPMA tree` and `evalANPMATree` / `evalDepthANPMATree`. -/
theorem matchANPMA_compile_eq {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : ANPMATree F V I) (t : Term F W) :
    matchANPMAFrom (compileANPMA tree) (compileANPMA_forwardOrdered tree) t 0 = evalANPMATree tree t /\
    evalDepthANPMAFrom (compileANPMA tree) (compileANPMA_forwardOrdered tree) t 0 = evalDepthANPMATree tree t := by
  have heq := evalANPMAWithDepth_slice_eq (compileANPMA_forwardOrdered tree) t tree 0 (anpmaSlice_root tree)
  exact And.intro (congrArg Prod.fst heq) (congrArg Prod.snd heq)

/-! ## Section 3: ANPMA Construction (`Alg. 6`), Termination, and Node Invariants -/

/-- Root precondition on non-linear pattern family `L` (`Def. 5.1` / `Sec. 5.1`): non-empty family
of well-arity non-variable patterns with unique indices. -/
def ANPMARootPrecond {F V I : Type} (ar : F -> Nat) (L : List (IndexedPattern F V I)) : Prop :=
  Not (L = []) /\
  (forall pr, Membership.mem L pr -> TermIsPattern pr.1 /\ pr.1.WellArity ar) /\
  (forall p q : IndexedPattern F V I, Membership.mem L p -> Membership.mem L q -> p.2 = q.2 -> p = q)

/-- All defined positions across the renamed linear patterns of `L`. -/
def anpmaAllPositions {F V I : Type} [DecidableEq V] (L : List (IndexedPattern F V I)) : List Pos :=
  patternsAllPositions ((renameIndexed L).map (fun r => (r.1.1, r.2)))

/-- All canonical consistency position pairs across the renamed partitions of `L`. -/
def anpmaAllPairs {F V I : Type} [DecidableEq V] (L : List (IndexedPattern F V I)) : List PosPair :=
  allPartitionPairs ((renameIndexed L).map (fun r => (r.1.2, r.2)))

/-- Active renamed patterns `L'_r` unifying with `pref` and consistent with `N` (`Alg. 6` line 2). -/
def anpmaActive {F I : Type} [DecidableEq F] (Lr : List (RenamedPattern F I))
    (pref : PrefTerm F) (N : List PosPair) : List (RenamedPattern F I) :=
  Lr.filter (fun r => prefUnifiesB r.1.1 pref && partConsistentWithN N r.1.2)

/-- Original indexed patterns corresponding to active renamed patterns `Lr'` (`Alg. 6` line 6). -/
def anpmaFinalPats {F V I : Type} [DecidableEq I]
    (L : List (IndexedPattern F V I)) (Lr' : List (RenamedPattern F I)) :
    List (IndexedPattern F V I) :=
  L.filter (fun orig => Lr'.any (fun r => r.2 == orig.2))

/-- Membership characterization of `anpmaFinalPats` under unique indices. -/
theorem mem_anpmaFinalPats_iff {F V I : Type} [DecidableEq V] [DecidableEq I]
    {L : List (IndexedPattern F V I)} {Lr' : List (RenamedPattern F I)}
    (huniq : forall p q : IndexedPattern F V I, Membership.mem L p -> Membership.mem L q -> p.2 = q.2 -> p = q)
    (hsub : forall r, Membership.mem Lr' r -> Membership.mem (renameIndexed L) r)
    (orig : IndexedPattern F V I) :
    Membership.mem (anpmaFinalPats L Lr') orig <->
      Membership.mem L orig /\ Membership.mem Lr' (renameTerm orig.1, orig.2) := by
  unfold anpmaFinalPats; simp only [List.mem_filter, List.any_eq_true, beq_iff_eq]
  constructor
  . intro h; refine And.intro h.1 ?_
    cases h.2 with | intro r hr =>
      have hr_ren := hsub r hr.1; simp only [renameIndexed, List.mem_map] at hr_ren
      cases hr_ren with | intro p0 hp0 =>
        have hp_eq : p0 = orig := huniq p0 orig hp0.1 h.1 (by rw [<- hp0.2] at hr; exact hr.2)
        subst hp_eq; rw [<- hp0.2] at hr; exact hr.1
  . intro h; exact And.intro h.1 (Exists.intro (renameTerm orig.1, orig.2) (And.intro h.2 rfl))

/-- Match worklist `work_F` (`Alg. 6` line 3, with optional non-function fringe pruning). -/
def anpmaWorkF {F I : Type} (Lr' : List (RenamedPattern F I)) (pref : PrefTerm F)
    (prune : Bool) : List Pos :=
  let fr := prefFringe pref
  if prune then fr.filter (fun p => Lr'.any (fun r => (termHeadFun? r.1.1 p).isSome)) else fr

/-- Every position in `anpmaWorkF Lr' pref prune` belongs to `prefFringe pref`. -/
theorem mem_prefFringe_of_mem_anpmaWorkF {F I : Type} {Lr' : List (RenamedPattern F I)}
    {pref : PrefTerm F} {prune : Bool} {p : Pos}
    (hp : Membership.mem (anpmaWorkF Lr' pref prune) p) : Membership.mem (prefFringe pref) p := by
  unfold anpmaWorkF at hp; cases prune with | false => exact hp | true => exact (List.mem_filter.mp hp).1

/-- Consistency worklist `work_C` (`Alg. 6` line 4): active partition pairs defined in `pref` outside `E`. -/
def anpmaWorkC {F I : Type} (Lr' : List (RenamedPattern F I)) (pref : PrefTerm F)
    (E : List PosPair) : List PosPair :=
  (dedupList (Lr'.flatMap (fun r => partitionPairs r.1.2))).filter
    (fun pr => (prefSubterm? pref pr.fst).isSome && (prefSubterm? pref pr.snd).isSome && !(E.elem pr))

/-- Membership characterization of `anpmaWorkC`. -/
theorem mem_anpmaWorkC_iff {F I : Type} {Lr' : List (RenamedPattern F I)}
    {pref : PrefTerm F} {E : List PosPair} {pr : PosPair} :
    Membership.mem (anpmaWorkC Lr' pref E) pr <->
      (Exists fun r : RenamedPattern F I => Membership.mem Lr' r /\ Membership.mem (partitionPairs r.1.2) pr) /\
      (prefSubterm? pref pr.fst).isSome = true /\ (prefSubterm? pref pr.snd).isSome = true /\
      Not (Membership.mem E pr) := by
  unfold anpmaWorkC; rw [List.mem_filter, mem_dedupList, List.mem_flatMap]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  . intro h
    exact And.intro h.1 (And.intro h.2.1.1 (And.intro h.2.1.2
      (fun hE => by rw [elem_eq_true_of_mem hE] at h; cases h.2.2)))
  . intro h; refine And.intro h.1 (And.intro (And.intro h.2.1 h.2.2.1) ?_)
    cases he : E.elem pr with | false => rfl | true => exact False.elim (h.2.2.2 (mem_of_elem_eq_true he))

/-- Every pair in `anpmaWorkC` lies in `anpmaAllPairs L`, is defined at both endpoints in `pref`,
and lies outside `E union N`. -/
theorem mem_anpmaWorkC_props {F V I : Type} [DecidableEq F] [DecidableEq V]
    {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {E N : List PosPair} {pr : PosPair}
    (h : Membership.mem (anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E) pr) :
    Membership.mem (anpmaAllPairs L) pr /\
    (prefSubterm? pref pr.fst).isSome = true /\ (prefSubterm? pref pr.snd).isSome = true /\
    Not (Membership.mem E pr) /\ Not (Membership.mem N pr) := by
  have hm := mem_anpmaWorkC_iff.mp h
  cases hm.1 with | intro r hr =>
    have hf := List.mem_filter.mp hr.1; simp only [Bool.and_eq_true] at hf
    refine And.intro ?_ (And.intro hm.2.1 (And.intro hm.2.2.1
      (And.intro hm.2.2.2 ((partConsistentWithN_iff N r.1.2).mp hf.2.2 pr hr.2))))
    unfold anpmaAllPairs allPartitionPairs; rw [mem_dedupList, List.mem_flatMap]
    exact Exists.intro (r.1.2, r.2) (And.intro (List.mem_map.mpr (Exists.intro r (And.intro hf.1 rfl))) hr.2)

/-- Validity of an ANPMA selection oracle `select : List Pos -> List PosPair -> Sum Pos PosPair`. -/
def ANPMASelectValid (select : List Pos -> List PosPair -> Sum Pos PosPair) : Prop :=
  forall (workF : List Pos) (workC : List PosPair), Not (workF = [] /\ workC = []) ->
    match select workF workC with
    | .inl p => Membership.mem workF p
    | .inr pr => Membership.mem workC pr

/-- Totalized ANPMA selector returning `select workF workC` when valid, else a deterministic fallback. -/
def safeSelectANPMA (select : List Pos -> List PosPair -> Sum Pos PosPair)
    (workF : List Pos) (workC : List PosPair) (hne : Not (workF = [] /\ workC = [])) :
    Sum Pos PosPair :=
  match select workF workC with
  | .inl p =>
      if Membership.mem workF p then .inl p
      else match workF with
        | q :: _ => .inl q
        | [] => match workC with | c :: _ => .inr c | [] => False.elim (hne (And.intro rfl rfl))
  | .inr pr =>
      if Membership.mem workC pr then .inr pr
      else match workC with
        | c :: _ => .inr c
        | [] => match workF with | q :: _ => .inl q | [] => False.elim (hne (And.intro rfl rfl))

/-- For any valid `select`, `safeSelectANPMA` agrees identically with `select`. -/
theorem safeSelectANPMA_eq_of_valid {select : List Pos -> List PosPair -> Sum Pos PosPair}
    (hsel : ANPMASelectValid select) {workF : List Pos} {workC : List PosPair}
    (hne : Not (workF = [] /\ workC = [])) :
    safeSelectANPMA select workF workC hne = select workF workC := by
  have hv := hsel workF workC hne; unfold safeSelectANPMA
  cases hs : select workF workC with
  | inl p => rw [hs] at hv; simp only [hv, ite_true]
  | inr pr => rw [hs] at hv; simp only [hv, ite_true]

/-- `safeSelectANPMA` always chooses a member of `workF` (`inl`) or `workC` (`inr`). -/
theorem safeSelectANPMA_mem (select : List Pos -> List PosPair -> Sum Pos PosPair)
    {workF : List Pos} {workC : List PosPair} (hne : Not (workF = [] /\ workC = [])) :
    match safeSelectANPMA select workF workC hne with
    | .inl p => Membership.mem workF p
    | .inr pr => Membership.mem workC pr := by
  unfold safeSelectANPMA
  cases select workF workC with
  | inl p =>
    by_cases hm : Membership.mem workF p
    . simp only [hm, ite_true]
    . simp only [hm, ite_false]
      cases workF with
      | cons _ _ => exact List.mem_cons_self
      | nil =>
        cases workC with
        | cons _ _ => exact List.mem_cons_self
        | nil => exact False.elim (hne (And.intro rfl rfl))
  | inr pr =>
    by_cases hm : Membership.mem workC pr
    . simp only [hm, ite_true]
    . simp only [hm, ite_false]
      cases workC with
      | cons _ _ => exact List.mem_cons_self
      | nil =>
        cases workF with
        | cons _ _ => exact List.mem_cons_self
        | nil => exact False.elim (hne (And.intro rfl rfl))

/-- Recursive `ANPMATree` constructor (`Alg. 6`) terminating via `pendingPosCount + pendingPairsCount`. -/
def constructANPMATreeAux {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I)) (Lr : List (RenamedPattern F I))
    (allPos : List Pos) (allPairs : List PosPair)
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (pref : PrefTerm F) (E N : List PosPair) : ANPMATree F V I :=
  let Lr' := anpmaActive Lr pref N
  let workF := anpmaWorkF Lr' pref prune
  let workC := anpmaWorkC Lr' pref E
  if Lr' = [] then
    .final (anpmaFinalPats L Lr')
  else if hwork : workF = [] /\ workC = [] then
    .final (anpmaFinalPats L Lr')
  else
    match safeSelectANPMA select workF workC hwork with
    | .inl pos =>
        if hpos : Membership.mem allPos pos then
          match hsub : prefSubterm? pref pos with
          | some (.var _) =>
              let fs := dedupList (Lr'.filterMap (fun r => termHeadFun? r.1.1 pos))
              let fBranches := fs.attach.map (fun x =>
                let f := x.1
                let prefF := prefReplace pref pos (.app f (prefVars pos (ar f)))
                have hlt_pos : pendingPosCount allPos prefF < pendingPosCount allPos pref :=
                  pendingPosCount_replace_app_lt allPos pref hpos hsub
                have : pendingPosCount allPos prefF + pendingPairsCount allPairs E N <
                    pendingPosCount allPos pref + pendingPairsCount allPairs E N :=
                  Nat.add_lt_add_right hlt_pos _
                (f, constructANPMATreeAux ar L Lr allPos allPairs select prune prefF E N))
              let botBranch :=
                if Lr'.any (fun r => hasVarPrefixB r.1.1 pos) then
                  let prefBot := prefReplace pref pos (.bot pos fs)
                  have hlt_bot : pendingPosCount allPos prefBot < pendingPosCount allPos pref :=
                    pendingPosCount_replace_bot_lt allPos pref hpos hsub
                  have : pendingPosCount allPos prefBot + pendingPairsCount allPairs E N <
                      pendingPosCount allPos pref + pendingPairsCount allPairs E N :=
                    Nat.add_lt_add_right hlt_bot _
                  some (constructANPMATreeAux ar L Lr allPos allPairs select prune prefBot E N)
                else none
              .matchNode pos fBranches botBranch
          | _ => .final (anpmaFinalPats L Lr')
        else .final (anpmaFinalPats L Lr')
    | .inr pr =>
        if hpr : Membership.mem allPairs pr /\ Not (Membership.mem E pr) /\ Not (Membership.mem N pr) then
          have hltE : pendingPairsCount allPairs (pr :: E) N < pendingPairsCount allPairs E N :=
            pendingPairsCount_cons_E_lt allPairs E N hpr.1 hpr.2.1 hpr.2.2
          have hltN : pendingPairsCount allPairs E (pr :: N) < pendingPairsCount allPairs E N :=
            pendingPairsCount_cons_N_lt allPairs E N hpr.1 hpr.2.1 hpr.2.2
          have : pendingPosCount allPos pref + pendingPairsCount allPairs (pr :: E) N <
              pendingPosCount allPos pref + pendingPairsCount allPairs E N := Nat.add_lt_add_left hltE _
          have : pendingPosCount allPos pref + pendingPairsCount allPairs E (pr :: N) <
              pendingPosCount allPos pref + pendingPairsCount allPairs E N := Nat.add_lt_add_left hltN _
          .consNode pr
            (constructANPMATreeAux ar L Lr allPos allPairs select prune pref (pr :: E) N)
            (constructANPMATreeAux ar L Lr allPos allPairs select prune pref E (pr :: N))
        else .final (anpmaFinalPats L Lr')
termination_by pendingPosCount allPos pref + pendingPairsCount allPairs E N

/-- Construct an `ANPMATree` from non-linear patterns `L` starting at `(.var [], [], [])`. -/
def constructANPMATree {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I))
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool) : ANPMATree F V I :=
  constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
    select prune (.var []) [] []

/-- Construct a literal `Def. 5.1` finite-state `ANPMA` (`Alg. 6`). -/
def constructANPMA {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I))
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool) : ANPMA F V I :=
  compileANPMA (constructANPMATree ar L select prune)

/-- Evaluate the constructed `ANPMA` for `L`, `select`, and `prune` on `t` (`Alg. 5` + `Alg. 6`). -/
def matchANPMA {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I))
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (t : Term F W) : List (IndexedPattern F V I) :=
  let tree := constructANPMATree ar L select prune
  matchANPMAFrom (compileANPMA tree) (compileANPMA_forwardOrdered tree) t 0

/-- Structurally recursive fuel-bounded twin of `constructANPMATreeAux` for kernel reduction on examples. -/
def constructANPMATreeFuel {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I)) (Lr : List (RenamedPattern F I))
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (pref : PrefTerm F) (E N : List PosPair) : Nat -> ANPMATree F V I
  | 0 => .final (anpmaFinalPats L (anpmaActive Lr pref N))
  | fuel + 1 =>
      let Lr' := anpmaActive Lr pref N
      let workF := anpmaWorkF Lr' pref prune
      let workC := anpmaWorkC Lr' pref E
      if Lr' = [] then .final (anpmaFinalPats L Lr')
      else if hwork : workF = [] /\ workC = [] then .final (anpmaFinalPats L Lr')
      else
        match safeSelectANPMA select workF workC hwork with
        | .inl pos =>
            let fs := dedupList (Lr'.filterMap (fun r => termHeadFun? r.1.1 pos))
            let fBranches := fs.map (fun f =>
              (f, constructANPMATreeFuel ar L Lr select prune
                (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N fuel))
            let botBranch :=
              if Lr'.any (fun r => hasVarPrefixB r.1.1 pos) then
                some (constructANPMATreeFuel ar L Lr select prune
                  (prefReplace pref pos (.bot pos fs)) E N fuel)
              else none
            .matchNode pos fBranches botBranch
        | .inr pr =>
            .consNode pr
              (constructANPMATreeFuel ar L Lr select prune pref (pr :: E) N fuel)
              (constructANPMATreeFuel ar L Lr select prune pref E (pr :: N) fuel)

/-- Structural invariant characterizing every subtree generated by `constructANPMATreeAux`. -/
inductive ValidANPMANode {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I)) (prune : Bool) :
    PrefTerm F -> List PosPair -> List PosPair -> ANPMATree F V I -> Prop where
  -- Final leaf when active set is empty or both worklists are empty.
  | final_leaf (pref : PrefTerm F) (E N : List PosPair)
      (hstop : anpmaActive (renameIndexed L) pref N = [] \/
        (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] /\
         anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E = [])) :
      ValidANPMANode ar L prune pref E N
        (.final (anpmaFinalPats L (anpmaActive (renameIndexed L) pref N)))
  -- Match node branching on head symbols and optional ancestor-variable `bot` fallback.
  | match_node (pref : PrefTerm F) (E N : List PosPair) (pos vp : Pos)
      (fBranches : List (Prod F (ANPMATree F V I))) (botBranch : Option (ANPMATree F V I))
      (hlr : Not (anpmaActive (renameIndexed L) pref N = []))
      (hpos : Membership.mem (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune) pos)
      (hvar : prefSubterm? pref pos = some (.var vp))
      (hfs : fBranches.map Prod.fst =
        dedupList ((anpmaActive (renameIndexed L) pref N).filterMap (fun r => termHeadFun? r.1.1 pos)))
      (hf_valid : forall f child, Membership.mem fBranches (f, child) ->
        ValidANPMANode ar L prune (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N child)
      (hbot_isSome : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true ->
        botBranch.isSome = true)
      (hbot_some : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true ->
        forall bt, botBranch = some bt ->
          ValidANPMANode ar L prune (prefReplace pref pos (.bot pos (fBranches.map Prod.fst))) E N bt)
      (hbot_none : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = false ->
        botBranch = none) :
      ValidANPMANode ar L prune pref E N (.matchNode pos fBranches botBranch)
  -- Consistency check node picking `pr in anpmaWorkC`.
  | cons_node (pref : PrefTerm F) (E N : List PosPair) (pr : PosPair) (eqB neqB : ANPMATree F V I)
      (hlr : Not (anpmaActive (renameIndexed L) pref N = []))
      (hpr : Membership.mem (anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E) pr)
      (heq : ValidANPMANode ar L prune pref (pr :: E) N eqB)
      (hneq : ValidANPMANode ar L prune pref E (pr :: N) neqB) :
      ValidANPMANode ar L prune pref E N (.consNode pr eqB neqB)

/-- Every `ValidANPMANode` has duplicate-free function edges (`ANPMATreeNodupBranches`). -/
theorem validANPMANode_nodupBranches {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {tree : ANPMATree F V I}
    (hv : ValidANPMANode ar L prune pref E N tree) : ANPMATreeNodupBranches tree := by
  induction hv with
  | final_leaf _ _ _ _ => exact ANPMATreeNodupBranches.final _
  | match_node pref E N pos vp fBranches botBranch _ _ _ hfs _ _ _ hbot_none ihF ihBot =>
    refine ANPMATreeNodupBranches.matchNode pos fBranches botBranch
      (by rw [hfs]; exact nodup_dedupList _) ihF (fun bt hbt => ?_)
    cases hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
    | true => exact ihBot hany bt hbt
    | false => rw [hbot_none hany] at hbt; cases hbt
  | cons_node _ _ _ pr eqB neqB _ _ _ _ ihEq ihNeq =>
    exact ANPMATreeNodupBranches.consNode pr eqB neqB ihEq ihNeq

/-- Prefix/arity/BotNoHead node invariant preserved across all recursive calls of `Alg. 6`. -/
def ANPMANodeProps {F V I : Type} [DecidableEq F] [DecidableEq V] (ar : F -> Nat)
    (L : List (IndexedPattern F V I)) (pref : PrefTerm F) (N : List PosPair) : Prop :=
  PrefTerm.WellArity ar pref /\
  (forall p, Membership.mem (prefFringe pref) p -> Membership.mem (anpmaAllPositions L) p) /\
  (forall r p q fs, Membership.mem (anpmaActive (renameIndexed L) pref N) r ->
    prefSubterm? pref p = some (.bot q fs) -> termHeadFun? r.1.1 p = none)

/-- Root `(.var [], [])` satisfies `ANPMANodeProps` under `ANPMARootPrecond ar L`. -/
theorem anpmaNodeProps_root {F V I : Type} [DecidableEq F] [DecidableEq V] {ar : F -> Nat}
    {L : List (IndexedPattern F V I)} (hroot : ANPMARootPrecond ar L) :
    ANPMANodeProps ar L (.var []) [] := by
  refine And.intro (PrefTerm.WellArity.var []) (And.intro ?_ (fun _ p _ _ _ hbot => by cases p <;> cases hbot))
  intro p hp; simp only [prefFringe, List.mem_singleton] at hp; subst hp
  cases L with
  | nil => exact False.elim (hroot.1 rfl)
  | cons pr rest =>
    unfold anpmaAllPositions patternsAllPositions; rw [mem_dedupList, List.mem_flatMap]
    refine Exists.intro ((renameTerm pr.1).1, pr.2) (And.intro ?_ ((mem_termPositions_iff _ []).mpr rfl))
    simp only [renameIndexed, List.mem_map]
    exact Exists.intro (renameTerm pr.1, pr.2) (And.intro (Exists.intro pr (And.intro List.mem_cons_self rfl)) rfl)

/-- Stepping via an `f`-branch preserves `ANPMANodeProps`. -/
theorem anpmaNodeProps_step_app {F V I : Type} [DecidableEq F] [DecidableEq V] {ar : F -> Nat}
    {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {N : List PosPair} {pos vp : Pos} {f : F}
    (hroot : ANPMARootPrecond ar L) (hprops : ANPMANodeProps ar L pref N)
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hf : Membership.mem (dedupList ((anpmaActive (renameIndexed L) pref N).filterMap
      (fun r => termHeadFun? r.1.1 pos))) f) :
    ANPMANodeProps ar L (prefReplace pref pos (.app f (prefVars pos (ar f)))) N := by
  let pref' := prefReplace pref pos (.app f (prefVars pos (ar f)))
  rw [mem_dedupList, List.mem_filterMap] at hf
  cases hf with | intro r0 hr0 =>
    have hr0_f := List.mem_filter.mp hr0.1
    have hr0_ren := hr0_f.1; simp only [renameIndexed, List.mem_map] at hr0_ren
    cases hr0_ren with | intro orig0 horig0 =>
      have hr0_well : r0.1.1.WellArity ar := by
        rw [<- horig0.2]; exact rename1_wellArity [] (hroot.2.1 orig0 horig0.1).2
      refine And.intro (prefReplace_wellArity hprops.1
          (PrefTerm.WellArity.app (prefVars_length pos (ar f)) (prefVars_wellArity ar pos (ar f))))
        (And.intro ?_ ?_)
      . intro p hp
        cases (mem_prefFringe_iff pref' p).mp hp with | intro q hq =>
          cases prefSubterm?_of_replace_nonapp pref (.app f (prefVars pos (ar f))) hvar hq
              (fun _ _ h => by cases h) with
          | inr hsub_q => exact hprops.2.1 p ((mem_prefFringe_iff pref p).mpr (Exists.intro q hsub_q))
          | inl hex =>
            cases hex with | intro r hr =>
              have hp_eq := hr.1; have hsub_r := hr.2; subst hp_eq
              cases r with
              | nil => cases hsub_r
              | cons k r' =>
                simp only [prefSubterm?] at hsub_r
                cases hck : getChild1? (prefVars pos (ar f)) k with
                | none => rw [hck] at hsub_r; cases hsub_r
                | some c =>
                  rw [hck] at hsub_r
                  cases mem_prefVars_isVar (mem_of_getChild1?_eq_some hck) with | intro vp' hvp' =>
                    rw [hvp'] at hsub_r
                    have hr_nil : r' = [] := by cases r' with | nil => rfl | cons _ _ => cases hsub_r
                    subst hr_nil
                    have hbd := bounds_of_getChild1?_eq_some hck; rw [prefVars_length] at hbd
                    have hr0_sub : (termSubterm? r0.1.1 (pos ++ [k])).isSome = true := by
                      have hhd := hr0.2; simp only [termHeadFun?] at hhd
                      cases hts : termSubterm? r0.1.1 pos with
                      | none => rw [hts] at hhd; cases hhd
                      | some sub =>
                        rw [hts] at hhd
                        cases sub with
                        | var _ => cases hhd
                        | app g args =>
                          cases hhd
                          cases termSubterm?_wellArity hr0_well hts with | app hlen_a _ =>
                            cases getChild1?_of_bounds hbd.1 (by rw [hlen_a]; exact hbd.2) with | intro ch hch =>
                              have hsub_app := termSubterm?_append r0.1.1 pos [k]
                              rw [hts] at hsub_app; simp only [termSubterm?, hch] at hsub_app; rw [hsub_app]; rfl
                    unfold anpmaAllPositions patternsAllPositions; rw [mem_dedupList, List.mem_flatMap]
                    exact Exists.intro (r0.1.1, r0.2) (And.intro
                      (List.mem_map.mpr (Exists.intro r0 (And.intro hr0_f.1 rfl)))
                      ((mem_termPositions_iff r0.1.1 _).mpr hr0_sub))
      . intro r p q fs hr_act hbot
        have hr_f := List.mem_filter.mp hr_act; simp only [Bool.and_eq_true] at hr_f
        have hr_parent : Membership.mem (anpmaActive (renameIndexed L) pref N) r :=
          List.mem_filter.mpr (And.intro hr_f.1
            (by simp only [Bool.and_eq_true]; exact And.intro (prefUnifiesB_replace_mono hvar hr_f.2.1) hr_f.2.2))
        cases prefSubterm?_of_replace_nonapp pref (.app f (prefVars pos (ar f))) hvar hbot
            (fun _ _ h => by cases h) with
        | inr hbot_old => exact hprops.2.2 r p q fs hr_parent hbot_old
        | inl hex =>
          cases hex with | intro step hs =>
            cases step with
            | nil => cases hs.2
            | cons k rest =>
              have hsub_s := hs.2; simp only [prefSubterm?] at hsub_s
              cases hck : getChild1? (prefVars pos (ar f)) k with
              | none => rw [hck] at hsub_s; cases hsub_s
              | some c =>
                rw [hck] at hsub_s
                cases mem_prefVars_isVar (mem_of_getChild1?_eq_some hck) with | intro vp' hvp' =>
                  rw [hvp'] at hsub_s; cases rest <;> cases hsub_s

/-- Stepping via a `bot`-branch preserves `ANPMANodeProps`. -/
theorem anpmaNodeProps_step_bot {F V I : Type} [DecidableEq F] [DecidableEq V] {ar : F -> Nat}
    {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {N : List PosPair} {pos vp : Pos}
    (hprops : ANPMANodeProps ar L pref N) (hvar : prefSubterm? pref pos = some (.var vp)) :
    let fs := dedupList ((anpmaActive (renameIndexed L) pref N).filterMap (fun r => termHeadFun? r.1.1 pos))
    ANPMANodeProps ar L (prefReplace pref pos (.bot pos fs)) N := by
  dsimp only
  let fs := dedupList ((anpmaActive (renameIndexed L) pref N).filterMap (fun r => termHeadFun? r.1.1 pos))
  let pref' := prefReplace pref pos (.bot pos fs)
  refine And.intro (prefReplace_wellArity hprops.1 (PrefTerm.WellArity.bot pos fs)) (And.intro ?_ ?_)
  . intro p hp
    cases (mem_prefFringe_iff pref' p).mp hp with | intro q hq =>
      cases prefSubterm?_of_replace_nonapp pref (.bot pos fs) hvar hq (fun _ _ h => by cases h) with
      | inr hsub_old => exact hprops.2.1 p ((mem_prefFringe_iff pref p).mpr (Exists.intro q hsub_old))
      | inl hex => cases hex with | intro r hr => cases r <;> cases hr.2
  . intro r p q fs' hr_act hbot
    have hr_f := List.mem_filter.mp hr_act; simp only [Bool.and_eq_true] at hr_f
    have hr_parent : Membership.mem (anpmaActive (renameIndexed L) pref N) r :=
      List.mem_filter.mpr (And.intro hr_f.1
        (by simp only [Bool.and_eq_true]; exact And.intro (prefUnifiesB_replace_mono hvar hr_f.2.1) hr_f.2.2))
    cases prefSubterm?_of_replace_nonapp pref (.bot pos fs) hvar hbot (fun _ _ h => by cases h) with
    | inr hbot_old => exact hprops.2.2 r p q fs' hr_parent hbot_old
    | inl hex =>
      cases hex with | intro step hs =>
        cases step with
        | cons _ _ => cases hs.2
        | nil =>
          have hp_eq : p = pos := by rw [hs.1, List.append_nil]
          subst hp_eq
          cases hhd : termHeadFun? r.1.1 p with
          | none => rfl
          | some f =>
            have hf_mem : Membership.mem fs f := by
              unfold fs; rw [mem_dedupList, List.mem_filterMap]; exact Exists.intro r (And.intro hr_parent hhd)
            have hfalse := prefUnifiesB_false_of_bot_mem (prefSubterm?_replace_self (.bot p fs) hvar) hhd hf_mem
            rw [hfalse] at hr_f; cases hr_f.2.1

/-- Stepping via a consistency `neq` branch preserves `ANPMANodeProps`. -/
theorem anpmaNodeProps_step_neq {F V I : Type} [DecidableEq F] [DecidableEq V] {ar : F -> Nat}
    {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {N : List PosPair} (pr : PosPair)
    (hprops : ANPMANodeProps ar L pref N) : ANPMANodeProps ar L pref (pr :: N) := by
  refine And.intro hprops.1 (And.intro hprops.2.1 (fun r p q fs hr hbot => ?_))
  have hf := List.mem_filter.mp hr; simp only [Bool.and_eq_true] at hf
  have hcon : partConsistentWithN N r.1.2 = true :=
    (partConsistentWithN_iff N r.1.2).mpr (fun q' hq' hN =>
      (partConsistentWithN_iff (pr :: N) r.1.2).mp hf.2.2 q' hq' (List.mem_cons_of_mem pr hN))
  exact hprops.2.2 r p q fs (List.mem_filter.mpr
    (And.intro hf.1 (by simp only [Bool.and_eq_true]; exact And.intro hf.2.1 hcon))) hbot

/-- Every recursive call of `constructANPMATreeAux` satisfies `ValidANPMANode` and agrees with
`constructANPMATreeFuel` whenever `pendingPosCount + pendingPairsCount <= fuel`. -/
theorem constructANPMATreeAux_valid_and_fuel {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    forall (n : Nat) (pref : PrefTerm F) (E N : List PosPair),
      ANPMANodeProps ar L pref N ->
      pendingPosCount (anpmaAllPositions L) pref + pendingPairsCount (anpmaAllPairs L) E N <= n ->
      ValidANPMANode ar L prune pref E N
        (constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
          select prune pref E N) /\
      constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
          select prune pref E N =
        constructANPMATreeFuel ar L (renameIndexed L) select prune pref E N n := by
  intro n
  induction n with
  | zero =>
    intro pref E N hprops hle
    rw [constructANPMATreeAux.eq_def, constructANPMATreeFuel]; dsimp only
    by_cases hlr : anpmaActive (renameIndexed L) pref N = []
    . have hleaf := ValidANPMANode.final_leaf (ar := ar) (L := L) (prune := prune) pref E N (Or.inl hlr)
      rw [hlr] at hleaf; simp only [hlr, ite_true]; exact And.intro hleaf trivial
    . simp only [hlr, ite_false]
      by_cases hwork : anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] /\
          anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E = []
      . simp only [hwork]; exact And.intro (ValidANPMANode.final_leaf pref E N (Or.inr hwork)) rfl
      . have hsm := safeSelectANPMA_mem select hwork
        cases hsel : safeSelectANPMA select (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune)
            (anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E) hwork with
        | inl pos =>
          rw [hsel] at hsm; have hfr := mem_prefFringe_of_mem_anpmaWorkF hsm
          cases (mem_prefFringe_iff pref pos).mp hfr with | intro vp hvar =>
            have hlt := Nat.add_lt_add_right (pendingPosCount_replace_bot_lt (anpmaAllPositions L) pref
              (hprops.2.1 pos hfr) hvar (fs := [])) (pendingPairsCount (anpmaAllPairs L) E N)
            exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
        | inr pr =>
          rw [hsel] at hsm; have hp := mem_anpmaWorkC_props hsm
          have hlt := Nat.add_lt_add_left (pendingPairsCount_cons_E_lt (anpmaAllPairs L) E N
            hp.1 hp.2.2.2.1 hp.2.2.2.2) (pendingPosCount (anpmaAllPositions L) pref)
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
  | succ k ih =>
    intro pref E N hprops hle
    rw [constructANPMATreeAux.eq_def, constructANPMATreeFuel]; dsimp only
    by_cases hlr : anpmaActive (renameIndexed L) pref N = []
    . have hleaf := ValidANPMANode.final_leaf (ar := ar) (L := L) (prune := prune) pref E N (Or.inl hlr)
      rw [hlr] at hleaf; simp only [hlr, ite_true]; exact And.intro hleaf trivial
    . simp only [hlr, ite_false]
      by_cases hwork : anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] /\
          anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E = []
      . simp only [hwork]; exact And.intro (ValidANPMANode.final_leaf pref E N (Or.inr hwork)) rfl
      . simp only [hwork, dite_false]
        have hsm := safeSelectANPMA_mem select hwork
        cases hsel : safeSelectANPMA select (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune)
            (anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E) hwork with
        | inl pos =>
          rw [hsel] at hsm; have hfr := mem_prefFringe_of_mem_anpmaWorkF hsm
          have hpos_all : Membership.mem (anpmaAllPositions L) pos := hprops.2.1 pos hfr
          cases (mem_prefFringe_iff pref pos).mp hfr with | intro vp hvar =>
            simp only [hpos_all, dite_true]
            split
            . next vp' hsub =>
              rw [hvar] at hsub; cases hsub
              let fs := dedupList ((anpmaActive (renameIndexed L) pref N).filterMap (fun r => termHeadFun? r.1.1 pos))
              have hbr_eq : fs.attach.map (fun x =>
                  (x.1, constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
                    select prune (prefReplace pref pos (.app x.1 (prefVars pos (ar x.1)))) E N)) =
                  fs.map (fun f => (f, constructANPMATreeFuel ar L (renameIndexed L) select prune
                    (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N k)) := by
                have hgen : forall (xs : List F) (hxs : forall f, Membership.mem xs f -> Membership.mem fs f),
                    xs.attach.map (fun x =>
                      (x.1, constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
                        select prune (prefReplace pref pos (.app x.1 (prefVars pos (ar x.1)))) E N)) =
                    xs.map (fun f => (f, constructANPMATreeFuel ar L (renameIndexed L) select prune
                      (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N k)) := by
                  intro xs hxs
                  induction xs with
                  | nil => rfl
                  | cons f rest ihr =>
                    have hlt := Nat.add_lt_add_right (pendingPosCount_replace_app_lt (anpmaAllPositions L) pref
                      hpos_all hvar (f := f) (args := prefVars pos (ar f))) (pendingPairsCount (anpmaAllPairs L) E N)
                    have hih_f := ih (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N
                      (anpmaNodeProps_step_app hroot hprops hvar (hxs f List.mem_cons_self))
                      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))
                    have htail := ihr (fun g hg => hxs g (List.mem_cons_of_mem f hg))
                    simp only [List.attach_cons, List.map_cons, List.map_map]
                    change (f, constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
                      select prune (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N) ::
                      rest.attach.map (fun x => (x.1, constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L)
                        (anpmaAllPairs L) select prune
                        (prefReplace pref pos (.app x.1 (prefVars pos (ar x.1)))) E N)) = _
                    rw [hih_f.2, htail]
                exact hgen fs (fun _ h => h)
              have hmap_fst : (fs.attach.map (fun x =>
                  (x.1, constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
                    select prune (prefReplace pref pos (.app x.1 (prefVars pos (ar x.1)))) E N))).map Prod.fst =
                  fs := by
                rw [hbr_eq, List.map_map]; exact List.map_id fs
              have hbot_eq : (if (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) then
                  some (constructANPMATreeAux ar L (renameIndexed L) (anpmaAllPositions L) (anpmaAllPairs L)
                    select prune (prefReplace pref pos (.bot pos fs)) E N) else none) =
                  (if (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) then
                    some (constructANPMATreeFuel ar L (renameIndexed L) select prune
                      (prefReplace pref pos (.bot pos fs)) E N k) else none) := by
                cases hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
                | false => simp only [Bool.false_eq_true, ite_false]
                | true =>
                  simp only [ite_true]
                  have hlt := Nat.add_lt_add_right (pendingPosCount_replace_bot_lt (anpmaAllPositions L) pref
                    hpos_all hvar (fs := fs)) (pendingPairsCount (anpmaAllPairs L) E N)
                  exact congrArg some (ih _ E N (anpmaNodeProps_step_bot hprops hvar)
                    (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))).2
              refine And.intro ?_ (by rw [hbr_eq, hbot_eq])
              refine ValidANPMANode.match_node pref E N pos vp _ _ hlr hsm hvar hmap_fst ?_ ?_ ?_ ?_
              . intro f ch hm
                simp only [List.mem_map, List.mem_attach] at hm
                cases hm with | intro x hx =>
                  have hfx : x.1 = f := (Prod.mk.inj hx.2).1
                  have hchx := (Prod.mk.inj hx.2).2; rw [<- hchx, <- hfx]
                  have hlt := Nat.add_lt_add_right (pendingPosCount_replace_app_lt (anpmaAllPositions L) pref
                    hpos_all hvar (f := x.1) (args := prefVars pos (ar x.1))) (pendingPairsCount (anpmaAllPairs L) E N)
                  exact (ih _ E N (anpmaNodeProps_step_app hroot hprops hvar x.2)
                    (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))).1
              . intro hany; simp only [hany, ite_true, Option.isSome_some]
              . intro hany bt hbt; simp only [hany, ite_true] at hbt; cases hbt; rw [hmap_fst]
                have hlt := Nat.add_lt_add_right (pendingPosCount_replace_bot_lt (anpmaAllPositions L) pref
                  hpos_all hvar (fs := fs)) (pendingPairsCount (anpmaAllPairs L) E N)
                exact (ih _ E N (anpmaNodeProps_step_bot hprops hvar)
                  (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))).1
              . intro hno; simp only [hno, Bool.false_eq_true, ite_false]
            . next hsub => exact False.elim (hsub vp hvar)
        | inr pr =>
          rw [hsel] at hsm; have hp := mem_anpmaWorkC_props hsm
          have hpr_ok : Membership.mem (anpmaAllPairs L) pr /\
              Not (Membership.mem E pr) /\ Not (Membership.mem N pr) :=
            And.intro hp.1 (And.intro hp.2.2.2.1 hp.2.2.2.2)
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hpr_ok)]
          have hltE := Nat.add_lt_add_left (pendingPairsCount_cons_E_lt (anpmaAllPairs L) E N
            hp.1 hp.2.2.2.1 hp.2.2.2.2) (pendingPosCount (anpmaAllPositions L) pref)
          have hltN := Nat.add_lt_add_left (pendingPairsCount_cons_N_lt (anpmaAllPairs L) E N
            hp.1 hp.2.2.2.1 hp.2.2.2.2) (pendingPosCount (anpmaAllPositions L) pref)
          have hihE := ih pref (pr :: E) N hprops (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltE hle))
          have hihN := ih pref E (pr :: N) (anpmaNodeProps_step_neq pr hprops)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltN hle))
          exact And.intro (ValidANPMANode.cons_node pref E N pr _ _ hlr hsm hihE.1 hihN.1)
            (by rw [hihE.2, hihN.2])

/-- Root validity: `constructANPMATree ar L select prune` satisfies `ValidANPMANode ar L prune (.var []) [] []`. -/
theorem constructANPMATree_valid {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    ValidANPMANode ar L prune (.var []) [] [] (constructANPMATree ar L select prune) :=
  (constructANPMATreeAux_valid_and_fuel select prune hroot
    (pendingPosCount (anpmaAllPositions L) (.var [] : PrefTerm F) + pendingPairsCount (anpmaAllPairs L) [] [])
    (.var []) [] [] (anpmaNodeProps_root hroot) (Nat.le_refl _)).1

/-- Root fuel equivalence: `constructANPMATree` equals `constructANPMATreeFuel` for any sufficient fuel. -/
theorem constructANPMATree_eq_fuel {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) (fuel : Nat)
    (hfuel : pendingPosCount (anpmaAllPositions L) (.var [] : PrefTerm F) +
      pendingPairsCount (anpmaAllPairs L) [] [] <= fuel) :
    constructANPMATree ar L select prune =
      constructANPMATreeFuel ar L (renameIndexed L) select prune (.var []) [] [] fuel :=
  (constructANPMATreeAux_valid_and_fuel select prune hroot fuel (.var []) [] []
    (anpmaNodeProps_root hroot) hfuel).2

end PNP.ErkensLaveaux21
