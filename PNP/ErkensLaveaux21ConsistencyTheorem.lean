/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErkensLaveaux21APMACorrectness

/-!
# Erkens and Laveaux (2021) Module 3: Consistency Automata, Redundancy Removal, and Complexity (`Sec. 4`)

Lean-core-only formalization (zero external library dependencies) of Section 4 (`Def. 4.5` - `Ex. 4.13`)
of Rick Erkens and Maurice Laveaux, *"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods in
Computer Science*, Vol. 17, Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`,
`arXiv:2011.13752`), building directly on `PNP.ErkensLaveaux21TermsAndRenameCore` (`Def. 4.1` - `Lem. 4.4`)
and `PNP.ErkensLaveaux21APMACorrectness` (`Thm. 3.8`).

## Main Results

1. **Consistency Automata, Evaluation, and Binary Tree Compilation (`Def. 4.5`, `Alg. 3`, `Def. 4.9`):**
   - `IndexedPartition I := Prod ConPartition I` resolves the `Def. 4.5` (`2^I`) vs. `Alg. 4` (`2^P`)
     final-label signature mismatch by storing indexed partitions verbatim.
   - `CAState`, `CA`, `CA.ForwardOrdered`, `CA.IsTree`, `evalCAFrom`, `evalDepthCAFrom`, `CALe`,
     `CATree`, `compileCA`, `compileCA_forwardOrdered`, `compileCA_isTree`, and `evalCA_compile_eq`.
2. **CA Construction, Termination, Well-Formedness, and Correctness (`Alg. 4`, `Lem. 4.6` - `Thm. 4.8`):**
   - `constructCATree`, `constructCA`, `evalCA`, `ValidCANode`, `PairsConsistent`, `CAReachesState`.
   - `lem4_6_ca_construct_terminates`, `lem4_7_ca_consistency`, `thm4_8_ca_correct`, and
     `cor4_8_apma_ca_two_phase` (two-phase APMA + CA non-linear matching).
3. **CA Redundancy and Removal (`Def. 4.10` and `Lem. 4.11`):**
   - `CAStateEqRedundant`, `CAStateNeqRedundant`, `CAStateEqForced`, `CAStateNeqForced`,
     `bypassCAState`, `lem4_11_ca_remove_redundant` (well-formedness preservation, exact evaluation
     preservation, `CALe` efficiency improvement, strict depth reduction), and `CATree.pruneAt`
     (exact state-count reduction).
4. **Time/Space Complexity (`Lem. 4.12`), `Ex. 4.13` Exact `2^(m+1) - 1` Size Repair, and Witnesses:**
   - `lem4_12_ca_complexity` (`evalDepth <= m`, `numStates + 1 <= 2^(m + 1)`).
   - `ex4_13_full_binary_ca`: proves for every `k : Nat` (`m = k * (k - 1) / 2`) that the `m`
     singleton-pair partitions yield a full binary CA of exact depth `m` and exact size `2^(m + 1) - 1`
     (refuting the printed `2^m` count: `3 != 2`, `15 != 8`, `127 != 64`), with every state on the
     all-inequality path non-redundant.
   - `fig3_transitivity_redundancy` (`9`-state CA with transitivity-forced `{2,3}` states) and
     `fig4_selection_sensitivity` (`15` states vs. `13` states under `{2,3}`-first vs. `{1,2}`-first).
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Consistency Automata (`Def. 4.5`), Evaluation (`Alg. 3`), and Compiler -/

/-- Indexed consistency partition `(P, idx)`, unifying `Def. 4.5` (`2^I`) and `Alg. 4` (`2^P`). -/
abbrev IndexedPartition (I : Type) : Type := Prod ConPartition I

/-- State of a Consistency Automaton (`Def. 4.5`): final leaf or binary equality-check state. -/
inductive CAState (I : Type) : Type where
  -- Final state labelled with matching indexed partitions `L_F(s)`.
  | finalSt (parts : List (IndexedPartition I)) : CAState I
  -- Consistency state labelled with position pair `{p, q}` and `check`/`cross` target IDs.
  | consSt (pair : PosPair) (eqTarget neqTarget : Nat) : CAState I

/-- Finite-state Consistency Automaton (`Def. 4.5`) with state table `states` and root `s0 = 0`. -/
structure CA (I : Type) : Type where
  -- Table of states indexed by `0, ..., states.length - 1`.
  states : List (CAState I)

/-- Total number of states `|S|` in a `CA`. -/
def CA.numStates {I : Type} (M : CA I) : Nat := M.states.length

/-- All state indices `0 .. states.length - 1`. -/
def CA.statesAll {I : Type} (M : CA I) : List Nat := List.range M.states.length

/-- List of consistency states `S_C` in `M`. -/
def CA.statesC {I : Type} (M : CA I) : List Nat :=
  M.statesAll.filter (fun s =>
    match M.states[s]? with
    | some (.consSt _ _ _) => true
    | _ => false)

/-- List of final states `S_F` in `M`. -/
def CA.statesF {I : Type} (M : CA I) : List Nat :=
  M.statesAll.filter (fun s =>
    match M.states[s]? with
    | some (.finalSt _) => true
    | _ => false)

/-- Transition function `delta(s, check/cross)` of a `CA` (`true` = equal, `false` = unequal). -/
def CA.deltaC {I : Type} (M : CA I) (s : Nat) (eqB : Bool) : Option Nat :=
  match M.states[s]? with
  | some (.consSt _ eqT neqT) => if eqB then some eqT else some neqT
  | _ => none

/-- Position-pair label `L_C(s)` of a consistency state. -/
def CA.labelC_pair {I : Type} (M : CA I) (s : Nat) : Option PosPair :=
  match M.states[s]? with
  | some (.consSt pr _ _) => some pr
  | _ => none

/-- Final partition label `L_F(s)` of a final state. -/
def CA.labelC_fin {I : Type} (M : CA I) (s : Nat) : List (IndexedPartition I) :=
  match M.states[s]? with
  | some (.finalSt parts) => parts
  | _ => []

/-- Forward-ordering invariant ensuring termination of `evalCAFrom` on DAG/tree `CA`s. -/
def CA.ForwardOrdered {I : Type} (M : CA I) : Prop :=
  forall s : Nat, match M.states[s]? with
    | some (.consSt _ eqT neqT) =>
        s < eqT /\ eqT < M.states.length /\ s < neqT /\ neqT < M.states.length
    | _ => True

/-- Tree-structure predicate (`Def. 4.5`): non-empty, in-bounds transitions, injective `delta`, no edge to `0`. -/
def CA.IsTree {I : Type} (M : CA I) : Prop :=
  0 < M.states.length /\
  (forall s b tgt, M.deltaC s b = some tgt -> s < M.states.length /\ tgt < M.states.length) /\
  (forall s1 s2 b1 b2 tgt, M.deltaC s1 b1 = some tgt -> M.deltaC s2 b2 = some tgt ->
    s1 = s2 /\ b1 = b2) /\
  (forall s b, Not (M.deltaC s b = some 0))

/-- Evaluation of a `ForwardOrdered` `CA` starting at state `s` (`Alg. 3`). -/
def evalCAFrom {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M : CA I) (hord : M.ForwardOrdered) (t : Term F W) (s : Nat) : List (IndexedPartition I) :=
  match hst : M.states[s]? with
  | none => []
  | some (.finalSt parts) => parts
  | some (.consSt pr eqT neqT) =>
    if termSubtermEqB t pr.fst pr.snd then
      have : M.states.length - eqT < M.states.length - s := by
        have hsp := hord s; rw [hst] at hsp
        exact nat_sub_lt_sub_left hsp.1 (Nat.le_of_lt hsp.2.1)
      evalCAFrom M hord t eqT
    else
      have : M.states.length - neqT < M.states.length - s := by
        have hsp := hord s; rw [hst] at hsp
        exact nat_sub_lt_sub_left hsp.2.2.1 (Nat.le_of_lt hsp.2.2.2)
      evalCAFrom M hord t neqT
termination_by M.states.length - s

/-- Evaluation depth (`Sec. 4.3` / `Def. 4.9`) of a `ForwardOrdered` `CA` starting at state `s`. -/
def evalDepthCAFrom {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M : CA I) (hord : M.ForwardOrdered) (t : Term F W) (s : Nat) : Nat :=
  match hst : M.states[s]? with
  | none => 0
  | some (.finalSt _) => 0
  | some (.consSt pr eqT neqT) =>
    if termSubtermEqB t pr.fst pr.snd then
      have : M.states.length - eqT < M.states.length - s := by
        have hsp := hord s; rw [hst] at hsp
        exact nat_sub_lt_sub_left hsp.1 (Nat.le_of_lt hsp.2.1)
      1 + evalDepthCAFrom M hord t eqT
    else
      have : M.states.length - neqT < M.states.length - s := by
        have hsp := hord s; rw [hst] at hsp
        exact nat_sub_lt_sub_left hsp.2.2.1 (Nat.le_of_lt hsp.2.2.2)
      1 + evalDepthCAFrom M hord t neqT
termination_by M.states.length - s

/-- Relative efficiency preorder `M <= M'` for `CA`s (`Def. 4.9`). -/
def CALe {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M M' : CA I) (hord : M.ForwardOrdered) (hord' : M'.ForwardOrdered) : Prop :=
  forall t : Term F W, evalDepthCAFrom M hord t 0 <= evalDepthCAFrom M' hord' t 0

/-- Unfolding equation for `evalCAFrom` at an out-of-bounds state. -/
theorem evalCAFrom_none {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    (hs : M.states[s]? = none) :
    evalCAFrom M hord t s = [] := by
  rw [evalCAFrom]; split
  . rfl
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq => rw [hs] at heq; cases heq

/-- Unfolding equation for `evalDepthCAFrom` at an out-of-bounds state. -/
theorem evalDepthCAFrom_none {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    (hs : M.states[s]? = none) :
    evalDepthCAFrom M hord t s = 0 := by
  rw [evalDepthCAFrom]; split
  <;> first | rfl | (rename_i heq; rw [hs] at heq; cases heq)

/-- Unfolding equation for `evalCAFrom` at a final state. -/
theorem evalCAFrom_final {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {parts : List (IndexedPartition I)} (hs : M.states[s]? = some (.finalSt parts)) :
    evalCAFrom M hord t s = parts := by
  rw [evalCAFrom]; split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq; rfl
  . next _ _ _ heq => rw [hs] at heq; cases heq

/-- Unfolding equation for `evalDepthCAFrom` at a final state. -/
theorem evalDepthCAFrom_final {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {parts : List (IndexedPartition I)} (hs : M.states[s]? = some (.finalSt parts)) :
    evalDepthCAFrom M hord t s = 0 := by
  rw [evalDepthCAFrom]; split
  <;> first | rfl | (rename_i heq; rw [hs] at heq; cases heq)

/-- Unfolding equation for `evalCAFrom` on the equal (`check`) branch. -/
theorem evalCAFrom_cons_eq {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (heq : termSubtermEqB t pr.fst pr.snd = true) :
    evalCAFrom M hord t s = evalCAFrom M hord t eqT := by
  rw [evalCAFrom]; split
  . next h => rw [hs] at h; cases h
  . next _ h => rw [hs] at h; cases h
  . next _ _ _ h => rw [hs] at h; cases h; simp only [heq, ite_true]

/-- Unfolding equation for `evalCAFrom` on the unequal (`cross`) branch. -/
theorem evalCAFrom_cons_neq {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (hneq : termSubtermEqB t pr.fst pr.snd = false) :
    evalCAFrom M hord t s = evalCAFrom M hord t neqT := by
  rw [evalCAFrom]; split
  . next h => rw [hs] at h; cases h
  . next _ h => rw [hs] at h; cases h
  . next _ _ _ h => rw [hs] at h; cases h; simp only [hneq, Bool.false_eq_true, ite_false]

/-- Unfolding equation for `evalDepthCAFrom` on the equal (`check`) branch. -/
theorem evalDepthCAFrom_cons_eq {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (heq : termSubtermEqB t pr.fst pr.snd = true) :
    evalDepthCAFrom M hord t s = 1 + evalDepthCAFrom M hord t eqT := by
  rw [evalDepthCAFrom]; split
  . next h => rw [hs] at h; cases h
  . next _ h => rw [hs] at h; cases h
  . next _ _ _ h => rw [hs] at h; cases h; simp only [heq, ite_true]

/-- Unfolding equation for `evalDepthCAFrom` on the unequal (`cross`) branch. -/
theorem evalDepthCAFrom_cons_neq {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) {s eqT neqT : Nat} {pr : PosPair}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (hneq : termSubtermEqB t pr.fst pr.snd = false) :
    evalDepthCAFrom M hord t s = 1 + evalDepthCAFrom M hord t neqT := by
  rw [evalDepthCAFrom]; split
  . next h => rw [hs] at h; cases h
  . next _ h => rw [hs] at h; cases h
  . next _ _ _ h => rw [hs] at h; cases h; simp only [hneq, Bool.false_eq_true, ite_false]

/-- Inductive tree IR for Consistency Automata before pre-order DFS compilation to `CA I`. -/
inductive CATree (I : Type) : Type where
  -- Final leaf holding consistent indexed partitions.
  | final (parts : List (IndexedPartition I)) : CATree I
  -- Internal consistency-check node branching on `t[pr.fst] = t[pr.snd]`.
  | consNode (pair : PosPair) (eqBranch neqBranch : CATree I) : CATree I

/-- Number of nodes (states) in a `CATree`. -/
def CATree.size {I : Type} : CATree I -> Nat
  | .final _ => 1
  | .consNode _ eqB neqB => 1 + eqB.size + neqB.size

/-- Every `CATree` has strictly positive size. -/
theorem caTree_size_pos {I : Type} (tree : CATree I) : 0 < tree.size := by
  cases tree with
  | final _ => exact Nat.zero_lt_succ 0
  | consNode _ eqB neqB =>
    simp only [CATree.size, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)

/-- Direct tree evaluator on `CATree`. -/
def evalCATree {F W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : CATree I) (t : Term F W) : List (IndexedPartition I) :=
  match tree with
  | .final parts => parts
  | .consNode pr eqB neqB =>
    if termSubtermEqB t pr.fst pr.snd then evalCATree eqB t else evalCATree neqB t

/-- Direct evaluation depth on `CATree`. -/
def evalDepthCATree {F W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : CATree I) (t : Term F W) : Nat :=
  match tree with
  | .final _ => 0
  | .consNode pr eqB neqB =>
    1 + (if termSubtermEqB t pr.fst pr.snd then evalDepthCATree eqB t else evalDepthCATree neqB t)

/-- Pre-order DFS compiler from `CATree I` to state-list slice starting at `base`. -/
def compileCATree {I : Type} (base : Nat) : CATree I -> List (CAState I)
  | .final parts => [.finalSt parts]
  | .consNode pr eqB neqB =>
    let eqId := base + 1
    let eqSts := compileCATree eqId eqB
    let neqId := eqId + eqSts.length
    let neqSts := compileCATree neqId neqB
    [.consSt pr eqId neqId] ++ eqSts ++ neqSts

/-- Compile a `CATree I` to a finite-state `CA I` rooted at `0`. -/
def compileCA {I : Type} (tree : CATree I) : CA I :=
  { states := compileCATree 0 tree }

/-- Compiled length of `compileCATree base tree` equals `tree.size`. -/
theorem length_compileCATree {I : Type} (tree : CATree I) :
    forall base : Nat, (compileCATree base tree).length = tree.size := by
  induction tree with
  | final _ => intro _; rfl
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base
    simp only [compileCATree, CATree.size, List.length_append, List.length_singleton, ihEq, ihNeq]

/-- Slice invariant: `states[base .. base + tree.size)` equals `compileCATree base tree`. -/
def CASliceMatchesTree {I : Type} (states : List (CAState I)) (base : Nat) (tree : CATree I) : Prop :=
  Exists fun pre : List (CAState I) => Exists fun post : List (CAState I) =>
    pre.length = base /\ states = pre ++ compileCATree base tree ++ post

/-- Reading `states[base + k]?` inside a `CASliceMatchesTree`. -/
theorem getElem?_of_caSlice {I : Type} {states : List (CAState I)} {base k : Nat} {tree : CATree I}
    (hsl : CASliceMatchesTree states base tree) (hk : k < (compileCATree base tree).length) :
    states[base + k]? = some ((compileCATree base tree)[k]'hk) := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    rw [hp.2, List.append_assoc]
    have hge : pre.length <= base + k := by rw [hp.1]; exact Nat.le_add_right base k
    rw [List.getElem?_append_right hge]
    have hsub : base + k - pre.length = k := by rw [hp.1]; exact Nat.add_sub_cancel_left base k
    rw [hsub, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- Root `CASliceMatchesTree` for `compileCA tree`. -/
theorem caSlice_root {I : Type} (tree : CATree I) :
    CASliceMatchesTree (compileCATree 0 tree) 0 tree :=
  Exists.intro [] (Exists.intro [] (And.intro rfl (by simp)))

/-- Head state of a `CASliceMatchesTree` for `.consNode`. -/
theorem caSlice_cons_head {I : Type} {states : List (CAState I)} {base : Nat}
    {pr : PosPair} {eqB neqB : CATree I}
    (hsl : CASliceMatchesTree states base (.consNode pr eqB neqB)) :
    states[base]? = some (.consSt pr (base + 1) (base + 1 + eqB.size)) := by
  have hk : 0 < (compileCATree base (.consNode pr eqB neqB)).length := by
    rw [length_compileCATree]; exact caTree_size_pos _
  have hget := getElem?_of_caSlice hsl hk
  rw [Nat.add_zero] at hget
  simpa [compileCATree, length_compileCATree] using hget

/-- Child slice for the `eqBranch` of a `.consNode`. -/
theorem caSlice_eq_child {I : Type} {states : List (CAState I)} {base : Nat}
    {pr : PosPair} {eqB neqB : CATree I}
    (hsl : CASliceMatchesTree states base (.consNode pr eqB neqB)) :
    CASliceMatchesTree states (base + 1) eqB := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    refine Exists.intro (pre ++ [.consSt pr (base + 1) (base + 1 + (compileCATree (base + 1) eqB).length)])
      (Exists.intro (compileCATree (base + 1 + (compileCATree (base + 1) eqB).length) neqB ++ post)
        (And.intro (by simp [List.length_append, hp.1]) ?_))
    rw [hp.2]; simp only [compileCATree, List.append_assoc]

/-- Child slice for the `neqBranch` of a `.consNode`. -/
theorem caSlice_neq_child {I : Type} {states : List (CAState I)} {base : Nat}
    {pr : PosPair} {eqB neqB : CATree I}
    (hsl : CASliceMatchesTree states base (.consNode pr eqB neqB)) :
    CASliceMatchesTree states (base + 1 + eqB.size) neqB := by
  cases hsl with | intro pre r => cases r with | intro post hp =>
    let eqSts := compileCATree (base + 1) eqB
    have hlen : eqSts.length = eqB.size := length_compileCATree eqB (base + 1)
    refine Exists.intro (pre ++ [.consSt pr (base + 1) (base + 1 + eqSts.length)] ++ eqSts)
      (Exists.intro post (And.intro ?_ ?_))
    . simp only [List.length_append, List.length_singleton, hp.1, hlen]
    . rw [hp.2]; simp only [compileCATree, eqSts, hlen, List.append_assoc]

/-- Every transition inside a `CASliceMatchesTree` stays strictly forward and inside `[base, base + size)`. -/
theorem ca_deltaC_bounds_of_slice {I : Type} {M : CA I} (tree : CATree I) :
    forall (base s tgt : Nat) (b : Bool),
      CASliceMatchesTree M.states base tree ->
      base <= s -> s < base + tree.size ->
      M.deltaC s b = some tgt ->
      s < tgt /\ tgt < base + tree.size := by
  induction tree with
  | final parts =>
    intro base s tgt b hsl hs1 hs2 hd
    have heq : s = base := Nat.le_antisymm (Nat.le_of_lt_succ hs2) hs1
    subst heq
    have hget := getElem?_of_caSlice hsl (k := 0) (by simp [compileCATree])
    rw [Nat.add_zero] at hget
    simp only [CA.deltaC, hget, compileCATree, List.getElem_cons_zero] at hd
    cases hd
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base s tgt b hsl hs1 hs2 hd
    have hhead := caSlice_cons_head hsl
    have hsz : (CATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
    by_cases hs0 : s = base
    . subst hs0
      simp only [CA.deltaC, hhead] at hd
      cases b with
      | true =>
        simp only [ite_true] at hd; cases hd
        refine And.intro (nat_lt_succ s) ?_
        rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]
        have h1 : s + 1 < s + 1 + eqB.size := Nat.lt_add_of_pos_right (caTree_size_pos eqB)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hd; cases hd
        refine And.intro ?_ ?_
        . exact Nat.lt_of_lt_of_le (nat_lt_succ s) (Nat.le_add_right _ _)
        . rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]
          exact Nat.lt_add_of_pos_right (caTree_size_pos neqB)
    . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun h => hs0 h.symm)
      cases Nat.lt_or_ge s (base + 1 + eqB.size) with
      | inl hlt =>
        have hbd := ihEq (base + 1) s tgt b (caSlice_eq_child hsl) hs_gt hlt hd
        refine And.intro hbd.1 ?_
        rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]
        exact Nat.lt_of_lt_of_le hbd.2 (Nat.le_add_right _ _)
      | inr hge =>
        have hlt_n : s < base + 1 + eqB.size + neqB.size := by
          rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2; exact hs2
        have hbd := ihNeq (base + 1 + eqB.size) s tgt b (caSlice_neq_child hsl) hge hlt_n hd
        refine And.intro hbd.1 ?_
        rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]; exact hbd.2

/-- Every compiled `CATree` is `ForwardOrdered`. -/
theorem compileCA_forwardOrdered {I : Type} (tree : CATree I) : (compileCA tree).ForwardOrdered := by
  intro s
  cases Nat.lt_or_ge s (compileCA tree).states.length with
  | inr hge => rw [List.getElem?_eq_none hge]; trivial
  | inl hlt =>
    cases hst : (compileCA tree).states[s]? with
    | none => trivial
    | some st =>
      cases st with
      | finalSt _ => trivial
      | consSt pr eqT neqT =>
        have hlen : (compileCA tree).states.length = tree.size := length_compileCATree tree 0
        have hlt' : s < 0 + tree.size := by rw [Nat.zero_add, <- hlen]; exact hlt
        have hd1 : (compileCA tree).deltaC s true = some eqT := by simp [CA.deltaC, hst]
        have hd2 : (compileCA tree).deltaC s false = some neqT := by simp [CA.deltaC, hst]
        have hb1 := ca_deltaC_bounds_of_slice (M := compileCA tree) tree 0 s eqT true
          (caSlice_root tree) (Nat.zero_le s) hlt' hd1
        have hb2 := ca_deltaC_bounds_of_slice (M := compileCA tree) tree 0 s neqT false
          (caSlice_root tree) (Nat.zero_le s) hlt' hd2
        rw [Nat.zero_add, <- hlen] at hb1 hb2
        exact And.intro hb1.1 (And.intro hb1.2 (And.intro hb2.1 hb2.2))

/-- Transition injectivity inside a `CASliceMatchesTree`. -/
theorem ca_slice_deltaC_inj {I : Type} {M : CA I} (tree : CATree I) :
    forall (base s1 s2 tgt : Nat) (b1 b2 : Bool),
      CASliceMatchesTree M.states base tree ->
      base <= s1 -> s1 < base + tree.size ->
      base <= s2 -> s2 < base + tree.size ->
      M.deltaC s1 b1 = some tgt -> M.deltaC s2 b2 = some tgt ->
      s1 = s2 /\ b1 = b2 := by
  induction tree with
  | final parts =>
    intro base s1 s2 tgt b1 b2 hsl hs1a hs1b _ _ hd1 _
    have heq : s1 = base := Nat.le_antisymm (Nat.le_of_lt_succ hs1b) hs1a
    subst heq
    have hget := getElem?_of_caSlice hsl (k := 0) (by simp [compileCATree])
    rw [Nat.add_zero] at hget
    simp only [CA.deltaC, hget, compileCATree, List.getElem_cons_zero] at hd1
    cases hd1
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base s1 s2 tgt b1 b2 hsl hs1a hs1b hs2a hs2b hd1 hd2
    have hhead := caSlice_cons_head hsl
    have hsz : (CATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
    have h_head_vs_tail : forall (u : Nat) (bu bh : Bool),
        base + 1 <= u -> u < base + (CATree.consNode pr eqB neqB).size ->
        M.deltaC base bh = some tgt -> M.deltaC u bu = some tgt -> False := by
      intro u bu bh hu1 hu2 hdh hdu
      simp only [CA.deltaC, hhead] at hdh
      cases Nat.lt_or_ge u (base + 1 + eqB.size) with
      | inl hu_eq =>
        have hbd := ca_deltaC_bounds_of_slice eqB (base + 1) u tgt bu (caSlice_eq_child hsl) hu1 hu_eq hdu
        cases bh with
        | true =>
          simp only [ite_true] at hdh; cases hdh
          exact Nat.not_lt_of_ge hu1 hbd.1
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hdh; cases hdh
          exact Nat.lt_irrefl _ hbd.2
      | inr hu_neq =>
        have hu_lt : u < base + 1 + eqB.size + neqB.size := by
          rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hu2; exact hu2
        have hbd := ca_deltaC_bounds_of_slice neqB (base + 1 + eqB.size) u tgt bu
          (caSlice_neq_child hsl) hu_neq hu_lt hdu
        cases bh with
        | true =>
          simp only [ite_true] at hdh; cases hdh
          have hlt1 : base + 1 < base + 1 + eqB.size := Nat.lt_add_of_pos_right (caTree_size_pos eqB)
          exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt hlt1) hu_neq) hbd.1
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hdh; cases hdh
          exact Nat.not_lt_of_ge hu_neq hbd.1
    have h_eq_vs_neq : forall (ue un : Nat) (be bn : Bool),
        base + 1 <= ue -> ue < base + 1 + eqB.size ->
        base + 1 + eqB.size <= un -> un < base + 1 + eqB.size + neqB.size ->
        M.deltaC ue be = some tgt -> M.deltaC un bn = some tgt -> False := by
      intro ue un be bn hue1 hue2 hun1 hun2 hde hdn
      have hb1 := ca_deltaC_bounds_of_slice eqB (base + 1) ue tgt be (caSlice_eq_child hsl) hue1 hue2 hde
      have hb2 := ca_deltaC_bounds_of_slice neqB (base + 1 + eqB.size) un tgt bn
        (caSlice_neq_child hsl) hun1 hun2 hdn
      exact Nat.not_lt_of_ge (Nat.le_trans hun1 (Nat.le_of_lt hb2.1)) hb1.2
    by_cases h10 : s1 = base
    . subst s1
      by_cases h20 : s2 = base
      . subst s2
        refine And.intro rfl ?_
        simp only [CA.deltaC, hhead] at hd1 hd2
        cases b1 with
        | true =>
          cases b2 with
          | true => rfl
          | false =>
            simp only [ite_true, Bool.false_eq_true, ite_false] at hd1 hd2
            have heq : base + 1 = base + 1 + eqB.size :=
              (Option.some.inj hd1).trans (Option.some.inj hd2).symm
            exact False.elim (Nat.lt_irrefl (base + 1) (by
              conv => rhs; rw [heq]
              exact Nat.lt_add_of_pos_right (caTree_size_pos eqB)))
        | false =>
          cases b2 with
          | false => rfl
          | true =>
            simp only [ite_true, Bool.false_eq_true, ite_false] at hd1 hd2
            have heq : base + 1 = base + 1 + eqB.size :=
              (Option.some.inj hd2).trans (Option.some.inj hd1).symm
            exact False.elim (Nat.lt_irrefl (base + 1) (by
              conv => rhs; rw [heq]
              exact Nat.lt_add_of_pos_right (caTree_size_pos eqB)))
      . exact False.elim (h_head_vs_tail s2 b2 b1 (Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)) hs2b hd1 hd2)
    . have hs1_gt : base + 1 <= s1 := Nat.lt_of_le_of_ne hs1a (fun h => h10 h.symm)
      by_cases h20 : s2 = base
      . subst h20; exact False.elim (h_head_vs_tail s1 b1 b2 hs1_gt hs1b hd2 hd1)
      . have hs2_gt : base + 1 <= s2 := Nat.lt_of_le_of_ne hs2a (fun h => h20 h.symm)
        cases Nat.lt_or_ge s1 (base + 1 + eqB.size) with
        | inl h1e =>
          cases Nat.lt_or_ge s2 (base + 1 + eqB.size) with
          | inl h2e => exact ihEq (base + 1) s1 s2 tgt b1 b2 (caSlice_eq_child hsl) hs1_gt h1e hs2_gt h2e hd1 hd2
          | inr h2n =>
            have h2n_lt : s2 < base + 1 + eqB.size + neqB.size := by
              rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2b; exact hs2b
            exact False.elim (h_eq_vs_neq s1 s2 b1 b2 hs1_gt h1e h2n h2n_lt hd1 hd2)
        | inr h1n =>
          have h1n_lt : s1 < base + 1 + eqB.size + neqB.size := by
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs1b; exact hs1b
          cases Nat.lt_or_ge s2 (base + 1 + eqB.size) with
          | inl h2e => exact False.elim (h_eq_vs_neq s2 s1 b2 b1 hs2_gt h2e h1n h1n_lt hd2 hd1)
          | inr h2n =>
            have h2n_lt : s2 < base + 1 + eqB.size + neqB.size := by
              rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2b; exact hs2b
            exact ihNeq (base + 1 + eqB.size) s1 s2 tgt b1 b2 (caSlice_neq_child hsl)
              h1n h1n_lt h2n h2n_lt hd1 hd2

/-- Every compiled `CATree` satisfies `CA.IsTree`. -/
theorem compileCA_isTree {I : Type} (tree : CATree I) : (compileCA tree).IsTree := by
  let M := compileCA tree
  have hord := compileCA_forwardOrdered tree
  have hlen : M.states.length = tree.size := length_compileCATree tree 0
  refine And.intro (by rw [hlen]; exact caTree_size_pos tree)
    (And.intro ?_ (And.intro ?_ ?_))
  . intro s b tgt hd
    cases hst : (compileCA tree).states[s]? with
    | none => simp [CA.deltaC, hst] at hd
    | some st =>
      have hs_lt := lt_length_of_getElem?_eq_some hst
      have hbd := ca_deltaC_bounds_of_slice (M := compileCA tree) tree 0 s tgt b (caSlice_root tree)
        (Nat.zero_le s) (by rw [Nat.zero_add, <- hlen]; exact hs_lt) hd
      rw [Nat.zero_add, <- hlen] at hbd
      exact And.intro hs_lt hbd.2
  . intro s1 s2 b1 b2 tgt hd1 hd2
    have hs1 : s1 < (compileCA tree).states.length := by
      cases hst : (compileCA tree).states[s1]? with
      | none => simp [CA.deltaC, hst] at hd1
      | some _ => exact lt_length_of_getElem?_eq_some hst
    have hs2 : s2 < (compileCA tree).states.length := by
      cases hst : (compileCA tree).states[s2]? with
      | none => simp [CA.deltaC, hst] at hd2
      | some _ => exact lt_length_of_getElem?_eq_some hst
    exact ca_slice_deltaC_inj (M := compileCA tree) tree 0 s1 s2 tgt b1 b2 (caSlice_root tree)
      (Nat.zero_le s1) (by rw [Nat.zero_add, <- hlen]; exact hs1)
      (Nat.zero_le s2) (by rw [Nat.zero_add, <- hlen]; exact hs2) hd1 hd2
  . intro s b hd
    cases hst : (compileCA tree).states[s]? with
    | none => simp [CA.deltaC, hst] at hd
    | some st =>
      have hs_lt := lt_length_of_getElem?_eq_some hst
      have hbd := ca_deltaC_bounds_of_slice (M := compileCA tree) tree 0 s 0 b (caSlice_root tree)
        (Nat.zero_le s) (by rw [Nat.zero_add, <- hlen]; exact hs_lt) hd
      exact Nat.not_lt_zero s hbd.1

/-- Exact simulation of `evalCAFrom` and `evalDepthCAFrom` on any `CASliceMatchesTree`. -/
theorem evalCA_slice_eq {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) (t : Term F W) (tree : CATree I) :
    forall base : Nat, CASliceMatchesTree M.states base tree ->
      evalCAFrom M hord t base = evalCATree tree t /\
      evalDepthCAFrom M hord t base = evalDepthCATree tree t := by
  induction tree with
  | final parts =>
    intro base hsl
    have hget := getElem?_of_caSlice hsl (k := 0) (by simp [compileCATree])
    rw [Nat.add_zero] at hget
    simp only [compileCATree, List.getElem_cons_zero] at hget
    exact And.intro (evalCAFrom_final hord t hget) (evalDepthCAFrom_final hord t hget)
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base hsl
    have hhead := caSlice_cons_head hsl
    cases hb : termSubtermEqB t pr.fst pr.snd with
    | true =>
      have hih := ihEq (base + 1) (caSlice_eq_child hsl)
      refine And.intro ?_ ?_
      . rw [evalCAFrom_cons_eq hord t hhead hb, hih.1]; simp [evalCATree, hb]
      . rw [evalDepthCAFrom_cons_eq hord t hhead hb, hih.2]; simp [evalDepthCATree, hb]
    | false =>
      have hih := ihNeq (base + 1 + eqB.size) (caSlice_neq_child hsl)
      refine And.intro ?_ ?_
      . rw [evalCAFrom_cons_neq hord t hhead hb, hih.1]; simp [evalCATree, hb]
      . rw [evalDepthCAFrom_cons_neq hord t hhead hb, hih.2]; simp [evalDepthCATree, hb]

/-- Root simulation: `compileCA tree` matches `evalCATree` and `evalDepthCATree` identically. -/
theorem evalCA_compile_eq {F W I : Type} [DecidableEq F] [DecidableEq W]
    (tree : CATree I) (t : Term F W) :
    evalCAFrom (compileCA tree) (compileCA_forwardOrdered tree) t 0 = evalCATree tree t /\
    evalDepthCAFrom (compileCA tree) (compileCA_forwardOrdered tree) t 0 = evalDepthCATree tree t :=
  evalCA_slice_eq (compileCA_forwardOrdered tree) t tree 0 (caSlice_root tree)

/-! ## Section 2: CA Construction (`Alg. 4`), Termination (`Lem. 4.6`), and Correctness (`Thm. 4.8`) -/

/-- Decidable check that no position pair of partition `P` is ruled out by `N`. -/
def partConsistentWithN (N : List PosPair) (P : ConPartition) : Bool :=
  (partitionPairs P).all (fun pr => !(N.elem pr))

/-- Specification of `partConsistentWithN`: true iff no pair of `P` belongs to `N`. -/
theorem partConsistentWithN_iff (N : List PosPair) (P : ConPartition) :
    partConsistentWithN N P = true <->
      forall pr : PosPair, Membership.mem (partitionPairs P) pr -> Not (Membership.mem N pr) := by
  unfold partConsistentWithN
  rw [List.all_eq_true]
  constructor
  . intro h pr hpr hmem
    have h1 := h pr hpr
    rw [elem_eq_true_of_mem hmem] at h1
    cases h1
  . intro h pr hpr
    cases he : N.elem pr with
    | false => rfl
    | true => exact False.elim (h pr hpr (mem_of_elem_eq_true he))

/-- Active partitions `P'` in `Alg. 4`: those consistent with inequality constraints `N`. -/
def caActiveParts {I : Type} (Ps : List (IndexedPartition I)) (N : List PosPair) :
    List (IndexedPartition I) :=
  Ps.filter (fun ip => partConsistentWithN N ip.1)

/-- Remaining comparison worklist `work(Ps, E, N)` in `Alg. 4`. -/
def caWork {I : Type} (Ps : List (IndexedPartition I)) (E N : List PosPair) : List PosPair :=
  (dedupList ((caActiveParts Ps N).flatMap (fun ip => partitionPairs ip.1))).filter
    (fun pr => !(E.elem pr))

/-- All unique position pairs occurring across all partitions in `Ps`. -/
def allPartitionPairs {I : Type} (Ps : List (IndexedPartition I)) : List PosPair :=
  dedupList (Ps.flatMap (fun ip => partitionPairs ip.1))

/-- Characterization of `caWork Ps E N` membership. -/
theorem mem_caWork_iff {I : Type} {Ps : List (IndexedPartition I)} {E N : List PosPair} {pr : PosPair} :
    Membership.mem (caWork Ps E N) pr <->
      (Exists fun ip : IndexedPartition I =>
        Membership.mem Ps ip /\
        (forall q, Membership.mem (partitionPairs ip.1) q -> Not (Membership.mem N q)) /\
        Membership.mem (partitionPairs ip.1) pr) /\
      Not (Membership.mem E pr) := by
  unfold caWork caActiveParts
  rw [List.mem_filter, mem_dedupList, List.mem_flatMap]
  constructor
  . intro h
    refine And.intro ?_ (fun hE => by rw [elem_eq_true_of_mem hE] at h; cases h.2)
    cases h.1 with | intro ip hip =>
      have hf := List.mem_filter.mp hip.1
      exact Exists.intro ip (And.intro hf.1 (And.intro ((partConsistentWithN_iff N ip.1).mp hf.2) hip.2))
  . intro h
    refine And.intro ?_ ?_
    . cases h.1 with | intro ip hip =>
        exact Exists.intro ip (And.intro
          (List.mem_filter.mpr (And.intro hip.1 ((partConsistentWithN_iff N ip.1).mpr hip.2.1)))
          hip.2.2)
    . cases he : E.elem pr with
      | false => rfl
      | true => exact False.elim (h.2 (mem_of_elem_eq_true he))

/-- Every pair in `caWork Ps E N` belongs to `allPartitionPairs Ps` and to neither `E` nor `N`. -/
theorem mem_caWork_props {I : Type} {Ps : List (IndexedPartition I)} {E N : List PosPair} {pr : PosPair}
    (h : Membership.mem (caWork Ps E N) pr) :
    Membership.mem (allPartitionPairs Ps) pr /\ Not (Membership.mem E pr) /\ Not (Membership.mem N pr) := by
  have hm := mem_caWork_iff.mp h
  cases hm.1 with | intro ip hip =>
    refine And.intro ?_ (And.intro hm.2 (hip.2.1 pr hip.2.2))
    unfold allPartitionPairs
    rw [mem_dedupList, List.mem_flatMap]
    exact Exists.intro ip (And.intro hip.1 hip.2.2)

/-- Termination measure for `Alg. 4`: number of pairs in `allPairs` outside `E union N`. -/
def pendingPairsCount (allPairs E N : List PosPair) : Nat :=
  (allPairs.filter (fun pr => !(E.elem pr) && !(N.elem pr))).length

/-- Adding `pr` to `E` strictly decreases `pendingPairsCount` when `pr in allPairs \ (E union N)`. -/
theorem pendingPairsCount_cons_E_lt (allPairs E N : List PosPair) {pr : PosPair}
    (hall : Membership.mem allPairs pr) (hE : Not (Membership.mem E pr)) (hN : Not (Membership.mem N pr)) :
    pendingPairsCount allPairs (pr :: E) N < pendingPairsCount allPairs E N := by
  unfold pendingPairsCount
  refine filter_length_lt_of_imp_witness (xs := allPairs) ?_ (x0 := pr) hall ?_ ?_
  . intro x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx |-
    refine And.intro ?_ hx.2
    cases hxe : E.elem x with
    | false => rfl
    | true =>
      have hmem : Membership.mem (pr :: E) x := List.mem_cons_of_mem pr (mem_of_elem_eq_true hxe)
      rw [elem_eq_true_of_mem hmem] at hx; cases hx.1
  . simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine And.intro ?_ ?_
    . cases he : E.elem pr with | false => rfl | true => exact False.elim (hE (mem_of_elem_eq_true he))
    . cases hn : N.elem pr with | false => rfl | true => exact False.elim (hN (mem_of_elem_eq_true hn))
  . simp [List.elem]

/-- Adding `pr` to `N` strictly decreases `pendingPairsCount` when `pr in allPairs \ (E union N)`. -/
theorem pendingPairsCount_cons_N_lt (allPairs E N : List PosPair) {pr : PosPair}
    (hall : Membership.mem allPairs pr) (hE : Not (Membership.mem E pr)) (hN : Not (Membership.mem N pr)) :
    pendingPairsCount allPairs E (pr :: N) < pendingPairsCount allPairs E N := by
  unfold pendingPairsCount
  refine filter_length_lt_of_imp_witness (xs := allPairs) ?_ (x0 := pr) hall ?_ ?_
  . intro x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx |-
    refine And.intro hx.1 ?_
    cases hxn : N.elem x with
    | false => rfl
    | true =>
      have hmem : Membership.mem (pr :: N) x := List.mem_cons_of_mem pr (mem_of_elem_eq_true hxn)
      rw [elem_eq_true_of_mem hmem] at hx; cases hx.2
  . simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine And.intro ?_ ?_
    . cases he : E.elem pr with | false => rfl | true => exact False.elim (hE (mem_of_elem_eq_true he))
    . cases hn : N.elem pr with | false => rfl | true => exact False.elim (hN (mem_of_elem_eq_true hn))
  . simp [List.elem]

/-- Validity of a CA pair-selection oracle `select : List PosPair -> PosPair`. -/
def CASelectValid (select : List PosPair -> PosPair) : Prop :=
  forall work : List PosPair, Not (work = []) -> Membership.mem work (select work)

/-- Totalized pair selector returning `select work` whenever it belongs to `work`, else `work.head`. -/
def safeSelectPair (select : List PosPair -> PosPair) (work : List PosPair)
    (hne : Not (work = [])) : PosPair :=
  let pr := select work
  if work.elem pr then pr
  else match work with
    | [] => False.elim (hne rfl)
    | q :: _ => q

/-- For any valid `select`, `safeSelectPair` agrees identically with `select`. -/
theorem safeSelectPair_eq_of_valid {select : List PosPair -> PosPair} (hsel : CASelectValid select)
    {work : List PosPair} (hne : Not (work = [])) :
    safeSelectPair select work hne = select work := by
  unfold safeSelectPair
  have he : work.elem (select work) = true := elem_eq_true_of_mem (hsel work hne)
  simp only [he, ite_true]

/-- `safeSelectPair select work hne` always belongs to `work`. -/
theorem safeSelectPair_mem (select : List PosPair -> PosPair) {work : List PosPair}
    (hne : Not (work = [])) : Membership.mem work (safeSelectPair select work hne) := by
  unfold safeSelectPair
  cases he : work.elem (select work) with
  | true =>
    have hmem : Membership.mem work (select work) := mem_of_elem_eq_true he
    simp only [he, ite_true]
    exact hmem
  | false =>
    simp only [he, Bool.false_eq_true, ite_false]
    cases work with
    | nil => exact False.elim (hne rfl)
    | cons q _ => exact List.mem_cons_self

/-- Recursive `CATree` constructor (`Alg. 4`) terminating via `pendingPairsCount (allPartitionPairs Ps) E N`. -/
def constructCATreeAux {I : Type} (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair)
    (E N : List PosPair) : CATree I :=
  let work := caWork Ps E N
  if hwork : work = [] then
    .final (caActiveParts Ps N)
  else
    let pr := safeSelectPair select work hwork
    have hprops := mem_caWork_props (safeSelectPair_mem select hwork)
    have : pendingPairsCount (allPartitionPairs Ps) (pr :: E) N <
        pendingPairsCount (allPartitionPairs Ps) E N :=
      pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
    have : pendingPairsCount (allPartitionPairs Ps) E (pr :: N) <
        pendingPairsCount (allPartitionPairs Ps) E N :=
      pendingPairsCount_cons_N_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
    .consNode pr
      (constructCATreeAux Ps select (pr :: E) N)
      (constructCATreeAux Ps select E (pr :: N))
termination_by pendingPairsCount (allPartitionPairs Ps) E N

/-- Construct a `CATree I` from indexed partitions `Ps` and pair-selection function `select`. -/
def constructCATree {I : Type} (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) :
    CATree I :=
  constructCATreeAux Ps select [] []

/-- Structurally recursive fuel-bounded twin of `constructCATreeAux` for kernel reduction on examples. -/
def constructCATreeFuel {I : Type} (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair)
    (E N : List PosPair) : Nat -> CATree I
  | 0 => .final (caActiveParts Ps N)
  | fuel + 1 =>
    let work := caWork Ps E N
    if hwork : work = [] then .final (caActiveParts Ps N)
    else
      let pr := safeSelectPair select work hwork
      .consNode pr
        (constructCATreeFuel Ps select (pr :: E) N fuel)
        (constructCATreeFuel Ps select E (pr :: N) fuel)

/-- `constructCATreeAux` equals `constructCATreeFuel` whenever `pendingPairsCount <= fuel`. -/
theorem constructCATreeAux_eq_fuel {I : Type} (Ps : List (IndexedPartition I))
    (select : List PosPair -> PosPair) :
    forall (fuel : Nat) (E N : List PosPair),
      pendingPairsCount (allPartitionPairs Ps) E N <= fuel ->
      constructCATreeAux Ps select E N = constructCATreeFuel Ps select E N fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro E N hle
    rw [constructCATreeAux]
    by_cases hwork : caWork Ps E N = []
    . simp only [hwork, dite_true, constructCATreeFuel]
    . have hprops := mem_caWork_props (safeSelectPair_mem select hwork)
      have hlt := pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
  | succ k ih =>
    intro E N hle
    rw [constructCATreeAux, constructCATreeFuel]
    by_cases hwork : caWork Ps E N = []
    . simp only [hwork, dite_true]
    . simp only [hwork, dite_false]
      let pr := safeSelectPair select (caWork Ps E N) hwork
      have hprops := mem_caWork_props (safeSelectPair_mem select hwork)
      have hltE := pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      have hltN := pendingPairsCount_cons_N_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      rw [ih (pr :: E) N (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltE hle)),
        ih E (pr :: N) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltN hle))]

/-- Construct a literal `Def. 4.5` finite-state `CA I` (`Alg. 4`). -/
def constructCA {I : Type} (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) :
    CA I :=
  compileCA (constructCATree Ps select)

/-- Evaluate the constructed `CA` for `Ps` and `select` on term `t` (`Alg. 3` + `Alg. 4`). -/
def evalCA {F W I : Type} [DecidableEq F] [DecidableEq W]
    (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) (t : Term F W) :
    List (IndexedPartition I) :=
  let tree := constructCATree Ps select
  evalCAFrom (compileCA tree) (compileCA_forwardOrdered tree) t 0

/-- Structural invariant characterizing every subtree generated by `constructCATreeAux`. -/
inductive ValidCANode {I : Type} (Ps : List (IndexedPartition I)) :
    List PosPair -> List PosPair -> CATree I -> Prop where
  -- Final leaf when `caWork Ps E N = []`.
  | final_leaf (E N : List PosPair) (hwork : caWork Ps E N = []) :
      ValidCANode Ps E N (.final (caActiveParts Ps N))
  -- Consistency check node picking `pr in caWork Ps E N`.
  | cons_node (E N : List PosPair) (pr : PosPair) (eqB neqB : CATree I)
      (hpr : Membership.mem (caWork Ps E N) pr)
      (heq : ValidCANode Ps (pr :: E) N eqB)
      (hneq : ValidCANode Ps E (pr :: N) neqB) :
      ValidCANode Ps E N (.consNode pr eqB neqB)

/-- Every recursive call of `constructCATreeAux` satisfies `ValidCANode`. -/
theorem constructCATreeAux_valid {I : Type} (Ps : List (IndexedPartition I))
    (select : List PosPair -> PosPair) :
    forall (n : Nat) (E N : List PosPair),
      pendingPairsCount (allPartitionPairs Ps) E N <= n ->
      ValidCANode Ps E N (constructCATreeAux Ps select E N) := by
  intro n
  induction n with
  | zero =>
    intro E N hle
    rw [constructCATreeAux]
    by_cases hwork : caWork Ps E N = []
    . simp only [hwork, dite_true]; exact ValidCANode.final_leaf E N hwork
    . simp only [hwork, dite_false]
      have hprops := mem_caWork_props (safeSelectPair_mem select hwork)
      have hlt := pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
  | succ k ih =>
    intro E N hle
    rw [constructCATreeAux]
    by_cases hwork : caWork Ps E N = []
    . simp only [hwork, dite_true]; exact ValidCANode.final_leaf E N hwork
    . simp only [hwork, dite_false]
      let pr := safeSelectPair select (caWork Ps E N) hwork
      have hpr : Membership.mem (caWork Ps E N) pr := safeSelectPair_mem select hwork
      have hprops := mem_caWork_props hpr
      have hltE := pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      have hltN := pendingPairsCount_cons_N_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
      exact ValidCANode.cons_node E N pr _ _ hpr
        (ih (pr :: E) N (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltE hle)))
        (ih E (pr :: N) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hltN hle)))

/-- Root validity: `constructCATree Ps select` satisfies `ValidCANode Ps [] []`. -/
theorem constructCATree_valid {I : Type} (Ps : List (IndexedPartition I))
    (select : List PosPair -> PosPair) :
    ValidCANode Ps [] [] (constructCATree Ps select) :=
  constructCATreeAux_valid Ps select (pendingPairsCount (allPartitionPairs Ps) [] []) [] [] (Nat.le_refl _)

/-- Consistency of a term `t` with accumulated equality/inequality sets `(E, N)` (`(E, N) |= t`, `Sec. 4.2`). -/
def PairsConsistent {F W : Type} (E N : List PosPair) (t : Term F W) : Prop :=
  (forall pr : PosPair, Membership.mem E pr -> termSubtermEq t pr.fst pr.snd) /\
  (forall pr : PosPair, Membership.mem N pr -> Not (termSubtermEq t pr.fst pr.snd))

/-- Empty constraints `([], [])` hold vacuously for every term `t`. -/
theorem pairsConsistent_nil {F W : Type} (t : Term F W) : PairsConsistent [] [] t :=
  And.intro (fun _ h => by cases h) (fun _ h => by cases h)

/-- Deterministic reachability relation `CAReachesState M t s tgt` along `evalCAFrom`. -/
inductive CAReachesState {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M : CA I) (t : Term F W) : Nat -> Nat -> Prop where
  -- Reflexive zero-step reachability.
  | refl (s : Nat) : CAReachesState M t s s
  -- Equal (`check`) transition step.
  | step_eq {s eqT neqT tgt : Nat} {pr : PosPair} :
      M.states[s]? = some (.consSt pr eqT neqT) ->
      termSubtermEqB t pr.fst pr.snd = true ->
      CAReachesState M t eqT tgt ->
      CAReachesState M t s tgt
  -- Unequal (`cross`) transition step.
  | step_neq {s eqT neqT tgt : Nat} {pr : PosPair} :
      M.states[s]? = some (.consSt pr eqT neqT) ->
      termSubtermEqB t pr.fst pr.snd = false ->
      CAReachesState M t neqT tgt ->
      CAReachesState M t s tgt

/-- Transitivity of `CAReachesState`. -/
theorem caReachesState_trans {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} {t : Term F W} {a b c : Nat}
    (h1 : CAReachesState M t a b) (h2 : CAReachesState M t b c) : CAReachesState M t a c := by
  induction h1 with
  | refl _ => exact h2
  | step_eq hs hb _ ih => exact CAReachesState.step_eq hs hb (ih h2)
  | step_neq hs hb _ ih => exact CAReachesState.step_neq hs hb (ih h2)

/-- Forward ordering implies monotonicity `s <= tgt` along `CAReachesState`. -/
theorem caReachesState_le {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {t : Term F W} {s tgt : Nat}
    (hr : CAReachesState M t s tgt) : s <= tgt := by
  induction hr with
  | refl u => exact Nat.le_refl u
  | @step_eq u eqT _ _ _ hs _ _ ih =>
    have hsp := hord u; rw [hs] at hsp
    exact Nat.le_trans (Nat.le_of_lt hsp.1) ih
  | @step_neq u _ neqT _ _ hs _ _ ih =>
    have hsp := hord u; rw [hs] at hsp
    exact Nat.le_trans (Nat.le_of_lt hsp.2.2.1) ih

/-- Reachability inside a `CASliceMatchesTree` stays within `[base, base + size)`. -/
theorem caReachesState_bounds_of_slice {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} {tree : CATree I} {base s tgt : Nat} {t : Term F W}
    (hsl : CASliceMatchesTree M.states base tree)
    (hs1 : base <= s) (hs2 : s < base + tree.size)
    (hr : CAReachesState M t s tgt) : tgt < base + tree.size := by
  induction hr with
  | refl _ => exact hs2
  | @step_eq u eqT _ _ _ hsu _ _ ih =>
    have hb := ca_deltaC_bounds_of_slice tree base u eqT true hsl hs1 hs2 (by simp [CA.deltaC, hsu])
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2
  | @step_neq u _ neqT _ _ hsu _ _ ih =>
    have hb := ca_deltaC_bounds_of_slice tree base u neqT false hsl hs1 hs2 (by simp [CA.deltaC, hsu])
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2

/-- A final state has no outgoing `CAReachesState` transitions. -/
theorem caReachesState_of_final {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} {t : Term F W} {s1 s2 : Nat} {parts : List (IndexedPartition I)}
    (hs : M.states[s1]? = some (.finalSt parts)) (hr : CAReachesState M t s1 s2) : s1 = s2 := by
  cases hr with
  | refl _ => rfl
  | step_eq h _ _ => rw [hs] at h; cases h
  | step_neq h _ _ => rw [hs] at h; cases h

/-- Evaluation invariance along `CAReachesState`. -/
theorem evalCAFrom_eq_of_caReachesState {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {t : Term F W} {s tgt : Nat}
    (hr : CAReachesState M t s tgt) :
    evalCAFrom M hord t s = evalCAFrom M hord t tgt := by
  induction hr with
  | refl _ => rfl
  | step_eq hs hb _ ih => rw [evalCAFrom_cons_eq hord t hs hb]; exact ih
  | step_neq hs hb _ ih => rw [evalCAFrom_cons_neq hord t hs hb]; exact ih

/-- Uniqueness of reachable final state in any `CA`. -/
theorem caReachesState_unique_final {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} {t : Term F W} {s s1 s2 : Nat} {p1 p2 : List (IndexedPartition I)}
    (hr1 : CAReachesState M t s s1) (hs1 : M.states[s1]? = some (.finalSt p1))
    (hr2 : CAReachesState M t s s2) (hs2 : M.states[s2]? = some (.finalSt p2)) : s1 = s2 := by
  revert hr2
  induction hr1 with
  | refl _ => intro hr2; exact caReachesState_of_final hs1 hr2
  | step_eq hs hb _ ih =>
    intro hr2
    cases hr2 with
    | refl _ => rw [hs] at hs2; cases hs2
    | step_eq hs' hb' hr2' => rw [hs] at hs'; cases hs'; exact ih hs1 hr2'
    | step_neq hs' hb' _ => rw [hs] at hs'; cases hs'; rw [hb] at hb'; cases hb'
  | step_neq hs hb _ ih =>
    intro hr2
    cases hr2 with
    | refl _ => rw [hs] at hs2; cases hs2
    | step_eq hs' hb' _ => rw [hs] at hs'; cases hs'; rw [hb] at hb'; cases hb'
    | step_neq hs' hb' hr2' => rw [hs] at hs'; cases hs'; exact ih hs1 hr2'

/-- Every state `s` inside a compiled `ValidCANode` slice corresponds to a unique `(subE, subN, subTree)`
preserving `allPartitionPairs` containment and `CAReachesState M t base s <-> PairsConsistent subE subN t`. -/
theorem ca_slice_state_spec {F W I : Type} [DecidableEq F] [DecidableEq W]
    {Ps : List (IndexedPartition I)} {M : CA I} (hord : M.ForwardOrdered) :
    forall (tree : CATree I) (base : Nat) (E N : List PosPair),
      CASliceMatchesTree M.states base tree ->
      ValidCANode Ps E N tree ->
      (forall q, Membership.mem E q -> Membership.mem (allPartitionPairs Ps) q) ->
      (forall q, Membership.mem N q -> Membership.mem (allPartitionPairs Ps) q) ->
      forall s : Nat, base <= s -> s < base + tree.size ->
        Exists fun subE : List PosPair => Exists fun subN : List PosPair =>
          Exists fun subTree : CATree I =>
            ValidCANode Ps subE subN subTree /\
            CASliceMatchesTree M.states s subTree /\
            (forall q, Membership.mem subE q -> Membership.mem (allPartitionPairs Ps) q) /\
            (forall q, Membership.mem subN q -> Membership.mem (allPartitionPairs Ps) q) /\
            (forall t : Term F W, PairsConsistent subE subN t -> PairsConsistent E N t) /\
            (forall t : Term F W, PairsConsistent E N t ->
              (CAReachesState M t base s <-> PairsConsistent subE subN t)) := by
  intro tree
  induction tree with
  | final parts =>
    intro base E N hsl hv hEall hNall s hs1 hs2
    have heq : s = base := Nat.le_antisymm (Nat.le_of_lt_succ hs2) hs1
    subst heq
    exact Exists.intro E (Exists.intro N (Exists.intro (.final parts) (And.intro hv
      (And.intro hsl (And.intro hEall (And.intro hNall (And.intro (fun _ h => h) (fun _ h =>
        Iff.intro (fun _ => h) (fun _ => CAReachesState.refl s)))))))))
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base E N hsl hv hEall hNall s hs1 hs2
    cases hv with | cons_node _ _ _ _ _ hpr hvEq hvNeq =>
      have hhead := caSlice_cons_head hsl
      have hsz : (CATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
      have hpr_all := (mem_caWork_props hpr).1
      by_cases hs0 : s = base
      . subst hs0
        exact Exists.intro E (Exists.intro N (Exists.intro (.consNode pr eqB neqB)
          (And.intro (ValidCANode.cons_node E N pr eqB neqB hpr hvEq hvNeq)
            (And.intro hsl (And.intro hEall (And.intro hNall (And.intro (fun _ h => h) (fun _ h =>
              Iff.intro (fun _ => h) (fun _ => CAReachesState.refl s)))))))))
      . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun h => hs0 h.symm)
        cases Nat.lt_or_ge s (base + 1 + eqB.size) with
        | inl hlt_eq =>
          have hEall' : forall q, Membership.mem (pr :: E) q -> Membership.mem (allPartitionPairs Ps) q := by
            intro q hq; cases hq with | head => exact hpr_all | tail _ hm => exact hEall q hm
          have hih := ihEq (base + 1) (pr :: E) N (caSlice_eq_child hsl) hvEq hEall' hNall s hs_gt hlt_eq
          cases hih with | intro subE r1 => cases r1 with | intro subN r2 => cases r2 with | intro subTree hs_sub =>
            refine Exists.intro subE (Exists.intro subN (Exists.intro subTree
              (And.intro hs_sub.1 (And.intro hs_sub.2.1 (And.intro hs_sub.2.2.1
                (And.intro hs_sub.2.2.2.1 (And.intro ?_ ?_)))))))
            . intro t ht
              have h1 := hs_sub.2.2.2.2.1 t ht
              exact And.intro (fun q hq => h1.1 q (List.mem_cons_of_mem pr hq)) h1.2
            . intro t hEN
              constructor
              . intro hr
                cases hr with
                | refl _ => exact False.elim (Nat.not_lt_of_ge hs_gt (nat_lt_succ base))
                | step_eq hst hb hrest =>
                  rw [hhead] at hst; cases hst
                  have hEN' : PairsConsistent (pr :: E) N t :=
                    And.intro (fun q hq => by
                      cases hq with
                      | head => exact (termSubtermEqB_iff t pr.fst pr.snd).mp hb
                      | tail _ hq' => exact hEN.1 q hq') hEN.2
                  exact (hs_sub.2.2.2.2.2 t hEN').mp hrest
                | step_neq hst _ hrest =>
                  rw [hhead] at hst; cases hst
                  exact False.elim (Nat.not_lt_of_ge (caReachesState_le hord hrest) hlt_eq)
              . intro hsub
                have h1 := hs_sub.2.2.2.2.1 t hsub
                have hb : termSubtermEqB t pr.fst pr.snd = true :=
                  (termSubtermEqB_iff t pr.fst pr.snd).mpr (h1.1 pr List.mem_cons_self)
                exact CAReachesState.step_eq hhead hb ((hs_sub.2.2.2.2.2 t h1).mpr hsub)
        | inr hge_neq =>
          have hNall' : forall q, Membership.mem (pr :: N) q -> Membership.mem (allPartitionPairs Ps) q := by
            intro q hq; cases hq with | head => exact hpr_all | tail _ hm => exact hNall q hm
          have hlt_neq : s < base + 1 + eqB.size + neqB.size := by
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc] at hs2; exact hs2
          have hih := ihNeq (base + 1 + eqB.size) E (pr :: N) (caSlice_neq_child hsl)
            hvNeq hEall hNall' s hge_neq hlt_neq
          cases hih with | intro subE r1 => cases r1 with | intro subN r2 => cases r2 with | intro subTree hs_sub =>
            refine Exists.intro subE (Exists.intro subN (Exists.intro subTree
              (And.intro hs_sub.1 (And.intro hs_sub.2.1 (And.intro hs_sub.2.2.1
                (And.intro hs_sub.2.2.2.1 (And.intro ?_ ?_)))))))
            . intro t ht
              have h1 := hs_sub.2.2.2.2.1 t ht
              exact And.intro h1.1 (fun q hq => h1.2 q (List.mem_cons_of_mem pr hq))
            . intro t hEN
              constructor
              . intro hr
                cases hr with
                | refl _ =>
                  exact False.elim (Nat.not_lt_of_ge hge_neq
                    (Nat.lt_of_lt_of_le (nat_lt_succ base) (Nat.le_add_right _ _)))
                | step_eq hst _ hrest =>
                  rw [hhead] at hst; cases hst
                  have hbd := caReachesState_bounds_of_slice (caSlice_eq_child hsl)
                    (Nat.le_refl _) (Nat.lt_add_of_pos_right (caTree_size_pos eqB)) hrest
                  exact False.elim (Nat.not_lt_of_ge hge_neq hbd)
                | step_neq hst hb hrest =>
                  rw [hhead] at hst; cases hst
                  have hneq : Not (termSubtermEq t pr.fst pr.snd) := fun he => by
                    rw [(termSubtermEqB_iff t pr.fst pr.snd).mpr he] at hb; cases hb
                  have hEN' : PairsConsistent E (pr :: N) t :=
                    And.intro hEN.1 (fun q hq => by
                      cases hq with
                      | head => exact hneq
                      | tail _ hq' => exact hEN.2 q hq')
                  exact (hs_sub.2.2.2.2.2 t hEN').mp hrest
              . intro hsub
                have h1 := hs_sub.2.2.2.2.1 t hsub
                have hb : termSubtermEqB t pr.fst pr.snd = false := by
                  cases hb' : termSubtermEqB t pr.fst pr.snd with
                  | false => rfl
                  | true =>
                    exact False.elim (h1.2 pr List.mem_cons_self
                      ((termSubtermEqB_iff t pr.fst pr.snd).mp hb'))
                exact CAReachesState.step_neq hhead hb ((hs_sub.2.2.2.2.2 t h1).mpr hsub)

/-- Every term `t` reaches a final leaf `(s_fin, subE, subN, parts)` from the root of a `ValidCANode`. -/
theorem ca_eval_reaches_final {F W I : Type} [DecidableEq F] [DecidableEq W]
    {Ps : List (IndexedPartition I)} {M : CA I} :
    forall (tree : CATree I) (base : Nat) (E N : List PosPair) (t : Term F W),
      CASliceMatchesTree M.states base tree ->
      ValidCANode Ps E N tree ->
      PairsConsistent E N t ->
      Exists fun s_fin : Nat => Exists fun subE : List PosPair => Exists fun subN : List PosPair =>
        Exists fun parts : List (IndexedPartition I) =>
          base <= s_fin /\ s_fin < base + tree.size /\
          M.states[s_fin]? = some (.finalSt parts) /\
          ValidCANode Ps subE subN (.final parts) /\
          CAReachesState M t base s_fin /\
          PairsConsistent subE subN t /\
          evalCATree tree t = parts := by
  intro tree
  induction tree with
  | final parts =>
    intro base E N t hsl hv hEN
    have hget := getElem?_of_caSlice hsl (k := 0) (by simp [compileCATree])
    rw [Nat.add_zero] at hget
    simp only [compileCATree, List.getElem_cons_zero] at hget
    exact Exists.intro base (Exists.intro E (Exists.intro N (Exists.intro parts
      (And.intro (Nat.le_refl base) (And.intro (Nat.lt_succ_self base)
        (And.intro hget (And.intro hv (And.intro (CAReachesState.refl base) (And.intro hEN rfl)))))))))
  | consNode pr eqB neqB ihEq ihNeq =>
    intro base E N t hsl hv hEN
    cases hv with | cons_node _ _ _ _ _ _ hvEq hvNeq =>
      have hhead := caSlice_cons_head hsl
      have hsz : (CATree.consNode pr eqB neqB).size = 1 + eqB.size + neqB.size := rfl
      cases hb : termSubtermEqB t pr.fst pr.snd with
      | true =>
        have hEN' : PairsConsistent (pr :: E) N t :=
          And.intro (fun q hq => by
            cases hq with
            | head => exact (termSubtermEqB_iff t pr.fst pr.snd).mp hb
            | tail _ hq' => exact hEN.1 q hq') hEN.2
        have hih := ihEq (base + 1) (pr :: E) N t (caSlice_eq_child hsl) hvEq hEN'
        cases hih with | intro sf r1 => cases r1 with | intro sE r2 =>
          cases r2 with | intro sN r3 => cases r3 with | intro parts hsf =>
            refine Exists.intro sf (Exists.intro sE (Exists.intro sN (Exists.intro parts
              (And.intro (Nat.le_trans (Nat.le_succ base) hsf.1)
                (And.intro ?_ (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1
                  (And.intro (CAReachesState.step_eq hhead hb hsf.2.2.2.2.1)
                    (And.intro hsf.2.2.2.2.2.1 (by simp [evalCATree, hb, hsf.2.2.2.2.2.2]))))))))))
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]; exact Nat.lt_of_lt_of_le hsf.2.1 (Nat.le_add_right _ _)
      | false =>
        have hneq : Not (termSubtermEq t pr.fst pr.snd) := fun he => by
          rw [(termSubtermEqB_iff t pr.fst pr.snd).mpr he] at hb; cases hb
        have hEN' : PairsConsistent E (pr :: N) t :=
          And.intro hEN.1 (fun q hq => by
            cases hq with
            | head => exact hneq
            | tail _ hq' => exact hEN.2 q hq')
        have hih := ihNeq (base + 1 + eqB.size) E (pr :: N) t (caSlice_neq_child hsl) hvNeq hEN'
        cases hih with | intro sf r1 => cases r1 with | intro sE r2 =>
          cases r2 with | intro sN r3 => cases r3 with | intro parts hsf =>
            refine Exists.intro sf (Exists.intro sE (Exists.intro sN (Exists.intro parts
              (And.intro (Nat.le_trans (Nat.le_trans (Nat.le_succ base) (Nat.le_add_right _ _)) hsf.1)
                (And.intro ?_ (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1
                  (And.intro (CAReachesState.step_neq hhead hb hsf.2.2.2.2.1)
                    (And.intro hsf.2.2.2.2.2.1 (by simp [evalCATree, hb, hsf.2.2.2.2.2.2]))))))))))
            rw [hsz, <- Nat.add_assoc, <- Nat.add_assoc]; exact hsf.2.1

/-- Helper: `List.filter` preserves `List.Nodup`. -/
theorem nodup_filter_list {alpha : Type} (p : alpha -> Bool) (xs : List alpha)
    (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a with
    | false => simp only [Bool.false_eq_true, ite_false]; exact ih h.2
    | true =>
      simp only [ite_true, List.nodup_cons]
      exact And.intro (fun hm => h.1 (List.mem_filter.mp hm).1) (ih h.2)

/-- Helper: adding `pr in caWork Ps E N` to `E` strictly decreases `(caWork Ps _ _).length`. -/
theorem caWork_length_cons_E_lt {I : Type} (Ps : List (IndexedPartition I)) (E N : List PosPair)
    {pr : PosPair} (hpr : Membership.mem (caWork Ps E N) pr) :
    (caWork Ps (pr :: E) N).length < (caWork Ps E N).length := by
  unfold caWork
  refine filter_length_lt_of_imp_witness ?_ (x0 := pr) (List.mem_filter.mp hpr).1 ?_ ?_
  . intro x hx
    simp only [Bool.not_eq_true'] at hx |-
    cases he : E.elem x with
    | false => rfl
    | true =>
      have hm : Membership.mem (pr :: E) x := List.mem_cons_of_mem pr (mem_of_elem_eq_true he)
      rw [elem_eq_true_of_mem hm] at hx; cases hx
  . exact (List.mem_filter.mp hpr).2
  . simp [List.elem]

/-- Helper: adding `pr in caWork Ps E N` to `N` strictly decreases `(caWork Ps _ _).length`. -/
theorem caWork_length_cons_N_lt {I : Type} (Ps : List (IndexedPartition I)) (E N : List PosPair)
    {pr : PosPair} (hpr : Membership.mem (caWork Ps E N) pr) :
    (caWork Ps E (pr :: N)).length < (caWork Ps E N).length := by
  have hsub : forall x : PosPair, Membership.mem (caWork Ps E (pr :: N)) x ->
      Membership.mem (caWork Ps E N) x := by
    intro x hx
    have hm := mem_caWork_iff.mp hx
    refine mem_caWork_iff.mpr (And.intro ?_ hm.2)
    cases hm.1 with | intro ip hip =>
      exact Exists.intro ip (And.intro hip.1
        (And.intro (fun q hq hN => hip.2.1 q hq (List.mem_cons_of_mem pr hN)) hip.2.2))
  have hnot : Not (Membership.mem (caWork Ps E (pr :: N)) pr) := by
    intro hm
    exact (mem_caWork_props hm).2.2 List.mem_cons_self
  have hnd1 : (caWork Ps E (pr :: N)).Nodup := by
    unfold caWork; exact nodup_filter_list _ _ (nodup_dedupList _)
  have hlen_le : forall (xs ys : List PosPair), xs.Nodup ->
      (forall x, Membership.mem xs x -> Membership.mem ys x) ->
      Not (Membership.mem xs pr) -> Membership.mem ys pr ->
      xs.length < ys.length := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ _ _ hpr_y
      cases ys with | nil => cases hpr_y | cons _ _ => exact Nat.zero_lt_succ _
    | cons a as iha =>
      intro ys hnd_a hsub_a hnot_a hpr_y
      simp only [List.nodup_cons] at hnd_a
      have ha_y : Membership.mem ys a := hsub_a a List.mem_cons_self
      have ha_ne_pr : Not (a = pr) := fun he => hnot_a (by rw [he]; exact List.mem_cons_self)
      have hlen_rm := filter_length_lt_of_imp_witness (xs := ys)
        (p := fun x => !(x == a)) (q := fun _ => true) (fun _ _ => rfl) (x0 := a) ha_y rfl
        (by simp)
      have hsub_rm : forall x, Membership.mem as x ->
          Membership.mem (ys.filter (fun z => !(z == a))) x := by
        intro x hx
        refine List.mem_filter.mpr (And.intro (hsub_a x (List.mem_cons_of_mem a hx)) ?_)
        cases hxa : (x == a) with
        | false => rfl
        | true =>
          have heq : x = a := beq_iff_eq.mp hxa
          subst heq; exact False.elim (hnd_a.1 hx)
      have hpr_rm : Membership.mem (ys.filter (fun z => !(z == a))) pr := by
        refine List.mem_filter.mpr (And.intro hpr_y ?_)
        cases hpa : (pr == a) with
        | false => rfl
        | true => exact False.elim (ha_ne_pr (beq_iff_eq.mp hpa).symm)
      have hih := iha (ys.filter (fun z => !(z == a))) hnd_a.2 hsub_rm
        (fun hm => hnot_a (List.mem_cons_of_mem a hm)) hpr_rm
      have hfilt_le : (ys.filter (fun _ => true)).length = ys.length := by
        induction ys with | nil => rfl | cons _ _ _ => simp
      rw [hfilt_le] at hlen_rm
      exact Nat.lt_of_le_of_lt hih hlen_rm
  exact hlen_le (caWork Ps E (pr :: N)) (caWork Ps E N) hnd1 hsub hnot hpr

/-- Lemma 4.6 (`lem4_6_ca_construct_terminates`): `constructCA Ps select` terminates with a
tree-structured `ForwardOrdered` CA satisfying `ValidCANode Ps [] []`, and every branch step strictly
reduces `(caWork Ps E N).length`. -/
theorem lem4_6_ca_construct_terminates {I : Type} (Ps : List (IndexedPartition I))
    (select : List PosPair -> PosPair) :
    let tree := constructCATree Ps select
    let M := constructCA Ps select
    M.ForwardOrdered /\
    M.IsTree /\
    ValidCANode Ps [] [] tree /\
    (forall E N pr, Membership.mem (caWork Ps E N) pr ->
      (caWork Ps (pr :: E) N).length < (caWork Ps E N).length /\
      (caWork Ps E (pr :: N)).length < (caWork Ps E N).length) :=
  And.intro (compileCA_forwardOrdered _)
    (And.intro (compileCA_isTree _)
      (And.intro (constructCATree_valid Ps select)
        (fun E N _ hpr => And.intro (caWork_length_cons_E_lt Ps E N hpr)
          (caWork_length_cons_N_lt Ps E N hpr))))

/-- Lemma 4.7 (`lem4_7_ca_consistency`): `constructCA Ps select` is well-formed - every state `s`
reached during evaluation on `t` satisfies `(E(s), N(s)) |= t`, and every `t` reaches a unique final
state `s_fin` with empty `caWork` and `evalCA Ps select t = evalCAFrom M hord t s_fin`. -/
theorem lem4_7_ca_consistency {F W I : Type} [DecidableEq F] [DecidableEq W]
    (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) (t : Term F W) :
    let tree := constructCATree Ps select
    let M := constructCA Ps select
    let hord := compileCA_forwardOrdered tree
    (forall s : Nat, CAReachesState M t 0 s ->
      Exists fun subE : List PosPair => Exists fun subN : List PosPair =>
        Exists fun subTree : CATree I =>
          ValidCANode Ps subE subN subTree /\
          CASliceMatchesTree M.states s subTree /\
          PairsConsistent subE subN t /\
          evalCA Ps select t = evalCAFrom M hord t s) /\
    (Exists fun s_fin : Nat => Exists fun subE : List PosPair => Exists fun subN : List PosPair =>
      Exists fun parts : List (IndexedPartition I) =>
        M.states[s_fin]? = some (.finalSt parts) /\
        CAReachesState M t 0 s_fin /\
        ValidCANode Ps subE subN (.final parts) /\
        PairsConsistent subE subN t /\
        evalCA Ps select t = parts /\
        forall s2 p2, M.states[s2]? = some (.finalSt p2) -> CAReachesState M t 0 s2 -> s2 = s_fin) := by
  dsimp only
  let tree := constructCATree Ps select
  let M := compileCA tree
  have hord := compileCA_forwardOrdered tree
  have hv := constructCATree_valid Ps select
  constructor
  . intro s hr
    have hs_lt : s < 0 + tree.size := caReachesState_bounds_of_slice (M := M) (caSlice_root tree)
      (Nat.le_refl 0) (by rw [Nat.zero_add]; exact caTree_size_pos tree) hr
    cases ca_slice_state_spec (F := F) (W := W) (M := M) hord tree 0 [] [] (caSlice_root tree) hv
        (fun _ h => by cases h) (fun _ h => by cases h) s (Nat.zero_le s) hs_lt with
      | intro subE r1 =>
      cases r1 with | intro subN r2 => cases r2 with | intro subTree h =>
        exact Exists.intro subE (Exists.intro subN (Exists.intro subTree
          (And.intro h.1 (And.intro h.2.1 (And.intro ((h.2.2.2.2.2 t (pairsConsistent_nil t)).mp hr)
            (evalCAFrom_eq_of_caReachesState hord hr))))))
  . cases ca_eval_reaches_final (M := M) tree 0 [] [] t (caSlice_root tree) hv (pairsConsistent_nil t) with
    | intro sf r1 => cases r1 with | intro sE r2 => cases r2 with | intro sN r3 =>
      cases r3 with | intro parts hsf =>
        have heq : evalCA Ps select t = parts := (evalCA_compile_eq tree t).1.trans hsf.2.2.2.2.2.2
        exact Exists.intro sf (Exists.intro sE (Exists.intro sN (Exists.intro parts
          (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.2.1 (And.intro hsf.2.2.2.1
            (And.intro hsf.2.2.2.2.2.1 (And.intro heq (fun s2 p2 hs2 hr2 =>
              caReachesState_unique_final hr2 hs2 hsf.2.2.2.2.1 hsf.2.2.1)))))))))

/-- Theorem 4.8 (`thm4_8_ca_correct`): for every indexed family of partitions `Ps`, arbitrary selection
function `select`, and term `t`, `evalCA Ps select t` returns precisely the partitions in `Ps` with
respect to which `t` is consistent. -/
theorem thm4_8_ca_correct {F W I : Type} [DecidableEq F] [DecidableEq W]
    (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) (t : Term F W) :
    forall ip : IndexedPartition I,
      Membership.mem (evalCA Ps select t) ip <->
        Membership.mem Ps ip /\ ConsistentPartition t ip.1 := by
  cases (lem4_7_ca_consistency Ps select t).2 with
  | intro sf r1 => cases r1 with | intro sE r2 => cases r2 with | intro sN r3 =>
    cases r3 with | intro parts hsf =>
      have hv := hsf.2.2.1
      cases hv with | final_leaf _ _ hwork =>
        have hEN := hsf.2.2.2.1
        rw [hsf.2.2.2.2.1]
        intro ip
        constructor
        . intro hmem
          have hf := List.mem_filter.mp hmem
          refine And.intro hf.1 ((consistentPartition_iff_forall_pair t ip.1).mpr (fun pr hpr => ?_))
          by_cases hE : Membership.mem sE pr
          . exact hEN.1 pr hE
          . have hpin : Membership.mem (caWork Ps sE sN) pr :=
              mem_caWork_iff.mpr (And.intro (Exists.intro ip
                (And.intro hf.1 (And.intro ((partConsistentWithN_iff sN ip.1).mp hf.2) hpr))) hE)
            rw [hwork] at hpin; cases hpin
        . intro hpair
          refine List.mem_filter.mpr (And.intro hpair.1 ((partConsistentWithN_iff sN ip.1).mpr ?_))
          intro pr hpr hN
          exact hEN.2 pr hN ((consistentPartition_iff_forall_pair t ip.1).mp hpair.2 pr hpr)

/-- Two-phase non-linear matcher composing `matchAPMA` (`Thm. 3.8`) with `evalCA` (`Thm. 4.8`). -/
def twoPhaseAPMACAMatch {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I))
    (selAPMA : List Pos -> Pos) (prune : Bool) (selCA : List PosPair -> PosPair)
    (t : Term F W) : List (IndexedPattern F V I) :=
  let Lr := renameIndexed L
  let linMatches := matchAPMA ar (Lr.map (fun r => (r.1.1, r.2))) selAPMA prune t
  let caMatches := evalCA (Lr.map (fun r => (r.1.2, r.2))) selCA t
  L.filter (fun pr =>
    linMatches.any (fun m => m.2 == pr.2 && m.1 == rename1 pr.1 []) &&
    caMatches.any (fun c => c.2 == pr.2 && c.1 == renamePartition pr.1))

/-- Corollary 4.8 (`cor4_8_apma_ca_two_phase`): composing `matchAPMA` and `evalCA` solves the
well-arity indexed non-linear pattern matching problem (`Lem. 4.4` + `Thm. 3.8` + `Thm. 4.8`). -/
theorem cor4_8_apma_ca_two_phase {F V W I : Type}
    [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (selAPMA : List Pos -> Pos) (prune : Bool) (selCA : List PosPair -> PosPair)
    (hne : Not (L = []))
    (hpat : forall pr, Membership.mem L pr -> TermIsPattern pr.1 /\ pr.1.WellArity ar)
    (huniq : forall p q : IndexedPattern F V I,
      Membership.mem L p -> Membership.mem L q -> p.2 = q.2 -> p = q) :
    forall t : Term F W, t.WellArity ar -> forall pr : IndexedPattern F V I,
      Membership.mem (twoPhaseAPMACAMatch ar L selAPMA prune selCA t) pr <->
        Membership.mem L pr /\ TermMatches pr.1 t := by
  let Lr := renameIndexed L
  let Llin := Lr.map (fun r => (r.1.1, r.2))
  let Ps := Lr.map (fun r => (r.1.2, r.2))
  have hroot : APMARootPrecond ar Llin := by
    refine And.intro ?_ ?_
    . intro hnil
      cases L with
      | nil => exact hne rfl
      | cons _ _ => simp [Llin, Lr, renameIndexed] at hnil
    . intro p hp
      simp only [Llin, Lr, renameIndexed, List.mem_map] at hp
      cases hp with | intro r hr =>
        cases hr.1 with | intro orig horig =>
          have hp_eq : (rename1 orig.1 [], orig.2) = p := by
            rw [<- hr.2, <- horig.2]; rfl
          rw [<- hp_eq]
          have ho := hpat orig horig.1
          exact And.intro (rename1_isPattern [] ho.1)
            (And.intro (rename1_isPosAnnotated orig.1) (rename1_wellArity [] ho.2))
  intro t hwt pr
  unfold twoPhaseAPMACAMatch
  simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  . intro h
    refine And.intro h.1 ?_
    cases h.2.1 with | intro m hm =>
      cases h.2.2 with | intro c hc =>
        have hlin := (thm3_8_correctness_apma (W := W) selAPMA prune hroot t hwt m).mp hm.1
        have hca := (thm4_8_ca_correct Ps selCA t c).mp hc.1
        have hm1 : TermMatches (rename1 pr.1 []) t := by rw [<- hm.2.2]; exact hlin.2
        have hc1 : ConsistentPartition t (renamePartition pr.1) := by rw [<- hc.2.2]; exact hca.2
        exact ((lem4_3_rename pr.1).2.2.2 t).mpr (And.intro hm1 hc1)
  . intro h
    have hr := ((lem4_3_rename pr.1).2.2.2 t).mp h.2
    refine And.intro h.1 (And.intro ?_ ?_)
    . refine Exists.intro (rename1 pr.1 [], pr.2) (And.intro ?_ (And.intro rfl rfl))
      refine (thm3_8_correctness_apma (W := W) selAPMA prune hroot t hwt _).mpr (And.intro ?_ hr.1)
      simp only [Llin, Lr, renameIndexed, List.mem_map]
      exact Exists.intro (renameTerm pr.1, pr.2)
        (And.intro (Exists.intro pr (And.intro h.1 rfl)) rfl)
    . refine Exists.intro (renamePartition pr.1, pr.2) (And.intro ?_ (And.intro rfl rfl))
      refine (thm4_8_ca_correct Ps selCA t _).mpr (And.intro ?_ hr.2)
      simp only [Ps, Lr, renameIndexed, List.mem_map]
      exact Exists.intro (renameTerm pr.1, pr.2)
        (And.intro (Exists.intro pr (And.intro h.1 rfl)) rfl)

/-! ## Section 3: CA Redundancy and Removal (`Def. 4.10` and `Lem. 4.11`) -/

/-- Definition 4.10 (`check`-redundant state): `s` always evaluates identically to `delta(s, check)`. -/
def CAStateEqRedundant {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M : CA I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun eqT : Nat =>
    M.deltaC s true = some eqT /\
    forall t : Term F W, CAReachesState M t 0 s -> evalCAFrom M hord t s = evalCAFrom M hord t eqT

/-- Definition 4.10 (`cross`-redundant state): `s` always evaluates identically to `delta(s, cross)`. -/
def CAStateNeqRedundant {F W I : Type} [DecidableEq F] [DecidableEq W]
    (M : CA I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun neqT : Nat =>
    M.deltaC s false = some neqT /\
    forall t : Term F W, CAReachesState M t 0 s -> evalCAFrom M hord t s = evalCAFrom M hord t neqT

/-- Control-flow `check`-forced state (`Lem. 4.11` hypothesis): every term reaching `s` satisfies `t[p] = t[q]`. -/
def CAStateEqForced {F W I : Type} [DecidableEq F] [DecidableEq W] (M : CA I) (s : Nat) : Prop :=
  Exists fun pr : PosPair => Exists fun eqT : Nat => Exists fun neqT : Nat =>
    M.states[s]? = some (.consSt pr eqT neqT) /\
    forall t : Term F W, CAReachesState M t 0 s -> termSubtermEq t pr.fst pr.snd

/-- Control-flow `cross`-forced state (`Lem. 4.11` hypothesis): every term reaching `s` satisfies `t[p] != t[q]`. -/
def CAStateNeqForced {F W I : Type} [DecidableEq F] [DecidableEq W] (M : CA I) (s : Nat) : Prop :=
  Exists fun pr : PosPair => Exists fun eqT : Nat => Exists fun neqT : Nat =>
    M.states[s]? = some (.consSt pr eqT neqT) /\
    forall t : Term F W, CAReachesState M t 0 s -> Not (termSubtermEq t pr.fst pr.snd)

/-- Every `CAStateEqForced` state is `CAStateEqRedundant`. -/
theorem caStateEqRedundant_of_forced {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {s : Nat} (hf : CAStateEqForced (F := F) (W := W) M s) :
    CAStateEqRedundant (F := F) (W := W) M hord s := by
  cases hf with | intro pr r1 => cases r1 with | intro eqT r2 => cases r2 with | intro neqT h =>
    refine Exists.intro eqT (And.intro (by simp [CA.deltaC, h.1]) (fun t hr => ?_))
    exact evalCAFrom_cons_eq hord t h.1 ((termSubtermEqB_iff t pr.fst pr.snd).mpr (h.2 t hr))

/-- Every `CAStateNeqForced` state is `CAStateNeqRedundant`. -/
theorem caStateNeqRedundant_of_forced {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {s : Nat} (hf : CAStateNeqForced (F := F) (W := W) M s) :
    CAStateNeqRedundant (F := F) (W := W) M hord s := by
  cases hf with | intro pr r1 => cases r1 with | intro eqT r2 => cases r2 with | intro neqT h =>
    refine Exists.intro neqT (And.intro (by simp [CA.deltaC, h.1]) (fun t hr => ?_))
    have hbf : termSubtermEqB t pr.fst pr.snd = false := by
      cases hb : termSubtermEqB t pr.fst pr.snd with
      | false => rfl
      | true => exact False.elim (h.2 t hr ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
    exact evalCAFrom_cons_neq hord t h.1 hbf

/-- Redirect every transition targeting `v` to `tgt` (`Sec. 4.3` / `Lem. 4.11` state removal). -/
def bypassCAState {I : Type} (M : CA I) (v tgt : Nat) : CA I :=
  { states := M.states.map (fun st =>
      match st with
      | .finalSt parts => .finalSt parts
      | .consSt pr a b => .consSt pr (if a == v then tgt else a) (if b == v then tgt else b)) }

/-- `bypassCAState` preserves `ForwardOrdered` whenever `v < tgt < M.states.length`. -/
theorem bypassCAState_forwardOrdered {I : Type} {M : CA I} (hord : M.ForwardOrdered)
    {v tgt : Nat} (hv_lt : v < tgt) (htgt_lt : tgt < M.states.length) :
    (bypassCAState M v tgt).ForwardOrdered := by
  intro s
  rw [bypassCAState]
  rw [List.getElem?_map, List.length_map]
  cases hst : M.states[s]? with
  | none => trivial
  | some st =>
    cases st with
    | finalSt _ => trivial
    | consSt pr a b =>
      have hsp := hord s; rw [hst] at hsp
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . cases ha : (a == v) with
        | true =>
          have heq : a = v := beq_iff_eq.mp ha
          subst a; simp only [ite_true]; exact Nat.lt_trans hsp.1 hv_lt
        | false => simp only [Bool.false_eq_true, ite_false]; exact hsp.1
      . cases ha : (a == v) with
        | true => simp only [ite_true]; exact htgt_lt
        | false => simp only [Bool.false_eq_true, ite_false]; exact hsp.2.1
      . cases hb : (b == v) with
        | true =>
          have heq : b = v := beq_iff_eq.mp hb
          subst b; simp only [ite_true]; exact Nat.lt_trans hsp.2.2.1 hv_lt
        | false => simp only [Bool.false_eq_true, ite_false]; exact hsp.2.2.1
      . cases hb : (b == v) with
        | true => simp only [ite_true]; exact htgt_lt
        | false => simp only [Bool.false_eq_true, ite_false]; exact hsp.2.2.2

/-- Helper: reachability from `s` in `bypassCAState M v tgt` lifts to `M` whenever `t` takes `v -> tgt`. -/
theorem bypassCAState_reaches_lift {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} {v tgt : Nat} {t : Term F W}
    (hv_step : CAReachesState M t v tgt) :
    forall s u : Nat, CAReachesState (bypassCAState M v tgt) t s u -> CAReachesState M t s u := by
  intro s u hr
  induction hr with
  | refl x => exact CAReachesState.refl x
  | @step_eq x eqT' neqT' _ pr hs' hb _ ih =>
    rw [bypassCAState, List.getElem?_map] at hs'
    cases hx : M.states[x]? with
    | none => rw [hx] at hs'; cases hs'
    | some st =>
      rw [hx] at hs'
      cases st with
      | finalSt _ => cases hs'
      | consSt pr0 a b =>
        simp only [Option.map_some, Option.some.injEq, CAState.consSt.injEq] at hs'
        have hpr0 : pr0 = pr := hs'.1
        subst pr0
        have heq_t : eqT' = (if a == v then tgt else a) := hs'.2.1.symm
        subst eqT'
        cases ha : (a == v) with
        | true =>
          have hav : a = v := beq_iff_eq.mp ha
          simp only [ha, ite_true] at ih
          rw [hav] at hx
          exact CAReachesState.step_eq hx hb (caReachesState_trans hv_step ih)
        | false =>
          simp only [ha, Bool.false_eq_true, ite_false] at ih
          exact CAReachesState.step_eq hx hb ih
  | @step_neq x eqT' neqT' _ pr hs' hb _ ih =>
    rw [bypassCAState, List.getElem?_map] at hs'
    cases hx : M.states[x]? with
    | none => rw [hx] at hs'; cases hs'
    | some st =>
      rw [hx] at hs'
      cases st with
      | finalSt _ => cases hs'
      | consSt pr0 a b =>
        simp only [Option.map_some, Option.some.injEq, CAState.consSt.injEq] at hs'
        have hpr0 : pr0 = pr := hs'.1
        subst pr0
        have hneq_t : neqT' = (if b == v then tgt else b) := hs'.2.2.symm
        subst neqT'
        cases hb' : (b == v) with
        | true =>
          have hbv : b = v := beq_iff_eq.mp hb'
          simp only [hb', ite_true] at ih
          rw [hbv] at hx
          exact CAReachesState.step_neq hx hb (caReachesState_trans hv_step ih)
        | false =>
          simp only [hb', Bool.false_eq_true, ite_false] at ih
          exact CAReachesState.step_neq hx hb ih

/-- Helper: if `t` never visits `v` in `M`, then `bypassCAState M v tgt` agrees identically with `M`. -/
theorem bypassCAState_eval_no_visit {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {v tgt : Nat}
    (hv_lt : v < tgt) (htgt_lt : tgt < M.states.length) {t : Term F W} :
    let M' := bypassCAState M v tgt
    let hord' := bypassCAState_forwardOrdered hord hv_lt htgt_lt
    forall (n s : Nat), M.states.length - s <= n -> Not (CAReachesState M t s v) ->
      evalCAFrom M' hord' t s = evalCAFrom M hord t s /\
      evalDepthCAFrom M' hord' t s = evalDepthCAFrom M hord t s /\
      forall u : Nat, CAReachesState M' t s u -> CAReachesState M t s u := by
  dsimp only
  let M' := bypassCAState M v tgt
  have hord' := bypassCAState_forwardOrdered hord hv_lt htgt_lt
  intro n
  induction n with
  | zero =>
    intro s hle _
    have hnone : M.states[s]? = none := List.getElem?_eq_none (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hle))
    have hnone' : M'.states[s]? = none := by simp [M', bypassCAState, hnone]
    refine And.intro (by rw [evalCAFrom_none hord' t hnone', evalCAFrom_none hord t hnone])
      (And.intro (by rw [evalDepthCAFrom_none hord' t hnone', evalDepthCAFrom_none hord t hnone]) (fun u hr => ?_))
    cases hr with
    | refl _ => exact CAReachesState.refl s
    | step_eq hs _ _ => rw [hnone'] at hs; cases hs
    | step_neq hs _ _ => rw [hnone'] at hs; cases hs
  | succ k ih =>
    intro s hle hno
    cases hst : M.states[s]? with
    | none =>
      have hst' : M'.states[s]? = none := by simp [M', bypassCAState, hst]
      refine And.intro (by rw [evalCAFrom_none hord' t hst', evalCAFrom_none hord t hst])
        (And.intro (by rw [evalDepthCAFrom_none hord' t hst', evalDepthCAFrom_none hord t hst]) (fun u hr => ?_))
      cases hr with
      | refl _ => exact CAReachesState.refl s
      | step_eq hs _ _ => rw [hst'] at hs; cases hs
      | step_neq hs _ _ => rw [hst'] at hs; cases hs
    | some st =>
      cases st with
      | finalSt parts =>
        have hst' : M'.states[s]? = some (.finalSt parts) := by simp [M', bypassCAState, hst]
        refine And.intro (by rw [evalCAFrom_final hord' t hst', evalCAFrom_final hord t hst])
          (And.intro (by rw [evalDepthCAFrom_final hord' t hst', evalDepthCAFrom_final hord t hst])
            (fun u hr => by rw [<- caReachesState_of_final hst' hr]; exact CAReachesState.refl s))
      | consSt pr a b =>
        have hsp := hord s; rw [hst] at hsp
        have hst' : M'.states[s]? =
            some (.consSt pr (if a == v then tgt else a) (if b == v then tgt else b)) := by
          simp [M', bypassCAState, hst]
        cases hb : termSubtermEqB t pr.fst pr.snd with
        | true =>
          have ha_ne : Not (a = v) := fun he => by
            rw [he] at hst; exact hno (CAReachesState.step_eq hst hb (CAReachesState.refl v))
          have hbe : (a == v) = false := beq_false_of_ne ha_ne
          have hno_a : Not (CAReachesState M t a v) := fun hr => hno (CAReachesState.step_eq hst hb hr)
          have hlt_a := nat_sub_lt_sub_left hsp.1 (Nat.le_of_lt hsp.2.1)
          have hih := ih a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_a hle)) hno_a
          refine And.intro ?_ (And.intro ?_ (fun u hr => ?_))
          . rw [evalCAFrom_cons_eq hord' t hst' hb, evalCAFrom_cons_eq hord t hst hb]
            simp only [hbe, Bool.false_eq_true, ite_false]; exact hih.1
          . rw [evalDepthCAFrom_cons_eq hord' t hst' hb, evalDepthCAFrom_cons_eq hord t hst hb]
            simp only [hbe, Bool.false_eq_true, ite_false, hih.2.1]
          . cases hr with
            | refl _ => exact CAReachesState.refl s
            | step_eq hs' hb' hrest =>
              rw [hst'] at hs'; cases hs'
              simp only [hbe, Bool.false_eq_true, ite_false] at hrest
              exact CAReachesState.step_eq hst hb (hih.2.2 u hrest)
            | step_neq hs' hb' _ => rw [hst'] at hs'; cases hs'; rw [hb] at hb'; cases hb'
        | false =>
          have hb_ne : Not (b = v) := fun he => by
            rw [he] at hst; exact hno (CAReachesState.step_neq hst hb (CAReachesState.refl v))
          have hbe : (b == v) = false := beq_false_of_ne hb_ne
          have hno_b : Not (CAReachesState M t b v) := fun hr => hno (CAReachesState.step_neq hst hb hr)
          have hih := ih b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (nat_sub_lt_sub_left hsp.2.2.1 (Nat.le_of_lt hsp.2.2.2)) hle)) hno_b
          refine And.intro ?_ (And.intro ?_ (fun u hr => ?_))
          . rw [evalCAFrom_cons_neq hord' t hst' hb, evalCAFrom_cons_neq hord t hst hb]
            simp only [hbe, Bool.false_eq_true, ite_false]; exact hih.1
          . rw [evalDepthCAFrom_cons_neq hord' t hst' hb, evalDepthCAFrom_cons_neq hord t hst hb]
            simp only [hbe, Bool.false_eq_true, ite_false, hih.2.1]
          . cases hr with
            | refl _ => exact CAReachesState.refl s
            | step_eq hs' hb' _ => rw [hst'] at hs'; cases hs'; rw [hb] at hb'; cases hb'
            | step_neq hs' hb' hrest =>
              rw [hst'] at hs'; cases hs'
              simp only [hbe, Bool.false_eq_true, ite_false] at hrest
              exact CAReachesState.step_neq hst hb (hih.2.2 u hrest)

/-- Helper: exact evaluation and depth comparison for `bypassCAState` from any `s != v`. -/
theorem bypassCAState_eval_and_depth {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {v tgt : Nat}
    (hv_lt : v < tgt) (htgt_lt : tgt < M.states.length)
    {t : Term F W}
    (hv_eval : evalCAFrom M hord t v = evalCAFrom M hord t tgt)
    (hv_depth : evalDepthCAFrom M hord t v = 1 + evalDepthCAFrom M hord t tgt) :
    let M' := bypassCAState M v tgt
    let hord' := bypassCAState_forwardOrdered hord hv_lt htgt_lt
    forall (n s : Nat), M.states.length - s <= n -> Not (s = v) ->
      evalCAFrom M' hord' t s = evalCAFrom M hord t s /\
      evalDepthCAFrom M' hord' t s <= evalDepthCAFrom M hord t s /\
      (CAReachesState M t s v ->
        evalDepthCAFrom M' hord' t s + 1 = evalDepthCAFrom M hord t s) := by
  dsimp only
  let M' := bypassCAState M v tgt
  have hord' := bypassCAState_forwardOrdered hord hv_lt htgt_lt
  have hnot_v : Not (CAReachesState M t tgt v) := fun hr_tv =>
    Nat.not_lt_of_ge (caReachesState_le hord hr_tv) hv_lt
  have hdep_tgt : evalDepthCAFrom M' hord' t tgt = evalDepthCAFrom M hord t tgt :=
    (bypassCAState_eval_no_visit hord hv_lt htgt_lt (M.states.length - tgt) tgt (Nat.le_refl _) hnot_v).2.1
  have hev_tgt : evalCAFrom M' hord' t tgt = evalCAFrom M hord t tgt :=
    (bypassCAState_eval_no_visit hord hv_lt htgt_lt (M.states.length - tgt) tgt (Nat.le_refl _) hnot_v).1
  intro n
  induction n with
  | zero =>
    intro s hle hne
    have hnone : M.states[s]? = none := List.getElem?_eq_none (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hle))
    have hnone' : M'.states[s]? = none := by simp [M', bypassCAState, hnone]
    refine And.intro (by rw [evalCAFrom_none hord' t hnone', evalCAFrom_none hord t hnone])
      (And.intro (by rw [evalDepthCAFrom_none hord' t hnone', evalDepthCAFrom_none hord t hnone]; exact Nat.le_refl 0)
        (fun hr => ?_))
    cases hr with
    | refl _ => exact False.elim (hne rfl)
    | step_eq hs _ _ => rw [hnone] at hs; cases hs
    | step_neq hs _ _ => rw [hnone] at hs; cases hs
  | succ k ih =>
    intro s hle hne
    cases hst : M.states[s]? with
    | none =>
      have hst' : M'.states[s]? = none := by simp [M', bypassCAState, hst]
      refine And.intro (by rw [evalCAFrom_none hord' t hst', evalCAFrom_none hord t hst])
        (And.intro (by rw [evalDepthCAFrom_none hord' t hst', evalDepthCAFrom_none hord t hst]; exact Nat.le_refl 0)
          (fun hr => ?_))
      cases hr with
      | refl _ => exact False.elim (hne rfl)
      | step_eq hs _ _ => rw [hst] at hs; cases hs
      | step_neq hs _ _ => rw [hst] at hs; cases hs
    | some st =>
      cases st with
      | finalSt parts =>
        have hst' : M'.states[s]? = some (.finalSt parts) := by simp [M', bypassCAState, hst]
        refine And.intro (by rw [evalCAFrom_final hord' t hst', evalCAFrom_final hord t hst])
          (And.intro (by rw [evalDepthCAFrom_final hord' t hst', evalDepthCAFrom_final hord t hst]; exact Nat.le_refl 0)
            (fun hr => False.elim (hne (caReachesState_of_final hst hr))))
      | consSt pr a b =>
        have hsp := hord s; rw [hst] at hsp
        have hst' : M'.states[s]? =
            some (.consSt pr (if a == v then tgt else a) (if b == v then tgt else b)) := by
          simp [M', bypassCAState, hst]
        cases hb : termSubtermEqB t pr.fst pr.snd with
        | true =>
          rw [evalCAFrom_cons_eq hord' t hst' hb, evalCAFrom_cons_eq hord t hst hb,
            evalDepthCAFrom_cons_eq hord' t hst' hb, evalDepthCAFrom_cons_eq hord t hst hb]
          cases ha : (a == v) with
          | true =>
            have hav : a = v := beq_iff_eq.mp ha
            rw [hav]
            simp only [ite_true]
            refine And.intro (hev_tgt.trans hv_eval.symm) (And.intro ?_ ?_)
            . rw [hdep_tgt, hv_depth]
              exact Nat.add_le_add_left (Nat.le_add_left _ 1) 1
            . intro _
              rw [hdep_tgt, hv_depth, Nat.add_comm (1 + _) 1]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have ha_ne : Not (a = v) := fun he => by rw [he, beq_self_eq_true] at ha; cases ha
            have hlt_a := nat_sub_lt_sub_left hsp.1 (Nat.le_of_lt hsp.2.1)
            have hih := ih a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_a hle)) ha_ne
            refine And.intro hih.1 (And.intro (Nat.add_le_add_left hih.2.1 1) (fun hr => ?_))
            have hr_a : CAReachesState M t a v := by
              cases hr with
              | refl _ => exact False.elim (hne rfl)
              | step_eq h1 _ hrest => rw [hst] at h1; cases h1; exact hrest
              | step_neq h1 hb' _ => rw [hst] at h1; cases h1; rw [hb] at hb'; cases hb'
            rw [Nat.add_assoc, hih.2.2 hr_a]
        | false =>
          rw [evalCAFrom_cons_neq hord' t hst' hb, evalCAFrom_cons_neq hord t hst hb,
            evalDepthCAFrom_cons_neq hord' t hst' hb, evalDepthCAFrom_cons_neq hord t hst hb]
          cases hbv : (b == v) with
          | true =>
            have hbe : b = v := beq_iff_eq.mp hbv
            rw [hbe]
            simp only [ite_true]
            refine And.intro (hev_tgt.trans hv_eval.symm) (And.intro ?_ ?_)
            . rw [hdep_tgt, hv_depth]
              exact Nat.add_le_add_left (Nat.le_add_left _ 1) 1
            . intro _
              rw [hdep_tgt, hv_depth, Nat.add_comm (1 + _) 1]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hb_ne : Not (b = v) := fun he => by rw [he, beq_self_eq_true] at hbv; cases hbv
            have hlt_b := nat_sub_lt_sub_left hsp.2.2.1 (Nat.le_of_lt hsp.2.2.2)
            have hih := ih b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_b hle)) hb_ne
            refine And.intro hih.1 (And.intro (Nat.add_le_add_left hih.2.1 1) (fun hr => ?_))
            have hr_b : CAReachesState M t b v := by
              cases hr with
              | refl _ => exact False.elim (hne rfl)
              | step_eq h1 hb' _ => rw [hst] at h1; cases h1; rw [hb] at hb'; cases hb'
              | step_neq h1 _ hrest => rw [hst] at h1; cases h1; exact hrest
            rw [Nat.add_assoc, hih.2.2 hr_b]

/-- Lemma 4.11 (`lem4_11_ca_remove_redundant`): removing a `check`-forced or `cross`-forced non-root
state `v` by rewiring incoming transitions to its forced successor preserves `ForwardOrdered`,
preserves well-formedness (every reached state in `M'` was reached in `M`), preserves `evalCAFrom`
identically on all terms, satisfies `CALe M' M`, and strictly lowers evaluation depth by `1` on every
term that visited `v`. -/
theorem lem4_11_ca_remove_redundant {F W I : Type} [DecidableEq F] [DecidableEq W]
    {M : CA I} (hord : M.ForwardOrdered) {v : Nat} (hv_pos : 0 < v)
    {pr : PosPair} {eqT neqT : Nat}
    (hv_st : M.states[v]? = some (.consSt pr eqT neqT)) (keepEq : Bool)
    (hforced : forall t : Term F W, CAReachesState M t 0 v ->
      if keepEq then termSubtermEq t pr.fst pr.snd else Not (termSubtermEq t pr.fst pr.snd)) :
    let tgt := if keepEq then eqT else neqT
    let M' := bypassCAState M v tgt
    Exists fun hord' : M'.ForwardOrdered =>
      (forall t : Term F W, forall s : Nat, CAReachesState M' t 0 s -> CAReachesState M t 0 s) /\
      (forall t : Term F W, evalCAFrom M' hord' t 0 = evalCAFrom M hord t 0) /\
      CALe (F := F) (W := W) M' M hord' hord /\
      (forall t : Term F W, CAReachesState M t 0 v ->
        evalDepthCAFrom M' hord' t 0 + 1 = evalDepthCAFrom M hord t 0) := by
  dsimp only
  have hsp := hord v; rw [hv_st] at hsp
  let tgt := if keepEq then eqT else neqT
  have hv_lt : v < tgt := by
    cases keepEq with | false => exact hsp.2.2.1 | true => exact hsp.1
  have htgt_lt : tgt < M.states.length := by
    cases keepEq with | false => exact hsp.2.2.2 | true => exact hsp.2.1
  have hord' := bypassCAState_forwardOrdered hord hv_lt htgt_lt
  have h0ne : Not (0 = v) := fun he => Nat.lt_irrefl 0 (by rw [<- he] at hv_pos; exact hv_pos)
  refine Exists.intro hord' (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro t s hr'
    by_cases hv : CAReachesState M t 0 v
    . have hf := hforced t hv
      have hstep : CAReachesState M t v tgt := by
        cases keepEq with
        | true =>
          simp only [ite_true] at hf
          exact CAReachesState.step_eq hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf) (CAReachesState.refl _)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hf
          have hbf : termSubtermEqB t pr.fst pr.snd = false := by
            cases hb : termSubtermEqB t pr.fst pr.snd with
            | false => rfl
            | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
          exact CAReachesState.step_neq hv_st hbf (CAReachesState.refl _)
      exact bypassCAState_reaches_lift hstep 0 s hr'
    . exact (bypassCAState_eval_no_visit hord hv_lt htgt_lt (M.states.length - 0) 0 (Nat.le_refl _) hv).2.2 s hr'
  . intro t
    by_cases hv : CAReachesState M t 0 v
    . have hf := hforced t hv
      have hev : evalCAFrom M hord t v = evalCAFrom M hord t tgt := by
        cases keepEq with
        | true =>
          simp only [ite_true] at hf
          exact evalCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hf
          have hbf : termSubtermEqB t pr.fst pr.snd = false := by
            cases hb : termSubtermEqB t pr.fst pr.snd with
            | false => rfl
            | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
          exact evalCAFrom_cons_neq hord t hv_st hbf
      have hdp : evalDepthCAFrom M hord t v = 1 + evalDepthCAFrom M hord t tgt := by
        cases keepEq with
        | true =>
          simp only [ite_true] at hf
          exact evalDepthCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hf
          have hbf : termSubtermEqB t pr.fst pr.snd = false := by
            cases hb : termSubtermEqB t pr.fst pr.snd with
            | false => rfl
            | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
          exact evalDepthCAFrom_cons_neq hord t hv_st hbf
      exact (bypassCAState_eval_and_depth hord hv_lt htgt_lt hev hdp (M.states.length - 0) 0 (Nat.le_refl _) h0ne).1
    . exact (bypassCAState_eval_no_visit hord hv_lt htgt_lt (M.states.length - 0) 0 (Nat.le_refl _) hv).1
  . intro t
    by_cases hv : CAReachesState M t 0 v
    . have hf := hforced t hv
      have hev : evalCAFrom M hord t v = evalCAFrom M hord t tgt := by
        cases keepEq with
        | true =>
          simp only [ite_true] at hf
          exact evalCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hf
          have hbf : termSubtermEqB t pr.fst pr.snd = false := by
            cases hb : termSubtermEqB t pr.fst pr.snd with
            | false => rfl
            | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
          exact evalCAFrom_cons_neq hord t hv_st hbf
      have hdp : evalDepthCAFrom M hord t v = 1 + evalDepthCAFrom M hord t tgt := by
        cases keepEq with
        | true =>
          simp only [ite_true] at hf
          exact evalDepthCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hf
          have hbf : termSubtermEqB t pr.fst pr.snd = false := by
            cases hb : termSubtermEqB t pr.fst pr.snd with
            | false => rfl
            | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
          exact evalDepthCAFrom_cons_neq hord t hv_st hbf
      exact (bypassCAState_eval_and_depth hord hv_lt htgt_lt hev hdp (M.states.length - 0) 0 (Nat.le_refl _) h0ne).2.1
    . rw [(bypassCAState_eval_no_visit hord hv_lt htgt_lt (M.states.length - 0) 0 (Nat.le_refl _) hv).2.1]
      exact Nat.le_refl _
  . intro t hv
    have hf := hforced t hv
    have hev : evalCAFrom M hord t v = evalCAFrom M hord t tgt := by
      cases keepEq with
      | true =>
        simp only [ite_true] at hf
        exact evalCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hf
        have hbf : termSubtermEqB t pr.fst pr.snd = false := by
          cases hb : termSubtermEqB t pr.fst pr.snd with
          | false => rfl
          | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
        exact evalCAFrom_cons_neq hord t hv_st hbf
    have hdp : evalDepthCAFrom M hord t v = 1 + evalDepthCAFrom M hord t tgt := by
      cases keepEq with
      | true =>
        simp only [ite_true] at hf
        exact evalDepthCAFrom_cons_eq hord t hv_st ((termSubtermEqB_iff t pr.fst pr.snd).mpr hf)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hf
        have hbf : termSubtermEqB t pr.fst pr.snd = false := by
          cases hb : termSubtermEqB t pr.fst pr.snd with
          | false => rfl
          | true => exact False.elim (hf ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
        exact evalDepthCAFrom_cons_neq hord t hv_st hbf
    exact (bypassCAState_eval_and_depth hord hv_lt htgt_lt hev hdp (M.states.length - 0) 0 (Nat.le_refl _) h0ne).2.2 hv

/-- Prune a redundant node in a `CATree` along Boolean branch path `path` (`true` = `eq`, `false` = `neq`),
replacing it by its `keepEq` child and dropping unreachable states. -/
def CATree.pruneAt {I : Type} : List Bool -> Bool -> CATree I -> CATree I
  | [], keepEq, .consNode _ eqB neqB => if keepEq then eqB else neqB
  | true :: rest, keepEq, .consNode pr eqB neqB => .consNode pr (CATree.pruneAt rest keepEq eqB) neqB
  | false :: rest, keepEq, .consNode pr eqB neqB => .consNode pr eqB (CATree.pruneAt rest keepEq neqB)
  | _, _, t => t

/-- Pruning a `CATree` at any path never increases `size` (and strictly shrinks size at any `.consNode`). -/
theorem caTree_pruneAt_size_le {I : Type} (path : List Bool) (keepEq : Bool) (tree : CATree I) :
    (CATree.pruneAt path keepEq tree).size <= tree.size := by
  induction path generalizing tree with
  | nil =>
    cases tree with
    | final _ => exact Nat.le_refl 1
    | consNode pr eqB neqB =>
      simp only [CATree.pruneAt, CATree.size]
      cases keepEq with
      | true =>
        simp only [ite_true]
        exact Nat.le_trans (Nat.le_add_left eqB.size 1) (Nat.le_add_right _ neqB.size)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Nat.le_add_left neqB.size (1 + eqB.size)
  | cons b rest ih =>
    cases tree with
    | final _ => simp only [CATree.pruneAt]; exact Nat.le_refl 1
    | consNode pr eqB neqB =>
      cases b with
      | true =>
        simp only [CATree.pruneAt, CATree.size]
        exact Nat.add_le_add_right (Nat.add_le_add_left (ih eqB) 1) neqB.size
      | false =>
        simp only [CATree.pruneAt, CATree.size]
        exact Nat.add_le_add_left (ih neqB) (1 + eqB.size)

/-! ## Section 4: Complexity (`Lem. 4.12`), `Ex. 4.13` Exact Size `2^(m+1) - 1`, and Witnesses (`Fig. 3`, `Fig. 4`) -/

/-- Helper: powers of `2` satisfy `2 ^ a <= 2 ^ b` whenever `a <= b`. -/
theorem pow2_le_pow2 {a b : Nat} (h : a <= b) : 2 ^ a <= 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Helper: depth and size bounds for any `ValidCANode` in terms of `pendingPairsCount`. -/
theorem validCANode_depth_and_size_bounds {F W I : Type} [DecidableEq F] [DecidableEq W]
    {Ps : List (IndexedPartition I)} {E N : List PosPair} {tree : CATree I}
    (hv : ValidCANode Ps E N tree) :
    (forall t : Term F W, evalDepthCATree tree t <= pendingPairsCount (allPartitionPairs Ps) E N) /\
    tree.size + 1 <= 2 ^ (pendingPairsCount (allPartitionPairs Ps) E N + 1) := by
  induction hv with
  | final_leaf E N _ =>
    refine And.intro (fun _ => Nat.zero_le _) ?_
    have h1 : (CATree.final (caActiveParts Ps N)).size + 1 = 2 ^ 1 := rfl
    rw [h1]
    exact pow2_le_pow2 (Nat.succ_le_succ (Nat.zero_le _))
  | cons_node E N pr eqB neqB hpr _ _ ihEq ihNeq =>
    have hprops := mem_caWork_props hpr
    have hltE := pendingPairsCount_cons_E_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
    have hltN := pendingPairsCount_cons_N_lt (allPartitionPairs Ps) E N hprops.1 hprops.2.1 hprops.2.2
    let p := pendingPairsCount (allPartitionPairs Ps) E N
    have hp_pos : 1 <= p := Nat.lt_of_le_of_lt (Nat.zero_le _) hltE
    have hE_le : pendingPairsCount (allPartitionPairs Ps) (pr :: E) N + 1 <= p := hltE
    have hN_le : pendingPairsCount (allPartitionPairs Ps) E (pr :: N) + 1 <= p := hltN
    constructor
    . intro t
      simp only [evalDepthCATree]
      cases termSubtermEqB t pr.fst pr.snd with
      | true =>
        simp only [ite_true]
        rw [Nat.add_comm 1]
        exact Nat.le_trans (Nat.add_le_add_right (ihEq.1 t) 1) hE_le
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.add_comm 1]
        exact Nat.le_trans (Nat.add_le_add_right (ihNeq.1 t) 1) hN_le
    . have hsz : (CATree.consNode pr eqB neqB).size + 1 = (eqB.size + 1) + (neqB.size + 1) := by
        simp only [CATree.size, Nat.add_assoc, Nat.add_comm 1]
      rw [hsz]
      have h1 : eqB.size + 1 <= 2 ^ p := Nat.le_trans ihEq.2 (pow2_le_pow2 hE_le)
      have h2 : neqB.size + 1 <= 2 ^ p := Nat.le_trans ihNeq.2 (pow2_le_pow2 hN_le)
      have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
      exact Nat.add_le_add h1 h2

/-- Lemma 4.12 (`lem4_12_ca_complexity`): letting `m = (allPartitionPairs Ps).length`, every
constructed CA has evaluation depth at most `m` on every term and state count at most `2^(m + 1) - 1`. -/
theorem lem4_12_ca_complexity {F W I : Type} [DecidableEq F] [DecidableEq W]
    (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) :
    let tree := constructCATree Ps select
    let M := constructCA Ps select
    let hord := compileCA_forwardOrdered tree
    let m := (allPartitionPairs Ps).length
    (forall t : Term F W, evalDepthCAFrom M hord t 0 <= m) /\
    M.numStates + 1 <= 2 ^ (m + 1) /\
    M.numStates <= 2 ^ (m + 1) - 1 := by
  dsimp only
  let tree := constructCATree Ps select
  have hpend : pendingPairsCount (allPartitionPairs Ps) [] [] = (allPartitionPairs Ps).length := by
    unfold pendingPairsCount
    have hfilt : forall xs : List PosPair,
        xs.filter (fun pr => !(([] : List PosPair).elem pr) && !(([] : List PosPair).elem pr)) = xs := by
      intro xs; induction xs with | nil => rfl | cons x xs _ => simp [List.elem]
    rw [hfilt]
  have hbd := validCANode_depth_and_size_bounds (F := F) (W := W) (constructCATree_valid Ps select)
  rw [hpend] at hbd
  have hnum : (constructCA Ps select).numStates = tree.size := length_compileCATree tree 0
  refine And.intro (fun t => by
    dsimp only [constructCA]
    rw [(evalCA_compile_eq tree t).2]; exact hbd.1 t)
    (And.intro (by rw [hnum]; exact hbd.2) ?_)
  rw [hnum]
  exact Nat.le_sub_of_add_le hbd.2

/-- Canonical `PosPair` for two 1-based top-level argument indices `i < j`. -/
def ex413PosPair (i j : Nat) (h : i < j) : PosPair :=
  { fst := [i], snd := [j], isLt := by simp [posCmp, h] }

/-- Ordered list of all pairs `(i, j)` with `1 <= i < j <= k` for `Ex. 4.13`. -/
def ex413IndexPairs : Nat -> List (Prod Nat Nat)
  | 0 => []
  | k + 1 => ex413IndexPairs k ++ (List.range k).map (fun i => (i + 1, k + 1))

/-- Every `(i, j)` in `ex413IndexPairs k` satisfies `1 <= i < j <= k`. -/
theorem mem_ex413IndexPairs_bounds :
    forall (k i j : Nat), Membership.mem (ex413IndexPairs k) (i, j) ->
      1 <= i /\ i < j /\ j <= k := by
  intro k
  induction k with
  | zero => intro _ _ h; cases h
  | succ m ih =>
    intro i j h
    cases List.mem_append.mp h with
    | inl hm =>
      have hb := ih i j hm
      exact And.intro hb.1 (And.intro hb.2.1 (Nat.le_trans hb.2.2 (Nat.le_succ m)))
    | inr hm =>
      rw [List.mem_map] at hm
      cases hm with | intro r hr =>
        have hr_lt := List.mem_range.mp hr.1
        have hpair := hr.2
        cases hpair
        exact And.intro (Nat.succ_le_succ (Nat.zero_le r))
          (And.intro (Nat.succ_lt_succ hr_lt) (Nat.le_refl (m + 1)))

/-- Helper: `List.map` by an injective function preserves `List.Nodup`. -/
theorem nodup_map_of_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) {xs : List alpha} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.nodup_cons, List.map_cons] at h |-
    refine And.intro (fun hm => ?_) (ih h.2)
    rw [List.mem_map] at hm
    cases hm with | intro b hb =>
      have heq : b = a := hinj b a hb.2
      subst heq; exact h.1 hb.1

/-- `ex413IndexPairs k` is duplicate-free. -/
theorem nodup_ex413IndexPairs : forall k : Nat, (ex413IndexPairs k).Nodup := by
  intro k
  induction k with
  | zero => exact List.nodup_nil
  | succ m ih =>
    simp only [ex413IndexPairs]
    refine List.nodup_append.mpr (And.intro ih (And.intro ?_ ?_))
    . exact nodup_map_of_inj (fun a b hab => Nat.succ.inj (Prod.mk.inj hab).1) List.nodup_range
    . intro p hp1 q hp2 heq
      subst heq
      have hb1 := mem_ex413IndexPairs_bounds m p.1 p.2 hp1
      rw [List.mem_map] at hp2
      cases hp2 with | intro r hr =>
        have hp2_eq : p.2 = m + 1 := congrArg Prod.snd hr.2.symm
        rw [hp2_eq] at hb1
        exact Nat.not_lt_of_ge hb1.2.2 (Nat.lt_succ_self m)

/-- Exact pair count: `(ex413IndexPairs k).length = k * (k - 1) / 2`. -/
theorem length_ex413IndexPairs (k : Nat) : (ex413IndexPairs k).length = k * (k - 1) / 2 := by
  have h2 : forall n : Nat, 2 * (ex413IndexPairs n).length = n * (n - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [ex413IndexPairs, List.length_append, List.length_map, List.length_range,
        Nat.mul_add, ih, Nat.succ_sub_one]
      cases m with
      | zero => rfl
      | succ r =>
        simp only [Nat.succ_sub_one]
        have h1 : (r + 1) * r + 2 * (r + 1) = (r + 1) * (r + 2) := by
          rw [Nat.mul_add (r + 1) r 2, Nat.mul_comm 2 (r + 1)]
        rw [h1, Nat.mul_comm]
  have hdiv := congrArg (fun x => x / 2) (h2 k)
  rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)] at hdiv
  exact hdiv

/-- Indexed partition family `{{{[i], [j]}} | 1 <= i < j <= k}` of `Ex. 4.13` (`[ErkensLaveaux21-P2-3]`). -/
def ex413Partitions (k : Nat) : List (IndexedPartition (Prod Nat Nat)) :=
  (ex413IndexPairs k).map (fun ij => ([[[ij.1], [ij.2]]], ij))

/-- Helper: `dedupList [x, x] = [x]` and `dedupList [x] = [x]`. -/
theorem dedupList_eq_singleton {alpha : Type} [DecidableEq alpha] {xs : List alpha} {x : alpha}
    (hmem : Membership.mem xs x) (hall : forall y, Membership.mem xs y -> y = x) :
    dedupList xs = [x] := by
  have hnd := nodup_dedupList xs
  have hxin : Membership.mem (dedupList xs) x := (mem_dedupList (xs := xs) (x := x)).mpr hmem
  cases hd : dedupList xs with
  | nil => rw [hd] at hxin; cases hxin
  | cons a rest =>
    rw [hd] at hnd
    have ha : a = x := hall a ((mem_dedupList (xs := xs) (x := a)).mp (by rw [hd]; exact List.mem_cons_self))
    subst ha
    cases rest with
    | nil => rfl
    | cons b _ =>
      have hb : b = a := hall b ((mem_dedupList (xs := xs) (x := b)).mp
        (by rw [hd]; exact List.mem_cons_of_mem a List.mem_cons_self))
      subst hb
      simp only [List.nodup_cons] at hnd
      exact False.elim (hnd.1 List.mem_cons_self)

/-- Helper: `partitionPairs [[[i], [j]]]` for `i < j` is the singleton `[ex413PosPair i j h]`. -/
theorem partitionPairs_singleton_pair {i j : Nat} (h : i < j) :
    partitionPairs [[[i], [j]]] = [ex413PosPair i j h] := by
  have hlt : posCmp [i] [j] = .lt := by simp [posCmp, h]
  have hmk1 : mkPosPair? [i] [j] = some (ex413PosPair i j h) := by
    unfold mkPosPair? ex413PosPair; simp [hlt]
  have hmk2 : mkPosPair? [j] [i] = some (ex413PosPair i j h) := by
    rw [mkPosPair?_symm]; exact hmk1
  have hmk_ii : mkPosPair? [i] [i] = none := by
    unfold mkPosPair?; simp [posCmp, Nat.lt_irrefl]
  have hmk_jj : mkPosPair? [j] [j] = none := by
    unfold mkPosPair?; simp [posCmp, Nat.lt_irrefl]
  have hcl : classPairs [[i], [j]] = [ex413PosPair i j h] := by
    unfold classPairs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, hmk_ii, hmk_jj, hmk1, hmk2, List.singleton_append]
    exact dedupList_eq_singleton List.mem_cons_self (fun y hy => by
      cases hy with
      | head => rfl
      | tail _ h2 => cases h2 with | head => rfl | tail _ h3 => cases h3)
  unfold partitionPairs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hcl]
  exact dedupList_eq_singleton List.mem_cons_self (fun y hy => List.mem_singleton.mp hy)

/-- Helper: any partition family where every partition has a unique singleton `PosPair` (with all pairs distinct)
builds a full binary `CATree` of exact depth `n` and exact size `2^(n + 1) - 1`. -/
theorem singleton_pair_partitions_full_binary {F W I : Type} [DecidableEq F] [DecidableEq W]
    {Ps : List (IndexedPartition I)}
    (hsing : forall ip : IndexedPartition I, Membership.mem Ps ip ->
      Exists fun pr : PosPair => partitionPairs ip.1 = [pr]) :
    forall (E N : List PosPair) (tree : CATree I),
      ValidCANode Ps E N tree ->
      (forall t : Term F W, evalDepthCATree tree t = pendingPairsCount (allPartitionPairs Ps) E N) /\
      tree.size + 1 = 2 ^ (pendingPairsCount (allPartitionPairs Ps) E N + 1) := by
  have hwork_eq : forall (E N : List PosPair) (pr : PosPair),
      Membership.mem (caWork Ps E N) pr <->
        Membership.mem (allPartitionPairs Ps) pr /\
        Not (Membership.mem E pr) /\ Not (Membership.mem N pr) := by
    intro E N pr
    constructor
    . exact mem_caWork_props
    . intro h
      unfold allPartitionPairs at h
      rw [mem_dedupList, List.mem_flatMap] at h
      cases h.1 with | intro ip hip =>
        cases hsing ip hip.1 with | intro pr0 hpr0 =>
          rw [hpr0, List.mem_singleton] at hip
          have heq : pr = pr0 := hip.2
          subst heq
          refine mem_caWork_iff.mpr (And.intro (Exists.intro ip (And.intro hip.1
            (And.intro (fun q hq => by rw [hpr0, List.mem_singleton] at hq; rw [hq]; exact h.2.2)
              (by rw [hpr0]; exact List.mem_singleton.mpr rfl)))) h.2.1)
  have hpend_step_E : forall (E N : List PosPair) (pr : PosPair),
      Membership.mem (allPartitionPairs Ps) pr -> Not (Membership.mem E pr) -> Not (Membership.mem N pr) ->
      pendingPairsCount (allPartitionPairs Ps) (pr :: E) N + 1 =
        pendingPairsCount (allPartitionPairs Ps) E N := by
    intro E N pr hall hE hN
    have hnd : (allPartitionPairs Ps).Nodup := nodup_dedupList _
    have gen : forall (xs : List PosPair), xs.Nodup -> Membership.mem xs pr ->
        (xs.filter (fun x => !((pr :: E).elem x) && !(N.elem x))).length + 1 =
          (xs.filter (fun x => !(E.elem x) && !(N.elem x))).length := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnda hm
        simp only [List.nodup_cons] at hnda
        cases hm with
        | head =>
          have hp_in : (pr :: E).elem pr = true := elem_eq_true_of_mem List.mem_cons_self
          have hp_nE : E.elem pr = false := by
            cases he : E.elem pr with | false => rfl | true => exact False.elim (hE (mem_of_elem_eq_true he))
          have hp_nN : N.elem pr = false := by
            cases hn : N.elem pr with | false => rfl | true => exact False.elim (hN (mem_of_elem_eq_true hn))
          have htail : as.filter (fun x => !((pr :: E).elem x) && !(N.elem x)) =
              as.filter (fun x => !(E.elem x) && !(N.elem x)) := by
            refine List.filter_congr (fun x hx => ?_)
            have hne : Not (x = pr) := fun he => hnda.1 (by rw [<- he]; exact hx)
            have hbe : (x == pr) = false := beq_false_of_ne hne
            simp [List.elem, hbe]
          rw [List.filter_cons, List.filter_cons, hp_in, hp_nE, hp_nN, htail]
          simp
        | tail _ hmas =>
          have hne : Not (a = pr) := fun he => hnda.1 (by rw [he]; exact hmas)
          have hbe : (a == pr) = false := beq_false_of_ne hne
          have hel : (pr :: E).elem a = E.elem a := by simp [List.elem, hbe]
          have hih := ih hnda.2 hmas
          rw [List.filter_cons, List.filter_cons, hel]
          cases (!(E.elem a) && !(N.elem a)) with
          | true =>
            simp only [ite_true, List.length_cons]
            exact congrArg (fun z => z + 1) hih
          | false => simp only [Bool.false_eq_true, ite_false]; exact hih
    exact gen (allPartitionPairs Ps) hnd hall
  have hpend_step_N : forall (E N : List PosPair) (pr : PosPair),
      Membership.mem (allPartitionPairs Ps) pr -> Not (Membership.mem E pr) -> Not (Membership.mem N pr) ->
      pendingPairsCount (allPartitionPairs Ps) E (pr :: N) + 1 =
        pendingPairsCount (allPartitionPairs Ps) E N := by
    intro E N pr hall hE hN
    have hnd : (allPartitionPairs Ps).Nodup := nodup_dedupList _
    have gen : forall (xs : List PosPair), xs.Nodup -> Membership.mem xs pr ->
        (xs.filter (fun x => !(E.elem x) && !((pr :: N).elem x))).length + 1 =
          (xs.filter (fun x => !(E.elem x) && !(N.elem x))).length := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hnda hm
        simp only [List.nodup_cons] at hnda
        cases hm with
        | head =>
          have hp_in : (pr :: N).elem pr = true := elem_eq_true_of_mem List.mem_cons_self
          have hp_nE : E.elem pr = false := by
            cases he : E.elem pr with | false => rfl | true => exact False.elim (hE (mem_of_elem_eq_true he))
          have hp_nN : N.elem pr = false := by
            cases hn : N.elem pr with | false => rfl | true => exact False.elim (hN (mem_of_elem_eq_true hn))
          have htail : as.filter (fun x => !(E.elem x) && !((pr :: N).elem x)) =
              as.filter (fun x => !(E.elem x) && !(N.elem x)) := by
            refine List.filter_congr (fun x hx => ?_)
            have hne : Not (x = pr) := fun he => hnda.1 (by rw [<- he]; exact hx)
            have hbe : (x == pr) = false := beq_false_of_ne hne
            simp [List.elem, hbe]
          rw [List.filter_cons, List.filter_cons, hp_in, hp_nE, hp_nN, htail]
          simp
        | tail _ hmas =>
          have hne : Not (a = pr) := fun he => hnda.1 (by rw [he]; exact hmas)
          have hbe : (a == pr) = false := beq_false_of_ne hne
          have hel : (pr :: N).elem a = N.elem a := by simp [List.elem, hbe]
          have hih := ih hnda.2 hmas
          rw [List.filter_cons, List.filter_cons, hel]
          cases (!(E.elem a) && !(N.elem a)) with
          | true =>
            simp only [ite_true, List.length_cons]
            exact congrArg (fun z => z + 1) hih
          | false => simp only [Bool.false_eq_true, ite_false]; exact hih
    exact gen (allPartitionPairs Ps) hnd hall
  intro E N tree hv
  induction hv with
  | final_leaf E N hwork =>
    have hzero : pendingPairsCount (allPartitionPairs Ps) E N = 0 := by
      unfold pendingPairsCount
      cases hf : (allPartitionPairs Ps).filter (fun pr => !(E.elem pr) && !(N.elem pr)) with
      | nil => rfl
      | cons pr0 _ =>
        have hm : Membership.mem ((allPartitionPairs Ps).filter (fun pr => !(E.elem pr) && !(N.elem pr))) pr0 := by
          rw [hf]; exact List.mem_cons_self
        have hfl := List.mem_filter.mp hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
        have hE : Not (Membership.mem E pr0) := fun h => by rw [elem_eq_true_of_mem h] at hfl; cases hfl.2.1
        have hN : Not (Membership.mem N pr0) := fun h => by rw [elem_eq_true_of_mem h] at hfl; cases hfl.2.2
        have hwk := (hwork_eq E N pr0).mpr (And.intro hfl.1 (And.intro hE hN))
        rw [hwork] at hwk; cases hwk
    rw [hzero]; exact And.intro (fun _ => rfl) rfl
  | cons_node E N pr eqB neqB hpr _ _ ihEq ihNeq =>
    have hprops := mem_caWork_props hpr
    have hE1 := hpend_step_E E N pr hprops.1 hprops.2.1 hprops.2.2
    have hN1 := hpend_step_N E N pr hprops.1 hprops.2.1 hprops.2.2
    constructor
    . intro t
      simp only [evalDepthCATree]
      cases termSubtermEqB t pr.fst pr.snd with
      | true => simp only [ite_true]; rw [ihEq.1 t, Nat.add_comm 1, hE1]
      | false => simp only [Bool.false_eq_true, ite_false]; rw [ihNeq.1 t, Nat.add_comm 1, hN1]
    . have hsz : (CATree.consNode pr eqB neqB).size + 1 = (eqB.size + 1) + (neqB.size + 1) := by
        simp only [CATree.size, Nat.add_assoc, Nat.add_comm 1]
      rw [hsz, ihEq.2, ihNeq.2, hE1, hN1, Nat.pow_succ, Nat.mul_two]

/-- Exact pair count for `ex413Partitions k`: `(allPartitionPairs (ex413Partitions k)).length = k * (k - 1) / 2`. -/
theorem ex413_num_pairs (k : Nat) :
    (allPartitionPairs (ex413Partitions k)).length = k * (k - 1) / 2 := by
  have hflat : (ex413Partitions k).flatMap (fun ip => partitionPairs ip.1) =
      (ex413IndexPairs k).attach.map (fun x =>
        ex413PosPair x.1.1 x.1.2 (mem_ex413IndexPairs_bounds k x.1.1 x.1.2 x.2).2.1) := by
    have gen : forall (xs : List (Prod Nat Nat))
        (hbd : forall ij, Membership.mem xs ij -> ij.1 < ij.2),
        (xs.map (fun ij => ([[[ij.1], [ij.2]]], ij))).flatMap (fun ip => partitionPairs ip.1) =
          xs.attach.map (fun x => ex413PosPair x.1.1 x.1.2 (hbd x.1 x.2)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons ij rest ih =>
        intro hbd
        simp only [List.map_cons, List.flatMap_cons, List.attach_cons, List.map_map]
        rw [partitionPairs_singleton_pair (hbd ij List.mem_cons_self), List.singleton_append]
        have hih := ih (fun a ha => hbd a (List.mem_cons_of_mem ij ha))
        rw [hih]; rfl
    exact gen (ex413IndexPairs k) (fun ij h => (mem_ex413IndexPairs_bounds k ij.1 ij.2 h).2.1)
  have hnd : ((ex413Partitions k).flatMap (fun ip => partitionPairs ip.1)).Nodup := by
    rw [hflat]
    have hinj : forall (a b : { x : Prod Nat Nat // Membership.mem (ex413IndexPairs k) x }),
        ex413PosPair a.1.1 a.1.2 (mem_ex413IndexPairs_bounds k a.1.1 a.1.2 a.2).2.1 =
        ex413PosPair b.1.1 b.1.2 (mem_ex413IndexPairs_bounds k b.1.1 b.1.2 b.2).2.1 -> a = b := by
      intro a b hab
      have h1 : [a.1.1] = [b.1.1] := congrArg PosPair.fst hab
      have h2 : [a.1.2] = [b.1.2] := congrArg PosPair.snd hab
      have ha1 : a.1.1 = b.1.1 := (List.cons.inj h1).1
      have ha2 : a.1.2 = b.1.2 := (List.cons.inj h2).1
      cases a with | mk a1 ha => cases b with | mk b1 hb =>
        cases a1; cases b1; dsimp only at ha1 ha2; subst ha1; subst ha2; rfl
    refine nodup_map_of_inj hinj ?_
    have hnd_att : forall (xs : List (Prod Nat Nat)), xs.Nodup -> xs.attach.Nodup := by
      intro xs hx
      have hnd_of_map : forall {A B : Type} (f : A -> B) (ys : List A), (ys.map f).Nodup -> ys.Nodup := by
        intro A B f ys
        induction ys with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro h; simp only [List.map_cons, List.nodup_cons] at h |-
          exact And.intro (fun hm => h.1 (List.mem_map.mpr (Exists.intro a (And.intro hm rfl)))) (ih h.2)
      refine hnd_of_map Subtype.val xs.attach ?_
      have hval : forall ys : List (Prod Nat Nat), ys.attach.map Subtype.val = ys := by
        intro ys
        induction ys with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map]
          exact congrArg (List.cons a) ih
      rw [hval xs]; exact hx
    exact hnd_att (ex413IndexPairs k) (nodup_ex413IndexPairs k)
  have hdedup_eq : forall (xs : List PosPair), xs.Nodup -> (dedupList xs).length = xs.length := by
    intro xs hnd_xs
    have hsub1 : forall x, Membership.mem (dedupList xs) x -> Membership.mem xs x :=
      fun x hx => (mem_dedupList (xs := xs) (x := x)).mp hx
    have hsub2 : forall x, Membership.mem xs x -> Membership.mem (dedupList xs) x :=
      fun x hx => (mem_dedupList (xs := xs) (x := x)).mpr hx
    have hle : forall (as bs : List PosPair), as.Nodup ->
        (forall x, Membership.mem as x -> Membership.mem bs x) -> as.length <= bs.length := by
      intro as
      induction as with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a rest iha =>
        intro bs hnd_a hsub
        simp only [List.nodup_cons] at hnd_a
        have ha_b : Membership.mem bs a := hsub a List.mem_cons_self
        have hlt := filter_length_lt_of_imp_witness (xs := bs)
          (p := fun x => !(x == a)) (q := fun _ => true) (fun _ _ => rfl) (x0 := a) ha_b rfl (by simp)
        have hfb : (bs.filter (fun _ => true)).length = bs.length := by
          induction bs with | nil => rfl | cons _ _ _ => simp
        rw [hfb] at hlt
        have hsub' : forall x, Membership.mem rest x ->
            Membership.mem (bs.filter (fun z => !(z == a))) x := by
          intro x hx
          refine List.mem_filter.mpr (And.intro (hsub x (List.mem_cons_of_mem a hx)) ?_)
          have hne : Not (x = a) := fun he => hnd_a.1 (by rw [<- he]; exact hx)
          simp [beq_false_of_ne hne]
        exact Nat.le_trans (Nat.succ_le_succ (iha (bs.filter (fun z => !(z == a))) hnd_a.2 hsub')) hlt
    exact Nat.le_antisymm (hle _ _ (nodup_dedupList xs) hsub1) (hle _ _ hnd_xs hsub2)
  unfold allPartitionPairs
  rw [hdedup_eq _ hnd, hflat, List.length_map, List.length_attach, length_ex413IndexPairs]

/-- Test term `f(var 1, var 2, ..., var k)` with all `k` children pairwise distinct (`Ex. 4.13`). -/
def ex413AllDiffTerm (k : Nat) : Term Nat Nat :=
  .app 0 ((List.range k).map (fun r => .var (r + 1)))

/-- Test term equating ONLY child `i` and child `j` (`1 <= i < j <= k`), keeping all other pairs distinct. -/
def ex413SingleEqTerm (k i j : Nat) : Term Nat Nat :=
  .app 0 ((List.range k).map (fun r => if r + 1 == j then .var i else .var (r + 1)))

/-- Subterm lookup at `[c]` (`1 <= c <= k`) in `ex413AllDiffTerm k` returns `some (.var c)`. -/
theorem termSubterm?_ex413AllDiff {k c : Nat} (h1 : 1 <= c) (h2 : c <= k) :
    termSubterm? (ex413AllDiffTerm k) [c] = some (.var c) := by
  cases c with
  | zero => cases h1
  | succ m =>
    have hm : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) h2
    simp only [ex413AllDiffTerm, termSubterm?, getChild1?, List.getElem?_map,
      List.getElem?_range hm, Option.map_some]

/-- Subterm lookup at `[c]` (`1 <= c <= k`) in `ex413SingleEqTerm k i j`. -/
theorem termSubterm?_ex413SingleEq {k i j c : Nat} (h1 : 1 <= c) (h2 : c <= k) :
    termSubterm? (ex413SingleEqTerm k i j) [c] =
      some (if c == j then .var i else .var c) := by
  cases c with
  | zero => cases h1
  | succ m =>
    have hm : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) h2
    simp only [ex413SingleEqTerm, termSubterm?, getChild1?, List.getElem?_map,
      List.getElem?_range hm, Option.map_some]

/-- Example 4.13 (`ex4_13_full_binary_ca`, `[ErkensLaveaux21-P2-3]`):
For any `k : Nat`, let `m = k * (k - 1) / 2` and `M = constructCA (ex413Partitions k) select`. Then:
1. `(allPartitionPairs (ex413Partitions k)).length = m`.
2. Every term `t` has exact evaluation depth `m`.
3. `M.numStates + 1 = 2 ^ (m + 1)` (`M.numStates = 2 ^ (m + 1) - 1`), strictly exceeding the printed `2 ^ m`
   for all `k >= 2` (with explicit instances `k = 2 -> 3 != 2`, `k = 3 -> 15 != 8`, `k = 4 -> 127 != 64`).
4. Every consistency state `s` on the all-`neq` path (`ex413AllDiffTerm k`) is neither `check`-redundant
   nor `cross`-redundant (tightness of depth `m` even under optimal redundancy removal). -/
theorem ex4_13_full_binary_ca {F W : Type} [DecidableEq F] [DecidableEq W]
    (k : Nat) (select : List PosPair -> PosPair) :
    let Ps := ex413Partitions k
    let tree := constructCATree Ps select
    let M := constructCA Ps select
    let hord := compileCA_forwardOrdered tree
    let m := k * (k - 1) / 2
    (allPartitionPairs Ps).length = m /\
    (forall t : Term F W, evalDepthCAFrom M hord t 0 = m) /\
    M.numStates + 1 = 2 ^ (m + 1) /\
    M.numStates = 2 ^ (m + 1) - 1 /\
    (2 <= k -> Not (M.numStates = 2 ^ m)) /\
    (forall s pr eqT neqT,
      CAReachesState M (ex413AllDiffTerm k) 0 s ->
      M.states[s]? = some (.consSt pr eqT neqT) ->
      Not (CAStateEqRedundant (F := Nat) (W := Nat) M hord s) /\
      Not (CAStateNeqRedundant (F := Nat) (W := Nat) M hord s)) := by
  dsimp only
  dsimp only [constructCA]
  let Ps := ex413Partitions k
  let tree := constructCATree Ps select
  let M := compileCA tree
  have hord := compileCA_forwardOrdered tree
  have hnum_p : (allPartitionPairs Ps).length = k * (k - 1) / 2 := ex413_num_pairs k
  have hsing : forall ip : IndexedPartition (Prod Nat Nat), Membership.mem Ps ip ->
      Exists fun pr : PosPair => partitionPairs ip.1 = [pr] := by
    intro ip hip
    simp only [Ps, ex413Partitions, List.mem_map] at hip
    cases hip with | intro ij hij =>
      have hb := mem_ex413IndexPairs_bounds k ij.1 ij.2 hij.1
      rw [<- hij.2]
      exact Exists.intro (ex413PosPair ij.1 ij.2 hb.2.1) (partitionPairs_singleton_pair hb.2.1)
  have hfull := singleton_pair_partitions_full_binary (F := F) (W := W) hsing [] [] tree
    (constructCATree_valid Ps select)
  have hpend : pendingPairsCount (allPartitionPairs Ps) [] [] = k * (k - 1) / 2 := by
    rw [<- hnum_p]
    unfold pendingPairsCount
    have hf : forall xs : List PosPair,
        xs.filter (fun pr => !(([] : List PosPair).elem pr) && !(([] : List PosPair).elem pr)) = xs := by
      intro xs; induction xs with | nil => rfl | cons x xs _ => simp [List.elem]
    rw [hf]
  rw [hpend] at hfull
  have hnum : M.numStates = tree.size := length_compileCATree tree 0
  refine And.intro hnum_p (And.intro (fun t => by rw [(evalCA_compile_eq tree t).2]; exact hfull.1 t)
    (And.intro (by rw [hnum]; exact hfull.2)
      (And.intro (by rw [hnum]; have h := hfull.2; exact (Nat.sub_eq_of_eq_add h.symm).symm)
        (And.intro ?_ ?_))))
  . intro hk2 heq
    have hm_pos : 1 <= k * (k - 1) / 2 := by
      cases k with
      | zero => cases hk2
      | succ r =>
        cases r with
        | zero => cases hk2 with | step h => cases h
        | succ q =>
          simp only [Nat.succ_sub_one]
          have hge2 : 2 <= (q + 2) * (q + 1) := by
            have h1 : 2 <= q + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))
            have h2 : 1 <= q + 1 := Nat.succ_le_succ (Nat.zero_le q)
            exact Nat.le_trans (Nat.mul_le_mul_right 1 h1) (Nat.mul_le_mul_left (q + 2) h2)
          exact Nat.div_le_div_right (c := 2) hge2
    have hpow_ge : 2 <= 2 ^ (k * (k - 1) / 2) := by
      have h := pow2_le_pow2 hm_pos; exact h
    have h2 : M.numStates + 1 = 2 ^ (k * (k - 1) / 2) + 2 ^ (k * (k - 1) / 2) := by
      rw [hnum, hfull.2, Nat.pow_succ, Nat.mul_two]
    rw [heq] at h2
    have h1 : 1 = 2 ^ (k * (k - 1) / 2) := Nat.add_left_cancel h2
    rw [<- h1] at hpow_ge
    cases hpow_ge with | step h => cases h
  . intro s pr eqT neqT hr_diff hst
    have hlt_s : s < 0 + tree.size := caReachesState_bounds_of_slice (M := M) (caSlice_root tree)
      (Nat.le_refl 0) (by rw [Nat.zero_add]; exact caTree_size_pos tree) hr_diff
    cases ca_slice_state_spec (F := Nat) (W := Nat) (M := M) hord tree 0 [] [] (caSlice_root tree)
        (constructCATree_valid Ps select) (fun _ h => by cases h) (fun _ h => by cases h)
        s (Nat.zero_le s) hlt_s with | intro subE r1 =>
      cases r1 with | intro subN r2 => cases r2 with | intro subTree hsub =>
      have hsl := hsub.2.1
      have hEN_diff : PairsConsistent subE subN (ex413AllDiffTerm k) :=
        (hsub.2.2.2.2.2 (ex413AllDiffTerm k) (pairsConsistent_nil _)).mp hr_diff
      have htr_cons : Exists fun eqB => Exists fun neqB => subTree = .consNode pr eqB neqB /\
          eqT = s + 1 /\ neqT = s + 1 + eqB.size := by
        cases subTree with
        | final parts =>
          have hget := getElem?_of_caSlice hsl (k := 0) (by simp [compileCATree])
          rw [Nat.add_zero] at hget; simp [compileCATree] at hget; rw [hst] at hget; cases hget
        | consNode pr' eqB neqB =>
          have hh := caSlice_cons_head hsl; rw [hst] at hh; cases hh
          exact Exists.intro eqB (Exists.intro neqB (And.intro rfl (And.intro rfl rfl)))
      cases htr_cons with | intro eqB r3 => cases r3 with | intro neqB htr =>
        have htr_eq := htr.1
        subst htr_eq
        have heqT_eq := htr.2.1
        have hneqT_eq := htr.2.2
        cases hsub.1 with | cons_node _ _ _ _ _ hpr_wk hvEq hvNeq =>
          have hpr_props := mem_caWork_props hpr_wk
          have hall_pair_form : forall q : PosPair, Membership.mem (allPartitionPairs Ps) q ->
              Exists fun a : Nat => Exists fun b : Nat =>
                1 <= a /\ a < b /\ b <= k /\ q.fst = [a] /\ q.snd = [b] := by
            intro q hq
            unfold allPartitionPairs at hq
            rw [mem_dedupList, List.mem_flatMap] at hq
            cases hq with | intro ip hip =>
              simp only [Ps, ex413Partitions, List.mem_map] at hip
              cases hip.1 with | intro ab hab =>
                have hb := mem_ex413IndexPairs_bounds k ab.1 ab.2 hab.1
                rw [<- hab.2, partitionPairs_singleton_pair hb.2.1, List.mem_singleton] at hip
                rw [hip.2]
                exact Exists.intro ab.1 (Exists.intro ab.2 (And.intro hb.1
                  (And.intro hb.2.1 (And.intro hb.2.2 (And.intro rfl rfl)))))
          have hdiff_no_eq : forall q : PosPair, Membership.mem (allPartitionPairs Ps) q ->
              Not (termSubtermEq (ex413AllDiffTerm k) q.fst q.snd) := by
            intro q hq heq
            cases hall_pair_form q hq with | intro a ra => cases ra with | intro b hb =>
              cases heq with | intro u hu =>
                rw [hb.2.2.2.1, termSubterm?_ex413AllDiff hb.1 (Nat.le_trans (Nat.le_of_lt hb.2.1) hb.2.2.1)] at hu
                rw [hb.2.2.2.2, termSubterm?_ex413AllDiff (Nat.le_trans hb.1 (Nat.le_of_lt hb.2.1)) hb.2.2.1] at hu
                have hvar_eq : (Term.var a : Term Nat Nat) = Term.var b :=
                  Option.some.inj (hu.1.trans hu.2.symm)
                exact Nat.lt_irrefl b (by rw [Term.var.inj hvar_eq] at hb; exact hb.2.1)
          have hsubE_nil : subE = [] := by
            cases hEc : subE with
            | nil => rfl
            | cons e0 _ =>
              have hm : Membership.mem subE e0 := by rw [hEc]; exact List.mem_cons_self
              exact False.elim (hdiff_no_eq e0 (hsub.2.2.1 e0 hm) (hEN_diff.1 e0 hm))
          cases hall_pair_form pr hpr_props.1 with | intro i ri => cases ri with | intro j hij =>
            have hi_le : i <= k := Nat.le_trans (Nat.le_of_lt hij.2.1) hij.2.2.1
            have hj_ge : 1 <= j := Nat.le_trans hij.1 (Nat.le_of_lt hij.2.1)
            let ip0 : IndexedPartition (Prod Nat Nat) := ([[[i], [j]]], (i, j))
            have hip0_mem : Membership.mem Ps ip0 := by
              unfold Ps ex413Partitions
              rw [List.mem_map]
              have hij_in : Membership.mem (ex413IndexPairs k) (i, j) := by
                have hq := hpr_props.1
                unfold allPartitionPairs at hq
                rw [mem_dedupList, List.mem_flatMap] at hq
                cases hq with | intro ip hip =>
                  simp only [Ps, ex413Partitions, List.mem_map] at hip
                  cases hip.1 with | intro ab hab =>
                    have hba := mem_ex413IndexPairs_bounds k ab.1 ab.2 hab.1
                    rw [<- hab.2, partitionPairs_singleton_pair hba.2.1, List.mem_singleton] at hip
                    have h1 : ab.1 = i := (List.cons.inj (congrArg PosPair.fst hip.2.symm |>.trans hij.2.2.2.1)).1
                    have h2 : ab.2 = j := (List.cons.inj (congrArg PosPair.snd hip.2.symm |>.trans hij.2.2.2.2)).1
                    cases ab; dsimp only at h1 h2; subst h1; subst h2; exact hab.1
              exact Exists.intro (i, j) (And.intro hij_in rfl)
            have hip0_pp : partitionPairs ip0.1 = [pr] := by
              have h1 := partitionPairs_singleton_pair hij.2.1
              have hpr_ex : ex413PosPair i j hij.2.1 = pr := PosPair.ext hij.2.2.2.1.symm hij.2.2.2.2.symm
              rw [<- hpr_ex]; exact h1
            have hcons_in_eqB : forall (E' N' : List PosPair) (tr : CATree (Prod Nat Nat)) (t : Term Nat Nat),
                ValidCANode Ps E' N' tr ->
                Membership.mem E' pr ->
                Not (Membership.mem N' pr) ->
                Membership.mem (evalCATree tr t) ip0 := by
              intro E' N' tr t hv' hEin hNout
              induction hv' with
              | final_leaf E' N' _ =>
                simp only [evalCATree, caActiveParts, List.mem_filter]
                refine And.intro hip0_mem ((partConsistentWithN_iff N' ip0.1).mpr (fun q hq hN => ?_))
                rw [hip0_pp, List.mem_singleton] at hq; subst hq; exact hNout hN
              | cons_node E' N' q eqB' neqB' hq _ _ ih1 ih2 =>
                have hq_ne_pr : Not (q = pr) := fun he => (mem_caWork_props hq).2.1 (by rw [he]; exact hEin)
                simp only [evalCATree]
                cases termSubtermEqB t q.fst q.snd with
                | true => simp only [ite_true]; exact ih1 (List.mem_cons_of_mem q hEin) hNout
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  exact ih2 hEin (fun hm => by
                    cases hm with | head => exact hq_ne_pr rfl | tail _ hm' => exact hNout hm')
            have hnot_in_neqB : forall (E' N' : List PosPair) (tr : CATree (Prod Nat Nat)) (t : Term Nat Nat),
                ValidCANode Ps E' N' tr ->
                Membership.mem N' pr ->
                Not (Membership.mem (evalCATree tr t) ip0) := by
              intro E' N' tr t hv' hNin
              induction hv' with
              | final_leaf E' N' _ =>
                simp only [evalCATree, caActiveParts, List.mem_filter]
                intro h
                exact (partConsistentWithN_iff N' ip0.1).mp h.2 pr
                  (by rw [hip0_pp]; exact List.mem_singleton.mpr rfl) hNin
              | cons_node E' N' q eqB' neqB' _ _ _ ih1 ih2 =>
                simp only [evalCATree]
                cases termSubtermEqB t q.fst q.snd with
                | true => simp only [ite_true]; exact ih1 hNin
                | false => simp only [Bool.false_eq_true, ite_false]; exact ih2 (List.mem_cons_of_mem q hNin)
            constructor
            . -- Not `check`-redundant: witness `ex413AllDiffTerm k`
              intro hred
              cases hred with | intro tgt ht =>
                have hd := ht.1; simp only [CA.deltaC, hst, ite_true] at hd
                have htgt : eqT = tgt := Option.some.inj hd
                subst htgt
                have heq_ev := ht.2 (ex413AllDiffTerm k) hr_diff
                have hmem_eq : Membership.mem (evalCAFrom M hord (ex413AllDiffTerm k) eqT) ip0 := by
                  rw [heqT_eq, (evalCA_slice_eq (M := M) hord (ex413AllDiffTerm k) eqB (s + 1)
                    (caSlice_eq_child hsl)).1]
                  exact hcons_in_eqB (pr :: subE) subN eqB (ex413AllDiffTerm k) hvEq
                    List.mem_cons_self hpr_props.2.2
                rw [<- heq_ev, <- evalCAFrom_eq_of_caReachesState hord hr_diff] at hmem_eq
                have hcon := ((thm4_8_ca_correct Ps select (ex413AllDiffTerm k) ip0).mp hmem_eq).2
                have heq_p := (consistentPartition_iff_forall_pair (ex413AllDiffTerm k) ip0.1).mp hcon pr
                  (by rw [hip0_pp]; exact List.mem_singleton.mpr rfl)
                exact hdiff_no_eq pr hpr_props.1 heq_p
            . -- Not `cross`-redundant: witness `ex413SingleEqTerm k i j`
              intro hred
              cases hred with | intro tgt ht =>
                have hd := ht.1; simp only [CA.deltaC, hst, Bool.false_eq_true, ite_false] at hd
                have htgt : neqT = tgt := Option.some.inj hd
                subst htgt
                let teq := ex413SingleEqTerm k i j
                have hteq_iff : forall q : PosPair, Membership.mem (allPartitionPairs Ps) q ->
                    (termSubtermEq teq q.fst q.snd <-> q = pr) := by
                  intro q hq
                  cases hall_pair_form q hq with | intro a ra => cases ra with | intro b hab =>
                    have ha_le : a <= k := Nat.le_trans (Nat.le_of_lt hab.2.1) hab.2.2.1
                    have hb_ge : 1 <= b := Nat.le_trans hab.1 (Nat.le_of_lt hab.2.1)
                    constructor
                    . intro hsub_eq
                      cases hsub_eq with | intro u hu =>
                        rw [hab.2.2.2.1, termSubterm?_ex413SingleEq hab.1 ha_le] at hu
                        rw [hab.2.2.2.2, termSubterm?_ex413SingleEq hb_ge hab.2.2.1] at hu
                        have hveq : (if a == j then Term.var i else Term.var a : Term Nat Nat) =
                            (if b == j then Term.var i else Term.var b) :=
                          Option.some.inj (hu.1.trans hu.2.symm)
                        cases hbj : (b == j) with
                        | true =>
                          have hbj_eq : b = j := beq_iff_eq.mp hbj
                          subst hbj_eq
                          have haj_ne : Not (a = b) := fun he => Nat.lt_irrefl a (by rw [<- he] at hab; exact hab.2.1)
                          have haj : (a == b) = false := beq_false_of_ne haj_ne
                          simp only [haj, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at hveq
                          have hai : a = i := Term.var.inj hveq
                          subst hai
                          exact PosPair.ext (hab.2.2.2.1.trans hij.2.2.2.1.symm) (hab.2.2.2.2.trans hij.2.2.2.2.symm)
                        | false =>
                          simp only [hbj, Bool.false_eq_true, ite_false] at hveq
                          cases haj : (a == j) with
                          | true =>
                            have haj_eq : a = j := beq_iff_eq.mp haj
                            rw [haj] at hveq
                            simp only [ite_true] at hveq
                            have hib : i = b := Term.var.inj hveq
                            subst hib
                            rw [haj_eq] at hab
                            exact False.elim (Nat.lt_irrefl i (Nat.lt_trans hij.2.1 hab.2.1))
                          | false =>
                            rw [haj] at hveq
                            simp only [Bool.false_eq_true, ite_false] at hveq
                            have hab_eq : a = b := Term.var.inj hveq
                            exact False.elim (Nat.lt_irrefl a (by rw [<- hab_eq] at hab; exact hab.2.1))
                    . intro hqpr
                      subst q
                      refine Exists.intro (Term.var i) (And.intro ?_ ?_)
                      . rw [hij.2.2.2.1, termSubterm?_ex413SingleEq hij.1 hi_le]
                        have hne : Not (i = j) := fun he => Nat.lt_irrefl i (by rw [<- he] at hij; exact hij.2.1)
                        simp [beq_false_of_ne hne]
                      . rw [hij.2.2.2.2, termSubterm?_ex413SingleEq hj_ge hij.2.2.1]
                        simp
                have hEN_eq : PairsConsistent subE subN teq := by
                  refine And.intro (fun q hq => by rw [hsubE_nil] at hq; cases hq) (fun q hq heq => ?_)
                  have hqp := (hteq_iff q (hsub.2.2.2.1 q hq)).mp heq
                  subst q; exact hpr_props.2.2 hq
                have hr_eq : CAReachesState M teq 0 s :=
                  (hsub.2.2.2.2.2 teq (pairsConsistent_nil _)).mpr hEN_eq
                have hcon_ip0 : ConsistentPartition teq ip0.1 :=
                  (consistentPartition_iff_forall_pair teq ip0.1).mpr (fun q hq => by
                    rw [hip0_pp, List.mem_singleton] at hq; subst q
                    exact (hteq_iff pr hpr_props.1).mpr rfl)
                have hmem_s : Membership.mem (evalCAFrom M hord teq s) ip0 := by
                  rw [<- evalCAFrom_eq_of_caReachesState (M := M) hord hr_eq]
                  exact (thm4_8_ca_correct Ps select teq ip0).mpr (And.intro hip0_mem hcon_ip0)
                rw [ht.2 teq hr_eq, hneqT_eq,
                  (evalCA_slice_eq (M := M) hord teq neqB (s + 1 + eqB.size) (caSlice_neq_child hsl)).1] at hmem_s
                exact hnot_in_neqB subE (pr :: subN) neqB teq hvNeq List.mem_cons_self hmem_s

/-- Concrete `Ex. 4.13` instantiations (`k = 2, 3, 4`) confirming `2^(m + 1) - 1 = 3, 15, 127`
versus the paper's printed `2^m = 2, 8, 64` (`[ErkensLaveaux21-P2-3]`). -/
theorem ex4_13_small_instances (select : List PosPair -> PosPair) :
    (constructCA (ex413Partitions 2) select).numStates = 3 /\
    Not ((constructCA (ex413Partitions 2) select).numStates = 2 ^ 1) /\
    (constructCA (ex413Partitions 3) select).numStates = 15 /\
    Not ((constructCA (ex413Partitions 3) select).numStates = 2 ^ 3) /\
    (constructCA (ex413Partitions 4) select).numStates = 127 /\
    Not ((constructCA (ex413Partitions 4) select).numStates = 2 ^ 6) := by
  have h2 := ex4_13_full_binary_ca (F := Nat) (W := Nat) 2 select
  have h3 := ex4_13_full_binary_ca (F := Nat) (W := Nat) 3 select
  have h4 := ex4_13_full_binary_ca (F := Nat) (W := Nat) 4 select
  refine And.intro h2.2.2.2.1 (And.intro (h2.2.2.2.2.1 (Nat.le_refl 2))
    (And.intro h3.2.2.2.1 (And.intro (h3.2.2.2.2.1 (Nat.le_succ 2))
      (And.intro h4.2.2.2.1 (h4.2.2.2.2.1 (Nat.le_succ_of_le (Nat.le_succ 2)))))))

/-- `Fig. 3` partitions: `P1 = {{1,2},{3}}`, `P2 = {{1,3},{2}}`, `P3 = {{1,2,3}}`. -/
def fig3Partitions : List (IndexedPartition Nat) :=
  [([[[1], [2]], [[3]]], 1), ([[[1], [3]], [[2]]], 2), ([[[1], [2], [3]]], 3)]

/-- Selection strategy for `Fig. 3` preferring `{1,2}`, then `{1,3}`, then `{2,3}`. -/
def fig3Select (work : List PosPair) : PosPair :=
  let p12 := ex413PosPair 1 2 (Nat.lt_succ_self 1)
  let p13 := ex413PosPair 1 3 (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2))
  if work.elem p12 then p12
  else if work.elem p13 then p13
  else match work with
    | [] => p12
    | q :: _ => q

/-- Worked witness (`Fig. 3`, `Sec. 4.3`): `constructCA fig3Partitions fig3Select` has `9` states,
state `2` (`{2,3}` after `1=2` and `1=3`) is `check`-forced by transitivity of `termSubtermEq`, and
removing state `2` via `Lem. 4.11` strictly lowers depth on `f(a,a,a)` from `3` to `2`. -/
theorem fig3_transitivity_redundancy :
    let tree := constructCATree fig3Partitions fig3Select
    let M := constructCA fig3Partitions fig3Select
    let hord := compileCA_forwardOrdered tree
    M.numStates = 9 /\
    M.states[2]? = some (.consSt (ex413PosPair 2 3 (Nat.lt_succ_self 2)) 3 4) /\
    CAStateEqForced (F := Nat) (W := Nat) M 2 /\
    evalDepthCAFrom M hord (.app 0 [.var 0, .var 0, .var 0]) 0 = 3 /\
    Exists fun hord' : (bypassCAState M 2 3).ForwardOrdered =>
      evalDepthCAFrom (bypassCAState M 2 3) hord' (.app 0 [.var 0, .var 0, .var 0]) 0 = 2 := by
  dsimp only
  dsimp only [constructCA]
  have htree_eq : constructCATree fig3Partitions fig3Select =
      constructCATreeFuel fig3Partitions fig3Select [] [] 3 :=
    constructCATreeAux_eq_fuel fig3Partitions fig3Select 3 [] [] (by decide)
  let tree := constructCATree fig3Partitions fig3Select
  let M := compileCA tree
  have hord := compileCA_forwardOrdered tree
  have hM_eq : M = compileCA (constructCATreeFuel fig3Partitions fig3Select [] [] 3) :=
    congrArg compileCA htree_eq
  have hnum : M.numStates = 9 := by rw [hM_eq]; rfl
  have hst0 : M.states[0]? = some (.consSt (ex413PosPair 1 2 (Nat.lt_succ_self 1)) 1 6) := by
    rw [hM_eq]; rfl
  have hst1 : M.states[1]? = some (.consSt
      (ex413PosPair 1 3 (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2))) 2 5) := by
    rw [hM_eq]; rfl
  have hst2 : M.states[2]? = some (.consSt (ex413PosPair 2 3 (Nat.lt_succ_self 2)) 3 4) := by
    rw [hM_eq]; rfl
  have hforced : CAStateEqForced (F := Nat) (W := Nat) M 2 := by
    refine Exists.intro (ex413PosPair 2 3 (Nat.lt_succ_self 2)) (Exists.intro 3 (Exists.intro 4
      (And.intro hst2 (fun t hr => ?_))))
    cases hr with
    | step_eq h0 hb0 hr1 =>
      rw [hst0] at h0; cases h0
      have heq12 : termSubtermEq t [1] [2] := (termSubtermEqB_iff t [1] [2]).mp hb0
      cases hr1 with
      | step_eq h1 hb1 _ =>
        rw [hst1] at h1; cases h1
        have heq13 : termSubtermEq t [1] [3] := (termSubtermEqB_iff t [1] [3]).mp hb1
        cases heq12 with | intro u1 hu1 => cases heq13 with | intro u2 hu2 =>
          have hu : u1 = u2 := Option.some.inj (hu1.1.symm.trans hu2.1)
          subst hu
          exact Exists.intro u1 (And.intro hu1.2 hu2.2)
      | step_neq h1 _ hr5 =>
        rw [hst1] at h1; cases h1
        have hle := caReachesState_le hord hr5
        exact False.elim (Nat.not_lt_of_ge hle (by decide))
    | step_neq h0 _ hr6 =>
      rw [hst0] at h0; cases h0
      have hle := caReachesState_le hord hr6
      exact False.elim (Nat.not_lt_of_ge hle (by decide))
  have h3 : evalDepthCAFrom M hord (.app 0 [.var 0, .var 0, .var 0] : Term Nat Nat) 0 = 3 := by
    rw [(evalCA_compile_eq tree _).2]; dsimp only [tree]; rw [htree_eq]; rfl
  refine And.intro hnum (And.intro hst2 (And.intro hforced (And.intro h3 ?_)))
  have hlem := lem4_11_ca_remove_redundant (F := Nat) (W := Nat) hord (v := 2)
    (Nat.zero_lt_succ 1) hst2 true (fun t hr => by
      cases hforced with | intro p r1 => cases r1 with | intro e r2 => cases r2 with | intro n hf =>
        rw [hst2] at hf; cases hf.1; exact hf.2 t hr)
  cases hlem with | intro hord' hl =>
    have hr2 : CAReachesState M (.app 0 [.var 0, .var 0, .var 0] : Term Nat Nat) 0 2 :=
      CAReachesState.step_eq hst0 rfl (CAReachesState.step_eq hst1 rfl (CAReachesState.refl 2))
    have hdp := hl.2.2.2 (.app 0 [.var 0, .var 0, .var 0]) hr2
    rw [h3] at hdp
    exact Exists.intro hord' (Nat.succ.inj hdp)

/-- `Fig. 4` partitions: `P1 = {{1,2},{3,4}}`, `P2 = {{1,2,3}}`. -/
def fig4Partitions : List (IndexedPartition Nat) :=
  [([[[1], [2]], [[3], [4]]], 1), ([[[1], [2], [3]]], 2)]

/-- Selection strategy picking `{2,3}` first (`Fig. 4` left). -/
def fig4SelectBad (work : List PosPair) : PosPair :=
  let p23 := ex413PosPair 2 3 (Nat.lt_succ_self 2)
  let p12 := ex413PosPair 1 2 (Nat.lt_succ_self 1)
  let p34 := ex413PosPair 3 4 (Nat.lt_succ_self 3)
  if work.elem p23 then p23
  else if work.elem p12 then p12
  else if work.elem p34 then p34
  else match work with
    | [] => p23
    | q :: _ => q

/-- Selection strategy picking `{1,2}` first (`Fig. 4` right). -/
def fig4SelectGood (work : List PosPair) : PosPair :=
  let p12 := ex413PosPair 1 2 (Nat.lt_succ_self 1)
  let p23 := ex413PosPair 2 3 (Nat.lt_succ_self 2)
  let p34 := ex413PosPair 3 4 (Nat.lt_succ_self 3)
  if work.elem p12 then p12
  else if work.elem p23 then p23
  else if work.elem p34 then p34
  else match work with
    | [] => p12
    | q :: _ => q

/-- Worked witness (`Fig. 4`, `Sec. 4.3`): selecting `{1,2}` before `{2,3}` strictly reduces both
state count (`13 < 15`) and worst-case depth on terms with `t[1] != t[2]` (`1 < 2`). -/
theorem fig4_selection_sensitivity :
    let tBad := constructCATree fig4Partitions fig4SelectBad
    let tGood := constructCATree fig4Partitions fig4SelectGood
    let Mbad := constructCA fig4Partitions fig4SelectBad
    let Mgood := constructCA fig4Partitions fig4SelectGood
    Mbad.numStates = 15 /\
    Mgood.numStates = 13 /\
    Mgood.numStates < Mbad.numStates /\
    evalDepthCATree tGood (.app 0 [.var 1, .var 2, .var 3, .var 4] : Term Nat Nat) = 1 /\
    evalDepthCATree tBad (.app 0 [.var 1, .var 2, .var 3, .var 4] : Term Nat Nat) = 2 := by
  dsimp only
  have hbad : constructCATree fig4Partitions fig4SelectBad =
      constructCATreeFuel fig4Partitions fig4SelectBad [] [] 4 :=
    constructCATreeAux_eq_fuel fig4Partitions fig4SelectBad 4 [] [] (by decide)
  have hgood : constructCATree fig4Partitions fig4SelectGood =
      constructCATreeFuel fig4Partitions fig4SelectGood [] [] 4 :=
    constructCATreeAux_eq_fuel fig4Partitions fig4SelectGood 4 [] [] (by decide)
  have hnb : (constructCA fig4Partitions fig4SelectBad).numStates = 15 := by
    dsimp only [constructCA]; rw [hbad]; rfl
  have hng : (constructCA fig4Partitions fig4SelectGood).numStates = 13 := by
    dsimp only [constructCA]; rw [hgood]; rfl
  refine And.intro hnb (And.intro hng (And.intro (by rw [hnb, hng]; decide)
    (And.intro (by rw [hgood]; rfl) (by rw [hbad]; rfl))))

end PNP.ErkensLaveaux21
