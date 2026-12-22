/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore

/-!
# Composable Graph-Walking Automaton Blocks (Engelfriet-Hoogeboom 2007, Section 7)

This module builds the composable two-exit graph-walking automaton block algebra, injective
pebble remapping, deterministic and nondeterministic wiring combinators, and LIFO `k`-tuple
stack blocks supporting Section 7 (Theorems 7.3 and 7.4) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Frozen-Base Two-Exit Graph Blocks (`GBlock`, `GReachN`, `GClosedSlice`):**
   - `GBlock numSyms k P`, `GBlock.toGNPWA`, `GBlock.NoOutgoing`, `GBlock.BaseClean`, `GBlock.WF`,
     `GBlock.DetWF`, `GBlock.NoJumps`, step-indexed reachability `GReachN`, and closed-slice
     backward decomposition `gReachN_exit_slice` / `gReach_exit_slice`.
2. **Universal `stay`-Wired Block Combinator (`gWireBlocks`) and Pebble Remapping (`gRemapPebbles`):**
   - `gWireBlocks` preserving `WF`, `DetWF`, and `NoJumps` with forward embedding and backward
     exit inversion (`gWireBlocks_from_src_exitT_inv`, `gWireBlocks_from_sub_exitT_inv`).
   - `gRemapPebbles` with forward and backward multi-step simulation handling `stay`, `inmove`,
     `outmove`, `drop`, `retrieve`, `jump`, and atomic tests.
3. **Structured Deterministic, Nondeterministic, and LIFO `k`-Tuple Combinators:**
   - Deterministic combinators (`gBlockConst`, `gBlockOp`, `gBlockTest`, `gBlockNeg`,
     `gBlockBranch`, `gBlockAnd`, `gBlockOr`, `gBlockLoop2`, `gBlockSipserLoop`,
     `gBlockSeqRange`, `gBlockFindRange`).
   - Nondeterministic combinators (`gBlockSeqTOnly`, `gBlockNDetOr`, `gBlockNDetLoop`,
     `gBlockAllScan`) and LIFO `k`-tuple stack primitives (`gDropTuple`, `gRetrieveTuple`,
     `gCheckTupleEqPebbles`).
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore

namespace PNP.EngelfrietH07GraphBlockCore

/-! ## Section 1: Composable Two-Exit Graph Automaton Blocks (`GBlock`) -/

/-- A modular two-exit graph-walking automaton block with entry `entry` and exits `exitT`/`exitF`. -/
structure GBlock (numSyms k numPebbles : Nat) where
  -- Number of finite control states.
  numStates : Nat
  -- Entry control state.
  entry : Fin numStates
  -- True (success) exit control state.
  exitT : Fin numStates
  -- False (failure) exit control state.
  exitF : Fin numStates
  -- List of graph-walking transition instructions.
  instrs : List (GPebInstr numSyms k numStates numPebbles)

/-- Convert a `GBlock` into a `GNPWA` accepting at `exitT`. -/
abbrev GBlock.toGNPWA {numSyms k P : Nat} (B : GBlock numSyms k P) : GNPWA numSyms k :=
  GNPWA.mk B.numStates P B.entry (fun q => decide (q = B.exitT)) B.instrs

/-- Determinism predicate on a list of graph-walking instructions. -/
def GIsDetList {numSyms k Q P : Nat} (L : List (GPebInstr numSyms k Q P)) : Prop :=
  forall i1 i2 : GPebInstr numSyms k Q P, Membership.mem L i1 -> Membership.mem L i2 ->
    i1.src = i2.src -> Not (i1 = i2) -> GPebLabel.IsComplement i1.lbl i2.lbl

/-- Predicate asserting a `GBlock` uses no head-jump instructions. -/
def GBlock.NoJumps {numSyms k P : Nat} (B : GBlock numSyms k P) : Prop :=
  B.toGNPWA.NoJumps

/-- State `q` has no outgoing instructions in `B`. -/
def GBlock.NoOutgoing {numSyms k P : Nat} (B : GBlock numSyms k P) (q : Fin B.numStates) : Prop :=
  forall ins, Membership.mem B.instrs ins -> Not (ins.src = q)

/-- Every `drop` and `retrieve` instruction in `B` acts strictly on pebbles `>= base`. -/
def GBlock.BaseClean {numSyms k P : Nat} (B : GBlock numSyms k P) (base : Nat) : Prop :=
  forall ins, Membership.mem B.instrs ins ->
    match ins.lbl with
    | .op (.drop _ x) => base <= x.val
    | .op (.retrieve x) => base <= x.val
    | _ => True

/-- Structural well-formedness of a `GBlock` above frozen base `base`. -/
def GBlock.WF {numSyms k P : Nat} (B : GBlock numSyms k P) (base : Nat) : Prop :=
  Not (B.exitT = B.exitF) /\ B.NoOutgoing B.exitT /\ B.NoOutgoing B.exitF /\ B.BaseClean base

/-- Deterministic well-formedness of a `GBlock` above frozen base `base`. -/
def GBlock.DetWF {numSyms k P : Nat} (B : GBlock numSyms k P) (base : Nat) : Prop :=
  B.WF base /\ GIsDetList B.instrs

/-- Any state with `NoOutgoing` yields a halting configuration in `B.toGNPWA`. -/
theorem GBlock.isHalting_of_noOutgoing {numSyms k P : Nat}
    {B : GBlock numSyms k P} (g : LabeledGraph numSyms) {c : GConfig B.toGNPWA g}
    (hno : B.NoOutgoing c.state) : GIsHalting B.toGNPWA g c := fun _ hstep => by
  cases hstep with | intro ins hins => exact hno ins hins.1 hins.2.1.symm

/-- Monotonicity of `GBlock.WF` when lowering the frozen base. -/
theorem GBlock.wf_mono {numSyms k P : Nat} {B : GBlock numSyms k P} {b1 b2 : Nat}
    (hle : b1 <= b2) (hwf : B.WF b2) : B.WF b1 := by
  refine And.intro hwf.1 (And.intro hwf.2.1 (And.intro hwf.2.2.1 (fun ins hm => ?_)))
  have h := hwf.2.2.2 ins hm
  cases hl : ins.lbl with
  | op o =>
    rw [hl] at h
    cases o with
    | stay | inmove _ _ | outmove _ _ | jump _ _ => trivial
    | drop _ _ | retrieve _ => exact Nat.le_trans hle h
  | posTest _ | negTest _ => trivial

/-- Monotonicity of `GBlock.DetWF` when lowering the frozen base. -/
theorem GBlock.detWF_mono {numSyms k P : Nat} {B : GBlock numSyms k P} {b1 b2 : Nat}
    (hle : b1 <= b2) (hdwf : B.DetWF b2) : B.DetWF b1 :=
  And.intro (GBlock.wf_mono hle hdwf.1) hdwf.2

/-- Key-uniqueness invariant on a graph pebble stack: no pebble identifier appears twice. -/
def GStackNodup {numSyms P : Nat} {g : LabeledGraph numSyms} (alpha : GPebStack g P) : Prop :=
  (alpha.map Prod.fst).Nodup

/-- All pebble identifiers currently on `alpha` are strictly below `bound`. -/
def GStackBounded {numSyms P : Nat} {g : LabeledGraph numSyms}
    (bound : Nat) (alpha : GPebStack g P) : Prop :=
  forall p : Fin P, forall w : Fin g.numNodes, Membership.mem alpha (Prod.mk p w) -> p.val < bound

/-- All pebbles in `gamma` have identifier `>= base`. -/
def GStackAbove {numSyms P : Nat} {g : LabeledGraph numSyms}
    (base : Nat) (gamma : GPebStack g P) : Prop :=
  forall p : Fin P, forall w : Fin g.numNodes, Membership.mem gamma (Prod.mk p w) -> base <= p.val

/-- On a duplicate-free graph stack containing `(x, w)`, `(x, u)` is present iff `u = w`. -/
theorem mem_gStack_iff_eq {numSyms P : Nat} {g : LabeledGraph numSyms} :
    forall {alpha : GPebStack g P}, GStackNodup alpha ->
      forall {x : Fin P} {w u : Fin g.numNodes},
        Membership.mem alpha (Prod.mk x w) -> (Membership.mem alpha (Prod.mk x u) <-> u = w)
  | [], _, _, _, _, hx => by cases hx
  | Prod.mk p v :: rest, hnd, x, w, u, hx => by
    unfold GStackNodup at hnd; simp only [List.map_cons, List.nodup_cons] at hnd
    cases List.mem_cons.mp hx with
    | inl hh =>
      have hp : x = p := (Prod.mk.inj hh).1; have hv : w = v := (Prod.mk.inj hh).2
      subst hp; subst hv
      refine Iff.intro (fun hu => ?_) (fun heq => by subst heq; exact List.Mem.head _)
      cases List.mem_cons.mp hu with
      | inl h1 => exact (Prod.mk.inj h1).2
      | inr ht =>
        exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro (Prod.mk x u) (And.intro ht rfl))))
    | inr ht =>
      have hne : Not (x = p) := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro ht rfl)))
      have ih := mem_gStack_iff_eq hnd.2 ht (u := u)
      refine Iff.intro (fun hu => ?_) (fun heq => List.Mem.tail _ (ih.mpr heq))
      cases List.mem_cons.mp hu with
      | inl h1 => exact False.elim (hne (Prod.mk.inj h1).1)
      | inr h2 => exact ih.mp h2

/-- A pebble `x` with `bound <= x.val` is absent from a graph stack bounded by `bound`. -/
theorem not_mem_fst_of_gStackBounded {numSyms P : Nat} {g : LabeledGraph numSyms}
    {bound : Nat} {alpha : GPebStack g P} (hb : GStackBounded bound alpha)
    {x : Fin P} (hx : bound <= x.val) : Not (Membership.mem (alpha.map Prod.fst) x) := fun hm => by
  cases List.mem_map.mp hm with
  | intro pair hp => have := hb pair.1 pair.2 hp.1; rw [hp.2] at this; omega

/-- Map a graph instruction's source and destination states through `e`. -/
def gMapInstrState {numSyms k Q1 Q2 P : Nat}
    (e : Fin Q1 -> Fin Q2) (ins : GPebInstr numSyms k Q1 P) : GPebInstr numSyms k Q2 P :=
  GPebInstr.mk (e ins.src) ins.lbl (e ins.dst)

/-- Map a graph instruction list through `e`. -/
def gMapInstrsState {numSyms k Q1 Q2 P : Nat}
    (e : Fin Q1 -> Fin Q2) (L : List (GPebInstr numSyms k Q1 P)) : List (GPebInstr numSyms k Q2 P) :=
  L.map (gMapInstrState e)

/-- Map a graph configuration's state through `e`, preserving heads and pebble stack. -/
def gMapConfigState {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P}
    (e : Fin B1.numStates -> Fin B2.numStates)
    {g : LabeledGraph numSyms} (c : GConfig B1.toGNPWA g) : GConfig B2.toGNPWA g :=
  GConfig.mk (e c.state) c.heads c.stack

/-- Forward simulation of `GStepInstr` through any state map `e`. -/
theorem gStepInstr_mapConfigState {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P}
    (e : Fin B1.numStates -> Fin B2.numStates) (g : LabeledGraph numSyms)
    (ins : GPebInstr numSyms k B1.numStates P) {c1 c2 : GConfig B1.toGNPWA g}
    (h : GStepInstr B1.toGNPWA g ins c1 c2) :
    GStepInstr B2.toGNPWA g (gMapInstrState e ins)
      (gMapConfigState e c1) (gMapConfigState e c2) := by
  cases ins with
  | mk src lbl dst =>
    unfold GStepInstr at h |-; dsimp only [gMapInstrState, gMapConfigState] at h |-
    refine And.intro (congrArg e h.1) (And.intro (congrArg e h.2.1) ?_)
    cases lbl with
    | op o => cases o <;> exact h.2.2
    | posTest _ => exact h.2.2
    | negTest _ => exact h.2.2

/-- Forward simulation of `GReach` through an embedded sub-block. -/
theorem gReach_of_embed {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P}
    (e : Fin B1.numStates -> Fin B2.numStates)
    (hsub : forall ins, Membership.mem B1.instrs ins ->
      Membership.mem B2.instrs (gMapInstrState e ins))
    (g : LabeledGraph numSyms) {c1 c2 : GConfig B1.toGNPWA g} (hr : GReach B1.toGNPWA g c1 c2) :
    GReach B2.toGNPWA g (gMapConfigState e c1) (gMapConfigState e c2) :=
  RTC.map (gMapConfigState e) (fun _ _ hst => by
    cases hst with | intro ins hins =>
      exact Exists.intro (gMapInstrState e ins)
        (And.intro (hsub ins hins.1) (gStepInstr_mapConfigState e g ins hins.2))) hr

/-- Closed-slice contract for `GBlock`: every outgoing instruction from a non-exit state `e q`
inside `B2` originates from `B1` via `gMapInstrState e`. -/
def GClosedSlice {numSyms k P : Nat} (B2 B1 : GBlock numSyms k P)
    (e : Fin B1.numStates -> Fin B2.numStates) : Prop :=
  (forall x y, e x = e y -> x = y) /\
  forall (q : Fin B1.numStates) (ins : GPebInstr numSyms k B2.numStates P),
    Not (q = B1.exitT) -> Not (q = B1.exitF) -> Membership.mem B2.instrs ins -> ins.src = e q ->
    Exists fun ins0 : GPebInstr numSyms k B1.numStates P =>
      Membership.mem B1.instrs ins0 /\ ins = gMapInstrState e ins0

/-- Step-indexed multi-step graph reachability `GReachN M g n c1 c2` (exact step count `n`). -/
inductive GReachN {numSyms k : Nat} (M : GNPWA numSyms k) (g : LabeledGraph numSyms) :
    Nat -> GConfig M g -> GConfig M g -> Prop where
  -- Zero steps: `GReachN M g 0 c c`.
  | zero (c : GConfig M g) : GReachN M g 0 c c
  -- One step followed by `n` steps.
  | succ {n : Nat} {c1 c2 c3 : GConfig M g} (hst : GStep M g c1 c2)
      (hr : GReachN M g n c2 c3) : GReachN M g (n + 1) c1 c3

/-- Convert step-indexed `GReachN` back to `GReach`. -/
theorem gReach_of_gReachN {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {n : Nat} {c1 c2 : GConfig M g} (hr : GReachN M g n c1 c2) : GReach M g c1 c2 := by
  induction hr with
  | zero _ => exact RTC.refl _
  | succ hst _ ih => exact RTC.step hst ih

/-- Every `GReach` run admits a finite step count `n` with `GReachN M g n c1 c2`. -/
theorem gReachN_of_gReach {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {c1 c2 : GConfig M g} (hr : GReach M g c1 c2) :
    Exists fun n : Nat => GReachN M g n c1 c2 := by
  induction hr with
  | refl c => exact Exists.intro 0 (GReachN.zero c)
  | step hst _ ih => cases ih with | intro n hn => exact Exists.intro (n + 1) (GReachN.succ hst hn)

/-- Step-indexed backward slice decomposition for `GBlock`. -/
theorem gReachN_exit_slice {numSyms k P : Nat} {B2 B1 : GBlock numSyms k P}
    {e : Fin B1.numStates -> Fin B2.numStates}
    (hcl : GClosedSlice B2 B1 e) (g : LabeledGraph numSyms) :
    forall {n : Nat} {c1 c2 : GConfig B2.toGNPWA g}, GReachN B2.toGNPWA g n c1 c2 ->
      forall (q : Fin B1.numStates), c1.state = e q ->
        (forall q' : Fin B1.numStates, c2.state = e q' -> q' = B1.exitT \/ q' = B1.exitF) ->
        Exists fun qExit : Fin B1.numStates => (qExit = B1.exitT \/ qExit = B1.exitF) /\
          Exists fun uMid : Fin k -> Fin g.numNodes => Exists fun alphaMid : GPebStack g P =>
            Exists fun n2 : Nat => n2 <= n /\
              GReach B1.toGNPWA g (GConfig.mk q c1.heads c1.stack)
                (GConfig.mk qExit uMid alphaMid) /\
              GReachN B2.toGNPWA g n2 (GConfig.mk (e qExit) uMid alphaMid) c2 := by
  intro n c1 c2 hr
  induction hr with
  | zero c =>
    intro q hq hnotInt; cases c with | mk s hd st =>
      dsimp only at hq; subst hq
      exact Exists.intro q (And.intro (hnotInt q rfl)
        (Exists.intro hd (Exists.intro st (Exists.intro 0
          (And.intro (Nat.le_refl 0) (And.intro (RTC.refl _) (GReachN.zero _)))))))
  | @succ m cA cB cC hst hrTail ih =>
    intro q hq hnotInt; cases cA with | mk sA hdA stA =>
      dsimp only at hq; subst hq
      by_cases ht : q = B1.exitT
      . exact Exists.intro q (And.intro (Or.inl ht)
          (Exists.intro hdA (Exists.intro stA (Exists.intro (m + 1)
            (And.intro (Nat.le_refl _) (And.intro (RTC.refl _) (GReachN.succ hst hrTail)))))))
      . by_cases hf : q = B1.exitF
        . exact Exists.intro q (And.intro (Or.inr hf)
            (Exists.intro hdA (Exists.intro stA (Exists.intro (m + 1)
              (And.intro (Nat.le_refl _) (And.intro (RTC.refl _) (GReachN.succ hst hrTail)))))))
        . cases hst with | intro ins hins =>
            cases hcl.2 q ins ht hf hins.1 hins.2.1.symm with | intro ins0 hins0 =>
              have hsrc0 : ins0.src = q :=
                hcl.1 _ _ ((by rw [hins0.2]; rfl : ins.src = e ins0.src).symm.trans hins.2.1.symm)
              have hdst0 : cB.state = e ins0.dst := by
                have h2 := hins.2.2.1; rw [hins0.2] at h2; exact h2
              have hstep0 : GStep B1.toGNPWA g (GConfig.mk q hdA stA)
                  (GConfig.mk ins0.dst cB.heads cB.stack) := by
                refine Exists.intro ins0 (And.intro hins0.1 ?_)
                have hb := hins.2.2.2; rw [hins0.2] at hb
                cases ins0 with | mk s0 l0 d0 =>
                  unfold GStepInstr; dsimp only [gMapInstrState] at hb |-
                  refine And.intro hsrc0.symm (And.intro rfl ?_)
                  cases l0 with
                  | op o => cases o <;> exact hb
                  | posTest _ => exact hb
                  | negTest _ => exact hb
              cases ih ins0.dst hdst0 hnotInt with | intro qExit hqExit =>
                cases hqExit.2 with | intro uMid huMid =>
                  cases huMid with | intro alphaMid hmid =>
                    cases hmid with | intro n2 hn2 =>
                      exact Exists.intro qExit (And.intro hqExit.1
                        (Exists.intro uMid (Exists.intro alphaMid (Exists.intro n2
                          (And.intro (Nat.le_succ_of_le hn2.1)
                            (And.intro (RTC.step hstep0 hn2.2.1) hn2.2.2))))))

/-- Backward slice decomposition for `GReach`. -/
theorem gReach_exit_slice {numSyms k P : Nat} {B2 B1 : GBlock numSyms k P}
    {e : Fin B1.numStates -> Fin B2.numStates}
    (hcl : GClosedSlice B2 B1 e) (g : LabeledGraph numSyms)
    {c1 c2 : GConfig B2.toGNPWA g} (hr : GReach B2.toGNPWA g c1 c2) :
    forall (q : Fin B1.numStates), c1.state = e q ->
      (forall q' : Fin B1.numStates, c2.state = e q' -> q' = B1.exitT \/ q' = B1.exitF) ->
      Exists fun qExit : Fin B1.numStates => (qExit = B1.exitT \/ qExit = B1.exitF) /\
        Exists fun uMid : Fin k -> Fin g.numNodes => Exists fun alphaMid : GPebStack g P =>
          GReach B1.toGNPWA g (GConfig.mk q c1.heads c1.stack) (GConfig.mk qExit uMid alphaMid) /\
          GReach B2.toGNPWA g (GConfig.mk (e qExit) uMid alphaMid) c2 := fun q hq hnotInt => by
  cases gReachN_of_gReach hr with | intro n hn =>
    cases gReachN_exit_slice hcl g hn q hq hnotInt with | intro qExit hqExit =>
      cases hqExit.2 with | intro uMid huMid => cases huMid with | intro alphaMid hmid =>
        cases hmid with | intro n2 hn2 =>
          exact Exists.intro qExit (And.intro hqExit.1
            (Exists.intro uMid (Exists.intro alphaMid
              (And.intro hn2.2.1 (gReach_of_gReachN hn2.2.2)))))

/-- Backward uniqueness for any deterministic well-formed `GBlock`. -/
theorem gDet_reach_exit_unique {numSyms k P : Nat} {B : GBlock numSyms k P} {base : Nat}
    (hdwf : B.DetWF base) (g : LabeledGraph numSyms) {c0 c1 c2 : GConfig B.toGNPWA g}
    (hr1 : GReach B.toGNPWA g c0 c1) (h1 : c1.state = B.exitT \/ c1.state = B.exitF)
    (hr2 : GReach B.toGNPWA g c0 c2) (h2 : c2.state = B.exitT \/ c2.state = B.exitF) :
    c1 = c2 := by
  have halt : forall c : GConfig B.toGNPWA g, c.state = B.exitT \/ c.state = B.exitF ->
      GIsHalting B.toGNPWA g c := fun c hc =>
    GBlock.isHalting_of_noOutgoing g
      (by cases hc with | inl h => rw [h]; exact hdwf.1.2.1 | inr h => rw [h]; exact hdwf.1.2.2.1)
  exact gReach_halting_unique (M := B.toGNPWA) hdwf.2 g hr1 (halt c1 h1) hr2 (halt c2 h2)

/-- Any `GReachN` run starting at a state with `NoOutgoing` must take zero steps. -/
theorem gReachN_from_noOutgoing_eq {numSyms k P : Nat} {B : GBlock numSyms k P}
    {g : LabeledGraph numSyms} {n : Nat} {q : Fin B.numStates} {u : Fin k -> Fin g.numNodes}
    {alpha : GPebStack g P} {c2 : GConfig B.toGNPWA g}
    (hno : B.NoOutgoing q) (hr : GReachN B.toGNPWA g n (GConfig.mk q u alpha) c2) :
    c2 = GConfig.mk q u alpha := by
  cases hr with
  | zero _ => rfl
  | succ hst _ => exact False.elim (GBlock.isHalting_of_noOutgoing g hno _ hst)

/-- Extract head-tuple equality from a `GConfig` equality on a `GBlock`. -/
theorem gConfig_heads_eq {numSyms k P : Nat} {B : GBlock numSyms k P} {g : LabeledGraph numSyms}
    {s1 s2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {a1 a2 : GPebStack g P}
    (h : GConfig.mk (M := B.toGNPWA) s1 u1 a1 = GConfig.mk (M := B.toGNPWA) s2 u2 a2) :
    u1 = u2 :=
  congrArg GConfig.heads h

/-- Extract pebble-stack equality from a `GConfig` equality on a `GBlock`. -/
theorem gConfig_stack_eq {numSyms k P : Nat} {B : GBlock numSyms k P} {g : LabeledGraph numSyms}
    {s1 s2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {a1 a2 : GPebStack g P}
    (h : GConfig.mk (M := B.toGNPWA) s1 u1 a1 = GConfig.mk (M := B.toGNPWA) s2 u2 a2) :
    a1 = a2 :=
  congrArg GConfig.stack h

/-- Collapse `RTC (GReach M g)` back to `GReach M g`. -/
theorem rtc_gReach_to_gReach {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {c1 c2 : GConfig M g} (h : RTC (GReach M g) c1 c2) : GReach M g c1 c2 := by
  induction h with
  | refl _ => exact RTC.refl _
  | step h1 _ ih => exact RTC.trans h1 ih

/-! ### Universal Multi-Block Wiring Engine (`gWireBlocks`) -/

/-- Prefix sum of state counts of sub-blocks `0, ..., r - 1`. -/
def gBlockOffset {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P) : Nat -> Nat
  | 0 => 0
  | r + 1 =>
    if h : r < m then gBlockOffset Bs r + (Bs (Fin.mk r h)).numStates else gBlockOffset Bs r

/-- Monotonicity of `gBlockOffset`. -/
theorem gBlockOffset_mono {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P) :
    forall {r1 r2 : Nat}, r1 <= r2 -> gBlockOffset Bs r1 <= gBlockOffset Bs r2 := by
  intro r1 r2
  induction r2 with
  | zero =>
    intro h; have h0 : r1 = 0 := by omega
    subst h0; exact Nat.le_refl 0
  | succ r2' ih =>
    intro h
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt =>
      have hle := ih (Nat.le_of_lt_succ hlt); dsimp only [gBlockOffset]
      by_cases hr : r2' < m
      . simp only [hr, dite_true]; omega
      . simp only [hr, dite_false]; exact hle

/-- Every sub-block `r` fits inside `[gBlockOffset Bs r.val, gBlockOffset Bs m)`. -/
theorem gBlockOffset_sub_le {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P) (r : Fin m) :
    gBlockOffset Bs r.val + (Bs r).numStates <= gBlockOffset Bs m := by
  have h1 : gBlockOffset Bs (r.val + 1) = gBlockOffset Bs r.val + (Bs r).numStates := by
    dsimp only [gBlockOffset]; simp only [r.isLt, dite_true]
  rw [<- h1]; exact gBlockOffset_mono Bs r.isLt

/-- Disjointness of sub-block intervals for `r1.val < r2.val`. -/
theorem gBlockOffset_sep {numSyms k P m : Nat}
    (Bs : Fin m -> GBlock numSyms k P) {r1 r2 : Fin m} (hlt : r1.val < r2.val) :
    gBlockOffset Bs r1.val + (Bs r1).numStates <= gBlockOffset Bs r2.val := by
  have h1 : gBlockOffset Bs (r1.val + 1) = gBlockOffset Bs r1.val + (Bs r1).numStates := by
    dsimp only [gBlockOffset]; simp only [r1.isLt, dite_true]
  rw [<- h1]; exact gBlockOffset_mono Bs hlt

/-- State embedding of sub-block `r` into `Fin (gBlockOffset Bs m + 3)`. -/
def gWireSubState {numSyms k P m : Nat}
    (Bs : Fin m -> GBlock numSyms k P) (r : Fin m) (q : Fin (Bs r).numStates) :
    Fin (gBlockOffset Bs m + 3) :=
  Fin.mk (gBlockOffset Bs r.val + q.val) (by have := gBlockOffset_sub_le Bs r; omega)

/-- Concrete state index for a `WireSrc` in `gWireBlocks`. -/
def gWireSrcState {numSyms k P m : Nat}
    (Bs : Fin m -> GBlock numSyms k P) : WireSrc m -> Fin (gBlockOffset Bs m + 3)
  | .entryNode => Fin.mk (gBlockOffset Bs m) (by omega)
  | .subExit r true => gWireSubState Bs r (Bs r).exitT
  | .subExit r false => gWireSubState Bs r (Bs r).exitF

/-- Concrete state index for a `WireDst` in `gWireBlocks`. -/
def gWireDstState {numSyms k P m : Nat}
    (Bs : Fin m -> GBlock numSyms k P) : WireDst m -> Fin (gBlockOffset Bs m + 3)
  | .entryNode => Fin.mk (gBlockOffset Bs m) (by omega)
  | .subEntry r => gWireSubState Bs r (Bs r).entry
  | .outExit true => Fin.mk (gBlockOffset Bs m + 1) (by omega)
  | .outExit false => Fin.mk (gBlockOffset Bs m + 2) (by omega)

/-- Universal finite-graph `GBlock` wiring combinator using single `.op .stay` wire steps. -/
def gWireBlocks {numSyms k P : Nat} (m : Nat)
    (Bs : Fin m -> GBlock numSyms k P) (wires : List (Prod (WireSrc m) (WireDst m))) :
    GBlock numSyms k P :=
  GBlock.mk (gBlockOffset Bs m + 3)
    (Fin.mk (gBlockOffset Bs m) (by omega))
    (Fin.mk (gBlockOffset Bs m + 1) (by omega))
    (Fin.mk (gBlockOffset Bs m + 2) (by omega))
    ((List.finRange m).flatMap (fun r => gMapInstrsState (gWireSubState Bs r) (Bs r).instrs) ++
     wires.map (fun e => GPebInstr.mk (gWireSrcState Bs e.1) (.op .stay) (gWireDstState Bs e.2)))

/-- Sub-block embeddings in `gWireBlocks` are pairwise disjoint and individually injective. -/
theorem gWireSubState_inj {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P)
    {r1 r2 : Fin m} {q1 : Fin (Bs r1).numStates} {q2 : Fin (Bs r2).numStates}
    (heq : gWireSubState Bs r1 q1 = gWireSubState Bs r2 q2) : r1 = r2 /\ q1.val = q2.val := by
  have hv := congrArg Fin.val heq; dsimp only [gWireSubState] at hv
  cases Nat.lt_or_ge r1.val r2.val with
  | inl hlt => have := gBlockOffset_sep Bs hlt; have := q1.isLt; omega
  | inr hge =>
    cases Nat.lt_or_ge r2.val r1.val with
    | inl hgt => have := gBlockOffset_sep Bs hgt; have := q2.isLt; omega
    | inr hle =>
      have hr : r1 = r2 := Fin.ext (Nat.le_antisymm hle hge)
      subst hr; exact And.intro rfl (by omega)

/-- `gWireSrcState Bs` is injective whenever every sub-block has distinct exits. -/
theorem gWireSrcState_inj {numSyms k P m : Nat} {Bs : Fin m -> GBlock numSyms k P}
    (hdiff : forall r : Fin m, Not ((Bs r).exitT = (Bs r).exitF))
    {s1 s2 : WireSrc m} (heq : gWireSrcState Bs s1 = gWireSrcState Bs s2) : s1 = s2 := by
  cases s1 with
  | entryNode =>
    cases s2 with
    | entryNode => rfl
    | subExit r b =>
      have hv := congrArg Fin.val heq
      cases b with
      | false =>
        dsimp only [gWireSrcState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r; have := (Bs r).exitF.isLt; omega
      | true =>
        dsimp only [gWireSrcState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r; have := (Bs r).exitT.isLt; omega
  | subExit r1 b1 =>
    cases s2 with
    | entryNode =>
      have hv := congrArg Fin.val heq
      cases b1 with
      | false =>
        dsimp only [gWireSrcState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r1; have := (Bs r1).exitF.isLt; omega
      | true =>
        dsimp only [gWireSrcState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r1; have := (Bs r1).exitT.isLt; omega
    | subExit r2 b2 =>
      cases b1 with
      | false =>
        cases b2 with
        | false => cases gWireSubState_inj Bs heq with | intro hr _ => subst hr; rfl
        | true =>
          cases gWireSubState_inj Bs heq with | intro hr hqv =>
            subst hr; exact False.elim (hdiff _ (Fin.ext hqv.symm))
      | true =>
        cases b2 with
        | false =>
          cases gWireSubState_inj Bs heq with | intro hr hqv =>
            subst hr; exact False.elim (hdiff _ (Fin.ext hqv))
        | true => cases gWireSubState_inj Bs heq with | intro hr _ => subst hr; rfl

/-- Membership characterization for `(gWireBlocks m Bs wires).instrs`. -/
theorem mem_gWireBlocks_instrs {numSyms k P m : Nat}
    (Bs : Fin m -> GBlock numSyms k P) (wires : List (Prod (WireSrc m) (WireDst m)))
    (ins : GPebInstr numSyms k (gBlockOffset Bs m + 3) P) :
    Membership.mem (gWireBlocks m Bs wires).instrs ins <->
      (Exists fun r : Fin m => Exists fun j : GPebInstr numSyms k (Bs r).numStates P =>
        Membership.mem (Bs r).instrs j /\ gMapInstrState (gWireSubState Bs r) j = ins) \/
      (Exists fun e : Prod (WireSrc m) (WireDst m) =>
        Membership.mem wires e /\
        GPebInstr.mk (gWireSrcState Bs e.1) (.op .stay) (gWireDstState Bs e.2) = ins) := by
  unfold gWireBlocks; dsimp only
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, gMapInstrsState, List.mem_finRange, true_and]

/-- `gWireBlocks` preserves `GBlock.WF` for arbitrary `wires`. -/
theorem gWireBlocks_wf {numSyms k P m : Nat} {Bs : Fin m -> GBlock numSyms k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hwf : forall r : Fin m, (Bs r).WF base) : (gWireBlocks m Bs wires).WF base := by
  have hne : Not ((gWireBlocks m Bs wires).exitT = (gWireBlocks m Bs wires).exitF) := fun h => by
    have hv := congrArg Fin.val h; dsimp only [gWireBlocks] at hv; omega
  have hnoOut : forall (c : Nat) (hc : c < gBlockOffset Bs m + 3), gBlockOffset Bs m + 1 <= c ->
      (gWireBlocks m Bs wires).NoOutgoing (Fin.mk c hc) := fun c hc hge ins hm hsrc => by
    cases (mem_gWireBlocks_instrs Bs wires ins).mp hm with
    | inl hs =>
      cases hs with | intro r hr => cases hr with | intro j hj =>
        have hsrc' : (gMapInstrState (gWireSubState Bs r) j).src = Fin.mk c hc := by
          rw [hj.2]; exact hsrc
        have hv := congrArg Fin.val hsrc'
        dsimp only [gMapInstrState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r; have := j.src.isLt; omega
    | inr hw =>
      cases hw with | intro e he =>
        have hsrc' : gWireSrcState Bs e.1 = Fin.mk c hc := by
          rw [<- he.2] at hsrc; exact hsrc
        have hv := congrArg Fin.val hsrc'
        cases hs1 : e.1 with
        | entryNode => rw [hs1] at hv; dsimp only [gWireSrcState] at hv; omega
        | subExit r b =>
          rw [hs1] at hv
          cases b with
          | false =>
            dsimp only [gWireSrcState, gWireSubState] at hv
            have := gBlockOffset_sub_le Bs r; have := (Bs r).exitF.isLt; omega
          | true =>
            dsimp only [gWireSrcState, gWireSubState] at hv
            have := gBlockOffset_sub_le Bs r; have := (Bs r).exitT.isLt; omega
  refine And.intro hne (And.intro (hnoOut _ _ (by omega)) (And.intro (hnoOut _ _ (by omega))
    fun ins hm => ?_))
  cases (mem_gWireBlocks_instrs Bs wires ins).mp hm with
  | inl hs =>
    cases hs with | intro r hr => cases hr with | intro j hj =>
      rw [<- hj.2]; exact (hwf r).2.2.2 j hj.1
  | inr hw =>
    cases hw with | intro e he => rw [<- he.2]; trivial

/-- `gWireBlocks` preserves `GBlock.NoJumps` whenever all sub-blocks are `NoJumps`. -/
theorem gWireBlocks_noJumps {numSyms k P m : Nat} {Bs : Fin m -> GBlock numSyms k P}
    {wires : List (Prod (WireSrc m) (WireDst m))}
    (hnj : forall r : Fin m, (Bs r).NoJumps) : (gWireBlocks m Bs wires).NoJumps := by
  intro ins hm
  cases (mem_gWireBlocks_instrs Bs wires ins).mp hm with
  | inl hs =>
    cases hs with | intro r hr => cases hr with | intro j hj =>
      rw [<- hj.2]; exact hnj r j hj.1
  | inr hw =>
    cases hw with | intro e he => rw [<- he.2]; trivial

/-- `gWireBlocks` preserves `GBlock.DetWF` whenever all sub-blocks are `DetWF` and wire sources
are duplicate-free. -/
theorem gWireBlocks_detWF {numSyms k P m : Nat} {Bs : Fin m -> GBlock numSyms k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hdwf : forall r : Fin m, (Bs r).DetWF base) (hnodup : (wires.map Prod.fst).Nodup) :
    (gWireBlocks m Bs wires).DetWF base := by
  refine And.intro (gWireBlocks_wf (fun r => (hdwf r).1)) ?_
  have hsubNotWire : forall (r : Fin m) (j : GPebInstr numSyms k (Bs r).numStates P)
      (e : Prod (WireSrc m) (WireDst m)),
      Membership.mem (Bs r).instrs j ->
      Not (gWireSubState Bs r j.src = gWireSrcState Bs e.1) := fun r j e hj heq => by
    cases hs : e.1 with
    | entryNode =>
      rw [hs] at heq; have hv := congrArg Fin.val heq
      dsimp only [gWireSubState, gWireSrcState] at hv
      have := gBlockOffset_sub_le Bs r; have := j.src.isLt; omega
    | subExit r' b =>
      rw [hs] at heq; cases b with
      | true =>
        cases gWireSubState_inj Bs heq with | intro hr hqv =>
          subst hr; exact (hdwf r).1.2.1 j hj (Fin.ext hqv)
      | false =>
        cases gWireSubState_inj Bs heq with | intro hr hqv =>
          subst hr; exact (hdwf r).1.2.2.1 j hj (Fin.ext hqv)
  have hmemEdgeEq : forall {e1 e2 : Prod (WireSrc m) (WireDst m)},
      Membership.mem wires e1 -> Membership.mem wires e2 -> e1.1 = e2.1 -> e1 = e2 := by
    intro e1 e2 m1 m2 hfst
    induction wires with
    | nil => cases m1
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      cases List.mem_cons.mp m1 with
      | inl h1 =>
        subst h1; cases List.mem_cons.mp m2 with
        | inl h2 => exact h2.symm
        | inr h2 =>
          exact False.elim (hnodup.1 (List.mem_map.mpr (Exists.intro e2 (And.intro h2 hfst.symm))))
      | inr h1 =>
        cases List.mem_cons.mp m2 with
        | inl h2 =>
          subst h2
          exact False.elim (hnodup.1 (List.mem_map.mpr (Exists.intro e1 (And.intro h1 hfst))))
        | inr h2 => exact ih hnodup.2 h1 h2
  intro i1 i2 hm1 hm2 hsrc hne
  cases (mem_gWireBlocks_instrs Bs wires i1).mp hm1 with
  | inl hs1 =>
    cases hs1 with | intro r1 hr1 => cases hr1 with | intro j1 hj1 =>
      cases (mem_gWireBlocks_instrs Bs wires i2).mp hm2 with
      | inl hs2 =>
        cases hs2 with | intro r2 hr2 => cases hr2 with | intro j2 hj2 =>
          have hsrc' : gWireSubState Bs r1 j1.src = gWireSubState Bs r2 j2.src := by
            have h1 : (gMapInstrState (gWireSubState Bs r1) j1).src =
                (gMapInstrState (gWireSubState Bs r2) j2).src := by
              rw [hj1.2, hj2.2]; exact hsrc
            exact h1
          cases gWireSubState_inj Bs hsrc' with | intro hr hqv =>
            subst hr
            have hcomp := (hdwf r1).2 j1 j2 hj1.1 hj2.1 (Fin.ext hqv)
              (fun h => hne (by rw [<- hj1.2, <- hj2.2, h]))
            rw [<- hj1.2, <- hj2.2]; exact hcomp
      | inr hw2 =>
        cases hw2 with | intro e2 he2 =>
          rw [<- hj1.2, <- he2.2] at hsrc
          exact False.elim (hsubNotWire r1 j1 e2 hj1.1 hsrc)
  | inr hw1 =>
    cases hw1 with | intro e1 he1 =>
      cases (mem_gWireBlocks_instrs Bs wires i2).mp hm2 with
      | inl hs2 =>
        cases hs2 with | intro r2 hr2 => cases hr2 with | intro j2 hj2 =>
          rw [<- hj2.2, <- he1.2] at hsrc
          exact False.elim (hsubNotWire r2 j2 e1 hj2.1 hsrc.symm)
      | inr hw2 =>
        cases hw2 with | intro e2 he2 =>
          rw [<- he1.2, <- he2.2] at hsrc hne
          have heEq := hmemEdgeEq he1.1 he2.1
            (gWireSrcState_inj (fun r => (hdwf r).1.1) hsrc)
          subst heEq; exact absurd rfl hne

/-- Forward lifting of `GReach` from sub-block `r` into `gWireBlocks`. -/
theorem gWireBlocks_embed {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P)
    (wires : List (Prod (WireSrc m) (WireDst m))) (r : Fin m)
    (g : LabeledGraph numSyms) {c1 c2 : GConfig (Bs r).toGNPWA g}
    (hr : GReach (Bs r).toGNPWA g c1 c2) :
    GReach (gWireBlocks m Bs wires).toGNPWA g
      (gMapConfigState (gWireSubState Bs r) c1) (gMapConfigState (gWireSubState Bs r) c2) :=
  gReach_of_embed (gWireSubState Bs r) (fun ins hm =>
    (mem_gWireBlocks_instrs Bs wires _).mpr
      (Or.inl (Exists.intro r (Exists.intro ins (And.intro hm rfl))))) g hr

/-- Single wiring step across an edge `(s, d)` present in `wires`. -/
theorem gWireBlocks_wireStep {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P)
    (wires : List (Prod (WireSrc m) (WireDst m)))
    (s : WireSrc m) (d : WireDst m) (hm : Membership.mem wires (Prod.mk s d))
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P) :
    GStep (gWireBlocks m Bs wires).toGNPWA g
      (GConfig.mk (gWireSrcState Bs s) u alpha) (GConfig.mk (gWireDstState Bs d) u alpha) :=
  Exists.intro (GPebInstr.mk (gWireSrcState Bs s) (.op .stay) (gWireDstState Bs d))
    (And.intro ((mem_gWireBlocks_instrs Bs wires _).mpr
      (Or.inr (Exists.intro (Prod.mk s d) (And.intro hm rfl))))
      (And.intro rfl (And.intro rfl (And.intro rfl rfl))))

/-- Every sub-block `r` forms a `GClosedSlice` inside `gWireBlocks`. -/
theorem gWireBlocks_closedSlice {numSyms k P m : Nat} (Bs : Fin m -> GBlock numSyms k P)
    (wires : List (Prod (WireSrc m) (WireDst m))) (r : Fin m) :
    GClosedSlice (gWireBlocks m Bs wires) (Bs r) (gWireSubState Bs r) := by
  refine And.intro (fun _ _ hxy => Fin.ext (gWireSubState_inj Bs hxy).2)
    (fun q ins hnt hnf hm hsrc => ?_)
  cases (mem_gWireBlocks_instrs Bs wires ins).mp hm with
  | inl hs =>
    cases hs with | intro r' hr' => cases hr' with | intro j hj =>
      have hsrc' : gWireSubState Bs r' j.src = gWireSubState Bs r q := by
        have h1 : (gMapInstrState (gWireSubState Bs r') j).src = gWireSubState Bs r q := by
          rw [hj.2]; exact hsrc
        exact h1
      cases gWireSubState_inj Bs hsrc' with | intro hrr _ =>
        subst hrr; exact Exists.intro j (And.intro hj.1 hj.2.symm)
  | inr hw =>
    cases hw with | intro e he =>
      rw [<- he.2] at hsrc; dsimp only at hsrc
      cases hs1 : e.1 with
      | entryNode =>
        rw [hs1] at hsrc; have hv := congrArg Fin.val hsrc
        dsimp only [gWireSrcState, gWireSubState] at hv
        have := gBlockOffset_sub_le Bs r; have := q.isLt; omega
      | subExit r' b =>
        rw [hs1] at hsrc; cases b with
        | true =>
          cases gWireSubState_inj Bs hsrc with | intro hrr hqv =>
            subst hrr; exact False.elim (hnt (Fin.ext hqv.symm))
        | false =>
          cases gWireSubState_inj Bs hsrc with | intro hrr hqv =>
            subst hrr; exact False.elim (hnf (Fin.ext hqv.symm))

/-- Inversion of any outgoing step from a wire source `gWireSrcState Bs s` inside `gWireBlocks`. -/
theorem gWireBlocks_step_from_src_inv {numSyms k P m : Nat}
    {Bs : Fin m -> GBlock numSyms k P} {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hwf : forall r : Fin m, (Bs r).WF base)
    {g : LabeledGraph numSyms} {s : WireSrc m} {u : Fin k -> Fin g.numNodes}
    {alpha : GPebStack g P} {c2 : GConfig (gWireBlocks m Bs wires).toGNPWA g}
    (hst : GStep (gWireBlocks m Bs wires).toGNPWA g (GConfig.mk (gWireSrcState Bs s) u alpha) c2) :
    Exists fun d : WireDst m =>
      Membership.mem wires (Prod.mk s d) /\ c2 = GConfig.mk (gWireDstState Bs d) u alpha := by
  cases hst with | intro ins hins =>
    cases (mem_gWireBlocks_instrs Bs wires ins).mp hins.1 with
    | inl hs =>
      cases hs with | intro r hr => cases hr with | intro j hj =>
        have hEq : gWireSrcState Bs s = gWireSubState Bs r j.src := by
          have := hins.2.1; rw [<- hj.2] at this; exact this
        cases s with
        | entryNode =>
          have hv := congrArg Fin.val hEq; dsimp only [gWireSrcState, gWireSubState] at hv
          have := gBlockOffset_sub_le Bs r; have := j.src.isLt; omega
        | subExit r' b =>
          cases b with
          | true =>
            cases gWireSubState_inj Bs hEq.symm with | intro hrr hqv =>
              subst hrr; exact False.elim ((hwf r).2.1 j hj.1 (Fin.ext hqv))
          | false =>
            cases gWireSubState_inj Bs hEq.symm with | intro hrr hqv =>
              subst hrr; exact False.elim ((hwf r).2.2.1 j hj.1 (Fin.ext hqv))
    | inr hw =>
      cases hw with | intro e he =>
        have h2 := hins.2; rw [<- he.2] at h2
        cases c2 with | mk s2 h2' st2 =>
          dsimp only [GStepInstr] at h2
          have hsEq : s = e.1 := gWireSrcState_inj (fun r => (hwf r).1) h2.1
          cases e with | mk es ed =>
            dsimp only at hsEq h2; subst hsEq
            exact Exists.intro ed
              (And.intro he.1 (by rw [h2.2.1, h2.2.2.1, h2.2.2.2]))

/-- Any `GReachN` run in `gWireBlocks` from a wire source `s` to outer `exitT` begins with a wire step. -/
theorem gWireBlocks_from_src_exitT_inv {numSyms k P m : Nat}
    {Bs : Fin m -> GBlock numSyms k P} {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hwf : forall r : Fin m, (Bs r).WF base)
    {g : LabeledGraph numSyms} {n : Nat} {s : WireSrc m}
    {u u' : Fin k -> Fin g.numNodes} {alpha alpha' : GPebStack g P}
    (hr : GReachN (gWireBlocks m Bs wires).toGNPWA g n
      (GConfig.mk (gWireSrcState Bs s) u alpha)
      (GConfig.mk (gWireBlocks m Bs wires).exitT u' alpha')) :
    Exists fun n' : Nat => n' < n /\
      Exists fun d : WireDst m => Membership.mem wires (Prod.mk s d) /\
        GReachN (gWireBlocks m Bs wires).toGNPWA g n'
          (GConfig.mk (gWireDstState Bs d) u alpha)
          (GConfig.mk (gWireBlocks m Bs wires).exitT u' alpha') := by
  generalize hc1 : GConfig.mk (M := (gWireBlocks m Bs wires).toGNPWA)
      (gWireSrcState Bs s) u alpha = c1 at hr
  generalize hc2 : GConfig.mk (M := (gWireBlocks m Bs wires).toGNPWA)
      (gWireBlocks m Bs wires).exitT u' alpha' = c2 at hr
  cases hr with
  | zero _ =>
    have hEq : gWireSrcState Bs s = (gWireBlocks m Bs wires).exitT :=
      congrArg GConfig.state (hc1.trans hc2.symm)
    have hv := congrArg Fin.val hEq
    cases s with
    | entryNode => dsimp only [gWireSrcState, gWireBlocks] at hv; omega
    | subExit r b =>
      cases b with
      | false =>
        dsimp only [gWireSrcState, gWireSubState, gWireBlocks] at hv
        have := gBlockOffset_sub_le Bs r; have := (Bs r).exitF.isLt; omega
      | true =>
        dsimp only [gWireSrcState, gWireSubState, gWireBlocks] at hv
        have := gBlockOffset_sub_le Bs r; have := (Bs r).exitT.isLt; omega
  | @succ n' _ cMid _ hst hrTail =>
    subst hc1; subst hc2
    cases gWireBlocks_step_from_src_inv hwf hst with | intro d hd =>
      rw [hd.2] at hrTail
      exact Exists.intro n' (And.intro (Nat.lt_succ_self n') (Exists.intro d (And.intro hd.1 hrTail)))

/-- Any `GReachN` run in `gWireBlocks` from sub-block `r`'s entry to outer `exitT` exits `r` via a wire. -/
theorem gWireBlocks_from_sub_exitT_inv {numSyms k P m : Nat}
    {Bs : Fin m -> GBlock numSyms k P} {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hwf : forall r : Fin m, (Bs r).WF base) (r : Fin m)
    {g : LabeledGraph numSyms} {n : Nat}
    {u u' : Fin k -> Fin g.numNodes} {alpha alpha' : GPebStack g P}
    (hr : GReachN (gWireBlocks m Bs wires).toGNPWA g n
      (GConfig.mk (gWireSubState Bs r (Bs r).entry) u alpha)
      (GConfig.mk (gWireBlocks m Bs wires).exitT u' alpha')) :
    Exists fun b : Bool => Exists fun uMid : Fin k -> Fin g.numNodes =>
      Exists fun alphaMid : GPebStack g P => Exists fun n' : Nat => n' < n /\
        GReach (Bs r).toGNPWA g (GConfig.mk (Bs r).entry u alpha)
          (GConfig.mk (if b then (Bs r).exitT else (Bs r).exitF) uMid alphaMid) /\
        Exists fun d : WireDst m => Membership.mem wires (Prod.mk (.subExit r b) d) /\
          GReachN (gWireBlocks m Bs wires).toGNPWA g n'
            (GConfig.mk (gWireDstState Bs d) uMid alphaMid)
            (GConfig.mk (gWireBlocks m Bs wires).exitT u' alpha') := by
  have hnotInt : forall q' : Fin (Bs r).numStates,
      (gWireBlocks m Bs wires).exitT = gWireSubState Bs r q' ->
      q' = (Bs r).exitT \/ q' = (Bs r).exitF := fun q' he => by
    have hv := congrArg Fin.val he; dsimp only [gWireBlocks, gWireSubState] at hv
    have := gBlockOffset_sub_le Bs r; have := q'.isLt; omega
  cases gReachN_exit_slice (gWireBlocks_closedSlice Bs wires r) g hr (Bs r).entry rfl hnotInt with
  | intro qExit hqExit =>
    cases hqExit.2 with | intro uMid huMid => cases huMid with | intro alphaMid hmid =>
      cases hmid with | intro n2 hn2 =>
        cases hqExit.1 with
        | inl ht =>
          subst ht
          cases gWireBlocks_from_src_exitT_inv hwf (s := .subExit r true) hn2.2.2 with | intro n' hn' =>
            exact Exists.intro true (Exists.intro uMid (Exists.intro alphaMid
              (Exists.intro n' (And.intro (Nat.lt_of_lt_of_le hn'.1 hn2.1)
                (And.intro hn2.2.1 hn'.2)))))
        | inr hf =>
          subst hf
          cases gWireBlocks_from_src_exitT_inv hwf (s := .subExit r false) hn2.2.2 with | intro n' hn' =>
            exact Exists.intro false (Exists.intro uMid (Exists.intro alphaMid
              (Exists.intro n' (And.intro (Nat.lt_of_lt_of_le hn'.1 hn2.1)
                (And.intro hn2.2.1 hn'.2)))))

/-! ### Injective Pebble Remapping (`gRemapPebbles`) -/

/-- Remap pebble identifiers inside a `GPebTest` along `f`. -/
def gMapPebTest {numSyms k P1 P2 : Nat} (f : Fin P1 -> Fin P2) :
    GPebTest numSyms k P1 -> GPebTest numSyms k P2
  | .lab i s => .lab i s
  | .inedge i s => .inedge i s
  | .outedge i s => .outedge i s
  | .peb i x => .peb i (f x)

/-- Remap pebble identifiers inside a `GPebOp` along `f`. -/
def gMapPebOp {numSyms k P1 P2 : Nat} (f : Fin P1 -> Fin P2) :
    GPebOp numSyms k P1 -> GPebOp numSyms k P2
  | .stay => .stay
  | .inmove i s => .inmove i s
  | .outmove i s => .outmove i s
  | .drop i x => .drop i (f x)
  | .retrieve x => .retrieve (f x)
  | .jump i x => .jump i (f x)

/-- Remap pebble identifiers inside a `GPebLabel` along `f`. -/
def gMapPebLabel {numSyms k P1 P2 : Nat} (f : Fin P1 -> Fin P2) :
    GPebLabel numSyms k P1 -> GPebLabel numSyms k P2
  | .op o => .op (gMapPebOp f o)
  | .posTest t => .posTest (gMapPebTest f t)
  | .negTest t => .negTest (gMapPebTest f t)

/-- Remap pebble identifiers inside a `GPebInstr` along `f`. -/
def gMapPebInstr {numSyms k Q P1 P2 : Nat} (f : Fin P1 -> Fin P2)
    (ins : GPebInstr numSyms k Q P1) : GPebInstr numSyms k Q P2 :=
  GPebInstr.mk ins.src (gMapPebLabel f ins.lbl) ins.dst

/-- Remap pebble identifiers across an entire `GBlock`. -/
def gRemapPebbles {numSyms k P1 P2 : Nat} (f : Fin P1 -> Fin P2)
    (B : GBlock numSyms k P1) : GBlock numSyms k P2 :=
  GBlock.mk B.numStates B.entry B.exitT B.exitF (B.instrs.map (gMapPebInstr f))

/-- `gRemapPebbles` preserves `GBlock.WF` whenever `f` maps `>= b1` into `>= b2`. -/
theorem gRemapPebbles_wf {numSyms k P1 P2 : Nat} {f : Fin P1 -> Fin P2} {b1 b2 : Nat}
    (hf : forall x : Fin P1, b1 <= x.val -> b2 <= (f x).val) {B : GBlock numSyms k P1}
    (hwf : B.WF b1) : (gRemapPebbles f B).WF b2 := by
  refine And.intro hwf.1 (And.intro ?_ (And.intro ?_ ?_))
  . intro ins hm; cases List.mem_map.mp hm with | intro j hj => rw [<- hj.2]; exact hwf.2.1 j hj.1
  . intro ins hm; cases List.mem_map.mp hm with | intro j hj => rw [<- hj.2]; exact hwf.2.2.1 j hj.1
  . intro ins hm
    cases List.mem_map.mp hm with | intro j hj =>
      have hjc := hwf.2.2.2 j hj.1; rw [<- hj.2]; dsimp only [gMapPebInstr]
      cases hl : j.lbl with
      | op o =>
        rw [hl] at hjc
        cases o with
        | stay | inmove _ _ | outmove _ _ | jump _ _ => trivial
        | drop _ x | retrieve x => dsimp only [gMapPebLabel, gMapPebOp]; exact hf x hjc
      | posTest _ | negTest _ => trivial

/-- `gRemapPebbles` preserves `GBlock.NoJumps`. -/
theorem gRemapPebbles_noJumps {numSyms k P1 P2 : Nat} (f : Fin P1 -> Fin P2)
    {B : GBlock numSyms k P1} (hnj : B.NoJumps) : (gRemapPebbles f B).NoJumps := by
  intro ins hm
  cases List.mem_map.mp hm with | intro j hj =>
    have hj' := hnj j hj.1; rw [<- hj.2]; dsimp only [gMapPebInstr]
    cases hl : j.lbl with
    | op o =>
      rw [hl] at hj'
      cases o with
      | stay | inmove _ _ | outmove _ _ | drop _ _ | retrieve _ => trivial
      | jump _ _ => exact hj'
    | posTest _ | negTest _ => trivial

/-- `gRemapPebbles` preserves `GBlock.DetWF`. -/
theorem gRemapPebbles_detWF {numSyms k P1 P2 : Nat} {f : Fin P1 -> Fin P2} {b1 b2 : Nat}
    (hf : forall x : Fin P1, b1 <= x.val -> b2 <= (f x).val) {B : GBlock numSyms k P1}
    (hdwf : B.DetWF b1) : (gRemapPebbles f B).DetWF b2 := by
  refine And.intro (gRemapPebbles_wf hf hdwf.1) (fun i1 i2 hm1 hm2 hsrc hne => ?_)
  cases List.mem_map.mp hm1 with | intro j1 hj1 =>
  cases List.mem_map.mp hm2 with | intro j2 hj2 =>
    have hcomp := hdwf.2 j1 j2 hj1.1 hj2.1 (by rw [<- hj1.2, <- hj2.2] at hsrc; exact hsrc)
      (fun h => hne (by rw [<- hj1.2, <- hj2.2, h]))
    rw [<- hj1.2, <- hj2.2]
    cases l1 : j1.lbl <;> cases l2 : j2.lbl <;>
      simp only [l1, l2, GPebLabel.IsComplement, gMapPebInstr, gMapPebLabel] at hcomp |-
    . rw [hcomp]
    . rw [hcomp]

/-- Map a graph pebble stack prefix through `f`. -/
def gMapStackPeb {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    (f : Fin P1 -> Fin P2) (gamma : GPebStack g P1) : GPebStack g P2 :=
  gamma.map (fun p => Prod.mk (f p.1) p.2)

/-- Ambient stack compatibility between `alpha1` (`< base`) and `beta` under injective `f`,
including exact `gStackLookup` agreement for `jump` instructions. -/
def GStackCompat {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    (base : Nat) (f : Fin P1 -> Fin P2) (alpha1 : GPebStack g P1) (beta : GPebStack g P2) : Prop :=
  (forall x y : Fin P1, f x = f y -> x = y) /\
  GStackBounded base alpha1 /\
  (forall x : Fin P1, x.val < base -> forall w : Fin g.numNodes,
    Membership.mem alpha1 (Prod.mk x w) <-> Membership.mem beta (Prod.mk (f x) w)) /\
  (forall x : Fin P1, x.val < base -> gStackLookup alpha1 x = gStackLookup beta (f x)) /\
  (forall x : Fin P1, base <= x.val -> Not (Membership.mem (beta.map Prod.fst) (f x)))

/-- Build `GStackCompat` from `GStackNodup` on both stacks plus membership equivalence. -/
theorem gStackCompat_of_nodup {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    (base : Nat) (f : Fin P1 -> Fin P2)
    (hinj : forall x y : Fin P1, f x = f y -> x = y)
    {alpha1 : GPebStack g P1} {beta : GPebStack g P2}
    (hnd1 : GStackNodup alpha1) (hnd2 : GStackNodup beta) (hbnd : GStackBounded base alpha1)
    (hmem : forall x : Fin P1, x.val < base -> forall w : Fin g.numNodes,
      Membership.mem alpha1 (Prod.mk x w) <-> Membership.mem beta (Prod.mk (f x) w))
    (hfree : forall x : Fin P1, base <= x.val -> Not (Membership.mem (beta.map Prod.fst) (f x))) :
    GStackCompat base f alpha1 beta := by
  refine And.intro hinj (And.intro hbnd (And.intro hmem (And.intro ?_ hfree)))
  intro x hx
  cases hl1 : gStackLookup alpha1 x with
  | none =>
    cases hl2 : gStackLookup beta (f x) with
    | none => rfl
    | some w =>
      have hm1 := (hmem x hx w).mpr ((gStackLookup_eq_some_iff_mem beta hnd2 (f x) w).mp hl2)
      have hsome := (gStackLookup_eq_some_iff_mem alpha1 hnd1 x w).mpr hm1
      rw [hl1] at hsome; cases hsome
  | some w =>
    have hm1 := (gStackLookup_eq_some_iff_mem alpha1 hnd1 x w).mp hl1
    have hm2 := (hmem x hx w).mp hm1
    exact ((gStackLookup_eq_some_iff_mem beta hnd2 (f x) w).mpr hm2).symm

/-- `gStackLookup` over an appended stack splits cleanly by membership in the prefix. -/
theorem gStackLookup_append_of_not_mem {numSyms P : Nat} {g : LabeledGraph numSyms}
    (x : Fin P) : forall (gamma alpha : GPebStack g P),
      Not (Membership.mem (gamma.map Prod.fst) x) ->
      gStackLookup (gamma ++ alpha) x = gStackLookup alpha x
  | [], _, _ => rfl
  | (y, w) :: rest, alpha, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Not (y = x) := fun h => hnot.1 h.symm
    dsimp only [List.cons_append, gStackLookup]
    simp only [hne, ite_false]
    exact gStackLookup_append_of_not_mem x rest alpha hnot.2

/-- `gStackLookup` commutes with injective `gMapStackPeb` over `GStackCompat`. -/
theorem gStackLookup_remap {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    {base : Nat} {f : Fin P1 -> Fin P2} {alpha1 : GPebStack g P1} {beta : GPebStack g P2}
    (hcmp : GStackCompat base f alpha1 beta) {gamma : GPebStack g P1} (hg : GStackAbove base gamma)
    (x : Fin P1) :
    gStackLookup (gMapStackPeb f gamma ++ beta) (f x) = gStackLookup (gamma ++ alpha1) x := by
  induction gamma with
  | nil =>
    simp only [gMapStackPeb, List.map_nil, List.nil_append]
    by_cases hx : x.val < base
    . exact (hcmp.2.2.2.1 x hx).symm
    . have hge : base <= x.val := by omega
      have hn1 : gStackLookup alpha1 x = none := by
        cases h : gStackLookup alpha1 x with
        | none => rfl
        | some w => have := hcmp.2.1 x w (gStackLookup_mem alpha1 x w h); omega
      have hn2 : gStackLookup beta (f x) = none := by
        cases h : gStackLookup beta (f x) with
        | none => rfl
        | some w =>
          exact False.elim (hcmp.2.2.2.2 x hge
            (List.mem_map.mpr (Exists.intro (Prod.mk (f x) w)
              (And.intro (gStackLookup_mem beta (f x) w h) rfl))))
      rw [hn1, hn2]
  | cons hd tl ih =>
    cases hd with | mk y w =>
    unfold gMapStackPeb; simp only [List.map_cons, List.cons_append, gStackLookup]
    by_cases hyx : y = x
    . subst hyx; simp only [ite_true]
    . have hfyx : Not (f y = f x) := fun h => hyx (hcmp.1 y x h)
      simp only [hyx, hfyx, ite_false]
      exact ih (fun p v hm => hg p v (List.Mem.tail _ hm))

/-- Evaluation of `gMapPebTest f` agrees between `gamma ++ alpha1` and `gMapStackPeb f gamma ++ beta`. -/
theorem gEvalTest_remap {numSyms k P1 P2 : Nat} {g : LabeledGraph numSyms}
    {base : Nat} {f : Fin P1 -> Fin P2} {alpha1 : GPebStack g P1} {beta : GPebStack g P2}
    (hcmp : GStackCompat base f alpha1 beta) {gamma : GPebStack g P1} (hg : GStackAbove base gamma)
    (u : Fin k -> Fin g.numNodes) (tst : GPebTest numSyms k P1) :
    gEvalTest g u (gMapStackPeb f gamma ++ beta) (gMapPebTest f tst) <->
      gEvalTest g u (gamma ++ alpha1) tst := by
  cases tst with
  | lab _ _ | inedge _ _ | outedge _ _ => exact Iff.rfl
  | peb i x =>
    simp only [gMapPebTest, gEvalTest, List.mem_append]
    by_cases hx : x.val < base
    . constructor
      . intro h; cases h with
        | inl hm =>
          cases List.mem_map.mp hm with | intro pair hp =>
            have hge := hg pair.1 pair.2 hp.1
            rw [hcmp.1 _ _ (Prod.mk.inj hp.2).1] at hge; omega
        | inr hb => exact Or.inr ((hcmp.2.2.1 x hx (u i)).mpr hb)
      . intro h; cases h with
        | inl hm => have := hg x (u i) hm; omega
        | inr ha => exact Or.inr ((hcmp.2.2.1 x hx (u i)).mp ha)
    . constructor
      . intro h; cases h with
        | inl hm =>
          cases List.mem_map.mp hm with | intro pair hp =>
            have h1 := hcmp.1 _ _ (Prod.mk.inj hp.2).1; have h2 := (Prod.mk.inj hp.2).2
            exact Or.inl (by rw [<- h1, <- h2]; exact hp.1)
        | inr hb =>
          exact False.elim (hcmp.2.2.2.2 x (by omega)
            (List.mem_map.mpr (Exists.intro (Prod.mk (f x) (u i)) (And.intro hb rfl))))
      . intro h; cases h with
        | inl hm =>
          exact Or.inl (List.mem_map.mpr (Exists.intro (Prod.mk x (u i)) (And.intro hm rfl)))
        | inr ha => have := hcmp.2.1 x (u i) ha; omega

/-- Key-presence equivalence for `base <= x.val` under `GStackCompat`. -/
theorem mem_fst_gRemap_iff {numSyms P1 P2 : Nat} {g : LabeledGraph numSyms}
    {base : Nat} {f : Fin P1 -> Fin P2} {alpha1 : GPebStack g P1} {beta : GPebStack g P2}
    (hcmp : GStackCompat base f alpha1 beta) {gamma : GPebStack g P1} {x : Fin P1}
    (hx : base <= x.val) :
    Membership.mem ((gMapStackPeb f gamma ++ beta).map Prod.fst) (f x) <->
      Membership.mem ((gamma ++ alpha1).map Prod.fst) x := by
  simp only [List.map_append, List.mem_append, List.mem_map]
  constructor
  . intro h; cases h with
    | inl hm =>
      cases hm with | intro pair hp => cases List.mem_map.mp hp.1 with | intro q hq =>
        exact Or.inl (Exists.intro q
          (And.intro hq.1 (hcmp.1 _ _ (by rw [<- hq.2] at hp; exact hp.2))))
    | inr hb => exact False.elim (hcmp.2.2.2.2 x hx (List.mem_map.mpr hb))
  . intro h; cases h with
    | inl hm =>
      cases hm with | intro q hq =>
        exact Or.inl (Exists.intro (Prod.mk (f q.1) q.2)
          (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq.1 rfl))) (congrArg f hq.2)))
    | inr ha =>
      cases ha with | intro q hq =>
        have := hcmp.2.1 q.1 q.2 hq.1; rw [hq.2] at this; omega

/-- Single-step forward correspondence for `gRemapPebbles`. -/
theorem gStep_remap_fwd {numSyms k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : GBlock numSyms k P1} (hcl : B.BaseClean base) (g : LabeledGraph numSyms)
    {alpha1 : GPebStack g P1} {beta : GPebStack g P2} (hcmp : GStackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {g1 : GPebStack g P1}
    (hg1 : GStackAbove base g1) {s2 : GPebStack g P1}
    (hst : GStep B.toGNPWA g (GConfig.mk q1 u1 (g1 ++ alpha1)) (GConfig.mk q2 u2 s2)) :
    Exists fun g2 : GPebStack g P1 => GStackAbove base g2 /\ s2 = g2 ++ alpha1 /\
      GStep (gRemapPebbles f B).toGNPWA g
        (GConfig.mk q1 u1 (gMapStackPeb f g1 ++ beta))
        (GConfig.mk q2 u2 (gMapStackPeb f g2 ++ beta)) := by
  cases hst with | intro ins hins =>
    have hinsClean := hcl ins hins.1
    have hinsR : Membership.mem (gRemapPebbles f B).instrs (gMapPebInstr f ins) :=
      List.mem_map.mpr (Exists.intro ins (And.intro hins.1 rfl))
    have hsrc := hins.2.1; have hdst := hins.2.2.1; have hb := hins.2.2.2
    cases ins with | mk isrc ilbl idst =>
      dsimp only at hsrc hdst hb hinsClean
      cases ilbl with
      | op o =>
        cases o with
        | stay =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2
            (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst (And.intro hb.1 rfl))
        | inmove i s =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
            (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
        | outmove i s =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
            (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
        | drop i x =>
          have hg2 : GStackAbove base (Prod.mk x (u1 i) :: g1) := fun p w hm => by
            cases List.mem_cons.mp hm with
            | inl hh => rw [(Prod.mk.inj hh).1]; exact hinsClean
            | inr ht => exact hg1 p w ht
          refine Exists.intro (Prod.mk x (u1 i) :: g1)
            (And.intro hg2 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro (fun h => hb.1 ((mem_fst_gRemap_iff hcmp hinsClean).mp h))
              (And.intro hb.2.1 rfl)))
        | retrieve x =>
          cases hb.2 with | intro w hw =>
            cases g1 with
            | nil =>
              rw [List.nil_append] at hw
              have := hcmp.2.1 x w (by rw [hw]; exact List.Mem.head _); omega
            | cons hd tl =>
              rw [List.cons_append] at hw
              have hhd : hd = Prod.mk x w := (List.cons.inj hw).1
              have htl : s2 = tl ++ alpha1 := (List.cons.inj hw).2.symm
              refine Exists.intro tl (And.intro (fun p v hm => hg1 p v (List.Mem.tail _ hm))
                (And.intro htl (Exists.intro _ (And.intro hinsR ?_))))
              exact And.intro hsrc (And.intro hdst
                (And.intro hb.1 (Exists.intro w (by rw [hhd]; rfl))))
        | jump i x =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
            (Exists.intro _ (And.intro hinsR ?_))))
          refine And.intro hsrc (And.intro hdst
            (And.intro ?_ (And.intro hb.2.1 rfl)))
          rw [gStackLookup_remap hcmp hg1 x]; exact hb.1
      | posTest tst =>
        refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
          (Exists.intro _ (And.intro hinsR ?_))))
        exact And.intro hsrc (And.intro hdst
          (And.intro ((gEvalTest_remap hcmp hg1 u1 tst).mpr hb.1) (And.intro hb.2.1 rfl)))
      | negTest tst =>
        refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
          (Exists.intro _ (And.intro hinsR ?_))))
        exact And.intro hsrc (And.intro hdst
          (And.intro (fun h => hb.1 ((gEvalTest_remap hcmp hg1 u1 tst).mp h))
            (And.intro hb.2.1 rfl)))

/-- Single-step backward correspondence for `gRemapPebbles`. -/
theorem gStep_remap_bwd {numSyms k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : GBlock numSyms k P1} (hcl : B.BaseClean base) (g : LabeledGraph numSyms)
    {alpha1 : GPebStack g P1} {beta : GPebStack g P2} (hcmp : GStackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {g1 : GPebStack g P1}
    (hg1 : GStackAbove base g1) {s2 : GPebStack g P2}
    (hst : GStep (gRemapPebbles f B).toGNPWA g
      (GConfig.mk q1 u1 (gMapStackPeb f g1 ++ beta)) (GConfig.mk q2 u2 s2)) :
    Exists fun g2 : GPebStack g P1 => GStackAbove base g2 /\ s2 = gMapStackPeb f g2 ++ beta /\
      GStep B.toGNPWA g (GConfig.mk q1 u1 (g1 ++ alpha1)) (GConfig.mk q2 u2 (g2 ++ alpha1)) := by
  cases hst with | intro insR hinsR =>
    cases List.mem_map.mp hinsR.1 with | intro ins hins =>
      have hinsClean := hcl ins hins.1
      have h2 := hinsR.2; rw [<- hins.2] at h2
      cases ins with | mk isrc ilbl idst =>
        have hsrc := h2.1; have hdst := h2.2.1; have hb := h2.2.2
        dsimp only [gMapPebInstr] at hsrc hdst hb hinsClean
        cases ilbl with
        | op o =>
          cases o with
          | stay =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2
              (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst (And.intro hb.1 rfl))
          | inmove i s =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
              (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
          | outmove i s =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
              (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
          | drop i x =>
            have hg2 : GStackAbove base (Prod.mk x (u1 i) :: g1) := fun p w hm => by
              cases List.mem_cons.mp hm with
              | inl hh => rw [(Prod.mk.inj hh).1]; exact hinsClean
              | inr ht => exact hg1 p w ht
            refine Exists.intro (Prod.mk x (u1 i) :: g1)
              (And.intro hg2 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst
              (And.intro (fun h => hb.1 ((mem_fst_gRemap_iff hcmp hinsClean).mpr h))
                (And.intro hb.2.1 rfl)))
          | retrieve x =>
            cases hb.2 with | intro w hw =>
              cases g1 with
              | nil =>
                rw [gMapStackPeb, List.map_nil, List.nil_append] at hw
                exact False.elim (hcmp.2.2.2.2 x hinsClean
                  (List.mem_map.mpr (Exists.intro (Prod.mk (f x) w)
                    (And.intro (by rw [hw]; exact List.Mem.head _) rfl))))
              | cons hd tl =>
                rw [gMapStackPeb, List.map_cons, List.cons_append] at hw
                have hdx : hd.1 = x := hcmp.1 _ _ (Prod.mk.inj (List.cons.inj hw).1).1
                have hdw : hd.2 = w := (Prod.mk.inj (List.cons.inj hw).1).2
                have htl : s2 = gMapStackPeb f tl ++ beta := (List.cons.inj hw).2.symm
                refine Exists.intro tl (And.intro (fun p v hm => hg1 p v (List.Mem.tail _ hm))
                  (And.intro htl (Exists.intro _ (And.intro hins.1 ?_))))
                refine And.intro hsrc (And.intro hdst (And.intro hb.1 (Exists.intro w ?_)))
                cases hd with | mk p v => dsimp only at hdx hdw; subst hdx; subst hdw; rfl
          | jump i x =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
              (Exists.intro _ (And.intro hins.1 ?_))))
            refine And.intro hsrc (And.intro hdst (And.intro ?_ (And.intro hb.2.1 rfl)))
            rw [<- gStackLookup_remap hcmp hg1 x]; exact hb.1
        | posTest tst =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
            (Exists.intro _ (And.intro hins.1 ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro ((gEvalTest_remap hcmp hg1 u1 tst).mp hb.1) (And.intro hb.2.1 rfl)))
        | negTest tst =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2
            (Exists.intro _ (And.intro hins.1 ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro (fun h => hb.1 ((gEvalTest_remap hcmp hg1 u1 tst).mpr h))
              (And.intro hb.2.1 rfl)))

/-- Forward multi-step simulation of `gRemapPebbles` for stack-preserving runs. -/
theorem gRemapPebbles_reach {numSyms k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : GBlock numSyms k P1} (hcl : B.BaseClean base) (g : LabeledGraph numSyms)
    {alpha1 : GPebStack g P1} {beta : GPebStack g P2} (hcmp : GStackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes}
    (hr : GReach B.toGNPWA g (GConfig.mk q1 u1 alpha1) (GConfig.mk q2 u2 alpha1)) :
    GReach (gRemapPebbles f B).toGNPWA g (GConfig.mk q1 u1 beta) (GConfig.mk q2 u2 beta) := by
  have haux : forall {c1 c2 : GConfig B.toGNPWA g}, GReach B.toGNPWA g c1 c2 ->
      forall g1, GStackAbove base g1 -> c1.stack = g1 ++ alpha1 ->
        Exists fun g2 => GStackAbove base g2 /\ c2.stack = g2 ++ alpha1 /\
          GReach (gRemapPebbles f B).toGNPWA g
            (GConfig.mk c1.state c1.heads (gMapStackPeb f g1 ++ beta))
            (GConfig.mk c2.state c2.heads (gMapStackPeb f g2 ++ beta)) := by
    intro c1 c2 hrun; induction hrun with
    | refl _ => intro g1 hg1 hs1; exact Exists.intro g1 (And.intro hg1 (And.intro hs1 (RTC.refl _)))
    | @step cA cB _ hst _ ih =>
      intro g1 hg1 hs1; cases cA with | mk _ _ _ => cases cB with | mk _ _ _ =>
        dsimp only at hs1; subst hs1
        cases gStep_remap_fwd hcl g hcmp hg1 hst with | intro gM hgM =>
          cases ih gM hgM.1 hgM.2.1 with | intro g2 hg2 =>
            exact Exists.intro g2
              (And.intro hg2.1 (And.intro hg2.2.1 (RTC.step hgM.2.2 hg2.2.2)))
  cases haux hr [] (fun _ _ hm => by cases hm) rfl with | intro g2 hg2 =>
    cases g2 with
    | nil => exact hg2.2.2
    | cons _ _ =>
      have hl := congrArg List.length hg2.2.1
      simp only [List.length_cons, List.length_append] at hl; omega

/-- Backward multi-step simulation of `gRemapPebbles`. -/
theorem gRemapPebbles_reach_inv {numSyms k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : GBlock numSyms k P1} (hcl : B.BaseClean base) (g : LabeledGraph numSyms)
    {alpha1 : GPebStack g P1} {beta : GPebStack g P2} (hcmp : GStackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {beta' : GPebStack g P2}
    (hr : GReach (gRemapPebbles f B).toGNPWA g
      (GConfig.mk q1 u1 beta) (GConfig.mk q2 u2 beta')) :
    Exists fun g2 : GPebStack g P1 => beta' = gMapStackPeb f g2 ++ beta /\
      GReach B.toGNPWA g (GConfig.mk q1 u1 alpha1) (GConfig.mk q2 u2 (g2 ++ alpha1)) := by
  have haux : forall {c1 c2 : GConfig (gRemapPebbles f B).toGNPWA g},
      GReach (gRemapPebbles f B).toGNPWA g c1 c2 ->
      forall g1, GStackAbove base g1 -> c1.stack = gMapStackPeb f g1 ++ beta ->
        Exists fun g2 => GStackAbove base g2 /\ c2.stack = gMapStackPeb f g2 ++ beta /\
          GReach B.toGNPWA g (GConfig.mk c1.state c1.heads (g1 ++ alpha1))
            (GConfig.mk c2.state c2.heads (g2 ++ alpha1)) := by
    intro c1 c2 hrun; induction hrun with
    | refl _ => intro g1 hg1 hs1; exact Exists.intro g1 (And.intro hg1 (And.intro hs1 (RTC.refl _)))
    | @step cA cB _ hst _ ih =>
      intro g1 hg1 hs1; cases cA with | mk _ _ _ => cases cB with | mk _ _ _ =>
        dsimp only at hs1; subst hs1
        cases gStep_remap_bwd hcl g hcmp hg1 hst with | intro gM hgM =>
          cases ih gM hgM.1 hgM.2.1 with | intro g2 hg2 =>
            exact Exists.intro g2
              (And.intro hg2.1 (And.intro hg2.2.1 (RTC.step hgM.2.2 hg2.2.2)))
  cases haux hr [] (fun _ _ hm => by cases hm) rfl with | intro g2 hg2 =>
    exact Exists.intro g2 (And.intro hg2.2.1 hg2.2.2)

/-! ### Primitive Graph Blocks and Structured Combinators -/

/-- Constant-output `GBlock` (zero steps, immediately at `exitT` if `b = true` else `exitF`). -/
def gBlockConst {numSyms k P : Nat} (b : Bool) : GBlock numSyms k P :=
  GBlock.mk 2 (if b then Fin.mk 0 (by decide) else Fin.mk 1 (by decide))
    (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) []

/-- `gBlockConst b` is deterministically well-formed above any `base`. -/
theorem gBlockConst_detWF {numSyms k P : Nat} (b : Bool) (base : Nat) :
    (gBlockConst (numSyms := numSyms) (k := k) (P := P) b).DetWF base :=
  And.intro (And.intro (fun h => by cases h) (And.intro (fun _ hm => by cases hm)
    (And.intro (fun _ hm => by cases hm) (fun _ hm => by cases hm)))) (fun _ _ hm => by cases hm)

/-- `gBlockConst b` uses no jumps. -/
theorem gBlockConst_noJumps {numSyms k P : Nat} (b : Bool) :
    (gBlockConst (numSyms := numSyms) (k := k) (P := P) b).NoJumps :=
  fun _ hm => by cases hm

/-- Single-operation `GBlock`: executes `o` and exits at `exitT`. -/
def gBlockOp {numSyms k P : Nat} (o : GPebOp numSyms k P) : GBlock numSyms k P :=
  GBlock.mk 3 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide))
    [GPebInstr.mk (Fin.mk 0 (by decide)) (.op o) (Fin.mk 1 (by decide))]

/-- `gBlockOp o` is deterministically well-formed whenever `o` respects `base`. -/
theorem gBlockOp_detWF {numSyms k P : Nat} (o : GPebOp numSyms k P) (base : Nat)
    (hc : match o with | .drop _ x => base <= x.val | .retrieve x => base <= x.val | _ => True) :
    (gBlockOp o).DetWF base := by
  refine And.intro (And.intro (fun h => by cases h) (And.intro ?_ (And.intro ?_ ?_))) ?_
  . intro ins hm; cases hm with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with | head => cases o <;> exact hc | tail _ h => cases h
  . intro i1 i2 h1 h2 _ hne
    cases h1 with
    | head => cases h2 with | head => exact absurd rfl hne | tail _ h => cases h
    | tail _ h => cases h

/-- `gBlockOp o` is `NoJumps` whenever `o.IsNoJump`. -/
theorem gBlockOp_noJumps {numSyms k P : Nat} {o : GPebOp numSyms k P} (h : o.IsNoJump) :
    (gBlockOp o).NoJumps := fun _ hm => by
  cases hm with | head => exact h | tail _ ht => cases ht

/-- Execution helper for `gBlockOp .stay`. -/
theorem gBlockOp_reach_stay {numSyms k P : Nat} (g : LabeledGraph numSyms)
    (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P) :
    let B : GBlock numSyms k P := gBlockOp .stay
    GReach B.toGNPWA g (GConfig.mk B.entry u alpha) (GConfig.mk B.exitT u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

/-- Execution helper for `gBlockOp (.inmove i s)`. -/
theorem gBlockOp_reach_inmove {numSyms k P : Nat} (i : Fin k) (s : Fin numSyms)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    {w : Fin g.numNodes} (hi : g.inEdge s (u i) = some w) :
    let B : GBlock numSyms k P := gBlockOp (.inmove i s)
    GReach B.toGNPWA g (GConfig.mk B.entry u alpha) (GConfig.mk B.exitT (gUpdateHead u i w) alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl
    (And.intro (by dsimp only; rw [gUpdateHead_self]; exact hi)
      (And.intro (fun h hh => gUpdateHead_other u hh w) rfl))))))

/-- Execution helper for `gBlockOp (.outmove i s)`. -/
theorem gBlockOp_reach_outmove {numSyms k P : Nat} (i : Fin k) (s : Fin numSyms)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    {w : Fin g.numNodes} (ho : g.outEdge s (u i) = some w) :
    let B : GBlock numSyms k P := gBlockOp (.outmove i s)
    GReach B.toGNPWA g (GConfig.mk B.entry u alpha) (GConfig.mk B.exitT (gUpdateHead u i w) alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl
    (And.intro (by dsimp only; rw [gUpdateHead_self]; exact ho)
      (And.intro (fun h hh => gUpdateHead_other u hh w) rfl))))))

/-- Execution helper for `gBlockOp (.drop i x)`. -/
theorem gBlockOp_reach_drop {numSyms k P : Nat} (i : Fin k) (x : Fin P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnot : Not (Membership.mem (alpha.map Prod.fst) x)) :
    let B : GBlock numSyms k P := gBlockOp (.drop i x)
    GReach B.toGNPWA g (GConfig.mk B.entry u alpha)
      (GConfig.mk B.exitT u (Prod.mk x (u i) :: alpha)) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro hnot (And.intro rfl rfl))))))

/-- Execution helper for `gBlockOp (.retrieve x)`. -/
theorem gBlockOp_reach_retrieve {numSyms k P : Nat} (x : Fin P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (w : Fin g.numNodes)
    (alpha : GPebStack g P) :
    let B : GBlock numSyms k P := gBlockOp (.retrieve x)
    GReach B.toGNPWA g (GConfig.mk B.entry u (Prod.mk x w :: alpha)) (GConfig.mk B.exitT u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro w rfl))))))

/-- Execution helper for `gBlockOp (.jump i x)`. -/
theorem gBlockOp_reach_jump {numSyms k P : Nat} (i : Fin k) (x : Fin P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    {w : Fin g.numNodes} (hlk : gStackLookup alpha x = some w) :
    let B : GBlock numSyms k P := gBlockOp (.jump i x)
    GReach B.toGNPWA g (GConfig.mk B.entry u alpha) (GConfig.mk B.exitT (gUpdateHead u i w) alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl
    (And.intro (by dsimp only; rw [gUpdateHead_self]; exact hlk)
      (And.intro (fun h hh => gUpdateHead_other u hh w) rfl))))))

/-- Single-test `GBlock`: exits at `exitT` if `tst` holds and at `exitF` otherwise. -/
def gBlockTest {numSyms k P : Nat} (tst : GPebTest numSyms k P) : GBlock numSyms k P :=
  GBlock.mk 3 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide))
    [GPebInstr.mk (Fin.mk 0 (by decide)) (.posTest tst) (Fin.mk 1 (by decide)),
     GPebInstr.mk (Fin.mk 0 (by decide)) (.negTest tst) (Fin.mk 2 (by decide))]

/-- `gBlockTest tst` is deterministically well-formed above any `base`. -/
theorem gBlockTest_detWF {numSyms k P : Nat} (tst : GPebTest numSyms k P) (base : Nat) :
    (gBlockTest tst).DetWF base := by
  refine And.intro (And.intro (fun h => by cases h) (And.intro ?_ (And.intro ?_ ?_))) ?_
  . intro ins hm; cases hm with
    | head => intro h; cases h
    | tail _ hm2 => cases hm2 with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with
    | head => intro h; cases h
    | tail _ hm2 => cases hm2 with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with
    | head => trivial
    | tail _ hm2 => cases hm2 with | head => trivial | tail _ h => cases h
  . intro i1 i2 h1 h2 _ hne
    cases h1 with
    | head => cases h2 with
      | head => exact absurd rfl hne
      | tail _ hm2 => cases hm2 with | head => exact rfl | tail _ h => cases h
    | tail _ hm1 => cases hm1 with
      | head => cases h2 with
        | head => exact rfl
        | tail _ hm2 => cases hm2 with | head => exact absurd rfl hne | tail _ h => cases h
      | tail _ h => cases h

/-- `gBlockTest tst` uses no jumps. -/
theorem gBlockTest_noJumps {numSyms k P : Nat} (tst : GPebTest numSyms k P) :
    (gBlockTest tst).NoJumps := fun _ hm => by
  cases hm with
  | head => trivial
  | tail _ hm2 => cases hm2 with | head => trivial | tail _ h => cases h

/-- Execution of `gBlockTest` on a satisfied test. -/
theorem gBlockTest_reach_true {numSyms k P : Nat} (tst : GPebTest numSyms k P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (ht : gEvalTest g u alpha tst) :
    GReach (gBlockTest tst).toGNPWA g (GConfig.mk (gBlockTest tst).entry u alpha)
      (GConfig.mk (gBlockTest tst).exitT u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro ht (And.intro rfl rfl))))))

/-- Execution of `gBlockTest` on a falsified test. -/
theorem gBlockTest_reach_false {numSyms k P : Nat} (tst : GPebTest numSyms k P)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hf : Not (gEvalTest g u alpha tst)) :
    GReach (gBlockTest tst).toGNPWA g (GConfig.mk (gBlockTest tst).entry u alpha)
      (GConfig.mk (gBlockTest tst).exitF u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.tail _ (List.Mem.head _))
    (And.intro rfl (And.intro rfl (And.intro hf (And.intro rfl rfl))))))

/-- Boolean negation combinator on `GBlock`: swap `exitT` and `exitF`. -/
def gBlockNeg {numSyms k P : Nat} (B : GBlock numSyms k P) : GBlock numSyms k P :=
  GBlock.mk B.numStates B.entry B.exitF B.exitT B.instrs

/-- `gBlockNeg` preserves `DetWF`. -/
theorem gBlockNeg_detWF {numSyms k P : Nat} {B : GBlock numSyms k P} {base : Nat}
    (h : B.DetWF base) : (gBlockNeg B).DetWF base :=
  And.intro (And.intro (fun he => h.1.1 he.symm)
    (And.intro h.1.2.2.1 (And.intro h.1.2.1 h.1.2.2.2))) h.2

/-- `gBlockNeg` preserves `NoJumps`. -/
theorem gBlockNeg_noJumps {numSyms k P : Nat} {B : GBlock numSyms k P}
    (h : B.NoJumps) : (gBlockNeg B).NoJumps := h

/-- Lift any `GReach` run from `B` into `gBlockNeg B`. -/
theorem gBlockNeg_reach {numSyms k P : Nat} {B : GBlock numSyms k P} (g : LabeledGraph numSyms)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Fin g.numNodes} {a1 a2 : GPebStack g P}
    (hr : GReach B.toGNPWA g (GConfig.mk q1 u1 a1) (GConfig.mk q2 u2 a2)) :
    GReach (gBlockNeg B).toGNPWA g (GConfig.mk q1 u1 a1) (GConfig.mk q2 u2 a2) :=
  gReach_of_embed (B1 := B) (B2 := gBlockNeg B) id (fun ins hm => by
    show Membership.mem B.instrs (gMapInstrState id ins)
    cases ins; exact hm) g hr

/-- Conditional branching combinator on `GBlock`: run `B0`, then `B1` on `exitT` or `B2` on `exitF`. -/
def gBlockBranch {numSyms k P : Nat} (B0 B1 B2 : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 3 (fin3Vec B0 B1 B2) branchWires

/-- `gBlockBranch` preserves `DetWF`. -/
theorem gBlockBranch_detWF {numSyms k P : Nat} {B0 B1 B2 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) (h2 : B2.DetWF base) :
    (gBlockBranch B0 B1 B2).DetWF base :=
  gWireBlocks_detWF (fun r => by
    cases r with | mk v hv =>
      cases v with
      | zero => exact h0
      | succ v' => cases v' with | zero => exact h1 | succ v'' =>
          cases v'' with | zero => exact h2 | succ _ => omega) (by decide)

/-- `gBlockBranch` preserves `NoJumps`. -/
theorem gBlockBranch_noJumps {numSyms k P : Nat} {B0 B1 B2 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) (h2 : B2.NoJumps) :
    (gBlockBranch B0 B1 B2).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with
      | zero => exact h0
      | succ v' => cases v' with | zero => exact h1 | succ v'' =>
          cases v'' with | zero => exact h2 | succ _ => omega)

/-- Forward execution of `gBlockBranch` along the `true` branch of `B0`. -/
theorem gBlockBranch_reach_true {numSyms k P : Nat} {B0 B1 B2 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes}
    {a0 a1 a2 : GPebStack g P} {res : Bool}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1))
    (hr1 : GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1)
      (GConfig.mk (if res then B1.exitT else B1.exitF) u2 a2)) :
    GReach (gBlockBranch B0 B1 B2).toGNPWA g (GConfig.mk (gBlockBranch B0 B1 B2).entry u0 a0)
      (GConfig.mk (if res then (gBlockBranch B0 B1 B2).exitT
        else (gBlockBranch B0 B1 B2).exitF) u2 a2) := by
  let Bs := fin3Vec B0 B1 B2
  have hs0 := gWireBlocks_wireStep Bs branchWires .entryNode
    (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0
  have h0' := gWireBlocks_embed Bs branchWires (Fin.mk 0 (by decide)) g hr0
  have hs01 := gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 0 (by decide)) true)
    (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1
  have h1' := gWireBlocks_embed Bs branchWires (Fin.mk 1 (by decide)) g hr1
  cases res with
  | true =>
    exact RTC.step hs0 (RTC.trans h0' (RTC.step hs01 (RTC.step_right h1'
      (gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 1 (by decide)) true)
        (.outExit true) (by decide) g u2 a2))))
  | false =>
    exact RTC.step hs0 (RTC.trans h0' (RTC.step hs01 (RTC.step_right h1'
      (gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 1 (by decide)) false)
        (.outExit false) (by decide) g u2 a2))))

/-- Forward execution of `gBlockBranch` along the `false` branch of `B0`. -/
theorem gBlockBranch_reach_false {numSyms k P : Nat} {B0 B1 B2 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes}
    {a0 a1 a2 : GPebStack g P} {res : Bool}
    (hr0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1))
    (hr2 : GReach B2.toGNPWA g (GConfig.mk B2.entry u1 a1)
      (GConfig.mk (if res then B2.exitT else B2.exitF) u2 a2)) :
    GReach (gBlockBranch B0 B1 B2).toGNPWA g (GConfig.mk (gBlockBranch B0 B1 B2).entry u0 a0)
      (GConfig.mk (if res then (gBlockBranch B0 B1 B2).exitT
        else (gBlockBranch B0 B1 B2).exitF) u2 a2) := by
  let Bs := fin3Vec B0 B1 B2
  have hs0 := gWireBlocks_wireStep Bs branchWires .entryNode
    (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0
  have h0' := gWireBlocks_embed Bs branchWires (Fin.mk 0 (by decide)) g hr0
  have hs02 := gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 0 (by decide)) false)
    (.subEntry (Fin.mk 2 (by decide))) (by decide) g u1 a1
  have h2' := gWireBlocks_embed Bs branchWires (Fin.mk 2 (by decide)) g hr2
  cases res with
  | true =>
    exact RTC.step hs0 (RTC.trans h0' (RTC.step hs02 (RTC.step_right h2'
      (gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 2 (by decide)) true)
        (.outExit true) (by decide) g u2 a2))))
  | false =>
    exact RTC.step hs0 (RTC.trans h0' (RTC.step hs02 (RTC.step_right h2'
      (gWireBlocks_wireStep Bs branchWires (.subExit (Fin.mk 2 (by decide)) false)
        (.outExit false) (by decide) g u2 a2))))

/-- Short-circuit conjunction / sequential composition on `exitT`. -/
abbrev gBlockAnd {numSyms k P : Nat} (B1 B2 : GBlock numSyms k P) : GBlock numSyms k P :=
  gBlockBranch B1 B2 (gBlockConst false)

/-- Short-circuit disjunction. -/
abbrev gBlockOr {numSyms k P : Nat} (B1 B2 : GBlock numSyms k P) : GBlock numSyms k P :=
  gBlockBranch B1 (gBlockConst true) B2

/-- `gBlockAnd` preserves `DetWF`. -/
theorem gBlockAnd_detWF {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P} {base : Nat}
    (h1 : B1.DetWF base) (h2 : B2.DetWF base) : (gBlockAnd B1 B2).DetWF base :=
  gBlockBranch_detWF h1 h2 (gBlockConst_detWF false base)

/-- `gBlockAnd` preserves `NoJumps`. -/
theorem gBlockAnd_noJumps {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P}
    (h1 : B1.NoJumps) (h2 : B2.NoJumps) : (gBlockAnd B1 B2).NoJumps :=
  gBlockBranch_noJumps h1 h2 (gBlockConst_noJumps false)

/-- `gBlockOr` preserves `DetWF`. -/
theorem gBlockOr_detWF {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P} {base : Nat}
    (h1 : B1.DetWF base) (h2 : B2.DetWF base) : (gBlockOr B1 B2).DetWF base :=
  gBlockBranch_detWF h1 (gBlockConst_detWF true base) h2

/-- `gBlockOr` preserves `NoJumps`. -/
theorem gBlockOr_noJumps {numSyms k P : Nat} {B1 B2 : GBlock numSyms k P}
    (h1 : B1.NoJumps) (h2 : B2.NoJumps) : (gBlockOr B1 B2).NoJumps :=
  gBlockBranch_noJumps h1 (gBlockConst_noJumps true) h2

/-- Two-exit loop combinator on `GBlock`: run `Btest`; on `T` exit `T`; on `F` run `Bstep`. -/
def gBlockLoop2 {numSyms k P : Nat} (Btest Bstep : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 2 (fin2Vec Btest Bstep) loop2Wires

/-- `gBlockLoop2` preserves `DetWF`. -/
theorem gBlockLoop2_detWF {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) : (gBlockLoop2 B0 B1).DetWF base :=
  gWireBlocks_detWF (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)
    (by decide)

/-- `gBlockLoop2` preserves `NoJumps`. -/
theorem gBlockLoop2_noJumps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) : (gBlockLoop2 B0 B1).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Step rules for `gBlockLoop2`: exit `T`, loop iteration, or exit `F`. -/
theorem gBlockLoop2_steps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes} {a0 a1 a2 : GPebStack g P} :
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach (gBlockLoop2 B0 B1).toGNPWA g (GConfig.mk (gBlockLoop2 B0 B1).entry u0 a0)
        (GConfig.mk (gBlockLoop2 B0 B1).exitT u1 a1)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) ->
      GReach (gBlockLoop2 B0 B1).toGNPWA g (GConfig.mk (gBlockLoop2 B0 B1).entry u0 a0)
        (GConfig.mk (gBlockLoop2 B0 B1).entry u2 a2)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitF u2 a2) ->
      GReach (gBlockLoop2 B0 B1).toGNPWA g (GConfig.mk (gBlockLoop2 B0 B1).entry u0 a0)
        (GConfig.mk (gBlockLoop2 B0 B1).exitF u2 a2)) := by
  let Bs := fin2Vec B0 B1
  refine And.intro (fun hr0 => ?_) (And.intro (fun hr0 hr1 => ?_) (fun hr0 hr1 => ?_))
  . exact RTC.step (gWireBlocks_wireStep Bs loop2Wires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.step_right (gWireBlocks_embed Bs loop2Wires (Fin.mk 0 (by decide)) g hr0)
        (gWireBlocks_wireStep Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) true)
          (.outExit true) (by decide) g u1 a1))
  . exact RTC.step (gWireBlocks_wireStep Bs loop2Wires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs loop2Wires (Fin.mk 0 (by decide)) g hr0)
        (RTC.step (gWireBlocks_wireStep Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.step_right (gWireBlocks_embed Bs loop2Wires (Fin.mk 1 (by decide)) g hr1)
            (gWireBlocks_wireStep Bs loop2Wires (.subExit (Fin.mk 1 (by decide)) true)
              .entryNode (by decide) g u2 a2))))
  . exact RTC.step (gWireBlocks_wireStep Bs loop2Wires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs loop2Wires (Fin.mk 0 (by decide)) g hr0)
        (RTC.step (gWireBlocks_wireStep Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.step_right (gWireBlocks_embed Bs loop2Wires (Fin.mk 1 (by decide)) g hr1)
            (gWireBlocks_wireStep Bs loop2Wires (.subExit (Fin.mk 1 (by decide)) false)
              (.outExit false) (by decide) g u2 a2))))

/-- Two-mode descend/ascend loop combinator on `GBlock` for Sipser tree traversal. -/
def gBlockSipserLoop {numSyms k P : Nat}
    (BcheckU BfirstChild BcheckV BrightSib : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 4 (fin4Vec BcheckU BfirstChild BcheckV BrightSib) sipserWires

/-- Ascend-mode control state inside `gBlockSipserLoop`. -/
def gBlockSipserLoop_ascendState {numSyms k P : Nat}
    (B0 B1 B2 B3 : GBlock numSyms k P) : Fin (gBlockSipserLoop B0 B1 B2 B3).numStates :=
  gWireDstState (fin4Vec B0 B1 B2 B3) (.subEntry (Fin.mk 2 (by decide)))

/-- `gBlockSipserLoop` preserves `DetWF`. -/
theorem gBlockSipserLoop_detWF {numSyms k P : Nat} {B0 B1 B2 B3 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) (h2 : B2.DetWF base) (h3 : B3.DetWF base) :
    (gBlockSipserLoop B0 B1 B2 B3).DetWF base :=
  gWireBlocks_detWF (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v1 =>
        cases v1 with | zero => exact h1 | succ v2 =>
          cases v2 with | zero => exact h2 | succ v3 =>
            cases v3 with | zero => exact h3 | succ _ => omega) (by decide)

/-- `gBlockSipserLoop` preserves `NoJumps`. -/
theorem gBlockSipserLoop_noJumps {numSyms k P : Nat} {B0 B1 B2 B3 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) (h2 : B2.NoJumps) (h3 : B3.NoJumps) :
    (gBlockSipserLoop B0 B1 B2 B3).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v1 =>
        cases v1 with | zero => exact h1 | succ v2 =>
          cases v2 with | zero => exact h2 | succ v3 =>
            cases v3 with | zero => exact h3 | succ _ => omega)

/-- Descend-mode transition rules for `gBlockSipserLoop`. -/
theorem gBlockSipserLoop_descend_steps {numSyms k P : Nat} {B0 B1 B2 B3 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes} {a0 a1 a2 : GPebStack g P} :
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).entry u0 a0)
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).exitT u1 a1)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).entry u0 a0)
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).entry u2 a2)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitF u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitF u2 a2) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).entry u0 a0)
        (GConfig.mk (gBlockSipserLoop_ascendState B0 B1 B2 B3) u2 a2)) := by
  let Bs := fin4Vec B0 B1 B2 B3
  refine And.intro (fun hr0 => ?_) (And.intro (fun hr0 hr1 => ?_) (fun hr0 hr1 => ?_))
  . exact RTC.step (gWireBlocks_wireStep Bs sipserWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 0 (by decide)) g hr0)
        (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 0 (by decide)) true)
          (.outExit true) (by decide) g u1 a1))
  . exact RTC.step (gWireBlocks_wireStep Bs sipserWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs sipserWires (Fin.mk 0 (by decide)) g hr0)
        (RTC.step (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 1 (by decide)) g hr1)
            (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 1 (by decide)) true)
              .entryNode (by decide) g u2 a2))))
  . exact RTC.step (gWireBlocks_wireStep Bs sipserWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs sipserWires (Fin.mk 0 (by decide)) g hr0)
        (RTC.step (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 1 (by decide)) g hr1)
            (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 1 (by decide)) false)
              (.subEntry (Fin.mk 2 (by decide))) (by decide) g u2 a2))))

/-- Ascend-mode transition rules for `gBlockSipserLoop`. -/
theorem gBlockSipserLoop_ascend_steps {numSyms k P : Nat} {B0 B1 B2 B3 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes} {a0 a1 a2 : GPebStack g P} :
    (GReach B2.toGNPWA g (GConfig.mk B2.entry u0 a0) (GConfig.mk B2.exitT u1 a1) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop_ascendState B0 B1 B2 B3) u0 a0)
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).exitF u1 a1)) /\
    (GReach B2.toGNPWA g (GConfig.mk B2.entry u0 a0) (GConfig.mk B2.exitF u1 a1) ->
      GReach B3.toGNPWA g (GConfig.mk B3.entry u1 a1) (GConfig.mk B3.exitT u2 a2) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop_ascendState B0 B1 B2 B3) u0 a0)
        (GConfig.mk (gBlockSipserLoop B0 B1 B2 B3).entry u2 a2)) /\
    (GReach B2.toGNPWA g (GConfig.mk B2.entry u0 a0) (GConfig.mk B2.exitF u1 a1) ->
      GReach B3.toGNPWA g (GConfig.mk B3.entry u1 a1) (GConfig.mk B3.exitF u2 a2) ->
      GReach (gBlockSipserLoop B0 B1 B2 B3).toGNPWA g
        (GConfig.mk (gBlockSipserLoop_ascendState B0 B1 B2 B3) u0 a0)
        (GConfig.mk (gBlockSipserLoop_ascendState B0 B1 B2 B3) u2 a2)) := by
  let Bs := fin4Vec B0 B1 B2 B3
  refine And.intro (fun hr2 => ?_) (And.intro (fun hr2 hr3 => ?_) (fun hr2 hr3 => ?_))
  . exact RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 2 (by decide)) g hr2)
      (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 2 (by decide)) true)
        (.outExit false) (by decide) g u1 a1)
  . exact RTC.trans (gWireBlocks_embed Bs sipserWires (Fin.mk 2 (by decide)) g hr2)
      (RTC.step (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 2 (by decide)) false)
        (.subEntry (Fin.mk 3 (by decide))) (by decide) g u1 a1)
        (RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 3 (by decide)) g hr3)
          (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 3 (by decide)) true)
            .entryNode (by decide) g u2 a2)))
  . exact RTC.trans (gWireBlocks_embed Bs sipserWires (Fin.mk 2 (by decide)) g hr2)
      (RTC.step (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 2 (by decide)) false)
        (.subEntry (Fin.mk 3 (by decide))) (by decide) g u1 a1)
        (RTC.step_right (gWireBlocks_embed Bs sipserWires (Fin.mk 3 (by decide)) g hr3)
          (gWireBlocks_wireStep Bs sipserWires (.subExit (Fin.mk 3 (by decide)) false)
            (.subEntry (Fin.mk 2 (by decide))) (by decide) g u2 a2)))

/-- Sequentially compose `f start`, ..., `f (start + rem - 1)` using `gBlockAnd`. -/
def gBlockSeqRange {numSyms k P : Nat}
    (m : Nat) (f : (i : Nat) -> i < m -> GBlock numSyms k P) :
    (start rem : Nat) -> start + rem <= m -> GBlock numSyms k P
  | _, 0, _ => gBlockConst true
  | start, rem + 1, h =>
    gBlockAnd (f start (by omega)) (gBlockSeqRange m f (start + 1) rem (by omega))

/-- `gBlockSeqRange` preserves `DetWF`. -/
theorem gBlockSeqRange_detWF {numSyms k P : Nat}
    (m : Nat) (f : (i : Nat) -> i < m -> GBlock numSyms k P) (base : Nat)
    (hf : forall i (hi : i < m), (f i hi).DetWF base) :
    forall (start rem : Nat) (h : start + rem <= m), (gBlockSeqRange m f start rem h).DetWF base
  | _, 0, _ => gBlockConst_detWF true base
  | start, rem + 1, h =>
    gBlockAnd_detWF (hf start (by omega)) (gBlockSeqRange_detWF m f base hf (start + 1) rem (by omega))

/-- `gBlockSeqRange` preserves `NoJumps`. -/
theorem gBlockSeqRange_noJumps {numSyms k P : Nat}
    (m : Nat) (f : (i : Nat) -> i < m -> GBlock numSyms k P)
    (hf : forall i (hi : i < m), (f i hi).NoJumps) :
    forall (start rem : Nat) (h : start + rem <= m), (gBlockSeqRange m f start rem h).NoJumps
  | _, 0, _ => gBlockConst_noJumps true
  | start, rem + 1, h =>
    gBlockAnd_noJumps (hf start (by omega)) (gBlockSeqRange_noJumps m f hf (start + 1) rem (by omega))

/-- Execution of `gBlockSeqRange` when every step `i` exits `T` transforming `st i -> st (i + 1)`. -/
theorem gBlockSeqRange_reach_allT {numSyms k P : Nat}
    (m : Nat) (f : (i : Nat) -> i < m -> GBlock numSyms k P) (g : LabeledGraph numSyms)
    (st : Nat -> Prod (Fin k -> Fin g.numNodes) (GPebStack g P))
    (hstep : forall (i : Nat) (hi : i < m),
      GReach (f i hi).toGNPWA g (GConfig.mk (f i hi).entry (st i).1 (st i).2)
        (GConfig.mk (f i hi).exitT (st (i + 1)).1 (st (i + 1)).2)) :
    forall (start rem : Nat) (h : start + rem <= m),
      GReach (gBlockSeqRange m f start rem h).toGNPWA g
        (GConfig.mk (gBlockSeqRange m f start rem h).entry (st start).1 (st start).2)
        (GConfig.mk (gBlockSeqRange m f start rem h).exitT (st (start + rem)).1 (st (start + rem)).2)
  | start, 0, _ => by simp only [Nat.add_zero]; exact RTC.refl _
  | start, rem + 1, h => by
    dsimp only [gBlockSeqRange]
    have h2 := gBlockSeqRange_reach_allT m f g st hstep (start + 1) rem (by omega)
    have hst1 : (st (start + 1 + rem)).1 = (st (start + (rem + 1))).1 :=
      congrArg (fun n => (st n).1) (by omega)
    have hst2 : (st (start + 1 + rem)).2 = (st (start + (rem + 1))).2 :=
      congrArg (fun n => (st n).2) (by omega)
    rw [hst1, hst2] at h2
    exact gBlockBranch_reach_true (res := true) g (hstep start (by omega)) h2

/-- Execution of `gBlockSeqRange` when some step `idx` fails (`exitF`), preserving stack `alpha`
and allowing arbitrary head transitions at each step. -/
theorem gBlockSeqRange_reach_someF {numSyms k P : Nat}
    (m : Nat) (f : (i : Nat) -> i < m -> GBlock numSyms k P) (g : LabeledGraph numSyms)
    (alpha : GPebStack g P) (idx : Nat) (hidx : idx < m)
    (hpass : forall (i : Nat) (hi : i < m), i < idx -> forall u,
      Exists fun u' => GReach (f i hi).toGNPWA g
        (GConfig.mk (f i hi).entry u alpha) (GConfig.mk (f i hi).exitT u' alpha))
    (hfail : forall u, Exists fun u' => GReach (f idx hidx).toGNPWA g
      (GConfig.mk (f idx hidx).entry u alpha) (GConfig.mk (f idx hidx).exitF u' alpha)) :
    forall (start rem : Nat) (h : start + rem <= m),
      start <= idx -> idx < start + rem -> forall u0,
      Exists fun uOut =>
        GReach (gBlockSeqRange m f start rem h).toGNPWA g
          (GConfig.mk (gBlockSeqRange m f start rem h).entry u0 alpha)
          (GConfig.mk (gBlockSeqRange m f start rem h).exitF uOut alpha)
  | start, 0, _, hle, hlt, _ => absurd hlt (by omega)
  | start, rem + 1, h, hle, hlt, u0 => by
    dsimp only [gBlockSeqRange]
    by_cases hEq : start = idx
    . subst hEq
      cases hfail u0 with | intro uOut huOut =>
        exact Exists.intro uOut (gBlockBranch_reach_false (res := false) g huOut (RTC.refl _))
    . cases hpass start (by omega) (by omega) u0 with | intro u1 hu1 =>
      cases gBlockSeqRange_reach_someF m f g alpha idx hidx hpass hfail
          (start + 1) rem (by omega) (by omega) (by omega) u1 with | intro uOut huOut =>
        exact Exists.intro uOut (gBlockBranch_reach_true (res := false) g hu1 huOut)

/-- Find the first index `i` in `[start, start + rem)` where `tst i` exits `T` and run `onHit i`,
else `onNone`. -/
def gBlockFindRange {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P) :
    (start rem : Nat) -> start + rem <= m -> GBlock numSyms k P
  | _, 0, _ => onNone
  | start, rem + 1, h =>
    gBlockBranch (tst start (by omega)) (onHit start (by omega))
      (gBlockFindRange m tst onHit onNone (start + 1) rem (by omega))

/-- `gBlockFindRange` preserves `DetWF`. -/
theorem gBlockFindRange_detWF {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (base : Nat)
    (htst : forall i (hi : i < m), (tst i hi).DetWF base)
    (hhit : forall i (hi : i < m), (onHit i hi).DetWF base) (hnone : onNone.DetWF base) :
    forall (start rem : Nat) (h : start + rem <= m),
      (gBlockFindRange m tst onHit onNone start rem h).DetWF base
  | _, 0, _ => hnone
  | start, rem + 1, h =>
    gBlockBranch_detWF (htst start (by omega)) (hhit start (by omega))
      (gBlockFindRange_detWF m tst onHit onNone base htst hhit hnone (start + 1) rem (by omega))

/-- `gBlockFindRange` preserves `NoJumps`. -/
theorem gBlockFindRange_noJumps {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (htst : forall i (hi : i < m), (tst i hi).NoJumps)
    (hhit : forall i (hi : i < m), (onHit i hi).NoJumps) (hnone : onNone.NoJumps) :
    forall (start rem : Nat) (h : start + rem <= m),
      (gBlockFindRange m tst onHit onNone start rem h).NoJumps
  | _, 0, _ => hnone
  | start, rem + 1, h =>
    gBlockBranch_noJumps (htst start (by omega)) (hhit start (by omega))
      (gBlockFindRange_noJumps m tst onHit onNone htst hhit hnone (start + 1) rem (by omega))

/-- Execution of `gBlockFindRange` when a first index `idx` hits (preserving `u` across tests). -/
theorem gBlockFindRange_reach_hit {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (g : LabeledGraph numSyms) (u u' : Fin k -> Fin g.numNodes) (alpha alpha' : GPebStack g P)
    (res : Bool) (idx : Nat) (hidx : idx < m)
    (hmiss : forall (i : Nat) (hi : i < m), i < idx ->
      GReach (tst i hi).toGNPWA g (GConfig.mk (tst i hi).entry u alpha)
        (GConfig.mk (tst i hi).exitF u alpha))
    (hhit : GReach (tst idx hidx).toGNPWA g (GConfig.mk (tst idx hidx).entry u alpha)
      (GConfig.mk (tst idx hidx).exitT u alpha))
    (hrun : GReach (onHit idx hidx).toGNPWA g (GConfig.mk (onHit idx hidx).entry u alpha)
      (GConfig.mk (if res then (onHit idx hidx).exitT else (onHit idx hidx).exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m),
      start <= idx -> idx < start + rem ->
      GReach (gBlockFindRange m tst onHit onNone start rem h).toGNPWA g
        (GConfig.mk (gBlockFindRange m tst onHit onNone start rem h).entry u alpha)
        (GConfig.mk (if res then (gBlockFindRange m tst onHit onNone start rem h).exitT
          else (gBlockFindRange m tst onHit onNone start rem h).exitF) u' alpha')
  | start, 0, _, hle, hlt => absurd hlt (by omega)
  | start, rem + 1, h, hle, hlt => by
    dsimp only [gBlockFindRange]
    by_cases hEq : start = idx
    . subst hEq; exact gBlockBranch_reach_true (res := res) g hhit hrun
    . exact gBlockBranch_reach_false (res := res) g (hmiss start (by omega) (by omega))
        (gBlockFindRange_reach_hit m tst onHit onNone g u u' alpha alpha' res idx hidx
          hmiss hhit hrun (start + 1) rem (by omega) (by omega) (by omega))

/-- Execution of `gBlockFindRange` when all indices miss (preserving `u` across tests). -/
theorem gBlockFindRange_reach_none {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (g : LabeledGraph numSyms) (u u' : Fin k -> Fin g.numNodes) (alpha alpha' : GPebStack g P)
    (res : Bool)
    (hmiss : forall (i : Nat) (hi : i < m),
      GReach (tst i hi).toGNPWA g (GConfig.mk (tst i hi).entry u alpha)
        (GConfig.mk (tst i hi).exitF u alpha))
    (hnone : GReach onNone.toGNPWA g (GConfig.mk onNone.entry u alpha)
      (GConfig.mk (if res then onNone.exitT else onNone.exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m),
      GReach (gBlockFindRange m tst onHit onNone start rem h).toGNPWA g
        (GConfig.mk (gBlockFindRange m tst onHit onNone start rem h).entry u alpha)
        (GConfig.mk (if res then (gBlockFindRange m tst onHit onNone start rem h).exitT
          else (gBlockFindRange m tst onHit onNone start rem h).exitF) u' alpha')
  | _, 0, _ => hnone
  | start, rem + 1, h =>
    gBlockBranch_reach_false (res := res) g (hmiss start (by omega))
      (gBlockFindRange_reach_none m tst onHit onNone g u u' alpha alpha' res hmiss hnone
        (start + 1) rem (by omega))

/-- Execution of `gBlockFindRange` when a first index `idx` hits with arbitrary intermediate heads. -/
theorem gBlockFindRange_reach_hit_anyHead {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (g : LabeledGraph numSyms) (u' : Fin k -> Fin g.numNodes) (alpha alpha' : GPebStack g P)
    (res : Bool) (idx : Nat) (hidx : idx < m)
    (hmiss : forall (i : Nat) (hi : i < m), i < idx -> forall u,
      Exists fun uNext => GReach (tst i hi).toGNPWA g
        (GConfig.mk (tst i hi).entry u alpha) (GConfig.mk (tst i hi).exitF uNext alpha))
    (hhit : forall u, Exists fun u1 =>
      GReach (tst idx hidx).toGNPWA g (GConfig.mk (tst idx hidx).entry u alpha)
        (GConfig.mk (tst idx hidx).exitT u1 alpha) /\
      GReach (onHit idx hidx).toGNPWA g (GConfig.mk (onHit idx hidx).entry u1 alpha)
        (GConfig.mk (if res then (onHit idx hidx).exitT else (onHit idx hidx).exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m),
      start <= idx -> idx < start + rem -> forall u0,
      GReach (gBlockFindRange m tst onHit onNone start rem h).toGNPWA g
        (GConfig.mk (gBlockFindRange m tst onHit onNone start rem h).entry u0 alpha)
        (GConfig.mk (if res then (gBlockFindRange m tst onHit onNone start rem h).exitT
          else (gBlockFindRange m tst onHit onNone start rem h).exitF) u' alpha')
  | start, 0, _, hle, hlt, _ => absurd hlt (by omega)
  | start, rem + 1, h, hle, hlt, u0 => by
    dsimp only [gBlockFindRange]
    by_cases hEq : start = idx
    . subst hEq
      cases hhit u0 with | intro u1 hu1 =>
        exact gBlockBranch_reach_true (res := res) g hu1.1 hu1.2
    . cases hmiss start (by omega) (by omega) u0 with | intro uNext huNext =>
        exact gBlockBranch_reach_false (res := res) g huNext
          (gBlockFindRange_reach_hit_anyHead m tst onHit onNone g u' alpha alpha' res idx hidx
            hmiss hhit (start + 1) rem (by omega) (by omega) (by omega) uNext)

/-- Execution of `gBlockFindRange` when all indices miss with arbitrary intermediate heads. -/
theorem gBlockFindRange_reach_none_anyHead {numSyms k P : Nat}
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> GBlock numSyms k P) (onNone : GBlock numSyms k P)
    (g : LabeledGraph numSyms) (u' : Fin k -> Fin g.numNodes) (alpha alpha' : GPebStack g P)
    (res : Bool)
    (hmiss : forall (i : Nat) (hi : i < m), forall u,
      Exists fun uNext => GReach (tst i hi).toGNPWA g
        (GConfig.mk (tst i hi).entry u alpha) (GConfig.mk (tst i hi).exitF uNext alpha))
    (hnone : forall u, GReach onNone.toGNPWA g (GConfig.mk onNone.entry u alpha)
      (GConfig.mk (if res then onNone.exitT else onNone.exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m), forall u0,
      GReach (gBlockFindRange m tst onHit onNone start rem h).toGNPWA g
        (GConfig.mk (gBlockFindRange m tst onHit onNone start rem h).entry u0 alpha)
        (GConfig.mk (if res then (gBlockFindRange m tst onHit onNone start rem h).exitT
          else (gBlockFindRange m tst onHit onNone start rem h).exitF) u' alpha')
  | _, 0, _, u0 => hnone u0
  | start, rem + 1, h, u0 => by
    dsimp only [gBlockFindRange]
    cases hmiss start (by omega) u0 with | intro uNext huNext =>
      exact gBlockBranch_reach_false (res := res) g huNext
        (gBlockFindRange_reach_none_anyHead m tst onHit onNone g u' alpha alpha' res hmiss hnone
          (start + 1) rem (by omega) uNext)

/-! ### Nondeterministic `GBlock` Combinators (for `FO+posTC^k`) -/

/-- Wiring table for `gBlockSeqTOnly` (`exitF` exits are unwired dead ends). -/
def gSeqTOnlyWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Sequential composition on `exitT` only (`exitF` halts without accepting). -/
def gBlockSeqTOnly {numSyms k P : Nat} (B0 B1 : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 2 (fin2Vec B0 B1) gSeqTOnlyWires

/-- `gBlockSeqTOnly` preserves `WF`. -/
theorem gBlockSeqTOnly_wf {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (gBlockSeqTOnly B0 B1).WF base :=
  gWireBlocks_wf (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- `gBlockSeqTOnly` preserves `NoJumps`. -/
theorem gBlockSeqTOnly_noJumps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) : (gBlockSeqTOnly B0 B1).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution of `gBlockSeqTOnly`. -/
theorem gBlockSeqTOnly_fwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes} {a0 a1 a2 : GPebStack g P}
    (h0 : GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1))
    (h1 : GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2)) :
    GReach (gBlockSeqTOnly B0 B1).toGNPWA g (GConfig.mk (gBlockSeqTOnly B0 B1).entry u0 a0)
      (GConfig.mk (gBlockSeqTOnly B0 B1).exitT u2 a2) := by
  let Bs := fin2Vec B0 B1
  exact RTC.step (gWireBlocks_wireStep Bs gSeqTOnlyWires .entryNode
    (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
    (RTC.trans (gWireBlocks_embed Bs gSeqTOnlyWires (Fin.mk 0 (by decide)) g h0)
      (RTC.step (gWireBlocks_wireStep Bs gSeqTOnlyWires (.subExit (Fin.mk 0 (by decide)) true)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
        (RTC.step_right (gWireBlocks_embed Bs gSeqTOnlyWires (Fin.mk 1 (by decide)) g h1)
          (gWireBlocks_wireStep Bs gSeqTOnlyWires (.subExit (Fin.mk 1 (by decide)) true)
            (.outExit true) (by decide) g u2 a2))))

/-- Backward inversion of `gBlockSeqTOnly` on runs reaching `exitT`. -/
theorem gBlockSeqTOnly_bwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {g : LabeledGraph numSyms}
    {u0 u2 : Fin k -> Fin g.numNodes} {a0 a2 : GPebStack g P}
    (hr : GReach (gBlockSeqTOnly B0 B1).toGNPWA g
      (GConfig.mk (gBlockSeqTOnly B0 B1).entry u0 a0)
      (GConfig.mk (gBlockSeqTOnly B0 B1).exitT u2 a2)) :
    Exists fun u1 : Fin k -> Fin g.numNodes => Exists fun a1 : GPebStack g P =>
      GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) /\
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases gReachN_of_gReach hr with | intro n hn =>
    cases gWireBlocks_from_src_exitT_inv hwf (s := .entryNode) hn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [gSeqTOnlyWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
          cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b0 hb0 =>
            cases hb0 with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
              cases ha1 with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1
                | inr hr1 => cases hr1 with
                  | inl he1 =>
                    have hb0t : b0 = true := by cases he1.1; rfl
                    have hd1Eq : d1 = .subEntry (Fin.mk 1 (by decide)) := he1.2
                    subst hb0t; rw [hd1Eq] at hd1
                    cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 1 (by decide)) hd1.2 with
                    | intro b1 hb1 =>
                      cases hb1 with | intro uMid huMid => cases huMid with | intro aMid haMid =>
                        cases haMid with | intro n3 hn3 => cases hn3.2.2 with | intro d2 hd2 =>
                          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd2
                          cases hd2.1 with
                          | inl hc => cases hc.1
                          | inr hr2 => cases hr2 with
                            | inl hc => cases hc.1
                            | inr he2 =>
                              have hb1t : b1 = true := by cases he2.1; rfl
                              have hd2Eq : d2 = .outExit true := he2.2
                              subst hb1t; rw [hd2Eq] at hd2
                              have hEq := gReachN_from_noOutgoing_eq (gWireBlocks_wf hwf).2.1 hd2.2
                              rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq]
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 hn3.2.1))
                  | inr hc => cases hc.1
        | inr hr0 => cases hr0 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for nondeterministic disjunction `gBlockNDetOr`. -/
def gNDetOrWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk .entryNode (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Nondeterministic disjunction combinator on `GBlock`. -/
def gBlockNDetOr {numSyms k P : Nat} (B0 B1 : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 2 (fin2Vec B0 B1) gNDetOrWires

/-- `gBlockNDetOr` preserves `WF`. -/
theorem gBlockNDetOr_wf {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (gBlockNDetOr B0 B1).WF base :=
  gWireBlocks_wf (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- `gBlockNDetOr` preserves `NoJumps`. -/
theorem gBlockNDetOr_noJumps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) : (gBlockNDetOr B0 B1).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution of `gBlockNDetOr` via either branch. -/
theorem gBlockNDetOr_fwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 : Fin k -> Fin g.numNodes} {a0 a1 : GPebStack g P} :
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach (gBlockNDetOr B0 B1).toGNPWA g (GConfig.mk (gBlockNDetOr B0 B1).entry u0 a0)
        (GConfig.mk (gBlockNDetOr B0 B1).exitT u1 a1)) /\
    (GReach B1.toGNPWA g (GConfig.mk B1.entry u0 a0) (GConfig.mk B1.exitT u1 a1) ->
      GReach (gBlockNDetOr B0 B1).toGNPWA g (GConfig.mk (gBlockNDetOr B0 B1).entry u0 a0)
        (GConfig.mk (gBlockNDetOr B0 B1).exitT u1 a1)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h0
    exact RTC.step (gWireBlocks_wireStep Bs gNDetOrWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.step_right (gWireBlocks_embed Bs gNDetOrWires (Fin.mk 0 (by decide)) g h0)
        (gWireBlocks_wireStep Bs gNDetOrWires (.subExit (Fin.mk 0 (by decide)) true)
          (.outExit true) (by decide) g u1 a1))
  . intro h1
    exact RTC.step (gWireBlocks_wireStep Bs gNDetOrWires .entryNode
      (.subEntry (Fin.mk 1 (by decide))) (by decide) g u0 a0)
      (RTC.step_right (gWireBlocks_embed Bs gNDetOrWires (Fin.mk 1 (by decide)) g h1)
        (gWireBlocks_wireStep Bs gNDetOrWires (.subExit (Fin.mk 1 (by decide)) true)
          (.outExit true) (by decide) g u1 a1))

/-- Backward inversion of `gBlockNDetOr` on runs reaching `exitT`. -/
theorem gBlockNDetOr_bwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {g : LabeledGraph numSyms}
    {u0 u1 : Fin k -> Fin g.numNodes} {a0 a1 : GPebStack g P}
    (hr : GReach (gBlockNDetOr B0 B1).toGNPWA g
      (GConfig.mk (gBlockNDetOr B0 B1).entry u0 a0)
      (GConfig.mk (gBlockNDetOr B0 B1).exitT u1 a1)) :
    GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) \/
    GReach B1.toGNPWA g (GConfig.mk B1.entry u0 a0) (GConfig.mk B1.exitT u1 a1) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases gReachN_of_gReach hr with | intro n hn =>
    cases gWireBlocks_from_src_exitT_inv hwf (s := .entryNode) hn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [gNDetOrWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
          cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b hb =>
            cases hb with | intro uM huM => cases huM with | intro aM haM =>
              cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                  | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                    | inl he1 =>
                      have hbt : b = true := by cases he1.1; rfl
                      have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                      have hEq := gReachN_from_noOutgoing_eq (gWireBlocks_wf hwf).2.1 hd1.2
                      rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq]; exact Or.inl hn2.2.1
                    | inr hc => cases hc.1
        | inr hr0 => cases hr0 with
          | inl he =>
            have hd0Eq : d0 = .subEntry (Fin.mk 1 (by decide)) := he.2; rw [hd0Eq] at hd0
            cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 1 (by decide)) hd0.2 with | intro b hb =>
              cases hb with | intro uM huM => cases huM with | intro aM haM =>
                cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                  cases hd1.1 with
                  | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                    | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                      | inl hc => cases hc.1 | inr he1 =>
                        have hbt : b = true := by cases he1.1; rfl
                        have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                        have hEq := gReachN_from_noOutgoing_eq (gWireBlocks_wf hwf).2.1 hd1.2
                        rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq]; exact Or.inr hn2.2.1
          | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for nondeterministic iteration `gBlockNDetLoop`. -/
def gNDetLoopWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk .entryNode (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Nondeterministic iteration combinator: execute `Bstep` zero or more times, then `Bdone`. -/
def gBlockNDetLoop {numSyms k P : Nat} (Bstep Bdone : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 2 (fin2Vec Bstep Bdone) gNDetLoopWires

/-- `gBlockNDetLoop` preserves `WF`. -/
theorem gBlockNDetLoop_wf {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (gBlockNDetLoop B0 B1).WF base :=
  gWireBlocks_wf (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- `gBlockNDetLoop` preserves `NoJumps`. -/
theorem gBlockNDetLoop_noJumps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) : (gBlockNDetLoop B0 B1).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution rules of `gBlockNDetLoop`. -/
theorem gBlockNDetLoop_fwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 : Fin k -> Fin g.numNodes} {a0 a1 a2 : GPebStack g P} :
    (GReach B1.toGNPWA g (GConfig.mk B1.entry u0 a0) (GConfig.mk B1.exitT u1 a1) ->
      GReach (gBlockNDetLoop B0 B1).toGNPWA g (GConfig.mk (gBlockNDetLoop B0 B1).entry u0 a0)
        (GConfig.mk (gBlockNDetLoop B0 B1).exitT u1 a1)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach (gBlockNDetLoop B0 B1).toGNPWA g (GConfig.mk (gBlockNDetLoop B0 B1).entry u1 a1)
        (GConfig.mk (gBlockNDetLoop B0 B1).exitT u2 a2) ->
      GReach (gBlockNDetLoop B0 B1).toGNPWA g (GConfig.mk (gBlockNDetLoop B0 B1).entry u0 a0)
        (GConfig.mk (gBlockNDetLoop B0 B1).exitT u2 a2)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h1
    exact RTC.step (gWireBlocks_wireStep Bs gNDetLoopWires .entryNode
      (.subEntry (Fin.mk 1 (by decide))) (by decide) g u0 a0)
      (RTC.step_right (gWireBlocks_embed Bs gNDetLoopWires (Fin.mk 1 (by decide)) g h1)
        (gWireBlocks_wireStep Bs gNDetLoopWires (.subExit (Fin.mk 1 (by decide)) true)
          (.outExit true) (by decide) g u1 a1))
  . intro h0 hr
    exact RTC.step (gWireBlocks_wireStep Bs gNDetLoopWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs gNDetLoopWires (Fin.mk 0 (by decide)) g h0)
        (RTC.step (gWireBlocks_wireStep Bs gNDetLoopWires (.subExit (Fin.mk 0 (by decide)) true)
          .entryNode (by decide) g u1 a1) hr))

/-- Backward inversion of `gBlockNDetLoop` on runs reaching `exitT`. -/
theorem gBlockNDetLoop_bwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {g : LabeledGraph numSyms}
    {u0 u2 : Fin k -> Fin g.numNodes} {a0 a2 : GPebStack g P}
    (hr : GReach (gBlockNDetLoop B0 B1).toGNPWA g
      (GConfig.mk (gBlockNDetLoop B0 B1).entry u0 a0)
      (GConfig.mk (gBlockNDetLoop B0 B1).exitT u2 a2)) :
    Exists fun u1 : Fin k -> Fin g.numNodes => Exists fun a1 : GPebStack g P =>
      RTC (fun p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P) =>
        GReach B0.toGNPWA g (GConfig.mk B0.entry p.1 p.2) (GConfig.mk B0.exitT q.1 q.2))
        (Prod.mk u0 a0) (Prod.mk u1 a1) /\
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  suffices forall (bound n : Nat) (u : Fin k -> Fin g.numNodes) (a : GPebStack g P), n <= bound ->
      GReachN (gBlockNDetLoop B0 B1).toGNPWA g n
        (GConfig.mk (gBlockNDetLoop B0 B1).entry u a)
        (GConfig.mk (gBlockNDetLoop B0 B1).exitT u2 a2) ->
      Exists fun u1 : Fin k -> Fin g.numNodes => Exists fun a1 : GPebStack g P =>
        RTC (fun p q : Prod (Fin k -> Fin g.numNodes) (GPebStack g P) =>
          GReach B0.toGNPWA g (GConfig.mk B0.entry p.1 p.2) (GConfig.mk B0.exitT q.1 q.2))
          (Prod.mk u a) (Prod.mk u1 a1) /\
        GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) by
    cases gReachN_of_gReach hr with | intro n hn => exact this n n u0 a0 (Nat.le_refl n) hn
  intro bound; induction bound with
  | zero =>
    intro n u a hle hrn
    cases gWireBlocks_from_src_exitT_inv hwf (s := .entryNode) hrn with | intro n1 hn1 => omega
  | succ b' ih =>
    intro n u a hle hrn
    cases gWireBlocks_from_src_exitT_inv hwf (s := .entryNode) hrn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [gNDetLoopWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
          cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b hb =>
            cases hb with | intro uM huM => cases huM with | intro aM haM =>
              cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                  | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                    | inl he1 =>
                      have hbt : b = true := by cases he1.1; rfl
                      have hd1Eq : d1 = .entryNode := he1.2; subst hbt; rw [hd1Eq] at hd1
                      cases ih n2 uM aM (by omega) hd1.2 with | intro u1 hu1 =>
                        cases hu1 with | intro a1 ha1 =>
                          exact Exists.intro u1 (Exists.intro a1
                            (And.intro (RTC.step (y := Prod.mk uM aM) hn2.2.1 ha1.1) ha1.2))
                    | inr hc => cases hc.1
        | inr hr0 => cases hr0 with
          | inl he =>
            have hd0Eq : d0 = .subEntry (Fin.mk 1 (by decide)) := he.2; rw [hd0Eq] at hd0
            cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 1 (by decide)) hd0.2 with | intro b hb =>
              cases hb with | intro uM huM => cases huM with | intro aM haM =>
                cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                  cases hd1.1 with
                  | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                    | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                      | inl hc => cases hc.1 | inr he1 =>
                        have hbt : b = true := by cases he1.1; rfl
                        have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                        have hEq := gReachN_from_noOutgoing_eq (gWireBlocks_wf hwf).2.1 hd1.2
                        rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq]
                        exact Exists.intro u (Exists.intro a (And.intro (RTC.refl _) hn2.2.1))
          | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for universal scan `gBlockAllScan` (`Bcheck.exitF` is unwired). -/
def gAllScanWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) false) (.outExit true)]

/-- Universal scan combinator on `GBlock`: run `Bcheck`, on `T` run `Badv` (`T` loops, `F` accepts). -/
def gBlockAllScan {numSyms k P : Nat} (Bcheck Badv : GBlock numSyms k P) : GBlock numSyms k P :=
  gWireBlocks 2 (fin2Vec Bcheck Badv) gAllScanWires

/-- `gBlockAllScan` preserves `WF`. -/
theorem gBlockAllScan_wf {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (gBlockAllScan B0 B1).WF base :=
  gWireBlocks_wf (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- `gBlockAllScan` preserves `NoJumps`. -/
theorem gBlockAllScan_noJumps {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (h0 : B0.NoJumps) (h1 : B1.NoJumps) : (gBlockAllScan B0 B1).NoJumps :=
  gWireBlocks_noJumps (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward step rules of `gBlockAllScan`. -/
theorem gBlockAllScan_fwd {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P}
    (g : LabeledGraph numSyms) {u0 u1 u2 u3 : Fin k -> Fin g.numNodes}
    {a0 a1 a2 a3 : GPebStack g P} :
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitF u2 a2) ->
      GReach (gBlockAllScan B0 B1).toGNPWA g (GConfig.mk (gBlockAllScan B0 B1).entry u0 a0)
        (GConfig.mk (gBlockAllScan B0 B1).exitT u2 a2)) /\
    (GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) ->
      GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) ->
      GReach (gBlockAllScan B0 B1).toGNPWA g (GConfig.mk (gBlockAllScan B0 B1).entry u2 a2)
        (GConfig.mk (gBlockAllScan B0 B1).exitT u3 a3) ->
      GReach (gBlockAllScan B0 B1).toGNPWA g (GConfig.mk (gBlockAllScan B0 B1).entry u0 a0)
        (GConfig.mk (gBlockAllScan B0 B1).exitT u3 a3)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h0 h1
    exact RTC.step (gWireBlocks_wireStep Bs gAllScanWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs gAllScanWires (Fin.mk 0 (by decide)) g h0)
        (RTC.step (gWireBlocks_wireStep Bs gAllScanWires (.subExit (Fin.mk 0 (by decide)) true)
            (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.step_right (gWireBlocks_embed Bs gAllScanWires (Fin.mk 1 (by decide)) g h1)
            (gWireBlocks_wireStep Bs gAllScanWires (.subExit (Fin.mk 1 (by decide)) false)
              (.outExit true) (by decide) g u2 a2))))
  . intro h0 h1 hr
    exact RTC.step (gWireBlocks_wireStep Bs gAllScanWires .entryNode
      (.subEntry (Fin.mk 0 (by decide))) (by decide) g u0 a0)
      (RTC.trans (gWireBlocks_embed Bs gAllScanWires (Fin.mk 0 (by decide)) g h0)
        (RTC.step (gWireBlocks_wireStep Bs gAllScanWires (.subExit (Fin.mk 0 (by decide)) true)
            (.subEntry (Fin.mk 1 (by decide))) (by decide) g u1 a1)
          (RTC.trans (gWireBlocks_embed Bs gAllScanWires (Fin.mk 1 (by decide)) g h1)
            (RTC.step (gWireBlocks_wireStep Bs gAllScanWires (.subExit (Fin.mk 1 (by decide)) true)
              .entryNode (by decide) g u2 a2) hr))))

/-- One-iteration backward inversion for `gBlockAllScan` on step-indexed runs reaching `exitT`. -/
theorem gBlockAllScan_reachN_inv {numSyms k P : Nat} {B0 B1 : GBlock numSyms k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {g : LabeledGraph numSyms} {n : Nat}
    {u0 uOut : Fin k -> Fin g.numNodes} {a0 aOut : GPebStack g P}
    (hr : GReachN (gBlockAllScan B0 B1).toGNPWA g n
      (GConfig.mk (gBlockAllScan B0 B1).entry u0 a0)
      (GConfig.mk (gBlockAllScan B0 B1).exitT uOut aOut)) :
    Exists fun u1 : Fin k -> Fin g.numNodes => Exists fun a1 : GPebStack g P =>
      GReach B0.toGNPWA g (GConfig.mk B0.entry u0 a0) (GConfig.mk B0.exitT u1 a1) /\
      (GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitF uOut aOut) \/
        Exists fun u2 : Fin k -> Fin g.numNodes => Exists fun a2 : GPebStack g P =>
          Exists fun n2 : Nat => n2 < n /\
            GReach B1.toGNPWA g (GConfig.mk B1.entry u1 a1) (GConfig.mk B1.exitT u2 a2) /\
            GReachN (gBlockAllScan B0 B1).toGNPWA g n2
              (GConfig.mk (gBlockAllScan B0 B1).entry u2 a2)
              (GConfig.mk (gBlockAllScan B0 B1).exitT uOut aOut)) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases gWireBlocks_from_src_exitT_inv hwf (s := .entryNode) hr with | intro n1 hn1 =>
    cases hn1.2 with | intro d0 hd0 =>
      simp only [gAllScanWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
      cases hd0.1 with
      | inl he =>
        have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
        cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b0 hb0 =>
          cases hb0 with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
            cases ha1 with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
              simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
              cases hd1.1 with
              | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                | inl he1 =>
                  have hb0t : b0 = true := by cases he1.1; rfl
                  have hd1Eq : d1 = .subEntry (Fin.mk 1 (by decide)) := he1.2
                  subst hb0t; rw [hd1Eq] at hd1
                  cases gWireBlocks_from_sub_exitT_inv hwf (Fin.mk 1 (by decide)) hd1.2 with
                  | intro b1 hb1 =>
                    cases hb1 with | intro u2 hu2 => cases hu2 with | intro a2 ha2 =>
                      cases ha2 with | intro n3 hn3 => cases hn3.2.2 with | intro d2 hd2 =>
                        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd2
                        cases hd2.1 with
                        | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                          | inl hc => cases hc.1 | inr hr3 => cases hr3 with
                            | inl he2 =>
                              have hb1t : b1 = true := by cases he2.1; rfl
                              have hd2Eq : d2 = .entryNode := he2.2; subst hb1t; rw [hd2Eq] at hd2
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 (Or.inr
                                (Exists.intro u2 (Exists.intro a2 (Exists.intro n3
                                  (And.intro (by omega) (And.intro hn3.2.1 hd2.2))))))))
                            | inr he2 =>
                              have hb1f : b1 = false := by cases he2.1; rfl
                              have hd2Eq : d2 = .outExit true := he2.2; subst hb1f; rw [hd2Eq] at hd2
                              have hEq := gReachN_from_noOutgoing_eq (gWireBlocks_wf hwf).2.1 hd2.2
                              rw [gConfig_heads_eq hEq, gConfig_stack_eq hEq]
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 (Or.inl hn3.2.1)))
                | inr hr2 => cases hr2 with | inl hc => cases hc.1 | inr hc => cases hc.1
      | inr hr0 =>
        cases hr0 with
        | inl hc => cases hc.1
        | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-! ### LIFO `k`-Tuple Stack Operations (`gDropTuple`, `gRetrieveTuple`, `gCheckTupleEqPebbles`) -/

/-- Stack after pushing pebbles `xs 0, ..., xs (r - 1)` onto `u 0, ..., u (r - 1)` atop `alpha`. -/
def gPushTuplePrefix {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (xs : Fin k -> Fin P) (alpha : GPebStack g P) :
    (r : Nat) -> r <= k -> GPebStack g P
  | 0, _ => alpha
  | r + 1, hr =>
    Prod.mk (xs (Fin.mk r hr)) (u (Fin.mk r hr)) ::
      gPushTuplePrefix u xs alpha r (Nat.le_of_succ_le hr)

/-- Stack after dropping the full `k`-tuple `xs` onto `u` atop `alpha`. -/
def gPushTuple {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (xs : Fin k -> Fin P) (alpha : GPebStack g P) : GPebStack g P :=
  gPushTuplePrefix u xs alpha k (Nat.le_refl k)

/-- Membership characterization of `gPushTuplePrefix`. -/
theorem mem_gPushTuplePrefix_iff {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (xs : Fin k -> Fin P) (alpha : GPebStack g P) :
    forall (r : Nat) (hr : r <= k) (p : Fin P) (w : Fin g.numNodes),
      Membership.mem (gPushTuplePrefix u xs alpha r hr) (Prod.mk p w) <->
        (Exists fun i : Fin k => i.val < r /\ p = xs i /\ w = u i) \/
        Membership.mem alpha (Prod.mk p w)
  | 0, _, _, _ => Iff.intro Or.inr (fun h => by
      cases h with
      | inl he => cases he with | intro _ hi => exact absurd hi.1 (Nat.not_lt_zero _)
      | inr hm => exact hm)
  | r + 1, hr, p, w => by
    unfold gPushTuplePrefix
    rw [List.mem_cons, Prod.mk.injEq, mem_gPushTuplePrefix_iff u xs alpha r (Nat.le_of_succ_le hr)]
    constructor
    . intro h; cases h with
      | inl hh => exact Or.inl (Exists.intro (Fin.mk r hr) (And.intro (Nat.lt_succ_self r) hh))
      | inr ht => cases ht with
        | inl hex =>
          cases hex with | intro i hi =>
            exact Or.inl (Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2))
        | inr ha => exact Or.inr ha
    . intro h; cases h with
      | inl hex =>
        cases hex with | intro i hi =>
          by_cases hri : i.val = r
          . have hie : i = Fin.mk r hr := Fin.ext hri; subst hie; exact Or.inl hi.2
          . exact Or.inr (Or.inl (Exists.intro i (And.intro (by omega) hi.2)))
      | inr ha => exact Or.inr (Or.inr ha)

/-- Membership characterization of `gPushTuple`. -/
theorem mem_gPushTuple_iff {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) (xs : Fin k -> Fin P) (alpha : GPebStack g P)
    (p : Fin P) (w : Fin g.numNodes) :
    Membership.mem (gPushTuple u xs alpha) (Prod.mk p w) <->
      (Exists fun i : Fin k => p = xs i /\ w = u i) \/ Membership.mem alpha (Prod.mk p w) := by
  unfold gPushTuple; rw [mem_gPushTuplePrefix_iff]
  constructor
  . intro h; cases h with
    | inl he => cases he with | intro i hi => exact Or.inl (Exists.intro i hi.2)
    | inr ha => exact Or.inr ha
  . intro h; cases h with
    | inl he => cases he with | intro i hi => exact Or.inl (Exists.intro i (And.intro i.isLt hi))
    | inr ha => exact Or.inr ha

/-- `GStackNodup` preservation for `gPushTuplePrefix`. -/
theorem gStackNodup_pushTuplePrefix {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    {alpha : GPebStack g P} (hnd : GStackNodup alpha)
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    forall (r : Nat) (hr : r <= k), GStackNodup (gPushTuplePrefix u xs alpha r hr)
  | 0, _ => hnd
  | r + 1, hr => by
    unfold gPushTuplePrefix GStackNodup; simp only [List.map_cons, List.nodup_cons]
    refine And.intro (fun hm => ?_)
      (gStackNodup_pushTuplePrefix u hinj hnd hdisj r (Nat.le_of_succ_le hr))
    cases List.mem_map.mp hm with | intro pair hp =>
      cases (mem_gPushTuplePrefix_iff u xs alpha r (Nat.le_of_succ_le hr) pair.1 pair.2).mp hp.1 with
      | inl hex =>
        cases hex with | intro i hi =>
          have hval := congrArg Fin.val (hinj i (Fin.mk r hr) (hi.2.1.symm.trans hp.2))
          dsimp only at hval; omega
      | inr ha => exact hdisj (Fin.mk r hr) (List.mem_map.mpr (Exists.intro pair (And.intro ha hp.2)))

/-- `GStackNodup` preservation for `gPushTuple`. -/
theorem gStackNodup_pushTuple {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    {alpha : GPebStack g P} (hnd : GStackNodup alpha)
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    GStackNodup (gPushTuple u xs alpha) :=
  gStackNodup_pushTuplePrefix u hinj hnd hdisj k (Nat.le_refl k)

/-- `GStackBounded` preservation for `gPushTuple`. -/
theorem gStackBounded_pushTuple {numSyms k P : Nat} {g : LabeledGraph numSyms}
    (u : Fin k -> Fin g.numNodes) {xs : Fin k -> Fin P} {bound : Nat}
    (hxs : forall i : Fin k, (xs i).val < bound)
    {alpha : GPebStack g P} (hb : GStackBounded bound alpha) :
    GStackBounded bound (gPushTuple u xs alpha) := fun p w hm => by
  cases (mem_gPushTuple_iff u xs alpha p w).mp hm with
  | inl hex => cases hex with | intro i hi => rw [hi.1]; exact hxs i
  | inr ha => exact hb p w ha

/-- Drop pebbles `xs 0, ..., xs (k - 1)` on heads `0, ..., k - 1`. -/
def gDropTuple {numSyms k P : Nat} (xs : Fin k -> Fin P) : GBlock numSyms k P :=
  gBlockSeqRange k (fun i hi => gBlockOp (.drop (Fin.mk i hi) (xs (Fin.mk i hi)))) 0 k (by omega)

/-- `gDropTuple` is deterministically well-formed above `base` when every `xs i >= base`. -/
theorem gDropTuple_detWF {numSyms k P : Nat} {xs : Fin k -> Fin P} {base : Nat}
    (hxs : forall i : Fin k, base <= (xs i).val) :
    (gDropTuple (numSyms := numSyms) xs).DetWF base :=
  gBlockSeqRange_detWF k _ base (fun i hi =>
    gBlockOp_detWF (.drop (Fin.mk i hi) (xs (Fin.mk i hi))) base (hxs (Fin.mk i hi))) 0 k (by omega)

/-- `gDropTuple` uses no jumps. -/
theorem gDropTuple_noJumps {numSyms k P : Nat} (xs : Fin k -> Fin P) :
    (gDropTuple (numSyms := numSyms) xs).NoJumps :=
  gBlockSeqRange_noJumps k _ (fun i hi =>
    gBlockOp_noJumps (o := .drop (Fin.mk i hi) (xs (Fin.mk i hi))) trivial) 0 k (by omega)

/-- Execution specification of `gDropTuple`. -/
theorem gDropTuple_reach {numSyms k P : Nat} {xs : Fin k -> Fin P}
    (hinj : forall i j, xs i = xs j -> i = j)
    (g : LabeledGraph numSyms) (u : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    GReach (gDropTuple (numSyms := numSyms) xs).toGNPWA g
      (GConfig.mk (gDropTuple xs).entry u alpha)
      (GConfig.mk (gDropTuple xs).exitT u (gPushTuple u xs alpha)) := by
  let st : Nat -> Prod (Fin k -> Fin g.numNodes) (GPebStack g P) :=
    fun r => Prod.mk u (if h : r <= k then gPushTuplePrefix u xs alpha r h else alpha)
  have hr := gBlockSeqRange_reach_allT k
    (fun i hi => gBlockOp (numSyms := numSyms) (.drop (Fin.mk i hi) (xs (Fin.mk i hi)))) g st
    (fun i hi => by
      have hle : i <= k := Nat.le_of_lt hi; have hle1 : i + 1 <= k := hi
      dsimp only [st]; simp only [hle, hle1, dite_true, gPushTuplePrefix]
      exact gBlockOp_reach_drop (Fin.mk i hi) (xs (Fin.mk i hi)) g u _ (fun hm => by
        cases List.mem_map.mp hm with | intro pair hp =>
          cases (mem_gPushTuplePrefix_iff u xs alpha i hle pair.1 pair.2).mp hp.1 with
          | inl hex =>
            cases hex with | intro j hj =>
              have hval := congrArg Fin.val (hinj j (Fin.mk i hi) (hj.2.1.symm.trans hp.2))
              dsimp only at hval; omega
          | inr ha =>
            exact hdisj (Fin.mk i hi) (List.mem_map.mpr (Exists.intro pair (And.intro ha hp.2)))))
    0 k (by omega)
  dsimp only [st] at hr
  simp only [Nat.zero_le k, show 0 + k <= k by omega, dite_true, gPushTuplePrefix] at hr
  have hkEq : gPushTuplePrefix u xs alpha (0 + k) (by omega) = gPushTuple u xs alpha := by
    unfold gPushTuple; simp only [Nat.zero_add]
  rw [hkEq] at hr; exact hr

/-- Retrieve pebbles `xs (r - 1), ..., xs 0` in exact reverse LIFO order. -/
def gRetrieveTuplePrefix {numSyms k P : Nat} (xs : Fin k -> Fin P) :
    (r : Nat) -> r <= k -> GBlock numSyms k P
  | 0, _ => gBlockConst true
  | r + 1, hr =>
    gBlockAnd (gBlockOp (.retrieve (xs (Fin.mk r hr))))
      (gRetrieveTuplePrefix xs r (Nat.le_of_succ_le hr))

/-- Retrieve the full `k`-tuple `xs` in exact reverse LIFO order. -/
def gRetrieveTuple {numSyms k P : Nat} (xs : Fin k -> Fin P) : GBlock numSyms k P :=
  gRetrieveTuplePrefix xs k (Nat.le_refl k)

/-- `gRetrieveTuplePrefix` is deterministically well-formed above `base`. -/
theorem gRetrieveTuplePrefix_detWF {numSyms k P : Nat} {xs : Fin k -> Fin P} {base : Nat}
    (hxs : forall i : Fin k, base <= (xs i).val) :
    forall (r : Nat) (hr : r <= k), (gRetrieveTuplePrefix (numSyms := numSyms) xs r hr).DetWF base
  | 0, _ => gBlockConst_detWF true base
  | r + 1, hr =>
    gBlockAnd_detWF (gBlockOp_detWF (.retrieve (xs (Fin.mk r hr))) base (hxs (Fin.mk r hr)))
      (gRetrieveTuplePrefix_detWF hxs r (Nat.le_of_succ_le hr))

/-- `gRetrieveTuple` is deterministically well-formed above `base`. -/
theorem gRetrieveTuple_detWF {numSyms k P : Nat} {xs : Fin k -> Fin P} {base : Nat}
    (hxs : forall i : Fin k, base <= (xs i).val) :
    (gRetrieveTuple (numSyms := numSyms) xs).DetWF base :=
  gRetrieveTuplePrefix_detWF hxs k (Nat.le_refl k)

/-- `gRetrieveTuplePrefix` uses no jumps. -/
theorem gRetrieveTuplePrefix_noJumps {numSyms k P : Nat} (xs : Fin k -> Fin P) :
    forall (r : Nat) (hr : r <= k), (gRetrieveTuplePrefix (numSyms := numSyms) xs r hr).NoJumps
  | 0, _ => gBlockConst_noJumps true
  | r + 1, hr =>
    gBlockAnd_noJumps (gBlockOp_noJumps (o := .retrieve (xs (Fin.mk r hr))) trivial)
      (gRetrieveTuplePrefix_noJumps xs r (Nat.le_of_succ_le hr))

/-- `gRetrieveTuple` uses no jumps. -/
theorem gRetrieveTuple_noJumps {numSyms k P : Nat} (xs : Fin k -> Fin P) :
    (gRetrieveTuple (numSyms := numSyms) xs).NoJumps :=
  gRetrieveTuplePrefix_noJumps xs k (Nat.le_refl k)

/-- Exact LIFO inversion for `gRetrieveTuplePrefix`. -/
theorem gRetrieveTuplePrefix_reach {numSyms k P : Nat} (xs : Fin k -> Fin P)
    (g : LabeledGraph numSyms) (u v : Fin k -> Fin g.numNodes) (alpha : GPebStack g P) :
    forall (r : Nat) (hr : r <= k),
      GReach (gRetrieveTuplePrefix (numSyms := numSyms) xs r hr).toGNPWA g
        (GConfig.mk (gRetrieveTuplePrefix xs r hr).entry u (gPushTuplePrefix v xs alpha r hr))
        (GConfig.mk (gRetrieveTuplePrefix xs r hr).exitT u alpha)
  | 0, _ => RTC.refl _
  | r + 1, hr => by
    dsimp only [gRetrieveTuplePrefix, gPushTuplePrefix]
    exact gBlockBranch_reach_true (res := true) g
      (gBlockOp_reach_retrieve (xs (Fin.mk r hr)) g u (v (Fin.mk r hr)) _)
      (gRetrieveTuplePrefix_reach xs g u v alpha r (Nat.le_of_succ_le hr))

/-- Exact LIFO inversion for `gRetrieveTuple`. -/
theorem gRetrieveTuple_reach {numSyms k P : Nat} (xs : Fin k -> Fin P)
    (g : LabeledGraph numSyms) (u v : Fin k -> Fin g.numNodes) (alpha : GPebStack g P) :
    GReach (gRetrieveTuple (numSyms := numSyms) xs).toGNPWA g
      (GConfig.mk (gRetrieveTuple xs).entry u (gPushTuple v xs alpha))
      (GConfig.mk (gRetrieveTuple xs).exitT u alpha) :=
  gRetrieveTuplePrefix_reach xs g u v alpha k (Nat.le_refl k)

/-- Check whether the `k` heads equal the nodes marked by pebbles `xs 0, ..., xs (k - 1)`. -/
def gCheckTupleEqPebbles {numSyms k P : Nat} (xs : Fin k -> Fin P) : GBlock numSyms k P :=
  gBlockSeqRange k (fun i hi => gBlockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) 0 k (by omega)

/-- `gCheckTupleEqPebbles` is deterministically well-formed above any `base`. -/
theorem gCheckTupleEqPebbles_detWF {numSyms k P : Nat} (xs : Fin k -> Fin P) (base : Nat) :
    (gCheckTupleEqPebbles (numSyms := numSyms) xs).DetWF base :=
  gBlockSeqRange_detWF k _ base
    (fun i hi => gBlockTest_detWF (.peb (Fin.mk i hi) (xs (Fin.mk i hi))) base) 0 k (by omega)

/-- `gCheckTupleEqPebbles` uses no jumps. -/
theorem gCheckTupleEqPebbles_noJumps {numSyms k P : Nat} (xs : Fin k -> Fin P) :
    (gCheckTupleEqPebbles (numSyms := numSyms) xs).NoJumps :=
  gBlockSeqRange_noJumps k _ (fun _ _ => gBlockTest_noJumps _) 0 k (by omega)

/-- Execution specification of `gCheckTupleEqPebbles`. -/
theorem gCheckTupleEqPebbles_reach {numSyms k P : Nat} (xs : Fin k -> Fin P)
    (g : LabeledGraph numSyms) (u target : Fin k -> Fin g.numNodes) (alpha : GPebStack g P)
    (hnd : GStackNodup alpha)
    (hxs : forall i : Fin k, Membership.mem alpha (Prod.mk (xs i) (target i))) :
    (u = target -> GReach (gCheckTupleEqPebbles (numSyms := numSyms) xs).toGNPWA g
      (GConfig.mk (gCheckTupleEqPebbles xs).entry u alpha)
      (GConfig.mk (gCheckTupleEqPebbles xs).exitT u alpha)) /\
    (Not (u = target) -> GReach (gCheckTupleEqPebbles (numSyms := numSyms) xs).toGNPWA g
      (GConfig.mk (gCheckTupleEqPebbles xs).entry u alpha)
      (GConfig.mk (gCheckTupleEqPebbles xs).exitF u alpha)) := by
  suffices forall (start rem : Nat) (h : start + rem <= k),
      ((forall i : Fin k, start <= i.val -> i.val < start + rem -> u i = target i) ->
        GReach (gBlockSeqRange k (fun i hi =>
          gBlockTest (numSyms := numSyms) (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).toGNPWA g
          (GConfig.mk (gBlockSeqRange k (fun i hi =>
            gBlockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).entry u alpha)
          (GConfig.mk (gBlockSeqRange k (fun i hi =>
            gBlockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).exitT u alpha)) /\
      ((Exists fun i : Fin k => start <= i.val /\ i.val < start + rem /\ Not (u i = target i)) ->
        GReach (gBlockSeqRange k (fun i hi =>
          gBlockTest (numSyms := numSyms) (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).toGNPWA g
          (GConfig.mk (gBlockSeqRange k (fun i hi =>
            gBlockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).entry u alpha)
          (GConfig.mk (gBlockSeqRange k (fun i hi =>
            gBlockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).exitF u alpha)) by
    have hf := this 0 k (by omega)
    refine And.intro (fun heq => hf.1 (fun i _ _ => congrFun heq i)) (fun hne => hf.2 ?_)
    exact Classical.byContradiction fun hno => hne (funext fun i =>
      Classical.byContradiction fun hni =>
        hno (Exists.intro i (And.intro (Nat.zero_le _) (And.intro (by have := i.isLt; omega) hni))))
  intro start rem; induction rem generalizing start with
  | zero =>
    intro h; exact And.intro (fun _ => RTC.refl _) (fun hex => by cases hex with | intro _ hi => omega)
  | succ rem' ih =>
    intro h; dsimp only [gBlockSeqRange]; have hrec := ih (start + 1) (by omega)
    constructor
    . intro hall
      have hcur := hall (Fin.mk start (by omega)) (Nat.le_refl _) (by dsimp only; omega)
      exact gBlockBranch_reach_true (res := true) g
        (gBlockTest_reach_true (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega))))
          g u alpha (by dsimp [gEvalTest]; rw [hcur]; exact hxs (Fin.mk start (by omega))))
        (hrec.1 (fun i h1 h2 => hall i (by omega) (by omega)))
    . intro hex
      by_cases hcur : u (Fin.mk start (by omega)) = target (Fin.mk start (by omega))
      . have hex' : Exists fun i : Fin k =>
            start + 1 <= i.val /\ i.val < start + 1 + rem' /\ Not (u i = target i) := by
          cases hex with | intro i hi =>
            by_cases hst : i.val = start
            . have hie : i = Fin.mk start (by omega) := Fin.ext hst
              rw [hie] at hi; exact False.elim (hi.2.2 hcur)
            . exact Exists.intro i (And.intro (by omega) (And.intro (by omega) hi.2.2))
        exact gBlockBranch_reach_true (res := false) g
          (gBlockTest_reach_true (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega))))
            g u alpha (by dsimp [gEvalTest]; rw [hcur]; exact hxs (Fin.mk start (by omega))))
          (hrec.2 hex')
      . exact gBlockBranch_reach_false (res := false) g
          (gBlockTest_reach_false (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega))))
            g u alpha (fun hm => hcur ((mem_gStack_iff_eq hnd (hxs (Fin.mk start (by omega)))).mp hm)))
          (RTC.refl _)

end PNP.EngelfrietH07GraphBlockCore
