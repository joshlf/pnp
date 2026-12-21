/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore

/-!
# Composable Nested-Pebble Automaton Blocks and Sipser Traversal Core (Engelfriet-Hoogeboom 2007)

This module builds the reusable two-exit automaton block algebra, tree-walking and `k`-tuple
primitives, and repaired Sipser `t_k(v)` backward DFS machinery supporting Section 4 of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Composable Two-Exit Automaton Blocks (`Block`, `wireBlocks`, `remapPebbles`):**
   - Frozen-base two-exit blocks (`Block A k P`, `BaseClean`, `WF`, `DetWF`), universal wiring
     combinator `wireBlocks`, deterministic structured combinators (`blockBranch`, `blockAnd`,
     `blockOr`, `blockLoop2`, `blockSipserLoop`, `blockSeqRange`, `blockFindRange`), injective
     pebble remapping `remapPebbles`, step-indexed reachability `ReachN`, and closed-slice
     backward decomposition `reachN_exit_slice` / `reach_exit_slice`.
2. **Tree-Walking and `k`-Tuple Primitives:**
   - Root return (`moveHeadToRoot`, `moveAllHeadsToRoot`), tree-walking preorder successor
     (`moveHeadPreorderSucc`), pebble search (`moveHeadToPebble`, `moveTupleToPebbles`),
     lexicographical `k`-tuple successor (`moveTupleToLexSucc`), LIFO tuple drop/retrieve
     (`dropTuple`, `retrieveTuple`), tuple-pebble equality (`checkTupleEqPebbles`), and `lexSearch`.
3. **Repaired Sipser `t_k(v)` Backward DFS and Negative Controls:**
   - Exact subtree traversal theorem `sipser_dfs_generic` for functional relations on `k`-tuples
     enforcing strict `z' >_{lex} x' /\ z' != v` in right-sibling search with an explicit
     descend/ascend mode bit, plus concrete negative controls exhibiting both the infinite loop
     when `z' != v` is omitted on a self-looping target and missed reachability for non-functional
     body relations.
-/

set_option autoImplicit false

namespace PNP.EngelfrietH07PebbleBlockCore

open PNP.EngelfrietH07TreeAndLogicCore

/-! ## Section 1: Composable Two-Exit Automaton Blocks, Wiring, and Pebble Remapping -/

/-- A modular two-exit automaton block with entry state `entry` and exits `exitT` / `exitF`. -/
structure Block (A : RankedAlphabet) (k numPebbles : Nat) where
  -- Number of finite control states.
  numStates : Nat
  -- Entry control state.
  entry : Fin numStates
  -- True (success) exit control state.
  exitT : Fin numStates
  -- False (failure) exit control state.
  exitF : Fin numStates
  -- List of transition instructions.
  instrs : List (PebInstr A k numStates numPebbles)

/-- Convert a `Block` into an `NPWA` accepting at `exitT`. -/
abbrev Block.toNPWA {A : RankedAlphabet} {k P : Nat} (B : Block A k P) : NPWA A k :=
  NPWA.mk B.numStates P B.entry (fun q => decide (q = B.exitT)) B.instrs

/-- Determinism predicate on a list of instructions. -/
def IsDetList {A : RankedAlphabet} {k Q P : Nat} (L : List (PebInstr A k Q P)) : Prop :=
  forall i1 i2 : PebInstr A k Q P, Membership.mem L i1 -> Membership.mem L i2 ->
    i1.src = i2.src -> Not (i1 = i2) -> PebLabel.IsComplement i1.lbl i2.lbl

/-- State `q` has no outgoing instructions in `B`. -/
def Block.NoOutgoing {A : RankedAlphabet} {k P : Nat} (B : Block A k P) (q : Fin B.numStates) : Prop :=
  forall ins, Membership.mem B.instrs ins -> Not (ins.src = q)

/-- Every `drop` and `retrieve` instruction in `B` acts strictly on pebbles `>= base`. -/
def Block.BaseClean {A : RankedAlphabet} {k P : Nat} (B : Block A k P) (base : Nat) : Prop :=
  forall ins, Membership.mem B.instrs ins ->
    match ins.lbl with
    | .op (.drop _ x) => base <= x.val
    | .op (.retrieve x) => base <= x.val
    | _ => True

/-- Structural well-formedness of a `Block` above frozen base `base`. -/
def Block.WF {A : RankedAlphabet} {k P : Nat} (B : Block A k P) (base : Nat) : Prop :=
  Not (B.exitT = B.exitF) /\ B.NoOutgoing B.exitT /\ B.NoOutgoing B.exitF /\ B.BaseClean base

/-- Deterministic well-formedness of a `Block` above frozen base `base`. -/
def Block.DetWF {A : RankedAlphabet} {k P : Nat} (B : Block A k P) (base : Nat) : Prop :=
  B.WF base /\ IsDetList B.instrs

/-- Any state with `NoOutgoing` yields a halting configuration in `B.toNPWA`. -/
theorem Block.isHalting_of_noOutgoing {A : RankedAlphabet} {k P : Nat}
    {B : Block A k P} (t : RankedTree A) {c : Config B.toNPWA t} (hno : B.NoOutgoing c.state) :
    IsHalting B.toNPWA t c := fun _ hstep => by
  cases hstep with | intro ins hins => exact hno ins hins.1 hins.2.1.symm

/-- Monotonicity of `WF` when lowering the frozen base. -/
theorem Block.wf_mono {A : RankedAlphabet} {k P : Nat}
    {B : Block A k P} {b1 b2 : Nat} (hle : b1 <= b2) (hwf : B.WF b2) : B.WF b1 := by
  refine And.intro hwf.1 (And.intro hwf.2.1 (And.intro hwf.2.2.1 (fun ins hm => ?_)))
  have h := hwf.2.2.2 ins hm
  cases hl : ins.lbl with
  | op o => rw [hl] at h; cases o with | up _ | down _ _ => trivial | drop _ _ | retrieve _ => exact Nat.le_trans hle h
  | posTest _ | negTest _ => trivial

/-- Monotonicity of `DetWF` when lowering the frozen base. -/
theorem Block.detWF_mono {A : RankedAlphabet} {k P : Nat}
    {B : Block A k P} {b1 b2 : Nat} (hle : b1 <= b2) (hdwf : B.DetWF b2) : B.DetWF b1 :=
  And.intro (Block.wf_mono hle hdwf.1) hdwf.2

/-- Key-uniqueness invariant on a pebble stack: no pebble identifier appears twice. -/
def StackNodup {A : RankedAlphabet} {t : RankedTree A} {P : Nat} (alpha : PebStack t P) : Prop :=
  (alpha.map Prod.fst).Nodup

/-- All pebble identifiers currently on `alpha` are strictly below `bound`. -/
def StackBounded {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    (bound : Nat) (alpha : PebStack t P) : Prop :=
  forall p : Fin P, forall w : Node t, Membership.mem alpha (Prod.mk p w) -> p.val < bound

/-- On a duplicate-free stack containing `(x, w)`, `(x, u)` is present iff `u = w`. -/
theorem mem_stack_iff_eq {A : RankedAlphabet} {t : RankedTree A} {P : Nat} :
    forall {alpha : PebStack t P}, StackNodup alpha ->
      forall {x : Fin P} {w u : Node t},
        Membership.mem alpha (Prod.mk x w) -> (Membership.mem alpha (Prod.mk x u) <-> u = w)
  | [], _, _, _, _, hx => by cases hx
  | Prod.mk p v :: rest, hnd, x, w, u, hx => by
    unfold StackNodup at hnd; simp only [List.map_cons, List.nodup_cons] at hnd
    cases List.mem_cons.mp hx with
    | inl hh =>
      have hp : x = p := (Prod.mk.inj hh).1; have hv : w = v := (Prod.mk.inj hh).2
      subst hp; subst hv
      refine Iff.intro (fun hu => ?_) (fun heq => by subst heq; exact List.Mem.head _)
      cases List.mem_cons.mp hu with
      | inl h1 => exact (Prod.mk.inj h1).2
      | inr ht => exact False.elim (hnd.1 (List.mem_map.mpr (Exists.intro (Prod.mk x u) (And.intro ht rfl))))
    | inr ht =>
      have hne : Not (x = p) := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro ht rfl)))
      have ih := mem_stack_iff_eq hnd.2 ht (u := u)
      refine Iff.intro (fun hu => ?_) (fun heq => List.Mem.tail _ (ih.mpr heq))
      cases List.mem_cons.mp hu with | inl h1 => exact False.elim (hne (Prod.mk.inj h1).1) | inr h2 => exact ih.mp h2

/-- A pebble `x` with `bound <= x.val` is absent from a stack bounded by `bound`. -/
theorem not_mem_fst_of_stackBounded {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    {bound : Nat} {alpha : PebStack t P} (hb : StackBounded bound alpha)
    {x : Fin P} (hx : bound <= x.val) : Not (Membership.mem (alpha.map Prod.fst) x) := fun hm => by
  cases List.mem_map.mp hm with
  | intro pair hp => have := hb pair.1 pair.2 hp.1; rw [hp.2] at this; omega

/-- Deterministic 1-step unconditional transition pair (`posTest`/`negTest` on `lab_{0, 0}`). -/
def nopInstrs {A : RankedAlphabet} {k Q : Nat} (P : Nat)
    (hA : 0 < A.numSyms) (hk : 1 <= k) (src dst : Fin Q) : List (PebInstr A k Q P) :=
  let tst : PebTest A k P := .lab (Fin.mk 0 hk) (Fin.mk 0 hA)
  [PebInstr.mk src (.posTest tst) dst, PebInstr.mk src (.negTest tst) dst]

/-- `nopInstrs` is deterministic. -/
theorem isDetList_nopInstrs {A : RankedAlphabet} {k Q : Nat} (P : Nat)
    (hA : 0 < A.numSyms) (hk : 1 <= k) (src dst : Fin Q) :
    IsDetList (nopInstrs P hA hk src dst) := by
  intro i1 i2 h1 h2 _ hne
  unfold nopInstrs at h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  cases h1 with
  | inl he1 => cases h2 with | inl he2 => exact absurd (he1.trans he2.symm) hne | inr he2 => rw [he1, he2]; exact rfl
  | inr he1 => cases h2 with | inl he2 => rw [he1, he2]; exact rfl | inr he2 => exact absurd (he1.trans he2.symm) hne

/-- Any automaton containing `nopInstrs` steps unconditionally from `src` to `dst`. -/
theorem step_of_nopInstrs {A : RankedAlphabet} {k : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {M : NPWA A k} {src dst : Fin M.numStates}
    (hsub : forall ins, Membership.mem (nopInstrs M.numPebbles hA hk src dst) ins -> Membership.mem M.instrs ins)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t M.numPebbles) :
    Step M t (Config.mk src u alpha) (Config.mk dst u alpha) := by
  let tst : PebTest A k M.numPebbles := .lab (Fin.mk 0 hk) (Fin.mk 0 hA)
  cases Classical.em (evalTest t u alpha tst) with
  | inl ht => exact Exists.intro _ (And.intro (hsub _ (List.Mem.head _))
      (And.intro rfl (And.intro rfl (And.intro ht (And.intro rfl rfl)))))
  | inr hf => exact Exists.intro _ (And.intro (hsub _ (List.Mem.tail _ (List.Mem.head _)))
      (And.intro rfl (And.intro rfl (And.intro hf (And.intro rfl rfl)))))

/-- Inversion for a single instruction belonging to `nopInstrs`. -/
theorem stepInstr_nopInstrs_inv {A : RankedAlphabet} {k : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {M : NPWA A k} {src dst : Fin M.numStates}
    {ins : PebInstr A k M.numStates M.numPebbles}
    (hm : Membership.mem (nopInstrs M.numPebbles hA hk src dst) ins)
    {t : RankedTree A} {c1 c2 : Config M t} (hst : StepInstr M t ins c1 c2) :
    c1.state = src /\ c2 = Config.mk dst c1.heads c1.stack := by
  unfold nopInstrs at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  cases c2 with | mk s2 hd2 st2 =>
    dsimp only [StepInstr] at hst
    cases hm with
    | inl h1 =>
      subst h1; dsimp only at hst
      have hs : s2 = dst := hst.2.1; have hh : hd2 = c1.heads := hst.2.2.2.1; have hst' : st2 = c1.stack := hst.2.2.2.2
      exact And.intro hst.1 (by rw [hs, hh, hst'])
    | inr h2 =>
      subst h2; dsimp only at hst
      have hs : s2 = dst := hst.2.1; have hh : hd2 = c1.heads := hst.2.2.2.1; have hst' : st2 = c1.stack := hst.2.2.2.2
      exact And.intro hst.1 (by rw [hs, hh, hst'])

/-- Every instruction in `nopInstrs` has source `src` and is a pure test (`BaseClean`). -/
theorem mem_nopInstrs_props {A : RankedAlphabet} {k Q P : Nat}
    {hA : 0 < A.numSyms} {hk : 1 <= k} {src dst : Fin Q}
    {ins : PebInstr A k Q P} (hm : Membership.mem (nopInstrs P hA hk src dst) ins) (base : Nat) :
    ins.src = src /\
    match ins.lbl with | .op (.drop _ x) => base <= x.val | .op (.retrieve x) => base <= x.val | _ => True := by
  unfold nopInstrs at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  cases hm with | inl h => rw [h]; exact And.intro rfl trivial | inr h => rw [h]; exact And.intro rfl trivial

/-- Map an instruction's source and destination states through `e`. -/
def mapInstrState {A : RankedAlphabet} {k Q1 Q2 P : Nat}
    (e : Fin Q1 -> Fin Q2) (ins : PebInstr A k Q1 P) : PebInstr A k Q2 P :=
  PebInstr.mk (e ins.src) ins.lbl (e ins.dst)

/-- Map an instruction list through `e`. -/
def mapInstrsState {A : RankedAlphabet} {k Q1 Q2 P : Nat}
    (e : Fin Q1 -> Fin Q2) (L : List (PebInstr A k Q1 P)) : List (PebInstr A k Q2 P) :=
  L.map (mapInstrState e)

/-- Map a configuration's state through `e`, preserving heads and pebble stack. -/
def mapConfigState {A : RankedAlphabet} {k P : Nat}
    {B1 B2 : Block A k P} (e : Fin B1.numStates -> Fin B2.numStates)
    {t : RankedTree A} (c : Config B1.toNPWA t) : Config B2.toNPWA t :=
  Config.mk (e c.state) c.heads c.stack

/-- Forward simulation of `StepInstr` through any state map `e`. -/
theorem stepInstr_mapConfigState {A : RankedAlphabet} {k P : Nat}
    {B1 B2 : Block A k P} (e : Fin B1.numStates -> Fin B2.numStates)
    (t : RankedTree A) (ins : PebInstr A k B1.numStates P)
    {c1 c2 : Config B1.toNPWA t} (h : StepInstr B1.toNPWA t ins c1 c2) :
    StepInstr B2.toNPWA t (mapInstrState e ins) (mapConfigState e c1) (mapConfigState e c2) := by
  cases ins with
  | mk src lbl dst =>
    unfold StepInstr at h |-; dsimp only [mapInstrState, mapConfigState] at h |-
    refine And.intro (congrArg e h.1) (And.intro (congrArg e h.2.1) ?_)
    cases lbl with
    | op o => cases o <;> exact h.2.2
    | posTest _ => exact h.2.2
    | negTest _ => exact h.2.2

/-- Forward simulation of `Reach` through an embedded sub-block. -/
theorem reach_of_embed {A : RankedAlphabet} {k P : Nat}
    {B1 B2 : Block A k P} (e : Fin B1.numStates -> Fin B2.numStates)
    (hsub : forall ins, Membership.mem B1.instrs ins -> Membership.mem B2.instrs (mapInstrState e ins))
    (t : RankedTree A) {c1 c2 : Config B1.toNPWA t} (hr : Reach B1.toNPWA t c1 c2) :
    Reach B2.toNPWA t (mapConfigState e c1) (mapConfigState e c2) :=
  RTC.map (mapConfigState e) (fun _ _ hst => by
    cases hst with | intro ins hins =>
      exact Exists.intro (mapInstrState e ins)
        (And.intro (hsub ins hins.1) (stepInstr_mapConfigState e t ins hins.2))) hr

/-- Closed-slice contract: inside `B2`, every outgoing instruction from a non-exit state `e q`
of `B1` comes from `mapInstrState e` applied to some instruction in `B1`. -/
def ClosedSlice {A : RankedAlphabet} {k P : Nat}
    (B2 B1 : Block A k P) (e : Fin B1.numStates -> Fin B2.numStates) : Prop :=
  (forall x y, e x = e y -> x = y) /\
  forall (q : Fin B1.numStates) (ins : PebInstr A k B2.numStates P),
    Not (q = B1.exitT) -> Not (q = B1.exitF) -> Membership.mem B2.instrs ins -> ins.src = e q ->
    Exists fun ins0 : PebInstr A k B1.numStates P => Membership.mem B1.instrs ins0 /\ ins = mapInstrState e ins0

/-- Step-indexed multi-step reachability `ReachN M t n c1 c2` (exact step count `n`). -/
inductive ReachN {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A) :
    Nat -> Config M t -> Config M t -> Prop where
  -- Zero steps: `ReachN M t 0 c c`.
  | zero (c : Config M t) : ReachN M t 0 c c
  -- One step followed by `n` steps.
  | succ {n : Nat} {c1 c2 c3 : Config M t} (hst : Step M t c1 c2) (hr : ReachN M t n c2 c3) :
      ReachN M t (n + 1) c1 c3

/-- Convert step-indexed `ReachN` back to `Reach`. -/
theorem reach_of_reachN {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {n : Nat} {c1 c2 : Config M t} (hr : ReachN M t n c1 c2) : Reach M t c1 c2 := by
  induction hr with
  | zero _ => exact RTC.refl _
  | succ hst _ ih => exact RTC.step hst ih

/-- Every `Reach` run admits a finite step count `n` with `ReachN M t n c1 c2`. -/
theorem reachN_of_reach {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {c1 c2 : Config M t} (hr : Reach M t c1 c2) : Exists fun n : Nat => ReachN M t n c1 c2 := by
  induction hr with
  | refl c => exact Exists.intro 0 (ReachN.zero c)
  | step hst _ ih => cases ih with | intro n hn => exact Exists.intro (n + 1) (ReachN.succ hst hn)

/-- Step-indexed backward slice decomposition: any `n`-step run of `B2` starting inside a closed
slice `B1` and ending outside the internal states of `B1` exits `B1` at `B1.exitT` or `B1.exitF`
with remaining step count `n2 <= n`. -/
theorem reachN_exit_slice {A : RankedAlphabet} {k P : Nat}
    {B2 B1 : Block A k P} {e : Fin B1.numStates -> Fin B2.numStates}
    (hcl : ClosedSlice B2 B1 e) (t : RankedTree A) :
    forall {n : Nat} {c1 c2 : Config B2.toNPWA t}, ReachN B2.toNPWA t n c1 c2 ->
      forall (q : Fin B1.numStates), c1.state = e q ->
        (forall q' : Fin B1.numStates, c2.state = e q' -> q' = B1.exitT \/ q' = B1.exitF) ->
        Exists fun qExit : Fin B1.numStates => (qExit = B1.exitT \/ qExit = B1.exitF) /\
          Exists fun uMid : Fin k -> Node t => Exists fun alphaMid : PebStack t P =>
            Exists fun n2 : Nat => n2 <= n /\
              Reach B1.toNPWA t (Config.mk q c1.heads c1.stack) (Config.mk qExit uMid alphaMid) /\
              ReachN B2.toNPWA t n2 (Config.mk (e qExit) uMid alphaMid) c2 := by
  intro n c1 c2 hr
  induction hr with
  | zero c =>
    intro q hq hnotInt; cases c with | mk s hd st =>
      dsimp only at hq; subst hq
      exact Exists.intro q (And.intro (hnotInt q rfl)
        (Exists.intro hd (Exists.intro st (Exists.intro 0
          (And.intro (Nat.le_refl 0) (And.intro (RTC.refl _) (ReachN.zero _)))))))
  | @succ m cA cB cC hst hrTail ih =>
    intro q hq hnotInt; cases cA with | mk sA hdA stA =>
      dsimp only at hq; subst hq
      by_cases ht : q = B1.exitT
      . exact Exists.intro q (And.intro (Or.inl ht)
          (Exists.intro hdA (Exists.intro stA (Exists.intro (m + 1)
            (And.intro (Nat.le_refl _) (And.intro (RTC.refl _) (ReachN.succ hst hrTail)))))))
      . by_cases hf : q = B1.exitF
        . exact Exists.intro q (And.intro (Or.inr hf)
            (Exists.intro hdA (Exists.intro stA (Exists.intro (m + 1)
              (And.intro (Nat.le_refl _) (And.intro (RTC.refl _) (ReachN.succ hst hrTail)))))))
        . cases hst with | intro ins hins =>
            cases hcl.2 q ins ht hf hins.1 hins.2.1.symm with | intro ins0 hins0 =>
              have hsrc0 : ins0.src = q :=
                hcl.1 _ _ ((by rw [hins0.2]; rfl : ins.src = e ins0.src).symm.trans hins.2.1.symm)
              have hdst0 : cB.state = e ins0.dst := by have h2 := hins.2.2.1; rw [hins0.2] at h2; exact h2
              have hstep0 : Step B1.toNPWA t (Config.mk q hdA stA) (Config.mk ins0.dst cB.heads cB.stack) := by
                refine Exists.intro ins0 (And.intro hins0.1 ?_)
                have hb := hins.2.2.2; rw [hins0.2] at hb
                cases ins0 with | mk s0 l0 d0 =>
                  unfold StepInstr; dsimp only [mapInstrState] at hb |-
                  refine And.intro hsrc0.symm (And.intro rfl ?_)
                  cases l0 with | op o => cases o <;> exact hb | posTest _ => exact hb | negTest _ => exact hb
              cases ih ins0.dst hdst0 hnotInt with | intro qExit hqExit =>
                cases hqExit.2 with | intro uMid huMid => cases huMid with | intro alphaMid hmid =>
                  cases hmid with | intro n2 hn2 =>
                    exact Exists.intro qExit (And.intro hqExit.1
                      (Exists.intro uMid (Exists.intro alphaMid (Exists.intro n2
                        (And.intro (Nat.le_succ_of_le hn2.1)
                          (And.intro (RTC.step hstep0 hn2.2.1) hn2.2.2))))))

/-- Backward slice decomposition: any run of `B2` starting inside a closed slice `B1` and ending
outside the internal states of `B1` must first exit `B1` at `B1.exitT` or `B1.exitF`. -/
theorem reach_exit_slice {A : RankedAlphabet} {k P : Nat}
    {B2 B1 : Block A k P} {e : Fin B1.numStates -> Fin B2.numStates}
    (hcl : ClosedSlice B2 B1 e) (t : RankedTree A)
    {c1 c2 : Config B2.toNPWA t} (hr : Reach B2.toNPWA t c1 c2) :
    forall (q : Fin B1.numStates), c1.state = e q ->
      (forall q' : Fin B1.numStates, c2.state = e q' -> q' = B1.exitT \/ q' = B1.exitF) ->
      Exists fun qExit : Fin B1.numStates => (qExit = B1.exitT \/ qExit = B1.exitF) /\
        Exists fun uMid : Fin k -> Node t => Exists fun alphaMid : PebStack t P =>
          Reach B1.toNPWA t (Config.mk q c1.heads c1.stack) (Config.mk qExit uMid alphaMid) /\
          Reach B2.toNPWA t (Config.mk (e qExit) uMid alphaMid) c2 := fun q hq hnotInt => by
  cases reachN_of_reach hr with | intro n hn =>
    cases reachN_exit_slice hcl t hn q hq hnotInt with | intro qExit hqExit =>
      cases hqExit.2 with | intro uMid huMid => cases huMid with | intro alphaMid hmid =>
        cases hmid with | intro n2 hn2 =>
          exact Exists.intro qExit (And.intro hqExit.1
            (Exists.intro uMid (Exists.intro alphaMid (And.intro hn2.2.1 (reach_of_reachN hn2.2.2)))))

/-- Backward uniqueness for any deterministic well-formed block: two runs from the same
configuration reaching halting exits must end in the exact same configuration. -/
theorem det_reach_exit_unique {A : RankedAlphabet} {k P : Nat} {B : Block A k P} {base : Nat}
    (hdwf : B.DetWF base) (t : RankedTree A) {c0 c1 c2 : Config B.toNPWA t}
    (hr1 : Reach B.toNPWA t c0 c1) (h1 : c1.state = B.exitT \/ c1.state = B.exitF)
    (hr2 : Reach B.toNPWA t c0 c2) (h2 : c2.state = B.exitT \/ c2.state = B.exitF) : c1 = c2 := by
  have halt : forall c : Config B.toNPWA t, c.state = B.exitT \/ c.state = B.exitF ->
      IsHalting B.toNPWA t c := fun c hc =>
    Block.isHalting_of_noOutgoing t
      (by cases hc with | inl h => rw [h]; exact hdwf.1.2.1 | inr h => rw [h]; exact hdwf.1.2.2.1)
  exact reach_halting_unique (M := B.toNPWA) hdwf.2 t hr1 (halt c1 h1) hr2 (halt c2 h2)

/-! ### Universal Multi-Block Wiring Engine (`wireBlocks`) -/

/-- Source endpoint of a wiring edge inside `wireBlocks`. -/
inductive WireSrc (m : Nat) where
  -- Fresh wrapper entry state.
  | entryNode : WireSrc m
  -- Exit `b` (`true` = `exitT`, `false` = `exitF`) of sub-block `r`.
  | subExit (r : Fin m) (b : Bool) : WireSrc m
  deriving DecidableEq

/-- Target endpoint of a wiring edge inside `wireBlocks`. -/
inductive WireDst (m : Nat) where
  -- Fresh wrapper entry state.
  | entryNode : WireDst m
  -- Entry state of sub-block `r`.
  | subEntry (r : Fin m) : WireDst m
  -- Outer exit state (`true` = `exitT`, `false` = `exitF`).
  | outExit (b : Bool) : WireDst m
  deriving DecidableEq

/-- Prefix sum of state counts of sub-blocks `0, ..., r - 1`. -/
def blockOffset {A : RankedAlphabet} {k P m : Nat} (Bs : Fin m -> Block A k P) : Nat -> Nat
  | 0 => 0
  | r + 1 => if h : r < m then blockOffset Bs r + (Bs (Fin.mk r h)).numStates else blockOffset Bs r

/-- Monotonicity of `blockOffset`. -/
theorem blockOffset_mono {A : RankedAlphabet} {k P m : Nat} (Bs : Fin m -> Block A k P) :
    forall {r1 r2 : Nat}, r1 <= r2 -> blockOffset Bs r1 <= blockOffset Bs r2 := by
  intro r1 r2
  induction r2 with
  | zero => intro h; have h0 : r1 = 0 := by omega
            subst h0; exact Nat.le_refl 0
  | succ r2' ih =>
    intro h
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt =>
      have hle := ih (Nat.le_of_lt_succ hlt); dsimp only [blockOffset]
      by_cases hr : r2' < m
      . simp only [hr, dite_true]; omega
      . simp only [hr, dite_false]; exact hle

/-- Every sub-block `r` fits inside `[blockOffset Bs r.val, blockOffset Bs m)`. -/
theorem blockOffset_sub_le {A : RankedAlphabet} {k P m : Nat} (Bs : Fin m -> Block A k P) (r : Fin m) :
    blockOffset Bs r.val + (Bs r).numStates <= blockOffset Bs m := by
  have h1 : blockOffset Bs (r.val + 1) = blockOffset Bs r.val + (Bs r).numStates := by
    dsimp only [blockOffset]; simp only [r.isLt, dite_true]
  rw [<- h1]; exact blockOffset_mono Bs r.isLt

/-- Disjointness of sub-block intervals for `r1.val < r2.val`. -/
theorem blockOffset_sep {A : RankedAlphabet} {k P m : Nat}
    (Bs : Fin m -> Block A k P) {r1 r2 : Fin m} (hlt : r1.val < r2.val) :
    blockOffset Bs r1.val + (Bs r1).numStates <= blockOffset Bs r2.val := by
  have h1 : blockOffset Bs (r1.val + 1) = blockOffset Bs r1.val + (Bs r1).numStates := by
    dsimp only [blockOffset]; simp only [r1.isLt, dite_true]
  rw [<- h1]; exact blockOffset_mono Bs hlt

/-- State embedding of sub-block `r` into `Fin (blockOffset Bs m + 3)`. -/
def wireSubState {A : RankedAlphabet} {k P m : Nat}
    (Bs : Fin m -> Block A k P) (r : Fin m) (q : Fin (Bs r).numStates) : Fin (blockOffset Bs m + 3) :=
  Fin.mk (blockOffset Bs r.val + q.val) (by have := blockOffset_sub_le Bs r; omega)

/-- Concrete state index for a `WireSrc`. -/
def wireSrcState {A : RankedAlphabet} {k P m : Nat}
    (Bs : Fin m -> Block A k P) : WireSrc m -> Fin (blockOffset Bs m + 3)
  | .entryNode => Fin.mk (blockOffset Bs m) (by omega)
  | .subExit r true => wireSubState Bs r (Bs r).exitT
  | .subExit r false => wireSubState Bs r (Bs r).exitF

/-- Concrete state index for a `WireDst`. -/
def wireDstState {A : RankedAlphabet} {k P m : Nat}
    (Bs : Fin m -> Block A k P) : WireDst m -> Fin (blockOffset Bs m + 3)
  | .entryNode => Fin.mk (blockOffset Bs m) (by omega)
  | .subEntry r => wireSubState Bs r (Bs r).entry
  | .outExit true => Fin.mk (blockOffset Bs m + 1) (by omega)
  | .outExit false => Fin.mk (blockOffset Bs m + 2) (by omega)

/-- Universal finite-graph block wiring combinator. -/
def wireBlocks {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (m : Nat)
    (Bs : Fin m -> Block A k P) (wires : List (Prod (WireSrc m) (WireDst m))) : Block A k P :=
  Block.mk (blockOffset Bs m + 3)
    (Fin.mk (blockOffset Bs m) (by omega))
    (Fin.mk (blockOffset Bs m + 1) (by omega))
    (Fin.mk (blockOffset Bs m + 2) (by omega))
    ((List.finRange m).flatMap (fun r => mapInstrsState (wireSubState Bs r) (Bs r).instrs) ++
     wires.flatMap (fun e => nopInstrs P hA hk (wireSrcState Bs e.1) (wireDstState Bs e.2)))

/-- Sub-block embeddings are pairwise disjoint and individually injective. -/
theorem wireSubState_inj {A : RankedAlphabet} {k P m : Nat} (Bs : Fin m -> Block A k P)
    {r1 r2 : Fin m} {q1 : Fin (Bs r1).numStates} {q2 : Fin (Bs r2).numStates}
    (heq : wireSubState Bs r1 q1 = wireSubState Bs r2 q2) : r1 = r2 /\ q1.val = q2.val := by
  have hv := congrArg Fin.val heq; dsimp only [wireSubState] at hv
  cases Nat.lt_or_ge r1.val r2.val with
  | inl hlt => have := blockOffset_sep Bs hlt; have := q1.isLt; omega
  | inr hge =>
    cases Nat.lt_or_ge r2.val r1.val with
    | inl hgt => have := blockOffset_sep Bs hgt; have := q2.isLt; omega
    | inr hle => have hr : r1 = r2 := Fin.ext (Nat.le_antisymm hle hge); subst hr; exact And.intro rfl (by omega)

/-- `wireSrcState Bs` is injective whenever every sub-block has distinct exits. -/
theorem wireSrcState_inj {A : RankedAlphabet} {k P m : Nat}
    {Bs : Fin m -> Block A k P} (hdiff : forall r : Fin m, Not ((Bs r).exitT = (Bs r).exitF))
    {s1 s2 : WireSrc m} (heq : wireSrcState Bs s1 = wireSrcState Bs s2) : s1 = s2 := by
  cases s1 with
  | entryNode =>
    cases s2 with
    | entryNode => rfl
    | subExit r b =>
      have hv := congrArg Fin.val heq
      cases b with
      | false => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r; have :=
          (Bs r).exitF.isLt; omega
      | true => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r; have :=
          (Bs r).exitT.isLt; omega
  | subExit r1 b1 =>
    cases s2 with
    | entryNode =>
      have hv := congrArg Fin.val heq
      cases b1 with
      | false => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r1; have :=
          (Bs r1).exitF.isLt; omega
      | true => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r1; have :=
          (Bs r1).exitT.isLt; omega
    | subExit r2 b2 =>
      cases b1 with
      | false =>
        cases b2 with
        | false => cases wireSubState_inj Bs heq with | intro hr _ => subst hr; rfl
        | true => cases wireSubState_inj Bs heq with | intro hr hqv =>
            subst hr; exact False.elim (hdiff _ (Fin.ext hqv.symm))
      | true =>
        cases b2 with
        | false => cases wireSubState_inj Bs heq with | intro hr hqv =>
            subst hr; exact False.elim (hdiff _ (Fin.ext hqv))
        | true => cases wireSubState_inj Bs heq with | intro hr _ => subst hr; rfl

/-- Membership characterization for `(wireBlocks hA hk m Bs wires).instrs`. -/
theorem mem_wireBlocks_instrs {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bs : Fin m -> Block A k P)
    (wires : List (Prod (WireSrc m) (WireDst m)))
    (ins : PebInstr A k (blockOffset Bs m + 3) P) :
    Membership.mem (wireBlocks hA hk m Bs wires).instrs ins <->
      (Exists fun r : Fin m => Exists fun j : PebInstr A k (Bs r).numStates P =>
        Membership.mem (Bs r).instrs j /\ mapInstrState (wireSubState Bs r) j = ins) \/
      (Exists fun e : Prod (WireSrc m) (WireDst m) =>
        Membership.mem wires e /\
        Membership.mem (nopInstrs P hA hk (wireSrcState Bs e.1) (wireDstState Bs e.2)) ins) := by
  show Membership.mem
    ((List.finRange m).flatMap (fun r => mapInstrsState (wireSubState Bs r) (Bs r).instrs) ++
     wires.flatMap (fun e => nopInstrs P hA hk (wireSrcState Bs e.1) (wireDstState Bs e.2))) ins <-> _
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  . intro h; cases h with
    | inl hs => cases hs with | intro r hr => cases List.mem_map.mp hr.2 with | intro j hj =>
        exact Or.inl (Exists.intro r (Exists.intro j hj))
    | inr hw => exact Or.inr hw
  . intro h; cases h with
    | inl hs => cases hs with | intro r hr => cases hr with | intro j hj =>
        exact Or.inl (Exists.intro r (And.intro (List.mem_finRange r) (List.mem_map.mpr (Exists.intro j hj))))
    | inr hw => exact Or.inr hw

/-- `wireBlocks` preserves `WF` for arbitrary `wires`. -/
theorem wireBlocks_wf {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {Bs : Fin m -> Block A k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hwf : forall r : Fin m, (Bs r).WF base) : (wireBlocks hA hk m Bs wires).WF base := by
  have hne : Not ((wireBlocks hA hk m Bs wires).exitT = (wireBlocks hA hk m Bs wires).exitF) := fun h => by
    have hv := congrArg Fin.val h; dsimp only [wireBlocks] at hv; omega
  have hnoOut : forall (c : Nat) (hc : c < blockOffset Bs m + 3), blockOffset Bs m + 1 <= c ->
      (wireBlocks hA hk m Bs wires).NoOutgoing (Fin.mk c hc) := fun c hc hge ins hm hsrc => by
    cases (mem_wireBlocks_instrs hA hk Bs wires ins).mp hm with
    | inl hs => cases hs with | intro r hr => cases hr with | intro j hj =>
        have hsrc' : (mapInstrState (wireSubState Bs r) j).src = Fin.mk c hc := by rw [hj.2]; exact hsrc
        have hv := congrArg Fin.val hsrc'
        dsimp only [mapInstrState, wireSubState] at hv; have := blockOffset_sub_le Bs r; have := j.src.isLt; omega
    | inr hw => cases hw with | intro e he =>
        have hv := congrArg Fin.val ((mem_nopInstrs_props he.2 base).1.symm.trans hsrc)
        cases hs1 : e.1 with
        | entryNode => rw [hs1] at hv; dsimp only [wireSrcState] at hv; omega
        | subExit r b =>
          rw [hs1] at hv
          cases b with
          | false => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r; have :=
              (Bs r).exitF.isLt; omega
          | true => dsimp only [wireSrcState, wireSubState] at hv; have := blockOffset_sub_le Bs r; have :=
              (Bs r).exitT.isLt; omega
  refine And.intro hne (And.intro (hnoOut _ _ (by omega)) (And.intro (hnoOut _ _ (by omega)) fun ins hm => ?_))
  cases (mem_wireBlocks_instrs hA hk Bs wires ins).mp hm with
  | inl hs => cases hs with | intro r hr => cases hr with | intro j hj => rw [<- hj.2]; exact (hwf r).2.2.2 j hj.1
  | inr hw => cases hw with | intro e he => exact (mem_nopInstrs_props he.2 base).2

/-- `wireBlocks` preserves `DetWF` whenever all sub-blocks are `DetWF` and wire sources are `Nodup`. -/
theorem wireBlocks_detWF {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {Bs : Fin m -> Block A k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat}
    (hdwf : forall r : Fin m, (Bs r).DetWF base) (hnodup : (wires.map Prod.fst).Nodup) :
    (wireBlocks hA hk m Bs wires).DetWF base := by
  refine And.intro (wireBlocks_wf hA hk (fun r => (hdwf r).1)) ?_
  have hsubNotWire : forall (r : Fin m) (j : PebInstr A k (Bs r).numStates P) (e : Prod (WireSrc m) (WireDst m)),
      Membership.mem (Bs r).instrs j -> Not (wireSubState Bs r j.src = wireSrcState Bs e.1) := fun r j e hj heq => by
    cases hs : e.1 with
    | entryNode =>
      rw [hs] at heq; have hv := congrArg Fin.val heq
      dsimp only [wireSubState, wireSrcState] at hv
      have := blockOffset_sub_le Bs r; have := j.src.isLt; omega
    | subExit r' b =>
      rw [hs] at heq; cases b with
      | true => cases wireSubState_inj Bs heq with | intro hr hqv => subst hr; exact (hdwf r).1.2.1 j hj (Fin.ext hqv)
      | false => cases wireSubState_inj Bs heq with | intro hr hqv =>
          subst hr; exact (hdwf r).1.2.2.1 j hj (Fin.ext hqv)
  have hmemEdgeEq : forall {e1 e2 : Prod (WireSrc m) (WireDst m)},
      Membership.mem wires e1 -> Membership.mem wires e2 -> e1.1 = e2.1 -> e1 = e2 := by
    intro e1 e2 m1 m2 hfst
    induction wires with
    | nil => cases m1
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      cases List.mem_cons.mp m1 with
      | inl h1 => subst h1; cases List.mem_cons.mp m2 with
        | inl h2 => exact h2.symm
        | inr h2 => exact False.elim (hnodup.1 (List.mem_map.mpr (Exists.intro e2 (And.intro h2 hfst.symm))))
      | inr h1 => cases List.mem_cons.mp m2 with
        | inl h2 => subst h2; exact False.elim (hnodup.1 (List.mem_map.mpr (Exists.intro e1 (And.intro h1 hfst))))
        | inr h2 => exact ih hnodup.2 h1 h2
  intro i1 i2 hm1 hm2 hsrc hne
  cases (mem_wireBlocks_instrs hA hk Bs wires i1).mp hm1 with
  | inl hs1 => cases hs1 with | intro r1 hr1 => cases hr1 with | intro j1 hj1 =>
      cases (mem_wireBlocks_instrs hA hk Bs wires i2).mp hm2 with
      | inl hs2 => cases hs2 with | intro r2 hr2 => cases hr2 with | intro j2 hj2 =>
          have hsrc' : wireSubState Bs r1 j1.src = wireSubState Bs r2 j2.src := by
            have h1 : (mapInstrState (wireSubState Bs r1) j1).src = (mapInstrState (wireSubState Bs r2) j2).src := by
              rw [hj1.2, hj2.2]; exact hsrc
            exact h1
          cases wireSubState_inj Bs hsrc' with | intro hr hqv =>
            subst hr
            have hcomp := (hdwf r1).2 j1 j2 hj1.1 hj2.1 (Fin.ext hqv) (fun h => hne (by rw [<- hj1.2, <- hj2.2, h]))
            rw [<- hj1.2, <- hj2.2]; exact hcomp
      | inr hw2 => cases hw2 with | intro e2 he2 =>
          rw [<- hj1.2] at hsrc; exact False.elim
            (hsubNotWire r1 j1 e2 hj1.1 (hsrc.trans (mem_nopInstrs_props he2.2 base).1))
  | inr hw1 => cases hw1 with | intro e1 he1 =>
      have hs1 := (mem_nopInstrs_props he1.2 base).1
      cases (mem_wireBlocks_instrs hA hk Bs wires i2).mp hm2 with
      | inl hs2 => cases hs2 with | intro r2 hr2 => cases hr2 with | intro j2 hj2 =>
          rw [<- hj2.2] at hsrc; exact False.elim (hsubNotWire r2 j2 e1 hj2.1 (hsrc.symm.trans hs1))
      | inr hw2 => cases hw2 with | intro e2 he2 =>
          have hs2 := (mem_nopInstrs_props he2.2 base).1
          have heEq := hmemEdgeEq he1.1 he2.1
            (wireSrcState_inj (fun r => (hdwf r).1.1) (hs1.symm.trans (hsrc.trans hs2)))
          subst heEq; exact isDetList_nopInstrs P hA hk _ _ i1 i2 he1.2 he2.2 hsrc hne

/-- Forward lifting of `Reach` from sub-block `r` into `wireBlocks`. -/
theorem wireBlocks_embed {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bs : Fin m -> Block A k P)
    (wires : List (Prod (WireSrc m) (WireDst m))) (r : Fin m)
    (t : RankedTree A) {c1 c2 : Config (Bs r).toNPWA t} (hr : Reach (Bs r).toNPWA t c1 c2) :
    Reach (wireBlocks hA hk m Bs wires).toNPWA t
      (mapConfigState (wireSubState Bs r) c1) (mapConfigState (wireSubState Bs r) c2) :=
  reach_of_embed (wireSubState Bs r) (fun ins hm =>
    (mem_wireBlocks_instrs hA hk Bs wires _).mpr (Or.inl (Exists.intro r (Exists.intro ins (And.intro hm rfl))))) t hr

/-- Single wiring step across an edge `(s, d)` present in `wires`. -/
theorem wireBlocks_wireStep {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bs : Fin m -> Block A k P)
    (wires : List (Prod (WireSrc m) (WireDst m)))
    (s : WireSrc m) (d : WireDst m) (hm : Membership.mem wires (Prod.mk s d))
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    Step (wireBlocks hA hk m Bs wires).toNPWA t
      (Config.mk (wireSrcState Bs s) u alpha) (Config.mk (wireDstState Bs d) u alpha) :=
  step_of_nopInstrs hA hk (M := (wireBlocks hA hk m Bs wires).toNPWA)
    (src := wireSrcState Bs s) (dst := wireDstState Bs d)
    (fun ins hi => (mem_wireBlocks_instrs hA hk Bs wires ins).mpr
      (Or.inr (Exists.intro (Prod.mk s d) (And.intro hm hi))))
    t u alpha

/-- Every sub-block `r` forms a `ClosedSlice` inside `wireBlocks`. -/
theorem wireBlocks_closedSlice {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bs : Fin m -> Block A k P)
    (wires : List (Prod (WireSrc m) (WireDst m))) (r : Fin m) :
    ClosedSlice (wireBlocks hA hk m Bs wires) (Bs r) (wireSubState Bs r) := by
  refine And.intro (fun _ _ hxy => Fin.ext (wireSubState_inj Bs hxy).2) (fun q ins hnt hnf hm hsrc => ?_)
  cases (mem_wireBlocks_instrs hA hk Bs wires ins).mp hm with
  | inl hs => cases hs with | intro r' hr' => cases hr' with | intro j hj =>
      have hsrc' : wireSubState Bs r' j.src = wireSubState Bs r q := by
        have h1 : (mapInstrState (wireSubState Bs r') j).src = wireSubState Bs r q := by rw [hj.2]; exact hsrc
        exact h1
      cases wireSubState_inj Bs hsrc' with | intro hrr _ =>
        subst hrr; exact Exists.intro j (And.intro hj.1 hj.2.symm)
  | inr hw => cases hw with | intro e he =>
      have hEq := (mem_nopInstrs_props he.2 0).1.symm.trans hsrc
      cases hs1 : e.1 with
      | entryNode =>
        rw [hs1] at hEq; have hv := congrArg Fin.val hEq
        dsimp only [wireSrcState, wireSubState] at hv
        have := blockOffset_sub_le Bs r; have := q.isLt; omega
      | subExit r' b =>
        rw [hs1] at hEq; cases b with
        | true => cases wireSubState_inj Bs hEq with | intro hrr hqv =>
            subst hrr; exact False.elim (hnt (Fin.ext hqv.symm))
        | false => cases wireSubState_inj Bs hEq with | intro hrr hqv =>
            subst hrr; exact False.elim (hnf (Fin.ext hqv.symm))

/-- Inversion of any outgoing step from a wire source `wireSrcState Bs s` inside `wireBlocks`. -/
theorem wireBlocks_step_from_src_inv {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {Bs : Fin m -> Block A k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat} (hwf : forall r : Fin m, (Bs r).WF base)
    {t : RankedTree A} {s : WireSrc m} {u : Fin k -> Node t} {alpha : PebStack t P}
    {c2 : Config (wireBlocks hA hk m Bs wires).toNPWA t}
    (hst : Step (wireBlocks hA hk m Bs wires).toNPWA t (Config.mk (wireSrcState Bs s) u alpha) c2) :
    Exists fun d : WireDst m => Membership.mem wires (Prod.mk s d) /\ c2 = Config.mk (wireDstState Bs d) u alpha := by
  cases hst with | intro ins hins =>
    cases (mem_wireBlocks_instrs hA hk Bs wires ins).mp hins.1 with
    | inl hs => cases hs with | intro r hr => cases hr with | intro j hj =>
        have hEq : wireSrcState Bs s = wireSubState Bs r j.src := by have := hins.2.1; rw [<- hj.2] at this; exact this
        cases s with
        | entryNode => have hv := congrArg Fin.val hEq; dsimp only [wireSrcState, wireSubState] at hv; have :=
            blockOffset_sub_le Bs r; have := j.src.isLt; omega
        | subExit r' b => cases b with
          | true => cases wireSubState_inj Bs hEq.symm with | intro hrr hqv =>
              subst hrr; exact False.elim ((hwf r).2.1 j hj.1 (Fin.ext hqv))
          | false => cases wireSubState_inj Bs hEq.symm with | intro hrr hqv =>
              subst hrr; exact False.elim ((hwf r).2.2.1 j hj.1 (Fin.ext hqv))
    | inr hw => cases hw with | intro e he =>
        have hinv := stepInstr_nopInstrs_inv hA hk he.2 hins.2
        have hsEq : s = e.1 := wireSrcState_inj (fun r => (hwf r).1) hinv.1
        cases e with | mk es ed => dsimp only at hsEq; subst hsEq; exact Exists.intro ed (And.intro he.1 hinv.2)

/-! ### Injective Pebble Remapping (`remapPebbles`) -/

/-- Remap pebble identifiers inside a `PebTest` along `f`. -/
def mapPebTest {A : RankedAlphabet} {k P1 P2 : Nat} (f : Fin P1 -> Fin P2) : PebTest A k P1 -> PebTest A k P2
  | .lab i s => .lab i s | .peb i x => .peb i (f x) | .chno i j => .chno i j

/-- Remap pebble identifiers inside a `PebOp` along `f`. -/
def mapPebOp {A : RankedAlphabet} {k P1 P2 : Nat} (f : Fin P1 -> Fin P2) : PebOp A k P1 -> PebOp A k P2
  | .up i => .up i | .down i j => .down i j | .drop i x => .drop i (f x) | .retrieve x => .retrieve (f x)

/-- Remap pebble identifiers inside a `PebLabel` along `f`. -/
def mapPebLabel {A : RankedAlphabet} {k P1 P2 : Nat} (f : Fin P1 -> Fin P2) : PebLabel A k P1 -> PebLabel A k P2
  | .op o => .op (mapPebOp f o) | .posTest t => .posTest (mapPebTest f t) | .negTest t => .negTest (mapPebTest f t)

/-- Remap pebble identifiers inside a `PebInstr` along `f`. -/
def mapPebInstr {A : RankedAlphabet} {k Q P1 P2 : Nat} (f : Fin P1 -> Fin P2) (ins : PebInstr A k Q P1) :
    PebInstr A k Q P2 := PebInstr.mk ins.src (mapPebLabel f ins.lbl) ins.dst

/-- Remap pebble identifiers across an entire `Block`. -/
def remapPebbles {A : RankedAlphabet} {k P1 P2 : Nat} (f : Fin P1 -> Fin P2) (B : Block A k P1) : Block A k P2 :=
  Block.mk B.numStates B.entry B.exitT B.exitF (B.instrs.map (mapPebInstr f))

/-- `remapPebbles` preserves `WF` whenever `f` maps `>= b1` into `>= b2`. -/
theorem remapPebbles_wf {A : RankedAlphabet} {k P1 P2 : Nat} {f : Fin P1 -> Fin P2} {b1 b2 : Nat}
    (hf : forall x : Fin P1, b1 <= x.val -> b2 <= (f x).val) {B : Block A k P1} (hwf : B.WF b1) :
    (remapPebbles f B).WF b2 := by
  refine And.intro hwf.1 (And.intro ?_ (And.intro ?_ ?_))
  . intro ins hm; cases List.mem_map.mp hm with | intro j hj => rw [<- hj.2]; exact hwf.2.1 j hj.1
  . intro ins hm; cases List.mem_map.mp hm with | intro j hj => rw [<- hj.2]; exact hwf.2.2.1 j hj.1
  . intro ins hm
    cases List.mem_map.mp hm with | intro j hj =>
      have hjc := hwf.2.2.2 j hj.1; rw [<- hj.2]; dsimp only [mapPebInstr]
      cases hl : j.lbl with
      | op o => rw [hl] at hjc; cases o with
        | up _ | down _ _ => trivial
        | drop _ x | retrieve x => dsimp only [mapPebLabel, mapPebOp]; exact hf x hjc
      | posTest _ | negTest _ => trivial

/-- `remapPebbles` preserves `DetWF`. -/
theorem remapPebbles_detWF {A : RankedAlphabet} {k P1 P2 : Nat} {f : Fin P1 -> Fin P2} {b1 b2 : Nat}
    (hf : forall x : Fin P1, b1 <= x.val -> b2 <= (f x).val) {B : Block A k P1} (hdwf : B.DetWF b1) :
    (remapPebbles f B).DetWF b2 := by
  refine And.intro (remapPebbles_wf hf hdwf.1) (fun i1 i2 hm1 hm2 hsrc hne => ?_)
  cases List.mem_map.mp hm1 with | intro j1 hj1 => cases List.mem_map.mp hm2 with | intro j2 hj2 =>
    have hcomp := hdwf.2 j1 j2 hj1.1 hj2.1 (by rw [<- hj1.2, <- hj2.2] at hsrc; exact hsrc)
      (fun h => hne (by rw [<- hj1.2, <- hj2.2, h]))
    rw [<- hj1.2, <- hj2.2]
    cases l1 : j1.lbl <;> cases l2 : j2.lbl <;>
      simp only [l1, l2, PebLabel.IsComplement, mapPebInstr, mapPebLabel] at hcomp |-
    . rw [hcomp]
    . rw [hcomp]

/-- Map a pebble stack prefix through `f`. -/
def mapStackPeb {A : RankedAlphabet} {t : RankedTree A} {P1 P2 : Nat}
    (f : Fin P1 -> Fin P2) (gamma : PebStack t P1) : PebStack t P2 :=
  gamma.map (fun p => Prod.mk (f p.1) p.2)

/-- All pebbles in `gamma` have identifier `>= base`. -/
def StackAbove {A : RankedAlphabet} {t : RankedTree A} {P : Nat} (base : Nat) (gamma : PebStack t P) : Prop :=
  forall p : Fin P, forall w : Node t, Membership.mem gamma (Prod.mk p w) -> base <= p.val

/-- Ambient stack compatibility between `alpha1` (`< base`) and `beta` under injective `f`. -/
def StackCompat {A : RankedAlphabet} {t : RankedTree A} {P1 P2 : Nat}
    (base : Nat) (f : Fin P1 -> Fin P2) (alpha1 : PebStack t P1) (beta : PebStack t P2) : Prop :=
  (forall x y : Fin P1, f x = f y -> x = y) /\ StackBounded base alpha1 /\
  (forall x : Fin P1, x.val < base -> forall w : Node t,
    Membership.mem alpha1 (Prod.mk x w) <-> Membership.mem beta (Prod.mk (f x) w)) /\
  (forall x : Fin P1, base <= x.val -> Not (Membership.mem (beta.map Prod.fst) (f x)))

/-- Evaluation of `mapPebTest f` agrees between `gamma ++ alpha1` and `mapStackPeb f gamma ++ beta`. -/
theorem evalTest_remap {A : RankedAlphabet} {t : RankedTree A} {k P1 P2 : Nat}
    {base : Nat} {f : Fin P1 -> Fin P2} {alpha1 : PebStack t P1} {beta : PebStack t P2}
    (hcmp : StackCompat base f alpha1 beta) {gamma : PebStack t P1} (hg : StackAbove base gamma)
    (u : Fin k -> Node t) (tst : PebTest A k P1) :
    evalTest t u (mapStackPeb f gamma ++ beta) (mapPebTest f tst) <-> evalTest t u (gamma ++ alpha1) tst := by
  cases tst with
  | lab _ _ | chno _ _ => exact Iff.rfl
  | peb i x =>
    simp only [mapPebTest, evalTest, List.mem_append]
    by_cases hx : x.val < base
    . constructor
      . intro h; cases h with
        | inl hm => cases List.mem_map.mp hm with | intro pair hp =>
            have hge := hg pair.1 pair.2 hp.1; rw [hcmp.1 _ _ (Prod.mk.inj hp.2).1] at hge; omega
        | inr hb => exact Or.inr ((hcmp.2.2.1 x hx (u i)).mpr hb)
      . intro h; cases h with
        | inl hm => have := hg x (u i) hm; omega
        | inr ha => exact Or.inr ((hcmp.2.2.1 x hx (u i)).mp ha)
    . constructor
      . intro h; cases h with
        | inl hm => cases List.mem_map.mp hm with | intro pair hp =>
            have h1 := hcmp.1 _ _ (Prod.mk.inj hp.2).1; have h2 := (Prod.mk.inj hp.2).2
            exact Or.inl (by rw [<- h1, <- h2]; exact hp.1)
        | inr hb => exact False.elim (hcmp.2.2.2 x (by omega)
            (List.mem_map.mpr (Exists.intro (Prod.mk (f x) (u i)) (And.intro hb rfl))))
      . intro h; cases h with
        | inl hm => exact Or.inl (List.mem_map.mpr (Exists.intro (Prod.mk x (u i)) (And.intro hm rfl)))
        | inr ha => have := hcmp.2.1 x (u i) ha; omega

/-- Key-presence equivalence for `base <= x.val` under `StackCompat`. -/
theorem mem_fst_remap_iff {A : RankedAlphabet} {t : RankedTree A} {P1 P2 : Nat}
    {base : Nat} {f : Fin P1 -> Fin P2} {alpha1 : PebStack t P1} {beta : PebStack t P2}
    (hcmp : StackCompat base f alpha1 beta) {gamma : PebStack t P1} {x : Fin P1} (hx : base <= x.val) :
    Membership.mem ((mapStackPeb f gamma ++ beta).map Prod.fst) (f x) <->
      Membership.mem ((gamma ++ alpha1).map Prod.fst) x := by
  simp only [List.map_append, List.mem_append, List.mem_map]
  constructor
  . intro h; cases h with
    | inl hm => cases hm with | intro pair hp => cases List.mem_map.mp hp.1 with | intro q hq =>
        exact Or.inl (Exists.intro q (And.intro hq.1 (hcmp.1 _ _ (by rw [<- hq.2] at hp; exact hp.2))))
    | inr hb => exact False.elim (hcmp.2.2.2 x hx (List.mem_map.mpr hb))
  . intro h; cases h with
    | inl hm => cases hm with | intro q hq =>
        exact Or.inl (Exists.intro (Prod.mk (f q.1) q.2)
          (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq.1 rfl))) (congrArg f hq.2)))
    | inr ha => cases ha with | intro q hq => have := hcmp.2.1 q.1 q.2 hq.1; rw [hq.2] at this; omega

/-- Single-step forward correspondence for `remapPebbles`. -/
theorem step_remap_fwd {A : RankedAlphabet} {k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : Block A k P1} (hcl : B.BaseClean base) (t : RankedTree A)
    {alpha1 : PebStack t P1} {beta : PebStack t P2} (hcmp : StackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {g1 : PebStack t P1}
      (hg1 : StackAbove base g1) {s2 : PebStack t P1}
    (hst : Step B.toNPWA t (Config.mk q1 u1 (g1 ++ alpha1)) (Config.mk q2 u2 s2)) :
    Exists fun g2 : PebStack t P1 => StackAbove base g2 /\ s2 = g2 ++ alpha1 /\
      Step (remapPebbles f B).toNPWA t (Config.mk q1 u1 (mapStackPeb f g1 ++ beta))
        (Config.mk q2 u2 (mapStackPeb f g2 ++ beta)) := by
  cases hst with | intro ins hins =>
    have hinsClean := hcl ins hins.1
    have hinsR : Membership.mem (remapPebbles f B).instrs (mapPebInstr f ins) :=
      List.mem_map.mpr (Exists.intro ins (And.intro hins.1 rfl))
    have hsrc := hins.2.1; have hdst := hins.2.2.1; have hb := hins.2.2.2
    cases ins with | mk isrc ilbl idst =>
      dsimp only at hsrc hdst hb hinsClean
      cases ilbl with
      | op o => cases o with
        | up i =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
        | down i j =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
        | drop i x =>
          have hg2 : StackAbove base (Prod.mk x (u1 i) :: g1) := fun p w hm => by
            cases List.mem_cons.mp hm with | inl hh => rw [(Prod.mk.inj hh).1]; exact hinsClean | inr ht =>
              exact hg1 p w ht
          refine Exists.intro (Prod.mk x (u1 i) :: g1)
            (And.intro hg2 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro (fun h => hb.1 ((mem_fst_remap_iff hcmp hinsClean).mp h)) (And.intro hb.2.1 rfl)))
        | retrieve x =>
          cases hb.2 with | intro w hw =>
            cases g1 with
            | nil => rw [List.nil_append] at hw; have := hcmp.2.1 x w (by rw [hw]; exact List.Mem.head _); omega
            | cons hd tl =>
              rw [List.cons_append] at hw
              have hhd : hd = Prod.mk x w := (List.cons.inj hw).1
              have htl : s2 = tl ++ alpha1 := (List.cons.inj hw).2.symm
              refine Exists.intro tl (And.intro (fun p v hm => hg1 p v (List.Mem.tail _ hm))
                (And.intro htl (Exists.intro _ (And.intro hinsR ?_))))
              exact And.intro hsrc (And.intro hdst (And.intro hb.1 (Exists.intro w (by rw [hhd]; rfl))))
      | posTest tst =>
        refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
        exact And.intro hsrc (And.intro hdst (And.intro ((evalTest_remap hcmp hg1 u1 tst).mpr hb.1)
          (And.intro hb.2.1 rfl)))
      | negTest tst =>
        refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hinsR ?_))))
        exact And.intro hsrc (And.intro hdst (And.intro (fun h => hb.1 ((evalTest_remap hcmp hg1 u1 tst).mp h))
          (And.intro hb.2.1 rfl)))

/-- Single-step backward correspondence for `remapPebbles`. -/
theorem step_remap_bwd {A : RankedAlphabet} {k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : Block A k P1} (hcl : B.BaseClean base) (t : RankedTree A)
    {alpha1 : PebStack t P1} {beta : PebStack t P2} (hcmp : StackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {g1 : PebStack t P1}
      (hg1 : StackAbove base g1) {s2 : PebStack t P2}
    (hst : Step (remapPebbles f B).toNPWA t (Config.mk q1 u1 (mapStackPeb f g1 ++ beta)) (Config.mk q2 u2 s2)) :
    Exists fun g2 : PebStack t P1 => StackAbove base g2 /\ s2 = mapStackPeb f g2 ++ beta /\
      Step B.toNPWA t (Config.mk q1 u1 (g1 ++ alpha1)) (Config.mk q2 u2 (g2 ++ alpha1)) := by
  cases hst with | intro insR hinsR =>
    cases List.mem_map.mp hinsR.1 with | intro ins hins =>
      have hinsClean := hcl ins hins.1
      have h2 := hinsR.2; rw [<- hins.2] at h2
      cases ins with | mk isrc ilbl idst =>
        have hsrc := h2.1; have hdst := h2.2.1; have hb := h2.2.2
        dsimp only [mapPebInstr] at hsrc hdst hb hinsClean
        cases ilbl with
        | op o => cases o with
          | up i =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
          | down i j =>
            refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst (And.intro hb.1 (And.intro hb.2.1 rfl)))
          | drop i x =>
            have hg2 : StackAbove base (Prod.mk x (u1 i) :: g1) := fun p w hm => by
              cases List.mem_cons.mp hm with | inl hh => rw [(Prod.mk.inj hh).1]; exact hinsClean | inr ht =>
                exact hg1 p w ht
            refine Exists.intro (Prod.mk x (u1 i) :: g1)
              (And.intro hg2 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
            exact And.intro hsrc (And.intro hdst
              (And.intro (fun h => hb.1 ((mem_fst_remap_iff hcmp hinsClean).mpr h)) (And.intro hb.2.1 rfl)))
          | retrieve x =>
            cases hb.2 with | intro w hw =>
              cases g1 with
              | nil =>
                rw [mapStackPeb, List.map_nil, List.nil_append] at hw
                exact False.elim (hcmp.2.2.2 x hinsClean
                  (List.mem_map.mpr (Exists.intro (Prod.mk (f x) w)
                    (And.intro (by rw [hw]; exact List.Mem.head _) rfl))))
              | cons hd tl =>
                rw [mapStackPeb, List.map_cons, List.cons_append] at hw
                have hdx : hd.1 = x := hcmp.1 _ _ (Prod.mk.inj (List.cons.inj hw).1).1
                have hdw : hd.2 = w := (Prod.mk.inj (List.cons.inj hw).1).2
                have htl : s2 = mapStackPeb f tl ++ beta := (List.cons.inj hw).2.symm
                refine Exists.intro tl (And.intro (fun p v hm => hg1 p v (List.Mem.tail _ hm))
                  (And.intro htl (Exists.intro _ (And.intro hins.1 ?_))))
                refine And.intro hsrc (And.intro hdst (And.intro hb.1 (Exists.intro w ?_)))
                cases hd with | mk p v => dsimp only at hdx hdw; subst hdx; subst hdw; rfl
        | posTest tst =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro ((evalTest_remap hcmp hg1 u1 tst).mp hb.1) (And.intro hb.2.1 rfl)))
        | negTest tst =>
          refine Exists.intro g1 (And.intro hg1 (And.intro hb.2.2 (Exists.intro _ (And.intro hins.1 ?_))))
          exact And.intro hsrc (And.intro hdst
            (And.intro (fun h => hb.1 ((evalTest_remap hcmp hg1 u1 tst).mpr h)) (And.intro hb.2.1 rfl)))

/-- Forward multi-step simulation of `remapPebbles` for stack-preserving runs. -/
theorem remapPebbles_reach {A : RankedAlphabet} {k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : Block A k P1} (hcl : B.BaseClean base) (t : RankedTree A)
    {alpha1 : PebStack t P1} {beta : PebStack t P2} (hcmp : StackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Node t}
    (hr : Reach B.toNPWA t (Config.mk q1 u1 alpha1) (Config.mk q2 u2 alpha1)) :
    Reach (remapPebbles f B).toNPWA t (Config.mk q1 u1 beta) (Config.mk q2 u2 beta) := by
  have haux : forall {c1 c2 : Config B.toNPWA t}, Reach B.toNPWA t c1 c2 ->
      forall g1, StackAbove base g1 -> c1.stack = g1 ++ alpha1 ->
        Exists fun g2 => StackAbove base g2 /\ c2.stack = g2 ++ alpha1 /\
          Reach (remapPebbles f B).toNPWA t (Config.mk c1.state c1.heads (mapStackPeb f g1 ++ beta))
            (Config.mk c2.state c2.heads (mapStackPeb f g2 ++ beta)) := by
    intro c1 c2 hrun; induction hrun with
    | refl _ => intro g1 hg1 hs1; exact Exists.intro g1 (And.intro hg1 (And.intro hs1 (RTC.refl _)))
    | @step cA cB _ hst _ ih =>
      intro g1 hg1 hs1; cases cA with | mk _ _ _ => cases cB with | mk _ _ _ =>
        dsimp only at hs1; subst hs1
        cases step_remap_fwd hcl t hcmp hg1 hst with | intro gM hgM =>
          cases ih gM hgM.1 hgM.2.1 with | intro g2 hg2 =>
            exact Exists.intro g2 (And.intro hg2.1 (And.intro hg2.2.1 (RTC.step hgM.2.2 hg2.2.2)))
  cases haux hr [] (fun _ _ hm => by cases hm) rfl with | intro g2 hg2 =>
    cases g2 with | nil => exact hg2.2.2 | cons _ _ =>
      have hl := congrArg List.length hg2.2.1; simp only [List.length_cons, List.length_append] at hl; omega

/-- Backward multi-step simulation of `remapPebbles`. -/
theorem remapPebbles_reach_inv {A : RankedAlphabet} {k P1 P2 : Nat} {base : Nat} {f : Fin P1 -> Fin P2}
    {B : Block A k P1} (hcl : B.BaseClean base) (t : RankedTree A)
    {alpha1 : PebStack t P1} {beta : PebStack t P2} (hcmp : StackCompat base f alpha1 beta)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {beta' : PebStack t P2}
    (hr : Reach (remapPebbles f B).toNPWA t (Config.mk q1 u1 beta) (Config.mk q2 u2 beta')) :
    Exists fun g2 : PebStack t P1 => beta' = mapStackPeb f g2 ++ beta /\
      Reach B.toNPWA t (Config.mk q1 u1 alpha1) (Config.mk q2 u2 (g2 ++ alpha1)) := by
  have haux : forall {c1 c2 : Config (remapPebbles f B).toNPWA t}, Reach (remapPebbles f B).toNPWA t c1 c2 ->
      forall g1, StackAbove base g1 -> c1.stack = mapStackPeb f g1 ++ beta ->
        Exists fun g2 => StackAbove base g2 /\ c2.stack = mapStackPeb f g2 ++ beta /\
          Reach B.toNPWA t (Config.mk c1.state c1.heads (g1 ++ alpha1))
            (Config.mk c2.state c2.heads (g2 ++ alpha1)) := by
    intro c1 c2 hrun; induction hrun with
    | refl _ => intro g1 hg1 hs1; exact Exists.intro g1 (And.intro hg1 (And.intro hs1 (RTC.refl _)))
    | @step cA cB _ hst _ ih =>
      intro g1 hg1 hs1; cases cA with | mk _ _ _ => cases cB with | mk _ _ _ =>
        dsimp only at hs1; subst hs1
        cases step_remap_bwd hcl t hcmp hg1 hst with | intro gM hgM =>
          cases ih gM hgM.1 hgM.2.1 with | intro g2 hg2 =>
            exact Exists.intro g2 (And.intro hg2.1 (And.intro hg2.2.1 (RTC.step hgM.2.2 hg2.2.2)))
  cases haux hr [] (fun _ _ hm => by cases hm) rfl with | intro g2 hg2 =>
    exact Exists.intro g2 (And.intro hg2.2.1 hg2.2.2)

/-! ### Primitive Blocks and Structured Combinators -/

/-- Constant-output block (zero steps, immediately at `exitT` if `b = true` else `exitF`). -/
def blockConst {A : RankedAlphabet} {k P : Nat} (b : Bool) : Block A k P :=
  Block.mk 2 (if b then Fin.mk 0 (by decide) else Fin.mk 1 (by decide))
    (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) []

/-- `blockConst b` is deterministically well-formed above any `base`. -/
theorem blockConst_detWF {A : RankedAlphabet} {k P : Nat} (b : Bool) (base : Nat) :
    (blockConst (A := A) (k := k) (P := P) b).DetWF base :=
  And.intro (And.intro (fun h => by cases h) (And.intro (fun _ hm => by cases hm)
    (And.intro (fun _ hm => by cases hm) (fun _ hm => by cases hm)))) (fun _ _ hm => by cases hm)

/-- Single-operation block: executes `o` and exits at `exitT`. -/
def blockOp {A : RankedAlphabet} {k P : Nat} (o : PebOp A k P) : Block A k P :=
  Block.mk 3 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide))
    [PebInstr.mk (Fin.mk 0 (by decide)) (.op o) (Fin.mk 1 (by decide))]

/-- `blockOp o` is deterministically well-formed whenever `o` respects `base`. -/
theorem blockOp_detWF {A : RankedAlphabet} {k P : Nat} (o : PebOp A k P) (base : Nat)
    (hc : match o with | .drop _ x => base <= x.val | .retrieve x => base <= x.val | _ => True) :
    (blockOp o).DetWF base := by
  refine And.intro (And.intro (fun h => by cases h) (And.intro ?_ (And.intro ?_ ?_))) ?_
  . intro ins hm; cases hm with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with | head => intro h; cases h | tail _ h => cases h
  . intro ins hm; cases hm with | head => cases o <;> exact hc | tail _ h => cases h
  . intro i1 i2 h1 h2 _ hne
    cases h1 with
    | head => cases h2 with | head => exact absurd rfl hne | tail _ h => cases h
    | tail _ h => cases h

/-- Execution helpers for `blockOp` (`up`, `down`, `drop`, `retrieve`). -/
theorem blockOp_reach_up {A : RankedAlphabet} {k P : Nat} (i : Fin k) (t : RankedTree A)
    (u : Fin k -> Node t) (alpha : PebStack t P) {par : Node t} (hp : parentNode? t (u i) = some par) :
    Reach (blockOp (P := P) (PebOp.up (A := A) i)).toNPWA t
      (Config.mk (blockOp (P := P) (PebOp.up (A := A) i)).entry u alpha)
      (Config.mk (blockOp (P := P) (PebOp.up (A := A) i)).exitT (updateHead u i par) alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl
    (And.intro (by simp [updateHead, hp]) (And.intro (fun h hh => by simp [updateHead, hh]) rfl))))))

/-- Execution helper for `blockOp (.down i j)`. -/
theorem blockOp_reach_down {A : RankedAlphabet} {k P : Nat} (i : Fin k) (j : Fin A.maxRank)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) {ch : Node t}
    (hc : childNode? t (u i) j = some ch) :
    Reach (blockOp (P := P) (PebOp.down (A := A) i j)).toNPWA t
      (Config.mk (blockOp (P := P) (PebOp.down (A := A) i j)).entry u alpha)
      (Config.mk (blockOp (P := P) (PebOp.down (A := A) i j)).exitT (updateHead u i ch) alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl
    (And.intro (by simp [updateHead, hc]) (And.intro (fun h hh => by simp [updateHead, hh]) rfl))))))

/-- Execution helper for `blockOp (.drop i x)`. -/
theorem blockOp_reach_drop {A : RankedAlphabet} {k P : Nat} (i : Fin k) (x : Fin P)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P)
    (hnot : Not (Membership.mem (alpha.map Prod.fst) x)) :
    Reach (blockOp (PebOp.drop (A := A) i x)).toNPWA t
      (Config.mk (blockOp (PebOp.drop (A := A) i x)).entry u alpha)
      (Config.mk (blockOp (PebOp.drop (A := A) i x)).exitT u (Prod.mk x (u i) :: alpha)) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro hnot (And.intro rfl rfl))))))

/-- Execution helper for `blockOp (.retrieve x)`. -/
theorem blockOp_reach_retrieve {A : RankedAlphabet} {k P : Nat} (x : Fin P)
    (t : RankedTree A) (u : Fin k -> Node t) (w : Node t) (alpha : PebStack t P) :
    Reach (blockOp (k := k) (PebOp.retrieve (A := A) (k := k) x)).toNPWA t
      (Config.mk (blockOp (k := k) (PebOp.retrieve (A := A) (k := k) x)).entry u (Prod.mk x w :: alpha))
      (Config.mk (blockOp (k := k) (PebOp.retrieve (A := A) (k := k) x)).exitT u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro w rfl))))))

/-- Single-test block: exits at `exitT` if `tst` holds and at `exitF` otherwise. -/
def blockTest {A : RankedAlphabet} {k P : Nat} (tst : PebTest A k P) : Block A k P :=
  Block.mk 3 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide))
    [PebInstr.mk (Fin.mk 0 (by decide)) (.posTest tst) (Fin.mk 1 (by decide)),
     PebInstr.mk (Fin.mk 0 (by decide)) (.negTest tst) (Fin.mk 2 (by decide))]

/-- `blockTest tst` is deterministically well-formed above any `base`. -/
theorem blockTest_detWF {A : RankedAlphabet} {k P : Nat} (tst : PebTest A k P) (base : Nat) :
    (blockTest tst).DetWF base := by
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

/-- Execution of `blockTest` on a satisfied test. -/
theorem blockTest_reach_true {A : RankedAlphabet} {k P : Nat} (tst : PebTest A k P)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) (ht : evalTest t u alpha tst) :
    Reach (blockTest tst).toNPWA t (Config.mk (blockTest tst).entry u alpha)
      (Config.mk (blockTest tst).exitT u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.head _)
    (And.intro rfl (And.intro rfl (And.intro ht (And.intro rfl rfl))))))

/-- Execution of `blockTest` on a falsified test. -/
theorem blockTest_reach_false {A : RankedAlphabet} {k P : Nat} (tst : PebTest A k P)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) (hf : Not (evalTest t u alpha tst)) :
    Reach (blockTest tst).toNPWA t (Config.mk (blockTest tst).entry u alpha)
      (Config.mk (blockTest tst).exitF u alpha) :=
  RTC.of_rel (Exists.intro _ (And.intro (List.Mem.tail _ (List.Mem.head _))
    (And.intro rfl (And.intro rfl (And.intro hf (And.intro rfl rfl))))))

/-- Boolean negation combinator: swap `exitT` and `exitF`. -/
def blockNeg {A : RankedAlphabet} {k P : Nat} (B : Block A k P) : Block A k P :=
  Block.mk B.numStates B.entry B.exitF B.exitT B.instrs

/-- `blockNeg` preserves `DetWF`. -/
theorem blockNeg_detWF {A : RankedAlphabet} {k P : Nat} {B : Block A k P} {base : Nat}
    (h : B.DetWF base) : (blockNeg B).DetWF base :=
  And.intro (And.intro (fun he => h.1.1 he.symm) (And.intro h.1.2.2.1 (And.intro h.1.2.1 h.1.2.2.2))) h.2

/-- Lift any `Reach` run from `B` into `blockNeg B`. -/
theorem blockNeg_reach {A : RankedAlphabet} {k P : Nat} {B : Block A k P} (t : RankedTree A)
    {q1 q2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {a1 a2 : PebStack t P}
    (hr : Reach B.toNPWA t (Config.mk q1 u1 a1) (Config.mk q2 u2 a2)) :
    Reach (blockNeg B).toNPWA t (Config.mk q1 u1 a1) (Config.mk q2 u2 a2) :=
  reach_of_embed (B1 := B) (B2 := blockNeg B) id (fun ins hm => by
    show Membership.mem B.instrs (mapInstrState id ins)
    cases ins; exact hm) t hr

/-- Transport a dependent property `M` across a true dependent branch. -/
theorem dite_true_motive {P : Prop} [Decidable P] {alpha : Type} {a : P -> alpha} {b : Not P -> alpha}
    (h : P) (M : alpha -> Prop) (ha : M (a h)) : M (if h' : P then a h' else b h') := by
  have heq : (if h' : P then a h' else b h') = a h := by simp only [h, dite_true]
  rw [heq]; exact ha

/-- Transport a dependent property `M` across a false dependent branch. -/
theorem dite_false_motive {P : Prop} [Decidable P] {alpha : Type} {a : P -> alpha} {b : Not P -> alpha}
    (h : Not P) (M : alpha -> Prop) (hb : M (b h)) : M (if h' : P then a h' else b h') := by
  have heq : (if h' : P then a h' else b h') = b h := by simp only [h, dite_false]
  rw [heq]; exact hb

/-- 2-tuple lookup helper on `Fin 2`. -/
def fin2Vec {alpha : Type} (a b : alpha) : Fin 2 -> alpha
  | Fin.mk 0 _ => a | Fin.mk 1 _ => b

/-- 3-tuple lookup helper on `Fin 3`. -/
def fin3Vec {alpha : Type} (a b c : alpha) : Fin 3 -> alpha
  | Fin.mk 0 _ => a | Fin.mk 1 _ => b | Fin.mk 2 _ => c

/-- 4-tuple lookup helper on `Fin 4`. -/
def fin4Vec {alpha : Type} (a b c d : alpha) : Fin 4 -> alpha
  | Fin.mk 0 _ => a | Fin.mk 1 _ => b | Fin.mk 2 _ => c | Fin.mk 3 _ => d

/-- Wiring table for `blockBranch`. -/
def branchWires : List (Prod (WireSrc 3) (WireDst 3)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) false) (.subEntry (Fin.mk 2 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) false) (.outExit false),
   Prod.mk (.subExit (Fin.mk 2 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 2 (by decide)) false) (.outExit false)]

/-- Conditional branching combinator: run `B0`, then `B1` on `exitT` or `B2` on `exitF`. -/
def blockBranch {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B0 B1 B2 : Block A k P) : Block A k P :=
  wireBlocks hA hk 3 (fin3Vec B0 B1 B2) branchWires

/-- `blockBranch` preserves `DetWF`. -/
theorem blockBranch_detWF {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 : Block A k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) (h2 : B2.DetWF base) : (blockBranch hA hk B0 B1 B2).DetWF base :=
  wireBlocks_detWF hA hk (fun r => by
    cases r with
    | mk v hv =>
      cases v with
      | zero => exact h0
      | succ v' => cases v' with | zero => exact h1 | succ v'' => cases v'' with | zero => exact h2 | succ _ => omega)
    (by decide)

/-- Forward execution of `blockBranch` along the `true` branch of `B0`. -/
theorem blockBranch_reach_true {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 : Block A k P}
    (t : RankedTree A) {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} {res : Bool}
    (hr0 : Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1))
    (hr1 : Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk (if res then B1.exitT else B1.exitF) u2 a2)) :
    Reach (blockBranch hA hk B0 B1 B2).toNPWA t (Config.mk (blockBranch hA hk B0 B1 B2).entry u0 a0)
      (Config.mk (if res then (blockBranch hA hk B0 B1 B2).exitT else (blockBranch hA hk B0 B1 B2).exitF) u2 a2) := by
  let Bs := fin3Vec B0 B1 B2
  have hs0 := wireBlocks_wireStep hA hk Bs branchWires .entryNode (.subEntry (Fin.mk 0 (by decide))) (by decide) t u0 a0
  have h0' := wireBlocks_embed hA hk Bs branchWires (Fin.mk 0 (by decide)) t hr0
  have hs01 := wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 0 (by decide)) true)
    (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1
  have h1' := wireBlocks_embed hA hk Bs branchWires (Fin.mk 1 (by decide)) t hr1
  cases res with
  | true => exact RTC.step hs0 (RTC.trans h0' (RTC.step hs01 (RTC.step_right h1'
      (wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)
        (by decide) t u2 a2))))
  | false => exact RTC.step hs0 (RTC.trans h0' (RTC.step hs01 (RTC.step_right h1'
      (wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 1 (by decide)) false) (.outExit false)
        (by decide) t u2 a2))))

/-- Forward execution of `blockBranch` along the `false` branch of `B0`. -/
theorem blockBranch_reach_false {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 : Block A k P}
    (t : RankedTree A) {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} {res : Bool}
    (hr0 : Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitF u1 a1))
    (hr2 : Reach B2.toNPWA t (Config.mk B2.entry u1 a1) (Config.mk (if res then B2.exitT else B2.exitF) u2 a2)) :
    Reach (blockBranch hA hk B0 B1 B2).toNPWA t (Config.mk (blockBranch hA hk B0 B1 B2).entry u0 a0)
      (Config.mk (if res then (blockBranch hA hk B0 B1 B2).exitT else (blockBranch hA hk B0 B1 B2).exitF) u2 a2) := by
  let Bs := fin3Vec B0 B1 B2
  have hs0 := wireBlocks_wireStep hA hk Bs branchWires .entryNode (.subEntry (Fin.mk 0 (by decide))) (by decide) t u0 a0
  have h0' := wireBlocks_embed hA hk Bs branchWires (Fin.mk 0 (by decide)) t hr0
  have hs02 := wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 0 (by decide)) false)
    (.subEntry (Fin.mk 2 (by decide))) (by decide) t u1 a1
  have h2' := wireBlocks_embed hA hk Bs branchWires (Fin.mk 2 (by decide)) t hr2
  cases res with
  | true => exact RTC.step hs0 (RTC.trans h0' (RTC.step hs02 (RTC.step_right h2'
      (wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 2 (by decide)) true) (.outExit true)
        (by decide) t u2 a2))))
  | false => exact RTC.step hs0 (RTC.trans h0' (RTC.step hs02 (RTC.step_right h2'
      (wireBlocks_wireStep hA hk Bs branchWires (.subExit (Fin.mk 2 (by decide)) false) (.outExit false)
        (by decide) t u2 a2))))

/-- Short-circuit conjunction / sequential composition on `exitT`. -/
abbrev blockAnd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B1 B2 : Block A k P) : Block A k P :=
  blockBranch hA hk B1 B2 (blockConst false)

/-- Short-circuit disjunction. -/
abbrev blockOr {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B1 B2 : Block A k P) : Block A k P :=
  blockBranch hA hk B1 (blockConst true) B2

/-- `blockAnd` preserves `DetWF`. -/
theorem blockAnd_detWF {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B1 B2 : Block A k P} {base : Nat}
    (h1 : B1.DetWF base) (h2 : B2.DetWF base) : (blockAnd hA hk B1 B2).DetWF base :=
  blockBranch_detWF hA hk h1 h2 (blockConst_detWF false base)

/-- `blockOr` preserves `DetWF`. -/
theorem blockOr_detWF {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B1 B2 : Block A k P} {base : Nat}
    (h1 : B1.DetWF base) (h2 : B2.DetWF base) : (blockOr hA hk B1 B2).DetWF base :=
  blockBranch_detWF hA hk h1 (blockConst_detWF true base) h2

/-- Wiring table for `blockLoop2`. -/
def loop2Wires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) false) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) false) (.outExit false)]

/-- Two-exit loop combinator: run `Btest`; on `T` exit `exitT`; on `F` run `Bstep` (`T -> loop`, `F -> exitF`). -/
def blockLoop2 {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Btest Bstep : Block A k P) : Block A k P :=
  wireBlocks hA hk 2 (fin2Vec Btest Bstep) loop2Wires

/-- `blockLoop2` preserves `DetWF`. -/
theorem blockLoop2_detWF {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) : (blockLoop2 hA hk B0 B1).DetWF base :=
  wireBlocks_detWF hA hk (fun r => by
    cases r with | mk v hv => cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ =>
      omega) (by decide)

/-- Step rules for `blockLoop2`: exit `T`, loop iteration, or exit `F`. -/
theorem blockLoop2_steps {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P}
    (t : RankedTree A) {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} :
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach (blockLoop2 hA hk B0 B1).toNPWA t (Config.mk (blockLoop2 hA hk B0 B1).entry u0 a0)
        (Config.mk (blockLoop2 hA hk B0 B1).exitT u1 a1)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitF u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) ->
      Reach (blockLoop2 hA hk B0 B1).toNPWA t (Config.mk (blockLoop2 hA hk B0 B1).entry u0 a0)
        (Config.mk (blockLoop2 hA hk B0 B1).entry u2 a2)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitF u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitF u2 a2) ->
      Reach (blockLoop2 hA hk B0 B1).toNPWA t (Config.mk (blockLoop2 hA hk B0 B1).entry u0 a0)
        (Config.mk (blockLoop2 hA hk B0 B1).exitF u2 a2)) := by
  let Bs := fin2Vec B0 B1
  refine And.intro (fun hr0 => ?_) (And.intro (fun hr0 hr1 => ?_) (fun hr0 hr1 => ?_))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs loop2Wires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.step_right (wireBlocks_embed hA hk Bs loop2Wires (Fin.mk 0 (by decide)) t hr0)
        (wireBlocks_wireStep hA hk Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) true) (.outExit true)
          (by decide) t u1 a1))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs loop2Wires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs loop2Wires (Fin.mk 0 (by decide)) t hr0)
        (RTC.step (wireBlocks_wireStep hA hk Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.step_right (wireBlocks_embed hA hk Bs loop2Wires (Fin.mk 1 (by decide)) t hr1)
            (wireBlocks_wireStep hA hk Bs loop2Wires (.subExit (Fin.mk 1 (by decide)) true) .entryNode
              (by decide) t u2 a2))))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs loop2Wires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs loop2Wires (Fin.mk 0 (by decide)) t hr0)
        (RTC.step (wireBlocks_wireStep hA hk Bs loop2Wires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.step_right (wireBlocks_embed hA hk Bs loop2Wires (Fin.mk 1 (by decide)) t hr1)
            (wireBlocks_wireStep hA hk Bs loop2Wires (.subExit (Fin.mk 1 (by decide)) false) (.outExit false)
              (by decide) t u2 a2))))

/-- Wiring table for the 2-mode (`descend`/`ascend`) Sipser traversal loop. -/
def sipserWires : List (Prod (WireSrc 4) (WireDst 4)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) false) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) false) (.subEntry (Fin.mk 2 (by decide))),
   Prod.mk (.subExit (Fin.mk 2 (by decide)) true) (.outExit false),
   Prod.mk (.subExit (Fin.mk 2 (by decide)) false) (.subEntry (Fin.mk 3 (by decide))),
   Prod.mk (.subExit (Fin.mk 3 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 3 (by decide)) false) (.subEntry (Fin.mk 2 (by decide)))]

/-- Two-mode descend/ascend loop combinator for Sipser tree traversal. -/
def blockSipserLoop {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (BcheckU BfirstChild BcheckV BrightSib : Block A k P) : Block A k P :=
  wireBlocks hA hk 4 (fin4Vec BcheckU BfirstChild BcheckV BrightSib) sipserWires

/-- Ascend-mode control state inside `blockSipserLoop`. -/
def blockSipserLoop_ascendState {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B0 B1 B2 B3 : Block A k P) :
    Fin (blockSipserLoop hA hk B0 B1 B2 B3).numStates :=
  wireDstState (fin4Vec B0 B1 B2 B3) (.subEntry (Fin.mk 2 (by decide)))

/-- `blockSipserLoop` preserves `DetWF`. -/
theorem blockSipserLoop_detWF {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 B3 : Block A k P} {base : Nat}
    (h0 : B0.DetWF base) (h1 : B1.DetWF base) (h2 : B2.DetWF base) (h3 : B3.DetWF base) :
    (blockSipserLoop hA hk B0 B1 B2 B3).DetWF base :=
  wireBlocks_detWF hA hk (fun r => by
    cases r with | mk v hv => cases v with | zero => exact h0 | succ v1 =>
      cases v1 with | zero => exact h1 | succ v2 => cases v2 with | zero => exact h2 | succ v3 =>
        cases v3 with | zero => exact h3 | succ _ => omega) (by decide)

/-- Descend-mode transition rules for `blockSipserLoop`. -/
theorem blockSipserLoop_descend_steps {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 B3 : Block A k P}
    (t : RankedTree A) {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} :
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).entry u0 a0)
          (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).exitT u1 a1)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitF u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).entry u0 a0)
          (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).entry u2 a2)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitF u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitF u2 a2) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).entry u0 a0)
          (Config.mk (blockSipserLoop_ascendState hA hk B0 B1 B2 B3) u2 a2)) := by
  let Bs := fin4Vec B0 B1 B2 B3
  refine And.intro (fun hr0 => ?_) (And.intro (fun hr0 hr1 => ?_) (fun hr0 hr1 => ?_))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs sipserWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 0 (by decide)) t hr0)
        (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 0 (by decide)) true) (.outExit true)
          (by decide) t u1 a1))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs sipserWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 0 (by decide)) t hr0)
        (RTC.step (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 1 (by decide)) t hr1)
            (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 1 (by decide)) true) .entryNode
              (by decide) t u2 a2))))
  . exact RTC.step (wireBlocks_wireStep hA hk Bs sipserWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 0 (by decide)) t hr0)
        (RTC.step (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 0 (by decide)) false)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 1 (by decide)) t hr1)
            (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 1 (by decide)) false)
              (.subEntry (Fin.mk 2 (by decide))) (by decide) t u2 a2))))

/-- Ascend-mode transition rules for `blockSipserLoop`. -/
theorem blockSipserLoop_ascend_steps {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 B2 B3 : Block A k P}
    (t : RankedTree A) {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} :
    (Reach B2.toNPWA t (Config.mk B2.entry u0 a0) (Config.mk B2.exitT u1 a1) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop_ascendState hA hk B0 B1 B2 B3) u0 a0)
          (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).exitF u1 a1)) /\
    (Reach B2.toNPWA t (Config.mk B2.entry u0 a0) (Config.mk B2.exitF u1 a1) ->
      Reach B3.toNPWA t (Config.mk B3.entry u1 a1) (Config.mk B3.exitT u2 a2) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop_ascendState hA hk B0 B1 B2 B3) u0 a0)
          (Config.mk (blockSipserLoop hA hk B0 B1 B2 B3).entry u2 a2)) /\
    (Reach B2.toNPWA t (Config.mk B2.entry u0 a0) (Config.mk B2.exitF u1 a1) ->
      Reach B3.toNPWA t (Config.mk B3.entry u1 a1) (Config.mk B3.exitF u2 a2) ->
      Reach (blockSipserLoop hA hk B0 B1 B2 B3).toNPWA t
        (Config.mk (blockSipserLoop_ascendState hA hk B0 B1 B2 B3) u0 a0)
          (Config.mk (blockSipserLoop_ascendState hA hk B0 B1 B2 B3) u2 a2)) := by
  let Bs := fin4Vec B0 B1 B2 B3
  refine And.intro (fun hr2 => ?_) (And.intro (fun hr2 hr3 => ?_) (fun hr2 hr3 => ?_))
  . exact RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 2 (by decide)) t hr2)
      (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 2 (by decide)) true) (.outExit false)
        (by decide) t u1 a1)
  . exact RTC.trans (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 2 (by decide)) t hr2)
      (RTC.step (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 2 (by decide)) false)
        (.subEntry (Fin.mk 3 (by decide))) (by decide) t u1 a1)
        (RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 3 (by decide)) t hr3)
          (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 3 (by decide)) true) .entryNode
            (by decide) t u2 a2)))
  . exact RTC.trans (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 2 (by decide)) t hr2)
      (RTC.step (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 2 (by decide)) false)
        (.subEntry (Fin.mk 3 (by decide))) (by decide) t u1 a1)
        (RTC.step_right (wireBlocks_embed hA hk Bs sipserWires (Fin.mk 3 (by decide)) t hr3)
          (wireBlocks_wireStep hA hk Bs sipserWires (.subExit (Fin.mk 3 (by decide)) false)
            (.subEntry (Fin.mk 2 (by decide))) (by decide) t u2 a2)))

/-- Sequentially compose `f start`, ..., `f (start + rem - 1)` using `blockAnd`. -/
def blockSeqRange {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (f : (i : Nat) -> i < m -> Block A k P) : (start rem : Nat) -> start + rem <= m -> Block A k P
  | _, 0, _ => blockConst true
  | start, rem + 1, h => blockAnd hA hk (f start (by omega)) (blockSeqRange hA hk m f (start + 1) rem (by omega))

/-- `blockSeqRange` preserves `DetWF`. -/
theorem blockSeqRange_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (f : (i : Nat) -> i < m -> Block A k P) (base : Nat)
    (hf : forall i (hi : i < m), (f i hi).DetWF base) :
    forall (start rem : Nat) (h : start + rem <= m), (blockSeqRange hA hk m f start rem h).DetWF base
  | _, 0, _ => blockConst_detWF true base
  | start, rem + 1, h => blockAnd_detWF hA hk (hf start (by omega))
      (blockSeqRange_detWF hA hk m f base hf (start + 1) rem (by omega))

/-- Execution of `blockSeqRange` when every step `i` exits `T` transforming `st i -> st (i + 1)`. -/
theorem blockSeqRange_reach_allT {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (f : (i : Nat) -> i < m -> Block A k P) (t : RankedTree A)
    (st : Nat -> Prod (Fin k -> Node t) (PebStack t P))
    (hstep : forall (i : Nat) (hi : i < m),
      Reach (f i hi).toNPWA t (Config.mk (f i hi).entry (st i).1 (st i).2)
        (Config.mk (f i hi).exitT (st (i + 1)).1 (st (i + 1)).2)) :
    forall (start rem : Nat) (h : start + rem <= m),
      Reach (blockSeqRange hA hk m f start rem h).toNPWA t
        (Config.mk (blockSeqRange hA hk m f start rem h).entry (st start).1 (st start).2)
        (Config.mk (blockSeqRange hA hk m f start rem h).exitT (st (start + rem)).1 (st (start + rem)).2)
  | start, 0, _ => by simp only [Nat.add_zero]; exact RTC.refl _
  | start, rem + 1, h => by
    dsimp only [blockSeqRange]
    have h2 := blockSeqRange_reach_allT hA hk m f t st hstep (start + 1) rem (by omega)
    have hst1 : (st (start + 1 + rem)).1 = (st (start + (rem + 1))).1 := congrArg (fun n => (st n).1) (by omega)
    have hst2 : (st (start + 1 + rem)).2 = (st (start + (rem + 1))).2 := congrArg (fun n => (st n).2) (by omega)
    rw [hst1, hst2] at h2
    exact blockBranch_reach_true hA hk (res := true) t (hstep start (by omega)) h2

/-- Find the first index `i` in `[start, start + rem)` where `tst i` exits `T` and run `onHit i`, else `onNone`. -/
def blockFindRange {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> Block A k P) (onNone : Block A k P) :
    (start rem : Nat) -> start + rem <= m -> Block A k P
  | _, 0, _ => onNone
  | start, rem + 1, h =>
    blockBranch hA hk (tst start (by omega)) (onHit start (by omega))
      (blockFindRange hA hk m tst onHit onNone (start + 1) rem (by omega))

/-- `blockFindRange` preserves `DetWF`. -/
theorem blockFindRange_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> Block A k P) (onNone : Block A k P) (base : Nat)
    (htst : forall i (hi : i < m), (tst i hi).DetWF base) (hhit : forall i (hi : i < m), (onHit i hi).DetWF base)
    (hnone : onNone.DetWF base) :
    forall (start rem : Nat) (h : start + rem <= m), (blockFindRange hA hk m tst onHit onNone start rem h).DetWF base
  | _, 0, _ => hnone
  | start, rem + 1, h => blockBranch_detWF hA hk (htst start (by omega)) (hhit start (by omega))
      (blockFindRange_detWF hA hk m tst onHit onNone base htst hhit hnone (start + 1) rem (by omega))

/-- Execution of `blockFindRange` when a first index `idx` hits. -/
theorem blockFindRange_reach_hit {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> Block A k P) (onNone : Block A k P)
    (t : RankedTree A) (u u' : Fin k -> Node t) (alpha alpha' : PebStack t P) (res : Bool)
    (idx : Nat) (hidx : idx < m)
    (hmiss : forall (i : Nat) (hi : i < m), i < idx ->
      Reach (tst i hi).toNPWA t (Config.mk (tst i hi).entry u alpha) (Config.mk (tst i hi).exitF u alpha))
    (hhit : Reach (tst idx hidx).toNPWA t (Config.mk (tst idx hidx).entry u alpha)
      (Config.mk (tst idx hidx).exitT u alpha))
    (hrun : Reach (onHit idx hidx).toNPWA t (Config.mk (onHit idx hidx).entry u alpha)
      (Config.mk (if res then (onHit idx hidx).exitT else (onHit idx hidx).exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m), start <= idx -> idx < start + rem ->
      Reach (blockFindRange hA hk m tst onHit onNone start rem h).toNPWA t
        (Config.mk (blockFindRange hA hk m tst onHit onNone start rem h).entry u alpha)
        (Config.mk (if res then (blockFindRange hA hk m tst onHit onNone start rem h).exitT
          else (blockFindRange hA hk m tst onHit onNone start rem h).exitF) u' alpha')
  | _, 0, _, h1, h2 => by omega
  | start, rem + 1, h, h1, h2 => by
    dsimp only [blockFindRange]
    by_cases hst : start = idx
    . subst hst; exact blockBranch_reach_true hA hk t hhit hrun
    . exact blockBranch_reach_false hA hk t (hmiss start (by omega) (by omega))
        (blockFindRange_reach_hit hA hk m tst onHit onNone t u u' alpha alpha' res idx hidx hmiss hhit hrun
          (start + 1) rem (by omega) (by omega) (by omega))

/-- Execution of `blockFindRange` when every test in `[start, start + rem)` exits `F`. -/
theorem blockFindRange_reach_none {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (m : Nat) (tst onHit : (i : Nat) -> i < m -> Block A k P) (onNone : Block A k P)
    (t : RankedTree A) (u u' : Fin k -> Node t) (alpha alpha' : PebStack t P) (res : Bool)
    (hrun : Reach onNone.toNPWA t (Config.mk onNone.entry u alpha)
      (Config.mk (if res then onNone.exitT else onNone.exitF) u' alpha')) :
    forall (start rem : Nat) (h : start + rem <= m),
      (forall (i : Nat) (hi : i < m), start <= i -> i < start + rem ->
        Reach (tst i hi).toNPWA t (Config.mk (tst i hi).entry u alpha) (Config.mk (tst i hi).exitF u alpha)) ->
      Reach (blockFindRange hA hk m tst onHit onNone start rem h).toNPWA t
        (Config.mk (blockFindRange hA hk m tst onHit onNone start rem h).entry u alpha)
        (Config.mk (if res then (blockFindRange hA hk m tst onHit onNone start rem h).exitT
          else (blockFindRange hA hk m tst onHit onNone start rem h).exitF) u' alpha')
  | _, 0, _, _ => hrun
  | start, rem + 1, h, hmiss =>
    blockBranch_reach_false hA hk t (hmiss start (by omega) (Nat.le_refl _) (by omega))
      (blockFindRange_reach_none hA hk m tst onHit onNone t u u' alpha alpha' res hrun
        (start + 1) rem (by omega) (fun i hi h1 h2 => hmiss i hi (by omega) (by omega)))

/-! ## Section 2: Tree-Walking and `k`-Tuple Primitives -/

/-- Test whether head `i` is at the root (`childNo (u i) = 0`), supporting `A.maxRank = 0`. -/
def isRootBlock {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k) : Block A k P :=
  blockFindRange hA hk A.maxRank (fun j hj => blockTest (.chno i (Fin.mk j hj)))
    (fun _ _ => blockConst false) (blockConst true) 0 A.maxRank (by omega)

/-- `isRootBlock` is deterministically well-formed above any `base`. -/
theorem isRootBlock_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k) (base : Nat) :
    (isRootBlock (P := P) hA hk i).DetWF base :=
  blockFindRange_detWF hA hk A.maxRank _ _ _ base
    (fun j hj => blockTest_detWF (.chno i (Fin.mk j hj)) base)
    (fun _ _ => blockConst_detWF false base) (blockConst_detWF true base) 0 A.maxRank (by omega)

/-- Execution specification of `isRootBlock`. -/
theorem isRootBlock_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    Reach (isRootBlock hA hk i).toNPWA t (Config.mk (isRootBlock hA hk i).entry u alpha)
      (Config.mk (if u i = rootNode t then (isRootBlock hA hk i).exitT else (isRootBlock hA hk i).exitF) u alpha) := by
  by_cases hrt : u i = rootNode t
  . simp only [hrt, ite_true]
    have h0 : childNo (u i) = 0 := (childNo_eq_zero_iff (u i)).mpr hrt
    exact blockFindRange_reach_none hA hk A.maxRank (fun j hj => blockTest (.chno i (Fin.mk j hj)))
      (fun _ _ => blockConst false) (blockConst true) t u u alpha alpha true (RTC.refl _)
      0 A.maxRank (by omega) (fun j hj _ _ => blockTest_reach_false _ t u alpha (by dsimp [evalTest]; omega))
  . simp only [hrt, ite_false]
    have hne0 : Not (childNo (u i) = 0) := fun h0 => hrt ((childNo_eq_zero_iff (u i)).mp h0)
    have hle := childNo_le_maxRank t (u i)
    cases hc : childNo (u i) with
    | zero => exact absurd hc hne0
    | succ j =>
      exact blockFindRange_reach_hit hA hk A.maxRank (fun m hm => blockTest (.chno i (Fin.mk m hm)))
        (fun _ _ => blockConst false) (blockConst true) t u u alpha alpha false j (by omega)
        (fun m hm hlt => blockTest_reach_false _ t u alpha (by dsimp [evalTest]; omega))
        (blockTest_reach_true _ t u alpha (by dsimp [evalTest]; exact hc))
        (RTC.refl _) 0 A.maxRank (by omega) (Nat.zero_le _) (by omega)

/-- Move head `i` up to the root node, leaving all other heads and the stack unchanged. -/
def moveHeadToRoot {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k) : Block A k P :=
  blockLoop2 hA hk (isRootBlock hA hk i) (blockOp (.up i))

/-- `moveHeadToRoot` is deterministically well-formed above any `base`. -/
theorem moveHeadToRoot_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (base : Nat) :
    (moveHeadToRoot (P := P) hA hk i).DetWF base :=
  blockLoop2_detWF hA hk (isRootBlock_detWF hA hk i base) (blockOp_detWF (.up i) base trivial)

/-- Execution specification of `moveHeadToRoot`. -/
theorem moveHeadToRoot_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    Reach (moveHeadToRoot hA hk i).toNPWA t (Config.mk (moveHeadToRoot hA hk i).entry u alpha)
      (Config.mk (moveHeadToRoot hA hk i).exitT (updateHead u i (rootNode t)) alpha) := by
  suffices forall (d : Nat) (u : Fin k -> Node t), (u i).val.length = d ->
      Reach (moveHeadToRoot hA hk i).toNPWA t (Config.mk (moveHeadToRoot hA hk i).entry u alpha)
        (Config.mk (moveHeadToRoot hA hk i).exitT (updateHead u i (rootNode t)) alpha) from this (u i).val.length u rfl
  intro d; induction d with
  | zero =>
    intro u hlen
    have hrt : u i = rootNode t := Node.ext ((List.eq_nil_of_length_eq_zero hlen).trans (rootNode_val t).symm)
    rw [show updateHead u i (rootNode t) = u from funext fun h =>
      by unfold updateHead; by_cases hh : h = i <;> simp [hh, hrt]]
    have hchk := isRootBlock_reach hA hk i t u alpha; simp only [hrt, ite_true] at hchk
    exact (blockLoop2_steps hA hk t (u2 := u) (a2 := alpha)).1 hchk
  | succ d' ih =>
    intro u hlen
    have hnotRt : Not (u i = rootNode t) := fun hrt => by
      have h0 : (u i).val.length = 0 := by rw [hrt, rootNode_val]; rfl
      omega
    cases hp : parentNode? t (u i) with
    | none => exact absurd ((parentNode?_eq_none_iff t (u i)).mp hp) hnotRt
    | some par =>
      have hchk := isRootBlock_reach hA hk i t u alpha; simp only [hnotRt, ite_false] at hchk
      have hparLen : (updateHead u i par i).val.length = d' := by
        simp only [updateHead, ite_true]
        cases (parentNode?_eq_some_iff t (u i) par).mp hp with | intro j hj =>
          have h2 := congrArg List.length hj; simp only [List.length_append, List.length_cons, List.length_nil] at h2;
            omega
      have hrest := ih (updateHead u i par) hparLen
      rw [show updateHead (updateHead u i par) i (rootNode t) = updateHead u i (rootNode t) from
        funext fun h => by unfold updateHead; by_cases hh : h = i <;> simp [hh]] at hrest
      exact RTC.trans ((blockLoop2_steps hA hk t).2.1 hchk (blockOp_reach_up i t u alpha hp)) hrest

/-- Generic sequential `k`-head movement block applying `headBlk i` to move head `i` to `target i`. -/
theorem moveTupleVia_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (headBlk : Fin k -> Block A k P) (t : RankedTree A) (u target : Fin k -> Node t) (alpha : PebStack t P)
    (hmv : forall (i : Fin k) (v : Fin k -> Node t),
      Reach (headBlk i).toNPWA t (Config.mk (headBlk i).entry v alpha)
        (Config.mk (headBlk i).exitT (updateHead v i (target i)) alpha)) :
    Reach (blockSeqRange hA hk k (fun i hi => headBlk (Fin.mk i hi)) 0 k (by omega)).toNPWA t
      (Config.mk (blockSeqRange hA hk k (fun i hi => headBlk (Fin.mk i hi)) 0 k (by omega)).entry u alpha)
      (Config.mk (blockSeqRange hA hk k (fun i hi => headBlk (Fin.mk i hi)) 0 k (by omega)).exitT target alpha) := by
  let st : Nat -> Prod (Fin k -> Node t) (PebStack t P) := fun r =>
    Prod.mk (fun j => if j.val < r then target j else u j) alpha
  have hr := blockSeqRange_reach_allT hA hk k (fun i hi => headBlk (Fin.mk i hi)) t st (fun i hi => by
    have h1 := hmv (Fin.mk i hi) (st i).1
    rw [show updateHead (st i).1 (Fin.mk i hi) (target (Fin.mk i hi)) = (st (i + 1)).1 from funext fun j => by
      dsimp only [st, updateHead]
      by_cases hj : j.val = i
      . have hje : j = Fin.mk i hi := Fin.ext hj
        simp [hje]
      . have hne : Not (j = Fin.mk i hi) := fun h => hj (congrArg Fin.val h)
        by_cases hlt : j.val < i
        . simp [hne, hlt, show j.val < i + 1 by omega]
        . simp [hne, hlt, show Not (j.val < i + 1) by omega]] at h1; exact h1) 0 k (by omega)
  rw [show (st 0).1 = u from funext fun j => by dsimp only [st]; simp,
      show (st (0 + k)).1 = target from funext fun j => by dsimp only [st]; simp [j.isLt]] at hr
  exact hr

/-- Move all `k` heads to `rootTuple t k`, leaving the pebble stack unchanged. -/
def moveAllHeadsToRoot {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) : Block A k P :=
  blockSeqRange hA hk k (fun i hi => moveHeadToRoot hA hk (Fin.mk i hi)) 0 k (by omega)

/-- `moveAllHeadsToRoot` is deterministically well-formed above any `base`. -/
theorem moveAllHeadsToRoot_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (base : Nat) :
    (moveAllHeadsToRoot (k := k) (P := P) hA hk).DetWF base :=
  blockSeqRange_detWF hA hk k _ base (fun i hi => moveHeadToRoot_detWF hA hk (Fin.mk i hi) base) 0 k (by omega)

/-- Execution specification of `moveAllHeadsToRoot`. -/
theorem moveAllHeadsToRoot_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    Reach (moveAllHeadsToRoot hA hk).toNPWA t (Config.mk (moveAllHeadsToRoot hA hk).entry u alpha)
      (Config.mk (moveAllHeadsToRoot hA hk).exitT (rootTuple t k) alpha) :=
  moveTupleVia_reach hA hk (moveHeadToRoot hA hk) t u (rootTuple t k) alpha
    (fun i v => moveHeadToRoot_reach hA hk i t v alpha)

/-- Dispatch on `nodeLabel t (u i)` and run `onMatch sigma`. -/
def branchOnLabel {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (i : Fin k) (onMatch : Fin A.numSyms -> Block A k P) : Block A k P :=
  blockFindRange hA hk A.numSyms (fun s hs => blockTest (.lab i (Fin.mk s hs)))
    (fun s hs => onMatch (Fin.mk s hs)) (blockConst false) 0 A.numSyms (by omega)

/-- `branchOnLabel` preserves `DetWF`. -/
theorem branchOnLabel_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (i : Fin k) (onMatch : Fin A.numSyms -> Block A k P) (base : Nat) (hm : forall s, (onMatch s).DetWF base) :
    (branchOnLabel hA hk i onMatch).DetWF base :=
  blockFindRange_detWF hA hk A.numSyms _ _ _ base
    (fun s hs => blockTest_detWF (.lab i (Fin.mk s hs)) base) (fun s hs => hm (Fin.mk s hs))
    (blockConst_detWF false base) 0 A.numSyms (by omega)

/-- Execution specification of `branchOnLabel`. -/
theorem branchOnLabel_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (i : Fin k) (onMatch : Fin A.numSyms -> Block A k P)
    (t : RankedTree A) (u u' : Fin k -> Node t) (alpha alpha' : PebStack t P) (res : Bool)
    (hrun : Reach (onMatch (nodeLabel t (u i))).toNPWA t (Config.mk (onMatch (nodeLabel t (u i))).entry u alpha)
      (Config.mk (if res then (onMatch (nodeLabel t (u i))).exitT else
        (onMatch (nodeLabel t (u i))).exitF) u' alpha')) :
    Reach (branchOnLabel hA hk i onMatch).toNPWA t (Config.mk (branchOnLabel hA hk i onMatch).entry u alpha)
      (Config.mk (if res then (branchOnLabel hA hk i onMatch).exitT else
        (branchOnLabel hA hk i onMatch).exitF) u' alpha') :=
  blockFindRange_reach_hit hA hk A.numSyms (fun s hs => blockTest (.lab i (Fin.mk s hs)))
    (fun s hs => onMatch (Fin.mk s hs)) (blockConst false) t u u' alpha alpha' res
    (nodeLabel t (u i)).val (nodeLabel t (u i)).isLt
    (fun s hs hlt => blockTest_reach_false _ t u alpha
      (fun he => by have := congrArg Fin.val he; dsimp only at this; omega))
    (blockTest_reach_true _ t u alpha (Fin.ext rfl))
    hrun 0 A.numSyms (by omega) (Nat.zero_le _) (by have := (nodeLabel t (u i)).isLt; omega)

/-- Single ascent step for `moveHeadPreorderSucc`. -/
def ascendStepBlock {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k) : Block A k P :=
  blockFindRange hA hk A.maxRank (fun j hj => blockTest (.chno i (Fin.mk j hj)))
    (fun j _ => blockAnd hA hk (blockOp (.up i)) (branchOnLabel hA hk i (fun sigma =>
      if hj1 : j + 1 < A.rank sigma then
        blockNeg (blockOp (.down i (Fin.mk (j + 1) (Nat.lt_of_lt_of_le hj1 (A.rank_le_maxRank sigma)))))
      else blockConst true)))
    (blockConst false) 0 A.maxRank (by omega)

/-- `ascendStepBlock` is deterministically well-formed above any `base`. -/
theorem ascendStepBlock_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (base : Nat) :
    (ascendStepBlock (P := P) hA hk i).DetWF base := by
  apply blockFindRange_detWF hA hk A.maxRank _ _ _ base
  . intro j hj; exact blockTest_detWF (.chno i (Fin.mk j hj)) base
  . intro j _; apply blockAnd_detWF hA hk (blockOp_detWF (.up i) base trivial)
    apply branchOnLabel_detWF hA hk i _ base; intro sigma
    by_cases hj1 : j + 1 < A.rank sigma
    . simp only [hj1, dite_true]; exact blockNeg_detWF (blockOp_detWF _ base trivial)
    . simp only [hj1, dite_false]; exact blockConst_detWF true base
  . exact blockConst_detWF false base

/-- Execution specification of `ascendStepBlock` at a non-root child node. -/
theorem ascendStepBlock_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) {p : Node t} {j : Fin A.maxRank}
      (his : IsChild t j p (u i)) :
    (forall (hj1 : j.val + 1 < A.rank (nodeLabel t p)) (sib : Node t),
      childNode? t p (Fin.mk (j.val + 1) (Nat.lt_of_lt_of_le hj1 (A.rank_le_maxRank _))) = some sib ->
      Reach (ascendStepBlock hA hk i).toNPWA t (Config.mk (ascendStepBlock hA hk i).entry u alpha)
        (Config.mk (ascendStepBlock hA hk i).exitF (updateHead u i sib) alpha)) /\
    (Not (j.val + 1 < A.rank (nodeLabel t p)) ->
      Reach (ascendStepBlock hA hk i).toNPWA t (Config.mk (ascendStepBlock hA hk i).entry u alpha)
        (Config.mk (ascendStepBlock hA hk i).exitT (updateHead u i p) alpha)) := by
  have hchno : childNo (u i) = j.val + 1 := isChild_childNo his
  have hup := blockOp_reach_up (P := P) i t u alpha ((parentNode?_eq_some_iff t (u i) p).mpr (Exists.intro j his))
  have hlbl : nodeLabel t (updateHead u i p i) = nodeLabel t p := by simp [updateHead]
  constructor
  . intro hj1 sib hsib
    dsimp only [ascendStepBlock]
    apply blockFindRange_reach_hit hA hk A.maxRank (fun m hm => blockTest (.chno i (Fin.mk m hm)))
      (fun m _ => blockAnd hA hk (blockOp (.up i)) (branchOnLabel hA hk i (fun sigma =>
        if h1 : m + 1 < A.rank sigma then
          blockNeg (blockOp (.down i (Fin.mk (m + 1) (Nat.lt_of_lt_of_le h1 (A.rank_le_maxRank sigma)))))
        else blockConst true))) (blockConst false)
      t u (updateHead u i sib) alpha alpha false j.val j.isLt
      (fun m hm hlt => blockTest_reach_false _ t u alpha (by dsimp [evalTest]; omega))
      (blockTest_reach_true _ t u alpha (by dsimp [evalTest]; exact hchno)) _ 0 A.maxRank (by omega) (Nat.zero_le _)
        (by have := j.isLt; omega)
    apply blockBranch_reach_true hA hk (res := false) t hup
    apply branchOnLabel_reach hA hk i _ t (updateHead u i p) (updateHead u i sib) alpha alpha false
    have hj1' : j.val + 1 < A.rank (nodeLabel t (updateHead u i p i)) := by rw [hlbl]; exact hj1
    dsimp only
    refine dite_true_motive hj1' (fun B : Block A k P => Reach B.toNPWA t (Config.mk B.entry (updateHead u i p) alpha)
      (Config.mk B.exitF (updateHead u i sib) alpha)) ?_
    have hd := blockOp_reach_down (P := P) i (Fin.mk (j.val + 1) (Nat.lt_of_lt_of_le hj1' (A.rank_le_maxRank _)))
      t (updateHead u i p) alpha (by simpa [updateHead] using hsib)
    rw [show updateHead (updateHead u i p) i sib = updateHead u i sib from funext fun h =>
      by unfold updateHead; by_cases hh : h = i <;> simp [hh]] at hd
    exact blockNeg_reach t hd
  . intro hnot
    dsimp only [ascendStepBlock]
    apply blockFindRange_reach_hit hA hk A.maxRank (fun m hm => blockTest (.chno i (Fin.mk m hm)))
      (fun m _ => blockAnd hA hk (blockOp (.up i)) (branchOnLabel hA hk i (fun sigma =>
        if h1 : m + 1 < A.rank sigma then
          blockNeg (blockOp (.down i (Fin.mk (m + 1) (Nat.lt_of_lt_of_le h1 (A.rank_le_maxRank sigma)))))
        else blockConst true))) (blockConst false)
      t u (updateHead u i p) alpha alpha true j.val j.isLt
      (fun m hm hlt => blockTest_reach_false _ t u alpha (by dsimp [evalTest]; omega))
      (blockTest_reach_true _ t u alpha (by dsimp [evalTest]; exact hchno)) _ 0 A.maxRank (by omega) (Nat.zero_le _)
        (by have := j.isLt; omega)
    apply blockBranch_reach_true hA hk (res := true) t hup
    apply branchOnLabel_reach hA hk i _ t (updateHead u i p) (updateHead u i p) alpha alpha true
    have hnot' : Not (j.val + 1 < A.rank (nodeLabel t (updateHead u i p i))) := by rw [hlbl]; exact hnot
    dsimp only
    exact dite_false_motive hnot' (fun B : Block A k P => Reach B.toNPWA t (Config.mk B.entry (updateHead u i p) alpha)
      (Config.mk B.exitT (updateHead u i p) alpha)) (RTC.refl _)

/-- Ascent-only preorder successor block matching `ascendSuccPath`. -/
def ascendSuccBlock {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k) : Block A k P :=
  blockNeg (blockLoop2 hA hk (isRootBlock hA hk i) (ascendStepBlock hA hk i))

/-- `ascendSuccBlock` is deterministically well-formed above any `base`. -/
theorem ascendSuccBlock_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (base : Nat) :
    (ascendSuccBlock (P := P) hA hk i).DetWF base :=
  blockNeg_detWF (blockLoop2_detWF hA hk (isRootBlock_detWF hA hk i base) (ascendStepBlock_detWF hA hk i base))

/-- Execution specification of `ascendSuccBlock`. -/
theorem ascendSuccBlock_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    (forall w : Node t, ascendSuccPath t (u i).val = some w.val ->
      Reach (ascendSuccBlock hA hk i).toNPWA t (Config.mk (ascendSuccBlock hA hk i).entry u alpha)
        (Config.mk (ascendSuccBlock hA hk i).exitT (updateHead u i w) alpha)) /\
    (ascendSuccPath t (u i).val = none ->
      Reach (ascendSuccBlock hA hk i).toNPWA t (Config.mk (ascendSuccBlock hA hk i).entry u alpha)
        (Config.mk (ascendSuccBlock hA hk i).exitF (updateHead u i (rootNode t)) alpha)) := by
  suffices forall (d : Nat) (u : Fin k -> Node t), (u i).val.length = d ->
      (forall w : Node t, ascendSuccPath t (u i).val = some w.val ->
        Reach (ascendSuccBlock hA hk i).toNPWA t (Config.mk (ascendSuccBlock hA hk i).entry u alpha)
          (Config.mk (ascendSuccBlock hA hk i).exitT (updateHead u i w) alpha)) /\
      (ascendSuccPath t (u i).val = none ->
        Reach (ascendSuccBlock hA hk i).toNPWA t (Config.mk (ascendSuccBlock hA hk i).entry u alpha)
          (Config.mk (ascendSuccBlock hA hk i).exitF (updateHead u i (rootNode t)) alpha)) from this
            (u i).val.length u rfl
  intro d; induction d with
  | zero =>
    intro u hlen
    have hnil := List.eq_nil_of_length_eq_zero hlen
    have hrt : u i = rootNode t := Node.ext (hnil.trans (rootNode_val t).symm)
    have hnone : ascendSuccPath t (u i).val = none := by rw [hnil]; cases t; rfl
    refine And.intro (fun _ hw => by rw [hnone] at hw; cases hw) (fun _ => ?_)
    rw [show updateHead u i (rootNode t) = u from funext fun h =>
      by unfold updateHead; by_cases hh : h = i <;> simp [hh, hrt]]
    have hchk := isRootBlock_reach hA hk i t u alpha; simp only [hrt, ite_true] at hchk
    exact blockNeg_reach t ((blockLoop2_steps hA hk t (u2 := u) (a2 := alpha)).1 hchk)
  | succ d' ih =>
    intro u hlen
    have hnotRt : Not (u i = rootNode t) := fun hrt => by
      have h0 : (u i).val.length = 0 := by rw [hrt, rootNode_val]; rfl
      omega
    cases hp : parentNode? t (u i) with
    | none => exact absurd ((parentNode?_eq_none_iff t (u i)).mp hp) hnotRt
    | some par =>
      cases (parentNode?_eq_some_iff t (u i) par).mp hp with | intro j hj =>
        have hjlt : j.val < A.rank (nodeLabel t par) :=
          (validPath_append_singleton t par.val par.property j.val).mp (by rw [<- hj]; exact (u i).property)
        have hasc := ascendSuccPath_append_singleton t par.val par.property j.val hjlt; rw [<- hj] at hasc
        have hchk := isRootBlock_reach hA hk i t u alpha; simp only [hnotRt, ite_false] at hchk
        have hstep := ascendStepBlock_reach hA hk i t u alpha hj
        by_cases hj1 : j.val + 1 < A.rank (nodeLabel t par)
        . have hj1' : j.val + 1 < A.rank (subtreeAt t par.val par.property).rootLabel := hj1
          simp only [hj1', ite_true] at hasc
          let j1Fin : Fin A.maxRank := Fin.mk (j.val + 1) (Nat.lt_of_lt_of_le hj1 (A.rank_le_maxRank _))
          cases (childNode?_isSome_iff t par j1Fin).mpr hj1 with | intro sib hsib =>
            refine And.intro (fun w hw => ?_) (fun hn => by rw [hasc] at hn; cases hn)
            rw [hasc, Option.some.injEq] at hw
            have hwsib : w = sib := Node.ext (hw.symm.trans ((childNode?_eq_some_iff t par sib j1Fin).mp hsib).symm)
            rw [hwsib]
            exact blockNeg_reach t ((blockLoop2_steps hA hk t).2.2 hchk (hstep.1 hj1 sib hsib))
        . have hj1' : Not (j.val + 1 < A.rank (subtreeAt t par.val par.property).rootLabel) := hj1
          simp only [hj1', ite_false] at hasc
          have hparLen : (updateHead u i par i).val.length = d' := by
            simp only [updateHead, ite_true]
            have h2 := congrArg List.length hj
            simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega
          have hiter := blockNeg_reach t ((blockLoop2_steps hA hk t).2.1 hchk (hstep.2 hj1))
          have hrec := ih (updateHead u i par) hparLen
          have huEq : updateHead u i par i = par := by simp [updateHead]
          have hupd2 : forall x : Node t, updateHead (updateHead u i par) i x = updateHead u i x :=
            fun x => funext fun h => by unfold updateHead; by_cases hh : h = i <;> simp [hh]
          constructor
          . intro w hw; rw [hasc] at hw
            have hr2 := hrec.1 w (by rw [huEq]; exact hw); rw [hupd2 w] at hr2; exact RTC.trans hiter hr2
          . intro hn; rw [hasc] at hn
            have hr2 := hrec.2 (by rw [huEq]; exact hn); rw [hupd2 (rootNode t)] at hr2; exact RTC.trans hiter hr2

/-- Advance head `i` to its tree-walking preorder successor (exiting `F` at root if none). -/
def moveHeadPreorderSucc {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (i : Fin k) : Block A k P :=
  branchOnLabel hA hk i (fun sigma =>
    if h0 : 0 < A.rank sigma then blockOp (.down i (Fin.mk 0 (Nat.lt_of_lt_of_le h0 (A.rank_le_maxRank sigma))))
    else ascendSuccBlock hA hk i)

/-- `moveHeadPreorderSucc` is deterministically well-formed above any `base`. -/
theorem moveHeadPreorderSucc_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (base : Nat) :
    (moveHeadPreorderSucc (P := P) hA hk i).DetWF base := by
  apply branchOnLabel_detWF hA hk i _ base; intro sigma
  by_cases h0 : 0 < A.rank sigma
  . simp only [h0, dite_true]; exact blockOp_detWF _ base trivial
  . simp only [h0, dite_false]; exact ascendSuccBlock_detWF hA hk i base

/-- Execution specification of `moveHeadPreorderSucc`. -/
theorem moveHeadPreorderSucc_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    (forall w : Node t, preorderSucc t (u i) = some w ->
      Reach (moveHeadPreorderSucc hA hk i).toNPWA t (Config.mk (moveHeadPreorderSucc hA hk i).entry u alpha)
        (Config.mk (moveHeadPreorderSucc hA hk i).exitT (updateHead u i w) alpha)) /\
    (preorderSucc t (u i) = none ->
      Reach (moveHeadPreorderSucc hA hk i).toNPWA t (Config.mk (moveHeadPreorderSucc hA hk i).entry u alpha)
        (Config.mk (moveHeadPreorderSucc hA hk i).exitF (updateHead u i (rootNode t)) alpha)) := by
  by_cases h0 : 0 < A.rank (nodeLabel t (u i))
  . have hpath := preorderSuccPath_of_hasChild t (u i).val (u i).property h0
    let j0 : Fin A.maxRank := Fin.mk 0 (Nat.lt_of_lt_of_le h0 (A.rank_le_maxRank _))
    cases (childNode?_isSome_iff t (u i) j0).mpr h0 with | intro ch0 hch0 =>
      have hsucc : preorderSucc t (u i) = some ch0 :=
        (preorderSucc_eq_some_iff_path t (u i) ch0).mpr
          (hpath.trans (congrArg some ((childNode?_eq_some_iff t (u i) ch0 j0).mp hch0).symm))
      refine And.intro (fun w hw => ?_) (fun hn => by rw [hsucc] at hn; cases hn)
      rw [hsucc, Option.some.injEq] at hw; subst hw
      dsimp only [moveHeadPreorderSucc]
      apply branchOnLabel_reach hA hk i (fun sigma =>
        if h0 : 0 < A.rank sigma then blockOp (.down i (Fin.mk 0 (Nat.lt_of_lt_of_le h0 (A.rank_le_maxRank sigma))))
        else ascendSuccBlock hA hk i) t u (updateHead u i ch0) alpha alpha true
      dsimp only
      exact dite_true_motive h0 (fun B : Block A k P => Reach B.toNPWA t (Config.mk B.entry u alpha)
        (Config.mk B.exitT (updateHead u i ch0) alpha)) (blockOp_reach_down (P := P) i j0 t u alpha hch0)
  . have hzero : A.rank (subtreeAt t (u i).val (u i).property).rootLabel = 0 := by
      have : Not (0 < A.rank (subtreeAt t (u i).val (u i).property).rootLabel) := h0; omega
    have hpath := preorderSuccPath_of_leaf t (u i).val (u i).property hzero
    have hasc := ascendSuccBlock_reach hA hk i t u alpha
    constructor
    . intro w hw; have hp := (preorderSucc_eq_some_iff_path t (u i) w).mp hw; rw [hpath] at hp
      dsimp only [moveHeadPreorderSucc]
      apply branchOnLabel_reach hA hk i (fun sigma =>
        if h0 : 0 < A.rank sigma then blockOp (.down i (Fin.mk 0 (Nat.lt_of_lt_of_le h0 (A.rank_le_maxRank sigma))))
        else ascendSuccBlock hA hk i) t u (updateHead u i w) alpha alpha true
      dsimp only
      exact dite_false_motive h0 (fun B : Block A k P => Reach B.toNPWA t (Config.mk B.entry u alpha)
        (Config.mk B.exitT (updateHead u i w) alpha)) (hasc.1 w hp)
    . intro hn
      have hpNone : ascendSuccPath t (u i).val = none := by
        cases ha : ascendSuccPath t (u i).val with
        | none => rfl
        | some q =>
          have hq := hpath.trans ha
          have hs := (preorderSucc_eq_some_iff_path t (u i) (Subtype.mk q (preorderSuccPath_valid t _ q hq))).mpr hq
          rw [hn] at hs; cases hs
      dsimp only [moveHeadPreorderSucc]
      apply branchOnLabel_reach hA hk i (fun sigma =>
        if h0 : 0 < A.rank sigma then blockOp (.down i (Fin.mk 0 (Nat.lt_of_lt_of_le h0 (A.rank_le_maxRank sigma))))
        else ascendSuccBlock hA hk i) t u (updateHead u i (rootNode t)) alpha alpha false
      dsimp only
      exact dite_false_motive h0 (fun B : Block A k P => Reach B.toNPWA t (Config.mk B.entry u alpha)
        (Config.mk B.exitF (updateHead u i (rootNode t)) alpha)) (hasc.2 hpNone)

/-- Move head `i` to the unique node marked by pebble `x`. -/
def moveHeadToPebble {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (x : Fin P) : Block A k P :=
  blockAnd hA hk (moveHeadToRoot hA hk i) (blockLoop2 hA hk (blockTest (.peb i x)) (moveHeadPreorderSucc hA hk i))

/-- `moveHeadToPebble` is deterministically well-formed above any `base`. -/
theorem moveHeadToPebble_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (x : Fin P) (base : Nat) :
    (moveHeadToPebble hA hk i x).DetWF base :=
  blockAnd_detWF hA hk (moveHeadToRoot_detWF hA hk i base)
    (blockLoop2_detWF hA hk (blockTest_detWF (.peb i x) base) (moveHeadPreorderSucc_detWF hA hk i base))

/-- Execution specification of `moveHeadToPebble`. -/
theorem moveHeadToPebble_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (i : Fin k)
    (x : Fin P)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) (hnd : StackNodup alpha)
    {target : Node t} (hx : Membership.mem alpha (Prod.mk x target)) :
    Reach (moveHeadToPebble hA hk i x).toNPWA t (Config.mk (moveHeadToPebble hA hk i x).entry u alpha)
      (Config.mk (moveHeadToPebble hA hk i x).exitT (updateHead u i target) alpha) := by
  have hloop : forall (rem : Nat) (v : Fin k -> Node t),
      preorderIdx t target - preorderIdx t (v i) = rem -> preorderIdx t (v i) <= preorderIdx t target ->
      Reach (blockLoop2 hA hk (blockTest (.peb i x)) (moveHeadPreorderSucc hA hk i)).toNPWA t
        (Config.mk (blockLoop2 hA hk (blockTest (.peb i x)) (moveHeadPreorderSucc hA hk i)).entry v alpha)
        (Config.mk (blockLoop2 hA hk (blockTest (.peb i x)) (moveHeadPreorderSucc hA hk i)).exitT
          (updateHead v i target) alpha) := by
    intro rem; induction rem with
    | zero =>
      intro v hrem hle
      have heq : v i = target := preorderIdx_inj t (by omega)
      rw [show updateHead v i target = v from funext fun h =>
        by unfold updateHead; by_cases hh : h = i <;> simp [hh, heq]]
      exact (blockLoop2_steps hA hk t (u2 := v) (a2 := alpha)).1
        (blockTest_reach_true _ t v alpha (by dsimp [evalTest]; rw [heq]; exact hx))
    | succ rem' ih =>
      intro v hrem hle
      have hne : Not (v i = target) := fun he => by rw [he] at hrem; omega
      have hltN : preorderIdx t (v i) + 1 < numNodes t := Nat.lt_of_le_of_lt (by omega) (preorderIdx_lt t target)
      let nxt := nodeOfIdx t (preorderIdx t (v i) + 1) hltN
      have hnxtIdx : preorderIdx t nxt = preorderIdx t (v i) + 1 := preorderIdx_nodeOfIdx t _ hltN
      have hrec := ih (updateHead v i nxt) (by simp only [updateHead, ite_true, hnxtIdx]; omega)
        (by simp only [updateHead, ite_true, hnxtIdx]; omega)
      rw [show updateHead (updateHead v i nxt) i target = updateHead v i target from funext fun h =>
        by unfold updateHead; by_cases hh : h = i <;> simp [hh]] at hrec
      exact RTC.trans ((blockLoop2_steps hA hk t).2.1
        (blockTest_reach_false _ t v alpha (fun hm => hne ((mem_stack_iff_eq hnd hx).mp hm)))
        ((moveHeadPreorderSucc_reach hA hk i t v alpha).1 nxt
          ((preorderSucc_eq_some_iff_idx t (v i) nxt).mpr hnxtIdx))) hrec
  have h0 : preorderIdx t (updateHead u i (rootNode t) i) = 0 :=
    by simp only [updateHead, ite_true]; exact (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl
  have h2 := hloop (preorderIdx t target) (updateHead u i (rootNode t)) (by omega) (by omega)
  rw [show updateHead (updateHead u i (rootNode t)) i target = updateHead u i target from funext fun h =>
    by unfold updateHead; by_cases hh : h = i <;> simp [hh]] at h2
  exact blockBranch_reach_true hA hk (res := true) t (moveHeadToRoot_reach hA hk i t u alpha) h2

/-- Move all `k` heads to pebbles `xs 0, ..., xs (k - 1)` (allowing arbitrary aliasing in `xs`). -/
def moveTupleToPebbles {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) : Block A k P :=
  blockSeqRange hA hk k (fun i hi => moveHeadToPebble hA hk (Fin.mk i hi) (xs (Fin.mk i hi))) 0 k (by omega)

/-- `moveTupleToPebbles` is deterministically well-formed above any `base`. -/
theorem moveTupleToPebbles_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) (base : Nat) :
    (moveTupleToPebbles hA hk xs).DetWF base :=
  blockSeqRange_detWF hA hk k _ base (fun i hi =>
    moveHeadToPebble_detWF hA hk (Fin.mk i hi) (xs (Fin.mk i hi)) base) 0 k (by omega)

/-- Execution specification of `moveTupleToPebbles`. -/
theorem moveTupleToPebbles_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P)
    (t : RankedTree A) (u target : Fin k -> Node t) (alpha : PebStack t P) (hnd : StackNodup alpha)
    (hxs : forall i : Fin k, Membership.mem alpha (Prod.mk (xs i) (target i))) :
    Reach (moveTupleToPebbles hA hk xs).toNPWA t (Config.mk (moveTupleToPebbles hA hk xs).entry u alpha)
      (Config.mk (moveTupleToPebbles hA hk xs).exitT target alpha) :=
  moveTupleVia_reach hA hk (fun i => moveHeadToPebble hA hk i (xs i)) t u target alpha
    (fun i v => moveHeadToPebble_reach hA hk i (xs i) t v alpha hnd (hxs i))

/-- Carry-propagating prefix helper matching `tupleLexSuccAux`. -/
def moveTupleToLexSuccAux {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) : (m : Nat) -> m <= k ->
    Block A k P
  | 0, _ => blockConst false
  | m + 1, hm => blockBranch hA hk (moveHeadPreorderSucc hA hk (Fin.mk m hm)) (blockConst true)
      (moveTupleToLexSuccAux hA hk m (Nat.le_of_succ_le hm))

/-- Advance the `k`-head tuple to `tupleLexSucc t u` (`exitT` on `some`, `exitF` at `rootTuple` on `none`). -/
def moveTupleToLexSucc {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) : Block A k P :=
  moveTupleToLexSuccAux hA hk k (Nat.le_refl k)

/-- `moveTupleToLexSuccAux` is deterministically well-formed above any `base`. -/
theorem moveTupleToLexSuccAux_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (base : Nat) :
    forall (m : Nat) (hm : m <= k), (moveTupleToLexSuccAux (P := P) hA hk m hm).DetWF base
  | 0, _ => blockConst_detWF false base
  | m + 1, hm => blockBranch_detWF hA hk (moveHeadPreorderSucc_detWF hA hk (Fin.mk m hm) base)
      (blockConst_detWF true base) (moveTupleToLexSuccAux_detWF hA hk base m (Nat.le_of_succ_le hm))

/-- `moveTupleToLexSucc` is deterministically well-formed above any `base`. -/
theorem moveTupleToLexSucc_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (base : Nat) :
    (moveTupleToLexSucc (k := k) (P := P) hA hk).DetWF base := moveTupleToLexSuccAux_detWF hA hk base k (Nat.le_refl k)

/-- `tupleLexSuccAux` depends only on coordinates `< m`. -/
theorem tupleLexSuccAux_congr {A : RankedAlphabet} (t : RankedTree A) {k : Nat} :
    forall (m : Nat) (hm : m <= k) (u1 u2 : Fin k -> Node t),
      (forall j : Fin k, j.val < m -> u1 j = u2 j) -> tupleLexSuccAux t u1 m hm = tupleLexSuccAux t u2 m hm
  | 0, _, _, _, _ => rfl
  | m + 1, hm, u1, u2, hagree => by
    unfold tupleLexSuccAux; rw [hagree (Fin.mk m hm) (Nat.lt_succ_self m)]
    cases preorderSucc t (u2 (Fin.mk m hm)) with
    | some w =>
      apply congrArg some; funext j
      by_cases hj : j.val < m
      . simp only [hj, ite_true]; exact hagree j (Nat.lt_succ_of_lt hj)
      . simp only [hj, ite_false]
    | none => exact tupleLexSuccAux_congr t m (Nat.le_of_succ_le hm) u1 u2 (fun j hj => hagree j (Nat.lt_succ_of_lt hj))

/-- Execution specification of `moveTupleToLexSuccAux`. -/
theorem moveTupleToLexSuccAux_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (t : RankedTree A) (alpha : PebStack t P) :
    forall (m : Nat) (hm : m <= k) (u : Fin k -> Node t), (forall j : Fin k, m <= j.val -> u j = rootNode t) ->
      (forall v : Fin k -> Node t, tupleLexSuccAux t u m hm = some v ->
        Reach (moveTupleToLexSuccAux hA hk m hm).toNPWA t (Config.mk (moveTupleToLexSuccAux hA hk m hm).entry u alpha)
          (Config.mk (moveTupleToLexSuccAux hA hk m hm).exitT v alpha)) /\
      (tupleLexSuccAux t u m hm = none ->
        Reach (moveTupleToLexSuccAux hA hk m hm).toNPWA t (Config.mk (moveTupleToLexSuccAux hA hk m hm).entry u alpha)
          (Config.mk (moveTupleToLexSuccAux hA hk m hm).exitF (rootTuple t k) alpha))
  | 0, _, u, hall =>
    And.intro (fun _ hv => by simp [tupleLexSuccAux] at hv)
      (fun _ => by rw [show u = rootTuple t k from funext fun j => hall j (Nat.zero_le _)]; exact RTC.refl _)
  | m + 1, hm, u, hall => by
    have hstep := moveHeadPreorderSucc_reach hA hk (Fin.mk m hm) t u alpha
    cases hs : preorderSucc t (u (Fin.mk m hm)) with
    | some w =>
      have hupd : updateHead u (Fin.mk m hm) w =
          (fun j : Fin k => if j.val < m then u j else if j.val = m then w else rootNode t) := funext fun j => by
        unfold updateHead
        by_cases hjlt : j.val < m
        . have hne : Not (j = Fin.mk m hm) := fun he => by
            have hv := congrArg Fin.val he; dsimp only at hv; omega
          simp [hne, hjlt]
        . by_cases hjeq : j.val = m
          . simp [show j = Fin.mk m hm from Fin.ext hjeq]
          . simp [show Not (j = Fin.mk m hm) from fun he => hjeq (congrArg Fin.val he), hjlt, hjeq, hall j (by omega)]
      refine And.intro (fun v hv => ?_) (fun hn => by simp [tupleLexSuccAux, hs] at hn)
      simp only [tupleLexSuccAux, hs, Option.some.injEq] at hv; subst hv
      have hr1 := hstep.1 w hs; rw [hupd] at hr1
      exact blockBranch_reach_true hA hk (res := true) t hr1 (RTC.refl _)
    | none =>
      let u' := updateHead u (Fin.mk m hm) (rootNode t)
      have hall' : forall j : Fin k, m <= j.val -> u' j = rootNode t := fun j hj => by
        unfold u' updateHead; by_cases hjeq : j.val = m
        . simp [show j = Fin.mk m hm from Fin.ext hjeq]
        . simp [show Not (j = Fin.mk m hm) from fun he => hjeq (congrArg Fin.val he), hall j (by omega)]
      have hcongr := tupleLexSuccAux_congr t m (Nat.le_of_succ_le hm) u u' (fun j hj => by
        unfold u' updateHead
        have hne : Not (j = Fin.mk m hm) := fun he => by
          have hv := congrArg Fin.val he; dsimp only at hv; omega
        simp [hne])
      have ih := moveTupleToLexSuccAux_reach hA hk t alpha m (Nat.le_of_succ_le hm) u' hall'
      constructor
      . intro v hv; simp only [tupleLexSuccAux, hs] at hv; rw [hcongr] at hv; exact blockBranch_reach_false hA hk
          (res := true) t (hstep.2 hs) (ih.1 v hv)
      . intro hn; simp only [tupleLexSuccAux, hs] at hn; rw [hcongr] at hn; exact blockBranch_reach_false hA hk
          (res := false) t (hstep.2 hs) (ih.2 hn)

/-- Execution specification of `moveTupleToLexSucc`. -/
theorem moveTupleToLexSucc_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) :
    (forall v : Fin k -> Node t, tupleLexSucc t u = some v ->
      Reach (moveTupleToLexSucc hA hk).toNPWA t (Config.mk (moveTupleToLexSucc hA hk).entry u alpha)
        (Config.mk (moveTupleToLexSucc hA hk).exitT v alpha)) /\
    (tupleLexSucc t u = none ->
      Reach (moveTupleToLexSucc hA hk).toNPWA t (Config.mk (moveTupleToLexSucc hA hk).entry u alpha)
        (Config.mk (moveTupleToLexSucc hA hk).exitF (rootTuple t k) alpha)) :=
  moveTupleToLexSuccAux_reach hA hk t alpha k (Nat.le_refl k) u (fun j hj => absurd hj (Nat.not_le_of_lt j.isLt))

/-- Stack after pushing pebbles `xs 0, ..., xs (r - 1)` onto `u 0, ..., u (r - 1)` atop `alpha`. -/
def pushTuplePrefix {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) (xs : Fin k -> Fin P) (alpha : PebStack t P) : (r : Nat) -> r <= k -> PebStack t P
  | 0, _ => alpha
  | r + 1, hr => Prod.mk (xs (Fin.mk r hr)) (u (Fin.mk r hr)) :: pushTuplePrefix u xs alpha r (Nat.le_of_succ_le hr)

/-- Stack after dropping the full `k`-tuple `xs` onto `u` atop `alpha`. -/
def pushTuple {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) (xs : Fin k -> Fin P) (alpha : PebStack t P) : PebStack t P :=
  pushTuplePrefix u xs alpha k (Nat.le_refl k)

/-- Membership characterization of `pushTuplePrefix`. -/
theorem mem_pushTuplePrefix_iff {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) (xs : Fin k -> Fin P) (alpha : PebStack t P) :
    forall (r : Nat) (hr : r <= k) (p : Fin P) (w : Node t),
      Membership.mem (pushTuplePrefix u xs alpha r hr) (Prod.mk p w) <->
        (Exists fun i : Fin k => i.val < r /\ p = xs i /\ w = u i) \/ Membership.mem alpha (Prod.mk p w)
  | 0, _, _, _ => Iff.intro Or.inr (fun h => by
      cases h with
      | inl he => cases he with | intro _ hi => exact absurd hi.1 (Nat.not_lt_zero _)
      | inr hm => exact hm)
  | r + 1, hr, p, w => by
    unfold pushTuplePrefix; rw [List.mem_cons, Prod.mk.injEq, mem_pushTuplePrefix_iff u xs alpha r
      (Nat.le_of_succ_le hr)]
    constructor
    . intro h; cases h with
      | inl hh => exact Or.inl (Exists.intro (Fin.mk r hr) (And.intro (Nat.lt_succ_self r) hh))
      | inr ht => cases ht with
        | inl hex => cases hex with | intro i hi =>
            exact Or.inl (Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2))
        | inr ha => exact Or.inr ha
    . intro h; cases h with
      | inl hex => cases hex with | intro i hi =>
          by_cases hri : i.val = r
          . have hie : i = Fin.mk r hr := Fin.ext hri; subst hie; exact Or.inl hi.2
          . exact Or.inr (Or.inl (Exists.intro i (And.intro (by omega) hi.2)))
      | inr ha => exact Or.inr (Or.inr ha)

/-- Membership characterization of `pushTuple`. -/
theorem mem_pushTuple_iff {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) (xs : Fin k -> Fin P) (alpha : PebStack t P) (p : Fin P) (w : Node t) :
    Membership.mem (pushTuple u xs alpha) (Prod.mk p w) <->
      (Exists fun i : Fin k => p = xs i /\ w = u i) \/ Membership.mem alpha (Prod.mk p w) := by
  unfold pushTuple; rw [mem_pushTuplePrefix_iff]
  constructor
  . intro h; cases h with
    | inl he => cases he with | intro i hi => exact Or.inl (Exists.intro i hi.2)
    | inr ha => exact Or.inr ha
  . intro h; cases h with
    | inl he => cases he with | intro i hi => exact Or.inl (Exists.intro i (And.intro i.isLt hi))
    | inr ha => exact Or.inr ha

/-- `StackNodup` preservation for `pushTuplePrefix`. -/
theorem stackNodup_pushTuplePrefix {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    {alpha : PebStack t P} (hnd : StackNodup alpha)
      (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    forall (r : Nat) (hr : r <= k), StackNodup (pushTuplePrefix u xs alpha r hr)
  | 0, _ => hnd
  | r + 1, hr => by
    unfold pushTuplePrefix StackNodup; simp only [List.map_cons, List.nodup_cons]
    refine And.intro (fun hm => ?_) (stackNodup_pushTuplePrefix u hinj hnd hdisj r (Nat.le_of_succ_le hr))
    cases List.mem_map.mp hm with | intro pair hp =>
      cases (mem_pushTuplePrefix_iff u xs alpha r (Nat.le_of_succ_le hr) pair.1 pair.2).mp hp.1 with
      | inl hex => cases hex with | intro i hi =>
          have hval := congrArg Fin.val (hinj i (Fin.mk r hr) (hi.2.1.symm.trans hp.2))
          dsimp only at hval; omega
      | inr ha => exact hdisj (Fin.mk r hr) (List.mem_map.mpr (Exists.intro pair (And.intro ha hp.2)))

/-- `StackNodup` preservation for `pushTuple`. -/
theorem stackNodup_pushTuple {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    (u : Fin k -> Node t) {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    {alpha : PebStack t P} (hnd : StackNodup alpha)
      (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    StackNodup (pushTuple u xs alpha) := stackNodup_pushTuplePrefix u hinj hnd hdisj k (Nat.le_refl k)

/-- Drop pebbles `xs 0, ..., xs (k - 1)` on heads `0, ..., k - 1`. -/
def dropTuple {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (xs : Fin k -> Fin P) : Block A k P :=
  blockSeqRange hA hk k (fun i hi => blockOp (.drop (Fin.mk i hi) (xs (Fin.mk i hi)))) 0 k (by omega)

/-- `dropTuple` is deterministically well-formed above `base` when every `xs i >= base`. -/
theorem dropTuple_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} {base : Nat} (hxs : forall i : Fin k, base <= (xs i).val) : (dropTuple hA hk xs).DetWF base :=
  blockSeqRange_detWF hA hk k _ base (fun i hi =>
    blockOp_detWF (.drop (Fin.mk i hi) (xs (Fin.mk i hi))) base (hxs (Fin.mk i hi))) 0 k (by omega)

/-- Execution specification of `dropTuple`. -/
theorem dropTuple_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j)
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P)
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) :
    Reach (dropTuple hA hk xs).toNPWA t (Config.mk (dropTuple hA hk xs).entry u alpha)
      (Config.mk (dropTuple hA hk xs).exitT u (pushTuple u xs alpha)) := by
  let st : Nat -> Prod (Fin k -> Node t) (PebStack t P) :=
    fun r => Prod.mk u (if h : r <= k then pushTuplePrefix u xs alpha r h else alpha)
  have hr := blockSeqRange_reach_allT hA hk k (fun i hi => blockOp (.drop (Fin.mk i hi) (xs (Fin.mk i hi)))) t st
    (fun i hi => by
    have hle : i <= k := Nat.le_of_lt hi; have hle1 : i + 1 <= k := hi
    dsimp only [st]; simp only [hle, hle1, dite_true, pushTuplePrefix]
    exact blockOp_reach_drop (Fin.mk i hi) (xs (Fin.mk i hi)) t u _ (fun hm => by
      cases List.mem_map.mp hm with | intro pair hp =>
        cases (mem_pushTuplePrefix_iff u xs alpha i hle pair.1 pair.2).mp hp.1 with
        | inl hex => cases hex with | intro j hj =>
            have hval := congrArg Fin.val (hinj j (Fin.mk i hi) (hj.2.1.symm.trans hp.2))
            dsimp only at hval; omega
        | inr ha => exact hdisj (Fin.mk i hi) (List.mem_map.mpr (Exists.intro pair (And.intro ha hp.2))))) 0 k
            (by omega)
  dsimp only [st] at hr; simp only [Nat.zero_le k, show 0 + k <= k by omega, dite_true, pushTuplePrefix] at hr
  have hkEq : pushTuplePrefix u xs alpha (0 + k) (by omega) = pushTuple u xs alpha := by
    unfold pushTuple; simp only [Nat.zero_add]
  rw [hkEq] at hr; exact hr

/-- Retrieve pebbles `xs (r - 1), ..., xs 0` in exact reverse LIFO order. -/
def retrieveTuplePrefix {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (xs : Fin k -> Fin P) :
    (r : Nat) -> r <= k -> Block A k P
  | 0, _ => blockConst true
  | r + 1, hr => blockAnd hA hk (blockOp (.retrieve (xs (Fin.mk r hr))))
      (retrieveTuplePrefix hA hk xs r (Nat.le_of_succ_le hr))

/-- Retrieve the full `k`-tuple `xs` in exact reverse LIFO order. -/
def retrieveTuple {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) : Block A k P :=
  retrieveTuplePrefix hA hk xs k (Nat.le_refl k)

/-- `retrieveTuplePrefix` is deterministically well-formed above `base`. -/
theorem retrieveTuplePrefix_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} {base : Nat} (hxs : forall i : Fin k, base <= (xs i).val) :
    forall (r : Nat) (hr : r <= k), (retrieveTuplePrefix hA hk xs r hr).DetWF base
  | 0, _ => blockConst_detWF true base
  | r + 1, hr => blockAnd_detWF hA hk (blockOp_detWF (.retrieve (xs (Fin.mk r hr))) base (hxs (Fin.mk r hr)))
      (retrieveTuplePrefix_detWF hA hk hxs r (Nat.le_of_succ_le hr))

/-- `retrieveTuple` is deterministically well-formed above `base`. -/
theorem retrieveTuple_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} {base : Nat} (hxs : forall i : Fin k, base <= (xs i).val) :
      (retrieveTuple hA hk xs).DetWF base :=
  retrieveTuplePrefix_detWF hA hk hxs k (Nat.le_refl k)

/-- Exact LIFO inversion for `retrieveTuplePrefix`. -/
theorem retrieveTuplePrefix_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) (t : RankedTree A) (u v : Fin k -> Node t) (alpha : PebStack t P) :
    forall (r : Nat) (hr : r <= k),
      Reach (retrieveTuplePrefix hA hk xs r hr).toNPWA t
        (Config.mk (retrieveTuplePrefix hA hk xs r hr).entry u (pushTuplePrefix v xs alpha r hr))
        (Config.mk (retrieveTuplePrefix hA hk xs r hr).exitT u alpha)
  | 0, _ => RTC.refl _
  | r + 1, hr => by
    dsimp only [retrieveTuplePrefix, pushTuplePrefix]
    exact blockBranch_reach_true hA hk (res := true) t
      (blockOp_reach_retrieve (xs (Fin.mk r hr)) t u (v (Fin.mk r hr)) _)
      (retrieveTuplePrefix_reach hA hk xs t u v alpha r (Nat.le_of_succ_le hr))

/-- Exact LIFO inversion for `retrieveTuple`. -/
theorem retrieveTuple_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) (t : RankedTree A) (u v : Fin k -> Node t) (alpha : PebStack t P) :
    Reach (retrieveTuple hA hk xs).toNPWA t (Config.mk (retrieveTuple hA hk xs).entry u (pushTuple v xs alpha))
      (Config.mk (retrieveTuple hA hk xs).exitT u alpha) :=
  retrieveTuplePrefix_reach hA hk xs t u v alpha k (Nat.le_refl k)

/-- Check whether the `k` heads equal the nodes marked by pebbles `xs 0, ..., xs (k - 1)` (allowing aliasing). -/
def checkTupleEqPebbles {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) : Block A k P :=
  blockSeqRange hA hk k (fun i hi => blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) 0 k (by omega)

/-- `checkTupleEqPebbles` is deterministically well-formed above any `base`. -/
theorem checkTupleEqPebbles_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) (base : Nat) :
    (checkTupleEqPebbles hA hk xs).DetWF base :=
  blockSeqRange_detWF hA hk k _ base (fun i hi => blockTest_detWF (.peb (Fin.mk i hi) (xs (Fin.mk i hi))) base) 0 k
    (by omega)

/-- Execution specification of `checkTupleEqPebbles`. -/
theorem checkTupleEqPebbles_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P)
    (t : RankedTree A) (u target : Fin k -> Node t) (alpha : PebStack t P) (hnd : StackNodup alpha)
    (hxs : forall i : Fin k, Membership.mem alpha (Prod.mk (xs i) (target i))) :
    (u = target -> Reach (checkTupleEqPebbles hA hk xs).toNPWA t
      (Config.mk (checkTupleEqPebbles hA hk xs).entry u alpha)
      (Config.mk (checkTupleEqPebbles hA hk xs).exitT u alpha)) /\
    (Not (u = target) -> Reach (checkTupleEqPebbles hA hk xs).toNPWA t
      (Config.mk (checkTupleEqPebbles hA hk xs).entry u alpha)
      (Config.mk (checkTupleEqPebbles hA hk xs).exitF u alpha)) := by
  suffices forall (start rem : Nat) (h : start + rem <= k),
      ((forall i : Fin k, start <= i.val -> i.val < start + rem -> u i = target i) ->
        Reach (blockSeqRange hA hk k (fun i hi =>
          blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).toNPWA t
          (Config.mk (blockSeqRange hA hk k (fun i hi =>
            blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).entry u alpha)
          (Config.mk (blockSeqRange hA hk k (fun i hi =>
            blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).exitT u alpha)) /\
      ((Exists fun i : Fin k => start <= i.val /\ i.val < start + rem /\ Not (u i = target i)) ->
        Reach (blockSeqRange hA hk k (fun i hi =>
          blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).toNPWA t
          (Config.mk (blockSeqRange hA hk k (fun i hi =>
            blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).entry u alpha)
          (Config.mk (blockSeqRange hA hk k (fun i hi =>
            blockTest (.peb (Fin.mk i hi) (xs (Fin.mk i hi)))) start rem h).exitF u alpha)) by
    have hf := this 0 k (by omega)
    refine And.intro (fun heq => hf.1 (fun i _ _ => congrFun heq i)) (fun hne => hf.2 ?_)
    exact Classical.byContradiction fun hno => hne (funext fun i => Classical.byContradiction fun hni =>
      hno (Exists.intro i (And.intro (Nat.zero_le _) (And.intro (by have := i.isLt; omega) hni))))
  intro start rem; induction rem generalizing start with
  | zero => intro h; exact And.intro (fun _ => RTC.refl _) (fun hex => by cases hex with | intro _ hi => omega)
  | succ rem' ih =>
    intro h; dsimp only [blockSeqRange]; have hrec := ih (start + 1) (by omega)
    constructor
    . intro hall
      have hcur := hall (Fin.mk start (by omega)) (Nat.le_refl _) (by dsimp only; omega)
      exact blockBranch_reach_true hA hk (res := true) t
        (blockTest_reach_true (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega)))) t u alpha
          (by dsimp [evalTest]; rw [hcur]; exact hxs (Fin.mk start (by omega))))
        (hrec.1 (fun i h1 h2 => hall i (by omega) (by omega)))
    . intro hex
      by_cases hcur : u (Fin.mk start (by omega)) = target (Fin.mk start (by omega))
      . have hex' : Exists fun i : Fin k => start + 1 <= i.val /\ i.val < start + 1 + rem' /\ Not (u i = target i) := by
          cases hex with | intro i hi =>
            by_cases hst : i.val = start
            . have hie : i = Fin.mk start (by omega) := Fin.ext hst
              rw [hie] at hi; exact False.elim (hi.2.2 hcur)
            . exact Exists.intro i (And.intro (by omega) (And.intro (by omega) hi.2.2))
        exact blockBranch_reach_true hA hk (res := false) t
          (blockTest_reach_true (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega)))) t u alpha
            (by dsimp [evalTest]; rw [hcur]; exact hxs (Fin.mk start (by omega)))) (hrec.2 hex')
      . exact blockBranch_reach_false hA hk (res := false) t
          (blockTest_reach_false (.peb (Fin.mk start (by omega)) (xs (Fin.mk start (by omega)))) t u alpha
            (fun hm => hcur ((mem_stack_iff_eq hnd (hxs (Fin.mk start (by omega)))).mp hm))) (RTC.refl _)

/-- Generic lexicographical search block starting at the current head tuple `u0`. -/
def lexSearch {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (Bpred : Block A k P) : Block A k P :=
  blockLoop2 hA hk Bpred (moveTupleToLexSucc hA hk)

/-- `lexSearch` preserves `DetWF`. -/
theorem lexSearch_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms)
    (hk : 1 <= k) {Bpred : Block A k P} {base : Nat}
    (h : Bpred.DetWF base) : (lexSearch hA hk Bpred).DetWF base :=
  blockLoop2_detWF hA hk h (moveTupleToLexSucc_detWF hA hk base)

/-- Execution specification of `lexSearch` for any predicate `Pred` on `k`-tuples. -/
theorem lexSearch_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) {Bpred : Block A k P}
    (t : RankedTree A) (alpha : PebStack t P) (Pred : (Fin k -> Node t) -> Prop)
    (hpred : forall u : Fin k -> Node t,
      (Pred u -> Reach Bpred.toNPWA t (Config.mk Bpred.entry u alpha) (Config.mk Bpred.exitT u alpha)) /\
      (Not (Pred u) -> Reach Bpred.toNPWA t (Config.mk Bpred.entry u alpha) (Config.mk Bpred.exitF u alpha))) :
    forall (u0 : Fin k -> Node t),
      (forall w : Fin k -> Node t, tupleRank t u0 <= tupleRank t w -> Pred w ->
        (forall w' : Fin k -> Node t, tupleRank t u0 <= tupleRank t w' -> tupleRank t w' < tupleRank t w ->
          Not (Pred w')) ->
        Reach (lexSearch hA hk Bpred).toNPWA t (Config.mk (lexSearch hA hk Bpred).entry u0 alpha)
          (Config.mk (lexSearch hA hk Bpred).exitT w alpha)) /\
      ((forall w : Fin k -> Node t, tupleRank t u0 <= tupleRank t w -> Not (Pred w)) ->
        Reach (lexSearch hA hk Bpred).toNPWA t (Config.mk (lexSearch hA hk Bpred).entry u0 alpha)
          (Config.mk (lexSearch hA hk Bpred).exitF (rootTuple t k) alpha)) := by
  suffices forall (rem : Nat) (u0 : Fin k -> Node t), (numNodes t) ^ k - tupleRank t u0 = rem ->
      (forall w : Fin k -> Node t, tupleRank t u0 <= tupleRank t w -> Pred w ->
        (forall w' : Fin k -> Node t, tupleRank t u0 <= tupleRank t w' -> tupleRank t w' < tupleRank t w ->
          Not (Pred w')) ->
        Reach (lexSearch hA hk Bpred).toNPWA t (Config.mk (lexSearch hA hk Bpred).entry u0 alpha)
          (Config.mk (lexSearch hA hk Bpred).exitT w alpha)) /\
      ((forall w : Fin k -> Node t, tupleRank t u0 <= tupleRank t w -> Not (Pred w)) ->
        Reach (lexSearch hA hk Bpred).toNPWA t (Config.mk (lexSearch hA hk Bpred).entry u0 alpha)
          (Config.mk (lexSearch hA hk Bpred).exitF (rootTuple t k) alpha)) from fun u0 =>
            this ((numNodes t) ^ k - tupleRank t u0) u0 rfl
  intro rem; induction rem with
  | zero => intro u0 hrem; have := tupleRank_lt t u0; omega
  | succ rem' ih =>
    intro u0 hrem; constructor
    . intro w hle hw hmin
      by_cases heq : u0 = w
      . subst heq; exact (blockLoop2_steps hA hk t (u2 := u0) (a2 := alpha)).1 ((hpred u0).1 hw)
      . have hneRank : Not (tupleRank t u0 = tupleRank t w) := fun hr => heq (tupleRank_inj t hr)
        have hltRank : tupleRank t u0 < tupleRank t w := by omega
        cases tupleLexSucc_minimal t ((tupleLt_iff_tupleRank_lt t u0 w).mpr hltRank) with | intro u1 hu1 =>
          have hr1 := tupleLexSucc_rank t hu1.1
          exact RTC.trans ((blockLoop2_steps hA hk t).2.1 ((hpred u0).2 (hmin u0 (Nat.le_refl _) hltRank))
            ((moveTupleToLexSucc_reach hA hk t u0 alpha).1 u1 hu1.1))
            ((ih u1 (by omega)).1 w (by omega) hw (fun w' h1 h2 => hmin w' (by omega) h2))
    . intro hnone
      cases hs : tupleLexSucc t u0 with
      | none =>
        exact (blockLoop2_steps hA hk t).2.2 ((hpred u0).2 (hnone u0 (Nat.le_refl _)))
          ((moveTupleToLexSucc_reach hA hk t u0 alpha).2 hs)
      | some u1 =>
        have hr1 := tupleLexSucc_rank t hs
        exact RTC.trans ((blockLoop2_steps hA hk t).2.1 ((hpred u0).2 (hnone u0 (Nat.le_refl _)))
          ((moveTupleToLexSucc_reach hA hk t u0 alpha).1 u1 hs))
          ((ih u1 (by omega)).2 (fun w hw => hnone w (by omega)))

/-! ## Section 3: Repaired Sipser `t_k(v)` Backward DFS and Negative Controls -/

/-- Pure-`Init` pigeonhole bound: a duplicate-free list of naturals `< N` has length `<= N`. -/
theorem nodup_lt_length_le : forall (N : Nat) (L : List Nat),
    L.Nodup -> (forall x : Nat, Membership.mem L x -> x < N) -> L.length <= N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.Mem.head _)) (Nat.not_lt_zero x)
  | N + 1, L, hnd, hlt => by
    let F := L.filter (fun x => decide (Not (x = N)))
    have hFnd : F.Nodup := List.Pairwise.filter _ hnd
    have hFlt : forall x : Nat, Membership.mem F x -> x < N := fun x hm => by
      have hp := List.mem_filter.mp hm
      have hne : Not (x = N) := of_decide_eq_true hp.2
      have h1 := hlt x hp.1; omega
    have ih := nodup_lt_length_le N F hFnd hFlt
    have hlen : forall (xs : List Nat), xs.Nodup ->
        xs.length <= (xs.filter (fun x => decide (Not (x = N)))).length + 1 := by
      intro xs; induction xs with
      | nil => intro _; exact Nat.zero_le 1
      | cons a tl iht =>
        intro hndA
        simp only [List.nodup_cons] at hndA
        by_cases ha : a = N
        . subst ha
          have hfilt : (a :: tl).filter (fun x => decide (Not (x = a))) = tl := by
            have hdec : decide (Not (a = a)) = false := decide_eq_false (fun h => h rfl)
            rw [List.filter_cons, hdec]; simp only [Bool.false_eq_true, ite_false]
            exact List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun heq => hndA.1 (by rw [<- heq]; exact hy)))
          rw [hfilt, List.length_cons]; exact Nat.le_refl _
        . have hdec : decide (Not (a = N)) = true := decide_eq_true ha
          rw [List.filter_cons, hdec]; simp only [ite_true, List.length_cons]
          have := iht hndA.2; omega
    have h1 := hlen L hnd
    have hFeq : F.length = (L.filter (fun x => decide (Not (x = N)))).length := rfl
    omega

/-- Root-trimmed relation `SipserEdge R v a b`: `a != v /\ R a b` (Section 4, p. 9). -/
def SipserEdge {alpha : Type} (R : alpha -> alpha -> Prop) (v a b : alpha) : Prop :=
  Not (a = v) /\ R a b

/-- Reachability to `v` under `R` coincides with reachability under `SipserEdge R v`. -/
theorem rtc_iff_rtc_sipserEdge {alpha : Type} (R : alpha -> alpha -> Prop) (v u : alpha) :
    RTC R u v <-> RTC (SipserEdge R v) u v := by
  constructor
  . intro h
    suffices forall a b, RTC R a b -> b = v -> RTC (SipserEdge R v) a v from this u v h rfl
    intro a b hab; induction hab with
    | refl _ => intro hbv; rw [hbv]; exact RTC.refl v
    | @step x y z hxy _ ih =>
      intro hzv
      by_cases hxv : x = v
      . rw [hxv]; exact RTC.refl v
      . exact RTC.step (And.intro hxv hxy) (ih hzv)
  . exact RTC.mono (fun _ _ h => h.2)

/-- Exact distance `d` from `u` to root `v` in the Sipser tree `t_k(v)`. -/
inductive SipserDist {alpha : Type} (R : alpha -> alpha -> Prop) (v : alpha) : alpha -> Nat -> Prop where
  -- Root `v` lies at distance `0`.
  | zero : SipserDist R v v 0
  -- Non-root `a != v` with edge `R a b` to distance `d` lies at distance `d + 1`.
  | succ {a b : alpha} {d : Nat} (hne : Not (a = v)) (hab : R a b) (hb : SipserDist R v b d) :
      SipserDist R v a (d + 1)

/-- `RTC (SipserEdge R v) u v` iff `u` has some finite `SipserDist` to `v`. -/
theorem rtc_sipserEdge_iff_dist {alpha : Type} (R : alpha -> alpha -> Prop) (v u : alpha) :
    RTC (SipserEdge R v) u v <-> Exists fun d : Nat => SipserDist R v u d := by
  constructor
  . intro h
    suffices forall a b, RTC (SipserEdge R v) a b -> b = v -> Exists fun d : Nat =>
      SipserDist R v a d from this u v h rfl
    intro a b hab; induction hab with
    | refl _ => intro hbv; subst hbv; exact Exists.intro 0 SipserDist.zero
    | step hxy _ ih =>
      intro hzv
      cases ih hzv with | intro d hd => exact Exists.intro (d + 1) (SipserDist.succ hxy.1 hxy.2 hd)
  . intro h; cases h with | intro d hd =>
      induction hd with
      | zero => exact RTC.refl v
      | succ hne hab _ ih => exact RTC.step (And.intro hne hab) ih

/-- In a functional graph, `SipserDist` to `v` is unique. -/
theorem sipserDist_unique {alpha : Type} {R : alpha -> alpha -> Prop}
    (hfunc : forall a b1 b2, R a b1 -> R a b2 -> b1 = b2) {v u : alpha} {d1 d2 : Nat}
    (h1 : SipserDist R v u d1) (h2 : SipserDist R v u d2) : d1 = d2 := by
  induction h1 generalizing d2 with
  | zero =>
    cases h2 with | zero => rfl | succ hne _ _ => exact absurd rfl hne
  | succ hne1 hab1 _ ih =>
    cases h2 with
    | zero => exact absurd rfl hne1
    | succ _ hab2 hb2 =>
      have heq := hfunc _ _ _ hab1 hab2; subst heq
      exact congrArg Nat.succ (ih hb2)

/-- Every vertex in `t_k(v)` has strictly fewer than `(numNodes t) ^ k` steps to `v`. -/
theorem sipserDist_lt_pow {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {R : (Fin k -> Node t) -> (Fin k -> Node t) -> Prop}
    (hfunc : forall a b1 b2, R a b1 -> R a b2 -> b1 = b2) {v u : Fin k -> Node t} {d : Nat}
    (hd : SipserDist R v u d) : d < (numNodes t) ^ k := by
  have hlist : forall {w : Fin k -> Node t} {m : Nat}, SipserDist R v w m ->
      Exists fun L : List Nat => L.length = m + 1 /\ L.Nodup /\
        (forall r : Nat, Membership.mem L r ->
          Exists fun x : Fin k -> Node t => Exists fun dx : Nat =>
            dx <= m /\ SipserDist R v x dx /\ tupleRank t x = r) := by
    intro w m hdm; induction hdm with
    | zero =>
      refine Exists.intro [tupleRank t v] (And.intro rfl (And.intro (by simp) fun r hr => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact Exists.intro v (Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro SipserDist.zero hr.symm)))
    | @succ a b dm hne hab hdb ih =>
      cases ih with | intro L hL =>
        refine Exists.intro (tupleRank t a :: L) (And.intro (by simp [hL.1]) (And.intro ?_ ?_))
        . rw [List.nodup_cons]; refine And.intro (fun hm => ?_) hL.2.1
          cases hL.2.2 (tupleRank t a) hm with | intro x hx => cases hx with | intro dx hdx =>
            have hxa : x = a := tupleRank_inj t hdx.2.2
            subst hxa
            have hdeq := sipserDist_unique hfunc hdx.2.1 (SipserDist.succ hne hab hdb)
            omega
        . intro r hr; cases List.mem_cons.mp hr with
          | inl hh =>
            exact Exists.intro a (Exists.intro (dm + 1)
              (And.intro (Nat.le_refl _) (And.intro (SipserDist.succ hne hab hdb) hh.symm)))
          | inr ht =>
            cases hL.2.2 r ht with | intro x hx => cases hx with | intro dx hdx =>
              exact Exists.intro x (Exists.intro dx (And.intro (Nat.le_succ_of_le hdx.1) hdx.2))
  cases hlist hd with | intro L hL =>
    have hlt : forall r : Nat, Membership.mem L r -> r < (numNodes t) ^ k := fun r hr => by
      cases hL.2.2 r hr with | intro x hx => cases hx with | intro _ hdx => rw [<- hdx.2.2]; exact tupleRank_lt t x
    have hle := nodup_lt_length_le ((numNodes t) ^ k) L hL.2.1 hlt
    omega

/-- Well-ordering helper for `Fin k -> Node t`: any nonempty predicate above `minRank` has a
minimum-rank witness. -/
theorem exists_min_tupleRank {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (P : (Fin k -> Node t) -> Prop) (minRank : Nat)
    (hex : Exists fun w : Fin k -> Node t => minRank <= tupleRank t w /\ P w) :
    Exists fun w : Fin k -> Node t => minRank <= tupleRank t w /\ P w /\
      forall w' : Fin k -> Node t, minRank <= tupleRank t w' -> tupleRank t w' < tupleRank t w -> Not (P w') := by
  suffices forall (n : Nat),
      (Exists fun w : Fin k -> Node t => minRank <= tupleRank t w /\ tupleRank t w < n /\ P w) ->
      Exists fun w : Fin k -> Node t => minRank <= tupleRank t w /\ P w /\
        forall w' : Fin k -> Node t, minRank <= tupleRank t w' -> tupleRank t w' < tupleRank t w -> Not (P w') by
    cases hex with | intro w hw =>
      exact this ((numNodes t) ^ k) (Exists.intro w (And.intro hw.1 (And.intro (tupleRank_lt t w) hw.2)))
  intro n; induction n with
  | zero => intro h; cases h with | intro _ hw => exact absurd hw.2.1 (Nat.not_lt_zero _)
  | succ n' ih =>
    intro h
    by_cases hprev : Exists fun w : Fin k -> Node t => minRank <= tupleRank t w /\ tupleRank t w < n' /\ P w
    . exact ih hprev
    . cases h with | intro w hw =>
        refine Exists.intro w (And.intro hw.1 (And.intro hw.2.2 fun w' h1 h2 => fun hp' => ?_))
        have hlt : tupleRank t w' < n' := by omega
        exact hprev (Exists.intro w' (And.intro h1 (And.intro hlt hp')))

/-- Subtree reachability decomposition in a functional Sipser tree `t_k(v)`: `target` lies in the
subtree of `cur` iff `target = cur` or `target` lies in the subtree of some child `c != v` with `R c cur`. -/
theorem sipser_subtree_split {alpha : Type} {R : alpha -> alpha -> Prop} {v cur target : alpha} :
    RTC (SipserEdge R v) target cur <->
      target = cur \/ Exists fun c : alpha => Not (c = v) /\ R c cur /\ RTC (SipserEdge R v) target c := by
  constructor
  . intro h; induction h with
    | refl _ => exact Or.inl rfl
    | @step a b _ hab hbc ih =>
      cases ih with
      | inl hbcEq => subst hbcEq; exact Or.inr (Exists.intro a (And.intro hab.1 (And.intro hab.2 (RTC.refl a))))
      | inr hex => cases hex with | intro c hc =>
          exact Or.inr (Exists.intro c (And.intro hc.1 (And.intro hc.2.1 (RTC.step hab hc.2.2))))
  . intro h; cases h with
    | inl heq => rw [heq]; exact RTC.refl cur
    | inr hex => cases hex with | intro c hc => exact RTC.step_right hc.2.2 (And.intro hc.1 hc.2.1)

/-- Polymorphic repaired Sipser `t_k(v)` backward DFS theorem: any transition system implementing
the 6 descend/ascend transitions (with strict `z' >_{lex} x' /\ z' != v` on right-sibling search)
decides `RTC R target v` in finite steps. -/
theorem sipser_dfs_generic {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {State : Type} (StepS : State -> State -> Prop)
    (descState ascState : (Fin k -> Node t) -> State) (accState rejState : State)
    (R : (Fin k -> Node t) -> (Fin k -> Node t) -> Prop)
    (hfunc : forall a b1 b2, R a b1 -> R a b2 -> b1 = b2)
    (target v : Fin k -> Node t)
    (hDescAcc : forall u, u = target -> StepS (descState u) accState)
    (hDescChild : forall u c, Not (u = target) -> Not (c = v) -> R c u ->
      (forall w', tupleRank t w' < tupleRank t c -> Not (Not (w' = v) /\ R w' u)) ->
      StepS (descState u) (descState c))
    (hDescNoChild : forall u, Not (u = target) ->
      (forall w, Not (Not (w = v) /\ R w u)) -> StepS (descState u) (ascState u))
    (hAscRej : StepS (ascState v) rejState)
    (hAscSib : forall u par s, Not (u = v) -> R u par ->
      tupleRank t u < tupleRank t s -> Not (s = v) -> R s par ->
      (forall w', tupleRank t u < tupleRank t w' -> tupleRank t w' < tupleRank t s ->
        Not (Not (w' = v) /\ R w' par)) ->
      StepS (ascState u) (descState s))
    (hAscPar : forall u par, Not (u = v) -> R u par ->
      (forall w, tupleRank t u < tupleRank t w -> Not (Not (w = v) /\ R w par)) ->
      StepS (ascState u) (ascState par)) :
    (RTC R target v -> RTC StepS (descState v) accState) /\
    (Not (RTC R target v) -> RTC StepS (descState v) rejState) := by
  have hsub : forall (rem : Nat) (cur : Fin k -> Node t) (d : Nat),
      SipserDist R v cur d -> (numNodes t) ^ k - d = rem ->
      (RTC (SipserEdge R v) target cur -> RTC StepS (descState cur) accState) /\
      (Not (RTC (SipserEdge R v) target cur) -> RTC StepS (descState cur) (ascState cur)) := by
    intro rem; induction rem with
    | zero => intro cur d hd hrem; have := sipserDist_lt_pow t hfunc hd; omega
    | succ rem' ih =>
      intro cur d hd hrem
      have htail : forall (rrem : Nat) (prev : Fin k -> Node t),
          Not (prev = v) -> R prev cur -> (numNodes t) ^ k - (tupleRank t prev + 1) <= rrem ->
          ((Exists fun c => tupleRank t prev < tupleRank t c /\ Not (c = v) /\ R c cur /\
              RTC (SipserEdge R v) target c) ->
            RTC StepS (ascState prev) accState) /\
          ((forall c, tupleRank t prev < tupleRank t c -> Not (c = v) -> R c cur ->
              Not (RTC (SipserEdge R v) target c)) ->
            RTC StepS (ascState prev) (ascState cur)) := by
        intro rrem; induction rrem with
        | zero =>
          intro prev hneP hRp hrrem
          have hno : forall w, tupleRank t prev < tupleRank t w -> Not (Not (w = v) /\ R w cur) := fun w hlt _ => by
            have := tupleRank_lt t w; omega
          refine And.intro (fun hex => ?_) (fun _ => RTC.of_rel (hAscPar prev cur hneP hRp hno))
          cases hex with | intro c hc => exact False.elim (hno c hc.1 (And.intro hc.2.1 hc.2.2.1))
        | succ rrem' ihr =>
          intro prev hneP hRp hrrem
          by_cases hexSib : Exists fun w => tupleRank t prev + 1 <= tupleRank t w /\ (Not (w = v) /\ R w cur)
          . cases exists_min_tupleRank t (fun w => Not (w = v) /\ R w cur) (tupleRank t prev + 1) hexSib with
            | intro s hs =>
              have hstepS : StepS (ascState prev) (descState s) :=
                hAscSib prev cur s hneP hRp (by omega) hs.2.1.1 hs.2.1.2 (fun w' h1 h2 => hs.2.2 w' (by omega) h2)
              have hsDist : SipserDist R v s (d + 1) := SipserDist.succ hs.2.1.1 hs.2.1.2 hd
              have hsSub := ih s (d + 1) hsDist (by have := sipserDist_lt_pow t hfunc hsDist; omega)
              have hltS := tupleRank_lt t s
              have hNext := ihr s hs.2.1.1 hs.2.1.2 (by omega)
              constructor
              . intro hexT
                by_cases hinS : RTC (SipserEdge R v) target s
                . exact RTC.step hstepS (hsSub.1 hinS)
                . have hexAfter : Exists fun c => tupleRank t s < tupleRank t c /\ Not (c = v) /\ R c cur /\
                      RTC (SipserEdge R v) target c := by
                    cases hexT with | intro c hc =>
                      cases Nat.lt_or_ge (tupleRank t c) (tupleRank t s) with
                      | inl hlt => exact False.elim (hs.2.2 c (by omega) hlt (And.intro hc.2.1 hc.2.2.1))
                      | inr hge =>
                        cases Nat.eq_or_lt_of_le hge with
                        | inl heq =>
                          have hcs : c = s := tupleRank_inj t heq.symm
                          subst hcs; exact False.elim (hinS hc.2.2.2)
                        | inr hgt => exact Exists.intro c (And.intro hgt hc.2)
                  exact RTC.step hstepS (RTC.trans (hsSub.2 hinS) (hNext.1 hexAfter))
              . intro hnoT
                have hnoS : Not (RTC (SipserEdge R v) target s) := hnoT s (by omega) hs.2.1.1 hs.2.1.2
                exact RTC.step hstepS (RTC.trans (hsSub.2 hnoS)
                  (hNext.2 (fun c hgt hnv hrc => hnoT c (by omega) hnv hrc)))
          . have hno : forall w, tupleRank t prev < tupleRank t w -> Not (Not (w = v) /\ R w cur) := fun w hlt hw =>
              hexSib (Exists.intro w (And.intro (by omega) hw))
            refine And.intro (fun hex => ?_) (fun _ => RTC.of_rel (hAscPar prev cur hneP hRp hno))
            cases hex with | intro c hc => exact False.elim (hno c hc.1 (And.intro hc.2.1 hc.2.2.1))
      by_cases hEq : cur = target
      . refine And.intro (fun _ => RTC.of_rel (hDescAcc cur hEq))
          (fun hnot => False.elim (hnot (by rw [hEq]; exact RTC.refl target)))
      . by_cases hexCh : Exists fun w => 0 <= tupleRank t w /\ (Not (w = v) /\ R w cur)
        . cases exists_min_tupleRank t (fun w => Not (w = v) /\ R w cur) 0 hexCh with | intro c hc =>
            have hstepC : StepS (descState cur) (descState c) :=
              hDescChild cur c hEq hc.2.1.1 hc.2.1.2 (fun w' hlt => hc.2.2 w' (Nat.zero_le _) hlt)
            have hcDist : SipserDist R v c (d + 1) := SipserDist.succ hc.2.1.1 hc.2.1.2 hd
            have hcSub := ih c (d + 1) hcDist (by have := sipserDist_lt_pow t hfunc hcDist; omega)
            have hTail := htail ((numNodes t) ^ k - (tupleRank t c + 1)) c hc.2.1.1 hc.2.1.2 (Nat.le_refl _)
            constructor
            . intro hin
              by_cases hinC : RTC (SipserEdge R v) target c
              . exact RTC.step hstepC (hcSub.1 hinC)
              . have hexAfter : Exists fun c2 => tupleRank t c < tupleRank t c2 /\ Not (c2 = v) /\ R c2 cur /\
                    RTC (SipserEdge R v) target c2 := by
                  cases sipser_subtree_split.mp hin with
                  | inl hte => exact absurd hte.symm hEq
                  | inr hex => cases hex with | intro c2 hc2 =>
                      cases Nat.lt_or_ge (tupleRank t c2) (tupleRank t c) with
                      | inl hlt => exact False.elim (hc.2.2 c2 (Nat.zero_le _) hlt (And.intro hc2.1 hc2.2.1))
                      | inr hge =>
                        cases Nat.eq_or_lt_of_le hge with
                        | inl heq =>
                          have hcc : c2 = c := tupleRank_inj t heq.symm
                          subst hcc; exact False.elim (hinC hc2.2.2)
                        | inr hgt => exact Exists.intro c2 (And.intro hgt hc2)
                exact RTC.step hstepC (RTC.trans (hcSub.2 hinC) (hTail.1 hexAfter))
            . intro hnot
              have hnotC : Not (RTC (SipserEdge R v) target c) := fun hinC =>
                hnot (sipser_subtree_split.mpr (Or.inr (Exists.intro c (And.intro hc.2.1.1 (And.intro hc.2.1.2 hinC)))))
              exact RTC.step hstepC (RTC.trans (hcSub.2 hnotC) (hTail.2 (fun c2 _ hnv hrc hin2 =>
                hnot (sipser_subtree_split.mpr (Or.inr (Exists.intro c2 (And.intro hnv (And.intro hrc hin2))))))))
        . have hnoCh : forall w, Not (Not (w = v) /\ R w cur) := fun w hw =>
            hexCh (Exists.intro w (And.intro (Nat.zero_le _) hw))
          refine And.intro (fun hin => ?_) (fun _ => RTC.of_rel (hDescNoChild cur hEq hnoCh))
          cases sipser_subtree_split.mp hin with
          | inl hte => exact absurd hte.symm hEq
          | inr hex => cases hex with | intro c hc => exact False.elim (hnoCh c (And.intro hc.1 hc.2.1))
  have hroot := hsub ((numNodes t) ^ k - 0) v 0 SipserDist.zero rfl
  constructor
  . intro hr; exact hroot.1 ((rtc_iff_rtc_sipserEdge R v target).mp hr)
  . intro hnr
    have hnotE : Not (RTC (SipserEdge R v) target v) := fun he => hnr ((rtc_iff_rtc_sipserEdge R v target).mpr he)
    exact RTC.step_right (hroot.2 hnotE) hAscRej

/-- Explicit descend/ascend traversal mode bit for concrete Sipser DFS witnesses. -/
inductive SipserMode where
  -- Descending into a vertex for the first time.
  | descend : SipserMode
  -- Returning to a vertex after finishing its subtree.
  | ascend : SipserMode
  deriving DecidableEq

/-- Negative Control 1 graph (`{(0, 1), (1, 1), (2, 2)}`, functional with self-loop at `v = 1`). -/
def loopCEGraph (a b : Fin 3) : Bool :=
  (decide (a.val = 0) && decide (b.val = 1)) ||
  (decide (a.val = 1) && decide (b.val = 1)) ||
  (decide (a.val = 2) && decide (b.val = 2))

/-- `loopCEGraph` is functional. -/
theorem loopCEGraph_functional (a b1 b2 : Fin 3)
    (h1 : loopCEGraph a b1 = true) (h2 : loopCEGraph a b2 = true) : b1 = b2 := by
  cases a with | mk va ha => cases b1 with | mk v1 h1' => cases b2 with | mk v2 h2' =>
    match va, v1, v2 with
    | 0, 1, 1 | 1, 1, 1 | 2, 2, 2 => rfl
    | 0, 0, _ | 0, 2, _ | 0, 1, 0 | 0, 1, 2
    | 1, 0, _ | 1, 2, _ | 1, 1, 0 | 1, 1, 2
    | 2, 0, _ | 2, 1, _ | 2, 2, 0 | 2, 2, 1 => simp [loopCEGraph] at h1 h2

/-- First element `x : Fin m` matching a Boolean predicate, or `none`. -/
def findFinBool : (m : Nat) -> (Fin m -> Bool) -> Option (Fin m)
  | 0, _ => none
  | m + 1, p =>
    match findFinBool m (fun i => p (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) with
    | some j => some (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt))
    | none => if p (Fin.mk m (Nat.lt_succ_self m)) then some (Fin.mk m (Nat.lt_succ_self m)) else none

/-- Unrepaired literal p. 10 para 3 Sipser step omitting `z' != v` in right-sibling search. -/
def buggySipserStep {m : Nat} (G : Fin m -> Fin m -> Bool) (v target : Fin m) :
    Prod SipserMode (Fin m) -> Option (Prod SipserMode (Fin m))
  | Prod.mk .descend cur =>
    if cur = target then none
    else match findFinBool m (fun c => decide (Not (c = v)) && G c cur) with
      | some c => some (Prod.mk .descend c)
      | none => some (Prod.mk .ascend cur)
  | Prod.mk .ascend cur =>
    if cur = v then none
    else match findFinBool m (fun par => G cur par) with
      | none => none
      | some par =>
        match findFinBool m (fun z => decide (cur.val < z.val) && G z par) with
        | some s => some (Prod.mk .descend s)
        | none => some (Prod.mk .ascend par)

/-- Repaired Sipser step enforcing `z' >_{lex} x' /\ z' != v` in right-sibling search. -/
def repairedSipserStep {m : Nat} (G : Fin m -> Fin m -> Bool) (v target : Fin m) :
    Prod SipserMode (Fin m) -> Option (Prod SipserMode (Fin m))
  | Prod.mk .descend cur =>
    if cur = target then none
    else match findFinBool m (fun c => decide (Not (c = v)) && G c cur) with
      | some c => some (Prod.mk .descend c)
      | none => some (Prod.mk .ascend cur)
  | Prod.mk .ascend cur =>
    if cur = v then none
    else match findFinBool m (fun par => G cur par) with
      | none => none
      | some par =>
        match findFinBool m (fun z => decide (cur.val < z.val) && decide (Not (z = v)) && G z par) with
        | some s => some (Prod.mk .descend s)
        | none => some (Prod.mk .ascend par)

/-- Iterate an optional step function `n` times. -/
def iterOpt {alpha : Type} (f : alpha -> Option alpha) : Nat -> alpha -> Option alpha
  | 0, x => some x
  | n + 1, x => match f x with | none => none | some y => iterOpt f n y

/-- Negative Control 1: on `{(0, 1), (1, 1), (2, 2)}` with `v = 1, target = 2`, omitting `z' != v`
loops infinitely in the 3-step cycle `(descend, 1) -> (descend, 0) -> (ascend, 0) -> (descend, 1)`. -/
theorem buggySipser_loops_forever :
    let v1 : Fin 3 := Fin.mk 1 (by decide)
    let x2 : Fin 3 := Fin.mk 2 (by decide)
    let f := buggySipserStep loopCEGraph v1 x2
    (forall n : Nat, iterOpt f (3 * n) (Prod.mk .descend v1) = some (Prod.mk .descend v1)) /\
    (forall n : Nat, Not (iterOpt f n (Prod.mk .descend v1) = none)) /\
    iterOpt (repairedSipserStep loopCEGraph v1 x2) 4 (Prod.mk .descend v1) = none := by
  let v0 : Fin 3 := Fin.mk 0 (by decide)
  let v1 : Fin 3 := Fin.mk 1 (by decide)
  let x2 : Fin 3 := Fin.mk 2 (by decide)
  let f := buggySipserStep loopCEGraph v1 x2
  have hs1 : f (Prod.mk .descend v1) = some (Prod.mk .descend v0) := by decide
  have hs2 : f (Prod.mk .descend v0) = some (Prod.mk .ascend v0) := by decide
  have hs3 : f (Prod.mk .ascend v0) = some (Prod.mk .descend v1) := by decide
  have hcyc : forall n : Nat, iterOpt f (3 * n) (Prod.mk .descend v1) = some (Prod.mk .descend v1) := by
    intro n; induction n with
    | zero => rfl
    | succ n' ih =>
      have h3 : 3 * (n' + 1) = 3 * n' + 3 := by omega
      rw [h3]
      show iterOpt f (3 * n' + 3) (Prod.mk .descend v1) = some (Prod.mk .descend v1)
      have hstep3 : forall m, iterOpt f (m + 3) (Prod.mk .descend v1) = iterOpt f m (Prod.mk .descend v1) := by
        intro m; simp only [iterOpt, hs1, hs2, hs3]
      rw [hstep3 (3 * n')]; exact ih
  refine And.intro hcyc (And.intro (fun n => ?_) (by decide))
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hadd : forall (a b : Nat) (s0 s1 : Prod SipserMode (Fin 3)),
      iterOpt f a s0 = some s1 -> iterOpt f (a + b) s0 = iterOpt f b s1 := by
    intro a; induction a with
    | zero => intro b s0 s1 h; simp only [iterOpt, Option.some.injEq] at h; rw [Nat.zero_add, h]
    | succ a' iha =>
      intro b s0 s1 h; simp only [iterOpt] at h
      cases hfx : f s0 with
      | none => rw [hfx] at h; cases h
      | some y =>
        rw [hfx] at h
        rw [Nat.succ_add]; simp only [iterOpt, hfx]; exact iha b y s1 h
  rw [hdiv, hadd (3 * (n / 3)) (n % 3) _ _ (hcyc (n / 3))]
  match n % 3, hlt with
  | 0, _ => simp [iterOpt]
  | 1, _ => simp [iterOpt, hs1]
  | 2, _ => simp [iterOpt, hs1, hs2]

/-- Negative Control 2 graph (`{(1, 0), (1, 3), (2, 3)}`, non-functional at vertex `1`). -/
def nonFuncCEGraph (a b : Fin 4) : Bool :=
  (decide (a.val = 1) && decide (b.val = 0)) ||
  (decide (a.val = 1) && decide (b.val = 3)) ||
  (decide (a.val = 2) && decide (b.val = 3))

/-- Negative Control 2: on non-functional `{(1, 0), (1, 3), (2, 3)}`, vertex `2` reaches `3` in 1
step, yet Sipser backward DFS from `v = 3` follows `1 -> 0` (the least parent of `1`) and halts in
4 steps without ever visiting `2`. -/
theorem sipser_nonfunc_misses_reachable :
    let v2 : Fin 4 := Fin.mk 2 (by decide)
    let v3 : Fin 4 := Fin.mk 3 (by decide)
    let f := repairedSipserStep nonFuncCEGraph v3 v2
    RTC (fun a b => nonFuncCEGraph a b = true) v2 v3 /\
    iterOpt f 4 (Prod.mk .descend v3) = none /\
    (forall n : Nat, Not (iterOpt f n (Prod.mk .descend v3) = some (Prod.mk .descend v2))) := by
  let v0 : Fin 4 := Fin.mk 0 (by decide)
  let v1 : Fin 4 := Fin.mk 1 (by decide)
  let v2 : Fin 4 := Fin.mk 2 (by decide)
  let v3 : Fin 4 := Fin.mk 3 (by decide)
  let f := repairedSipserStep nonFuncCEGraph v3 v2
  refine And.intro (RTC.of_rel (by decide)) (And.intro (by decide) (fun n => ?_))
  cases n with
  | zero => decide
  | succ n1 => cases n1 with
    | zero => decide
    | succ n2 => cases n2 with
      | zero => decide
      | succ n3 => cases n3 with
        | zero => decide
        | succ n4 =>
          have h0 : f (Prod.mk .descend v3) = some (Prod.mk .descend v1) := by decide
          have h1 : f (Prod.mk .descend v1) = some (Prod.mk .ascend v1) := by decide
          have h2 : f (Prod.mk .ascend v1) = some (Prod.mk .ascend v0) := by decide
          have h3 : f (Prod.mk .ascend v0) = none := by decide
          change Not (iterOpt f (n4 + 4) (Prod.mk .descend v3) = some (Prod.mk .descend v2))
          dsimp only [iterOpt]
          rw [h0]; dsimp only [iterOpt]; rw [h1]; dsimp only [iterOpt]; rw [h2]; dsimp only [iterOpt]; rw [h3]
          intro h; cases h

end PNP.EngelfrietH07PebbleBlockCore
