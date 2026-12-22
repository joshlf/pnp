/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore

/-!
# Concrete Searchable Graph Families (Engelfriet-Hoogeboom 2007, Section 7)

This module formalizes the concrete searchable graph families and explicit deterministic guides
from Section 7 (pp. 19-21) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Per-State Dispatch Helpers and Finite Pigeonhole (`mkSrcGNPWA`):**
   - Uniform per-state instruction-table constructor establishing `GNPWA.IsDet`, `GNPWA.NoJumps`,
     halting states, and exact one-step transitions without quadratic case explosion.
2. **Rooted Tree Graphs and Ranked Trees as Locally Injective Graphs (pp. 19-20):**
   - `IsRootedTreeGraph` (encompassing ranked trees, binary trees with missing children, and
     first-child/next-sibling encodings of unranked ordered trees), its `0`-pebble `1`-head
     `NoJumps` deterministic guide `rootedTreeGuide`, and `rootedTreeGraph_searchable`.
   - `rankedTreeToGraph` embedding every `RankedTree A` into `LabeledGraph (treeGraphSyms A)`,
     proving `rankedTreeToGraph_isRootedTreeGraph` and `rankedTreeGraph_searchable`.
3. **Example 7.2 - Bracelet Graphs (p. 20):**
   - `IsBraceletGraph` (locally injective weakly connected graphs in which every node has a
     unique incoming edge: a single directed cycle with finite rooted trees hanging off it),
     its `1`-pebble `1`-head `NoJumps` deterministic guide `braceletGuide`, and
     `example7_2_bracelets_searchable`.
   - Leaf-to-root identification `rankedTreeLeafToBracelet` turning any non-trivial ranked tree
     with a chosen leaf into a bracelet graph, plus a concrete `5`-node charm-bracelet witness
     `example7_2_witnessGraph`.
4. **2D Toruses / Cyclic Grids (pp. 20-21):**
   - `torus2DGraph`, `IsTorus2DGraph`, its `2`-pebble `1`-head `NoJumps` deterministic
     row-by-row guide `torus2DGuide`, `torus2D_searchable`, `torus2D_nodeLabelInsensitive`, and
     a concrete `3 x 3` torus witness `torus3x3Witness`.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore

namespace PNP.EngelfrietH07SearchableFamiliesCore

/-! ## Section 1: Per-State Dispatch Helpers and Finite Pigeonhole -/

/-- Construct a `GNPWA` from a per-state instruction table `instrsAt`. -/
def mkSrcGNPWA {numSyms k : Nat} (Q P : Nat) (init : Fin Q) (acc : Fin Q -> Bool)
    (instrsAt : Fin Q -> List (GPebInstr numSyms k Q P)) : GNPWA numSyms k where
  numStates := Q
  numPebbles := P
  init := init
  acc := acc
  instrs := (List.finRange Q).flatMap instrsAt

/-- Membership characterization for `mkSrcGNPWA` when every instruction in `instrsAt q` has
source state `q`. -/
theorem mem_mkSrcGNPWA_iff {numSyms k Q P : Nat} {init : Fin Q} {acc : Fin Q -> Bool}
    {instrsAt : Fin Q -> List (GPebInstr numSyms k Q P)}
    (hsrc : forall q ins, Membership.mem (instrsAt q) ins -> ins.src = q)
    (ins : GPebInstr numSyms k Q P) :
    Membership.mem (mkSrcGNPWA Q P init acc instrsAt).instrs ins <->
      Membership.mem (instrsAt ins.src) ins := by
  unfold mkSrcGNPWA; dsimp only
  rw [List.mem_flatMap]
  constructor
  . intro h
    cases h with | intro q hq =>
    have hqeq : ins.src = q := hsrc q ins hq.2
    rw [hqeq]; exact hq.2
  . intro h
    exact Exists.intro ins.src (And.intro (List.mem_finRange ins.src) h)

/-- Determinism criterion for `mkSrcGNPWA`: it suffices that each state's local list is
deterministic and source-consistent. -/
theorem mkSrcGNPWA_isDet {numSyms k Q P : Nat} {init : Fin Q} {acc : Fin Q -> Bool}
    {instrsAt : Fin Q -> List (GPebInstr numSyms k Q P)}
    (hsrc : forall q ins, Membership.mem (instrsAt q) ins -> ins.src = q)
    (hdet : forall q i1 i2, Membership.mem (instrsAt q) i1 -> Membership.mem (instrsAt q) i2 ->
      Not (i1 = i2) -> GPebLabel.IsComplement i1.lbl i2.lbl) :
    (mkSrcGNPWA Q P init acc instrsAt).IsDet := by
  intro i1 i2 hm1 hm2 hseq hne
  have h1 := (mem_mkSrcGNPWA_iff hsrc i1).mp hm1
  have h2 := (mem_mkSrcGNPWA_iff hsrc i2).mp hm2
  rw [<- hseq] at h2
  exact hdet i1.src i1 i2 h1 h2 hne

/-- `NoJumps` criterion for `mkSrcGNPWA`. -/
theorem mkSrcGNPWA_noJumps {numSyms k Q P : Nat} {init : Fin Q} {acc : Fin Q -> Bool}
    {instrsAt : Fin Q -> List (GPebInstr numSyms k Q P)}
    (hnj : forall q ins, Membership.mem (instrsAt q) ins -> ins.lbl.IsNoJump) :
    (mkSrcGNPWA Q P init acc instrsAt).NoJumps := by
  intro ins hm
  unfold mkSrcGNPWA at hm; dsimp only at hm
  cases List.mem_flatMap.mp hm with | intro q hq =>
  exact hnj q ins hq.2

/-- Any state with `instrsAt q = []` is halting in `mkSrcGNPWA`. -/
theorem mkSrcGNPWA_halting_of_nil {numSyms k Q P : Nat} {init : Fin Q} {acc : Fin Q -> Bool}
    {instrsAt : Fin Q -> List (GPebInstr numSyms k Q P)}
    (hsrc : forall q ins, Membership.mem (instrsAt q) ins -> ins.src = q)
    {g : LabeledGraph numSyms} {c : GConfig (mkSrcGNPWA Q P init acc instrsAt) g}
    (hnil : instrsAt c.state = []) :
    GIsHalting (mkSrcGNPWA Q P init acc instrsAt) g c := by
  intro c' hst
  cases hst with | intro ins hins =>
  have hm := (mem_mkSrcGNPWA_iff hsrc ins).mp hins.1
  rw [<- hins.2.1, hnil] at hm
  cases hm

/-- Local determinism helper for a singleton instruction list `[ins]`. -/
theorem localDet_singleton {numSyms k Q P : Nat} (ins : GPebInstr numSyms k Q P) :
    forall i1 i2, Membership.mem [ins] i1 -> Membership.mem [ins] i2 ->
      Not (i1 = i2) -> GPebLabel.IsComplement i1.lbl i2.lbl := by
  intro i1 i2 h1 h2 hne
  have e1 := List.mem_singleton.mp h1
  have e2 := List.mem_singleton.mp h2
  exact absurd (e1.trans e2.symm) hne

/-- Local determinism helper for a complementary `posTest`/`negTest` pair from `q`. -/
theorem localDet_testPair {numSyms k Q P : Nat} (q d1 d2 : Fin Q) (t : GPebTest numSyms k P) :
    forall i1 i2,
      Membership.mem [GPebInstr.mk q (.posTest t) d1, GPebInstr.mk q (.negTest t) d2] i1 ->
      Membership.mem [GPebInstr.mk q (.posTest t) d1, GPebInstr.mk q (.negTest t) d2] i2 ->
      Not (i1 = i2) -> GPebLabel.IsComplement i1.lbl i2.lbl := by
  intro i1 i2 h1 h2 hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  cases h1 with
  | inl e1 =>
    cases h2 with
    | inl e2 => exact absurd (e1.trans e2.symm) hne
    | inr e2 => rw [e1, e2]; exact rfl
  | inr e1 =>
    cases h2 with
    | inl e2 => rw [e1, e2]; exact rfl
    | inr e2 => exact absurd (e1.trans e2.symm) hne

/-- Helper: every element of `Fin 1` equals `Fin.mk 0 (Nat.zero_lt_one)`. -/
theorem fin1_eq_zero (j : Fin 1) : j = Fin.mk 0 (Nat.zero_lt_one) :=
  Fin.ext (by have := j.isLt; omega)

/-- Convenience step constructor for a `1`-head step of `mkSrcGNPWA`. -/
theorem mkSrcGNPWA_step1 {numSyms Q P : Nat} {init : Fin Q} {acc : Fin Q -> Bool}
    {instrsAt : Fin Q -> List (GPebInstr numSyms 1 Q P)}
    (hsrc : forall q ins, Membership.mem (instrsAt q) ins -> ins.src = q)
    {g : LabeledGraph numSyms} {q1 q2 : Fin Q} {u1 u2 : Fin g.numNodes}
    {alpha1 alpha2 : GPebStack g P} {lbl : GPebLabel numSyms 1 P}
    (hmem : Membership.mem (instrsAt q1) (GPebInstr.mk q1 lbl q2))
    (hbody : GStepInstr (mkSrcGNPWA Q P init acc instrsAt) g (GPebInstr.mk q1 lbl q2)
      (GConfig.mk q1 (constTuple 1 u1) alpha1) (GConfig.mk q2 (constTuple 1 u2) alpha2)) :
    GStep (mkSrcGNPWA Q P init acc instrsAt) g
      (GConfig.mk q1 (constTuple 1 u1) alpha1) (GConfig.mk q2 (constTuple 1 u2) alpha2) :=
  Exists.intro (GPebInstr.mk q1 lbl q2)
    (And.intro ((mem_mkSrcGNPWA_iff hsrc (GPebInstr.mk q1 lbl q2)).mpr hmem) hbody)

/-- Well-ordering principle on `Nat`: every nonempty predicate has a least witness. -/
theorem nat_exists_min (P : Nat -> Prop) :
    forall n : Nat, P n -> Exists fun m : Nat => P m /\ forall j : Nat, j < m -> Not (P j) := by
  have haux : forall bound k : Nat, k <= bound -> P k ->
      Exists fun m : Nat => P m /\ forall j : Nat, j < m -> Not (P j) := by
    intro bound
    induction bound with
    | zero =>
      intro k hk hpk
      have hk0 : k = 0 := by omega
      subst hk0
      exact Exists.intro 0 (And.intro hpk fun _ hj => absurd hj (Nat.not_lt_zero _))
    | succ b ih =>
      intro k hk hpk
      cases Classical.em (Exists fun j : Nat => j <= b /\ P j) with
      | inl hex =>
        cases hex with | intro j hj => exact ih j hj.1 hj.2
      | inr hno =>
        have hkb : k = b + 1 := by
          cases Nat.lt_or_ge k (b + 1) with
          | inl hlt => exact False.elim (hno (Exists.intro k (And.intro (Nat.le_of_lt_succ hlt) hpk)))
          | inr hge => omega
        subst hkb
        exact Exists.intro (b + 1) (And.intro hpk fun j hj hpj =>
          hno (Exists.intro j (And.intro (Nat.le_of_lt_succ hj) hpj)))
  intro n hn; exact haux n n (Nat.le_refl n) hn

/-- Pigeonhole principle for maps `Fin (n + 1) -> Fin n`: two distinct indices collide. -/
theorem fin_pigeonhole_succ (n : Nat) (f : Fin (n + 1) -> Fin n) :
    Exists fun i : Fin (n + 1) => Exists fun j : Fin (n + 1) => i.val < j.val /\ f i = f j := by
  let xs : List (Fin n) := (List.finRange (n + 1)).map f
  have hlen : xs.length = n + 1 := by simp [xs]
  have hnotnd : Not xs.Nodup := fun hnd => by
    have hle := nodup_fin_length_le n xs hnd; omega
  have hdupNd : forall (L : List (Fin (n + 1))), L.Nodup -> Not ((L.map f).Nodup) ->
      Exists fun a : Fin (n + 1) => Exists fun b : Fin (n + 1) => Not (a = b) /\ f a = f b := by
    intro L
    induction L with
    | nil => intro _ h; exact absurd List.nodup_nil h
    | cons x rest ih =>
      intro hnd hnot
      have hnc := List.nodup_cons.mp hnd
      cases Classical.em ((rest.map f).Nodup) with
      | inr hrest => exact ih hnc.2 hrest
      | inl hrest =>
        have hmem : Membership.mem (rest.map f) (f x) := by
          cases Classical.em (Membership.mem (rest.map f) (f x)) with
          | inl hm => exact hm
          | inr hnm => exact False.elim (hnot (List.nodup_cons.mpr (And.intro hnm hrest)))
        cases List.mem_map.mp hmem with | intro y hy =>
        have hne : Not (x = y) := fun hxy => by subst hxy; exact hnc.1 hy.1
        exact Exists.intro x (Exists.intro y (And.intro hne hy.2.symm))
  cases hdupNd (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) hnotnd with | intro a ha =>
  cases ha with | intro b hab =>
  cases Nat.lt_or_ge a.val b.val with
  | inl hlt => exact Exists.intro a (Exists.intro b (And.intro hlt hab.2))
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact absurd (Fin.ext heq.symm) hab.1
    | inr hgt => exact Exists.intro b (Exists.intro a (And.intro hgt hab.2.symm))

/-- Pigeonhole on `Nat -> Fin n`: any sequence into `Fin n` repeats within indices `0 .. n`. -/
theorem nat_seq_fin_pigeonhole {n : Nat} (f : Nat -> Fin n) :
    Exists fun i : Nat => Exists fun j : Nat => i < j /\ j <= n /\ f i = f j := by
  cases fin_pigeonhole_succ n (fun idx => f idx.val) with | intro a ha =>
  cases ha with | intro b hab =>
  exact Exists.intro a.val (Exists.intro b.val (And.intro hab.1 (And.intro (Nat.le_of_lt_succ b.isLt) hab.2)))

/-! ## Section 2: Rooted Tree Graphs and Ranked Trees (Section 7, pp. 19-20) -/

/-- Directed reachability along `outEdge` steps in a labeled graph `g`. -/
def DirReach {numSyms : Nat} (g : LabeledGraph numSyms) :
    Fin g.numNodes -> Fin g.numNodes -> Prop :=
  RTC (fun x y => Exists fun s : Fin numSyms => g.outEdge s x = some y)

/-- Step-indexed directed reachability along `outEdge` steps in `g`. -/
inductive DirReachN {numSyms : Nat} (g : LabeledGraph numSyms) :
    Nat -> Fin g.numNodes -> Fin g.numNodes -> Prop where
  -- Zero directed steps.
  | zero (u : Fin g.numNodes) : DirReachN g 0 u u
  -- One directed `outEdge` step followed by `n` steps.
  | step {n : Nat} {u v w : Fin g.numNodes} {s : Fin numSyms}
      (he : g.outEdge s u = some v) (hr : DirReachN g n v w) : DirReachN g (n + 1) u w

/-- Convert `DirReachN` to `DirReach`. -/
theorem dirReach_of_dirReachN {numSyms : Nat} {g : LabeledGraph numSyms} {n : Nat}
    {u v : Fin g.numNodes} (h : DirReachN g n u v) : DirReach g u v := by
  induction h with
  | zero _ => exact RTC.refl _
  | step he _ ih => exact RTC.step (Exists.intro _ he) ih

/-- Every `DirReach` witnesses some finite step count `DirReachN`. -/
theorem dirReachN_of_dirReach {numSyms : Nat} {g : LabeledGraph numSyms}
    {u v : Fin g.numNodes} (h : DirReach g u v) : Exists fun n : Nat => DirReachN g n u v := by
  induction h with
  | refl _ => exact Exists.intro 0 (DirReachN.zero _)
  | step he _ ih =>
    cases he with | intro s hs => cases ih with | intro n hn =>
    exact Exists.intro (n + 1) (DirReachN.step hs hn)

/-- Append a single outgoing edge to the end of a `DirReachN` path. -/
theorem dirReachN_snoc {numSyms : Nat} {g : LabeledGraph numSyms} {n : Nat}
    {u v w : Fin g.numNodes} {s : Fin numSyms}
    (hr : DirReachN g n u v) (he : g.outEdge s v = some w) : DirReachN g (n + 1) u w := by
  induction hr with
  | zero _ => exact DirReachN.step he (DirReachN.zero w)
  | step h1 _ ih => exact DirReachN.step h1 (ih he)

/-- Inversion of the last edge of a nonempty `DirReachN` path. -/
theorem dirReachN_snoc_inv {numSyms : Nat} {g : LabeledGraph numSyms} :
    forall {n : Nat} {u w : Fin g.numNodes}, DirReachN g (n + 1) u w ->
      Exists fun v : Fin g.numNodes => Exists fun s : Fin numSyms =>
        DirReachN g n u v /\ g.outEdge s v = some w
  | 0, _, _, .step he (.zero _) => Exists.intro _ (Exists.intro _ (And.intro (DirReachN.zero _) he))
  | _ + 1, _, _, .step h1 hrest => by
    cases dirReachN_snoc_inv hrest with | intro v hv => cases hv with | intro s hs =>
    exact Exists.intro v (Exists.intro s (And.intro (DirReachN.step h1 hs.1) hs.2))

/-- Rooted tree graph family (Section 7, pp. 19-20): locally injective graphs possessing a root
with no incoming edges, at most one incoming edge per node across all labels, and directed
reachability from the root to every node. Encompasses ranked trees, binary trees with missing
children, and first-child/next-sibling encodings of unranked ordered trees. -/
def IsRootedTreeGraph {numSyms : Nat} (g : LabeledGraph numSyms) : Prop :=
  Exists fun root : Fin g.numNodes =>
    (forall s : Fin numSyms, g.inEdge s root = none) /\
    (forall (v : Fin g.numNodes) (s1 s2 : Fin numSyms) (u1 u2 : Fin g.numNodes),
      g.inEdge s1 v = some u1 -> g.inEdge s2 v = some u2 -> s1 = s2 /\ u1 = u2) /\
    (forall v : Fin g.numNodes, DirReach g root v)

/-- `IsRootedTreeGraph` is node-label-insensitive. -/
theorem rootedTreeGraph_nodeLabelInsensitive (numSyms : Nat) :
    NodeLabelInsensitive (@IsRootedTreeGraph numSyms) := fun _ _ h => h

/-- In a rooted tree graph, the root-to-node directed distance is unique. -/
theorem rootedTree_dirReachN_unique {numSyms : Nat} {g : LabeledGraph numSyms}
    {root : Fin g.numNodes}
    (hnoIn : forall s : Fin numSyms, g.inEdge s root = none)
    (huniq : forall v s1 s2 u1 u2, g.inEdge s1 v = some u1 -> g.inEdge s2 v = some u2 -> s1 = s2 /\ u1 = u2) :
    forall (n m : Nat) (v : Fin g.numNodes),
      DirReachN g n root v -> DirReachN g m root v -> n = m := by
  intro n
  induction n with
  | zero =>
    intro m v h1 h2; cases h1
    cases m with
    | zero => rfl
    | succ m' =>
      cases dirReachN_snoc_inv h2 with | intro p hp => cases hp with | intro s hs =>
      have hin := (g.out_in_iff s p root).mp hs.2
      rw [hnoIn s] at hin; cases hin
  | succ n' ih =>
    intro m v h1 h2
    cases dirReachN_snoc_inv h1 with | intro p1 hp1 => cases hp1 with | intro s1 hs1 =>
    cases m with
    | zero =>
      cases h2
      have hin := (g.out_in_iff s1 p1 root).mp hs1.2
      rw [hnoIn s1] at hin; cases hin
    | succ m' =>
      cases dirReachN_snoc_inv h2 with | intro p2 hp2 => cases hp2 with | intro s2 hs2 =>
      have heq := huniq v s1 s2 p1 p2 ((g.out_in_iff s1 p1 v).mp hs1.2) ((g.out_in_iff s2 p2 v).mp hs2.2)
      rw [<- heq.2] at hs2
      exact congrArg Nat.succ (ih m' p1 hs1.1 hs2.1)

/-- Every node in a rooted tree graph has depth strictly less than `g.numNodes`. -/
theorem rootedTree_dirReachN_lt {numSyms : Nat} {g : LabeledGraph numSyms}
    {root : Fin g.numNodes}
    (hnoIn : forall s : Fin numSyms, g.inEdge s root = none)
    (huniq : forall v s1 s2 u1 u2, g.inEdge s1 v = some u1 -> g.inEdge s2 v = some u2 -> s1 = s2 /\ u1 = u2)
    {d : Nat} {v : Fin g.numNodes} (hd : DirReachN g d root v) : d < g.numNodes := by
  have hex : forall i : Nat, i <= d -> Exists fun w : Fin g.numNodes => DirReachN g i root w := by
    intro i hi
    have hgen : forall k u, DirReachN g k root u -> forall j, j <= k ->
        Exists fun w : Fin g.numNodes => DirReachN g j root w := by
      intro k; induction k with
      | zero =>
        intro u hu j hj; have hj0 : j = 0 := by omega
        subst hj0; exact Exists.intro root (DirReachN.zero root)
      | succ k' ih =>
        intro u hu j hj
        cases Nat.eq_or_lt_of_le hj with
        | inl heq => subst heq; exact Exists.intro u hu
        | inr hlt =>
          cases dirReachN_snoc_inv hu with | intro p hp => cases hp with | intro s hs =>
          exact ih p hs.1 j (Nat.le_of_lt_succ hlt)
    exact hgen d v hd i hi
  by_cases hlt : d < g.numNodes
  . exact hlt
  . exfalso
    have hle : g.numNodes <= d := Nat.le_of_not_lt hlt
    let f : Fin (g.numNodes + 1) -> Fin g.numNodes := fun i =>
      Classical.choose (hex i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hle))
    have hf : forall i : Fin (g.numNodes + 1), DirReachN g i.val root (f i) := fun i =>
      Classical.choose_spec (hex i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hle))
    cases fin_pigeonhole_succ g.numNodes f with | intro a ha => cases ha with | intro b hab =>
    have hfb : DirReachN g b.val root (f a) := by rw [hab.2]; exact hf b
    have heq := rootedTree_dirReachN_unique hnoIn huniq a.val b.val (f a) (hf a) hfb
    omega

/-- Structured control states of the `0`-pebble rooted-tree DFS guide `rootedTreeGuide S`. -/
inductive RtState (S : Nat) where
  -- Climb to root: test incoming edge `i` (or enter `descend 0` when `i = S`).
  | climb (i : Fin (S + 1)) : RtState S
  -- Execute `inmove 0 i` while climbing to root.
  | climbStep (i : Fin S) : RtState S
  -- Preorder DFS: test outgoing edge `i` (or enter `ascend 0` when `i = S`).
  | descend (i : Fin (S + 1)) : RtState S
  -- Execute `outmove 0 i` into child `i`.
  | descStep (i : Fin S) : RtState S
  -- Ascend from finished subtree: test incoming edge `i` (or halt at root when `i = S`).
  | ascend (i : Fin (S + 1)) : RtState S
  -- Execute `inmove 0 i` back to parent and continue at `descend (i + 1)`.
  | ascStep (i : Fin S) : RtState S
  -- Halting state.
  | halt : RtState S

/-- Encode `RtState S` injectively into `Fin (6 * S + 4)`. -/
def rtEncode (S : Nat) : RtState S -> Fin (6 * S + 4)
  | .climb i => Fin.mk i.val (by have := i.isLt; omega)
  | .climbStep i => Fin.mk (S + 1 + i.val) (by have := i.isLt; omega)
  | .descend i => Fin.mk (2 * S + 1 + i.val) (by have := i.isLt; omega)
  | .descStep i => Fin.mk (3 * S + 2 + i.val) (by have := i.isLt; omega)
  | .ascend i => Fin.mk (4 * S + 2 + i.val) (by have := i.isLt; omega)
  | .ascStep i => Fin.mk (5 * S + 3 + i.val) (by have := i.isLt; omega)
  | .halt => Fin.mk (6 * S + 3) (by omega)

/-- Decode `Fin (6 * S + 4)` into `RtState S`. -/
def rtDecode (S : Nat) (q : Fin (6 * S + 4)) : RtState S :=
  if h1 : q.val < S + 1 then .climb (Fin.mk q.val h1)
  else if h2 : q.val < 2 * S + 1 then .climbStep (Fin.mk (q.val - (S + 1)) (by omega))
  else if h3 : q.val < 3 * S + 2 then .descend (Fin.mk (q.val - (2 * S + 1)) (by omega))
  else if h4 : q.val < 4 * S + 2 then .descStep (Fin.mk (q.val - (3 * S + 2)) (by omega))
  else if h5 : q.val < 5 * S + 3 then .ascend (Fin.mk (q.val - (4 * S + 2)) (by omega))
  else if h6 : q.val < 6 * S + 3 then .ascStep (Fin.mk (q.val - (5 * S + 3)) (by omega))
  else .halt

/-- Exact left-inverse law `rtDecode S (rtEncode S st) = st`. -/
theorem rtDecode_rtEncode (S : Nat) (st : RtState S) : rtDecode S (rtEncode S st) = st := by
  cases st with
  | climb i =>
    unfold rtDecode rtEncode; simp only [i.isLt, dite_true]
  | climbStep i =>
    unfold rtDecode rtEncode; have := i.isLt
    have c1 : Not (S + 1 + i.val < S + 1) := by omega
    have c2 : S + 1 + i.val < 2 * S + 1 := by omega
    simp only [c1, c2, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
  | descend i =>
    unfold rtDecode rtEncode; have := i.isLt
    have c1 : Not (2 * S + 1 + i.val < S + 1) := by omega
    have c2 : Not (2 * S + 1 + i.val < 2 * S + 1) := by omega
    have c3 : 2 * S + 1 + i.val < 3 * S + 2 := by omega
    simp only [c1, c2, c3, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
  | descStep i =>
    unfold rtDecode rtEncode; have := i.isLt
    have c1 : Not (3 * S + 2 + i.val < S + 1) := by omega
    have c2 : Not (3 * S + 2 + i.val < 2 * S + 1) := by omega
    have c3 : Not (3 * S + 2 + i.val < 3 * S + 2) := by omega
    have c4 : 3 * S + 2 + i.val < 4 * S + 2 := by omega
    simp only [c1, c2, c3, c4, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
  | ascend i =>
    unfold rtDecode rtEncode; have := i.isLt
    have c1 : Not (4 * S + 2 + i.val < S + 1) := by omega
    have c2 : Not (4 * S + 2 + i.val < 2 * S + 1) := by omega
    have c3 : Not (4 * S + 2 + i.val < 3 * S + 2) := by omega
    have c4 : Not (4 * S + 2 + i.val < 4 * S + 2) := by omega
    have c5 : 4 * S + 2 + i.val < 5 * S + 3 := by omega
    simp only [c1, c2, c3, c4, c5, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
  | ascStep i =>
    unfold rtDecode rtEncode; have := i.isLt
    have c1 : Not (5 * S + 3 + i.val < S + 1) := by omega
    have c2 : Not (5 * S + 3 + i.val < 2 * S + 1) := by omega
    have c3 : Not (5 * S + 3 + i.val < 3 * S + 2) := by omega
    have c4 : Not (5 * S + 3 + i.val < 4 * S + 2) := by omega
    have c5 : Not (5 * S + 3 + i.val < 5 * S + 3) := by omega
    have c6 : 5 * S + 3 + i.val < 6 * S + 3 := by omega
    simp only [c1, c2, c3, c4, c5, c6, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
  | halt =>
    unfold rtDecode rtEncode
    have c1 : Not (6 * S + 3 < S + 1) := by omega
    have c2 : Not (6 * S + 3 < 2 * S + 1) := by omega
    have c3 : Not (6 * S + 3 < 3 * S + 2) := by omega
    have c4 : Not (6 * S + 3 < 4 * S + 2) := by omega
    have c5 : Not (6 * S + 3 < 5 * S + 3) := by omega
    have c6 : Not (6 * S + 3 < 6 * S + 3) := by omega
    simp only [c1, c2, c3, c4, c5, c6, dite_false]

/-- Local instruction list for `rootedTreeGuide S` given state index `q` and decoded tag `st`. -/
def rtInstrsOf (S : Nat) (q : Fin (6 * S + 4)) : RtState S -> List (GPebInstr S 1 (6 * S + 4) 0)
  | .climb i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.inedge h0 s)) (rtEncode S (.climbStep s)),
       GPebInstr.mk q (.negTest (.inedge h0 s)) (rtEncode S (.climb (Fin.mk (i.val + 1) (by omega))))]
    else
      [GPebInstr.mk q (.op .stay) (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .climbStep s =>
    [GPebInstr.mk q (.op (.inmove (Fin.mk 0 (Nat.zero_lt_one)) s))
      (rtEncode S (.climb (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .descend i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.outedge h0 s)) (rtEncode S (.descStep s)),
       GPebInstr.mk q (.negTest (.outedge h0 s)) (rtEncode S (.descend (Fin.mk (i.val + 1) (by omega))))]
    else
      [GPebInstr.mk q (.op .stay) (rtEncode S (.ascend (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .descStep s =>
    [GPebInstr.mk q (.op (.outmove (Fin.mk 0 (Nat.zero_lt_one)) s))
      (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .ascend i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.inedge h0 s)) (rtEncode S (.ascStep s)),
       GPebInstr.mk q (.negTest (.inedge h0 s)) (rtEncode S (.ascend (Fin.mk (i.val + 1) (by omega))))]
    else
      [GPebInstr.mk q (.op .stay) (rtEncode S .halt)]
  | .ascStep s =>
    [GPebInstr.mk q (.op (.inmove (Fin.mk 0 (Nat.zero_lt_one)) s))
      (rtEncode S (.descend (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))]
  | .halt => []

/-- Per-state instruction table for `rootedTreeGuide S`. -/
def rtInstrsAt (S : Nat) (q : Fin (6 * S + 4)) : List (GPebInstr S 1 (6 * S + 4) 0) :=
  rtInstrsOf S q (rtDecode S q)

/-- Fast evaluation of `rtInstrsAt` on encoded states. -/
theorem rtInstrsAt_encode (S : Nat) (st : RtState S) :
    rtInstrsAt S (rtEncode S st) = rtInstrsOf S (rtEncode S st) st := by
  unfold rtInstrsAt; rw [rtDecode_rtEncode]

/-- The `0`-pebble `1`-head `NoJumps` deterministic guide for rooted tree graphs. -/
def rootedTreeGuide (S : Nat) : GNPWA S 1 :=
  mkSrcGNPWA (6 * S + 4) 0 (rtEncode S (.climb (Fin.mk 0 (Nat.zero_lt_succ S))))
    (fun q => decide (q = rtEncode S .halt)) (rtInstrsAt S)

/-- Source-consistency of `rtInstrsAt`. -/
theorem rtInstrsAt_src (S : Nat) (q : Fin (6 * S + 4))
    (ins : GPebInstr S 1 (6 * S + 4) 0) (hm : Membership.mem (rtInstrsAt S q) ins) :
    ins.src = q := by
  unfold rtInstrsAt at hm
  generalize hdec : rtDecode S q = st at hm
  cases st with
  | climb i | descend i | ascend i =>
    unfold rtInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e] | inr e => rw [e]
    . simp only [h, dite_false, List.mem_singleton] at hm; rw [hm]
  | climbStep _ | descStep _ | ascStep _ =>
    unfold rtInstrsOf at hm; rw [List.mem_singleton.mp hm]
  | halt => cases hm

/-- `rootedTreeGuide` is deterministic. -/
theorem rootedTreeGuide_isDet (S : Nat) : (rootedTreeGuide S).IsDet := by
  apply mkSrcGNPWA_isDet (rtInstrsAt_src S)
  intro q i1 i2 hm1 hm2 hne
  unfold rtInstrsAt at hm1 hm2
  generalize hdec : rtDecode S q = st at hm1 hm2
  cases st with
  | climb i | descend i | ascend i =>
    unfold rtInstrsOf at hm1 hm2; dsimp only at hm1 hm2
    by_cases h : i.val < S
    . simp only [h, dite_true] at hm1 hm2; exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
    . simp only [h, dite_false] at hm1 hm2; exact localDet_singleton _ i1 i2 hm1 hm2 hne
  | climbStep _ | descStep _ | ascStep _ =>
    unfold rtInstrsOf at hm1 hm2; exact localDet_singleton _ i1 i2 hm1 hm2 hne
  | halt => cases hm1

/-- `rootedTreeGuide` uses no head-jump instructions. -/
theorem rootedTreeGuide_noJumps (S : Nat) : (rootedTreeGuide S).NoJumps := by
  apply mkSrcGNPWA_noJumps
  intro q ins hm
  unfold rtInstrsAt at hm
  generalize hdec : rtDecode S q = st at hm
  cases st with
  | climb i | descend i | ascend i =>
    unfold rtInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
    . simp only [h, dite_false, List.mem_singleton] at hm; rw [hm]; trivial
  | climbStep _ | descStep _ | ascStep _ =>
    unfold rtInstrsOf at hm; rw [List.mem_singleton.mp hm]; trivial
  | halt => cases hm

/-- Helper: climb loop at a node with no incoming edges enters `descend 0`. -/
theorem rt_climb_none {S : Nat} (g : LabeledGraph S) (v : Fin g.numNodes)
    (hno : forall s : Fin S, g.inEdge s v = none) :
    forall i : Nat, forall hi : i <= S,
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.climb (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) []) := by
  intro i hi
  have hgen : forall rem i, (hi : i <= S) -> rem = S - i ->
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.climb (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) []) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hnot : Not (i < S) := by omega
      apply RTC.of_rel
      apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
      . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hnot, dite_false]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by omega
      have hstep : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.climb (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.climb (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hno (Fin.mk i hlt)]; intro hc; cases hc
      exact RTC.step hstep (ih (i + 1) hlt (by omega))
  exact hgen (S - i) i hi rfl

/-- Helper: climb loop at a node with unique incoming edge `(s, p)` steps up to `p`. -/
theorem rt_climb_parent {S : Nat} (g : LabeledGraph S) {v p : Fin g.numNodes} {s : Fin S}
    (hin : g.inEdge s v = some p)
    (huniq : forall s' u', g.inEdge s' v = some u' -> s' = s /\ u' = p) :
    forall i : Nat, forall hi : i <= s.val,
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.climb (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.climb (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 p) []) := by
  intro i hi
  have hgen : forall rem i, (hi : i <= s.val) -> rem = s.val - i ->
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.climb (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.climb (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 p) []) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hseq : Fin.mk i hlt = s := Fin.ext (by dsimp only; omega)
      have hst1 : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.climb (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.climbStep s)) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true, hseq]
          exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hin]; rfl
      have hst2 : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.climbStep s)) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.climb (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 p) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro hin (And.intro (fun h hne => ?_) rfl)))
          exact absurd (fin1_eq_zero h) hne
      exact RTC.step hst1 (RTC.of_rel hst2)
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hnone : g.inEdge (Fin.mk i hlt) v = none := by
        cases hopt : g.inEdge (Fin.mk i hlt) v with
        | none => rfl
        | some u' =>
          have := congrArg Fin.val (huniq (Fin.mk i hlt) u' hopt).1; dsimp only at this; omega
      have hst : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.climb (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.climb (Fin.mk (i + 1) (by have := s.isLt; omega)))) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hnone]; intro hc; cases hc
      exact RTC.step hst (ih (i + 1) (by omega) (by omega))
  exact hgen (s.val - i) i hi rfl

/-- Helper: ascend loop at a node with unique incoming edge `(s, p)` returns to `descend (s + 1)`. -/
theorem rt_ascend_parent {S : Nat} (g : LabeledGraph S) {v p : Fin g.numNodes} {s : Fin S}
    (hin : g.inEdge s v = some p)
    (huniq : forall s' u', g.inEdge s' v = some u' -> s' = s /\ u' = p) :
    forall i : Nat, forall hi : i <= s.val,
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.ascend (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.descend (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt)))) (constTuple 1 p) []) := by
  intro i hi
  have hgen : forall rem i, (hi : i <= s.val) -> rem = s.val - i ->
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.ascend (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.descend (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt)))) (constTuple 1 p) []) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hseq : Fin.mk i hlt = s := Fin.ext (by dsimp only; omega)
      have hst1 : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.ascend (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.ascStep s)) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true, hseq]
          exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hin]; rfl
      have hst2 : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.ascStep s)) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.descend (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt)))) (constTuple 1 p) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro hin (And.intro (fun h hne => ?_) rfl)))
          exact absurd (fin1_eq_zero h) hne
      exact RTC.step hst1 (RTC.of_rel hst2)
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hnone : g.inEdge (Fin.mk i hlt) v = none := by
        cases hopt : g.inEdge (Fin.mk i hlt) v with
        | none => rfl
        | some u' =>
          have := congrArg Fin.val (huniq (Fin.mk i hlt) u' hopt).1; dsimp only at this; omega
      have hst : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.ascend (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.ascend (Fin.mk (i + 1) (by have := s.isLt; omega)))) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hnone]; intro hc; cases hc
      exact RTC.step hst (ih (i + 1) (by omega) (by omega))
  exact hgen (s.val - i) i hi rfl

/-- Helper: ascend loop at the root (no incoming edges) reaches `.halt`. -/
theorem rt_ascend_root {S : Nat} (g : LabeledGraph S) (root : Fin g.numNodes)
    (hno : forall s : Fin S, g.inEdge s root = none) :
    forall i : Nat, forall hi : i <= S,
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.ascend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 root) [])
        (GConfig.mk (rtEncode S .halt) (constTuple 1 root) []) := by
  intro i hi
  have hgen : forall rem i, (hi : i <= S) -> rem = S - i ->
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.ascend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 root) [])
        (GConfig.mk (rtEncode S .halt) (constTuple 1 root) []) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hnot : Not (i < S) := by omega
      apply RTC.of_rel
      apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
      . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hnot, dite_false]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by omega
      have hst : GStep (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.ascend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 root) [])
          (GConfig.mk (rtEncode S (.ascend (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 root) []) := by
        apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
        . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hno (Fin.mk i hlt)]; intro hc; cases hc
      exact RTC.step hst (ih (i + 1) hlt (by omega))
  exact hgen (S - i) i hi rfl

/-- Preorder DFS subtree correctness for `rootedTreeGuide`: from `descend 0` at any node `v`
at depth `d`, completes at `descend S` at `v` while visiting every directed descendant of `v`. -/
theorem rt_dfs_subtree {S : Nat} (g : LabeledGraph S) (root : Fin g.numNodes)
    (hnoIn : forall s : Fin S, g.inEdge s root = none)
    (huniq : forall v s1 s2 u1 u2, g.inEdge s1 v = some u1 -> g.inEdge s2 v = some u2 -> s1 = s2 /\ u1 = u2) :
    forall (fuel d : Nat) (v : Fin g.numNodes), d + fuel = g.numNodes -> DirReachN g d root v ->
      GReach (rootedTreeGuide S) g
        (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) [])
        (GConfig.mk (rtEncode S (.descend (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 v) []) /\
      (forall w : Fin g.numNodes, DirReach g v w ->
        Exists fun c : GConfig (rootedTreeGuide S) g =>
          GReach (rootedTreeGuide S) g
            (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) []) c /\
          c.heads (Fin.mk 0 (Nat.zero_lt_one)) = w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d v hsum hd
    have hlt := rootedTree_dirReachN_lt hnoIn huniq hd; omega
  | succ fuel' ihFuel =>
    intro d v hsum hd
    have hinner : forall rem i, (hi : i <= S) -> rem = S - i ->
        GReach (rootedTreeGuide S) g
          (GConfig.mk (rtEncode S (.descend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
          (GConfig.mk (rtEncode S (.descend (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 v) []) /\
        (forall (s : Fin S) (c w : Fin g.numNodes), i <= s.val ->
          g.outEdge s v = some c -> DirReach g c w ->
          Exists fun cfg : GConfig (rootedTreeGuide S) g =>
            GReach (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) []) cfg /\
            cfg.heads (Fin.mk 0 (Nat.zero_lt_one)) = w) := by
      intro rem; induction rem with
      | zero =>
        intro i hi hrem
        have hfin : Fin.mk i (Nat.lt_succ_of_le hi) = Fin.mk S (Nat.lt_succ_self S) := Fin.ext (by dsimp only; omega)
        rw [hfin]
        refine And.intro (RTC.refl _) (fun s _ _ hle _ _ => ?_)
        have := s.isLt; omega
      | succ r ihR =>
        intro i hi hrem
        have hlt : i < S := by omega
        let si : Fin S := Fin.mk i hlt
        cases ihR (i + 1) hlt (by omega) with | intro hretR hvisR =>
        cases hout : g.outEdge si v with
        | none =>
          have hskip : GStep (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
              (GConfig.mk (rtEncode S (.descend (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 v) []) := by
            apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
            . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
              exact List.Mem.tail _ (List.Mem.head _)
            . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
              dsimp only [gEvalTest, constTuple]; rw [hout]; intro hc; cases hc
          refine And.intro (RTC.step hskip hretR) (fun s c w hle hsc hcw => ?_)
          cases Nat.eq_or_lt_of_le hle with
          | inl heq =>
            have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hsc; cases hsc
          | inr hgt =>
            cases hvisR s c w hgt hsc hcw with | intro cfg hcfg =>
            exact Exists.intro cfg (And.intro (RTC.step hskip hcfg.1) hcfg.2)
        | some ch =>
          have hst1 : GStep (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
              (GConfig.mk (rtEncode S (.descStep si)) (constTuple 1 v) []) := by
            apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
            . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only; simp only [hlt, dite_true]
              exact List.Mem.head _
            . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
              dsimp only [gEvalTest, constTuple]; rw [hout]; rfl
          have hst2 : GStep (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descStep si)) (constTuple 1 v) [])
              (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 ch) []) := by
            apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
            . rw [rtInstrsAt_encode]; exact List.Mem.head _
            . refine And.intro rfl (And.intro rfl (And.intro hout (And.intro (fun h hne => ?_) rfl)))
              exact absurd (fin1_eq_zero h) hne
          have hch := ihFuel (d + 1) ch (by omega) (dirReachN_snoc hd hout)
          have hst3 : GStep (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descend (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 ch) [])
              (GConfig.mk (rtEncode S (.ascend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 ch) []) := by
            apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
            . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only
              have hnot : Not (S < S) := by omega
              simp only [hnot, dite_false]; exact List.Mem.head _
            . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
          have hinCh : g.inEdge si ch = some v := (g.out_in_iff si v ch).mp hout
          have hasc := rt_ascend_parent g hinCh (fun s' u' h' => huniq ch s' si u' v h' hinCh) 0 (Nat.zero_le _)
          have htoNext : GReach (rootedTreeGuide S) g
              (GConfig.mk (rtEncode S (.descend (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) [])
              (GConfig.mk (rtEncode S (.descend (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 v) []) :=
            RTC.step hst1 (RTC.step hst2 (RTC.trans hch.1 (RTC.step hst3 hasc)))
          refine And.intro (RTC.trans htoNext hretR) (fun s c w hle hsc hcw => ?_)
          cases Nat.eq_or_lt_of_le hle with
          | inl heq =>
            have hsEq : s = si := Fin.ext heq.symm
            rw [hsEq, hout] at hsc; have hce : ch = c := Option.some.inj hsc; subst hce
            cases hch.2 w hcw with | intro cfg hcfg =>
            exact Exists.intro cfg (And.intro (RTC.step hst1 (RTC.step hst2 hcfg.1)) hcfg.2)
          | inr hgt =>
            cases hvisR s c w hgt hsc hcw with | intro cfg hcfg =>
            exact Exists.intro cfg (And.intro (RTC.trans htoNext hcfg.1) hcfg.2)
    cases hinner S 0 (Nat.zero_le S) (Nat.sub_zero S).symm with | intro hret hvis =>
    refine And.intro hret (fun w hvw => ?_)
    cases hvw with
    | refl _ => exact Exists.intro _ (And.intro (RTC.refl _) rfl)
    | step he hrest =>
      cases he with | intro s hs => exact hvis s _ w (Nat.zero_le s.val) hs hrest

/-- Every rooted tree graph family is searchable by the `0`-pebble `1`-head `NoJumps` guide
`rootedTreeGuide S` (Section 7, pp. 19-20). -/
theorem rootedTreeGraph_searchable (S : Nat) : Searchable (@IsRootedTreeGraph S) := by
  refine Exists.intro (rootedTreeGuide S)
    (And.intro (rootedTreeGuide_noJumps S) (And.intro (rootedTreeGuide_isDet S) ?_))
  intro g hg u
  cases hg with | intro root hroot =>
  have hnoIn := hroot.1; have huniq := hroot.2.1; have hreach := hroot.2.2
  have hclimbToRoot : forall (d : Nat) (v : Fin g.numNodes), DirReachN g d root v ->
      GReach (rootedTreeGuide S) g
        (gInitConfig (rootedTreeGuide S) g v)
        (GConfig.mk (rtEncode S (.descend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 root) []) := by
    intro d; induction d with
    | zero => intro v hv; cases hv; exact rt_climb_none g root hnoIn 0 (Nat.zero_le S)
    | succ d' ih =>
      intro v hv
      cases dirReachN_snoc_inv hv with | intro p hp => cases hp with | intro s hs =>
      have hin := (g.out_in_iff s p v).mp hs.2
      have hup := rt_climb_parent g hin (fun s' u' h' => huniq v s' s u' p h' hin) 0 (Nat.zero_le _)
      exact RTC.trans hup (ih p hs.1)
  cases dirReachN_of_dirReach (hreach u) with | intro du hdu =>
  have htoDesc := hclimbToRoot du u hdu
  have hdfs := rt_dfs_subtree g root hnoIn huniq g.numNodes 0 root (Nat.zero_add g.numNodes) (DirReachN.zero root)
  have htoHalt := rt_ascend_root g root hnoIn 0 (Nat.zero_le S)
  have hstepToAsc : GStep (rootedTreeGuide S) g
      (GConfig.mk (rtEncode S (.descend (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 root) [])
      (GConfig.mk (rtEncode S (.ascend (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 root) []) := by
    apply mkSrcGNPWA_step1 (rtInstrsAt_src S)
    . rw [rtInstrsAt_encode]; unfold rtInstrsOf; dsimp only
      have hnot : Not (S < S) := by omega
      simp only [hnot, dite_false]; exact List.Mem.head _
    . exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  constructor
  . refine Exists.intro (GConfig.mk (rtEncode S .halt) (constTuple 1 root) [])
      (And.intro (RTC.trans htoDesc (RTC.trans hdfs.1 (RTC.step hstepToAsc htoHalt))) ?_)
    exact mkSrcGNPWA_halting_of_nil (rtInstrsAt_src S) (by rw [rtInstrsAt_encode]; rfl)
  . intro w
    cases hdfs.2 w (hreach w) with | intro cfg hcfg =>
    exact Exists.intro cfg
      (And.intro (RTC.trans htoDesc hcfg.1) (Exists.intro (Fin.mk 0 (Nat.zero_lt_one)) hcfg.2))

/-- Symbol alphabet size for representing a `RankedTree A` as a locally injective graph. -/
def treeGraphSyms (A : RankedAlphabet) : Nat := max A.numSyms A.maxRank

/-- Embed a `RankedTree A` into `LabeledGraph (treeGraphSyms A)` using preorder node indices
and edge labels `0 .. A.maxRank - 1` for child indices (Section 7, pp. 19-20). -/
def rankedTreeToGraph {A : RankedAlphabet} (t : RankedTree A) : LabeledGraph (treeGraphSyms A) where
  numNodes := numNodes t
  numNodes_pos := numNodes_pos t
  nodeLabel := fun i =>
    Fin.mk (nodeLabel t (nodeOfIdx t i.val i.isLt)).val
      (Nat.lt_of_lt_of_le (nodeLabel t (nodeOfIdx t i.val i.isLt)).isLt (Nat.le_max_left _ _))
  outEdge := fun s i =>
    if hs : s.val < A.maxRank then
      match childNode? t (nodeOfIdx t i.val i.isLt) (Fin.mk s.val hs) with
      | some c => some (Fin.mk (preorderIdx t c) (preorderIdx_lt t c))
      | none => none
    else none
  inEdge := fun s j =>
    let v := nodeOfIdx t j.val j.isLt
    if childNo v = s.val + 1 then
      match parentNode? t v with
      | some p => some (Fin.mk (preorderIdx t p) (preorderIdx_lt t p))
      | none => none
    else none
  out_in_iff := by
    intro s u v; dsimp only
    constructor
    . intro h
      by_cases hs : s.val < A.maxRank
      . simp only [hs, dite_true] at h
        cases hch : childNode? t (nodeOfIdx t u.val u.isLt) (Fin.mk s.val hs) with
        | none => rw [hch] at h; cases h
        | some c =>
          rw [hch] at h
          have hv : Fin.mk (preorderIdx t c) (preorderIdx_lt t c) = v := Option.some.inj h
          have hcEq : nodeOfIdx t v.val v.isLt = c := by
            apply preorderIdx_inj t; rw [preorderIdx_nodeOfIdx]; exact (congrArg Fin.val hv).symm
          have his : IsChild t (Fin.mk s.val hs) (nodeOfIdx t u.val u.isLt) c :=
            (childNode?_eq_some_iff t _ _ _).mp hch
          have hcn : childNo (nodeOfIdx t v.val v.isLt) = s.val + 1 := by
            rw [hcEq]; exact isChild_childNo his
          have hpar : parentNode? t (nodeOfIdx t v.val v.isLt) = some (nodeOfIdx t u.val u.isLt) := by
            rw [hcEq]; exact (parentNode?_eq_some_iff t c _).mpr (Exists.intro (Fin.mk s.val hs) his)
          simp only [hcn, ite_true, hpar]
          congr 1; apply Fin.ext; exact preorderIdx_nodeOfIdx t u.val u.isLt
      . simp only [hs, dite_false] at h; cases h
    . intro h
      by_cases hcn : childNo (nodeOfIdx t v.val v.isLt) = s.val + 1
      . simp only [hcn, ite_true] at h
        cases hpar : parentNode? t (nodeOfIdx t v.val v.isLt) with
        | none => rw [hpar] at h; cases h
        | some p =>
          rw [hpar] at h
          have hu : Fin.mk (preorderIdx t p) (preorderIdx_lt t p) = u := Option.some.inj h
          have hpEq : nodeOfIdx t u.val u.isLt = p := by
            apply preorderIdx_inj t; rw [preorderIdx_nodeOfIdx]; exact (congrArg Fin.val hu).symm
          cases (parentNode?_eq_some_iff t _ p).mp hpar with | intro j hj =>
          have hjs : j.val = s.val := by have := isChild_childNo hj; rw [hcn] at this; omega
          have hs : s.val < A.maxRank := by rw [<- hjs]; exact j.isLt
          have hjEq : j = Fin.mk s.val hs := Fin.ext hjs
          rw [hjEq] at hj
          have hch : childNode? t (nodeOfIdx t u.val u.isLt) (Fin.mk s.val hs) =
              some (nodeOfIdx t v.val v.isLt) := by
            rw [hpEq]; exact (childNode?_eq_some_iff t p _ _).mpr hj
          simp only [hs, dite_true, hch]
          congr 1; apply Fin.ext; exact preorderIdx_nodeOfIdx t v.val v.isLt
      . simp only [hcn, ite_false] at h; cases h
  weaklyConnected := by
    let outF : Fin (treeGraphSyms A) -> Fin (numNodes t) -> Option (Fin (numNodes t)) := fun s i =>
      if hs : s.val < A.maxRank then
        match childNode? t (nodeOfIdx t i.val i.isLt) (Fin.mk s.val hs) with
        | some c => some (Fin.mk (preorderIdx t c) (preorderIdx_lt t c))
        | none => none
      else none
    have hfromRoot : forall (len : Nat) (v : Node t), v.val.length = len ->
        RTC (fun x y => Exists fun s : Fin (treeGraphSyms A) => outF s x = some y \/ outF s y = some x)
          (Fin.mk (preorderIdx t (rootNode t)) (preorderIdx_lt t (rootNode t)))
          (Fin.mk (preorderIdx t v) (preorderIdx_lt t v)) := by
      intro len; induction len with
      | zero =>
        intro v hv
        have hveq : v = rootNode t := Node.ext ((List.eq_nil_of_length_eq_zero hv).trans (rootNode_val t).symm)
        subst hveq; exact RTC.refl _
      | succ l ih =>
        intro v hv
        cases hvn : v.val with
        | nil => rw [hvn] at hv; cases hv
        | cons x xs =>
          cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with | intro pre hpre =>
          cases hpre with | intro j hj =>
          have hvp : validPath t (pre ++ [j]) = true := by rw [<- hj, <- hvn]; exact v.property
          cases (validPath_append_singleton_iff t pre j).mp hvp with | intro hpreV hjlt =>
          let p : Node t := Subtype.mk pre hpreV
          have hlenP : p.val.length = l := by
            have := congrArg List.length (hvn.trans hj)
            simp only [List.length_append, List.length_singleton] at this; dsimp only [p]; omega
          have hjmax : j < A.maxRank :=
            Nat.lt_of_lt_of_le hjlt (A.rank_le_maxRank (subtreeAt t pre hpreV).rootLabel)
          have his : IsChild t (Fin.mk j hjmax) p v := hvn.trans hj
          have hstep : Exists fun s : Fin (treeGraphSyms A) =>
              outF s (Fin.mk (preorderIdx t p) (preorderIdx_lt t p)) =
                some (Fin.mk (preorderIdx t v) (preorderIdx_lt t v)) \/
              outF s (Fin.mk (preorderIdx t v) (preorderIdx_lt t v)) =
                some (Fin.mk (preorderIdx t p) (preorderIdx_lt t p)) := by
            refine Exists.intro (Fin.mk j (Nat.lt_of_lt_of_le hjmax (Nat.le_max_right _ _))) (Or.inl ?_)
            dsimp only [outF]; simp only [hjmax, dite_true]
            have hpN : nodeOfIdx t (preorderIdx t p) (preorderIdx_lt t p) = p :=
              preorderIdx_inj t (preorderIdx_nodeOfIdx t _ _)
            rw [hpN, (childNode?_eq_some_iff t p v (Fin.mk j hjmax)).mpr his]
          exact RTC.trans (ih p hlenP) (RTC.of_rel hstep)
    have hsym : forall {x y : Fin (numNodes t)},
        RTC (fun a b => Exists fun s : Fin (treeGraphSyms A) => outF s a = some b \/ outF s b = some a) x y ->
        RTC (fun a b => Exists fun s : Fin (treeGraphSyms A) => outF s a = some b \/ outF s b = some a) y x := by
      intro x y hr; induction hr with
      | refl _ => exact RTC.refl _
      | step hs _ ih => cases hs with | intro s hso => exact RTC.trans ih (RTC.of_rel (Exists.intro s (Or.symm hso)))
    intro u v
    have hu : Fin.mk (preorderIdx t (nodeOfIdx t u.val u.isLt)) (preorderIdx_lt t _) = u :=
      Fin.ext (preorderIdx_nodeOfIdx t u.val u.isLt)
    have hv : Fin.mk (preorderIdx t (nodeOfIdx t v.val v.isLt)) (preorderIdx_lt t _) = v :=
      Fin.ext (preorderIdx_nodeOfIdx t v.val v.isLt)
    rw [<- hu, <- hv]
    exact RTC.trans (hsym (hfromRoot _ _ rfl)) (hfromRoot _ _ rfl)

/-- Every `rankedTreeToGraph t` belongs to `IsRootedTreeGraph`. -/
theorem rankedTreeToGraph_isRootedTreeGraph {A : RankedAlphabet} (t : RankedTree A) :
    IsRootedTreeGraph (rankedTreeToGraph t) := by
  let rIdx : Fin (rankedTreeToGraph t).numNodes :=
    Fin.mk (preorderIdx t (rootNode t)) (preorderIdx_lt t (rootNode t))
  refine Exists.intro rIdx (And.intro ?_ (And.intro ?_ ?_))
  . intro s; dsimp only [rankedTreeToGraph, rIdx]
    have hrN : nodeOfIdx t (preorderIdx t (rootNode t)) (preorderIdx_lt t (rootNode t)) = rootNode t :=
      preorderIdx_inj t (preorderIdx_nodeOfIdx t _ _)
    have hcn : childNo (rootNode t) = 0 := (childNo_eq_zero_iff (rootNode t)).mpr rfl
    rw [hrN, hcn]; have hne : Not (0 = s.val + 1) := by omega
    simp only [hne, ite_false]
  . intro v s1 s2 u1 u2 h1 h2; dsimp only [rankedTreeToGraph] at h1 h2
    by_cases hc1 : childNo (nodeOfIdx t v.val v.isLt) = s1.val + 1
    . by_cases hc2 : childNo (nodeOfIdx t v.val v.isLt) = s2.val + 1
      . have hsEq : s1 = s2 := Fin.ext (by omega)
        subst hsEq; exact And.intro rfl (Option.some.inj (h1.symm.trans h2))
      . simp only [hc2, ite_false] at h2; cases h2
    . simp only [hc1, ite_false] at h1; cases h1
  . have hfromRoot : forall (len : Nat) (v : Node t), v.val.length = len ->
        DirReach (rankedTreeToGraph t) rIdx (Fin.mk (preorderIdx t v) (preorderIdx_lt t v)) := by
      intro len; induction len with
      | zero =>
        intro v hv
        have hveq : v = rootNode t := Node.ext ((List.eq_nil_of_length_eq_zero hv).trans (rootNode_val t).symm)
        subst hveq; exact RTC.refl _
      | succ l ih =>
        intro v hv
        cases hvn : v.val with
        | nil => rw [hvn] at hv; cases hv
        | cons x xs =>
          cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with | intro pre hpre =>
          cases hpre with | intro j hj =>
          have hvp : validPath t (pre ++ [j]) = true := by rw [<- hj, <- hvn]; exact v.property
          cases (validPath_append_singleton_iff t pre j).mp hvp with | intro hpreV hjlt =>
          let p : Node t := Subtype.mk pre hpreV
          have hlenP : p.val.length = l := by
            have := congrArg List.length (hvn.trans hj)
            simp only [List.length_append, List.length_singleton] at this; dsimp only [p]; omega
          have hjmax : j < A.maxRank :=
            Nat.lt_of_lt_of_le hjlt (A.rank_le_maxRank (subtreeAt t pre hpreV).rootLabel)
          have his : IsChild t (Fin.mk j hjmax) p v := hvn.trans hj
          have hstep : Exists fun s : Fin (treeGraphSyms A) =>
              (rankedTreeToGraph t).outEdge s (Fin.mk (preorderIdx t p) (preorderIdx_lt t p)) =
                some (Fin.mk (preorderIdx t v) (preorderIdx_lt t v)) := by
            refine Exists.intro (Fin.mk j (Nat.lt_of_lt_of_le hjmax (Nat.le_max_right _ _))) ?_
            dsimp only [rankedTreeToGraph]; simp only [hjmax, dite_true]
            have hpN : nodeOfIdx t (preorderIdx t p) (preorderIdx_lt t p) = p :=
              preorderIdx_inj t (preorderIdx_nodeOfIdx t _ _)
            rw [hpN, (childNode?_eq_some_iff t p v (Fin.mk j hjmax)).mpr his]
          exact RTC.trans (ih p hlenP) (RTC.of_rel hstep)
    intro v
    have hv : Fin.mk (preorderIdx t (nodeOfIdx t v.val v.isLt)) (preorderIdx_lt t _) = v :=
      Fin.ext (preorderIdx_nodeOfIdx t v.val v.isLt)
    rw [<- hv]; exact hfromRoot _ _ rfl

/-- Graph family of all ranked trees over a ranked alphabet `A`. -/
def IsRankedTreeGraph (A : RankedAlphabet) : GraphFamily (treeGraphSyms A) :=
  fun g => Exists fun t : RankedTree A => g = rankedTreeToGraph t

/-- Ranked trees over any ranked alphabet `A` form a searchable graph family (Section 7, p. 20). -/
theorem rankedTreeGraph_searchable (A : RankedAlphabet) : Searchable (IsRankedTreeGraph A) :=
  searchable_subset
    (fun _ hg => by cases hg with | intro t ht => rw [ht]; exact rankedTreeToGraph_isRootedTreeGraph t)
    (rootedTreeGraph_searchable (treeGraphSyms A))

/-! ## Section 3: Example 7.2 - Bracelet Graphs (Section 7, p. 20) -/

/-- A bracelet graph (Section 7, Example 7.2, p. 20): a locally injective weakly connected graph
in which every node has a unique incoming edge across all edge labels. Equivalently, a single
directed cycle with finite rooted trees hanging off its nodes. -/
def IsBraceletGraph {numSyms : Nat} (g : LabeledGraph numSyms) : Prop :=
  forall v : Fin g.numNodes,
    Exists fun s : Fin numSyms => Exists fun u : Fin g.numNodes =>
      g.inEdge s v = some u /\
      forall (s' : Fin numSyms) (u' : Fin g.numNodes),
        g.inEdge s' v = some u' -> s' = s /\ u' = u

/-- `IsBraceletGraph` is node-label-insensitive. -/
theorem braceletGraph_nodeLabelInsensitive (numSyms : Nat) :
    NodeLabelInsensitive (@IsBraceletGraph numSyms) := fun _ _ h => h

/-- Unique incoming edge label of node `v` in a bracelet graph. -/
noncomputable def braceletInLabel {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (v : Fin g.numNodes) : Fin numSyms :=
  Classical.choose (hb v)

/-- Unique incoming neighbor (parent) of node `v` in a bracelet graph. -/
noncomputable def braceletParent {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (v : Fin g.numNodes) : Fin g.numNodes :=
  Classical.choose (Classical.choose_spec (hb v))

/-- Exact incoming-edge equation for `braceletInLabel` and `braceletParent`. -/
theorem braceletParent_inEdge {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (v : Fin g.numNodes) :
    g.inEdge (braceletInLabel g hb v) v = some (braceletParent g hb v) :=
  (Classical.choose_spec (Classical.choose_spec (hb v))).1

/-- Uniqueness of incoming edge label and parent in a bracelet graph. -/
theorem braceletParent_unique {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (v : Fin g.numNodes) (s' : Fin numSyms) (u' : Fin g.numNodes)
    (h : g.inEdge s' v = some u') :
    s' = braceletInLabel g hb v /\ u' = braceletParent g hb v :=
  (Classical.choose_spec (Classical.choose_spec (hb v))).2 s' u' h

/-- Outgoing-edge characterization in a bracelet graph via `braceletInLabel` and `braceletParent`. -/
theorem bracelet_outEdge_eq_some_iff {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (s : Fin numSyms) (u v : Fin g.numNodes) :
    g.outEdge s u = some v <-> s = braceletInLabel g hb v /\ u = braceletParent g hb v := by
  rw [g.out_in_iff]
  exact Iff.intro (braceletParent_unique g hb v s u) (fun h => by rw [h.1, h.2]; exact braceletParent_inEdge g hb v)

/-- `n`-fold iteration of `braceletParent`. -/
noncomputable def braceletPIter {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) : Nat -> Fin g.numNodes -> Fin g.numNodes
  | 0, v => v
  | n + 1, v => braceletParent g hb (braceletPIter g hb n v)

/-- Additivity of `braceletPIter`. -/
theorem braceletPIter_add {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g) :
    forall (a b : Nat) (v : Fin g.numNodes),
      braceletPIter g hb (a + b) v = braceletPIter g hb b (braceletPIter g hb a v)
  | _, 0, _ => rfl
  | a, b + 1, v => by
    show braceletParent g hb (braceletPIter g hb (a + b) v) =
      braceletParent g hb (braceletPIter g hb b (braceletPIter g hb a v))
    rw [braceletPIter_add g hb a b v]

/-- Commutativity of `braceletPIter` with a single `braceletParent` step. -/
theorem braceletPIter_succ_inside {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (n : Nat) (v : Fin g.numNodes) :
    braceletPIter g hb (n + 1) v = braceletPIter g hb n (braceletParent g hb v) := by
  have h1 : n + 1 = 1 + n := Nat.add_comm n 1; rw [h1, braceletPIter_add]; rfl

/-- Predicate: node `x` lies on the unique directed cycle of the bracelet graph `g`. -/
def OnBraceletCycle {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    (x : Fin g.numNodes) : Prop :=
  Exists fun m : Nat => 0 < m /\ braceletPIter g hb m x = x

/-- Multiple of a cycle period fixes a cycle node. -/
theorem braceletPIter_mul_period {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) {x : Fin g.numNodes} {m : Nat} (hm : braceletPIter g hb m x = x) :
    forall q : Nat, braceletPIter g hb (q * m) x = x
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by rw [Nat.succ_mul, braceletPIter_add, braceletPIter_mul_period g hb hm q, hm]

/-- Every node reaches some cycle node by iterating `braceletParent`. -/
theorem bracelet_reaches_some_cycle {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) (u : Fin g.numNodes) :
    Exists fun t : Nat => OnBraceletCycle g hb (braceletPIter g hb t u) := by
  cases nat_seq_fin_pigeonhole (fun k => braceletPIter g hb k u) with | intro i hi =>
  cases hi with | intro j hj =>
  refine Exists.intro i (Exists.intro (j - i) (And.intro (by omega) ?_))
  rw [<- braceletPIter_add]; have hsum : i + (j - i) = j := by omega
  rw [hsum]; exact hj.2.2.symm

/-- Weak connectedness implies every node's parent orbit hits every cycle node `x`. -/
theorem bracelet_reaches_cycle_node {numSyms : Nat} (g : LabeledGraph numSyms)
    (hb : IsBraceletGraph g) {x : Fin g.numNodes} (hcyc : OnBraceletCycle g hb x)
    (w : Fin g.numNodes) :
    Exists fun d : Nat => braceletPIter g hb d w = x := by
  have hsame : forall a b : Fin g.numNodes,
      Exists fun p : Nat => Exists fun q : Nat =>
        braceletPIter g hb p a = braceletPIter g hb q b := by
    intro a b
    induction g.weaklyConnected a b with
    | refl _ => exact Exists.intro 0 (Exists.intro 0 rfl)
    | @step u1 u2 z hedge _ ih =>
      cases ih with | intro p2 hp2 => cases hp2 with | intro q2 hq2 =>
      cases hedge with | intro s hso =>
      cases hso with
      | inl hf =>
        have hpar : u1 = braceletParent g hb u2 := ((bracelet_outEdge_eq_some_iff g hb s u1 u2).mp hf).2
        refine Exists.intro p2 (Exists.intro (q2 + 1) ?_)
        rw [hpar, <- braceletPIter_succ_inside]
        show braceletParent g hb (braceletPIter g hb p2 u2) =
          braceletParent g hb (braceletPIter g hb q2 z)
        rw [hq2]
      | inr hbwd =>
        have hpar : u2 = braceletParent g hb u1 := ((bracelet_outEdge_eq_some_iff g hb s u2 u1).mp hbwd).2
        refine Exists.intro (p2 + 1) (Exists.intro q2 ?_)
        rw [braceletPIter_succ_inside, <- hpar]; exact hq2
  cases hsame w x with | intro a ha => cases ha with | intro b hab =>
  cases hcyc with | intro m hm =>
  have hge : b <= b * m := by
    have := Nat.mul_le_mul_left b hm.1; simpa [Nat.mul_one] using this
  let c := b * m - b
  refine Exists.intro (a + c) ?_
  rw [braceletPIter_add, hab, <- braceletPIter_add]
  have hsum : b + c = b * m := by omega
  rw [hsum]; exact braceletPIter_mul_period g hb hm.2 b

/-- Minimal cut-tree distance `CutDist g hb x v d`: `d` is the least number of `braceletParent`
steps from `v` to `x`. -/
def CutDist {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    (x v : Fin g.numNodes) (d : Nat) : Prop :=
  braceletPIter g hb d v = x /\ forall j : Nat, j < d -> Not (braceletPIter g hb j v = x)

/-- `CutDist` at `x` itself is `0`. -/
theorem cutDist_self {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    (x : Fin g.numNodes) : CutDist g hb x x 0 :=
  And.intro rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Stepping along any outgoing edge `v -> c` with `c != x` increments `CutDist` by `1`. -/
theorem cutDist_child {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    {x v c : Fin g.numNodes} {s : Fin numSyms} {d : Nat}
    (hd : CutDist g hb x v d) (he : g.outEdge s v = some c) (hne : Not (c = x)) :
    CutDist g hb x c (d + 1) := by
  have hpar : v = braceletParent g hb c := ((bracelet_outEdge_eq_some_iff g hb s v c).mp he).2
  constructor
  . rw [braceletPIter_succ_inside, <- hpar]; exact hd.1
  . intro j hj
    cases j with
    | zero => exact hne
    | succ j' => rw [braceletPIter_succ_inside, <- hpar]; exact hd.2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Every `CutDist g hb x v d` satisfies `d < g.numNodes`. -/
theorem cutDist_lt {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    {x v : Fin g.numNodes} {d : Nat} (hd : CutDist g hb x v d) : d < g.numNodes := by
  by_cases hlt : d < g.numNodes
  . exact hlt
  . exfalso
    have hge : g.numNodes <= d := Nat.le_of_not_lt hlt
    cases fin_pigeonhole_succ g.numNodes (fun i => braceletPIter g hb i.val v) with | intro a ha =>
    cases ha with | intro b hab =>
    have hbd : b.val <= d := Nat.le_trans (Nat.le_of_lt_succ b.isLt) hge
    have hshort : braceletPIter g hb (d - (b.val - a.val)) v = x := by
      have h1 : d - (b.val - a.val) = a.val + (d - b.val) := by omega
      have h2 : b.val + (d - b.val) = d := by omega
      rw [h1, braceletPIter_add, hab.2, <- braceletPIter_add, h2]; exact hd.1
    exact hd.2 (d - (b.val - a.val)) (by omega) hshort

/-- Structured control states of the `1`-pebble bracelet guide `braceletGuide S`. -/
inductive BrState (S : Nat) where
  -- Drop pebble `0` at current node and begin cut-tree DFS (`saw = false`).
  | drop : BrState S
  -- Retrieve pebble `0` after off-cycle DFS and step up one parent.
  | popUp : BrState S
  -- Retrieve pebble `0` after on-cycle full-graph DFS and halt.
  | popHalt : BrState S
  -- Halting state.
  | halt : BrState S
  -- Cut-tree DFS trying outgoing edge `i` (at `i = S`, test `peb 0`).
  | desc (saw : Bool) (i : Fin (S + 1)) : BrState S
  -- Execute `outmove 0 s` into child.
  | descStep (saw : Bool) (s : Fin S) : BrState S
  -- Test whether the arrived child carries pebble `0` (entered cycle from above).
  | checkPeb (saw : Bool) (s : Fin S) : BrState S
  -- Step back along `inmove 0 s` from marked node with `saw = true`.
  | backStep (s : Fin S) : BrState S
  -- Ascend from finished non-marked node: find unique incoming edge `i`.
  | asc (saw : Bool) (i : Fin (S + 1)) : BrState S
  -- Execute `inmove 0 s` back to parent at `desc saw (s + 1)`.
  | ascStep (saw : Bool) (s : Fin S) : BrState S
  -- After `popUp`, find unique incoming edge `i` to step one node up.
  | up (i : Fin (S + 1)) : BrState S
  -- Execute `inmove 0 s` to parent and restart at `drop`.
  | upStep (s : Fin S) : BrState S

/-- Encode `BrState S` injectively into `Fin (13 * S + 9)`. -/
def brEncode (S : Nat) : BrState S -> Fin (13 * S + 9)
  | .drop => Fin.mk 0 (by omega)
  | .popUp => Fin.mk 1 (by omega)
  | .popHalt => Fin.mk 2 (by omega)
  | .halt => Fin.mk 3 (by omega)
  | .desc saw i => Fin.mk (4 + cond saw (S + 1) 0 + i.val)
      (by have := i.isLt; cases saw <;> dsimp only [cond] <;> omega)
  | .descStep saw s => Fin.mk (6 + 2 * S + cond saw S 0 + s.val)
      (by have := s.isLt; cases saw <;> dsimp only [cond] <;> omega)
  | .checkPeb saw s => Fin.mk (6 + 4 * S + cond saw S 0 + s.val)
      (by have := s.isLt; cases saw <;> dsimp only [cond] <;> omega)
  | .backStep s => Fin.mk (6 + 6 * S + s.val) (by have := s.isLt; omega)
  | .asc saw i => Fin.mk (6 + 7 * S + cond saw (S + 1) 0 + i.val)
      (by have := i.isLt; cases saw <;> dsimp only [cond] <;> omega)
  | .ascStep saw s => Fin.mk (8 + 9 * S + cond saw S 0 + s.val)
      (by have := s.isLt; cases saw <;> dsimp only [cond] <;> omega)
  | .up i => Fin.mk (8 + 11 * S + i.val) (by have := i.isLt; omega)
  | .upStep s => Fin.mk (9 + 12 * S + s.val) (by have := s.isLt; omega)

/-- Decode `Fin (13 * S + 9)` into `BrState S`. -/
def brDecode (S : Nat) (q : Fin (13 * S + 9)) : BrState S :=
  if q.val = 0 then .drop
  else if q.val = 1 then .popUp
  else if q.val = 2 then .popHalt
  else if q.val = 3 then .halt
  else if h1 : q.val < 5 + S then .desc false (Fin.mk (q.val - 4) (by omega))
  else if h2 : q.val < 6 + 2 * S then .desc true (Fin.mk (q.val - (5 + S)) (by omega))
  else if h3 : q.val < 6 + 3 * S then .descStep false (Fin.mk (q.val - (6 + 2 * S)) (by omega))
  else if h4 : q.val < 6 + 4 * S then .descStep true (Fin.mk (q.val - (6 + 3 * S)) (by omega))
  else if h5 : q.val < 6 + 5 * S then .checkPeb false (Fin.mk (q.val - (6 + 4 * S)) (by omega))
  else if h6 : q.val < 6 + 6 * S then .checkPeb true (Fin.mk (q.val - (6 + 5 * S)) (by omega))
  else if h7 : q.val < 6 + 7 * S then .backStep (Fin.mk (q.val - (6 + 6 * S)) (by omega))
  else if h8 : q.val < 7 + 8 * S then .asc false (Fin.mk (q.val - (6 + 7 * S)) (by omega))
  else if h9 : q.val < 8 + 9 * S then .asc true (Fin.mk (q.val - (7 + 8 * S)) (by omega))
  else if h10 : q.val < 8 + 10 * S then .ascStep false (Fin.mk (q.val - (8 + 9 * S)) (by omega))
  else if h11 : q.val < 8 + 11 * S then .ascStep true (Fin.mk (q.val - (8 + 10 * S)) (by omega))
  else if h12 : q.val < 9 + 12 * S then .up (Fin.mk (q.val - (8 + 11 * S)) (by omega))
  else .upStep (Fin.mk (q.val - (9 + 12 * S)) (by have := q.isLt; omega))

/-- Exact left-inverse law `brDecode S (brEncode S st) = st`. -/
theorem brDecode_brEncode (S : Nat) (st : BrState S) : brDecode S (brEncode S st) = st := by
  cases st with
  | drop | popUp | popHalt | halt => rfl
  | desc saw i =>
    cases saw with
    | false =>
      unfold brDecode brEncode; dsimp only [cond]; have hi := i.isLt
      simp only [show Not (4 + 0 + i.val = 0) by omega, show Not (4 + 0 + i.val = 1) by omega,
        show Not (4 + 0 + i.val = 2) by omega, show Not (4 + 0 + i.val = 3) by omega,
        show 4 + 0 + i.val < 5 + S by omega, ite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    | true =>
      unfold brDecode brEncode; dsimp only [cond]; have hi := i.isLt
      simp only [show Not (4 + (S + 1) + i.val = 0) by omega, show Not (4 + (S + 1) + i.val = 1) by omega,
        show Not (4 + (S + 1) + i.val = 2) by omega, show Not (4 + (S + 1) + i.val = 3) by omega,
        show Not (4 + (S + 1) + i.val < 5 + S) by omega, show 4 + (S + 1) + i.val < 6 + 2 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
  | descStep saw s =>
    cases saw with
    | false =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (6 + 2 * S + 0 + s.val = 0) by omega, show Not (6 + 2 * S + 0 + s.val = 1) by omega,
        show Not (6 + 2 * S + 0 + s.val = 2) by omega, show Not (6 + 2 * S + 0 + s.val = 3) by omega,
        show Not (6 + 2 * S + 0 + s.val < 5 + S) by omega, show Not (6 + 2 * S + 0 + s.val < 6 + 2 * S) by omega,
        show 6 + 2 * S + 0 + s.val < 6 + 3 * S by omega, ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    | true =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (6 + 2 * S + S + s.val = 0) by omega, show Not (6 + 2 * S + S + s.val = 1) by omega,
        show Not (6 + 2 * S + S + s.val = 2) by omega, show Not (6 + 2 * S + S + s.val = 3) by omega,
        show Not (6 + 2 * S + S + s.val < 5 + S) by omega, show Not (6 + 2 * S + S + s.val < 6 + 2 * S) by omega,
        show Not (6 + 2 * S + S + s.val < 6 + 3 * S) by omega, show 6 + 2 * S + S + s.val < 6 + 4 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
  | checkPeb saw s =>
    cases saw with
    | false =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (6 + 4 * S + 0 + s.val = 0) by omega, show Not (6 + 4 * S + 0 + s.val = 1) by omega,
        show Not (6 + 4 * S + 0 + s.val = 2) by omega, show Not (6 + 4 * S + 0 + s.val = 3) by omega,
        show Not (6 + 4 * S + 0 + s.val < 5 + S) by omega, show Not (6 + 4 * S + 0 + s.val < 6 + 2 * S) by omega,
        show Not (6 + 4 * S + 0 + s.val < 6 + 3 * S) by omega, show Not (6 + 4 * S + 0 + s.val < 6 + 4 * S) by omega,
        show 6 + 4 * S + 0 + s.val < 6 + 5 * S by omega, ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    | true =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (6 + 4 * S + S + s.val = 0) by omega, show Not (6 + 4 * S + S + s.val = 1) by omega,
        show Not (6 + 4 * S + S + s.val = 2) by omega, show Not (6 + 4 * S + S + s.val = 3) by omega,
        show Not (6 + 4 * S + S + s.val < 5 + S) by omega, show Not (6 + 4 * S + S + s.val < 6 + 2 * S) by omega,
        show Not (6 + 4 * S + S + s.val < 6 + 3 * S) by omega, show Not (6 + 4 * S + S + s.val < 6 + 4 * S) by omega,
        show Not (6 + 4 * S + S + s.val < 6 + 5 * S) by omega, show 6 + 4 * S + S + s.val < 6 + 6 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
  | backStep s =>
    unfold brDecode brEncode; have hs := s.isLt
    simp only [show Not (6 + 6 * S + s.val = 0) by omega, show Not (6 + 6 * S + s.val = 1) by omega,
      show Not (6 + 6 * S + s.val = 2) by omega, show Not (6 + 6 * S + s.val = 3) by omega,
      show Not (6 + 6 * S + s.val < 5 + S) by omega, show Not (6 + 6 * S + s.val < 6 + 2 * S) by omega,
      show Not (6 + 6 * S + s.val < 6 + 3 * S) by omega, show Not (6 + 6 * S + s.val < 6 + 4 * S) by omega,
      show Not (6 + 6 * S + s.val < 6 + 5 * S) by omega, show Not (6 + 6 * S + s.val < 6 + 6 * S) by omega,
      show 6 + 6 * S + s.val < 6 + 7 * S by omega, ite_false, dite_false, dite_true]
    congr 1; apply Fin.ext; dsimp only; omega
  | asc saw i =>
    cases saw with
    | false =>
      unfold brDecode brEncode; dsimp only [cond]; have hi := i.isLt
      simp only [show Not (6 + 7 * S + 0 + i.val = 0) by omega, show Not (6 + 7 * S + 0 + i.val = 1) by omega,
        show Not (6 + 7 * S + 0 + i.val = 2) by omega, show Not (6 + 7 * S + 0 + i.val = 3) by omega,
        show Not (6 + 7 * S + 0 + i.val < 5 + S) by omega, show Not (6 + 7 * S + 0 + i.val < 6 + 2 * S) by omega,
        show Not (6 + 7 * S + 0 + i.val < 6 + 3 * S) by omega, show Not (6 + 7 * S + 0 + i.val < 6 + 4 * S) by omega,
        show Not (6 + 7 * S + 0 + i.val < 6 + 5 * S) by omega, show Not (6 + 7 * S + 0 + i.val < 6 + 6 * S) by omega,
        show Not (6 + 7 * S + 0 + i.val < 6 + 7 * S) by omega, show 6 + 7 * S + 0 + i.val < 7 + 8 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    | true =>
      unfold brDecode brEncode; dsimp only [cond]; have hi := i.isLt
      simp only [show Not (6 + 7 * S + (S + 1) + i.val = 0) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val = 1) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val = 2) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val = 3) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 5 + S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 2 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 3 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 4 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 5 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 6 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 6 + 7 * S) by omega,
        show Not (6 + 7 * S + (S + 1) + i.val < 7 + 8 * S) by omega,
        show 6 + 7 * S + (S + 1) + i.val < 8 + 9 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
  | ascStep saw s =>
    cases saw with
    | false =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (8 + 9 * S + 0 + s.val = 0) by omega, show Not (8 + 9 * S + 0 + s.val = 1) by omega,
        show Not (8 + 9 * S + 0 + s.val = 2) by omega, show Not (8 + 9 * S + 0 + s.val = 3) by omega,
        show Not (8 + 9 * S + 0 + s.val < 5 + S) by omega, show Not (8 + 9 * S + 0 + s.val < 6 + 2 * S) by omega,
        show Not (8 + 9 * S + 0 + s.val < 6 + 3 * S) by omega, show Not (8 + 9 * S + 0 + s.val < 6 + 4 * S) by omega,
        show Not (8 + 9 * S + 0 + s.val < 6 + 5 * S) by omega, show Not (8 + 9 * S + 0 + s.val < 6 + 6 * S) by omega,
        show Not (8 + 9 * S + 0 + s.val < 6 + 7 * S) by omega, show Not (8 + 9 * S + 0 + s.val < 7 + 8 * S) by omega,
        show Not (8 + 9 * S + 0 + s.val < 8 + 9 * S) by omega, show 8 + 9 * S + 0 + s.val < 8 + 10 * S by omega,
        ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    | true =>
      unfold brDecode brEncode; dsimp only [cond]; have hs := s.isLt
      simp only [show Not (8 + 9 * S + S + s.val = 0) by omega, show Not (8 + 9 * S + S + s.val = 1) by omega,
        show Not (8 + 9 * S + S + s.val = 2) by omega, show Not (8 + 9 * S + S + s.val = 3) by omega,
        show Not (8 + 9 * S + S + s.val < 5 + S) by omega, show Not (8 + 9 * S + S + s.val < 6 + 2 * S) by omega,
        show Not (8 + 9 * S + S + s.val < 6 + 3 * S) by omega, show Not (8 + 9 * S + S + s.val < 6 + 4 * S) by omega,
        show Not (8 + 9 * S + S + s.val < 6 + 5 * S) by omega, show Not (8 + 9 * S + S + s.val < 6 + 6 * S) by omega,
        show Not (8 + 9 * S + S + s.val < 6 + 7 * S) by omega, show Not (8 + 9 * S + S + s.val < 7 + 8 * S) by omega,
        show Not (8 + 9 * S + S + s.val < 8 + 9 * S) by omega, show Not (8 + 9 * S + S + s.val < 8 + 10 * S) by omega,
        show 8 + 9 * S + S + s.val < 8 + 11 * S by omega, ite_false, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
  | up i =>
    unfold brDecode brEncode; have hi := i.isLt
    simp only [show Not (8 + 11 * S + i.val = 0) by omega, show Not (8 + 11 * S + i.val = 1) by omega,
      show Not (8 + 11 * S + i.val = 2) by omega, show Not (8 + 11 * S + i.val = 3) by omega,
      show Not (8 + 11 * S + i.val < 5 + S) by omega, show Not (8 + 11 * S + i.val < 6 + 2 * S) by omega,
      show Not (8 + 11 * S + i.val < 6 + 3 * S) by omega, show Not (8 + 11 * S + i.val < 6 + 4 * S) by omega,
      show Not (8 + 11 * S + i.val < 6 + 5 * S) by omega, show Not (8 + 11 * S + i.val < 6 + 6 * S) by omega,
      show Not (8 + 11 * S + i.val < 6 + 7 * S) by omega, show Not (8 + 11 * S + i.val < 7 + 8 * S) by omega,
      show Not (8 + 11 * S + i.val < 8 + 9 * S) by omega, show Not (8 + 11 * S + i.val < 8 + 10 * S) by omega,
      show Not (8 + 11 * S + i.val < 8 + 11 * S) by omega, show 8 + 11 * S + i.val < 9 + 12 * S by omega,
      ite_false, dite_false, dite_true]
    congr 1; apply Fin.ext; dsimp only; omega
  | upStep s =>
    unfold brDecode brEncode; have hs := s.isLt
    simp only [show Not (9 + 12 * S + s.val = 0) by omega, show Not (9 + 12 * S + s.val = 1) by omega,
      show Not (9 + 12 * S + s.val = 2) by omega, show Not (9 + 12 * S + s.val = 3) by omega,
      show Not (9 + 12 * S + s.val < 5 + S) by omega, show Not (9 + 12 * S + s.val < 6 + 2 * S) by omega,
      show Not (9 + 12 * S + s.val < 6 + 3 * S) by omega, show Not (9 + 12 * S + s.val < 6 + 4 * S) by omega,
      show Not (9 + 12 * S + s.val < 6 + 5 * S) by omega, show Not (9 + 12 * S + s.val < 6 + 6 * S) by omega,
      show Not (9 + 12 * S + s.val < 6 + 7 * S) by omega, show Not (9 + 12 * S + s.val < 7 + 8 * S) by omega,
      show Not (9 + 12 * S + s.val < 8 + 9 * S) by omega, show Not (9 + 12 * S + s.val < 8 + 10 * S) by omega,
      show Not (9 + 12 * S + s.val < 8 + 11 * S) by omega, show Not (9 + 12 * S + s.val < 9 + 12 * S) by omega,
      ite_false, dite_false]
    congr 1; apply Fin.ext; dsimp only; omega

/-- Local instruction list for `braceletGuide S` given state index `q` and decoded tag `st`. -/
def brInstrsOf (S : Nat) (q : Fin (13 * S + 9)) : BrState S -> List (GPebInstr S 1 (13 * S + 9) 1)
  | .drop =>
    [GPebInstr.mk q (.op (.drop (Fin.mk 0 (Nat.zero_lt_one)) (Fin.mk 0 (Nat.zero_lt_one))))
      (brEncode S (.desc false (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .popUp =>
    [GPebInstr.mk q (.op (.retrieve (Fin.mk 0 (Nat.zero_lt_one))))
      (brEncode S (.up (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .popHalt =>
    [GPebInstr.mk q (.op (.retrieve (Fin.mk 0 (Nat.zero_lt_one)))) (brEncode S .halt)]
  | .halt => []
  | .desc saw i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    let p0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.outedge h0 s)) (brEncode S (.descStep saw s)),
       GPebInstr.mk q (.negTest (.outedge h0 s)) (brEncode S (.desc saw (Fin.mk (i.val + 1) (by omega))))]
    else
      [GPebInstr.mk q (.posTest (.peb h0 p0)) (brEncode S (cond saw .popHalt .popUp)),
       GPebInstr.mk q (.negTest (.peb h0 p0)) (brEncode S (.asc saw (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .descStep saw s =>
    [GPebInstr.mk q (.op (.outmove (Fin.mk 0 (Nat.zero_lt_one)) s)) (brEncode S (.checkPeb saw s))]
  | .checkPeb saw s =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    let p0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    [GPebInstr.mk q (.posTest (.peb h0 p0)) (brEncode S (.backStep s)),
     GPebInstr.mk q (.negTest (.peb h0 p0)) (brEncode S (.desc saw (Fin.mk 0 (Nat.zero_lt_succ S))))]
  | .backStep s =>
    [GPebInstr.mk q (.op (.inmove (Fin.mk 0 (Nat.zero_lt_one)) s))
      (brEncode S (.desc true (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))]
  | .asc saw i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.inedge h0 s)) (brEncode S (.ascStep saw s)),
       GPebInstr.mk q (.negTest (.inedge h0 s)) (brEncode S (.asc saw (Fin.mk (i.val + 1) (by omega))))]
    else []
  | .ascStep saw s =>
    [GPebInstr.mk q (.op (.inmove (Fin.mk 0 (Nat.zero_lt_one)) s))
      (brEncode S (.desc saw (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))]
  | .up i =>
    let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
    if h : i.val < S then
      let s : Fin S := Fin.mk i.val h
      [GPebInstr.mk q (.posTest (.inedge h0 s)) (brEncode S (.upStep s)),
       GPebInstr.mk q (.negTest (.inedge h0 s)) (brEncode S (.up (Fin.mk (i.val + 1) (by omega))))]
    else []
  | .upStep s =>
    [GPebInstr.mk q (.op (.inmove (Fin.mk 0 (Nat.zero_lt_one)) s)) (brEncode S .drop)]

/-- Per-state instruction table for `braceletGuide S`. -/
def brInstrsAt (S : Nat) (q : Fin (13 * S + 9)) : List (GPebInstr S 1 (13 * S + 9) 1) :=
  brInstrsOf S q (brDecode S q)

/-- Fast evaluation of `brInstrsAt` on encoded states. -/
theorem brInstrsAt_encode (S : Nat) (st : BrState S) :
    brInstrsAt S (brEncode S st) = brInstrsOf S (brEncode S st) st := by
  unfold brInstrsAt; rw [brDecode_brEncode]

/-- The `1`-pebble `1`-head `NoJumps` deterministic guide for bracelet graphs (Example 7.2). -/
def braceletGuide (S : Nat) : GNPWA S 1 :=
  mkSrcGNPWA (13 * S + 9) 1 (brEncode S .drop) (fun q => decide (q = brEncode S .halt)) (brInstrsAt S)

/-- Source-consistency of `brInstrsAt`. -/
theorem brInstrsAt_src (S : Nat) (q : Fin (13 * S + 9))
    (ins : GPebInstr S 1 (13 * S + 9) 1) (hm : Membership.mem (brInstrsAt S q) ins) :
    ins.src = q := by
  unfold brInstrsAt at hm
  generalize hdec : brDecode S q = st at hm
  cases st with
  | drop | popUp | popHalt | descStep _ _ | backStep _ | ascStep _ _ | upStep _ =>
    unfold brInstrsOf at hm; rw [List.mem_singleton.mp hm]
  | halt => cases hm
  | checkPeb _ _ =>
    unfold brInstrsOf at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm with | inl e => rw [e] | inr e => rw [e]
  | desc _ i =>
    unfold brInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e] | inr e => rw [e]
    . simp only [h, dite_false, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e] | inr e => rw [e]
  | asc _ i | up i =>
    unfold brInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e] | inr e => rw [e]
    . simp only [h, dite_false] at hm; cases hm

/-- `braceletGuide` is deterministic. -/
theorem braceletGuide_isDet (S : Nat) : (braceletGuide S).IsDet := by
  apply mkSrcGNPWA_isDet (brInstrsAt_src S)
  intro q i1 i2 hm1 hm2 hne
  unfold brInstrsAt at hm1 hm2
  generalize hdec : brDecode S q = st at hm1 hm2
  cases st with
  | drop | popUp | popHalt | descStep _ _ | backStep _ | ascStep _ _ | upStep _ =>
    unfold brInstrsOf at hm1 hm2; exact localDet_singleton _ i1 i2 hm1 hm2 hne
  | halt => cases hm1
  | checkPeb _ _ =>
    unfold brInstrsOf at hm1 hm2; exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
  | desc _ i =>
    unfold brInstrsOf at hm1 hm2; dsimp only at hm1 hm2
    by_cases h : i.val < S
    . simp only [h, dite_true] at hm1 hm2; exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
    . simp only [h, dite_false] at hm1 hm2; exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
  | asc _ i | up i =>
    unfold brInstrsOf at hm1 hm2; dsimp only at hm1 hm2
    by_cases h : i.val < S
    . simp only [h, dite_true] at hm1 hm2; exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
    . simp only [h, dite_false] at hm1 hm2; cases hm1

/-- `braceletGuide` uses no head-jump instructions. -/
theorem braceletGuide_noJumps (S : Nat) : (braceletGuide S).NoJumps := by
  apply mkSrcGNPWA_noJumps
  intro q ins hm
  unfold brInstrsAt at hm
  generalize hdec : brDecode S q = st at hm
  cases st with
  | drop | popUp | popHalt | descStep _ _ | backStep _ | ascStep _ _ | upStep _ =>
    unfold brInstrsOf at hm; rw [List.mem_singleton.mp hm]; trivial
  | halt => cases hm
  | checkPeb _ _ =>
    unfold brInstrsOf at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
  | desc _ i =>
    unfold brInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
    . simp only [h, dite_false, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
  | asc _ i | up i =>
    unfold brInstrsOf at hm; dsimp only at hm
    by_cases h : i.val < S
    . simp only [h, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
    . simp only [h, dite_false] at hm; cases hm

/-- Helper: `asc` loop at `v` ascends along its unique incoming edge `(s, p)` to `desc saw (s + 1)`. -/
theorem br_ascend_parent {S : Nat} (g : LabeledGraph S) (hb : IsBraceletGraph g)
    (saw : Bool) {v p : Fin g.numNodes} {s : Fin S} (hin : g.inEdge s v = some p)
    (alpha : GPebStack g 1) :
    forall i : Nat, forall hi : i <= s.val,
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S (.asc saw (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) alpha)
        (GConfig.mk (brEncode S (.desc saw (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))
          (constTuple 1 p) alpha) := by
  intro i hi
  have huniq : forall s' u', g.inEdge s' v = some u' -> s' = s := fun s' u' h' =>
    (braceletParent_unique g hb v s' u' h').1.trans (braceletParent_unique g hb v s p hin).1.symm
  have hgen : forall rem i, (hi : i <= s.val) -> rem = s.val - i ->
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S (.asc saw (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) alpha)
        (GConfig.mk (brEncode S (.desc saw (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))
          (constTuple 1 p) alpha) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hseq : Fin.mk i hlt = s := Fin.ext (by dsimp only; omega)
      have hst1 : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.asc saw (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) alpha)
          (GConfig.mk (brEncode S (.ascStep saw s)) (constTuple 1 v) alpha) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true, hseq]
          exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hin]; rfl
      have hst2 : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.ascStep saw s)) (constTuple 1 v) alpha)
          (GConfig.mk (brEncode S (.desc saw (Fin.mk (s.val + 1) (Nat.succ_lt_succ s.isLt))))
            (constTuple 1 p) alpha) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro hin (And.intro (fun h hne => ?_) rfl)))
          exact absurd (fin1_eq_zero h) hne
      exact RTC.step hst1 (RTC.of_rel hst2)
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hnone : g.inEdge (Fin.mk i hlt) v = none := by
        cases hopt : g.inEdge (Fin.mk i hlt) v with
        | none => rfl
        | some u' =>
          have := congrArg Fin.val (huniq (Fin.mk i hlt) u' hopt); dsimp only at this; omega
      have hst : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.asc saw (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) alpha)
          (GConfig.mk (brEncode S (.asc saw (Fin.mk (i + 1) (by have := s.isLt; omega)))) (constTuple 1 v) alpha) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hnone]; intro hc; cases hc
      exact RTC.step hst (ih (i + 1) (by omega) (by omega))
  exact hgen (s.val - i) i hi rfl

/-- Helper: `up` loop moves one step up along `v`'s unique incoming edge to `.drop` at `parent v`. -/
theorem br_up_parent {S : Nat} (g : LabeledGraph S) (hb : IsBraceletGraph g) (v : Fin g.numNodes) :
    let s := braceletInLabel g hb v
    let p := braceletParent g hb v
    forall i : Nat, forall hi : i <= s.val,
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S (.up (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (brEncode S .drop) (constTuple 1 p) []) := by
  intro s p i hi
  have hin : g.inEdge s v = some p := braceletParent_inEdge g hb v
  have hgen : forall rem i, (hi : i <= s.val) -> rem = s.val - i ->
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S (.up (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
        (GConfig.mk (brEncode S .drop) (constTuple 1 p) []) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hseq : Fin.mk i hlt = s := Fin.ext (by dsimp only; omega)
      have hst1 : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.up (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (brEncode S (.upStep s)) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true, hseq]
          exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hin]; rfl
      have hst2 : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.upStep s)) (constTuple 1 v) [])
          (GConfig.mk (brEncode S .drop) (constTuple 1 p) []) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; exact List.Mem.head _
        . refine And.intro rfl (And.intro rfl (And.intro hin (And.intro (fun h hne => ?_) rfl)))
          exact absurd (fin1_eq_zero h) hne
      exact RTC.step hst1 (RTC.of_rel hst2)
    | succ r ih =>
      intro i hi hrem
      have hlt : i < S := by have := s.isLt; omega
      have hnone : g.inEdge (Fin.mk i hlt) v = none := by
        cases hopt : g.inEdge (Fin.mk i hlt) v with
        | none => rfl
        | some u' =>
          have := congrArg Fin.val (braceletParent_unique g hb v (Fin.mk i hlt) u' hopt).1; dsimp only at this; omega
      have hst : GStep (braceletGuide S) g
          (GConfig.mk (brEncode S (.up (Fin.mk i (by have := s.isLt; omega)))) (constTuple 1 v) [])
          (GConfig.mk (brEncode S (.up (Fin.mk (i + 1) (by have := s.isLt; omega)))) (constTuple 1 v) []) := by
        apply mkSrcGNPWA_step1 (brInstrsAt_src S)
        . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true]
          exact List.Mem.tail _ (List.Mem.head _)
        . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
          dsimp only [gEvalTest, constTuple]; rw [hnone]; intro hc; cases hc
      exact RTC.step hst (ih (i + 1) (by omega) (by omega))
  exact hgen (s.val - i) i hi rfl

/-- Descend-in-cut-tree predicate: `w` lies in the cut subtree rooted at `v` (not re-entering `x`). -/
def InCutSubtree {numSyms : Nat} (g : LabeledGraph numSyms) (hb : IsBraceletGraph g)
    (x v w : Fin g.numNodes) : Prop :=
  Exists fun e : Nat =>
    braceletPIter g hb e w = v /\ forall j : Nat, j < e -> Not (braceletPIter g hb j w = x)

/-- Unified pebble-guarded DFS theorem for `braceletGuide`: works for both off-cycle and on-cycle
pebble positions `x`, returning the exact `saw'` flag indicating whether `x` was entered from above. -/
theorem br_dfs_cutSubtree {S : Nat} (g : LabeledGraph S) (hb : IsBraceletGraph g)
    (x : Fin g.numNodes) :
    let alpha : GPebStack g 1 := [Prod.mk (Fin.mk 0 (Nat.zero_lt_one)) x]
    forall (fuel d : Nat) (v : Fin g.numNodes) (saw : Bool),
      d + fuel = g.numNodes -> CutDist g hb x v d ->
      Exists fun saw' : Bool =>
        GReach (braceletGuide S) g
          (GConfig.mk (brEncode S (.desc saw (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) alpha)
          (GConfig.mk (brEncode S (.desc saw' (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 v) alpha) /\
        (saw' = true <-> saw = true \/
          Exists fun w : Fin g.numNodes =>
            InCutSubtree g hb x v w /\ Exists fun s : Fin S => g.outEdge s w = some x) /\
        (forall w : Fin g.numNodes, InCutSubtree g hb x v w ->
          Exists fun cfg : GConfig (braceletGuide S) g =>
            GReach (braceletGuide S) g
              (GConfig.mk (brEncode S (.desc saw (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 v) alpha) cfg /\
            cfg.heads (Fin.mk 0 (Nat.zero_lt_one)) = w) := by
  intro alpha fuel
  induction fuel with
  | zero => intro d v _ hsum hd; have hlt := cutDist_lt g hb hd; omega
  | succ fuel' ihFuel =>
    intro d v saw hsum hd
    have hinner : forall (rem i : Nat) (hi : i <= S) (saw0 : Bool), rem = S - i ->
        Exists fun saw' : Bool =>
          GReach (braceletGuide S) g
            (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha)
            (GConfig.mk (brEncode S (.desc saw' (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 v) alpha) /\
          (saw' = true <-> saw0 = true \/
            Exists fun s : Fin S => i <= s.val /\
              (g.outEdge s v = some x \/
               Exists fun ch : Fin g.numNodes => Not (ch = x) /\ g.outEdge s v = some ch /\
                 Exists fun w : Fin g.numNodes =>
                   InCutSubtree g hb x ch w /\ Exists fun s' : Fin S => g.outEdge s' w = some x)) /\
          (forall (s : Fin S) (ch w : Fin g.numNodes), i <= s.val ->
            Not (ch = x) -> g.outEdge s v = some ch -> InCutSubtree g hb x ch w ->
            Exists fun cfg : GConfig (braceletGuide S) g =>
              GReach (braceletGuide S) g
                (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha) cfg /\
              cfg.heads (Fin.mk 0 (Nat.zero_lt_one)) = w) := by
      intro rem; induction rem with
      | zero =>
        intro i hi saw0 hrem
        have hfin : Fin.mk i (Nat.lt_succ_of_le hi) = Fin.mk S (Nat.lt_succ_self S) := Fin.ext (by dsimp only; omega)
        rw [hfin]
        refine Exists.intro saw0 (And.intro (RTC.refl _) (And.intro ?_ ?_))
        . constructor
          . intro hs; exact Or.inl hs
          . intro h; cases h with | inl hs => exact hs | inr hex => cases hex with | intro s hs => have := s.isLt; omega
        . intro s _ _ hle; have := s.isLt; omega
      | succ r ihR =>
        intro i hi saw0 hrem
        have hlt : i < S := by omega
        let si : Fin S := Fin.mk i hlt
        cases hout : g.outEdge si v with
        | none =>
          have hskip : GStep (braceletGuide S) g
              (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha)
              (GConfig.mk (brEncode S (.desc saw0 (Fin.mk (i + 1) (Nat.succ_lt_succ hlt))))
                (constTuple 1 v) alpha) := by
            apply mkSrcGNPWA_step1 (brInstrsAt_src S)
            . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true]
              exact List.Mem.tail _ (List.Mem.head _)
            . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
              dsimp only [gEvalTest, constTuple]; rw [hout]; intro hc; cases hc
          cases ihR (i + 1) hlt saw0 (by omega) with | intro saw' hsaw' =>
          refine Exists.intro saw' (And.intro (RTC.step hskip hsaw'.1) (And.intro ?_ ?_))
          . constructor
            . intro ht
              cases hsaw'.2.1.mp ht with
              | inl hs0 => exact Or.inl hs0
              | inr hex =>
                cases hex with | intro s hs =>
                exact Or.inr (Exists.intro s (And.intro (Nat.le_of_succ_le hs.1) hs.2))
            . intro h; apply hsaw'.2.1.mpr
              cases h with
              | inl hs0 => exact Or.inl hs0
              | inr hex =>
                cases hex with | intro s hs =>
                cases Nat.eq_or_lt_of_le hs.1 with
                | inl heq =>
                  have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hs
                  cases hs.2 with | inl hnone => cases hnone | inr hch => cases hch with | intro _ h2 => cases h2.2.1
                | inr hgt => exact Or.inr (Exists.intro s (And.intro hgt hs.2))
          . intro s ch w hle hne hsc hcw
            cases Nat.eq_or_lt_of_le hle with
            | inl heq => have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hsc; cases hsc
            | inr hgt =>
              cases hsaw'.2.2 s ch w hgt hne hsc hcw with | intro cfg hcfg =>
              exact Exists.intro cfg (And.intro (RTC.step hskip hcfg.1) hcfg.2)
        | some ch =>
          have hst1 : GStep (braceletGuide S) g
              (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha)
              (GConfig.mk (brEncode S (.descStep saw0 si)) (constTuple 1 v) alpha) := by
            apply mkSrcGNPWA_step1 (brInstrsAt_src S)
            . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only; simp only [hlt, dite_true]; exact List.Mem.head _
            . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
              dsimp only [gEvalTest, constTuple]; rw [hout]; rfl
          have hst2 : GStep (braceletGuide S) g
              (GConfig.mk (brEncode S (.descStep saw0 si)) (constTuple 1 v) alpha)
              (GConfig.mk (brEncode S (.checkPeb saw0 si)) (constTuple 1 ch) alpha) := by
            apply mkSrcGNPWA_step1 (brInstrsAt_src S)
            . rw [brInstrsAt_encode]; exact List.Mem.head _
            . refine And.intro rfl (And.intro rfl (And.intro hout (And.intro (fun h hne => ?_) rfl)))
              exact absurd (fin1_eq_zero h) hne
          by_cases hchx : ch = x
          . subst hchx
            have hst3 : GStep (braceletGuide S) g
                (GConfig.mk (brEncode S (.checkPeb saw0 si)) (constTuple 1 ch) alpha)
                (GConfig.mk (brEncode S (.backStep si)) (constTuple 1 ch) alpha) := by
              apply mkSrcGNPWA_step1 (brInstrsAt_src S)
              . rw [brInstrsAt_encode]; exact List.Mem.head _
              . exact And.intro rfl (And.intro rfl (And.intro (List.Mem.head _) (And.intro rfl rfl)))
            have hst4 : GStep (braceletGuide S) g
                (GConfig.mk (brEncode S (.backStep si)) (constTuple 1 ch) alpha)
                (GConfig.mk (brEncode S (.desc true (Fin.mk (i + 1) (Nat.succ_lt_succ hlt))))
                  (constTuple 1 v) alpha) := by
              apply mkSrcGNPWA_step1 (brInstrsAt_src S)
              . rw [brInstrsAt_encode]; exact List.Mem.head _
              . refine And.intro rfl (And.intro rfl
                  (And.intro ((g.out_in_iff si v ch).mp hout) (And.intro (fun h hne => ?_) rfl)))
                exact absurd (fin1_eq_zero h) hne
            have htoNext : GReach (braceletGuide S) g
                (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha)
                (GConfig.mk (brEncode S (.desc true (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 v) alpha) :=
              RTC.step hst1 (RTC.step hst2 (RTC.step hst3 (RTC.of_rel hst4)))
            cases ihR (i + 1) hlt true (by omega) with | intro saw' hsaw' =>
            have hsawTrue : saw' = true := hsaw'.2.1.mpr (Or.inl rfl)
            refine Exists.intro saw' (And.intro (RTC.trans htoNext hsaw'.1) (And.intro ?_ ?_))
            . exact Iff.intro (fun _ => Or.inr (Exists.intro si
                (And.intro (Nat.le_refl i) (Or.inl hout)))) (fun _ => hsawTrue)
            . intro s c w hle hne hsc hcw
              cases Nat.eq_or_lt_of_le hle with
              | inl heq =>
                have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hsc
                exact absurd (Option.some.inj hsc.symm) hne
              | inr hgt =>
                cases hsaw'.2.2 s c w hgt hne hsc hcw with | intro cfg hcfg =>
                exact Exists.intro cfg (And.intro (RTC.trans htoNext hcfg.1) hcfg.2)
          . have hst3 : GStep (braceletGuide S) g
                (GConfig.mk (brEncode S (.checkPeb saw0 si)) (constTuple 1 ch) alpha)
                (GConfig.mk (brEncode S (.desc saw0 (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 ch) alpha) := by
              apply mkSrcGNPWA_step1 (brInstrsAt_src S)
              . rw [brInstrsAt_encode]; exact List.Mem.tail _ (List.Mem.head _)
              . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
                intro hm; exact hchx (Prod.mk.inj (List.mem_singleton.mp hm)).2
            cases ihFuel (d + 1) ch saw0 (by omega) (cutDist_child g hb hd hout hchx) with | intro saw1 hsaw1 =>
            have hst4 : GStep (braceletGuide S) g
                (GConfig.mk (brEncode S (.desc saw1 (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 ch) alpha)
                (GConfig.mk (brEncode S (.asc saw1 (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 ch) alpha) := by
              apply mkSrcGNPWA_step1 (brInstrsAt_src S)
              . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only
                have hnot : Not (S < S) := by omega
                simp only [hnot, dite_false]; exact List.Mem.tail _ (List.Mem.head _)
              . refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl rfl)))
                intro hm; exact hchx (Prod.mk.inj (List.mem_singleton.mp hm)).2
            have hasc := br_ascend_parent g hb saw1 ((g.out_in_iff si v ch).mp hout) alpha 0 (Nat.zero_le _)
            have htoNext : GReach (braceletGuide S) g
                (GConfig.mk (brEncode S (.desc saw0 (Fin.mk i (Nat.lt_succ_of_le hi)))) (constTuple 1 v) alpha)
                (GConfig.mk (brEncode S (.desc saw1 (Fin.mk (i + 1) (Nat.succ_lt_succ hlt)))) (constTuple 1 v) alpha) :=
              RTC.step hst1 (RTC.step hst2 (RTC.step hst3 (RTC.trans hsaw1.1 (RTC.step hst4 hasc))))
            cases ihR (i + 1) hlt saw1 (by omega) with | intro saw' hsaw' =>
            refine Exists.intro saw' (And.intro (RTC.trans htoNext hsaw'.1) (And.intro ?_ ?_))
            . constructor
              . intro ht
                cases hsaw'.2.1.mp ht with
                | inl hs1 =>
                  cases hsaw1.2.1.mp hs1 with
                  | inl hs0 => exact Or.inl hs0
                  | inr hex =>
                    exact Or.inr (Exists.intro si (And.intro (Nat.le_refl i)
                      (Or.inr (Exists.intro ch (And.intro hchx (And.intro hout hex))))))
                | inr hex =>
                  cases hex with | intro s hs =>
                  exact Or.inr (Exists.intro s (And.intro (Nat.le_of_succ_le hs.1) hs.2))
              . intro h; apply hsaw'.2.1.mpr
                cases h with
                | inl hs0 => exact Or.inl (hsaw1.2.1.mpr (Or.inl hs0))
                | inr hex =>
                  cases hex with | intro s hs =>
                  cases Nat.eq_or_lt_of_le hs.1 with
                  | inl heq =>
                    have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hs
                    cases hs.2 with
                    | inl hx => exact absurd (Option.some.inj hx) hchx
                    | inr hch2 =>
                      cases hch2 with | intro ch2 h2 =>
                      have hceq : ch = ch2 := Option.some.inj h2.2.1; subst hceq
                      exact Or.inl (hsaw1.2.1.mpr (Or.inr h2.2.2))
                  | inr hgt => exact Or.inr (Exists.intro s (And.intro hgt hs.2))
            . intro s c w hle hne hsc hcw
              cases Nat.eq_or_lt_of_le hle with
              | inl heq =>
                have hsEq : s = si := Fin.ext heq.symm; rw [hsEq, hout] at hsc
                have hceq : ch = c := Option.some.inj hsc; subst hceq
                cases hsaw1.2.2 w hcw with | intro cfg hcfg =>
                exact Exists.intro cfg
                  (And.intro (RTC.step hst1 (RTC.step hst2 (RTC.step hst3 hcfg.1))) hcfg.2)
              | inr hgt =>
                cases hsaw'.2.2 s c w hgt hne hsc hcw with | intro cfg hcfg =>
                exact Exists.intro cfg (And.intro (RTC.trans htoNext hcfg.1) hcfg.2)
    cases hinner S 0 (Nat.zero_le S) saw (Nat.sub_zero S).symm with | intro saw' hsaw' =>
    refine Exists.intro saw' (And.intro hsaw'.1 (And.intro ?_ ?_))
    . constructor
      . intro ht
        cases hsaw'.2.1.mp ht with
        | inl hs0 => exact Or.inl hs0
        | inr hex =>
          cases hex with | intro s hs =>
          cases hs.2 with
          | inl hx =>
            exact Or.inr (Exists.intro v
              (And.intro (Exists.intro 0 (And.intro rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))))
                (Exists.intro s hx)))
          | inr hch =>
            cases hch with | intro ch h2 => cases h2.2.2 with | intro w hw => cases hw.1 with | intro e he =>
            have hpar : v = braceletParent g hb ch :=
              ((bracelet_outEdge_eq_some_iff g hb s v ch).mp h2.2.1).2
            refine Or.inr (Exists.intro w (And.intro (Exists.intro (e + 1) (And.intro ?_ ?_)) hw.2))
            . show braceletParent g hb (braceletPIter g hb e w) = v; rw [he.1, <- hpar]
            . intro j hj
              cases Nat.lt_or_ge j e with
              | inl hje => exact he.2 j hje
              | inr hge =>
                have hjeq : j = e := by omega
                rw [hjeq, he.1]; exact h2.1
      . intro h; apply hsaw'.2.1.mpr
        cases h with
        | inl hs0 => exact Or.inl hs0
        | inr hex =>
          cases hex with | intro w hw => cases hw.1 with | intro e he =>
          cases e with
          | zero =>
            have hwv : w = v := he.1; subst hwv
            cases hw.2 with | intro s hs => exact Or.inr (Exists.intro s (And.intro (Nat.zero_le _) (Or.inl hs)))
          | succ e' =>
            let ch := braceletPIter g hb e' w
            have hpar : braceletParent g hb ch = v := he.1
            let s := braceletInLabel g hb ch
            have hout : g.outEdge s v = some ch :=
              (bracelet_outEdge_eq_some_iff g hb s v ch).mpr (And.intro rfl hpar.symm)
            have hchx : Not (ch = x) := he.2 e' (Nat.lt_succ_self e')
            have hinCh : InCutSubtree g hb x ch w :=
              Exists.intro e' (And.intro rfl fun j hj => he.2 j (Nat.lt_succ_of_lt hj))
            exact Or.inr (Exists.intro s (And.intro (Nat.zero_le _)
              (Or.inr (Exists.intro ch (And.intro hchx (And.intro hout
                (Exists.intro w (And.intro hinCh hw.2))))))))
    . intro w hw
      cases hw with | intro e he =>
      cases e with
      | zero => have hwv : w = v := he.1; subst hwv; exact Exists.intro _ (And.intro (RTC.refl _) rfl)
      | succ e' =>
        let ch := braceletPIter g hb e' w
        have hpar : braceletParent g hb ch = v := he.1
        let s := braceletInLabel g hb ch
        have hout : g.outEdge s v = some ch :=
          (bracelet_outEdge_eq_some_iff g hb s v ch).mpr (And.intro rfl hpar.symm)
        have hchx : Not (ch = x) := he.2 e' (Nat.lt_succ_self e')
        have hinCh : InCutSubtree g hb x ch w :=
          Exists.intro e' (And.intro rfl fun j hj => he.2 j (Nat.lt_succ_of_lt hj))
        exact hsaw'.2.2 s ch w (Nat.zero_le _) hchx hout hinCh

/-- Example 7.2 (Section 7, p. 20): every bracelet graph family is searchable by the `1`-pebble
`1`-head `NoJumps` deterministic guide `braceletGuide S`. -/
theorem example7_2_bracelets_searchable (S : Nat) : Searchable (@IsBraceletGraph S) := by
  refine Exists.intro (braceletGuide S)
    (And.intro (braceletGuide_noJumps S) (And.intro (braceletGuide_isDet S) ?_))
  intro g hb u
  let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
  let p0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
  have honCycle : forall x : Fin g.numNodes, OnBraceletCycle g hb x ->
      (Exists fun c : GConfig (braceletGuide S) g =>
        GReach (braceletGuide S) g (GConfig.mk (brEncode S .drop) (constTuple 1 x) []) c /\
        GIsHalting (braceletGuide S) g c) /\
      (forall w : Fin g.numNodes,
        Exists fun c' : GConfig (braceletGuide S) g =>
          GReach (braceletGuide S) g (GConfig.mk (brEncode S .drop) (constTuple 1 x) []) c' /\
          c'.heads h0 = w) := by
    intro x hcyc
    let alpha : GPebStack g 1 := [Prod.mk p0 x]
    have hdrop : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S .drop) (constTuple 1 x) [])
        (GConfig.mk (brEncode S (.desc false (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 x) alpha) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro List.not_mem_nil (And.intro rfl rfl)))
    cases br_dfs_cutSubtree g hb x g.numNodes 0 x false (Nat.zero_add g.numNodes)
      (cutDist_self g hb x) with | intro saw' hsaw' =>
    have hallIn : forall w : Fin g.numNodes, InCutSubtree g hb x x w := by
      intro w
      cases bracelet_reaches_cycle_node g hb hcyc w with | intro d0 hd0 =>
      cases nat_exists_min (fun d => braceletPIter g hb d w = x) d0 hd0 with | intro d hd =>
      exact Exists.intro d hd
    have hsawTrue : saw' = true := by
      apply hsaw'.2.1.mpr; right
      refine Exists.intro (braceletParent g hb x) (And.intro (hallIn (braceletParent g hb x)) ?_)
      exact Exists.intro (braceletInLabel g hb x)
        ((bracelet_outEdge_eq_some_iff g hb _ _ x).mpr (And.intro rfl rfl))
    subst hsawTrue
    have htestEnd : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S (.desc true (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 x) alpha)
        (GConfig.mk (brEncode S .popHalt) (constTuple 1 x) alpha) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only
        have hnot : Not (S < S) := by omega
        simp only [hnot, dite_false, cond]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro (List.Mem.head _) (And.intro rfl rfl)))
    have hpop : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S .popHalt) (constTuple 1 x) alpha)
        (GConfig.mk (brEncode S .halt) (constTuple 1 x) []) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro x rfl)))
    constructor
    . refine Exists.intro (GConfig.mk (brEncode S .halt) (constTuple 1 x) [])
        (And.intro (RTC.step hdrop (RTC.trans hsaw'.1 (RTC.step htestEnd (RTC.of_rel hpop)))) ?_)
      exact mkSrcGNPWA_halting_of_nil (brInstrsAt_src S) (by rw [brInstrsAt_encode]; rfl)
    . intro w
      cases hsaw'.2.2 w (hallIn w) with | intro cfg hcfg =>
      exact Exists.intro cfg (And.intro (RTC.step hdrop hcfg.1) hcfg.2)
  have hoffCycle : forall x : Fin g.numNodes, Not (OnBraceletCycle g hb x) ->
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S .drop) (constTuple 1 x) [])
        (GConfig.mk (brEncode S .drop) (constTuple 1 (braceletParent g hb x)) []) := by
    intro x hnotcyc
    let alpha : GPebStack g 1 := [Prod.mk p0 x]
    have hdrop : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S .drop) (constTuple 1 x) [])
        (GConfig.mk (brEncode S (.desc false (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 x) alpha) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro List.not_mem_nil (And.intro rfl rfl)))
    cases br_dfs_cutSubtree g hb x g.numNodes 0 x false (Nat.zero_add g.numNodes)
      (cutDist_self g hb x) with | intro saw' hsaw' =>
    have hsawFalse : saw' = false := by
      cases hsf : saw' with
      | false => rfl
      | true =>
        exfalso
        cases hsaw'.2.1.mp hsf with
        | inl hfls => cases hfls
        | inr hex =>
          cases hex with | intro w hw => cases hw.1 with | intro e he => cases hw.2 with | intro s hs =>
          have hpar : w = braceletParent g hb x := ((bracelet_outEdge_eq_some_iff g hb s w x).mp hs).2
          apply hnotcyc
          refine Exists.intro (e + 1) (And.intro (Nat.zero_lt_succ e) ?_)
          rw [braceletPIter_succ_inside, <- hpar]; exact he.1
    subst hsawFalse
    have htestEnd : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S (.desc false (Fin.mk S (Nat.lt_succ_self S)))) (constTuple 1 x) alpha)
        (GConfig.mk (brEncode S .popUp) (constTuple 1 x) alpha) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; unfold brInstrsOf; dsimp only
        have hnot : Not (S < S) := by omega
        simp only [hnot, dite_false, cond]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro (List.Mem.head _) (And.intro rfl rfl)))
    have hpop : GStep (braceletGuide S) g
        (GConfig.mk (brEncode S .popUp) (constTuple 1 x) alpha)
        (GConfig.mk (brEncode S (.up (Fin.mk 0 (Nat.zero_lt_succ S)))) (constTuple 1 x) []) := by
      apply mkSrcGNPWA_step1 (brInstrsAt_src S)
      . rw [brInstrsAt_encode]; exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro x rfl)))
    exact RTC.step hdrop (RTC.trans hsaw'.1 (RTC.step htestEnd
      (RTC.step hpop (br_up_parent g hb x 0 (Nat.zero_le _)))))
  cases bracelet_reaches_some_cycle g hb u with | intro t0 ht0 =>
  cases nat_exists_min (fun t => OnBraceletCycle g hb (braceletPIter g hb t u)) t0 ht0 with | intro t ht =>
  have hreachCyc : forall (k : Nat) (v : Fin g.numNodes),
      (forall j : Nat, j < k -> Not (OnBraceletCycle g hb (braceletPIter g hb j v))) ->
      GReach (braceletGuide S) g
        (GConfig.mk (brEncode S .drop) (constTuple 1 v) [])
        (GConfig.mk (brEncode S .drop) (constTuple 1 (braceletPIter g hb k v)) []) := by
    intro k; induction k with
    | zero => intro v _; exact RTC.refl _
    | succ k' ih =>
      intro v hno
      have hv : Not (OnBraceletCycle g hb v) := hno 0 (Nat.zero_lt_succ k')
      have h1 := hoffCycle v hv
      have h2 := ih (braceletParent g hb v) (fun j hj => by
        rw [<- braceletPIter_succ_inside]; exact hno (j + 1) (Nat.succ_lt_succ hj))
      rw [<- braceletPIter_succ_inside] at h2; exact RTC.trans h1 h2
  have htoCyc := hreachCyc t u ht.2
  cases honCycle (braceletPIter g hb t u) ht.1 with | intro hhalt hvis =>
  constructor
  . cases hhalt with | intro c hc => exact Exists.intro c (And.intro (RTC.trans htoCyc hc.1) hc.2)
  . intro w
    cases hvis w with | intro c' hc' =>
    exact Exists.intro c' (And.intro (RTC.trans htoCyc hc'.1) (Exists.intro h0 hc'.2))

/-- Leaf-to-root identification (literal Example 7.2 construction, p. 20): given any ranked tree `t`
and a non-root leaf `leaf`, remove `leaf` and redirect its incoming edge `(j, p -> leaf)` to the
root of `t`, obtaining a bracelet graph with `numNodes t - 1` nodes. -/
def rankedTreeLeafToBracelet {A : RankedAlphabet} (t : RankedTree A)
    (leaf : Node t) (hleaf : A.rank (nodeLabel t leaf) = 0)
    (hneRoot : Not (leaf = rootNode t)) : LabeledGraph (treeGraphSyms A) :=
  let gT := rankedTreeToGraph t
  let lIdx := preorderIdx t leaf
  have hlPos : 0 < lIdx := by
    cases Nat.eq_zero_or_pos lIdx with
    | inl h0 => exact absurd ((preorderIdx_eq_zero_iff t leaf).mp h0) hneRoot
    | inr hp => exact hp
  have hlLt : lIdx < gT.numNodes := preorderIdx_lt t leaf
  have hmPos : 0 < gT.numNodes - 1 := by omega
  let toOld : Fin (gT.numNodes - 1) -> Fin gT.numNodes := fun i =>
    if hi : i.val < lIdx then Fin.mk i.val (by omega)
    else Fin.mk (i.val + 1) (by have := i.isLt; omega)
  let fromOld : Fin gT.numNodes -> Fin (gT.numNodes - 1) := fun i =>
    if hi : i.val < lIdx then Fin.mk i.val (by omega)
    else if he : i.val = lIdx then Fin.mk 0 hmPos
    else Fin.mk (i.val - 1) (by have := i.isLt; omega)
  have hleafNoOut : forall s : Fin (treeGraphSyms A), gT.outEdge s (Fin.mk lIdx hlLt) = none := by
    intro s; dsimp only [gT, rankedTreeToGraph]
    by_cases hs : s.val < A.maxRank
    . simp only [hs, dite_true]
      cases hc : childNode? t (nodeOfIdx t lIdx hlLt) (Fin.mk s.val hs) with
      | none => rfl
      | some c =>
        have hlt := (childNode?_isSome_iff t _ _).mp (Exists.intro c hc)
        have hEq : nodeOfIdx t lIdx hlLt = leaf := preorderIdx_inj t (preorderIdx_nodeOfIdx t _ _)
        rw [hEq, hleaf] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    . simp only [hs, dite_false]
  have hrootIdx : preorderIdx t (rootNode t) = 0 := (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl
  have hrootNoIn : forall s : Fin (treeGraphSyms A), gT.inEdge s (Fin.mk 0 gT.numNodes_pos) = none := by
    intro s; dsimp only [gT, rankedTreeToGraph]
    have hrEq : nodeOfIdx t 0 (numNodes_pos t) = rootNode t :=
      preorderIdx_inj t (by rw [preorderIdx_nodeOfIdx, hrootIdx])
    have hcn : childNo (rootNode t) = 0 := (childNo_eq_zero_iff (rootNode t)).mpr rfl
    rw [hrEq, hcn]
    have hne : Not (0 = s.val + 1) := by omega
    simp only [hne, ite_false]
  have hfromTo : forall i : Fin (gT.numNodes - 1), fromOld (toOld i) = i := by
    intro i; dsimp only [fromOld, toOld]
    by_cases hi : i.val < lIdx
    . simp only [hi, dite_true]
    . have h1 : Not (i.val + 1 < lIdx) := by omega
      have h2 : Not (i.val + 1 = lIdx) := by omega
      simp only [hi, h1, h2, dite_false]; apply Fin.ext; dsimp only; omega
  have htoFrom : forall j : Fin gT.numNodes, Not (j.val = lIdx) -> toOld (fromOld j) = j := by
    intro j hne; dsimp only [fromOld, toOld]
    by_cases hj : j.val < lIdx
    . simp only [hj, dite_true]
    . have h1 : Not (j.val - 1 < lIdx) := by omega
      simp only [hj, hne, h1, dite_false]; apply Fin.ext; dsimp only; omega
  have hfromLeaf : fromOld (Fin.mk lIdx hlLt) = Fin.mk 0 hmPos := by
    dsimp only [fromOld]
    have h1 : Not (lIdx < lIdx) := by omega
    simp only [h1, dite_false, dite_true]
  have htoZero : toOld (Fin.mk 0 hmPos) = Fin.mk 0 gT.numNodes_pos := by
    dsimp only [toOld]; simp only [hlPos, dite_true]
  { numNodes := gT.numNodes - 1
    numNodes_pos := hmPos
    nodeLabel := fun i => gT.nodeLabel (toOld i)
    outEdge := fun s i => match gT.outEdge s (toOld i) with | some v => some (fromOld v) | none => none
    inEdge := fun s j =>
      if j.val = 0 then match gT.inEdge s (Fin.mk lIdx hlLt) with | some p => some (fromOld p) | none => none
      else match gT.inEdge s (toOld j) with | some p => some (fromOld p) | none => none
    out_in_iff := by
      intro s u v; constructor
      . intro h
        cases ho : gT.outEdge s (toOld u) with
        | none => rw [ho] at h; cases h
        | some w =>
          rw [ho] at h; have hfv : fromOld w = v := Option.some.inj h
          have hinW : gT.inEdge s w = some (toOld u) := (gT.out_in_iff s (toOld u) w).mp ho
          by_cases hwl : w.val = lIdx
          . have hwEq : w = Fin.mk lIdx hlLt := Fin.ext hwl
            rw [hwEq] at hinW hfv
            have hv0 : v.val = 0 := by rw [<- hfv, hfromLeaf]
            simp only [hv0, ite_true, hinW]; exact congrArg some (hfromTo u)
          . have hw0 : Not (w.val = 0) := fun hwz => by
              have hwe : w = Fin.mk 0 gT.numNodes_pos := Fin.ext hwz
              rw [hwe, hrootNoIn s] at hinW; cases hinW
            have htw : toOld v = w := by rw [<- hfv]; exact htoFrom w hwl
            have hvne0 : Not (v.val = 0) := fun hvz => by
              have hveq : v = Fin.mk 0 hmPos := Fin.ext hvz
              rw [hveq, htoZero] at htw; exact hw0 (congrArg Fin.val htw).symm
            simp only [hvne0, ite_false, htw, hinW]; exact congrArg some (hfromTo u)
      . intro h
        by_cases hv0 : v.val = 0
        . simp only [hv0, ite_true] at h
          cases hi : gT.inEdge s (Fin.mk lIdx hlLt) with
          | none => rw [hi] at h; cases h
          | some p =>
            rw [hi] at h; have hfp : fromOld p = u := Option.some.inj h
            have ho := (gT.out_in_iff s p (Fin.mk lIdx hlLt)).mpr hi
            have hpne : Not (p.val = lIdx) := fun hpl => by
              have hpe : p = Fin.mk lIdx hlLt := Fin.ext hpl; rw [hpe, hleafNoOut s] at ho; cases ho
            have htu : toOld u = p := by rw [<- hfp]; exact htoFrom p hpne
            rw [htu, ho]; dsimp only; rw [hfromLeaf]; exact congrArg some (Fin.ext hv0.symm)
        . simp only [hv0, ite_false] at h
          cases hi : gT.inEdge s (toOld v) with
          | none => rw [hi] at h; cases h
          | some p =>
            rw [hi] at h; have hfp : fromOld p = u := Option.some.inj h
            have ho := (gT.out_in_iff s p (toOld v)).mpr hi
            have hpne : Not (p.val = lIdx) := fun hpl => by
              have hpe : p = Fin.mk lIdx hlLt := Fin.ext hpl; rw [hpe, hleafNoOut s] at ho; cases ho
            have htu : toOld u = p := by rw [<- hfp]; exact htoFrom p hpne
            rw [htu, ho]; exact congrArg some (hfromTo v)
    weaklyConnected := by
      have hmap : forall x y : Fin gT.numNodes,
          RTC (fun a b => Exists fun s : Fin (treeGraphSyms A) =>
            gT.outEdge s a = some b \/ gT.outEdge s b = some a) x y ->
          RTC (fun a b : Fin (gT.numNodes - 1) => Exists fun s : Fin (treeGraphSyms A) =>
            (match gT.outEdge s (toOld a) with | some v => some (fromOld v) | none => none) = some b \/
            (match gT.outEdge s (toOld b) with | some v => some (fromOld v) | none => none) = some a)
            (fromOld x) (fromOld y) := by
        intro x y hr; induction hr with
        | refl _ => exact RTC.refl _
        | @step a b _ hedge _ ih =>
          refine RTC.trans (RTC.of_rel ?_) ih
          cases hedge with | intro s hso =>
          cases hso with
          | inl hf =>
            have hane : Not (a.val = lIdx) := fun hal => by
              have hae : a = Fin.mk lIdx hlLt := Fin.ext hal; rw [hae, hleafNoOut s] at hf; cases hf
            refine Exists.intro s (Or.inl ?_); rw [htoFrom a hane, hf]
          | inr hb =>
            have hbne : Not (b.val = lIdx) := fun hbl => by
              have hbe : b = Fin.mk lIdx hlLt := Fin.ext hbl; rw [hbe, hleafNoOut s] at hb; cases hb
            refine Exists.intro s (Or.inr ?_); rw [htoFrom b hbne, hb]
      intro u v
      have := hmap (toOld u) (toOld v) (gT.weaklyConnected (toOld u) (toOld v))
      rw [hfromTo u, hfromTo v] at this; exact this }

/-- Every `rankedTreeLeafToBracelet` graph belongs to `IsBraceletGraph`. -/
theorem rankedTreeLeafToBracelet_isBracelet {A : RankedAlphabet} (t : RankedTree A)
    (leaf : Node t) (hleaf : A.rank (nodeLabel t leaf) = 0)
    (hneRoot : Not (leaf = rootNode t)) :
    IsBraceletGraph (rankedTreeLeafToBracelet t leaf hleaf hneRoot) := by
  let gT := rankedTreeToGraph t
  cases rankedTreeToGraph_isRootedTreeGraph t with | intro rIdx hr =>
  have hnonRootHasIn : forall w : Fin gT.numNodes, Not (w.val = 0) ->
      Exists fun s : Fin (treeGraphSyms A) => Exists fun p : Fin gT.numNodes => gT.inEdge s w = some p := by
    intro w hw0
    cases hp : parentNode? t (nodeOfIdx t w.val w.isLt) with
    | none =>
      have hwr := (parentNode?_eq_none_iff t _).mp hp
      have hidx := preorderIdx_nodeOfIdx t w.val w.isLt
      rw [hwr, (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl] at hidx
      exact absurd hidx.symm hw0
    | some p =>
      cases (parentNode?_eq_some_iff t _ p).mp hp with | intro j hj =>
      let sym : Fin (treeGraphSyms A) := Fin.mk j.val (Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _))
      refine Exists.intro sym (Exists.intro (Fin.mk (preorderIdx t p) (preorderIdx_lt t p)) ?_)
      dsimp only [gT, rankedTreeToGraph, sym]; have hcn := isChild_childNo hj; simp only [hcn, ite_true, hp]
  intro v; dsimp only [rankedTreeLeafToBracelet]
  by_cases hv0 : v.val = 0
  . simp only [hv0, ite_true]
    have hlne : Not (preorderIdx t leaf = 0) := fun h0 => hneRoot ((preorderIdx_eq_zero_iff t leaf).mp h0)
    cases hnonRootHasIn (Fin.mk (preorderIdx t leaf) (preorderIdx_lt t leaf)) hlne with | intro s hs =>
    cases hs with | intro p hp =>
    have hp0 : (rankedTreeToGraph t).inEdge s (Fin.mk (preorderIdx t leaf) (preorderIdx_lt t leaf)) = some p := hp
    have hlPos : 0 < preorderIdx t leaf := by
      cases Nat.eq_zero_or_pos (preorderIdx t leaf) with | inl h0 => exact absurd h0 hlne | inr h => exact h
    have hlLt : preorderIdx t leaf < numNodes t := preorderIdx_lt t leaf
    have hpLt : p.val < numNodes t := p.isLt
    let tgt : Fin (numNodes t - 1) :=
      if hi : p.val < preorderIdx t leaf then Fin.mk p.val (by omega)
      else if he : p.val = preorderIdx t leaf then Fin.mk 0 (by omega)
      else Fin.mk (p.val - 1) (by omega)
    refine Exists.intro s (Exists.intro tgt (And.intro ?_ ?_))
    . rw [hp0]; rfl
    . intro s' u' h'
      cases hi' : (rankedTreeToGraph t).inEdge s' (Fin.mk (preorderIdx t leaf) (preorderIdx_lt t leaf)) with
      | none => rw [hi'] at h'; cases h'
      | some p' =>
        rw [hi'] at h'; have heq := hr.2.1 _ s' s p' p hi' hp0
        rw [heq.2] at h'; exact And.intro heq.1 (Option.some.inj h'.symm)
  . simp only [hv0, ite_false]
    let lIdx := preorderIdx t leaf
    have hlne : Not (lIdx = 0) := fun h0 => hneRoot ((preorderIdx_eq_zero_iff t leaf).mp h0)
    have hlPos : 0 < lIdx := by cases Nat.eq_zero_or_pos lIdx with | inl h0 => exact absurd h0 hlne | inr h => exact h
    have hlLt : lIdx < numNodes t := preorderIdx_lt t leaf
    have hvlt : v.val < numNodes t - 1 := v.isLt
    let oldV : Fin gT.numNodes :=
      if hi : v.val < lIdx then Fin.mk v.val (by change v.val < numNodes t; omega)
      else Fin.mk (v.val + 1) (by change v.val + 1 < numNodes t; omega)
    have holdNe : Not (oldV.val = 0) := by
      dsimp only [oldV]; by_cases hlt : v.val < lIdx <;> simp [hlt] <;> omega
    cases hnonRootHasIn oldV holdNe with | intro s hs =>
    cases hs with | intro p hp =>
    have hp' : (rankedTreeToGraph t).inEdge s oldV = some p := hp
    dsimp only [oldV, lIdx] at hp'
    have hpLt : p.val < numNodes t := p.isLt
    let tgt : Fin (numNodes t - 1) :=
      if hi : p.val < lIdx then Fin.mk p.val (by omega)
      else if he : p.val = lIdx then Fin.mk 0 (by omega)
      else Fin.mk (p.val - 1) (by omega)
    refine Exists.intro s (Exists.intro tgt (And.intro ?_ ?_))
    . rw [hp']; rfl
    . intro s' u' h'
      cases hi' : (rankedTreeToGraph t).inEdge s' oldV with
      | none => dsimp only [oldV, lIdx] at hi'; rw [hi'] at h'; cases h'
      | some p' =>
        have hi'' : (rankedTreeToGraph t).inEdge s' oldV = some p' := hi'
        dsimp only [oldV, lIdx] at hi''; rw [hi''] at h'
        have heq := hr.2.1 oldV s' s p' p hi' hp
        rw [heq.2] at h'; exact And.intro heq.1 (Option.some.inj h'.symm)

/-- Concrete `5`-node charm-bracelet witness over `2` symbols (`3`-node directed cycle
`0 -> 1 -> 2 -> 0` on edge label `0`, plus a `2`-node hanging charm tree `0 -1-> 3 -0-> 4`). -/
def example7_2_witnessGraph : LabeledGraph 2 where
  numNodes := 5
  numNodes_pos := by omega
  nodeLabel := fun _ => Fin.mk 0 (by omega)
  outEdge := fun s u =>
    match s.val, u.val with
    | 0, 0 => some (Fin.mk 1 (by omega))
    | 0, 1 => some (Fin.mk 2 (by omega))
    | 0, 2 => some (Fin.mk 0 (by omega))
    | 1, 0 => some (Fin.mk 3 (by omega))
    | 0, 3 => some (Fin.mk 4 (by omega))
    | _, _ => none
  inEdge := fun s v =>
    match s.val, v.val with
    | 0, 1 => some (Fin.mk 0 (by omega))
    | 0, 2 => some (Fin.mk 1 (by omega))
    | 0, 0 => some (Fin.mk 2 (by omega))
    | 1, 3 => some (Fin.mk 0 (by omega))
    | 0, 4 => some (Fin.mk 3 (by omega))
    | _, _ => none
  out_in_iff := by
    intro s u v
    cases s with | mk sv hsv => cases u with | mk uv huv => cases v with | mk vv hvv =>
    match sv, uv, vv with
    | 0, 0, 1 | 0, 1, 2 | 0, 2, 0 | 1, 0, 3 | 0, 3, 4 => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    | 0, 0, 0 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4
    | 0, 1, 0 | 0, 1, 1 | 0, 1, 3 | 0, 1, 4
    | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 2, 4
    | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3
    | 0, 4, 0 | 0, 4, 1 | 0, 4, 2 | 0, 4, 3 | 0, 4, 4
    | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 4
    | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 1, 1, 4
    | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 2, 4
    | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3 | 1, 3, 4
    | 1, 4, 0 | 1, 4, 1 | 1, 4, 2 | 1, 4, 3 | 1, 4, 4 =>
      exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  weaklyConnected := by
    let n0 : Fin 5 := Fin.mk 0 (by omega); let n1 : Fin 5 := Fin.mk 1 (by omega)
    let n2 : Fin 5 := Fin.mk 2 (by omega); let n3 : Fin 5 := Fin.mk 3 (by omega)
    let n4 : Fin 5 := Fin.mk 4 (by omega)
    let s0 : Fin 2 := Fin.mk 0 (by omega); let s1 : Fin 2 := Fin.mk 1 (by omega)
    let outW : Fin 2 -> Fin 5 -> Option (Fin 5) := fun s u =>
      match s.val, u.val with
      | 0, 0 => some n1 | 0, 1 => some n2 | 0, 2 => some n0
      | 1, 0 => some n3 | 0, 3 => some n4 | _, _ => none
    have h01 : Exists fun s : Fin 2 => outW s n0 = some n1 \/ outW s n1 = some n0 := Exists.intro s0 (Or.inl rfl)
    have h12 : Exists fun s : Fin 2 => outW s n1 = some n2 \/ outW s n2 = some n1 := Exists.intro s0 (Or.inl rfl)
    have h03 : Exists fun s : Fin 2 => outW s n0 = some n3 \/ outW s n3 = some n0 := Exists.intro s1 (Or.inl rfl)
    have h34 : Exists fun s : Fin 2 => outW s n3 = some n4 \/ outW s n4 = some n3 := Exists.intro s0 (Or.inl rfl)
    have hfrom0 : forall v : Fin 5,
        RTC (fun x y : Fin 5 => Exists fun s : Fin 2 => outW s x = some y \/ outW s y = some x) n0 v := by
      intro v; cases v with | mk vv hvv =>
      match vv with
      | 0 => exact RTC.refl _ | 1 => exact RTC.of_rel h01 | 2 => exact RTC.step h01 (RTC.of_rel h12)
      | 3 => exact RTC.of_rel h03 | 4 => exact RTC.step h03 (RTC.of_rel h34)
    have hsym : forall {x y : Fin 5},
        RTC (fun a b : Fin 5 => Exists fun s : Fin 2 => outW s a = some b \/ outW s b = some a) x y ->
        RTC (fun a b : Fin 5 => Exists fun s : Fin 2 => outW s a = some b \/ outW s b = some a) y x := by
      intro x y hr; induction hr with
      | refl _ => exact RTC.refl _
      | step h _ ih => cases h with | intro s hs => exact RTC.trans ih (RTC.of_rel (Exists.intro s (Or.symm hs)))
    intro u v; exact RTC.trans (hsym (hfrom0 u)) (hfrom0 v)

/-- `example7_2_witnessGraph` satisfies `IsBraceletGraph`. -/
theorem example7_2_witnessGraph_isBracelet : IsBraceletGraph example7_2_witnessGraph := by
  intro v; cases v with | mk vv hvv =>
  match vv with
  | 0 =>
    refine Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 2 (by decide) : Fin 5) (And.intro rfl ?_))
    intro s' u' h'; cases s' with | mk sv hsv =>
    match sv with | 0 => exact And.intro rfl (Option.some.inj h'.symm) | 1 => cases h'
  | 1 =>
    refine Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 0 (by decide) : Fin 5) (And.intro rfl ?_))
    intro s' u' h'; cases s' with | mk sv hsv =>
    match sv with | 0 => exact And.intro rfl (Option.some.inj h'.symm) | 1 => cases h'
  | 2 =>
    refine Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 1 (by decide) : Fin 5) (And.intro rfl ?_))
    intro s' u' h'; cases s' with | mk sv hsv =>
    match sv with | 0 => exact And.intro rfl (Option.some.inj h'.symm) | 1 => cases h'
  | 3 =>
    refine Exists.intro (Fin.mk 1 (by decide)) (Exists.intro (Fin.mk 0 (by decide) : Fin 5) (And.intro rfl ?_))
    intro s' u' h'; cases s' with | mk sv hsv =>
    match sv with | 0 => cases h' | 1 => exact And.intro rfl (Option.some.inj h'.symm)
  | 4 =>
    refine Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 3 (by decide) : Fin 5) (And.intro rfl ?_))
    intro s' u' h'; cases s' with | mk sv hsv =>
    match sv with | 0 => exact And.intro rfl (Option.some.inj h'.symm) | 1 => cases h'

/-! ## Section 4: 2D Toruses / Cyclic Grids (Section 7, pp. 20-21) -/

/-- Encode torus coordinates `(r, c)` (`r < rows`, `c < cols`) into `Fin (rows * cols)`. -/
def torusCoord {rows cols : Nat} (r : Fin rows) (c : Fin cols) : Fin (rows * cols) :=
  Fin.mk (r.val * cols + c.val) (by
    have h1 : (r.val + 1) * cols <= rows * cols := Nat.mul_le_mul_right cols r.isLt
    rw [Nat.succ_mul] at h1; have := c.isLt; omega)

/-- Row coordinate of a `2D` torus node index. -/
def torusRow {rows cols : Nat} (_hc : 0 < cols) (u : Fin (rows * cols)) : Fin rows :=
  Fin.mk (u.val / cols) (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm rows cols)))

/-- Column coordinate of a `2D` torus node index. -/
def torusCol {rows cols : Nat} (hc : 0 < cols) (u : Fin (rows * cols)) : Fin cols :=
  Fin.mk (u.val % cols) (Nat.mod_lt u.val hc)

/-- `torusRow` recovers `r` from `torusCoord r c`. -/
theorem torusRow_coord {rows cols : Nat} (hc : 0 < cols) (r : Fin rows) (c : Fin cols) :
    torusRow hc (torusCoord r c) = r := by
  apply Fin.ext; dsimp only [torusRow, torusCoord]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt c.isLt, Nat.zero_add]

/-- `torusCol` recovers `c` from `torusCoord r c`. -/
theorem torusCol_coord {rows cols : Nat} (hc : 0 < cols) (r : Fin rows) (c : Fin cols) :
    torusCol hc (torusCoord r c) = c := by
  apply Fin.ext; dsimp only [torusCol, torusCoord]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]

/-- `torusCoord` reconstructs any node index from its row and column. -/
theorem torusCoord_row_col {rows cols : Nat} (hc : 0 < cols) (u : Fin (rows * cols)) :
    torusCoord (torusRow hc u) (torusCol hc u) = u := by
  apply Fin.ext; dsimp only [torusCoord, torusRow, torusCol]
  have hdiv := Nat.div_add_mod u.val cols; rw [Nat.mul_comm] at hdiv; exact hdiv

/-- Cyclic increment `(x + 1) % m` and decrement `(x + m - 1) % m` are exact inverses. -/
theorem mod_succ_iff_pred {m a b : Nat} (ha : a < m) (hb : b < m) :
    (a + 1) % m = b <-> (b + m - 1) % m = a := by
  constructor
  . intro h
    cases Nat.lt_or_ge (a + 1) m with
    | inl hlt =>
      rw [Nat.mod_eq_of_lt hlt] at h; subst h
      have h1 : a + 1 + m - 1 = a + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    | inr hge =>
      have ham : a + 1 = m := by omega
      rw [ham, Nat.mod_self] at h; subst h
      have h1 : 0 + m - 1 = a := by omega
      rw [h1, Nat.mod_eq_of_lt ha]
  . intro h
    cases b with
    | zero =>
      have h1 : 0 + m - 1 = m - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)] at h
      have ham : a + 1 = m := by omega
      rw [ham, Nat.mod_self]
    | succ b' =>
      have h1 : b' + 1 + m - 1 = b' + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      subst h; exact Nat.mod_eq_of_lt hb

/-- Construct a `rows x cols` 2D torus graph over `numSyms >= 2` (edge `0` = East, `1` = South;
Section 7, pp. 20-21). -/
def torus2DGraph (numSyms : Nat) (h2 : 2 <= numSyms) (rows cols : Nat)
    (hr : 0 < rows) (hc : 0 < cols) (lab : Fin (rows * cols) -> Fin numSyms) :
    LabeledGraph numSyms where
  numNodes := rows * cols
  numNodes_pos := Nat.mul_pos hr hc
  nodeLabel := lab
  outEdge := fun s u =>
    if s.val = 0 then
      some (torusCoord (torusRow hc u) (Fin.mk (((torusCol hc u).val + 1) % cols) (Nat.mod_lt _ hc)))
    else if s.val = 1 then
      some (torusCoord (Fin.mk (((torusRow hc u).val + 1) % rows) (Nat.mod_lt _ hr)) (torusCol hc u))
    else none
  inEdge := fun s v =>
    if s.val = 0 then
      some (torusCoord (torusRow hc v) (Fin.mk (((torusCol hc v).val + cols - 1) % cols) (Nat.mod_lt _ hc)))
    else if s.val = 1 then
      some (torusCoord (Fin.mk (((torusRow hc v).val + rows - 1) % rows) (Nat.mod_lt _ hr)) (torusCol hc v))
    else none
  out_in_iff := by
    intro s u v
    by_cases h0 : s.val = 0
    . simp only [h0, ite_true, Option.some.injEq]
      constructor
      . intro h
        have hrEq : torusRow hc v = torusRow hc u := by rw [<- h, torusRow_coord]
        have hcEq : (torusCol hc v).val = ((torusCol hc u).val + 1) % cols := by rw [<- h, torusCol_coord]
        have hpred := (mod_succ_iff_pred (torusCol hc u).isLt (torusCol hc v).isLt).mp hcEq.symm
        have hcFin : Fin.mk (((torusCol hc v).val + cols - 1) % cols) (Nat.mod_lt _ hc) = torusCol hc u :=
          Fin.ext hpred
        rw [hrEq, hcFin]; exact torusCoord_row_col hc u
      . intro h
        have hrEq : torusRow hc u = torusRow hc v := by rw [<- h, torusRow_coord]
        have hcEq : (torusCol hc u).val = ((torusCol hc v).val + cols - 1) % cols := by rw [<- h, torusCol_coord]
        have hsucc := (mod_succ_iff_pred (torusCol hc u).isLt (torusCol hc v).isLt).mpr hcEq.symm
        have hcFin : Fin.mk (((torusCol hc u).val + 1) % cols) (Nat.mod_lt _ hc) = torusCol hc v :=
          Fin.ext hsucc
        rw [hrEq, hcFin]; exact torusCoord_row_col hc v
    . by_cases h1 : s.val = 1
      . simp only [h0, ite_false]
        simp only [h1, ite_true, Option.some.injEq]
        constructor
        . intro h
          have hcEq : torusCol hc v = torusCol hc u := by rw [<- h, torusCol_coord]
          have hrEq : (torusRow hc v).val = ((torusRow hc u).val + 1) % rows := by rw [<- h, torusRow_coord]
          have hpred := (mod_succ_iff_pred (torusRow hc u).isLt (torusRow hc v).isLt).mp hrEq.symm
          have hrFin : Fin.mk (((torusRow hc v).val + rows - 1) % rows) (Nat.mod_lt _ hr) = torusRow hc u :=
            Fin.ext hpred
          rw [hcEq, hrFin]; exact torusCoord_row_col hc u
        . intro h
          have hcEq : torusCol hc u = torusCol hc v := by rw [<- h, torusCol_coord]
          have hrEq : (torusRow hc u).val = ((torusRow hc v).val + rows - 1) % rows := by rw [<- h, torusRow_coord]
          have hsucc := (mod_succ_iff_pred (torusRow hc u).isLt (torusRow hc v).isLt).mpr hrEq.symm
          have hrFin : Fin.mk (((torusRow hc u).val + 1) % rows) (Nat.mod_lt _ hr) = torusRow hc v :=
            Fin.ext hsucc
          rw [hcEq, hrFin]; exact torusCoord_row_col hc v
      . simp only [h0, h1, ite_false]
        exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  weaklyConnected := by
    let symE : Fin numSyms := Fin.mk 0 (by omega)
    let symS : Fin numSyms := Fin.mk 1 (by omega)
    let orig : Fin (rows * cols) := torusCoord (Fin.mk 0 hr) (Fin.mk 0 hc)
    let outF : Fin numSyms -> Fin (rows * cols) -> Option (Fin (rows * cols)) := fun s u =>
      if s.val = 0 then
        some (torusCoord (torusRow hc u) (Fin.mk (((torusCol hc u).val + 1) % cols) (Nat.mod_lt _ hc)))
      else if s.val = 1 then
        some (torusCoord (Fin.mk (((torusRow hc u).val + 1) % rows) (Nat.mod_lt _ hr)) (torusCol hc u))
      else none
    have hstepS : forall (r : Nat) (hrlt : r + 1 < rows),
        outF symS (torusCoord (Fin.mk r (by omega)) (Fin.mk 0 hc)) =
          some (torusCoord (Fin.mk (r + 1) hrlt) (Fin.mk 0 hc)) := by
      intro r hrlt; dsimp only [outF, symS]
      have h0 : Not ((1 : Nat) = 0) := by omega
      simp only [h0, ite_false, ite_true, torusRow_coord, torusCol_coord]
      congr 1; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hrlt
    have hstepE : forall (r : Fin rows) (c : Nat) (hclt : c + 1 < cols),
        outF symE (torusCoord r (Fin.mk c (by omega))) = some (torusCoord r (Fin.mk (c + 1) hclt)) := by
      intro r c hclt; dsimp only [outF, symE]
      simp only [ite_true, torusRow_coord, torusCol_coord]
      congr 1; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hclt
    have hdown : forall (r : Nat) (hrlt : r < rows),
        RTC (fun x y => Exists fun s : Fin numSyms => outF s x = some y \/ outF s y = some x)
          orig (torusCoord (Fin.mk r hrlt) (Fin.mk 0 hc)) := by
      intro r; induction r with
      | zero => intro _; exact RTC.refl _
      | succ r' ih =>
        intro hrlt
        exact RTC.trans (ih (by omega)) (RTC.of_rel (Exists.intro symS (Or.inl (hstepS r' hrlt))))
    have hright : forall (r : Fin rows) (c : Nat) (hclt : c < cols),
        RTC (fun x y => Exists fun s : Fin numSyms => outF s x = some y \/ outF s y = some x)
          (torusCoord r (Fin.mk 0 hc)) (torusCoord r (Fin.mk c hclt)) := by
      intro r c; induction c with
      | zero => intro _; exact RTC.refl _
      | succ c' ih =>
        intro hclt
        exact RTC.trans (ih (by omega)) (RTC.of_rel (Exists.intro symE (Or.inl (hstepE r c' hclt))))
    have hfromOrig : forall w : Fin (rows * cols),
        RTC (fun x y => Exists fun s : Fin numSyms => outF s x = some y \/ outF s y = some x) orig w := by
      intro w; rw [<- torusCoord_row_col hc w]
      exact RTC.trans (hdown (torusRow hc w).val (torusRow hc w).isLt)
        (hright (torusRow hc w) (torusCol hc w).val (torusCol hc w).isLt)
    have hsym : forall {x y : Fin (rows * cols)},
        RTC (fun a b => Exists fun s : Fin numSyms => outF s a = some b \/ outF s b = some a) x y ->
        RTC (fun a b => Exists fun s : Fin numSyms => outF s a = some b \/ outF s b = some a) y x := by
      intro x y hr'; induction hr' with
      | refl _ => exact RTC.refl _
      | step h _ ih => cases h with | intro s hs => exact RTC.trans ih (RTC.of_rel (Exists.intro s (Or.symm hs)))
    intro u v; exact RTC.trans (hsym (hfromOrig u)) (hfromOrig v)

/-- Family of all 2D toruses (cyclic grids) over `numSyms >= 2` (Section 7, pp. 20-21). -/
def IsTorus2DGraph (numSyms : Nat) (h2 : 2 <= numSyms) : GraphFamily numSyms :=
  fun g => Exists fun rows : Nat => Exists fun cols : Nat =>
    Exists fun hr : 0 < rows => Exists fun hc : 0 < cols =>
      Exists fun lab : Fin (rows * cols) -> Fin numSyms =>
        g = torus2DGraph numSyms h2 rows cols hr hc lab

/-- `IsTorus2DGraph` is node-label-insensitive (Section 7, p. 23). -/
theorem torus2D_nodeLabelInsensitive (numSyms : Nat) (h2 : 2 <= numSyms) :
    NodeLabelInsensitive (IsTorus2DGraph numSyms h2) := by
  intro g f hg
  cases hg with | intro rows h1 => cases h1 with | intro cols h2' =>
  cases h2' with | intro hr h3 => cases h3 with | intro hc h4 => cases h4 with | intro lab hEq =>
  subst hEq
  exact Exists.intro rows (Exists.intro cols (Exists.intro hr (Exists.intro hc (Exists.intro f rfl))))

/-- Per-state instruction table for the `2`-pebble `1`-head deterministic 2D torus guide
(Section 7, pp. 20-21). -/
def torus2DInstrsAt (numSyms : Nat) (h2 : 2 <= numSyms) (q : Fin 9) :
    List (GPebInstr numSyms 1 9 2) :=
  let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
  let p0 : Fin 2 := Fin.mk 0 (by decide)
  let p1 : Fin 2 := Fin.mk 1 (by decide)
  let symE : Fin numSyms := Fin.mk 0 (by omega)
  let symS : Fin numSyms := Fin.mk 1 (by omega)
  match q.val with
  | 0 => [GPebInstr.mk q (.op (.drop h0 p0)) (Fin.mk 1 (by decide))]
  | 1 => [GPebInstr.mk q (.op (.drop h0 p1)) (Fin.mk 2 (by decide))]
  | 2 => [GPebInstr.mk q (.op (.outmove h0 symE)) (Fin.mk 3 (by decide))]
  | 3 => [GPebInstr.mk q (.posTest (.peb h0 p1)) (Fin.mk 4 (by decide)),
          GPebInstr.mk q (.negTest (.peb h0 p1)) (Fin.mk 2 (by decide))]
  | 4 => [GPebInstr.mk q (.op (.retrieve p1)) (Fin.mk 5 (by decide))]
  | 5 => [GPebInstr.mk q (.op (.outmove h0 symS)) (Fin.mk 6 (by decide))]
  | 6 => [GPebInstr.mk q (.posTest (.peb h0 p0)) (Fin.mk 7 (by decide)),
          GPebInstr.mk q (.negTest (.peb h0 p0)) (Fin.mk 1 (by decide))]
  | 7 => [GPebInstr.mk q (.op (.retrieve p0)) (Fin.mk 8 (by decide))]
  | _ => []

/-- The `2`-pebble `1`-head `NoJumps` deterministic row-by-row guide for 2D toruses. -/
def torus2DGuide (numSyms : Nat) (h2 : 2 <= numSyms) : GNPWA numSyms 1 :=
  mkSrcGNPWA 9 2 (Fin.mk 0 (by decide)) (fun q => decide (q.val = 8)) (torus2DInstrsAt numSyms h2)

/-- Source-consistency of `torus2DInstrsAt`. -/
theorem torus2DInstrsAt_src (numSyms : Nat) (h2 : 2 <= numSyms) (q : Fin 9)
    (ins : GPebInstr numSyms 1 9 2) (hm : Membership.mem (torus2DInstrsAt numSyms h2 q) ins) :
    ins.src = q := by
  unfold torus2DInstrsAt at hm; dsimp only at hm
  cases q with | mk qv hqv =>
  match qv with
  | 0 | 1 | 2 | 4 | 5 | 7 => rw [List.mem_singleton.mp hm]
  | 3 | 6 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm with | inl e => rw [e] | inr e => rw [e]
  | 8 => cases hm

/-- `torus2DGuide` is deterministic. -/
theorem torus2DGuide_isDet (numSyms : Nat) (h2 : 2 <= numSyms) : (torus2DGuide numSyms h2).IsDet := by
  apply mkSrcGNPWA_isDet (torus2DInstrsAt_src numSyms h2)
  intro q i1 i2 hm1 hm2 hne
  unfold torus2DInstrsAt at hm1 hm2; dsimp only at hm1 hm2
  cases q with | mk qv hqv =>
  match qv with
  | 0 | 1 | 2 | 4 | 5 | 7 => exact localDet_singleton _ i1 i2 hm1 hm2 hne
  | 3 | 6 => exact localDet_testPair _ _ _ _ i1 i2 hm1 hm2 hne
  | 8 => cases hm1

/-- `torus2DGuide` uses no head-jump instructions. -/
theorem torus2DGuide_noJumps (numSyms : Nat) (h2 : 2 <= numSyms) :
    (torus2DGuide numSyms h2).NoJumps := by
  apply mkSrcGNPWA_noJumps
  intro q ins hm
  unfold torus2DInstrsAt at hm; dsimp only at hm
  cases q with | mk qv hqv =>
  match qv with
  | 0 | 1 | 2 | 4 | 5 | 7 => rw [List.mem_singleton.mp hm]; trivial
  | 3 | 6 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm with | inl e => rw [e]; trivial | inr e => rw [e]; trivial
  | 8 => cases hm

/-- Modular cyclic offset lemma: `(a + d) % m = a` for `0 < d <= m` iff `d = m`. -/
theorem mod_add_eq_self_iff {m a d : Nat} (ha : a < m) (hd1 : 0 < d) (hdm : d <= m) :
    (a + d) % m = a <-> d = m := by
  constructor
  . intro h
    cases Nat.eq_or_lt_of_le hdm with
    | inl heq => exact heq
    | inr hlt =>
      exfalso
      cases Nat.lt_or_ge (a + d) m with
      | inl hs => rw [Nat.mod_eq_of_lt hs] at h; omega
      | inr hge =>
        have hsub : a + d - m < m := by omega
        have hmod : (a + d) % m = a + d - m := by
          have heq2 : a + d = (a + d - m) + m := by omega
          have hstep : (a + d) % m = ((a + d - m) + m) % m := congrArg (fun z => z % m) heq2
          rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        rw [hmod] at h; omega
  . intro h; subst h; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Modular cyclic reachability: for any `a, b < m`, there exists `d < m` with `(a + d) % m = b`. -/
theorem mod_exists_offset {m a b : Nat} (ha : a < m) (hb : b < m) :
    Exists fun d : Nat => d < m /\ (a + d) % m = b := by
  cases Nat.lt_or_ge b a with
  | inr hle =>
    refine Exists.intro (b - a) (And.intro (by omega) ?_)
    have hs : a + (b - a) = b := by omega
    rw [hs, Nat.mod_eq_of_lt hb]
  | inl hgt =>
    refine Exists.intro (m + b - a) (And.intro (by omega) ?_)
    have hs : a + (m + b - a) = b + m := by omega
    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- The family of all 2D toruses over `numSyms >= 2` is searchable by the `2`-pebble `1`-head
`NoJumps` deterministic guide `torus2DGuide` (Section 7, pp. 20-21). -/
theorem torus2D_searchable (numSyms : Nat) (h2 : 2 <= numSyms) :
    Searchable (IsTorus2DGraph numSyms h2) := by
  refine Exists.intro (torus2DGuide numSyms h2)
    (And.intro (torus2DGuide_noJumps numSyms h2) (And.intro (torus2DGuide_isDet numSyms h2) ?_))
  intro g hg u0
  cases hg with | intro rows h1 => cases h1 with | intro cols h2' =>
  cases h2' with | intro hr h3 => cases h3 with | intro hc h4 => cases h4 with | intro lab hEq =>
  subst hEq
  let gt := torus2DGraph numSyms h2 rows cols hr hc lab
  let h0 : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
  let p0 : Fin 2 := Fin.mk 0 (by decide)
  let p1 : Fin 2 := Fin.mk 1 (by decide)
  let q1 : Fin 9 := Fin.mk 1 (by decide); let q2 : Fin 9 := Fin.mk 2 (by decide)
  let q3 : Fin 9 := Fin.mk 3 (by decide); let q4 : Fin 9 := Fin.mk 4 (by decide)
  let q5 : Fin 9 := Fin.mk 5 (by decide); let q6 : Fin 9 := Fin.mk 6 (by decide)
  let q7 : Fin 9 := Fin.mk 7 (by decide); let q8 : Fin 9 := Fin.mk 8 (by decide)
  let r0 : Fin rows := torusRow hc u0
  let c0 : Fin cols := torusCol hc u0
  have hu0Eq : torusCoord r0 c0 = u0 := torusCoord_row_col hc u0
  let shiftR : Nat -> Fin rows := fun i => Fin.mk ((r0.val + i) % rows) (Nat.mod_lt _ hr)
  let shiftC : Nat -> Fin cols := fun j => Fin.mk ((c0.val + j) % cols) (Nat.mod_lt _ hc)
  have hshiftC0 : shiftC 0 = c0 := Fin.ext (by dsimp only [shiftC]; rw [Nat.add_zero, Nat.mod_eq_of_lt c0.isLt])
  have hshiftR0 : shiftR 0 = r0 := Fin.ext (by dsimp only [shiftR]; rw [Nat.add_zero, Nat.mod_eq_of_lt r0.isLt])
  have hshiftC_cols : shiftC cols = c0 :=
    Fin.ext (by dsimp only [shiftC]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt c0.isLt])
  have hshiftR_rows : shiftR rows = r0 :=
    Fin.ext (by dsimp only [shiftR]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt])
  have houtE : forall (r : Fin rows) (j : Nat),
      gt.outEdge (Fin.mk 0 (by omega)) (torusCoord r (shiftC j)) = some (torusCoord r (shiftC (j + 1))) := by
    intro r j; dsimp only [gt, torus2DGraph, shiftC]
    simp only [ite_true, torusRow_coord, torusCol_coord]
    congr 1; congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod, Nat.add_assoc]
  have houtS : forall (i : Nat) (c : Fin cols),
      gt.outEdge (Fin.mk 1 (by omega)) (torusCoord (shiftR i) c) = some (torusCoord (shiftR (i + 1)) c) := by
    intro i c; dsimp only [gt, torus2DGraph, shiftR]
    have hne : Not ((1 : Nat) = 0) := by omega
    simp only [hne, ite_false, ite_true, torusRow_coord, torusCol_coord]
    congr 1; congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod, Nat.add_assoc]
  let alpha0 : GPebStack gt 2 := [Prod.mk p0 u0]
  have hdrop0 : GStep (torus2DGuide numSyms h2) gt (gInitConfig (torus2DGuide numSyms h2) gt u0)
      (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR 0) c0)) alpha0) := by
    rw [hshiftR0, hu0Eq]
    apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
    . exact List.Mem.head _
    . exact And.intro rfl (And.intro rfl (And.intro List.not_mem_nil (And.intro rfl rfl)))
  have hrowSweep : forall (i : Nat),
      GReach (torus2DGuide numSyms h2) gt
        (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR i) c0)) alpha0)
        (GConfig.mk q6 (constTuple 1 (torusCoord (shiftR (i + 1)) c0)) alpha0) /\
      (forall j : Nat, j < cols ->
        Exists fun cfg : GConfig (torus2DGuide numSyms h2) gt =>
          GReach (torus2DGuide numSyms h2) gt
            (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR i) c0)) alpha0) cfg /\
          cfg.heads h0 = torusCoord (shiftR i) (shiftC j)) := by
    intro i
    let r := shiftR i; let rowStart := torusCoord r c0
    let alpha1 : GPebStack gt 2 := Prod.mk p1 rowStart :: alpha0
    have hp1not : Not (Membership.mem (alpha0.map Prod.fst) p1) := by
      intro hm; simp only [alpha0, List.map_cons, List.map_nil, List.mem_singleton] at hm
      have := congrArg Fin.val hm; dsimp only [p0, p1] at this; omega
    have hdrop1 : GStep (torus2DGuide numSyms h2) gt
        (GConfig.mk q1 (constTuple 1 rowStart) alpha0)
        (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC 0))) alpha1) := by
      rw [hshiftC0]
      apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
      . exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro hp1not (And.intro rfl rfl)))
    have heastWalk : forall j : Nat, j < cols ->
        GReach (torus2DGuide numSyms h2) gt
          (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC 0))) alpha1)
          (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC j))) alpha1) := by
      intro j; induction j with
      | zero => intro _; exact RTC.refl _
      | succ j' ih =>
        intro hjlt
        have hprev := ih (by omega)
        have hmv : GStep (torus2DGuide numSyms h2) gt
            (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC j'))) alpha1)
            (GConfig.mk q3 (constTuple 1 (torusCoord r (shiftC (j' + 1)))) alpha1) := by
          apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
          . exact List.Mem.head _
          . refine And.intro rfl (And.intro rfl (And.intro (houtE r j') (And.intro (fun h hne => ?_) rfl)))
            exact absurd (fin1_eq_zero h) hne
        have hnotP1 : Not (Membership.mem alpha1 (Prod.mk p1 (torusCoord r (shiftC (j' + 1))))) := by
          intro hm
          cases List.mem_cons.mp hm with
          | inl he =>
            have hcoord : torusCoord r (shiftC (j' + 1)) = rowStart := (Prod.mk.inj he).2
            have hcEq : shiftC (j' + 1) = c0 := by
              have := congrArg (torusCol hc) hcoord; rw [torusCol_coord, torusCol_coord] at this; exact this
            have heqc := (mod_add_eq_self_iff c0.isLt (Nat.zero_lt_succ j')
              (Nat.le_of_lt hjlt)).mp (congrArg Fin.val hcEq)
            omega
          | inr ht =>
            have he := List.mem_singleton.mp ht
            have := congrArg Fin.val (Prod.mk.inj he).1; dsimp only [p0, p1] at this; omega
        have hback : GStep (torus2DGuide numSyms h2) gt
            (GConfig.mk q3 (constTuple 1 (torusCoord r (shiftC (j' + 1)))) alpha1)
            (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC (j' + 1)))) alpha1) := by
          apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
          . exact List.Mem.tail _ (List.Mem.head _)
          . exact And.intro rfl (And.intro rfl (And.intro hnotP1 (And.intro rfl rfl)))
        exact RTC.trans hprev (RTC.step hmv (RTC.of_rel hback))
    have hlast := heastWalk (cols - 1) (by omega)
    have hstepClose : GStep (torus2DGuide numSyms h2) gt
        (GConfig.mk q2 (constTuple 1 (torusCoord r (shiftC (cols - 1)))) alpha1)
        (GConfig.mk q3 (constTuple 1 rowStart) alpha1) := by
      have hcolsEq : cols - 1 + 1 = cols := by omega
      have houtC := houtE r (cols - 1); rw [hcolsEq, hshiftC_cols] at houtC
      apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
      . exact List.Mem.head _
      . refine And.intro rfl (And.intro rfl (And.intro houtC (And.intro (fun h hne => ?_) rfl)))
        exact absurd (fin1_eq_zero h) hne
    have hhitP1 : GStep (torus2DGuide numSyms h2) gt
        (GConfig.mk q3 (constTuple 1 rowStart) alpha1) (GConfig.mk q4 (constTuple 1 rowStart) alpha1) := by
      apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
      . exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro (List.Mem.head _) (And.intro rfl rfl)))
    have hpop1 : GStep (torus2DGuide numSyms h2) gt
        (GConfig.mk q4 (constTuple 1 rowStart) alpha1) (GConfig.mk q5 (constTuple 1 rowStart) alpha0) := by
      apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
      . exact List.Mem.head _
      . exact And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro rowStart rfl)))
    have hsouth : GStep (torus2DGuide numSyms h2) gt
        (GConfig.mk q5 (constTuple 1 rowStart) alpha0)
        (GConfig.mk q6 (constTuple 1 (torusCoord (shiftR (i + 1)) c0)) alpha0) := by
      apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
      . exact List.Mem.head _
      . refine And.intro rfl (And.intro rfl (And.intro (houtS i c0) (And.intro (fun h hne => ?_) rfl)))
        exact absurd (fin1_eq_zero h) hne
    refine And.intro (RTC.step hdrop1 (RTC.trans hlast
      (RTC.step hstepClose (RTC.step hhitP1 (RTC.step hpop1 (RTC.of_rel hsouth)))))) ?_
    intro j hj; exact Exists.intro _ (And.intro (RTC.step hdrop1 (heastWalk j hj)) rfl)
  have hrowLoop : forall i : Nat, i < rows ->
      GReach (torus2DGuide numSyms h2) gt
        (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR 0) c0)) alpha0)
        (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR i) c0)) alpha0) := by
    intro i; induction i with
    | zero => intro _; exact RTC.refl _
    | succ i' ih =>
      intro hilt
      have hprev := ih (by omega); have hsw := (hrowSweep i').1
      have hnotP0 : Not (Membership.mem alpha0 (Prod.mk p0 (torusCoord (shiftR (i' + 1)) c0))) := by
        intro hm
        have hcoord : torusCoord (shiftR (i' + 1)) c0 = u0 := (Prod.mk.inj (List.mem_singleton.mp hm)).2
        have hrEq : shiftR (i' + 1) = r0 := by
          have := congrArg (torusRow hc) hcoord; rw [torusRow_coord] at this; exact this
        have heqr := (mod_add_eq_self_iff r0.isLt (Nat.zero_lt_succ i') (Nat.le_of_lt hilt)).mp (congrArg Fin.val hrEq)
        omega
      have hnextRow : GStep (torus2DGuide numSyms h2) gt
          (GConfig.mk q6 (constTuple 1 (torusCoord (shiftR (i' + 1)) c0)) alpha0)
          (GConfig.mk q1 (constTuple 1 (torusCoord (shiftR (i' + 1)) c0)) alpha0) := by
        apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
        . exact List.Mem.tail _ (List.Mem.head _)
        . exact And.intro rfl (And.intro rfl (And.intro hnotP0 (And.intro rfl rfl)))
      exact RTC.trans hprev (RTC.trans hsw (RTC.of_rel hnextRow))
  have hlastRow := hrowLoop (rows - 1) (by omega)
  have hfinalSweep := (hrowSweep (rows - 1)).1
  have hrowsEq : rows - 1 + 1 = rows := by omega
  rw [hrowsEq, hshiftR_rows, hu0Eq] at hfinalSweep
  have hhitP0 : GStep (torus2DGuide numSyms h2) gt
      (GConfig.mk q6 (constTuple 1 u0) alpha0) (GConfig.mk q7 (constTuple 1 u0) alpha0) := by
    apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
    . exact List.Mem.head _
    . exact And.intro rfl (And.intro rfl (And.intro (List.Mem.head _) (And.intro rfl rfl)))
  have hpop0 : GStep (torus2DGuide numSyms h2) gt
      (GConfig.mk q7 (constTuple 1 u0) alpha0) (GConfig.mk q8 (constTuple 1 u0) []) := by
    apply mkSrcGNPWA_step1 (torus2DInstrsAt_src numSyms h2)
    . exact List.Mem.head _
    . exact And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro u0 rfl)))
  constructor
  . refine Exists.intro (GConfig.mk q8 (constTuple 1 u0) [])
      (And.intro (RTC.step hdrop0 (RTC.trans hlastRow (RTC.trans hfinalSweep
        (RTC.step hhitP0 (RTC.of_rel hpop0))))) ?_)
    exact mkSrcGNPWA_halting_of_nil (torus2DInstrsAt_src numSyms h2) rfl
  . intro w
    cases mod_exists_offset r0.isLt (torusRow hc w).isLt with | intro di hdi =>
    cases mod_exists_offset c0.isLt (torusCol hc w).isLt with | intro dj hdj =>
    have hwEq : torusCoord (shiftR di) (shiftC dj) = w := by
      have hrE : shiftR di = torusRow hc w := Fin.ext hdi.2
      have hcE : shiftC dj = torusCol hc w := Fin.ext hdj.2
      rw [hrE, hcE]; exact torusCoord_row_col hc w
    cases (hrowSweep di).2 dj hdj.1 with | intro cfg hcfg =>
    refine Exists.intro cfg (And.intro (RTC.step hdrop0 (RTC.trans (hrowLoop di hdi.1) hcfg.1)) ?_)
    exact Exists.intro h0 (hcfg.2.trans hwEq)

/-- Concrete `3 x 3` 2D torus witness over `2` symbols. -/
def torus3x3Witness : LabeledGraph 2 :=
  torus2DGraph 2 (Nat.le_refl 2) 3 3 (by omega) (by omega) (fun _ => Fin.mk 0 (by omega))

/-- `torus3x3Witness` belongs to `IsTorus2DGraph 2`. -/
theorem torus3x3Witness_isTorus2D : IsTorus2DGraph 2 (Nat.le_refl 2) torus3x3Witness :=
  Exists.intro 3 (Exists.intro 3 (Exists.intro (by omega) (Exists.intro (by omega)
    (Exists.intro (fun _ => Fin.mk 0 (by omega)) rfl))))

end PNP.EngelfrietH07SearchableFamiliesCore
