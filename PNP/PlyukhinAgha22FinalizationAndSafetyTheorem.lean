/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PlyukhinAgha22ChainConstructionCore

/-!
# DRL Finalization, Safety, Liveness, and Maximal Subset Algorithms (Plyukhin and Agha 2022)

Formalizes Sections 6 and 7 of:
- Dan Plyukhin and Gul Agha, *"A Scalable Algorithm for Decentralized Actor Termination Detection"*,
  *Logical Methods in Computer Science (LMCS)*, Vol. 18, Issue 1, Art. 39, pp. 39:1-39:35, 2022
  (`doi:10.46298/lmcs-18(1:39)2022`, `arXiv:2104.05128v4`).

## Main Contents

1. **Snapshot Maps, Bounded Reachability, and Finalization Predicates (`Section 1`):**
   - `SnapshotMap`, `SnapSub`, `AgreeOnIntersect`, `snapUnion`, `restrictSnapshot`.
   - Generic bounded-BFS reachability `reachClosure` proved sound and complete via
     `nodup_length_le_of_subset`.
   - `SnapChain` (`Definition 6.4`), `SnapRelevant` (`Definition 6.5`), `Finalized`
     (`Definition 6.6`), `StronglyFinalized` (`Definition 6.13`), and decidable Boolean checkers.
2. **Consistent Snapshots, Safety, Liveness, and Strong Finalization (`Section 2`):**
   - Repaired `Lemma 6.2` (`ConsistentModCompactionAt` after idle post-final-action runs and exact
     `ConsistentAt` without post-snapshot compaction), `Lemma 6.3`, and `Theorem 6.7`.
   - Repaired `Theorem 6.8` verified across all `14` DRL transition rules (`Lemmas 6.9-6.10`),
     yielding `Corollary 6.11` (Safety), `Theorem 6.12` (Liveness), and `Theorem 6.14`.
3. **Maximal Finalized Subsets and Stale-Snapshot Heuristic (`Section 3`):**
   - `Lemma 7.1`, `DependsOn` (`Definition 7.2`), `Lemmas 7.3-7.6`, executable `alg1` and
     `Theorem 7.7`.
   - `PotDependsOn` (`Definition 7.8`), executable `alg2`, and `Lemma 7.9`.
-/

set_option autoImplicit false

namespace PNP.PlyukhinAgha22

open PNP.GayMP24CAMPBroadcastCore
open PNP.Waldburger23SharedMemoryCore

/-! ## Section 1: Snapshot Maps, Bounded Reachability, and Finalization Predicates -/

section SnapshotBasics

/-- Remove duplicate elements from a list while preserving membership. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs =>
    let ys := dedupList xs
    if ys.contains x then ys else x :: ys

/-- Membership characterization for `dedupList`. -/
theorem mem_dedupList_iff {alpha : Type} [DecidableEq alpha] {l : List alpha} {a : alpha} :
    LMem a (dedupList l) <-> LMem a l := by
  induction l generalizing a with
  | nil => simp [dedupList, LMem]
  | cons x xs ih =>
    dsimp only [dedupList]
    by_cases hmem : (dedupList xs).contains x = true
    . simp only [hmem, ite_true]; rw [ih]
      have hx : LMem x xs := (ih (a := x)).1 (List.contains_iff_mem.1 hmem)
      exact Iff.intro (fun ha => List.Mem.tail _ ha)
        (fun ha => match ha with | List.Mem.head _ => hx | List.Mem.tail _ ht => ht)
    . have hfalse : (dedupList xs).contains x = false := Bool.eq_false_iff.2 hmem
      simp only [hfalse, Bool.false_eq_true, ite_false, LMem, List.mem_cons]
      exact Iff.intro (Or.imp id ih.1) (Or.imp id ih.2)

/-- `dedupList l` always has no duplicates. -/
theorem nodup_dedupList {alpha : Type} [DecidableEq alpha] (l : List alpha) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    dsimp only [dedupList]
    by_cases hmem : (dedupList xs).contains x = true
    . simp only [hmem, ite_true]; exact ih
    . have hfalse : (dedupList xs).contains x = false := Bool.eq_false_iff.2 hmem
      simp only [hfalse, Bool.false_eq_true, ite_false, List.nodup_cons]
      exact And.intro (fun h => hmem (List.contains_iff_mem.2 h)) ih

/-- Filtering a duplicate-free list preserves `List.Nodup`. -/
theorem nodup_filter_list {alpha : Type} (p : alpha -> Bool) {l : List alpha} (hn : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hn; rw [List.filter_cons]
    cases hp : p x
    . exact ih hn.2
    . simp only [ite_true, List.nodup_cons]; exact And.intro (fun h => hn.1 (List.mem_filter.1 h).1) (ih hn.2)

/-- Concatenating two disjoint duplicate-free lists yields a duplicate-free list. -/
theorem nodup_append_disjoint {alpha : Type} {l1 l2 : List alpha}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdis : forall x, LMem x l1 -> Not (LMem x l2)) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    rw [List.nodup_cons] at h1; rw [List.cons_append, List.nodup_cons]
    refine And.intro (fun h => ?_) (ih h1.2 (fun y hy => hdis y (List.Mem.tail _ hy)))
    cases List.mem_append.1 h with
    | inl hxs => exact h1.1 hxs
    | inr hl2 => exact hdis x (List.Mem.head _) hl2

/-- Finite snapshot map assigning at most one `KnowledgeSet` to each actor in `dom`. -/
structure SnapshotMap where
  -- Duplicate-free list of actor identifiers having a snapshot in this map.
  dom : List ActorId
  -- Partial lookup returning the snapshot knowledge set for an actor.
  get : ActorId -> Option KnowledgeSet
  -- Domain list has no duplicate actor identifiers.
  dom_nodup : dom.Nodup
  -- Domain membership matches `Option.isSome` of `get`.
  mem_dom_iff : forall A, LMem A dom <-> (get A).isSome = true

/-- Lookup `some` implies domain membership in a `SnapshotMap`. -/
theorem SnapshotMap.get_some_mem {Q : SnapshotMap} {A : ActorId} {Phi : KnowledgeSet}
    (h : Q.get A = some Phi) : LMem A Q.dom :=
  (Q.mem_dom_iff A).2 (by rw [h]; rfl)

/-- Domain membership in a `SnapshotMap` yields an explicit snapshot `KnowledgeSet`. -/
theorem SnapshotMap.mem_dom_exists {Q : SnapshotMap} {A : ActorId}
    (h : LMem A Q.dom) : Exists fun Phi => Q.get A = some Phi := by
  have hs := (Q.mem_dom_iff A).1 h
  cases hg : Q.get A with
  | none => rw [hg] at hs; cases hs
  | some Phi => exact Exists.intro Phi rfl

/-- Subset relation `Q1 <= Q2` on `SnapshotMap`s: every binding in `Q1` agrees in `Q2`. -/
def SnapSub (Q1 Q2 : SnapshotMap) : Prop :=
  forall A Phi, Q1.get A = some Phi -> Q2.get A = some Phi

/-- `SnapSub Q1 Q2` implies domain inclusion `Q1.dom <= Q2.dom`. -/
theorem snapSub_dom {Q1 Q2 : SnapshotMap} (hsub : SnapSub Q1 Q2) {A : ActorId}
    (hA : LMem A Q1.dom) : LMem A Q2.dom := by
  cases SnapshotMap.mem_dom_exists hA with | intro Phi hPhi =>
  exact SnapshotMap.get_some_mem (hsub A Phi hPhi)

/-- Two snapshot maps agree on their intersection `dom(Q1) cap dom(Q2)`. -/
def AgreeOnIntersect (Q1 Q2 : SnapshotMap) : Prop :=
  forall A Phi1 Phi2, Q1.get A = some Phi1 -> Q2.get A = some Phi2 -> Phi1 = Phi2

/-- Left-biased union `Q1 U Q2` of two snapshot maps. -/
def snapUnion (Q1 Q2 : SnapshotMap) : SnapshotMap where
  dom := Q1.dom ++ Q2.dom.filter (fun A => !Q1.dom.contains A)
  get := fun A => match Q1.get A with | some Phi => some Phi | none => Q2.get A
  dom_nodup := by
    refine nodup_append_disjoint Q1.dom_nodup (nodup_filter_list _ Q2.dom_nodup) ?_
    intro A hA1 hA2
    have hf := (List.mem_filter.1 hA2).2
    simp only [Bool.not_eq_true'] at hf
    exact absurd (List.contains_iff_mem.2 hA1) (by rw [hf]; decide)
  mem_dom_iff := fun A => by
    simp only [LMem, List.mem_append, List.mem_filter, Bool.not_eq_true']
    constructor
    . intro h
      cases h with
      | inl h1 =>
        have hs := (Q1.mem_dom_iff A).1 h1
        cases hg : Q1.get A with
        | none => rw [hg] at hs; cases hs
        | some _ => simp
      | inr h2 =>
        have hs := (Q2.mem_dom_iff A).1 h2.1
        cases hg1 : Q1.get A with
        | some _ => simp
        | none => exact hs
    . intro hs
      cases hg1 : Q1.get A with
      | some Phi => exact Or.inl (SnapshotMap.get_some_mem hg1)
      | none =>
        rw [hg1] at hs
        have h2 : LMem A Q2.dom := (Q2.mem_dom_iff A).2 hs
        have hnc : Q1.dom.contains A = false := by
          cases hc : Q1.dom.contains A with
          | false => rfl
          | true =>
            have h1 := (Q1.mem_dom_iff A).1 (List.contains_iff_mem.1 hc)
            rw [hg1] at h1; cases h1
        exact Or.inr (And.intro h2 hnc)

/-- Left inclusion into `snapUnion Q1 Q2`. -/
theorem snapSub_union_left (Q1 Q2 : SnapshotMap) : SnapSub Q1 (snapUnion Q1 Q2) := by
  intro A Phi hPhi; dsimp only [snapUnion]; rw [hPhi]

/-- Right inclusion into `snapUnion Q1 Q2` when `Q1` and `Q2` agree on their intersection. -/
theorem snapSub_union_right {Q1 Q2 : SnapshotMap} (hagree : AgreeOnIntersect Q1 Q2) :
    SnapSub Q2 (snapUnion Q1 Q2) := by
  intro A Phi hPhi; dsimp only [snapUnion]
  cases hg1 : Q1.get A with
  | none => exact hPhi
  | some Phi1 => rw [hagree A Phi1 Phi hg1 hPhi]

/-- Restrict a snapshot map `Q` to actors appearing in `S`. -/
def restrictSnapshot (Q : SnapshotMap) (S : List ActorId) : SnapshotMap where
  dom := Q.dom.filter (fun A => S.contains A)
  get := fun A => if S.contains A then Q.get A else none
  dom_nodup := nodup_filter_list _ Q.dom_nodup
  mem_dom_iff := fun A => by
    simp only [LMem, List.mem_filter]
    constructor
    . intro h; rw [h.2]; exact (Q.mem_dom_iff A).1 h.1
    . intro hs
      cases hc : S.contains A with
      | false => rw [hc] at hs; cases hs
      | true => rw [hc] at hs; exact And.intro ((Q.mem_dom_iff A).2 hs) rfl

/-- `restrictSnapshot Q S` is always a sub-map of `Q`. -/
theorem restrictSnapshot_sub (Q : SnapshotMap) (S : List ActorId) : SnapSub (restrictSnapshot Q S) Q := by
  intro A Phi hPhi; dsimp only [restrictSnapshot] at hPhi
  cases hc : S.contains A with
  | false => rw [hc] at hPhi; cases hPhi
  | true => rw [hc] at hPhi; exact hPhi

/-- Membership in `(restrictSnapshot Q S).dom` characterizes membership in `Q.dom` and `S`. -/
theorem mem_restrictSnapshot_dom_iff (Q : SnapshotMap) (S : List ActorId) (A : ActorId) :
    LMem A (restrictSnapshot Q S).dom <-> LMem A Q.dom /\ LMem A S := by
  dsimp only [restrictSnapshot, LMem]; rw [List.mem_filter, List.contains_iff_mem]

/-- Lookup characterization for `restrictSnapshot Q S`. -/
theorem restrictSnapshot_get_eq {Q : SnapshotMap} {S : List ActorId} {A : ActorId}
    (hS : LMem A S) : (restrictSnapshot Q S).get A = Q.get A := by
  dsimp only [restrictSnapshot]; rw [List.contains_iff_mem.2 hS]; rfl

end SnapshotBasics

section BoundedReachability

/-- Inductive graph reachability inside vertex universe `V` from `seed` along relation `adj`. -/
inductive GraphReach {alpha : Type} (V : List alpha) (adj : alpha -> alpha -> Prop)
    (seed : List alpha) : alpha -> Prop where
  -- Base vertex lying in both the universe `V` and the initial `seed` list.
  | base {v : alpha} : LMem v V -> LMem v seed -> GraphReach V adj seed v
  -- Single directed edge extension inside `V`.
  | step {u v : alpha} : GraphReach V adj seed u -> LMem v V -> adj u v -> GraphReach V adj seed v

/-- One BFS frontier expansion step restricted to vertex list `V`. -/
def reachStep {alpha : Type} [DecidableEq alpha] (V : List alpha) (adjB : alpha -> alpha -> Bool)
    (cur : List alpha) : List alpha :=
  V.filter (fun v => cur.contains v || cur.any (fun u => adjB u v))

/-- Bounded BFS iteration applying `reachStep` `k` times. -/
def reachIter {alpha : Type} [DecidableEq alpha] (V : List alpha) (adjB : alpha -> alpha -> Bool) :
    Nat -> List alpha -> List alpha
  | 0, cur => cur
  | k + 1, cur => reachStep V adjB (reachIter V adjB k cur)

/-- Decidable bounded reachability closure over universe `V` starting from `seed`. -/
def reachClosure {alpha : Type} [DecidableEq alpha] (V : List alpha) (adjB : alpha -> alpha -> Bool)
    (seed : List alpha) : List alpha :=
  let Vnd := dedupList V
  reachIter Vnd adjB Vnd.length (Vnd.filter (fun v => seed.contains v))

private theorem nodup_strict_subset_lt {alpha : Type} [DecidableEq alpha] {l1 l2 : List alpha}
    (h1 : l1.Nodup) (_h2 : l2.Nodup) (hsub : forall x, LMem x l1 -> LMem x l2)
    {y : alpha} (hy2 : LMem y l2) (hy1 : Not (LMem y l1)) : l1.length < l2.length := by
  have hnod : (y :: l1).Nodup := (List.nodup_cons).2 (And.intro hy1 h1)
  have hsub2 : forall x, LMem x (y :: l1) -> LMem x l2 := by
    intro x hx
    cases hx with
    | head => exact hy2
    | tail _ ht => exact hsub x ht
  have hle := nodup_length_le_of_subset hnod hsub2
  simp only [List.length_cons] at hle
  omega

private theorem mem_reachIter_subset {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adjB : alpha -> alpha -> Bool) (cur : List alpha)
    (hcur : forall x, LMem x cur -> LMem x V) (k : Nat) :
    forall x, LMem x (reachIter V adjB k cur) -> LMem x V := by
  induction k with
  | zero => exact hcur
  | succ m _ =>
    intro x hx
    exact (List.mem_filter.1 hx).1

private theorem nodup_reachIter {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adjB : alpha -> alpha -> Bool) (cur : List alpha)
    (hV : V.Nodup) (hcur : cur.Nodup) (k : Nat) :
    (reachIter V adjB k cur).Nodup := by
  induction k with
  | zero => exact hcur
  | succ m _ => exact nodup_filter_list _ hV

private theorem reachStep_mono {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adjB : alpha -> alpha -> Bool) (cur : List alpha)
    (hcur : forall x, LMem x cur -> LMem x V) :
    forall x, LMem x cur -> LMem x (reachStep V adjB cur) := by
  intro x hx
  unfold reachStep
  exact List.mem_filter.2 (And.intro (hcur x hx) ((Bool.or_eq_true _ _).mpr (Or.inl (List.contains_iff_mem.2 hx))))

private theorem reachIter_mono {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adjB : alpha -> alpha -> Bool) (cur : List alpha)
    (hcur : forall x, LMem x cur -> LMem x V) {k1 k2 : Nat} (hle : k1 <= k2) :
    forall x, LMem x (reachIter V adjB k1 cur) -> LMem x (reachIter V adjB k2 cur) := by
  induction k2 with
  | zero =>
    cases Nat.eq_zero_of_le_zero hle
    intro x hx; exact hx
  | succ m ih =>
    cases Nat.lt_or_eq_of_le hle with
    | inr heq => rw [<- heq]; intro x hx; exact hx
    | inl hlt =>
      intro x hx
      exact reachStep_mono V adjB _ (mem_reachIter_subset V adjB cur hcur m) x
        (ih (Nat.lt_succ_iff.1 hlt) x hx)

private theorem reachIter_fixed_exists {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adjB : alpha -> alpha -> Bool) (cur : List alpha)
    (hV : V.Nodup) (hcur : cur.Nodup) (hsub : forall x, LMem x cur -> LMem x V) :
    Exists fun k => k <= V.length /\
      (forall x, LMem x (reachIter V adjB (k + 1) cur) -> LMem x (reachIter V adjB k cur)) := by
  by_cases hzero : cur.length = 0
  . refine Exists.intro 0 (And.intro (Nat.zero_le _) ?_)
    intro x hx
    have hnil : cur = [] := List.length_eq_zero_iff.1 hzero
    subst hnil
    unfold reachIter reachStep at hx
    have hfilt := (List.mem_filter.1 hx).2
    dsimp only [reachIter] at hfilt
    simp at hfilt
  . have hpos : 0 < cur.length := Nat.pos_of_ne_zero hzero
    have hgrow : forall m, m <= V.length ->
        (forall j, j < m -> Exists fun y =>
          LMem y (reachIter V adjB (j + 1) cur) /\ Not (LMem y (reachIter V adjB j cur))) ->
        cur.length + m <= (reachIter V adjB m cur).length := by
      intro m
      induction m with
      | zero => intro _ _; exact Nat.le_refl _
      | succ j ih =>
        intro hm hex
        have hjm := ih (Nat.le_of_lt hm) (fun i hi => hex i (Nat.lt_trans hi (Nat.lt_succ_self j)))
        cases hex j (Nat.lt_succ_self j) with | intro y hy =>
        have hlt := nodup_strict_subset_lt
          (nodup_reachIter V adjB cur hV hcur j)
          (nodup_reachIter V adjB cur hV hcur (j + 1))
          (reachStep_mono V adjB _ (mem_reachIter_subset V adjB cur hsub j))
          hy.1 hy.2
        omega
    by_cases hex : Exists fun k => k < V.length /\
        (forall x, LMem x (reachIter V adjB (k + 1) cur) -> LMem x (reachIter V adjB k cur))
    . cases hex with | intro k hk =>
      exact Exists.intro k (And.intro (Nat.le_of_lt hk.1) hk.2)
    . exfalso
      have hall : forall j, j < V.length -> Exists fun y =>
          LMem y (reachIter V adjB (j + 1) cur) /\ Not (LMem y (reachIter V adjB j cur)) := by
        intro j hj
        by_cases hc : Exists fun y =>
            LMem y (reachIter V adjB (j + 1) cur) /\ Not (LMem y (reachIter V adjB j cur))
        . exact hc
        . exfalso; apply hex; refine Exists.intro j (And.intro hj ?_)
          intro y hy; by_cases hy0 : LMem y (reachIter V adjB j cur)
          . exact hy0
          . exact absurd (Exists.intro y (And.intro hy hy0)) hc
      have hlen1 := hgrow V.length (Nat.le_refl _) hall
      have hlen2 := nodup_length_le_of_subset (nodup_reachIter V adjB cur hV hcur V.length)
        (mem_reachIter_subset V adjB cur hsub V.length)
      omega

/-- Soundness and completeness of `reachClosure` against `GraphReach`. -/
theorem mem_reachClosure_iff {alpha : Type} [DecidableEq alpha]
    (V : List alpha) (adj : alpha -> alpha -> Prop) (adjB : alpha -> alpha -> Bool)
    (seed : List alpha) (hadj : forall u v, LMem u V -> LMem v V -> (adjB u v = true <-> adj u v))
    (w : alpha) :
    LMem w (reachClosure V adjB seed) <-> GraphReach V adj seed w := by
  let Vnd := dedupList V
  let S0 := Vnd.filter (fun v => seed.contains v)
  have hVnd : Vnd.Nodup := nodup_dedupList V
  have hS0_nodup : S0.Nodup := nodup_filter_list (fun v => seed.contains v) hVnd
  have hS0_sub : forall x, LMem x S0 -> LMem x Vnd := fun x hx => (List.mem_filter.1 hx).1
  constructor
  . intro hw
    have hsound : forall k x, LMem x (reachIter Vnd adjB k S0) -> GraphReach V adj seed x := by
      intro k; induction k with
      | zero =>
        intro x hx; have hxf := List.mem_filter.1 hx
        exact GraphReach.base (mem_dedupList_iff.1 hxf.1) (List.contains_iff_mem.1 hxf.2)
      | succ m ih =>
        intro x hx; dsimp only [reachIter, reachStep] at hx
        have hxf := List.mem_filter.1 hx
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hxf
        cases hxf.2 with
        | inl hm => exact ih x hm
        | inr hr =>
          cases hr with | intro u hu =>
          have huV := mem_dedupList_iff.1 (mem_reachIter_subset Vnd adjB S0 hS0_sub m u hu.1)
          have hxV := mem_dedupList_iff.1 hxf.1
          exact GraphReach.step (ih u hu.1) hxV ((hadj u x huV hxV).1 hu.2)
    exact hsound Vnd.length w hw
  . intro hw
    cases reachIter_fixed_exists Vnd adjB S0 hVnd hS0_nodup hS0_sub with | intro k hk =>
    have hreach_k : forall y, GraphReach V adj seed y -> LMem y (reachIter Vnd adjB k S0) := by
      intro y hr; induction hr with
      | @base v hv hs =>
        exact reachIter_mono Vnd adjB S0 hS0_sub (Nat.zero_le k) _
          (List.mem_filter.2 (And.intro (mem_dedupList_iff.2 hv) (List.contains_iff_mem.2 hs)))
      | @step u v _ hvV huv ih =>
        apply hk.2 v; dsimp only [reachIter]; unfold reachStep
        refine List.mem_filter.2 (And.intro (mem_dedupList_iff.2 hvV) ?_)
        have huV := mem_dedupList_iff.1 (mem_reachIter_subset Vnd adjB S0 hS0_sub k u ih)
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact Or.inr (Exists.intro u (And.intro ih ((hadj u v huV hvV).2 huv)))
    exact reachIter_mono Vnd adjB S0 hS0_sub hk.1 w (hreach_k w hw)

end BoundedReachability

section FinalizationDefinitions

/-- Single-actor snapshot derivability `Q(A) |- phi`. -/
def SnapDerives (Q : SnapshotMap) (A : ActorId) (phi : Fact) : Prop :=
  Exists fun Phi => Q.get A = some Phi /\ Derives Phi phi

/-- Single chain link in snapshot map `Q`: `a.target = b.target` and `Q(a.owner)` stores
    `CreatedUsing(a, b)`. -/
def SnapChainStep (Q : SnapshotMap) (a b : Refob) : Prop :=
  a.target = b.target /\ Exists fun Phi => Q.get a.owner = some Phi /\ LMem (Fact.createdUsing a b) Phi

/-- Inductive tail of `SnapChainStep` edges ending at un-released refobs in `Q`. -/
inductive SnapChainSteps (Q : SnapshotMap) : Refob -> List Refob -> Prop where
  -- Empty tail at chain end.
  | nil (x : Refob) : SnapChainSteps Q x []
  -- Cons link `x -> y` with `Q(y.target)` not storing `Released(y)`.
  | cons {x y : Refob} {ys : List Refob} :
      SnapChainStep Q x y ->
      (Exists fun PhiB => Q.get y.target = some PhiB /\ Not (LMem (Fact.released y) PhiB)) ->
      SnapChainSteps Q y ys -> SnapChainSteps Q x (y :: ys)

/-- Every `SnapChainSteps Q x1 xs` preserves refob targets down to `chainEnd x1 xs`. -/
theorem snapChainSteps_target_eq {Q : SnapshotMap} {x1 : Refob} {xs : List Refob}
    (hcs : SnapChainSteps Q x1 xs) : x1.target = (chainEnd x1 xs).target := by
  induction hcs with
  | nil _ => rfl
  | cons hstep _ _ ih => exact Eq.trans hstep.1 ih

/-- Definition 6.4: `Q |- Chain(x : A -> B)` rooted at stored `Created(x1)` in `Q(B)` with
    `Released(x1)` absent from `Q(B)` and every intermediate link un-released at `Q(B)`. -/
def SnapChain (Q : SnapshotMap) (x : Refob) : Prop :=
  Exists fun x1 => Exists fun xs => Exists fun PhiB =>
    Q.get x.target = some PhiB /\ x1.target = x.target /\
    LMem (Fact.created x1) PhiB /\ Not (LMem (Fact.released x1) PhiB) /\
    SnapChainSteps Q x1 xs /\ chainEnd x1 xs = x

/-- Singleton snapshot chain from stored `Created(x)` without `Released(x)` at `Q(x.target)`. -/
theorem snapChain_singleton {Q : SnapshotMap} {x : Refob} {PhiB : KnowledgeSet}
    (hB : Q.get x.target = some PhiB) (hc : LMem (Fact.created x) PhiB)
    (hnr : Not (LMem (Fact.released x) PhiB)) : SnapChain Q x :=
  Exists.intro x (Exists.intro [] (Exists.intro PhiB
    (And.intro hB (And.intro rfl (And.intro hc (And.intro hnr (And.intro (SnapChainSteps.nil x) rfl)))))))

private theorem snapChainSteps_append_one {Q : SnapshotMap} {x z : Refob} {xs : List Refob}
    (hcs : SnapChainSteps Q x xs) (hstep : SnapChainStep Q (chainEnd x xs) z)
    (hznr : Exists fun PhiB => Q.get z.target = some PhiB /\ Not (LMem (Fact.released z) PhiB)) :
    SnapChainSteps Q x (xs ++ [z]) := by
  induction xs generalizing x with
  | nil => exact SnapChainSteps.cons hstep hznr (SnapChainSteps.nil z)
  | cons y ys ih =>
    cases hcs with | cons hxy hynr hys =>
    exact SnapChainSteps.cons hxy hynr (ih hys hstep)

private theorem snapChainEnd_append_one (x z : Refob) (xs : List Refob) :
    chainEnd x (xs ++ [z]) = z := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

/-- Extend `SnapChain Q y` along `SnapChainStep Q y z` when `Q(z.target)` lacks `Released(z)`. -/
theorem snapChain_extend {Q : SnapshotMap} {y z : Refob} (hy : SnapChain Q y)
    (hstep : SnapChainStep Q y z)
    (hznr : Exists fun PhiB => Q.get z.target = some PhiB /\ Not (LMem (Fact.released z) PhiB)) :
    SnapChain Q z := by
  cases hy with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  cases h2 with | intro PhiB h3 =>
  have htgt : y.target = z.target := hstep.1
  refine Exists.intro x1 (Exists.intro (xs ++ [z]) (Exists.intro PhiB
    (And.intro ?_ (And.intro ?_ (And.intro h3.2.2.1 (And.intro h3.2.2.2.1
      (And.intro ?_ (snapChainEnd_append_one x1 z xs))))))))
  . rw [<- htgt]; exact h3.1
  . rw [<- htgt]; exact h3.2.1
  . exact snapChainSteps_append_one h3.2.2.2.2.1 (by rw [h3.2.2.2.2.2]; exact hstep) hznr

/-- Definition 6.5: `Q |- Relevant(x : A -> B)` when `Q(A)` has `Active(x)` and `Sent(x, n)` and
    `Q(B)` has `Received(x, n)` for some shared `n`. -/
def SnapRelevant (Q : SnapshotMap) (x : Refob) : Prop :=
  Exists fun PhiA => Exists fun PhiB => Exists fun n =>
    Q.get x.owner = some PhiA /\ Q.get x.target = some PhiB /\
    LMem (Fact.active x) PhiA /\ Derives PhiA (Fact.sent x n) /\ Derives PhiB (Fact.received x n)

/-- Snapshot `Unreleased(x)` predicate used in Definition 6.13 and Section 7.2: `Q(x.target)` lacks
    `Released(x)` and either stores `Created(x)` or some actor in `Q` stores `CreatedUsing(_, x)`. -/
def SnapUnreleased (Q : SnapshotMap) (x : Refob) : Prop :=
  Exists fun PhiB => Q.get x.target = some PhiB /\ Not (LMem (Fact.released x) PhiB) /\
    (LMem (Fact.created x) PhiB \/
      Exists fun C => Exists fun PhiC => Exists fun y =>
        Q.get C = some PhiC /\ LMem (Fact.createdUsing y x) PhiC)

/-- Every `SnapChain Q x` implies `SnapUnreleased Q x` unconditionally on any `SnapshotMap`. -/
theorem snapChain_implies_snapUnreleased {Q : SnapshotMap} {x : Refob}
    (hch : SnapChain Q x) : SnapUnreleased Q x := by
  cases hch with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  cases h2 with | intro PhiB h3 =>
  cases hxs : xs with
  | nil =>
    have hx : x1 = x := by rw [hxs] at h3; exact h3.2.2.2.2.2
    subst hx
    exact Exists.intro PhiB (And.intro h3.1 (And.intro h3.2.2.2.1 (Or.inl h3.2.2.1)))
  | cons y ys =>
    have hlast : forall a b bs, SnapChainSteps Q a (b :: bs) ->
        (Exists fun u => SnapChainStep Q u (chainEnd a (b :: bs))) /\
        (Exists fun PhiB0 => Q.get (chainEnd a (b :: bs)).target = some PhiB0 /\
          Not (LMem (Fact.released (chainEnd a (b :: bs))) PhiB0)) := by
      intro a b bs hst
      induction bs generalizing a b with
      | nil =>
        cases hst with | cons hstep hnr _ =>
        exact And.intro (Exists.intro a hstep) hnr
      | cons c cs ih =>
        cases hst with | cons _ _ hrest =>
        exact ih b c hrest
    have hst' : SnapChainSteps Q x1 (y :: ys) := by rw [<- hxs]; exact h3.2.2.2.2.1
    have hl := hlast x1 y ys hst'
    rw [<- hxs, h3.2.2.2.2.2] at hl
    cases hl.1 with | intro u hu =>
    cases hu.2 with | intro PhiC hC =>
    cases hl.2 with | intro PhiB0 hB0 =>
    exact Exists.intro PhiB0 (And.intro hB0.1 (And.intro hB0.2
      (Or.inr (Exists.intro u.owner (Exists.intro PhiC (Exists.intro u (And.intro hC.1 hC.2)))))))

/-- Definition 6.6: `Q` is finalized when for all `B in Q.dom` and `x : A -> B`, `SnapChain Q x`
    implies `A in Q.dom` and `SnapRelevant Q x`. -/
def Finalized (Q : SnapshotMap) : Prop :=
  forall B x, LMem B Q.dom -> x.target = B -> SnapChain Q x ->
    LMem x.owner Q.dom /\ SnapRelevant Q x

/-- Definition 6.13: `Q` is strongly finalized when for all `B in Q.dom` and `x : A -> B`,
    `SnapUnreleased Q x` implies `SnapRelevant Q x`. -/
def StronglyFinalized (Q : SnapshotMap) : Prop :=
  forall B x, LMem B Q.dom -> x.target = B -> SnapUnreleased Q x -> SnapRelevant Q x

/-- Any `StronglyFinalized` snapshot map is `Finalized`. -/
theorem stronglyFinalized_implies_finalized {Q : SnapshotMap} (hsf : StronglyFinalized Q) :
    Finalized Q := by
  intro B x hB hxt hch
  have hrel := hsf B x hB hxt (snapChain_implies_snapUnreleased hch)
  cases hrel with | intro PhiA h1 =>
  cases h1 with | intro PhiB h2 =>
  cases h2 with | intro n h3 =>
  exact And.intro (SnapshotMap.get_some_mem h3.1)
    (Exists.intro PhiA (Exists.intro PhiB (Exists.intro n h3)))

/-- Extract all refobs mentioned in a single `Fact`. -/
def factRefs : Fact -> List Refob
  | .created x => [x]
  | .released x => [x]
  | .createdUsing x y => [x, y]
  | .active x => [x]
  | .unreleased x => [x]
  | .sent x _ => [x]
  | .received x _ => [x]

/-- Finite list of all refobs occurring in any knowledge set of `Q`. -/
def snapAllRefs (Q : SnapshotMap) : List Refob :=
  Q.dom.flatMap (fun A => match Q.get A with | some Phi => Phi.flatMap factRefs | none => [])

private theorem mem_snapAllRefs_of_fact {Q : SnapshotMap} {A : ActorId} {Phi : KnowledgeSet}
    {f : Fact} {x : Refob} (hA : Q.get A = some Phi) (hf : LMem f Phi) (hx : LMem x (factRefs f)) :
    LMem x (snapAllRefs Q) := by
  unfold snapAllRefs
  rw [LMem, List.mem_flatMap]
  refine Exists.intro A (And.intro (SnapshotMap.get_some_mem hA) ?_)
  rw [hA]
  exact List.mem_flatMap.2 (Exists.intro f (And.intro hf hx))

/-- Seed test for `SnapChain`: `Q(x.target)` stores `Created(x)` and omits `Released(x)`. -/
def snapChainSeedB (Q : SnapshotMap) (x : Refob) : Bool :=
  match Q.get x.target with
  | some PhiB => PhiB.contains (Fact.created x) && !PhiB.contains (Fact.released x)
  | none => false

/-- Finite seed list of root refobs for `SnapChain` in `Q`. -/
def snapChainSeeds (Q : SnapshotMap) : List Refob :=
  (snapAllRefs Q).filter (snapChainSeedB Q)

/-- Boolean adjacency predicate for one `SnapChain` link `a -> b`. -/
def snapChainAdjB (Q : SnapshotMap) (a b : Refob) : Bool :=
  (a.target == b.target) &&
    (match Q.get a.owner with
     | some PhiA => PhiA.contains (Fact.createdUsing a b)
     | none => false) &&
    (match Q.get b.target with
     | some PhiB => !PhiB.contains (Fact.released b)
     | none => false)

/-- Propositional adjacency relation matching `snapChainAdjB Q`. -/
def snapChainAdj (Q : SnapshotMap) (a b : Refob) : Prop :=
  SnapChainStep Q a b /\ Exists fun PhiB => Q.get b.target = some PhiB /\ Not (LMem (Fact.released b) PhiB)

private theorem snapChainSeedB_eq_true_iff (Q : SnapshotMap) (x : Refob) :
    snapChainSeedB Q x = true <->
      Exists fun PhiB => Q.get x.target = some PhiB /\
        LMem (Fact.created x) PhiB /\ Not (LMem (Fact.released x) PhiB) := by
  unfold snapChainSeedB
  cases hg : Q.get x.target with
  | none => simp only [Bool.false_eq_true, false_iff]; intro h; cases h with | intro _ h1 => cases h1.1
  | some PhiB =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, <- Bool.not_eq_true]
    exact Iff.intro (fun h => Exists.intro PhiB (And.intro rfl h))
      (fun h => by cases h with | intro _ h1 => cases Option.some.inj h1.1; exact h1.2)

private theorem snapChainAdjB_eq_true_iff (Q : SnapshotMap) (a b : Refob) :
    snapChainAdjB Q a b = true <-> snapChainAdj Q a b := by
  unfold snapChainAdjB snapChainAdj SnapChainStep
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  . intro h
    cases hgA : Q.get a.owner with
    | none => rw [hgA] at h; cases h.1.2
    | some PhiA =>
      cases hgB : Q.get b.target with
      | none => rw [hgB] at h; cases h.2
      | some PhiB =>
        rw [hgA, hgB] at h; simp only [List.contains_iff_mem, Bool.not_eq_true', <- Bool.not_eq_true] at h
        exact And.intro (And.intro h.1.1 (Exists.intro PhiA (And.intro rfl h.1.2)))
          (Exists.intro PhiB (And.intro rfl h.2))
  . intro h
    cases h.1.2 with | intro PhiA hA => cases h.2 with | intro PhiB hB =>
    rw [hA.1, hB.1]; simp only [List.contains_iff_mem, Bool.not_eq_true', <- Bool.not_eq_true]
    exact And.intro (And.intro h.1.1 hA.2) hB.2

/-- Decidable Boolean checker for `SnapChain Q x`. -/
def snapChainB (Q : SnapshotMap) (x : Refob) : Bool :=
  (reachClosure (snapAllRefs Q) (snapChainAdjB Q) (snapChainSeeds Q)).contains x

/-- Every refob with a `SnapChain` in `Q` belongs to `snapAllRefs Q`. -/
theorem snapChain_mem_allRefs {Q : SnapshotMap} {x : Refob} (h : SnapChain Q x) : LMem x (snapAllRefs Q) := by
  cases h with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiB h3 =>
  cases hxs : xs with
  | nil =>
    have hx : x1 = x := by rw [hxs] at h3; exact h3.2.2.2.2.2
    subst hx; exact mem_snapAllRefs_of_fact h3.1 h3.2.2.1 (List.Mem.head _)
  | cons y ys =>
    have hlast : forall a b bs, SnapChainSteps Q a (b :: bs) -> LMem (chainEnd a (b :: bs)) (snapAllRefs Q) := by
      intro a b bs hst; induction bs generalizing a b with
      | nil =>
        cases hst with | cons hstep _ _ => cases hstep.2 with | intro _ hA =>
        exact mem_snapAllRefs_of_fact hA.1 hA.2 (List.Mem.tail _ (List.Mem.head _))
      | cons c _ ih => cases hst with | cons _ _ hrest => exact ih b c hrest
    rw [<- h3.2.2.2.2.2, hxs]; apply hlast x1 y ys; rw [<- hxs]; exact h3.2.2.2.2.1

/-- Soundness and completeness of `snapChainB` with respect to `SnapChain`. -/
theorem snapChainB_eq_true_iff (Q : SnapshotMap) (x : Refob) :
    snapChainB Q x = true <-> SnapChain Q x := by
  unfold snapChainB; rw [List.contains_iff_mem]
  change LMem x (reachClosure (snapAllRefs Q) (snapChainAdjB Q) (snapChainSeeds Q)) <-> SnapChain Q x
  rw [mem_reachClosure_iff (snapAllRefs Q) (snapChainAdj Q) (snapChainAdjB Q)
    (snapChainSeeds Q) (fun u v _ _ => snapChainAdjB_eq_true_iff Q u v)]
  constructor
  . intro hgr
    induction hgr with
    | @base v _ hseed =>
      cases (snapChainSeedB_eq_true_iff Q v).1 (List.mem_filter.1 hseed).2 with | intro _ hB =>
      exact snapChain_singleton hB.1 hB.2.1 hB.2.2
    | @step _ _ _ _ huv ih => exact snapChain_extend ih huv.1 huv.2
  . intro hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiB h3 =>
    have hx1B : Q.get x1.target = some PhiB := by rw [h3.2.1]; exact h3.1
    have hx1V := mem_snapAllRefs_of_fact hx1B h3.2.2.1 (List.Mem.head _)
    have hgr0 : GraphReach (snapAllRefs Q) (snapChainAdj Q) (snapChainSeeds Q) x1 :=
      GraphReach.base hx1V (List.mem_filter.2 (And.intro hx1V ((snapChainSeedB_eq_true_iff Q x1).2
        (Exists.intro PhiB (by rw [h3.2.1]; exact And.intro h3.1 (And.intro h3.2.2.1 h3.2.2.2.1))))))
    have hstep_gr : forall a as, GraphReach (snapAllRefs Q) (snapChainAdj Q) (snapChainSeeds Q) a ->
        SnapChainSteps Q a as -> GraphReach (snapAllRefs Q) (snapChainAdj Q) (snapChainSeeds Q) (chainEnd a as) := by
      intro a as ha hst; induction hst with
      | nil _ => exact ha
      | cons hxy hynr _ ih =>
        cases hxy.2 with | intro _ hA =>
        exact ih (GraphReach.step ha (mem_snapAllRefs_of_fact hA.1 hA.2 (List.Mem.tail _ (List.Mem.head _)))
          (And.intro hxy hynr))
    rw [<- h3.2.2.2.2.2]; exact hstep_gr x1 xs hgr0 h3.2.2.2.2.1

/-- Decidable Boolean checker for `SnapRelevant Q x`. -/
def snapRelevantB (Q : SnapshotMap) (x : Refob) : Bool :=
  match Q.get x.owner, Q.get x.target with
  | some PhiA, some PhiB =>
    let sentCands : List Nat :=
      0 :: PhiA.filterMap (fun f => match f with | .sent y n => if y == x then some n else none | _ => none)
    PhiA.contains (Fact.active x) &&
      sentCands.any (fun n => derivesB PhiA (Fact.sent x n) && derivesB PhiB (Fact.received x n))
  | _, _ => false

/-- Soundness and completeness of `snapRelevantB` with respect to `SnapRelevant`. -/
theorem snapRelevantB_eq_true_iff (Q : SnapshotMap) (x : Refob) :
    snapRelevantB Q x = true <-> SnapRelevant Q x := by
  unfold snapRelevantB SnapRelevant
  cases hgA : Q.get x.owner with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro h; cases h with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3.1
  | some PhiA =>
    cases hgB : Q.get x.target with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro h; cases h with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3.2.1
    | some PhiB =>
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, derivesB_eq_true_iff]
      constructor
      . intro h
        cases h.2 with | intro n hn =>
        exact Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
          (And.intro rfl (And.intro rfl (And.intro h.1 hn.2)))))
      . intro h
        cases h with | intro PhiA' h1 => cases h1 with | intro PhiB' h2 => cases h2 with | intro n hn =>
        cases Option.some.inj hn.1; cases Option.some.inj hn.2.1
        refine And.intro hn.2.2.1 (Exists.intro n (And.intro ?_ hn.2.2.2))
        cases hn.2.2.2.1 with
        | inl hm => exact List.Mem.tail _ (List.mem_filterMap.2 (Exists.intro (Fact.sent x n) (And.intro hm (by simp))))
        | inr hz => rw [hz.1]; exact List.Mem.head _

/-- Decidable Boolean checker for `SnapUnreleased Q x`. -/
def snapUnreleasedB (Q : SnapshotMap) (x : Refob) : Bool :=
  match Q.get x.target with
  | none => false
  | some PhiB =>
    !PhiB.contains (Fact.released x) &&
      (PhiB.contains (Fact.created x) ||
        Q.dom.any (fun C => match Q.get C with
          | none => false
          | some PhiC => PhiC.any (fun f => match f with | .createdUsing _ y => y == x | _ => false)))

/-- Soundness and completeness of `snapUnreleasedB` with respect to `SnapUnreleased`. -/
theorem snapUnreleasedB_eq_true_iff (Q : SnapshotMap) (x : Refob) :
    snapUnreleasedB Q x = true <-> SnapUnreleased Q x := by
  unfold snapUnreleasedB SnapUnreleased
  cases hgB : Q.get x.target with
  | none => simp only [Bool.false_eq_true, false_iff]; intro h; cases h with | intro _ h1 => cases h1.1
  | some PhiB =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      <- Bool.not_eq_true, List.any_eq_true]
    constructor
    . intro h
      refine Exists.intro PhiB (And.intro rfl (And.intro h.1 ?_))
      cases h.2 with
      | inl hc => exact Or.inl hc
      | inr hcu =>
        apply Or.inr
        cases hcu with | intro C hC =>
        cases hgC : Q.get C with
        | none => rw [hgC] at hC; cases hC.2
        | some PhiC =>
          rw [hgC] at hC
          cases (List.any_eq_true.1 hC.2) with | intro f hf =>
          cases f with
          | createdUsing a b =>
            have hbx : b = x := beq_iff_eq.1 hf.2; subst hbx
            exact Exists.intro C (Exists.intro PhiC (Exists.intro a (And.intro hgC hf.1)))
          | created _ | released _ | active _ | unreleased _ | sent _ _ | received _ _ => cases hf.2
    . intro h
      cases h with | intro PhiB' h1 =>
      cases Option.some.inj h1.1
      refine And.intro h1.2.1 ?_
      cases h1.2.2 with
      | inl hc => exact Or.inl hc
      | inr hcu =>
        apply Or.inr
        cases hcu with | intro C h2 => cases h2 with | intro PhiC h3 => cases h3 with | intro y hy =>
        refine Exists.intro C (And.intro (SnapshotMap.get_some_mem hy.1) ?_)
        rw [hy.1, List.any_eq_true]; exact Exists.intro (Fact.createdUsing y x) (And.intro hy.2 (by simp))

/-- Decidable Boolean checker for `Finalized Q`. -/
def finalizedB (Q : SnapshotMap) : Bool :=
  Q.dom.all (fun B => (snapAllRefs Q).all (fun x =>
    !(x.target == B) || !snapChainB Q x || (Q.dom.contains x.owner && snapRelevantB Q x)))

/-- Soundness and completeness of `finalizedB` with respect to `Finalized`. -/
theorem finalizedB_eq_true_iff (Q : SnapshotMap) : finalizedB Q = true <-> Finalized Q := by
  unfold finalizedB Finalized
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    <- Bool.not_eq_true, beq_iff_eq, List.contains_iff_mem, snapChainB_eq_true_iff, snapRelevantB_eq_true_iff]
  constructor
  . intro h B x hB hxt hch
    cases h B hB x (snapChain_mem_allRefs hch) with
    | inl h0 => cases h0 with | inl hne => exact absurd hxt hne | inr hnch => exact absurd hch hnch
    | inr hok => exact hok
  . intro h B hB x _
    by_cases hxt : x.target = B
    . by_cases hch : SnapChain Q x
      . exact Or.inr (h B x hB hxt hch)
      . exact Or.inl (Or.inr hch)
    . exact Or.inl (Or.inl hxt)

/-- Decidable Boolean checker for `StronglyFinalized Q`. -/
def stronglyFinalizedB (Q : SnapshotMap) : Bool :=
  Q.dom.all (fun B => (snapAllRefs Q).all (fun x =>
    !(x.target == B) || !snapUnreleasedB Q x || snapRelevantB Q x))

/-- Soundness and completeness of `stronglyFinalizedB` with respect to `StronglyFinalized`. -/
theorem stronglyFinalizedB_eq_true_iff (Q : SnapshotMap) :
    stronglyFinalizedB Q = true <-> StronglyFinalized Q := by
  unfold stronglyFinalizedB StronglyFinalized
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
    beq_iff_eq, snapUnreleasedB_eq_true_iff, snapRelevantB_eq_true_iff]
  constructor
  . intro h B x hB hxt hun
    have hmem : LMem x (snapAllRefs Q) := by
      cases hun with | intro _ h1 =>
      cases h1.2.2 with
      | inl hc => exact mem_snapAllRefs_of_fact h1.1 hc (List.Mem.head _)
      | inr hcu =>
        cases hcu with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ hy =>
        exact mem_snapAllRefs_of_fact hy.1 hy.2 (List.Mem.tail _ (List.Mem.head _))
    cases h B hB x hmem with
    | inl h0 => cases h0 with | inl hne => exact absurd hxt hne | inr hnu => exact absurd hun hnu
    | inr hok => exact hok
  . intro h B hB x _
    by_cases hxt : x.target = B
    . by_cases hun : SnapUnreleased Q x
      . exact Or.inr (h B x hB hxt hun)
      . exact Or.inl (Or.inr hun)
    . exact Or.inl (Or.inl hxt)

end FinalizationDefinitions

/-! ## Section 2: Consistent Snapshots, Safety, Liveness, and Strong Finalization -/

section ConsistencyAndSafety

/-- Definition 6.1: `Q` is consistent at configuration `cfg` when every actor in `Q` is idle in
    `cfg` and derives the exact same facts as its snapshot. -/
def ConsistentAt (cfg : Config) (Q : SnapshotMap) : Prop :=
  forall A PhiQ, Q.get A = some PhiQ ->
    Exists fun PhiC => cfg.actors A = some (ActorState.mk ActorMode.idle PhiC) /\
      (forall phi, Derives PhiQ phi <-> Derives PhiC phi)

/-- Consistency modulo compaction at `cfg`: every actor in `Q` is idle in `cfg` with a knowledge
    set obtained from its snapshot by `CompactionStar`, and any stored `Released` facts in `Q`
    reflect genuine releases in `cfg`. -/
def ConsistentModCompactionAt (cfg : Config) (Q : SnapshotMap) : Prop :=
  forall A PhiQ, Q.get A = some PhiQ ->
    Exists fun PhiC => cfg.actors A = some (ActorState.mk ActorMode.idle PhiC) /\
      CompactionStar PhiQ PhiC /\
      (forall x, LMem (Fact.released x) PhiQ -> LMem x cfg.releasedRefs)

/-- `CompactionStar` preserves `Created(x)` whenever `Released(x)` is absent before compaction. -/
theorem compactionStar_preserves_unrel_created {Phi1 Phi2 : KnowledgeSet} {x : Refob}
    (hcomp : CompactionStar Phi1 Phi2) (hc : LMem (Fact.created x) Phi1)
    (hnr : Not (LMem (Fact.released x) Phi1)) :
    LMem (Fact.created x) Phi2 /\ Not (LMem (Fact.released x) Phi2) := by
  induction hcomp with
  | refl => exact And.intro hc hnr
  | @tail mid post _ hstep ih =>
    have ih0 := ih
    cases hstep with | compact y _ _ hyrel =>
    have hne : Not (x = y) := fun heq => ih0.2 (by rw [heq]; exact hyrel)
    refine And.intro ?_ (fun hr => ih0.2 (compactionStar_mem_subset (CompactionStar.tail
      (CompactionStar.refl mid) (CompactionStep.compact y mid (by assumption) hyrel)) hr))
    rw [mem_stripCompacted_iff]
    exact And.intro ih0.1 (And.intro (fun heq => hne (Fact.created.inj heq))
      (And.intro (fun heq => by cases heq) (fun _ heq => by cases heq)))

private theorem step_snapshot_inv {cfg cfg' : Config} {A : ActorId} {Phi : KnowledgeSet}
    (hs : Step cfg (Event.snapshot A Phi) cfg') :
    cfg.actors A = some (ActorState.mk ActorMode.idle Phi) /\ cfg' = cfg := by
  generalize hev : Event.snapshot A Phi = ev at hs
  cases hs with
  | snapshot hact =>
    cases hev
    exact And.intro hact rfl
  | spawn | send | receive | idle | sendInfo | info | sendRelease | release | compaction
  | inMsg | outMsg | releaseOut | infoOut => cases hev

private theorem step_info_inv {cfg cfg' : Config} {y z : Refob} {owner target : ActorId}
    (hs : Step cfg (Event.info y z owner target) cfg') :
    LMem (Msg.info y z) (cfg.msgs target) := by
  generalize hev : Event.info y z owner target = ev at hs
  cases hs with
  | info _ _ _ _ hm => cases hev; exact hm
  | spawn | send | receive | idle | sendInfo | sendRelease | release | compaction | snapshot
  | inMsg | outMsg | releaseOut | infoOut => cases hev

private theorem step_release_inv {cfg cfg' : Config} {x : Refob} {owner target : ActorId} {n : Nat}
    (hs : Step cfg (Event.release x owner target n) cfg') :
    LMem (Msg.release x n) (cfg.msgs target) := by
  generalize hev : Event.release x owner target n = ev at hs
  cases hs with
  | release _ _ _ hm _ => cases hev; exact hm
  | spawn | send | receive | idle | sendInfo | info | sendRelease | compaction | snapshot
  | inMsg | outMsg | releaseOut | infoOut => cases hev

private theorem idle_no_compaction_step_eq {cfg cfg' : Config} {ev : Event} {A : ActorId}
    {Phi : KnowledgeSet} (hinv : CfgInv cfg) (hstep : Step cfg ev cfg')
    (hno1 : forall y z o, Not (ev = Event.info y z o A))
    (hno2 : forall x o n, Not (ev = Event.release x o A n))
    (hno3 : forall x o, Not (ev = Event.compaction x o A))
    (hA : cfg.actors A = some (ActorState.mk ActorMode.idle Phi))
    (hA2 : Exists fun Phi2 => cfg'.actors A = some (ActorState.mk ActorMode.idle Phi2)) :
    cfg'.actors A = some (ActorState.mk ActorMode.idle Phi) := by
  cases hstep with
  | @spawn _ _ parent child _ hact hc _ _ _ =>
    dsimp only [spawnCfg]
    have hnc : Not (A = child) := fun h => by subst h; exact hc (hinv.actors_used _ _ hA)
    have hnp : Not (A = parent) := fun h => by rw [h, hact] at hA; cases hA
    rw [fnUpdate_ne _ hnc, fnUpdate_ne _ hnp]; exact hA
  | @send _ _ _ sender _ _ _ hact _ _ _ _ _ _ _ _ =>
    dsimp only [sendCfg]; have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h]; exact hA
  | @receive _ actor _ _ _ _ =>
    have hna : Not (A = actor) := fun h => by
      subst h; cases hA2 with | intro _ hp => dsimp only [receiveCfg] at hp; rw [fnUpdate_same] at hp; cases hp
    dsimp only [receiveCfg]; rw [fnUpdate_ne _ hna]; exact hA
  | @idle actor _ hact =>
    dsimp only [idleCfg]; have h : Not (A = actor) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h]; exact hA
  | @sendInfo _ _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendInfoCfg]; have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h]; exact hA
  | @info y z owner tgt _ _ _ _ _ _ =>
    dsimp only [infoCfg]; rw [fnUpdate_ne _ (fun h => by subst h; exact hno1 y z owner rfl)]; exact hA
  | @sendRelease _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendReleaseCfg]; have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h]; exact hA
  | @release x owner tgt n _ _ _ _ _ _ =>
    dsimp only [releaseCfg]; rw [fnUpdate_ne _ (fun h => by subst h; exact hno2 x owner n rfl)]; exact hA
  | @compaction x owner tgt _ _ _ _ _ _ =>
    dsimp only [compactionCfg]; rw [fnUpdate_ne _ (fun h => by subst h; exact hno3 x owner rfl)]; exact hA
  | snapshot _ | inMsg _ _ _ _ _ _ | outMsg _ _ | releaseOut _ _ | infoOut _ _ => exact hA

private theorem idle_no_compaction_between_steps (E : Exec) {A : ActorId} {t1 t2 : Nat}
    (h12 : t1 <= t2) (h2 : t2 <= E.len)
    (hidle : forall u, t1 <= u -> u <= t2 -> Exists fun Phi =>
      (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle Phi))
    (hno : forall u, t1 <= u -> u < t2 ->
      (forall y z o, Not (E.evAt u = Event.info y z o A)) /\
      (forall x o n, Not (E.evAt u = Event.release x o A n)) /\
      (forall x o, Not (E.evAt u = Event.compaction x o A)))
    {Phi1 : KnowledgeSet}
    (hA1 : (E.cfgAt t1).actors A = some (ActorState.mk ActorMode.idle Phi1)) :
    (E.cfgAt t2).actors A = some (ActorState.mk ActorMode.idle Phi1) := by
  induction t2 with
  | zero => cases Nat.eq_zero_of_le_zero h12; exact hA1
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inr heq => rw [<- heq]; exact hA1
    | inl hlt =>
      have h1k : t1 <= k := Nat.lt_succ_iff.1 hlt
      have hk := ih h1k (Nat.le_of_lt h2)
        (fun u hu1 hu2 => hidle u hu1 (Nat.le_trans hu2 (Nat.le_succ k)))
        (fun u hu1 hu2 => hno u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self k)))
      have hnk := hno k h1k (Nat.lt_succ_self k)
      exact idle_no_compaction_step_eq (exec_cfgInv E (Nat.le_of_lt h2)) (E.step_ok k h2)
        hnk.1 hnk.2.1 hnk.2.2 hk (hidle (k + 1) (Nat.le_trans h1k (Nat.le_succ k)) (Nat.le_refl _))

/-- Repaired Lemma 6.2 (modulo compaction): if every actor in `Q` took its snapshot after its
    last non-`Snapshot`/non-`Compaction` event (remaining idle with no `info`/`release` deliveries
    up to `tf`), then `ConsistentModCompactionAt (E.cfgAt tf) Q`. -/
theorem lemma6_2_consistentModCompaction (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hsnap : forall A PhiA, Q.get A = some PhiA ->
      tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA /\
      (forall u, tSnap A <= u -> u <= tf -> Exists fun PhiU =>
        (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle PhiU)) /\
      (forall u, tSnap A <= u -> u < tf ->
        (forall y z o, Not (E.evAt u = Event.info y z o A)) /\
        (forall x o n, Not (E.evAt u = Event.release x o A n)))) :
    ConsistentModCompactionAt (E.cfgAt tf) Q := by
  intro A PhiA hA
  have hs := hsnap A PhiA hA
  have htf_snap : tSnap A < E.len := Nat.lt_of_lt_of_le hs.1 htf
  have hstep_snap := E.step_ok (tSnap A) htf_snap
  rw [hs.2.1] at hstep_snap
  have hact1 := (step_snapshot_inv hstep_snap).1
  cases hs.2.2.1 tf (Nat.le_of_lt hs.1) (Nat.le_refl tf) with | intro PhiF hactF =>
  exact Exists.intro PhiF (And.intro hactF (And.intro
    (compactionStar_between_idle_steps E (Nat.le_of_lt hs.1) htf hs.2.2.1 hs.2.2.2 hact1 hactF)
    (fun x hrel => exec_releasedRefs_mono E (Nat.le_of_lt hs.1) htf x
      ((exec_cfgInv E (Nat.le_of_lt htf_snap)).facts_released A _ x hact1 hrel).1)))

/-- Repaired Lemma 6.2 (exact consistency): when no post-snapshot `Compaction` occurs on actors of
    `Q` in `[tSnap A, tf)`, exact `ConsistentAt (E.cfgAt tf) Q` holds. -/
theorem lemma6_2_exact_no_compaction (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hsnap : forall A PhiA, Q.get A = some PhiA ->
      tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA /\
      (forall u, tSnap A <= u -> u <= tf -> Exists fun PhiU =>
        (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle PhiU)) /\
      (forall u, tSnap A <= u -> u < tf ->
        (forall y z o, Not (E.evAt u = Event.info y z o A)) /\
        (forall x o n, Not (E.evAt u = Event.release x o A n)) /\
        (forall x o, Not (E.evAt u = Event.compaction x o A)))) :
    ConsistentAt (E.cfgAt tf) Q := by
  intro A PhiA hA
  have hs := hsnap A PhiA hA
  have hstep_snap := E.step_ok (tSnap A) (Nat.lt_of_lt_of_le hs.1 htf)
  rw [hs.2.1] at hstep_snap
  have hact1 := (step_snapshot_inv hstep_snap).1
  have hactF := idle_no_compaction_between_steps E (Nat.le_of_lt hs.1) htf
    hs.2.2.1 hs.2.2.2 hact1
  exact Exists.intro PhiA (And.intro hactF (fun _ => Iff.rfl))

/-- Repaired Lemma 6.2 on `ClosedBlocked` sets: any snapshot set taken by members of a
    `ClosedBlocked` set `S` after `t0` and before `tf` satisfies `ConsistentModCompactionAt` at `tf`. -/
theorem lemma6_2_closedBlocked (E : Exec) {t0 tf : Nat} (h0f : t0 <= tf) (htf : tf <= E.len)
    {S : List ActorId} (hcb0 : ClosedBlocked (E.cfgAt t0) S)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hsnap : forall A PhiA, Q.get A = some PhiA ->
      LMem A S /\ t0 <= tSnap A /\ tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) :
    ConsistentModCompactionAt (E.cfgAt tf) Q := by
  have hcb_ge : forall u, t0 <= u -> u <= E.len -> ClosedBlocked (E.cfgAt u) S := by
    intro u h0u hu
    have hstar : StepStar (E.cfgAt t0) (E.cfgAt u) := by
      induction u with
      | zero => cases Nat.eq_zero_of_le_zero h0u; exact StepStar.refl _
      | succ k ih =>
        cases Nat.lt_or_eq_of_le h0u with
        | inr heq => rw [<- heq]; exact StepStar.refl _
        | inl hlt =>
          exact StepStar.tail (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_lt hu)) (E.step_ok k hu)
    exact (closedBlocked_stepStar (exec_cfgAt_reachable E (Nat.le_trans h0f htf)) hstar hcb0).1
  refine lemma6_2_consistentModCompaction E htf Q tSnap (fun A PhiA hA => ?_)
  have hs := hsnap A PhiA hA
  refine And.intro hs.2.2.1 (And.intro hs.2.2.2 (And.intro ?_ ?_))
  . intro u hsu hutf
    exact ((hcb_ge u (Nat.le_trans hs.2.1 hsu) (Nat.le_trans hutf htf)).1 A hs.1).1
  . intro u hsu hutf
    have hcbu := hcb_ge u (Nat.le_trans hs.2.1 hsu) (Nat.le_trans (Nat.le_of_lt hutf) htf)
    have hmsgs := (hcbu.1 A hs.1).2.2
    have hstep := E.step_ok u (Nat.lt_of_lt_of_le hutf htf)
    refine And.intro (fun y z o heq => ?_) (fun x o n heq => ?_)
    . rw [heq] at hstep; have hm := step_info_inv hstep; rw [hmsgs] at hm; cases hm
    . rw [heq] at hstep; have hm := step_release_inv hstep; rw [hmsgs] at hm; cases hm

/-- Mutual quiescence of an actor set `S` in `cfg`: no undelivered `app`/`info`/`release`
    messages sent by any member of `S` sit in the mailbox of any member of `S`. -/
def MutuallyQuiescent (cfg : Config) (S : List ActorId) : Prop :=
  forall B m, LMem B S -> LMem m (cfg.msgs B) ->
    match m with
    | .app (some x) _ => Not (LMem x.owner S)
    | .app none _ => True
    | .info y _ => Not (LMem y.owner S)
    | .release x _ => Not (LMem x.owner S)

/-- Lemma 6.3: on any `ClosedSet` containing `A` at a reachable configuration, `ClosedBlocked`
    holds iff every actor in `S` is idle, non-receptionist, and `S` is `MutuallyQuiescent`
    (which implies `OperTerminated cfg A`). -/
theorem lemma6_3_closed_characterization {cfg : Config} (hreach : Reachable cfg)
    {S : List ActorId} (hclosed : ClosedSet cfg S) {A : ActorId} (hA : LMem A S) :
    (ClosedBlocked cfg S <->
      ((forall B, LMem B S ->
        (Exists fun Phi => cfg.actors B = some (ActorState.mk ActorMode.idle Phi)) /\
        Not (LMem B cfg.rho)) /\ MutuallyQuiescent cfg S)) /\
    (((forall B, LMem B S ->
        (Exists fun Phi => cfg.actors B = some (ActorState.mk ActorMode.idle Phi)) /\
        Not (LMem B cfg.rho)) /\ MutuallyQuiescent cfg S) -> OperTerminated cfg A) := by
  have hiff : ClosedBlocked cfg S <->
      ((forall B, LMem B S ->
        (Exists fun Phi => cfg.actors B = some (ActorState.mk ActorMode.idle Phi)) /\
        Not (LMem B cfg.rho)) /\ MutuallyQuiescent cfg S) := by
    constructor
    . intro hcb
      refine And.intro (fun B hB => And.intro (hcb.1 B hB).1 (hcb.1 B hB).2.1) ?_
      intro B m hB hm; rw [(hcb.1 B hB).2.2] at hm; cases hm
    . intro h
      refine And.intro (fun B hB => ?_) hclosed
      have hBr := h.1 B hB; refine And.intro hBr.1 (And.intro hBr.2 ?_)
      cases hm0 : cfg.msgs B with
      | nil => rfl
      | cons m _ =>
        exfalso; have hm : LMem m (cfg.msgs B) := by rw [hm0]; exact List.Mem.head _
        have hmq := h.2 B m hB hm; have hl4 := lemma4_1_msg_unreleased_or_null hreach B m hm
        cases m with
        | app src _ =>
          cases src with
          | none => exact hBr.2 hl4
          | some x => exact hmq (hclosed B x hB (And.intro hl4.1 hl4.2.1) hl4.2.2)
        | info y _ | release y _ => exact hmq (hclosed B y hB (And.intro hl4.1 hl4.2.1) hl4.2.2)
  exact And.intro hiff (fun h => closedBlocked_implies_operTerminated hreach (hiff.2 h) hA)

end ConsistencyAndSafety
section SafetyAndLiveness

private theorem agreeModCompaction_sent_iff {Phi1 Phi2 : KnowledgeSet}
    (h : AgreeModCompaction Phi1 Phi2) (x : Refob) (n : Nat) :
    Derives Phi1 (Fact.sent x n) <-> Derives Phi2 (Fact.sent x n) := by
  have hs := h.2.2.1 x
  have hno : hasAnySentB Phi1 x = false <-> hasAnySentB Phi2 x = false := by
    rw [hasAnySentB_eq_false_iff, hasAnySentB_eq_false_iff]
    exact Iff.intro (fun f m hm => f m ((hs m).2 hm)) (fun f m hm => f m ((hs m).1 hm))
  exact Iff.intro
    (fun hd => match hd with
      | Or.inl hm => Or.inl ((hs n).1 hm)
      | Or.inr hz => Or.inr (And.intro hz.1 (hno.1 hz.2)))
    (fun hd => match hd with
      | Or.inl hm => Or.inl ((hs n).2 hm)
      | Or.inr hz => Or.inr (And.intro hz.1 (hno.2 hz.2)))

private theorem agreeModCompaction_recv_iff {Phi1 Phi2 : KnowledgeSet}
    (h : AgreeModCompaction Phi1 Phi2) {x : Refob}
    (hn1 : Not (LMem (Fact.released x) Phi1)) (hn2 : Not (LMem (Fact.released x) Phi2)) (n : Nat) :
    Derives Phi1 (Fact.received x n) <-> Derives Phi2 (Fact.received x n) := by
  have hr := (h.2.2.2 x hn1 hn2).2
  have hno : hasAnyRecvB Phi1 x = false <-> hasAnyRecvB Phi2 x = false := by
    rw [hasAnyRecvB_eq_false_iff, hasAnyRecvB_eq_false_iff]
    exact Iff.intro (fun f m hm => f m ((hr m).2 hm)) (fun f m hm => f m ((hr m).1 hm))
  exact Iff.intro
    (fun hd => match hd with
      | Or.inl hm => Or.inl ((hr n).1 hm)
      | Or.inr hz => Or.inr (And.intro hz.1 (hno.1 hz.2)))
    (fun hd => match hd with
      | Or.inl hm => Or.inl ((hr n).2 hm)
      | Or.inr hz => Or.inr (And.intro hz.1 (hno.2 hz.2)))

/-- Theorem 6.7: any snapshot set `Q` that is `ConsistentModCompactionAt cfg Q` over a
    `ClosedBlocked` set `S` at a reachable configuration `cfg` is `Finalized`. -/
theorem theorem6_7_consistent_finalized {cfg : Config} (hreach : Reachable cfg)
    {S : List ActorId} (hcb : ClosedBlocked cfg S) (Q : SnapshotMap)
    (hcons : ConsistentModCompactionAt cfg Q) (hdom : forall A, LMem A Q.dom <-> LMem A S) :
    Finalized Q := by
  have hfull := reachable_fullCfgInv hreach; have hinv := hfull.cfgInv
  have hchain_unrel : forall B x, LMem B Q.dom -> x.target = B -> SnapChain Q x -> UnreleasedInCfg cfg x := by
    intro B x _ hxt hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiQB h3 =>
    cases hcons x.target PhiQB h3.1 with | intro PhiCB hCB =>
    have hp := compactionStar_preserves_unrel_created hCB.2.1 h3.2.2.1 h3.2.2.2.1
    have hl42 := lemma4_2_stored_unreleased hreach hCB.1 hp.1 hp.2
    have hsteps : forall a as, UnreleasedInCfg cfg a -> SnapChainSteps Q a as ->
        UnreleasedInCfg cfg (chainEnd a as) := by
      intro a as ha hst; induction hst with
      | nil _ => exact ha
      | @cons a0 b0 _ hstep hnr _ ih =>
        apply ih; cases hstep.2 with | intro PhiQA hQA => cases hcons a0.owner PhiQA hQA.1 with | intro PhiCA hCA =>
        have hcuC := ((compactionStar_agreeModCompaction hCA.2.1).2.1 a0 b0).1 hQA.2
        refine And.intro (hinv.facts_createdUsing a0.owner _ a0 b0 hCA.1 hcuC).2.1 (fun hrel => ?_)
        cases hnr with | intro PhiQB0 hQB0 => cases hcons b0.target PhiQB0 hQB0.1 with | intro PhiCB0 hCB0 =>
        exact hQB0.2 (compactionStar_mem_subset hCB0.2.1
          ((hfull.createdUsing_lifecycle a0.owner _ a0 b0 hCA.1 hcuC).2.2.1 _ hCB0.1 hrel))
    rw [<- h3.2.2.2.2.2]; exact hsteps x1 xs (And.intro hl42.1 hl42.2.1) h3.2.2.2.2.1
  intro B x hB hxt hch
  have hux := hchain_unrel B x hB hxt hch; have hBS := (hdom B).1 hB
  have hownS := hcb.2 B x hBS hux hxt; have hownQ := (hdom x.owner).2 hownS
  cases SnapshotMap.mem_dom_exists hownQ with | intro PhiQA hQA =>
  cases SnapshotMap.mem_dom_exists hB with | intro PhiQB hQB =>
  cases hcons x.owner PhiQA hQA with | intro PhiCA hCA => cases hcons B PhiQB hQB with | intro PhiCB hCB =>
  have hbA := hcb.1 x.owner hownS; have hbB := hcb.1 B hBS
  have hnd : Not (LMem x cfg.deactivatedRefs) := fun hd => by
    cases hfull.deact_unrel_has_release x hd hux.2 (by rw [hxt, hCB.1]; rfl) with | intro _ hm =>
    rw [hxt, hbB.2.2] at hm; cases hm
  have hactC : LMem (Fact.active x) PhiCA := by
    by_cases ha : LMem (Fact.active x) PhiCA
    . exact ha
    . exfalso; cases hfull.pending_has_app x _ hux.1 hnd hCA.1 ha with | intro _ hs =>
      cases hs with | intro _ hrs => rw [hbA.2.2] at hrs; cases hrs.1
  have hactQ := ((compactionStar_agreeModCompaction hCA.2.1).1 x).2 hactC
  have hbal := hinv.count_balance x hux.1 (by rw [hCA.1]; rfl) (by rw [hxt, hCB.1]; rfl)
  rw [hxt, hbB.2.2] at hbal
  have hcnt0 : countAlong x [] = 0 := rfl; rw [hcnt0, Nat.zero_add] at hbal
  have hsentQ := (agreeModCompaction_sent_iff (compactionStar_agreeModCompaction hCA.2.1) x (cfg.sentCnt x)).2
    ((hinv.sent_eq_cnt x.owner _ x hCA.1 hux.1 rfl hnd (cfg.sentCnt x)).2 rfl)
  have hrecvQ := (agreeModCompaction_recv_iff (compactionStar_agreeModCompaction hCB.2.1)
    (fun hr => hux.2 (hCB.2.2 x hr)) (fun hr => hux.2 (hinv.facts_released B _ x hCB.1 hr).1) (cfg.sentCnt x)).2
    ((hinv.recv_eq_cnt B _ x hCB.1 hux.1 hxt hux.2 (cfg.sentCnt x)).2 hbal.symm)
  exact And.intro hownQ (Exists.intro PhiQA (Exists.intro PhiQB (Exists.intro (cfg.sentCnt x)
    (And.intro hQA (And.intro (by rw [hxt]; exact hQB) (And.intro hactQ (And.intro hsentQ hrecvQ)))))))

private theorem exec_snap_not_chi (E : Exec) {Q : SnapshotMap} {tSnap : ActorId -> Nat} {tf : Nat}
    (htf : tf <= E.len)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    {A : ActorId} (hA : LMem A Q.dom) {u : Nat} (hu : u <= E.len) :
    Not (LMem A (E.cfgAt u).chi) := by
  cases SnapshotMap.mem_dom_exists hA with | intro PhiA hPhiA =>
  have hs := hrec A PhiA hPhiA
  have htA : tSnap A < E.len := Nat.lt_of_lt_of_le hs.1 htf
  have hstep := E.step_ok (tSnap A) htA
  rw [hs.2] at hstep
  have hact := (step_snapshot_inv hstep).1
  have his : ((E.cfgAt (tSnap A)).actors A).isSome = true := by rw [hact]; rfl
  cases Nat.le_total (tSnap A) u with
  | inl hle => exact exec_actors_not_chi E hle hu his
  | inr hle =>
    intro hchi
    exact (exec_cfgInv E (Nat.le_of_lt htA)).disjoint_chi A his
      (exec_chi_mono E hle (Nat.le_of_lt htA) A hchi)

private theorem step_idle_no_sentDelta_deact {cfg cfg' : Config} {ev : Event} {A : ActorId}
    {Phi : KnowledgeSet} (hA : cfg.actors A = some (ActorState.mk ActorMode.idle Phi))
    (hs : Step cfg ev cfg') :
    (forall x, x.owner = A -> stepSentDelta x ev = 0) /\
    (forall x, x.owner = A -> LMem x cfg'.deactivatedRefs -> LMem x cfg.deactivatedRefs) := by
  refine And.intro (fun x hxo => ?_) (fun x hxo hmem => ?_)
  . cases hs with
    | @send x0 _ _ sender _ _ _ hact hx0o _ _ _ _ _ _ _ =>
      have hne : Not (x = x0) := fun h => by rw [h, hx0o] at hxo; rw [<- hxo, hact] at hA; cases hA
      dsimp only [stepSentDelta]; simp [beq_false_of_ne hne]
    | @sendInfo y0 _ sender _ _ _ hact hy0o _ _ _ _ =>
      have hne : Not (x = y0) := fun h => by rw [h, hy0o] at hxo; rw [<- hxo, hact] at hA; cases hA
      dsimp only [stepSentDelta]; simp [beq_false_of_ne hne]
    | spawn | receive | idle | info | sendRelease | release | compaction | snapshot
    | inMsg | outMsg | releaseOut | infoOut => rfl
  . cases hs with
    | @sendRelease x0 sender _ _ _ hact hx0o _ _ _ _ =>
      dsimp only [sendReleaseCfg] at hmem
      cases hmem with
      | head => rw [hx0o] at hxo; rw [<- hxo, hact] at hA; cases hA
      | tail _ ht => exact ht
    | spawn | send | receive | idle | sendInfo | info | release | compaction | snapshot
    | inMsg | outMsg | releaseOut | infoOut => exact hmem

private theorem exec_idle_interval_no_send_deact (E : Exec) {A : ActorId} {t1 t2 : Nat}
    (h12 : t1 <= t2) (h2 : t2 <= E.len)
    (hidle : forall u, t1 <= u -> u < t2 -> Exists fun Phi =>
      (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle Phi)) :
    (forall x, x.owner = A -> (E.cfgAt t2).sentCnt x = (E.cfgAt t1).sentCnt x) /\
    (forall x, x.owner = A -> Not (LMem x (E.cfgAt t1).deactivatedRefs) ->
      Not (LMem x (E.cfgAt t2).deactivatedRefs)) := by
  induction t2 with
  | zero => cases Nat.eq_zero_of_le_zero h12; exact And.intro (fun _ _ => rfl) (fun _ _ h => h)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inr heq => rw [<- heq]; exact And.intro (fun _ _ => rfl) (fun _ _ h => h)
    | inl hlt =>
      have h1k := Nat.lt_succ_iff.1 hlt
      have hk := ih h1k (Nat.le_of_lt h2) (fun u hu1 hu2 => hidle u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self k)))
      cases hidle k h1k (Nat.lt_succ_self k) with | intro PhiK hAK =>
      have hstep := E.step_ok k h2
      have hst := step_idle_no_sentDelta_deact hAK hstep
      exact And.intro (fun x hxo => by rw [step_sentCnt_eq hstep x, hk.1 x hxo, hst.1 x hxo, Nat.add_zero])
        (fun x hxo hnd hmem => hk.2 x hxo hnd (hst.2 x hxo hmem))

/-- Inductive invariant of Theorem 6.8 up to time `t <= tf`: every actor in `Q` whose snapshot
    was taken strictly before `u <= t` has `SnapChain` for all unreleased incoming refobs and is
    `Blocked` at time `u`. -/
def Thm68Inv (E : Exec) (Q : SnapshotMap) (tSnap : ActorId -> Nat) (t : Nat) : Prop :=
  forall u, u <= t -> forall B, LMem B Q.dom -> tSnap B < u ->
    (forall x, UnreleasedInCfg (E.cfgAt u) x -> x.target = B -> SnapChain Q x) /\
    Blocked (E.cfgAt u) B

/-- Lemma 6.9: under `Thm68Inv` at snapshot time `t = tSnap B`, if `Q |- Chain(x)` then `x` is
    not deactivated and has no undelivered messages along `x` at `t` (and throughout `[t, tSnap A]`
    when `t < tSnap A`, with `sentCnt x` frozen on `[t, tSnap A]`). -/
theorem lemma6_9_no_msgs_along_chain (E : Exec) {tf t : Nat} (htf : tf <= E.len) (ht : t < tf)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) (hinv68 : Thm68Inv E Q tSnap t)
    {B : ActorId} (hB : LMem B Q.dom) (htB : tSnap B = t)
    {x : Refob} (hxt : x.target = B) (hch : SnapChain Q x) :
    Not (LMem x (E.cfgAt t).deactivatedRefs) /\
    Not (LMem x (E.cfgAt t).releasedRefs) /\
    countAlong x ((E.cfgAt t).msgs B) = 0 /\
    (t < tSnap x.owner ->
      forall u, t <= u -> u <= tSnap x.owner ->
        Not (LMem x (E.cfgAt u).deactivatedRefs) /\
        countAlong x ((E.cfgAt u).msgs B) = 0 /\
        (E.cfgAt u).sentCnt x = (E.cfgAt (tSnap x.owner)).sentCnt x) := by
  have hrel := hfin B x hB hxt hch
  cases hrel.2 with | intro PhiA h1 => cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
  have hsA := hrec x.owner PhiA hn.1; have hsB := hrec B PhiB (by rw [<- hxt]; exact hn.2.1)
  have htA_len := Nat.lt_of_lt_of_le hsA.1 htf; have ht_len := Nat.lt_of_lt_of_le ht htf
  have hstepA := E.step_ok (tSnap x.owner) htA_len; rw [hsA.2] at hstepA
  have hactA := (step_snapshot_inv hstepA).1
  have hstepB' : Step (E.cfgAt t) (Event.snapshot B PhiB) (E.cfgAt (t + 1)) := by
    have h0 := E.step_ok (tSnap B) (Nat.lt_of_lt_of_le hsB.1 htf); rw [hsB.2] at h0; rw [<- htB]; exact h0
  have hactB := (step_snapshot_inv hstepB').1; have hinvA := exec_cfgInv E (Nat.le_of_lt htA_len)
  have hfaA := hinvA.facts_active x.owner _ x hactA hn.2.2.1
  have hsentA : n = (E.cfgAt (tSnap x.owner)).sentCnt x :=
    (hinvA.sent_eq_cnt x.owner _ x hactA hfaA.1 hfaA.2.2 hfaA.2.1 n).1 hn.2.2.2.1
  have hrecvB_of_nr : Not (LMem x (E.cfgAt t).releasedRefs) -> (E.cfgAt t).recvCnt x = n := fun hnrB => by
    by_cases hcreB : LMem x (E.cfgAt t).createdRefs
    . exact ((exec_cfgInv E (Nat.le_of_lt ht_len)).recv_eq_cnt B _ x hactB hcreB hxt hnrB n).1
        hn.2.2.2.2 |>.symm
    . rw [(exec_fullCfgInv E (Nat.le_of_lt ht_len)).fresh_counts x hcreB |>.2]
      cases hn.2.2.2.2 with
      | inl hm => exact absurd ((exec_cfgInv E (Nat.le_of_lt ht_len)).facts_recv B _ x n hactB hm).1 hcreB
      | inr hz => exact hz.1.symm
  cases Nat.lt_or_ge t (tSnap x.owner) with
  | inl hlt =>
    have hnd_u : forall u, t <= u -> u <= tSnap x.owner -> Not (LMem x (E.cfgAt u).deactivatedRefs) :=
      fun u _ huA hd => hfaA.2.1 (exec_deactivatedRefs_mono E huA (Nat.le_of_lt htA_len) x hd)
    have hnr_t : Not (LMem x (E.cfgAt t).releasedRefs) := fun hr =>
      hnd_u t (Nat.le_refl t) (Nat.le_of_lt hlt) ((exec_cfgInv E (Nat.le_of_lt ht_len)).rel_subset_deact x hr)
    have hrecvt := hrecvB_of_nr hnr_t
    have hprop_u : forall u, t <= u -> u <= tSnap x.owner -> Not (LMem x (E.cfgAt u).deactivatedRefs) /\
        countAlong x ((E.cfgAt u).msgs B) = 0 /\ (E.cfgAt u).sentCnt x = (E.cfgAt (tSnap x.owner)).sentCnt x := by
      intro u htu huA; have hu_len := Nat.le_trans huA (Nat.le_of_lt htA_len)
      have hsent_le := exec_sentCnt_mono E huA (Nat.le_of_lt htA_len) x
      have hrecv_le := exec_recvCnt_mono E htu hu_len x
      by_cases hcreu : LMem x (E.cfgAt u).createdRefs
      . have hown_some : ((E.cfgAt u).actors x.owner).isSome = true := by
          cases (exec_cfgInv E hu_len).refs_endpoints x hcreu with | intro ho _ =>
          cases ho with
          | inl his => exact his
          | inr hchi => exact absurd hchi (exec_snap_not_chi E htf hrec hrel.1 hu_len)
        have hbal := (exec_cfgInv E hu_len).count_balance x hcreu hown_some
          (by rw [hxt]; exact exec_actors_some_mono E htu hu_len B (by rw [hactB]; rfl))
        rw [hxt] at hbal; exact And.intro (hnd_u u htu huA) (And.intro (by omega) (by omega))
      . have hcnt0 := countAlong_fresh_eq_zero (exec_cfgInv E hu_len) hcreu B
        have hf0 := (exec_fullCfgInv E hu_len).fresh_counts x hcreu; rw [hf0.2] at hrecv_le
        exact And.intro (hnd_u u htu huA) (And.intro hcnt0 (by rw [hf0.1, <- hsentA, <- hrecvt]; omega))
    have hp0 := hprop_u t (Nat.le_refl t) (Nat.le_of_lt hlt)
    exact And.intro hp0.1 (And.intro hnr_t (And.intro hp0.2.1 (fun _ u htu huA => hprop_u u htu huA)))
  | inr hge =>
    have hidle : forall u, tSnap x.owner <= u -> u < t -> Exists fun Phi =>
        (E.cfgAt u).actors x.owner = some (ActorState.mk ActorMode.idle Phi) := fun u hAu hut => by
      cases Nat.lt_or_eq_of_le hAu with
      | inr heq => rw [<- heq]; exact Exists.intro PhiA hactA
      | inl hlt => exact (hinv68 u (Nat.le_of_lt hut) x.owner hrel.1 hlt).2.1
    have hno := exec_idle_interval_no_send_deact E hge (Nat.le_of_lt ht_len) hidle
    have hnd_t := hno.2 x rfl hfaA.2.1
    have hnr_t : Not (LMem x (E.cfgAt t).releasedRefs) := fun hr =>
      hnd_t ((exec_cfgInv E (Nat.le_of_lt ht_len)).rel_subset_deact x hr)
    have hbal := (exec_cfgInv E (Nat.le_of_lt ht_len)).count_balance x
      (exec_createdRefs_mono E hge (Nat.le_of_lt ht_len) x hfaA.1)
      (exec_actors_some_mono E hge (Nat.le_of_lt ht_len) x.owner (by rw [hactA]; rfl)) (by rw [hxt, hactB]; rfl)
    rw [hxt, hno.1 x rfl, <- hsentA, hrecvB_of_nr hnr_t] at hbal
    exact And.intro hnd_t (And.intro hnr_t (And.intro (by omega) (fun hlt => absurd hlt (Nat.not_lt_of_ge hge))))

private theorem step_createdUsing_fwd {cfg cfg' : Config} {ev : Event} {A : ActorId} {st : ActorState}
    {a b : Refob} (hinv : CfgInv cfg) (hs : Step cfg ev cfg')
    (hA : cfg.actors A = some st) (hcu : LMem (Fact.createdUsing a b) st.ks)
    (hcnt : cfg'.sentCnt a = cfg.sentCnt a) :
    Exists fun st' => cfg'.actors A = some st' /\ LMem (Fact.createdUsing a b) st'.ks := by
  cases hs with
  | @spawn _ _ parent child Phi hact hc _ _ _ =>
    have hnc : Not (A = child) := fun h => by subst h; exact hc (hinv.actors_used _ _ hA)
    dsimp only [spawnCfg]; rw [fnUpdate_ne _ hnc]
    by_cases hp : A = parent
    . rw [hp, hact, Option.some.injEq] at hA; subst st; rw [hp, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (List.Mem.tail _ hcu))
    . rw [fnUpdate_ne _ hp]; exact Exists.intro st (And.intro hA hcu)
  | @send x ys zToks sender tgt cs Phi hact _ _ _ _ _ _ _ _ =>
    dsimp only [sendCfg]
    by_cases hsA : A = sender
    . rw [hsA, hact, Option.some.injEq] at hA; subst st; rw [hsA, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (List.mem_append.2 (Or.inr
        ((mem_incSent_non_sent (hinv.func_sent sender _ hact) (fun _ h => by cases h)).2 hcu))))
    . rw [fnUpdate_ne _ hsA]; exact Exists.intro st (And.intro hA hcu)
  | @receive src actor refs Phi hact _ =>
    dsimp only [receiveCfg]
    by_cases ha : A = actor
    . rw [ha, hact, Option.some.injEq] at hA; subst st; rw [ha, fnUpdate_same]
      refine Exists.intro _ (And.intro rfl (List.mem_append.2 (Or.inr ?_)))
      cases src with
      | none => exact hcu
      | some w => exact (mem_incRecv_non_recv (hinv.func_recv actor _ hact) (fun _ h => by cases h)).2 hcu
    . rw [fnUpdate_ne _ ha]; exact Exists.intro st (And.intro hA hcu)
  | @idle actor Phi hact =>
    dsimp only [idleCfg]
    by_cases ha : A = actor
    . rw [ha, hact, Option.some.injEq] at hA; subst st; rw [ha, fnUpdate_same]; exact Exists.intro _ (And.intro rfl hcu)
    . rw [fnUpdate_ne _ ha]; exact Exists.intro st (And.intro hA hcu)
  | @sendInfo y z sender _ _ Phi hact _ _ _ _ _ =>
    dsimp only [sendInfoCfg]
    by_cases hsA : A = sender
    . rw [hsA, hact, Option.some.injEq] at hA; subst st; rw [hsA, fnUpdate_same]
      have hne : Not (y = a /\ z = b) := fun h => by
        dsimp only [sendInfoCfg, msAdd] at hcnt; rw [h.1] at hcnt; simp only [ite_true] at hcnt; omega
      have hf : FunctionalSent (stripCreatedUsing y z Phi) := fun w n1 n2 h1 h2 =>
        hinv.func_sent sender _ hact w n1 n2 (mem_stripCreatedUsing_iff.1 h1).1 (mem_stripCreatedUsing_iff.1 h2).1
      exact Exists.intro _ (And.intro rfl ((mem_incSent_non_sent hf (fun _ h => by cases h)).2
        (mem_stripCreatedUsing_iff.2 (And.intro hcu (fun heq => hne (And.intro
          (Fact.createdUsing.inj heq).1.symm (Fact.createdUsing.inj heq).2.symm))))))
    . rw [fnUpdate_ne _ hsA]; exact Exists.intro st (And.intro hA hcu)
  | @info y z _ tgt Phi hact _ _ _ _ =>
    dsimp only [infoCfg]
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA; subst st; rw [ht, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (List.Mem.tail _
        ((mem_incRecv_non_recv (hinv.func_recv tgt _ hact) (fun _ h => by cases h)).2 hcu)))
    . rw [fnUpdate_ne _ ht]; exact Exists.intro st (And.intro hA hcu)
  | @sendRelease x0 sender _ _ Phi hact _ _ _ _ _ =>
    dsimp only [sendReleaseCfg]
    by_cases hsA : A = sender
    . rw [hsA, hact, Option.some.injEq] at hA; subst st; rw [hsA, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (mem_stripActiveAndSent_iff.2
        (And.intro hcu (And.intro (fun h => by cases h) (fun _ h => by cases h)))))
    . rw [fnUpdate_ne _ hsA]; exact Exists.intro st (And.intro hA hcu)
  | @release x0 _ tgt _ Phi hact _ _ _ _ =>
    dsimp only [releaseCfg]
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA; subst st; rw [ht, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (List.Mem.tail _ hcu))
    . rw [fnUpdate_ne _ ht]; exact Exists.intro st (And.intro hA hcu)
  | @compaction x0 _ tgt Phi hact _ _ _ _ =>
    dsimp only [compactionCfg]
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA; subst st; rw [ht, fnUpdate_same]
      exact Exists.intro _ (And.intro rfl (mem_stripCompacted_iff.2
        (And.intro hcu (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h) (fun _ h => by cases h))))))
    . rw [fnUpdate_ne _ ht]; exact Exists.intro st (And.intro hA hcu)
  | snapshot _ | inMsg _ _ _ _ _ _ | outMsg _ _ | releaseOut _ _ | infoOut _ _ =>
    exact Exists.intro st (And.intro hA hcu)

private theorem exec_createdUsing_fwd_of_sentCnt_eq (E : Exec) {A : ActorId} {a b : Refob}
    {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len)
    {st1 : ActorState} (hA1 : (E.cfgAt t1).actors A = some st1)
    (hcu1 : LMem (Fact.createdUsing a b) st1.ks)
    (hcnt : (E.cfgAt t2).sentCnt a = (E.cfgAt t1).sentCnt a) :
    Exists fun st2 => (E.cfgAt t2).actors A = some st2 /\ LMem (Fact.createdUsing a b) st2.ks := by
  induction t2 with
  | zero => cases Nat.eq_zero_of_le_zero h12; exact Exists.intro st1 (And.intro hA1 hcu1)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inr heq => rw [<- heq]; exact Exists.intro st1 (And.intro hA1 hcu1)
    | inl hlt =>
      have h1k := Nat.lt_succ_iff.1 hlt
      have hk_le := Nat.le_of_lt h2
      have hk1 := exec_sentCnt_mono E h1k hk_le a
      have hk2 := exec_sentCnt_mono E (Nat.le_succ k) h2 a
      have hcnt_k : (E.cfgAt k).sentCnt a = (E.cfgAt t1).sentCnt a :=
        Nat.le_antisymm (Nat.le_trans hk2 (Nat.le_of_eq hcnt)) hk1
      cases ih h1k hk_le hcnt_k with | intro stK hK =>
      exact step_createdUsing_fwd (exec_cfgInv E hk_le) (E.step_ok k h2) hK.1 hK.2 (by rw [hcnt, hcnt_k])

private theorem step_createdUsing_bwd_idle {cfg cfg' : Config} {ev : Event} {A : ActorId}
    {Phi : KnowledgeSet} {st' : ActorState} {a b : Refob} (hinv : CfgInv cfg) (hs : Step cfg ev cfg')
    (hA : cfg.actors A = some (ActorState.mk ActorMode.idle Phi))
    (hA' : cfg'.actors A = some st') (hcu : LMem (Fact.createdUsing a b) st'.ks) :
    LMem (Fact.createdUsing a b) Phi := by
  cases hs with
  | @spawn _ _ parent child _ hact hc _ _ _ =>
    dsimp only [spawnCfg] at hA'
    have hnc : Not (A = child) := fun h => by subst h; exact hc (hinv.actors_used _ _ hA)
    have hnp : Not (A = parent) := fun h => by rw [h, hact] at hA; cases hA
    rw [fnUpdate_ne _ hnc, fnUpdate_ne _ hnp, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @send _ _ _ sender _ _ _ hact _ _ _ _ _ _ _ _ =>
    dsimp only [sendCfg] at hA'
    have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @receive src actor refs Phi0 hact _ =>
    dsimp only [receiveCfg] at hA'
    by_cases ha : A = actor
    . rw [ha, hact, Option.some.injEq] at hA
      have heq : ActorState.mk ActorMode.idle Phi0 = ActorState.mk ActorMode.idle Phi := hA; cases heq
      rw [ha, fnUpdate_same, Option.some.injEq] at hA'; rw [<- hA'] at hcu
      simp only [LMem, List.mem_append, List.mem_map] at hcu
      cases hcu with
      | inl hl => cases hl with | intro _ h => cases h.2
      | inr hr => cases src with
        | none => exact hr
        | some w => exact (mem_incRecv_non_recv (hinv.func_recv actor _ hact) (fun _ h => by cases h)).1 hr
    . rw [fnUpdate_ne _ ha, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @idle actor _ hact =>
    dsimp only [idleCfg] at hA'
    have h : Not (A = actor) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @sendInfo _ _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendInfoCfg] at hA'
    have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @info y _ _ tgt Phi0 hact _ _ _ _ =>
    dsimp only [infoCfg] at hA'
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA
      have heq : ActorState.mk ActorMode.idle Phi0 = ActorState.mk ActorMode.idle Phi := hA; cases heq
      rw [ht, fnUpdate_same, Option.some.injEq] at hA'; rw [<- hA'] at hcu
      cases hcu with
      | tail _ hinc => exact (mem_incRecv_non_recv (hinv.func_recv tgt _ hact) (fun _ h => by cases h)).1 hinc
    . rw [fnUpdate_ne _ ht, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @sendRelease _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendReleaseCfg] at hA'
    have h : Not (A = sender) := fun e => by rw [e, hact] at hA; cases hA
    rw [fnUpdate_ne _ h, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @release _ _ tgt _ Phi0 hact _ _ _ _ =>
    dsimp only [releaseCfg] at hA'
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA
      have heq : ActorState.mk ActorMode.idle Phi0 = ActorState.mk ActorMode.idle Phi := hA; cases heq
      rw [ht, fnUpdate_same, Option.some.injEq] at hA'; rw [<- hA'] at hcu
      cases hcu with | tail _ h => exact h
    . rw [fnUpdate_ne _ ht, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | @compaction _ _ tgt Phi0 hact _ _ _ _ =>
    dsimp only [compactionCfg] at hA'
    by_cases ht : A = tgt
    . rw [ht, hact, Option.some.injEq] at hA
      have heq : ActorState.mk ActorMode.idle Phi0 = ActorState.mk ActorMode.idle Phi := hA; cases heq
      rw [ht, fnUpdate_same, Option.some.injEq] at hA'; rw [<- hA'] at hcu
      exact (mem_stripCompacted_iff.1 hcu).1
    . rw [fnUpdate_ne _ ht, hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | snapshot _ | releaseOut _ _ | infoOut _ _ =>
    rw [hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu
  | inMsg _ _ _ _ _ _ | outMsg _ _ =>
    change cfg.actors A = some st' at hA'; rw [hA, Option.some.injEq] at hA'; rw [<- hA'] at hcu; exact hcu

private theorem exec_createdUsing_bwd_of_idle (E : Exec) {A : ActorId} {a b : Refob}
    {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len)
    (hidle : forall u, t1 <= u -> u < t2 -> Exists fun Phi =>
      (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle Phi))
    {Phi1 : KnowledgeSet} (hA1 : (E.cfgAt t1).actors A = some (ActorState.mk ActorMode.idle Phi1))
    {st2 : ActorState} (hA2 : (E.cfgAt t2).actors A = some st2)
    (hcu2 : LMem (Fact.createdUsing a b) st2.ks) :
    LMem (Fact.createdUsing a b) Phi1 := by
  induction t2 generalizing st2 with
  | zero => cases Nat.eq_zero_of_le_zero h12; rw [hA1, Option.some.injEq] at hA2; rw [<- hA2] at hcu2; exact hcu2
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inr heq => rw [<- heq] at hA2; rw [hA1, Option.some.injEq] at hA2; rw [<- hA2] at hcu2; exact hcu2
    | inl hlt =>
      have h1k := Nat.lt_succ_iff.1 hlt
      cases hidle k h1k (Nat.lt_succ_self k) with | intro PhiK hAK =>
      have hcuK := step_createdUsing_bwd_idle (exec_cfgInv E (Nat.le_of_lt h2)) (E.step_ok k h2) hAK hA2 hcu2
      exact ih h1k (Nat.le_of_lt h2)
        (fun u hu1 hu2 => hidle u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self k))) hAK hcuK

/-- Lemma 6.10: under `Thm68Inv` at snapshot time `t = tSnap B`, every operational chain
    `ChainTo (E.cfgAt t) x` to `B` induces `SnapChain Q x`. -/
theorem lemma6_10_chain_to_snapChain (E : Exec) {tf t : Nat} (htf : tf <= E.len) (ht : t < tf)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) (hinv68 : Thm68Inv E Q tSnap t)
    {B : ActorId} (hB : LMem B Q.dom) (htB : tSnap B = t)
    {x : Refob} (hxt : x.target = B) (hch : ChainTo (E.cfgAt t) x) :
    SnapChain Q x := by
  have ht_len : t < E.len := Nat.lt_of_lt_of_le ht htf
  cases SnapshotMap.mem_dom_exists hB with | intro PhiB hQB =>
  have hsB := hrec B PhiB hQB
  have hstepB' : Step (E.cfgAt t) (Event.snapshot B PhiB) (E.cfgAt (t + 1)) := by
    have h0 := E.step_ok (tSnap B) (Nat.lt_of_lt_of_le hsB.1 htf)
    rw [hsB.2] at h0; rw [<- htB]; exact h0
  have hactB := (step_snapshot_inv hstepB').1
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 =>
  have hx1t : x1.target = B := by
    rw [chainSteps_target_eq (exec_cfgInv E (Nat.le_of_lt ht_len)) h2.1.2.2, h2.2, hxt]
  have hx1_snap : SnapChain Q x1 := by
    cases h2.1.2.1 with | intro st hst =>
    rw [hx1t, hactB, Option.some.injEq] at hst
    have hcre : LMem (Fact.created x1) PhiB := by
      cases hst with | intro hst1 hst2 => rw [<- hst1] at hst2; exact hst2
    have hnr : Not (LMem (Fact.released x1) PhiB) := fun hr =>
      h2.1.1.2 ((exec_cfgInv E (Nat.le_of_lt ht_len)).facts_released B _ x1 hactB hr).1
    exact snapChain_singleton (by rw [hx1t]; exact hQB) hcre hnr
  have hwalk : forall a as, SnapChain Q a -> UnreleasedInCfg (E.cfgAt t) a -> a.target = B ->
      ChainSteps (E.cfgAt t) a as -> SnapChain Q (chainEnd a as) := by
    intro a as ha_ch hau hat hst
    induction hst with
    | nil _ => exact ha_ch
    | @cons a0 b0 bs0 hbu hab hbs ih =>
      have hbt : b0.target = B := by
        rw [<- chainStep_target_eq (exec_cfgInv E (Nat.le_of_lt ht_len)) hab]; exact hat
      apply ih _ hbu hbt
      have hl69 := lemma6_9_no_msgs_along_chain E htf ht Q tSnap hrec hfin hinv68 hB htB hat ha_ch
      have hrel := hfin B a0 hB hat ha_ch
      cases SnapshotMap.mem_dom_exists hrel.1 with | intro PhiA0 hQA0 =>
      have hsA0 := hrec a0.owner PhiA0 hQA0
      have htA0_len : tSnap a0.owner < E.len := Nat.lt_of_lt_of_le hsA0.1 htf
      have hstepA0 := E.step_ok (tSnap a0.owner) htA0_len; rw [hsA0.2] at hstepA0
      have hactA0 := (step_snapshot_inv hstepA0).1
      have hcu_t : Exists fun st => (E.cfgAt t).actors a0.owner = some st /\
          LMem (Fact.createdUsing a0 b0) st.ks := by
        cases hab with
        | inr hm =>
          rw [hbt] at hm
          have hpos := countAlong_pos_of_mem (x := a0) hm (by simp [isAppOrInfoAlongB])
          rw [hl69.2.2.1] at hpos; cases hpos
        | inl hcu =>
          cases hcu with | intro C hC => cases hC with | intro st hst =>
          have hfc := (exec_cfgInv E (Nat.le_of_lt ht_len)).facts_createdUsing C st a0 b0 hst.1 hst.2
          rw [hfc.2.2.1]; exact Exists.intro st hst
      cases hcu_t with | intro st0 hst0 =>
      have hcu_snap : LMem (Fact.createdUsing a0 b0) PhiA0 := by
        cases Nat.lt_trichotomy t (tSnap a0.owner) with
        | inl hlt =>
          have hcnt_eq := (hl69.2.2.2 hlt t (Nat.le_refl t) (Nat.le_of_lt hlt)).2.2
          cases exec_createdUsing_fwd_of_sentCnt_eq E (Nat.le_of_lt hlt) (Nat.le_of_lt htA0_len)
            hst0.1 hst0.2 hcnt_eq.symm with | intro stA hstA =>
          rw [hactA0, Option.some.injEq] at hstA
          cases hstA with | intro hstA1 hstA2 => rw [<- hstA1] at hstA2; exact hstA2
        | inr hge =>
          cases hge with
          | inl heq =>
            rw [<- heq] at hactA0; rw [hactA0, Option.some.injEq] at hst0
            cases hst0 with | intro hst01 hst02 => rw [<- hst01] at hst02; exact hst02
          | inr hgt =>
            have hidle : forall u, tSnap a0.owner <= u -> u < t -> Exists fun Phi =>
                (E.cfgAt u).actors a0.owner = some (ActorState.mk ActorMode.idle Phi) := by
              intro u hAu hut
              cases Nat.lt_or_eq_of_le hAu with
              | inr heq => rw [<- heq]; exact Exists.intro PhiA0 hactA0
              | inl hlt => exact (hinv68 u (Nat.le_of_lt hut) a0.owner hrel.1 hlt).2.1
            exact exec_createdUsing_bwd_of_idle E (Nat.le_of_lt hgt) (Nat.le_of_lt ht_len)
              hidle hactA0 hst0.1 hst0.2
      have hnr_b0 : Not (LMem (Fact.released b0) PhiB) := fun hr =>
        hbu.2 ((exec_cfgInv E (Nat.le_of_lt ht_len)).facts_released B _ b0 hactB hr).1
      exact snapChain_extend ha_ch
        (And.intro (Eq.trans hat hbt.symm) (Exists.intro PhiA0 (And.intro hQA0 hcu_snap)))
        (Exists.intro PhiB (And.intro (by rw [hbt]; exact hQB) hnr_b0))
  rw [<- h2.2]
  exact hwalk x1 xs hx1_snap h2.1.1 hx1t h2.1.2.2

private theorem send_ref_createdUsing_spec_m3 {ys : List Refob} {zToks : List Token}
    {cs : List ActorId} {target : ActorId}
    (h1 : ys.length = zToks.length) (h2 : zToks.length = cs.length) {z : Refob}
    (hz : LMem z ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2))) :
    Exists fun y => Exists fun c =>
      LMem (y, c) (ys.zip cs) /\ z.owner = target /\ z.target = c /\
        LMem (Fact.createdUsing y z)
          ((ys.zip ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2))).map
            (fun yz => Fact.createdUsing yz.1 yz.2)) := by
  induction ys generalizing zToks cs with
  | nil =>
    cases zToks with
    | nil => cases cs with | nil => cases hz | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons y ys' ih =>
    cases zToks with
    | nil => cases h1
    | cons t ts =>
      cases cs with
      | nil => cases h2
      | cons c cs' =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hz
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons]
        cases hz with
        | inl heq =>
          subst heq
          exact Exists.intro y (Exists.intro c
            (And.intro (Or.inl rfl) (And.intro rfl (And.intro rfl (Or.inl rfl)))))
        | inr htail =>
          cases ih (Nat.succ.inj h1) (Nat.succ.inj h2) htail with
          | intro y0 hy0 =>
            cases hy0 with | intro c0 hc0 =>
            exact Exists.intro y0 (Exists.intro c0
              (And.intro (Or.inr hc0.1) (And.intro hc0.2.1
                (And.intro hc0.2.2.1 (Or.inr hc0.2.2.2)))))

private theorem thm68_step_non_new_snap (E : Exec) {tf t : Nat} (htf : tf <= E.len) (ht : t < tf)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) (hinv68 : Thm68Inv E Q tSnap t)
    (hno_new : forall B, LMem B Q.dom -> Not (tSnap B = t))
    {cfg cfg' : Config} {ev : Event} (hcfg : cfg = E.cfgAt t) (hcfg' : cfg' = E.cfgAt (t + 1))
    (hs : Step cfg ev cfg') :
    forall B, LMem B Q.dom -> tSnap B < t + 1 ->
      (forall x, UnreleasedInCfg cfg' x -> x.target = B -> SnapChain Q x) /\ Blocked cfg' B := by
  have ht_len : t < E.len := Nat.lt_of_lt_of_le ht htf
  have hinv_t : CfgInv cfg := by rw [hcfg]; exact exec_cfgInv E (Nat.le_of_lt ht_len)
  have hfull_t : FullCfgInv cfg := by rw [hcfg]; exact exec_fullCfgInv E (Nat.le_of_lt ht_len)
  have ih_t := hinv68 t (Nat.le_refl t)
  have hqt : forall B, LMem B Q.dom -> tSnap B < t + 1 -> tSnap B < t := fun B hB hlt => by
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
    | inl h => exact h
    | inr heq => exact absurd heq (hno_new B hB)
  have hnot_qt_of_busy : forall A Phi, cfg.actors A = some (ActorState.mk ActorMode.busy Phi) ->
      forall hA : LMem A Q.dom, t < tSnap A := by
    intro A Phi hact hA
    cases Nat.lt_trichotomy (tSnap A) t with
    | inl hlt =>
      cases ((ih_t A hA hlt).2.1) with | intro Phi0 h0 =>
      rw [<- hcfg] at h0; rw [h0] at hact; cases hact
    | inr hge =>
      cases hge with
      | inl heq => exact absurd heq (hno_new A hA)
      | inr hgt => exact hgt
  have hblocked_no_msg : forall A, LMem A Q.dom -> tSnap A < t -> cfg.msgs A = [] := fun A hA hlt => by
    rw [hcfg]; exact (ih_t A hA hlt).2.2.2
  have hblocked_no_rho : forall A, LMem A Q.dom -> tSnap A < t -> Not (LMem A cfg.rho) := fun A hA hlt => by
    rw [hcfg]; exact (ih_t A hA hlt).2.2.1
  have hchain_t : forall B x, LMem B Q.dom -> tSnap B < t -> UnreleasedInCfg cfg x -> x.target = B ->
      SnapChain Q x := fun B x hB hlt hun hxt =>
    (ih_t B hB hlt).1 x (by rw [<- hcfg]; exact hun) hxt
  have hsend_guard : forall sender Phi w, cfg.actors sender = some (ActorState.mk ActorMode.busy Phi) ->
      w.owner = sender -> LMem (Fact.active w) Phi -> LMem w.target Q.dom -> tSnap w.target < t ->
      Exists fun PhiA => Exists fun n =>
        Q.get sender = some PhiA /\ t < tSnap sender /\
        (E.cfgAt (tSnap sender)).actors sender = some (ActorState.mk ActorMode.idle PhiA) /\
        n = (E.cfgAt (tSnap sender)).sentCnt w /\ n <= cfg.sentCnt w := by
    intro sender Phi w hact hwo hwa hwB htB
    have hfa := hinv_t.facts_active sender _ w hact hwa
    have hwun : UnreleasedInCfg cfg w := And.intro hfa.1 (fun h => hfa.2.1 (hinv_t.rel_subset_deact w h))
    have hch := hchain_t w.target w hwB htB hwun rfl
    have hrel := hfin w.target w hwB rfl hch
    rw [hwo] at hrel
    cases hrel.2 with | intro PhiA h1 => cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
    rw [hwo] at hn
    have hts : t < tSnap sender := hnot_qt_of_busy sender Phi hact hrel.1
    have hsA := hrec sender PhiA hn.1
    have hsB := hrec w.target PhiB hn.2.1
    have htA_len : tSnap sender < E.len := Nat.lt_of_lt_of_le hsA.1 htf
    have htB_len : tSnap w.target < E.len := Nat.lt_of_lt_of_le hsB.1 htf
    have hstepA := E.step_ok (tSnap sender) htA_len; rw [hsA.2] at hstepA
    have hactA := (step_snapshot_inv hstepA).1
    have hstepB := E.step_ok (tSnap w.target) htB_len; rw [hsB.2] at hstepB
    have hactB := (step_snapshot_inv hstepB).1
    have hfaA := (exec_cfgInv E (Nat.le_of_lt htA_len)).facts_active sender _ w hactA hn.2.2.1
    have hsentA : n = (E.cfgAt (tSnap sender)).sentCnt w :=
      ((exec_cfgInv E (Nat.le_of_lt htA_len)).sent_eq_cnt sender _ w hactA hfaA.1 hfaA.2.2 hfaA.2.1 n).1
        hn.2.2.2.1
    have hnrB : Not (LMem w (E.cfgAt (tSnap w.target)).releasedRefs) := fun hr =>
      hwun.2 (by rw [hcfg]; exact exec_releasedRefs_mono E (Nat.le_of_lt htB) (Nat.le_of_lt ht_len) w hr)
    have hrecvB : n = (E.cfgAt (tSnap w.target)).recvCnt w := by
      by_cases hcreB : LMem w (E.cfgAt (tSnap w.target)).createdRefs
      . exact ((exec_cfgInv E (Nat.le_of_lt htB_len)).recv_eq_cnt w.target _ w hactB hcreB rfl hnrB n).1
          hn.2.2.2.2
      . rw [((exec_fullCfgInv E (Nat.le_of_lt htB_len)).fresh_counts w hcreB).2]
        cases hn.2.2.2.2 with
        | inl hm => exact absurd ((exec_cfgInv E (Nat.le_of_lt htB_len)).facts_recv w.target _ w n hactB hm).1 hcreB
        | inr hz => exact hz.1
    have hrecv_le : (E.cfgAt (tSnap w.target)).recvCnt w <= cfg.recvCnt w := by
      rw [hcfg]; exact exec_recvCnt_mono E (Nat.le_of_lt htB) (Nat.le_of_lt ht_len) w
    have hsomeB : (cfg.actors w.target).isSome = true := by
      rw [hcfg]
      exact exec_actors_some_mono E (Nat.le_of_lt htB) (Nat.le_of_lt ht_len) w.target (by rw [hactB]; rfl)
    have hbal := hinv_t.count_balance w hfa.1 (by rw [hwo, hact]; rfl) hsomeB
    exact Exists.intro PhiA (Exists.intro n (And.intro hn.1 (And.intro hts
      (And.intro hactA (And.intro hsentA (by omega))))))
  cases hs with
  | @spawn _ _ parent child _ hact hc _ _ _ =>
    intro B hB hlt
    have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hnp : Not (B = parent) := fun h => by cases hb.1 with | intro _ h0 => rw [h, hact] at h0; cases h0
    have hnc : Not (B = child) := fun h => by
      cases hb.1 with | intro _ h0 => rw [h] at h0; exact hc (hinv_t.actors_used _ _ h0)
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt ?_ hxt) ?_
    . cases hun.1 with
      | head => dsimp only at hxt; exact absurd hxt.symm hnc
      | tail _ h1 => cases h1 with
        | head => dsimp only at hxt; exact absurd hxt.symm hnc
        | tail _ h2 => exact And.intro h2 hun.2
    . dsimp only [Blocked, spawnCfg]; rw [fnUpdate_ne _ hnc, fnUpdate_ne _ hnp]; exact hb
  | @send x0 ys zToks sender target cs Phi hact hx0o hx0t hx0act h1 h2 _ _ hzip =>
    have hnt_qt : LMem target Q.dom -> Not (tSnap target < t) := fun hT htT => by
      cases hsend_guard sender Phi x0 hact hx0o hx0act (by rw [hx0t]; exact hT) (by rw [hx0t]; exact htT) with
      | intro PhiA hA => cases hA with | intro n hn =>
      have hle : (E.cfgAt (t + 1)).sentCnt x0 <= (E.cfgAt (tSnap sender)).sentCnt x0 :=
        exec_sentCnt_mono E hn.2.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le (hrec sender PhiA hn.1).1 htf)) x0
      rw [<- hcfg'] at hle; dsimp only [sendCfg, msAdd] at hle; simp only [ite_true] at hle; omega
    have hns : Not (LMem sender Q.dom /\ tSnap sender < t) := fun h =>
      Nat.lt_irrefl t (Nat.lt_trans (hnot_qt_of_busy sender Phi hact h.1) h.2)
    intro B hB hlt
    have hBt := hqt B hB hlt
    have hB_ns : Not (B = sender) := fun h => hns (And.intro (by rw [<- h]; exact hB) (by rw [<- h]; exact hBt))
    have hB_nt : Not (B = target) := fun h => hnt_qt (by rw [<- h]; exact hB) (by rw [<- h]; exact hBt)
    refine And.intro (fun x hun hxt => ?_) ?_
    . dsimp only [sendCfg, UnreleasedInCfg] at hun; rw [LMem, List.mem_append] at hun
      cases hun.1 with
      | inr hcre => exact hchain_t B x hB hBt (And.intro hcre hun.2) hxt
      | inl hzs =>
        cases send_ref_createdUsing_spec_m3 h1 h2 hzs with | intro y hy => cases hy with | intro c hc =>
        have hyc := hzip (y, c) hc.1; dsimp only at hyc
        have hya : LMem (Fact.active y) Phi := hyc.2.2
        have hyB : y.target = B := by rw [hyc.2.1, <- hc.2.2.1, hxt]
        cases hsend_guard sender Phi y hact hyc.1 hya (by rw [hyB]; exact hB) (by rw [hyB]; exact hBt) with
        | intro PhiA hA => cases hA with | intro n hn =>
        have hsA_len := Nat.lt_of_lt_of_le (hrec sender PhiA hn.1).1 htf
        have hcnt_step : (E.cfgAt (t + 1)).sentCnt y <= (E.cfgAt (tSnap sender)).sentCnt y :=
          exec_sentCnt_mono E hn.2.1 (Nat.le_of_lt hsA_len) y
        have hy_nx0 : Not (y = x0) := fun hyx => hB_nt (by rw [<- hyB, hyx, hx0t])
        have hcnt_t1 : (E.cfgAt (t + 1)).sentCnt y = cfg.sentCnt y := by
          rw [<- hcfg']; dsimp only [sendCfg, msAdd]; simp only [hy_nx0, ite_false]
        have hhn1 := hn.2.2.2.1; have hhn2 := hn.2.2.2.2
        have hcnt_eq : (E.cfgAt (tSnap sender)).sentCnt y = (E.cfgAt (t + 1)).sentCnt y := by omega
        have hcu_t1 : Exists fun st1 => (E.cfgAt (t + 1)).actors sender = some st1 /\
            LMem (Fact.createdUsing y x) st1.ks := by
          rw [<- hcfg']; dsimp only [sendCfg]; rw [fnUpdate_same]
          exact Exists.intro _ (And.intro rfl (List.mem_append.2 (Or.inl hc.2.2.2)))
        cases hcu_t1 with | intro st1 hst1 =>
        cases exec_createdUsing_fwd_of_sentCnt_eq E hn.2.1 (Nat.le_of_lt hsA_len) hst1.1 hst1.2 hcnt_eq with
        | intro stA hstA =>
        rw [hn.2.2.1, Option.some.injEq] at hstA
        have hcu_snap : LMem (Fact.createdUsing y x) PhiA := by
          cases hstA with | intro hstA1 hstA2 => rw [<- hstA1] at hstA2; exact hstA2
        have hfa_y := hinv_t.facts_active sender _ y hact hya
        have hy_ch := hchain_t B y hB hBt (And.intro hfa_y.1 (fun hr => hfa_y.2.1 (hinv_t.rel_subset_deact y hr))) hyB
        cases SnapshotMap.mem_dom_exists hB with | intro PhiB hQB =>
        have hsB := hrec B PhiB hQB
        have htB_len := Nat.lt_of_lt_of_le hsB.1 htf
        have hstepB := E.step_ok (tSnap B) htB_len; rw [hsB.2] at hstepB
        have hactB := (step_snapshot_inv hstepB).1
        have hrelB : LMem (Fact.released x) PhiB -> LMem x (E.cfgAt (tSnap B)).releasedRefs := fun hr =>
          ((exec_cfgInv E (Nat.le_of_lt htB_len)).facts_released B _ x hactB hr).1
        have hnr_x : Not (LMem (Fact.released x) PhiB) := fun hr =>
          hun.2 (by rw [hcfg]; exact exec_releasedRefs_mono E (Nat.le_of_lt hBt) (Nat.le_of_lt ht_len) x (hrelB hr))
        exact snapChain_extend hy_ch
          (And.intro (Eq.trans hyB hxt.symm)
            (Exists.intro PhiA (And.intro (by rw [hyc.1]; exact hn.1) hcu_snap)))
          (Exists.intro PhiB (And.intro (by rw [hxt]; exact hQB) hnr_x))
    . have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
      dsimp only [Blocked, sendCfg]; rw [fnUpdate_ne _ hB_ns, fnUpdate_ne _ hB_nt]; exact hb
  | @receive _ actor _ _ _ hm =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hna : Not (B = actor) := fun h => by have h0 := hblocked_no_msg B hB hBt; rw [<- h, h0] at hm; cases hm
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, receiveCfg]; rw [fnUpdate_ne _ hna, fnUpdate_ne _ hna]; exact hb
  | @idle actor _ hact =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hna : Not (B = actor) := fun h => by cases hb.1 with | intro _ h0 => rw [h, hact] at h0; cases h0
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, idleCfg]; rw [fnUpdate_ne _ hna]; exact hb
  | @sendInfo y z sender _ target Phi hact hyo hyt _ _ hcu =>
    have hnt_qt : LMem target Q.dom -> Not (tSnap target < t) := fun hT htT => by
      have hfc := hinv_t.facts_createdUsing sender _ y z hact hcu
      cases hsend_guard sender Phi y hact hyo hfc.2.2.2.2 (by rw [hyt]; exact hT) (by rw [hyt]; exact htT) with
      | intro PhiA hA => cases hA with | intro n hn =>
      have hle := exec_sentCnt_mono E hn.2.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le (hrec sender PhiA hn.1).1 htf)) y
      rw [<- hcfg'] at hle; dsimp only [sendInfoCfg, msAdd] at hle; simp only [ite_true] at hle; omega
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hB_ns : Not (B = sender) := fun h => by cases hb.1 with | intro _ h0 => rw [h, hact] at h0; cases h0
    have hB_nt : Not (B = target) := fun h => hnt_qt (by rw [<- h]; exact hB) (by rw [<- h]; exact hBt)
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, sendInfoCfg]; rw [fnUpdate_ne _ hB_ns, fnUpdate_ne _ hB_nt]; exact hb
  | @info _ _ _ target _ _ _ _ _ hm =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hnt : Not (B = target) := fun h => by have h0 := hblocked_no_msg B hB hBt; rw [<- h, h0] at hm; cases hm
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, infoCfg]; rw [fnUpdate_ne _ hnt, fnUpdate_ne _ hnt]; exact hb
  | @sendRelease x0 sender target _ Phi hact hxo hxt hx0a _ _ =>
    have hnt_qt : LMem target Q.dom -> Not (tSnap target < t) := fun hT htT => by
      cases hsend_guard sender Phi x0 hact hxo hx0a (by rw [hxt]; exact hT) (by rw [hxt]; exact htT) with
      | intro PhiA hA => cases hA with | intro n hn =>
      have hsA_len := Nat.lt_of_lt_of_le (hrec sender PhiA hn.1).1 htf
      have hch := hchain_t target x0 hT htT
        (And.intro (hinv_t.facts_active sender _ x0 hact hx0a).1
          (fun hr => (hinv_t.facts_active sender _ x0 hact hx0a).2.1 (hinv_t.rel_subset_deact x0 hr))) hxt
      have hrel := hfin target x0 hT hxt hch
      cases hrel.2 with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ hn' =>
      rw [hxo, hn.1, Option.some.injEq] at hn'
      have hdeact : LMem x0 (E.cfgAt (tSnap sender)).deactivatedRefs :=
        exec_deactivatedRefs_mono E hn.2.1 (Nat.le_of_lt hsA_len) x0 (by rw [<- hcfg']; exact List.Mem.head _)
      exact ((exec_cfgInv E (Nat.le_of_lt hsA_len)).facts_active sender _ x0 hn.2.2.1
        (by rw [hn'.1]; exact hn'.2.2.1)).2.1 hdeact
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hB_ns : Not (B = sender) := fun h => by cases hb.1 with | intro _ h0 => rw [h, hact] at h0; cases h0
    have hB_nt : Not (B = target) := fun h => hnt_qt (by rw [<- h]; exact hB) (by rw [<- h]; exact hBt)
    refine And.intro (fun x hun hxtB => hchain_t B x hB hBt hun hxtB) ?_
    dsimp only [Blocked, sendReleaseCfg]; rw [fnUpdate_ne _ hB_ns, fnUpdate_ne _ hB_nt]; exact hb
  | @release _ _ target _ _ _ _ _ hm _ =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hnt : Not (B = target) := fun h => by have h0 := hblocked_no_msg B hB hBt; rw [<- h, h0] at hm; cases hm
    refine And.intro (fun x hun => hchain_t B x hB hBt (And.intro hun.1 (fun hr => hun.2 (List.Mem.tail _ hr)))) ?_
    dsimp only [Blocked, releaseCfg]; rw [fnUpdate_ne _ hnt, fnUpdate_ne _ hnt]; exact hb
  | @compaction x0 _ target Phi hact _ _ _ _ =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, compactionCfg]
    by_cases hBtgt : B = target
    . rw [hBtgt, fnUpdate_same, <- hBtgt]; exact And.intro (Exists.intro (stripCompacted x0 Phi) rfl) hb.2
    . rw [fnUpdate_ne _ hBtgt]; exact hb
  | snapshot _ =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    exact And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) hb
  | @inMsg _ tgt zToks bs hrho _ _ _ _ hbs =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hnt : Not (B = tgt) := fun h => hblocked_no_rho B hB hBt (by rw [h]; exact hrho)
    refine And.intro (fun x hun hxt => ?_) ?_
    . dsimp only [inMsgCfg, UnreleasedInCfg] at hun; simp only [LMem, List.mem_append, List.mem_map] at hun
      cases hun.1 with
      | inr hcre => exact hchain_t B x hB hBt (And.intro hcre hun.2) hxt
      | inl hrefs =>
        exfalso; cases hrefs with | intro tb htb =>
        have hbt : tb.2 = B := by rw [<- htb.2] at hxt; exact hxt
        have his : (cfg.actors B).isSome = true := by cases hb.1 with | intro _ h0 => rw [h0]; rfl
        exact hblocked_no_rho B hB hBt (hbs B (by rw [<- hbt]; exact (List.of_mem_zip htb.1).2) his)
    . dsimp only [Blocked, inMsgCfg]; rw [fnUpdate_ne _ hnt]; exact hb
  | @outMsg src ext refs hext hm =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hne : Not (B = ext) := fun h =>
      exec_snap_not_chi E htf hrec hB (Nat.le_of_lt ht_len) (by rw [h, <- hcfg]; exact hext)
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked, outMsgCfg]
    refine And.intro hb.1 (And.intro ?_ (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
    simp only [LMem, List.mem_append, List.mem_filter, List.mem_map]
    intro hrho; cases hrho with
    | inr hold => exact hblocked_no_rho B hB hBt hold
    | inl hnew =>
      cases hnew.1 with | intro z hz =>
      have hzm := (hinv_t.msgs_app ext src refs hm).2.2 z hz.1
      have hrel := hfin B z hB hz.2 (hchain_t B z hB hBt
        (And.intro hzm.1 (fun hr => hzm.2.2.1 (hinv_t.rel_subset_deact z hr))) hz.2)
      rw [hzm.2.1] at hrel
      exact exec_snap_not_chi E htf hrec hrel.1 (Nat.le_of_lt ht_len) (by rw [<- hcfg]; exact hext)
  | @releaseOut _ ext _ hext _ | @infoOut _ _ ext hext _ =>
    intro B hB hlt; have hBt := hqt B hB hlt; have hb := (ih_t B hB hBt).2; rw [<- hcfg] at hb
    have hne : Not (B = ext) := fun h =>
      exec_snap_not_chi E htf hrec hB (Nat.le_of_lt ht_len) (by rw [h, <- hcfg]; exact hext)
    refine And.intro (fun x hun hxt => hchain_t B x hB hBt hun hxt) ?_
    dsimp only [Blocked]; rw [fnUpdate_ne _ hne]; exact hb

/-- Theorem 6.8 (repaired across all `14` DRL transition rules): for any finalized set `Q`
    recorded before `tf <= E.len`, `Thm68Inv E Q tSnap t` holds for all `t <= tf`. -/
theorem theorem6_8_finalized_invariant (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) : forall t, t <= tf -> Thm68Inv E Q tSnap t := by
  intro t ht
  induction t with
  | zero => intro u hu B _ hlt; cases Nat.eq_zero_of_le_zero hu; cases hlt
  | succ k ih =>
    have hkf : k < tf := ht; have hinv_k := ih (Nat.le_of_lt hkf)
    intro u hu
    cases Nat.lt_or_eq_of_le hu with
    | inl hlt => exact hinv_k u (Nat.lt_succ_iff.1 hlt)
    | inr heq =>
      rw [heq]
      by_cases hnew : Exists fun B0 => LMem B0 Q.dom /\ tSnap B0 = k
      . cases hnew with | intro B0 hB0 =>
        cases SnapshotMap.mem_dom_exists hB0.1 with | intro Phi0 hQ0 =>
        have hs0 := hrec B0 Phi0 hQ0; have hk_len := Nat.lt_of_lt_of_le hkf htf
        have hstep0 : Step (E.cfgAt k) (Event.snapshot B0 Phi0) (E.cfgAt (k + 1)) := by
          have h0 := E.step_ok (tSnap B0) (Nat.lt_of_lt_of_le hs0.1 htf); rw [hs0.2] at h0; rw [<- hB0.2]; exact h0
        have hinv_step := step_snapshot_inv hstep0; have hcfg_eq := hinv_step.2
        have hB0_nroot : Not (RootSet (E.cfgAt k) B0) := fun hroot => by
          have hB0_some : ((E.cfgAt k).actors B0).isSome = true := by rw [hinv_step.1]; rfl
          cases (lemma5_2_chain_lemma (exec_cfgAt_reachable E (Nat.le_of_lt hk_len)) B0 hB0_some).2 hroot with
          | intro w hw =>
          have hch := lemma6_10_chain_to_snapChain E htf hkf Q tSnap hrec hfin hinv_k hB0.1 hB0.2 hw.2.1 hw.2.2.2
          have hrel := hfin B0 w hB0.1 hw.2.1 hch
          exact exec_snap_not_chi E htf hrec hrel.1 (Nat.le_of_lt hk_len) hw.2.2.1
        have hB0_ch : forall x, UnreleasedInCfg (E.cfgAt k) x -> x.target = B0 -> SnapChain Q x := by
          intro x hun hxt
          have hB0_some : ((E.cfgAt k).actors B0).isSome = true := by rw [hinv_step.1]; rfl
          have hch := (lemma5_2_chain_lemma (exec_cfgAt_reachable E (Nat.le_of_lt hk_len)) B0 hB0_some).1
            hB0_nroot x hun hxt
          exact lemma6_10_chain_to_snapChain E htf hkf Q tSnap hrec hfin hinv_k hB0.1 hB0.2 hxt hch
        have hB0_blk : Blocked (E.cfgAt k) B0 := by
          refine And.intro (Exists.intro Phi0 hinv_step.1) (And.intro (fun hr => hB0_nroot (Or.inl hr)) ?_)
          cases hm0 : (E.cfgAt k).msgs B0 with
          | nil => rfl
          | cons m _ =>
            exfalso
            have hm : LMem m ((E.cfgAt k).msgs B0) := by rw [hm0]; exact List.Mem.head _
            have hl4 := lemma4_1_msg_unreleased_or_null (exec_cfgAt_reachable E (Nat.le_of_lt hk_len)) B0 m hm
            cases m with
            | app src _ =>
              cases src with
              | none => exact hB0_nroot (Or.inl hl4)
              | some w =>
                have hl69 := lemma6_9_no_msgs_along_chain E htf hkf Q tSnap hrec hfin hinv_k
                  hB0.1 hB0.2 hl4.2.2 (hB0_ch w (And.intro hl4.1 hl4.2.1) hl4.2.2)
                have hpos := countAlong_pos_of_mem (x := w) hm (by simp [isAppOrInfoAlongB])
                rw [hl69.2.2.1] at hpos; cases hpos
            | info y _ =>
              have hl69 := lemma6_9_no_msgs_along_chain E htf hkf Q tSnap hrec hfin hinv_k
                hB0.1 hB0.2 hl4.2.2 (hB0_ch y (And.intro hl4.1 hl4.2.1) hl4.2.2)
              have hpos := countAlong_pos_of_mem (x := y) hm (by simp [isAppOrInfoAlongB])
              rw [hl69.2.2.1] at hpos; cases hpos
            | release x _ =>
              have hr := (exec_cfgInv E (Nat.le_of_lt hk_len)).msgs_release B0 x _ hm
              exact (lemma6_9_no_msgs_along_chain E htf hkf Q tSnap hrec hfin hinv_k
                hB0.1 hB0.2 hr.2.2.1 (hB0_ch x (And.intro hr.2.1 hr.2.2.2.2.1) hr.2.2.1)).1 hr.2.2.2.1
        intro B hB hlt; rw [hcfg_eq]
        by_cases hBB0 : B = B0
        . rw [hBB0]; exact And.intro hB0_ch hB0_blk
        . have hBk : tSnap B < k := by
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
            | inl h => exact h
            | inr heq =>
              exfalso; apply hBB0
              cases SnapshotMap.mem_dom_exists hB with | intro PhiB hQB =>
              have h0 := (hrec B PhiB hQB).2; rw [heq, <- hB0.2, hs0.2] at h0
              exact (Event.snapshot.inj h0).1.symm
          exact hinv_k k (Nat.le_refl k) B hB hBk
      . exact thm68_step_non_new_snap E htf hkf Q tSnap hrec hfin hinv_k
          (fun B hB heq => hnew (Exists.intro B (And.intro hB heq))) rfl rfl
          (E.step_ok k (Nat.lt_of_lt_of_le hkf htf))

/-- Corollary 6.11 (Safety): every actor in a finalized snapshot set `Q` recorded before `tf`
    forms a `ClosedBlocked` set at `tf` and is `OperTerminated` at `tf`. -/
theorem corollary6_11_safety (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) :
    ClosedBlocked (E.cfgAt tf) Q.dom /\ (forall B, LMem B Q.dom -> OperTerminated (E.cfgAt tf) B) := by
  have hinv := theorem6_8_finalized_invariant E htf Q tSnap hrec hfin tf (Nat.le_refl tf) tf (Nat.le_refl tf)
  have hcb : ClosedBlocked (E.cfgAt tf) Q.dom := And.intro
    (fun B hB => by cases SnapshotMap.mem_dom_exists hB with | intro _ hQ => exact (hinv B hB (hrec B _ hQ).1).2)
    (fun B x hB hun hxt => by
      cases SnapshotMap.mem_dom_exists hB with | intro _ hQ =>
      exact (hfin B x hB hxt ((hinv B hB (hrec B _ hQ).1).1 x hun hxt)).1)
  exact And.intro hcb (fun B hB => closedBlocked_implies_operTerminated (exec_cfgAt_reachable E htf) hcb hB)

/-- Theorem 6.12 (Liveness): if every actor in a `ClosedBlocked` set `S` at `t0 <= tf` takes a
    snapshot in `[t0, tf)`, the resulting snapshot map `Q` is `Finalized` (and detects all of `S`). -/
theorem theorem6_12_liveness (E : Exec) {t0 tf : Nat} (h0f : t0 <= tf) (htf : tf <= E.len)
    {S : List ActorId} (hcb0 : ClosedBlocked (E.cfgAt t0) S)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hdom : forall A, LMem A Q.dom <-> LMem A S)
    (hsnap : forall A PhiA, Q.get A = some PhiA ->
      LMem A S /\ t0 <= tSnap A /\ tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) :
    Finalized Q := by
  have hstar_aux : forall u, t0 <= u -> u <= E.len -> StepStar (E.cfgAt t0) (E.cfgAt u) := by
    intro u h0u hu; induction u with
    | zero => cases Nat.eq_zero_of_le_zero h0u; exact StepStar.refl _
    | succ k ih =>
      cases Nat.lt_or_eq_of_le h0u with
      | inr heq => rw [<- heq]; exact StepStar.refl _
      | inl hlt => exact StepStar.tail (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_lt hu)) (E.step_ok k hu)
  have hcb_f := (closedBlocked_stepStar (exec_cfgAt_reachable E (Nat.le_trans h0f htf))
    (hstar_aux tf h0f htf) hcb0).1
  exact theorem6_7_consistent_finalized (exec_cfgAt_reachable E htf) hcb_f Q
    (lemma6_2_closedBlocked E h0f htf hcb0 Q tSnap hsnap) hdom

private theorem snapUnreleased_implies_snapChain_of_finalized (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hinv68 : Thm68Inv E Q tSnap tf)
    {B : ActorId} (hB : LMem B Q.dom) {x : Refob} (hxt : x.target = B) (hun : SnapUnreleased Q x) :
    SnapChain Q x := by
  cases hun with | intro PhiB hB1 =>
  have hsnap_B := hrec B PhiB (by rw [<- hxt]; exact hB1.1)
  cases hB1.2.2 with
  | inl hc => exact snapChain_singleton hB1.1 hc hB1.2.1
  | inr hcu =>
    cases hcu with | intro C hC1 => cases hC1 with | intro PhiC hC2 => cases hC2 with | intro y hy =>
    have hsnap_C := hrec C PhiC hy.1; have htC_len := Nat.lt_of_lt_of_le hsnap_C.1 htf
    have hstepC := E.step_ok (tSnap C) htC_len; rw [hsnap_C.2] at hstepC
    have hactC := (step_snapshot_inv hstepC).1
    have hfc := (exec_cfgInv E (Nat.le_of_lt htC_len)).facts_createdUsing C _ y x hactC hy.2
    have hidle : forall u, tSnap C <= u -> u < tf -> Exists fun Phi =>
        (E.cfgAt u).actors C = some (ActorState.mk ActorMode.idle Phi) := by
      intro u hCu hutf
      cases Nat.lt_or_eq_of_le hCu with
      | inr heq => rw [<- heq]; exact Exists.intro PhiC hactC
      | inl hlt => exact (hinv68 u (Nat.le_of_lt hutf) C (SnapshotMap.get_some_mem hy.1) hlt).2.1
    have hno := exec_idle_interval_no_send_deact E (Nat.le_of_lt hsnap_C.1) htf hidle
    have hfa_y := (exec_cfgInv E (Nat.le_of_lt htC_len)).facts_active C _ y hactC hfc.2.2.2.2
    have hnd_y : Not (LMem y (E.cfgAt tf).deactivatedRefs) := hno.2 y hfc.2.2.1 hfa_y.2.1
    have hyun : UnreleasedInCfg (E.cfgAt tf) y := And.intro
      (exec_createdRefs_mono E (Nat.le_of_lt hsnap_C.1) htf y hfc.1)
      (fun hr => hnd_y ((exec_cfgInv E htf).rel_subset_deact y hr))
    have hy_ch := (hinv68 tf (Nat.le_refl tf) B hB hsnap_B.1).1 y hyun (by rw [hfc.2.2.2.1, hxt])
    exact snapChain_extend hy_ch
      (And.intro hfc.2.2.2.1 (Exists.intro PhiC (And.intro (by rw [hfc.2.2.1]; exact hy.1) hy.2)))
      (Exists.intro PhiB (And.intro hB1.1 hB1.2.1))

/-- Theorem 6.14 (without needing Lemma 6.2): any `Finalized` snapshot set `Q` recorded before
    `tf` in an execution `E` is `StronglyFinalized`. -/
theorem theorem6_14_finalized_implies_stronglyFinalized (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfin : Finalized Q) : StronglyFinalized Q := by
  have hinv68 := theorem6_8_finalized_invariant E htf Q tSnap hrec hfin tf (Nat.le_refl tf)
  intro B x hB hxt hun
  exact (hfin B x hB hxt (snapUnreleased_implies_snapChain_of_finalized E htf Q tSnap hrec hinv68 hB hxt hun)).2

end SafetyAndLiveness

/-! ## Section 3: Snapshot Unions, Algorithms 1 and 2 -/

section MaximalSubsetsAndAlgorithms

/-- Monotonicity of `SnapChain` under `SnapSub Q1 Q2`. -/
theorem snapChain_mono {Q1 Q2 : SnapshotMap} (hsub : SnapSub Q1 Q2) {x : Refob}
    (hch : SnapChain Q1 x) : SnapChain Q2 x := by
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiB h3 =>
  have hsteps : forall a as, SnapChainSteps Q1 a as -> SnapChainSteps Q2 a as := by
    intro a as hst; induction hst with
    | nil _ => exact SnapChainSteps.nil _
    | cons hstep hnr _ ih =>
      cases hstep.2 with | intro PhiA hA => cases hnr with | intro PhiB0 hB0 =>
      exact SnapChainSteps.cons (And.intro hstep.1 (Exists.intro PhiA (And.intro (hsub _ _ hA.1) hA.2)))
        (Exists.intro PhiB0 (And.intro (hsub _ _ hB0.1) hB0.2)) ih
  exact Exists.intro x1 (Exists.intro xs (Exists.intro PhiB (And.intro (hsub _ _ h3.1)
    (And.intro h3.2.1 (And.intro h3.2.2.1 (And.intro h3.2.2.2.1
      (And.intro (hsteps x1 xs h3.2.2.2.2.1) h3.2.2.2.2.2)))))))

/-- Monotonicity of `SnapRelevant` under `SnapSub Q1 Q2`. -/
theorem snapRelevant_mono {Q1 Q2 : SnapshotMap} (hsub : SnapSub Q1 Q2) {x : Refob}
    (hr : SnapRelevant Q1 x) : SnapRelevant Q2 x := by
  cases hr with | intro PhiA h1 => cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
  exact Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
    (And.intro (hsub _ _ hn.1) (And.intro (hsub _ _ hn.2.1) hn.2.2))))

/-- Monotonicity of `SnapUnreleased` under `SnapSub Q1 Q2`. -/
theorem snapUnreleased_mono {Q1 Q2 : SnapshotMap} (hsub : SnapSub Q1 Q2) {x : Refob}
    (hu : SnapUnreleased Q1 x) : SnapUnreleased Q2 x := by
  cases hu with | intro PhiB h1 =>
  refine Exists.intro PhiB (And.intro (hsub _ _ h1.1) (And.intro h1.2.1 ?_))
  cases h1.2.2 with
  | inl hc => exact Or.inl hc
  | inr hcu =>
    cases hcu with | intro C h2 => cases h2 with | intro PhiC h3 => cases h3 with | intro y hy =>
    exact Or.inr (Exists.intro C (Exists.intro PhiC (Exists.intro y (And.intro (hsub _ _ hy.1) hy.2))))

private theorem snapUnreleased_mem_allRefs {Q : SnapshotMap} {x : Refob}
    (hu : SnapUnreleased Q x) : LMem x (snapAllRefs Q) := by
  cases hu with | intro _ h1 =>
  cases h1.2.2 with
  | inl hc => exact mem_snapAllRefs_of_fact h1.1 hc (List.Mem.head _)
  | inr hcu =>
    cases hcu with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ hy =>
    exact mem_snapAllRefs_of_fact hy.1 hy.2 (List.Mem.tail _ (List.Mem.head _))

/-- Lemma 7.3: if `Qf <= Q` is finalized and `B in Qf.dom`, then every snapshot chain `Q |- Chain(x)`
    targeting `B` collapses to a chain inside `Qf`. -/
theorem lemma7_3_sub_finalized_chain {Qf Q : SnapshotMap} (hsub : SnapSub Qf Q) (hfin : Finalized Qf)
    {B : ActorId} (hB : LMem B Qf.dom) {x : Refob} (hxt : x.target = B)
    (hch : SnapChain Q x) : SnapChain Qf x := by
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiQB h3 =>
  cases SnapshotMap.mem_dom_exists hB with | intro PhiFB hFB =>
  have hQeqB : PhiQB = PhiFB := Option.some.inj (Eq.trans h3.1.symm (by rw [hxt]; exact hsub B PhiFB hFB))
  have hFB1 : Qf.get B = some PhiQB := by rw [hQeqB]; exact hFB
  have hx1t : x1.target = B := by rw [h3.2.1, hxt]
  have hx1_ch : SnapChain Qf x1 := snapChain_singleton (by rw [hx1t]; exact hFB1) h3.2.2.1 h3.2.2.2.1
  have hwalk : forall a as, SnapChain Qf a -> a.target = B -> SnapChainSteps Q a as ->
      SnapChain Qf (chainEnd a as) := by
    intro a as ha hat hst; induction hst with
    | nil _ => exact ha
    | @cons a0 b0 _ hstep hnr _ ih =>
      have hbt : b0.target = B := Eq.trans hstep.1.symm hat
      apply ih _ hbt
      have ha_rel := hfin B a0 hB hat ha
      cases hstep.2 with | intro PhiQA hQA =>
      cases SnapshotMap.mem_dom_exists ha_rel.1 with | intro PhiFA hFA =>
      have hQeqA : PhiQA = PhiFA := Option.some.inj (Eq.trans hQA.1.symm (hsub a0.owner PhiFA hFA))
      have hFA1 : Qf.get a0.owner = some PhiQA := by rw [hQeqA]; exact hFA
      cases hnr with | intro PhiQB0 hQB0 =>
      have hQeqB0 : PhiQB0 = PhiFB := Option.some.inj (Eq.trans hQB0.1.symm (by rw [hbt]; exact hsub B PhiFB hFB))
      have hFB0 : Qf.get b0.target = some PhiQB0 := by rw [hQeqB0, hbt]; exact hFB
      exact snapChain_extend ha (And.intro hstep.1 (Exists.intro PhiQA (And.intro hFA1 hQA.2)))
        (Exists.intro PhiQB0 (And.intro hFB0 hQB0.2))
  rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1_ch hx1t h3.2.2.2.2.1

/-- Lemma 7.1: the union of two finalized snapshot sets agreeing on their intersection is finalized. -/
theorem lemma7_1_union_finalized {Q1 Q2 : SnapshotMap} (hagree : AgreeOnIntersect Q1 Q2)
    (h1 : Finalized Q1) (h2 : Finalized Q2) : Finalized (snapUnion Q1 Q2) := by
  intro B x hB hxt hch
  have hcases : LMem B Q1.dom \/ LMem B Q2.dom := by
    have hs := ((snapUnion Q1 Q2).mem_dom_iff B).1 hB
    cases hg1 : Q1.get B with
    | some _ => exact Or.inl (SnapshotMap.get_some_mem hg1)
    | none =>
      dsimp only [snapUnion] at hs; rw [hg1] at hs
      cases hg2 : Q2.get B with
      | none => rw [hg2] at hs; cases hs
      | some _ => exact Or.inr (SnapshotMap.get_some_mem hg2)
  cases hcases with
  | inl hB1 =>
    have hr1 := h1 B x hB1 hxt (lemma7_3_sub_finalized_chain (snapSub_union_left Q1 Q2) h1 hB1 hxt hch)
    exact And.intro (snapSub_dom (snapSub_union_left Q1 Q2) hr1.1)
      (snapRelevant_mono (snapSub_union_left Q1 Q2) hr1.2)
  | inr hB2 =>
    have hsub2 := snapSub_union_right hagree
    have hr2 := h2 B x hB2 hxt (lemma7_3_sub_finalized_chain hsub2 h2 hB2 hxt hch)
    exact And.intro (snapSub_dom hsub2 hr2.1) (snapRelevant_mono hsub2 hr2.2)

/-- Definition 7.2: dependency relation `DependsOn Q C A` (`C` transitively depends on `A` along
    capabilities satisfying `SnapChain Q`). -/
inductive DependsOn (Q : SnapshotMap) (C : ActorId) : ActorId -> Prop where
  | refl : DependsOn Q C C
  | step : forall {B A x}, DependsOn Q C B -> x.owner = A -> x.target = B ->
      SnapChain Q x -> DependsOn Q C A

/-- Transitivity of `DependsOn`. -/
theorem dependsOn_trans {Q : SnapshotMap} {C B A : ActorId}
    (h1 : DependsOn Q C B) (h2 : DependsOn Q B A) : DependsOn Q C A := by
  induction h2 with
  | refl => exact h1
  | step _ hxo hxt hch ih => exact DependsOn.step ih hxo hxt hch

/-- Finite actor universe induced by `Q.dom` and all refob endpoints in `snapAllRefs Q`. -/
def snapActorUniverse (Q : SnapshotMap) : List ActorId :=
  dedupList (Q.dom ++ (snapAllRefs Q).map Refob.owner ++ (snapAllRefs Q).map Refob.target)

private theorem mem_snapActorUniverse_of_dom {Q : SnapshotMap} {A : ActorId} (h : LMem A Q.dom) :
    LMem A (snapActorUniverse Q) := by
  dsimp only [snapActorUniverse]; rw [mem_dedupList_iff]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl h)))

private theorem mem_snapActorUniverse_of_refs {Q : SnapshotMap} {x : Refob} (h : LMem x (snapAllRefs Q)) :
    LMem x.owner (snapActorUniverse Q) /\ LMem x.target (snapActorUniverse Q) := by
  dsimp only [snapActorUniverse]; simp only [mem_dedupList_iff, LMem, List.mem_append, List.mem_map]
  exact And.intro (Or.inl (Or.inr (Exists.intro x (And.intro h rfl))))
    (Or.inr (Exists.intro x (And.intro h rfl)))

private def dependsStep (Q : SnapshotMap) (B A : ActorId) : Prop :=
  Exists fun x => x.target = B /\ x.owner = A /\ SnapChain Q x

private def dependsStepB (Q : SnapshotMap) (B A : ActorId) : Bool :=
  (snapAllRefs Q).any (fun x => (x.target == B) && (x.owner == A) && snapChainB Q x)

private theorem dependsStepB_eq_true_iff (Q : SnapshotMap) (B A : ActorId) :
    dependsStepB Q B A = true <-> dependsStep Q B A := by
  simp only [dependsStepB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, snapChainB_eq_true_iff, dependsStep]
  exact Iff.intro
    (fun h => by cases h with | intro x hx => exact Exists.intro x (And.intro hx.2.1.1 (And.intro hx.2.1.2 hx.2.2)))
    (fun h => by
      cases h with | intro x hx =>
      exact Exists.intro x (And.intro (snapChain_mem_allRefs hx.2.2) (And.intro (And.intro hx.1 hx.2.1) hx.2.2)))

/-- Decidable Boolean checker for `DependsOn Q C A`. -/
def dependsOnB (Q : SnapshotMap) (C A : ActorId) : Bool :=
  (C == A) || (reachClosure (snapActorUniverse Q) (dependsStepB Q)
    (if (snapActorUniverse Q).contains C then [C] else [])).contains A

private theorem actorReachB_eq_true_iff (V : List ActorId) (stepR : ActorId -> ActorId -> Prop)
    (stepB : ActorId -> ActorId -> Bool)
    (hstep : forall u v, LMem u V -> LMem v V -> (stepB u v = true <-> stepR u v))
    (R : ActorId -> ActorId -> Prop)
    (hrefl : forall C, R C C)
    (hcons : forall C B A, R C B -> stepR B A -> R C A)
    (hrec : forall C (P : ActorId -> Prop), P C -> (forall B A, R C B -> P B -> stepR B A -> P A) ->
      forall A, R C A -> P A)
    (hclosed : forall B A, stepR B A -> LMem A V /\ LMem B V)
    (C A : ActorId) :
    ((C == A) || (reachClosure V stepB (if V.contains C then [C] else [])).contains A) = true <-> R C A := by
  let seed := if V.contains C then [C] else []
  simp only [Bool.or_eq_true, beq_iff_eq]; rw [List.contains_iff_mem]
  change (C = A \/ LMem A (reachClosure V stepB seed)) <-> R C A
  rw [mem_reachClosure_iff V stepR stepB seed hstep]
  constructor
  . intro h; cases h with
    | inl heq => rw [heq]; exact hrefl A
    | inr hgr =>
      induction hgr with
      | @base _ _ hs =>
        dsimp only [seed] at hs; cases hc : V.contains C with
        | false => rw [hc] at hs; cases hs
        | true => rw [hc] at hs; cases hs with | head => exact hrefl C | tail _ ht => cases ht
      | @step _ _ _ _ hx ih => exact hcons C _ _ ih hx
  . refine hrec C (fun A0 => C = A0 \/ GraphReach V stepR seed A0) (Or.inl rfl) (fun B0 A1 _ ih hBA => ?_) A
    have hV := hclosed B0 A1 hBA
    have hgrB : GraphReach V stepR seed B0 := by
      cases ih with
      | inl heq =>
        have hcV : V.contains C = true := List.contains_iff_mem.2 (by rw [heq]; exact hV.2)
        refine GraphReach.base hV.2 ?_; dsimp only [seed]; rw [hcV, <- heq]; exact List.Mem.head _
      | inr hg => exact hg
    exact Or.inr (GraphReach.step hgrB hV.1 hBA)

/-- Soundness and completeness of `dependsOnB` with respect to `DependsOn`. -/
theorem dependsOnB_eq_true_iff (Q : SnapshotMap) (C A : ActorId) :
    dependsOnB Q C A = true <-> DependsOn Q C A := by
  refine actorReachB_eq_true_iff (snapActorUniverse Q) (dependsStep Q) (dependsStepB Q)
    (fun u v _ _ => dependsStepB_eq_true_iff Q u v) (DependsOn Q) (fun _ => DependsOn.refl)
    (fun _ _ _ hcb hs => by cases hs with | intro x hx => exact DependsOn.step hcb hx.2.1 hx.1 hx.2.2)
    (fun C P hp hs A0 h => by induction h with | refl => exact hp | step hcb xo xt hch ih =>
      exact hs _ _ hcb ih (Exists.intro _ (And.intro xt (And.intro xo hch))))
    (fun _ _ hs => by
      cases hs with | intro x hx =>
      have hV := mem_snapActorUniverse_of_refs (snapChain_mem_allRefs hx.2.2)
      exact And.intro (by rw [<- hx.2.1]; exact hV.1) (by rw [<- hx.1]; exact hV.2)) C A

/-- Lemma 7.4: any finalized sub-map `Qf <= Q` containing `B` is closed under `DependsOn Q B`. -/
theorem lemma7_4_sub_finalized_dependsOn {Qf Q : SnapshotMap} (hsub : SnapSub Qf Q)
    (hfin : Finalized Qf) {B A : ActorId} (hB : LMem B Qf.dom) (hdep : DependsOn Q B A) :
    LMem A Qf.dom := by
  induction hdep with
  | refl => exact hB
  | step _ hxo hxt hch ih =>
    rw [<- hxo]
    exact (hfin _ _ ih hxt (lemma7_3_sub_finalized_chain hsub hfin ih hxt hch)).1

/-- Definition 7.5: actor `C` is finalized in `Q` when every `A` on which `C` depends belongs to
    `Q.dom` and has `SnapRelevant Q x` for all `Q |- Chain(x : _ -> A)`. -/
def ActorFinalizedIn (Q : SnapshotMap) (C : ActorId) : Prop :=
  forall A, DependsOn Q C A ->
    LMem A Q.dom /\ (forall x, x.target = A -> SnapChain Q x -> SnapRelevant Q x)

/-- Decidable Boolean checker for `ActorFinalizedIn Q C`. -/
def actorFinalizedInB (Q : SnapshotMap) (C : ActorId) : Bool :=
  Q.dom.contains C && (snapActorUniverse Q).all (fun A =>
    !dependsOnB Q C A || (Q.dom.contains A &&
      (snapAllRefs Q).all (fun x => !(x.target == A) || !snapChainB Q x || snapRelevantB Q x)))

private theorem actorClosedB_eq_true_iff (Q : SnapshotMap) (dep : ActorId -> ActorId -> Prop)
    (depB : ActorId -> ActorId -> Bool) (refP : Refob -> Prop) (refPB : Refob -> Bool)
    (hdep : forall C A, depB C A = true <-> dep C A)
    (href : forall x, refPB x = true <-> refP x)
    (hrefR : forall x, refP x -> LMem x (snapAllRefs Q))
    (hrefl : forall C, dep C C)
    (hU : forall C A, LMem C Q.dom -> dep C A -> LMem A (snapActorUniverse Q))
    (C : ActorId) :
    (Q.dom.contains C && (snapActorUniverse Q).all (fun A => !depB C A || (Q.dom.contains A &&
      (snapAllRefs Q).all (fun x => !(x.target == A) || !refPB x || snapRelevantB Q x)))) = true <->
    (forall A, dep C A -> LMem A Q.dom /\ (forall x, x.target = A -> refP x -> SnapRelevant Q x)) := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    <- Bool.not_eq_true, beq_iff_eq, List.contains_iff_mem, hdep, href, snapRelevantB_eq_true_iff]
  constructor
  . intro h A hd
    cases h.2 A (hU C A h.1 hd) with
    | inl hnd => exact absurd hd hnd
    | inr hok =>
      refine And.intro hok.1 (fun x hxt hx => ?_)
      cases hok.2 x (hrefR x hx) with
      | inl h0 => cases h0 with | inl hne => exact absurd hxt hne | inr hnx => exact absurd hx hnx
      | inr hr => exact hr
  . intro h
    refine And.intro (h C (hrefl C)).1 (fun A _ => ?_)
    by_cases hd : dep C A
    . refine Or.inr (And.intro (h A hd).1 (fun x _ => ?_))
      by_cases hxt : x.target = A
      . by_cases hx : refP x
        . exact Or.inr ((h A hd).2 x hxt hx)
        . exact Or.inl (Or.inr hx)
      . exact Or.inl (Or.inl hxt)
    . exact Or.inl hd

/-- Soundness and completeness of `actorFinalizedInB` with respect to `ActorFinalizedIn`. -/
theorem actorFinalizedInB_eq_true_iff (Q : SnapshotMap) (C : ActorId) :
    actorFinalizedInB Q C = true <-> ActorFinalizedIn Q C :=
  actorClosedB_eq_true_iff Q (DependsOn Q) (dependsOnB Q) (SnapChain Q) (snapChainB Q)
    (dependsOnB_eq_true_iff Q) (snapChainB_eq_true_iff Q) (fun _ h => snapChain_mem_allRefs h)
    (fun _ => DependsOn.refl)
    (fun _ _ hC hd => match hd with
      | DependsOn.refl => mem_snapActorUniverse_of_dom hC
      | DependsOn.step _ hxo _ hch =>
        by rw [<- hxo]; exact (mem_snapActorUniverse_of_refs (snapChain_mem_allRefs hch)).1) C

/-- Lemma 7.6: `ActorFinalizedIn Q C` iff `C` belongs to some finalized sub-map `Qf <= Q`. -/
theorem lemma7_6_actorFinalizedIn_iff (Q : SnapshotMap) (C : ActorId) :
    ActorFinalizedIn Q C <-> Exists fun Qf => SnapSub Qf Q /\ Finalized Qf /\ LMem C Qf.dom := by
  constructor
  . intro hC
    let S := Q.dom.filter (dependsOnB Q C); let Qf := restrictSnapshot Q S
    have hfin : Finalized Qf := by
      intro B x hB hxt hch
      have hBS := ((mem_restrictSnapshot_dom_iff Q S B).1 hB).2
      have hdepB := (dependsOnB_eq_true_iff Q C B).1 (List.mem_filter.1 hBS).2
      have hchQ := snapChain_mono (restrictSnapshot_sub Q S) hch
      have hdepO := DependsOn.step hdepB rfl hxt hchQ
      have hownS : LMem x.owner S := List.mem_filter.2
        (And.intro (hC x.owner hdepO).1 ((dependsOnB_eq_true_iff Q C x.owner).2 hdepO))
      have hownQ := (mem_restrictSnapshot_dom_iff Q S x.owner).2 (And.intro (hC x.owner hdepO).1 hownS)
      cases (hC B hdepB).2 x hxt hchQ with | intro PhiA h1 =>
      cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
      exact And.intro hownQ (Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
        (And.intro (by rw [restrictSnapshot_get_eq hownS]; exact hn.1)
          (And.intro (by rw [restrictSnapshot_get_eq (by rw [hxt]; exact hBS)]; exact hn.2.1) hn.2.2)))))
    have hCS : LMem C S := List.mem_filter.2
      (And.intro (hC C DependsOn.refl).1 ((dependsOnB_eq_true_iff Q C C).2 DependsOn.refl))
    exact Exists.intro Qf (And.intro (restrictSnapshot_sub Q S)
      (And.intro hfin ((mem_restrictSnapshot_dom_iff Q S C).2 (And.intro (hC C DependsOn.refl).1 hCS))))
  . intro hex A hdep; cases hex with | intro Qf h1 =>
    have hAQf := lemma7_4_sub_finalized_dependsOn h1.1 h1.2.1 h1.2.2 hdep
    exact And.intro (snapSub_dom h1.1 hAQf) (fun x hxt hch =>
      snapRelevant_mono h1.1 (h1.2.1 A x hAQf hxt (lemma7_3_sub_finalized_chain h1.1 h1.2.1 hAQf hxt hch)).2)

/-- Executable domain of Algorithm 1: all actors in `Q.dom` satisfying `ActorFinalizedIn Q`. -/
def alg1Dom (Q : SnapshotMap) : List ActorId := Q.dom.filter (actorFinalizedInB Q)

/-- Algorithm 1: returns the unique largest finalized sub-map of `Q`. -/
def alg1 (Q : SnapshotMap) : SnapshotMap := restrictSnapshot Q (alg1Dom Q)

/-- Theorem 7.7 (Algorithm 1): `alg1 Q` is a `Finalized` sub-map of `Q` containing every finalized
    sub-map `Qf <= Q`, and `C in (alg1 Q).dom <-> ActorFinalizedIn Q C`. -/
theorem theorem7_7_alg1 (Q : SnapshotMap) :
    SnapSub (alg1 Q) Q /\ Finalized (alg1 Q) /\
    (forall Qf, SnapSub Qf Q -> Finalized Qf -> SnapSub Qf (alg1 Q)) /\
    (forall C, LMem C (alg1 Q).dom <-> ActorFinalizedIn Q C) := by
  have hdom : forall C, LMem C (alg1 Q).dom <-> ActorFinalizedIn Q C := fun C => by
    unfold alg1 alg1Dom; simp only [LMem, mem_restrictSnapshot_dom_iff, List.mem_filter, actorFinalizedInB_eq_true_iff]
    exact Iff.intro (fun h => h.2.2) (fun h => And.intro (h C DependsOn.refl).1 (And.intro (h C DependsOn.refl).1 h))
  have hfin : Finalized (alg1 Q) := by
    intro B x hB hxt hch; have hBF := (hdom B).1 hB
    have hchQ := snapChain_mono (restrictSnapshot_sub Q (alg1Dom Q)) hch
    have hownD := (hdom x.owner).2
      (fun A hdep => hBF A (dependsOn_trans (DependsOn.step DependsOn.refl rfl hxt hchQ) hdep))
    have hA_d := ((mem_restrictSnapshot_dom_iff Q (alg1Dom Q) x.owner).1 hownD).2
    have hB_d : LMem x.target (alg1Dom Q) := by rw [hxt]; exact ((mem_restrictSnapshot_dom_iff Q (alg1Dom Q) B).1 hB).2
    cases (hBF B DependsOn.refl).2 x hxt hchQ with | intro PhiA h1 =>
    cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
    exact And.intro hownD (Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
      (And.intro (by unfold alg1; rw [restrictSnapshot_get_eq hA_d]; exact hn.1)
        (And.intro (by unfold alg1; rw [restrictSnapshot_get_eq hB_d]; exact hn.2.1) hn.2.2)))))
  have hmax : forall Qf, SnapSub Qf Q -> Finalized Qf -> SnapSub Qf (alg1 Q) := by
    intro Qf hsubQf hfinQf A PhiA hQA
    have hAF := (lemma7_6_actorFinalizedIn_iff Q A).2
      (Exists.intro Qf (And.intro hsubQf (And.intro hfinQf (SnapshotMap.get_some_mem hQA))))
    unfold alg1; rw [restrictSnapshot_get_eq ((mem_restrictSnapshot_dom_iff Q (alg1Dom Q) A).1 ((hdom A).2 hAF)).2]
    exact hsubQf A PhiA hQA
  exact And.intro (restrictSnapshot_sub Q (alg1Dom Q)) (And.intro hfin (And.intro hmax hdom))

/-- Definition 7.8: potential dependency relation `PotDependsOn Q C A` replacing `SnapChain` with
    `SnapUnreleased`. -/
inductive PotDependsOn (Q : SnapshotMap) (C : ActorId) : ActorId -> Prop where
  | refl : PotDependsOn Q C C
  | step : forall {B A x}, PotDependsOn Q C B -> x.owner = A -> x.target = B ->
      SnapUnreleased Q x -> PotDependsOn Q C A

/-- Transitivity of `PotDependsOn`. -/
theorem potDependsOn_trans {Q : SnapshotMap} {C B A : ActorId}
    (h1 : PotDependsOn Q C B) (h2 : PotDependsOn Q B A) : PotDependsOn Q C A := by
  induction h2 with
  | refl => exact h1
  | step _ hxo hxt hu ih => exact PotDependsOn.step ih hxo hxt hu

/-- Every `DependsOn` edge induces a `PotDependsOn` edge since `SnapChain` implies `SnapUnreleased`. -/
theorem dependsOn_implies_potDependsOn {Q : SnapshotMap} {C A : ActorId}
    (h : DependsOn Q C A) : PotDependsOn Q C A := by
  induction h with
  | refl => exact PotDependsOn.refl
  | step _ hxo hxt hch ih => exact PotDependsOn.step ih hxo hxt (snapChain_implies_snapUnreleased hch)

private def potDependsStep (Q : SnapshotMap) (B A : ActorId) : Prop :=
  Exists fun x => x.target = B /\ x.owner = A /\ SnapUnreleased Q x

private def potDependsStepB (Q : SnapshotMap) (B A : ActorId) : Bool :=
  (snapAllRefs Q).any (fun x => (x.target == B) && (x.owner == A) && snapUnreleasedB Q x)

private theorem potDependsStepB_eq_true_iff (Q : SnapshotMap) (B A : ActorId) :
    potDependsStepB Q B A = true <-> potDependsStep Q B A := by
  simp only [potDependsStepB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    snapUnreleasedB_eq_true_iff, potDependsStep]
  exact Iff.intro
    (fun h => by cases h with | intro x hx => exact Exists.intro x (And.intro hx.2.1.1 (And.intro hx.2.1.2 hx.2.2)))
    (fun h => by
      cases h with | intro x hx =>
      exact Exists.intro x (And.intro (snapUnreleased_mem_allRefs hx.2.2) (And.intro (And.intro hx.1 hx.2.1) hx.2.2)))

/-- Decidable Boolean checker for `PotDependsOn Q C A`. -/
def potDependsOnB (Q : SnapshotMap) (C A : ActorId) : Bool :=
  (C == A) || (reachClosure (snapActorUniverse Q) (potDependsStepB Q)
    (if (snapActorUniverse Q).contains C then [C] else [])).contains A

/-- Soundness and completeness of `potDependsOnB` with respect to `PotDependsOn`. -/
theorem potDependsOnB_eq_true_iff (Q : SnapshotMap) (C A : ActorId) :
    potDependsOnB Q C A = true <-> PotDependsOn Q C A := by
  refine actorReachB_eq_true_iff (snapActorUniverse Q) (potDependsStep Q) (potDependsStepB Q)
    (fun u v _ _ => potDependsStepB_eq_true_iff Q u v) (PotDependsOn Q) (fun _ => PotDependsOn.refl)
    (fun _ _ _ hcb hs => by cases hs with | intro x hx => exact PotDependsOn.step hcb hx.2.1 hx.1 hx.2.2)
    (fun C P hp hs A0 h => by induction h with | refl => exact hp | step hcb xo xt hu ih =>
      exact hs _ _ hcb ih (Exists.intro _ (And.intro xt (And.intro xo hu))))
    (fun _ _ hs => by
      cases hs with | intro x hx =>
      have hV := mem_snapActorUniverse_of_refs (snapUnreleased_mem_allRefs hx.2.2)
      exact And.intro (by rw [<- hx.2.1]; exact hV.1) (by rw [<- hx.1]; exact hV.2)) C A

/-- Potential-finalization predicate used by Algorithm 2. -/
def ActorPotFinalizedIn (Q : SnapshotMap) (C : ActorId) : Prop :=
  forall A, PotDependsOn Q C A ->
    LMem A Q.dom /\ (forall x, x.target = A -> SnapUnreleased Q x -> SnapRelevant Q x)

/-- Decidable Boolean checker for `ActorPotFinalizedIn Q C`. -/
def actorPotFinalizedInB (Q : SnapshotMap) (C : ActorId) : Bool :=
  Q.dom.contains C && (snapActorUniverse Q).all (fun A =>
    !potDependsOnB Q C A || (Q.dom.contains A &&
      (snapAllRefs Q).all (fun x => !(x.target == A) || !snapUnreleasedB Q x || snapRelevantB Q x)))

/-- Soundness and completeness of `actorPotFinalizedInB` with respect to `ActorPotFinalizedIn`. -/
theorem actorPotFinalizedInB_eq_true_iff (Q : SnapshotMap) (C : ActorId) :
    actorPotFinalizedInB Q C = true <-> ActorPotFinalizedIn Q C :=
  actorClosedB_eq_true_iff Q (PotDependsOn Q) (potDependsOnB Q) (SnapUnreleased Q) (snapUnreleasedB Q)
    (potDependsOnB_eq_true_iff Q) (snapUnreleasedB_eq_true_iff Q) (fun _ h => snapUnreleased_mem_allRefs h)
    (fun _ => PotDependsOn.refl)
    (fun _ _ hC hd => match hd with
      | PotDependsOn.refl => mem_snapActorUniverse_of_dom hC
      | PotDependsOn.step _ hxo _ hu =>
        by rw [<- hxo]; exact (mem_snapActorUniverse_of_refs (snapUnreleased_mem_allRefs hu)).1) C

/-- Executable domain of Algorithm 2: actors in `Q.dom` satisfying `ActorPotFinalizedIn Q`. -/
def alg2Dom (Q : SnapshotMap) : List ActorId := Q.dom.filter (actorPotFinalizedInB Q)

/-- Algorithm 2: stale-snapshot heuristic returning a `StronglyFinalized` sub-map of `alg1 Q`. -/
def alg2 (Q : SnapshotMap) : SnapshotMap := restrictSnapshot Q (alg2Dom Q)

/-- Algorithm 2 produces a `StronglyFinalized` and `Finalized` sub-map contained in `alg1 Q`,
    with membership characterized by `ActorPotFinalizedIn`. -/
theorem alg2_sound_and_sub_alg1 (Q : SnapshotMap) :
    SnapSub (alg2 Q) (alg1 Q) /\ StronglyFinalized (alg2 Q) /\ Finalized (alg2 Q) /\
    (forall C, LMem C (alg2 Q).dom <-> ActorPotFinalizedIn Q C) := by
  have hdom : forall C, LMem C (alg2 Q).dom <-> ActorPotFinalizedIn Q C := fun C => by
    unfold alg2 alg2Dom
    simp only [LMem, mem_restrictSnapshot_dom_iff, List.mem_filter, actorPotFinalizedInB_eq_true_iff]
    exact Iff.intro (fun h => h.2.2)
      (fun h => And.intro (h C PotDependsOn.refl).1 (And.intro (h C PotDependsOn.refl).1 h))
  have hsf : StronglyFinalized (alg2 Q) := by
    intro B x hB hxt hu; have huQ := snapUnreleased_mono (restrictSnapshot_sub Q (alg2Dom Q)) hu
    have hBF := (hdom B).1 hB
    have hownD := (hdom x.owner).2
      (fun A hdep => hBF A (potDependsOn_trans (PotDependsOn.step PotDependsOn.refl rfl hxt huQ) hdep))
    have hA_d := ((mem_restrictSnapshot_dom_iff Q (alg2Dom Q) x.owner).1 hownD).2
    have hB_d : LMem x.target (alg2Dom Q) := by rw [hxt]; exact ((mem_restrictSnapshot_dom_iff Q (alg2Dom Q) B).1 hB).2
    cases (hBF B PotDependsOn.refl).2 x hxt huQ with | intro PhiA h1 =>
    cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
    exact Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
      (And.intro (by unfold alg2; rw [restrictSnapshot_get_eq hA_d]; exact hn.1)
        (And.intro (by unfold alg2; rw [restrictSnapshot_get_eq hB_d]; exact hn.2.1) hn.2.2))))
  have hfin := stronglyFinalized_implies_finalized hsf
  exact And.intro ((theorem7_7_alg1 Q).2.2.1 (alg2 Q) (restrictSnapshot_sub Q (alg2Dom Q)) hfin)
    (And.intro hsf (And.intro hfin hdom))

/-- Lemma 7.9 (Algorithm 2 soundness over staged snapshots): if finalized `Qf` was recorded before
    `t` and subsequent snapshots `Q'` agree on intersection and record non-`Qf` actors at `>= t`,
    then every `SnapUnreleased` refob in `snapUnion Q' Qf` targeting `B in Qf.dom` yields a genuine
    `SnapChain` in `Qf` (hence `SnapSub Qf (alg2 (snapUnion Q' Qf))`). -/
theorem lemma7_9_alg2_execution (E : Exec) {t tf : Nat} (htf : tf <= E.len)
    (Qf Q' : SnapshotMap) (tSnap tSnap' : ActorId -> Nat)
    (hrecF : forall A PhiA, Qf.get A = some PhiA -> tSnap A < t /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hfinF : Finalized Qf)
    (ht : t <= tf)
    (hagree : AgreeOnIntersect Q' Qf)
    (hrec' : forall A PhiA, Q'.get A = some PhiA ->
      LMem A Qf.dom \/ (t <= tSnap' A /\ tSnap' A < tf /\ E.evAt (tSnap' A) = Event.snapshot A PhiA)) :
    (forall B x, LMem B Qf.dom -> x.target = B -> SnapUnreleased (snapUnion Q' Qf) x ->
      SnapChain Qf x /\ SnapRelevant (snapUnion Q' Qf) x) /\
    SnapSub Qf (alg2 (snapUnion Q' Qf)) := by
  have hrecF_tf : forall A PhiA, Qf.get A = some PhiA ->
      tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA :=
    fun A PhiA h => And.intro (Nat.lt_of_lt_of_le (hrecF A PhiA h).1 ht) (hrecF A PhiA h).2
  have hinv68 := theorem6_8_finalized_invariant E htf Qf tSnap hrecF_tf hfinF tf (Nat.le_refl tf)
  have hsubR := snapSub_union_right hagree
  have hmain : forall B x, LMem B Qf.dom -> x.target = B -> SnapUnreleased (snapUnion Q' Qf) x ->
      SnapChain Qf x /\ SnapRelevant (snapUnion Q' Qf) x := by
    intro B x hB hxt hu
    have hch : SnapChain Qf x := by
      cases SnapshotMap.mem_dom_exists hB with | intro PhiB hFB =>
      cases hu with | intro PhiUB hU1 =>
      have hUeqB : PhiUB = PhiB := Option.some.inj (Eq.trans hU1.1.symm (by rw [hxt]; exact hsubR B PhiB hFB))
      have hFB1 : Qf.get B = some PhiUB := by rw [hUeqB]; exact hFB
      cases hU1.2.2 with
      | inl hc => exact snapChain_singleton (by rw [hxt]; exact hFB1) hc hU1.2.1
      | inr hcu =>
        cases hcu with | intro C hC1 => cases hC1 with | intro PhiC hC2 => cases hC2 with | intro y hy =>
        by_cases hCF : LMem C Qf.dom
        . cases SnapshotMap.mem_dom_exists hCF with | intro PhiFC hFC =>
          have hCeq : PhiC = PhiFC := Option.some.inj (Eq.trans hy.1.symm (hsubR C PhiFC hFC))
          have hFC1 : Qf.get C = some PhiC := by rw [hCeq]; exact hFC
          exact snapUnreleased_implies_snapChain_of_finalized E htf Qf tSnap hrecF_tf hinv68 hB hxt
            (Exists.intro PhiUB (And.intro (by rw [hxt]; exact hFB1)
              (And.intro hU1.2.1 (Or.inr (Exists.intro C (Exists.intro PhiC (Exists.intro y (And.intro hFC1 hy.2))))))))
        . exfalso
          have hQ'C : Q'.get C = some PhiC := by
            have h0 := hy.1; dsimp only [snapUnion] at h0
            cases hg : Q'.get C with
            | none => rw [hg] at h0; exact absurd (SnapshotMap.get_some_mem h0) hCF
            | some Phi => rw [hg] at h0; rw [Option.some.inj h0]
          cases hrec' C PhiC hQ'C with
          | inl hmem => exact hCF hmem
          | inr htm =>
            have htC_len := Nat.lt_of_lt_of_le htm.2.1 htf
            have hstepC := E.step_ok (tSnap' C) htC_len; rw [htm.2.2] at hstepC
            have hactC := (step_snapshot_inv hstepC).1
            have hfc := (exec_cfgInv E (Nat.le_of_lt htC_len)).facts_createdUsing C _ y x hactC hy.2
            have hy_un : UnreleasedInCfg (E.cfgAt (tSnap' C)) y := And.intro hfc.1
              (fun hr => (exec_cfgInv E (Nat.le_of_lt htC_len)).facts_active C _ y hactC hfc.2.2.2.2 |>.2.1
                ((exec_cfgInv E (Nat.le_of_lt htC_len)).rel_subset_deact y hr))
            have hBtC : tSnap B < tSnap' C := Nat.lt_of_lt_of_le (hrecF B PhiB hFB).1 htm.1
            have hy_ch := (hinv68 (tSnap' C) (Nat.le_of_lt htm.2.1) B hB hBtC).1 y hy_un
              (by rw [hfc.2.2.2.1, hxt])
            exact hCF (by rw [<- hfc.2.2.1]; exact (hfinF B y hB (by rw [hfc.2.2.2.1, hxt]) hy_ch).1)
    exact And.intro hch (snapRelevant_mono hsubR (hfinF B x hB hxt hch).2)
  refine And.intro hmain (fun B PhiB hFB => ?_)
  have hpot : ActorPotFinalizedIn (snapUnion Q' Qf) B := by
    intro A hdep
    have hAF : LMem A Qf.dom /\ (forall x, x.target = A -> SnapUnreleased (snapUnion Q' Qf) x ->
        SnapRelevant (snapUnion Q' Qf) x) := by
      induction hdep with
      | refl =>
        exact And.intro (SnapshotMap.get_some_mem hFB)
          (fun x hxt hu => (hmain B x (SnapshotMap.get_some_mem hFB) hxt hu).2)
      | @step B0 A0 x _ hxo hxt hu ih =>
        have hr := hmain B0 x ih.1 hxt hu
        have hownF : LMem A0 Qf.dom := by rw [<- hxo]; exact (hfinF B0 x ih.1 hxt hr.1).1
        exact And.intro hownF (fun y hyt huy => (hmain A0 y hownF hyt huy).2)
    exact And.intro (snapSub_dom hsubR hAF.1) hAF.2
  have hBdom := ((alg2_sound_and_sub_alg1 (snapUnion Q' Qf)).2.2.2 B).2 hpot
  have hBalg := ((mem_restrictSnapshot_dom_iff (snapUnion Q' Qf) (alg2Dom (snapUnion Q' Qf)) B).1 hBdom).2
  unfold alg2; rw [restrictSnapshot_get_eq hBalg]; exact hsubR B PhiB hFB

end MaximalSubsetsAndAlgorithms

end PNP.PlyukhinAgha22
