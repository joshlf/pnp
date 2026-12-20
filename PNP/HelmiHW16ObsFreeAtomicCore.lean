/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16RenamingModelCore

/-!
# Obstruction-Free Adaptive Renaming Atomic-Scan Core (Helmi-Higham-Woelfel 2014/2016)

This module formalizes the atomic-scan core of Section 6 (Obstruction-Free `(b - 1)`-Bounded
`k`-Adaptive Renaming, Algorithms 4 and 5) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Naming Sets and Deterministic `Update` (Algorithm 5) (Section 1):**
   - Canonical finite naming sets (`NamingSet n`), register triples (`RegVal n`), and deterministic
     maximum-index tie-breaking (`maxFin?`) resolving Lines 19, 24, and 27 of Algorithm 5 and
     Line 9 of Algorithm 4.
   - `obsUpdate_idemp`, `obsUpdate_all_eq`, and `obsUpdate_stable_write_own`: overwriting a
     `p`-owned register preserves a fixed point of `obsUpdate p`.
2. **Atomic-Scan `getName` (Algorithm 4) and Lemmas 6.1-6.6 (Section 2):**
   - `lemma_6_1_same_writer_order` (Lemma 6.1): if `i < j` hold distinct values written by `p`,
     the last write to `R[i]` precedes the last write to `R[j]`.
   - `lemma_6_2_core_invariant` (Lemma 6.2): over strict half-open write indices
     `(index(last_p), e]`, wrong registers have pairwise distinct writers
     (`|Wrong_p| = |Writer_p|`), every wrong writer wrote in `(index(last_p), e]`, and every
     non-first write in `(index(last_p), e]` includes `(p, n_p)`.
   - `lemma_6_3_wrong_empty` (Lemma 6.3), `lemma_6_4_name_distinctness` (Lemma 6.4),
     `obs_6_5_procs_wrote` (Observation 6.5), and `lemma_6_6_name_space` (Lemma 6.6).
3. **Solo Termination and Quadratic Write Bound (Section 3):**
   - `atom_solo_termination_writes`: every solo run of deterministic Algorithms 4+5 terminates
     after at most `b * (b + 1) / 2 + 1` writes from any configuration.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16ObsFreeAtomicCore

open PNP.HelmiHW16RenamingModelCore

/-! ## Section 1: Naming Sets, Register Values, `maxFin?`, and Deterministic `Update` (Alg 5) -/

/-- A naming set assigns at most one proposed name to each process `p : Fin n`. -/
structure NamingSet (n : Nat) where
  -- Partial map from process identifiers to proposed names.
  lookup : Fin n -> Option Nat

/-- Extensionality for `NamingSet`: equal lookups imply structural equality. -/
theorem NamingSet.ext {n : Nat} {s t : NamingSet n}
    (h : forall p : Fin n, s.lookup p = t.lookup p) : s = t := by
  cases s; cases t; congr; exact funext h

/-- Decidable equality on `NamingSet n` via finite enumeration of `Fin n`. -/
instance {n : Nat} : DecidableEq (NamingSet n) := fun a b =>
  if h : (List.finRange n).all (fun p => decide (a.lookup p = b.lookup p)) = true then
    isTrue (NamingSet.ext (fun p =>
      of_decide_eq_true (List.all_eq_true.mp h p (List.mem_finRange p))))
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun p _ => by
      subst heq; exact decide_eq_true rfl)))

/-- Empty naming set. -/
def NamingSet.empty {n : Nat} : NamingSet n := NamingSet.mk (fun _ => none)

/-- List of processes appearing in `Procs(S)`. -/
def NamingSet.procs {n : Nat} (s : NamingSet n) : List (Fin n) :=
  (List.finRange n).filter (fun p => (s.lookup p).isSome)

/-- Cardinality `|S| = |Procs(S)|` of a naming set. -/
def NamingSet.card {n : Nat} (s : NamingSet n) : Nat := s.procs.length

/-- List of names appearing in `Names(S)`. -/
def NamingSet.names {n : Nat} (s : NamingSet n) : List Nat :=
  (List.finRange n).filterMap s.lookup

/-- Smallest positive integer not appearing in `Names(S)` (Alg 4 Line 5). -/
def NamingSet.proposed {n : Nat} (s : NamingSet n) : Nat := minAbsentPos s.names

/-- Helper: `filterMap` length equals `filter (isSome . f)` length. -/
theorem length_filterMap_eq_filter_isSome {alpha beta : Type} (f : alpha -> Option beta)
    (xs : List alpha) :
    (xs.filterMap f).length = (xs.filter (fun x => (f x).isSome)).length := by
  induction xs with
  | nil => rfl
  | cons a _ ih => cases hfa : f a <;> simp [hfa, ih]

/-- `S.names` has length equal to `S.card`. -/
theorem NamingSet.length_names {n : Nat} (s : NamingSet n) : s.names.length = s.card :=
  length_filterMap_eq_filter_isSome s.lookup (List.finRange n)

/-- Membership in `S.procs` is equivalent to `(S.lookup p).isSome = true`. -/
theorem NamingSet.mem_procs {n : Nat} (s : NamingSet n) (p : Fin n) :
    Membership.mem s.procs p <-> (s.lookup p).isSome = true := by
  simp [NamingSet.procs, List.mem_finRange]

/-- `S.procs` has no duplicate elements. -/
theorem NamingSet.nodup_procs {n : Nat} (s : NamingSet n) : s.procs.Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership in `S.names` is equivalent to some process being mapped to that name. -/
theorem NamingSet.mem_names {n : Nat} (s : NamingSet n) (x : Nat) :
    Membership.mem s.names x <-> Exists fun p : Fin n => s.lookup p = some x := by
  simp only [NamingSet.names, List.mem_filterMap, List.mem_finRange, true_and]

/-- `S.proposed` lies in `{1, ..., S.card + 1}` and does not appear in `Names(S)`. -/
theorem NamingSet.proposed_spec {n : Nat} (s : NamingSet n) :
    1 <= s.proposed /\ s.proposed <= s.card + 1 /\
    forall p : Fin n, Not (s.lookup p = some s.proposed) := by
  have hs := minAbsentPos_spec s.names
  rw [s.length_names] at hs
  refine And.intro hs.1 (And.intro hs.2.1 (fun p hp =>
    hs.2.2 ((s.mem_names s.proposed).mpr (Exists.intro p hp))))

/-- If every process in `S.procs` belongs to `P` and `p` belongs to `P` with `S.lookup p = none`,
then `S.card + 1 <= P.length`. -/
theorem NamingSet.card_add_one_le {n : Nat} (s : NamingSet n) (P : List (Fin n)) (p : Fin n)
    (hp_mem : Membership.mem P p) (hp_none : s.lookup p = none)
    (hsub : forall q, (s.lookup q).isSome = true -> Membership.mem P q) :
    s.card + 1 <= P.length := by
  have hp_not : Not (Membership.mem s.procs p) := fun hm => by
    have his := (s.mem_procs p).mp hm; rw [hp_none] at his; cases his
  have hnd : (p :: s.procs).Nodup := List.nodup_cons.mpr (And.intro hp_not s.nodup_procs)
  have hle := nodup_subset_length_le hnd (fun q hq => by
    cases hq with
    | head => exact hp_mem
    | tail _ hq' => exact hsub q ((s.mem_procs q).mp hq'))
  simp only [List.length_cons] at hle
  exact hle

/-- Register value stored by Algorithms 4 and 5: triple `(set, writer, proposal)`. -/
structure RegVal (n : Nat) where
  -- Naming set stored in the register.
  nset : NamingSet n
  -- Writer process identifier, or `none` for initial `bot`.
  writer : Option (Fin n)
  -- Proposed name stored in the register.
  proposal : Nat

/-- Non-transporting decidable equality on `RegVal n` (avoids `Eq.rec` across `NamingSet.ext`
during kernel reduction). -/
instance {n : Nat} : DecidableEq (RegVal n) := fun a b =>
  match decEq a.nset b.nset, decEq a.writer b.writer, decEq a.proposal b.proposal with
  | isTrue h1, isTrue h2, isTrue h3 =>
    isTrue (by cases a; cases b; cases h1; cases h2; cases h3; rfl)
  | isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
  | _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
  | _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))

/-- Initial register value `(empty, bot, 1)` (Figure 2, Section 6). -/
def initRegVal {n : Nat} : RegVal n := RegVal.mk NamingSet.empty none 1

/-- Helper computing the largest index `< k` in `Fin b` satisfying boolean predicate `P`. -/
def maxFinAux {b : Nat} (P : Fin b -> Bool) : (k : Nat) -> k <= b -> Option (Fin b)
  | 0, _ => none
  | k + 1, hk =>
    let j : Fin b := Fin.mk k (by omega)
    if P j then some j else maxFinAux P k (by omega)

/-- Largest index `j : Fin b` satisfying `P j = true`, or `none` if none exists. -/
def maxFin? {b : Nat} (P : Fin b -> Bool) : Option (Fin b) :=
  maxFinAux P b (Nat.le_refl b)

/-- Characterization of `maxFinAux P k hk = some j`. -/
theorem maxFinAux_some_iff {b : Nat} (P : Fin b -> Bool) (k : Nat) (hk : k <= b) (j : Fin b) :
    maxFinAux P k hk = some j <->
      j.val < k /\ P j = true /\ forall i : Fin b, i.val < k -> P i = true -> i.val <= j.val := by
  induction k with
  | zero =>
    simp only [maxFinAux]
    exact Iff.intro (fun h => by cases h) (fun h => by omega)
  | succ m ih =>
    simp only [maxFinAux]
    let jm : Fin b := Fin.mk m (by omega)
    cases hpm : P jm with
    | true =>
      simp only [ite_true, Option.some.injEq]
      constructor
      . intro heq; subst heq
        exact And.intro (Nat.lt_succ_self m) (And.intro hpm (fun i hi _ => by dsimp only [jm]; omega))
      . intro h
        have hle : m <= j.val := h.2.2 jm (Nat.lt_succ_self m) hpm
        exact Fin.ext (by dsimp only [jm]; omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      constructor
      . intro h
        refine And.intro (by omega) (And.intro h.2.1 (fun i hi hpi => ?_))
        by_cases him : i.val = m
        . have hieq : i = jm := Fin.ext him; rw [hieq, hpm] at hpi; cases hpi
        . exact h.2.2 i (by omega) hpi
      . intro h
        have hne : Not (j.val = m) := fun hjm => by
          have hjeq : j = jm := Fin.ext hjm; rw [hjeq, hpm] at h; cases h.2.1
        exact And.intro (by omega) (And.intro h.2.1 (fun i hi hpi => h.2.2 i (by omega) hpi))

/-- Characterization of `maxFinAux P k hk = none`. -/
theorem maxFinAux_none_iff {b : Nat} (P : Fin b -> Bool) (k : Nat) (hk : k <= b) :
    maxFinAux P k hk = none <-> forall i : Fin b, i.val < k -> P i = false := by
  induction k with
  | zero =>
    simp only [maxFinAux]
    exact Iff.intro (fun _ i hi => by omega) (fun _ => trivial)
  | succ m ih =>
    simp only [maxFinAux]
    let jm : Fin b := Fin.mk m (by omega)
    cases hpm : P jm with
    | true =>
      simp only [ite_true]
      exact Iff.intro (fun h => by cases h)
        (fun hall => by have hf := hall jm (Nat.lt_succ_self m); rw [hpm] at hf; cases hf)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      constructor
      . intro hall i hi
        by_cases him : i.val = m
        . have hieq : i = jm := Fin.ext him; rw [hieq]; exact hpm
        . exact hall i (by omega)
      . intro hall i hi; exact hall i (by omega)

/-- Characterization of `maxFin? P = some j`. -/
theorem maxFin?_eq_some_iff {b : Nat} (P : Fin b -> Bool) (j : Fin b) :
    maxFin? P = some j <-> P j = true /\ forall i : Fin b, P i = true -> i.val <= j.val := by
  unfold maxFin?; rw [maxFinAux_some_iff]
  exact Iff.intro
    (fun h => And.intro h.2.1 (fun i hpi => h.2.2 i i.isLt hpi))
    (fun h => And.intro j.isLt (And.intro h.1 (fun i _ hpi => h.2 i hpi)))

/-- Characterization of `maxFin? P = none`. -/
theorem maxFin?_eq_none_iff {b : Nat} (P : Fin b -> Bool) :
    maxFin? P = none <-> forall i : Fin b, P i = false := by
  unfold maxFin?; rw [maxFinAux_none_iff]
  exact Iff.intro (fun h i => h i i.isLt) (fun h i _ => h i)

/-- If `P k = true`, then `maxFin? P` returns `some j` with `k <= j`. -/
theorem maxFin?_exists_of_true {b : Nat} (P : Fin b -> Bool) {k : Fin b} (hk : P k = true) :
    Exists fun j : Fin b => maxFin? P = some j /\ P j = true /\ k.val <= j.val := by
  cases hm : maxFin? P with
  | none => have hf := (maxFin?_eq_none_iff P).mp hm k; rw [hk] at hf; cases hf
  | some j =>
    have hs := (maxFin?_eq_some_iff P j).mp hm
    exact Exists.intro j (And.intro rfl (And.intro hs.1 (hs.2 k hk)))

/-- Whether some strictly smaller index `i < j` shares the same `writer` field as `j` in `view`. -/
def hasSameWriterBefore {n b : Nat} (view : Fin b -> RegVal n) (j : Fin b) : Bool :=
  (List.finRange b).any (fun i => decide (i.val < j.val /\ (view i).writer = (view j).writer))

/-- Specification of `hasSameWriterBefore`. -/
theorem hasSameWriterBefore_iff {n b : Nat} (view : Fin b -> RegVal n) (j : Fin b) :
    hasSameWriterBefore view j = true <->
      Exists fun i : Fin b => i.val < j.val /\ (view i).writer = (view j).writer := by
  simp only [hasSameWriterBefore, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Deterministic Algorithm 5 (`Update(S, view)`) with maximum-index tie-breaking at Lines 19, 24,
and 27. -/
def obsUpdate {n b : Nat} (id : Fin n) (S : NamingSet n) (view : Fin b -> RegVal n) :
    NamingSet n :=
  NamingSet.mk fun q =>
    if q = id then none
    else
      match maxFin? (fun j : Fin b => decide ((view j).writer = some q)) with
      | some j => some (view j).proposal
      | none =>
        match maxFin? (fun j : Fin b =>
            ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) with
        | some j => (view j).nset.lookup q
        | none =>
          match maxFin? (fun j : Fin b => ((view j).nset.lookup q).isSome) with
          | some j => (view j).nset.lookup q
          | none => S.lookup q

/-- `obsUpdate id S view` never includes `id` itself. -/
@[simp]
theorem obsUpdate_self {n b : Nat} (id : Fin n) (S : NamingSet n) (view : Fin b -> RegVal n) :
    (obsUpdate id S view).lookup id = none := by
  simp [obsUpdate]

/-- Step 1 of `obsUpdate`: if `q != id` is a writer in `view`, `obsUpdate` picks `q`'s proposal
from the maximum register written by `q`. -/
theorem obsUpdate_of_writer {n b : Nat} (id q : Fin n) (S : NamingSet n)
    (view : Fin b -> RegVal n) (hne : Not (q = id)) {k : Fin b} (hk : (view k).writer = some q) :
    Exists fun j : Fin b =>
      (view j).writer = some q /\ k.val <= j.val /\
      (obsUpdate id S view).lookup q = some (view j).proposal := by
  cases maxFin?_exists_of_true (fun j : Fin b => decide ((view j).writer = some q))
      (decide_eq_true hk) with
  | intro j hj =>
    refine Exists.intro j (And.intro (of_decide_eq_true hj.2.1) (And.intro hj.2.2 ?_))
    simp only [obsUpdate, hne, ite_false, hj.1]

/-- Step 2a of `obsUpdate`: if `q != id` is not a writer in `view`, and some pair `i < j` shares a
writer with `q` in `view[j].nset`, then `obsUpdate` picks `(view j*).nset.lookup q` for some `j*`
having a strictly smaller same-writer index `i* < j*`. -/
theorem obsUpdate_of_sameWriter {n b : Nat} (id q : Fin n) (S : NamingSet n)
    (view : Fin b -> RegVal n) (hne : Not (q = id))
    (hnoW : forall j : Fin b, Not ((view j).writer = some q))
    {i0 j0 : Fin b} (hij : i0.val < j0.val) (hw : (view i0).writer = (view j0).writer)
    (hmem : ((view j0).nset.lookup q).isSome = true) :
    Exists fun j : Fin b =>
      (Exists fun i : Fin b => i.val < j.val /\ (view i).writer = (view j).writer) /\
      ((view j).nset.lookup q).isSome = true /\
      (obsUpdate id S view).lookup q = (view j).nset.lookup q := by
  have hm1 : maxFin? (fun j : Fin b => decide ((view j).writer = some q)) = none :=
    (maxFin?_eq_none_iff _).mpr (fun j => decide_eq_false (hnoW j))
  have hcond : (((view j0).nset.lookup q).isSome && hasSameWriterBefore view j0) = true := by
    rw [hmem, Bool.true_and]
    exact (hasSameWriterBefore_iff view j0).mpr (Exists.intro i0 (And.intro hij hw))
  cases maxFin?_exists_of_true
      (fun j : Fin b => ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) hcond with
  | intro j hj =>
    have hboth := Bool.and_eq_true_iff.mp hj.2.1
    refine Exists.intro j (And.intro ((hasSameWriterBefore_iff view j).mp hboth.2)
      (And.intro hboth.1 ?_))
    simp only [obsUpdate, hne, ite_false, hm1, hj.1]

/-- Any process in `obsUpdate id S view` came from a register writer, a register naming set, or the
previous naming set `S`. -/
theorem obsUpdate_mem_source {n b : Nat} (id q : Fin n) (S : NamingSet n)
    (view : Fin b -> RegVal n) (hq : ((obsUpdate id S view).lookup q).isSome = true) :
    Not (q = id) /\
      ((Exists fun j : Fin b => (view j).writer = some q) \/
       (Exists fun j : Fin b => ((view j).nset.lookup q).isSome = true) \/
       (S.lookup q).isSome = true) := by
  by_cases hqi : q = id
  . subst hqi; simp only [obsUpdate_self, Option.isSome_none] at hq; cases hq
  . refine And.intro hqi ?_
    simp only [obsUpdate, hqi, ite_false] at hq
    cases hm1 : maxFin? (fun j : Fin b => decide ((view j).writer = some q)) with
    | some j =>
      exact Or.inl (Exists.intro j (of_decide_eq_true ((maxFin?_eq_some_iff _ j).mp hm1).1))
    | none =>
      rw [hm1] at hq
      cases hm2a : maxFin? (fun j : Fin b =>
          ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) with
      | some j =>
        exact Or.inr (Or.inl (Exists.intro j
          (Bool.and_eq_true_iff.mp ((maxFin?_eq_some_iff _ j).mp hm2a).1).1))
      | none =>
        rw [hm2a] at hq
        cases hm2b : maxFin? (fun j : Fin b => ((view j).nset.lookup q).isSome) with
        | some j => exact Or.inr (Or.inl (Exists.intro j ((maxFin?_eq_some_iff _ j).mp hm2b).1))
        | none => rw [hm2b] at hq; exact Or.inr (Or.inr hq)

/-- `obsUpdate` is idempotent on the same view. -/
theorem obsUpdate_idemp {n b : Nat} (id : Fin n) (S : NamingSet n) (view : Fin b -> RegVal n) :
    obsUpdate id (obsUpdate id S view) view = obsUpdate id S view := by
  apply NamingSet.ext; intro q
  by_cases hqi : q = id
  . subst hqi; simp
  . simp only [obsUpdate, hqi, ite_false]
    cases maxFin? (fun j : Fin b => decide ((view j).writer = some q)) with
    | some _ => rfl
    | none =>
      cases maxFin? (fun j : Fin b =>
          ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) with
      | some _ => rfl
      | none =>
        cases maxFin? (fun j : Fin b => ((view j).nset.lookup q).isSome) with
        | some _ => rfl
        | none => rfl

/-- When all registers hold `(S, id, prop)` and `S.lookup id = none`, `obsUpdate id S view = S`. -/
theorem obsUpdate_all_eq {n b : Nat} (id : Fin n) (S : NamingSet n) (prop : Nat)
    (view : Fin b -> RegVal n) (hself : S.lookup id = none)
    (hall : forall j : Fin b, view j = RegVal.mk S (some id) prop) :
    obsUpdate id S view = S := by
  apply NamingSet.ext; intro q
  by_cases hqi : q = id
  . subst hqi; rw [obsUpdate_self, hself]
  . simp only [obsUpdate, hqi, ite_false]
    have hm1 : maxFin? (fun j : Fin b => decide ((view j).writer = some q)) = none :=
      (maxFin?_eq_none_iff _).mpr (fun j => by rw [hall j]; simp [Ne.symm hqi])
    rw [hm1]; dsimp only
    cases maxFin? (fun j : Fin b =>
        ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) with
    | some j => dsimp only; rw [hall j]
    | none =>
      dsimp only
      cases maxFin? (fun j : Fin b => ((view j).nset.lookup q).isSome) with
      | some j => dsimp only; rw [hall j]
      | none => rfl

/-- Key solo-termination invariance lemma: if `S` is a fixed point of `obsUpdate id S view` and
register `pos` is currently owned by `id`, then overwriting `pos` with `(S, id, prop)` leaves `S`
a fixed point of `obsUpdate id`. -/
theorem obsUpdate_stable_write_own {n b : Nat} (id : Fin n) (S : NamingSet n) (prop : Nat)
    (view : Fin b -> RegVal n) (pos : Fin b)
    (hfix : obsUpdate id S view = S) (hown : (view pos).writer = some id) :
    obsUpdate id S (updateFn view pos (RegVal.mk S (some id) prop)) = S := by
  let view' := updateFn view pos (RegVal.mk S (some id) prop)
  have hwr_eq : forall j : Fin b, (view' j).writer = (view j).writer := fun j => by
    by_cases hjp : j = pos
    . subst hjp; simp [view', hown]
    . simp [view', hjp]
  have hsw_eq : forall j : Fin b, hasSameWriterBefore view' j = hasSameWriterBefore view j :=
    fun j => by simp only [hasSameWriterBefore]; congr 1; funext i; rw [hwr_eq i, hwr_eq j]
  apply NamingSet.ext; intro q
  have hfixq : (obsUpdate id S view).lookup q = S.lookup q := congrArg (fun x => x.lookup q) hfix
  by_cases hqi : q = id
  . subst hqi; rw [obsUpdate_self] at hfixq |-; exact hfixq
  . have hm1_eq :
        maxFin? (fun j : Fin b => decide ((view' j).writer = some q)) =
        maxFin? (fun j : Fin b => decide ((view j).writer = some q)) := by
      congr 1; funext j; rw [hwr_eq j]
    simp only [obsUpdate, hqi, ite_false] at hfixq |-
    rw [hm1_eq]
    cases hm1 : maxFin? (fun j : Fin b => decide ((view j).writer = some q)) with
    | some j =>
      rw [hm1] at hfixq; dsimp only at hfixq |-
      have hjw : (view j).writer = some q := of_decide_eq_true ((maxFin?_eq_some_iff _ j).mp hm1).1
      have hjne : Not (j = pos) := fun hjp => by
        subst hjp; rw [hown] at hjw; injection hjw with heq; exact hqi heq.symm
      rw [updateFn_other view _ hjne]; exact hfixq
    | none =>
      rw [hm1] at hfixq; dsimp only at hfixq |-
      cases hsq : S.lookup q with
      | none =>
        rw [hsq] at hfixq
        have hno_old : forall j : Fin b, ((view j).nset.lookup q).isSome = false := by
          intro j
          cases hjs : ((view j).nset.lookup q).isSome with
          | false => rfl
          | true =>
            exfalso
            cases hm2a : maxFin? (fun k : Fin b =>
                ((view k).nset.lookup q).isSome && hasSameWriterBefore view k) with
            | some k =>
              rw [hm2a] at hfixq; dsimp only at hfixq
              have hkb := (Bool.and_eq_true_iff.mp ((maxFin?_eq_some_iff _ k).mp hm2a).1).1
              rw [hfixq] at hkb; cases hkb
            | none =>
              rw [hm2a] at hfixq; dsimp only at hfixq
              cases maxFin?_exists_of_true (fun k : Fin b => ((view k).nset.lookup q).isSome) hjs with
              | intro k hk =>
                rw [hk.1] at hfixq; dsimp only at hfixq
                have hkb := hk.2.1; rw [hfixq] at hkb; cases hkb
        have hno_new : forall j : Fin b, ((view' j).nset.lookup q).isSome = false := fun j => by
          by_cases hjp : j = pos
          . subst hjp; simp [view', hsq]
          . dsimp only [view']; rw [updateFn_other view _ hjp]; exact hno_old j
        have hm2a' : maxFin? (fun j : Fin b =>
            ((view' j).nset.lookup q).isSome && hasSameWriterBefore view' j) = none :=
          (maxFin?_eq_none_iff _).mpr (fun j => by rw [hno_new j]; rfl)
        have hm2b' : maxFin? (fun j : Fin b => ((view' j).nset.lookup q).isSome) = none :=
          (maxFin?_eq_none_iff _).mpr hno_new
        rw [hm2a', hm2b']
      | some v =>
        have hpos_some : ((view' pos).nset.lookup q).isSome = true := by simp [view', hsq]
        have hmono : forall j : Fin b,
            ((view j).nset.lookup q).isSome = true -> ((view' j).nset.lookup q).isSome = true :=
          fun j hj => by
            by_cases hjp : j = pos
            . subst hjp; exact hpos_some
            . dsimp only [view']; rw [updateFn_other view _ hjp]; exact hj
        cases hm2a' : maxFin? (fun j : Fin b =>
            ((view' j).nset.lookup q).isSome && hasSameWriterBefore view' j) with
        | some j =>
          dsimp only
          by_cases hjp : j = pos
          . subst hjp; simp [hsq]
          . have hj' := (maxFin?_eq_some_iff _ j).mp hm2a'
            have hj_old : (((view j).nset.lookup q).isSome && hasSameWriterBefore view j) = true := by
              have h1 := hj'.1; dsimp only [view'] at h1; rw [updateFn_other view _ hjp, hsw_eq j] at h1; exact h1
            have hm2a_old : maxFin? (fun k : Fin b =>
                ((view k).nset.lookup q).isSome && hasSameWriterBefore view k) = some j :=
              (maxFin?_eq_some_iff _ j).mpr (And.intro hj_old (fun k hk => by
                have hkb := Bool.and_eq_true_iff.mp hk
                apply hj'.2 k; rw [hsw_eq k, hmono k hkb.1, hkb.2]; rfl))
            rw [hm2a_old] at hfixq; dsimp only at hfixq
            rw [updateFn_other view _ hjp, hfixq, hsq]
        | none =>
          dsimp only
          have hm2a_old : maxFin? (fun k : Fin b =>
              ((view k).nset.lookup q).isSome && hasSameWriterBefore view k) = none :=
            (maxFin?_eq_none_iff _).mpr (fun k => by
              cases hk : (((view k).nset.lookup q).isSome && hasSameWriterBefore view k) with
              | false => rfl
              | true =>
                exfalso
                have hkb := Bool.and_eq_true_iff.mp hk
                have hf := (maxFin?_eq_none_iff _).mp hm2a' k
                rw [hsw_eq k, hmono k hkb.1, hkb.2] at hf; cases hf)
          rw [hm2a_old] at hfixq; dsimp only at hfixq
          cases hm2b' : maxFin? (fun j : Fin b => ((view' j).nset.lookup q).isSome) with
          | none =>
            have hf := (maxFin?_eq_none_iff _).mp hm2b' pos; rw [hpos_some] at hf
          | some j =>
            dsimp only
            by_cases hjp : j = pos
            . subst hjp; simp [hsq]
            . have hj' := (maxFin?_eq_some_iff _ j).mp hm2b'
              have hj_old : ((view j).nset.lookup q).isSome = true := by
                have h1 := hj'.1; dsimp only [view'] at h1; rw [updateFn_other view _ hjp] at h1; exact h1
              have hm2b_old : maxFin? (fun k : Fin b => ((view k).nset.lookup q).isSome) = some j :=
                (maxFin?_eq_some_iff _ j).mpr (And.intro hj_old (fun k hk => hj'.2 k (hmono k hk)))
              rw [hm2b_old] at hfixq; dsimp only at hfixq
              rw [updateFn_other view _ hjp, hfixq, hsq]

/-- Deterministic write-position selection (Alg 4 Lines 6-9, maximum-index tie-breaking). -/
def obsChoosePos {n b : Nat} (hb : 0 < b) (id : Fin n) (S : NamingSet n) (prop : Nat)
    (view : Fin b -> RegVal n) : Fin b :=
  let target := RegVal.mk S (some id) prop
  match maxFin? (fun i : Fin b => decide ((view i).writer = some id /\ Not (view i = target))) with
  | some i => i
  | none =>
    match maxFin? (fun j : Fin b => decide (Not (view j = target))) with
    | some j => j
    | none => Fin.mk 0 hb

/-! ## Section 2: Atomic-Scan Algorithm 4+5 Model and Lemmas 6.1-6.6 -/

/-- Local process state for the atomic-scan version of Algorithms 4 and 5. -/
inductive AtomProcState (n b : Nat) where
  -- Process has not yet invoked `getName()`.
  | idle
  -- Process is poised to write `(S, p, prop)` into `R[pos]`.
  | poisedWrite (S : NamingSet n) (prop : Nat) (pos : Fin b) (hasScanned : Bool)
  -- Process just wrote and is poised to execute an atomic `scan()`.
  | poisedScan (S : NamingSet n) (prop : Nat) (pos : Fin b)
  -- Process has completed `getName()` and returned name `ret`.
  | done (ret : Nat)

/-- Non-transporting decidable equality on `AtomProcState n b` (avoids `Eq.rec` across
`NamingSet.ext` during kernel reduction). -/
instance {n b : Nat} : DecidableEq (AtomProcState n b) := fun a c =>
  match a, c with
  | AtomProcState.idle, AtomProcState.idle => isTrue rfl
  | AtomProcState.poisedWrite s1 p1 pos1 h1, AtomProcState.poisedWrite s2 p2 pos2 h2 =>
    match decEq s1 s2, decEq p1 p2, decEq pos1 pos2, decEq h1 h2 with
    | isTrue e1, isTrue e2, isTrue e3, isTrue e4 =>
      isTrue (by cases e1; cases e2; cases e3; cases e4; rfl)
    | isFalse h, _, _, _ => isFalse (fun heq => h (by cases heq; rfl))
    | _, isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
    | _, _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
    | _, _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | AtomProcState.poisedScan s1 p1 pos1, AtomProcState.poisedScan s2 p2 pos2 =>
    match decEq s1 s2, decEq p1 p2, decEq pos1 pos2 with
    | isTrue e1, isTrue e2, isTrue e3 =>
      isTrue (by cases e1; cases e2; cases e3; rfl)
    | isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
    | _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
    | _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | AtomProcState.done r1, AtomProcState.done r2 =>
    match decEq r1 r2 with
    | isTrue e => isTrue (by cases e; rfl)
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | AtomProcState.idle, AtomProcState.poisedWrite _ _ _ _ => isFalse (fun h => by cases h)
  | AtomProcState.idle, AtomProcState.poisedScan _ _ _ => isFalse (fun h => by cases h)
  | AtomProcState.idle, AtomProcState.done _ => isFalse (fun h => by cases h)
  | AtomProcState.poisedWrite _ _ _ _, AtomProcState.idle => isFalse (fun h => by cases h)
  | AtomProcState.poisedWrite _ _ _ _, AtomProcState.poisedScan _ _ _ =>
    isFalse (fun h => by cases h)
  | AtomProcState.poisedWrite _ _ _ _, AtomProcState.done _ => isFalse (fun h => by cases h)
  | AtomProcState.poisedScan _ _ _, AtomProcState.idle => isFalse (fun h => by cases h)
  | AtomProcState.poisedScan _ _ _, AtomProcState.poisedWrite _ _ _ _ =>
    isFalse (fun h => by cases h)
  | AtomProcState.poisedScan _ _ _, AtomProcState.done _ => isFalse (fun h => by cases h)
  | AtomProcState.done _, AtomProcState.idle => isFalse (fun h => by cases h)
  | AtomProcState.done _, AtomProcState.poisedWrite _ _ _ _ => isFalse (fun h => by cases h)
  | AtomProcState.done _, AtomProcState.poisedScan _ _ _ => isFalse (fun h => by cases h)

/-- Global configuration of atomic-scan Algorithms 4 and 5. -/
structure AtomConfig (n b : Nat) where
  -- Local state of each process `p : Fin n`.
  proc : Fin n -> AtomProcState n b
  -- Current value of each shared register `r : Fin b`.
  reg : Fin b -> RegVal n

/-- Initial configuration of atomic-scan Algorithms 4 and 5. -/
def atomInitCfg (n b : Nat) : AtomConfig n b :=
  AtomConfig.mk (fun _ => AtomProcState.idle) (fun _ => initRegVal)

/-- Post-scan transition of process `p` given its previous naming set `S` and scanned `view`. -/
def applyObsScan {n b : Nat} (hb : 0 < b) (p : Fin n) (S : NamingSet n)
    (view : Fin b -> RegVal n) : AtomProcState n b :=
  let S' := obsUpdate p S view
  let prop' := S'.proposed
  let target := RegVal.mk S' (some p) prop'
  let allEq := (List.finRange b).all (fun j => decide (view j = target))
  if b <= S'.card + 1 then AtomProcState.done (b + p.val)
  else if allEq = true then AtomProcState.done prop'
  else AtomProcState.poisedWrite S' prop' (obsChoosePos hb p S' prop' view) true

/-- Execute one atomic step of process `p` in atomic-scan Algorithms 4 and 5. -/
def atomStep {n b : Nat} (hb : 0 < b) (C : AtomConfig n b) (p : Fin n) : AtomConfig n b :=
  match C.proc p with
  | AtomProcState.idle =>
    AtomConfig.mk
      (updateFn C.proc p (AtomProcState.poisedWrite NamingSet.empty 1 (Fin.mk 0 hb) false)) C.reg
  | AtomProcState.poisedWrite S prop pos _ =>
    AtomConfig.mk
      (updateFn C.proc p (AtomProcState.poisedScan S prop pos))
      (updateFn C.reg pos (RegVal.mk S (some p) prop))
  | AtomProcState.poisedScan S _ _ =>
    AtomConfig.mk (updateFn C.proc p (applyObsScan hb p S C.reg)) C.reg
  | AtomProcState.done _ => C

/-- Execute a finite process schedule in atomic-scan Algorithms 4 and 5. -/
def atomExec {n b : Nat} (hb : 0 < b) : AtomConfig n b -> List (Fin n) -> AtomConfig n b
  | C, [] => C
  | C, p :: rest => atomExec hb (atomStep hb C p) rest

/-- Concatenation law for `atomExec`. -/
theorem atomExec_append {n b : Nat} (hb : 0 < b) (C : AtomConfig n b) (s1 s2 : List (Fin n)) :
    atomExec hb C (s1 ++ s2) = atomExec hb (atomExec hb C s1) s2 := by
  induction s1 generalizing C with
  | nil => rfl
  | cons p _ ih => exact ih (atomStep hb C p)

/-- Configuration reached after executing the first `t` steps of `trace` from `atomInitCfg`. -/
def atomCfgAt {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat) : AtomConfig n b :=
  atomExec hb (atomInitCfg n b) (trace.take t)

/-- Stepping `atomCfgAt` from `t` to `t + 1` when `t < trace.length`. -/
theorem atomCfgAt_succ {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) {t : Nat}
    (ht : t < trace.length) :
    atomCfgAt hb trace (t + 1) = atomStep hb (atomCfgAt hb trace t) (trace[t]'ht) := by
  unfold atomCfgAt; rw [List.take_succ_eq_append_getElem ht, atomExec_append]; rfl

/-- Witness that step `t` is an effective write by `p` of value `v` to register `r`. -/
inductive IsAtomWrite {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat)
    (p : Fin n) (r : Fin b) (v : RegVal n) : Prop where
  -- Process `p` steps from `poisedWrite S prop r hs` at index `t`.
  | mk (ht : t < trace.length) (hp : trace[t]'ht = p) (S : NamingSet n) (prop : Nat)
      (hs : Bool) (hst : (atomCfgAt hb trace t).proc p = AtomProcState.poisedWrite S prop r hs)
      (hv : v = RegVal.mk S (some p) prop)

/-- Witness that step `t` is an effective atomic scan by `p` with pre-scan naming set `S`. -/
inductive IsAtomScan {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat)
    (p : Fin n) (S : NamingSet n) : Prop where
  -- Process `p` steps from `poisedScan S prop pos` at index `t`.
  | mk (ht : t < trace.length) (hp : trace[t]'ht = p) (prop : Nat) (pos : Fin b)
      (hst : (atomCfgAt hb trace t).proc p = AtomProcState.poisedScan S prop pos)

/-- Boolean indicator of whether step `t` is an effective write in `trace`. -/
def isAtomWriteBool {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat) : Bool :=
  if ht : t < trace.length then
    match (atomCfgAt hb trace t).proc (trace[t]'ht) with
    | AtomProcState.poisedWrite _ _ _ _ => true
    | _ => false
  else false

/-- Number of effective writes performed in the first `t` steps of `trace` (register configuration
index `C_e` in the paper). -/
def atomWriteCount {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) : Nat -> Nat
  | 0 => 0
  | t + 1 => atomWriteCount hb trace t + if isAtomWriteBool hb trace t then 1 else 0

/-- `atomWriteCount` is monotone in the step index. -/
theorem atomWriteCount_mono {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} (h : t1 <= t2) :
    atomWriteCount hb trace t1 <= atomWriteCount hb trace t2 := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact Nat.le_refl 0
  | succ k ih =>
    by_cases heq : t1 = k + 1
    . subst heq; exact Nat.le_refl _
    . have hle := ih (by omega); simp only [atomWriteCount]; omega

/-- Every effective write strictly increases `atomWriteCount` by `1`. -/
theorem atomWriteCount_step_of_write {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} {p : Fin n} {r : Fin b} {v : RegVal n} (hw : IsAtomWrite hb trace t p r v) :
    atomWriteCount hb trace (t + 1) = atomWriteCount hb trace t + 1 := by
  cases hw with
  | mk ht hp _ _ _ hst _ =>
    simp only [atomWriteCount, isAtomWriteBool, ht, dite_true, hp, hst, ite_true]

/-- If `tw` is an effective write with `t0 <= tw < t`, its 1-based write index lies in the strict
half-open interval `(atomWriteCount hb trace t0, atomWriteCount hb trace t]`. -/
theorem atomWriteIdx_in_halfOpen {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t0 tw t : Nat} {p : Fin n} {r : Fin b} {v : RegVal n}
    (hw : IsAtomWrite hb trace tw p r v) (h1 : t0 <= tw) (h2 : tw < t) :
    atomWriteCount hb trace t0 < atomWriteCount hb trace (tw + 1) /\
    atomWriteCount hb trace (tw + 1) <= atomWriteCount hb trace t := by
  have hs := atomWriteCount_step_of_write hb trace hw
  have hm1 := atomWriteCount_mono hb trace h1
  have hm2 := atomWriteCount_mono hb trace (by omega : tw + 1 <= t)
  omega

/-- A step by `q != p` leaves `p`'s local state unchanged. -/
theorem atomStep_proc_other {n b : Nat} (hb : 0 < b) (C : AtomConfig n b) {p q : Fin n}
    (hne : Not (p = q)) : (atomStep hb C q).proc p = C.proc p := by
  dsimp only [atomStep]
  cases C.proc q <;> simp [hne]

/-- A step that does not write register `r` leaves `reg r` unchanged. -/
theorem atomCfgAt_reg_eq_of_not_write {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t < trace.length) (r : Fin b)
    (hnw : forall p v, Not (IsAtomWrite hb trace t p r v)) :
    (atomCfgAt hb trace (t + 1)).reg r = (atomCfgAt hb trace t).reg r := by
  rw [atomCfgAt_succ hb trace ht]
  dsimp only [atomStep]
  cases hpr : (atomCfgAt hb trace t).proc (trace[t]'ht) with
  | poisedWrite S prop pos hs =>
    by_cases hrp : r = pos
    . subst hrp
      exact False.elim (hnw (trace[t]'ht) (RegVal.mk S (some (trace[t]'ht)) prop)
        (IsAtomWrite.mk ht rfl S prop hs hpr rfl))
    . exact updateFn_other _ _ hrp
  | idle => rfl
  | poisedScan _ _ _ => rfl
  | done _ => rfl

/-- If no write to register `r` occurs in `[t1, t2)`, then `reg r` at `t2` equals `reg r` at `t1`. -/
theorem atomCfgAt_reg_stable {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} (h12 : t1 <= t2) (ht2 : t2 <= trace.length) (r : Fin b)
    (hnw : forall k p v, t1 <= k -> k < t2 -> Not (IsAtomWrite hb trace k p r v)) :
    (atomCfgAt hb trace t2).reg r = (atomCfgAt hb trace t1).reg r := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    by_cases heq : t1 = m + 1
    . subst heq; rfl
    . rw [atomCfgAt_reg_eq_of_not_write hb trace (by omega) r
        (fun p v hw => hnw m p v (by omega) (Nat.lt_succ_self m) hw)]
      exact ih (by omega) (by omega) (fun k p v hk1 hk2 => hnw k p v hk1 (by omega))

/-- Every effective write to register `r` sets `reg r` to the written value at `t + 1`. -/
theorem atomCfgAt_reg_of_write {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} {p : Fin n} {r : Fin b} {v : RegVal n} (hw : IsAtomWrite hb trace t p r v) :
    (atomCfgAt hb trace (t + 1)).reg r = v := by
  cases hw with
  | mk ht hp _ _ _ hst hv =>
    rw [atomCfgAt_succ hb trace ht, hp]
    dsimp only [atomStep]; rw [hst, hv]; exact updateFn_same _ _ _

/-- Each step writes at most one register with a unique writer and value. -/
theorem isAtomWrite_unique {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} {p1 p2 : Fin n} {r1 r2 : Fin b} {v1 v2 : RegVal n}
    (h1 : IsAtomWrite hb trace t p1 r1 v1) (h2 : IsAtomWrite hb trace t p2 r2 v2) :
    p1 = p2 /\ r1 = r2 /\ v1 = v2 := by
  cases h1 with
  | mk _ hp1 _ _ _ hst1 hv1 =>
    cases h2 with
    | mk _ hp2 _ _ _ hst2 hv2 =>
      have hp : p1 = p2 := hp1.symm.trans hp2
      subst hp
      have heq := hst1.symm.trans hst2
      injection heq with hS hpr hr _
      subst hS; subst hpr; subst hr
      exact And.intro rfl (And.intro rfl (hv1.trans hv2.symm))

/-- A step cannot be both an effective scan and an effective write. -/
theorem not_scan_and_write {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} {p q : Fin n} {S : NamingSet n} {r : Fin b} {v : RegVal n}
    (hs : IsAtomScan hb trace t p S) (hw : IsAtomWrite hb trace t q r v) : False := by
  cases hs with
  | mk _ hsp _ _ hsts =>
    cases hw with
    | mk _ hwp _ _ _ hstw _ =>
      have hpq : p = q := hsp.symm.trans hwp
      subst hpq; rw [hsts] at hstw; cases hstw

/-- Every effective write sets `v.writer = some p`. -/
theorem isAtomWrite_writer {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} {p : Fin n} {r : Fin b} {v : RegVal n} (hw : IsAtomWrite hb trace t p r v) :
    v.writer = some p := by
  cases hw with | mk _ _ _ _ _ _ hv => rw [hv]

/-- If `(atomCfgAt hb trace t).reg r` differs from its value at `t0 <= t`, then there exists a
last effective write to `r` in `[t0, t)` writing `(atomCfgAt hb trace t).reg r`. -/
theorem exists_last_write_since {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t0 t : Nat} (h0t : t0 <= t) (ht : t <= trace.length) (r : Fin b)
    (hdiff : Not ((atomCfgAt hb trace t).reg r = (atomCfgAt hb trace t0).reg r)) :
    Exists fun tw => Exists fun p =>
      t0 <= tw /\ tw < t /\
      IsAtomWrite hb trace tw p r ((atomCfgAt hb trace t).reg r) /\
      forall k q v, tw < k -> k < t -> Not (IsAtomWrite hb trace k q r v) := by
  induction t with
  | zero =>
    have h0 : t0 = 0 := by omega
    subst h0; exact False.elim (hdiff rfl)
  | succ m ih =>
    by_cases htm : t0 = m + 1
    . subst htm; exact False.elim (hdiff rfl)
    . by_cases hwm : Exists fun p => Exists fun v => IsAtomWrite hb trace m p r v
      . cases hwm with
        | intro p hp =>
          cases hp with
          | intro v hv =>
            rw [atomCfgAt_reg_of_write hb trace hv]
            exact Exists.intro m (Exists.intro p (And.intro (by omega)
              (And.intro (Nat.lt_succ_self m) (And.intro hv (fun k _ _ hk1 hk2 => by omega)))))
      . have hnw : forall p v, Not (IsAtomWrite hb trace m p r v) :=
          fun p v hw => hwm (Exists.intro p (Exists.intro v hw))
        have hreg := atomCfgAt_reg_eq_of_not_write hb trace (by omega) r hnw
        rw [hreg] at hdiff |-
        cases ih (by omega) (by omega) hdiff with
        | intro tw h1 =>
          cases h1 with
          | intro p h2 =>
            refine Exists.intro tw (Exists.intro p
              (And.intro h2.1 (And.intro (by omega) (And.intro h2.2.2.1 (fun k q v hk1 hk2 => ?_)))))
            by_cases hkm : k = m
            . subst hkm; exact hnw q v
            . exact h2.2.2.2 k q v hk1 (by omega)

/-- Every register with `writer = some p` at step `t` has a last write before `t` by `p`. -/
theorem exists_last_write_of_writer {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) (r : Fin b) (p : Fin n)
    (hw : ((atomCfgAt hb trace t).reg r).writer = some p) :
    Exists fun tw =>
      tw < t /\
      IsAtomWrite hb trace tw p r ((atomCfgAt hb trace t).reg r) /\
      forall k q v, tw < k -> k < t -> Not (IsAtomWrite hb trace k q r v) := by
  have hdiff : Not ((atomCfgAt hb trace t).reg r = (atomCfgAt hb trace 0).reg r) := fun heq => by
    have h0 : ((atomCfgAt hb trace 0).reg r).writer = none := rfl
    rw [heq, h0] at hw; cases hw
  cases exists_last_write_since hb trace (Nat.zero_le t) ht r hdiff with
  | intro tw h1 =>
    cases h1 with
    | intro p' h2 =>
      have hp' : p' = p := by
        have hwr := isAtomWrite_writer hb trace h2.2.2.1
        rw [hw] at hwr; injection hwr with heq; exact heq.symm
      subst hp'
      exact Exists.intro tw (And.intro h2.2.1 (And.intro h2.2.2.1 h2.2.2.2))

/-- Once process `p` leaves `idle`, it never returns to `idle`. -/
theorem atomCfgAt_nonidle_persist {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} (h12 : t1 <= t2) (ht2 : t2 <= trace.length) (p : Fin n)
    (hni : Not ((atomCfgAt hb trace t1).proc p = AtomProcState.idle)) :
    Not ((atomCfgAt hb trace t2).proc p = AtomProcState.idle) := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact hni
  | succ m ih =>
    by_cases htm : t1 = m + 1
    . subst htm; exact hni
    . have hm_ni := ih (by omega) (by omega)
      rw [atomCfgAt_succ hb trace (by omega)]
      by_cases hpq : p = trace[m]'(by omega)
      . rw [<- hpq]; dsimp only [atomStep]
        cases hpm : (atomCfgAt hb trace m).proc p with
        | idle => exact False.elim (hm_ni hpm)
        | poisedWrite _ _ _ _ => simp
        | poisedScan S _ _ =>
          simp only [updateFn_same, applyObsScan]
          split
          . intro h; cases h
          . split <;> (intro h; cases h)
        | done _ => dsimp only; rw [hpm]; intro h; cases h
      . rw [atomStep_proc_other hb _ hpq]; exact hm_ni

/-- Once process `p` reaches `done x`, it stays `done x` forever. -/
theorem atomCfgAt_done_persist {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} (h12 : t1 <= t2) (ht2 : t2 <= trace.length) (p : Fin n) (x : Nat)
    (hd : (atomCfgAt hb trace t1).proc p = AtomProcState.done x) :
    (atomCfgAt hb trace t2).proc p = AtomProcState.done x := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact hd
  | succ m ih =>
    by_cases htm : t1 = m + 1
    . subst htm; exact hd
    . have hm_done := ih (by omega) (by omega)
      rw [atomCfgAt_succ hb trace (by omega)]
      by_cases hpq : p = trace[m]'(by omega)
      . rw [<- hpq]; dsimp only [atomStep]; rw [hm_done]; exact hm_done
      . rw [atomStep_proc_other hb _ hpq]; exact hm_done

/-- Whenever process `p` is in `poisedWrite` at `t2` after being in `poisedScan` at `t1 <= t2`,
there exists a last effective scan `ts` by `p` in `[t1, t2)` whose `applyObsScan` equals
`(atomCfgAt hb trace t2).proc p`. -/
theorem exists_last_scan_before_poisedWrite {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} (h12 : t1 <= t2) (ht2 : t2 <= trace.length) (p : Fin n)
    {S1 S2 : NamingSet n} {prop1 prop2 : Nat} {pos1 pos2 : Fin b} {hs2 : Bool}
    (hp1 : (atomCfgAt hb trace t1).proc p = AtomProcState.poisedScan S1 prop1 pos1)
    (hp2 : (atomCfgAt hb trace t2).proc p = AtomProcState.poisedWrite S2 prop2 pos2 hs2) :
    Exists fun ts => Exists fun Ss =>
      t1 <= ts /\ ts < t2 /\ IsAtomScan hb trace ts p Ss /\
      applyObsScan hb p Ss (atomCfgAt hb trace ts).reg =
        AtomProcState.poisedWrite S2 prop2 pos2 hs2 := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; rw [hp1] at hp2; cases hp2
  | succ m ih =>
    by_cases htm : t1 = m + 1
    . subst htm; rw [hp1] at hp2; cases hp2
    . have hm_lt : m < trace.length := by omega
      rw [atomCfgAt_succ hb trace hm_lt] at hp2
      by_cases hpq : p = trace[m]'hm_lt
      . rw [<- hpq] at hp2
        dsimp only [atomStep] at hp2
        cases hpm : (atomCfgAt hb trace m).proc p with
        | idle =>
          exact False.elim (atomCfgAt_nonidle_persist hb trace (t1 := t1) (t2 := m) (by omega) (by omega) p
            (by rw [hp1]; intro h; cases h) hpm)
        | poisedWrite _ _ _ _ => rw [hpm] at hp2; simp at hp2
        | poisedScan Ss pr' po' =>
          rw [hpm] at hp2; simp only [updateFn_same] at hp2
          exact Exists.intro m (Exists.intro Ss (And.intro (by omega)
            (And.intro (Nat.lt_succ_self m)
              (And.intro (IsAtomScan.mk hm_lt hpq.symm pr' po' hpm) hp2))))
        | done _ => rw [hpm] at hp2; dsimp only at hp2; rw [hpm] at hp2; cases hp2
      . rw [atomStep_proc_other hb _ hpq] at hp2
        cases ih (by omega) (by omega) hp2 with
        | intro ts h1 =>
          cases h1 with
          | intro Ss h2 =>
            exact Exists.intro ts (Exists.intro Ss (And.intro h2.1 (And.intro (by omega) h2.2.2)))

/-- Lemma 6.1 (Paper Lemma `important`): if `i < j`, both `R[i]` and `R[j]` have writer `p`, and
`R[i] != R[j]` at step `t`, then the last write to `R[i]` strictly precedes the last write to
`R[j]`, and both are performed by `p`. -/
theorem lemma_6_1_same_writer_order {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) {i j : Fin b} (hij : i.val < j.val)
    (p : Fin n)
    (hwi : ((atomCfgAt hb trace t).reg i).writer = some p)
    (hwj : ((atomCfgAt hb trace t).reg j).writer = some p)
    (hne : Not ((atomCfgAt hb trace t).reg i = (atomCfgAt hb trace t).reg j)) :
    Exists fun ti => Exists fun tj =>
      ti < tj /\ tj < t /\
      IsAtomWrite hb trace ti p i ((atomCfgAt hb trace t).reg i) /\
      IsAtomWrite hb trace tj p j ((atomCfgAt hb trace t).reg j) /\
      (forall k q v, ti < k -> k < t -> Not (IsAtomWrite hb trace k q i v)) /\
      (forall k q v, tj < k -> k < t -> Not (IsAtomWrite hb trace k q j v)) := by
  cases exists_last_write_of_writer hb trace ht i p hwi with
  | intro ti hti =>
    cases exists_last_write_of_writer hb trace ht j p hwj with
    | intro tj htj =>
      have hne_t : Not (ti = tj) := fun heq => by
        subst heq
        have hu := isAtomWrite_unique hb trace hti.2.1 htj.2.1
        have hval : i.val = j.val := congrArg Fin.val hu.2.1
        omega
      have hlt : ti < tj := by
        by_cases hlt' : ti < tj
        . exact hlt'
        . exfalso
          cases htj.2.1 with
          | mk htj_len htj_p Sj propj _ hstj _ =>
            have hp_scan : (atomCfgAt hb trace (tj + 1)).proc p =
                AtomProcState.poisedScan Sj propj j := by
              rw [atomCfgAt_succ hb trace htj_len, htj_p]
              dsimp only [atomStep]; rw [hstj]; exact updateFn_same _ _ _
            cases hti.2.1 with
            | mk _ _ Si propi _ hsti hvi =>
              cases exists_last_scan_before_poisedWrite hb trace (by omega) (by omega) p
                  hp_scan hsti with
              | intro ts hts =>
                cases hts with
                | intro Ss hSs =>
                  have hregj_ts : (atomCfgAt hb trace ts).reg j = (atomCfgAt hb trace t).reg j := by
                    symm
                    exact atomCfgAt_reg_stable hb trace (by omega) ht j
                      (fun k q v hk1 hk2 => htj.2.2 k q v (by omega) hk2)
                  have happ := hSs.2.2.2
                  dsimp only [applyObsScan] at happ
                  split at happ
                  . cases happ
                  . split at happ
                    . cases happ
                    . injection happ with hS' hpr' hpos' _
                      have htar : RegVal.mk (obsUpdate p Ss (atomCfgAt hb trace ts).reg) (some p)
                          (obsUpdate p Ss (atomCfgAt hb trace ts).reg).proposed =
                          (atomCfgAt hb trace t).reg i := by
                        rw [hpr', hS', <- hvi]
                      have hcond_j : decide ((((atomCfgAt hb trace ts).reg j).writer = some p) /\
                          Not ((atomCfgAt hb trace ts).reg j =
                            RegVal.mk (obsUpdate p Ss (atomCfgAt hb trace ts).reg) (some p)
                              (obsUpdate p Ss (atomCfgAt hb trace ts).reg).proposed)) = true := by
                        rw [hregj_ts, htar]
                        exact decide_eq_true (And.intro hwj (fun heq => hne heq.symm))
                      cases maxFin?_exists_of_true
                          (fun k : Fin b => decide ((((atomCfgAt hb trace ts).reg k).writer = some p) /\
                            Not ((atomCfgAt hb trace ts).reg k =
                              RegVal.mk (obsUpdate p Ss (atomCfgAt hb trace ts).reg) (some p)
                                (obsUpdate p Ss (atomCfgAt hb trace ts).reg).proposed))) hcond_j with
                      | intro jmax hjmax =>
                        dsimp only [obsChoosePos] at hpos'
                        rw [hjmax.1] at hpos'
                        have hval : j.val <= i.val := by rw [<- hpos']; exact hjmax.2.2
                        omega
      exact Exists.intro ti (Exists.intro tj
        (And.intro hlt (And.intro htj.1 (And.intro hti.2.1 (And.intro htj.2.1
          (And.intro hti.2.2 htj.2.2))))))

/-- Extract the unique final scan step `tlast` at which process `p` transitions into `done ret`. -/
theorem exists_done_scan {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) (p : Fin n) (ret : Nat)
    (hdone : (atomCfgAt hb trace t).proc p = AtomProcState.done ret) :
    Exists fun tlast => Exists fun Slast =>
      tlast < t /\ IsAtomScan hb trace tlast p Slast /\
      applyObsScan hb p Slast (atomCfgAt hb trace tlast).reg = AtomProcState.done ret /\
      (atomCfgAt hb trace (tlast + 1)).proc p = AtomProcState.done ret := by
  induction t with
  | zero => simp only [atomCfgAt, List.take_zero, atomExec, atomInitCfg] at hdone; cases hdone
  | succ m ih =>
    have hm_lt : m < trace.length := by omega
    cases hpm : (atomCfgAt hb trace m).proc p with
    | done r' =>
      have hsame := atomCfgAt_done_persist hb trace (Nat.le_succ m) ht p r' hpm
      rw [hdone] at hsame; injection hsame with hreq; subst hreq
      cases ih (by omega) hpm with
      | intro tl h1 =>
        cases h1 with
        | intro Sl h2 => exact Exists.intro tl (Exists.intro Sl (And.intro (by omega) h2.2))
    | idle =>
      rw [atomCfgAt_succ hb trace hm_lt] at hdone
      by_cases hpq : p = trace[m]'hm_lt
      . rw [<- hpq] at hdone; dsimp only [atomStep] at hdone; rw [hpm] at hdone; simp at hdone
      . rw [atomStep_proc_other hb _ hpq, hpm] at hdone; cases hdone
    | poisedWrite _ _ _ _ =>
      rw [atomCfgAt_succ hb trace hm_lt] at hdone
      by_cases hpq : p = trace[m]'hm_lt
      . rw [<- hpq] at hdone; dsimp only [atomStep] at hdone; rw [hpm] at hdone; simp at hdone
      . rw [atomStep_proc_other hb _ hpq, hpm] at hdone; cases hdone
    | poisedScan Sl prl posl =>
      have hdm := hdone
      rw [atomCfgAt_succ hb trace hm_lt] at hdm
      by_cases hpq : p = trace[m]'hm_lt
      . rw [<- hpq] at hdm; dsimp only [atomStep] at hdm; rw [hpm] at hdm
        simp only [updateFn_same] at hdm
        exact Exists.intro m (Exists.intro Sl (And.intro (Nat.lt_succ_self m)
          (And.intro (IsAtomScan.mk hm_lt hpq.symm prl posl hpm) (And.intro hdm hdone))))
      . rw [atomStep_proc_other hb _ hpq, hpm] at hdm; cases hdm

/-- Wrong-register set `Wrong_p(R)` relative to a terminated process `p` with name `np`. -/
def wrongRegs {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n) (np : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun j =>
    decide (Not ((R j).writer = some p) /\ Not ((R j).nset.lookup p = some np)))

/-- Distinct writer set `Writer_p(R)` of registers in `Wrong_p(R)`. -/
def wrongWriters {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n) (np : Nat) : List (Fin n) :=
  dedupList ((wrongRegs R p np).filterMap (fun j => (R j).writer))

/-- Helper: if every register has a non-`none` writer and distinct wrong registers have distinct
writers, then `|Wrong_p(R)| = |Writer_p(R)|`. -/
theorem wrongRegs_length_eq_wrongWriters {n b : Nat} (R : Fin b -> RegVal n)
    (p : Fin n) (np : Nat) (hnonNone : forall j : Fin b, Not ((R j).writer = none))
    (hinj : forall i j : Fin b,
      Membership.mem (wrongRegs R p np) i -> Membership.mem (wrongRegs R p np) j ->
      (R i).writer = (R j).writer -> i = j) :
    (wrongRegs R p np).length = (wrongWriters R p np).length := by
  have hle1 : (wrongWriters R p np).length <= (wrongRegs R p np).length := by
    have h1 := length_dedupList_le ((wrongRegs R p np).filterMap (fun j => (R j).writer))
    have h2 : ((wrongRegs R p np).filterMap (fun j => (R j).writer)).length <=
        (wrongRegs R p np).length := by
      rw [length_filterMap_eq_filter_isSome]; exact length_filter_le _ _
    unfold wrongWriters; omega
  have hle2 : (wrongRegs R p np).length <= (wrongWriters R p np).length := by
    let getW : Fin b -> Fin n := fun j =>
      match h : (R j).writer with
      | some w => w
      | none => False.elim (hnonNone j h)
    have hgetW_eq : forall j : Fin b, (R j).writer = some (getW j) := fun j => by
      dsimp only [getW]; split
      . next w hw => exact hw
      . next hw => exact False.elim (hnonNone j hw)
    apply nodup_card_le_of_inj getW ((List.nodup_finRange b).filter _)
    . intro j hj
      unfold wrongWriters; rw [mem_dedupList, List.mem_filterMap]
      exact Exists.intro j (And.intro hj (hgetW_eq j))
    . intro i j hi hj heq; apply hinj i j hi hj; rw [hgetW_eq i, hgetW_eq j, heq]
  omega

/-- Helper deriving `0 < b` from `2 <= b` cleanly in theorem signatures. -/
theorem pos_of_ge2 {b : Nat} (hb : 2 <= b) : 0 < b := by omega

/-- Once `p` reaches `done np` at `tlast` with `np <= b - 1`, at `tlast` all registers equal
`(Sp, some p, np)`, and for every `t` with `tlast <= t <= trace.length`, no register has
`writer = none`, every register with `writer = some p` equals `(Sp, some p, np)`, and `p` never
writes at or after `tlast`. -/
theorem done_low_after_last_scan {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {tlast : Nat} {Slast : NamingSet n} {p : Fin n} {np : Nat}
    (hnp : np <= b - 1)
    (hscan : IsAtomScan (pos_of_ge2 hb) trace tlast p Slast)
    (happ : applyObsScan (pos_of_ge2 hb) p Slast (atomCfgAt (pos_of_ge2 hb) trace tlast).reg =
      AtomProcState.done np) :
    let hb0 : 0 < b := pos_of_ge2 hb
    let Sp := obsUpdate p Slast (atomCfgAt hb0 trace tlast).reg
    Sp.proposed = np /\ Sp.card + 1 < b /\
    (forall j : Fin b, (atomCfgAt hb0 trace tlast).reg j = RegVal.mk Sp (some p) np) /\
    (forall t, tlast <= t -> t <= trace.length ->
      (forall j : Fin b, Not (((atomCfgAt hb0 trace t).reg j).writer = none)) /\
      (forall j : Fin b, ((atomCfgAt hb0 trace t).reg j).writer = some p ->
        (atomCfgAt hb0 trace t).reg j = RegVal.mk Sp (some p) np)) /\
    (forall k r v, tlast <= k -> Not (IsAtomWrite hb0 trace k p r v)) := by
  have hb0 : 0 < b := by omega
  let Sp := obsUpdate p Slast (atomCfgAt hb0 trace tlast).reg
  have hbranch : Sp.card + 1 < b /\ Sp.proposed = np /\
      forall j : Fin b, (atomCfgAt hb0 trace tlast).reg j = RegVal.mk Sp (some p) np := by
    dsimp only [applyObsScan] at happ
    split at happ
    . injection happ with heq; omega
    . next hlt =>
      split at happ
      . next hall =>
        injection happ with hpr
        refine And.intro (by dsimp only [Sp]; omega) (And.intro hpr (fun j => ?_))
        have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
        rw [<- hpr]; exact of_decide_eq_true hj
      . cases happ
  have hdone_succ : (atomCfgAt hb0 trace (tlast + 1)).proc p = AtomProcState.done np := by
    cases hscan with
    | mk htl hp _ _ hst =>
      rw [atomCfgAt_succ hb0 trace htl, hp]; dsimp only [atomStep]; rw [hst]
      simp only [updateFn_same]; exact happ
  have hno_write_p : forall k r v, tlast <= k -> Not (IsAtomWrite hb0 trace k p r v) := by
    intro k r v hlk hw
    by_cases hkeq : k = tlast
    . subst hkeq; exact not_scan_and_write hb0 trace hscan hw
    . cases hw with
      | mk hk_len _ _ _ _ hst _ =>
        have hd := atomCfgAt_done_persist hb0 trace (t1 := tlast + 1) (t2 := k) (by omega) (by omega) p np hdone_succ
        rw [hd] at hst; cases hst
  have hregs_after : forall t, tlast <= t -> t <= trace.length ->
      (forall j : Fin b, Not (((atomCfgAt hb0 trace t).reg j).writer = none)) /\
      (forall j : Fin b, ((atomCfgAt hb0 trace t).reg j).writer = some p ->
        (atomCfgAt hb0 trace t).reg j = RegVal.mk Sp (some p) np) := by
    intro t hlt htlen
    induction t with
    | zero =>
      have h0 : tlast = 0 := by omega
      subst h0
      exact And.intro (fun j => by rw [hbranch.2.2 j]; intro h; cases h) (fun j _ => hbranch.2.2 j)
    | succ m ih =>
      by_cases htm : tlast = m + 1
      . subst htm
        exact And.intro (fun j => by rw [hbranch.2.2 j]; intro h; cases h) (fun j _ => hbranch.2.2 j)
      . have ihm := ih (by omega) (by omega)
        refine And.intro (fun j => ?_) (fun j hj => ?_)
        . by_cases hwm : Exists fun q => Exists fun v => IsAtomWrite hb0 trace m q j v
          . cases hwm with
            | intro q hq => cases hq with | intro v hv =>
              rw [atomCfgAt_reg_of_write hb0 trace hv, isAtomWrite_writer hb0 trace hv]
              intro h; cases h
          . rw [atomCfgAt_reg_eq_of_not_write hb0 trace (by omega) j
              (fun q v hw => hwm (Exists.intro q (Exists.intro v hw)))]
            exact ihm.1 j
        . by_cases hwm : Exists fun q => Exists fun v => IsAtomWrite hb0 trace m q j v
          . cases hwm with
            | intro q hq => cases hq with | intro v hv =>
              rw [atomCfgAt_reg_of_write hb0 trace hv, isAtomWrite_writer hb0 trace hv] at hj
              injection hj with hqp; subst hqp
              exact False.elim (hno_write_p m j v (by omega) hv)
          . have hst := atomCfgAt_reg_eq_of_not_write hb0 trace (by omega) j
              (fun q v hw => hwm (Exists.intro q (Exists.intro v hw)))
            rw [hst] at hj |-; exact ihm.2 j hj
  exact And.intro hbranch.2.1 (And.intro hbranch.1 (And.intro hbranch.2.2
    (And.intro hregs_after hno_write_p)))

/-- Helper: if `b` registers have pairwise distinct non-`none` writers, then `obsUpdate x Ss view`
has cardinality at least `b - 1`. -/
theorem obsUpdate_card_ge_of_distinct_writers {n b : Nat} (x : Fin n) (Ss : NamingSet n)
    (view : Fin b -> RegVal n) (hnonNone : forall j : Fin b, Not ((view j).writer = none))
    (hdistinct : forall i j : Fin b, (view i).writer = (view j).writer -> i = j) :
    b - 1 <= (obsUpdate x Ss view).card := by
  let getW : Fin b -> Fin n := fun j =>
    match h : (view j).writer with
    | some w => w
    | none => False.elim (hnonNone j h)
  have hgetW : forall j : Fin b, (view j).writer = some (getW j) := fun j => by
    dsimp only [getW]; split
    . next w hw => exact hw
    . next hw => exact False.elim (hnonNone j hw)
  let nonX := (List.finRange b).filter (fun j => decide (Not (getW j = x)))
  have hnonX_len : b - 1 <= nonX.length := by
    have hpart := fin_partition_card (fun j : Fin b => decide (getW j = x))
    have hxs_le : ((List.finRange b).filter (fun j : Fin b => decide (getW j = x))).length <= 1 := by
      cases hl : (List.finRange b).filter (fun j : Fin b => decide (getW j = x)) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons c rest2 =>
          exfalso
          have hnd : (a :: c :: rest2).Nodup := by rw [<- hl]; exact (List.nodup_finRange b).filter _
          have ha : Membership.mem ((List.finRange b).filter (fun j : Fin b => decide (getW j = x))) a := by
            rw [hl]; exact List.mem_cons_self
          have hc : Membership.mem ((List.finRange b).filter (fun j : Fin b => decide (getW j = x))) c := by
            rw [hl]; exact List.mem_cons_of_mem a List.mem_cons_self
          have hac : a = c := hdistinct a c (by
            rw [hgetW a, hgetW c, of_decide_eq_true (List.mem_filter.mp ha).2,
              of_decide_eq_true (List.mem_filter.mp hc).2])
          subst hac; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
    have heq_f : nonX = (List.finRange b).filter (fun j : Fin b => !decide (getW j = x)) := by
      dsimp only [nonX]; congr 1; funext j; by_cases h : getW j = x <;> simp [h]
    rw [heq_f]; omega
  have hcard_ge : nonX.length <= (obsUpdate x Ss view).card := by
    apply nodup_card_le_of_inj getW ((List.nodup_finRange b).filter _)
    . intro j hj
      have hjne := of_decide_eq_true (List.mem_filter.mp hj).2
      apply ((obsUpdate x Ss view).mem_procs (getW j)).mpr
      cases obsUpdate_of_writer x (getW j) Ss view hjne (hgetW j) with
      | intro k hk => rw [hk.2.2]; rfl
    . intro i j _ _ heq; exact hdistinct i j (by rw [hgetW i, hgetW j, heq])
  omega

/-- Lemma 6.2 (Paper Lemma `lem:core`, strict half-open write indices `(index(last_p), e]`):
after process `p` terminates with `np <= b - 1` at its last scan `tlast`, for every step `t` with
`tlast <= t <= trace.length`:
(i) `|Wrong_p(C_t)| = |Writer_p(C_t)|` (distinct wrong registers have distinct writers);
(ii) every writer `q` in `Writer_p(C_t)` performs a write in `(index(last_p), e]`; and
(iii) every non-first write by any process `q` in `(index(last_p), e]` carries `(p, np)` in its
naming set. -/
theorem lemma_6_2_core_invariant {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {tlast : Nat} {Slast : NamingSet n} {p : Fin n} {np : Nat}
    (hnp : np <= b - 1)
    (hscan : IsAtomScan (pos_of_ge2 hb) trace tlast p Slast)
    (happ : applyObsScan (pos_of_ge2 hb) p Slast (atomCfgAt (pos_of_ge2 hb) trace tlast).reg =
      AtomProcState.done np)
    {t : Nat} (hlt : tlast <= t) (ht : t <= trace.length) :
    let hb0 : 0 < b := pos_of_ge2 hb
    let R := (atomCfgAt hb0 trace t).reg
    (wrongRegs R p np).length = (wrongWriters R p np).length /\
    (forall i j : Fin b, Membership.mem (wrongRegs R p np) i ->
      Membership.mem (wrongRegs R p np) j -> (R i).writer = (R j).writer -> i = j) /\
    (forall q : Fin n, Membership.mem (wrongWriters R p np) q ->
      Exists fun kw => Exists fun r => Exists fun v =>
        tlast < kw /\ kw < t /\ IsAtomWrite hb0 trace kw q r v /\
        atomWriteCount hb0 trace tlast < atomWriteCount hb0 trace (kw + 1) /\
        atomWriteCount hb0 trace (kw + 1) <= atomWriteCount hb0 trace t) /\
    (forall k1 k2 q r1 r2 v1 v2,
      tlast < k1 -> k1 < k2 -> k2 < t ->
      IsAtomWrite hb0 trace k1 q r1 v1 -> IsAtomWrite hb0 trace k2 q r2 v2 ->
      v2.nset.lookup p = some np) := by
  have hb0 : 0 < b := by omega
  have htl : tlast < trace.length := by cases hscan with | mk h _ _ _ _ => exact h
  have hinfo := done_low_after_last_scan hb trace hnp hscan happ
  have hbase_wrong : forall j : Fin b,
      Not (Membership.mem (wrongRegs (atomCfgAt hb0 trace tlast).reg p np) j) := fun j hj => by
    have hf := of_decide_eq_true (List.mem_filter.mp hj).2
    rw [hinfo.2.2.1 j] at hf; exact hf.1 rfl
  have hmain : forall t', tlast <= t' -> t' <= trace.length ->
      let R' := (atomCfgAt hb0 trace t').reg
      (forall i j : Fin b, Membership.mem (wrongRegs R' p np) i ->
        Membership.mem (wrongRegs R' p np) j -> (R' i).writer = (R' j).writer -> i = j) /\
      (forall j : Fin b, Membership.mem (wrongRegs R' p np) j ->
        Exists fun q => (R' j).writer = some q /\
          Exists fun kw => Exists fun r => Exists fun v =>
            tlast < kw /\ kw < t' /\ IsAtomWrite hb0 trace kw q r v) /\
      (forall k1 k2 q r1 r2 v1 v2,
        tlast < k1 -> k1 < k2 -> k2 < t' ->
        IsAtomWrite hb0 trace k1 q r1 v1 -> IsAtomWrite hb0 trace k2 q r2 v2 ->
        v2.nset.lookup p = some np) := by
    intro t' hlt' ht'
    induction t' with
    | zero =>
      have h0 : tlast = 0 := by omega
      subst h0
      exact And.intro (fun i _ hi => False.elim (hbase_wrong i hi))
        (And.intro (fun j hj => False.elim (hbase_wrong j hj))
          (fun _ _ _ _ _ _ _ h1 h2 h3 => by omega))
    | succ m ih =>
      by_cases htm : tlast = m + 1
      . subst htm
        exact And.intro (fun i _ hi => False.elim (hbase_wrong i hi))
          (And.intro (fun j hj => False.elim (hbase_wrong j hj))
            (fun _ _ _ _ _ _ _ h1 h2 h3 => by omega))
      . have ihm := ih (by omega) (by omega)
        have hm_lt : m < trace.length := by omega
        by_cases hwm : Exists fun x => Exists fun r => Exists fun v => IsAtomWrite hb0 trace m x r v
        . cases hwm with | intro x hx => cases hx with | intro r hr => cases hr with | intro v hv =>
          have hreg_r : (atomCfgAt hb0 trace (m + 1)).reg r = v :=
            atomCfgAt_reg_of_write hb0 trace hv
          have hreg_oth : forall j : Fin b, Not (j = r) ->
              (atomCfgAt hb0 trace (m + 1)).reg j = (atomCfgAt hb0 trace m).reg j := fun j hjne =>
            atomCfgAt_reg_eq_of_not_write hb0 trace hm_lt j
              (fun q v' hw' => hjne (isAtomWrite_unique hb0 trace hw' hv).2.1)
          have hxm_gt : tlast < m := by
            by_cases heq : m = tlast
            . subst heq; exact False.elim (not_scan_and_write hb0 trace hscan hv)
            . omega
          have hxp : Not (x = p) := fun h => by
            subst h; exact hinfo.2.2.2.2 m r v (by omega) hv
          have hvw : v.writer = some x := isAtomWrite_writer hb0 trace hv
          by_cases hgood : v.nset.lookup p = some np
          . have hsub_w : forall j, Membership.mem
                (wrongRegs (atomCfgAt hb0 trace (m + 1)).reg p np) j ->
                Not (j = r) /\ Membership.mem (wrongRegs (atomCfgAt hb0 trace m).reg p np) j := by
              intro j hj
              have hf := of_decide_eq_true (List.mem_filter.mp hj).2
              have hjne : Not (j = r) := fun h => by subst h; rw [hreg_r] at hf; exact hf.2 hgood
              rw [hreg_oth j hjne] at hf
              exact And.intro hjne (List.mem_filter.mpr (And.intro (List.mem_finRange j) (decide_eq_true hf)))
            refine And.intro ?_ (And.intro ?_ ?_)
            . intro i j hi hj heq
              have hi' := hsub_w i hi; have hj' := hsub_w j hj
              rw [hreg_oth i hi'.1, hreg_oth j hj'.1] at heq
              exact ihm.1 i j hi'.2 hj'.2 heq
            . intro j hj
              have hj' := hsub_w j hj; rw [hreg_oth j hj'.1]
              cases ihm.2.1 j hj'.2 with | intro q hq =>
                cases hq.2 with | intro kw h1 => cases h1 with | intro r' h2 =>
                  cases h2 with | intro v' h3 =>
                    exact Exists.intro q (And.intro hq.1 (Exists.intro kw (Exists.intro r'
                      (Exists.intro v' (And.intro h3.1 (And.intro (by omega) h3.2.2))))))
            . intro k1 k2 q r1 r2 v1 v2 hk1 hk12 hk2 hw1 hw2
              by_cases hk2m : k2 = m
              . subst hk2m; rw [(isAtomWrite_unique hb0 trace hw2 hv).2.2]; exact hgood
              . exact ihm.2.2 k1 k2 q r1 r2 v1 v2 hk1 hk12 (by omega) hw1 hw2
          . have hno_prev_x : forall k r' v', tlast < k -> k < m ->
                Not (IsAtomWrite hb0 trace k x r' v') := by
              intro k0 r0 v0 hk0_gt hk0_lt hwk0
              cases hwk0 with | mk hk0_len hk0_p S0 pr0 _ hst0 _ =>
                have hp_scan0 : (atomCfgAt hb0 trace (k0 + 1)).proc x =
                    AtomProcState.poisedScan S0 pr0 r0 := by
                  rw [atomCfgAt_succ hb0 trace hk0_len, hk0_p]
                  dsimp only [atomStep]; rw [hst0]; exact updateFn_same _ _ _
                cases hv with | mk _ _ Sx _ _ hstx hvx =>
                  cases exists_last_scan_before_poisedWrite hb0 trace
                      (Nat.succ_le_of_lt hk0_lt) (by omega) x hp_scan0 hstx with
                  | intro ts hts => cases hts with | intro Ss hSs =>
                    have hts_ge : tlast <= ts := by omega
                    have hts_le : ts <= trace.length := by omega
                    let view := (atomCfgAt hb0 trace ts).reg
                    have happ_x := hSs.2.2.2
                    dsimp only [applyObsScan] at happ_x
                    split at happ_x
                    . cases happ_x
                    . next hcard_lt =>
                      split at happ_x
                      . cases happ_x
                      . injection happ_x with hSx_eq _ _ _
                        have hSx_bad : Not ((obsUpdate x Ss view).lookup p = some np) := by
                          dsimp only [view]; rw [hSx_eq]; rw [hvx] at hgood; exact hgood
                        have hreg_ts := hinfo.2.2.2.1 ts hts_ge hts_le
                        by_cases hex_p : Exists fun i : Fin b => (view i).writer = some p
                        . cases hex_p with | intro i hi =>
                          cases obsUpdate_of_writer x p Ss view (Ne.symm hxp) hi with
                          | intro j hj =>
                            have hres := hj.2.2
                            have hjv : view j = RegVal.mk _ (some p) np := hreg_ts.2 j hj.1
                            rw [hjv] at hres; exact hSx_bad hres
                        . have hno_p : forall i : Fin b, Not ((view i).writer = some p) :=
                            fun i hi => hex_p (Exists.intro i hi)
                          by_cases hex_dup : Exists fun i : Fin b => Exists fun j : Fin b =>
                              i.val < j.val /\ (view i).writer = (view j).writer
                          . have hall_pair : forall i' j' : Fin b,
                                i'.val < j'.val -> (view i').writer = (view j').writer ->
                                (view j').nset.lookup p = some np := by
                              intro i' j' hij' hw'
                              cases hwu : (view j').writer with
                              | none => exact False.elim (hreg_ts.1 j' hwu)
                              | some u =>
                                have hwi' : (view i').writer = some u := hw'.trans hwu
                                have hup : Not (u = p) := fun h => by subst h; exact hno_p j' hwu
                                have hdiff_i : Not (view i' = (atomCfgAt hb0 trace tlast).reg i') :=
                                  fun heq => by
                                    rw [hinfo.2.2.1 i'] at heq; rw [heq] at hwi'
                                    injection hwi' with e; exact hup e.symm
                                have hdiff_j : Not (view j' = (atomCfgAt hb0 trace tlast).reg j') :=
                                  fun heq => by
                                    rw [hinfo.2.2.1 j'] at heq; rw [heq] at hwu
                                    injection hwu with e; exact hup e.symm
                                by_cases hveq : view i' = view j'
                                . cases exists_last_write_since hb0 trace hts_ge hts_le i' hdiff_i with
                                  | intro ki hki => cases hki with | intro ui hui =>
                                    cases exists_last_write_since hb0 trace hts_ge hts_le j' hdiff_j with
                                    | intro kj hkj => cases hkj with | intro uj huj =>
                                      have hui_eq : ui = u := by
                                        have h1 := isAtomWrite_writer hb0 trace hui.2.2.1
                                        rw [hwi'] at h1; injection h1 with e; exact e.symm
                                      have huj_eq : uj = u := by
                                        have h1 := isAtomWrite_writer hb0 trace huj.2.2.1
                                        rw [hwu] at h1; injection h1 with e; exact e.symm
                                      rw [hui_eq] at hui; rw [huj_eq] at huj
                                      have hki_gt : tlast < ki := by
                                        by_cases he : ki = tlast
                                        . subst he; exact False.elim (not_scan_and_write hb0 trace hscan hui.2.2.1)
                                        . omega
                                      have hkj_gt : tlast < kj := by
                                        by_cases he : kj = tlast
                                        . subst he; exact False.elim (not_scan_and_write hb0 trace hscan huj.2.2.1)
                                        . omega
                                      have hkne : Not (ki = kj) := fun he => by
                                        subst he
                                        have h2 : i'.val = j'.val :=
                                          congrArg Fin.val (isAtomWrite_unique hb0 trace hui.2.2.1 huj.2.2.1).2.1
                                        omega
                                      by_cases hlt_k : ki < kj
                                      . exact ihm.2.2 ki kj u i' j' (view i') (view j')
                                          hki_gt hlt_k (by omega) hui.2.2.1 huj.2.2.1
                                      . have h1 := ihm.2.2 kj ki u j' i' (view j') (view i')
                                          hkj_gt (by omega) (by omega) huj.2.2.1 hui.2.2.1
                                        rw [hveq] at h1; exact h1
                                . cases lemma_6_1_same_writer_order hb0 trace hts_le hij' u
                                      hwi' hwu hveq with
                                  | intro ki hki => cases hki with | intro kj hkj =>
                                    have hki_gt : tlast < ki := by
                                      by_cases hle_k : ki <= tlast
                                      . exfalso
                                        have hreg_tl := atomCfgAt_reg_stable hb0 trace
                                          (t1 := tlast + 1) (t2 := ts) (by omega) hts_le i'
                                          (fun k' q' v' hk1 hk2 => hkj.2.2.2.2.1 k' q' v' (by omega) hk2)
                                        have htl_reg : (atomCfgAt hb0 trace (tlast + 1)).reg i' =
                                            (atomCfgAt hb0 trace tlast).reg i' :=
                                          atomCfgAt_reg_eq_of_not_write hb0 trace htl i'
                                            (fun q' v' hw' => not_scan_and_write hb0 trace hscan hw')
                                        rw [htl_reg] at hreg_tl; exact hdiff_i hreg_tl
                                      . omega
                                    exact ihm.2.2 ki kj u i' j' (view i') (view j')
                                      hki_gt hkj.1 (by omega) hkj.2.2.1 hkj.2.2.2.1
                            cases hex_dup with | intro i0 hi0 => cases hi0 with | intro j0 hj0 =>
                              have hj0_mem : ((view j0).nset.lookup p).isSome = true := by
                                rw [hall_pair i0 j0 hj0.1 hj0.2]; rfl
                              cases obsUpdate_of_sameWriter x p Ss view (Ne.symm hxp)
                                  hno_p hj0.1 hj0.2 hj0_mem with
                              | intro jstar hjstar => cases hjstar.1 with | intro istar histar =>
                                have hval := hall_pair istar jstar histar.1 histar.2
                                rw [hval] at hjstar; exact hSx_bad hjstar.2.2
                          . have hdistinct : forall i j : Fin b,
                                (view i).writer = (view j).writer -> i = j := fun i j hw_eq => by
                              by_cases hij : i.val < j.val
                              . exact False.elim (hex_dup (Exists.intro i (Exists.intro j (And.intro hij hw_eq))))
                              . by_cases hji : j.val < i.val
                                . exact False.elim
                                    (hex_dup (Exists.intro j (Exists.intro i (And.intro hji hw_eq.symm))))
                                . exact Fin.ext (by omega)
                            have hge := obsUpdate_card_ge_of_distinct_writers x Ss view hreg_ts.1 hdistinct
                            dsimp only [view] at hge
                            omega
            have hmem_old : forall j, Not (j = r) ->
                Membership.mem (wrongRegs (atomCfgAt hb0 trace (m + 1)).reg p np) j ->
                Membership.mem (wrongRegs (atomCfgAt hb0 trace m).reg p np) j := fun j hjne hj => by
              have hf := of_decide_eq_true (List.mem_filter.mp hj).2
              rw [hreg_oth j hjne] at hf
              exact List.mem_filter.mpr (And.intro (List.mem_finRange j) (decide_eq_true hf))
            refine And.intro ?_ (And.intro ?_ ?_)
            . intro i j hi hj heq
              by_cases hir : i = r
              . subst hir
                by_cases hjr : j = i
                . exact hjr.symm
                . exfalso
                  rw [hreg_r, hreg_oth j hjr, hvw] at heq
                  cases ihm.2.1 j (hmem_old j hjr hj) with | intro q hq =>
                    rw [hq.1] at heq; injection heq with hxq; subst hxq
                    cases hq.2 with | intro kw h1 => cases h1 with | intro r' h2 =>
                      cases h2 with | intro v' h3 => exact hno_prev_x kw r' v' h3.1 h3.2.1 h3.2.2
              . by_cases hjr : j = r
                . subst hjr; exfalso
                  rw [hreg_r, hreg_oth i hir, hvw] at heq
                  cases ihm.2.1 i (hmem_old i hir hi) with | intro q hq =>
                    rw [hq.1] at heq; injection heq with hxq; subst hxq
                    cases hq.2 with | intro kw h1 => cases h1 with | intro r' h2 =>
                      cases h2 with | intro v' h3 => exact hno_prev_x kw r' v' h3.1 h3.2.1 h3.2.2
                . rw [hreg_oth i hir, hreg_oth j hjr] at heq
                  exact ihm.1 i j (hmem_old i hir hi) (hmem_old j hjr hj) heq
            . intro j hj
              by_cases hjr : j = r
              . subst hjr; rw [hreg_r]
                exact Exists.intro x (And.intro hvw (Exists.intro m (Exists.intro j
                  (Exists.intro v (And.intro hxm_gt (And.intro (Nat.lt_succ_self m) hv))))))
              . rw [hreg_oth j hjr]
                cases ihm.2.1 j (hmem_old j hjr hj) with | intro q hq =>
                  cases hq.2 with | intro kw h1 => cases h1 with | intro r' h2 =>
                    cases h2 with | intro v' h3 =>
                      exact Exists.intro q (And.intro hq.1 (Exists.intro kw (Exists.intro r'
                        (Exists.intro v' (And.intro h3.1 (And.intro (by omega) h3.2.2))))))
            . intro k1 k2 q r1 r2 v1 v2 hk1 hk12 hk2 hw1 hw2
              by_cases hk2m : k2 = m
              . subst hk2m
                have hqx := (isAtomWrite_unique hb0 trace hw2 hv).1
                subst hqx
                exact False.elim (hno_prev_x k1 r1 v1 hk1 hk12 hw1)
              . exact ihm.2.2 k1 k2 q r1 r2 v1 v2 hk1 hk12 (by omega) hw1 hw2
        . have hnw : forall x r v, Not (IsAtomWrite hb0 trace m x r v) :=
            fun x r v hw => hwm (Exists.intro x (Exists.intro r (Exists.intro v hw)))
          have hreg_eq : (atomCfgAt hb0 trace (m + 1)).reg = (atomCfgAt hb0 trace m).reg :=
            funext (fun r => atomCfgAt_reg_eq_of_not_write hb0 trace hm_lt r (fun x v => hnw x r v))
          rw [hreg_eq]
          refine And.intro ihm.1 (And.intro ?_ ?_)
          . intro j hj
            cases ihm.2.1 j hj with | intro q hq =>
              cases hq.2 with | intro kw h1 => cases h1 with | intro r' h2 =>
                cases h2 with | intro v' h3 =>
                  exact Exists.intro q (And.intro hq.1 (Exists.intro kw (Exists.intro r'
                    (Exists.intro v' (And.intro h3.1 (And.intro (by omega) h3.2.2))))))
          . intro k1 k2 q r1 r2 v1 v2 hk1 hk12 hk2 hw1 hw2
            by_cases hk2m : k2 = m
            . subst hk2m; exact False.elim (hnw q r2 v2 hw2)
            . exact ihm.2.2 k1 k2 q r1 r2 v1 v2 hk1 hk12 (by omega) hw1 hw2
  have hres := hmain t hlt ht
  have hcard := wrongRegs_length_eq_wrongWriters (atomCfgAt hb0 trace t).reg p np
    (hinfo.2.2.2.1 t hlt ht).1 hres.1
  refine And.intro hcard (And.intro hres.1 (And.intro ?_ hres.2.2))
  intro q hq
  unfold wrongWriters at hq; rw [mem_dedupList, List.mem_filterMap] at hq
  cases hq with | intro j hj =>
    cases hres.2.1 j hj.1 with | intro q' hq' =>
      rw [hj.2] at hq'; injection hq'.1 with hqq; subst hqq
      cases hq'.2 with | intro kw h1 => cases h1 with | intro r h2 =>
        cases h2 with | intro v h3 =>
          have hidx := atomWriteIdx_in_halfOpen hb0 trace h3.2.2 (Nat.le_of_lt h3.1) h3.2.1
          exact Exists.intro kw (Exists.intro r (Exists.intro v
            (And.intro h3.1 (And.intro h3.2.1 (And.intro h3.2.2 hidx)))))

/-- Lemma 6.3 (Paper Lemma `lem:m-1_distinct`): if distinct `p` and `q` return names `np, nq <= b - 1`
with `p`'s last scan preceding `q`'s last scan, then `|Wrong_p(C_{last_q})| = 0`. -/
theorem lemma_6_3_wrong_empty {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {tlp tlq : Nat} {Sp0 Sq0 : NamingSet n} {p q : Fin n} {np nq : Nat}
    (hne : Not (p = q)) (hlt : tlp < tlq) (htlq : tlq < trace.length)
    (hnp : np <= b - 1) (hnq : nq <= b - 1)
    (hsp : IsAtomScan (pos_of_ge2 hb) trace tlp p Sp0)
    (hsq : IsAtomScan (pos_of_ge2 hb) trace tlq q Sq0)
    (happ_p : applyObsScan (pos_of_ge2 hb) p Sp0 (atomCfgAt (pos_of_ge2 hb) trace tlp).reg =
      AtomProcState.done np)
    (happ_q : applyObsScan (pos_of_ge2 hb) q Sq0 (atomCfgAt (pos_of_ge2 hb) trace tlq).reg =
      AtomProcState.done nq) :
    (wrongRegs (atomCfgAt (pos_of_ge2 hb) trace tlq).reg p np).length = 0 := by
  have hb0 : 0 < b := pos_of_ge2 hb
  have hcore := lemma_6_2_core_invariant hb trace hnp hsp happ_p (Nat.le_of_lt hlt) (Nat.le_of_lt htlq)
  have hinfo_q := done_low_after_last_scan hb trace hnq hsq happ_q
  let Rq := (atomCfgAt hb0 trace tlq).reg
  let Sq := obsUpdate q Sq0 Rq
  have hw_le : (wrongWriters Rq p np).length <= 1 := by
    have h1 : (wrongWriters Rq p np).length <= ([q] : List (Fin n)).length := by
      apply nodup_subset_length_le (nodup_dedupList _)
      intro w hw
      unfold wrongWriters at hw; rw [mem_dedupList, List.mem_filterMap] at hw
      cases hw with | intro j hj =>
        dsimp only [Rq] at hj
        rw [hinfo_q.2.2.1 j] at hj; injection hj.2 with hqw; subst hqw; exact List.mem_cons_self
    exact h1
  by_cases hmem : Sq.lookup p = some np
  . have hempty : wrongRegs Rq p np = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun j hj => by
        have hf := of_decide_eq_true (List.mem_filter.mp hj).2
        dsimp only [Rq] at hf
        rw [hinfo_q.2.2.1 j] at hf; exact hf.2 hmem)
    rw [hempty]; rfl
  . exfalso
    have hall : wrongRegs Rq p np = List.finRange b :=
      List.filter_eq_self.mpr (fun j _ => decide_eq_true (by
        dsimp only [Rq]; rw [hinfo_q.2.2.1 j]
        exact And.intro (fun heq => by injection heq with e; exact hne e.symm) hmem))
    have hlen : (wrongRegs Rq p np).length = b := by rw [hall, List.length_finRange]
    have hcore1 := hcore.1
    dsimp only [Rq] at hlen hw_le
    omega

/-- Lemma 6.4 (Paper Lemma `lem:obs:name_distinctness`): distinct processes returning from
atomic-scan Algorithms 4 and 5 return distinct names. -/
theorem lemma_6_4_name_distinctness {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {p q : Fin n} {np nq : Nat} (hne : Not (p = q))
    (hp : (atomCfgAt (pos_of_ge2 hb) trace trace.length).proc p = AtomProcState.done np)
    (hq : (atomCfgAt (pos_of_ge2 hb) trace trace.length).proc q = AtomProcState.done nq) :
    Not (np = nq) := by
  have hb0 : 0 < b := pos_of_ge2 hb
  cases exists_done_scan hb0 trace (Nat.le_refl _) p np hp with | intro tlp h1 =>
    cases h1 with | intro Sp0 h2 =>
      cases exists_done_scan hb0 trace (Nat.le_refl _) q nq hq with | intro tlq h3 =>
        cases h3 with | intro Sq0 h4 =>
          have hrange : forall (r : Fin n) (nr : Nat) (tl : Nat) (S0 : NamingSet n),
              applyObsScan hb0 r S0 (atomCfgAt hb0 trace tl).reg = AtomProcState.done nr ->
              nr <= b - 1 \/ nr = b + r.val := by
            intro r nr tl S0 ha
            dsimp only [applyObsScan] at ha
            split at ha
            . injection ha with e; exact Or.inr e.symm
            . next hlt =>
              split at ha
              . injection ha with e
                have hsp := (obsUpdate r S0 (atomCfgAt hb0 trace tl).reg).proposed_spec
                exact Or.inl (by omega)
              . cases ha
          cases hrange p np tlp Sp0 h2.2.2.1 with
          | inr hp_hi =>
            cases hrange q nq tlq Sq0 h4.2.2.1 with
            | inr hq_hi => intro heq; exact hne (Fin.ext (by omega))
            | inl hq_lo => omega
          | inl hp_lo =>
            cases hrange q nq tlq Sq0 h4.2.2.1 with
            | inr hq_hi => omega
            | inl hq_lo =>
              have hne_tl : Not (tlp = tlq) := fun heq => by
                subst heq
                cases h2.2.1 with | mk _ hp1 _ _ _ =>
                  cases h4.2.1 with | mk _ hq1 _ _ _ => exact hne (hp1.symm.trans hq1)
              have hsymm : forall (a c : Fin n) (na nc : Nat) (tla tlc : Nat) (Sa0 Sc0 : NamingSet n),
                  Not (a = c) -> tla < tlc -> tlc < trace.length -> na <= b - 1 -> nc <= b - 1 ->
                  IsAtomScan hb0 trace tla a Sa0 -> IsAtomScan hb0 trace tlc c Sc0 ->
                  applyObsScan hb0 a Sa0 (atomCfgAt hb0 trace tla).reg = AtomProcState.done na ->
                  applyObsScan hb0 c Sc0 (atomCfgAt hb0 trace tlc).reg = AtomProcState.done nc ->
                  Not (na = nc) := by
                intro a c na nc tla tlc Sa0 Sc0 hac htlt htlc hna hnc hsa hsc haa hac_app
                have hzero := lemma_6_3_wrong_empty hb trace hac htlt htlc hna hnc hsa hsc haa hac_app
                have hinfc := done_low_after_last_scan hb trace hnc hsc hac_app
                let Rc := (atomCfgAt hb0 trace tlc).reg
                let Sc := obsUpdate c Sc0 Rc
                let j0 : Fin b := Fin.mk 0 hb0
                have hmem_a : Sc.lookup a = some na := by
                  by_cases hm : Sc.lookup a = some na
                  . exact hm
                  . exfalso
                    have hm_w : Membership.mem (wrongRegs Rc a na) j0 :=
                      List.mem_filter.mpr (And.intro (List.mem_finRange j0) (decide_eq_true (by
                        dsimp only [Rc]; rw [hinfc.2.2.1 j0]
                        exact And.intro (fun e => by injection e with e'; exact hac e'.symm) hm)))
                    have hpos : 0 < (wrongRegs Rc a na).length := List.length_pos_of_mem hm_w
                    dsimp only [Rc] at hpos
                    omega
                have hnot_prop := Sc.proposed_spec.2.2 a
                rw [hinfc.1, hmem_a] at hnot_prop
                intro heq; subst heq; exact hnot_prop rfl
              by_cases hlt : tlp < tlq
              . exact hsymm p q np nq tlp tlq Sp0 Sq0 hne hlt h4.1 hp_lo hq_lo
                  h2.2.1 h4.2.1 h2.2.2.1 h4.2.2.1
              . exact fun heq => hsymm q p nq np tlq tlp Sq0 Sp0 (Ne.symm hne) (by omega) h2.1
                  hq_lo hp_lo h4.2.1 h2.2.1 h4.2.2.1 h2.2.2.1 heq.symm

/-- Observation 6.5 (Paper Observation `obs:obv2`): at every step `t`, every process appearing in
any register's `writer` or `nset` or in any process's local naming set `S` has already performed
at least one effective write strictly before step `t`. -/
theorem obs_6_5_procs_wrote {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) :
    let C := atomCfgAt hb trace t
    (forall j : Fin b, forall q : Fin n,
      ((C.reg j).writer = some q \/ ((C.reg j).nset.lookup q).isSome = true) ->
      Exists fun kw => Exists fun r => Exists fun v => kw < t /\ IsAtomWrite hb trace kw q r v) /\
    (forall p q : Fin n, forall S : NamingSet n,
      ((Exists fun pr => Exists fun pos => Exists fun hs => C.proc p = AtomProcState.poisedWrite S pr pos hs) \/
       (Exists fun pr => Exists fun pos => C.proc p = AtomProcState.poisedScan S pr pos)) ->
      (S.lookup q).isSome = true ->
      Exists fun kw => Exists fun r => Exists fun v => kw < t /\ IsAtomWrite hb trace kw q r v) := by
  induction t with
  | zero =>
    refine And.intro (fun j q h => ?_) (fun p q S h => ?_)
    . cases h with
      | inl hw => cases hw
      | inr hs => simp [atomCfgAt, atomExec, atomInitCfg, initRegVal, NamingSet.empty] at hs
    . cases h with
      | inl h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4
      | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3
  | succ m ih =>
    have ihm := ih (by omega)
    have hm_lt : m < trace.length := by omega
    have hlift : forall q,
        (Exists fun kw => Exists fun r => Exists fun v => kw < m /\ IsAtomWrite hb trace kw q r v) ->
        Exists fun kw => Exists fun r => Exists fun v => kw < m + 1 /\ IsAtomWrite hb trace kw q r v :=
      fun _ h => by
        cases h with | intro kw h1 => cases h1 with | intro r h2 => cases h2 with | intro v h3 =>
          exact Exists.intro kw (Exists.intro r (Exists.intro v (And.intro (by omega) h3.2)))
    refine And.intro ?_ ?_
    . intro j q hq
      by_cases hwm : Exists fun x => Exists fun v => IsAtomWrite hb trace m x j v
      . cases hwm with | intro x hx => cases hx with | intro v hv =>
          rw [atomCfgAt_reg_of_write hb trace hv] at hq
          cases hv with | mk hm' hxp Sx prx hsx hstx hvx =>
            rw [hvx] at hq
            cases hq with
            | inl hwx =>
              injection hwx with hxq; subst hxq
              exact Exists.intro m (Exists.intro j (Exists.intro v (And.intro (Nat.lt_succ_self m)
                (IsAtomWrite.mk hm' hxp Sx prx hsx hstx hvx))))
            | inr hs_in =>
              exact hlift q (ihm.2 x q Sx
                (Or.inl (Exists.intro prx (Exists.intro j (Exists.intro hsx hstx)))) hs_in)
      . rw [atomCfgAt_reg_eq_of_not_write hb trace hm_lt j
          (fun x v hw => hwm (Exists.intro x (Exists.intro v hw)))] at hq
        exact hlift q (ihm.1 j q hq)
    . intro p q S hstate hSq
      rw [atomCfgAt_succ hb trace hm_lt] at hstate
      by_cases hpx : p = trace[m]'hm_lt
      . rw [<- hpx] at hstate; dsimp only [atomStep] at hstate
        cases hpm : (atomCfgAt hb trace m).proc p with
        | idle =>
          rw [hpm] at hstate; simp only [updateFn_same] at hstate
          cases hstate with
          | inl h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
              cases h3 with | intro _ h4 => injection h4 with hSe; rw [<- hSe] at hSq; simp [NamingSet.empty] at hSq
          | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3
        | poisedWrite S' pr' po' hs' =>
          rw [hpm] at hstate; simp only [updateFn_same] at hstate
          cases hstate with
          | inl h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4
          | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
              injection h3 with hSe; subst hSe
              exact hlift q (ihm.2 p q S'
                (Or.inl (Exists.intro pr' (Exists.intro po' (Exists.intro hs' hpm)))) hSq)
        | poisedScan S' pr' po' =>
          rw [hpm] at hstate; simp only [updateFn_same, applyObsScan] at hstate
          split at hstate
          . cases hstate with
            | inl h1 =>
              cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4
            | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3
          . split at hstate
            . cases hstate with
              | inl h1 =>
                cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3 with | intro _ h4 => cases h4
              | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3
            . cases hstate with
              | inr h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 => cases h3
              | inl h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
                  cases h3 with | intro _ h4 =>
                    injection h4 with hSe; rw [<- hSe] at hSq
                    cases (obsUpdate_mem_source p q S' (atomCfgAt hb trace m).reg hSq).2 with
                    | inl hwr => cases hwr with | intro j hj => exact hlift q (ihm.1 j q (Or.inl hj))
                    | inr hrest =>
                      cases hrest with
                      | inl hset => cases hset with | intro j hj => exact hlift q (ihm.1 j q (Or.inr hj))
                      | inr hold =>
                        exact hlift q (ihm.2 p q S'
                          (Or.inr (Exists.intro pr' (Exists.intro po' hpm))) hold)
        | done _ => rw [hpm] at hstate; exact hlift q (ihm.2 p q S hstate hSq)
      . rw [atomStep_proc_other hb _ hpx] at hstate
        exact hlift q (ihm.2 p q S hstate hSq)

/-- Lemma 6.6 (Paper Lemma `lem:obs:name-space`): if `P` is a list containing `p` and every
process that writes before `p` terminates, then the name `np` returned by `p` satisfies
`1 <= np`, `np <= P.length` whenever `P.length <= b - 1`, and `np <= n + b - 1` always. -/
theorem lemma_6_6_name_space {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    (p : Fin n) (np : Nat)
    (hp : (atomCfgAt (pos_of_ge2 hb) trace trace.length).proc p = AtomProcState.done np)
    (P : List (Fin n)) (hp_in : Membership.mem P p)
    (hP_writes : forall kw q r v, kw < trace.length -> IsAtomWrite (pos_of_ge2 hb) trace kw q r v ->
      Membership.mem P q) :
    1 <= np /\ (P.length <= b - 1 -> np <= P.length) /\ np <= n + b - 1 := by
  have hb0 : 0 < b := pos_of_ge2 hb
  cases exists_done_scan hb0 trace (Nat.le_refl _) p np hp with | intro tlast h1 =>
    cases h1 with | intro Slast h2 =>
      let Sp := obsUpdate p Slast (atomCfgAt hb0 trace tlast).reg
      have hcard_le : Sp.card + 1 <= P.length := by
        apply Sp.card_add_one_le P p hp_in (obsUpdate_self p Slast _)
        intro q hq
        have hobs := obs_6_5_procs_wrote hb0 trace (Nat.le_of_lt h2.1)
        cases (obsUpdate_mem_source p q Slast (atomCfgAt hb0 trace tlast).reg hq).2 with
        | inl hwr =>
          cases hwr with | intro j hj =>
            cases hobs.1 j q (Or.inl hj) with | intro kw hkw =>
              cases hkw with | intro r hr => cases hr with | intro v hv =>
                exact hP_writes kw q r v (by omega) hv.2
        | inr hrest =>
          cases hrest with
          | inl hset =>
            cases hset with | intro j hj =>
              cases hobs.1 j q (Or.inr hj) with | intro kw hkw =>
                cases hkw with | intro r hr => cases hr with | intro v hv =>
                  exact hP_writes kw q r v (by omega) hv.2
          | inr hold =>
            cases h2.2.1 with | mk _ _ prl posl hposl =>
              cases hobs.2 p q Slast (Or.inr (Exists.intro prl (Exists.intro posl hposl))) hold with
              | intro kw hkw =>
                cases hkw with | intro r hr => cases hr with | intro v hv =>
                  exact hP_writes kw q r v (by omega) hv.2
      have happ := h2.2.2.1
      dsimp only [applyObsScan] at happ
      change (if b <= Sp.card + 1 then AtomProcState.done (b + p.val)
        else if (List.finRange b).all
            (fun j => decide ((atomCfgAt hb0 trace tlast).reg j = RegVal.mk Sp (some p) Sp.proposed)) = true
          then AtomProcState.done Sp.proposed
        else AtomProcState.poisedWrite Sp Sp.proposed
          (obsChoosePos hb0 p Sp Sp.proposed (atomCfgAt hb0 trace tlast).reg) true) =
        AtomProcState.done np at happ
      split at happ
      . next hge =>
        injection happ with heq
        have hpl := p.isLt
        exact And.intro (by omega) (And.intro (fun hkle => by omega) (by omega))
      . next hlt =>
        split at happ
        . injection happ with heq
          have hsp := Sp.proposed_spec
          have hpl := p.isLt
          exact And.intro (by omega) (And.intro (fun _ => by omega) (by omega))
        . cases happ

/-! ## Section 3: Solo Termination and Quadratic Write Bound -/

/-- Triangular number `r * (r + 1) / 2`, defined recursively for clean `Nat` arithmetic. -/
def tri : Nat -> Nat
  | 0 => 0
  | r + 1 => tri r + (r + 1)

/-- Closed form `2 * tri r = r * (r + 1)` and `tri r = r * (r + 1) / 2`. -/
theorem tri_eq_div2 (r : Nat) : tri r = r * (r + 1) / 2 := by
  have h2 : 2 * tri r = r * (r + 1) := by
    induction r with
    | zero => rfl
    | succ k ih =>
      simp only [tri]
      rw [Nat.mul_add, ih, <- Nat.add_mul, Nat.mul_comm]
  omega

/-- Stage write budget when `k` registers are not owned by `p` and `0` `p`-owned registers are
stale. -/
def soloStageBound (b : Nat) : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => (b - k) + soloStageBound b (k + 1)

/-- Exact identity relating `soloStageBound b k` and `tri` for `1 <= k <= b`. -/
theorem soloStageBound_add_tri (b k : Nat) (hk1 : 1 <= k) (hkb : k <= b) :
    soloStageBound b k + tri (b - k + 1) = tri b + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hsub : b - 1 + 1 = b := by omega
      simp only [soloStageBound, hsub]; omega
    | succ m' =>
      have hih := ih (by omega) (by omega)
      have hstep : b - (m' + 1) + 1 = (b - (m' + 1 + 1) + 1) + 1 := by omega
      rw [hstep, tri] at hih
      simp only [soloStageBound]
      omega

/-- Helper: `r + 1 <= tri (r + 1)` for every `r : Nat`. -/
theorem succ_le_tri_succ (r : Nat) : r + 1 <= tri (r + 1) := by
  simp only [tri]; omega

/-- Number of registers in `R` not currently owned by `p`. -/
def nonOwnCount {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n) : Nat :=
  ((List.finRange b).filter (fun j => decide (Not ((R j).writer = some p)))).length

/-- Number of `p`-owned registers in `R` not equal to `(S, p, prop)`. -/
def staleOwnCount {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n) (S : NamingSet n) (prop : Nat) :
    Nat :=
  ((List.finRange b).filter
    (fun j => decide ((R j).writer = some p /\ Not (R j = RegVal.mk S (some p) prop)))).length

/-- Helper: flipping a single element of a `Nodup` list from `true` to `false` decreases the
filtered length by `1`. -/
theorem length_filter_flip_one {alpha : Type} {xs : List alpha} (hnd : xs.Nodup)
    (P Q : alpha -> Bool) (a : alpha) (ha : Membership.mem xs a)
    (hPa : P a = true) (hQa : Q a = false) (hoth : forall x, Not (x = a) -> Q x = P x) :
    (xs.filter Q).length + 1 = (xs.filter P).length := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    have hc := List.nodup_cons.mp hnd
    cases ha with
    | head =>
      have hrest : rest.filter Q = rest.filter P := by
        apply List.filter_congr
        intro y hy
        exact hoth y (fun h => by subst h; exact hc.1 hy)
      simp only [List.filter_cons, hQa, hPa, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons, hrest]
    | tail _ ha' =>
      have hxa : Not (x = a) := fun h => by subst h; exact hc.1 ha'
      have hqpx : Q x = P x := hoth x hxa
      have hih := ih hc.2 ha'
      cases hpx : P x with
      | true =>
        simp only [List.filter_cons, hqpx, hpx, ite_true, List.length_cons]; omega
      | false =>
        simp only [List.filter_cons, hqpx, hpx, Bool.false_eq_true, ite_false]; exact hih

/-- `staleOwnCount + nonOwnCount <= b`. -/
theorem stale_add_nonOwn_le {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n)
    (S : NamingSet n) (prop : Nat) :
    staleOwnCount R p S prop + nonOwnCount R p <= b := by
  have hpart := fin_partition_card (fun j : Fin b => decide ((R j).writer = some p))
  have h1 : staleOwnCount R p S prop <=
      ((List.finRange b).filter (fun j : Fin b => decide ((R j).writer = some p))).length :=
    length_filter_mono _ (fun j hj => decide_eq_true (of_decide_eq_true hj).1)
  have h2 : nonOwnCount R p =
      ((List.finRange b).filter (fun j : Fin b => !decide ((R j).writer = some p))).length := by
    unfold nonOwnCount; congr 1
    apply List.filter_congr; intro j _
    by_cases h : (R j).writer = some p <;> simp [h]
  omega

/-- Overwriting a non-`p` register `pos` with writer `some p` decreases `nonOwnCount` by `1`. -/
theorem nonOwnCount_write_nonOwn {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n)
    (pos : Fin b) (v : RegVal n) (hno : Not ((R pos).writer = some p)) (hvw : v.writer = some p) :
    nonOwnCount (updateFn R pos v) p + 1 = nonOwnCount R p :=
  length_filter_flip_one (List.nodup_finRange b) _ _ pos (List.mem_finRange pos)
    (decide_eq_true hno) (decide_eq_false (by simp [hvw]))
    (fun j hj => by simp [updateFn_other R v hj])

/-- Overwriting a `p`-owned register `pos` with `(S, p, prop)` preserves `nonOwnCount` and
decreases `staleOwnCount` by `1` whenever `pos` was stale. -/
theorem counts_write_staleOwn {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n)
    (S : NamingSet n) (prop : Nat) (pos : Fin b)
    (hown : (R pos).writer = some p) (hstale : Not (R pos = RegVal.mk S (some p) prop)) :
    nonOwnCount (updateFn R pos (RegVal.mk S (some p) prop)) p = nonOwnCount R p /\
    staleOwnCount (updateFn R pos (RegVal.mk S (some p) prop)) p S prop + 1 =
      staleOwnCount R p S prop := by
  refine And.intro ?_ ?_
  . unfold nonOwnCount; congr 1
    apply List.filter_congr; intro j _
    by_cases hjp : j = pos
    . subst hjp; simp [hown]
    . simp [hjp]
  . exact length_filter_flip_one (List.nodup_finRange b) _ _ pos (List.mem_finRange pos)
      (decide_eq_true (And.intro hown hstale))
      (decide_eq_false (by simp))
      (fun j hj => by simp [updateFn_other R _ hj])

/-- Synced state invariant for a solo run of process `p` when poised to write. -/
def SoloSynced {n b : Nat} (hb : 0 < b) (C : AtomConfig n b) (p : Fin n)
    (S : NamingSet n) (prop : Nat) (pos : Fin b) : Prop :=
  C.proc p = AtomProcState.poisedWrite S prop pos true /\
  obsUpdate p S C.reg = S /\ prop = S.proposed /\ S.card + 1 < b /\
  pos = obsChoosePos hb p S prop C.reg /\
  Exists fun j : Fin b => Not (C.reg j = RegVal.mk S (some p) prop)

/-- Potential function bounding remaining solo writes from a `SoloSynced` configuration. -/
def soloPotential {n b : Nat} (R : Fin b -> RegVal n) (p : Fin n) (S : NamingSet n)
    (prop : Nat) : Nat :=
  staleOwnCount R p S prop + soloStageBound b (nonOwnCount R p)

/-- One write+scan iteration from a `SoloSynced` state either terminates in `1` write or reaches a
new `SoloSynced` state with strictly smaller `soloPotential`. -/
theorem soloSynced_step {n b : Nat} (hb : 2 <= b) (C : AtomConfig n b) (p : Fin n)
    (S : NamingSet n) (prop : Nat) (pos : Fin b)
    (hsync : SoloSynced (pos_of_ge2 hb) C p S prop pos) :
    let hb0 : 0 < b := pos_of_ge2 hb
    let C' := atomExec hb0 C [p, p]
    (Exists fun ret => C'.proc p = AtomProcState.done ret) \/
    (Exists fun S' => Exists fun prop' => Exists fun pos' =>
      SoloSynced hb0 C' p S' prop' pos' /\
      soloPotential C'.reg p S' prop' < soloPotential C.reg p S prop) := by
  have hb0 : 0 < b := pos_of_ge2 hb
  have hC1 : atomStep hb0 C p = AtomConfig.mk
      (updateFn C.proc p (AtomProcState.poisedScan S prop pos))
      (updateFn C.reg pos (RegVal.mk S (some p) prop)) := by
    dsimp only [atomStep]; rw [hsync.1]
  let R' := updateFn C.reg pos (RegVal.mk S (some p) prop)
  have hC2_reg : (atomExec hb0 C [p, p]).reg = R' := by
    simp only [atomExec, hC1]; dsimp only [atomStep]; simp [R']
  have hC2_proc : (atomExec hb0 C [p, p]).proc p = applyObsScan hb0 p S R' := by
    simp only [atomExec, hC1]; dsimp only [atomStep]; simp [R']
  have htarget_eq : RegVal.mk S (some p) prop = RegVal.mk S (some p) prop := rfl
  by_cases hstale : Exists fun i : Fin b =>
      (C.reg i).writer = some p /\ Not (C.reg i = RegVal.mk S (some p) prop)
  . cases hstale with | intro i0 hi0 =>
    cases maxFin?_exists_of_true
        (fun i : Fin b => decide ((C.reg i).writer = some p /\ Not (C.reg i = RegVal.mk S (some p) prop)))
        (decide_eq_true hi0) with
    | intro imax himax =>
      have hpos_eq : pos = imax := by
        have hp := hsync.2.2.2.2.1; dsimp only [obsChoosePos] at hp; rw [himax.1] at hp; exact hp
      have himax_cond := of_decide_eq_true himax.2.1
      rw [<- hpos_eq] at himax_cond
      have hS_same : obsUpdate p S R' = S :=
        obsUpdate_stable_write_own p S prop C.reg pos hsync.2.1 himax_cond.1
      have hcounts := counts_write_staleOwn C.reg p S prop pos himax_cond.1 himax_cond.2
      have hcard_lt : (obsUpdate p S R').card + 1 < b := by rw [hS_same]; exact hsync.2.2.2.1
      have hprop_eq : (obsUpdate p S R').proposed = prop := by rw [hS_same, <- hsync.2.2.1]
      dsimp only [applyObsScan] at hC2_proc
      split at hC2_proc
      . exact Or.inl (Exists.intro (b + p.val) hC2_proc)
      . split at hC2_proc
        . exact Or.inl (Exists.intro (obsUpdate p S R').proposed hC2_proc)
        . next hall_false =>
          right
          have hex_diff : Exists fun j : Fin b => Not (R' j = RegVal.mk S (some p) prop) := by
            by_cases hall : forall j : Fin b, R' j = RegVal.mk S (some p) prop
            . exfalso; apply hall_false
              apply List.all_eq_true.mpr; intro j _
              exact decide_eq_true (by rw [hprop_eq, hS_same]; exact hall j)
            . exact Classical.byContradiction (fun h => hall (fun j =>
                Classical.byContradiction (fun hne => h (Exists.intro j hne))))
          refine Exists.intro S (Exists.intro prop (Exists.intro (obsChoosePos hb0 p S prop R')
            (And.intro ?_ ?_)))
          . unfold SoloSynced; rw [hC2_reg]
            refine And.intro ?_ (And.intro hS_same (And.intro hsync.2.2.1
              (And.intro hsync.2.2.2.1 (And.intro rfl hex_diff))))
            rw [hC2_proc, hprop_eq, hS_same]
          . rw [hC2_reg]; unfold soloPotential; dsimp only [R']; rw [hcounts.1]; omega
  . have hno_stale : forall i : Fin b,
        (C.reg i).writer = some p -> C.reg i = RegVal.mk S (some p) prop := fun i hi =>
      Classical.byContradiction (fun hne => hstale (Exists.intro i (And.intro hi hne)))
    have hm_zero : staleOwnCount C.reg p S prop = 0 := by
      unfold staleOwnCount
      have hnil : (List.finRange b).filter
          (fun j : Fin b => decide ((C.reg j).writer = some p /\ Not (C.reg j = RegVal.mk S (some p) prop))) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr (fun j hj => by
          have hc := of_decide_eq_true (List.mem_filter.mp hj).2
          exact hc.2 (hno_stale j hc.1))
      rw [hnil]; rfl
    have hm1_none : maxFin? (fun i : Fin b =>
        decide ((C.reg i).writer = some p /\ Not (C.reg i = RegVal.mk S (some p) prop))) = none :=
      (maxFin?_eq_none_iff _).mpr (fun i => decide_eq_false (fun h => h.2 (hno_stale i h.1)))
    cases hsync.2.2.2.2.2 with | intro j0 hj0 =>
      cases maxFin?_exists_of_true (fun j : Fin b => decide (Not (C.reg j = RegVal.mk S (some p) prop)))
          (decide_eq_true hj0) with
      | intro jmax hjmax =>
        have hpos_eq : pos = jmax := by
          have hp := hsync.2.2.2.2.1; dsimp only [obsChoosePos] at hp
          rw [hm1_none, hjmax.1] at hp; exact hp
        have hpos_diff : Not (C.reg pos = RegVal.mk S (some p) prop) := by
          rw [hpos_eq]; exact of_decide_eq_true hjmax.2.1
        have hpos_nonOwn : Not ((C.reg pos).writer = some p) := fun hown =>
          hpos_diff (hno_stale pos hown)
        have hdec_nonOwn : nonOwnCount R' p + 1 = nonOwnCount C.reg p :=
          nonOwnCount_write_nonOwn C.reg p pos (RegVal.mk S (some p) prop) hpos_nonOwn rfl
        have hk_le_b : nonOwnCount C.reg p <= b := by
          have hs := stale_add_nonOwn_le C.reg p S prop; omega
        by_cases hk1 : nonOwnCount R' p = 0
        . left
          have hall_R' : forall j : Fin b, R' j = RegVal.mk S (some p) prop := fun j => by
            by_cases hjp : j = pos
            . subst hjp; simp [R']
            . have hown' : (R' j).writer = some p := by
                by_cases hw : (R' j).writer = some p
                . exact hw
                . exfalso
                  have hm : Membership.mem ((List.finRange b).filter
                      (fun i => decide (Not ((R' i).writer = some p)))) j :=
                    List.mem_filter.mpr (And.intro (List.mem_finRange j) (decide_eq_true hw))
                  have hpos : 0 < nonOwnCount R' p := List.length_pos_of_mem hm
                  omega
              dsimp only [R'] at hown' |-
              rw [updateFn_other C.reg _ hjp] at hown' |-
              exact hno_stale j hown'
          have hself_none : S.lookup p = none := by
            rw [<- hsync.2.1]; exact obsUpdate_self p S C.reg
          have hS_same : obsUpdate p S R' = S := obsUpdate_all_eq p S prop R' hself_none hall_R'
          have hprop_eq : (obsUpdate p S R').proposed = prop := by rw [hS_same, <- hsync.2.2.1]
          have hlt_b : Not (b <= (obsUpdate p S R').card + 1) := by
            rw [hS_same]; have h1 := hsync.2.2.2.1; omega
          have hall_b : (List.finRange b).all
              (fun j => decide (R' j = RegVal.mk (obsUpdate p S R') (some p) (obsUpdate p S R').proposed)) = true :=
            List.all_eq_true.mpr (fun j _ =>
              decide_eq_true (by rw [hprop_eq, hS_same]; exact hall_R' j))
          dsimp only [applyObsScan] at hC2_proc
          simp only [hlt_b, ite_false, hall_b, ite_true] at hC2_proc
          exact Exists.intro (obsUpdate p S R').proposed hC2_proc
        . dsimp only [applyObsScan] at hC2_proc
          split at hC2_proc
          . exact Or.inl (Exists.intro (b + p.val) hC2_proc)
          . next hlt_b =>
            split at hC2_proc
            . exact Or.inl (Exists.intro (obsUpdate p S R').proposed hC2_proc)
            . next hall_false =>
              right
              let S' := obsUpdate p S R'
              let prop' := S'.proposed
              have hex_diff : Exists fun j : Fin b => Not (R' j = RegVal.mk S' (some p) prop') := by
                by_cases hall : forall j : Fin b, R' j = RegVal.mk S' (some p) prop'
                . exfalso; apply hall_false
                  exact List.all_eq_true.mpr (fun j _ => decide_eq_true (hall j))
                . exact Classical.byContradiction (fun h => hall (fun j =>
                    Classical.byContradiction (fun hne => h (Exists.intro j hne))))
              refine Exists.intro S' (Exists.intro prop' (Exists.intro (obsChoosePos hb0 p S' prop' R')
                (And.intro ?_ ?_)))
              . unfold SoloSynced; rw [hC2_reg]
                exact And.intro hC2_proc (And.intro (obsUpdate_idemp p S R')
                  (And.intro rfl (And.intro (by dsimp only [S']; omega) (And.intro rfl hex_diff))))
              . rw [hC2_reg]; unfold soloPotential
                have hst_le := stale_add_nonOwn_le R' p S' prop'
                have hk_ge2 : 2 <= nonOwnCount C.reg p := by omega
                have hstage : soloStageBound b (nonOwnCount C.reg p) =
                    (b - (nonOwnCount R' p - 1)) + soloStageBound b (nonOwnCount R' p) := by
                  have heq : nonOwnCount C.reg p = (nonOwnCount R' p - 1) + 2 := by omega
                  have heq2 : nonOwnCount R' p = (nonOwnCount R' p - 1) + 1 := by omega
                  rw [heq]; dsimp only [soloStageBound]; rw [<- heq2]
                omega

/-- From any `SoloSynced` state, `p` terminates within `<= soloPotential` write+scan pairs. -/
theorem soloSynced_terminates {n b : Nat} (hb : 2 <= b) (p : Fin n) (pot : Nat) :
    forall (C : AtomConfig n b) (S : NamingSet n) (prop : Nat) (pos : Fin b),
      SoloSynced (pos_of_ge2 hb) C p S prop pos ->
      soloPotential C.reg p S prop <= pot ->
      Exists fun w => Exists fun ret => w <= pot /\
        (atomExec (pos_of_ge2 hb) C (List.replicate (2 * w) p)).proc p = AtomProcState.done ret := by
  have hb0 : 0 < b := pos_of_ge2 hb
  induction pot with
  | zero =>
    intro C S prop pos hsync hle
    exfalso
    cases hsync.2.2.2.2.2 with | intro j hj =>
      by_cases hown : (C.reg j).writer = some p
      . have hm : Membership.mem ((List.finRange b).filter
            (fun i => decide ((C.reg i).writer = some p /\ Not (C.reg i = RegVal.mk S (some p) prop)))) j :=
          List.mem_filter.mpr (And.intro (List.mem_finRange j) (decide_eq_true (And.intro hown hj)))
        have hpos : 0 < staleOwnCount C.reg p S prop := List.length_pos_of_mem hm
        unfold soloPotential at hle; omega
      . have hm : Membership.mem ((List.finRange b).filter
            (fun i => decide (Not ((C.reg i).writer = some p)))) j :=
          List.mem_filter.mpr (And.intro (List.mem_finRange j) (decide_eq_true hown))
        have hpos : 0 < nonOwnCount C.reg p := List.length_pos_of_mem hm
        cases hk : nonOwnCount C.reg p with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => unfold soloPotential at hle; rw [hk] at hle; simp [soloStageBound] at hle
          | succ k'' =>
            have hk_le : nonOwnCount C.reg p <= b := by
              have hs := stale_add_nonOwn_le C.reg p S prop; omega
            unfold soloPotential at hle; rw [hk] at hle; simp [soloStageBound] at hle; omega
  | succ m ih =>
    intro C S prop pos hsync hle
    cases soloSynced_step hb C p S prop pos hsync with
    | inl hdone =>
      cases hdone with | intro ret hret =>
        exact Exists.intro 1 (Exists.intro ret (And.intro (by omega) hret))
    | inr hnext =>
      cases hnext with | intro S' h1 => cases h1 with | intro prop' h2 =>
        cases h2 with | intro pos' h3 =>
          cases ih (atomExec hb0 C [p, p]) S' prop' pos' h3.1 (by omega) with
          | intro w hw => cases hw with | intro ret hret =>
            refine Exists.intro (w + 1) (Exists.intro ret (And.intro (by omega) ?_))
            have hrep : List.replicate (2 * (w + 1)) p = [p, p] ++ List.replicate (2 * w) p := by
              have h2w : 2 * (w + 1) = (2 * w + 1) + 1 := by omega
              rw [h2w, List.replicate_succ, List.replicate_succ]; rfl
            rw [hrep, atomExec_append]; exact hret.2

/-- Upper bound `soloPotential R p S prop <= b * (b + 1) / 2` for any register array `R` (and
`<= b * (b + 1) / 2 - 1` whenever `1 <= nonOwnCount R p <= b - 1`). -/
theorem soloPotential_bound {n b : Nat} (hb : 2 <= b) (R : Fin b -> RegVal n) (p : Fin n)
    (S : NamingSet n) (prop : Nat) :
    soloPotential R p S prop <= b * (b + 1) / 2 /\
    (nonOwnCount R p <= b - 1 -> 1 + soloPotential R p S prop <= b * (b + 1) / 2 + 1) := by
  have hsum := stale_add_nonOwn_le R p S prop
  have htri := tri_eq_div2 b
  unfold soloPotential
  cases hk : nonOwnCount R p with
  | zero =>
    simp only [soloStageBound, Nat.add_zero]
    have hble : b <= tri b := by
      have h2 : 2 * b <= b * (b + 1) := by
        have hm : b * 2 <= b * (b + 1) := Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_comm b 2] at hm; exact hm
      omega
    rw [<- htri]; exact And.intro (by omega) (fun _ => by omega)
  | succ k' =>
    have hid := soloStageBound_add_tri b (k' + 1) (by omega) (by omega)
    have htr := succ_le_tri_succ (b - (k' + 1))
    have h1 : staleOwnCount R p S prop + soloStageBound b (k' + 1) <= tri b := by omega
    rw [<- htri]
    refine And.intro h1 (fun hle => ?_)
    have h2 : b - (k' + 1) >= 1 := by omega
    have htr2 : (b - (k' + 1)) + 2 <= tri (b - (k' + 1) + 1) := by
      cases hr : b - (k' + 1) with
      | zero => omega
      | succ r' =>
        have htri_s := succ_le_tri_succ r'
        simp only [tri]; omega
    omega

/-- Solo termination of atomic-scan Algorithms 4 and 5: from any configuration `C` (not even
requiring reachability), if `p` runs solo, `p` terminates after at most `b * (b + 1) / 2 + 1`
writes (and at most `2 * (b * (b + 1) / 2 + 1) + 1` atomic steps). -/
theorem atom_solo_termination_writes {n b : Nat} (hb : 2 <= b) (C : AtomConfig n b) (p : Fin n) :
    Exists fun steps => Exists fun ret =>
      steps <= 2 * (b * (b + 1) / 2 + 1) + 1 /\
      (atomExec (pos_of_ge2 hb) C (List.replicate steps p)).proc p = AtomProcState.done ret := by
  have hb0 : 0 < b := pos_of_ge2 hb
  have hfrom_write : forall (D : AtomConfig n b) (S : NamingSet n) (prop : Nat) (pos : Fin b) (hs : Bool),
      D.proc p = AtomProcState.poisedWrite S prop pos hs ->
      Exists fun w => Exists fun ret => w <= b * (b + 1) / 2 + 1 /\
        (atomExec hb0 D (List.replicate (2 * w) p)).proc p = AtomProcState.done ret := by
    intro D S prop pos hs hpw
    let R1 := updateFn D.reg pos (RegVal.mk S (some p) prop)
    have hD1 : atomStep hb0 D p = AtomConfig.mk
        (updateFn D.proc p (AtomProcState.poisedScan S prop pos)) R1 := by
      dsimp only [atomStep]; rw [hpw]
    have hD2_reg : (atomExec hb0 D [p, p]).reg = R1 := by
      simp only [atomExec, hD1]; dsimp only [atomStep]; simp
    have hD2_proc : (atomExec hb0 D [p, p]).proc p = applyObsScan hb0 p S R1 := by
      simp only [atomExec, hD1]; dsimp only [atomStep]; simp
    have hnon_le : nonOwnCount R1 p <= b - 1 := by
      have hpos_not : Not (Membership.mem ((List.finRange b).filter
          (fun j => decide (Not ((R1 j).writer = some p)))) pos) := by
        intro hm; have h := of_decide_eq_true (List.mem_filter.mp hm).2; exact h (by simp [R1])
      have hnd : (pos :: (List.finRange b).filter
          (fun j => decide (Not ((R1 j).writer = some p)))).Nodup :=
        List.nodup_cons.mpr (And.intro hpos_not ((List.nodup_finRange b).filter _))
      have hle := nodup_fin_length_le hnd
      simp only [List.length_cons] at hle; unfold nonOwnCount; omega
    dsimp only [applyObsScan] at hD2_proc
    split at hD2_proc
    . exact Exists.intro 1 (Exists.intro (b + p.val) (And.intro (by omega) hD2_proc))
    . next hlt_b =>
      split at hD2_proc
      . exact Exists.intro 1 (Exists.intro (obsUpdate p S R1).proposed (And.intro (by omega) hD2_proc))
      . next hall_false =>
        let S1 := obsUpdate p S R1
        let prop1 := S1.proposed
        let pos1 := obsChoosePos hb0 p S1 prop1 R1
        have hex_diff : Exists fun j : Fin b => Not (R1 j = RegVal.mk S1 (some p) prop1) := by
          by_cases hall : forall j : Fin b, R1 j = RegVal.mk S1 (some p) prop1
          . exfalso; apply hall_false
            exact List.all_eq_true.mpr (fun j _ => decide_eq_true (hall j))
          . exact Classical.byContradiction (fun h => hall (fun j =>
              Classical.byContradiction (fun hne => h (Exists.intro j hne))))
        have hsync : SoloSynced hb0 (atomExec hb0 D [p, p]) p S1 prop1 pos1 := by
          unfold SoloSynced; rw [hD2_reg]
          exact And.intro hD2_proc (And.intro (obsUpdate_idemp p S R1)
            (And.intro rfl (And.intro (by dsimp only [S1]; omega) (And.intro rfl hex_diff))))
        have hbd := (soloPotential_bound hb R1 p S1 prop1).2 hnon_le
        cases soloSynced_terminates hb p (soloPotential R1 p S1 prop1)
            (atomExec hb0 D [p, p]) S1 prop1 pos1 hsync (by rw [hD2_reg]; exact Nat.le_refl _) with
        | intro w hw => cases hw with | intro ret hret =>
          refine Exists.intro (w + 1) (Exists.intro ret (And.intro (by omega) ?_))
          have hrep : List.replicate (2 * (w + 1)) p = [p, p] ++ List.replicate (2 * w) p := by
            have h2w : 2 * (w + 1) = (2 * w + 1) + 1 := by omega
            rw [h2w, List.replicate_succ, List.replicate_succ]; rfl
          rw [hrep, atomExec_append]; exact hret.2
  cases hp : C.proc p with
  | done ret => exact Exists.intro 0 (Exists.intro ret (And.intro (Nat.zero_le _) hp))
  | idle =>
    have h1 : (atomStep hb0 C p).proc p =
        AtomProcState.poisedWrite NamingSet.empty 1 (Fin.mk 0 hb0) false := by
      dsimp only [atomStep]; rw [hp]; exact updateFn_same _ _ _
    cases hfrom_write (atomStep hb0 C p) NamingSet.empty 1 (Fin.mk 0 hb0) false h1 with
    | intro w hw => cases hw with | intro ret hret =>
      refine Exists.intro (2 * w + 1) (Exists.intro ret (And.intro (by omega) ?_))
      rw [List.replicate_succ]; exact hret.2
  | poisedWrite S prop pos hs =>
    cases hfrom_write C S prop pos hs hp with
    | intro w hw => cases hw with | intro ret hret =>
      exact Exists.intro (2 * w) (Exists.intro ret (And.intro (by omega) hret.2))
  | poisedScan S prop pos =>
    have h1_reg : (atomStep hb0 C p).reg = C.reg := by dsimp only [atomStep]; rw [hp]
    have h1_proc : (atomStep hb0 C p).proc p = applyObsScan hb0 p S C.reg := by
      dsimp only [atomStep]; rw [hp]; exact updateFn_same _ _ _
    dsimp only [applyObsScan] at h1_proc
    split at h1_proc
    . exact Exists.intro 1 (Exists.intro (b + p.val) (And.intro (by omega) h1_proc))
    . next hlt_b =>
      split at h1_proc
      . exact Exists.intro 1 (Exists.intro (obsUpdate p S C.reg).proposed (And.intro (by omega) h1_proc))
      . next hall_false =>
        let S1 := obsUpdate p S C.reg
        let prop1 := S1.proposed
        let pos1 := obsChoosePos hb0 p S1 prop1 C.reg
        have hex_diff : Exists fun j : Fin b => Not (C.reg j = RegVal.mk S1 (some p) prop1) := by
          by_cases hall : forall j : Fin b, C.reg j = RegVal.mk S1 (some p) prop1
          . exfalso; apply hall_false
            exact List.all_eq_true.mpr (fun j _ => decide_eq_true (hall j))
          . exact Classical.byContradiction (fun h => hall (fun j =>
              Classical.byContradiction (fun hne => h (Exists.intro j hne))))
        have hsync : SoloSynced hb0 (atomStep hb0 C p) p S1 prop1 pos1 := by
          unfold SoloSynced; rw [h1_reg]
          exact And.intro h1_proc (And.intro (obsUpdate_idemp p S C.reg)
            (And.intro rfl (And.intro (by dsimp only [S1]; omega) (And.intro rfl hex_diff))))
        have hbd := (soloPotential_bound hb C.reg p S1 prop1).1
        cases soloSynced_terminates hb p (soloPotential C.reg p S1 prop1)
            (atomStep hb0 C p) S1 prop1 pos1 hsync (by rw [h1_reg]; exact Nat.le_refl _) with
        | intro w hw => cases hw with | intro ret hret =>
          refine Exists.intro (2 * w + 1) (Exists.intro ret (And.intro (by omega) ?_))
          rw [List.replicate_succ]; exact hret.2

end PNP.HelmiHW16ObsFreeAtomicCore
