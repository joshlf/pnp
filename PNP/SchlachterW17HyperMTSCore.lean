/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchlachterW17PetriRegionsCore
import PNP.Geuvers25StrongPHMLCore

/-!
# Hyper Modal Transition Systems, Implementation, and Expansion Relations

This module formalizes Section 3 and the expansion-relation core of Section 4 of Uli Schlachter
and Harro Wimmel, *"$k$-Bounded Petri Net Synthesis from Modal Transition Systems"* (*CONCUR 2017*,
LIPIcs Vol. 85, Article No. 6, pp. 6:1-6:15, `doi:10.4230/LIPIcs.CONCUR.2017.6`):

1. **`Geuvers25` LTS Bridge and Bisimulation (`Section 1`):**
   - Embeddings `FinLTS.toGeuversLTS` and `SumLTS` into `PNP.Geuvers25.LTS`, finite-branching
     certificates (`finLTS_imageFinite`, `sumLTS_imageFinite`), and strong bisimulation preservation
     across LTS isomorphism (`bisim_of_ltsIso`).
2. **Hyper Modal Transition Systems and Modal Semantics (`Section 2`, `Def. 12-14`):**
   - Finite-alphabet `HMTS` with initial-state predicate, may-transitions, hyper-must edges
     `mustEdges`, well-formedness (`HMTS.Valid`), and standard MTS / determinism predicates.
   - Computable state relations `StateRel`, canonicalization (`canonRel`), implementation relations
     `IsImplRel` / `Implements` (`A |= M`, `Def. 13`), expansion relations `IsExpansionRel`
     (`RE(A, M)`, `Def. 14`), and homomorphism image `imageRel` (`f(R)`).
3. **Goal-Directed Minimal Expansion Closures (`Section 3`, `Alg. 1` Line 24-25):**
   - Computable branching closure `minExpansions` avoiding brute-force powerset enumeration, with
     full soundness (`minExpansions_sound`), exact covering (`minExpansions_complete`), and
     minimality (`minExpansions_is_minimal`).
4. **Concrete `hMTS` Specifications (`Section 4`, `Fig. 3`):**
   - Exact encodings `specM1`, `specM2`, `specM3`, and modified `specM3Prime` (`M_3'` omitting
     `(s_0, {(a, s_3)})`) with kernel-verified validity theorems.
-/

set_option autoImplicit false

namespace PNP.SchlachterW17

open PNP.Geuvers25
open PNP.Huet80AbstractRewritingCore
open PNP.LomazovaBJ22

/-! ## Section 1: `Geuvers25` LTS Bridge and Strong Bisimulation -/

/-- `List.findSome?` returning `none` means `f x = none` for every element `x` in `xs`. -/
theorem list_findSome?_eq_none {alpha beta : Type} {f : alpha -> Option beta} {xs : List alpha}
    (h : xs.findSome? f = none) : forall x, Membership.mem xs x -> f x = none := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a _ ih =>
      intro x hx
      simp only [List.findSome?] at h
      cases hfa : f a with
      | some b => simp [hfa] at h
      | none =>
          simp only [hfa] at h
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact hfa
          | inr hxrest => exact ih h x hxrest

/-- Two `List.filter` calls on the same list with extensionally equal predicates are equal. -/
theorem list_filter_ext {alpha : Type} (xs : List alpha) (p q : alpha -> Bool)
    (heq : forall x, Membership.mem xs x -> p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter_cons]
      have hx := heq x List.mem_cons_self
      have hrest := ih (fun y hy => heq y (List.mem_cons_of_mem x hy))
      rw [hx, hrest]

/-- Bridge embedding a `FinLTS numAct` into `Geuvers25.LTS`. -/
def FinLTS.toGeuversLTS {numAct : Nat} (A : FinLTS numAct) :
    Geuvers25.LTS (Fin A.numStates) (Fin numAct) where
  step := fun a q q' => A.Step q a q'

/-- Every finite LTS is image-finite in the sense of `Geuvers25.LTS.ImageFinite`. -/
theorem finLTS_imageFinite {numAct : Nat} (A : FinLTS numAct) :
    (FinLTS.toGeuversLTS A).ImageFinite := fun q a =>
  Exists.intro ((List.finRange A.numStates).filter (fun q' => A.edge q a q'))
    (fun q' hstep => List.mem_filter.mpr (And.intro (List.mem_finRange q') hstep))

/-- Disjoint sum LTS `A + B` in `Geuvers25.LTS` for bisimulation across `FinLTS`. -/
def SumLTS {numAct : Nat} (A B : FinLTS numAct) :
    Geuvers25.LTS (Sum (Fin A.numStates) (Fin B.numStates)) (Fin numAct) where
  step := fun a x y =>
    match x, y with
    | Sum.inl q1, Sum.inl q2 => A.Step q1 a q2
    | Sum.inr r1, Sum.inr r2 => B.Step r1 a r2
    | _, _ => False

/-- The disjoint sum `SumLTS A B` is image-finite. -/
theorem sumLTS_imageFinite {numAct : Nat} (A B : FinLTS numAct) :
    (SumLTS A B).ImageFinite := fun x a => by
  cases x with
  | inl q =>
      refine Exists.intro (((List.finRange A.numStates).filter (fun q' => A.edge q a q')).map Sum.inl)
        (fun y hy => ?_)
      cases y with
      | inr _ => cases hy
      | inl q' => exact List.mem_map.mpr (Exists.intro q' (And.intro
          (List.mem_filter.mpr (And.intro (List.mem_finRange q') hy)) rfl))
  | inr r =>
      refine Exists.intro (((List.finRange B.numStates).filter (fun r' => B.edge r a r')).map Sum.inr)
        (fun y hy => ?_)
      cases y with
      | inl _ => cases hy
      | inr r' => exact List.mem_map.mpr (Exists.intro r' (And.intro
          (List.mem_filter.mpr (And.intro (List.mem_finRange r') hy)) rfl))

/-- An LTS isomorphism `LTSIso A B` induces a `Geuvers25.StrongBisim` between initial states. -/
theorem bisim_of_ltsIso {numAct : Nat} {A B : FinLTS numAct} (hiso : FinLTS.LTSIso A B) :
    StrongBisim (SumLTS A B) (Sum.inl A.init) (Sum.inr B.init) := by
  cases hiso with | intro f hf => cases hf with | intro g hg =>
    let R : Sum (Fin A.numStates) (Fin B.numStates) -> Sum (Fin A.numStates) (Fin B.numStates) -> Prop :=
      fun x y => match x, y with
        | Sum.inl q, Sum.inr r => r = f q
        | Sum.inr r, Sum.inl q => r = f q
        | _, _ => False
    refine Exists.intro R (And.intro (And.intro ?_ ?_) (hg.1.1.symm))
    . intro x y hxy
      cases x <;> cases y <;> simp only [R] at hxy |-
      . exact hxy
      . exact hxy
    . intro x y x' a hxy hstep
      cases x with
      | inl q =>
          cases y with
          | inl _ => cases hxy
          | inr r =>
              cases x' with
              | inr _ => cases hstep
              | inl q' =>
                  have hr : r = f q := hxy
                  refine Exists.intro (Sum.inr (f q')) (And.intro ?_ rfl)
                  change B.Step r a (f q')
                  rw [hr]; exact hg.1.2 q a q' hstep
      | inr r =>
          cases y with
          | inr _ => cases hxy
          | inl q =>
              cases x' with
              | inl _ => cases hstep
              | inr r' =>
                  have hr : r = f q := hxy
                  have hsA : A.Step (g r) a (g r') := hg.2.1.2 r a r' hstep
                  rw [hr, hg.2.2.1 q] at hsA
                  exact Exists.intro (Sum.inl (g r')) (And.intro hsA (hg.2.2.2 r').symm)

/-! ## Section 2: Hyper Modal Transition Systems and Modal Semantics (`Def. 12-14`) -/

/-- A Hyper Modal Transition System (`Def. 12`) over `numAct` actions and `numStates` states. -/
structure HMTS (numAct : Nat) where
  -- Number of states `|S_M|`.
  numStates : Nat
  -- Initial state membership `S_{0, M}`.
  init : Fin numStates -> Bool
  -- Permitted may-transitions `s --a--> s'`.
  may : Fin numStates -> Fin numAct -> Fin numStates -> Bool
  -- Required hyper-must edges `(s, D)` where each `D` is a non-empty disjunction of `(a, s')`.
  mustEdges : Fin numStates -> List (List (Prod (Fin numAct) (Fin numStates)))

namespace HMTS

/-- Initial state predicate `s in S_{0, M}`. -/
def IsInit {numAct : Nat} (M : HMTS numAct) (s : Fin M.numStates) : Prop :=
  M.init s = true

/-- List of all initial states `S_{0, M}`. -/
def initList {numAct : Nat} (M : HMTS numAct) : List (Fin M.numStates) :=
  (List.finRange M.numStates).filter M.init

/-- Membership iff for `M.initList`. -/
theorem mem_initList_iff {numAct : Nat} (M : HMTS numAct) (s : Fin M.numStates) :
    Membership.mem M.initList s <-> M.IsInit s := by
  simp [initList, IsInit, List.mem_filter, List.mem_finRange]

/-- May-transition predicate `s --a--> s'`. -/
def May {numAct : Nat} (M : HMTS numAct) (s : Fin M.numStates) (a : Fin numAct)
    (s' : Fin M.numStates) : Prop :=
  M.may s a s' = true

/-- Computable decidability of `HMTS.May M s a s'`. -/
instance instDecidableMay {numAct : Nat} (M : HMTS numAct) (s : Fin M.numStates) (a : Fin numAct)
    (s' : Fin M.numStates) : Decidable (M.May s a s') :=
  inferInstanceAs (Decidable (M.may s a s' = true))

/-- Must-hyper-edge predicate `(s, D) in must`. -/
def Must {numAct : Nat} (M : HMTS numAct) (s : Fin M.numStates)
    (D : List (Prod (Fin numAct) (Fin M.numStates))) : Prop :=
  Membership.mem (M.mustEdges s) D

/-- Well-formedness of an hMTS (`Def. 12`): non-empty `S_{0,M}`, non-empty must hyper-edges,
and every branch `(a, s') in D` belongs to `may`. -/
def Valid {numAct : Nat} (M : HMTS numAct) : Prop :=
  (Exists fun s0 : Fin M.numStates => M.IsInit s0) /\
    forall (s : Fin M.numStates) (D : List (Prod (Fin numAct) (Fin M.numStates))),
      M.Must s D -> Not (D = []) /\ forall p, Membership.mem D p -> M.May s p.1 p.2

/-- Computable boolean test for `HMTS.Valid M`. -/
def validB {numAct : Nat} (M : HMTS numAct) : Bool :=
  (List.finRange M.numStates).any M.init &&
  (List.finRange M.numStates).all (fun s =>
    (M.mustEdges s).all (fun D => !D.isEmpty && D.all (fun p => M.may s p.1 p.2)))

/-- Reflection between `M.validB` and `M.Valid`. -/
theorem validB_eq_true_iff {numAct : Nat} (M : HMTS numAct) : M.validB = true <-> M.Valid := by
  unfold validB Valid
  simp only [Bool.and_eq_true, list_any_eq_true_iff, List.all_eq_true, Bool.not_eq_true']
  constructor
  . intro h
    refine And.intro ?_ (fun s D hD => ?_)
    . cases h.1 with | intro s0 hs0 => exact Exists.intro s0 hs0.2
    . have hD' := h.2 s (List.mem_finRange s) D hD
      refine And.intro (fun hemp => by subst hemp; simp at hD') (fun p hp => hD'.2 p hp)
  . intro h
    refine And.intro ?_ (fun s _ D hD => ?_)
    . cases h.1 with | intro s0 hs0 => exact Exists.intro s0 (And.intro (List.mem_finRange s0) hs0)
    . have hDs := h.2 s D hD
      refine And.intro ?_ (fun p hp => hDs.2 p hp)
      cases D with
      | nil => exact False.elim (hDs.1 rfl)
      | cons _ _ => rfl

/-- Computable decidability of `HMTS.Valid`. -/
instance instDecidableValid {numAct : Nat} (M : HMTS numAct) : Decidable M.Valid :=
  match h : M.validB with
  | true => isTrue ((validB_eq_true_iff M).mp h)
  | false => isFalse (fun hv => by have ht := (validB_eq_true_iff M).mpr hv; rw [ht] at h; cases h)

/-- An hMTS is deterministic (`Def. 12`) if it has one initial state and deterministic may edges. -/
def IsDeterministic {numAct : Nat} (M : HMTS numAct) : Prop :=
  M.initList.length = 1 /\
    forall (s : Fin M.numStates) (a : Fin numAct) (s1 s2 : Fin M.numStates),
      M.May s a s1 -> M.May s a s2 -> s1 = s2

/-- Computable decidability of `HMTS.IsDeterministic`. -/
instance instDecidableIsDeterministic {numAct : Nat} (M : HMTS numAct) :
    Decidable M.IsDeterministic :=
  let _ : Decidable (forall s a s1 s2, M.May s a s1 -> M.May s a s2 -> s1 = s2) :=
    decForallFin M.numStates _ (fun _ => decForallFin numAct _ (fun _ =>
      decForallFin M.numStates _ (fun _ => decForallFin M.numStates _ (fun _ => inferInstance))))
  inferInstanceAs (Decidable (M.initList.length = 1 /\ _))

/-- A standard modal transition system (`Def. 12`) has one initial state and singleton must edges. -/
def IsStandardMTS {numAct : Nat} (M : HMTS numAct) : Prop :=
  M.initList.length = 1 /\
    forall (s : Fin M.numStates) (D : List (Prod (Fin numAct) (Fin M.numStates))),
      M.Must s D -> D.length = 1

/-- Computable decidability of `HMTS.IsStandardMTS`. -/
instance instDecidableIsStandardMTS {numAct : Nat} (M : HMTS numAct) : Decidable M.IsStandardMTS :=
  let decMust : Decidable (forall s D, M.Must s D -> D.length = 1) :=
    match h : (List.finRange M.numStates).all (fun s => (M.mustEdges s).all (fun D => decide (D.length = 1))) with
    | true => isTrue (fun s D hD => by
        simp only [List.all_eq_true, decide_eq_true_eq] at h
        exact h s (List.mem_finRange s) D hD)
    | false => isFalse (fun hall => by
        have ht : (List.finRange M.numStates).all (fun s =>
            (M.mustEdges s).all (fun D => decide (D.length = 1))) = true :=
          List.all_eq_true.mpr (fun s _ => List.all_eq_true.mpr (fun D hD => decide_eq_true (hall s D hD)))
        rw [ht] at h; cases h)
  inferInstanceAs (Decidable (M.initList.length = 1 /\ _))

end HMTS

/-- Explicit state relation `R <= Q_A x S_M` stored as a list of pairs. -/
abbrev StateRel (nA nM : Nat) : Type := List (Prod (Fin nA) (Fin nM))

/-- Boolean membership test `(q, s) in R`. -/
def hasRelPair {nA nM : Nat} (R : StateRel nA nM) (q : Fin nA) (s : Fin nM) : Bool :=
  R.any (fun p => decide (p.1 = q) && decide (p.2 = s))

/-- Reflection between `hasRelPair` and `Membership.mem R (q, s)`. -/
theorem hasRelPair_eq_true_iff {nA nM : Nat} (R : StateRel nA nM) (q : Fin nA) (s : Fin nM) :
    hasRelPair R q s = true <-> Membership.mem R (q, s) := by
  unfold hasRelPair
  rw [list_any_eq_true_iff]
  constructor
  . intro h
    cases h with | intro p hp =>
      have hb := hp.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have heq : p = (q, s) := Prod.ext hb.1 hb.2
      rw [<- heq]; exact hp.1
  . intro hm
    exact Exists.intro (q, s) (And.intro hm (by simp))

/-- Pair-wise subset inclusion `R1 <= R2`. -/
def RelSubset {nA nM : Nat} (R1 R2 : StateRel nA nM) : Prop :=
  forall q s, Membership.mem R1 (q, s) -> Membership.mem R2 (q, s)

/-- Equivalence of two state relations as sets of pairs. -/
def RelEquiv {nA nM : Nat} (R1 R2 : StateRel nA nM) : Prop :=
  RelSubset R1 R2 /\ RelSubset R2 R1

/-- Strict subset relation `R1 < R2`. -/
def RelStrictSub {nA nM : Nat} (R1 R2 : StateRel nA nM) : Prop :=
  RelSubset R1 R2 /\ Not (RelSubset R2 R1)

/-- Boolean subset check for `RelSubset R1 R2`. -/
def relSubsetB {nA nM : Nat} (R1 R2 : StateRel nA nM) : Bool :=
  R1.all (fun p => hasRelPair R2 p.1 p.2)

/-- Reflection between `relSubsetB` and `RelSubset`. -/
theorem relSubsetB_eq_true_iff {nA nM : Nat} (R1 R2 : StateRel nA nM) :
    relSubsetB R1 R2 = true <-> RelSubset R1 R2 := by
  unfold relSubsetB RelSubset
  rw [List.all_eq_true]
  constructor
  . intro h q s hq
    exact (hasRelPair_eq_true_iff R2 q s).mp (h (q, s) hq)
  . intro h p hp
    exact (hasRelPair_eq_true_iff R2 p.1 p.2).mpr (h p.1 p.2 hp)

/-- Boolean strict-subset check for `RelStrictSub R1 R2`. -/
def relStrictSubB {nA nM : Nat} (R1 R2 : StateRel nA nM) : Bool :=
  relSubsetB R1 R2 && !(relSubsetB R2 R1)

/-- Reflection between `relStrictSubB` and `RelStrictSub`. -/
theorem relStrictSubB_eq_true_iff {nA nM : Nat} (R1 R2 : StateRel nA nM) :
    relStrictSubB R1 R2 = true <-> RelStrictSub R1 R2 := by
  unfold relStrictSubB RelStrictSub
  simp only [Bool.and_eq_true, Bool.not_eq_true', relSubsetB_eq_true_iff]
  constructor
  . intro h
    exact And.intro h.1 (fun h2 => by have ht := (relSubsetB_eq_true_iff R2 R1).mpr h2; rw [ht] at h; cases h.2)
  . intro h; refine And.intro h.1 ?_
    cases hb : relSubsetB R2 R1 with
    | false => rfl
    | true => exact False.elim (h.2 ((relSubsetB_eq_true_iff R2 R1).mp hb))

/-- Transitivity of `RelSubset`. -/
theorem relSubset_trans {nA nM : Nat} {R1 R2 R3 : StateRel nA nM}
    (h12 : RelSubset R1 R2) (h23 : RelSubset R2 R3) : RelSubset R1 R3 :=
  fun q s h => h23 q s (h12 q s h)

/-- Insert a pair into a `StateRel` if not already present. -/
def relInsert {nA nM : Nat} (R : StateRel nA nM) (p : Prod (Fin nA) (Fin nM)) : StateRel nA nM :=
  if hasRelPair R p.1 p.2 then R else p :: R

/-- Membership iff for `relInsert`. -/
theorem mem_relInsert_iff {nA nM : Nat} (R : StateRel nA nM) (p x : Prod (Fin nA) (Fin nM)) :
    Membership.mem (relInsert R p) x <-> x = p \/ Membership.mem R x := by
  unfold relInsert
  cases hp : hasRelPair R p.1 p.2 with
  | true =>
      simp only [ite_true]
      exact Iff.intro (fun h => Or.inr h) (fun h => by
        cases h with
        | inl hx => subst hx; exact (hasRelPair_eq_true_iff R x.1 x.2).mp hp
        | inr hr => exact hr)
  | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons]

/-- `R <= relInsert R p`. -/
theorem relSubset_relInsert {nA nM : Nat} (R : StateRel nA nM) (p : Prod (Fin nA) (Fin nM)) :
    RelSubset R (relInsert R p) := fun q s hm =>
  (mem_relInsert_iff R p (q, s)).mpr (Or.inr hm)

/-- Enumeration of all pairs `Fin nA x Fin nM`. -/
def allStatePairs (nA nM : Nat) : StateRel nA nM :=
  (List.finRange nA).flatMap (fun q => (List.finRange nM).map (fun s => (q, s)))

/-- Every pair `(q, s)` belongs to `allStatePairs nA nM`. -/
theorem mem_allStatePairs (nA nM : Nat) (p : Prod (Fin nA) (Fin nM)) :
    Membership.mem (allStatePairs nA nM) p := by
  simp only [allStatePairs, List.mem_flatMap, List.mem_map]
  exact Exists.intro p.1 (And.intro (List.mem_finRange p.1)
    (Exists.intro p.2 (And.intro (List.mem_finRange p.2) rfl)))

/-- Canonicalized representation of `R` filtered out of `allStatePairs nA nM`. -/
def canonRel (nA nM : Nat) (R : StateRel nA nM) : StateRel nA nM :=
  (allStatePairs nA nM).filter (fun p => hasRelPair R p.1 p.2)

/-- Membership iff for `canonRel`. -/
theorem mem_canonRel_iff (nA nM : Nat) (R : StateRel nA nM) (p : Prod (Fin nA) (Fin nM)) :
    Membership.mem (canonRel nA nM R) p <-> Membership.mem R p := by
  simp only [canonRel, List.mem_filter, hasRelPair_eq_true_iff]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (mem_allStatePairs nA nM p) h)

/-- Canonicalization preserves set equivalence. -/
theorem canonRel_equiv (nA nM : Nat) (R : StateRel nA nM) : RelEquiv (canonRel nA nM R) R :=
  And.intro (fun q s hm => (mem_canonRel_iff nA nM R (q, s)).mp hm)
    (fun q s hm => (mem_canonRel_iff nA nM R (q, s)).mpr hm)

/-- Set-equivalent relations have identical canonical forms. -/
theorem canonRel_eq_of_equiv {nA nM : Nat} {R1 R2 : StateRel nA nM} (h : RelEquiv R1 R2) :
    canonRel nA nM R1 = canonRel nA nM R2 := by
  apply list_filter_ext
  intro p _
  cases h1 : hasRelPair R1 p.1 p.2 <;> cases h2 : hasRelPair R2 p.1 p.2
  case false.false => rfl
  case true.true => rfl
  case true.false =>
      have hm := h.1 p.1 p.2 ((hasRelPair_eq_true_iff R1 p.1 p.2).mp h1)
      have ht := (hasRelPair_eq_true_iff R2 p.1 p.2).mpr hm
      rw [ht] at h2; cases h2
  case false.true =>
      have hm := h.2 p.1 p.2 ((hasRelPair_eq_true_iff R2 p.1 p.2).mp h2)
      have ht := (hasRelPair_eq_true_iff R1 p.1 p.2).mpr hm
      rw [ht] at h1; cases h1

/-- Number of distinct pairs `(q, s)` in `R`. -/
def relCard (nA nM : Nat) (R : StateRel nA nM) : Nat :=
  (canonRel nA nM R).length

/-- Upper bound `relCard nA nM R <= nA * nM`. -/
theorem relCard_le_prod (nA nM : Nat) (R : StateRel nA nM) : relCard nA nM R <= nA * nM := by
  unfold relCard canonRel
  have hsub := List.Sublist.length_le
    (List.filter_sublist (p := fun p => hasRelPair R p.1 p.2) (l := allStatePairs nA nM))
  have hlen : (allStatePairs nA nM).length = nA * nM := by
    unfold allStatePairs
    have hflat : forall (xs : List (Fin nA)),
        (xs.flatMap (fun q => (List.finRange nM).map (fun s => (q, s)))).length = xs.length * nM := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            ih, List.length_cons]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat (List.finRange nA), List.length_finRange]
  rw [hlen] at hsub
  exact hsub

/-- Subset inclusion implies cardinality inequality `relCard R1 <= relCard R2`. -/
theorem relCard_le_of_subset {nA nM : Nat} {R1 R2 : StateRel nA nM} (h : RelSubset R1 R2) :
    relCard nA nM R1 <= relCard nA nM R2 := by
  unfold relCard canonRel
  refine (list_filter_length_le_and_lt _ _ (allStatePairs nA nM) (fun p _ hp => ?_)).1
  exact (hasRelPair_eq_true_iff R2 p.1 p.2).mpr (h p.1 p.2 ((hasRelPair_eq_true_iff R1 p.1 p.2).mp hp))

/-- Strict subset implies strict cardinality inequality `relCard R1 < relCard R2`. -/
theorem relCard_lt_of_strictSub {nA nM : Nat} {R1 R2 : StateRel nA nM} (h : RelStrictSub R1 R2) :
    relCard nA nM R1 < relCard nA nM R2 := by
  unfold relCard canonRel
  have hex : Exists fun p => Membership.mem (allStatePairs nA nM) p /\
      hasRelPair R1 p.1 p.2 = false /\ hasRelPair R2 p.1 p.2 = true := by
    have hnot : Exists fun p : Prod (Fin nA) (Fin nM) =>
        Membership.mem R2 p /\ Not (Membership.mem R1 p) := by
      cases decExistsFin nA (fun q => Exists fun s : Fin nM =>
          Membership.mem R2 (q, s) /\ Not (Membership.mem R1 (q, s)))
          (fun _ => decExistsFin nM _ (fun _ => inferInstance)) with
      | isTrue he =>
          cases he with | intro q hq => cases hq with | intro s hs => exact Exists.intro (q, s) hs
      | isFalse hn =>
          exfalso; apply h.2; intro q s h2
          cases h1 : hasRelPair R1 q s with
          | true => exact (hasRelPair_eq_true_iff R1 q s).mp h1
          | false =>
              have hnot1 : Not (Membership.mem R1 (q, s)) := fun hm1 => by
                have ht := (hasRelPair_eq_true_iff R1 q s).mpr hm1
                rw [ht] at h1; cases h1
              exact False.elim (hn (Exists.intro q (Exists.intro s (And.intro h2 hnot1))))
    cases hnot with | intro p hp =>
      refine Exists.intro p (And.intro (mem_allStatePairs nA nM p) (And.intro ?_
        ((hasRelPair_eq_true_iff R2 p.1 p.2).mpr hp.1)))
      cases hb : hasRelPair R1 p.1 p.2 with
      | false => rfl
      | true => exact False.elim (hp.2 ((hasRelPair_eq_true_iff R1 p.1 p.2).mp hb))
  exact (list_filter_length_le_and_lt _ _ (allStatePairs nA nM) (fun p _ hp =>
    (hasRelPair_eq_true_iff R2 p.1 p.2).mpr (h.1 p.1 p.2 ((hasRelPair_eq_true_iff R1 p.1 p.2).mp hp)))).2 hex

/-- Inserting a fresh pair strictly increases `relCard`. -/
theorem relCard_lt_relInsert {nA nM : Nat} {R : StateRel nA nM} {p : Prod (Fin nA) (Fin nM)}
    (hnot : hasRelPair R p.1 p.2 = false) :
    relCard nA nM R < relCard nA nM (relInsert R p) := by
  refine relCard_lt_of_strictSub (And.intro (relSubset_relInsert R p) (fun hback => ?_))
  have hm : Membership.mem R p := hback p.1 p.2 ((mem_relInsert_iff R p p).mpr (Or.inl rfl))
  have ht := (hasRelPair_eq_true_iff R p.1 p.2).mpr hm
  rw [ht] at hnot; cases hnot

/-- Initial-pair requirement `(A.init, s0) in R` for some `s0 in S_{0, M}`. -/
def HasInitPair {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Prop :=
  Exists fun s0 : Fin M.numStates => M.IsInit s0 /\ Membership.mem R (A.init, s0)

/-- Computable boolean test for `HasInitPair A M R`. -/
def hasInitPairB {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Bool :=
  (List.finRange M.numStates).any (fun s0 => M.init s0 && hasRelPair R A.init s0)

/-- Reflection between `hasInitPairB` and `HasInitPair`. -/
theorem hasInitPairB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    hasInitPairB A M R = true <-> HasInitPair A M R := by
  unfold hasInitPairB HasInitPair
  rw [list_any_eq_true_iff]
  constructor
  . intro h
    cases h with | intro s0 hs0 =>
      have hb := hs0.2
      simp only [Bool.and_eq_true] at hb
      exact Exists.intro s0 (And.intro hb.1 ((hasRelPair_eq_true_iff R A.init s0).mp hb.2))
  . intro h
    cases h with | intro s0 hs0 =>
      exact Exists.intro s0 (And.intro (List.mem_finRange s0) (by
        simp [HMTS.IsInit] at hs0; simp [hs0.1, (hasRelPair_eq_true_iff R A.init s0).mpr hs0.2]))

/-- May-simulation closure condition of `Def. 13` / `Def. 14`: every LTS edge `q -a-> q'` from
`(q, s) in R` is matched by some `M.May s a s'` with `(q', s') in R`. -/
def IsSimClosed {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Prop :=
  forall (q : Fin A.numStates) (s : Fin M.numStates) (a : Fin numAct) (q' : Fin A.numStates),
    Membership.mem R (q, s) -> A.Step q a q' ->
    Exists fun s' : Fin M.numStates => M.May s a s' /\ Membership.mem R (q', s')

/-- Computable boolean test for `IsSimClosed A M R`. -/
def isSimClosedB {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Bool :=
  R.all (fun qs =>
    (List.finRange numAct).all (fun a =>
      (List.finRange A.numStates).all (fun q' =>
        if A.edge qs.1 a q' then
          (List.finRange M.numStates).any (fun s' => M.may qs.2 a s' && hasRelPair R q' s')
        else true)))

/-- Reflection between `isSimClosedB` and `IsSimClosed`. -/
theorem isSimClosedB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    isSimClosedB A M R = true <-> IsSimClosed A M R := by
  unfold isSimClosedB IsSimClosed
  simp only [List.all_eq_true]
  constructor
  . intro h q s a q' hqs hstep
    have ha := h (q, s) hqs a (List.mem_finRange a) q' (List.mem_finRange q')
    change (if A.edge q a q' then _ else true) = true at ha
    have hst : A.edge q a q' = true := hstep
    simp only [hst, ite_true, list_any_eq_true_iff, Bool.and_eq_true] at ha
    cases ha with | intro s' hs' =>
      exact Exists.intro s' (And.intro hs'.2.1 ((hasRelPair_eq_true_iff R q' s').mp hs'.2.2))
  . intro h qs hqs a _ q' _
    cases hed : A.edge qs.1 a q' with
    | false => simp
    | true =>
        simp only [ite_true, list_any_eq_true_iff, Bool.and_eq_true]
        cases h qs.1 qs.2 a q' hqs hed with | intro s' hs' =>
          exact Exists.intro s' (And.intro (List.mem_finRange s')
            (And.intro hs'.1 ((hasRelPair_eq_true_iff R q' s').mpr hs'.2)))

/-- Expansion relation predicate `R in RE(A, M)` (`Def. 14`). -/
def IsExpansionRel {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Prop :=
  HasInitPair A M R /\ IsSimClosed A M R

/-- Boolean check for `IsExpansionRel A M R`. -/
def isExpansionRelB {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Bool :=
  hasInitPairB A M R && isSimClosedB A M R

/-- Reflection between `isExpansionRelB` and `IsExpansionRel`. -/
theorem isExpansionRelB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    isExpansionRelB A M R = true <-> IsExpansionRel A M R := by
  unfold isExpansionRelB IsExpansionRel
  simp only [Bool.and_eq_true, hasInitPairB_eq_true_iff, isSimClosedB_eq_true_iff]

/-- Must-hyper-edge satisfaction condition of `Def. 13`. -/
def MustSatisfied {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Prop :=
  forall (q : Fin A.numStates) (s : Fin M.numStates)
      (D : List (Prod (Fin numAct) (Fin M.numStates))),
    Membership.mem R (q, s) -> M.Must s D ->
    Exists fun p : Prod (Fin numAct) (Fin M.numStates) =>
      Membership.mem D p /\ Exists fun q' : Fin A.numStates =>
        A.Step q p.1 q' /\ Membership.mem R (q', p.2)

/-- Computable boolean test for `MustSatisfied A M R`. -/
def mustSatisfiedB {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Bool :=
  R.all (fun qs =>
    (M.mustEdges qs.2).all (fun D =>
      D.any (fun p => (List.finRange A.numStates).any (fun q' =>
        A.edge qs.1 p.1 q' && hasRelPair R q' p.2))))

/-- Reflection between `mustSatisfiedB` and `MustSatisfied`. -/
theorem mustSatisfiedB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    mustSatisfiedB A M R = true <-> MustSatisfied A M R := by
  unfold mustSatisfiedB MustSatisfied
  simp only [List.all_eq_true, list_any_eq_true_iff, Bool.and_eq_true]
  constructor
  . intro h q s D hqs hD
    cases h (q, s) hqs D hD with | intro p hp =>
      cases hp.2 with | intro q' hq' =>
        exact Exists.intro p (And.intro hp.1 (Exists.intro q'
          (And.intro hq'.2.1 ((hasRelPair_eq_true_iff R q' p.2).mp hq'.2.2))))
  . intro h qs hqs D hD
    cases h qs.1 qs.2 D hqs hD with | intro p hp =>
      cases hp.2 with | intro q' hq' =>
        exact Exists.intro p (And.intro hp.1 (Exists.intro q' (And.intro (List.mem_finRange q')
          (And.intro hq'.1 ((hasRelPair_eq_true_iff R q' p.2).mpr hq'.2)))))

/-- Implementation relation `A |= M` via `R` (`Def. 13`). -/
def IsImplRel {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Prop :=
  IsExpansionRel A M R /\ MustSatisfied A M R

/-- Boolean check for `IsImplRel A M R`. -/
def isImplRelB {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : Bool :=
  isExpansionRelB A M R && mustSatisfiedB A M R

/-- Reflection between `isImplRelB` and `IsImplRel`. -/
theorem isImplRelB_eq_true_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    isImplRelB A M R = true <-> IsImplRel A M R := by
  unfold isImplRelB IsImplRel
  simp only [Bool.and_eq_true, isExpansionRelB_eq_true_iff, mustSatisfiedB_eq_true_iff]

/-- Every implementation relation is an expansion relation (`Def. 14`). -/
theorem isImplRel_isExpansionRel {numAct : Nat} {A : FinLTS numAct} {M : HMTS numAct}
    {R : StateRel A.numStates M.numStates} (h : IsImplRel A M R) : IsExpansionRel A M R :=
  h.1

/-- An LTS `A` implements an hMTS `M` (`A |= M`, `Def. 13`) iff some `IsImplRel A M R` exists. -/
def Implements {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct) : Prop :=
  Exists fun R : StateRel A.numStates M.numStates => IsImplRel A M R

/-- Homomorphism image `f(R) = { (f(q), s) | (q, s) in R }` (`Def. 14`). -/
def imageRel {nA nB nM : Nat} (f : Fin nA -> Fin nB) (R : StateRel nA nM) : StateRel nB nM :=
  R.map (fun p => (f p.1, p.2))

/-- Membership iff for `imageRel`. -/
theorem mem_imageRel_iff {nA nB nM : Nat} (f : Fin nA -> Fin nB) (R : StateRel nA nM)
    (qb : Fin nB) (s : Fin nM) :
    Membership.mem (imageRel f R) (qb, s) <->
      Exists fun q : Fin nA => f q = qb /\ Membership.mem R (q, s) := by
  unfold imageRel
  rw [List.mem_map]
  constructor
  . intro h
    cases h with | intro p hp =>
      have hfst : f p.1 = qb := congrArg Prod.fst hp.2
      have hsnd : p.2 = s := congrArg Prod.snd hp.2
      rw [<- hsnd]; exact Exists.intro p.1 (And.intro hfst hp.1)
  . intro h
    cases h with | intro q hq =>
      exact Exists.intro (q, s) (And.intro hq.2 (Prod.ext hq.1 rfl))

/-- Pulling back a state relation along `f : Fin nA -> Fin nB`. -/
def pullbackRel {nA nB nM : Nat} (f : Fin nA -> Fin nB) (R : StateRel nB nM) :
    StateRel nA nM :=
  (allStatePairs nA nM).filter (fun p => hasRelPair R (f p.1) p.2)

/-- Membership iff for `pullbackRel`. -/
theorem mem_pullbackRel_iff {nA nB nM : Nat} (f : Fin nA -> Fin nB) (R : StateRel nB nM)
    (q : Fin nA) (s : Fin nM) :
    Membership.mem (pullbackRel f R) (q, s) <-> Membership.mem R (f q, s) := by
  simp only [pullbackRel, List.mem_filter, hasRelPair_eq_true_iff]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (mem_allStatePairs nA nM (q, s)) h)

/-- Pulling back a relation `R_B` preserves `f(f^-1(R_B)) <= R_B`. -/
theorem imageRel_pullback_subset {nA nB nM : Nat} (f : Fin nA -> Fin nB) (R : StateRel nB nM) :
    RelSubset (imageRel f (pullbackRel f R)) R := by
  intro qb s hmem
  cases (mem_imageRel_iff f (pullbackRel f R) qb s).mp hmem with | intro q hq =>
    rw [<- hq.1]
    exact (mem_pullbackRel_iff f R q s).mp hq.2

/-- Pulling back an expansion relation along an LTS homomorphism yields an expansion relation. -/
theorem isExpansionRel_pullback {numAct : Nat} {A B : FinLTS numAct} {M : HMTS numAct}
    {f : Fin A.numStates -> Fin B.numStates} (hf : FinLTS.LTSHom A B f)
    {R : StateRel B.numStates M.numStates} (hR : IsExpansionRel B M R) :
    IsExpansionRel A M (pullbackRel f R) := by
  refine And.intro ?_ ?_
  . cases hR.1 with | intro s0 hs0 =>
      refine Exists.intro s0 (And.intro hs0.1 ((mem_pullbackRel_iff f R A.init s0).mpr ?_))
      rw [hf.1]; exact hs0.2
  . intro q s a q' hqs hstep
    have hmB := (mem_pullbackRel_iff f R q s).mp hqs
    cases hR.2 (f q) s a (f q') hmB (hf.2 q a q' hstep) with | intro s' hs' =>
      exact Exists.intro s' (And.intro hs'.1 ((mem_pullbackRel_iff f R q' s').mpr hs'.2))

/-- An LTS isomorphism `LTSIso A B` preserves implementation `A |= M -> B |= M`. -/
theorem implements_of_ltsIso {numAct : Nat} {A B : FinLTS numAct} {M : HMTS numAct}
    (hiso : FinLTS.LTSIso A B) (himp : Implements A M) : Implements B M := by
  cases hiso with | intro f hf => cases hf with | intro g hg =>
    cases himp with | intro R hR =>
      refine Exists.intro (imageRel f R) (And.intro (And.intro ?_ ?_) ?_)
      . cases hR.1.1 with | intro s0 hs0 =>
          refine Exists.intro s0 (And.intro hs0.1 ((mem_imageRel_iff f R B.init s0).mpr ?_))
          exact Exists.intro A.init (And.intro hg.1.1 hs0.2)
      . intro qb s a qb' hqs hstep
        cases (mem_imageRel_iff f R qb s).mp hqs with | intro qa hqa =>
          have hstepA : A.Step (g qb) a (g qb') := hg.2.1.2 qb a qb' hstep
          rw [<- hqa.1, hg.2.2.1 qa] at hstepA
          cases hR.1.2 qa s a (g qb') hqa.2 hstepA with | intro s' hs' =>
            refine Exists.intro s' (And.intro hs'.1 ((mem_imageRel_iff f R qb' s').mpr ?_))
            exact Exists.intro (g qb') (And.intro (hg.2.2.2 qb') hs'.2)
      . intro qb s D hqs hD
        cases (mem_imageRel_iff f R qb s).mp hqs with | intro qa hqa =>
          cases hR.2 qa s D hqa.2 hD with | intro p hp =>
            cases hp.2 with | intro qa' hqa' =>
              refine Exists.intro p (And.intro hp.1 (Exists.intro (f qa') (And.intro ?_ ?_)))
              . rw [<- hqa.1]; exact hg.1.2 qa p.1 qa' hqa'.1
              . exact (mem_imageRel_iff f R (f qa') p.2).mpr
                  (Exists.intro qa' (And.intro rfl hqa'.2))

/-! ## Section 3: Goal-Directed Minimal Expansion Closures (`minExpansions`) -/

/-- Find the first unsatisfied `(q, s, a, q')` witness breaking `IsSimClosed B M R`. -/
def findViolatedStep {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel B.numStates M.numStates) :
    Option (Prod (Fin B.numStates) (Prod (Fin M.numStates) (Prod (Fin numAct) (Fin B.numStates)))) :=
  R.findSome? (fun qs =>
    (allEdgesList B).findSome? (fun e =>
      if decide (e.1 = qs.1) &&
         !((List.finRange M.numStates).any (fun s' => M.may qs.2 e.2.1 s' && hasRelPair R e.2.2 s')) then
        some (qs.1, qs.2, e.2.1, e.2.2)
      else none))

/-- `findViolatedStep B M R = none` is equivalent to `IsSimClosed B M R`. -/
theorem findViolatedStep_eq_none_iff {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel B.numStates M.numStates) :
    findViolatedStep B M R = none <-> IsSimClosed B M R := by
  constructor
  . intro h q s a q' hqs hstep
    have hnone := list_findSome?_eq_none h (q, s) hqs
    dsimp only at hnone
    have he := list_findSome?_eq_none hnone (q, a, q') ((mem_allEdgesList_iff B q a q').mpr hstep)
    dsimp only at he
    cases hany : (List.finRange M.numStates).any (fun s' => M.may s a s' && hasRelPair R q' s') with
    | false => simp [hany] at he
    | true =>
        cases (list_any_eq_true_iff _ _).mp hany with | intro s' hs' =>
          have hb := hs'.2
          simp only [Bool.and_eq_true] at hb
          exact Exists.intro s' (And.intro hb.1 ((hasRelPair_eq_true_iff R q' s').mp hb.2))
  . intro hsim
    unfold findViolatedStep
    cases hfind : R.findSome? (fun qs =>
        (allEdgesList B).findSome? (fun e =>
          if decide (e.1 = qs.1) &&
             !((List.finRange M.numStates).any (fun s' => M.may qs.2 e.2.1 s' && hasRelPair R e.2.2 s')) then
            some (qs.1, qs.2, e.2.1, e.2.2)
          else none)) with
    | none => rfl
    | some w =>
        cases list_findSome?_some_mem hfind with | intro qs hqs =>
          cases list_findSome?_some_mem hqs.2 with | intro e he =>
            have hed := (mem_allEdgesList_iff B e.1 e.2.1 e.2.2).mp he.1
            have hcond := he.2
            cases hdec : decide (e.1 = qs.1) &&
                !((List.finRange M.numStates).any (fun s' => M.may qs.2 e.2.1 s' && hasRelPair R e.2.2 s')) with
            | false => simp [hdec] at hcond
            | true =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdec
                rw [hdec.1] at hed
                cases hsim qs.1 qs.2 e.2.1 e.2.2 hqs.1 hed with | intro s' hs' =>
                  have ht : (List.finRange M.numStates).any
                      (fun x => M.may qs.2 e.2.1 x && hasRelPair R e.2.2 x) = true :=
                    (list_any_eq_true_iff _ _).mpr (Exists.intro s' (And.intro (List.mem_finRange s')
                      (by simp [HMTS.May] at hs'; simp [hs'.1, (hasRelPair_eq_true_iff R e.2.2 s').mpr hs'.2])))
                  rw [ht] at hdec; cases hdec.2

/-- Properties extracted from `findViolatedStep B M R = some (q, s, a, q')`. -/
theorem findViolatedStep_some_spec {numAct : Nat} {B : FinLTS numAct} {M : HMTS numAct}
    {R : StateRel B.numStates M.numStates} {q q' : Fin B.numStates} {s : Fin M.numStates}
    {a : Fin numAct} (h : findViolatedStep B M R = some (q, s, a, q')) :
    Membership.mem R (q, s) /\ B.Step q a q' /\
    forall s' : Fin M.numStates, M.May s a s' -> hasRelPair R q' s' = false := by
  unfold findViolatedStep at h
  cases list_findSome?_some_mem h with | intro qs hqs =>
    cases list_findSome?_some_mem hqs.2 with | intro e he =>
      have hed := (mem_allEdgesList_iff B e.1 e.2.1 e.2.2).mp he.1
      have hcond := he.2
      cases hdec : decide (e.1 = qs.1) &&
          !((List.finRange M.numStates).any (fun s' => M.may qs.2 e.2.1 s' && hasRelPair R e.2.2 s')) with
      | false => simp [hdec] at hcond
      | true =>
          simp only [hdec, ite_true, Option.some.injEq] at hcond
          have hb := hdec
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          have hq1 : qs.1 = q := congrArg Prod.fst hcond
          have hs1 : qs.2 = s := congrArg (fun x => x.2.1) hcond
          have ha1 : e.2.1 = a := congrArg (fun x => x.2.2.1) hcond
          have hq2 : e.2.2 = q' := congrArg (fun x => x.2.2.2) hcond
          refine And.intro (by rw [<- hq1, <- hs1]; exact hqs.1) (And.intro ?_ ?_)
          . rw [<- hq1, <- hb.1, <- ha1, <- hq2]; exact hed
          . intro s' hs'
            cases hr : hasRelPair R q' s' with
            | false => rfl
            | true =>
                have ht : (List.finRange M.numStates).any
                    (fun x => M.may qs.2 e.2.1 x && hasRelPair R e.2.2 x) = true :=
                  (list_any_eq_true_iff _ _).mpr (Exists.intro s' (And.intro (List.mem_finRange s')
                    (by rw [hs1, ha1, hq2]; simp [HMTS.May] at hs'; simp [hs', hr])))
                rw [ht] at hb; cases hb.2

/-- Fuel-bounded goal-directed branching closure toward `IsSimClosed B M`. -/
def expandSimFuel {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct) :
    Nat -> StateRel B.numStates M.numStates -> List (StateRel B.numStates M.numStates)
  | 0, _ => []
  | fuel + 1, R =>
      match findViolatedStep B M R with
      | none => [canonRel B.numStates M.numStates R]
      | some (_, s, a, q') =>
          let cands := (List.finRange M.numStates).filter (fun s' => M.may s a s')
          cands.flatMap (fun s' => expandSimFuel B M fuel (relInsert R (q', s')))

/-- Soundness of `expandSimFuel`: every output relation is simulation-closed and extends `R`. -/
theorem expandSimFuel_sound {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct) (fuel : Nat)
    (R R' : StateRel B.numStates M.numStates)
    (hm : Membership.mem (expandSimFuel B M fuel R) R') :
    IsSimClosed B M R' /\ RelSubset R R' := by
  induction fuel generalizing R with
  | zero => simp [expandSimFuel] at hm
  | succ n ih =>
      unfold expandSimFuel at hm
      cases hviol : findViolatedStep B M R with
      | none =>
          simp only [hviol, List.mem_singleton] at hm
          subst hm
          have hsimR := (findViolatedStep_eq_none_iff B M R).mp hviol
          have heq := canonRel_equiv B.numStates M.numStates R
          refine And.intro ?_ heq.2
          intro q s a q' hqs hstep
          cases hsimR q s a q' (heq.1 q s hqs) hstep with | intro s' hs' =>
            exact Exists.intro s' (And.intro hs'.1 (heq.2 q' s' hs'.2))
      | some w =>
          cases w with | mk q r1 => cases r1 with | mk s r2 => cases r2 with | mk a q' =>
            simp only [hviol, List.mem_flatMap] at hm
            cases hm with | intro s' hs' =>
              have hrec := ih (relInsert R (q', s')) hs'.2
              exact And.intro hrec.1 (relSubset_trans (relSubset_relInsert R (q', s')) hrec.2)

/-- Covering property of `expandSimFuel`: every simulation-closed superset `R* >= R` is
minorized by an output of `expandSimFuel` whenever `B.numStates * M.numStates - relCard R < fuel`. -/
theorem expandSimFuel_covers {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct) (fuel : Nat)
    (R Rstar : StateRel B.numStates M.numStates)
    (hfuel : B.numStates * M.numStates - relCard B.numStates M.numStates R < fuel)
    (hsim : IsSimClosed B M Rstar) (hsub : RelSubset R Rstar) :
    Exists fun R' : StateRel B.numStates M.numStates =>
      Membership.mem (expandSimFuel B M fuel R) R' /\ RelSubset R' Rstar := by
  induction fuel generalizing R with
  | zero => cases Nat.not_lt_zero _ hfuel
  | succ n ih =>
      unfold expandSimFuel
      cases hviol : findViolatedStep B M R with
      | none =>
          exact Exists.intro (canonRel B.numStates M.numStates R)
            (And.intro List.mem_cons_self (relSubset_trans (canonRel_equiv B.numStates M.numStates R).1 hsub))
      | some w =>
          cases w with | mk q r1 => cases r1 with | mk s r2 => cases r2 with | mk a q' =>
            have hspec := findViolatedStep_some_spec hviol
            have hqs_star : Membership.mem Rstar (q, s) := hsub q s hspec.1
            cases hsim q s a q' hqs_star hspec.2.1 with | intro s' hs' =>
              have hnotR : hasRelPair R q' s' = false := hspec.2.2 s' hs'.1
              have hinc := relCard_lt_relInsert (p := (q', s')) hnotR
              have hle_prod := relCard_le_prod B.numStates M.numStates (relInsert R (q', s'))
              have hfuel' : B.numStates * M.numStates -
                  relCard B.numStates M.numStates (relInsert R (q', s')) < n := by
                have hlt_sub : B.numStates * M.numStates -
                    relCard B.numStates M.numStates (relInsert R (q', s')) <
                    B.numStates * M.numStates - relCard B.numStates M.numStates R :=
                  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hinc hle_prod) hinc
                exact Nat.lt_of_lt_of_le hlt_sub (Nat.le_of_lt_succ hfuel)
              have hsub' : RelSubset (relInsert R (q', s')) Rstar := by
                intro q0 s0 hm0
                cases (mem_relInsert_iff R (q', s') (q0, s0)).mp hm0 with
                | inl heq => cases heq; exact hs'.2
                | inr hold => exact hsub q0 s0 hold
              cases ih (relInsert R (q', s')) hfuel' hsub' with | intro R' hR' =>
                refine Exists.intro R' (And.intro ?_ hR'.2)
                simp only [List.mem_flatMap, List.mem_filter]
                exact Exists.intro s' (And.intro (And.intro (List.mem_finRange s') hs'.1) hR'.1)

/-- Candidate expansion relations containing `R0` before minimal filtering. -/
def allExpansionCands {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 : StateRel B.numStates M.numStates) : List (StateRel B.numStates M.numStates) :=
  let seeds : List (StateRel B.numStates M.numStates) :=
    if hasInitPairB B M R0 then [R0]
    else M.initList.map (fun s0 => relInsert R0 (B.init, s0))
  seeds.flatMap (fun seed => expandSimFuel B M (B.numStates * M.numStates + 1) seed)

/-- Every candidate produced by `allExpansionCands` is an expansion relation extending `R0`. -/
theorem allExpansionCands_sound {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 R' : StateRel B.numStates M.numStates)
    (hm : Membership.mem (allExpansionCands B M R0) R') :
    IsExpansionRel B M R' /\ RelSubset R0 R' := by
  unfold allExpansionCands at hm
  rw [List.mem_flatMap] at hm
  cases hm with | intro seed hseed =>
    have hsim := expandSimFuel_sound B M (B.numStates * M.numStates + 1) seed R' hseed.2
    cases hinit : hasInitPairB B M R0 with
    | true =>
        have hsd := hseed.1; simp only [hinit, ite_true, List.mem_singleton] at hsd
        subst hsd
        have hip := (hasInitPairB_eq_true_iff B M seed).mp hinit
        cases hip with | intro s0 hs0 =>
          exact And.intro (And.intro (Exists.intro s0 (And.intro hs0.1 (hsim.2 B.init s0 hs0.2))) hsim.1) hsim.2
    | false =>
        have hsd := hseed.1; simp only [hinit, Bool.false_eq_true, ite_false, List.mem_map] at hsd
        cases hsd with | intro s0 hs0 =>
          rw [<- hs0.2] at hsim
          have hs0_init := (M.mem_initList_iff s0).mp hs0.1
          have hsub0 := relSubset_trans (relSubset_relInsert R0 (B.init, s0)) hsim.2
          have hpair : Membership.mem R' (B.init, s0) :=
            hsim.2 B.init s0 ((mem_relInsert_iff R0 (B.init, s0) (B.init, s0)).mpr (Or.inl rfl))
          exact And.intro (And.intro (Exists.intro s0 (And.intro hs0_init hpair)) hsim.1) hsub0

/-- Covering property of `allExpansionCands`: every `R* in RE(B, M)` containing `R0` is
minorized by a member of `allExpansionCands`. -/
theorem allExpansionCands_covers {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 Rstar : StateRel B.numStates M.numStates)
    (hexp : IsExpansionRel B M Rstar) (hsub : RelSubset R0 Rstar) :
    Exists fun R' : StateRel B.numStates M.numStates =>
      Membership.mem (allExpansionCands B M R0) R' /\ RelSubset R' Rstar := by
  have hcover_seed : Exists fun seed : StateRel B.numStates M.numStates =>
      Membership.mem (if hasInitPairB B M R0 then [R0]
        else M.initList.map (fun s0 => relInsert R0 (B.init, s0))) seed /\
      RelSubset seed Rstar := by
    cases hinit : hasInitPairB B M R0 with
    | true => simp only [ite_true]; exact Exists.intro R0 (And.intro List.mem_cons_self hsub)
    | false =>
        simp only [Bool.false_eq_true, ite_false, List.mem_map]
        cases hexp.1 with | intro s0 hs0 =>
          refine Exists.intro (relInsert R0 (B.init, s0))
            (And.intro (Exists.intro s0 (And.intro ((M.mem_initList_iff s0).mpr hs0.1) rfl)) ?_)
          intro q s hm
          cases (mem_relInsert_iff R0 (B.init, s0) (q, s)).mp hm with
          | inl heq => cases heq; exact hs0.2
          | inr hold => exact hsub q s hold
  cases hcover_seed with | intro seed hseed =>
    have hfuel : B.numStates * M.numStates - relCard B.numStates M.numStates seed <
        B.numStates * M.numStates + 1 :=
      Nat.lt_succ_of_le (Nat.sub_le _ _)
    cases expandSimFuel_covers B M (B.numStates * M.numStates + 1) seed Rstar hfuel hexp.2 hseed.2 with
    | intro R' hR' =>
        refine Exists.intro R' (And.intro ?_ hR'.2)
        unfold allExpansionCands
        exact List.mem_flatMap.mpr (Exists.intro seed (And.intro hseed.1 hR'.1))

/-- Deduplicate a list of `StateRel`s preserving equality classes. -/
def dedupRels {nA nM : Nat} : List (StateRel nA nM) -> List (StateRel nA nM)
  | [] => []
  | r :: rs =>
      let rest := dedupRels rs
      if rest.any (fun r' => decide (r' = r)) then rest else r :: rest

/-- Membership iff for `dedupRels`. -/
theorem mem_dedupRels_iff {nA nM : Nat} (rs : List (StateRel nA nM)) (r : StateRel nA nM) :
    Membership.mem (dedupRels rs) r <-> Membership.mem rs r := by
  induction rs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
      simp only [dedupRels]
      cases hany : (dedupRels xs).any (fun r' => decide (r' = x)) with
      | false =>
          simp only [Bool.false_eq_true, ite_false, List.mem_cons]
          exact Iff.intro (fun h => h.imp id ih.mp) (fun h => h.imp id ih.mpr)
      | true =>
          simp only [ite_true]
          cases (list_any_eq_true_iff _ _).mp hany with | intro y hy =>
            have hxy : y = x := of_decide_eq_true hy.2
            have hmx : Membership.mem (dedupRels xs) x := by rw [<- hxy]; exact hy.1
            exact Iff.intro (fun h => List.mem_cons_of_mem x (ih.mp h)) (fun h => by
              cases List.mem_cons.mp h with
              | inl hrx => rw [hrx]; exact hmx
              | inr hrxs => exact ih.mpr hrxs)

/-- Every non-empty element of a finite list of `StateRel`s dominates some minimal member in the list. -/
theorem exists_minimal_below_in_list {nA nM : Nat} (xs : List (StateRel nA nM))
    {x : StateRel nA nM} (hx : Membership.mem xs x) :
    Exists fun m : StateRel nA nM =>
      Membership.mem xs m /\ RelSubset m x /\ xs.any (fun y => relStrictSubB y m) = false := by
  have hbound : forall (n : Nat) (z : StateRel nA nM),
      relCard nA nM z <= n -> Membership.mem xs z ->
      Exists fun m : StateRel nA nM =>
        Membership.mem xs m /\ RelSubset m z /\ xs.any (fun y => relStrictSubB y m) = false := by
    intro n
    induction n with
    | zero =>
        intro z hz0 hzx
        cases hany : xs.any (fun y => relStrictSubB y z) with
        | false => exact Exists.intro z (And.intro hzx (And.intro (fun _ _ h => h) hany))
        | true =>
            cases (list_any_eq_true_iff _ _).mp hany with | intro y hy =>
              have hlt := relCard_lt_of_strictSub ((relStrictSubB_eq_true_iff y z).mp hy.2)
              exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hz0))
    | succ k ih =>
        intro z hzk hzx
        cases hany : xs.any (fun y => relStrictSubB y z) with
        | false => exact Exists.intro z (And.intro hzx (And.intro (fun _ _ h => h) hany))
        | true =>
            cases (list_any_eq_true_iff _ _).mp hany with | intro y hy =>
              have hss := (relStrictSubB_eq_true_iff y z).mp hy.2
              have hlt := Nat.lt_of_lt_of_le (relCard_lt_of_strictSub hss) hzk
              cases ih y (Nat.le_of_lt_succ hlt) hy.1 with | intro m hm =>
                exact Exists.intro m (And.intro hm.1 (And.intro (relSubset_trans hm.2.1 hss.1) hm.2.2))
  exact hbound (nA * nM) x (relCard_le_prod nA nM x) hx

/-- Computable set of minimal expansion relations containing `R0` (`Alg. 1`, lines 24-25). -/
def minExpansions {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 : StateRel B.numStates M.numStates) : List (StateRel B.numStates M.numStates) :=
  let cands := allExpansionCands B M R0
  dedupRels (cands.filter (fun r => !(cands.any (fun r' => relStrictSubB r' r))))

/-- Soundness of `minExpansions`: every output relation is in `RE(B, M)` and contains `R0`. -/
theorem minExpansions_sound {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 R : StateRel B.numStates M.numStates)
    (hm : Membership.mem (minExpansions B M R0) R) :
    IsExpansionRel B M R /\ RelSubset R0 R := by
  unfold minExpansions at hm
  rw [mem_dedupRels_iff, List.mem_filter] at hm
  exact allExpansionCands_sound B M R0 R hm.1

/-- True minimality of `minExpansions`: no strict subset of a returned `R` is in `RE(B, M)` above `R0`. -/
theorem minExpansions_is_minimal {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 R Rstar : StateRel B.numStates M.numStates)
    (hm : Membership.mem (minExpansions B M R0) R)
    (hexp : IsExpansionRel B M Rstar) (h0 : RelSubset R0 Rstar) (hsub : RelSubset Rstar R) :
    RelSubset R Rstar := by
  unfold minExpansions at hm
  rw [mem_dedupRels_iff, List.mem_filter, Bool.not_eq_true'] at hm
  cases allExpansionCands_covers B M R0 Rstar hexp h0 with | intro Rc hRc =>
    cases hdec : relSubsetB R Rc with
    | true => exact relSubset_trans ((relSubsetB_eq_true_iff R Rc).mp hdec) hRc.2
    | false =>
        exfalso
        have hstrict : RelStrictSub Rc R := And.intro (relSubset_trans hRc.2 hsub) (fun hback => by
          have ht := (relSubsetB_eq_true_iff R Rc).mpr hback
          rw [ht] at hdec; cases hdec)
        have htrue : (allExpansionCands B M R0).any (fun r' => relStrictSubB r' R) = true :=
          (list_any_eq_true_iff _ _).mpr (Exists.intro Rc
            (And.intro hRc.1 ((relStrictSubB_eq_true_iff Rc R).mpr hstrict)))
        rw [htrue] at hm; cases hm.2

/-- Covering completeness of `minExpansions`: every `R* in RE(B, M)` above `R0` contains some
returned minimal expansion relation. -/
theorem minExpansions_complete {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 Rstar : StateRel B.numStates M.numStates)
    (hexp : IsExpansionRel B M Rstar) (h0 : RelSubset R0 Rstar) :
    Exists fun R : StateRel B.numStates M.numStates =>
      Membership.mem (minExpansions B M R0) R /\ RelSubset R Rstar := by
  cases allExpansionCands_covers B M R0 Rstar hexp h0 with | intro Rc hRc =>
    cases exists_minimal_below_in_list (allExpansionCands B M R0) hRc.1 with | intro Rmin hmin =>
      refine Exists.intro Rmin (And.intro ?_ (relSubset_trans hmin.2.1 hRc.2))
      unfold minExpansions
      rw [mem_dedupRels_iff, List.mem_filter, Bool.not_eq_true']
      exact And.intro hmin.1 hmin.2.2

/-- Minimal-element completeness: any minimal element of `{R* in RE(B, M) | R0 <= R*}` is
set-equivalent to an entry in `minExpansions B M R0`. -/
theorem minExpansions_covers_minimal {numAct : Nat} (B : FinLTS numAct) (M : HMTS numAct)
    (R0 Rstar : StateRel B.numStates M.numStates)
    (hexp : IsExpansionRel B M Rstar) (h0 : RelSubset R0 Rstar)
    (hmin : forall R' : StateRel B.numStates M.numStates,
      IsExpansionRel B M R' -> RelSubset R0 R' -> RelSubset R' Rstar -> RelSubset Rstar R') :
    Exists fun R : StateRel B.numStates M.numStates =>
      Membership.mem (minExpansions B M R0) R /\ RelEquiv R Rstar := by
  cases minExpansions_complete B M R0 Rstar hexp h0 with | intro R hR =>
    have hs := minExpansions_sound B M R0 R hR.1
    exact Exists.intro R (And.intro hR.1 (And.intro hR.2 (hmin R hs.1 hs.2 hR.2)))

/-! ## Section 4: Concrete `hMTS` Specifications (`Fig. 3`, Modified `M_3'`) -/

/-- Action index `a = 0` over a 3-letter alphabet `{a, b, c}`. -/
def act3A : Fin 3 := Fin.mk 0 (by decide)

/-- Action index `b = 1` over a 3-letter alphabet `{a, b, c}`. -/
def act3B : Fin 3 := Fin.mk 1 (by decide)

/-- Action index `c = 2` over a 3-letter alphabet `{a, b, c}`. -/
def act3C : Fin 3 := Fin.mk 2 (by decide)

/-- Action index `a = 0` over a 2-letter alphabet `{a, b}`. -/
def act2A : Fin 2 := Fin.mk 0 (by decide)

/-- Action index `b = 1` over a 2-letter alphabet `{a, b}`. -/
def act2B : Fin 2 := Fin.mk 1 (by decide)

/-- Deterministic standard MTS `M_1` from Figure 3 (`6` states `s_0..s_5`, actions `{a, b, c}`). -/
def specM1 : HMTS 3 where
  numStates := 6
  init := fun s => decide (s.val = 0)
  may := fun s a s' =>
    (decide (s.val = 0) && decide (a.val = 0) && decide (s'.val = 1)) ||
    (decide (s.val = 0) && decide (a.val = 1) && decide (s'.val = 4)) ||
    (decide (s.val = 1) && decide (a.val = 1) && decide (s'.val = 2)) ||
    (decide (s.val = 2) && decide (a.val = 2) && decide (s'.val = 3)) ||
    (decide (s.val = 4) && decide (a.val = 0) && decide (s'.val = 5)) ||
    (decide (s.val = 5) && decide (a.val = 2) && decide (s'.val = 0)) ||
    (decide (s.val = 3) && decide (s'.val = 3))
  mustEdges := fun s =>
    if s.val = 0 then [[(act3A, Fin.mk 1 (by decide))], [(act3B, Fin.mk 4 (by decide))]]
    else if s.val = 1 then [[(act3B, Fin.mk 2 (by decide))]]
    else if s.val = 2 then [[(act3C, Fin.mk 3 (by decide))]]
    else if s.val = 4 then [[(act3A, Fin.mk 5 (by decide))]]
    else []

/-- Well-formedness and standard MTS certificates for `specM1`. -/
theorem specM1_props : specM1.Valid /\ specM1.IsStandardMTS /\ specM1.IsDeterministic := by
  decide

/-- Deterministic hyper-MTS `M_2` from Figure 3 (`3` states `s_0..s_2`, actions `{a, b}`). -/
def specM2 : HMTS 2 where
  numStates := 3
  init := fun s => decide (s.val = 0)
  may := fun s _ s' =>
    (decide (s.val = 0) && decide (s'.val = 1)) ||
    (decide (s.val = 1) && decide (s'.val = 2))
  mustEdges := fun s =>
    if s.val = 0 then [[(act2A, Fin.mk 1 (by decide)), (act2B, Fin.mk 1 (by decide))]]
    else if s.val = 1 then [[(act2A, Fin.mk 2 (by decide)), (act2B, Fin.mk 2 (by decide))]]
    else []

/-- Well-formedness of `specM2` and failure to be a standard (non-hyper) MTS. -/
theorem specM2_props : specM2.Valid /\ Not specM2.IsStandardMTS := by
  decide

/-- Non-deterministic hMTS `M_3` from Figure 3 (`7` states `s_0..s_6`, actions `{a, b}`),
which has no Petri net realisation. -/
def specM3 : HMTS 2 where
  numStates := 7
  init := fun s => decide (s.val = 0)
  may := fun s a s' =>
    (decide (s.val = 0) && decide (a.val = 0) && decide (s'.val = 3)) ||
    (decide (s.val = 0) && decide (a.val = 0) && decide (s'.val = 1)) ||
    (decide (s.val = 0) && decide (a.val = 1) && decide (s'.val = 5)) ||
    (decide (s.val = 1) && decide (a.val = 0) && decide (s'.val = 4)) ||
    (decide (s.val = 1) && decide (a.val = 0) && decide (s'.val = 2)) ||
    (decide (s.val = 1) && decide (a.val = 1) && decide (s'.val = 6))
  mustEdges := fun s =>
    if s.val = 0 then
      [[(act2A, Fin.mk 3 (by decide))], [(act2A, Fin.mk 1 (by decide))], [(act2B, Fin.mk 5 (by decide))]]
    else if s.val = 1 then
      [[(act2A, Fin.mk 4 (by decide)), (act2A, Fin.mk 2 (by decide)), (act2B, Fin.mk 6 (by decide))]]
    else []

/-- Well-formedness and non-determinism certificates for `specM3`. -/
theorem specM3_props : specM3.Valid /\ Not specM3.IsDeterministic /\ Not specM3.IsStandardMTS := by
  decide

/-- Modified hMTS `M_3'` (`Section 3`, p. 6:8) obtained from `specM3` by omitting `(s_0, {(a, s_3)})`,
making Petri net realisations possible. -/
def specM3Prime : HMTS 2 where
  numStates := 7
  init := fun s => decide (s.val = 0)
  may := fun s a s' =>
    (decide (s.val = 0) && decide (a.val = 0) && decide (s'.val = 1)) ||
    (decide (s.val = 0) && decide (a.val = 1) && decide (s'.val = 5)) ||
    (decide (s.val = 1) && decide (a.val = 0) && decide (s'.val = 4)) ||
    (decide (s.val = 1) && decide (a.val = 0) && decide (s'.val = 2)) ||
    (decide (s.val = 1) && decide (a.val = 1) && decide (s'.val = 6))
  mustEdges := fun s =>
    if s.val = 0 then
      [[(act2A, Fin.mk 1 (by decide))], [(act2B, Fin.mk 5 (by decide))]]
    else if s.val = 1 then
      [[(act2A, Fin.mk 4 (by decide)), (act2A, Fin.mk 2 (by decide)), (act2B, Fin.mk 6 (by decide))]]
    else []

/-- Well-formedness certificate for `specM3Prime`. -/
theorem specM3Prime_props : specM3Prime.Valid := by
  decide

end PNP.SchlachterW17
