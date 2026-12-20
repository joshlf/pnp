/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15LinearShallowComplexity

/-!
# Non-`n`-Alternating Saturation Core & `Q''` State Hierarchy (Clemente et al. 2015, Appendix B)

Self-contained zero-Mathlib core for non-`n`-alternating tree automata, `Q'_+`/`Q'_-`
partition preservation under saturation, and the tightened `Q''` state hierarchy from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix B.

## Contents

1. **Non-`n`-Alternating Tree Automata, Flat Systems, and `Q'_+`/`Q'_-` Partition:**
   - Flatness predicate `IsFlat`, non-`n`-alternating structure `NonNAltBase`, stratified
     partition `rawIsPlus` / `satIsPlus`, and run-tree `Q'_+` leaf counting (`<= 1`).
2. **Preservation of Non-`n`-Alternation Through `satAutB`:**
   - Inductive proof (`nonNAlt_satAutB_preserved`) that every non-pattern transition of
     `satAutB` preserves `Q'_-` closure and single-branch `Q'_+` branching.
3. **Tightened `Q''` Hierarchy Primitives (`q2NMinus1Vecs`, `q2CanonUniv`):**
   - Exact polynomial level-`(n - 1)` candidate vector family `q2NMinus1Vecs` of size
     `<= 1 + 2 * (m - 1) * |Q''_n|`, canonical-order-aligned `q2CanonPrefix` / `q2CanonUniv`,
     and exact classification of order-`n` canonical state sets.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Non-`n`-Alternating Automata, Flat Systems, and `Q'_+`/`Q'_-` Partition -/

/-- A system `sys` is flat when every rule left-hand side has only variable arguments. -/
def IsFlat {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl -> rl.lhs.isFlat = true

/-- Non-`n`-alternating alternating tree automaton (glued `p^n` form where `univOrd n` plays the
    role of the unique order-`n` state in `Q_-`, so all states in `Q_-` of `A` have order `< n`). -/
structure NonNAltBase {Sigma Q : Type} [FinAlpha Q] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (n : Nat) (isPlus : Q -> Bool) : Prop where
  -- Every state in `Q_-` of `A` has order strictly below `n`.
  minus_ord_lt : forall q : Q, isPlus q = false -> A.stateOrd q < n
  -- Transitions leaving `Q_-` only mention states in `Q_-`.
  minus_closed : forall tr : ATATrans Sigma Q, Membership.mem A.trans tr ->
    isPlus tr.state = false ->
    forall cs : List Q, Membership.mem tr.children cs ->
      forall q : Q, Membership.mem cs q -> isPlus q = false
  -- Transitions leaving `Q_+` contain at most one distinct `Q_+` state across all children.
  plus_at_most_one : forall tr : ATATrans Sigma Q, Membership.mem A.trans tr ->
    isPlus tr.state = true ->
    (tr.children.map (fun cs => ((canonSet cs).filter isPlus).length)).sum <= 1

-- Mutually recursive `Q'_+` / `Q'_-` partition predicate on `RawSatState`.
mutual
  /-- Stratified `Q'_+` membership predicate (`true` = `Q'_+`, `false` = `Q'_-`) following
      Appendix B: original states inherit `isPlus`, `univOrd`/`pat` lie in `Q'_-`, and a
      `deep` state lies in `Q'_+` iff all outer argument state sets lie inside `Q'_-`. -/
  def rawIsPlus {Sigma P Q : Type} (isPlus : Q -> Bool) : RawSatState Sigma P Q -> Bool
    | .orig q => isPlus q
    | .univOrd _ => false
    | .pat _ => false
    | .deep _ outerArgs => rawAllMinusListList isPlus outerArgs

  /-- Check that every raw state in a list belongs to `Q'_-`. -/
  def rawAllMinusList {Sigma P Q : Type} (isPlus : Q -> Bool) : List (RawSatState Sigma P Q) -> Bool
    | [] => true
    | s :: ss => !(rawIsPlus isPlus s) && rawAllMinusList isPlus ss

  /-- Check that every state in every outer argument set belongs to `Q'_-`. -/
  def rawAllMinusListList {Sigma P Q : Type} (isPlus : Q -> Bool) :
      List (List (RawSatState Sigma P Q)) -> Bool
    | [] => true
    | ps :: pss => rawAllMinusList isPlus ps && rawAllMinusListList isPlus pss
end

/-- Exact characterization of `rawAllMinusList isPlus ps = true`. -/
theorem rawAllMinusList_eq_true_iff {Sigma P Q : Type} (isPlus : Q -> Bool) :
    forall ps : List (RawSatState Sigma P Q),
      rawAllMinusList isPlus ps = true <->
      forall s : RawSatState Sigma P Q, Membership.mem ps s -> rawIsPlus isPlus s = false
  | [] => Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => rfl)
  | s :: ss => by
      simp only [rawAllMinusList, Bool.and_eq_true, Bool.not_eq_true']
      rw [rawAllMinusList_eq_true_iff isPlus ss]
      constructor
      . intro h u hu
        cases List.mem_cons.mp hu with
        | inl heq => subst heq; exact h.1
        | inr htl => exact h.2 u htl
      . intro hall
        exact And.intro (hall s (List.mem_cons_self ..)) (fun u hu => hall u (List.mem_cons_of_mem s hu))

/-- Exact characterization of `rawAllMinusListList isPlus pss = true`. -/
theorem rawAllMinusListList_eq_true_iff {Sigma P Q : Type} (isPlus : Q -> Bool) :
    forall pss : List (List (RawSatState Sigma P Q)),
      rawAllMinusListList isPlus pss = true <->
      forall ps, Membership.mem pss ps -> forall s, Membership.mem ps s -> rawIsPlus isPlus s = false
  | [] => Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => rfl)
  | ps :: pss => by
      simp only [rawAllMinusListList, Bool.and_eq_true]
      rw [rawAllMinusList_eq_true_iff isPlus ps, rawAllMinusListList_eq_true_iff isPlus pss]
      constructor
      . intro h q hq
        cases List.mem_cons.mp hq with
        | inl heq => subst heq; exact h.1
        | inr htl => exact h.2 q htl
      . intro hall
        exact And.intro (hall ps (List.mem_cons_self ..)) (fun q hq => hall q (List.mem_cons_of_mem ps hq))

/-- Lift `rawIsPlus` to `SatState sys A`. -/
def satIsPlus {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q}
    (isPlus : Q -> Bool) (s : SatState sys A) : Bool :=
  rawIsPlus isPlus s.1

/-- Boolean test identifying non-pattern raw states (all states reachable in a flat system). -/
def isNonPatHead {Sigma P Q : Type} : RawSatState Sigma P Q -> Bool
  | .pat _ => false
  | _ => true

/-- Non-`n`-alternating transition invariant on an automaton over `SatState sys A`
    (scoped to non-pattern transitions, since flat rules never invoke pattern states). -/
def NonNAltSatTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool)
    (cur : AltTreeAutomaton sys.sym (SatState sys A)) : Prop :=
  forall tr : ATATrans Sigma (SatState sys A), Membership.mem cur.trans tr ->
    isNonPatHead tr.state.1 = true ->
    (forall cs, Membership.mem tr.children cs -> forall s, Membership.mem cs s -> isNonPatHead s.1 = true) /\
    (satIsPlus isPlus tr.state = false ->
      forall cs, Membership.mem tr.children cs -> forall s, Membership.mem cs s -> satIsPlus isPlus s = false) /\
    (satIsPlus isPlus tr.state = true ->
      (tr.children.map (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum <= 1)

/-- Filtering a `canonSet` never increases the filtered count relative to the input list. -/
theorem filter_canonSet_length_le {alpha : Type} [FinAlpha alpha] [DecidableEq alpha]
    (p : alpha -> Bool) (xs : List alpha) :
    ((canonSet xs).filter p).length <= (xs.filter p).length := by
  have hnd : ((canonSet xs).filter p).Nodup := nodup_filter_list (nodup_canonSet xs)
  have hsub : SetSub ((canonSet xs).filter p) (xs.filter p) := by
    intro a ha
    rw [List.mem_filter] at ha; rw [List.mem_filter]
    exact And.intro ((mem_canonSet_iff xs a).mp ha.1) ha.2
  exact (nodup_sub_length_le _ _ hnd hsub).1

/-- Filtering a list by `p` has length `0` iff every member satisfies `p a = false`. -/
theorem filter_length_eq_zero_iff {alpha : Type} (p : alpha -> Bool) :
    forall xs : List alpha, (xs.filter p).length = 0 <-> forall a, Membership.mem xs a -> p a = false
  | [] => Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => rfl)
  | x :: xs => by
      cases hp : p x with
      | true =>
          rw [List.filter_cons_of_pos hp, List.length_cons]
          exact Iff.intro (fun h => by cases h)
            (fun hall => by have hf := hall x (List.mem_cons_self ..); rw [hp] at hf; cases hf)
      | false =>
          rw [List.filter_cons_of_neg (by simp [hp])]
          have ih := filter_length_eq_zero_iff p xs
          exact Iff.intro
            (fun h a ha => by
              cases List.mem_cons.mp ha with
              | inl heq => subst heq; exact hp
              | inr htl => exact ih.mp h a htl)
            (fun hall => ih.mpr (fun a ha => hall a (List.mem_cons_of_mem x ha)))

/-- Sum of a list of natural numbers is `0` iff every member is `0`. -/
theorem sum_eq_zero_iff : forall xs : List Nat, xs.sum = 0 <-> forall n, Membership.mem xs n -> n = 0
  | [] => Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => rfl)
  | x :: xs => by
      simp only [List.sum_cons, Nat.add_eq_zero_iff]
      have ih := sum_eq_zero_iff xs
      constructor
      . intro h n hn
        cases List.mem_cons.mp hn with
        | inl heq => subst heq; exact h.1
        | inr htl => exact ih.mp h.2 n htl
      . intro hall
        exact And.intro (hall x (List.mem_cons_self ..)) (ih.mpr (fun n hn => hall n (List.mem_cons_of_mem x hn)))

/-- Helper: total `Q'_+` count across child roots computed from a state list `S` in `SetStep`. -/
private theorem nonNAlt_step_childRoots_plus_bound {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool)
    {cur : AltTreeAutomaton sys.sym (SatState sys A)} (hcur : NonNAltSatTrans isPlus cur)
    {S : List (SatState sys A)} (hSnp : forall s, Membership.mem S s -> isNonPatHead s.1 = true)
    {a : Sigma} {chosen : List (ATATrans Sigma (SatState sys A))}
    (hrel : ListRel (fun p tr => Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) S chosen) :
    let childRoots := (List.range (sys.sym.rank a)).map (fun j =>
      canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
    (forall cs, Membership.mem childRoots cs -> forall s, Membership.mem cs s -> isNonPatHead s.1 = true) /\
    ((S.filter (satIsPlus isPlus)).length = 0 ->
      (childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum = 0) /\
    ((S.filter (satIsPlus isPlus)).length <= 1 ->
      (childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum <= 1) := by
  intro childRoots
  have htrInfo : forall tr, Membership.mem chosen tr ->
      Membership.mem cur.trans tr /\ isNonPatHead tr.state.1 = true /\ tr.sym = a := by
    intro tr htr
    match listRel_mem_right hrel htr with
    | Exists.intro s (And.intro hs hpr) =>
        exact And.intro hpr.1 (And.intro (by rw [hpr.2.1]; exact hSnp s hs) hpr.2.2)
  have hnp : forall cs, Membership.mem childRoots cs -> forall s, Membership.mem cs s -> isNonPatHead s.1 = true := by
    intro cs hcs s hs
    match List.mem_map.mp hcs with
    | Exists.intro j (And.intro _ heq) =>
        rw [<- heq, mem_canonSet_iff, List.mem_flatMap] at hs
        match hs with
        | Exists.intro tr (And.intro htrCh hsTr) =>
            rw [List.getD_eq_getElem?_getD] at hsTr
            cases hg : tr.children[j]? with
            | none => rw [hg] at hsTr; cases hsTr
            | some ds =>
                rw [hg] at hsTr
                have hi := htrInfo tr htrCh
                exact (hcur tr hi.1 hi.2.1).1 ds (List.mem_of_getElem? hg) s hsTr
  have hplusTrs : (chosen.filter (fun tr => satIsPlus isPlus tr.state)).length =
      (S.filter (satIsPlus isPlus)).length := by
    have hgen : forall (ss : List (SatState sys A)) (trs : List (ATATrans Sigma (SatState sys A))),
        ListRel (fun s tr => Membership.mem cur.trans tr /\ tr.state = s /\ tr.sym = a) ss trs ->
        (trs.filter (fun tr => satIsPlus isPlus tr.state)).length =
          (ss.filter (satIsPlus isPlus)).length := by
      intro ss trs h; induction h with
      | nil => rfl
      | @cons s tr ss' trs' hst _ ih =>
          dsimp only [List.filter]; rw [hst.2.1]
          cases satIsPlus isPlus s with
          | true => dsimp only; rw [List.length_cons, List.length_cons, ih]
          | false => exact ih
    exact hgen S chosen hrel
  have hzero : (S.filter (satIsPlus isPlus)).length = 0 ->
      (childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum = 0 := by
    intro hz
    have hAllF := (filter_length_eq_zero_iff (satIsPlus isPlus) S).mp hz
    refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
    match List.mem_map.mp hn with
    | Exists.intro cs (And.intro hcs heq) =>
        rw [<- heq]
        refine (filter_length_eq_zero_iff (satIsPlus isPlus) cs).mpr (fun s hs => ?_)
        match List.mem_map.mp hcs with
        | Exists.intro j (And.intro _ hcsEq) =>
            rw [<- hcsEq, mem_canonSet_iff, List.mem_flatMap] at hs
            match hs with
            | Exists.intro tr (And.intro htrCh hsTr) =>
                rw [List.getD_eq_getElem?_getD] at hsTr
                cases hg : tr.children[j]? with
                | none => rw [hg] at hsTr; cases hsTr
                | some ds =>
                    rw [hg] at hsTr
                    match listRel_mem_right hrel htrCh with
                    | Exists.intro p (And.intro hp hpr) =>
                        have hpf : satIsPlus isPlus tr.state = false := by rw [hpr.2.1]; exact hAllF p hp
                        exact (hcur tr hpr.1 (by rw [hpr.2.1]; exact hSnp p hp)).2.1 hpf ds
                          (List.mem_of_getElem? hg) s hsTr
  have hone : (S.filter (satIsPlus isPlus)).length <= 1 ->
      (childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum <= 1 := by
    intro hle1
    rw [<- hplusTrs] at hle1
    cases hfl : chosen.filter (fun tr => satIsPlus isPlus tr.state) with
    | nil =>
        have hz : (S.filter (satIsPlus isPlus)).length = 0 := by rw [<- hplusTrs, hfl]; rfl
        rw [hzero hz]; exact Nat.zero_le 1
    | cons trStar rest =>
        cases rest with
        | cons _ _ => rw [hfl] at hle1; cases hle1 with | step h => cases h
        | nil =>
            have htrStarMem : Membership.mem chosen trStar /\ satIsPlus isPlus trStar.state = true := by
              have hm : Membership.mem (chosen.filter (fun tr => satIsPlus isPlus tr.state)) trStar := by
                rw [hfl]; exact List.mem_cons_self ..
              exact List.mem_filter.mp hm
            have htrStarInfo := htrInfo trStar htrStarMem.1
            have hOtherMinus : forall tr, Membership.mem chosen tr -> satIsPlus isPlus tr.state = true ->
                tr = trStar := by
              intro tr htr hpl
              have hm : Membership.mem (chosen.filter (fun tr => satIsPlus isPlus tr.state)) tr :=
                List.mem_filter.mpr (And.intro htr hpl)
              rw [hfl] at hm; exact List.mem_singleton.mp hm
            have hpoint : forall j : Nat, j < sys.sym.rank a ->
                ((canonSet (chosen.flatMap (fun tr => tr.children.getD j []))).filter (satIsPlus isPlus)).length <=
                ((canonSet (trStar.children.getD j [])).filter (satIsPlus isPlus)).length := by
              intro j _
              refine (nodup_sub_length_le _ _ (nodup_filter_list (nodup_canonSet _)) ?_).1
              intro s hs
              rw [List.mem_filter, mem_canonSet_iff, List.mem_flatMap] at hs
              rw [List.mem_filter, mem_canonSet_iff]
              refine And.intro ?_ hs.2
              match hs.1 with
              | Exists.intro tr (And.intro htrCh hsTr) =>
                  cases hpl : satIsPlus isPlus tr.state with
                  | true => rw [hOtherMinus tr htrCh hpl] at hsTr; exact hsTr
                  | false =>
                      rw [List.getD_eq_getElem?_getD] at hsTr
                      cases hg : tr.children[j]? with
                      | none => rw [hg] at hsTr; cases hsTr
                      | some ds =>
                          rw [hg] at hsTr
                          have hi := htrInfo tr htrCh
                          have hf := (hcur tr hi.1 hi.2.1).2.1 hpl ds (List.mem_of_getElem? hg) s hsTr
                          rw [hf] at hs; cases hs.2
            have hsumLe : (childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum <=
                (trStar.children.map (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum := by
              have har : trStar.children.length = sys.sym.rank a := by
                rw [<- htrStarInfo.2.2]; exact cur.trans_arity trStar htrStarInfo.1
              have hgen : forall (k : Nat) (xs : List (List (SatState sys A))),
                  (forall i : Nat, i < xs.length ->
                    ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + i) []))).filter
                      (satIsPlus isPlus)).length <=
                    ((canonSet (xs.getD i [])).filter (satIsPlus isPlus)).length) ->
                  ((List.range xs.length).map (fun i =>
                    ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + i) []))).filter
                      (satIsPlus isPlus)).length)).sum <=
                  (xs.map (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum := by
                intro k xs; induction xs generalizing k with
                | nil => intro _; exact Nat.le_refl 0
                | cons x xs' ihx =>
                    intro hpt
                    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
                      List.map_cons, List.sum_cons]
                    have h0 := hpt 0 (Nat.zero_lt_succ xs'.length)
                    simp only [Nat.add_zero, List.getD_cons_zero] at h0
                    have hrest := ihx (k + 1) (fun i hi => by
                      have hp := hpt (i + 1) (Nat.succ_lt_succ hi)
                      simp only [List.getD_cons_succ] at hp
                      have hidx : k + (i + 1) = k + 1 + i := by
                        rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]
                      rw [<- hidx]; exact hp)
                    have hmapShift : ((List.range xs'.length).map Nat.succ).map
                        (fun i => ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + i) []))).filter
                          (satIsPlus isPlus)).length) =
                        (List.range xs'.length).map (fun i =>
                          ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + 1 + i) []))).filter
                            (satIsPlus isPlus)).length) := by
                      have hcomp : forall ns : List Nat,
                          (ns.map Nat.succ).map (fun i =>
                            ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + i) []))).filter
                              (satIsPlus isPlus)).length) =
                          ns.map (fun i =>
                            ((canonSet (chosen.flatMap (fun tr => tr.children.getD (k + 1 + i) []))).filter
                              (satIsPlus isPlus)).length) := by
                        intro ns; induction ns with
                        | nil => rfl
                        | cons n ns' ihn =>
                            simp only [List.map_cons]
                            have hidx : k + (n + 1) = k + 1 + n := by
                              rw [Nat.add_assoc, Nat.add_comm 1 n, <- Nat.add_assoc]
                            rw [hidx, ihn]
                      exact hcomp _
                    rw [hmapShift]; exact Nat.add_le_add h0 hrest
              have hchMap : childRoots.map (fun cs => (cs.filter (satIsPlus isPlus)).length) =
                  (List.range trStar.children.length).map (fun i =>
                    ((canonSet (chosen.flatMap (fun tr => tr.children.getD (0 + i) []))).filter
                      (satIsPlus isPlus)).length) := by
                dsimp only [childRoots]; rw [har]
                have hcomp : forall ns : List Nat,
                    (ns.map (fun j => canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))).map
                      (fun cs => (cs.filter (satIsPlus isPlus)).length) =
                    ns.map (fun i => ((canonSet (chosen.flatMap (fun tr => tr.children.getD (0 + i) []))).filter
                      (satIsPlus isPlus)).length) := by
                  intro ns; induction ns with
                  | nil => rfl
                  | cons n ns' ihn => simp only [List.map_cons, Nat.zero_add, ihn]
                exact hcomp _
              rw [hchMap]
              exact hgen 0 trStar.children (fun i hi => by
                rw [Nat.zero_add]; exact hpoint i (by rw [<- har]; exact hi))
            exact Nat.le_trans hsumLe ((hcur trStar htrStarInfo.1 htrStarInfo.2.1).2.2 htrStarMem.2)
  exact And.intro hnp (And.intro hzero hone)

/-- Total count of `Q'_+` states across all variable leaves of a run tree `rt` on `r`. -/
def leafPlusCount {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool) :
    Term Sigma OVar -> RunTree (SatState sys A) -> Nat
  | .var _, .leaf S => (S.filter (satIsPlus isPlus)).length
  | .app _ rs, .node _ ts => leafPlusCountList rs ts
  | _, _ => 0
where
  -- Sum of `leafPlusCount` over parallel subterm and child run-tree lists.
  leafPlusCountList : List (Term Sigma OVar) -> List (RunTree (SatState sys A)) -> Nat
    | [], _ => 0
    | _, [] => 0
    | r :: rs, t :: ts => leafPlusCount isPlus r t + leafPlusCountList rs ts

/-- Run-tree `Q'_+` invariant: in a `NonNAltSatTrans` automaton, every enumerated run tree from
    a non-pattern root with `<= 1` state in `Q'_+` has `leafPlusCount <= 1` (`0` if root has `0`),
    and only collects non-pattern states. -/
theorem nonNAlt_enumRunTrees_leafPlus_bound {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool)
    {cur : AltTreeAutomaton sys.sym (SatState sys A)} (hcur : NonNAltSatTrans isPlus cur) :
    forall (r : Term Sigma OVar) (P0 : List (SatState sys A)) (rt : RunTree (SatState sys A)),
      (forall s, Membership.mem P0 s -> isNonPatHead s.1 = true) ->
      Membership.mem (enumRunTrees cur P0 r) rt ->
      (forall x s, Membership.mem (collectVarStates x r rt) s -> isNonPatHead s.1 = true) /\
      ((P0.filter (satIsPlus isPlus)).length = 0 -> leafPlusCount isPlus r rt = 0) /\
      ((P0.filter (satIsPlus isPlus)).length <= 1 -> leafPlusCount isPlus r rt <= 1) := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro P0 rt hP0np hrt
      dsimp only [enumRunTrees] at hrt; split at hrt
      . rw [List.mem_singleton.mp hrt]
        refine And.intro (fun x s hs => ?_) (And.intro (fun h => h) (fun h => h))
        dsimp only [collectVarStates] at hs
        cases hxy : (y == x) with
        | true => rw [hxy] at hs; simp only [ite_true] at hs; exact hP0np s hs
        | false => rw [hxy] at hs; simp only [Bool.false_eq_true, ite_false] at hs; cases hs
      . cases hrt
  | happ a rs ih =>
      intro P0 rt hP0np hrt
      dsimp only [enumRunTrees] at hrt; split at hrt
      . next hlenB =>
          have hlen : rs.length = sys.sym.rank a := beq_iff_eq.mp hlenB
          match List.mem_flatMap.mp hrt with
          | Exists.intro chosen (And.intro hch hmap) =>
              match List.mem_map.mp hmap with
              | Exists.intro ts (And.intro hts hrtEq) =>
                  subst hrtEq
                  have hrelChosen : ListRel (fun p tr =>
                      Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) P0 chosen := by
                    have hgen : forall (ps : List (SatState sys A)) (chs : List (ATATrans Sigma (SatState sys A))),
                        ListRel Membership.mem
                          (ps.map (fun p => cur.trans.filter (fun tr => (tr.state == p) && (tr.sym == a)))) chs ->
                        ListRel (fun p tr => Membership.mem cur.trans tr /\ tr.state = p /\ tr.sym = a) ps chs := by
                      intro ps; induction ps with
                      | nil => intro chs h; cases chs with | nil => exact ListRel.nil | cons _ _ => cases h
                      | cons p ps ihp =>
                          intro chs h; cases chs with
                          | nil => cases h
                          | cons tr trs =>
                              cases h with
                              | cons h1 h2 =>
                                  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
                                  exact ListRel.cons (And.intro h1.1 h1.2) (ihp trs h2)
                    exact hgen P0 chosen ((mem_listProd_iff _ _).mp hch)
                  have hstep := nonNAlt_step_childRoots_plus_bound isPlus hcur hP0np hrelChosen
                  let childRoots := (List.range rs.length).map (fun j =>
                    canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
                  have hcrEq : childRoots = (List.range (sys.sym.rank a)).map (fun j =>
                      canonSet (chosen.flatMap (fun tr => tr.children.getD j []))) := by
                    dsimp only [childRoots]; rw [hlen]
                  have hrec : forall (csL : List (List (SatState sys A)))
                      (rsL : List (Term Sigma OVar)) (tsL : List (RunTree (SatState sys A))),
                      (forall cs, Membership.mem csL cs -> forall s, Membership.mem cs s -> isNonPatHead s.1 = true) ->
                      (forall u, Membership.mem rsL u -> forall P' rt',
                        (forall s, Membership.mem P' s -> isNonPatHead s.1 = true) ->
                        Membership.mem (enumRunTrees cur P' u) rt' ->
                        (forall x s, Membership.mem (collectVarStates x u rt') s -> isNonPatHead s.1 = true) /\
                        ((P'.filter (satIsPlus isPlus)).length = 0 -> leafPlusCount isPlus u rt' = 0) /\
                        ((P'.filter (satIsPlus isPlus)).length <= 1 -> leafPlusCount isPlus u rt' <= 1)) ->
                      csL.length = rsL.length ->
                      ListRel Membership.mem (enumRunTrees.enumList cur csL rsL) tsL ->
                      (forall x s, Membership.mem (collectVarStates.collectList x rsL tsL) s ->
                        isNonPatHead s.1 = true) /\
                      ((csL.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum = 0 ->
                        leafPlusCount.leafPlusCountList isPlus rsL tsL = 0) /\
                      ((csL.map (fun cs => (cs.filter (satIsPlus isPlus)).length)).sum <= 1 ->
                        leafPlusCount.leafPlusCountList isPlus rsL tsL <= 1) := by
                    intro csL rsL tsL hcsnp ihL hclen hrelL
                    induction csL generalizing rsL tsL with
                    | nil =>
                        cases rsL with
                        | nil =>
                            refine And.intro (fun x s hs => by cases tsL <;> cases hs)
                              (And.intro (fun _ => rfl) (fun _ => Nat.zero_le 1))
                        | cons _ _ => cases hclen
                    | cons c1 cs1 ihc =>
                        cases rsL with
                        | nil => cases hclen
                        | cons r1 rs1 =>
                            cases tsL with
                            | nil => cases hrelL
                            | cons t1 ts1 =>
                                cases hrelL with
                                | cons ht1 hrest =>
                                    have h1 := ihL r1 (List.mem_cons_self ..) c1 t1
                                      (hcsnp c1 (List.mem_cons_self ..)) ht1
                                    have h2 := ihc rs1 ts1
                                      (fun c hc => hcsnp c (List.mem_cons_of_mem c1 hc))
                                      (fun u hu => ihL u (List.mem_cons_of_mem r1 hu))
                                      (Nat.succ.inj hclen) hrest
                                    simp only [List.map_cons, List.sum_cons, leafPlusCount.leafPlusCountList]
                                    refine And.intro (fun x s hs => ?_) (And.intro (fun hz => ?_) (fun hle => ?_))
                                    . dsimp only [collectVarStates.collectList] at hs
                                      cases List.mem_append.mp hs with
                                      | inl ha1 => exact h1.1 x s ha1
                                      | inr ha2 => exact h2.1 x s ha2
                                    . have hsp := Nat.add_eq_zero_iff.mp hz
                                      rw [h1.2.1 hsp.1, h2.2.1 hsp.2]
                                    . cases hc1 : (c1.filter (satIsPlus isPlus)).length with
                                      | zero =>
                                          rw [hc1, Nat.zero_add] at hle
                                          rw [h1.2.1 hc1, Nat.zero_add]; exact h2.2.2 hle
                                      | succ k =>
                                          rw [hc1] at hle
                                          have hk0 : k = 0 := Nat.eq_zero_of_le_zero
                                            (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) hle))
                                          subst hk0
                                          have htail0 :
                                              (cs1.map (fun cs =>
                                                (cs.filter (satIsPlus isPlus)).length)).sum = 0 := by
                                            rw [Nat.add_comm] at hle
                                            exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
                                          rw [h2.2.1 htail0, Nat.add_zero]
                                          exact h1.2.2 (by rw [hc1]; exact Nat.le_refl 1)
                  have hres := hrec childRoots rs ts (by rw [hcrEq]; exact hstep.1) ih
                    (by dsimp only [childRoots]; rw [list_map_length, List.length_range])
                    ((mem_listProd_iff _ _).mp hts)
                  dsimp only [leafPlusCount, collectVarStates]
                  refine And.intro hres.1 (And.intro (fun hz => hres.2.1 (by rw [hcrEq]; exact hstep.2.1 hz))
                    (fun hle => hres.2.2 (by rw [hcrEq]; exact hstep.2.2 hle)))
      . cases hrt

/-- Sum of mapped `f + g` equals sum of mapped `f` plus sum of mapped `g`. -/
private theorem sum_map_add {alpha : Type} (f g : alpha -> Nat) :
    forall xs : List alpha, (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, sum_map_add f g xs]
      rw [Nat.add_assoc (f x), Nat.add_left_comm (g x), <- Nat.add_assoc (f x)]

/-- Across any duplicate-free list of distinct variables `xs`, the sum of `Q'_+` counts collected
    at each variable in `xs` never exceeds `leafPlusCount isPlus r rt`. -/
theorem sum_collect_plus_le_leafPlusCount {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool) :
    forall (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (xs : List OVar),
      xs.Nodup ->
      (xs.map (fun x => ((collectVarStates x r rt).filter (satIsPlus isPlus)).length)).sum <=
        leafPlusCount isPlus r rt := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro rt xs hnd
      cases rt with
      | node S ts =>
          have h0 : (xs.map (fun x => ((collectVarStates x (Term.var y : Term Sigma OVar)
              (RunTree.node S ts)).filter (satIsPlus isPlus)).length)).sum = 0 := by
            refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
            match List.mem_map.mp hn with
            | Exists.intro _ (And.intro _ heq) => rw [<- heq]; rfl
          rw [h0]; exact Nat.zero_le _
      | leaf S =>
          dsimp only [leafPlusCount]
          induction xs with
          | nil => exact Nat.zero_le _
          | cons x xs' ihx =>
              have hcons := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons, collectVarStates]
              cases hxy : (y == x) with
              | true =>
                  have heq : y = x := beq_iff_eq.mp hxy; subst heq
                  simp only [ite_true]
                  have htail0 : (xs'.map (fun z =>
                      ((if (y == z) = true then S else []).filter (satIsPlus isPlus)).length)).sum = 0 := by
                    refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
                    match List.mem_map.mp hn with
                    | Exists.intro z (And.intro hz hneq) =>
                        have hne : (y == z) = false := beq_false_of_ne (fun hyz => hcons.1 (by rw [hyz]; exact hz))
                        rw [<- hneq, hne]; rfl
                  rw [htail0, Nat.add_zero]; exact Nat.le_refl _
              | false =>
                  simp only [Bool.false_eq_true, ite_false, List.filter_nil, List.length_nil, Nat.zero_add]
                  exact ihx hcons.2
  | happ a rs ih =>
      intro rt xs hnd
      cases rt with
      | leaf S =>
          have h0 : (xs.map (fun x => ((collectVarStates x (Term.app a rs) (RunTree.leaf S)).filter
              (satIsPlus isPlus)).length)).sum = 0 := by
            refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
            match List.mem_map.mp hn with
            | Exists.intro _ (And.intro _ heq) => rw [<- heq]; rfl
          rw [h0]; exact Nat.zero_le _
      | node S ts =>
          dsimp only [collectVarStates, leafPlusCount]
          have hgen : forall (rsL : List (Term Sigma OVar)) (tsL : List (RunTree (SatState sys A))),
              (forall u, Membership.mem rsL u -> forall (t' : RunTree (SatState sys A)),
                (xs.map (fun x => ((collectVarStates x u t').filter (satIsPlus isPlus)).length)).sum <=
                  leafPlusCount isPlus u t') ->
              (xs.map (fun x => ((collectVarStates.collectList x rsL tsL).filter (satIsPlus isPlus)).length)).sum <=
                leafPlusCount.leafPlusCountList isPlus rsL tsL := by
            intro rsL tsL ihL
            induction rsL generalizing tsL with
            | nil =>
                have h0 : (xs.map (fun x => ((collectVarStates.collectList x ([] : List (Term Sigma OVar)) tsL).filter
                    (satIsPlus isPlus)).length)).sum = 0 := by
                  refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
                  match List.mem_map.mp hn with
                  | Exists.intro _ (And.intro _ heq) => rw [<- heq]; rfl
                rw [h0]; exact Nat.zero_le _
            | cons r1 rs1 ihr =>
                cases tsL with
                | nil =>
                    have h0 : (xs.map (fun x =>
                        ((collectVarStates.collectList x (r1 :: rs1)
                          ([] : List (RunTree (SatState sys A)))).filter
                          (satIsPlus isPlus)).length)).sum = 0 := by
                      refine (sum_eq_zero_iff _).mpr (fun n hn => ?_)
                      match List.mem_map.mp hn with
                      | Exists.intro _ (And.intro _ heq) => rw [<- heq]; rfl
                    rw [h0]; exact Nat.zero_le _
                | cons t1 ts1 =>
                    have hsplit : xs.map (fun x => ((collectVarStates.collectList x (r1 :: rs1) (t1 :: ts1)).filter
                        (satIsPlus isPlus)).length) =
                        xs.map (fun x => ((collectVarStates x r1 t1).filter (satIsPlus isPlus)).length +
                          ((collectVarStates.collectList x rs1 ts1).filter (satIsPlus isPlus)).length) := by
                      refine List.map_congr_left (fun x _ => ?_)
                      dsimp only [collectVarStates.collectList]
                      rw [List.filter_append, List.length_append]
                    rw [hsplit, sum_map_add]
                    dsimp only [leafPlusCount.leafPlusCountList]
                    exact Nat.add_le_add (ihL r1 (List.mem_cons_self ..) t1)
                      (ihr ts1 (fun u hu => ihL u (List.mem_cons_of_mem r1 hu)))
          exact hgen rs ts (fun u hu t' => ih u hu t' xs hnd)

/-- Bound on `satArgStateSet` `Q'_+` counts across a list of variable terms `us` (`us.all Term.isVar = true`)
    whose variables are duplicate-free. -/
theorem sum_satArg_plus_le_leafPlusCount {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} (isPlus : Q -> Bool)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (us : List (Term Sigma OVar))
    (hvar : us.all Term.isVar = true) (hnd : (us.flatMap Term.varList).Nodup) :
    (us.map (fun u => ((canonSet (satArgStateSet sys A r rt u)).filter (satIsPlus isPlus)).length)).sum <=
      leafPlusCount isPlus r rt := by
  have hpoint : forall x : OVar,
      ((canonSet (satArgStateSet sys A r rt (Term.var x))).filter (satIsPlus isPlus)).length <=
      ((collectVarStates x r rt).filter (satIsPlus isPlus)).length := by
    intro x
    dsimp only [satArgStateSet, satVarStateSet]
    cases he : (canonSet (collectVarStates x r rt)).isEmpty with
    | true =>
        simp only [ite_true]
        split
        . next hx =>
            rw [canonSet_singleton]; exact Nat.zero_le _
        . rw [canonSet_nil]; exact Nat.zero_le _
    | false =>
        simp only [Bool.false_eq_true, ite_false, canonSet_idem]
        exact filter_canonSet_length_le (satIsPlus isPlus) (collectVarStates x r rt)
  have hmapEq : forall ws : List (Term Sigma OVar), ws.all Term.isVar = true ->
      (ws.map (fun u => ((canonSet (satArgStateSet sys A r rt u)).filter (satIsPlus isPlus)).length)).sum <=
      ((ws.flatMap Term.varList).map
        (fun x => ((collectVarStates x r rt).filter (satIsPlus isPlus)).length)).sum := by
    intro ws; induction ws with
    | nil => intro _; exact Nat.le_refl 0
    | cons w ws' ihw =>
        intro hall
        rw [List.all_cons, Bool.and_eq_true] at hall
        cases w with
        | app _ _ => simp [Term.isVar] at hall
        | var x =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, Term.varList_var,
              List.singleton_append]
            exact Nat.add_le_add (hpoint x) (ihw hall.2)
  exact Nat.le_trans (hmapEq us hvar) (sum_collect_plus_le_leafPlusCount isPlus r rt _ hnd)

/-! ## Section 2: Preservation of Non-`n`-Alternation Through `satAutB` -/

/-- Preservation of `NonNAltSatTrans`: for any flat non-deterministic AOTPS `sys` and
    `NonNAltBase A n isPlus` with all control states `embed p` in `Q_+`, every non-pattern
    transition of `satAutB` preserves the `Q'_-` closure and single-branch `Q'_+` invariant. -/
theorem nonNAlt_satAutB_preserved {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (n : Nat) (isPlus : Q -> Bool)
    (hflat : IsFlat sys) (hndSys : IsNonDet sys)
    (hnn : NonNAltBase A n isPlus)
    (hembedPlus : forall p : P, isPlus (embed p) = true) :
    NonNAltSatTrans isPlus (satAutB sys A embed hordMatch) := by
  have hind : forall tr, SatIndTrans sys A embed tr ->
      isNonPatHead tr.state.1 = true ->
      (forall cs, Membership.mem tr.children cs -> forall s, Membership.mem cs s -> isNonPatHead s.1 = true) /\
      (satIsPlus isPlus tr.state = false ->
        forall cs, Membership.mem tr.children cs -> forall s, Membership.mem cs s -> satIsPlus isPlus s = false) /\
      (satIsPlus isPlus tr.state = true ->
        (tr.children.map (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum <= 1) := by
    intro tr htr; induction htr with
    | @base tr0 h0 =>
        intro hnp
        dsimp only [satAut0] at h0; simp only [List.mem_append] at h0
        cases h0 with
        | inl h12 =>
            cases h12 with
            | inl hOrig =>
                match List.mem_map.mp hOrig with
                | Exists.intro trA (And.intro htrA heq) =>
                    subst heq
                    refine And.intro (fun cs hcs s hs => ?_) (And.intro (fun hmf cs hcs s hs => ?_) (fun hpl => ?_))
                    . match List.mem_map.mp hcs with
                      | Exists.intro csA (And.intro _ hcsEq) =>
                          subst hcsEq; match List.mem_map.mp hs with
                          | Exists.intro q (And.intro _ hqEq) => subst hqEq; rfl
                    . match List.mem_map.mp hcs with
                      | Exists.intro csA (And.intro hcsA hcsEq) =>
                          subst hcsEq; match List.mem_map.mp hs with
                          | Exists.intro q (And.intro hq hqEq) =>
                              subst hqEq; exact hnn.minus_closed trA htrA hmf csA hcsA q hq
                    . have hmapLe : ((trA.children.map (List.map (origSat sys A))).map
                          (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum <=
                          (trA.children.map (fun cs => ((canonSet cs).filter isPlus).length)).sum := by
                        have hgen : forall css : List (List Q),
                            ((css.map (List.map (origSat sys A))).map
                              (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum <=
                            (css.map (fun cs => ((canonSet cs).filter isPlus).length)).sum := by
                          intro css; induction css with
                          | nil => exact Nat.le_refl 0
                          | cons c cs' ihc =>
                              simp only [List.map_cons, List.sum_cons]
                              refine Nat.add_le_add ?_ ihc
                              have hnd1 : ((canonSet (c.map (origSat sys A))).filter (satIsPlus isPlus)).Nodup :=
                                nodup_filter_list (nodup_canonSet _)
                              have hsub1 : SetSub ((canonSet (c.map (origSat sys A))).filter (satIsPlus isPlus))
                                  (((canonSet c).filter isPlus).map (origSat sys A)) := by
                                intro s hs
                                rw [List.mem_filter, mem_canonSet_iff, List.mem_map] at hs
                                match hs.1 with
                                | Exists.intro q (And.intro hq hseq) =>
                                    subst hseq
                                    exact List.mem_map.mpr (Exists.intro q (And.intro
                                      (List.mem_filter.mpr (And.intro ((mem_canonSet_iff c q).mpr hq) hs.2)) rfl))
                              have hle := (nodup_sub_length_le _ _ hnd1 hsub1).1
                              rw [list_map_length] at hle; exact hle
                        exact hgen trA.children
                      exact Nat.le_trans hmapLe (hnn.plus_at_most_one trA htrA hpl)
            | inr hUniv =>
                match List.mem_flatMap.mp hUniv with
                | Exists.intro m (And.intro _ hm) =>
                    split at hm
                    . match List.mem_map.mp hm with
                      | Exists.intro b (And.intro _ heq) =>
                          subst heq
                          refine And.intro (fun cs hcs s hs => by rw [(List.mem_replicate.mp hcs).2] at hs; cases hs)
                            (And.intro (fun _ cs hcs s hs => by rw [(List.mem_replicate.mp hcs).2] at hs; cases hs)
                              (fun hpl => by cases hpl))
                    . cases hm
        | inr hPat =>
            match List.mem_filterMap.mp hPat with
            | Exists.intro v (And.intro _ hv) =>
                cases v with
                | var _ => cases hv
                | app _ _ =>
                    dsimp only at hv; split at hv
                    . injection hv with heq; subst heq; cases hnp
                    . cases hv
    | @step cur _ _ tr' hstep ih =>
        intro _
        have hcur : NonNAltSatTrans isPlus cur := fun t ht => ih t ht
        unfold satStepTrans at hstep
        match List.mem_flatMap.mp hstep with
        | Exists.intro pair (And.intro hpair h2) =>
            cases pair with | mk idx rl =>
            have hmemRl : Membership.mem sys.rules rl := by
              match (mem_indexedRules_iff sys idx rl).mp hpair with
              | Exists.intro hi hrl => rw [<- hrl]; exact List.getElem_mem hi
            have hwf := sys.rules_wf rl hmemRl
            have hflRl := hflat rl hmemRl
            match List.mem_flatMap.mp h2 with
            | Exists.intro rt (And.intro hrt hrule) =>
                have hP0np : forall s, Membership.mem (rl.dst.map (fun q => origSat sys A (embed q))) s ->
                    isNonPatHead s.1 = true := by
                  intro s hs; match List.mem_map.mp hs with
                  | Exists.intro q (And.intro _ heq) => subst heq; rfl
                have hP0len : ((rl.dst.map (fun q => origSat sys A (embed q))).filter (satIsPlus isPlus)).length <= 1 :=
                  Nat.le_trans (List.length_filter_le _ _)
                    (by rw [list_map_length, hndSys rl hmemRl]; exact Nat.le_refl 1)
                have hrtBound := nonNAlt_enumRunTrees_leafPlus_bound isPlus hcur rl.rhs _ rt hP0np hrt
                have hleafLe1 : leafPlusCount isPlus rl.rhs rt <= 1 := hrtBound.2.2 hP0len
                have hargNp : forall u : Term Sigma OVar, u.isVar = true ->
                    forall s, Membership.mem (satArgStateSet sys A rl.rhs rt u) s -> isNonPatHead s.1 = true := by
                  intro u hu s hs
                  cases u with
                  | app _ _ => simp [Term.isVar] at hu
                  | var x =>
                      dsimp only [satArgStateSet, satVarStateSet] at hs
                      cases he : (canonSet (collectVarStates x rl.rhs rt)).isEmpty with
                      | true =>
                          rw [he] at hs; simp only [ite_true] at hs; split at hs
                          . rw [List.mem_singleton.mp hs]; rfl
                          . cases hs
                      | false =>
                          rw [he] at hs; simp only [Bool.false_eq_true, ite_false, mem_canonSet_iff] at hs
                          exact hrtBound.1 x s hs
                cases hlhs : rl.lhs with
                | shallow a args =>
                    unfold satRuleTrans at hrule; rw [hlhs] at hrule
                    rw [List.mem_singleton.mp hrule]
                    have hargsVar : args.all Term.isVar = true := by
                      dsimp only [RuleLHS.isFlat] at hflRl; rw [hlhs] at hflRl; exact hflRl
                    have hlinArgs : (args.flatMap Term.varList).Nodup := by
                      have hl := hwf.2.2.1; unfold IsLinearTerm at hl
                      rw [hlhs, RuleLHS.toTerm, Term.varList_app] at hl; exact hl
                    refine And.intro (fun cs hcs s hs => ?_) (And.intro (fun hmf => ?_) (fun _ => ?_))
                    . match List.mem_map.mp hcs with
                      | Exists.intro u (And.intro hu hcsEq) =>
                          subst hcsEq; exact hargNp u (List.all_eq_true.mp hargsVar u hu) s hs
                    . have htp : satIsPlus isPlus (origSat sys A (embed rl.src)) = true := hembedPlus rl.src
                      rw [htp] at hmf; cases hmf
                    . have hcomp : (args.map (satArgStateSet sys A rl.rhs rt)).map
                          (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length) =
                          args.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                            (satIsPlus isPlus)).length) := by
                        have hg : forall us : List (Term Sigma OVar),
                            (us.map (satArgStateSet sys A rl.rhs rt)).map
                              (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length) =
                            us.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                              (satIsPlus isPlus)).length) := by
                          intro us; induction us with | nil => rfl | cons _ _ ihu => simp only [List.map_cons, ihu]
                        exact hg args
                      rw [hcomp]
                      exact Nat.le_trans (sum_satArg_plus_le_leafPlusCount isPlus rl.rhs rt args hargsVar hlinArgs)
                        hleafLe1
                | deep a leftArgs lookRoot lookArgs rightArgs =>
                    unfold satRuleTrans at hrule; rw [hlhs] at hrule; dsimp only at hrule
                    have hfl3 : leftArgs.all Term.isVar = true /\ lookArgs.all Term.isVar = true /\
                        rightArgs.all Term.isVar = true := by
                      dsimp only [RuleLHS.isFlat] at hflRl; rw [hlhs] at hflRl
                      rw [Bool.and_eq_true, Bool.and_eq_true] at hflRl
                      exact And.intro hflRl.1.1 (And.intro hflRl.1.2 hflRl.2)
                    have hlinAll : ((leftArgs ++ lookArgs ++ rightArgs).flatMap Term.varList).Nodup := by
                      have hl := hwf.2.2.1; unfold IsLinearTerm at hl
                      rw [hlhs, RuleLHS.toTerm, Term.varList_app] at hl
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                        Term.varList_app] at hl
                      simp only [List.flatMap_append]; exact hl
                    have hallVar : (leftArgs ++ lookArgs ++ rightArgs).all Term.isVar = true := by
                      rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
                      exact And.intro (And.intro hfl3.1 hfl3.2.1) hfl3.2.2
                    have hsumTotal :
                        (leftArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                          (satIsPlus isPlus)).length)).sum +
                        (lookArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                          (satIsPlus isPlus)).length)).sum +
                        (rightArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                          (satIsPlus isPlus)).length)).sum <= 1 := by
                      have hb := Nat.le_trans (sum_satArg_plus_le_leafPlusCount isPlus rl.rhs rt
                        (leftArgs ++ lookArgs ++ rightArgs) hallVar hlinAll) hleafLe1
                      simp only [List.map_append, List.sum_append] at hb; exact hb
                    have hcompMap : forall us : List (Term Sigma OVar),
                        ((us.map (satArgStateSet sys A rl.rhs rt)).map
                          (fun cs => ((canonSet cs).filter (satIsPlus isPlus)).length)).sum =
                        (us.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                          (satIsPlus isPlus)).length)).sum := by
                      intro us; induction us with
                      | nil => rfl
                      | cons _ _ ihu => simp only [List.map_cons, List.sum_cons, ihu]
                    cases hopt : mkSatStateOpt sys A (RawSatState.deep idx
                        (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                          (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) with
                    | none => rw [hopt] at hrule; cases hrule
                    | some deepQ =>
                        rw [hopt] at hrule
                        have hdeepVal : deepQ.1 = RawSatState.deep idx
                            (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                              (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val)) := by
                          dsimp only [mkSatStateOpt] at hopt; split at hopt
                          . injection hopt with heq; subst heq; rfl
                          . cases hopt
                        have hdeepPlusIff : satIsPlus isPlus deepQ = true <->
                            (leftArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                              (satIsPlus isPlus)).length)).sum +
                            (rightArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                              (satIsPlus isPlus)).length)).sum = 0 := by
                          dsimp only [satIsPlus]; rw [hdeepVal]
                          dsimp only [rawIsPlus]; rw [rawAllMinusListList_eq_true_iff]
                          rw [Nat.add_eq_zero_iff, sum_eq_zero_iff, sum_eq_zero_iff]
                          constructor
                          . intro hall
                            refine And.intro (fun n hn => ?_) (fun n hn => ?_)
                            . match List.mem_map.mp hn with
                              | Exists.intro u (And.intro hu hneq) =>
                                  rw [<- hneq]
                                  refine (filter_length_eq_zero_iff (satIsPlus isPlus) _).mpr (fun s hs => ?_)
                                  rw [mem_canonSet_iff] at hs
                                  refine hall ((satArgStateSet sys A rl.rhs rt u).map Subtype.val) ?_ s.1
                                    (List.mem_map.mpr (Exists.intro s (And.intro hs rfl)))
                                  exact List.mem_map.mpr (Exists.intro (satArgStateSet sys A rl.rhs rt u)
                                    (And.intro
                                      (List.mem_append_left _
                                        (List.mem_map.mpr (Exists.intro u (And.intro hu rfl)))) rfl))
                            . match List.mem_map.mp hn with
                              | Exists.intro u (And.intro hu hneq) =>
                                  rw [<- hneq]
                                  refine (filter_length_eq_zero_iff (satIsPlus isPlus) _).mpr (fun s hs => ?_)
                                  rw [mem_canonSet_iff] at hs
                                  refine hall ((satArgStateSet sys A rl.rhs rt u).map Subtype.val) ?_ s.1
                                    (List.mem_map.mpr (Exists.intro s (And.intro hs rfl)))
                                  exact List.mem_map.mpr (Exists.intro (satArgStateSet sys A rl.rhs rt u)
                                    (And.intro
                                      (List.mem_append_right _
                                        (List.mem_map.mpr (Exists.intro u (And.intro hu rfl)))) rfl))
                          . intro hpair ps hps r0 hr0
                            match List.mem_map.mp hps with
                            | Exists.intro cs (And.intro hcs hpsEq) =>
                                subst hpsEq
                                match List.mem_map.mp hr0 with
                                | Exists.intro s (And.intro hs hr0Eq) =>
                                    subst hr0Eq
                                    have hs' : Membership.mem cs (s : SatState sys A) := hs
                                    cases List.mem_append.mp hcs with
                                    | inl hL =>
                                        match List.mem_map.mp hL with
                                        | Exists.intro u (And.intro hu hcsEq) =>
                                            subst hcsEq
                                            have hz := hpair.1 _ (List.mem_map.mpr (Exists.intro u (And.intro hu rfl)))
                                            exact (filter_length_eq_zero_iff (satIsPlus isPlus) _).mp hz s
                                              ((mem_canonSet_iff (alpha := SatState sys A) _ s).mpr hs')
                                    | inr hR =>
                                        match List.mem_map.mp hR with
                                        | Exists.intro u (And.intro hu hcsEq) =>
                                            subst hcsEq
                                            have hz := hpair.2 _ (List.mem_map.mpr (Exists.intro u (And.intro hu rfl)))
                                            exact (filter_length_eq_zero_iff (satIsPlus isPlus) _).mp hz s
                                              ((mem_canonSet_iff (alpha := SatState sys A) _ s).mpr hs')
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
                        cases hrule with
                        | inl htr1 =>
                            subst htr1
                            refine And.intro (fun cs hcs s hs => ?_) (And.intro (fun hmf => ?_) (fun _ => ?_))
                            . simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcs
                              cases hcs with
                              | inl h12 =>
                                  cases h12 with
                                  | inl hL => match hL with
                                    | Exists.intro u (And.intro hu hcsEq) =>
                                        subst hcsEq; exact hargNp u (List.all_eq_true.mp hfl3.1 u hu) s hs
                                  | inr hD => subst hD; rw [List.mem_singleton.mp hs, hdeepVal]; rfl
                              | inr hR => match hR with
                                | Exists.intro u (And.intro hu hcsEq) =>
                                    subst hcsEq; exact hargNp u (List.all_eq_true.mp hfl3.2.2 u hu) s hs
                            . have htp : satIsPlus isPlus (origSat sys A (embed rl.src)) = true := hembedPlus rl.src
                              rw [htp] at hmf; cases hmf
                            . simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                                List.sum_cons, List.sum_nil, Nat.add_zero, hcompMap]
                              rw [canonSet_singleton]
                              cases hdpl : satIsPlus isPlus deepQ with
                              | true =>
                                  have hlr0 := hdeepPlusIff.mp hdpl
                                  have hsp := Nat.add_eq_zero_iff.mp hlr0
                                  rw [hsp.1, hsp.2, List.filter_cons_of_pos hdpl, List.filter_nil]
                                  exact Nat.le_refl 1
                              | false =>
                                  rw [List.filter_cons_of_neg (by simp [hdpl]), List.filter_nil, List.length_nil,
                                    Nat.add_zero]
                                  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hsumTotal
                        | inr htr2 =>
                            subst htr2
                            refine And.intro (fun cs hcs s hs => ?_)
                              (And.intro (fun hmf cs hcs s hs => ?_) (fun _ => ?_))
                            . match List.mem_map.mp hcs with
                              | Exists.intro u (And.intro hu hcsEq) =>
                                  subst hcsEq; exact hargNp u (List.all_eq_true.mp hfl3.2.1 u hu) s hs
                            . have hlrPos : 1 <=
                                  (leftArgs.map (fun u =>
                                    ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                      (satIsPlus isPlus)).length)).sum +
                                  (rightArgs.map (fun u =>
                                    ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                      (satIsPlus isPlus)).length)).sum := by
                                cases hsum :
                                    (leftArgs.map (fun u =>
                                      ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                        (satIsPlus isPlus)).length)).sum +
                                    (rightArgs.map (fun u =>
                                      ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                        (satIsPlus isPlus)).length)).sum with
                                | zero =>
                                    have htr := hdeepPlusIff.mpr hsum; rw [hmf] at htr; cases htr
                                | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                              have hlook0 :
                                  (lookArgs.map (fun u =>
                                    ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                      (satIsPlus isPlus)).length)).sum = 0 := by
                                have hre : (leftArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                    (satIsPlus isPlus)).length)).sum +
                                    (rightArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                      (satIsPlus isPlus)).length)).sum +
                                    (lookArgs.map (fun u => ((canonSet (satArgStateSet sys A rl.rhs rt u)).filter
                                      (satIsPlus isPlus)).length)).sum <= 1 := by
                                  rw [Nat.add_right_comm]; exact hsumTotal
                                have h1 := Nat.le_trans (Nat.add_le_add_right hlrPos _) hre
                                rw [Nat.add_comm] at h1
                                exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h1)
                              match List.mem_map.mp hcs with
                              | Exists.intro u (And.intro hu hcsEq) =>
                                  subst hcsEq
                                  have hzu := (sum_eq_zero_iff _).mp hlook0 _
                                    (List.mem_map.mpr (Exists.intro u (And.intro hu rfl)))
                                  exact (filter_length_eq_zero_iff (satIsPlus isPlus) _).mp hzu s
                                    ((mem_canonSet_iff _ s).mpr hs)
                            . rw [hcompMap]
                              exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hsumTotal
  intro tr htr
  exact hind tr ((mem_satAutB_iff_satTrans sys A embed hordMatch tr).mp htr)

/-! ## Section 3: Tightened `Q''` Hierarchy Primitives (`q2NMinus1Vecs`, `q2CanonUniv`) -/

/-- Polynomial outer-argument candidate vectors for a deep rule at order `n - 1` (`Q''_{n-1}`):
    the all-universal default vector plus at most `2` variants (`[q]` or `canonSet [q, univOrd n]`)
    per `(position, q in prev)`. -/
def q2NMinus1Vecs {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (rl : AOTPSRule sys.sym P) :
    List (List (List (RawSatState Sigma P Q))) :=
  let n := satMaxOrd sys A
  let baseVec := rl.lhs.outerArgs.map (fun u => [RawSatState.univOrd (termOrder sys.sym u)])
  baseVec :: (List.range rl.lhs.outerArgs.length).flatMap (fun pos =>
    prev.flatMap (fun q =>
      [ baseVec.set pos [q],
        baseVec.set pos ((satRawUniv sys A).filter (fun r => (r == q) || (r == RawSatState.univOrd n))) ]))

/-- Exact length bound on `q2NMinus1Vecs`: `<= 1 + 2 * (maxSymbolRank sys - 1) * prev.length`. -/
theorem q2NMinus1Vecs_length_le {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) {rl : AOTPSRule sys.sym P}
    (hrl : Membership.mem sys.rules rl)
    {a lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hlhs : rl.lhs = .deep a leftArgs lookRoot lookArgs rightArgs) :
    (q2NMinus1Vecs sys A prev rl).length <= 1 + 2 * (maxSymbolRank sys - 1) * prev.length := by
  unfold q2NMinus1Vecs
  rw [List.length_cons, flatMap_length]
  have hinner : forall pos : Nat,
      (prev.flatMap (fun q =>
        [ (rl.lhs.outerArgs.map (fun u => [RawSatState.univOrd (termOrder sys.sym u)])).set pos [q],
          (rl.lhs.outerArgs.map (fun u => [RawSatState.univOrd (termOrder sys.sym u)])).set pos
            ((satRawUniv sys A).filter
              (fun r => (r == q) || (r == RawSatState.univOrd (satMaxOrd sys A)))) ])).length <=
      prev.length * 2 := by
    intro pos; rw [flatMap_length]
    exact sum_map_le_mul _ 2 prev (fun _ _ => Nat.le_refl 2)
  have hsum := sum_map_le_mul _ (prev.length * 2) (List.range rl.lhs.outerArgs.length) (fun pos _ => hinner pos)
  rw [List.length_range] at hsum
  have hout := deep_outerArgs_length_le sys hrl hlhs
  have hmul : rl.lhs.outerArgs.length * (prev.length * 2) <= 2 * (maxSymbolRank sys - 1) * prev.length := by
    rw [Nat.mul_comm prev.length 2, <- Nat.mul_assoc, Nat.mul_comm rl.lhs.outerArgs.length 2]
    exact Nat.mul_le_mul_right prev.length (Nat.mul_le_mul_left 2 hout)
  rw [Nat.add_comm _ 1]
  exact Nat.add_le_add_left (Nat.le_trans hsum hmul) 1

/-- Canonical-order-aligned powerset outer-argument pool for `gap >= 2` in `Q''`. -/
def q2OuterArgCands {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (rl : AOTPSRule sys.sym P) :
    List (List (List (RawSatState Sigma P Q))) :=
  rl.lhs.outerArgs.map (fun u =>
    if relGroundB u rl.rhs then [relGroundStateSet u]
    else match u with
      | .var x =>
          satAllSubsets ((satRawUniv sys A).filter (fun s => prev.contains s && (rawSatOrd sys A s == x.order)))
      | .app a ts => [relGroundStateSet (.app a ts)])

/-- Tightened `Q''` saturation layer matching `q2NMinus1Vecs` at `gap = 1` and canonical
    powerset filtering over `prev` at `gap != 1` (omitting pattern states). -/
def q2CanonLayer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) : List (RawSatState Sigma P Q) :=
  let ord := satMaxOrd sys A - gap
  let origs := (FinAlpha.univ : List Q).filterMap (fun q =>
    if A.stateOrd q == ord then some (RawSatState.orig (Sigma := Sigma) (P := P) q) else none)
  let univs := if ord <= sys.orderBound then [.univOrd ord] else []
  let deeps := (indexedRules sys).flatMap (fun pair =>
    match pair.2.lhs with
    | .shallow _ _ => []
    | .deep _ _ lookRoot _ _ =>
        if sys.sym.ord lookRoot == ord then
          match gap with
          | 1 => (q2NMinus1Vecs sys A prev pair.2).map (fun args => RawSatState.deep pair.1 args)
          | _ => (listProd (q2OuterArgCands sys A prev pair.2)).map (fun args => RawSatState.deep pair.1 args)
        else [])
  listDedup (origs ++ univs ++ deeps)

/-- Monotone stratified prefix of `q2CanonLayer`. -/
def q2CanonPrefix {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat -> List (RawSatState Sigma P Q)
  | 0 => q2CanonLayer sys A 0 []
  | gap + 1 =>
      let prev := q2CanonPrefix sys A gap
      prev ++ q2CanonLayer sys A (gap + 1) prev

/-- Full canonical `Q''_1` universe covering orders `0 .. satMaxOrd sys A`. -/
def q2CanonUniv {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (RawSatState Sigma P Q) :=
  q2CanonPrefix sys A (satMaxOrd sys A)

/-- Length of `satRawUniv.filter (prev.contains && ...)` is at most `prev.length`. -/
theorem filter_satRawUniv_contains_length_le {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (ord : Nat) :
    ((satRawUniv sys A).filter (fun s => prev.contains s && (rawSatOrd sys A s == ord))).length <=
      prev.length := by
  have hnd := nodup_filter_list (p := fun s => prev.contains s && (rawSatOrd sys A s == ord))
    (nodup_satRawPrefix sys A (satMaxOrd sys A) (Nat.le_refl _))
  have hsub : SetSub ((satRawUniv sys A).filter (fun s => prev.contains s && (rawSatOrd sys A s == ord))) prev := by
    intro s hs; rw [List.mem_filter, Bool.and_eq_true] at hs
    exact List.contains_iff_mem.mp hs.2.1
  exact (nodup_sub_length_le _ _ hnd hsub).1

/-- Monotonicity of `q2CanonPrefix` in `gap`. -/
theorem q2CanonPrefix_mono {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall {g1 g2 : Nat}, g1 <= g2 -> SetSub (q2CanonPrefix sys A g1) (q2CanonPrefix sys A g2)
  | _, 0, hle, s, hs => by rw [Nat.eq_zero_of_le_zero hle] at hs; exact hs
  | g1, g2 + 1, hle, s, hs => by
      cases Nat.eq_or_lt_of_le hle with
      | inl heq => rw [<- heq]; exact hs
      | inr hlt => exact List.mem_append_left _ (q2CanonPrefix_mono sys A (Nat.le_of_lt_succ hlt) s hs)

/-- Every state in `q2CanonLayer sys A gap prev` has exact order `satMaxOrd sys A - gap`. -/
theorem q2CanonLayer_ord {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) :
    forall s : RawSatState Sigma P Q, Membership.mem (q2CanonLayer sys A gap prev) s ->
      rawSatOrd sys A s = satMaxOrd sys A - gap := by
  intro s hs; unfold q2CanonLayer at hs; rw [mem_listDedup_iff] at hs
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hs
  cases hs with
  | inl h12 =>
      cases h12 with
      | inl hOrig => match hOrig with
        | Exists.intro q (And.intro _ hq) =>
            cases heq : (A.stateOrd q == satMaxOrd sys A - gap) with
            | false => rw [heq] at hq; simp at hq
            | true =>
                rw [heq] at hq; simp only [ite_true, Option.some.injEq] at hq; subst hq
                exact beq_iff_eq.mp heq
      | inr hUniv =>
          split at hUniv <;> first | (simp only [List.mem_singleton] at hUniv; subst hUniv; rfl) | cases hUniv
  | inr hDeep =>
      match hDeep with
      | Exists.intro pair (And.intro hmem hrest) =>
          cases pair with | mk idx rl =>
          match (mem_indexedRules_iff sys idx rl).mp hmem with
          | Exists.intro hi hrlEq =>
              cases hlhs : rl.lhs with
              | shallow _ _ => rw [hlhs] at hrest; simp at hrest
              | deep a la b lka ra =>
                  rw [hlhs] at hrest; dsimp only at hrest
                  split at hrest
                  next hord =>
                      have hsome : sys.rules[idx]? = some rl :=
                        (List.getElem?_eq_getElem hi).trans (congrArg some hrlEq)
                      cases gap with
                      | zero =>
                          match List.mem_map.mp hrest with
                          | Exists.intro _ (And.intro _ hsEq) =>
                              subst hsEq; simp only [rawSatOrd, hsome, hlhs, lhsLookOrder]; exact beq_iff_eq.mp hord
                      | succ g' =>
                          cases g' with
                          | zero =>
                              match List.mem_map.mp hrest with
                              | Exists.intro _ (And.intro _ hsEq) =>
                                  subst hsEq; simp only [rawSatOrd, hsome, hlhs, lhsLookOrder]; exact beq_iff_eq.mp hord
                          | succ _ =>
                              match List.mem_map.mp hrest with
                              | Exists.intro _ (And.intro _ hsEq) =>
                                  subst hsEq; simp only [rawSatOrd, hsome, hlhs, lhsLookOrder]; exact beq_iff_eq.mp hord
                  next => cases hrest

/-- Every element in `q2CanonLayer sys A gap prev` enters `q2CanonPrefix sys A gap`. -/
theorem mem_q2CanonPrefix_of_layer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (gap : Nat) (s : RawSatState Sigma P Q),
      Membership.mem (q2CanonLayer sys A gap (match gap with | 0 => [] | g + 1 => q2CanonPrefix sys A g)) s ->
      Membership.mem (q2CanonPrefix sys A gap) s
  | 0, _, h => h
  | _ + 1, _, h => List.mem_append_right _ h

/-- Confinement of a state in `q2CanonPrefix k` with order `>= satMaxOrd - g` to `q2CanonPrefix g`. -/
theorem mem_q2CanonPrefix_of_ord_ge {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (g k : Nat) (s : RawSatState Sigma P Q),
      g <= k -> k <= satMaxOrd sys A -> satMaxOrd sys A - g <= rawSatOrd sys A s ->
      Membership.mem (q2CanonPrefix sys A k) s -> Membership.mem (q2CanonPrefix sys A g) s
  | g, 0, s, hgk, _, _, hs => by rw [Nat.eq_zero_of_le_zero hgk]; exact hs
  | g, k + 1, s, hgk, hkm, hord, hs => by
      cases Nat.eq_or_lt_of_le hgk with
      | inl heq => rw [heq]; exact hs
      | inr hlt =>
          have hgk' : g <= k := Nat.le_of_lt_succ hlt
          cases List.mem_append.mp hs with
          | inl hp => exact mem_q2CanonPrefix_of_ord_ge sys A g k s hgk' (Nat.le_of_succ_le hkm) hord hp
          | inr hl =>
              have hlay := q2CanonLayer_ord sys A (k + 1) _ s hl
              have h1 : satMaxOrd sys A - (k + 1) < satMaxOrd sys A - k := by
                rw [<- Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt hkm) Nat.zero_lt_one
              have h2 : satMaxOrd sys A - k <= rawSatOrd sys A s :=
                Nat.le_trans (Nat.sub_le_sub_left hgk' _) hord
              rw [hlay] at h2
              exact False.elim (Nat.not_lt_of_le h2 h1)

/-- Every `orig` and `univOrd` raw state belongs to `q2CanonUniv`. -/
theorem satAut0_nonpat_mem_q2CanonUniv {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (forall q : Q, Membership.mem (q2CanonUniv sys A) (.orig q)) /\
    (forall m : Nat, m <= sys.orderBound -> Membership.mem (q2CanonUniv sys A) (.univOrd m)) := by
  refine And.intro (fun q => ?_) (fun m hm => ?_)
  . have hle := stateOrd_le_satMaxOrd sys A q
    have hgap : satMaxOrd sys A - A.stateOrd q <= satMaxOrd sys A := Nat.sub_le _ _
    refine q2CanonPrefix_mono sys A hgap (.orig q)
      (mem_q2CanonPrefix_of_layer sys A (satMaxOrd sys A - A.stateOrd q) _ ?_)
    unfold q2CanonLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [List.mem_filterMap]
    exact Exists.intro q (And.intro (FinAlpha.mem_univ q) (by simp only [beq_self_eq_true, ite_true]))
  . have hle : m <= satMaxOrd sys A := Nat.le_trans hm (Nat.le_max_left _ _)
    have hgap : satMaxOrd sys A - m <= satMaxOrd sys A := Nat.sub_le _ _
    refine q2CanonPrefix_mono sys A hgap (.univOrd m)
      (mem_q2CanonPrefix_of_layer sys A (satMaxOrd sys A - m) _ ?_)
    unfold q2CanonLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp [hm]

/-- Canonical subset projection belongs to `satAllSubsets ((satRawUniv sys A).filter ...)`
    when every element lies in `prev` and has order `m`. -/
theorem canonSet_map_val_mem_q2Subsets {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (m : Nat) (Ps : List (SatState sys A))
    (hprev : forall s : SatState sys A, Membership.mem Ps s -> Membership.mem prev s.1)
    (hord : forall s : SatState sys A, Membership.mem Ps s -> satStateOrd sys A s = m) :
    Membership.mem (satAllSubsets ((satRawUniv sys A).filter (fun r => prev.contains r && (rawSatOrd sys A r == m))))
      ((canonSet Ps).map Subtype.val) := by
  have hpred : forall s : SatState sys A,
      Ps.contains s = ((prev.contains s.1 && (rawSatOrd sys A s.1 == m)) && (Ps.map Subtype.val).contains s.1) := by
    intro s
    cases hct : Ps.contains s with
    | true =>
        have hs : Membership.mem Ps s := List.contains_iff_mem.mp hct
        have hp : prev.contains s.1 = true := List.contains_iff_mem.mpr (hprev s hs)
        have hm : (rawSatOrd sys A s.1 == m) = true := beq_iff_eq.mpr (hord s hs)
        have hmap : (Ps.map Subtype.val).contains s.1 = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr (Exists.intro s (And.intro hs rfl)))
        rw [hp, hm, hmap]; rfl
    | false =>
        have hnmem : Not (Membership.mem (Ps.map Subtype.val) s.1) := by
          intro hm
          match (List.mem_map (f := @Subtype.val (RawSatState Sigma P Q) _)).mp hm with
          | Exists.intro s' (And.intro hs' heq) =>
              have hsEq : s' = s := Subtype.ext heq; rw [hsEq] at hs'
              have ht : Ps.contains s = true := List.contains_iff_mem.mpr hs'
              rw [ht] at hct; cases hct
        have hmapF : (Ps.map Subtype.val).contains s.1 = false := by
          cases h2 : (Ps.map Subtype.val).contains s.1 with
          | false => rfl
          | true => exact False.elim (hnmem (List.contains_iff_mem.mp h2))
        rw [hmapF, Bool.and_false]
  have hm := map_filter_eq_filter_map (alpha := SatState sys A) Subtype.val
    (fun s => Ps.contains s)
    (fun r => (prev.contains r && (rawSatOrd sys A r == m)) && (Ps.map Subtype.val).contains r)
    hpred (satStateAllList sys A)
  have heq1 : (canonSet Ps).map Subtype.val =
      (satRawUniv sys A).filter (fun r => (prev.contains r && (rawSatOrd sys A r == m)) &&
        (Ps.map Subtype.val).contains r) := by
    unfold canonSet; change ((satStateAllList sys A).filter (fun s => Ps.contains s)).map Subtype.val = _
    exact hm.trans (congrArg (List.filter _) (satStateAllList_map_val sys A))
  rw [heq1, filter_and_eq_filter_filter
    (fun r => prev.contains r && (rawSatOrd sys A r == m))
    (fun r => (Ps.map Subtype.val).contains r)]
  exact filter_mem_satAllSubsets _ _

/-- Every non-pattern `Q'_-` state of exact order `n = satMaxOrd sys A` is `RawSatState.univOrd n`. -/
theorem q2_sub_order_eq {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (isPlus : Q -> Bool)
    (hnn : NonNAltBase A (satMaxOrd sys A) isPlus) :
    forall s : SatState sys A,
      isNonPatHead s.1 = true ->
      satStateOrd sys A s = satMaxOrd sys A ->
      satIsPlus isPlus s = false ->
      s.1 = RawSatState.univOrd (satMaxOrd sys A) := by
  intro s hnp hord hminus
  cases hval : s.1 with
  | orig q =>
      have hqm : isPlus q = false := by dsimp only [satIsPlus] at hminus; rw [hval] at hminus; exact hminus
      have hlt := hnn.minus_ord_lt q hqm
      have heq : A.stateOrd q = satMaxOrd sys A := by dsimp only [satStateOrd] at hord; rw [hval] at hord; exact hord
      rw [heq] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
  | univOrd m =>
      have heq : m = satMaxOrd sys A := by dsimp only [satStateOrd] at hord; rw [hval] at hord; exact hord
      rw [heq]
  | pat _ => rw [hval] at hnp; cases hnp
  | deep idx args =>
      have hmemUniv : Membership.mem (satRawUniv sys A) (RawSatState.deep idx args) := by
        rw [<- hval]; exact List.contains_iff_mem.mp s.2
      have hmem0 : Membership.mem (satRawPrefix sys A 0) (RawSatState.deep idx args) := by
        have hflt := filter_satRawPrefix_eq_univ sys A 0 (satMaxOrd sys A) (satMaxOrd sys A)
          (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)
        have hin : Membership.mem ((satRawUniv sys A).filter (fun r => rawSatOrd sys A r == satMaxOrd sys A))
            (RawSatState.deep idx args) := by
          rw [List.mem_filter]
          refine And.intro hmemUniv (beq_iff_eq.mpr ?_)
          dsimp only [satStateOrd] at hord; rw [hval] at hord; exact hord
        unfold satRawUniv at hin; rw [hflt, List.mem_filter] at hin; exact hin.1
      dsimp only [satRawPrefix, satRawLayer] at hmem0
      rw [mem_listDedup_iff] at hmem0
      simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hmem0
      have hdeep0 : Exists (fun pair => Membership.mem (indexedRules sys) pair /\
          match pair.2.lhs with
          | .shallow _ _ => False
          | .deep _ _ lookRoot _ _ =>
              sys.sym.ord lookRoot = satMaxOrd sys A /\
              pair.1 = idx /\ Membership.mem (listProd (deepOuterArgCands sys A [] pair.2)) args) := by
        cases hmem0 with
        | inl h1 =>
            cases h1 with
            | inl h2 =>
                cases h2 with
                | inl hO => match hO with | Exists.intro _ (And.intro _ h) => split at h <;> cases h
                | inr hU => split at hU <;> first | (have h := List.mem_singleton.mp hU; cases h) | cases hU
            | inr hP => match hP with | Exists.intro _ (And.intro _ h) => split at h <;> cases h
        | inr hD =>
            match hD with
            | Exists.intro pair (And.intro hp hr) =>
                cases hl : pair.2.lhs with
                | shallow _ _ => rw [hl] at hr; cases hr
                | deep a la b lka ra =>
                    rw [hl] at hr; dsimp only at hr; split at hr
                    . next hbeq =>
                        match List.mem_map.mp hr with
                        | Exists.intro a' (And.intro ha' hdeq) =>
                            injection hdeq with hi haeq; subst haeq
                            refine Exists.intro pair (And.intro hp ?_)
                            rw [hl]; exact And.intro (beq_iff_eq.mp hbeq) (And.intro hi ha')
                    . cases hr
      match hdeep0 with
      | Exists.intro pair (And.intro _ hrest) =>
          cases hl : pair.2.lhs with
          | shallow _ _ => rw [hl] at hrest; exact False.elim hrest
          | deep a la b lka ra =>
              rw [hl] at hrest
              have hallM : rawAllMinusListList isPlus args = true := by
                rw [rawAllMinusListList_eq_true_iff]
                intro ps hps r hr
                have hrel := (mem_listProd_iff _ _).mp hrest.2.2
                match listRel_mem_right hrel hps with
                | Exists.intro cands (And.intro hcands hpsIn) =>
                    unfold deepOuterArgCands at hcands
                    match List.mem_map.mp hcands with
                    | Exists.intro u (And.intro _ hceq) =>
                        rw [<- hceq] at hpsIn
                        cases hrg : relGroundB u pair.2.rhs with
                        | true =>
                            rw [hrg] at hpsIn; simp only [ite_true, List.mem_singleton] at hpsIn
                            subst hpsIn; cases u with
                            | var _ => rw [List.mem_singleton.mp hr]; rfl
                            | app _ _ => rw [List.mem_singleton.mp hr]; rfl
                        | false =>
                            rw [hrg] at hpsIn; simp only [Bool.false_eq_true, ite_false] at hpsIn
                            cases u with
                            | app _ _ =>
                                rw [List.mem_singleton.mp hpsIn] at hr
                                rw [List.mem_singleton.mp hr]; rfl
                            | var _ =>
                                simp only [List.filter_nil, satAllSubsets, List.mem_singleton] at hpsIn
                                subst hpsIn; cases hr
              have htp : satIsPlus isPlus s = true := by
                dsimp only [satIsPlus]; rw [hval]; exact hallM
              rw [htp] at hminus; cases hminus

/-- Replacing element at `pos` in `xs` matches pointwise agreement away from `pos` and value `v` at `pos`. -/
theorem list_eq_set_of_pointwise {alpha : Type} :
    forall (xs ys : List alpha) (pos : Nat) (v : alpha),
      xs.length = ys.length -> pos < xs.length ->
      (forall i : Nat, forall hix : i < xs.length, forall hiy : i < ys.length,
        Not (i = pos) -> ys[i]'hiy = xs[i]'hix) ->
      (forall hip : pos < ys.length, ys[pos]'hip = v) ->
      ys = xs.set pos v
  | [], [], _, _, _, hlt, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | [], _ :: _, _, _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by cases hlen
  | x :: xs, y :: ys, 0, v, hlen, _, hne, heq => by
      dsimp only [List.set]
      have hy : y = v := heq (Nat.zero_lt_succ ys.length)
      have htl : ys = xs := by
        have hgen : forall (as bs : List alpha), as.length = bs.length ->
            (forall i (ha : i < as.length) (hb : i < bs.length), bs[i]'hb = as[i]'ha) -> bs = as := by
          intro as; induction as with
          | nil => intro bs h _; cases bs <;> first | rfl | cases h
          | cons a as' iha =>
              intro bs h hpt; cases bs with
              | nil => cases h
              | cons b bs' =>
                  have h0 : b = a := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                  rw [h0, iha bs' (Nat.succ.inj h)
                    (fun i ha hb => hpt (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb))]
        exact hgen xs ys (Nat.succ.inj hlen) (fun i ha hb =>
          hne (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (fun h => by cases h))
      rw [hy, htl]
  | x :: xs, y :: ys, pos + 1, v, hlen, hlt, hne, heq => by
      dsimp only [List.set]
      have hxy : y = x := hne 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (fun h => by cases h)
      have htl := list_eq_set_of_pointwise xs ys pos v (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hlt)
        (fun i ha hb hne' => hne (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (fun h => hne' (Nat.succ.inj h)))
        (fun hip => heq (Nat.succ_lt_succ hip))
      rw [hxy, htl]

/-- When a nonempty `canonSet` list `Ps` has `0` elements in `Q'_+`, is non-pattern, and all
    elements have order `n = satMaxOrd sys A`, its projection is `[RawSatState.univOrd n]`. -/
theorem canonSet_orderN_allMinus_eq_univOrd {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (isPlus : Q -> Bool)
    (hnn : NonNAltBase A (satMaxOrd sys A) isPlus) (hordLe : satMaxOrd sys A <= sys.orderBound)
    (Ps : List (SatState sys A)) (hcanon : Ps = canonSet Ps) (hne : Ps.isEmpty = false)
    (hnp : forall s, Membership.mem Ps s -> isNonPatHead s.1 = true)
    (hord : forall s, Membership.mem Ps s -> satStateOrd sys A s = satMaxOrd sys A)
    (hm : forall s, Membership.mem Ps s -> satIsPlus isPlus s = false) :
    Ps.map Subtype.val = [RawSatState.univOrd (satMaxOrd sys A)] := by
  have h1 : forall s, Membership.mem Ps s -> s = univOrdSat sys A (satMaxOrd sys A) hordLe := by
    intro s hs; exact Subtype.ext (q2_sub_order_eq sys A isPlus hnn s (hnp s hs) (hord s hs) (hm s hs))
  cases hps : Ps with
  | nil => rw [hps] at hne; cases hne
  | cons s0 ss =>
      have hs0 : s0 = univOrdSat sys A (satMaxOrd sys A) hordLe := h1 s0 (by rw [hps]; exact List.mem_cons_self ..)
      have hss : ss = [] := by
        cases ss with
        | nil => rfl
        | cons s1 ss' =>
            have hnd : (s0 :: s1 :: ss').Nodup := by rw [<- hps, hcanon]; exact nodup_canonSet Ps
            have hs1 : s1 = univOrdSat sys A (satMaxOrd sys A) hordLe :=
              h1 s1 (by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hs0, hs1] at hnd
            exact False.elim ((List.nodup_cons.mp hnd).1 (List.mem_cons_self ..))
      subst hss; rw [hs0]; rfl

/-- When a `canonSet` list `Ps` has exactly one `Q'_+` element `qStar`, is non-pattern, and all
    elements have order `n = satMaxOrd sys A`, its projection is either `[qStar.1]` or
    `(satRawUniv sys A).filter (fun r => r == qStar.1 || r == .univOrd n)`. -/
theorem canonSet_orderN_onePlus_eq {Sigma P Q : Type} [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (isPlus : Q -> Bool)
    (hnn : NonNAltBase A (satMaxOrd sys A) isPlus) (hordLe : satMaxOrd sys A <= sys.orderBound)
    (Ps : List (SatState sys A)) (hcanon : Ps = canonSet Ps)
    (qStar : SatState sys A) (hqFilter : Ps.filter (satIsPlus isPlus) = [qStar])
    (hnp : forall s, Membership.mem Ps s -> isNonPatHead s.1 = true)
    (hord : forall s, Membership.mem Ps s -> satStateOrd sys A s = satMaxOrd sys A) :
    Ps.map Subtype.val = [qStar.1] \/
    Ps.map Subtype.val =
      (satRawUniv sys A).filter
        (fun r => (r == qStar.1) || (r == RawSatState.univOrd (satMaxOrd sys A))) := by
  have hqMem : Membership.mem Ps qStar :=
    (List.mem_filter.mp (by rw [hqFilter]; exact List.mem_cons_self ..)).1
  have hmemEq : forall s : SatState sys A, Membership.mem Ps s ->
      s = qStar \/ s = univOrdSat sys A (satMaxOrd sys A) hordLe := by
    intro s hs
    cases hpl : satIsPlus isPlus s with
    | true =>
        have hf : Membership.mem (Ps.filter (satIsPlus isPlus)) s := List.mem_filter.mpr (And.intro hs hpl)
        rw [hqFilter] at hf; exact Or.inl (List.mem_singleton.mp hf)
    | false =>
        exact Or.inr (Subtype.ext (q2_sub_order_eq sys A isPlus hnn s (hnp s hs) (hord s hs) hpl))
  let uN := univOrdSat sys A (satMaxOrd sys A) hordLe
  cases hct : Ps.contains uN with
  | false =>
      have hsetEq : SetEq Ps [qStar] := by
        intro s; constructor
        . intro hs; cases hmemEq s hs with
          | inl h => rw [h]; exact List.mem_cons_self ..
          | inr hu =>
              have huMem' : Membership.mem Ps uN := by dsimp only [uN]; rw [<- hu]; exact hs
              have ht : Ps.contains uN = true := List.contains_iff_mem.mpr huMem'
              rw [ht] at hct; cases hct
        . intro hs; rw [List.mem_singleton.mp hs]; exact hqMem
      have hpsEq : Ps = [qStar] := hcanon.trans ((canonSet_eq_of_setEq hsetEq).trans (canonSet_singleton qStar))
      rw [hpsEq]; exact Or.inl rfl
  | true =>
      have huMem : Membership.mem Ps uN := List.contains_iff_mem.mp hct
      refine Or.inr ?_
      have hpred : forall s : SatState sys A,
          Ps.contains s = ((s.1 == qStar.1) || (s.1 == RawSatState.univOrd (satMaxOrd sys A))) := by
        intro s
        cases h1 : Ps.contains s with
        | true =>
            cases hmemEq s (List.contains_iff_mem.mp h1) with
            | inl hq => rw [hq, beq_self_eq_true, Bool.true_or]
            | inr hu => rw [hu]; dsimp only [uN, univOrdSat]; rw [beq_self_eq_true, Bool.or_true]
        | false =>
            have hneQ : (s.1 == qStar.1) = false := beq_false_of_ne (fun h => by
              have hsEq : s = qStar := Subtype.ext h
              have hm1 : Membership.mem Ps s := by rw [hsEq]; exact hqMem
              have ht : Ps.contains s = true := List.contains_iff_mem.mpr hm1
              rw [ht] at h1; cases h1)
            have hneU : (s.1 == RawSatState.univOrd (satMaxOrd sys A)) = false := beq_false_of_ne (fun h => by
              have hsEq : s = uN := Subtype.ext h
              have hm1 : Membership.mem Ps s := by rw [hsEq]; exact huMem
              have ht : Ps.contains s = true := List.contains_iff_mem.mpr hm1
              rw [ht] at h1; cases h1)
            rw [hneQ, hneU]; rfl
      have hm := map_filter_eq_filter_map (alpha := SatState sys A) Subtype.val
        (fun s => Ps.contains s) (fun r => (r == qStar.1) || (r == RawSatState.univOrd (satMaxOrd sys A)))
        hpred (satStateAllList sys A)
      have heq1 : Ps.map Subtype.val = ((satStateAllList sys A).filter (fun s => Ps.contains s)).map Subtype.val :=
        congrArg (List.map Subtype.val) hcanon
      exact heq1.trans (hm.trans (congrArg (List.filter _) (satStateAllList_map_val sys A)))

end PNP.ClementePSW15
