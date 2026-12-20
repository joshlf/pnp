/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15TreeAutomataCore

/-!
# AOTPS Alternating Tree-Automaton Saturation Core (Clemente et al. 2015)

Self-contained zero-Mathlib core for the ordered alternating tree-automaton saturation
state construction and fixed point (`Q_0`, `Delta_0`, `Delta'`, emptiness-guard fix) from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 3 and Appendix B.

## Contents

1. **Saturation State Space `SatState`, Stratification, and Initial Automaton `B_0`:**
   - Order-indexed states `RawSatState` (`orig`, `univOrd`, `pat`, `deep`), structural
     decidable equality, finite stratified universe `satRawUniv`, `SatState` with `FinAlpha`,
     initial automaton `satAut0`, and unconditional acceptance on `univOrd` (`p_m`).
2. **Saturation Relation `SatIndTrans`, Emptiness Guard Fix, and Computable Fixed Point `satAutB`:**
   - Shallow rules, two-stage deep rules over `leftArgs ++ [lookRoot] ++ rightArgs`, the
     canonical empty-collection guard (`univOrd x.order` when `collectVarStates` is empty),
     and exact finite fixed-point saturation `satAutB` matching `SatIndTrans`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Saturation State Space, Stratification, and Initial Automaton `B_0` -/

/-- All sublists of `xs` preserving relative order. -/
def satAllSubsets {alpha : Type} : List alpha -> List (List alpha)
  | [] => [[]]
  | x :: xs => let rest := satAllSubsets xs; rest ++ rest.map (fun ys => x :: ys)

/-- Length of `satAllSubsets xs` equals `2 ^ xs.length`. -/
theorem satAllSubsets_length {alpha : Type} :
    forall xs : List alpha, (satAllSubsets xs).length = 2 ^ xs.length
  | [] => rfl
  | x :: xs => by
      simp only [satAllSubsets, List.length_append, List.length_map, List.length_cons,
        satAllSubsets_length xs, Nat.pow_succ, Nat.mul_two]

/-- Every filtered sublist of `xs` appears in `satAllSubsets xs`. -/
theorem filter_mem_satAllSubsets {alpha : Type} :
    forall (xs : List alpha) (p : alpha -> Bool), Membership.mem (satAllSubsets xs) (xs.filter p)
  | [], _ => by simp [satAllSubsets]
  | x :: xs, p => by
      simp only [satAllSubsets, List.mem_append, List.mem_map]
      cases hp : p x with
      | false => rw [List.filter_cons_of_neg (by simp [hp])]; exact Or.inl (filter_mem_satAllSubsets xs p)
      | true =>
          rw [List.filter_cons_of_pos (by simp [hp])]
          exact Or.inr (Exists.intro (xs.filter p) (And.intro (filter_mem_satAllSubsets xs p) rfl))

/-- Duplicate-free deduplication of a list preserving last occurrences. -/
def listDedup {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs => let rest := listDedup xs; if rest.contains x then rest else x :: rest

/-- `listDedup xs` is always duplicate-free. -/
theorem nodup_listDedup {alpha : Type} [DecidableEq alpha] : forall xs : List alpha, (listDedup xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      simp only [listDedup]
      cases hc : (listDedup xs).contains x with
      | true => exact nodup_listDedup xs
      | false =>
          refine List.nodup_cons.mpr (And.intro ?_ (nodup_listDedup xs))
          intro hm; have hct := List.contains_iff_mem.mpr hm; rw [hct] at hc; cases hc

/-- Filtering a list by a predicate that is `false` on all elements yields `[]`. -/
theorem filter_eq_nil_of_forall {alpha : Type} (p : alpha -> Bool) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> p x = false) -> xs.filter p = []
  | [], _ => rfl
  | x :: xs, hall => by
      rw [List.filter_cons_of_neg (by simp [hall x (List.mem_cons_self ..)])]
      exact filter_eq_nil_of_forall p xs (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- Membership in `listDedup xs` coincides with membership in `xs`. -/
theorem mem_listDedup_iff {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha) (a : alpha), Membership.mem (listDedup xs) a <-> Membership.mem xs a
  | [], a => Iff.rfl
  | x :: xs, a => by
      dsimp only [listDedup]
      cases hc : (listDedup xs).contains x with
      | true =>
          simp only [ite_true]
          have ih := mem_listDedup_iff xs a
          have ihx := mem_listDedup_iff xs x
          have hx : Membership.mem xs x := ihx.mp (List.contains_iff_mem.mp hc)
          exact Iff.intro (fun h => List.mem_cons_of_mem x (ih.mp h)) (fun h => by
            cases List.mem_cons.mp h with
            | inl hax => subst hax; exact List.contains_iff_mem.mp hc
            | inr htl => exact ih.mpr htl)
      | false =>
          simp only [Bool.false_eq_true, ite_false, List.mem_cons]
          exact Iff.intro
            (fun h => match h with | Or.inl heq => Or.inl heq | Or.inr htl => Or.inr ((mem_listDedup_iff xs a).mp htl))
            (fun h => match h with | Or.inl heq => Or.inl heq | Or.inr htl => Or.inr ((mem_listDedup_iff xs a).mpr htl))

/-- Filtering a `Nodup` list containing `a` by `(fun x => x == a)` produces `[a]`. -/
theorem filter_eq_singleton_of_nodup {alpha : Type} [DecidableEq alpha] :
    forall {xs : List alpha} {a : alpha}, xs.Nodup -> Membership.mem xs a ->
      xs.filter (fun y => y == a) = [a]
  | [], _, _, ha => False.elim (List.not_mem_nil ha)
  | y :: xs, a, hnd, ha => by
      have hcons := List.nodup_cons.mp hnd
      cases hy : (y == a) with
      | true =>
          have hya : y = a := beq_iff_eq.mp hy; subst hya
          rw [List.filter_cons_of_pos (by simp)]
          have hnil : xs.filter (fun z => z == y) = [] :=
            filter_eq_nil_of_forall (fun z => z == y) xs (fun z hz =>
              beq_false_of_ne (fun heq => hcons.1 (by subst heq; exact hz)))
          rw [hnil]
      | false =>
          have hne : Not (y = a) := fun h => by subst h; simp at hy
          have ha_xs : Membership.mem xs a := by
            cases List.mem_cons.mp ha with
            | inl h => exact False.elim (hne h.symm)
            | inr h => exact h
          rw [List.filter_cons_of_neg (by simp [hy])]
          exact filter_eq_singleton_of_nodup hcons.2 ha_xs

/-- Filtering a `Nodup` list containing `a` by `(fun x => [a].contains x)` produces `[a]`. -/
theorem canonSet_singleton {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (a : alpha) :
    canonSet [a] = [a] := by
  have hcongr : canonSet [a] = (FinAlpha.univ : List alpha).filter (fun y => y == a) := by
    unfold canonSet; refine List.filter_congr (fun y _ => ?_)
    cases hy : (y == a) with
    | true => simp [beq_iff_eq.mp hy]
    | false =>
        have hne : Not (y = a) := fun h => by subst h; simp at hy
        cases hc : ([a].contains y) with
        | false => rfl
        | true =>
            have hm := List.contains_iff_mem.mp hc
            simp only [List.mem_singleton] at hm; exact False.elim (hne hm)
  rw [hcongr]
  exact filter_eq_singleton_of_nodup FinAlpha.nodup_univ (FinAlpha.mem_univ a)

/-- Remove the first occurrence of `a` from a list (computable, choice-free). -/
def eraseFirst {alpha : Type} [DecidableEq alpha] (a : alpha) : List alpha -> List alpha
  | [] => []
  | x :: xs => if x == a then xs else x :: eraseFirst a xs

/-- Membership in `eraseFirst a ys` for elements `z != a`. -/
theorem mem_eraseFirst_of_ne {alpha : Type} [DecidableEq alpha] {a z : alpha} (hne : Not (z = a)) :
    forall ys : List alpha, Membership.mem (eraseFirst a ys) z <-> Membership.mem ys z
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [eraseFirst]
      cases hx : (x == a) with
      | true =>
          have hxa : x = a := beq_iff_eq.mp hx; subst hxa
          simp only [ite_true, List.mem_cons]
          exact Iff.intro (fun h => Or.inr h)
            (fun h => match h with | Or.inl hzx => False.elim (hne hzx) | Or.inr htl => htl)
      | false =>
          simp only [Bool.false_eq_true, ite_false, List.mem_cons]
          have ih := mem_eraseFirst_of_ne hne xs
          exact Iff.intro (fun h => match h with | Or.inl hzx => Or.inl hzx | Or.inr htl => Or.inr (ih.mp htl))
            (fun h => match h with | Or.inl hzx => Or.inl hzx | Or.inr htl => Or.inr (ih.mpr htl))

/-- Length of `eraseFirst a ys` decreases by 1 when `a` is in `ys`. -/
theorem length_eraseFirst_of_mem {alpha : Type} [DecidableEq alpha] (a : alpha) :
    forall ys : List alpha, Membership.mem ys a -> (eraseFirst a ys).length + 1 = ys.length
  | [], ha => False.elim (List.not_mem_nil ha)
  | x :: xs, ha => by
      dsimp only [eraseFirst]
      cases hx : (x == a) with
      | true => simp only [ite_true, List.length_cons]
      | false =>
          have hne : Not (x = a) := fun h => by subst h; simp at hx
          have ha_xs : Membership.mem xs a := by
            cases List.mem_cons.mp ha with
            | inl h => exact False.elim (hne h.symm)
            | inr h => exact h
          simp only [Bool.false_eq_true, ite_false, List.length_cons, length_eraseFirst_of_mem a xs ha_xs]

/-- Length bound and exhaustion for a duplicate-free subset of a finite list. -/
theorem nodup_sub_length_le {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha), xs.Nodup -> SetSub xs ys ->
      xs.length <= ys.length /\ (xs.length = ys.length -> SetSub ys xs)
  | [], ys, _, _ => And.intro (Nat.zero_le _) (fun h y hy => by
      have hyl : ys = [] := List.eq_nil_of_length_eq_zero h.symm; rw [hyl] at hy; cases hy)
  | x :: xs, ys, hnd, hsub => by
      have hcons := List.nodup_cons.mp hnd
      have hx_ys : Membership.mem ys x := hsub x (List.mem_cons_self ..)
      have hxs_sub : SetSub xs (eraseFirst x ys) := by
        intro z hz
        have hz_ne : Not (z = x) := fun heq => hcons.1 (by subst heq; exact hz)
        exact (mem_eraseFirst_of_ne hz_ne ys).mpr (hsub z (List.mem_cons_of_mem x hz))
      have ih := nodup_sub_length_le xs (eraseFirst x ys) hcons.2 hxs_sub
      have her_len : (eraseFirst x ys).length + 1 = ys.length := length_eraseFirst_of_mem x ys hx_ys
      refine And.intro (by rw [List.length_cons, <- her_len]; exact Nat.succ_le_succ ih.1) (fun heq => ?_)
      have heq_er : xs.length = (eraseFirst x ys).length := by
        rw [List.length_cons, <- her_len] at heq; exact Nat.succ.inj heq
      intro y hy
      cases hyx : (y == x) with
      | true => exact List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hyx))
      | false =>
          have hne : Not (y = x) := fun h => by subst h; simp at hyx
          exact List.mem_cons_of_mem x (ih.2 heq_er y ((mem_eraseFirst_of_ne hne ys).mpr hy))

/-- Raw saturation state syntax prior to universe bounding:
    original automaton states `orig`, order-canonical variable universal states `univOrd`,
    pattern subterm states `pat`, and deep lookahead states `deep`. -/
inductive RawSatState (Sigma P Q : Type) : Type where
  -- State lifted from the input automaton `A`.
  | orig (q : Q) : RawSatState Sigma P Q
  -- Order-universal state accepting every well-arity ground tree of order `m`.
  | univOrd (m : Nat) : RawSatState Sigma P Q
  -- Pattern state tracking a non-variable subterm `t` of a rule left-hand side.
  | pat (t : Term Sigma OVar) : RawSatState Sigma P Q
  -- Deep-rule lookahead state `(ruleIdx, outerArgs)` matching the inner lookahead root.
  | deep (ruleIdx : Nat) (outerArgs : List (List (RawSatState Sigma P Q))) : RawSatState Sigma P Q

-- Mutually recursive structural Boolean equality on `RawSatState` and nested state lists.
mutual
  /-- Structural Boolean equality for `RawSatState`. -/
  def rawSatBeq {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      RawSatState Sigma P Q -> RawSatState Sigma P Q -> Bool
    | .orig q1, .orig q2 => q1 == q2
    | .univOrd m1, .univOrd m2 => m1 == m2
    | .pat t1, .pat t2 => t1 == t2
    | .deep i1 args1, .deep i2 args2 => (i1 == i2) && rawSatListListBeq args1 args2
    | _, _ => false

  /-- Structural Boolean equality for lists of `RawSatState`. -/
  def rawSatListBeq {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      List (RawSatState Sigma P Q) -> List (RawSatState Sigma P Q) -> Bool
    | [], [] => true
    | s1 :: ss1, s2 :: ss2 => rawSatBeq s1 s2 && rawSatListBeq ss1 ss2
    | _, _ => false

  /-- Structural Boolean equality for lists of lists of `RawSatState`. -/
  def rawSatListListBeq {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      List (List (RawSatState Sigma P Q)) -> List (List (RawSatState Sigma P Q)) -> Bool
    | [], [] => true
    | l1 :: ls1, l2 :: ls2 => rawSatListBeq l1 l2 && rawSatListListBeq ls1 ls2
    | _, _ => false
end

-- Exact equivalence between structural Boolean equality and propositional equality on `RawSatState`.
mutual
  /-- Exact characterization of `rawSatBeq s1 s2 = true`. -/
  theorem rawSatBeq_eq_true_iff {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      forall s1 s2 : RawSatState Sigma P Q, rawSatBeq s1 s2 = true <-> s1 = s2
    | .orig q1, .orig q2 => by simp [rawSatBeq, beq_iff_eq]
    | .univOrd m1, .univOrd m2 => by simp [rawSatBeq, beq_iff_eq]
    | .pat t1, .pat t2 => by simp [rawSatBeq, beq_iff_eq]
    | .deep i1 a1, .deep i2 a2 => by
        simp only [rawSatBeq, Bool.and_eq_true, beq_iff_eq]
        rw [rawSatListListBeq_eq_true_iff a1 a2]
        exact Iff.intro (fun h => by rw [h.1, h.2]) (fun h => by injection h with hi ha; exact And.intro hi ha)
    | .orig _, .univOrd _ => by simp [rawSatBeq]
    | .orig _, .pat _ => by simp [rawSatBeq]
    | .orig _, .deep _ _ => by simp [rawSatBeq]
    | .univOrd _, .orig _ => by simp [rawSatBeq]
    | .univOrd _, .pat _ => by simp [rawSatBeq]
    | .univOrd _, .deep _ _ => by simp [rawSatBeq]
    | .pat _, .orig _ => by simp [rawSatBeq]
    | .pat _, .univOrd _ => by simp [rawSatBeq]
    | .pat _, .deep _ _ => by simp [rawSatBeq]
    | .deep _ _, .orig _ => by simp [rawSatBeq]
    | .deep _ _, .univOrd _ => by simp [rawSatBeq]
    | .deep _ _, .pat _ => by simp [rawSatBeq]

  /-- Exact characterization of `rawSatListBeq l1 l2 = true`. -/
  theorem rawSatListBeq_eq_true_iff {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      forall l1 l2 : List (RawSatState Sigma P Q), rawSatListBeq l1 l2 = true <-> l1 = l2
    | [], [] => by simp [rawSatListBeq]
    | [], _ :: _ => by simp [rawSatListBeq]
    | _ :: _, [] => by simp [rawSatListBeq]
    | s1 :: ss1, s2 :: ss2 => by
        simp only [rawSatListBeq, Bool.and_eq_true]
        rw [rawSatBeq_eq_true_iff s1 s2, rawSatListBeq_eq_true_iff ss1 ss2]
        exact Iff.intro (fun h => by rw [h.1, h.2]) (fun h => by injection h with hs hss; exact And.intro hs hss)

  /-- Exact characterization of `rawSatListListBeq ls1 ls2 = true`. -/
  theorem rawSatListListBeq_eq_true_iff {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
      forall ls1 ls2 : List (List (RawSatState Sigma P Q)), rawSatListListBeq ls1 ls2 = true <-> ls1 = ls2
    | [], [] => by simp [rawSatListListBeq]
    | [], _ :: _ => by simp [rawSatListListBeq]
    | _ :: _, [] => by simp [rawSatListListBeq]
    | l1 :: ls1, l2 :: ls2 => by
        simp only [rawSatListListBeq, Bool.and_eq_true]
        rw [rawSatListBeq_eq_true_iff l1 l2, rawSatListListBeq_eq_true_iff ls1 ls2]
        exact Iff.intro (fun h => by rw [h.1, h.2]) (fun h => by injection h with hl hls; exact And.intro hl hls)
end

/-- Decidable equality instance on `RawSatState`. -/
instance instDecidableEqRawSatState {Sigma P Q : Type} [DecidableEq Sigma] [DecidableEq Q] :
    DecidableEq (RawSatState Sigma P Q) :=
  fun s1 s2 =>
    match h : rawSatBeq s1 s2 with
    | true => isTrue ((rawSatBeq_eq_true_iff s1 s2).mp h)
    | false => isFalse (fun heq => by have ht := (rawSatBeq_eq_true_iff s1 s2).mpr heq; rw [h] at ht; cases ht)

/-- Order of a rule's inner lookahead root (or rule root for shallow rules). -/
def lhsLookOrder {Sigma : Type} (sym : OrdSym Sigma) : RuleLHS Sigma -> Nat
  | .shallow root _ => sym.ord root
  | .deep _ _ lookRoot _ _ => sym.ord lookRoot

/-- Order assigned to a `RawSatState` relative to `sys` and `A`. -/
def rawSatOrd {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    RawSatState Sigma P Q -> Nat
  | .orig q => A.stateOrd q
  | .univOrd m => m
  | .pat t => termOrder sys.sym t
  | .deep ruleIdx _ =>
      match sys.rules[ruleIdx]? with
      | some rl => lhsLookOrder sys.sym rl.lhs
      | none => 0

/-- Outer argument list of a rule left-hand side (`args` for shallow, `leftArgs ++ rightArgs` for deep). -/
def RuleLHS.outerArgs {Sigma : Type} : RuleLHS Sigma -> List (Term Sigma OVar)
  | .shallow _ args => args
  | .deep _ leftArgs _ _ rightArgs => leftArgs ++ rightArgs

/-- Inner lookahead arguments of a rule left-hand side (`[]` for shallow rules). -/
def RuleLHS.lookArgsList {Sigma : Type} : RuleLHS Sigma -> List (Term Sigma OVar)
  | .shallow _ _ => []
  | .deep _ _ _ lookArgs _ => lookArgs

/-- Fixed saturation state set for an `r`-ground term `u`: `[.univOrd x.order]` on variables,
    `[.pat u]` on compound terms. -/
def relGroundStateSet {Sigma P Q : Type} : Term Sigma OVar -> List (RawSatState Sigma P Q)
  | .var x => [.univOrd x.order]
  | .app a ts => [.pat (.app a ts)]

/-- Every state in `relGroundStateSet u` has order `termOrder sym u`. -/
theorem relGroundStateSet_ord {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall u : Term Sigma OVar, forall s : RawSatState Sigma P Q,
      Membership.mem (relGroundStateSet u) s -> rawSatOrd sys A s = termOrder sys.sym u
  | .var _, _, h => by simp only [relGroundStateSet, List.mem_singleton] at h; subst h; rfl
  | .app _ _, _, h => by simp only [relGroundStateSet, List.mem_singleton] at h; subst h; rfl

/-- Collect all non-variable subterms appearing inside rule left-hand sides of `sys`. -/
def lhsPatSubterms {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) : List (Term Sigma OVar) :=
  listDedup ((sys.rules.flatMap (fun rl => termSubterms rl.lhs.toTerm)).filter (fun t => !t.isVar))

/-- Every non-variable subterm of any rule LHS in `sys` lies in `lhsPatSubterms sys`. -/
theorem mem_lhsPatSubterms_of_subterm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {v : Term Sigma OVar} (hsub : Subterm rl.lhs.toTerm v) (hnv : (!v.isVar) = true) :
    Membership.mem (lhsPatSubterms sys) v := by
  unfold lhsPatSubterms; rw [mem_listDedup_iff]
  exact List.mem_filter.mpr (And.intro (List.mem_flatMap.mpr (Exists.intro rl (And.intro hrl
    ((mem_termSubterms_iff_subterm rl.lhs.toTerm v).mpr hsub)))) hnv)

/-- Every member of `lhsPatSubterms sys` is a non-variable subterm of some rule LHS in `sys`. -/
theorem lhsPatSubterms_prop {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {v : Term Sigma OVar} (hv : Membership.mem (lhsPatSubterms sys) v) :
    (!v.isVar) = true /\
    Exists (fun rl : AOTPSRule sys.sym P => Membership.mem sys.rules rl /\ Subterm rl.lhs.toTerm v) := by
  unfold lhsPatSubterms at hv; rw [mem_listDedup_iff] at hv
  have hfl := List.mem_filter.mp hv
  match List.mem_flatMap.mp hfl.1 with
  | Exists.intro rl (And.intro hrl hsub) =>
      exact And.intro hfl.2 (Exists.intro rl (And.intro hrl ((mem_termSubterms_iff_subterm rl.lhs.toTerm v).mp hsub)))

/-- Every subterm of a well-arity term is well-arity. -/
theorem wellArity_of_subterm {F V : Type} {rank : F -> Nat} :
    forall {s t : Term F V}, s.WellArity rank -> Subterm s t -> t.WellArity rank
  | s, t, hwa, hsub => by
      match hsub with
      | Exists.intro c hc =>
          subst hc
          induction c with
          | hole => exact hwa
          | app a ls c rs ih =>
              cases hwa with
              | app _ hmem =>
                  exact ih (hmem _ (by simp)) (Exists.intro _ rfl)

/-- Every member of `lhsPatSubterms sys` is well-arity, linear, non-variable, and bounded by `sys.orderBound`. -/
theorem lhsPatSubterms_wf {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {v : Term Sigma OVar} (hv : Membership.mem (lhsPatSubterms sys) v) :
    v.WellArity sys.sym.rank /\ IsLinearTerm v /\ (!v.isVar) = true /\ termOrder sys.sym v <= sys.orderBound := by
  match lhsPatSubterms_prop sys hv with
  | And.intro hnv (Exists.intro rl (And.intro hrl hsub)) =>
      have hwf := sys.rules_wf rl hrl
      refine And.intro (wellArity_of_subterm hwf.1 hsub) (And.intro (isLinearTerm_of_subterm hwf.2.2.1 hsub)
        (And.intro hnv ?_))
      cases v with
      | var _ => simp [Term.isVar] at hnv
      | app c _ => exact sys.sym_order_le c

/-- Wait-free indexed rule table helper: return `(i, xs[i])` for `i < xs.length`. -/
def indexedRulesAux {alpha : Type} (offset : Nat) : List alpha -> List (Prod Nat alpha)
  | [] => []
  | r :: rs => (offset, r) :: indexedRulesAux (offset + 1) rs

/-- Exact characterization of membership in `indexedRulesAux offset xs`. -/
theorem mem_indexedRulesAux_iff {alpha : Type} :
    forall (offset : Nat) (xs : List alpha) (i : Nat) (r : alpha),
      Membership.mem (indexedRulesAux offset xs) (i, r) <->
      Exists (fun k : Nat => Exists (fun hk : k < xs.length => i = offset + k /\ xs[k]'hk = r))
  | _, [], _, _ => by
      simp only [indexedRulesAux, List.not_mem_nil, false_iff]
      intro h; match h with | Exists.intro k (Exists.intro hk _) => exact Nat.not_lt_zero k hk
  | offset, r0 :: rs, i, r => by
      simp only [indexedRulesAux, List.mem_cons, Prod.mk.injEq]
      constructor
      . intro h; cases h with
        | inl heq => exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ rs.length)
            (And.intro heq.1 heq.2.symm))
        | inr htl =>
            match (mem_indexedRulesAux_iff (offset + 1) rs i r).mp htl with
            | Exists.intro k (Exists.intro hk (And.intro hi hr)) =>
                exact Exists.intro (k + 1) (Exists.intro (Nat.succ_lt_succ hk)
                  (And.intro (by rw [hi, Nat.add_assoc, Nat.add_comm 1 k]) hr))
      . intro h; match h with
        | Exists.intro k (Exists.intro hk (And.intro hi hr)) =>
            cases k with
            | zero => exact Or.inl (And.intro hi hr.symm)
            | succ k' =>
                refine Or.inr ((mem_indexedRulesAux_iff (offset + 1) rs i r).mpr ?_)
                exact Exists.intro k' (Exists.intro (Nat.lt_of_succ_lt_succ hk)
                  (And.intro (by rw [hi, Nat.add_assoc, Nat.add_comm 1 k']) hr))

/-- All rules in `sys` paired with their rule index `i < sys.rules.length`. -/
def indexedRules {Sigma P : Type} (sys : AOTPS Sigma P) : List (Prod Nat (AOTPSRule sys.sym P)) :=
  indexedRulesAux 0 sys.rules

/-- Membership in `indexedRules sys` holds iff `(i, rl)` sits at index `i` in `sys.rules`. -/
theorem mem_indexedRules_iff {Sigma P : Type} (sys : AOTPS Sigma P) (i : Nat) (rl : AOTPSRule sys.sym P) :
    Membership.mem (indexedRules sys) (i, rl) <->
    Exists (fun hi : i < sys.rules.length => sys.rules[i]'hi = rl) := by
  unfold indexedRules; rw [mem_indexedRulesAux_iff]
  exact Iff.intro
    (fun h => match h with
      | Exists.intro k (Exists.intro hk (And.intro hi hr)) =>
          by simp only [Nat.zero_add] at hi; subst hi; exact Exists.intro hk hr)
    (fun h => match h with
      | Exists.intro hi hr => Exists.intro i (Exists.intro hi (And.intro (Nat.zero_add i).symm hr)))

/-- Candidate outer-argument state-set lists for a deep rule given higher-order state pool `prev`. -/
def deepOuterArgCands {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (prev : List (RawSatState Sigma P Q)) (rl : AOTPSRule sys.sym P) :
    List (List (List (RawSatState Sigma P Q))) :=
  rl.lhs.outerArgs.map (fun u =>
    if relGroundB u rl.rhs then [relGroundStateSet u]
    else match u with
      | .var x => satAllSubsets (prev.filter (fun s => rawSatOrd sys A s == x.order))
      | .app a ts => [relGroundStateSet (.app a ts)])

/-- Maximum state order across `sys.orderBound` and states appearing in `A` (`FinAlpha Q`). -/
def satMaxOrd {Sigma P Q : Type} [FinAlpha Q] (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat :=
  Nat.max sys.orderBound ((FinAlpha.univ : List Q).foldl (fun acc q => Nat.max acc (A.stateOrd q)) 0)

/-- Fold maximum helper bounded below by accumulator. -/
private theorem foldl_max_ge {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (acc : Nat), acc <= xs.foldl (fun a x => Nat.max a (f x)) acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc =>
      Nat.le_trans (Nat.le_max_left acc (f x)) (foldl_max_ge f xs (Nat.max acc (f x)))

/-- Every element in `xs` has `f a <= xs.foldl (max) acc`. -/
private theorem le_foldl_max {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (acc : Nat) (a : alpha),
      Membership.mem xs a -> f a <= xs.foldl (fun m x => Nat.max m (f x)) acc
  | [], _, _, ha => False.elim (List.not_mem_nil ha)
  | x :: xs, acc, a, ha => by
      cases List.mem_cons.mp ha with
      | inl heq => subst heq; exact Nat.le_trans (Nat.le_max_right acc (f a)) (foldl_max_ge f xs _)
      | inr htl => exact le_foldl_max f xs _ a htl

/-- Every `q : Q` has `A.stateOrd q <= satMaxOrd sys A`. -/
theorem stateOrd_le_satMaxOrd {Sigma P Q : Type} [FinAlpha Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (q : Q) :
    A.stateOrd q <= satMaxOrd sys A :=
  Nat.le_trans (le_foldl_max A.stateOrd FinAlpha.univ 0 q (FinAlpha.mem_univ q)) (Nat.le_max_right _ _)

/-- Saturation states of exact order `satMaxOrd sys A - gap`, stratified by descending order. -/
def satRawLayer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) : List (RawSatState Sigma P Q) :=
  let ord := satMaxOrd sys A - gap
  let origs := (FinAlpha.univ : List Q).filterMap (fun q =>
    if A.stateOrd q == ord then some (.orig q) else none)
  let univs := if ord <= sys.orderBound then [.univOrd ord] else []
  let pats := (lhsPatSubterms sys).filterMap (fun v =>
    if termOrder sys.sym v == ord then some (.pat v) else none)
  let deeps := (indexedRules sys).flatMap (fun pair =>
    match pair.2.lhs with
    | .shallow _ _ => []
    | .deep _ _ lookRoot _ _ =>
        if sys.sym.ord lookRoot == ord then
          (listProd (deepOuterArgCands sys A prev pair.2)).map (fun args => .deep pair.1 args)
        else [])
  listDedup (origs ++ univs ++ pats ++ deeps)

/-- Monotone stratified prefix of saturation states of order `>= satMaxOrd sys A - gap`. -/
def satRawPrefix {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat -> List (RawSatState Sigma P Q)
  | 0 => satRawLayer sys A 0 []
  | gap + 1 =>
      let prev := satRawPrefix sys A gap
      prev ++ satRawLayer sys A (gap + 1) prev

/-- Higher-order prefix pool passed into `satRawLayer sys A gap`. -/
def satRawLayerPrev {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat -> List (RawSatState Sigma P Q)
  | 0 => []
  | gap + 1 => satRawPrefix sys A gap

/-- Every element in `satRawLayer sys A gap (satRawLayerPrev sys A gap)` lies in `satRawPrefix sys A gap`. -/
theorem mem_satRawPrefix_of_mem_layer {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (gap : Nat) (s : RawSatState Sigma P Q),
      Membership.mem (satRawLayer sys A gap (satRawLayerPrev sys A gap)) s ->
      Membership.mem (satRawPrefix sys A gap) s
  | 0, _, h => h
  | _ + 1, _, h => List.mem_append_right _ h

/-- Full duplicate-free raw saturation state universe covering all orders `0 .. satMaxOrd sys A`. -/
def satRawUniv {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (RawSatState Sigma P Q) :=
  satRawPrefix sys A (satMaxOrd sys A)

/-- Every state in `satRawLayer sys A gap prev` has exact order `satMaxOrd sys A - gap`. -/
theorem satRawLayer_ord {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (gap : Nat) (prev : List (RawSatState Sigma P Q)) :
    forall s : RawSatState Sigma P Q, Membership.mem (satRawLayer sys A gap prev) s ->
      rawSatOrd sys A s = satMaxOrd sys A - gap := by
  intro s hs; unfold satRawLayer at hs; rw [mem_listDedup_iff] at hs
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hs
  cases hs with
  | inl h1 =>
      cases h1 with
      | inl h2 =>
          cases h2 with
          | inl hOrig => match hOrig with
            | Exists.intro q (And.intro _ hq) =>
                cases heq : (A.stateOrd q == satMaxOrd sys A - gap) with
                | false => rw [heq] at hq; simp at hq
                | true =>
                    rw [heq] at hq; simp only [ite_true, Option.some.injEq] at hq; subst hq
                    exact beq_iff_eq.mp heq
          | inr hUniv =>
              split at hUniv <;> first | (simp only [List.mem_singleton] at hUniv; subst hUniv; rfl) | cases hUniv
      | inr hPat => match hPat with
        | Exists.intro v (And.intro _ hv) =>
            cases heq : (termOrder sys.sym v == satMaxOrd sys A - gap) with
            | false => rw [heq] at hv; simp at hv
            | true => rw [heq] at hv; simp only [ite_true, Option.some.injEq] at hv; subst hv; exact beq_iff_eq.mp heq
  | inr hDeep =>
      match hDeep with
      | Exists.intro pair (And.intro hmem hrest) =>
          cases pair with | mk idx rl =>
          have hget := (mem_indexedRules_iff sys idx rl).mp hmem
          match hget with
          | Exists.intro hi hrlEq =>
              cases hlhs : rl.lhs with
              | shallow _ _ => rw [hlhs] at hrest; simp at hrest
              | deep a la b lka ra =>
                  rw [hlhs] at hrest; dsimp only at hrest
                  split at hrest
                  next hord =>
                      rw [List.mem_map] at hrest
                      match hrest with
                      | Exists.intro args (And.intro _ hsEq) =>
                          subst hsEq; simp only [rawSatOrd]
                          have hsome : sys.rules[idx]? = some rl :=
                            (List.getElem?_eq_getElem hi).trans (congrArg some hrlEq)
                          rw [hsome]; dsimp only; rw [hlhs]; simp only [lhsLookOrder]; exact beq_iff_eq.mp hord
                  next => cases hrest

/-- Membership in `satRawPrefix sys A gap` implies `satMaxOrd sys A - gap <= rawSatOrd sys A s`
    and `rawSatOrd sys A s <= satMaxOrd sys A`. -/
theorem satRawPrefix_ord_bounds {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (gap : Nat) (s : RawSatState Sigma P Q),
      Membership.mem (satRawPrefix sys A gap) s ->
      satMaxOrd sys A - gap <= rawSatOrd sys A s /\ rawSatOrd sys A s <= satMaxOrd sys A
  | 0, s, hs => by
      have hord := satRawLayer_ord sys A 0 [] s hs; rw [hord]; exact And.intro (Nat.le_refl _) (Nat.sub_le _ _)
  | gap + 1, s, hs => by
      simp only [satRawPrefix, List.mem_append] at hs
      cases hs with
      | inl hp =>
          have hprev := satRawPrefix_ord_bounds sys A gap s hp
          exact And.intro (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ gap) _) hprev.1) hprev.2
      | inr hl =>
          have hord := satRawLayer_ord sys A (gap + 1) _ s hl; rw [hord]
          exact And.intro (Nat.le_refl _) (Nat.sub_le _ _)

/-- `satRawPrefix sys A gap` is duplicate-free when `gap <= satMaxOrd sys A`. -/
theorem nodup_satRawPrefix {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall gap : Nat, gap <= satMaxOrd sys A -> (satRawPrefix sys A gap).Nodup
  | 0, _ => nodup_listDedup _
  | gap + 1, hle => by
      simp only [satRawPrefix]
      refine List.nodup_append.mpr (And.intro (nodup_satRawPrefix sys A gap (Nat.le_of_succ_le hle))
        (And.intro (nodup_listDedup _) (fun a ha b hb heq => ?_)))
      subst heq
      have hprev := (satRawPrefix_ord_bounds sys A gap a ha).1
      have hcur := satRawLayer_ord sys A (gap + 1) _ a hb
      rw [hcur] at hprev
      have hsub : satMaxOrd sys A - (gap + 1) < satMaxOrd sys A - gap := by
        rw [<- Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hle)) Nat.zero_lt_one
      exact Nat.not_lt_of_le hprev hsub

/-- Every element in `satRawPrefix sys A g1` also appears in `satRawPrefix sys A g2` when `g1 <= g2`. -/
theorem satRawPrefix_mono {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall {g1 g2 : Nat}, g1 <= g2 ->
      SetSub (satRawPrefix sys A g1) (satRawPrefix sys A g2)
  | g1, 0, hle, s, hs => by rw [Nat.eq_zero_of_le_zero hle] at hs; exact hs
  | g1, g2 + 1, hle, s, hs => by
      cases Nat.eq_or_lt_of_le hle with
      | inl heq => rw [<- heq]; exact hs
      | inr hlt =>
          exact List.mem_append_left _ (satRawPrefix_mono sys A (Nat.le_of_lt_succ hlt) s hs)

/-- Filtering `satRawUniv` for order `ord > satMaxOrd sys A - (g + 1)` coincides with filtering
    `satRawPrefix sys A g`. -/
theorem filter_satRawPrefix_eq_univ {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (g k ord : Nat), g <= k -> k <= satMaxOrd sys A -> satMaxOrd sys A - g <= ord ->
      (satRawPrefix sys A k).filter (fun s => rawSatOrd sys A s == ord) =
      (satRawPrefix sys A g).filter (fun s => rawSatOrd sys A s == ord)
  | g, 0, ord, hgk, _, _ => by rw [Nat.eq_zero_of_le_zero hgk]
  | g, k + 1, ord, hgk, hkm, hord => by
      cases Nat.eq_or_lt_of_le hgk with
      | inl heq => rw [<- heq]
      | inr hlt =>
          have hgk' : g <= k := Nat.le_of_lt_succ hlt
          simp only [satRawPrefix, List.filter_append]
          have hnil : (satRawLayer sys A (k + 1) (satRawPrefix sys A k)).filter
              (fun s => rawSatOrd sys A s == ord) = [] := by
            refine filter_eq_nil_of_forall (fun s => rawSatOrd sys A s == ord) _ (fun s hs => ?_)
            cases hbeq : (rawSatOrd sys A s == ord) with
            | false => rfl
            | true =>
                have hlayer := satRawLayer_ord sys A (k + 1) (satRawPrefix sys A k) s hs
                have heq : rawSatOrd sys A s = ord := beq_iff_eq.mp hbeq
                rw [hlayer] at heq
                have h1 : satMaxOrd sys A - (k + 1) < satMaxOrd sys A - k := by
                  rw [<- Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt hkm) Nat.zero_lt_one
                have h2 : satMaxOrd sys A - k <= ord := Nat.le_trans (Nat.sub_le_sub_left hgk' _) hord
                exact False.elim (Nat.not_lt_of_le (by rw [heq]; exact h2) h1)
          rw [hnil, List.append_nil]
          exact filter_satRawPrefix_eq_univ sys A g k ord hgk' (Nat.le_of_succ_le hkm) hord

/-- Subtype of raw saturation states belonging to the finite stratified universe `satRawUniv sys A`. -/
def SatState {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Type :=
  { s : RawSatState Sigma P Q // (satRawUniv sys A).contains s = true }

/-- Extensionality for `SatState`. -/
theorem SatState.ext {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {s1 s2 : SatState sys A}
    (h : s1.1 = s2.1) : s1 = s2 :=
  Subtype.ext h

/-- Decidable equality on `SatState`. -/
instance instDecidableEqSatState {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : DecidableEq (SatState sys A) :=
  fun s1 s2 =>
    match decEq s1.1 s2.1 with
    | isTrue h => isTrue (Subtype.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))

/-- Canonical duplicate-free enumeration helper for `satStateAllList`. -/
def satStateAllListGo {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall xs : List (RawSatState Sigma P Q),
      (forall s, Membership.mem xs s -> (satRawUniv sys A).contains s = true) -> List (SatState sys A)
  | [], _ => []
  | s :: xs, h =>
      Subtype.mk s (h s (List.mem_cons_self ..)) ::
        satStateAllListGo sys A xs (fun u hu => h u (List.mem_cons_of_mem s hu))

/-- Canonical duplicate-free enumeration of all `SatState sys A` values. -/
def satStateAllList {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (SatState sys A) :=
  satStateAllListGo sys A (satRawUniv sys A) (fun _ hs => List.contains_iff_mem.mpr hs)

/-- Projecting `Subtype.val` across `satStateAllListGo` recovers the input raw state list. -/
theorem satStateAllListGo_map_val {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (xs : List (RawSatState Sigma P Q))
      (h : forall s, Membership.mem xs s -> (satRawUniv sys A).contains s = true),
      (satStateAllListGo sys A xs h).map Subtype.val = xs
  | [], _ => rfl
  | s :: xs, h => by
      dsimp only [satStateAllListGo]
      exact congrArg (List.cons s) (satStateAllListGo_map_val sys A xs _)

/-- Injectivity of `f` reflects `List.Nodup` across `List.map f`. -/
private theorem nodup_of_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) :
    forall {xs : List alpha}, (xs.map f).Nodup -> xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hcons := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro (fun hmem => ?_) (nodup_of_map_inj hinj hcons.2))
      exact hcons.1 (List.mem_map.mpr (Exists.intro x (And.intro hmem rfl)))

/-- Projecting `Subtype.val` across `satStateAllList sys A` yields `satRawUniv sys A`. -/
theorem satStateAllList_map_val {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satStateAllList sys A).map Subtype.val = satRawUniv sys A :=
  satStateAllListGo_map_val sys A (satRawUniv sys A) _

/-- Membership helper for `satStateAllListGo`. -/
private theorem mem_satStateAllListGo {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall (xs : List (RawSatState Sigma P Q))
      (h : forall u, Membership.mem xs u -> (satRawUniv sys A).contains u = true)
      (s : SatState sys A),
      Membership.mem xs s.1 -> Membership.mem (satStateAllListGo sys A xs h) s
  | [], _, _, hs => False.elim (List.not_mem_nil hs)
  | x :: xs, h, s, hs => by
      cases List.mem_cons.mp hs with
      | inl heq =>
          cases s with | mk sv sh =>
          simp only at heq; subst heq; exact List.mem_cons_self ..
      | inr htl => exact List.mem_cons_of_mem _ (mem_satStateAllListGo sys A xs _ s htl)

/-- Every `SatState sys A` belongs to `satStateAllList sys A`. -/
theorem mem_satStateAllList {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (s : SatState sys A) :
    Membership.mem (satStateAllList sys A) s :=
  mem_satStateAllListGo sys A (satRawUniv sys A) _ s (List.contains_iff_mem.mp s.2)

/-- `satStateAllList sys A` is duplicate-free. -/
theorem nodup_satStateAllList {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satStateAllList sys A).Nodup := by
  have hnd : ((satStateAllList sys A).map Subtype.val).Nodup := by
    rw [satStateAllList_map_val]; exact nodup_satRawPrefix sys A (satMaxOrd sys A) (Nat.le_refl _)
  exact nodup_of_map_inj (fun _ _ => Subtype.ext) hnd

/-- `FinAlpha` instance on `SatState sys A`. -/
instance instFinAlphaSatState {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : FinAlpha (SatState sys A) where
  univ := satStateAllList sys A
  mem_univ := mem_satStateAllList sys A
  nodup_univ := nodup_satStateAllList sys A

/-- Order of a `SatState`. -/
def satStateOrd {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (s : SatState sys A) : Nat :=
  rawSatOrd sys A s.1

/-- Every `SatState` has order bounded by `satMaxOrd sys A`. -/
theorem satStateOrd_le_satMaxOrd {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (s : SatState sys A) :
    satStateOrd sys A s <= satMaxOrd sys A :=
  (satRawPrefix_ord_bounds sys A (satMaxOrd sys A) s.1 (List.contains_iff_mem.mp s.2)).2

/-- Lift an original state `q : Q` into `SatState sys A`. -/
def origSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (q : Q) : SatState sys A :=
  Subtype.mk (.orig q) (List.contains_iff_mem.mpr (by
    have hle := stateOrd_le_satMaxOrd sys A q
    have hgap : satMaxOrd sys A - A.stateOrd q <= satMaxOrd sys A := Nat.sub_le _ _
    refine satRawPrefix_mono sys A hgap (.orig q) (mem_satRawPrefix_of_mem_layer sys A _ _ ?_)
    unfold satRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_filterMap]
    exact Exists.intro q (And.intro (FinAlpha.mem_univ q) (by simp only [beq_self_eq_true, ite_true]))))

/-- Order of `origSat sys A q` equals `A.stateOrd q`. -/
theorem satStateOrd_origSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (q : Q) :
    satStateOrd sys A (origSat sys A q) = A.stateOrd q := rfl

/-- `origSat sys A` is injective. -/
theorem origSat_inj {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {q1 q2 : Q}
    (h : origSat sys A q1 = origSat sys A q2) : q1 = q2 := by
  have hv := congrArg Subtype.val h; cases hv; rfl

/-- Lift an order-universal state `univOrd m` into `SatState sys A` for `m <= sys.orderBound`. -/
def univOrdSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (m : Nat) (hm : m <= sys.orderBound) :
    SatState sys A :=
  Subtype.mk (.univOrd m) (List.contains_iff_mem.mpr (by
    have hle : m <= satMaxOrd sys A := Nat.le_trans hm (Nat.le_max_left _ _)
    have hgap : satMaxOrd sys A - m <= satMaxOrd sys A := Nat.sub_le _ _
    refine satRawPrefix_mono sys A hgap (.univOrd m) (mem_satRawPrefix_of_mem_layer sys A _ _ ?_)
    unfold satRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp [hm]))

/-- Order of `univOrdSat sys A m hm` equals `m`. -/
theorem satStateOrd_univOrdSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (m : Nat) (hm : m <= sys.orderBound) :
    satStateOrd sys A (univOrdSat sys A m hm) = m := rfl

/-- Lift a non-variable LHS pattern subterm `v in lhsPatSubterms sys` into `SatState sys A`. -/
def patSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (v : Term Sigma OVar)
    (hv : Membership.mem (lhsPatSubterms sys) v) : SatState sys A :=
  Subtype.mk (.pat v) (List.contains_iff_mem.mpr (by
    have hle : termOrder sys.sym v <= satMaxOrd sys A :=
      Nat.le_trans (lhsPatSubterms_wf sys hv).2.2.2 (Nat.le_max_left _ _)
    have hgap : satMaxOrd sys A - termOrder sys.sym v <= satMaxOrd sys A := Nat.sub_le _ _
    refine satRawPrefix_mono sys A hgap (.pat v) (mem_satRawPrefix_of_mem_layer sys A _ _ ?_)
    unfold satRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hle]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [List.mem_filterMap]
    exact Exists.intro v (And.intro hv (by simp only [beq_self_eq_true, ite_true]))))

/-- Order of `patSat sys A v hv` equals `termOrder sys.sym v`. -/
theorem satStateOrd_patSat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (v : Term Sigma OVar)
    (hv : Membership.mem (lhsPatSubterms sys) v) :
    satStateOrd sys A (patSat sys A v hv) = termOrder sys.sym v := rfl

/-- Lift a raw saturation state into `Option (SatState sys A)` by checking `satRawUniv` membership. -/
def mkSatStateOpt {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (s : RawSatState Sigma P Q) : Option (SatState sys A) :=
  if hs : (satRawUniv sys A).contains s = true then some (Subtype.mk s hs) else none

/-- When `s` lies in `satRawUniv sys A`, `mkSatStateOpt` returns `some (Subtype.mk s _)`. -/
theorem mkSatStateOpt_of_mem {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) {s : RawSatState Sigma P Q}
    (hs : Membership.mem (satRawUniv sys A) s) :
    Exists (fun hct : (satRawUniv sys A).contains s = true =>
      mkSatStateOpt sys A s = some (Subtype.mk s hct)) := by
  have hct : (satRawUniv sys A).contains s = true := List.contains_iff_mem.mpr hs
  exact Exists.intro hct (by dsimp only [mkSatStateOpt]; rw [dite_eq_left hct]; rfl)

/-- Canonical `B_0` child state set for a subterm `w` of a pattern in `lhsPatSubterms sys`. -/
def patChildSet {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Term Sigma OVar -> List (SatState sys A)
  | .var x => if hx : x.order <= sys.orderBound then [univOrdSat sys A x.order hx] else []
  | .app c cs =>
      if hc : (lhsPatSubterms sys).contains (.app c cs) = true then
        [patSat sys A (.app c cs) (List.contains_iff_mem.mp hc)]
      else []

/-- Original transitions of `A` lifted into `SatState sys A`. -/
def satOrigTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (ATATrans Sigma (SatState sys A)) :=
  A.trans.map (fun tr =>
    { state := origSat sys A tr.state
      sym := tr.sym
      children := tr.children.map (List.map (origSat sys A)) })

/-- Universal order transitions `p_m --b--> []^{rank(b)}` in `Delta_0`. -/
def satUnivTrans {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (ATATrans Sigma (SatState sys A)) :=
  (List.range (sys.orderBound + 1)).flatMap (fun m =>
    if hm : m <= sys.orderBound then
      ((FinAlpha.univ : List Sigma).filter (fun b => sys.sym.ord b == m)).map (fun b =>
        { state := univOrdSat sys A m hm
          sym := b
          children := List.replicate (sys.sym.rank b) [] })
    else [])

/-- Pattern subterm transitions `p^{c(cs)} --c--> patChildSet cs` in `Delta_0`. -/
def satPatTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (ATATrans Sigma (SatState sys A)) :=
  (lhsPatSubterms sys).filterMap (fun v =>
    match v with
    | .var _ => none
    | .app c cs =>
        if hv : (lhsPatSubterms sys).contains (.app c cs) = true then
          some { state := patSat sys A (.app c cs) (List.contains_iff_mem.mp hv)
                 sym := c
                 children := cs.map (patChildSet sys A) }
        else none)

/-- Arity well-formedness of every transition in `satOrigTrans ++ satUnivTrans ++ satPatTrans`. -/
theorem satAut0_trans_arity {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satOrigTrans sys A ++ satUnivTrans sys A ++ satPatTrans sys A) tr ->
      tr.children.length = sys.sym.rank tr.sym := by
  intro tr htr
  simp only [List.mem_append] at htr
  cases htr with
  | inl h12 =>
      cases h12 with
      | inl hOrig =>
          simp only [satOrigTrans, List.mem_map] at hOrig
          match hOrig with
          | Exists.intro tr0 (And.intro htr0 heq) =>
              subst heq; simp only [List.length_map]; exact A.trans_arity tr0 htr0
      | inr hUniv =>
          simp only [satUnivTrans, List.mem_flatMap] at hUniv
          match hUniv with
          | Exists.intro m (And.intro _ hm) =>
              split at hm
              . rw [List.mem_map] at hm
                match hm with
                | Exists.intro b (And.intro _ htrEq) =>
                    subst htrEq; simp [List.length_replicate]
              . cases hm
  | inr hPat =>
      simp only [satPatTrans, List.mem_filterMap] at hPat
      match hPat with
      | Exists.intro v (And.intro _ hv) =>
          cases v with
          | var _ => simp at hv
          | app c cs =>
              dsimp only at hv; split at hv
              next hct =>
                  injection hv with htrEq
                  subst htrEq; simp only [List.length_map]
                  have hwa := (lhsPatSubterms_wf sys (List.contains_iff_mem.mp hct)).1
                  cases hwa with | app hlen _ => exact hlen
              next => cases hv

/-- Order consistency of every transition in `satOrigTrans ++ satUnivTrans ++ satPatTrans`. -/
theorem satAut0_trans_ordered {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satOrigTrans sys A ++ satUnivTrans sys A ++ satPatTrans sys A) tr ->
      satStateOrd sys A tr.state = sys.sym.ord tr.sym := by
  intro tr htr
  simp only [List.mem_append] at htr
  cases htr with
  | inl h12 =>
      cases h12 with
      | inl hOrig =>
          simp only [satOrigTrans, List.mem_map] at hOrig
          match hOrig with
          | Exists.intro tr0 (And.intro htr0 heq) =>
              subst heq; exact A.trans_ordered tr0 htr0
      | inr hUniv =>
          simp only [satUnivTrans, List.mem_flatMap] at hUniv
          match hUniv with
          | Exists.intro m (And.intro _ hm) =>
              split at hm
              . rw [List.mem_map] at hm
                match hm with
                | Exists.intro b (And.intro hb htrEq) =>
                    subst htrEq; simp only [List.mem_filter, beq_iff_eq] at hb
                    exact hb.2.symm
              . cases hm
  | inr hPat =>
      simp only [satPatTrans, List.mem_filterMap] at hPat
      match hPat with
      | Exists.intro v (And.intro _ hv) =>
          cases v with
          | var _ => simp at hv
          | app c cs =>
              dsimp only at hv; split at hv
              next =>
                  injection hv with htrEq
                  subst htrEq; rfl
              next => cases hv

/-- Initial saturation automaton `B_0 = <Sigma, Q', Delta union Delta_0>`. -/
def satAut0 {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : AltTreeAutomaton sys.sym (SatState sys A) where
  stateOrd := satStateOrd sys A
  trans := satOrigTrans sys A ++ satUnivTrans sys A ++ satPatTrans sys A
  trans_arity := satAut0_trans_arity sys A
  trans_ordered := satAut0_trans_ordered sys A

/-- Helper lifting `ListRel` of chosen transitions across `SetSub A.trans B.trans`. -/
private theorem listRel_trans_sub {Sigma Q : Type} {sym : OrdSym Sigma} {A B : AltTreeAutomaton sym Q}
    (hsub : SetSub A.trans B.trans) (a : Sigma) :
    forall {ps : List Q} {chosen : List (ATATrans Sigma Q)},
      ListRel (fun p tr => Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) ps chosen ->
      ListRel (fun p tr => Membership.mem B.trans tr /\ tr.state = p /\ tr.sym = a) ps chosen
  | [], [], _ => ListRel.nil
  | _ :: _, _ :: _, .cons hhd htl =>
      ListRel.cons (And.intro (hsub _ hhd.1) hhd.2) (listRel_trans_sub hsub a htl)

/-- Helper lifting `ListRel (ValidRunTree A)` across `SetSub A.trans B.trans`. -/
private theorem listRel_validRunTree_sub {Sigma Q : Type} {sym : OrdSym Sigma}
    {A B : AltTreeAutomaton sym Q} :
    forall {rs : List (RunTree Q)} {ts : List (Term Sigma OVar)},
      (forall u, Membership.mem ts u -> forall rs', ValidRunTree A rs' u -> ValidRunTree B rs' u) ->
      ListRel (ValidRunTree A) rs ts -> ListRel (ValidRunTree B) rs ts
  | [], [], _, _ => ListRel.nil
  | _ :: _, _ :: _, hih, .cons hhd htl =>
      ListRel.cons (hih _ (List.mem_cons_self ..) _ hhd)
        (listRel_validRunTree_sub (fun u hu => hih u (List.mem_cons_of_mem _ hu)) htl)

/-- Adding valid transitions preserves `HasRun`. -/
theorem hasRun_of_trans_sub {Sigma Q : Type} {sym : OrdSym Sigma}
    {A B : AltTreeAutomaton sym Q} (hord : A.stateOrd = B.stateOrd)
    (hsub : SetSub A.trans B.trans) :
    forall {P : List Q} {t : Term Sigma OVar}, HasRun A P t -> HasRun B P t := by
  have hval : forall {t : Term Sigma OVar} {rt : RunTree Q},
      ValidRunTree A rt t -> ValidRunTree B rt t := by
    intro t; induction t using Term.ind with
    | hvar x =>
        intro rt hv; cases rt with
        | node _ _ => exact False.elim hv
        | leaf S => intro q hq; rw [<- hord]; exact hv q hq
    | happ a ts ih =>
        intro rt hv; cases rt with
        | leaf _ => exact False.elim hv
        | node S rs =>
            match (validRunTree_app_iff A S rs a ts).mp hv with
            | And.intro h1 (And.intro h2 (And.intro hstep hlist)) =>
                rw [validRunTree_app_iff]
                refine And.intro h1 (And.intro h2 (And.intro ?_ ?_))
                . match hstep with
                  | And.intro hsl (Exists.intro chosen (And.intro hrel hsets)) =>
                      exact And.intro hsl (Exists.intro chosen (And.intro (listRel_trans_sub hsub a hrel) hsets))
                . exact listRel_validRunTree_sub ih hlist
  intro P t hrun
  match hrun with
  | Exists.intro rt (And.intro hr hv) => exact Exists.intro rt (And.intro hr (hval hv))

/-- Lift a transition of `A` along `origSat sys A`. -/
private def liftOrigTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (tr : ATATrans Sigma Q) :
    ATATrans Sigma (SatState sys A) :=
  { state := origSat sys A tr.state
    sym := tr.sym
    children := tr.children.map (List.map (origSat sys A)) }

/-- Lift `ListRel` of chosen transitions of `A` along `origSat sys A` into `B`. -/
private theorem listRel_liftOrigTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hsub : SetSub (satOrigTrans sys A) B.trans) (a : Sigma) :
    forall {ps : List Q} {chosen : List (ATATrans Sigma Q)},
      ListRel (fun p tr => Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) ps chosen ->
      ListRel (fun p tr => Membership.mem B.trans tr /\ tr.state = p /\ tr.sym = a)
        (ps.map (origSat sys A)) (chosen.map (liftOrigTrans sys A))
  | [], [], _ => ListRel.nil
  | _ :: _, _ :: _, .cons hhd htl => by
      refine ListRel.cons (And.intro (hsub _ ?_) (And.intro ?_ hhd.2.2)) (listRel_liftOrigTrans hsub a htl)
      . simp only [satOrigTrans, List.mem_map]
        exact Exists.intro _ (And.intro hhd.1 rfl)
      . simp only [liftOrigTrans, hhd.2.1]

/-- Lifting a run of `A` along `origSat sys A` into any automaton containing `satOrigTrans sys A`. -/
theorem orig_lift_hasRun {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hord : B.stateOrd = satStateOrd sys A)
    (hsub : SetSub (satOrigTrans sys A) B.trans) :
    forall {t : Term Sigma OVar} {Ps : List Q},
      HasRun A Ps t -> HasRun B (Ps.map (origSat sys A)) t := by
  have hval : forall {t : Term Sigma OVar} {rt : RunTree Q},
      ValidRunTree A rt t ->
      Exists (fun rt' : RunTree (SatState sys A) =>
        rt'.root = rt.root.map (origSat sys A) /\ ValidRunTree B rt' t) := by
    intro t; induction t using Term.ind with
    | hvar x =>
        intro rt hv; cases rt with
        | node _ _ => exact False.elim hv
        | leaf S =>
            refine Exists.intro (.leaf (S.map (origSat sys A))) (And.intro rfl (fun s hs => ?_))
            rw [List.mem_map] at hs
            match hs with
            | Exists.intro q (And.intro hq heq) =>
                subst heq; rw [hord, satStateOrd_origSat]; exact hv q hq
    | happ a ts ih =>
        intro rt hv; cases rt with
        | leaf _ => exact False.elim hv
        | node S rs =>
            match (validRunTree_app_iff A S rs a ts).mp hv with
            | And.intro h1 (And.intro h2 (And.intro hstep hlist)) =>
                match hstep with
                | And.intro hsl (Exists.intro chosen (And.intro hrel hsets)) =>
                    have hbuild : forall (rs' : List (RunTree Q)) (ts' : List (Term Sigma OVar)),
                        (forall u, Membership.mem ts' u -> forall r, ValidRunTree A r u ->
                          Exists (fun r' => r'.root = r.root.map (origSat sys A) /\ ValidRunTree B r' u)) ->
                        ListRel (ValidRunTree A) rs' ts' ->
                        Exists (fun rsNew : List (RunTree (SatState sys A)) =>
                          rsNew.map RunTree.root = (rs'.map RunTree.root).map (List.map (origSat sys A)) /\
                          ListRel (ValidRunTree B) rsNew ts') := by
                      intro rs' ts' ihr hrel'
                      induction hrel' with
                      | nil => exact Exists.intro [] (And.intro rfl ListRel.nil)
                      | @cons r1 t1 rs1 ts1 hr1 hrest ih2 =>
                          match ihr t1 (List.mem_cons_self ..) r1 hr1,
                              ih2 (fun u hu => ihr u (List.mem_cons_of_mem t1 hu)) with
                          | Exists.intro r1' (And.intro hrm hrv), Exists.intro rs1' (And.intro hrsm hrsv) =>
                              exact Exists.intro (r1' :: rs1')
                                (And.intro (by simp [hrm, hrsm]) (ListRel.cons hrv hrsv))
                    match hbuild rs ts ih hlist with
                    | Exists.intro rsNew (And.intro hrsMap hrsVal) =>
                        refine Exists.intro (.node (S.map (origSat sys A)) rsNew) (And.intro rfl ?_)
                        rw [validRunTree_app_iff]
                        refine And.intro h1 (And.intro (by
                          rw [<- List.length_map RunTree.root, hrsMap, List.length_map, List.length_map]
                          exact h2)
                          (And.intro ?_ hrsVal))
                        refine And.intro (by
                          rw [hrsMap, List.length_map, List.length_map]
                          rw [List.length_map] at hsl; exact hsl) ?_
                        refine Exists.intro (chosen.map (liftOrigTrans sys A))
                          (And.intro (listRel_liftOrigTrans hsub a hrel) ?_)
                        intro j hj q'
                        rw [hrsMap, List.getD_eq_getElem?_getD, List.getElem?_map]
                        cases hget : (rs.map RunTree.root)[j]? with
                        | none =>
                            have hj' : Not (j < (rs.map RunTree.root).length) := by
                              intro hlt; rw [List.getElem?_eq_getElem hlt] at hget; cases hget
                            have hj'' : Not (j < sys.sym.rank a) := by rw [<- hsl]; exact hj'
                            exact False.elim (hj'' hj)
                        | some cs =>
                            simp only [Option.map_some, Option.getD_some, List.mem_map, List.mem_flatMap]
                            constructor
                            . intro hq'
                              match hq' with
                              | Exists.intro q (And.intro hq heqq) =>
                                  subst heqq
                                  have hq_cs : Membership.mem ((rs.map RunTree.root).getD j []) q := by
                                    rw [List.getD_eq_getElem?_getD, hget]; exact hq
                                  match List.mem_flatMap.mp ((hsets j hj q).mp hq_cs) with
                                  | Exists.intro tr (And.intro htrCh hqtr) =>
                                      refine Exists.intro (liftOrigTrans sys A tr)
                                        (And.intro (Exists.intro tr (And.intro htrCh rfl)) ?_)
                                      dsimp only [liftOrigTrans]
                                      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
                                      cases hgetTr : tr.children[j]? with
                                      | none => rw [List.getD_eq_getElem?_getD, hgetTr] at hqtr; cases hqtr
                                      | some ds =>
                                          simp only [Option.map_some, Option.getD_some, List.mem_map]
                                          rw [List.getD_eq_getElem?_getD, hgetTr] at hqtr
                                          exact Exists.intro q (And.intro hqtr rfl)
                            . intro hq'
                              match hq' with
                              | Exists.intro tr' (And.intro htr' hqtr') =>
                                  match htr' with
                                  | Exists.intro tr (And.intro htrCh heqTr) =>
                                      subst heqTr; dsimp only [liftOrigTrans] at hqtr'
                                      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hqtr'
                                      cases hgetTr : tr.children[j]? with
                                      | none => rw [hgetTr] at hqtr'; cases hqtr'
                                      | some ds =>
                                          rw [hgetTr] at hqtr'
                                          simp only [Option.map_some, Option.getD_some, List.mem_map] at hqtr'
                                          match hqtr' with
                                          | Exists.intro q (And.intro hq heqq) =>
                                              subst heqq
                                              have hq_cs : Membership.mem ((rs.map RunTree.root).getD j []) q :=
                                                (hsets j hj q).mpr (List.mem_flatMap.mpr (Exists.intro tr (And.intro
                                                  htrCh (by rw [List.getD_eq_getElem?_getD, hgetTr]; exact hq))))
                                              rw [List.getD_eq_getElem?_getD, hget] at hq_cs
                                              exact Exists.intro q (And.intro hq_cs rfl)
  intro t Ps hrun; match hrun with
  | Exists.intro rt (And.intro hrt hvalRt) =>
      subst hrt; match hval hvalRt with
      | Exists.intro rt' (And.intro hrt' hval') => exact Exists.intro rt' (And.intro hrt' hval')

/-- A variable occurring in a subterm of `s` occurs in `s`. -/
theorem hasVar_of_subterm {F V : Type} {s t : Term F V} {x : V}
    (hsub : Subterm s t) (hx : t.hasVar x) : s.hasVar x := by
  match hsub with
  | Exists.intro c hc =>
      subst hc
      induction c with
      | hole => exact hx
      | app a ls c rs ih =>
          simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.mem_flatMap]
          exact Exists.intro (c.fill t) (And.intro (by simp) (ih (Exists.intro _ rfl)))

/-- Helper proving `HasRun B [] t` for every `GTree` when `B` is any automaton. -/
private theorem hasRun_empty_gtree {Sigma Q : Type} {sym : OrdSym Sigma}
    (B : AltTreeAutomaton sym Q) (t : GTree sym) : HasRun B [] t.term :=
  hasRun_empty B t.wellArity

/-- Every order-universal state `univOrdSat m hm` accepts every ground tree of order `m`. -/
theorem univOrd_hasRun {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hsub : SetSub (satUnivTrans sys A) B.trans)
    {m : Nat} (hm : m <= sys.orderBound) {t : GTree sys.sym} (hord : t.order = m) :
    LangState B [univOrdSat sys A m hm] t := by
  match GTree.cases_app t with
  | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
      subst htEq
      have hordA : sys.sym.ord a = m := hord
      let tr : ATATrans Sigma (SatState sys A) :=
        { state := univOrdSat sys A m hm, sym := a, children := List.replicate (sys.sym.rank a) [] }
      have htrU : Membership.mem (satUnivTrans sys A) tr := by
        simp only [satUnivTrans, List.mem_flatMap]
        refine Exists.intro m (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le hm)) ?_)
        rw [dite_eq_left hm, List.mem_map]
        exact Exists.intro a (And.intro (List.mem_filter.mpr (And.intro (FinAlpha.mem_univ a)
          (beq_iff_eq.mpr hordA))) rfl)
      have htrB : Membership.mem B.trans tr := hsub tr htrU
      have hch : forall pr : Prod (List (SatState sys A)) (Term Sigma OVar),
          Membership.mem (tr.children.zip (ts.map GTree.term)) pr -> HasRun B pr.1 pr.2 := by
        intro pr hpr
        have hmem1 : Membership.mem tr.children pr.1 := (List.of_mem_zip hpr).1
        have hmem2 : Membership.mem (ts.map GTree.term) pr.2 := (List.of_mem_zip hpr).2
        have hnil : pr.1 = [] := List.eq_of_mem_replicate hmem1
        rw [List.mem_map] at hmem2
        match hmem2 with
        | Exists.intro g (And.intro _ hgEq) =>
            rw [hnil, <- hgEq]; exact hasRun_empty_gtree B g
      have hclen : tr.children.length = (ts.map GTree.term).length := by
        simp [tr, List.length_replicate, List.length_map, hlen]
      match build_child_runTrees B tr.children (ts.map GTree.term) hclen hch with
      | Exists.intro rs (And.intro hrsMap hrsVal) =>
          refine Exists.intro (.node [univOrdSat sys A m hm] rs) (And.intro rfl ?_)
          simp only [GTree.mkApp]
          rw [validRunTree_app_iff]
          refine And.intro (by simp [hlen]) (And.intro
            (by rw [<- List.length_map RunTree.root, hrsMap, List.length_map]; simp [tr, List.length_replicate, hlen])
            (And.intro ?_ hrsVal))
          rw [hrsMap]; exact setStep_singleton B htrB

/-- Helper building `Subterm` for a child `w` in `cs` when `Subterm s (.app c cs)`. -/
private theorem subterm_child_of_subterm_app {F V : Type} {s : Term F V} {c : F} {cs : List (Term F V)}
    (hsub : Subterm s (.app c cs)) {w : Term F V} (hw : Membership.mem cs w) :
    Subterm s w :=
  Subterm.trans hsub (strictSubterm_app_iff.mpr (Exists.intro w (And.intro hw (Subterm.refl w)))).toSubterm

/-- Every pattern state set `patChildSet sys A v` accepts `v.subst sigma` under `GroundSubstOn`. -/
theorem patChildSet_hasRun_subst {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (huniv : SetSub (satUnivTrans sys A) B.trans)
    (hpat : SetSub (satPatTrans sys A) B.trans)
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl) :
    forall (v : Term Sigma OVar), Subterm rl.lhs.toTerm v ->
      forall (sigma : Subst Sigma OVar), GroundSubstOn sys.sym v.hasVar sigma ->
      HasRun B (patChildSet sys A v) (v.subst sigma) := by
  intro v; induction v using Term.ind with
  | hvar x =>
      intro hsub sigma hs
      have hx_lhs : rl.lhs.toTerm.hasVar x := hasVar_of_subterm hsub (by simp [Term.hasVar])
      have hx_bnd : x.order <= sys.orderBound := (sys.rules_wf rl hrl).2.2.2.2.1 x hx_lhs
      have hsx := hs x (by simp [Term.hasVar])
      let gx : GTree sys.sym := { term := sigma x, wellArity := hsx.1, ground := hsx.2.2 }
      have hpatEq : patChildSet sys A (.var x) = [univOrdSat sys A x.order hx_bnd] := by
        dsimp only [patChildSet]; rw [dite_eq_left hx_bnd]
      rw [hpatEq, Term.subst_var]
      exact univOrd_hasRun huniv hx_bnd (t := gx) hsx.2.1
  | happ c cs ih =>
      intro hsub sigma hs
      have hvMem : Membership.mem (lhsPatSubterms sys) (.app c cs) :=
        mem_lhsPatSubterms_of_subterm sys hrl hsub rfl
      have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true := List.contains_iff_mem.mpr hvMem
      have hpatEq : patChildSet sys A (.app c cs) = [patSat sys A (.app c cs) hvMem] := by
        dsimp only [patChildSet]; rw [dite_eq_left hvCt]
      let tr : ATATrans Sigma (SatState sys A) :=
        { state := patSat sys A (.app c cs) hvMem, sym := c, children := cs.map (patChildSet sys A) }
      have htrP : Membership.mem (satPatTrans sys A) tr := by
        simp only [satPatTrans, List.mem_filterMap]
        exact Exists.intro (.app c cs) (And.intro hvMem (by dsimp only; rw [dite_eq_left hvCt]))
      have htrB : Membership.mem B.trans tr := hpat tr htrP
      have hwa : (Term.app c cs).WellArity sys.sym.rank := (lhsPatSubterms_wf sys hvMem).1
      cases hwa with
      | app hcsLen _ =>
          have hch : forall pr : Prod (List (SatState sys A)) (Term Sigma OVar),
              Membership.mem (tr.children.zip (cs.map (Term.subst sigma))) pr -> HasRun B pr.1 pr.2 := by
            intro pr hpr
            have hzip : forall (us : List (Term Sigma OVar)),
                (forall u, Membership.mem us u -> HasRun B (patChildSet sys A u) (u.subst sigma)) ->
                forall pr', Membership.mem ((us.map (patChildSet sys A)).zip (us.map (Term.subst sigma))) pr' ->
                  HasRun B pr'.1 pr'.2 := by
              intro us hus pr' hpr'
              induction us with
              | nil => simp at hpr'
              | cons u us' ihu =>
                  simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hpr'
                  cases hpr' with
                  | inl heq => subst heq; exact hus u (List.mem_cons_self ..)
                  | inr htl => exact ihu (fun w hw => hus w (List.mem_cons_of_mem u hw)) htl
            exact hzip cs (fun u hu => ih u hu (subterm_child_of_subterm_app hsub hu) sigma
              (hs.mono (fun z hz => by
                simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                exact Exists.intro u (And.intro hu hz)))) pr hpr
          have hclen : tr.children.length = (cs.map (Term.subst sigma)).length := by simp [tr]
          match build_child_runTrees B tr.children (cs.map (Term.subst sigma)) hclen hch with
          | Exists.intro rs (And.intro hrsMap hrsVal) =>
              rw [hpatEq, Term.subst_app]
              refine Exists.intro (.node [patSat sys A (.app c cs) hvMem] rs) (And.intro rfl ?_)
              rw [validRunTree_app_iff]
              refine And.intro (by simp [hcsLen]) (And.intro
                (by rw [<- List.length_map RunTree.root, hrsMap, List.length_map, List.length_map])
                (And.intro ?_ hrsVal))
              rw [hrsMap]; exact setStep_singleton B htrB

/-! ## Section 2: Saturation Relation `SatIndTrans`, Emptiness Guard Fix, and `satAutB` -/

/-- Canonical variable state set `P_j^t` with emptiness fallback (`[univOrdSat x.order]` when
    `canonSet (collectVarStates x r rt)` is empty). -/
def satVarStateSet {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (x : OVar) : List (SatState sys A) :=
  let cs := canonSet (collectVarStates x r rt)
  if cs.isEmpty then
    if hx : x.order <= sys.orderBound then [univOrdSat sys A x.order hx] else []
  else cs

/-- Saturation child state set `P_j^t` (or `S_j^t`) for a rule LHS subterm `u`. -/
def satArgStateSet {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) : Term Sigma OVar -> List (SatState sys A)
  | .var x => satVarStateSet sys A r rt x
  | .app c cs =>
      if hc : (lhsPatSubterms sys).contains (.app c cs) = true then
        [patSat sys A (.app c cs) (List.contains_iff_mem.mp hc)]
      else []

/-- When `x` does not occur in `r`, `collectVarStates x r rt = []`. -/
theorem collectVarStates_eq_nil_of_not_hasVar {Sigma Q : Type} (x : OVar) :
    forall (r : Term Sigma OVar) (rt : RunTree Q),
      Not (r.hasVar x) -> collectVarStates x r rt = [] := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro rt hnot; cases rt with
      | node _ _ => rfl
      | leaf S =>
          dsimp only [collectVarStates]
          have hne : Not (y = x) := fun hyx => hnot (by subst hyx; simp [Term.hasVar])
          rw [beq_false_of_ne hne]; rfl
  | happ a rs ih =>
      intro rt hnot; cases rt with
      | leaf _ => rfl
      | node S ts =>
          dsimp only [collectVarStates]
          have hlist : forall (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)),
              (forall u, Membership.mem rs' u -> Not (u.hasVar x) /\
                forall t' : RunTree Q, collectVarStates x u t' = []) ->
              collectVarStates.collectList x rs' ts' = [] := by
            intro rs' ts' hus; induction rs' generalizing ts' with
            | nil => rfl
            | cons r1 rs1 ih2 =>
                cases ts' with
                | nil => rfl
                | cons t1 ts1 =>
                    simp only [collectVarStates.collectList,
                      (hus r1 (List.mem_cons_self ..)).2 t1, List.nil_append]
                    exact ih2 ts1 (fun u hu => hus u (List.mem_cons_of_mem r1 hu))
          exact hlist rs ts (fun u hu =>
            have hnu : Not (u.hasVar x) := fun hxu => hnot (by
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro hu hxu))
            And.intro hnu (fun t' => ih u hu t' hnu))

/-- Every state in `satVarStateSet sys A r rt x` has order `x.order`. -/
theorem satVarStateSet_ord {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    {B : AltTreeAutomaton sys.sym (SatState sys A)} (hord : B.stateOrd = satStateOrd sys A)
    {r : Term Sigma OVar} {rt : RunTree (SatState sys A)} (hval : ValidRunTree B rt r)
    (x : OVar) :
    forall s : SatState sys A, Membership.mem (satVarStateSet sys A r rt x) s ->
      satStateOrd sys A s = x.order := by
  intro s hs; unfold satVarStateSet at hs; dsimp only at hs
  cases he : (canonSet (collectVarStates x r rt)).isEmpty with
  | true =>
      rw [he] at hs; simp only [ite_true] at hs
      split at hs
      . simp only [List.mem_singleton] at hs; subst hs; rfl
      . cases hs
  | false =>
      rw [he] at hs; simp only [Bool.false_eq_true, ite_false] at hs
      rw [mem_canonSet_iff] at hs
      rw [<- hord]; exact mem_collectVarStates_ord B x r rt hval s hs

/-- `satVarStateSet sys A r rt x` is always non-empty when `x.order <= sys.orderBound`. -/
theorem satVarStateSet_nonempty {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A))
    {x : OVar} (hx : x.order <= sys.orderBound) :
    Exists (fun s : SatState sys A => Membership.mem (satVarStateSet sys A r rt x) s) := by
  unfold satVarStateSet
  cases he : (canonSet (collectVarStates x r rt)).isEmpty with
  | true =>
      simp only [he, ite_true]; rw [dite_eq_left hx]
      exact Exists.intro (univOrdSat sys A x.order hx) (List.mem_cons_self ..)
  | false =>
      simp only [he, Bool.false_eq_true, ite_false]
      cases hcs : canonSet (collectVarStates x r rt) with
      | nil => rw [hcs] at he; cases he
      | cons s _ => exact Exists.intro s (List.mem_cons_self ..)

/-- `satVarStateSet sys A r rt x` is always a canonical subset (`canonSet` fixed point). -/
theorem satVarStateSet_canonSet {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (x : OVar) :
    canonSet (satVarStateSet sys A r rt x) = satVarStateSet sys A r rt x := by
  unfold satVarStateSet
  cases he : (canonSet (collectVarStates x r rt)).isEmpty with
  | true =>
      simp only [he, ite_true]
      split
      next => exact canonSet_singleton _
      next => exact canonSet_nil
  | false =>
      simp only [he, Bool.false_eq_true, ite_false]
      exact canonSet_idem _

/-- When `RelGround u r`, `satArgStateSet sys A r rt u` coincides with `patChildSet sys A u`. -/
theorem satArgStateSet_eq_patChildSet_of_relGround {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) :
    forall u : Term Sigma OVar, RelGround u r ->
      satArgStateSet sys A r rt u = patChildSet sys A u
  | .var x, hrg => by
      have hnot : Not (r.hasVar x) := hrg x (by simp [Term.hasVar])
      have hnil : collectVarStates x r rt = [] := collectVarStates_eq_nil_of_not_hasVar x r rt hnot
      simp only [satArgStateSet, satVarStateSet, hnil, canonSet_nil, List.isEmpty_nil, ite_true]
      rfl
  | .app _ _, _ => rfl

/-- Pointwise `ListRel` lifting along two mapped functions. -/
theorem listRel_map_map {alpha beta gamma : Type} (P : beta -> gamma -> Prop)
    (f : alpha -> beta) (g : alpha -> gamma) :
    forall xs : List alpha, (forall a, Membership.mem xs a -> P (f a) (g a)) ->
      ListRel P (xs.map f) (xs.map g)
  | [], _ => ListRel.nil
  | x :: xs, h => ListRel.cons (h x (List.mem_cons_self ..))
      (listRel_map_map P f g xs (fun a ha => h a (List.mem_cons_of_mem x ha)))

/-- Commuting `List.map` past `List.filter` under predicate agreement. -/
theorem map_filter_eq_filter_map {alpha beta : Type} (f : alpha -> beta)
    (p : alpha -> Bool) (q : beta -> Bool) (hpq : forall a, p a = q (f a)) :
    forall xs : List alpha, (xs.filter p).map f = (xs.map f).filter q
  | [] => rfl
  | x :: xs => by
      cases hp : p x with
      | true =>
          have hq : q (f x) = true := by rw [<- hpq x]; exact hp
          rw [List.filter_cons_of_pos hp, List.map_cons, List.map_cons, List.filter_cons_of_pos hq]
          exact congrArg (List.cons (f x)) (map_filter_eq_filter_map f p q hpq xs)
      | false =>
          have hq : q (f x) = false := by rw [<- hpq x]; exact hp
          rw [List.filter_cons_of_neg (by simp [hp]), List.map_cons, List.filter_cons_of_neg (by simp [hq])]
          exact map_filter_eq_filter_map f p q hpq xs

/-- Splitting a conjunctive filter into two sequential filters. -/
theorem filter_and_eq_filter_filter {alpha : Type} (p q : alpha -> Bool) :
    forall xs : List alpha, xs.filter (fun a => p a && q a) = (xs.filter p).filter q
  | [] => rfl
  | x :: xs => by
      cases hp : p x <;> cases hq : q x
      . simp only [List.filter_cons, hp, hq, Bool.false_and, Bool.false_eq_true, ite_false,
          filter_and_eq_filter_filter p q xs]
      . simp only [List.filter_cons, hp, hq, Bool.false_and, Bool.false_eq_true, ite_false,
          filter_and_eq_filter_filter p q xs]
      . simp only [List.filter_cons, hp, hq, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
          filter_and_eq_filter_filter p q xs]
      . simp only [List.filter_cons, hp, hq, Bool.true_and, ite_true, filter_and_eq_filter_filter p q xs]

/-- Helper: `xs.contains a = false` implies `a` is not a member of `xs`. -/
private theorem not_mem_of_contains_false {alpha : Type} [BEq alpha] [LawfulBEq alpha]
    {xs : List alpha} {a : alpha} (h : xs.contains a = false) : Not (Membership.mem xs a) :=
  fun hm => by
    have ht : xs.contains a = true := List.contains_iff_mem.mpr hm
    rw [ht] at h; cases h

/-- Projecting `Subtype.val` across `canonSet P` (where every state in `P` has order `m`)
    produces a sublist of `(satRawUniv sys A).filter (fun s => rawSatOrd sys A s == m)`. -/
theorem canonSet_map_val_mem_satAllSubsets {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (m : Nat) (Ps : List (SatState sys A))
    (hord : forall s : SatState sys A, Membership.mem Ps s -> satStateOrd sys A s = m) :
    Membership.mem (satAllSubsets ((satRawUniv sys A).filter (fun r => rawSatOrd sys A r == m)))
      ((canonSet Ps).map Subtype.val) := by
  have hpred : forall s : SatState sys A,
      Ps.contains s = ((rawSatOrd sys A s.1 == m) && (Ps.map Subtype.val).contains s.1) := by
    intro s
    cases hct : Ps.contains s with
    | true =>
        have hs : Membership.mem Ps s := List.contains_iff_mem.mp hct
        have hm : (rawSatOrd sys A s.1 == m) = true := beq_iff_eq.mpr (hord s hs)
        have hmap : (Ps.map Subtype.val).contains s.1 = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr (Exists.intro s (And.intro hs rfl)))
        rw [hm, hmap]; rfl
    | false =>
        have hnmem : Not (Membership.mem (Ps.map Subtype.val) s.1) := by
          intro hm
          match (List.mem_map (f := @Subtype.val (RawSatState Sigma P Q) _)).mp hm with
          | Exists.intro s' (And.intro hs' heq) =>
              have hsEq : s' = s := Subtype.ext heq
              rw [hsEq] at hs'
              exact not_mem_of_contains_false hct hs'
        have hmapF : (Ps.map Subtype.val).contains s.1 = false := by
          cases h2 : (Ps.map Subtype.val).contains s.1 with
          | false => rfl
          | true => exact False.elim (hnmem (List.contains_iff_mem.mp h2))
        rw [hmapF, Bool.and_false]
  have hm := map_filter_eq_filter_map (alpha := SatState sys A) Subtype.val
    (fun s => Ps.contains s)
    (fun r => (rawSatOrd sys A r == m) && (Ps.map Subtype.val).contains r) hpred (satStateAllList sys A)
  have heq1 : (canonSet Ps).map Subtype.val =
      (satRawUniv sys A).filter (fun r => (rawSatOrd sys A r == m) && (Ps.map Subtype.val).contains r) := by
    unfold canonSet; change ((satStateAllList sys A).filter (fun s => Ps.contains s)).map Subtype.val = _
    exact hm.trans (congrArg (List.filter (fun r => (rawSatOrd sys A r == m) && (Ps.map Subtype.val).contains r))
      (satStateAllList_map_val sys A))
  rw [heq1, filter_and_eq_filter_filter]
  exact filter_mem_satAllSubsets _ _

/-- Helper: fusing two consecutive `List.map` calls into a single `List.map`. -/
private theorem list_map_map {alpha beta gamma : Type} (f : alpha -> beta) (g : beta -> gamma) :
    forall xs : List alpha, (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | _ :: xs => congrArg (List.cons (g (f _))) (list_map_map f g xs)

/-- Every deep-rule outer state vector generated by `satArgStateSet` from a valid run tree on `rl.rhs`
    is present in the stratified raw state universe `satRawUniv sys A`. -/
theorem deepRaw_mem_satRawUniv {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    {B : AltTreeAutomaton sys.sym (SatState sys A)} (hordB : B.stateOrd = satStateOrd sys A)
    {idx : Nat} (hi : idx < sys.rules.length) {rl : AOTPSRule sys.sym P} (hrl : sys.rules[idx]'hi = rl)
    {a lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hlhs : rl.lhs = .deep a leftArgs lookRoot lookArgs rightArgs)
    {rt : RunTree (SatState sys A)} (hval : ValidRunTree B rt rl.rhs) :
    Membership.mem (satRawUniv sys A)
      (RawSatState.deep idx ((rl.lhs.outerArgs.map (satArgStateSet sys A rl.rhs rt)).map (List.map Subtype.val))) := by
  have hwf := sys.rules_wf rl (by rw [<- hrl]; exact List.getElem_mem hi)
  have hordLe : sys.sym.ord lookRoot <= satMaxOrd sys A :=
    Nat.le_trans (sys.sym_order_le lookRoot) (Nat.le_max_left _ _)
  let ord := sys.sym.ord lookRoot
  let gap := satMaxOrd sys A - ord
  have hgap : gap <= satMaxOrd sys A := Nat.sub_le _ _
  refine satRawPrefix_mono sys A hgap _ (mem_satRawPrefix_of_mem_layer sys A gap _ ?_)
  unfold satRawLayer; rw [mem_listDedup_iff, Nat.sub_sub_self hordLe]
  refine List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro (idx, rl)
    (And.intro ((mem_indexedRules_iff sys idx rl).mpr (Exists.intro hi hrl)) ?_)))
  dsimp only; rw [hlhs]; simp only [beq_self_eq_true, ite_true, List.mem_map]
  refine Exists.intro ((leftArgs ++ rightArgs).map (fun u => (satArgStateSet sys A rl.rhs rt u).map Subtype.val))
    (And.intro ?_ (by
      dsimp only [RuleLHS.outerArgs]
      exact congrArg (RawSatState.deep idx)
        (list_map_map (satArgStateSet sys A rl.rhs rt) (List.map Subtype.val) (leftArgs ++ rightArgs)).symm))
  rw [mem_listProd_iff]
  unfold deepOuterArgCands; rw [hlhs, RuleLHS.outerArgs]
  refine listRel_map_map Membership.mem _ _ (leftArgs ++ rightArgs) (fun u hu => ?_)
  have huOuter : Membership.mem (leftArgs ++ rightArgs) u := hu
  have hwfBnd := hwf.2.2.2.2.1
  unfold AOTPSRule.WellFormed at hwf
  rw [hlhs] at hwf
  have huIs : IsVarOrRelGround u rl.rhs := hwf.2.2.2.2.2.1 u huOuter
  have huOrd : termOrder sys.sym u <= ord -> RelGround u rl.rhs := hwf.2.2.2.2.2.2.2 u huOuter
  have hx_lhs : forall x : OVar, Membership.mem (leftArgs ++ rightArgs) (.var x) ->
      rl.lhs.toTerm.hasVar x := by
    intro x hmx; rw [hlhs]
    simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
    cases List.mem_append.mp hmx with
    | inl hL => exact Exists.intro (.var x) (And.intro (List.mem_append_left _ (List.mem_append_left _ hL))
        (by simp))
    | inr hR => exact Exists.intro (.var x) (And.intro (List.mem_append_right _ hR) (by simp))
  cases hrgB : relGroundB u rl.rhs with
  | true =>
      simp only [ite_true, List.mem_singleton]
      have hrg : RelGround u rl.rhs := (relGroundB_eq_true_iff u rl.rhs).mp hrgB
      rw [satArgStateSet_eq_patChildSet_of_relGround sys A rl.rhs rt u hrg]
      cases u with
      | var x =>
          have hx_bnd : x.order <= sys.orderBound := hwfBnd x (hx_lhs x huOuter)
          dsimp only [patChildSet]; rw [dite_eq_left hx_bnd]; rfl
      | app c cs =>
          have hsub : Subterm rl.lhs.toTerm (.app c cs) := by
            rw [hlhs]; refine subterm_child_of_subterm_app (Subterm.refl _) ?_
            cases List.mem_append.mp huOuter with
            | inl hL => exact List.mem_append_left _ (List.mem_append_left _ hL)
            | inr hR => exact List.mem_append_right _ hR
          have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true :=
            List.contains_iff_mem.mpr (mem_lhsPatSubterms_of_subterm sys
              (by rw [<- hrl]; exact List.getElem_mem hi) hsub rfl)
          dsimp only [patChildSet]; rw [dite_eq_left hvCt]; rfl
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hnrg : Not (RelGround u rl.rhs) := fun h => by
        have ht := (relGroundB_eq_true_iff u rl.rhs).mpr h; rw [hrgB] at ht; cases ht
      cases u with
      | app c cs =>
          cases huIs with
          | inl hv => match hv with | Exists.intro _ h => cases h
          | inr hrg => exact False.elim (hnrg hrg)
      | var x =>
          have hgt : ord < x.order := Nat.lt_of_not_le (fun hle => hnrg (huOrd hle))
          have hgap_pos : 0 < gap := Nat.sub_pos_of_lt
            (Nat.lt_of_lt_of_le hgt (Nat.le_trans (hwfBnd x (hx_lhs x huOuter)) (Nat.le_max_left _ _)))
          have hprevEq : satRawLayerPrev sys A gap = satRawPrefix sys A (gap - 1) := by
            have hsucc : gap = (gap - 1) + 1 := (Nat.sub_add_cancel hgap_pos).symm
            conv => lhs; rw [hsucc]
            rfl
          have hgap1_le : gap - 1 <= satMaxOrd sys A := Nat.le_trans (Nat.sub_le gap 1) hgap
          have hord_ge : satMaxOrd sys A - (gap - 1) <= x.order := by
            have h1 : (ord + 1) + (gap - 1) = satMaxOrd sys A :=
              (Nat.add_assoc ord 1 (gap - 1)).trans
                ((congrArg (fun y => ord + y) ((Nat.add_comm 1 (gap - 1)).trans (Nat.sub_add_cancel hgap_pos))).trans
                  ((Nat.add_comm ord gap).trans (Nat.sub_add_cancel hordLe)))
            rw [Nat.sub_eq_of_eq_add h1.symm]; exact hgt
          have hfilt : (satRawUniv sys A).filter (fun s => rawSatOrd sys A s == x.order) =
              (satRawLayerPrev sys A gap).filter (fun s => rawSatOrd sys A s == x.order) := by
            rw [hprevEq]
            exact filter_satRawPrefix_eq_univ sys A (gap - 1) (satMaxOrd sys A) x.order
              hgap1_le (Nat.le_refl _) hord_ge
          dsimp only; rw [<- hfilt]
          have hcanon : satArgStateSet sys A rl.rhs rt (.var x) = canonSet (satArgStateSet sys A rl.rhs rt (.var x)) :=
            (satVarStateSet_canonSet sys A rl.rhs rt x).symm
          rw [hcanon]
          exact canonSet_map_val_mem_satAllSubsets sys A x.order _ (satVarStateSet_ord sys A hordB hval x)

/-- Transitions emitted by one saturation step for rule `(idx, rl)` and run tree `rt` on `rl.rhs`. -/
def satRuleTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (idx : Nat) (rl : AOTPSRule sys.sym P) (rt : RunTree (SatState sys A)) :
    List (ATATrans Sigma (SatState sys A)) :=
  match rl.lhs with
  | .shallow a args =>
      [ { state := origSat sys A (embed rl.src)
          sym := a
          children := args.map (satArgStateSet sys A rl.rhs rt) } ]
  | .deep a leftArgs lookRoot lookArgs rightArgs =>
      let leftSets := leftArgs.map (satArgStateSet sys A rl.rhs rt)
      let rightSets := rightArgs.map (satArgStateSet sys A rl.rhs rt)
      let lookSets := lookArgs.map (satArgStateSet sys A rl.rhs rt)
      let deepRaw := RawSatState.deep idx ((leftSets ++ rightSets).map (List.map Subtype.val))
      match mkSatStateOpt sys A deepRaw with
      | none => []
      | some deepQ =>
          [ { state := origSat sys A (embed rl.src)
              sym := a
              children := leftSets ++ [[deepQ]] ++ rightSets },
            { state := deepQ
              sym := lookRoot
              children := lookSets } ]

/-- One full sweep of candidate saturation transitions generated from `cur` across all rules. -/
def satStepTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (cur : AltTreeAutomaton sys.sym (SatState sys A)) : List (ATATrans Sigma (SatState sys A)) :=
  (indexedRules sys).flatMap (fun pair =>
    (enumRunTrees cur (pair.2.dst.map (fun q => origSat sys A (embed q))) pair.2.rhs).flatMap
      (satRuleTrans sys A embed pair.1 pair.2))

/-- Every transition generated by `satRuleTrans` satisfies `trans_arity` and `trans_ordered`. -/
theorem satRuleTrans_wf {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    {idx : Nat} (hi : idx < sys.rules.length) {rl : AOTPSRule sys.sym P} (hrl : sys.rules[idx]'hi = rl)
    (rt : RunTree (SatState sys A)) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satRuleTrans sys A embed idx rl rt) tr ->
      tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym := by
  intro tr htr
  have hmemRl : Membership.mem sys.rules rl := by rw [<- hrl]; exact List.getElem_mem hi
  have hwf := sys.rules_wf rl hmemRl
  have hsrcOrd := hordMatch rl hmemRl
  cases hlhs : rl.lhs with
  | shallow a args =>
      unfold satRuleTrans at htr; rw [hlhs] at htr
      simp only [List.mem_singleton] at htr; subst htr
      have hwa := hwf.1; rw [hlhs, RuleLHS.toTerm] at hwa
      cases hwa with | app hlen _ =>
      refine And.intro (by simp [hlen]) ?_
      rw [satStateOrd_origSat]; rw [hlhs, RuleLHS.rootOrder, RuleLHS.rootSym] at hsrcOrd; exact hsrcOrd
  | deep a leftArgs lookRoot lookArgs rightArgs =>
      unfold satRuleTrans at htr; rw [hlhs] at htr; dsimp only at htr
      have hwa := hwf.1; rw [hlhs, RuleLHS.toTerm] at hwa
      cases hwa with
      | app hlen hmemW =>
          have hlookWa : (Term.app lookRoot lookArgs).WellArity sys.sym.rank :=
            hmemW (.app lookRoot lookArgs) (by simp)
          cases hlookWa with | app hlookLen _ =>
          cases hopt : mkSatStateOpt sys A
              (RawSatState.deep idx (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) with
          | none => rw [hopt] at htr; cases htr
          | some deepQ =>
              rw [hopt] at htr; simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
              cases htr with
              | inl h1 =>
                  subst h1
                  refine And.intro ?_ ?_
                  . simp only [List.length_append, List.length_map, List.length_singleton]
                    simp only [List.length_append, List.length_singleton] at hlen; exact hlen
                  . rw [satStateOrd_origSat]; rw [hlhs, RuleLHS.rootOrder, RuleLHS.rootSym] at hsrcOrd; exact hsrcOrd
              | inr h2 =>
                  subst h2
                  refine And.intro (by simp [hlookLen]) ?_
                  dsimp only [mkSatStateOpt] at hopt
                  split at hopt
                  . injection hopt with hdeepEq; subst hdeepEq
                    dsimp only [satStateOrd, rawSatOrd]
                    have hsome : sys.rules[idx]? = some rl :=
                      (List.getElem?_eq_getElem hi).trans (congrArg some hrl)
                    rw [hsome]; dsimp only; rw [hlhs]; rfl
                  . cases hopt

/-- Every transition generated by `satStepTrans` satisfies `trans_arity` and `trans_ordered`. -/
theorem satStepTrans_wf {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (cur : AltTreeAutomaton sys.sym (SatState sys A)) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satStepTrans sys A embed cur) tr ->
      tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym := by
  intro tr htr
  unfold satStepTrans at htr; rw [List.mem_flatMap] at htr
  match htr with
  | Exists.intro pair (And.intro hpair htr2) =>
      cases pair with | mk idx rl =>
      rw [List.mem_flatMap] at htr2
      match htr2 with
      | Exists.intro rt (And.intro _ htr3) =>
          match (mem_indexedRules_iff sys idx rl).mp hpair with
          | Exists.intro hi hrl => exact satRuleTrans_wf sys A embed hordMatch hi hrl rt tr htr3

/-- Length of `xs.flatMap f` equals the sum of `(f x).length`. -/
theorem flatMap_length {alpha beta : Type} (f : alpha -> List beta) :
    forall xs : List alpha, (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.length_append, flatMap_length f xs]

/-- Product of `List.replicate r n` equals `n ^ r`. -/
private theorem prod_replicate_nat : forall (r n : Nat), (List.replicate r n).prod = n ^ r
  | 0, _ => rfl
  | r + 1, n => by
      rw [List.replicate_succ, List.prod_cons, prod_replicate_nat r n, Nat.pow_succ, Nat.mul_comm]

/-- Sum of `List.replicate r n` equals `r * n`. -/
private theorem sum_replicate_nat : forall (r n : Nat), (List.replicate r n).sum = r * n
  | 0, n => (Nat.zero_mul n).symm
  | r + 1, n => by rw [List.replicate_succ, List.sum_cons, sum_replicate_nat r n, Nat.succ_mul, Nat.add_comm]

/-- Length of `listProd (List.replicate r xs)` equals `xs.length ^ r`. -/
theorem listProd_replicate_length {alpha : Type} (xs : List alpha) :
    forall r : Nat, (listProd (List.replicate r xs)).length = xs.length ^ r
  | 0 => rfl
  | r + 1 => by rw [listProd_length, List.map_replicate, prod_replicate_nat]

/-- Membership characterization for `listProd (List.replicate r xs)`. -/
theorem mem_listProd_replicate_iff {alpha : Type} (xs : List alpha) :
    forall (r : Nat) (ys : List alpha),
      Membership.mem (listProd (List.replicate r xs)) ys <->
      ys.length = r /\ (forall y, Membership.mem ys y -> Membership.mem xs y)
  | 0, [] => by simp [listProd]
  | 0, _ :: _ => by simp [listProd]
  | r + 1, [] => by
      rw [List.replicate_succ, mem_listProd_iff]
      exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | r + 1, y :: ys => by
      rw [List.replicate_succ, mem_listProd_iff]
      constructor
      . intro h; cases h with
        | cons hy htl =>
            have ih := (mem_listProd_replicate_iff xs r ys).mp ((mem_listProd_iff _ _).mpr htl)
            refine And.intro (congrArg Nat.succ ih.1) (fun z hz => ?_)
            cases List.mem_cons.mp hz with
            | inl hzy => subst hzy; exact hy
            | inr hzt => exact ih.2 z hzt
      . intro h; refine ListRel.cons (h.2 y (List.mem_cons_self ..)) ?_
        exact (mem_listProd_iff _ _).mp ((mem_listProd_replicate_iff xs r ys).mpr
          (And.intro (Nat.succ.inj h.1) (fun z hz => h.2 z (List.mem_cons_of_mem y hz))))

/-- Finite universe of all canonical transitions over `SatState sys A` and `Sigma` (proof-only bound). -/
def satTransUniverse {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : List (ATATrans Sigma (SatState sys A)) :=
  let allSub := satAllSubsets (satStateAllList sys A)
  (satStateAllList sys A).flatMap (fun st =>
    (FinAlpha.univ : List Sigma).flatMap (fun a =>
      (listProd (List.replicate (sys.sym.rank a) allSub)).map
        (fun ch => { state := st, sym := a, children := ch })))

/-- Arithmetic fixed-point fuel bound matching `(satTransUniverse sys A).length` without
    building `satTransUniverse` at runtime. -/
def satFuelBound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) : Nat :=
  (satStateAllList sys A).length *
    ((FinAlpha.univ : List Sigma).map (fun a => (2 ^ (satStateAllList sys A).length) ^ sys.sym.rank a)).sum

/-- Exact length equality `(satTransUniverse sys A).length = satFuelBound sys A`. -/
theorem satTransUniverse_length {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    (satTransUniverse sys A).length = satFuelBound sys A := by
  unfold satTransUniverse satFuelBound; rw [flatMap_length]
  have hinner : forall st : SatState sys A,
      ((FinAlpha.univ : List Sigma).flatMap (fun a =>
        (listProd (List.replicate (sys.sym.rank a) (satAllSubsets (satStateAllList sys A)))).map
          (fun ch => ({ state := st, sym := a, children := ch } : ATATrans Sigma (SatState sys A))))).length =
      ((FinAlpha.univ : List Sigma).map (fun a => (2 ^ (satStateAllList sys A).length) ^ sys.sym.rank a)).sum := by
    intro st; rw [flatMap_length]; refine congrArg List.sum (List.map_congr_left (fun a _ => ?_))
    rw [List.length_map, listProd_length, List.map_replicate, prod_replicate_nat, satAllSubsets_length]
  have hmap_const : forall (xs : List (SatState sys A)) (c : Nat) (f : SatState sys A -> Nat),
      (forall x, f x = c) -> xs.map f = List.replicate xs.length c := by
    intro xs c f hf; induction xs with
    | nil => rfl
    | cons x xs' ih => rw [List.map_cons, hf x, ih, List.length_cons, List.replicate_succ]
  rw [hmap_const _ _ _ hinner, sum_replicate_nat]

/-- Every canonical child state set in `satRuleTrans` belongs to `satAllSubsets (satStateAllList sys A)`. -/
private theorem satArgStateSet_mem_satAllSubsets {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (u : Term Sigma OVar) :
    Membership.mem (satAllSubsets (satStateAllList sys A)) (satArgStateSet sys A r rt u) := by
  cases u with
  | var x =>
      dsimp only [satArgStateSet]
      rw [<- satVarStateSet_canonSet sys A r rt x]
      exact filter_mem_satAllSubsets (satStateAllList sys A) _
  | app c cs =>
      dsimp only [satArgStateSet]
      split
      next hc =>
          rw [<- canonSet_singleton (patSat sys A (.app c cs) (List.contains_iff_mem.mp hc))]
          exact filter_mem_satAllSubsets (satStateAllList sys A) _
      next =>
          have hnil : ([] : List (SatState sys A)) = (satStateAllList sys A).filter (fun _ => false) :=
            (filter_eq_nil_of_forall (fun _ => false) (satStateAllList sys A) (fun _ _ => rfl)).symm
          rw [hnil]; exact filter_mem_satAllSubsets (satStateAllList sys A) _

/-- Every transition generated by `satStepTrans` belongs to `satTransUniverse sys A`. -/
theorem satStepTrans_sub_universe {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (cur : AltTreeAutomaton sys.sym (SatState sys A)) :
    SetSub (satStepTrans sys A embed cur) (satTransUniverse sys A) := by
  intro tr htr
  have hwfTr := satStepTrans_wf sys A embed hordMatch cur tr htr
  unfold satStepTrans at htr; rw [List.mem_flatMap] at htr
  match htr with
  | Exists.intro pair (And.intro hpair htr2) =>
      cases pair with | mk idx rl =>
      rw [List.mem_flatMap] at htr2
      match htr2 with
      | Exists.intro rt (And.intro _ htr3) =>
          have hchMem : forall cs : List (SatState sys A), Membership.mem tr.children cs ->
              Membership.mem (satAllSubsets (satStateAllList sys A)) cs := by
            intro cs hcs
            cases hlhs : rl.lhs with
            | shallow a args =>
                unfold satRuleTrans at htr3; rw [hlhs] at htr3
                simp only [List.mem_singleton] at htr3; subst htr3
                simp only [List.mem_map] at hcs
                match hcs with
                | Exists.intro u (And.intro _ hcsEq) =>
                    subst hcsEq; exact satArgStateSet_mem_satAllSubsets sys A rl.rhs rt u
            | deep a leftArgs lookRoot lookArgs rightArgs =>
                unfold satRuleTrans at htr3; rw [hlhs] at htr3; dsimp only at htr3
                split at htr3
                . cases htr3
                . next deepQ _ =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at htr3
                    cases htr3 with
                    | inl h1 =>
                        subst h1; dsimp only at hcs
                        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcs
                        cases hcs with
                        | inl h12 =>
                            cases h12 with
                            | inl hL =>
                                match hL with
                                | Exists.intro u (And.intro _ heq) =>
                                    subst heq; exact satArgStateSet_mem_satAllSubsets sys A rl.rhs rt u
                            | inr hD =>
                                subst hD
                                rw [<- canonSet_singleton deepQ]
                                exact filter_mem_satAllSubsets (satStateAllList sys A) _
                        | inr hR =>
                            match hR with
                            | Exists.intro u (And.intro _ heq) =>
                                subst heq; exact satArgStateSet_mem_satAllSubsets sys A rl.rhs rt u
                    | inr h2 =>
                        subst h2; simp only [List.mem_map] at hcs
                        match hcs with
                        | Exists.intro u (And.intro _ heq) =>
                            subst heq; exact satArgStateSet_mem_satAllSubsets sys A rl.rhs rt u
          unfold satTransUniverse; rw [List.mem_flatMap]
          refine Exists.intro tr.state (And.intro (mem_satStateAllList sys A tr.state) ?_)
          rw [List.mem_flatMap]
          refine Exists.intro tr.sym (And.intro (FinAlpha.mem_univ tr.sym) ?_)
          rw [List.mem_map]
          refine Exists.intro tr.children (And.intro ?_ (by cases tr; rfl))
          exact (mem_listProd_replicate_iff _ (sys.sym.rank tr.sym) tr.children).mpr
            (And.intro hwfTr.1 hchMem)

/-- Build an automaton extending `satAut0 sys A` with validated added transitions `added`. -/
def satAutFromAdded {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (added : List (ATATrans Sigma (SatState sys A)))
    (hadded : forall tr, Membership.mem added tr ->
      tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym) :
    AltTreeAutomaton sys.sym (SatState sys A) where
  stateOrd := satStateOrd sys A
  trans := (satAut0 sys A).trans ++ added
  trans_arity := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h0 => exact (satAut0 sys A).trans_arity tr h0
    | inr ha => exact (hadded tr ha).1
  trans_ordered := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h0 => exact (satAut0 sys A).trans_ordered tr h0
    | inr ha => exact (hadded tr ha).2

/-- Computable fixed-point loop computing all added saturation transitions within `fuel` rounds. -/
def satAutLoop {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    Nat -> (added : List (ATATrans Sigma (SatState sys A))) ->
    (forall tr, Membership.mem added tr ->
      tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym) ->
    List (ATATrans Sigma (SatState sys A))
  | 0, added, _ => added
  | fuel + 1, added, hadded =>
      let cur := satAutFromAdded sys A added hadded
      let fresh := listDedup ((satStepTrans sys A embed cur).filter (fun tr => !(cur.trans.contains tr)))
      if fresh.isEmpty then added
      else
        satAutLoop sys A embed hordMatch fuel (added ++ fresh) (fun tr htr => by
          cases List.mem_append.mp htr with
          | inl ha => exact hadded tr ha
          | inr hf =>
              rw [mem_listDedup_iff, List.mem_filter] at hf
              exact satStepTrans_wf sys A embed hordMatch cur tr hf.1)

/-- Invariant preservation for `satAutLoop`: the output added list also satisfies `trans_arity`
    and `trans_ordered`. -/
theorem satAutLoop_wf {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (fuel : Nat) (added : List (ATATrans Sigma (SatState sys A)))
      (hadded : forall tr, Membership.mem added tr ->
        tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym)
      (tr : ATATrans Sigma (SatState sys A)),
      Membership.mem (satAutLoop sys A embed hordMatch fuel added hadded) tr ->
      tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym
  | 0, _, hadded, tr, htr => hadded tr htr
  | fuel + 1, added, hadded, tr, htr => by
      dsimp only [satAutLoop] at htr
      split at htr
      . exact hadded tr htr
      . exact satAutLoop_wf sys A embed hordMatch fuel _ _ tr htr

/-- Saturated ordered alternating tree automaton `B = satAutB sys A embed hordMatch`. -/
def satAutB {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    AltTreeAutomaton sys.sym (SatState sys A) :=
  satAutFromAdded sys A (satAutLoop sys A embed hordMatch (satFuelBound sys A) [] (fun _ h => by cases h))
    (satAutLoop_wf sys A embed hordMatch (satFuelBound sys A) [] (fun _ h => by cases h))

/-- Proof irrelevance for `satAutFromAdded`: `trans` depends only on `added`. -/
private theorem satAutFromAdded_ext {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    {added : List (ATATrans Sigma (SatState sys A))} {h1 h2} :
    satAutFromAdded sys A added h1 = satAutFromAdded sys A added h2 := rfl

/-- Monotonicity of `satAutLoop` containment in the initial `added` list. -/
theorem satAutLoop_subset_out {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (fuel : Nat) (added : List (ATATrans Sigma (SatState sys A))) (hadded),
      SetSub added (satAutLoop sys A embed hordMatch fuel added hadded)
  | 0, _, _ => setSub_refl _
  | fuel + 1, added, hadded => by
      dsimp only [satAutLoop]; split
      . exact setSub_refl _
      . intro tr htr
        exact satAutLoop_subset_out sys A embed hordMatch fuel _ _ tr (List.mem_append_left _ htr)

/-- Initial transitions of `satAut0 sys A` remain in `satAutB sys A embed hordMatch`. -/
theorem satAut0_sub_satAutB {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    SetSub (satAut0 sys A).trans (satAutB sys A embed hordMatch).trans :=
  fun _ h => List.mem_append_left _ h

/-- Equal added transition lists induce equal `satAutFromAdded` records regardless of proof witnesses. -/
private theorem satAutFromAdded_eq_of_eq {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    {L1 L2 : List (ATATrans Sigma (SatState sys A))} (hL : L1 = L2) {h1 h2} :
    satAutFromAdded sys A L1 h1 = satAutFromAdded sys A L2 h2 := by
  subst hL; rfl

/-- Fixed-point convergence invariant for `satAutLoop`: when `fuel` dominates missing universe elements,
    the output automaton is closed under `satStepTrans`. -/
private theorem satAutLoop_closed {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (fuel : Nat) (added : List (ATATrans Sigma (SatState sys A))) (hadded),
      added.Nodup -> SetSub added (satTransUniverse sys A) ->
      (satTransUniverse sys A).length - added.length <= fuel ->
      forall tr, Membership.mem
        (satStepTrans sys A embed (satAutFromAdded sys A (satAutLoop sys A embed hordMatch fuel added hadded)
          (satAutLoop_wf sys A embed hordMatch fuel added hadded))) tr ->
        Membership.mem (satAutFromAdded sys A (satAutLoop sys A embed hordMatch fuel added hadded)
          (satAutLoop_wf sys A embed hordMatch fuel added hadded)).trans tr
  | 0, added, hadded, hnd, hsub, hle, tr, htr => by
      dsimp only [satAutLoop]
      have hsubU : Membership.mem (satTransUniverse sys A) tr :=
        satStepTrans_sub_universe sys A embed hordMatch _ tr htr
      have hlenLe := (nodup_sub_length_le added (satTransUniverse sys A) hnd hsub).1
      have hlenEq : added.length = (satTransUniverse sys A).length :=
        Nat.le_antisymm hlenLe (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hle))
      have hall := (nodup_sub_length_le added (satTransUniverse sys A) hnd hsub).2 hlenEq tr hsubU
      exact List.mem_append_right _ hall
  | fuel + 1, added, hadded, hnd, hsub, hle, tr, htr => by
      let cur := satAutFromAdded sys A added hadded
      let fresh := listDedup ((satStepTrans sys A embed cur).filter (fun t => !(cur.trans.contains t)))
      cases he : fresh.isEmpty with
      | true =>
          have hloop : satAutLoop sys A embed hordMatch (fuel + 1) added hadded = added := by
            change (if fresh.isEmpty then added else _) = added; simp only [he, ite_true]
          have hB := satAutFromAdded_eq_of_eq sys A hloop
            (h1 := satAutLoop_wf sys A embed hordMatch (fuel + 1) added hadded) (h2 := hadded)
          rw [hB] at htr; rw [hB]
          cases hct : cur.trans.contains tr with
          | true => exact List.contains_iff_mem.mp hct
          | false =>
              have hmemF : Membership.mem fresh tr := by
                dsimp only [fresh]; rw [mem_listDedup_iff, List.mem_filter]
                exact And.intro htr (by simp only [hct, Bool.not_false])
              have hnil : fresh = [] := by
                cases hf : fresh with | nil => rfl | cons _ _ => rw [hf] at he; cases he
              rw [hnil] at hmemF; cases hmemF
      | false =>
          let hadded2 : forall tr, Membership.mem (added ++ fresh) tr ->
              tr.children.length = sys.sym.rank tr.sym /\ satStateOrd sys A tr.state = sys.sym.ord tr.sym := by
            intro tr htr
            cases List.mem_append.mp htr with
            | inl ha => exact hadded tr ha
            | inr hf =>
                rw [mem_listDedup_iff, List.mem_filter] at hf
                exact satStepTrans_wf sys A embed hordMatch cur tr hf.1
          have hloop : satAutLoop sys A embed hordMatch (fuel + 1) added hadded =
              satAutLoop sys A embed hordMatch fuel (added ++ fresh) hadded2 := by
            change (if fresh.isEmpty then added else _) = _
            simp only [he, Bool.false_eq_true, ite_false]; rfl
          have hB := satAutFromAdded_eq_of_eq sys A hloop
            (h1 := satAutLoop_wf sys A embed hordMatch (fuel + 1) added hadded)
            (h2 := satAutLoop_wf sys A embed hordMatch fuel (added ++ fresh) hadded2)
          rw [hB] at htr; rw [hB]
          have hdisj : forall a, Membership.mem added a -> Not (Membership.mem fresh a) := by
            intro a ha hfa; dsimp only [fresh] at hfa; rw [mem_listDedup_iff, List.mem_filter] at hfa
            have hct : cur.trans.contains a = true := List.contains_iff_mem.mpr (List.mem_append_right _ ha)
            have hf := hfa.2; rw [hct] at hf; cases hf
          have hnd2 : (added ++ fresh).Nodup := List.nodup_append.mpr
            (And.intro hnd (And.intro (nodup_listDedup _) (fun a ha b hb heq => by subst heq; exact hdisj a ha hb)))
          have hsub2 : SetSub (added ++ fresh) (satTransUniverse sys A) := fun a ha => by
            cases List.mem_append.mp ha with
            | inl h1 => exact hsub a h1
            | inr h2 => dsimp only [fresh] at h2; rw [mem_listDedup_iff, List.mem_filter] at h2
                        exact satStepTrans_sub_universe sys A embed hordMatch cur a h2.1
          have hpos : 0 < fresh.length := by
            cases hf : fresh with | nil => rw [hf] at he; cases he | cons _ _ => exact Nat.zero_lt_succ _
          have hle2 : (satTransUniverse sys A).length - (added ++ fresh).length <= fuel := by
            have hlenEq : (added ++ fresh).length = added.length + fresh.length := List.length_append
            rw [hlenEq]
            have hlenU := (nodup_sub_length_le (added ++ fresh) (satTransUniverse sys A) hnd2 hsub2).1
            rw [hlenEq] at hlenU
            have hrem : (satTransUniverse sys A).length - (added.length + fresh.length) + 1 <=
                (satTransUniverse sys A).length - added.length := Nat.le_sub_of_add_le (by
              have h1 : (satTransUniverse sys A).length - (added.length + fresh.length) +
                  (added.length + fresh.length) = (satTransUniverse sys A).length := Nat.sub_add_cancel hlenU
              have h2 : (satTransUniverse sys A).length - (added.length + fresh.length) + 1 + added.length <=
                  (satTransUniverse sys A).length - (added.length + fresh.length) +
                  (added.length + fresh.length) := by
                rw [Nat.add_assoc, Nat.add_comm 1 added.length]
                exact Nat.add_le_add_left (Nat.add_le_add_left hpos _) _
              rw [h1] at h2; exact h2)
            exact Nat.le_of_succ_le_succ (Nat.le_trans hrem hle)
          exact satAutLoop_closed sys A embed hordMatch fuel (added ++ fresh) _ hnd2 hsub2 hle2 tr htr

/-- The saturated automaton `satAutB` is closed under `satStepTrans`. -/
theorem satAutB_closed {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall tr : ATATrans Sigma (SatState sys A),
      Membership.mem (satStepTrans sys A embed (satAutB sys A embed hordMatch)) tr ->
      Membership.mem (satAutB sys A embed hordMatch).trans tr := by
  intro tr htr; unfold satAutB at htr; unfold satAutB
  exact satAutLoop_closed sys A embed hordMatch (satFuelBound sys A) [] _ List.nodup_nil (setSub_nil _)
    (by rw [List.length_nil, Nat.sub_zero, satTransUniverse_length]; exact Nat.le_refl _) tr htr

/-- Monotonicity of `listProd` under pointwise `SetSub`. -/
private theorem listProd_mono {alpha : Type} :
    forall {xss yss : List (List alpha)}, ListRel SetSub xss yss -> SetSub (listProd xss) (listProd yss)
  | [], [], _ => setSub_refl _
  | _ :: _, _ :: _, .cons hhd htl => fun zs hzs => by
      rw [mem_listProd_iff] at hzs; rw [mem_listProd_iff]
      cases hzs with | cons hx hrest =>
        exact ListRel.cons (hhd _ hx)
          ((mem_listProd_iff _ _).mp (listProd_mono htl _ ((mem_listProd_iff _ _).mpr hrest)))

/-- Helper for `enumRunTrees_mono`: monotonicity across `enumList`. -/
private theorem enumList_mono {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} {A B : AltTreeAutomaton sym Q} :
    forall (Ps : List (List Q)) (rs : List (Term Sigma OVar)),
      (forall u, Membership.mem rs u -> forall P', SetSub (enumRunTrees A P' u) (enumRunTrees B P' u)) ->
      ListRel SetSub (enumRunTrees.enumList A Ps rs) (enumRunTrees.enumList B Ps rs)
  | [], [] | [], _ :: _ | _ :: _, [] => fun _ => ListRel.nil
  | Pj :: Ps', rj :: rs' => fun ih =>
      ListRel.cons (ih rj (List.mem_cons_self ..) Pj)
        (enumList_mono Ps' rs' (fun u hu => ih u (List.mem_cons_of_mem rj hu)))

/-- `enumRunTrees` is monotonic under adding transitions while preserving `stateOrd`. -/
theorem enumRunTrees_mono {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} {A B : AltTreeAutomaton sym Q}
    (hord : A.stateOrd = B.stateOrd) (hsub : SetSub A.trans B.trans) :
    forall (r : Term Sigma OVar) (P : List Q),
      SetSub (enumRunTrees A P r) (enumRunTrees B P r) := by
  intro r; induction r using Term.ind with
  | hvar x => intro P rt hrt; simp only [enumRunTrees] at hrt; simp only [enumRunTrees]; rw [<- hord]; exact hrt
  | happ a rs ih =>
      intro P rt hrt; simp only [enumRunTrees] at hrt; simp only [enumRunTrees]
      split at hrt
      . rename_i hlen; split
        . rename_i _; simp only [List.mem_flatMap, List.mem_map] at hrt; simp only [List.mem_flatMap, List.mem_map]
          match hrt with
          | Exists.intro chosen (And.intro hch (Exists.intro ts (And.intro hts heq))) =>
              have hcands : ListRel SetSub
                  (P.map (fun p => A.trans.filter (fun tr => (tr.state == p) && (tr.sym == a))))
                  (P.map (fun p => B.trans.filter (fun tr => (tr.state == p) && (tr.sym == a)))) :=
                listRel_map_map SetSub _ _ P (fun p _ tr htr => by
                  rw [List.mem_filter] at htr; rw [List.mem_filter]; exact And.intro (hsub tr htr.1) htr.2)
              refine Exists.intro chosen (And.intro (listProd_mono hcands chosen hch) ?_)
              exact Exists.intro ts (And.intro (listProd_mono (enumList_mono _ rs ih) ts hts) heq)
        . rename_i hnot; exact absurd hlen hnot
      . cases hrt

/-- Inductive characterization `SatIndTrans` of the least saturation closure starting from `B_0`. -/
inductive SatIndTrans {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) :
    ATATrans Sigma (SatState sys A) -> Prop where
  -- Every initial transition in `B_0` lies in the closure.
  | base {tr : ATATrans Sigma (SatState sys A)} :
      Membership.mem (satAut0 sys A).trans tr -> SatIndTrans sys A embed tr
  -- Every transition derived by `satStepTrans` from an automaton whose transitions lie in the
  -- closure also lies in the closure.
  | step {cur : AltTreeAutomaton sys.sym (SatState sys A)} :
      cur.stateOrd = satStateOrd sys A ->
      (forall t, Membership.mem cur.trans t -> SatIndTrans sys A embed t) ->
      forall {tr : ATATrans Sigma (SatState sys A)},
        Membership.mem (satStepTrans sys A embed cur) tr -> SatIndTrans sys A embed tr

/-- Invariant for `satAutLoop`: every transition produced lies in `SatIndTrans`. -/
private theorem satAutLoop_sound_ind {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (fuel : Nat) (added : List (ATATrans Sigma (SatState sys A))) (hadded),
      (forall t, Membership.mem added t -> SatIndTrans sys A embed t) ->
      forall tr, Membership.mem (satAutLoop sys A embed hordMatch fuel added hadded) tr ->
        SatIndTrans sys A embed tr
  | 0, _, _, hind, tr, htr => hind tr htr
  | fuel + 1, added, hadded, hind, tr, htr => by
      dsimp only [satAutLoop] at htr; split at htr
      . exact hind tr htr
      . refine satAutLoop_sound_ind sys A embed hordMatch fuel _ _ (fun t ht => ?_) tr htr
        cases List.mem_append.mp ht with
        | inl h1 => exact hind t h1
        | inr h2 =>
            rw [mem_listDedup_iff, List.mem_filter] at h2
            refine SatIndTrans.step rfl (fun u hu => ?_) h2.1
            cases List.mem_append.mp hu with
            | inl h0 => exact SatIndTrans.base h0
            | inr ha => exact hind u ha

/-- Exact characterization: a transition lies in `satAutB` iff it belongs to `SatIndTrans`. -/
theorem mem_satAutB_iff_satTrans {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    (tr : ATATrans Sigma (SatState sys A)) :
    Membership.mem (satAutB sys A embed hordMatch).trans tr <-> SatIndTrans sys A embed tr := by
  constructor
  . intro htr
    cases List.mem_append.mp htr with
    | inl h0 => exact SatIndTrans.base h0
    | inr ha => exact satAutLoop_sound_ind sys A embed hordMatch (satFuelBound sys A) [] _ (fun _ h => by cases h) tr ha
  . intro hind
    induction hind with
    | base h0 => exact satAut0_sub_satAutB sys A embed hordMatch _ h0
    | @step cur hcurOrd _ tr' htrStep ih =>
        have hstepB : Membership.mem (satStepTrans sys A embed (satAutB sys A embed hordMatch)) tr' := by
          unfold satStepTrans at htrStep; unfold satStepTrans
          rw [List.mem_flatMap] at htrStep; rw [List.mem_flatMap]
          match htrStep with
          | Exists.intro pair (And.intro hpair htr2) =>
              rw [List.mem_flatMap] at htr2
              match htr2 with
              | Exists.intro rt (And.intro hrt htr3) =>
                  refine Exists.intro pair (And.intro hpair (List.mem_flatMap.mpr (Exists.intro rt
                    (And.intro (enumRunTrees_mono hcurOrd ih _ _ rt hrt) htr3))))
        exact satAutB_closed sys A embed hordMatch _ hstepB

