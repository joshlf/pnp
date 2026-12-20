/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClementePSW15SaturationCore

/-!
# ClementePSW15 Saturation Semantics and Lemma 2 Correctness

Section 3 proves soundness and completeness of the finite saturation fixed point
`satAutB` (Propositions 1-3, Lemma 14, Lemma 13, and Lemma 2) under
`SaturationReady`, handling the `[ClementePSW15-P2-1]` variable-emptiness guard
via order-universal states `univOrdSat`.
See `PNP.ClementePSW15PreservationTheorem` for Section 4 (Theorem 1 order splitting
and the executable `[ClementePSW15-P2-1]` witness).
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Baudru21
open PNP.SaitoHirokawa24TermsAndSemLabCore

/-! ## Section 3: Saturation Semantics, Soundness (Props 1-3, Lem 14), and Completeness (Lem 13, Lem 2) -/

/-- Pairwise variable-disjointness for a list of terms: variables in each head term do not occur
    in any later term in the list. -/
def PairwiseDisjointVars {F V : Type} : List (Term F V) -> Prop
  | [] => True
  | t :: ts =>
      (forall x : V, Term.hasVar x t -> Not (Exists (fun u => Membership.mem ts u /\ Term.hasVar x u))) /\
      PairwiseDisjointVars ts

/-- A term list whose flattened variable list is `Nodup` has pairwise disjoint variables. -/
theorem nodup_flatMap_varList_pairwiseDisjointVars {F V : Type} :
    forall ts : List (Term F V), (ts.flatMap Term.varList).Nodup -> PairwiseDisjointVars ts
  | [], _ => True.intro
  | t :: ts, hnd => by
      simp only [List.flatMap_cons] at hnd
      have hlr := nodup_append_left_right hnd
      refine And.intro (fun x hx hex => ?_) (nodup_flatMap_varList_pairwiseDisjointVars ts hlr.2)
      match hex with
      | Exists.intro u (And.intro hu hxu) =>
          have hmem2 : Membership.mem (ts.flatMap Term.varList) x :=
            List.mem_flatMap.mpr (Exists.intro u (And.intro hu hxu))
          exact (List.nodup_append.mp hnd).2.2 x hx x hmem2 rfl

/-- Variables of the immediate children of a linear `Term.app a ts` are pairwise disjoint. -/
theorem pairwiseDisjointVars_of_isLinearTerm_app {F V : Type} {a : F} {ts : List (Term F V)}
    (hlin : IsLinearTerm (Term.app a ts)) : PairwiseDisjointVars ts := by
  unfold IsLinearTerm at hlin
  rw [Term.varList_app] at hlin
  exact nodup_flatMap_varList_pairwiseDisjointVars ts hlin

/-- Substituting two maps that agree on all variables appearing in `t` produces equal terms. -/
theorem term_subst_eq_of_agree {F V : Type} {s1 s2 : Subst F V} :
    forall t : Term F V, (forall x : V, Term.hasVar x t -> s1 x = s2 x) ->
      Term.subst s1 t = Term.subst s2 t := by
  intro t; induction t using Term.ind with
  | hvar x =>
      intro h; simp only [Term.subst_var]
      exact h x (by simp [Term.hasVar])
  | happ a ts ih =>
      intro h; simp only [Term.subst_app]; refine congrArg (Term.app a) ?_
      induction ts with
      | nil => rfl
      | cons u us ihu =>
          rw [List.map_cons, List.map_cons]
          have hu : Term.subst s1 u = Term.subst s2 u :=
            ih u (List.mem_cons_self ..) (fun x hx => h x (by
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro (List.mem_cons_self ..) hx)))
          have hus : us.map (Term.subst s1) = us.map (Term.subst s2) :=
            ihu (fun w hw => ih w (List.mem_cons_of_mem u hw)) (fun x hx => h x (by
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              match hx with
              | Exists.intro w (And.intro hw hxw) =>
                  exact Exists.intro w (And.intro (List.mem_cons_of_mem u hw) hxw)))
          rw [hu, hus]

/-- Combine per-argument substitutions along a `PairwiseDisjointVars` term list `us` into a single
    substitution without classical choice. -/
theorem combine_disjoint_substs {Sigma : Type} {sym : OrdSym Sigma}
    (P : OVar -> GTree sym -> Prop) :
    forall (us : List (Term Sigma OVar)) (ts : List (GTree sym)),
      PairwiseDisjointVars us ->
      ListRel (fun u t =>
        Exists (fun sigma : Subst Sigma OVar =>
          GroundSubstOn sym (fun x => Term.hasVar x u) sigma /\
          t.term = Term.subst sigma u /\
          (forall x : OVar, Term.hasVar x u ->
            Exists (fun gx : GTree sym => gx.term = sigma x /\ P x gx)))) us ts ->
      Exists (fun sigma : Subst Sigma OVar =>
        GroundSubstOn sym (fun x => Exists (fun u => Membership.mem us u /\ Term.hasVar x u)) sigma /\
        ts.map GTree.term = us.map (Term.subst sigma) /\
        (forall u : Term Sigma OVar, Membership.mem us u -> forall x : OVar, Term.hasVar x u ->
          Exists (fun gx : GTree sym => gx.term = sigma x /\ P x gx)))
  | [], [], _, .nil =>
      Exists.intro (fun x => Term.var x)
        (And.intro (fun _ h => match h with | Exists.intro _ hm => False.elim (List.not_mem_nil hm.1))
          (And.intro rfl (fun _ hu => False.elim (List.not_mem_nil hu))))
  | u :: us, t :: ts, hpd, .cons hhd htl => by
      match hhd with
      | Exists.intro s1 (And.intro hs1 (And.intro ht1 hp1)) =>
          match combine_disjoint_substs P us ts hpd.2 htl with
          | Exists.intro sRest (And.intro hsRest (And.intro hmapRest hpRest)) =>
              let sigma : Subst Sigma OVar := fun x =>
                if u.varList.contains x then s1 x else sRest x
              have hs1_eq : forall x : OVar, Term.hasVar x u -> sigma x = s1 x := by
                intro x hx
                have hct : u.varList.contains x = true := List.contains_iff_mem.mpr hx
                dsimp only [sigma]; rw [hct]; rfl
              have hsRest_eq : forall w : Term Sigma OVar, Membership.mem us w ->
                  forall x : OVar, Term.hasVar x w -> sigma x = sRest x := by
                intro w hw x hxw
                have hn : Not (Term.hasVar x u) := fun hxu =>
                  hpd.1 x hxu (Exists.intro w (And.intro hw hxw))
                cases hct : u.varList.contains x with
                | true => exact False.elim (hn (List.contains_iff_mem.mp hct))
                | false => dsimp only [sigma]; rw [hct]; rfl
              refine Exists.intro sigma (And.intro ?_ (And.intro ?_ ?_))
              . intro x hex
                match hex with
                | Exists.intro w (And.intro hw hxw) =>
                    cases List.mem_cons.mp hw with
                    | inl hwu =>
                        subst hwu; rw [hs1_eq x hxw]; exact hs1 x hxw
                    | inr hwtl =>
                        rw [hsRest_eq w hwtl x hxw]
                        exact hsRest x (Exists.intro w (And.intro hwtl hxw))
              . rw [List.map_cons, List.map_cons]
                have hhead : t.term = Term.subst sigma u :=
                  ht1.trans (term_subst_eq_of_agree u (fun x hx => (hs1_eq x hx).symm))
                have htail : ts.map GTree.term = us.map (Term.subst sigma) := by
                  refine hmapRest.trans (List.map_congr_left (fun w hw => ?_))
                  exact term_subst_eq_of_agree w (fun x hx => (hsRest_eq w hw x hx).symm)
                rw [hhead, htail]
              . intro w hw x hxw
                cases List.mem_cons.mp hw with
                | inl hwu =>
                    subst hwu; rw [hs1_eq x hxw]; exact hp1 x hxw
                | inr hwtl =>
                    rw [hsRest_eq w hwtl x hxw]; exact hpRest w hwtl x hxw

/-- Saturation semantics for lifted original states `.orig q`: either `q = embed p` for a
    `PreStar` configuration `(p, t)`, or `A` directly accepts `t` from `q`. -/
def satOrigSem {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (embed : P -> Q) (Ps : List P) (q : Q) (t : GTree sys.sym) : Prop :=
  Exists (fun p : P => embed p = q /\ PreStar sys (LangConfig A embed Ps) (p, t)) \/
    LangState A [q] t

/-- Saturation semantics for order-universal states `.univOrd m`: `t` is any well-arity ground tree
    of exact order `m`. -/
def satUnivSem {Sigma : Type} {sym : OrdSym Sigma} (m : Nat) (t : GTree sym) : Prop :=
  t.order = m

/-- Saturation semantics for LHS pattern subterm states `.pat v`: `t` is a ground instance of `v`
    under some `GroundSubstOn` covering `v`. -/
def satPatSem {Sigma : Type} (sym : OrdSym Sigma) (v : Term Sigma OVar) (t : GTree sym) : Prop :=
  Exists (fun tau : Subst Sigma OVar =>
    GroundSubstOn sym (fun x => Term.hasVar x v) tau /\ t.term = Term.subst tau v)

/-- Order-bounded semantic evaluation of a raw saturation state `r` using a higher-order
    continuation `semHigher` only on `.deep` states strictly above `ord`. -/
def satRawMemCond {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (ord : Nat)
    (semHigher : (s' : SatState sys A) -> ord < satStateOrd sys A s' -> GTree sys.sym -> Prop)
    (r : RawSatState Sigma P Q) (t : GTree sys.sym) : Prop :=
  match r with
  | .orig q => satOrigSem sys A embed Ps q t
  | .univOrd m => satUnivSem m t
  | .pat v => satPatSem sys.sym v t
  | .deep _ _ =>
      Exists (fun hs : (satRawUniv sys A).contains r = true =>
        Exists (fun hlt : ord < rawSatOrd sys A r => semHigher (Subtype.mk r hs) hlt t))

/-- Full denotational saturation semantics `satSem sys A embed Ps s t` defined by well-founded
    descending-order recursion on `satMaxOrd sys A - satStateOrd sys A s`. -/
def satSem {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (s : SatState sys A) (t : GTree sys.sym) : Prop :=
  match s.1 with
  | .orig q => satOrigSem sys A embed Ps q t
  | .univOrd m => satUnivSem m t
  | .pat v => satPatSem sys.sym v t
  | .deep idx outerRawSets =>
      Exists (fun rl : AOTPSRule sys.sym P =>
        sys.rules[idx]? = some rl /\
        t.order = lhsLookOrder sys.sym rl.lhs /\
        match rl.lhs with
        | .shallow _ _ => False
        | .deep a leftArgs _ _ rightArgs =>
            forall (leftTrees rightTrees : List (GTree sys.sym)),
              leftTrees.length = leftArgs.length ->
              rightTrees.length = rightArgs.length ->
              ListRel (fun Rs tr => forall r : RawSatState Sigma P Q, Membership.mem Rs r ->
                satRawMemCond sys A embed Ps (satStateOrd sys A s)
                  (fun s' _hlt' t' => satSem sys A embed Ps s' t') r tr)
                outerRawSets (leftTrees ++ rightTrees) ->
              forall (hlen : (leftTrees ++ [t] ++ rightTrees).length = sys.sym.rank a),
                PreStar sys (LangConfig A embed Ps)
                  (rl.src, GTree.mkApp sys.sym a (leftTrees ++ [t] ++ rightTrees) hlen))
termination_by satMaxOrd sys A - satStateOrd sys A s
decreasing_by
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _hlt' (satStateOrd_le_satMaxOrd sys A s')) _hlt'

/-- Unfolding lemma for `satSem` on `.orig q`. -/
theorem satSem_orig {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (s : SatState sys A) {q : Q} (hs : s.1 = .orig q) (t : GTree sys.sym) :
    satSem sys A embed Ps s t = satOrigSem sys A embed Ps q t := by
  conv => lhs; rw [satSem]
  rw [hs]

/-- Unfolding lemma for `satSem` on `.univOrd m`. -/
theorem satSem_univOrd {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (s : SatState sys A) {m : Nat} (hs : s.1 = .univOrd m) (t : GTree sys.sym) :
    satSem sys A embed Ps s t = satUnivSem m t := by
  conv => lhs; rw [satSem]
  rw [hs]

/-- Unfolding lemma for `satSem` on `.pat v`. -/
theorem satSem_pat {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (s : SatState sys A) {v : Term Sigma OVar} (hs : s.1 = .pat v) (t : GTree sys.sym) :
    satSem sys A embed Ps s t = satPatSem sys.sym v t := by
  conv => lhs; rw [satSem]
  rw [hs]

/-- Unfolding lemma for `satSem` on `.deep idx outerRawSets`. -/
theorem satSem_deep {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (s : SatState sys A) {idx : Nat} {outerRawSets : List (List (RawSatState Sigma P Q))}
    (hs : s.1 = .deep idx outerRawSets) (t : GTree sys.sym) :
    satSem sys A embed Ps s t =
      Exists (fun rl : AOTPSRule sys.sym P =>
        sys.rules[idx]? = some rl /\
        t.order = lhsLookOrder sys.sym rl.lhs /\
        match rl.lhs with
        | .shallow _ _ => False
        | .deep a leftArgs _ _ rightArgs =>
            forall (leftTrees rightTrees : List (GTree sys.sym)),
              leftTrees.length = leftArgs.length ->
              rightTrees.length = rightArgs.length ->
              ListRel (fun Rs tr => forall r : RawSatState Sigma P Q, Membership.mem Rs r ->
                satRawMemCond sys A embed Ps (satStateOrd sys A s)
                  (fun s' _ t' => satSem sys A embed Ps s' t') r tr)
                outerRawSets (leftTrees ++ rightTrees) ->
              forall (hlen : (leftTrees ++ [t] ++ rightTrees).length = sys.sym.rank a),
                PreStar sys (LangConfig A embed Ps)
                  (rl.src, GTree.mkApp sys.sym a (leftTrees ++ [t] ++ rightTrees) hlen)) := by
  conv => lhs; rw [satSem]
  rw [hs]

/-- Converting `satSem sys A embed Ps s' t'` into `satRawMemCond` whenever either `s'` is not `.deep`
    or `ord < satStateOrd sys A s'`. -/
theorem satRawMemCond_of_satSem {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (ord : Nat) (s' : SatState sys A) (t' : GTree sys.sym)
    (hguard : (forall idx sets, s'.1 = .deep idx sets -> ord < satStateOrd sys A s'))
    (hsem : satSem sys A embed Ps s' t') :
    satRawMemCond sys A embed Ps ord (fun u _ => satSem sys A embed Ps u) s'.1 t' := by
  cases hs : s'.1 with
  | orig q => rw [satSem_orig sys A embed Ps s' hs] at hsem; exact hsem
  | univOrd m => rw [satSem_univOrd sys A embed Ps s' hs] at hsem; exact hsem
  | pat v => rw [satSem_pat sys A embed Ps s' hs] at hsem; exact hsem
  | deep idx sets =>
      match s' with
      | Subtype.mk val prop =>
          subst hs
          exact Exists.intro prop (Exists.intro (hguard idx sets rfl) hsem)

/-- Converting `satRawMemCond` back into `satSem` cleanly on any `SatState`. -/
theorem satSem_of_satRawMemCond {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (ord : Nat) (s' : SatState sys A) (t' : GTree sys.sym)
    (hcond : satRawMemCond sys A embed Ps ord (fun u _ => satSem sys A embed Ps u) s'.1 t') :
    satSem sys A embed Ps s' t' := by
  cases hs : s'.1 with
  | orig q =>
      rw [satSem_orig sys A embed Ps s' hs]
      dsimp only [satRawMemCond] at hcond; rw [hs] at hcond; exact hcond
  | univOrd m =>
      rw [satSem_univOrd sys A embed Ps s' hs]
      dsimp only [satRawMemCond] at hcond; rw [hs] at hcond; exact hcond
  | pat v =>
      rw [satSem_pat sys A embed Ps s' hs]
      dsimp only [satRawMemCond] at hcond; rw [hs] at hcond; exact hcond
  | deep idx sets =>
      dsimp only [satRawMemCond] at hcond; rw [hs] at hcond
      match hcond with
      | Exists.intro hs2 (Exists.intro _ hsem) =>
          have heq : Subtype.mk (.deep idx sets) hs2 = s' := SatState.ext hs.symm
          rw [heq] at hsem; exact hsem

/-- Every state produced by `satArgStateSet sys A rl.rhs rt u` for an outer argument `u` of a deep
    rule satisfies the order guard `sys.sym.ord lookRoot < satStateOrd sys A s'` whenever it is `.deep`. -/
theorem satArgStateSet_deep_gt_ord {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    {B : AltTreeAutomaton sys.sym (SatState sys A)} (hordB : B.stateOrd = satStateOrd sys A)
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {a lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hlhs : rl.lhs = .deep a leftArgs lookRoot lookArgs rightArgs)
    {rt : RunTree (SatState sys A)} (hval : ValidRunTree B rt rl.rhs)
    {u : Term Sigma OVar} (hu : Membership.mem (leftArgs ++ rightArgs) u)
    {s' : SatState sys A} (hs' : Membership.mem (satArgStateSet sys A rl.rhs rt u) s')
    (idx : Nat) (sets : List (List (RawSatState Sigma P Q))) (hdeep : s'.1 = .deep idx sets) :
    sys.sym.ord lookRoot < satStateOrd sys A s' := by
  have hwf := sys.rules_wf rl hrl
  unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
  have huOrd := hwf.2.2.2.2.2.2.2 u hu
  cases u with
  | app c cs =>
      dsimp only [satArgStateSet] at hs'
      split at hs'
      . simp only [List.mem_singleton] at hs'; subst hs'; cases hdeep
      . cases hs'
  | var x =>
      have hsOrd : satStateOrd sys A s' = x.order := satVarStateSet_ord sys A hordB hval x s' hs'
      rw [hsOrd]
      cases hnot : Nat.decLe x.order (sys.sym.ord lookRoot) with
      | isFalse hgt => exact Nat.lt_of_not_le hgt
      | isTrue hle =>
          have hrg : RelGround (.var x) rl.rhs := huOrd hle
          rw [satArgStateSet_eq_patChildSet_of_relGround sys A rl.rhs rt (.var x) hrg] at hs'
          dsimp only [patChildSet] at hs'
          split at hs'
          . simp only [List.mem_singleton] at hs'; subst hs'; cases hdeep
          . cases hs'

/-- Preconditions under which `satAutB sys A embed` computes `PreStar sys (LangConfig A embed Ps)`
    without state splitting. -/
structure SaturationReady {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q)
    (embed : P -> Q) (Ps : List P) : Prop where
  -- Control-state embedding is injective.
  embed_inj : forall {p1 p2 : P}, embed p1 = embed p2 -> p1 = p2
  -- Embedded control states never appear on the right-hand side of transitions in `A`.
  no_incoming_to_P : forall (tr : ATATrans Sigma Q), Membership.mem A.trans tr ->
    forall cs, Membership.mem tr.children cs -> forall p : P, Not (Membership.mem cs (embed p))
  -- Any state `embed p` with an outgoing transition in `A` corresponds to an accepting control `p` in `Ps`.
  out_only_in_Ps : forall (tr : ATATrans Sigma Q), Membership.mem A.trans tr ->
    forall p : P, tr.state = embed p -> Membership.mem Ps p
  -- Embedded control-state orders agree with every rule LHS root order in `sys`.
  rule_ord_match : forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl ->
    A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym

/-- Helper: every `PreStar` configuration `(p, t)` has `t.order = A.stateOrd (embed p)` under
    `SaturationReady`. -/
theorem preStar_root_ord {Sigma P Q : Type} {sys : AOTPS Sigma P}
    {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps) :
    forall cfg : AOTPSConfig sys.sym P,
      PreStar sys (LangConfig A embed Ps) cfg -> cfg.2.order = A.stateOrd (embed cfg.1) := by
  intro cfg hpre
  have hind := preStar_iff_indPreStar.mp hpre
  induction hind with
  | @base c hc => exact (hasRun_root_ord hc.2 _ (List.mem_cons_self ..)).symm
  | @step c U hstep _ _ =>
      match hstep with
      | Exists.intro rl (And.intro hrl (And.intro hsrc
          (Exists.intro sigma (And.intro hgs (And.intro hterm _))))) =>
          have hwa := (sys.rules_wf rl hrl).1
          have hord1 : c.2.order = termOrder sys.sym rl.lhs.toTerm := by
            unfold GTree.order; rw [hterm]
            exact termOrder_subst_on sys.sym hgs rl.lhs.toTerm (fun _ hx => hx)
          have hord2 : termOrder sys.sym rl.lhs.toTerm = rl.lhs.rootOrder sys.sym := by
            cases rl.lhs with
            | shallow _ _ => rfl
            | deep _ _ _ _ _ => rfl
          rw [hord1, hord2, <- hready.rule_ord_match rl hrl, hsrc]

/-- Order consistency: whenever `satSem sys A embed Ps s t` holds under `SaturationReady`,
    `t.order = satStateOrd sys A s`. -/
theorem satSem_order_eq {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    (s : SatState sys A) (t : GTree sys.sym)
    (hsem : satSem sys A embed Ps s t) : t.order = satStateOrd sys A s := by
  cases hs : s.1 with
  | orig q =>
      rw [satSem_orig sys A embed Ps s hs] at hsem
      have hso : satStateOrd sys A s = A.stateOrd q := by
        dsimp only [satStateOrd]; rw [hs]; rfl
      rw [hso]
      cases hsem with
      | inl hex =>
          match hex with
          | Exists.intro p (And.intro hp hpre) =>
              rw [<- hp]; exact preStar_root_ord hready (p, t) hpre
      | inr hlang => exact (hasRun_root_ord hlang _ (List.mem_cons_self ..)).symm
  | univOrd m =>
      rw [satSem_univOrd sys A embed Ps s hs] at hsem
      have hso : satStateOrd sys A s = m := by dsimp only [satStateOrd]; rw [hs]; rfl
      rw [hso]; exact hsem
  | pat v =>
      rw [satSem_pat sys A embed Ps s hs] at hsem
      have hso : satStateOrd sys A s = termOrder sys.sym v := by
        dsimp only [satStateOrd]; rw [hs]; rfl
      rw [hso]
      match hsem with
      | Exists.intro tau (And.intro hgs hterm) =>
          unfold GTree.order; rw [hterm]
          exact termOrder_subst_on sys.sym hgs v (fun _ hx => hx)
  | deep idx outerRawSets =>
      rw [satSem_deep sys A embed Ps s hs] at hsem
      match hsem with
      | Exists.intro rl (And.intro hsome (And.intro hord _)) =>
          have hso : satStateOrd sys A s = lhsLookOrder sys.sym rl.lhs := by
            dsimp only [satStateOrd]; rw [hs]; dsimp only [rawSatOrd]; rw [hsome]
          rw [hso]; exact hord

/-- Transition soundness invariant for a saturation automaton `B`: every transition in `B.trans`
    preserves `satSem sys A embed Ps` bottom-up from children trees to parent tree. -/
def SoundTrans {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (B : AltTreeAutomaton sys.sym (SatState sys A)) : Prop :=
  forall (tr : ATATrans Sigma (SatState sys A)), Membership.mem B.trans tr ->
    forall (ts : List (GTree sys.sym)) (hlen : ts.length = sys.sym.rank tr.sym),
      ListRel (fun S t => forall s : SatState sys A, Membership.mem S s -> satSem sys A embed Ps s t)
        tr.children ts ->
      satSem sys A embed Ps tr.state (GTree.mkApp sys.sym tr.sym ts hlen)

/-- Helper: `Term.Ground r` forbids any variable from occurring in `r`. -/
private theorem ground_not_hasVar {F V : Type} {r : Term F V} (hg : r.Ground) (x : V) :
    Not (Term.hasVar x r) := by
  intro hx; dsimp only [Term.hasVar] at hx; rw [hg] at hx; cases hx

/-- Helper: substituting into a ground term leaves it unchanged. -/
theorem term_subst_ground_eq {F V : Type} (sigma : Subst F V) :
    forall r : Term F V, r.Ground -> Term.subst sigma r = r := by
  intro r; induction r using Term.ind with
  | hvar x => intro hg; exact False.elim (ground_not_hasVar hg x (by simp [Term.hasVar]))
  | happ a rs ih =>
      intro hg; simp only [Term.subst_app]; refine congrArg (Term.app a) ?_
      have hflat : forall us : List (Term F V),
          (forall u, Membership.mem us u -> u.Ground -> Term.subst sigma u = u) ->
          us.flatMap Term.varList = [] -> us.map (Term.subst sigma) = us := by
        intro us hih hus; induction us with
        | nil => rfl
        | cons u us' ihu =>
            simp only [List.flatMap_cons, List.append_eq_nil_iff] at hus
            rw [List.map_cons, hih u (List.mem_cons_self ..) hus.1,
              ihu (fun w hw => hih w (List.mem_cons_of_mem u hw)) hus.2]
      exact hflat rs ih (by simpa [Term.Ground, Term.varList_app] using hg)

/-- Helper: `ListRel` preserves list length. -/
private theorem listRel_length {alpha beta : Type} {R : alpha -> beta -> Prop} :
    forall {xs : List alpha} {ys : List beta}, ListRel R xs ys -> xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ htl => congrArg Nat.succ (listRel_length htl)

/-- Helper: child subterm extraction from `Subterm s (.app c cs)`. -/
private theorem subterm_child_of_subterm_app {F V : Type} {s : Term F V} {c : F} {cs : List (Term F V)}
    (hsub : Subterm s (.app c cs)) {w : Term F V} (hw : Membership.mem cs w) :
    Subterm s w :=
  Subterm.trans hsub (strictSubterm_app_iff.mpr (Exists.intro w (And.intro hw (Subterm.refl w)))).toSubterm

/-- Helper: split a `ListRel R (xs1 ++ xs2) ys` along the append boundary. -/
private theorem listRel_append_split {alpha beta : Type} (R : alpha -> beta -> Prop) :
    forall (xs1 xs2 : List alpha) (ys : List beta),
      ListRel R (xs1 ++ xs2) ys ->
      Exists (fun ys1 : List beta => Exists (fun ys2 : List beta =>
        ys = ys1 ++ ys2 /\ ys1.length = xs1.length /\ ys2.length = xs2.length /\
        ListRel R xs1 ys1 /\ ListRel R xs2 ys2))
  | [], xs2, ys, hrel =>
      Exists.intro [] (Exists.intro ys (And.intro rfl (And.intro rfl
        (And.intro (listRel_length hrel).symm (And.intro ListRel.nil hrel)))))
  | _ :: _, _, [], hrel => by cases hrel
  | _ :: xs1, xs2, y :: ys, .cons hhd htl => by
      match listRel_append_split R xs1 xs2 ys htl with
      | Exists.intro ys1 (Exists.intro ys2 (And.intro hys (And.intro hl1 (And.intro hl2 (And.intro hr1 hr2))))) =>
          refine Exists.intro (y :: ys1) (Exists.intro ys2 (And.intro ?_ (And.intro ?_
            (And.intro hl2 (And.intro (ListRel.cons hhd hr1) hr2)))))
          . rw [hys]; rfl
          . rw [List.length_cons, List.length_cons, hl1]

/-- Helper: combine two `ListRel` witnesses under `++`. -/
private theorem listRel_append_merge {alpha beta : Type} (R : alpha -> beta -> Prop) :
    forall {xs1 xs2 : List alpha} {ys1 ys2 : List beta},
      ListRel R xs1 ys1 -> ListRel R xs2 ys2 -> ListRel R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons hhd htl, h2 => ListRel.cons hhd (listRel_append_merge R htl h2)

/-- Helper: equivalence between `ListRel R (xs.map f) ys` and `ListRel (fun x y => R (f x) y) xs ys`. -/
private theorem listRel_map_left {alpha beta gamma : Type} (R : beta -> gamma -> Prop) (f : alpha -> beta) :
    forall (xs : List alpha) (ys : List gamma),
      ListRel R (xs.map f) ys <-> ListRel (fun x y => R (f x) y) xs ys
  | [], [] => by simp only [List.map_nil]; exact Iff.intro (fun _ => ListRel.nil) (fun _ => ListRel.nil)
  | [], _ :: _ => by simp only [List.map_nil]; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | _ :: _, [] => by simp only [List.map_cons]; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | x :: xs, y :: ys => by
      simp only [List.map_cons]
      exact Iff.intro
        (fun h => match h with | .cons h1 ht => ListRel.cons h1 ((listRel_map_left R f xs ys).mp ht))
        (fun h => match h with | .cons h1 ht => ListRel.cons h1 ((listRel_map_left R f xs ys).mpr ht))

/-- Helper: extract transition from `ListRel (fun p tr => tr in B.trans /\ tr.state = p /\ tr.sym = a)`. -/
private theorem exists_mem_chosen_of_listRel {Sigma Q : Type} {sym : OrdSym Sigma}
    {B : AltTreeAutomaton sym Q} {a : Sigma} :
    forall {S : List Q} {chosen : List (ATATrans Sigma Q)},
      ListRel (fun p tr => Membership.mem B.trans tr /\ tr.state = p /\ tr.sym = a) S chosen ->
      forall {s : Q}, Membership.mem S s ->
        Exists (fun tr : ATATrans Sigma Q =>
          Membership.mem chosen tr /\ Membership.mem B.trans tr /\ tr.state = s /\ tr.sym = a)
  | [], _, _, _, hm => False.elim (List.not_mem_nil hm)
  | _ :: _, [], hrel, _, _ => by cases hrel
  | p :: _, tr :: _, .cons hhd htl, s, hm => by
      cases List.mem_cons.mp hm with
      | inl heq => subst heq; exact Exists.intro tr (And.intro (List.mem_cons_self ..) hhd)
      | inr htail =>
          match exists_mem_chosen_of_listRel htl htail with
          | Exists.intro tr' (And.intro hch htr) =>
              exact Exists.intro tr' (And.intro (List.mem_cons_of_mem tr hch) htr)

/-- Helper: index-based `getD` correspondence lifts into `ListRel R xs ys`. -/
private theorem listRel_of_forall_getD {alpha beta : Type} (R : alpha -> beta -> Prop)
    (a0 : alpha) (b0 : beta) :
    forall (xs : List alpha) (ys : List beta),
      xs.length = ys.length ->
      (forall j : Nat, j < xs.length -> R (xs.getD j a0) (ys.getD j b0)) ->
      ListRel R xs ys
  | [], [], _, _ => ListRel.nil
  | _ :: _, [], h, _ => by cases h
  | [], _ :: _, h, _ => by cases h
  | _ :: xs, _ :: ys, hlen, hf =>
      ListRel.cons (hf 0 (Nat.zero_lt_succ xs.length))
        (listRel_of_forall_getD R a0 b0 xs ys (Nat.succ.inj hlen)
          (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)))

/-- Helper: extract index-level `getD` from `ListRel R xs ys`. -/
private theorem listRel_getD {alpha beta : Type} {R : alpha -> beta -> Prop} (a0 : alpha) (b0 : beta) :
    forall {xs : List alpha} {ys : List beta}, ListRel R xs ys ->
      forall j : Nat, j < xs.length -> R (xs.getD j a0) (ys.getD j b0)
  | _, _, .nil, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, _ :: _, .cons hhd _, 0, _ => hhd
  | _ :: _, _ :: _, .cons _ htl, j + 1, hj => listRel_getD a0 b0 htl j (Nat.lt_of_succ_lt_succ hj)

/-- Helper: build instantiated ground trees matching `(ts, rs)` under `ValidRunTree B` in `SoundTrans`. -/
private theorem prop1_children_aux {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (sigma : Subst Sigma OVar) :
    forall (ts : List (RunTree (SatState sys A))) (rs : List (Term Sigma OVar)),
      ts.length = rs.length ->
      (forall r : Term Sigma OVar, Membership.mem rs r -> r.WellArity sys.sym.rank) ->
      GroundSubstOn sys.sym (fun x => Exists (fun r => Membership.mem rs r /\ Term.hasVar x r)) sigma ->
      (forall (t : RunTree (SatState sys A)) (r : Term Sigma OVar)
        (hwa : r.WellArity sys.sym.rank)
        (hgs : GroundSubstOn sys.sym (fun x => Term.hasVar x r) sigma),
        Membership.mem (ts.zip rs) (t, r) ->
        forall s : SatState sys A, Membership.mem t.root s ->
          satSem sys A embed Ps s (OTerm.substGTreeOn { term := r, wellArity := hwa } sigma hgs)) ->
      Exists (fun gs : List (GTree sys.sym) =>
        gs.map GTree.term = rs.map (Term.subst sigma) /\
        ListRel (fun t g => forall s : SatState sys A, Membership.mem t.root s ->
          satSem sys A embed Ps s g) ts gs)
  | [], [], _, _, _, _ => Exists.intro [] (And.intro rfl ListRel.nil)
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | t :: ts, r :: rs, hlen, hwa, hgs, hih => by
      have hwaR : r.WellArity sys.sym.rank := hwa r (List.mem_cons_self ..)
      have hgsR : GroundSubstOn sys.sym (fun x => Term.hasVar x r) sigma :=
        fun x hx => hgs x (Exists.intro r (And.intro (List.mem_cons_self ..) hx))
      have hgSem : forall s : SatState sys A, Membership.mem t.root s ->
          satSem sys A embed Ps s (OTerm.substGTreeOn { term := r, wellArity := hwaR } sigma hgsR) :=
        hih t r hwaR hgsR (List.mem_cons_self ..)
      have hrec := prop1_children_aux sys A embed Ps sigma ts rs (Nat.succ.inj hlen)
        (fun w hw => hwa w (List.mem_cons_of_mem r hw))
        (fun x hx => by
          match hx with
          | Exists.intro w (And.intro hw hxw) =>
              exact hgs x (Exists.intro w (And.intro (List.mem_cons_of_mem r hw) hxw)))
        (fun t' r' hwa' hgs' hm => hih t' r' hwa' hgs' (List.mem_cons_of_mem _ hm))
      match hrec with
      | Exists.intro gs (And.intro hmap hrel) =>
          refine Exists.intro (OTerm.substGTreeOn { term := r, wellArity := hwaR } sigma hgsR :: gs)
            (And.intro ?_ (ListRel.cons hgSem hrel))
          rw [List.map_cons, List.map_cons, hmap]; rfl

/-- Helper: membership in `(t, u)` in `ts.zip rs` implies `collectVarStates x u t` embeds into
    `collectVarStates.collectList x rs ts`. -/
private theorem mem_collectVarStates_of_mem_zip {Sigma Q : Type} (x : OVar) :
    forall (ts : List (RunTree Q)) (rs : List (Term Sigma OVar)) (t : RunTree Q) (u : Term Sigma OVar),
      Membership.mem (ts.zip rs) (t, u) ->
      SetSub (collectVarStates x u t) (collectVarStates.collectList x rs ts)
  | [], _, _, _, hm => False.elim (List.not_mem_nil hm)
  | _ :: _, [], _, _, hm => False.elim (List.not_mem_nil hm)
  | t1 :: ts, r1 :: rs, t, u, hm => by
      simp only [List.zip_cons_cons, List.mem_cons] at hm
      cases hm with
      | inl heq =>
          have hteq : t = t1 := ((Prod.mk.injEq ..).mp heq).1
          have hreq : u = r1 := ((Prod.mk.injEq ..).mp heq).2
          subst hteq; subst hreq
          intro s hs; exact List.mem_append_left _ hs
      | inr htl =>
          intro s hs
          exact List.mem_append_right _ (mem_collectVarStates_of_mem_zip x ts rs t u htl s hs)

/-- Inductive core of Proposition 1: in a `SoundTrans` automaton, any valid run tree `rt` on a term
    `r` instantiated by `sigma` whose `collectVarStates` satisfy `satSem` guarantees `satSem` on
    every root state `s` in `rt.root` at the substituted ground tree `u.substGTreeOn sigma hgs`. -/
theorem prop1_validRunTree_sound_subst {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hsound : SoundTrans sys A embed Ps B) :
    forall (r : Term Sigma OVar) (rt : RunTree (SatState sys A)) (sigma : Subst Sigma OVar)
      (hwa : r.WellArity sys.sym.rank)
      (hgs : GroundSubstOn sys.sym (fun x => Term.hasVar x r) sigma),
      ValidRunTree B rt r ->
      (forall (x : OVar) (hx : Term.hasVar x r) (s : SatState sys A),
        Membership.mem (collectVarStates x r rt) s ->
        satSem sys A embed Ps s (GTree.mk (sigma x) (hgs x hx).1 (hgs x hx).2.2)) ->
      forall s : SatState sys A, Membership.mem rt.root s ->
        satSem sys A embed Ps s (OTerm.substGTreeOn { term := r, wellArity := hwa } sigma hgs) := by
  intro r; induction r using Term.ind with
  | hvar x =>
      intro rt sigma hwa hgs hval hvar s hs
      cases rt with
      | node _ _ => cases hval
      | leaf S =>
          have hx : @Term.hasVar Sigma OVar x (Term.var x) := by simp [Term.hasVar]
          have hcvs : collectVarStates x (@Term.var Sigma OVar x) (RunTree.leaf S) = S := by
            dsimp only [collectVarStates]; rw [beq_self_eq_true]; rfl
          have hs' : Membership.mem (collectVarStates x (@Term.var Sigma OVar x) (RunTree.leaf S)) s := by
            rw [hcvs]; exact hs
          have hsem := hvar x hx s hs'
          have hgeq : (GTree.mk (sigma x) (hgs x hx).1 (hgs x hx).2.2 : GTree sys.sym) =
              OTerm.substGTreeOn { term := Term.var x, wellArity := hwa } sigma hgs := by
            apply GTree.ext; exact (Term.subst_var sigma x).symm
          rw [<- hgeq]; exact hsem
  | happ a rs ih =>
      intro rt sigma hwa hgs hval hvar s hs
      cases rt with
      | leaf _ => cases hval
      | node S ts =>
          match (validRunTree_app_iff B S ts a rs).mp hval with
          | And.intro hlen (And.intro hlenTs (And.intro hstep hrel)) =>
              have hwaChildren : forall u : Term Sigma OVar, Membership.mem rs u -> u.WellArity sys.sym.rank := by
                cases hwa with | app _ hm => exact hm
              have hgsAll : GroundSubstOn sys.sym (fun x => Exists (fun u => Membership.mem rs u /\ Term.hasVar x u))
                  sigma := by
                intro x hex; match hex with
                | Exists.intro u (And.intro hu hxu) =>
                    refine hgs x ?_
                    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                    exact Exists.intro u (And.intro hu hxu)
              have hrec : forall (t : RunTree (SatState sys A)) (u : Term Sigma OVar)
                  (hwaU : u.WellArity sys.sym.rank)
                  (hgsU : GroundSubstOn sys.sym (fun x => Term.hasVar x u) sigma),
                  Membership.mem (ts.zip rs) (t, u) ->
                  forall s' : SatState sys A, Membership.mem t.root s' ->
                    satSem sys A embed Ps s' (OTerm.substGTreeOn { term := u, wellArity := hwaU } sigma hgsU) := by
                intro t u hwaU hgsU hmem s' hs'
                have huMem : Membership.mem rs u := (List.of_mem_zip hmem).2
                have hvalidT : ValidRunTree B t u := by
                  have hgen : forall (ts' : List (RunTree (SatState sys A))) (rs' : List (Term Sigma OVar)),
                      ListRel (ValidRunTree B) ts' rs' ->
                      Membership.mem (ts'.zip rs') (t, u) -> ValidRunTree B t u := by
                    intro ts' rs' hr hm; induction hr with
                    | nil => cases hm
                    | @cons t1 r1 _ _ h1 _ ihz =>
                        simp only [List.zip_cons_cons, List.mem_cons] at hm
                        cases hm with
                        | inl heq =>
                            have hteq : t = t1 := ((Prod.mk.injEq ..).mp heq).1
                            have hreq : u = r1 := ((Prod.mk.injEq ..).mp heq).2
                            subst hteq; subst hreq; exact h1
                        | inr htl => exact ihz htl
                  exact hgen ts rs hrel hmem
                refine ih u huMem t sigma hwaU hgsU hvalidT (fun x hx s'' hs'' => ?_) s' hs'
                have hxr : Term.hasVar x (Term.app a rs) := by
                  simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                  exact Exists.intro u (And.intro huMem hx)
                have hcol : Membership.mem (collectVarStates x (Term.app a rs) (RunTree.node S ts)) s'' := by
                  dsimp only [collectVarStates]
                  exact mem_collectVarStates_of_mem_zip x ts rs t u hmem s'' hs''
                exact hvar x hxr s'' hcol
              match prop1_children_aux sys A embed Ps sigma ts rs hlenTs hwaChildren hgsAll hrec with
              | Exists.intro gs (And.intro hgsMap hgsSem) =>
                  have hgsLen : gs.length = sys.sym.rank a := by
                    rw [<- listRel_length hgsSem, hlenTs, hlen]
                  match hstep with
                  | And.intro _ (Exists.intro chosen (And.intro hch hsets)) =>
                      match exists_mem_chosen_of_listRel hch hs with
                      | Exists.intro tr (And.intro htrCh (And.intro htrB (And.intro htrSt htrSym))) =>
                          have htrLen : tr.children.length = sys.sym.rank a := by
                            rw [<- htrSym]; exact B.trans_arity tr htrB
                          have htrGsLen : tr.children.length = gs.length := by rw [htrLen, <- hgsLen]
                          have hlistSem : ListRel (fun S g => forall s' : SatState sys A,
                              Membership.mem S s' -> satSem sys A embed Ps s' g) tr.children gs := by
                            have hidx : forall (k : Nat) (cs' : List (List (SatState sys A)))
                                (ts' : List (RunTree (SatState sys A))) (gs' : List (GTree sys.sym)),
                                ListRel (fun t g => forall s' : SatState sys A,
                                  Membership.mem t.root s' -> satSem sys A embed Ps s' g) ts' gs' ->
                                (forall j, j < cs'.length ->
                                  SetSub (cs'.getD j []) ((ts'.map RunTree.root).getD j [])) ->
                                cs'.length = ts'.length ->
                                ListRel (fun S g => forall s' : SatState sys A,
                                  Membership.mem S s' -> satSem sys A embed Ps s' g) cs' gs' := by
                              intro k cs' ts' gs' hr hsub hl; induction hr generalizing cs' with
                              | nil =>
                                  cases cs' with | nil => exact ListRel.nil | cons _ _ => cases hl
                              | @cons t1 g1 ts1 gs1 htg _ ihz =>
                                  cases cs' with
                                  | nil => cases hl
                                  | cons c1 cs1 =>
                                      refine ListRel.cons (fun s' hs' => htg s' ?_)
                                        (ihz cs1 (fun j hj s'' hs'' => ?_) (Nat.succ.inj hl))
                                      . exact (hsub 0 (Nat.zero_lt_succ cs1.length) s' hs')
                                      . exact (hsub (j + 1) (Nat.succ_lt_succ hj) s'' hs'')
                            refine hidx 0 tr.children ts gs hgsSem (fun j hj s' hs' => ?_)
                              (by rw [htrLen, <- hlen, <- hlenTs])
                            have hjR : j < sys.sym.rank a := by rw [<- htrLen]; exact hj
                            exact (hsets j hjR s').mpr (List.mem_flatMap.mpr (Exists.intro tr (And.intro htrCh hs')))
                          have hsymLen : gs.length = sys.sym.rank tr.sym := by rw [htrSym]; exact hgsLen
                          have hsemApp := hsound tr htrB gs hsymLen hlistSem
                          have hgeq : OTerm.substGTreeOn { term := Term.app a rs, wellArity := hwa } sigma hgs =
                              GTree.mkApp sys.sym tr.sym gs hsymLen := by
                            apply GTree.ext
                            simp only [OTerm.substGTreeOn, GTree.mkApp, Term.subst_app, htrSym, hgsMap]
                          rw [<- htrSt, hgeq]; exact hsemApp

/-- Ground specialization of Proposition 1 (`LangState`): in a `SoundTrans` automaton, any accepted
    ground tree `t` starting from state list `S` satisfies `satSem sys A embed Ps s t` for all `s` in `S`. -/
theorem prop1_sound_lang {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hsound : SoundTrans sys A embed Ps B)
    {S : List (SatState sys A)} {t : GTree sys.sym} (hlang : LangState B S t) :
    forall s : SatState sys A, Membership.mem S s -> satSem sys A embed Ps s t := by
  match hlang with
  | Exists.intro rt (And.intro hroot hval) =>
      intro s hs
      let idSigma : Subst Sigma OVar := fun x => Term.var x
      have hgs : GroundSubstOn sys.sym (fun x => Term.hasVar x t.term) idSigma :=
        fun x hx => False.elim (ground_not_hasVar t.ground x hx)
      have hsem := prop1_validRunTree_sound_subst hsound t.term rt idSigma t.wellArity hgs hval
        (fun x hx => False.elim (ground_not_hasVar t.ground x hx)) s (by rw [hroot]; exact hs)
      have hgeq : OTerm.substGTreeOn { term := t.term, wellArity := t.wellArity } idSigma hgs = t := by
        apply GTree.ext; exact term_subst_ground_eq idSigma t.term t.ground
      rw [<- hgeq]; exact hsem

/-- Helper: an accepting run of `A` from `embed p` directly yields `IndPreStar` base membership. -/
private theorem langState_base_indPreStar {Sigma P Q : Type} {sys : AOTPS Sigma P}
    {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps) {p : P} {t : GTree sys.sym}
    (hlangA : LangState A [embed p] t) :
    IndPreStar sys (LangConfig A embed Ps) (p, t) := by
  match hlangA with
  | Exists.intro rt (And.intro hroot hval) =>
      match GTree.cases_app t with
      | Exists.intro a (Exists.intro ts (Exists.intro _ htEq)) =>
          cases rt with
          | leaf _ => rw [htEq] at hval; cases hval
          | node S rs =>
              have hvalApp := hval; rw [htEq] at hvalApp
              match (validRunTree_app_iff A S rs _ _).mp hvalApp with
              | And.intro _ (And.intro _ (And.intro hstep _)) =>
                  match hstep with
                  | And.intro _ (Exists.intro chosen (And.intro hch _)) =>
                      have heS : Membership.mem S (embed p) := by
                        dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self ..
                      match exists_mem_chosen_of_listRel hch heS with
                      | Exists.intro tr' (And.intro _ htr') =>
                          have hpPs : Membership.mem Ps p := hready.out_only_in_Ps tr' htr'.1 p htr'.2.1
                          exact IndPreStar.base (And.intro hpPs (Exists.intro (.node S rs) (And.intro hroot hval)))

/-- Consequence of Proposition 1 on `[origSat (embed p)]`: under `SaturationReady`, `LangState` on a
    `SoundTrans` automaton guarantees `PreStar sys (LangConfig A embed Ps) (p, t)`. -/
theorem prop1_sound_preStar {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hsound : SoundTrans sys A embed Ps B)
    {p : P} {t : GTree sys.sym}
    (hlang : LangState B [origSat sys A (embed p)] t) :
    PreStar sys (LangConfig A embed Ps) (p, t) := by
  have hsem := prop1_sound_lang hsound hlang (origSat sys A (embed p)) (List.mem_cons_self ..)
  rw [satSem_orig sys A embed Ps _ rfl] at hsem
  cases hsem with
  | inl hex =>
      match hex with
      | Exists.intro p' (And.intro hp hpre) =>
          have hpeq : p' = p := hready.embed_inj hp
          subst hpeq; exact hpre
  | inr hlangA => exact preStar_iff_indPreStar.mpr (langState_base_indPreStar hready hlangA)

/-- Helper: extract a single substitution from `patChildSet sys A w` soundness. -/
private theorem patChildSet_single_subst {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (w : Term Sigma OVar)
    (hwBnd : forall x : OVar, Term.hasVar x w -> x.order <= sys.orderBound)
    (hwPat : (!w.isVar) = true -> Membership.mem (lhsPatSubterms sys) w)
    (g : GTree sys.sym)
    (hsem : forall s : SatState sys A, Membership.mem (patChildSet sys A w) s ->
      satSem sys A embed Ps s g) :
    Exists (fun tau : Subst Sigma OVar =>
      GroundSubstOn sys.sym (fun x => Term.hasVar x w) tau /\
      g.term = Term.subst tau w /\
      (forall x : OVar, Term.hasVar x w -> Exists (fun gx : GTree sys.sym => gx.term = tau x /\ True))) := by
  cases w with
  | var x =>
      have hxBnd : x.order <= sys.orderBound := hwBnd x (by simp [Term.hasVar])
      have hpat : Membership.mem (patChildSet sys A (.var x)) (univOrdSat sys A x.order hxBnd) := by
        dsimp only [patChildSet]; rw [dite_eq_left hxBnd]; exact List.mem_cons_self ..
      have hord : g.order = x.order := by
        have hs := hsem _ hpat
        rw [satSem_univOrd sys A embed Ps _ rfl] at hs; exact hs
      refine Exists.intro (fun _ => g.term) (And.intro ?_ (And.intro (Term.subst_var (fun _ => g.term) x).symm ?_))
      . intro y hy; simp only [Term.hasVar, Term.varList, List.mem_singleton] at hy
        subst hy; exact And.intro g.wellArity (And.intro hord g.ground)
      . intro _ _; exact Exists.intro g (And.intro rfl True.intro)
  | app c cs =>
      have hvMem : Membership.mem (lhsPatSubterms sys) (.app c cs) := hwPat rfl
      have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true := List.contains_iff_mem.mpr hvMem
      have hpat : Membership.mem (patChildSet sys A (.app c cs)) (patSat sys A (.app c cs) hvMem) := by
        dsimp only [patChildSet]; rw [dite_eq_left hvCt]; exact List.mem_cons_self ..
      have hs := hsem _ hpat
      rw [satSem_pat sys A embed Ps _ rfl] at hs
      match hs with
      | Exists.intro tau (And.intro hgs hterm) =>
          refine Exists.intro tau (And.intro hgs (And.intro hterm (fun x hx => ?_)))
          have hxgs := hgs x hx
          exact Exists.intro (GTree.mk (tau x) hxgs.1 hxgs.2.2) (And.intro rfl True.intro)

/-- Helper: combine child run trees of `A` from `satSem` when no child accepts an embedded state. -/
private theorem satOrigChildren_to_hasRun {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    {trA : ATATrans Sigma Q} (htrA : Membership.mem A.trans trA) :
    forall (csList : List (List Q)) (ts : List (GTree sys.sym)),
      (forall cs, Membership.mem csList cs -> Membership.mem trA.children cs) ->
      ListRel (fun S t => forall s : SatState sys A, Membership.mem S s -> satSem sys A embed Ps s t)
        (csList.map (List.map (origSat sys A))) ts ->
      ListRel (fun cs t => HasRun A cs t.term) csList ts
  | [], [], _, .nil => ListRel.nil
  | _ :: _, [], _, hrel => by cases hrel
  | [], _ :: _, _, hrel => by cases hrel
  | cs :: csList, t :: ts, hmemCs, .cons hhd htl => by
      have hcsMem : Membership.mem trA.children cs := hmemCs cs (List.mem_cons_self ..)
      have hforall : forall q : Q, Membership.mem cs q -> HasRun A [q] t.term := by
        intro q hq
        have hs := hhd (origSat sys A q) (List.mem_map.mpr (Exists.intro q (And.intro hq rfl)))
        rw [satSem_orig sys A embed Ps _ rfl] at hs
        cases hs with
        | inl hex =>
            match hex with
            | Exists.intro p (And.intro hp _) =>
                rw [<- hp] at hq
                exact False.elim (hready.no_incoming_to_P trA htrA cs hcsMem p hq)
        | inr hlang => exact hlang
      have hrun : HasRun A cs t.term := (hasRun_iff_forall_mem A t.wellArity cs).mpr hforall
      exact ListRel.cons hrun (satOrigChildren_to_hasRun hready htrA csList ts
        (fun c hc => hmemCs c (List.mem_cons_of_mem cs hc)) htl)

/-- Proposition 2: all initial transitions of `satAut0 sys A` satisfy `SoundTrans`. -/
theorem prop2_initial_sound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps) :
    SoundTrans sys A embed Ps (satAut0 sys A) := by
  intro tr htr ts hlen hrel
  dsimp only [satAut0] at htr
  cases List.mem_append.mp htr with
  | inr hpat =>
      simp only [satPatTrans, List.mem_filterMap] at hpat
      match hpat with
      | Exists.intro v (And.intro hv hvOpt) =>
          cases v with
          | var _ => cases hvOpt
          | app c cs =>
              have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true := List.contains_iff_mem.mpr hv
              dsimp only at hvOpt; rw [dite_eq_left hvCt] at hvOpt
              injection hvOpt with htrEq; subst htrEq
              have hwfPat := lhsPatSubterms_wf sys hv
              have hpd : PairwiseDisjointVars cs := pairwiseDisjointVars_of_isLinearTerm_app hwfPat.2.1
              have hsubVars : forall u : Term Sigma OVar, Membership.mem cs u ->
                  forall x : OVar, Term.hasVar x u -> x.order <= sys.orderBound := by
                intro u hu x hxu
                match lhsPatSubterms_prop sys hv with
                | And.intro _ (Exists.intro rl (And.intro hrl hsub)) =>
                    exact (sys.rules_wf rl hrl).2.2.2.2.1 x
                      (hasVar_of_subterm (subterm_child_of_subterm_app hsub hu) hxu)
              have hsubPats : forall u : Term Sigma OVar, Membership.mem cs u ->
                  (!u.isVar) = true -> Membership.mem (lhsPatSubterms sys) u := by
                intro u hu hnv
                match lhsPatSubterms_prop sys hv with
                | And.intro _ (Exists.intro rl (And.intro hrl hsub)) =>
                    exact mem_lhsPatSubterms_of_subterm sys hrl (subterm_child_of_subterm_app hsub hu) hnv
              rw [listRel_map_left] at hrel
              have hlistSubst : ListRel (fun u t => Exists (fun tau : Subst Sigma OVar =>
                  GroundSubstOn sys.sym (fun x => Term.hasVar x u) tau /\
                  t.term = Term.subst tau u /\
                  (forall x : OVar, Term.hasVar x u -> Exists (fun gx : GTree sys.sym => gx.term = tau x /\ True))))
                  cs ts := by
                have hgen : forall (us : List (Term Sigma OVar)) (gs : List (GTree sys.sym)),
                    (forall u, Membership.mem us u -> forall x, Term.hasVar x u -> x.order <= sys.orderBound) ->
                    (forall u, Membership.mem us u -> (!u.isVar) = true -> Membership.mem (lhsPatSubterms sys) u) ->
                    ListRel (fun u g => forall s, Membership.mem (patChildSet sys A u) s -> satSem sys A embed Ps s g)
                      us gs ->
                    ListRel (fun u g => Exists (fun tau : Subst Sigma OVar =>
                      GroundSubstOn sys.sym (fun x => Term.hasVar x u) tau /\
                      g.term = Term.subst tau u /\
                      (forall x : OVar, Term.hasVar x u -> Exists (fun gx : GTree sys.sym => gx.term = tau x /\ True))))
                      us gs := by
                  intro us gs hb hp hl; induction hl with
                  | nil => exact ListRel.nil
                  | @cons u1 g1 us1 gs1 hhd1 _ ih =>
                      exact ListRel.cons (patChildSet_single_subst u1
                        (hb u1 (List.mem_cons_self ..)) (hp u1 (List.mem_cons_self ..)) g1 hhd1)
                        (ih (fun w hw => hb w (List.mem_cons_of_mem u1 hw))
                          (fun w hw => hp w (List.mem_cons_of_mem u1 hw)))
                exact hgen cs ts hsubVars hsubPats hrel
              match combine_disjoint_substs (fun _ _ => True) cs ts hpd hlistSubst with
              | Exists.intro tau (And.intro hgs (And.intro hmap _)) =>
                  rw [satSem_pat sys A embed Ps _ rfl]
                  refine Exists.intro tau (And.intro ?_ ?_)
                  . intro x hx; simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx; exact hgs x hx
                  . simp only [GTree.mkApp, Term.subst_app, hmap]
  | inl h12 =>
      cases List.mem_append.mp h12 with
      | inr huniv =>
          simp only [satUnivTrans, List.mem_flatMap] at huniv
          match huniv with
          | Exists.intro m (And.intro _ hm2) =>
              split at hm2
              . rw [List.mem_map] at hm2
                match hm2 with
                | Exists.intro a (And.intro ha heq) =>
                    subst heq; rw [satSem_univOrd sys A embed Ps _ rfl]
                    dsimp only [satUnivSem]; rw [GTree.order_mkApp]
                    exact beq_iff_eq.mp (List.mem_filter.mp ha).2
              . cases hm2
      | inl horig =>
          simp only [satOrigTrans, List.mem_map] at horig
          match horig with
          | Exists.intro trA (And.intro htrA heq) =>
              subst heq; dsimp only at hlen hrel; dsimp only
              have hchRuns := satOrigChildren_to_hasRun hready htrA trA.children ts (fun _ h => h) hrel
              have hlenT : trA.children.length = (ts.map GTree.term).length := by
                rw [List.length_map]; exact listRel_length hchRuns
              have hzip : forall pr : Prod (List Q) (Term Sigma OVar),
                  Membership.mem (trA.children.zip (ts.map GTree.term)) pr -> HasRun A pr.1 pr.2 := by
                intro pr hpr
                have hgen : forall (css : List (List Q)) (gs : List (GTree sys.sym)),
                    ListRel (fun c g => HasRun A c g.term) css gs ->
                    forall pr', Membership.mem (css.zip (gs.map GTree.term)) pr' -> HasRun A pr'.1 pr'.2 := by
                  intro css gs hrl; induction hrl with
                  | nil => intro _ hp; cases hp
                  | @cons c1 g1 cs1 gs1 hc1 _ ih =>
                      intro pr' hp; simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
                      cases hp with
                      | inl hpEq => subst hpEq; exact hc1
                      | inr hpTl => exact ih pr' hpTl
                exact hgen trA.children ts hchRuns pr hpr
              match build_child_runTrees A trA.children (ts.map GTree.term) hlenT hzip with
              | Exists.intro rs (And.intro hrsMap hrsVal) =>
                  rw [satSem_orig sys A embed Ps _ rfl]
                  refine Or.inr (Exists.intro (RunTree.node [trA.state] rs) (And.intro rfl ?_))
                  simp only [GTree.mkApp]
                  rw [validRunTree_app_iff]
                  refine And.intro (by rw [List.length_map, hlen]) (And.intro
                    (by rw [<- List.length_map RunTree.root, hrsMap, hlenT, List.length_map])
                    (And.intro ?_ hrsVal))
                  rw [hrsMap]; exact setStep_singleton A htrA

/-- Helper: extract a single substitution from `satArgStateSet sys A rl.rhs rt u` soundness. -/
private theorem satArgStateSet_single_subst {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    {B : AltTreeAutomaton sys.sym (SatState sys A)} (hordB : B.stateOrd = satStateOrd sys A)
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {rt : RunTree (SatState sys A)} (hval : ValidRunTree B rt rl.rhs)
    (u : Term Sigma OVar) (hsub : Subterm rl.lhs.toTerm u) (huIs : IsVarOrRelGround u rl.rhs)
    (g : GTree sys.sym)
    (hsem : forall s : SatState sys A, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
      satSem sys A embed Ps s g) :
    Exists (fun sigma : Subst Sigma OVar =>
      GroundSubstOn sys.sym (fun x => Term.hasVar x u) sigma /\
      g.term = Term.subst sigma u /\
      (forall x : OVar, Term.hasVar x u -> Exists (fun gx : GTree sys.sym => gx.term = sigma x /\
        forall s : SatState sys A, Membership.mem (collectVarStates x rl.rhs rt) s ->
          satSem sys A embed Ps s gx))) := by
  have hwf := sys.rules_wf rl hrl
  cases u with
  | var x =>
      have hx_lhs : Term.hasVar x rl.lhs.toTerm := hasVar_of_subterm hsub (by simp [Term.hasVar])
      have hx_bnd : x.order <= sys.orderBound := hwf.2.2.2.2.1 x hx_lhs
      match satVarStateSet_nonempty sys A rl.rhs rt hx_bnd with
      | Exists.intro s0 hs0 =>
          have hs0Ord : satStateOrd sys A s0 = x.order := satVarStateSet_ord sys A hordB hval x s0 hs0
          have hgOrd : g.order = x.order := (satSem_order_eq hready s0 g (hsem s0 hs0)).trans hs0Ord
          refine Exists.intro (fun _ => g.term)
            (And.intro ?_ (And.intro (Term.subst_var (fun _ => g.term) x).symm (fun y hy => ?_)))
          . intro y hy; simp only [Term.hasVar, Term.varList, List.mem_singleton] at hy
            subst hy; exact And.intro g.wellArity (And.intro hgOrd g.ground)
          . refine Exists.intro g (And.intro rfl (fun s hs => ?_))
            simp only [Term.hasVar, Term.varList, List.mem_singleton] at hy; subst hy
            have hmemCanon : Membership.mem (canonSet (collectVarStates y rl.rhs rt)) s :=
              (mem_canonSet_iff (collectVarStates y rl.rhs rt) s).mpr hs
            have hisEmpty : forall (xs : List (SatState sys A)),
                Membership.mem xs s -> xs.isEmpty = false := by
              intro xs hm; cases xs with | nil => cases hm | cons _ _ => rfl
            have hnonEmpty : (canonSet (collectVarStates y rl.rhs rt)).isEmpty = false :=
              hisEmpty _ hmemCanon
            have hsVar : Membership.mem (satVarStateSet sys A rl.rhs rt y) s := by
              unfold satVarStateSet; dsimp only; rw [hnonEmpty]; simp only [Bool.false_eq_true, ite_false]
              exact hmemCanon
            exact hsem s hsVar
  | app c cs =>
      have hrg : RelGround (.app c cs) rl.rhs := by
        cases huIs with
        | inl hex => match hex with | Exists.intro _ h => cases h
        | inr hr => exact hr
      have hvMem : Membership.mem (lhsPatSubterms sys) (.app c cs) :=
        mem_lhsPatSubterms_of_subterm sys hrl hsub rfl
      have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true := List.contains_iff_mem.mpr hvMem
      have hpat : Membership.mem (satArgStateSet sys A rl.rhs rt (.app c cs)) (patSat sys A (.app c cs) hvMem) := by
        dsimp only [satArgStateSet]; rw [dite_eq_left hvCt]; exact List.mem_cons_self ..
      have hgSem := hsem _ hpat
      rw [satSem_pat sys A embed Ps _ rfl] at hgSem
      match hgSem with
      | Exists.intro tau (And.intro hgs hterm) =>
          refine Exists.intro tau (And.intro hgs (And.intro hterm (fun x hx => ?_)))
          have hxgs := hgs x hx
          refine Exists.intro (GTree.mk (tau x) hxgs.1 hxgs.2.2) (And.intro rfl (fun s hs => ?_))
          rw [collectVarStates_eq_nil_of_not_hasVar x rl.rhs rt (hrg x hx)] at hs; cases hs

/-- Helper: lift `satArgStateSet_single_subst` over a list of rule subterms `us`. -/
private theorem satArgStateSet_list_subst {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    {B : AltTreeAutomaton sys.sym (SatState sys A)} (hordB : B.stateOrd = satStateOrd sys A)
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {rt : RunTree (SatState sys A)} (hval : ValidRunTree B rt rl.rhs) :
    forall (us : List (Term Sigma OVar)) (ts : List (GTree sys.sym)),
      (forall u, Membership.mem us u -> Subterm rl.lhs.toTerm u /\ IsVarOrRelGround u rl.rhs) ->
      ListRel (fun u t => forall s : SatState sys A, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
        satSem sys A embed Ps s t) us ts ->
      ListRel (fun u t => Exists (fun sigma : Subst Sigma OVar =>
        GroundSubstOn sys.sym (fun x => Term.hasVar x u) sigma /\
        t.term = Term.subst sigma u /\
        (forall x : OVar, Term.hasVar x u -> Exists (fun gx : GTree sys.sym => gx.term = sigma x /\
          forall s : SatState sys A, Membership.mem (collectVarStates x rl.rhs rt) s ->
            satSem sys A embed Ps s gx)))) us ts
  | [], [], _, .nil => ListRel.nil
  | u :: us, g :: gs, hus, .cons hhd htl =>
      ListRel.cons (satArgStateSet_single_subst hready hordB hrl hval u
        (hus u (List.mem_cons_self ..)).1 (hus u (List.mem_cons_self ..)).2 g hhd)
        (satArgStateSet_list_subst hready hordB hrl hval us gs
          (fun w hw => hus w (List.mem_cons_of_mem u hw)) htl)

/-- Helper: flattening `(leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).flatMap Term.varList`
    equals `(leftArgs ++ lookArgs ++ rightArgs).flatMap Term.varList`. -/
private theorem deep_lhs_varList_eq {Sigma : Type} (leftArgs : List (Term Sigma OVar))
    (lookRoot : Sigma) (lookArgs rightArgs : List (Term Sigma OVar)) :
    (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).flatMap Term.varList =
    (leftArgs ++ lookArgs ++ rightArgs).flatMap Term.varList := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_app]

/-- Helper: subterm witness inside a `RuleLHS.deep` outer or lookahead list. -/
private theorem subterm_deep_left {Sigma : Type} (a : Sigma) (leftArgs : List (Term Sigma OVar))
    (lookRoot : Sigma) (lookArgs rightArgs : List (Term Sigma OVar))
    {u : Term Sigma OVar} (hu : Membership.mem (leftArgs ++ rightArgs) u) :
    Subterm (RuleLHS.deep a leftArgs lookRoot lookArgs rightArgs).toTerm u := by
  refine subterm_child_of_subterm_app (Subterm.refl _) ?_
  cases List.mem_append.mp hu with
  | inl hL => exact List.mem_append_left _ (List.mem_append_left _ hL)
  | inr hR => exact List.mem_append_right _ hR

/-- Helper: subterm witness inside a `RuleLHS.deep` lookahead list. -/
private theorem subterm_deep_look {Sigma : Type} (a : Sigma) (leftArgs : List (Term Sigma OVar))
    (lookRoot : Sigma) (lookArgs rightArgs : List (Term Sigma OVar))
    {v : Term Sigma OVar} (hv : Membership.mem lookArgs v) :
    Subterm (RuleLHS.deep a leftArgs lookRoot lookArgs rightArgs).toTerm v := by
  have h1 : Subterm (RuleLHS.deep a leftArgs lookRoot lookArgs rightArgs).toTerm (.app lookRoot lookArgs) :=
    subterm_child_of_subterm_app (Subterm.refl _)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  exact Subterm.trans h1 (strictSubterm_app_iff.mpr (Exists.intro v (And.intro hv (Subterm.refl v)))).toSubterm

/-- Helper: convert `ListRel` on `satArgStateSet` trees to raw `satRawMemCond` trees by induction. -/
private theorem listRel_satArg_to_raw {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (rl : AOTPSRule sys.sym P) (rt : RunTree (SatState sys A)) (ord : Nat) :
    forall (us : List (Term Sigma OVar)) (gs : List (GTree sys.sym)),
      (forall u, Membership.mem us u -> forall s', Membership.mem (satArgStateSet sys A rl.rhs rt u) s' ->
        forall idx' sets', s'.1 = .deep idx' sets' -> ord < satStateOrd sys A s') ->
      ListRel (fun S t => forall s, Membership.mem S s -> satSem sys A embed Ps s t)
        (us.map (satArgStateSet sys A rl.rhs rt)) gs ->
      ListRel (fun Rs tr => forall r, Membership.mem Rs r ->
        satRawMemCond sys A embed Ps ord (fun s' _ t' => satSem sys A embed Ps s' t') r tr)
        ((us.map (satArgStateSet sys A rl.rhs rt)).map (List.map Subtype.val)) gs
  | [], [], _, .nil => ListRel.nil
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | u :: us, g :: gs, hguard, .cons hhd htl => by
      refine ListRel.cons (fun r hr => ?_)
        (listRel_satArg_to_raw sys A embed Ps rl rt ord us gs
          (fun w hw => hguard w (List.mem_cons_of_mem u hw)) htl)
      match (List.mem_map (f := @Subtype.val (RawSatState Sigma P Q) _)).mp hr with
      | Exists.intro s' (And.intro hs' hrEq) =>
          subst hrEq
          exact satRawMemCond_of_satSem sys A embed Ps ord s' g
            (hguard u (List.mem_cons_self ..) s' hs') (hhd s' hs')

/-- Helper: convert raw `satRawMemCond` trees back to `ListRel` on `satArgStateSet` trees. -/
private theorem listRel_raw_to_satArg {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (rl : AOTPSRule sys.sym P) (rt : RunTree (SatState sys A)) (ord : Nat) :
    forall (us : List (Term Sigma OVar)) (gs : List (GTree sys.sym)),
      ListRel (fun Rs tr => forall r, Membership.mem Rs r ->
        satRawMemCond sys A embed Ps ord (fun s' _ t' => satSem sys A embed Ps s' t') r tr)
        ((us.map (satArgStateSet sys A rl.rhs rt)).map (List.map Subtype.val)) gs ->
      ListRel (fun u g => forall s, Membership.mem (satArgStateSet sys A rl.rhs rt u) s ->
        satSem sys A embed Ps s g) us gs
  | [], [], .nil => ListRel.nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: us, _ :: gs, .cons hhd htl =>
      ListRel.cons (fun s' hs' => satSem_of_satRawMemCond sys A embed Ps ord s' _
        (hhd s'.1 (List.mem_map.mpr (Exists.intro s' (And.intro hs' rfl)))))
        (listRel_raw_to_satArg sys A embed Ps rl rt ord us gs htl)

/-- Proposition 3: one round of saturation `satStepTrans` preserves `SoundTrans` under `SaturationReady`. -/
theorem prop3_step_sound {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    {B : AltTreeAutomaton sys.sym (SatState sys A)}
    (hordB : B.stateOrd = satStateOrd sys A)
    (hsound : SoundTrans sys A embed Ps B) :
    forall tr : ATATrans Sigma (SatState sys A), Membership.mem (satStepTrans sys A embed B) tr ->
      forall (ts : List (GTree sys.sym)) (hlen : ts.length = sys.sym.rank tr.sym),
        ListRel (fun S t => forall s : SatState sys A, Membership.mem S s -> satSem sys A embed Ps s t)
          tr.children ts ->
        satSem sys A embed Ps tr.state (GTree.mkApp sys.sym tr.sym ts hlen) := by
  intro tr htr ts hlen hrel
  unfold satStepTrans at htr; rw [List.mem_flatMap] at htr
  match htr with
  | Exists.intro pair (And.intro hpair htr2) =>
      cases pair with | mk idx rl =>
      match (mem_indexedRules_iff sys idx rl).mp hpair with
      | Exists.intro hi hrlIdx =>
          have hrl : Membership.mem sys.rules rl := by rw [<- hrlIdx]; exact List.getElem_mem hi
          have hwf := sys.rules_wf rl hrl
          rw [List.mem_flatMap] at htr2
          match htr2 with
          | Exists.intro rt (And.intro hrt htr3) =>
              have hrtSnd := enumRunTrees_sound B rl.rhs _ rt hrt
              have hroot : rt.root = rl.dst.map (fun q => origSat sys A (embed q)) := hrtSnd.1
              have hval : ValidRunTree B rt rl.rhs := hrtSnd.2
              have finishRule : forall (tFull : GTree sys.sym) (sigma : Subst Sigma OVar),
                  GroundSubstOn sys.sym (fun x => Term.hasVar x rl.lhs.toTerm) sigma ->
                  tFull.term = Term.subst sigma rl.lhs.toTerm ->
                  (forall x : OVar, Term.hasVar x rl.lhs.toTerm ->
                    Exists (fun gx : GTree sys.sym => gx.term = sigma x /\
                      forall s : SatState sys A, Membership.mem (collectVarStates x rl.rhs rt) s ->
                        satSem sys A embed Ps s gx)) ->
                  PreStar sys (LangConfig A embed Ps) (rl.src, tFull) := by
                intro tFull sigma hgsLhs htFull hcol
                have hgsRhs : GroundSubstOn sys.sym (fun x => Term.hasVar x rl.rhs) sigma :=
                  fun x hx => hgsLhs x (hwf.2.2.2.1 x hx)
                have hvarRhs : forall (x : OVar) (hx : Term.hasVar x rl.rhs) (s : SatState sys A),
                    Membership.mem (collectVarStates x rl.rhs rt) s ->
                    satSem sys A embed Ps s (GTree.mk (sigma x) (hgsRhs x hx).1 (hgsRhs x hx).2.2) := by
                  intro x hx s hs
                  match hcol x (hwf.2.2.2.1 x hx) with
                  | Exists.intro gx (And.intro hgxTerm hgxSem) =>
                      have heq : (GTree.mk (sigma x) (hgsRhs x hx).1 (hgsRhs x hx).2.2 : GTree sys.sym) = gx :=
                        GTree.ext hgxTerm.symm
                      rw [heq]; exact hgxSem s hs
                have hsemRhs := prop1_validRunTree_sound_subst hsound rl.rhs rt sigma hwf.2.1 hgsRhs hval hvarRhs
                let uG : GTree sys.sym := OTerm.substGTreeOn { term := rl.rhs, wellArity := hwf.2.1 } sigma hgsRhs
                have hdst : forall cfg, Membership.mem (rl.dst.map (fun q => (q, uG))) cfg ->
                    IndPreStar sys (LangConfig A embed Ps) cfg := by
                  intro cfg hcfg; rw [List.mem_map] at hcfg
                  match hcfg with
                  | Exists.intro q (And.intro hq hcfgEq) =>
                      subst hcfgEq
                      have hqRoot : Membership.mem rt.root (origSat sys A (embed q)) := by
                        rw [hroot, List.mem_map]; exact Exists.intro q (And.intro hq rfl)
                      have hsemQ := hsemRhs (origSat sys A (embed q)) hqRoot
                      rw [satSem_orig sys A embed Ps _ rfl] at hsemQ
                      cases hsemQ with
                      | inl hex =>
                          match hex with
                          | Exists.intro q' (And.intro hqEq hpre) =>
                              have hq' := hready.embed_inj hqEq
                              subst hq'; exact preStar_iff_indPreStar.mp hpre
                      | inr hlangA => exact langState_base_indPreStar hready hlangA
                have hstepCfg : StepCfg sys (rl.src, tFull) (rl.dst.map (fun q => (q, uG))) :=
                  Exists.intro rl (And.intro hrl (And.intro rfl (Exists.intro sigma
                    (And.intro hgsLhs (And.intro htFull (Exists.intro uG (And.intro rfl rfl)))))))
                exact preStar_iff_indPreStar.mpr (IndPreStar.step hstepCfg hdst)
              cases hlhs : rl.lhs with
              | shallow a args =>
                  unfold satRuleTrans at htr3; rw [hlhs] at htr3
                  simp only [List.mem_singleton] at htr3; subst htr3
                  dsimp only at hlen hrel; dsimp only
                  rw [listRel_map_left] at hrel
                  unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                  have hsub : forall u, Membership.mem args u ->
                      Subterm rl.lhs.toTerm u /\ IsVarOrRelGround u rl.rhs := by
                    intro u hu
                    exact And.intro (by rw [hlhs]; exact subterm_child_of_subterm_app (Subterm.refl _) hu)
                      (hwf.2.2.2.2.2 u hu)
                  have hpd : PairwiseDisjointVars args := by
                    have hlin := hwf.2.2.1; rw [RuleLHS.toTerm] at hlin
                    exact pairwiseDisjointVars_of_isLinearTerm_app hlin
                  match combine_disjoint_substs
                      (fun x gx => forall s, Membership.mem (collectVarStates x rl.rhs rt) s ->
                        satSem sys A embed Ps s gx) args ts hpd
                      (satArgStateSet_list_subst hready hordB hrl hval args ts hsub hrel) with
                  | Exists.intro sigma (And.intro hgs (And.intro hmap hcol)) =>
                      have hgsLhs : GroundSubstOn sys.sym (fun x => Term.hasVar x rl.lhs.toTerm) sigma := by
                        intro x hx; rw [hlhs, RuleLHS.toTerm] at hx
                        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
                        exact hgs x hx
                      have hterm : (GTree.mkApp sys.sym a ts hlen).term = Term.subst sigma rl.lhs.toTerm := by
                        rw [hlhs, RuleLHS.toTerm]; simp only [GTree.mkApp, Term.subst_app, hmap]
                      have hcolLhs : forall x, Term.hasVar x rl.lhs.toTerm ->
                          Exists (fun gx : GTree sys.sym => gx.term = sigma x /\
                            forall s, Membership.mem (collectVarStates x rl.rhs rt) s ->
                              satSem sys A embed Ps s gx) := by
                        intro x hx; rw [hlhs, RuleLHS.toTerm] at hx
                        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
                        match hx with | Exists.intro u (And.intro hu hxu) => exact hcol u hu x hxu
                      rw [satSem_orig sys A embed Ps _ rfl]
                      exact Or.inl (Exists.intro rl.src (And.intro rfl (finishRule _ sigma hgsLhs hterm hcolLhs)))
              | deep a leftArgs lookRoot lookArgs rightArgs =>
                  unfold satRuleTrans at htr3; rw [hlhs] at htr3; dsimp only at htr3
                  cases hopt : mkSatStateOpt sys A (RawSatState.deep idx
                      (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                        (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) with
                  | none => rw [hopt] at htr3; cases htr3
                  | some deepQ =>
                      rw [hopt] at htr3; dsimp only at htr3
                      have hdeepVal : deepQ.1 = RawSatState.deep idx
                          (((leftArgs ++ rightArgs).map (satArgStateSet sys A rl.rhs rt)).map
                            (List.map Subtype.val)) := by
                        dsimp only [mkSatStateOpt] at hopt
                        split at hopt
                        . injection hopt with hdeq; rw [<- hdeq, List.map_append]
                        . cases hopt
                      have hdeepOrd : satStateOrd sys A deepQ = sys.sym.ord lookRoot := by
                        dsimp only [satStateOrd]; rw [hdeepVal]; dsimp only [rawSatOrd]
                        have hsome : sys.rules[idx]? = some rl :=
                          (List.getElem?_eq_getElem hi).trans (congrArg some hrlIdx)
                        rw [hsome]; dsimp only; rw [hlhs]; rfl
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at htr3
                      cases htr3 with
                      | inl htop =>
                          subst htop; dsimp only at hlen hrel; dsimp only
                          rw [List.append_assoc] at hrel
                          match listRel_append_split _ (leftArgs.map (satArgStateSet sys A rl.rhs rt))
                              ([deepQ] :: rightArgs.map (satArgStateSet sys A rl.rhs rt)) ts hrel with
                          | Exists.intro leftTrees (Exists.intro midRight (And.intro htsEq
                              (And.intro hlenL (And.intro _ (And.intro hrelL hrelMR))))) =>
                              cases midRight with
                              | nil => cases hrelMR
                              | cons tMid rightTrees =>
                                  cases hrelMR with
                                  | cons hmid hrelR =>
                                      have hlenR : rightTrees.length = rightArgs.length := by
                                        have hl := listRel_length hrelR; rw [List.length_map] at hl; exact hl.symm
                                      have hdeepSem := hmid deepQ (List.mem_cons_self ..)
                                      rw [satSem_deep sys A embed Ps deepQ hdeepVal] at hdeepSem
                                      match hdeepSem with
                                      | Exists.intro rl2 (And.intro hsome2 (And.intro _ hdeepBody)) =>
                                          have hsome1 : sys.rules[idx]? = some rl :=
                                            (List.getElem?_eq_getElem hi).trans (congrArg some hrlIdx)
                                          have hrlEq : rl2 = rl := Option.some.inj (hsome2.symm.trans hsome1)
                                          rw [hrlEq, hlhs] at hdeepBody; dsimp only at hdeepBody
                                          have hlenFull :
                                              (leftTrees ++ [tMid] ++ rightTrees).length = sys.sym.rank a := by
                                            rw [<- hlen, htsEq]
                                            simp only [List.append_assoc, List.cons_append, List.nil_append]
                                          have hrawOuter : ListRel (fun Rs tr => forall r, Membership.mem Rs r ->
                                              satRawMemCond sys A embed Ps (satStateOrd sys A deepQ)
                                                (fun s' _ t' => satSem sys A embed Ps s' t') r tr)
                                              (((leftArgs ++ rightArgs).map (satArgStateSet sys A rl.rhs rt)).map
                                                (List.map Subtype.val)) (leftTrees ++ rightTrees) := by
                                            have hLR := listRel_append_merge _ hrelL hrelR
                                            rw [<- List.map_append] at hLR
                                            refine listRel_satArg_to_raw sys A embed Ps rl rt (satStateOrd sys A deepQ)
                                              (leftArgs ++ rightArgs) (leftTrees ++ rightTrees)
                                              (fun u hu s' hs' idx' sets' hdeep' => ?_) hLR
                                            rw [hdeepOrd]
                                            exact satArgStateSet_deep_gt_ord sys A hordB hrl hlhs hval hu hs'
                                              idx' sets' hdeep'
                                          have hpre := hdeepBody leftTrees rightTrees
                                            (hlenL.trans (List.length_map ..)) hlenR hrawOuter hlenFull
                                          have hgeq : GTree.mkApp sys.sym a ts hlen =
                                              GTree.mkApp sys.sym a (leftTrees ++ [tMid] ++ rightTrees) hlenFull := by
                                            apply GTree.ext
                                            simp only [GTree.mkApp, htsEq, List.append_assoc,
                                              List.cons_append, List.nil_append]
                                          rw [satSem_orig sys A embed Ps _ rfl, hgeq]
                                          exact Or.inl (Exists.intro rl.src (And.intro rfl hpre))
                      | inr hlook =>
                          subst hlook; dsimp only at hlen hrel; dsimp only
                          rw [satSem_deep sys A embed Ps deepQ hdeepVal]
                          have hsome : sys.rules[idx]? = some rl :=
                            (List.getElem?_eq_getElem hi).trans (congrArg some hrlIdx)
                          refine Exists.intro rl (And.intro hsome (And.intro
                            (by rw [hlhs]; dsimp only [lhsLookOrder]; rw [GTree.order_mkApp]) ?_))
                          rw [hlhs]; dsimp only
                          intro leftTrees rightTrees hlenL hlenR houterRel hlenFull
                          have houterArgs := listRel_raw_to_satArg sys A embed Ps rl rt (satStateOrd sys A deepQ)
                            (leftArgs ++ rightArgs) (leftTrees ++ rightTrees) houterRel
                          match listRel_append_split _ leftArgs rightArgs (leftTrees ++ rightTrees) houterArgs with
                          | Exists.intro lTs (Exists.intro rTs (And.intro hlrEq
                              (And.intro hlL (And.intro hlR (And.intro hsemL hsemR))))) =>
                              have hltEq : lTs = leftTrees :=
                                List.append_inj_left hlrEq.symm (hlL.trans hlenL.symm)
                              have hrtEq : rTs = rightTrees :=
                                List.append_inj_right hlrEq.symm (hlL.trans hlenL.symm)
                              rw [hltEq] at hsemL; rw [hrtEq] at hsemR
                              rw [listRel_map_left] at hrel
                              have hsemAll := listRel_append_merge _ (listRel_append_merge _ hsemL hrel) hsemR
                              unfold AOTPSRule.WellFormed at hwf; rw [hlhs] at hwf
                              have hsubAll : forall u, Membership.mem (leftArgs ++ lookArgs ++ rightArgs) u ->
                                  Subterm rl.lhs.toTerm u /\ IsVarOrRelGround u rl.rhs := by
                                intro u hu
                                cases List.mem_append.mp hu with
                                | inl hu12 =>
                                    cases List.mem_append.mp hu12 with
                                    | inl huL =>
                                        exact And.intro (by
                                          rw [hlhs]
                                          exact subterm_deep_left a leftArgs lookRoot lookArgs rightArgs
                                            (List.mem_append_left _ huL))
                                          (hwf.2.2.2.2.2.1 u (List.mem_append_left _ huL))
                                    | inr huLook =>
                                        exact And.intro (by
                                          rw [hlhs]
                                          exact subterm_deep_look a leftArgs lookRoot lookArgs rightArgs huLook)
                                          (hwf.2.2.2.2.2.2.1 u huLook)
                                | inr huR =>
                                    exact And.intro (by
                                      rw [hlhs]
                                      exact subterm_deep_left a leftArgs lookRoot lookArgs rightArgs
                                        (List.mem_append_right _ huR))
                                      (hwf.2.2.2.2.2.1 u (List.mem_append_right _ huR))
                              have hpd : PairwiseDisjointVars (leftArgs ++ lookArgs ++ rightArgs) := by
                                have hlin := hwf.2.2.1; rw [RuleLHS.toTerm] at hlin
                                unfold IsLinearTerm at hlin; rw [Term.varList_app, deep_lhs_varList_eq] at hlin
                                exact nodup_flatMap_varList_pairwiseDisjointVars _ hlin
                              match combine_disjoint_substs (fun x gx => forall s,
                                  Membership.mem (collectVarStates x rl.rhs rt) s -> satSem sys A embed Ps s gx)
                                  (leftArgs ++ lookArgs ++ rightArgs) (leftTrees ++ ts ++ rightTrees) hpd
                                  (satArgStateSet_list_subst hready hordB hrl hval _ _ hsubAll hsemAll) with
                              | Exists.intro sigma (And.intro hgs (And.intro hmap hcol)) =>
                                  have hgsLhs : GroundSubstOn sys.sym (fun x => Term.hasVar x rl.lhs.toTerm) sigma := by
                                    intro x hx; rw [hlhs, RuleLHS.toTerm] at hx
                                    simp only [Term.hasVar, Term.varList_app, deep_lhs_varList_eq] at hx
                                    rw [List.mem_flatMap] at hx
                                    exact hgs x hx
                                  have hmapSplit :
                                      leftTrees.map GTree.term = leftArgs.map (Term.subst sigma) /\
                                      ts.map GTree.term = lookArgs.map (Term.subst sigma) /\
                                      rightTrees.map GTree.term = rightArgs.map (Term.subst sigma) := by
                                    simp only [List.map_append] at hmap
                                    have hl2 : (ts.map GTree.term).length =
                                        (lookArgs.map (Term.subst sigma)).length := by
                                      rw [List.length_map, List.length_map, hlen]
                                      have hwaLook : (Term.app lookRoot lookArgs).WellArity sys.sym.rank := by
                                        have h1 := hwf.1; rw [RuleLHS.toTerm] at h1
                                        cases h1 with | app _ hm => exact hm _ (by simp)
                                      cases hwaLook with | app hl _ => exact hl.symm
                                    have hl12 : (leftTrees.map GTree.term ++ ts.map GTree.term).length =
                                        (leftArgs.map (Term.subst sigma) ++
                                          lookArgs.map (Term.subst sigma)).length := by
                                      simp only [List.length_append, List.length_map, hlenL]
                                      rw [List.length_map, List.length_map] at hl2
                                      exact congrArg (Nat.add leftArgs.length) hl2
                                    have h12 := List.append_inj_left hmap hl12
                                    have hR := List.append_inj_right hmap hl12
                                    have hl1 : (leftTrees.map GTree.term).length =
                                        (leftArgs.map (Term.subst sigma)).length := by
                                      rw [List.length_map, List.length_map, hlenL]
                                    exact And.intro (List.append_inj_left h12 hl1)
                                      (And.intro (List.append_inj_right h12 hl1) hR)
                                  have hterm : (GTree.mkApp sys.sym a
                                      (leftTrees ++ [GTree.mkApp sys.sym lookRoot ts hlen] ++ rightTrees)
                                      hlenFull).term = Term.subst sigma rl.lhs.toTerm := by
                                    rw [hlhs, RuleLHS.toTerm]
                                    simp only [GTree.mkApp, List.map_append, List.map_cons, List.map_nil,
                                      Term.subst_app, hmapSplit.1, hmapSplit.2.1, hmapSplit.2.2]
                                  have hcolLhs : forall x, Term.hasVar x rl.lhs.toTerm ->
                                      Exists (fun gx : GTree sys.sym => gx.term = sigma x /\
                                        forall s, Membership.mem (collectVarStates x rl.rhs rt) s ->
                                          satSem sys A embed Ps s gx) := by
                                    intro x hx; rw [hlhs, RuleLHS.toTerm] at hx
                                    simp only [Term.hasVar, Term.varList_app, deep_lhs_varList_eq] at hx
                                    rw [List.mem_flatMap] at hx
                                    match hx with | Exists.intro u (And.intro hu hxu) => exact hcol u hu x hxu
                                  exact finishRule _ sigma hgsLhs hterm hcolLhs

/-- Lemma 14: every transition in `satAutB` satisfies `SoundTrans`, and `satAutB` accepts only
    configurations in `PreStar sys (LangConfig A embed Ps)`. -/
theorem lem14_satAutB_sound {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps) :
    SoundTrans sys A embed Ps (satAutB sys A embed hready.rule_ord_match) /\
    forall (p : P) (t : GTree sys.sym),
      LangState (satAutB sys A embed hready.rule_ord_match) [origSat sys A (embed p)] t ->
      PreStar sys (LangConfig A embed Ps) (p, t) := by
  have hsoundAll : forall tr : ATATrans Sigma (SatState sys A),
      SatIndTrans sys A embed tr ->
      forall (ts : List (GTree sys.sym)) (hlen : ts.length = sys.sym.rank tr.sym),
        ListRel (fun S t => forall s : SatState sys A, Membership.mem S s -> satSem sys A embed Ps s t)
          tr.children ts ->
        satSem sys A embed Ps tr.state (GTree.mkApp sys.sym tr.sym ts hlen) := by
    intro tr hind; induction hind with
    | base h0 => exact prop2_initial_sound hready _ h0
    | @step cur hcurOrd _ tr' htrStep ih =>
        exact prop3_step_sound hready hcurOrd ih tr' htrStep
  have hsoundB : SoundTrans sys A embed Ps (satAutB sys A embed hready.rule_ord_match) :=
    fun tr htr => hsoundAll tr ((mem_satAutB_iff_satTrans sys A embed hready.rule_ord_match tr).mp htr)
  refine And.intro hsoundB (fun p t hlang => prop1_sound_preStar hready hsoundB hlang)

/-- Helper: lift `forall q in Ps, HasRun B [f q] t` into `HasRun B (Ps.map f) t`. -/
private theorem hasRun_map_of_forall {Sigma Q : Type} {sym : OrdSym Sigma} {B : AltTreeAutomaton sym Q}
    {alpha : Type} (f : alpha -> Q) {t : Term Sigma OVar} (hwa : t.WellArity sym.rank) :
    forall xs : List alpha,
      (forall q : alpha, Membership.mem xs q -> HasRun B [f q] t) ->
      HasRun B (xs.map f) t
  | [], _ => hasRun_empty B hwa
  | x :: xs, hf => by
      rw [List.map_cons]
      have h1 : HasRun B ([f x] ++ xs.map f) t :=
        (hasRun_append_iff hwa).mpr (And.intro (hf x (List.mem_cons_self ..))
          (hasRun_map_of_forall f hwa xs (fun y hy => hf y (List.mem_cons_of_mem x hy))))
      exact h1

/-- Helper: build `ListRel (fun S t => HasRun B S t)` from `satArgStateSet` along a rule LHS subterm list. -/
private theorem build_satArg_runs {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q}
    {hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym}
    {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {rt : RunTree (SatState sys A)} {sigma : Subst Sigma OVar}
    (hvarRuns : forall x : OVar, Term.hasVar x rl.lhs.toTerm ->
      HasRun (satAutB sys A embed hordMatch) (satVarStateSet sys A rl.rhs rt x) (sigma x))
    (hgs : GroundSubstOn sys.sym (fun x => Term.hasVar x rl.lhs.toTerm) sigma) :
    forall us : List (Term Sigma OVar),
      (forall u, Membership.mem us u -> Subterm rl.lhs.toTerm u) ->
      forall pr : Prod (List (SatState sys A)) (Term Sigma OVar),
        Membership.mem ((us.map (satArgStateSet sys A rl.rhs rt)).zip (us.map (Term.subst sigma))) pr ->
        HasRun (satAutB sys A embed hordMatch) pr.1 pr.2 := by
  intro us hsub pr hpr
  induction us with
  | nil => cases hpr
  | cons u us' ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hpr
      cases hpr with
      | inl heq =>
          subst heq
          have huSub : Subterm rl.lhs.toTerm u := hsub u (List.mem_cons_self ..)
          cases u with
          | var x =>
              rw [Term.subst_var]
              exact hvarRuns x (hasVar_of_subterm huSub (by simp [Term.hasVar]))
          | app c cs =>
              have hvMem : Membership.mem (lhsPatSubterms sys) (.app c cs) :=
                mem_lhsPatSubterms_of_subterm sys hrl huSub rfl
              have hvCt : (lhsPatSubterms sys).contains (.app c cs) = true := List.contains_iff_mem.mpr hvMem
              have hpatEq : satArgStateSet sys A rl.rhs rt (.app c cs) = patChildSet sys A (.app c cs) := rfl
              rw [hpatEq]
              refine patChildSet_hasRun_subst (fun _ h => satAut0_sub_satAutB sys A embed hordMatch _
                (List.mem_append_left _ (List.mem_append_right _ h)))
                (fun _ h => satAut0_sub_satAutB sys A embed hordMatch _ (List.mem_append_right _ h))
                hrl (.app c cs) huSub sigma (fun x hx => hgs x (hasVar_of_subterm huSub hx))
      | inr htl => exact ih (fun w hw => hsub w (List.mem_cons_of_mem u hw)) htl

/-- Helper: one backward `StepCfg` step preserves acceptance in `satAutB`. -/
theorem satAutB_step_complete {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q}
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
    {p : P} {t : GTree sys.sym} {U : List (AOTPSConfig sys.sym P)}
    (hstep : StepCfg sys (p, t) U)
    (hnext : forall cfg : AOTPSConfig sys.sym P, Membership.mem U cfg ->
      LangState (satAutB sys A embed hordMatch) [origSat sys A (embed cfg.1)] cfg.2) :
    LangState (satAutB sys A embed hordMatch) [origSat sys A (embed p)] t := by
  let B := satAutB sys A embed hordMatch
  match hstep with
  | Exists.intro rl (And.intro hrl (And.intro hsrc
      (Exists.intro sigma (And.intro hgs (And.intro hterm
        (Exists.intro u (And.intro huTerm hU))))))) =>
      have hwf := sys.rules_wf rl hrl
      have hdstRun : HasRun B (rl.dst.map (fun q => origSat sys A (embed q))) u.term := by
        refine hasRun_map_of_forall (fun q => origSat sys A (embed q)) u.wellArity rl.dst (fun q hq => ?_)
        exact hnext (q, u) (by rw [hU, List.mem_map]; exact Exists.intro q (And.intro hq rfl))
      rw [huTerm] at hdstRun
      match hdstRun with
      | Exists.intro rtFull (And.intro hrtRoot hrtVal) =>
          have hgsRhs : GroundSubstOn sys.sym (fun x => Term.hasVar x rl.rhs) sigma :=
            fun x hx => hgs x (hwf.2.2.2.1 x hx)
          let rtRes := restrictRunTree rl.rhs rtFull
          have hres := restrictRunTree_valid B sigma rl.rhs hwf.2.1 hgsRhs rtFull hrtVal
          have hresRoot : rtRes.root = rl.dst.map (fun q => origSat sys A (embed q)) := hres.1.trans hrtRoot
          match enumRunTrees_complete B rl.rhs hwf.2.1 rtRes (rl.dst.map (fun q => origSat sys A (embed q)))
              hres.2 (by rw [hresRoot]; exact setSub_refl _) with
          | Exists.intro rt (And.intro hrtEnum hvarSub) =>
              have hrtB := enumRunTrees_sound B rl.rhs _ rt hrtEnum
              have hvarRuns : forall x : OVar, Term.hasVar x rl.lhs.toTerm ->
                  HasRun B (satVarStateSet sys A rl.rhs rt x) (sigma x) := by
                intro x hxLhs
                have hxBnd : x.order <= sys.orderBound := hwf.2.2.2.2.1 x hxLhs
                have hxGs := hgs x hxLhs
                let gx : GTree sys.sym := GTree.mk (sigma x) hxGs.1 hxGs.2.2
                cases he : (canonSet (collectVarStates x rl.rhs rt)).isEmpty with
                | true =>
                    have hvarEq : satVarStateSet sys A rl.rhs rt x = [univOrdSat sys A x.order hxBnd] := by
                      unfold satVarStateSet; dsimp only; rw [he]; simp only [ite_true, dite_eq_left hxBnd]
                    rw [hvarEq]
                    exact univOrd_hasRun (fun _ h => satAut0_sub_satAutB sys A embed hordMatch _
                      (List.mem_append_left _ (List.mem_append_right _ h))) hxBnd (t := gx) hxGs.2.1
                | false =>
                    have hvarEq : satVarStateSet sys A rl.rhs rt x = canonSet (collectVarStates x rl.rhs rt) := by
                      unfold satVarStateSet; dsimp only; rw [he]; simp only [Bool.false_eq_true, ite_false]
                    rw [hvarEq]
                    have hcan : SetSub (canonSet (collectVarStates x rl.rhs rt)) (collectVarStates x rl.rhs rt) :=
                      fun s hs => (mem_canonSet_iff (collectVarStates x rl.rhs rt) s).mp hs
                    have hcolAccepts : HasRun B (collectVarStates x rl.rhs rt) (sigma x) := by
                      refine (hasRun_iff_forall_mem B hxGs.1 _).mpr (fun s hs => ?_)
                      have hsRes : Membership.mem (collectVarStates x rl.rhs rtRes) s := hvarSub x s hs
                      exact collectVarStates_restrict_accepts B sigma rl.rhs hwf.2.1 hgsRhs rtFull hrtVal (x, s) hsRes
                    exact hasRun_mono hxGs.1 hcan hcolAccepts
              have hexIdx : Exists (fun idx : Nat => Exists (fun hi : idx < sys.rules.length =>
                  sys.rules[idx]'hi = rl)) := by
                have hlen0 : forall (rs : List (AOTPSRule sys.sym P)), Membership.mem rs rl ->
                    Exists (fun k => Exists (fun hk : k < rs.length => rs[k]'hk = rl)) := by
                  intro rs hm; induction rs with
                  | nil => cases hm
                  | cons r0 rs' ih =>
                      cases List.mem_cons.mp hm with
                      | inl h0 => exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ rs'.length) h0.symm)
                      | inr h1 =>
                          match ih h1 with
                          | Exists.intro k (Exists.intro hk hget) =>
                              exact Exists.intro (k + 1) (Exists.intro (Nat.succ_lt_succ hk) hget)
                exact hlen0 sys.rules hrl
              match hexIdx with
              | Exists.intro idx (Exists.intro hi hrlIdx) =>
                  have hpairMem : Membership.mem (indexedRules sys) (idx, rl) :=
                    (mem_indexedRules_iff sys idx rl).mpr (Exists.intro hi hrlIdx)
                  have hruleInB : forall tr, Membership.mem (satRuleTrans sys A embed idx rl rt) tr ->
                      Membership.mem B.trans tr := by
                    intro tr htr
                    refine satAutB_closed sys A embed hordMatch tr ?_
                    unfold satStepTrans; rw [List.mem_flatMap]
                    exact Exists.intro (idx, rl) (And.intro hpairMem (List.mem_flatMap.mpr (Exists.intro rt
                      (And.intro hrtEnum htr))))
                  have hres : HasRun B [origSat sys A (embed rl.src)] (Term.subst sigma rl.lhs.toTerm) := by
                    cases hlhs : rl.lhs with
                    | shallow a args =>
                        let tr : ATATrans Sigma (SatState sys A) :=
                          { state := origSat sys A (embed rl.src)
                            sym := a
                            children := args.map (satArgStateSet sys A rl.rhs rt) }
                        have htrB : Membership.mem B.trans tr := by
                          refine hruleInB tr ?_
                          unfold satRuleTrans; rw [hlhs]; exact List.mem_cons_self ..
                        have hzip := build_satArg_runs hrl hvarRuns hgs args (fun u hu => by
                          rw [hlhs]; exact subterm_child_of_subterm_app (Subterm.refl _) hu)
                        have hclen : tr.children.length = (args.map (Term.subst sigma)).length := by
                          dsimp only [tr]; rw [List.length_map, List.length_map]
                        match build_child_runTrees B tr.children (args.map (Term.subst sigma)) hclen hzip with
                        | Exists.intro cs (And.intro hcsMap hcsVal) =>
                            have hwaL := hwf.1; rw [hlhs, RuleLHS.toTerm] at hwaL
                            cases hwaL with | app hlenA _ =>
                            rw [RuleLHS.toTerm, Term.subst_app]
                            refine Exists.intro (.node [origSat sys A (embed rl.src)] cs) (And.intro rfl ?_)
                            rw [validRunTree_app_iff]
                            refine And.intro (by rw [List.length_map, hlenA]) (And.intro
                              (by rw [<- List.length_map RunTree.root, hcsMap]; dsimp only [tr]
                                  rw [List.length_map, List.length_map])
                              (And.intro ?_ hcsVal))
                            rw [hcsMap]; exact setStep_singleton B htrB
                    | deep a leftArgs lookRoot lookArgs rightArgs =>
                        have hmemDeep := deepRaw_mem_satRawUniv sys A rfl hi hrlIdx hlhs hrtB.2
                        match mkSatStateOpt_of_mem sys A hmemDeep with
                        | Exists.intro hct hopt =>
                            let deepRaw := RawSatState.deep idx
                              ((rl.lhs.outerArgs.map (satArgStateSet sys A rl.rhs rt)).map (List.map Subtype.val))
                            let deepQ : SatState sys A := Subtype.mk deepRaw hct
                            have hoptEq : mkSatStateOpt sys A (RawSatState.deep idx
                                (((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                                  (rightArgs.map (satArgStateSet sys A rl.rhs rt))).map (List.map Subtype.val))) =
                                some deepQ := by
                              have heq1 : ((leftArgs.map (satArgStateSet sys A rl.rhs rt)) ++
                                  (rightArgs.map (satArgStateSet sys A rl.rhs rt))) =
                                  rl.lhs.outerArgs.map (satArgStateSet sys A rl.rhs rt) := by
                                rw [hlhs, RuleLHS.outerArgs, List.map_append]
                              rw [heq1]; exact hopt
                            let leftSets := leftArgs.map (satArgStateSet sys A rl.rhs rt)
                            let rightSets := rightArgs.map (satArgStateSet sys A rl.rhs rt)
                            let lookSets := lookArgs.map (satArgStateSet sys A rl.rhs rt)
                            let trTop : ATATrans Sigma (SatState sys A) :=
                              { state := origSat sys A (embed rl.src)
                                sym := a
                                children := leftSets ++ [[deepQ]] ++ rightSets }
                            let trLook : ATATrans Sigma (SatState sys A) :=
                              { state := deepQ, sym := lookRoot, children := lookSets }
                            have htrTopB : Membership.mem B.trans trTop := by
                              refine hruleInB trTop ?_
                              unfold satRuleTrans; rw [hlhs]; dsimp only
                              rw [hoptEq]; exact List.mem_cons_self ..
                            have htrLookB : Membership.mem B.trans trLook := by
                              refine hruleInB trLook ?_
                              unfold satRuleTrans; rw [hlhs]; dsimp only
                              rw [hoptEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                            have hwaL := hwf.1; rw [hlhs, RuleLHS.toTerm] at hwaL
                            cases hwaL with | app hlenA hwaSub =>
                            have hwaLook : (Term.app lookRoot lookArgs).WellArity sys.sym.rank :=
                              hwaSub (Term.app lookRoot lookArgs) (by simp)
                            cases hwaLook with | app hlenLook _ =>
                            have hzipLook := build_satArg_runs hrl hvarRuns hgs lookArgs (fun v hv => by
                              rw [hlhs]; exact subterm_deep_look a leftArgs lookRoot lookArgs rightArgs hv)
                            have hclenLook : trLook.children.length = (lookArgs.map (Term.subst sigma)).length := by
                              dsimp only [trLook, lookSets]; rw [List.length_map, List.length_map]
                            have hdeepRun : HasRun B [deepQ] (Term.subst sigma (Term.app lookRoot lookArgs)) := by
                              match build_child_runTrees B trLook.children (lookArgs.map (Term.subst sigma))
                                  hclenLook hzipLook with
                              | Exists.intro rsL (And.intro hrsMap hrsVal) =>
                                  rw [Term.subst_app]
                                  refine Exists.intro (.node [deepQ] rsL) (And.intro rfl ?_)
                                  rw [validRunTree_app_iff]
                                  refine And.intro (by rw [List.length_map, hlenLook]) (And.intro
                                    (by rw [<- List.length_map RunTree.root, hrsMap, List.length_map, List.length_map])
                                    (And.intro ?_ hrsVal))
                                  rw [hrsMap]; exact setStep_singleton B htrLookB
                            have hzipTop : forall pr : Prod (List (SatState sys A)) (Term Sigma OVar),
                                Membership.mem (trTop.children.zip
                                  ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                                    (Term.subst sigma))) pr ->
                                HasRun B pr.1 pr.2 := by
                              intro pr hpr
                              dsimp only [trTop] at hpr
                              simp only [List.map_append, List.map_cons, List.map_nil] at hpr
                              have hLlen : leftSets.length = (leftArgs.map (Term.subst sigma)).length := by
                                rw [List.length_map, List.length_map]
                              rw [List.append_assoc, List.append_assoc, List.zip_append hLlen, List.mem_append] at hpr
                              cases hpr with
                              | inl hpL =>
                                  exact build_satArg_runs hrl hvarRuns hgs leftArgs (fun u hu => by
                                    rw [hlhs]; exact subterm_deep_left a leftArgs lookRoot lookArgs rightArgs
                                      (List.mem_append_left _ hu)) pr hpL
                              | inr hpMR =>
                                  simp only [List.singleton_append, List.zip_cons_cons, List.mem_cons] at hpMR
                                  cases hpMR with
                                  | inl hpMid => subst hpMid; exact hdeepRun
                                  | inr hpR =>
                                      exact build_satArg_runs hrl hvarRuns hgs rightArgs (fun u hu => by
                                        rw [hlhs]; exact subterm_deep_left a leftArgs lookRoot lookArgs rightArgs
                                          (List.mem_append_right _ hu)) pr hpR
                            have hclenTop : trTop.children.length =
                                ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                                  (Term.subst sigma)).length := by
                              dsimp only [trTop, leftSets, rightSets]
                              simp only [List.length_append, List.length_map, List.length_singleton]
                            match build_child_runTrees B trTop.children
                                ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map (Term.subst sigma))
                                hclenTop hzipTop with
                            | Exists.intro csT (And.intro hcsMap hcsVal) =>
                                rw [RuleLHS.toTerm, Term.subst_app]
                                refine Exists.intro (.node [origSat sys A (embed rl.src)] csT) (And.intro rfl ?_)
                                rw [validRunTree_app_iff]
                                refine And.intro (by rw [List.length_map]; exact hlenA) (And.intro
                                  (by rw [<- List.length_map RunTree.root, hcsMap]; exact hclenTop)
                                  (And.intro ?_ hcsVal))
                                rw [hcsMap]; exact setStep_singleton B htrTopB
                  have htermT : t.term = Term.subst sigma rl.lhs.toTerm := hterm
                  have hsrcP : rl.src = p := hsrc
                  rw [hsrcP] at hres
                  dsimp only [LangState]; rw [htermT]; exact hres

/-- Lemma 13: completeness of `satAutB` for `PreStar sys (LangConfig A embed Ps)`. -/
theorem lem13_completeness {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hordMatch : forall rl, Membership.mem sys.rules rl -> A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym) :
    forall (p : P) (t : GTree sys.sym),
      PreStar sys (LangConfig A embed Ps) (p, t) ->
      LangState (satAutB sys A embed hordMatch) [origSat sys A (embed p)] t := by
  intro p t hpre
  have hind := preStar_iff_indPreStar.mp hpre
  have hgen : forall cfg : AOTPSConfig sys.sym P,
      IndPreStar sys (LangConfig A embed Ps) cfg ->
      LangState (satAutB sys A embed hordMatch) [origSat sys A (embed cfg.1)] cfg.2 := by
    intro cfg hc; induction hc with
    | @base c hcBase =>
        exact orig_lift_hasRun rfl (fun _ h => satAut0_sub_satAutB sys A embed hordMatch _
          (List.mem_append_left _ (List.mem_append_left _ h))) hcBase.2
    | @step c U hstep _ ih =>
        exact satAutB_step_complete hordMatch hstep ih
  exact hgen (p, t) hind

/-- Lemma 2: exact characterization of `PreStar sys (LangConfig A embed Ps)` by `satAutB` under
    `SaturationReady`. -/
theorem lem2_saturation_correct {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q]
    [DecidableEq Sigma] [DecidableEq Q]
    {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
    (hready : SaturationReady sys A embed Ps)
    (p : P) (t : GTree sys.sym) :
    LangState (satAutB sys A embed hready.rule_ord_match) [origSat sys A (embed p)] t <->
    PreStar sys (LangConfig A embed Ps) (p, t) :=
  Iff.intro (fun h => (lem14_satAutB_sound hready).2 p t h) (lem13_completeness hready.rule_ord_match p t)

end PNP.ClementePSW15
