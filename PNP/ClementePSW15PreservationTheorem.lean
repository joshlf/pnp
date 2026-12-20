/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClementePSW15SaturationTheorem

/-!
# ClementePSW15 Preservation of Recognizability (Theorem 1) and Concrete Witness

Section 4 establishes unconditional preservation of recognizability (Theorem 1) for any
alternating ordered tree pushdown system `sys` and alternating ordered tree automaton
`A` by order-splitting control states `(p, k)` in `Fin (sys.orderBound + 1)`, eliminating
every `SaturationReady` precondition. It also exhibits a concrete `[ClementePSW15-P2-1]`
counterexample and repair witness on `f(x_0) -> q0` and `q0 --d--> []` with order-1 constant `c1`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Baudru21
open PNP.SaitoHirokawa24TermsAndSemLabCore

/-! ## Section 4: Unconditional Theorem 1 (Order Splitting) and Concrete `[ClementePSW15-P2-1]` Witness -/

/-- Helper: descending finite prefix list `[0, ..., k - 1]` inside `Fin n`. -/
private def finListGo (n : Nat) : Nat -> List (Fin n)
  | 0 => []
  | k + 1 => if hk : k < n then Fin.mk k hk :: finListGo n k else finListGo n k

/-- Upper bound on elements of `finListGo n k`. -/
private theorem mem_finListGo_lt {n : Nat} :
    forall (k : Nat) (x : Fin n), Membership.mem (finListGo n k) x -> x.1 < k
  | 0, _, hx => False.elim (List.not_mem_nil hx)
  | k + 1, x, hx => by
      dsimp only [finListGo] at hx
      split at hx
      . cases List.mem_cons.mp hx with
        | inl heq => subst heq; exact Nat.lt_succ_self k
        | inr htl => exact Nat.lt_trans (mem_finListGo_lt k x htl) (Nat.lt_succ_self k)
      . exact Nat.lt_trans (mem_finListGo_lt k x hx) (Nat.lt_succ_self k)

/-- Completeness of `finListGo n k` for elements below `k`. -/
private theorem lt_mem_finListGo {n : Nat} :
    forall (k : Nat) (x : Fin n), x.1 < k -> Membership.mem (finListGo n k) x
  | 0, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | k + 1, x, hlt => by
      dsimp only [finListGo]
      match Nat.decLt k n with
      | isTrue hk =>
          rw [dite_eq_left hk]
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
          | inl hlt2 => exact List.mem_cons_of_mem _ (lt_mem_finListGo k x hlt2)
          | inr heq => exact List.mem_cons.mpr (Or.inl (Fin.ext heq))
      | isFalse hnk =>
          rw [dite_eq_right hnk]
          exact lt_mem_finListGo k x (Nat.lt_of_lt_of_le x.isLt (Nat.le_of_not_lt hnk))

/-- Duplicate-freeness of `finListGo n k`. -/
private theorem nodup_finListGo {n : Nat} : forall k : Nat, (finListGo n k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      dsimp only [finListGo]
      split
      . refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (nodup_finListGo k))
        exact Nat.lt_irrefl k (mem_finListGo_lt k _ hm)
      . exact nodup_finListGo k

/-- Helper: mapping an injective function preserves `List.Nodup`. -/
private theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a1 a2, f a1 = f a2 -> a1 = a2) :
    forall xs : List alpha, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (nodup_map_inj hinj xs hc.2))
      rw [List.mem_map] at hm
      match hm with
      | Exists.intro a' (And.intro ha' heq) =>
          rw [hinj a' a heq] at ha'; exact hc.1 ha'

/-- Helper: `Nodup` for `flatMap` over disjoint lists. -/
private theorem nodup_flatMap_disjoint {alpha beta : Type} (f : alpha -> List beta) :
    forall xs : List alpha, xs.Nodup ->
      (forall a, (f a).Nodup) ->
      (forall a1 a2 b, Membership.mem xs a1 -> Membership.mem xs a2 ->
        Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) ->
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: xs, hnd, hndF, hdisj => by
      simp only [List.flatMap_cons]
      have hndCons := List.nodup_cons.mp hnd
      refine List.nodup_append.mpr (And.intro (hndF a) (And.intro
        (nodup_flatMap_disjoint f xs hndCons.2 hndF (fun a1 a2 b h1 h2 =>
          hdisj a1 a2 b (List.mem_cons_of_mem a h1) (List.mem_cons_of_mem a h2)))
        (fun b1 hb1 b2 hb2 heq => by
          subst heq
          match List.mem_flatMap.mp hb2 with
          | Exists.intro a2 (And.intro ha2 hba2) =>
              have haEq := hdisj a a2 b1 (List.mem_cons_self ..) (List.mem_cons_of_mem a ha2) hb1 hba2
              subst haEq; exact hndCons.1 ha2)))

/- Local `FinAlpha` instance for bounded natural indices `Fin n`. -/
local instance instFinAlphaFin (n : Nat) : FinAlpha (Fin n) where
  univ := finListGo n n
  mem_univ := fun x => lt_mem_finListGo n x x.isLt
  nodup_univ := nodup_finListGo n

/- Local `FinAlpha` instance for products `Prod alpha beta`. -/
local instance instFinAlphaProd {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Prod alpha beta) where
  univ := (FinAlpha.univ : List alpha).flatMap (fun a => (FinAlpha.univ : List beta).map (fun b => (a, b)))
  mem_univ := fun ab => List.mem_flatMap.mpr (Exists.intro ab.1 (And.intro (FinAlpha.mem_univ ab.1)
    (List.mem_map.mpr (Exists.intro ab.2 (And.intro (FinAlpha.mem_univ ab.2) (by cases ab; rfl))))))
  nodup_univ := nodup_flatMap_disjoint _ FinAlpha.univ FinAlpha.nodup_univ
    (fun a => nodup_map_inj (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2) FinAlpha.univ FinAlpha.nodup_univ)
    (fun a1 a2 b _ _ h1 h2 => by
      rw [List.mem_map] at h1 h2
      match h1, h2 with
      | Exists.intro _ (And.intro _ heq1), Exists.intro _ (And.intro _ heq2) =>
          have h := heq1.trans heq2.symm; exact (Prod.mk.injEq ..).mp h |>.1)

/- Local `FinAlpha` instance for disjoint sums `Sum alpha beta`. -/
local instance instFinAlphaSum {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Sum alpha beta) where
  univ := (FinAlpha.univ : List alpha).map Sum.inl ++ (FinAlpha.univ : List beta).map Sum.inr
  mem_univ := fun x => by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro b (And.intro (FinAlpha.mem_univ b) rfl)))
  nodup_univ := by
    refine List.nodup_append.mpr (And.intro
      (nodup_map_inj (fun _ _ h => by cases h; rfl) FinAlpha.univ FinAlpha.nodup_univ)
      (And.intro (nodup_map_inj (fun _ _ h => by cases h; rfl) FinAlpha.univ FinAlpha.nodup_univ)
        (fun x hx y hy heq => by
          rw [List.mem_map] at hx hy
          match hx, hy with
          | Exists.intro _ (And.intro _ h1), Exists.intro _ (And.intro _ h2) =>
              rw [<- h1, <- h2] at heq; cases heq)))

/-- Every ground tree `t : GTree sys.sym` has order bounded by `sys.orderBound`. -/
theorem gtree_order_le {Sigma P : Type} (sys : AOTPS Sigma P) (t : GTree sys.sym) :
    t.order <= sys.orderBound := by
  match GTree.cases_app t with
  | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
      rw [htEq, GTree.order_mkApp]; exact sys.sym_order_le a

/-- Every rule LHS in `sys` has `rootOrder` bounded by `sys.orderBound`. -/
theorem ruleLhs_order_le {Sigma P : Type} (sys : AOTPS Sigma P) (rl : AOTPSRule sys.sym P) :
    rl.lhs.rootOrder sys.sym <= sys.orderBound :=
  sys.sym_order_le rl.lhs.rootSym

/-- Every rule RHS in `sys` has `termOrder` bounded by `sys.orderBound`. -/
theorem ruleRhs_order_le {Sigma P : Type} (sys : AOTPS Sigma P) {rl : AOTPSRule sys.sym P}
    (hrl : Membership.mem sys.rules rl) : termOrder sys.sym rl.rhs <= sys.orderBound := by
  have hwf := sys.rules_wf rl hrl
  cases hr : rl.rhs with
  | var x =>
      have hxR : Term.hasVar x rl.rhs := by rw [hr]; simp [Term.hasVar]
      exact hwf.2.2.2.2.1 x (hwf.2.2.2.1 x hxR)
  | app a _ => exact sys.sym_order_le a

/-- Order-split control location type `Prod P (Fin (bound + 1))`. -/
abbrev SplitP (P : Type) (bound : Nat) : Type := Prod P (Fin (bound + 1))

/-- Order-split state type `Sum Q (SplitP P bound)`. -/
abbrev SplitQ (Q P : Type) (bound : Nat) : Type := Sum Q (SplitP P bound)

/-- Order-split AOTPS rule lifting `rl` by annotating source and destination control orders. -/
def splitRule {Sigma P : Type} (sys : AOTPS Sigma P) (rl : AOTPSRule sys.sym P)
    (hrl : Membership.mem sys.rules rl) : AOTPSRule sys.sym (SplitP P sys.orderBound) :=
  { src := (rl.src, Fin.mk (rl.lhs.rootOrder sys.sym) (Nat.lt_succ_of_le (ruleLhs_order_le sys rl)))
    lhs := rl.lhs
    dst := rl.dst.map (fun q => (q, Fin.mk (termOrder sys.sym rl.rhs)
      (Nat.lt_succ_of_le (ruleRhs_order_le sys hrl))))
    rhs := rl.rhs }

/-- Order-split AOTPS `splitSys sys` tracking configuration orders explicitly in control locations. -/
def splitSys {Sigma P : Type} (sys : AOTPS Sigma P) : AOTPS Sigma (SplitP P sys.orderBound) where
  orderBound := sys.orderBound
  sym := sys.sym
  sym_order_le := sys.sym_order_le
  rules := sys.rules.attach.map (fun pair => splitRule sys pair.1 pair.2)
  rules_wf := fun rl' hrl' => by
    rw [List.mem_map] at hrl'
    match hrl' with
    | Exists.intro pair (And.intro _ heq) =>
        subst heq; exact sys.rules_wf pair.1 pair.2

/-- Order-split control embedding `Sum.inr` into `SplitQ Q P sys.orderBound`. -/
def splitEmbed {Q P : Type} {bound : Nat} (pk : SplitP P bound) : SplitQ Q P bound :=
  Sum.inr pk

/-- Order-split accepting control list lifting `Ps` across all valid orders. -/
def splitPs {P : Type} [FinAlpha P] [DecidableEq P] (Ps : List P) (bound : Nat) :
    List (SplitP P bound) :=
  (FinAlpha.univ : List (SplitP P bound)).filter (fun pk => Ps.contains pk.1)

/-- Order-split state order assignment: `A.stateOrd` on `Sum.inl q`, and `k.1` on `Sum.inr (p, k)`. -/
def splitStateOrd {Sigma P Q : Type} (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) :
    SplitQ Q P sys.orderBound -> Nat
  | .inl q => A.stateOrd q
  | .inr (_, k) => k.1

/-- Lift a transition of `A` into `SplitQ` via `Sum.inl`. -/
private def liftInlTrans {Sigma P Q : Type} (bound : Nat) (tr : ATATrans Sigma Q) :
    ATATrans Sigma (SplitQ Q P bound) :=
  { state := Sum.inl tr.state, sym := tr.sym, children := tr.children.map (List.map Sum.inl) }

/-- Transitions generated for the incoming-free split control states `Sum.inr (p, k)` when `p` in `Ps`. -/
private def splitRootTrans {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) :
    List (ATATrans Sigma (SplitQ Q P sys.orderBound)) :=
  (FinAlpha.univ : List P).flatMap (fun p =>
    if Ps.contains p then
      A.trans.filterMap (fun tr =>
        if tr.state == embed p then
          some { state := Sum.inr (p, Fin.mk (sys.sym.ord tr.sym) (Nat.lt_succ_of_le (sys.sym_order_le tr.sym)))
                 sym := tr.sym
                 children := tr.children.map (List.map Sum.inl) }
        else none)
    else [])

/-- Order-split alternating tree automaton `splitAut sys A embed Ps` satisfying `SaturationReady`. -/
def splitAut {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) :
    AltTreeAutomaton sys.sym (SplitQ Q P sys.orderBound) where
  stateOrd := splitStateOrd sys A
  trans := A.trans.map (liftInlTrans sys.orderBound) ++ splitRootTrans sys A embed Ps
  trans_arity := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h1 =>
        rw [List.mem_map] at h1
        match h1 with
        | Exists.intro trA (And.intro htrA heq) =>
            subst heq; simp only [liftInlTrans, List.length_map]; exact A.trans_arity trA htrA
    | inr h2 =>
        simp only [splitRootTrans, List.mem_flatMap] at h2
        match h2 with
        | Exists.intro p (And.intro _ hp) =>
            cases hps : Ps.contains p with
            | false => rw [hps] at hp; cases hp
            | true =>
                rw [hps] at hp; simp only [ite_true, List.mem_filterMap] at hp
                match hp with
                | Exists.intro trA (And.intro htrA hopt) =>
                    cases hemb : (trA.state == embed p) with
                    | false => rw [hemb] at hopt; cases hopt
                    | true =>
                        rw [hemb] at hopt; simp only [ite_true] at hopt
                        injection hopt with heq; subst heq
                        simp only [List.length_map]; exact A.trans_arity trA htrA
  trans_ordered := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h1 =>
        rw [List.mem_map] at h1
        match h1 with
        | Exists.intro trA (And.intro htrA heq) =>
            subst heq; simp only [liftInlTrans, splitStateOrd]; exact A.trans_ordered trA htrA
    | inr h2 =>
        simp only [splitRootTrans, List.mem_flatMap] at h2
        match h2 with
        | Exists.intro p (And.intro _ hp) =>
            cases hps : Ps.contains p with
            | false => rw [hps] at hp; cases hp
            | true =>
                rw [hps] at hp; simp only [ite_true, List.mem_filterMap] at hp
                match hp with
                | Exists.intro trA (And.intro _ hopt) =>
                    cases hemb : (trA.state == embed p) with
                    | false => rw [hemb] at hopt; cases hopt
                    | true =>
                        rw [hemb] at hopt; simp only [ite_true] at hopt
                        injection hopt with heq; subst heq; rfl

/-- Every transition in `splitAut` only emits `Sum.inl` states in `children`. -/
private theorem splitAut_children_inl {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    {tr : ATATrans Sigma (SplitQ Q P sys.orderBound)}
    (htr : Membership.mem (splitAut sys A embed Ps).trans tr) :
    Exists (fun trA : ATATrans Sigma Q =>
      Membership.mem A.trans trA /\
      tr.sym = trA.sym /\
      tr.children = trA.children.map (List.map Sum.inl) /\
      (tr.state = Sum.inl trA.state \/
       Exists (fun p : P => Exists (fun k : Fin (sys.orderBound + 1) =>
         tr.state = Sum.inr (p, k) /\ Membership.mem Ps p /\ trA.state = embed p /\
         k.1 = sys.sym.ord trA.sym)))) := by
  dsimp only [splitAut] at htr
  cases List.mem_append.mp htr with
  | inl h1 =>
      rw [List.mem_map] at h1
      match h1 with
      | Exists.intro trA (And.intro htrA heq) =>
          subst heq
          exact Exists.intro trA (And.intro htrA (And.intro rfl (And.intro rfl (Or.inl rfl))))
  | inr h2 =>
      simp only [splitRootTrans, List.mem_flatMap] at h2
      match h2 with
      | Exists.intro p (And.intro _ hp) =>
          cases hps : Ps.contains p with
          | false => rw [hps] at hp; cases hp
          | true =>
              rw [hps] at hp; simp only [ite_true, List.mem_filterMap] at hp
              match hp with
              | Exists.intro trA (And.intro htrA hopt) =>
                  cases hemb : (trA.state == embed p) with
                  | false => rw [hemb] at hopt; cases hopt
                  | true =>
                      rw [hemb] at hopt; simp only [ite_true] at hopt
                      injection hopt with heq; subst heq
                      exact Exists.intro trA (And.intro htrA (And.intro rfl (And.intro rfl
                        (Or.inr (Exists.intro p (Exists.intro _ (And.intro rfl (And.intro
                          (List.contains_iff_mem.mp hps) (And.intro (beq_iff_eq.mp hemb) rfl)))))))))

/-- The split system and split automaton satisfy `SaturationReady` unconditionally for every
    `(sys, A, embed, Ps)`. -/
theorem split_saturationReady {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) :
    SaturationReady (splitSys sys) (splitAut sys A embed Ps) splitEmbed (splitPs Ps sys.orderBound) where
  embed_inj := fun h => by cases h; rfl
  no_incoming_to_P := fun tr htr cs hcs pk hmem => by
    match splitAut_children_inl sys A embed Ps htr with
    | Exists.intro trA (And.intro _ (And.intro _ (And.intro hch _))) =>
        rw [hch, List.mem_map] at hcs
        match hcs with
        | Exists.intro csA (And.intro _ hcsEq) =>
            rw [<- hcsEq, List.mem_map] at hmem
            match hmem with
            | Exists.intro _ (And.intro _ hpk) => cases hpk
  out_only_in_Ps := fun tr htr pk hst => by
    match splitAut_children_inl sys A embed Ps htr with
    | Exists.intro _ (And.intro _ (And.intro _ (And.intro _ hdisj))) =>
        cases hdisj with
        | inl hinl => rw [hinl] at hst; cases hst
        | inr hinr =>
            match hinr with
            | Exists.intro p (Exists.intro k (And.intro hpk (And.intro hpPs _))) =>
                rw [hpk] at hst; cases hst
                unfold splitPs; rw [List.mem_filter]
                exact And.intro (FinAlpha.mem_univ _) (List.contains_iff_mem.mpr hpPs)
  rule_ord_match := fun rl' hrl' => by
    dsimp only [splitSys] at hrl'
    match List.mem_map.mp hrl' with
    | Exists.intro pair (And.intro _ heq) =>
        subst heq; rfl

/-- Helper: lifting a `ListRel` of `A`-transitions into `splitAut` along `Sum.inl`. -/
private theorem listRel_liftInl_trans {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) (a : Sigma) :
    forall (xs : List Q) (ys : List (ATATrans Sigma Q)),
      ListRel (fun q tr => Membership.mem A.trans tr /\ tr.state = q /\ tr.sym = a) xs ys ->
      ListRel (fun s tr => Membership.mem (splitAut sys A embed Ps).trans tr /\
        tr.state = s /\ tr.sym = a) (xs.map Sum.inl) (ys.map (liftInlTrans sys.orderBound))
  | [], [], ListRel.nil => ListRel.nil
  | _ :: _, _ :: _, ListRel.cons h ht =>
      ListRel.cons (And.intro (List.mem_append_left _ (List.mem_map.mpr
        (Exists.intro _ (And.intro h.1 rfl))))
        (And.intro (congrArg Sum.inl h.2.1) h.2.2)) (listRel_liftInl_trans sys A embed Ps a _ _ ht)

/-- Helper: flattening `getD j []` commutes with mapping `liftInlTrans`. -/
private theorem flatMap_liftInl_getD {Sigma Q : Type} (P : Type) (bound : Nat) (j : Nat) :
    forall chA : List (ATATrans Sigma Q),
      ((chA.map (liftInlTrans (P := P) bound)).flatMap (fun tr => tr.children.getD j [])) =
      (chA.flatMap (fun trA => trA.children.getD j [])).map Sum.inl
  | [] => rfl
  | trA :: chA => by
      simp only [List.map_cons, List.flatMap_cons, List.map_append, liftInlTrans]
      rw [flatMap_liftInl_getD P bound j chA, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases trA.children[j]? with
      | none => rfl
      | some _ => rfl

/-- Helper: lifting an `A`-valid run tree to `splitAut` along `Sum.inl`. -/
private theorem validRunTree_liftInl {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) :
    forall (t : Term Sigma OVar) (rt : RunTree Q),
      ValidRunTree A rt t ->
      Exists (fun rt' : RunTree (SplitQ Q P sys.orderBound) =>
        rt'.root = rt.root.map Sum.inl /\ ValidRunTree (splitAut sys A embed Ps) rt' t) := by
  intro t; induction t using Term.ind with
  | hvar x =>
      intro rt hv; cases rt with
      | node _ _ => cases hv
      | leaf S =>
          refine Exists.intro (.leaf (S.map Sum.inl)) (And.intro rfl ?_)
          intro s' hs'; rw [List.mem_map] at hs'
          match hs' with
          | Exists.intro q (And.intro hq hqEq) =>
              subst hqEq; exact hv q hq
  | happ a rs ih =>
      intro rt hv; cases rt with
      | leaf _ => cases hv
      | node S ts =>
          match (validRunTree_app_iff A S ts a rs).mp hv with
          | And.intro hlen (And.intro hlenTs (And.intro hstep hrel)) =>
              have liftList : forall (ts' : List (RunTree Q)) (rs' : List (Term Sigma OVar)),
                  ListRel (ValidRunTree A) ts' rs' ->
                  (forall u, Membership.mem rs' u -> forall t', ValidRunTree A t' u ->
                    Exists (fun t'' : RunTree (SplitQ Q P sys.orderBound) =>
                      t''.root = t'.root.map Sum.inl /\ ValidRunTree (splitAut sys A embed Ps) t'' u)) ->
                  Exists (fun ts'' : List (RunTree (SplitQ Q P sys.orderBound)) =>
                    ts''.map RunTree.root = (ts'.map RunTree.root).map (List.map Sum.inl) /\
                    ListRel (ValidRunTree (splitAut sys A embed Ps)) ts'' rs') := by
                intro ts' rs' hr hih; induction hr with
                | nil => exact Exists.intro [] (And.intro rfl ListRel.nil)
                | @cons t1 r1 _ _ h1 _ ihz =>
                    match hih r1 (List.mem_cons_self ..) t1 h1 with
                    | Exists.intro t1' (And.intro hr1 hv1) =>
                        match ihz (fun w hw => hih w (List.mem_cons_of_mem r1 hw)) with
                        | Exists.intro ts'' (And.intro hmap hrl) =>
                            refine Exists.intro (t1' :: ts'') (And.intro ?_ (ListRel.cons hv1 hrl))
                            simp only [List.map_cons, hr1, hmap]
              match liftList ts rs hrel ih with
              | Exists.intro ts' (And.intro htsMap htsRel) =>
                  refine Exists.intro (.node (S.map Sum.inl) ts') (And.intro rfl ?_)
                  rw [validRunTree_app_iff]
                  have hlenEq : ts'.length = ts.length := by
                    have hl := congrArg List.length htsMap
                    rw [List.length_map, List.length_map, List.length_map] at hl
                    exact hl
                  refine And.intro hlen (And.intro (by rw [hlenEq]; exact hlenTs)
                    (And.intro ?_ htsRel))
                  match hstep with
                  | And.intro hPs (Exists.intro chosen (And.intro hch hsets)) =>
                      refine And.intro (by rw [htsMap, List.length_map]; exact hPs)
                        (Exists.intro (chosen.map (liftInlTrans sys.orderBound))
                          (And.intro (listRel_liftInl_trans sys A embed Ps a S chosen hch) (fun j hj => ?_)))
                      . intro s'
                        have hget : ((ts'.map RunTree.root).getD j []) =
                            ((ts.map RunTree.root).getD j []).map Sum.inl := by
                          rw [htsMap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
                          cases (ts.map RunTree.root)[j]? with | none => rfl | some xs => rfl
                        have hflat := flatMap_liftInl_getD P sys.orderBound j chosen
                        rw [hget, hflat]; constructor
                        . intro hs'; rw [List.mem_map] at hs'
                          match hs' with
                          | Exists.intro q (And.intro hq heq) =>
                              subst heq; exact List.mem_map.mpr (Exists.intro q (And.intro ((hsets j hj q).mp hq) rfl))
                        . intro hs'; rw [List.mem_map] at hs'
                          match hs' with
                          | Exists.intro q (And.intro hq heq) =>
                              subst heq; exact List.mem_map.mpr (Exists.intro q (And.intro ((hsets j hj q).mpr hq) rfl))

/-- Helper: stripping `Sum.inl` from a `splitAut` valid run tree whose root only has `Sum.inl` states
    recovers a valid run tree in `A`. -/
private theorem validRunTree_unliftInl {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P) :
    forall (t : Term Sigma OVar) (rt' : RunTree (SplitQ Q P sys.orderBound)) (S : List Q),
      ValidRunTree (splitAut sys A embed Ps) rt' t ->
      rt'.root = S.map Sum.inl ->
      Exists (fun rt : RunTree Q => rt.root = S /\ ValidRunTree A rt t) := by
  intro t; induction t using Term.ind with
  | hvar x =>
      intro rt' S hv hroot; cases rt' with
      | node _ _ => cases hv
      | leaf S' =>
          dsimp only [RunTree.root] at hroot; subst hroot
          refine Exists.intro (.leaf S) (And.intro rfl (fun q hq => ?_))
          exact hv (Sum.inl q) (List.mem_map.mpr (Exists.intro q (And.intro hq rfl)))
  | happ a rs ih =>
      intro rt' S hv hroot; cases rt' with
      | leaf _ => cases hv
      | node S' ts' =>
          dsimp only [RunTree.root] at hroot; subst hroot
          match (validRunTree_app_iff (splitAut sys A embed Ps) (S.map Sum.inl) ts' a rs).mp hv with
          | And.intro hlen (And.intro hlenTs (And.intro hstep hrel)) =>
              match hstep with
              | And.intro hPs (Exists.intro chosen (And.intro hch hsets)) =>
                  have extractChosen : forall (qs : List Q)
                      (ch : List (ATATrans Sigma (SplitQ Q P sys.orderBound))),
                      ListRel (fun s tr => Membership.mem (splitAut sys A embed Ps).trans tr /\
                        tr.state = s /\ tr.sym = a) (qs.map Sum.inl) ch ->
                      Exists (fun chA : List (ATATrans Sigma Q) =>
                        ch = chA.map (liftInlTrans sys.orderBound) /\
                        ListRel (fun q trA => Membership.mem A.trans trA /\ trA.state = q /\ trA.sym = a) qs chA) := by
                    intro qs; induction qs with
                    | nil => intro ch hrl; cases ch with
                      | nil => exact Exists.intro [] (And.intro rfl ListRel.nil)
                      | cons _ _ => cases hrl
                    | cons q qs' ihq =>
                        intro ch hrl; cases ch with
                        | nil => cases hrl
                        | cons tr ch' =>
                            cases hrl with
                            | cons h1 ht1 =>
                                match splitAut_children_inl sys A embed Ps h1.1 with
                                | Exists.intro trA (And.intro htrA (And.intro hsym (And.intro hchA hdisj))) =>
                                    cases hdisj with
                                    | inr hinr =>
                                        match hinr with
                                        | Exists.intro _ (Exists.intro _ (And.intro hbad _)) =>
                                            rw [h1.2.1] at hbad; cases hbad
                                    | inl hinl =>
                                        have hstA : trA.state = q := by
                                          have h := hinl.symm.trans h1.2.1; cases h; rfl
                                        have htrEq : tr = liftInlTrans sys.orderBound trA := by
                                          cases tr; simp only [liftInlTrans]; simp only at hinl hsym hchA
                                          subst hinl; subst hsym; subst hchA; rfl
                                        match ihq ch' ht1 with
                                        | Exists.intro chA (And.intro hmapA hrelA) =>
                                            exact Exists.intro (trA :: chA) (And.intro (by rw [htrEq, hmapA]; rfl)
                                              (ListRel.cons (And.intro htrA
                                                (And.intro hstA (hsym.symm.trans h1.2.2))) hrelA))
                  match extractChosen S chosen hch with
                  | Exists.intro chosenA (And.intro hchMap hchA) =>
                      have unliftList : forall (j : Nat) (tsRem : List (RunTree (SplitQ Q P sys.orderBound)))
                          (rsRem : List (Term Sigma OVar)),
                          tsRem = ts'.drop j -> rsRem = rs.drop j ->
                          ListRel (ValidRunTree (splitAut sys A embed Ps)) tsRem rsRem ->
                          (forall k, j + k < sys.sym.rank a -> forall s',
                            Membership.mem ((tsRem.map RunTree.root).getD k []) s' ->
                            Exists (fun q : Q => s' = Sum.inl q)) ->
                          (forall u, Membership.mem rsRem u -> forall t' S',
                            ValidRunTree (splitAut sys A embed Ps) t' u -> t'.root = S'.map Sum.inl ->
                            Exists (fun t : RunTree Q => t.root = S' /\ ValidRunTree A t u)) ->
                          Exists (fun tsA : List (RunTree Q) =>
                            tsRem.map RunTree.root = (tsA.map RunTree.root).map (List.map Sum.inl) /\
                            ListRel (ValidRunTree A) tsA rsRem) := by
                        intro j tsRem rsRem hdt hdr hr hall hih; induction hr generalizing j with
                        | nil => exact Exists.intro [] (And.intro rfl ListRel.nil)
                        | @cons t1 r1 ts1 rs1 hv1 _ ihz =>
                            have hsubInl : forall s', Membership.mem t1.root s' ->
                                Exists (fun q : Q => s' = Sum.inl q) := by
                              intro s' hs'
                              have hjLt : j < sys.sym.rank a := by
                                rw [<- hlen]
                                have hdl : (rs.drop j).length = rs1.length + 1 := by rw [<- hdr]; rfl
                                rw [List.length_drop] at hdl
                                exact Nat.lt_of_sub_pos (by rw [hdl]; exact Nat.zero_lt_succ _)
                              exact hall 0 (by rw [Nat.add_zero]; exact hjLt) s' hs'
                            have hexList : forall (ls : List (SplitQ Q P sys.orderBound)),
                                (forall s', Membership.mem ls s' -> Exists (fun q : Q => s' = Sum.inl q)) ->
                                Exists (fun qs : List Q => ls = qs.map Sum.inl) := by
                              intro ls hls; induction ls with
                              | nil => exact Exists.intro [] rfl
                              | cons x xs ihx =>
                                  match hls x (List.mem_cons_self ..),
                                      ihx (fun y hy => hls y (List.mem_cons_of_mem x hy)) with
                                  | Exists.intro q hq, Exists.intro qs hqs =>
                                      exact Exists.intro (q :: qs) (by rw [hq, hqs]; rfl)
                            match hexList t1.root hsubInl with
                            | Exists.intro S1 hS1 =>
                                match hih r1 (List.mem_cons_self ..) t1 S1 hv1 hS1 with
                                | Exists.intro tA1 (And.intro hrtA1 hvalA1) =>
                                    have hdt1 : ts1 = ts'.drop (j + 1) := by
                                      have h := congrArg (List.drop 1) hdt
                                      rw [List.drop_drop] at h; exact h
                                    have hdr1 : rs1 = rs.drop (j + 1) := by
                                      have h := congrArg (List.drop 1) hdr
                                      rw [List.drop_drop] at h; exact h
                                    match ihz (j + 1) hdt1 hdr1
                                        (fun k hk => hall (k + 1) (by
                                          rw [Nat.add_comm k 1, <- Nat.add_assoc]; exact hk))
                                        (fun w hw => hih w (List.mem_cons_of_mem r1 hw)) with
                                    | Exists.intro tsA (And.intro hmapA hrelA) =>
                                        refine Exists.intro (tA1 :: tsA) (And.intro ?_ (ListRel.cons hvalA1 hrelA))
                                        simp only [List.map_cons, hS1, hrtA1, hmapA]
                      have hallInl : forall k, 0 + k < sys.sym.rank a -> forall s',
                          Membership.mem ((ts'.map RunTree.root).getD k []) s' ->
                          Exists (fun q : Q => s' = Sum.inl q) := by
                        intro k hk s' hs'; rw [Nat.zero_add] at hk
                        have hm := (hsets k hk s').mp hs'
                        rw [hchMap, List.mem_flatMap] at hm
                        match hm with
                        | Exists.intro tr (And.intro htr hcs) =>
                            rw [List.mem_map] at htr
                            match htr with
                            | Exists.intro trA (And.intro _ heq) =>
                                subst heq; dsimp only [liftInlTrans] at hcs
                                rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hcs
                                cases hget : trA.children[k]? with
                                | none => rw [hget] at hcs; cases hcs
                                | some csA =>
                                    rw [hget] at hcs
                                    simp only [Option.map_some, Option.getD_some, List.mem_map] at hcs
                                    match hcs with
                                    | Exists.intro q (And.intro _ hqEq) =>
                                        exact Exists.intro q hqEq.symm
                      match unliftList 0 ts' rs rfl rfl hrel hallInl (fun u hu t' S' hv' hs' =>
                          ih u hu t' S' hv' hs') with
                      | Exists.intro tsA (And.intro htsMap htsRel) =>
                          refine Exists.intro (.node S tsA) (And.intro rfl ?_)
                          rw [validRunTree_app_iff]
                          have hlRoot : (ts'.map RunTree.root).length = (tsA.map RunTree.root).length :=
                            (congrArg List.length htsMap).trans (List.length_map ..)
                          have hl : ts'.length = tsA.length := by
                            have h1 := hlRoot
                            rw [List.length_map, List.length_map] at h1
                            exact h1
                          refine And.intro hlen (And.intro (by rw [<- hl]; exact hlenTs)
                            (And.intro ?_ htsRel))
                          refine And.intro (by rw [<- hlRoot]; exact hPs)
                            (Exists.intro chosenA (And.intro hchA (fun j hj q => ?_)))
                          have hsInl := hsets j hj (Sum.inl q)
                          have hget : ((ts'.map RunTree.root).getD j []) =
                              ((tsA.map RunTree.root).getD j []).map Sum.inl := by
                            rw [htsMap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
                            cases (tsA.map RunTree.root)[j]? with | none => rfl | some xs => rfl
                          have hflat : (chosen.flatMap (fun tr => tr.children.getD j [])) =
                              (chosenA.flatMap (fun trA => trA.children.getD j [])).map Sum.inl := by
                            rw [hchMap]; exact flatMap_liftInl_getD P sys.orderBound j chosenA
                          rw [hget, hflat, List.mem_map, List.mem_map] at hsInl
                          exact Iff.intro
                            (fun hq => match hsInl.mp (Exists.intro q (And.intro hq rfl)) with
                              | Exists.intro q' (And.intro q'Mem heq) => by cases heq; exact q'Mem)
                            (fun hq => match hsInl.mpr (Exists.intro q (And.intro hq rfl)) with
                              | Exists.intro q' (And.intro q'Mem heq) => by cases heq; exact q'Mem)

/-- Helper: extract the related right-hand element from `ListRel R xs ys` given membership in `xs`. -/
private theorem listRel_mem_exists {alpha beta : Type} {R : alpha -> beta -> Prop} :
    forall {xs : List alpha} {ys : List beta}, ListRel R xs ys ->
      forall x, Membership.mem xs x -> Exists (fun y => Membership.mem ys y /\ R x y)
  | [], [], ListRel.nil, _, hx => False.elim (List.not_mem_nil hx)
  | x1 :: _, y1 :: _, ListRel.cons hr htl, x, hx => by
      cases hx with
      | head => exact Exists.intro y1 (And.intro (List.mem_cons_self ..) hr)
      | tail _ hx' =>
          match listRel_mem_exists htl x hx' with
          | Exists.intro y (And.intro hy hry) =>
              exact Exists.intro y (And.intro (List.mem_cons_of_mem y1 hy) hry)

/-- Acceptance equivalence for split control states `[Sum.inr (p, k)]` in `splitAut`. -/
theorem langState_splitAut_inr_iff {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (p : P) (k : Fin (sys.orderBound + 1)) (t : GTree sys.sym) :
    LangState (splitAut sys A embed Ps) [Sum.inr (p, k)] t <->
    (Membership.mem Ps p /\ t.order = k.1 /\ LangState A [embed p] t) := by
  constructor
  . intro hlang
    match hlang with
    | Exists.intro rt (And.intro hroot hval) =>
        match GTree.cases_app t with
        | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
            cases rt with
            | leaf _ => rw [htEq] at hval; cases hval
            | node S rs =>
                have hvalApp := hval; rw [htEq] at hvalApp
                match (validRunTree_app_iff (splitAut sys A embed Ps) S rs a (ts.map GTree.term)).mp hvalApp with
                | And.intro hlenA (And.intro hlenRs (And.intro hstep hrel)) =>
                    match hstep with
                    | And.intro hPs (Exists.intro chosen (And.intro hch hsets)) =>
                        have hmemS : Membership.mem S (Sum.inr (p, k)) := by
                          dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self ..
                        match listRel_mem_exists hch (Sum.inr (p, k)) hmemS with
                        | Exists.intro tr (And.intro htrCh (And.intro htrB (And.intro htrSt htrSym))) =>
                            match splitAut_children_inl sys A embed Ps htrB with
                            | Exists.intro trA (And.intro htrA (And.intro hsymA (And.intro hchA hdisj))) =>
                                cases hdisj with
                                | inl hinl => rw [hinl] at htrSt; cases htrSt
                                | inr hinr =>
                                    match hinr with
                                    | Exists.intro p' (Exists.intro k'
                                        (And.intro hst' (And.intro hpPs (And.intro hstA hk')))) =>
                                        have hpkEq : (p', k') = (p, k) := by
                                          have h := hst'.symm.trans htrSt; cases h; rfl
                                        have hpEq : p' = p := (Prod.mk.injEq ..).mp hpkEq |>.1
                                        have hkEq : k' = k := (Prod.mk.injEq ..).mp hpkEq |>.2
                                        subst hpEq; subst hkEq
                                        have hordT : t.order = k'.1 := by
                                          rw [htEq, GTree.order_mkApp, hk', <- hsymA, htrSym]
                                        refine And.intro hpPs (And.intro hordT ?_)
                                        have htrLen : trA.children.length = (ts.map GTree.term).length := by
                                          rw [List.length_map, A.trans_arity trA htrA, <- hsymA, htrSym, <- hlen]
                                        have hzipA : forall pr : Prod (List Q) (Term Sigma OVar),
                                            Membership.mem (trA.children.zip (ts.map GTree.term)) pr ->
                                            HasRun A pr.1 pr.2 := by
                                          intro pr hpr
                                          have hsub : forall j', j' < trA.children.length ->
                                              SetSub ((trA.children.getD j' []).map Sum.inl)
                                                ((rs.map RunTree.root).getD j' []) := by
                                            intro j' hj' s' hs'
                                            have hjR : j' < sys.sym.rank a := by
                                              rw [<- htrSym, hsymA, <- A.trans_arity trA htrA]; exact hj'
                                            refine (hsets j' hjR s').mpr (List.mem_flatMap.mpr (Exists.intro tr
                                              (And.intro htrCh ?_)))
                                            rw [hchA, List.getD_eq_getElem?_getD, List.getElem?_map]
                                            rw [List.getD_eq_getElem?_getD] at hs'
                                            cases hget : trA.children[j']? with
                                            | none => rw [hget] at hs'; cases hs'
                                            | some xs => rw [hget] at hs'; exact hs'
                                          have hrec : forall (j : Nat) (csRem : List (List Q))
                                              (rsRem : List (RunTree (SplitQ Q P sys.orderBound)))
                                              (gsRem : List (Term Sigma OVar)) (tsRem : List (GTree sys.sym)),
                                              csRem = trA.children.drop j ->
                                              rsRem = rs.drop j -> tsRem = ts.drop j ->
                                              gsRem = tsRem.map GTree.term ->
                                              ListRel (ValidRunTree (splitAut sys A embed Ps)) rsRem gsRem ->
                                              forall pr', Membership.mem (csRem.zip gsRem) pr' ->
                                                HasRun A pr'.1 pr'.2 := by
                                            intro j csRem rsRem gsRem tsRem hdc hdr hdt hgs hrl
                                            induction hrl generalizing j csRem tsRem with
                                            | nil =>
                                                have hnil : csRem = [] := by
                                                  have htsNil : tsRem = [] := by
                                                    cases tsRem with | nil => rfl | cons _ _ => cases hgs
                                                  have hl : trA.children.length <= j := by
                                                    have h1 : (ts.drop j).length = 0 := by rw [<- hdt, htsNil]; rfl
                                                    rw [List.length_drop] at h1
                                                    rw [List.length_map] at htrLen; rw [htrLen]
                                                    exact Nat.le_of_sub_eq_zero h1
                                                  rw [hdc, List.drop_eq_nil_of_le hl]
                                                rw [hnil]; intro _ hm; cases hm
                                            | @cons r1 g1 _ _ hr1 _ ihz =>
                                                intro pr' hm
                                                cases tsRem with
                                                | nil => cases hgs
                                                | cons t1 ts1 =>
                                                    simp only [List.map_cons, List.cons.injEq] at hgs
                                                    have hgEq : g1 = t1.term := hgs.1
                                                    have hjLt : j < trA.children.length := by
                                                      rw [List.length_map] at htrLen; rw [htrLen]
                                                      have hl : (ts.drop j).length = ts1.length + 1 := by
                                                        rw [<- hdt]; rfl
                                                      rw [List.length_drop] at hl
                                                      exact Nat.lt_of_sub_pos (by rw [hl]; exact Nat.zero_lt_succ _)
                                                    cases csRem with
                                                    | nil =>
                                                        have hl : (trA.children.drop j).length = 0 := by
                                                          rw [<- hdc]; rfl
                                                        rw [List.length_drop] at hl
                                                        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                                                          (Nat.sub_pos_of_lt hjLt) (Nat.le_of_sub_eq_zero hl)))
                                                    | cons cs1 cs' =>
                                                        simp only [List.zip_cons_cons, List.mem_cons] at hm
                                                        cases hm with
                                                        | inl hpeq =>
                                                            subst hpeq
                                                            have hcsEq : cs1 = trA.children.getD j [] := by
                                                              have h : (trA.children.drop j)[0]? = some cs1 := by
                                                                rw [<- hdc]; rfl
                                                              rw [List.getElem?_drop, Nat.add_zero] at h
                                                              rw [List.getD_eq_getElem?_getD, h]; rfl
                                                            have hrEq : r1.root =
                                                                (rs.map RunTree.root).getD j [] := by
                                                              have h : (rs.drop j)[0]? = some r1 := by rw [<- hdr]; rfl
                                                              rw [List.getElem?_drop, Nat.add_zero] at h
                                                              rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl
                                                            have hsub1 : SetSub (cs1.map Sum.inl) r1.root := by
                                                              rw [hcsEq, hrEq]; exact hsub j hjLt
                                                            have hr1T : ValidRunTree (splitAut sys A embed Ps)
                                                                r1 t1.term := by rw [<- hgEq]; exact hr1
                                                            match hasRun_mono t1.wellArity hsub1
                                                                (Exists.intro r1 (And.intro rfl hr1T)) with
                                                            | Exists.intro rMono (And.intro hrmRoot hrmVal) =>
                                                                match validRunTree_unliftInl sys A embed Ps t1.term
                                                                    rMono cs1 hrmVal hrmRoot with
                                                                | Exists.intro rA (And.intro hrA hvA) =>
                                                                    exact Exists.intro rA
                                                                      (And.intro hrA (by rw [hgEq]; exact hvA))
                                                        | inr htail =>
                                                            have hdc1 : cs' = trA.children.drop (j + 1) := by
                                                              have h := congrArg (List.drop 1) hdc
                                                              rw [List.drop_drop] at h; exact h
                                                            have hdr1 := by
                                                              have h := congrArg (List.drop 1) hdr
                                                              dsimp only [List.drop] at h
                                                              rw [List.drop_drop] at h; exact h
                                                            have hdt1 : ts1 = ts.drop (j + 1) := by
                                                              have h := congrArg (List.drop 1) hdt
                                                              rw [List.drop_drop] at h; exact h
                                                            exact ihz (j + 1) cs' ts1 hdc1 hdr1 hdt1 hgs.2 pr' htail
                                          exact hrec 0 trA.children rs (ts.map GTree.term) ts
                                            rfl rfl rfl rfl hrel pr hpr
                                        match build_child_runTrees A trA.children (ts.map GTree.term) htrLen hzipA with
                                        | Exists.intro rsA (And.intro hrsMap hrsVal) =>
                                            rw [htEq]; dsimp only [GTree.mkApp]
                                            refine Exists.intro (.node [embed p'] rsA) (And.intro rfl ?_)
                                            rw [validRunTree_app_iff]
                                            have hl := congrArg List.length hrsMap
                                            rw [List.length_map] at hl
                                            refine And.intro (by rw [List.length_map]; exact hlen)
                                              (And.intro (hl.trans htrLen)
                                                (And.intro ?_ hrsVal))
                                            rw [hrsMap, <- htrSym, hsymA, <- hstA]
                                            exact setStep_singleton A htrA
  . intro h
    match h with
    | And.intro hpPs (And.intro hord (Exists.intro rt (And.intro hroot hval))) =>
        match GTree.cases_app t with
        | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
            cases rt with
            | leaf _ => rw [htEq] at hval; cases hval
            | node S rs =>
                have hvalApp := hval; rw [htEq] at hvalApp
                match (validRunTree_app_iff A S rs a (ts.map GTree.term)).mp hvalApp with
                | And.intro hlenA (And.intro hlenRs (And.intro hstep hrel)) =>
                    match hstep with
                    | And.intro hPsA (Exists.intro chosen (And.intro hch hsets)) =>
                        have hmemS : Membership.mem S (embed p) := by
                          dsimp only [RunTree.root] at hroot; rw [hroot]; exact List.mem_cons_self ..
                        match listRel_mem_exists hch (embed p) hmemS with
                        | Exists.intro trA (And.intro htrCh (And.intro htrA (And.intro htrSt htrSym))) =>
                            let k' : Fin (sys.orderBound + 1) :=
                              Fin.mk (sys.sym.ord trA.sym) (Nat.lt_succ_of_le (sys.sym_order_le trA.sym))
                            have hkEq : k' = k := by
                              apply Fin.ext; dsimp only [k']
                              rw [htEq, GTree.order_mkApp] at hord; rw [htrSym]; exact hord
                            let trSplit : ATATrans Sigma (SplitQ Q P sys.orderBound) :=
                              { state := Sum.inr (p, k)
                                sym := a
                                children := trA.children.map (List.map Sum.inl) }
                            have htrIn : Membership.mem (splitAut sys A embed Ps).trans trSplit := by
                              refine List.mem_append_right _ ?_
                              simp only [splitRootTrans, List.mem_flatMap]
                              refine Exists.intro p (And.intro (FinAlpha.mem_univ p) ?_)
                              have hps1 : Ps.contains p = true := List.contains_iff_mem.mpr hpPs
                              simp only [hps1, ite_true, List.mem_filterMap]
                              refine Exists.intro trA (And.intro htrA ?_)
                              have hst1 : (trA.state == embed p) = true := beq_iff_eq.mpr htrSt
                              have hordA : sys.sym.ord a = k.1 := by
                                rw [<- GTree.order_mkApp sys.sym a ts hlen, <- htEq, hord]
                              have hkSub : Fin.mk (sys.sym.ord a)
                                  (Nat.lt_succ_of_le (sys.sym_order_le a)) = k := Fin.ext hordA
                              dsimp only [trSplit]
                              simp only [hst1, ite_true, htrSym, hkSub]
                            have htrLen : trSplit.children.length = (ts.map GTree.term).length := by
                              dsimp only [trSplit]
                              rw [List.length_map, A.trans_arity trA htrA, htrSym, <- hlen, List.length_map]
                            have hzip : forall pr, Membership.mem (trSplit.children.zip (ts.map GTree.term)) pr ->
                                HasRun (splitAut sys A embed Ps) pr.1 pr.2 := by
                              intro pr hpr
                              have hrec : forall (j : Nat) (csRem : List (List Q))
                                  (rsRem : List (RunTree Q)) (gsRem : List (Term Sigma OVar))
                                  (tsRem : List (GTree sys.sym)),
                                  csRem = trA.children.drop j -> rsRem = rs.drop j -> tsRem = ts.drop j ->
                                  gsRem = tsRem.map GTree.term ->
                                  ListRel (ValidRunTree A) rsRem gsRem ->
                                  forall pr', Membership.mem ((csRem.map (List.map Sum.inl)).zip gsRem) pr' ->
                                    HasRun (splitAut sys A embed Ps) pr'.1 pr'.2 := by
                                intro j csRem rsRem gsRem tsRem hdc hdr hdt hgs hrl
                                induction hrl generalizing j csRem tsRem with
                                | nil =>
                                    have hnil : csRem = [] := by
                                      have htsNil : tsRem = [] := by
                                        cases tsRem with | nil => rfl | cons _ _ => cases hgs
                                      have hl : trA.children.length <= j := by
                                        have h1 : (ts.drop j).length = 0 := by rw [<- hdt, htsNil]; rfl
                                        rw [List.length_drop] at h1
                                        rw [A.trans_arity trA htrA, htrSym, <- hlen]; exact Nat.le_of_sub_eq_zero h1
                                      rw [hdc, List.drop_eq_nil_of_le hl]
                                    rw [hnil]; intro _ hm; cases hm
                                | @cons r1 g1 _ _ hr1 _ ihz =>
                                    intro pr' hm
                                    cases tsRem with
                                    | nil => cases hgs
                                    | cons t1 ts1 =>
                                        simp only [List.map_cons, List.cons.injEq] at hgs
                                        have hgEq : g1 = t1.term := hgs.1
                                        have hjLt : j < trA.children.length := by
                                          rw [A.trans_arity trA htrA, htrSym, <- hlen]
                                          have hl : (ts.drop j).length = ts1.length + 1 := by rw [<- hdt]; rfl
                                          rw [List.length_drop] at hl
                                          exact Nat.lt_of_sub_pos (by rw [hl]; exact Nat.zero_lt_succ _)
                                        cases csRem with
                                        | nil =>
                                            have hl : (trA.children.drop j).length = 0 := by rw [<- hdc]; rfl
                                            rw [List.length_drop] at hl
                                            exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le
                                              (Nat.sub_pos_of_lt hjLt) (Nat.le_of_sub_eq_zero hl)))
                                        | cons cs1 cs' =>
                                            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hm
                                            cases hm with
                                            | inl hpeq =>
                                                subst hpeq
                                                have hcsEq : cs1 = trA.children.getD j [] := by
                                                  have h : (trA.children.drop j)[0]? = some cs1 := by rw [<- hdc]; rfl
                                                  rw [List.getElem?_drop, Nat.add_zero] at h
                                                  rw [List.getD_eq_getElem?_getD, h]; rfl
                                                have hrEq : r1.root = (rs.map RunTree.root).getD j [] := by
                                                  have h : (rs.drop j)[0]? = some r1 := by rw [<- hdr]; rfl
                                                  rw [List.getElem?_drop, Nat.add_zero] at h
                                                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl
                                                have hjR : j < sys.sym.rank a := by
                                                  rw [<- htrSym, <- A.trans_arity trA htrA]; exact hjLt
                                                have hsub1 : SetSub cs1 r1.root := fun q hq => by
                                                  rw [hrEq]; rw [hcsEq] at hq
                                                  exact (hsets j hjR q).mpr (List.mem_flatMap.mpr (Exists.intro trA
                                                    (And.intro htrCh hq)))
                                                have hr1T : ValidRunTree A r1 t1.term := by
                                                  rw [<- hgEq]; exact hr1
                                                match hasRun_mono t1.wellArity hsub1
                                                    (Exists.intro r1 (And.intro rfl hr1T)) with
                                                | Exists.intro rMono (And.intro hrmRoot hrmVal) =>
                                                    match validRunTree_liftInl sys A embed Ps t1.term rMono hrmVal with
                                                    | Exists.intro rLift (And.intro hrLift hvLift) =>
                                                        exact Exists.intro rLift
                                                          (And.intro (by rw [hrLift, hrmRoot])
                                                            (by rw [hgEq]; exact hvLift))
                                            | inr htail =>
                                                have hdc1 : cs' = trA.children.drop (j + 1) := by
                                                  have h := congrArg (List.drop 1) hdc
                                                  rw [List.drop_drop] at h; exact h
                                                have hdr1 := by
                                                  have h := congrArg (List.drop 1) hdr
                                                  dsimp only [List.drop] at h
                                                  rw [List.drop_drop] at h; exact h
                                                have hdt1 : ts1 = ts.drop (j + 1) := by
                                                  have h := congrArg (List.drop 1) hdt
                                                  rw [List.drop_drop] at h; exact h
                                                exact ihz (j + 1) cs' ts1 hdc1 hdr1 hdt1 hgs.2 pr' htail
                              exact hrec 0 trA.children rs (ts.map GTree.term) ts rfl rfl rfl rfl hrel pr hpr
                            match build_child_runTrees (splitAut sys A embed Ps) trSplit.children
                                (ts.map GTree.term) htrLen hzip with
                            | Exists.intro rsS (And.intro hrsMap hrsVal) =>
                                rw [htEq]; dsimp only [GTree.mkApp]
                                refine Exists.intro (.node [Sum.inr (p, k)] rsS) (And.intro rfl ?_)
                                rw [validRunTree_app_iff]
                                have hl := congrArg List.length hrsMap
                                rw [List.length_map] at hl
                                refine And.intro (by rw [List.length_map]; exact hlen)
                                  (And.intro (hl.trans htrLen)
                                    (And.intro ?_ hrsVal))
                                rw [hrsMap]; exact setStep_singleton (splitAut sys A embed Ps) htrIn

/-- PreStar equivalence between `(sys, A, embed, Ps)` and the order-split
    `(splitSys sys, splitAut sys A embed Ps, splitEmbed, splitPs Ps sys.orderBound)`. -/
theorem preStar_iff_split {Sigma P Q : Type} [FinAlpha P] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (p : P) (t : GTree sys.sym) :
    PreStar sys (LangConfig A embed Ps) (p, t) <->
    PreStar (splitSys sys) (LangConfig (splitAut sys A embed Ps) splitEmbed (splitPs Ps sys.orderBound))
      ((p, Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t))), t) := by
  let kOf : GTree sys.sym -> Fin (sys.orderBound + 1) := fun g =>
    Fin.mk g.order (Nat.lt_succ_of_le (gtree_order_le sys g))
  constructor
  . intro hpre
    have hind := preStar_iff_indPreStar.mp hpre
    have hgen : forall c : AOTPSConfig sys.sym P,
        IndPreStar sys (LangConfig A embed Ps) c ->
        IndPreStar (splitSys sys) (LangConfig (splitAut sys A embed Ps) splitEmbed (splitPs Ps sys.orderBound))
          ((c.1, kOf c.2), c.2) := by
      intro c hc; induction hc with
      | @base c0 hc0 =>
          refine IndPreStar.base (And.intro ?_ ?_)
          . unfold splitPs; rw [List.mem_filter]
            exact And.intro (FinAlpha.mem_univ _) (List.contains_iff_mem.mpr hc0.1)
          . exact (langState_splitAut_inr_iff sys A embed Ps c0.1 (kOf c0.2) c0.2).mpr
              (And.intro hc0.1 (And.intro rfl hc0.2))
      | @step c0 U0 hstep _ ih =>
          match hstep with
          | Exists.intro rl (And.intro hrl (And.intro hsrc
              (Exists.intro sigma (And.intro hgs (And.intro hterm
                (Exists.intro u (And.intro huTerm hU))))))) =>
              let rl' := splitRule sys rl hrl
              have hrl' : Membership.mem (splitSys sys).rules rl' :=
                List.mem_map.mpr (Exists.intro (Subtype.mk rl hrl) (And.intro (List.mem_attach _ _) rfl))
              have hkSrc : (rl'.src) = (c0.1, kOf c0.2) := by
                apply Prod.ext hsrc; apply Fin.ext
                dsimp only [rl', splitRule, kOf, GTree.order]; rw [hterm]
                rw [termOrder_subst_on sys.sym hgs rl.lhs.toTerm (fun _ hx => hx)]
                cases rl.lhs <;> rfl
              have hkU : kOf u = Fin.mk (termOrder sys.sym rl.rhs)
                  (Nat.lt_succ_of_le (ruleRhs_order_le sys hrl)) := by
                apply Fin.ext; dsimp only [kOf, GTree.order]; rw [huTerm]
                exact termOrder_subst_on sys.sym hgs rl.rhs (fun x hx => (sys.rules_wf rl hrl).2.2.2.1 x hx)
              have hstep' : StepCfg (splitSys sys) ((c0.1, kOf c0.2), c0.2)
                  (rl'.dst.map (fun pk => (pk, u))) :=
                Exists.intro rl' (And.intro hrl' (And.intro hkSrc (Exists.intro sigma
                  (And.intro hgs (And.intro hterm (Exists.intro u (And.intro huTerm rfl)))))))
              refine IndPreStar.step hstep' (fun cfg' hcfg' => ?_)
              rw [List.mem_map] at hcfg'
              match hcfg' with
              | Exists.intro pk (And.intro hpk heq) =>
                  subst heq; dsimp only [rl', splitRule] at hpk; rw [List.mem_map] at hpk
                  match hpk with
                  | Exists.intro q (And.intro hq hpkEq) =>
                      rw [<- hpkEq, <- hkU]
                      exact ih (q, u) (by rw [hU, List.mem_map]; exact Exists.intro q (And.intro hq rfl))
    exact preStar_iff_indPreStar.mpr (hgen (p, t) hind)
  . intro hpre
    have hind := preStar_iff_indPreStar.mp hpre
    have hgen : forall c : AOTPSConfig (splitSys sys).sym (SplitP P sys.orderBound),
        IndPreStar (splitSys sys)
          (LangConfig (splitAut sys A embed Ps) splitEmbed (splitPs Ps sys.orderBound)) c ->
        IndPreStar sys (LangConfig A embed Ps) (c.1.1, c.2) := by
      intro c hc; induction hc with
      | @base c0 hc0 =>
          have hl := (langState_splitAut_inr_iff sys A embed Ps c0.1.1 c0.1.2 c0.2).mp hc0.2
          exact IndPreStar.base (And.intro hl.1 hl.2.2)
      | @step c0 U0 hstep _ ih =>
          match hstep with
          | Exists.intro rl' (And.intro hrl' (And.intro hsrc
              (Exists.intro sigma (And.intro hgs (And.intro hterm
                (Exists.intro u (And.intro huTerm hU))))))) =>
              match List.mem_map.mp hrl' with
              | Exists.intro pair (And.intro _ hrlEq) =>
                  have hsrc0 : pair.1.src = c0.1.1 := by
                    have h := congrArg Prod.fst (hsrc.symm.trans (congrArg AOTPSRule.src hrlEq).symm)
                    exact h.symm
                  have hstep0 : StepCfg sys (c0.1.1, c0.2) (pair.1.dst.map (fun q => (q, u))) :=
                    Exists.intro pair.1 (And.intro pair.2 (And.intro hsrc0 (Exists.intro sigma
                      (And.intro (by rw [<- hrlEq] at hgs; exact hgs)
                        (And.intro (by rw [<- hrlEq] at hterm; exact hterm)
                          (Exists.intro u (And.intro (by rw [<- hrlEq] at huTerm; exact huTerm) rfl)))))))
                  refine IndPreStar.step hstep0 (fun cfg0 hcfg0 => ?_)
                  rw [List.mem_map] at hcfg0
                  match hcfg0 with
                  | Exists.intro q (And.intro hq hcfgEq) =>
                      subst hcfgEq
                      let pk := (q, Fin.mk (termOrder sys.sym pair.1.rhs)
                        (Nat.lt_succ_of_le (ruleRhs_order_le sys pair.2)))
                      have hmemU : Membership.mem U0 (pk, u) := by
                        rw [hU, <- hrlEq, List.mem_map]
                        exact Exists.intro pk (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq rfl))) rfl)
                      exact ih (pk, u) hmemU
    exact preStar_iff_indPreStar.mpr (hgen _ hind)

/-- Theorem 1 (unconditional preservation of recognizability): for ANY AOTPS `sys`, ANY ordered
    alternating tree automaton `A`, ANY control map `embed : P -> Q`, and ANY target set `Ps`,
    saturation on the order-split automaton `satAutB (splitSys sys) (splitAut sys A embed Ps) ...`
    decides `PreStar sys (LangConfig A embed Ps) (p, t)` without extra preconditions. -/
theorem thm1_preservation_of_recognizability {Sigma P Q : Type}
    [FinAlpha Sigma] [FinAlpha P] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (p : P) (t : GTree sys.sym) :
    LangState (satAutB (splitSys sys) (splitAut sys A embed Ps) splitEmbed
        (split_saturationReady sys A embed Ps).rule_ord_match)
      [origSat (splitSys sys) (splitAut sys A embed Ps)
        (splitEmbed (p, Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t))))] t <->
    PreStar sys (LangConfig A embed Ps) (p, t) :=
  (lem2_saturation_correct (split_saturationReady sys A embed Ps)
    (p, Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t))) t).trans
    (preStar_iff_split sys A embed Ps p t).symm

/-- Existential order-splitting corollary matching `Fin (sys.orderBound + 1)` order choice. -/
theorem thm1_preservation_exists {Sigma P Q : Type}
    [FinAlpha Sigma] [FinAlpha P] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq P] [DecidableEq Q]
    (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
    (p : P) (t : GTree sys.sym) :
    Exists (fun k : Fin (sys.orderBound + 1) =>
      LangState (satAutB (splitSys sys) (splitAut sys A embed Ps) splitEmbed
          (split_saturationReady sys A embed Ps).rule_ord_match)
        [origSat (splitSys sys) (splitAut sys A embed Ps) (splitEmbed (p, k))] t) <->
    PreStar sys (LangConfig A embed Ps) (p, t) := by
  constructor
  . intro h
    match h with
    | Exists.intro k hk =>
        have hord : t.order = k.1 :=
          (hasRun_root_ord hk _ (List.mem_cons_self ..)).symm
        have hkEq : k = Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t)) := Fin.ext hord.symm
        rw [hkEq] at hk
        exact (thm1_preservation_of_recognizability sys A embed Ps p t).mp hk
  . intro hpre
    exact Exists.intro (Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t)))
      ((thm1_preservation_of_recognizability sys A embed Ps p t).mpr hpre)

/-! ### Concrete `[ClementePSW15-P2-1]` Counterexample and Repair Witness -/

/-- Three-symbol ranked ordered signature witnessing the `[ClementePSW15-P2-1]` empty variable
    collection edge case (`f(x_0) -> q0`, `q0 --d--> []`, order-1 constant `c1`). -/
inductive WitSym : Type where
  | f : WitSym
  | d : WitSym
  | c1 : WitSym
  deriving DecidableEq

/- Finite alphabet instance for `WitSym`. -/
local instance instFinAlphaWitSym : FinAlpha WitSym where
  univ := [WitSym.f, WitSym.d, WitSym.c1]
  mem_univ := fun s => by cases s <;> decide
  nodup_univ := by decide

/- Finite alphabet instance for `Unit`. -/
local instance instFinAlphaUnit : FinAlpha Unit where
  univ := [()]
  mem_univ := fun u => by cases u; exact List.mem_cons_self ..
  nodup_univ := by decide

/-- Ordered signature assigning order `0` to `f` and `d`, and order `1` to `c1`. -/
def witOrdSym : OrdSym WitSym where
  ord := fun s => match s with | .f => 0 | .d => 0 | .c1 => 1
  rank := fun s => match s with | .f => 1 | .d => 0 | .c1 => 0

/-- Single-rule shallow AOTPS `f(x_0) -> d` witnessing `[ClementePSW15-P2-1]`. -/
def witSys : AOTPS WitSym Unit where
  orderBound := 1
  sym := witOrdSym
  sym_order_le := fun s => by cases s <;> decide
  rules := [{ src := (), lhs := RuleLHS.shallow WitSym.f [Term.var (OVar.mk 0 0)],
              dst := [()], rhs := Term.app WitSym.d [] }]
  rules_wf := fun rl hrl => by
    have hrlEq := List.mem_singleton.mp hrl
    subst hrlEq
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    . exact Term.WellArity.app rfl (fun u hu => by
        rw [List.mem_singleton.mp hu]; exact Term.WellArity.var _)
    . exact Term.WellArity.app rfl (fun _ hu => False.elim (List.not_mem_nil hu))
    . dsimp only [IsLinearTerm, RuleLHS.toTerm]
      rw [Term.varList_app, List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_var]
      decide
    . intro x hx
      simp only [Term.hasVar, Term.varList_app, List.flatMap_nil] at hx
      cases hx
    . intro x hx
      simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton] at hx
      subst hx; exact Nat.zero_le 1
    . intro u hu; rw [List.mem_singleton.mp hu]
      exact Or.inl (Exists.intro (OVar.mk 0 0) rfl)

/-- Single-state ordered alternating tree automaton accepting `d` in `() : Unit`. -/
def witAut : AltTreeAutomaton witOrdSym Unit where
  stateOrd := fun _ => 0
  trans := [{ state := (), sym := WitSym.d, children := [] }]
  trans_arity := fun tr htr => by rw [List.mem_singleton.mp htr]; rfl
  trans_ordered := fun tr htr => by rw [List.mem_singleton.mp htr]; rfl

/- Local `DecidableEq` specialization for `SatState witSys witAut`. -/
local instance instDecidableEqWitSatState : DecidableEq (SatState witSys witAut) :=
  instDecidableEqSatState witSys witAut

/-- Matching order hypothesis for `witSys` and `witAut`. -/
theorem wit_ordMatch : forall rl : AOTPSRule witOrdSym Unit,
    Membership.mem witSys.rules rl -> witAut.stateOrd rl.src = rl.lhs.rootOrder witOrdSym := by
  intro rl hrl; have h := List.mem_singleton.mp hrl; rw [h]; rfl

/-- `SaturationReady` witness for `(witSys, witAut, id, [()])`. -/
theorem wit_ready : SaturationReady witSys witAut (fun u => u) [()] where
  embed_inj := fun h => h
  no_incoming_to_P := fun tr htr cs hcs => by
    have h := List.mem_singleton.mp htr; rw [h] at hcs; cases hcs
  out_only_in_Ps := fun _ _ p _ => by cases p; exact List.mem_cons_self ..
  rule_ord_match := wit_ordMatch

/-- Ground tree `d` accepted directly by `witAut`. -/
def witDTree : GTree witOrdSym where
  term := Term.app WitSym.d []
  wellArity := Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h))
  ground := by simp only [Term.Ground, Term.varList_app, List.flatMap_nil]

/-- Valid ground tree `f(d)` with order-0 argument `d`. -/
def witGoodTree : GTree witOrdSym where
  term := Term.app WitSym.f [Term.app WitSym.d []]
  wellArity := Term.WellArity.app rfl (fun u hu => by
    rw [List.mem_singleton.mp hu]
    exact Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h)))
  ground := by
    simp only [Term.Ground, Term.varList_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Invalid ground tree `f(c1)` where `c1` has order `1` instead of `x_0.order = 0`. -/
def witBadTree : GTree witOrdSym where
  term := Term.app WitSym.f [Term.app WitSym.c1 []]
  wellArity := Term.WellArity.app rfl (fun u hu => by
    rw [List.mem_singleton.mp hu]
    exact Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h)))
  ground := by
    simp only [Term.Ground, Term.varList_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Repaired saturated automaton `satAutB witSys witAut id` enforcing `[univOrdSat 0]` on `x_0`. -/
def witSatAut : AltTreeAutomaton witOrdSym (SatState witSys witAut) :=
  satAutB witSys witAut (fun u => u) wit_ordMatch

/-- Unrepaired automaton omitting the `[ClementePSW15-P2-1]` fallback and emitting `[]` on `f`. -/
def witUnrepairedAut : AltTreeAutomaton witOrdSym (SatState witSys witAut) where
  stateOrd := satStateOrd witSys witAut
  trans := (satAut0 witSys witAut).trans ++
    [{ state := origSat witSys witAut (), sym := WitSym.f, children := [[]] }]
  trans_arity := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h0 => exact (satAut0 witSys witAut).trans_arity tr h0
    | inr h1 => rw [List.mem_singleton.mp h1]; rfl
  trans_ordered := fun tr htr => by
    cases List.mem_append.mp htr with
    | inl h0 => exact (satAut0 witSys witAut).trans_ordered tr h0
    | inr h1 => rw [List.mem_singleton.mp h1]; rfl

/-- Witness reachability: `((), witGoodTree)` reaches `((), witDTree)` in one rule step and
    therefore lies in `PreStar witSys (LangConfig witAut id [()])`. -/
theorem wit_good_preStar :
    PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witGoodTree) := by
  refine preStar_iff_indPreStar.mpr ?_
  let rl0 : AOTPSRule witOrdSym Unit :=
    { src := (), lhs := RuleLHS.shallow WitSym.f [Term.var (OVar.mk 0 0)],
      dst := [()], rhs := Term.app WitSym.d [] }
  let sigma : Subst WitSym OVar := fun _ => Term.app WitSym.d []
  have hgs : GroundSubstOn witOrdSym (fun x => Term.hasVar x rl0.lhs.toTerm) sigma := by
    intro x hx
    have hxEq : x = OVar.mk 0 0 := by
      simp only [rl0, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton] at hx
      exact hx
    subst hxEq; dsimp only [sigma]
    refine And.intro (Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h)))
      (And.intro rfl ?_)
    simp only [Term.Ground, Term.varList_app, List.flatMap_nil]
  have hstep : StepCfg witSys ((), witGoodTree) [((), witDTree)] := by
    refine Exists.intro rl0 (And.intro (List.mem_cons_self ..) (And.intro rfl (Exists.intro sigma
      (And.intro hgs (And.intro ?_ (Exists.intro witDTree (And.intro ?_ rfl)))))))
    . dsimp only [witGoodTree, rl0, RuleLHS.toTerm]
      rw [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
    . dsimp only [witDTree, rl0]; rw [Term.subst_app]; rfl
  refine IndPreStar.step hstep (fun cfg hcfg => ?_)
  rw [List.mem_singleton.mp hcfg]
  refine IndPreStar.base (And.intro (List.mem_cons_self ..) ?_)
  refine Exists.intro (.node [()] []) (And.intro rfl ?_)
  dsimp only [witDTree, witSys]; rw [validRunTree_app_iff]
  refine And.intro rfl (And.intro rfl (And.intro ?_ ListRel.nil))
  exact setStep_singleton witAut (List.mem_cons_self ..)

/-- Repaired saturation accepts `witGoodTree = f(d)`. -/
theorem wit_good_accepts :
    acceptsB witSatAut [origSat witSys witAut ()] witGoodTree = true := by
  have hlang : LangState witSatAut [origSat witSys witAut ()] witGoodTree :=
    lem13_completeness (sys := witSys) (A := witAut) (embed := fun u => u) (Ps := [()])
      wit_ordMatch () witGoodTree wit_good_preStar
  exact (acceptsB_eq_true_iff witSatAut [origSat witSys witAut ()] witGoodTree).mpr hlang

/-- Structural proof that `((), witBadTree)` is not in `PreStar`: `witAut` cannot accept `f(c1)` and
    the sole rule requires `(sigma (OVar.mk 0 0)).order = 0`, contradicting `c1.order = 1`. -/
theorem wit_bad_not_preStar :
    Not (PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witBadTree)) := by
  intro hpre
  have hind := preStar_iff_indPreStar.mp hpre
  cases hind with
  | @base _ hc =>
      have hacc : acceptsB witAut [()] witBadTree = true :=
        (acceptsB_eq_true_iff witAut [()] witBadTree).mpr hc.2
      have hfalse : acceptsB witAut [()] witBadTree = false := by decide
      rw [hfalse] at hacc; cases hacc
  | @step _ _ hstep _ =>
      match hstep with
      | Exists.intro rl (And.intro hrl (And.intro _
          (Exists.intro sigma (And.intro hgs (And.intro hterm _))))) =>
          have hrlEq := List.mem_singleton.mp hrl
          rw [hrlEq] at hterm hgs
          dsimp only [witBadTree, RuleLHS.toTerm] at hterm
          rw [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at hterm
          have hsig : sigma (OVar.mk 0 0) = Term.app WitSym.c1 [] :=
            (congrArg (fun t => match t with | Term.app _ (x :: _) => x | _ => Term.app WitSym.d []) hterm).symm
          have hxMem : Term.hasVar (OVar.mk 0 0)
              (RuleLHS.shallow WitSym.f [Term.var (OVar.mk 0 0)]).toTerm := by
            simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton]
          have hxOrd := (hgs (OVar.mk 0 0) hxMem).2.1
          rw [hsig] at hxOrd; cases hxOrd

/-- Repaired saturation rejects `witBadTree = f(c1)` whose argument order violates `x_0.order = 0`. -/
theorem wit_bad_rejects :
    acceptsB witSatAut [origSat witSys witAut ()] witBadTree = false := by
  cases h : acceptsB witSatAut [origSat witSys witAut ()] witBadTree with
  | false => rfl
  | true =>
      have hlang := (acceptsB_eq_true_iff witSatAut [origSat witSys witAut ()] witBadTree).mp h
      exact False.elim (wit_bad_not_preStar ((lem14_satAutB_sound wit_ready).2 () witBadTree hlang))

/-- Counterexample witness: omitting the `[ClementePSW15-P2-1]` fallback causes `witUnrepairedAut`
    to falsely accept `witBadTree = f(c1)` despite `wit_bad_not_preStar`. -/
theorem wit_unrepaired_unsound :
    acceptsB witUnrepairedAut [origSat witSys witAut ()] witBadTree = true /\
    Not (PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witBadTree)) := by
  refine And.intro ?_ wit_bad_not_preStar
  refine (acceptsB_eq_true_iff witUnrepairedAut [origSat witSys witAut ()] witBadTree).mpr ?_
  refine Exists.intro (.node [origSat witSys witAut ()] [.node [] []]) (And.intro rfl ?_)
  dsimp only [witBadTree]; rw [validRunTree_app_iff]
  have htr : Membership.mem witUnrepairedAut.trans
      { state := origSat witSys witAut (), sym := WitSym.f, children := [[]] } :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  refine And.intro rfl (And.intro rfl (And.intro (setStep_singleton witUnrepairedAut htr) ?_))
  refine ListRel.cons ?_ ListRel.nil
  rw [validRunTree_app_iff]
  exact And.intro rfl (And.intro rfl (And.intro (And.intro rfl (Exists.intro []
    (And.intro ListRel.nil (fun _ hj => False.elim (Nat.not_lt_zero _ hj))))) ListRel.nil))

end PNP.ClementePSW15
