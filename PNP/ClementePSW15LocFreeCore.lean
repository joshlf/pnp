/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15DeepVarNormCore

/-!
# Location-Free Extended AOTPS Reduction (Clemente et al. 2015, App. E Step 2)

Self-contained pure Lean 4 formalization of the control-location elimination step in Appendix E
Step 2 from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix E Step 2.

## Contents

1. **Location-Free Extended AOTPS (`LocFreeRule`, `LocFreeAOTPS`, `LocFreeStep`, `LocFreePreStar`):**
   - Location-free rewrite rules `l -> R`, transition semantics, and backward reachability
     anchored on `Huet80.RedStar`.
2. **Control-Location Elimination (`locFreeSys`):**
   - Encoding control locations into root symbols `Sum Sigma (Prod Sigma P)` while expanding
     shallow variable-RHS rules over matching symbols `c : Sigma` and child-order tuples `os`,
     proving `LocFreeIsFlat`, `LocFreeIsNonDet`, `LocFreeOrderPositive`, and exact `PreStar`
     equivalence (`locFreeSys_preStar_iff`, `step2_elimDeepVar_and_locFree`).
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Location-Free Extended AOTPS (`LocFreeAOTPS`, `locFreeSys`) -/

/-- Extended AOTPS rewrite rule without control locations: `lhs -> R` (`App. E Step 2`). -/
structure LocFreeRule {Sigma : Type} (sym : OrdSym Sigma) where
  -- Left-hand side shallow or deep pattern.
  lhs : RuleLHS Sigma
  -- Finite set of target right-hand side trees.
  dst : List (Term Sigma OVar)

/-- Well-formedness of a location-free AOTPS rule. -/
def LocFreeRule.WellFormed {Sigma : Type} {sym : OrdSym Sigma} (orderBound : Nat)
    (rl : LocFreeRule sym) : Prop :=
  rl.lhs.toTerm.WellArity sym.rank /\
  (forall r : Term Sigma OVar, Membership.mem rl.dst r -> r.WellArity sym.rank) /\
  IsLinearTerm rl.lhs.toTerm /\
  (forall r : Term Sigma OVar, Membership.mem rl.dst r ->
    forall x : OVar, r.hasVar x -> rl.lhs.toTerm.hasVar x) /\
  (forall x : OVar, rl.lhs.toTerm.hasVar x -> x.order <= orderBound) /\
  match rl.lhs with
  | .shallow _ args =>
      forall r, Membership.mem rl.dst r ->
        forall u, Membership.mem args u -> IsVarOrRelGround u r
  | .deep _ leftArgs lookRoot lookArgs rightArgs =>
      forall r, Membership.mem rl.dst r ->
        (forall u, Membership.mem (leftArgs ++ rightArgs) u -> IsVarOrRelGround u r) /\
        (forall v, Membership.mem lookArgs v -> IsVarOrRelGround v r) /\
        (forall u, Membership.mem (leftArgs ++ rightArgs) u ->
          termOrder sym u <= sym.ord lookRoot -> RelGround u r)

/-- Location-free alternating ordered tree-pushdown system (`App. E Step 2`). -/
structure LocFreeAOTPS (Sigma : Type) where
  -- Order bound `n` of the system.
  orderBound : Nat
  -- Ordered ranked alphabet signature.
  sym : OrdSym Sigma
  -- All alphabet symbols have order at most `orderBound`.
  sym_order_le : forall a : Sigma, sym.ord a <= orderBound
  -- Finite list of location-free rewrite rules.
  rules : List (LocFreeRule sym)
  -- Every rule satisfies well-formedness and the ordering condition.
  rules_wf : forall rl : LocFreeRule sym, Membership.mem rules rl -> rl.WellFormed orderBound

/-- A `LocFreeAOTPS` is flat when every rule LHS has only variable arguments. -/
def LocFreeIsFlat {Sigma : Type} (lf : LocFreeAOTPS Sigma) : Prop :=
  forall rl : LocFreeRule lf.sym, Membership.mem lf.rules rl -> rl.lhs.isFlat = true

/-- A `LocFreeAOTPS` is non-deterministic when every rule targets a singleton tree set. -/
def LocFreeIsNonDet {Sigma : Type} (lf : LocFreeAOTPS Sigma) : Prop :=
  forall rl : LocFreeRule lf.sym, Membership.mem lf.rules rl -> rl.dst.length = 1

/-- Positive-order invariant on a `LocFreeAOTPS` (`1 <= n` and `1 <= ord <= n`). -/
def LocFreeOrderPositive {Sigma : Type} (lf : LocFreeAOTPS Sigma) : Prop :=
  1 <= lf.orderBound /\
  (forall a : Sigma, 1 <= lf.sym.ord a) /\
  (forall rl, Membership.mem lf.rules rl ->
    forall x : OVar, rl.lhs.toTerm.hasVar x -> 1 <= x.order)

/-- One-step location-free alternating root rewrite `t -> U`. -/
def LocFreeStep {Sigma : Type} (lf : LocFreeAOTPS Sigma)
    (t : GTree lf.sym) (U : List (GTree lf.sym)) : Prop :=
  Exists (fun rl : LocFreeRule lf.sym =>
    Membership.mem lf.rules rl /\
    Exists (fun sigma : Subst Sigma OVar =>
      GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma /\
      t.term = rl.lhs.toTerm.subst sigma /\
      Exists (fun us : List (GTree lf.sym) =>
        us = U /\
        ListRel (fun r u => u.term = r.subst sigma) rl.dst us)))

/-- Location-free alternating configuration-set step relation `A ->_1 B` as a `Huet80.ARS`. -/
def LocFreeAltStepSet {Sigma : Type} (lf : LocFreeAOTPS Sigma) : ARS (GTree lf.sym -> Prop) :=
  fun A B => forall t : GTree lf.sym, A t ->
    B t \/ Exists (fun U : List (GTree lf.sym) =>
      LocFreeStep lf t U /\ forall u : GTree lf.sym, Membership.mem U u -> B u)

/-- Backward reachability `Pre*(target)` for a `LocFreeAOTPS` anchored on `Huet80.RedStar`. -/
def LocFreePreStar {Sigma : Type} (lf : LocFreeAOTPS Sigma)
    (target : GTree lf.sym -> Prop) (t : GTree lf.sym) : Prop :=
  RedStar (LocFreeAltStepSet lf) (fun x => x = t) target

/-- Inductive backward reachability closure for `LocFreeAOTPS`. -/
inductive LocFreeIndPreStar {Sigma : Type} (lf : LocFreeAOTPS Sigma)
    (target : GTree lf.sym -> Prop) : GTree lf.sym -> Prop where
  -- Target trees belong to `Pre*` in zero steps.
  | base {t : GTree lf.sym} : target t -> LocFreeIndPreStar lf target t
  -- Predecessor step: `t -> U` with every `u in U` in `LocFreeIndPreStar`.
  | step {t : GTree lf.sym} {U : List (GTree lf.sym)} :
      LocFreeStep lf t U -> (forall u, Membership.mem U u -> LocFreeIndPreStar lf target u) ->
      LocFreeIndPreStar lf target t

/-- Pointwise lifting of `LocFreeIndPreStar` along `LocFreeAltStepSet`. -/
private theorem locFreeAltStepSet_preserves_ind {Sigma : Type} {lf : LocFreeAOTPS Sigma}
    {target A B : GTree lf.sym -> Prop}
    (hstep : LocFreeAltStepSet lf A B) (hB : forall t, B t -> LocFreeIndPreStar lf target t) :
    forall t, A t -> LocFreeIndPreStar lf target t := by
  intro t ht; cases hstep t ht with
  | inl htB => exact hB t htB
  | inr hUex =>
      match hUex with
      | Exists.intro U (And.intro hU hUB) => exact LocFreeIndPreStar.step hU (fun u hu => hB u (hUB u hu))

/-- Left-monotonicity helper for `RedStar (LocFreeAltStepSet lf)`. -/
private theorem redStar_locFree_union {Sigma : Type} {lf : LocFreeAOTPS Sigma}
    {A1 A2 B : GTree lf.sym -> Prop} (h1 : RedStar (LocFreeAltStepSet lf) A1 B)
    (h2 : RedStar (LocFreeAltStepSet lf) A2 B) :
    RedStar (LocFreeAltStepSet lf) (fun x => A1 x \/ A2 x) B :=
  @RedStar.induction_head _ (LocFreeAltStepSet lf)
    (fun X Y => RedStar (LocFreeAltStepSet lf) A2 Y ->
      RedStar (LocFreeAltStepSet lf) (fun x => X x \/ A2 x) Y)
    (fun Y h2' =>
      @RedStar.induction_head _ (LocFreeAltStepSet lf)
        (fun Z W => RedStar (LocFreeAltStepSet lf) (fun x => W x \/ Z x) W)
        (fun _ => RedStar.single (fun _ hx => Or.inl (match hx with | Or.inl h => h | Or.inr h => h)))
        (fun hs2 _ ih2 => RedStar.head (fun x hx => match hx with
          | Or.inl hxb => Or.inl (Or.inl hxb)
          | Or.inr hxa => match hs2 x hxa with
            | Or.inl hy => Or.inl (Or.inr hy)
            | Or.inr (Exists.intro U (And.intro hU hUY)) =>
                Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inr (hUY u hu))))) ih2)
        A2 Y h2')
    (fun hs1 _ ih1 h2' => RedStar.head (fun x hx => match hx with
      | Or.inl hxa => match hs1 x hxa with
        | Or.inl hy => Or.inl (Or.inl hy)
        | Or.inr (Exists.intro U (And.intro hU hUY)) =>
            Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inl (hUY u hu))))
      | Or.inr hxa2 => Or.inl (Or.inr hxa2)) (ih1 h2'))
    A1 B h1 h2

/-- Equivalence between `LocFreePreStar` and `LocFreeIndPreStar`. -/
theorem locFreePreStar_iff_ind {Sigma : Type} {lf : LocFreeAOTPS Sigma}
    {target : GTree lf.sym -> Prop} {t : GTree lf.sym} :
    LocFreePreStar lf target t <-> LocFreeIndPreStar lf target t := by
  constructor
  . intro hpre
    exact @RedStar.induction_head _ (LocFreeAltStepSet lf)
      (fun X Y => (forall x, Y x -> LocFreeIndPreStar lf target x) ->
        forall x, X x -> LocFreeIndPreStar lf target x)
      (fun _ h x hx => h x hx)
      (fun h1 _ ih h x hx => locFreeAltStepSet_preserves_ind h1 (ih h) x hx)
      (fun x => x = t) target hpre (fun _ hx => LocFreeIndPreStar.base hx) t rfl
  . intro hind; induction hind with
    | base ht => exact RedStar.single (fun _ hx => Or.inl (by subst hx; exact ht))
    | @step t0 U hstep _ ih =>
        have hlist : forall V : List (GTree lf.sym),
            (forall u, Membership.mem V u -> LocFreePreStar lf target u) ->
            RedStar (LocFreeAltStepSet lf) (fun x => Membership.mem V x) target := by
          intro V hV; induction V with
          | nil => exact RedStar.single (fun _ hx => False.elim (List.not_mem_nil hx))
          | cons v vs ihv =>
              have hcomb := redStar_locFree_union (hV v (List.mem_cons_self ..))
                (ihv (fun u hu => hV u (List.mem_cons_of_mem v hu)))
              have heqSet : (fun x => Membership.mem (v :: vs) x) =
                  (fun x => x = v \/ Membership.mem vs x) :=
                funext (fun _ => propext List.mem_cons)
              rw [heqSet]; exact hcomb
        exact RedStar.head
          (fun x hx => Or.inr (Exists.intro U (And.intro (by subst hx; exact hstep) (fun _ hu => hu))))
          (hlist U ih)

/-- Alphabet for location-free AOTPS: original symbols `.inl a` plus root-marked `(a, p)`. -/
abbrev LocFreeSym (Sigma P : Type) : Type := Sum Sigma (Prod Sigma P)

/-- Ordered ranked signature on `LocFreeSym Sigma P` inheriting rank and order from `Sigma`. -/
def locFreeOrdSym {Sigma P : Type} (sym : OrdSym Sigma) : OrdSym (LocFreeSym Sigma P) where
  rank := fun s => match s with | .inl a => sym.rank a | .inr (a, _) => sym.rank a
  ord := fun s => match s with | .inl a => sym.ord a | .inr (a, _) => sym.ord a

/-- Encode an AOTPS configuration `(p, t)` as a single `LocFreeSym`-tree with root `(a, p)`. -/
def encLocFreeRaw {Sigma P : Type} (p : P) : Term Sigma OVar -> Term (LocFreeSym Sigma P) OVar
  | .var x => .var x
  | .app a ts => .app (.inr (a, p)) (ts.map (mapSymTerm Sum.inl))

/-- Equation lemma for `encLocFreeRaw p (.app a ts)`. -/
theorem encLocFreeRaw_app {Sigma P : Type} (p : P) (a : Sigma) (ts : List (Term Sigma OVar)) :
    encLocFreeRaw p (.app a ts) = .app (.inr (a, p)) (ts.map (mapSymTerm Sum.inl)) := by
  simp [encLocFreeRaw]

/-- Encode an AOTPS configuration `(p, t)` as a `GTree (locFreeOrdSym sym)`. -/
def encLocFreeTree {Sigma P : Type} (sym : OrdSym Sigma) (c : AOTPSConfig sym P) :
    GTree (locFreeOrdSym (P := P) sym) where
  term := encLocFreeRaw c.1 c.2.term
  wellArity := by
    have hwa := c.2.wellArity; cases ht : c.2.term with
    | var _ => have hg := c.2.ground; rw [ht] at hg; unfold Term.Ground at hg; simp at hg
    | app a ts =>
        rw [ht] at hwa; cases hwa with
        | app hlen hsub =>
            rw [encLocFreeRaw_app]
            refine Term.WellArity.app ?_ (fun u hu => ?_)
            . rw [list_map_length]; exact hlen
            . match List.mem_map.mp hu with
              | Exists.intro v (And.intro hv heq) =>
                  subst heq; exact mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) v (hsub v hv)
  ground := by
    have hg := c.2.ground; cases ht : c.2.term with
    | var _ => rw [ht] at hg; unfold Term.Ground at hg; simp at hg
    | app a ts =>
        rw [ht] at hg; unfold Term.Ground at hg |-
        rw [encLocFreeRaw_app, Term.varList_app, List.flatMap_eq_nil_iff]
        rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg
        intro u hu; match List.mem_map.mp hu with
        | Exists.intro v (And.intro hv heq) =>
            subst heq; exact mapSymTerm_ground Sum.inl (hg v hv)

/-- Injectivity of `encLocFreeTree`. -/
theorem encLocFreeTree_inj {Sigma P : Type} (sym : OrdSym Sigma)
    {c1 c2 : AOTPSConfig sym P} (h : encLocFreeTree sym c1 = encLocFreeTree sym c2) :
    c1 = c2 := by
  have ht := congrArg GTree.term h; dsimp only [encLocFreeTree] at ht
  cases hc1 : c1.2.term with
  | var _ => have hg := c1.2.ground; rw [hc1] at hg; unfold Term.Ground at hg; simp at hg
  | app a1 ts1 =>
      cases hc2 : c2.2.term with
      | var _ => have hg := c2.2.ground; rw [hc2] at hg; unfold Term.Ground at hg; simp at hg
      | app a2 ts2 =>
          rw [hc1, hc2, encLocFreeRaw_app, encLocFreeRaw_app, Term.app.injEq,
            Sum.inr.injEq, Prod.mk.injEq] at ht
          have hp : c1.1 = c2.1 := ht.1.2
          have ha : a1 = a2 := ht.1.1; subst ha
          have hts : ts1 = ts2 := by
            have hmp := ht.2; clear ht hc1 hc2
            induction ts1 generalizing ts2 with
            | nil => cases ts2 with | nil => rfl | cons _ _ => cases hmp
            | cons u1 us1 ih =>
                cases ts2 with | nil => cases hmp | cons u2 us2 =>
                simp only [List.map_cons, List.cons.injEq] at hmp
                exact congr (congrArg List.cons
                  (mapSymTerm_inj (fun _ _ h0 => Sum.inl.inj h0) u1 u2 hmp.1)) (ih us2 hmp.2)
          exact Prod.ext hp (GTree.ext (by rw [hc1, hc2, hts]))

/-- Canonical order range `[minOrd, ..., maxOrd]`. -/
def orderRange (minOrd maxOrd : Nat) : List Nat :=
  (List.range (maxOrd + 1 - minOrd)).map (fun k => k + minOrd)

/-- Exact membership characterization of `orderRange minOrd maxOrd`. -/
theorem mem_orderRange_iff (minOrd maxOrd o : Nat) :
    Membership.mem (orderRange minOrd maxOrd) o <-> (minOrd <= o /\ o <= maxOrd) := by
  unfold orderRange; rw [List.mem_map]; constructor
  . intro h; match h with
    | Exists.intro k (And.intro hk heq) =>
        rw [List.mem_range] at hk; subst heq
        exact And.intro (Nat.le_add_left _ _) (Nat.le_of_lt_succ (Nat.lt_sub_iff_add_lt.mp hk))
  . intro h
    refine Exists.intro (o - minOrd) (And.intro ?_ (Nat.sub_add_cancel h.1))
    rw [List.mem_range]; exact sub_lt_succ_sub_of_le h.1 h.2

/-- Split a variable-argument list around the first occurrence of `.var x`. -/
def splitAtVar {Sigma : Type} (x : OVar) :
    List (Term Sigma OVar) -> Option (Prod (List (Term Sigma OVar)) (List (Term Sigma OVar)))
  | [] => none
  | u :: us =>
      match u with
      | .var y =>
          if y == x then some ([], us)
          else match splitAtVar x us with | some (l, r) => some (u :: l, r) | none => none
      | .app _ _ =>
          match splitAtVar x us with | some (l, r) => some (u :: l, r) | none => none

/-- If `splitAtVar x us = some (l, r)`, then `us = l ++ [.var x] ++ r`. -/
theorem splitAtVar_sound {Sigma : Type} (x : OVar) :
    forall (us : List (Term Sigma OVar)) (l r : List (Term Sigma OVar)),
      splitAtVar x us = some (l, r) -> us = l ++ [.var x] ++ r
  | [], _, _, h => by cases h
  | u :: us, l, r, h => by
      dsimp only [splitAtVar] at h
      cases u with
      | var y =>
          dsimp only at h
          cases hy : (y == x) with
          | true =>
              rw [hy] at h; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
              rw [<- h.1, <- h.2, beq_iff_eq.mp hy]; rfl
          | false =>
              rw [hy] at h; simp only [Bool.false_eq_true, ite_false] at h
              cases hs : splitAtVar x us with
              | none => rw [hs] at h; cases h
              | some p =>
                  rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rw [<- h.1, <- h.2]
                  exact congrArg (List.cons (.var y)) (splitAtVar_sound x us p.1 p.2 hs)
      | app a ts =>
          dsimp only at h
          cases hs : splitAtVar x us with
          | none => rw [hs] at h; cases h
          | some p =>
              rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [<- h.1, <- h.2]
              exact congrArg (List.cons (.app a ts)) (splitAtVar_sound x us p.1 p.2 hs)

/-- Completeness of `splitAtVar x us` on flat argument lists containing `x`. -/
theorem splitAtVar_complete {Sigma : Type} (x : OVar) :
    forall us : List (Term Sigma OVar),
      us.all Term.isVar = true ->
      Membership.mem (us.flatMap Term.varList) x ->
      Exists (fun p => splitAtVar x us = some p)
  | [], _, hx => by cases hx
  | u :: us, hall, hx => by
      cases u with
      | app _ _ => simp [List.all_cons, Term.isVar] at hall
      | var y =>
          simp only [List.all_cons, Bool.and_eq_true] at hall
          simp only [List.flatMap_cons, Term.varList_var, List.singleton_append, List.mem_cons] at hx
          dsimp only [splitAtVar]
          cases hy : (y == x) with
          | true => exact Exists.intro ([], us) rfl
          | false =>
              have hxt : Membership.mem (us.flatMap Term.varList) x := by
                cases hx with
                | inl heq => rw [beq_iff_eq.mpr heq.symm] at hy; cases hy
                | inr htl => exact htl
              match splitAtVar_complete x us hall.2 hxt with
              | Exists.intro p hp => rw [hp]; exact Exists.intro (Term.var y :: p.1, p.2) rfl

/-- Construct all location-free rules corresponding to a single flat non-deep-var rule `rl`. -/
def locFreeRulesForRule {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P) (minOrd : Nat)
    (rl : AOTPSRule sys.sym P) : List (LocFreeRule (locFreeOrdSym (P := P) sys.sym)) :=
  match rl.lhs, rl.rhs with
  | .shallow a args, .app c rs =>
      [ { lhs := .shallow (.inr (a, rl.src)) (args.map (mapSymTerm Sum.inl))
          dst := rl.dst.map (fun q => .app (.inr (c, q)) (rs.map (mapSymTerm Sum.inl))) } ]
  | .deep a leftArgs lookRoot lookArgs rightArgs, .app c rs =>
      [ { lhs := .deep (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl))
            (.inl lookRoot) (lookArgs.map (mapSymTerm Sum.inl))
            (rightArgs.map (mapSymTerm Sum.inl))
          dst := rl.dst.map (fun q => .app (.inr (c, q)) (rs.map (mapSymTerm Sum.inl))) } ]
  | .shallow a args, .var xk =>
      match splitAtVar xk args with
      | none => []
      | some (leftArgs, rightArgs) =>
          let base := freshVarBase rl
          let cands := (FinAlpha.univ : List Sigma).filter (fun c => sys.sym.ord c == xk.order)
          cands.flatMap (fun c =>
            let osList := listProd (List.replicate (sys.sym.rank c) (orderRange minOrd sys.orderBound))
            osList.map (fun os =>
              let ys := (listWithIdx 0 os).map (fun pr => OVar.mk pr.2 (base + pr.1))
              { lhs := .deep (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl))
                  (.inl c) (ys.map Term.var) (rightArgs.map (mapSymTerm Sum.inl))
                dst := rl.dst.map (fun q => .app (.inr (c, q)) (ys.map Term.var)) }))
  | .deep _ _ _ _ _, .var _ => []

/-- Helper: `ys` constructed from `(listWithIdx 0 os)` is duplicate-free with fresh names `>= base`. -/
private theorem fresh_ys_nodup_and_bounds (base : Nat) :
    forall os : List Nat,
      let ys := (listWithIdx 0 os).map (fun pr => OVar.mk pr.2 (base + pr.1))
      ys.length = os.length /\ ys.Nodup /\
      (forall y, Membership.mem ys y -> base <= y.name /\ Membership.mem os y.order) := by
  intro os
  have hgen : forall (off : Nat) (ks : List Nat),
      let ys := (listWithIdx off ks).map (fun pr => OVar.mk pr.2 (base + pr.1))
      ys.length = ks.length /\ ys.Nodup /\
      (forall y, Membership.mem ys y -> base + off <= y.name /\ Membership.mem ks y.order) := by
    intro off ks; induction ks generalizing off with
    | nil => exact And.intro rfl (And.intro List.nodup_nil (fun _ h => by cases h))
    | cons o os' ih =>
        have ih1 := ih (off + 1)
        refine And.intro (congrArg Nat.succ ih1.1) (And.intro ?_ ?_)
        . simp only [listWithIdx, List.map_cons]
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_) ih1.2.1)
          have hb := (ih1.2.2 _ hm).1
          have hne : base + (off + 1) <= base + off := hb
          rw [<- Nat.add_assoc] at hne; exact Nat.not_lt_of_le hne (Nat.lt_succ_self _)
        . intro y hy; simp only [listWithIdx, List.map_cons, List.mem_cons] at hy
          cases hy with
          | inl heq => subst heq; exact And.intro (Nat.le_refl _) (List.mem_cons_self ..)
          | inr htl =>
              have h1 := ih1.2.2 y htl
              exact And.intro (Nat.le_trans (Nat.le_add_right _ 1)
                (by rw [Nat.add_assoc]; exact h1.1)) (List.mem_cons_of_mem o h1.2)
  simpa using hgen 0 os

/-- Helper: indexing `(listWithIdx 0 ks)[j]` yields `(j, ks[j])`. -/
private theorem listWithIdx_getElem (ks : List Nat) (j : Nat)
    (hj1 : j < (listWithIdx 0 ks).length) (hj2 : j < ks.length) :
    (listWithIdx 0 ks)[j]'hj1 = (j, ks[j]'hj2) := by
  have hgen : forall (off : Nat) (us : List Nat) (i : Nat)
      (hi1 : i < (listWithIdx off us).length) (hi2 : i < us.length),
      (listWithIdx off us)[i]'hi1 = (off + i, us[i]'hi2) := by
    intro off us; induction us generalizing off with
    | nil => intro i hi1; cases hi1
    | cons u0 us0 ihu =>
        intro i hi1 hi2; cases i with
        | zero => simp [listWithIdx]
        | succ i' =>
            simp only [listWithIdx, List.getElem_cons_succ]
            rw [ihu (off + 1) i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2),
              Nat.add_assoc, Nat.add_comm 1 i']
  have h0 := hgen 0 ks j hj1 hj2; rw [Nat.zero_add] at h0; exact h0

/-- Helper: properties of every rule produced by `locFreeRulesForRule`. -/
private theorem locFreeRulesForRule_props {Sigma P : Type} [FinAlpha Sigma]
    (sys : AOTPS Sigma P) (minOrd : Nat)
    (rl : AOTPSRule sys.sym P) (hrl : Membership.mem sys.rules rl)
    (hflat : rl.lhs.isFlat = true) :
    forall rl' : LocFreeRule (locFreeOrdSym (P := P) sys.sym),
      Membership.mem (locFreeRulesForRule sys minOrd rl) rl' ->
      rl'.WellFormed sys.orderBound /\
      rl'.lhs.isFlat = true /\
      (rl.dst.length = 1 -> rl'.dst.length = 1) /\
      ((forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order) ->
        (forall x, rl'.lhs.toTerm.hasVar x -> minOrd <= x.order)) := by
  intro rl' hrl'; have hwf := sys.rules_wf rl hrl
  have hflatMap : forall xs : List (Term Sigma OVar),
      xs.all Term.isVar = true ->
      (xs.map (mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)).all Term.isVar = true := by
    intro xs h; induction xs with
    | nil => rfl
    | cons u us ih =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        simp only [List.map_cons, List.all_cons, mapSymTerm_isVar, Bool.and_eq_true]
        exact And.intro h.1 (ih h.2)
  have hunit : ({ src := (), lhs := rl.lhs, dst := [()], rhs := rl.rhs } :
      AOTPSRule sys.sym Unit).WellFormed sys.orderBound := hwf
  have hlifted := mapSymRule_wellFormed (sym' := locFreeOrdSym (P := P) sys.sym)
    Sum.inl (fun _ => rfl) (fun _ => rfl) sys.orderBound rl.lhs rl.rhs hunit hwf.1
  have hdstWf : forall (c : Sigma) (rs : List (Term Sigma OVar)),
      rl.rhs = .app c rs ->
      (forall r', Membership.mem (rl.dst.map (fun q =>
          Term.app (Sum.inr (c, q) : LocFreeSym Sigma P) (rs.map (mapSymTerm Sum.inl)))) r' ->
        r'.WellArity (locFreeOrdSym (P := P) sys.sym).rank /\
        (forall x, r'.hasVar x -> rl.lhs.toTerm.hasVar x)) /\
      (forall (u : Term (LocFreeSym Sigma P) OVar) (u0 : Term Sigma OVar),
        u = mapSymTerm Sum.inl u0 ->
        (IsVarOrRelGround u0 (.app c rs) ->
          forall r', Membership.mem (rl.dst.map (fun q =>
            Term.app (Sum.inr (c, q) : LocFreeSym Sigma P) (rs.map (mapSymTerm Sum.inl)))) r' ->
            IsVarOrRelGround u r') /\
        (RelGround u0 (.app c rs) ->
          forall r', Membership.mem (rl.dst.map (fun q =>
            Term.app (Sum.inr (c, q) : LocFreeSym Sigma P) (rs.map (mapSymTerm Sum.inl)))) r' ->
            RelGround u r')) := by
    intro c rs hr
    have hrWa := hwf.2.1; rw [hr] at hrWa
    cases hrWa with | app hlenR hsubR =>
    refine And.intro (fun r' hr' => ?_) (fun u u0 hu => ?_)
    . match List.mem_map.mp hr' with
      | Exists.intro q (And.intro _ heq) =>
          subst heq
          refine And.intro (Term.WellArity.app (by rw [list_map_length]; exact hlenR) (fun w hw => ?_))
            (fun x hx => ?_)
          . match List.mem_map.mp hw with
            | Exists.intro v (And.intro hv heqv) =>
                subst heqv; exact mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) v (hsubR v hv)
          . rw [Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList] at hx
            exact hwf.2.2.2.1 x (by rw [hr, Term.hasVar, Term.varList_app]; exact hx)
    . subst hu; refine And.intro (fun hivr r' hr' => ?_) (fun hrg r' hr' => ?_)
      . match List.mem_map.mp hr' with
        | Exists.intro q (And.intro _ heq) =>
            subst heq
            cases hivr with
            | inl hv =>
                match hv with
                | Exists.intro x hx =>
                    subst hx; rw [mapSymTerm_var]; exact Or.inl (Exists.intro x rfl)
            | inr hg =>
                refine Or.inr (fun x hxu hxr => hg x ((mapSymTerm_hasVar Sum.inl u0 x).mp hxu) ?_)
                rw [Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList] at hxr
                rw [Term.hasVar, Term.varList_app]; exact hxr
      . match List.mem_map.mp hr' with
        | Exists.intro q (And.intro _ heq) =>
            subst heq; intro x hxu hxr
            rw [Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList] at hxr
            exact hrg x ((mapSymTerm_hasVar Sum.inl u0 x).mp hxu)
              (by rw [Term.hasVar, Term.varList_app]; exact hxr)
  dsimp only [locFreeRulesForRule] at hrl'; split at hrl'
  . next a args c rs hl hr =>
      rw [List.mem_singleton.mp hrl']; have hd := hdstWf c rs hr
      have h1 := hlifted; rw [hl] at h1
      have hwaL : Term.WellArity (locFreeOrdSym (P := P) sys.sym).rank
          (.app (.inr (a, rl.src)) (args.map (mapSymTerm Sum.inl))) := by
        cases h1.1 with | app hlen hsub => exact Term.WellArity.app hlen hsub
      have hlinL : IsLinearTerm (.app (.inr (a, rl.src)) (args.map (mapSymTerm Sum.inl))) := by
        have hl0 := h1.2.2.1; unfold IsLinearTerm at hl0 |-
        dsimp only [mapSymLHS, RuleLHS.toTerm] at hl0 |-
        rw [Term.varList_app] at hl0; rw [Term.varList_app]; exact hl0
      refine And.intro ?_ (And.intro ?_ (And.intro (fun h => by simp [h]) ?_))
      . refine And.intro hwaL (And.intro (fun r' hr' => (hd.1 r' hr').1)
          (And.intro hlinL (And.intro (fun r' hr' x hx => by
              rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList]
              have h0 := (hd.1 r' hr').2 x hx
              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at h0; exact h0)
            (And.intro (fun x hx => by
                apply h1.2.2.2.2.1 x
                dsimp only [mapSymLHS, RuleLHS.toTerm] at hx |-
                rw [Term.hasVar, Term.varList_app] at hx |-; exact hx)
              (fun r' hr' u hu => by
                match List.mem_map.mp hu with
                | Exists.intro v (And.intro hv heqv) =>
                    have hwv := hwf.2.2.2.2.2; rw [hl, hr] at hwv
                    exact (hd.2 u v heqv.symm).1 (hwv v hv) r' hr')))))
      . rw [hl, RuleLHS.isFlat] at hflat; exact hflatMap args hflat
      . intro hminV x hx
        rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList] at hx
        exact hminV x (by rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]; exact hx)
  . next a leftArgs lookRoot lookArgs rightArgs c rs hl hr =>
      rw [List.mem_singleton.mp hrl']; have hd := hdstWf c rs hr
      have h1 := hlifted; rw [hl] at h1
      have hwaL : Term.WellArity (locFreeOrdSym (P := P) sys.sym).rank
          (.app (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl) ++
            [.app (.inl lookRoot) (lookArgs.map (mapSymTerm Sum.inl))] ++
            rightArgs.map (mapSymTerm Sum.inl))) := by
        cases h1.1 with | app hlen hsub =>
          refine Term.WellArity.app hlen (fun w hw => ?_)
          exact hsub w hw
      have hlinL : IsLinearTerm (.app (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl) ++
            [.app (.inl lookRoot) (lookArgs.map (mapSymTerm Sum.inl))] ++
            rightArgs.map (mapSymTerm Sum.inl))) := by
        have hl0 := h1.2.2.1; unfold IsLinearTerm at hl0 |-
        rw [mapSymLHS_toTerm, mapSymTerm_varList] at hl0
        dsimp only [RuleLHS.toTerm] at hl0 |-
        simp only [Term.varList_app, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, mapSymTerm_flatMap_varList] at hl0 |-
        exact hl0
      refine And.intro ?_ (And.intro ?_ (And.intro (fun h => by simp [h]) ?_))
      . refine And.intro hwaL (And.intro (fun r' hr' => (hd.1 r' hr').1)
          (And.intro hlinL (And.intro (fun r' hr' x hx => by
              have h0 := (hd.1 r' hr').2 x hx
              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at h0
              rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                Term.varList_app, mapSymTerm_flatMap_varList] at h0 |-; exact h0)
            (And.intro (fun x hx => by
                apply h1.2.2.2.2.1 x
                rw [mapSymLHS_toTerm, mapSymTerm_hasVar]
                dsimp only [RuleLHS.toTerm] at hx |-
                simp only [Term.hasVar, Term.varList_app, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, mapSymTerm_flatMap_varList] at hx |-
                exact hx)
              (fun r' hr' => by
                have hwv := hwf.2.2.2.2.2; rw [hl, hr] at hwv
                refine And.intro (fun u hu => by
                    rw [<- List.map_append] at hu
                    match List.mem_map.mp hu with
                    | Exists.intro v (And.intro hv heqv) =>
                        exact (hd.2 u v heqv.symm).1 (hwv.1 v hv) r' hr')
                  (And.intro (fun v hv => by
                      match List.mem_map.mp hv with
                      | Exists.intro w (And.intro hw heqv) =>
                          exact (hd.2 v w heqv.symm).1 (hwv.2.1 w hw) r' hr')
                    (fun u hu hle => by
                      rw [<- List.map_append] at hu
                      match List.mem_map.mp hu with
                      | Exists.intro v (And.intro hv heqv) =>
                          have hle0 : termOrder sys.sym v <= sys.sym.ord lookRoot := by
                            rw [<- heqv, mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl)] at hle
                            exact hle
                          exact (hd.2 u v heqv.symm).2 (hwv.2.2 v hv hle0) r' hr')))))))
      . rw [hl, RuleLHS.isFlat, Bool.and_eq_true, Bool.and_eq_true] at hflat
        dsimp only [RuleLHS.isFlat]; rw [hflatMap _ hflat.1.1, hflatMap _ hflat.1.2, hflatMap _ hflat.2]; rfl
      . intro hminV x hx
        refine hminV x ?_; rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
        simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_app,
          mapSymTerm_flatMap_varList] at hx |-
        exact hx
  . next a args xk hl hr =>
      split at hrl'
      . cases hrl'
      . next leftArgs rightArgs hsp =>
          have hsplit := splitAtVar_sound xk args leftArgs rightArgs hsp
          match List.mem_flatMap.mp hrl' with
          | Exists.intro c (And.intro hc hm) => match List.mem_map.mp hm with
            | Exists.intro os (And.intro hos hrlEq) =>
                subst hrlEq; rw [List.mem_filter] at hc
                have hrelOs := (mem_listProd_iff _ _).mp hos
                have hosLen : os.length = sys.sym.rank c :=
                  (ListRel.length_eq hrelOs).symm.trans (List.length_replicate ..)
                have hosMem : forall o, Membership.mem os o -> minOrd <= o /\ o <= sys.orderBound := by
                  intro o ho; match listRel_mem_right hrelOs ho with
                  | Exists.intro rng (And.intro hrng hmem) =>
                      rw [(List.mem_replicate.mp hrng).2] at hmem
                      exact (mem_orderRange_iff minOrd sys.orderBound o).mp hmem
                let ys := (listWithIdx 0 os).map (fun pr => OVar.mk pr.2 (freshVarBase rl + pr.1))
                have hysP := fresh_ys_nodup_and_bounds (freshVarBase rl) os
                have hdisjLR : forall y, Membership.mem ys y ->
                    Not (Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) y) := by
                  intro y hy hmLR
                  have hyInLhs : rl.lhs.toTerm.hasVar y := by
                    rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, Term.varList_var, List.mem_append]
                    cases List.mem_append.mp (by rw [List.flatMap_append] at hmLR; exact hmLR) with
                    | inl hL => exact Or.inl (Or.inl hL) | inr hR => exact Or.inr hR
                  exact Nat.not_lt_of_le (hysP.2.2 y hy).1 (var_name_lt_freshVarBase rl y (Or.inl hyInLhs))
                have hlin0 := hwf.2.2.1; rw [hl, hsplit, RuleLHS.toTerm] at hlin0
                unfold IsLinearTerm at hlin0; rw [Term.varList_app] at hlin0
                simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, Term.varList_var] at hlin0
                have hsp1 := nodup_append_left_right hlin0; have hsp2 := nodup_append_left_right hsp1.1
                have hdisj1 := List.nodup_append.mp hlin0
                have hwa0 := hwf.1; rw [hl, hsplit, RuleLHS.toTerm] at hwa0
                refine And.intro ?_ (And.intro ?_ (And.intro (fun h => by simp [h]) ?_))
                . cases hwa0 with | app hlenA hsubA =>
                    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
                    . refine Term.WellArity.app (by
                          simp only [List.length_append, list_map_length, List.length_singleton]
                            at hlenA |-
                          exact hlenA)
                        (fun u hu => by
                          simp only [List.mem_append, List.mem_singleton] at hu
                          cases hu with
                          | inl h12 =>
                              cases h12 with
                              | inl hL =>
                                  match List.mem_map.mp hL with
                                  | Exists.intro v (And.intro hv heq) =>
                                      subst heq
                                      exact mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) v
                                        (hsubA v (List.mem_append_left _ (List.mem_append_left _ hv)))
                              | inr hMid =>
                                  subst hMid
                                  exact Term.WellArity.app
                                    (by rw [list_map_length]; exact hysP.1.trans hosLen) (fun w hw => by
                                      match List.mem_map.mp hw with
                                      | Exists.intro _ (And.intro _ heq) =>
                                          subst heq; exact Term.WellArity.var _)
                          | inr hR =>
                              match List.mem_map.mp hR with
                              | Exists.intro v (And.intro hv heq) =>
                                  subst heq
                                  exact mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) v
                                    (hsubA v (List.mem_append_right _ hv)))
                    . intro r' hr'; match List.mem_map.mp hr' with
                      | Exists.intro _ (And.intro _ heq) =>
                          subst heq; exact Term.WellArity.app
                            (by rw [list_map_length]; exact hysP.1.trans hosLen) (fun w hw => by
                              match List.mem_map.mp hw with
                              | Exists.intro _ (And.intro _ heq2) => subst heq2; exact Term.WellArity.var _)
                    . unfold IsLinearTerm; rw [RuleLHS.toTerm, Term.varList_app]
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                        Term.varList_app, flatMap_varList_map_var, mapSymTerm_flatMap_varList]
                      refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr
                        (And.intro hsp2.1 (And.intro hysP.2.1 (fun a1 ha1 b1 hb1 heq => by
                          subst heq; rw [List.flatMap_append] at hdisjLR
                          exact hdisjLR a1 hb1 (List.mem_append_left _ ha1)))))
                        (And.intro hsp1.2 (fun a1 ha1 b1 hb1 heq => by
                          subst heq; cases List.mem_append.mp ha1 with
                          | inl haL => exact hdisj1.2.2 a1 (List.mem_append_left _ haL) a1 hb1 rfl
                          | inr haY =>
                              rw [List.flatMap_append] at hdisjLR
                              exact hdisjLR a1 haY (List.mem_append_right _ hb1))))
                    . intro r' hr' x hx; match List.mem_map.mp hr' with
                      | Exists.intro _ (And.intro _ heq) =>
                          subst heq; rw [Term.hasVar, Term.varList_app, flatMap_varList_map_var] at hx
                          rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, Term.varList_app, flatMap_varList_map_var, List.mem_append]
                          exact Or.inl (Or.inr hx)
                    . intro x hx; rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                        Term.varList_app, flatMap_varList_map_var, mapSymTerm_flatMap_varList, List.mem_append] at hx
                      cases hx with
                      | inl h12 => cases h12 with
                        | inl hL => exact hwf.2.2.2.2.1 x (by
                            rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                            simp only [List.flatMap_append, List.mem_append]; exact Or.inl (Or.inl hL))
                        | inr hY => exact (hosMem x.order (hysP.2.2 x hY).2).2
                      | inr hR => exact hwf.2.2.2.2.1 x (by
                          rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                          simp only [List.flatMap_append, List.mem_append]; exact Or.inr hR)
                    . intro r' hr'; match List.mem_map.mp hr' with
                      | Exists.intro q (And.intro _ heq) =>
                          subst heq
                          have hrgLR : forall u,
                              Membership.mem (leftArgs.map (mapSymTerm (V := OVar) Sum.inl) ++
                                rightArgs.map (mapSymTerm (V := OVar) Sum.inl)) u ->
                              RelGround u (.app (.inr (c, q)) (ys.map Term.var)) := by
                            intro u hu x hxu hxr
                            rw [Term.hasVar, Term.varList_app, flatMap_varList_map_var] at hxr
                            rw [<- List.map_append] at hu
                            match List.mem_map.mp hu with
                            | Exists.intro v (And.intro hv hueq) =>
                                subst hueq; rw [mapSymTerm_hasVar] at hxu
                                exact hdisjLR x hxr (List.mem_flatMap.mpr (Exists.intro v (And.intro hv hxu)))
                          refine And.intro (fun u hu => Or.inr (hrgLR u hu))
                            (And.intro (fun v hv => ?_) (fun u hu _ => hrgLR u hu))
                          match List.mem_map.mp hv with
                          | Exists.intro y (And.intro _ hyeq) => subst hyeq; exact Or.inl (Exists.intro y rfl)
                . rw [hl, hsplit, RuleLHS.isFlat, List.all_append, List.all_append,
                    Bool.and_eq_true, Bool.and_eq_true] at hflat
                  have hvarY : forall ys0 : List OVar,
                      (ys0.map (Term.var (F := LocFreeSym Sigma P))).all Term.isVar = true := by
                    intro ys0; induction ys0 with | nil => rfl | cons _ _ ih => simp [Term.isVar, ih]
                  dsimp only [RuleLHS.isFlat]; rw [hflatMap leftArgs hflat.1.1, hvarY, hflatMap rightArgs hflat.2]; rfl
                . intro hminV x hx; rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    Term.varList_app, flatMap_varList_map_var, mapSymTerm_flatMap_varList, List.mem_append] at hx
                  cases hx with
                  | inl h12 => cases h12 with
                    | inl hL => exact hminV x (by
                        rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                        simp only [List.flatMap_append, List.mem_append]; exact Or.inl (Or.inl hL))
                    | inr hY => exact (hosMem x.order (hysP.2.2 x hY).2).1
                  | inr hR => exact hminV x (by
                      rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                      simp only [List.flatMap_append, List.mem_append]; exact Or.inr hR)
  . cases hrl'

/-- Location-free extended AOTPS `locFreeSys` eliminating control locations (`App. E Step 2`). -/
def locFreeSys {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P) (minOrd : Nat)
    (hflat : IsFlat sys) : LocFreeAOTPS (LocFreeSym Sigma P) where
  orderBound := sys.orderBound
  sym := locFreeOrdSym sys.sym
  sym_order_le := fun s => by
    cases s with | inl a => exact sys.sym_order_le a | inr p => exact sys.sym_order_le p.1
  rules := sys.rules.attach.flatMap (fun pr => locFreeRulesForRule sys minOrd pr.1)
  rules_wf := fun rl' hrl' => by
    match List.mem_flatMap.mp hrl' with
    | Exists.intro pr (And.intro _ hmem) =>
        exact (locFreeRulesForRule_props sys minOrd pr.1 pr.2 (hflat pr.1 pr.2) rl' hmem).1

/-- `locFreeSys` is always flat (`LocFreeIsFlat`). -/
theorem locFreeSys_isFlat {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P) (minOrd : Nat)
    (hflat : IsFlat sys) : LocFreeIsFlat (locFreeSys sys minOrd hflat) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hmem) =>
      exact (locFreeRulesForRule_props sys minOrd pr.1 pr.2 (hflat pr.1 pr.2) rl' hmem).2.1

/-- `locFreeSys` preserves non-determinism (`IsNonDet sys -> LocFreeIsNonDet`). -/
theorem locFreeSys_isNonDet {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P) (minOrd : Nat)
    (hflat : IsFlat sys) (hnd : IsNonDet sys) :
    LocFreeIsNonDet (locFreeSys sys minOrd hflat) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hmem) =>
      exact (locFreeRulesForRule_props sys minOrd pr.1 pr.2 (hflat pr.1 pr.2) rl' hmem).2.2.1 (hnd pr.1 pr.2)

/-- `locFreeSys` preserves `OrderPositive` when `minOrd = 1`. -/
theorem locFreeSys_orderPositive {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (hflat : IsFlat sys) (hn : 1 <= sys.orderBound) (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order) :
    LocFreeOrderPositive (locFreeSys sys 1 hflat) := by
  refine And.intro hn (And.intro (fun s => ?_) (fun rl' hrl' x hx => ?_))
  . cases s with | inl a => exact hpos a | inr p => exact hpos p.1
  . match List.mem_flatMap.mp hrl' with
    | Exists.intro pr (And.intro _ hmem) =>
        exact (locFreeRulesForRule_props sys 1 pr.1 pr.2 (hflat pr.1 pr.2) rl' hmem).2.2.2
          (hvarPos pr.1 pr.2) x hx

/-- Helper: `ListRel` witness connecting `rl.dst.map (fun q => .app (.inr (c0, q)) ...)`
    to `(rl.dst.map (fun q => (q, u))).map (encLocFreeTree sys.sym)`. -/
private theorem listRel_locFree_dst {Sigma P : Type} {sym : OrdSym Sigma}
    (dst : List P) (c0 : Sigma) (rs : List (Term Sigma OVar))
    (sigma : Subst Sigma OVar) (sigma' : Subst (LocFreeSym Sigma P) OVar)
    (u : GTree sym) (huTerm : u.term = (Term.app c0 rs).subst sigma)
    (hsig : forall x, (Term.app c0 rs).hasVar x -> sigma' x = mapSymTerm Sum.inl (sigma x)) :
    ListRel (fun (r : Term (LocFreeSym Sigma P) OVar) (v : GTree (locFreeOrdSym (P := P) sym)) =>
        v.term = r.subst sigma')
      (dst.map (fun q =>
        Term.app (Sum.inr (c0, q) : LocFreeSym Sigma P) (rs.map (mapSymTerm Sum.inl))))
      ((dst.map (fun q => (q, u))).map (encLocFreeTree sym)) := by
  induction dst with
  | nil => exact ListRel.nil
  | cons q qs ih =>
      simp only [List.map_cons]; refine ListRel.cons ?_ ih
      dsimp only [encLocFreeTree]
      rw [huTerm, Term.subst_app, encLocFreeRaw_app, Term.subst_app, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left (fun r hr => ?_)
      dsimp only [Function.comp]; rw [<- mapSymTerm_subst Sum.inl sigma r]
      refine Term.subst_congr (fun x hx => ?_); rw [mapSymTerm_hasVar] at hx
      refine (hsig x ?_).symm
      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
      exact Exists.intro r (And.intro hr hx)

/-- Forward one-step simulation from `sys` to `locFreeSys`. -/
private theorem locFree_step_fwd {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat) (hflat : IsFlat sys) (hndv : NoDeepVarRhs sys)
    (hminSym : forall a : Sigma, minOrd <= sys.sym.ord a)
    {c : AOTPSConfig sys.sym P} {U : List (AOTPSConfig sys.sym P)}
    (hstep : StepCfg sys c U) :
    LocFreeStep (locFreeSys sys minOrd hflat)
      (encLocFreeTree sys.sym c) (U.map (encLocFreeTree sys.sym)) := by
  match hstep with
  | Exists.intro rl (And.intro hrl (And.intro hsrc
      (Exists.intro sigma (And.intro hgs (And.intro hterm
        (Exists.intro u (And.intro huTerm hU))))))) =>
      have hwf := sys.rules_wf rl hrl
      let sigma' : Subst (LocFreeSym Sigma P) OVar := fun x => mapSymTerm Sum.inl (sigma x)
      have hsigWaOrdG : forall x, rl.lhs.toTerm.hasVar x ->
          (sigma' x).WellArity (locFreeOrdSym (P := P) sys.sym).rank /\
          termOrder (locFreeOrdSym (P := P) sys.sym) (sigma' x) = x.order /\
          (sigma' x).Ground := by
        intro x hx; have h1 := hgs x hx
        exact And.intro (mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) _ h1.1)
          (And.intro ((mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl) (sigma x)).trans h1.2.1)
            (mapSymTerm_ground Sum.inl h1.2.2))
      have liftSubst : forall xs : List (Term Sigma OVar),
          (xs.map (Term.subst sigma)).map (mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl) =
          (xs.map (mapSymTerm Sum.inl)).map (Term.subst sigma') := fun xs => by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun v _ => (mapSymTerm_subst Sum.inl sigma v).symm)
      have doApp : forall (c0 : Sigma) (rs : List (Term Sigma OVar)), rl.rhs = .app c0 rs ->
          LocFreeStep (locFreeSys sys minOrd hflat)
            (encLocFreeTree sys.sym c) (U.map (encLocFreeTree sys.sym)) := by
        intro c0 rs hr
        cases hl : rl.lhs with
        | shallow a args =>
            let rl' : LocFreeRule (locFreeOrdSym (P := P) sys.sym) :=
              { lhs := .shallow (.inr (a, rl.src)) (args.map (mapSymTerm Sum.inl))
                dst := rl.dst.map (fun q => .app (.inr (c0, q)) (rs.map (mapSymTerm Sum.inl))) }
            have hrl'Mem : Membership.mem (locFreeSys sys minOrd hflat).rules rl' := by
              refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk rl hrl)
                (And.intro (List.mem_attach _ _) ?_))
              dsimp only [locFreeRulesForRule]; rw [hl, hr]; exact List.mem_singleton.mpr rfl
            have hgs' : GroundSubstOn (locFreeOrdSym (P := P) sys.sym) rl'.lhs.toTerm.hasVar sigma' := by
              intro x hx; apply hsigWaOrdG x
              rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList] at hx
              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]; exact hx
            have hterm' : (encLocFreeTree sys.sym c).term = rl'.lhs.toTerm.subst sigma' := by
              dsimp only [encLocFreeTree, rl', RuleLHS.toTerm]
              rw [hterm, hl, RuleLHS.toTerm, Term.subst_app, encLocFreeRaw_app, <- hsrc,
                Term.subst_app, liftSubst]
            exact Exists.intro rl' (And.intro hrl'Mem (Exists.intro sigma' (And.intro hgs'
              (And.intro hterm' (Exists.intro (U.map (encLocFreeTree sys.sym)) (And.intro rfl
                (by
                  rw [hU]
                  exact listRel_locFree_dst rl.dst c0 rs sigma sigma' u
                    (by rw [<- hr]; exact huTerm) (fun _ _ => rfl))))))))
        | deep a leftArgs lookRoot lookArgs rightArgs =>
            let rl' : LocFreeRule (locFreeOrdSym (P := P) sys.sym) :=
              { lhs := .deep (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl))
                  (.inl lookRoot) (lookArgs.map (mapSymTerm Sum.inl)) (rightArgs.map (mapSymTerm Sum.inl))
                dst := rl.dst.map (fun q => .app (.inr (c0, q)) (rs.map (mapSymTerm Sum.inl))) }
            have hrl'Mem : Membership.mem (locFreeSys sys minOrd hflat).rules rl' := by
              refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk rl hrl)
                (And.intro (List.mem_attach _ _) ?_))
              dsimp only [locFreeRulesForRule]; rw [hl, hr]; exact List.mem_singleton.mpr rfl
            have hgs' : GroundSubstOn (locFreeOrdSym (P := P) sys.sym) rl'.lhs.toTerm.hasVar sigma' := by
              intro x hx; apply hsigWaOrdG x
              dsimp only [rl', RuleLHS.toTerm] at hx
              simp only [Term.hasVar, Term.varList_app, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, mapSymTerm_flatMap_varList] at hx
              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                Term.varList_app]
              exact hx
            have hterm' : (encLocFreeTree sys.sym c).term = rl'.lhs.toTerm.subst sigma' := by
              dsimp only [encLocFreeTree, rl', RuleLHS.toTerm]
              rw [hterm, hl, RuleLHS.toTerm, Term.subst_app, encLocFreeRaw_app, <- hsrc]
              simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app,
                mapSymTerm_app]
              congr 1; rw [liftSubst leftArgs, liftSubst lookArgs, liftSubst rightArgs]
            exact Exists.intro rl' (And.intro hrl'Mem (Exists.intro sigma' (And.intro hgs'
              (And.intro hterm' (Exists.intro (U.map (encLocFreeTree sys.sym)) (And.intro rfl
                (by
                  rw [hU]
                  exact listRel_locFree_dst rl.dst c0 rs sigma sigma' u
                    (by rw [<- hr]; exact huTerm) (fun _ _ => rfl))))))))
      cases hr : rl.rhs with
      | app c0 rs => exact doApp c0 rs hr
      | var xk =>
          cases hl : rl.lhs with
          | deep _ _ _ _ _ => exact False.elim (hndv rl hrl (by rw [hl]; rfl) (Exists.intro xk hr))
          | shallow a args =>
              have hflatL : args.all Term.isVar = true := by
                have h1 := hflat rl hrl; rw [hl, RuleLHS.isFlat] at h1; exact h1
              have hxkMem : Membership.mem (args.flatMap Term.varList) xk := by
                have h1 := hwf.2.2.2.1 xk (by rw [hr]; simp [Term.hasVar])
                rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at h1; exact h1
              match splitAtVar_complete xk args hflatL hxkMem with
              | Exists.intro (leftArgs, rightArgs) hsp =>
                  have hsplit := splitAtVar_sound xk args leftArgs rightArgs hsp
                  have hxkInLhs : rl.lhs.toTerm.hasVar xk := by
                    rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, Term.varList_var, List.mem_append]
                    exact Or.inl (Or.inr (List.mem_cons_self ..))
                  have hsigXk := hgs xk hxkInLhs
                  cases hxkTerm : sigma xk with
                  | var _ => have hg := hsigXk.2.2; rw [hxkTerm] at hg; unfold Term.Ground at hg; simp at hg
                  | app c0 tsK =>
                      have hwaK := hsigXk.1; rw [hxkTerm] at hwaK
                      cases hwaK with | app hlenK hsubK =>
                      have hordC : sys.sym.ord c0 = xk.order := by
                        have ho := hsigXk.2.1; rw [hxkTerm] at ho; exact ho
                      let os := tsK.map (termOrder sys.sym)
                      have hosMem : Membership.mem
                          (listProd (List.replicate (sys.sym.rank c0)
                            (orderRange minOrd sys.orderBound))) os := by
                        refine (mem_listProd_iff _ _).mpr ?_
                        have hgen : forall (k : Nat) (ts : List (Term Sigma OVar)), ts.length = k ->
                            (forall w, Membership.mem ts w ->
                              w.WellArity sys.sym.rank /\ w.Ground /\
                              minOrd <= termOrder sys.sym w /\ termOrder sys.sym w <= sys.orderBound) ->
                            ListRel Membership.mem (List.replicate k (orderRange minOrd sys.orderBound))
                              (ts.map (termOrder sys.sym)) := by
                          intro k ts hlt hts; induction ts generalizing k with
                          | nil => cases hlt; exact ListRel.nil
                          | cons w ws ihw =>
                              cases k with | zero => cases hlt | succ k' =>
                              simp only [List.replicate_succ, List.map_cons]
                              exact ListRel.cons ((mem_orderRange_iff minOrd sys.orderBound _).mpr
                                (hts w (List.mem_cons_self ..)).2.2)
                                (ihw k' (Nat.succ.inj hlt) (fun z hz => hts z (List.mem_cons_of_mem w hz)))
                        refine hgen (sys.sym.rank c0) tsK hlenK (fun w hw => ?_)
                        have hgw : w.Ground := by
                          have hg0 := hsigXk.2.2; rw [hxkTerm] at hg0; unfold Term.Ground at hg0
                          rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg0; exact hg0 w hw
                        refine And.intro (hsubK w hw) (And.intro hgw ?_)
                        cases w with
                        | var _ => unfold Term.Ground at hgw; simp at hgw
                        | app d _ => exact And.intro (hminSym d) (sys.sym_order_le d)
                      let base := freshVarBase rl
                      let ys := (listWithIdx 0 os).map (fun pr => OVar.mk pr.2 (base + pr.1))
                      let rl' : LocFreeRule (locFreeOrdSym (P := P) sys.sym) :=
                        { lhs := .deep (.inr (a, rl.src)) (leftArgs.map (mapSymTerm Sum.inl))
                            (.inl c0) (ys.map Term.var) (rightArgs.map (mapSymTerm Sum.inl))
                          dst := rl.dst.map (fun q => .app (.inr (c0, q)) (ys.map Term.var)) }
                      have hrl'Mem : Membership.mem (locFreeSys sys minOrd hflat).rules rl' := by
                        refine List.mem_flatMap.mpr (Exists.intro (Subtype.mk rl hrl)
                          (And.intro (List.mem_attach _ _) ?_))
                        dsimp only [locFreeRulesForRule]; rw [hl, hr]; dsimp only; rw [hsp]
                        refine List.mem_flatMap.mpr (Exists.intro c0 (And.intro
                          (List.mem_filter.mpr (And.intro (FinAlpha.mem_univ c0)
                            (beq_iff_eq.mpr hordC))) ?_))
                        exact List.mem_map.mpr (Exists.intro os (And.intro hosMem rfl))
                      have hysP := fresh_ys_nodup_and_bounds base os
                      have hlenYTs : ys.length = tsK.length := hysP.1.trans (list_map_length _ tsK)
                      let ySubst : Subst (LocFreeSym Sigma P) OVar := fun x =>
                        match (ys.zip (tsK.map (mapSymTerm Sum.inl))).find? (fun pr => pr.1 == x) with
                        | some pr => pr.2
                        | none => sigma' x
                      have hyZipAt : forall (i : Nat) (hyi : i < ys.length) (hti : i < tsK.length),
                          ySubst (ys[i]'hyi) = mapSymTerm Sum.inl (tsK[i]'hti) := by
                        intro i hyi hti
                        have hlenZ : ys.length =
                            (tsK.map (mapSymTerm (Sigma' := LocFreeSym Sigma P) (V := OVar) Sum.inl)).length := by
                          rw [list_map_length (f := mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)]
                          exact hlenYTs
                        have hfind : forall (xs : List OVar) (zs : List (Term (LocFreeSym Sigma P) OVar))
                            (x : OVar), xs.Nodup -> xs.length = zs.length ->
                            forall j (hxj : j < xs.length) (hzj : j < zs.length), xs[j]'hxj = x ->
                              (xs.zip zs).find? (fun pr => pr.1 == x) = some (x, zs[j]'hzj) := by
                          intro xs; induction xs with
                          | nil => intro _ _ _ _ j hxj; exact False.elim (Nat.not_lt_zero _ hxj)
                          | cons x1 xs1 ihx =>
                              intro zs x hnd hlen j hxj hzj hxeq
                              cases zs with | nil => cases hlen | cons z1 zs1 =>
                              have hndc := List.nodup_cons.mp hnd
                              cases j with
                              | zero => subst hxeq; dsimp only [List.zip_cons_cons, List.find?]; simp
                              | succ j' =>
                                  have hne : (x1 == x) = false := beq_false_of_ne (fun h => by
                                    subst h; rw [<- hxeq] at hndc
                                    exact hndc.1 (List.getElem_mem (Nat.lt_of_succ_lt_succ hxj)))
                                  simp only [List.zip_cons_cons, List.find?, hne]
                                  exact ihx zs1 x hndc.2 (Nat.succ.inj hlen) j'
                                    (Nat.lt_of_succ_lt_succ hxj) (Nat.lt_of_succ_lt_succ hzj) hxeq
                        have hm := hfind ys
                          (tsK.map (mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)) (ys[i]'hyi)
                          hysP.2.1 hlenZ i hyi
                          (by rw [list_map_length]; exact hti) rfl
                        dsimp only [ySubst]; rw [hm]; dsimp only; rw [List.getElem_map]
                      have hyMap : (ys.map Term.var).map (Term.subst ySubst) =
                          tsK.map (mapSymTerm Sum.inl) := by
                        rw [List.map_map]
                        refine List.ext_getElem (by
                            rw [list_map_length (f := Function.comp (Term.subst ySubst) Term.var),
                              list_map_length (f := mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)]
                            exact hlenYTs)
                          (fun i h1 h2 => by
                            rw [list_map_length (f := Function.comp (Term.subst ySubst) Term.var)] at h1
                            rw [list_map_length (f := mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)] at h2
                            rw [List.getElem_map (f := Function.comp (Term.subst ySubst) Term.var),
                              List.getElem_map (f := mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl)]
                            dsimp only [Function.comp]; rw [Term.subst_var]
                            change ySubst (ys[i]'h1) = mapSymTerm Sum.inl (tsK[i]'h2)
                            exact hyZipAt i h1 h2)
                      have hyNotLR : forall x,
                          Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x ->
                          ySubst x = sigma' x := by
                        intro x hxMem
                        have hxLt : x.name < base := var_name_lt_freshVarBase rl x (Or.inl (by
                          rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                          simp only [List.flatMap_append, List.mem_append]
                          cases List.mem_append.mp (by rw [List.flatMap_append] at hxMem; exact hxMem) with
                          | inl h => exact Or.inl (Or.inl h) | inr h => exact Or.inr h))
                        have hnone :
                            (ys.zip (tsK.map (mapSymTerm (Sigma' := LocFreeSym Sigma P) Sum.inl))).find?
                              (fun pr => pr.1 == x) = none := by
                          refine List.find?_eq_none.mpr (fun pr hpr => ?_)
                          have hge := (hysP.2.2 pr.1 (List.of_mem_zip hpr).1).1
                          simp only [beq_iff_eq]; intro heq; rw [heq] at hge; exact Nat.not_lt_of_le hge hxLt
                        dsimp only [ySubst]; rw [hnone]
                      have hgs' : GroundSubstOn (locFreeOrdSym (P := P) sys.sym)
                          rl'.lhs.toTerm.hasVar ySubst := by
                        intro x hx; dsimp only [rl', RuleLHS.toTerm] at hx
                        rw [Term.hasVar, Term.varList_app] at hx
                        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                          List.append_nil, Term.varList_app, flatMap_varList_map_var,
                          mapSymTerm_flatMap_varList, List.mem_append] at hx
                        cases hx with
                        | inl h12 => cases h12 with
                          | inl hL =>
                              rw [hyNotLR x (by rw [List.flatMap_append]; exact List.mem_append_left _ hL)]
                              exact hsigWaOrdG x (by
                                rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                                simp only [List.flatMap_append, List.mem_append]; exact Or.inl (Or.inl hL))
                          | inr hY =>
                              match List.mem_iff_getElem.mp hY with
                              | Exists.intro i (Exists.intro hi hxEq) =>
                                  have hti : i < tsK.length := by rw [<- hlenYTs]; exact hi
                                  rw [<- hxEq, hyZipAt i hi hti]
                                  have hgi : (tsK[i]'hti).Ground := by
                                    have hg0 := hsigXk.2.2; rw [hxkTerm] at hg0; unfold Term.Ground at hg0
                                    rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg0
                                    exact hg0 _ (List.getElem_mem hti)
                                  have hox : (ys[i]'hi).order = termOrder sys.sym (tsK[i]'hti) := by
                                    have hxIn : (ys[i]'hi) =
                                        OVar.mk (os[i]'(by rw [<- hysP.1]; exact hi)) (base + i) := by
                                      dsimp only [ys]; rw [List.getElem_map]
                                      rw [listWithIdx_getElem os i (by rw [listWithIdx_length, <- hysP.1]; exact hi)
                                        (by rw [<- hysP.1]; exact hi)]
                                    rw [hxIn]; dsimp only [os]; rw [List.getElem_map]
                                  exact And.intro (mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) _
                                      (hsubK _ (List.getElem_mem hti)))
                                    (And.intro ((mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl) _).trans
                                      hox.symm)
                                      (mapSymTerm_ground Sum.inl hgi))
                        | inr hR =>
                            rw [hyNotLR x (by rw [List.flatMap_append]; exact List.mem_append_right _ hR)]
                            exact hsigWaOrdG x (by
                              rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                              simp only [List.flatMap_append, List.mem_append]; exact Or.inr hR)
                      have hterm' : (encLocFreeTree sys.sym c).term = rl'.lhs.toTerm.subst ySubst := by
                        dsimp only [encLocFreeTree, rl', RuleLHS.toTerm]
                        rw [hterm, hl, hsplit, RuleLHS.toTerm, Term.subst_app, encLocFreeRaw_app, hsrc, Term.subst_app]
                        simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app,
                          Term.subst_var, hxkTerm, mapSymTerm_app]
                        rw [hyMap]
                        have hsubLR : forall (xs : List (Term Sigma OVar)),
                            (forall v, Membership.mem xs v -> forall x, v.hasVar x ->
                              Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x) ->
                            (xs.map (Term.subst sigma)).map (mapSymTerm Sum.inl) =
                              (xs.map (mapSymTerm Sum.inl)).map (Term.subst ySubst) := fun xs hxs => by
                          rw [List.map_map, List.map_map]
                          refine List.map_congr_left (fun v hv => by
                            dsimp only [Function.comp]; rw [<- mapSymTerm_subst Sum.inl sigma v]
                            refine Term.subst_congr (fun x hx =>
                              (hyNotLR x (hxs v hv x ((mapSymTerm_hasVar Sum.inl v x).mp hx))).symm))
                        rw [hsubLR leftArgs (fun v hv x hx => by
                              rw [List.flatMap_append]; exact List.mem_append_left _
                                (List.mem_flatMap.mpr (Exists.intro v (And.intro hv hx)))),
                            hsubLR rightArgs (fun v hv x hx => by
                              rw [List.flatMap_append]; exact List.mem_append_right _
                                (List.mem_flatMap.mpr (Exists.intro v (And.intro hv hx))))]
                      have hrelU : ListRel (fun r v => v.term = r.subst ySubst)
                          rl'.dst (U.map (encLocFreeTree sys.sym)) := by
                        rw [hU]; dsimp only [rl']; clear hU
                        induction rl.dst with
                        | nil => exact ListRel.nil
                        | cons q qs ih =>
                            simp only [List.map_cons]; refine ListRel.cons ?_ ih
                            dsimp only [encLocFreeTree]
                            rw [huTerm, hr, Term.subst_var, hxkTerm, encLocFreeRaw_app, Term.subst_app, hyMap]
                      exact Exists.intro rl' (And.intro hrl'Mem (Exists.intro ySubst
                        (And.intro hgs' (And.intro hterm'
                          (Exists.intro (U.map (encLocFreeTree sys.sym)) (And.intro rfl hrelU))))))

/-- Backward one-step simulation from `locFreeSys` to `sys`. -/
private theorem locFree_step_bwd {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat) (hflat : IsFlat sys)
    {c : AOTPSConfig sys.sym P} {U' : List (GTree (locFreeSys sys minOrd hflat).sym)}
    (hstep : LocFreeStep (locFreeSys sys minOrd hflat) (encLocFreeTree sys.sym c) U') :
    Exists (fun U : List (AOTPSConfig sys.sym P) =>
      StepCfg sys c U /\ U' = U.map (encLocFreeTree sys.sym)) := by
  cases hstep with | intro rl' hstep1 =>
  cases hstep1 with | intro hrl' hstep2 =>
  cases hstep2 with | intro sigma' hstep3 =>
  cases hstep3 with | intro hgs' hstep4 =>
  cases hstep4 with | intro hterm' hstep5 =>
  cases hstep5 with | intro us hstep6 =>
  cases hstep6 with | intro hus hrel =>
  rw [hus] at hrel; clear hus us
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hmem) =>
      let rl := pr.1; have hrl := pr.2; have hwf := sys.rules_wf rl hrl
      cases hcTerm : c.2.term with
      | var _ => have hg := c.2.ground; rw [hcTerm] at hg; unfold Term.Ground at hg; simp at hg
      | app a0 ts0 =>
          have hwa0 := c.2.wellArity; rw [hcTerm] at hwa0
          cases hwa0 with | app hlen0 hsub0 =>
          have hsubG0 : forall w, Membership.mem ts0 w -> w.WellArity sys.sym.rank /\ w.Ground := by
            intro w hw; have hg0 := c.2.ground; rw [hcTerm] at hg0
            unfold Term.Ground at hg0; rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg0
            exact And.intro (hsub0 w hw) (hg0 w hw)
          have buildAppU : forall (c0 : Sigma) (rs : List (Term Sigma OVar))
              (pats : List (Term Sigma OVar)) (htps : rl.lhs.toTerm = .app a0 pats)
              (hsrc : rl.src = c.1) (hr : rl.rhs = .app c0 rs)
              (hgsLhs : GroundSubstOn (locFreeOrdSym (P := P) sys.sym)
                (fun x => Membership.mem (pats.flatMap Term.varList) x) sigma')
              (hteq : ts0.map (mapSymTerm Sum.inl) =
                (pats.map (mapSymTerm Sum.inl)).map (Term.subst sigma'))
              (hdstEq : rl'.dst = rl.dst.map (fun q =>
                .app (.inr (c0, q)) (rs.map (mapSymTerm Sum.inl)))),
              Exists (fun U : List (AOTPSConfig sys.sym P) =>
                StepCfg sys c U /\ U' = U.map (encLocFreeTree sys.sym)) := by
            intro c0 rs pats htps hsrc hr hgsLhs hteq hdstEq
            have hun := unlift_subst_list_from_inl (sym := sys.sym) (sym' := locFreeOrdSym (P := P) sys.sym)
              (fun _ => rfl) (fun _ => rfl) pats ts0 hgsLhs hteq
            let sigma := fun x => unliftInlTerm (sigma' x)
            have hgs : GroundSubstOn sys.sym rl.lhs.toTerm.hasVar sigma := by
              intro x hx; rw [htps, Term.hasVar, Term.varList_app] at hx; exact hun.1 x hx
            have hterm : c.2.term = rl.lhs.toTerm.subst sigma := by
              rw [hcTerm, htps, Term.subst_app, hun.2.1]
            have hsigEq : forall x, rl.lhs.toTerm.hasVar x -> sigma' x = mapSymTerm Sum.inl (sigma x) := by
              intro x hx; rw [htps, Term.hasVar, Term.varList_app] at hx; exact hun.2.2 x hx
            have huWa : (rl.rhs.subst sigma).WellArity sys.sym.rank :=
              Term.subst_wellArity hwf.2.1 (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).1)
            have huG : (rl.rhs.subst sigma).Ground :=
              Term.ground_subst (fun x hx => (hgs x (hwf.2.2.2.1 x hx)).2.2)
            let u : GTree sys.sym := { term := rl.rhs.subst sigma, wellArity := huWa, ground := huG }
            have hU'Eq : U' = (rl.dst.map (fun q => (q, u))).map (encLocFreeTree sys.sym) := by
              have hrel' := listRel_locFree_dst rl.dst c0 rs sigma sigma' u
                (by rw [<- hr]) (fun x hx => hsigEq x (hwf.2.2.2.1 x (by rw [hr]; exact hx)))
              rw [hdstEq] at hrel
              clear hrl' hrl hwf hterm' hgs' hmem hcTerm hlen0 hsub0 hsubG0
                hsrc hterm hgs hgsLhs hteq hun hsigEq
              have hgenEq : forall (ds : List P) (V : List (GTree (locFreeSys sys minOrd hflat).sym)),
                  ListRel (fun r v => v.term = r.subst sigma')
                    (ds.map (fun q => Term.app (Sum.inr (c0, q)) (rs.map (mapSymTerm Sum.inl)))) V ->
                  ListRel (fun (r : Term (LocFreeSym Sigma P) OVar)
                      (v : GTree (locFreeOrdSym (P := P) sys.sym)) => v.term = r.subst sigma')
                    (ds.map (fun q => Term.app (Sum.inr (c0, q) : LocFreeSym Sigma P)
                      (rs.map (mapSymTerm Sum.inl))))
                    ((ds.map (fun q => (q, u))).map (encLocFreeTree sys.sym)) ->
                  V = (ds.map (fun q => (q, u))).map (encLocFreeTree sys.sym) := by
                intro ds; induction ds with
                | nil => intro V h1 _; cases h1; rfl
                | cons q qs ih =>
                    intro V h1 h2; cases V with | nil => cases h1 | cons v0 Vs =>
                    cases h1 with | cons hv1 hs1 => cases h2 with | cons hv2 hs2 =>
                    simp only [List.map_cons]
                    exact congr (congrArg List.cons (GTree.ext (hv1.trans hv2.symm)))
                      (ih Vs hs1 hs2)
              exact hgenEq rl.dst U' hrel hrel'
            exact Exists.intro (rl.dst.map (fun q => (q, u)))
              (And.intro (Exists.intro rl (And.intro hrl (And.intro hsrc
                (Exists.intro sigma (And.intro hgs (And.intro hterm
                  (Exists.intro u (And.intro rfl rfl)))))))) hU'Eq)
          dsimp only [locFreeRulesForRule] at hmem; split at hmem
          . next a args c0 rs hl hr =>
              have hrl'Eq := List.mem_singleton.mp hmem; rw [hrl'Eq] at hterm' hgs'
              dsimp only [encLocFreeTree] at hterm'
              rw [hcTerm, encLocFreeRaw_app, RuleLHS.toTerm, Term.subst_app] at hterm'
              simp only [Term.app.injEq, Sum.inr.injEq, Prod.mk.injEq] at hterm'
              have haEq : a0 = a := hterm'.1.1; subst haEq
              exact buildAppU c0 rs args (by rw [hl]; rfl) hterm'.1.2.symm hr
                (fun x hx => hgs' x (by
                  simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, mapSymTerm_flatMap_varList]
                  exact hx))
                hterm'.2 (congrArg LocFreeRule.dst hrl'Eq)
          . next a leftArgs lookRoot lookArgs rightArgs c0 rs hl hr =>
              have hrl'Eq := List.mem_singleton.mp hmem; rw [hrl'Eq] at hterm' hgs'
              dsimp only [encLocFreeTree] at hterm'
              rw [hcTerm, encLocFreeRaw_app, RuleLHS.toTerm, Term.subst_app] at hterm'
              simp only [Term.app.injEq, Sum.inr.injEq, Prod.mk.injEq] at hterm'
              have haEq : a0 = a := hterm'.1.1; subst haEq
              have hteq : ts0.map (mapSymTerm Sum.inl) =
                  ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                    (mapSymTerm Sum.inl)).map (Term.subst sigma') := by
                have h1 := hterm'.2
                simp only [List.map_append, List.map_cons, List.map_nil, mapSymTerm_app] at h1 |-; exact h1
              have hgsLhs : GroundSubstOn (locFreeOrdSym (P := P) sys.sym)
                  (fun x => Membership.mem
                    ((leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).flatMap Term.varList) x) sigma' := by
                intro x hx; apply hgs' x; rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  Term.varList_app, mapSymTerm_flatMap_varList] at hx |-
                exact hx
              exact buildAppU c0 rs (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs)
                (by rw [hl]; rfl) hterm'.1.2.symm hr hgsLhs hteq (congrArg LocFreeRule.dst hrl'Eq)
          . next a args xk hl hr =>
              split at hmem
              . cases hmem
              . next leftArgs rightArgs hsp =>
                  match List.mem_flatMap.mp hmem with
                  | Exists.intro c0 (And.intro hc0 hm) => match List.mem_map.mp hm with
                    | Exists.intro os (And.intro _ hrl'Eq) =>
                        rw [List.mem_filter] at hc0
                        have hordC0 : sys.sym.ord c0 = xk.order := beq_iff_eq.mp hc0.2
                        have hsplit := splitAtVar_sound xk args leftArgs rightArgs hsp
                        rw [<- hrl'Eq] at hterm' hgs' hrel; dsimp only [encLocFreeTree] at hterm'
                        rw [hcTerm, encLocFreeRaw_app, RuleLHS.toTerm, Term.subst_app] at hterm'
                        simp only [Term.app.injEq, Sum.inr.injEq, Prod.mk.injEq] at hterm'
                        have haEq : a0 = a := hterm'.1.1; have hsrc : rl.src = c.1 := hterm'.1.2.symm
                        subst haEq
                        let ys := (listWithIdx 0 os).map (fun pr => OVar.mk pr.2 (freshVarBase rl + pr.1))
                        have htsEq : ts0.map (mapSymTerm Sum.inl) =
                            (leftArgs.map (mapSymTerm Sum.inl)).map (Term.subst sigma') ++
                            [.app (.inl c0) ((ys.map Term.var).map (Term.subst sigma'))] ++
                            (rightArgs.map (mapSymTerm Sum.inl)).map (Term.subst sigma') := by
                          have h1 := hterm'.2
                          simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_app] at h1
                          exact h1
                        have hlenL : ((leftArgs.map (mapSymTerm Sum.inl)).map
                            (Term.subst sigma')).length = leftArgs.length := by
                          rw [list_map_length, list_map_length]
                        have hlenR : ((rightArgs.map (mapSymTerm Sum.inl)).map
                            (Term.subst sigma')).length = rightArgs.length := by
                          rw [list_map_length, list_map_length]
                        have htsLen0 : ts0.length = leftArgs.length + 1 + rightArgs.length := by
                          have h0 := congrArg List.length htsEq
                          rw [list_map_length, List.length_append, List.length_append,
                            hlenL, List.length_singleton, hlenR] at h0; exact h0
                        let tsL := ts0.take leftArgs.length
                        let mid := ts0[leftArgs.length]'(by
                          rw [htsLen0]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
                        let tsR := ts0.drop (leftArgs.length + 1)
                        have hts0Split : ts0 = tsL ++ [mid] ++ tsR := by
                          have h1 : ts0 = ts0.take leftArgs.length ++ ts0.drop leftArgs.length :=
                            (List.take_append_drop leftArgs.length ts0).symm
                          have hdrop : ts0.drop leftArgs.length = mid :: ts0.drop (leftArgs.length + 1) :=
                            List.drop_eq_getElem_cons (by
                              rw [htsLen0]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
                          rw [h1, hdrop]; simp [tsL, tsR, mid]
                        have hlenTsL : tsL.length = leftArgs.length := List.length_take_of_le (by
                          rw [htsLen0]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
                        have hslice : (tsL.map (mapSymTerm Sum.inl) =
                              (leftArgs.map (mapSymTerm Sum.inl)).map (Term.subst sigma')) /\
                            (mapSymTerm Sum.inl mid =
                              .app (.inl c0) ((ys.map Term.var).map (Term.subst sigma'))) /\
                            (tsR.map (mapSymTerm Sum.inl) =
                              (rightArgs.map (mapSymTerm Sum.inl)).map (Term.subst sigma')) := by
                          have h1 := htsEq
                          rw [hts0Split, List.map_append, List.map_append, List.map_cons, List.map_nil] at h1
                          have htk := congrArg (List.take leftArgs.length) h1
                          rw [List.append_assoc, List.take_left' (by rw [list_map_length]; exact hlenTsL),
                            List.append_assoc, List.take_left' hlenL] at htk
                          have hdrop := congrArg (List.drop leftArgs.length) h1
                          rw [List.append_assoc, List.drop_left' (by rw [list_map_length]; exact hlenTsL),
                            List.append_assoc, List.drop_left' hlenL] at hdrop
                          simp only [List.singleton_append, List.cons.injEq] at hdrop
                          have hdr := congrArg (List.drop (leftArgs.length + 1)) h1
                          rw [List.drop_left' (by
                              rw [List.length_append, list_map_length, hlenTsL, List.length_singleton]),
                            List.drop_left' (by
                              rw [List.length_append, hlenL, List.length_singleton])] at hdr
                          exact And.intro htk (And.intro hdrop.1 hdr)
                        have hunL := unlift_subst_list_from_inl (sym := sys.sym)
                          (sym' := locFreeOrdSym (P := P) sys.sym) (fun _ => rfl) (fun _ => rfl)
                          leftArgs tsL (fun x hx => hgs' x (by
                            simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app,
                              List.flatMap_append, List.mem_append, mapSymTerm_flatMap_varList]
                            exact Or.inl (Or.inl hx))) hslice.1
                        have hunR := unlift_subst_list_from_inl (sym := sys.sym)
                          (sym' := locFreeOrdSym (P := P) sys.sym) (fun _ => rfl) (fun _ => rfl)
                          rightArgs tsR (fun x hx => hgs' x (by
                            simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app,
                              List.flatMap_append, List.mem_append, mapSymTerm_flatMap_varList]
                            exact Or.inr hx)) hslice.2.2
                        have hxkNotLR : Not (Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) xk) := by
                          intro hmLR; have hlin0 := hwf.2.2.1; rw [hl, hsplit, RuleLHS.toTerm] at hlin0
                          unfold IsLinearTerm at hlin0; rw [Term.varList_app] at hlin0
                          simp only [List.flatMap_append, List.flatMap_cons,
                            List.flatMap_nil, List.append_nil, Term.varList_var] at hlin0
                          have hsp1 := nodup_append_left_right hlin0
                          have hdisj1 := List.nodup_append.mp hlin0; have hdisj2 := List.nodup_append.mp hsp1.1
                          rw [List.flatMap_append, List.mem_append] at hmLR
                          cases hmLR with
                          | inl hL => exact hdisj2.2.2 xk hL xk (List.mem_cons_self ..) rfl
                          | inr hR => exact hdisj1.2.2 xk (List.mem_append_right _ (List.mem_cons_self ..)) xk hR rfl
                        let sigma : Subst Sigma OVar := fun x =>
                          if x == xk then mid else unliftInlTerm (sigma' x)
                        have hsigXk : sigma xk = mid := by simp [sigma]
                        have hsigLR : forall x,
                            Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x ->
                            sigma x = unliftInlTerm (sigma' x) := by
                          intro x hx
                          have hne : (x == xk) = false := beq_false_of_ne (fun h => by subst h; exact hxkNotLR hx)
                          simp only [sigma, hne, Bool.false_eq_true, ite_false]
                        have hgs : GroundSubstOn sys.sym rl.lhs.toTerm.hasVar sigma := by
                          intro x hx; rw [hl, hsplit, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                            Term.varList_var, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                          cases hx with
                          | inl h12 => cases h12 with
                            | inl hL =>
                                rw [hsigLR x (by rw [List.flatMap_append]; exact List.mem_append_left _ hL)]
                                exact hunL.1 x hL
                            | inr hEq =>
                                subst hEq; rw [hsigXk]; have hmP := hsubG0 mid (by rw [hts0Split]; simp)
                                refine And.intro hmP.1 (And.intro ?_ hmP.2)
                                cases hmTerm : mid with
                                | var _ => rw [hmTerm, mapSymTerm_var] at hslice; cases hslice.2.1
                                | app cMid _ =>
                                    rw [hmTerm, mapSymTerm_app, Term.app.injEq] at hslice
                                    have hcEq : cMid = c0 := Sum.inl.inj hslice.2.1.1; subst hcEq; exact hordC0
                          | inr hR =>
                              rw [hsigLR x (by rw [List.flatMap_append]; exact List.mem_append_right _ hR)]
                              exact hunR.1 x hR
                        have hterm : c.2.term = rl.lhs.toTerm.subst sigma := by
                          rw [hcTerm, hts0Split, hl, hsplit, RuleLHS.toTerm, Term.subst_app]
                          simp only [List.map_append, List.map_cons, List.map_nil, Term.subst_var]; rw [hsigXk]
                          have hL : tsL = leftArgs.map (Term.subst sigma) := by
                            rw [hunL.2.1]; refine List.map_congr_left (fun u hu => Term.subst_congr (fun x hx =>
                              (hsigLR x (by
                                rw [List.flatMap_append]; exact List.mem_append_left _
                                  (List.mem_flatMap.mpr (Exists.intro u (And.intro hu hx))))).symm))
                          have hR : tsR = rightArgs.map (Term.subst sigma) := by
                            rw [hunR.2.1]; refine List.map_congr_left (fun u hu => Term.subst_congr (fun x hx =>
                              (hsigLR x (by
                                rw [List.flatMap_append]; exact List.mem_append_right _
                                  (List.mem_flatMap.mpr (Exists.intro u (And.intro hu hx))))).symm))
                          rw [hL, hR]
                        have hmP := hsubG0 mid (by rw [hts0Split]; simp)
                        let u : GTree sys.sym := { term := mid, wellArity := hmP.1, ground := hmP.2 }
                        have hU'Eq : U' = (rl.dst.map (fun q => (q, u))).map (encLocFreeTree sys.sym) := by
                          dsimp only at hrel
                          clear hrl' hrl hwf hterm' hgs' hmem hcTerm hlen0 hsub0 hsubG0 hsrc hterm hgs
                          have hgenEq : forall (ds : List P)
                              (V : List (GTree (locFreeSys sys minOrd hflat).sym)),
                              ListRel (fun (r : Term (LocFreeSym Sigma P) OVar)
                                  (v : GTree (locFreeSys sys minOrd hflat).sym) => v.term = r.subst sigma')
                                (ds.map (fun q => Term.app (Sum.inr (c0, q) : LocFreeSym Sigma P)
                                  (ys.map Term.var))) V ->
                              V = (ds.map (fun q => (q, u))).map (encLocFreeTree sys.sym) := by
                            intro ds; induction ds with
                            | nil => intro V h1; cases h1; rfl
                            | cons q qs ih =>
                                intro V h1; cases V with | nil => cases h1 | cons v0 Vs =>
                                cases h1 with | cons h1v hrest =>
                                simp only [List.map_cons]
                                refine congr (congrArg List.cons ?_) (ih Vs hrest)
                                apply GTree.ext; rw [h1v]; dsimp only [encLocFreeTree, u]
                                cases hmTerm : mid with
                                | var _ => rw [hmTerm, mapSymTerm_var] at hslice; cases hslice.2.1
                                | app cMid tsMid =>
                                    rw [hmTerm, mapSymTerm_app, Term.app.injEq] at hslice
                                    have hcEq : cMid = c0 := Sum.inl.inj hslice.2.1.1; subst hcEq
                                    rw [encLocFreeRaw_app, Term.subst_app, <- hslice.2.1.2]
                          exact hgenEq rl.dst U' hrel
                        exact Exists.intro (rl.dst.map (fun q => (q, u)))
                          (And.intro (Exists.intro rl (And.intro hrl (And.intro hsrc
                            (Exists.intro sigma (And.intro hgs (And.intro hterm
                              (Exists.intro u (And.intro
                                (by dsimp only [u]; rw [hr, Term.subst_var, hsigXk]) rfl))))))))
                            hU'Eq)
          . cases hmem

/-- Forward `LocFreeIndPreStar` simulation from `sys` to `locFreeSys`. -/
private theorem locFree_indPreStar_fwd {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat) (hflat : IsFlat sys) (hndv : NoDeepVarRhs sys)
    (hminSym : forall a : Sigma, minOrd <= sys.sym.ord a)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {c : AOTPSConfig sys.sym P},
      IndPreStar sys target c ->
      LocFreeIndPreStar (locFreeSys sys minOrd hflat)
        (fun g => Exists (fun d => g = encLocFreeTree sys.sym d /\ target d))
        (encLocFreeTree sys.sym c) := by
  intro c hc; induction hc with
  | @base c0 ht0 => exact LocFreeIndPreStar.base (Exists.intro c0 (And.intro rfl ht0))
  | @step c0 U0 hstep _ ih =>
      refine LocFreeIndPreStar.step (locFree_step_fwd sys minOrd hflat hndv hminSym hstep) (fun g hg => ?_)
      match List.mem_map.mp hg with
      | Exists.intro d (And.intro hd hdeq) => subst hdeq; exact ih d hd

/-- Backward `LocFreeIndPreStar` simulation from `locFreeSys` back to `sys`. -/
private theorem locFree_indPreStar_bwd {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat) (hflat : IsFlat sys)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {g : GTree (locFreeSys sys minOrd hflat).sym},
      LocFreeIndPreStar (locFreeSys sys minOrd hflat)
        (fun x => Exists (fun d => x = encLocFreeTree sys.sym d /\ target d)) g ->
      forall c : AOTPSConfig sys.sym P,
        g = encLocFreeTree sys.sym c -> IndPreStar sys target c := by
  intro g hg; induction hg with
  | @base g0 hg0 =>
      intro c hcEq; match hg0 with
      | Exists.intro d (And.intro hd htd) =>
          have heq := encLocFreeTree_inj sys.sym (hd.symm.trans hcEq)
          subst heq; exact IndPreStar.base htd
  | @step g0 U' hstep _ ih =>
      intro c hcEq; subst hcEq
      match locFree_step_bwd sys minOrd hflat hstep with
      | Exists.intro U (And.intro hstep0 hUeq) =>
          refine IndPreStar.step hstep0 (fun d hd => ?_)
          exact ih (encLocFreeTree sys.sym d) (by rw [hUeq]; exact List.mem_map_of_mem hd) d rfl

/-- Exact `PreStar` reachability equivalence between `sys` and `locFreeSys`. -/
theorem locFreeSys_preStar_iff {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat) (hflat : IsFlat sys) (hndv : NoDeepVarRhs sys)
    (hminSym : forall a : Sigma, minOrd <= sys.sym.ord a)
    (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym) :
    LocFreePreStar (locFreeSys sys minOrd hflat)
      (fun g => Exists (fun d => g = encLocFreeTree sys.sym d /\ target d))
      (encLocFreeTree sys.sym (p, t)) <->
    PreStar sys target (p, t) :=
  Iff.intro
    (fun h => preStar_iff_indPreStar.mpr
      (locFree_indPreStar_bwd sys minOrd hflat target (locFreePreStar_iff_ind.mp h) (p, t) rfl))
    (fun h => locFreePreStar_iff_ind.mpr
      (locFree_indPreStar_fwd sys minOrd hflat hndv hminSym target (preStar_iff_indPreStar.mp h)))

/-- Combined Appendix E Step 2 theorem: every flat positive-order AOTPS `sys` compiles into a
    flat positive-order location-free AOTPS preserving `orderBound`, `IsNonDet`, and `PreStar`. -/
theorem step2_elimDeepVar_and_locFree {Sigma P : Type} [FinAlpha Sigma]
    (sys : AOTPS Sigma P) (hflat : IsFlat sys) (hn : 1 <= sys.orderBound)
    (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order) :
    let eSys := elimDeepVarSys sys 1 hvarPos
    let lf := locFreeSys eSys 1 (elimDeepVarSys_isFlat sys 1 hvarPos hflat)
    lf.orderBound = sys.orderBound /\
    LocFreeIsFlat lf /\
    (IsNonDet sys -> LocFreeIsNonDet lf) /\
    LocFreeOrderPositive lf /\
    (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      LocFreePreStar lf
        (fun g => Exists (fun d =>
          g = encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos d) /\ target d))
        (encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos (p, t))) <->
      PreStar sys target (p, t)) := by
  intro eSys lf
  have hflatE := elimDeepVarSys_isFlat sys 1 hvarPos hflat
  have hndvE := elimDeepVarSys_noDeepVarRhs sys 1 hvarPos
  have hposE := elimDeepVarSys_ord_min sys 1 hvarPos hpos
  have hvarPosE := elimDeepVarSys_var_min sys 1 hvarPos
  refine And.intro rfl (And.intro (locFreeSys_isFlat eSys 1 hflatE)
    (And.intro (fun hnd => locFreeSys_isNonDet eSys 1 hflatE (elimDeepVarSys_isNonDet sys 1 hvarPos hnd))
      (And.intro (locFreeSys_orderPositive eSys hflatE hn hposE hvarPosE) (fun target p t => ?_))))
  have h1 := locFreeSys_preStar_iff eSys 1 hflatE hndvE hposE
    (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys 1 hvarPos d /\ target d))
    (.inl p) (liftSymGTree Sum.inl (fun _ => rfl) t)
  have hpred : (fun g : GTree lf.sym => Exists (fun c' =>
      g = encLocFreeTree eSys.sym c' /\
      Exists (fun d => c' = encElimDeepVarCfg sys 1 hvarPos d /\ target d))) =
      (fun g : GTree lf.sym => Exists (fun d =>
        g = encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos d) /\ target d)) := by
    funext g; apply propext; constructor
    . intro h; match h with
      | Exists.intro c' (And.intro hc' (Exists.intro d (And.intro hd htd))) =>
          subst hd; exact Exists.intro d (And.intro hc' htd)
    . intro h; match h with
      | Exists.intro d (And.intro hd htd) =>
          exact Exists.intro (encElimDeepVarCfg sys 1 hvarPos d)
            (And.intro hd (Exists.intro d (And.intro rfl htd)))
  have h2 : LocFreePreStar lf
      (fun g => Exists (fun c' => g = encLocFreeTree eSys.sym c' /\
        Exists (fun d => c' = encElimDeepVarCfg sys 1 hvarPos d /\ target d)))
      (encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos (p, t))) <->
      PreStar eSys (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys 1 hvarPos d /\ target d))
        (encElimDeepVarCfg sys 1 hvarPos (p, t)) := h1
  rw [hpred] at h2
  exact h2.trans (elimDeepVarSys_preStar_iff sys 1 hvarPos target p t)

end PNP.ClementePSW15
