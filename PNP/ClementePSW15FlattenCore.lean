/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15NonNAltTheorem

/-!
# AOTPS Flattening Core: Subterm Pattern Alphabet and Flat System Construction (Clemente et al. 2015, Thm 16)

Self-contained zero-Mathlib core for the flattening transformation of the expressiveness reduction
from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix C / Appendix E Step 1 (`Theorem 16`).

## Contents

1. **Proper Subterms & Pattern-Annotated Alphabet (`FlatSym`):**
   - Duplicate-free subterm pool `properLhsSubterms`, pattern-annotated symbol `FlatSym` with
     `FinAlpha` instance and explicit exponential cardinality bound `flatSym_card_bound`.
2. **Compositional Tree & RHS Encoding (`encFlatTree`, `mpTerm`, `encFlatRhs`):**
   - Compositional tree flattening `encFlatTree` with injectivity and order preservation,
     and bottom-up matching-pattern map `mpTerm` / `encFlatRhs`.
3. **Flat System Construction (`flatSys`, `flatSys_isFlat`, `flatSys_isNonDet`, `flatSys_rules_bound`):**
   - Construction of the flattened AOTPS `flatSys` preserving well-formedness, `orderBound`,
     `IsFlat`, `IsNonDet`, and the explicit exponential rule-count upper bound.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Proper Subterms, `FlatSym` Alphabet, and Flattening (`Theorem 16`) -/

/-- Check pairwise predicate `p` across two lists of equal length. -/
def listAll2 {alpha beta : Type} (p : alpha -> beta -> Bool) : List alpha -> List beta -> Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

/-- Exact characterization of `listAll2 p as bs = true`. -/
theorem listAll2_eq_true_iff {alpha beta : Type} (p : alpha -> beta -> Bool) :
    forall (as : List alpha) (bs : List beta),
      listAll2 p as bs = true <->
      as.length = bs.length /\
      forall i (ha : i < as.length) (hb : i < bs.length), p (as[i]'ha) (bs[i]'hb) = true
  | [], [] => Iff.intro (fun _ => And.intro rfl (fun _ ha _ => False.elim (Nat.not_lt_zero _ ha)))
      (fun _ => rfl)
  | [], _ :: _ => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | _ :: _, [] => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | a :: as, b :: bs => by
      simp only [listAll2, Bool.and_eq_true, List.length_cons]
      have ih := listAll2_eq_true_iff p as bs
      constructor
      . intro h
        have hrest := ih.mp h.2
        refine And.intro (congrArg Nat.succ hrest.1) (fun i ha hb => ?_)
        cases i with
        | zero => exact h.1
        | succ i' => exact hrest.2 i' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
      . intro h
        refine And.intro (h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) (ih.mpr ?_)
        refine And.intro (Nat.succ.inj h.1) (fun i ha hb => ?_)
        exact h.2 (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)

/-- `listAll2` is congruence-invariant on matching element predicates. -/
theorem listAll2_congr {alpha beta : Type} (p q : alpha -> beta -> Bool) :
    forall (as : List alpha) (bs : List beta),
      (forall a b, Membership.mem as a -> Membership.mem bs b -> p a b = q a b) ->
      listAll2 p as bs = listAll2 q as bs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [listAll2]
      rw [h a b (List.mem_cons_self ..) (List.mem_cons_self ..)]
      rw [listAll2_congr p q as bs (fun a' b' ha hb =>
        h a' b' (List.mem_cons_of_mem a ha) (List.mem_cons_of_mem b hb))]

/-- List every element of `xs` paired with its `0`-based index (`(i, xs[i])`). -/
def listWithIdx {alpha : Type} (offset : Nat) : List alpha -> List (Prod Nat alpha)
  | [] => []
  | a :: as => (offset, a) :: listWithIdx (offset + 1) as

/-- Length preservation for `listWithIdx`. -/
theorem listWithIdx_length {alpha : Type} :
    forall (offset : Nat) (xs : List alpha), (listWithIdx offset xs).length = xs.length
  | _, [] => rfl
  | offset, _ :: xs => congrArg Nat.succ (listWithIdx_length (offset + 1) xs)

/-- Exact indexing law for `listWithIdx`. -/
theorem mem_listWithIdx_iff {alpha : Type} :
    forall (offset : Nat) (xs : List alpha) (k : Nat) (a : alpha),
      Membership.mem (listWithIdx offset xs) (k, a) <->
      Exists (fun i : Nat => Exists (fun hi : i < xs.length => k = offset + i /\ xs[i]'hi = a))
  | _, [], _, _ => by
      simp only [listWithIdx, List.not_mem_nil, false_iff]
      intro h; match h with | Exists.intro i (Exists.intro hi _) => exact Nat.not_lt_zero i hi
  | offset, x :: xs, k, a => by
      simp only [listWithIdx, List.mem_cons, Prod.mk.injEq]
      constructor
      . intro h; cases h with
        | inl heq =>
            exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ xs.length) (And.intro heq.1 heq.2.symm))
        | inr htl =>
            match (mem_listWithIdx_iff (offset + 1) xs k a).mp htl with
            | Exists.intro i (Exists.intro hi (And.intro hk ha)) =>
                exact Exists.intro (i + 1) (Exists.intro (Nat.succ_lt_succ hi)
                  (And.intro (by rw [hk, Nat.add_assoc, Nat.add_comm 1 i]) ha))
      . intro h; match h with
        | Exists.intro i (Exists.intro hi (And.intro hk ha)) =>
            cases i with
            | zero => exact Or.inl (And.intro hk ha.symm)
            | succ i' =>
                refine Or.inr ((mem_listWithIdx_iff (offset + 1) xs k a).mpr ?_)
                exact Exists.intro i' (Exists.intro (Nat.lt_of_succ_lt_succ hi)
                  (And.intro (by rw [hk, Nat.add_assoc, Nat.add_comm 1 i']) ha))

/-- Every element of `satAllSubsets xs` is a `SetSub` of `xs`. -/
theorem mem_satAllSubsets_sub {alpha : Type} :
    forall {xs ys : List alpha}, Membership.mem (satAllSubsets xs) ys -> SetSub ys xs
  | [], ys, h => by
      simp only [satAllSubsets, List.mem_singleton] at h; subst h; exact setSub_nil []
  | x :: xs, ys, h => by
      simp only [satAllSubsets, List.mem_append, List.mem_map] at h
      cases h with
      | inl hl =>
          exact setSub_trans (mem_satAllSubsets_sub hl) (fun a ha => List.mem_cons_of_mem x ha)
      | inr hr =>
          match hr with
          | Exists.intro zs (And.intro hzs heq) =>
              subst heq
              intro a ha
              cases List.mem_cons.mp ha with
              | inl haeq => subst haeq; exact List.mem_cons_self ..
              | inr hatl => exact List.mem_cons_of_mem x (mem_satAllSubsets_sub hzs a hatl)

/-- Mapping `List.cons x` preserves `List.Nodup`. -/
private theorem nodup_map_cons {alpha : Type} (x : alpha) :
    forall {xss : List (List alpha)}, xss.Nodup -> (xss.map (List.cons x)).Nodup
  | [], _ => List.nodup_nil
  | ys :: yss, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (nodup_map_cons x hc.2))
      match List.mem_map.mp hm with
      | Exists.intro zs (And.intro hzs heq) =>
          injection heq with _ htl; subst htl; exact hc.1 hzs

/-- `satAllSubsets xs` is duplicate-free whenever `xs` is duplicate-free. -/
theorem nodup_satAllSubsets {alpha : Type} :
    forall {xs : List alpha}, xs.Nodup -> (satAllSubsets xs).Nodup
  | [], _ => List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      have ih := nodup_satAllSubsets hc.2
      dsimp only [satAllSubsets]
      refine List.nodup_append.mpr (And.intro ih (And.intro (nodup_map_cons x ih) ?_))
      intro a ha b hb heq; subst heq
      match List.mem_map.mp hb with
      | Exists.intro zs (And.intro _ hzeq) =>
          have hx : Membership.mem a x := by rw [<- hzeq]; exact List.mem_cons_self ..
          exact hc.1 (mem_satAllSubsets_sub ha x hx)

/-- Cartesian product `listProd xss` is duplicate-free when every factor list is duplicate-free. -/
theorem nodup_listProd {alpha : Type} :
    forall {xss : List (List alpha)}, (forall xs, Membership.mem xss xs -> xs.Nodup) ->
      (listProd xss).Nodup
  | [], _ => List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)
  | xs :: xss, hnd => by
      have hxs := hnd xs (List.mem_cons_self ..)
      have ihtl := nodup_listProd (fun ys hy => hnd ys (List.mem_cons_of_mem xs hy))
      dsimp only [listProd]
      have hgen : forall ys : List alpha, ys.Nodup ->
          (ys.flatMap (fun y => (listProd xss).map (fun tl => y :: tl))).Nodup := by
        intro ys hy; induction ys with
        | nil => exact List.nodup_nil
        | cons y ys' ihy =>
            have hyc := List.nodup_cons.mp hy
            rw [List.flatMap_cons]
            refine List.nodup_append.mpr (And.intro (nodup_map_cons y ihtl) (And.intro (ihy hyc.2) ?_))
            . intro a ha b hb heq; subst heq
              match List.mem_map.mp ha, List.mem_flatMap.mp hb with
              | Exists.intro _ (And.intro _ haEq), Exists.intro y' (And.intro hy' hb2) =>
                  match List.mem_map.mp hb2 with
                  | Exists.intro _ (And.intro _ hbEq) =>
                      have h1 := haEq.trans hbEq.symm
                      injection h1 with hyEq _
                      subst hyEq; exact hyc.1 hy'
      exact hgen xs hxs

/-- Collect all proper subterms of a `RuleLHS` pattern (subterms of its direct root children). -/
def RuleLHS.properSubterms {Sigma : Type} : RuleLHS Sigma -> List (Term Sigma OVar)
  | .shallow _ args => args.flatMap termSubterms
  | .deep _ leftArgs lookRoot lookArgs rightArgs =>
      (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).flatMap termSubterms

/-- Duplicate-free finite pool `sub(R)` of all proper subterms of rule left-hand sides in `sys`. -/
def properLhsSubterms {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    List (Term Sigma OVar) :=
  listDedup (sys.rules.flatMap (fun rl => rl.lhs.properSubterms))

/-- `properLhsSubterms sys` is duplicate-free. -/
theorem nodup_properLhsSubterms {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    (properLhsSubterms sys).Nodup :=
  nodup_listDedup _

/-- Every direct-child subterm of `rl.lhs` lies in `properLhsSubterms sys`. -/
theorem mem_properLhsSubterms_of_child_subterm {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) {rl : AOTPSRule sys.sym P} (hrl : Membership.mem sys.rules rl)
    {u v : Term Sigma OVar}
    (hu : match rl.lhs with
      | .shallow _ args => Membership.mem args u
      | .deep _ leftArgs lookRoot lookArgs rightArgs =>
          Membership.mem (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs) u)
    (hsub : Subterm u v) :
    Membership.mem (properLhsSubterms sys) v := by
  unfold properLhsSubterms; rw [mem_listDedup_iff, List.mem_flatMap]
  refine Exists.intro rl (And.intro hrl ?_)
  cases hl : rl.lhs with
  | shallow a args =>
      rw [hl] at hu; dsimp only [RuleLHS.properSubterms]; rw [List.mem_flatMap]
      exact Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u v).mpr hsub))
  | deep a la b lka ra =>
      rw [hl] at hu; dsimp only [RuleLHS.properSubterms]; rw [List.mem_flatMap]
      exact Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u v).mpr hsub))

/-- Every member of `properLhsSubterms sys` is a proper subterm of some rule LHS in `sys`. -/
theorem properLhsSubterms_prop {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {v : Term Sigma OVar} (hv : Membership.mem (properLhsSubterms sys) v) :
    Exists (fun rl : AOTPSRule sys.sym P =>
      Membership.mem sys.rules rl /\ StrictSubterm rl.lhs.toTerm v) := by
  unfold properLhsSubterms at hv; rw [mem_listDedup_iff, List.mem_flatMap] at hv
  match hv with
  | Exists.intro rl (And.intro hrl hsub) =>
      refine Exists.intro rl (And.intro hrl ?_)
      cases hl : rl.lhs with
      | shallow a args =>
          rw [hl, RuleLHS.properSubterms, List.mem_flatMap] at hsub
          match hsub with
          | Exists.intro u (And.intro hu huv) =>
              rw [RuleLHS.toTerm]
              exact strictSubterm_app_iff.mpr
                (Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u v).mp huv)))
      | deep a la b lka ra =>
          rw [hl, RuleLHS.properSubterms, List.mem_flatMap] at hsub
          match hsub with
          | Exists.intro u (And.intro hu huv) =>
              rw [RuleLHS.toTerm]
              exact strictSubterm_app_iff.mpr
                (Exists.intro u (And.intro hu ((mem_termSubterms_iff_subterm u v).mp huv)))

/-- Every member of `properLhsSubterms sys` is well-arity, linear, and bounded by `sys.orderBound`. -/
theorem properLhsSubterms_wf {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {v : Term Sigma OVar} (hv : Membership.mem (properLhsSubterms sys) v) :
    v.WellArity sys.sym.rank /\ IsLinearTerm v /\ termOrder sys.sym v <= sys.orderBound := by
  match properLhsSubterms_prop sys hv with
  | Exists.intro rl (And.intro hrl hst) =>
      have hsub : Subterm rl.lhs.toTerm v := hst.toSubterm
      have hwf := sys.rules_wf rl hrl
      refine And.intro (wellArity_of_subterm hwf.1 hsub)
        (And.intro (isLinearTerm_of_subterm hwf.2.2.1 hsub) ?_)
      cases v with
      | var x => exact hwf.2.2.2.2.1 x (hasVar_of_subterm hsub (by simp [Term.hasVar]))
      | app c _ => exact sys.sym_order_le c

/-- Alphabet symbol `(a, X_1, ..., X_{rank a})` for the flattened AOTPS (`Theorem 16`),
    storing the subset of `properLhsSubterms sys` matching each child subtree. -/
structure FlatSym (Sigma P : Type) [DecidableEq Sigma] (sys : AOTPS Sigma P) : Type where
  -- Underlying symbol in `Sigma`.
  root : Sigma
  -- Child pattern-matching sets `(X_1, ..., X_{rank root})` drawn from `satAllSubsets (properLhsSubterms sys)`.
  childPats : List (List (Term Sigma OVar))
  -- Exact arity invariant matching `sys.sym.rank root`.
  childPats_len : childPats.length = sys.sym.rank root
  -- Every child pattern set belongs to the canonical powerset list `satAllSubsets (properLhsSubterms sys)`.
  childPats_mem : forall X : List (Term Sigma OVar),
    Membership.mem childPats X -> Membership.mem (satAllSubsets (properLhsSubterms sys)) X

/-- Extensionality for `FlatSym`. -/
theorem FlatSym.ext {Sigma P : Type} [DecidableEq Sigma] {sys : AOTPS Sigma P}
    {a b : FlatSym Sigma P sys} (h1 : a.root = b.root) (h2 : a.childPats = b.childPats) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

/- Decidable equality on `FlatSym Sigma P sys`. -/
instance instDecidableEqFlatSym {Sigma P : Type} [DecidableEq Sigma] {sys : AOTPS Sigma P} :
    DecidableEq (FlatSym Sigma P sys) :=
  fun a b =>
    match decEq a.root b.root with
    | isFalse h1 => isFalse (fun heq => h1 (congrArg FlatSym.root heq))
    | isTrue h1 =>
        match decEq a.childPats b.childPats with
        | isTrue h2 => isTrue (FlatSym.ext h1 h2)
        | isFalse h2 => isFalse (fun heq => h2 (congrArg FlatSym.childPats heq))

/-- Ordered ranked signature on `FlatSym Sigma P sys` inheriting `rank` and `ord` from `root`. -/
def flatOrdSym {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    OrdSym (FlatSym Sigma P sys) where
  rank := fun s => sys.sym.rank s.root
  ord := fun s => sys.sym.ord s.root

/-- Enumerate all `FlatSym Sigma P sys` symbols with underlying root `a : Sigma`. -/
def flatSymForRoot {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) (a : Sigma) :
    List (FlatSym Sigma P sys) :=
  let pool := satAllSubsets (properLhsSubterms sys)
  let cands := listProd (List.replicate (sys.sym.rank a) pool)
  cands.attach.map (fun (pr : { xs : List (List (Term Sigma OVar)) // Membership.mem cands xs }) =>
    have hrel : ListRel Membership.mem (List.replicate (sys.sym.rank a) pool) pr.1 :=
      (mem_listProd_iff _ _).mp pr.2
    { root := a
      childPats := pr.1
      childPats_len := (ListRel.length_eq hrel).symm.trans (List.length_replicate ..)
      childPats_mem := fun X hX => by
        match listRel_mem_right hrel hX with
        | Exists.intro ys (And.intro hys hmem) =>
            rw [(List.mem_replicate.mp hys).2] at hmem; exact hmem })

/-- Helper: `List.Nodup` for `xs.attach`. -/
private theorem nodup_attach {alpha : Type} {xs : List alpha} (hnd : xs.Nodup) : xs.attach.Nodup := by
  have hinj : forall a b : { x : alpha // Membership.mem xs x }, a.1 = b.1 -> a = b :=
    fun _ _ h => Subtype.ext h
  have hmap : (xs.attach.map Subtype.val).Nodup := by rw [List.map_attach_eq_pmap]; simp [hnd]
  have hgen : forall ys : List { x : alpha // Membership.mem xs x },
      (ys.map Subtype.val).Nodup -> ys.Nodup := by
    intro ys; induction ys with
    | nil => intro _; exact List.nodup_nil
    | cons y ys' ih =>
        intro hm; have hc := List.nodup_cons.mp hm
        refine List.nodup_cons.mpr (And.intro (fun hmem => ?_) (ih hc.2))
        exact hc.1 (List.mem_map.mpr (Exists.intro y (And.intro hmem rfl)))
  exact hgen xs.attach hmap

/-- Helper: `ListRel P (List.replicate k a) ys` iff `ys.length = k` and every member satisfies `P a y`. -/
private theorem listRel_replicate_iff {alpha beta : Type} (P : alpha -> beta -> Prop) (a : alpha) :
    forall (k : Nat) (ys : List beta),
      ListRel P (List.replicate k a) ys <-> (ys.length = k /\ forall y, Membership.mem ys y -> P a y)
  | 0, [] => Iff.intro (fun _ => And.intro rfl (fun _ h => by cases h)) (fun _ => ListRel.nil)
  | 0, _ :: _ => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | _ + 1, [] => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | k + 1, y :: ys => by
      simp only [List.replicate_succ, List.length_cons]
      have ih := listRel_replicate_iff P a k ys
      constructor
      . intro h; cases h with
        | cons h1 h2 =>
            have hrest := ih.mp h2
            refine And.intro (congrArg Nat.succ hrest.1) (fun z hz => ?_)
            cases List.mem_cons.mp hz with
            | inl heq => subst heq; exact h1
            | inr htl => exact hrest.2 z htl
      . intro h
        exact ListRel.cons (h.2 y (List.mem_cons_self ..))
          (ih.mpr (And.intro (Nat.succ.inj h.1) (fun z hz => h.2 z (List.mem_cons_of_mem y hz))))

private theorem nodup_map_of_inj {alpha beta : Type} (f : alpha -> beta)
    (hinj : forall x y, f x = f y -> x = y) :
    forall {xs : List alpha}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (nodup_map_of_inj f hinj hc.2))
      match List.mem_map.mp hm with
      | Exists.intro y (And.intro hy heq) => rw [hinj y x heq] at hy; exact hc.1 hy

/- Finite alphabet instance for `FlatSym Sigma P sys`. -/
local instance instFinAlphaFlatSym {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) : FinAlpha (FlatSym Sigma P sys) where
  univ := (FinAlpha.univ : List Sigma).flatMap (flatSymForRoot sys)
  mem_univ := fun s => by
    rw [List.mem_flatMap]
    refine Exists.intro s.root (And.intro (FinAlpha.mem_univ s.root) ?_)
    dsimp only [flatSymForRoot]; rw [List.mem_map]
    have hmem : Membership.mem (listProd (List.replicate (sys.sym.rank s.root)
        (satAllSubsets (properLhsSubterms sys)))) s.childPats :=
      (mem_listProd_iff _ _).mpr ((listRel_replicate_iff Membership.mem _ _ _).mpr
        (And.intro s.childPats_len s.childPats_mem))
    exact Exists.intro (Subtype.mk s.childPats hmem)
      (And.intro (List.mem_attach _ _) (FlatSym.ext rfl rfl))
  nodup_univ := by
    have hndPool : (satAllSubsets (properLhsSubterms sys)).Nodup :=
      nodup_satAllSubsets (nodup_properLhsSubterms sys)
    have hndRoot : forall a : Sigma, (flatSymForRoot sys a).Nodup := by
      intro a; dsimp only [flatSymForRoot]
      have hndProd : (listProd (List.replicate (sys.sym.rank a)
          (satAllSubsets (properLhsSubterms sys)))).Nodup :=
        nodup_listProd (fun xs hxs => by rw [(List.mem_replicate.mp hxs).2]; exact hndPool)
      have hndAtt := nodup_attach hndProd
      exact nodup_map_of_inj _ (fun p1 p2 heq => Subtype.ext (congrArg FlatSym.childPats heq)) hndAtt
    have hgen : forall xs : List Sigma, xs.Nodup ->
        (xs.flatMap (flatSymForRoot sys)).Nodup := by
      intro xs hnd; induction xs with
      | nil => exact List.nodup_nil
      | cons a as iha =>
          have hc := List.nodup_cons.mp hnd
          rw [List.flatMap_cons]
          refine List.nodup_append.mpr (And.intro (hndRoot a) (And.intro (iha hc.2) ?_))
          intro s1 hs1 s2 hs2 heq; subst heq
          have hr1 : s1.root = a := by
            dsimp only [flatSymForRoot] at hs1
            match List.mem_map.mp hs1 with | Exists.intro _ (And.intro _ h) => rw [<- h]
          match List.mem_flatMap.mp hs2 with
          | Exists.intro a' (And.intro ha' hs2') =>
              have hr2 : s1.root = a' := by
                dsimp only [flatSymForRoot] at hs2'
                match List.mem_map.mp hs2' with | Exists.intro _ (And.intro _ h) => rw [<- h]
              rw [<- hr2, hr1] at ha'; exact hc.1 ha'
    exact hgen FinAlpha.univ FinAlpha.nodup_univ

/-- Exact exponential cardinality bound on the flattened alphabet `FlatSym Sigma P sys`
    (`<= |Sigma| * (2 ^ |sub(R)|) ^ maxSymbolRank sys`, `Theorem 16`). -/
theorem flatSym_card_bound {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) :
    let _ := instFinAlphaFlatSym sys
    (FinAlpha.univ : List (FlatSym Sigma P sys)).length <=
      (FinAlpha.univ : List Sigma).length *
        (2 ^ (properLhsSubterms sys).length) ^ maxSymbolRank sys := by
  dsimp only [FinAlpha.univ]
  rw [flatMap_length]
  refine sum_map_le_mul (fun a => (flatSymForRoot sys a).length) _ FinAlpha.univ (fun a _ => ?_)
  dsimp only [flatSymForRoot]
  rw [list_map_length, List.length_attach, listProd_length]
  have hrep : ((List.replicate (sys.sym.rank a)
      (satAllSubsets (properLhsSubterms sys))).map List.length).prod =
      (2 ^ (properLhsSubterms sys).length) ^ sys.sym.rank a := by
    have hgen : forall k : Nat,
        ((List.replicate k (satAllSubsets (properLhsSubterms sys))).map List.length).prod =
        (2 ^ (properLhsSubterms sys).length) ^ k := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih =>
          rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, satAllSubsets_length,
            Nat.pow_succ, Nat.mul_comm]
    exact hgen (sys.sym.rank a)
  rw [hrep]
  exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) (sym_rank_le_maxSymbolRank sys a)

/-- Pattern-matching subset of `properLhsSubterms sys` for a ground term `t`. -/
def encChildSetTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (t : Term Sigma OVar) : List (Term Sigma OVar) :=
  (properLhsSubterms sys).filter (fun pat => (matchPattern sys.sym pat t).isSome)

/-- `encChildSetTerm sys t` always belongs to `satAllSubsets (properLhsSubterms sys)`. -/
theorem encChildSetTerm_mem_powerset {Sigma P : Type} [DecidableEq Sigma]
    (sys : AOTPS Sigma P) (t : Term Sigma OVar) :
    Membership.mem (satAllSubsets (properLhsSubterms sys)) (encChildSetTerm sys t) :=
  filter_mem_satAllSubsets _ _

/-- Flattened symbol wrapping root `a` with `encChildSetTerm` labels on its children `ts`. -/
def encFlatRootSym {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (a : Sigma) (ts : List (Term Sigma OVar)) (hlen : ts.length = sys.sym.rank a) :
    FlatSym Sigma P sys where
  root := a
  childPats := ts.map (encChildSetTerm sys)
  childPats_len := by rw [list_map_length]; exact hlen
  childPats_mem := fun X hX => by
    match List.mem_map.mp hX with
    | Exists.intro u (And.intro _ heq) => subst heq; exact encChildSetTerm_mem_powerset sys u

/-- Structurally recursive flattening of a `(Sigma U V)`-term into a `(FlatSym U V)`-term. -/
def encFlatRawTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    Term Sigma OVar -> Term (FlatSym Sigma P sys) OVar
  | .var x => .var x
  | .app a ts =>
      if hlen : ts.length = sys.sym.rank a then
        .app (encFlatRootSym sys a ts hlen) (ts.map (encFlatRawTerm sys))
      else .var (OVar.mk 0 0)

/-- Inverse projection stripping pattern annotations from a flattened term. -/
def decFlatRawTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    Term (FlatSym Sigma P sys) OVar -> Term Sigma OVar
  | .var x => .var x
  | .app fs ts => .app fs.root (ts.map (decFlatRawTerm sys))

/-- On every well-arity term `t`, `decFlatRawTerm sys (encFlatRawTerm sys t) = t`. -/
theorem dec_encFlatRawTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    forall t : Term Sigma OVar, t.WellArity sys.sym.rank ->
      decFlatRawTerm sys (encFlatRawTerm sys t) = t := by
  intro t; induction t using Term.ind with
  | hvar x => intro _; simp only [encFlatRawTerm, decFlatRawTerm]
  | happ a ts ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          simp only [encFlatRawTerm]; rw [dite_eq_left hlen]
          simp only [decFlatRawTerm, encFlatRootSym]
          refine congrArg (Term.app a) ?_
          clear hlen
          induction ts with
          | nil => rfl
          | cons u us ihu =>
              simp only [List.map_cons]
              have h1 := ih u (List.mem_cons_self ..) (hsub u (List.mem_cons_self ..))
              have h2 := ihu (fun w hw => ih w (List.mem_cons_of_mem u hw))
                (fun w hw => hsub w (List.mem_cons_of_mem u hw))
              rw [h1, h2]

/-- `encFlatRawTerm` preserves well-arity. -/
theorem encFlatRawTerm_wellArity {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    forall t : Term Sigma OVar, t.WellArity sys.sym.rank ->
      (encFlatRawTerm sys t).WellArity (flatOrdSym sys).rank := by
  intro t; induction t using Term.ind with
  | hvar x => intro _; simp only [encFlatRawTerm]; exact Term.WellArity.var x
  | happ a ts ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          simp only [encFlatRawTerm]; rw [dite_eq_left hlen]
          refine Term.WellArity.app (by rw [list_map_length]; exact hlen) (fun v hv => ?_)
          match List.mem_map.mp hv with
          | Exists.intro u (And.intro hu heq) => subst heq; exact ih u hu (hsub u hu)

/-- `encFlatRawTerm` preserves groundness on well-arity terms. -/
theorem encFlatRawTerm_ground {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    forall t : Term Sigma OVar, t.WellArity sys.sym.rank -> t.Ground ->
      (encFlatRawTerm sys t).Ground := by
  intro t; induction t using Term.ind with
  | hvar x => intro _ hg; unfold Term.Ground at hg; simp at hg
  | happ a ts ih =>
      intro hwa hg; cases hwa with
      | app hlen hsub =>
          simp only [encFlatRawTerm]; rw [dite_eq_left hlen]
          unfold Term.Ground; rw [Term.varList_app, List.flatMap_eq_nil_iff]
          intro v hv; match List.mem_map.mp hv with
          | Exists.intro u (And.intro hu heq) =>
              subst heq
              have hgu : u.Ground := by
                unfold Term.Ground at hg; rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg
                exact hg u hu
              exact ih u hu (hsub u hu) hgu

/-- Encode a ground `Sigma`-tree `t` into a ground `(FlatSym Sigma P sys)`-tree. -/
def encFlatTree {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (t : GTree sys.sym) : GTree (flatOrdSym sys) where
  term := encFlatRawTerm sys t.term
  wellArity := encFlatRawTerm_wellArity sys t.term t.wellArity
  ground := encFlatRawTerm_ground sys t.term t.wellArity t.ground

/-- Injectivity of `encFlatTree sys`. -/
theorem encFlatTree_inj {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {t1 t2 : GTree sys.sym} (h : encFlatTree sys t1 = encFlatTree sys t2) : t1 = t2 := by
  have ht : (encFlatTree sys t1).term = (encFlatTree sys t2).term := congrArg GTree.term h
  dsimp only [encFlatTree] at ht
  have hd := congrArg (decFlatRawTerm sys) ht
  rw [dec_encFlatRawTerm sys t1.term t1.wellArity, dec_encFlatRawTerm sys t2.term t2.wellArity] at hd
  exact GTree.ext hd

/-- `encFlatTree sys` preserves tree order. -/
theorem encFlatTree_order {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (t : GTree sys.sym) : (encFlatTree sys t).order = t.order := by
  match GTree.cases_app t with
  | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
      have hterm : t.term = .app a (ts.map GTree.term) := by rw [htEq]; rfl
      have hlt : (ts.map GTree.term).length = sys.sym.rank a := by rw [list_map_length]; exact hlen
      dsimp only [GTree.order, encFlatTree]
      rw [hterm, encFlatRawTerm, dite_eq_left hlt]; rfl

/-- Base index strictly above all variable names occurring in `rl.lhs` and `rl.rhs`. -/
def freshVarBase {Sigma P : Type} {sym : OrdSym Sigma} (rl : AOTPSRule sym P) : Nat :=
  1 + listMax ((rl.lhs.toTerm.varList ++ rl.rhs.varList).map OVar.name)

/-- Every variable occurring in `rl.lhs` or `rl.rhs` has `.name < freshVarBase rl`. -/
theorem var_name_lt_freshVarBase {Sigma P : Type} {sym : OrdSym Sigma} (rl : AOTPSRule sym P)
    (x : OVar) (hx : rl.lhs.toTerm.hasVar x \/ rl.rhs.hasVar x) : x.name < freshVarBase rl := by
  have hm : Membership.mem ((rl.lhs.toTerm.varList ++ rl.rhs.varList).map OVar.name) x.name := by
    refine List.mem_map.mpr (Exists.intro x (And.intro ?_ rfl))
    cases hx with
    | inl hl => exact List.mem_append_left _ hl
    | inr hr => exact List.mem_append_right _ hr
  rw [freshVarBase, Nat.add_comm]; exact Nat.lt_succ_of_le (mem_le_listMax hm)

/-- Map argument list `us` into flat LHS variables starting fresh names at `offset`,
    preserving existing `.var v` arguments verbatim and creating fresh variables for `.app`s. -/
def freshVarList {Sigma : Type} (sym : OrdSym Sigma) (offset : Nat) :
    List (Term Sigma OVar) -> List OVar
  | [] => []
  | u :: us =>
      let x := match u with
        | .var v => v
        | .app _ _ => OVar.mk (termOrder sym u) offset
      x :: freshVarList sym (offset + 1) us

/-- Length of `freshVarList sym offset us` equals `us.length`. -/
theorem freshVarList_length {Sigma : Type} (sym : OrdSym Sigma) :
    forall (offset : Nat) (us : List (Term Sigma OVar)),
      (freshVarList sym offset us).length = us.length
  | _, [] => rfl
  | offset, _ :: us => congrArg Nat.succ (freshVarList_length sym (offset + 1) us)

/-- Every member of `freshVarList sym offset us` either occurred as `.var x` in `us` or has
    `offset <= x.name < offset + us.length`, and matches the `termOrder` of its source slot. -/
theorem mem_freshVarList_prop {Sigma : Type} (sym : OrdSym Sigma) :
    forall (offset : Nat) (us : List (Term Sigma OVar)) (x : OVar),
      Membership.mem (freshVarList sym offset us) x ->
      (Membership.mem us (.var x) \/ (offset <= x.name /\ x.name < offset + us.length)) /\
      Exists (fun u : Term Sigma OVar => Membership.mem us u /\ x.order = termOrder sym u)
  | _, [], _, h => False.elim (List.not_mem_nil h)
  | offset, u :: us, x, h => by
      dsimp only [freshVarList] at h
      cases List.mem_cons.mp h with
      | inl heq =>
          cases u with
          | var v =>
              dsimp only at heq; subst heq
              exact And.intro (Or.inl (List.mem_cons_self ..))
                (Exists.intro (.var x) (And.intro (List.mem_cons_self ..) rfl))
          | app a ts =>
              dsimp only at heq; subst heq
              refine And.intro (Or.inr (And.intro (Nat.le_refl offset) ?_))
                (Exists.intro (.app a ts) (And.intro (List.mem_cons_self ..) rfl))
              rw [List.length_cons]
              exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ us.length)
      | inr htl =>
          have ih := mem_freshVarList_prop sym (offset + 1) us x htl
          refine And.intro ?_ ?_
          . cases ih.1 with
            | inl hm => exact Or.inl (List.mem_cons_of_mem u hm)
            | inr hb =>
                refine Or.inr (And.intro (Nat.le_trans (Nat.le_succ offset) hb.1) ?_)
                rw [List.length_cons]
                exact Nat.lt_of_lt_of_eq hb.2 (by rw [Nat.add_assoc, Nat.add_comm 1 us.length])
          . match ih.2 with
            | Exists.intro w (And.intro hw ho) =>
                exact Exists.intro w (And.intro (List.mem_cons_of_mem u hw) ho)

/-- `freshVarList` produces a duplicate-free list when `us` is linear and all variable names
    in `us` are strictly below `offset`. -/
theorem nodup_freshVarList {Sigma : Type} (sym : OrdSym Sigma) :
    forall (offset : Nat) (us : List (Term Sigma OVar)),
      (us.flatMap Term.varList).Nodup ->
      (forall v : OVar, Membership.mem (us.flatMap Term.varList) v -> v.name < offset) ->
      (freshVarList sym offset us).Nodup
  | _, [], _, _ => List.nodup_nil
  | offset, u :: us, hnd, hlt => by
      simp only [List.flatMap_cons] at hnd
      have hsp := nodup_append_left_right hnd
      have hdisj := List.nodup_append.mp hnd
      have hltTail : forall v : OVar, Membership.mem (us.flatMap Term.varList) v -> v.name < offset + 1 :=
        fun v hv => Nat.lt_succ_of_lt (hlt v (List.mem_flatMap.mpr (by
          match List.mem_flatMap.mp hv with
          | Exists.intro w (And.intro hw hvw) => exact Exists.intro w (And.intro (List.mem_cons_of_mem u hw) hvw))))
      have ih := nodup_freshVarList sym (offset + 1) us hsp.2 hltTail
      dsimp only [freshVarList]
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) ih)
      have hprop := (mem_freshVarList_prop sym (offset + 1) us _ hm).1
      cases u with
      | var v =>
          cases hprop with
          | inl hmus =>
              exact hdisj.2.2 v (by simp) v
                (List.mem_flatMap.mpr (Exists.intro (.var v) (And.intro hmus (by simp)))) rfl
          | inr hb =>
              have hltv := hlt v (by simp)
              exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_succ offset) hb.1) hltv
      | app a ts =>
          cases hprop with
          | inl hmus =>
              have hltv := hlt (OVar.mk (termOrder sym (.app a ts)) offset)
                (List.mem_flatMap.mpr (Exists.intro (.var _)
                  (And.intro (List.mem_cons_of_mem _ hmus) (by simp))))
              exact Nat.lt_irrefl offset hltv
          | inr hb =>
              exact Nat.not_lt_of_le hb.1 (Nat.lt_succ_self offset)

/-- Two `freshVarList` slices with disjoint source variable lists and non-overlapping fresh ranges
    are disjoint. -/
theorem disjoint_freshVarList {Sigma : Type} (sym : OrdSym Sigma)
    {off1 off2 : Nat} {us1 us2 : List (Term Sigma OVar)}
    (hoff : off1 + us1.length <= off2)
    (hlt1 : forall v, Membership.mem (us1.flatMap Term.varList) v -> v.name < off1)
    (hlt2 : forall v, Membership.mem (us2.flatMap Term.varList) v -> v.name < off1)
    (hdisj : forall v, Membership.mem (us1.flatMap Term.varList) v ->
      Not (Membership.mem (us2.flatMap Term.varList) v)) :
    forall x, Membership.mem (freshVarList sym off1 us1) x ->
      Not (Membership.mem (freshVarList sym off2 us2) x) := by
  intro x hx1 hx2
  have hp1 := (mem_freshVarList_prop sym off1 us1 x hx1).1
  have hp2 := (mem_freshVarList_prop sym off2 us2 x hx2).1
  cases hp1 with
  | inl hm1 =>
      cases hp2 with
      | inl hm2 =>
          exact hdisj x (List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro hm1 (by simp))))
            (List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro hm2 (by simp))))
      | inr hb2 =>
          have hlt := hlt1 x (List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro hm1 (by simp))))
          exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_trans (Nat.le_add_right off1 us1.length) hoff) hb2.1) hlt
  | inr hb1 =>
      cases hp2 with
      | inl hm2 =>
          have hlt := hlt2 x (List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro hm2 (by simp))))
          exact Nat.not_lt_of_le hb1.1 hlt
      | inr hb2 =>
          exact Nat.not_lt_of_le (Nat.le_trans hoff hb2.1) hb1.2

/-- Exact `varList` of `(xs.map Term.var).flatMap Term.varList` equals `xs`. -/
theorem flatMap_varList_map_var {Sigma : Type} :
    forall xs : List OVar, ((xs.map (Term.var (F := Sigma))).flatMap Term.varList) = xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.flatMap_cons, Term.varList_var, List.singleton_append,
      flatMap_varList_map_var xs]

/-- Variable lookup in the pattern-set assignment `env`. -/
def mpEnvLookup {Sigma : Type} (env : List (Prod OVar (List (Term Sigma OVar)))) (x : OVar) :
    List (Term Sigma OVar) :=
  match env.find? (fun pr => pr.1 == x) with
  | some pr => pr.2
  | none => []

/-- Check pairwise containment of pattern terms inside matching-pattern sets. -/
def listAllContains {Sigma : Type} [DecidableEq Sigma] :
    List (Term Sigma OVar) -> List (List (Term Sigma OVar)) -> Bool
  | [], [] => true
  | p :: ps, mp :: mps => mp.contains p && listAllContains ps mps
  | _, _ => false

/-- Exact characterization of `listAllContains ps mps = true`. -/
theorem listAllContains_eq_true_iff {Sigma : Type} [DecidableEq Sigma] :
    forall (ps : List (Term Sigma OVar)) (mps : List (List (Term Sigma OVar))),
      listAllContains ps mps = true <->
      ps.length = mps.length /\
      forall i (hp : i < ps.length) (hm : i < mps.length),
        Membership.mem (mps[i]'hm) (ps[i]'hp)
  | [], [] => Iff.intro (fun _ => And.intro rfl (fun _ hp _ => False.elim (Nat.not_lt_zero _ hp)))
      (fun _ => rfl)
  | [], _ :: _ => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | _ :: _, [] => Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | p :: ps, mp :: mps => by
      simp only [listAllContains, Bool.and_eq_true, List.length_cons, List.contains_iff_mem]
      have ih := listAllContains_eq_true_iff ps mps
      constructor
      . intro h
        have hrest := ih.mp h.2
        refine And.intro (congrArg Nat.succ hrest.1) (fun i hp hm => ?_)
        cases i with
        | zero => exact h.1
        | succ i' => exact hrest.2 i' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hm)
      . intro h
        refine And.intro (h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) (ih.mpr ?_)
        refine And.intro (Nat.succ.inj h.1) (fun i hp hm => ?_)
        exact h.2 (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hm)

mutual
  /-- Bottom-up computation of matching proper LHS subpatterns `mp(w)` on RHS subterms. -/
  def mpTerm {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
      (env : List (Prod OVar (List (Term Sigma OVar)))) :
      Term Sigma OVar -> List (Term Sigma OVar)
    | .var x => mpEnvLookup env x
    | .app c ws =>
        let childMps := mpTermList sys env ws
        (properLhsSubterms sys).filter (fun pat =>
          match pat with
          | .var z => z.order == sys.sym.ord c
          | .app d ps => (d == c) && listAllContains ps childMps)

  /-- Pointwise `mpTerm` over a list of RHS subterms. -/
  def mpTermList {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
      (env : List (Prod OVar (List (Term Sigma OVar)))) :
      List (Term Sigma OVar) -> List (List (Term Sigma OVar))
    | [] => []
    | w :: ws => mpTerm sys env w :: mpTermList sys env ws
end

/-- `mpTermList sys env ws` equals `ws.map (mpTerm sys env)`. -/
theorem mpTermList_eq_map {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar)))) :
    forall ws : List (Term Sigma OVar), mpTermList sys env ws = ws.map (mpTerm sys env)
  | [] => rfl
  | _ :: ws => congrArg (List.cons _) (mpTermList_eq_map sys env ws)

/-- Every `mpTerm sys env w` lies in `satAllSubsets (properLhsSubterms sys)` provided `env`
    entries lie in `satAllSubsets (properLhsSubterms sys)`. -/
theorem mpTerm_mem_powerset {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2) :
    forall w : Term Sigma OVar,
      Membership.mem (satAllSubsets (properLhsSubterms sys)) (mpTerm sys env w) := by
  intro w; induction w using Term.ind with
  | hvar x =>
      dsimp only [mpTerm, mpEnvLookup]
      cases hf : env.find? (fun pr => pr.1 == x) with
      | none =>
          have he : Membership.mem (satAllSubsets (properLhsSubterms sys)) [] := by
            have hn : [] = (properLhsSubterms sys).filter (fun _ => false) :=
              (filter_eq_nil_of_forall _ _ (fun _ _ => rfl)).symm
            rw [hn]; exact filter_mem_satAllSubsets _ _
          exact he
      | some pr => exact henv pr (List.mem_of_find?_eq_some hf)
  | happ c ws _ =>
      dsimp only [mpTerm]; exact filter_mem_satAllSubsets _ _

/-- Symbol constructor for a flattened RHS node `c(ws)` using `mpTerm`. -/
def encFlatRhsSym {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2)
    (c : Sigma) (ws : List (Term Sigma OVar)) (hlen : ws.length = sys.sym.rank c) :
    FlatSym Sigma P sys where
  root := c
  childPats := ws.map (mpTerm sys env)
  childPats_len := by rw [list_map_length]; exact hlen
  childPats_mem := fun X hX => by
    match List.mem_map.mp hX with
    | Exists.intro u (And.intro _ heq) => subst heq; exact mpTerm_mem_powerset sys env henv u

/-- Bottom-up encoding `br(r)` of an RHS term `r` into `Term (FlatSym Sigma P sys) OVar`. -/
def encFlatRhs {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2) :
    Term Sigma OVar -> Term (FlatSym Sigma P sys) OVar
  | .var x => .var x
  | .app c ws =>
      if hlen : ws.length = sys.sym.rank c then
        .app (encFlatRhsSym sys env henv c ws hlen) (ws.map (encFlatRhs sys env henv))
      else .var (OVar.mk 0 0)

/-- `encFlatRhs` preserves `varList` identically on well-arity RHS terms. -/
theorem encFlatRhs_varList {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2) :
    forall w : Term Sigma OVar, w.WellArity sys.sym.rank ->
      (encFlatRhs sys env henv w).varList = w.varList := by
  intro w; induction w using Term.ind with
  | hvar x => intro _; rw [encFlatRhs, Term.varList_var, Term.varList_var]
  | happ c ws ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          simp only [encFlatRhs]; rw [dite_eq_left hlen]
          rw [Term.varList_app, Term.varList_app]
          clear hlen
          induction ws with
          | nil => rfl
          | cons u us ihu =>
              simp only [List.map_cons, List.flatMap_cons]
              rw [ih u (List.mem_cons_self ..) (hsub u (List.mem_cons_self ..)),
                ihu (fun z hz => ih z (List.mem_cons_of_mem u hz))
                  (fun z hz => hsub z (List.mem_cons_of_mem u hz))]

/-- `encFlatRhs` preserves well-arity. -/
theorem encFlatRhs_wellArity {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (env : List (Prod OVar (List (Term Sigma OVar))))
    (henv : forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem env pr -> Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2) :
    forall w : Term Sigma OVar, w.WellArity sys.sym.rank ->
      (encFlatRhs sys env henv w).WellArity (flatOrdSym sys).rank := by
  intro w; induction w using Term.ind with
  | hvar x => intro _; simp only [encFlatRhs]; exact Term.WellArity.var x
  | happ c ws ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          simp only [encFlatRhs]; rw [dite_eq_left hlen]
          refine Term.WellArity.app (by rw [list_map_length]; exact hlen) (fun v hv => ?_)
          match List.mem_map.mp hv with
          | Exists.intro u (And.intro hu heq) => subst heq; exact ih u hu (hsub u hu)

/-- Candidate pattern-set pool `X_i` for LHS child pattern `u`: all subsets of `sub(R)` containing `u`. -/
def flatCandsFor {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (u : Term Sigma OVar) : List (List (Term Sigma OVar)) :=
  (satAllSubsets (properLhsSubterms sys)).filter (fun X => X.contains u)

/-- Every `X in flatCandsFor sys u` belongs to `satAllSubsets (properLhsSubterms sys)` and contains `u`. -/
theorem mem_flatCandsFor_iff {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (u : Term Sigma OVar) (X : List (Term Sigma OVar)) :
    Membership.mem (flatCandsFor sys u) X <->
    Membership.mem (satAllSubsets (properLhsSubterms sys)) X /\ Membership.mem X u := by
  unfold flatCandsFor; rw [List.mem_filter, List.contains_iff_mem]

/-- Helper converting `(xs.zip Xs)` membership to `satAllSubsets` membership when `Xs` comes
    from `listProd (us.map (flatCandsFor sys))`. -/
private theorem zip_flatCands_mem_powerset {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    {us : List (Term Sigma OVar)} {xs : List OVar} {Xs : List (List (Term Sigma OVar))}
    (hXs : Membership.mem (listProd (us.map (flatCandsFor sys))) Xs) :
    forall pr : Prod OVar (List (Term Sigma OVar)),
      Membership.mem (xs.zip Xs) pr ->
      Membership.mem (satAllSubsets (properLhsSubterms sys)) pr.2 := by
  intro pr hpr
  have hm := (List.of_mem_zip hpr).2
  have hrel := (mem_listProd_iff _ _).mp hXs
  match listRel_mem_right hrel hm with
  | Exists.intro cands (And.intro hcands hmem) =>
      match List.mem_map.mp hcands with
      | Exists.intro u (And.intro _ heq) =>
          rw [<- heq] at hmem; exact ((mem_flatCandsFor_iff sys u pr.2).mp hmem).1

/-- Construct all flattened rules generated by a single rule `rl` in `sys`. -/
def flatRulesForRule {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (rl : AOTPSRule sys.sym P) (hrl : Membership.mem sys.rules rl) :
    List (AOTPSRule (flatOrdSym sys) P) :=
  let hwf := sys.rules_wf rl hrl
  let base := freshVarBase rl
  match hl : rl.lhs with
  | .shallow a args =>
      let xs := freshVarList sys.sym base args
      let candProd := listProd (args.map (flatCandsFor sys))
      candProd.attach.map (fun (pr : { xs : List (List (Term Sigma OVar)) // Membership.mem candProd xs }) =>
        have hrel : ListRel Membership.mem (args.map (flatCandsFor sys)) pr.1 :=
          (mem_listProd_iff _ _).mp pr.2
        have hlen : pr.1.length = sys.sym.rank a := by
          have hl1 := (ListRel.length_eq hrel).symm.trans (list_map_length _ args)
          have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
          cases hwa with | app ha _ => exact hl1.trans ha
        have hmemP : forall X, Membership.mem pr.1 X ->
            Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
          match listRel_mem_right hrel hX with
          | Exists.intro c (And.intro hc hXc) =>
              match List.mem_map.mp hc with
              | Exists.intro u (And.intro _ heq) =>
                  rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u X).mp hXc).1
        let newRoot : FlatSym Sigma P sys :=
          { root := a, childPats := pr.1, childPats_len := hlen, childPats_mem := hmemP }
        let env := xs.zip pr.1
        have henv : forall p, Membership.mem env p ->
            Membership.mem (satAllSubsets (properLhsSubterms sys)) p.2 :=
          zip_flatCands_mem_powerset sys pr.2
        { src := rl.src
          lhs := RuleLHS.shallow newRoot (xs.map Term.var)
          dst := rl.dst
          rhs := encFlatRhs sys env henv rl.rhs })
  | .deep a leftArgs lookRoot lookArgs rightArgs =>
      let xsL := freshVarList sys.sym base leftArgs
      let xsR := freshVarList sys.sym (base + leftArgs.length) rightArgs
      let ysK := freshVarList sys.sym (base + leftArgs.length + rightArgs.length) lookArgs
      let cL := listProd (leftArgs.map (flatCandsFor sys))
      let cR := listProd (rightArgs.map (flatCandsFor sys))
      let cK := flatCandsFor sys (.app lookRoot lookArgs)
      let cLook := listProd (lookArgs.map (flatCandsFor sys))
      cL.attach.flatMap (fun (pL : { xs : List (List (Term Sigma OVar)) // Membership.mem cL xs }) =>
        cR.attach.flatMap (fun (pR : { xs : List (List (Term Sigma OVar)) // Membership.mem cR xs }) =>
          cK.attach.flatMap (fun (pK : { X : List (Term Sigma OVar) // Membership.mem cK X }) =>
            cLook.attach.map (fun (pLk : { xs : List (List (Term Sigma OVar)) // Membership.mem cLook xs }) =>
              have hrelL : ListRel Membership.mem (leftArgs.map (flatCandsFor sys)) pL.1 :=
                (mem_listProd_iff _ _).mp pL.2
              have hrelR : ListRel Membership.mem (rightArgs.map (flatCandsFor sys)) pR.1 :=
                (mem_listProd_iff _ _).mp pR.2
              have hrelLk : ListRel Membership.mem (lookArgs.map (flatCandsFor sys)) pLk.1 :=
                (mem_listProd_iff _ _).mp pLk.2
              have hlenTop : (pL.1 ++ [pK.1] ++ pR.1).length = sys.sym.rank a := by
                have hl1 : pL.1.length = leftArgs.length :=
                  (ListRel.length_eq hrelL).symm.trans (list_map_length _ leftArgs)
                have hr1 : pR.1.length = rightArgs.length :=
                  (ListRel.length_eq hrelR).symm.trans (list_map_length _ rightArgs)
                have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
                cases hwa with
                | app ha _ =>
                    simp only [List.length_append, List.length_singleton] at ha |-
                    rw [hl1, hr1]; exact ha
              have hmemTop : forall X, Membership.mem (pL.1 ++ [pK.1] ++ pR.1) X ->
                  Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
                simp only [List.mem_append, List.mem_singleton] at hX
                cases hX with
                | inl h12 =>
                    cases h12 with
                    | inl h1 =>
                        match listRel_mem_right hrelL h1 with
                        | Exists.intro c (And.intro hc hXc) =>
                            match List.mem_map.mp hc with
                            | Exists.intro u (And.intro _ heq) =>
                                rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u X).mp hXc).1
                    | inr h2 => subst h2; exact ((mem_flatCandsFor_iff sys _ pK.1).mp pK.2).1
                | inr h3 =>
                    match listRel_mem_right hrelR h3 with
                    | Exists.intro c (And.intro hc hXc) =>
                        match List.mem_map.mp hc with
                        | Exists.intro u (And.intro _ heq) =>
                            rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u X).mp hXc).1
              have hlenLk : pLk.1.length = sys.sym.rank lookRoot := by
                have h1 : pLk.1.length = lookArgs.length :=
                  (ListRel.length_eq hrelLk).symm.trans (list_map_length _ lookArgs)
                have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
                cases hwa with
                | app _ hsub =>
                    cases hsub (.app lookRoot lookArgs) (by simp) with
                    | app h2 _ => exact h1.trans h2
              have hmemLk : forall X, Membership.mem pLk.1 X ->
                  Membership.mem (satAllSubsets (properLhsSubterms sys)) X := fun X hX => by
                match listRel_mem_right hrelLk hX with
                | Exists.intro c (And.intro hc hXc) =>
                    match List.mem_map.mp hc with
                    | Exists.intro u (And.intro _ heq) =>
                        rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u X).mp hXc).1
              let newRoot : FlatSym Sigma P sys :=
                { root := a
                  childPats := pL.1 ++ [pK.1] ++ pR.1
                  childPats_len := hlenTop
                  childPats_mem := hmemTop }
              let newLook : FlatSym Sigma P sys :=
                { root := lookRoot
                  childPats := pLk.1
                  childPats_len := hlenLk
                  childPats_mem := hmemLk }
              let env := (xsL ++ xsR ++ ysK).zip (pL.1 ++ pR.1 ++ pLk.1)
              have henv : forall p, Membership.mem env p ->
                  Membership.mem (satAllSubsets (properLhsSubterms sys)) p.2 := by
                intro p hp
                have hm := (List.of_mem_zip hp).2
                simp only [List.mem_append] at hm
                cases hm with
                | inl h12 =>
                    cases h12 with
                    | inl h1 =>
                        match listRel_mem_right hrelL h1 with
                        | Exists.intro c (And.intro hc hXc) =>
                            match List.mem_map.mp hc with
                            | Exists.intro u (And.intro _ heq) =>
                                rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u p.2).mp hXc).1
                    | inr h2 =>
                        match listRel_mem_right hrelR h2 with
                        | Exists.intro c (And.intro hc hXc) =>
                            match List.mem_map.mp hc with
                            | Exists.intro u (And.intro _ heq) =>
                                rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u p.2).mp hXc).1
                | inr h3 =>
                    match listRel_mem_right hrelLk h3 with
                    | Exists.intro c (And.intro hc hXc) =>
                        match List.mem_map.mp hc with
                        | Exists.intro u (And.intro _ heq) =>
                            rw [<- heq] at hXc; exact ((mem_flatCandsFor_iff sys u p.2).mp hXc).1
              { src := rl.src
                lhs := RuleLHS.deep newRoot (xsL.map Term.var) newLook (ysK.map Term.var) (xsR.map Term.var)
                dst := rl.dst
                rhs := encFlatRhs sys env henv rl.rhs }))))

/-- Helper: every variable appearing in `w` (`w` a subterm of `us` arguments) is kept in
    `freshVarList` when every `u in us` is either `.var` or `RelGround u r`. -/
private theorem var_kept_in_freshVarList {Sigma : Type} (sym : OrdSym Sigma)
    (r : Term Sigma OVar) (offset : Nat) (us : List (Term Sigma OVar))
    (hvarOrRg : forall u, Membership.mem us u -> IsVarOrRelGround u r)
    {x : OVar} (hxr : r.hasVar x)
    (hxus : Membership.mem (us.flatMap Term.varList) x) :
    Membership.mem (freshVarList sym offset us) x := by
  induction us generalizing offset with
  | nil => cases hxus
  | cons u us' ih =>
      simp only [List.flatMap_cons, List.mem_append] at hxus
      cases hxus with
      | inl hxu =>
          cases hvarOrRg u (List.mem_cons_self ..) with
          | inl hv =>
              match hv with
              | Exists.intro y hy =>
                  subst hy; simp only [Term.varList_var, List.mem_singleton] at hxu; subst hxu
                  dsimp only [freshVarList]; exact List.mem_cons_self ..
          | inr hrg => exact False.elim (hrg x hxu hxr)
      | inr hxtl =>
          dsimp only [freshVarList]
          exact List.mem_cons_of_mem _
            (ih (offset + 1) (fun w hw => hvarOrRg w (List.mem_cons_of_mem u hw)) hxtl)

/-- Every rule emitted by `flatRulesForRule` is well-formed and flat. -/
theorem flatRulesForRule_wf_and_flat {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (rl : AOTPSRule sys.sym P) (hrl : Membership.mem sys.rules rl) :
    forall rl' : AOTPSRule (flatOrdSym sys) P,
      Membership.mem (flatRulesForRule sys rl hrl) rl' ->
      rl'.WellFormed sys.orderBound /\ rl'.lhs.isFlat = true := by
  have hwf := sys.rules_wf rl hrl
  let base := freshVarBase rl
  intro rl' hmem
  cases hl : rl.lhs with
  | shallow a args =>
      dsimp only [flatRulesForRule] at hmem
      split at hmem
      next a' args' heq =>
          have hpair := hl.symm.trans heq
          injection hpair with haeq hargeq; subst haeq; subst hargeq
          match List.mem_map.mp hmem with
          | Exists.intro pr (And.intro _ hrlEq) =>
              subst hrlEq
              have hxsLen : (freshVarList sys.sym base args).length = args.length :=
                freshVarList_length sys.sym base args
              refine And.intro (And.intro ?_ (And.intro (encFlatRhs_wellArity sys _ _ rl.rhs hwf.2.1)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))) ?_
              . refine Term.WellArity.app ?_ (fun u hu => by
                  match List.mem_map.mp hu with
                  | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _)
                rw [list_map_length, hxsLen]
                have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
                cases hwa with | app ha _ => exact ha
              . unfold IsLinearTerm; rw [RuleLHS.toTerm, Term.varList_app, flatMap_varList_map_var]
                refine nodup_freshVarList sys.sym base args ?_ (fun v hv => var_name_lt_freshVarBase rl v
                  (Or.inl (by rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]; exact hv)))
                have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0; rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0
                exact hl0
              . intro x hx
                have hxr : rl.rhs.hasVar x := by
                  unfold Term.hasVar at hx |-
                  rw [encFlatRhs_varList sys _ _ rl.rhs hwf.2.1] at hx; exact hx
                have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hxr
                rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, flatMap_varList_map_var]
                refine var_kept_in_freshVarList sys.sym rl.rhs base args ?_ hxr hxl
                have harg := hwf.2.2.2.2.2; rw [hl] at harg; exact harg
              . intro x hx
                rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, flatMap_varList_map_var] at hx
                match (mem_freshVarList_prop sys.sym base args x hx).2 with
                | Exists.intro u (And.intro hu hord) =>
                    rw [hord]; cases u with
                    | var v =>
                        exact hwf.2.2.2.2.1 v (by
                          rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                          exact List.mem_flatMap.mpr (Exists.intro (.var v) (And.intro hu (by simp))))
                    | app c _ => exact sys.sym_order_le c
              . intro u hu
                match List.mem_map.mp hu with
                | Exists.intro x (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro x rfl)
              . dsimp only [RuleLHS.isFlat]; rw [List.all_eq_true]
                intro u hu; match List.mem_map.mp hu with
                | Exists.intro _ (And.intro _ heq) => subst heq; rfl
      next a' la' b' lka' ra' heq => rw [hl] at heq; cases heq
  | deep a leftArgs lookRoot lookArgs rightArgs =>
      dsimp only [flatRulesForRule] at hmem
      split at hmem
      next a' args' heq => rw [hl] at heq; cases heq
      next a' la' b' lka' ra' heq =>
          have hpair := hl.symm.trans heq
          injection hpair with haeq hlaeq hbeq hlkaeq hraeq
          subst haeq; subst hlaeq; subst hbeq; subst hlkaeq; subst hraeq
          match List.mem_flatMap.mp hmem with
          | Exists.intro pL (And.intro _ h1) =>
              match List.mem_flatMap.mp h1 with
              | Exists.intro pR (And.intro _ h2) =>
                  match List.mem_flatMap.mp h2 with
                  | Exists.intro pK (And.intro _ h3) =>
                      match List.mem_map.mp h3 with
                      | Exists.intro pLk (And.intro _ hrlEq) =>
                          subst hrlEq
                          have hwa0 := hwf.1; rw [hl, RuleLHS.toTerm] at hwa0
                          have hlin0 : (leftArgs.flatMap Term.varList ++ lookArgs.flatMap Term.varList ++
                              rightArgs.flatMap Term.varList).Nodup := by
                            have hl0 := hwf.2.2.1; unfold IsLinearTerm at hl0
                            rw [hl, RuleLHS.toTerm, Term.varList_app] at hl0
                            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                              Term.varList_app] at hl0
                            exact hl0
                          have hsp1 := nodup_append_left_right hlin0
                          have hsp2 := nodup_append_left_right hsp1.1
                          have hdisj1 := List.nodup_append.mp hlin0
                          have hdisj2 := List.nodup_append.mp hsp1.1
                          have hltL : forall v, Membership.mem (leftArgs.flatMap Term.varList) v -> v.name < base :=
                            fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                              match List.mem_flatMap.mp hv with
                              | Exists.intro u (And.intro hu hvu) =>
                                  exact Exists.intro u
                                    (And.intro (List.mem_append_left _ (List.mem_append_left _ hu)) hvu)))
                          have hltLk : forall v, Membership.mem (lookArgs.flatMap Term.varList) v -> v.name < base :=
                            fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                                Term.varList_app]
                              exact List.mem_append_left _ (List.mem_append_right _ hv)))
                          have hltR : forall v, Membership.mem (rightArgs.flatMap Term.varList) v -> v.name < base :=
                            fun v hv => var_name_lt_freshVarBase rl v (Or.inl (by
                              rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
                              match List.mem_flatMap.mp hv with
                              | Exists.intro u (And.intro hu hvu) =>
                                  exact Exists.intro u (And.intro (List.mem_append_right _ hu) hvu)))
                          have hndL := nodup_freshVarList sys.sym base leftArgs hsp2.1 hltL
                          have hndR := nodup_freshVarList sys.sym (base + leftArgs.length) rightArgs hsp1.2
                            (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                          have hndLk := nodup_freshVarList sys.sym (base + leftArgs.length + rightArgs.length)
                            lookArgs hsp2.2 (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv)
                              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                          have hdLLk := disjoint_freshVarList sys.sym
                            (off1 := base) (off2 := base + leftArgs.length + rightArgs.length)
                            (hoff := Nat.le_add_right _ _) hltL hltLk
                            (fun v hv hr => hdisj2.2.2 v hv v hr rfl)
                          have hdLR := disjoint_freshVarList sys.sym
                            (hoff := Nat.le_refl _) hltL hltR (fun v hv hr =>
                              hdisj1.2.2 v (List.mem_append_left _ hv) v hr rfl)
                          have hdRLk : forall x, Membership.mem (freshVarList sys.sym
                              (base + leftArgs.length) rightArgs) x ->
                              Not (Membership.mem (freshVarList sys.sym
                                (base + leftArgs.length + rightArgs.length) lookArgs) x) :=
                            disjoint_freshVarList sys.sym (hoff := Nat.le_refl _)
                              (fun v hv => Nat.lt_of_lt_of_le (hltR v hv) (Nat.le_add_right _ _))
                              (fun v hv => Nat.lt_of_lt_of_le (hltLk v hv) (Nat.le_add_right _ _))
                              (fun v hv hr => hdisj1.2.2 v (List.mem_append_right _ hr) v hv rfl)
                          refine And.intro (And.intro ?_ (And.intro (encFlatRhs_wellArity sys _ _ rl.rhs hwf.2.1)
                            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))) ?_
                          . cases hwa0 with
                            | app ha hsub =>
                                refine Term.WellArity.app ?_ (fun u hu => ?_)
                                . simp only [List.length_append, List.length_singleton, list_map_length,
                                    freshVarList_length] at ha |-
                                  exact ha
                                . simp only [List.mem_append, List.mem_singleton, List.mem_map] at hu
                                  cases hu with
                                  | inl h12 =>
                                      cases h12 with
                                      | inl hL => match hL with
                                        | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _
                                      | inr hM =>
                                          subst hM
                                          cases hsub (.app lookRoot lookArgs) (by simp) with
                                          | app hb _ =>
                                              refine Term.WellArity.app ?_ (fun v hv => by
                                                match List.mem_map.mp hv with
                                                | Exists.intro _ (And.intro _ heq) =>
                                                    subst heq; exact Term.WellArity.var _)
                                              rw [list_map_length, freshVarList_length]; exact hb
                                  | inr hR => match hR with
                                    | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _
                          . unfold IsLinearTerm; rw [RuleLHS.toTerm, Term.varList_app]
                            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                              Term.varList_app, flatMap_varList_map_var]
                            refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr
                              (And.intro hndL (And.intro hndLk (fun a ha b hb heq => by
                                subst heq; exact hdLLk a ha hb)))) (And.intro hndR ?_))
                            intro a ha b hb heq; subst heq
                            cases List.mem_append.mp ha with
                            | inl haL => exact hdLR a haL hb
                            | inr haLk => exact hdRLk a hb haLk
                          . intro x hx
                            have hxr : rl.rhs.hasVar x := by
                              unfold Term.hasVar at hx |-
                              rw [encFlatRhs_varList sys _ _ rl.rhs hwf.2.1] at hx; exact hx
                            have hxl : rl.lhs.toTerm.hasVar x := hwf.2.2.2.1 x hxr
                            rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hxl
                            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                              Term.varList_app, List.mem_append] at hxl
                            rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app]
                            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                              Term.varList_app, flatMap_varList_map_var, List.mem_append]
                            have hwfD := hwf.2.2.2.2.2; rw [hl] at hwfD
                            cases hxl with
                            | inl h12 =>
                                cases h12 with
                                | inl hL =>
                                    exact Or.inl (Or.inl (var_kept_in_freshVarList sys.sym rl.rhs base leftArgs
                                      (fun u hu => hwfD.1 u (List.mem_append_left _ hu)) hxr hL))
                                | inr hLk =>
                                    exact Or.inl (Or.inr (var_kept_in_freshVarList sys.sym rl.rhs
                                      (base + leftArgs.length + rightArgs.length) lookArgs hwfD.2.1 hxr hLk))
                            | inr hR =>
                                exact Or.inr (var_kept_in_freshVarList sys.sym rl.rhs (base + leftArgs.length)
                                  rightArgs (fun u hu => hwfD.1 u (List.mem_append_right _ hu)) hxr hR)
                          . intro x hx
                            rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                              Term.varList_app, flatMap_varList_map_var, List.mem_append] at hx
                            have checkSlot : forall off us,
                                (forall u, Membership.mem us u -> Subterm rl.lhs.toTerm u) ->
                                Membership.mem (freshVarList sys.sym off us) x -> x.order <= sys.orderBound := by
                              intro off us hsub hm
                              match (mem_freshVarList_prop sys.sym off us x hm).2 with
                              | Exists.intro u (And.intro hu hord) =>
                                  rw [hord]; cases u with
                                  | var v =>
                                      exact hwf.2.2.2.2.1 v
                                        (hasVar_of_subterm (hsub (.var v) hu) (by simp [Term.hasVar]))
                                  | app c _ => exact sys.sym_order_le c
                            cases hx with
                            | inl h12 =>
                                cases h12 with
                                | inl hL =>
                                    exact checkSlot base leftArgs (fun u hu => by
                                      rw [hl, RuleLHS.toTerm]
                                      exact (strictSubterm_app_iff.mpr (Exists.intro u (And.intro
                                        (List.mem_append_left _ (List.mem_append_left _ hu))
                                        (Subterm.refl _)))).toSubterm) hL
                                | inr hLk =>
                                    exact checkSlot (base + leftArgs.length + rightArgs.length) lookArgs
                                      (fun v hv => by
                                        rw [hl, RuleLHS.toTerm]
                                        exact Subterm.trans
                                          (strictSubterm_app_iff.mpr (Exists.intro (.app lookRoot lookArgs)
                                            (And.intro (by simp) (Subterm.refl _)))).toSubterm
                                          (strictSubterm_app_iff.mpr (Exists.intro v
                                            (And.intro hv (Subterm.refl _)))).toSubterm) hLk
                            | inr hR =>
                                exact checkSlot (base + leftArgs.length) rightArgs (fun u hu => by
                                  rw [hl, RuleLHS.toTerm]
                                  exact (strictSubterm_app_iff.mpr (Exists.intro u (And.intro
                                    (List.mem_append_right _ hu) (Subterm.refl _)))).toSubterm) hR
                          . refine And.intro (fun u hu => ?_) (And.intro (fun v hv => ?_) ?_)
                            . cases List.mem_append.mp hu with
                              | inl hL => match List.mem_map.mp hL with
                                | Exists.intro x (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro x rfl)
                              | inr hR => match List.mem_map.mp hR with
                                | Exists.intro x (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro x rfl)
                            . match List.mem_map.mp hv with
                              | Exists.intro x (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro x rfl)
                            . intro u hu hle x hx hxr
                              have hxr0 : rl.rhs.hasVar x := by
                                unfold Term.hasVar at hxr |-
                                rw [encFlatRhs_varList sys _ _ rl.rhs hwf.2.1] at hxr; exact hxr
                              have hltBase := var_name_lt_freshVarBase rl x (Or.inr hxr0)
                              have checkHalf : forall off (us : List (Term Sigma OVar)),
                                  (forall w, Membership.mem us w -> Membership.mem (leftArgs ++ rightArgs) w) ->
                                  off >= base ->
                                  Membership.mem ((freshVarList sys.sym off us).map Term.var) u ->
                                  termOrder (flatOrdSym sys) u <= sys.sym.ord lookRoot -> False := by
                                intro off us hus hoff hum hule
                                match List.mem_map.mp hum with
                                | Exists.intro y (And.intro hy hyEq) =>
                                    subst hyEq
                                    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
                                    subst hx
                                    have hgen : forall off' (us' : List (Term Sigma OVar)),
                                        off' >= base ->
                                        Membership.mem (freshVarList sys.sym off' us') x ->
                                        Exists (fun u0 => Membership.mem us' u0 /\ u0 = .var x) := by
                                      intro off' us'; induction us' generalizing off' with
                                      | nil => intro _ h; cases h
                                      | cons w ws' ihw =>
                                          intro hoff' hm; dsimp only [freshVarList] at hm
                                          cases List.mem_cons.mp hm with
                                          | inl heq =>
                                              cases w with
                                              | var v =>
                                                  dsimp only at heq; subst heq
                                                  exact Exists.intro (.var x) (And.intro (List.mem_cons_self ..) rfl)
                                              | app _ _ =>
                                                  dsimp only at heq; subst heq
                                                  exact False.elim (Nat.not_lt_of_le hoff' hltBase)
                                          | inr htl =>
                                              match ihw (off' + 1) (Nat.le_trans hoff' (Nat.le_succ _)) htl with
                                              | Exists.intro u0 (And.intro hu0 hu0eq) =>
                                                  exact Exists.intro u0 (And.intro (List.mem_cons_of_mem w hu0) hu0eq)
                                    match hgen off us hoff hy with
                                    | Exists.intro u0 (And.intro hu0 hu0eq) =>
                                        have hwfD := hwf.2.2.2.2.2; rw [hl] at hwfD
                                        have hrg := hwfD.2.2 u0 (hus u0 hu0) (by rw [hu0eq]; exact hule)
                                        rw [hu0eq] at hrg; exact hrg x (by simp [Term.hasVar]) hxr0
                              cases List.mem_append.mp hu with
                              | inl huL =>
                                  exact False.elim (checkHalf base leftArgs (fun _ h => List.mem_append_left _ h)
                                    (Nat.le_refl base) huL hle)
                              | inr huR =>
                                  exact False.elim (checkHalf (base + leftArgs.length) rightArgs
                                    (fun _ h => List.mem_append_right _ h) (Nat.le_add_right _ _) huR hle)
                          . dsimp only [RuleLHS.isFlat]
                            rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
                              List.all_eq_true]
                            refine And.intro (And.intro
                              (fun u hu => by
                                match List.mem_map.mp hu with
                                | Exists.intro _ (And.intro _ h) => subst h; rfl)
                              (fun u hu => by
                                match List.mem_map.mp hu with
                                | Exists.intro _ (And.intro _ h) => subst h; rfl))
                              (fun u hu => by
                                match List.mem_map.mp hu with
                                | Exists.intro _ (And.intro _ h) => subst h; rfl)

/-- Flattened AOTPS `flatSys sys` constructed from an arbitrary AOTPS `sys` (`Theorem 16`). -/
def flatSys {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    AOTPS (FlatSym Sigma P sys) P where
  orderBound := sys.orderBound
  sym := flatOrdSym sys
  sym_order_le := fun s => sys.sym_order_le s.root
  rules := sys.rules.attach.flatMap (fun pr => flatRulesForRule sys pr.1 pr.2)
  rules_wf := fun rl' hrl' => by
    match List.mem_flatMap.mp hrl' with
    | Exists.intro pr (And.intro _ hm) => exact (flatRulesForRule_wf_and_flat sys pr.1 pr.2 rl' hm).1

/-- `flatSys sys` is always flat (`IsFlat (flatSys sys)`). -/
theorem flatSys_isFlat {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P) :
    IsFlat (flatSys sys) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hm) => exact (flatRulesForRule_wf_and_flat sys pr.1 pr.2 rl' hm).2

/-- `flatSys sys` preserves non-determinism (`IsNonDet sys -> IsNonDet (flatSys sys)`). -/
theorem flatSys_isNonDet {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (hnd : IsNonDet sys) : IsNonDet (flatSys sys) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hm) =>
      dsimp only [flatRulesForRule] at hm
      split at hm
      . match List.mem_map.mp hm with
        | Exists.intro _ (And.intro _ heq) => subst heq; exact hnd pr.1 pr.2
      . match List.mem_flatMap.mp hm with
        | Exists.intro _ (And.intro _ h1) =>
            match List.mem_flatMap.mp h1 with
            | Exists.intro _ (And.intro _ h2) =>
                match List.mem_flatMap.mp h2 with
                | Exists.intro _ (And.intro _ h3) =>
                    match List.mem_map.mp h3 with
                    | Exists.intro _ (And.intro _ heq) => subst heq; exact hnd pr.1 pr.2

/-- Exponential size bound on the rule count `(flatSys sys).rules.length` (`Theorem 16`):
    each rule generates at most `(2 ^ |sub(R)|) ^ (2 * maxSymbolRank sys + 1)` flat rules. -/
theorem flatSys_rules_bound {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (sys : AOTPS Sigma P) :
    (flatSys sys).rules.length <=
      sys.rules.length * (2 ^ (properLhsSubterms sys).length) ^ (2 * maxSymbolRank sys + 1) := by
  dsimp only [flatSys]; rw [flatMap_length]
  have hpool : (satAllSubsets (properLhsSubterms sys)).length = 2 ^ (properLhsSubterms sys).length :=
    satAllSubsets_length _
  have hcand : forall u : Term Sigma OVar,
      (flatCandsFor sys u).length <= 2 ^ (properLhsSubterms sys).length := fun u => by
    rw [<- hpool]; exact List.length_filter_le _ _
  have hprod : forall (us : List (Term Sigma OVar)),
      (listProd (us.map (flatCandsFor sys))).length <=
      (2 ^ (properLhsSubterms sys).length) ^ us.length := fun us => by
    have h1 := listProd_length_le (c := 2 ^ (properLhsSubterms sys).length)
      (us.map (flatCandsFor sys)) (fun xs hxs => by
        match List.mem_map.mp hxs with
        | Exists.intro u (And.intro _ heq) => rw [<- heq]; exact hcand u)
    rw [list_map_length] at h1; exact h1
  refine Nat.le_trans (sum_map_le_mul _ _ sys.rules.attach (fun pr _ => ?_))
    (by rw [List.length_attach]; exact Nat.le_refl _)
  have hwf := sys.rules_wf pr.1 pr.2
  dsimp only [flatRulesForRule]
  split
  next a args hl =>
      rw [list_map_length, List.length_attach]
      have hlen : args.length <= maxSymbolRank sys := by
        have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
        cases hwa with | app ha _ => rw [ha]; exact sym_rank_le_maxSymbolRank sys a
      have hexp : args.length <= 2 * maxSymbolRank sys + 1 :=
        Nat.le_trans hlen (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left _ _) (Nat.le_succ _))
      exact Nat.le_trans (hprod args) (Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) hexp)
  next a leftArgs lookRoot lookArgs rightArgs hl =>
      have hwa := hwf.1; rw [hl, RuleLHS.toTerm] at hwa
      cases hwa with
      | app ha hsub =>
          have hlook : lookArgs.length <= maxSymbolRank sys := by
            cases hsub (.app lookRoot lookArgs) (by simp) with
            | app hb _ => rw [hb]; exact sym_rank_le_maxSymbolRank sys lookRoot
          have hlr : leftArgs.length + rightArgs.length + 1 <= maxSymbolRank sys := by
            simp only [List.length_append, List.length_singleton] at ha
            rw [Nat.add_right_comm] at ha; rw [ha]; exact sym_rank_le_maxSymbolRank sys a
          let B := 2 ^ (properLhsSubterms sys).length
          rw [flatMap_length]
          refine Nat.le_trans (sum_map_le_mul _ (B ^ rightArgs.length * (B * B ^ lookArgs.length)) _
            (fun pL _ => ?_)) ?_
          . rw [flatMap_length]
            refine Nat.le_trans (sum_map_le_mul _ (B * B ^ lookArgs.length) _ (fun pR _ => ?_)) ?_
            . rw [flatMap_length]
              refine Nat.le_trans (sum_map_le_mul _ (B ^ lookArgs.length) _ (fun pK _ => ?_)) ?_
              . rw [list_map_length, List.length_attach]; exact hprod lookArgs
              . rw [List.length_attach]
                exact Nat.mul_le_mul (hcand (.app lookRoot lookArgs)) (Nat.le_refl _)
            . rw [List.length_attach]
              exact Nat.mul_le_mul (hprod rightArgs) (Nat.le_refl _)
          . rw [List.length_attach]
            have h1 := Nat.mul_le_mul (hprod leftArgs) (Nat.le_refl (B ^ rightArgs.length * (B * B ^ lookArgs.length)))
            have hpow1 : B ^ leftArgs.length * (B ^ rightArgs.length * (B * B ^ lookArgs.length)) =
                B ^ (leftArgs.length + rightArgs.length + 1 + lookArgs.length) := by
              have h0 : B * B ^ lookArgs.length = B ^ (1 + lookArgs.length) := by
                rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
              rw [h0, <- Nat.pow_add, <- Nat.pow_add,
                Nat.add_assoc (leftArgs.length + rightArgs.length) 1 lookArgs.length,
                Nat.add_assoc leftArgs.length rightArgs.length (1 + lookArgs.length)]
            rw [hpow1] at h1
            have hexp : leftArgs.length + rightArgs.length + 1 + lookArgs.length <=
                2 * maxSymbolRank sys + 1 := by
              rw [Nat.two_mul]
              exact Nat.le_trans (Nat.add_le_add hlr hlook) (Nat.le_succ _)
            exact Nat.le_trans h1 (Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) hexp)
