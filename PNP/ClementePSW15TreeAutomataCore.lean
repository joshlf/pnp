/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.BaudruDLMRT22RationallyAdditiveCore

/-!
# Ordered Tree-Pushdown Systems Core: Ordered Trees, Automata, and Rewriting (Clemente et al. 2015)

Self-contained zero-Mathlib core for:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Sections 2 and 3.

## Contents

1. **Finite Subset & Canonical Enumeration Utilities (`SetSub`, `SetEq`, `canonSet`, `listProd`):**
   - Duplicate-free canonical subset filtering over `FinAlpha`, exact subset/equality predicates,
     and Cartesian list products `listProd`.
2. **Ordered Ranked Alphabets, Variables, Terms, and Ground Trees (`OrdSym`, `OVar`, `OTerm`, `GTree`):**
   - Ordered symbols `OrdSym` with rank and order, order-indexed variables `OVar`, linearity
     `IsLinearTerm`, relative groundness `RelGround`, order-preserving substitutions
     `GroundSubstOn`, and well-arity ground trees `GTree`.
3. **Ordered Alternating Tree Automata & Run Trees (`AltTreeAutomaton`, `RunTree`, `SetStep`):**
   - Alternating transitions `ATATrans`, ordered alternating automata `AltTreeAutomaton`,
     set-extended transitions `SetStep`, run trees on terms with variables `ValidRunTree`,
     intersection semantics `hasRun_iff_forall_mem`, computable recognition `acceptsB`, run-tree
     restriction `restrictRunTree`, variable state collection `collectVarStates`, and finite
     canonical run-tree enumeration `enumRunTrees`.
4. **AOTPS Rules, Transition Semantics (`RedStar`), and Executable `Pre*`:**
   - Shallow and deep rules `RuleLHS` with the unified `leftArgs ++ [bnode] ++ rightArgs` child
     layout (matching `rank(root)` without off-by-one arity mismatch), the ordering condition on
     outer non-`r`-ground arguments, alternating step closure anchored onto `Huet80.RedStar`,
     distance-indexed backward reachability `IndPreStarN`, and computable `matchPattern` /
     `preStarFuel`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: List, Subset, and Finite Enumeration Utilities -/

/-- List-based subset inclusion `xs <= ys`. -/
def SetSub {alpha : Type} (xs ys : List alpha) : Prop :=
  forall a : alpha, Membership.mem xs a -> Membership.mem ys a

/-- List-based extensional set equality `xs = ys`. -/
def SetEq {alpha : Type} (xs ys : List alpha) : Prop :=
  forall a : alpha, Membership.mem xs a <-> Membership.mem ys a

/-- Reflexivity of `SetSub`. -/
theorem setSub_refl {alpha : Type} (xs : List alpha) : SetSub xs xs := fun _ h => h

/-- Transitivity of `SetSub`. -/
theorem setSub_trans {alpha : Type} {xs ys zs : List alpha}
    (h1 : SetSub xs ys) (h2 : SetSub ys zs) : SetSub xs zs :=
  fun a ha => h2 a (h1 a ha)

/-- The empty list is a subset of every list. -/
theorem setSub_nil {alpha : Type} (xs : List alpha) : SetSub [] xs := fun _ h => False.elim (List.not_mem_nil h)

/-- `SetSub` is preserved under appending on both sides. -/
theorem setSub_append {alpha : Type} {xs1 xs2 ys1 ys2 : List alpha}
    (h1 : SetSub xs1 ys1) (h2 : SetSub xs2 ys2) : SetSub (xs1 ++ xs2) (ys1 ++ ys2) := by
  intro a ha; cases List.mem_append.mp ha with
  | inl h => exact List.mem_append_left ys2 (h1 a h)
  | inr h => exact List.mem_append_right ys1 (h2 a h)

/-- Reflexivity of `SetEq`. -/
theorem setEq_refl {alpha : Type} (xs : List alpha) : SetEq xs xs := fun _ => Iff.rfl

/-- Symmetry of `SetEq`. -/
theorem setEq_symm {alpha : Type} {xs ys : List alpha} (h : SetEq xs ys) : SetEq ys xs := fun a => (h a).symm

/-- Transitivity of `SetEq`. -/
theorem setEq_trans {alpha : Type} {xs ys zs : List alpha} (h1 : SetEq xs ys) (h2 : SetEq ys zs) : SetEq xs zs :=
  fun a => (h1 a).trans (h2 a)

/-- `SetEq` implies `SetSub` in the forward direction. -/
theorem setSub_of_setEq {alpha : Type} {xs ys : List alpha} (h : SetEq xs ys) : SetSub xs ys :=
  fun a ha => (h a).mp ha

/-- Mutual `SetSub` gives `SetEq`. -/
theorem setEq_of_setSub {alpha : Type} {xs ys : List alpha} (h1 : SetSub xs ys) (h2 : SetSub ys xs) : SetEq xs ys :=
  fun a => Iff.intro (h1 a) (h2 a)

/-- `List.filter` preserves `List.Nodup`. -/
theorem nodup_filter_list {alpha : Type} {p : alpha -> Bool} :
    forall {xs : List alpha}, xs.Nodup -> (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hcons := List.nodup_cons.mp hnd; have ih := nodup_filter_list (p := p) hcons.2
      cases hp : p x with
      | false => rw [List.filter_cons_of_neg (by simp [hp])]; exact ih
      | true =>
          rw [List.filter_cons_of_pos (by simp [hp])]
          exact List.nodup_cons.mpr (And.intro (fun hm => hcons.1 (List.mem_filter.mp hm).1) ih)

/-- Canonical duplicate-free representation of a subset of a finite alphabet `alpha`. -/
def canonSet {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (xs : List alpha) : List alpha :=
  (FinAlpha.univ : List alpha).filter (fun a => xs.contains a)

/-- Membership in `canonSet xs` coincides with membership in `xs`. -/
theorem mem_canonSet_iff {alpha : Type} [FinAlpha alpha] [DecidableEq alpha]
    (xs : List alpha) (a : alpha) : Membership.mem (canonSet xs) a <-> Membership.mem xs a := by
  unfold canonSet; rw [List.mem_filter]; constructor
  . intro h; exact List.contains_iff_mem.mp (by simpa using h.2)
  . intro h; exact And.intro (FinAlpha.mem_univ a) (List.contains_iff_mem.mpr h)

/-- `canonSet xs` is extensionally equal to `xs`. -/
theorem setEq_canonSet {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (xs : List alpha) :
    SetEq (canonSet xs) xs :=
  fun a => mem_canonSet_iff xs a

/-- `canonSet xs` is always duplicate-free. -/
theorem nodup_canonSet {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (xs : List alpha) :
    (canonSet xs).Nodup :=
  nodup_filter_list FinAlpha.nodup_univ

/-- `canonSet` is extensionally invariant under `SetEq`. -/
theorem canonSet_eq_of_setEq {alpha : Type} [FinAlpha alpha] [DecidableEq alpha]
    {xs ys : List alpha} (h : SetEq xs ys) : canonSet xs = canonSet ys := by
  unfold canonSet; refine List.filter_congr (fun a _ => ?_)
  cases hxs : xs.contains a <;> cases hys : ys.contains a
  . rfl
  . have hct : xs.contains a = true :=
      List.contains_iff_mem.mpr ((h a).mpr (List.contains_iff_mem.mp hys))
    rw [hxs] at hct; cases hct
  . have hct : ys.contains a = true :=
      List.contains_iff_mem.mpr ((h a).mp (List.contains_iff_mem.mp hxs))
    rw [hys] at hct; cases hct
  . rfl

/-- `canonSet` is idempotent. -/
theorem canonSet_idem {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (xs : List alpha) :
    canonSet (canonSet xs) = canonSet xs :=
  canonSet_eq_of_setEq (setEq_canonSet xs)

/-- Filtering any list by constant `false` yields `[]`. -/
private theorem filter_false_nil {alpha : Type} : forall xs : List alpha, xs.filter (fun _ => false) = []
  | [] => rfl
  | _ :: xs => by simp only [List.filter_cons, Bool.false_eq_true, ite_false]; exact filter_false_nil xs

/-- `canonSet []` is `[]`. -/
theorem canonSet_nil {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] : canonSet ([] : List alpha) = [] := by
  unfold canonSet; exact filter_false_nil FinAlpha.univ

/-- Length of `canonSet xs` is bounded by `FinAlpha.univ.length`. -/
theorem canonSet_length_le {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] (xs : List alpha) :
    (canonSet xs).length <= (FinAlpha.univ : List alpha).length :=
  List.length_filter_le _ _

/-- Computable subset test `xs <= ys`. -/
def setSubB {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) : Bool := xs.all (fun a => ys.contains a)

/-- `setSubB xs ys = true` iff `SetSub xs ys`. -/
theorem setSubB_eq_true_iff {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) :
    setSubB xs ys = true <-> SetSub xs ys := by
  unfold setSubB SetSub; rw [List.all_eq_true]; constructor
  . intro h a ha; exact List.contains_iff_mem.mp (by simpa using h a ha)
  . intro h a ha; simpa using List.contains_iff_mem.mpr (h a ha)

/-- Cartesian product of a list of candidate lists. -/
def listProd {alpha : Type} : List (List alpha) -> List (List alpha)
  | [] => [[]]
  | xs :: xss => let tails := listProd xss; xs.flatMap (fun x => tails.map (fun tl => x :: tl))

/-- Length of `listProd xss` equals the product of lengths of component lists. -/
theorem listProd_length {alpha : Type} :
    forall xss : List (List alpha), (listProd xss).length = (xss.map List.length).prod
  | [] => rfl
  | xs :: xss => by
      simp only [listProd, List.map_cons, List.prod_cons]
      have hlen : forall ys : List alpha,
          (ys.flatMap (fun x => (listProd xss).map (fun tl => x :: tl))).length =
            ys.length * (listProd xss).length := by
        intro ys; induction ys with
        | nil => simp
        | cons _ _ ihy =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihy]
            rw [Nat.add_one_mul, Nat.add_comm (listProd xss).length _]
      rw [hlen xs, listProd_length xss]

/-- Membership characterization for `listProd xss`. -/
theorem mem_listProd_iff {alpha : Type} : forall (xss : List (List alpha)) (ys : List alpha),
      Membership.mem (listProd xss) ys <-> ListRel Membership.mem xss ys
  | [], [] => by simp [listProd, ListRel.nil]
  | [], _ :: _ => by
      simp only [listProd, List.mem_singleton]; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | _ :: _, [] => by
      simp only [listProd, List.mem_flatMap, List.mem_map]
      exact Iff.intro (fun h => by
        match h with | Exists.intro _ (And.intro _ (Exists.intro _ (And.intro _ h))) => cases h) (fun h => by cases h)
  | _ :: _, _ :: _ => by
      simp only [listProd, List.mem_flatMap, List.mem_map]; constructor
      . intro h; match h with
        | Exists.intro _ (And.intro hxs (Exists.intro _ (And.intro htl heq))) =>
          cases heq; exact ListRel.cons hxs ((mem_listProd_iff _ _).mp htl)
      . intro h; cases h with
        | cons hy htl =>
            exact Exists.intro _ (And.intro hy (Exists.intro _ (And.intro ((mem_listProd_iff _ _).mpr htl) rfl)))

/-- Maximum element of a list of natural numbers (`0` on empty list). -/
def listMax : List Nat -> Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

/-- Every element of `xs` is at most `listMax xs`. -/
theorem mem_le_listMax : forall {xs : List Nat} {x : Nat}, Membership.mem xs x -> x <= listMax xs
  | [], _, h => False.elim (List.not_mem_nil h)
  | _ :: _, _, h => by
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact Nat.le_max_left _ _
      | inr hmem => exact Nat.le_trans (mem_le_listMax hmem) (Nat.le_max_right _ _)

/-- Helper extracting a parallel witness list from a pointwise existential over `xs`. -/
theorem exists_witnessList {alpha beta : Type} {R : alpha -> beta -> Prop} {xs : List alpha}
    (h : forall a, Membership.mem xs a -> Exists (fun b => R a b)) :
    Exists (fun ys : List beta => ListRel R xs ys) := by
  induction xs with
  | nil => exact Exists.intro [] ListRel.nil
  | cons x xs ih =>
      match h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem x ha)) with
      | Exists.intro y hy, Exists.intro ys hys => exact Exists.intro (y :: ys) (ListRel.cons hy hys)

/-- If `ListRel R xs ys` and `a` is in `xs`, some `b` in `ys` satisfies `R a b`. -/
theorem listRel_mem_left {alpha beta : Type} {R : alpha -> beta -> Prop} :
    forall {xs : List alpha} {ys : List beta}, ListRel R xs ys ->
      forall {a : alpha}, Membership.mem xs a -> Exists (fun b => Membership.mem ys b /\ R a b)
  | [], [], _, _, ha => False.elim (List.not_mem_nil ha)
  | _ :: _, _ :: _, hrel, _, ha => by
      cases hrel with
      | cons hxy hrest =>
          cases List.mem_cons.mp ha with
          | inl heq => subst heq; exact Exists.intro _ (And.intro (List.mem_cons_self ..) hxy)
          | inr htail =>
              match listRel_mem_left hrest htail with
              | Exists.intro b (And.intro hbmem hrb) =>
                  exact Exists.intro b (And.intro (List.mem_cons_of_mem _ hbmem) hrb)

/-- Symmetric witness extraction from `ListRel R xs ys` given membership in `ys`. -/
theorem listRel_mem_right {alpha beta : Type} {R : alpha -> beta -> Prop} :
    forall {xs : List alpha} {ys : List beta}, ListRel R xs ys ->
      forall {b : beta}, Membership.mem ys b -> Exists (fun a => Membership.mem xs a /\ R a b)
  | [], [], _, _, hb => False.elim (List.not_mem_nil hb)
  | _ :: _, _ :: _, hrel, _, hb => by
      cases hrel with
      | cons hxy hrest =>
          cases List.mem_cons.mp hb with
          | inl heq => subst heq; exact Exists.intro _ (And.intro (List.mem_cons_self ..) hxy)
          | inr htail =>
              match listRel_mem_right hrest htail with
              | Exists.intro a (And.intro hamem hrb) =>
                  exact Exists.intro a (And.intro (List.mem_cons_of_mem _ hamem) hrb)

/-! ## Section 2: Ordered Ranked Alphabets, Variables, Terms, and Ground Trees -/

/-- An ordered ranked alphabet signature `(Sigma, rank, ord)`. -/
structure OrdSym (Sigma : Type) where
  -- Rank (arity) of each symbol.
  rank : Sigma -> Nat
  -- Order of each symbol.
  ord : Sigma -> Nat

/-- Order-indexed variables: `order` determines the tree order, `name` distinguishes variables. -/
structure OVar where
  -- Order of trees that may substitute for this variable.
  order : Nat
  -- Disambiguating identifier within the order.
  name : Nat
  deriving DecidableEq, Repr

/-- Order of a `(Sigma U V)`-term, determined by its root symbol or variable order. -/
def termOrder {Sigma : Type} (sym : OrdSym Sigma) : Term Sigma OVar -> Nat
  | .var x => x.order
  | .app a _ => sym.ord a

/-- A term is linear if every variable appears at most once in its variable list. -/
def IsLinearTerm {F V : Type} (t : Term F V) : Prop := t.varList.Nodup

/-- Splitting `Nodup` across `append` into left and right `Nodup`. -/
theorem nodup_append_left_right {alpha : Type} :
    forall {xs ys : List alpha}, (xs ++ ys).Nodup -> xs.Nodup /\ ys.Nodup
  | [], ys, h => And.intro List.nodup_nil h
  | _ :: _, _, h => by
      have hcons := List.nodup_cons.mp h; have ih := nodup_append_left_right hcons.2; exact And.intro
        (List.nodup_cons.mpr (And.intro (fun hx => hcons.1 (List.mem_append_left _ hx)) ih.1))
        ih.2

/-- Variable occurrence inside `Term.app a ts` reduces to occurrence in a child `u in ts`. -/
private theorem app_hasVar_of_mem {F V : Type} {a : F} {ts : List (Term F V)} {u : Term F V}
    {x : V} (hu : Membership.mem ts u) (hx : u.hasVar x) : (Term.app a ts).hasVar x := by
  simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]; exact Exists.intro u (And.intro hu hx)

/-- Every subterm of a linear term is linear. -/
theorem isLinearTerm_of_subterm {F V : Type} {s t : Term F V}
    (hlin : IsLinearTerm s) (hsub : Subterm s t) : IsLinearTerm t := by
  match hsub with
  | Exists.intro c hc =>
      subst hc
      induction c with
      | hole => exact hlin
      | app _ _ _ _ ih =>
          refine ih (by
            unfold IsLinearTerm at hlin; unfold IsLinearTerm
            simp only [Ctx.fill, Term.varList_app, List.flatMap_append, List.flatMap_cons] at hlin
            exact (nodup_append_left_right (nodup_append_left_right hlin).2).1) (Exists.intro _ rfl)

/-- A term `u` is `r`-ground if no variable occurring in `u` occurs in `r`. -/
def RelGround {Sigma : Type} (u r : Term Sigma OVar) : Prop := forall x : OVar, u.hasVar x -> Not (r.hasVar x)

/-- Computable decision procedure for `RelGround u r`. -/
def relGroundB {Sigma : Type} (u r : Term Sigma OVar) : Bool := u.varList.all (fun x => !(r.varList.contains x))

/-- `relGroundB u r = true` iff `RelGround u r`. -/
theorem relGroundB_eq_true_iff {Sigma : Type} (u r : Term Sigma OVar) :
    relGroundB u r = true <-> RelGround u r := by
  unfold relGroundB RelGround Term.hasVar; rw [List.all_eq_true]; constructor
  . intro h x hx hxr
    have hn : (!(r.varList.contains x)) = true := h x hx
    have hct : r.varList.contains x = true := List.contains_iff_mem.mpr hxr; rw [hct] at hn; cases hn
  . intro h x hx
    cases hct : r.varList.contains x with
    | false => rfl
    | true => exact False.elim (h x hx (List.contains_iff_mem.mp hct))

/-- Every ground term is `r`-ground for every `r`. -/
theorem relGround_of_ground {Sigma : Type} {u r : Term Sigma OVar} (hg : u.Ground) : RelGround u r := by
  intro x hx; unfold Term.hasVar at hx; rw [hg] at hx; exact False.elim (List.not_mem_nil hx)

/-- `RelGround` is preserved by subterms. -/
theorem relGround_of_subterm {Sigma : Type} {u v r : Term Sigma OVar}
    (hg : RelGround u r) (hsub : Subterm u v) : RelGround v r := by
  intro x hxv; apply hg x
  match hsub with
  | Exists.intro c hc =>
      subst hc; clear hg
      induction c with
      | hole => exact hxv
      | app _ _ _ _ ih =>
          simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.mem_flatMap]
          exact Exists.intro _ (And.intro (by simp) (ih (Exists.intro _ rfl)))

/-- List of all subterms of `t` (root first). -/
def termSubterms {Sigma : Type} : Term Sigma OVar -> List (Term Sigma OVar)
  | .var x => [.var x]
  | .app a ts => .app a ts :: ts.flatMap termSubterms

/-- Every element of `termSubterms s` is a subterm of `s`, and conversely. -/
theorem mem_termSubterms_iff_subterm {Sigma : Type} (s t : Term Sigma OVar) :
    Membership.mem (termSubterms s) t <-> Subterm s t := by
  induction s using Term.ind with
  | hvar x =>
      simp only [termSubterms, List.mem_singleton]; constructor
      . intro h; subst h; exact Subterm.refl _
      . intro h; cases subterm_iff_eq_or_strict.mp h with
        | inl heq => exact heq.symm
        | inr hst => exact False.elim (not_strictSubterm_var x t hst)
  | happ a ts ih =>
      simp only [termSubterms, List.mem_cons, List.mem_flatMap]; constructor
      . intro h; cases h with
        | inl h => subst h; exact Subterm.refl _
        | inr h => match h with
          | Exists.intro u (And.intro hu htu) =>
              exact (strictSubterm_app_iff.mpr (Exists.intro u (And.intro hu ((ih u hu).mp htu)))).toSubterm
      . intro h; cases subterm_iff_eq_or_strict.mp h with
        | inl heq => exact Or.inl heq.symm
        | inr hst => match strictSubterm_app_iff.mp hst with
          | Exists.intro u (And.intro hu hsub) => exact Or.inr (Exists.intro u (And.intro hu ((ih u hu).mpr hsub)))

/-- A substitution respects order, arity, and groundness on variables satisfying `dom`. -/
def GroundSubstOn {Sigma : Type} (sym : OrdSym Sigma) (dom : OVar -> Prop) (sigma : Subst Sigma OVar) : Prop :=
  forall x : OVar, dom x -> (sigma x).WellArity sym.rank /\ termOrder sym (sigma x) = x.order /\ (sigma x).Ground

/-- Everywhere-defined ground order-preserving substitution. -/
abbrev GroundSubst {Sigma : Type} (sym : OrdSym Sigma) (sigma : Subst Sigma OVar) : Prop :=
  GroundSubstOn sym (fun _ => True) sigma

/-- Domain weakening for `GroundSubstOn`. -/
theorem GroundSubstOn.mono {Sigma : Type} {sym : OrdSym Sigma} {dom1 dom2 : OVar -> Prop} {sigma : Subst Sigma OVar}
    (himp : forall x : OVar, dom1 x -> dom2 x)
    (hs : GroundSubstOn sym dom2 sigma) : GroundSubstOn sym dom1 sigma :=
  fun x hx => hs x (himp x hx)

/-- `GroundSubstOn` preserves `termOrder` whenever all occurring variables lie in `dom`. -/
theorem termOrder_subst_on {Sigma : Type} (sym : OrdSym Sigma) {dom : OVar -> Prop}
    {sigma : Subst Sigma OVar} (hs : GroundSubstOn sym dom sigma) :
    forall t : Term Sigma OVar, (forall x, t.hasVar x -> dom x) -> termOrder sym (t.subst sigma) = termOrder sym t
  | .var x, hdom => by
      simp only [Term.subst_var, termOrder]; exact (hs x (hdom x (by simp [Term.hasVar]))).2.1
  | .app a ts, _ => by simp only [Term.subst_app, termOrder]

/-- Ordered term carrying a well-arity invariant. -/
structure OTerm {Sigma : Type} (sym : OrdSym Sigma) where
  -- Underlying first-order term over `Sigma` and `OVar`.
  term : Term Sigma OVar
  -- Arity well-formedness with respect to `sym.rank`.
  wellArity : term.WellArity sym.rank

/-- Order of an `OTerm`. -/
def OTerm.order {Sigma : Type} {sym : OrdSym Sigma} (t : OTerm sym) : Nat := termOrder sym t.term

/-- Ground `Sigma`-tree: well-arity and variable-free. -/
structure GTree {Sigma : Type} (sym : OrdSym Sigma) where
  -- Underlying first-order term.
  term : Term Sigma OVar
  -- Arity well-formedness with respect to `sym.rank`.
  wellArity : term.WellArity sym.rank
  -- Groundness (contains no variables).
  ground : term.Ground

/-- Extensionality for `GTree`. -/
theorem GTree.ext {Sigma : Type} {sym : OrdSym Sigma} {s t : GTree sym} (h : s.term = t.term) : s = t := by
  cases s; cases t; simp only at h; subst h; rfl

instance instDecidableEqGTree {Sigma : Type} {sym : OrdSym Sigma} [DecidableEq Sigma] :
    DecidableEq (GTree sym) :=
  fun s t =>
    match inferInstanceAs (Decidable (s.term = t.term)) with
    | isTrue h => isTrue (GTree.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg GTree.term heq))

/-- Order of a ground tree. -/
def GTree.order {Sigma : Type} {sym : OrdSym Sigma} (t : GTree sym) : Nat := termOrder sym t.term

/-- Embedding of `GTree` into `OTerm`. -/
def GTree.toOTerm {Sigma : Type} {sym : OrdSym Sigma} (t : GTree sym) : OTerm sym :=
  { term := t.term, wellArity := t.wellArity }

/-- Construct a `GTree` node from a symbol and arity-matching list of child ground trees. -/
def GTree.mkApp {Sigma : Type} (sym : OrdSym Sigma) (a : Sigma) (ts : List (GTree sym))
    (hlen : ts.length = sym.rank a) : GTree sym where
  term := .app a (ts.map GTree.term)
  wellArity := Term.WellArity.app (by simp [hlen]) (fun u hu => by
    rw [List.mem_map] at hu; match hu with | Exists.intro c (And.intro _ hc) => subst hc; exact c.wellArity)
  ground := by
    unfold Term.Ground; simp only [Term.varList_app, List.flatMap_eq_nil_iff]
    intro u hu; rw [List.mem_map] at hu; match hu with | Exists.intro c (And.intro _ hc) => subst hc; exact c.ground

/-- Order of `GTree.mkApp` equals `sym.ord a`. -/
theorem GTree.order_mkApp {Sigma : Type} (sym : OrdSym Sigma) (a : Sigma) (ts : List (GTree sym))
    (hlen : ts.length = sym.rank a) :
    (GTree.mkApp sym a ts hlen).order = sym.ord a := rfl

/-- Helper projecting `GTree.term` across `ListRel (fun u g => g.term = u)`. -/
theorem map_term_of_listRel {Sigma : Type} {sym : OrdSym Sigma} :
    forall {us : List (Term Sigma OVar)} {gs : List (GTree sym)},
      ListRel (fun u g => g.term = u) us gs -> gs.map GTree.term = us
  | [], [], _ => rfl
  | _ :: _, _ :: _, hrel => by
      cases hrel with
      | cons hx hrest => simp [hx, map_term_of_listRel hrest]

/-- Groundness excludes variable roots and decomposes any `GTree` into a root symbol and children. -/
theorem GTree.cases_app {Sigma : Type} {sym : OrdSym Sigma} (t : GTree sym) :
    Exists (fun a : Sigma => Exists (fun ts : List (GTree sym) =>
      Exists (fun hlen : ts.length = sym.rank a => t = GTree.mkApp sym a ts hlen))) := by
  cases t with | mk tm hwa hg =>
  cases tm with
  | var _ => unfold Term.Ground at hg; simp at hg
  | app a us =>
      cases hwa with
      | app hlen hus =>
          have hchild : forall u : Term Sigma OVar, Membership.mem us u ->
              Exists (fun g : GTree sym => g.term = u) := by
            intro u hu
            have hgu : u.Ground := by
              unfold Term.Ground at hg; simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hg; exact hg u hu
            exact Exists.intro { term := u, wellArity := hus u hu, ground := hgu } rfl
          match exists_witnessList hchild with
          | Exists.intro gs hgs =>
              have hmap := map_term_of_listRel hgs
              have hglen : gs.length = sym.rank a := by rw [<- List.length_map GTree.term, hmap, hlen]
              exact Exists.intro a (Exists.intro gs (Exists.intro hglen (GTree.ext (by simp [GTree.mkApp, hmap]))))

/-- Structural induction principle for `GTree`. -/
theorem GTree.ind {Sigma : Type} {sym : OrdSym Sigma} {P : GTree sym -> Prop}
    (happ : forall (a : Sigma) (ts : List (GTree sym)) (hlen : ts.length = sym.rank a),
      (forall c, Membership.mem ts c -> P c) -> P (GTree.mkApp sym a ts hlen)) :
    forall t : GTree sym, P t := by
  intro t
  have hrec : forall s : Term Sigma OVar, forall hwa : s.WellArity sym.rank,
      forall hg : s.Ground, P { term := s, wellArity := hwa, ground := hg } := by
    intro s; induction s using Term.ind with
    | hvar _ => intro _ hg; unfold Term.Ground at hg; simp at hg
    | happ a us ih =>
        intro hwa hg; cases hwa with
        | app hlen hus =>
            have hchild : forall u : Term Sigma OVar, Membership.mem us u ->
                Exists (fun g : GTree sym => g.term = u /\ P g) := by
              intro u hu
              have hgu : u.Ground := by
                unfold Term.Ground at hg; simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hg; exact hg u hu
              exact Exists.intro { term := u, wellArity := hus u hu, ground := hgu }
                (And.intro rfl (ih u hu (hus u hu) hgu))
            match exists_witnessList hchild with
            | Exists.intro gs hgs =>
                have hmap : gs.map GTree.term = us := map_term_of_listRel (by
                  clear hlen hus ih hchild hg; induction hgs with
                  | nil => exact ListRel.nil | cons h _ ih2 => exact ListRel.cons h.1 ih2)
                have hglen : gs.length = sym.rank a := by rw [<- List.length_map GTree.term, hmap, hlen]
                have hPgs : forall c : GTree sym, Membership.mem gs c -> P c := by
                  intro c hc; clear hlen hus ih hchild hg hmap hglen; induction hgs with
                  | nil => cases hc
                  | cons hy _ ih2 =>
                      cases List.mem_cons.mp hc with | inl heq => subst heq; exact hy.2 | inr ht => exact ih2 ht
                have heq : (GTree.mk (Term.app a us) (Term.WellArity.app hlen hus) hg : GTree sym) =
                    GTree.mkApp sym a gs hglen := GTree.ext (by simp [GTree.mkApp, hmap])
                rw [heq]; exact happ a gs hglen hPgs
  exact hrec t.term t.wellArity t.ground

/-- Applying a `GroundSubstOn` covering `u`'s variables produces a `GTree`. -/
def OTerm.substGTreeOn {Sigma : Type} {sym : OrdSym Sigma} (u : OTerm sym)
    (sigma : Subst Sigma OVar) (hs : GroundSubstOn sym u.term.hasVar sigma) : GTree sym where
  term := u.term.subst sigma
  wellArity := Term.subst_wellArity u.wellArity (fun x hx => (hs x hx).1)
  ground := Term.ground_subst (fun x hx => (hs x hx).2.2)

/-- Order of `OTerm.substGTreeOn` equals `u.order`. -/
theorem OTerm.substGTreeOn_order {Sigma : Type} {sym : OrdSym Sigma} (u : OTerm sym)
    (sigma : Subst Sigma OVar) (hs : GroundSubstOn sym u.term.hasVar sigma) :
    (u.substGTreeOn sigma hs).order = u.order :=
  termOrder_subst_on sym hs u.term (fun _ h => h)

/-! ## Section 3: Ordered Alternating Tree Automata and Run Trees -/

/-- A single alternating tree-automaton transition `state --sym--> children`. -/
structure ATATrans (Sigma Q : Type) where
  -- Source automaton state.
  state : Q
  -- Input ranked symbol read at the node.
  sym : Sigma
  -- Target state sets, one list per child of `sym`.
  children : List (List Q)
  deriving DecidableEq, Repr

/-- An ordered alternating tree automaton over `(Sigma, sym)` with states in `Q`. -/
structure AltTreeAutomaton {Sigma : Type} (sym : OrdSym Sigma) (Q : Type) where
  -- Assigned order of each automaton state.
  stateOrd : Q -> Nat
  -- Finite list of alternating transitions.
  trans : List (ATATrans Sigma Q)
  -- Every transition's child list matches `sym.rank`.
  trans_arity : forall tr : ATATrans Sigma Q, Membership.mem trans tr -> tr.children.length = sym.rank tr.sym
  -- Every transition reads only symbols of order matching its source state.
  trans_ordered : forall tr : ATATrans Sigma Q, Membership.mem trans tr -> stateOrd tr.state = sym.ord tr.sym

/-- Set-extended alternating transition `P --a--> Ps` (`Preliminaries`). -/
def SetStep {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (P : List Q) (a : Sigma) (Ps : List (List Q)) : Prop :=
  Ps.length = sym.rank a /\
  Exists (fun chosen : List (ATATrans Sigma Q) =>
    ListRel (fun p tr => Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) P chosen /\
    forall j : Nat, j < sym.rank a -> SetEq (Ps.getD j []) (chosen.flatMap (fun tr => tr.children.getD j [])))

/-- Empty state set transitions trivially on every symbol with empty child sets. -/
theorem setStep_nil {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (a : Sigma) :
    SetStep A [] a (List.replicate (sym.rank a) []) := by
  refine And.intro (List.length_replicate ..) (Exists.intro [] (And.intro ListRel.nil ?_))
  intro j hj
  have hget : (List.replicate (sym.rank a) ([] : List Q)).getD j [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hj]
  rw [hget]; exact setEq_refl []

/-- A single transition `tr` in `A.trans` induces `SetStep A [tr.state] tr.sym tr.children`. -/
theorem setStep_singleton {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) {tr : ATATrans Sigma Q} (htr : Membership.mem A.trans tr) :
    SetStep A [tr.state] tr.sym tr.children := by
  refine And.intro (A.trans_arity tr htr) (Exists.intro [tr] (And.intro
    (ListRel.cons (And.intro htr (And.intro rfl rfl)) ListRel.nil) ?_))
  intro j _; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact setEq_refl _

/-- Every state in `P` participating in `SetStep A P a Ps` has order `sym.ord a`. -/
theorem setStep_stateOrd {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P : List Q} {a : Sigma} {Ps : List (List Q)}
    (hstep : SetStep A P a Ps) :
    forall p : Q, Membership.mem P p -> A.stateOrd p = sym.ord a := by
  match hstep with
  | And.intro _ (Exists.intro chosen (And.intro hrel _)) =>
    intro p hp
    match listRel_mem_left hrel hp with
    | Exists.intro tr (And.intro _ (And.intro htr (And.intro hst hsym))) =>
        rw [<- hst, <- hsym]; exact A.trans_ordered tr htr

/-- `SetStep` is invariant under replacing `Ps` by extensionally equal child state sets. -/
theorem setStep_congr_children {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P : List Q} {a : Sigma} {Ps Ps' : List (List Q)}
    (hstep : SetStep A P a Ps) (hlen : Ps'.length = Ps.length)
    (heq : forall j : Nat, j < sym.rank a -> SetEq (Ps'.getD j []) (Ps.getD j [])) :
    SetStep A P a Ps' := by
  match hstep with
  | And.intro hPlen (Exists.intro chosen (And.intro hrel hsets)) =>
      exact And.intro (hlen.trans hPlen)
        (Exists.intro chosen (And.intro hrel (fun j hj => setEq_trans (heq j hj) (hsets j hj))))

/-- Run tree carrying a set of automaton states at each node. -/
inductive RunTree (Q : Type) : Type where
  -- Leaf run tree labeling a variable occurrence.
  | leaf (states : List Q) : RunTree Q
  -- Internal run tree labeling a function application node and its children.
  | node (states : List Q) (children : List (RunTree Q)) : RunTree Q

/-- Root state set of a `RunTree`. -/
def RunTree.root {Q : Type} : RunTree Q -> List Q
  | .leaf S => S
  | .node S _ => S

/-- Validity of a `RunTree` on a `(Sigma U V)`-term:
    (i) internal nodes satisfy `SetStep`, (ii) variable leaves match variable order. -/
def ValidRunTree {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) : RunTree Q -> Term Sigma OVar -> Prop
  | .leaf S, .var x => forall q : Q, Membership.mem S q -> A.stateOrd q = x.order
  | .node S rs, .app a ts =>
      ts.length = sym.rank a /\ rs.length = ts.length /\
      SetStep A S a (rs.map RunTree.root) /\ ValidRunTreeList A rs ts
  | _, _ => False
where
  -- Pointwise validity across child run trees and child subterms.
  ValidRunTreeList {Sigma Q : Type} {sym : OrdSym Sigma}
      (A : AltTreeAutomaton sym Q) : List (RunTree Q) -> List (Term Sigma OVar) -> Prop
    | [], [] => True
    | r :: rs, t :: ts => ValidRunTree A r t /\ ValidRunTreeList A rs ts
    | _, _ => False

/-- `ValidRunTreeList` is equivalent to `ListRel (ValidRunTree A)`. -/
theorem validRunTreeList_iff_listRel {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (rs : List (RunTree Q)) (ts : List (Term Sigma OVar)),
      ValidRunTree.ValidRunTreeList A rs ts <-> ListRel (ValidRunTree A) rs ts
  | [], [] => Iff.intro (fun _ => ListRel.nil) (fun _ => True.intro)
  | [], _ :: _ => Iff.intro (fun h => False.elim h) (fun h => by cases h)
  | _ :: _, [] => Iff.intro (fun h => False.elim h) (fun h => by cases h)
  | r :: rs, t :: ts => by
      simp only [ValidRunTree.ValidRunTreeList]; constructor
      . intro h; exact ListRel.cons h.1 ((validRunTreeList_iff_listRel A rs ts).mp h.2)
      . intro h; cases h with
        | cons hr hrest => exact And.intro hr ((validRunTreeList_iff_listRel A rs ts).mpr hrest)

/-- Simplification equation for `ValidRunTree` on variable leaves. -/
theorem validRunTree_var_iff {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (S : List Q) (x : OVar) :
    ValidRunTree A (.leaf S) (.var x) <-> forall q : Q, Membership.mem S q -> A.stateOrd q = x.order := Iff.rfl

/-- Simplification equation for `ValidRunTree` on function application nodes. -/
theorem validRunTree_app_iff {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (S : List Q) (rs : List (RunTree Q))
    (a : Sigma) (ts : List (Term Sigma OVar)) :
    ValidRunTree A (.node S rs) (.app a ts) <->
      (ts.length = sym.rank a /\ rs.length = ts.length /\
        SetStep A S a (rs.map RunTree.root) /\ ListRel (ValidRunTree A) rs ts) := by
  simp only [ValidRunTree, validRunTreeList_iff_listRel]

/-- Existence of a valid run tree from root state set `P` on `t`. -/
def HasRun {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (P : List Q) (t : Term Sigma OVar) : Prop :=
  Exists (fun rt : RunTree Q => rt.root = P /\ ValidRunTree A rt t)

/-- Language of ground trees accepted from state set `P`. -/
def LangState {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (P : List Q) (t : GTree sym) : Prop :=
  HasRun A P t.term

/-- Language of configurations accepted by `A` from control locations `Ps`. -/
def LangConfig {Sigma Q P : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (embed : P -> Q) (Ps : List P)
    (c : Prod P (GTree sym)) : Prop :=
  Membership.mem Ps c.1 /\ LangState A [embed c.1] c.2

/-- Every state at the root of a valid run tree on `t` has order matching `termOrder sym t`. -/
theorem validRunTree_root_ord {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {rt : RunTree Q} {t : Term Sigma OVar}
    (hval : ValidRunTree A rt t) :
    forall q : Q, Membership.mem rt.root q -> A.stateOrd q = termOrder sym t := by
  cases rt with
  | leaf S => cases t with | var _ => exact hval | app _ _ => exact False.elim hval
  | node S rs =>
      cases t with
      | var _ => exact False.elim hval
      | app a ts =>
          match (validRunTree_app_iff A S rs a ts).mp hval with
          | And.intro _ (And.intro _ (And.intro hstep _)) => exact setStep_stateOrd hstep

/-- Corollary for `HasRun`: all states in `P` share the order of `t`. -/
theorem hasRun_root_ord {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P : List Q} {t : Term Sigma OVar}
    (hrun : HasRun A P t) :
    forall q : Q, Membership.mem P q -> A.stateOrd q = termOrder sym t := by
  match hrun with | Exists.intro rt (And.intro hrt hval) => subst hrt; exact validRunTree_root_ord hval

/-- Helper projecting `RunTree.root` and `ValidRunTree` from `ListRel`. -/
private theorem empty_runTrees_props {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall {ts : List (Term Sigma OVar)} {rs : List (RunTree Q)},
      ListRel (fun u r => r.root = [] /\ ValidRunTree A r u) ts rs ->
      rs.map RunTree.root = List.replicate ts.length [] /\ ListRel (ValidRunTree A) rs ts
  | [], [], _ => And.intro rfl ListRel.nil
  | _ :: _, _ :: _, hrel => by
      cases hrel with
      | cons h1 hrest =>
          have ih := empty_runTrees_props A hrest
          exact And.intro (by simp [List.map_cons, h1.1, List.replicate_succ, ih.1]) (ListRel.cons h1.2 ih.2)

/-- Every well-arity term possesses an empty-state run tree. -/
theorem hasRun_empty {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) {t : Term Sigma OVar} (hwa : t.WellArity sym.rank) :
    HasRun A [] t := by
  induction t using Term.ind with
  | hvar _ => exact Exists.intro (.leaf []) (And.intro rfl (fun _ h => False.elim (List.not_mem_nil h)))
  | happ a ts ih =>
      cases hwa with
      | app hlen hts =>
          match exists_witnessList (fun u hu => ih u hu (hts u hu)) with
          | Exists.intro rs hrs =>
              have hp := empty_runTrees_props A hrs; refine Exists.intro (.node [] rs) (And.intro rfl ?_)
              rw [validRunTree_app_iff]
              refine And.intro hlen (And.intro (ListRel.length_eq hp.2) (And.intro ?_ hp.2))
              rw [hp.1, hlen]; exact setStep_nil A a

/-- Pointwise zip membership elimination via index `j`. -/
private theorem forall_zip_of_getElem {alpha beta : Type} (R : alpha -> beta -> Prop) :
    forall {xs : List alpha} {ys : List beta}, xs.length = ys.length ->
      (forall (j : Nat) (hjx : j < xs.length) (hjy : j < ys.length), R (xs[j]'hjx) (ys[j]'hjy)) ->
      forall pr : Prod alpha beta, Membership.mem (xs.zip ys) pr -> R pr.1 pr.2
  | [], [], _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | [], _ :: _, hlen, _, _, _ => False.elim (by cases hlen)
  | _ :: _, [], hlen, _, _, _ => False.elim (by cases hlen)
  | _ :: xs, _ :: ys, hlen, hget, pr, hmem => by
      simp only [List.zip_cons_cons, List.mem_cons] at hmem; cases hmem with
      | inl heq => subst heq; exact hget 0 (Nat.zero_lt_succ xs.length) (Nat.zero_lt_succ ys.length)
      | inr htail =>
          exact forall_zip_of_getElem R (Nat.succ.inj hlen)
            (fun j hjx hjy => hget (j + 1) (Nat.succ_lt_succ hjx) (Nat.succ_lt_succ hjy)) pr htail

/-- Build a child `RunTree` list matching target root-state lists `cs` and term list `ts`. -/
theorem build_child_runTrees {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (cs : List (List Q)) (ts : List (Term Sigma OVar)),
      cs.length = ts.length ->
      (forall p : Prod (List Q) (Term Sigma OVar), Membership.mem (cs.zip ts) p -> HasRun A p.1 p.2) ->
      Exists (fun rs : List (RunTree Q) =>
        rs.map RunTree.root = cs /\ ListRel (ValidRunTree A) rs ts)
  | [], [], _, _ => Exists.intro [] (And.intro rfl ListRel.nil)
  | c :: cs, t :: ts, hlen, hall => by
      match hall (c, t) (by simp [List.zip]),
            build_child_runTrees A cs ts (Nat.succ.inj hlen) (fun p hp =>
              hall p (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)) with
      | Exists.intro r (And.intro hroot hval), Exists.intro rs (And.intro hmap hvals) =>
          exact Exists.intro (r :: rs) (And.intro (by rw [List.map_cons, hroot, hmap]) (ListRel.cons hval hvals))

/-- Extract `ValidRunTree A (rs[j]) (ts[j])` from `ListRel (ValidRunTree A) rs ts`. -/
theorem listRel_validRunTree_mem_zip {Sigma Q : Type} {sym : OrdSym Sigma} {A : AltTreeAutomaton sym Q} :
    forall {rs : List (RunTree Q)} {ts : List (Term Sigma OVar)},
      ListRel (ValidRunTree A) rs ts ->
      forall {j : Nat} (hrj : j < rs.length) (htj : j < ts.length), ValidRunTree A (rs[j]'hrj) (ts[j]'htj)
  | [], [], _, j, hrj, _ => False.elim (Nat.not_lt_zero j hrj)
  | _ :: _, _ :: _, hrel, j, hrj, htj => by
      cases hrel with
      | cons hr hrest =>
          cases j with
          | zero => exact hr
          | succ _ =>
              exact listRel_validRunTree_mem_zip hrest (Nat.lt_of_succ_lt_succ hrj) (Nat.lt_of_succ_lt_succ htj)

/-- Indexing `(rs.map RunTree.root).getD j []` equals `(rs[j]'hj).root`. -/
private theorem map_getD_eq_getElem {Q : Type} (rs : List (RunTree Q)) {j : Nat} (hj : j < rs.length) :
    (rs.map RunTree.root).getD j [] = (rs[j]'hj).root := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

/-- Indexing `xs.getD j []` equals `xs[j]'hj`. -/
private theorem list_getD_eq_getElem {Q : Type} (xs : List (List Q)) {j : Nat} (hj : j < xs.length) :
    xs.getD j [] = xs[j]'hj := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

/-- Unpack a valid node run tree at state `p` into a transition `tr` and child run trees. -/
private theorem validRunTree_node_step {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {S : List Q} {rs : List (RunTree Q)} {a : Sigma}
    {ts : List (Term Sigma OVar)} (hval : ValidRunTree A (.node S rs) (.app a ts))
    {p : Q} (hp : Membership.mem S p) :
    Exists (fun tr : ATATrans Sigma Q =>
      (Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) /\
      tr.children.length = ts.length /\
      forall (j : Nat) (hjTr : j < tr.children.length) (hjTs : j < ts.length),
        Exists (fun rj : RunTree Q =>
          ValidRunTree A rj (ts[j]'hjTs) /\
          SetSub (tr.children[j]'hjTr) rj.root /\ HasRun A rj.root (ts[j]'hjTs))) := by
  match (validRunTree_app_iff A S rs a ts).mp hval with
  | And.intro hlen (And.intro hrlen (And.intro hstep hvalList)) =>
  match hstep with
  | And.intro _ (Exists.intro chosen (And.intro hrel hsets)) =>
  match listRel_mem_left hrel hp with
  | Exists.intro tr (And.intro htrCh (And.intro htrA (And.intro hst hsym))) =>
      have htrLen : tr.children.length = ts.length := by rw [A.trans_arity tr htrA, hsym]; exact hlen.symm
      refine Exists.intro tr (And.intro (And.intro htrA (And.intro hst hsym)) (And.intro htrLen ?_))
      intro j hjTr hjTs; have hrj : j < rs.length := Nat.lt_of_lt_of_eq hjTs hrlen.symm
      have hvr := listRel_validRunTree_mem_zip hvalList hrj hjTs
      refine Exists.intro (rs[j]'hrj) (And.intro hvr (And.intro ?_ (Exists.intro (rs[j]'hrj) (And.intro rfl hvr))))
      intro q hq; rw [<- map_getD_eq_getElem rs hrj]
      have hq' : Membership.mem (tr.children.getD j []) q := by rw [list_getD_eq_getElem tr.children hjTr]; exact hq
      exact (hsets j (by rw [<- hlen]; exact hjTs) q).mpr (List.mem_flatMap.mpr (Exists.intro tr (And.intro htrCh hq')))

/-- Splitting/combining `HasRun A P t` into pointwise singleton runs `forall p in P, HasRun A [p] t`. -/
theorem hasRun_iff_forall_mem {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall {t : Term Sigma OVar}, t.WellArity sym.rank ->
      forall P : List Q, HasRun A P t <-> (forall p : Q, Membership.mem P p -> HasRun A [p] t) := by
  intro t; induction t using Term.ind with
  | hvar x =>
      intro _ P; constructor
      . intro h p hp
        match h with
        | Exists.intro rt (And.intro hrt hval) =>
            subst hrt
            cases rt with
            | node _ _ => exact False.elim hval
            | leaf S =>
                refine Exists.intro (.leaf [p]) (And.intro rfl (fun q hq => ?_))
                cases List.mem_cons.mp hq with
                | inl hqp => subst hqp; exact hval q hp
                | inr hnil => exact False.elim (List.not_mem_nil hnil)
      . intro hall
        refine Exists.intro (.leaf P) (And.intro rfl (fun p hp => ?_))
        match hall p hp with
        | Exists.intro rt (And.intro hroot hval) =>
            cases rt with
            | node _ _ => exact False.elim hval
            | leaf S => have hS : S = [p] := hroot; exact hval p (by rw [hS]; exact List.mem_cons_self ..)
  | happ a ts ih =>
      intro hwa P; cases hwa with
      | app hlen hts =>
          have ihW := fun u hu => ih u hu (hts u hu); constructor
          . intro h p hp
            match h with
            | Exists.intro rt (And.intro hrt hval) =>
                subst hrt
                cases rt with
                | leaf _ => exact False.elim hval
                | node S rs =>
                    match validRunTree_node_step hval hp with
                    | Exists.intro tr (And.intro (And.intro htrA (And.intro hst hsym)) (And.intro htrLen hchild)) =>
                        have hchildRuns : forall pair : Prod (List Q) (Term Sigma OVar),
                            Membership.mem (tr.children.zip ts) pair -> HasRun A pair.1 pair.2 :=
                          forall_zip_of_getElem (fun cs t => HasRun A cs t) htrLen (fun j hjTr hjTs =>
                            match hchild j hjTr hjTs with
                            | Exists.intro _ (And.intro _ (And.intro hsub hrun_rj)) =>
                                (ihW (ts[j]'hjTs) (List.getElem_mem hjTs) _).mpr
                                  (fun q hq => (ihW (ts[j]'hjTs) (List.getElem_mem hjTs) _).mp hrun_rj q (hsub q hq)))
                        match build_child_runTrees A tr.children ts htrLen hchildRuns with
                        | Exists.intro rs_p (And.intro hrs_map hrs_val) =>
                            refine Exists.intro (.node [p] rs_p) (And.intro rfl ?_)
                            rw [validRunTree_app_iff]
                            have hstep_p : SetStep A [p] a (rs_p.map RunTree.root) := by
                              rw [hrs_map]; simpa [hst, hsym] using setStep_singleton A htrA
                            exact And.intro hlen (And.intro
                              (by rw [<- List.length_map RunTree.root, hrs_map, htrLen]) (And.intro hstep_p hrs_val))
          . intro hall
            have hper : forall p : Q, Membership.mem P p ->
                Exists (fun tr : ATATrans Sigma Q =>
                  (Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) /\
                  forall (j : Nat) (hj : j < ts.length),
                    forall q : Q, Membership.mem (tr.children.getD j []) q -> HasRun A [q] (ts[j]'hj)) := by
              intro p hp
              match hall p hp with
              | Exists.intro rt (And.intro hroot hval) =>
                  cases rt with
                  | leaf _ => exact False.elim hval
                  | node S rs =>
                      have hS : S = [p] := hroot
                      have hpS : Membership.mem S p := by rw [hS]; exact List.mem_cons_self ..
                      match validRunTree_node_step hval hpS with
                      | Exists.intro tr (And.intro htrInfo (And.intro htrLen hchild)) =>
                          refine Exists.intro tr (And.intro htrInfo ?_)
                          intro j hj q hq; have hjTr : j < tr.children.length := by rw [htrLen]; exact hj
                          have hq' : Membership.mem (tr.children[j]'hjTr) q := by
                            rw [<- list_getD_eq_getElem tr.children hjTr]; exact hq
                          match hchild j hjTr hj with
                          | Exists.intro rj (And.intro _ (And.intro hsub hrun_rj)) =>
                              exact (ihW (ts[j]'hj) (List.getElem_mem hj) _).mp hrun_rj q (hsub q hq')
            match exists_witnessList hper with
            | Exists.intro chosen hrelAll =>
                have hrel : ListRel (fun p tr => Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a)
                    P chosen := by
                  clear ih ihW hall hper
                  induction hrelAll with | nil => exact ListRel.nil | cons h _ ih2 => exact ListRel.cons h.1 ih2
                let targetCs := (List.range ts.length).map (fun j => chosen.flatMap (fun tr => tr.children.getD j []))
                have hcsLen : targetCs.length = ts.length := by simp [targetCs]
                have hchildRuns : forall pair : Prod (List Q) (Term Sigma OVar),
                    Membership.mem (targetCs.zip ts) pair -> HasRun A pair.1 pair.2 := by
                  refine forall_zip_of_getElem (fun cs t => HasRun A cs t) hcsLen (fun j hjC hjTs => ?_)
                  have hgetT : targetCs[j]'hjC = chosen.flatMap (fun tr => tr.children.getD j []) := by
                    simp [targetCs]
                  rw [hgetT]; apply (ihW (ts[j]'hjTs) (List.getElem_mem hjTs) _).mpr
                  intro q hq; rw [List.mem_flatMap] at hq
                  match hq with
                  | Exists.intro tr (And.intro htrCh hqtr) =>
                      match listRel_mem_right hrelAll htrCh with
                      | Exists.intro _ (And.intro _ (And.intro _ hrunq)) => exact hrunq j hjTs q hqtr
                match build_child_runTrees A targetCs ts hcsLen hchildRuns with
                | Exists.intro rs (And.intro hrsMap hrsVal) =>
                    refine Exists.intro (.node P rs) (And.intro rfl ?_)
                    rw [validRunTree_app_iff]
                    refine And.intro hlen (And.intro (by rw [<- List.length_map RunTree.root, hrsMap, hcsLen])
                      (And.intro (And.intro (by rw [hrsMap, hcsLen, hlen])
                        (Exists.intro chosen (And.intro hrel ?_))) hrsVal))
                    intro j hj; have hjT : j < ts.length := by rw [hlen]; exact hj
                    have hgetD : (rs.map RunTree.root).getD j [] =
                        chosen.flatMap (fun tr => tr.children.getD j []) := by
                      rw [hrsMap, List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem (by simp [hjT])]
                      simp [List.getElem_range]
                    rw [hgetD]; exact setEq_refl _

/-- `HasRun` is antimonotonic in the state set (`P' <= P`). -/
theorem hasRun_mono {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P' P : List Q} {t : Term Sigma OVar}
    (hwa : t.WellArity sym.rank) (hsub : SetSub P' P) (hrun : HasRun A P t) : HasRun A P' t :=
  (hasRun_iff_forall_mem A hwa P').mpr (fun p hp => (hasRun_iff_forall_mem A hwa P).mp hrun p (hsub p hp))

/-- `HasRun` is invariant under extensional equality of state sets (`SetEq P' P`). -/
theorem hasRun_congr {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P' P : List Q} {t : Term Sigma OVar}
    (hwa : t.WellArity sym.rank) (heq : SetEq P' P) : HasRun A P' t <-> HasRun A P t :=
  Iff.intro (hasRun_mono hwa (setSub_of_setEq (setEq_symm heq))) (hasRun_mono hwa (setSub_of_setEq heq))

/-- `HasRun` distributes over list append (`P1 ++ P2`). -/
theorem hasRun_append_iff {Sigma Q : Type} {sym : OrdSym Sigma}
    {A : AltTreeAutomaton sym Q} {P1 P2 : List Q} {t : Term Sigma OVar}
    (hwa : t.WellArity sym.rank) :
    HasRun A (P1 ++ P2) t <-> (HasRun A P1 t /\ HasRun A P2 t) := by
  rw [hasRun_iff_forall_mem A hwa, hasRun_iff_forall_mem A hwa, hasRun_iff_forall_mem A hwa]; exact Iff.intro
    (fun h => And.intro (fun p hp => h p (List.mem_append_left P2 hp))
      (fun p hp => h p (List.mem_append_right P1 hp)))
    (fun h p hp => by cases List.mem_append.mp hp with | inl h1 => exact h.1 p h1 | inr h2 => exact h.2 p h2)

/-- Computable decision procedure for `HasRun A [p] t`. -/
def hasRunOneB {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (p : Q) : Term Sigma OVar -> Bool
  | .var x => A.stateOrd p == x.order
  | .app a ts =>
      A.trans.any (fun tr =>
        (tr.state == p) && (tr.sym == a) && (tr.children.length == ts.length) &&
        hasRunChildrenB tr.children ts)
where
  -- Pointwise child acceptance check across `tr.children` and `ts`.
  hasRunChildrenB : List (List Q) -> List (Term Sigma OVar) -> Bool
    | [], [] => true
    | cs :: css, t :: ts => cs.all (fun q => hasRunOneB A q t) && hasRunChildrenB css ts
    | _, _ => false

/-- Equivalence of `hasRunChildrenB` and pointwise `HasRun` across child lists. -/
private theorem hasRunChildrenB_iff {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (css : List (List Q)) (us : List (Term Sigma OVar)),
      (forall u, Membership.mem us u -> forall q, hasRunOneB A q u = true <-> HasRun A [q] u) ->
      (forall u, Membership.mem us u -> u.WellArity sym.rank) -> css.length = us.length ->
      (hasRunOneB.hasRunChildrenB A css us = true <->
        forall pr : Prod (List Q) (Term Sigma OVar), Membership.mem (css.zip us) pr -> HasRun A pr.1 pr.2)
  | [], [], _, _, _ => by simp [hasRunOneB.hasRunChildrenB]
  | [], _ :: _, _, _, h => False.elim (by cases h)
  | _ :: _, [], _, _, h => False.elim (by cases h)
  | cs :: css, u :: us', ihu, hwau, hclen => by
      simp only [hasRunOneB.hasRunChildrenB, Bool.and_eq_true, List.all_eq_true, List.zip_cons_cons, List.mem_cons]
      have hu_wa := hwau u (List.mem_cons_self ..)
      have ihrest := hasRunChildrenB_iff A css us' (fun v hv => ihu v (List.mem_cons_of_mem u hv))
        (fun v hv => hwau v (List.mem_cons_of_mem u hv)) (Nat.succ.inj hclen)
      constructor
      . intro hc pr hmem
        cases hmem with
        | inl heq =>
            subst heq
            exact (hasRun_iff_forall_mem A hu_wa cs).mpr (fun q hq => (ihu u (List.mem_cons_self ..) q).mp (hc.1 q hq))
        | inr htail => exact ihrest.mp hc.2 pr htail
      . intro hall
        refine And.intro (fun q hq => ?_) (ihrest.mpr (fun pr hmem => hall pr (Or.inr hmem)))
        exact (ihu u (List.mem_cons_self ..) q).mpr
          ((hasRun_iff_forall_mem A hu_wa cs).mp (hall (cs, u) (Or.inl rfl)) q hq)

/-- Correctness of `hasRunOneB` against `HasRun A [p] t` for well-arity terms. -/
theorem hasRunOneB_eq_true_iff {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall {t : Term Sigma OVar}, t.WellArity sym.rank ->
      forall p : Q, hasRunOneB A p t = true <-> HasRun A [p] t := by
  intro t; induction t using Term.ind with
  | hvar x =>
      intro _ p; simp only [hasRunOneB, beq_iff_eq]; constructor
      . intro hord
        refine Exists.intro (.leaf [p]) (And.intro rfl (fun q hq => ?_))
        cases List.mem_cons.mp hq with
        | inl hqp => subst hqp; exact hord
        | inr h => exact False.elim (List.not_mem_nil h)
      . intro h
        match h with
        | Exists.intro rt (And.intro hroot hval) =>
            cases rt with
            | node _ _ => exact False.elim hval
            | leaf S => have hS : S = [p] := hroot; exact hval p (by rw [hS]; exact List.mem_cons_self ..)
  | happ a ts ih =>
      intro hwa p; cases hwa with
      | app hlen hts =>
          have ihW := fun u hu q => ih u hu (hts u hu) q
          simp only [hasRunOneB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; constructor
          . intro h
            match h with
            | Exists.intro tr (And.intro htrA (And.intro (And.intro (And.intro hst hsym) hclen) hch)) =>
                match build_child_runTrees A tr.children ts hclen
                    ((hasRunChildrenB_iff A tr.children ts ihW hts hclen).mp hch) with
                | Exists.intro rs (And.intro hrsMap hrsVal) =>
                    refine Exists.intro (.node [p] rs) (And.intro rfl ?_)
                    rw [validRunTree_app_iff]; refine And.intro hlen (And.intro
                      (by rw [<- List.length_map RunTree.root, hrsMap, hclen]) (And.intro ?_ hrsVal))
                    rw [hrsMap]; simpa [hst, hsym] using setStep_singleton A htrA
          . intro h
            match h with
            | Exists.intro rt (And.intro hroot hval) =>
                cases rt with
                | leaf _ => exact False.elim hval
                | node S rs =>
                    have hS : S = [p] := hroot
                    have hpS : Membership.mem S p := by rw [hS]; exact List.mem_cons_self ..
                    match validRunTree_node_step hval hpS with
                    | Exists.intro tr (And.intro htrInfo (And.intro htrLen hchild)) =>
                        refine Exists.intro tr (And.intro htrInfo.1 (And.intro (And.intro htrInfo.2 htrLen) ?_))
                        refine (hasRunChildrenB_iff A tr.children ts ihW hts htrLen).mpr
                          (forall_zip_of_getElem (fun cs t => HasRun A cs t) htrLen (fun j hjTr hjTs => ?_))
                        match hchild j hjTr hjTs with
                        | Exists.intro _ (And.intro _ (And.intro hsub hrun_rj)) =>
                            exact hasRun_mono (hts (ts[j]'hjTs) (List.getElem_mem hjTs)) hsub hrun_rj

/-- Computable recognizer for `LangState A P t` on ground trees. -/
def acceptsB {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (P : List Q) (t : GTree sym) : Bool :=
  P.all (fun p => hasRunOneB A p t.term)

/-- `acceptsB A P t = true` iff `LangState A P t`. -/
theorem acceptsB_eq_true_iff {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (P : List Q) (t : GTree sym) :
    acceptsB A P t = true <-> LangState A P t := by
  unfold acceptsB LangState; rw [List.all_eq_true, hasRun_iff_forall_mem A t.wellArity P]
  exact Iff.intro (fun h p hp => (hasRunOneB_eq_true_iff A t.wellArity p).mp (h p hp))
    (fun h p hp => (hasRunOneB_eq_true_iff A t.wellArity p).mpr (h p hp))

/-- Restrict a run tree `rt` on `r.subst sigma` to the shape of `r`, keeping state labels on `r`. -/
def restrictRunTree {Sigma Q : Type} : Term Sigma OVar -> RunTree Q -> RunTree Q
  | .var _, rt => .leaf rt.root
  | .app _ rs, .node S ts => .node S (restrictList rs ts)
  | .app _ _, .leaf S => .leaf S
where
  -- Pointwise restriction across child terms and child run trees.
  restrictList : List (Term Sigma OVar) -> List (RunTree Q) -> List (RunTree Q)
    | r :: rs, t :: ts => restrictRunTree r t :: restrictList rs ts
    | _, _ => []

/-- Inductive list helper for `restrictRunTree_valid`. -/
private theorem restrictList_valid {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (sigma : Subst Sigma OVar) :
    forall (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)),
      rs'.length = ts'.length ->
      (forall u, Membership.mem rs' u -> u.WellArity sym.rank /\ GroundSubstOn sym u.hasVar sigma /\
        (forall (t' : RunTree Q), ValidRunTree A t' (u.subst sigma) ->
          (restrictRunTree u t').root = t'.root /\ ValidRunTree A (restrictRunTree u t') u)) ->
      ListRel (ValidRunTree A) ts' (rs'.map (Term.subst sigma)) ->
      (restrictRunTree.restrictList rs' ts').map RunTree.root = ts'.map RunTree.root /\
        ListRel (ValidRunTree A) (restrictRunTree.restrictList rs' ts') rs'
  | [], [], _, _, _ => And.intro rfl ListRel.nil
  | [], _ :: _, h, _, _ => False.elim (by cases h)
  | _ :: _, [], h, _, _ => False.elim (by cases h)
  | r1 :: rs1, t1 :: ts1, hlen', hinfo, hlist' => by
      cases hlist' with
      | cons ht1 hrest =>
          have h1 := (hinfo r1 (List.mem_cons_self ..)).2.2 t1 ht1
          have h2 := restrictList_valid A sigma rs1 ts1 (Nat.succ.inj hlen')
            (fun u hu => hinfo u (List.mem_cons_of_mem r1 hu)) hrest
          exact And.intro (by simp [restrictRunTree.restrictList, h1.1, h2.1]) (ListRel.cons h1.2 h2.2)

/-- Validity of `restrictRunTree r rt` on `r` when `rt` is valid on `r.subst sigma`. -/
theorem restrictRunTree_valid {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (sigma : Subst Sigma OVar) :
    forall (r : Term Sigma OVar), r.WellArity sym.rank -> GroundSubstOn sym r.hasVar sigma ->
      forall (rt : RunTree Q), ValidRunTree A rt (r.subst sigma) ->
        (restrictRunTree r rt).root = rt.root /\ ValidRunTree A (restrictRunTree r rt) r := by
  intro r; induction r using Term.ind with
  | hvar x =>
      intro _ hs rt hval; refine And.intro rfl (fun q hq => ?_)
      have hord := validRunTree_root_ord hval q hq; simp only [Term.subst_var] at hord
      rw [hord]; exact (hs x (by simp [Term.hasVar])).2.1
  | happ a rs ih =>
      intro hwa hs rt hval; cases hwa with
      | app hlen hrs =>
          rw [Term.subst_app] at hval; cases rt with
          | leaf _ => exact False.elim hval
          | node S ts =>
              match (validRunTree_app_iff A S ts a (rs.map (Term.subst sigma))).mp hval with
              | And.intro _ (And.intro htlen (And.intro hstep hvalList)) =>
                  have htlen' : ts.length = rs.length := by simpa [List.length_map] using htlen
                  have hinfo : forall u, Membership.mem rs u ->
                      u.WellArity sym.rank /\ GroundSubstOn sym u.hasVar sigma /\
                      (forall (t' : RunTree Q), ValidRunTree A t' (u.subst sigma) ->
                        (restrictRunTree u t').root = t'.root /\ ValidRunTree A (restrictRunTree u t') u) := by
                    intro u hu
                    have hu_gs := hs.mono (fun x hx => by
                      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                      exact Exists.intro u (And.intro hu hx))
                    exact And.intro (hrs u hu) (And.intro hu_gs (fun t' ht' => ih u hu (hrs u hu) hu_gs t' ht'))
                  match restrictList_valid A sigma rs ts htlen'.symm hinfo hvalList with
                  | And.intro hmap hvals =>
                      refine And.intro rfl ?_; simp only [restrictRunTree]; rw [validRunTree_app_iff]
                      refine And.intro hlen (And.intro (by
                        rw [<- List.length_map RunTree.root, hmap, List.length_map, htlen']) (And.intro ?_ hvals))
                      rw [hmap]; exact hstep

/-- Collect all states labeling occurrences of variable `x` in `r` under run tree `rt`. -/
def collectVarStates {Sigma Q : Type} (x : OVar) : Term Sigma OVar -> RunTree Q -> List Q
  | .var y, .leaf S => if y == x then S else []
  | .app _ rs, .node _ ts => collectList rs ts
  | _, _ => []
where
  -- Collect variable states across child subterms and child run trees.
  collectList : List (Term Sigma OVar) -> List (RunTree Q) -> List Q
    | r :: rs, t :: ts => collectVarStates x r t ++ collectList rs ts
    | _, _ => []

/-- List helper for `mem_collectVarStates_ord`. -/
private theorem collectList_ord {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (x : OVar) (q : Q) :
    forall (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)),
      (forall u, Membership.mem rs' u -> forall (t' : RunTree Q), ValidRunTree A t' u ->
        forall q', Membership.mem (collectVarStates x u t') q' -> A.stateOrd q' = x.order) ->
      ListRel (ValidRunTree A) ts' rs' ->
      Membership.mem (collectVarStates.collectList x rs' ts') q -> A.stateOrd q = x.order
  | [], [], _, hrel, hmem => by simp [collectVarStates.collectList] at hmem
  | [], _ :: _, _, hrel, _ => False.elim (by cases hrel)
  | _ :: _, [], _, hrel, _ => False.elim (by cases hrel)
  | r1 :: rs1, t1 :: ts1, ihl, hrel, hmem => by
      cases hrel with
      | cons h1 hrest =>
          simp only [collectVarStates.collectList, List.mem_append] at hmem; cases hmem with
          | inl hq1 => exact ihl r1 (List.mem_cons_self ..) t1 h1 q hq1
          | inr hq2 => exact collectList_ord A x q rs1 ts1 (fun u hu => ihl u (List.mem_cons_of_mem r1 hu)) hrest hq2

/-- Every state in `collectVarStates x r rt` has order `x.order` when `rt` is valid on `r`. -/
theorem mem_collectVarStates_ord {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (x : OVar) :
    forall (r : Term Sigma OVar) (rt : RunTree Q),
      ValidRunTree A rt r ->
      forall q : Q, Membership.mem (collectVarStates x r rt) q -> A.stateOrd q = x.order := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro rt hval q hq; cases rt with
      | node _ _ => exact False.elim hval
      | leaf S =>
          change Membership.mem (if y == x then S else []) q at hq
          cases heq : (y == x) with
          | false => rw [heq] at hq; exact False.elim (List.not_mem_nil hq)
          | true => rw [heq] at hq; simp only [ite_true] at hq; rw [<- beq_iff_eq.mp heq]; exact hval q hq
  | happ a rs ih =>
      intro rt hval q hq; cases rt with
      | leaf _ => exact False.elim hval
      | node S ts =>
          match (validRunTree_app_iff A S ts a rs).mp hval with
          | And.intro _ (And.intro _ (And.intro _ hlist)) => exact collectList_ord A x q rs ts ih hlist hq

/-- List helper for `collectVarStates_restrict_accepts`. -/
private theorem collectList_restrict_accepts {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (sigma : Subst Sigma OVar) (x : OVar) (q : Q) :
    forall (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)),
      (forall u, Membership.mem rs' u -> u.WellArity sym.rank /\ GroundSubstOn sym u.hasVar sigma /\
        forall (t' : RunTree Q), ValidRunTree A t' (u.subst sigma) ->
          forall (pr : Prod OVar Q), Membership.mem (collectVarStates pr.1 u (restrictRunTree u t')) pr.2 ->
            HasRun A [pr.2] (sigma pr.1)) ->
      ListRel (ValidRunTree A) ts' (rs'.map (Term.subst sigma)) ->
      Membership.mem (collectVarStates.collectList x rs' (restrictRunTree.restrictList rs' ts')) q ->
      HasRun A [q] (sigma x)
  | [], [], _, _, hmem => by simp [collectVarStates.collectList] at hmem
  | [], _ :: _, _, hrel, _ => False.elim (by cases hrel)
  | _ :: _, [], _, hrel, _ => False.elim (by cases hrel)
  | r1 :: rs1, t1 :: ts1, ihl, hrel, hmem => by
      cases hrel with
      | cons ht1 hrest =>
          simp only [restrictRunTree.restrictList, collectVarStates.collectList, List.mem_append] at hmem
          cases hmem with
          | inl hq1 => exact (ihl r1 (List.mem_cons_self ..)).2.2 t1 ht1 (x, q) hq1
          | inr hq2 =>
              exact collectList_restrict_accepts A sigma x q rs1 ts1
                (fun u hu => ihl u (List.mem_cons_of_mem r1 hu)) hrest hq2

/-- Soundness of `collectVarStates` on a restricted run tree: every collected state accepts `sigma x`. -/
theorem collectVarStates_restrict_accepts {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (sigma : Subst Sigma OVar) :
    forall (r : Term Sigma OVar), r.WellArity sym.rank -> GroundSubstOn sym r.hasVar sigma ->
      forall (rt : RunTree Q), ValidRunTree A rt (r.subst sigma) ->
        forall (p : Prod OVar Q), Membership.mem (collectVarStates p.1 r (restrictRunTree r rt)) p.2 ->
          HasRun A [p.2] (sigma p.1) := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro _ hs rt hval p hq
      cases p with | mk x q =>
      change Membership.mem (if y == x then rt.root else []) q at hq
      cases heq : (y == x) with
      | false => rw [heq] at hq; exact False.elim (List.not_mem_nil hq)
      | true =>
          rw [heq] at hq; simp only [ite_true] at hq
          have hyx : y = x := beq_iff_eq.mp heq; subst hyx; rw [Term.subst_var] at hval
          exact (hasRun_iff_forall_mem A (hs y (by simp [Term.hasVar])).1 rt.root).mp
            (Exists.intro rt (And.intro rfl hval)) q hq
  | happ a rs ih =>
      intro hwa hs rt hval p hq; cases p with | mk x q => cases hwa with
      | app _ hrs =>
          rw [Term.subst_app] at hval; cases rt with
          | leaf _ => exact False.elim hval
          | node S ts =>
              match (validRunTree_app_iff A S ts a (rs.map (Term.subst sigma))).mp hval with
              | And.intro _ (And.intro _ (And.intro _ hlist)) =>
                  refine collectList_restrict_accepts A sigma x q rs ts (fun u hu => ?_) hlist hq
                  have hu_gs := hs.mono (fun z hz => by
                    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]; exact Exists.intro u (And.intro hu hz))
                  exact And.intro (hrs u hu) (And.intro hu_gs (ih u hu (hrs u hu) hu_gs))

/-- Subtree inclusion of `collectVarStates` at aligned list indices. -/
private theorem collectVarStates_getElem_sub {Sigma Q : Type} (x : OVar) :
    forall (rs : List (Term Sigma OVar)) (ts : List (RunTree Q))
      (hrlen : ts.length = rs.length) {j : Nat} (hj : j < rs.length),
      SetSub (collectVarStates x (rs[j]'hj) (ts[j]'(Nat.lt_of_lt_of_eq hj hrlen.symm)))
        (collectVarStates.collectList x rs ts)
  | [], _, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | _ :: _, _ :: _, _, 0, _ => fun _ hq => by simp only [collectVarStates.collectList, List.mem_append]; exact Or.inl hq
  | _ :: rs1, _ :: ts1, hrlen, j + 1, hj => fun q hq => by
      simp only [collectVarStates.collectList, List.mem_append]
      exact Or.inr (collectVarStates_getElem_sub x rs1 ts1 (Nat.succ.inj hrlen) (Nat.lt_of_succ_lt_succ hj) q hq)
  | _ :: _, [], hrlen, _, _ => False.elim (by cases hrlen)

/-- Completeness of `collectVarStates`: if every variable occurring in `r` has its collected
    states accepted at `sigma x`, then `r.subst sigma` is accepted from `rt.root`. -/
theorem hasRun_subst_of_collectVarStates {Sigma Q : Type} {sym : OrdSym Sigma}
    (A : AltTreeAutomaton sym Q) (sigma : Subst Sigma OVar) :
    forall (r : Term Sigma OVar) (rt : RunTree Q),
      r.WellArity sym.rank -> GroundSubstOn sym r.hasVar sigma -> ValidRunTree A rt r ->
      (forall x : OVar, r.hasVar x -> HasRun A (collectVarStates x r rt) (sigma x)) ->
      HasRun A rt.root (r.subst sigma) := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro rt _ _ hval hvars; cases rt with
      | node _ _ => exact False.elim hval
      | leaf S =>
          have heq : collectVarStates y (.var (F := Sigma) y) (.leaf S) = S := by simp [collectVarStates]
          simpa [RunTree.root, Term.subst_var, heq] using hvars y (by simp [Term.hasVar])
  | happ a rs ih =>
      intro rt hwa hs hval hvars; cases hwa with
      | app hlen hrs =>
          cases rt with
          | leaf _ => exact False.elim hval
          | node S ts =>
              match (validRunTree_app_iff A S ts a rs).mp hval with
              | And.intro _ (And.intro hrlen (And.intro hstep hlist)) =>
                  have hpairs : forall pr : Prod (List Q) (Term Sigma OVar),
                      Membership.mem ((ts.map RunTree.root).zip (rs.map (Term.subst sigma))) pr ->
                      HasRun A pr.1 pr.2 := by
                    refine forall_zip_of_getElem (fun cs t => HasRun A cs t) (by simp [hrlen]) (fun j hjM hjR => ?_)
                    have hjRs : j < rs.length := by simpa using hjR
                    have htj : j < ts.length := Nat.lt_of_lt_of_eq hjRs hrlen.symm
                    have hmem_r := List.getElem_mem hjRs
                    have hsj : GroundSubstOn sym (rs[j]'hjRs).hasVar sigma :=
                      hs.mono (fun _ hx => app_hasVar_of_mem hmem_r hx)
                    simp only [List.getElem_map]; refine ih (rs[j]'hjRs) hmem_r (ts[j]'htj) (hrs _ hmem_r) hsj
                      (listRel_validRunTree_mem_zip hlist htj hjRs) (fun x hx => ?_)
                    have hx_app : (Term.app a rs).hasVar x := app_hasVar_of_mem hmem_r hx
                    exact hasRun_mono (hsj x hx).1 (collectVarStates_getElem_sub x rs ts hrlen hjRs) (hvars x hx_app)
                  match build_child_runTrees A (ts.map RunTree.root) (rs.map (Term.subst sigma))
                      (by simp [hrlen]) hpairs with
                  | Exists.intro ts' (And.intro htsMap htsVal) =>
                      refine Exists.intro (.node S ts') (And.intro rfl ?_)
                      simp only [Term.subst_app]; rw [validRunTree_app_iff]
                      refine And.intro (by simp [hlen]) (And.intro (by
                        rw [<- List.length_map RunTree.root, htsMap, List.length_map, List.length_map, hrlen])
                        (And.intro ?_ htsVal))
                      rw [htsMap]; exact hstep

/-- Computable enumeration of canonical run trees on `r` rooted at `P`. -/
def enumRunTrees {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (P : List Q) :
    Term Sigma OVar -> List (RunTree Q)
  | .var x => if P.all (fun q => A.stateOrd q == x.order) then [.leaf P] else []
  | .app a rs =>
      if rs.length == sym.rank a then
        let candsPerP := P.map (fun p => A.trans.filter (fun tr => (tr.state == p) && (tr.sym == a)))
        (listProd candsPerP).flatMap (fun chosen =>
          let childRoots := (List.range rs.length).map (fun j =>
            canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
          (listProd (enumList childRoots rs)).map (fun ts => RunTree.node P ts))
      else []
where
  -- Pointwise enumeration of child run trees.
  enumList : List (List Q) -> List (Term Sigma OVar) -> List (List (RunTree Q))
    | Pj :: Ps, rj :: rs => enumRunTrees A Pj rj :: enumList Ps rs
    | _, _ => []

/-- Decoding `ListRel Membership.mem (P.map filter) chosen` into transition predicates. -/
private theorem listRel_mem_filter_trans {Sigma Q : Type} [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) (a : Sigma) :
    forall (ps : List Q) (chosen : List (ATATrans Sigma Q)),
      ListRel Membership.mem
        (ps.map (fun p => A.trans.filter (fun tr => (tr.state == p) && (tr.sym == a)))) chosen ->
      ListRel (fun p tr => Membership.mem A.trans tr /\ tr.state = p /\ tr.sym = a) ps chosen
  | [], [], _ => ListRel.nil
  | [], _ :: _, h => False.elim (by cases h)
  | _ :: _, [], h => False.elim (by cases h)
  | _ :: ps, _ :: chosen, h => by
      cases h with
      | cons hhead htail =>
          simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hhead
          exact ListRel.cons (And.intro hhead.1 hhead.2) (listRel_mem_filter_trans A a ps chosen htail)

/-- List helper for `enumRunTrees_sound`. -/
private theorem enumList_sound {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (Ps' : List (List Q)) (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)),
      (forall u, Membership.mem rs' u -> forall P' rt', Membership.mem (enumRunTrees A P' u) rt' ->
        rt'.root = P' /\ ValidRunTree A rt' u) ->
      Ps'.length = rs'.length -> ListRel Membership.mem (enumRunTrees.enumList A Ps' rs') ts' ->
      ts'.map RunTree.root = Ps' /\ ListRel (ValidRunTree A) ts' rs'
  | [], [], [], _, _, _ => And.intro rfl ListRel.nil
  | [], [], _ :: _, _, _, h => False.elim (by cases h)
  | [], _ :: _, _, _, hl, _ => False.elim (by cases hl)
  | _ :: _, [], _, _, hl, _ => False.elim (by cases hl)
  | _ :: _, _ :: _, [], _, _, h => False.elim (by cases h)
  | Pj :: Ps'', rj :: rs'', tj :: ts'', ihr, hplen, hrel' => by
      cases hrel' with
      | cons hhead htail =>
          have h1 := ihr rj (List.mem_cons_self ..) Pj tj hhead
          have h2 := enumList_sound A Ps'' rs'' ts'' (fun u hu => ihr u (List.mem_cons_of_mem rj hu))
            (Nat.succ.inj hplen) htail
          exact And.intro (by simp [h1.1, h2.1]) (ListRel.cons h1.2 h2.2)

/-- Every run tree produced by `enumRunTrees A P r` has root `P` and is valid on `r`. -/
theorem enumRunTrees_sound {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (r : Term Sigma OVar) (P : List Q) (rt : RunTree Q),
      Membership.mem (enumRunTrees A P r) rt -> rt.root = P /\ ValidRunTree A rt r := by
  intro r; induction r using Term.ind with
  | hvar x =>
      intro P rt hmem; simp only [enumRunTrees] at hmem; cases hord : P.all (fun q => A.stateOrd q == x.order) with
      | false => rw [hord] at hmem; simp at hmem
      | true =>
          rw [hord] at hmem; simp only [ite_true, List.mem_singleton] at hmem; subst hmem
          exact And.intro rfl (fun q hq => beq_iff_eq.mp (List.all_eq_true.mp hord q hq))
  | happ a rs ih =>
      intro P rt hmem; simp only [enumRunTrees] at hmem; cases hlenB : (rs.length == sym.rank a) with
      | false => rw [hlenB] at hmem; simp at hmem
      | true =>
          rw [hlenB] at hmem; simp only [ite_true, List.mem_flatMap, List.mem_map] at hmem
          match hmem with
          | Exists.intro chosen (And.intro hchosen (Exists.intro ts (And.intro htsProd hrtEq))) =>
              subst hrtEq
              have hrel_chosen := listRel_mem_filter_trans A a P chosen ((mem_listProd_iff _ _).mp hchosen)
              let childRoots := (List.range rs.length).map (fun j =>
                canonSet (chosen.flatMap (fun tr => tr.children.getD j [])))
              match enumList_sound A childRoots rs ts ih (by simp [childRoots])
                  ((mem_listProd_iff _ _).mp htsProd) with
              | And.intro hmap hvals =>
                  refine And.intro rfl ?_; rw [validRunTree_app_iff]
                  have hlen : rs.length = sym.rank a := beq_iff_eq.mp hlenB
                  refine And.intro hlen (And.intro (ListRel.length_eq hvals)
                    (And.intro (And.intro (by rw [hmap]; simp [childRoots, hlen])
                      (Exists.intro chosen (And.intro hrel_chosen ?_))) hvals))
                  intro j hj; have hjR : j < rs.length := by rw [hlen]; exact hj
                  have hgetD : (ts.map RunTree.root).getD j [] =
                      canonSet (chosen.flatMap (fun tr => tr.children.getD j [])) := by
                    rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem (by simp [hjR])]; simp [List.getElem_range]
                  rw [hgetD]; exact setEq_canonSet _

/-- Inductive step helper for `enumRunTrees.enumList` completeness. -/
private theorem enumList_complete {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (rs' : List (Term Sigma OVar)) (ts' : List (RunTree Q)) (Ps' : List (List Q)),
      (forall u, Membership.mem rs' u -> u.WellArity sym.rank /\
        forall (t' : RunTree Q) (Q' : List Q), ValidRunTree A t' u -> SetSub Q' t'.root ->
          Exists (fun t'' => Membership.mem (enumRunTrees A Q' u) t'' /\
            forall x, SetSub (collectVarStates x u t'') (collectVarStates x u t'))) ->
      rs'.length = ts'.length -> Ps'.length = rs'.length -> ListRel (ValidRunTree A) ts' rs' ->
      (forall (j : Nat) (_hjr : j < rs'.length) (hjt : j < ts'.length), SetSub (Ps'.getD j []) (ts'[j]'hjt).root) ->
      Exists (fun tsNew : List (RunTree Q) =>
        ListRel Membership.mem (enumRunTrees.enumList A Ps' rs') tsNew /\
        forall x : OVar, SetSub (collectVarStates.collectList x rs' tsNew) (collectVarStates.collectList x rs' ts'))
  | [], [], [], _, _, _, _, _ => Exists.intro [] (And.intro ListRel.nil (fun _ => setSub_refl []))
  | [], _ :: _, _, _, h, _, _, _ => False.elim (by cases h)
  | _ :: _, [], _, _, h, _, _, _ => False.elim (by cases h)
  | [], _, _ :: _, _, _, h, _, _ => False.elim (by cases h)
  | _ :: _, _, [], _, _, h, _, _ => False.elim (by cases h)
  | r1 :: rs1, t1 :: ts1, P1 :: Ps1, ihr, hrtlen, hplen, hlist', hpsub => by
      cases hlist' with
      | cons ht1 hrest =>
          have hsub0 : SetSub P1 t1.root := hpsub 0 (Nat.zero_lt_succ rs1.length) (Nat.zero_lt_succ ts1.length)
          match (ihr r1 (List.mem_cons_self ..)).2 t1 P1 ht1 hsub0,
              enumList_complete A rs1 ts1 Ps1 (fun u hu => ihr u (List.mem_cons_of_mem r1 hu))
                (Nat.succ.inj hrtlen) (Nat.succ.inj hplen) hrest
                (fun j hjr hjt => hpsub (j + 1) (Nat.succ_lt_succ hjr) (Nat.succ_lt_succ hjt)) with
          | Exists.intro t1' (And.intro ht1'mem ht1'sub),
              Exists.intro ts1' (And.intro hts1'mem hts1'sub) =>
              exact Exists.intro (t1' :: ts1')
                (And.intro (ListRel.cons ht1'mem hts1'mem) (fun x => setSub_append (ht1'sub x) (hts1'sub x)))

/-- Every valid run tree `rt` on a well-arity term `r` is matched up to `SetSub` on collected
    variable states by some enumerated run tree in `enumRunTrees A P' r` whenever `SetSub P' rt.root`. -/
theorem enumRunTrees_complete {Sigma Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
    {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall (r : Term Sigma OVar), r.WellArity sym.rank ->
      forall (rt : RunTree Q) (P' : List Q),
        ValidRunTree A rt r -> SetSub P' rt.root ->
        Exists (fun rt' : RunTree Q =>
          Membership.mem (enumRunTrees A P' r) rt' /\
          forall x : OVar, SetSub (collectVarStates x r rt') (collectVarStates x r rt)) := by
  intro r; induction r using Term.ind with
  | hvar y =>
      intro _ rt P' hval hsub; cases rt with
      | node _ _ => exact False.elim hval
      | leaf _ =>
          have hord : P'.all (fun q => A.stateOrd q == y.order) = true :=
            List.all_eq_true.mpr (fun q hq => beq_iff_eq.mpr (hval q (hsub q hq)))
          refine Exists.intro (.leaf P') (And.intro (by simp [enumRunTrees, hord]) (fun x => ?_))
          simp only [collectVarStates]; cases (y == x) with | false => exact setSub_refl [] | true => exact hsub
  | happ a rs ih =>
      intro hwa rt P' hval hsub; cases hwa with
      | app hlen hrs =>
          cases rt with
          | leaf _ => exact False.elim hval
          | node S ts =>
              match (validRunTree_app_iff A S ts a rs).mp hval with
              | And.intro _ (And.intro hrlen (And.intro hstep hvals)) =>
              match hstep with
              | And.intro _ (Exists.intro chosen (And.intro hrel hsets)) =>
                  have hchoose' : forall p : Q, Membership.mem P' p ->
                      Exists (fun tr : ATATrans Sigma Q =>
                        Membership.mem (A.trans.filter (fun tr => (tr.state == p) && (tr.sym == a))) tr /\
                        Membership.mem chosen tr) := by
                    intro p hp
                    match listRel_mem_left hrel (hsub p hp) with
                    | Exists.intro tr (And.intro htrCh (And.intro htrA (And.intro hst hsym))) =>
                        refine Exists.intro tr (And.intro ?_ htrCh)
                        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
                        exact And.intro htrA (And.intro hst hsym)
                  match exists_witnessList hchoose' with
                  | Exists.intro chosen' hrel' =>
                      have hchosen'_mem : Membership.mem (listProd (P'.map (fun p =>
                          A.trans.filter (fun tr => (tr.state == p) && (tr.sym == a))))) chosen' := by
                        apply (mem_listProd_iff _ _).mpr
                        clear ih hsets hrel hvals hrs hlen hval hchoose' hsub
                        induction hrel' with
                        | nil => exact ListRel.nil
                        | cons h1 _ ih2 => simp only [List.map_cons]; exact ListRel.cons h1.1 ih2
                      have hchosen'_sub : SetSub chosen' chosen := by
                        intro tr htr; clear ih hchosen'_mem hsets hrel hvals hrs hlen hval hchoose' hsub
                        induction hrel' with
                        | nil => exact False.elim (List.not_mem_nil htr)
                        | cons h1 _ ih2 =>
                            cases List.mem_cons.mp htr with
                            | inl h => subst h; exact h1.2 | inr htail => exact ih2 htail
                      let childRoots := (List.range rs.length).map (fun j =>
                        canonSet (chosen'.flatMap (fun tr => tr.children.getD j [])))
                      have hpsub : forall (j : Nat) (hjr : j < rs.length) (hjt : j < ts.length),
                          SetSub (childRoots.getD j []) (ts[j]'hjt).root := by
                        intro j hjr hjt q hq
                        have hgetD : childRoots.getD j [] =
                            canonSet (chosen'.flatMap (fun tr => tr.children.getD j [])) := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [hjr])]
                          simp [List.getElem_range]
                        rw [hgetD, mem_canonSet_iff, List.mem_flatMap] at hq
                        match hq with
                        | Exists.intro tr (And.intro htr' hqtr) =>
                            rw [<- map_getD_eq_getElem ts hjt]; exact (hsets j (by rw [<- hlen]; exact hjr) q).mpr
                              (List.mem_flatMap.mpr (Exists.intro tr (And.intro (hchosen'_sub tr htr') hqtr)))
                      match enumList_complete A rs ts childRoots
                          (fun u hu => And.intro (hrs u hu) (ih u hu (hrs u hu)))
                          hrlen.symm (by simp [childRoots]) hvals hpsub with
                      | Exists.intro ts' (And.intro hts'mem hts'sub) =>
                          refine Exists.intro (.node P' ts') (And.intro ?_ (fun x => ?_))
                          . simp only [enumRunTrees, hlen, beq_self_eq_true, ite_true, List.mem_flatMap, List.mem_map]
                            have hmemProd : Membership.mem (listProd (enumRunTrees.enumList A childRoots rs)) ts' :=
                              (mem_listProd_iff _ _).mpr hts'mem
                            exact Exists.intro chosen' (And.intro hchosen'_mem
                              (Exists.intro ts' (And.intro (by
                                dsimp only [childRoots] at hmemProd; rw [<- hlen]; exact hmemProd) rfl)))
                          . exact hts'sub x

/-! ## Section 4: AOTPS Rules, Transition System, and Executable `Pre*` -/

/-- Left-hand side pattern of an AOTPS rewrite rule (`Section 3`):
    either shallow `a(u_1,...,u_m)` or deep `a(leftArgs, b(lookArgs), rightArgs)`
    representing the `b(...)` lookahead subtree inline at position `leftArgs.length`
    so the root arity is `leftArgs.length + 1 + rightArgs.length`. -/
inductive RuleLHS (Sigma : Type) : Type where
  -- Shallow rule pattern `root(args)`.
  | shallow (root : Sigma) (args : List (Term Sigma OVar)) : RuleLHS Sigma
  -- Deep rule pattern `root(leftArgs ++ [lookRoot(lookArgs)] ++ rightArgs)`.
  | deep (root : Sigma) (leftArgs : List (Term Sigma OVar))
      (lookRoot : Sigma) (lookArgs : List (Term Sigma OVar))
      (rightArgs : List (Term Sigma OVar)) : RuleLHS Sigma
  deriving DecidableEq

/-- Convert a `RuleLHS` into its underlying `Term Sigma OVar`. -/
def RuleLHS.toTerm {Sigma : Type} : RuleLHS Sigma -> Term Sigma OVar
  | .shallow root args => .app root args
  | .deep root leftArgs lookRoot lookArgs rightArgs => .app root (leftArgs ++ [.app lookRoot lookArgs] ++ rightArgs)

/-- Root symbol of a `RuleLHS`. -/
def RuleLHS.rootSym {Sigma : Type} : RuleLHS Sigma -> Sigma
  | .shallow root _ => root
  | .deep root _ _ _ _ => root

/-- Order of a `RuleLHS` root symbol. -/
def RuleLHS.rootOrder {Sigma : Type} (sym : OrdSym Sigma) (lhs : RuleLHS Sigma) : Nat := sym.ord lhs.rootSym

/-- `termOrder sym lhs.toTerm = lhs.rootOrder sym`. -/
theorem RuleLHS.termOrder_toTerm {Sigma : Type} (sym : OrdSym Sigma) (lhs : RuleLHS Sigma) :
    termOrder sym lhs.toTerm = lhs.rootOrder sym := by
  cases lhs <;> rfl

/-- Whether a `RuleLHS` is a deep rule. -/
def RuleLHS.isDeep {Sigma : Type} : RuleLHS Sigma -> Bool
  | .shallow _ _ => false
  | .deep _ _ _ _ _ => true

/-- Whether a `RuleLHS` is flat (every argument and lookahead argument is a variable). -/
def RuleLHS.isFlat {Sigma : Type} : RuleLHS Sigma -> Bool
  | .shallow _ args => args.all Term.isVar
  | .deep _ leftArgs _ lookArgs rightArgs =>
      leftArgs.all Term.isVar && lookArgs.all Term.isVar && rightArgs.all Term.isVar

/-- Whether an argument `u` is either a variable or `r`-ground (`Section 3`). -/
def IsVarOrRelGround {Sigma : Type} (u r : Term Sigma OVar) : Prop :=
  (Exists (fun x => u = .var x)) \/ RelGround u r

/-- Decidable check for `IsVarOrRelGround u r`. -/
def isVarOrRelGroundB {Sigma : Type} (u r : Term Sigma OVar) : Bool := u.isVar || relGroundB u r

/-- `isVarOrRelGroundB u r = true` iff `IsVarOrRelGround u r`. -/
theorem isVarOrRelGroundB_eq_true_iff {Sigma : Type} (u r : Term Sigma OVar) :
    isVarOrRelGroundB u r = true <-> IsVarOrRelGround u r := by
  unfold isVarOrRelGroundB IsVarOrRelGround; rw [Bool.or_eq_true, relGroundB_eq_true_iff]; constructor
  . intro h; cases h with
    | inl hvis => cases u with | var x => exact Or.inl (Exists.intro x rfl) | app _ _ => simp [Term.isVar] at hvis
    | inr hrg => exact Or.inr hrg
  . intro h; cases h with
    | inl hv => match hv with | Exists.intro _ hx => subst hx; exact Or.inl rfl
    | inr hrg => exact Or.inr hrg

/-- AOTPS rewrite rule `src, lhs -> dst, rhs`. -/
structure AOTPSRule {Sigma : Type} (sym : OrdSym Sigma) (P : Type) where
  -- Source control location `p`.
  src : P
  -- Left-hand side shallow or deep pattern.
  lhs : RuleLHS Sigma
  -- Target set of control locations `S`.
  dst : List P
  -- Right-hand side pattern `r`.
  rhs : Term Sigma OVar

/-- Well-formedness of an AOTPS rewrite rule (`Section 3`):
    arity, left-linearity, `V(rhs) <= V(lhs)`, order bound, shallow/deep argument
    constraint, and the ordering condition on deep rules. -/
def AOTPSRule.WellFormed {Sigma P : Type} {sym : OrdSym Sigma} (orderBound : Nat) (rl : AOTPSRule sym P) : Prop :=
  rl.lhs.toTerm.WellArity sym.rank /\
  rl.rhs.WellArity sym.rank /\
  IsLinearTerm rl.lhs.toTerm /\
  (forall x : OVar, rl.rhs.hasVar x -> rl.lhs.toTerm.hasVar x) /\
  (forall x : OVar, rl.lhs.toTerm.hasVar x -> x.order <= orderBound) /\
  match rl.lhs with
  | .shallow _ args => forall u, Membership.mem args u -> IsVarOrRelGround u rl.rhs
  | .deep _ leftArgs lookRoot lookArgs rightArgs =>
      (forall u, Membership.mem (leftArgs ++ rightArgs) u -> IsVarOrRelGround u rl.rhs) /\
      (forall v, Membership.mem lookArgs v -> IsVarOrRelGround v rl.rhs) /\
      (forall u, Membership.mem (leftArgs ++ rightArgs) u ->
        termOrder sym u <= sym.ord lookRoot -> RelGround u rl.rhs)

/-- Alternating ordered tree-pushdown system (`AOTPS`) of order `orderBound`. -/
structure AOTPS (Sigma P : Type) where
  -- Order bound `n` of the system.
  orderBound : Nat
  -- Ordered ranked alphabet signature.
  sym : OrdSym Sigma
  -- All alphabet symbols have order at most `orderBound`.
  sym_order_le : forall a : Sigma, sym.ord a <= orderBound
  -- Finite list of rewrite rules.
  rules : List (AOTPSRule sym P)
  -- Every rule satisfies the AOTPS well-formedness and ordering condition.
  rules_wf : forall rl : AOTPSRule sym P, Membership.mem rules rl -> rl.WellFormed orderBound

/-- AOTPS configuration `(p, t)` with control location `p` and ground tree `t`. -/
abbrev AOTPSConfig {Sigma : Type} (sym : OrdSym Sigma) (P : Type) : Type := Prod P (GTree sym)

/-- One-step root rewriting relation `(p, t) ->_S U` for an AOTPS. -/
def StepCfg {Sigma P : Type} (sys : AOTPS Sigma P)
    (c : AOTPSConfig sys.sym P) (U : List (AOTPSConfig sys.sym P)) : Prop :=
  Exists (fun rl : AOTPSRule sys.sym P =>
    Membership.mem sys.rules rl /\ rl.src = c.1 /\
    Exists (fun sigma : Subst Sigma OVar =>
      GroundSubstOn sys.sym rl.lhs.toTerm.hasVar sigma /\
      c.2.term = rl.lhs.toTerm.subst sigma /\
      Exists (fun u : GTree sys.sym => u.term = rl.rhs.subst sigma /\ U = rl.dst.map (fun q => (q, u)))))

/-- Alternating configuration-set step relation `A ->_1 B` (`Preliminaries`),
    cast as an `ARS` from `PNP.Huet80AbstractRewritingCore`. -/
def AltStepSet {Sigma P : Type} (sys : AOTPS Sigma P) : ARS (AOTPSConfig sys.sym P -> Prop) :=
  fun A B => forall c : AOTPSConfig sys.sym P, A c ->
    B c \/ Exists (fun U : List (AOTPSConfig sys.sym P) =>
      StepCfg sys c U /\ forall u : AOTPSConfig sys.sym P, Membership.mem U u -> B u)

/-- Backward reachability set `Pre*(target)` anchored on `Huet80.RedStar`. -/
def PreStar {Sigma P : Type} (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) (c : AOTPSConfig sys.sym P) : Prop :=
  RedStar (AltStepSet sys) (fun x => x = c) target

/-- Inductive single-configuration backward reachability closure. -/
inductive IndPreStar {Sigma P : Type} (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) : AOTPSConfig sys.sym P -> Prop where
  -- Target configurations belong to `Pre*` in zero steps.
  | base {c : AOTPSConfig sys.sym P} : target c -> IndPreStar sys target c
  -- Predecessor step: `c ->_S U` with every `u in U` in `IndPreStar`.
  | step {c : AOTPSConfig sys.sym P} {U : List (AOTPSConfig sys.sym P)} :
      StepCfg sys c U -> (forall u, Membership.mem U u -> IndPreStar sys target u) ->
      IndPreStar sys target c

/-- Step-bounded inductive backward reachability `IndPreStarN sys target d c` (`<= d` steps). -/
inductive IndPreStarN {Sigma P : Type} (sys : AOTPS Sigma P)
    (target : AOTPSConfig sys.sym P -> Prop) : Nat -> AOTPSConfig sys.sym P -> Prop where
  -- Any target configuration is reachable in at most `d` steps.
  | base {d : Nat} {c : AOTPSConfig sys.sym P} : target c -> IndPreStarN sys target d c
  -- Step from `c` to `U` where every branch finishes within `d` steps.
  | step {d : Nat} {c : AOTPSConfig sys.sym P} {U : List (AOTPSConfig sys.sym P)} :
      StepCfg sys c U -> (forall u, Membership.mem U u -> IndPreStarN sys target d u) ->
      IndPreStarN sys target (d + 1) c

/-- Monotonicity of `IndPreStarN` in the step bound `d`. -/
theorem indPreStarN_mono {Sigma P : Type} {sys : AOTPS Sigma P} {target : AOTPSConfig sys.sym P -> Prop} :
    forall {d1 d2 : Nat}, d1 <= d2 -> forall {c : AOTPSConfig sys.sym P},
      IndPreStarN sys target d1 c -> IndPreStarN sys target d2 c
  | 0, _, _, _, h => by cases h with | base ht => exact IndPreStarN.base ht
  | _ + 1, 0, hle, _, _ => False.elim (Nat.not_lt_zero _ hle)
  | _ + 1, _ + 1, hle, _, h => by
      cases h with
      | base ht => exact IndPreStarN.base ht
      | step hstep hsub =>
          exact IndPreStarN.step hstep (fun u hu => indPreStarN_mono (Nat.le_of_succ_le_succ hle) (hsub u hu))

/-- Equivalence between unbounded `IndPreStar` and existential `IndPreStarN`. -/
theorem indPreStar_iff_exists_indPreStarN {Sigma P : Type} {sys : AOTPS Sigma P}
    {target : AOTPSConfig sys.sym P -> Prop} {c : AOTPSConfig sys.sym P} :
    IndPreStar sys target c <-> Exists (fun d : Nat => IndPreStarN sys target d c) := by
  constructor
  . intro h
    induction h with
    | base ht => exact Exists.intro 0 (IndPreStarN.base ht)
    | @step c U hstep _ ih =>
        match exists_witnessList (fun u hu => ih u hu) with
        | Exists.intro ds hds =>
            refine Exists.intro (listMax ds + 1) (IndPreStarN.step hstep (fun u hu => ?_))
            match listRel_mem_left hds hu with
            | Exists.intro d (And.intro hdMem hnd) => exact indPreStarN_mono (mem_le_listMax hdMem) hnd
  . intro h
    match h with
    | Exists.intro d hd =>
        clear h; induction hd with
        | base ht => exact IndPreStar.base ht
        | step hstep _ ih => exact IndPreStar.step hstep ih

/-- Pointwise lifting of `IndPreStar` to configuration-set steps `AltStepSet`. -/
theorem altStepSet_preserves_indPreStar {Sigma P : Type} {sys : AOTPS Sigma P}
    {target A B : AOTPSConfig sys.sym P -> Prop}
    (hstep : AltStepSet sys A B) (hB : forall c, B c -> IndPreStar sys target c) :
    forall c, A c -> IndPreStar sys target c := by
  intro c hc; cases hstep c hc with
  | inl hcB => exact hB c hcB
  | inr hUex =>
      match hUex with | Exists.intro U (And.intro hU hUB) => exact IndPreStar.step hU (fun u hu => hB u (hUB u hu))

/-- Head-first closure helper for `RedStar (AltStepSet sys)` reaching `IndPreStar`. -/
theorem redStar_altStepSet_to_indPreStar {Sigma P : Type} {sys : AOTPS Sigma P}
    {target : AOTPSConfig sys.sym P -> Prop}
    {A B : AOTPSConfig sys.sym P -> Prop} (hred : RedStar (AltStepSet sys) A B) :
    (forall x, B x -> IndPreStar sys target x) -> forall x, A x -> IndPreStar sys target x :=
  @RedStar.induction_head _ (AltStepSet sys)
    (fun X Y => (forall x, Y x -> IndPreStar sys target x) -> forall x, X x -> IndPreStar sys target x)
    (fun _ h x hx => h x hx)
    (fun h1 _ ih h x hx => altStepSet_preserves_indPreStar h1 (ih h) x hx)
    A B hred

/-- Left-monotonicity helper for `RedStar (AltStepSet sys)`. -/
private theorem redStar_altStepSet_left_or {Sigma P : Type} {sys : AOTPS Sigma P}
    {A1 A2 B : AOTPSConfig sys.sym P -> Prop} (h1 : RedStar (AltStepSet sys) A1 B) :
    RedStar (AltStepSet sys) A2 B -> RedStar (AltStepSet sys) (fun x => A1 x \/ A2 x) B :=
  @RedStar.induction_head _ (AltStepSet sys)
    (fun X Y => RedStar (AltStepSet sys) A2 Y -> RedStar (AltStepSet sys) (fun x => X x \/ A2 x) Y)
    (fun Y h2 =>
      @RedStar.induction_head _ (AltStepSet sys)
        (fun Z W => RedStar (AltStepSet sys) (fun x => W x \/ Z x) W)
        (fun _ => RedStar.single (fun _ hx => Or.inl (match hx with | Or.inl h => h | Or.inr h => h)))
        (fun hs2 _ ih2 => RedStar.head (fun x hx => match hx with
          | Or.inl hxb => Or.inl (Or.inl hxb)
          | Or.inr hxa => match hs2 x hxa with
            | Or.inl hy => Or.inl (Or.inr hy)
            | Or.inr (Exists.intro U (And.intro hU hUY)) =>
                Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inr (hUY u hu))))) ih2)
        A2 Y h2)
    (fun hs1 _ ih1 h2 => RedStar.head (fun x hx => match hx with
      | Or.inl hxa => match hs1 x hxa with
        | Or.inl hy => Or.inl (Or.inl hy)
        | Or.inr (Exists.intro U (And.intro hU hUY)) =>
            Or.inr (Exists.intro U (And.intro hU (fun u hu => Or.inl (hUY u hu))))
      | Or.inr hxa2 => Or.inl (Or.inr hxa2)) (ih1 h2))
    A1 B h1

/-- Disjunction union closure for `RedStar (AltStepSet sys)` into `target`. -/
theorem redStar_altStepSet_union {Sigma P : Type} {sys : AOTPS Sigma P} {A1 A2 B : AOTPSConfig sys.sym P -> Prop}
    (h1 : RedStar (AltStepSet sys) A1 B) (h2 : RedStar (AltStepSet sys) A2 B) :
    RedStar (AltStepSet sys) (fun x => A1 x \/ A2 x) B :=
  redStar_altStepSet_left_or h1 h2

/-- Equivalence between `PreStar` (via `Huet80.RedStar`) and `IndPreStar`. -/
theorem preStar_iff_indPreStar {Sigma P : Type} {sys : AOTPS Sigma P}
    {target : AOTPSConfig sys.sym P -> Prop} {c : AOTPSConfig sys.sym P} :
    PreStar sys target c <-> IndPreStar sys target c := by
  constructor
  . intro hpre; exact redStar_altStepSet_to_indPreStar hpre (fun _ hx => IndPreStar.base hx) c rfl
  . intro hind
    induction hind with
    | base ht => exact RedStar.single (fun _ hx => Or.inl (by subst hx; exact ht))
    | @step c U hstep _ ih =>
        have hlist : forall V : List (AOTPSConfig sys.sym P),
            (forall u, Membership.mem V u -> PreStar sys target u) ->
            RedStar (AltStepSet sys) (fun x => Membership.mem V x) target := by
          intro V hV; induction V with
          | nil => exact RedStar.single (fun _ hx => False.elim (List.not_mem_nil hx))
          | cons v vs ihv =>
              have hcomb := redStar_altStepSet_union (hV v (List.mem_cons_self ..))
                (ihv (fun u hu => hV u (List.mem_cons_of_mem v hu)))
              have heqSet : (fun x => Membership.mem (v :: vs) x) = (fun x => x = v \/ Membership.mem vs x) :=
                funext (fun _ => propext List.mem_cons)
              rw [heqSet]; exact hcomb
        exact RedStar.head
          (fun x hx => Or.inr (Exists.intro U (And.intro (by subst hx; exact hstep) (fun _ hu => hu))))
          (hlist U ih)

/-- Accumulator-free pattern matcher for linear patterns against ground terms. -/
def matchPattern {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma) :
    Term Sigma OVar -> Term Sigma OVar -> Option (List (Prod OVar (Term Sigma OVar)))
  | .var x, t => if termOrder sym t == x.order then some [(x, t)] else none
  | .app a ps, .app b ts => if a == b && ps.length == ts.length then matchList ps ts else none
  | .app _ _, .var _ => none
where
  -- Match pattern argument list pairwise against term argument list.
  matchList : List (Term Sigma OVar) -> List (Term Sigma OVar) ->
      Option (List (Prod OVar (Term Sigma OVar)))
    | [], [] => some []
    | p :: ps, t :: ts =>
        match matchPattern sym p t with
        | none => none
        | some b1 => match matchList ps ts with | none => none | some b2 => some (b1 ++ b2)
    | _, _ => none

/-- Convert an environment association list to a substitution `Subst Sigma OVar`. -/
def envToSubst {Sigma : Type} (env : List (Prod OVar (Term Sigma OVar))) : Subst Sigma OVar :=
  fun x => match env.find? (fun pr => pr.1 == x) with | some pr => pr.2 | none => .var x

/-- If `env1` finds `(x, u)` at `pr`, `env1 ++ env2` finds `pr` as well. -/
theorem find_append_left_of_mem {Sigma : Type} (env1 env2 : List (Prod OVar (Term Sigma OVar)))
    (x : OVar) (pr : Prod OVar (Term Sigma OVar))
    (hf : env1.find? (fun q => q.1 == x) = some pr) :
    (env1 ++ env2).find? (fun q => q.1 == x) = some pr := by
  induction env1 with
  | nil => simp at hf
  | cons p1 _ ih =>
      simp only [List.cons_append, List.find?]; simp only [List.find?] at hf
      cases hp : (p1.1 == x) with | false => rw [hp] at hf; exact ih hf | true => rw [hp] at hf; exact hf

/-- If `x` does not occur as a key in `env1`, `find?` skips `env1` in `env1 ++ env2`. -/
theorem find_append_right_of_not_mem {Sigma : Type} (env1 env2 : List (Prod OVar (Term Sigma OVar)))
    (x : OVar) (hnot : forall pr, Membership.mem env1 pr -> Not (pr.1 = x)) :
    (env1 ++ env2).find? (fun q => q.1 == x) = env2.find? (fun q => q.1 == x) := by
  induction env1 with
  | nil => rfl
  | cons p1 _ ih =>
      simp only [List.cons_append, List.find?]
      have hne : (p1.1 == x) = false := by
        cases h : (p1.1 == x) with
        | false => rfl
        | true => exact False.elim (hnot p1 (List.mem_cons_self ..) (beq_iff_eq.mp h))
      rw [hne]; exact ih (fun pr hpr => hnot pr (List.mem_cons_of_mem p1 hpr))

/-- Inductive step helper for `matchList` soundness. -/
private theorem matchList_sound {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma) :
    forall (ps' ts' : List (Term Sigma OVar)) (env' : List (Prod OVar (Term Sigma OVar))),
      (forall p', Membership.mem ps' p' -> forall t' env'',
        p'.WellArity sym.rank -> IsLinearTerm p' -> t'.WellArity sym.rank -> t'.Ground ->
        matchPattern sym p' t' = some env'' ->
        (forall pr : Prod OVar (Term Sigma OVar), Membership.mem env'' pr ->
          p'.hasVar pr.1 /\ pr.2.WellArity sym.rank /\ termOrder sym pr.2 = pr.1.order /\ pr.2.Ground) /\
        (forall x, p'.hasVar x -> exists u, env''.find? (fun q => q.1 == x) = some (x, u)) /\
        t' = p'.subst (envToSubst env'')) ->
      ps'.length = ts'.length -> (forall u, Membership.mem ps' u -> u.WellArity sym.rank) ->
      (ps'.flatMap Term.varList).Nodup -> (forall u, Membership.mem ts' u -> u.WellArity sym.rank) ->
      (forall u, Membership.mem ts' u -> u.Ground) -> matchPattern.matchList sym ps' ts' = some env' ->
      (forall pr : Prod OVar (Term Sigma OVar), Membership.mem env' pr ->
        (exists p', Membership.mem ps' p' /\ p'.hasVar pr.1) /\
        pr.2.WellArity sym.rank /\ termOrder sym pr.2 = pr.1.order /\ pr.2.Ground) /\
      (forall x, (exists p', Membership.mem ps' p' /\ p'.hasVar x) ->
        exists u, env'.find? (fun q => q.1 == x) = some (x, u)) /\
      ts' = ps'.map (Term.subst (envToSubst env'))
  | [], [], env', _, _, _, _, _, _, hm' => by
      simp only [matchPattern.matchList, Option.some.injEq] at hm'; subst hm'
      exact And.intro (fun _ h => False.elim (List.not_mem_nil h))
        (And.intro (fun _ hex => match hex with
          | Exists.intro _ (And.intro hp' _) => False.elim (List.not_mem_nil hp')) rfl)
  | [], _ :: _, _, _, hl, _, _, _, _, _ => False.elim (by cases hl)
  | _ :: _, [], _, _, hl, _, _, _, _, _ => False.elim (by cases hl)
  | p1 :: ps1, t1 :: ts1, env', ihp', hl, hps', hnd', hts', hgs', hm' => by
      simp only [matchPattern.matchList] at hm'; cases hm1 : matchPattern sym p1 t1 with
      | none => rw [hm1] at hm'; simp at hm'
      | some b1 =>
          rw [hm1] at hm'; cases hm2 : matchPattern.matchList sym ps1 ts1 with
          | none => rw [hm2] at hm'; simp at hm'
          | some b2 =>
              rw [hm2] at hm'; simp only [Option.some.injEq] at hm'; subst hm'
              simp only [List.flatMap_cons] at hnd'; have hndSp := nodup_append_left_right hnd'
              have hdisj := List.nodup_append.mp hnd'
              have h1 := ihp' p1 (List.mem_cons_self ..) t1 b1 (hps' p1 (List.mem_cons_self ..)) hndSp.1
                (hts' t1 (List.mem_cons_self ..)) (hgs' t1 (List.mem_cons_self ..)) hm1
              have h2 := matchList_sound sym ps1 ts1 b2 (fun q hq => ihp' q (List.mem_cons_of_mem p1 hq))
                (Nat.succ.inj hl) (fun u hu => hps' u (List.mem_cons_of_mem p1 hu)) hndSp.2
                (fun u hu => hts' u (List.mem_cons_of_mem t1 hu))
                (fun u hu => hgs' u (List.mem_cons_of_mem t1 hu)) hm2
              refine And.intro (fun pr hpr => ?_) (And.intro (fun x hx => ?_) ?_)
              . cases List.mem_append.mp hpr with
                | inl hpr1 =>
                    exact And.intro (Exists.intro p1 (And.intro (List.mem_cons_self ..) (h1.1 pr hpr1).1))
                      (h1.1 pr hpr1).2
                | inr hpr2 =>
                    match h2.1 pr hpr2 with
                    | And.intro (Exists.intro u (And.intro hu hxu)) hrest =>
                        exact And.intro (Exists.intro u (And.intro (List.mem_cons_of_mem p1 hu) hxu)) hrest
              . match hx with
                | Exists.intro u (And.intro hu hxu) =>
                    cases List.mem_cons.mp hu with
                    | inl heq =>
                        subst heq
                        match h1.2.1 x hxu with
                        | Exists.intro w hw => exact Exists.intro w (find_append_left_of_mem b1 b2 x (x, w) hw)
                    | inr htail =>
                        have hnot1 : forall pr, Membership.mem b1 pr -> Not (pr.1 = x) := by
                          intro pr hpr heqx; subst heqx; exact hdisj.2.2 pr.1 (h1.1 pr hpr).1 pr.1
                            (List.mem_flatMap.mpr (Exists.intro u (And.intro htail hxu))) rfl
                        rw [find_append_right_of_not_mem b1 b2 x hnot1]
                        exact h2.2.1 x (Exists.intro u (And.intro htail hxu))
              . have ht1_eq : t1 = p1.subst (envToSubst (b1 ++ b2)) := by
                  rw [h1.2.2]; apply Term.subst_congr; intro x hx
                  match h1.2.1 x hx with
                  | Exists.intro w hw => simp [envToSubst, hw, find_append_left_of_mem b1 b2 x (x, w) hw]
                have hts1_eq : ts1 = ps1.map (Term.subst (envToSubst (b1 ++ b2))) := by
                  rw [h2.2.2]; apply List.map_congr_left; intro u hu; apply Term.subst_congr; intro x hxu
                  have hnot1 : forall pr, Membership.mem b1 pr -> Not (pr.1 = x) := by
                    intro pr hpr heqx; subst heqx; exact hdisj.2.2 pr.1 (h1.1 pr hpr).1 pr.1
                      (List.mem_flatMap.mpr (Exists.intro u (And.intro hu hxu))) rfl
                  simp [envToSubst, find_append_right_of_not_mem b1 b2 x hnot1]
                simp [List.map_cons, ht1_eq, hts1_eq]

/-- Soundness of `matchPattern` on linear well-arity patterns against ground terms. -/
theorem matchPattern_sound {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma) :
    forall (p t : Term Sigma OVar) (env : List (Prod OVar (Term Sigma OVar))),
      p.WellArity sym.rank -> IsLinearTerm p -> t.WellArity sym.rank -> t.Ground ->
      matchPattern sym p t = some env ->
      (forall pr : Prod OVar (Term Sigma OVar), Membership.mem env pr ->
        p.hasVar pr.1 /\ pr.2.WellArity sym.rank /\ termOrder sym pr.2 = pr.1.order /\ pr.2.Ground) /\
      (forall x, p.hasVar x -> exists u, env.find? (fun q => q.1 == x) = some (x, u)) /\
      t = p.subst (envToSubst env) := by
  intro p; induction p using Term.ind with
  | hvar x =>
      intro t env _ _ hwt hgt hm; simp only [matchPattern] at hm; cases hord : (termOrder sym t == x.order) with
      | false => rw [hord] at hm; simp at hm
      | true =>
          rw [hord] at hm; simp only [ite_true, Option.some.injEq] at hm; subst hm
          refine And.intro (fun pr hpr => ?_) (And.intro (fun y hy => ?_) ?_)
          . simp only [List.mem_singleton] at hpr; subst hpr
            exact And.intro (by simp [Term.hasVar]) (And.intro hwt (And.intro (beq_iff_eq.mp hord) hgt))
          . simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hy; subst hy
            exact Exists.intro t (by simp [List.find?])
          . simp [Term.subst_var, envToSubst, List.find?]
  | happ a ps ih =>
      intro t env hwp hlin hwt hgt hm; cases t with
      | var _ => simp [matchPattern] at hm
      | app b ts =>
          simp only [matchPattern] at hm; cases hab : (a == b && ps.length == ts.length) with
          | false => rw [hab] at hm; simp at hm
          | true =>
              rw [hab] at hm; simp only [ite_true] at hm; have hpair := (Bool.and_eq_true _ _).mp hab
              have ha : a = b := beq_iff_eq.mp hpair.1; subst ha
              cases hwp with | app _ hps => cases hwt with | app _ hts =>
              have hgtList : forall u, Membership.mem ts u -> u.Ground := by
                intro u hu; unfold Term.Ground at hgt
                simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hgt; exact hgt u hu
              have hlinPs : (ps.flatMap Term.varList).Nodup := by
                unfold IsLinearTerm at hlin; simp only [Term.varList_app] at hlin; exact hlin
              have hres := matchList_sound sym ps ts env ih (beq_iff_eq.mp hpair.2) hps hlinPs hts hgtList hm
              refine And.intro (fun pr hpr => ?_) (And.intro (fun x hx => ?_) ?_)
              . match hres.1 pr hpr with
                | And.intro (Exists.intro u (And.intro hu hxu)) hrest =>
                    exact And.intro (by
                      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                      exact Exists.intro u (And.intro hu hxu)) hrest
              . simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx; exact hres.2.1 x hx
              . simp only [Term.subst_app, hres.2.2]

/-- Extract `GroundSubstOn sym p.hasVar (envToSubst env)` from `matchPattern_sound`. -/
theorem matchPattern_groundSubstOn {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma)
    {p t : Term Sigma OVar} {env : List (Prod OVar (Term Sigma OVar))}
    (hwp : p.WellArity sym.rank) (hlin : IsLinearTerm p) (hwt : t.WellArity sym.rank) (hgt : t.Ground)
    (hm : matchPattern sym p t = some env) :
    GroundSubstOn sym p.hasVar (envToSubst env) /\ t = p.subst (envToSubst env) := by
  match matchPattern_sound sym p t env hwp hlin hwt hgt hm with
  | And.intro hv (And.intro hbinds heq) =>
      refine And.intro (fun x hx => ?_) heq
      match hbinds x hx with
      | Exists.intro u hu =>
          have hprops := (hv (x, u) (List.mem_of_find?_eq_some hu)).2; simpa [envToSubst, hu] using hprops

/-- Inductive step helper for `matchList` completeness. -/
private theorem matchList_complete {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma)
    (sigma : Subst Sigma OVar) :
    forall ps' : List (Term Sigma OVar),
      (forall p', Membership.mem ps' p' -> p'.WellArity sym.rank -> IsLinearTerm p' ->
        GroundSubstOn sym p'.hasVar sigma ->
        Exists (fun env : List (Prod OVar (Term Sigma OVar)) =>
          matchPattern sym p' (p'.subst sigma) = some env /\
          (forall x, p'.hasVar x -> envToSubst env x = sigma x))) ->
      (forall u, Membership.mem ps' u -> u.WellArity sym.rank) -> (ps'.flatMap Term.varList).Nodup ->
      GroundSubstOn sym (fun x => exists u, Membership.mem ps' u /\ u.hasVar x) sigma ->
      Exists (fun env : List (Prod OVar (Term Sigma OVar)) =>
        matchPattern.matchList sym ps' (ps'.map (Term.subst sigma)) = some env /\
        (forall x, (exists u, Membership.mem ps' u /\ u.hasVar x) -> envToSubst env x = sigma x))
  | [], _, _, _, _ => Exists.intro [] (And.intro rfl (fun _ hex => match hex with
      | Exists.intro _ (And.intro hu _) => False.elim (List.not_mem_nil hu)))
  | p1 :: ps1, ih', hps', hnd', hs' => by
      simp only [List.flatMap_cons] at hnd'; have hndSp := nodup_append_left_right hnd'
      have hdisj := List.nodup_append.mp hnd'
      have hs1 : GroundSubstOn sym p1.hasVar sigma :=
        hs'.mono (fun x hx => Exists.intro p1 (And.intro (List.mem_cons_self ..) hx))
      have hsRest : GroundSubstOn sym (fun x => exists u, Membership.mem ps1 u /\ u.hasVar x) sigma :=
        hs'.mono (fun x hex => match hex with
          | Exists.intro u (And.intro hu hxu) => Exists.intro u (And.intro (List.mem_cons_of_mem p1 hu) hxu))
      have hp1_wa := hps' p1 (List.mem_cons_self ..)
      match ih' p1 (List.mem_cons_self ..) hp1_wa hndSp.1 hs1,
          matchList_complete sym sigma ps1 (fun q hq => ih' q (List.mem_cons_of_mem p1 hq))
            (fun u hu => hps' u (List.mem_cons_of_mem p1 hu)) hndSp.2 hsRest with
      | Exists.intro b1 (And.intro hm1 hagree1), Exists.intro b2 (And.intro hm2 hagree2) =>
          have hp1_sub_wa : (p1.subst sigma).WellArity sym.rank :=
            Term.subst_wellArity hp1_wa (fun z hz => (hs1 z hz).1)
          have hp1_sub_g : (p1.subst sigma).Ground := Term.ground_subst (fun z hz => (hs1 z hz).2.2)
          have hsnd1 := matchPattern_sound sym p1 (p1.subst sigma) b1 hp1_wa hndSp.1 hp1_sub_wa hp1_sub_g hm1
          have hb1_vars : forall pr : Prod OVar (Term Sigma OVar),
              Membership.mem b1 pr -> p1.hasVar pr.1 := fun pr hpr => (hsnd1.1 pr hpr).1
          refine Exists.intro (b1 ++ b2) (And.intro ?_ (fun x hx => ?_))
          . rw [List.map_cons, matchPattern.matchList, hm1, hm2]
          . match hx with
            | Exists.intro u (And.intro hu hxu) =>
                cases List.mem_cons.mp hu with
                | inl heq =>
                    subst heq
                    match hsnd1.2.1 x hxu with
                    | Exists.intro w hw =>
                        have hfind := find_append_left_of_mem b1 b2 x (x, w) hw; simp only [envToSubst, hfind]
                        have hsub := hagree1 x hxu; simp only [envToSubst, hw] at hsub; exact hsub
                | inr htail =>
                    have hnot1 : forall pr, Membership.mem b1 pr -> Not (pr.1 = x) := by
                      intro pr hpr heqx; subst heqx; exact hdisj.2.2 pr.1 (hb1_vars pr hpr) pr.1
                        (List.mem_flatMap.mpr (Exists.intro u (And.intro htail hxu))) rfl
                    simp only [envToSubst, find_append_right_of_not_mem b1 b2 x hnot1]
                    exact hagree2 x (Exists.intro u (And.intro htail hxu))

/-- Completeness of `matchPattern` on linear well-arity patterns under `GroundSubstOn`. -/
theorem matchPattern_complete {Sigma : Type} [DecidableEq Sigma] (sym : OrdSym Sigma) (sigma : Subst Sigma OVar) :
    forall p : Term Sigma OVar, p.WellArity sym.rank -> IsLinearTerm p ->
      GroundSubstOn sym p.hasVar sigma ->
      Exists (fun env : List (Prod OVar (Term Sigma OVar)) =>
        matchPattern sym p (p.subst sigma) = some env /\
        (forall x, p.hasVar x -> envToSubst env x = sigma x)) := by
  intro p; induction p using Term.ind with
  | hvar y =>
      intro _ _ hs; have hsy := hs y (by simp [Term.hasVar])
      have hord : (termOrder sym (sigma y) == y.order) = true := beq_iff_eq.mpr hsy.2.1
      refine Exists.intro [(y, sigma y)] (And.intro (by simp [matchPattern, Term.subst_var, hord]) ?_)
      intro x hx; simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx; subst hx
      simp [envToSubst, List.find?]
  | happ a ps ih =>
      intro hwa hlin hs; cases hwa with
      | app _ hps =>
          have hsL : GroundSubstOn sym (fun x => exists u, Membership.mem ps u /\ u.hasVar x) sigma :=
            hs.mono (fun x hex => match hex with
              | Exists.intro u (And.intro hu hxu) => by
                  simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                  exact Exists.intro u (And.intro hu hxu))
          have hlinPs : (ps.flatMap Term.varList).Nodup := by
            unfold IsLinearTerm at hlin; simp only [Term.varList_app] at hlin; exact hlin
          match matchList_complete sym sigma ps ih hps hlinPs hsL with
          | Exists.intro env (And.intro hm hagree) =>
              refine Exists.intro env (And.intro ?_ (fun x hx => ?_))
              . rw [Term.subst_app]
                simp only [matchPattern, beq_self_eq_true, List.length_map, Bool.and_self, ite_true]; exact hm
              . simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx; exact hagree x hx

/-- Boolean decision procedure for `Term.WellArity sym.rank t`. -/
def wellArityB {Sigma : Type} (sym : OrdSym Sigma) : Term Sigma OVar -> Bool
  | .var _ => true
  | .app a ts => (ts.length == sym.rank a) && wellArityListB ts
where
  -- Check arity across a list of child terms.
  wellArityListB : List (Term Sigma OVar) -> Bool
    | [] => true
    | t :: ts => wellArityB sym t && wellArityListB ts

/-- `wellArityB sym t = true` iff `t.WellArity sym.rank`. -/
theorem wellArityB_eq_true_iff {Sigma : Type} (sym : OrdSym Sigma) :
    forall t : Term Sigma OVar, wellArityB sym t = true <-> t.WellArity sym.rank := by
  intro t; induction t using Term.ind with
  | hvar x => exact Iff.intro (fun _ => Term.WellArity.var x) (fun _ => rfl)
  | happ a ts ih =>
      have hlist : forall us : List (Term Sigma OVar),
          (forall u, Membership.mem us u -> (wellArityB sym u = true <-> u.WellArity sym.rank)) ->
          (wellArityB.wellArityListB sym us = true <->
            forall u, Membership.mem us u -> u.WellArity sym.rank) := by
        intro us ihu; induction us with
        | nil => exact Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => rfl)
        | cons u us' ihu2 =>
            simp only [wellArityB.wellArityListB, Bool.and_eq_true]
            have ihrest := ihu2 (fun v hv => ihu v (List.mem_cons_of_mem u hv)); constructor
            . intro hc v hv
              cases List.mem_cons.mp hv with
              | inl heq => subst heq; exact (ihu v (List.mem_cons_self ..)).mp hc.1
              | inr htail => exact ihrest.mp hc.2 v htail
            . intro hall
              exact And.intro ((ihu u (List.mem_cons_self ..)).mpr (hall u (List.mem_cons_self ..)))
                (ihrest.mpr (fun v hv => hall v (List.mem_cons_of_mem u hv)))
      simp only [wellArityB, Bool.and_eq_true, beq_iff_eq]; rw [hlist ts ih]
      exact Iff.intro (fun h => Term.WellArity.app h.1 h.2)
        (fun h => by cases h with | app h1 h2 => exact And.intro h1 h2)

/-- Boolean decision procedure for `Term.Ground t`. -/
def groundB {Sigma : Type} (t : Term Sigma OVar) : Bool := t.varList.isEmpty

/-- `groundB t = true` iff `t.Ground`. -/
theorem groundB_eq_true_iff {Sigma : Type} (t : Term Sigma OVar) : groundB t = true <-> t.Ground := by
  unfold groundB Term.Ground; cases t.varList <;> simp

/-- Computable successor-set enumeration `stepCfgList sys c` matching `StepCfg sys c U`. -/
def stepCfgList {Sigma P : Type} [DecidableEq Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (c : AOTPSConfig sys.sym P) : List (List (AOTPSConfig sys.sym P)) :=
  sys.rules.filterMap (fun rl =>
    if rl.src == c.1 then
      match matchPattern sys.sym rl.lhs.toTerm c.2.term with
      | none => none
      | some env =>
          let uTerm := rl.rhs.subst (envToSubst env); if hwa : wellArityB sys.sym uTerm = true then
            if hg : groundB uTerm = true then
              let u : GTree sys.sym :=
                { term := uTerm
                  wellArity := (wellArityB_eq_true_iff sys.sym uTerm).mp hwa
                  ground := (groundB_eq_true_iff uTerm).mp hg }
              some (rl.dst.map (fun q => (q, u)))
            else none
          else none
    else none)

/-- Exact equivalence between computable `stepCfgList sys c` and relational `StepCfg sys c U`. -/
theorem mem_stepCfgList_iff_stepCfg {Sigma P : Type} [DecidableEq Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (c : AOTPSConfig sys.sym P) (U : List (AOTPSConfig sys.sym P)) :
    Membership.mem (stepCfgList sys c) U <-> StepCfg sys c U := by
  unfold stepCfgList StepCfg; rw [List.mem_filterMap]; constructor
  . intro h
    match h with
    | Exists.intro rl (And.intro hrl hsome) =>
        cases hsrc : (rl.src == c.1) with
        | false => rw [hsrc] at hsome; simp at hsome
        | true =>
            rw [hsrc] at hsome; simp only [ite_true] at hsome
            cases hm : matchPattern sys.sym rl.lhs.toTerm c.2.term with
            | none => rw [hm] at hsome; simp at hsome
            | some env =>
                rw [hm] at hsome; have hwf := sys.rules_wf rl hrl
                match matchPattern_groundSubstOn sys.sym hwf.1 hwf.2.2.1 c.2.wellArity c.2.ground hm with
                | And.intro hsOn hmatch =>
                    let uTerm := rl.rhs.subst (envToSubst env)
                    have hwa : wellArityB sys.sym uTerm = true :=
                      (wellArityB_eq_true_iff sys.sym uTerm).mpr
                        (Term.subst_wellArity hwf.2.1 (fun x hx => (hsOn x (hwf.2.2.2.1 x hx)).1))
                    have hg : groundB uTerm = true :=
                      (groundB_eq_true_iff uTerm).mpr
                        (Term.ground_subst (fun x hx => (hsOn x (hwf.2.2.2.1 x hx)).2.2))
                    dsimp only at hsome
                    have hwa' : wellArityB sys.sym (Term.subst (envToSubst env) rl.rhs) = true := hwa
                    have hg' : groundB (Term.subst (envToSubst env) rl.rhs) = true := hg
                    rw [dite_eq_left hwa', dite_eq_left hg'] at hsome; injection hsome with hsomeEq
                    let u : GTree sys.sym :=
                      { term := uTerm
                        wellArity := (wellArityB_eq_true_iff sys.sym uTerm).mp hwa
                        ground := (groundB_eq_true_iff uTerm).mp hg }
                    exact Exists.intro rl (And.intro hrl (And.intro (beq_iff_eq.mp hsrc)
                      (Exists.intro (envToSubst env) (And.intro hsOn (And.intro hmatch
                        (Exists.intro u (And.intro rfl hsomeEq.symm)))))))
  . intro h
    match h with
    | Exists.intro rl (And.intro hrl (And.intro hsrc
        (Exists.intro sigma (And.intro hsOn (And.intro hmatch (Exists.intro u (And.intro huTerm hU))))))) =>
        refine Exists.intro rl (And.intro hrl ?_)
        simp only [beq_iff_eq.mpr hsrc, ite_true]; have hwf := sys.rules_wf rl hrl
        match matchPattern_complete sys.sym sigma rl.lhs.toTerm hwf.1 hwf.2.2.1 hsOn with
        | Exists.intro env (And.intro hm hagree) =>
            rw [hmatch, hm]
            have huEq : rl.rhs.subst (envToSubst env) = u.term := by
              rw [huTerm]; exact Term.subst_congr (fun x hx => hagree x (hwf.2.2.2.1 x hx))
            have hwa : wellArityB sys.sym (rl.rhs.subst (envToSubst env)) = true :=
              (wellArityB_eq_true_iff sys.sym _).mpr (by rw [huEq]; exact u.wellArity)
            have hg : groundB (rl.rhs.subst (envToSubst env)) = true :=
              (groundB_eq_true_iff _).mpr (by rw [huEq]; exact u.ground)
            dsimp only; rw [dite_eq_left hwa, dite_eq_left hg]
            have huTree : (GTree.mk (rl.rhs.subst (envToSubst env))
                ((wellArityB_eq_true_iff sys.sym _).mp hwa)
                ((groundB_eq_true_iff _).mp hg) : GTree sys.sym) = u := GTree.ext huEq
            rw [huTree, hU]

/-- Executable `d`-step backward reachability decider `preStarFuel sys target d c`. -/
def preStarFuel {Sigma P : Type} [DecidableEq Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (target : AOTPSConfig sys.sym P -> Bool) :
    Nat -> AOTPSConfig sys.sym P -> Bool
  | 0, c => target c
  | d + 1, c => target c || (stepCfgList sys c).any (fun U => U.all (fun u => preStarFuel sys target d u))

/-- Exact soundness and completeness of `preStarFuel` against `IndPreStarN`. -/
theorem preStarFuel_eq_true_iff {Sigma P : Type} [DecidableEq Sigma] [DecidableEq P]
    (sys : AOTPS Sigma P) (target : AOTPSConfig sys.sym P -> Bool) :
    forall (d : Nat) (c : AOTPSConfig sys.sym P),
      preStarFuel sys target d c = true <-> IndPreStarN sys (fun x => target x = true) d c
  | 0, c => by
      simp only [preStarFuel]
      exact Iff.intro (fun h => IndPreStarN.base h) (fun h => by cases h with | base ht => exact ht)
  | d + 1, c => by
      simp only [preStarFuel, Bool.or_eq_true, List.any_eq_true, List.all_eq_true]; constructor
      . intro h
        cases h with
        | inl ht => exact IndPreStarN.base ht
        | inr hex =>
            match hex with
            | Exists.intro U (And.intro hU hall) =>
                exact IndPreStarN.step ((mem_stepCfgList_iff_stepCfg sys c U).mp hU)
                  (fun u hu => (preStarFuel_eq_true_iff sys target d u).mp (hall u hu))
      . intro h
        cases h with
        | base ht => exact Or.inl ht
        | step hstep hsub =>
            exact Or.inr (Exists.intro _ (And.intro ((mem_stepCfgList_iff_stepCfg sys c _).mpr hstep)
              (fun u hu => (preStarFuel_eq_true_iff sys target d u).mpr (hsub u hu))))


end PNP.ClementePSW15
