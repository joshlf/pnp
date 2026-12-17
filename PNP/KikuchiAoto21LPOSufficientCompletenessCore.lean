/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Kikuchi and Aoto (2021): Many-Sorted Term Rewriting, Lexicographic Path Orders, and Foundations

Zero-Mathlib foundation for Kentaro Kikuchi and Takahito Aoto, *"Simple Derivation Systems for
Proving Sufficient Completeness of Non-Terminating Term Rewriting Systems"*, *41st FSTTCS 2021*,
LIPIcs Vol. 213, Article 49, pp. 49:1-49:15 (`doi:10.4230/LIPIcs.FSTTCS.2021.49`), built over
`PNP.Huet80AbstractRewritingCore`.

## Contents
1. **List, Membership, and Finite Well-Foundedness Helpers (Section 1):** `nat_strong_ind`,
   `NoDupList`, `ListRel2`, and `wf_of_finite_strictOrder`.
2. **Many-Sorted Signatures, Terms, Well-Sortedness, and Substitutions (Section 2):** `Signature`,
   `Var`, `Term`, `WellSorted`, `OnlySyms`, `IsCtorTerm`, `Subst`, `overrideVars`, `WellSortedSubst`,
   `GroundOn`, and `SubstOnlySyms`.
3. **Contexts, Rewrite Rules, TRSs, Sufficient Completeness, and Proposition 2 (Section 3):**
   `Context`, `Subterm`, `Rule`, `TRS`, `Step`, `step_iff_context`, `SC` (Definition 1), `GlobalSC`,
   `Terminating`, `QuasiReducible`, and **Proposition 2**.
4. **Lexicographic Path Order (Definition 3), Proposition 4, and Lemma 5 (Section 4):**
   `LexGt`, `lpoGt`, **Proposition 4** (irreflexivity, transitivity, monotonicity, stability,
   subterm property, `V(t) <= V(s)`, Buchholz-style well-foundedness `lpoGt_wf`), infinite non-WF
   necessity witness (`counterexample_nonwf_prec_breaks_lpo_wf`), `GlobalPrec`, and **Lemma 5**.
-/

set_option autoImplicit false

namespace PNP.KikuchiAoto21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Pure-ASCII List, Membership, and Finite Well-Foundedness Helpers -/

/-- Strong induction on natural numbers. -/
theorem nat_strong_ind {P : Nat -> Prop} (h : forall n, (forall m, m < n -> P m) -> P n) (n : Nat) : P n := by
  have haux : forall k m, m <= k -> P m := by
    intro k
    induction k with
    | zero => intro m hm; exact h m (fun j hj => by omega)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact haux n n (Nat.le_refl n)

/-- Membership in the empty list is false. -/
@[simp] theorem mem_nil_iff {a : Type} (x : a) : List.Mem x ([] : List a) <-> False :=
  Iff.intro (fun h => nomatch h) False.elim
/-- Membership in a cons cell decomposes into head equality or tail membership. -/
@[simp] theorem mem_cons_iff {a : Type} (x y : a) (xs : List a) :
    List.Mem x (y :: xs) <-> x = y \/ List.Mem x xs := List.mem_cons
/-- Membership in an appended list decomposes into membership in either component. -/
@[simp] theorem mem_append_iff {a : Type} (x : a) (xs ys : List a) :
    List.Mem x (xs ++ ys) <-> List.Mem x xs \/ List.Mem x ys := List.mem_append
/-- Membership in a mapped list holds iff some element of the input maps to the target. -/
@[simp] theorem mem_map_iff {a b : Type} (f : a -> b) (y : b) (xs : List a) :
    List.Mem y (xs.map f) <-> Exists fun x => List.Mem x xs /\ f x = y := List.mem_map
/-- Applying a function `f` preserves list membership under `List.map`. -/
theorem mem_map_of_mem {a b : Type} (f : a -> b) {x : a} {xs : List a} (h : List.Mem x xs) :
    List.Mem (f x) (xs.map f) := (mem_map_iff f (f x) xs).mpr (Exists.intro x (And.intro h rfl))

/-- A list has no duplicate elements (`NoDupList`). -/
inductive NoDupList {a : Type} : List a -> Prop where
  | nil : NoDupList []
  | cons {x : a} {xs : List a} : Not (List.Mem x xs) -> NoDupList xs -> NoDupList (x :: xs)

/-- A list splits around any of its members `x` as `pre ++ x :: post`. -/
theorem list_mem_split {a : Type} {x : a} {xs : List a} (h : List.Mem x xs) :
    Exists fun pre => Exists fun post => xs = pre ++ x :: post := by
  induction xs with
  | nil => exact False.elim ((mem_nil_iff x).mp h)
  | cons y ys ih =>
    cases (mem_cons_iff x y ys).mp h with
    | inl hxy => subst hxy; exact Exists.intro [] (Exists.intro ys rfl)
    | inr hmem =>
      match ih hmem with
      | .intro pre (.intro post hsplit) =>
        exact Exists.intro (y :: pre) (Exists.intro post (by simp [hsplit]))

/-- If two functions agree on every member of a list, their `List.map` results are equal. -/
theorem list_map_congr {a b : Type} {f g : a -> b} {xs : List a}
    (h : forall x, List.Mem x xs -> f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

/-- Pointwise binary relation lifted to two lists of equal length. -/
inductive ListRel2 {a b : Type} (R : a -> b -> Prop) : List a -> List b -> Prop where
  | nil : ListRel2 R [] []
  | cons {x : a} {y : b} {xs : List a} {ys : List b} :
      R x y -> ListRel2 R xs ys -> ListRel2 R (x :: xs) (y :: ys)

/-- Lifting a pointwise implication into `ListRel2` across mapped lists. -/
theorem listRel2_map_of_pointwise {a b c : Type} {R : b -> c -> Prop} {f : a -> b} {g : a -> c}
    {xs : List a} (h : forall x, List.Mem x xs -> R (f x) (g x)) :
    ListRel2 R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact ListRel2.nil
  | cons x xs ih => exact ListRel2.cons (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

/-- If `xs` has no duplicates and every member of `xs` lies in `ys`, then `xs.length <= ys.length`. -/
theorem nodup_length_le_of_subset {a : Type} [DecidableEq a] {xs ys : List a}
    (hnd : NoDupList xs) (hsub : forall x, List.Mem x xs -> List.Mem x ys) : xs.length <= ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons x xs hnotmem _ ih =>
    match list_mem_split (hsub x (List.Mem.head xs)) with
    | .intro pre (.intro post hsplit) =>
      subst hsplit
      have hle := ih (fun y hy => match (mem_append_iff y pre (x :: post)).mp (hsub y (List.Mem.tail x hy)) with
        | .inl hp => (mem_append_iff y pre post).mpr (Or.inl hp)
        | .inr hxp => match (mem_cons_iff y x post).mp hxp with
          | .inl hyx => False.elim (hnotmem (by subst hyx; exact hy))
          | .inr hpo => (mem_append_iff y pre post).mpr (Or.inr hpo))
      simp only [List.length_append] at hle; simp only [List.length_cons, List.length_append]; omega

/-- Every irreflexive transitive relation on a finite carrier is well-founded in the descending
direction `fun g f => prec f g`. -/
theorem wf_of_finite_strictOrder {a : Type} [DecidableEq a] (univ : List a)
    (huniv : forall x : a, List.Mem x univ) (prec : a -> a -> Prop)
    (hIrr : forall x, Not (prec x x)) (hTrans : forall x y z, prec x y -> prec y z -> prec x z) :
    WellFounded (fun g f => prec f g) := by
  have haux : forall n : Nat, forall (chain : List a) (x : a),
      NoDupList (x :: chain) -> (forall y, List.Mem y chain -> prec y x) ->
      univ.length + 1 - (x :: chain).length <= n -> Acc (fun g f => prec f g) x := by
    intro n
    induction n with
    | zero => intro chain x hnd _ hbound; have := nodup_length_le_of_subset hnd (fun y _ => huniv y); omega
    | succ k ih =>
      intro chain x hnd hprec hbound
      apply Acc.intro; intro y hxy
      have hynot : Not (List.Mem y (x :: chain)) := fun hymem =>
        match (mem_cons_iff y x chain).mp hymem with
        | .inl hyx => hIrr y (by subst hyx; exact hxy)
        | .inr hyc => hIrr y (hTrans y x y (hprec y hyc) hxy)
      have hprec' : forall z, List.Mem z (x :: chain) -> prec z y := fun z hz =>
        match (mem_cons_iff z x chain).mp hz with
        | .inl hzx => by subst hzx; exact hxy
        | .inr hzc => hTrans z x y (hprec z hzc) hxy
      have hle := nodup_length_le_of_subset hnd (fun z _ => huniv z)
      exact ih (x :: chain) y (NoDupList.cons hynot hnd) hprec'
        (by simp only [List.length_cons] at hle hbound; simp only [List.length_cons]; omega)
  exact WellFounded.intro (fun x => haux (univ.length + 1) [] x
    (NoDupList.cons (fun h => (mem_nil_iff x).mp h) NoDupList.nil)
    (fun y hy => False.elim ((mem_nil_iff y).mp hy)) (by omega))

/-! ## Section 2: Many-Sorted Signatures, Terms, Well-Sortedness, and Substitutions -/

/-- A many-sorted signature specifies sorts `SortTy`, function symbols `Sym`, argument sort lists
`argSorts`, and result sorts `resSort` (Section 2 of Kikuchi and Aoto 2021). -/
structure Signature where
  -- Carrier type of sorts.
  SortTy : Type
  -- Carrier type of function symbols.
  Sym : Type
  -- Argument sort declaration `alpha_1, ..., alpha_n` for each function symbol.
  argSorts : Sym -> List SortTy
  -- Result sort `alpha_0` for each function symbol.
  resSort : Sym -> SortTy

/-- A sorted variable carries a numeric identifier and its unique sort `alpha`. -/
structure Var (SortTy : Type) where
  -- Numeric identifier distinguishing variables of the same sort.
  id : Nat
  -- Unique sort of this variable.
  sort : SortTy
  deriving DecidableEq

/-- First-order terms over sorted variables `Var SortTy` and function symbols `Sym`. -/
inductive Term (SortTy Sym : Type) : Type where
  | var (v : Var SortTy) : Term SortTy Sym
  | app (f : Sym) (args : List (Term SortTy Sym)) : Term SortTy Sym

mutual
  /-- Syntactic node count of a term (always at least `1`). -/
  def termSize {S F : Type} : Term S F -> Nat
    | .var _ => 1
    | .app _ args => 1 + termListSize args

  /-- Sum of syntactic node counts of a list of terms. -/
  def termListSize {S F : Type} : List (Term S F) -> Nat
    | [] => 0
    | t :: ts => termSize t + termListSize ts
end

/-- Every member of a term list has size at most the sum of sizes in the list. -/
theorem termSize_le_termListSize {S F : Type} {t : Term S F} {ts : List (Term S F)}
    (h : List.Mem t ts) : termSize t <= termListSize ts := by
  induction ts with
  | nil => exact False.elim ((mem_nil_iff t).mp h)
  | cons a rest ih =>
    cases (mem_cons_iff t a rest).mp h with
    | inl hta => subst hta; simp only [termListSize]; omega
    | inr hrest => have := ih hrest; simp only [termListSize]; omega
/-- Every direct argument of an application has strictly smaller size than the application. -/
theorem termSize_lt_app {S F : Type} {f : F} {args : List (Term S F)} {t : Term S F}
    (h : List.Mem t args) : termSize t < termSize (.app f args) := by
  have := termSize_le_termListSize h; simp only [termSize]; omega
/-- Strong induction on the syntactic size `termSize` of a term. -/
theorem term_size_ind {S F : Type} {P : Term S F -> Prop}
    (hstep : forall t, (forall s, termSize s < termSize t -> P s) -> P t) (t : Term S F) : P t :=
  nat_strong_ind (P := fun n => forall s, termSize s = n -> P s)
    (fun _ ih s hs => hstep s (fun u hu => ih (termSize u) (by omega) u rfl)) (termSize t) t rfl
/-- Structural induction principle for nested-list terms `Term S F`. -/
theorem term_ind {S F : Type} {P : Term S F -> Prop}
    (hvar : forall v, P (.var v))
    (happ : forall f args, (forall t, List.Mem t args -> P t) -> P (.app f args))
    (t : Term S F) : P t :=
  term_size_ind (fun s ih => match s with
    | .var v => hvar v
    | .app f args => happ f args (fun a ha => ih a (termSize_lt_app ha))) t
/-- Strong induction on the sum `termSize s + termSize t` of two terms. -/
theorem term_size_ind2 {S F : Type} {P : Term S F -> Term S F -> Prop}
    (hstep : forall s t,
      (forall s' t', termSize s' + termSize t' < termSize s + termSize t -> P s' t') -> P s t)
    (s t : Term S F) : P s t :=
  nat_strong_ind (P := fun n => forall a b, termSize a + termSize b = n -> P a b)
    (fun _ ih a b hab => hstep a b (fun a' b' hlt => ih (termSize a' + termSize b') (by omega) a' b' rfl))
    (termSize s + termSize t) s t rfl
/-- Strong induction on the sum `termSize s + termSize t + termSize u` of three terms. -/
theorem term_size_ind3 {S F : Type} {P : Term S F -> Term S F -> Term S F -> Prop}
    (hstep : forall s t u,
      (forall s' t' u',
        termSize s' + termSize t' + termSize u' < termSize s + termSize t + termSize u ->
        P s' t' u') -> P s t u)
    (s t u : Term S F) : P s t u :=
  nat_strong_ind (P := fun n => forall a b c, termSize a + termSize b + termSize c = n -> P a b c)
    (fun _ ih a b c habc =>
      hstep a b c (fun a' b' c' hlt => ih (termSize a' + termSize b' + termSize c') (by omega) a' b' c' rfl))
    (termSize s + termSize t + termSize u) s t u rfl

mutual
  /-- List of all variables occurring in a term (`V(t)`). -/
  def termVars {S F : Type} : Term S F -> List (Var S)
    | .var v => [v]
    | .app _ args => termListVars args

  /-- Concatenation of variable lists across a list of terms. -/
  def termListVars {S F : Type} : List (Term S F) -> List (Var S)
    | [] => []
    | t :: ts => termVars t ++ termListVars ts
end

/-- Membership in `termListVars` holds iff the variable occurs in some term in the list. -/
theorem mem_termListVars_iff {S F : Type} (v : Var S) (ts : List (Term S F)) :
    List.Mem v (termListVars ts) <-> Exists fun t => List.Mem t ts /\ List.Mem v (termVars t) := by
  induction ts with
  | nil =>
    exact Iff.intro (fun h => False.elim ((mem_nil_iff v).mp h))
      (fun h => match h with | .intro t ht => False.elim ((mem_nil_iff t).mp ht.1))
  | cons a rest ih =>
    simp only [termListVars, mem_append_iff]
    constructor
    . intro h
      cases h with
      | inl ha => exact Exists.intro a (And.intro (List.Mem.head rest) ha)
      | inr hr =>
        match ih.mp hr with
        | .intro t ht => exact Exists.intro t (And.intro (List.Mem.tail a ht.1) ht.2)
    . intro h
      match h with
      | .intro t ht =>
        cases (mem_cons_iff t a rest).mp ht.1 with
        | inl hta => subst hta; exact Or.inl ht.2
        | inr hrest => exact Or.inr (ih.mpr (Exists.intro t (And.intro hrest ht.2)))

/-- Membership in `termVars (.app f args)` holds iff the variable occurs in some argument. -/
theorem mem_termVars_app_iff {S F : Type} (v : Var S) (f : F) (args : List (Term S F)) :
    List.Mem v (termVars (.app f args)) <->
      Exists fun t => List.Mem t args /\ List.Mem v (termVars t) :=
  mem_termListVars_iff v args

/-- Variables of `xs.map Term.var` are exactly `xs`. -/
theorem termListVars_map_var {S F : Type} (xs : List (Var S)) :
    termListVars (xs.map (Term.var : Var S -> Term S F)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, termListVars, termVars, List.singleton_append, ih]

/-- Predicate identifying variable terms. -/
def IsVar {S F : Type} : Term S F -> Prop | .var _ => True | .app _ _ => False
/-- Root function symbol of a non-variable term, or `none` for variables. -/
def termRoot {S F : Type} : Term S F -> Option F | .var _ => none | .app f _ => some f
/-- A term is ground iff its variable list is empty (`V(t) = empty`). -/
def IsGround {S F : Type} (t : Term S F) : Prop := termVars t = []
/-- Characterization of groundness as having no occurring variables. -/
theorem isGround_iff_no_vars {S F : Type} (t : Term S F) :
    IsGround t <-> forall v, Not (List.Mem v (termVars t)) := by
  unfold IsGround
  cases h : termVars t with
  | nil => exact Iff.intro (fun _ v hv => (mem_nil_iff v).mp hv) (fun _ => rfl)
  | cons x xs => exact Iff.intro (fun hnil => nomatch hnil) (fun hno => False.elim (hno x (List.Mem.head xs)))
/-- No variable term is ground. -/
theorem not_isGround_var {S F : Type} (v : Var S) : Not (IsGround (.var v : Term S F)) :=
  fun hg => ((isGround_iff_no_vars (.var v)).mp hg v) (List.Mem.head [])
/-- An application is ground iff every argument is ground. -/
theorem isGround_app_iff {S F : Type} (f : F) (args : List (Term S F)) :
    IsGround (.app f args) <-> forall t, List.Mem t args -> IsGround t := by
  rw [isGround_iff_no_vars]
  constructor
  . intro hno t ht; rw [isGround_iff_no_vars]; intro v hv
    exact hno v ((mem_termVars_app_iff v f args).mpr (Exists.intro t (And.intro ht hv)))
  . intro hall v hv
    match (mem_termVars_app_iff v f args).mp hv with
    | .intro t ht => exact ((isGround_iff_no_vars t).mp (hall t ht.1)) v ht.2
/-- Declared sort `sort(t)` of a term under signature `Sig`. -/
def termSort (Sig : Signature) : Term Sig.SortTy Sig.Sym -> Sig.SortTy
  | .var v => v.sort
  | .app f _ => Sig.resSort f

/-- Well-sortedness `t in T(F, V)` under a many-sorted signature `Sig`. -/
inductive WellSorted (Sig : Signature) : Term Sig.SortTy Sig.Sym -> Prop where
  | var (v : Var Sig.SortTy) : WellSorted Sig (.var v)
  | app (f : Sig.Sym) (args : List (Term Sig.SortTy Sig.Sym)) :
      args.map (termSort Sig) = Sig.argSorts f ->
      (forall t, List.Mem t args -> WellSorted Sig t) ->
      WellSorted Sig (.app f args)

/-- Inversion lemma for well-sortedness of an application term. -/
theorem wellSorted_app_iff {Sig : Signature} {f : Sig.Sym} {args : List (Term Sig.SortTy Sig.Sym)} :
    WellSorted Sig (.app f args) <->
      args.map (termSort Sig) = Sig.argSorts f /\
      (forall t, List.Mem t args -> WellSorted Sig t) :=
  Iff.intro (fun h => match h with | .app _ _ hs ha => And.intro hs ha)
    (fun h => WellSorted.app f args h.1 h.2)

/-- An application `f(xs)` to variable terms is well-sorted whenever `xs.map Var.sort = Sig.argSorts f`. -/
theorem wellSorted_app_vars {Sig : Signature} (f : Sig.Sym) (xs : List (Var Sig.SortTy))
    (hs : xs.map Var.sort = Sig.argSorts f) :
    WellSorted Sig (.app f (xs.map Term.var)) :=
  WellSorted.app f (xs.map Term.var) (by rw [List.map_map]; exact hs)
    (fun t ht => match (mem_map_iff Term.var t xs).mp ht with | .intro v hv => by rw [<- hv.2]; exact WellSorted.var v)

/-- Predicate stating that every function symbol occurring in a term satisfies `P`. -/
inductive OnlySyms {S F : Type} (P : F -> Prop) : Term S F -> Prop where
  | var (v : Var S) : OnlySyms P (.var v)
  | app (f : F) (args : List (Term S F)) :
      P f -> (forall t, List.Mem t args -> OnlySyms P t) -> OnlySyms P (.app f args)

/-- Inversion lemma for `OnlySyms` on an application term. -/
theorem onlySyms_app_iff {S F : Type} {P : F -> Prop} {f : F} {args : List (Term S F)} :
    OnlySyms P (.app f args) <-> P f /\ (forall t, List.Mem t args -> OnlySyms P t) :=
  Iff.intro (fun h => match h with | .app _ _ hf ha => And.intro hf ha)
    (fun h => OnlySyms.app f args h.1 h.2)

/-- Monotonicity of `OnlySyms` under predicate implication. -/
theorem onlySyms_mono {S F : Type} {P Q : F -> Prop} (hPQ : forall f, P f -> Q f)
    {t : Term S F} (h : OnlySyms P t) : OnlySyms Q t := by
  induction h with
  | var v => exact OnlySyms.var v
  | app f args hf _ ih => exact OnlySyms.app f args (hPQ f hf) (fun a ha => ih a ha)

/-- Constructor terms `T(C, V)` for a constructor predicate `C : F -> Prop`. -/
abbrev IsCtorTerm {S F : Type} (C : F -> Prop) : Term S F -> Prop := OnlySyms C

/-- A substitution maps sorted variables to terms. -/
abbrev Subst (S F : Type) : Type := Var S -> Term S F

mutual
  /-- Apply a substitution `sigma` simultaneously to all variables in a term. -/
  def subst {S F : Type} (sigma : Subst S F) : Term S F -> Term S F
    | .var v => sigma v
    | .app f args => .app f (substList sigma args)

  /-- Apply a substitution `sigma` to every term in a list. -/
  def substList {S F : Type} (sigma : Subst S F) : List (Term S F) -> List (Term S F)
    | [] => []
    | t :: ts => subst sigma t :: substList sigma ts
end

/-- `substList` coincides with `List.map (subst sigma)`. -/
@[simp] theorem substList_eq_map {S F : Type} (sigma : Subst S F) (ts : List (Term S F)) :
    substList sigma ts = ts.map (subst sigma) := by
  induction ts with | nil => rfl | cons t rest ih => simp only [substList, List.map_cons, ih]
/-- Substitution on an application maps across its argument list. -/
@[simp] theorem subst_app {S F : Type} (sigma : Subst S F) (f : F) (args : List (Term S F)) :
    subst sigma (.app f args) = .app f (args.map (subst sigma)) := by simp only [subst, substList_eq_map]
/-- Identity substitution mapping every variable to itself. -/
def idSubst {S F : Type} : Subst S F := fun v => .var v
/-- Applying the identity substitution leaves every term unchanged. -/
@[simp] theorem subst_id {S F : Type} (t : Term S F) : subst idSubst t = t := by
  refine term_ind (P := fun s => subst idSubst s = s) (fun _ => rfl) (fun f args ih => ?_) t
  rw [subst_app, list_map_congr (g := id) ih, List.map_id]
/-- Composition `compSubst tau sigma` applies `sigma` first and then `tau`. -/
def compSubst {S F : Type} (tau sigma : Subst S F) : Subst S F := fun v => subst tau (sigma v)
/-- Substitution respects composition: `subst (compSubst tau sigma) t = subst tau (subst sigma t)`. -/
theorem subst_comp {S F : Type} (tau sigma : Subst S F) (t : Term S F) :
    subst (compSubst tau sigma) t = subst tau (subst sigma t) := by
  refine term_ind (P := fun s => subst (compSubst tau sigma) s = subst tau (subst sigma s))
    (fun _ => rfl) (fun f args ih => by simp only [subst_app, List.map_map]; congr 1; exact list_map_congr ih) t
/-- Two substitutions agreeing on `V(t)` yield identical instances of `t`. -/
theorem subst_congr {S F : Type} {sigma tau : Subst S F} {t : Term S F}
    (h : forall v, List.Mem v (termVars t) -> sigma v = tau v) : subst sigma t = subst tau t := by
  refine term_ind (P := fun s =>
    (forall v, List.Mem v (termVars s) -> sigma v = tau v) -> subst sigma s = subst tau s)
    (fun v hv => hv v (List.Mem.head []))
    (fun f args ih hvars => by
      simp only [subst_app]; congr 1
      refine list_map_congr (fun a ha => ih a ha (fun v hv => hvars v ?_))
      exact (mem_termVars_app_iff v f args).mpr (Exists.intro a (And.intro ha hv))) t h
/-- Ground terms are invariant under any substitution. -/
theorem subst_of_isGround {S F : Type} (sigma : Subst S F) {t : Term S F} (hg : IsGround t) :
    subst sigma t = t := by
  rw [subst_congr (tau := idSubst) (fun v hv => False.elim (((isGround_iff_no_vars t).mp hg) v hv)), subst_id]

/-- Variables of `subst sigma t` are precisely the variables of `sigma v` for `v in V(t)`. -/
theorem mem_termVars_subst_iff {S F : Type} (sigma : Subst S F) (t : Term S F) (w : Var S) :
    List.Mem w (termVars (subst sigma t)) <->
      Exists fun v => List.Mem v (termVars t) /\ List.Mem w (termVars (sigma v)) := by
  refine term_ind (P := fun s =>
    List.Mem w (termVars (subst sigma s)) <->
      Exists fun v => List.Mem v (termVars s) /\ List.Mem w (termVars (sigma v)))
    (fun v => Iff.intro (fun hw => Exists.intro v (And.intro (List.Mem.head []) hw))
      (fun h => match h with
        | .intro u hu => match (mem_cons_iff u v []).mp hu.1 with
          | .inl huv => by subst huv; exact hu.2
          | .inr hnil => False.elim ((mem_nil_iff u).mp hnil)))
    (fun f args ih => by
      constructor
      . intro h; rw [subst_app] at h
        match (mem_termVars_app_iff w f _).mp h with
        | .intro u hu =>
          match (mem_map_iff (subst sigma) u args).mp hu.1 with
          | .intro a ha =>
            match (ih a ha.1).mp (by rw [ha.2]; exact hu.2) with
            | .intro v hv =>
              exact Exists.intro v
                (And.intro ((mem_termVars_app_iff v f args).mpr (Exists.intro a (And.intro ha.1 hv.1))) hv.2)
      . intro h
        match h with
        | .intro v hv =>
          match (mem_termVars_app_iff v f args).mp hv.1 with
          | .intro a ha =>
            rw [subst_app]
            exact (mem_termVars_app_iff w f _).mpr
              (Exists.intro (subst sigma a) (And.intro (mem_map_of_mem (subst sigma) ha.1)
                ((ih a ha.1).mpr (Exists.intro v (And.intro ha.2 hv.2)))))) t

/-- Single-variable substitution `{x |-> u}`. -/
def singleSubst {S F : Type} [DecidableEq S] (x : Var S) (u : Term S F) : Subst S F :=
  fun v => if v = x then u else .var v

/-- Override a base substitution on a list of variables `xs` with corresponding terms `ts`. -/
def overrideVars {S F : Type} [DecidableEq S] (base : Subst S F) :
    List (Var S) -> List (Term S F) -> Subst S F
  | [], _ => base
  | _, [] => base
  | x :: xs, t :: ts => fun v => if v = x then t else overrideVars base xs ts v

/-- Variables outside `xs` are unaffected by `overrideVars`. -/
theorem overrideVars_of_not_mem {S F : Type} [DecidableEq S] (base : Subst S F)
    (xs : List (Var S)) (ts : List (Term S F)) {v : Var S} (hnot : Not (List.Mem v xs)) :
    overrideVars base xs ts v = base v := by
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [overrideVars]
      have hne : Not (v = x) := fun h => hnot (by subst h; exact List.Mem.head xs)
      simp only [hne, ite_false]
      exact ih ts (fun h => hnot (List.Mem.tail x h))

/-- On a duplicate-free variable list `xs` of the same length as `ts`, `overrideVars` maps
`xs.map Term.var` exactly to `ts`. -/
theorem map_subst_overrideVars_vars {S F : Type} [DecidableEq S] (base : Subst S F)
    (xs : List (Var S)) (ts : List (Term S F))
    (hnd : NoDupList xs) (hlen : xs.length = ts.length) :
    (xs.map Term.var).map (subst (overrideVars base xs ts)) = ts := by
  induction hnd generalizing ts with
  | nil => cases ts with | nil => rfl | cons _ _ => cases hlen
  | @cons x xs hnotmem _ ih =>
    cases ts with
    | nil => cases hlen
    | cons t ts =>
      simp only [List.map_cons, subst, overrideVars, ite_true]
      congr 1
      have heq : (xs.map Term.var).map (subst (fun v => if v = x then t else overrideVars base xs ts v)) =
          (xs.map Term.var).map (subst (overrideVars base xs ts)) :=
        list_map_congr (fun u hu => match (mem_map_iff Term.var u xs).mp hu with
          | .intro y hy => by
            rw [<- hy.2]
            have hne : Not (y = x) := fun h => hnotmem (by subst h; exact hy.1)
            simp only [subst, hne, ite_false])
      rw [heq]; exact ih ts (Nat.succ.inj hlen)

/-- A substitution is well-sorted if every variable maps to a well-sorted term of the same sort. -/
def WellSortedSubst (Sig : Signature) (sigma : Subst Sig.SortTy Sig.Sym) : Prop :=
  forall v, termSort Sig (sigma v) = v.sort /\ WellSorted Sig (sigma v)
/-- The identity substitution is well-sorted. -/
theorem wellSortedSubst_id (Sig : Signature) : WellSortedSubst Sig idSubst :=
  fun v => And.intro rfl (WellSorted.var v)
/-- Applying a well-sorted substitution preserves the declared sort of every term. -/
theorem termSort_subst {Sig : Signature} {sigma : Subst Sig.SortTy Sig.Sym}
    (hws : WellSortedSubst Sig sigma) (t : Term Sig.SortTy Sig.Sym) :
    termSort Sig (subst sigma t) = termSort Sig t := by
  cases t with | var v => exact (hws v).1 | app _ _ => rfl
/-- Applying a well-sorted substitution preserves well-sortedness. -/
theorem wellSorted_subst {Sig : Signature} {sigma : Subst Sig.SortTy Sig.Sym}
    (hws : WellSortedSubst Sig sigma) {t : Term Sig.SortTy Sig.Sym} (ht : WellSorted Sig t) :
    WellSorted Sig (subst sigma t) := by
  induction ht with
  | var v => exact (hws v).2
  | app f args hsorts _ ih =>
    rw [subst_app]
    refine WellSorted.app f _ ?_ (fun u hu => match (mem_map_iff (subst sigma) u args).mp hu with
      | .intro a ha => by rw [<- ha.2]; exact ih a ha.1)
    rw [List.map_map]
    exact (list_map_congr (f := fun a => termSort Sig (subst sigma a)) (g := termSort Sig)
      (fun a _ => termSort_subst hws a)).trans hsorts
/-- Composition of well-sorted substitutions is well-sorted. -/
theorem wellSortedSubst_comp {Sig : Signature} {tau sigma : Subst Sig.SortTy Sig.Sym}
    (htau : WellSortedSubst Sig tau) (hsigma : WellSortedSubst Sig sigma) :
    WellSortedSubst Sig (compSubst tau sigma) := fun v =>
  And.intro (by unfold compSubst; rw [termSort_subst htau, (hsigma v).1]) (wellSorted_subst htau (hsigma v).2)
/-- A single-variable substitution `{x |-> u}` is well-sorted when `u` is well-sorted of sort `x.sort`. -/
theorem wellSortedSubst_single {Sig : Signature} [DecidableEq Sig.SortTy]
    {x : Var Sig.SortTy} {u : Term Sig.SortTy Sig.Sym}
    (hs : termSort Sig u = x.sort) (hu : WellSorted Sig u) : WellSortedSubst Sig (singleSubst x u) := by
  intro v; unfold singleSubst
  by_cases hvx : v = x
  . subst hvx; simp only [ite_true]; exact And.intro hs hu
  . simp only [hvx, ite_false]; exact And.intro rfl (WellSorted.var v)
/-- Overriding a well-sorted substitution with well-sorted terms of matching sorts stays well-sorted. -/
theorem wellSortedSubst_overrideVars {Sig : Signature} [DecidableEq Sig.SortTy]
    {base : Subst Sig.SortTy Sig.Sym} (hbase : WellSortedSubst Sig base)
    (xs : List (Var Sig.SortTy)) (ts : List (Term Sig.SortTy Sig.Sym))
    (hsorts : ts.map (termSort Sig) = xs.map Var.sort)
    (hws : forall t, List.Mem t ts -> WellSorted Sig t) :
    WellSortedSubst Sig (overrideVars base xs ts) := by
  induction xs generalizing ts with
  | nil => exact hbase
  | cons x xs ih =>
    cases ts with
    | nil => exact hbase
    | cons t ts =>
      simp only [List.map_cons] at hsorts
      have ih' := ih ts (List.cons.inj hsorts).2 (fun u hu => hws u (List.Mem.tail t hu))
      intro v; simp only [overrideVars]
      by_cases hvx : v = x
      . subst hvx; simp only [ite_true]; exact And.intro (List.cons.inj hsorts).1 (hws t (List.Mem.head ts))
      . simp only [hvx, ite_false]; exact ih' v
/-- A substitution `sigma` is ground on a variable list `vs` if every `v in vs` maps to a ground term. -/
def GroundOn {S F : Type} (vs : List (Var S)) (sigma : Subst S F) : Prop :=
  forall v, List.Mem v vs -> IsGround (sigma v)
/-- If `sigma` is ground on `V(t)`, then `subst sigma t` is ground. -/
theorem isGround_subst_of_groundOn {S F : Type} {sigma : Subst S F} {t : Term S F}
    (hg : GroundOn (termVars t) sigma) : IsGround (subst sigma t) := by
  rw [isGround_iff_no_vars]; intro w hw
  match (mem_termVars_subst_iff sigma t w).mp hw with
  | .intro v hv => exact ((isGround_iff_no_vars (sigma v)).mp (hg v hv.1)) w hv.2
/-- A substitution maps every variable in `vs` into `OnlySyms P`. -/
def SubstOnlySyms {S F : Type} (P : F -> Prop) (vs : List (Var S)) (sigma : Subst S F) : Prop :=
  forall v, List.Mem v vs -> OnlySyms P (sigma v)

/-- Substitution preserves `OnlySyms P` when every occurring variable maps into `OnlySyms P`. -/
theorem onlySyms_subst {S F : Type} {P : F -> Prop} {sigma : Subst S F} {t : Term S F}
    (ht : OnlySyms P t) (hsigma : SubstOnlySyms P (termVars t) sigma) : OnlySyms P (subst sigma t) := by
  induction ht with
  | var v => exact hsigma v (List.Mem.head [])
  | app f args hf _ ih =>
    rw [subst_app]
    refine OnlySyms.app f _ hf (fun u hu => match (mem_map_iff (subst sigma) u args).mp hu with
      | .intro a ha => by
        rw [<- ha.2]
        exact ih a ha.1 (fun v hv =>
          hsigma v ((mem_termVars_app_iff v f args).mpr (Exists.intro a (And.intro ha.1 hv)))))

/-- Generic property preservation for `overrideVars` when `xs.length = ts.length`. -/
theorem overrideVars_prop {S F : Type} [DecidableEq S] {Q : Term S F -> Prop}
    {base : Subst S F} {xs : List (Var S)} {ts : List (Term S F)} {v : Var S}
    (hlen : xs.length = ts.length)
    (hts : forall t, List.Mem t ts -> Q t)
    (hbase : Not (List.Mem v xs) -> Q (base v)) :
    Q (overrideVars base xs ts v) := by
  induction xs generalizing ts with
  | nil => exact hbase (fun h => (mem_nil_iff v).mp h)
  | cons x xs ih =>
    cases ts with
    | nil => cases hlen
    | cons t ts =>
      simp only [overrideVars]
      by_cases hvx : v = x
      . subst hvx; simp only [ite_true]; exact hts t (List.Mem.head ts)
      . simp only [hvx, ite_false]
        exact ih (Nat.succ.inj hlen) (fun u hu => hts u (List.Mem.tail t hu))
          (fun hnot => hbase (fun hmem =>
            match (mem_cons_iff v x xs).mp hmem with | .inl heq => hvx heq | .inr ht => hnot ht))

/-! ## Section 3: Contexts, Rewrite Rules, TRSs, Sufficient Completeness, and Proposition 2 -/

/-- A one-hole context `C[ ]` over terms `Term S F`. -/
inductive Context (S F : Type) : Type where
  | hole : Context S F
  | app (f : F) (pre : List (Term S F)) (ctx : Context S F) (post : List (Term S F)) : Context S F

/-- Filling the unique hole of context `C` with term `t`, written `C[t]`. -/
def Context.fill {S F : Type} : Context S F -> Term S F -> Term S F
  | .hole, t => t
  | .app f pre c post, t => .app f (pre ++ c.fill t :: post)
/-- `s` is a subterm of `t` (`s <=_sub t`) iff `t = C[s]` for some one-hole context `C`. -/
def Subterm {S F : Type} (s t : Term S F) : Prop := Exists fun c : Context S F => c.fill s = t
/-- `s` is a proper subterm of `t` iff `Subterm s t` and `s != t`. -/
def ProperSubterm {S F : Type} (s t : Term S F) : Prop := Subterm s t /\ Not (s = t)
/-- A many-sorted rewrite rule `l -> r` satisfies `l not in V`, `V(r) <= V(l)`, `sort(l) = sort(r)`,
and both `l` and `r` are well-sorted (Section 2). -/
structure Rule (Sig : Signature) where
  -- Left-hand side pattern `l`.
  lhs : Term Sig.SortTy Sig.Sym
  -- Right-hand side pattern `r`.
  rhs : Term Sig.SortTy Sig.Sym
  -- `l` is not a variable (`l not in V`).
  lhs_nonvar : Not (IsVar lhs)
  -- `l` is well-sorted.
  lhs_ws : WellSorted Sig lhs
  -- `r` is well-sorted.
  rhs_ws : WellSorted Sig rhs
  -- `sort(l) = sort(r)`.
  sort_eq : termSort Sig lhs = termSort Sig rhs
  -- Variable condition `V(r) <= V(l)`.
  vars_subset : forall v, List.Mem v (termVars rhs) -> List.Mem v (termVars lhs)
/-- A term rewriting system (TRS) is a finite list of rewrite rules. -/
abbrev TRS (Sig : Signature) : Type := List (Rule Sig)
/-- Defined symbols `D = {root(l) | l -> r in R}`. -/
def IsDefined (Sig : Signature) (R : TRS Sig) (f : Sig.Sym) : Prop :=
  Exists fun rl => List.Mem rl R /\ termRoot rl.lhs = some f
/-- Constructors `C = F \ D`. -/
def IsCtor (Sig : Signature) (R : TRS Sig) (f : Sig.Sym) : Prop := Not (IsDefined Sig R f)

/-- One-step rewrite relation `->R` on terms of signature `Sig` (embedded as an `ARS`). -/
inductive Step (Sig : Signature) (R : TRS Sig) : ARS (Term Sig.SortTy Sig.Sym) where
  | root {rl : Rule Sig} (hrl : List.Mem rl R)
      (sigma : Subst Sig.SortTy Sig.Sym) (hws : WellSortedSubst Sig sigma) :
      Step Sig R (subst sigma rl.lhs) (subst sigma rl.rhs)
  | arg (f : Sig.Sym) (pre post : List (Term Sig.SortTy Sig.Sym))
      {s t : Term Sig.SortTy Sig.Sym} :
      Step Sig R s t -> Step Sig R (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post))

/-- `Step` is closed under arbitrary one-hole contexts. -/
theorem Step.context {Sig : Signature} {R : TRS Sig} (c : Context Sig.SortTy Sig.Sym)
    {s t : Term Sig.SortTy Sig.Sym} (h : Step Sig R s t) : Step Sig R (c.fill s) (c.fill t) := by
  induction c with
  | hole => exact h
  | app f pre c post ih => exact Step.arg f pre post ih

/-- Equivalence between inductive `Step` and the paper's context-based definition `C[l theta] -> C[r theta]`. -/
theorem step_iff_context {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym} :
    Step Sig R s t <->
      Exists fun c : Context Sig.SortTy Sig.Sym =>
      Exists fun rl : Rule Sig =>
      Exists fun sigma : Subst Sig.SortTy Sig.Sym =>
        List.Mem rl R /\ WellSortedSubst Sig sigma /\
        s = c.fill (subst sigma rl.lhs) /\ t = c.fill (subst sigma rl.rhs) := by
  constructor
  . intro h
    induction h with
    | root hrl sigma hws =>
      exact Exists.intro .hole (Exists.intro _ (Exists.intro sigma (And.intro hrl (And.intro hws (And.intro rfl rfl)))))
    | arg f pre post _ ih =>
      match ih with
      | .intro c (.intro rl (.intro sigma (.intro hrl (.intro hws (.intro hs ht))))) =>
        exact Exists.intro (.app f pre c post) (Exists.intro rl (Exists.intro sigma
          (And.intro hrl (And.intro hws (And.intro (by simp [Context.fill, hs]) (by simp [Context.fill, ht]))))))
  . intro h
    match h with
    | .intro c (.intro rl (.intro sigma (.intro hrl (.intro hws (.intro hs ht))))) =>
      rw [hs, ht]; exact Step.context c (Step.root hrl sigma hws)

/-- One-step rewriting preserves the declared sort of every term. -/
theorem Step.preserves_sort {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (h : Step Sig R s t) : termSort Sig s = termSort Sig t := by
  induction h with
  | root _ sigma hws => rw [termSort_subst hws, termSort_subst hws]; exact Rule.sort_eq _
  | arg _ _ _ _ _ => rfl

/-- One-step rewriting preserves well-sortedness. -/
theorem Step.preserves_wellSorted {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (hs : WellSorted Sig s) (h : Step Sig R s t) : WellSorted Sig t := by
  induction h with
  | @root rl _ sigma hws => exact wellSorted_subst hws rl.rhs_ws
  | @arg f pre post s1 t1 hstep ih =>
    match wellSorted_app_iff.mp hs with
    | .intro hsorts hargs =>
      have ht1 := ih (hargs s1 ((mem_append_iff s1 pre (s1 :: post)).mpr (Or.inr (List.Mem.head post))))
      refine WellSorted.app f _ ?_ (fun u hu => ?_)
      . simp only [List.map_append, List.map_cons] at hsorts
        simp only [List.map_append, List.map_cons, <- Step.preserves_sort hstep]; exact hsorts
      . cases (mem_append_iff u pre (t1 :: post)).mp hu with
        | inl hp => exact hargs u ((mem_append_iff u pre (s1 :: post)).mpr (Or.inl hp))
        | inr hr =>
          cases (mem_cons_iff u t1 post).mp hr with
          | inl hut => subst hut; exact ht1
          | inr hpo => exact hargs u ((mem_append_iff u pre (s1 :: post)).mpr (Or.inr (List.Mem.tail s1 hpo)))

/-- One-step rewriting introduces no new variables (`V(t) <= V(s)`). -/
theorem Step.vars_subset {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (h : Step Sig R s t) : forall v, List.Mem v (termVars t) -> List.Mem v (termVars s) := by
  induction h with
  | @root rl _ sigma _ =>
    intro v hv
    match (mem_termVars_subst_iff sigma rl.rhs v).mp hv with
    | .intro x hx =>
      exact (mem_termVars_subst_iff sigma rl.lhs v).mpr (Exists.intro x (And.intro (rl.vars_subset x hx.1) hx.2))
  | @arg f pre post s1 t1 _ ih =>
    intro v hv
    match (mem_termVars_app_iff v f _).mp hv with
    | .intro u hu =>
      refine (mem_termVars_app_iff v f _).mpr ?_
      cases (mem_append_iff u pre (t1 :: post)).mp hu.1 with
      | inl hp => exact Exists.intro u (And.intro ((mem_append_iff u pre (s1 :: post)).mpr (Or.inl hp)) hu.2)
      | inr hr =>
        cases (mem_cons_iff u t1 post).mp hr with
        | inl hut =>
          subst hut
          exact Exists.intro s1 (And.intro ((mem_append_iff s1 pre (s1 :: post)).mpr (Or.inr (List.Mem.head post)))
            (ih v hu.2))
        | inr hpo =>
          exact Exists.intro u
            (And.intro ((mem_append_iff u pre (s1 :: post)).mpr (Or.inr (List.Mem.tail s1 hpo))) hu.2)

/-- One-step rewriting preserves groundness. -/
theorem Step.preserves_ground {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (hg : IsGround s) (h : Step Sig R s t) : IsGround t :=
  (isGround_iff_no_vars t).mpr (fun v hv => ((isGround_iff_no_vars s).mp hg) v (Step.vars_subset h v hv))
/-- One-step rewriting is stable under well-sorted substitutions. -/
theorem Step.stable {Sig : Signature} {R : TRS Sig} {tau : Subst Sig.SortTy Sig.Sym}
    (htau : WellSortedSubst Sig tau) {s t : Term Sig.SortTy Sig.Sym} (h : Step Sig R s t) :
    Step Sig R (subst tau s) (subst tau t) := by
  induction h with
  | @root rl hrl sigma hws =>
    rw [<- subst_comp, <- subst_comp]
    exact Step.root hrl (compSubst tau sigma) (wellSortedSubst_comp htau hws)
  | @arg f pre post _ _ _ ih =>
    simp only [subst_app, List.map_append, List.map_cons]
    exact Step.arg f (pre.map (subst tau)) (post.map (subst tau)) ih
/-- Multi-step rewriting `RedStar (Step Sig R)` preserves declared sort. -/
theorem redStar_preserves_sort {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (h : RedStar (Step Sig R) s t) : termSort Sig s = termSort Sig t := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans (Step.preserves_sort hstep)
/-- Multi-step rewriting preserves well-sortedness. -/
theorem redStar_preserves_wellSorted {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (hs : WellSorted Sig s) (h : RedStar (Step Sig R) s t) : WellSorted Sig t := by
  induction h with | refl => exact hs | tail _ hstep ih => exact Step.preserves_wellSorted ih hstep
/-- Multi-step rewriting preserves groundness. -/
theorem redStar_preserves_ground {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (hg : IsGround s) (h : RedStar (Step Sig R) s t) : IsGround t := by
  induction h with | refl => exact hg | tail _ hstep ih => exact Step.preserves_ground ih hstep
/-- Multi-step rewriting is closed under replacing a single argument of an application. -/
theorem redStar_app_arg {Sig : Signature} {R : TRS Sig}
    (f : Sig.Sym) (pre post : List (Term Sig.SortTy Sig.Sym))
    {s t : Term Sig.SortTy Sig.Sym} (h : RedStar (Step Sig R) s t) :
    RedStar (Step Sig R) (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post)) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hstep ih => exact RedStar.tail ih (Step.arg f pre post hstep)

/-- Multi-step rewriting is closed under pointwise reduction of all arguments of an application. -/
theorem redStar_app_args {Sig : Signature} {R : TRS Sig} (f : Sig.Sym)
    {ss ts : List (Term Sig.SortTy Sig.Sym)} (h : ListRel2 (RedStar (Step Sig R)) ss ts) :
    RedStar (Step Sig R) (.app f ss) (.app f ts) := by
  have haux : forall us vs : List (Term Sig.SortTy Sig.Sym),
      ListRel2 (RedStar (Step Sig R)) us vs ->
      forall pre, RedStar (Step Sig R) (.app f (pre ++ us)) (.app f (pre ++ vs)) := by
    intro us vs hrel
    induction hrel with
    | nil => intro _; exact RedStar.refl _
    | @cons a b sa tb hab _ ih =>
      intro pre
      have h2 := ih (pre ++ [b])
      simp only [List.append_assoc, List.singleton_append] at h2
      exact RedStar.trans (redStar_app_arg f pre sa hab) h2
  exact haux ss ts h []

/-- Pointwise multi-step reduction of substitution images lifts to `subst sigma t ->* subst tau t`. -/
theorem redStar_subst_pointwise {Sig : Signature} {R : TRS Sig}
    {sigma tau : Subst Sig.SortTy Sig.Sym} {t : Term Sig.SortTy Sig.Sym}
    (h : forall v, List.Mem v (termVars t) -> RedStar (Step Sig R) (sigma v) (tau v)) :
    RedStar (Step Sig R) (subst sigma t) (subst tau t) := by
  refine term_ind (P := fun s =>
    (forall v, List.Mem v (termVars s) -> RedStar (Step Sig R) (sigma v) (tau v)) ->
    RedStar (Step Sig R) (subst sigma s) (subst tau s))
    (fun v hv => hv v (List.Mem.head []))
    (fun f args ih hvars => by
      simp only [subst_app]
      refine redStar_app_args f (listRel2_map_of_pointwise (fun a ha => ih a ha (fun v hv => hvars v ?_)))
      exact (mem_termVars_app_iff v f args).mpr (Exists.intro a (And.intro ha hv))) t h

/-- Sufficient completeness for a ground term `tg` (Definition 1): there exists a ground
constructor term `sg in T(C)` such that `tg ->*_R sg`. -/
def SC (Sig : Signature) (R : TRS Sig) (tg : Term Sig.SortTy Sig.Sym) : Prop :=
  Exists fun sg => IsGround sg /\ IsCtorTerm (IsCtor Sig R) sg /\ RedStar (Step Sig R) tg sg
/-- Global sufficient completeness of a TRS `R` (Definition 1): `SC(tg)` holds for every
well-sorted ground term `tg in T(F)`. -/
def GlobalSC (Sig : Signature) (R : TRS Sig) : Prop :=
  forall tg, WellSorted Sig tg -> IsGround tg -> SC Sig R tg
/-- Every ground constructor term is trivially sufficiently complete. -/
theorem sc_of_ctorTerm {Sig : Signature} {R : TRS Sig} {tg : Term Sig.SortTy Sig.Sym}
    (hg : IsGround tg) (hc : IsCtorTerm (IsCtor Sig R) tg) : SC Sig R tg :=
  Exists.intro tg (And.intro hg (And.intro hc (RedStar.refl tg)))
/-- Sufficient completeness is backward-closed under multi-step rewriting `tg ->*_R ug`. -/
theorem sc_of_redStar {Sig : Signature} {R : TRS Sig} {tg ug : Term Sig.SortTy Sig.Sym}
    (hred : RedStar (Step Sig R) tg ug) (hsc : SC Sig R ug) : SC Sig R tg :=
  match hsc with
  | .intro sg hsg => Exists.intro sg (And.intro hsg.1 (And.intro hsg.2.1 (RedStar.trans hred hsg.2.2)))

/-- Sufficient completeness is closed under constructor applications. -/
theorem sc_app_ctor {Sig : Signature} {R : TRS Sig} {f : Sig.Sym}
    (hf : IsCtor Sig R f) {ts : List (Term Sig.SortTy Sig.Sym)}
    (hargs : forall t, List.Mem t ts -> SC Sig R t) : SC Sig R (.app f ts) := by
  have hlist : forall us : List (Term Sig.SortTy Sig.Sym),
      (forall t, List.Mem t us -> SC Sig R t) ->
      Exists fun cs : List (Term Sig.SortTy Sig.Sym) =>
        (forall c, List.Mem c cs -> IsGround c /\ IsCtorTerm (IsCtor Sig R) c) /\
        ListRel2 (RedStar (Step Sig R)) us cs := by
    intro us
    induction us with
    | nil => intro _; exact Exists.intro [] (And.intro (fun c hc => False.elim ((mem_nil_iff c).mp hc)) ListRel2.nil)
    | cons a rest ih =>
      intro hall
      match hall a (List.Mem.head rest), ih (fun u hu => hall u (List.Mem.tail a hu)) with
      | .intro ca hca, .intro cs hcs =>
        refine Exists.intro (ca :: cs) (And.intro (fun c hc => ?_) (ListRel2.cons hca.2.2 hcs.2))
        cases (mem_cons_iff c ca cs).mp hc with
        | inl heq => subst heq; exact And.intro hca.1 hca.2.1
        | inr htail => exact hcs.1 c htail
  match hlist ts hargs with
  | .intro cs hcs =>
    exact Exists.intro (.app f cs) (And.intro ((isGround_app_iff f cs).mpr (fun c hc => (hcs.1 c hc).1))
      (And.intro (OnlySyms.app f cs hf (fun c hc => (hcs.1 c hc).2)) (redStar_app_args f hcs.2)))

/-- A TRS `R` is terminating iff `Step Sig R` is Noetherian (Section 2). -/
abbrev Terminating (Sig : Signature) (R : TRS Sig) : Prop := Noetherian (Step Sig R)

/-- A TRS `R` is quasi-reducible iff every well-sorted ground term `f(t_1, ..., t_n)` with
`f in D` and `t_i in T(C)` is not in normal form (Section 2). -/
def QuasiReducible (Sig : Signature) (R : TRS Sig) : Prop :=
  forall f ts, WellSorted Sig (.app f ts) -> IsDefined Sig R f ->
    (forall t, List.Mem t ts -> IsGround t /\ IsCtorTerm (IsCtor Sig R) t) ->
    Not (IsNormalForm (Step Sig R) (.app f ts))

/-- Any globally sufficiently complete TRS is quasi-reducible (even without termination). -/
theorem globalSC_implies_quasiReducible {Sig : Signature} {R : TRS Sig}
    (hsc : GlobalSC Sig R) : QuasiReducible Sig R := by
  intro f ts hws hdef hargs hnf
  match hsc (.app f ts) hws ((isGround_app_iff f ts).mpr (fun t ht => (hargs t ht).1)) with
  | .intro sg hsg =>
    have heq := IsNormalForm.redStar_eq hnf hsg.2.2
    rw [<- heq] at hsg; exact (onlySyms_app_iff.mp hsg.2.1).1 hdef

/-- In a quasi-reducible TRS, every well-sorted ground non-constructor term is reducible. -/
theorem quasiReducible_exists_step {Sig : Signature} {R : TRS Sig}
    (hqr : QuasiReducible Sig R) {tg : Term Sig.SortTy Sig.Sym}
    (hws : WellSorted Sig tg) (hg : IsGround tg) (hnc : Not (IsCtorTerm (IsCtor Sig R) tg)) :
    Exists fun u => Step Sig R tg u := by
  refine term_ind (P := fun s =>
    WellSorted Sig s -> IsGround s -> Not (IsCtorTerm (IsCtor Sig R) s) -> Exists fun u => Step Sig R s u)
    (fun v _ hgv _ => False.elim (not_isGround_var v hgv))
    (fun f args ih hws_app hg_app hnc_app => by
      have harg_ws := (wellSorted_app_iff.mp hws_app).2
      have harg_gr := (isGround_app_iff f args).mp hg_app
      by_cases hall_ctor : forall a, List.Mem a args -> IsCtorTerm (IsCtor Sig R) a
      . have hdef : IsDefined Sig R f :=
          Classical.byContradiction (fun hnd => hnc_app (OnlySyms.app f args hnd hall_ctor))
        have hnotnf := hqr f args hws_app hdef (fun a ha => And.intro (harg_gr a ha) (hall_ctor a ha))
        exact Classical.byContradiction (fun hno => hnotnf (fun u hu => hno (Exists.intro u hu)))
      . have hex : Exists fun a => List.Mem a args /\ Not (IsCtorTerm (IsCtor Sig R) a) :=
          Classical.byContradiction (fun hno => hall_ctor (fun a ha =>
            Classical.byContradiction (fun hna => hno (Exists.intro a (And.intro ha hna)))))
        match hex with
        | .intro a ha =>
          match ih a ha.1 (harg_ws a ha.1) (harg_gr a ha.1) ha.2, list_mem_split ha.1 with
          | .intro u hu, .intro pre (.intro post hsplit) =>
            rw [hsplit]; exact Exists.intro (.app f (pre ++ u :: post)) (Step.arg f pre post hu))
    tg hws hg hnc

/-- **Proposition 2 (Kikuchi and Aoto 2021, Section 2):**
A terminating TRS is globally sufficiently complete if and only if it is quasi-reducible. -/
theorem proposition2_terminating_sc_iff_quasiReducible {Sig : Signature} {R : TRS Sig}
    (hterm : Terminating Sig R) : GlobalSC Sig R <-> QuasiReducible Sig R := by
  refine Iff.intro globalSC_implies_quasiReducible (fun hqr tg => ?_)
  refine WellFounded.induction (C := fun t => WellSorted Sig t -> IsGround t -> SC Sig R t) hterm tg ?_
  intro t ih hws hg
  by_cases hct : IsCtorTerm (IsCtor Sig R) t
  . exact sc_of_ctorTerm hg hct
  . match quasiReducible_exists_step hqr hws hg hct with
    | .intro u hu =>
      exact sc_of_redStar (RedStar.single hu) (ih u hu (Step.preserves_wellSorted hws hu) (Step.preserves_ground hg hu))

/-! ## Section 4: Lexicographic Path Order (Definition 3), Proposition 4, and Lemma 5 -/

/-- Equal-length lexicographic extension `LexGt R xs ys` (`xs >_lex ys`). -/
inductive LexGt {a : Type} (R : a -> a -> Prop) : List a -> List a -> Prop where
  | head {x y : a} {xs ys : List a} : R x y -> xs.length = ys.length -> LexGt R (x :: xs) (y :: ys)
  | tail {x : a} {xs ys : List a} : LexGt R xs ys -> LexGt R (x :: xs) (x :: ys)

/-- Equal-length property of `LexGt`. -/
theorem LexGt.length_eq {a : Type} {R : a -> a -> Prop} {xs ys : List a} (h : LexGt R xs ys) :
    xs.length = ys.length := by
  induction h with
  | head _ hlen => simp only [List.length_cons, hlen]
  | tail _ ih => simp only [List.length_cons, ih]

/-- Local transitivity of `LexGt` when `R` is transitive on occurring elements. -/
theorem LexGt.trans_local {a : Type} {R : a -> a -> Prop} {xs ys zs : List a}
    (htr : forall x y z, List.Mem x xs -> List.Mem y ys -> List.Mem z zs -> R x y -> R y z -> R x z)
    (h1 : LexGt R xs ys) (h2 : LexGt R ys zs) : LexGt R xs zs := by
  induction h1 generalizing zs with
  | @head x y xs' ys' hxy hlen1 =>
    cases h2 with
    | @head _ z _ zs' hyz hlen2 =>
      exact LexGt.head (htr x y z (List.Mem.head xs') (List.Mem.head ys') (List.Mem.head zs') hxy hyz)
        (hlen1.trans hlen2)
    | @tail _ _ zs' htail => exact LexGt.head hxy (hlen1.trans (LexGt.length_eq htail))
  | @tail x xs' ys' htail1 ih =>
    cases h2 with
    | @head _ z _ zs' hxz hlen2 => exact LexGt.head hxz ((LexGt.length_eq htail1).trans hlen2)
    | @tail _ _ zs' htail2 =>
      exact LexGt.tail (ih (fun a b c ha hb hc =>
        htr a b c (List.Mem.tail x ha) (List.Mem.tail x hb) (List.Mem.tail x hc)) htail2)

/-- Local irreflexivity of `LexGt` when `R` is irreflexive on all members of `xs`. -/
theorem LexGt.irrefl_local {a : Type} {R : a -> a -> Prop} {xs : List a}
    (hirr : forall x, List.Mem x xs -> Not (R x x)) : Not (LexGt R xs xs) := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | head hxx _ => exact hirr x (List.Mem.head xs) hxx
    | tail htail => exact ih (fun y hy => hirr y (List.Mem.tail x hy)) htail

/-- Splitting characterization of `LexGt`: `LexGt R ss ts` iff `ss` and `ts` share a prefix `pre`,
differ at elements `x` and `y` with `R x y`, and have equal-length suffixes. -/
theorem lexGt_iff_split {a : Type} {R : a -> a -> Prop} {ss ts : List a} :
    LexGt R ss ts <->
      Exists fun pre => Exists fun x => Exists fun y => Exists fun p1 => Exists fun p2 =>
        ss = pre ++ x :: p1 /\ ts = pre ++ y :: p2 /\ p1.length = p2.length /\ R x y := by
  constructor
  . intro h
    induction h with
    | @head x y xs ys hxy hlen =>
      exact Exists.intro [] (Exists.intro x (Exists.intro y (Exists.intro xs (Exists.intro ys
        (And.intro rfl (And.intro rfl (And.intro hlen hxy)))))))
    | @tail z xs ys _ ih =>
      match ih with
      | .intro pre (.intro x (.intro y (.intro p1 (.intro p2 (.intro hs (.intro ht (.intro hlen hxy))))))) =>
        exact Exists.intro (z :: pre) (Exists.intro x (Exists.intro y (Exists.intro p1 (Exists.intro p2
          (And.intro (by simp [hs]) (And.intro (by simp [ht]) (And.intro hlen hxy)))))))
  . intro h
    match h with
    | .intro pre (.intro x (.intro y (.intro p1 (.intro p2 (.intro hs (.intro ht (.intro hlen hxy))))))) =>
      rw [hs, ht]
      have hgo : forall l : List a, LexGt R (l ++ x :: p1) (l ++ y :: p2) := by
        intro l; induction l with | nil => exact LexGt.head hxy hlen | cons _ _ ih => exact LexGt.tail ih
      exact hgo pre

/-- Construct `LexGt` from an explicit prefix/suffix decomposition. -/
theorem lexGt_of_split {a : Type} {R : a -> a -> Prop} (pre p1 p2 : List a) {x y : a}
    (hlen : p1.length = p2.length) (hxy : R x y) :
    LexGt R (pre ++ x :: p1) (pre ++ y :: p2) :=
  lexGt_iff_split.mpr (Exists.intro pre (Exists.intro x (Exists.intro y
    (Exists.intro p1 (Exists.intro p2 (And.intro rfl (And.intro rfl (And.intro hlen hxy))))))))

/-- Lexicographic path order `s >_lpo t` induced by a precedence `prec` on `F` (Definition 3). -/
inductive lpoGt {S F : Type} (prec : F -> F -> Prop) : Term S F -> Term S F -> Prop where
  | var_mem {s : Term S F} {x : Var S} :
      List.Mem x (termVars s) -> Not (s = .var x) -> lpoGt prec s (.var x)
  | arg_eq {f g : F} {ss ts : List (Term S F)} :
      List.Mem (.app g ts) ss -> lpoGt prec (.app f ss) (.app g ts)
  | arg_gt {f g : F} {ss ts : List (Term S F)} {si : Term S F} :
      List.Mem si ss -> lpoGt prec si (.app g ts) -> lpoGt prec (.app f ss) (.app g ts)
  | prec_gt {f g : F} {ss ts : List (Term S F)} :
      prec f g -> (forall tj, List.Mem tj ts -> lpoGt prec (.app f ss) tj) ->
      lpoGt prec (.app f ss) (.app g ts)
  | lex_gt {f : F} {ss ts pre post1 post2 : List (Term S F)} {a b : Term S F} :
      ss = pre ++ a :: post1 -> ts = pre ++ b :: post2 -> post1.length = post2.length ->
      lpoGt prec a b -> (forall tj, List.Mem tj ts -> lpoGt prec (.app f ss) tj) ->
      lpoGt prec (.app f ss) (.app f ts)

/-- Constructor for clause 2c of Definition 3 directly from `LexGt (lpoGt prec) ss ts`. -/
theorem lpoGt_of_lex {S F : Type} {prec : F -> F -> Prop} {f : F} {ss ts : List (Term S F)}
    (hlex : LexGt (lpoGt prec) ss ts) (hall : forall tj, List.Mem tj ts -> lpoGt prec (.app f ss) tj) :
    lpoGt prec (.app f ss) (.app f ts) :=
  match lexGt_iff_split.mp hlex with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro hs (.intro ht (.intro hlen hxy))))))) =>
    lpoGt.lex_gt hs ht hlen hxy hall

/-- No variable is `lpoGt`-greater than any term. -/
theorem not_lpoGt_var {S F : Type} {prec : F -> F -> Prop} (v : Var S) (t : Term S F) :
    Not (lpoGt prec (.var v) t) := by
  intro h
  cases h with
  | var_mem hmem hne =>
    cases (mem_cons_iff _ v []).mp hmem with
    | inl heq => subst heq; exact hne rfl
    | inr hnil => exact (mem_nil_iff _).mp hnil

/-- Variable inclusion property (Proposition 4): `s >_lpo t` implies `V(t) <= V(s)`. -/
theorem lpoGt_var_subset {S F : Type} {prec : F -> F -> Prop} {s t : Term S F}
    (h : lpoGt prec s t) : forall v, List.Mem v (termVars t) -> List.Mem v (termVars s) := by
  induction h with
  | @var_mem s x hmem _ =>
    intro v hv
    cases (mem_cons_iff v x []).mp hv with
    | inl hvx => subst hvx; exact hmem
    | inr hnil => exact False.elim ((mem_nil_iff v).mp hnil)
  | @arg_eq f g ss ts hsi =>
    intro v hv; exact (mem_termVars_app_iff v f ss).mpr (Exists.intro (.app g ts) (And.intro hsi hv))
  | @arg_gt f g ss ts si hsi _ ih =>
    intro v hv; exact (mem_termVars_app_iff v f ss).mpr (Exists.intro si (And.intro hsi (ih v hv)))
  | @prec_gt f g ss ts _ _ ih =>
    intro v hv; match (mem_termVars_app_iff v g ts).mp hv with | .intro tj htj => exact ih tj htj.1 v htj.2
  | @lex_gt f ss ts _ _ _ _ _ _ _ _ _ _ _ ih_all =>
    intro v hv; match (mem_termVars_app_iff v f ts).mp hv with | .intro tj htj => exact ih_all tj htj.1 v htj.2

/-- Unified subterm-domination rule: if `si in ss` and `si >=_lpo t`, then `f(ss) >_lpo t`. -/
theorem lpoGt_of_arg_ge {S F : Type} {prec : F -> F -> Prop}
    {f : F} {ss : List (Term S F)} {si t : Term S F}
    (hmem : List.Mem si ss) (hge : si = t \/ lpoGt prec si t) : lpoGt prec (.app f ss) t := by
  cases t with
  | var x =>
    refine lpoGt.var_mem ?_ (fun heq => by cases heq)
    refine (mem_termVars_app_iff x f ss).mpr (Exists.intro si (And.intro hmem ?_))
    cases hge with
    | inl heq => rw [heq]; exact List.Mem.head []
    | inr hlt => exact lpoGt_var_subset hlt x (List.Mem.head [])
  | app g ts =>
    cases hge with | inl heq => subst heq; exact lpoGt.arg_eq hmem | inr hlt => exact lpoGt.arg_gt hmem hlt

/-- Every application is strictly `lpoGt`-greater than each of its immediate arguments. -/
theorem lpoGt_of_mem_arg {S F : Type} {prec : F -> F -> Prop}
    {f : F} {ss : List (Term S F)} {si : Term S F} (hmem : List.Mem si ss) :
    lpoGt prec (.app f ss) si := lpoGt_of_arg_ge hmem (Or.inl rfl)

/-- Transitivity of `lpoGt` (Proposition 4) whenever `prec` is transitive. -/
theorem lpoGt_trans {S F : Type} {prec : F -> F -> Prop}
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    {s t u : Term S F} (hst : lpoGt prec s t) (htu : lpoGt prec t u) : lpoGt prec s u := by
  refine term_size_ind3 (P := fun a b c => lpoGt prec a b -> lpoGt prec b c -> lpoGt prec a c)
    (fun a b c ih hab hbc => ?_) s t u hst htu
  cases a with
  | var x => exact False.elim (not_lpoGt_var x b hab)
  | app f ss =>
    cases c with
    | var z =>
      exact lpoGt.var_mem (lpoGt_var_subset hab z (lpoGt_var_subset hbc z (List.Mem.head []))) (fun h => by cases h)
    | app h us =>
      cases b with
      | var y => exact False.elim (not_lpoGt_var y (.app h us) hbc)
      | app g ts =>
        cases hab with
        | arg_eq hsi => exact lpoGt.arg_gt hsi hbc
        | @arg_gt _ _ _ _ si hsi hlt =>
          have hsz := termSize_lt_app (f := f) hsi
          exact lpoGt.arg_gt hsi (ih si (.app g ts) (.app h us) (by omega) hlt hbc)
        | prec_gt hfg hall_ts =>
          cases hbc with
          | arg_eq htj => exact hall_ts (.app h us) htj
          | @arg_gt _ _ _ _ tj htj hlt =>
            have hsz := termSize_lt_app (f := g) htj
            exact ih (.app f ss) tj (.app h us) (by omega) (hall_ts tj htj) hlt
          | prec_gt hgh hall_us =>
            refine lpoGt.prec_gt (hTrans f g h hfg hgh) (fun uk huk => ?_)
            have hsz := termSize_lt_app (f := h) huk
            exact ih (.app f ss) (.app g ts) uk (by omega) (lpoGt.prec_gt hfg hall_ts) (hall_us uk huk)
          | lex_gt _ _ _ _ hall_us =>
            refine lpoGt.prec_gt hfg (fun uk huk => ?_)
            have hsz := termSize_lt_app (f := h) huk
            exact ih (.app f ss) (.app h ts) uk (by omega) (lpoGt.prec_gt hfg hall_ts) (hall_us uk huk)
        | @lex_gt _ _ _ pre1 p1a p1b a1 b1 hs1 ht1 hlen1 hlt1 hall_ts =>
          have hlex1 : LexGt (lpoGt prec) ss ts := by rw [hs1, ht1]; exact lexGt_of_split pre1 p1a p1b hlen1 hlt1
          cases hbc with
          | arg_eq htj => exact hall_ts (.app h us) htj
          | @arg_gt _ _ _ _ tj htj hlt =>
            have hsz := termSize_lt_app (f := f) htj
            exact ih (.app f ss) tj (.app h us) (by omega) (hall_ts tj htj) hlt
          | prec_gt hgh hall_us =>
            refine lpoGt.prec_gt hgh (fun uk huk => ?_)
            have hsz := termSize_lt_app (f := h) huk
            exact ih (.app f ss) (.app f ts) uk (by omega) (lpoGt.lex_gt hs1 ht1 hlen1 hlt1 hall_ts) (hall_us uk huk)
          | @lex_gt _ _ _ pre2 p2a p2b a2 b2 hs2 ht2 hlen2 hlt2 hall_us =>
            have hlex2 : LexGt (lpoGt prec) ts us := by rw [hs2, ht2]; exact lexGt_of_split pre2 p2a p2b hlen2 hlt2
            refine lpoGt_of_lex (LexGt.trans_local (fun x y z hx hy hz hxy hyz => ?_) hlex1 hlex2) (fun uk huk => ?_)
            . have h1 := termSize_lt_app (f := f) hx; have h2 := termSize_lt_app (f := f) hy
              have h3 := termSize_lt_app (f := f) hz; exact ih x y z (by omega) hxy hyz
            . have hsz := termSize_lt_app (f := f) huk
              exact ih (.app f ss) (.app f ts) uk (by omega) (lpoGt.lex_gt hs1 ht1 hlen1 hlt1 hall_ts) (hall_us uk huk)

/-- Irreflexivity of `lpoGt` (Proposition 4) whenever `prec` is irreflexive and transitive. -/
theorem lpoGt_irrefl {S F : Type} {prec : F -> F -> Prop}
    (hIrr : forall f, Not (prec f f)) (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    (s : Term S F) : Not (lpoGt prec s s) := by
  refine term_ind (P := fun t => Not (lpoGt prec t t)) (fun v => not_lpoGt_var v (.var v))
    (fun f ss ih hself => ?_) s
  cases hself with
  | arg_eq hsi => have hsz := termSize_lt_app (f := f) hsi; omega
  | @arg_gt _ _ _ _ si hsi hlt => exact ih si hsi (lpoGt_trans hTrans hlt (lpoGt_of_mem_arg hsi))
  | prec_gt hff _ => exact hIrr f hff
  | @lex_gt _ _ _ pre p1 p2 a b hs ht hlen hlt _ =>
    have hlex : LexGt (lpoGt prec) ss ss := by
      conv => lhs; rw [hs]
      conv => rhs; rw [ht]
      exact lexGt_of_split pre p1 p2 hlen hlt
    exact LexGt.irrefl_local ih hlex

/-- Monotonicity of `lpoGt` in a single argument position of an application. -/
theorem lpoGt_app_arg {S F : Type} {prec : F -> F -> Prop}
    (f : F) (pre post : List (Term S F)) {a b : Term S F} (hab : lpoGt prec a b) :
    lpoGt prec (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  refine lpoGt.lex_gt rfl rfl rfl hab (fun tj htj => ?_)
  cases (mem_append_iff tj pre (b :: post)).mp htj with
  | inl hp => exact lpoGt_of_mem_arg ((mem_append_iff tj pre (a :: post)).mpr (Or.inl hp))
  | inr hr =>
    cases (mem_cons_iff tj b post).mp hr with
    | inl htb =>
      subst htb
      exact lpoGt_of_arg_ge ((mem_append_iff a pre (a :: post)).mpr (Or.inr (List.Mem.head post))) (Or.inr hab)
    | inr hpo => exact lpoGt_of_mem_arg ((mem_append_iff tj pre (a :: post)).mpr (Or.inr (List.Mem.tail a hpo)))

/-- Full context monotonicity of `lpoGt` (Proposition 4): `s >_lpo t` implies `C[s] >_lpo C[t]`. -/
theorem lpoGt_mono {S F : Type} {prec : F -> F -> Prop} (c : Context S F)
    {s t : Term S F} (h : lpoGt prec s t) : lpoGt prec (c.fill s) (c.fill t) := by
  induction c with | hole => exact h | app f pre _ post ih => exact lpoGt_app_arg f pre post ih

/-- Filling any context does not decrease syntactic term size. -/
theorem context_fill_size_le {S F : Type} (c : Context S F) (s : Term S F) :
    termSize s <= termSize (c.fill s) := by
  induction c with
  | hole => exact Nat.le_refl _
  | app f pre ctx post ih =>
    have h1 := termSize_lt_app (f := f)
      ((mem_append_iff (ctx.fill s) pre (ctx.fill s :: post)).mpr (Or.inr (List.Mem.head post)))
    simp only [Context.fill]; omega

/-- Subterm property of `lpoGt` (Proposition 4): every proper subterm is strictly smaller. -/
theorem lpoGt_subterm {S F : Type} {prec : F -> F -> Prop}
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    {s t : Term S F} (hsub : ProperSubterm s t) : lpoGt prec t s := by
  match hsub with
  | .intro (.intro c hc) hne =>
    subst hc
    have hgo : forall ctx : Context S F, Not (s = ctx.fill s) -> lpoGt prec (ctx.fill s) s := by
      intro ctx; induction ctx with
      | hole => intro h; exact False.elim (h rfl)
      | app f pre c post ih =>
        intro _
        have hmem : List.Mem (c.fill s) (pre ++ c.fill s :: post) :=
          (mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post))
        cases c with
        | hole => exact lpoGt_of_mem_arg hmem
        | app f' pre' c' post' =>
          have hne' : Not (s = Term.app f' (pre' ++ c'.fill s :: post')) := fun heq => by
            have hsz := termSize_lt_app (f := f')
              ((mem_append_iff (c'.fill s) pre' (c'.fill s :: post')).mpr (Or.inr (List.Mem.head post')))
            have hle := context_fill_size_le c' s; rw [<- heq] at hsz; omega
          exact lpoGt_trans hTrans (lpoGt_of_mem_arg hmem) (ih hne')
    exact hgo c hne

/-- Helper for stability on Rule 1: if `x in V(s)` and `s != var x`, then `s sigma >_lpo sigma x`. -/
theorem lpoGt_subst_var {S F : Type} {prec : F -> F -> Prop}
    (sigma : Subst S F) {s : Term S F} {x : Var S}
    (hmem : List.Mem x (termVars s)) (hne : Not (s = .var x)) : lpoGt prec (subst sigma s) (sigma x) := by
  refine term_ind (P := fun a =>
    List.Mem x (termVars a) -> Not (a = .var x) -> lpoGt prec (subst sigma a) (sigma x))
    (fun v hv hne' => match (mem_cons_iff x v []).mp hv with
      | .inl hxv => by subst hxv; exact False.elim (hne' rfl)
      | .inr hnil => False.elim ((mem_nil_iff x).mp hnil))
    (fun f args ih hv _ => match (mem_termVars_app_iff x f args).mp hv with
      | .intro a ha => by
        rw [subst_app]
        have hma := mem_map_of_mem (subst sigma) ha.1
        cases a with
        | var y =>
          cases (mem_cons_iff x y []).mp ha.2 with
          | inl hxy => subst hxy; exact lpoGt_of_mem_arg hma
          | inr hnil => exact False.elim ((mem_nil_iff x).mp hnil)
        | app g bs => exact lpoGt_of_arg_ge hma (Or.inr (ih (.app g bs) ha.1 ha.2 (fun h => by cases h))))
    s hmem hne

/-- Substitution stability of `lpoGt` (Proposition 4): `s >_lpo t` implies `s sigma >_lpo t sigma`. -/
theorem lpoGt_stable {S F : Type} {prec : F -> F -> Prop}
    (sigma : Subst S F) {s t : Term S F} (h : lpoGt prec s t) :
    lpoGt prec (subst sigma s) (subst sigma t) := by
  induction h with
  | var_mem hmem hne => exact lpoGt_subst_var sigma hmem hne
  | @arg_eq f g ss ts hsi => rw [subst_app]; exact lpoGt_of_mem_arg (mem_map_of_mem (subst sigma) hsi)
  | @arg_gt f g ss ts si hsi _ ih =>
    rw [subst_app]; exact lpoGt_of_arg_ge (mem_map_of_mem (subst sigma) hsi) (Or.inr ih)
  | @prec_gt f g ss ts hfg _ ih =>
    rw [subst_app, subst_app]
    refine lpoGt.prec_gt hfg (fun u hu => match (mem_map_iff (subst sigma) u ts).mp hu with
      | .intro tj htj => by rw [<- htj.2]; have hr := ih tj htj.1; rw [subst_app] at hr; exact hr)
  | @lex_gt f ss ts pre p1 p2 a b hs ht hlen _ _ ih_ab ih_all =>
    rw [subst_app, subst_app]
    refine lpoGt.lex_gt
      (pre := pre.map (subst sigma)) (post1 := p1.map (subst sigma))
      (post2 := p2.map (subst sigma)) (a := subst sigma a) (b := subst sigma b)
      (by rw [hs]; simp only [List.map_append, List.map_cons])
      (by rw [ht]; simp only [List.map_append, List.map_cons])
      (by simp only [List.length_map, hlen]) ih_ab
      (fun u hu => match (mem_map_iff (subst sigma) u ts).mp hu with
        | .intro tj htj => by rw [<- htj.2]; have hr := ih_all tj htj.1; rw [subst_app] at hr; exact hr)

/-- Pointwise non-increasing substitution preserves `>=_lpo` (`s sigma >=_lpo s tau`). -/
theorem lpoGt_subst_pointwise {S F : Type} {prec : F -> F -> Prop}
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    {sigma tau : Subst S F} {t : Term S F}
    (h : forall v, List.Mem v (termVars t) -> sigma v = tau v \/ lpoGt prec (sigma v) (tau v)) :
    subst sigma t = subst tau t \/ lpoGt prec (subst sigma t) (subst tau t) := by
  have happ : forall (f : F) (pre ss ts : List (Term S F)),
      ListRel2 (fun a b => a = b \/ lpoGt prec a b) ss ts ->
      Term.app f (pre ++ ss) = Term.app f (pre ++ ts) \/
        lpoGt prec (.app f (pre ++ ss)) (.app f (pre ++ ts)) := by
    intro f pre ss ts hrel
    induction hrel generalizing pre with
    | nil => exact Or.inl rfl
    | @cons a b sa tb hab _ ih =>
      have h2 := ih (pre ++ [b]); simp only [List.append_assoc, List.singleton_append] at h2
      cases hab with
      | inl heq => subst heq; exact h2
      | inr hlt =>
        have h1 := lpoGt_app_arg f pre sa hlt
        cases h2 with
        | inl heq2 => rw [<- heq2]; exact Or.inr h1
        | inr hlt2 => exact Or.inr (lpoGt_trans hTrans h1 hlt2)
  refine term_ind (P := fun s =>
    (forall v, List.Mem v (termVars s) -> sigma v = tau v \/ lpoGt prec (sigma v) (tau v)) ->
    subst sigma s = subst tau s \/ lpoGt prec (subst sigma s) (subst tau s))
    (fun v hv => hv v (List.Mem.head []))
    (fun f args ih hvars => by
      simp only [subst_app]
      refine happ f [] (args.map (subst sigma)) (args.map (subst tau))
        (listRel2_map_of_pointwise (fun a ha => ih a ha (fun v hv => hvars v ?_)))
      exact (mem_termVars_app_iff v f args).mpr (Exists.intro a (And.intro ha hv))) t h

/-- Reverse LPO relation `LpoLt prec b a := lpoGt prec a b` used for accessibility and well-foundedness. -/
abbrev LpoLt {S F : Type} (prec : F -> F -> Prop) (b a : Term S F) : Prop := lpoGt prec a b

/-- Constructive accessibility of equal-length `LexGt` on subtypes of `Acc`-accessible elements. -/
theorem acc_lexGt_subtype {a : Type} {R : a -> a -> Prop} :
    forall (n : Nat) (xs : List { x : a // Acc (fun y x => R x y) x }),
      xs.length = n -> Acc (fun ys xs => LexGt (fun p q => R p.1 q.1) xs ys) xs := by
  intro n
  induction n with
  | zero => intro xs hlen; cases xs with | nil => exact Acc.intro [] (fun _ h => nomatch h) | cons _ _ => cases hlen
  | succ k ih_k =>
    intro xs hlen
    cases xs with
    | nil => cases hlen
    | cons p rest =>
      have houter : forall (u : a), Acc (fun y x => R x y) u ->
          forall (hu : Acc (fun y x => R x y) u) (r : List { x : a // Acc (fun y x => R x y) x }),
            r.length = k -> Acc (fun ys xs => LexGt (fun p q => R p.1 q.1) xs ys) (Subtype.mk u hu :: r) := by
        intro u hacc_u
        induction hacc_u with
        | intro u _ ih_u =>
          intro hu r hr
          induction ih_k r hr with
          | intro r' _ ih_r =>
            apply Acc.intro; intro ys hlex
            cases hlex with
            | @head _ q _ zs hlt hlen' => exact ih_u q.1 hlt q.2 zs (by omega)
            | @tail _ _ zs htail => exact ih_r zs htail (by rw [<- LexGt.length_eq htail]; exact hr)
      cases p with | mk u hu => exact houter u hu hu rest (Nat.succ.inj hlen)

/-- Lift a list of `Acc`-accessible terms into a list of subtypes with the same projections. -/
def liftAccList {S F : Type} {prec : F -> F -> Prop} :
    (ss : List (Term S F)) -> (forall s, List.Mem s ss -> Acc (LpoLt prec) s) ->
    { xs : List { t : Term S F // Acc (LpoLt prec) t } // xs.map Subtype.val = ss }
  | [], _ => Subtype.mk [] rfl
  | s :: rest, hall =>
    let tail := liftAccList rest (fun a ha => hall a (List.Mem.tail s ha))
    Subtype.mk (Subtype.mk s (hall s (List.Mem.head rest)) :: tail.1) (by simp only [List.map_cons, tail.2])

/-- Lifting `LexGt (lpoGt prec)` from raw term lists to lists of `Acc`-subtypes. -/
theorem lexGt_liftAcc {S F : Type} {prec : F -> F -> Prop}
    {xs ys : List { t : Term S F // Acc (LpoLt prec) t }}
    (h : LexGt (lpoGt prec) (xs.map Subtype.val) (ys.map Subtype.val)) :
    LexGt (fun p q => lpoGt prec p.1 q.1) xs ys := by
  have hgen : forall us vs, LexGt (lpoGt prec) us vs ->
      forall (xs' ys' : List { t : Term S F // Acc (LpoLt prec) t }),
        xs'.map Subtype.val = us -> ys'.map Subtype.val = vs ->
        LexGt (fun p q => lpoGt prec p.1 q.1) xs' ys' := by
    intro us vs hlex
    induction hlex with
    | @head a b us' vs' hab hlen =>
      intro xs' ys' hxs hys
      cases xs' with | nil => cases hxs | cons p xr =>
        cases ys' with | nil => cases hys | cons q yr =>
          simp only [List.map_cons] at hxs hys
          refine LexGt.head (by rw [(List.cons.inj hxs).1, (List.cons.inj hys).1]; exact hab) ?_
          have h1 : xr.length = us'.length := by rw [<- (List.cons.inj hxs).2, List.length_map]
          have h2 : yr.length = vs'.length := by rw [<- (List.cons.inj hys).2, List.length_map]
          omega
    | @tail a us' vs' _ ih =>
      intro xs' ys' hxs hys
      cases xs' with | nil => cases hxs | cons p xr =>
        cases ys' with | nil => cases hys | cons q yr =>
          simp only [List.map_cons] at hxs hys
          have hpq : p = q := Subtype.ext ((List.cons.inj hxs).1.trans (List.cons.inj hys).1.symm)
          subst hpq; exact LexGt.tail (ih xr yr (List.cons.inj hxs).2 (List.cons.inj hys).2)
  exact hgen _ _ h xs ys rfl rfl

/-- **Buchholz-Style Constructive Well-Foundedness of LPO (Proposition 4):**
If `prec` is well-founded in the descending direction (`WellFounded (fun g f => prec f g)`),
then `lpoGt prec` is well-founded (`WellFounded (LpoLt prec)`). -/
theorem lpoGt_wf {S F : Type} (prec : F -> F -> Prop)
    (hwf : WellFounded (fun g f => prec f g)) : WellFounded (LpoLt (S := S) prec) := by
  have happ : forall f : F, forall ss : List (Term S F),
      (forall s, List.Mem s ss -> Acc (LpoLt prec) s) -> Acc (LpoLt prec) (.app f ss) := by
    intro f
    refine WellFounded.induction (C := fun g =>
      forall ss : List (Term S F), (forall s, List.Mem s ss -> Acc (LpoLt prec) s) ->
        Acc (LpoLt prec) (.app g ss)) hwf f ?_
    intro g ih_g ss hss
    let lifted := liftAccList ss hss
    have hmain : forall xs : List { t : Term S F // Acc (LpoLt prec) t },
        Acc (fun ys xs => LexGt (fun p q => lpoGt prec p.1 q.1) xs ys) xs ->
        Acc (LpoLt prec) (.app g (xs.map Subtype.val)) := by
      intro xs hacc
      induction hacc with
      | intro xs _ ih_xs =>
        apply Acc.intro; intro t hlt
        refine term_ind (P := fun u => lpoGt prec (.app g (xs.map Subtype.val)) u -> Acc (LpoLt prec) u)
          (fun v _ => Acc.intro (.var v) (fun w hw => False.elim (not_lpoGt_var v w hw)))
          (fun h ts ih_ts hgu => by
            cases hgu with
            | arg_eq hsi =>
              match (mem_map_iff Subtype.val (.app h ts) xs).mp hsi with | .intro p hp => rw [<- hp.2]; exact p.2
            | @arg_gt _ _ _ _ si hsi hlt' =>
              match (mem_map_iff Subtype.val si xs).mp hsi with
              | .intro p hp => exact Acc.inv (by rw [<- hp.2]; exact p.2) hlt'
            | prec_gt hgh hall => exact ih_g h hgh ts (fun tj htj => ih_ts tj htj (hall tj htj))
            | @lex_gt _ _ _ pre p1 p2 a b hs ht hlen hlt' hall =>
              let lifted_ts := liftAccList ts (fun tj htj => ih_ts tj htj (hall tj htj))
              have hlex' : LexGt (fun p q => lpoGt prec p.1 q.1) xs lifted_ts.1 := by
                apply lexGt_liftAcc; rw [lifted_ts.2, hs, ht]; exact lexGt_of_split pre p1 p2 hlen hlt'
              have hres := ih_xs lifted_ts.1 hlex'; rw [lifted_ts.2] at hres; exact hres) t hlt
    have hres := hmain lifted.1 (acc_lexGt_subtype (R := lpoGt prec) lifted.1.length lifted.1 rfl)
    rw [lifted.2] at hres; exact hres
  exact WellFounded.intro (fun t =>
    term_ind (fun v => Acc.intro (.var v) (fun w hw => False.elim (not_lpoGt_var v w hw))) happ t)

/-- Bundled simplification order record for Proposition 4. -/
structure SimplificationOrder {S F : Type} (R : Term S F -> Term S F -> Prop) : Prop where
  -- Irreflexivity: `Not (R s s)`.
  irrefl : forall s, Not (R s s)
  -- Transitivity: `R s t -> R t u -> R s u`.
  trans : forall s t u, R s t -> R t u -> R s u
  -- Context monotonicity: `R s t -> R (C[s]) (C[t])`.
  mono : forall c : Context S F, forall s t, R s t -> R (c.fill s) (c.fill t)
  -- Substitution stability: `R s t -> R (s sigma) (t sigma)`.
  stable : forall sigma : Subst S F, forall s t, R s t -> R (subst sigma s) (subst sigma t)
  -- Strict subterm property: `ProperSubterm s t -> R t s`.
  subterm : forall s t, ProperSubterm s t -> R t s
  -- Well-foundedness: no infinite descending chains.
  wf : WellFounded (fun b a => R a b)

/-- **Proposition 4 (Kikuchi and Aoto 2021, Section 3, with explicit `wf` hypothesis):**
For every strict partial order `prec` with `WellFounded (fun g f => prec f g)`, the induced
lexicographic path order `lpoGt prec` is a simplification order satisfying `V(t) <= V(s)`. -/
theorem proposition4_lpo_simplification_order {S F : Type} (prec : F -> F -> Prop)
    (hIrr : forall f, Not (prec f f))
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    (hWf : WellFounded (fun g f => prec f g)) :
    SimplificationOrder (S := S) (lpoGt prec) /\
    (forall s t : Term S F, lpoGt prec s t ->
      forall v : Var S, List.Mem v (termVars t) -> List.Mem v (termVars s)) :=
  And.intro {
    irrefl := lpoGt_irrefl hIrr hTrans
    trans := fun _ _ _ => lpoGt_trans hTrans
    mono := fun c _ _ => lpoGt_mono c
    stable := fun sigma _ _ => lpoGt_stable sigma
    subterm := fun _ _ => lpoGt_subterm hTrans
    wf := lpoGt_wf prec hWf
  } (fun _ _ h => lpoGt_var_subset h)

/-- **Necessity of Explicit Well-Foundedness in Proposition 4 on Infinite Signatures:**
On `Sym = Nat` with the strict partial order `prec m n := m < n` (`0 > 1 > 2 > ...`), `prec` is
irreflexive and transitive, yet `lpoGt prec` admits an infinite descending chain and fails to be
well-founded. -/
theorem counterexample_nonwf_prec_breaks_lpo_wf :
    let prec : Nat -> Nat -> Prop := fun m n => m < n
    (forall f, Not (prec f f)) /\
    (forall f g h, prec f g -> prec g h -> prec f h) /\
    Not (WellFounded (LpoLt (S := Unit) prec)) := by
  refine And.intro (fun f hf => Nat.lt_irrefl f hf)
    (And.intro (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2) (fun hwf => ?_))
  exact noetherian_no_infinite_seq (R := lpoGt (S := Unit) (fun a b => a < b)) hwf
    (Exists.intro (fun n => Term.app n []) (fun n =>
      lpoGt.prec_gt (Nat.lt_succ_self n) (fun tj htj => False.elim ((mem_nil_iff tj).mp htj))))

/-- A global precedence on `(Sig, R)` is a well-founded strict partial order satisfying `D > C`
(Definition 7). -/
structure GlobalPrec (Sig : Signature) (R : TRS Sig) (prec : Sig.Sym -> Sig.Sym -> Prop) : Prop where
  -- Irreflexivity of `prec`.
  irrefl : forall f, Not (prec f f)
  -- Transitivity of `prec`.
  trans : forall f g h, prec f g -> prec g h -> prec f h
  -- Well-foundedness of descending chains under `prec`.
  wf : WellFounded (fun g f => prec f g)
  -- Every defined symbol dominates every constructor (`f > g` for `f in D, g in C`).
  def_gt_ctor : forall f g, IsDefined Sig R f -> IsCtor Sig R g -> prec f g

/-- **Lemma 5 (Kikuchi and Aoto 2021, Section 3):**
Under any global precedence (`f > g` for all `f in D` and `g in C`), every ground non-constructor
term `sg in T(F) \ T(C)` satisfies `sg >_lpo tg` for every ground constructor term `tg in T(C)`. -/
theorem lemma5_lpoGt_nonCtor_ctor {Sig : Signature} {R : TRS Sig}
    {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    {sg tg : Term Sig.SortTy Sig.Sym}
    (hsg_gr : IsGround sg) (hsg_nc : Not (IsCtorTerm (IsCtor Sig R) sg))
    (htg_gr : IsGround tg) (htg_c : IsCtorTerm (IsCtor Sig R) tg) :
    lpoGt prec sg tg := by
  refine term_size_ind2 (P := fun a b =>
    IsGround a -> Not (IsCtorTerm (IsCtor Sig R) a) ->
    IsGround b -> IsCtorTerm (IsCtor Sig R) b -> lpoGt prec a b)
    (fun a b ih ha_gr ha_nc hb_gr hb_c => ?_) sg tg hsg_gr hsg_nc htg_gr htg_c
  cases a with
  | var v => exact False.elim (not_isGround_var v ha_gr)
  | app f ss =>
    cases b with
    | var w => exact False.elim (not_isGround_var w hb_gr)
    | app g ts =>
      have hg_c := (onlySyms_app_iff.mp hb_c).1
      have hts_c := (onlySyms_app_iff.mp hb_c).2
      have hts_gr := (isGround_app_iff g ts).mp hb_gr
      by_cases hf_c : IsCtor Sig R f
      . have hex : Exists fun si => List.Mem si ss /\ Not (IsCtorTerm (IsCtor Sig R) si) :=
          Classical.byContradiction (fun hno => ha_nc (OnlySyms.app f ss hf_c (fun si hsi =>
            Classical.byContradiction (fun hnc => hno (Exists.intro si (And.intro hsi hnc))))))
        match hex with
        | .intro si hsi =>
          have hsz := termSize_lt_app (f := f) hsi.1
          exact lpoGt.arg_gt hsi.1 (ih si (.app g ts) (by omega)
            ((isGround_app_iff f ss).mp ha_gr si hsi.1) hsi.2 hb_gr hb_c)
      . refine lpoGt.prec_gt (hp.def_gt_ctor f g (Classical.byContradiction hf_c) hg_c) (fun tj htj => ?_)
        have hsz := termSize_lt_app (f := g) htj
        exact ih (.app f ss) tj (by omega) ha_gr ha_nc (hts_gr tj htj) (hts_c tj htj)

end PNP.KikuchiAoto21
