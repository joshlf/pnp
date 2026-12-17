/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KikuchiAoto21LPOSufficientCompletenessCore

/-!
# Kikuchi and Aoto (2021): Global and Signature-Restricted Local Sufficient Completeness

Zero-Mathlib formalization of Sections 3 and 4 of Kentaro Kikuchi and Takahito Aoto, *"Simple
Derivation Systems for Proving Sufficient Completeness of Non-Terminating Term Rewriting Systems"*,
*41st FSTTCS 2021*, LIPIcs Vol. 213, Article 49, pp. 49:1-49:15
(`doi:10.4230/LIPIcs.FSTTCS.2021.49`), together with two kernel-checked soundness counterexamples
establishing the necessity of the explicit precedence and binder-disjointness repairs.

## Contents
1. **Guarded Terms, Generalized Figure 1 Calculus, and Master `WISGen` Engine (Section 1):**
   - `GuardedTerm` (Definition 6), `GuardedSet`, `freshVarsFor`, `WellSortedGamma`, `VP`
     (Definition 8), `DerivStepGen` (with duplicate-free `V(t) U V(H)` freshness in `Expand`),
     `ctor_derives_empty_gen`, `WISGen`, and `wisGen_backward`.
2. **Global Sufficient Completeness (Section 2; Paper Section 3):**
   - `DerivStep` (Definition 7), **Lemma 9** (`lemma9_vp_preserved`), `WIS` (Definition 10),
     **Lemma 11** (`lemma11_wis_backward`), and **Theorem 12**
     (`theorem12_global_sufficient_completeness`).
3. **Signature-Restricted Local Sufficient Completeness (Section 3; Paper Section 4):**
   - `LocalSC` (Definition 16), repaired `LocalPrec` (Definition 17 with all three pairwise
     inequalities `D\F' > F'\C`, `F'\C > C`, and `D\F' > C`), **Lemma 18**, **Lemma 19**,
     `SigP` (Definition 20), **Lemma 21**, `WISL` (Definition 22), **Lemma 23**, and **Theorem 24**
     (`theorem24_local_sufficient_completeness_sig`).
4. **Kernel-Checked Soundness Counterexamples (Section 4):**
   - Empty `F' \ C` counterexample refuting Lemma 18 under literal ternary Definition 17
     (`counterexample_KA21_E1_empty_diff_refutes_lemma18`).
   - Guard-variable collision counterexample refuting Lemma 11 even with `VP(Gamma) = True` when
     `Expand` checks freshness only against `V(t)` rather than `V(t) U V(H)`
     (`counterexample_KA21_E2_guard_var_collision_refutes_lemma11`).
-/

set_option autoImplicit false

namespace PNP.KikuchiAoto21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Guarded Terms, Generalized Figure 1 Calculus, and Master WISGen Engine -/

/-- A guarded term `t | H` pairs a term `t` with a finite guard list `H` (Definition 6). -/
structure GuardedTerm (Sig : Signature) where
  -- Subject term `t`.
  term : Term Sig.SortTy Sig.Sym
  -- Guard term list `H`.
  guard : List (Term Sig.SortTy Sig.Sym)

/-- A finite set of guarded terms `Gamma`, represented as a list. -/
abbrev GuardedSet (Sig : Signature) : Type := List (GuardedTerm Sig)
/-- All variables occurring in a guard list `H`. -/
def guardVars {S F : Type} (H : List (Term S F)) : List (Var S) := termListVars H
/-- All variables occurring in a guarded term `t | H`, namely `V(t) U V(H)`. -/
def guardedVars {Sig : Signature} (gt : GuardedTerm Sig) : List (Var Sig.SortTy) :=
  termVars gt.term ++ guardVars gt.guard
/-- Apply a substitution `sigma` simultaneously to both `t` and every guard in `H`. -/
def applySubstGuarded {Sig : Signature} (sigma : Subst Sig.SortTy Sig.Sym)
    (gt : GuardedTerm Sig) : GuardedTerm Sig :=
  { term := subst sigma gt.term, guard := gt.guard.map (subst sigma) }
/-- Initial guarded term `h(xs) | {h(xs)}` for a function symbol `h` and argument variables `xs`. -/
def initGuarded (Sig : Signature) (h : Sig.Sym) (xs : List (Var Sig.SortTy)) : GuardedTerm Sig :=
  { term := .app h (xs.map Term.var), guard := [.app h (xs.map Term.var)] }

/-- Canonical fresh duplicate-free variables with sorts `sorts` and identifiers starting at `k`. -/
def freshVarsFor {S : Type} : List S -> Nat -> List (Var S)
  | [], _ => []
  | a :: rest, k => Var.mk k a :: freshVarsFor rest (k + 1)

/-- `freshVarsFor` matches the requested sort list. -/
theorem freshVarsFor_sorts {S : Type} (sorts : List S) (k : Nat) :
    (freshVarsFor sorts k).map Var.sort = sorts := by
  induction sorts generalizing k with
  | nil => rfl
  | cons a rest ih => simp only [freshVarsFor, List.map_cons, ih]

/-- Every variable produced by `freshVarsFor sorts k` has `id >= k`. -/
theorem freshVarsFor_id_ge {S : Type} (sorts : List S) (k : Nat) {v : Var S}
    (hv : List.Mem v (freshVarsFor sorts k)) : k <= v.id := by
  induction sorts generalizing k with
  | nil => exact False.elim ((mem_nil_iff v).mp hv)
  | cons a rest ih =>
    cases (mem_cons_iff v (Var.mk k a) (freshVarsFor rest (k + 1))).mp hv with
    | inl heq => rw [heq]; exact Nat.le_refl k
    | inr htail => have := ih (k + 1) htail; omega

/-- `freshVarsFor` produces a duplicate-free list of variables. -/
theorem freshVarsFor_nodup {S : Type} (sorts : List S) (k : Nat) :
    NoDupList (freshVarsFor sorts k) := by
  induction sorts generalizing k with
  | nil => exact NoDupList.nil
  | cons a rest ih =>
    refine NoDupList.cons (fun hmem => ?_) (ih (k + 1))
    have hge := freshVarsFor_id_ge rest (k + 1) hmem; dsimp only at hge; omega

/-- A guarded term `t | H` is well-sorted if `t` and every `u in H` are well-sorted. -/
def WellSortedGuarded (Sig : Signature) (gt : GuardedTerm Sig) : Prop :=
  WellSorted Sig gt.term /\ forall u, List.Mem u gt.guard -> WellSorted Sig u
/-- A guarded set `Gamma` is well-sorted if every guarded term in `Gamma` is well-sorted. -/
def WellSortedGamma (Sig : Signature) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma -> WellSortedGuarded Sig gt

/-- Any initial singleton `[initGuarded Sig h xs]` with matching sorts is well-sorted. -/
theorem initGuarded_wellSorted {Sig : Signature} (h : Sig.Sym) (xs : List (Var Sig.SortTy))
    (hs : xs.map Var.sort = Sig.argSorts h) : WellSortedGamma Sig [initGuarded Sig h xs] := by
  intro gt hgt
  cases (mem_cons_iff gt (initGuarded Sig h xs) []).mp hgt with
  | inl heq =>
    rw [heq]
    have hws := wellSorted_app_vars h xs hs
    refine And.intro hws (fun u hu => ?_)
    cases (mem_cons_iff u _ []).mp hu with
    | inl huq => rw [huq]; exact hws
    | inr hnil => exact False.elim ((mem_nil_iff u).mp hnil)
  | inr hnil => exact False.elim ((mem_nil_iff gt).mp hnil)

/-- Side condition for a single branch `(f, xs)` in `Expand`: `f` is allowed, result/argument
sorts match, and `xs` is duplicate-free and disjoint from `V(t) U V(H)`. -/
def ExpandBranchValid (Sig : Signature) (ExpandAllowed : Sig.Sym -> Prop)
    (gt : GuardedTerm Sig) (x : Var Sig.SortTy)
    (f : Sig.Sym) (xs : List (Var Sig.SortTy)) : Prop :=
  ExpandAllowed f /\
  Sig.resSort f = x.sort /\
  xs.map Var.sort = Sig.argSorts f /\
  NoDupList xs /\
  (forall v, List.Mem v xs -> Not (List.Mem v (guardedVars gt)))

/-- Branch descriptor pairing a function symbol with its fresh argument variables. -/
abbrev ExpandBranch (Sig : Signature) : Type := Prod Sig.Sym (List (Var Sig.SortTy))

/-- Map a branch `(f, xs)` to the expanded guarded term `t{x |-> f(xs)} | H{x |-> f(xs)}`. -/
def expandGuardedBranch {Sig : Signature} [DecidableEq Sig.SortTy]
    (gt : GuardedTerm Sig) (x : Var Sig.SortTy) (br : ExpandBranch Sig) : GuardedTerm Sig :=
  applySubstGuarded (singleSubst x (.app br.1 (br.2.map Term.var))) gt

/-- Generalized Figure 1 one-step derivation relation `Gamma ~~> Gamma'` parameterized by the
expansion-symbol predicate `ExpandAllowed` and precedence `prec`, with explicit `V(t) U V(H)`
freshness and duplicate-free binder discipline. -/
inductive DerivStepGen (Sig : Signature) [DecidableEq Sig.SortTy] (R : TRS Sig)
    (prec : Sig.Sym -> Sig.Sym -> Prop) (ExpandAllowed : Sig.Sym -> Prop) :
    ARS (GuardedSet Sig) where
  | decompose (pre post : GuardedSet Sig) (f : Sig.Sym)
      (ts : List (Term Sig.SortTy Sig.Sym)) (H : List (Term Sig.SortTy Sig.Sym)) :
      IsCtor Sig R f ->
      DerivStepGen Sig R prec ExpandAllowed
        (pre ++ { term := .app f ts, guard := H } :: post)
        (pre ++ (ts.map fun ti => { term := ti, guard := H }) ++ post)
  | expand (pre post : GuardedSet Sig) (gt : GuardedTerm Sig) (x : Var Sig.SortTy)
      (branches : List (ExpandBranch Sig)) :
      List.Mem x (termVars gt.term) ->
      (forall f, ExpandAllowed f -> Sig.resSort f = x.sort ->
        Exists fun xs => List.Mem (f, xs) branches) ->
      (forall f xs, List.Mem (f, xs) branches ->
        ExpandBranchValid Sig ExpandAllowed gt x f xs) ->
      DerivStepGen Sig R prec ExpandAllowed
        (pre ++ gt :: post)
        (pre ++ branches.map (expandGuardedBranch gt x) ++ post)
  | simplify (pre post : GuardedSet Sig) (t s : Term Sig.SortTy Sig.Sym)
      (H : List (Term Sig.SortTy Sig.Sym)) :
      Step Sig R t s ->
      DerivStepGen Sig R prec ExpandAllowed
        (pre ++ { term := t, guard := H } :: post)
        (pre ++ { term := s, guard := H } :: post)
  | delete (pre post : GuardedSet Sig) (t : Term Sig.SortTy Sig.Sym)
      (H : List (Term Sig.SortTy Sig.Sym)) (u : Term Sig.SortTy Sig.Sym) :
      List.Mem u H -> lpoGt prec u t ->
      DerivStepGen Sig R prec ExpandAllowed
        (pre ++ { term := t, guard := H } :: post)
        (pre ++ post)

/-- Membership decomposition for a three-part list `pre ++ mid ++ post`. -/
theorem mem_append3_cases {a : Type} {x : a} {pre mid post : List a}
    (h : List.Mem x (pre ++ mid ++ post)) :
    List.Mem x pre \/ List.Mem x mid \/ List.Mem x post :=
  match (mem_append_iff x (pre ++ mid) post).mp h with
  | .inl hpm => match (mem_append_iff x pre mid).mp hpm with | .inl hp => Or.inl hp | .inr hm => Or.inr (Or.inl hm)
  | .inr hpo => Or.inr (Or.inr hpo)

/-- Membership introduction for the left, middle, or right slice of `pre ++ mid ++ post`. -/
theorem mem_append3_left {a : Type} {x : a} {pre mid post : List a} (h : List.Mem x pre) :
    List.Mem x (pre ++ mid ++ post) :=
  (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr (Or.inl h)))
/-- Membership introduction for the middle slice of `pre ++ mid ++ post`. -/
theorem mem_append3_mid {a : Type} {x : a} {pre mid post : List a} (h : List.Mem x mid) :
    List.Mem x (pre ++ mid ++ post) :=
  (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr (Or.inr h)))
/-- Membership introduction for the right slice of `pre ++ mid ++ post`. -/
theorem mem_append3_right {a : Type} {x : a} {pre mid post : List a} (h : List.Mem x post) :
    List.Mem x (pre ++ mid ++ post) :=
  (mem_append_iff _ _ _).mpr (Or.inr h)

/-- Every one-step `DerivStepGen` preserves well-sortedness `WellSortedGamma`. -/
theorem derivStepGen_preserves_wellSorted {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop}
    {Gamma Gamma' : GuardedSet Sig}
    (hws : WellSortedGamma Sig Gamma) (hstep : DerivStepGen Sig R prec EA Gamma Gamma') :
    WellSortedGamma Sig Gamma' := by
  cases hstep with
  | decompose pre post f ts H _ =>
    have hgt := hws { term := .app f ts, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem
    match mem_append3_cases hmem with
    | .inl hp => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr (.inl hm) =>
      match (mem_map_iff _ gt ts).mp hm with
      | .intro ti hti => rw [<- hti.2]; exact And.intro ((wellSorted_app_iff.mp hgt.1).2 ti hti.1) hgt.2
    | .inr (.inr hpo) => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | expand pre post gt0 x branches _ _ hvalid =>
    have hgt0 := hws gt0 ((mem_append_iff gt0 pre (gt0 :: post)).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem
    match mem_append3_cases hmem with
    | .inl hp => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr (.inl hm) =>
      match (mem_map_iff (expandGuardedBranch gt0 x) gt branches).mp hm with
      | .intro br hbr =>
        rw [<- hbr.2]
        have hv := hvalid br.1 br.2 hbr.1
        have hsub_ws := wellSortedSubst_single (u := .app br.1 (br.2.map Term.var))
          hv.2.1 (wellSorted_app_vars br.1 br.2 hv.2.2.1)
        exact And.intro (wellSorted_subst hsub_ws hgt0.1) (fun u hu =>
          match (mem_map_iff _ u gt0.guard).mp hu with
          | .intro u0 hu0 => by rw [<- hu0.2]; exact wellSorted_subst hsub_ws (hgt0.2 u0 hu0.1))
    | .inr (.inr hpo) => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | simplify pre post t s H hrew =>
    have hgt := hws { term := t, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem
    match (mem_append_iff gt pre _).mp hmem with
    | .inl hp => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr hr => match (mem_cons_iff gt _ post).mp hr with
      | .inl heq => rw [heq]; exact And.intro (Step.preserves_wellSorted hgt.1 hrew) hgt.2
      | .inr hpo => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | delete pre post t H _ _ _ =>
    intro gt hmem
    match (mem_append_iff gt pre post).mp hmem with
    | .inl hp => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr hpo => exact hws gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
/-- Variable-preservation predicate `VP(Gamma)` (Definition 8): every variable occurring in `t`
occurs in some non-variable guard term `u in H \ V`. -/
def VP (Sig : Signature) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    forall y, List.Mem y (termVars gt.term) ->
      Exists fun u => List.Mem u gt.guard /\ Not (IsVar u) /\ List.Mem y (termVars u)
/-- Every initial singleton `[initGuarded Sig h xs]` satisfies `VP`. -/
theorem initGuarded_vp {Sig : Signature} (h : Sig.Sym) (xs : List (Var Sig.SortTy)) :
    VP Sig [initGuarded Sig h xs] := fun gt hgt y hy =>
  match (mem_cons_iff gt (initGuarded Sig h xs) []).mp hgt with
  | .inl heq => by
    rw [heq] at hy; rw [heq]
    exact Exists.intro (.app h (xs.map Term.var)) (And.intro (List.Mem.head []) (And.intro (fun h => h) hy))
  | .inr hnil => False.elim ((mem_nil_iff gt).mp hnil)
/-- Substitution preserves non-variable status of a term. -/
theorem not_isVar_subst {S F : Type} (sigma : Subst S F) {u : Term S F} (hnv : Not (IsVar u)) :
    Not (IsVar (subst sigma u)) := by
  cases u with | var _ => exact False.elim (hnv trivial) | app _ _ => rw [subst_app]; exact fun h => h
/-- Shared variable-preservation theorem for `DerivStepGen` (instantiating Lemmas 9, 19, and 29). -/
theorem derivStepGen_preserves_vp {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop}
    {Gamma Gamma' : GuardedSet Sig}
    (hvp : VP Sig Gamma) (hstep : DerivStepGen Sig R prec EA Gamma Gamma') : VP Sig Gamma' := by
  cases hstep with
  | decompose pre post f ts H _ =>
    have hgt := hvp { term := .app f ts, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem y hy
    match mem_append3_cases hmem with
    | .inl hp => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) y hy
    | .inr (.inl hm) =>
      match (mem_map_iff _ gt ts).mp hm with
      | .intro ti hti =>
        rw [<- hti.2] at hy; rw [<- hti.2]
        exact hgt y ((mem_termVars_app_iff y f ts).mpr (Exists.intro ti (And.intro hti.1 hy)))
    | .inr (.inr hpo) => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) y hy
  | expand pre post gt0 x branches _ _ _ =>
    have hgt0 := hvp gt0 ((mem_append_iff gt0 pre (gt0 :: post)).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem y hy
    match mem_append3_cases hmem with
    | .inl hp => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) y hy
    | .inr (.inl hm) =>
      match (mem_map_iff (expandGuardedBranch gt0 x) gt branches).mp hm with
      | .intro br hbr =>
        rw [<- hbr.2] at hy; rw [<- hbr.2]
        let sigma := singleSubst x (.app br.1 (br.2.map Term.var))
        match (mem_termVars_subst_iff sigma gt0.term y).mp hy with
        | .intro z hz => match hgt0 z hz.1 with
          | .intro u hu =>
            exact Exists.intro (subst sigma u) (And.intro (mem_map_of_mem (subst sigma) hu.1)
              (And.intro (not_isVar_subst sigma hu.2.1)
                ((mem_termVars_subst_iff sigma u y).mpr (Exists.intro z (And.intro hu.2.2 hz.2)))))
    | .inr (.inr hpo) => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) y hy
  | simplify pre post t s H hrew =>
    have hgt := hvp { term := t, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem y hy
    match (mem_append_iff gt pre _).mp hmem with
    | .inl hp => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) y hy
    | .inr hr => match (mem_cons_iff gt _ post).mp hr with
      | .inl heq => rw [heq] at hy; rw [heq]; exact hgt y (Step.vars_subset hrew y hy)
      | .inr hpo => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) y hy
  | delete pre post t H _ _ _ =>
    intro gt hmem y hy
    match (mem_append_iff gt pre post).mp hmem with
    | .inl hp => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) y hy
    | .inr hpo => exact hvp gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) y hy

/-- Automatic constructor derivation: for any constructor `h`, `[initGuarded Sig h xs]` derives
the empty set `[]` via one `Decompose` step followed by `Delete` on each variable argument. -/
theorem ctor_derives_empty_gen {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop}
    {h : Sig.Sym} (hc : IsCtor Sig R h) (xs : List (Var Sig.SortTy)) :
    RedStar (DerivStepGen Sig R prec EA) [initGuarded Sig h xs] [] := by
  let rootT : Term Sig.SortTy Sig.Sym := .app h (xs.map Term.var)
  have hdecomp : DerivStepGen Sig R prec EA [initGuarded Sig h xs]
      ((xs.map Term.var).map fun ti => { term := ti, guard := [rootT] }) := by
    have hstep := DerivStepGen.decompose (R := R) (prec := prec) (ExpandAllowed := EA)
      [] [] h (xs.map Term.var) [rootT] hc
    simpa only [initGuarded, rootT, List.nil_append, List.append_nil] using hstep
  have hdel_all : forall ts : List (Term Sig.SortTy Sig.Sym),
      (forall t, List.Mem t ts -> lpoGt prec rootT t) ->
      RedStar (DerivStepGen Sig R prec EA) (ts.map fun ti => { term := ti, guard := [rootT] }) [] := by
    intro ts
    induction ts with
    | nil => intro _; exact RedStar.refl []
    | cons a rest ih =>
      intro hall
      have h1 : DerivStepGen Sig R prec EA
          ({ term := a, guard := [rootT] } :: (rest.map fun ti => { term := ti, guard := [rootT] }))
          (rest.map fun ti => { term := ti, guard := [rootT] }) :=
        DerivStepGen.delete [] (rest.map fun ti => { term := ti, guard := [rootT] })
          a [rootT] rootT (List.Mem.head []) (hall a (List.Mem.head rest))
      exact RedStar.head h1 (ih (fun t ht => hall t (List.Mem.tail a ht)))
  exact RedStar.head hdecomp (hdel_all (xs.map Term.var) (fun t ht => lpoGt_of_mem_arg ht))

/-- Variables of `applySubstGuarded sigma_i gt` lie in `xs U ((V(t) U V(H)) \ {x})`. -/
theorem mem_guardedVars_expand_cases {Sig : Signature} [DecidableEq Sig.SortTy]
    {gt : GuardedTerm Sig} {x : Var Sig.SortTy} {f : Sig.Sym} {xs : List (Var Sig.SortTy)} {v : Var Sig.SortTy}
    (hv : List.Mem v (guardedVars (expandGuardedBranch gt x (f, xs)))) :
    List.Mem v xs \/ (List.Mem v (guardedVars gt) /\ Not (v = x)) := by
  let sigma := singleSubst x (.app f (xs.map Term.var))
  have hsingle : forall s : Term Sig.SortTy Sig.Sym,
      List.Mem v (termVars (subst sigma s)) -> List.Mem v xs \/ (List.Mem v (termVars s) /\ Not (v = x)) := by
    intro s hs
    match (mem_termVars_subst_iff sigma s v).mp hs with
    | .intro z hz =>
      by_cases hzx : z = x
      . subst hzx
        have hv2 : List.Mem v (termListVars (xs.map (Term.var : Var Sig.SortTy -> Term Sig.SortTy Sig.Sym))) := by
          simpa only [sigma, singleSubst, ite_true, termVars] using hz.2
        rw [termListVars_map_var] at hv2; exact Or.inl hv2
      . have hv2 : List.Mem v [z] := by simpa only [sigma, singleSubst, hzx, ite_false, termVars] using hz.2
        cases (mem_cons_iff v z []).mp hv2 with
        | inl hvz => subst hvz; exact Or.inr (And.intro hz.1 hzx)
        | inr hnil => exact False.elim ((mem_nil_iff v).mp hnil)
  cases (mem_append_iff v _ _).mp hv with
  | inl ht =>
    cases hsingle gt.term ht with
    | inl hxs => exact Or.inl hxs
    | inr hrt => exact Or.inr (And.intro ((mem_append_iff v _ _).mpr (Or.inl hrt.1)) hrt.2)
  | inr hh =>
    match (mem_termListVars_iff v _).mp hh with
    | .intro u hu =>
      match (mem_map_iff (subst sigma) u gt.guard).mp hu.1 with
      | .intro u0 hu0 =>
        cases hsingle u0 (by rw [hu0.2]; exact hu.2) with
        | inl hxs => exact Or.inl hxs
        | inr hru =>
          exact Or.inr (And.intro ((mem_append_iff v _ _).mpr
            (Or.inr ((mem_termListVars_iff v gt.guard).mpr (Exists.intro u0 (And.intro hu0.1 hru.1))))) hru.2)

/-- Shared `Expand` Case 1 substitution bridge for Lemmas 11, 23, and 33. -/
theorem expand_case1_subst_eq {Sig : Signature} [DecidableEq Sig.SortTy]
    {EA : Sig.Sym -> Prop} {gt : GuardedTerm Sig} {x : Var Sig.SortTy}
    {f : Sig.Sym} {xs : List (Var Sig.SortTy)} {ws : List (Term Sig.SortTy Sig.Sym)}
    {sigma_g : Subst Sig.SortTy Sig.Sym}
    (hbr : ExpandBranchValid Sig EA gt x f xs)
    (hws_sig : WellSortedSubst Sig sigma_g) (hgr_sig : GroundOn (guardedVars gt) sigma_g)
    (hxeq : sigma_g x = .app f ws) (hx_ws : WellSorted Sig (.app f ws)) (hx_gr : IsGround (.app f ws)) :
    let gt' := expandGuardedBranch gt x (f, xs)
    let sigma_i := singleSubst x (.app f (xs.map Term.var))
    let sigma'_g := overrideVars sigma_g xs ws
    WellSortedSubst Sig sigma'_g /\
    GroundOn (guardedVars gt') sigma'_g /\
    subst sigma'_g gt'.term = subst sigma_g gt.term /\
    (forall u, List.Mem u gt.guard -> subst sigma'_g (subst sigma_i u) = subst sigma_g u) /\
    (forall P : Sig.Sym -> Prop,
      SubstOnlySyms P (guardedVars gt) sigma_g ->
      (forall w, List.Mem w ws -> OnlySyms P w) ->
      SubstOnlySyms P (guardedVars gt') sigma'_g) := by
  intro gt' sigma_i sigma'_g
  have hws_pair := wellSorted_app_iff.mp hx_ws
  have hsorts : ws.map (termSort Sig) = xs.map Var.sort := hws_pair.1.trans hbr.2.2.1.symm
  have hlen : xs.length = ws.length := by
    have h1 := congrArg List.length hsorts; simp only [List.length_map] at h1; exact h1.symm
  have hws' := wellSortedSubst_overrideVars hws_sig xs ws hsorts hws_pair.2
  have hgr' : GroundOn (guardedVars gt') sigma'_g := fun v hv =>
    overrideVars_prop hlen ((isGround_app_iff f ws).mp hx_gr) (fun hnot =>
      match mem_guardedVars_expand_cases hv with
      | .inl hxs => False.elim (hnot hxs) | .inr hgtv => hgr_sig v hgtv.1)
  have hcomp_on : forall v, List.Mem v (guardedVars gt) -> compSubst sigma'_g sigma_i v = sigma_g v := by
    intro v hv; unfold compSubst
    by_cases hvx : v = x
    . subst hvx; simp only [sigma_i, singleSubst, ite_true, subst_app, sigma'_g]
      rw [map_subst_overrideVars_vars sigma_g xs ws hbr.2.2.2.1 hlen, hxeq]
    . simp only [sigma_i, singleSubst, hvx, ite_false, subst, sigma'_g]
      exact overrideVars_of_not_mem sigma_g xs ws (fun hxs => hbr.2.2.2.2 v hxs hv)
  have ht_eq : subst sigma'_g gt'.term = subst sigma_g gt.term := by
    change subst sigma'_g (subst sigma_i gt.term) = subst sigma_g gt.term
    rw [<- subst_comp]; exact subst_congr (fun v hv => hcomp_on v ((mem_append_iff v _ _).mpr (Or.inl hv)))
  have hu_eq : forall u, List.Mem u gt.guard -> subst sigma'_g (subst sigma_i u) = subst sigma_g u := by
    intro u hu; rw [<- subst_comp]
    exact subst_congr (fun v hv => hcomp_on v ((mem_append_iff v _ _).mpr
      (Or.inr ((mem_termListVars_iff v gt.guard).mpr (Exists.intro u (And.intro hu hv))))))
  have hsym' : forall P : Sig.Sym -> Prop,
      SubstOnlySyms P (guardedVars gt) sigma_g -> (forall w, List.Mem w ws -> OnlySyms P w) ->
      SubstOnlySyms P (guardedVars gt') sigma'_g := fun P hP hwsP v hv =>
    overrideVars_prop hlen hwsP (fun hnot =>
      match mem_guardedVars_expand_cases hv with
      | .inl hxs => False.elim (hnot hxs) | .inr hgtv => hP v hgtv.1)
  exact And.intro hws' (And.intro hgr' (And.intro ht_eq (And.intro hu_eq hsym')))

/-- Shared `Expand` Case 2 substitution bridge for Lemmas 11, 23, and 33. -/
theorem expand_case2_subst_red {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop}
    (hTrans : forall f g h, prec f g -> prec g h -> prec f h)
    {gt : GuardedTerm Sig} {x : Var Sig.SortTy}
    {g : Sig.Sym} {xs : List (Var Sig.SortTy)} {wgs : List (Term Sig.SortTy Sig.Sym)}
    {sigma_g : Subst Sig.SortTy Sig.Sym}
    (hbr : ExpandBranchValid Sig EA gt x g xs)
    (hws_sig : WellSortedSubst Sig sigma_g) (hgr_sig : GroundOn (guardedVars gt) sigma_g)
    (hred : RedStar (Step Sig R) (sigma_g x) (.app g wgs))
    (hlpo : lpoGt prec (sigma_g x) (.app g wgs))
    (hcg_ws : WellSorted Sig (.app g wgs)) (hcg_gr : IsGround (.app g wgs)) :
    let gt' := expandGuardedBranch gt x (g, xs)
    let sigma_i := singleSubst x (.app g (xs.map Term.var))
    let sigma'_g := overrideVars sigma_g xs wgs
    WellSortedSubst Sig sigma'_g /\
    GroundOn (guardedVars gt') sigma'_g /\
    RedStar (Step Sig R) (subst sigma_g gt.term) (subst sigma'_g gt'.term) /\
    (forall u, List.Mem u gt.guard ->
      subst sigma_g u = subst sigma'_g (subst sigma_i u) \/
      lpoGt prec (subst sigma_g u) (subst sigma'_g (subst sigma_i u))) /\
    (forall P : Sig.Sym -> Prop,
      SubstOnlySyms P (guardedVars gt) sigma_g ->
      (forall w, List.Mem w wgs -> OnlySyms P w) ->
      SubstOnlySyms P (guardedVars gt') sigma'_g) := by
  intro gt' sigma_i sigma'_g
  have hws_pair := wellSorted_app_iff.mp hcg_ws
  have hsorts : wgs.map (termSort Sig) = xs.map Var.sort := hws_pair.1.trans hbr.2.2.1.symm
  have hlen : xs.length = wgs.length := by
    have h1 := congrArg List.length hsorts; simp only [List.length_map] at h1; exact h1.symm
  have hws' := wellSortedSubst_overrideVars hws_sig xs wgs hsorts hws_pair.2
  have hgr' : GroundOn (guardedVars gt') sigma'_g := fun v hv =>
    overrideVars_prop hlen ((isGround_app_iff g wgs).mp hcg_gr) (fun hnot =>
      match mem_guardedVars_expand_cases hv with
      | .inl hxs => False.elim (hnot hxs) | .inr hgtv => hgr_sig v hgtv.1)
  have hx_img : compSubst sigma'_g sigma_i x = .app g wgs := by
    unfold compSubst; simp only [sigma_i, singleSubst, ite_true, subst_app, sigma'_g]
    rw [map_subst_overrideVars_vars sigma_g xs wgs hbr.2.2.2.1 hlen]
  have hother : forall v, List.Mem v (guardedVars gt) -> Not (v = x) ->
      compSubst sigma'_g sigma_i v = sigma_g v := by
    intro v hv hne; unfold compSubst
    simp only [sigma_i, singleSubst, hne, ite_false, subst, sigma'_g]
    exact overrideVars_of_not_mem sigma_g xs wgs (fun hxs => hbr.2.2.2.2 v hxs hv)
  have ht_red : RedStar (Step Sig R) (subst sigma_g gt.term) (subst sigma'_g gt'.term) := by
    change RedStar (Step Sig R) (subst sigma_g gt.term) (subst sigma'_g (subst sigma_i gt.term))
    rw [<- subst_comp]
    refine redStar_subst_pointwise (fun v hv => ?_)
    by_cases hvx : v = x
    . subst hvx; rw [hx_img]; exact hred
    . rw [hother v ((mem_append_iff v _ _).mpr (Or.inl hv)) hvx]; exact RedStar.refl _
  have hu_ge : forall u, List.Mem u gt.guard ->
      subst sigma_g u = subst sigma'_g (subst sigma_i u) \/
      lpoGt prec (subst sigma_g u) (subst sigma'_g (subst sigma_i u)) := by
    intro u hu; rw [<- subst_comp]
    refine lpoGt_subst_pointwise hTrans (fun v hv => ?_)
    by_cases hvx : v = x
    . subst hvx; rw [hx_img]; exact Or.inr hlpo
    . have hv_in : List.Mem v (guardedVars gt) :=
        (mem_append_iff v _ _).mpr (Or.inr ((mem_termListVars_iff v gt.guard).mpr (Exists.intro u (And.intro hu hv))))
      rw [hother v hv_in hvx]; exact Or.inl rfl
  have hsym' : forall P : Sig.Sym -> Prop,
      SubstOnlySyms P (guardedVars gt) sigma_g -> (forall w, List.Mem w wgs -> OnlySyms P w) ->
      SubstOnlySyms P (guardedVars gt') sigma'_g := fun P hP hwsP v hv =>
    overrideVars_prop hlen hwsP (fun hnot =>
      match mem_guardedVars_expand_cases hv with
      | .inl hxs => False.elim (hnot hxs) | .inr hgtv => hP v hgtv.1)
  exact And.intro hws' (And.intro hgr' (And.intro ht_red (And.intro hu_ge hsym')))

/-- Unified parameterized well-founded induction schema `WISGen`, specializing simultaneously to
`WIS` (Definition 10), `WIS_l` (Definition 22), and `WIS_S` (Definition 32). -/
def WISGen (Sig : Signature) (R : TRS Sig) (prec : Sig.Sym -> Sig.Sym -> Prop)
    (SymGuard : Sig.Sym -> Prop) (WgGuard : Term Sig.SortTy Sig.Sym -> Prop)
    (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    forall sigma_g : Subst Sig.SortTy Sig.Sym,
      WellSortedSubst Sig sigma_g ->
      GroundOn (guardedVars gt) sigma_g ->
      SubstOnlySyms SymGuard (guardedVars gt) sigma_g ->
      (forall u, List.Mem u gt.guard ->
        forall wg, WellSorted Sig wg -> IsGround wg -> WgGuard wg ->
          lpoGt prec (subst sigma_g u) wg -> SC Sig R wg) ->
      SC Sig R (subst sigma_g gt.term)

/-- Master backward-preservation theorem unifying Lemmas 11, 23, and 33 under one proof engine. -/
theorem wisGen_backward {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA SymGuard : Sig.Sym -> Prop} {WgGuard : Term Sig.SortTy Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec)
    (hctor_ea : forall f, IsCtor Sig R f -> EA f)
    (hctor_sym : forall f, IsCtor Sig R f -> SymGuard f)
    {Gamma Gamma' : GuardedSet Sig}
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma)
    (hstep : DerivStepGen Sig R prec EA Gamma Gamma')
    (hnotEA_wg : forall f ws, Not (EA f) -> WellSorted Sig (.app f ws) -> IsGround (.app f ws) ->
      WgGuard (.app f ws))
    (hdel_wg : forall gt, List.Mem gt Gamma -> forall sigma_g : Subst Sig.SortTy Sig.Sym,
      WellSortedSubst Sig sigma_g -> WgGuard (subst sigma_g gt.term))
    (hwis' : WISGen Sig R prec SymGuard WgGuard Gamma') :
    WISGen Sig R prec SymGuard WgGuard Gamma := by
  cases hstep with
  | decompose pre post f ts H hc =>
    intro gt hmem sigma_g hws_s hgr_s hsym_s hbeta
    cases (mem_append_iff gt pre _).mp hmem with
    | inl hp_m => exact hwis' gt (mem_append3_left hp_m) sigma_g hws_s hgr_s hsym_s hbeta
    | inr hr =>
      cases (mem_cons_iff gt _ post).mp hr with
      | inl heq =>
        rw [heq]; simp only [subst_app]
        refine sc_app_ctor hc (fun a ha => match (mem_map_iff (subst sigma_g) a ts).mp ha with
          | .intro ti hti => by
            rw [<- hti.2]
            have hmem_ti : List.Mem ({ term := ti, guard := H } : GuardedTerm Sig)
                (pre ++ (ts.map fun tj => ({ term := tj, guard := H } : GuardedTerm Sig)) ++ post) :=
              mem_append3_mid (mem_map_of_mem (fun tj => ({ term := tj, guard := H } : GuardedTerm Sig)) hti.1)
            have hsubv : forall v, List.Mem v (guardedVars { term := ti, guard := H }) ->
                List.Mem v (guardedVars gt) := fun v hv => by
              rw [heq]
              cases (mem_append_iff v _ _).mp hv with
              | inl hvt =>
                exact (mem_append_iff v _ _).mpr (Or.inl ((mem_termVars_app_iff v f ts).mpr
                  (Exists.intro ti (And.intro hti.1 hvt))))
              | inr hvh => exact (mem_append_iff v _ _).mpr (Or.inr hvh)
            exact hwis' { term := ti, guard := H } hmem_ti sigma_g hws_s
              (fun v hv => hgr_s v (hsubv v hv)) (fun v hv => hsym_s v (hsubv v hv))
              (fun u hu => hbeta u (by rw [heq]; exact hu)))
      | inr hpo => exact hwis' gt (mem_append3_right hpo) sigma_g hws_s hgr_s hsym_s hbeta
  | expand pre post gt0 x branches hx hcomp hvalid =>
    intro gt hmem sigma_g hws_s hgr_s hsym_s hbeta
    cases (mem_append_iff gt pre _).mp hmem with
    | inl hp_m => exact hwis' gt (mem_append3_left hp_m) sigma_g hws_s hgr_s hsym_s hbeta
    | inr hr =>
      cases (mem_cons_iff gt gt0 post).mp hr with
      | inl heq =>
        rw [heq] at hgr_s hsym_s hbeta; rw [heq]
        have hx_in : List.Mem x (guardedVars gt0) := (mem_append_iff x _ _).mpr (Or.inl hx)
        have hx_gr := hgr_s x hx_in; have hx_ws := (hws_s x).2
        have hx_sort := (hws_s x).1; have hx_sym := hsym_s x hx_in
        cases hxeq : sigma_g x with
        | var v => exact False.elim (not_isGround_var v (by rw [<- hxeq]; exact hx_gr))
        | app f ws =>
          rw [hxeq] at hx_gr hx_ws hx_sort hx_sym
          by_cases hf_ea : EA f
          . match hcomp f hf_ea hx_sort with
            | .intro xs hxs =>
              have hbr := hvalid f xs hxs
              have hbridge := expand_case1_subst_eq hbr hws_s hgr_s hxeq hx_ws hx_gr
              let sigma_i := singleSubst x (.app f (xs.map Term.var))
              let sigma'_g := overrideVars sigma_g xs ws
              have hmem_br := mem_append3_mid (pre := pre) (post := post)
                (mem_map_of_mem (expandGuardedBranch gt0 x) hxs)
              have hsc' := hwis' (expandGuardedBranch gt0 x (f, xs)) hmem_br sigma'_g hbridge.1 hbridge.2.1
                (hbridge.2.2.2.2 SymGuard hsym_s (onlySyms_app_iff.mp hx_sym).2)
                (fun u' hu' wg hwg_ws hwg_gr hwg_g hlt =>
                  match (mem_map_iff (subst sigma_i) u' gt0.guard).mp hu' with
                  | .intro u0 hu0 => by
                    rw [<- hu0.2, hbridge.2.2.2.1 u0 hu0.1] at hlt
                    exact hbeta u0 hu0.1 wg hwg_ws hwg_gr hwg_g hlt)
              rw [hbridge.2.2.1] at hsc'; exact hsc'
          . have hgt0_vp := hvp gt0 ((mem_append_iff gt0 pre (gt0 :: post)).mpr (Or.inr (List.Mem.head post)))
            match hgt0_vp x hx with
            | .intro u0 hu0 =>
              have hsc_x : SC Sig R (sigma_g x) :=
                hbeta u0 hu0.1 (sigma_g x) (by rw [hxeq]; exact hx_ws) (by rw [hxeq]; exact hx_gr)
                  (by rw [hxeq]; exact hnotEA_wg f ws hf_ea hx_ws hx_gr)
                  (lpoGt_stable sigma_g (lpoGt.var_mem hu0.2.2 (fun h => hu0.2.1 (by rw [h]; trivial))))
              match hsc_x with
              | .intro cg hcg =>
                have hcg_ws := redStar_preserves_wellSorted (by rw [hxeq]; exact hx_ws) hcg.2.2
                have hcg_sort : termSort Sig cg = x.sort := (redStar_preserves_sort hcg.2.2).symm.trans (hws_s x).1
                cases hcgeq : cg with
                | var v => exact False.elim (not_isGround_var v (by rw [<- hcgeq]; exact hcg.1))
                | app g wgs =>
                  rw [hcgeq] at hcg hcg_ws hcg_sort
                  have hg_c := (onlySyms_app_iff.mp hcg.2.1).1
                  match hcomp g (hctor_ea g hg_c) hcg_sort with
                  | .intro xs hxs =>
                    have hbr := hvalid g xs hxs
                    have hnc : Not (IsCtorTerm (IsCtor Sig R) (sigma_g x)) := fun hct =>
                      hf_ea (hctor_ea f (onlySyms_app_iff.mp (by rw [<- hxeq]; exact hct)).1)
                    have hlpo_x := lemma5_lpoGt_nonCtor_ctor hp (by rw [hxeq]; exact hx_gr) hnc hcg.1 hcg.2.1
                    have hbridge := expand_case2_subst_red hp.trans hbr hws_s hgr_s hcg.2.2 hlpo_x hcg_ws hcg.1
                    let sigma_i := singleSubst x (.app g (xs.map Term.var))
                    let sigma'_g := overrideVars sigma_g xs wgs
                    have hmem_br := mem_append3_mid (pre := pre) (post := post)
                      (mem_map_of_mem (expandGuardedBranch gt0 x) hxs)
                    have hwgs_sym : forall w, List.Mem w wgs -> OnlySyms SymGuard w :=
                      fun w hw => onlySyms_mono hctor_sym ((onlySyms_app_iff.mp hcg.2.1).2 w hw)
                    have hsc' := hwis' (expandGuardedBranch gt0 x (g, xs)) hmem_br sigma'_g hbridge.1 hbridge.2.1
                      (hbridge.2.2.2.2 SymGuard hsym_s hwgs_sym)
                      (fun u' hu' wg hwg_ws hwg_gr hwg_g hlt =>
                        match (mem_map_iff (subst sigma_i) u' gt0.guard).mp hu' with
                        | .intro u1 hu1 => by
                          rw [<- hu1.2] at hlt
                          cases hbridge.2.2.2.1 u1 hu1.1 with
                          | inl heq_u => rw [<- heq_u] at hlt; exact hbeta u1 hu1.1 wg hwg_ws hwg_gr hwg_g hlt
                          | inr hgt_u =>
                            exact hbeta u1 hu1.1 wg hwg_ws hwg_gr hwg_g (lpoGt_trans hp.trans hgt_u hlt))
                    exact sc_of_redStar hbridge.2.2.1 hsc'
      | inr hpo => exact hwis' gt (mem_append3_right hpo) sigma_g hws_s hgr_s hsym_s hbeta
  | simplify pre post t s H hrew =>
    intro gt hmem sigma_g hws_s hgr_s hsym_s hbeta
    cases (mem_append_iff gt pre _).mp hmem with
    | inl hp_m => exact hwis' gt ((mem_append_iff _ _ _).mpr (Or.inl hp_m)) sigma_g hws_s hgr_s hsym_s hbeta
    | inr hr =>
      cases (mem_cons_iff gt _ post).mp hr with
      | inl heq =>
        rw [heq] at hgr_s hsym_s hbeta; rw [heq]
        have hsubv : forall v, List.Mem v (guardedVars { term := s, guard := H }) ->
            List.Mem v (guardedVars { term := t, guard := H }) := fun v hv =>
          match (mem_append_iff v _ _).mp hv with
          | .inl hvs => (mem_append_iff v _ _).mpr (Or.inl (Step.vars_subset hrew v hvs))
          | .inr hvh => (mem_append_iff v _ _).mpr (Or.inr hvh)
        have hsc_s := hwis' { term := s, guard := H } ((mem_append_iff _ _ _).mpr (Or.inr (List.Mem.head post)))
          sigma_g hws_s (fun v hv => hgr_s v (hsubv v hv)) (fun v hv => hsym_s v (hsubv v hv)) hbeta
        exact sc_of_redStar (RedStar.single (Step.stable hws_s hrew)) hsc_s
      | inr hpo =>
        exact hwis' gt ((mem_append_iff _ _ _).mpr (Or.inr (List.Mem.tail _ hpo))) sigma_g hws_s hgr_s hsym_s hbeta
  | delete pre post t H u hu hlt =>
    intro gt hmem sigma_g hws_s hgr_s hsym_s hbeta
    cases (mem_append_iff gt pre _).mp hmem with
    | inl hp_m => exact hwis' gt ((mem_append_iff _ _ _).mpr (Or.inl hp_m)) sigma_g hws_s hgr_s hsym_s hbeta
    | inr hr =>
      cases (mem_cons_iff gt _ post).mp hr with
      | inl heq =>
        have hgt_mem : List.Mem gt (pre ++ { term := t, guard := H } :: post) :=
          (mem_append_iff gt pre _).mpr (Or.inr (by rw [heq]; exact List.Mem.head post))
        have hwg_t := hdel_wg gt hgt_mem sigma_g hws_s
        rw [heq] at hgr_s hbeta hwg_t; rw [heq]
        have hgt_ws := (hws { term := t, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))).1
        have ht_gr := isGround_subst_of_groundOn (fun v hv => hgr_s v ((mem_append_iff v _ _).mpr (Or.inl hv)))
        exact hbeta u hu (subst sigma_g t) (wellSorted_subst hws_s hgt_ws) ht_gr hwg_t (lpoGt_stable sigma_g hlt)
      | inr hpo => exact hwis' gt ((mem_append_iff _ _ _).mpr (Or.inr hpo)) sigma_g hws_s hgr_s hsym_s hbeta

/-- Every term satisfies `OnlySyms (fun _ => True)`. -/
theorem onlySyms_true {S F : Type} (t : Term S F) : OnlySyms (fun _ => True) t :=
  term_ind (P := fun s => OnlySyms (fun _ => True) s) OnlySyms.var (fun f args ih => OnlySyms.app f args trivial ih) t

/-- Ground term decomposition `h(ts) = h(xs) theta_g` for any duplicate-free `xs` matching `Sig.argSorts h`. -/
theorem ground_app_as_instance {Sig : Signature} [DecidableEq Sig.SortTy]
    (h : Sig.Sym) (xs : List (Var Sig.SortTy)) (ts : List (Term Sig.SortTy Sig.Sym))
    (hnd : NoDupList xs) (hxs_sorts : xs.map Var.sort = Sig.argSorts h)
    (hws : WellSorted Sig (.app h ts)) (hgr : IsGround (.app h ts)) :
    let theta_g := overrideVars idSubst xs ts
    WellSortedSubst Sig theta_g /\
    GroundOn (guardedVars (initGuarded Sig h xs)) theta_g /\
    subst theta_g (.app h (xs.map Term.var)) = .app h ts := by
  intro theta_g
  have hpair := wellSorted_app_iff.mp hws
  have hsorts : ts.map (termSort Sig) = xs.map Var.sort := hpair.1.trans hxs_sorts.symm
  have hlen : xs.length = ts.length := by
    have h1 := congrArg List.length hsorts; simp only [List.length_map] at h1; exact h1.symm
  have hws_th := wellSortedSubst_overrideVars (wellSortedSubst_id Sig) xs ts hsorts hpair.2
  have hgr_th : GroundOn (guardedVars (initGuarded Sig h xs)) theta_g := fun v hv =>
    overrideVars_prop hlen ((isGround_app_iff h ts).mp hgr) (fun hnot => False.elim (hnot (by
      cases (mem_append_iff v _ _).mp hv with
      | inl ht => simp only [initGuarded, termVars, termListVars_map_var] at ht; exact ht
      | inr hh =>
        simp only [initGuarded, guardVars, termListVars, List.append_nil, termVars, termListVars_map_var] at hh
        exact hh)))
  exact And.intro hws_th (And.intro hgr_th (by rw [subst_app, map_subst_overrideVars_vars idSubst xs ts hnd hlen]))

/-! ## Section 2: Global Sufficient Completeness (Paper Section 3: Lemmas 9, 11 and Theorem 12) -/

/-- Global derivation step `Gamma ~~> Gamma'` (Definition 7, Figure 1). -/
abbrev DerivStep (Sig : Signature) [DecidableEq Sig.SortTy] (R : TRS Sig)
    (prec : Sig.Sym -> Sig.Sym -> Prop) : ARS (GuardedSet Sig) :=
  DerivStepGen Sig R prec (IsCtor Sig R)

/-- **Lemma 9 (Kikuchi and Aoto 2021, Section 3):**
If `Gamma ~~> Gamma'` and `VP(Gamma)`, then `VP(Gamma')`. -/
theorem lemma9_vp_preserved {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig}
    (hvp : VP Sig Gamma) (hstep : DerivStep Sig R prec Gamma Gamma') : VP Sig Gamma' :=
  derivStepGen_preserves_vp hvp hstep

/-- Well-founded induction schema predicate `WIS(Gamma)` (Definition 10, equation WIS 1). -/
def WIS (Sig : Signature) (R : TRS Sig) (prec : Sig.Sym -> Sig.Sym -> Prop)
    (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    forall sigma_g : Subst Sig.SortTy Sig.Sym,
      WellSortedSubst Sig sigma_g -> GroundOn (guardedVars gt) sigma_g ->
      (forall u, List.Mem u gt.guard ->
        forall wg, WellSorted Sig wg -> IsGround wg -> lpoGt prec (subst sigma_g u) wg -> SC Sig R wg) ->
      SC Sig R (subst sigma_g gt.term)

/-- Equivalence between `WIS` and `WISGen` with trivial symbol and term guards. -/
theorem wis_iff_wisGen {Sig : Signature} {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {Gamma : GuardedSet Sig} :
    WIS Sig R prec Gamma <-> WISGen Sig R prec (fun _ => True) (fun _ => True) Gamma := by
  constructor
  . intro h gt hgt s hws hgr _ hbeta; exact h gt hgt s hws hgr (fun u hu wg hw hg hl => hbeta u hu wg hw hg trivial hl)
  . intro h gt hgt s hws hgr hbeta
    exact h gt hgt s hws hgr (fun v _ => onlySyms_true (s v)) (fun u hu wg hw hg _ hl => hbeta u hu wg hw hg hl)

/-- **Lemma 11 (Kikuchi and Aoto 2021, Section 3):**
Under a global precedence (`D > C`), if `Gamma ~~> Gamma'`, `WellSortedGamma Gamma`, and
`VP(Gamma)`, then `WIS(Gamma')` implies `WIS(Gamma)`. -/
theorem lemma11_wis_backward {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    {Gamma Gamma' : GuardedSet Sig} (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma)
    (hstep : DerivStep Sig R prec Gamma Gamma') (hwis' : WIS Sig R prec Gamma') :
    WIS Sig R prec Gamma :=
  wis_iff_wisGen.mpr (wisGen_backward hp (fun _ hc => hc) (fun _ _ => trivial) hws hvp hstep
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (wis_iff_wisGen.mp hwis'))

/-- Multi-step backward preservation of `WIS` along `RedStar (DerivStep Sig R prec)`. -/
theorem lemma11_wis_backward_star {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    {Gamma Gamma' : GuardedSet Sig} (hstar : RedStar (DerivStep Sig R prec) Gamma Gamma')
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma) (hwis' : WIS Sig R prec Gamma') :
    WIS Sig R prec Gamma :=
  RedStar.induction_head
    (P := fun G G' => WellSortedGamma Sig G -> VP Sig G -> WIS Sig R prec G' -> WIS Sig R prec G)
    (fun _ _ _ hw => hw)
    (fun hstep _ ih hwsG hvpG hwisG' =>
      lemma11_wis_backward hp hwsG hvpG hstep
        (ih (derivStepGen_preserves_wellSorted hwsG hstep) (lemma9_vp_preserved hvpG hstep) hwisG'))
    hstar hws hvp hwis'

/-- **Theorem 12 (Kikuchi and Aoto 2021, Section 3):**
If `{h(xs) | {h(xs)}} ~~>* {}` for every `h in F` under a global precedence (`D > C`), then `R`
is globally sufficiently complete. -/
theorem theorem12_global_sufficient_completeness {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    (hderiv : forall h : Sig.Sym,
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStep Sig R prec) [initGuarded Sig h xs] []) :
    GlobalSC Sig R := by
  intro tg
  refine WellFounded.induction (C := fun t => WellSorted Sig t -> IsGround t -> SC Sig R t)
    (lpoGt_wf prec hp.wf) tg ?_
  intro t ih hws hgr
  cases t with
  | var v => exact False.elim (not_isGround_var v hgr)
  | app h ts =>
    match hderiv h with
    | .intro xs (.intro hnd (.intro hxs_sorts hstar)) =>
      have hwis_init := lemma11_wis_backward_star hp hstar (initGuarded_wellSorted h xs hxs_sorts)
        (initGuarded_vp h xs) (fun gt hgt => False.elim ((mem_nil_iff gt).mp hgt))
      have hinst := ground_app_as_instance h xs ts hnd hxs_sorts hws hgr
      have hsc := hwis_init (initGuarded Sig h xs) (List.Mem.head []) (overrideVars idSubst xs ts)
        hinst.1 hinst.2.1 (fun u hu wg hwg_ws hwg_gr hlt => by
          cases (mem_cons_iff u _ []).mp hu with
          | inl huq => rw [huq, hinst.2.2] at hlt; exact ih wg hlt hwg_ws hwg_gr
          | inr hnil => exact False.elim ((mem_nil_iff u).mp hnil))
      simp only [initGuarded] at hsc; rw [hinst.2.2] at hsc; exact hsc

/-- Corollary of Theorem 12 requiring explicit derivations only for defined symbols `h in D`. -/
theorem theorem12_of_defined_derivations {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : GlobalPrec Sig R prec)
    (hdef : forall h : Sig.Sym, IsDefined Sig R h ->
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStep Sig R prec) [initGuarded Sig h xs] []) :
    GlobalSC Sig R := by
  refine theorem12_global_sufficient_completeness hp (fun h => ?_)
  by_cases hc : IsCtor Sig R h
  . exact Exists.intro (freshVarsFor (Sig.argSorts h) 0)
      (And.intro (freshVarsFor_nodup _ 0) (And.intro (freshVarsFor_sorts _ 0) (ctor_derives_empty_gen hc _)))
  . exact hdef h (Classical.byContradiction hc)

/-! ## Section 3: Signature-Restricted Local Sufficient Completeness (Paper Section 4) -/

/-- Local sufficient completeness on `T(F')` (Definition 16). -/
def LocalSC (Sig : Signature) (R : TRS Sig) (F' : Sig.Sym -> Prop) : Prop :=
  forall tg, WellSorted Sig tg -> IsGround tg -> OnlySyms F' tg -> SC Sig R tg
/-- Extended symbol subset `F' U C` used throughout Section 4. -/
abbrev InF'OrCtor (Sig : Signature) (R : TRS Sig) (F' : Sig.Sym -> Prop) (f : Sig.Sym) : Prop :=
  F' f \/ IsCtor Sig R f

/-- Repaired Definition 17 precedence (`LocalPrec`): states all three pairwise inequalities
explicitly (`D\F' > F'\C`, `F'\C > C`, and `D\F' > C`), preventing vacuous failure when `F'\C`
is empty. -/
structure LocalPrec (Sig : Signature) (R : TRS Sig) (F' : Sig.Sym -> Prop)
    (prec : Sig.Sym -> Sig.Sym -> Prop) : Prop where
  -- Irreflexivity of `prec`.
  irrefl : forall f, Not (prec f f)
  -- Transitivity of `prec`.
  trans : forall f g h, prec f g -> prec g h -> prec f h
  -- Well-foundedness of descending chains under `prec`.
  wf : WellFounded (fun g f => prec f g)
  -- `f > f'` for all `f in D \ F'` and `f' in F' \ C`.
  defOutside_gt_defInside :
    forall f f', IsDefined Sig R f -> Not (F' f) -> F' f' -> IsDefined Sig R f' -> prec f f'
  -- `f' > g` for all `f' in F' \ C` and `g in C`.
  defInside_gt_ctor :
    forall f' g, F' f' -> IsDefined Sig R f' -> IsCtor Sig R g -> prec f' g
  -- Explicit third inequality: `f > g` for all `f in D \ F'` and `g in C`.
  defOutside_gt_ctor :
    forall f g, IsDefined Sig R f -> Not (F' f) -> IsCtor Sig R g -> prec f g

/-- Every repaired `LocalPrec` induces a valid `GlobalPrec` (`D > C`). -/
theorem LocalPrec.toGlobalPrec {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
    {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : LocalPrec Sig R F' prec) : GlobalPrec Sig R prec :=
  { irrefl := hp.irrefl, trans := hp.trans, wf := hp.wf
    def_gt_ctor := fun f g hdef hc => by
      by_cases hf : F' f
      . exact hp.defInside_gt_ctor f g hf hdef hc
      . exact hp.defOutside_gt_ctor f g hdef hf hc }

/-- Every symbol outside `F' U C` strictly dominates every symbol inside `F' U C`. -/
theorem LocalPrec.outside_gt_inside {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
    {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : LocalPrec Sig R F' prec)
    {f h : Sig.Sym} (hout : Not (InF'OrCtor Sig R F' f)) (hin : InF'OrCtor Sig R F' h) :
    prec f h := by
  have hnotF' : Not (F' f) := fun hf => hout (Or.inl hf)
  have hdef_f : IsDefined Sig R f := Classical.byContradiction (fun hc => hout (Or.inr hc))
  cases hin with
  | inl hhF' =>
    by_cases hhc : IsCtor Sig R h
    . exact hp.defOutside_gt_ctor f h hdef_f hnotF' hhc
    . exact hp.defOutside_gt_defInside f h hdef_f hnotF' hhF' (Classical.byContradiction hhc)
  | inr hhc => exact hp.defOutside_gt_ctor f h hdef_f hnotF' hhc

/-- Signature-restricted derivation step `Gamma ~~>_l Gamma'` (Definition 17). -/
abbrev DerivStepL (Sig : Signature) [DecidableEq Sig.SortTy] (R : TRS Sig)
    (prec : Sig.Sym -> Sig.Sym -> Prop) : ARS (GuardedSet Sig) :=
  DerivStepGen Sig R prec (IsCtor Sig R)

/-- **Lemma 18 (Kikuchi and Aoto 2021, Section 4, under repaired `LocalPrec`):**
If `s in T(F' U C, V)` and `s >_lpo t`, then `t in T(F' U C, V)`. -/
theorem lemma18_lpoGt_preserves_subsig {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
    {prec : Sig.Sym -> Sig.Sym -> Prop} (hp : LocalPrec Sig R F' prec)
    {s t : Term Sig.SortTy Sig.Sym} (hs : OnlySyms (InF'OrCtor Sig R F') s) (hlt : lpoGt prec s t) :
    OnlySyms (InF'OrCtor Sig R F') t := by
  induction hlt with
  | var_mem _ _ => exact OnlySyms.var _
  | @arg_eq f g ss ts hsi => exact (onlySyms_app_iff.mp hs).2 (.app g ts) hsi
  | @arg_gt f g ss ts si hsi _ ih => exact ih ((onlySyms_app_iff.mp hs).2 si hsi)
  | @prec_gt f g ss ts hfg _ ih =>
    have hf_in := (onlySyms_app_iff.mp hs).1
    have hg_in : InF'OrCtor Sig R F' g := Classical.byContradiction (fun hout =>
      hp.irrefl f (hp.trans f g f hfg (hp.outside_gt_inside hout hf_in)))
    exact OnlySyms.app g ts hg_in (fun tj htj => ih tj htj hs)
  | @lex_gt f ss ts _ _ _ _ _ _ _ _ _ _ _ ih_all =>
    exact OnlySyms.app f ts (onlySyms_app_iff.mp hs).1 (fun tj htj => ih_all tj htj hs)

/-- **Lemma 19 (Kikuchi and Aoto 2021, Section 4):** `Gamma ~~>_l Gamma'` preserves `VP`. -/
theorem lemma19_vp_preserved {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma Gamma' : GuardedSet Sig}
    (hvp : VP Sig Gamma) (hstep : DerivStepL Sig R prec Gamma Gamma') : VP Sig Gamma' :=
  derivStepGen_preserves_vp hvp hstep

/-- Signature-preservation predicate `SigP(Gamma)` (Definition 20): every guard term `u in H`
lies in `T(F' U C, V)`. -/
def SigP (Sig : Signature) (R : TRS Sig) (F' : Sig.Sym -> Prop) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma -> forall u, List.Mem u gt.guard -> OnlySyms (InF'OrCtor Sig R F') u

/-- Initial singleton `[initGuarded Sig h xs]` satisfies `SigP` whenever `h in F' U C`. -/
theorem initGuarded_sigP {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
    {h : Sig.Sym} (hh : InF'OrCtor Sig R F' h) (xs : List (Var Sig.SortTy)) :
    SigP Sig R F' [initGuarded Sig h xs] := by
  intro gt hgt u hu
  cases (mem_cons_iff gt _ []).mp hgt with
  | inl heq =>
    rw [heq] at hu
    cases (mem_cons_iff u _ []).mp hu with
    | inl huq =>
      rw [huq]
      exact OnlySyms.app h (xs.map Term.var) hh (fun a ha =>
        match (mem_map_iff Term.var a xs).mp ha with | .intro v hv => by rw [<- hv.2]; exact OnlySyms.var v)
    | inr hnil => exact False.elim ((mem_nil_iff u).mp hnil)
  | inr hnil => exact False.elim ((mem_nil_iff gt).mp hnil)

/-- **Lemma 21 (Kikuchi and Aoto 2021, Section 4):** `Gamma ~~>_l Gamma'` preserves `SigP`. -/
theorem lemma21_sigP_preserved {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {F' : Sig.Sym -> Prop} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {Gamma Gamma' : GuardedSet Sig} (hsig : SigP Sig R F' Gamma)
    (hstep : DerivStepL Sig R prec Gamma Gamma') : SigP Sig R F' Gamma' := by
  cases hstep with
  | decompose pre post f ts H _ =>
    have hgt := hsig { term := .app f ts, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem u hu
    match mem_append3_cases hmem with
    | .inl hp => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) u hu
    | .inr (.inl hm) => match (mem_map_iff _ gt ts).mp hm with | .intro _ hti => rw [<- hti.2] at hu; exact hgt u hu
    | .inr (.inr hpo) => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) u hu
  | expand pre post gt0 x branches _ _ hvalid =>
    have hgt0 := hsig gt0 ((mem_append_iff gt0 pre (gt0 :: post)).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem u hu
    match mem_append3_cases hmem with
    | .inl hp => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) u hu
    | .inr (.inl hm) =>
      match (mem_map_iff (expandGuardedBranch gt0 x) gt branches).mp hm with
      | .intro br hbr =>
        rw [<- hbr.2] at hu
        let sigma := singleSubst x (.app br.1 (br.2.map Term.var))
        match (mem_map_iff (subst sigma) u gt0.guard).mp hu with
        | .intro u0 hu0 =>
          rw [<- hu0.2]
          refine onlySyms_subst (hgt0 u0 hu0.1) (fun v _ => ?_)
          unfold sigma singleSubst
          by_cases hvx : v = x
          . subst hvx; simp only [ite_true]
            refine OnlySyms.app br.1 (br.2.map Term.var) (Or.inr (hvalid br.1 br.2 hbr.1).1) (fun a ha =>
              match (mem_map_iff Term.var a br.2).mp ha with | .intro w hw => by rw [<- hw.2]; exact OnlySyms.var w)
          . simp only [hvx, ite_false]; exact OnlySyms.var v
    | .inr (.inr hpo) => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) u hu
  | simplify pre post t s H _ =>
    have hgt := hsig { term := t, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem u hu
    match (mem_append_iff gt pre _).mp hmem with
    | .inl hp => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) u hu
    | .inr hr => match (mem_cons_iff gt _ post).mp hr with
      | .inl heq => rw [heq] at hu; exact hgt u hu
      | .inr hpo => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) u hu
  | delete pre post t H _ _ _ =>
    intro gt hmem u hu
    match (mem_append_iff gt pre post).mp hmem with
    | .inl hp => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inl hp)) u hu
    | .inr hpo => exact hsig gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo))) u hu

/-- Signature-restricted well-founded induction schema `WIS_l(Gamma)` (Definition 22, equation
WIS 3): quantifies over ground substitutions `sigma_g : V -> T(F' U C)`. -/
def WISL (Sig : Signature) (R : TRS Sig) (F' : Sig.Sym -> Prop)
    (prec : Sig.Sym -> Sig.Sym -> Prop) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    forall sigma_g : Subst Sig.SortTy Sig.Sym,
      WellSortedSubst Sig sigma_g ->
      GroundOn (guardedVars gt) sigma_g ->
      SubstOnlySyms (InF'OrCtor Sig R F') (guardedVars gt) sigma_g ->
      (forall u, List.Mem u gt.guard ->
        forall wg, WellSorted Sig wg -> IsGround wg -> lpoGt prec (subst sigma_g u) wg -> SC Sig R wg) ->
      SC Sig R (subst sigma_g gt.term)

/-- Equivalence between `WISL` and `WISGen` with symbol guard `F' U C`. -/
theorem wisL_iff_wisGen {Sig : Signature} {R : TRS Sig} {F' : Sig.Sym -> Prop}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma : GuardedSet Sig} :
    WISL Sig R F' prec Gamma <-> WISGen Sig R prec (InF'OrCtor Sig R F') (fun _ => True) Gamma := by
  constructor
  . intro h gt hgt s hw hg hs hb; exact h gt hgt s hw hg hs (fun u hu w hww hwg hl => hb u hu w hww hwg trivial hl)
  . intro h gt hgt s hw hg hs hb; exact h gt hgt s hw hg hs (fun u hu w hww hwg _ hl => hb u hu w hww hwg hl)

/-- **Lemma 23 (Kikuchi and Aoto 2021, Section 4):**
Under repaired `LocalPrec`, if `Gamma ~~>_l Gamma'`, `WellSortedGamma Gamma`, `VP(Gamma)`, and
`SigP(Gamma)`, then `WIS_l(Gamma')` implies `WIS_l(Gamma)`. -/
theorem lemma23_wisL_backward {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {F' : Sig.Sym -> Prop} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : LocalPrec Sig R F' prec) {Gamma Gamma' : GuardedSet Sig}
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma) (_hsig : SigP Sig R F' Gamma)
    (hstep : DerivStepL Sig R prec Gamma Gamma') (hwis' : WISL Sig R F' prec Gamma') :
    WISL Sig R F' prec Gamma :=
  wisL_iff_wisGen.mpr (wisGen_backward hp.toGlobalPrec (fun _ hc => hc) (fun _ hc => Or.inr hc) hws hvp hstep
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (wisL_iff_wisGen.mp hwis'))

/-- Multi-step backward preservation of `WISL` along `RedStar (DerivStepL Sig R prec)`. -/
theorem lemma23_wisL_backward_star {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {F' : Sig.Sym -> Prop} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : LocalPrec Sig R F' prec) {Gamma Gamma' : GuardedSet Sig}
    (hstar : RedStar (DerivStepL Sig R prec) Gamma Gamma')
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma) (hsig : SigP Sig R F' Gamma)
    (hwis' : WISL Sig R F' prec Gamma') : WISL Sig R F' prec Gamma :=
  RedStar.induction_head
    (P := fun G G' => WellSortedGamma Sig G -> VP Sig G -> SigP Sig R F' G ->
      WISL Sig R F' prec G' -> WISL Sig R F' prec G)
    (fun _ _ _ _ hw => hw)
    (fun hstep _ ih hwsG hvpG hsigG hwisG' =>
      lemma23_wisL_backward hp hwsG hvpG hsigG hstep
        (ih (derivStepGen_preserves_wellSorted hwsG hstep) (lemma19_vp_preserved hvpG hstep)
          (lemma21_sigP_preserved hsigG hstep) hwisG'))
    hstar hws hvp hsig hwis'

/-- **Theorem 24 (Kikuchi and Aoto 2021, Section 4, under repaired `LocalPrec`):**
If `{h(xs) | {h(xs)}} ~~>_l* {}` for every `h in F'`, then `R` is locally sufficiently complete
on `T(F' U C)` and hence on `T(F')`. -/
theorem theorem24_local_sufficient_completeness_sig {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {F' : Sig.Sym -> Prop} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : LocalPrec Sig R F' prec)
    (hderiv : forall h : Sig.Sym, F' h ->
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepL Sig R prec) [initGuarded Sig h xs] []) :
    LocalSC Sig R (InF'OrCtor Sig R F') /\ LocalSC Sig R F' := by
  have hderiv_ext : forall h : Sig.Sym, InF'OrCtor Sig R F' h ->
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepL Sig R prec) [initGuarded Sig h xs] [] := fun h hh =>
    match hh with
    | .inl hf' => hderiv h hf'
    | .inr hc => Exists.intro (freshVarsFor (Sig.argSorts h) 0)
        (And.intro (freshVarsFor_nodup _ 0) (And.intro (freshVarsFor_sorts _ 0) (ctor_derives_empty_gen hc _)))
  have hsc_ext : LocalSC Sig R (InF'OrCtor Sig R F') := by
    intro tg
    refine WellFounded.induction
      (C := fun t => WellSorted Sig t -> IsGround t -> OnlySyms (InF'OrCtor Sig R F') t -> SC Sig R t)
      (lpoGt_wf prec hp.wf) tg ?_
    intro t ih hws hgr hsym
    cases t with
    | var v => exact False.elim (not_isGround_var v hgr)
    | app h ts =>
      have hh_in := (onlySyms_app_iff.mp hsym).1
      have hts_sym := (onlySyms_app_iff.mp hsym).2
      match hderiv_ext h hh_in with
      | .intro xs (.intro hnd (.intro hxs_sorts hstar)) =>
        have hwis_init := lemma23_wisL_backward_star hp hstar
          (initGuarded_wellSorted h xs hxs_sorts) (initGuarded_vp h xs) (initGuarded_sigP hh_in xs)
          (fun gt hgt => False.elim ((mem_nil_iff gt).mp hgt))
        have hinst := ground_app_as_instance h xs ts hnd hxs_sorts hws hgr
        have hlen : xs.length = ts.length := by
          have h1 := congrArg List.length ((wellSorted_app_iff.mp hws).1.trans hxs_sorts.symm)
          simp only [List.length_map] at h1; exact h1.symm
        have hsym_th : SubstOnlySyms (InF'OrCtor Sig R F') (guardedVars (initGuarded Sig h xs))
            (overrideVars idSubst xs ts) := fun v hv =>
          overrideVars_prop hlen hts_sym (fun hnot => False.elim (hnot (by
            cases (mem_append_iff v _ _).mp hv with
            | inl ht => simp only [initGuarded, termVars, termListVars_map_var] at ht; exact ht
            | inr hh' =>
              simp only [initGuarded, guardVars, termListVars, List.append_nil, termVars, termListVars_map_var] at hh'
              exact hh')))
        have hsc := hwis_init (initGuarded Sig h xs) (List.Mem.head []) (overrideVars idSubst xs ts)
          hinst.1 hinst.2.1 hsym_th (fun u hu wg hwg_ws hwg_gr hlt => by
            cases (mem_cons_iff u _ []).mp hu with
            | inl huq =>
              rw [huq, hinst.2.2] at hlt
              exact ih wg hlt hwg_ws hwg_gr (lemma18_lpoGt_preserves_subsig hp hsym hlt)
            | inr hnil => exact False.elim ((mem_nil_iff u).mp hnil))
        simp only [initGuarded] at hsc; rw [hinst.2.2] at hsc; exact hsc
  exact And.intro hsc_ext (fun tg hws hgr hf' => hsc_ext tg hws hgr (onlySyms_mono (fun _ hf => Or.inl hf) hf'))

/-! ## Section 4: Kernel-Checked Soundness Counterexamples (Repairs E1 and E2) -/

/-- Two-symbol carrier `{c0, da}` for the empty `F' \ C` precedence counterexample. -/
inductive E1Sym : Type where
  | c0 : E1Sym
  | da : E1Sym
  deriving DecidableEq

/-- Signature with single sort `Unit` and two constants `c0`, `da`. -/
def e1Sig : Signature :=
  { SortTy := Unit, Sym := E1Sym, argSorts := fun _ => [], resSort := fun _ => () }
/-- Rewrite rule `da -> c0` yielding `D = {da}` and `C = {c0}`. -/
def e1Rule : Rule e1Sig :=
  { lhs := .app E1Sym.da [], rhs := .app E1Sym.c0 [], lhs_nonvar := fun h => h
    lhs_ws := WellSorted.app (Sig := e1Sig) E1Sym.da [] rfl (fun _ h => False.elim ((mem_nil_iff _).mp h))
    rhs_ws := WellSorted.app (Sig := e1Sig) E1Sym.c0 [] rfl (fun _ h => False.elim ((mem_nil_iff _).mp h))
    sort_eq := rfl, vars_subset := fun _ h => False.elim ((mem_nil_iff _).mp h) }
/-- Single-rule TRS `[da -> c0]`. -/
def e1TRS : TRS e1Sig := [e1Rule]
/-- Inverted precedence `c0 > da` exploiting empty `F' \ C` under literal ternary Definition 17. -/
def e1Prec : E1Sym -> E1Sym -> Prop | .c0, .da => True | _, _ => False

/-- **Counterexample for Precedence Repair E1 (Empty `F' \ C` refutes Lemma 18):**
When `F' = {c0} <= C`, `F' \ C` is empty so the literal ternary condition of Definition 17 holds
vacuously for `c0 > da`, yielding `c0 >_lpo da` with `c0 in T(F' U C)` and `da not in T(F' U C)`
(refuting Lemma 18). The repaired `LocalPrec` rejects `e1Prec` via `defOutside_gt_ctor`. -/
theorem counterexample_KA21_E1_empty_diff_refutes_lemma18 :
    let F' : E1Sym -> Prop := fun f => f = .c0
    (forall f, Not (e1Prec f f)) /\
    (forall f g h, e1Prec f g -> e1Prec g h -> e1Prec f h) /\
    WellFounded (fun g f => e1Prec f g) /\
    (forall f f' g, IsDefined e1Sig e1TRS f -> Not (F' f) ->
      F' f' -> IsDefined e1Sig e1TRS f' -> IsCtor e1Sig e1TRS g ->
      e1Prec f f' /\ e1Prec f' g) /\
    OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .c0 [] : Term Unit E1Sym) /\
    lpoGt e1Prec (.app .c0 [] : Term Unit E1Sym) (.app .da []) /\
    Not (OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .da [] : Term Unit E1Sym)) /\
    Not (LocalPrec e1Sig e1TRS F' e1Prec) := by
  intro F'
  have hdef_da : IsDefined e1Sig e1TRS .da := Exists.intro e1Rule (And.intro (List.Mem.head []) rfl)
  have hc_c0 : IsCtor e1Sig e1TRS .c0 := fun h => match h with
    | .intro rl hrl => match (mem_cons_iff rl e1Rule []).mp hrl.1 with
      | .inl heq => by rw [heq] at hrl; cases hrl.2
      | .inr hnil => (mem_nil_iff rl).mp hnil
  have hirr : forall f, Not (e1Prec f f) := fun f => by cases f <;> exact fun h => h
  have htr : forall f g h, e1Prec f g -> e1Prec g h -> e1Prec f h := fun f g h h1 h2 => by
    cases f <;> cases g <;> cases h <;> first | exact h1 | exact h2
  have hwf := wf_of_finite_strictOrder [.c0, .da]
    (fun x => by cases x; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)) e1Prec hirr htr
  have hvac : forall f f' g, IsDefined e1Sig e1TRS f -> Not (F' f) ->
      F' f' -> IsDefined e1Sig e1TRS f' -> IsCtor e1Sig e1TRS g ->
      e1Prec f f' /\ e1Prec f' g := fun _ f' _ _ _ hf' hdef' _ => by
    rw [hf'] at hdef'; exact False.elim (hc_c0 hdef')
  have hsym_c0 : OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .c0 [] : Term Unit E1Sym) :=
    OnlySyms.app (P := InF'OrCtor e1Sig e1TRS F') E1Sym.c0 [] (Or.inl rfl)
      (fun _ h => False.elim ((mem_nil_iff _).mp h))
  have hlpo : lpoGt e1Prec (.app .c0 [] : Term Unit E1Sym) (.app .da []) :=
    lpoGt.prec_gt trivial (fun _ h => False.elim ((mem_nil_iff _).mp h))
  have hnot_sym_da : Not (OnlySyms (InF'OrCtor e1Sig e1TRS F') (.app .da [] : Term Unit E1Sym)) := fun h =>
    match (onlySyms_app_iff.mp h).1 with | .inl hda => nomatch hda | .inr hda => hda hdef_da
  have hnot_lp : Not (LocalPrec e1Sig e1TRS F' e1Prec) := fun hlp =>
    hlp.defOutside_gt_ctor .da .c0 hdef_da (fun h => nomatch h) hc_c0
  exact And.intro hirr (And.intro htr (And.intro hwf (And.intro hvac
    (And.intro hsym_c0 (And.intro hlpo (And.intro hnot_sym_da hnot_lp))))))

/-- Five-symbol carrier `{z0, s, f, h, k}` for the binder-collision counterexample. -/
inductive E2Sym : Type where
  | z0 : E2Sym | s : E2Sym | f : E2Sym | h : E2Sym | k : E2Sym
  deriving DecidableEq

/-- Signature for the binder-collision counterexample: constant `z0` and unary `s, f, h, k`. -/
def e2Sig : Signature :=
  { SortTy := Unit, Sym := E2Sym
    argSorts := fun sym => match sym with | .z0 => [] | _ => [()]
    resSort := fun _ => () }
/-- Decidable sort equality instance for `e2Sig`. -/
instance : DecidableEq e2Sig.SortTy := inferInstanceAs (DecidableEq Unit)
/-- Variable helper for single-sort `Unit` signatures. -/
abbrev uvar (n : Nat) : Var Unit := Var.mk n ()
/-- Zero constant term `z0` in `e2Sig`. -/
abbrev e2Zero : Term Unit E2Sym := .app .z0 []
/-- Unary application helper in `e2Sig`. -/
abbrev e2App1 (sym : E2Sym) (t : Term Unit E2Sym) : Term Unit E2Sym := .app sym [t]
/-- Well-sortedness helper for `e2Zero`. -/
theorem e2Zero_ws : WellSorted e2Sig e2Zero :=
  WellSorted.app (Sig := e2Sig) E2Sym.z0 [] rfl (fun _ hm => False.elim ((mem_nil_iff _).mp hm))
/-- Well-sortedness helper for unary applications `e2App1 sym t`. -/
theorem e2App1_ws {sym : E2Sym} (hne : Not (sym = E2Sym.z0)) {t : Term Unit E2Sym} (ht : WellSorted e2Sig t) :
    WellSorted e2Sig (e2App1 sym t) := by
  have hs : [termSort e2Sig t] = e2Sig.argSorts sym := by cases sym with | z0 => exact False.elim (hne rfl) | _ => rfl
  exact WellSorted.app (Sig := e2Sig) sym [t] hs (fun u hu => match (mem_cons_iff u t []).mp hu with
    | .inl heq => by rw [heq]; exact ht | .inr hn => False.elim ((mem_nil_iff u).mp hn))
/-- Rule 0 of `e2TRS`: `f(z0) -> z0`. -/
def e2Rule0 : Rule e2Sig :=
  { lhs := e2App1 .f e2Zero, rhs := e2Zero, lhs_nonvar := fun h => h
    lhs_ws := e2App1_ws (fun h => by cases h) e2Zero_ws, rhs_ws := e2Zero_ws
    sort_eq := rfl, vars_subset := fun _ h => False.elim ((mem_nil_iff _).mp h) }
/-- Rule 1 of `e2TRS`: `f(s(z0)) -> z0`. -/
def e2Rule1 : Rule e2Sig :=
  { lhs := e2App1 .f (e2App1 .s e2Zero), rhs := e2Zero, lhs_nonvar := fun h => h
    lhs_ws := e2App1_ws (fun h => by cases h) (e2App1_ws (fun h => by cases h) e2Zero_ws)
    rhs_ws := e2Zero_ws, sort_eq := rfl, vars_subset := fun _ h => False.elim ((mem_nil_iff _).mp h) }
/-- Rule 2 of `e2TRS`: `h(z) -> z0`. -/
def e2Rule2 : Rule e2Sig :=
  { lhs := e2App1 .h (.var (uvar 0)), rhs := e2Zero, lhs_nonvar := fun h => h
    lhs_ws := wellSorted_app_vars (Sig := e2Sig) E2Sym.h [uvar 0] rfl, rhs_ws := e2Zero_ws
    sort_eq := rfl, vars_subset := fun _ h => False.elim ((mem_nil_iff _).mp h) }
/-- Rule 3 of `e2TRS`: `k(z) -> k(z)`. -/
def e2Rule3 : Rule e2Sig :=
  { lhs := e2App1 .k (.var (uvar 0)), rhs := e2App1 .k (.var (uvar 0)), lhs_nonvar := fun h => h
    lhs_ws := wellSorted_app_vars (Sig := e2Sig) E2Sym.k [uvar 0] rfl
    rhs_ws := wellSorted_app_vars (Sig := e2Sig) E2Sym.k [uvar 0] rfl
    sort_eq := rfl, vars_subset := fun _ h => h }
/-- TRS for the binder-collision counterexample: `f(0)->0, f(s(0))->0, h(z)->0, k(z)->k(z)`. -/
def e2TRS : TRS e2Sig := [e2Rule0, e2Rule1, e2Rule2, e2Rule3]
/-- Rank function giving precedence `f, h, k > s > z0`. -/
def e2Rank : E2Sym -> Nat | .z0 => 0 | .s => 1 | .f => 2 | .h => 2 | .k => 2
/-- Precedence `e2Prec a b := e2Rank b < e2Rank a`, satisfying full `GlobalPrec` (`D > C`). -/
def e2Prec (a b : E2Sym) : Prop := e2Rank b < e2Rank a
/-- `z0` is a constructor of `e2TRS`. -/
theorem e2_isCtor_z0 : IsCtor e2Sig e2TRS .z0 := fun h => match h with
  | .intro rl hrl => by
    simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
    rcases hrl.1 with rfl | rfl | rfl | rfl <;>
      (have h2 := hrl.2; simp only [e2Rule0, e2Rule1, e2Rule2, e2Rule3, termRoot] at h2; cases h2)
/-- `s` is a constructor of `e2TRS`. -/
theorem e2_isCtor_s : IsCtor e2Sig e2TRS .s := fun h => match h with
  | .intro rl hrl => by
    simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
    rcases hrl.1 with rfl | rfl | rfl | rfl <;>
      (have h2 := hrl.2; simp only [e2Rule0, e2Rule1, e2Rule2, e2Rule3, termRoot] at h2; cases h2)
/-- `f` is defined in `e2TRS`. -/
theorem e2_isDef_f : IsDefined e2Sig e2TRS .f := Exists.intro e2Rule0 (And.intro (List.Mem.head _) rfl)
/-- `h` is defined in `e2TRS`. -/
theorem e2_isDef_h : IsDefined e2Sig e2TRS .h :=
  Exists.intro e2Rule2 (And.intro (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl)
/-- `k` is defined in `e2TRS`. -/
theorem e2_isDef_k : IsDefined e2Sig e2TRS .k :=
  Exists.intro e2Rule3 (And.intro (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl)

/-- Case-split lemma for `Step` avoiding dependent-motive issues on concrete terms. -/
theorem step_cases {Sig : Signature} {R : TRS Sig} {s t : Term Sig.SortTy Sig.Sym}
    (h : Step Sig R s t) :
    (Exists fun rl => Exists fun sigma => List.Mem rl R /\ WellSortedSubst Sig sigma /\
      s = subst sigma rl.lhs /\ t = subst sigma rl.rhs) \/
    (Exists fun f => Exists fun pre => Exists fun post => Exists fun a => Exists fun b =>
      s = .app f (pre ++ a :: post) /\ t = .app f (pre ++ b :: post) /\ Step Sig R a b) := by
  cases h with
  | root hrl sigma hws =>
    exact Or.inl (Exists.intro _ (Exists.intro sigma (And.intro hrl (And.intro hws (And.intro rfl rfl)))))
  | arg f pre post hsub =>
    exact Or.inr (Exists.intro f (Exists.intro pre (Exists.intro post (Exists.intro _ (Exists.intro _
      (And.intro rfl (And.intro rfl hsub)))))))

/-- `e2Prec` is a valid `GlobalPrec` (`D > C`) for `e2TRS`. -/
theorem e2Prec_globalPrec : GlobalPrec e2Sig e2TRS e2Prec := by
  refine { irrefl := fun a => Nat.lt_irrefl (e2Rank a)
           trans := fun _ _ _ h1 h2 => Nat.lt_trans h2 h1
           wf := InvImage.wf e2Rank Nat.lt_wfRel.wf, def_gt_ctor := ?_ }
  intro a b hdef hc
  have ha : a = .f \/ a = .h \/ a = .k := match hdef with
    | .intro rl hrl => by
      simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl.1 with rfl | rfl | rfl | rfl
      . exact Or.inl (Option.some.inj hrl.2).symm
      . exact Or.inl (Option.some.inj hrl.2).symm
      . exact Or.inr (Or.inl (Option.some.inj hrl.2).symm)
      . exact Or.inr (Or.inr (Option.some.inj hrl.2).symm)
  have hb : b = .z0 \/ b = .s := by
    cases b with
    | z0 => exact Or.inl rfl | s => exact Or.inr rfl
    | f => exact False.elim (hc e2_isDef_f)
    | h => exact False.elim (hc e2_isDef_h)
    | k => exact False.elim (hc e2_isDef_k)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e2Prec, e2Rank]

/-- Helper extracting the sole argument step from a congruence step on a singleton list. -/
theorem e2_singleton_split {a : Type} {x y : a} {pre post : List a} (h : [x] = pre ++ y :: post) :
    pre = [] /\ post = [] /\ x = y := by
  cases pre with
  | nil =>
    cases post with
    | nil => simp only [List.nil_append] at h; exact And.intro rfl (And.intro rfl (List.cons.inj h).1)
    | cons _ _ => simp only [List.nil_append] at h; cases h
  | cons _ p1 => cases p1 <;> (simp only [List.cons_append] at h; cases h)

/-- `e2Zero` is a normal form of `e2TRS`. -/
theorem e2Zero_nf : IsNormalForm (Step e2Sig e2TRS) e2Zero := fun u hu =>
  match step_cases hu with
  | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
    simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
    rcases hrl with rfl | rfl | rfl | rfl <;> cases hs
  | .inr (.intro _ (.intro p1 (.intro _ (.intro _ (.intro _ (.intro hs _)))))) => by cases p1 <;> cases hs
/-- In `e2TRS`, `k(z0)` reduces only to itself and is therefore not sufficiently complete. -/
theorem e2_k0_not_sc : Not (SC e2Sig e2TRS (e2App1 .k e2Zero)) := by
  have hstep_eq : forall u, Step e2Sig e2TRS (e2App1 .k e2Zero) u -> u = e2App1 .k e2Zero := fun u hu =>
    match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs ht))))) => by
      simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl
      . cases hs
      . cases hs
      . cases hs
      . exact ht.trans hs.symm
    | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) => by
      have hsp := e2_singleton_split (Term.app.inj hs).2
      rw [<- hsp.2.2] at hsub; exact False.elim (e2Zero_nf b hsub)
  have hstar_eq : forall u, RedStar (Step e2Sig e2TRS) (e2App1 .k e2Zero) u -> u = e2App1 .k e2Zero := by
    intro u hu; induction hu with | refl => rfl | tail _ hst ih => rw [ih] at hst; exact hstep_eq _ hst
  intro hsc
  match hsc with
  | .intro sg hsg => rw [hstar_eq sg hsg.2.2] at hsg; exact (onlySyms_app_iff.mp hsg.2.1).1 e2_isDef_k
/-- In `e2TRS`, `f(s(s(z0)))` is a normal form and therefore not sufficiently complete. -/
theorem e2_fss0_not_sc : Not (SC e2Sig e2TRS (e2App1 .f (e2App1 .s (e2App1 .s e2Zero)))) := by
  have hnf_s : forall t, IsNormalForm (Step e2Sig e2TRS) t -> IsNormalForm (Step e2Sig e2TRS) (e2App1 .s t) :=
    fun t hnft u hu => match step_cases hu with
      | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
        simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
        rcases hrl with rfl | rfl | rfl | rfl <;> cases hs
      | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) => by
        have hsp := e2_singleton_split (Term.app.inj hs).2
        rw [<- hsp.2.2] at hsub; exact hnft b hsub
  have hnf_fss0 : IsNormalForm (Step e2Sig e2TRS) (e2App1 .f (e2App1 .s (e2App1 .s e2Zero))) := fun u hu =>
    match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
      simp only [e2TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl <;> (simp only [e2Rule0, e2Rule1, e2Rule2, e2Rule3] at hs; cases hs)
    | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) => by
      have hsp := e2_singleton_split (Term.app.inj hs).2
      rw [<- hsp.2.2] at hsub; exact hnf_s _ (hnf_s _ e2Zero_nf) b hsub
  intro hsc
  match hsc with
  | .intro sg hsg =>
    rw [<- IsNormalForm.redStar_eq hnf_fss0 hsg.2.2] at hsg
    exact (onlySyms_app_iff.mp hsg.2.1).1 e2_isDef_f

/-- No term is `e2Prec`-LPO smaller than `e2Zero`. -/
theorem not_lpoGt_e2Zero (t : Term Unit E2Sym) : Not (lpoGt e2Prec e2Zero t) := by
  intro h; cases h with
  | var_mem hm _ => exact (mem_nil_iff _).mp hm
  | arg_eq hm => exact (mem_nil_iff _).mp hm
  | arg_gt hm _ => exact (mem_nil_iff _).mp hm
  | prec_gt h0 _ => simp [e2Prec, e2Rank] at h0
  | @lex_gt _ _ _ pre _ _ _ _ hs _ _ _ _ => cases pre <;> cases hs

/-- **Counterexample for Binder-Disjointness Repair E2 (Guard-variable collision refutes Lemma 11):**
On `e2TRS` with valid `GlobalPrec` `e2Prec` (`f, h, k > s > z0`), `Gamma = [f(x) | [h(x), k(y)]]`
satisfies `WellSortedGamma` and `VP`, and expanding `x` via `x |-> s(y)` (disjoint from `V(f(x))`
alone, violating `ExpandBranchValid`'s `V(H)` disjointness) yields `Gamma'` with `WIS(Gamma')` TRUE
for all ground substitutions while `WIS(Gamma)` is FALSE. -/
theorem counterexample_KA21_E2_guard_var_collision_refutes_lemma11 :
    let x := uvar 0
    let y := uvar 1
    let gt0 : GuardedTerm e2Sig := { term := e2App1 .f (.var x), guard := [e2App1 .h (.var x), e2App1 .k (.var y)] }
    let Gamma : GuardedSet e2Sig := [gt0]
    let Gamma' : GuardedSet e2Sig :=
      [ applySubstGuarded (singleSubst x e2Zero) gt0,
        applySubstGuarded (singleSubst x (e2App1 .s (.var y))) gt0 ]
    GlobalPrec e2Sig e2TRS e2Prec /\
    WellSortedGamma e2Sig Gamma /\
    VP e2Sig Gamma /\
    Not (List.Mem y (termVars gt0.term)) /\
    Not (ExpandBranchValid e2Sig (IsCtor e2Sig e2TRS) gt0 x .s [y]) /\
    WIS e2Sig e2TRS e2Prec Gamma' /\
    Not (WIS e2Sig e2TRS e2Prec Gamma) := by
  intro x y gt0 Gamma Gamma'
  have hct_z0 : IsCtorTerm (IsCtor e2Sig e2TRS) e2Zero :=
    OnlySyms.app E2Sym.z0 [] e2_isCtor_z0 (fun _ hm => False.elim ((mem_nil_iff _).mp hm))
  have hws_G : WellSortedGamma e2Sig Gamma := by
    intro gt hgt; simp only [Gamma, mem_cons_iff, mem_nil_iff, or_false] at hgt; rw [hgt]
    refine And.intro (wellSorted_app_vars (Sig := e2Sig) E2Sym.f [x] rfl) (fun u hu => ?_)
    rcases (mem_cons_iff u _ _).mp hu with rfl | h2
    . exact wellSorted_app_vars (Sig := e2Sig) E2Sym.h [x] rfl
    . rcases (mem_cons_iff u _ _).mp h2 with rfl | hn
      . exact wellSorted_app_vars (Sig := e2Sig) E2Sym.k [y] rfl
      . exact False.elim ((mem_nil_iff u).mp hn)
  have hvp_G : VP e2Sig Gamma := by
    intro gt hgt v hv; simp only [Gamma, mem_cons_iff, mem_nil_iff, or_false] at hgt; rw [hgt] at hv; rw [hgt]
    exact Exists.intro (e2App1 .h (.var x)) (And.intro (List.Mem.head _) (And.intro (fun h => h) hv))
  have hnot_y_t : Not (List.Mem y (termVars gt0.term)) := fun hmem => by
    simp only [gt0, termVars, termListVars, List.append_nil, mem_cons_iff, mem_nil_iff, or_false] at hmem
    have h01 : (1 : Nat) = 0 := congrArg Var.id hmem; omega
  have hnot_br : Not (ExpandBranchValid e2Sig (IsCtor e2Sig e2TRS) gt0 x .s [y]) := fun hbr =>
    hbr.2.2.2.2 y (List.Mem.head []) ((mem_append_iff y _ _).mpr (Or.inr (by
      simp only [gt0, guardVars, termListVars, termVars, List.append_nil]
      exact List.Mem.tail x (List.Mem.head []))))
  have hwis_G' : WIS e2Sig e2TRS e2Prec Gamma' := by
    intro gt hgt sigma_g hws_s hgr_s hbeta
    simp only [Gamma', mem_cons_iff, mem_nil_iff, or_false] at hgt
    rcases hgt with h1 | h2
    . rw [h1]; change SC e2Sig e2TRS (e2App1 .f e2Zero)
      exact sc_of_redStar
        (RedStar.single (Step.root (rl := e2Rule0) (List.Mem.head _) idSubst (wellSortedSubst_id e2Sig)))
        (sc_of_ctorTerm rfl hct_z0)
    . rw [h2] at hgr_s hbeta; rw [h2]
      change SC e2Sig e2TRS (e2App1 .f (e2App1 .s (sigma_g y)))
      have hy_in : List.Mem y (guardedVars (applySubstGuarded (singleSubst x (e2App1 .s (.var y))) gt0)) :=
        (mem_append_iff y _ _).mpr (Or.inl (List.Mem.head []))
      have hy_gr := hgr_s y hy_in; have hy_ws := (hws_s y).2
      cases hyq : sigma_g y with
      | var v => exact False.elim (not_isGround_var v (by rw [<- hyq]; exact hy_gr))
      | app sym args =>
        by_cases hsz : sym = .z0
        . subst hsz
          have hnil : args = [] := by
            rw [hyq] at hy_ws; cases args with | nil => rfl | cons _ _ => cases (wellSorted_app_iff.mp hy_ws).1
          subst hnil
          exact sc_of_redStar
            (RedStar.single (Step.root (rl := e2Rule1) (List.Mem.tail _ (List.Mem.head _)) idSubst
              (wellSortedSubst_id e2Sig))) (sc_of_ctorTerm rfl hct_z0)
        . have hgt_z0 : lpoGt e2Prec (.app sym args) e2Zero := lpoGt.prec_gt
            (by cases sym with | z0 => exact False.elim (hsz rfl) | _ => simp [e2Prec, e2Rank])
            (fun _ hm => False.elim ((mem_nil_iff _).mp hm))
          have hgt_k0 : lpoGt e2Prec (e2App1 .k (.app sym args)) (e2App1 .k e2Zero) :=
            lpoGt.lex_gt (pre := []) (post1 := []) (post2 := []) rfl rfl rfl hgt_z0 (fun tj htj => by
              simp only [mem_cons_iff, mem_nil_iff, or_false] at htj; rw [htj]
              exact lpoGt.arg_gt (List.Mem.head []) hgt_z0)
          exact False.elim (e2_k0_not_sc (hbeta (e2App1 .k (.var y)) (List.Mem.tail _ (List.Mem.head []))
            (e2App1 .k e2Zero) (e2App1_ws (fun h => by cases h) e2Zero_ws) rfl
            (by simp only [subst, substList, hyq]; exact hgt_k0)))
  have hnot_wis_G : Not (WIS e2Sig e2TRS e2Prec Gamma) := by
    intro hwis
    have hctor_down : forall s t : Term Unit E2Sym, IsCtorTerm (IsCtor e2Sig e2TRS) s -> lpoGt e2Prec s t ->
        IsCtorTerm (IsCtor e2Sig e2TRS) t := by
      intro s t hs hlt; induction hlt with
      | var_mem _ _ => exact OnlySyms.var _
      | arg_eq hsi => exact (onlySyms_app_iff.mp hs).2 _ hsi
      | arg_gt hsi _ ih => exact ih ((onlySyms_app_iff.mp hs).2 _ hsi)
      | @prec_gt a b _ _ hab _ ih =>
        have ha := (onlySyms_app_iff.mp hs).1
        have hb : IsCtor e2Sig e2TRS b := by
          cases a with
          | z0 => simp [e2Prec, e2Rank] at hab
          | s => cases b with | z0 => exact e2_isCtor_z0 | _ => simp [e2Prec, e2Rank] at hab
          | f => exact False.elim (ha e2_isDef_f)
          | h => exact False.elim (ha e2_isDef_h)
          | k => exact False.elim (ha e2_isDef_k)
        exact OnlySyms.app b _ hb (fun tj htj => ih tj htj hs)
      | lex_gt _ _ _ _ _ _ ih => exact OnlySyms.app _ _ (onlySyms_app_iff.mp hs).1 (fun tj htj => ih tj htj hs)
    have hsc_below_top : forall (top : E2Sym) (c : Term Unit E2Sym),
        (forall g, e2Prec top g -> IsCtor e2Sig e2TRS g) -> IsCtorTerm (IsCtor e2Sig e2TRS) c ->
        (forall ts b, WellSorted e2Sig (.app top ts) -> lpoGt e2Prec c b -> SC e2Sig e2TRS (.app top ts)) ->
        forall wg, WellSorted e2Sig wg -> IsGround wg -> lpoGt e2Prec (e2App1 top c) wg ->
          SC e2Sig e2TRS wg := fun top c htop_c hc hself wg hws hgr hlt =>
      term_ind (P := fun t => WellSorted e2Sig t -> IsGround t -> lpoGt e2Prec (e2App1 top c) t -> SC e2Sig e2TRS t)
        (fun v _ hv _ => False.elim (not_isGround_var v hv))
        (fun g ts ih hws_t hgr_t hlt_t => by
          cases hlt_t with
          | arg_eq hsi =>
            simp only [mem_cons_iff, mem_nil_iff, or_false] at hsi
            exact sc_of_ctorTerm hgr_t (Eq.subst (motive := fun z => IsCtorTerm (IsCtor e2Sig e2TRS) z) hsi.symm hc)
          | arg_gt hsi hlt' =>
            simp only [mem_cons_iff, mem_nil_iff, or_false] at hsi; rw [hsi] at hlt'
            exact sc_of_ctorTerm hgr_t (hctor_down c _ hc hlt')
          | prec_gt htg hall =>
            exact sc_app_ctor (htop_c g htg) (fun tj htj => ih tj htj ((wellSorted_app_iff.mp hws_t).2 tj htj)
              ((isGround_app_iff g ts).mp hgr_t tj htj) (hall tj htj))
          | @lex_gt _ _ _ _ _ _ _ b hs _ _ hlt' _ =>
            have hsp := e2_singleton_split hs; rw [<- hsp.2.2] at hlt'; exact hself ts b hws_t hlt') wg hws hgr hlt
    have hct_ss0 : IsCtorTerm (IsCtor e2Sig e2TRS) (e2App1 .s (e2App1 .s e2Zero)) :=
      OnlySyms.app E2Sym.s _ e2_isCtor_s (fun a ha => by
        simp only [mem_cons_iff, mem_nil_iff, or_false] at ha; rw [ha]
        exact OnlySyms.app E2Sym.s _ e2_isCtor_s (fun b hb => by
          simp only [mem_cons_iff, mem_nil_iff, or_false] at hb; rw [hb]; exact hct_z0))
    let ss0 : Term Unit E2Sym := e2App1 .s (e2App1 .s e2Zero)
    let sig : Subst Unit E2Sym := overrideVars (fun _ => e2Zero) [x, y] [ss0, e2Zero]
    have hws_ss0 : WellSorted e2Sig ss0 :=
      e2App1_ws (fun h => by cases h) (e2App1_ws (fun h => by cases h) e2Zero_ws)
    have hws_sig : WellSortedSubst e2Sig sig :=
      wellSortedSubst_overrideVars (fun _ => And.intro rfl e2Zero_ws) [x, y] [ss0, e2Zero] rfl (fun t ht => by
        rcases (mem_cons_iff t _ _).mp ht with rfl | h2
        . exact hws_ss0
        . rcases (mem_cons_iff t _ _).mp h2 with rfl | hn
          . exact e2Zero_ws
          . exact False.elim ((mem_nil_iff t).mp hn))
    have hgr_sig : GroundOn (guardedVars gt0) sig := fun v _ =>
      overrideVars_prop rfl (fun t ht => by
        simp only [mem_cons_iff, mem_nil_iff, or_false] at ht; rcases ht with rfl | rfl <;> rfl) (fun _ => rfl)
    have hsc_bad := hwis gt0 (List.Mem.head []) sig hws_sig hgr_sig (fun u hu wg hwg_ws hwg_gr hlt => by
      rcases (mem_cons_iff u _ _).mp hu with rfl | h2
      . exact hsc_below_top .h ss0 (fun g hg => by
            cases g with | z0 => exact e2_isCtor_z0 | s => exact e2_isCtor_s | _ => simp [e2Prec, e2Rank] at hg)
          hct_ss0 (fun ts _ hws_t _ => by
            have hlen : ts.length = 1 := by
              have hm := congrArg List.length (wellSorted_app_iff.mp hws_t).1
              simp only [List.length_map] at hm; exact hm
            cases ts with
            | nil => cases hlen
            | cons t1 rest =>
              cases rest with
              | cons _ _ => cases hlen
              | nil =>
                have ht1_ws := (wellSorted_app_iff.mp hws_t).2 t1 (List.Mem.head [])
                exact sc_of_redStar (RedStar.single (Step.root (Sig := e2Sig) (R := e2TRS) (rl := e2Rule2)
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                  (fun _ => t1) (fun _ => And.intro rfl ht1_ws))) (sc_of_ctorTerm rfl hct_z0))
          wg hwg_ws hwg_gr hlt
      . rcases (mem_cons_iff u _ _).mp h2 with rfl | hn
        . exact hsc_below_top .k e2Zero (fun g hg => by
              cases g with | z0 => exact e2_isCtor_z0 | s => exact e2_isCtor_s | _ => simp [e2Prec, e2Rank] at hg)
            hct_z0 (fun _ b _ hlt' => False.elim (not_lpoGt_e2Zero b hlt')) wg hwg_ws hwg_gr hlt
        . exact False.elim ((mem_nil_iff u).mp hn))
    exact e2_fss0_not_sc hsc_bad
  exact And.intro e2Prec_globalPrec (And.intro hws_G (And.intro hvp_G
    (And.intro hnot_y_t (And.intro hnot_br (And.intro hwis_G' hnot_wis_G)))))

end PNP.KikuchiAoto21
