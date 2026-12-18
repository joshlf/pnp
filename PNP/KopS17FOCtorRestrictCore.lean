/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17UpperBoundMemoCore

/-!
# First-Order Constructor Signature Restriction (Kop & Simonsen 2017, Sec. 3.3 / 5.2)

Self-contained Lean 4 restriction transforming any `DeciderATRS` with a left-linear
cons-free rule set into an equivalent `DeciderATRS` whose signature satisfies
`FirstOrderCtors` (`foSig`, `foATRS`, `foDecider`), preserving `DeciderATRS.order`,
`ValidConsFreeATRS`, `Accepts`, and `Decides` via Lemma 3.8 (`lem38_restrict_redStar`).

## Contents

1. **`usesOnlyFOCtorsBool` and `foSig` (`foSig_firstOrderCtors`):**
   - Marks higher-order constructors (`order > 1`) as defined symbols without rules.
2. **Term/Rule Transport and `foDecider` (`foATRS_validConsFree`, `foDecider_accepts`, `foDecider_decides`):**
   - Roundtrip bijections between `Term sig` and `Term (foSig sig)` preserving reduction.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-- Decidable check that every constructor symbol occurring in `t` has type order `<= 1`. -/
def usesOnlyFOCtorsBool (sig : Sig) : Term sig -> Bool
  | .var _ => true
  | .sym c => !sig.isCtor c || decide ((sig.symType c).order <= 1)
  | .app s t => usesOnlyFOCtorsBool sig s && usesOnlyFOCtorsBool sig t

/-- Boolean reflection for `usesOnlyFOCtorsBool`. -/
theorem usesOnlyFOCtorsBool_eq_true_iff (sig : Sig) :
    forall t : Term sig, usesOnlyFOCtorsBool sig t = true <-> UsesOnlyFOCtors t
  | .var _ => Iff.intro (fun _ => True.intro) (fun _ => rfl)
  | .sym c => by
    unfold usesOnlyFOCtorsBool UsesOnlyFOCtors
    cases hc : sig.isCtor c with
    | false =>
      simp only [Bool.not_false, Bool.true_or]
      exact Iff.intro (fun _ h => False.elim (Bool.false_ne_true h)) (fun _ => True.intro)
    | true =>
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact Iff.intro (fun h _ => h) (fun h => h True.intro)
  | .app s t => by
    unfold usesOnlyFOCtorsBool UsesOnlyFOCtors
    rw [Bool.and_eq_true, usesOnlyFOCtorsBool_eq_true_iff sig s, usesOnlyFOCtorsBool_eq_true_iff sig t]

/-- Helper: every constructor in `Term.mkApps h args` has `UsesOnlyFOCtors` when the full application does. -/
theorem usesOnlyFOCtors_mkApps_args {sig : Sig} :
    forall (h : Term sig) (args : List (Term sig)),
      UsesOnlyFOCtors (Term.mkApps h args) ->
      UsesOnlyFOCtors h /\ forall a, Membership.mem args a -> UsesOnlyFOCtors a
  | h, [], hf => And.intro hf (fun _ hn => False.elim (List.not_mem_nil hn))
  | h, a :: as, hf => by
    have ih := usesOnlyFOCtors_mkApps_args (.app h a) as hf
    refine And.intro ih.1.1 (fun b hb => ?_)
    cases List.mem_cons.mp hb with
    | inl e => subst e; exact ih.1.2
    | inr hm => exact ih.2 b hm

/-- Signature obtained from `sig` by marking higher-order constructors as defined symbols. -/
def foSig (sig : Sig) : Sig where
  SortId := sig.SortId
  decSort := sig.decSort
  Sym := sig.Sym
  decSym := sig.decSym
  symType := sig.symType
  isCtor := fun f => sig.isCtor f && decide ((sig.symType f).order <= 1)

/-- `foSig sig` always satisfies `FirstOrderCtors`. -/
theorem foSig_firstOrderCtors (sig : Sig) : FirstOrderCtors (foSig sig) := by
  intro c hc
  change (sig.isCtor c && decide ((sig.symType c).order <= 1)) = true at hc
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2

/-- Maps a `Term sig` to `Term (foSig sig)`. -/
def foMapTerm {sig : Sig} : Term sig -> Term (foSig sig)
  | .var v => .var v
  | .sym f => .sym f
  | .app s t => .app (foMapTerm s) (foMapTerm t)

/-- Maps a `Term (foSig sig)` back to `Term sig`. -/
def foUnmapTerm {sig : Sig} : Term (foSig sig) -> Term sig
  | .var v => .var v
  | .sym f => .sym f
  | .app s t => .app (foUnmapTerm s) (foUnmapTerm t)

/-- Left inverse `foUnmapTerm (foMapTerm t) = t`. -/
theorem foUnmap_foMap {sig : Sig} : forall t : Term sig, foUnmapTerm (foMapTerm t) = t
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foMapTerm, foUnmapTerm, foUnmap_foMap s, foUnmap_foMap t]

/-- Right inverse `foMapTerm (foUnmapTerm t) = t`. -/
theorem foMap_foUnmap {sig : Sig} : forall t : Term (foSig sig), foMapTerm (foUnmapTerm t) = t
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foMapTerm, foUnmapTerm, foMap_foUnmap s, foMap_foUnmap t]

/-- `foMapTerm` commutes with `Term.mkApps`. -/
theorem foMapTerm_mkApps {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    foMapTerm (Term.mkApps h args) = Term.mkApps (foMapTerm h) (args.map foMapTerm) := by
  induction args generalizing h with
  | nil => rfl
  | cons a _ ih => exact ih (.app h a)

/-- `foUnmapTerm` commutes with `Term.mkApps`. -/
theorem foUnmapTerm_mkApps {sig : Sig} (h : Term (foSig sig)) (args : List (Term (foSig sig))) :
    foUnmapTerm (Term.mkApps h args) = Term.mkApps (foUnmapTerm h) (args.map foUnmapTerm) := by
  induction args generalizing h with
  | nil => rfl
  | cons a _ ih => exact ih (.app h a)

/-- `ite` is independent of the choice of `Decidable` instance. -/
theorem ite_dec_irrel {alpha : Type _} {P : Prop} (d1 d2 : Decidable P) (x y : alpha) :
    @ite alpha P d1 x y = @ite alpha P d2 x y := by
  cases d1 with
  | isTrue h1 =>
    cases d2 with
    | isTrue _ => rfl
    | isFalse h2 => exact False.elim (h2 h1)
  | isFalse h1 =>
    cases d2 with
    | isTrue h2 => exact False.elim (h1 h2)
    | isFalse _ => rfl

/-- `foMapTerm` preserves `Term.typeOf?`. -/
theorem typeOf?_foMapTerm {sig : Sig} : forall t : Term sig, (foMapTerm t).typeOf? = t.typeOf?
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by
    unfold foMapTerm Term.typeOf?
    rw [typeOf?_foMapTerm s, typeOf?_foMapTerm t]
    cases hs : s.typeOf? with
    | none => rfl
    | some tys =>
      cases ht : t.typeOf? with
      | none => cases tys <;> rfl
      | some tyt =>
        cases tys with
        | base _ => rfl
        | arr a b =>
          dsimp only
          exact ite_dec_irrel _ _ _ _

/-- `foMapTerm` preserves `HasType`. -/
theorem hasType_foMapTerm {sig : Sig} {t : Term sig} {ty : SType sig.SortId} (h : HasType t ty) :
    HasType (foMapTerm t) ty := by
  unfold HasType; rw [typeOf?_foMapTerm]; exact h

/-- `foMapTerm` preserves `Term.vars`. -/
theorem vars_foMapTerm {sig : Sig} : forall t : Term sig, (foMapTerm t).vars = t.vars
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foMapTerm, Term.vars, vars_foMapTerm s, vars_foMapTerm t]; rfl

/-- `foUnmapTerm` preserves `Term.vars`. -/
theorem vars_foUnmapTerm {sig : Sig} : forall t : Term (foSig sig), (foUnmapTerm t).vars = t.vars
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foUnmapTerm, Term.vars, vars_foUnmapTerm s, vars_foUnmapTerm t]; rfl

/-- `foMapTerm` commutes with `Term.subst`. -/
theorem foMapTerm_subst {sig : Sig} (g : Subst sig) :
    forall t : Term sig, foMapTerm (t.subst g) = (foMapTerm t).subst (fun v => foMapTerm (g v))
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foMapTerm, Term.subst, foMapTerm_subst g s, foMapTerm_subst g t]

/-- `foUnmapTerm` commutes with `Term.subst`. -/
theorem foUnmapTerm_subst {sig : Sig} (g : Subst (foSig sig)) :
    forall t : Term (foSig sig),
      foUnmapTerm (t.subst g) = (foUnmapTerm t).subst (fun v => foUnmapTerm (g v))
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [foUnmapTerm, Term.subst, foUnmapTerm_subst g s, foUnmapTerm_subst g t]

/-- `StrictSubterm` transfers across `foUnmapTerm`. -/
theorem strictSubterm_foUnmap {sig : Sig} :
    forall {a b : Term (foSig sig)}, StrictSubterm a b -> StrictSubterm (foUnmapTerm a) (foUnmapTerm b)
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app _ _, _, hsub =>
    match hsub with
    | Or.inl h => Or.inl (strictSubterm_foUnmap h)
    | Or.inr (Or.inl e) => Or.inr (Or.inl (congrArg foUnmapTerm e))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (strictSubterm_foUnmap h))

/-- `Subterm` transfers across `foUnmapTerm`. -/
theorem subterm_foUnmap {sig : Sig} {a b : Term (foSig sig)} (h : Subterm a b) :
    Subterm (foUnmapTerm a) (foUnmapTerm b) :=
  match h with
  | Or.inl e => Or.inl (congrArg foUnmapTerm e)
  | Or.inr hs => Or.inr (strictSubterm_foUnmap hs)

/-- `StrictSubterm` transfers across `foMapTerm`. -/
theorem strictSubterm_foMap {sig : Sig} :
    forall {a b : Term sig}, StrictSubterm a b -> StrictSubterm (foMapTerm a) (foMapTerm b)
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app _ _, _, hsub =>
    match hsub with
    | Or.inl h => Or.inl (strictSubterm_foMap h)
    | Or.inr (Or.inl e) => Or.inr (Or.inl (congrArg foMapTerm e))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (strictSubterm_foMap h))

/-- `foMapTerm` preserves `IsPattern` when every constructor in the pattern is first-order. -/
theorem isPattern_foMapTerm_of_fo {sig : Sig} {p : Term sig}
    (hp : IsPattern p) (hfo : UsesOnlyFOCtors p) : IsPattern (foMapTerm p) := by
  induction hp with
  | var v => unfold foMapTerm; exact IsPattern.var (sig := foSig sig) v
  | ctor c args iota hc hty hargs ih =>
    have hmk_fo := usesOnlyFOCtors_mkApps_args (.sym c) args hfo
    have hc_ord : (sig.symType c).order <= 1 := hmk_fo.1 hc
    have hc' : (foSig sig).isCtor c = true :=
      Bool.and_eq_true_iff.mpr (And.intro hc (decide_eq_true hc_ord))
    have hmk : foMapTerm (Term.mkApps (.sym c) args) =
        Term.mkApps (@Term.sym (foSig sig) c) (args.map foMapTerm) :=
      foMapTerm_mkApps (@Term.sym sig c) args
    rw [hmk]
    have hty' : HasType (Term.mkApps (@Term.sym (foSig sig) c) (args.map foMapTerm)) (.base iota) := by
      rw [<- hmk]; exact hasType_foMapTerm hty
    refine IsPattern.ctor (sig := foSig sig) c (args.map foMapTerm) iota hc' hty' ?_
    intro a ha
    match List.mem_map.mp ha with
    | Exists.intro b (And.intro hb heq) =>
      rw [<- heq]
      exact ih b hb (hmk_fo.2 b hb)

/-- `foUnmapTerm` unconditionally preserves `IsPattern`. -/
theorem isPattern_foUnmapTerm {sig : Sig} {p : Term (foSig sig)}
    (hp : IsPattern p) : IsPattern (foUnmapTerm p) := by
  induction hp with
  | var v => unfold foUnmapTerm; exact IsPattern.var (sig := sig) v
  | ctor c args iota hc hty _ ih =>
    have hc' : sig.isCtor c = true := by
      change (sig.isCtor c && decide ((sig.symType c).order <= 1)) = true at hc
      exact (Bool.and_eq_true_iff.mp hc).1
    have hmk : foUnmapTerm (Term.mkApps (@Term.sym (foSig sig) c) args) =
        Term.mkApps (@Term.sym sig c) (args.map foUnmapTerm) :=
      foUnmapTerm_mkApps (@Term.sym (foSig sig) c) args
    rw [hmk]
    refine IsPattern.ctor (sig := sig) c (args.map foUnmapTerm) iota hc' (by
      rw [<- hmk]; unfold HasType at *
      rw [<- typeOf?_foMapTerm, foMap_foUnmap]; exact hty) ?_
    intro a ha
    match List.mem_map.mp ha with
    | Exists.intro b (And.intro hb heq) => rw [<- heq]; exact ih b hb

/-- `foUnmapTerm` preserves `IsData`. -/
theorem isData_foUnmapTerm {sig : Sig} {d : Term (foSig sig)} (hd : IsData d) :
    IsData (foUnmapTerm d) :=
  And.intro (isPattern_foUnmapTerm hd.1) (by rw [vars_foUnmapTerm]; exact hd.2)

/-- `foMapTerm` preserves `IsData` for any data term `d`. -/
theorem isData_foMapTerm {sig : Sig} {d : Term sig} (hd : IsData d) :
    IsData (foMapTerm d) :=
  And.intro (isPattern_foMapTerm_of_fo hd.1 hd.usesOnlyFOCtors)
    (by rw [vars_foMapTerm]; exact hd.2)

/-- `HasCtorHead` transfers across `foUnmapTerm`. -/
theorem hasCtorHead_foUnmapTerm {sig : Sig} {s : Term (foSig sig)}
    (h : HasCtorHead s) : HasCtorHead (foUnmapTerm s) := by
  match h with
  | Exists.intro c (Exists.intro args (And.intro hc heq)) =>
    have hc' : sig.isCtor c = true := by
      change (sig.isCtor c && decide ((sig.symType c).order <= 1)) = true at hc
      exact (Bool.and_eq_true_iff.mp hc).1
    refine Exists.intro c (Exists.intro (args.map foUnmapTerm) (And.intro hc' ?_))
    rw [heq, foUnmapTerm_mkApps]; rfl

/-- Maps a rewrite rule along `foMapTerm`. -/
def foMapRule {sig : Sig} (rl : Rule sig) : Rule (foSig sig) :=
  Rule.mk (foMapTerm rl.lhs) (foMapTerm rl.rhs)

/-- First-order constructor restriction of a finite ATRS `A`. -/
def foATRS {sig : Sig} (A : FinATRS sig) : FinATRS (foSig sig) where
  rules := (A.rules.filter (fun rl =>
    usesOnlyFOCtorsBool sig rl.lhs && usesOnlyFOCtorsBool sig rl.rhs)).map foMapRule

/-- `foATRS A` inherits `ValidConsFreeATRS` from `A`. -/
theorem foATRS_validConsFree {sig : Sig} {A : FinATRS sig}
    (hR : ValidConsFreeATRS A.toRuleSet) :
    ValidConsFreeATRS (foATRS A).toRuleSet := by
  intro rl' hrl'
  match List.mem_map.mp hrl' with
  | Exists.intro rl (And.intro hfilt heq_rl) =>
    have hm := List.mem_filter.mp hfilt
    have hfo_both := Bool.and_eq_true_iff.mp hm.2
    have hfo_lhs := (usesOnlyFOCtorsBool_eq_true_iff sig rl.lhs).mp hfo_both.1
    have hfo_rhs := (usesOnlyFOCtorsBool_eq_true_iff sig rl.rhs).mp hfo_both.2
    have hcf := hR rl hm.1
    subst heq_rl
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . refine And.intro ?_ (fun v hv => ?_)
      . match hcf.1.1 with
        | Exists.intro ty (And.intro hl hr) =>
          exact Exists.intro ty (And.intro (hasType_foMapTerm hl) (hasType_foMapTerm hr))
      . rw [foMapRule, vars_foMapTerm] at hv |-; exact hcf.1.2 v hv
    . match hcf.2.1 with
      | Exists.intro f (Exists.intro pats (And.intro hf (And.intro hlhs hpat))) =>
        refine Exists.intro f (Exists.intro (pats.map foMapTerm) (And.intro ?_ (And.intro ?_ ?_)))
        . change (sig.isCtor f && decide ((sig.symType f).order <= 1)) = false
          rw [hf]; rfl
        . simp only [foMapRule]; rw [hlhs, foMapTerm_mkApps]; rfl
        . intro p hp
          match List.mem_map.mp hp with
          | Exists.intro q (And.intro hq hqp) =>
            rw [<- hqp]
            have hfo_m := usesOnlyFOCtors_mkApps_args (.sym f) pats (by rw [<- hlhs]; exact hfo_lhs)
            exact isPattern_foMapTerm_of_fo (hpat q hq) (hfo_m.2 q hq)
    . unfold Rule.IsLeftLinear foMapRule; rw [vars_foMapTerm]; exact hcf.2.2.1
    . intro s hs hch
      have hs' := subterm_foUnmap hs
      rw [foMapRule, foUnmap_foMap] at hs'
      cases hcf.2.2.2 (foUnmapTerm s) hs' (hasCtorHead_foUnmapTerm hch) with
      | inl hd =>
        rw [<- foMap_foUnmap s]; exact Or.inl (isData_foMapTerm hd)
      | inr hst =>
        simp only [foMapRule]
        rw [<- foMap_foUnmap s]
        exact Or.inr (strictSubterm_foMap hst)

/-- Any `Step (restrictFORules R)` lifts immediately to `Step R`. -/
theorem step_of_restrictFORules {sig : Sig} {R : RuleSet sig} :
    forall {u v : Term sig}, Step (restrictFORules R) u v -> Step R u v
  | _, _, .rule hrl g hg => Step.rule hrl.1 g hg
  | _, _, .appL h => Step.appL (step_of_restrictFORules h)
  | _, _, .appR h => Step.appR (step_of_restrictFORules h)

/-- Step equivalence between `restrictFORules A.toRuleSet` and `(foATRS A).toRuleSet`. -/
theorem step_foATRS_iff {sig : Sig} {A : FinATRS sig} :
    forall {s t : Term sig},
      Step (restrictFORules A.toRuleSet) s t <->
      Step (foATRS A).toRuleSet (foMapTerm s) (foMapTerm t) := by
  intro s t
  constructor
  . intro h
    induction h with
    | rule hrl g hg =>
      have hm : Membership.mem (foATRS A).rules (foMapRule _) :=
        List.mem_map.mpr (Exists.intro _ (And.intro (List.mem_filter.mpr (And.intro hrl.1
          (Bool.and_eq_true_iff.mpr (And.intro
            ((usesOnlyFOCtorsBool_eq_true_iff sig _).mpr hrl.2.1)
            ((usesOnlyFOCtorsBool_eq_true_iff sig _).mpr hrl.2.2))))) rfl))
      rw [foMapTerm_subst, foMapTerm_subst]
      exact Step.rule hm (fun v => foMapTerm (g v)) (fun v => hasType_foMapTerm (hg v))
    | appL _ ih => exact Step.appL ih
    | appR _ ih => exact Step.appR ih
  . intro h
    have hgen : forall {u v : Term (foSig sig)},
        Step (foATRS A).toRuleSet u v ->
        Step (restrictFORules A.toRuleSet) (foUnmapTerm u) (foUnmapTerm v) := by
      intro u v hu
      induction hu with
      | @rule rl' hrl' g' hg' =>
        match List.mem_map.mp hrl' with
        | Exists.intro rl (And.intro hfilt heq) =>
          have hm := List.mem_filter.mp hfilt
          have hfo := Bool.and_eq_true_iff.mp hm.2
          have hrl_res : restrictFORules A.toRuleSet rl :=
            And.intro hm.1 (And.intro
              ((usesOnlyFOCtorsBool_eq_true_iff sig rl.lhs).mp hfo.1)
              ((usesOnlyFOCtorsBool_eq_true_iff sig rl.rhs).mp hfo.2))
          rw [<- heq]
          change Step (restrictFORules A.toRuleSet)
            (foUnmapTerm ((foMapTerm rl.lhs).subst g'))
            (foUnmapTerm ((foMapTerm rl.rhs).subst g'))
          rw [foUnmapTerm_subst, foUnmapTerm_subst, foUnmap_foMap, foUnmap_foMap]
          exact Step.rule hrl_res (fun v => foUnmapTerm (g' v)) (fun v => by
            unfold HasType at *; rw [<- typeOf?_foMapTerm, foMap_foUnmap]; exact hg' v)
      | appL _ ih => exact Step.appL ih
      | appR _ ih => exact Step.appR ih
    have hu := hgen h
    rw [foUnmap_foMap, foUnmap_foMap] at hu
    exact hu

/-- `RedStar` equivalence between `restrictFORules A.toRuleSet` and `(foATRS A).toRuleSet`. -/
theorem redStar_foATRS_iff {sig : Sig} {A : FinATRS sig} {s t : Term sig} :
    RedStar (Step (restrictFORules A.toRuleSet)) s t <->
    RedStar (Step (foATRS A).toRuleSet) (foMapTerm s) (foMapTerm t) := by
  constructor
  . intro hr
    induction hr with
    | refl => exact RedStar.refl _
    | tail _ hs ih => exact RedStar.tail ih (step_foATRS_iff.mp hs)
  . intro hr
    have hgen : forall {u v : Term (foSig sig)},
        RedStar (Step (foATRS A).toRuleSet) u v ->
        RedStar (Step (restrictFORules A.toRuleSet)) (foUnmapTerm u) (foUnmapTerm v) := by
      intro u v h
      induction h with
      | refl => exact RedStar.refl _
      | tail _ hs ih =>
        refine RedStar.tail ih (step_foATRS_iff.mpr ?_)
        rw [foMap_foUnmap, foMap_foUnmap]; exact hs
    have hu := hgen hr
    rw [foUnmap_foMap, foUnmap_foMap] at hu
    exact hu

/-- Packages `foATRS` together with `D`'s original language interface into a `DeciderATRS`
whose signature satisfies `FirstOrderCtors`. -/
def foDecider (D : DeciderATRS) : DeciderATRS where
  sig := foSig D.sig
  allSorts := D.allSorts
  allSorts_complete := D.allSorts_complete
  allSyms := D.allSyms
  allSyms_complete := D.allSyms_complete
  atrs := foATRS D.atrs
  sortList := D.sortList
  sortSymb := D.sortSymb
  sortBool := D.sortBool
  cNil := D.cNil
  cCons := D.cCons
  cBit0 := D.cBit0
  cBit1 := D.cBit1
  cTrue := D.cTrue
  cFalse := D.cFalse
  dDecide := D.dDecide
  cNil_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cNil_ctor
    (decide_eq_true (by rw [D.cNil_type]; exact Nat.zero_le 1)))
  cNil_type := D.cNil_type
  cCons_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cCons_ctor
    (decide_eq_true (by rw [D.cCons_type]; exact Nat.le_refl 1)))
  cCons_type := D.cCons_type
  cBit0_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cBit0_ctor
    (decide_eq_true (by rw [D.cBit0_type]; exact Nat.zero_le 1)))
  cBit0_type := D.cBit0_type
  cBit1_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cBit1_ctor
    (decide_eq_true (by rw [D.cBit1_type]; exact Nat.zero_le 1)))
  cBit1_type := D.cBit1_type
  cTrue_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cTrue_ctor
    (decide_eq_true (by rw [D.cTrue_type]; exact Nat.zero_le 1)))
  cTrue_type := D.cTrue_type
  cFalse_ctor := Bool.and_eq_true_iff.mpr (And.intro D.cFalse_ctor
    (decide_eq_true (by rw [D.cFalse_type]; exact Nat.zero_le 1)))
  cFalse_type := D.cFalse_type
  cTrue_ne_cFalse := D.cTrue_ne_cFalse
  cBit0_ne_cBit1 := D.cBit0_ne_cBit1
  dDecide_defn := by
    change (D.sig.isCtor D.dDecide && decide ((D.sig.symType D.dDecide).order <= 1)) = false
    rw [D.dDecide_defn]; rfl
  dDecide_type := D.dDecide_type

/-- `foDecider D` satisfies `FirstOrderCtors`. -/
theorem foDecider_firstOrderCtors (D : DeciderATRS) : FirstOrderCtors (foDecider D).sig :=
  foSig_firstOrderCtors D.sig

/-- `foDecider D` has the same order as `D`. -/
theorem foDecider_order (D : DeciderATRS) : (foDecider D).order = D.order := rfl

/-- `encodeBits` commutes with `foMapTerm`. -/
theorem foDecider_encodeBits (D : DeciderATRS) :
    forall x : List Bool, (foDecider D).encodeBits x = foMapTerm (D.encodeBits x)
  | [] => rfl
  | false :: bs => by
    have ih := foDecider_encodeBits D bs
    unfold DeciderATRS.encodeBits
    change Term.app (Term.app (@Term.sym (foSig D.sig) D.cCons) (@Term.sym (foSig D.sig) D.cBit0))
        ((foDecider D).encodeBits bs) =
      Term.app (Term.app (@Term.sym (foSig D.sig) D.cCons) (@Term.sym (foSig D.sig) D.cBit0))
        (foMapTerm (D.encodeBits bs))
    rw [ih]
  | true :: bs => by
    have ih := foDecider_encodeBits D bs
    unfold DeciderATRS.encodeBits
    change Term.app (Term.app (@Term.sym (foSig D.sig) D.cCons) (@Term.sym (foSig D.sig) D.cBit1))
        ((foDecider D).encodeBits bs) =
      Term.app (Term.app (@Term.sym (foSig D.sig) D.cCons) (@Term.sym (foSig D.sig) D.cBit1))
        (foMapTerm (D.encodeBits bs))
    rw [ih]

/-- Reduction between `D` and `foDecider D` on any `encodeBits x` query to `c`. -/
theorem foDecider_redStar_sym_iff {D : DeciderATRS} (hR : ValidConsFreeATRS D.atrs.toRuleSet)
    (x : List Bool) (c : D.sig.Sym) :
    RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym c) <->
    RedStar (Step (foDecider D).atrs.toRuleSet)
      (.app (.sym (foDecider D).dDecide) ((foDecider D).encodeBits x)) (.sym c) := by
  let s : Term D.sig := .app (.sym D.dDecide) (D.encodeBits x)
  have hb : IsBasic s := by
    refine Exists.intro D.dDecide (Exists.intro [D.encodeBits x]
      (Exists.intro D.sortBool
        (And.intro D.dDecide_defn (And.intro rfl (And.intro ?_ ?_)))))
    . refine HasType.app ?_ (D.encodeBits_hasType x)
      unfold HasType Term.typeOf?; exact congrArg some D.dDecide_type
    . intro a ha
      cases List.mem_cons.mp ha with
      | inl e => subst e; exact D.encodeBits_isData x
      | inr hn => exact False.elim (List.not_mem_nil hn)
  have hwt : WellTyped s := by
    refine Exists.intro (SType.base D.sortBool) (HasType.app ?_ (D.encodeBits_hasType x))
    unfold HasType Term.typeOf?; exact congrArg some D.dDecide_type
  have hs := IsBasic.bSafe_bList D.atrs hb
  have hB := bList_validBSet D.atrs s
  have h1 : RedStar (Step D.atrs.toRuleSet) s (.sym c) <->
      RedStar (Step (restrictFORules D.atrs.toRuleSet)) s (.sym c) := by
    constructor
    . intro hr; exact (lem38_restrict_redStar hR hB hwt hs hr).2
    . intro hr
      have hunres : forall t0 : Term D.sig,
          RedStar (Step (restrictFORules D.atrs.toRuleSet)) s t0 -> RedStar (Step D.atrs.toRuleSet) s t0 := by
        intro t0 h0
        induction h0 with
        | refl => exact RedStar.refl _
        | tail _ hstep ih => exact RedStar.tail ih (step_of_restrictFORules hstep)
      exact hunres (.sym c) hr
  have h2 := @redStar_foATRS_iff D.sig D.atrs s (.sym c)
  have hmap : foMapTerm s = .app (.sym (foDecider D).dDecide) ((foDecider D).encodeBits x) := by
    simp only [s, foMapTerm, foDecider_encodeBits]; rfl
  rw [hmap] at h2
  exact h1.trans h2

/-- `foDecider D` accepts the same language `L` as `D`. -/
theorem foDecider_accepts {D : DeciderATRS} {L : List Bool -> Prop}
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hacc : D.Accepts L) :
    (foDecider D).Accepts L := by
  intro x hx
  exact (foDecider_redStar_sym_iff hR x D.cTrue).symm.trans (hacc x hx)

/-- `foDecider D` decides the same language `L` as `D`. -/
theorem foDecider_decides {D : DeciderATRS} {L : List Bool -> Prop}
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hdec : D.Decides L) :
    (foDecider D).Decides L := by
  refine And.intro (foDecider_accepts hR hdec.1) (fun x hx => ?_)
  exact (foDecider_redStar_sym_iff hR x D.cFalse).symm.trans (hdec.2 x hx)

end PNP.KopS17
