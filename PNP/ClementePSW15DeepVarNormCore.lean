/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15FlattenTheorem

/-!
# Deep-Variable RHS Normalization (Clemente et al. 2015, App. E Step 2)

Self-contained pure Lean 4 formalization of the deep-variable right-hand side normalization pass in
Appendix E Step 2 from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix E Step 2.

## Contents

1. **Symbol Lifting and Sum-Alphabet Utilities (`mapSymTerm`, `HasOnlyInl`, `unliftInlTerm`):**
   - Functorial lifting of `Term`, `RuleLHS`, and `GTree` into extended alphabets, plus
     inversion utilities on `.inl`-restricted ground subtrees.
2. **Deep-Variable RHS Normalization (`elimDeepVarSys`):**
   - Splitting deep rules `p, l -> S, z` with variable right-hand sides into a deep wrapper
     rule and a shallow projection rule over `ElimDeepVarSym Sigma n minOrd := Sum Sigma (Fin (n + 1 - minOrd))`
     and `Sum P (Fin sys.rules.length)`, preserving `orderBound`, `IsFlat`, `IsNonDet`,
     positive order invariants (`minOrd = 1`), `NoDeepVarRhs`, and exact `PreStar` reachability.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Symbol Lifting and Sum-Alphabet Inversion Utilities -/

mutual
  /-- Map every function symbol in a term using `f : Sigma -> Sigma'`. -/
  def mapSymTerm {Sigma Sigma' V : Type} (f : Sigma -> Sigma') : Term Sigma V -> Term Sigma' V
    | .var x => .var x
    | .app a ts => .app (f a) (mapSymTermList f ts)

  /-- Pointwise `mapSymTerm` across a list of terms. -/
  def mapSymTermList {Sigma Sigma' V : Type} (f : Sigma -> Sigma') :
      List (Term Sigma V) -> List (Term Sigma' V)
    | [] => []
    | t :: ts => mapSymTerm f t :: mapSymTermList f ts
end

/-- `mapSymTermList f ts` equals `ts.map (mapSymTerm f)`. -/
theorem mapSymTermList_eq_map {Sigma Sigma' V : Type} (f : Sigma -> Sigma') :
    forall ts : List (Term Sigma V), mapSymTermList f ts = ts.map (mapSymTerm f)
  | [] => rfl
  | t :: ts => congrArg (List.cons (mapSymTerm f t)) (mapSymTermList_eq_map f ts)

/-- Equation lemma for `mapSymTerm f (.var x)`. -/
theorem mapSymTerm_var {Sigma Sigma' V : Type} (f : Sigma -> Sigma') (x : V) :
    mapSymTerm f (.var x) = .var x := by simp [mapSymTerm]

/-- Equation lemma for `mapSymTerm f (.app a ts)`. -/
theorem mapSymTerm_app {Sigma Sigma' V : Type} (f : Sigma -> Sigma') (a : Sigma)
    (ts : List (Term Sigma V)) :
    mapSymTerm f (.app a ts) = .app (f a) (ts.map (mapSymTerm f)) := by
  simp [mapSymTerm, mapSymTermList_eq_map]

/-- `mapSymTerm f` preserves variable lists identically. -/
theorem mapSymTerm_varList {Sigma Sigma' V : Type} (f : Sigma -> Sigma') :
    forall t : Term Sigma V, (mapSymTerm f t).varList = t.varList := by
  intro t; induction t using Term.ind with
  | hvar x => rw [mapSymTerm_var]; simp
  | happ a ts ih =>
      rw [mapSymTerm_app, Term.varList_app, Term.varList_app]
      induction ts with
      | nil => rfl
      | cons u us ihu =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [ih u (List.mem_cons_self ..), ihu (fun v hv => ih v (List.mem_cons_of_mem u hv))]

/-- `mapSymTerm f` preserves `Term.hasVar` identically. -/
theorem mapSymTerm_hasVar {Sigma Sigma' V : Type} (f : Sigma -> Sigma')
    (t : Term Sigma V) (x : V) :
    (mapSymTerm f t).hasVar x <-> t.hasVar x := by
  simp only [Term.hasVar, mapSymTerm_varList]

/-- `mapSymTerm f` preserves `flatMap Term.varList` on term lists. -/
theorem mapSymTerm_flatMap_varList {Sigma Sigma' V : Type} (f : Sigma -> Sigma') :
    forall xs : List (Term Sigma V),
      (xs.map (mapSymTerm f)).flatMap Term.varList = xs.flatMap Term.varList
  | [] => rfl
  | u :: us => by
      simp only [List.map_cons, List.flatMap_cons, mapSymTerm_varList,
        mapSymTerm_flatMap_varList f us]

/-- `mapSymTerm f` preserves `IsLinearTerm`. -/
theorem mapSymTerm_isLinear {Sigma Sigma' V : Type} (f : Sigma -> Sigma')
    {t : Term Sigma V} (hlin : IsLinearTerm t) : IsLinearTerm (mapSymTerm f t) := by
  unfold IsLinearTerm at hlin |-; rw [mapSymTerm_varList]; exact hlin

/-- `mapSymTerm f` preserves `Term.Ground`. -/
theorem mapSymTerm_ground {Sigma Sigma' V : Type} (f : Sigma -> Sigma')
    {t : Term Sigma V} (hg : t.Ground) : (mapSymTerm f t).Ground := by
  unfold Term.Ground at hg |-; rw [mapSymTerm_varList]; exact hg

/-- `mapSymTerm f` commutes with substitution. -/
theorem mapSymTerm_subst {Sigma Sigma' V : Type} (f : Sigma -> Sigma')
    (sigma : Subst Sigma V) :
    forall t : Term Sigma V,
      (mapSymTerm f t).subst (fun x => mapSymTerm f (sigma x)) =
      mapSymTerm f (t.subst sigma) := by
  intro t; induction t using Term.ind with
  | hvar x => rw [mapSymTerm_var, Term.subst_var, Term.subst_var]
  | happ a ts ih =>
      rw [mapSymTerm_app, Term.subst_app, Term.subst_app, mapSymTerm_app, List.map_map,
        List.map_map]
      congr 1; exact List.map_congr_left (fun u hu => ih u hu)

/-- `mapSymTerm f` preserves `WellArity` when `f` preserves ranks. -/
theorem mapSymTerm_wellArity {Sigma Sigma' V : Type} {sym : OrdSym Sigma} {sym' : OrdSym Sigma'}
    {f : Sigma -> Sigma'} (hrk : forall a : Sigma, sym'.rank (f a) = sym.rank a) :
    forall t : Term Sigma V, t.WellArity sym.rank -> (mapSymTerm f t).WellArity sym'.rank := by
  intro t; induction t using Term.ind with
  | hvar x => intro _; rw [mapSymTerm_var]; exact Term.WellArity.var x
  | happ a ts ih =>
      intro hwa; cases hwa with
      | app hlen hsub =>
          rw [mapSymTerm_app]
          refine Term.WellArity.app ?_ (fun u hu => ?_)
          . rw [list_map_length, hrk a]; exact hlen
          . match List.mem_map.mp hu with
            | Exists.intro v (And.intro hv heq) => subst heq; exact ih v hv (hsub v hv)

/-- `mapSymTerm f` preserves `termOrder` when `f` preserves orders. -/
theorem mapSymTerm_termOrder {Sigma Sigma' : Type} {sym : OrdSym Sigma} {sym' : OrdSym Sigma'}
    {f : Sigma -> Sigma'} (hord : forall a : Sigma, sym'.ord (f a) = sym.ord a) :
    forall t : Term Sigma OVar, termOrder sym' (mapSymTerm f t) = termOrder sym t
  | .var x => by rw [mapSymTerm_var]; rfl
  | .app a ts => by rw [mapSymTerm_app, termOrder, termOrder, hord a]

/-- `mapSymTerm f` preserves `RelGround` identically. -/
theorem mapSymTerm_relGround_iff {Sigma Sigma' : Type} (f : Sigma -> Sigma')
    (u r : Term Sigma OVar) :
    RelGround (mapSymTerm f u) (mapSymTerm f r) <-> RelGround u r := by
  constructor
  . intro h x hx hr
    exact h x ((mapSymTerm_hasVar f u x).mpr hx) ((mapSymTerm_hasVar f r x).mpr hr)
  . intro h x hx hr
    exact h x ((mapSymTerm_hasVar f u x).mp hx) ((mapSymTerm_hasVar f r x).mp hr)

/-- `mapSymTerm f` preserves `IsVarOrRelGround` identically. -/
theorem mapSymTerm_isVarOrRelGround_iff {Sigma Sigma' : Type} (f : Sigma -> Sigma')
    (u r : Term Sigma OVar) :
    IsVarOrRelGround (mapSymTerm f u) (mapSymTerm f r) <-> IsVarOrRelGround u r := by
  constructor
  . intro h; cases h with
    | inl hv =>
        match hv with
        | Exists.intro x hx =>
            cases u with
            | var y => exact Or.inl (Exists.intro y rfl)
            | app a ts => rw [mapSymTerm_app] at hx; cases hx
    | inr hrg => exact Or.inr ((mapSymTerm_relGround_iff f u r).mp hrg)
  . intro h; cases h with
    | inl hv =>
        match hv with
        | Exists.intro x hx => subst hx; rw [mapSymTerm_var]; exact Or.inl (Exists.intro x rfl)
    | inr hrg => exact Or.inr ((mapSymTerm_relGround_iff f u r).mpr hrg)

/-- `mapSymTerm f` preserves `Term.isVar`. -/
theorem mapSymTerm_isVar {Sigma Sigma' V : Type} (f : Sigma -> Sigma') :
    forall t : Term Sigma V, (mapSymTerm f t).isVar = t.isVar
  | .var _ => by rw [mapSymTerm_var]; rfl
  | .app _ _ => by rw [mapSymTerm_app]; rfl

/-- Map every symbol in a `RuleLHS` using `f`. -/
def mapSymLHS {Sigma Sigma' : Type} (f : Sigma -> Sigma') : RuleLHS Sigma -> RuleLHS Sigma'
  | .shallow root args => .shallow (f root) (args.map (mapSymTerm f))
  | .deep root leftArgs lookRoot lookArgs rightArgs =>
      .deep (f root) (leftArgs.map (mapSymTerm f)) (f lookRoot)
        (lookArgs.map (mapSymTerm f)) (rightArgs.map (mapSymTerm f))

/-- `(mapSymLHS f lhs).toTerm` equals `mapSymTerm f lhs.toTerm`. -/
theorem mapSymLHS_toTerm {Sigma Sigma' : Type} (f : Sigma -> Sigma') :
    forall lhs : RuleLHS Sigma, (mapSymLHS f lhs).toTerm = mapSymTerm f lhs.toTerm
  | .shallow _ _ => (mapSymTerm_app f _ _).symm
  | .deep _ leftArgs _ _ rightArgs => by
      simp only [mapSymLHS, RuleLHS.toTerm, mapSymTerm_app, List.map_append,
        List.map_cons, List.map_nil]

/-- `mapSymLHS f` preserves `RuleLHS.isFlat`. -/
theorem mapSymLHS_isFlat {Sigma Sigma' : Type} (f : Sigma -> Sigma') :
    forall lhs : RuleLHS Sigma, (mapSymLHS f lhs).isFlat = lhs.isFlat := by
  have hvar : forall xs : List (Term Sigma OVar),
      (xs.map (mapSymTerm f)).all Term.isVar = xs.all Term.isVar := by
    intro xs; induction xs with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, List.all_cons, mapSymTerm_isVar, ih]
  intro lhs; cases lhs with
  | shallow _ args => exact hvar args
  | deep _ leftArgs _ lookArgs rightArgs =>
      simp only [mapSymLHS, RuleLHS.isFlat, hvar leftArgs, hvar lookArgs, hvar rightArgs]

/-- Lift a `GTree sym` into `GTree sym'` along a rank-preserving map `f`. -/
def liftSymGTree {Sigma Sigma' : Type} {sym : OrdSym Sigma} {sym' : OrdSym Sigma'}
    (f : Sigma -> Sigma') (hrk : forall a : Sigma, sym'.rank (f a) = sym.rank a)
    (t : GTree sym) : GTree sym' where
  term := mapSymTerm f t.term
  wellArity := mapSymTerm_wellArity hrk t.term t.wellArity
  ground := mapSymTerm_ground f t.ground

/-- Injectivity of `mapSymTerm f` when `f` is injective. -/
theorem mapSymTerm_inj {Sigma Sigma' V : Type} {f : Sigma -> Sigma'}
    (hinj : forall a b : Sigma, f a = f b -> a = b) :
    forall t1 t2 : Term Sigma V, mapSymTerm f t1 = mapSymTerm f t2 -> t1 = t2 := by
  intro t1; induction t1 using Term.ind with
  | hvar x =>
      intro t2 h; cases t2 with
      | var y => rw [mapSymTerm_var, mapSymTerm_var] at h; exact congrArg Term.var (Term.var.inj h)
      | app b ts => rw [mapSymTerm_var, mapSymTerm_app] at h; cases h
  | happ a1 ts1 ih =>
      intro t2 h; cases t2 with
      | var y => rw [mapSymTerm_app, mapSymTerm_var] at h; cases h
      | app a2 ts2 =>
          rw [mapSymTerm_app, mapSymTerm_app, Term.app.injEq] at h
          have ha := hinj a1 a2 h.1; subst ha; congr 1
          have hts := h.2; clear h
          induction ts1 generalizing ts2 with
          | nil => cases ts2 with | nil => rfl | cons _ _ => cases hts
          | cons u1 us1 ihu =>
              cases ts2 with
              | nil => cases hts
              | cons u2 us2 =>
                  simp only [List.map_cons, List.cons.injEq] at hts
                  exact congr (congrArg List.cons (ih u1 (List.mem_cons_self ..) u2 hts.1))
                    (ihu (fun z hz => ih z (List.mem_cons_of_mem u1 hz)) us2 hts.2)

/-- Injectivity of `liftSymGTree` when `f` is injective. -/
theorem liftSymGTree_inj {Sigma Sigma' : Type} {sym : OrdSym Sigma} {sym' : OrdSym Sigma'}
    {f : Sigma -> Sigma'} (hinj : forall a b : Sigma, f a = f b -> a = b)
    (hrk : forall a : Sigma, sym'.rank (f a) = sym.rank a)
    {t1 t2 : GTree sym} (h : liftSymGTree f hrk t1 = liftSymGTree f hrk t2) : t1 = t2 :=
  GTree.ext (mapSymTerm_inj hinj t1.term t2.term (congrArg GTree.term h))

mutual
  /-- Predicate asserting every symbol appearing in a `Sum Sigma tau`-term lies in `.inl`. -/
  def HasOnlyInl {Sigma tau V : Type} : Term (Sum Sigma tau) V -> Prop
    | .var _ => True
    | .app (.inl _) ts => HasOnlyInlList ts
    | .app (.inr _) _ => False

  /-- Pointwise `HasOnlyInl` across a list of terms. -/
  def HasOnlyInlList {Sigma tau V : Type} : List (Term (Sum Sigma tau) V) -> Prop
    | [] => True
    | t :: ts => HasOnlyInl t /\ HasOnlyInlList ts
end

/-- `HasOnlyInlList ts` iff every `u in ts` satisfies `HasOnlyInl u`. -/
theorem hasOnlyInlList_iff {Sigma tau V : Type} :
    forall ts : List (Term (Sum Sigma tau) V),
      HasOnlyInlList ts <-> forall u, Membership.mem ts u -> HasOnlyInl u
  | [] => Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => True.intro)
  | t :: ts => by
      simp only [HasOnlyInlList]
      have ih := hasOnlyInlList_iff ts; constructor
      . intro h u hu; cases List.mem_cons.mp hu with
        | inl heq => subst heq; exact h.1 | inr htl => exact ih.mp h.2 u htl
      . intro hall
        exact And.intro (hall t (List.mem_cons_self ..))
          (ih.mpr (fun u hu => hall u (List.mem_cons_of_mem t hu)))

/-- Equation lemmas for `HasOnlyInl`. -/
theorem hasOnlyInl_var {Sigma tau V : Type} (x : V) :
    HasOnlyInl (Sigma := Sigma) (tau := tau) (.var x) := by simp [HasOnlyInl]

/-- Equation lemma for `HasOnlyInl` on `.inl` nodes. -/
theorem hasOnlyInl_app_inl {Sigma tau V : Type} (a : Sigma) (ts : List (Term (Sum Sigma tau) V)) :
    HasOnlyInl (.app (.inl a) ts) <-> forall u, Membership.mem ts u -> HasOnlyInl u := by
  simp only [HasOnlyInl, hasOnlyInlList_iff]

/-- Equation lemma for `HasOnlyInl` on `.inr` nodes. -/
theorem hasOnlyInl_app_inr {Sigma tau V : Type} (b : tau) (ts : List (Term (Sum Sigma tau) V)) :
    Not (HasOnlyInl (Sigma := Sigma) (.app (.inr b) ts)) := by simp [HasOnlyInl]

/-- Every `mapSymTerm Sum.inl t` satisfies `HasOnlyInl`. -/
theorem hasOnlyInl_mapSymTerm {Sigma tau V : Type} :
    forall t : Term Sigma V, HasOnlyInl (tau := tau) (mapSymTerm Sum.inl t) := by
  intro t; induction t using Term.ind with
  | hvar x => rw [mapSymTerm_var]; exact hasOnlyInl_var x
  | happ a ts ih =>
      rw [mapSymTerm_app, hasOnlyInl_app_inl]
      intro u hu; match List.mem_map.mp hu with
      | Exists.intro v (And.intro hv heq) => subst heq; exact ih v hv

mutual
  /-- Project a `Sum Sigma tau`-term back to `Term Sigma OVar` (total fallback on `.inr`). -/
  def unliftInlTerm {Sigma tau : Type} : Term (Sum Sigma tau) OVar -> Term Sigma OVar
    | .var x => .var x
    | .app (.inl a) ts => .app a (unliftInlTermList ts)
    | .app (.inr _) _ => .var (OVar.mk 0 0)

  /-- Pointwise `unliftInlTerm` across a list of terms. -/
  def unliftInlTermList {Sigma tau : Type} : List (Term (Sum Sigma tau) OVar) -> List (Term Sigma OVar)
    | [] => []
    | t :: ts => unliftInlTerm t :: unliftInlTermList ts
end

/-- `unliftInlTermList ts` equals `ts.map unliftInlTerm`. -/
theorem unliftInlTermList_eq_map {Sigma tau : Type} :
    forall ts : List (Term (Sum Sigma tau) OVar), unliftInlTermList ts = ts.map unliftInlTerm
  | [] => rfl
  | t :: ts => congrArg (List.cons (unliftInlTerm t)) (unliftInlTermList_eq_map ts)

/-- Equation lemma for `unliftInlTerm (.var x)`. -/
theorem unliftInlTerm_var {Sigma tau : Type} (x : OVar) :
    unliftInlTerm (Sigma := Sigma) (tau := tau) (.var x) = .var x := by simp [unliftInlTerm]

/-- Equation lemma for `unliftInlTerm (.app (.inl a) ts)`. -/
theorem unliftInlTerm_app_inl {Sigma tau : Type} (a : Sigma) (ts : List (Term (Sum Sigma tau) OVar)) :
    unliftInlTerm (.app (.inl a) ts) = .app a (ts.map unliftInlTerm) := by
  simp [unliftInlTerm, unliftInlTermList_eq_map]

/-- `mapSymTerm Sum.inl (unliftInlTerm s) = s` whenever `HasOnlyInl s`. -/
theorem mapSymTerm_unliftInl {Sigma tau : Type} :
    forall s : Term (Sum Sigma tau) OVar,
      HasOnlyInl s -> mapSymTerm Sum.inl (unliftInlTerm s) = s := by
  intro s; induction s using Term.ind with
  | hvar x => intro _; rw [unliftInlTerm_var, mapSymTerm_var]
  | happ sym0 ts ih =>
      intro h; cases sym0 with
      | inr b => exact False.elim (hasOnlyInl_app_inr b ts h)
      | inl a =>
          rw [unliftInlTerm_app_inl, mapSymTerm_app, List.map_map]; congr 1
          have hall := (hasOnlyInl_app_inl a ts).mp h
          refine Eq.trans (List.map_congr_left (fun u hu => ih u hu (hall u hu))) (List.map_id ts)

/-- `unliftInlTerm` preserves `WellArity` when `HasOnlyInl` holds and `sym'.rank (.inl a) = sym.rank a`. -/
theorem unliftInlTerm_wellArity {Sigma tau : Type} {sym : OrdSym Sigma}
    {sym' : OrdSym (Sum Sigma tau)} (hrk : forall a : Sigma, sym'.rank (.inl a) = sym.rank a) :
    forall s : Term (Sum Sigma tau) OVar,
      s.WellArity sym'.rank -> HasOnlyInl s -> (unliftInlTerm s).WellArity sym.rank := by
  intro s; induction s using Term.ind with
  | hvar x => intro _ _; rw [unliftInlTerm_var]; exact Term.WellArity.var x
  | happ sym0 ts ih =>
      intro hwa h; cases sym0 with
      | inr b => exact False.elim (hasOnlyInl_app_inr b ts h)
      | inl a =>
          cases hwa with
          | app hlen hsub =>
              rw [unliftInlTerm_app_inl]
              have hall := (hasOnlyInl_app_inl a ts).mp h
              refine Term.WellArity.app ?_ (fun u hu => ?_)
              . rw [list_map_length, <- hrk a]; exact hlen
              . match List.mem_map.mp hu with
                | Exists.intro v (And.intro hv heq) => subst heq; exact ih v hv (hsub v hv) (hall v hv)

/-- `unliftInlTerm` preserves `Term.Ground` when `HasOnlyInl` holds. -/
theorem unliftInlTerm_ground {Sigma tau : Type} :
    forall s : Term (Sum Sigma tau) OVar,
      s.Ground -> HasOnlyInl s -> (unliftInlTerm s).Ground := by
  intro s; induction s using Term.ind with
  | hvar x =>
      intro hg _; rw [unliftInlTerm_var]
      unfold Term.Ground at hg |-; simp only [Term.varList_var] at hg |-; exact hg
  | happ sym0 ts ih =>
      intro hg h; cases sym0 with
      | inr b => exact False.elim (hasOnlyInl_app_inr b ts h)
      | inl a =>
          have hall := (hasOnlyInl_app_inl a ts).mp h
          unfold Term.Ground at hg |-; rw [unliftInlTerm_app_inl, Term.varList_app, List.flatMap_eq_nil_iff]
          rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg
          intro u hu; match List.mem_map.mp hu with
          | Exists.intro v (And.intro hv heq) => subst heq; exact ih v hv (hg v hv) (hall v hv)

/-- If `(mapSymTerm Sum.inl pat).subst sigma'` satisfies `HasOnlyInl`, then `sigma' x` satisfies
    `HasOnlyInl` for every variable `x` in `pat`. -/
theorem hasOnlyInl_of_subst {Sigma tau : Type} (sigma' : Subst (Sum Sigma tau) OVar) :
    forall pat : Term Sigma OVar,
      HasOnlyInl ((mapSymTerm Sum.inl pat).subst sigma') ->
      forall x : OVar, pat.hasVar x -> HasOnlyInl (sigma' x) := by
  intro pat; induction pat using Term.ind with
  | hvar y =>
      intro hs x hx; simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
      subst hx; rw [mapSymTerm_var, Term.subst_var] at hs; exact hs
  | happ a ps ih =>
      intro hs x hx; rw [mapSymTerm_app, Term.subst_app] at hs
      have hall := (hasOnlyInl_app_inl a _).mp hs
      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
      match hx with
      | Exists.intro u (And.intro hu hxu) =>
          refine ih u hu (hall ((mapSymTerm Sum.inl u).subst sigma') ?_) x hxu
          exact List.mem_map.mpr (Exists.intro (mapSymTerm Sum.inl u)
            (And.intro (List.mem_map.mpr (Exists.intro u (And.intro hu rfl))) rfl))

/-- Every `.inl`-lifted pattern whose substitution agrees with `.inl` images preserves `HasOnlyInl`. -/
private theorem hasOnlyInl_mem_subst {Sigma tau : Type} (sigma' : Subst (Sum Sigma tau) OVar) :
    forall (ps : List (Term Sigma OVar)) (ts : List (Term Sigma OVar)),
      ts.map (mapSymTerm Sum.inl) = (ps.map (mapSymTerm Sum.inl)).map (Term.subst sigma') ->
      forall p : Term Sigma OVar, Membership.mem ps p ->
        HasOnlyInl ((mapSymTerm Sum.inl p).subst sigma')
  | [], _, _, _, hp => by cases hp
  | p1 :: ps1, ts, heq, p, hp => by
      cases ts with
      | nil => cases heq
      | cons t1 ts1 =>
          simp only [List.map_cons, List.cons.injEq] at heq
          cases List.mem_cons.mp hp with
          | inl h1 => rw [h1]; rw [<- heq.1]; exact hasOnlyInl_mapSymTerm t1
          | inr htl => exact hasOnlyInl_mem_subst sigma' ps1 ts1 heq.2 p htl

/-- Unlift `GroundSubstOn` and pattern matching across a list of `.inl`-lifted patterns. -/
theorem unlift_subst_list_from_inl {Sigma tau : Type} {sym : OrdSym Sigma}
    {sym' : OrdSym (Sum Sigma tau)}
    (hrk : forall a : Sigma, sym'.rank (.inl a) = sym.rank a)
    (hord : forall a : Sigma, sym'.ord (.inl a) = sym.ord a)
    (pats ts : List (Term Sigma OVar))
    {sigma' : Subst (Sum Sigma tau) OVar}
    (hgs' : GroundSubstOn sym' (fun x => Membership.mem (pats.flatMap Term.varList) x) sigma')
    (heq : ts.map (mapSymTerm Sum.inl) = (pats.map (mapSymTerm Sum.inl)).map (Term.subst sigma')) :
    let sigma : Subst Sigma OVar := fun x => unliftInlTerm (sigma' x)
    GroundSubstOn sym (fun x => Membership.mem (pats.flatMap Term.varList) x) sigma /\
    ts = pats.map (Term.subst sigma) /\
    forall x : OVar, Membership.mem (pats.flatMap Term.varList) x ->
      sigma' x = mapSymTerm Sum.inl (sigma x) := by
  intro sigma
  have hsubInl : forall x, Membership.mem (pats.flatMap Term.varList) x -> HasOnlyInl (sigma' x) := by
    intro x hx; match List.mem_flatMap.mp hx with
    | Exists.intro u (And.intro hu hxu) =>
        exact hasOnlyInl_of_subst sigma' u (hasOnlyInl_mem_subst sigma' pats ts heq u hu) x hxu
  have hsigEq : forall x, Membership.mem (pats.flatMap Term.varList) x ->
      sigma' x = mapSymTerm Sum.inl (sigma x) :=
    fun x hx => (mapSymTerm_unliftInl (sigma' x) (hsubInl x hx)).symm
  refine And.intro (fun x hx => ?_) (And.intro ?_ hsigEq)
  . have h1 := hgs' x hx
    have ho : termOrder sym (sigma x) = x.order := by
      have ho0 := h1.2.1; rw [hsigEq x hx, mapSymTerm_termOrder hord] at ho0; exact ho0
    exact And.intro (unliftInlTerm_wellArity hrk (sigma' x) h1.1 (hsubInl x hx))
      (And.intro ho (unliftInlTerm_ground (sigma' x) h1.2.2 (hsubInl x hx)))
  . clear hgs'
    have hgen : forall (ts0 ps0 : List (Term Sigma OVar)),
        ts0.map (mapSymTerm Sum.inl) = (ps0.map (mapSymTerm Sum.inl)).map (Term.subst sigma') ->
        (forall u, Membership.mem ps0 u -> forall x, u.hasVar x ->
          sigma' x = mapSymTerm Sum.inl (sigma x)) ->
        ts0 = ps0.map (Term.subst sigma) := by
      intro ts0 ps0; induction ps0 generalizing ts0 with
      | nil => intro h _; cases ts0 with | nil => rfl | cons _ _ => cases h
      | cons p1 ps1 ih =>
          intro h hsig; cases ts0 with
          | nil => cases h
          | cons t1 ts1 =>
              simp only [List.map_cons, List.cons.injEq] at h
              simp only [List.map_cons]
              refine congr (congrArg List.cons ?_)
                (ih ts1 h.2 (fun u hu => hsig u (List.mem_cons_of_mem p1 hu)))
              refine mapSymTerm_inj (Sigma' := Sum Sigma tau) (f := Sum.inl)
                (fun _ _ h0 => Sum.inl.inj h0) _ _ ?_
              rw [h.1, <- mapSymTerm_subst Sum.inl sigma p1]
              refine Term.subst_congr (fun x hx => ?_)
              rw [mapSymTerm_hasVar] at hx; exact hsig p1 (List.mem_cons_self ..) x hx
    exact hgen ts pats heq (fun u hu x hxu =>
      hsigEq x (List.mem_flatMap.mpr (Exists.intro u (And.intro hu hxu))))

/-- Extract an original `GTree sym` and `GroundSubstOn` from a lifted pattern match against
    `liftSymGTree Sum.inl hrk t`. -/
theorem unlift_subst_from_inl {Sigma tau : Type} {sym : OrdSym Sigma}
    {sym' : OrdSym (Sum Sigma tau)}
    (hrk : forall a : Sigma, sym'.rank (.inl a) = sym.rank a)
    (hord : forall a : Sigma, sym'.ord (.inl a) = sym.ord a)
    (pat : Term Sigma OVar) (t : GTree sym)
    {sigma' : Subst (Sum Sigma tau) OVar}
    (hgs' : GroundSubstOn sym' pat.hasVar sigma')
    (heq : (liftSymGTree Sum.inl hrk t).term = (mapSymTerm Sum.inl pat).subst sigma') :
    let sigma : Subst Sigma OVar := fun x => unliftInlTerm (sigma' x)
    GroundSubstOn sym pat.hasVar sigma /\
    t.term = pat.subst sigma /\
    forall x : OVar, pat.hasVar x -> sigma' x = mapSymTerm Sum.inl (sigma x) := by
  have h1 := unlift_subst_list_from_inl hrk hord [pat] [t.term]
    (fun x hx => hgs' x (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx; exact hx))
    (by simp only [List.map_cons, List.map_nil]; exact congrArg (fun u => [u]) heq)
  refine And.intro (fun x hx => h1.1 x (by simp [Term.hasVar] at hx; simp [hx]))
    (And.intro ?_ (fun x hx => h1.2.2 x (by simp [Term.hasVar] at hx; simp [hx])))
  have h2 := h1.2.1; simp only [List.map_cons, List.map_nil, List.cons.injEq] at h2; exact h2.1

/-- Shared rule well-formedness lifting along any rank/order-preserving embedding `f : Sigma -> Sigma'`. -/
theorem mapSymRule_wellFormed {Sigma Sigma' : Type} {sym : OrdSym Sigma} {sym' : OrdSym Sigma'}
    (f : Sigma -> Sigma')
    (hrk : forall a : Sigma, sym'.rank (f a) = sym.rank a)
    (hord : forall a : Sigma, sym'.ord (f a) = sym.ord a)
    (bound : Nat) (lhs : RuleLHS Sigma) (rhs : Term Sigma OVar)
    (hwf : ({ src := (), lhs := lhs, dst := [()], rhs := rhs } : AOTPSRule sym Unit).WellFormed bound) :
    lhs.toTerm.WellArity sym.rank ->
    (mapSymLHS f lhs).toTerm.WellArity sym'.rank /\
    (mapSymTerm f rhs).WellArity sym'.rank /\
    IsLinearTerm (mapSymLHS f lhs).toTerm /\
    (forall x : OVar, (mapSymTerm f rhs).hasVar x -> (mapSymLHS f lhs).toTerm.hasVar x) /\
    (forall x : OVar, (mapSymLHS f lhs).toTerm.hasVar x -> x.order <= bound) /\
    match mapSymLHS f lhs with
    | .shallow _ args => forall u, Membership.mem args u -> IsVarOrRelGround u (mapSymTerm f rhs)
    | .deep _ leftArgs lookRoot lookArgs rightArgs =>
        (forall u, Membership.mem (leftArgs ++ rightArgs) u -> IsVarOrRelGround u (mapSymTerm f rhs)) /\
        (forall v, Membership.mem lookArgs v -> IsVarOrRelGround v (mapSymTerm f rhs)) /\
        (forall u, Membership.mem (leftArgs ++ rightArgs) u ->
          termOrder sym' u <= sym'.ord lookRoot -> RelGround u (mapSymTerm f rhs)) := by
  intro _
  refine And.intro (by rw [mapSymLHS_toTerm]; exact mapSymTerm_wellArity hrk _ hwf.1)
    (And.intro (mapSymTerm_wellArity hrk _ hwf.2.1)
      (And.intro (by rw [mapSymLHS_toTerm]; exact mapSymTerm_isLinear f hwf.2.2.1)
        (And.intro (fun x hx => by
            rw [mapSymLHS_toTerm, mapSymTerm_hasVar]
            exact hwf.2.2.2.1 x ((mapSymTerm_hasVar f rhs x).mp hx))
          (And.intro (fun x hx => by
              rw [mapSymLHS_toTerm, mapSymTerm_hasVar] at hx; exact hwf.2.2.2.2.1 x hx) ?_))))
  cases hl : lhs with
  | shallow _ args =>
      rw [hl] at hwf; intro u hu
      match List.mem_map.mp hu with
      | Exists.intro v (And.intro hv heq) =>
          subst heq; exact (mapSymTerm_isVarOrRelGround_iff f v rhs).mpr (hwf.2.2.2.2.2 v hv)
  | deep _ leftArgs lookRoot lookArgs rightArgs =>
      rw [hl] at hwf; refine And.intro ?_ (And.intro ?_ ?_)
      . intro u hu; rw [<- List.map_append] at hu
        match List.mem_map.mp hu with
        | Exists.intro v (And.intro hv heq) =>
            subst heq; exact (mapSymTerm_isVarOrRelGround_iff f v rhs).mpr (hwf.2.2.2.2.2.1 v hv)
      . intro v hv
        match List.mem_map.mp hv with
        | Exists.intro w (And.intro hw heq) =>
            subst heq; exact (mapSymTerm_isVarOrRelGround_iff f w rhs).mpr (hwf.2.2.2.2.2.2.1 w hw)
      . intro u hu hle; rw [<- List.map_append] at hu
        match List.mem_map.mp hu with
        | Exists.intro v (And.intro hv heq) =>
            subst heq; rw [mapSymTerm_termOrder hord, hord lookRoot] at hle
            exact (mapSymTerm_relGround_iff f v rhs).mpr (hwf.2.2.2.2.2.2.2 v hv hle)

/-! ## Section 2: Deep-Variable RHS Normalization (`elimDeepVarSys`) -/

/-- Extended symbol alphabet for eliminating deep rules with variable RHS (`App. E Step 2`):
    `.inl a` embeds original symbols, and `.inr k` is a unary wrapper of order `k.1 + minOrd`. -/
abbrev ElimDeepVarSym (Sigma : Type) (n minOrd : Nat) : Type :=
  Sum Sigma (Fin (n + 1 - minOrd))

/-- Ordered ranked signature on `ElimDeepVarSym Sigma n minOrd`. -/
def elimDeepVarOrdSym {Sigma : Type} (sym : OrdSym Sigma) (n minOrd : Nat) :
    OrdSym (ElimDeepVarSym Sigma n minOrd) where
  rank := fun s => match s with | .inl a => sym.rank a | .inr _ => 1
  ord := fun s => match s with | .inl a => sym.ord a | .inr k => k.1 + minOrd

/-- An AOTPS has no deep rules whose RHS is a single variable. -/
def NoDeepVarRhs {Sigma P : Type} (sys : AOTPS Sigma P) : Prop :=
  forall rl : AOTPSRule sys.sym P, Membership.mem sys.rules rl ->
    rl.lhs.isDeep = true -> Not (Exists (fun z : OVar => rl.rhs = .var z))

/-- In `flatSys sys`, if every original symbol and LHS variable has order `>= minOrd`, then every
    LHS variable in `flatSys sys` also has order `>= minOrd`. -/
theorem flatSys_var_minOrd {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
    (minOrd : Nat)
    (hminSym : forall a : Sigma, minOrd <= sys.sym.ord a)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order) :
    forall rl', Membership.mem (flatSys sys).rules rl' ->
      forall x, rl'.lhs.toTerm.hasVar x -> minOrd <= x.order := by
  intro rl' hrl' x hx
  match List.mem_flatMap.mp hrl' with
  | Exists.intro pr (And.intro _ hmem) =>
      have hsub : forall (off : Nat) (us : List (Term Sigma OVar)),
          (forall u, Membership.mem us u -> Subterm pr.1.lhs.toTerm u) ->
          Membership.mem (freshVarList sys.sym off us) x -> minOrd <= x.order := by
        intro off us hus hm
        match (mem_freshVarList_prop sys.sym off us x hm).2 with
        | Exists.intro u (And.intro hu hord) =>
            rw [hord]; cases u with
            | var v => exact hminVar pr.1 pr.2 v (hasVar_of_subterm (hus (.var v) hu) (by simp [Term.hasVar]))
            | app c _ => exact hminSym c
      dsimp only [flatRulesForRule] at hmem; split at hmem
      . next a args hl =>
          match List.mem_map.mp hmem with
          | Exists.intro _ (And.intro _ hrlEq) =>
              subst hrlEq
              rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app, flatMap_varList_map_var] at hx
              exact hsub (freshVarBase pr.1) args (fun u hu => by
                rw [hl, RuleLHS.toTerm]
                exact (strictSubterm_app_iff.mpr (Exists.intro u (And.intro hu (Subterm.refl _)))).toSubterm) hx
      . next a leftArgs lookRoot lookArgs rightArgs hl =>
          match List.mem_flatMap.mp hmem with
          | Exists.intro _ (And.intro _ h1) => match List.mem_flatMap.mp h1 with
            | Exists.intro _ (And.intro _ h2) => match List.mem_flatMap.mp h2 with
              | Exists.intro _ (And.intro _ h3) => match List.mem_map.mp h3 with
                | Exists.intro _ (And.intro _ hrlEq) =>
                    subst hrlEq; rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
                    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, Term.varList_app, flatMap_varList_map_var, List.mem_append] at hx
                    cases hx with
                    | inl h12 =>
                        cases h12 with
                        | inl hL =>
                            exact hsub (freshVarBase pr.1) leftArgs (fun u hu => by
                              rw [hl, RuleLHS.toTerm]
                              exact (strictSubterm_app_iff.mpr (Exists.intro u
                                (And.intro (List.mem_append_left _ (List.mem_append_left _ hu))
                                  (Subterm.refl _)))).toSubterm) hL
                        | inr hLk =>
                            exact hsub (freshVarBase pr.1 + leftArgs.length + rightArgs.length)
                              lookArgs (fun v hv => by
                                rw [hl, RuleLHS.toTerm]
                                exact Subterm.trans
                                  (strictSubterm_app_iff.mpr (Exists.intro (.app lookRoot lookArgs)
                                    (And.intro (by simp) (Subterm.refl _)))).toSubterm
                                  (strictSubterm_app_iff.mpr (Exists.intro v
                                    (And.intro hv (Subterm.refl _)))).toSubterm) hLk
                    | inr hR =>
                        exact hsub (freshVarBase pr.1 + leftArgs.length) rightArgs (fun u hu => by
                          rw [hl, RuleLHS.toTerm]
                          exact (strictSubterm_app_iff.mpr (Exists.intro u
                            (And.intro (List.mem_append_right _ hu) (Subterm.refl _)))).toSubterm) hR

/-- Arithmetic helper: `minOrd <= ord <= bound` implies `ord - minOrd < bound + 1 - minOrd`. -/
theorem sub_lt_succ_sub_of_le {minOrd ord bound : Nat}
    (h1 : minOrd <= ord) (h2 : ord <= bound) : ord - minOrd < bound + 1 - minOrd := by
  have hlt1 : ord < bound + 1 := Nat.lt_succ_of_le h2
  have hle1 : minOrd < bound + 1 := Nat.lt_of_le_of_lt h1 hlt1
  have hsub : (ord - minOrd) + minOrd < (bound + 1 - minOrd) + minOrd := by
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel (Nat.le_of_lt hle1)]; exact hlt1
  exact Nat.lt_of_add_lt_add_right hsub

/-- Construct the 1-or-2 normalized rules replacing original rule `sys.rules[idx]`. -/
def elimDeepVarRulesFor {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (idx : Fin sys.rules.length) :
    List (AOTPSRule (elimDeepVarOrdSym sys.sym sys.orderBound minOrd)
      (Sum P (Fin sys.rules.length))) :=
  let rl := sys.rules[idx]
  let hrl : Membership.mem sys.rules rl := List.getElem_mem idx.isLt
  let hwf := sys.rules_wf rl hrl
  match hl : rl.lhs, hr : rl.rhs with
  | .deep a leftArgs lookRoot lookArgs rightArgs, .var z =>
      let hzl : rl.lhs.toTerm.hasVar z := hwf.2.2.2.1 z (by rw [hr]; simp [Term.hasVar])
      let k : Fin (sys.orderBound + 1 - minOrd) :=
        Fin.mk (z.order - minOrd)
          (sub_lt_succ_sub_of_le (hminVar rl hrl z hzl) (hwf.2.2.2.2.1 z hzl))
      [ { src := .inl rl.src
          lhs := mapSymLHS Sum.inl (.deep a leftArgs lookRoot lookArgs rightArgs)
          dst := [.inr idx]
          rhs := .app (.inr k) [.var z] },
        { src := .inr idx
          lhs := .shallow (.inr k) [.var z]
          dst := rl.dst.map Sum.inl
          rhs := .var z } ]
  | _, _ =>
      [ { src := .inl rl.src
          lhs := mapSymLHS Sum.inl rl.lhs
          dst := rl.dst.map Sum.inl
          rhs := mapSymTerm Sum.inl rl.rhs } ]

/-- Helper: well-formedness, `NoDeepVarRhs`, and `IsFlat` preservation for `elimDeepVarRulesFor`. -/
private theorem elimDeepVarRulesFor_props {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (idx : Fin sys.rules.length) :
    forall rl' : AOTPSRule (elimDeepVarOrdSym sys.sym sys.orderBound minOrd)
      (Sum P (Fin sys.rules.length)),
      Membership.mem (elimDeepVarRulesFor sys minOrd hminVar idx) rl' ->
      rl'.WellFormed sys.orderBound /\
      (rl'.lhs.isDeep = true -> Not (Exists (fun z : OVar => rl'.rhs = .var z))) /\
      ((sys.rules[idx]).lhs.isFlat = true -> rl'.lhs.isFlat = true) := by
  intro rl' hrl'; let rl := sys.rules[idx]
  have hrl : Membership.mem sys.rules rl := List.getElem_mem idx.isLt
  have hwf := sys.rules_wf rl hrl
  have hunit : ({ src := (), lhs := rl.lhs, dst := [()], rhs := rl.rhs } :
      AOTPSRule sys.sym Unit).WellFormed sys.orderBound := hwf
  have hlifted := mapSymRule_wellFormed (sym' := elimDeepVarOrdSym sys.sym sys.orderBound minOrd)
    Sum.inl (fun _ => rfl) (fun _ => rfl) sys.orderBound rl.lhs rl.rhs hunit hwf.1
  dsimp only [elimDeepVarRulesFor] at hrl'; split at hrl'
  . next a leftArgs lookRoot lookArgs rightArgs z hl hr =>
      cases hrl' with
      | head =>
          have hrgVar : forall (s : ElimDeepVarSym Sigma sys.orderBound minOrd) (u : Term Sigma OVar),
              RelGround (mapSymTerm Sum.inl u) (.app s [.var z]) <-> RelGround u (.var z) := by
            intro s u; constructor
            . intro h x hxu hxz
              exact h x ((mapSymTerm_hasVar Sum.inl u x).mpr hxu) (by simpa [Term.hasVar] using hxz)
            . intro h x hxu hxz
              exact h x ((mapSymTerm_hasVar Sum.inl u x).mp hxu) (by simpa [Term.hasVar] using hxz)
          have hivVar : forall (s : ElimDeepVarSym Sigma sys.orderBound minOrd) (u : Term Sigma OVar),
              IsVarOrRelGround (mapSymTerm Sum.inl u) (.app s [.var z]) <->
              IsVarOrRelGround u (.var z) := by
            intro s u; constructor
            . intro h; cases h with
              | inl hv =>
                  match hv with
                  | Exists.intro x hx =>
                      cases u with
                      | var y => exact Or.inl (Exists.intro y rfl)
                      | app _ _ => rw [mapSymTerm_app] at hx; cases hx
              | inr hrg => exact Or.inr ((hrgVar s u).mp hrg)
            . intro h; cases h with
              | inl hv =>
                  match hv with
                  | Exists.intro x hx => subst hx; rw [mapSymTerm_var]; exact Or.inl (Exists.intro x rfl)
              | inr hrg => exact Or.inr ((hrgVar s u).mpr hrg)
          have hwfL : (sys.rules[idx]).WellFormed sys.orderBound := hwf
          unfold AOTPSRule.WellFormed at hwfL; rw [hl, hr] at hwfL
          have hwf1 := hlifted; dsimp only [rl] at hwf1; rw [hl] at hwf1
          refine And.intro ?_ (And.intro (fun _ hex => match hex with | Exists.intro _ h => by cases h)
            (fun hfl => by rw [mapSymLHS_isFlat, <- hl]; exact hfl))
          refine And.intro hwf1.1 (And.intro (Term.WellArity.app rfl (fun u hu => by
              rw [List.mem_singleton.mp hu]; exact Term.WellArity.var z))
            (And.intro hwf1.2.2.1 (And.intro (fun x hx => by
              simp only [Term.hasVar, Term.varList_app, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, Term.varList_var, List.mem_singleton] at hx
              rw [hx, mapSymLHS_toTerm, mapSymTerm_hasVar]
              exact hwfL.2.2.2.1 z (by simp [Term.hasVar]))
              (And.intro hwf1.2.2.2.2.1 (And.intro
                (fun u hu => by
                  rw [<- List.map_append] at hu
                  match List.mem_map.mp hu with
                  | Exists.intro v (And.intro hv heq) =>
                      subst heq; exact (hivVar _ v).mpr (hwfL.2.2.2.2.2.1 v hv))
                (And.intro (fun v hv => by
                  match List.mem_map.mp hv with
                  | Exists.intro w (And.intro hw heq) =>
                      subst heq; exact (hivVar _ w).mpr (hwfL.2.2.2.2.2.2.1 w hw))
                  (fun u hu hle => by
                    rw [<- List.map_append] at hu
                    match List.mem_map.mp hu with
                    | Exists.intro v (And.intro hv heq) =>
                        subst heq; rw [mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl)] at hle
                        exact (hrgVar _ v).mpr (hwfL.2.2.2.2.2.2.2 v hv hle))))))))
      | tail _ hrl'2 =>
          cases hrl'2 with
          | tail _ h0 => cases h0
          | head =>
              have hzl : rl.lhs.toTerm.hasVar z := hwf.2.2.2.1 z (by rw [hr]; simp [Term.hasVar])
              refine And.intro ?_ (And.intro (fun h => by cases h) (fun _ => rfl))
              refine And.intro (Term.WellArity.app rfl (fun u hu => by
                  rw [List.mem_singleton.mp hu]; exact Term.WellArity.var z))
                (And.intro (Term.WellArity.var z) (And.intro (by unfold IsLinearTerm; simp [RuleLHS.toTerm])
                  (And.intro (fun x hx => by
                    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
                    rw [hx]; simp [RuleLHS.toTerm, Term.hasVar])
                    (And.intro (fun x hx => by
                      simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton] at hx
                      rw [hx]; exact hwf.2.2.2.2.1 z hzl)
                      (fun u hu => by rw [List.mem_singleton.mp hu]; exact Or.inl (Exists.intro z rfl))))))
  . next hnot =>
      rw [List.mem_singleton.mp hrl']
      refine And.intro hlifted (And.intro ?_ (fun hfl => by rw [mapSymLHS_isFlat]; exact hfl))
      intro hdeep hex; match hex with
      | Exists.intro z hzr =>
          cases hl : rl.lhs with
          | shallow _ _ => rw [hl] at hdeep; cases hdeep
          | deep a leftArgs lookRoot lookArgs rightArgs =>
              cases hr : rl.rhs with
              | app _ _ => rw [hr] at hzr; cases hzr
              | var w => exact hnot a leftArgs lookRoot lookArgs rightArgs w hl hr

/-- Deep-variable-normalized AOTPS `elimDeepVarSys` (`App. E Step 2`). -/
def elimDeepVarSys {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order) :
    AOTPS (ElimDeepVarSym Sigma sys.orderBound minOrd) (Sum P (Fin sys.rules.length)) where
  orderBound := sys.orderBound
  sym := elimDeepVarOrdSym sys.sym sys.orderBound minOrd
  sym_order_le := fun s => by
    cases s with
    | inl a => exact sys.sym_order_le a
    | inr k => dsimp only [elimDeepVarOrdSym]; exact Nat.le_of_lt_succ (Nat.lt_sub_iff_add_lt.mp k.isLt)
  rules := (finPosList sys.rules.length).flatMap (elimDeepVarRulesFor sys minOrd hminVar)
  rules_wf := fun rl' hrl' => by
    match List.mem_flatMap.mp hrl' with
    | Exists.intro idx (And.intro _ hmem) =>
        exact (elimDeepVarRulesFor_props sys minOrd hminVar idx rl' hmem).1

/-- `elimDeepVarSys` satisfies `NoDeepVarRhs`. -/
theorem elimDeepVarSys_noDeepVarRhs {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order) :
    NoDeepVarRhs (elimDeepVarSys sys minOrd hminVar) := by
  intro rl' hrl' hdeep
  match List.mem_flatMap.mp hrl' with
  | Exists.intro idx (And.intro _ hmem) =>
      exact (elimDeepVarRulesFor_props sys minOrd hminVar idx rl' hmem).2.1 hdeep

/-- `elimDeepVarSys` preserves `IsFlat`. -/
theorem elimDeepVarSys_isFlat {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (hflat : IsFlat sys) :
    IsFlat (elimDeepVarSys sys minOrd hminVar) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro idx (And.intro _ hmem) =>
      exact (elimDeepVarRulesFor_props sys minOrd hminVar idx rl' hmem).2.2
        (hflat _ (List.getElem_mem idx.isLt))

/-- `elimDeepVarSys` preserves `IsNonDet`. -/
theorem elimDeepVarSys_isNonDet {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (hnd : IsNonDet sys) :
    IsNonDet (elimDeepVarSys sys minOrd hminVar) := by
  intro rl' hrl'
  match List.mem_flatMap.mp hrl' with
  | Exists.intro idx (And.intro _ hmem) =>
      dsimp only [elimDeepVarRulesFor] at hmem; split at hmem
      . cases hmem with
        | head => rfl
        | tail _ hmem2 =>
            cases hmem2 with
            | head => rw [list_map_length]; exact hnd _ (List.getElem_mem idx.isLt)
            | tail _ h0 => cases h0
      . rw [List.mem_singleton.mp hmem]; rw [list_map_length]; exact hnd _ (List.getElem_mem idx.isLt)

/-- `elimDeepVarSys` preserves symbol order lower bound `minOrd`. -/
theorem elimDeepVarSys_ord_min {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (hminSym : forall a : Sigma, minOrd <= sys.sym.ord a) :
    forall s : ElimDeepVarSym Sigma sys.orderBound minOrd,
      minOrd <= (elimDeepVarSys sys minOrd hminVar).sym.ord s := by
  intro s; cases s with | inl a => exact hminSym a | inr _ => exact Nat.le_add_left _ _

/-- `elimDeepVarSys` preserves LHS variable order lower bound `minOrd`. -/
theorem elimDeepVarSys_var_min {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order) :
    forall rl', Membership.mem (elimDeepVarSys sys minOrd hminVar).rules rl' ->
      forall x, rl'.lhs.toTerm.hasVar x -> minOrd <= x.order := by
  intro rl' hrl' x hx
  match List.mem_flatMap.mp hrl' with
  | Exists.intro idx (And.intro _ hmem) =>
      dsimp only [elimDeepVarRulesFor] at hmem; split at hmem
      . next a leftArgs lookRoot lookArgs rightArgs z hl hr =>
          cases hmem with
          | head =>
              rw [mapSymLHS_toTerm, mapSymTerm_hasVar, <- hl] at hx
              exact hminVar _ (List.getElem_mem idx.isLt) x hx
          | tail _ hmem2 =>
              cases hmem2 with
              | tail _ h0 => cases h0
              | head =>
                  simp only [RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil, Term.varList_var, List.mem_singleton] at hx
                  rw [hx]
                  exact hminVar _ (List.getElem_mem idx.isLt) z
                    ((sys.rules_wf _ (List.getElem_mem idx.isLt)).2.2.2.1 z
                      (by
                        have hr' : (sys.rules[idx.1]'idx.isLt).rhs = .var z := hr
                        rw [hr']; simp [Term.hasVar]))
      . rw [List.mem_singleton.mp hmem] at hx; rw [mapSymLHS_toTerm, mapSymTerm_hasVar] at hx
        exact hminVar _ (List.getElem_mem idx.isLt) x hx

/-- Lift an original configuration `(p, t)` into `elimDeepVarSys`. -/
def encElimDeepVarCfg {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (c : AOTPSConfig sys.sym P) :
    AOTPSConfig (elimDeepVarSys sys minOrd hminVar).sym (Sum P (Fin sys.rules.length)) :=
  (.inl c.1, liftSymGTree Sum.inl (fun _ => rfl) c.2)

/-- Helper: wrapper `GTree` around `liftSymGTree Sum.inl rfl t` using symbol `.inr k`. -/
private def wrapGTree {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (k : Fin (sys.orderBound + 1 - minOrd)) (t : GTree sys.sym) :
    GTree (elimDeepVarSys sys minOrd hminVar).sym where
  term := .app (.inr k) [(liftSymGTree Sum.inl (fun _ => rfl) t).term]
  wellArity := Term.WellArity.app rfl (fun u hu => by
    rw [List.mem_singleton.mp hu]; exact (liftSymGTree Sum.inl (fun _ => rfl) t).wellArity)
  ground := by
    unfold Term.Ground; rw [Term.varList_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (liftSymGTree Sum.inl (fun _ => rfl) t).ground

/-- Forward `IndPreStar` simulation from `sys` to `elimDeepVarSys`. -/
private theorem elimDeepVar_indPreStar_fwd {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {c : AOTPSConfig sys.sym P},
      IndPreStar sys target c ->
      IndPreStar (elimDeepVarSys sys minOrd hminVar)
        (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys minOrd hminVar d /\ target d))
        (encElimDeepVarCfg sys minOrd hminVar c) := by
  intro c hc; induction hc with
  | @base c0 ht0 => exact IndPreStar.base (Exists.intro c0 (And.intro rfl ht0))
  | @step c0 U0 hstep _ ih =>
      match hstep with
      | Exists.intro rl (And.intro hrl (And.intro hsrc
          (Exists.intro sigma (And.intro hgs (And.intro hterm
            (Exists.intro u (And.intro huTerm hU))))))) =>
          match List.mem_iff_getElem.mp hrl with
          | Exists.intro idxNum (Exists.intro hidxLt hrlAt) =>
              let idx : Fin sys.rules.length := Fin.mk idxNum hidxLt
              let sigma' : Subst (ElimDeepVarSym Sigma sys.orderBound minOrd) OVar :=
                fun x => mapSymTerm Sum.inl (sigma x)
              have hgs' : GroundSubstOn (elimDeepVarSys sys minOrd hminVar).sym
                  (mapSymTerm (Sigma' := ElimDeepVarSym Sigma sys.orderBound minOrd)
                    Sum.inl rl.lhs.toTerm).hasVar sigma' := by
                intro x hx; have h1 := hgs x ((mapSymTerm_hasVar Sum.inl rl.lhs.toTerm x).mp hx)
                exact And.intro (mapSymTerm_wellArity (f := Sum.inl) (fun _ => rfl) _ h1.1)
                  (And.intro ((mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl) (sigma x)).trans h1.2.1)
                    (mapSymTerm_ground Sum.inl h1.2.2))
              have hterm' : (encElimDeepVarCfg sys minOrd hminVar c0).2.term =
                  (mapSymLHS Sum.inl rl.lhs).toTerm.subst sigma' := by
                dsimp only [encElimDeepVarCfg, liftSymGTree]
                rw [hterm, mapSymLHS_toTerm, mapSymTerm_subst Sum.inl sigma]
              have hwf := sys.rules_wf rl hrl
              have doDirect : (forall hnot : Not (Exists fun a => Exists fun la => Exists fun lk =>
                  Exists fun lka => Exists fun ra => Exists fun z =>
                    rl.lhs = .deep a la lk lka ra /\ rl.rhs = .var z),
                  IndPreStar (elimDeepVarSys sys minOrd hminVar)
                    (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys minOrd hminVar d /\ target d))
                    (encElimDeepVarCfg sys minOrd hminVar c0)) := by
                intro hnot
                let rl' : AOTPSRule (elimDeepVarSys sys minOrd hminVar).sym
                    (Sum P (Fin sys.rules.length)) :=
                  { src := .inl rl.src, lhs := mapSymLHS Sum.inl rl.lhs,
                    dst := rl.dst.map Sum.inl, rhs := mapSymTerm Sum.inl rl.rhs }
                have hrl'Mem : Membership.mem (elimDeepVarSys sys minOrd hminVar).rules rl' := by
                  refine List.mem_flatMap.mpr (Exists.intro idx (And.intro (mem_finPosList idx) ?_))
                  dsimp only [elimDeepVarRulesFor]; split
                  . next a la lk lka ra z hl2 hr2 =>
                      have hEq : sys.rules[idx] = rl := hrlAt
                      exact False.elim (hnot (Exists.intro a (Exists.intro la (Exists.intro lk
                        (Exists.intro lka (Exists.intro ra (Exists.intro z
                          (And.intro ((congrArg AOTPSRule.lhs hEq).symm.trans hl2)
                            ((congrArg AOTPSRule.rhs hEq).symm.trans hr2)))))))))
                  . have hEq : sys.rules[idx] = rl := hrlAt
                    dsimp only [rl']; rw [hEq]; exact List.Mem.head _
                have hu' : (liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                    Sum.inl (fun _ => rfl) u).term = rl'.rhs.subst sigma' := by
                  dsimp only [liftSymGTree, rl']; rw [huTerm, mapSymTerm_subst Sum.inl sigma]
                have hstep' : StepCfg (elimDeepVarSys sys minOrd hminVar)
                    (encElimDeepVarCfg sys minOrd hminVar c0)
                    (rl'.dst.map (fun q => (q, liftSymGTree Sum.inl (fun _ => rfl) u))) :=
                  Exists.intro rl' (And.intro hrl'Mem (And.intro (congrArg Sum.inl hsrc)
                    (Exists.intro sigma' (And.intro (by rw [mapSymLHS_toTerm]; exact hgs')
                      (And.intro hterm' (Exists.intro _ (And.intro hu' rfl)))))))
                refine IndPreStar.step hstep' (fun v hv => ?_)
                match List.mem_map.mp hv with
                | Exists.intro q' (And.intro hq' hveq) =>
                    subst hveq; match List.mem_map.mp hq' with
                    | Exists.intro q (And.intro hq hqEq) =>
                        subst hqEq
                        exact ih (q, u) (by rw [hU]; exact List.mem_map.mpr (Exists.intro q (And.intro hq rfl)))
              cases hl : rl.lhs with
              | shallow _ _ =>
                  exact doDirect (fun hex => by
                    match hex with
                    | Exists.intro _ (Exists.intro _ (Exists.intro _
                        (Exists.intro _ (Exists.intro _ (Exists.intro _ h))))) =>
                        rw [hl] at h; cases h.1)
              | deep a leftArgs lookRoot lookArgs rightArgs =>
                  cases hr : rl.rhs with
                  | app _ _ =>
                      exact doDirect (fun hex => by
                        match hex with
                        | Exists.intro _ (Exists.intro _ (Exists.intro _
                            (Exists.intro _ (Exists.intro _ (Exists.intro _ h))))) =>
                            rw [hr] at h; cases h.2)
                  | var z =>
                      have hzl : rl.lhs.toTerm.hasVar z :=
                        hwf.2.2.2.1 z (by rw [hr]; simp [Term.hasVar])
                      let k : Fin (sys.orderBound + 1 - minOrd) :=
                        Fin.mk (z.order - minOrd)
                          (sub_lt_succ_sub_of_le (hminVar rl hrl z hzl) (hwf.2.2.2.2.1 z hzl))
                      let rl1 : AOTPSRule (elimDeepVarSys sys minOrd hminVar).sym
                          (Sum P (Fin sys.rules.length)) :=
                        { src := .inl rl.src
                          lhs := mapSymLHS Sum.inl (.deep a leftArgs lookRoot lookArgs rightArgs)
                          dst := [.inr idx], rhs := .app (.inr k) [.var z] }
                      let rl2 : AOTPSRule (elimDeepVarSys sys minOrd hminVar).sym
                          (Sum P (Fin sys.rules.length)) :=
                        { src := .inr idx, lhs := .shallow (.inr k) [.var z],
                          dst := rl.dst.map Sum.inl, rhs := .var z }
                      have hmem12 : Membership.mem (elimDeepVarRulesFor sys minOrd hminVar idx) rl1 /\
                          Membership.mem (elimDeepVarRulesFor sys minOrd hminVar idx) rl2 := by
                        dsimp only [elimDeepVarRulesFor]; split
                        . next _ _ _ _ _ _ hl2 hr2 =>
                            have hEq : sys.rules[idx] = rl := hrlAt
                            rw [hEq, hl] at hl2; rw [hEq, hr] at hr2; cases hl2; cases hr2
                            dsimp only [rl1, rl2]; rw [<- hEq]
                            exact And.intro (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))
                        . next hnot => exact False.elim (hnot a leftArgs lookRoot lookArgs rightArgs z
                              ((congrArg AOTPSRule.lhs hrlAt).trans hl)
                              ((congrArg AOTPSRule.rhs hrlAt).trans hr))
                      have hrl1Mem : Membership.mem (elimDeepVarSys sys minOrd hminVar).rules rl1 :=
                        List.mem_flatMap.mpr (Exists.intro idx (And.intro (mem_finPosList idx) hmem12.1))
                      have hrl2Mem : Membership.mem (elimDeepVarSys sys minOrd hminVar).rules rl2 :=
                        List.mem_flatMap.mpr (Exists.intro idx (And.intro (mem_finPosList idx) hmem12.2))
                      let w := wrapGTree sys minOrd hminVar k u
                      have hwTerm : w.term = rl1.rhs.subst sigma' := by
                        dsimp only [w, wrapGTree, liftSymGTree, rl1]
                        rw [huTerm, hr, Term.subst_app, List.map_cons, List.map_nil,
                          Term.subst_var, Term.subst_var]
                      have hstep1 : StepCfg (elimDeepVarSys sys minOrd hminVar)
                          (encElimDeepVarCfg sys minOrd hminVar c0) [(.inr idx, w)] :=
                        Exists.intro rl1 (And.intro hrl1Mem (And.intro (congrArg Sum.inl hsrc)
                          (Exists.intro sigma' (And.intro (by
                            dsimp only [rl1]; rw [mapSymLHS_toTerm, <- hl]; exact hgs')
                            (And.intro (by dsimp only [rl1]; rw [<- hl]; exact hterm')
                              (Exists.intro w (And.intro hwTerm rfl)))))))
                      let sigma2 : Subst (ElimDeepVarSym Sigma sys.orderBound minOrd) OVar :=
                        fun _ => (liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                          Sum.inl (fun _ => rfl) u).term
                      have hgs2 : GroundSubstOn (elimDeepVarSys sys minOrd hminVar).sym
                          rl2.lhs.toTerm.hasVar sigma2 := by
                        intro x hx
                        have hxu : (liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                            Sum.inl (fun _ => rfl) u).term = mapSymTerm Sum.inl (sigma z) := by
                          dsimp only [liftSymGTree]; rw [huTerm, hr, Term.subst_var]
                        have h1 := hgs z hzl
                        have hxEq : x = z := by
                          simp only [rl2, RuleLHS.toTerm, Term.hasVar, Term.varList_app,
                            List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_var,
                            List.mem_singleton] at hx; exact hx
                        subst hxEq; dsimp only [sigma2]
                        refine And.intro (liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                            Sum.inl (fun _ => rfl) u).wellArity
                          (And.intro ?_ (liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                            Sum.inl (fun _ => rfl) u).ground)
                        rw [hxu, mapSymTerm_termOrder (f := Sum.inl) (fun _ => rfl)]; exact h1.2.1
                      have hstep2 : StepCfg (elimDeepVarSys sys minOrd hminVar) (.inr idx, w)
                          (rl2.dst.map (fun q =>
                            (q, liftSymGTree (sym' := (elimDeepVarSys sys minOrd hminVar).sym)
                              Sum.inl (fun _ => rfl) u))) :=
                        Exists.intro rl2 (And.intro hrl2Mem (And.intro rfl (Exists.intro sigma2
                          (And.intro hgs2 (And.intro (by
                            dsimp only [w, wrapGTree, rl2, RuleLHS.toTerm]
                            rw [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var])
                            (Exists.intro _ (And.intro (by
                              dsimp only [rl2]; rw [Term.subst_var]) rfl)))))))
                      refine IndPreStar.step hstep1 (fun v1 hv1 => ?_)
                      rw [List.mem_singleton.mp hv1]
                      refine IndPreStar.step hstep2 (fun v2 hv2 => ?_)
                      match List.mem_map.mp hv2 with
                      | Exists.intro q' (And.intro hq' hv2Eq) =>
                          subst hv2Eq; match List.mem_map.mp hq' with
                          | Exists.intro q (And.intro hq hqEq) =>
                              subst hqEq
                              exact ih (q, u) (by rw [hU]; exact List.mem_map.mpr (Exists.intro q (And.intro hq rfl)))

/-- Backward `IndPreStar` simulation from `elimDeepVarSys` back to `sys`. -/
private theorem elimDeepVar_indPreStar_bwd {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (target : AOTPSConfig sys.sym P -> Prop) :
    forall {c' : AOTPSConfig (elimDeepVarSys sys minOrd hminVar).sym (Sum P (Fin sys.rules.length))},
      IndPreStar (elimDeepVarSys sys minOrd hminVar)
        (fun x => Exists (fun d => x = encElimDeepVarCfg sys minOrd hminVar d /\ target d)) c' ->
      (forall p (t : GTree sys.sym),
        c' = encElimDeepVarCfg sys minOrd hminVar (p, t) -> IndPreStar sys target (p, t)) /\
      (forall (idx : Fin sys.rules.length) (k : Fin (sys.orderBound + 1 - minOrd))
          (t : GTree sys.sym),
        c' = (.inr idx, wrapGTree sys minOrd hminVar k t) ->
        forall q : P, Membership.mem (sys.rules[idx]).dst q -> IndPreStar sys target (q, t)) := by
  intro c' hc'; induction hc' with
  | @base c0 hc0 =>
      match hc0 with
      | Exists.intro d (And.intro hd htd) =>
          refine And.intro (fun p t hpt => ?_) (fun idx k t hwrap => ?_)
          . have heq : d = (p, t) := by
              have h1 := hd.symm.trans hpt
              exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h1))
                (liftSymGTree_inj (fun _ _ h => Sum.inl.inj h) (fun _ => rfl) (congrArg Prod.snd h1))
            subst heq; exact IndPreStar.base htd
          . cases (congrArg Prod.fst (hd.symm.trans hwrap))
  | @step c0 U' hstep _ ih =>
      refine And.intro (fun p t hpt => ?_) (fun idx k t hwrap => ?_)
      . subst hpt
        match hstep with
        | Exists.intro rl' (And.intro hrl' (And.intro hsrc
            (Exists.intro sigma' (And.intro hgs' (And.intro hterm'
              (Exists.intro u' (And.intro hu' hU'))))))) =>
            match List.mem_flatMap.mp hrl' with
            | Exists.intro idx (And.intro _ hmem) =>
                let rl := sys.rules[idx]
                have hrl : Membership.mem sys.rules rl := List.getElem_mem idx.isLt
                have hwf := sys.rules_wf rl hrl
                dsimp only [elimDeepVarRulesFor] at hmem; split at hmem
                . next a leftArgs lookRoot lookArgs rightArgs z hl hr =>
                    cases hmem with
                    | tail _ hmem2 =>
                        cases hmem2 with
                        | head => cases hsrc
                        | tail _ h0 => cases h0
                    | head =>
                        dsimp only at hsrc hgs' hterm' hu' hU'
                        have hsrcP : rl.src = p := Sum.inl.inj hsrc
                        simp only [mapSymLHS_toTerm, mapSymTerm_hasVar] at hgs'
                        rw [<- hl] at hgs'
                        rw [mapSymLHS_toTerm, <- hl] at hterm'
                        have hun := unlift_subst_from_inl (fun _ => rfl) (fun _ => rfl)
                          rl.lhs.toTerm t hgs' hterm'
                        have hzl : rl.lhs.toTerm.hasVar z :=
                          hwf.2.2.2.1 z (by rw [hr]; simp [Term.hasVar])
                        let sigma := fun x => unliftInlTerm (sigma' x)
                        have hsz : sigma' z = mapSymTerm Sum.inl (sigma z) := hun.2.2 z hzl
                        have huWa : (rl.rhs.subst sigma).WellArity sys.sym.rank :=
                          Term.subst_wellArity hwf.2.1 (fun x hx => (hun.1 x (hwf.2.2.2.1 x hx)).1)
                        have huG : (rl.rhs.subst sigma).Ground :=
                          Term.ground_subst (fun x hx => (hun.1 x (hwf.2.2.2.1 x hx)).2.2)
                        let u : GTree sys.sym :=
                          { term := rl.rhs.subst sigma, wellArity := huWa, ground := huG }
                        have hu'Eq : u' = wrapGTree sys minOrd hminVar
                            (Fin.mk (z.order - minOrd)
                              (sub_lt_succ_sub_of_le (hminVar rl hrl z hzl) (hwf.2.2.2.2.1 z hzl)))
                            u := by
                          apply GTree.ext; rw [hu']
                          simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var,
                            wrapGTree, liftSymGTree]
                          have hsEq : sigma' z = mapSymTerm Sum.inl u.term := by
                            dsimp only [u, rl]; rw [hr, Term.subst_var, hsz]
                          exact congrArg (fun t =>
                            Term.app (Sum.inr (Fin.mk (z.order - minOrd)
                              (sub_lt_succ_sub_of_le (hminVar rl hrl z hzl)
                                (hwf.2.2.2.2.1 z hzl)))) [t]) hsEq
                        have hstep0 : StepCfg sys (p, t) (rl.dst.map (fun q => (q, u))) :=
                          Exists.intro rl (And.intro hrl (And.intro hsrcP (Exists.intro sigma
                            (And.intro hun.1 (And.intro hun.2.1 (Exists.intro u (And.intro rfl rfl)))))))
                        refine IndPreStar.step hstep0 (fun v hv => ?_)
                        match List.mem_map.mp hv with
                        | Exists.intro q (And.intro hq hveq) =>
                            subst hveq
                            exact (ih (.inr idx, u') (by
                              rw [hU']; exact List.mem_singleton.mpr rfl)).2 idx _ u
                              (congrArg (Prod.mk (Sum.inr idx)) hu'Eq) q hq
                . rw [List.mem_singleton.mp hmem] at hsrc hgs' hterm' hu' hU'
                  dsimp only at hsrc hgs' hterm' hu' hU'
                  have hsrcP : rl.src = p := Sum.inl.inj hsrc
                  simp only [mapSymLHS_toTerm, mapSymTerm_hasVar] at hgs'
                  rw [mapSymLHS_toTerm] at hterm'
                  have hun := unlift_subst_from_inl (fun _ => rfl) (fun _ => rfl)
                    rl.lhs.toTerm t hgs' hterm'
                  let sigma := fun x => unliftInlTerm (sigma' x)
                  have huWa : (rl.rhs.subst sigma).WellArity sys.sym.rank :=
                    Term.subst_wellArity hwf.2.1 (fun x hx => (hun.1 x (hwf.2.2.2.1 x hx)).1)
                  have huG : (rl.rhs.subst sigma).Ground :=
                    Term.ground_subst (fun x hx => (hun.1 x (hwf.2.2.2.1 x hx)).2.2)
                  let u : GTree sys.sym :=
                    { term := rl.rhs.subst sigma, wellArity := huWa, ground := huG }
                  have hu'Eq : u' = liftSymGTree Sum.inl (fun _ => rfl) u := by
                    apply GTree.ext; rw [hu']; dsimp only [liftSymGTree, u]
                    rw [<- mapSymTerm_subst Sum.inl sigma rl.rhs]
                    refine Term.subst_congr (fun x hx =>
                      hun.2.2 x (hwf.2.2.2.1 x ((mapSymTerm_hasVar Sum.inl rl.rhs x).mp hx)))
                  have hstep0 : StepCfg sys (p, t) (rl.dst.map (fun q => (q, u))) :=
                    Exists.intro rl (And.intro hrl (And.intro hsrcP (Exists.intro sigma
                      (And.intro hun.1 (And.intro hun.2.1 (Exists.intro u (And.intro rfl rfl)))))))
                  refine IndPreStar.step hstep0 (fun v hv => ?_)
                  match List.mem_map.mp hv with
                  | Exists.intro q (And.intro hq hveq) =>
                      subst hveq
                      have hmemU' : Membership.mem U' (encElimDeepVarCfg sys minOrd hminVar (q, u)) := by
                        rw [hU', hu'Eq]
                        exact List.mem_map.mpr (Exists.intro (.inl q)
                          (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq rfl))) rfl))
                      exact (ih _ hmemU').1 q u rfl
      . subst hwrap; intro q hq
        match hstep with
        | Exists.intro rl' (And.intro hrl' (And.intro hsrc
            (Exists.intro sigma' (And.intro _ (And.intro hterm'
              (Exists.intro u' (And.intro hu' hU'))))))) =>
            match List.mem_flatMap.mp hrl' with
            | Exists.intro idx' (And.intro _ hmem) =>
                dsimp only [elimDeepVarRulesFor] at hmem; split at hmem
                . cases hmem with
                  | head => cases hsrc
                  | tail _ hmem2 =>
                      cases hmem2 with
                      | tail _ h0 => cases h0
                      | head =>
                          next z _ _ =>
                          dsimp only at hsrc hterm' hu' hU'
                          have hidxEq : idx' = idx := Sum.inr.inj hsrc
                          subst hidxEq
                          dsimp only [wrapGTree, RuleLHS.toTerm] at hterm'
                          rw [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var,
                            Term.app.injEq, List.cons.injEq] at hterm'
                          have hu'Eq : u' = liftSymGTree Sum.inl (fun _ => rfl) t := by
                            apply GTree.ext; rw [hu', Term.subst_var]; exact hterm'.2.1.symm
                          have hmemU' : Membership.mem U'
                              (encElimDeepVarCfg sys minOrd hminVar (q, t)) := by
                            rw [hU', hu'Eq]
                            exact List.mem_map.mpr (Exists.intro (.inl q)
                              (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq rfl))) rfl))
                          exact (ih _ hmemU').1 q t rfl
                . rw [List.mem_singleton.mp hmem] at hsrc; cases hsrc

/-- Exact `PreStar` reachability equivalence between `sys` and `elimDeepVarSys`. -/
theorem elimDeepVarSys_preStar_iff {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
    (hminVar : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
    (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym) :
    PreStar (elimDeepVarSys sys minOrd hminVar)
      (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys minOrd hminVar d /\ target d))
      (encElimDeepVarCfg sys minOrd hminVar (p, t)) <->
    PreStar sys target (p, t) :=
  Iff.intro
    (fun h => preStar_iff_indPreStar.mpr
      ((elimDeepVar_indPreStar_bwd sys minOrd hminVar target (preStar_iff_indPreStar.mp h)).1 p t rfl))
    (fun h => preStar_iff_indPreStar.mpr
      (elimDeepVar_indPreStar_fwd sys minOrd hminVar target (preStar_iff_indPreStar.mp h)))

end PNP.ClementePSW15
