/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17Fig3AndLinearModule

/-!
# Product Counting Module (Kop & Simonsen 2017, Lemma 4.4 / Figure 4)

Self-contained core Lean 4 formalization of the shared boolean-dispatch equivalence helper
and the multiplicative product counting module combinator from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Boolean Dispatch Helper (`appEquiv_of_ext_bool_rule`):**
   - Signature-lifted two-branch boolean-pattern observational equivalence over `mkVars` spines.
2. **Product Counting Module (`prodCountingModule`, Lemma 4.4 / Figure 4):**
   - Multiplicative `(fun n => M1.P n * M2.P n)`-counting module preserving order bounds,
     including the `(0, 0)` predecessor zero-guard (preventing underflow wraparound to
     `(0, M2.P |cs| - 1)`), the `cs` argument on `zero_2`, and clean `seed_2 cs` calls.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 0: Shared Dispatch Helpers -/

/-- Embedded boolean-dispatch `AppEquiv` step for a two-branch rule with `mkVars` prefix/suffix. -/
theorem appEquiv_of_ext_bool_rule {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {sigBig : Sig} (emb : SigLift (mkBaseSig D dType) sigBig) {RBig : RuleSet sigBig}
    {f : D} {preTys postTys : List (SType BaseSort)} (bv : Bool)
    {rlM rlO : Rule (mkBaseSig D dType)}
    (hlhsM : rlM.lhs = Term.mkApps (.sym (BaseSym.defn f))
      ((mkVars 0 preTys).map Term.var ++
        .sym (BaseSym.ctor (if bv then BaseCtor.cTrue else BaseCtor.cFalse)) ::
          (mkVars preTys.length postTys).map Term.var))
    (hlhsO : rlO.lhs = Term.mkApps (.sym (BaseSym.defn f))
      ((mkVars 0 preTys).map Term.var ++
        .sym (BaseSym.ctor (if bv then BaseCtor.cFalse else BaseCtor.cTrue)) ::
          (mkVars preTys.length postTys).map Term.var))
    (hmemM : RBig (emb.mapRule rlM))
    (hvarsM : forall v, Membership.mem rlM.rhs.vars v -> Membership.mem rlM.lhs.vars v)
    (huniq : forall pats' rhs',
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) pats') rhs') ->
      (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) pats' = emb.mapTerm rlM.lhs /\
        rhs' = emb.mapTerm rlM.rhs) \/
      (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) pats' = emb.mapTerm rlO.lhs /\
        rhs' = emb.mapTerm rlO.rhs))
    {preArgs postArgs : List (Term sigBig)} {bTerm : Term sigBig}
    (hpreLen : preArgs.length = preTys.length) (hpostLen : postArgs.length = postTys.length)
    (hpreTy : forall i (hi : i < preTys.length),
      HasType (preArgs[i]'(by rw [hpreLen]; exact hi)) (emb.mapType (preTys[i]'hi)))
    (hpostTy : forall i (hi : i < postTys.length),
      HasType (postArgs[i]'(by rw [hpostLen]; exact hi)) (emb.mapType (postTys[i]'hi)))
    (hb : EvalOnly RBig bTerm (emb.mapTerm (boolTermBase (dType := dType) bv))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) (preArgs ++ bTerm :: postArgs))
      ((emb.mapTerm rlM.rhs).subst
        (substOfPairs (((mkVars 0 (preTys ++ postTys)).map emb.mapVar).zip (preArgs ++ postArgs)))) := by
  let preVs := mkVars 0 preTys
  let postVs := mkVars preTys.length postTys
  let allVs := mkVars 0 (preTys ++ postTys)
  have hsplitVs : allVs = preVs ++ postVs := by
    change mkVars 0 (preTys ++ postTys) = mkVars 0 preTys ++ mkVars preTys.length postTys
    rw [mkVars_append, Nat.zero_add]
  let preVsB := preVs.map emb.mapVar
  let postVsB := postVs.map emb.mapVar
  let allVsB := allVs.map emb.mapVar
  have hndB : NoDup allVsB := noDup_map_of_inj (fun _ _ h => emb.mapVar_inj h) (noDup_mkVars 0 _)
  have hlenAll : (preArgs ++ postArgs).length = allVsB.length := by
    simp [allVsB, allVs, mkVars_length, hpreLen, hpostLen]
  let g := substOfPairs (allVsB.zip (preArgs ++ postArgs))
  have hg : TypedSubst g := by
    refine typedSubst_substOfPairs (fun p hp => ?_)
    match List.mem_iff_getElem.mp hp with
    | Exists.intro idx (Exists.intro hidx ep) =>
      have hi : idx < (preTys ++ postTys).length := by
        rw [List.length_zip, hlenAll, Nat.min_self, List.length_map, mkVars_length] at hidx; exact hidx
      rw [<- ep, List.getElem_zip]
      simp only [allVsB, List.getElem_map, allVs]
      have hsnd : ((mkVars 0 (preTys ++ postTys))[idx]'(by rw [mkVars_length]; exact hi)).2 =
          (preTys ++ postTys)[idx]'hi :=
        congrArg Prod.snd (getElem_mkVars 0 (preTys ++ postTys) idx (by rw [mkVars_length]; exact hi))
      change HasType ((preArgs ++ postArgs)[idx]'_)
        (emb.mapType ((mkVars 0 (preTys ++ postTys))[idx]'(by rw [mkVars_length]; exact hi)).2)
      rw [hsnd]
      by_cases hlt : idx < preTys.length
      . rw [List.getElem_append_left (by rw [hpreLen]; exact hlt), List.getElem_append_left hlt]
        exact hpreTy idx hlt
      . have hge := Nat.le_of_not_lt hlt
        have hj : idx - preTys.length < postTys.length := by
          rw [List.length_append] at hi; exact Nat.sub_lt_left_of_lt_add hge hi
        have hlenEq : (preArgs ++ postArgs).length = (preTys ++ postTys).length := by
          simp only [List.length_append, hpreLen, hpostLen]
        have h1 : (preArgs ++ postArgs)[idx]'(by rw [hlenEq]; exact hi) =
            postArgs[idx - preTys.length]'(by rw [hpostLen]; exact hj) := by
          rw [List.getElem_append_right (by rw [hpreLen]; exact hge)]; simp only [hpreLen]
        rw [h1, List.getElem_append_right hge]
        exact hpostTy (idx - preTys.length) hj
  have hmapAll : allVsB.map g = preArgs ++ postArgs := map_substOfPairs_zip hndB hlenAll
  have hsplitB : allVsB = preVsB ++ postVsB := by simp only [allVsB, hsplitVs, List.map_append]; rfl
  rw [hsplitB, List.map_append] at hmapAll
  have hpair := List.append_inj hmapAll (by simp [preVsB, preVs, mkVars_length, hpreLen])
  let cMatch : BaseCtor := if bv then .cTrue else .cFalse
  let cOther : BaseCtor := if bv then .cFalse else .cTrue
  have hne : Not (emb.mapSym (BaseSym.ctor cMatch) = emb.mapSym (BaseSym.ctor cOther)) := fun h => by
    have h0 := emb.mapSym_inj _ _ h
    dsimp only [cMatch, cOther] at h0
    cases bv <;> cases h0
  have hlhsMB : emb.mapTerm rlM.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn f)))
      (preVsB.map Term.var ++ .sym (emb.mapSym (BaseSym.ctor cMatch)) :: postVsB.map Term.var) := by
    rw [hlhsM, emb.mapTerm_mkApps, List.map_append, List.map_cons, List.map_map, List.map_map]
    simp only [SigLift.mapTerm, preVsB, postVsB, preVs, postVs, cMatch, List.map_map, Function.comp_def]
  have hlhsOB : emb.mapTerm rlO.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn f)))
      (preVsB.map Term.var ++ .sym (emb.mapSym (BaseSym.ctor cOther)) :: postVsB.map Term.var) := by
    rw [hlhsO, emb.mapTerm_mkApps, List.map_append, List.map_cons, List.map_map, List.map_map]
    simp only [SigLift.mapTerm, preVsB, postVsB, preVs, postVs, cOther, List.map_map, Function.comp_def]
  have hmemMB : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f)))
      (preVsB.map Term.var ++ .sym (emb.mapSym (BaseSym.ctor cMatch)) :: postVsB.map Term.var))
      (emb.mapTerm rlM.rhs)) := by
    unfold SigLift.mapRule at hmemM; rw [hlhsMB] at hmemM; exact hmemM
  have hstep := appEquiv_of_bool_rule (R := RBig) (f := emb.mapSym (BaseSym.defn f))
    (cMatch := emb.mapSym (BaseSym.ctor cMatch)) (cOther := emb.mapSym (BaseSym.ctor cOther))
    (sBool := emb.mapSort .bool) (preVs := preVsB) (postVs := postVsB)
    (rhsM := emb.mapTerm rlM.rhs) (rhsO := emb.mapTerm rlO.rhs)
    (emb.isCtor_map (BaseSym.defn f)) (emb.isCtor_map (BaseSym.ctor cMatch))
    (emb.hasType_mapTerm (t := .sym (BaseSym.ctor cMatch)) (ty := .base .bool) (by cases bv <;> rfl))
    (emb.isCtor_map (BaseSym.ctor cOther))
    (emb.hasType_mapTerm (t := .sym (BaseSym.ctor cOther)) (ty := .base .bool) (by cases bv <;> rfl))
    hne hmemMB
    (fun pats' rhs' hm' => by
      cases huniq pats' rhs' hm' with
      | inl h => rw [hlhsMB] at h; exact Or.inl (And.intro (Term.mkApps_sym_inj h.1).2 h.2)
      | inr h => rw [hlhsOB] at h; exact Or.inr (And.intro (Term.mkApps_sym_inj h.1).2 h.2))
    (fun v hv => by
      rw [emb.vars_mapTerm] at hv
      match List.mem_map.mp hv with
      | Exists.intro w (And.intro hw ew) =>
        rw [<- ew]
        have hwa : Membership.mem (preVs ++ postVs) w := by
          have hwl := hvarsM w hw
          rw [hlhsM, Term.vars_mkApps] at hwl
          simp only [Term.vars, List.nil_append, List.mem_flatten, List.mem_map,
            List.mem_append, List.mem_cons] at hwl
          match hwl with
          | Exists.intro l (And.intro (Exists.intro t (And.intro ht htl)) hwl2) =>
            rw [<- htl] at hwl2
            cases ht with
            | inl hpre =>
              match hpre with
              | Exists.intro v (And.intro hv htv) =>
                rw [<- htv] at hwl2; simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hwl2
                subst hwl2; exact List.mem_append_left _ hv
            | inr hrest =>
              cases hrest with
              | inl hsym => rw [hsym] at hwl2; cases hwl2
              | inr hpost =>
                match hpost with
                | Exists.intro v (And.intro hv htv) =>
                  rw [<- htv] at hwl2; simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hwl2
                  subst hwl2; exact List.mem_append_right _ hv
        cases List.mem_append.mp hwa with
        | inl h1 => exact Or.inl (List.mem_map.mpr (Exists.intro w (And.intro h1 rfl)))
        | inr h2 => exact Or.inr (List.mem_map.mpr (Exists.intro w (And.intro h2 rfl))))
    hg (bTerm := bTerm) hb
  rw [hpair.1, hpair.2] at hstep
  exact hstep

/-! ## Section 1: Product Counting Module `prodCountingModule` (Lemma 4.4 / Figure 4) -/

/-- Defined symbols of `prodCountingModule M1 M2` (`inl`, `inr`, `ifteBool`, `seed`, `zero`,
`pred`, `ptest0` for the `(0, 0)` guard, and `ptest` for Fig. 4's `zero_2` borrow check). -/
inductive ProdDef (D1 D2 : Type) (n : Nat) : Type where
  | inl (d : D1) : ProdDef D1 D2 n
  | inr (d : D2) : ProdDef D1 D2 n
  | ifteBool : ProdDef D1 D2 n
  | seed (i : Fin n) : ProdDef D1 D2 n
  | zero : ProdDef D1 D2 n
  | pred (i : Fin n) : ProdDef D1 D2 n
  | ptest0 (i : Fin n) : ProdDef D1 D2 n
  | ptest (i : Fin n) : ProdDef D1 D2 n
  deriving DecidableEq

/-- Complete finite enumeration of `ProdDef D1 D2 n`. -/
def ProdDef.allDefs {D1 D2 : Type} (l1 : List D1) (l2 : List D2) (n : Nat) : List (ProdDef D1 D2 n) :=
  l1.map .inl ++ l2.map .inr ++ [.ifteBool, .zero] ++
    (List.finRange n).map .seed ++ (List.finRange n).map .pred ++
    (List.finRange n).map .ptest0 ++ (List.finRange n).map .ptest

/-- Completeness of `ProdDef.allDefs`. -/
theorem ProdDef.allDefs_complete {D1 D2 : Type} {l1 : List D1} {l2 : List D2}
    (h1 : forall d, Membership.mem l1 d) (h2 : forall d, Membership.mem l2 d)
    (n : Nat) (d : ProdDef D1 D2 n) : Membership.mem (ProdDef.allDefs l1 l2 n) d := by
  unfold ProdDef.allDefs
  cases d with
  | inl x =>
    repeat (apply List.mem_append_left)
    exact List.mem_map.mpr (Exists.intro x (And.intro (h1 x) rfl))
  | inr y =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro y (And.intro (h2 y) rfl))
  | ifteBool =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_cons_self ..
  | zero =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | seed i =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | pred i =>
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | ptest0 i =>
    apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | ptest i =>
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))

/-- Type assignment for `prodCountingModule M1 M2`. -/
def prodDefType (M1 M2 : PreCountingModule) :
    ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length -> SType BaseSort
  | .inl d => M1.defType d
  | .inr d => M2.defType d
  | .ifteBool => .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))
  | .seed i => .arr (.base .list) ((M1.argTys ++ M2.argTys)[i.1]'i.2)
  | .zero => SType.mkArr (.base .list :: (M1.argTys ++ M2.argTys)) .bool
  | .pred i => (.base .list :: (M1.argTys ++ M2.argTys)).foldr SType.arr ((M1.argTys ++ M2.argTys)[i.1]'i.2)
  | .ptest0 i =>
    (.base .list :: .base .bool :: (M1.argTys ++ M2.argTys)).foldr SType.arr ((M1.argTys ++ M2.argTys)[i.1]'i.2)
  | .ptest i =>
    (.base .list :: .base .bool :: (M1.argTys ++ M2.argTys)).foldr SType.arr ((M1.argTys ++ M2.argTys)[i.1]'i.2)

/-- Every defined symbol in `prodCountingModule M1 M2` has order `<= max M1.orderBound M2.orderBound`. -/
theorem prodDefType_order_le (M1 M2 : PreCountingModule)
    (d : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) :
    (prodDefType M1 M2 d).order <= Nat.max M1.orderBound M2.orderBound := by
  let K := Nat.max M1.orderBound M2.orderBound
  have h1 : 1 <= K := Nat.le_trans M1.orderBound_pos (Nat.le_max_left ..)
  have hmem : forall ty, Membership.mem (M1.argTys ++ M2.argTys) ty -> ty.order + 1 <= K := fun ty hty => by
    cases List.mem_append.mp hty with
    | inl hm1 => exact Nat.le_trans (M1.argTys_order_lt ty hm1) (Nat.le_max_left ..)
    | inr hm2 => exact Nat.le_trans (M2.argTys_order_lt ty hm2) (Nat.le_max_right ..)
  have hmem_i : forall i : Fin (M1.argTys ++ M2.argTys).length,
      ((M1.argTys ++ M2.argTys)[i.1]'i.2).order + 1 <= K := fun i => hmem _ (List.getElem_mem i.2)
  have hmem_ile : forall i : Fin (M1.argTys ++ M2.argTys).length,
      ((M1.argTys ++ M2.argTys)[i.1]'i.2).order <= K := fun i => Nat.le_trans (Nat.le_succ _) (hmem_i i)
  cases d with
  | inl x => exact Nat.le_trans (M1.defType_order_le x) (Nat.le_max_left ..)
  | inr y => exact Nat.le_trans (M2.defType_order_le y) (Nat.le_max_right ..)
  | ifteBool => exact h1
  | seed i =>
    simp only [prodDefType, SType.order, Nat.max_le]
    exact And.intro h1 (hmem_ile i)
  | zero =>
    apply SType.order_mkArr_le_iff.mpr; intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact h1
    | inr hm => exact hmem a hm
  | pred i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with | inl e => subst e; exact h1 | inr hm => exact hmem a hm
  | ptest0 i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact h1
    | inr h2 => cases List.mem_cons.mp h2 with | inl e => subst e; exact h1 | inr hm => exact hmem a hm
  | ptest i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact h1
    | inr h2 => cases List.mem_cons.mp h2 with | inl e => subst e; exact h1 | inr hm => exact hmem a hm

/-- Signature embedding from `M1` into `prodCountingModule M1 M2`. -/
def prodLift1 (M1 M2 : PreCountingModule) :
    SigLift (mkBaseSig M1.Def M1.defType)
      (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)) :=
  SigLift.ofDefMap .inl (fun _ _ h => by cases h; rfl) (fun _ => rfl)

/-- Signature embedding from `M2` into `prodCountingModule M1 M2`. -/
def prodLift2 (M1 M2 : PreCountingModule) :
    SigLift (mkBaseSig M2.Def M2.defType)
      (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)) :=
  SigLift.ofDefMap .inr (fun _ _ h => by cases h; rfl) (fun _ => rfl)

/-- Helper: builds the `zero` rule of `prodCountingModule M1 M2` (`zero_1 && zero_2`). -/
def prodZeroRule (M1 M2 : PreCountingModule) :
    Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)) :=
  let S := mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)
  let sym : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length -> Term S := fun d => .sym (BaseSym.defn d)
  let vCs : Var S := (0, .base .list)
  let uTs := (mkVars 1 M1.argTys).map Term.var
  let vTs := (mkVars (1 + M1.argTys.length) M2.argTys).map Term.var
  let z1 := Term.mkApps (sym (.inl M1.zeroSym)) (.var vCs :: uTs)
  let z2 := Term.mkApps (sym (.inr M2.zeroSym)) (.var vCs :: vTs)
  Rule.mk (Term.mkApps (sym .zero) (.var vCs :: (uTs ++ vTs)))
    (Term.mkApps (sym .ifteBool) [z1, z2, boolTermBase false])

/-- Helper: builds the 6 rules (`seed`, `pred`, `ptest0` x2, `ptest` x2) for component `i` of `prodCountingModule`. -/
def prodCompRules (M1 M2 : PreCountingModule) (i : Fin (M1.argTys ++ M2.argTys).length) :
    List (Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))) :=
  let S := mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)
  let a := M1.argTys.length
  let sym : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length -> Term S := fun d => .sym (BaseSym.defn d)
  let vCs : Var S := (0, .base .list)
  let uTs := (mkVars 1 M1.argTys).map Term.var
  let vTs := (mkVars (1 + a) M2.argTys).map Term.var
  let uvVs := mkVars 1 (M1.argTys ++ M2.argTys)
  let uvTs := uvVs.map Term.var
  let ui : Term S := .var (uvVs[i.1]'(by rw [mkVars_length]; exact i.2))
  let seedRhs : Term S :=
    if hi : i.1 < a then .app (sym (.inl (M1.seedSym (Fin.mk i.1 hi)))) (.var vCs)
    else
      let hj : i.1 - a < M2.argTys.length :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)
      .app (sym (.inr (M2.seedSym (Fin.mk (i.1 - a) hj)))) (.var vCs)
  let predSub : Term S :=
    if hi : i.1 < a then Term.mkApps (sym (.inl (M1.predSym (Fin.mk i.1 hi)))) (.var vCs :: uTs)
    else
      let hj : i.1 - a < M2.argTys.length :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)
      Term.mkApps (sym (.inr (M2.predSym (Fin.mk (i.1 - a) hj)))) (.var vCs :: vTs)
  let rSeed : Rule S := Rule.mk (Term.mkApps (sym (.seed i)) [.var vCs]) seedRhs
  let rPred : Rule S := Rule.mk (Term.mkApps (sym (.pred i)) (.var vCs :: uvTs))
    (Term.mkApps (sym (.ptest0 i)) (.var vCs :: Term.mkApps (sym .zero) (.var vCs :: uvTs) :: uvTs))
  let rP0T : Rule S := Rule.mk (Term.mkApps (sym (.ptest0 i)) (.var vCs :: boolTermBase true :: uvTs)) ui
  let rP0F : Rule S := Rule.mk (Term.mkApps (sym (.ptest0 i)) (.var vCs :: boolTermBase false :: uvTs))
    (Term.mkApps (sym (.ptest i)) (.var vCs :: Term.mkApps (sym (.inr M2.zeroSym)) (.var vCs :: vTs) :: uvTs))
  let rPTF : Rule S := Rule.mk (Term.mkApps (sym (.ptest i)) (.var vCs :: boolTermBase false :: uvTs))
    (if i.1 < a then ui else predSub)
  let rPTT : Rule S := Rule.mk (Term.mkApps (sym (.ptest i)) (.var vCs :: boolTermBase true :: uvTs))
    (if i.1 < a then predSub else seedRhs)
  [rSeed, rPred, rP0T, rP0F, rPTF, rPTT]

/-- Own rules of `prodCountingModule M1 M2` (excluding lifted `M1` and `M2` rules). -/
def prodOwnRules (M1 M2 : PreCountingModule) :
    List (Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))) :=
  mkIfteRules (dType := prodDefType M1 M2) .ifteBool (.base .bool) ++
  [prodZeroRule M1 M2] ++
  ((List.finRange (M1.argTys ++ M2.argTys).length).map fun i => prodCompRules M1 M2 i).flatten

/-- Complete rule list of `prodCountingModule M1 M2`. -/
def prodAllRules (M1 M2 : PreCountingModule) :
    List (Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))) :=
  M1.rules.map (prodLift1 M1 M2).mapRule ++ M2.rules.map (prodLift2 M1 M2).mapRule ++ prodOwnRules M1 M2

/-- Case decomposition for membership in `prodOwnRules M1 M2`. -/
theorem mem_prodOwnRules_cases (M1 M2 : PreCountingModule)
    {rl : Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))}
    (hrl : Membership.mem (prodOwnRules M1 M2) rl) :
    Membership.mem (mkIfteRules (dType := prodDefType M1 M2) .ifteBool (.base .bool)) rl \/
    rl = prodZeroRule M1 M2 \/
    (Exists fun i : Fin (M1.argTys ++ M2.argTys).length => Membership.mem (prodCompRules M1 M2 i) rl) := by
  unfold prodOwnRules at hrl
  cases List.mem_append.mp hrl with
  | inr hc =>
    match List.mem_flatten.mp hc with
    | Exists.intro rs (And.intro hrs hm) =>
      match List.mem_map.mp hrs with
      | Exists.intro i (And.intro _ e) => exact Or.inr (Or.inr (Exists.intro i (by rw [e]; exact hm)))
  | inl h1 =>
    cases List.mem_append.mp h1 with
    | inl hib => exact Or.inl hib
    | inr hz =>
      cases List.mem_cons.mp hz with
      | inl e => exact Or.inr (Or.inl e)
      | inr hn => exact False.elim (List.not_mem_nil hn)

/-- Disjointness helper: rules of `prodOwnRules M1 M2` never have `.inl _` or `.inr _` head symbols. -/
theorem prodOwnRules_head_ne_lr (M1 M2 : PreCountingModule)
    {rl : Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))}
    (hrl : Membership.mem (prodOwnRules M1 M2) rl) :
    (forall x, Not (rl.lhs.head = .sym (BaseSym.defn (.inl x)))) /\
    (forall y, Not (rl.lhs.head = .sym (BaseSym.defn (.inr y)))) := by
  have check : forall s : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length,
      (forall x, Not (s = .inl x)) -> (forall y, Not (s = .inr y)) ->
      rl.lhs.head = .sym (BaseSym.defn s) ->
      (forall x, Not (rl.lhs.head = .sym (BaseSym.defn (.inl x)))) /\
      (forall y, Not (rl.lhs.head = .sym (BaseSym.defn (.inr y)))) := fun s hx hy hs =>
    And.intro (fun x hx0 => by rw [hs] at hx0; injection hx0 with h1; injection h1 with h2; exact hx x h2)
      (fun y hy0 => by rw [hs] at hy0; injection hy0 with h1; injection h1 with h2; exact hy y h2)
  rcases mem_prodOwnRules_cases M1 M2 hrl with hib | hz | hc
  . rcases List.mem_cons.mp hib with rfl | h2
    . exact check .ifteBool (fun _ h => nomatch h) (fun _ h => nomatch h) rfl
    . rcases List.mem_cons.mp h2 with rfl | hn
      . exact check .ifteBool (fun _ h => nomatch h) (fun _ h => nomatch h) rfl
      . exact False.elim (List.not_mem_nil hn)
  . subst hz
    exact check .zero (fun _ h => nomatch h) (fun _ h => nomatch h)
      (by simp [prodZeroRule, Term.head_mkApps, Term.head])
  . match hc with
    | Exists.intro i hci =>
      unfold prodCompRules at hci
      rcases List.mem_cons.mp hci with rfl | h2
      . exact check (.seed i) (fun _ h => nomatch h) (fun _ h => nomatch h) (by simp [Term.head])
      . rcases List.mem_cons.mp h2 with rfl | h3
        . exact check (.pred i) (fun _ h => nomatch h) (fun _ h => nomatch h) (by simp [Term.head_mkApps, Term.head])
        . rcases List.mem_cons.mp h3 with rfl | h4
          . exact check (.ptest0 i) (fun _ h => nomatch h) (fun _ h => nomatch h)
              (by simp [Term.head_mkApps, Term.head])
          . rcases List.mem_cons.mp h4 with rfl | h5
            . exact check (.ptest0 i) (fun _ h => nomatch h) (fun _ h => nomatch h)
                (by simp [Term.head_mkApps, Term.head])
            . rcases List.mem_cons.mp h5 with rfl | h6
              . exact check (.ptest i) (fun _ h => nomatch h) (fun _ h => nomatch h)
                  (by simp [Term.head_mkApps, Term.head])
              . rcases List.mem_cons.mp h6 with rfl | hn
                . exact check (.ptest i) (fun _ h => nomatch h) (fun _ h => nomatch h)
                    (by simp [Term.head_mkApps, Term.head])
                . exact False.elim (List.not_mem_nil hn)

/-- Disjointness of `prodLift1` and `prodLift2` inside `prodAllRules`. -/
theorem prodLift_extendsDisjoint (M1 M2 : PreCountingModule)
    (hcf : ValidConsFreeATRS (FinATRS.mk (prodAllRules M1 M2)).toRuleSet) :
    ExtendsDisjoint (prodLift1 M1 M2) (FinATRS.mk M1.rules).toRuleSet
      (FinATRS.mk (prodAllRules M1 M2)).toRuleSet /\
    ExtendsDisjoint (prodLift2 M1 M2) (FinATRS.mk M2.rules).toRuleSet
      (FinATRS.mk (prodAllRules M1 M2)).toRuleSet := by
  have hnc : forall c pats rhs, (mkBaseSig _ (prodDefType M1 M2)).isCtor c = true ->
      Not ((FinATRS.mk (prodAllRules M1 M2)).toRuleSet (Rule.mk (Term.mkApps (.sym c) pats) rhs)) :=
    noCtorRules_of_isCtorRule (fun rl hrl => (hcf rl hrl).2.1)
  refine And.intro ?_ ?_
  . refine {
      mem_map := fun rl hrl => List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr (Exists.intro rl (And.intro hrl rfl))))
      head_inv := fun f pats rhs hf hmem => by
        cases f with
        | ctor _ => cases hf
        | defn d1 =>
          rcases List.mem_append.mp hmem with h12 | hown
          . rcases List.mem_append.mp h12 with h1 | h2
            . match List.mem_map.mp h1 with
              | Exists.intro rl (And.intro hrl heq) => exact Exists.intro rl (And.intro hrl heq.symm)
            . match List.mem_map.mp h2 with
              | Exists.intro rl2 (And.intro hrl2 heq2) =>
                match (M2.validCF rl2 hrl2).2.1 with
                | Exists.intro f2 (Exists.intro _ (And.intro hf2 (And.intro hl2 _))) =>
                  cases f2 with
                  | ctor _ => cases hf2
                  | defn d2 =>
                    have h0 := congrArg Rule.lhs heq2
                    simp only [SigLift.mapRule, hl2, SigLift.mapTerm_mkApps] at h0
                    have hc := (Term.mkApps_sym_inj h0).1; cases hc
          . exact False.elim ((prodOwnRules_head_ne_lr M1 M2 hown).1 d1
              (by simp [Term.head_mkApps, Term.head, prodLift1, SigLift.ofDefMap]))
      no_ctor_rules := hnc
    }
  . refine {
      mem_map := fun rl hrl => List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr (Exists.intro rl (And.intro hrl rfl))))
      head_inv := fun f pats rhs hf hmem => by
        cases f with
        | ctor _ => cases hf
        | defn d2 =>
          rcases List.mem_append.mp hmem with h12 | hown
          . rcases List.mem_append.mp h12 with h1 | h2
            . match List.mem_map.mp h1 with
              | Exists.intro rl1 (And.intro hrl1 heq1) =>
                match (M1.validCF rl1 hrl1).2.1 with
                | Exists.intro f1 (Exists.intro _ (And.intro hf1 (And.intro hl1 _))) =>
                  cases f1 with
                  | ctor _ => cases hf1
                  | defn d1 =>
                    have h0 := congrArg Rule.lhs heq1
                    simp only [SigLift.mapRule, hl1, SigLift.mapTerm_mkApps] at h0
                    have hc := (Term.mkApps_sym_inj h0).1; cases hc
            . match List.mem_map.mp h2 with
              | Exists.intro rl (And.intro hrl heq) => exact Exists.intro rl (And.intro hrl heq.symm)
          . exact False.elim ((prodOwnRules_head_ne_lr M1 M2 hown).2 d2
              (by simp [Term.head_mkApps, Term.head, prodLift2, SigLift.ofDefMap]))
      no_ctor_rules := hnc
    }

/-- Cons-free validity of `prodAllRules M1 M2`. -/
theorem prodAllRules_validCF (M1 M2 : PreCountingModule) :
    ValidConsFreeATRS (FinATRS.mk (prodAllRules M1 M2)).toRuleSet := by
  let S := mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)
  let a := M1.argTys.length
  let sym : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length -> Term S := fun d => .sym (BaseSym.defn d)
  have hgt_var : forall (vs : List (Var S)) (k : Nat) (ts : List (SType BaseSort)),
      (forall v, Membership.mem (mkVars k ts) v -> Membership.mem vs v) ->
      forall j (hj : j < ts.length),
        GoodTerm (sig := S) vs (((mkVars k ts).map Term.var)[j]'(by simp [mkVars_length]; exact hj)) (ts[j]'hj) := by
    intro vs k ts hsub j hj
    simp only [List.getElem_map]
    have hm : Membership.mem vs ((mkVars k ts)[j]'(by rw [mkVars_length]; exact hj)) :=
      hsub _ (List.getElem_mem _)
    have hsnd : ((mkVars k ts)[j]'(by rw [mkVars_length]; exact hj)).2 = ts[j]'hj :=
      congrArg Prod.snd (getElem_mkVars k ts j (by rw [mkVars_length]; exact hj))
    exact Eq.mp (congrArg (GoodTerm (sig := S) vs _) hsnd) (GoodTerm.var (sig := S) hm)
  have hgt_zero1 : forall (vs : List (Var S)), Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars 1 M1.argTys) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym (.inl M1.zeroSym)) (.var (0, .base .list) :: (mkVars 1 M1.argTys).map Term.var))
        (.base .bool) := fun vs hcs hsub =>
    GoodTerm.mkApps (sig := S) (tys := .base .list :: M1.argTys) (ret := .base .bool)
      (GoodTerm.sym_defn (sig := S) rfl
        (by simp only [S, mkBaseSig, prodDefType, M1.zeroSym_type, SType.foldr_arr_base]))
      (by simp [mkVars_length]) (fun j hj => match j, hj with
        | 0, _ => GoodTerm.var hcs
        | r + 1, hj => hgt_var vs 1 M1.argTys hsub r (by simp [mkVars_length] at hj; exact hj))
  have hgt_zero2 : forall (vs : List (Var S)), Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars (1 + a) M2.argTys) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym (.inr M2.zeroSym)) (.var (0, .base .list) :: (mkVars (1 + a) M2.argTys).map Term.var))
        (.base .bool) := fun vs hcs hsub =>
    GoodTerm.mkApps (sig := S) (tys := .base .list :: M2.argTys) (ret := .base .bool)
      (GoodTerm.sym_defn (sig := S) rfl
        (by simp only [S, mkBaseSig, prodDefType, M2.zeroSym_type, SType.foldr_arr_base]))
      (by simp [mkVars_length]) (fun j hj => match j, hj with
        | 0, _ => GoodTerm.var hcs
        | r + 1, hj => hgt_var vs (1 + a) M2.argTys hsub r (by simp [mkVars_length] at hj; exact hj))
  have hgt_zeroP : forall (vs : List (Var S)), Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym .zero) (.var (0, .base .list) :: (mkVars 1 (M1.argTys ++ M2.argTys)).map Term.var))
        (.base .bool) := fun vs hcs hsub =>
    GoodTerm.mkApps (sig := S) (tys := .base .list :: (M1.argTys ++ M2.argTys)) (ret := .base .bool)
      (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, prodDefType, SType.foldr_arr_base]))
      (by simp [mkVars_length]) (fun j hj => match j, hj with
        | 0, _ => GoodTerm.var hcs
        | r + 1, hj =>
          hgt_var vs 1 (M1.argTys ++ M2.argTys) hsub r (Nat.lt_of_succ_lt_succ (by simpa [mkVars_length] using hj)))
  have hgt_seed : forall (vs : List (Var S)) (i : Fin (M1.argTys ++ M2.argTys).length),
      Membership.mem vs (0, .base .list) ->
      GoodTerm (sig := S) vs
        (if hi : i.1 < a then .app (sym (.inl (M1.seedSym (Fin.mk i.1 hi)))) (.var (0, .base .list))
         else .app (sym (.inr (M2.seedSym (Fin.mk (i.1 - a)
           (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2))))))
           (.var (0, .base .list)))
        ((M1.argTys ++ M2.argTys)[i.1]'i.2) := by
    intro vs i hcs
    by_cases hi : i.1 < a
    . rw [dite_of_true hi, List.getElem_append_left hi]
      exact GoodTerm.app (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, prodDefType, M1.seedSym_type]))
        (GoodTerm.var hcs)
    . have hge := Nat.le_of_not_lt hi
      rw [dite_of_false hi, List.getElem_append_right hge]
      exact GoodTerm.app
        (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, prodDefType, a, M2.seedSym_type]))
        (GoodTerm.var hcs)
  have hgt_pred : forall (vs : List (Var S)) (i : Fin (M1.argTys ++ M2.argTys).length),
      Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (if hi : i.1 < a then
           Term.mkApps (sym (.inl (M1.predSym (Fin.mk i.1 hi))))
             (.var (0, .base .list) :: (mkVars 1 M1.argTys).map Term.var)
         else
           Term.mkApps (sym (.inr (M2.predSym (Fin.mk (i.1 - a)
             (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2))))))
             (.var (0, .base .list) :: (mkVars (1 + a) M2.argTys).map Term.var))
        ((M1.argTys ++ M2.argTys)[i.1]'i.2) := by
    intro vs i hcs hsub
    have hsplit : mkVars 1 (M1.argTys ++ M2.argTys) = mkVars 1 M1.argTys ++ mkVars (1 + a) M2.argTys :=
      mkVars_append 1 M1.argTys M2.argTys
    by_cases hi : i.1 < a
    . rw [dite_of_true hi, List.getElem_append_left hi]
      refine GoodTerm.mkApps (sig := S) (tys := .base .list :: M1.argTys) (ret := M1.argTys[i.1]'hi)
        (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, prodDefType, M1.predSym_type]))
        (by simp [mkVars_length]) (fun j hj => match j, hj with
          | 0, _ => GoodTerm.var hcs
          | r + 1, hj => hgt_var vs 1 M1.argTys (fun v hv => hsub v (by rw [hsplit]; exact List.mem_append_left _ hv))
              r (by simp [mkVars_length] at hj; exact hj))
    . have hge := Nat.le_of_not_lt hi
      have hj2 : i.1 - a < M2.argTys.length :=
        Nat.sub_lt_left_of_lt_add hge (by rw [<- List.length_append]; exact i.2)
      rw [dite_of_false hi, List.getElem_append_right hge]
      refine GoodTerm.mkApps (sig := S) (tys := .base .list :: M2.argTys) (ret := M2.argTys[i.1 - a]'hj2)
        (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, prodDefType, M2.predSym_type]))
        (by simp [mkVars_length]) (fun j hj => match j, hj with
          | 0, _ => GoodTerm.var hcs
          | r + 1, hj => hgt_var vs (1 + a) M2.argTys
              (fun v hv => hsub v (by rw [hsplit]; exact List.mem_append_right _ hv))
              r (by simp [mkVars_length] at hj; exact hj))
  intro rl hrl
  rcases List.mem_append.mp hrl with h12 | hown
  . rcases List.mem_append.mp h12 with h1 | h2
    . match List.mem_map.mp h1 with
      | Exists.intro r0 (And.intro hr0 e) =>
        rw [<- e]; exact (prodLift1 M1 M2).validConsFree_mapRule (M1.validCF r0 hr0)
    . match List.mem_map.mp h2 with
      | Exists.intro r0 (And.intro hr0 e) =>
        rw [<- e]; exact (prodLift2 M1 M2).validConsFree_mapRule (M2.validCF r0 hr0)
  . rcases mem_prodOwnRules_cases M1 M2 hown with hib | hz | hc
    . exact validCF_mkIfteRules (dType := prodDefType M1 M2) (f := .ifteBool) (ty := .base .bool) rfl rl hib
    . subst hz
      let vsZ := mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))
      have hvsZ : vsZ = (0, .base .list) :: (mkVars 1 M1.argTys ++ mkVars (1 + a) M2.argTys) := by
        change (0, .base .list) :: mkVars 1 (M1.argTys ++ M2.argTys) = _; rw [mkVars_append]
      have hlZ : (prodZeroRule M1 M2).lhs = Term.mkApps (sym .zero) (vsZ.map Term.var) := by
        unfold prodZeroRule; rw [hvsZ]; simp only [List.map_cons, List.map_append]; rfl
      rw [show prodZeroRule M1 M2 = Rule.mk (Term.mkApps (sym .zero) (vsZ.map Term.var)) (prodZeroRule M1 M2).rhs from
        by rw [<- hlZ]]
      refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .zero) rfl (vs := vsZ) (ret := .base .bool)
        (by simp only [S, mkBaseSig, prodDefType, vsZ, map_snd_mkVars, SType.foldr_arr_base]) (noDup_mkVars 0 _) ?_
      have hcs : Membership.mem vsZ (0, .base .list) := List.mem_cons_self ..
      have hsu : forall v, Membership.mem (mkVars 1 M1.argTys) v -> Membership.mem vsZ v := fun v hv => by
        rw [hvsZ]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      have hsv : forall v, Membership.mem (mkVars (1 + a) M2.argTys) v -> Membership.mem vsZ v := fun v hv => by
        rw [hvsZ]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)
      have hif : GoodTerm (sig := S) vsZ (sym .ifteBool)
          (.arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) :=
        GoodTerm.sym_defn (sig := S) rfl rfl
      exact ((hif.app (hgt_zero1 vsZ hcs hsu)).app (hgt_zero2 vsZ hcs hsv)).app
        (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)
    . match hc with
      | Exists.intro i hci =>
        let vsC := mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))
        let preVsB := mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))
        let postVsB := mkVars 1 (M1.argTys ++ M2.argTys)
        have hndB : NoDup (preVsB ++ postVsB) := by
          dsimp only [preVsB, postVsB]
          rw [show (1 : Nat) = 0 + ([.base BaseSort.list] : List (SType BaseSort)).length from rfl,
            <- mkVars_append 0 ([.base BaseSort.list] : List (SType BaseSort)) (M1.argTys ++ M2.argTys)]
          exact noDup_mkVars 0 _
        have hcs : Membership.mem vsC (0, .base .list) := List.mem_cons_self ..
        have hsubUV : forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v -> Membership.mem vsC v :=
          fun v hv => List.mem_cons_of_mem _ hv
        have hsubB : forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v ->
            Membership.mem (preVsB ++ postVsB) v := fun v hv => List.mem_append_right _ hv
        have hcsB : Membership.mem (preVsB ++ postVsB) (0, .base .list) :=
          List.mem_append_left _ (List.mem_cons_self ..)
        have hgt_ui : forall (vs : List (Var S)),
            (forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v -> Membership.mem vs v) ->
            GoodTerm (sig := S) vs (.var ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2)))
              ((M1.argTys ++ M2.argTys)[i.1]'i.2) := fun vs hsub => by
          have hm : Membership.mem vs ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2)) :=
            hsub _ (List.getElem_mem _)
          have hsnd : ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2)).2 =
              (M1.argTys ++ M2.argTys)[i.1]'i.2 :=
            congrArg Prod.snd (getElem_mkVars 1 (M1.argTys ++ M2.argTys) i.1 (by rw [mkVars_length]; exact i.2))
          exact Eq.mp (congrArg (GoodTerm (sig := S) vs _) hsnd) (GoodTerm.var hm)
        have hgt_ptest : forall (d : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length),
            prodDefType M1 M2 d = (.base .list :: .base .bool :: (M1.argTys ++ M2.argTys)).foldr SType.arr
              ((M1.argTys ++ M2.argTys)[i.1]'i.2) ->
            forall (vs : List (Var S)) (bTerm : Term S),
            Membership.mem vs (0, .base .list) -> GoodTerm (sig := S) vs bTerm (.base .bool) ->
            (forall v, Membership.mem (mkVars 1 (M1.argTys ++ M2.argTys)) v -> Membership.mem vs v) ->
            GoodTerm (sig := S) vs
              (Term.mkApps (sym d) (.var (0, .base .list) :: bTerm :: (mkVars 1 (M1.argTys ++ M2.argTys)).map Term.var))
              ((M1.argTys ++ M2.argTys)[i.1]'i.2) := fun d hd vs bTerm hcs0 hb0 hsub =>
          GoodTerm.mkApps (sig := S) (tys := .base .list :: .base .bool :: (M1.argTys ++ M2.argTys))
            (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2) (GoodTerm.sym_defn (sig := S) rfl hd)
            (by simp [mkVars_length]) (fun j hj => match j, hj with
              | 0, _ => GoodTerm.var hcs0
              | 1, _ => hb0
              | r + 2, hj => hgt_var vs 1 (M1.argTys ++ M2.argTys) hsub r
                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (by simpa [mkVars_length] using hj))))
        unfold prodCompRules at hci
        rcases List.mem_cons.mp hci with rfl | h2
        . exact GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn (.seed i)) rfl (vs := [(0, .base .list)])
            (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2) rfl
            (noDup_mkVars 0 ([.base BaseSort.list] : List (SType BaseSort)))
            (hgt_seed [(0, .base .list)] i (List.mem_cons_self ..))
        . rcases List.mem_cons.mp h2 with rfl | h3
          . exact GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn (.pred i)) rfl (vs := vsC)
              (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2)
              (by simp only [S, mkBaseSig, prodDefType, vsC, map_snd_mkVars]) (noDup_mkVars 0 _)
              (hgt_ptest (.ptest0 i) rfl vsC _ hcs (hgt_zeroP vsC hcs hsubUV) hsubUV)
          . rcases List.mem_cons.mp h3 with rfl | h4
            . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn (.ptest0 i))
                (c := BaseSym.ctor .cTrue) (sC := .bool)
                rfl rfl rfl (preVs := preVsB) (postVs := postVsB) (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2)
                (by simp only [S, mkBaseSig, prodDefType, preVsB, postVsB, map_snd_mkVars]; rfl)
                hndB (hgt_ui (preVsB ++ postVsB) hsubB)
            . rcases List.mem_cons.mp h4 with rfl | h5
              . have hsubV2 : forall v, Membership.mem (mkVars (1 + a) M2.argTys) v ->
                    Membership.mem (preVsB ++ postVsB) v := fun v hv =>
                  hsubB v (by rw [mkVars_append 1 M1.argTys M2.argTys]; exact List.mem_append_right _ hv)
                exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn (.ptest0 i))
                  (c := BaseSym.ctor .cFalse) (sC := .bool)
                  rfl rfl rfl (preVs := preVsB) (postVs := postVsB) (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2)
                  (by simp only [S, mkBaseSig, prodDefType, preVsB, postVsB, map_snd_mkVars]; rfl)
                  hndB (hgt_ptest (.ptest i) rfl (preVsB ++ postVsB) _ hcsB
                    (hgt_zero2 (preVsB ++ postVsB) hcsB hsubV2) hsubB)
              . rcases List.mem_cons.mp h5 with rfl | h6
                . refine GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn (.ptest i))
                    (c := BaseSym.ctor .cFalse) (sC := .bool)
                    rfl rfl rfl (preVs := preVsB) (postVs := postVsB) (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2)
                    (by simp only [S, mkBaseSig, prodDefType, preVsB, postVsB, map_snd_mkVars]; rfl) hndB ?_
                  by_cases hi : i.1 < a
                  . rw [ite_of_true hi]; exact hgt_ui (preVsB ++ postVsB) hsubB
                  . rw [ite_of_false hi]
                    have hp := hgt_pred (preVsB ++ postVsB) i hcsB hsubB
                    dsimp only [a] at hp |-; rw [dite_of_false hi] at hp |-; exact hp
                . rcases List.mem_cons.mp h6 with rfl | hn
                  . refine GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn (.ptest i))
                      (c := BaseSym.ctor .cTrue) (sC := .bool)
                      rfl rfl rfl (preVs := preVsB) (postVs := postVsB) (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2)
                      (by simp only [S, mkBaseSig, prodDefType, preVsB, postVsB, map_snd_mkVars]; rfl) hndB ?_
                    by_cases hi : i.1 < a
                    . rw [ite_of_true hi]
                      have hp := hgt_pred (preVsB ++ postVsB) i hcsB hsubB
                      dsimp only [a] at hp |-; rw [dite_of_true hi] at hp |-; exact hp
                    . rw [ite_of_false hi]
                      have hs := hgt_seed (preVsB ++ postVsB) i hcsB
                      dsimp only [a] at hs |-; rw [dite_of_false hi] at hs |-; exact hs
                  . exact False.elim (List.not_mem_nil hn)

/-- Exact allowed own rules of `prodCountingModule M1 M2` keyed by defined head symbol. -/
def ProdAllowed (M1 M2 : PreCountingModule)
    (rl : Rule (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2))) :
    ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length -> Prop
  | .inl _ => False
  | .inr _ => False
  | .ifteBool => Membership.mem (mkIfteRules (dType := prodDefType M1 M2) .ifteBool (.base .bool)) rl
  | .zero => rl = prodZeroRule M1 M2
  | .seed i => rl = (prodCompRules M1 M2 i)[0]'(by simp [prodCompRules])
  | .pred i => rl = (prodCompRules M1 M2 i)[1]'(by simp [prodCompRules])
  | .ptest0 i => rl = (prodCompRules M1 M2 i)[2]'(by simp [prodCompRules]) \/
      rl = (prodCompRules M1 M2 i)[3]'(by simp [prodCompRules])
  | .ptest i => rl = (prodCompRules M1 M2 i)[4]'(by simp [prodCompRules]) \/
      rl = (prodCompRules M1 M2 i)[5]'(by simp [prodCompRules])

/-- Classifies any ambient rule in `prodAllRules M1 M2` matching a non-inner `ProdDef` head symbol. -/
theorem prodOwn_allowed_of_mem (M1 M2 : PreCountingModule) {sigBig : Sig}
    {emb : SigLift (mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)) sigBig}
    {pats : List (Term sigBig)} {rhs : Term sigBig}
    {d : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length}
    (h1 : forall x, Not (d = .inl x)) (h2 : forall y, Not (d = .inr y))
    (hmem : Exists fun rl => Membership.mem (prodAllRules M1 M2) rl /\
      Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs) :
    Exists fun rl => ProdAllowed M1 M2 rl d /\
      Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match hmem with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
    have hhd : forall s : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length,
        rl.lhs.head = .sym (BaseSym.defn s) -> d = s := fun s hs => by
      have h0 := congrArg Term.head hl
      rw [Term.head_mkApps, emb.head_mapTerm, hs] at h0
      simp only [Term.head, SigLift.mapTerm] at h0
      injection h0 with hm; have hm2 := emb.mapSym_inj _ _ hm; injection hm2
    have hown : Membership.mem (prodOwnRules M1 M2) rl := by
      rcases List.mem_append.mp hrl with h12 | hown
      . rcases List.mem_append.mp h12 with hm1 | hm2
        . match List.mem_map.mp hm1 with
          | Exists.intro r1 (And.intro hr1 e) =>
            match (M1.validCF r1 hr1).2.1 with
            | Exists.intro f1 (Exists.intro _ (And.intro hf1 (And.intro hl1 _))) =>
              cases f1 with
              | ctor _ => cases hf1
              | defn x =>
                have hd1 := hhd (.inl x) (by
                  rw [<- e]; unfold SigLift.mapRule
                  simp only [hl1, SigLift.mapTerm_mkApps, Term.head_mkApps, Term.head,
                    SigLift.mapTerm, prodLift1, SigLift.ofDefMap])
                exact False.elim (h1 x hd1)
        . match List.mem_map.mp hm2 with
          | Exists.intro r2 (And.intro hr2 e) =>
            match (M2.validCF r2 hr2).2.1 with
            | Exists.intro f2 (Exists.intro _ (And.intro hf2 (And.intro hl2 _))) =>
              cases f2 with
              | ctor _ => cases hf2
              | defn y =>
                have hd2 := hhd (.inr y) (by
                  rw [<- e]; unfold SigLift.mapRule
                  simp only [hl2, SigLift.mapTerm_mkApps, Term.head_mkApps, Term.head,
                    SigLift.mapTerm, prodLift2, SigLift.ofDefMap])
                exact False.elim (h2 y hd2)
      . exact hown
    rcases mem_prodOwnRules_cases M1 M2 hown with hib | hz | hc
    . have hds : d = .ifteBool := by
        rcases List.mem_cons.mp hib with rfl | h2b
        . exact hhd .ifteBool rfl
        . rcases List.mem_cons.mp h2b with rfl | hn
          . exact hhd .ifteBool rfl
          . exact False.elim (List.not_mem_nil hn)
      subst hds; exact Exists.intro rl (And.intro hib (And.intro hl hr))
    . subst hz
      have hds := hhd .zero (by simp [prodZeroRule, Term.head_mkApps, Term.head])
      subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
    . match hc with
      | Exists.intro i hci =>
        unfold prodCompRules at hci
        rcases List.mem_cons.mp hci with rfl | h2c
        . have hds := hhd (.seed i) (by simp [Term.head])
          subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
        . rcases List.mem_cons.mp h2c with rfl | h3c
          . have hds := hhd (.pred i) (by simp [Term.head_mkApps, Term.head])
            subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
          . rcases List.mem_cons.mp h3c with rfl | h4c
            . have hds := hhd (.ptest0 i) (by simp [Term.head_mkApps, Term.head])
              subst hds; exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
            . rcases List.mem_cons.mp h4c with rfl | h5c
              . have hds := hhd (.ptest0 i) (by simp [Term.head_mkApps, Term.head])
                subst hds; exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
              . rcases List.mem_cons.mp h5c with rfl | h6c
                . have hds := hhd (.ptest i) (by simp [Term.head_mkApps, Term.head])
                  subst hds; exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
                . rcases List.mem_cons.mp h6c with rfl | hn
                  . have hds := hhd (.ptest i) (by simp [Term.head_mkApps, Term.head])
                    subst hds; exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
                  . exact False.elim (List.not_mem_nil hn)

/-- **Lemma 4.4 / Figure 4 (`prodCountingModule`, Kop & Simonsen 2017):** Product counting module
with `P(n) = M1.P n * M2.P n` and `orderBound = max M1.orderBound M2.orderBound`, incorporating
the `(0, 0)` predecessor guard, `cs` argument on `zero_2`, and clean `seed_2 cs` calls. -/
def prodCountingModule (M1 M2 : PreCountingModule) : PreCountingModule := by
  let S := mkBaseSig (ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length) (prodDefType M1 M2)
  let a := M1.argTys.length; let b := M2.argTys.length
  have hcf : ValidConsFreeATRS (FinATRS.mk (prodAllRules M1 M2)).toRuleSet := prodAllRules_validCF M1 M2
  have hExts := prodLift_extendsDisjoint M1 M2 hcf
  have hExt1 : ExtendsDisjoint (prodLift1 M1 M2) (FinATRS.mk M1.rules).toRuleSet
      (FinATRS.mk (prodAllRules M1 M2)).toRuleSet := hExts.1
  have hExt2 : ExtendsDisjoint (prodLift2 M1 M2) (FinATRS.mk M2.rules).toRuleSet
      (FinATRS.mk (prodAllRules M1 M2)).toRuleSet := hExts.2
  have hmem_own : forall rl, Membership.mem (prodOwnRules M1 M2) rl ->
      Membership.mem (prodAllRules M1 M2) rl := fun rl h => List.mem_append_right _ h
  have hcomp_mem : forall (i : Fin (M1.argTys ++ M2.argTys).length) r,
      Membership.mem (prodCompRules M1 M2 i) r -> Membership.mem (prodOwnRules M1 M2) r := fun i r hr => by
    unfold prodOwnRules; apply List.mem_append_right
    exact List.mem_flatten.mpr (Exists.intro _
      (And.intro (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))) hr))
  have hcs1 : forall {sigBig : Sig} (emb : SigLift S sigBig) (cs : List Bool),
      (emb.comp (prodLift1 M1 M2)).mapTerm (encodeBitsBase (dType := M1.defType) cs) =
        emb.mapTerm (encodeBitsBase (dType := prodDefType M1 M2) cs) := fun emb cs => by
    rw [<- SigLift.mapTerm_comp]; unfold prodLift1; exact congrArg emb.mapTerm
      (mapTerm_encodeBitsBase (t1 := M1.defType) (t2 := prodDefType M1 M2)
        ProdDef.inl (fun _ _ h => by cases h; rfl) (fun _ => rfl) cs)
  have hcs2 : forall {sigBig : Sig} (emb : SigLift S sigBig) (cs : List Bool),
      (emb.comp (prodLift2 M1 M2)).mapTerm (encodeBitsBase (dType := M2.defType) cs) =
        emb.mapTerm (encodeBitsBase (dType := prodDefType M1 M2) cs) := fun emb cs => by
    rw [<- SigLift.mapTerm_comp]; unfold prodLift2; exact congrArg emb.mapTerm
      (mapTerm_encodeBitsBase (t1 := M2.defType) (t2 := prodDefType M1 M2)
        ProdDef.inr (fun _ _ h => by cases h; rfl) (fun _ => rfl) cs)
  have hbool1 : forall {sigBig : Sig} (emb : SigLift S sigBig) (bv : Bool),
      (emb.comp (prodLift1 M1 M2)).mapTerm (boolTermBase (dType := M1.defType) bv) =
        emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) bv) := fun _ _ => rfl
  have hbool2 : forall {sigBig : Sig} (emb : SigLift S sigBig) (bv : Bool),
      (emb.comp (prodLift2 M1 M2)).mapTerm (boolTermBase (dType := M2.defType) bv) =
        emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) bv) := fun _ _ => rfl
  let RepProd : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig),
      ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig ->
      List Bool -> List (Term sigBig) -> Nat -> Prop :=
    fun {sigBig} emb RBig hExt cs vec m =>
      Exists fun q : Nat => Exists fun r : Nat =>
        m = q * M2.P cs.length + r /\
        vec.length = (M1.argTys ++ M2.argTys).length /\
          M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (vec.take a) q /\
          M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs (vec.drop a) r
  have hrep_len : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
      RepProd emb RBig hExt cs vec m -> vec.length = (M1.argTys ++ M2.argTys).length := fun h => by
    match h with | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro hlen _))) => exact hlen
  have hallowed : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig)
      {d : ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length}
      (h1 : forall x, Not (d = .inl x)) (h2 : forall y, Not (d = .inr y))
      {pats : List (Term sigBig)} {rhs : Term sigBig},
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats) rhs) ->
      Exists fun rl => ProdAllowed M1 M2 rl d /\
        Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats = emb.mapTerm rl.lhs /\
        rhs = emb.mapTerm rl.rhs := fun {_} emb RBig hExt {d} h1 h2 {_ _} hm =>
    prodOwn_allowed_of_mem M1 M2 h1 h2 (hExt.head_inv_fin (f := BaseSym.defn d) rfl hm)
  have hifte_bool : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig)
      {cond y z : Term sigBig} {bv : Bool},
      HasType y (.base (emb.mapSort .bool)) -> HasType z (.base (emb.mapSort .bool)) ->
      EvalOnly RBig cond (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) bv)) ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool))) [cond, y, z])
        (if bv then y else z) := fun {_} emb RBig hExt {_ _ _ _} hy hz hb =>
    appEquiv_ifte (dType := prodDefType M1 M2) (emb := emb) (RBig := RBig) (f := .ifteBool) (ty := .base .bool)
      (hExt.mem_map _ (hmem_own _ (by unfold prodOwnRules mkIfteRules; simp)))
      (hExt.mem_map _ (hmem_own _ (by unfold prodOwnRules mkIfteRules; simp)))
      (fun pats' rhs' hmem' => by
        match hallowed emb RBig hExt (d := .ifteBool) (fun _ h => nomatch h) (fun _ h => nomatch h) hmem' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold ProdAllowed mkIfteRules at hrl
          rcases List.mem_cons.mp hrl with rfl | h2
          . exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
          . rcases List.mem_cons.mp h2 with rfl | hn
            . exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
            . exact False.elim (List.not_mem_nil hn))
      hy hz hb
  have hrep_typed : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat}
      (hrep : RepProd emb RBig hExt cs vec m) (i : Nat) (hi : i < (M1.argTys ++ M2.argTys).length),
      HasType (vec[i]'(by rw [hrep_len (hExt := hExt) hrep]; exact hi))
        (emb.mapType ((M1.argTys ++ M2.argTys)[i]'hi)) := by
    intro sigBig emb RBig hExt cs vec m hrep i hi
    match hrep with
    | Exists.intro q (Exists.intro r (And.intro _ (And.intro hlen (And.intro h1 h2)))) =>
      by_cases hia : i < a
      . have hq1 := M1.rep_typed h1 i hia
        have heq : (vec.take a)[i]'(by rw [M1.rep_len h1]; exact hia) =
            vec[i]'(by rw [hlen]; exact hi) := List.getElem_take
        rw [heq] at hq1; rw [List.getElem_append_left hia]; exact hq1
      . have hge := Nat.le_of_not_lt hia
        have hj : i - a < b := by rw [List.length_append] at hi; exact Nat.sub_lt_left_of_lt_add hge hi
        have hq2 := M2.rep_typed h2 (i - a) hj
        have heq : (vec.drop a)[i - a]'(by rw [M2.rep_len h2]; exact hj) =
            vec[i]'(by rw [hlen]; exact hi) := by
          simp only [List.getElem_drop, Nat.add_sub_cancel' hge]
        rw [heq] at hq2; rw [List.getElem_append_right (show M1.argTys.length <= i from hge)]; exact hq2
  have hrep_zero : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
      RepProd emb RBig hExt cs vec m ->
      EvalOnly RBig
        (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) (emb.mapTerm (encodeBitsBase cs) :: vec))
        (emb.mapTerm (boolTermBase (decide (m = 0)))) := by
    intro sigBig emb RBig hExt cs vec m hrep
    match hrep with
    | Exists.intro q (Exists.intro r (And.intro hm (And.intro hlen (And.intro h1 h2)))) =>
      let csT := emb.mapTerm (encodeBitsBase (dType := prodDefType M1 M2) cs)
      let u := vec.take a; let v := vec.drop a
      have huv : vec = u ++ v := (List.take_append_drop a vec).symm
      have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
      have htys : forall j (hj : j < (.base .list :: (M1.argTys ++ M2.argTys)).length),
          HasType ((csT :: vec)[j]'(by simp [hlen] at *; exact hj))
            (emb.mapType ((.base .list :: (M1.argTys ++ M2.argTys))[j]'hj)) := fun j hj =>
        match j, hj with
        | 0, _ => hcsTy
        | k + 1, hj =>
          hrep_typed (hExt := hExt) (Exists.intro q (Exists.intro r (And.intro hm (And.intro hlen (And.intro h1 h2)))))
            k (Nat.lt_of_succ_lt_succ hj)
      let tysZ := .base .list :: (M1.argTys ++ M2.argTys)
      have hvsZ : mkVars 0 tysZ = (0, .base .list) :: (mkVars 1 M1.argTys ++ mkVars (1 + a) M2.argTys) := by
        change (0, .base .list) :: mkVars 1 (M1.argTys ++ M2.argTys) = _; rw [mkVars_append]
      have hlhsZ : (prodZeroRule M1 M2).lhs =
          Term.mkApps (.sym (BaseSym.defn .zero)) ((mkVars 0 tysZ).map Term.var) := by
        unfold prodZeroRule; rw [hvsZ]; simp only [List.map_cons, List.map_append]; rfl
      have hstZ := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .zero) rfl
        (tys := tysZ) (rl := prodZeroRule M1 M2) hlhsZ
        (hExt.mem_map _ (hmem_own _ (by unfold prodOwnRules; simp)))
        (hcf (prodZeroRule M1 M2) (hmem_own _ (by unfold prodOwnRules; simp))).1.2
        (fun pats' rhs' hm' => by
          match hallowed emb RBig hExt (d := .zero) (fun _ h => nomatch h) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold ProdAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := csT :: vec) (by simp [tysZ, hlen]) htys
      let g := substOfPairs (((mkVars 0 tysZ).map emb.mapVar).zip (csT :: vec))
      have hmapG : (mkVars 0 tysZ).map (fun w => g (emb.mapVar w)) = csT :: vec :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysZ) (by simp [tysZ, mkVars_length, hlen])
      rw [hvsZ, List.map_cons, List.map_append] at hmapG
      injection hmapG with hg0 hrest
      rw [huv] at hrest
      have hpair := List.append_inj hrest (by simp [mkVars_length]; exact (M1.rep_len h1).symm)
      have hz1 : EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inl M1.zeroSym)))) (csT :: u))
          (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) (decide (q = 0)))) := by
        have h0 := M1.rep_zero h1; rw [hcs1 emb, hbool1 emb] at h0; exact h0
      have hz2 : EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr M2.zeroSym)))) (csT :: v))
          (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) (decide (r = 0)))) := by
        have h0 := M2.rep_zero h2; rw [hcs2 emb, hbool2 emb] at h0; exact h0
      have hstepZ : AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) (csT :: vec))
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool)))
            [ Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inl M1.zeroSym)))) (csT :: u),
              Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr M2.zeroSym)))) (csT :: v),
              emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) false) ]) := by
        refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hstZ
        change (emb.mapTerm (prodZeroRule M1 M2).rhs).subst g = _
        unfold prodZeroRule boolTermBase
        simp only [subst_mapTerm_mkApps, List.map_cons, List.map_nil, SigLift.mapTerm, Term.subst,
          List.map_map, Function.comp_def, hg0]
        rw [hpair.1, hpair.2]
      have hty_z2 : HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr M2.zeroSym)))) (csT :: v))
          (.base (emb.mapSort .bool)) :=
        hasType_emb_mkApps (emb.comp (prodLift2 M1 M2)) (d := M2.zeroSym) (tys := .base .list :: M2.argTys)
          (ret := .base .bool) (by rw [M2.zeroSym_type, SType.foldr_arr_base]) (congrArg Nat.succ (M2.rep_len h2))
          (fun j hj => match j, hj with
            | 0, _ => hcsTy | k + 1, hj => M2.rep_typed h2 k (Nat.lt_of_succ_lt_succ hj))
      have hty_f : HasType (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) false))
          (.base (emb.mapSort .bool)) := emb.hasType_mapTerm (t := boolTermBase false) (ty := .base .bool) rfl
      have hif := hifte_bool emb RBig hExt (bv := decide (q = 0)) hty_z2 hty_f hz1
      cases q with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at hm; subst hm
        simp only [decide_true, ite_true] at hif
        exact (hstepZ.trans hif).evalOnly hz2
      | succ q' =>
        have hm_pos : 1 <= m := by
          rw [hm, Nat.succ_mul]
          exact Nat.le_trans (M2.P_pos cs.length) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
        have hne1 : Not (q' + 1 = 0) := Nat.succ_ne_zero q'
        have hne2 : Not (m = 0) := Nat.ne_of_gt hm_pos
        simp only [decide_eq_false hne1, decide_eq_false hne2] at hif |-
        exact (hstepZ.trans hif).evalOnly
          (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
  have hrep_seed : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig) (cs : List Bool),
      RepProd emb RBig hExt cs
        (List.ofFn fun i : Fin (M1.argTys ++ M2.argTys).length =>
          .app (.sym (emb.mapSym (BaseSym.defn (.seed i)))) (emb.mapTerm (encodeBitsBase cs)))
        (M1.P cs.length * M2.P cs.length - 1) := by
    intro sigBig emb RBig hExt cs
    let csT := emb.mapTerm (encodeBitsBase (dType := prodDefType M1 M2) cs)
    have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    let seedsP : List (Term sigBig) := List.ofFn fun i : Fin (M1.argTys ++ M2.argTys).length =>
      Term.app (.sym (emb.mapSym (BaseSym.defn (.seed i)))) csT
    have hlenS : seedsP.length = (M1.argTys ++ M2.argTys).length := by simp [seedsP]
    have hseed_step : forall (i : Fin (M1.argTys ++ M2.argTys).length),
        AppEquiv RBig (.app (.sym (emb.mapSym (BaseSym.defn (.seed i)))) csT)
          (if hi : i.1 < a then
             .app (.sym (emb.mapSym (BaseSym.defn (.inl (M1.seedSym (Fin.mk i.1 hi)))))) csT
           else
             .app (.sym (emb.mapSym (BaseSym.defn (.inr (M2.seedSym (Fin.mk (i.1 - a)
               (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
                 (by rw [<- List.length_append]; exact i.2)))))))) csT) := by
      intro i
      let rlS := (prodCompRules M1 M2 i)[0]'(by simp [prodCompRules])
      have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn (.seed i)) rfl
        (tys := [.base .list]) (rl := rlS) rfl
        (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlS (List.getElem_mem _))))
        (hcf rlS (hmem_own _ (hcomp_mem i rlS (List.getElem_mem _)))).1.2
        (fun pats' rhs' hm' => by
          match hallowed emb RBig hExt (d := .seed i) (fun _ h => nomatch h) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold ProdAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := [csT]) rfl (fun j hj => match j, hj with
          | 0, _ => hcsTy | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
      have hmapG : (mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))).map
          (fun w => substOfPairs (((mkVars 0 [.base BaseSort.list]).map emb.mapVar).zip [csT]) (emb.mapVar w)) =
          [csT] := map_substOfPairs_zip_emb emb (noDup_mkVars 0 [.base BaseSort.list]) rfl
      injection hmapG with hg0 _
      refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
      change (emb.mapTerm rlS.rhs).subst _ = _
      have hrhs : rlS.rhs =
          (if hi : i.1 < M1.argTys.length then
             .app (.sym (BaseSym.defn (.inl (M1.seedSym (Fin.mk i.1 hi))))) (.var (0, .base .list))
           else
             .app (.sym (BaseSym.defn (.inr (M2.seedSym (Fin.mk (i.1 - M1.argTys.length)
               (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)))))))
               (.var (0, .base .list))) := rfl
      rw [hrhs]
      by_cases hi : i.1 < a
      . rw [dite_of_true hi, dite_of_true (show i.1 < M1.argTys.length from hi)]
        simp only [SigLift.mapTerm, Term.subst, hg0]
      . rw [dite_of_false hi, dite_of_false (show Not (i.1 < M1.argTys.length) from hi)]
        simp only [SigLift.mapTerm, Term.subst, hg0]; dsimp only [a]
    have hty_seedP : forall i : Fin (M1.argTys ++ M2.argTys).length,
        HasType (.app (.sym (emb.mapSym (BaseSym.defn (.seed i)))) csT)
          (emb.mapType ((M1.argTys ++ M2.argTys)[i.1]'i.2)) := fun i =>
      HasType.app (emb.hasType_mapTerm (t := .sym (BaseSym.defn (.seed i))) (ty := .arr (.base .list) _) rfl) hcsTy
    have h1 := M1.rep_seed (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs
    have h2 := M2.rep_seed (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs
    rw [hcs1 emb] at h1; rw [hcs2 emb] at h2
    have h1' : M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (seedsP.take a) (M1.P cs.length - 1) := by
      refine M1.rep_appEquiv h1 (by simp [seedsP, a]) (fun idx hidx => ?_)
        (fun idx hidx => ?_)
      . have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
        simp only [seedsP, List.getElem_take, List.getElem_ofFn]
        have hs := hseed_step (Fin.mk idx hidxAB); rw [dite_of_true hidx] at hs; exact hs
      . have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
        simp only [seedsP, List.getElem_take, List.getElem_ofFn]
        have ht := hty_seedP (Fin.mk idx hidxAB); rw [List.getElem_append_left hidx] at ht; exact ht
    have h2' : M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs (seedsP.drop a) (M2.P cs.length - 1) := by
      refine M2.rep_appEquiv h2 (by simp [seedsP, a]) (fun idx hidx => ?_) (fun idx hidx => ?_)
      . have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left hidx a
        simp only [seedsP, List.getElem_drop, List.getElem_ofFn]
        have hs := hseed_step (Fin.mk (a + idx) hidxAB)
        have hnot : Not (a + idx < a) := Nat.not_lt_of_le (Nat.le_add_right a idx)
        rw [dite_of_false hnot] at hs
        have heq_f : Fin.mk (a + idx - a)
            (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (by rw [<- List.length_append]; exact hidxAB)) =
            Fin.mk idx hidx := Fin.ext (Nat.add_sub_cancel_left a idx)
        rw [heq_f] at hs; exact hs
      . have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left hidx a
        simp only [seedsP, List.getElem_drop, List.getElem_ofFn]
        have ht := hty_seedP (Fin.mk (a + idx) hidxAB); rw [List.getElem_append_right (Nat.le_add_right a idx)] at ht
        simp only [a, Nat.add_sub_cancel_left] at ht; exact ht
    have hm_eq : M1.P cs.length * M2.P cs.length - 1 =
        (M1.P cs.length - 1) * M2.P cs.length + (M2.P cs.length - 1) := by
      have hp1 := M1.P_pos cs.length; have hp2 := M2.P_pos cs.length
      cases h1v : M1.P cs.length with
      | zero => rw [h1v] at hp1; cases hp1
      | succ p1 =>
        cases h2v : M2.P cs.length with
        | zero => rw [h2v] at hp2; cases hp2
        | succ p2 =>
          simp only [Nat.succ_sub_one, Nat.succ_mul]
          rw [Nat.add_sub_assoc (Nat.zero_lt_succ p2), Nat.succ_sub_one]
    exact Exists.intro (M1.P cs.length - 1) (Exists.intro (M2.P cs.length - 1)
      (And.intro hm_eq (And.intro hlenS (And.intro h1' h2'))))
  have hrep_pred : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (prodAllRules M1 M2)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
      RepProd emb RBig hExt cs vec m ->
      RepProd emb RBig hExt cs
        (List.ofFn fun i : Fin (M1.argTys ++ M2.argTys).length =>
          Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.pred i)))) (emb.mapTerm (encodeBitsBase cs) :: vec))
        (m - 1) := by
    intro sigBig emb RBig hExt cs vec m hrep
    have hz_all := hrep_zero (hExt := hExt) hrep
    match hrep with
    | Exists.intro q (Exists.intro r (And.intro hm (And.intro hlen (And.intro h1 h2)))) =>
      let csT := emb.mapTerm (encodeBitsBase (dType := prodDefType M1 M2) cs)
      let u := vec.take a; let v := vec.drop a
      have huv : vec = u ++ v := (List.take_append_drop a vec).symm
      have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
      have hrep_full : RepProd emb RBig hExt cs vec m :=
        Exists.intro q (Exists.intro r (And.intro hm (And.intro hlen (And.intro h1 h2))))
      have hvecTy : forall j (hj : j < (M1.argTys ++ M2.argTys).length),
          HasType (vec[j]'(by rw [hlen]; exact hj)) (emb.mapType ((M1.argTys ++ M2.argTys)[j]'hj)) :=
        fun j hj => hrep_typed (hExt := hExt) hrep_full j hj
      let predsP := List.ofFn fun i : Fin (M1.argTys ++ M2.argTys).length =>
        Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.pred i)))) (csT :: vec)
      have hlenP : predsP.length = (M1.argTys ++ M2.argTys).length := by simp [predsP]
      have hty_pred : forall i : Fin (M1.argTys ++ M2.argTys).length,
          HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.pred i)))) (csT :: vec))
            (emb.mapType ((M1.argTys ++ M2.argTys)[i.1]'i.2)) := fun i =>
        hasType_emb_mkApps emb (d := .pred i) (tys := .base .list :: (M1.argTys ++ M2.argTys))
          (ret := (M1.argTys ++ M2.argTys)[i.1]'i.2) rfl (by simp [hlen]) (fun j hj => match j, hj with
            | 0, _ => hcsTy | k + 1, hj => hvecTy k (Nat.lt_of_succ_lt_succ hj))
      have hpred_step : forall i : Fin (M1.argTys ++ M2.argTys).length,
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.pred i)))) (csT :: vec))
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest0 i))))
              (csT :: Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) (csT :: vec) :: vec)) := by
        intro i
        let tysP := .base .list :: (M1.argTys ++ M2.argTys)
        let rlP := (prodCompRules M1 M2 i)[1]'(by simp [prodCompRules])
        have hvsP : mkVars 0 tysP = (0, .base .list) :: mkVars 1 (M1.argTys ++ M2.argTys) := rfl
        have hstP := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn (.pred i)) rfl
          (tys := tysP) (rl := rlP) rfl
          (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlP (List.getElem_mem _))))
          (hcf rlP (hmem_own _ (hcomp_mem i rlP (List.getElem_mem _)))).1.2
          (fun pats' rhs' hm' => by
            match hallowed emb RBig hExt (d := .pred i) (fun _ h => nomatch h) (fun _ h => nomatch h) hm' with
            | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
              unfold ProdAllowed at hrl; subst hrl; exact And.intro hl hr)
          (args := csT :: vec) (by simp [tysP, hlen]) (fun j hj => match j, hj with
            | 0, _ => hcsTy | k + 1, hj => hvecTy k (Nat.lt_of_succ_lt_succ hj))
        have hmapG : (mkVars 0 tysP).map (fun w => substOfPairs (((mkVars 0 tysP).map emb.mapVar).zip (csT :: vec))
            (emb.mapVar w)) = csT :: vec :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysP) (by simp [tysP, mkVars_length, hlen])
        rw [hvsP, List.map_cons] at hmapG
        injection hmapG with hg0 hgv
        refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hstP
        change (emb.mapTerm rlP.rhs).subst _ = _
        have hrhs : rlP.rhs = Term.mkApps (.sym (BaseSym.defn (.ptest0 i)))
            (.var (0, .base BaseSort.list) :: Term.mkApps (.sym (BaseSym.defn .zero))
              (.var (0, .base BaseSort.list) :: (mkVars 1 (M1.argTys ++ M2.argTys)).map Term.var) ::
              (mkVars 1 (M1.argTys ++ M2.argTys)).map Term.var) := rfl
        rw [hrhs]
        rw [<- hvsP] at hg0 hgv
        simp only [subst_mapTerm_mkApps, List.map_cons, SigLift.mapTerm, Term.subst, List.map_map,
          Function.comp_def, hg0]
        rw [hgv]
      have hp0_step : forall (i : Fin (M1.argTys ++ M2.argTys).length) (bTerm : Term sigBig) (bv : Bool),
          EvalOnly RBig bTerm (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) bv)) ->
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest0 i)))) (csT :: bTerm :: vec))
            (if bv then vec[i.1]'(by rw [hlen]; exact i.2)
             else Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest i))))
               (csT :: Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr M2.zeroSym)))) (csT :: v) :: vec)) := by
        intro i bTerm bv hbTerm
        let rlT := (prodCompRules M1 M2 i)[2]'(by simp [prodCompRules])
        let rlF := (prodCompRules M1 M2 i)[3]'(by simp [prodCompRules])
        have huniq0 : forall pats' rhs',
            RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest0 i)))) pats') rhs') ->
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest0 i)))) pats' = emb.mapTerm rlT.lhs /\
              rhs' = emb.mapTerm rlT.rhs) \/
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest0 i)))) pats' = emb.mapTerm rlF.lhs /\
              rhs' = emb.mapTerm rlF.rhs) := fun pats' rhs' hm' => by
          match hallowed emb RBig hExt (d := .ptest0 i) (fun _ h => nomatch h) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold ProdAllowed at hrl
            cases hrl with
            | inl e => subst e; exact Or.inl (And.intro hl hr)
            | inr e => subst e; exact Or.inr (And.intro hl hr)
        have hvs2 : mkVars 1 (M1.argTys ++ M2.argTys) = mkVars 1 M1.argTys ++ mkVars (1 + a) M2.argTys :=
          mkVars_append 1 M1.argTys M2.argTys
        cases bv with
        | true =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .ptest0 i)
            (preTys := [.base .list]) (postTys := M1.argTys ++ M2.argTys) true
            (rlM := rlT) (rlO := rlF) rfl rfl
            (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlT (List.getElem_mem _))))
            (hcf rlT (hmem_own _ (hcomp_mem i rlT (List.getElem_mem _)))).1.2
            huniq0 (preArgs := [csT]) (postArgs := vec) rfl hlen
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            hvecTy hbTerm
          let g := substOfPairs (((mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map emb.mapVar).zip (csT :: vec))
          have hmapG : (mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map
              (fun w => g (emb.mapVar w)) = csT :: vec :=
            map_substOfPairs_zip_emb emb (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
          change (g (emb.mapVar (0, .base .list)) ::
            (mkVars 1 (M1.argTys ++ M2.argTys)).map (fun w => g (emb.mapVar w))) =
            csT :: vec at hmapG
          injection hmapG with _ hgv
          have hi_eq : g (emb.mapVar ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2))) =
              vec[i.1]'(by rw [hlen]; exact i.2) := by
            have hq := congrArg (fun l => l[i.1]?) hgv
            rw [List.getElem?_eq_getElem (by rw [List.length_map, mkVars_length]; exact i.2),
              List.getElem_map, List.getElem?_eq_getElem (by rw [hlen]; exact i.2)] at hq
            exact Option.some.inj hq
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlT.rhs).subst g = _
          have hrhs : rlT.rhs =
              .var ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2)) := rfl
          rw [hrhs]
          simp only [SigLift.mapTerm, Term.subst, hi_eq, ite_true]
        | false =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .ptest0 i)
            (preTys := [.base .list]) (postTys := M1.argTys ++ M2.argTys) false
            (rlM := rlF) (rlO := rlT) rfl rfl
            (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlF (List.getElem_mem _))))
            (hcf rlF (hmem_own _ (hcomp_mem i rlF (List.getElem_mem _)))).1.2
            (fun pats' rhs' hm' => match huniq0 pats' rhs' hm' with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
            (preArgs := [csT]) (postArgs := vec) rfl hlen
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            hvecTy hbTerm
          let g := substOfPairs (((mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map emb.mapVar).zip (csT :: vec))
          have hmapG : (mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map
              (fun w => g (emb.mapVar w)) = csT :: vec :=
            map_substOfPairs_zip_emb emb (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
          change (g (emb.mapVar (0, .base .list)) ::
            (mkVars 1 (M1.argTys ++ M2.argTys)).map (fun w => g (emb.mapVar w))) =
            csT :: vec at hmapG
          injection hmapG with hg0 hgv
          have hgv2 := hgv; rw [hvs2, List.map_append, huv] at hgv2
          have hpair := List.append_inj hgv2 (by simp [mkVars_length]; exact (M1.rep_len h1).symm)
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlF.rhs).subst g = _
          have hrhs : rlF.rhs = Term.mkApps (.sym (BaseSym.defn (.ptest i)))
              (.var (0, .base BaseSort.list) :: Term.mkApps (.sym (BaseSym.defn (.inr M2.zeroSym)))
                (.var (0, .base BaseSort.list) :: (mkVars (1 + a) M2.argTys).map Term.var) ::
                (mkVars 1 (M1.argTys ++ M2.argTys)).map Term.var) := rfl
          rw [hrhs]
          simp only [subst_mapTerm_mkApps, List.map_cons, SigLift.mapTerm, Term.subst,
            List.map_map, Function.comp_def, hg0]
          rw [hgv, hpair.2, ite_of_false (by decide)]
      have hpt_step : forall (i : Fin (M1.argTys ++ M2.argTys).length) (bTerm : Term sigBig) (bv : Bool),
          EvalOnly RBig bTerm (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) bv)) ->
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest i)))) (csT :: bTerm :: vec))
            (if bv then
               (if hi : i.1 < a then
                  Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inl (M1.predSym (Fin.mk i.1 hi)))))) (csT :: u)
                else
                  .app (.sym (emb.mapSym (BaseSym.defn (.inr (M2.seedSym (Fin.mk (i.1 - a)
                    (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
                      (by rw [<- List.length_append]; exact i.2)))))))) csT)
             else
               (if hi : i.1 < a then vec[i.1]'(by rw [hlen]; exact i.2)
                else
                  Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr (M2.predSym (Fin.mk (i.1 - a)
                    (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
                      (by rw [<- List.length_append]; exact i.2)))))))) (csT :: v))) := by
        intro i bTerm bv hbTerm
        let rlF := (prodCompRules M1 M2 i)[4]'(by simp [prodCompRules])
        let rlT := (prodCompRules M1 M2 i)[5]'(by simp [prodCompRules])
        have huniqT : forall pats' rhs',
            RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest i)))) pats') rhs') ->
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest i)))) pats' = emb.mapTerm rlT.lhs /\
              rhs' = emb.mapTerm rlT.rhs) \/
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.ptest i)))) pats' = emb.mapTerm rlF.lhs /\
              rhs' = emb.mapTerm rlF.rhs) := fun pats' rhs' hm' => by
          match hallowed emb RBig hExt (d := .ptest i) (fun _ h => nomatch h) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold ProdAllowed at hrl
            cases hrl with
            | inl e => subst e; exact Or.inr (And.intro hl hr)
            | inr e => subst e; exact Or.inl (And.intro hl hr)
        have hvs2 : mkVars 1 (M1.argTys ++ M2.argTys) = mkVars 1 M1.argTys ++ mkVars (1 + a) M2.argTys :=
          mkVars_append 1 M1.argTys M2.argTys
        cases bv with
        | true =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .ptest i)
            (preTys := [.base .list]) (postTys := M1.argTys ++ M2.argTys) true
            (rlM := rlT) (rlO := rlF) rfl rfl
            (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlT (List.getElem_mem _))))
            (hcf rlT (hmem_own _ (hcomp_mem i rlT (List.getElem_mem _)))).1.2
            huniqT (preArgs := [csT]) (postArgs := vec) rfl hlen
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            hvecTy hbTerm
          let g := substOfPairs (((mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map emb.mapVar).zip (csT :: vec))
          have hmapG : (mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map
              (fun w => g (emb.mapVar w)) = csT :: vec :=
            map_substOfPairs_zip_emb emb (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
          change (g (emb.mapVar (0, .base .list)) ::
            (mkVars 1 (M1.argTys ++ M2.argTys)).map (fun w => g (emb.mapVar w))) =
            csT :: vec at hmapG
          injection hmapG with hg0 hgv
          have hgv2 := hgv; rw [hvs2, List.map_append, huv] at hgv2
          have hpair := List.append_inj hgv2 (by simp [mkVars_length]; exact (M1.rep_len h1).symm)
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlT.rhs).subst g = _
          have hrhs : rlT.rhs =
              (if i.1 < M1.argTys.length then
                 if hi : i.1 < M1.argTys.length then
                   Term.mkApps (.sym (BaseSym.defn (.inl (M1.predSym (Fin.mk i.1 hi)))))
                     (.var (0, .base BaseSort.list) :: (mkVars 1 M1.argTys).map Term.var)
                 else
                   Term.mkApps (.sym (BaseSym.defn (.inr (M2.predSym (Fin.mk (i.1 - M1.argTys.length)
                     (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)))))))
                     (.var (0, .base BaseSort.list) :: (mkVars (1 + M1.argTys.length) M2.argTys).map Term.var)
               else
                 if hi : i.1 < M1.argTys.length then
                   .app (.sym (BaseSym.defn (.inl (M1.seedSym (Fin.mk i.1 hi)))))
                     (.var (0, .base BaseSort.list))
                 else
                   .app (.sym (BaseSym.defn (.inr (M2.seedSym (Fin.mk (i.1 - M1.argTys.length)
                     (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)))))))
                     (.var (0, .base BaseSort.list))) := rfl
          rw [hrhs]
          by_cases hi : i.1 < a
          . rw [ite_of_true (show i.1 < M1.argTys.length from hi),
              dite_of_true (show i.1 < M1.argTys.length from hi), ite_of_true rfl, dite_of_true hi]
            simp only [subst_mapTerm_mkApps, List.map_cons, SigLift.mapTerm, Term.subst,
              List.map_map, Function.comp_def, hg0]
            rw [hpair.1]
          . rw [ite_of_false (show Not (i.1 < M1.argTys.length) from hi),
              dite_of_false (show Not (i.1 < M1.argTys.length) from hi),
              ite_of_true rfl, dite_of_false hi]
            simp only [SigLift.mapTerm, Term.subst, hg0]; dsimp only [a]
        | false =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .ptest i)
            (preTys := [.base .list]) (postTys := M1.argTys ++ M2.argTys) false
            (rlM := rlF) (rlO := rlT) rfl rfl
            (hExt.mem_map _ (hmem_own _ (hcomp_mem i rlF (List.getElem_mem _))))
            (hcf rlF (hmem_own _ (hcomp_mem i rlF (List.getElem_mem _)))).1.2
            (fun pats' rhs' hm' => match huniqT pats' rhs' hm' with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
            (preArgs := [csT]) (postArgs := vec) rfl hlen
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            hvecTy hbTerm
          let g := substOfPairs (((mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map emb.mapVar).zip (csT :: vec))
          have hmapG : (mkVars 0 (.base .list :: (M1.argTys ++ M2.argTys))).map
              (fun w => g (emb.mapVar w)) = csT :: vec :=
            map_substOfPairs_zip_emb emb (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
          change (g (emb.mapVar (0, .base .list)) ::
            (mkVars 1 (M1.argTys ++ M2.argTys)).map (fun w => g (emb.mapVar w))) =
            csT :: vec at hmapG
          injection hmapG with hg0 hgv
          have hgv2 := hgv; rw [hvs2, List.map_append, huv] at hgv2
          have hpair := List.append_inj hgv2 (by simp [mkVars_length]; exact (M1.rep_len h1).symm)
          have hi_eq : g (emb.mapVar ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2))) =
              vec[i.1]'(by rw [hlen]; exact i.2) := by
            have hq := congrArg (fun l => l[i.1]?) hgv
            rw [List.getElem?_eq_getElem (by rw [List.length_map, mkVars_length]; exact i.2),
              List.getElem_map, List.getElem?_eq_getElem (by rw [hlen]; exact i.2)] at hq
            exact Option.some.inj hq
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlF.rhs).subst g = _
          have hrhs : rlF.rhs =
              (if i.1 < M1.argTys.length then
                 .var ((mkVars 1 (M1.argTys ++ M2.argTys))[i.1]'(by rw [mkVars_length]; exact i.2))
               else
                 if hi : i.1 < M1.argTys.length then
                   Term.mkApps (.sym (BaseSym.defn (.inl (M1.predSym (Fin.mk i.1 hi)))))
                     (.var (0, .base BaseSort.list) :: (mkVars 1 M1.argTys).map Term.var)
                 else
                   Term.mkApps (.sym (BaseSym.defn (.inr (M2.predSym (Fin.mk (i.1 - M1.argTys.length)
                     (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (by rw [<- List.length_append]; exact i.2)))))))
                     (.var (0, .base BaseSort.list) :: (mkVars (1 + M1.argTys.length) M2.argTys).map Term.var)) := rfl
          rw [hrhs]
          by_cases hi : i.1 < a
          . rw [ite_of_true (show i.1 < M1.argTys.length from hi), ite_of_false (by decide), dite_of_true hi]
            simp only [SigLift.mapTerm, Term.subst, hi_eq]
          . rw [ite_of_false (show Not (i.1 < M1.argTys.length) from hi),
              dite_of_false (show Not (i.1 < M1.argTys.length) from hi),
              ite_of_false (by decide), dite_of_false hi]
            simp only [subst_mapTerm_mkApps, List.map_cons, SigLift.mapTerm, Term.subst,
              List.map_map, Function.comp_def, hg0]
            dsimp only [a]; rw [hpair.2]
      have hty_take : forall idx (hidx : idx < a),
          HasType ((predsP.take a)[idx]'(by simp [predsP, a, hidx]))
            ((emb.comp (prodLift1 M1 M2)).mapType (M1.argTys[idx]'hidx)) := fun idx hidx => by
        have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
        simp only [predsP, List.getElem_take, List.getElem_ofFn]
        have ht := hty_pred (Fin.mk idx hidxAB); rw [List.getElem_append_left hidx] at ht; exact ht
      have hty_drop : forall idx (hidx : idx < b),
          HasType ((predsP.drop a)[idx]'(by simp [predsP, a, b, hidx]))
            ((emb.comp (prodLift2 M1 M2)).mapType (M2.argTys[idx]'hidx)) := fun idx hidx => by
        have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left hidx a
        simp only [predsP, List.getElem_drop, List.getElem_ofFn]
        have ht := hty_pred (Fin.mk (a + idx) hidxAB)
        rw [List.getElem_append_right (Nat.le_add_right a idx)] at ht
        simp only [a, Nat.add_sub_cancel_left] at ht; exact ht
      have hlen1_p : (predsP.take a).length = a := by simp [predsP, a]
      have hlen2_p : (predsP.drop a).length = b := by simp [predsP, a, b]
      cases hm0 : decide (m = 0) with
      | true =>
        have hm_eq : m = 0 := of_decide_eq_true hm0
        rw [hm_eq] at hm hz_all |-; simp only [Nat.zero_sub]
        have h1' : M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (predsP.take a) q := by
          refine M1.rep_appEquiv h1 hlen1_p (fun idx hidx => ?_) hty_take
          have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
            rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
          simp only [predsP, List.getElem_take, List.getElem_ofFn]
          exact (hpred_step (Fin.mk idx hidxAB)).trans
            (by have h0 := hp0_step (Fin.mk idx hidxAB) _ true hz_all; simp only [ite_true] at h0; exact h0)
        have h2' : M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs (predsP.drop a) r := by
          refine M2.rep_appEquiv h2 hlen2_p (fun idx hidx => ?_) hty_drop
          have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
            rw [List.length_append]; exact Nat.add_lt_add_left hidx a
          simp only [predsP, List.getElem_drop, List.getElem_ofFn]
          exact (hpred_step (Fin.mk (a + idx) hidxAB)).trans
            (by have h0 := hp0_step (Fin.mk (a + idx) hidxAB) _ true hz_all; simp only [ite_true] at h0; exact h0)
        exact Exists.intro q (Exists.intro r (And.intro hm (And.intro hlenP (And.intro h1' h2'))))
      | false =>
        rw [hm0] at hz_all
        have hz2 : EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inr M2.zeroSym)))) (csT :: v))
            (emb.mapTerm (boolTermBase (dType := prodDefType M1 M2) (decide (r = 0)))) := by
          have h0 := M2.rep_zero h2; rw [hcs2 emb, hbool2 emb] at h0; exact h0
        cases r with
        | succ r' =>
          have hdecF : decide (r' + 1 = 0) = false := by simp
          rw [hdecF] at hz2
          have h2p := M2.rep_pred h2; rw [hcs2 emb] at h2p; simp only [Nat.add_sub_cancel] at h2p
          have h1' : M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (predsP.take a) q := by
            refine M1.rep_appEquiv h1 hlen1_p (fun idx hidx => ?_) hty_take
            have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
              rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
            simp only [predsP, List.getElem_take, List.getElem_ofFn]
            have hs1 := (hpred_step (Fin.mk idx hidxAB)).trans (hp0_step (Fin.mk idx hidxAB) _ false hz_all)
            have hs2 := hpt_step (Fin.mk idx hidxAB) _ false hz2
            rw [ite_of_false (by decide)] at hs1 hs2
            rw [dite_of_true hidx] at hs2
            exact hs1.trans hs2
          have h2' : M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs (predsP.drop a) r' := by
            refine M2.rep_appEquiv h2p hlen2_p (fun idx hidx => ?_) hty_drop
            have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
              rw [List.length_append]; exact Nat.add_lt_add_left hidx a
            simp only [predsP, List.getElem_drop, List.getElem_ofFn]
            have hs1 := (hpred_step (Fin.mk (a + idx) hidxAB)).trans (hp0_step (Fin.mk (a + idx) hidxAB) _ false hz_all)
            have hnot : Not (a + idx < a) := Nat.not_lt_of_le (Nat.le_add_right a idx)
            have hs2 := hpt_step (Fin.mk (a + idx) hidxAB) _ false hz2
            rw [ite_of_false (by decide)] at hs1 hs2
            rw [dite_of_false hnot] at hs2
            have heq_f : Fin.mk (a + idx - a)
                (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (by rw [<- List.length_append]; exact hidxAB)) =
                Fin.mk idx hidx := Fin.ext (Nat.add_sub_cancel_left a idx)
            rw [heq_f] at hs2
            exact hs1.trans hs2
          have hm_sub : m - 1 = q * M2.P cs.length + r' := by rw [hm, <- Nat.add_assoc, Nat.add_sub_cancel]
          exact Exists.intro q (Exists.intro r' (And.intro hm_sub (And.intro hlenP (And.intro h1' h2'))))
        | zero =>
          have hne_m : Not (m = 0) := of_decide_eq_false hm0
          have hq_pos : 1 <= q := by
            cases q with
            | zero => rw [Nat.zero_mul, Nat.zero_add] at hm; exact False.elim (hne_m hm)
            | succ q' => exact Nat.succ_le_succ (Nat.zero_le q')
          simp only [decide_true] at hz2
          have h1p := M1.rep_pred h1; rw [hcs1 emb] at h1p
          have h2s := M2.rep_seed (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs; rw [hcs2 emb] at h2s
          have h1' : M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (predsP.take a) (q - 1) := by
            refine M1.rep_appEquiv h1p hlen1_p (fun idx hidx => ?_) hty_take
            have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
              rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
            simp only [predsP, List.getElem_take, List.getElem_ofFn]
            have hs1 := (hpred_step (Fin.mk idx hidxAB)).trans (hp0_step (Fin.mk idx hidxAB) _ false hz_all)
            have hs2 := hpt_step (Fin.mk idx hidxAB) _ true hz2
            rw [ite_of_false (by decide)] at hs1
            rw [ite_of_true rfl, dite_of_true hidx] at hs2
            exact hs1.trans hs2
          have h2' : M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs
              (predsP.drop a) (M2.P cs.length - 1) := by
            refine M2.rep_appEquiv h2s hlen2_p (fun idx hidx => ?_) hty_drop
            have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
              rw [List.length_append]; exact Nat.add_lt_add_left hidx a
            simp only [predsP, List.getElem_drop, List.getElem_ofFn]
            have hs1 := (hpred_step (Fin.mk (a + idx) hidxAB)).trans (hp0_step (Fin.mk (a + idx) hidxAB) _ false hz_all)
            have hnot : Not (a + idx < a) := Nat.not_lt_of_le (Nat.le_add_right a idx)
            have hs2 := hpt_step (Fin.mk (a + idx) hidxAB) _ true hz2
            rw [ite_of_false (by decide)] at hs1
            rw [ite_of_true rfl, dite_of_false hnot] at hs2
            have heq_f : Fin.mk (a + idx - a)
                (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (by rw [<- List.length_append]; exact hidxAB)) =
                Fin.mk idx hidx := Fin.ext (Nat.add_sub_cancel_left a idx)
            rw [heq_f] at hs2
            exact hs1.trans hs2
          have hm_sub : m - 1 = (q - 1) * M2.P cs.length + (M2.P cs.length - 1) := by
            cases q with
            | zero => cases hq_pos
            | succ q' =>
              cases hp2v : M2.P cs.length with
              | zero => have hp2 := M2.P_pos cs.length; rw [hp2v] at hp2; cases hp2
              | succ p2 =>
                rw [hm, Nat.add_zero, Nat.succ_mul, hp2v,
                  Nat.add_sub_assoc (Nat.zero_lt_succ p2), Nat.succ_sub_one]; rfl
          exact Exists.intro (q - 1) (Exists.intro (M2.P cs.length - 1)
            (And.intro hm_sub (And.intro hlenP (And.intro h1' h2'))))
  exact {
    Def := ProdDef M1.Def M2.Def (M1.argTys ++ M2.argTys).length
    decDef := inferInstance
    allDefs := ProdDef.allDefs M1.allDefs M2.allDefs (M1.argTys ++ M2.argTys).length
    allDefs_complete := ProdDef.allDefs_complete M1.allDefs_complete M2.allDefs_complete _
    defType := prodDefType M1 M2
    rules := prodAllRules M1 M2
    validCF := hcf
    argTys := M1.argTys ++ M2.argTys
    P := fun n => M1.P n * M2.P n
    P_pos := fun n => Nat.mul_pos (M1.P_pos n) (M2.P_pos n)
    orderBound := Nat.max M1.orderBound M2.orderBound
    orderBound_pos := Nat.le_trans M1.orderBound_pos (Nat.le_max_left ..)
    defType_order_le := prodDefType_order_le M1 M2
    argTys_order_lt := fun ty hty => by
      cases List.mem_append.mp hty with
      | inl hm1 => exact Nat.le_trans (M1.argTys_order_lt ty hm1) (Nat.le_max_left ..)
      | inr hm2 => exact Nat.le_trans (M2.argTys_order_lt ty hm2) (Nat.le_max_right ..)
    seedSym := .seed
    zeroSym := .zero
    predSym := .pred
    seedSym_type := fun _ => rfl
    zeroSym_type := rfl
    predSym_type := fun _ => rfl
    Rep := RepProd
    rep_len := fun {sigBig emb RBig hExt cs vec m} h => hrep_len (hExt := hExt) h
    rep_lt := fun h => by
      match h with
      | Exists.intro q (Exists.intro r (And.intro hm (And.intro _ (And.intro h1 h2)))) =>
          have hq := M1.rep_lt h1; have hr := M2.rep_lt h2
          rw [hm]
          calc q * M2.P _ + r
            _ < q * M2.P _ + M2.P _ := Nat.add_lt_add_left hr _
            _ = (q + 1) * M2.P _ := (Nat.succ_mul q _).symm
            _ <= M1.P _ * M2.P _ := Nat.mul_le_mul_right _ hq
    rep_typed := fun {sigBig emb RBig hExt cs vec m} h => hrep_typed (hExt := hExt) h
    rep_appEquiv := by
      intro sigBig emb RBig hExt cs vec vec' m hrep hlen ha ht
      cases hrep with
      | intro q hq =>
        cases hq with
        | intro r hr =>
          cases hr with
          | intro hm hr2 =>
            cases hr2 with
            | intro hlen0 h12 =>
              cases h12 with
              | intro h1 h2 =>
                have h1' : M1.Rep (emb.comp (prodLift1 M1 M2)) RBig (hExt.comp hExt1) cs (vec'.take a) q :=
                  M1.rep_appEquiv h1 (by simp [a, hlen])
                    (fun idx hidx => by
                      have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
                        rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
                      simp only [List.getElem_take]; exact ha idx hidxAB)
                    (fun idx hidx => by
                      have hidxAB : idx < (M1.argTys ++ M2.argTys).length := by
                        rw [List.length_append]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right a b)
                      simp only [List.getElem_take]
                      have htt := ht idx hidxAB; rw [List.getElem_append_left hidx] at htt; exact htt)
                have h2' : M2.Rep (emb.comp (prodLift2 M1 M2)) RBig (hExt.comp hExt2) cs (vec'.drop a) r :=
                  M2.rep_appEquiv h2 (by simp [a, hlen])
                    (fun idx hidx => by
                      have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
                        rw [List.length_append]; exact Nat.add_lt_add_left hidx a
                      simp only [List.getElem_drop]; exact ha (a + idx) hidxAB)
                    (fun idx hidx => by
                      have hidxAB : a + idx < (M1.argTys ++ M2.argTys).length := by
                        rw [List.length_append]; exact Nat.add_lt_add_left hidx a
                      simp only [List.getElem_drop]
                      have htt := ht (a + idx) hidxAB; rw [List.getElem_append_right (Nat.le_add_right a idx)] at htt
                      simp only [a, Nat.add_sub_cancel_left] at htt; exact htt)
                exact Exists.intro q (Exists.intro r (And.intro hm (And.intro hlen (And.intro h1' h2'))))
    rep_seed := hrep_seed
    rep_zero := fun {sigBig emb RBig hExt cs vec m} h => hrep_zero (hExt := hExt) h
    rep_pred := fun {sigBig emb RBig hExt cs vec m} h => hrep_pred (hExt := hExt) h
  }

end PNP.KopS17
