/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17TMSimulationRulesCore

/-!
# Observational Equivalence Engine for Figure 2 TM Simulation (Kop & Simonsen 2017, Sec. 4)

Self-contained Lean 4 formalization of the observational equivalence (`AppEquiv`) and unique
evaluation engine for the Figure 2 Turing machine simulation constructors and helper functions
(`ifte`, `get`, `inputtape`, `transitionhelp`, `statey`), from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Substitution and Typing Lemmas:**
   - Spine lookup (`substOfPairs_*`), `TypedSubst` preservation, and vector-operator typing
     lemmas over `tmSig M CM`.
2. **Helper Observational Equivalences (`tm_ifte_equiv`, `tm_inputtape_eval`, `tm_transitionhelp_eval`,
   `tm_statey_eval`):**
   - Exact normal-form evaluation lemmas establishing determinism of the auxiliary decoding and
     transition-table rules up to `AppEquiv`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 3: Observational Equivalence Engine for Figure 2 -/

/-- General `AppEquiv` step for any single-rule all-variable `TMOwnDef` symbol. -/
theorem tm_varRule_equiv {M : KopTM} {CM : CountingModule}
    {d : TMOwnDef} {tys : List (SType TMSort)} {rhs : Term (tmSig M CM)}
    (hmem : Membership.mem (tmOwnRules M CM)
      (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) ((mkVars 0 tys).map Term.var)) rhs))
    (huniq : forall pats' rhs',
      (FinATRS.mk (tmAllRules M CM)).toRuleSet (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats') rhs') ->
      pats' = (mkVars 0 tys).map Term.var /\ rhs' = rhs)
    {args : List (Term (tmSig M CM))} (hlen : args.length = tys.length)
    (htys : forall i (hi : i < tys.length), HasType (args[i]'(by rw [hlen]; exact hi)) (tys[i]'hi)) :
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn d : TMSym M CM)) args)
      (rhs.subst (substOfPairs ((mkVars 0 tys).zip args))) := by
  let vs : List (Var (tmSig M CM)) := mkVars 0 tys; let g := substOfPairs (vs.zip args)
  have hmemR : (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Rule.mk (Term.mkApps (.sym (.defn d)) (vs.map Term.var)) rhs) := List.mem_append_right _ hmem
  have hlenV : args.length = vs.length := by dsimp only [vs]; rw [mkVars_length]; exact hlen
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    match List.mem_iff_getElem.mp hp with
    | Exists.intro idx (Exists.intro hidx ep) =>
      have hi : idx < tys.length := by
        dsimp only [vs] at hidx; rw [List.length_zip, hlenV, Nat.min_self, mkVars_length] at hidx; exact hidx
      rw [<- ep, List.getElem_zip]
      have hsnd : (vs[idx]'(by dsimp only [vs]; rw [mkVars_length]; exact hi)).2 = tys[idx]'hi :=
        congrArg Prod.snd (getElem_mkVars 0 tys idx (by rw [mkVars_length]; exact hi))
      rw [hsnd]; exact htys idx hi)
  have hvars : forall v, Membership.mem rhs.vars v -> Membership.mem vs v := fun v hv => by
    have hv0 := (tmOwnRules_validCF M CM _ hmem).1.2 v hv; rw [vars_mkApps_vars] at hv0; exact hv0
  have hst := appEquiv_of_var_rule (sig := tmSig M CM)
    (R := (FinATRS.mk (tmAllRules M CM)).toRuleSet) (f := .defn d) rfl (vs := vs) (rhs := rhs)
    hmemR huniq hvars hg
  rw [map_substOfPairs_zip (noDup_mkVars 0 tys) hlenV] at hst; exact hst

/-- Lookup helper for `substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest))` at index `0`. -/
theorem substOfPairs_zero_head {sig : Sig} (sList : SType sig.SortId) (tys : List (SType sig.SortId))
    (csT : Term sig) (rest : List (Term sig)) (hlen : rest.length = tys.length) :
    substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest)) (0, sList) = csT := by
  have hmap : ((0, sList) :: mkVars 1 tys).map
      (substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest))) = csT :: rest :=
    map_substOfPairs_zip (sig := sig) (vs := mkVars 0 (sList :: tys)) (args := csT :: rest)
      (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
  exact (List.cons.inj hmap).1

/-- Lookup helper for `mkVars 1 tys` inside `substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest))`. -/
theorem substOfPairs_tail_single {sig : Sig} (sList : SType sig.SortId) (tys : List (SType sig.SortId))
    (csT : Term sig) (rest : List (Term sig)) (hlen : rest.length = tys.length) :
    (mkVars 1 tys).map (substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest))) = rest := by
  have hmap : ((0, sList) :: mkVars 1 tys).map
      (substOfPairs ((mkVars 0 (sList :: tys)).zip (csT :: rest))) = csT :: rest :=
    map_substOfPairs_zip (sig := sig) (vs := mkVars 0 (sList :: tys)) (args := csT :: rest)
      (noDup_mkVars 0 _) (by simp [mkVars_length, hlen])
  exact (List.cons.inj hmap).2

/-- Lookup helpers for `mkVars 1 vt` and `mkVars (1 + vt.length) vt` inside `csT :: (nv ++ pv)`. -/
theorem substOfPairs_tail_pair {sig : Sig} (sList : SType sig.SortId) (vt : List (SType sig.SortId))
    (csT : Term sig) (nv pv : List (Term sig)) (hn : nv.length = vt.length) (hp : pv.length = vt.length) :
    let g := substOfPairs ((mkVars 0 (sList :: (vt ++ vt))).zip (csT :: (nv ++ pv)))
    g (0, sList) = csT /\ (mkVars 1 vt).map g = nv /\ (mkVars (1 + vt.length) vt).map g = pv := by
  have htail := substOfPairs_tail_single sList (vt ++ vt) csT (nv ++ pv) (by simp [hn, hp])
  rw [mkVars_append 1 vt vt, List.map_append] at htail
  have hpair := List.append_inj htail (by rw [List.length_map, mkVars_length]; exact hn.symm)
  exact And.intro (substOfPairs_zero_head sList (vt ++ vt) csT (nv ++ pv) (by simp [hn, hp])) hpair

/-- Helper: substituting `g` into `((mkVars k tys).map Term.var)` equals `(mkVars k tys).map g`. -/
theorem map_subst_var_mkVars {sig : Sig} (g : Subst sig) (k : Nat) (tys : List (SType sig.SortId)) :
    ((mkVars k tys).map Term.var).map (Term.subst g) = (mkVars k tys).map g := by
  rw [List.map_map]; rfl

/-- Helper: two substitutions mapping `vs` to the same list agree on all members of `vs`. -/
private theorem map_eq_mem_eq {sig : Sig} {g g' : Subst sig} {vs : List (Var sig)} {ts : List (Term sig)}
    (h1 : vs.map g' = ts) (h2 : vs.map g = ts) :
    forall v, Membership.mem vs v -> g' v = g v := by
  intro v hv
  match List.mem_iff_getElem.mp hv with
  | Exists.intro idx (Exists.intro hi ev) =>
    have he := congrArg (fun l => l[idx]?) (h1.trans h2.symm)
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi] at he
    injection he with he'; rw [<- ev]; exact he'

/-- Helper: substituting `g` into `List.ofFn (fun i => mkApps op (vCs :: vecVars))`. -/
theorem subst_vecOp {M : KopTM} {CM : CountingModule} (g : Subst (tmSig M CM))
    (vCs : Term (tmSig M CM)) (vecVars : List (Term (tmSig M CM)))
    (csT : Term (tmSig M CM)) (vec : List (Term (tmSig M CM)))
    (hcs : vCs.subst g = csT) (hvec : vecVars.map (Term.subst g) = vec)
    (op : Fin CM.argTys.length -> CM.Def) :
    (List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (TMSym.base (BaseSym.defn (op i)) : TMSym M CM)) (vCs :: vecVars)).map (Term.subst g) =
    List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (TMSym.base (BaseSym.defn (op i)) : TMSym M CM)) (csT :: vec) := by
  refine List.ext_getElem (by simp) (fun i hi _ => ?_)
  simp only [List.getElem_map, List.getElem_ofFn, Term.subst_mkApps, Term.subst, List.map_cons, hcs, hvec]

/-- Helper: substituting `g` into `List.ofFn (fun i => app seed vCs)`. -/
theorem subst_seeds {M : KopTM} {CM : CountingModule} (g : Subst (tmSig M CM))
    (vCs csT : Term (tmSig M CM)) (hcs : vCs.subst g = csT) :
    (List.ofFn fun i : Fin CM.argTys.length =>
      Term.app (.sym (TMSym.base (BaseSym.defn (CM.seedSym i)) : TMSym M CM)) vCs).map (Term.subst g) =
    List.ofFn fun i : Fin CM.argTys.length =>
      Term.app (.sym (TMSym.base (BaseSym.defn (CM.seedSym i)) : TMSym M CM)) csT := by
  refine List.ext_getElem (by simp) (fun i hi _ => ?_)
  simp only [List.getElem_map, List.getElem_ofFn, Term.subst, hcs]

/-- Helper checking type of `csT :: vec` against `sList :: vt`. -/
theorem ht_cs_single {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {vec : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list))) (hlen : vec.length = (tmVecTys CM).length)
    (hvec : forall i (hi : i < (tmVecTys CM).length), HasType (vec[i]'(by rw [hlen]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    forall i (hi : i < (SType.base (TMSort.base .list) :: tmVecTys CM).length),
      HasType ((csT :: vec)[i]'(by simp only [List.length_cons, hlen]; exact hi))
        ((SType.base (TMSort.base .list) :: tmVecTys CM)[i]'hi) :=
  fun i hi => by cases i with | zero => exact hcs | succ j => exact hvec j (Nat.lt_of_succ_lt_succ hi)

/-- Helper checking type of `csT :: (nv ++ pv)` against `sList :: (vt ++ vt)`. -/
theorem ht_cs_pair {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {nv pv : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nv.length = (tmVecTys CM).length) (hp : pv.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nv[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pv[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    forall i (hi : i < (SType.base (TMSort.base .list) :: (tmVecTys CM ++ tmVecTys CM)).length),
      HasType ((csT :: (nv ++ pv))[i]'(by
        simp only [List.length_cons, List.length_append] at hi
        simp only [List.length_cons, List.length_append]
        rw [hn, hp]; exact hi))
        ((SType.base (TMSort.base .list) :: (tmVecTys CM ++ tmVecTys CM))[i]'hi) := fun i hi => by
  cases i with
  | zero => exact hcs
  | succ j =>
    simp only [List.getElem_cons_succ]
    have hj : j < (tmVecTys CM).length + (tmVecTys CM).length := by
      simp only [List.length_cons, List.length_append] at hi; exact Nat.lt_of_succ_lt_succ hi
    cases Nat.lt_or_ge j (tmVecTys CM).length with
    | inl hlt =>
      rw [List.getElem_append_left (by rw [hn]; exact hlt), List.getElem_append_left hlt]; exact hnT j hlt
    | inr hge =>
      rw [List.getElem_append_right (by rw [hn]; exact hge), List.getElem_append_right hge]; simp only [hn]
      exact hpT (j - (tmVecTys CM).length) (Nat.sub_lt_left_of_lt_add hge hj)

/-- Helper: `CM.Rep` implies componentwise typing in `tmSig M CM`. -/
theorem rep_tm_types {M : KopTM} {CM : CountingModule}
    {cs : List Bool} {vec : List (Term (tmSig M CM))} {m : Nat}
    (hrep : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) cs vec m) :
    vec.length = (tmVecTys CM).length /\
    forall i (hi : i < (tmVecTys CM).length),
        HasType (vec[i]'(by simp only [tmVecTys, List.length_map] at hi; simp only [CM.rep_len hrep]; exact hi))
            ((tmVecTys CM)[i]'hi) := by
  refine And.intro (by simp only [CM.rep_len hrep, tmVecTys, List.length_map]) (fun i hi => ?_)
  have hia : i < CM.argTys.length := by simp only [tmVecTys, List.length_map] at hi; exact hi
  have ht := CM.rep_typed hrep i hia
  simp only [tmVecTys, List.getElem_map]; exact ht

/-- Helper: typing for `tmOwnRules` calls taking `(csT, vec)` or `(csT, nv ++ pv)`. -/
theorem hasType_tmOwn_np {M : KopTM} {CM : CountingModule} {d : TMOwnDef} {ret : SType TMSort}
    (hd : tmDefType CM d = (SType.base (TMSort.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr ret)
    {csT : Term (tmSig M CM)} {nv pv : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list))) (hn : nv.length = (tmVecTys CM).length)
        (hp : pv.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nv[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pv[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    HasType (Term.mkApps (.sym (.defn d : TMSym M CM)) (csT :: (nv ++ pv))) ret :=
  hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := SType.base (TMSort.base .list) :: (tmVecTys CM ++ tmVecTys CM))
    (by unfold HasType Term.typeOf?; exact congrArg some hd)
    (by simp only [List.length_cons, List.length_append, hn, hp])
    (fun i hi =>
        ht_cs_pair hcs hn hp hnT hpT i
            (by simp only [List.length_cons, List.length_append, hn, hp] at hi; simp only [List.length_cons,
                List.length_append]; exact hi))

/-- Observational equivalence for `ifteState`, `ifteSymb`, and `ifteTrans` on `tmSig M CM`. -/
theorem tm_ifte_equiv {M : KopTM} {CM : CountingModule} {d : TMOwnDef} {s : TMSort}
    (hd : d = .ifteState /\ s = .state \/ d = .ifteSymb /\ s = .base .symb \/ d = .ifteTrans /\ s = .trans)
    {bTerm y z : Term (tmSig M CM)} {bv : Bool} (hy : HasType y (.base s)) (hz : HasType z (.base s))
    (hb : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet bTerm
        (.sym (.base (.ctor (if bv then .cTrue else .cFalse))))) :
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet (Term.mkApps (.sym (.defn d)) [bTerm, y, z])
        (if bv then y else z) := by
  let S := tmSig M CM; let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let v0 : Var S := (0, .base s); let v1 : Var S := (1, .base s)
  let g : Subst S := substOfPairs [(v0, y), (v1, z)]
  have hnd : NoDup ([(v0, y), (v1, z)].map Prod.fst) := noDup_mkVars 0 [.base s, .base s]
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h2; exact hy
    rcases List.mem_cons.mp h2 with rfl | hn; exact hz; exact False.elim (List.not_mem_nil hn))
  have hg0 : g v0 = y := substOfPairs_mem (ps := [(v0, y), (v1, z)]) hnd (List.mem_cons_self ..)
  have hg1 : g v1 = z :=
      substOfPairs_mem (ps := [(v0, y), (v1, z)]) hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hmIfte : forall rl, Membership.mem (tmIfteRules M CM d s) rl -> Membership.mem (tmOwnRules M CM) rl := by
    intro rl hrl; unfold tmOwnRules
    cases hd with
    | inl h1 =>
      cases h1 with | intro ha hb =>
      subst ha; subst hb
      exact List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hrl))))
    | inr h2 => cases h2 with
      | inl h21 =>
        cases h21 with | intro ha hb =>
        subst ha; subst hb
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hrl)))
      | inr h22 =>
        cases h22 with | intro ha hb =>
        subst ha; subst hb
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hrl))
  have hmemT : R (Rule.mk (Term.mkApps (.sym (.defn d)) [.sym (.base (.ctor .cTrue)), .var v0, .var v1]) (.var v0)) :=
    List.mem_append_right _ (hmIfte _ (List.mem_cons_self ..))
  have hmemF : R (Rule.mk (Term.mkApps (.sym (.defn d)) [.sym (.base (.ctor .cFalse)), .var v0, .var v1]) (.var v1)) :=
    List.mem_append_right _ (hmIfte _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym (.defn d)) pats') rhs') ->
      (pats' = [.sym (.base (.ctor .cTrue)), .var v0, .var v1] /\ rhs' = .var v0) \/
      (pats' = [.sym (.base (.ctor .cFalse)), .var v0, .var v1] /\ rhs' = .var v1) := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem hm'
    have hmem2 : forall {r1 r2 rl : Rule S}, Membership.mem [r1, r2] rl -> rl = r1 \/ rl = r2 := by
      intro r1 r2 rl hr; rcases List.mem_cons.mp hr with e | h2; exact Or.inl e
      rcases List.mem_cons.mp h2 with e | hn; exact Or.inr e; exact False.elim (List.not_mem_nil hn)
    match hd with
    | Or.inl (And.intro ha hb) =>
      subst ha; subst hb; unfold TMAllowed tmIfteRules at ho
      cases hmem2 ho with
      | inl e => injection e with hl hr; exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
      | inr e => injection e with hl hr; exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
    | Or.inr (Or.inl (And.intro ha hb)) =>
      subst ha; subst hb; unfold TMAllowed tmIfteRules at ho
      cases hmem2 ho with
      | inl e => injection e with hl hr; exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
      | inr e => injection e with hl hr; exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
    | Or.inr (Or.inr (And.intro ha hb)) =>
      subst ha; subst hb; unfold TMAllowed tmIfteRules at ho
      cases hmem2 ho with
      | inl e => injection e with hl hr; exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
      | inr e => injection e with hl hr; exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
  have hne : Not (TMSym.base (BaseSym.ctor BaseCtor.cTrue) = TMSym.base (BaseSym.ctor BaseCtor.cFalse) (M := M)
      (CM := CM)) := fun h => nomatch h
  cases bv with
  | true =>
    have h := appEquiv_of_bool_rule (sig := S) (R := R) (f := .defn d)
      (cMatch := .base (.ctor .cTrue)) (cOther := .base (.ctor .cFalse)) (sBool := .base .bool)
      (preVs := []) (postVs := [v0, v1]) (rhsM := .var v0) (rhsO := .var v1)
      rfl rfl rfl rfl rfl hne hmemT huniq
      (fun v hv => Or.inr (by
        cases List.mem_cons.mp hv with
        | inl e => subst e; exact List.mem_cons_self ..
        | inr hn => exact False.elim (List.not_mem_nil hn)))
      hg hb
    simp only [List.map_nil, List.nil_append, List.map_cons, Term.subst, hg0, hg1] at h; exact h
  | false =>
    have h := appEquiv_of_bool_rule (sig := S) (R := R) (f := .defn d)
      (cMatch := .base (.ctor .cFalse)) (cOther := .base (.ctor .cTrue)) (sBool := .base .bool)
      (preVs := []) (postVs := [v0, v1]) (rhsM := .var v1) (rhsO := .var v0)
      rfl rfl rfl rfl rfl (fun h => hne h.symm) hmemF
      (fun p r hr => match huniq p r hr with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
      (fun v hv => Or.inr (by
        cases List.mem_cons.mp hv with
        | inl e => subst e; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        | inr hn => exact False.elim (List.not_mem_nil hn)))
      hg hb
    simp only [List.map_nil, List.nil_append, List.map_cons, Term.subst, hg0, hg1] at h; exact h

/-- Evaluates `get csT (encodeBitsBase suf) iVec` exclusively to `tmSymTerm` of `suf[i]?`. -/
private theorem tm_get_eval (M : KopTM) (CM : CountingModule) (x : List Bool) :
    forall (suf : List Bool) (i : Nat) (iVec : List (Term (tmSig M CM))),
      CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x iVec i ->
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
        (Term.mkApps (.sym (.defn .get))
            ((tmLift M CM).mapTerm (encodeBitsBase x) :: (tmLift M CM).mapTerm (encodeBitsBase suf) :: iVec))
        (tmSymTerm M CM (match suf[i]? with | some b => M.bitSym b | none => M.blankSym)) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let emb := tmLift M CM; let hExt := tmLift_extendsDisjoint M CM
  let vt : List (SType (tmSig M CM).SortId) := tmVecTys CM
  let getIVs : List (Var (tmSig M CM)) := mkVars 3 vt
  let sList : SType (tmSig M CM).SortId := .base (.base .list)
  let sSymb : SType (tmSig M CM).SortId := .base (.base .symb)
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT sList := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  let rlCons := (tmOwnRules M CM)[11]'tmOwn_lt
  let consPat : Term (tmSig M CM) :=
      Term.mkApps (.sym (.base (.ctor .cCons) : TMSym M CM)) [.var (1, sSymb), .var (2, sList)]
  have hmemNil : R (Rule.mk (Term.mkApps (.sym (.defn .get))
      ([.var (0, sList), .sym (.base (.ctor .cNil))] ++ getIVs.map Term.var))
      (.sym (.ctor .blank))) := List.mem_append_right _ (List.getElem_mem (tmOwn_lt (i := 10)))
  have hmemCons : R (Rule.mk (Term.mkApps (.sym (.defn .get)) ([.var (0, sList), consPat] ++ getIVs.map Term.var))
      rlCons.rhs) := List.mem_append_right _ (List.getElem_mem (tmOwn_lt (i := 11)))
  have huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym (.defn .get)) pats') rhs') ->
      (pats' = [.var (0, sList), .sym (.base (.ctor .cNil))] ++ getIVs.map Term.var /\ rhs' = .sym (.ctor .blank)) \/
      (pats' = [.var (0, sList), consPat] ++ getIVs.map Term.var /\ rhs' = rlCons.rhs) := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem hm'; unfold TMAllowed at ho
    cases ho with
    | inl e => injection e with hl hr; exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
    | inr e => injection e with hl hr; exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
  have hnilData : IsData (.sym (.base (.ctor .cNil)) : Term (tmSig M CM)) :=
    emb.isData_mapTerm (encodeBitsBase_isData (dType := CM.defType) [])
  intro suf; induction suf with
  | nil =>
    intro i iVec hrep; have hrt_ := rep_tm_types hrep; have hlen := hrt_.1; have hvecTy := hrt_.2
    let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) := ((0, sList) :: getIVs).zip (csT :: iVec)
    let g : Subst (tmSig M CM) := substOfPairs ps
    have hnd : NoDup (ps.map Prod.fst) := by
      have hmap : ps.map Prod.fst = (0, sList) :: getIVs :=
        List.ext_getElem (by
          dsimp only [ps, getIVs, vt]
          simp only [List.length_map, List.length_zip, List.length_cons, hlen, mkVars_length, Nat.min_self])
          (fun j hj _ => by rw [List.getElem_map, List.getElem_zip])
      rw [hmap]
      exact NoDup.cons (fun hm =>
          Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (mkVars_ge hm))) (noDup_mkVars 3 vt)
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      match List.mem_iff_getElem.mp hp with
      | Exists.intro idx (Exists.intro hidx ep) =>
        have hi : idx < ((0, sList) :: getIVs).length := by
          rw [List.length_zip] at hidx; exact Nat.lt_of_lt_of_le hidx (Nat.min_le_left _ _)
        rw [<- ep, List.getElem_zip]; cases idx with
        | zero => exact hcsTy
        | succ m =>
          simp only [List.getElem_cons_succ]
          have hm : m < (tmVecTys CM).length := by
            dsimp only [getIVs, vt] at hi; simp only [List.length_cons,
                mkVars_length] at hi; exact Nat.lt_of_succ_lt_succ hi
          have hsnd : (getIVs[m]'(by dsimp only [getIVs, vt]; rw [mkVars_length]; exact hm)).2 = vt[m]'hm :=
            congrArg Prod.snd (getElem_mkVars 3 vt m (by rw [mkVars_length]; exact hm))
          rw [hsnd]; exact hvecTy m hm)
    have hevNil : EvalOnly R (.sym (.base (.ctor .cNil)) : Term (tmSig M CM)) (.sym (.base (.ctor .cNil))) :=
      evalOnly_of_data hExt.no_ctor_rules hnilData
    have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .get) rfl
      (pats := [.var (0, sList), .sym (.base (.ctor .cNil))] ++ getIVs.map Term.var)
      (sArgs := csT :: .sym (.base (.ctor .cNil)) :: iVec) (rhs := .sym (.ctor .blank)) hmemNil
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
        rcases List.mem_cons.mp h2 with rfl | h3; exact hnilData.1
        match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ e) => rw [<- e]; exact IsPattern.var _)
      (by dsimp only [getIVs, vt]; simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map,
          hlen, mkVars_length]) hg
      (fun j hj v hv => by cases j with
        | zero =>
          injection hv with ev; rw [<- ev]
          exact (substOfPairs_mem (sig := tmSig M CM) (ps := ps) hnd (List.mem_cons_self ..)).symm
        | succ j' => cases j' with
          | zero => cases hv
          | succ m =>
            have hm : m < getIVs.length := by
              simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map] at hj
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map] at hv
            injection hv with ev; rw [<- ev]
            have hzm : m + 1 < ps.length := by
              dsimp only [getIVs, vt] at hm
              dsimp only [ps, getIVs, vt]
              rw [mkVars_length] at hm
              simp only [List.length_zip, List.length_cons, hlen, mkVars_length, Nat.min_self]
              exact Nat.succ_lt_succ hm
            have hmemP :=
                List.getElem_mem hzm; rw [List.getElem_zip] at hmemP; simp only [List.getElem_cons_succ] at hmemP
            exact (substOfPairs_mem (sig := tmSig M CM) (ps := ps) hnd hmemP).symm)
      (fun j hj hnv => by cases j with
        | zero => exact False.elim (hnv (Exists.intro _ rfl))
        | succ j' => cases j' with
          | zero => exact hevNil
          | succ m =>
            have hm : m < getIVs.length := by
              simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map] at hj
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
            exact False.elim (hnv
                (Exists.intro (getIVs[m]'hm) (by simp [List.cons_append, List.getElem_cons_succ, List.getElem_map]))))
      (fun pats' rhs' hm' => by
        cases huniq pats' rhs' hm' with
        | inl h_ => (cases h_ with | intro e_ _ => subst e_; simp)
        | inr h_ => (cases h_ with | intro e_ _ => subst e_; simp))
      (fun pats' rhs' _ _ hm' _ _ hnv' => by
        cases huniq pats' rhs' hm' with
        | inl h_ => (cases h_ with | intro ep er => subst ep; subst er; rfl)
        | inr h_ =>
          cases h_ with | intro ep er =>
          subst ep; subst er
          have hso := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hevNil.2 _ hso.1).mp hso.2
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at heq; cases heq)
    change EvalOnly R (Term.mkApps (.sym (.defn .get)) (csT :: .sym (.base (.ctor .cNil)) :: iVec)) _
    have hrnil : (Term.sym (.ctor .blank) : Term (tmSig M CM)).subst g = tmSymTerm M CM M.blankSym := rfl
    exact hstep.evalOnly (by rw [hrnil]; exact evalOnly_of_data hExt.no_ctor_rules (tmSymTerm_isData M CM M.blankSym))
  | cons b bs ih =>
    intro i iVec hrep; have hrt_ := rep_tm_types hrep; have hlen := hrt_.1; have hvecTy := hrt_.2
    let bTerm : Term (tmSig M CM) := .sym (.base (.ctor (if b then .cBit1 else .cBit0)))
    let bsTerm : Term (tmSig M CM) := emb.mapTerm (encodeBitsBase (dType := CM.defType) bs)
    let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
      [((0, sList), csT), ((1, sSymb), bTerm), ((2, sList), bsTerm)] ++ getIVs.zip iVec
    let g : Subst (tmSig M CM) := substOfPairs ps
    have hz : (getIVs.zip iVec).map Prod.fst = getIVs :=
      List.ext_getElem (by
        dsimp only [getIVs, vt]
        simp only [List.length_map, List.length_zip, hlen, mkVars_length, Nat.min_self])
        (fun j hj _ => by rw [List.getElem_map, List.getElem_zip])
    have hnd : NoDup (ps.map Prod.fst) := by
      have hmap : ps.map Prod.fst = (0, sList) :: (1, sSymb) :: (2, sList) :: getIVs := by
        simp only [ps, List.map_cons, List.cons_append, List.nil_append, hz]
      rw [hmap]; change NoDup (mkVars 0 (sList :: sSymb :: sList :: vt)); exact noDup_mkVars 0 _
    have hbTy : HasType bTerm sSymb := by cases b <;> rfl
    have hbsTy : HasType bsTerm sList := emb.hasType_mapTerm (encodeBitsBase_hasType bs)
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      . rcases List.mem_cons.mp h1 with rfl | h12; exact hcsTy
        rcases List.mem_cons.mp h12 with rfl | h13; exact hbTy
        rcases List.mem_cons.mp h13 with rfl | hn; exact hbsTy; exact False.elim (List.not_mem_nil hn)
      . match List.mem_iff_getElem.mp h2 with
        | Exists.intro idx (Exists.intro hidx ep) =>
          have hi : idx < (tmVecTys CM).length := by
            dsimp only [getIVs, vt] at hidx; rw [List.length_zip, hlen, mkVars_length, Nat.min_self] at hidx; exact hidx
          rw [<- ep, List.getElem_zip]
          have hsnd : (getIVs[idx]'(by dsimp only [getIVs, vt]; rw [mkVars_length]; exact hi)).2 = vt[idx]'hi :=
            congrArg Prod.snd (getElem_mkVars 3 vt idx (by rw [mkVars_length]; exact hi))
          rw [hsnd]; exact hvecTy idx hi)
    have hg0 : g (0, sList) = csT :=
        substOfPairs_mem (sig := tmSig M CM) hnd (List.mem_append_left _ (List.mem_cons_self ..))
    have hg1 : g (1, sSymb) = bTerm :=
        substOfPairs_mem (sig := tmSig M CM) hnd
            (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hg2 : g (2, sList) = bsTerm :=
        substOfPairs_mem (sig := tmSig M CM) hnd
            (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hgi : getIVs.map g = iVec :=
        List.ext_getElem (by dsimp only [getIVs, vt]; simp only [List.length_map, hlen, mkVars_length]) (fun j hj _ =>
            by
      have hja : j < (tmVecTys CM).length := by
        dsimp only [getIVs, vt] at hj; simp only [List.length_map, mkVars_length] at hj; exact hj
      rw [List.getElem_map]
      have hzm : j < (getIVs.zip iVec).length := by
        dsimp only [getIVs, vt]; rw [List.length_zip, hlen, mkVars_length, Nat.min_self]; exact hja
      have hmemP :=
          List.mem_append_right [((0, sList), csT), ((1, sSymb), bTerm), ((2, sList), bsTerm)] (List.getElem_mem hzm)
      rw [List.getElem_zip] at hmemP
      exact substOfPairs_mem (sig := tmSig M CM) (ps := ps) hnd hmemP)
    let consT : Term (tmSig M CM) := emb.mapTerm (encodeBitsBase (dType := CM.defType) (b :: bs))
    have hconsData : IsData consT := emb.isData_mapTerm (encodeBitsBase_isData (b :: bs))
    have hevCons : EvalOnly R consT consT := evalOnly_of_data hExt.no_ctor_rules hconsData
    have hconsSubst : consPat.subst g = consT := by
      dsimp only [consPat]; rw [Term.subst_mkApps]
      simp only [Term.subst, List.map_cons, List.map_nil, hg1, hg2]; rfl
    have hconsPatP : IsPattern consPat := IsPattern.ctor (sig := tmSig M CM) (.base (.ctor .cCons)) _ (.base .list) rfl
      (hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sSymb, sList]) rfl rfl (fun j hj => by
        cases j with
        | zero => rfl
        | succ j' => cases j' with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
        rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var _; exact False.elim (List.not_mem_nil hn))
    have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .get) rfl
      (pats := [.var (0, sList), consPat] ++ getIVs.map Term.var)
      (sArgs := csT :: consT :: iVec) (rhs := rlCons.rhs) hmemCons
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
        rcases List.mem_cons.mp h2 with rfl | h3; exact hconsPatP
        match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ e) => rw [<- e]; exact IsPattern.var _)
      (by dsimp only [getIVs, vt]; simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map,
          hlen, mkVars_length]) hg
      (fun j hj v hv => by cases j with
        | zero => injection hv with ev; rw [<- ev]; exact hg0.symm
        | succ j' => cases j' with
          | zero => cases hv
          | succ m =>
            have hm : m < getIVs.length := by
              simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map] at hj
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map] at hv
            injection hv with ev; rw [<- ev]
            have hzm : m < (getIVs.zip iVec).length := by
              dsimp only [getIVs, vt] at hm
              dsimp only [getIVs, vt]
              rw [List.length_zip, hlen, mkVars_length, Nat.min_self]; rw [mkVars_length] at hm; exact hm
            have hmemP :=
                List.mem_append_right [((0, sList), csT), ((1, sSymb), bTerm), ((2, sList), bsTerm)]
                    (List.getElem_mem hzm)
            rw [List.getElem_zip] at hmemP; exact (substOfPairs_mem (sig := tmSig M CM) (ps := ps) hnd hmemP).symm)
      (fun j hj hnv => by cases j with
        | zero => exact False.elim (hnv (Exists.intro _ rfl))
        | succ j' => cases j' with
          | zero => simp only [List.cons_append, List.getElem_cons_succ,
              List.getElem_cons_zero]; rw [hconsSubst]; exact hevCons
          | succ m =>
            have hm : m < getIVs.length := by
              simp only [List.cons_append, List.nil_append, List.length_cons, List.length_map] at hj
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
            exact False.elim (hnv
                (Exists.intro (getIVs[m]'hm) (by simp [List.cons_append, List.getElem_cons_succ, List.getElem_map]))))
      (fun pats' rhs' hm' => by
        cases huniq pats' rhs' hm' with
        | inl h_ => (cases h_ with | intro e_ _ => subst e_; simp)
        | inr h_ => (cases h_ with | intro e_ _ => subst e_; simp))
      (fun pats' rhs' g' _ hm' hgt' hvar' hnv' => by
        cases huniq pats' rhs' hm' with
        | inl h_ =>
          cases h_ with | intro ep er =>
          subst ep; subst er
          have hso := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hevCons.2 _ hso.1).mp hso.2
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, Term.subst] at heq
          dsimp only [consT] at heq; cases heq
        | inr h_ =>
          cases h_ with | intro ep er =>
          subst ep; subst er
          have hso := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hevCons.2 _ hso.1).mp hso.2
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at heq
          have hconseq : consT = .app (.app (.sym (.base (.ctor .cCons))) bTerm) bsTerm := rfl
          rw [hconseq] at heq; injection heq with h1a hg2'; injection h1a with _ hg1'
          have hg0' : g' (0, sList) = csT := (hvar' 0 (by simp) (0, sList) rfl).symm
          have hgi' : getIVs.map g' = iVec :=
              List.ext_getElem (by dsimp only [getIVs, vt]; simp [hlen, mkVars_length]) (fun m hm _ => by
            have hzm : m + 2 < ([Term.var (0, sList), consPat] ++ getIVs.map Term.var).length := by
              dsimp only [getIVs, vt] at hm; dsimp only [getIVs,
                  vt]; simp [mkVars_length] at hm; simp [mkVars_length]; exact hm
            have hml : m < getIVs.length := by
              dsimp only [getIVs, vt] at hm; rw [List.length_map] at hm; exact hm
            have hv := hvar' (m + 2) hzm (getIVs[m]'hml)
              (by simp [List.cons_append, List.getElem_cons_succ, List.getElem_map])
            simp only [List.getElem_cons_succ] at hv; rw [List.getElem_map]; exact hv.symm)
          refine Term.subst_congr (fun v hv => ?_)
          have hsubV := (tmOwnRules_validCF M CM _ (List.getElem_mem (tmOwn_lt (i := 11)))).1.2 v hv
          change Membership.mem
              (Term.mkApps (.sym (.defn .get : TMSym M CM))
                  ([.var (0, sList), consPat] ++ getIVs.map Term.var)).vars v at hsubV
          rw [Term.vars_mkApps] at hsubV
          simp only [Term.vars, consPat, List.map_cons, List.flatten_cons, List.nil_append, List.cons_append] at hsubV
          rcases List.mem_cons.mp hsubV with rfl | h2; exact hg0'.trans hg0.symm
          rcases List.mem_cons.mp h2 with rfl | h3; exact hg1'.trans hg1.symm
          rcases List.mem_cons.mp h3 with rfl | h4; exact hg2'.trans hg2.symm
          change Membership.mem ((getIVs.map Term.var).map Term.vars).flatten v at h4
          rw [List.map_map] at h4
          exact map_eq_mem_eq hgi' hgi v (by simpa [Function.comp_def, flatten_vars_map_var] using h4))
    let predsVec : List (Term (tmSig M CM)) :=
      List.ofFn fun j : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.predSym j)))) (csT :: iVec)
    let zeroCall : Term (tmSig M CM) := Term.mkApps (.sym (.base (.defn CM.zeroSym))) (csT :: iVec)
    let recCall : Term (tmSig M CM) := Term.mkApps (.sym (.defn .get)) (csT :: bsTerm :: predsVec)
    have hrhsEq : rlCons.rhs.subst g = Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM)) [zeroCall, bTerm, recCall] :=
        by
      have hm3 : (getIVs.map Term.var).map (Term.subst g) = iVec := by rw [map_subst_var_mkVars, hgi]
      change (Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM)) [
        Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (.var (0, sList) :: getIVs.map Term.var),
        .var (1, sSymb), Term.mkApps (.sym (.defn .get : TMSym M CM)) (.var (0, sList) :: .var (2, sList) ::
          List.ofFn fun j : Fin CM.argTys.length =>
              Term.mkApps (.sym (.base (.defn (CM.predSym j)) : TMSym M CM))
                  (.var (0, sList) :: getIVs.map Term.var))]).subst g = _
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hg0, hg1, hg2, hm3]
      rw [subst_vecOp g (.var (0, sList)) (getIVs.map Term.var) csT iVec hg0 hm3 CM.predSym]
    have hpredRep := CM.rep_pred hrep
    have hprt_ := rep_tm_types hpredRep; have hplen := hprt_.1; have hpTy := hprt_.2
    have hrecTy : HasType recCall sSymb := hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := sList :: sList :: vt) rfl
      (by simp only [predsVec, List.length_cons, List.length_ofFn, tmVecTys, List.length_map, vt])
      (fun k hk => by
        cases k with
        | zero => exact hcsTy
        | succ j => cases j with
          | zero => exact hbsTy
          | succ m => exact hpTy m (by
            simp only [predsVec, List.length_cons, List.length_ofFn] at hk
            simp only [tmVecTys, List.length_map]
            exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
    have hifte :=
        tm_ifte_equiv (M := M) (CM := CM) (Or.inr (Or.inl (And.intro rfl rfl))) hbTy hrecTy (bv := decide (i = 0))
            (CM.rep_zero hrep)
    rw [hrhsEq] at hstep
    cases i with
    | zero =>
      have hbt : bTerm = tmSymTerm M CM (M.bitSym b) := by unfold tmSymTerm; rw [tmSymCtor_bitSym]
      simp only [decide_true, ite_true] at hifte
      have hres :=
          (hstep.trans hifte).evalOnly
              (by rw [hbt]; exact evalOnly_of_data hExt.no_ctor_rules (tmSymTerm_isData M CM (M.bitSym b)))
      simp only [List.getElem?_cons_zero]
      exact hres
    | succ j =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true,
          ite_false] at hifte; simp only [List.getElem?_cons_succ]
      have hpeq : predsVec = List.ofFn (fun k : Fin CM.argTys.length =>
          Term.mkApps (.app (.sym ((tmLift M CM).mapSym (.defn (CM.predSym k)))) csT) iVec) := rfl
      have hih := ih j predsVec (by rw [hpeq]; simpa [Nat.succ_sub_one] using hpredRep)
      exact (hstep.trans hifte).evalOnly hih

/-- Evaluates `inputtape csT pVec` exclusively to `tmSymTerm M CM (initTape M x p)`. -/
theorem tm_inputtape_eval {M : KopTM} {CM : CountingModule} {x : List Bool}
    {pVec : List (Term (tmSig M CM))} {p : Nat}
    (hrep : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x pVec p) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .inputtape)) ((tmLift M CM).mapTerm (encodeBitsBase x) :: pVec))
      (tmSymTerm M CM (initTape M x p)) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let emb := tmLift M CM
  let vt : List (SType (tmSig M CM).SortId) := tmVecTys CM
  let sList : SType (tmSig M CM).SortId := .base (.base .list)
  let sSymb : SType (tmSig M CM).SortId := .base (.base .symb)
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT sList := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hrt_ := rep_tm_types hrep; have hlen := hrt_.1; have hvecTy := hrt_.2
  have huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym (.defn .inputtape)) pats') rhs') ->
      pats' = (mkVars 0 (sList :: vt)).map Term.var /\ rhs' = ((tmOwnRules M CM)[9]'tmOwn_lt).rhs := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem hm'; unfold TMAllowed at ho
    injection ho with hl hr; exact And.intro (Term.mkApps_sym_inj hl).2 hr
  have hstep := tm_varRule_equiv (M := M) (CM := CM) (d := .inputtape) (tys := sList :: vt)
    (List.getElem_mem (tmOwn_lt (i := 9))) huniq (args := csT :: pVec) (by simp [hlen, vt])
        (ht_cs_single hcsTy hlen hvecTy)
  let g : Subst (tmSig M CM) := substOfPairs ((mkVars 0 (sList :: vt)).zip (csT :: pVec))
  have hg0 : g (0, sList) = csT := substOfPairs_zero_head sList vt csT pVec hlen
  have hgTail : (mkVars 1 vt).map g = pVec := substOfPairs_tail_single sList vt csT pVec hlen
  let predsVec : List (Term (tmSig M CM)) :=
    List.ofFn fun j : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.predSym j)))) (csT :: pVec)
  let zeroCall : Term (tmSig M CM) := Term.mkApps (.sym (.base (.defn CM.zeroSym))) (csT :: pVec)
  let getCall : Term (tmSig M CM) := Term.mkApps (.sym (.defn .get)) (csT :: csT :: predsVec)
  have hrhsEq : ((tmOwnRules M CM)[9]'tmOwn_lt).rhs.subst g =
      Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM)) [zeroCall, (.sym (.ctor .blank) : Term (tmSig M CM)),
          getCall] := by
    have hm1 : ((mkVars 1 (tmVecTys CM)).map Term.var).map (Term.subst g) = pVec := by
      rw [map_subst_var_mkVars]; exact hgTail
    change (Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM)) [
      Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (.var (0, sList) :: (mkVars 1 vt).map Term.var),
      (.sym (.ctor .blank) : Term (tmSig M CM)),
          Term.mkApps (.sym (.defn .get : TMSym M CM)) (.var (0, sList) :: .var (0, sList) ::
        List.ofFn fun j : Fin CM.argTys.length =>
            Term.mkApps (.sym (.base (.defn (CM.predSym j)) : TMSym M CM))
                (.var (0, sList) :: (mkVars 1 vt).map Term.var))]).subst g = _
    dsimp only [vt]
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hg0, hm1]
    rw [subst_vecOp g (.var (0, sList)) ((mkVars 1 (tmVecTys CM)).map Term.var) csT pVec hg0 hm1 CM.predSym]
  have hpredRep := CM.rep_pred hrep; have hprt_ := rep_tm_types hpredRep; have hplen := hprt_.1; have hpTy := hprt_.2
  have hgetTy : HasType getCall sSymb := hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := sList :: sList :: vt) rfl
    (by simp only [predsVec, List.length_cons, List.length_ofFn, tmVecTys, List.length_map, vt])
    (fun k hk => by
      cases k with
      | zero => exact hcsTy
      | succ j => cases j with
        | zero => exact hcsTy
        | succ m => exact hpTy m (by
          simp only [predsVec, List.length_cons, List.length_ofFn] at hk
          simp only [tmVecTys, List.length_map]
          exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hifte := tm_ifte_equiv (M := M) (CM := CM) (Or.inr (Or.inl (And.intro rfl rfl)))
    (rfl : HasType (.sym (.ctor .blank) : Term (tmSig M CM)) (.base (.base .symb))) hgetTy (bv := decide (p = 0))
        (CM.rep_zero hrep)
  have hstep' : AppEquiv R (Term.mkApps (.sym (.defn .inputtape)) (csT :: pVec))
      (((tmOwnRules M CM)[9]'tmOwn_lt).rhs.subst g) := hstep
  rw [hrhsEq] at hstep'
  cases p with
  | zero =>
    simp only [decide_true, ite_true] at hifte
    exact (hstep'.trans hifte).evalOnly
        (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules (tmSymTerm_isData M CM M.blankSym))
  | succ j =>
    simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false] at hifte
    have hpeq : predsVec = List.ofFn (fun k : Fin CM.argTys.length =>
        Term.mkApps (.app (.sym ((tmLift M CM).mapSym (.defn (CM.predSym k)))) csT) pVec) := rfl
    exact (hstep'.trans hifte).evalOnly
        (tm_get_eval M CM x x j predsVec (by rw [hpeq]; simpa [Nat.succ_sub_one] using hpredRep))

/-- Helper: typing for single-counter `tmOwnRules` calls taking `csT :: nv`. -/
theorem hasType_tmOwn_single {M : KopTM} {CM : CountingModule} {d : TMOwnDef} {ret : SType TMSort}
    (hd : tmDefType CM d = (SType.base (TMSort.base .list) :: tmVecTys CM).foldr SType.arr ret)
    {csT : Term (tmSig M CM)} {nv : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list))) (hn : nv.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nv[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    HasType (Term.mkApps (.sym (.defn d : TMSym M CM)) (csT :: nv)) ret :=
  hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := SType.base (TMSort.base .list) :: tmVecTys CM)
    (by unfold HasType Term.typeOf?; exact congrArg some hd)
    (by simp only [List.length_cons, hn])
    (fun i hi =>
        ht_cs_single hcs hn hnT i (by simp only [List.length_cons, hn] at hi; simp only [List.length_cons]; exact hi))

/-- Helper: componentwise typing and length for vector operators (`predSym` / `succSym`). -/
theorem hasType_vecOp {M : KopTM} {CM : CountingModule}
    (op : Fin CM.argTys.length -> CM.Def)
    (hop : forall j : Fin CM.argTys.length,
      CM.defType (op j) = List.foldr SType.arr (CM.argTys[j.1]'j.2) (.base .list :: CM.argTys))
    {csT : Term (tmSig M CM)} {vec : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list))) (hlen : vec.length = (tmVecTys CM).length)
    (hvec : forall i (hi : i < (tmVecTys CM).length),
      HasType (vec[i]'(by rw [hlen]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    let res := List.ofFn fun j : Fin CM.argTys.length =>
      Term.mkApps (.sym (.base (.defn (op j)) : TMSym M CM)) (csT :: vec)
    res.length = (tmVecTys CM).length /\
    forall i (hi : i < (tmVecTys CM).length),
      HasType (res[i]'(by simp only [tmVecTys, List.length_map] at hi; simp only [res, List.length_ofFn]; exact hi))
        ((tmVecTys CM)[i]'hi) := by
  refine And.intro (by simp only [List.length_ofFn, tmVecTys, List.length_map]) (fun i hi => ?_)
  have hia : i < CM.argTys.length := by simp only [tmVecTys, List.length_map] at hi; exact hi
  simp only [List.getElem_ofFn, tmVecTys, List.getElem_map]
  have hty : HasType (sig := tmSig M CM) (.sym (.base (.defn (op (Fin.mk i hia))) : TMSym M CM))
      ((SType.base (TMSort.base .list) :: tmVecTys CM).foldr SType.arr
        (SType.map TMSort.base (CM.argTys[i]'hia))) := by
    unfold HasType Term.typeOf?; change some (SType.map TMSort.base (CM.defType (op (Fin.mk i hia)))) = _
    rw [hop (Fin.mk i hia), SType.map_foldr_arr]; rfl
  exact hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := SType.base (TMSort.base .list) :: tmVecTys CM)
    hty (by simp only [List.length_cons, hlen])
    (fun k hk =>
        ht_cs_single hcs hlen hvec k
            (by simp only [List.length_cons, hlen] at hk; simp only [List.length_cons]; exact hk))

/-- Helper: componentwise typing and length for `CM.seedSym` applied to `csT`. -/
private theorem hasType_seeds {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} (hcs : HasType csT (.base (.base .list))) :
    let res := List.ofFn fun j : Fin CM.argTys.length =>
      Term.app (.sym (.base (.defn (CM.seedSym j)) : TMSym M CM)) csT
    res.length = (tmVecTys CM).length /\
    forall i (hi : i < (tmVecTys CM).length),
      HasType (res[i]'(by simp only [tmVecTys, List.length_map] at hi; simp only [res, List.length_ofFn]; exact hi))
        ((tmVecTys CM)[i]'hi) := by
  refine And.intro (by simp only [List.length_ofFn, tmVecTys, List.length_map]) (fun i hi => ?_)
  have hia : i < CM.argTys.length := by simp only [tmVecTys, List.length_map] at hi; exact hi
  simp only [List.getElem_ofFn, tmVecTys, List.getElem_map]
  have hty : HasType (sig := tmSig M CM) (.sym (.base (.defn (CM.seedSym (Fin.mk i hia))) : TMSym M CM))
      (.arr (.base (.base .list)) (SType.map TMSort.base (CM.argTys[i]'hia))) := by
    unfold HasType Term.typeOf?; change some (SType.map TMSort.base (CM.defType (CM.seedSym (Fin.mk i hia)))) = _
    rw [CM.seedSym_type (Fin.mk i hia)]; rfl
  exact HasType.app hty hcs

/-- Substitution leaves every `TMTransVal.toTerm` invariant. -/
private theorem tmTransVal_subst {M : KopTM} {CM : CountingModule}
    (v : TMTransVal M) (g : Subst (tmSig M CM)) :
    (v.toTerm CM).subst g = v.toTerm CM := by
  cases v with
  | na | endTr _ => rfl
  | act _ d _ => cases d <;> rfl

/-- Classifies every rule of `tmAllRules M CM` whose LHS head is `.transitionhelp`. -/
private theorem tmTransitionHelp_mem_cases {M : KopTM} {CM : CountingModule}
    {pats : List (Term (tmSig M CM))} {rhs : Term (tmSig M CM)}
    (hm : (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM)) pats) rhs)) :
    (pats = [.sym (.ctor .fail), .var (0, .base (.base .symb))] /\ rhs = .sym (.ctor .na)) \/
    (pats = [.sym (.ctor (.state M.acceptState)), .var (0, .base (.base .symb))] /\
      rhs = (TMTransVal.endTr M.acceptState |>.toTerm CM)) \/
    (pats = [.sym (.ctor (.state M.rejectState)), .var (0, .base (.base .symb))] /\
      rhs = (TMTransVal.endTr M.rejectState |>.toTerm CM)) \/
    Exists fun s : Fin M.numStates => Exists fun r : Fin M.numSyms =>
      Ne s M.acceptState /\ Ne s M.rejectState /\
      pats = [.sym (.ctor (.state s)), tmSymTerm M CM r] /\
      let tr := M.delta s r
      rhs = (TMTransVal.act tr.1 tr.2.1 tr.2.2).toTerm CM := by
  have ho := tmOwn_allowed_of_mem (d := .transitionhelp) hm
  unfold TMAllowed tmTransitionHelpRules at ho
  cases List.mem_append.mp ho with
  | inl hh =>
    rcases List.mem_cons.mp hh with e | h2
    . injection e with hl hr; exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
    rcases List.mem_cons.mp h2 with e | h3
    . injection e with hl hr; exact Or.inr (Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr))
    rcases List.mem_cons.mp h3 with e | hn
    . injection e with hl hr; exact Or.inr (Or.inr (Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)))
    exact False.elim (List.not_mem_nil hn)
  | inr hs =>
    match List.mem_flatMap.mp hs with
    | Exists.intro s (And.intro hsM hrm) =>
      have hnh := (List.mem_filter.mp hsM).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnh
      match List.mem_map.mp hrm with
      | Exists.intro r (And.intro _ e) =>
        injection e with hl hr
        exact Or.inr (Or.inr (Or.inr (Exists.intro s (Exists.intro r
          (And.intro hnh.1 (And.intro hnh.2 (And.intro (Term.mkApps_sym_inj hl).2.symm hr.symm)))))))

/-- Evaluates `transitionhelp stTerm symTerm` exclusively to `(evalTransitionHelp M sv r).toTerm CM`. -/
theorem tm_transitionhelp_eval {M : KopTM} {CM : CountingModule}
    {stTerm symTerm : Term (tmSig M CM)} {sv : TMStateVal M} {r : Fin M.numSyms}
    (_hstTy : HasType stTerm (.base .state)) (hsymTy : HasType symTerm (.base (.base .symb)))
    (hst : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet stTerm (sv.toTerm CM))
    (hsym : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet symTerm (tmSymTerm M CM r)) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM)) [stTerm, symTerm])
      ((evalTransitionHelp M sv r).toTerm CM) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let sSymb : SType TMSort := .base (.base .symb)
  have hExt := tmLift_extendsDisjoint M CM
  have harity : forall pats' rhs',
      R (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM)) pats') rhs') ->
      pats'.length = 2 := by
    intro pats' rhs' hm'
    match tmTransitionHelp_mem_cases hm' with
    | Or.inl (And.intro ep _) => rw [ep]; rfl
    | Or.inr (Or.inl (And.intro ep _)) => rw [ep]; rfl
    | Or.inr (Or.inr (Or.inl (And.intro ep _))) => rw [ep]; rfl
    | Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
        (And.intro _ (And.intro _ (And.intro ep _))))))) => rw [ep]; rfl
  have hmemApp : forall rl, Membership.mem (tmTransitionHelpRules M CM) rl -> R rl :=
    fun rl hrl => List.mem_append_right _ (by
      unfold tmOwnRules; exact List.mem_append_left _ (List.mem_append_right _ hrl))
  cases sv with
  | fail =>
    let g : Subst (tmSig M CM) := substOfPairs [((0, sSymb), symTerm)]
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hn; exact hsymTy; exact False.elim (List.not_mem_nil hn))
    have hmem : R (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
        [.sym (.ctor .fail), .var (0, sSymb)]) (.sym (.ctor .na))) :=
      hmemApp _ (by unfold tmTransitionHelpRules; exact List.mem_append_left _ (List.mem_cons_self ..))
    have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .transitionhelp) rfl
      (pats := [.sym (.ctor .fail), .var (0, sSymb)]) (sArgs := [stTerm, symTerm]) (rhs := .sym (.ctor .na))
      hmem
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2; exact (TMStateVal.toTerm_isData CM .fail).1
        rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var _; exact False.elim (List.not_mem_nil hn))
      rfl hg
      (fun j hj v hv => by cases j with
        | zero => cases hv
        | succ m => cases m with
          | zero => injection hv with ev; rw [<- ev]; rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
      (fun j hj hnv => by cases j with
        | zero => exact hst
        | succ m => cases m with
          | zero => exact False.elim (hnv (Exists.intro _ rfl))
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
      harity
      (fun pats' rhs' g' _ hm' _ _ hnv' => by
        match tmTransitionHelp_mem_cases hm' with
        | Or.inl (And.intro ep er) => subst ep; subst er; rfl
        | Or.inr (Or.inl (And.intro ep er)) =>
          subst ep; subst er
          have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hst.2 _ hso.1).mp hso.2; cases heq
        | Or.inr (Or.inr (Or.inl (And.intro ep er))) =>
          subst ep; subst er
          have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hst.2 _ hso.1).mp hso.2; cases heq
        | Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
            (And.intro _ (And.intro _ (And.intro ep er))))))) =>
          subst ep; subst er
          have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
          have heq := (hst.2 _ hso.1).mp hso.2; cases heq)
    exact hstep.evalOnly (evalOnly_of_data hExt.no_ctor_rules (TMTransVal.toTerm_isData CM .na))
  | st q =>
    have hstQ : forall q' (g' : Subst (tmSig M CM)),
        SemiOutermost R stTerm (Term.subst g' (.sym (.ctor (.state q')))) -> q = q' := by
      intro q' g' hso
      have heq := (hst.2 _ (TMStateVal.toTerm_isData CM (.st q'))).mp hso
      injection heq with hc; injection hc with hq; injection hq with hqq; exact hqq.symm
    let gV : Subst (tmSig M CM) := substOfPairs [((0, sSymb), symTerm)]
    have hgV : TypedSubst gV := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hn; exact hsymTy; exact False.elim (List.not_mem_nil hn))
    cases hqa : decide (q = M.acceptState) with
    | true =>
      have hqEq : q = M.acceptState := of_decide_eq_true hqa
      subst hqEq
      have hmem : R (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
          [.sym (.ctor (.state M.acceptState)), .var (0, sSymb)])
          (TMTransVal.endTr M.acceptState |>.toTerm CM)) :=
        hmemApp _ (by
          unfold tmTransitionHelpRules
          exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .transitionhelp) rfl
        (pats := [.sym (.ctor (.state M.acceptState)), .var (0, sSymb)]) (sArgs := [stTerm, symTerm])
        (rhs := TMTransVal.endTr M.acceptState |>.toTerm CM) hmem
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | h2; exact (TMStateVal.toTerm_isData CM (.st M.acceptState)).1
          rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var _; exact False.elim (List.not_mem_nil hn))
        rfl hgV
        (fun j hj v hv => by cases j with
          | zero => cases hv
          | succ m => cases m with
            | zero => injection hv with ev; rw [<- ev]; rfl
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
        (fun j hj hnv => by cases j with
          | zero => exact hst
          | succ m => cases m with
            | zero => exact False.elim (hnv (Exists.intro _ rfl))
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
        harity
        (fun pats' rhs' g' _ hm' _ _ hnv' => by
          match tmTransitionHelp_mem_cases hm' with
          | Or.inl (And.intro ep er) =>
            subst ep; subst er
            have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
            have heq := (hst.2 _ hso.1).mp hso.2; cases heq
          | Or.inr (Or.inl (And.intro ep er)) => subst ep; subst er; rfl
          | Or.inr (Or.inr (Or.inl (And.intro ep er))) =>
            subst ep; subst er
            have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
            exact False.elim (M.accept_ne_reject (hstQ _ g' hso.2))
          | Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
              (And.intro hne (And.intro _ (And.intro ep er))))))) =>
            subst ep; subst er
            have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
            exact False.elim (hne (hstQ _ g' hso.2).symm))
      have hres :=
          hstep.evalOnly (evalOnly_of_data hExt.no_ctor_rules (TMTransVal.toTerm_isData CM (.endTr M.acceptState)))
      have hev : evalTransitionHelp M (.st M.acceptState) r = .endTr M.acceptState := by
        unfold evalTransitionHelp; simp
      rw [hev]; exact hres
    | false =>
      have hneA : Ne q M.acceptState := of_decide_eq_false hqa
      cases hqr : decide (q = M.rejectState) with
      | true =>
        have hqEq : q = M.rejectState := of_decide_eq_true hqr
        subst hqEq
        have hmem : R (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
            [.sym (.ctor (.state M.rejectState)), .var (0, sSymb)])
            (TMTransVal.endTr M.rejectState |>.toTerm CM)) :=
          hmemApp _ (by
            unfold tmTransitionHelpRules
            exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .transitionhelp) rfl
          (pats := [.sym (.ctor (.state M.rejectState)), .var (0, sSymb)]) (sArgs := [stTerm, symTerm])
          (rhs := TMTransVal.endTr M.rejectState |>.toTerm CM) hmem
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | h2; exact (TMStateVal.toTerm_isData CM (.st M.rejectState)).1
            rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var _; exact False.elim (List.not_mem_nil hn))
          rfl hgV
          (fun j hj v hv => by cases j with
            | zero => cases hv
            | succ m => cases m with
              | zero => injection hv with ev; rw [<- ev]; rfl
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
          (fun j hj hnv => by cases j with
            | zero => exact hst
            | succ m => cases m with
              | zero => exact False.elim (hnv (Exists.intro _ rfl))
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
          harity
          (fun pats' rhs' g' _ hm' _ _ hnv' => by
            match tmTransitionHelp_mem_cases hm' with
            | Or.inl (And.intro ep er) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              have heq := (hst.2 _ hso.1).mp hso.2; cases heq
            | Or.inr (Or.inl (And.intro ep er)) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              exact False.elim (M.accept_ne_reject (hstQ _ g' hso.2).symm)
            | Or.inr (Or.inr (Or.inl (And.intro ep er))) => subst ep; subst er; rfl
            | Or.inr (Or.inr (Or.inr (Exists.intro _ (Exists.intro _
                (And.intro _ (And.intro hne (And.intro ep er))))))) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              exact False.elim (hne (hstQ _ g' hso.2).symm))
        have hres :=
            hstep.evalOnly (evalOnly_of_data hExt.no_ctor_rules (TMTransVal.toTerm_isData CM (.endTr M.rejectState)))
        have hev : evalTransitionHelp M (.st M.rejectState) r = .endTr M.rejectState := by
          unfold evalTransitionHelp; simp
        rw [hev]; exact hres
      | false =>
        have hneR : Ne q M.rejectState := of_decide_eq_false hqr
        let g0 : Subst (tmSig M CM) := substOfPairs []
        have hg0 : TypedSubst g0 := typedSubst_substOfPairs (fun _ h => False.elim (List.not_mem_nil h))
        let tr := M.delta q r
        have hnhMem : Membership.mem ((List.finRange M.numStates).filter
            (fun s => !decide (s = M.acceptState) && !decide (s = M.rejectState))) q :=
          List.mem_filter.mpr (And.intro (List.mem_finRange q)
            (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact And.intro hneA hneR))
        have hmem : R (Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
            [.sym (.ctor (.state q)), tmSymTerm M CM r]) ((TMTransVal.act tr.1 tr.2.1 tr.2.2).toTerm CM)) :=
          hmemApp _ (by
            unfold tmTransitionHelpRules
            exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro q
              (And.intro hnhMem (List.mem_map.mpr (Exists.intro r (And.intro (List.mem_finRange r) rfl)))))))
        have hstep := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .transitionhelp) rfl
          (pats := [.sym (.ctor (.state q)), tmSymTerm M CM r]) (sArgs := [stTerm, symTerm])
          (rhs := (TMTransVal.act tr.1 tr.2.1 tr.2.2).toTerm CM) hmem
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | h2; exact (TMStateVal.toTerm_isData CM (.st q)).1
            rcases List.mem_cons.mp h2 with rfl | hn; exact (tmSymTerm_isData M CM r).1
            exact False.elim (List.not_mem_nil hn))
          rfl hg0
          (fun j hj v hv => by cases j with
            | zero => cases hv
            | succ m => cases m with
              | zero => unfold tmSymTerm at hv; cases hv
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
          (fun j hj _ => by cases j with
            | zero => exact hst
            | succ m => cases m with
              | zero => exact hsym
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
          harity
          (fun pats' rhs' g' _ hm' _ _ hnv' => by
            match tmTransitionHelp_mem_cases hm' with
            | Or.inl (And.intro ep er) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              have heq := (hst.2 _ hso.1).mp hso.2; cases heq
            | Or.inr (Or.inl (And.intro ep er)) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              exact False.elim (hneA (hstQ _ g' hso.2))
            | Or.inr (Or.inr (Or.inl (And.intro ep er))) =>
              subst ep; subst er
              have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              exact False.elim (hneR (hstQ _ g' hso.2))
            | Or.inr (Or.inr (Or.inr (Exists.intro s (Exists.intro r'
                (And.intro _ (And.intro _ (And.intro ep er))))))) =>
              subst ep; subst er
              have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e => by cases e)
              have hsEq : q = s := hstQ _ g' hso0.2
              have hso1 := hnv' 1 (by simp) (fun hex => match hex with
                | Exists.intro _ e => by unfold tmSymTerm at e; cases e)
              have hrEqC := (hsym.2 _ hso1.1).mp hso1.2
              have hrEq : r = r' := by
                unfold tmSymTerm at hrEqC; exact (tmSymCtor_inj M CM (Term.sym.inj hrEqC)).symm
              subst hsEq; subst hrEq
              rw [tmTransVal_subst (.act _ _ _) g', tmTransVal_subst (.act _ _ _) g0])
        have hres := hstep.evalOnly (evalOnly_of_data hExt.no_ctor_rules
          (by rw [tmTransVal_subst]; exact TMTransVal.toTerm_isData CM (.act tr.1 tr.2.1 tr.2.2)))
        have hev : evalTransitionHelp M (.st q) r = .act tr.1 tr.2.1 tr.2.2 := by
          unfold evalTransitionHelp; simp [hneA, hneR, tr]
        rw [tmTransVal_subst, <- hev] at hres; exact hres

/-- Matches any `tmStateyRules` rule against `EvalOnly` assumptions on its three arguments. -/
private theorem tmStatey_sem_of_mem {M : KopTM} {CM : CountingModule}
    {R : RuleSet (tmSig M CM)} {t0 t1 t2 : Term (tmSig M CM)} {v0 v1 v2 : TMTransVal M}
    (ht0 : EvalOnly R t0 (v0.toTerm CM)) (ht1 : EvalOnly R t1 (v1.toTerm CM))
    (ht2 : EvalOnly R t2 (v2.toTerm CM))
    {pats' : List (Term (tmSig M CM))} {rhs' : Term (tmSig M CM)} {g' : Subst (tmSig M CM)}
    (hm' : Membership.mem (tmStateyRules M CM)
      (Rule.mk (Term.mkApps (.sym (.defn .statey : TMSym M CM)) pats') rhs'))
    (hnv' : forall j (hj : j < pats'.length), Not (Exists fun v => pats'[j]'hj = .var v) ->
      IsData ((pats'[j]'hj).subst g') /\
      SemiOutermost R ([t0, t1, t2][j]'(by
        have hlp : pats'.length = 3 := by
          unfold tmStateyRules at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with e | e | e | e | e | e | e | e | e <;>
            (injection e with hl _; rw [(Term.mkApps_sym_inj hl).2]; rfl)
        change j < 3; rw [<- hlp]; exact hj)) ((pats'[j]'hj).subst g')) :
    rhs'.subst g' = (evalStatey M v0 v1 v2).toTerm CM := by
  unfold tmStateyRules at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
  have hactMatch : forall (t : Term (tmSig M CM)) (v : TMTransVal M) (g : Subst (tmSig M CM))
      (a0 a1 a2 : Term (tmSig M CM)),
      EvalOnly R t (v.toTerm CM) ->
      IsData (Term.subst g (Term.mkApps (.sym (.ctor .action)) [a0, a1, a2])) ->
      SemiOutermost R t (Term.subst g (Term.mkApps (.sym (.ctor .action)) [a0, a1, a2])) ->
      Exists fun w => Exists fun d => Exists fun q =>
        v = .act w d q /\ tmSymTerm M CM w = a0.subst g /\ tmDirTerm M CM d = a1.subst g /\
        .sym (.ctor (.state q)) = a2.subst g := by
    intro t v g a0 a1 a2 ht hd hso
    have heq := (ht.2 _ hd).mp hso
    cases v with
    | na | endTr _ => cases heq
    | act w d q =>
      simp only [TMTransVal.toTerm, Term.mkApps] at heq
      injection heq with h1 hq; injection h1 with h2 hd'; injection h2 with _ hw
      exact Exists.intro w (Exists.intro d
          (Exists.intro q (And.intro rfl (And.intro hw.symm (And.intro hd'.symm hq.symm)))))
  have hendMatch : forall (t : Term (tmSig M CM)) (v : TMTransVal M) (g : Subst (tmSig M CM)) (a0 : Term (tmSig M CM)),
      EvalOnly R t (v.toTerm CM) ->
      IsData (Term.subst g (Term.mkApps (.sym (.ctor .endTr)) [a0])) ->
      SemiOutermost R t (Term.subst g (Term.mkApps (.sym (.ctor .endTr)) [a0])) ->
      Exists fun q => v = .endTr q /\ .sym (.ctor (.state q)) = a0.subst g := by
    intro t v g a0 ht hd hso
    have heq := (ht.2 _ hd).mp hso
    cases v with
    | na | act _ _ _ => cases heq
    | endTr q =>
      simp only [TMTransVal.toTerm, Term.mkApps] at heq
      injection heq with _ hq; exact Exists.intro q (And.intro rfl hq.symm)
  have hnaMatch : forall (t : Term (tmSig M CM)) (v : TMTransVal M) (g : Subst (tmSig M CM)),
      EvalOnly R t (v.toTerm CM) ->
      IsData (Term.subst g (.sym (.ctor .na))) ->
      SemiOutermost R t (Term.subst g (.sym (.ctor .na))) -> v = .na := by
    intro t v g ht hd hso; have heq := (ht.2 _ hd).mp hso
    cases v with | na => rfl | endTr _ | act _ _ _ => cases heq
  rcases hm' with e | e | e | e | e | e | e | e | e <;>
    (injection e with hl hr; have hp := (Term.mkApps_sym_inj hl).2; subst hp; subst hr)
  . have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    match hactMatch t0 v0 g' _ _ _ ht0 hso.1 hso.2 with
    | Exists.intro _ (Exists.intro d (Exists.intro _ (And.intro hv (And.intro _ (And.intro hd hq))))) =>
      subst hv; have heqd : d = .R := by cases d with | R => rfl | L => cases hd
      subst heqd; simpa [evalStatey, TMStateVal.toTerm] using hq.symm
  . have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    match hactMatch t0 v0 g' _ _ _ ht0 hso.1 hso.2 with
    | Exists.intro _ (Exists.intro d (Exists.intro _ (And.intro hv (And.intro _ (And.intro hd _))))) =>
      subst hv; have heqd : d = .L := by cases d with | L => rfl | R => cases hd
      subst heqd; rfl
  . have hso := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    match hendMatch t0 v0 g' _ ht0 hso.1 hso.2 with
    | Exists.intro _ (And.intro hv _) => subst hv; rfl
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    match hactMatch t1 v1 g' _ _ _ ht1 hso1.1 hso1.2 with
    | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro hv1 _))) => subst hv1; rfl
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    match hendMatch t1 v1 g' _ ht1 hso1.1 hso1.2 with
    | Exists.intro _ (And.intro hv1 hq) => subst hv1; simpa [evalStatey, TMStateVal.toTerm] using hq.symm
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso2 := hnv' 2 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    have hv1 := hnaMatch t1 v1 g' ht1 hso1.1 hso1.2; subst hv1
    match hactMatch t2 v2 g' _ _ _ ht2 hso2.1 hso2.2 with
    | Exists.intro _ (Exists.intro d (Exists.intro _ (And.intro hv2 (And.intro _ (And.intro hd hq))))) =>
      subst hv2; have heqd : d = .L := by cases d with | L => rfl | R => cases hd
      subst heqd; simpa [evalStatey, TMStateVal.toTerm] using hq.symm
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso2 := hnv' 2 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    have hv1 := hnaMatch t1 v1 g' ht1 hso1.1 hso1.2; subst hv1
    match hactMatch t2 v2 g' _ _ _ ht2 hso2.1 hso2.2 with
    | Exists.intro _ (Exists.intro d (Exists.intro _ (And.intro hv2 (And.intro _ (And.intro hd _))))) =>
      subst hv2; have heqd : d = .R := by cases d with | R => rfl | L => cases hd
      subst heqd; rfl
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso2 := hnv' 2 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    have hv1 := hnaMatch t1 v1 g' ht1 hso1.1 hso1.2; subst hv1
    match hendMatch t2 v2 g' _ ht2 hso2.1 hso2.2 with
    | Exists.intro _ (And.intro hv2 _) => subst hv2; rfl
  . have hso0 := hnv' 0 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso1 := hnv' 1 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hso2 := hnv' 2 (by simp) (fun hex => match hex with | Exists.intro _ e' => by cases e')
    have hv0 := hnaMatch t0 v0 g' ht0 hso0.1 hso0.2; subst hv0
    have hv1 := hnaMatch t1 v1 g' ht1 hso1.1 hso1.2; subst hv1
    have hv2 := hnaMatch t2 v2 g' ht2 hso2.1 hso2.2; subst hv2; rfl

/-- Evaluates `statey t0 t1 t2` exclusively to `(evalStatey M v0 v1 v2).toTerm CM`. -/
theorem tm_statey_eval {M : KopTM} {CM : CountingModule}
    {t0 t1 t2 : Term (tmSig M CM)} {v0 v1 v2 : TMTransVal M}
    (_ht0Ty : HasType t0 (.base .trans)) (ht1Ty : HasType t1 (.base .trans))
    (ht2Ty : HasType t2 (.base .trans))
    (ht0 : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet t0 (v0.toTerm CM))
    (ht1 : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet t1 (v1.toTerm CM))
    (ht2 : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet t2 (v2.toTerm CM)) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .statey : TMSym M CM)) [t0, t1, t2])
      ((evalStatey M v0 v1 v2).toTerm CM) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let hExt := tmLift_extendsDisjoint M CM
  let sSymb : SType TMSort := .base (.base .symb)
  let sDir : SType TMSort := .base .dir
  let sState : SType TMSort := .base .state
  let sTrans : SType TMSort := .base .trans
  have hmemSy : forall rl, Membership.mem (tmStateyRules M CM) rl -> R rl :=
    fun rl hrl => List.mem_append_right _ (by unfold tmOwnRules; exact List.mem_append_right _ hrl)
  have hStateTy : forall q : Fin M.numStates, HasType (.sym (.ctor (.state q)) : Term (tmSig M CM)) sState :=
    fun _ => rfl
  have hSymTy : forall w : Fin M.numSyms, HasType (tmSymTerm M CM w) sSymb := fun w => by
    unfold tmSymTerm HasType Term.typeOf?; exact congrArg some (tmSymCtor_type M CM w)
  have hDirTy : forall d : TMDirection, HasType (tmDirTerm M CM d) sDir := fun d => by cases d <;> rfl
  have harity : forall pats' rhs',
      R (Rule.mk (Term.mkApps (.sym (.defn .statey : TMSym M CM)) pats') rhs') -> pats'.length = 3 := by
    intro pats' rhs' hm'
    have ho := tmOwn_allowed_of_mem (d := .statey) hm'
    unfold TMAllowed tmStateyRules at ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with e | e | e | e | e | e | e | e | e <;> (injection e with hl _; rw [(Term.mkApps_sym_inj hl).2]; rfl)
  have huniq : forall pats' rhs' g' (_ : pats'.length = 3),
      R (Rule.mk (Term.mkApps (.sym (.defn .statey : TMSym M CM)) pats') rhs') -> TypedSubst g' ->
      (forall j (hj : j < pats'.length) v, pats'[j]'hj = .var v -> [t0, t1, t2][j] = g' v) ->
      (forall j (hj : j < pats'.length), Not (Exists fun v => pats'[j]'hj = .var v) ->
        IsData ((pats'[j]'hj).subst g') /\ SemiOutermost R ([t0, t1, t2][j]) ((pats'[j]'hj).subst g')) ->
      rhs'.subst g' = (evalStatey M v0 v1 v2).toTerm CM :=
    fun pats' rhs' g' _ hm' _ _ hnv' =>
      tmStatey_sem_of_mem ht0 ht1 ht2 (tmOwn_allowed_of_mem (d := .statey) hm') hnv'
  have hpAct : forall (a0 a1 a2 : Term (tmSig M CM)), IsPattern a0 -> IsPattern a1 -> IsPattern a2 ->
      HasType a0 sSymb -> HasType a1 sDir -> HasType a2 sState ->
      IsPattern (Term.mkApps (.sym (.ctor .action : TMSym M CM)) [a0, a1, a2]) := fun a0 a1 a2 p0 p1 p2 h0 h1 h2 =>
    IsPattern.ctor (sig := tmSig M CM) (.ctor .action) [a0, a1, a2] .trans rfl
      (hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sSymb, sDir, sState]) rfl rfl (fun k hk => by
        cases k with | zero => exact h0 | succ j => cases j with
          | zero => exact h1
          | succ m => cases m with
            | zero => exact h2
            | succ _ =>
              exact False.elim (Nat.not_lt_zero _
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))))
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp2; exact p0
        rcases List.mem_cons.mp hp2 with rfl | hp3; exact p1
        rcases List.mem_cons.mp hp3 with rfl | hn; exact p2; exact False.elim (List.not_mem_nil hn))
  have hpEnd : forall a0 : Term (tmSig M CM), IsPattern a0 -> HasType a0 sState ->
      IsPattern (Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) [a0]) := fun a0 p0 h0 =>
    IsPattern.ctor (sig := tmSig M CM) (.ctor .endTr) [a0] .trans rfl
      (hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sState]) rfl rfl (fun k hk => by
        cases k with | zero => exact h0 | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))))
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hn; exact p0; exact False.elim (List.not_mem_nil hn))
  have hnaP : IsPattern (.sym (.ctor .na) : Term (tmSig M CM)) := (TMTransVal.toTerm_isData CM .na).1
  let actP : Term (tmSig M CM) -> Term (tmSig M CM) := fun dT =>
    Term.mkApps (.sym (.ctor .action : TMSym M CM)) [.var (0, sSymb), dT, .var (1, sState)]
  let endP : Term (tmSig M CM) := Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) [.var (0, sState)]
  have hmem3 : forall {p0 p1 p2 : Term (tmSig M CM)},
      IsPattern p0 -> IsPattern p1 -> IsPattern p2 ->
      forall p, Membership.mem [p0, p1, p2] p -> IsPattern p := fun h0 h1 h2 p hp => by
    rcases List.mem_cons.mp hp with rfl | h2'; exact h0
    rcases List.mem_cons.mp h2' with rfl | h3'; exact h1
    rcases List.mem_cons.mp h3' with rfl | hn; exact h2; exact False.elim (List.not_mem_nil hn)
  have hvar3 : forall {p0 p1 p2 : Term (tmSig M CM)} {g : Subst (tmSig M CM)},
      (forall v, p0 = .var v -> t0 = g v) -> (forall v, p1 = .var v -> t1 = g v) ->
      (forall v, p2 = .var v -> t2 = g v) ->
      forall i (hi : i < ([p0, p1, p2] : List _).length) v,
        ([p0, p1, p2])[i]'hi = .var v -> [t0, t1, t2][i] = g v := fun f0 f1 f2 i hi v hv => by
    cases i with
    | zero => exact f0 v hv
    | succ j => cases j with
      | zero => exact f1 v hv
      | succ m => cases m with
        | zero => exact f2 v hv
        | succ k =>
          exact False.elim (Nat.not_lt_zero k
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
  have hnv3 : forall {p0 p1 p2 : Term (tmSig M CM)} {g : Subst (tmSig M CM)},
      (Not (Exists fun v => p0 = .var v) -> EvalOnly R t0 (p0.subst g)) ->
      (Not (Exists fun v => p1 = .var v) -> EvalOnly R t1 (p1.subst g)) ->
      (Not (Exists fun v => p2 = .var v) -> EvalOnly R t2 (p2.subst g)) ->
      forall i (hi : i < ([p0, p1, p2] : List _).length),
        Not (Exists fun v => ([p0, p1, p2])[i]'hi = .var v) ->
        EvalOnly R ([t0, t1, t2][i]) ((([p0, p1, p2])[i]'hi).subst g) := fun f0 f1 f2 i hi hn => by
    cases i with
    | zero => exact f0 hn
    | succ j => cases j with
      | zero => exact f1 hn
      | succ m => cases m with
        | zero => exact f2 hn
        | succ k =>
          exact False.elim (Nat.not_lt_zero k
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
  have hvv : forall (v : Var (tmSig M CM)) (val : Term (tmSig M CM)) {g : Subst (tmSig M CM)},
      g v = val -> (forall w, Term.var v = Term.var w -> val = g w) := by
    intro v val g gv w hw; cases hw; exact gv.symm
  have hdone : forall {pats rhs g}, R (Rule.mk (Term.mkApps (.sym (.defn .statey : TMSym M CM)) pats) rhs) ->
      (forall p, Membership.mem pats p -> IsPattern p) -> (hlen : pats.length = 3) -> TypedSubst g ->
      (forall i (hi : i < pats.length) v, pats[i]'hi = .var v ->
        [t0, t1, t2][i]'(by change i < 3; rw [<- hlen]; exact hi) = g v) ->
      (forall i (hi : i < pats.length), Not (Exists fun v => pats[i]'hi = .var v) ->
        EvalOnly R ([t0, t1, t2][i]'(by change i < 3; rw [<- hlen]; exact hi)) ((pats[i]'hi).subst g)) ->
      rhs.subst g = (evalStatey M v0 v1 v2).toTerm CM ->
      EvalOnly R (Term.mkApps (.sym (.defn .statey : TMSym M CM)) [t0, t1, t2])
        ((evalStatey M v0 v1 v2).toTerm CM) := by
    intro pats rhs g hm hp hlen hg hvar hnv hrhs
    have hst := appEquiv_of_matched_rule (sig := tmSig M CM) (R := R) (f := .defn .statey)
      (sArgs := [t0, t1, t2]) rfl hm hp hlen.symm hg hvar hnv
      (fun p' r' hm' => (harity p' r' hm').trans hlen.symm)
      (fun p' r' g' hlp hm' hgt' hv' hnv'' =>
        (huniq p' r' g' (by rw [hlp, hlen]) hm' hgt' hv' hnv'').trans hrhs.symm)
    rw [hrhs] at hst
    exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (TMStateVal.toTerm_isData CM _))
  cases v0 with
  | act w0 d0 q0 =>
    let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
      [((0, sSymb), tmSymTerm M CM w0), ((1, sState), .sym (.ctor (.state q0))),
       ((2, sTrans), t1), ((3, sTrans), t2)]
    let g := substOfPairs ps
    have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sSymb, sState, sTrans, sTrans]
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp; exact hSymTy w0
      rcases List.mem_cons.mp hp with rfl | hp; exact hStateTy q0
      rcases List.mem_cons.mp hp with rfl | hp; exact ht1Ty
      rcases List.mem_cons.mp hp with rfl | hn; exact ht2Ty; exact False.elim (List.not_mem_nil hn))
    have g0 : g (0, sSymb) = tmSymTerm M CM w0 := substOfPairs_mem hnd (List.mem_cons_self ..)
    have g1 : g (1, sState) = .sym (.ctor (.state q0)) :=
      substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have g2 : g (2, sTrans) = t1 :=
      substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have g3 : g (3, sTrans) = t2 := substOfPairs_mem hnd
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hv1 : forall w, Term.var (2, sTrans) = Term.var w -> t1 = g w := hvv _ _ g2
    have hv2 : forall w, Term.var (3, sTrans) = Term.var w -> t2 = g w := hvv _ _ g3
    cases d0 with
    | R =>
      exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_self ..))
        (hmem3 (hpAct (.var (0, sSymb)) (tmDirTerm M CM .R) (.var (1, sState)) (IsPattern.var _)
          (tmDirTerm_isData M CM .R).1 (IsPattern.var _) rfl rfl rfl)
          (IsPattern.var (2, sTrans)) (IsPattern.var (3, sTrans))) rfl hg
        (hvar3 (fun _ hv => by cases hv) hv1 hv2)
        (hnv3 (fun _ => by
          simpa only [actP, TMTransVal.toTerm, tmDirTerm, Term.subst_mkApps, Term.subst,
            List.map_cons, List.map_nil, g0, g1] using ht0)
          (fun hn => False.elim (hn (Exists.intro _ rfl))) (fun hn => False.elim (hn (Exists.intro _ rfl))))
        (by simp only [Term.subst]; rfl)
    | L =>
      exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (hmem3 (hpAct (.var (0, sSymb)) (tmDirTerm M CM .L) (.var (1, sState)) (IsPattern.var _)
          (tmDirTerm_isData M CM .L).1 (IsPattern.var _) rfl rfl rfl)
          (IsPattern.var (2, sTrans)) (IsPattern.var (3, sTrans))) rfl hg
        (hvar3 (fun _ hv => by cases hv) hv1 hv2)
        (hnv3 (fun _ => by
          simpa only [actP, TMTransVal.toTerm, tmDirTerm, Term.subst_mkApps, Term.subst,
            List.map_cons, List.map_nil, g0, g1] using ht0)
          (fun hn => False.elim (hn (Exists.intro _ rfl))) (fun hn => False.elim (hn (Exists.intro _ rfl))))
        rfl
  | endTr q0 =>
    let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
      [((0, sState), .sym (.ctor (.state q0))), ((1, sTrans), t1), ((2, sTrans), t2)]
    let g := substOfPairs ps
    have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sState, sTrans, sTrans]
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp; exact hStateTy q0
      rcases List.mem_cons.mp hp with rfl | hp; exact ht1Ty
      rcases List.mem_cons.mp hp with rfl | hn; exact ht2Ty; exact False.elim (List.not_mem_nil hn))
    have g0 : g (0, sState) = .sym (.ctor (.state q0)) := substOfPairs_mem hnd (List.mem_cons_self ..)
    have g1 : g (1, sTrans) = t1 := substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have g2 : g (2, sTrans) = t2 :=
      substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
      (hmem3 (hpEnd (.var (0, sState)) (IsPattern.var _) rfl)
        (IsPattern.var (1, sTrans)) (IsPattern.var (2, sTrans))) rfl hg
      (hvar3 (fun _ hv => by cases hv) (hvv _ _ g1) (hvv _ _ g2))
      (hnv3 (fun _ => by
        simpa only [endP, TMTransVal.toTerm, Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, g0] using ht0)
        (fun hn => False.elim (hn (Exists.intro _ rfl))) (fun hn => False.elim (hn (Exists.intro _ rfl))))
      rfl
  | na =>
    cases v1 with
    | act w1 d1 q1 =>
      let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
        [((0, sSymb), tmSymTerm M CM w1), ((1, sDir), tmDirTerm M CM d1),
         ((2, sState), .sym (.ctor (.state q1))), ((3, sTrans), t2)]
      let g := substOfPairs ps
      have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sSymb, sDir, sState, sTrans]
      have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp; exact hSymTy w1
        rcases List.mem_cons.mp hp with rfl | hp; exact hDirTy d1
        rcases List.mem_cons.mp hp with rfl | hp; exact hStateTy q1
        rcases List.mem_cons.mp hp with rfl | hn; exact ht2Ty; exact False.elim (List.not_mem_nil hn))
      have g0 : g (0, sSymb) = tmSymTerm M CM w1 := substOfPairs_mem hnd (List.mem_cons_self ..)
      have g1 : g (1, sDir) = tmDirTerm M CM d1 :=
        substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have g2 : g (2, sState) = .sym (.ctor (.state q1)) :=
        substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have g3 : g (3, sTrans) = t2 := substOfPairs_mem hnd
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        (hmem3 hnaP (hpAct (.var (0, sSymb)) (.var (1, sDir)) (.var (2, sState))
          (IsPattern.var _) (IsPattern.var _) (IsPattern.var _) rfl rfl rfl)
          (IsPattern.var (3, sTrans))) rfl hg
        (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (hvv _ _ g3))
        (hnv3 (fun _ => ht0)
          (fun _ => by
            simpa only [TMTransVal.toTerm, Term.subst_mkApps, Term.subst,
              List.map_cons, List.map_nil, g0, g1, g2] using ht1)
          (fun hn => False.elim (hn (Exists.intro _ rfl))))
        rfl
    | endTr q1 =>
      let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
        [((0, sState), .sym (.ctor (.state q1))), ((1, sTrans), t2)]
      let g := substOfPairs ps
      have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sState, sTrans]
      have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp; exact hStateTy q1
        rcases List.mem_cons.mp hp with rfl | hn; exact ht2Ty; exact False.elim (List.not_mem_nil hn))
      have g0 : g (0, sState) = .sym (.ctor (.state q1)) := substOfPairs_mem hnd (List.mem_cons_self ..)
      have g1 : g (1, sTrans) = t2 := substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
        (hmem3 hnaP (hpEnd (.var (0, sState)) (IsPattern.var _) rfl) (IsPattern.var (1, sTrans))) rfl hg
        (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (hvv _ _ g1))
        (hnv3 (fun _ => ht0)
          (fun _ => by
            simpa only [endP, TMTransVal.toTerm, Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil,
                g0] using ht1)
          (fun hn => False.elim (hn (Exists.intro _ rfl))))
        (by simp only [Term.subst]; rfl)
    | na =>
      cases v2 with
      | act w2 d2 q2 =>
        let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) :=
          [((0, sSymb), tmSymTerm M CM w2), ((1, sState), .sym (.ctor (.state q2)))]
        let g := substOfPairs ps
        have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sSymb, sState]
        have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp; exact hSymTy w2
          rcases List.mem_cons.mp hp with rfl | hn; exact hStateTy q2; exact False.elim (List.not_mem_nil hn))
        have g0 : g (0, sSymb) = tmSymTerm M CM w2 := substOfPairs_mem hnd (List.mem_cons_self ..)
        have g1 : g (1, sState) = .sym (.ctor (.state q2)) :=
          substOfPairs_mem hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        cases d2 with
        | L =>
          exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
            (hmem3 hnaP hnaP (hpAct (.var (0, sSymb)) (tmDirTerm M CM .L) (.var (1, sState))
              (IsPattern.var _) (tmDirTerm_isData M CM .L).1 (IsPattern.var _) rfl rfl rfl)) rfl hg
            (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (fun _ hv => by cases hv))
            (hnv3 (fun _ => ht0) (fun _ => ht1)
              (fun _ => by
                simpa only [actP, TMTransVal.toTerm, tmDirTerm, Term.subst_mkApps, Term.subst,
                  List.map_cons, List.map_nil, g0, g1] using ht2))
            (by simp only [Term.subst]; rfl)
        | R =>
          exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_self ..))))))))
            (hmem3 hnaP hnaP (hpAct (.var (0, sSymb)) (tmDirTerm M CM .R) (.var (1, sState))
              (IsPattern.var _) (tmDirTerm_isData M CM .R).1 (IsPattern.var _) rfl rfl rfl)) rfl hg
            (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (fun _ hv => by cases hv))
            (hnv3 (fun _ => ht0) (fun _ => ht1)
              (fun _ => by
                simpa only [actP, TMTransVal.toTerm, tmDirTerm, Term.subst_mkApps, Term.subst,
                  List.map_cons, List.map_nil, g0, g1] using ht2))
            rfl
      | endTr q2 =>
        let ps : List (Prod (Var (tmSig M CM)) (Term (tmSig M CM))) := [((0, sState), .sym (.ctor (.state q2)))]
        let g := substOfPairs ps
        have hnd : NoDup (ps.map Prod.fst) := noDup_mkVars 0 [sState]
        have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hn; exact hStateTy q2; exact False.elim (List.not_mem_nil hn))
        have g0 : g (0, sState) = .sym (.ctor (.state q2)) := substOfPairs_mem hnd (List.mem_cons_self ..)
        exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
          (hmem3 hnaP hnaP (hpEnd (.var (0, sState)) (IsPattern.var _) rfl)) rfl hg
          (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (fun _ hv => by cases hv))
          (hnv3 (fun _ => ht0) (fun _ => ht1)
            (fun _ => by
              simpa only [endP, TMTransVal.toTerm, Term.subst_mkApps, Term.subst,
                List.map_cons, List.map_nil, g0] using ht2))
          rfl
      | na =>
        exact hdone (hmemSy _ (by unfold tmStateyRules; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
          (hmem3 hnaP hnaP hnaP) rfl (typedSubst_id _)
          (hvar3 (fun _ hv => by cases hv) (fun _ hv => by cases hv) (fun _ hv => by cases hv))
          (hnv3 (fun _ => ht0) (fun _ => ht1) (fun _ => ht2)) rfl


end PNP.KopS17
